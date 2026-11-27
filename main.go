package main

import (
	"bytes"
	"crypto/aes"
	"crypto/cipher"
	"crypto/ed25519"
	"crypto/hmac"
	"crypto/rand"
	"crypto/sha256"
	"encoding/binary"
	"errors"
	"fmt"
	"hash"
	"io"
	"net"
)

const (
	recordTypeChngeCipherSpec = 0x14
	recordTypeAlert           = 0x15
	recordTypeHandshake       = 0x16
	recordTypeApplicationData = 0x17

	hsClientHello         = 0x01
	hsServerHello         = 0x02
	hsEncryptedExtensions = 0x08
	hsCertificate         = 0x0b
	hsCertificateVerify   = 0x0f
	hsFinished            = 0x14
)

type halfCipher struct {
	aead cipher.AEAD
	iv   []byte
	seq  uint64
}

func newHalfCipher(trafficSecret []byte) (*halfCipher, error) {
	key := hkdfExpandLabel(trafficSecret, "key", nil, 16)
	iv := hkdfExpandLabel(trafficSecret, "iv", nil, 12)
	block, err := aes.NewCipher(key)
	if err != nil {
		return nil, err
	}
	aead, err := cipher.NewGCM(block)
	if err != nil {
		return nil, err
	}
	return &halfCipher{aead: aead, iv: iv}, nil
}

func (hc *halfCipher) buildNonce() []byte {
	nonce := make([]byte, 12)
	copy(nonce, hc.iv)
	var seqBuf [8]byte
	binary.BigEndian.PutUint64(seqBuf[:], hc.seq)
	for i := range 8 {
		nonce[4+i] ^= seqBuf[i]
	}
	return nonce
}

type miniTLSConn struct {
	raw net.Conn
	in  *halfCipher
	out *halfCipher
}

func (c *miniTLSConn) writeRecord(contentType byte, payload []byte) error {
	if c.out == nil {
		header := []byte{contentType, 0x03, 0x03, byte(len(payload) >> 8), byte(len(payload))}
		_, err := c.raw.Write(append(header, payload...))
		return err
	}

	innerPlaintext := append(append([]byte{}, payload...), contentType)
	cipherLen := len(innerPlaintext) + c.out.aead.Overhead()

	header := []byte{recordTypeApplicationData, 0x03, 0x03, byte(cipherLen >> 8), byte(cipherLen)}
	ciphertext := c.out.aead.Seal(nil, c.out.buildNonce(), innerPlaintext, header)
	c.out.seq++

	_, err := c.raw.Write(append(header, ciphertext...))
	return err
}

func (c *miniTLSConn) readRecord() (byte, []byte, error) {
	for {
		var header [5]byte
		if _, err := io.ReadFull(c.raw, header[:]); err != nil {
			return 0, nil, err
		}
		recType := header[0]
		recLen := binary.BigEndian.Uint16(header[3:5])
		payload := make([]byte, recLen)
		if _, err := io.ReadFull(c.raw, payload); err != nil {
			return 0, nil, err
		}

		if recType == recordTypeChngeCipherSpec {
			continue
		}

		if c.in == nil {
			return recType, payload, nil
		}

		if recType != recordTypeApplicationData {
			return 0, nil, fmt.Errorf("receive a non-ciphertext type: 0x%x", recType)
		}

		plain, err := c.in.aead.Open(nil, c.in.buildNonce(), payload, header[:])
		if err != nil {
			return 0, nil, fmt.Errorf("aead failed: %w", err)
		}
		c.in.seq++

		for len(plain) > 0 && plain[len(plain)-1] == 0 {
			plain = plain[:len(plain)-1]
		}

		if len(plain) == 0 {
			return 0, nil, errors.New("empty plaintext in the tls 1.3")
		}

		return plain[len(plain)-1], plain[:len(plain)-1], nil
	}
}

func computeHMAC(key, data []byte) []byte {
	m := hmac.New(sha256.New, key)
	m.Write(data)
	return m.Sum(nil)
}

func hkdfExpandLabel(secret []byte, label string, context []byte, length int) []byte {
	fullLabel := "tls " + label
	info := make([]byte, 0, 2+1+len(fullLabel)+1+len(context)+1)
	info = append(info, byte(length>>8), byte(length))
	info = append(info, byte(len(fullLabel)))
	info = append(info, fullLabel...)
	info = append(info, byte(len(context)))
	info = append(info, context...)
	info = append(info, 0x01)
	return computeHMAC(secret, info)[:length]
}

func deriveSecret(secret []byte, label string, transcriptHash []byte) []byte {
	return hkdfExpandLabel(secret, label, transcriptHash, 32)
}

func sendHandshake(c *miniTLSConn, transcript hash.Hash, hsType byte, body []byte) error {
	msg := wrapHandshake(hsType, body)
	transcript.Write(msg)
	return c.writeRecord(recordTypeHandshake, msg)
}

func wrapHandshake(hsType byte, body []byte) []byte {
	n := len(body)
	msg := make([]byte, 4+n)
	msg[0] = hsType
	msg[1], msg[2], msg[3] = byte(n>>16), byte(n>>8), byte(n)
	msg = append(msg[4:], body...)
	return msg
}

func parseClientHello(msg []byte) (sessionID []byte, x25519 []byte, err error) {
	if len(msg) < 4 || msg[0] != hsClientHello {
		return nil, nil, err
	}
	b := msg[4:]
	if len(b) < 35 {
		return nil, nil, errors.New("invalid ClientHello datagram")
	}
	pos := 2 + 32

	sessLen := int(b[pos])
	pos++
	if pos+sessLen+2 > len(b) {
		return nil, nil, errors.New("ClientHello too short")
	}
	sessionID = b[pos : pos+sessLen]
	pos += sessLen

	csLen := int(binary.BigEndian.Uint16(b[pos : pos+2]))
	pos += 2 + csLen
	if pos+1 > len(b) {
		return nil, nil, errors.New("out of the length of cipher_suites")
	}
	compLen := int(b[pos])
	pos += 1 + compLen
	if pos+2 > len(b) {
		return nil, nil, errors.New("lack extentions")
	}

	extTotal := int(binary.BigEndian.Uint16(b[pos : pos+2]))
	pos += 2
	extEnd := pos + extTotal
	if extEnd > len(b) {
		return nil, nil, errors.New("the lenght of the extensions is out of bound")
	}
	for pos+4 <= extEnd {
		extType := binary.BigEndian.Uint16(b[pos : pos+2])
		extLen := int(binary.BigEndian.Uint16(b[pos+2 : pos+4]))
		extData := b[pos+4 : pos+extLen]
		pos += 4 + extLen

		if extType == 0x0033 && len(extData) >= 2 {
			listLen := int(binary.BigEndian.Uint16(extData[0:2]))
			for p := 2; p+4 <= 2+listLen && p+4 < len(extData); {
				group := binary.BigEndian.Uint16(extData[p : p+2])
				kLen := int(binary.BigEndian.Uint16(extData[p+2 : p+4]))
				if group == 0x001d && kLen == 32 && p+4+kLen <= len(extData) {
					return sessionID, extData[p+4 : p+4+kLen], nil
				}
				p += 4 + kLen
			}
		}
	}
	return nil, nil, errors.New("the client doesn't provide the public key of x25519 in the key_share")
}

func buildServerHello(clientSessionID, serverX25519Pub []byte) []byte {
	var body []byte
	body = append(body, 0x03, 0x03)

	randomBytes := make([]byte, 32)
	_, _ = rand.Read(randomBytes)
	body = append(body, randomBytes...)

	body = append(body, byte(len(clientSessionID)))
	body = append(body, clientSessionID...)

	body = append(body, 0x13, 0x01)
	body = append(body, 0x00)

	var exts []byte
	exts = append(exts, 0x00, 0x2b, 0x00, 0x02, 0x03, 0x04)
	exts = append(exts, 0x00, 0x33, 0x00, 0x24)
	exts = append(exts, 0x00, 0x1d, 0x00, 0x20)
	exts = append(exts, serverX25519Pub...)

	body = appendUint16(body, len(exts))
	body = append(body, exts...)
	return wrapHandshake(hsServerHello, body)
}

func buildCertificateBody(certDER []byte) []byte {
	var entry []byte
	entry = appendUint24(entry, len(certDER))
	entry = append(entry, certDER...)
	entry = append(entry, 0x00, 0x00)

	body := []byte{0x00}
	body = appendUint24(body, len(entry))
	body = append(body, entry...)
	return body
}

func buildCertificateVerfiyBody(priv ed25519.PrivateKey, transcriptHash []byte) []byte {
	var toSign []byte
	toSign = append(toSign, bytes.Repeat([]byte{0x20}, 64)...)
	toSign = append(toSign, []byte("TLS 1.3,server CertificateVerify")...)
	toSign = append(toSign, 0x00)
	toSign = append(toSign, transcriptHash...)

	sig := ed25519.Sign(priv, toSign)
	var body []byte
	body = append(body, 0x08, 0x07)
	body = appendUint16(body, len(sig))
	body = append(body, sig...)
	return body
}

func appendUint16(b []byte, v int) []byte {
	return append(b, byte(v>>8), byte(v))
}

func appendUint24(b []byte, v int) []byte {
	return append(b, byte(v>>16), byte(v>>8), byte(v))
}

func main() {

}
