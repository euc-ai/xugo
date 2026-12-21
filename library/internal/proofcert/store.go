package proofcert

import (
	"crypto/sha256"
	"encoding/hex"
	"encoding/json"
	"fmt"
	"io"
	"os"
	"path/filepath"

	"github.com/euc-ai/xugo/library/internal/prooflink"
)

// Audit is published only after every selected source build and its
// round trip have passed. Its digest travels separately from the store.
type Audit struct {
	Inputs  string
	Members map[string]File
}

type File struct {
	Digest string
	Key    string
	Bytes  int
	Roots  int
}

func digest(b []byte) string { return fmt.Sprintf("%x", sha256.Sum256(b)) }

// Inputs binds the compiled rules, dependencies, build options and library,
// plus the source inventory on disk. A stale executable cannot reuse a pin
// after a source edit. The caller builds the executable from this checkout.
func Inputs(root, exe string) (string, error) {
	h := sha256.New()
	add := func(label, path string) error {
		f, err := os.Open(path)
		if err != nil {
			return err
		}
		defer f.Close()
		sum := sha256.New()
		if _, err := io.Copy(sum, f); err != nil {
			return err
		}
		fmt.Fprintf(h, "%q %x\n", label, sum.Sum(nil))
		return nil
	}
	if err := add(Magic, exe); err != nil {
		return "", err
	}
	err := prooflink.WalkInputs(root, func(path string) error {
		rel, err := filepath.Rel(root, path)
		if err != nil {
			return err
		}
		return add(filepath.ToSlash(rel), path)
	})
	return fmt.Sprintf("%x", h.Sum(nil)), err
}

type Store string

func (s Store) write(data []byte) (string, error) {
	hash := digest(data)
	f, err := os.CreateTemp(string(s), ".proof-*")
	if err != nil {
		return "", err
	}
	defer os.Remove(f.Name())
	_, err = f.Write(data)
	closeErr := f.Close()
	if err != nil {
		return "", err
	}
	if closeErr != nil {
		return "", closeErr
	}
	return hash, os.Rename(f.Name(), filepath.Join(string(s), hash))
}

func (s Store) read(hash string, size int) ([]byte, error) {
	if _, err := hex.DecodeString(hash); err != nil || len(hash) != sha256.Size*2 {
		return nil, fmt.Errorf("invalid SHA-256 digest")
	}
	f, err := os.Open(filepath.Join(string(s), hash))
	if err != nil {
		return nil, err
	}
	defer f.Close()
	info, err := f.Stat()
	if err != nil {
		return nil, err
	}
	if !info.Mode().IsRegular() || info.Size() > int64(size) {
		return nil, fmt.Errorf("bad file size or type for %s", hash)
	}
	b, err := io.ReadAll(io.LimitReader(f, int64(size)+1))
	if err != nil {
		return nil, err
	}
	if len(b) > size || digest(b) != hash {
		return nil, fmt.Errorf("digest mismatch for %s", hash)
	}
	return b, nil
}

func (s Store) Save(b []byte, key string, roots int) (File, error) {
	h, err := s.write(b)
	return File{h, key, len(b), roots}, err
}
func (s Store) Load(f File) ([]byte, error) {
	b, err := s.read(f.Digest, f.Bytes)
	if err != nil {
		return nil, err
	}
	if len(b) != f.Bytes {
		return nil, fmt.Errorf("wrong file length")
	}
	return b, nil
}
func (s Store) Publish(a Audit) (string, error) {
	b, err := json.Marshal(a)
	if err != nil {
		return "", err
	}
	return s.write(b)
}
func (s Store) Open(pin, inputs string) (Audit, error) {
	var a Audit
	b, err := s.read(pin, 64<<20)
	if err != nil {
		return a, err
	}
	if err = json.Unmarshal(b, &a); err != nil {
		return a, err
	}
	if a.Inputs != inputs {
		return Audit{}, fmt.Errorf("proof audit is stale: executable or source inputs changed")
	}
	return a, nil
}
