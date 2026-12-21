package prooflink

import (
	"cmp"
	"crypto/sha256"
	"encoding/json"
	"fmt"
	"io"
	"io/fs"
	"os"
	"path/filepath"
	"slices"
	"strings"
)

// Snapshot binds a plan to its checkout, the Go sources, embedded files
// and the exact replacements the compiler reads. Scratch files live
// outside the checkout. A changed or removed input invalidates the plan.
func (o Overlay) Snapshot(root string) (string, error) {
	h := sha256.New()
	add := func(path string) error {
		f, err := os.Open(path)
		if err != nil {
			return err
		}
		defer f.Close()
		info, err := f.Stat()
		if err != nil {
			return err
		}
		fmt.Fprintf(h, "%q %d\n", path, info.Size())
		_, err = io.Copy(h, f)
		return err
	}
	seen := 0
	err := WalkInputs(root, func(path string) error {
		if err := add(path); err != nil {
			return err
		}
		if dst, ok := o.Replace[path]; ok {
			seen++
			return add(dst)
		}
		return nil
	})
	if err != nil {
		return "", err
	}
	if seen != len(o.Replace) || seen == 0 {
		return "", fmt.Errorf("matched %d of %d replacements in %s", seen, len(o.Replace), root)
	}
	return fmt.Sprintf("%x", h.Sum(nil)), nil
}

// Read loads an overlay produced by the driver. Every worker derives
// its input by removing whole directories from this same overlay.
func Read(root, path string) (Overlay, error) {
	var o Overlay
	data, err := os.ReadFile(path)
	if err != nil {
		return o, err
	}
	if err := json.Unmarshal(data, &o); err != nil {
		return o, err
	}
	return o, o.Verify(root, path)
}

func (o Overlay) Verify(root, path string) error {
	want, err := os.ReadFile(path + ".inputs")
	if err != nil {
		return err
	}
	got, err := o.Snapshot(root)
	if err != nil {
		return err
	}
	if got != string(want) {
		return fmt.Errorf("stale prooflink overlay %s: regenerate it from the current checkout", path)
	}
	return nil
}

// Batches uses the bytes in the files restored to the full build as a
// proxy for link cost. Each selected directory belongs to one batch.
// A family is indivisible, even if its files exceed the batch target.
func (o Overlay) Batches(selected []string, target int64) ([][]string, error) {
	if target <= 0 {
		return nil, fmt.Errorf("the worker size must be positive")
	}
	weights := map[string]int64{}
	for _, dir := range selected {
		if _, ok := weights[dir]; ok {
			return nil, fmt.Errorf("family directory selected twice: %s", dir)
		}
		weights[dir] = 0
	}
	for file := range o.Replace {
		dir := filepath.Dir(file)
		if _, ok := weights[dir]; !ok {
			continue
		}
		info, err := os.Stat(file)
		if err != nil {
			return nil, err
		}
		weights[dir] += info.Size()
	}
	dirs := slices.Clone(selected)
	slices.SortFunc(dirs, func(a, b string) int {
		if n := cmp.Compare(weights[b], weights[a]); n != 0 {
			return n
		}
		return strings.Compare(a, b)
	})
	var out [][]string
	var sizes []int64
	for _, dir := range dirs {
		i := 0
		for i < len(out) && sizes[i]+weights[dir] > target {
			i++
		}
		if i == len(out) {
			out = append(out, nil)
			sizes = append(sizes, 0)
		}
		out[i] = append(out[i], dir)
		sizes[i] += weights[dir]
	}
	return out, nil
}

// WalkInputs visits the checkout inputs shared by overlay validation
// and replay planning in stable order.
func WalkInputs(root string, visit func(string) error) error {
	for _, file := range []string{"go.mod", "go.sum"} {
		if err := visit(filepath.Join(root, file)); err != nil {
			return err
		}
	}
	for _, dir := range []string{"core", "engine", "ext", "library", "prover", "utils"} {
		err := filepath.WalkDir(filepath.Join(root, dir), func(path string, d fs.DirEntry, err error) error {
			if err != nil {
				return err
			}
			if d.IsDir() {
				return nil
			}
			// Family proof programs are outputs read only by certificate
			// commands. Treating them as shared source would invalidate
			// every member of a replay plan on a proof-only update.
			if strings.HasPrefix(path, filepath.Join(root, "library", "proofs")+string(filepath.Separator)) && strings.HasSuffix(path, ".proof.pb") {
				return nil
			}
			switch filepath.Ext(path) {
			case ".go", ".pb", ".tmpl":
			default:
				return nil
			}
			return visit(path)
		})
		if err != nil {
			return err
		}
	}
	return nil
}
