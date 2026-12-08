// vocab.go — the VocabSpec build surface (zz_vocab_gen.go): the
// chapter's programmable-term surface (the ops struct and its
// build-site methods), rendered from the declaration data in vocab.go.
// The renderer lives in library/registry/vocabgen so the
// drift gate (TestVocabGenCurrent) re-renders with the same code this
// command writes with. A family without a VocabSpec, or whose spec
// yields no generated surface (declare-only), writes nothing — and a
// stale file is removed rather than left undetected.

package main

import (
	"errors"
	"fmt"
	"log"
	"os"
	"path/filepath"

	"github.com/euc-ai/xugo/library/registry"
	"github.com/euc-ai/xugo/library/registry/vocabgen"
)

const vocabOutFile = "zz_vocab_gen.go"

// genVocab writes the family's vocabulary file, or removes one the
// family no longer renders. Under check it does neither and reports 1
// when the disk holds another file, or one where the family renders
// none.
func genVocab(fam *registry.Family, pkg, dir string, check bool) (stale int) {
	out := filepath.Join(dir, vocabOutFile)
	content, err := vocabgen.Render(fam, pkg)
	if err != nil {
		log.Fatalf("%s: vocab: %v", fam.Name, err)
	}
	if content == nil {
		if check {
			if _, err := os.Stat(out); err == nil {
				fmt.Printf("%s: %s is stale: the family renders no vocab surface\n", fam.Name, vocabOutFile)
				return 1
			}
			return 0
		}
		if err := os.Remove(out); err == nil {
			fmt.Printf("%s: no generated vocab surface — removed %s\n", fam.Name, vocabOutFile)
		} else if !errors.Is(err, os.ErrNotExist) {
			log.Fatalf("remove stale %s: %v", out, err)
		}
		return 0
	}
	if check {
		return writeProduct(fam.Name, out, content, true)
	}
	writeProduct(fam.Name, out, content, false)
	fmt.Printf("%s: wrote %s\n", fam.Name, vocabOutFile)
	return 0
}
