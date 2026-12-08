// typed.go — the typed theorem-wrapper product (zz_typed_thms_gen.go),
// written from library/registry/typedgen's renderer, and the in-place
// wrap of bare family.Add / family.Define / family.DefineStructure vars
// in the member files (unless -emit-only). The file also carries the package's doc
// comment, the title line of the chapter's README.md. The drift gate
// (TestTypedGenCurrent) re-renders the file with the same code this
// command writes with, so a member restated, a README title edited, or
// another chapter's phantom named or no longer named by the proof files
// without a regeneration is a red test naming the command.

package main

import (
	"fmt"
	"log"
	"path/filepath"

	"github.com/euc-ai/xugo/library/registry"
	"github.com/euc-ai/xugo/library/registry/typedgen"
)

// genTyped writes the family's typed wrapper file and wraps the bare
// vars of its member files. Under check it writes neither and reports
// 1 when the wrapper file on disk is not the one it renders.
func genTyped(fam *registry.Family, pkg, dir string, emitOnly, check bool) (stale int) {
	gloss, err := registry.ChapterGloss(dir)
	if err != nil {
		log.Fatalf("%s: typed: %v", fam.Name, err)
	}
	rendered, err := typedgen.Render(fam, pkg, dir, gloss)
	if err != nil {
		log.Fatalf("%s: typed: %v", fam.Name, err)
	}
	out := filepath.Join(dir, typedgen.File)
	if check {
		return writeProduct(fam.Name, out, rendered.Source, true)
	}
	writeProduct(fam.Name, out, rendered.Source, false)
	fmt.Printf("%s: wrote %s (%d wrapper(s))\n", fam.Name, typedgen.File, rendered.Wrappers)
	for _, n := range rendered.Notes {
		fmt.Println("  " + n)
	}
	if emitOnly {
		return 0
	}
	report, err := rendered.ApplyWraps(dir)
	if err != nil {
		log.Fatalf("%s: wrap: %v", fam.Name, err)
	}
	for _, line := range report {
		fmt.Println(line)
	}
	return 0
}
