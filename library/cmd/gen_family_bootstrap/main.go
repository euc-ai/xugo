// gen_family_bootstrap regenerates families from a build of gen_family
// that links them alone. It links no chapter itself.
//
// gen_family links the whole corpus, so it runs only where every
// chapter compiles; and a chapter that cites a wrapper not generated
// yet — a definition moved into a new family, a member a restated
// family no longer types as its citers read it — compiles only after
// the generation. This command breaks the ring. It builds gen_family
// with corpus.go, the file that imports the corpus, replaced by one
// importing the packages of the families named, and runs the result on
// them: what must compile is each named family and what it imports,
// never what cites it. The files it writes are those gen_family
// writes, by the same code.
//
// Run from anywhere in the module:
//
//	go run github.com/euc-ai/xugo/library/cmd/gen_family_bootstrap -dir algebra/ring/ring
//	go run github.com/euc-ai/xugo/library/cmd/gen_family_bootstrap -dir algebra/ring/ring,scheme/smooth_curve
//
// -dir names family packages by their directories relative to
// library/proofs; a family joins the registry by its package's import,
// so a new one needs no aggregator's blank import to be generated here
// (it needs one before `go generate ./library/proofs` regenerates it).
// A family under an internal directory is one Go lets no command
// import: the build links the package above that directory in its
// place, the aggregator that imports the family and its siblings.
// -products, -emit-only and -check are gen_family's and are passed to
// it. A named family whose own package does not compile is the build's
// error: its first files name another chapter's phantom by its owner
// and cite untyped, as gen_family's header says.
package main

import (
	"encoding/json"
	"flag"
	"fmt"
	"log"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
)

const (
	modulePath  = "github.com/euc-ai/xugo"
	chapterPath = modulePath + "/library/proofs/"
	generator   = "library/cmd/gen_family"
)

var (
	familyDirs = flag.String("dir", "", "family package directories relative to library/proofs (comma-separated)")
	products   = flag.String("products", "", "gen_family's -products")
	emitOnly   = flag.Bool("emit-only", false, "gen_family's -emit-only")
	check      = flag.Bool("check", false, "gen_family's -check: write nothing, name each stale file")
)

func main() {
	log.SetFlags(0)
	flag.Parse()
	root := moduleRoot()
	dirs := splitList(*familyDirs)
	if len(dirs) == 0 {
		log.Fatalf("-dir is required: the family package directories, relative to library/proofs")
	}
	for _, dir := range dirs {
		if _, err := os.Stat(filepath.Join(root, "library", "proofs", filepath.FromSlash(dir), "family.go")); err != nil {
			log.Fatalf("-dir %s: library/proofs/%s holds no family.go (%v)", dir, dir, err)
		}
	}

	work, err := os.MkdirTemp("", "gen_family_bootstrap")
	if err != nil {
		log.Fatalf("temp dir: %v", err)
	}
	defer os.RemoveAll(work)

	// The build overlay: gen_family's corpus.go read as the import of
	// the named families.
	linked := filepath.Join(work, "corpus.go")
	if err := os.WriteFile(linked, []byte(corpusSource(dirs)), 0o644); err != nil {
		log.Fatalf("write %s: %v", linked, err)
	}
	overlay, err := json.Marshal(map[string]map[string]string{
		"Replace": {filepath.Join(root, filepath.FromSlash(generator), "corpus.go"): linked},
	})
	if err != nil {
		log.Fatalf("overlay: %v", err)
	}
	overlayFile := filepath.Join(work, "overlay.json")
	if err := os.WriteFile(overlayFile, overlay, 0o644); err != nil {
		log.Fatalf("write %s: %v", overlayFile, err)
	}

	binary := filepath.Join(work, "gen_family")
	build := exec.Command("go", "build", "-overlay", overlayFile, "-o", binary, "./"+generator)
	build.Dir = root
	build.Stdout, build.Stderr = os.Stdout, os.Stderr
	if err := build.Run(); err != nil {
		os.RemoveAll(work)
		log.Fatalf("build gen_family linking %s: %v\n"+
			"  the named families and what they import must compile; their citers need not",
			strings.Join(dirs, ", "), err)
	}

	args := []string{"-dir", strings.Join(dirs, ",")}
	if *products != "" {
		args = append(args, "-products", *products)
	}
	if *emitOnly {
		args = append(args, "-emit-only")
	}
	if *check {
		args = append(args, "-check")
	}
	run := exec.Command(binary, args...)
	run.Dir = root
	run.Stdout, run.Stderr = os.Stdout, os.Stderr
	if err := run.Run(); err != nil {
		os.RemoveAll(work)
		log.Fatalf("gen_family %s: %v", strings.Join(args, " "), err)
	}
}

// corpusSource is the file that stands in for gen_family's corpus.go:
// the blank import of each named family's package, or of the package
// above its internal directory (linkedPackage).
func corpusSource(dirs []string) string {
	var b strings.Builder
	b.WriteString("package main\n\nimport (\n")
	seen := map[string]bool{}
	for _, dir := range dirs {
		if pkg := linkedPackage(dir); !seen[pkg] {
			seen[pkg] = true
			fmt.Fprintf(&b, "\t_ %q\n", chapterPath+pkg)
		}
	}
	b.WriteString(")\n")
	return b.String()
}

// linkedPackage is the package directory the build imports to link the
// family in dir: dir itself, or, for a family under an internal
// directory, the directory above it.
func linkedPackage(dir string) string {
	elems := strings.Split(dir, "/")
	for i, elem := range elems {
		if elem == "internal" {
			return strings.Join(elems[:i], "/")
		}
	}
	return dir
}

func splitList(s string) []string {
	var out []string
	for _, part := range strings.Split(s, ",") {
		if part = strings.Trim(strings.TrimSpace(part), "/"); part != "" {
			out = append(out, part)
		}
	}
	return out
}

// moduleRoot walks up from the working directory to the go.mod.
func moduleRoot() string {
	dir, err := os.Getwd()
	if err != nil {
		log.Fatalf("getwd: %v", err)
	}
	for {
		if _, err := os.Stat(filepath.Join(dir, "go.mod")); err == nil {
			return dir
		}
		parent := filepath.Dir(dir)
		if parent == dir {
			log.Fatalf("no go.mod above %s", dir)
		}
		dir = parent
	}
}
