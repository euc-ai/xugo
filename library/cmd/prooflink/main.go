// Command prooflink prepares a declaration overlay for the corpus.
package main

import (
	"flag"
	"fmt"
	"log"
	"os"
	"path/filepath"
	"strings"

	"github.com/euc-ai/xugo/library/internal/prooflink"
)

func main() {
	output := flag.String("overlay", "", "Go overlay to write in a scratch directory")
	full := flag.String("full", "", "comma-separated package directories relative to library/proofs to link in full")
	flag.Parse()
	if *output == "" || flag.NArg() != 0 {
		log.Fatal("run from the module root with -overlay <scratch directory>/overlay.json")
	}
	root, err := os.Getwd()
	if err != nil {
		log.Fatal(err)
	}
	path, err := filepath.Abs(*output)
	if err != nil {
		log.Fatal(err)
	}
	work := filepath.Dir(path)
	if rel, err := filepath.Rel(root, work); err != nil || filepath.IsLocal(rel) {
		log.Fatal("write the prooflink overlay outside the module so Go cannot discover its scratch packages")
	}
	var dirs []string
	if *full != "" {
		for _, name := range strings.Split(*full, ",") {
			if !filepath.IsLocal(name) {
				log.Fatalf("invalid package path %q", name)
			}
			dir := filepath.Join(root, "library", "proofs", name)
			if _, err := os.Stat(filepath.Join(dir, "family.go")); err != nil {
				log.Fatal(err)
			}
			dirs = append(dirs, dir)
		}
	}
	if err := os.MkdirAll(work, 0755); err != nil {
		log.Fatal(err)
	}
	scratch, err := os.MkdirTemp(work, "prooflink-")
	if err != nil {
		log.Fatal(err)
	}
	o, err := prooflink.Generate(root, scratch)
	if err != nil {
		log.Fatal(err)
	}
	o = o.WithBodies(dirs)
	stamp, err := o.Snapshot(root)
	if err != nil {
		log.Fatal(err)
	}
	if err := os.WriteFile(path+".inputs", []byte(stamp), 0644); err != nil {
		log.Fatal(err)
	}
	if err := o.Write(path); err != nil {
		log.Fatal(err)
	}
	fmt.Printf("prooflink: %d files overlaid, %d packages requested in full\n", len(o.Replace), len(dirs))
}
