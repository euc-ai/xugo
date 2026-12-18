// Command proof_data_gen computes what a proof's narrative is written from:
// the data of a member's proof (library/proofdata), the outline of the
// proof as a narrative's watershed, and the analysis of the citations a
// writer asks about. Run from the module root. The linked registry
// supplies all direct citations.
//
//	go run -buildvcs=true ./library/cmd/proof_data_gen -o proof_data.json EtaleCohomologyOfCurve
//	go run -buildvcs=true ./library/cmd/proof_data_gen -outline narrative.json EtaleCohomologyOfCurve
//	go run -buildvcs=true ./library/cmd/proof_data_gen -edges <id>,<id> -input proof_data.json
package main

import (
	"encoding/json"
	"flag"
	"fmt"
	"os"
	"path/filepath"
	"strings"

	"github.com/euc-ai/xugo/library/index"
	"github.com/euc-ai/xugo/library/proofdag"
	"github.com/euc-ai/xugo/library/proofdata"
	_ "github.com/euc-ai/xugo/library/proofs"
	"github.com/euc-ai/xugo/library/visualize"
)

// writeFile writes a value as a file, whole or not at all.
func writeFile(name string, value any) error {
	dir := filepath.Dir(name)
	if err := os.MkdirAll(dir, 0755); err != nil {
		return err
	}
	f, err := os.CreateTemp(dir, ".narrate-*.json")
	if err != nil {
		return err
	}
	defer os.Remove(f.Name())
	err = json.NewEncoder(f).Encode(value)
	if closeErr := f.Close(); err != nil {
		return err
	} else if closeErr != nil {
		return closeErr
	}
	return os.Rename(f.Name(), name)
}

// list is a flag's comma-separated IDs.
func list(flag string) []string {
	var ids []string
	for _, id := range strings.Split(flag, ",") {
		if id = strings.TrimSpace(id); id != "" {
			ids = append(ids, id)
		}
	}
	return ids
}

// same says whether two paths name one file that is there.
func same(a, b string) bool {
	x, _ := os.Stat(a)
	y, _ := os.Stat(b)
	return x != nil && y != nil && os.SameFile(x, y)
}

func run() error {
	input := flag.String("input", "", "recompute from saved proof data or a {root,deps} graph, in place of MEMBER")
	out := flag.String("o", "", "write the proof's data to this file, or to stdout for -")
	limit := flag.Int("limit", 20, "preview rank cutoff, independent of discovery selection")
	outline := flag.String("outline", "", "write the proof's outline into this narrative as its watershed, keeping the narrative's texts; an option below that is not given is the one the narrative records")
	steps := flag.Int("steps", 90, "outline: the members of largest closure to keep, with the ties at the cut")
	landmarks := flag.Int("landmarks", 18, "outline: the doors under the steps to keep, those dominating most")
	streams := flag.Int("streams", 8, "outline: the most streams to cut the outline into")
	add := flag.String("add", "", "outline: full IDs of members to keep besides, comma-separated")
	drop := flag.String("drop", "", "outline: full IDs of members to leave out, comma-separated")
	edges := flag.String("edges", "", "print the analysis of every citation of or by these members, full IDs comma-separated")
	flag.Usage = func() {
		fmt.Fprintln(flag.CommandLine.Output(), "usage: proof_data_gen [-o proof_data.json] [-outline narrative.json] [-edges ID,ID] [-limit 20] (MEMBER | -input FILE)")
		flag.PrintDefaults()
	}
	flag.Parse()
	if *limit < 0 || (*input == "" && flag.NArg() != 1) || (*input != "" && flag.NArg() != 0) {
		flag.Usage()
		return fmt.Errorf("supply one source and a nonnegative preview limit")
	}
	if *input != "" && *out != "" && *out != "-" && same(*input, *out) {
		return fmt.Errorf("input and output must be distinct")
	}
	var data *proofdata.Data
	var err error
	if *input != "" {
		data, err = proofdata.FromFile(*input, *limit)
	} else {
		var c *index.Corpus
		if c, err = index.Load("library/proofs"); err == nil {
			data, err = proofdata.Of(c, flag.Arg(0), *limit)
		}
	}
	if err != nil {
		return err
	}
	summary := map[string]any{
		"schema": data.Schema, "revision": data.Revision, "modified": data.Modified,
		"root": data.Root, "graph_sha256": data.GraphSHA256, "counts": data.Counts, "discoveries": data.Discoveries.Counts,
	}
	if data.Members != nil {
		outside, cards := 0, 0
		for _, m := range data.Members {
			if !m.InProofDAG {
				outside++
			} else if m.Card {
				cards++
			}
		}
		summary["members"] = map[string]int{"texts": len(data.Members), "outside_proof_dag": outside, "cards": cards, "constants": len(data.Definitions.Constants)}
	}
	if *edges != "" {
		cited, err := data.Citations(list(*edges)...)
		if err != nil {
			return err
		}
		return json.NewEncoder(os.Stdout).Encode(map[string]any{"root": data.Root, "graph_sha256": data.GraphSHA256, "edge_guide": data.EdgeGuide, "edges": cited})
	}
	if *outline != "" {
		written, err := visualize.ReadNarrative(*outline)
		if err != nil && !os.IsNotExist(err) {
			return err
		}
		// A narrative is redrawn as it was drawn: an option the command
		// line does not give is the one the narrative records.
		with := proofdag.OutlineOptions{Steps: *steps, Landmarks: *landmarks, Streams: *streams, Add: list(*add), Drop: list(*drop)}
		if written != nil && written.Watershed.Outline != nil {
			was := written.Watershed.Outline
			given := map[string]bool{}
			flag.Visit(func(f *flag.Flag) { given[f.Name] = true })
			if !given["steps"] {
				with.Steps = was.Steps
			}
			if !given["landmarks"] {
				with.Landmarks = was.Landmarks
			}
			if !given["streams"] {
				with.Streams = was.Streams
			}
			if !given["add"] {
				with.Add = was.Add
			}
			if !given["drop"] {
				with.Drop = was.Drop
			}
		}
		drawn, err := data.Outline(with)
		if err != nil {
			return err
		}
		redrawn := visualize.Redrawn(written, drawn, with)
		if err := visualize.WriteNarrative(*outline, redrawn); err != nil {
			return err
		}
		ends := []map[string]any{}
		for i, s := range drawn.Streams {
			ends = append(ends, map[string]any{"ends_at": s.End, "members": s.Members, "title": redrawn.Watershed.Streams[i].Title,
				"described": redrawn.Watershed.Streams[i].Description != ""})
		}
		summary["outline"] = map[string]any{
			"output": *outline, "options": with, "members": len(drawn.Nodes), "steps": drawn.Steps, "closure_at_cut": drawn.Cut,
			"landmarks": drawn.Landmarks, "triangles": drawn.Triangles, "streams": ends,
		}
	}
	switch {
	case *out == "-" || *out == "" && *outline == "":
		return json.NewEncoder(os.Stdout).Encode(data)
	case *out != "":
		if err := writeFile(*out, data); err != nil {
			return err
		}
		summary["output"] = *out
	}
	return json.NewEncoder(os.Stdout).Encode(summary)
}

func main() {
	if err := run(); err != nil {
		fmt.Fprintln(os.Stderr, "proof_data_gen:", err)
		os.Exit(1)
	}
}
