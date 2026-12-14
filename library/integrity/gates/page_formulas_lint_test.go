package gates

import (
	"path"
	"testing"

	"github.com/euc-ai/xugo/library/index"
	"github.com/euc-ai/xugo/library/visualize"
)

// THE PAGES SET EVERY FORMULA A CHAPTER WRITES FOR THEM. The corpus
// browser (`xugo browse`, library/visualize) sets beside a family its
// gloss, the tail of its README's title line, and its README's
// introduction, and beside each unit its description, the doc comment
// or else the README row (index.Corpus.Description). A formula there in
// LaTeX is typeset as MathML before it reaches the page, by a reader
// that knows the LaTeX library/visualize/tex.go lists and no more. A
// formula it does not know is not drawn wrong: the page answers with an
// error instead, and a family's gloss and introduction are set on the
// family graph, the page every other is opened from. GitHub typesets
// more, so a README that reads well there can still empty the browser.
//
// The lint reads each family as the pages read it
// (visualize.TypesetFamily) and names the text, the formula and what
// the reader refused in it. The population is every registered family,
// the scope's under XUGO_LINT_SCOPE.
func TestLintPageFormulas(t *testing.T) {
	c, err := index.Load(corpusRoot)
	if err != nil {
		t.Fatal(err)
	}
	read := 0
	for _, f := range c.Families {
		if !lintReadsFamily(t, f.Name) {
			continue
		}
		read++
		for _, err := range visualize.TypesetFamily(c, f) {
			t.Errorf("%s (family %s): %v.\n"+
				"    The corpus browser typesets a formula with library/visualize/tex.go, which knows the "+
				"LaTeX it lists and no more, and a page holding one it cannot set fails. Write the formula with "+
				"commands the reader knows (`\\to` for an arrow, words for its label), or teach the reader the "+
				"command in tex.go, with its case in tex_test.go.",
				path.Join("library/proofs", f.Readme), f.Name, err)
		}
	}
	if wholeCorpus(t) && read == 0 {
		t.Fatalf("read no family under %q", corpusRoot)
	}
}
