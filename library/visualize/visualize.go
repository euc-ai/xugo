// Package visualize draws the corpus: the graphs a reader looks at, as
// against the index (library/index), which says what the corpus holds.
// It reads the index and nothing reads it back, so how a graph is
// chosen and laid out is settled here and changes here.
//
// Two graphs are drawn. Families is the family graph whole, every
// family on the row of its height (familygraph.go); Proof is a member's
// graph — a theorem's proof as the results it stands on (proofgraph.go),
// a definition as what it is built from and who uses it
// (definitiongraph.go). Each is computed in full, coordinates and all,
// and printed by `xugo query graph` as JSON.
//
// Site is the corpus to browse (site.go): two pages, the family graph's
// and a member's, and the files they paint — a graph's layout, and what
// is said of a family and of each of its units, held once. A page's
// script asks for its data, paints the graph and answers the pointer:
// what a node stands on and what stands on it, a search, a zoom. The
// files are served as they are asked for, or written to a directory to
// be published as they are.
//
// Beside a node a page shows what its chapter says: a family's README
// as far as its first section (readme.go), a member's statement and its
// gloss. A formula those words write in LaTeX is typeset as MathML
// before it reaches the page (tex.go).
package visualize

import (
	_ "embed"
	"fmt"
	"strconv"
)

//go:embed familygraph.html.tmpl
var familyGraphTemplate string

//go:embed proofgraph.html.tmpl
var proofGraphTemplate string

// narrativeTemplate is the page of a member that has a narrative: the
// member's page with the narrative where the graph is (narrative.go).
//
//go:embed narrative.html.tmpl
var narrativeTemplate string

// The narrative's page's two slots of its own: the tongue its questions
// and answers are shown in, empty for English, which the page's script
// reads to pick them from the narrative, and the links to the
// narrative's pages in its other tongues.
const (
	narrativeTongueSlot  = "<!--TONGUE-->"
	narrativeTonguesSlot = "<!--TONGUES-->"
)

// siteFragment is what the two pages share: the reading of the site's
// files, the links from a page to another, the search, with its style,
// the look of the top bar and the sidebar both pages hold, the sidebar
// a drawer a page takes in and brings out, and the card of the node
// under the pointer.
//
//go:embed site.html.tmpl
var siteFragment string

// A page template's two slots: a comment line saying where the page
// comes from, and what the pages share (siteFragment).
const (
	pageNoticeSlot = "<!--NOTICE-->"
	pageSharedSlot = "<!--SHARED-->"
)

// The slot of what the pages share where the ids of the units given a
// page of their own (Site.Own) are written, as a list the script reads
// as a value.
const siteOwnSlot = "/*OWN*/"

// A page template's two slots of its own: the head's lines that tell
// one page from another, its title among them, and the sidebar as
// written, which a member's own page (ownpage.go) and a family's own
// page (familypage.go) alone fill.
const (
	pageHeadSlot = "<!--HEAD-->"
	pageSideSlot = "<!--SIDE-->"
)

// round1 is the decimal of one place nearest x, a tie going to the even
// digit: the precision a drawing's coordinates are given in.
func round1(x float64) float64 {
	r, err := strconv.ParseFloat(strconv.FormatFloat(x, 'f', 1, 64), 64)
	if err != nil {
		panic(fmt.Sprintf("visualize: %v is no coordinate", x))
	}
	return r
}
