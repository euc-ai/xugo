package gates

import (
	"regexp"
	"strings"
	"testing"

	"github.com/stretchr/testify/require"

	"github.com/euc-ai/xugo/library/index"
)

// A THEOREM'S DESCRIPTION IS WORDS. What a member's chapter says it is
// (index.Corpus.Description) — its doc comment, or for a member its
// chapter file leaves uncommented its row in the README's members
// table — is what the corpus's pages set beside its statement, and the
// statement is set there already, in the corpus's spelling. A theorem's
// description that is its formula again says nothing the page does not:
// one that writes a constant of the corpus applied, `name(…)`, in a code
// span or out of one, and holds no two words side by side, is that
// formula. Say in words what the theorem states, in the doc comment or
// in the row. A notation the corpus does not spell (G ⊥ H | K) is not
// its formula and is not read; a definition's description, its
// constant and type, is not read either.
func TestLintTheoremDescriptions(t *testing.T) {
	c, err := index.Load(corpusRoot)
	if err != nil {
		t.Fatal(err)
	}
	defined := func(name string) bool { return c.DefinitionOf(name) != nil }
	read := 0
	for _, m := range c.Members {
		if !lintReadsFamily(t, m.Family) {
			continue
		}
		if m.Kind != "theorem" && m.Kind != "card" && m.Kind != "postulate" {
			continue
		}
		d, err := c.Description(m)
		if err != nil {
			t.Fatal(err)
		}
		read++
		if formulaAlone(d, defined) {
			t.Errorf("%s (%s): its description is its formula again — %q. The pages set the statement beside it: "+
				"say in words what it states, in the member's doc comment or its README row.", m.ID, m.Source, d)
		}
	}
	if wholeCorpus(t) && read == 0 {
		t.Fatalf("read no theorem's description under %q", corpusRoot)
	}
}

var (
	// descriptionApplied is a name written applied, the character
	// before it no part of a name.
	descriptionApplied = regexp.MustCompile(`(?:^|[^\p{L}\p{N}_.])([A-Za-z_][A-Za-z0-9_]*)\(`)
	// descriptionWords are two words side by side, as prose has them
	// and a formula, which applies with parentheses, does not.
	descriptionWords = regexp.MustCompile(`(?:^|[^\p{L}\p{N}_.])[A-Za-z]{2,}\s+[A-Za-z]{2,}(?:$|[^\p{L}\p{N}_(])`)
)

// formulaAlone says whether a description is a formula of the corpus
// and nothing else: it writes a constant applied, defined saying which
// names are constants, and no two words side by side.
func formulaAlone(description string, defined func(string) bool) bool {
	text := strings.ReplaceAll(description, "`", "")
	if descriptionWords.MatchString(text) {
		return false
	}
	for _, m := range descriptionApplied.FindAllStringSubmatch(text, -1) {
		if defined(m[1]) {
			return true
		}
	}
	return false
}

// formulaAlone finds a formula, bare or quoted, and passes over words
// around one, a notation the corpus does not spell and a variable
// applied.
func TestFormulaAlone(t *testing.T) {
	defined := func(name string) bool { return name == "measure_on" || name == "image" || name == "scm_do" }
	for _, c := range []struct {
		description string
		alone       bool
	}{
		{"measure_on(Ω, G, μ)", true},
		{"`scm_do(M, ∅, x) = M`", true},
		{"⋂image(a, 𝕌) ∈ S", true},
		{"∃Y:(A → real). measure_on(Ω, S, λx:A. Y(x))", true},
		{"a restriction of a measure is a measure: `measure_on(Ω, G, μ)`", false},
		{"Every finite-base model has N=1+image(a,b).", false},
		{"G ⊥ H | K ⇔ G ⊥ σ(H ∪ K) | K", false},
		{"f(x) = g(x)", false},
		{"", false},
	} {
		require.Equal(t, c.alone, formulaAlone(c.description, defined), c.description)
	}
}
