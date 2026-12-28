// family.go — the cone_probe family manifest: the registry handle every
// member registers into and the family's recorded CNF cache.

package cone_probe

import (
	_ "embed"

	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/registry"
)

//go:embed cone_probe.cnf.pb
var familyCNF []byte

// family is the family handle. Its statements write `&` for the embedding of
// the natural numbers into the real line, and its table names the old part of
// an assignment x of a context C with a probe attached, x read along the
// identity on the variables of C; an assignment y of the seeds of a probe F
// with the letter a set at the port, and the seeds of F as a context with the
// port fixed at the letter a; the labels of the one leg of a tap on the group
// X, the number labels of its letters, and the labels of the two legs of a
// pair of taps.
var family = registry.NewFamily("vector/tensor/cone_probe", familyCNF).WithCoerceDomain(
	RealDomain).WithAbbrev(Abbrev{
	{Name: "old", Text: "λx:(num → num). cone_assignment_pull(C.arity, λi:num. i, x)"},
	{Name: "withPort", Text: "λa:num. λy:(num → num). λi:num. COND(i = 0, a, y(i - 1))"},
	{Name: "seedsAt", Text: "λa:num. " +
		"    cone_context_of(F.context.arity - 1, " +
		"        λi:num. F.context.alphabet(i + 1), " +
		"        λi:num. F.context.sector(i + 1), " +
		"        F.context.legs, " +
		"        F.context.site, " +
		"        λy:(num → num). F.context.body(«withPort»(a, y)))"},
	{Name: "letters", Text: "λj:num. COND(j < 1, {number_label(c) | c | c ∈ X.carrier}, {λn:num. 0})"},
	{Name: "pairLetters", Text: "λj:num. COND(j < 1, «letters»(j), «letters»(j - 1))"},
})
