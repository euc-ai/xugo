// family.go — the probe_lattice family manifest: the registry handle every
// member registers into and the family's recorded CNF cache.

package probe_lattice

import (
	_ "embed"

	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/registry"
)

//go:embed probe_lattice.cnf.pb
var familyCNF []byte

// family is the family handle. Its statements write `&` for the embedding of
// the natural numbers into the real line, and its table names the old part of
// an assignment x of a context C with a probe attached, x on the variables of
// C; the transfer of the probe B under α with the upper bound F, and the two
// parts of an assignment z of it, on B's variables and on F's (the port less
// the image of the witness, then F's seeds); the two parts of an assignment x
// of the join of F and a second probe, on F's variables and on the second
// probe's (the port, then its seeds); the labels of the one leg of a tap on the
// group X, the number labels of its letters, and the labels of the two legs of
// a pair of taps.
var family = registry.NewFamily("vector/tensor/probe_lattice", familyCNF).WithCoerceDomain(
	RealDomain).WithAbbrev(Abbrev{
	{Name: "old", Text: "λx:(num → num). cone_assignment_pull(C.arity, λi:num. i, x)"},
	{Name: "transfer", Text: "probe_transfer(K, α, B, F)"},
	{Name: "transferFirst", Text: "λz:(num → num). λi:num. COND(i < B.context.arity, z(i + 1), 0)"},
	{Name: "transferSecond", Text: "λz:(num → num). λi:num. " +
		"    COND(i = 0, F.group(0).mul(z(0), F.group(0).inv(α(z(1)))), z(B.context.arity + i))"},
	{Name: "joinFirst", Text: "λx:(num → num). λi:num. COND(i < F.context.arity, x(i), 0)"},
	{Name: "joinSecond", Text: "λx:(num → num). λi:num. COND(i = 0, x(0), x(F.context.arity + i - 1))"},
	{Name: "letters", Text: "λj:num. COND(j < 1, {number_label(c) | c | c ∈ X.carrier}, {λn:num. 0})"},
	{Name: "pairLetters", Text: "λj:num. COND(j < 1, «letters»(j), «letters»(j - 1))"},
})
