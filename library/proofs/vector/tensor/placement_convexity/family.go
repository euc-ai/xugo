// family.go — the placement_convexity family manifest: the registry handle every
// member registers into, and the family's ONE shared recorded CNF cache.
//
//	XUGO_RECORD_FAMILY=placement_convexity.<Name> go test -count=1 -v -run '^TestRecordFamily$' ./library/integrity/gates/
//	XUGO_FAMILY_GC=vector/tensor/placement_convexity go test -count=1 -v -run '^TestRecordFamily$' ./library/integrity/gates/

package placement_convexity

import (
	_ "embed"

	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/placed_networks"
	"github.com/euc-ai/xugo/library/registry"
)

//go:embed placement_convexity.cnf.pb
var familyCNF []byte

// family is the family handle. The recorder derives
// placement_convexity/placement_convexity.cnf.pb from the name's basename, and the registered entry
// prefix is `placement_convexity.<Member>`.
//
// Its statements spell the terms of the exterior split as placed_networks
// writes them, and read that chapter's table.
var family = registry.NewFamily("vector/tensor/placement_convexity", familyCNF).WithOuterAbbrev(
	placed_networks.ChapterAbbrev).WithAbbrev(Abbrev{
	// The endpoint configuration X: the marks of K in X at their second
	// endpoint b, the other marks at their first endpoint a, and the indices
	// that are no marks at x.
	{Name: "place", Text: "λX:set(num). λj:num. COND(j ∈ K, COND(j ∈ X, b(j), a(j)), x(j))"},
	// The product law on the subsets of L: each point j of L in the random
	// set with probability t(j), independently.
	{Name: "productLaw", Text: "λL:set(num). λX:set(num). " +
		"    real_product(X, t) * real_product(L ∖ X, λi:num. &1 - t(i))"},
	// The difference of the table N along the mark j at X lies in j's
	// window, from lo(j) to lo(j) + wd(j).
	{Name: "windowed", Text: "λN:(set(num) → real). λj:num. λX:set(num). " +
		"    lo(j) ≤ N(X) - N(insert(j, X)) ∧ N(X) - N(insert(j, X)) ≤ lo(j) + wd(j)"},
	// The table N capped along the mark i at c: lowered where i is absent
	// just enough that its difference along i is at most c. And N floored
	// at c: lowered where i is present just enough that the difference is
	// at least c.
	{Name: "capped", Text: "λN:(set(num) → real). λc:real. λX:set(num). " +
		"    COND(i ∈ X, N(X), min(N(X), N(insert(i, X)) + c))"},
	{Name: "floored", Text: "λN:(set(num) → real). λc:real. λX:set(num). " +
		"    COND(i ∈ X, min(N(X), N(X ∖ {i}) - c), N(X))"},
	// The table N tightened along the mark i, its difference along i
	// clamped into [−D, D].
	{Name: "tightened", Text: "λX:set(num). " +
		"    COND(i ∈ X, min(N(X), N(X ∖ {i}) + D), min(N(X), N(insert(i, X)) + D))"},
	// A mark's error after m splits of a window of width v: the window
	// halved m times, and twice the slack d(a(j), b(j))·log₂ 3 / n the
	// splits add, times 1 − 2^(−m).
	{Name: "error", Text: "λv:real. λm:num. λj:num. " +
		"    v * real_inv(&2) ^ m + " +
		"    &2 * price_distance(R, H, a(j), b(j)) * log(&3) / log(&2) / &n * (&1 - real_inv(&2) ^ m)"},
})
