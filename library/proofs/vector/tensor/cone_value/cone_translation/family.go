// family.go — the cone_translation family manifest: the registry handle every
// member registers into and the family's recorded CNF cache.

package cone_translation

import (
	_ "embed"

	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/real/real_ring"
	"github.com/euc-ai/xugo/library/registry"
)

//go:embed cone_translation.cnf.pb
var familyCNF []byte

// family is the family handle. Its statements write `&` for the embedding of
// the natural numbers into the real line; the instance binds the module
// chapters' components to the real ring's, so the dot product of two points of
// the plane reads `⟪u, v⟫_2`; and its table names the integral
// elements of a field K under ν, the negative of a valuation: zero and the
// elements where ν is at most zero, those of valuation at least zero; and the
// ring they form; the body of a context C at an assignment x truncated at the
// level n; the reference context of the variables of C with every leg at u, and
// it beside the summed bodies of C at u; that product's body at x truncated at
// n + 1; the owner of a choice t of labels at the level n, an assignment whose
// body truncated at n + 1 is not zero at t, if any, every such assignment being
// it (the level is n + 1 because a product's truncation is the two truncations
// side by side from the level one on); and the choice t lifted by the letters
// of x, x's letters on the taps and t on the legs after them.
var family = registry.NewFamily("vector/tensor/cone_value/cone_translation", familyCNF).
	WithInstance(comm_ring.CommRing, real_ring.CommRing).
	WithCoerceDomain(RealDomain).
	WithAbbrev(Abbrev{
		{Name: "integral", Text: "{ξ:A | ξ ∈ K.carrier ∧ (ξ = K.zero ∨ ν(ξ) ≤ &0)}"},
		{Name: "integers", Text: "restrict_ring(field_ring(K), «integral»)"},
		{Name: "truncated", Text: "λn:num. λx:(num → num). site_truncate(field_ring(K), n, C.body(x))"},
		{Name: "reference", Text: "cone_reference(K, C.alphabet, C.sector, C.arity, u)"},
		{Name: "product", Text: "cone_product(K, «reference», cone_sum(K, C, u))"},
		{Name: "source", Text: "λn:num. λx:(num → num). " +
			"    site_truncate(field_ring(K), n + 1, «product».body(x))"},
		{Name: "owner", Text: "λn:num. λt:(num → num → num). εy:(num → num). " +
			"    y ∈ cone_assignments(C) ∧ " +
			"    (∀z:(num → num). z ∈ cone_assignments(C) ∧ «truncated»(n + 1, z).coeff(t) ≠ K.zero ⇒ z = y)"},
		{Name: "lifted", Text: "λx:(num → num). λt:(num → num → num). λj:num. " +
			"    COND(j < C.arity, number_label(x(j)), t(j - C.arity))"},
	})
