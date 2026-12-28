// family.go — the simultaneous_restriction family manifest: the registry handle every
// member registers into and the family's recorded CNF cache.

package simultaneous_restriction

import (
	_ "embed"

	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/registry"
)

//go:embed simultaneous_restriction.cnf.pb
var familyCNF []byte

// family is the family handle. Its statements write `&` for the embedding of
// the natural numbers into the real line, and its table names, with a comment
// at each entry, the terms its statements share.
var family = registry.NewFamily(
	"vector/tensor/simultaneous_restriction", familyCNF).WithCoerceDomain(
	RealDomain).WithAbbrev(Abbrev{
	{Name: "integral", Text: "{ξ:A | ξ ∈ K.carrier ∧ (ξ = K.zero ∨ ν(ξ) ≤ &0)}"},
	// At one index the family may stay fixed or take an integral site map.
	{Name: "integralStep", Text: "λX Y:site_tensor(A, B). " +
		"∃s:B. " +
		"∃L:set(num → num). " +
		"∃M:((num → num) → (num → num) → A). " +
		"    s ∈ S ∧ " +
		"    finite(L) ∧ " +
		"    (∀u v:(num → num). M(u, v) ∈ «integral») ∧ " +
		"    X = site_map(field_ring(K), s, L, M, Y)"},
	{Name: "singletonStep", Text: "λX Y:(num → site_tensor(A, B)). " +
		"    (∀e:num. e ∈ {0} ⇒ X(e) = Y(e)) ∨ " +
		"    (∃s:B. ∃L:set(num → num). ∃M:((num → num) → (num → num) → A). " +
		"        s ∈ S ∧ " +
		"        finite(L) ∧ " +
		"        (∀u v:(num → num). M(u, v) ∈ K.carrier ∧ (M(u, v) = K.zero ∨ ν(M(u, v)) ≤ &0)) ∧ " +
		"        (∀e:num. e ∈ {0} ⇒ X(e) = site_map(field_ring(K), s, L, M, Y(e))))"},
	// One step of two families over E: no change on E, or one integral site map at a site of S
	// applied to every member.
	{Name: "familyStep", Text: "λU V:(D → site_tensor(A, B)). " +
		"    (∀e:D. e ∈ E ⇒ U(e) = V(e)) ∨ " +
		"    (∃s:B. ∃L:set(num → num). ∃M:((num → num) → (num → num) → A). " +
		"        s ∈ S ∧ " +
		"        finite(L) ∧ " +
		"        (∀u v:(num → num). M(u, v) ∈ K.carrier ∧ (M(u, v) = K.zero ∨ ν(M(u, v)) ≤ &0)) ∧ " +
		"        (∀e:D. e ∈ E ⇒ U(e) = site_map(field_ring(K), s, L, M, V(e))))"},
	// A packed label read back leg by leg; a label of the product of the two factors' groupings
	// merged into a choice of W's labels, the leg ρ(j) reading the first half at j and every other
	// leg the second half; and a label of W grouped at a site split into a label of the product.
	{Name: "unpack", Text: "λp:(num → num). λi:num. λk:num. p(num_pair(i, k))"},
	// The sites of a juxtaposition: its first m legs placed by v, the others by w, shifted back.
	{Name: "sites", Text: "λj:num. COND(j < m, v(j), w(j - m))"},
	// T with the site b renamed τ(b), for τ with inverse ρ: at c the labels of T at ρ(c), and at a
	// choice z the coefficient of T at the choice z ∘ τ.
	{Name: "renamed", Text: "λT:site_tensor(A, B). " +
		"    site_tensor_of(λc:C. T.labels(ρ(c)), λz:(C → num → num). T.coeff(λb:B. z(τ(b))))"},
	// One or zero of K as a statement holds or not.
	{Name: "bit", Text: "λp:bool. COND(p, field_ring(K).one, field_ring(K).zero)"},
	// A label that pairs two labels carries the first at its even places and the second at its odd
	// places; a word of such labels read site by site in its halves.
	{Name: "even", Text: "λw:(num → num). λk:num. w(2 * k)"},
	{Name: "odd", Text: "λw:(num → num). λk:num. w(2 * k + 1)"},
	{Name: "evens", Text: "λx:(B → num → num). λt:B. «even»(x(t))"},
	{Name: "odds", Text: "λx:(B → num → num). λt:B. «odd»(x(t))"},
})
