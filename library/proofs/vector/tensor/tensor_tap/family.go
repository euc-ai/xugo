// family.go — the tensor_tap family manifest: the registry handle every
// member registers into and the family's recorded CNF cache.

package tensor_tap

import (
	_ "embed"

	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/registry"
)

//go:embed tensor_tap.cnf.pb
var familyCNF []byte

// family is the family handle. Its statements write `&` for the embedding of the natural numbers
// into the real line, and its table names the integral elements of a field K under ν, the negative of
// a valuation: zero and the elements where ν is at most zero, those of valuation at least zero; and
// the ring they form; the sum modulo q of two letters; the condition under which a choice of labels
// carries a one-time pad of a tensor T on the legs below m, and the padded tensor itself; T with k
// taps of g, and the condition its coefficient reads; the points of the path from a to b in n steps.
var family = registry.NewFamily("vector/tensor/tensor_tap", familyCNF).WithCoerceDomain(
	RealDomain).WithAbbrev(Abbrev{
	{Name: "integral", Text: "{ξ:A | ξ ∈ K.carrier ∧ (ξ = K.zero ∨ ν(ξ) ≤ &0)}"},
	{Name: "integers", Text: "restrict_ring(field_ring(K), «integral»)"},
	// h + c reduced modulo q, for h and c below q.
	{Name: "cycle", Text: "λh c:num. COND(h + c < q, h + c, h + c - q)"},
	// The padded condition at a choice y, for a value g of the choices of labels of T cut at m and legs
	// of T at the sites z(j): a pad letter d below q with g + d modulo q at m and d on every index
	// m + 1 + j with z(j) in Z, and the empty label on the other indices past m.
	{Name: "padCondition", Text: "λy:(num → num → num). " +
		"    (∃d:num. " +
		"        d < q ∧ " +
		"        y(m) = number_label(«cycle»(g(λj:num. COND(j < m, y(j), λk:num. 0)), d)) ∧ " +
		"        (∀j:num. j < m ∧ z(j) ∈ Z ⇒ y(m + 1 + j) = number_label(d))) ∧ " +
		"    (∀j:num. m < j ∧ ¬(j < m + 1 + m ∧ z(j - (m + 1)) ∈ Z) ⇒ y(j) = λk:num. 0)"},
	// T beside a one-time pad of q letters: the index m carries the q letters, and so does each index
	// m + 1 + j with z(j) in Z, the other indices past m the empty label; the coefficient is T's at
	// the choice cut at m where the padded condition holds, and zero elsewhere.
	{Name: "padded", Text: "site_tensor_of(λj:num. " +
		"        COND(j < m, " +
		"            T.labels(j), " +
		"            COND(j = m ∨ (m < j ∧ j < m + 1 + m ∧ z(j - (m + 1)) ∈ Z), " +
		"                number_labels(q), " +
		"                {λk:num. 0})), " +
		"    λy:(num → num → num). " +
		"        COND(«padCondition»(y), T.coeff(λj:num. COND(j < m, y(j), λk:num. 0)), K.zero))"},
	// T with k taps of g, on the legs m to m + k - 1.
	{Name: "tapped", Text: "λk:num. site_tapped(field_ring(K), m, q, k, T, g)"},
	// The k taps of g past the legs of a tensor on the indices below m, on the indices m to m + k - 1,
	// carry the label of g at the choice cut at m, and the empty label lies past them.
	{Name: "tapCondition", Text: "λk:num. λy:(num → num → num). " +
		"    (∀r:num. r < k ⇒ y(m + r) = number_label(g(label_cut(m, y)))) ∧ " +
		"    (∀j:num. m + k ≤ j ⇒ y(j) = λl:num. 0)"},
	// The point i/n of the way from a to b.
	{Name: "path", Text: "λi:num. λl:num. a(l) + &i / &n * (b(l) - a(l))"},
})
