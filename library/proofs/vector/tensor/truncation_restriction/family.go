// family.go — the truncation_restriction family manifest: the registry handle every
// member registers into and the family's recorded CNF cache.

package truncation_restriction

import (
	_ "embed"

	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/registry"
)

//go:embed truncation_restriction.cnf.pb
var familyCNF []byte

// family is the family handle. Its statements write `&` for the embedding of
// the natural numbers into the real line, and its table names, with a comment
// at each entry, the terms its statements share.
var family = registry.NewFamily("vector/tensor/truncation_restriction", familyCNF).WithCoerceDomain(
	RealDomain).WithAbbrev(Abbrev{
	// A tensor W on numbered legs that reads one factor on its legs ρ(j), j < m, and another on the
	// rest: those legs, and a choice of W's labels cut into the first factor's, read at the legs
	// ρ(j), and the other factor's, the rest.
	{Name: "factorLegs", Text: "image(ρ, {j:num | j < m})"},
	{Name: "first", Text: "λy:(num → num → num). λj:num. COND(j < m, y(ρ(j)), λk:num. 0)"},
	{Name: "rest", Text: "λy:(num → num → num). λi:num. COND(i ∈ «factorLegs», λk:num. 0, y(i))"},
	// A packed label read back leg by leg; a label of the product of the two factors' groupings
	// merged into a choice of W's labels, the leg ρ(j) reading the first half at j and every other
	// leg the second half; and a label of W grouped at a site split into a label of the product.
	{Name: "unpack", Text: "λp:(num → num). λi:num. λk:num. p(num_pair(i, k))"},
	{Name: "merged", Text: "λx:(num → num). λi:num. " +
		"    COND(i ∈ «factorLegs», " +
		"        «unpack»(λk:num. x(2 * k), inverse_on({j:num | j < m}, ρ, i)), " +
		"        «unpack»(λk:num. x(2 * k + 1), i))"},
	{Name: "split", Text: "λx:(num → num). " +
		"    label_pair(label_pack(«first»(«unpack»(x))), label_pack(«rest»(«unpack»(x))))"},
	// The other factor of W(e) at the level n: W(e)'s other legs truncated at n, with coefficient
	// G(e), and its grouping at t; U(φ(e)) truncated at r and grouped at v times it; and W(e) and
	// W'(e) truncated and grouped at t.
	{Name: "otherLabels", Text: "λn:num. λe:Z. λi:num. " +
		"    COND(i ∈ «factorLegs», {λk:num. 0}, site_truncate(field_ring(K), n, W(e)).labels(i))"},
	{Name: "otherFactor", Text: "λn:num. λe:Z. " +
		"    site_tensor_of(«otherLabels»(n, e), " +
		"        λy:(num → num → num). COND(∀i:num. y(i) ∈ «otherLabels»(n, e, i), G(e, y), K.zero))"},
	{Name: "groupedOther", Text: "λn:num. λe:Z. site_group(field_ring(K), «otherFactor»(n, e), t)"},
	{Name: "sourceProduct", Text: "λr n:num. λe:Z. " +
		"    site_product(field_ring(K), " +
		"        site_group(field_ring(K), site_truncate(field_ring(K), r, U(φ(e))), v), " +
		"        «groupedOther»(n, e))"},
	{Name: "sourceGroup", Text: "λc:num. λe:Z. " +
		"    site_group(field_ring(K), site_truncate(field_ring(K), c, W(e)), t)"},
	{Name: "targetGroup", Text: "λn:num. λe:Z. " +
		"    site_group(field_ring(K), site_truncate(field_ring(K), n, W'(e)), t)"},
	// The sites of a juxtaposition: its first m legs placed by v, the others by w, shifted back.
	{Name: "sites", Text: "λj:num. COND(j < m, v(j), w(j - m))"},
	// T with the site b renamed τ(b), for τ with inverse ρ: at c the labels of T at ρ(c), and at a
	// choice z the coefficient of T at the choice z ∘ τ.
	{Name: "renamed", Text: "λT:site_tensor(A, B). " +
		"    site_tensor_of(λc:C. T.labels(ρ(c)), λz:(C → num → num). T.coeff(λb:B. z(τ(b))))"},
})
