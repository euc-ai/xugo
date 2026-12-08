package vec_critical_point

import (
	_ "embed"

	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/real/real_ring"
	"github.com/euc-ai/xugo/library/proofs/vector/euclidean_topology"
	"github.com/euc-ai/xugo/library/registry"
)

//go:embed vec_critical_point.cnf.pb
var familyCNF []byte

// family is the family handle, bound to the real ring as the euclidean
// chapters are. It reads euclidean_topology's table for `«append»(x, t)`,
// the n-vector x with t put at coordinate n. Its own table names
// «criticalValues»(n, m, U, f), the image of the critical points of f in U;
// «sardAt»(n, m), Sard's theorem for smooth maps from open subsets of ℝⁿ
// into ℝᵐ; «onto»(n, m, P), that the matrix P maps the n-vectors onto the
// m-vectors; «vanishes»(n, m, F, k, x), that the ordered partials of
// positive order at most k of the first m coordinates of F, along letters
// below n, vanish at x; and «vanishingTo»(n, m, U, F, k), the points of U
// where they do.
var family = registry.NewFamily("vector/vec_critical_point", familyCNF).
	WithInstance(comm_ring.CommRing, real_ring.CommRing).
	WithCoerceDomain(RealDomain).
	WithOuterAbbrev(euclidean_topology.ChapterAbbrev).
	WithAbbrev(Abbrev{
		{Name: "criticalValues", Text: "λn:num. " +
			"λm:num. " +
			"λU:set(num → real). " +
			"λf:((num → real) → num → real). " +
			"    image(f, {x:num → real | x ∈ U ∧ vec_critical_point⟨n, m⟩(f, x)})"},
		{Name: "sardAt", Text: "λn:num. λm:num. ∀W:set(num → real). ∀G:((num → real) → num → real). " +
			"    W ∈ euclidean_topology(n) ∧ vec_smooth_map_on⟨n, m⟩(W, G) ⇒ " +
			"    vec_null_set⟨m⟩(«criticalValues»(n, m, W, G))"},
		{Name: "onto", Text: "λn:num. λm:num. λP:(num → num → real). ∀y:(num → real). " +
			"    vec⟨m⟩(y) ⇒ ∃v:(num → real). vec⟨n⟩(v) ∧ matrix_act⟨n⟩(P, v) = y"},
		{Name: "vanishes", Text: "λn:num. " +
			"λm:num. " +
			"λF:((num → real) → num → real). " +
			"λk:num. " +
			"λx:(num → real). " +
			"∀i h:num. " +
			"∀w:(num → num). " +
			"    i < m ∧ 0 < h ∧ h ≤ k ∧ (∀j:num. j < h ⇒ w(j) < n) ⇒ " +
			"    ordered_partial_derivative(λz:(num → real). F(z, i), h, w, x) = &0"},
		{Name: "vanishingTo", Text: "λn:num. " +
			"λm:num. " +
			"λU:set(num → real). " +
			"λF:((num → real) → num → real). " +
			"λk:num. " +
			"    {x:num → real | x ∈ U ∧ «vanishes»(n, m, F, k, x)}"},
	})
