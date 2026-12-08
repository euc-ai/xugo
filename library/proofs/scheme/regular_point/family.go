package regular_point

import (
	_ "embed"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/registry"
)

//go:embed regular_point.cnf.pb
var familyCNF []byte

var family = registry.NewFamily("scheme/regular_point", familyCNF).WithAbbrev(Abbrev{
	{Name: "rpScalars", Text: "restrict_ring(field_ring(L), k)"},
	{Name: "rpCurve", Text: "curve_over_line(L, k, t, A₀, A₁, A₀₁)"},
	{Name: "rpPoint", Text: "biaffine_regular_point(field_ring(L), k, A₀, A₁, A₀₁)"},
	{Name: "rpGenus", Text: "curve_genus(field_ring(L), k, A₀, A₁, A₀₁)"},
	{Name: "rpPoles", Text: "single_point_pole_space(field_ring(L), A₀, A₁, P)"},
	{Name: "rpPoleDim", Text: "λn:num. module_dim(«rpScalars», «rpPoles»(n))"},
	{Name: "rpPolePair", Text: "λn:num. " +
		"    monoid_pow(λX:prod(set(A), set(A)). λY:prod(set(A), set(A)). " +
		"            lattice_pair_mul(field_ring(L), A₀, A₁, X, Y), " +
		"        (A₀, A₁), " +
		"        lattice_pair_inverse(field_ring(L), A₀, A₁, P), " +
		"        n)"},
	{Name: "rpOrder", Text: "regular_point_order(field_ring(L), A₀, A₁, P)"},
	{Name: "rpEvaluation", Text: "regular_point_evaluation(field_ring(L), k, A₀, A₁)"},
	{Name: "overlap", Text: "restrict_ring(field_ring(L), A₀₁)"},
	{Name: "line", Text: "polynomial_image(field_ring(L), k, t)"},
	{Name: "localRing", Text: "point_local_ring(field_ring(L), A₀, A₁)"},
	{Name: "local", Text: "point_local_ring(field_ring(L), A₀, A₁, P)"},
	{Name: "maximal", Text: "ideal_span(restrict_ring(field_ring(L), «local»), point_ideal(A₀, P))"},
	{Name: "power", Text: "λn:int. signed_ideal_power(field_ring(L), «local», «maximal», n)"},
	{Name: "principalFinite", Text: "λU:set(A). λx:A. " +
		"    finite_dimensional(«rpScalars», " +
		"        quotient_module(restrict_module(regular_module(field_ring(L)), U), image(L.mul(x), U)))"},
	{Name: "sections", Text: "λn:num. fst(«rpPolePair»(n)) ∩ snd(«rpPolePair»(n))"},
	{Name: "poleInverse", Text: "lattice_pair_inverse(field_ring(L), A₀, A₁, «rpPolePair»(n))"},
	{Name: "zeros", Text: "lattice_pair_scale(f, «poleInverse»)"},
	{Name: "functions", Text: "restrict_ring(field_ring(L), K)"},
	{Name: "ringK", Text: "field_ring(restrict_field(L, K))"},
	{Name: "pointK", Text: "biaffine_regular_point(«functions», k, A₀, A₁, A₀₁)"},
	{Name: "orderK", Text: "regular_point_order(«functions», A₀, A₁)"},
	{Name: "pointM", Text: "biaffine_regular_point(restrict_ring(field_ring(L), M), k, B₀, B₁, B₀₁)"},
	{Name: "pullback", Text: "λQ:prod(set(A), set(A)). " +
		"    ({x:A | x ∈ A₀ ∧ σ(x) ∈ fst(Q)}, {x:A | x ∈ A₁ ∧ σ(x) ∈ snd(Q)})"},
	{Name: "unramified", Text: "λS:set(A). λB:set(A). ∀m:set(A). " +
		"    maximal_ideal(restrict_ring(field_ring(L), B), m) ∧ m ≠ {L.zero} ⇒ " +
		"    unramified_over(L, S, B, m)"},
})

// _LatticePair is the Go type of a pair of subsets of the field: a lattice
// pair, a point.
type _LatticePair = Prod[Set[A], Set[A]]
