package curve_zeta

import (
	_ "embed"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/scheme/smooth_curve_riemann_roch"
	"github.com/euc-ai/xugo/library/registry"
	"github.com/euc-ai/xugo/prover/proof"
)

//go:embed curve_zeta.cnf.pb
var familyCNF []byte

// _LatticePair is the Go type of a pair of subsets of the field: a lattice pair,
// an invertible pair or a closed point.
type _LatticePair = Prod[Set[A], Set[A]]

// _Class is the Go type of a divisor class, a set of lattice pairs.
type _Class = Set[_LatticePair]

// _Divisor is the Go type of a closed divisor, an integer at each lattice pair.
type _Divisor = Fun[_LatticePair, Int]

// family is the family handle. A member that reads extension counts binds the
// curve once, ∀X:geometric_curve_on(A), its function field inside the
// algebraically closed X.ambient, and the table's unprefixed names read X's
// parts; a "pair" is a lattice pair. A member that needs no closed field states
// the curve at one field L, in smooth_curve's «sc…» names.
var family = registry.NewFamily("scheme/curve_zeta", familyCNF).WithCoerceDomain(
	proof.RealDomain).WithOuterAbbrev(
	smooth_curve_riemann_roch.ChapterAbbrev).WithAbbrev(Abbrev{
	{Name: "scGenus", Text: "curve_genus(field_ring(L), k, A₀, A₁, A₀₁)"},
	{Name: "scEffective", Text: "curve_effective_count(field_ring(L), k, A₀, A₁, A₀₁)"},
	{Name: "scZeta", Text: "λn:num. «scEffective»(n)"},
	{Name: "scIndex", Text: "curve_divisor_index(field_ring(L), k, A₀, A₁, A₀₁)"},
	{Name: "scClasses", Text: "curve_degree_classes(field_ring(L), k, A₀, A₁, A₀₁)"},
	{Name: "scPicZero", Text: "curve_pic_zero(field_ring(L), k, A₀, A₁, A₀₁)"},
	{Name: "scPoints", Text: "{P:prod(set(A), set(A)) | «scPoint»(P)}"},
	{Name: "scClass", Text: "λD:(prod(set(A), set(A)) → int). " +
		"    curve_pair_class(field_ring(L), «scPair»(D))"},
	{Name: "scEffectiveInClass", Text: "λc:set(prod(set(A), set(A))). " +
		"    {E:prod(set(A), set(A)) → int | " +
		"        «scDivisor»(E) ∧ (∀P:prod(set(A), set(A)). int_of_num(0) ≤ E(P)) ∧ «scClass»(E) = c}"},
	{Name: "scOfDegree", Text: "λn:int. " +
		"    {E:prod(set(A), set(A)) → int | " +
		"        «scDivisor»(E) ∧ (∀P:prod(set(A), set(A)). int_of_num(0) ≤ E(P)) ∧ «scDegree»(E) = n}"},
	{Name: "scPairDegree", Text: "curve_degree(field_ring(L), k, A₀, A₁, A₀₁)"},
	{Name: "functionRing", Text: "restrict_ring(field_ring(X.ambient), X.functions)"},
	{Name: "genus", Text: "curve_genus(«functionRing», X.constants, X.chart0, X.chart1, X.overlap)"},
	{Name: "numerator", Text: "curve_zeta_numerator(«functionRing», " +
		"    X.constants, " +
		"    X.chart0, " +
		"    X.chart1, " +
		"    X.overlap)"},
	{Name: "effective", Text: "curve_effective_count(«functionRing», " +
		"    X.constants, " +
		"    X.chart0, " +
		"    X.chart1, " +
		"    X.overlap)"},
	{Name: "zeta", Text: "λn:num. «effective»(n)"},
	{Name: "complexZeta", Text: "λn:num. complex_of_real(real_of_int(«effective»(int_of_num(n))))"},
	{Name: "count", Text: "curve_extension_count(field_ring(X.ambient), " +
		"    X.constants, " +
		"    X.chart0, " +
		"    X.chart1, " +
		"    X.overlap)"},
	{Name: "q", Text: "int_of_num(card(X.constants))"},
	{Name: "index", Text: "curve_divisor_index(«functionRing», " +
		"    X.constants, " +
		"    X.chart0, " +
		"    X.chart1, " +
		"    X.overlap)"},
	{Name: "classes", Text: "curve_degree_classes(«functionRing», " +
		"    X.constants, " +
		"    X.chart0, " +
		"    X.chart1, " +
		"    X.overlap)"},
	{Name: "picZero", Text: "curve_pic_zero(«functionRing», " +
		"    X.constants, " +
		"    X.chart0, " +
		"    X.chart1, " +
		"    X.overlap)"},
	{Name: "classPowerSum", Text: "λd:int. " +
		"    («q» - int_of_num(1)) * «effective»(d) + int_of_num(card(«picZero»))"},
	{Name: "point", Text: "curve_closed_point(«functionRing», X.chart0, X.chart1, X.overlap)"},
	{Name: "points", Text: "{P:prod(set(A), set(A)) | «point»(P)}"},
	{Name: "pointDegree", Text: "curve_closed_degree(«functionRing», X.constants, X.chart0, X.chart1)"},
	{Name: "divisor", Text: "closed_divisor(«functionRing», X.chart0, X.chart1, X.overlap)"},
	{Name: "pair", Text: "closed_divisor_pair(«functionRing», X.chart0, X.chart1, X.overlap)"},
	{Name: "degree", Text: "closed_divisor_degree(«functionRing», X.constants, X.chart0, X.chart1)"},
	{Name: "class", Text: "λD:(prod(set(A), set(A)) → int). " +
		"    curve_pair_class(«functionRing», «pair»(D))"},
	{Name: "effectiveInClass", Text: "λc:set(prod(set(A), set(A))). " +
		"    {E:prod(set(A), set(A)) → int | " +
		"        «divisor»(E) ∧ (∀P:prod(set(A), set(A)). int_of_num(0) ≤ E(P)) ∧ «class»(E) = c}"},
	{Name: "sections", Text: "λD:(prod(set(A), set(A)) → int). " +
		"    module_dim(restrict_ring(field_ring(X.ambient), X.constants), " +
		"        lattice_pair_h0(restrict_module(regular_module(field_ring(X.ambient)), X.functions), " +
		"            «pair»(D)))"},
	{Name: "reciprocalRoots", Text: "λa:(num → complex). " +
		"    curve_reciprocal_roots(«functionRing», X.constants, X.chart0, X.chart1, X.overlap, a)"},
	{Name: "1−T", Text: "vec_sub(int_sub, " +
		"    basis_vector(int_of_num(0), int_of_num(1), 0), " +
		"    basis_vector(int_of_num(0), int_of_num(1), 1))"},
	{Name: "1−qT", Text: "vec_sub(int_sub, " +
		"    basis_vector(int_of_num(0), int_of_num(1), 0), " +
		"    vec_scalar_mul(int_mul, «q», basis_vector(int_of_num(0), int_of_num(1), 1)))"},
	{Name: "1−Tᵈ", Text: "λd:num. " +
		"    vec_sub(int_sub, " +
		"        basis_vector(int_of_num(0), int_of_num(1), 0), " +
		"        basis_vector(int_of_num(0), int_of_num(1), d))"},
	{Name: "linearFactor", Text: "λr:complex. λn:num. " +
		"    COND(n = 0, complex_of_real(&1), COND(n = 1, complex_neg(r), complex_of_real(&0)))"},
	{Name: "denominator", Text: "λq:num. " +
		"    polynomial_mul(complex_add, " +
		"        complex_of_real(&0), " +
		"        complex_mul, " +
		"        «linearFactor»(complex_of_real(&1)), " +
		"        «linearFactor»(complex_of_real(&q)))"},
	{Name: "constants", Text: "λr:num. finite_constants(field_ring(X.ambient), card(X.constants), r)"},
	{Name: "constantChart", Text: "λr:num. λS:set(A). " +
		"    constant_chart(field_ring(X.ambient), «constants»(r), S)"},
	{Name: "composite", Text: "λr:num. constant_composite(X.ambient, X.functions, «constants»(r))"},
	{Name: "extendedEffective", Text: "λr:num. " +
		"    curve_effective_count(restrict_ring(field_ring(X.ambient), «composite»(r)), " +
		"        «constants»(r), " +
		"        «constantChart»(r, X.chart0), " +
		"        «constantChart»(r, X.chart1), " +
		"        «constantChart»(r, X.overlap))"},
	{Name: "extendedZeta", Text: "λr:num. λn:num. «extendedEffective»(r)(int_of_num(n))"},
	{Name: "extendedNumerator", Text: "λr:num. " +
		"    curve_zeta_numerator(restrict_ring(field_ring(X.ambient), «composite»(r)), " +
		"        «constants»(r), " +
		"        «constantChart»(r, X.chart0), " +
		"        «constantChart»(r, X.chart1), " +
		"        «constantChart»(r, X.overlap))"},
	{Name: "extendedCount", Text: "λr:num. " +
		"    curve_extension_count(field_ring(X.ambient), " +
		"        «constants»(r), " +
		"        «constantChart»(r, X.chart0), " +
		"        «constantChart»(r, X.chart1), " +
		"        «constantChart»(r, X.overlap))"},
})
