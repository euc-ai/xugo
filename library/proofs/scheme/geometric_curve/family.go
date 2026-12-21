// family.go — the geometric_curve family manifest: the registry handle
// every member registers into, the chapter's abbreviation table, and the
// family's ONE shared recorded CNF cache.
//
//	XUGO_RECORD_FAMILY=geometric_curve.<Name> go test -count=1 -v -run '^TestRecordFamily$' ./library/integrity/gates/
//	XUGO_FAMILY_GC=scheme/geometric_curve go test -count=1 -v -run '^TestRecordFamily$' ./library/integrity/gates/

package geometric_curve

import (
	_ "embed"

	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/registry"
)

//go:embed geometric_curve.cnf.pb
var familyCNF []byte

// family is the family handle. The recorder derives
// geometric_curve/geometric_curve.cnf.pb from the name's basename, and
// the registered entry prefix is `geometric_curve.<Member>`.
//
// The table names the data of the curves the chapter compares. A
// statement binds the curve once, ∀X:geometric_curve_on(A) (smooth_curve),
// and the table reads its parts X.ambient, X.functions, X.constants,
// X.chart0, X.chart1, X.overlap and X.coordinate. The geometric curve is X
// over the algebraic closure of its constants inside X.ambient; the level
// r is X over the constants of card(X.constants)^r elements, and its
// entries are functions of r, applied as «levelField»(r).
var family = registry.NewFamily("scheme/geometric_curve", familyCNF).WithAbbrev(Abbrev{
	// The span of a set over the closed constants of k.
	{Name: "closedSpan", Text: "λS:set(A). " +
		"    constant_chart(field_ring(X.ambient), algebraic_elements(X.ambient, X.constants), S)"},
	// The geometric curve: constants, function field, its ring, the three charts.
	{Name: "geometricField", Text: "constant_composite(X.ambient, " +
		"    X.functions, " +
		"    algebraic_elements(X.ambient, X.constants))"},
	{Name: "geometricRing", Text: "restrict_ring(field_ring(X.ambient), «geometricField»)"},
	// The geometric function field as a field of its own, whose ring is
	// «geometricRing» (field.RestrictFieldRing), and its field of closed constants.
	{Name: "geometricFunctionField", Text: "restrict_field(X.ambient, «geometricField»)"},
	{Name: "closedConstantField", Text: "restrict_field(«geometricFunctionField», " +
		"    algebraic_elements(X.ambient, X.constants))"},
	{Name: "geometricChart0", Text: "constant_chart(field_ring(X.ambient), " +
		"    algebraic_elements(X.ambient, X.constants), " +
		"    X.chart0)"},
	{Name: "geometricChart1", Text: "constant_chart(field_ring(X.ambient), " +
		"    algebraic_elements(X.ambient, X.constants), " +
		"    X.chart1)"},
	{Name: "geometricOverlap", Text: "constant_chart(field_ring(X.ambient), " +
		"    algebraic_elements(X.ambient, X.constants), " +
		"    X.overlap)"},
	// Its invertible pairs, their degree and classes, its closed points, its class groups.
	{Name: "geometricInvertible", Text: "invertible_lattice_pair(«geometricRing», " +
		"    «geometricChart0», " +
		"    «geometricChart1», " +
		"    «geometricOverlap»)"},
	{Name: "geometricDegree", Text: "curve_degree(«geometricRing», " +
		"    algebraic_elements(X.ambient, X.constants), " +
		"    «geometricChart0», " +
		"    «geometricChart1», " +
		"    «geometricOverlap»)"},
	{Name: "geometricClass", Text: "curve_pair_class(«geometricRing»)"},
	// Its genus.
	{Name: "geometricGenus", Text: "curve_genus(«geometricRing», " +
		"    algebraic_elements(X.ambient, X.constants), " +
		"    «geometricChart0», " +
		"    «geometricChart1», " +
		"    «geometricOverlap»)"},
	{Name: "geometricClosedPoint", Text: "curve_closed_point(«geometricRing», " +
		"    «geometricChart0», " +
		"    «geometricChart1», " +
		"    «geometricOverlap»)"},
	{Name: "geometricPic", Text: "curve_pic_group(«geometricRing», " +
		"    «geometricChart0», " +
		"    «geometricChart1», " +
		"    «geometricOverlap»)"},
	{Name: "geometricPicZero", Text: "curve_pic_zero_group(«geometricRing», " +
		"    algebraic_elements(X.ambient, X.constants), " +
		"    «geometricChart0», " +
		"    «geometricChart1», " +
		"    «geometricOverlap»)"},
	// Its divisors, the invertible pair of a divisor, and the divisor of a function:
	// its order at each closed point, zero elsewhere.
	{Name: "geometricDivisor", Text: "curve_divisor(«geometricRing», " +
		"    algebraic_elements(X.ambient, X.constants), " +
		"    «geometricChart0», " +
		"    «geometricChart1», " +
		"    «geometricOverlap»)"},
	{Name: "geometricDivisorPair", Text: "curve_divisor_pair(«geometricRing», " +
		"    «geometricChart0», " +
		"    «geometricChart1», " +
		"    «geometricOverlap»)"},
	{Name: "principalDivisor", Text: "λf:A. λP:prod(set(A), set(A)). " +
		"    COND(«geometricClosedPoint»(P), " +
		"        regular_point_order(«geometricRing», «geometricChart0», «geometricChart1», P, f), " +
		"        0)"},
	// The product of two pairs, the structure pair its unit, the twist of N by J,
	// J⁻¹ · N, and the product of the pairs of a list in that monoid.
	{Name: "geometricPairProduct", Text: "lattice_pair_mul(«geometricRing», " +
		"    «geometricChart0», " +
		"    «geometricChart1»)"},
	{Name: "geometricTwist", Text: "lattice_pair_twist(«geometricRing», " +
		"    «geometricChart0», " +
		"    «geometricChart1»)"},
	{Name: "geometricStructurePair", Text: "(«geometricChart0», «geometricChart1»)"},
	{Name: "geometricPointProduct", Text: "λw:list(prod(set(A), set(A))). " +
		"    list_monoid_product(«geometricPairProduct», «geometricStructurePair», w)"},
	// Over a base point Q: Q^g, the closed points as a set, a word of g closed
	// points, the slots below 2 + 2g of a comparison, a labeling of the slots by
	// closed points naming P at 0, Q at 1 and a word d at the last g, the product
	// of the pairs a labeling puts along a list of slots, and the closed points P
	// whose class of P − Q lies in C times the n-th powers of the classes of
	// degree zero.
	{Name: "basePower", Text: "monoid_pow(«geometricPairProduct», " +
		"    «geometricStructurePair», " +
		"    Q, " +
		"    «geometricGenus»)"},
	{Name: "geometricClosedPoints", Text: "{P:prod(set(A), set(A)) | «geometricClosedPoint»(P)}"},
	{Name: "word", Text: "λd:list(prod(set(A), set(A))). " +
		"    list_length(d) = «geometricGenus» ∧ " +
		"    (∀y:prod(set(A), set(A)). list_member(y, d) ⇒ y ∈ «geometricClosedPoints»)"},
	{Name: "slots", Text: "{z:num | z < 2 + «geometricGenus» + «geometricGenus»}"},
	{Name: "labels", Text: "λP:prod(set(A), set(A)). " +
		"λd:list(prod(set(A), set(A))). " +
		"λΓ:(num → prod(set(A), set(A))). " +
		"    Γ(0) = P ∧ " +
		"    Γ(1) = Q ∧ " +
		"    (∀i:num. i < «geometricGenus» ⇒ Γ(2 + «geometricGenus» + i) = list_nth(d, i)) ∧ " +
		"    (∀z:num. z ∈ «slots» ⇒ Γ(z) ∈ «geometricClosedPoints»)"},
	{Name: "labelProduct", Text: "λΓ:(num → prod(set(A), set(A))). λu:list(num). " +
		"    «geometricPointProduct»(list_map(Γ, u))"},
	{Name: "classInCoset", Text: "λP:prod(set(A), set(A)). ∃Z:set(prod(set(A), set(A))). " +
		"    Z ∈ «geometricPicZero».carrier ∧ " +
		"    curve_point_class(«geometricRing», «geometricChart0», «geometricChart1», Q, P) = " +
		"    «geometricPicZero».mul(C, monoid_pow(«geometricPicZero».mul, «geometricPicZero».one, Z, n))"},
	// The n-torsion of the classes of degree zero, as a group.
	{Name: "geometricPicZeroTorsion", Text: "λn:num. " +
		"    restrict_group(«geometricPicZero», group_torsion(«geometricPicZero», n))"},
	// The Frobenius of the geometric function field, its powers, and its action on classes of pairs.
	{Name: "frobeniusPower", Text: "permutation_pow( " +
		"    geometric_frobenius(X.ambient, X.functions, X.constants))"},
	{Name: "frobeniusOnClasses", Text: "image(lattice_pair_image( " +
		"        permutation_map(geometric_frobenius(X.ambient, X.functions, X.constants))))"},
	{Name: "frobeniusPowerOnClasses", Text: "λr:num. " +
		"    image(lattice_pair_image(permutation_map(«frobeniusPower»(r))))"},
	// The level r, as functions of r: constants, function field, its ring, the three charts.
	{Name: "levelConstants", Text: "λr:num. " +
		"    finite_constants(field_ring(X.ambient), card(X.constants), r)"},
	{Name: "levelField", Text: "λr:num. " +
		"    constant_composite(X.ambient, X.functions, «levelConstants»(r))"},
	{Name: "levelRing", Text: "λr:num. restrict_ring(field_ring(X.ambient), «levelField»(r))"},
	{Name: "levelChart0", Text: "λr:num. " +
		"    constant_chart(field_ring(X.ambient), «levelConstants»(r), X.chart0)"},
	{Name: "levelChart1", Text: "λr:num. " +
		"    constant_chart(field_ring(X.ambient), «levelConstants»(r), X.chart1)"},
	{Name: "levelOverlap", Text: "λr:num. " +
		"    constant_chart(field_ring(X.ambient), «levelConstants»(r), X.overlap)"},
	// The level as a smooth curve over its constants, and as a curve over the line.
	{Name: "levelCurve", Text: "λr:num. " +
		"    smooth_finite_curve(restrict_field(X.ambient, «levelField»(r)), " +
		"        «levelConstants»(r), " +
		"        X.coordinate, " +
		"        «levelChart0»(r), " +
		"        «levelChart1»(r), " +
		"        «levelOverlap»(r))"},
	{Name: "levelOverLine", Text: "λr:num. " +
		"    curve_over_line(restrict_field(X.ambient, «levelField»(r)), " +
		"        «levelConstants»(r), " +
		"        X.coordinate, " +
		"        «levelChart0»(r), " +
		"        «levelChart1»(r), " +
		"        «levelOverlap»(r))"},
	// Its invertible pairs, their degree and classes, its group of classes of degree zero.
	{Name: "levelInvertible", Text: "λr:num. " +
		"    invertible_lattice_pair(«levelRing»(r), " +
		"        «levelChart0»(r), " +
		"        «levelChart1»(r), " +
		"        «levelOverlap»(r))"},
	{Name: "levelDegree", Text: "λr:num. " +
		"    curve_degree(«levelRing»(r), " +
		"        «levelConstants»(r), " +
		"        «levelChart0»(r), " +
		"        «levelChart1»(r), " +
		"        «levelOverlap»(r))"},
	{Name: "levelClass", Text: "λr:num. curve_pair_class(«levelRing»(r))"},
	{Name: "levelPicZero", Text: "λr:num. " +
		"    curve_pic_zero_group(«levelRing»(r), " +
		"        «levelConstants»(r), " +
		"        «levelChart0»(r), " +
		"        «levelChart1»(r), " +
		"        «levelOverlap»(r))"},
	// A pair, and a class of pairs, of a level read on the geometric curve.
	{Name: "toGeometricPair", Text: "lattice_pair_constant_extension(field_ring(X.ambient), " +
		"    algebraic_elements(X.ambient, X.constants))"},
	{Name: "toGeometricClass", Text: "curve_class_constant_extension(field_ring(X.ambient), " +
		"    «geometricField», " +
		"    algebraic_elements(X.ambient, X.constants))"},
	// The closed points on chart zero and those off it, and at a closed point
	// the value of a regular function and the local ring.
	{Name: "chartPoints", Text: "{P:prod(set(A), set(A)) | " +
		"    «geometricClosedPoint»(P) ∧ fst(P) ≠ «geometricChart0»}"},
	{Name: "pointsAtInfinity", Text: "{P:prod(set(A), set(A)) | " +
		"    «geometricClosedPoint»(P) ∧ fst(P) = «geometricChart0»}"},
	{Name: "pointValue", Text: "regular_point_evaluation(«geometricRing», " +
		"    algebraic_elements(X.ambient, X.constants), " +
		"    «geometricChart0», " +
		"    «geometricChart1»)"},
	{Name: "pointLocalRing", Text: "point_local_ring(«geometricRing», " +
		"    «geometricChart0», " +
		"    «geometricChart1»)"},
})

// ChapterAbbrev is the chapter's table as the chapters that read under
// it name it (registry.Family.WithOuterAbbrev).
var ChapterAbbrev = family.ChapterAbbrev()
