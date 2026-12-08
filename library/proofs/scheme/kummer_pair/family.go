// family.go — the kummer_pair family manifest: the registry handle
// every member registers into, and the family's ONE shared recorded CNF
// cache.
//
//	XUGO_RECORD_FAMILY_CNF=kummer_pair.<Name> go test -run TestRecordFamilyCNF ./library/integrity/gates/
//	XUGO_FAMILY_CNF_GC=scheme/kummer_pair go test -run TestRecordFamilyCNF ./library/integrity/gates/

package kummer_pair

import (
	_ "embed"

	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/scheme/geometric_curve"
	"github.com/euc-ai/xugo/library/registry"
)

//go:embed kummer_pair.cnf.pb
var familyCNF []byte

// family is the family handle. The recorder derives
// kummer_pair/kummer_pair.cnf.pb from the name's basename, and the
// registered entry prefix is `kummer_pair.<Member>`.
//
// The table names the terms the statements share. The first entries are
// written over a field L and two charts A₀, A₁ with overlap A₀₁: the
// invertible lattice pairs and their group, the Kummer pairs and their
// classes at level n. The last name the geometric curve, which the
// statements about it read under geometric_curve's table: the curve is
// bound once as X.
var family = registry.NewFamily("scheme/kummer_pair", familyCNF).WithOuterAbbrev(
	geometric_curve.ChapterAbbrev).WithAbbrev(Abbrev{
	{Name: "pairMul", Text: "lattice_pair_mul(field_ring(L), A₀, A₁)"},
	{Name: "invertible", Text: "invertible_lattice_pair(field_ring(L), A₀, A₁, A₀₁)"},
	// The group of invertible lattice pairs.
	{Name: "pairGroup", Text: "invertible_pair_group(field_ring(L), A₀, A₁, A₀₁)"},
	// The powers of a lattice pair, applied as «pairPower»(I, j).
	{Name: "pairPower", Text: "monoid_pow(«pairMul», (A₀, A₁))"},
	// The principal pair of a function u: the structure pair scaled by u.
	{Name: "principalPair", Text: "λu:A. lattice_pair_scale(L.mul, u, (A₀, A₁))"},
	// The group of classes of invertible lattice pairs.
	{Name: "pic", Text: "curve_pic_group(field_ring(L), A₀, A₁, A₀₁)"},
	// The units of the ring of functions regular on both charts.
	{Name: "commonUnit", Text: "ring_unit(restrict_ring(field_ring(L), A₀ ∩ A₁))"},
	// The Kummer pairs of level j.
	{Name: "kummerPairs", Text: "λj:num. " +
		"    {P:prod(prod(set(A), set(A)), A) | kummer_pair(L, A₀, A₁, A₀₁, j, P)}"},
	// The fiber product of the n-th power on invertible pairs and the principal pair map on nonzero functions.
	{Name: "fiberProduct", Text: "{P:prod(prod(set(A), set(A)), A) | " +
		"    fst(P) ∈ {I:prod(set(A), set(A)) | «invertible»(I)} ∧ " +
		"    snd(P) ∈ L.carrier ∖ {L.zero} ∧ " +
		"    «pairPower»(fst(P), n) = «principalPair»(snd(P))}"},
	// The group of Kummer classes of level j.
	{Name: "kummer", Text: "λj:num. kummer_class_group(L, A₀, A₁, A₀₁, j)"},
	// The componentwise product of two pairs with a function.
	{Name: "product", Text: "λP:prod(prod(set(A), set(A)), A). λQ:prod(prod(set(A), set(A)), A). " +
		"    («pairMul»(fst(P), fst(Q)), L.mul(snd(P), snd(Q)))"},
	// The coset of P of the principal Kummer pairs of level j.
	{Name: "coset", Text: "λj:num. λP:prod(prod(set(A), set(A)), A). " +
		"    left_coset(«product», P, principal_kummer_pairs(L, A₀, A₁, j))"},
	// The scaling of P by u at level n: its lattice pair by u, its function by the n-th power of u.
	{Name: "scaling", Text: "λu:A. λP:prod(prod(set(A), set(A)), A). " +
		"    (lattice_pair_scale(L.mul, u, fst(P)), L.mul(monoid_pow(L.mul, L.one, u, n), snd(P)))"},
	// P with its lattice pair raised to the j-th power and its function kept.
	{Name: "powerPair", Text: "λj:num. λP:prod(prod(set(A), set(A)), A). " +
		"    («pairPower»(fst(P), j), snd(P))"},
	// The Kummer class of level n of the structure pair with the function u.
	{Name: "unitClass", Text: "λu:A. kummer_pair_class(L, n, ((A₀, A₁), u))"},
	// The geometric charts as a curve over the line, over the algebraic constants.
	{Name: "geometricCurve", Text: "curve_over_line(«geometricFunctionField», " +
		"    algebraic_elements(X.ambient, X.constants), " +
		"    X.coordinate, " +
		"    «geometricChart0», " +
		"    «geometricChart1», " +
		"    «geometricOverlap»)"},
	// The group of Kummer classes of level n of the geometric curve, as a function of n.
	{Name: "geometricKummer", Text: "λn:num. " +
		"    kummer_class_group(«geometricFunctionField», " +
		"        «geometricChart0», " +
		"        «geometricChart1», " +
		"        «geometricOverlap», " +
		"        n)"},
	// Its transition map, applied as «geometricKummerTransition»(n, l, C).
	{Name: "geometricKummerTransition", Text: "kummer_transition(«geometricFunctionField», " +
		"    «geometricChart0», " +
		"    «geometricChart1»)"},
	// The Frobenius acting on Kummer classes by transport.
	{Name: "frobeniusOnKummer", Text: "image(kummer_pair_image( " +
		"        permutation_map(geometric_frobenius(X.ambient, X.functions, X.constants))))"},
})

// ChapterAbbrev is the chapter's table as the chapters that read under
// it name it (registry.Family.WithOuterAbbrev).
var ChapterAbbrev = family.ChapterAbbrev()
