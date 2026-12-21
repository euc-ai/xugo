package local_field_extension

import (
	_ "embed"
	. "github.com/euc-ai/xugo/library/authoring"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/group/group_homomorphism"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/group/quotient_group"
	"github.com/euc-ai/xugo/library/registry"
)

//go:embed local_field_extension.cnf.pb
var familyCNF []byte

// family declares the terms the chapter's statements share, written over its binders F and E,
// the number fields, P, a prime of F, and W, a prime of E above P, and, for the series of the
// completion at W, over u, the elements u₀, …, u_{f−1} that a digit combines, and π, the element
// whose powers multiply the digits.
var family = registry.NewFamily(
	"algebra/field/number_field/local_field_extension/local_field_extension",
	familyCNF).WithAbbrev(Abbrev{
	// The completion at W as a ring, and the valuation ring at W, the ring of its residues
	// modulo the maximal ideal and the map to them.
	{Name: "C", Text: "field_ring(adic_field(E, W))"},
	{Name: "O", Text: "restrict_ring(«C», adic_ideal(E, W, 0))"},
	{Name: "Q", Text: "ideal_quotient_ring(«O», adic_ideal(E, W, 1))"},
	{Name: "rho", Text: "ideal_quotient_projection(«O», adic_ideal(E, W, 1))"},
	// The lift of the completion at P into the completion at W, its image, and the completion at
	// W as a ring over that image.
	{Name: "lift", Text: "adic_lift(F, E, P, W)"},
	{Name: "baseField", Text: "adic_base(F, E, P, W)"},
	{Name: "scalars", Text: "restrict_ring(«C», «baseField»)"},
	// The ramification index e(W/P), and the degree e(W/P)·f(W/P) of the completion at W over
	// the image of the lift.
	{Name: "e", Text: "nf_rel_e(F, E, P, W)"},
	{Name: "ef", Text: "«e» * nf_rel_f(F, E, P, W)"},
	// The combination Σ_{i<f} λ(d(i))·uᵢ, the powers of π, and the series
	// Σ_{j<e} (Σ_{i<f} λ(c(i, j))·uᵢ)·πʲ of a coefficient array c.
	{Name: "sum", Text: "λd:(num → complex). " +
		"    module_sum(adic_field(E, W).add, " +
		"        adic_field(E, W).zero, " +
		"        {i:num | i < nf_rel_f(F, E, P, W)}, " +
		"        λi:num. adic_field(E, W).mul(«lift»(d(i)), adic_map(E, W, u(i))))"},
	{Name: "power", Text: "λj:num. monoid_pow(adic_field(E, W).mul, adic_field(E, W).one, π, j)"},
	{Name: "series", Text: "adic_digit_series(F, E, P, W, u, π)"},
	// The pairs (j, i) of a digit j < e and a residue index i < f, and the product uᵢ·πʲ at
	// each.
	{Name: "digits", Text: "set_cross({j:num | j < «e»}, {i:num | i < nf_rel_f(F, E, P, W)})"},
	{Name: "basis", Text: "λp:prod(num, num). " +
		"    adic_field(E, W).mul(adic_map(E, W, u(snd(p))), «power»(fst(p)))"},
})

// ChapterAbbrev is the chapter's table as the chapters that read under
// it name it (registry.Family.WithOuterAbbrev).
var ChapterAbbrev = family.ChapterAbbrev()
