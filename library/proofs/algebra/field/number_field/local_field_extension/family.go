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
// the number fields, P, a prime of F, and W, a prime of E above P.
var family = registry.NewFamily(
	"algebra/field/number_field/local_field_extension", familyCNF).WithAbbrev(Abbrev{
	// The completion at W as a ring, and the valuation ring at W, the ring of its residues
	// modulo the maximal ideal and the map to them.
	{Name: "C", Text: "field_ring(adic_field(E, W))"},
	{Name: "O", Text: "restrict_ring(«C», adic_ideal(E, W, 0))"},
	{Name: "Q", Text: "ideal_quotient_ring(«O», adic_ideal(E, W, 1))"},
	{Name: "rho", Text: "ideal_quotient_projection(«O», adic_ideal(E, W, 1))"},
	// The lift of the completion at P into the completion at W, its image, the completion at W
	// as a ring over that image and as a module over itself.
	{Name: "lift", Text: "adic_lift(F, E, P, W)"},
	{Name: "baseField", Text: "adic_base(F, E, P, W)"},
	{Name: "scalars", Text: "restrict_ring(«C», «baseField»)"},
	{Name: "regular", Text: "regular_module(«C»)"},
	// The ramification index e(W/P), and the degree e(W/P)·f(W/P) of the completion at W over
	// the image of the lift.
	{Name: "e", Text: "nf_rel_e(F, E, P, W)"},
	{Name: "ef", Text: "«e» * nf_rel_f(F, E, P, W)"},
	// The local norm from the completion at W to the completion at P, and the field norm of the
	// completion at W over the image of the lift, which the lift carries it to.
	{Name: "norm", Text: "adic_norm(F, E, P, W)"},
	{Name: "fieldNorm", Text: "field_norm(«C», «baseField»)"},
	// The Galois group of the completion at W over the image of the lift, and the decomposition
	// group of W in the Galois group of E over F.
	{Name: "Glocal", Text: "adic_group(F, E, P, W)"},
	{Name: "Gglobal", Text: "restrict_group(nf_relative_group(F, E), nf_stabilizer(F, E, W))"},
})
