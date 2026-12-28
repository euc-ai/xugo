// label_second_tap.go — a second tap of a label on the vertical axis raises its cone value by the
// height gained times the angular mass of the sector times log q.

package cone_translation

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/analysis/finite_polyhedra"
	"github.com/euc-ai/xugo/library/proofs/real/real_sup_inf"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/plane_sector"
	"github.com/euc-ai/xugo/library/registry"
)

// ConeLabelSecondTap — tapping the one variable of a label at a second height h ≥ a raises its
// cone value by (h − a) times the angular mass of the sector times log q. Each label's value is
// the width of its taps times log q. A point of the vertical axis has its height for
// temperature at every slope, so at every slope the greatest temperature of the two taps is h,
// and the two taps have the width of the tap at h alone (plane_sector.SectorWidthCongruence); and
// the width of a point of the vertical axis is its height times the width of (0, 1), the angular
// mass of the sector.
var ConeLabelSecondTap = coneLabelSecondTapThm{family.Add(registry.ProofEntry{
	Name: "ConeLabelSecondTap",
	Key:  "prop_75d94c4fd9917ac5",
	Reading: "For a variable with q letters and the sector I tapped only at the height " +
		"a, a second tap at a height h ≥ a raises the cone value by exactly (h − a) times " +
		"the angular mass of I times log q. A height t is the point depth_site(t) of the " +
		"vertical axis, and the angular mass of I is sector_width(I, {depth_site(&1)}), " +
		"the width in I of the point at height 1; neither height need be positive.",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀Q:set(num). " +
			"∀I:prod(real, real). " +
			"∀a h:real.",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"finite(Q)",
			"Q ≠ ∅",
			"fst(I) < snd(I)",
			"a ≤ h",
		},
		Conclusion: "cone_value(K, " +
			"    p, " +
			"    cone_label(K, Q, I, 2, λj:num. COND(j = 0, depth_site(a), depth_site(h)))) - " +
			"cone_value(K, p, cone_label(K, Q, I, 1, λj:num. depth_site(a))) = " +
			"(h - a) * sector_width(I, {depth_site(&1)}) * log(&card(Q))",
	}, func(
		arg *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		p *Arrow[SiteTensor[A, Fun[Nat, Real]], Real],
		Q *Expr[Set[Nat]],
		I *Expr[Prod[Real, Real]],
		a, h *Expr[Real],
		functional, finite, inhabited, sector, ordered Fact,
	) {
		twoTaps := arg.Have(
			"the label tapped at a and at h has for value the width of its two taps times log q",
			"cone_value(K, p, cone_label(K, Q, I, 2, λj:num. COND(j = 0, depth_site(a), depth_site(h)))) = "+
				"sector_width(I, {depth_site(a), depth_site(h)}) * log(&card(Q))",
			Derive(func(b *Argument) {
				belowTwo := b.Have(
					"the indices below 2 are 0 and 1",
					"{j:num | j < 2} = {0, 1}",
					Simp(Fwd(set_basic.Extension), Fwd(set_basic.InInsert), Fwd(set_basic.NotInEmpty)),
					ByArith())
				taps := b.Have(
					"so the taps are depth_site(a), at 0, and depth_site(h), at 1",
					"{COND(j = 0, depth_site(a), depth_site(h)) | j:num | j < 2} = {depth_site(a), depth_site(h)}",
					Simp(Fwd(set_image.SimpleImageGen), Fwd(belowTwo), Fwd(set_image.ImageClauses)),
					ByArith())
				inPlane := b.Have(
					"and both lie in the plane",
					"∀j:num. j < 2 ⇒ COND(j = 0, depth_site(a), depth_site(h)) ∈ vec_plane",
					By(plane_sector.DepthSiteInPlane))
				b.Show(
					"the value of a label is the width of its taps times log q",
					By(
						inPlane,
						taps,
						functional,
						finite,
						inhabited,
						sector,
						ConeLabelValue.At(
							K,
							ν,
							p,
							Q,
							I,
							b.TermAs[Nat]("2"),
							b.TermAs[Fun2[Nat, Nat, Real]]("λj:num. COND(j = 0, depth_site(a), depth_site(h))"))))
			}))
		oneTap := arg.Have(
			"the label tapped at a alone has for value the width of its tap times log q",
			"cone_value(K, p, cone_label(K, Q, I, 1, λj:num. depth_site(a))) = "+
				"sector_width(I, {depth_site(a)}) * log(&card(Q))",
			Derive(func(b *Argument) {
				belowOne := b.Have(
					"the only index below 1 is 0",
					"{j:num | j < 1} = {0}",
					Simp(Fwd(set_basic.Extension), Fwd(set_basic.InInsert), Fwd(set_basic.NotInEmpty)),
					ByArith())
				tap := b.Have(
					"so the one tap is depth_site(a)",
					"{depth_site(a) | j:num | j < 1} = {depth_site(a)}",
					Simp(Fwd(set_image.SimpleImageGen), Fwd(belowOne), Fwd(set_image.ImageClauses)),
					Basic())
				b.Show(
					"the value of a label is the width of its taps times log q",
					By(
						plane_sector.DepthSiteInPlane,
						tap,
						functional,
						finite,
						inhabited,
						sector,
						ConeLabelValue.At(
							K,
							ν,
							p,
							Q,
							I,
							b.TermAs[Nat]("1"),
							b.TermAs[Fun2[Nat, Nat, Real]]("λj:num. depth_site(a)"))))
			}))
		height := arg.Have(
			"a point of the vertical axis has its height for temperature at every slope",
			"∀t s:real. ⟪depth_site(t), slope_direction(s)⟫_2 = t",
			Derive(func(b *Argument) {
				b.FixAs[Real]("t")
				b.FixAs[Real]("s")
				b.Show(
					"the inner product of (0, t) with (s, 1) is 0·s + t·1",
					Simp(
						Fwd(finite_polyhedra.PlaneDotCoordinates),
						Fwd(plane_sector.DepthSiteDef),
						Fwd(plane_sector.SlopeDirectionDef)),
					ByArith())
			}))
		higher := arg.Have(
			"so at every slope the greatest temperature of the two taps is h, that of the tap at h",
			"∀s:real. "+
				"    plane_support({depth_site(a), depth_site(h)}, slope_direction(s)) = "+
				"    plane_support({depth_site(h)}, slope_direction(s))",
			Derive(func(b *Argument) {
				b.FixAs[Real]("s")
				b.Show(
					"the supports are the greatest temperatures, max(a, h) and h, which agree as a ≤ h",
					Simp(
						Fwd(finite_polyhedra.PlaneSupportDef),
						Fwd(set_image.SimpleImage),
						Fwd(set_image.ImageClauses),
						Fwd(height),
						Fwd(real_sup_inf.SupSingleton),
						Fwd(real_sup_inf.SupPairIsMax)),
					ByArith(ordered))
			}))
		sameWidth := arg.Have(
			"so the two taps have the width of the tap at h, their supports agreeing at every slope",
			"sector_width(I, {depth_site(a), depth_site(h)}) = sector_width(I, {depth_site(h)})",
			By(
				higher,
				plane_sector.SectorWidthCongruence.At(
					I,
					arg.TermAs[Set[Fun[Nat, Real]]]("{depth_site(a), depth_site(h)}"),
					arg.TermAs[Set[Fun[Nat, Real]]]("{depth_site(h)}"))))
		scale := arg.Have(
			"the width of a point of the vertical axis is its height "+
				"times the width of (0, 1), the angular mass of the sector",
			"∀t:real. sector_width(I, {depth_site(t)}) = t * sector_width(I, {depth_site(&1)})",
			Derive(func(b *Argument) {
				t := b.FixAs[Real]("t")
				unit := b.Have(
					"(0, t) is t times (0, 1)",
					"(λk:num. t * depth_site(&1)(k)) = depth_site(t)",
					Funext(),
					Unfold(plane_sector.DepthSiteDef),
					ByArith())
				b.Show(
					"the width of a single point scales with the point",
					ByArith(
						unit,
						sector,
						At(plane_sector.SectorWidthPointScale, I, t, b.TermAs[Fun[Nat, Real]]("depth_site(&1)"))))
			}))
		arg.Show(
			"so the second tap raises the value from a to h times the angular mass times log q",
			ByArith(twoTaps, oneTap, sameWidth, scale.At(a), scale.At(h)))
	}),
})}
