// coarse_bound.go — a tap of a value against the value of the context at a radius, through a code
// that determines the value where it is not 0 and is tapped explicitly.
//
// A tap of a code of several read values against the value of the context at a radius.

package cone_tap_bound

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/ultrametric_log_abs"
	"github.com/euc-ai/xugo/library/proofs/real/real_exp_log"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_context"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_tap"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_value"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/plane_sector"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_functional"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_mean_width"
	"github.com/euc-ai/xugo/library/registry"
)

// ConeTapCoarseRadiusBound — in a context with explicit taps at Z of a code G below q of type I
// that determines a value F where it is not 0, the value at a radius r of the context
// with a tap of F at b is at most the value of the context at r plus the width b adds to Z beside the rear
// points of I times log q, or at most the bound that falls with the share of the assignments with
// G = 0; either way up to the width of the sites S times log 2. At every level the value of the
// truncation of the tapped context is below the value at r of the context with G tapped at b, or
// below the second bound (ConeTapRefineBound); the tap of G raises the value at a level by at most
// the width increase times log q (cone_tap.ConeTapLevelBound), hence the value at r (cone_value.ConeRearValueLevelBound);
// and a bound that holds at all levels from one on holds for the value at r.
var ConeTapCoarseRadiusBound = coneTapCoarseRadiusBoundThm{family.Add(registry.ProofEntry{
	Name: "ConeTapCoarseRadiusBound",
	Key:  "prop_4efb261a148727b1",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀D:cone_context(A). " +
			"∀I:prod(real, real). " +
			"∀F G:((num → num) → num). " +
			"∀Z:set(num → real). " +
			"∀b:(num → real). " +
			"∀q:num. " +
			"∀S:set(num → real). " +
			"∀r s:real.",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"cone_context_on(K, ν, D)",
			"b ∈ vec_plane",
			"∀a:(num → real). a ∈ Z ⇒ cone_explicit_tap(K, D, G, a)",
			"∀x y:(num → num). " +
				"    x ∈ cone_assignments(D) ∧ y ∈ cone_assignments(D) ∧ G(x) = G(y) ∧ G(x) ≠ 0 ⇒ F(x) = F(y)",
			"cone_type(D, I, G)",
			"∀x:(num → num). x ∈ cone_assignments(D) ⇒ G(x) < q",
			"&0 < s",
			"s ≤ r",
			"finite(S)",
			"S ⊆ vec_plane",
			"∀j:num. j < D.legs ⇒ D.site(j) ∈ S",
			"b ∈ S",
			"∀i:num. i < D.arity ⇒ sector_rear_points(D.sector(i), r) ⊆ S",
		},
		Conclusion: "cone_rear_value(K, p, «tapped», r) ≤ «byWidth» ∨ " +
			"«rare» ≠ ∅ ∧ cone_rear_value(K, p, «tapped», r) ≤ «byShare»",
		Abbrev: Abbrev{
			{Name: "rare", Text: "{x:num → num | x ∈ cone_assignments(D) ∧ G(x) = 0}"},
			{Name: "tapped", Text: "cone_tap(K, D, F, b)"},
			{Name: "widening", Text: "plane_width(Z ∪ {b} ∪ sector_rear_points(I, r)) - " +
				"plane_width(Z ∪ sector_rear_points(I, r))"},
			{Name: "byWidth", Text: "cone_rear_value(K, p, D, r) + " +
				"«widening» * log(&q) + " +
				"plane_width(S) * log(&2)"},
			{Name: "byShare", Text: "cone_rear_value(K, p, D, s) + " +
				"cone_rear_reference(D, s) + " +
				"plane_width({λk:num. &0, b}) * log(&card(«rare»)) - " +
				"r * (log(&card(cone_assignments(D))) - log(&card(«rare»))) + " +
				"plane_width(S) * log(&2)"},
		},
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		p *Arrow[SiteTensor[A, Fun[Nat, Real]], Real],
		D *Expr[ConeContext[A]],
		I *Expr[Prod[Real, Real]],
		F, G *Arrow[Fun[Nat, Nat], Nat],
		Z *Expr[Set[Fun[Nat, Real]]],
		b *Arrow[Nat, Real],
		q *Expr[Nat],
		S *Expr[Set[Fun[Nat, Real]]],
		r, s *Expr[Real],
		functional tensor_functional.TensorFunctionalFact[on.K],
		context cone_context.ConeContextFact[on.K],
		onB, tapsAtZ, finer, typed, below, positive, smaller Fact,
		finiteS, sitesInPlane, legsInS, bInS, rearInS Fact,
	) {
		isField := ultrametric_log_abs.LogAbsField.Read(
			tensor_functional.TensorFunctionalValuation.Read(functional))
		tapped := a.TermAs[ConeContext[A]]("«tapped»")
		coarseTapped := a.TermAs[ConeContext[A]]("cone_tap(K, D, G, b)")
		positiveRadius := a.Have(
			"r is positive",
			"&0 < r",
			ByArith(positive, smaller))
		tappedContext := a.Have(
			"D with the tap of F at b is a context",
			"cone_context_on(K, ν, «tapped»)",
			By(isField, context, onB, At(cone_tap.ConeTapStructure, K, ν, D, F, b)))
		coarseContext := a.Have(
			"and so is D with a tap of G at b",
			"cone_context_on(K, ν, cone_tap(K, D, G, b))",
			By(isField, context, onB, At(cone_tap.ConeTapStructure, K, ν, D, G, b)))
		N, eventual := a.UnpackAs[Nat](cone_context.ConeEventualLevel.Read(context), "N")
		coarseLevels := a.Have(
			"at a level of D the tap of G raises the value at r by at most the width increase times log q",
			Statement{
				Binders: "∀n:num.",
				Hypotheses: []string{
					"N ≤ n",
				},
				Conclusion: "cone_backed_value(K, p, cone_truncate(K, n, cone_tap(K, D, G, b)), r) ≤ " +
					"cone_rear_value(K, p, D, r) + «widening» * log(&q)",
			},
			Derive(func(c *Argument) {
				n := c.FixAs[Nat]("n")
				above := c.Assume()
				level := c.Have(
					"n is a level of D",
					"cone_level(K, D, n)",
					By(eventual, above))
				c.Show(
					"the value of the truncation of D at a level is below the value of D at r",
					ByArith(
						functional,
						context,
						typed,
						tapsAtZ,
						onB,
						level,
						positiveRadius,
						below,
						c.Unfolded(level, cone_context.ConeLevelDef),
						At(cone_tap.ConeTapLevelBound, K, ν, p, D, I, G, Z, b, n, q, r),
						At(cone_value.ConeLevelValueBelowRear, K, ν, p, D, n, r)))
			}))
		coarseRear := a.Have(
			"so the tap of G raises the value at r by at most that much",
			"cone_rear_value(K, p, cone_tap(K, D, G, b), r) ≤ "+
				"cone_rear_value(K, p, D, r) + «widening» * log(&q)",
			By(
				functional,
				coarseContext,
				coarseLevels,
				At(
					cone_value.ConeRearValueLevelBound,
					K,
					ν,
					p,
					coarseTapped,
					N,
					a.TermAs[Real]("cone_rear_value(K, p, D, r) + «widening» * log(&q)"),
					r)))
		levels := a.Have(
			"at a level of D the value at r of the truncation "+
				"of the tapped context is below one of the two bounds",
			Statement{
				Binders: "∀n:num.",
				Hypotheses: []string{
					"N ≤ n",
				},
				Conclusion: "cone_backed_value(K, p, cone_truncate(K, n, «tapped»), r) ≤ «byWidth» ∨ " +
					"«rare» ≠ ∅ ∧ cone_backed_value(K, p, cone_truncate(K, n, «tapped»), r) ≤ «byShare»",
			},
			Derive(func(c *Argument) {
				n := c.FixAs[Nat]("n")
				above := c.Assume()
				level := c.Have(
					"n is a level of D",
					"cone_level(K, D, n)",
					By(eventual, above))
				c.Show(
					"it is below the value at r of D with G tapped at b, or below the second bound",
					ByArith(
						coarseRear,
						functional,
						context,
						onB,
						level,
						positive,
						smaller,
						finiteS,
						sitesInPlane,
						legsInS,
						bInS,
						rearInS,
						finer,
						At(ConeTapRefineBound, K, ν, p, D, F, G, b, S, n, r, s)))
			}))
		a.Cases(a.Term("«rare» ≠ ∅ ∧ «byWidth» ≤ «byShare»"))
		a.When(
			"where some assignment has G = 0 and the second bound is the larger, it bounds every level",
			func(c *Argument, larger Fact) {
				allBelow := c.Have(
					"each level from N on is below the second bound",
					"∀n:num. N ≤ n ⇒ cone_backed_value(K, p, cone_truncate(K, n, «tapped»), r) ≤ «byShare»",
					Derive(func(d *Argument) {
						n := d.FixAs[Nat]("n")
						above := d.Assume()
						d.Show(
							"the first bound is below the second",
							ByArith(levels.At(n), above, larger))
					}))
				c.Show(
					"so the value at r is below the second bound",
					By(
						functional,
						tappedContext,
						allBelow,
						larger,
						At(cone_value.ConeRearValueLevelBound, K, ν, p, tapped, N, c.TermAs[Real]("«byShare»"), r)))
			})
		a.Otherwise(
			"otherwise the first bound bounds every level",
			func(c *Argument, notLarger Fact) {
				allBelow := c.Have(
					"each level from N on is below the first bound",
					"∀n:num. N ≤ n ⇒ cone_backed_value(K, p, cone_truncate(K, n, «tapped»), r) ≤ «byWidth»",
					Derive(func(d *Argument) {
						n := d.FixAs[Nat]("n")
						above := d.Assume()
						d.Show(
							"the second bound, where it applies, is below the first",
							ByArith(levels.At(n), above, notLarger))
					}))
				c.Show(
					"so the value at r is below the first bound",
					By(
						functional,
						tappedContext,
						allBelow,
						At(cone_value.ConeRearValueLevelBound, K, ν, p, tapped, N, c.TermAs[Real]("«byWidth»"), r)))
			})
	}),
})}

// ConeTapCoarseBound — in a context D whose legs at each point of Z read m values h(i, ·) that
// determine F, with a coarser code G below q of type I that keeps F where it is not 0, the cone value
// of D with a tap of F at b obeys one of two bounds. With m = 0 no leg is read, F is constant and
// its tap is free (ConeSiteReadTapFree), and the terms the first bound adds to the value at r are not
// negative. Otherwise each point of Z is the site of a leg of D, and G, read at each of them, is
// tapped at all of them in a context E with the variables of D, worth at most D at every radius, in
// which the tap of F at b is worth at least what it is worth in D (ConeSiteReadTapsContext). The
// value at r of E with that tap, which bounds its cone value, obeys the two bounds with E for D
// (ConeTapCoarseRadiusBound), and E has the assignments and the rear reference of D.
var ConeTapCoarseBound = coneTapCoarseBoundThm{family.Add(registry.ProofEntry{
	Name: "ConeTapCoarseBound",
	Key:  "prop_4d424f20330d631a",
	Reading: "The second bound falls by r·log(1/σ), σ the share of the assignments with " +
		"G = 0. With m = 0 no leg is read, F is constant and its tap is free; Z ≠ ∅ is read " +
		"in that case alone, for the width b adds to Z and the rear points not to be negative.",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀D:cone_context(A). " +
			"∀I:prod(real, real). " +
			"∀m:num. " +
			"∀h:(num → (num → num) → num). " +
			"∀F G:((num → num) → num). " +
			"∀Z:set(num → real). " +
			"∀b:(num → real). " +
			"∀q:num. " +
			"∀S:set(num → real). " +
			"∀r s:real.",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"cone_context_on(K, ν, D)",
			"finite(Z)",
			"Z ≠ ∅",
			"b ∈ vec_plane",
			"∀a:(num → real). " +
				"    a ∈ Z ⇒ " +
				"    ∃ρ:(num → num). " +
				"        injective_on({i:num | i < m}, ρ) ∧ " +
				"        (∀i:num. " +
				"            i < m ⇒ " +
				"            ρ(i) < D.legs ∧ " +
				"            D.site(ρ(i)) = a ∧ " +
				"            (∀x:(num → num). ∀y:(num → num → num). " +
				"                x ∈ cone_assignments(D) ∧ D.body(x).coeff(y) ≠ K.zero ⇒ " +
				"                y(ρ(i)) = number_label(h(i, x))))",
			"∀x y:(num → num). " +
				"    x ∈ cone_assignments(D) ∧ y ∈ cone_assignments(D) ∧ (∀i:num. i < m ⇒ h(i, x) = h(i, y)) ⇒ " +
				"    F(x) = F(y)",
			"∀x y:(num → num). x ∈ cone_assignments(D) ∧ y ∈ cone_assignments(D) ∧ F(x) = F(y) ⇒ G(x) = G(y)",
			"∀x y:(num → num). " +
				"    x ∈ cone_assignments(D) ∧ y ∈ cone_assignments(D) ∧ G(x) = G(y) ∧ G(x) ≠ 0 ⇒ F(x) = F(y)",
			"cone_type(D, I, G)",
			"∀x:(num → num). x ∈ cone_assignments(D) ⇒ G(x) < q",
			"&0 < s",
			"s ≤ r",
			"finite(S)",
			"S ⊆ vec_plane",
			"∀j:num. j < D.legs ⇒ D.site(j) ∈ S",
			"b ∈ S",
			"∀i:num. i < D.arity ⇒ sector_rear_points(D.sector(i), r) ⊆ S",
		},
		Conclusion: "cone_value(K, p, cone_tap(K, D, F, b)) ≤ «byWidth»(D) ∨ " +
			"«rare» ≠ ∅ ∧ cone_value(K, p, cone_tap(K, D, F, b)) ≤ «byShare»(D)",
		Abbrev: Abbrev{
			{Name: "rare", Text: "{x:num → num | x ∈ cone_assignments(D) ∧ G(x) = 0}"},
			// The width b adds to Z beside the rear points of I at r.
			{Name: "widening", Text: "plane_width(Z ∪ {b} ∪ sector_rear_points(I, r)) - " +
				"plane_width(Z ∪ sector_rear_points(I, r))"},
			// The two bounds, with the value at a radius of a context C that has the assignments of D.
			{Name: "byWidth", Text: "λC:cone_context(A). " +
				"    cone_rear_value(K, p, C, r) + «widening» * log(&q) + plane_width(S) * log(&2)"},
			{Name: "byShare", Text: "λC:cone_context(A). " +
				"    cone_rear_value(K, p, C, s) + " +
				"    cone_rear_reference(C, s) + " +
				"    plane_width({λk:num. &0, b}) * log(&card(«rare»)) - " +
				"    r * (log(&card(cone_assignments(D))) - log(&card(«rare»))) + " +
				"    plane_width(S) * log(&2)"},
		},
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		p *Arrow[SiteTensor[A, Fun[Nat, Real]], Real],
		D *Expr[ConeContext[A]],
		I *Expr[Prod[Real, Real]],
		m *Expr[Nat],
		h *Arrow2[Nat, Fun[Nat, Nat], Nat],
		F, G *Arrow[Fun[Nat, Nat], Nat],
		Z *Expr[Set[Fun[Nat, Real]]],
		b *Arrow[Nat, Real],
		q *Expr[Nat],
		S *Expr[Set[Fun[Nat, Real]]],
		r, s *Expr[Real],
		functional tensor_functional.TensorFunctionalFact[on.K],
		context cone_context.ConeContextFact[on.K],
		finiteZ, nonemptyZ, onB, reads, readsDetermine, coarser, finer, typed, below, positive, smaller Fact,
		finiteS, sitesInPlane, legsInS, bInS, rearInS Fact,
	) {
		isField := ultrametric_log_abs.LogAbsField.Read(
			tensor_functional.TensorFunctionalValuation.Read(functional))
		positiveRadius := a.Have(
			"r is positive",
			"&0 < r",
			ByArith(positive, smaller))
		a.Cases(a.Term("m = 0"))
		a.When(
			"with no leg read F is constant on the assignments, and its tap is free",
			func(c *Argument, none Fact) {
				constant := c.Have(
					"F takes one value on the assignments: no value h(i, ·) is asked to agree",
					"∀x y:(num → num). x ∈ cone_assignments(D) ∧ y ∈ cone_assignments(D) ⇒ F(x) = F(y)",
					Derive(func(d *Argument) {
						x := d.FixAs[Fun[Nat, Nat]]("x")
						y := d.FixAs[Fun[Nat, Nat]]("y")
						both := d.Assume()
						d.Show(
							"there is no i below m",
							ByArith(readsDetermine.At(x, y), both, none))
					}))
				noLeg := c.Have(
					"what is asked of the legs that are read is asked of no leg",
					"injective_on({i:num | i < 0}, λi:num. i) ∧ "+
						"(∀i:num. i < 0 ⇒ i < D.legs ∧ D.site(i) = b) ∧ "+
						"(∀i:num. ∀x:(num → num). ∀y:(num → num → num). "+
						"    i < 0 ∧ x ∈ cone_assignments(D) ∧ D.body(x).coeff(y) ≠ K.zero ⇒ y(i) = (λk:num. 0)) ∧ "+
						"(∀i:num. ∀x:(num → num). i < 0 ∧ x ∈ cone_assignments(D) ⇒ finite(D.body(x).labels(i)))",
					ByArith(functions.InjectiveOnDef))
				free := c.Have(
					"so the tap of F at b, a value read off no leg, is free",
					"cone_value(K, p, cone_tap(K, D, F, b)) = cone_value(K, p, D)",
					By(
						functional,
						context,
						onB,
						noLeg,
						constant,
						At(
							ConeSiteReadTapFree,
							K,
							ν,
							p,
							D,
							c.TermAs[Nat]("0"),
							c.TermAs[Fun[Nat, Nat]]("λi:num. i"),
							c.TermAs[Fun3[Nat, Fun[Nat, Nat], Nat, Nat]]("λi:num. λx:(num → num). λk:num. 0"),
							F,
							b)))
				finitePoints := c.Have(
					"Z with b and the rear points of I at r is finite",
					"finite(Z ∪ {b} ∪ sector_rear_points(I, r))",
					By(
						finiteZ,
						finite_set.FiniteUnion,
						finite_set.FiniteSing,
						plane_sector.SectorRearPointsFinite.At(I, r)))
				wider := c.Have(
					"so b does not lower the width of Z with the rear points",
					"plane_width(Z ∪ sector_rear_points(I, r)) ≤ plane_width(Z ∪ {b} ∪ sector_rear_points(I, r))",
					BySets(
						finitePoints,
						nonemptyZ,
						At(
							tensor_mean_width.PlaneWidthMonotone,
							c.TermAs[Set[Fun[Nat, Real]]]("Z ∪ sector_rear_points(I, r)"),
							c.TermAs[Set[Fun[Nat, Real]]]("Z ∪ {b} ∪ sector_rear_points(I, r)"))))
				positiveQ := c.Have(
					"D has an assignment, where G lies below q, so q is positive",
					"0 < q",
					Derive(func(d *Argument) {
						x, assignment := d.UnpackAs[Fun[Nat, Nat]](
							d.Have(
								"D has an assignment",
								"∃x:(num → num). x ∈ cone_assignments(D)",
								BySets(cone_context.ConeAssignmentsFinite.Read(context))),
							"x")
						d.Show(
							"G lies below q there",
							ByArith(below.At(x), assignment))
					}))
				widthS := c.Have(
					"the width of S, which holds b, is not negative",
					"&0 ≤ plane_width(S)",
					BySets(functional, finiteS, sitesInPlane, bInS, tensor_functional.PlaneWidthNonneg.At(K, ν, p, S)))
				c.Show(
					"the first bound: the cone value of D is at most its "+
						"value at r, and what the bound adds is not negative",
					ByArith(
						free,
						wider,
						widthS,
						positiveQ,
						functional,
						context,
						positiveRadius,
						cone_value.ConeValueLimit.At(K, ν, p, D),
						real_exp_log.LogNonneg.At(c.TermAs[Real]("&q")),
						real_exp_log.LogNonneg.At(c.TermAs[Real]("&2"))))
			})
		a.Otherwise(
			"with a leg read at each point of Z, tap G at the points of Z first",
			func(c *Argument, some Fact) {
				positiveM := c.Have(
					"m is positive",
					"0 < m",
					ByArith(some))
				pointsOfZ := c.Have(
					"each point of Z is the site of a leg of D, so it lies in the plane and in S",
					"∀a:(num → real). a ∈ Z ⇒ a ∈ vec_plane ∧ a ∈ S",
					Derive(func(d *Argument) {
						point := d.FixAs[Fun[Nat, Real]]("a")
						inZ := d.Assume()
						_, legs := d.UnpackAs[Fun[Nat, Nat]](GroupPremises(inZ, reads.At(point)), "ρ")
						reading := d.Conjuncts(
							legs,
							"the legs of D that read at a are distinct",
							"each stands at a and carries the label of its value")
						first := d.TermAs[Nat]("ρ(0)")
						d.Show(
							"the leg ρ(0) of D stands at a",
							By(
								Normalized,
								reading[1].At(d.TermAs[Nat]("0")),
								positiveM,
								legsInS.At(first),
								cone_context.ConeLegsInPlane.Read(context).At(first)))
					}))
				inside := c.Have(
					"so Z lies in the plane and in S",
					"Z ⊆ vec_plane ∧ Z ⊆ S",
					BySets(pointsOfZ))
				coarseRead := c.Have(
					"the values read determine F, hence G",
					Statement{
						Binders: "∀x y:(num → num).",
						Hypotheses: []string{
							"x ∈ cone_assignments(D)",
							"y ∈ cone_assignments(D)",
							"∀i:num. i < m ⇒ h(i, x) = h(i, y)",
						},
						Conclusion: "G(x) = G(y)",
					},
					Derive(func(d *Argument) {
						x := d.FixAs[Fun[Nat, Nat]]("x")
						y := d.FixAs[Fun[Nat, Nat]]("y")
						same := d.Assume()
						d.Show(
							"F agrees at x and y, and G is a function of F",
							By(readsDetermine.At(x, y), coarser.At(x, y), same))
					}))
				E, made := c.UnpackAs[ConeContext[A]](
					GroupPremises(
						functional,
						context,
						reads,
						coarseRead,
						finiteZ,
						set_order.SubsetRefl.At(Z),
						inside,
						At(ConeSiteReadTapsContext, K, ν, p, D, m, h, G, Z, Z)),
					"E")
				kept := tapsContextClauses(c, made)
				finerE := c.Have(
					"on the assignments of E, those of D, G keeps F where it is not 0",
					Statement{
						Binders: "∀x y:(num → num).",
						Hypotheses: []string{
							"x ∈ cone_assignments(E)",
							"y ∈ cone_assignments(E)",
							"G(x) = G(y)",
							"G(x) ≠ 0",
						},
						Conclusion: "F(x) = F(y)",
					},
					By(finer, kept.assignments))
				belowE := c.Have(
					"and lies below q",
					"∀x:(num → num). x ∈ cone_assignments(E) ⇒ G(x) < q",
					By(below, kept.assignments))
				typedE := c.Have(
					"G has the type I in E, which has the variables and the sectors of D",
					"cone_type(E, I, G)",
					By(
						typed,
						kept.arity,
						kept.sectors,
						kept.assignments,
						cone_context.ConeTypeDef.At(D, I, G),
						cone_context.ConeTypeDef.At(E, I, G)))
				rearInSE := c.Have(
					"the rear points at r of the sectors of E lie in S",
					"∀i:num. i < E.arity ⇒ sector_rear_points(E.sector(i), r) ⊆ S",
					By(rearInS, kept.arity, kept.sectors))
				legsInSE := c.Have(
					"and so do the sites of the legs of E",
					"∀j:num. j < E.legs ⇒ E.site(j) ∈ S",
					Derive(func(d *Argument) {
						j := d.FixAs[Nat]("j")
						isLeg := d.Assume()
						where := d.Have(
							"the leg j of E stands at the site of a leg of D or at a point of Z",
							"(∃k:num. k < D.legs ∧ E.site(j) = D.site(k)) ∨ E.site(j) ∈ Z",
							By(kept.sites.At(j), isLeg))
						d.Show(
							"either way its site lies in S",
							where.SplitDisj(
								LeftHolds(
									"the site of a leg of D lies in S",
									Given(func(e *Argument, old Fact) {
										e.Show(
											"it is the site of a leg of D",
											By(old, legsInS))
									})),
								RightHolds(
									"a point of Z lies in S",
									Given(func(e *Argument, added Fact) {
										e.Show(
											"it is a point of Z",
											BySets(added, inside))
									}))))
					}))
				tappedE := c.TermAs[ConeContext[A]]("cone_tap(K, E, F, b)")
				bound := c.Have(
					"in E, which has the assignments of D, the value at r of the tap of F obeys the two bounds",
					"cone_rear_value(K, p, cone_tap(K, E, F, b), r) ≤ «byWidth»(E) ∨ "+
						"«rare» ≠ ∅ ∧ cone_rear_value(K, p, cone_tap(K, E, F, b), r) ≤ «byShare»(E)",
					Simp(Rev(kept.assignments)),
					By(
						functional,
						kept.context,
						onB,
						kept.taps,
						finerE,
						typedE,
						belowE,
						positive,
						smaller,
						finiteS,
						sitesInPlane,
						legsInSE,
						bInS,
						rearInSE,
						At(ConeTapCoarseRadiusBound, K, ν, p, E, I, F, G, Z, b, q, S, r, s)))
				sameReference := c.Have(
					"E has the variables, alphabets and sectors of D, so its rear reference",
					"cone_rear_reference(E, s) = cone_rear_reference(D, s)",
					Simp(Fwd(cone_value.ConeRearReferenceDef), Fwd(kept.arity), Fwd(kept.alphabets), Fwd(kept.sectors)),
					Basic())
				tappedContext := c.Have(
					"E with the tap of F at b is a context",
					"cone_context_on(K, ν, cone_tap(K, E, F, b))",
					By(isField, kept.context, onB, At(cone_tap.ConeTapStructure, K, ν, E, F, b)))
				c.Show(
					"the tap of F is worth in D at most its value at r in "+
						"E, where both bounds hold with E for D, worth at most D",
					ByArith(
						bound,
						sameReference,
						functional,
						tappedContext,
						positiveRadius,
						cone_value.ConeValueLimit.At(K, ν, p, tappedE),
						positive,
						onB,
						kept.worth.At(r),
						kept.worth.At(s),
						kept.further.At(F, b)))
			})
	}),
})}
