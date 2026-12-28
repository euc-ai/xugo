// window_rectangle.go — rectangles at one floor compare and join as their
// heights and their sets do; the greater of two windows at one floor is a
// window at that floor; and a rectangle on a Borel set of the cone whose radii
// lie between a positive lower bound and an upper bound is a window at its
// floor.

package tensor_window

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/measure/measurable_function"
	"github.com/euc-ai/xugo/library/proofs/measure/product_coordinates/product_coordinates"
	"github.com/euc-ai/xugo/library/proofs/real/real_sup_inf"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/vector/euclidean"
	"github.com/euc-ai/xugo/library/registry"
)

// WindowRectangleMax — the greater of two rectangles of one height at one floor
// below it is the rectangle on the union of their sets.
var WindowRectangleMax = windowRectangleMaxThm{family.Add(registry.ProofEntry{
	Name: "WindowRectangleMax",
	Key:  "prop_b04140ea39b9bb89",
	Build: family.Theorem(Statement{
		Binders:    "∀a h:real. ∀E F:set(num → real).",
		Hypotheses: []string{"a ≤ h"},
		Conclusion: "(λξ:(num → real). " +
			"    max(window_rectangle(a, h, E, ξ), window_rectangle(a, h, F, ξ))) = " +
			"window_rectangle(a, h, E ∪ F)",
	}, func(arg *Argument, a, h *Expr[Real], E, F *Expr[Set[Fun[Nat, Real]]], floor Fact) {
		arg.Show(
			"at every momentum both sides are h on E ∪ F and the floor off it",
			Funext(),
			StripQuant(),
			Simp(Fwd(WindowRectangleDef), Fwd(set_basic.InUnion)),
			ByArith(floor))
	}),
})}

// WindowRectangleHeight — of two rectangles on one set at one floor, the lower
// is below the higher at every momentum.
var WindowRectangleHeight = windowRectangleHeightThm{family.Add(registry.ProofEntry{
	Name: "WindowRectangleHeight",
	Key:  "prop_4bfd425b792b6bc1",
	Build: family.Theorem(Statement{
		Binders:    "∀a h u:real. ∀E:set(num → real). ∀ξ:(num → real).",
		Hypotheses: []string{"h ≤ u"},
		Conclusion: "window_rectangle(a, h, E, ξ) ≤ window_rectangle(a, u, E, ξ)",
	}, func(
		arg *Argument,
		a, h, u *Expr[Real],
		E *Expr[Set[Fun[Nat, Real]]],
		ξ *Arrow[Nat, Real],
		higher Fact,
	) {
		arg.Show(
			"on E the heights compare, and off it both are the floor",
			Simp(Fwd(WindowRectangleDef)),
			ByArith(higher))
	}),
})}

// WindowRectangleSubset — of two rectangles of one height at one floor below it,
// the one on a subset is below the other at every momentum.
var WindowRectangleSubset = windowRectangleSubsetThm{family.Add(registry.ProofEntry{
	Name: "WindowRectangleSubset",
	Key:  "prop_507fb1dcc7514ddb",
	Build: family.Theorem(Statement{
		Binders: "∀a h:real. ∀E F:set(num → real). ∀ξ:(num → real).",
		Hypotheses: []string{
			"a ≤ h",
			"E ⊆ F",
		},
		Conclusion: "window_rectangle(a, h, E, ξ) ≤ window_rectangle(a, h, F, ξ)",
	}, func(
		arg *Argument,
		a, h *Expr[Real],
		E, F *Expr[Set[Fun[Nat, Real]]],
		ξ *Arrow[Nat, Real],
		floor, subset Fact,
	) {
		inF := arg.Have(
			"a momentum of E lies in F",
			"ξ ∈ E ⇒ ξ ∈ F",
			BySets(subset))
		arg.Show(
			"on E both are h, and off E the first is the floor",
			Simp(Fwd(WindowRectangleDef)),
			ByArith(floor, inF))
	}),
})}

// MomentumWindowMax — the greater of two windows at one floor is a window at
// that floor: read on the cone it is the greater of the two readings, a
// measurable function; it lies between the floor and the greater of the two
// bounds; and it is the floor below the lesser of the two small radii, and
// outside the radii from the lesser lower end to the greater upper end.
var MomentumWindowMax = momentumWindowMaxThm{family.Add(registry.ProofEntry{
	Name: "MomentumWindowMax",
	Key:  "prop_97e4ccd00e7da465",
	Build: family.Theorem(Statement{
		Binders: "∀I:prod(real, real). ∀a:real. ∀f g:((num → real) → real).",
		Hypotheses: []string{
			"momentum_window(I, a, f)",
			"momentum_window(I, a, g)",
		},
		Conclusion: "momentum_window(I, a, λξ:(num → real). max(f(ξ), g(ξ)))",
	}, func(
		arg *Argument,
		I *Expr[Prod[Real, Real]],
		a *Expr[Real],
		f, g *Arrow[Fun[Nat, Real], Real],
		fWindow, gWindow Fact,
	) {
		type momentum = Fun[Nat, Real]
		fParts := arg.Conjuncts(
			arg.Unfolded(fWindow, MomentumWindowDef),
			"f is a profile at the floor a",
			"f is the floor outside a range of positive radii")
		gParts := arg.Conjuncts(
			arg.Unfolded(gWindow, MomentumWindowDef),
			"g is a profile at the floor a",
			"g is the floor outside a range of positive radii")
		fProfile := arg.Conjuncts(
			arg.Unfolded(fParts[0], MomentumProfileDef),
			"f read on the cone is measurable",
			"f lies between the floor and a bound",
			"f is the floor at small radii")
		gProfile := arg.Conjuncts(
			arg.Unfolded(gParts[0], MomentumProfileDef),
			"g read on the cone is measurable",
			"g lies between the floor and a bound",
			"g is the floor at small radii")
		_, fBounded := arg.UnpackAs[Real](fProfile[1], "M₁")
		_, gBounded := arg.UnpackAs[Real](gProfile[1], "M₂")
		_, fSmall := arg.UnpackAs[Real](fProfile[2], "δ₁")
		_, gSmall := arg.UnpackAs[Real](gProfile[2], "δ₂")
		fBelow := arg.Conjuncts(
			fSmall,
			"δ₁ is positive",
			"f is the floor at the radii below δ₁")
		gBelow := arg.Conjuncts(
			gSmall,
			"δ₂ is positive",
			"g is the floor at the radii below δ₂")
		_, _, fRange := arg.Unpack2As[Real, Real](fParts[1], "l₁", "u₁")
		_, _, gRange := arg.Unpack2As[Real, Real](gParts[1], "l₂", "u₂")
		fOutside := arg.Conjuncts(
			fRange,
			"l₁ is positive",
			"l₁ is below u₁",
			"f is the floor outside the radii from l₁ to u₁")
		gOutside := arg.Conjuncts(
			gRange,
			"l₂ is positive",
			"l₂ is below u₂",
			"g is the floor outside the radii from l₂ to u₂")
		plane := arg.TermAs[Set[momentum]]("vec_plane")
		borel := arg.TermAs[Set[Set[momentum]]]("borel_sets(euclidean_topology(2))")
		two := arg.TermAs[Nat]("2")
		reading := arg.Have(
			"read on the cone, the greater profile is the greater of the two readings",
			"(λξ:(num → real). COND(ξ ∈ momentum_cone(I), max(f(ξ), g(ξ)), a)) = "+
				"(λξ:(num → real). max(COND(ξ ∈ momentum_cone(I), f(ξ), a), COND(ξ ∈ momentum_cone(I), g(ξ), a)))",
			Funext(),
			StripQuant(),
			ByArith(real_sup_inf.MaxUpperBound, real_sup_inf.MaxLessEq))
		measurable := arg.Have(
			"so it is measurable on the Borel σ-algebra of the "+
				"plane, as the greater of two measurable functions",
			"real_measurable(vec_plane, "+
				"    borel_sets(euclidean_topology(2)), "+
				"    λξ:(num → real). COND(ξ ∈ momentum_cone(I), max(f(ξ), g(ξ)), a))",
			By(
				reading,
				fProfile[0],
				gProfile[0],
				measurable_function.RealMeasurableMax.At(
					plane,
					borel,
					arg.TermAs[Fun[momentum, Real]]("λξ:(num → real). COND(ξ ∈ momentum_cone(I), f(ξ), a)"),
					arg.TermAs[Fun[momentum, Real]]("λξ:(num → real). COND(ξ ∈ momentum_cone(I), g(ξ), a)")),
				product_coordinates.BorelSetsSigmaAlgebra.At(two),
				euclidean.VecPlaneDef))
		bounded := arg.Have(
			"the greater profile lies between the floor and the greater of the two bounds",
			"∃M:real. ∀ξ:(num → real). "+
				"    ξ ∈ momentum_cone(I) ∧ &0 < ξ(1) ⇒ a ≤ max(f(ξ), g(ξ)) ∧ max(f(ξ), g(ξ)) ≤ M",
			Witness(arg.TermAs[Real]("max(M₁, M₂)")),
			Derive(func(b *Argument) {
				ξ := b.FixAs[momentum]("ξ")
				inside := b.Assume()
				b.Show(
					"where both profiles lie between the floor and their bounds",
					ByArith(inside, fBounded.At(ξ), gBounded.At(ξ), real_sup_inf.MaxUpperBound, real_sup_inf.MaxLessEq))
			}))
		small := arg.Have(
			"below the lesser of the two small radii the greater profile is the floor",
			"∃δ:real. "+
				"    &0 < δ ∧ (∀ξ:(num → real). ξ ∈ momentum_cone(I) ∧ &0 < ξ(1) ∧ ξ(1) < δ ⇒ max(f(ξ), g(ξ)) = a)",
			Witness(arg.TermAs[Real]("min(δ₁, δ₂)")),
			SplitConj(
				Case(
					"the lesser of two positive radii is positive",
					ByArith(fBelow[0], gBelow[0], real_sup_inf.LessThanMin)),
				Case(
					"below it both profiles are the floor",
					Derive(func(b *Argument) {
						ξ := b.FixAs[momentum]("ξ")
						below := b.Assume()
						b.Show(
							"and so is their greater",
							ByArith(
								below,
								fBelow[1].At(ξ),
								gBelow[1].At(ξ),
								real_sup_inf.LessThanMin,
								real_sup_inf.MaxUpperBound,
								real_sup_inf.MaxLessEq))
					}))))
		outside := arg.Have(
			"outside the radii from the lesser lower end to the "+
				"greater upper end the greater profile is the floor",
			"∃l u:real. "+
				"    &0 < l ∧ "+
				"    l < u ∧ "+
				"    (∀ξ:(num → real). "+
				"        ξ ∈ momentum_cone(I) ∧ &0 < ξ(1) ∧ (ξ(1) < l ∨ u < ξ(1)) ⇒ max(f(ξ), g(ξ)) = a)",
			Witness(arg.TermAs[Real]("min(l₁, l₂)")),
			Witness(arg.TermAs[Real]("max(u₁, u₂)")),
			SplitConjAll(
				Case(
					"the lesser lower end is positive",
					ByArith(fOutside[0], gOutside[0], real_sup_inf.LessThanMin)),
				Case(
					"and below the greater upper end",
					ByArith(fOutside[1], real_sup_inf.MinLowerBound, real_sup_inf.MaxUpperBound)),
				Case(
					"outside that range both profiles are the floor",
					Derive(func(b *Argument) {
						ξ := b.FixAs[momentum]("ξ")
						beyond := b.Assume()
						b.Show(
							"and so is their greater",
							ByArith(
								beyond,
								fOutside[2].At(ξ),
								gOutside[2].At(ξ),
								real_sup_inf.LessThanMin,
								real_sup_inf.MaxLessThan,
								real_sup_inf.MaxUpperBound,
								real_sup_inf.MaxLessEq))
					}))))
		arg.Show(
			"so the greater profile is a window at the floor a",
			Unfold(MomentumWindowDef),
			Unfold(MomentumProfileDef),
			By(measurable, bounded, small, outside))
	}),
})}

// MomentumWindowRectangle — a rectangle profile on a Borel set of the cone
// whose radii lie between a positive lower bound and an upper bound, of which
// nothing is asked, is a window at its floor: read on
// the cone it is the floor plus h − a times the indicator of the set, a
// measurable function; it lies between a and h; and it is the floor at the
// radii below the lower bound l, and outside the radii from l to one more than
// the greater of l and the upper bound u, an upper end above l even when the
// set is empty and u is not.
var MomentumWindowRectangle = momentumWindowRectangleThm{family.Add(registry.ProofEntry{
	Name: "MomentumWindowRectangle",
	Key:  "prop_7e64440da22b4279",
	Build: family.Theorem(Statement{
		Binders: "∀I:prod(real, real). ∀a h:real. ∀E:set(num → real).",
		Hypotheses: []string{
			"a ≤ h",
			"E ⊆ momentum_cone(I)",
			"E ∈ borel_sets(euclidean_topology(2))",
			"∃l u:real. &0 < l ∧ (∀ξ:(num → real). ξ ∈ E ⇒ l ≤ ξ(1) ∧ ξ(1) ≤ u)",
		},
		Conclusion: "momentum_window(I, a, window_rectangle(a, h, E))",
	}, func(
		arg *Argument,
		I *Expr[Prod[Real, Real]],
		a, h *Expr[Real],
		E *Expr[Set[Fun[Nat, Real]]],
		floor, inCone, borelE, radii Fact,
	) {
		type momentum = Fun[Nat, Real]
		l, _, bounds := arg.Unpack2As[Real, Real](radii, "l", "u")
		radius := arg.Conjuncts(
			bounds,
			"l is positive",
			"the radii of E lie between l and u")
		positive, between := radius[0], radius[1]
		plane := arg.TermAs[Set[momentum]]("vec_plane")
		borel := arg.TermAs[Set[Set[momentum]]]("borel_sets(euclidean_topology(2))")
		two := arg.TermAs[Nat]("2")
		reading := arg.Have(
			"read on the cone, the rectangle is the floor plus h − a on E, which lies in the cone",
			"(λξ:(num → real). COND(ξ ∈ momentum_cone(I), window_rectangle(a, h, E, ξ), a)) = "+
				"(λξ:(num → real). a + COND(ξ ∈ E, h - a, &0))",
			Funext(),
			Derive(func(b *Argument) {
				b.FixAs[momentum]("ξ")
				inside := b.Have(
					"a point of E lies in the cone",
					"ξ ∈ E ⇒ ξ ∈ momentum_cone(I)",
					BySets(inCone))
				b.Show(
					"so both sides are h on E and a elsewhere",
					Simp(Fwd(WindowRectangleDef)),
					ByArith(inside))
			}))
		measurable := arg.Have(
			"so it is measurable on the Borel σ-algebra of the "+
				"plane, the indicator of the Borel set E being measurable",
			"real_measurable(vec_plane, "+
				"    borel_sets(euclidean_topology(2)), "+
				"    λξ:(num → real). COND(ξ ∈ momentum_cone(I), window_rectangle(a, h, E, ξ), a))",
			By(
				reading,
				borelE,
				measurable_function.RealMeasurableAdd.At(
					plane,
					borel,
					arg.TermAs[Fun[momentum, Real]]("λξ:(num → real). a"),
					arg.TermAs[Fun[momentum, Real]]("λξ:(num → real). COND(ξ ∈ E, h - a, &0)")),
				measurable_function.RealMeasurableConst.At(plane, borel, a),
				measurable_function.RealMeasurableIndicator.At(plane, borel, E, arg.TermAs[Real]("h - a")),
				product_coordinates.BorelSetsSigmaAlgebra.At(two),
				euclidean.VecPlaneDef))
		bounded := arg.Have(
			"the rectangle lies between the floor and its height",
			"∃M:real. ∀ξ:(num → real). "+
				"    ξ ∈ momentum_cone(I) ∧ &0 < ξ(1) ⇒ "+
				"    a ≤ window_rectangle(a, h, E, ξ) ∧ window_rectangle(a, h, E, ξ) ≤ M",
			Witness(h),
			Derive(func(b *Argument) {
				b.FixAs[momentum]("ξ")
				b.Assume()
				b.Show(
					"its two values are a and h",
					Simp(Fwd(WindowRectangleDef)),
					ByArith(floor))
			}))
		small := arg.Have(
			"below the radius l the rectangle is the floor",
			"∃δ:real. "+
				"    &0 < δ ∧ "+
				"    (∀ξ:(num → real). "+
				"        ξ ∈ momentum_cone(I) ∧ &0 < ξ(1) ∧ ξ(1) < δ ⇒ window_rectangle(a, h, E, ξ) = a)",
			Witness(l),
			SplitConj(
				Case(
					"l is positive",
					By(positive)),
				Case(
					"no momentum of radius below l lies in E",
					Derive(func(b *Argument) {
						ξ := b.FixAs[momentum]("ξ")
						below := b.Assume()
						b.Show(
							"so the rectangle is the floor there",
							Simp(Fwd(WindowRectangleDef)),
							ByArith(below, between.At(ξ)))
					}))))
		outside := arg.Have(
			"outside the radii from l to max(l, u) + 1 the rectangle is the "+
				"floor, an upper end above l even when E is empty and u is not",
			"∃l u:real. "+
				"    &0 < l ∧ "+
				"    l < u ∧ "+
				"    (∀ξ:(num → real). "+
				"        ξ ∈ momentum_cone(I) ∧ &0 < ξ(1) ∧ (ξ(1) < l ∨ u < ξ(1)) ⇒ "+
				"        window_rectangle(a, h, E, ξ) = a)",
			Witness(l),
			Witness(arg.TermAs[Real]("max(l, u) + &1")),
			SplitConjAll(
				Case(
					"l is positive",
					By(positive)),
				Case(
					"and strictly below max(l, u) + 1, wherever u lies",
					ByArith(real_sup_inf.MaxUpperBound)),
				Case(
					"no momentum outside that range lies in E",
					Derive(func(b *Argument) {
						ξ := b.FixAs[momentum]("ξ")
						beyond := b.Assume()
						b.Show(
							"so the rectangle is the floor there",
							Simp(Fwd(WindowRectangleDef)),
							ByArith(beyond, between.At(ξ), real_sup_inf.MaxUpperBound))
					}))))
		arg.Show(
			"so the rectangle is a window at the floor a",
			Unfold(MomentumWindowDef),
			Unfold(MomentumProfileDef),
			By(measurable, bounded, small, outside))
	}),
})}
