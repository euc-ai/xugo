package pl_profiles

// The reading of a profile through its tables: a table's maximum as the
// supremum of its taps' values, the Lipschitz bound of one tap, and a
// profile read from, and built from, a finite family of tables.

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/analysis/finite_polyhedra"
	"github.com/euc-ai/xugo/library/proofs/real/real_ring"
	"github.com/euc-ai/xugo/library/proofs/vector/dot"
	"github.com/euc-ai/xugo/library/proofs/vector/euclidean"
	"github.com/euc-ai/xugo/library/registry"
)

// TapMaximumImage — the maximum of a table at a point is the supremum of
// the values its taps take there: the values the definition collects are
// the image of the table under evaluation at the point.
var TapMaximumImage = tapMaximumImageThm{family.Add(registry.ProofEntry{
	Name: "TapMaximumImage",
	Key:  "prop_45a1d963f7bcefdd",
	Build: family.Theorem(Statement{
		Binders:    "∀S:set(num → real). ∀x:(num → real).",
		Conclusion: "tap_maximum(S, x) = sup(image(λu:(num → real). plane_tap(u, x), S))",
	}, func(a *Argument, S *Expr[Set[Fun[Nat, Real]]], x *Arrow[Nat, Real]) {
		values := a.Have(
			"the values of the taps of S at x are the image of S",
			"{plane_tap(u, x):real | u:num → real | u ∈ S} = image(λu:(num → real). plane_tap(u, x), S)",
			BySets())
		a.Show(
			"so the table maximum is their supremum",
			Simp(Fwd(TapMaximumDef)),
			By(values))
	}),
})}

// TapLipschitz — a tap is Lipschitz with the norm of its slope as constant:
// the intercept cancels from the difference of two values, which is the
// dot product of the slope with the displacement, and Cauchy–Schwarz
// bounds that by the slope's norm times the distance.
var TapLipschitz = tapLipschitzThm{family.Add(registry.ProofEntry{
	Name: "TapLipschitz",
	Key:  "prop_5a210c91ab13b06a",
	Build: family.Theorem(Statement{
		Binders:    "∀u x y:(num → real).",
		Conclusion: "plane_tap(u, x) ≤ plane_tap(u, y) + ‖u‖_2 * dist⟨2⟩(x, y)",
	}, func(a *Argument, u, x, y *Arrow[Nat, Real]) {
		two := a.TermAs[Nat]("2")
		slope, from, to := a.VecAt[Real](two, "u"), a.VecAt[Real](two, "x"), a.VecAt[Real](two, "y")
		a.Show(
			"the difference of the two values is u·(x − y), at most ‖u‖ times the distance by Cauchy–Schwarz",
			Simp(Fwd(finite_polyhedra.PlaneTapDef)),
			ByArith(
				dot.SubRight.Read(real_ring.CommRing).At(slope, from, to),
				euclidean.VecDistDef.At(from, to),
				euclidean.CauchySchwarz.At(slope, a.VecAt[Real](two, "vec_sub(real_sub, x, y)"))))
	}),
})}

// ProfileTables — a profile is, on the plane, the least of the maxima of
// a finite nonempty family of finite nonempty tables, the minimum taken
// over the image of the family: the definition's family, with its values
// read as that image.
var ProfileTables = profileTablesThm{family.Add(registry.ProofEntry{
	Name: "ProfileTables",
	Key:  "prop_e9d8470bae93a247",
	Build: family.Theorem(Statement{
		Binders: "∀f:((num → real) → real).",
		Hypotheses: []string{
			"pl_profile(f)",
		},
		Conclusion: "∃C:set(set(num → real)). " +
			"    finite(C) ∧ " +
			"    C ≠ ∅ ∧ " +
			"    (∀S:set(num → real). S ∈ C ⇒ finite(S) ∧ S ≠ ∅) ∧ " +
			"    (∀x:(num → real). " +
			"        vec⟨2⟩(&0, x) ⇒ f(x) = inf(image(λS:set(num → real). tap_maximum(S, x), C)))",
	}, func(a *Argument, f *Arrow[Fun[Nat, Real], Real], profile Fact) {
		C, tables := a.UnpackAs[Set[Set[Fun[Nat, Real]]]](a.Unfolded(profile, PlProfileDef), "C")
		values := a.Have(
			"at each point the table maxima over C are the image of C",
			"∀x:(num → real). "+
				"    {tap_maximum(S, x):real | S:set(num → real) | S ∈ C} = "+
				"    image(λS:set(num → real). tap_maximum(S, x), C)",
			BySets())
		a.Take(C)
		a.Show(
			"C presents f",
			By(tables, values))
	}),
})}

// ProfileFromTables — conversely, a function that is, on the plane, the
// least of the maxima of a finite nonempty family of finite nonempty
// tables is a profile: the family witnesses the definition once its image
// is read as the set of values the definition takes the infimum of.
var ProfileFromTables = profileFromTablesThm{family.Add(registry.ProofEntry{
	Name: "ProfileFromTables",
	Key:  "prop_a5fce169c1b5f026",
	Build: family.Theorem(Statement{
		Binders: "∀f:((num → real) → real). ∀C:set(set(num → real)).",
		Hypotheses: []string{
			"finite(C)",
			"C ≠ ∅",
			"∀S:set(num → real). S ∈ C ⇒ finite(S) ∧ S ≠ ∅",
			"∀x:(num → real). vec⟨2⟩(&0, x) ⇒ f(x) = inf(image(λS:set(num → real). tap_maximum(S, x), C))",
		},
		Conclusion: "pl_profile(f)",
	}, func(
		a *Argument,
		f *Arrow[Fun[Nat, Real], Real],
		C *Expr[Set[Set[Fun[Nat, Real]]]],
		tables Fact,
	) {
		values := a.Have(
			"at each point the image of C is the set of its table maxima",
			"∀x:(num → real). "+
				"    {tap_maximum(S, x):real | S:set(num → real) | S ∈ C} = "+
				"    image(λS:set(num → real). tap_maximum(S, x), C)",
			BySets())
		a.Do(Simp(Fwd(PlProfileDef)))
		a.Take(C)
		a.Show(
			"C witnesses the definition",
			By(tables, values))
	}),
})}
