// The four clauses of a manifold form, read one at a time.

package differential_form

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/manifold/smooth_manifold"
	"github.com/euc-ai/xugo/library/registry"
)

// FormManifold — a manifold form lives on a smooth manifold.
var FormManifold = formManifoldThm{family.Add(registry.ProofEntry{
	Name: "FormManifold",
	Key:  "prop_c5f8a23abad43785",
	Build: family.Theorem(Statement{
		Binders: "∀M:manifold_ops(A). " +
			"∀k:num. " +
			"∀ω:(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real).",
		Hypotheses: []string{"manifold_form_on(M, k, ω)"},
		Conclusion: "smooth_manifold_on(M)",
	},
		func(
			a *Argument,
			M *Expr[smooth_manifold.ManifoldOps[A]],
			k *Expr[Nat],
			ω *Expr[Fun3[Prod[Set[A], Fun2[A, Nat, Real]], Fun[Nat, Real], Fun2[Nat, Nat, Real], Real]],
			form Fact,
		) {
			a.Show(
				"a manifold form is on a smooth manifold",
				By(form, FormOnDef.At(M, k, ω)))
		}),
})}

// FormComponent — at a compatible chart, a manifold form's component is a
// Euclidean form of the same degree on the chart's coordinate image.
var FormComponent = formComponentThm{family.Add(registry.ProofEntry{
	Name: "FormComponent",
	Key:  "prop_92f12ba89f7c91d4",
	Build: family.Theorem(Statement{
		Binders: "∀M:manifold_ops(A). " +
			"∀k:num. " +
			"∀ω:(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real). " +
			"∀c:prod(set(A), A → num → real).",
		Hypotheses: []string{"manifold_form_on(M, k, ω)", "compatible_chart(M, c)"},
		Conclusion: "vec_form_on⟨M.dim⟩(«chart image»(c), k, ω(c))",
	},
		func(
			a *Argument,
			M *Expr[smooth_manifold.ManifoldOps[A]],
			k *Expr[Nat],
			ω *Expr[Fun3[Prod[Set[A], Fun2[A, Nat, Real]], Fun[Nat, Real], Fun2[Nat, Nat, Real], Real]],
			c *Expr[Prod[Set[A], Fun2[A, Nat, Real]]],
			given Fact,
		) {
			a.Show(
				"a manifold form reads as a Euclidean form through every compatible chart",
				By(given, FormOnDef.At(M, k, ω)))
		}),
})}

// FormVanishesOff — a manifold form carries the zero form at every chart
// that is not compatible.
var FormVanishesOff = formVanishesOffThm{family.Add(registry.ProofEntry{
	Name: "FormVanishesOff",
	Key:  "prop_50ced156f8e55663",
	Build: family.Theorem(Statement{
		Binders: "∀M:manifold_ops(A). " +
			"∀k:num. " +
			"∀ω:(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real). " +
			"∀c:prod(set(A), A → num → real).",
		Hypotheses: []string{"manifold_form_on(M, k, ω)", "¬compatible_chart(M, c)"},
		Conclusion: "ω(c) = «zero»",
	},
		func(
			a *Argument,
			M *Expr[smooth_manifold.ManifoldOps[A]],
			k *Expr[Nat],
			ω *Expr[Fun3[Prod[Set[A], Fun2[A, Nat, Real]], Fun[Nat, Real], Fun2[Nat, Nat, Real], Real]],
			c *Expr[Prod[Set[A], Fun2[A, Nat, Real]]],
			given Fact,
		) {
			a.Show(
				"a manifold form is zero off the compatible charts",
				By(given, FormOnDef.At(M, k, ω)))
		}),
})}

// FormOverlap — on the overlap of two compatible charts, a manifold form's
// component at the one is the pullback of its component at the other along
// the transition map.
var FormOverlap = formOverlapThm{family.Add(registry.ProofEntry{
	Name: "FormOverlap",
	Key:  "prop_51bbf3961e8ab337",
	Build: family.Theorem(Statement{
		Binders: "∀M:manifold_ops(A). " +
			"∀k:num. " +
			"∀ω:(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real). " +
			"∀c d:prod(set(A), A → num → real).",
		Hypotheses: []string{
			"manifold_form_on(M, k, ω)",
			"compatible_chart(M, c)",
			"compatible_chart(M, d)",
		},
		Conclusion: "normalize_on(«overlap»(c, d), λP:(num → num → real). &0, ω(c)) = " +
			"vec_form_pullback⟨M.dim, M.dim⟩(«overlap»(c, d), k, «transition»(c, d), ω(d))",
	},
		func(
			a *Argument,
			M *Expr[smooth_manifold.ManifoldOps[A]],
			k *Expr[Nat],
			ω *Expr[Fun3[Prod[Set[A], Fun2[A, Nat, Real]], Fun[Nat, Real], Fun2[Nat, Nat, Real], Real]],
			c, d *Expr[Prod[Set[A], Fun2[A, Nat, Real]]],
			given Fact,
		) {
			a.Show(
				"the components at two compatible charts agree by pullback on their overlap",
				By(given, FormOnDef.At(M, k, ω)))
		}),
})}
