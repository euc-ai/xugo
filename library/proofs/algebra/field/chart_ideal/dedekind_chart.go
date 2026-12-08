// dedekind_chart.go — a Dedekind chart over a field of constants, and a
// maximal ideal unramified over a subring below it.

package chart_ideal

import (
	"github.com/euc-ai/xugo/library/registry"
)

// DedekindChartDef — S is a Dedekind chart over k inside L: every nonzero
// ideal of S is invertible, as a fractional ideal in L, and of finite
// codimension over k.
var DedekindChartDef = dedekindChartDefThm{family.Define(registry.DefEntry{
	Name:  "DedekindChartDef",
	Key:   "prop_60f34bb987dcf3fc",
	Const: "dedekind_chart",
	Type:  "field_ops(A) → set(A) → set(A) → bool",
	Equations: []string{
		"∀L:field_ops(A). ∀k S:set(A). " +
			"    dedekind_chart(L, k, S) ⇔ " +
			"    (∀I:set(A). " +
			"        ring_ideal(«chart», I) ∧ I ≠ {L.zero} ⇒ " +
			"        invertible_fractional(field_ring(L), S, I) ∧ " +
			"        finite_dimensional(«constants», quotient_module(«chartModule», I)))",
	},
	Reading: "The coordinate ring of an affine chart of a regular curve over k is one, and so " +
		"is a field containing k, which has no nonzero proper ideal. Nothing asks k to lie in S or " +
		"S to be a subring: a statement that reads the quotients as k-spaces states that beside it.",
})}

// UnramifiedOverDef — the maximal ideal m of B is unramified over S: it lies
// over a nonzero maximal ideal of S, which does not lie in the square of m.
var UnramifiedOverDef = unramifiedOverDefThm{family.Define(registry.DefEntry{
	Name:  "UnramifiedOverDef",
	Key:   "prop_2d2f9eee22fdc51b",
	Const: "unramified_over",
	Type:  "field_ops(A) → set(A) → set(A) → set(A) → bool",
	Equations: []string{
		"∀L:field_ops(A). ∀S B m:set(A). " +
			"    unramified_over(L, S, B, m) ⇔ " +
			"    maximal_ideal(«chart», m ∩ S) ∧ " +
			"    m ∩ S ≠ {L.zero} ∧ " +
			"    ¬(m ∩ S ⊆ ideal_mul(restrict_ring(field_ring(L), B), m, m))",
	},
	Reading: "Over Dedekind charts S ⊆ B the condition is that m ∩ S " +
		"generates m after inverting an element off m: the ramification index of " +
		"m over m ∩ S is one. The residue extension is not asked to be separable.",
})}
