package tensor_spectrum_geometry

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/relations/closure"
	"github.com/euc-ai/xugo/library/proofs/relations/equivalence"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/registry"
)

// ForallInQuotientOnTriple — a property holds of every three classes of the quotient exactly when it
// holds of the classes of every three points: the quotient is the image of the class map.
var ForallInQuotientOnTriple = forallInQuotientOnTripleThm{family.Add(registry.ProofEntry{
	Name: "ForallInQuotientOnTriple",
	Key:  "prop_4348af47abe77cc4",
	Build: family.Theorem("∀c:set(A). ∀R:(A → A → bool). ∀P:(set(A) → set(A) → set(A) → bool). "+
		"    (∀s t u:set(A). "+
		"        s ∈ quotient_on(c, R) ∧ t ∈ quotient_on(c, R) ∧ u ∈ quotient_on(c, R) ⇒ P(s, t, u)) ⇔ "+
		"    ∀x y z:A. "+
		"        x ∈ c ∧ y ∈ c ∧ z ∈ c ⇒ "+
		"        P(equivalence_class(relation_on(c, R), x), "+
		"            equivalence_class(relation_on(c, R), y), "+
		"            equivalence_class(relation_on(c, R), z))",
		func(
			a *Argument,
			c *Expr[Set[A]],
			R *Arrow2[A, A, Bool],
			P *Expr[Fun3[Set[A], Set[A], Set[A], Bool]],
		) {
			a.Show(
				"the quotient is the image of c under the class map, and a quantifier "+
					"over three points of an image is one over three points of its source",
				Unfold(equivalence.QuotientOnDef),
				By(set_image.ForallInImageTriple))
		}),
})}

// ReflexiveTransitiveClosureReflects — a property that passes from the second point of each step of
// a relation back to the first passes back along its reflexive-transitive closure: its failure
// passes forward along each step, hence along the closure.
var ReflexiveTransitiveClosureReflects = reflexiveTransitiveClosureReflectsThm{family.Add(registry.ProofEntry{
	Name: "ReflexiveTransitiveClosureReflects",
	Key:  "prop_3c109dd7b0b76b92",
	Build: family.Theorem(Statement{
		Binders: "∀R:(A → A → bool). ∀P:(A → bool). ∀u v:A.",
		Hypotheses: []string{
			"∀x y:A. R(x, y) ∧ P(y) ⇒ P(x)",
			"reflexive_transitive_closure(R, u, v)",
			"P(v)",
		},
		Conclusion: "P(u)",
	}, func(
		a *Argument,
		R *Arrow2[A, A, Bool],
		P *Expr[Set[A]],
		u, v *Expr[A],
		back, chain, atEnd Fact,
	) {
		forward := a.Have(
			"the failure of the property passes forward along each step",
			"∀x y:A. R(x, y) ∧ ¬P(x) ⇒ ¬P(y)",
			Derive(func(b *Argument) {
				x := b.FixAs[A]("x")
				y := b.FixAs[A]("y")
				step := b.Assume()
				b.Show(
					"the property at y would pass back to x",
					By(back.At(x, y), step))
			}))
		a.Show(
			"a failure at u would reach v",
			By(
				Normalized,
				atEnd,
				forward,
				chain,
				closure.ReflexiveTransitiveClosurePreserves.At(R, a.TermAs[Set[A]]("λx:A. ¬P(x)"), u, v)))
	}),
})}
