// pic_zero_extension.go — the classes of a finite level on the geometric
// curve: extending the constants of the level r to the closed constants of k
// takes its invertible pairs to invertible pairs of the geometric curve, of the
// same degree, and is an injective homomorphism on the classes of degree zero.

package geometric_curve

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/algebraic_element"
	"github.com/euc-ai/xugo/library/proofs/scheme/algebraic_curve"
	"github.com/euc-ai/xugo/library/proofs/scheme/curve_constant_extension"
	"github.com/euc-ai/xugo/library/proofs/scheme/smooth_curve"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/registry"
)

// PicZeroExtensionInjective — extending the constants of the level r to the
// closed constants of k keeps invertibility and degree of the pairs of the level,
// takes classes to classes, and on classes of degree zero is an injective
// homomorphism into Pic⁰ of the geometric curve. The level is a curve over the
// line whose function field is regular over its finite constants, which lie in
// the closed constants of k, and its extension by them is the geometric curve
// (FiniteLevelCurve); the statement is PairConstantExtension and
// PicZeroConstantExtension read there.
var PicZeroExtensionInjective = picZeroExtensionInjectiveThm{family.Add(registry.ProofEntry{
	Name: "PicZeroExtensionInjective",
	Key:  "prop_f04413d7d669ab2b",
	Reading: "The first conjunct holds of every invertible pair of the level, " +
		"of any degree; the homomorphism is stated on the classes of degree zero, " +
		"where the levels' groups are finite. The map of classes takes all nonzero " +
		"multiples in the geometric field, so the image of a class is a whole class.",
	Build: family.Theorem(Statement{
		Binders: "∀X:geometric_curve_on(A). ∀r:num.",
		Hypotheses: []string{
			"0 < r",
		},
		Conclusion: "(∀P:prod(set(A), set(A)). " +
			"    «levelInvertible»(r, P) ⇒ " +
			"    «geometricInvertible»(«toGeometricPair»(P)) ∧ " +
			"    «geometricDegree»(«toGeometricPair»(P)) = «levelDegree»(r, P) ∧ " +
			"    «toGeometricClass»(«levelClass»(r, P)) = «geometricClass»(«toGeometricPair»(P))) ∧ " +
			"group_homomorphism(«levelPicZero»(r), «geometricPicZero», «toGeometricClass») ∧ " +
			"injective_on(«levelPicZero»(r).carrier, «toGeometricClass»)",
	}, func(
		a *Argument,
		x Fact,
		r *Expr[Nat],
		positive Fact,
	) {
		curveX := smooth_curve.ReadGeometricCurve(a, x)
		M, K, k, A0, A1, A01, t :=
			curveX.Ambient,
			curveX.Functions,
			curveX.Constants,
			curveX.Chart0,
			curveX.Chart1,
			curveX.Overlap,
			curveX.Coordinate
		closed, fieldK, smooth := curveX.Closed, curveX.Subfield, curveX.Smooth
		closure := a.TermAs[Set[A]]("algebraic_elements(X.ambient, X.constants)")
		levelField, levelConstants :=
			a.TermAs[Set[A]]("«levelField»(r)"), a.TermAs[Set[A]]("«levelConstants»(r)")
		levelChart0, levelChart1, levelOverlap :=
			a.TermAs[Set[A]]("«levelChart0»(r)"),
			a.TermAs[Set[A]]("«levelChart1»(r)"),
			a.TermAs[Set[A]]("«levelOverlap»(r)")
		original := a.Have(
			"the constants of X form a subfield of its ambient "+
				"field, and its charts are subrings of its function field",
			"subfield(X.ambient, X.constants) ∧ "+
				"subring(field_ring(X.ambient), X.chart0) ∧ "+
				"subring(field_ring(X.ambient), X.chart1) ∧ "+
				"subring(field_ring(X.ambient), X.overlap) ∧ "+
				"X.chart0 ⊆ X.functions ∧ "+
				"X.chart1 ⊆ X.functions ∧ "+
				"X.overlap ⊆ X.functions",
			By(
				fieldK,
				smooth,
				curve_constant_extension.CurveChartsInField.Read(M).At(K, k, A0, A1, A01, t),
				smooth_curve.SmoothFiniteFieldCurveDef.At(
					a.TermAs[FieldOps[A]]("restrict_field(X.ambient, X.functions)"), k, A0, A1, A01, t),
				algebraic_curve.CurveOverLineChartsInField.Read(M).At(K, k, A0, A1, A01, t)))
		level := a.Have(
			"the level is a regular curve over the line, its constants inside "+
				"the closed ones, its composite with them the geometric field",
			"regular_function_field(X.ambient, «levelConstants»(r), «levelField»(r)) ∧ "+
				"«levelOverLine»(r) ∧ "+
				"«levelConstants»(r) ⊆ algebraic_elements(X.ambient, X.constants) ∧ "+
				"algebraic_elements(X.ambient, «levelConstants»(r)) = "+
				"algebraic_elements(X.ambient, X.constants) ∧ "+
				"constant_composite(X.ambient, «levelField»(r), algebraic_elements(X.ambient, X.constants)) = "+
				"«geometricField»",
			By(closed, fieldK, smooth, positive, FiniteLevelCurve.Read(x).At(r)))
		charts := a.Have(
			"the charts of the level span the geometric charts over the closed constants",
			"constant_chart(field_ring(X.ambient), "+
				"    algebraic_elements(X.ambient, X.constants), "+
				"    «levelChart0»(r)) = "+
				"«geometricChart0» ∧ "+
				"constant_chart(field_ring(X.ambient), "+
				"    algebraic_elements(X.ambient, X.constants), "+
				"    «levelChart1»(r)) = "+
				"«geometricChart1» ∧ "+
				"constant_chart(field_ring(X.ambient), "+
				"    algebraic_elements(X.ambient, X.constants), "+
				"    «levelOverlap»(r)) = "+
				"«geometricOverlap»",
			By(closed, fieldK, smooth, positive, original, FiniteLevelCurve.Read(x).At(r)))
		constants := a.Have(
			"the closed constants of k are a subfield, algebraic over the constants of the level",
			"subfield(X.ambient, algebraic_elements(X.ambient, X.constants)) ∧ "+
				"algebraic_elements(X.ambient, X.constants) ⊆ algebraic_elements(X.ambient, «levelConstants»(r))",
			By(
				original,
				level,
				algebraic_element.AlgebraicElementsSubfield.Read(M).At(k),
				set_order.SubsetRefl.At(closure)))
		pairs := a.Have(
			"extending the constants of the level keeps invertibility and degree, and takes classes to classes",
			Statement{
				Binders:    "∀P:prod(set(A), set(A)).",
				Hypotheses: []string{"«levelInvertible»(r, P)"},
				Conclusion: "«geometricInvertible»(«toGeometricPair»(P)) ∧ " +
					"«geometricDegree»(«toGeometricPair»(P)) = «levelDegree»(r, P) ∧ " +
					"«toGeometricClass»(«levelClass»(r, P)) = «geometricClass»(«toGeometricPair»(P))",
			},
			Derive(func(b *Argument) {
				P := b.FixAs[Prod[Set[A], Set[A]]]("P")
				invertible := b.Assume()
				b.Show(
					"read the extension of the pairs of a curve over the line at the level",
					By(
						level,
						charts,
						constants,
						invertible,
						curve_constant_extension.PairConstantExtension.Read(M).At(
							levelField, levelConstants, closure, levelChart0, levelChart1, levelOverlap, t, P)))
			}))
		classes := a.Have(
			"on the classes of degree zero, extending the constants is an injective homomorphism",
			"group_homomorphism(«levelPicZero»(r), «geometricPicZero», «toGeometricClass») ∧ "+
				"injective_on(«levelPicZero»(r).carrier, «toGeometricClass»)",
			By(
				level,
				charts,
				constants,
				curve_constant_extension.PicZeroConstantExtension.Read(M).At(
					levelField, levelConstants, closure, levelChart0, levelChart1, levelOverlap, t)))
		a.Show(
			"the pairs and the classes of degree zero of the level, extended",
			By(pairs, classes))
	}),
})}
