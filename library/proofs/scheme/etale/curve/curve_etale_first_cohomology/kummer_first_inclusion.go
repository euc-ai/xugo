// kummer_first_inclusion.go — the units over the geometric curve are n-th
// powers: each has an n-th root among them.

package curve_etale_first_cohomology

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/algebraic_closure"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/algebraic_element"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/scheme/curve_constant_extension"
	"github.com/euc-ai/xugo/library/proofs/scheme/etale/curve/curve_etale_sheaves"
	"github.com/euc-ai/xugo/library/proofs/scheme/smooth_curve"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// GeometricBaseUnitRoots — every unit over the geometric curve has an n-th
// root among them, n positive: the units over the curve are the nonzero
// closed constants (GeometricBaseUnits), an algebraically closed field
// (AlgebraicElementsClosed), where a nonzero element has a nonzero n-th root
// (NthRootInClosedField).
var GeometricBaseUnitRoots = geometricBaseUnitRootsThm{family.Add(registry.ProofEntry{
	Name: "GeometricBaseUnitRoots",
	Key:  "prop_e32c6ab13bf81edd",
	Build: family.Theorem(Statement{
		Binders: "∀X:geometric_curve_on(A). ∀n:num. ∀u:A.",
		Hypotheses: []string{
			"0 < n",
			"u ∈ etale_units(«separableField», «geometricBase»).carrier",
		},
		Conclusion: "∃w:A. " +
			"    w ∈ etale_units(«separableField», «geometricBase»).carrier ∧ " +
			"    monoid_pow(X.ambient.mul, X.ambient.one, w, n) = u",
	}, func(
		a *Argument,
		x Fact,
		n *Expr[Nat],
		u *Expr[A],
		positive, unit Fact,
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
		closed := curveX.Closed
		sub := curveX.Subfield
		curve := curveX.Smooth
		constants := a.TermAs[Set[A]]("algebraic_elements(X.ambient, X.constants)")
		fields := a.Conjuncts(
			a.Have(
				"k and the closed constants are subfields of M, the closed constants a field",
				"subfield(X.ambient, X.constants) ∧ "+
					"subfield(X.ambient, algebraic_elements(X.ambient, X.constants)) ∧ "+
					"field_on(restrict_field(X.ambient, algebraic_elements(X.ambient, X.constants)))",
				By(
					sub,
					curve,
					curve_constant_extension.CurveChartsInField.Read(M).At(K, k, A0, A1, A01, t),
					algebraic_element.AlgebraicElementsSubfield.Read(M).At(k),
					field.SubfieldFieldOn.Read(M).At(constants))),
			"k is a subfield",
			"so are the closed constants",
			"which form a field")
		closedConstants := a.Have(
			"the closed constants are an algebraically closed field",
			"algebraically_closed_field(restrict_field(X.ambient, algebraic_elements(X.ambient, X.constants)))",
			By(
				closed,
				fields[0],
				algebraic_closure.AlgebraicElementsClosed.Read(M).AsFact().At(k),
				algebraic_closure.AlgebraicallyClosedDef.At(
					a.TermAs[FieldOps[A]]("restrict_field(X.ambient, algebraic_elements(X.ambient, X.constants))")),
				field.RestrictFieldDef))
		units := a.Have(
			"the units over the curve are the nonzero closed constants",
			"etale_units(«separableField», «geometricBase»).carrier = "+
				"algebraic_elements(X.ambient, X.constants) ∖ {X.ambient.zero}",
			By(curve_etale_sheaves.GeometricBaseUnits.Read(x)))
		member := a.Have(
			"u is a nonzero closed constant",
			"u ∈ algebraic_elements(X.ambient, X.constants) ∧ u ≠ X.ambient.zero",
			By(units, unit, set_basic.InDiff, set_basic.InSing))
		root := a.Have(
			"which has a nonzero n-th root among the closed constants",
			"∃w:A. "+
				"    w ∈ algebraic_elements(X.ambient, X.constants) ∧ "+
				"    w ≠ X.ambient.zero ∧ "+
				"    monoid_pow(X.ambient.mul, X.ambient.one, w, n) = u",
			By(
				closedConstants,
				positive,
				member,
				algebraic_closure.NthRootInClosedField.Read(fields[2]).AsFact().At(u, n),
				field.RestrictFieldDef))
		a.Show(
			"a unit over the curve",
			By(root, units, set_basic.InDiff, set_basic.InSing))
	}),
})}
