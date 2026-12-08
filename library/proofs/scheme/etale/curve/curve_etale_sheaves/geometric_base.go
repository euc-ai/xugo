// geometric_base.go — the sheaves of the étale site read at the geometric
// curve itself, the terminal object: the units are the nonzero closed
// constants, and the divisors and the divisors of functions are those of the
// geometric curve.

package curve_etale_sheaves

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/algebraic_element"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/function_module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/tate_module"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_real_lift"
	"github.com/euc-ai/xugo/library/proofs/scheme/algebraic_curve"
	"github.com/euc-ai/xugo/library/proofs/scheme/curve_constant_extension"
	"github.com/euc-ai/xugo/library/proofs/scheme/curve_degree"
	"github.com/euc-ai/xugo/library/proofs/scheme/etale/curve/curve_etale_site"
	"github.com/euc-ai/xugo/library/proofs/scheme/geometric_curve"
	"github.com/euc-ai/xugo/library/proofs/scheme/smooth_curve"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
	"github.com/euc-ai/xugo/prover/proof"
)

// GeometricBaseUnits — the units over the geometric curve are the nonzero
// closed constants: the functions regular on the curve are the common members
// of its two charts, which meet in the closed constants, and those form a
// field, whose units are its nonzero members.
var GeometricBaseUnits = geometricBaseUnitsThm{family.Add(registry.ProofEntry{
	Name: "GeometricBaseUnits",
	Key:  "prop_fef6c50e017c2ad6",
	Build: family.Theorem(
		"∀X:geometric_curve_on(A). "+
			"    etale_units(«separableField», «geometricBase»).carrier = "+
			"    algebraic_elements(X.ambient, X.constants) ∖ {X.ambient.zero}",
		func(
			a *Argument,
			x Fact,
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
			sub := curveX.Subfield
			curve := curveX.Smooth
			constants := a.TermAs[Set[A]]("algebraic_elements(X.ambient, X.constants)")
			meet := a.Have(
				"the two charts meet in the closed constants",
				"«geometricChart0» ∩ «geometricChart1» = algebraic_elements(X.ambient, X.constants)",
				By(
					sub,
					curve,
					geometric_curve.GeometricCurveOverLine.Read(M).At(K, k, A0, A1, A01, t),
					algebraic_curve.CurveOverLineDef))
			constantField := a.Have(
				"the closed constants form a field",
				"field_on(restrict_field(X.ambient, algebraic_elements(X.ambient, X.constants)))",
				By(
					sub,
					curve,
					curve_constant_extension.CurveChartsInField.Read(M).At(K, k, A0, A1, A01, t),
					smooth_curve.SmoothFiniteFieldCurveDef.At(
						a.TermAs[FieldOps[A]]("restrict_field(X.ambient, X.functions)"), k, A0, A1, A01, t),
					algebraic_element.AlgebraicElementsSubfield.Read(M).At(k),
					field.SubfieldFieldOn.Read(M).At(constants)))
			ring := a.Have(
				"their ring in the ambient field is the ring of that field",
				"restrict_ring(field_ring(«separableField»), algebraic_elements(X.ambient, X.constants)) = "+
					"field_ring(restrict_field(X.ambient, algebraic_elements(X.ambient, X.constants)))",
				Simp(Fwd(module_record.RestrictRingDef), Fwd(field.FieldRingDef), Fwd(field.RestrictFieldDef)),
				Refl())
			a.Show(
				"so the units of the curve are the units of the closed constants, their nonzero members",
				Simp(
					Fwd(EtaleUnitsDef),
					Fwd(tate_module.GroupIntegerModuleDef),
					Fwd(group.RestrictGroupDef),
					Fwd(pairs.Fst),
					Fwd(pairs.Snd),
					Fwd(meet),
					Fwd(ring)),
				BySets(field.UnitIffNonzeroOn.Read(constantField)))
		}),
})}

// GeometricBaseDivisors — the divisors of the geometric curve as an object of
// its site are the divisors of the geometric curve, added coefficient by
// coefficient; the divisor of a function there is its divisor on the curve;
// and its rational units are the nonzero functions of the geometric function
// field. The object's function field and closed points are the curve's
// (CurveEtaleSite), and its closed points are its regular points
// (GeometricPointsRegular).
var GeometricBaseDivisors = geometricBaseDivisorsThm{family.Add(registry.ProofEntry{
	Name: "GeometricBaseDivisors",
	Key:  "prop_219e7feb5ed816e8",
	Build: family.Theorem(Statement{
		Binders: "∀X:geometric_curve_on(A).",
		Conclusion: "(∀D:(prod(set(A), set(A)) → int). " +
			"    D ∈ «baseDivisors».carrier ⇔ «geometricDivisor»(D)) ∧ " +
			"(∀D E:(prod(set(A), set(A)) → int). " +
			"    D ∈ «baseDivisors».carrier ∧ E ∈ «baseDivisors».carrier ⇒ " +
			"    «baseDivisors».add(D, E) = (λP:prod(set(A), set(A)). D(P) + E(P))) ∧ " +
			"(∀g:A. etale_divisor_map(«separableField», «geometricBase», g) = «principalDivisor»(g)) ∧ " +
			"etale_rational_units(«separableField», «geometricBase»).carrier = " +
			"«geometricField» ∖ {X.ambient.zero}",
		Abbrev: Abbrev{
			// The regular points of the geometric curve.
			{Name: "regular", Text: "biaffine_regular_point(«geometricRing», " +
				"    algebraic_elements(X.ambient, X.constants), " +
				"    «geometricChart0», " +
				"    «geometricChart1», " +
				"    «geometricOverlap»)"},
		},
	}, func(
		a *Argument,
		x Fact,
	) {
		facts := a.Have(
			"the object's function field and closed points are the "+
				"curve's, whose closed points are its regular points",
			"etale_chart_field(«separableField», «geometricBase») = «geometricField» ∧ "+
				"etale_chart_points(«separableField», «geometricBase») = «geometricClosedPoints» ∧ "+
				"(∀P:prod(set(A), set(A)). «geometricClosedPoint»(P) ⇔ «regular»(P))",
			By(curve_etale_site.CurveEtaleSite.Read(x), geometric_curve.GeometricPointsRegular.Read(x)))
		parts := a.Conjuncts(
			facts,
			"the function field is the geometric function field",
			"the closed points are the geometric closed points",
			"which are the regular points")
		functionField, regular := parts[0], parts[2]
		points := a.Have(
			"so a closed point of the object is a closed point of the curve",
			"∀P:prod(set(A), set(A)). "+
				"    P ∈ etale_chart_points(«separableField», «geometricBase») ⇔ «geometricClosedPoint»(P)",
			BySets(parts[1]))
		unfold := []proof.SimpRule{
			Fwd(EtaleDivisorsDef),
			Fwd(module_record.RestrictModuleDef),
			Fwd(function_module.IndexedProductModuleDef),
			Fwd(indexed_functions.IndexedFunctionsDef),
			Fwd(module_record.RegularModuleDef),
			Fwd(points),
		}
		support := a.Have(
			"a function nonzero only at closed points has its support among them",
			Statement{
				Binders:    "∀D:(prod(set(A), set(A)) → int).",
				Hypotheses: []string{"∀P:prod(set(A), set(A)). D(P) ≠ &0 ⇒ «geometricClosedPoint»(P)"},
				Conclusion: "{x:prod(set(A), set(A)) | «geometricClosedPoint»(x) ∧ D(x) ≠ &0} = " +
					"fun_support(int_of_num(0), D)",
			},
			Derive(func(b *Argument) {
				b.FixAs[Fun[Prod[Set[A], Set[A]], Int]]("D")
				onPoints := b.Assume()
				b.Show(
					"both are the points where D is not zero",
					BySets(onPoints, functions.FunSupportDef))
			}))
		members := a.Have(
			"a divisor of the object is a divisor of the curve",
			"∀D:(prod(set(A), set(A)) → int). D ∈ «baseDivisors».carrier ⇔ «geometricDivisor»(D)",
			Derive(func(b *Argument) {
				D := b.FixAs[Fun[Prod[Set[A], Set[A]], Int]]("D")
				b.Iff()
				b.Forward(
					"a function zero off the closed points, nonzero at finitely many",
					func(c *Argument, given Fact) {
						inside := c.Simplified(given, unfold...)
						onPoints := c.Have(
							"it is nonzero only at closed points",
							"∀P:prod(set(A), set(A)). D(P) ≠ &0 ⇒ «geometricClosedPoint»(P)",
							By(inside))
						c.Show(
							"so its support is finite and made of regular points",
							Unfold(curve_degree.CurveDivisorDef),
							By(inside, onPoints, regular, support.At(D)))
					})
				b.Backward(
					"a divisor of the curve is nonzero only at regular points, finitely many",
					func(c *Argument, given Fact) {
						divisor := c.Unfolded(given, curve_degree.CurveDivisorDef)
						onPoints := c.Have(
							"it is nonzero only at closed points",
							"∀P:prod(set(A), set(A)). D(P) ≠ &0 ⇒ «geometricClosedPoint»(P)",
							By(divisor, regular))
						finitely := c.Have(
							"at finitely many of them",
							"finite({x:prod(set(A), set(A)) | «geometricClosedPoint»(x) ∧ D(x) ≠ &0})",
							By(divisor, GroupPremises(onPoints, support.At(D))))
						c.Show(
							"so it is a function on the closed points with finite support",
							Simp(unfold...),
							By(onPoints, finitely, set_basic.InUniv))
					})
			}))
		sums := a.Have(
			"two divisors of the object add coefficient by coefficient",
			Statement{
				Binders:    "∀D E:(prod(set(A), set(A)) → int).",
				Hypotheses: []string{"D ∈ «baseDivisors».carrier", "E ∈ «baseDivisors».carrier"},
				Conclusion: "«baseDivisors».add(D, E) = (λP:prod(set(A), set(A)). D(P) + E(P))",
			},
			Derive(func(b *Argument) {
				b.FixAs[Fun[Prod[Set[A], Set[A]], Int]]("D")
				b.FixAs[Fun[Prod[Set[A], Set[A]], Int]]("E")
				given := b.Assume()
				inside := b.Simplified(given, unfold...)
				b.Show(
					"the module adds the coefficients at the closed points and puts zero elsewhere",
					Simp(append(unfold, Fwd(int_real_lift.IntRingDef))...),
					Derive(func(c *Argument) {
						c.FixAs[Prod[Set[A], Set[A]]]("Q")
						c.Cases(c.Term("«geometricClosedPoint»(Q)"))
						c.When(
							"at a closed point it is the sum of the coefficients",
							func(d *Argument, point Fact) {
								d.Show(
									"the sum",
									By(point))
							})
						c.Otherwise(
							"off the closed points both coefficients are zero",
							func(d *Argument, off Fact) {
								d.Show(
									"so their sum is zero",
									ByArith(off, inside))
							})
					}))
			}))
		principal := a.Have(
			"the divisor of a function on the object is its divisor on the curve",
			"∀g:A. etale_divisor_map(«separableField», «geometricBase», g) = «principalDivisor»(g)",
			a.ForEach(func(g *Expr[A]) Action {
				return Chain(
					Funext(),
					Simp(
						Fwd(EtaleDivisorMapDef),
						Fwd(points),
						Fwd(functionField),
						Fwd(module_record.RestrictRingDef),
						Fwd(field.FieldRingDef),
						Fwd(field.RestrictFieldDef),
						Fwd(pairs.Fst),
						Fwd(pairs.Snd)),
					Basic())
			}))
		rational := a.Have(
			"the rational units of the object are the nonzero functions of the geometric function field",
			"etale_rational_units(«separableField», «geometricBase»).carrier = "+
				"«geometricField» ∖ {X.ambient.zero}",
			Simp(
				Fwd(EtaleRationalUnitsDef),
				Fwd(tate_module.GroupIntegerModuleDef),
				Fwd(group.RestrictGroupDef),
				Fwd(functionField),
				Fwd(field.RestrictFieldDef)),
			Basic())
		a.Show(
			"the four identifications",
			By(members, sums, principal, rational))
	}),
})}
