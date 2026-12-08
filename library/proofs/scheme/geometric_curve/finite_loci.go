// finite_loci.go — two finite sets of closed points of the geometric curve:
// the zeros of a nonzero function where it is regular, and the points off
// chart zero.

package geometric_curve

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/scheme/algebraic_curve"
	"github.com/euc-ai/xugo/library/proofs/scheme/curve_degree"
	"github.com/euc-ai/xugo/library/proofs/scheme/regular_point"
	"github.com/euc-ai/xugo/library/proofs/scheme/smooth_curve"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// GeometricFiniteRegularZeros — on any set of closed points where a nonzero
// function of the geometric field is regular, it vanishes at finitely many: a
// zero has positive order there, so it lies in the support of the principal
// divisor, which is finite.
var GeometricFiniteRegularZeros = geometricFiniteRegularZerosThm{family.Add(registry.ProofEntry{
	Name: "GeometricFiniteRegularZeros",
	Key:  "prop_cb36a474d9a16753",
	Build: family.Theorem(Statement{
		Abbrev: Abbrev{
			{Name: "ord", Text: "regular_point_order(«geometricRing», «geometricChart0», «geometricChart1»)"},
		}, Binders: "∀X:geometric_curve_on(A). ∀f:A. ∀T:set(prod(set(A), set(A))).",
		Hypotheses: []string{
			"f ∈ «geometricField»",
			"f ≠ X.ambient.zero",
			"∀P:prod(set(A), set(A)). P ∈ T ⇒ «geometricClosedPoint»(P) ∧ f ∈ «pointLocalRing»(P)",
		},
		Conclusion: "finite({P:prod(set(A), set(A)) | P ∈ T ∧ «pointValue»(P, f) = X.ambient.zero})",
	}, func(
		a *Argument,
		x Fact,
		f *Expr[A],
		T *Expr[Set[Prod[Set[A], Set[A]]]],
		inField, nonzero, regularOnT Fact,
	) {
		curveX := smooth_curve.ReadGeometricCurve(a, x)
		t := curveX.Coordinate
		closed, sub, smooth := curveX.Closed, curveX.Subfield, curveX.Smooth
		data := readGeometricCurve(a, x)
		L := a.TermAs[FieldOps[A]]("«geometricFunctionField»")
		R := a.TermAs[RingOps[A]]("«geometricRing»")
		l, C0, C1, C01 := data.constants, data.chart0, data.chart1, data.overlap
		D := a.TermAs[Fun[Prod[Set[A], Set[A]], Int]]("«principalDivisor»(f)")
		points := data.regularPoints(a)
		divisor := a.Have(
			"the principal divisor is a divisor of finite support",
			"curve_divisor(«geometricRing», "+
				"    algebraic_elements(X.ambient, X.constants), "+
				"    «geometricChart0», "+
				"    «geometricChart1», "+
				"    «geometricOverlap», "+
				"    «principalDivisor»(f))",
			By(closed, sub, smooth, inField, nonzero, GeometricDivisorClasses.Read(x)))
		support := a.TermAs[Set[Prod[Set[A], Set[A]]]]("fun_support(int_of_num(0), «principalDivisor»(f))")
		finite := a.Have(
			"only finitely many orders are nonzero",
			"finite(fun_support(int_of_num(0), «principalDivisor»(f)))",
			By(divisor, curve_degree.CurveDivisorDef.At(R, l, C0, C1, C01, D)))
		pos := a.Have(
			"a zero residue at a point of T has positive order",
			Statement{
				Binders: "∀P:prod(set(A), set(A)).",
				Hypotheses: []string{
					"P ∈ T",
					"«pointValue»(P, f) = X.ambient.zero",
				},
				Conclusion: "int_of_num(1) ≤ «ord»(P, f)",
			},
			Derive(func(b *Argument) {
				P := b.FixAs[Prod[Set[A], Set[A]]]("P")
				given := b.Assume()
				regular := b.Have(
					"the closed point is regular",
					"biaffine_regular_point(«geometricRing», "+
						"    algebraic_elements(X.ambient, X.constants), "+
						"    «geometricChart0», "+
						"    «geometricChart1», "+
						"    «geometricOverlap», "+
						"    P)",
					By(given, regularOnT.At(P), points.regular.At(P)))
				b.Show(
					"apply the local residue and order criterion",
					By(
						data.field,
						data.line,
						data.ring,
						data.operations,
						inField,
						nonzero,
						regularOnT.At(P),
						given,
						regular,
						field.RestrictFieldDef,
						At(regular_point.EvaluationZeroOrderPositive.Inst[A](), L, l, C0, C1, C01, t, P, f)))
			}))
		nz := a.Have(
			"no positive order is zero",
			"∀d:int. int_of_num(1) ≤ d ⇒ d ≠ int_of_num(0)",
			ByArith())
		incl := a.Have(
			"every zero residue belongs to the support",
			"{P:prod(set(A), set(A)) | P ∈ T ∧ «pointValue»(P, f) = X.ambient.zero} ⊆ "+
				"fun_support(int_of_num(0), «principalDivisor»(f))",
			BySets(pos, nz, regularOnT))
		a.Show(
			"the zero set is a subset of finite support",
			By(
				finite,
				incl,
				finite_set.FiniteSubset.At(
					a.TermAs[Set[Prod[Set[A], Set[A]]]](
						"{P:prod(set(A), set(A)) | P ∈ T ∧ «pointValue»(P, f) = X.ambient.zero}"),
					support)))
	}),
})}

// FiniteChartComplement — the closed points off chart zero, the complement
// of chart zero in the geometric closed points, are finitely many: the inverse
// coordinate is regular and vanishes there.
var FiniteChartComplement = finiteChartComplementThm{family.Add(registry.ProofEntry{
	Name: "FiniteChartComplement",
	Key:  "prop_a01d44fc4dc08e08",
	Build: family.Theorem(Statement{
		Abbrev: Abbrev{
			{Name: "vanishAtInfinity", Text: "{P:prod(set(A), set(A)) | " +
				"    P ∈ «pointsAtInfinity» ∧ «pointValue»(P, X.ambient.inv(X.coordinate)) = X.ambient.zero}"},
		},
		Binders:    "∀X:geometric_curve_on(A).",
		Conclusion: "finite(«pointsAtInfinity») ∧ finite(«geometricClosedPoints» ∖ «chartPoints»)",
	}, func(
		a *Argument,
		x Fact,
	) {
		curveX := smooth_curve.ReadGeometricCurve(a, x)
		t := curveX.Coordinate
		closed, sub, smooth := curveX.Closed, curveX.Subfield, curveX.Smooth
		data := readGeometricCurve(a, x)
		fieldL, curve := data.field, data.line
		L := a.TermAs[FieldOps[A]]("«geometricFunctionField»")
		kG, C0, C1, C01 := data.constants, data.chart0, data.chart1, data.overlap
		inv := a.TermAs[A]("X.ambient.inv(X.coordinate)")
		T := a.TermAs[Set[Prod[Set[A], Set[A]]]]("«pointsAtInfinity»")
		points := data.regularPoints(a)
		coordinate := a.Have(
			"the inverse coordinate is a nonzero member of the geometric field",
			"X.ambient.inv(X.coordinate) ∈ «geometricField» ∧ X.ambient.inv(X.coordinate) ≠ X.ambient.zero",
			By(
				curve,
				fieldL,
				data.ring,
				data.operations,
				algebraic_curve.CurveOverItsLine.Read(fieldL).At(kG, C0, C1, C01, t),
				At(field.InvIn, L, t),
				At(field.InvEqZeroOn, L, t)))
		zeros := a.Have(
			"each point outside chart zero is a zero of the regular inverse coordinate",
			Statement{
				Binders: "∀P:prod(set(A), set(A)).",
				Hypotheses: []string{
					"P ∈ «pointsAtInfinity»",
				},
				Conclusion: "«geometricClosedPoint»(P) ∧ " +
					"X.ambient.inv(X.coordinate) ∈ «pointLocalRing»(P) ∧ " +
					"«pointValue»(P, X.ambient.inv(X.coordinate)) = X.ambient.zero",
			},
			Derive(func(b *Argument) {
				P := b.FixAs[Prod[Set[A], Set[A]]]("P")
				outside := b.Assume()
				info := b.Have(
					"the point is closed and has full first ideal",
					"«geometricClosedPoint»(P) ∧ fst(P) = «geometricChart0»",
					BySets(outside))
				regular := b.Have(
					"the geometric closed point is regular",
					"biaffine_regular_point(«geometricRing», "+
						"    algebraic_elements(X.ambient, X.constants), "+
						"    «geometricChart0», "+
						"    «geometricChart1», "+
						"    «geometricOverlap», "+
						"    P)",
					By(info, points.regular.At(P)))
				b.Show(
					"the inverse coordinate has zero residue there",
					By(
						info,
						regular,
						fieldL,
						data.ring,
						data.operations,
						curve,
						At(regular_point.InverseCoordinateAtInfinity, L, kG, C0, C1, C01, t, P)))
			}))
		finite := a.Have(
			"the zeros constitute a finite set",
			"finite(«vanishAtInfinity»)",
			By(closed, sub, smooth, coordinate, zeros, GeometricFiniteRegularZeros.Read(x).At(inv, T)))
		contains := a.Have(
			"the zero set contains the entire complement",
			"«pointsAtInfinity» ⊆ «vanishAtInfinity»",
			BySets(zeros))
		offChart := a.Have(
			"so the closed points off chart zero are finitely many",
			"finite(«pointsAtInfinity»)",
			By(
				finite,
				contains,
				finite_set.FiniteSubset.At(T, a.TermAs[Set[Prod[Set[A], Set[A]]]]("«vanishAtInfinity»"))))
		complement := a.Have(
			"they are the complement of chart zero in the closed points",
			"«geometricClosedPoints» ∖ «chartPoints» = «pointsAtInfinity»",
			Simp(Fwd(set_basic.Extension)),
			BySets())
		a.Show(
			"so that complement is finite",
			By(offChart, complement))
	}),
})}
