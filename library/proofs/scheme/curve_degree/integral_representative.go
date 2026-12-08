// integral_representative.go — classes represented by integral pairs: the inverse of a pair of degree at least
// the genus (IntegralInverseOfLargeDegree), and a class of degree zero through a regular point
// (DegreeZeroIntegralRepresentative).

package curve_degree

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/scheme/algebraic_curve"
	"github.com/euc-ai/xugo/library/proofs/scheme/invertible_lattice_pair"
	"github.com/euc-ai/xugo/library/proofs/scheme/lattice_pair_twist"
	"github.com/euc-ai/xugo/library/registry"
)

// IntegralInverseOfLargeDegree — the class of the inverse of an invertible
// pair N of degree at least the genus holds an integral pair, of degree
// −deg N: N has a nonzero section f (LargeDegreeHasSection), f carries N⁻¹
// into both charts, and the multiple f · N⁻¹ has the degree of N⁻¹
// (DegreeScale) and its class (PairClassEqIff).
var IntegralInverseOfLargeDegree = integralInverseOfLargeDegreeThm{family.Add(registry.ProofEntry{
	Name: "IntegralInverseOfLargeDegree",
	Key:  "prop_39bcb9e79ede48b",
	Build: family.Theorem(Statement{
		Binders: "∀L:field_on(A). ∀k A₀ A₁ A₀₁:set(A). ∀t:A. ∀N:prod(set(A), set(A)).",
		Hypotheses: []string{
			"«wcDatum»",
			"«wdInvertible»(N)",
			"«wdGenus» ≤ «wdDegree»(N)",
		},
		Conclusion: "∃J:prod(set(A), set(A)). " +
			"    «wdInvertible»(J) ∧ " +
			"    fst(J) ⊆ A₀ ∧ " +
			"    snd(J) ⊆ A₁ ∧ " +
			"    «wdDegree»(J) = -«wdDegree»(N) ∧ " +
			"    curve_pair_class(field_ring(L), J) = curve_pair_class(field_ring(L), «wdInverse»(N))",
	},
		func(
			a *Argument,
			L field.FieldFact[on.L],
			k, A0, A1, A01 *Expr[Set[A]],
			t *Expr[A],
			N *Expr[_LatticePair],
			given Fact,
		) {
			inverseN := a.TermAs[_LatticePair]("«wdInverse»(N)")
			curveData := a.Have(
				"the curve supplies the ambient lattice data",
				"A₀₁ ⊆ L.carrier ∧ "+
					"biaffine(«wcOverlap», A₀, A₁, t, L.inv(t)) ∧ "+
					"lattice_pair(«wcOverlap», A₀, A₁, «wcField», (A₀, A₁))",
				By(given, algebraic_curve.CurveLatticeData.Read(L).At(k, A0, A1, A01, t)))
			inverse := a.Have(
				"the inverse of N is invertible, and its inverse is N",
				"«wdInvertible»(«wdInverse»(N)) ∧ «wdInverse»(«wdInverse»(N)) = N",
				By(
					given,
					curveData,
					invertible_lattice_pair.InvertibleLatticeInverse.Read(L).At(A0, A1, A01, t, N)))
			lattice := a.Have(
				"N is a lattice pair, and the charts of its inverse lie in the field",
				"lattice_pair(«wcOverlap», A₀, A₁, «wcField», N) ∧ "+
					"fst(«wdInverse»(N)) ⊆ L.carrier ∧ "+
					"snd(«wdInverse»(N)) ⊆ L.carrier",
				By(
					given,
					inverse,
					invertible_lattice_pair.InvertibleLatticePairDef.At(
						a.TermAs[module_record.RingOps[A]]("field_ring(L)"),
						A0,
						A1,
						A01,
						N),
					At(invertible_lattice_pair.InvertibleChartsInField.Read(L), A0, A1, A01, inverseN)))
			unitProduct := a.Have(
				"the structure pair times the inverse of the inverse is N",
				"«wdMul»((A₀, A₁), «wdInverse»(«wdInverse»(N))) = N",
				By(
					Normalized,
					curveData,
					lattice,
					inverse,
					At(invertible_lattice_pair.MulOne.Read(L), A0, A1, A01, t, N)))
			f, section := a.ObtainAs[A](
				"N has a nonzero section f",
				"∃f:A. f ∈ lattice_pair_h0(«wcField», N).carrier ∧ f ≠ L.zero",
				By(given, LargeDegreeHasSection.Read(L).At(k, A0, A1, A01, t, N)),
				Named("f"))
			carried := a.Have(
				"f carries the inverse of N into both charts",
				"f ∈ L.carrier ∧ "+
					"(∀x:A. x ∈ fst(«wdInverse»(N)) ⇒ f * x ∈ A₀) ∧ "+
					"(∀x:A. x ∈ snd(«wdInverse»(N)) ⇒ f * x ∈ A₁)",
				BySets(
					section,
					curveData,
					inverse,
					unitProduct,
					At(
						invertible_lattice_pair.H0MulInverse.Read(L),
						A0,
						A1,
						A01,
						t,
						inverseN,
						a.TermAs[_LatticePair]("(A₀, A₁)")),
					pairs.Fst.At(A0, A1),
					pairs.Snd.At(A0, A1)))
			scaled := a.TermAs[_LatticePair]("lattice_pair_scale(f, «wdInverse»(N))")
			integral := a.Have(
				"so f times the inverse is integral",
				"fst(lattice_pair_scale(f, «wdInverse»(N))) ⊆ A₀ ∧ snd(lattice_pair_scale(f, «wdInverse»(N))) ⊆ A₁",
				Simp(Fwd(invertible_lattice_pair.LatticePairScaleDef), Fwd(pairs.Fst), Fwd(pairs.Snd)),
				BySets(carried))
			scaledInvertible := a.Have(
				"a nonzero multiple of the inverse is invertible",
				"«wdInvertible»(lattice_pair_scale(f, «wdInverse»(N)))",
				By(
					curveData,
					carried,
					section,
					inverse,
					lattice,
					At(invertible_lattice_pair.InvertibleLatticeScale.Read(L), A0, A1, A01, t, f, inverseN)))
			scaledDegree := a.Have(
				"it has the degree of the inverse, which is −deg N",
				"«wdDegree»(lattice_pair_scale(f, «wdInverse»(N))) = «wdDegree»(«wdInverse»(N)) ∧ "+
					"«wdDegree»(«wdInverse»(N)) = -«wdDegree»(N)",
				By(
					given,
					inverse,
					carried,
					section,
					At(DegreeScale.Read(L), k, A0, A1, A01, t, f, inverseN),
					At(DegreeInverse.Read(L), k, A0, A1, A01, t, N)))
			multiple := a.Have(
				"f exhibits it as a nonzero multiple of the inverse",
				"∃b:A. "+
					"    b ∈ L.carrier ∧ "+
					"    b ≠ L.zero ∧ "+
					"    lattice_pair_scale(f, «wdInverse»(N)) = lattice_pair_scale(b, «wdInverse»(N))",
				Witness(f),
				By(carried, section))
			sameClass := a.Have(
				"so it lies in the class of the inverse",
				"curve_pair_class(field_ring(L), lattice_pair_scale(f, «wdInverse»(N))) = "+
					"curve_pair_class(field_ring(L), «wdInverse»(N))",
				By(
					curveData,
					inverse,
					scaledInvertible,
					multiple,
					At(PairClassEqIff.Read(L), A0, A1, A01, t, inverseN, scaled)))
			a.Take(scaled)
			a.Show(
				"f times the inverse of N is the integral representative",
				By(sameClass, scaledDegree, integral, scaledInvertible))
		}),
})}

// DegreeZeroIntegralRepresentative — at a regular point Q, every class of
// degree zero is the class of the twist Q^g(J) = J⁻¹ · Q^g for an integral
// pair J of degree −g: M twisted by Q^g has degree g (PairPowerDegree,
// RegularPointDegree), so the class of its inverse holds an integral J of
// degree −g (IntegralInverseOfLargeDegree), and multiplying back by Q^g
// undoes the twist and returns M (TwistInverseTwist).
var DegreeZeroIntegralRepresentative = degreeZeroIntegralRepresentativeThm{family.Add(registry.ProofEntry{
	Name: "DegreeZeroIntegralRepresentative",
	Key:  "prop_fa54b69dac0acd74",
	Build: family.Theorem(Statement{
		Binders: "∀L:field_on(A). ∀k A₀ A₁ A₀₁:set(A). ∀t:A. ∀Q M:prod(set(A), set(A)).",
		Hypotheses: []string{
			"«wcDatum»",
			"«wdPoint»(Q)",
			"«wdInvertible»(M)",
			"«wdDegree»(M) = &0",
		},
		Conclusion: "∃J:prod(set(A), set(A)). " +
			"    «wdInvertible»(J) ∧ " +
			"    fst(J) ⊆ A₀ ∧ " +
			"    snd(J) ⊆ A₁ ∧ " +
			"    «wdDegree»(J) = -«wdGenus» ∧ " +
			"    curve_pair_class(field_ring(L), M) = " +
			"    curve_pair_class(field_ring(L), «wdTwist»(«pointPower», J))",
		Abbrev: Abbrev{
			{Name: "pointPower", Text: "monoid_pow(«wdMul», " +
				"    (A₀, A₁), " +
				"    Q, " +
				"    curve_genus(field_ring(L), k, A₀, A₁, A₀₁))"},
			{Name: "translate", Text: "«wdTwist»(M, «pointPower»)"},
		},
	},
		func(
			a *Argument,
			L field.FieldFact[on.L],
			k, A0, A1, A01 *Expr[Set[A]],
			t *Expr[A],
			Q, M *Expr[_LatticePair],
			given Fact,
		) {
			ring := a.TermAs[module_record.RingOps[A]]("field_ring(L)")
			power := a.TermAs[_LatticePair]("«pointPower»")
			inversePower := a.TermAs[_LatticePair]("«wdInverse»(«pointPower»)")
			translate := a.TermAs[_LatticePair]("«translate»")
			presentation := a.Have(
				"the two charts present the curve over its line",
				"A₀₁ ⊆ L.carrier ∧ biaffine(«wcOverlap», A₀, A₁, t, L.inv(t))",
				By(given, algebraic_curve.CurveLatticeData.Read(L).At(k, A0, A1, A01, t)))
			point := a.Have(
				"the ideal pair of the regular point Q is the divisor −Q: invertible, of degree −1",
				"«wdInvertible»(Q) ∧ «wdDegree»(Q) = -&1",
				By(given, RegularPointDegree.Read(L).At(k, A0, A1, A01, t, Q)))
			pointPower := a.Have(
				"its genus-th power is invertible, of g times its degree",
				"«wdInvertible»(«pointPower») ∧ «wdDegree»(«pointPower») = «wdGenus» * «wdDegree»(Q)",
				By(
					given,
					point,
					PairPowerDegree.Read(L).At(
						k, A0, A1, A01, t, Q, a.TermAs[Nat]("curve_genus(field_ring(L), k, A₀, A₁, A₀₁)"))))
			product := a.Have(
				"the inverse of the power, and M twisted by the power, are invertible",
				"«wdInvertible»(«wdInverse»(«pointPower»)) ∧ «wdInvertible»(«translate»)",
				By(
					presentation,
					given,
					pointPower,
					At(invertible_lattice_pair.InvertibleLatticeInverse.Read(L), A0, A1, A01, t, power),
					At(lattice_pair_twist.TwistInvertible.Read(L), A0, A1, A01, t, M, power)))
			degrees := a.Have(
				"the inverse negates the degree of the power, and the twist, "+
					"the inverse power times M, has the sum of their degrees",
				"«wdDegree»(«wdInverse»(«pointPower»)) = -«wdDegree»(«pointPower») ∧ "+
					"«wdDegree»(«translate») = «wdDegree»(«wdInverse»(«pointPower»)) + «wdDegree»(M)",
				Simp(Fwd(lattice_pair_twist.LatticePairTwistDef)),
				By(
					given,
					pointPower,
					product,
					At(DegreeInverse.Read(L), k, A0, A1, A01, t, power),
					At(DegreeAdditive.Read(L), k, A0, A1, A01, t, inversePower, M)))
			largeDegree := a.Have(
				"so M twisted by the power has degree g",
				"«wdDegree»(«translate») = «wdGenus»",
				ByArith(degrees, given, point, pointPower))
			J, integral := a.ObtainAs[_LatticePair](
				"the class of its inverse holds an integral pair J",
				"∃J:prod(set(A), set(A)). "+
					"    «wdInvertible»(J) ∧ "+
					"    fst(J) ⊆ A₀ ∧ "+
					"    snd(J) ⊆ A₁ ∧ "+
					"    «wdDegree»(J) = -«wdDegree»(«translate») ∧ "+
					"    curve_pair_class(field_ring(L), J) = "+
					"    curve_pair_class(field_ring(L), «wdInverse»(«translate»))",
				ByArith(
					given,
					product,
					largeDegree,
					At(Read(IntegralInverseOfLargeDegree, L), k, A0, A1, A01, t, translate)),
				Named("J"))
			inverseJ := a.TermAs[_LatticePair]("«wdInverse»(J)")
			inverse := a.Have(
				"the inverses of J and of the twist are invertible, the latter inverting back",
				"«wdInvertible»(«wdInverse»(J)) ∧ "+
					"«wdInvertible»(«wdInverse»(«translate»)) ∧ "+
					"«wdInverse»(«wdInverse»(«translate»)) = «translate»",
				By(
					presentation,
					given,
					integral,
					product,
					At(invertible_lattice_pair.InvertibleLatticeInverse.Read(L), A0, A1, A01, t, J),
					At(invertible_lattice_pair.InvertibleLatticeInverse.Read(L), A0, A1, A01, t, translate)))
			inverseClass := a.Have(
				"inverting both classes, J⁻¹ lies in the class of the twist",
				"curve_pair_class(field_ring(L), «wdInverse»(J)) = curve_pair_class(field_ring(L), «translate»)",
				By(
					integral,
					inverse,
					At(PairClassInverse.Read(L), A0, A1, A01, J),
					At(PairClassInverse.Read(L), A0, A1, A01, a.TermAs[_LatticePair]("«wdInverse»(«translate»)"))))
			cancel := a.Have(
				"multiplying back by the power undoes the twist",
				"«wdMul»(«translate», «pointPower») = M",
				By(
					presentation,
					given,
					pointPower,
					invertible_lattice_pair.InvertibleLatticePairDef.At(ring, A0, A1, A01, M),
					lattice_pair_twist.TwistInverseTwist.Read(L).At(A0, A1, A01, t, M, power)))
			classProduct := a.Have(
				"so the twist of the power by J, J⁻¹ times the power, "+
					"and the twist of M times the power have one class",
				"curve_pair_class(field_ring(L), «wdTwist»(«pointPower», J)) = "+
					"curve_pair_class(field_ring(L), «wdMul»(«translate», «pointPower»))",
				By(
					inverseClass,
					presentation,
					inverse,
					product,
					pointPower,
					lattice_pair_twist.LatticePairTwistDef.At(ring, A0, A1, power, J),
					At(PairClassMul.Read(L), A0, A1, A01, t, inverseJ, power),
					At(PairClassMul.Read(L), A0, A1, A01, t, translate, power)))
			a.Take(J)
			a.Show(
				"J is the integral pair, and multiplying back by the power gives the class of M",
				By(classProduct, largeDegree, cancel, integral))
		}),
})}
