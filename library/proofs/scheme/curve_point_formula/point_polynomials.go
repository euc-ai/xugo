package curve_point_formula

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	pa "github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial_algebra"
	pe "github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial_encoding"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/scheme/algebraic_curve"
	"github.com/euc-ai/xugo/library/proofs/scheme/regular_point"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/registry"
)

// ConstantPointPolynomialBlock presents the chart ideals and residues of a
// fixed regular point by constant polynomials over any parameter slots.
var ConstantPointPolynomialBlock = constantPointPolynomialBlockThm{family.Add(registry.ProofEntry{
	Name: "ConstantPointPolynomialBlock",
	Key:  "prop_2f8d8ff3f61baa67",
	Build: family.Theorem(
		Statement{Binders: "∀L:field_on(A). ∀k U V W:set(A). ∀t:A. ∀P:prod(set(A), set(A)). ∀T:set(num).",
			Hypotheses: []string{
				"curve_over_line(L, k, t, U, V, W)",
				"biaffine_regular_point(field_ring(L), k, U, V, W, P)",
			},
			Conclusion: "∃Q₀ Q₁:set(A). ∃q₀ q₁:A. " +
				"    finite(Q₀) ∧ " +
				"    finite(Q₁) ∧ " +
				"    (∀z:A. z ∈ Q₀ ⇒ polynomial_algebra_const(«C0», z) ∈ polynomial_algebra(«C0», T)) ∧ " +
				"    (∀z:A. z ∈ Q₁ ⇒ polynomial_algebra_const(«C1», z) ∈ polynomial_algebra(«C1», T)) ∧ " +
				"    polynomial_algebra_const(«K», q₀) ∈ polynomial_algebra(«K», T) ∧ " +
				"    polynomial_algebra_const(«K», q₁) ∈ polynomial_algebra(«K», T) ∧ " +
				"    (∀ρ:(num → A). " +
				"        fst(P) = «gen»(«C0», ρ, Q₀) ∧ " +
				"        snd(P) = «gen»(«C1», ρ, Q₁) ∧ " +
				"        L.sub(t, «read»(ρ, q₀)) ∈ fst(P) ∧ " +
				"        L.sub(L.inv(t), «read»(ρ, q₁)) ∈ snd(P))",
		}, func(
			a *Argument,
			L field.FieldFact[on.L],
			k, U, V, W *Expr[Set[A]],
			t *Expr[A],
			P *Expr[Prod[Set[A], Set[A]]],
			T *Expr[Set[Nat]],
			curve, regular Fact,
		) {
			type poly = Fun[Fun[Nat, Nat], A]
			LL := a.TermAs[field.FieldOps[A]]("L")
			R := a.TermAs[RingOps[A]]("field_ring(L)")
			K := a.TermAs[RingOps[A]]("«K»")
			C0 := a.TermAs[RingOps[A]]("«C0»")
			C1 := a.TermAs[RingOps[A]]("«C1»")
			common := a.Have(
				"the chart rings and the constants are subrings of the function field, which holds t",
				"subring(field_ring(L), U) ∧ subring(field_ring(L), V) ∧ subfield(L, k) ∧ t ∈ L.carrier",
				By(curve, algebraic_curve.CurveOverItsLine.Read(L).At(k, U, V, W, t)))
			ring0 := a.Have(
				"the first chart is a commutative ring",
				"comm_ring_on(«C0»)",
				By(common, field.RingOn.Read(L), comm_ring.SubringRingOn.At(R, U)))
			ring1 := a.Have(
				"the second chart is a commutative ring",
				"comm_ring_on(«C1»)",
				By(common, field.RingOn.Read(L), comm_ring.SubringRingOn.At(R, V)))
			ringK := a.Have(
				"the constant ring is commutative",
				"comm_ring_on(«K»)",
				By(
					L,
					common,
					field.SubfieldSubring.At(LL, k),
					field.RingOn.Read(L),
					comm_ring.SubringRingOn.At(R, k)))
			Q0, Q1, q0, q1, represent := a.Unpack4As[Set[A], Set[A], A, A](
				GroupPremises(curve, regular, regular_point.ClosedPointChartConstants.Read(L).At(k, U, V, W, t, P)),
				"Q₀",
				"Q₁",
				"q₀",
				"q₁")
			v := a.Conjuncts(
				represent,
				"the first generators form a finite set",
				"they lie in the first chart",
				"they generate the first ideal",
				"the second generators form a finite set",
				"they lie in the second chart",
				"they generate the second ideal",
				"the first residue lies in the constants",
				"the second residue lies in the constants",
				"the first residue determines its linear factor",
				"the second residue determines its linear factor")
			laws := a.Have(
				"constant generators specialize to the same ideal for every assignment",
				Statement{
					Binders: "∀Z:ring_ops(A).",
					Hypotheses: []string{
						"comm_ring_on(Z)",
					},
					Conclusion: "(∀z:A. z ∈ Z.carrier ⇒ polynomial_algebra_const(Z, z) ∈ polynomial_algebra(Z, T)) ∧ " +
						"(∀ρ:(num → A). ∀z:A. " +
						"    z ∈ Z.carrier ⇒ polynomial_value(Z, polynomial_algebra_const(Z, z), ρ) = z) ∧ " +
						"(∀ρ:(num → A). ∀A₀:set(A). A₀ ⊆ Z.carrier ⇒ «gen»(Z, ρ, A₀) = ideal_span(Z, A₀))",
				},
				Derive(func(z *Argument) {
					Z := z.FixAs[RingOps[A]]("Z")
					ring := z.Assume()
					id := z.TermAs[Fun[A, A]]("λx:A. x")
					inside := z.Have(
						"constant polynomials belong to the polynomial algebra",
						"∀z:A. z ∈ Z.carrier ⇒ polynomial_algebra_const(Z, z) ∈ polynomial_algebra(Z, T)",
						z.ForEach(func(x *Expr[A]) Action {
							return By(ring, pa.PolynomialAlgebraConstIn.At(Z, T, x))
						}))
					ev := z.Have(
						"evaluation fixes every constant polynomial",
						"∀ρ:(num → A). ∀z:A. z ∈ Z.carrier ⇒ polynomial_value(Z, polynomial_algebra_const(Z, z), ρ) = z",
						Derive(func(y *Argument) {
							rho := y.FixAs[Fun[Nat, A]]("ρ")
							x := y.FixAs[A]("z")
							in := y.Assume()
							y.Show(
								"evaluate a constant through the identity homomorphism",
								By(ring, in, pe.PolynomialValueConst.At(Z, rho, x)))
						}))
					ideals := z.Have(
						"specialization preserves the entire set of generators",
						"∀ρ:(num → A). ∀A₀:set(A). A₀ ⊆ Z.carrier ⇒ «gen»(Z, ρ, A₀) = ideal_span(Z, A₀)",
						Derive(func(y *Argument) {
							rho := y.FixAs[Fun[Nat, A]]("ρ")
							A0 := y.FixAs[Set[A]]("A₀")
							sub := y.Assume()
							ind := y.Have(
								"the specialization agrees with the identity on the generating set",
								"∀z:A. z ∈ A₀ ⇒ polynomial_value(Z, polynomial_algebra_const(Z, z), ρ) = z",
								y.ForEach(func(x *Expr[A]) Action { return BySets(sub, ev.At(rho, x)) }))
							y.Show(
								"replace the generator image with the original set",
								By(
									ind,
									set_image.ImageCongruence.At(
										y.TermAs[Fun[A, A]]("λz:A. polynomial_value(Z, polynomial_algebra_const(Z, z), ρ)"), id, A0),
									set_image.ImageIdentity.At(A0)))
						}))
					z.Show(
						"collect the three properties of constant polynomials",
						By(inside, ev, ideals))
				}))
			first := a.Conjuncts(
				GroupPremises(ring0, laws.At(C0)),
				"the first chart constants are polynomials",
				"their evaluation fixes the constants",
				"the first chart ideal is unchanged by specialization")
			second := a.Conjuncts(
				GroupPremises(ring1, laws.At(C1)),
				"the second chart constants are polynomials",
				"their evaluation fixes the constants",
				"the second chart ideal is unchanged by specialization")
			constants := a.Conjuncts(
				GroupPremises(ringK, laws.At(K)),
				"the scalar constants are polynomials",
				"the scalar residues specialize to themselves",
				"scalar ideals are unchanged by specialization")
			firstGenerators := a.Have(
				"all first chart generators give parameter polynomials",
				"∀z:A. z ∈ Q₀ ⇒ polynomial_algebra_const(«C0», z) ∈ polynomial_algebra(«C0», T)",
				a.ForEach(func(x *Expr[A]) Action { return BySets(v[1], first[0].At(x)) }))
			secondGenerators := a.Have(
				"all second chart generators give parameter polynomials",
				"∀z:A. z ∈ Q₁ ⇒ polynomial_algebra_const(«C1», z) ∈ polynomial_algebra(«C1», T)",
				a.ForEach(func(x *Expr[A]) Action { return BySets(v[4], second[0].At(x)) }))
			read := a.Have(
				"the same point and coordinate residues are recovered for every assignment",
				"∀ρ:(num → A). "+
					"    fst(P) = «gen»(«C0», ρ, Q₀) ∧ "+
					"    snd(P) = «gen»(«C1», ρ, Q₁) ∧ "+
					"    L.sub(t, «read»(ρ, q₀)) ∈ fst(P) ∧ "+
					"    L.sub(L.inv(t), «read»(ρ, q₁)) ∈ snd(P)",
				a.ForEach(func(rho *Expr[Fun[Nat, A]]) Action {
					return By(
						v[1],
						v[2],
						v[4],
						v[5],
						v[6],
						v[7],
						v[8],
						v[9],
						first[2].At(rho, Q0),
						second[2].At(rho, Q1),
						constants[1].At(rho, q0),
						constants[1].At(rho, q1))
				}))
			a.Take(Q0)
			a.Take(Q1)
			a.Take(q0)
			a.Take(q1)
			a.Show(
				"use the two constant generator sets and their residue values",
				By(
					v[0],
					v[3],
					firstGenerators,
					secondGenerators,
					v[6],
					v[7],
					constants[0].At(q0),
					constants[0].At(q1),
					read))
		}),
})}

// ConstantPointPolynomialFamilies chooses the chart generator sets and
// both scalar residues simultaneously for every prescribed constant point.
var ConstantPointPolynomialFamilies = constantPointPolynomialFamiliesThm{family.Add(registry.ProofEntry{
	Name: "ConstantPointPolynomialFamilies",
	Key:  "prop_741cd750c84f14fd",
	Build: family.Theorem(
		Statement{Abbrev: Abbrev{
			{Name: "present", Text: "λP:prod(set(A), set(A)). λQ₀:set(A). λQ₁:set(A). λq₀:A. λq₁:A. " +
				"    finite(Q₀) ∧ " +
				"    finite(Q₁) ∧ " +
				"    (∀z:A. z ∈ Q₀ ⇒ polynomial_algebra_const(«C0», z) ∈ polynomial_algebra(«C0», T)) ∧ " +
				"    (∀z:A. z ∈ Q₁ ⇒ polynomial_algebra_const(«C1», z) ∈ polynomial_algebra(«C1», T)) ∧ " +
				"    polynomial_algebra_const(«K», q₀) ∈ polynomial_algebra(«K», T) ∧ " +
				"    polynomial_algebra_const(«K», q₁) ∈ polynomial_algebra(«K», T) ∧ " +
				"    (∀ρ:(num → A). " +
				"        fst(P) = «gen»(«C0», ρ, Q₀) ∧ " +
				"        snd(P) = «gen»(«C1», ρ, Q₁) ∧ " +
				"        L.sub(t, «read»(ρ, q₀)) ∈ fst(P) ∧ " +
				"        L.sub(L.inv(t), «read»(ρ, q₁)) ∈ snd(P))"},
		}, Binders: "∀L:field_on(A). ∀k U V W:set(A). ∀t:A. ∀T:set(num). ∀X:set(prod(set(A), set(A))).",
			Hypotheses: []string{
				"curve_over_line(L, k, t, U, V, W)",
				"∀P:prod(set(A), set(A)). P ∈ X ⇒ biaffine_regular_point(field_ring(L), k, U, V, W, P)",
			},
			Conclusion: "∃Q₀ Q₁:(prod(set(A), set(A)) → set(A)). " +
				"∃q₀ q₁:(prod(set(A), set(A)) → A). " +
				"∀P:prod(set(A), set(A)). " +
				"    P ∈ X ⇒ «present»(P, Q₀(P), Q₁(P), q₀(P), q₁(P))",
		}, func(
			a *Argument,
			L field.FieldFact[on.L],
			k, U, V, W *Expr[Set[A]],
			t *Expr[A],
			T *Expr[Set[Nat]],
			X *Expr[Set[Prod[Set[A], Set[A]]]],
			curve, regular Fact,
		) {
			type point = Prod[Set[A], Set[A]]
			type residues = Prod[A, A]
			LL := a.TermAs[field.FieldOps[A]]("L")
			each := a.Have(
				"each candidate has constant data on both charts",
				Statement{
					Binders: "∀P:prod(set(A), set(A)).",
					Hypotheses: []string{
						"P ∈ X",
					},
					Conclusion: "∃Q₀ Q₁:set(A). ∃v:prod(A, A). «present»(P, Q₀, Q₁, fst(v), snd(v))",
				},
				Derive(func(b *Argument) {
					P := b.FixAs[point]("P")
					active := b.Assume()
					reg := b.Simplified(GroupPremises(active, regular.At(P)))
					Q0, Q1, q0, q1, data := b.Unpack4As[Set[A], Set[A], A, A](
						GroupPremises(L, curve, reg, ConstantPointPolynomialBlock.At(LL, k, U, V, W, t, P, T)),
						"Q₀",
						"Q₁",
						"q₀",
						"q₁")
					b.Take(Q0)
					b.Take(Q1)
					b.Take(b.TermAs[residues]("(q₀, q₁)"))
					b.Show(
						"pair the two constant residues",
						By(data, pairs.Fst.At(q0, q1), pairs.Snd.At(q0, q1)))
				}))
			pred := a.TermAs[Fun[point, Fun[Set[A], Fun[Set[A], Fun[residues, Bool]]]]](
				"λP:prod(set(A), set(A)). λQ₀:set(A). λQ₁:set(A). λv:prod(A, A). " +
					"    «present»(P, Q₀, Q₁, fst(v), snd(v))")
			Q0, Q1, _, choice := a.Unpack3As[Fun[point, Set[A]], Fun[point, Set[A]], Fun[point, residues]](
				GroupPremises(each, functions.ChooseThreeOn.At(pred, X)), "Q₀", "Q₁", "v")
			a.Take(Q0)
			a.Take(Q1)
			a.Take(a.TermAs[Fun[point, A]]("λP:prod(set(A), set(A)). fst(v(P))"))
			a.Take(a.TermAs[Fun[point, A]]("λP:prod(set(A), set(A)). snd(v(P))"))
			a.Show(
				"use the chosen chart families and the two residue projections",
				By(choice))
		}),
})}
