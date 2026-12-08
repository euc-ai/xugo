// point_degree.go — the degree of a regular point and of the powers of an
// invertible pair. Twisting the structure pair at a regular point P raises
// its degree by one, and the twist of the structure pair is the inverse of P,
// so P has degree −1 and its inverse degree 1. The degree adds over products,
// so the n-th power of an invertible pair has n times its degree.

package curve_degree

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_embed"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_real_lift"
	"github.com/euc-ai/xugo/library/proofs/scheme/algebraic_curve"
	"github.com/euc-ai/xugo/library/proofs/scheme/invertible_lattice_pair"
	"github.com/euc-ai/xugo/library/proofs/scheme/lattice_pair_twist"
	"github.com/euc-ai/xugo/library/registry"
)

// RegularPointDegree — a regular point is invertible, and so is its inverse;
// the point has degree −1 and its inverse degree 1: the inverse of P is the
// structure pair twisted at P, one degree above the structure pair's 0
// (DegreeTwist), and the degrees of P and its inverse add to 0.
var RegularPointDegree = regularPointDegreeThm{family.Add(registry.ProofEntry{
	Name: "RegularPointDegree",
	Key:  "prop_f32c9b547d238ec3",
	Build: family.Theorem(Statement{
		Binders:    "∀L:field_on(A). ∀k A₀ A₁ A₀₁:set(A). ∀t:A. ∀P:prod(set(A), set(A)).",
		Hypotheses: []string{"«wcDatum»", "«wdPoint»(P)"},
		Conclusion: "«wdInvertible»(P) ∧ " +
			"«wdInvertible»(«wdInverse»(P)) ∧ " +
			"«wdDegree»(P) = -&1 ∧ " +
			"«wdDegree»(«wdInverse»(P)) = &1",
	},
		func(
			a *Argument,
			L field.FieldFact[on.L],
			k, A0, A1, A01 *Expr[Set[A]],
			t *Expr[A],
			P *Expr[_LatticePair],
			curve, regular Fact,
		) {
			ring := a.TermAs[RingOps[A]]("field_ring(L)")
			O := a.TermAs[_LatticePair]("(A₀, A₁)")
			inverse := a.TermAs[_LatticePair]("«wdInverse»(P)")
			data := a.Conjuncts(
				GroupPremises(curve, algebraic_curve.CurveLatticeData.Read(L).At(k, A0, A1, A01, t)),
				"the overlap lies in the field",
				"the charts and their overlap are a biaffine datum",
				"k is a subfield",
				"the structure pair is a lattice pair",
				"its ambient is the overlap",
				"the structure pair is invertible",
				"the constants form a field under L's operations",
				"the constants lie in both charts")
			overlapInField, biaffine, structureInvertible := data[0], data[1], data[5]
			invertible := a.Have(
				"the regular point is invertible",
				"«wdInvertible»(P)",
				By(regular, lattice_pair_twist.BiaffineRegularPointDef.At(ring, k, A0, A1, A01, P)))
			inverseInvertible := a.Have(
				"and so is its inverse",
				"«wdInvertible»(«wdInverse»(P))",
				By(
					overlapInField,
					biaffine,
					invertible,
					invertible_lattice_pair.InvertibleLatticeInverse.Read(L).At(A0, A1, A01, t, P)))
			twisted := a.Have(
				"the structure pair twisted at P, its inverse times the structure pair, is one degree up",
				"«wdDegree»(«wdMul»(«wdInverse»(P), (A₀, A₁))) = «wdDegree»((A₀, A₁)) + &1",
				By(
					curve,
					structureInvertible,
					regular,
					DegreeTwist.Read(L).At(k, A0, A1, A01, t, O, P),
					lattice_pair_twist.LatticePairTwistDef.At(ring, A0, A1, O, P)))
			inverseDegree := a.Have(
				"the structure pair has degree 0, so the inverse of P has degree 1",
				"«wdDegree»(«wdInverse»(P)) = &1",
				ByArith(
					twisted,
					curve,
					structureInvertible,
					inverseInvertible,
					DegreeStructure.Read(L).At(k, A0, A1, A01),
					DegreeAdditive.Read(L).At(k, A0, A1, A01, t, inverse, O)))
			pointDegree := a.Have(
				"and P has the opposite degree",
				"«wdDegree»(P) = -&1",
				ByArith(inverseDegree, curve, invertible, DegreeInverse.Read(L).At(k, A0, A1, A01, t, P)))
			a.Show(
				"P and its inverse are invertible, of degrees −1 and 1",
				By(invertible, inverseInvertible, pointDegree, inverseDegree))
		}),
})}

// PairPowerDegree — the n-th power of an invertible pair is invertible, of n
// times its degree: by induction on n, a product of invertible pairs is
// invertible and the degree adds over products (DegreeAdditive).
var PairPowerDegree = pairPowerDegreeThm{family.Add(registry.ProofEntry{
	Name: "PairPowerDegree",
	Key:  "prop_d7782701d5f3dccf",
	Build: family.Theorem(Statement{
		Binders:    "∀L:field_on(A). ∀k A₀ A₁ A₀₁:set(A). ∀t:A. ∀P:prod(set(A), set(A)). ∀n:num.",
		Hypotheses: []string{"«wcDatum»", "«wdInvertible»(P)"},
		Conclusion: "«wdInvertible»(monoid_pow(«wdMul», (A₀, A₁), P, n)) ∧ " +
			"«wdDegree»(monoid_pow(«wdMul», (A₀, A₁), P, n)) = int_of_num(n) * «wdDegree»(P)",
	},
		func(
			a *Argument,
			L field.FieldFact[on.L],
			k, A0, A1, A01 *Expr[Set[A]],
			t *Expr[A],
			P *Expr[_LatticePair],
			curve, invertible Fact,
		) {
			data := a.Conjuncts(
				GroupPremises(curve, algebraic_curve.CurveLatticeData.Read(L).At(k, A0, A1, A01, t)),
				"the overlap lies in the field",
				"the charts and their overlap are a biaffine datum",
				"k is a subfield",
				"the structure pair is a lattice pair",
				"its ambient is the overlap",
				"the structure pair is invertible",
				"the constants form a field under L's operations",
				"the constants lie in both charts")
			overlapInField, biaffine := data[0], data[1]
			n := a.FixAs[Nat]("n")
			a.Induct(n)
			a.Base(
				"the zeroth power is the structure pair, invertible of degree 0",
				Simp(Fwd(comm_monoid.MonoidPowDef)),
				ByArith(data[5], DegreeStructure.Read(L).At(k, A0, A1, A01)))
			a.Step(
				"adjoin one invertible factor and add its degree",
				func(b *Argument, ih Fact) {
					power := b.TermAs[_LatticePair]("monoid_pow(«wdMul», (A₀, A₁), P, n)")
					degree := b.TermAs[Int]("«wdDegree»(P)")
					b.Show(
						"P times the power is invertible, of the degree of P plus that of the power",
						Simp(Fwd(comm_monoid.MonoidPowDef)),
						ByArith(
							overlapInField,
							biaffine,
							invertible,
							ih,
							curve,
							invertible_lattice_pair.InvertibleLatticeProduct.Read(L).At(A0, A1, A01, t, P, power),
							DegreeAdditive.Read(L).At(k, A0, A1, A01, t, P, power),
							int_embed.OfNumSuc.At(b.TermAs[Nat]("n")),
							int_real_lift.RightDistrib.At(b.TermAs[Int]("n"), b.TermAs[Int]("&1"), degree)))
				})
		}),
})}
