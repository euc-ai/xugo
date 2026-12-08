package polynomial_encoding

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	pa "github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial_algebra"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// ZeroInversePolynomialSystems adjoins the zero-coordinate or the inverse-
// coordinate condition to a finite set of parameter equations.
var ZeroInversePolynomialSystems = zeroInversePolynomialSystemsThm{family.Add(registry.ProofEntry{
	Name: "ZeroInversePolynomialSystems",
	Key:  "prop_ca042def859661bb",
	Build: family.Theorem(
		Statement{Abbrev: Abbrev{
			{Name: "van", Text: "λX:set((num → num) → A). λρ:(num → A). ∀p:((num → num) → A). " +
				"    p ∈ X ⇒ polynomial_value(R, p, ρ) = R.zero"},
		}, Binders: "∀R:ring_ops(A). ∀T:set(num). ∀D:set((num → num) → A). ∀e i:num.",
			Hypotheses: []string{
				"comm_ring_on(R)",
				"finite(D)",
				"D ⊆ polynomial_algebra(R, T)",
				"e ∈ T",
				"i ∈ T",
			},
			Conclusion: "∃Z I:set((num → num) → A). " +
				"    finite(Z) ∧ " +
				"    Z ⊆ polynomial_algebra(R, T) ∧ " +
				"    finite(I) ∧ " +
				"    I ⊆ polynomial_algebra(R, T) ∧ " +
				"    (∀ρ:(num → A). " +
				"        (∀j:num. j ∈ T ⇒ ρ(j) ∈ R.carrier) ⇒ " +
				"        («van»(Z, ρ) ⇔ «van»(D, ρ) ∧ ρ(e) = R.zero) ∧ " +
				"        («van»(I, ρ) ⇔ «van»(D, ρ) ∧ R.mul(ρ(e), ρ(i)) = R.one))",
		}, func(
			a *Argument,
			R *Expr[RingOps[A]],
			T *Expr[Set[Nat]],
			D *Expr[Set[Fun[Fun[Nat, Nat], A]]],
			e, i *Expr[Nat],
			given Fact,
		) {
			type poly = Fun[Fun[Nat, Nat], A]
			h := a.Conjuncts(
				given,
				"the coefficient ring is commutative",
				"the original equations form a finite set",
				"the equations are polynomials in the chosen slots",
				"the coordinate slot is active",
				"the inverse slot is active")
			one := a.TermAs[poly]("polynomial_algebra_const(R, R.one)")
			ind := a.TermAs[Set[Nat]]("{0}")
			fx := a.TermAs[Fun[Nat, Nat]]("λz:num. e")
			fy := a.TermAs[Fun[Nat, Nat]]("λz:num. i")
			f := a.TermAs[Fun[Nat, poly]]("λz:num. polynomial_algebra_const(R, R.one)")
			unit := a.TermAs[A]("R.one")
			unitIn := a.Have(
				"the constant one is a parameter polynomial",
				"polynomial_algebra_const(R, R.one) ∈ polynomial_algebra(R, T)",
				By(h[0], comm_ring.OneIn.At(R), pa.PolynomialAlgebraConstIn.At(R, T, unit)))
			varIn := a.Have(
				"the designated coordinate is a parameter polynomial",
				"polynomial_algebra_var(R, e) ∈ polynomial_algebra(R, T)",
				By(h[0], h[3], pa.PolynomialAlgebraVarIn.At(R, T, e)))
			singleton := a.Have(
				"one equation suffices for the inverse condition",
				"finite({0})",
				By(finite_set.FiniteSing.At(a.TermAs[Nat]("0"))))
			input := a.Have(
				"the chosen row tests a pair of active slots against one",
				"∀z:num. z ∈ {0} ⇒ polynomial_algebra_const(R, R.one) ∈ polynomial_algebra(R, T) ∧ e ∈ T ∧ i ∈ T",
				By(unitIn, h[3], h[4]))
			raw := a.Simplified(GroupPremises(
				h[0], singleton, unitIn, input, CoordinateProductEquations.At(R, T, ind, one, f, fx, fy)))
			X, data := a.UnpackAs[Set[poly]](raw, "X")
			rep := a.Conjuncts(
				data,
				"the inverse equations are finite",
				"they use the chosen slots",
				"their vanishing tests the product of the two coordinates")
			setZ := a.TermAs[Set[poly]]("insert(polynomial_algebra_var(R, e), D)")
			setI := a.TermAs[Set[poly]]("D ∪ X")
			finiteZ := a.Have(
				"the equations with the zero test form a finite set of parameter polynomials",
				"finite(insert(polynomial_algebra_var(R, e), D)) ∧ "+
					"insert(polynomial_algebra_var(R, e), D) ⊆ polynomial_algebra(R, T)",
				BySets(h[1], h[2], varIn, finite_set.FiniteInsert))
			finiteI := a.Have(
				"the equations with the inverse test form a finite set of parameter polynomials",
				"finite(D ∪ X) ∧ D ∪ X ⊆ polynomial_algebra(R, T)",
				BySets(h[1], h[2], rep[0], rep[1], finite_set.FiniteUnion.At(D, X)))
			vanishes := a.Have(
				"the two enlarged systems express the two coordinate conditions",
				Statement{
					Binders: "∀ρ:(num → A).",
					Hypotheses: []string{
						"∀j:num. j ∈ T ⇒ ρ(j) ∈ R.carrier",
					},
					Conclusion: "(«van»(insert(polynomial_algebra_var(R, e), D), ρ) ⇔ «van»(D, ρ) ∧ ρ(e) = R.zero) ∧ " +
						"(«van»(D ∪ X, ρ) ⇔ «van»(D, ρ) ∧ R.mul(ρ(e), ρ(i)) = R.one)",
				},
				Derive(func(z *Argument) {
					rho := z.FixAs[Fun[Nat, A]]("ρ")
					legal := z.Assume()
					val := z.Have(
						"the constant one evaluates to one",
						"polynomial_value(R, polynomial_algebra_const(R, R.one), ρ) = R.one",
						By(h[0], comm_ring.OneIn.At(R), PolynomialValueConst.At(R, rho, unit)))
					coord := z.Have(
						"the designated variable evaluates to its coordinate",
						"polynomial_value(R, polynomial_algebra_var(R, e), ρ) = ρ(e)",
						By(h[0], h[3], legal.At(e), PolynomialValueVar.At(R, rho, e)))
					inv := z.Have(
						"the inverse equations test product one",
						"«van»(X, ρ) ⇔ R.mul(ρ(e), ρ(i)) = R.one",
						BySets(legal, rep[2].At(rho), val))
					zero := z.Have(
						"the zero equation augments the original system by one value test",
						"«van»(insert(polynomial_algebra_var(R, e), D), ρ) ⇔ «van»(D, ρ) ∧ ρ(e) = R.zero",
						Simp(Fwd(set_basic.ForallInInsert)),
						By(coord))
					inverse := z.Have(
						"the union tests the original system together with product one",
						"«van»(D ∪ X, ρ) ⇔ «van»(D, ρ) ∧ R.mul(ρ(e), ρ(i)) = R.one",
						Simp(Fwd(set_basic.ForallInUnion)),
						By(inv))
					z.Show(
						"collect the two equivalences",
						By(zero, inverse))
				}))
			a.Take(setZ)
			a.Take(setI)
			a.Show(
				"use the zero and inverse coordinate systems",
				By(finiteZ, finiteI, vanishes))
		}),
})}
