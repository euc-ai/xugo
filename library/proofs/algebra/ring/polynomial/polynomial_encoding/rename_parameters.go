package polynomial_encoding

import (
	. "github.com/euc-ai/xugo/library/authoring"
	pa "github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial_algebra"
	pv "github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial_algebra_evaluation"
	rh "github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_homomorphism"
	"github.com/euc-ai/xugo/library/registry"
)

// RenameParameters — reindexing a polynomial's variables gives a polynomial
// in the destination slots. Its value is obtained by reading each original
// coordinate at its destination; repeated destinations are allowed.
var RenameParameters = renameParametersThm{family.Add(registry.ProofEntry{
	Name: "RenameParameters",
	Key:  "prop_b0df5e5fd5714f",
	Build: family.Theorem(Statement{
		Abbrev: Abbrev{
			{Name: "targetVar", Text: "λi:num. polynomial_algebra_var(R, j(i))"},
			{Name: "moved", Text: "polynomial_algebra_eval(R, " +
				"    polynomial_algebra_ring(R, T), " +
				"    polynomial_algebra_const(R), " +
				"    «targetVar», " +
				"    p)"},
			{Name: "evAt", Text: "λρ:(num → A). polynomial_algebra_eval(R, R, λc:A. c, ρ)"},
		},
		Binders:    "∀R:ring_ops(A). ∀S T:set(num). ∀j:(num → num). ∀p:((num → num) → A).",
		Hypotheses: []string{"comm_ring_on(R)", "∀i:num. i ∈ S ⇒ j(i) ∈ T", "p ∈ polynomial_algebra(R, S)"},
		Conclusion: "«moved» ∈ polynomial_algebra(R, T) ∧ " +
			"(∀ρ:(num → A). " +
			"    (∀i:num. ρ(i) ∈ R.carrier) ⇒ " +
			"    polynomial_value(R, «moved», ρ) = polynomial_value(R, p, λi:num. ρ(j(i))))",
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		S, T *Expr[Set[Nat]],
		j *Arrow[Nat, Nat],
		p *Arrow[Fun[Nat, Nat], A],
		ring, slots, polyIn Fact,
	) {
		type poly = Fun[Fun[Nat, Nat], A]
		dest := a.TermAs[RingOps[poly]]("polynomial_algebra_ring(R, T)")
		coef := a.TermAs[Fun[A, poly]]("polynomial_algebra_const(R)")
		vars := a.TermAs[Fun[Nat, poly]]("«targetVar»")
		id := a.TermAs[Fun[A, A]]("λc:A. c")
		cMap := a.Have(
			"the constant polynomials embed the coefficients",
			"ring_homomorphism(R, polynomial_algebra_ring(R, T), polynomial_algebra_const(R))",
			By(ring, pa.PolynomialAlgebraConstHom.At(R, T)))
		carrier := a.Have(
			"the destination carrier consists of the destination polynomials",
			"polynomial_algebra_ring(R, T).carrier = polynomial_algebra(R, T)",
			By(pa.PolynomialAlgebraRingDef.At(R, T)))
		varsIn := a.Have(
			"the new images of the original variables lie in the destination algebra",
			"∀i:num. i ∈ S ⇒ «targetVar»(i) ∈ polynomial_algebra_ring(R, T).carrier",
			a.ForEach(func(i *Expr[Nat]) Action {
				return By(carrier, ring, slots.At(i), pa.PolynomialAlgebraVarIn.At(R, T, j.Apply(i)))
			}))
		moved := a.Have(
			"substituting the destination variables produces a destination polynomial",
			"«moved» ∈ polynomial_algebra(R, T)",
			By(carrier, cMap, varsIn, polyIn, pv.PolynomialAlgebraEvalIn.At(R, dest, coef, vars, S, p)))
		values := a.Have(
			"evaluation reads the parameters at their new indices",
			Statement{
				Binders: "∀ρ:(num → A).",
				Hypotheses: []string{
					"∀i:num. ρ(i) ∈ R.carrier",
				},
				Conclusion: "polynomial_value(R, «moved», ρ) = polynomial_value(R, p, λi:num. ρ(j(i)))",
			},
			Derive(func(b *Argument) {
				rho := b.FixAs[Fun[Nat, A]]("ρ")
				valid := b.Assume()
				ev := b.TermAs[Fun[poly, A]]("«evAt»(ρ)")
				identity := b.Have(
					"the coefficients act by the identity",
					"ring_homomorphism(R, R, λc:A. c)",
					By(ring, rh.RingHomIdentity.At(R)))
				eval := b.Have(
					"the destination tuple induces an evaluation homomorphism",
					"ring_homomorphism(polynomial_algebra_ring(R, T), R, «evAt»(ρ))",
					By(valid, identity, pv.PolynomialAlgebraEvalHom.At(R, R, id, rho, T)))
				constants := b.Have(
					"the evaluation fixes constant polynomials",
					"∀c:A. c ∈ R.carrier ⇒ «evAt»(ρ, polynomial_algebra_const(R)(c)) = c",
					b.ForEach(func(c *Expr[A]) Action {
						return By(identity, pv.PolynomialAlgebraEvalConst.At(R, R, id, rho, c))
					}))
				newCoords := b.Have(
					"each reindexed variable evaluates to the chosen destination coordinate",
					"(λi:num. «evAt»(ρ, «targetVar»(i))) = λi:num. ρ(j(i))",
					Funext(),
					Derive(func(d *Argument) {
						i := d.FixAs[Nat]("i")
						d.Show(
							"evaluate the variable at its new address",
							By(identity, valid.At(j.Apply(i)), pv.PolynomialAlgebraEvalVar.At(R, R, id, rho, j.Apply(i))))
					}))
				b.Show(
					"compose substitution with evaluation of the destination tuple",
					Simp(Fwd(PolynomialValueDef)),
					By(
						cMap,
						eval,
						identity,
						constants,
						varsIn,
						polyIn,
						newCoords,
						pv.PolynomialAlgebraEvalNatural.At(R, dest, R, coef, ev, id, S, vars, p)))
			}))
		a.Show(
			"the substituted polynomial has the stated values in its destination slots",
			By(moved, values))
	}),
})}
