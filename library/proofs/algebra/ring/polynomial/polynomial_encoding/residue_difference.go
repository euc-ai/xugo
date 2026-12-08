package polynomial_encoding

import (
	. "github.com/euc-ai/xugo/library/authoring"
	cm "github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	mr "github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	cr "github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	pa "github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial_algebra"
	pv "github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial_algebra_evaluation"
	rh "github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_homomorphism"
	"github.com/euc-ai/xugo/library/registry"
)

// ResidueDifferencePolynomial — in a chart ring a fixed element minus a
// scalar polynomial times a power of one parameter is a chart polynomial
// with that value for every specialization of the parameters.
var ResidueDifferencePolynomial = residueDifferencePolynomialThm{family.Add(registry.ProofEntry{
	Name: "ResidueDifferencePolynomial",
	Key:  "prop_25d46bc4aa1f793",
	Build: family.Theorem(Statement{
		Abbrev: Abbrev{
			{Name: "differencePower", Text: "monoid_pow(polynomial_algebra_ring(R, S).mul, " +
				"    polynomial_algebra_ring(R, S).one, " +
				"    polynomial_algebra_var(R, i), " +
				"    n)"},
			{Name: "part", Text: "polynomial_algebra_ring(R, S).mul(«differencePower», P)"},
			{Name: "diff", Text: "polynomial_algebra_ring(R, S).sub(polynomial_algebra_const(R, z), «part»)"},
			{Name: "eval", Text: "λρ:(num → A). polynomial_algebra_eval(R, R, λz:A. z, ρ)"},
		},
		Binders: "∀R:ring_ops(A). ∀k:set(A). ∀S:set(num). ∀i n:num. ∀P:((num → num) → A). ∀z:A.",
		Hypotheses: []string{
			"comm_ring_on(R)",
			"k ⊆ R.carrier",
			"i ∈ S",
			"P ∈ polynomial_algebra(restrict_ring(R, k), S)",
			"z ∈ R.carrier",
		},
		Conclusion: "«diff» ∈ polynomial_algebra(R, S) ∧ " +
			"(∀ρ:(num → A). " +
			"    (∀j:num. j ∈ S ⇒ ρ(j) ∈ k) ⇒ " +
			"    polynomial_value(R, «diff», ρ) = " +
			"    R.sub(z, " +
			"        R.mul(monoid_pow(R.mul, R.one, ρ(i), n), polynomial_value(restrict_ring(R, k), P, ρ))))",
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		k *Expr[Set[A]],
		S *Expr[Set[Nat]],
		i, n *Expr[Nat],
		P *Arrow[Fun[Nat, Nat], A],
		z *Expr[A],
		ring, sub, index, over, member Fact,
	) {
		type poly = Fun[Fun[Nat, Nat], A]
		T := a.TermAs[RingOps[poly]]("polynomial_algebra_ring(R, S)")
		X := a.TermAs[poly]("polynomial_algebra_var(R, i)")
		pow := a.TermAs[poly]("«differencePower»")
		part := a.TermAs[poly]("«part»")
		constant := a.TermAs[poly]("polynomial_algebra_const(R, z)")
		id := a.TermAs[Fun[A, A]]("λz:A. z")
		constMap := a.TermAs[Fun[A, poly]]("polynomial_algebra_const(R)")
		carrier := a.Have(
			"the polynomial carrier is the algebra on the parameter indices",
			"polynomial_algebra_ring(R, S).carrier = polynomial_algebra(R, S) ∧ "+
				"comm_ring_on(polynomial_algebra_ring(R, S))",
			By(ring, pa.PolynomialAlgebraRingDef.At(R, S), pa.PolynomialAlgebraCommRingOn.At(R, S)))
		factors := a.Have(
			"the chart constant, the variable and the scalar polynomial lie in the algebra",
			"polynomial_algebra_var(R, i) ∈ polynomial_algebra_ring(R, S).carrier ∧ "+
				"P ∈ polynomial_algebra_ring(R, S).carrier ∧ "+
				"polynomial_algebra_const(R, z) ∈ polynomial_algebra_ring(R, S).carrier",
			BySets(
				index,
				ring,
				sub,
				over,
				member,
				carrier,
				pa.PolynomialAlgebraVarIn.At(R, S, i),
				pa.PolynomialAlgebraOverMono.At(R, k, S),
				pa.PolynomialAlgebraConstHom.At(R, S),
				rh.MapIn.At(R, T, constMap, z)))
		powIn := a.Have(
			"the power lies in the same algebra",
			"«differencePower» ∈ polynomial_algebra_ring(R, S).carrier",
			By(
				carrier,
				factors,
				cr.MulMonoidOn.At(T),
				cm.PowIn.At(
					a.TermAs[Set[poly]]("polynomial_algebra_ring(R, S).carrier"),
					a.TermAs[Op[poly]]("polynomial_algebra_ring(R, S).mul"),
					a.TermAs[poly]("polynomial_algebra_ring(R, S).one"),
					X,
					n)))
		product := a.Have(
			"the product with the residue polynomial stays in the algebra",
			"«part» ∈ polynomial_algebra_ring(R, S).carrier",
			By(carrier, factors, powIn, At(cr.MulIn, T, pow, P)))
		difference := a.Have(
			"subtract in the chart polynomial ring",
			"«diff» ∈ polynomial_algebra(R, S)",
			By(carrier, factors, product, cr.SubIn.At(T, constant, part)))
		values := a.Have(
			"the difference has the asserted residue under every specialization",
			Statement{
				Binders: "∀ρ:(num → A).",
				Hypotheses: []string{
					"∀j:num. j ∈ S ⇒ ρ(j) ∈ k",
				},
				Conclusion: "polynomial_value(R, «diff», ρ) = " +
					"R.sub(z, R.mul(monoid_pow(R.mul, R.one, ρ(i), n), polynomial_value(restrict_ring(R, k), P, ρ)))",
			},
			Derive(func(b *Argument) {
				rho := b.FixAs[Fun[Nat, A]]("ρ")
				valid := b.Assume()
				ev := b.TermAs[Fun[poly, A]]("«eval»(ρ)")
				ok := b.Have(
					"the parameter tuple lies in the chart",
					"∀j:num. j ∈ S ⇒ ρ(j) ∈ R.carrier",
					BySets(sub, valid))
				identity := b.Have(
					"the coefficients are evaluated by the identity",
					"ring_homomorphism(R, R, λz:A. z)",
					By(ring, rh.RingHomIdentity.At(R)))
				hom := b.Have(
					"evaluation is a ring homomorphism from the parameter algebra",
					"ring_homomorphism(polynomial_algebra_ring(R, S), R, «eval»(ρ))",
					By(identity, ok, pv.PolynomialAlgebraEvalHom.At(R, R, id, rho, S)))
				images := b.Have(
					"the chart constant and the parameter evaluate to their prescribed values",
					"«eval»(ρ, polynomial_algebra_const(R, z)) = z ∧ «eval»(ρ, polynomial_algebra_var(R, i)) = ρ(i)",
					By(
						index,
						ok,
						member,
						identity,
						pv.PolynomialAlgebraEvalConst.At(R, R, id, rho, z),
						pv.PolynomialAlgebraEvalVar.At(R, R, id, rho, i)))
				scalar := b.Have(
					"scalar evaluation and chart evaluation use the same operations",
					"«eval»(ρ, P) = polynomial_value(restrict_ring(R, k), P, ρ)",
					Simp(
						Fwd(PolynomialValueDef),
						Fwd(pv.PolynomialAlgebraEvalDef),
						Fwd(pv.MonomialEvalDef),
						Fwd(mr.RestrictRingDef)),
					Basic())
				raised := b.Have(
					"evaluation takes the parameter power to the power of its value",
					"«eval»(ρ, «differencePower») = monoid_pow(R.mul, R.one, ρ(i), n)",
					By(hom, factors, images, rh.RingMapPower.At(T, R, ev, n, X)))
				multiplied := b.Have(
					"evaluation takes the product to the product of the values",
					"«eval»(ρ, «part») = "+
						"R.mul(monoid_pow(R.mul, R.one, ρ(i), n), polynomial_value(restrict_ring(R, k), P, ρ))",
					By(hom, factors, powIn, raised, scalar, rh.MapMul.At(T, R, ev, pow, P)))
				b.Show(
					"evaluate the difference",
					By(
						hom,
						factors,
						product,
						images,
						multiplied,
						rh.MapSub.At(T, R, ev, constant, part),
						PolynomialValueDef.At(R, b.TermAs[poly]("«diff»"), rho)))
			}))
		a.Show(
			"the displayed polynomial represents the residue difference",
			By(difference, values))
	}),
})}
