package marked_system

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_places/number_field_places"
	"github.com/euc-ai/xugo/library/proofs/real/real_int"
	"github.com/euc-ai/xugo/library/proofs/real/real_order_ring"
	"github.com/euc-ai/xugo/library/proofs/real/tower/real_construction"
	"github.com/euc-ai/xugo/library/registry"
)

// BatchDigitIdealZero identifies the zeroth level of the filtration.
// A nonzero integral coefficient has nonnegative exponents in its principal ideal.
var BatchDigitIdealZero = batchDigitIdealZeroThm{family.Add(registry.ProofEntry{
	Name: "BatchDigitIdealZero",
	Key:  "prop_c673295d4eeb2c27",
	Build: family.Theorem(Statement{
		Binders:    "∀E:field_ops(complex). ∀P:set(complex). ∀N:num.",
		Hypotheses: []string{"nf_host(E)"},
		Conclusion: "batch_digit_ideal(E, P, N, 0) = batch_vectors(E, N)",
	}, func(
		a *Argument,
		E *Expr[FieldOps[Complex]],
		P *Expr[Set[Complex]],
		N *Expr[Nat],
		host Fact,
	) {
		all := a.Have(
			"Every integral coefficient meets the zeroth bound",
			Statement{
				Binders:    "∀u:(num → complex). ∀i:num.",
				Hypotheses: []string{"u ∈ batch_vectors(E, N)", "i < N"},
				Conclusion: "u(i) = &0 ∨ &0 ≤ &N * real_of_int(nf_order(E, P, u(i))) + &i",
			},
			Derive(func(b *Argument) {
				b.FixAs[Fun[Nat, Complex]]("u")
				b.FixAs[Nat]("i")
				data := b.Conjuncts(
					b.Assume(),
					"The vector is integral",
					"The coordinate lies in the batch")
				vector, below := data[0], data[1]
				nonzero := b.Unless(
					b.TermAs[Bool]("u(i) = &0"),
					"a zero coefficient always qualifies",
					Given(func(c *Argument, zero Fact) {
						c.Show(
							"the zero alternative holds",
							By(zero))
					}))
				integral := b.Have(
					"the coefficient is an integer of E",
					"u(i) ∈ nf_integers(E).carrier",
					BySets(vector, below, BatchVectorsDef.At(E, N)))
				n, exponent := b.ObtainAs[Nat](
					"The principal ideal gives a natural exponent at every index",
					"∃n:num. nf_order(E, P, u(i)) = int_of_num(n)",
					By(
						host,
						nonzero,
						integral,
						number_field_places.HostOperations.At(E),
						number_field_places.IntegralPrincipalFactorization.At(E, b.TermAs[Complex]("u(i)"))))
				b.Show(
					"The order and the index contribute nonnegative weights",
					ByArith(
						exponent,
						real_int.OfNumBridge.At(n),
						real_order_ring.LessEqMulLeft.At(
							b.TermAs[Real]("&N"), b.TermAs[Real]("&0"), b.TermAs[Real]("real_of_int(nf_order(E, P, u(i)))"))))
			}))
		a.Show(
			"There are no further conditions at level zero",
			Simp(Fwd(BatchDigitIdealDef)),
			BySets(all))
	}),
})}

// BatchDigitIdealMul keeps an ideal element at its level on multiplying
// from either side by any integral vector.
var BatchDigitIdealMul = batchDigitIdealMulThm{family.Add(registry.ProofEntry{
	Name: "BatchDigitIdealMul",
	Key:  "prop_2af5e2773eea948c",
	Build: family.Theorem(Statement{
		Binders: "∀E:field_ops(complex). ∀P:set(complex). ∀N j:num. ∀δ:complex. ∀v w:(num → complex).",
		Hypotheses: []string{
			"nf_host(E)",

			"δ ∈ nf_integers(E).carrier",
			"δ = &0 ∨ &N ≤ &N * real_of_int(nf_order(E, P, δ))",
			"v ∈ batch_digit_ideal(E, P, N, j)",
			"w ∈ batch_vectors(E, N)",
		},
		Conclusion: "batch_product(N, δ, v, w) ∈ batch_digit_ideal(E, P, N, j) ∧ " +
			"batch_product(N, δ, w, v) ∈ batch_digit_ideal(E, P, N, j)",
	}, func(
		a *Argument,
		E *Expr[FieldOps[Complex]],
		P *Expr[Set[Complex]],
		N, j *Expr[Nat],
		δ *Expr[Complex],
		v, w *Arrow[Nat, Complex],
		host, integral, shift, element, vector Fact,
	) {
		zero := a.TermAs[Nat]("0")
		level := a.Have(
			"The unrestricted factor has level zero",
			"w ∈ batch_digit_ideal(E, P, N, 0)",
			By(Normalized, host, vector, BatchDigitIdealZero.At(E, P, N)))
		atZero := a.Have(
			"The zeroth coordinate has no added weight",
			"δ = &0 ∨ &N ≤ &N * real_of_int(nf_order(E, P, δ)) + &0",
			ByArith(shift))
		weight := a.Have(
			"The reduction of degree N preserves the weight bound",
			"δ ∈ "+
				"{z:complex | "+
				"    z ∈ nf_integers(E).carrier ∧ (z = &0 ∨ &N ≤ &N * real_of_int(nf_order(E, P, z)) + &0)}",
			BySets(integral, atZero))
		a.Show(
			"Use the product bound in both orders",
			ByArith(
				host,
				weight,
				element,
				level,
				BatchDigitFiltration.At(E, P, N, j, zero, δ, v, w),
				BatchDigitFiltration.At(E, P, N, zero, j, δ, w, v)))
	}),
})}

// BatchDigitIdealAntitone forgets all conditions after the first a digits.
var BatchDigitIdealAntitone = batchDigitIdealAntitoneThm{family.Add(registry.ProofEntry{
	Name: "BatchDigitIdealAntitone",
	Key:  "prop_4480d58b9dd0bc11",
	Build: family.Theorem(Statement{
		Binders:    "∀E:field_ops(complex). ∀P:set(complex). ∀N a b:num. ∀v:(num → complex).",
		Hypotheses: []string{"a ≤ b", "v ∈ batch_digit_ideal(E, P, N, b)"},
		Conclusion: "v ∈ batch_digit_ideal(E, P, N, a)",
	}, func(
		arg *Argument,
		E *Expr[FieldOps[Complex]],
		P *Expr[Set[Complex]],
		N, a, b *Expr[Nat],
		v *Arrow[Nat, Complex],
		order, digits Fact,
	) {
		data := arg.Unfolded(digits, BatchDigitIdealDef)
		weaker := arg.Have(
			"Every nonzero coefficient has weight at least a",
			"∀i:num. i < N ⇒ v(i) = &0 ∨ &a ≤ &N * real_of_int(nf_order(E, P, v(i))) + &i",
			Derive(func(step *Argument) {
				step.FixAs[Nat]("i")
				index := step.Assume()
				bound := step.Have(
					"Use the bound at b",
					"v(i) = &0 ∨ &b ≤ &N * real_of_int(nf_order(E, P, v(i))) + &i",
					By(index, data))
				step.Show(
					"Lower the required weight",
					By(
						order,
						bound,
						real_construction.OfNumLessEq.At(a, b),
						real_construction.LessEqTrans.At(
							step.TermAs[Real]("&a"),
							step.TermAs[Real]("&b"),
							step.TermAs[Real]("&N * real_of_int(nf_order(E, P, v(i))) + &i"))))
			}))
		arg.Show(
			"The underlying integral vector is unchanged",
			Simp(Fwd(BatchDigitIdealDef)),
			BySets(data, weaker))
	}),
})}
