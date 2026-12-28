package marked_system

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_places/number_field_places"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/registry"
)

// BatchDigitSingleton — for a batch vector supported at s the digit
// condition reduces to the one coefficient in that slot.
var BatchDigitSingleton = batchDigitSingletonThm{family.Add(registry.ProofEntry{
	Name: "BatchDigitSingleton",
	Key:  "prop_2f789565ea1bafe0",
	Build: family.Theorem(Statement{
		Binders: "∀E:field_ops(complex). ∀P:set(complex). ∀N s k:num. ∀x:complex.",
		Hypotheses: []string{
			"nf_host(E)",
			"s < N",
		},
		Conclusion: "«singleton» ∈ batch_digit_ideal(E, P, N, k) ⇔ x ∈ «digitLevel»(k, s)",
		Abbrev: Abbrev{
			{Name: "digitLevel", Text: "λk t:num. " +
				"    {z:complex | " +
				"        z ∈ nf_integers(E).carrier ∧ (z = &0 ∨ &k ≤ &N * real_of_int(nf_order(E, P, z)) + &t)}"},
			{Name: "singleton", Text: "λi:num. COND(i = s, x, &0)"},
		},
	}, func(
		a *Argument,
		E *Expr[FieldOps[Complex]],
		P *Expr[Set[Complex]],
		N, s, k *Expr[Nat],
		x *Expr[Complex],
		host, slot Fact,
	) {
		integers := a.Have(
			"the integers of E form a ring",
			"comm_ring_on(nf_integers(E))",
			By(host, number_field_places.IntegersCommRing))
		zero := a.Have(
			"the other slots are filled with an integral zero",
			"complex_of_real(&0) ∈ nf_integers(E).carrier",
			By(
				Normalized,
				host,
				number_field_places.HostComplexArithmetic.At(E),
				comm_ring.ZeroIn.Read(integers)))
		tail := a.Have(
			"every slot past the batch differs from s",
			"∀i:num. N ≤ i ⇒ «singleton»(i) = &0",
			ByArith(slot))
		vectors := BatchVectorsDef.At(E, N)
		a.Iff()
		a.Forward(
			"read the coordinate at s",
			func(b *Argument, member Fact) {
				coordinate := b.Have(
					"the level controls every coordinate within the batch",
					"∀u:(num → complex). ∀i:num. u ∈ batch_digit_ideal(E, P, N, k) ∧ i < N ⇒ u(i) ∈ «digitLevel»(k, i)",
					Simp(Fwd(BatchDigitIdealDef)),
					BySets(vectors))
				b.Show(
					"the coordinate at s is x",
					By(slot, member, coordinate.At(b.TermAs[Fun[Nat, Complex]]("«singleton»"), s)))
			})
		a.Backward(
			"extend the coefficient by zero",
			func(b *Argument, allowed Fact) {
				coordinates := b.Have(
					"every slot in the batch meets its digit bound",
					"∀i:num. i < N ⇒ «singleton»(i) ∈ «digitLevel»(k, i)",
					Derive(func(d *Argument) {
						d.FixAs[Nat]("i")
						d.Assume()
						d.Cases(d.TermAs[Bool]("i = s"))
						d.When(
							"the selected slot",
							func(f *Argument, selected Fact) {
								f.Show(
									"use the bound on x",
									By(Normalized, selected, allowed))
							})
						d.Otherwise(
							"any other slot",
							func(f *Argument, other Fact) {
								f.Show(
									"zero satisfies the bound",
									By(other, zero))
							})
					}))
				b.Show(
					"the initial coefficients and the zero tail give membership",
					Simp(Fwd(BatchDigitIdealDef)),
					BySets(coordinates, tail, vectors))
			})
	}),
})}

// BatchDigitLift — the vector supported in degree s with coefficient cδᵗ
// lies in level j = tN + s. Its class in the next quotient vanishes
// exactly when c has zero residue at P.
var BatchDigitLift = batchDigitLiftThm{family.Add(registry.ProofEntry{
	Name: "BatchDigitLift",
	Key:  "prop_8fc15352b8285d16",
	Build: family.Theorem(Statement{
		Binders: "∀E:field_ops(complex). ∀P:set(complex). ∀N t s j:num. ∀δ c:complex.",
		Hypotheses: []string{
			"nf_host(E)",
			"nf_prime(E, P)",
			"s < N",
			"j = t * N + s",
			"δ ∈ nf_integers(E).carrier",
			"δ ≠ &0",
			"nf_order(E, P, δ) = 1",
			"c ∈ nf_integers(E).carrier",
		},
		Conclusion: "«point» ∈ batch_digit_ideal(E, P, N, j) ∧ " +
			"(«point» ∈ batch_digit_ideal(E, P, N, j + 1) ⇔ c ∈ P)",
		Abbrev: Abbrev{
			{Name: "lift", Text: "c * monoid_pow(complex_mul, &1, δ, t)"},
			{Name: "point", Text: "λi:num. COND(i = s, «lift», &0)"},
		},
	}, func(
		a *Argument,
		E *Expr[FieldOps[Complex]],
		P *Expr[Set[Complex]],
		N, t, s, j *Expr[Nat],
		δ, c *Expr[Complex],
		given Fact,
	) {
		lift := a.TermAs[Complex]("«lift»")
		positive := a.Have(
			"The selected slot lies in a nonempty batch",
			"0 < N",
			ByArith(given))
		a.Show(
			"test the single coefficient at the two consecutive levels",
			By(
				given,
				positive,
				number_field_places.UniformizerPowerLevel.At(E, P, N, t, s, j, δ, c),
				BatchDigitSingleton.At(E, P, N, s, j, lift),
				BatchDigitSingleton.At(E, P, N, s, a.TermAs[Nat]("j + 1"), lift)))
	}),
})}
