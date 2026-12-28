package marked_system

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_places/number_field_places"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ideal_factorization"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_div_mod"
	"github.com/euc-ai/xugo/library/registry"
)

// BatchDigitCRT — a single batch vector realizes prescribed initial digits
// at finitely many primes, with the precision allowed to vary by prime.
// Each coordinate has its own family of prime powers for Chinese remaindering.
var BatchDigitCRT = batchDigitCRTThm{family.Add(registry.ProofEntry{
	Name: "BatchDigitCRT",
	Key:  "prop_e2772e91d4adb8e1",
	Build: family.Sections(Statement{
		Binders: "∀E:field_ops(complex). " +
			"∀N:num. " +
			"∀S:set(set(complex)). " +
			"∀κ:(set(complex) → num). " +
			"∀v:(set(complex) → num → complex).",
		Hypotheses: []string{
			"nf_host(E)",
			"finite(S)",
			"∀P:set(complex). P ∈ S ⇒ nf_prime(E, P)",
			"∀i:num. i < N ⇒ ∀P:set(complex). P ∈ S ⇒ v(P, i) ∈ nf_integers(E).carrier",
		},
		Conclusion: "∃u:(num → complex). " +
			"    u ∈ batch_vectors(E, N) ∧ (∀P:set(complex). ∀i:num. P ∈ S ∧ i < N ⇒ «agrees»(P, i, u(i)))",
		Abbrev: Abbrev{
			{Name: "modulus", Text: "λP:set(complex). ideal_pow(nf_integers(E), P, n(P))"},
			{Name: "blocks", Text: "λP:set(complex). div(κ(P), N)"},
			{Name: "cut", Text: "λP:set(complex). rem(κ(P), N)"},
			{Name: "exponent", Text: "λP:set(complex). λi:num. " +
				"    COND(i < «cut»(P), «blocks»(P) + 1, «blocks»(P))"},
			{Name: "difference", Text: "λP:set(complex). λi:num. λx:complex. x - v(P, i)"},
			{Name: "agrees", Text: "λP:set(complex). λi:num. λx:complex. " +
				"    «difference»(P, i, x) = &0 ∨ " +
				"    &κ(P) ≤ &N * real_of_int(nf_order(E, P, «difference»(P, i, x))) + &i"},
			{Name: "fits", Text: "λi:num. λx:complex. " +
				"    (i < N ⇒ x ∈ nf_integers(E).carrier ∧ (∀P:set(complex). P ∈ S ⇒ «agrees»(P, i, x))) ∧ " +
				"    (N ≤ i ⇒ x = &0)"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		residues := ctx.Lemma(Statement{
			Binders: "∀E:field_ops(complex). " +
				"∀S:set(set(complex)). " +
				"∀n:(set(complex) → num). " +
				"∀c:(set(complex) → complex).",
			Hypotheses: []string{
				"nf_host(E)",
				"finite(S)",
				"∀P:set(complex). P ∈ S ⇒ nf_prime(E, P)",
				"∀P:set(complex). P ∈ S ⇒ c(P) ∈ nf_integers(E).carrier",
			},
			Conclusion: "∃x:complex. " +
				"    x ∈ nf_integers(E).carrier ∧ (∀P:set(complex). P ∈ S ⇒ x - c(P) ∈ «modulus»(P))",
		}, func(
			a *Argument,
			E *Expr[FieldOps[Complex]],
			S *Expr[Set[Set[Complex]]],
			n *Arrow[Set[Complex], Nat],
			c *Arrow[Set[Complex], Complex],
			host, finite, primes, integral Fact,
		) {
			ideals := a.Have(
				"each modulus is an ideal of the integers",
				"∀P:set(complex). P ∈ S ⇒ ring_ideal(nf_integers(E), «modulus»(P))",
				Derive(func(b *Argument) {
					P := b.FixAs[Set[Complex]]("P")
					active := b.Assume()
					b.Show(
						"a power of a prime is an ideal",
						By(host, primes.At(P), active, number_field_places.PrimePowerExponents.At(E, P, n.Apply(P))))
				}))
			comaximal := a.Have(
				"distinct active primes give comaximal moduli",
				Statement{
					Binders: "∀P Q:set(complex).",
					Hypotheses: []string{
						"P ∈ S",
						"Q ∈ S",
						"P ≠ Q",
					},
					Conclusion: "ideal_span(nf_integers(E), «modulus»(P) ∪ «modulus»(Q)) = nf_integers(E).carrier",
				},
				Derive(func(b *Argument) {
					P := b.FixAs[Set[Complex]]("P")
					Q := b.FixAs[Set[Complex]]("Q")
					distinct := b.Assume()
					b.Show(
						"the two prime powers together generate the unit ideal",
						By(
							host,
							primes.At(P),
							primes.At(Q),
							distinct,
							number_field_places.PrimePowersComaximal.At(E, P, Q, n.Apply(P), n.Apply(Q))))
				}))
			solution := a.Have(
				"solve all congruences in the ring of integers by the Chinese remainder theorem",
				"∃x:complex. "+
					"    x ∈ nf_integers(E).carrier ∧ "+
					"    (∀P:set(complex). P ∈ S ⇒ nf_integers(E).sub(x, c(P)) ∈ «modulus»(P))",
				By(
					finite,
					host,
					comaximal,
					ideals,
					integral,
					number_field_places.IntegersCommRing.At(E),
					ideal_factorization.ChineseRemainder.At(
						a.TermAs[module_record.RingOps[Complex]]("nf_integers(E)"),
						S,
						a.TermAs[Fun[Set[Complex], Set[Complex]]]("«modulus»"),
						c)))
			a.Show(
				"subtraction in this ring is ordinary complex subtraction",
				By(Normalized, host, solution, number_field_places.HostRestriction.At(E)))
		})
		return ctx.Theorem(headline, func(
			a *Argument,
			E *Expr[FieldOps[Complex]],
			N *Expr[Nat],
			S *Expr[Set[Set[Complex]]],
			κ *Arrow[Set[Complex], Nat],
			v *Arrow2[Set[Complex], Nat, Complex],
			host, finite, primes, coefficients Fact,
		) {
			each := a.Have(
				"each coordinate admits one value meeting every prescribed precision",
				"∀i:num. ∃x:complex. «fits»(i, x)",
				Derive(func(b *Argument) {
					i := b.FixAs[Nat]("i")
					b.Cases(b.TermAs[Bool]("i < N"))
					b.When(
						"inside the batch",
						func(c *Argument, index Fact) {
							integral := c.Have(
								"the specified residues are integral",
								"∀P:set(complex). P ∈ S ⇒ v(P, i) ∈ nf_integers(E).carrier",
								By(index, coefficients.At(i)))
							x, solution := c.ObtainAs[Complex](
								"solve the congruences for the prime powers required at position i",
								"∃x:complex. "+
									"    x ∈ nf_integers(E).carrier ∧ "+
									"    (∀P:set(complex). "+
									"        P ∈ S ⇒ «difference»(P, i, x) ∈ ideal_pow(nf_integers(E), P, «exponent»(P, i)))",
								By(
									finite,
									host,
									primes,
									integral,
									At(
										residues,
										E,
										S,
										c.TermAs[Fun[Set[Complex], Nat]]("λP:set(complex). «exponent»(P, i)"),
										c.TermAs[Fun[Set[Complex], Complex]]("λP:set(complex). v(P, i)"))))
							c.Take(x)
							digits := c.Have(
								"all active primes see the required number of digits",
								"∀P:set(complex). P ∈ S ⇒ «agrees»(P, i, x)",
								Derive(func(d *Argument) {
									P := d.FixAs[Set[Complex]]("P")
									active := d.Assume()
									difference := d.Have(
										"the difference of the two integers is integral",
										"«difference»(P, i, x) ∈ nf_integers(E).carrier",
										By(
											Normalized,
											host,
											solution,
											active,
											integral.At(P),
											number_field_places.HostRestriction.At(E),
											number_field_places.IntegersCommRing.At(E),
											comm_ring.SubIn.At(
												d.TermAs[module_record.RingOps[Complex]]("nf_integers(E)"), x, d.TermAs[Complex]("v(P, i)"))))
									division := d.Have(
										"split the precision at P into complete blocks and a remainder",
										"κ(P) = «blocks»(P) * N + «cut»(P) ∧ «cut»(P) < N",
										ByArith(index, nat_div_mod.Division.At(κ.Apply(P), N)))
									d.Show(
										"the prime power condition gives the digit bound on the difference",
										By(
											host,
											primes.At(P),
											index,
											difference,
											active,
											division,
											solution,
											At(
												number_field_places.OrderThresholdPrimePower,
												E,
												P,
												N,
												d.TermAs[Nat]("«blocks»(P)"),
												d.TermAs[Nat]("«cut»(P)"),
												i,
												κ.Apply(P),
												d.TermAs[Complex]("«difference»(P, i, x)"))))
								}))
							c.Show(
								"the chosen integer meets every condition at i",
								ByArith(digits, index, solution))
						})
					b.Otherwise(
						"beyond the batch",
						func(c *Argument, outside Fact) {
							c.Take(c.TermAs[Complex]("&0"))
							c.Show(
								"zero supplies the required padding",
								By(outside))
						})
				}))
			u, chosen := a.ObtainAs[Fun[Nat, Complex]](
				"choose one solution at each coordinate",
				"∃u:(num → complex). ∀i:num. «fits»(i, u(i))",
				By(each))
			a.Take(u)
			a.Show(
				"these choices form a batch vector with all the prescribed digits",
				BySets(chosen, BatchVectorsDef.At(E, N)))
		})
	}),
})}
