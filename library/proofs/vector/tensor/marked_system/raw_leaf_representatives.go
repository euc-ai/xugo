package marked_system

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_places/number_field_places"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_field"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/registry"
)

// batchVectorSums proves closure under pointwise addition and subtraction
// by combining integrality on the batch with zero padding beyond it.
func batchVectorSums(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀E:field_ops(complex). ∀N:num. ∀u v:(num → complex).",
		Hypotheses: []string{
			"nf_host(E)",
			"u ∈ batch_vectors(E, N)",
			"v ∈ batch_vectors(E, N)",
		},
		Conclusion: "«sum»(u, v) ∈ batch_vectors(E, N) ∧ «diff»(u, v) ∈ batch_vectors(E, N)",
	}, func(
		a *Argument,
		E *Expr[FieldOps[Complex]],
		N *Expr[Nat],
		u, v *Arrow[Nat, Complex],
		host, uIn, vIn Fact,
	) {
		integral := a.Have(
			"sums and differences of integers of E are integral",
			Statement{
				Binders: "∀x y:complex.",
				Hypotheses: []string{
					"x ∈ nf_integers(E).carrier",
					"y ∈ nf_integers(E).carrier",
				},
				Conclusion: "x + y ∈ nf_integers(E).carrier ∧ x - y ∈ nf_integers(E).carrier",
			},
			Derive(func(b *Argument) {
				x := b.FixAs[Complex]("x")
				y := b.FixAs[Complex]("y")
				inside := b.Assume()
				R := b.TermAs[module_record.RingOps[Complex]]("nf_integers(E)")
				b.Show(
					"the integer ring inherits its operations from the complex numbers",
					By(
						Normalized,
						host,
						inside,
						number_field_places.HostComplexArithmetic.At(E),
						number_field_places.IntegersCommRing.At(E),
						comm_ring.SubIn.At(R, x, y),
						comm_ring.AddIn.At(R, x, y)))
			}))
		tail := a.Have(
			"the zero tails remain zero",
			"complex_of_real(&0) + &0 = &0 ∧ complex_of_real(&0) - &0 = &0",
			ByArith())
		first := a.Unfolded(uIn, BatchVectorsDef)
		second := a.Unfolded(vIn, BatchVectorsDef)
		a.Show(
			"combine the coordinates inside and outside the batch",
			Simp(Fwd(BatchVectorsDef)),
			BySets(integral, first, second, tail))
	})
}

// BatchDigitIdealAdditive — sums and differences preserve the vanishing
// of the first m digits. Each coefficient lies in an additive monoid
// whose order bound is also invariant under negation.
var BatchDigitIdealAdditive = batchDigitIdealAdditiveThm{family.Add(registry.ProofEntry{
	Name: "BatchDigitIdealAdditive",
	Key:  "prop_a90d9d1c6a7aaebe",
	Build: family.Sections(Statement{
		Binders: "∀E:field_ops(complex). ∀P:set(complex). ∀N m:num. ∀u v:(num → complex).",
		Hypotheses: []string{
			"nf_host(E)",
			"u ∈ «ideal»",
			"v ∈ «ideal»",
		},
		Conclusion: "«sum»(u, v) ∈ «ideal» ∧ «diff»(u, v) ∈ «ideal»",
		Abbrev: Abbrev{
			{Name: "ideal", Text: "batch_digit_ideal(E, P, N, m)"},
			{Name: "sum", Text: "λu v:(num → complex). λi:num. u(i) + v(i)"},
			{Name: "diff", Text: "λu v:(num → complex). λi:num. u(i) - v(i)"},
			{Name: "digitLevel", Text: "λP:set(complex). λm r:num. " +
				"    {z:complex | " +
				"        z ∈ nf_integers(E).carrier ∧ (z = &0 ∨ &m ≤ &N * real_of_int(nf_order(E, P, z)) + &r)}"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		batches := batchVectorSums(ctx)
		coefficients := ctx.Lemma(Statement{
			Binders: "∀E:field_ops(complex). ∀P:set(complex). ∀N m r:num. ∀x y:complex.",
			Hypotheses: []string{
				"nf_host(E)",
				"x ∈ «digitLevel»(P, m, r)",
				"y ∈ «digitLevel»(P, m, r)",
			},
			Conclusion: "x + y ∈ «digitLevel»(P, m, r) ∧ x - y ∈ «digitLevel»(P, m, r)",
		}, func(
			a *Argument,
			E *Expr[FieldOps[Complex]],
			P *Expr[Set[Complex]],
			N, m, r *Expr[Nat],
			x, y *Expr[Complex],
			host, xIn, yIn Fact,
		) {
			integral := a.Have(
				"the negative coefficient remains integral",
				"-y ∈ nf_integers(E).carrier",
				By(
					Normalized,
					host,
					yIn,
					number_field_places.HostComplexArithmetic.At(E),
					number_field_places.IntegersCommRing.At(E),
					comm_ring.NegIn.At(a.TermAs[module_record.RingOps[Complex]]("nf_integers(E)"), y)))
			negative := a.Have(
				"negation preserves the digit bound",
				"-y ∈ «digitLevel»(P, m, r)",
				Derive(func(b *Argument) {
					nonzero := b.Unless(
						b.TermAs[Bool]("y = &0"),
						"zero already has every required digit",
						Given(func(c *Argument, zero Fact) {
							c.Show(
								"its negative is zero too",
								ByArith(zero, integral))
						}))
					field := b.Have(
						"the coefficient lies in E",
						"y ∈ E.carrier",
						BySets(host, yIn, number_field_places.HostRingOperations.At(E)))
					b.Show(
						"a nonzero element and its negative have the same order",
						By(
							Normalized,
							host,
							nonzero,
							field,
							yIn,
							integral,
							number_field_places.HostOperations.At(E),
							number_field_places.OrderNegation.At(E, P, y)))
				}))
			monoid := a.Have(
				"coefficients at this level form an additive monoid",
				"comm_monoid_on(«digitLevel»(P, m, r), complex_add, &0)",
				By(host, number_field_places.OrderLevelMonoid))
			add := comm_monoid.OpIn.Read(monoid)
			a.Show(
				"add either the coefficient or its negative",
				By(
					xIn,
					yIn,
					negative,
					At(add, x, y),
					At(add, x, a.TermAs[Complex]("-y")),
					complex_field.ComplexSubDef.At(x, y)))
		})

		return ctx.Theorem(headline, Opening(Unfold(BatchDigitIdealDef), func(
			a *Argument,
			E *Expr[FieldOps[Complex]],
			P *Expr[Set[Complex]],
			N, m *Expr[Nat],
			u, v *Arrow[Nat, Complex],
			host, uIn, vIn Fact,
		) {
			vectors := a.Have(
				"the two combinations are batch vectors",
				"«sum»(u, v) ∈ batch_vectors(E, N) ∧ «diff»(u, v) ∈ batch_vectors(E, N)",
				By(host, uIn, vIn, batches))
			orders := a.Have(
				"each coordinate retains its required order",
				"∀i:num. i < N ⇒ u(i) + v(i) ∈ «digitLevel»(P, m, i) ∧ u(i) - v(i) ∈ «digitLevel»(P, m, i)",
				Derive(func(b *Argument) {
					b.FixAs[Nat]("i")
					index := b.Assume()
					entries := b.Have(
						"both input coordinates belong to the same level",
						"u(i) ∈ «digitLevel»(P, m, i) ∧ v(i) ∈ «digitLevel»(P, m, i)",
						BySets(index, uIn, vIn, BatchVectorsDef.At(E, N)))
					b.Show(
						"combine them at that level",
						By(host, entries, coefficients))
				}))
			a.Show(
				"apply the bounds throughout the batch",
				BySets(orders, vectors))
		}))
	}),
})}

// BatchDigitClasses — prescribed local digits at finitely many primes
// determine a nonempty coset of the digit lattice. Chinese remaindering
// gives a base point. Subtracting two solutions removes the local data,
// and adding a lattice vector preserves them.
var BatchDigitClasses = batchDigitClassesThm{family.Add(registry.ProofEntry{
	Name: "BatchDigitClasses",
	Key:  "prop_78bad5972df8a63f",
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
			"∀P:set(complex). P ∈ S ⇒ v(P) ∈ batch_vectors(E, N)",
			"∀P:set(complex). nf_prime(E, P) ∧ P ∉ S ⇒ κ(P) = 0",
		},
		Conclusion: "(∃u:(num → complex). «matches»(u)) ∧ " +
			"(∀u z:(num → complex). «matches»(u) ⇒ («diff»(z, u) ∈ digit_lattice(E, N, κ) ⇔ «matches»(z)))",
		Abbrev: Abbrev{
			{Name: "sum", Text: "λu v:(num → complex). λi:num. u(i) + v(i)"},
			{Name: "diff", Text: "λu v:(num → complex). λi:num. u(i) - v(i)"},
			{Name: "I", Text: "λP:set(complex). batch_digit_ideal(E, P, N, κ(P))"},
			{Name: "matches", Text: "λz:(num → complex). " +
				"    z ∈ batch_vectors(E, N) ∧ (∀P:set(complex). P ∈ S ⇒ «diff»(z, v(P)) ∈ «I»(P))"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		batches := batchVectorSums(ctx)
		supported := ctx.Lemma(Statement{
			Binders: "∀E:field_ops(complex). " +
				"∀N:num. " +
				"∀S:set(set(complex)). " +
				"∀κ:(set(complex) → num). " +
				"∀u:(num → complex).",
			Hypotheses: []string{
				"nf_host(E)",
				"u ∈ batch_vectors(E, N)",
				"∀P:set(complex). nf_prime(E, P) ∧ P ∉ S ⇒ κ(P) = 0",
				"∀P:set(complex). P ∈ S ⇒ u ∈ «I»(P)",
			},
			Conclusion: "u ∈ digit_lattice(E, N, κ)",
		}, func(
			a *Argument,
			E *Expr[FieldOps[Complex]],
			N *Expr[Nat],
			S *Expr[Set[Set[Complex]]],
			κ *Arrow[Set[Complex], Nat],
			u *Arrow[Nat, Complex],
			host, vector, outside, inside Fact,
		) {
			all := a.Have(
				"Check each prime at its prescribed precision",
				"∀P:set(complex). nf_prime(E, P) ⇒ u ∈ «I»(P)",
				Derive(func(b *Argument) {
					P := b.FixAs[Set[Complex]]("P")
					prime := b.Assume()
					b.Cases(b.TermAs[Bool]("P ∈ S"))
					b.When(
						"The prime is in the support",
						func(c *Argument, active Fact) {
							c.Show(
								"Use the given local class",
								By(active, inside.At(P)))
						})
					b.Otherwise(
						"The precision vanishes outside the support",
						func(c *Argument, inactive Fact) {
							c.Show(
								"Every batch vector has level zero",
								By(Normalized, host, prime, inactive, outside.At(P), vector, BatchDigitIdealZero.At(E, P, N)))
						})
				}))
			a.Show(
				"Combine the local conditions into the digit lattice",
				BySets(vector, a.Simplified(all, Fwd(BatchDigitIdealDef)), DigitLatticeDef.At(E, N, κ)))
		})
		solution := ctx.Lemma(Statement{
			Binders: "∀E:field_ops(complex). " +
				"∀N:num. " +
				"∀S:set(set(complex)). " +
				"∀κ:(set(complex) → num). " +
				"∀v:(set(complex) → num → complex).",
			Hypotheses: []string{
				"nf_host(E)",
				"finite(S)",
				"∀P:set(complex). P ∈ S ⇒ nf_prime(E, P)",
				"∀P:set(complex). P ∈ S ⇒ v(P) ∈ batch_vectors(E, N)",
			},
			Conclusion: "∃u:(num → complex). «matches»(u)",
		}, func(
			a *Argument,
			E *Expr[FieldOps[Complex]],
			N *Expr[Nat],
			S *Expr[Set[Set[Complex]]],
			κ *Arrow[Set[Complex], Nat],
			v *Arrow2[Set[Complex], Nat, Complex],
			host, finite, primes, vectors Fact,
		) {
			data := a.Have(
				"the prescribed entries are integral",
				"∀i:num. i < N ⇒ ∀P:set(complex). P ∈ S ⇒ v(P, i) ∈ nf_integers(E).carrier",
				BySets(vectors, BatchVectorsDef.At(E, N)))
			u, solved := a.UnpackAs[Fun[Nat, Complex]](
				GroupPremises(finite, host, primes, data, BatchDigitCRT.At(E, N, S, κ, v)), "u")
			a.Take(u)
			a.Show(
				"the Chinese remainder solution realizes the prescribed digits",
				SplitConj(
					Case(
						"it is an integral batch",
						By(solved)),
					Case(
						"every local difference lies in the prescribed level",
						Derive(func(b *Argument) {
							P := b.FixAs[Set[Complex]]("P")
							active := b.Assume()
							b.Show(
								"the difference is a batch vector with the required order bounds",
								Simp(Fwd(BatchDigitIdealDef)),
								BySets(
									host,
									active,
									solved,
									vectors.At(P),
									At(batches, E, N, u, b.TermAs[Fun[Nat, Complex]]("v(P)"))))
						}))))
		})
		translate := ctx.Lemma(Statement{
			Binders: "∀E:field_ops(complex). " +
				"∀N:num. " +
				"∀S:set(set(complex)). " +
				"∀κ:(set(complex) → num). " +
				"∀v:(set(complex) → num → complex). " +
				"∀u z:(num → complex).",
			Hypotheses: []string{
				"nf_host(E)",
				"∀P:set(complex). P ∈ S ⇒ nf_prime(E, P)",
				"«matches»(u)",
				"«diff»(z, u) ∈ digit_lattice(E, N, κ)",
			},
			Conclusion: "«matches»(z)",
		}, func(
			a *Argument,
			E *Expr[FieldOps[Complex]],
			N *Expr[Nat],
			S *Expr[Set[Set[Complex]]],
			κ *Arrow[Set[Complex], Nat],
			v *Arrow2[Set[Complex], Nat, Complex],
			u, z *Arrow[Nat, Complex],
			host, primes, solution, shift Fact,
		) {
			base := a.Conjuncts(
				solution,
				"the base vector is integral",
				"the base vector has the prescribed digits")
			recover := a.Have(
				"recover z by translation",
				"«sum»(«diff»(z, u), u) = z",
				Funext(),
				StripQuant(),
				ByArith())
			delta := a.TermAs[Fun[Nat, Complex]]("«diff»(z, u)")
			a.Show(
				"translation by a lattice vector preserves the solution",
				SplitConj(
					Case(
						"the translate is integral",
						Derive(func(b *Argument) {
							lattice := b.Unfolded(shift, DigitLatticeDef)
							b.Show(
								"both summands are batch vectors",
								By(host, recover, base[0], lattice, At(batches, E, N, delta, u)))
						})),
					Case(
						"the translate agrees with every local prescription",
						Derive(func(b *Argument) {
							P := b.FixAs[Set[Complex]]("P")
							active := b.Assume()
							local := b.Have(
								"the lattice vector vanishes to the required precision",
								"«diff»(z, u) ∈ «I»(P)",
								Simp(Fwd(BatchDigitIdealDef)),
								BySets(active, shift, primes.At(P), DigitLatticeDef.At(E, N, κ)))
							add := b.Have(
								"the new discrepancy is the sum of the shift and the old discrepancy",
								"«sum»(«diff»(z, u), «diff»(u, v(P))) = «diff»(z, v(P))",
								Funext(),
								StripQuant(),
								ByArith())
							b.Show(
								"the sum stays in the same level",
								By(
									host,
									add,
									active,
									local,
									base[1].At(P),
									BatchDigitIdealAdditive.At(
										E,
										P,
										N,
										κ.Apply(P),
										delta,
										b.TermAs[Fun[Nat, Complex]]("«diff»(u, v(P))"))))
						}))))
		})
		agreement := ctx.Lemma(Statement{
			Binders: "∀E:field_ops(complex). " +
				"∀N:num. " +
				"∀S:set(set(complex)). " +
				"∀κ:(set(complex) → num). " +
				"∀v:(set(complex) → num → complex). " +
				"∀u z:(num → complex).",
			Hypotheses: []string{
				"nf_host(E)",
				"∀P:set(complex). nf_prime(E, P) ∧ P ∉ S ⇒ κ(P) = 0",
				"«matches»(u)",
				"«matches»(z)",
			},
			Conclusion: "«diff»(u, z) ∈ digit_lattice(E, N, κ)",
		}, func(
			a *Argument,
			E *Expr[FieldOps[Complex]],
			N *Expr[Nat],
			S *Expr[Set[Set[Complex]]],
			κ *Arrow[Set[Complex], Nat],
			v *Arrow2[Set[Complex], Nat, Complex],
			u, z *Arrow[Nat, Complex],
			host, outside, first, second Fact,
		) {
			left := a.Conjuncts(
				first,
				"u is integral",
				"u has the required digits")
			right := a.Conjuncts(
				second,
				"z is integral",
				"z has the required digits")
			local := a.Have(
				"the two solutions agree on the support",
				"∀P:set(complex). P ∈ S ⇒ «diff»(u, z) ∈ «I»(P)",
				Derive(func(b *Argument) {
					P := b.FixAs[Set[Complex]]("P")
					active := b.Assume()
					cancel := b.Have(
						"the prescribed vector cancels",
						"«diff»(«diff»(u, v(P)), «diff»(z, v(P))) = «diff»(u, z)",
						Funext(),
						StripQuant(),
						ByArith())
					b.Show(
						"subtract the two local discrepancies",
						By(
							host,
							cancel,
							active,
							left[1].At(P),
							right[1].At(P),
							BatchDigitIdealAdditive.At(
								E,
								P,
								N,
								κ.Apply(P),
								b.TermAs[Fun[Nat, Complex]]("«diff»(u, v(P))"),
								b.TermAs[Fun[Nat, Complex]]("«diff»(z, v(P))"))))
				}))
			a.Show(
				"the integral difference therefore belongs to the lattice",
				By(
					host,
					local,
					outside,
					left[0],
					right[0],
					At(batches, E, N, u, z),
					At(supported, E, N, S, κ, a.TermAs[Fun[Nat, Complex]]("«diff»(u, z)"))))
		})
		return ctx.Theorem(headline, func(
			a *Argument,
			E *Expr[FieldOps[Complex]],
			N *Expr[Nat],
			S *Expr[Set[Set[Complex]]],
			κ *Arrow[Set[Complex], Nat],
			v *Arrow2[Set[Complex], Nat, Complex],
			host, finite, primes, vectors, outside Fact,
		) {
			a.Show(
				"the solution set is a single coset",
				SplitConj(
					Case(
						"there exists a solution",
						By(finite, host, primes, vectors, At(solution, E, N, S, κ, v))),
					Case(
						"any solution can serve as the representative",
						Derive(func(b *Argument) {
							u := b.FixAs[Fun[Nat, Complex]]("u")
							z := b.FixAs[Fun[Nat, Complex]]("z")
							base := b.Assume()
							b.Iff()
							b.Forward(
								"a lattice shift preserves the digits",
								func(c *Argument, shift Fact) {
									c.Show(
										"the translate is a solution",
										By(host, primes, shift, base, At(translate, E, N, S, κ, v, u, z)))
								})
							b.Backward(
								"solutions differ by a lattice vector",
								func(c *Argument, other Fact) {
									c.Show(
										"the local differences vanish to the prescribed precision",
										By(host, outside, base, other, At(agreement, E, N, S, κ, v, z, u)))
								})
						}))))
		})
	}),
})}

// RawLeafRepresentatives — at a leaf of a raw packet, any prescription
// of local digits has exactly one letter whose transformed decoding is an
// integral batch with those digits. The raw alphabet meets the resulting
// lattice class once and the decoder is injective on the leaf.
var RawLeafRepresentatives = rawLeafRepresentativesThm{family.Add(registry.ProofEntry{
	Name: "RawLeafRepresentatives",
	Key:  "prop_7e2aced8929c9204",
	Build: family.Theorem(Statement{
		Binders: "∀E:field_ops(complex). " +
			"∀x:real. " +
			"∀G p d H:num. " +
			"∀μ:(num → num → num → complex). " +
			"∀B:tree_packet. " +
			"∀l:num. " +
			"∀S:set(set(complex)). " +
			"∀v:(set(complex) → num → complex).",
		Hypotheses: []string{
			"nf_host(E)",
			"tree_packet_on(E, x, G, B)",
			"packet_raw(E, x, G, p, d, H, μ, B)",
			"l ≤ window_far_leaves(x)",
			"finite(S)",
			"∀P:set(complex). P ∈ S ⇒ nf_prime(E, P)",
			"∀P:set(complex). nf_prime(E, P) ∧ P ∉ S ⇒ «L»(P) = 0",
			"∀P:set(complex). P ∈ S ⇒ v(P) ∈ «vectors»",
		},
		Conclusion: "∃!a:num. a ∈ B.letters(l) ∧ «fits»(«rep»(a))",
		Abbrev: Abbrev{
			{Name: "digits", Text: "raw_digits(E, G, p, d, H)"},
			{Name: "L", Text: "λP:set(complex). div(«digits»(P), COND(l = 0, 2, 2 * window_far_leaves(x)))"},
			{Name: "vectors", Text: "batch_vectors(E, calibration_batch(G))"},
			{Name: "lattice", Text: "digit_lattice(E, calibration_batch(G), «L»)"},
			{Name: "diff", Text: "λu v:(num → complex). λi:num. u(i) - v(i)"},
			{Name: "fits", Text: "λw:(num → complex). " +
				"    w ∈ «vectors» ∧ " +
				"    (∀P:set(complex). " +
				"        P ∈ S ⇒ «diff»(w, v(P)) ∈ batch_digit_ideal(E, P, calibration_batch(G), «L»(P)))"},
			{Name: "transform", Text: "batch_apply(calibration_batch(G), μ(l))"},
			{Name: "rep", Text: "λa:num. «transform»(B.decode(l, a))"},
			{Name: "alphabet", Text: "image(B.decode(l), B.letters(l))"},
		},
	}, func(
		a *Argument,
		E *Expr[FieldOps[Complex]],
		x *Expr[Real],
		G, p, d, H *Expr[Nat],
		μ *Expr[Fun3[Nat, Nat, Nat, Complex]],
		B *Expr[TreePacket],
		l *Expr[Nat],
		S *Expr[Set[Set[Complex]]],
		v *Arrow2[Set[Complex], Nat, Complex],
		host, packet, raw, leaf, finite, primes, support, vectors Fact,
	) {
		N := a.TermAs[Nat]("calibration_batch(G)")
		precision := a.TermAs[Fun[Set[Complex], Nat]]("«L»")
		class := a.Conjuncts(
			GroupPremises(finite, host, primes, vectors, support, BatchDigitClasses.At(E, N, S, precision, v)),
			"the local digits admit a simultaneous solution",
			"all solutions form one lattice class")
		u, solution := a.UnpackAs[Fun[Nat, Complex]](class[0], "u")
		alphabet := a.Have(
			"the decoded letters form a raw alphabet at this leaf",
			"raw_alphabet(E, x, G, p, d, H, μ(l), l, «alphabet»)",
			By(leaf, raw, PacketRawDef.At(E, x, G, p, d, H, μ, B)))
		representatives := RawAlphabetDef.At(
			E,
			x,
			G,
			p,
			d,
			H,
			a.TermAs[Fun2[Nat, Nat, Complex]]("μ(l)"),
			l,
			a.TermAs[Set[Fun[Nat, Complex]]]("«alphabet»"))
		w, chosen := a.ObtainAs[Fun[Nat, Complex]](
			"choose the alphabet vector representing the solution",
			"∃w:(num → complex). w ∈ «alphabet» ∧ «diff»(«transform»(w), u) ∈ «lattice»",
			By(solution, alphabet, representatives))
		decode := a.TermAs[Fun2[Nat, Nat, Complex]]("B.decode(l)")
		letters := a.TermAs[Set[Nat]]("B.letters(l)")
		letter, preimage := a.ObtainAs[Nat](
			"choose a letter decoding to that vector",
			"∃a:num. w = B.decode(l, a) ∧ a ∈ B.letters(l)",
			By(chosen, set_basic.InImage.At(decode, letters, w)))
		source := a.Conjuncts(
			preimage,
			"the letter decodes to w",
			"it belongs to the leaf")
		fits := a.Have(
			"the transformed decoding meets every local prescription",
			"«fits»(«rep»(a))",
			source[0].RwRev(),
			By(solution, chosen, class[1].At(u, a.TermAs[Fun[Nat, Complex]]("«transform»(w)"))))
		a.Take(letter)
		a.Show(
			"the letter is uniquely determined by the digits",
			SplitConj(
				Case(
					"the chosen letter realizes the data",
					By(source[1], fits)),
				Case(
					"another realization gives the same letter",
					Derive(func(b *Argument) {
						other := b.FixAs[Nat]("b")
						candidate := b.Assume()
						congruent := b.Have(
							"the two transformed decodings represent the same class",
							"«diff»(«rep»(b), «rep»(a)) ∈ «lattice»",
							By(
								fits,
								candidate,
								class[1].At(b.TermAs[Fun[Nat, Complex]]("«rep»(a)"), b.TermAs[Fun[Nat, Complex]]("«rep»(b)"))))
						equal := b.Have(
							"the raw alphabet contains only one vector in this class",
							"B.decode(l, b) = B.decode(l, a)",
							By(
								congruent,
								source[1],
								candidate,
								alphabet,
								set_image.FunInImage.At(decode, letters, letter),
								set_image.FunInImage.At(decode, letters, other),
								representatives))
						leaves := b.Conjuncts(
							b.Unfolded(packet, TreePacketOnDef),
							"leaf alphabets and decoding",
							"marker data")
						otherLetter := b.Conjuncts(
							candidate,
							"the second letter is in the leaf",
							"its image is integral",
							"its digits agree")
						b.Show(
							"the decoder is injective on this leaf",
							By(leaf, equal, source[1], otherLetter[0], leaves[0].At(l)))
					}))))
	}),
})}
