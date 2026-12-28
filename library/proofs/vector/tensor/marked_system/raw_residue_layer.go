package marked_system

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_places/number_field_places"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_ideal"
	"github.com/euc-ai/xugo/library/registry"
)

// BatchDigitLayerRepresentatives — at j = tN + s every vector of level j
// agrees modulo level j + 1 with a single coefficient cδᵗ in degree s.
// Advancing the cut raises the required prime power only in that degree.
var BatchDigitLayerRepresentatives = batchDigitLayerRepresentativesThm{family.Add(registry.ProofEntry{
	Name: "BatchDigitLayerRepresentatives",
	Key:  "prop_848482d3411fc7f8",
	Build: family.Sections(Statement{
		Binders: "∀E:field_ops(complex). ∀P:set(complex). ∀N t s j:num. ∀δ:complex. ∀v:(num → complex).",
		Hypotheses: []string{
			"nf_host(E)",
			"nf_prime(E, P)",
			"s < N",
			"j = t * N + s",
			"δ ∈ nf_integers(E).carrier",
			"δ ≠ &0",
			"nf_order(E, P, δ) = 1",
			"v ∈ batch_digit_ideal(E, P, N, j)",
		},
		Conclusion: "∃c:complex. " +
			"    c ∈ nf_integers(E).carrier ∧ «remainder»(c) ∈ batch_digit_ideal(E, P, N, j + 1)",
		Abbrev: Abbrev{
			{Name: "power", Text: "λk:num. ideal_pow(nf_integers(E), P, k)"},
			{Name: "required", Text: "λi:num. COND(i ≤ s, t + 1, t)"},
			{Name: "weight", Text: "λk i:num. λx:complex. " +
				"    x = &0 ∨ &k ≤ &N * real_of_int(nf_order(E, P, x)) + &i"},
			{Name: "shiftPower", Text: "monoid_pow(complex_mul, &1, δ, t)"},
			{Name: "remainder", Text: "λc:complex. λi:num. v(i) - COND(i = s, c * «shiftPower», &0)"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		nextLevel := ctx.Lemma(Statement{
			Binders: "∀E:field_ops(complex). ∀P:set(complex). ∀N t s i j:num. ∀x:complex.",
			Hypotheses: []string{
				"nf_host(E)",
				"nf_prime(E, P)",
				"s < N",
				"i < N",
				"j = t * N + s",
				"x ∈ nf_integers(E).carrier",
			},
			Conclusion: "«weight»(j + 1, i, x) ⇔ x ∈ «power»(«required»(i))",
		}, func(
			a *Argument,
			E *Expr[FieldOps[Complex]],
			P *Expr[Set[Complex]],
			N, t, s, i, j *Expr[Nat],
			x *Expr[Complex],
			host, prime, slot, index, position, integral Fact,
		) {
			next := a.TermAs[Nat]("j + 1")
			a.Cases(a.TermAs[Bool]("s + 1 < N"))
			a.When(
				"The next cut stays in the same block",
				func(b *Argument, inside Fact) {
					division := b.Have(
						"The initial segment now includes the slot s",
						"j + 1 = t * N + (s + 1) ∧ (i < s + 1 ⇔ i ≤ s)",
						ByArith(position))
					b.Show(
						"The exponent is t + 1 precisely through degree s",
						By(
							host,
							prime,
							index,
							inside,
							integral,
							division,
							number_field_places.OrderThresholdPrimePower.At(E, P, N, t, b.TermAs[Nat]("s + 1"), i, next, x)))
				})
			a.Otherwise(
				"The next cut starts a new block",
				func(b *Argument, end Fact) {
					division := b.Have(
						"The last slot completes the block and leaves an empty initial segment",
						"j + 1 = (t + 1) * N + 0 ∧ 0 < N ∧ i ≤ s ∧ ¬(i < 0)",
						ByArith(end, index, slot, position))
					b.Show(
						"Every degree now needs exponent t + 1",
						By(
							host,
							prime,
							index,
							integral,
							division,
							number_field_places.OrderThresholdPrimePower.At(
								E, P, N, b.TermAs[Nat]("t + 1"), b.Ctx().Nat(0), i, next, x)))
				})
		})
		return ctx.Theorem(headline, func(
			a *Argument,
			E *Expr[FieldOps[Complex]],
			P *Expr[Set[Complex]],
			N, t, s, j *Expr[Nat],
			δ *Expr[Complex],
			v *Arrow[Nat, Complex],
			host, prime, slot, position, shiftIn, shiftNonzero, shiftOrder, member Fact,
		) {
			vector := a.Unfolded(member, BatchDigitIdealDef)
			integers := a.Have(
				"The integers of E form a ring",
				"comm_ring_on(nf_integers(E))",
				By(host, number_field_places.IntegersCommRing))
			power := a.TermAs[Complex]("«shiftPower»")
			integral := a.Have(
				"The t-th power of the shift is integral",
				"«shiftPower» ∈ nf_integers(E).carrier",
				By(
					Normalized,
					host,
					shiftIn,
					number_field_places.HostComplexArithmetic.At(E),
					At(comm_monoid.PowIn.Read(comm_ring.MulMonoidOn.Read(integers)), δ, t)))
			inField := a.Have(
				"The shift lies in E",
				"δ ∈ E.carrier",
				BySets(host, shiftIn, number_field_places.HostRingOperations.At(E)))
			exact := a.Have(
				"Raising the shift to the t-th power gives exact order t",
				"«shiftPower» ≠ &0 ∧ nf_order(E, P, «shiftPower») = int_of_num(t)",
				ByArith(
					host,
					shiftNonzero,
					shiftOrder,
					inField,
					number_field_places.HostOperations.At(E),
					number_field_places.OrderPower.At(E, P, δ, t)))
			original := a.Have(
				"Read the level j bound on each integral coefficient",
				"∀i:num. i < N ⇒ v(i) ∈ nf_integers(E).carrier ∧ «weight»(j, i, v(i))",
				BySets(vector, BatchVectorsDef.At(E, N)))
			atSlot := a.Have(
				"The coefficient in degree s lies in the t-th prime power",
				"v(s) ∈ «power»(t)",
				Derive(func(b *Argument) {
					atCut := b.Have(
						"The slot s is the first degree outside the initial segment",
						"¬(s < s)",
						ByArith())
					b.Show(
						"Use the exponent for a degree at the cut",
						By(
							host,
							prime,
							slot,
							position,
							original.At(s),
							atCut,
							number_field_places.OrderThresholdPrimePower.At(E, P, N, t, s, s, j, v.Apply(s))))
				}))
			c, residue := a.ObtainAs[Complex](
				"Choose the residue coefficient of v(s) relative to the shift power",
				"∃c:complex. c ∈ nf_integers(E).carrier ∧ v(s) - «shiftPower» * c ∈ «power»(t + 1)",
				ByArith(
					host,
					prime,
					atSlot,
					integral,
					exact,
					number_field_places.PrimePowerLayerRepresentatives.At(E, P, t, power, v.Apply(s))))
			atShift := a.Have(
				"Commutativity identifies the remainder in degree s",
				"«remainder»(c, s) = v(s) - «shiftPower» * c",
				ByArith())
			unchanged := a.Have(
				"The other degrees are unchanged",
				"∀i:num. i ≠ s ⇒ «remainder»(c, i) = v(i)",
				Derive(func(b *Argument) {
					b.FixAs[Nat]("i")
					b.Show(
						"The subtracted term vanishes",
						ByArith(b.Assume()))
				}))
			powers := a.Have(
				"Each coefficient of the remainder meets its new prime power requirement",
				"∀i:num. i < N ⇒ «remainder»(c, i) ∈ «power»(«required»(i))",
				Derive(func(b *Argument) {
					i := b.FixAs[Nat]("i")
					index := b.Assume()
					b.Cases(b.TermAs[Bool]("i = s"))
					b.When(
						"At the chosen slot",
						func(d *Argument, same Fact) {
							included := d.Have(
								"The new initial segment includes this degree",
								"i ≤ s",
								ByArith(same))
							d.Show(
								"The chosen residue accounts for the extra power",
								By(included, atShift, same, residue))
						})
					b.Otherwise(
						"Away from the chosen slot",
						func(d *Argument, different Fact) {
							sameSide := d.Have(
								"The old and new cuts put this degree on the same side",
								"i < s ⇔ i ≤ s",
								ByArith(different))
							d.Show(
								"Keep the old prime power bound",
								By(
									host,
									prime,
									different,
									unchanged.At(i),
									original.At(i),
									index,
									slot,
									sameSide,
									position,
									number_field_places.OrderThresholdPrimePower.At(E, P, N, t, s, i, j, v.Apply(i))))
						})
				}))
			coefficients := a.Have(
				"Every prime power is an integral ideal",
				"∀i:num. i < N ⇒ «remainder»(c, i) ∈ nf_integers(E).carrier",
				Derive(func(b *Argument) {
					i := b.FixAs[Nat]("i")
					b.Show(
						"Membership in that ideal implies integrality",
						BySets(
							host,
							prime,
							powers.At(i),
							b.Assume(),
							number_field_places.PrimePowerExponents.At(E, P, b.TermAs[Nat]("«required»(i)")),
							ring_ideal.IdealSubset.At(
								b.TermAs[RingOps[Complex]]("nf_integers(E)"),
								b.TermAs[Set[Complex]]("«power»(«required»(i))"))))
				}))
			tail := a.Have(
				"The remainder still vanishes beyond the batch",
				"∀i:num. N ≤ i ⇒ «remainder»(c, i) = &0",
				Derive(func(b *Argument) {
					i := b.FixAs[Nat]("i")
					outside := b.Assume()
					different := b.Have(
						"The chosen degree lies inside the batch",
						"i ≠ s",
						ByArith(slot, outside))
					b.Show(
						"The old coefficient is zero",
						BySets(different, unchanged.At(i), outside, vector, BatchVectorsDef.At(E, N)))
				}))
			weights := a.Have(
				"Translate the prime powers back to the next digit bound",
				"∀i:num. i < N ⇒ «weight»(j + 1, i, «remainder»(c, i))",
				Derive(func(b *Argument) {
					i := b.FixAs[Nat]("i")
					b.Show(
						"Apply the new cut at this degree",
						By(
							host,
							prime,
							coefficients.At(i),
							powers.At(i),
							b.Assume(),
							slot,
							position,
							At(nextLevel, E, P, N, t, s, i, j, b.TermAs[Complex]("«remainder»(c, i)"))))
				}))
			a.Show(
				"Subtracting the lift of c leaves a vector at level j + 1",
				Witness(c),
				Simp(Fwd(BatchDigitIdealDef)),
				BySets(coefficients, weights, tail, residue, BatchVectorsDef.At(E, N)))
		})
	}),
})}
