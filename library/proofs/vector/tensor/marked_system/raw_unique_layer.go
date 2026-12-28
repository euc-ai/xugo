package marked_system

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_places/number_field_places"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/registry"
)

// BatchDigitUniqueLayer — a complete residue system selects exactly one
// digit for a vector at level j. Changing the coefficient from c to d
// changes the remainder by the lift of c − d, which belongs to the
// next ideal precisely when c and d agree modulo P.
var BatchDigitUniqueLayer = batchDigitUniqueLayerThm{family.Add(registry.ProofEntry{
	Name: "BatchDigitUniqueLayer",
	Key:  "prop_35c19804cda67aa3",
	Build: family.Theorem(Statement{
		Binders: "∀E:field_ops(complex). " +
			"∀P:set(complex). " +
			"∀N t s j:num. " +
			"∀δ:complex. " +
			"∀v:(num → complex). " +
			"∀R:set(complex).",
		Hypotheses: []string{
			"nf_host(E)",
			"nf_prime(E, P)",
			"s < N",
			"j = t * N + s",
			"δ ∈ nf_integers(E).carrier",
			"δ ≠ &0",
			"nf_order(E, P, δ) = 1",
			"v ∈ batch_digit_ideal(E, P, N, j)",
			"∀c:complex. " +
				"    c ∈ nf_integers(E).carrier ⇒ ∃!d:complex. d ∈ R ∧ d ∈ nf_integers(E).carrier ∧ c - d ∈ P",
		},
		Conclusion: "∃!d:complex. d ∈ R ∧ d ∈ nf_integers(E).carrier ∧ «remainder»(d) ∈ «next»",
		Abbrev: Abbrev{
			{Name: "shiftPower", Text: "monoid_pow(complex_mul, &1, δ, t)"},
			{Name: "lift", Text: "λz:complex. λi:num. COND(i = s, z * «shiftPower», &0)"},
			{Name: "remainder", Text: "λz:complex. λi:num. v(i) - «lift»(z, i)"},
			{Name: "next", Text: "batch_digit_ideal(E, P, N, j + 1)"},
		},
	}, func(
		a *Argument,
		E *Expr[FieldOps[Complex]],
		P *Expr[Set[Complex]],
		N, t, s, j *Expr[Nat],
		δ *Expr[Complex],
		v *Arrow[Nat, Complex],
		R *Expr[Set[Complex]],
		host, prime, slot, position, integral, nonzero, order, level, residues Fact,
	) {
		c, representative := a.UnpackAs[Complex](
			GroupPremises(host, prime, slot, position, integral, nonzero, order, level,
				BatchDigitLayerRepresentatives.At(E, P, N, t, s, j, δ, v)), "c")
		criterion := a.Have(
			"An integral coefficient works exactly when it represents the residue of c",
			"∀d:complex. d ∈ nf_integers(E).carrier ⇒ («remainder»(d) ∈ «next» ⇔ c - d ∈ P)",
			Derive(func(b *Argument) {
				d := b.FixAs[Complex]("d")
				dIn := b.Assume()
				difference := b.Have(
					"The two coefficients have integral difference",
					"c - d ∈ nf_integers(E).carrier",
					By(
						Normalized,
						host,
						representative,
						dIn,
						number_field_places.HostComplexArithmetic.At(E),
						number_field_places.IntegersCommRing.At(E),
						comm_ring.SubIn.At(b.TermAs[module_record.RingOps[Complex]]("nf_integers(E)"), c, d)))
				kernel := b.Have(
					"The lift of the difference vanishes in this layer precisely for equal residues",
					"«lift»(c - d) ∈ «next» ⇔ c - d ∈ P",
					By(
						host,
						prime,
						slot,
						position,
						integral,
						nonzero,
						order,
						difference,
						BatchDigitLift.At(E, P, N, t, s, j, δ, b.TermAs[Complex]("c - d"))))
				change := b.Have(
					"Subtract the remainders to recover the lift, or add it back to change digits",
					"∀i:num. "+
						"    «remainder»(d, i) - «remainder»(c, i) = «lift»(c - d, i) ∧ "+
						"    «remainder»(c, i) + «lift»(c - d, i) = «remainder»(d, i)",
					Derive(func(a *Argument) {
						a.FixAs[Nat]("i")
						a.Cases(a.TermAs[Bool]("i = s"))
						a.When(
							"At the chosen degree the two coefficients share the factor δᵗ",
							func(b *Argument, here Fact) {
								b.Show(
									"Distribute the common factor",
									ByArith(here))
							})
						a.Otherwise(
							"At every other degree the lifts are zero",
							func(b *Argument, elsewhere Fact) {
								b.Show(
									"Both remainders retain the original entry",
									ByArith(elsewhere))
							})
					}))
				next := b.TermAs[Nat]("j + 1")
				original := b.TermAs[Fun[Nat, Complex]]("«remainder»(c)")
				candidate := b.TermAs[Fun[Nat, Complex]]("«remainder»(d)")
				adjustment := b.TermAs[Fun[Nat, Complex]]("«lift»(c - d)")
				b.Show(
					"Subtract the original remainder in one direction and add it in the other",
					By(
						host,
						representative,
						change,
						kernel,
						BatchDigitIdealAdditive.At(E, P, N, next, candidate, original),
						BatchDigitIdealAdditive.At(E, P, N, next, original, adjustment)))
			}))
		d, unique := a.UnpackAs[Complex](GroupPremises(representative, residues.At(c)), "d")
		a.Take(d)
		a.Show(
			"The unique representative of c modulo P is the unique digit",
			By(unique, criterion))
	}),
})}
