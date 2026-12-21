// extensions.go — an extension F ⊆ E of hosts: F is a subfield of E carrying the
// restricted ring, its integers are a subring of those of E and include into
// them as rings, and a prime W of E over a prime P of F contracts to P.

package relative_primes

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/integral_closure"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_places/number_field_places"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/characteristic_zero"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_ideal"
	"github.com/euc-ai/xugo/library/registry"
)

// ExtensionSubfield — in an extension of hosts F ⊆ E, F is a subfield of E, the
// field E restricted to F, with the restricted ring and the same integer image,
// which F therefore holds, and the integers of F are a subring of E inside the
// integers of E.
var ExtensionSubfield = extensionSubfieldThm{family.Add(registry.ProofEntry{
	Name: "ExtensionSubfield",
	Key:  "prop_b9361c8123ff3eee",
	Build: family.Theorem(Statement{
		Binders: "∀F E:field_ops(complex).",
		Hypotheses: []string{
			"nf_extension(F, E)",
		},
		Conclusion: "nf_host(F) ∧ " +
			"nf_host(E) ∧ " +
			"F.carrier ⊆ E.carrier ∧ " +
			"F = restrict_field(E, F.carrier) ∧ " +
			"field_ring(F) = restrict_ring(field_ring(E), F.carrier) ∧ " +
			"subfield(E, F.carrier) ∧ " +
			"integer_image(field_ring(F)) = integer_image(field_ring(E)) ∧ " +
			"integer_image(field_ring(E)) ⊆ F.carrier ∧ " +
			"nf_integers(F).carrier ⊆ nf_integers(E).carrier ∧ " +
			"subring(field_ring(E), nf_integers(F).carrier)",
	}, func(a *Argument, F, E *Expr[FieldOps[Complex]], extension Fact) {
		carrierF := a.TermAs[Set[Complex]]("F.carrier")
		carrierE := a.TermAs[Set[Complex]]("E.carrier")
		ringE := a.TermAs[module_record.RingOps[Complex]]("field_ring(E)")
		hosts := a.Have(
			"F and E are hosts, F inside E",
			"nf_host(F) ∧ nf_host(E) ∧ F.carrier ⊆ E.carrier",
			By(extension, number_field_places.NfExtensionDef.At(F, E)))
		restrictions := a.Have(
			"F and E are ℂ restricted to their carriers",
			"F = restrict_field(complex_field_ops, F.carrier) ∧ "+
				"E = restrict_field(complex_field_ops, E.carrier)",
			By(hosts, number_field_places.HostRestriction.At(F), number_field_places.HostRestriction.At(E)))
		inside := a.Have(
			"so F is E restricted to F",
			"F = restrict_field(E, F.carrier)",
			By(
				Normalized,
				restrictions,
				field.RestrictFieldTwice.At(a.TermAs[FieldOps[Complex]]("complex_field_ops"), carrierE, carrierF)))
		ringF := a.Have(
			"and the ring of F is the ring of E restricted to F",
			"field_ring(F) = restrict_ring(field_ring(E), F.carrier)",
			By(Normalized, inside, field.RestrictFieldRing.At(E, carrierF)))
		integersF := a.Have(
			"F and E are fields, and the integers of F a subring of F",
			"field_on(F) ∧ "+
				"field_on(E) ∧ "+
				"subring(field_ring(F), nf_integers(F).carrier) ∧ "+
				"nf_integers(F) = restrict_ring(field_ring(F), nf_integers(F).carrier)",
			By(hosts, number_field_places.IntegersSubring.At(F), number_field_places.IntegersSubring.At(E)))
		subfield := a.Have(
			"so F is a subfield of E",
			"subfield(E, F.carrier)",
			By(Normalized, inside, hosts, integersF, field.SubfieldFieldOn.At(E, carrierF)))
		integerImage := a.Have(
			"F and E have the same image of ℤ",
			"integer_image(field_ring(F)) = integer_image(field_ring(E))",
			By(Normalized, ringF, characteristic_zero.IntegerImageRestriction.At(ringE, carrierF)))
		rationalIntegers := a.Have(
			"so the same ring of rational integers",
			"restrict_ring(field_ring(F), integer_image(field_ring(F))) = "+
				"restrict_ring(field_ring(E), integer_image(field_ring(E)))",
			By(
				Normalized,
				ringF,
				integerImage,
				module_record.RestrictRingTwice.At(
					ringE, carrierF, a.TermAs[Set[Complex]]("integer_image(field_ring(E))"))))
		carriers := a.Have(
			"the field rings of F and E are carried by F and E",
			"field_ring(F).carrier = F.carrier ∧ field_ring(E).carrier = E.carrier",
			By(
				hosts,
				number_field_places.HostRingOperations.At(F),
				number_field_places.HostRingOperations.At(E)))
		integral := a.Have(
			"an algebraic integer of F is integral over the same rational integers in E",
			"nf_integers(F).carrier ⊆ nf_integers(E).carrier",
			BySets(
				hosts,
				rationalIntegers,
				integral_closure.RingOfIntegersDef.At(a.TermAs[module_record.RingOps[Complex]]("field_ring(F)")),
				integral_closure.RingOfIntegersDef.At(ringE)))
		subring := a.Have(
			"a subring of the ring of F is one of E",
			"subring(field_ring(E), nf_integers(F).carrier)",
			By(
				Normalized,
				integersF,
				carriers,
				ringF,
				hosts,
				comm_ring.SubringOfRestrict.At(ringE, carrierF, a.TermAs[Set[Complex]]("nf_integers(F).carrier"))))
		holdsIntegers := a.Have(
			"so F holds the rational integers of E",
			"integer_image(field_ring(E)) ⊆ F.carrier",
			BySets(
				hosts,
				integerImage,
				number_field_places.IntegersSubring.At(F),
				number_field_places.HostRingOperations.At(F),
				integral_closure.IntegralClosureSubring.At(F)))
		a.Show(
			"F is a subfield of E with its integers inside those of E",
			By(hosts, inside, ringF, subfield, integerImage, holdsIntegers, integral, subring))
	}),
})}

// IntegersInclusion — in an extension of hosts F ⊆ E, the integers of F are the
// ring of E restricted to them, they include into the integers of E as a ring
// homomorphism, and the two integer rings multiply alike.
var IntegersInclusion = integersInclusionThm{family.Add(registry.ProofEntry{
	Name: "IntegersInclusion",
	Key:  "prop_a78834ebfcea5902",
	Build: family.Theorem(Statement{
		Binders: "∀F E:field_ops(complex).",
		Hypotheses: []string{
			"nf_extension(F, E)",
		},
		Conclusion: "nf_integers(F) = restrict_ring(field_ring(E), nf_integers(F).carrier) ∧ " +
			"ring_homomorphism(nf_integers(F), nf_integers(E), λz:complex. z) ∧ " +
			"nf_integers(F).mul = nf_integers(E).mul",
	}, func(a *Argument, F, E *Expr[FieldOps[Complex]], extension Fact) {
		ringE := a.TermAs[module_record.RingOps[Complex]]("field_ring(E)")
		integersE := a.TermAs[module_record.RingOps[Complex]]("nf_integers(E)")
		carrierF := a.TermAs[Set[Complex]]("F.carrier")
		integralF := a.TermAs[Set[Complex]]("nf_integers(F).carrier")
		integralE := a.TermAs[Set[Complex]]("nf_integers(E).carrier")
		subfield := GroupPremises(extension, ExtensionSubfield.At(F, E))
		structure := a.Have(
			"each integer ring is its field ring restricted to "+
				"it, and the integers of E form a commutative ring",
			"nf_integers(F) = restrict_ring(field_ring(F), nf_integers(F).carrier) ∧ "+
				"nf_integers(E) = restrict_ring(field_ring(E), nf_integers(E).carrier) ∧ "+
				"subring(field_ring(E), nf_integers(E).carrier) ∧ "+
				"comm_ring_on(nf_integers(E))",
			By(
				subfield,
				number_field_places.IntegersSubring.At(F),
				number_field_places.IntegersSubring.At(E),
				number_field_places.IntegersCommRing.At(E)))
		restricted := a.Have(
			"so the integers of F are the ring of E restricted to them",
			"nf_integers(F) = restrict_ring(field_ring(E), nf_integers(F).carrier)",
			By(Normalized, structure, subfield, module_record.RestrictRingTwice.At(ringE, carrierF, integralF)))
		subring := a.Have(
			"they form a subring of the integers of E",
			"subring(nf_integers(E), nf_integers(F).carrier)",
			By(Normalized, structure, subfield, comm_ring.SubringRestrict.At(ringE, integralF, integralE)))
		restrictedE := a.Have(
			"and are the integers of E restricted to them",
			"nf_integers(F) = restrict_ring(nf_integers(E), nf_integers(F).carrier)",
			By(
				Normalized,
				restricted,
				structure,
				module_record.RestrictRingTwice.At(ringE, integralE, integralF)))
		inclusion := a.Have(
			"so the inclusion of a subring is a ring homomorphism",
			"ring_homomorphism(nf_integers(F), nf_integers(E), λz:complex. z)",
			By(
				Normalized,
				restrictedE,
				subring,
				structure,
				ring_homomorphism.SubringInclusionHom.At(integersE, integralF)))
		a.Show(
			"both integer rings multiply as ℂ does",
			By(
				Normalized,
				restricted,
				inclusion,
				subfield,
				number_field_places.IntegerRingProjections.At(F),
				number_field_places.IntegerRingProjections.At(E),
				number_field_places.HostOperations.At(F),
				number_field_places.HostOperations.At(E)))
	}),
})}

// PrimeAboveContraction — a prime W of E above a nonzero prime P of F is a prime
// containing P whose contraction to the integers of F is P.
var PrimeAboveContraction = primeAboveContractionThm{family.Add(registry.ProofEntry{
	Name: "PrimeAboveContraction",
	Key:  "prop_56fa7888a8ee0b65",
	Build: family.Theorem(Statement{
		Binders: "∀F E:field_ops(complex). ∀P W:set(complex).",
		Hypotheses: []string{
			"nf_extension(F, E)",
			"nf_prime(F, P)",
			"W ∈ nf_fibre(F, E, P)",
		},
		Conclusion: "nf_prime(E, W) ∧ P ⊆ W ∧ nf_integers(F).carrier ∩ W = P",
	}, func(
		a *Argument,
		F, E *Expr[FieldOps[Complex]],
		P, W *Expr[Set[Complex]],
		extension, prime, above Fact,
	) {
		integersF := a.TermAs[module_record.RingOps[Complex]]("nf_integers(F)")
		integersE := a.TermAs[module_record.RingOps[Complex]]("nf_integers(E)")
		contraction := a.TermAs[Set[Complex]]("nf_integers(F).carrier ∩ W")
		hosts := a.Have(
			"F and E are hosts",
			"nf_host(F) ∧ nf_host(E)",
			By(extension, number_field_places.NfExtensionDef.At(F, E)))
		primeW := a.Have(
			"W is a prime of E containing P",
			"nf_prime(E, W) ∧ P ⊆ W",
			BySets(above, number_field_places.NfFibreDef.At(F, E, P)))
		maximalP := GroupPremises(hosts, prime, number_field_places.NonzeroPrimeIdeal.At(F, P))
		primeIdealW := a.Have(
			"W is a prime ideal of the integers of E",
			"prime_ideal(nf_integers(E), W)",
			By(hosts, primeW, number_field_places.NonzeroPrimeIdeal.At(E, W)))
		rings := a.Have(
			"both integer rings are commutative",
			"comm_ring_on(nf_integers(F)) ∧ comm_ring_on(nf_integers(E))",
			By(hosts, number_field_places.IntegersCommRing.At(F), number_field_places.IntegersCommRing.At(E)))
		preimage := a.Have(
			"the preimage of W under the inclusion is 𝒪_F ∩ W",
			"preimage_on(nf_integers(F).carrier, λz:complex. z, W) = nf_integers(F).carrier ∩ W",
			BySets())
		primeContraction := a.Have(
			"so 𝒪_F ∩ W is a prime ideal of 𝒪_F",
			"prime_ideal(nf_integers(F), nf_integers(F).carrier ∩ W)",
			By(
				Normalized,
				rings,
				primeIdealW,
				preimage,
				extension,
				IntegersInclusion.At(F, E),
				ring_homomorphism.PreimagePrime.At(
					integersF, integersE, a.TermAs[Fun[Complex, Complex]]("λz:complex. z"), W)))
		contains := a.Have(
			"and it contains P",
			"P ⊆ nf_integers(F).carrier ∩ W",
			BySets(primeW, maximalP))
		a.Show(
			"the maximal P lies in the proper ideal 𝒪_F ∩ W, so equals it",
			By(
				primeW,
				primeContraction,
				contains,
				maximalP,
				ring_ideal.MaximalIdealMaximal.At(integersF, P, contraction),
				ring_ideal.PrimeIdealProper.At(integersF, contraction),
				ring_ideal.PrimeIdealIdeal.At(integersF, contraction)))
	}),
})}
