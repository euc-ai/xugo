// residue_representatives.go — the residue field at a nonzero prime read on
// the integers: a complete set of integral representatives of size N(P), and
// the residue field numbered by natural numbers with a reduction map that
// preserves sums and products and identifies precisely the integers congruent
// modulo P.

package number_field_places

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/quotient_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_transport"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/registry"
)

// ResidueRepresentatives — a nonzero prime P of a host admits a complete set
// of integral residue representatives of size N(P). Restrict the residue map
// to a finite subset on which it is injective and still hits the whole
// residue field.
var ResidueRepresentatives = residueRepresentativesThm{family.Add(registry.ProofEntry{
	Name: "ResidueRepresentatives",
	Key:  "prop_791a745b30b148b6",
	Build: family.Theorem(Statement{
		Binders: "∀E:field_ops(complex). ∀P:set(complex).",
		Hypotheses: []string{
			"nf_host(E)",
			"nf_prime(E, P)",
		},
		Conclusion: "∃R:set(complex). " +
			"    finite(R) ∧ " +
			"    R ⊆ nf_integers(E).carrier ∧ " +
			"    card(R) = number_ideal_norm(field_ring(E), P) ∧ " +
			"    (∀c:complex. " +
			"        c ∈ nf_integers(E).carrier ⇒ ∃!z:complex. z ∈ R ∧ z ∈ nf_integers(E).carrier ∧ c - z ∈ P)",
		Abbrev: Abbrev{
			{Name: "π", Text: "ideal_quotient_projection(nf_integers(E), P)"},
			{Name: "k", Text: "ideal_quotient_field(nf_integers(E), P)"},
			{Name: "residues", Text: "image(«π», nf_integers(E).carrier)"},
		},
	}, func(a *Argument, E *Expr[FieldOps[Complex]], P *Expr[Set[Complex]], host, prime Fact) {
		O := a.TermAs[module_record.RingOps[Complex]]("nf_integers(E)")
		integers := a.TermAs[Set[Complex]]("nf_integers(E).carrier")
		π := a.TermAs[Fun[Complex, Set[Complex]]]("«π»")
		ideal := a.Have(
			"P is an ideal of the ring of integers",
			"ring_ideal(nf_integers(E), P)",
			By(host, prime, NonzeroPrimeIdeal.At(E, P)))
		onto := a.Have(
			"The quotient map hits every residue class",
			"«residues» = «k».carrier",
			By(
				host,
				ideal,
				IntegersCommRing.At(E),
				quotient_ring.IdealQuotientProjection.At(O, P),
				quotient_ring.IdealQuotientFieldRing.At(O, P)))
		size := a.Have(
			"The norm counts the elements of the residue field",
			"finite(«residues») ∧ card(«residues») = number_ideal_norm(field_ring(E), P)",
			By(host, onto, prime, ResidueField.At(E, P)))
		R, transversal := a.ObtainAs[Set[Complex]](
			"Choose one preimage of each residue class",
			"∃R:set(complex). "+
				"    finite(R) ∧ R ⊆ nf_integers(E).carrier ∧ «residues» = image(«π», R) ∧ injective_on(R, «π»)",
			By(size, finite_set.FiniteImageEqInj.At(π, integers)))
		unique := a.Have(
			"Every integer is congruent to exactly one element of R",
			Statement{
				Binders:    "∀c:complex.",
				Hypotheses: []string{"c ∈ nf_integers(E).carrier"},
				Conclusion: "∃!z:complex. z ∈ R ∧ z ∈ nf_integers(E).carrier ∧ c - z ∈ P",
			},
			Derive(func(b *Argument) {
				c := b.FixAs[Complex]("c")
				cIn := b.Assume()
				criterion := b.Have(
					"Two integers have the same image exactly when their difference lies in P",
					"∀z:complex. z ∈ R ⇒ z ∈ nf_integers(E).carrier ∧ («π»(c) = «π»(z) ⇔ c - z ∈ P)",
					Derive(func(a *Argument) {
						z := a.FixAs[Complex]("z")
						inR := a.Assume()
						zIn := a.Have(
							"The chosen representatives are integral",
							"z ∈ nf_integers(E).carrier",
							BySets(inR, transversal))
						a.Show(
							"Compare the two additive cosets in the ring of integers",
							Simp(Fwd(quotient_ring.IdealQuotientProjectionDef)),
							By(
								host,
								ideal,
								cIn,
								zIn,
								HostComplexArithmetic.At(E),
								IntegersCommRing.At(E),
								quotient_ring.CosetEqIff.At(O, P, c, z)))
					}))
				covered := b.Have(
					"Restricting to R preserves the class of c",
					"«π»(c) ∈ image(«π», R)",
					By(cIn, transversal, set_image.FunInImage.At(π, integers, c)))
				d, same := b.ObtainAs[Complex](
					"Take the representative d of that class",
					"∃d:complex. «π»(c) = «π»(d) ∧ d ∈ R",
					By(covered, set_basic.InImage.At(π, R, b.TermAs[Set[Complex]]("«π»(c)"))))
				b.Take(d)
				b.Show(
					"Injectivity on R forces every representative of c to equal d",
					By(criterion, same, transversal, functions.InjectiveOnDef.At(R, π)))
			}))
		a.Take(R)
		a.Show(
			"The injective residue map counts R by its image",
			By(unique, size, transversal, cardinality.CardImageInj.At(π, R)))
	}),
})}

// ResidueFieldCoding — the residue field at a nonzero prime P numbered by
// natural numbers: transport the field operations along an injection of the
// finite quotient and compose it with the quotient map. The codes distinguish
// precisely the additive cosets of P.
var ResidueFieldCoding = residueFieldCodingThm{family.Add(registry.ProofEntry{
	Name: "ResidueFieldCoding",
	Key:  "prop_555e9c77b63951b1",
	Build: family.Theorem(Statement{
		Binders: "∀E:field_ops(complex). ∀P:set(complex).",
		Hypotheses: []string{
			"nf_host(E)",
			"nf_prime(E, P)",
		},
		Conclusion: "∃F:field_ops(num). ∃ρ:(complex → num). " +
			"    field_on(F) ∧ " +
			"    finite(F.carrier) ∧ " +
			"    card(F.carrier) = number_ideal_norm(field_ring(E), P) ∧ " +
			"    image(ρ, nf_integers(E).carrier) = F.carrier ∧ " +
			"    (∀c d:complex. " +
			"        c ∈ nf_integers(E).carrier ∧ d ∈ nf_integers(E).carrier ⇒ " +
			"        (ρ(c) = ρ(d) ⇔ c - d ∈ P) ∧ ρ(c + d) = F.add(ρ(c), ρ(d)) ∧ ρ(c * d) = F.mul(ρ(c), ρ(d)))",
		Abbrev: Abbrev{
			{Name: "π", Text: "ideal_quotient_projection(nf_integers(E), P)"},
			{Name: "k", Text: "ideal_quotient_field(nf_integers(E), P)"},
			{Name: "F", Text: "λj:(set(complex) → num). transport_field(j, «k»)"},
			{Name: "ρ", Text: "λj:(set(complex) → num). λx:complex. j(«π»(x))"},
		},
	}, func(a *Argument, E *Expr[FieldOps[Complex]], P *Expr[Set[Complex]], host, prime Fact) {
		k := a.TermAs[FieldOps[Set[Complex]]]("«k»")
		classes := a.TermAs[Set[Set[Complex]]]("«k».carrier")
		residue := a.Have(
			"The residue field has N(P) elements",
			"field_on(«k») ∧ finite(«k».carrier) ∧ card(«k».carrier) = number_ideal_norm(field_ring(E), P)",
			By(host, prime, ResidueField.At(E, P)))
		ι, injective := a.ObtainAs[Fun[Set[Complex], Nat]](
			"Assign distinct natural numbers to the residue classes",
			"∃ι:(set(complex) → num). injective_on(«k».carrier, ι)",
			By(residue, num_segment.FiniteNumberingFrom.At(classes, a.TermAs[Nat]("0"))))
		carrier := a.Have(
			"The transported field consists of the assigned numbers",
			"«F»(ι).carrier = image(ι, «k».carrier)",
			Simp(Fwd(ring_transport.TransportFieldDef)),
			Refl())

		O := a.TermAs[RingOps[Complex]]("nf_integers(E)")
		integers := a.TermAs[Set[Complex]]("nf_integers(E).carrier")
		π := a.TermAs[Fun[Complex, Set[Complex]]]("«π»")
		ideal := a.Have(
			"P is an ideal of the ring of integers",
			"ring_ideal(nf_integers(E), P)",
			By(host, prime, NonzeroPrimeIdeal.At(E, P)))
		projection := a.Have(
			"The quotient map is a surjective ring homomorphism",
			"ring_homomorphism(nf_integers(E), field_ring(«k»), «π») ∧ "+
				"image(«π», nf_integers(E).carrier) = «k».carrier",
			By(
				Normalized,
				host,
				ideal,
				IntegersCommRing.At(E),
				quotient_ring.IdealQuotientProjection.At(O, P),
				quotient_ring.IdealQuotientFieldRing.At(O, P)))
		kRing := a.TermAs[RingOps[Set[Complex]]]("field_ring(«k»)")
		codeRing := a.TermAs[RingOps[Nat]]("field_ring(«F»(ι))")
		reduction := a.Have(
			"Composing the quotient map with the coding gives a ring homomorphism",
			"ring_homomorphism(nf_integers(E), field_ring(«F»(ι)), «ρ»(ι))",
			By(
				injective,
				residue,
				projection,
				ring_transport.TransportFieldHomomorphism.At(ι, k),
				ring_homomorphism.RingHomCompose.At(O, kRing, codeRing, π, ι)))
		onto := a.Have(
			"Every code is attained by an integer",
			"image(«ρ»(ι), nf_integers(E).carrier) = «F»(ι).carrier",
			By(carrier, projection, functions.ComposeApply.At(ι, π), set_image.ImageCompose.At(ι, π, integers)))

		a.Take(a.TermAs[FieldOps[Nat]]("«F»(ι)"))
		a.Take(a.TermAs[Fun[Complex, Nat]]("«ρ»(ι)"))
		a.Do(SplitConj(
			Case(
				"Transport preserves the field structure and cardinality",
				By(
					carrier,
					onto,
					injective,
					residue,
					ring_transport.TransportFieldOn.At(ι, k),
					finite_set.FiniteImage.At(ι, classes),
					cardinality.CardImageInj.At(ι, classes))),
			Case(
				"Reduction respects sums and products and identifies precisely the integers congruent modulo P",
				Derive(func(b *Argument) {
					c := b.FixAs[Complex]("c")
					d := b.FixAs[Complex]("d")
					inside := b.Assume()
					cosets := b.Have(
						"Two cosets coincide exactly when their representatives differ by an element of P",
						"«π»(c) = «π»(d) ⇔ c - d ∈ P",
						Simp(Fwd(quotient_ring.IdealQuotientProjectionDef)),
						By(
							host,
							ideal,
							inside,
							HostComplexArithmetic.At(E),
							IntegersCommRing.At(E),
							quotient_ring.CosetEqIff.At(O, P, c, d)))
					codes := b.Have(
						"Injectivity makes equality of codes equivalent to equality of classes",
						"«ρ»(ι, c) = «ρ»(ι, d) ⇔ «π»(c) = «π»(d)",
						By(
							injective,
							inside,
							projection,
							ring_homomorphism.MapIn.At(O, kRing, π, c),
							ring_homomorphism.MapIn.At(O, kRing, π, d),
							functions.InjectiveOnAlt.At(classes, ι)))
					b.Show(
						"Combine the congruence test with the two homomorphism laws",
						By(
							host,
							cosets,
							codes,
							inside,
							HostComplexArithmetic.At(E),
							ring_homomorphism.MapAdd.Read(reduction).AsFact().At(c, d),
							ring_homomorphism.MapMul.Read(reduction).AsFact().At(c, d)))
				}))))
	}),
})}
