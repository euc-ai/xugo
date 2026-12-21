// field_host.go — a number field placed inside a finite Galois extension of the
// rationals in ℂ, its integers, ideal norms and embeddings carried along the
// isomorphism onto its image.

package number_field_places

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/algebraic_closure"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/algebraic_element"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field_extension"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/galois_correspondence"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/rational_image"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/separable_closure"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/characteristic_zero"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/separable_polynomial"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_field"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_polynomial"
	"github.com/euc-ai/xugo/library/proofs/real/rational"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/registry"
)

// FieldHost places a number field inside a finite Galois extension in the
// complex numbers. The embedding carries the integers, ideals, and norms to
// its image, and every other embedding factors through that image.
var FieldHost = fieldHostThm{family.Add(registry.ProofEntry{
	Name: "FieldHost",
	Key:  "prop_db3f2da434c81e46",
	Reading: "Any number field embeds in ℂ and its image lies in a finite Galois overfield. The " +
		"isomorphism onto its image transports integers, embeddings, ideal norms and counts at each norm.",
	Build: family.Sections(Statement{
		Binders: "∀F:field_ops(A).",
		Hypotheses: []string{
			"number_field(F)",
		},
		Conclusion: "(∃K L:field_ops(complex). ∃u:(A → complex). " +
			"    nf_host(K) ∧ " +
			"    nf_galois(L) ∧ " +
			"    K.carrier ⊆ L.carrier ∧ " +
			"    ring_isomorphism(field_ring(F), field_ring(K), u) ∧ " +
			"    image(u, nf_integers(F).carrier) = nf_integers(K).carrier ∧ " +
			"    (∀n:num. " +
			"        image(λI:set(A). image(u, I), nf_ideals(F, n)) = nf_ideals(K, n) ∧ " +
			"        card(nf_ideals(F, n)) = card(nf_ideals(K, n))) ∧ " +
			"    (∀v:(A → complex). " +
			"        v ∈ nf_embeddings(F) ⇒ " +
			"        ∃w:(complex → complex). " +
			"            w ∈ nf_embeddings(K) ∧ (∀x:A. x ∈ F.carrier ⇒ w(u(x)) = v(x)))) ∧ " +
			"(∀u:(A → complex). " +
			"    u ∈ nf_embeddings(F) ⇒ " +
			"    ∀I:set(A). " +
			"        ring_ideal(nf_integers(F), I) ∧ I ≠ {F.zero} ⇒ " +
			"        number_ideal_norm(field_ring(F), I) = " +
			"        number_ideal_norm(restrict_ring(complex_ring, image(u, F.carrier)), image(u, I)))",
		Abbrev: Abbrev{
			{Name: "imageField", Text: "restrict_field(complex_field_ops, image(u, F.carrier))"},
		},
	},
		func(ctx *Script, headline string) *GoalStackNode {
			imageIsomorphism := ctx.Lemma(Statement{
				Binders: "∀F:field_ops(A). ∀u:(A → complex).",
				Hypotheses: []string{
					"field_on(F)",
					"ring_homomorphism(field_ring(F), complex_ring, u)",
				},
				Conclusion: "subfield(complex_field_ops, image(u, F.carrier)) ∧ " +
					"«imageField».carrier = image(u, F.carrier) ∧ " +
					"field_ring(«imageField») = restrict_ring(complex_ring, image(u, F.carrier)) ∧ " +
					"ring_isomorphism(field_ring(F), field_ring(«imageField»), u)",
			},
				func(a *Argument, F *Expr[FieldOps[A]], u *Arrow[A, Complex], isField, homomorphism Fact) {
					ambientMap := a.Have(
						"regard the given map as taking values in the complex field",
						"ring_homomorphism(field_ring(F), field_ring(complex_field_ops), u)",
						By(homomorphism, complex_field.ComplexFieldRing),
					)
					rangeSubfield := a.Have(
						"the range is a subfield of the complex numbers",
						"subfield(complex_field_ops, image(u, F.carrier))",
						By(
							isField,
							ambientMap,
							complex_field.FieldOn,
							ring_homomorphism.ImageSubfield.At(F, a.TermAs[FieldOps[Complex]]("complex_field_ops"), u)),
					)
					rangeCarrier := a.Have(
						"the restricted field has the range as its carrier",
						"«imageField».carrier = image(u, F.carrier)",
						Simp(Fwd(field.RestrictFieldDef), Fwd(field.FieldCarrierDef)),
						Basic(),
					)
					rangeRing := a.Have(
						"the restricted field has the restricted complex ring",
						"field_ring(«imageField») = restrict_ring(complex_ring, image(u, F.carrier))",
						By(
							Normalized,
							complex_field.ComplexFieldRing,
							field.RestrictFieldRing.At(
								a.TermAs[FieldOps[Complex]]("complex_field_ops"),
								a.TermAs[Set[Complex]]("image(u, F.carrier)"))),
					)
					mapOntoRange := a.Have(
						"corestrict the embedding to its range",
						"ring_homomorphism(field_ring(F), restrict_ring(complex_ring, image(u, F.carrier)), u)",
						Derive(func(b *Argument) {

							rangeSubring := b.Have(
								"the range is a subring of the complex numbers",
								"subring(complex_ring, image(u, F.carrier))",
								By(
									rangeSubfield,
									field.SubfieldSubring.At(
										b.TermAs[FieldOps[Complex]]("complex_field_ops"),
										b.TermAs[Set[Complex]]("image(u, F.carrier)")),
									complex_field.FieldOn,
									complex_field.ComplexFieldRing),
							)
							mapIntoRange := b.Have(
								"each field element maps into the range",
								"∀x:A. x ∈ field_ring(F).carrier ⇒ u(x) ∈ image(u, F.carrier)",
								Simp(Fwd(field.FieldRingDef), Fwd(module_record.RingCarrierDef)),
								SetTacMembership(),
							)
							b.Show(
								"corestrict the homomorphism to the image subring",
								By(
									homomorphism,
									rangeSubring,
									mapIntoRange,
									At(
										ring_homomorphism.RingHomCorestrict.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[Complex]()),
										b.Term("field_ring(F)"),
										b.Term("complex_ring"),
										u,
										b.TermAs[Set[Complex]]("image(u, F.carrier)"))),
							)
						}),
					)
					embeddingInjective := a.Have(
						"a field homomorphism is injective",
						"injective_on(F.carrier, u)",
						By(
							isField,
							ambientMap,
							complex_field.FieldOn,
							ring_homomorphism.FieldHomomorphismInjective.At(
								F,
								a.TermAs[FieldOps[Complex]]("complex_field_ops"),
								u)),
					)
					ringCarrier := a.Have(
						"the range ring has the range as its carrier",
						"field_ring(«imageField»).carrier = image(u, F.carrier)",
						Simp(
							Fwd(field.FieldRingDef),
							Fwd(module_record.RingCarrierDef.Inst[Complex]()),
							Fwd(field.RestrictFieldDef),
							Fwd(field.FieldCarrierDef)),
						Basic(),
					)
					rangeIsomorphism := a.Have(
						"the corestricted map is an isomorphism",
						"ring_isomorphism(field_ring(F), field_ring(«imageField»), u)",
						Derive(func(step *Argument) {
							fieldCarrier := step.Have(
								"the field and its associated ring have the same carrier",
								"field_ring(F).carrier = F.carrier",
								Simp(Fwd(field.FieldRingDef), Fwd(module_record.RingCarrierDef)),
								Basic())
							step.Show(
								"apply the established relation",
								By(
									fieldCarrier,
									ringCarrier,
									rangeRing,
									embeddingInjective,
									mapOntoRange,
									At(
										ring_homomorphism.RingIsomorphismDef.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[Complex]()),
										a.Term("field_ring(F)"),
										a.Term("field_ring(«imageField»)"),
										u)))
						}),
					)
					a.Show(
						"the image field carries the isomorphism",
						By(rangeCarrier, rangeRing, rangeSubfield, rangeIsomorphism),
					)
				})
			normalizeEmbedding := ctx.Lemma(Statement{
				Binders: "∀F:field_ops(A). ∀g:(A → complex).",
				Hypotheses: []string{
					"ring_homomorphism(field_ring(F), complex_ring, g)",
				},
				Conclusion: "«normalEmbedding» ∈ nf_embeddings(F) ∧ " +
					"(∀x:A. x ∈ F.carrier ⇒ «normalEmbedding»(x) = g(x))",
				Abbrev: Abbrev{
					{Name: "normalEmbedding", Text: "normalize_on(F.carrier, complex_of_real(&0), g)"},
				},
			},
				func(a *Argument, F *Expr[FieldOps[A]], g *Arrow[A, Complex], homomorphism Fact) {
					ringCarrier := a.Have(
						"the associated ring has the same carrier",
						"field_ring(F).carrier = F.carrier",
						Simp(Fwd(field.FieldRingDef), Fwd(module_record.RingCarrierDef)),
						Basic(),
					)
					normalizedMap := a.Have(
						"normalization preserves the homomorphism",
						"ring_homomorphism(field_ring(F), complex_ring, «normalEmbedding»)",
						By(
							homomorphism,
							ringCarrier,
							At(
								ring_homomorphism.RingHomNormalize.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[Complex]()),
								a.Term("field_ring(F)"),
								a.Term("complex_ring"),
								a.TermAs[Complex]("complex_of_real(&0)"),
								g)),
					)
					normalizedEmbedding := a.Have(
						"the normalized map vanishes outside the carrier",
						"«normalEmbedding» ∈ nf_embeddings(F)",
						Simp(Fwd(NfEmbeddingsDef), Fwd(set_basic.SetMemberDef)),
						BySets(
							normalizedMap,
							At(
								functions.NormalizeOnOut.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[Complex]()),
								a.TermAs[Set[A]]("F.carrier"),
								a.TermAs[Complex]("complex_of_real(&0)"),
								g)),
					)
					a.Show(
						"the normalized embedding agrees on the carrier",
						By(
							normalizedEmbedding,
							At(
								functions.NormalizeOnIn.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[Complex]()),
								a.TermAs[Set[A]]("F.carrier"),
								a.TermAs[Complex]("complex_of_real(&0)"),
								g)),
					)
				})
			complexEmbedding := ctx.Lemma(Statement{
				Binders: "∀F:field_ops(A).",
				Hypotheses: []string{
					"number_field(F)",
				},
				Conclusion: "∃u:(A → complex). u ∈ nf_embeddings(F)",
				Abbrev: Abbrev{
					{Name: "rationalScalars", Text: "restrict_ring(field_ring(F), rational_image(F))"},
				},
			},
				func(a *Argument, F *Expr[FieldOps[A]], numberField Fact) {
					finiteExtensionData := a.Conjuncts(
						GroupPremises(numberField, number_field.NumberFieldFiniteOverRationals.At(F)),
						"field structure",
						"characteristic zero",
						"the rational image is a subfield",
						"finite over the rational subfield",
					)
					primeEmbedding := a.Have(
						"embed the rational subfield into the complex numbers",
						"ring_homomorphism(«rationalScalars», field_ring(complex_field_ops), λx:A. &rational_value(F, x))",
						By(
							finiteExtensionData[0],
							finiteExtensionData[1],
							rational_image.RationalValueRingHomomorphism.At(F),
							complex_field.OfRealRingHomomorphism,
							At(
								ring_homomorphism.RingHomCompose.Inst(
									TypeBinder.BindA[A](), TypeBinder.BindB[Real](), TypeBinder.BindC[Complex]()),
								a.Term("«rationalScalars»"),
								a.Term("real_ring"),
								a.Term("complex_ring"),
								a.TermAs[Fun[A, Real]]("rational_value(F)"),
								a.TermAs[Fun[Real, Complex]]("complex_of_real")),
							complex_field.ComplexFieldRing),
					)
					g, extendedMap := a.Obtain(
						"extend the embedding to the finite field extension",
						"∃g:(A → complex). "+
							"    ring_homomorphism(field_ring(F), field_ring(complex_field_ops), g) ∧ "+
							"    (∀x:A. x ∈ rational_image(F) ⇒ g(x) = &rational_value(F, x))",
						By(
							finiteExtensionData[0],
							finiteExtensionData[2],
							finiteExtensionData[3],
							primeEmbedding,
							complex_field.FieldOn,
							complex_polynomial.AlgebraicallyClosed,
							field.CarrierSubfield.At(F),
							field.SubfieldSubset.At(F, a.TermAs[Set[A]]("rational_image(F)")),
							At(module_record.RestrictRingCarrier.Inst[A](), a.Term("field_ring(F)")),
							field.FieldRingDef.At(F),
							module_record.RingCarrierDef,
							algebraic_closure.FiniteExtensionEmbedding.At(
								F,
								a.TermAs[FieldOps[Complex]]("complex_field_ops"),
								a.TermAs[Set[A]]("rational_image(F)"),
								a.TermAs[Set[A]]("F.carrier"),
								a.TermAs[Fun[A, Complex]]("λx:A. complex_of_real(rational_value(F, x))"))),
						Named("g"),
					)
					a.Show(
						"normalize the extended map to obtain the embedding",
						Witness(a.TermAs[Fun[A, Complex]]("normalize_on(F.carrier, complex_of_real(&0), g)")),
						By(extendedMap, complex_field.ComplexFieldRing, At(normalizeEmbedding, F, g)),
					)
				})

			finiteNormalExtension := ctx.Lemma(Statement{
				Binders: "∀M:field_ops(A). ∀B K:set(A).",
				Hypotheses: []string{
					"field_on(M)",
					"algebraically_closed_field(M)",
					"characteristic_zero(field_ring(M))",
					"subfield(M, B)",
					"subfield(M, K)",
					"B ⊆ K",
					"finite_extension(M, B, K)",
				},
				Conclusion: "∃L:set(A). subfield(M, L) ∧ K ⊆ L ∧ galois_over(M, B, L)",
			},
				func(
					a *Argument,
					M *Expr[FieldOps[A]],
					B, K *Expr[Set[A]],
					ambientField, algebraicallyClosed, characteristicZero Fact,
					baseSubfield, extensionSubfield, baseIncluded, finiteExtension Fact,
				) {
					separableElements := a.Have(
						"every element of the extension is separable",
						"∀x:A. x ∈ K ⇒ separable_over(M, B, x)",
						Derive(func(j *Argument) {
							x := j.FixAs[A]("x")
							inExtension := j.Assume()

							algebraic := j.Have(
								"every element of the finite extension is algebraic",
								"algebraic_over(M, B, x)",
								By(
									ambientField,
									baseSubfield,
									extensionSubfield,
									baseIncluded,
									finiteExtension,
									inExtension,
									algebraic_element.FiniteExtensionAlgebraic.At(M, B, K, x)),
							)
							inAmbient := j.Have(
								"the element lies in the ambient field",
								"x ∈ M.carrier",
								BySets(inExtension, extensionSubfield, field.SubfieldSubset.At(M, K)),
							)
							irreducible := j.Have(
								"the minimal polynomial is irreducible",
								"polynomial_irreducible(restrict_ring(field_ring(M), B), minimal_polynomial(M, B, x))",
								By(
									ambientField,
									baseSubfield,
									inAmbient,
									algebraic,
									algebraic_element.MinimalPolynomialIrreducible.At(M, B, x)),
							)
							j.Show(
								"the minimal polynomial is separable in characteristic zero",
								By(
									ambientField,
									baseSubfield,
									characteristicZero,
									irreducible,
									algebraic,
									separable_polynomial.CharZeroIrreducibleSeparable.At(
										M,
										B,
										j.TermAs[Fun[Nat, A]]("minimal_polynomial(M, B, x)")),
									galois_correspondence.SeparableOverDef.At(M, B, x)),
							)
						}),
					)
					inClosure := a.Have(
						"the extension lies in the separable closure",
						"K ⊆ separable_closure(M, B)",
						Simp(Fwd(separable_closure.SeparableClosureDef)),
						BySets(separableElements, extensionSubfield, field.SubfieldSubset.At(M, K)),
					)
					S, generators := a.ObtainAs[Set[A]](
						"choose a finite generating set for the extension",
						"∃S:set(A). finite(S) ∧ S ⊆ K ∧ field_adjoin(M, B, S) = K",
						By(
							ambientField,
							baseSubfield,
							extensionSubfield,
							baseIncluded,
							finiteExtension,
							algebraic_element.FiniteExtensionFinitelyGenerated.At(M, B, K)),
						Named("S"),
					)
					generatorsInClosure := a.Have(
						"the generators lie in the separable closure",
						"S ⊆ separable_closure(M, B)",
						BySets(inClosure, generators),
					)
					L, normalField := a.ObtainAs[Set[A]](
						"contain the generators in one finite Galois subfield",
						"∃L:set(A). subfield(M, L) ∧ B ⊆ L ∧ S ⊆ L ∧ galois_over(M, B, L) ∧ L ⊆ separable_closure(M, B)",
						By(
							ambientField,
							algebraicallyClosed,
							baseSubfield,
							generators,
							generatorsInClosure,
							separable_closure.SeparableFiniteGalois.At(M, B, S)),
						Named("L"),
					)
					a.Show(
						"the field generated by the finite set is contained in the Galois host",
						Witness(L),
						By(Normalized, normalField, generators, ambientField, algebraic_element.AdjoinLeast.At(M, B, S, L)),
					)
				})
			rationalMapTransport := ctx.Lemma(Statement{
				Binders: "∀F:field_ops(A). ∀G:field_ops(B). ∀u:(A → B). ∀r:real.",
				Hypotheses: []string{
					"field_on(F)",
					"field_on(G)",
					"characteristic_zero(field_ring(F))",
					"characteristic_zero(field_ring(G))",
					"ring_homomorphism(field_ring(F), field_ring(G), u)",
					"rational(r)",
				},
				Conclusion: "u(rational_map(F, r)) = rational_map(G, r)",
			},
				func(
					a *Argument,
					F *Expr[FieldOps[A]],
					G *Expr[FieldOps[B]],
					u *Arrow[A, B],
					r *Expr[Real],
					sourceField, targetField, sourceCharacteristic, targetCharacteristic, homomorphism, isRational Fact,
				) {
					m, d, fraction := a.Obtain2As[Int, Nat](
						"write the rational number as a fraction with positive denominator",
						"∃m:int. ∃d:num. 0 < d ∧ r = real_of_int(m) / &d",
						By(isRational, rational.RationalIntegerFraction.At(r)),
						Named("m", "d"),
					)
					ringProjections := a.Have(
						"read the carrier and multiplication of the associated rings",
						"field_ring(F).carrier = F.carrier ∧ field_ring(F).mul = F.mul ∧ field_ring(G).mul = G.mul",
						Simp(Fwd(field.FieldRingDef), Fwd(module_record.RingCarrierDef), Fwd(module_record.RingMulDef)),
						Basic(),
					)
					inSource := a.Have(
						"the numerator and denominator lie in the field",
						"integer_map(field_ring(F), m) ∈ F.carrier ∧ integer_map(field_ring(F), d) ∈ F.carrier",
						By(
							sourceField,
							ringProjections,
							field.RingOn.At(F),
							At(characteristic_zero.IntegerMapInCarrier.Inst[A](), a.Term("field_ring(F)"), m),
							At(characteristic_zero.IntegerMapInCarrier.Inst[A](), a.Term("field_ring(F)"), a.TermAs[Int]("d"))),
					)
					mapsIntegers := a.Have(
						"the field map agrees with the integer maps",
						"∀z:int. u(integer_map(field_ring(F), z)) = integer_map(field_ring(G), z)",
						By(
							homomorphism,
							At(
								characteristic_zero.IntegerMapNatural.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[B]()),
								a.Term("field_ring(F)"),
								a.Term("field_ring(G)"),
								u)),
					)
					mapsProduct := a.Have(
						"the field map preserves the product defining the fraction",
						"u(F.mul(integer_map(field_ring(F), m), F.inv(integer_map(field_ring(F), d)))) = "+
							"G.mul(u(integer_map(field_ring(F), m)), u(F.inv(integer_map(field_ring(F), d))))",
						By(
							sourceField,
							ringProjections,
							inSource,
							homomorphism,
							field.InvIn.At(F, a.TermAs[A]("integer_map(field_ring(F), d)")),
							At(
								ring_homomorphism.MapMul.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[B]()),
								a.Term("field_ring(F)"),
								a.Term("field_ring(G)"),
								u,
								a.TermAs[A]("integer_map(field_ring(F), m)"),
								a.TermAs[A]("F.inv(integer_map(field_ring(F), d))"))),
					)
					mapsInverse := a.Have(
						"the field map preserves the inverse of the denominator",
						"u(F.inv(integer_map(field_ring(F), d))) = G.inv(u(integer_map(field_ring(F), d)))",
						By(
							sourceField,
							targetField,
							inSource,
							homomorphism,
							ring_homomorphism.FieldHomomorphismMapInv.At(
								F,
								G,
								u,
								a.TermAs[A]("integer_map(field_ring(F), d)"))),
					)
					fractionValues := a.Have(
						"read the two rational values from the same fraction",
						"rational_map(F, r) = "+
							"F.mul(integer_map(field_ring(F), m), F.inv(integer_map(field_ring(F), d))) ∧ "+
							"rational_map(G, r) = G.mul(integer_map(field_ring(G), m), G.inv(integer_map(field_ring(G), d)))",
						By(
							sourceCharacteristic,
							targetCharacteristic,
							sourceField,
							targetField,
							fraction,
							rational_image.RationalMapFraction.At(F, m, d),
							rational_image.RationalMapFraction.At(G, m, d)),
					)
					a.Show(
						"the same fraction gives both rational values",
						By(
							At(mapsIntegers, m),
							At(mapsIntegers, a.TermAs[Int]("d")),
							mapsInverse,
							mapsProduct,
							fractionValues),
					)
				})
			rationalImageTransport := ctx.Lemma(Statement{
				Binders: "∀F:field_ops(A). ∀G:field_ops(B). ∀u:(A → B).",
				Hypotheses: []string{
					"field_on(F)",
					"field_on(G)",
					"characteristic_zero(field_ring(F))",
					"characteristic_zero(field_ring(G))",
					"ring_homomorphism(field_ring(F), field_ring(G), u)",
				},
				Conclusion: "«imageOfSet»(rational_image(F)) = rational_image(G)",
			},
				func(
					a *Argument,
					F *Expr[FieldOps[A]],
					G *Expr[FieldOps[B]],
					u *Arrow[A, B],
					sourceField, targetField, sourceCharacteristic, targetCharacteristic, homomorphism Fact,
				) {
					agreesOnRationals := a.Have(
						"the composite agrees with the target rational map",
						"∀r:real. rational(r) ⇒ u(rational_map(F, r)) = rational_map(G, r)",
						By(
							sourceField,
							targetField,
							sourceCharacteristic,
							targetCharacteristic,
							homomorphism,
							At(rationalMapTransport, F, G, u)),
					)
					a.Show(
						"the image is the target rational subfield",
						By(
							agreesOnRationals,
							set_image.ImageCongruence.At(
								a.TermAs[Fun[Real, B]]("λr:real. u(rational_map(F, r))"),
								a.TermAs[Fun[Real, B]]("rational_map(G)"),
								a.TermAs[Set[Real]]("{r:real | rational(r)}")),
							rational_image.RationalImageDef.At(F),
							rational_image.RationalImageDef.At(G),
							set_image.ImageCompose.At(
								u,
								a.TermAs[Fun[Real, A]]("rational_map(F)"),
								a.TermAs[Set[Real]]("{r:real | rational(r)}")),
							functions.ComposeApply.At(u, a.TermAs[Fun[Real, A]]("rational_map(F)"))),
					)
				})
			subfieldRestriction := ctx.Lemma(Statement{
				Binders: "∀M:field_ops(A). ∀U:set(A).",
				Hypotheses: []string{
					"field_on(M)",
					"characteristic_zero(field_ring(M))",
					"subfield(M, U)",
				},
				Conclusion: "field_on(restrict_field(M, U)) ∧ " +
					"restrict_field(M, U).carrier = U ∧ " +
					"characteristic_zero(field_ring(restrict_field(M, U))) ∧ " +
					"rational_image(restrict_field(M, U)) = rational_image(M)",
			},
				func(
					a *Argument,
					M *Expr[FieldOps[A]],
					U *Expr[Set[A]],
					ambientField, characteristic, subfieldU Fact,
				) {
					restrictedCarrier := a.Have(
						"the restricted field has the given carrier",
						"restrict_field(M, U).carrier = U",
						Simp(Fwd(field.RestrictFieldDef), Fwd(field.FieldCarrierDef)),
						Basic(),
					)
					restrictedField := a.Have(
						"the subfield restriction is a field",
						"field_on(restrict_field(M, U))",
						By(ambientField, subfieldU, field.SubfieldFieldOn.At(M, U)),
					)
					restrictedCharacteristic := a.Have(
						"restricting the field preserves characteristic zero",
						"characteristic_zero(field_ring(restrict_field(M, U))) ⇔ characteristic_zero(field_ring(M))",
						Simp(
							Fwd(ring.CharacteristicZeroDef),
							Fwd(field.RestrictFieldDef),
							Fwd(field.FieldRingDef),
							Fwd(field.FieldAddDef),
							Fwd(field.FieldZeroDef),
							Fwd(field.FieldOneDef),
							Fwd(module_record.RingAddDef),
							Fwd(module_record.RingZeroDef),
							Fwd(module_record.RingOneDef)),
						Basic(),
					)
					a.Show(
						"the restricted field has the same characteristic and rational subfield",
						By(
							ambientField,
							characteristic,
							subfieldU,
							restrictedField,
							restrictedCharacteristic,
							restrictedCarrier,
							rational_image.RationalImageRestrict.At(M, U)),
					)
				})

			finiteComplexHost := ctx.Lemma(Statement{
				Binders: "∀U:set(complex).",
				Hypotheses: []string{
					"subfield(complex_field_ops, U)",
					"finite_extension(complex_field_ops, rational_image(complex_field_ops), U)",
				},
				Conclusion: "nf_host(restrict_field(complex_field_ops, U)) ∧ " +
					"restrict_field(complex_field_ops, U).carrier = U",
			},
				func(a *Argument, U *Expr[Set[Complex]], subfieldU, finiteExtension Fact) {
					restrictionData := a.Have(
						"read the restricted field and its rational subfield",
						"field_on(restrict_field(complex_field_ops, U)) ∧ "+
							"restrict_field(complex_field_ops, U).carrier = U ∧ "+
							"characteristic_zero(field_ring(restrict_field(complex_field_ops, U))) ∧ "+
							"rational_image(restrict_field(complex_field_ops, U)) = rational_image(complex_field_ops)",
						By(
							subfieldU,
							complex_field.FieldOn,
							complex_field.ComplexFieldCharacteristicZero,
							At(subfieldRestriction, a.TermAs[FieldOps[Complex]]("complex_field_ops"), U)),
					)
					finiteField := a.Have(
						"the restricted field is a number field",
						"number_field(restrict_field(complex_field_ops, U))",
						By(
							Normalized,
							restrictionData,
							finiteExtension,
							number_field.NumberFieldRationalExtension.At(
								a.TermAs[FieldOps[Complex]]("restrict_field(complex_field_ops, U)")),
							field_extension.RestrictedFieldExtension.At(
								a.TermAs[FieldOps[Complex]]("complex_field_ops"),
								U,
								a.TermAs[Set[Complex]]("rational_image(complex_field_ops)"),
								U)),
					)
					a.Show(
						"the restricted finite extension is a complex host",
						By(
							finiteField,
							restrictionData,
							NfHostDef.At(
								a.TermAs[FieldOps[Complex]]("restrict_field(complex_field_ops, U)"))),
					)
				})
			galoisComplexHost := ctx.Lemma(Statement{
				Binders: "∀U:set(complex).",
				Hypotheses: []string{
					"subfield(complex_field_ops, U)",
					"galois_over(complex_field_ops, rational_image(complex_field_ops), U)",
				},
				Conclusion: "nf_galois(restrict_field(complex_field_ops, U)) ∧ " +
					"restrict_field(complex_field_ops, U).carrier = U",
			},
				func(a *Argument, U *Expr[Set[Complex]], subfieldU, galoisExtension Fact) {
					finiteHost := a.Have(
						"the finite Galois extension is a number field in the complex numbers",
						"nf_host(restrict_field(complex_field_ops, U)) ∧ restrict_field(complex_field_ops, U).carrier = U",
						By(
							subfieldU,
							galoisExtension,
							galois_correspondence.GaloisOverDef.At(
								a.TermAs[FieldOps[Complex]]("complex_field_ops"),
								a.TermAs[Set[Complex]]("rational_image(complex_field_ops)"),
								U),
							At(finiteComplexHost, U)),
					)
					rationalField := a.Have(
						"the restricted field has the same rational subfield",
						"rational_image(restrict_field(complex_field_ops, U)) = rational_image(complex_field_ops)",
						By(
							subfieldU,
							complex_field.FieldOn,
							complex_field.ComplexFieldCharacteristicZero,
							At(subfieldRestriction, a.TermAs[FieldOps[Complex]]("complex_field_ops"), U)),
					)
					a.Show(
						"the restricted Galois extension is a finite Galois host",
						By(
							Normalized,
							finiteHost,
							rationalField,
							galoisExtension,
							NfGaloisDef.At(
								a.TermAs[FieldOps[Complex]]("restrict_field(complex_field_ops, U)")),
							galois_correspondence.RestrictFieldGalois.At(
								a.TermAs[FieldOps[Complex]]("complex_field_ops"),
								U,
								a.TermAs[Set[Complex]]("rational_image(complex_field_ops)"),
								U)),
					)
				})
			embeddingHomomorphism := ctx.Lemma(Statement{
				Binders: "∀F:field_ops(A). ∀u:(A → complex).",
				Hypotheses: []string{
					"u ∈ nf_embeddings(F)",
				},
				Conclusion: "ring_homomorphism(field_ring(F), complex_ring, u)",
			},
				func(a *Argument, F *Expr[FieldOps[A]], u *Arrow[A, Complex], embedding Fact) {
					a.Show(
						"read the homomorphism condition on the embedding",
						BySets(embedding, NfEmbeddingsDef.At(F)),
					)
				})
			complexNormalHost := ctx.Lemma(Statement{
				Binders: "∀F:field_ops(A). ∀u:(A → complex).",
				Hypotheses: []string{
					"number_field(F)",
					"u ∈ nf_embeddings(F)",
				},
				Conclusion: "nf_host(«imageField») ∧ " +
					"(∃L:field_ops(complex). nf_galois(L) ∧ «imageField».carrier ⊆ L.carrier)",
			},
				func(a *Argument, F *Expr[FieldOps[A]], u *Arrow[A, Complex], numberField, embedding Fact) {
					fieldData := a.Have(
						"read the source as a finite extension of its rational subfield",
						"field_on(F) ∧ "+
							"characteristic_zero(field_ring(F)) ∧ "+
							"finite_extension(F, rational_image(F), F.carrier)",
						By(numberField, number_field.NumberFieldRationalExtension.At(F)),
					)
					finiteExtensionData := a.Conjuncts(
						fieldData,
						"field structure",
						"characteristic zero",
						"finite over the rational subfield",
					)
					ambientMap := a.Have(
						"regard the embedding as a field homomorphism",
						"ring_homomorphism(field_ring(F), field_ring(complex_field_ops), u)",
						By(embedding, At(embeddingHomomorphism, F, u), complex_field.ComplexFieldRing),
					)
					rationalRange := a.Have(
						"the embedding maps the rational subfield onto the complex rational subfield",
						"«imageOfSet»(rational_image(F)) = rational_image(complex_field_ops)",
						By(
							finiteExtensionData[0],
							finiteExtensionData[1],
							ambientMap,
							complex_field.FieldOn,
							complex_field.ComplexFieldCharacteristicZero,
							At(rationalImageTransport, F, a.TermAs[FieldOps[Complex]]("complex_field_ops"), u)),
					)
					sourceRationals := a.Have(
						"the rational image is a subfield of the source",
						"subfield(F, rational_image(F))",
						By(finiteExtensionData[0], finiteExtensionData[1], rational_image.RationalEmbedding.At(F)),
					)
					finiteImage := a.Have(
						"the image has finite degree over the rationals",
						"finite_extension(complex_field_ops, rational_image(complex_field_ops), image(u, F.carrier))",
						By(
							Normalized,
							finiteExtensionData[0],
							ambientMap,
							sourceRationals,
							finiteExtensionData[2],
							rationalRange,
							complex_field.FieldOn,
							field.CarrierSubfield.At(F),
							field.SubfieldSubset.At(F, a.TermAs[Set[A]]("rational_image(F)")),
							algebraic_element.FieldEmbeddingFiniteDegree.At(
								F,
								a.TermAs[FieldOps[Complex]]("complex_field_ops"),
								u,
								a.TermAs[Set[A]]("rational_image(F)"),
								a.TermAs[Set[A]]("F.carrier"))),
					)
					imageSubfield := a.Have(
						"the image is a subfield of the complex numbers",
						"subfield(complex_field_ops, image(u, F.carrier))",
						By(
							finiteExtensionData[0],
							ambientMap,
							complex_field.FieldOn,
							ring_homomorphism.ImageSubfield.At(F, a.TermAs[FieldOps[Complex]]("complex_field_ops"), u)),
					)
					imageHost := a.Have(
						"the restricted image is a number field in the complex numbers",
						"nf_host(«imageField») ∧ «imageField».carrier = image(u, F.carrier)",
						By(
							imageSubfield,
							finiteImage,
							At(finiteComplexHost, a.TermAs[Set[Complex]]("image(u, F.carrier)"))),
					)
					rationalsIncluded := a.Have(
						"the complex rational subfield lies in the image",
						"rational_image(complex_field_ops) ⊆ image(u, F.carrier)",
						By(
							Normalized,
							rationalRange,
							sourceRationals,
							field.SubfieldSubset.At(F, a.TermAs[Set[A]]("rational_image(F)")),
							set_image.ImageSubset.At(u, a.TermAs[Set[A]]("rational_image(F)"), a.TermAs[Set[A]]("F.carrier"))),
					)
					V, normalCarrier := a.Obtain(
						"find a finite Galois extension containing the image",
						"∃V:set(complex). "+
							"    subfield(complex_field_ops, V) ∧ "+
							"    image(u, F.carrier) ⊆ V ∧ "+
							"    galois_over(complex_field_ops, rational_image(complex_field_ops), V)",
						By(
							imageSubfield,
							finiteImage,
							rationalsIncluded,
							complex_field.FieldOn,
							complex_polynomial.AlgebraicallyClosed,
							complex_field.ComplexFieldCharacteristicZero,
							rational_image.RationalEmbedding.At(a.TermAs[FieldOps[Complex]]("complex_field_ops")),
							At(
								finiteNormalExtension,
								a.TermAs[FieldOps[Complex]]("complex_field_ops"),
								a.TermAs[Set[Complex]]("rational_image(complex_field_ops)"),
								a.TermAs[Set[Complex]]("image(u, F.carrier)"))),
						Named("V"),
					)
					normalHost := a.Have(
						"restrict the complex field to the Galois carrier",
						"∃L:field_ops(complex). nf_galois(L) ∧ «imageField».carrier ⊆ L.carrier",
						Witness(a.TermAs[FieldOps[Complex]]("restrict_field(complex_field_ops, V)")),
						By(imageHost, normalCarrier, At(galoisComplexHost, V)),
					)
					a.Show(
						"choose the finite Galois field above the complex image",
						By(imageHost, normalHost),
					)
				})
			embeddingTransport := ctx.Lemma(Statement{
				Binders: "∀F:field_ops(A). ∀K:field_ops(complex). ∀u v:(A → complex).",
				Hypotheses: []string{
					"ring_isomorphism(field_ring(F), field_ring(K), u)",
					"v ∈ nf_embeddings(F)",
				},
				Conclusion: "∃w:(complex → complex). w ∈ nf_embeddings(K) ∧ (∀x:A. x ∈ F.carrier ⇒ w(u(x)) = v(x))",
				Abbrev: Abbrev{
					{Name: "inverseEmbedding", Text: "λy:complex. v(inverse_on(field_ring(F).carrier, u, y))"},
					{Name: "normalizedInverseEmbedding", Text: "normalize_on(K.carrier, " +
						"    complex_of_real(&0), " +
						"    «inverseEmbedding»)"},
				},
			},
				func(
					a *Argument,
					F *Expr[FieldOps[A]],
					K *Expr[FieldOps[Complex]],
					u, v *Arrow[A, Complex],
					imageIso, secondEmbedding Fact,
				) {
					inverseComposite := a.Have(
						"compose the inverse isomorphism with the second embedding",
						"ring_homomorphism(field_ring(K), complex_ring, «inverseEmbedding»)",
						By(
							imageIso,
							secondEmbedding,
							At(embeddingHomomorphism, F, v),
							ring_homomorphism.IsomorphismInverse.At(
								a.TermAs[module_record.RingOps[A]]("field_ring(F)"),
								a.TermAs[module_record.RingOps[Complex]]("field_ring(K)"),
								u),
							At(
								ring_homomorphism.RingIsomorphismDef.Inst(TypeBinder.BindA[Complex](), TypeBinder.BindB[A]()),
								a.Term("field_ring(K)"),
								a.Term("field_ring(F)"),
								a.TermAs[Fun[Complex, A]]("«inverseMap»")),
							At(
								ring_homomorphism.RingHomCompose.Inst(
									TypeBinder.BindA[Complex](), TypeBinder.BindB[A](), TypeBinder.BindC[Complex]()),
								a.Term("field_ring(K)"),
								a.Term("field_ring(F)"),
								a.Term("complex_ring"),
								a.TermAs[Fun[Complex, A]]("«inverseMap»"),
								v)),
					)
					a.Show(
						"the normalized composite gives the required embedding",
						Witness(a.TermAs[Fun[Complex, Complex]]("«normalizedInverseEmbedding»")),
						Derive(func(b *Argument) {
							normalizedComposite := b.Have(
								"normalize the composite outside the host carrier",
								"«normalizedInverseEmbedding» ∈ nf_embeddings(K) ∧ "+
									"(∀y:complex. y ∈ K.carrier ⇒ «normalizedInverseEmbedding»(y) = «inverseEmbedding»(y))",
								By(
									inverseComposite,
									At(normalizeEmbedding, K, b.TermAs[Fun[Complex, Complex]]("«inverseEmbedding»"))),
							)
							compositionAgrees := b.Have(
								"the factored embedding agrees on the source field",
								"∀x:A. x ∈ F.carrier ⇒ «normalizedInverseEmbedding»(u(x)) = v(x)",
								Derive(func(j *Argument) {
									x := j.FixAs[A]("x")
									inSource := j.Assume()

									ringCarriers := j.Have(
										"the associated rings have the field carriers",
										"field_ring(F).carrier = F.carrier ∧ field_ring(K).carrier = K.carrier",
										Simp(Fwd(field.FieldRingDef), Fwd(module_record.RingCarrierDef)),
										Basic(),
									)
									imageInHost := j.Have(
										"each source field element maps into the host",
										"injective_on(field_ring(F).carrier, u) ∧ u(x) ∈ K.carrier",
										By(
											imageIso,
											inSource,
											ringCarriers,
											At(
												ring_homomorphism.RingIsomorphismDef.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[Complex]()),
												j.Term("field_ring(F)"),
												j.Term("field_ring(K)"),
												u),
											At(
												ring_homomorphism.MapIn.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[Complex]()),
												j.Term("field_ring(F)"),
												j.Term("field_ring(K)"),
												u,
												x)),
									)
									leftInverse := j.Have(
										"applying the inverse recovers the source element",
										"«inverseMap»(u(x)) = x",
										By(
											imageInHost,
											inSource,
											ringCarriers,
											functions.InverseOnLeft.At(j.TermAs[Set[A]]("field_ring(F).carrier"), u, x)),
									)
									j.Show(
										"the inverse recovers this element inside the normalized composite",
										By(imageInHost, leftInverse, normalizedComposite),
									)
								}),
							)
							b.Show(
								"the normalized map is a host embedding that agrees on the source field",
								By(normalizedComposite, compositionAgrees),
							)
						}),
					)
				})
			imageRingIsomorphism := ctx.Lemma(Statement{
				Binders: "∀F:field_ops(A). ∀u:(A → complex).",
				Hypotheses: []string{
					"number_field(F)",
					"u ∈ nf_embeddings(F)",
				},
				Conclusion: "ring_isomorphism(field_ring(F), field_ring(«imageField»), u) ∧ " +
					"field_ring(«imageField») = restrict_ring(complex_ring, image(u, F.carrier))",
			},
				func(a *Argument, F *Expr[FieldOps[A]], u *Arrow[A, Complex], numberField, embedding Fact) {
					a.Show(
						"the complex image is the restricted ring",
						By(
							numberField,
							embedding,
							number_field.NumberFieldDef.At(F),
							At(embeddingHomomorphism, F, u),
							At(imageIsomorphism, F, u)),
					)
				})

			return ctx.Theorem(headline, func(a *Argument, F *Expr[FieldOps[A]], finiteField Fact) {
				a.Do(SplitConj(
					Case(
						"choose a complex host and its finite Galois overfield",
						Derive(func(b *Argument) {
							u, embedded := b.ObtainAs[Fun[A, Complex]](
								"choose a complex embedding",
								"∃u:(A → complex). u ∈ nf_embeddings(F)",
								By(finiteField, At(complexEmbedding, F)),
							)
							host := b.Have(
								"the image is a number field with a finite Galois overfield",
								"nf_host(«imageField») ∧ (∃L:field_ops(complex). nf_galois(L) ∧ «imageField».carrier ⊆ L.carrier)",
								By(finiteField, embedded, At(complexNormalHost, F, u)),
							)
							hostParts := b.Conjuncts(
								host,
								"the image is a number field in the complex numbers",
								"a finite Galois overfield contains the image")
							L, galoisHost := b.Unpack(hostParts[1])
							K := b.TermAs[FieldOps[Complex]]("«imageField»")
							isomorphism := b.Have(
								"the embedding is an isomorphism onto its image",
								"ring_isomorphism(field_ring(F), field_ring(«imageField»), u)",
								By(finiteField, embedded, At(imageRingIsomorphism, F, u)),
							)
							numberField := b.Have(
								"the image has finite degree over its rational field",
								"number_field(«imageField»)",
								By(hostParts[0], NfHostDef.At(K)),
							)
							integers := b.Have(
								"the isomorphism carries the integer ring onto the integer ring",
								"image(u, nf_integers(F).carrier) = nf_integers(«imageField»).carrier",
								By(finiteField, numberField, isomorphism, IntegerRingTransport.At(F, K, u)),
							)
							ideals := b.Have(
								"transport preserves the ideals and their counts at each norm",
								"∀n:num. "+
									"    image(«imageOfSet», nf_ideals(F, n)) = nf_ideals(«imageField», n) ∧ "+
									"    card(nf_ideals(F, n)) = card(nf_ideals(«imageField», n))",
								b.ForEach(func(n *Expr[Nat]) Action {
									return By(finiteField, numberField, isomorphism, NormIdealCount.At(F, K, u, n))
								}),
							)
							b.Take(K)
							b.Take(L)
							b.Take(u)
							b.Show(
								"the chosen fields and embedding satisfy the transport properties",
								By(hostParts[0], galoisHost, isomorphism, integers, ideals, At(embeddingTransport, F, K, u)))
						})),
					Case(
						"every complex embedding preserves the ideal norm",
						Derive(func(b *Argument) {
							u := b.FixAs[Fun[A, Complex]]("u")
							embedded := b.Assume()
							I := b.FixAs[Set[A]]("I")
							nonzeroIdeal := b.Assume()
							K := b.TermAs[FieldOps[Complex]]("«imageField»")
							imageRing := b.Have(
								"the image is the restricted complex ring under the embedding",
								"field_ring(«imageField») = restrict_ring(complex_ring, image(u, F.carrier)) ∧ "+
									"ring_isomorphism(field_ring(F), field_ring(«imageField»), u)",
								By(finiteField, embedded, At(imageRingIsomorphism, F, u)),
							)
							numberField := b.Have(
								"the image is a number field",
								"number_field(«imageField»)",
								By(finiteField, embedded, At(complexNormalHost, F, u), NfHostDef.At(K)),
							)
							b.Show(
								"the induced bijection preserves the ideal norm",
								By(
									Normalized,
									finiteField,
									numberField,
									nonzeroIdeal,
									imageRing,
									IdealNormTransport.At(F, K, u, I)))
						})),
				))
			})
		}),
})}
