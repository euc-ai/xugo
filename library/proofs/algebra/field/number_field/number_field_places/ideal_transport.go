package number_field_places

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/algebraic_closure"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field_extension"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/ideal_norm"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/integral_closure"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/ring_of_integers"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/abelian_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/quotient_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/characteristic_zero"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/quotient_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_ideal"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/registry"
)

// NumberFieldRationalExtension — a number field is a field of characteristic zero that is a
// finite extension of its rational image, the whole field as the extension: the regular module
// restricted to the field's own carrier is the regular module, so finite dimension over the
// rational image is the finite extension at the carrier.
var NumberFieldRationalExtension = numberFieldRationalExtensionThm{family.Add(registry.ProofEntry{
	Name: "NumberFieldRationalExtension",
	Key:  "prop_9b720f66c2c075a4",
	Build: family.Theorem("∀F:field_ops(A). "+
		"    number_field(F) ⇔ "+
		"    field_on(F) ∧ "+
		"    characteristic_zero(field_ring(F)) ∧ "+
		"    finite_extension(F, rational_image(F), F.carrier)",
		func(a *Argument, F *Expr[FieldOps[A]]) {
			a.Show(
				"read the full extension at the field carrier",
				Simp(
					Fwd(number_field.NumberFieldDef),
					Fwd(field_extension.FiniteExtensionDef),
					Fwd(field.FieldRingDef),
					Fwd(module_record.RegularModuleDef),
					Fwd(module_record.RingCarrierDef),
					Fwd(module_record.RingAddDef),
					Fwd(module_record.RingZeroDef),
					Fwd(module_record.RingNegDef),
					Fwd(module_record.RingMulDef),
					Fwd(module_record.RestrictModuleDef),
					Fwd(module_record.ModAddDef),
					Fwd(module_record.ModZeroDef),
					Fwd(module_record.ModNegDef),
					Fwd(module_record.ModSmulDef)),
				Basic(),
			)
		}),
})}

// IntegerRingTransport carries the ring of integers across a number-field isomorphism.
var IntegerRingTransport = integerRingTransportThm{family.Add(registry.ProofEntry{
	Name: "IntegerRingTransport",
	Key:  "prop_cfb4d0fc769bde7e",
	Build: family.Sections(Statement{
		Binders: "∀F:field_ops(A). ∀G:field_ops(B). ∀u:(A → B).",
		Hypotheses: []string{
			"number_field(F)",
			"number_field(G)",
			"ring_isomorphism(field_ring(F), field_ring(G), u)",
		},
		Conclusion: "image(u, nf_integers(F).carrier) = nf_integers(G).carrier ∧ " +
			"ring_isomorphism(nf_integers(F), nf_integers(G), u)",
		Abbrev: Abbrev{
			{Name: "imageOfSet", Text: "λJ:set(A). image(u, J)"},
			{Name: "sourceIntegers", Text: "ring_of_integers(field_ring(F))"},
			{Name: "targetIntegers", Text: "ring_of_integers(field_ring(G))"},
		},
	},
		func(ctx *Script, headline string) *GoalStackNode {
			integerMapTransport := ctx.Lemma(Statement{
				Binders: "∀R:ring_ops(A). ∀T:ring_ops(B). ∀f:(A → B).",
				Hypotheses: []string{
					"ring_homomorphism(R, T, f)",
				},
				Conclusion: "image(f, integer_image(R)) = integer_image(T)",
			},
				func(a *Argument, homomorphism ring_homomorphism.RingHomomorphismFact[on.R, on.T]) {
					R := a.TermAs[RingOps[A]]("R")
					T := a.TermAs[RingOps[B]]("T")
					f := a.TermAs[Fun[A, B]]("f")
					integersInR := a.TermAs[Fun[Int, A]]("integer_map(R)")
					canonicalMap := a.Have(
						"f after the integer map of R is the integer map of T",
						"(λz:int. f(integer_map(R, z))) = integer_map(T)",
						By(characteristic_zero.IntegerMapNatural.Read(homomorphism)),
					)
					a.Show(
						"so f carries the integer image of R onto that of T",
						By(
							Normalized,
							canonicalMap,
							characteristic_zero.IntegerImageDef.At(R),
							characteristic_zero.IntegerImageDef.At(T),
							set_image.ImageCompose.At(f, integersInR, a.TermAs[Set[Int]]("𝕌")),
							functions.ComposeApply.At(f, integersInR)),
					)
				})
			return ctx.Theorem(headline,
				func(
					a *Argument,
					F *Expr[FieldOps[A]],
					G *Expr[FieldOps[B]],
					u *Arrow[A, B],
					sourceField, targetField, isomorphism Fact,
				) {
					sourceRing := a.TermAs[RingOps[A]]("field_ring(F)")
					targetRing := a.TermAs[RingOps[B]]("field_ring(G)")
					sourceIntegers := a.TermAs[Set[A]]("«sourceIntegers»")
					targetIntegers := a.TermAs[Set[B]]("«targetIntegers»")
					fieldStructures := a.Have(
						"both number fields carry field structures",
						"field_on(F) ∧ field_on(G)",
						By(sourceField, targetField, number_field.NumberFieldDef.At(F), number_field.NumberFieldDef.At(G)),
					)
					mapData := a.Have(
						"read injectivity and surjectivity of the field isomorphism",
						"ring_homomorphism(field_ring(F), field_ring(G), u) ∧ "+
							"injective_on(field_ring(F).carrier, u) ∧ "+
							"«imageOfSet»(field_ring(F).carrier) = field_ring(G).carrier",
						By(isomorphism, ring_homomorphism.RingIsomorphismDef.At(sourceRing, targetRing, u)),
					)
					integerSubring := a.Have(
						"the source integers form a subring containing the rational integers",
						"subring(field_ring(F), «sourceIntegers») ∧ integer_image(field_ring(F)) ⊆ «sourceIntegers»",
						By(fieldStructures, sourceField, integral_closure.IntegralClosureSubring.At(F)),
					)
					integerCarriers := a.Have(
						"the integers lie in their respective fields",
						"«sourceIntegers» ⊆ field_ring(F).carrier ∧ «targetIntegers» ⊆ field_ring(G).carrier",
						By(
							integerSubring,
							fieldStructures,
							targetField,
							integral_closure.IntegralClosureSubring.At(G),
							comm_ring.SubringSubset.At(sourceRing, sourceIntegers),
							comm_ring.SubringSubset.At(targetRing, targetIntegers)),
					)
					integerImage := a.Have(
						"the map carries one rational integer image onto the other",
						"«imageOfSet»(integer_image(field_ring(F))) = integer_image(field_ring(G))",
						By(
							mapData,
							At(
								ctx.AtTypeVars(integerMapTransport, TypeBinder.BindA[A](), TypeBinder.BindB[B]()),
								sourceRing,
								targetRing,
								u)),
					)
					integralMembers := a.Have(
						"a field element is integral exactly when its image is integral",
						"∀x:A. x ∈ field_ring(F).carrier ⇒ (x ∈ «sourceIntegers» ⇔ u(x) ∈ «targetIntegers»)",
						Derive(func(b *Argument) {
							x := b.FixAs[A]("x")
							inField := b.Assume()
							rationalIntegers := b.TermAs[Set[A]]("integer_image(field_ring(F))")
							sourceMembers := b.Have(
								"the element and the rational integers lie in the source field",
								"integer_image(field_ring(F)) ⊆ F.carrier ∧ x ∈ F.carrier",
								BySets(integerSubring, integerCarriers, inField),
							)
							integrality := b.Have(
								"the isomorphism preserves and reflects integrality",
								"integral_over(restrict_ring(field_ring(F), integer_image(field_ring(F))), x) ⇔ "+
									"integral_over(restrict_ring(field_ring(G), integer_image(field_ring(G))), u(x))",
								By(
									fieldStructures,
									mapData,
									sourceMembers,
									integerImage,
									algebraic_closure.FieldEmbeddingIntegral.At(F, G, u, rationalIntegers, x),
									algebraic_closure.FieldEmbeddingReflectsIntegral.At(F, G, u, rationalIntegers, x)),
							)
							b.Show(
								"read the equivalence in the two integer rings",
								BySets(
									inField,
									mapData,
									integrality,
									integral_closure.RingOfIntegersDef.At(sourceRing),
									integral_closure.RingOfIntegersDef.At(targetRing),
									ring_homomorphism.MapIn.At(sourceRing, targetRing, u, x)),
							)
						}),
					)
					integerRange := a.Have(
						"the field map carries the entire source integer ring onto the target",
						"«imageOfSet»(«sourceIntegers») = «targetIntegers»",
						By(
							mapData,
							integerCarriers,
							integralMembers,
							set_image.BijectionRestricts.At(
								u,
								a.TermAs[Set[A]]("field_ring(F).carrier"),
								sourceIntegers,
								a.TermAs[Set[B]]("field_ring(G).carrier"),
								targetIntegers)),
					)
					integerIsomorphism := a.Have(
						"restrict the field isomorphism to the integer rings",
						"ring_isomorphism(nf_integers(F), nf_integers(G), u)",
						By(
							Normalized,
							isomorphism,
							integerSubring,
							integerRange,
							ring_homomorphism.IsomorphismRestrict.At(sourceRing, targetRing, u, sourceIntegers),
							NfIntegersDef.At(F),
							NfIntegersDef.At(G)),
					)
					a.Show(
						"transport the integers and restrict the isomorphism",
						By(
							integerRange,
							integerIsomorphism,
							NfIntegersDef.At(F),
							NfIntegersDef.At(G),
							module_record.RestrictRingDef,
							module_record.RingCarrierDef),
					)
				})
		}),
})}

// IdealNormTransport carries a nonzero integral ideal across a number-field isomorphism and preserves its absolute norm.
var IdealNormTransport = idealNormTransportThm{family.Add(registry.ProofEntry{
	Name: "IdealNormTransport",
	Key:  "prop_548c80edb52a681",
	Build: family.Sections(Statement{
		Binders: "∀F:field_ops(A). ∀G:field_ops(B). ∀u:(A → B). ∀I:set(A).",
		Hypotheses: []string{
			"number_field(F)",
			"number_field(G)",
			"ring_isomorphism(field_ring(F), field_ring(G), u)",
			"ring_ideal(nf_integers(F), I)",
			"I ≠ {F.zero}",
		},
		Conclusion: "ring_ideal(nf_integers(G), «imageOfSet»(I)) ∧ " +
			"«imageOfSet»(I) ≠ {G.zero} ∧ " +
			"number_ideal_norm(field_ring(F), I) = number_ideal_norm(field_ring(G), «imageOfSet»(I))",
		Abbrev: Abbrev{
			{Name: "imageOfSet", Text: "λJ:set(A). image(u, J)"},
			{Name: "idealCosetsF", Text: "left_cosets(nf_integers(F).add, nf_integers(F).carrier, I)"},
			{Name: "idealCosetsG", Text: "left_cosets(nf_integers(G).add, " +
				"    nf_integers(G).carrier, " +
				"    image(u, I))"},
		},
	},
		func(ctx *Script, headline string) *GoalStackNode {
			nonzeroIdealImage := ctx.Lemma(Statement{
				Binders: "∀R:ring_ops(A). ∀T:ring_ops(B). ∀u:(A → B). ∀I:set(A).",
				Hypotheses: []string{
					"ring_isomorphism(R, T, u)",
					"ring_ideal(R, I)",
					"I ≠ {R.zero}",
				},
				Conclusion: "ring_ideal(T, «imageOfSet»(I)) ∧ «imageOfSet»(I) ≠ {T.zero}",
			},
				func(
					a *Argument,
					R *Expr[RingOps[A]],
					T *Expr[RingOps[B]],
					u *Arrow[A, B],
					I *Expr[Set[A]],
					isomorphism, ideal, nonzero Fact,
				) {
					sourceCarrier := a.TermAs[Set[A]]("R.carrier")
					mapData := a.Have(
						"read the homomorphism and its bijection on carriers",
						"ring_homomorphism(R, T, u) ∧ injective_on(R.carrier, u) ∧ «imageOfSet»(R.carrier) = T.carrier",
						By(isomorphism, ring_homomorphism.RingIsomorphismDef.At(R, T, u)),
					)
					idealInSource := a.Have(
						"the source ideal lies in the source ring",
						"I ⊆ R.carrier",
						By(ideal, ring_ideal.IdealSubset.At(R, I)),
					)
					mappedIdeal := a.Have(
						"the image is the ideal generated by the images",
						"ring_ideal(T, «imageOfSet»(I))",
						Derive(func(step *Argument) {
							imageInTarget := step.Have(
								"the image ideal is contained in the target ring",
								"image(u, I) ⊆ T.carrier",
								By(Normalized, idealInSource, mapData, set_image.ImageSubset.At(u, I, sourceCarrier)))
							step.Show(
								"the ideal span of the image is the image itself",
								By(
									Normalized,
									isomorphism,
									ideal,
									idealInSource,
									mapData,
									imageInTarget,
									ring_homomorphism.Target.At(R, T, u),
									ring_homomorphism.IdealSpanImage.At(R, T, u, I),
									ring_ideal.SpanOfIdeal.At(R, I),
									ring_ideal.SpanIdeal.At(T, step.TermAs[Set[B]]("«imageOfSet»(I)"))))
						}),
					)
					mappedNonzero := a.Have(
						"injectivity preserves the nonzero ideal condition",
						"«imageOfSet»(I) ≠ {T.zero}",
						Derive(func(b *Argument) {
							zeroImage := b.Have(
								"the map sends the zero singleton to the zero singleton",
								"«imageOfSet»({R.zero}) = {T.zero}",
								BySets(mapData, ring_homomorphism.MapZero.At(R, T, u)),
							)
							zeroInSource := b.Have(
								"the zero singleton is contained in the source ring",
								"{R.zero} ⊆ R.carrier",
								BySets(ideal, idealInSource, ring_ideal.IdealZero.At(R, I)),
							)
							b.Show(
								"injectivity reflects the zero ideal",
								By(
									Normalized,
									nonzero,
									zeroImage,
									idealInSource,
									zeroInSource,
									mapData,
									set_image.InjectiveOnImage.At(u, sourceCarrier)),
							)
						}),
					)
					a.Show(
						"so the image is a nonzero ideal",
						By(mappedNonzero, mappedIdeal),
					)
				})
			cosetDescription := ctx.Lemma(Statement{
				Binders: "∀R:ring_ops(A). ∀I:set(A).",
				Hypotheses: []string{
					"comm_ring_on(R)",
					"I ⊆ R.carrier",
				},
				Conclusion: "left_cosets(R.add, R.carrier, I) = " +
					"image(λx:A. left_coset(R.add, x, I), R.carrier) ∧ " +
					"(∀J:set(A). J ∈ left_cosets(R.add, R.carrier, I) ⇒ J ⊆ R.carrier)",
			},
				func(a *Argument, R *Expr[RingOps[A]], I *Expr[Set[A]], commutativeRing, idealInCarrier Fact) {
					additiveGroup := a.TermAs[group.GroupOps[A]]("additive_group(R)")
					additiveProjections := a.Have(
						"the additive group uses the ring addition and carrier",
						"additive_group(R).carrier = R.carrier ∧ additive_group(R).mul = R.add",
						Simp(Fwd(module_record.AdditiveGroupDef), Fwd(group.GroupCarrierDef), Fwd(group.GroupMulDef)),
						Basic(),
					)
					cosetsAsImage := a.Have(
						"all cosets are represented by elements of the ring",
						"left_cosets(R.add, R.carrier, I) = image(λx:A. left_coset(R.add, x, I), R.carrier)",
						By(
							Normalized,
							commutativeRing,
							idealInCarrier,
							additiveProjections,
							comm_ring.AddGroupOn.At(R),
							abelian_group.GroupOn.At(additiveGroup),
							quotient_group.LeftCosetsImage.At(additiveGroup, I),
							group.CosetMapDef.At(a.TermAs[Op[A]]("R.add"), I)),
					)
					cosetsInCarrier := a.Have(
						"every coset is contained in the ring",
						"∀x:A. x ∈ R.carrier ⇒ left_coset(R.add, x, I) ⊆ R.carrier",
						Derive(func(point *Argument) {
							x := point.FixAs[A]("x")
							inRing := point.Assume()
							point.Show(
								"the coset is contained in the ring",
								Simp(Fwd(group.LeftCosetDef), Fwd(set_image.ImageSubsetIff)),
								BySets(inRing, idealInCarrier, commutativeRing, At(comm_ring.AddIn.Inst[A](), R, x)))
						}),
					)
					a.Show(
						"the description represents all cosets by subsets of the carrier",
						By(
							cosetsAsImage,
							cosetsInCarrier,
							set_image.ForallInImage.At(
								a.TermAs[Fun[A, Set[A]]]("λx:A. left_coset(R.add, x, I)"),
								a.TermAs[Set[A]]("R.carrier"),
								a.TermAs[Set[Set[A]]]("λJ:set(A). J ⊆ R.carrier"))),
					)
				})
			cosetTransport := ctx.Lemma(Statement{
				Binders: "∀R:ring_ops(A). ∀T:ring_ops(B). ∀u:(A → B). ∀I:set(A).",
				Hypotheses: []string{
					"ring_isomorphism(R, T, u)",
					"I ⊆ R.carrier",
				},
				Conclusion: "injective_on(left_cosets(R.add, R.carrier, I), «imageOfSet») ∧ " +
					"image(«imageOfSet», left_cosets(R.add, R.carrier, I)) = «targetCosets»",
				Abbrev: Abbrev{
					{Name: "targetCosets", Text: "left_cosets(T.add, T.carrier, image(u, I))"},
				},
			},
				func(
					a *Argument,
					R *Expr[RingOps[A]],
					T *Expr[RingOps[B]],
					u *Arrow[A, B],
					I *Expr[Set[A]],
					isomorphism, idealInCarrier Fact,
				) {
					sourceCarrier := a.TermAs[Set[A]]("R.carrier")
					imageOfSet := a.TermAs[Fun[Set[A], Set[B]]]("«imageOfSet»")
					imageOfI := a.TermAs[Set[B]]("«imageOfSet»(I)")
					sourceCoset := a.TermAs[Fun[A, Set[A]]]("λx:A. left_coset(R.add, x, I)")
					targetCoset := a.TermAs[Fun[B, Set[B]]]("λy:B. left_coset(T.add, y, «imageOfSet»(I))")
					mapData := a.Have(
						"read the isomorphism on the carrier of the ring",
						"ring_homomorphism(R, T, u) ∧ injective_on(R.carrier, u) ∧ «imageOfSet»(R.carrier) = T.carrier",
						By(isomorphism, ring_homomorphism.RingIsomorphismDef.At(R, T, u)),
					)
					idealInTarget := a.Have(
						"the image ideal is contained in the target carrier",
						"«imageOfSet»(I) ⊆ T.carrier",
						By(Normalized, idealInCarrier, mapData, set_image.ImageSubset.At(u, I, sourceCarrier)),
					)
					sourceDescription := a.Have(
						"represent the source cosets by elements of the source ring",
						"left_cosets(R.add, R.carrier, I) = image(λx:A. left_coset(R.add, x, I), R.carrier) ∧ "+
							"(∀X:set(A). X ∈ left_cosets(R.add, R.carrier, I) ⇒ X ⊆ R.carrier)",
						By(
							mapData,
							idealInCarrier,
							ring_homomorphism.Source.At(R, T, u),
							At(ctx.AtTypeVars(cosetDescription, TypeBinder.BindA[A]()), R, I)),
					)
					targetDescription := a.Have(
						"represent the target cosets by elements of the target ring",
						"«targetCosets» = image(λy:B. left_coset(T.add, y, «imageOfSet»(I)), T.carrier)",
						By(
							mapData,
							idealInTarget,
							ring_homomorphism.Target.At(R, T, u),
							At(ctx.AtTypeVars(cosetDescription, TypeBinder.BindA[B]()), T, imageOfI)),
					)
					mapOneCoset := a.Have(
						"mapping a coset commutes with taking the coset of its image",
						Statement{
							Binders: "∀x:A.",
							Hypotheses: []string{
								"x ∈ R.carrier",
							},
							Conclusion: "«imageOfSet»(left_coset(R.add, x, I)) = left_coset(T.add, u(x), «imageOfSet»(I))",
						},
						Derive(func(b *Argument) {
							x := b.FixAs[A]("x")
							inSource := b.Assume()
							sourceTranslation := b.TermAs[Fun[A, A]]("λy:A. R.add(x, y)")
							targetTranslation := b.TermAs[Fun[B, B]]("λy:B. T.add(u(x), y)")
							additionPreserved := b.Have(
								"the two coset maps agree at each element of the ideal",
								"∀y:A. y ∈ I ⇒ u(R.add(x, y)) = T.add(u(x), u(y))",
								By(
									inSource,
									idealInCarrier,
									mapData,
									At(ring_homomorphism.MapAdd.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[B]()), R, T, u, x),
									set_basic.SubsetDef.At(I, sourceCarrier)),
							)
							singleCosetImage := b.Have(
								"the two maps give the same translated set",
								"image(λy:A. u(R.add(x, y)), I) = image(λy:A. T.add(u(x), u(y)), I)",
								By(additionPreserved, set_image.ImageCongruence),
							)
							b.Show(
								"the two coset descriptions give the same image",
								By(
									singleCosetImage,
									group.LeftCosetDef.At(b.TermAs[Op[A]]("R.add"), x, I),
									group.LeftCosetDef.At(b.TermAs[Op[B]]("T.add"), u.Apply(x), imageOfI),
									set_image.ImageCompose.At(u, sourceTranslation, I),
									functions.ComposeApply.At(u, sourceTranslation),
									set_image.ImageCompose.At(targetTranslation, u, I),
									functions.ComposeApply.At(targetTranslation, u)),
							)
						}),
					)
					cosetImage := a.Have(
						"every target coset is the image of a source coset",
						"image(«imageOfSet», left_cosets(R.add, R.carrier, I)) = «targetCosets»",
						Derive(func(step *Argument) {
							sameCosetImages := step.Have(
								"the two coset maps have the same image",
								"image(λx:A. image(u, left_coset(R.add, x, I)), R.carrier) = "+
									"image(λx:A. left_coset(T.add, u(x), image(u, I)), R.carrier)",
								By(mapOneCoset, set_image.ImageCongruence))
							step.Show(
								"the image families of cosets correspond under the isomorphism",
								By(
									sourceDescription,
									targetDescription,
									sameCosetImages,
									mapData,
									set_image.ImageCompose.At(imageOfSet, sourceCoset, sourceCarrier),
									functions.ComposeApply.At(imageOfSet, sourceCoset),
									set_image.ImageCompose.At(targetCoset, u, sourceCarrier),
									functions.ComposeApply.At(targetCoset, u)))
						}),
					)
					cosetInjective := a.Have(
						"distinct source cosets have distinct images",
						"injective_on(left_cosets(R.add, R.carrier, I), «imageOfSet»)",
						By(
							Normalized,
							sourceDescription,
							mapData,
							set_image.InjectiveOnImage.At(u, sourceCarrier),
							functions.InjectiveOnDef.At(a.TermAs[Set[Set[A]]]("left_cosets(R.add, R.carrier, I)"), imageOfSet)),
					)
					a.Show(
						"the induced coset map is a bijection",
						By(cosetInjective, cosetImage),
					)
				})
			return ctx.Theorem(headline,
				func(
					a *Argument,
					F *Expr[FieldOps[A]],
					G *Expr[FieldOps[B]],
					u *Arrow[A, B],
					I *Expr[Set[A]],
					sourceField, targetField, isomorphism, ideal, nonzero Fact,
				) {
					sourceIntegerRing := a.TermAs[RingOps[A]]("nf_integers(F)")
					targetIntegerRing := a.TermAs[RingOps[B]]("nf_integers(G)")
					imageOfI := a.TermAs[Set[B]]("«imageOfSet»(I)")
					integerIsomorphism := a.Have(
						"restrict the isomorphism to the integer rings",
						"ring_isomorphism(nf_integers(F), nf_integers(G), u)",
						By(sourceField, targetField, isomorphism, IntegerRingTransport.At(F, G, u)),
					)
					idealImage := a.Have(
						"the image is a nonzero ideal of the target integer ring",
						"ring_ideal(nf_integers(G), «imageOfSet»(I)) ∧ «imageOfSet»(I) ≠ {G.zero}",
						By(
							integerIsomorphism,
							ideal,
							nonzero,
							IntegerRingProjections.At(F),
							IntegerRingProjections.At(G),
							At(
								ctx.AtTypeVars(nonzeroIdealImage, TypeBinder.BindA[A](), TypeBinder.BindB[B]()),
								sourceIntegerRing,
								targetIntegerRing,
								u,
								I)),
					)
					finiteCosets := a.Have(
						"the source ideal has finite index",
						"finite(«idealCosetsF»)",
						By(
							sourceField,
							ideal,
							nonzero,
							At(ctx.AtTypeVars(NumberFieldRationalExtension, TypeBinder.BindA[A]()), F),
							NfIntegersDef.At(F),
							IntegerRingProjections.At(F),
							ring_of_integers.NonzeroIdealFiniteIndex.At(F, I)),
					)
					cosetBijection := a.Have(
						"the induced map on cosets is a bijection",
						"injective_on(«idealCosetsF», «imageOfSet») ∧ image(«imageOfSet», «idealCosetsF») = «idealCosetsG»",
						By(
							integerIsomorphism,
							ideal,
							ring_ideal.IdealSubset.At(sourceIntegerRing, I),
							At(
								ctx.AtTypeVars(cosetTransport, TypeBinder.BindA[A](), TypeBinder.BindB[B]()),
								sourceIntegerRing,
								targetIntegerRing,
								u,
								I)),
					)
					sameIndex := a.Have(
						"the coset bijection preserves the index",
						"card(«idealCosetsF») = card(«idealCosetsG»)",
						By(
							finiteCosets,
							cosetBijection,
							cardinality.CardImageInj.At(
								a.TermAs[Fun[Set[A], Set[B]]]("«imageOfSet»"),
								a.TermAs[Set[Set[A]]]("«idealCosetsF»"))),
					)
					a.Show(
						"the image is an ideal with the same index",
						By(
							idealImage,
							sameIndex,
							ideal_norm.NumberIdealNormAsIdealIndex.At(a.TermAs[RingOps[A]]("field_ring(F)"), I),
							ideal_norm.NumberIdealNormAsIdealIndex.At(a.TermAs[RingOps[B]]("field_ring(G)"), imageOfI),
							NfIntegersDef.At(F),
							NfIntegersDef.At(G),
							quotient_ring.IdealIndexDef.At(sourceIntegerRing, I),
							quotient_ring.IdealIndexDef.At(targetIntegerRing, imageOfI)),
					)
				})
		}),
})}

// FixedNormIdealsFinite — a number field has finitely many nonzero integral ideals of each
// norm: they are among the finitely many of norm at most n.
var FixedNormIdealsFinite = fixedNormIdealsFiniteThm{family.Add(registry.ProofEntry{
	Name: "FixedNormIdealsFinite",
	Key:  "prop_e8d52f92fe1275ad",
	Build: family.Theorem(Statement{
		Binders: "∀F:field_ops(A). ∀n:num.",
		Hypotheses: []string{
			"number_field(F)",
		},
		Conclusion: "finite(nf_ideals(F, n))",
		Abbrev: Abbrev{
			{Name: "boundedIdeals", Text: "{I:set(A) | " +
				"    ring_ideal(nf_integers(F), I) ∧ I ≠ {F.zero} ∧ number_ideal_norm(field_ring(F), I) ≤ n}"},
		},
	},
		func(a *Argument, F *Expr[FieldOps[A]], n *Expr[Nat], numberField Fact) {
			boundedNorm := a.Have(
				"only finitely many nonzero ideals have norm at most n",
				"finite(«boundedIdeals»)",
				By(
					numberField,
					number_field.NumberFieldDef.At(F),
					NfIntegersDef.At(F),
					ideal_norm.BoundedNormIdealsFinite.At(F, n)),
			)
			normBound := a.Have(
				"an ideal of norm n has norm at most n",
				"nf_ideals(F, n) ⊆ «boundedIdeals»",
				BySets(NfIdealsDef.At(F, n), nat_order.LessEqRefl.At(n)),
			)
			a.Show(
				"so the ideals of norm n form a finite set",
				By(boundedNorm, normBound, finite_set.FiniteSubset.Inst[Set[A]]()),
			)
		}),
})}

// NormIdealCount matches integral ideals of any given norm across a number-field isomorphism and preserves their number.
var NormIdealCount = normIdealCountThm{family.Add(registry.ProofEntry{
	Name: "NormIdealCount",
	Key:  "prop_9a25df9265820e61",
	Build: family.Sections(Statement{
		Binders: "∀F:field_ops(A). ∀G:field_ops(B). ∀u:(A → B). ∀n:num.",
		Hypotheses: []string{
			"number_field(F)",
			"number_field(G)",
			"ring_isomorphism(field_ring(F), field_ring(G), u)",
		},
		Conclusion: "image(«imageOfSet», nf_ideals(F, n)) = nf_ideals(G, n) ∧ " +
			"card(nf_ideals(F, n)) = card(nf_ideals(G, n))",
		Abbrev: Abbrev{
			{Name: "imageOfSet", Text: "λJ:set(A). image(u, J)"},
			{Name: "inverseMap", Text: "inverse_on(field_ring(F).carrier, u)"},
			{Name: "targetIntegers", Text: "ring_of_integers(field_ring(G))"},
		},
	},
		func(ctx *Script, headline string) *GoalStackNode {
			normIdealMembership := ctx.Lemma("∀F:field_ops(A). ∀n:num. ∀I:set(A). "+
				"    I ∈ nf_ideals(F, n) ⇔ "+
				"    ring_ideal(nf_integers(F), I) ∧ I ≠ {F.zero} ∧ number_ideal_norm(field_ring(F), I) = n",
				func(a *Argument, F *Expr[FieldOps[A]], n *Expr[Nat], I *Expr[Set[A]]) {
					a.Show(
						"read the ideal and norm conditions",
						BySets(NfIdealsDef.At(F, n)),
					)
				})
			return ctx.Theorem(headline,
				func(
					a *Argument,
					F *Expr[FieldOps[A]],
					G *Expr[FieldOps[B]],
					u *Arrow[A, B],
					n *Expr[Nat],
					sourceField, targetField, isomorphism Fact,
				) {
					sourceRing := a.TermAs[RingOps[A]]("field_ring(F)")
					targetRing := a.TermAs[RingOps[B]]("field_ring(G)")
					sourceIntegerRing := a.TermAs[RingOps[A]]("nf_integers(F)")
					targetIntegerRing := a.TermAs[RingOps[B]]("nf_integers(G)")
					imageOfSet := a.TermAs[Fun[Set[A], Set[B]]]("«imageOfSet»")
					inverse := a.TermAs[Fun[B, A]]("«inverseMap»")
					sourceIdeals := a.TermAs[Set[Set[A]]]("nf_ideals(F, n)")
					targetIdeals := a.TermAs[Set[Set[B]]]("nf_ideals(G, n)")
					imageIdeals := a.TermAs[Set[Set[B]]]("image(«imageOfSet», nf_ideals(F, n))")
					forwardNorm := a.Have(
						"the image of any source ideal of this norm has the same norm",
						"∀I:set(A). I ∈ nf_ideals(F, n) ⇒ «imageOfSet»(I) ∈ nf_ideals(G, n)",
						Derive(func(point *Argument) {
							I := point.FixAs[Set[A]]("I")
							atSourceNorm := point.Assume()
							point.Show(
								"the image ideal has the same norm",
								By(
									atSourceNorm,
									sourceField,
									targetField,
									isomorphism,
									At(ctx.AtTypeVars(normIdealMembership, TypeBinder.BindA[A]()), F, n, I),
									IdealNormTransport.At(F, G, u, I),
									At(
										ctx.AtTypeVars(normIdealMembership, TypeBinder.BindA[B]()),
										G,
										n,
										point.TermAs[Set[B]]("«imageOfSet»(I)"))))
						}),
					)
					sourceIncluded := a.Have(
						"every image ideal belongs to the target collection",
						"image(«imageOfSet», nf_ideals(F, n)) ⊆ nf_ideals(G, n)",
						By(forwardNorm, set_image.ImageSubsetIff.At(imageOfSet, sourceIdeals, targetIdeals)),
					)
					inverseIsomorphism := a.Have(
						"the inverse is an isomorphism in the other direction",
						"ring_isomorphism(field_ring(G), field_ring(F), «inverseMap»)",
						By(isomorphism, ring_homomorphism.IsomorphismInverse.At(sourceRing, targetRing, u)),
					)
					ontoCarrier := a.Have(
						"the field isomorphism maps onto the target carrier",
						"image(u, field_ring(F).carrier) = field_ring(G).carrier",
						By(isomorphism, ring_homomorphism.RingIsomorphismDef.At(sourceRing, targetRing, u)),
					)
					reverseNorm := a.Have(
						"every target ideal is the image of an ideal of the same norm",
						"∀J:set(B). J ∈ nf_ideals(G, n) ⇒ J ∈ image(«imageOfSet», nf_ideals(F, n))",
						Derive(func(b *Argument) {
							J := b.FixAs[Set[B]]("J")
							atTargetNorm := b.Assume()
							preimage := b.TermAs[Set[A]]("image(«inverseMap», J)")
							targetIntegers := b.TermAs[Set[B]]("«targetIntegers»")
							preimageAtNorm := b.Have(
								"the inverse map preserves the ideal norm",
								"image(«inverseMap», J) ∈ nf_ideals(F, n)",
								By(
									atTargetNorm,
									sourceField,
									targetField,
									inverseIsomorphism,
									At(ctx.AtTypeVars(normIdealMembership, TypeBinder.BindA[B]()), G, n, J),
									IdealNormTransport.At(G, F, inverse, J),
									At(ctx.AtTypeVars(normIdealMembership, TypeBinder.BindA[A]()), F, n, preimage)),
							)
							idealInTarget := b.Have(
								"the target ideal is contained in the target field",
								"J ⊆ field_ring(G).carrier",
								BySets(
									atTargetNorm,
									targetField,
									At(ctx.AtTypeVars(normIdealMembership, TypeBinder.BindA[B]()), G, n, J),
									ring_ideal.IdealSubset.At(targetIntegerRing, J),
									NfIntegersDef.At(G),
									module_record.RestrictRingDef.At(targetRing, targetIntegers),
									number_field.NumberFieldDef.At(G),
									integral_closure.IntegralClosureSubring.At(G),
									comm_ring.SubringSubset.At(targetRing, targetIntegers)),
							)
							rightInverse := b.Have(
								"the inverse is a right inverse of u on the target field",
								"∀y:B. y ∈ field_ring(G).carrier ⇒ u(«inverseMap»(y)) = y",
								Derive(func(step *Argument) {
									y := step.FixAs[B]("y")
									inTarget := step.Assume()
									step.Show(
										"u takes the inverse image of y back to y",
										By(
											Normalized,
											ontoCarrier,
											inTarget,
											functions.InverseOnRight.At(step.TermAs[Set[A]]("field_ring(F).carrier"), u, y)))
								}),
							)
							idealRecovered := b.Have(
								"applying the forward map recovers the target ideal",
								"«imageOfSet»(image(«inverseMap», J)) = J",
								By(
									rightInverse,
									idealInTarget,
									set_image.ImageLeftInverse.At(inverse, u, b.TermAs[Set[B]]("field_ring(G).carrier"), J)),
							)
							b.Show(
								"the recovered target ideal belongs to the image",
								By(
									Normalized,
									preimageAtNorm,
									idealRecovered,
									set_image.FunInImage.At(imageOfSet, sourceIdeals, preimage)),
							)
						}),
					)
					imageEquality := a.Have(
						"the sets of ideals correspond under the isomorphism",
						"image(«imageOfSet», nf_ideals(F, n)) = nf_ideals(G, n)",
						By(
							sourceIncluded,
							reverseNorm,
							set_basic.SubsetDef.At(targetIdeals, imageIdeals),
							set_order.SubsetAntisym.At(imageIdeals, targetIdeals)),
					)
					idealsInjective := a.Have(
						"distinct source ideals have distinct images",
						"injective_on(nf_ideals(F, n), «imageOfSet»)",
						Derive(func(b *Argument) {
							idealsInIntegers := b.Have(
								"each source ideal lies in its integer ring",
								"∀I:set(A). I ∈ nf_ideals(F, n) ⇒ I ⊆ nf_integers(F).carrier",
								Derive(func(point *Argument) {
									I := point.FixAs[Set[A]]("I")
									idealAtNorm := point.Assume()
									point.Show(
										"each ideal lies in the ring of integers",
										By(
											idealAtNorm,
											At(ctx.AtTypeVars(normIdealMembership, TypeBinder.BindA[A]()), F, n, I),
											ring_ideal.IdealSubset.At(sourceIntegerRing, I)))
								}),
							)
							integerInjective := b.Have(
								"the map is injective on the source integer ring",
								"injective_on(nf_integers(F).carrier, u)",
								By(
									sourceField,
									targetField,
									isomorphism,
									IntegerRingTransport.At(F, G, u),
									ring_homomorphism.RingIsomorphismDef.At(sourceIntegerRing, targetIntegerRing, u)),
							)
							b.Show(
								"injectivity on the source integers distinguishes the images of their ideals",
								By(
									Normalized,
									idealsInIntegers,
									integerInjective,
									functions.InjectiveOnDef.At(sourceIdeals, imageOfSet),
									set_image.InjectiveOnImage.At(u, b.TermAs[Set[A]]("nf_integers(F).carrier"))),
							)
						}),
					)
					a.Show(
						"the image map preserves the number of ideals of this norm",
						By(
							imageEquality,
							idealsInjective,
							sourceField,
							At(ctx.AtTypeVars(FixedNormIdealsFinite, TypeBinder.BindA[A]()), F, n),
							cardinality.CardImageInj.At(imageOfSet, sourceIdeals)),
					)
				})
		}),
})}
