package separable_trace_norm

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/algebraic_closure"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/algebraic_element"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field_automorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field_extension"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field_norm"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field_trace"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/symmetric_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/registry"
)

// CharacteristicZeroAlongEmbedding — a field that receives a ring homomorphism from a field
// of characteristic zero has characteristic zero: the homomorphism sends each numeral to the
// numeral, and a homomorphism of fields is injective, so no positive numeral becomes zero.
var CharacteristicZeroAlongEmbedding = characteristicZeroAlongEmbeddingThm{family.Add(registry.ProofEntry{
	Name: "CharacteristicZeroAlongEmbedding",
	Key:  "prop_f750b4d0a3fd606a",
	Build: family.Theorem(Statement{
		Binders: "∀F:field_ops(A). ∀E:field_ops(B). ∀u:(A → B).",
		Hypotheses: []string{
			"field_on(F)",
			"field_on(E)",
			"ring_homomorphism(field_ring(F), field_ring(E), u)",
			"characteristic_zero(field_ring(F))",
		},
		Conclusion: "characteristic_zero(field_ring(E))",
	},
		func(
			a *Argument,
			F *Expr[FieldOps[A]],
			E *Expr[FieldOps[B]],
			u *Arrow[A, B],
			sourceField, targetField, hom, characteristic Fact,
		) {
			sourceRing := ring_homomorphism.Source.Read(hom)
			sourceOps := a.TermAs[module_record.RingOps[A]]("field_ring(F)")
			one := a.TermAs[A]("field_ring(F).one")
			a.Do(Simp(Fwd(ring.CharacteristicZeroDef)))
			n := a.FixAs[Nat]("n")
			positive := a.Assume()
			numeral := a.TermAs[A]("monoid_pow(field_ring(F).add, field_ring(F).zero, field_ring(F).one, n)")
			a.Show(
				"the image of a nonzero numeral is nonzero",
				By(
					comm_ring.OneIn.Read(sourceRing),
					characteristic,
					sourceField,
					targetField,
					positive,
					ring.CharacteristicZeroDef.At(sourceOps),
					ring_homomorphism.FieldHomomorphismInjective.At(F, E, u),
					At(comm_monoid.PowIn.Read(comm_ring.AddMonoidOn.Read(sourceRing)), one, n),
					At(ring_homomorphism.ZeroIffImageZero.Read(hom), numeral),
					At(ring_homomorphism.RingMapNumeral.Read(hom), n)))
		}),
})}

// TraceNormInBase — the trace and the norm of an element of a finite extension lie in the
// base field: the trace is a linear map into the base, and the norm is the determinant of the
// multiplication matrix in a basis over the base.
var TraceNormInBase = traceNormInBaseThm{family.Add(registry.ProofEntry{
	Name: "TraceNormInBase",
	Key:  "prop_be0a330f074154aa",
	Build: family.Theorem(Statement{
		Binders: "∀L:field_ops(A). ∀S:set(A). ∀x:A.",
		Hypotheses: []string{
			"field_on(L)",
			"subfield(L, S)",
			"finite_extension(L, S, L.carrier)",
			"x ∈ L.carrier",
		},
		Conclusion: "field_trace(L, S, x) ∈ S ∧ field_norm(field_ring(L), S, x) ∈ S",
	},
		func(
			a *Argument,
			L *Expr[FieldOps[A]],
			S *Expr[Set[A]],
			x *Expr[A],
			fieldL, subfield, finite, inL Fact,
		) {
			source := a.TermAs[module_record.RingOps[A]]("field_ring(L)")
			regular := a.TermAs[module_record.ModuleOps[A, A]]("regular_module(field_ring(L))")
			carrier := a.TermAs[Set[A]]("L.carrier")
			degree := a.TermAs[Nat]("extension_degree(L, S, L.carrier)")
			moduleCarrier := a.Have(
				"the regular module has the field carrier",
				"regular_module(field_ring(L)).carrier = L.carrier",
				By(
					module_record.RegularModuleDef.At(source),
					field.FieldRingDef.At(L),
					module_record.RingCarrierDef,
					module_record.ModCarrierDef))
			a.Do(SplitConj(
				Case(
					"linearity puts the trace in the base field",
					Derive(func(b *Argument) {
						linear := b.Have(
							"trace maps the regular module into the base field",
							"module_homomorphism(restrict_ring(field_ring(L), S), "+
								"    regular_module(field_ring(L)), "+
								"    restrict_module(regular_module(field_ring(L)), S), "+
								"    λz:A. field_trace(L, S, z))",
							By(fieldL, subfield, finite, field_trace.FieldTraceLinear.At(L, S)))
						b.Show(
							"the trace belongs to S",
							By(
								inL,
								moduleCarrier,
								At(module_homomorphism.HomIn.Read(linear), x),
								module_record.RestrictModuleFields.At(regular, S)))
					})),
				Case(
					"the determinant puts the norm in the base field",
					Derive(func(b *Argument) {
						basis, indexed := b.ObtainAs[Fun[Nat, A]](
							"choose an indexed basis over S",
							"∃e:(num → A). "+
								"    indexed_module_basis(restrict_ring(field_ring(L), S), "+
								"        regular_module(field_ring(L)), "+
								"        extension_degree(L, S, L.carrier), "+
								"        e)",
							By(
								Normalized,
								fieldL,
								subfield,
								finite,
								moduleCarrier,
								field_extension.DegreeIndexedBasis.At(L, S, carrier),
								field.CarrierSubfield,
								field.SubfieldSubset,
								module_record.RestrictModuleCarrier.At(regular)))
						b.Show(
							"the norm belongs to S",
							By(fieldL, subfield, inL, indexed, field_norm.FieldNormFromBasis.At(L, S, x, degree, basis)))
					}))))
		}),
})}

// RelativeTraceNormValues — the relative trace and the relative norm of an element of E lie in
// F, and u carries them to the trace and the norm of the element over the image of F: the trace
// and the norm over that image lie in it, and the relative values are their preimages under u.
var RelativeTraceNormValues = relativeTraceNormValuesThm{family.Add(registry.ProofEntry{
	Name: "RelativeTraceNormValues",
	Key:  "prop_7f6567969ed136ab",
	Build: family.Theorem(Statement{
		Binders: "∀F:field_ops(A). ∀E:field_ops(B). ∀u:(A → B). ∀x:B.",
		Hypotheses: []string{
			"trace_base_map(F, E, u)",
			"x ∈ E.carrier",
		},
		Conclusion: "relative_trace(F, E, u, x) ∈ F.carrier ∧ " +
			"u(relative_trace(F, E, u, x)) = field_trace(E, image(u, F.carrier), x) ∧ " +
			"relative_norm(F, E, u, x) ∈ F.carrier ∧ " +
			"u(relative_norm(F, E, u, x)) = field_norm(field_ring(E), image(u, F.carrier), x)",
	},
		func(
			a *Argument,
			F *Expr[FieldOps[A]],
			E *Expr[FieldOps[B]],
			u *Arrow[A, B],
			x *Expr[B],
			baseMap, inE Fact,
		) {
			imageBase := a.TermAs[Set[B]]("image(u, F.carrier)")
			carrier := a.TermAs[Set[A]]("F.carrier")
			trace := a.TermAs[B]("field_trace(E, image(u, F.carrier), x)")
			norm := a.TermAs[B]("field_norm(field_ring(E), image(u, F.carrier), x)")
			values := a.Have(
				"absolute trace and norm lie in the image of F",
				"field_trace(E, image(u, F.carrier), x) ∈ image(u, F.carrier) ∧ "+
					"field_norm(field_ring(E), image(u, F.carrier), x) ∈ image(u, F.carrier)",
				By(
					baseMap,
					inE,
					TraceBaseMapDef.At(F, E, u),
					ring_homomorphism.ImageSubfield.At(F, E, u),
					TraceNormInBase.At(E, imageBase, x)))
			a.Show(
				"the chosen preimages lie in F and recover the original values",
				By(
					values,
					RelativeTraceDef.At(F, E, u, x),
					RelativeNormDef.At(F, E, u, x),
					functions.InverseOnIn.At(carrier, u, trace),
					functions.InverseOnIn.At(carrier, u, norm),
					functions.InverseOnRight.At(carrier, u, trace),
					functions.InverseOnRight.At(carrier, u, norm)))
		}),
})}

// TraceNormIsomorphism — an isomorphism of fields j from F onto E carries the trace and the
// norm of x over a subfield S to the trace and the norm of j(x) over j(S). In an algebraic
// closure of E, pulling back along j matches the embeddings of E over j(S) one for one with
// those of F over S, so the sums and the products of their values agree, and the embedding
// into the closure cancels.
var TraceNormIsomorphism = traceNormIsomorphismThm{family.Add(registry.ProofEntry{
	Name: "TraceNormIsomorphism",
	Key:  "prop_493f4bba7cca7608",
	Build: family.Sections(Statement{
		Binders: "∀F:field_ops(A). ∀E:field_ops(B). ∀S:set(A). ∀j:(A → B). ∀x:A.",
		Hypotheses: []string{
			"field_on(F)",
			"field_on(E)",
			"characteristic_zero(field_ring(F))",
			"subfield(F, S)",
			"finite_extension(F, S, F.carrier)",
			"ring_isomorphism(field_ring(F), field_ring(E), j)",
			"x ∈ F.carrier",
		},
		Conclusion: "j(field_trace(F, S, x)) = field_trace(E, image(j, S), j(x)) ∧ " +
			"j(field_norm(field_ring(F), S, x)) = field_norm(field_ring(E), image(j, S), j(x))",
	},
		func(ctx *Script, headline string) *GoalStackNode {
			pullbackEmbedding := ctx.Lemma(Statement{
				Binders: "∀F:field_ops(A). " +
					"∀E:field_ops(B). " +
					"∀O:field_ops(C). " +
					"∀u:(A → B). " +
					"∀S:set(A). " +
					"∀p:(A → C). " +
					"∀q f:(B → C).",
				Hypotheses: []string{
					"ring_homomorphism(field_ring(F), field_ring(E), u)",
					"S ⊆ F.carrier",
					"∀x:A. x ∈ S ⇒ q(u(x)) = p(x)",
					"f ∈ separable_embeddings(E, O, image(u, S), q)",
				},
				Conclusion: "normalize_on(F.carrier, O.zero, λx:A. f(u(x))) ∈ separable_embeddings(F, O, S, p)",
			},
				func(
					a *Argument,
					F *Expr[FieldOps[A]],
					E *Expr[FieldOps[B]],
					O *Expr[FieldOps[C]],
					u *Arrow[A, B],
					S *Expr[Set[A]],
					p *Arrow[A, C],
					q, f *Arrow[B, C],
					hom, within, extendsBase, embedding Fact,
				) {
					ringF := a.TermAs[module_record.RingOps[A]]("field_ring(F)")
					ringE := a.TermAs[module_record.RingOps[B]]("field_ring(E)")
					ringO := a.TermAs[module_record.RingOps[C]]("field_ring(O)")
					originalEmbedding := a.Have(
						"the target embedding preserves operations and extends the base map",
						"ring_homomorphism(field_ring(E), field_ring(O), f) ∧ (∀y:B. y ∈ image(u, S) ⇒ f(y) = q(y))",
						BySets(embedding, SeparableEmbeddingsDef.At(E, O, a.TermAs[Set[B]]("image(u, S)"), q)),
					)
					pullbackHom := a.Have(
						"the normalized composite is still a ring homomorphism",
						"ring_homomorphism(field_ring(F), field_ring(O), normalize_on(F.carrier, O.zero, λx:A. f(u(x))))",
						By(
							hom,
							originalEmbedding,
							ring_homomorphism.RingHomCompose.At(ringF, ringE, ringO, u, f),
							ring_homomorphism.RingHomNormalize.At(
								ringF,
								ringO,
								a.TermAs[C]("O.zero"),
								a.TermAs[Fun[A, C]]("λx:A. f(u(x))")),
							field.FieldRingDef.At(F),
							module_record.RingCarrierDef),
					)
					agreesOnBase := a.Have(
						"the normalized composite extends the original base map",
						"∀x:A. x ∈ S ⇒ normalize_on(F.carrier, O.zero, λx:A. f(u(x)), x) = p(x)",
						BySets(
							within,
							extendsBase,
							originalEmbedding,
							At(
								functions.NormalizeOnIn.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[C]()),
								a.TermAs[Set[A]]("F.carrier"),
								a.TermAs[C]("O.zero"),
								a.TermAs[Fun[A, C]]("λx:A. f(u(x))"))),
					)
					a.Show(
						"the pullback preserves the embedding conditions",
						BySets(
							pullbackHom,
							agreesOnBase,
							At(
								functions.NormalizeOnOut.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[C]()),
								a.TermAs[Set[A]]("F.carrier"),
								a.TermAs[C]("O.zero"),
								a.TermAs[Fun[A, C]]("λx:A. f(u(x))")),
							SeparableEmbeddingsDef.At(F, O, S, p)),
					)
				})
			normalizedMapsAgree := ctx.Lemma(Statement{
				Binders: "∀S:set(A). ∀T:set(B). ∀u:(A → B). ∀e:C. ∀f g:(B → C).",
				Hypotheses: []string{
					"image(u, S) = T",
					"∀y:B. y ∉ T ⇒ f(y) = e",
					"∀y:B. y ∉ T ⇒ g(y) = e",
					"normalize_on(S, e, λx:A. f(u(x))) = normalize_on(S, e, λx:A. g(u(x)))",
				},
				Conclusion: "f = g",
			},
				func(
					a *Argument,
					S *Expr[Set[A]],
					T *Expr[Set[B]],
					u *Arrow[A, B],
					e *Expr[C],
					f, g *Arrow[B, C],
					image, fOff, gOff, samePullbacks Fact,
				) {
					agrees := a.Have(
						"equal pullbacks agree at every source point",
						"∀x:A. x ∈ S ⇒ f(u(x)) = g(u(x))",
						By(
							samePullbacks,
							functions.NormalizeOnEqIff.At(S, e,
								a.TermAs[Fun[A, C]]("λx:A. f(u(x))"),
								a.TermAs[Fun[A, C]]("λx:A. g(u(x))"))))
					a.Do(Funext())
					a.FixAs[B]("y")
					a.Show(
						"the image is T and both maps have the same value off T",
						BySets(image, fOff, gOff, agrees))
				})
			reindexFold := ctx.Lemma(Statement{
				Binders: "∀c:set(C). " +
					"∀op:(C → C → C). " +
					"∀e:C. " +
					"∀S:set(A). " +
					"∀T:set(B). " +
					"∀k:(A → B). " +
					"∀f:(B → C). " +
					"∀g:(A → C).",
				Hypotheses: []string{
					"comm_monoid_on(c, op, e)",
					"finite(S)",
					"injective_on(S, k)",
					"image(k, S) = T",
					"∀a:A. a ∈ S ⇒ f(k(a)) = g(a) ∧ g(a) ∈ c",
				},
				Conclusion: "module_sum(op, e, T, f) = module_sum(op, e, S, g)",
			},
				func(
					a *Argument,
					c *Expr[Set[C]],
					op *Arrow2[C, C, C],
					e *Expr[C],
					S *Expr[Set[A]],
					T *Expr[Set[B]],
					k *Arrow[A, B],
					f *Arrow[B, C],
					g *Arrow[A, C],
					monoid, finiteS, injective, image, terms Fact,
				) {
					a.Show(
						"reindex the fold along the bijection",
						By(
							image,
							finiteS,
							injective,
							terms,
							At(finite_sum.ModuleSumImage.Read(monoid), S, k, f),
							finite_sum.ModuleSumCongruence.At(op, e, S, a.TermAs[Fun[A, C]]("λa:A. f(k(a))"), g)),
					)
				})
			imageExtensionData := ctx.Lemma(Statement{
				Binders: "∀F:field_ops(A). ∀E:field_ops(B). ∀S:set(A). ∀j:(A → B).",
				Hypotheses: []string{
					"field_on(F)",
					"field_on(E)",
					"subfield(F, S)",
					"finite_extension(F, S, F.carrier)",
					"ring_isomorphism(field_ring(F), field_ring(E), j)",
				},
				Conclusion: "ring_homomorphism(field_ring(F), field_ring(E), j) ∧ " +
					"injective_on(F.carrier, j) ∧ " +
					"image(j, F.carrier) = E.carrier ∧ " +
					"subfield(E, image(j, S)) ∧ " +
					"finite_extension(E, image(j, S), E.carrier) ∧ " +
					"extension_degree(E, image(j, S), E.carrier) = extension_degree(F, S, F.carrier)",
			},
				func(
					a *Argument,
					F *Expr[FieldOps[A]],
					E *Expr[FieldOps[B]],
					S *Expr[Set[A]],
					j *Arrow[A, B],
					fieldF, fieldE, subfield, finite, iso Fact,
				) {
					isomorphism := a.Have(
						"j is a ring homomorphism and a bijection on the carriers",
						"ring_homomorphism(field_ring(F), field_ring(E), j) ∧ "+
							"injective_on(F.carrier, j) ∧ "+
							"image(j, F.carrier) = E.carrier",
						By(
							iso,
							ring_homomorphism.RingIsomorphismDef.At(
								a.TermAs[module_record.RingOps[A]]("field_ring(F)"),
								a.TermAs[module_record.RingOps[B]]("field_ring(E)"),
								j),
							field.FieldRingDef.At(F),
							field.FieldRingDef.At(E),
							module_record.RingCarrierDef),
					)
					baseWithin := a.Have(
						"the base subfield lies in F",
						"S ⊆ F.carrier",
						By(subfield, field.SubfieldSubset.At(F, S)),
					)
					a.Show(
						"transport finiteness and degree through the embedding",
						By(
							Normalized,
							fieldF,
							fieldE,
							subfield,
							finite,
							isomorphism,
							baseWithin,
							algebraic_element.FieldEmbeddingSubfieldsAdjoin.At(F, E, j),
							field.CarrierSubfield.At(F),
							algebraic_element.FieldEmbeddingFiniteDegree.At(F, E, j, S, a.TermAs[Set[A]]("F.carrier"))),
					)
				})
			comparisonInClosure := ctx.Lemma(Statement{
				Binders: "∀F:field_ops(A). " +
					"∀E:field_ops(B). " +
					"∀O:field_ops(C). " +
					"∀S:set(A). " +
					"∀j:(A → B). " +
					"∀w:(B → C). " +
					"∀x:A.",
				Hypotheses: []string{
					"field_on(F)",
					"field_on(E)",
					"characteristic_zero(field_ring(F))",
					"subfield(F, S)",
					"finite_extension(F, S, F.carrier)",
					"ring_isomorphism(field_ring(F), field_ring(E), j)",
					"algebraically_closed_field_on(O)",
					"ring_homomorphism(field_ring(E), field_ring(O), w)",
					"x ∈ F.carrier",
				},
				Conclusion: "w(j(field_trace(F, S, x))) = w(field_trace(E, image(j, S), j(x))) ∧ " +
					"w(j(field_norm(field_ring(F), S, x))) = w(field_norm(field_ring(E), image(j, S), j(x)))",
				Abbrev: Abbrev{
					{Name: "originalEmbeddings", Text: "separable_embeddings(F, O, S, λa:A. w(j(a)))"},
					{Name: "transportedEmbeddings", Text: "separable_embeddings(E, O, image(j, S), w)"},
				},
			},
				func(
					a *Argument,
					F *Expr[FieldOps[A]],
					E *Expr[FieldOps[B]],
					O *Expr[FieldOps[C]],
					S *Expr[Set[A]],
					j *Arrow[A, B],
					w *Arrow[B, C],
					x *Expr[A],
					fieldF, fieldE, characteristic, subfield, finite, iso, closed, wHom, inF Fact,
				) {
					ringF := a.TermAs[module_record.RingOps[A]]("field_ring(F)")
					ringE := a.TermAs[module_record.RingOps[B]]("field_ring(E)")
					ringO := a.TermAs[module_record.RingOps[C]]("field_ring(O)")
					composite := a.TermAs[Fun[A, C]]("λa:A. w(j(a))")
					imageBase := a.TermAs[Set[B]]("image(j, S)")
					original := a.TermAs[Set[Fun[A, C]]]("«originalEmbeddings»")
					transported := a.TermAs[Set[Fun[B, C]]]("«transportedEmbeddings»")
					transportedExtension := a.Have(
						"j maps F onto E and preserves the finite degree over the image base",
						"ring_homomorphism(field_ring(F), field_ring(E), j) ∧ "+
							"image(j, F.carrier) = E.carrier ∧ "+
							"subfield(E, image(j, S)) ∧ "+
							"finite_extension(E, image(j, S), E.carrier) ∧ "+
							"extension_degree(E, image(j, S), E.carrier) = extension_degree(F, S, F.carrier)",
						By(fieldF, fieldE, subfield, finite, iso, At(imageExtensionData, F, E, S, j)),
					)
					targetCharacteristic := a.Have(
						"the target field has characteristic zero",
						"characteristic_zero(field_ring(E))",
						By(
							fieldF,
							fieldE,
							characteristic,
							transportedExtension,
							CharacteristicZeroAlongEmbedding.At(F, E, j)),
					)
					baseWithin := a.Have(
						"the original base lies in F",
						"S ⊆ F.carrier",
						By(subfield, field.SubfieldSubset.At(F, S)),
					)
					sourceBaseMap := a.Have(
						"the composite into the closure restricts to the original base",
						"ring_homomorphism(restrict_ring(field_ring(F), S), field_ring(O), λa:A. w(j(a)))",
						By(
							fieldF,
							subfield,
							wHom,
							transportedExtension,
							ring_homomorphism.RingHomCompose.At(ringF, ringE, ringO, j, w),
							field.SubfieldSubring.At(F, S),
							ring_homomorphism.RingHomRestrictSource.At(ringF, ringO, composite, S)),
					)
					targetBaseMap := a.Have(
						"the closure embedding restricts to the image base",
						"ring_homomorphism(restrict_ring(field_ring(E), image(j, S)), field_ring(O), w)",
						By(
							fieldE,
							wHom,
							transportedExtension,
							field.SubfieldSubring.At(E, imageBase),
							ring_homomorphism.RingHomRestrictSource.At(ringE, ringO, w, imageBase)),
					)
					sourceCount := a.Have(
						"the number of original embeddings is the original degree",
						"finite(«originalEmbeddings») ∧ card(«originalEmbeddings») = extension_degree(F, S, F.carrier)",
						By(
							fieldF,
							characteristic,
							subfield,
							finite,
							closed,
							sourceBaseMap,
							EmbeddingFibres.At(F, O, S, composite)),
					)
					targetCount := a.Have(
						"the number of transported embeddings is the transported degree",
						"finite(«transportedEmbeddings») ∧ "+
							"card(«transportedEmbeddings») = extension_degree(E, image(j, S), E.carrier)",
						By(
							fieldE,
							closed,
							targetBaseMap,
							transportedExtension,
							targetCharacteristic,
							EmbeddingFibres.At(E, O, imageBase, w)),
					)

					P, pullbackDef := a.LetAs[Fun[Fun[B, C], Fun[A, C]]]("P",
						"λf:(B → C). normalize_on(F.carrier, O.zero, λa:A. f(j(a)))")
					pullbackMaps := a.Have(
						"pullback takes transported embeddings to original embeddings",
						"∀f:(B → C). f ∈ «transportedEmbeddings» ⇒ P(f) ∈ «originalEmbeddings»",
						By(
							Normalized,
							transportedExtension,
							baseWithin,
							pullbackDef,
							At(pullbackEmbedding, F, E, O, j, S, composite, w)),
					)

					pullbackInjective := a.Have(
						"pullback is injective on the transported embeddings",
						"injective_on(«transportedEmbeddings», P)",
						Derive(func(b *Argument) {
							b.Do(Simp(Fwd(functions.InjectiveOnDef)))
							left := b.FixAs[Fun[B, C]]("f")
							right := b.FixAs[Fun[B, C]]("g")
							same := b.Assume()
							zeroOff := b.Have(
								"both embeddings vanish off E",
								"(∀z:B. z ∉ E.carrier ⇒ f(z) = O.zero) ∧ (∀z:B. z ∉ E.carrier ⇒ g(z) = O.zero)",
								BySets(same, SeparableEmbeddingsDef.At(E, O, b.TermAs[Set[B]]("image(j, S)"), w)))
							b.Show(
								"the pullbacks determine the embeddings on the image of j",
								By(
									zeroOff,
									same,
									pullbackDef,
									transportedExtension,
									At(
										normalizedMapsAgree,
										b.TermAs[Set[A]]("F.carrier"),
										b.TermAs[Set[B]]("E.carrier"),
										j,
										b.TermAs[C]("O.zero"),
										left,
										right)))
						}))

					imageCount := a.Have(
						"the pullback image has the full original embedding count",
						"card(image(P, «transportedEmbeddings»)) = card(«originalEmbeddings»)",
						By(
							pullbackInjective,
							sourceCount,
							targetCount,
							transportedExtension,
							cardinality.CardImageInj.At(P, transported)),
					)
					pullbackOnto := a.Have(
						"the pullback image is the entire original embedding set",
						"image(P, «transportedEmbeddings») = «originalEmbeddings»",
						By(
							sourceCount,
							pullbackMaps,
							imageCount,
							set_image.ImageSubsetIff.At(P, transported, original),
							cardinality.CardSubsetEq.At(
								a.TermAs[Set[Fun[A, C]]]("image(P, «transportedEmbeddings»)"), original)),
					)

					evaluations := a.Have(
						"evaluation of a pullback at x is evaluation at j(x)",
						"∀f:(B → C). f ∈ «transportedEmbeddings» ⇒ P(f, x) = f(j(x))",
						Derive(func(b *Argument) {
							b.FixAs[Fun[B, C]]("f")
							b.Assume()
							b.Show(
								"normalization keeps the value at x in F",
								By(
									Normalized,
									inF,
									pullbackDef,
									functions.NormalizeOnIn.At(b.TermAs[Set[A]]("F.carrier"), b.TermAs[C]("O.zero"),
										b.TermAs[Fun[A, C]]("λa:A. f(j(a))"), x)))
						}))

					imagePoint := a.Have(
						"the transported element belongs to E",
						"j(x) ∈ E.carrier",
						BySets(inF, transportedExtension),
					)

					valuesInClosure := a.Have(
						"the target evaluations lie in the closed field",
						"∀f:(B → C). f ∈ «transportedEmbeddings» ⇒ f(j(x)) ∈ O.carrier",
						Derive(func(b *Argument) {
							f := b.FixAs[Fun[B, C]]("f")
							inEmbeddings := b.Assume()
							source := b.TermAs[module_record.RingOps[B]]("field_ring(E)")
							target := b.TermAs[module_record.RingOps[C]]("field_ring(O)")
							hom := b.Have(
								"an embedding preserves the ring operations",
								"ring_homomorphism(field_ring(E), field_ring(O), f)",
								BySets(inEmbeddings, SeparableEmbeddingsDef.At(E, O, b.TermAs[Set[B]]("image(j, S)"), w)))
							b.Show(
								"the homomorphism takes j(x) into O",
								By(
									imagePoint,
									hom,
									ring_homomorphism.MapIn.At(source, target, f, b.TermAs[B]("j(x)")),
									field.FieldRingDef.At(E),
									field.FieldRingDef.At(O),
									module_record.RingCarrierDef))
						}))

					foldOperations := a.Have(
						"addition and multiplication in the closure are commutative monoids",
						"comm_monoid_on(O.carrier, O.add, O.zero) ∧ comm_monoid_on(O.carrier, O.mul, O.one)",
						By(
							closed,
							algebraic_closure.AlgebraicallyClosedFieldOnIff.At(O),
							field.RingOn.At(O),
							comm_ring.AddMonoidOn.At(ringO),
							comm_ring.MulMonoidOn.At(ringO),
							field.FieldRingDef.At(O),
							module_record.RingCarrierDef),
					)
					matchingEvaluations := a.Have(
						"the two sets of evaluations match in the closure",
						"∀f:(B → C). f ∈ «transportedEmbeddings» ⇒ P(f, x) = f(j(x)) ∧ f(j(x)) ∈ O.carrier",
						By(evaluations, valuesInClosure),
					)
					traceSum := a.Have(
						"reindexing identifies the sums of the evaluations",
						"module_sum(O.add, O.zero, «originalEmbeddings», λf:(A → C). f(x)) = "+
							"module_sum(O.add, O.zero, «transportedEmbeddings», λf:(B → C). f(j(x)))",
						By(
							foldOperations,
							pullbackInjective,
							targetCount,
							pullbackOnto,
							matchingEvaluations,
							At(
								reindexFold,
								a.TermAs[Set[C]]("O.carrier"),
								a.TermAs[Op[C]]("O.add"),
								a.TermAs[C]("O.zero"),
								transported,
								original,
								P,
								a.TermAs[Fun[Fun[A, C], C]]("λf:(A → C). f(x)"),
								a.TermAs[Fun[Fun[B, C], C]]("λf:(B → C). f(j(x))"))),
					)
					normProduct := a.Have(
						"reindexing identifies the products of the evaluations",
						"module_sum(O.mul, O.one, «originalEmbeddings», λf:(A → C). f(x)) = "+
							"module_sum(O.mul, O.one, «transportedEmbeddings», λf:(B → C). f(j(x)))",
						By(
							foldOperations,
							pullbackInjective,
							targetCount,
							pullbackOnto,
							matchingEvaluations,
							At(
								reindexFold,
								a.TermAs[Set[C]]("O.carrier"),
								a.TermAs[Op[C]]("O.mul"),
								a.TermAs[C]("O.one"),
								transported,
								original,
								P,
								a.TermAs[Fun[Fun[A, C], C]]("λf:(A → C). f(x)"),
								a.TermAs[Fun[Fun[B, C], C]]("λf:(B → C). f(j(x))"))),
					)
					a.Show(
						"compute trace and norm by the corresponding embedding folds",
						By(
							fieldF,
							fieldE,
							characteristic,
							subfield,
							finite,
							closed,
							inF,
							sourceBaseMap,
							targetBaseMap,
							transportedExtension,
							imagePoint,
							targetCharacteristic,
							traceSum,
							normProduct,
							TraceNormEmbeddings.At(F, O, S, composite, x),
							TraceNormEmbeddings.At(E, O, imageBase, w, a.TermAs[B]("j(x)"))),
					)
				})
			return ctx.Theorem(headline,
				func(
					a *Argument,
					F *Expr[FieldOps[A]],
					E *Expr[FieldOps[B]],
					S *Expr[Set[A]],
					j *Arrow[A, B],
					x *Expr[A],
					fieldF, fieldE, characteristic, subfield, finite, iso, inF Fact,
				) {
					imageExtension := a.Have(
						"j maps F onto E, and the image base is a subfield over which E is finite",
						"image(j, F.carrier) = E.carrier ∧ "+
							"subfield(E, image(j, S)) ∧ "+
							"finite_extension(E, image(j, S), E.carrier)",
						By(fieldF, fieldE, subfield, finite, iso, At(imageExtensionData, F, E, S, j)),
					)
					originalValues := a.Have(
						"the original trace and norm belong to the base subfield",
						"field_trace(F, S, x) ∈ S ∧ field_norm(field_ring(F), S, x) ∈ S",
						By(fieldF, subfield, finite, inF, TraceNormInBase.At(F, S, x)),
					)
					imagePoint := a.Have(
						"the image of x lies in the target carrier",
						"j(x) ∈ E.carrier",
						BySets(inF, imageExtension),
					)
					transportedValues := a.Have(
						"the transported trace and norm belong to the image base",
						"field_trace(E, image(j, S), j(x)) ∈ image(j, S) ∧ "+
							"field_norm(field_ring(E), image(j, S), j(x)) ∈ image(j, S)",
						By(
							fieldE,
							imageExtension,
							imagePoint,
							TraceNormInBase.At(E, a.TermAs[Set[B]]("image(j, S)"), a.TermAs[B]("j(x)"))),
					)
					carrierValues := a.Have(
						"all four values to compare lie in the target carrier",
						"j(field_trace(F, S, x)) ∈ E.carrier ∧ "+
							"j(field_norm(field_ring(F), S, x)) ∈ E.carrier ∧ "+
							"field_trace(E, image(j, S), j(x)) ∈ E.carrier ∧ "+
							"field_norm(field_ring(E), image(j, S), j(x)) ∈ E.carrier",
						BySets(
							originalValues,
							imageExtension,
							transportedValues,
							field.SubfieldSubset.At(E, a.TermAs[Set[B]]("image(j, S)"))),
					)

					type ClosureElement = Set[Prod[Nat, Fun[Nat, B]]]
					w, mapDef := a.LetAs[Fun[B, ClosureElement]]("w", "λy:B. {(0, λn:num. y)}")
					O, closure := a.ObtainAs[FieldOps[ClosureElement]](
						"choose an algebraic closure of E",
						"∃O:field_ops(set(prod(num, num → B))). "+
							"    field_on(O) ∧ "+
							"    algebraically_closed_field(O) ∧ "+
							"    subfield(O, image(w, E.carrier)) ∧ "+
							"    ring_isomorphism(field_ring(E), restrict_ring(field_ring(O), image(w, E.carrier)), w)",
						By(fieldE, mapDef, algebraic_closure.AlgebraicClosureFieldOn.At(E)))
					source := a.TermAs[module_record.RingOps[B]]("field_ring(E)")
					target := a.TermAs[module_record.RingOps[ClosureElement]]("field_ring(O)")
					imageRing := a.TermAs[module_record.RingOps[ClosureElement]](
						"restrict_ring(field_ring(O), image(w, E.carrier))")
					imageBase := a.TermAs[Set[ClosureElement]]("image(w, E.carrier)")
					closureMap := a.Have(
						"the canonical embedding lands in the algebraic closure",
						"algebraically_closed_field_on(O) ∧ ring_homomorphism(field_ring(E), field_ring(O), w)",
						By(
							closure,
							algebraic_closure.AlgebraicallyClosedFieldOnIff.At(O),
							ring_homomorphism.RingIsomorphismDef.At(source, imageRing, w),
							field.RingOn.At(O),
							field.SubfieldSubset.At(O, imageBase),
							field.FieldRingDef.At(O),
							module_record.RingCarrierDef,
							ring_homomorphism.RingHomExtendTarget.At(source, target, w, imageBase)))
					injective := a.Have(
						"the closure embedding is injective on E",
						"injective_on(E.carrier, w)",
						By(closure, closureMap, fieldE, ring_homomorphism.FieldHomomorphismInjective.At(E, O, w)))
					equality := a.Have(
						"the trace and norm images agree in the closure",
						"w(j(field_trace(F, S, x))) = w(field_trace(E, image(j, S), j(x))) ∧ "+
							"w(j(field_norm(field_ring(F), S, x))) = w(field_norm(field_ring(E), image(j, S), j(x)))",
						By(
							fieldF,
							fieldE,
							characteristic,
							subfield,
							finite,
							iso,
							inF,
							closureMap,
							At(comparisonInClosure, F, E, O, S, j, w, x)))
					a.Show(
						"cancel the embedding into the closure",
						By(
							carrierValues,
							injective,
							equality,
							functions.InjectiveOnDef.At(a.TermAs[Set[B]]("E.carrier"), w)))
				})
		}),
})}

// TraceNormTransport — field isomorphisms i of F and j of E that commute with u and t carry the
// finite extension given by u to the one given by t, of the same degree, carry the relative
// trace and norm along u to those along t, and carry each automorphism of E over the image of
// F to an automorphism over the image of K that j intertwines. The relative values are
// compared through their images under t, where j transports the trace and the norm over the
// image of F (TraceNormIsomorphism) and t is injective; conjugation by j carries the
// automorphisms across.
var TraceNormTransport = traceNormTransportThm{family.Add(registry.ProofEntry{
	Name: "TraceNormTransport",
	Key:  "prop_3e07a2fe114bcc34",
	Reading: "For finite extensions represented by embeddings, degree, trace and norm " +
		"transport through commuting isomorphisms, and the automorphism groups correspond.",
	Build: family.Sections(Statement{
		Binders: "∀F:field_ops(A). " +
			"∀E:field_ops(B). " +
			"∀K:field_ops(C). " +
			"∀M:field_ops(D). " +
			"∀u:(A → B). " +
			"∀i:(A → C). " +
			"∀j:(B → D). " +
			"∀t:(C → D).",
		Hypotheses: []string{
			"trace_base_map(F, E, u)",
			"characteristic_zero(field_ring(F))",
			"field_on(K)",
			"field_on(M)",
			"ring_isomorphism(field_ring(F), field_ring(K), i)",
			"ring_isomorphism(field_ring(E), field_ring(M), j)",
			"∀a:A. a ∈ F.carrier ⇒ j(u(a)) = t(i(a))",
		},
		Conclusion: "trace_base_map(K, M, t) ∧ " +
			"extension_degree(M, image(t, K.carrier), M.carrier) = " +
			"extension_degree(E, image(u, F.carrier), E.carrier) ∧ " +
			"(∀a:B. " +
			"    a ∈ E.carrier ⇒ " +
			"    relative_trace(K, M, t, j(a)) = i(relative_trace(F, E, u, a)) ∧ " +
			"    relative_norm(K, M, t, j(a)) = i(relative_norm(F, E, u, a))) ∧ " +
			"(∀g:permutation(B). " +
			"    g ∈ field_automorphisms(E, image(u, F.carrier), E.carrier) ⇒ " +
			"    ∃h:permutation(D). " +
			"        h ∈ field_automorphisms(M, image(t, K.carrier), M.carrier) ∧ " +
			"        (∀a:B. a ∈ E.carrier ⇒ j(permutation_map(g, a)) = permutation_map(h, j(a))))",
	},
		func(ctx *Script, headline string) *GoalStackNode {
			imageExtensionData := ctx.Lemma(Statement{
				Binders: "∀F:field_ops(A). ∀E:field_ops(B). ∀S:set(A). ∀j:(A → B).",
				Hypotheses: []string{
					"field_on(F)",
					"field_on(E)",
					"subfield(F, S)",
					"finite_extension(F, S, F.carrier)",
					"ring_isomorphism(field_ring(F), field_ring(E), j)",
				},
				Conclusion: "ring_homomorphism(field_ring(F), field_ring(E), j) ∧ " +
					"injective_on(F.carrier, j) ∧ " +
					"image(j, F.carrier) = E.carrier ∧ " +
					"subfield(E, image(j, S)) ∧ " +
					"finite_extension(E, image(j, S), E.carrier) ∧ " +
					"extension_degree(E, image(j, S), E.carrier) = extension_degree(F, S, F.carrier)",
			},
				func(
					a *Argument,
					F *Expr[FieldOps[A]],
					E *Expr[FieldOps[B]],
					S *Expr[Set[A]],
					j *Arrow[A, B],
					fieldF, fieldE, subfield, finite, iso Fact,
				) {
					isomorphism := a.Have(
						"j is a ring homomorphism and a bijection on the carriers",
						"ring_homomorphism(field_ring(F), field_ring(E), j) ∧ "+
							"injective_on(F.carrier, j) ∧ "+
							"image(j, F.carrier) = E.carrier",
						By(
							iso,
							ring_homomorphism.RingIsomorphismDef.At(
								a.TermAs[module_record.RingOps[A]]("field_ring(F)"),
								a.TermAs[module_record.RingOps[B]]("field_ring(E)"),
								j),
							field.FieldRingDef.At(F),
							field.FieldRingDef.At(E),
							module_record.RingCarrierDef),
					)
					baseWithin := a.Have(
						"the base subfield lies in F",
						"S ⊆ F.carrier",
						By(subfield, field.SubfieldSubset.At(F, S)),
					)
					a.Show(
						"transport finiteness and degree through the embedding",
						By(
							Normalized,
							fieldF,
							fieldE,
							subfield,
							finite,
							isomorphism,
							baseWithin,
							algebraic_element.FieldEmbeddingSubfieldsAdjoin.At(F, E, j),
							field.CarrierSubfield.At(F),
							algebraic_element.FieldEmbeddingFiniteDegree.At(F, E, j, S, a.TermAs[Set[A]]("F.carrier"))),
					)
				})
			conjugateAutomorphism := ctx.Lemma(Statement{
				Binders: "∀E:field_ops(A). ∀M:field_ops(B). ∀U:set(A). ∀j:(A → B). ∀g:permutation(A).",
				Hypotheses: []string{
					"field_on(E)",
					"field_on(M)",
					"subfield(E, U)",
					"ring_isomorphism(field_ring(E), field_ring(M), j)",
					"g ∈ field_automorphisms(E, U, E.carrier)",
				},
				Conclusion: "∃h:permutation(B). " +
					"    h ∈ field_automorphisms(M, image(j, U), M.carrier) ∧ " +
					"    (∀a:A. a ∈ E.carrier ⇒ j(permutation_map(g, a)) = permutation_map(h, j(a)))",
			},
				func(
					a *Argument,
					E *Expr[FieldOps[A]],
					M *Expr[FieldOps[B]],
					U *Expr[Set[A]],
					j *Arrow[A, B],
					g *Expr[symmetric_group.Permutation[A]],
					fieldE, fieldM, subfield, iso, automorphism Fact,
				) {
					ringE := a.TermAs[module_record.RingOps[A]]("field_ring(E)")
					ringM := a.TermAs[module_record.RingOps[B]]("field_ring(M)")
					isomorphism := a.Have(
						"j is a ring homomorphism and a bijection on the carriers",
						"ring_homomorphism(field_ring(E), field_ring(M), j) ∧ "+
							"injective_on(E.carrier, j) ∧ "+
							"image(j, E.carrier) = M.carrier",
						By(
							iso,
							ring_homomorphism.RingIsomorphismDef.At(ringE, ringM, j),
							field.FieldRingDef.At(E),
							field.FieldRingDef.At(M),
							module_record.RingCarrierDef),
					)
					inverse := a.Have(
						"the inverse of j is a ring homomorphism onto E",
						"ring_homomorphism(field_ring(M), field_ring(E), inverse_on(E.carrier, j)) ∧ "+
							"image(inverse_on(E.carrier, j), M.carrier) = E.carrier",
						By(
							iso,
							ring_homomorphism.IsomorphismInverse.At(ringE, ringM, j),
							field.FieldRingDef.At(E),
							field.FieldRingDef.At(M),
							module_record.RingCarrierDef,
							ring_homomorphism.RingIsomorphismDef.At(
								ringM, ringE, a.TermAs[Fun[B, A]]("inverse_on(E.carrier, j)"))),
					)
					automorphismIso := a.Have(
						"the automorphism is a ring isomorphism of E",
						"ring_isomorphism(field_ring(E), field_ring(E), permutation_map(g))",
						By(
							Normalized,
							fieldE,
							automorphism,
							field.CarrierSubfield.At(E),
							field_automorphism.AutomorphismRingIsomorphism.At(E, U, a.TermAs[Set[A]]("E.carrier"), g),
							field.RestrictFieldRing.At(E, a.TermAs[Set[A]]("E.carrier")),
							field.FieldRingDef.At(E),
							module_record.RingCarrierDef,
							module_record.RestrictRingCarrier.At(ringE)),
					)
					oldAutomorphism := a.Have(
						"the automorphism preserves the ring operations and maps E onto itself",
						"ring_homomorphism(field_ring(E), field_ring(E), permutation_map(g)) ∧ "+
							"image(permutation_map(g), E.carrier) = E.carrier",
						By(
							automorphismIso,
							ring_homomorphism.RingIsomorphismDef.At(ringE, ringE, a.TermAs[Fun[A, A]]("permutation_map(g)")),
							field.FieldRingDef.At(E),
							module_record.RingCarrierDef),
					)

					f, mapDef := a.LetAs[Fun[B, B]]("f", "λb:B. j(permutation_map(g, inverse_on(E.carrier, j, b)))")
					conjugateHom := a.Have(
						"the conjugated map is a ring homomorphism",
						"ring_homomorphism(field_ring(M), field_ring(M), f)",
						By(
							isomorphism,
							inverse,
							oldAutomorphism,
							mapDef,
							ring_homomorphism.RingHomCompose.At(
								ringM,
								ringE,
								ringE,
								a.TermAs[Fun[B, A]]("inverse_on(E.carrier, j)"),
								a.TermAs[Fun[A, A]]("permutation_map(g)")),
							ring_homomorphism.RingHomCompose.At(
								ringM,
								ringE,
								ringM,
								a.TermAs[Fun[B, A]]("λb:B. permutation_map(g, inverse_on(E.carrier, j, b))"),
								j)),
					)
					conjugateOnto := a.Have(
						"each of the three maps is onto its carrier",
						"image(f, M.carrier) = M.carrier",
						mapDef.Rw(),
						BySets(isomorphism, inverse, oldAutomorphism),
					)
					intertwines := a.Have(
						"the conjugated map intertwines the action through j",
						"∀a:A. a ∈ E.carrier ⇒ f(j(a)) = j(permutation_map(g, a))",
						By(
							isomorphism,
							mapDef,
							At(
								functions.InverseOnLeft.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[B]()),
								a.TermAs[Set[A]]("E.carrier"),
								j)),
					)
					fixesBase := a.Have(
						"the old automorphism fixes the base pointwise",
						"∀a:A. a ∈ U ⇒ permutation_map(g, a) = a",
						BySets(
							automorphism,
							field_automorphism.FieldAutomorphismsDef.At(E, U, a.TermAs[Set[A]]("E.carrier"))),
					)
					fixesImage := a.Have(
						"the conjugated map fixes the image base pointwise",
						"∀b:B. b ∈ image(j, U) ⇒ f(b) = b",
						BySets(subfield, intertwines, fixesBase, field.SubfieldSubset.At(E, U)),
					)

					q, permutation := a.Obtain(
						"represent the conjugated map by a permutation",
						"∃q:permutation(B). "+
							"    q ∈ field_automorphisms(M, image(j, U), M.carrier) ∧ "+
							"    (∀b:B. b ∈ M.carrier ⇒ permutation_map(q, b) = f(b))",
						By(
							fieldM,
							conjugateHom,
							conjugateOnto,
							fixesImage,
							field.CarrierSubfield.At(M),
							field.FieldRingDef.At(M),
							module_record.RingCarrierDef,
							module_record.RestrictRingCarrier.At(a.TermAs[module_record.RingOps[B]]("field_ring(M)")),
							field_automorphism.EmbeddingPermutation.At(
								M, a.TermAs[Set[B]]("image(j, U)"), a.TermAs[Set[B]]("M.carrier"), f)))
					a.Take(q)
					a.Show(
						"the permutation intertwines the two actions",
						BySets(isomorphism, intertwines, permutation))
				})
			return ctx.Theorem(headline,
				func(
					a *Argument,
					F *Expr[FieldOps[A]],
					E *Expr[FieldOps[B]],
					K *Expr[FieldOps[C]],
					M *Expr[FieldOps[D]],
					u *Arrow[A, B],
					i *Arrow[A, C],
					j *Arrow[B, D],
					t *Arrow[C, D],
					originalMap, charZero, fieldK, fieldM, baseIso, topIso, square Fact,
				) {
					ringF := a.TermAs[module_record.RingOps[A]]("field_ring(F)")
					ringK := a.TermAs[module_record.RingOps[C]]("field_ring(K)")
					ringE := a.TermAs[module_record.RingOps[B]]("field_ring(E)")
					ringM := a.TermAs[module_record.RingOps[D]]("field_ring(M)")
					originalExtension := a.Have(
						"the original embedding presents a finite extension",
						"field_on(F) ∧ "+
							"field_on(E) ∧ "+
							"ring_homomorphism(field_ring(F), field_ring(E), u) ∧ "+
							"finite_extension(E, image(u, F.carrier), E.carrier)",
						By(originalMap, TraceBaseMapDef.At(F, E, u)),
					)
					originalBase := a.Have(
						"the original image is a subfield of E",
						"subfield(E, image(u, F.carrier))",
						By(originalExtension, ring_homomorphism.ImageSubfield.At(F, E, u)),
					)
					originalCharacteristic := a.Have(
						"E inherits characteristic zero from F",
						"characteristic_zero(field_ring(E))",
						By(charZero, originalExtension, CharacteristicZeroAlongEmbedding.At(F, E, u)),
					)
					baseIsomorphism := a.Have(
						"i is onto K and its inverse preserves ring operations",
						"image(i, F.carrier) = K.carrier ∧ "+
							"ring_homomorphism(field_ring(K), field_ring(F), inverse_on(F.carrier, i))",
						By(
							baseIso,
							ring_homomorphism.IsomorphismInverse.At(ringF, ringK, i),
							ring_homomorphism.RingIsomorphismDef.At(ringF, ringK, i),
							field.FieldRingDef.At(F),
							field.FieldRingDef.At(K),
							module_record.RingCarrierDef,
							ring_homomorphism.RingIsomorphismDef.At(
								ringK, ringF, a.TermAs[Fun[C, A]]("inverse_on(F.carrier, i)"))),
					)
					topIsomorphism := a.Have(
						"j identifies the original extension with the extension over its image",
						"ring_homomorphism(field_ring(E), field_ring(M), j) ∧ "+
							"image(j, E.carrier) = M.carrier ∧ "+
							"subfield(M, image(j, image(u, F.carrier))) ∧ "+
							"finite_extension(M, image(j, image(u, F.carrier)), M.carrier) ∧ "+
							"extension_degree(M, image(j, image(u, F.carrier)), M.carrier) = "+
							"extension_degree(E, image(u, F.carrier), E.carrier)",
						By(
							fieldM,
							topIso,
							originalExtension,
							originalBase,
							At(imageExtensionData, E, M, a.TermAs[Set[B]]("image(u, F.carrier)"), j)),
					)
					baseInverse := a.Have(
						"the inverse of i supplies a preimage for every point of K",
						Statement{
							Binders: "∀b:C.",
							Hypotheses: []string{
								"b ∈ K.carrier",
							},
							Conclusion: "inverse_on(F.carrier, i, b) ∈ F.carrier ∧ i(inverse_on(F.carrier, i, b)) = b",
						},
						By(
							baseIsomorphism,
							At(
								functions.InverseOnIn.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[C]()),
								a.TermAs[Set[A]]("F.carrier"),
								i),
							At(
								functions.InverseOnRight.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[C]()),
								a.TermAs[Set[A]]("F.carrier"),
								i)),
					)
					agreesOnCarrier := a.Have(
						"the commuting square identifies the composite with t on K",
						"∀b:C. b ∈ K.carrier ⇒ j(u(inverse_on(F.carrier, i, b))) = t(b)",
						By(square, baseInverse),
					)
					compositeHom := a.Have(
						"the composite through the inverse of i is a ring homomorphism",
						"ring_homomorphism(field_ring(K), field_ring(M), λb:C. j(u(inverse_on(F.carrier, i, b))))",
						By(
							originalExtension,
							baseIsomorphism,
							topIsomorphism,
							ring_homomorphism.RingHomCompose.At(
								ringK, ringF, ringE, a.TermAs[Fun[C, A]]("inverse_on(F.carrier, i)"), u),
							ring_homomorphism.RingHomCompose.At(
								ringK, ringE, ringM, a.TermAs[Fun[C, B]]("λb:C. u(inverse_on(F.carrier, i, b))"), j)),
					)
					transportedHom := a.Have(
						"t is a ring homomorphism on K",
						"ring_homomorphism(field_ring(K), field_ring(M), t)",
						By(
							compositeHom,
							agreesOnCarrier,
							field.FieldRingDef.At(K),
							module_record.RingCarrierDef,
							ring_homomorphism.RingHomCongruence.At(
								ringK, ringM, a.TermAs[Fun[C, D]]("λb:C. j(u(inverse_on(F.carrier, i, b)))"), t)),
					)
					baseImages := a.Have(
						"the transported base is the image of the original base",
						"image(j, image(u, F.carrier)) = image(t, K.carrier)",
						BySets(square, baseIsomorphism),
					)
					baseMap := a.Have(
						"t presents the transported finite extension",
						"trace_base_map(K, M, t)",
						By(
							Normalized,
							fieldK,
							fieldM,
							transportedHom,
							topIsomorphism,
							baseImages,
							TraceBaseMapDef.At(K, M, t)),
					)
					tInjective := a.Have(
						"t is injective on K",
						"injective_on(K.carrier, t)",
						By(fieldK, fieldM, transportedHom, ring_homomorphism.FieldHomomorphismInjective.At(K, M, t)),
					)
					a.Show(
						"the commuting square transports the extension and its invariants",
						SplitConjAll(
							Case(
								"the transported map presents a finite extension",
								By(baseMap),
							),
							Case(
								"the transported extension has the original degree",
								By(topIsomorphism, baseImages),
							),
							Case(
								"the base isomorphism carries the relative trace and norm",
								Derive(func(b *Argument) {
									point := b.FixAs[B]("a")
									inE := b.Assume()
									imagePoint := b.Have(
										"j sends the element into M",
										"j(a) ∈ M.carrier",
										BySets(inE, topIsomorphism),
									)
									originalValues := b.Have(
										"the original relative trace and norm recover the absolute values",
										"relative_trace(F, E, u, a) ∈ F.carrier ∧ "+
											"u(relative_trace(F, E, u, a)) = field_trace(E, image(u, F.carrier), a) ∧ "+
											"relative_norm(F, E, u, a) ∈ F.carrier ∧ "+
											"u(relative_norm(F, E, u, a)) = field_norm(field_ring(E), image(u, F.carrier), a)",
										By(originalMap, inE, RelativeTraceNormValues.At(F, E, u, point)),
									)
									transportedValues := b.Have(
										"the transported relative trace and norm recover the absolute values",
										"relative_trace(K, M, t, j(a)) ∈ K.carrier ∧ "+
											"t(relative_trace(K, M, t, j(a))) = field_trace(M, image(t, K.carrier), j(a)) ∧ "+
											"relative_norm(K, M, t, j(a)) ∈ K.carrier ∧ "+
											"t(relative_norm(K, M, t, j(a))) = field_norm(field_ring(M), image(t, K.carrier), j(a))",
										By(baseMap, imagePoint, RelativeTraceNormValues.At(K, M, t, b.TermAs[D]("j(a)"))),
									)
									absoluteValues := b.Have(
										"j transports the absolute trace and norm",
										"j(field_trace(E, image(u, F.carrier), a)) = field_trace(M, image(t, K.carrier), j(a)) ∧ "+
											"j(field_norm(field_ring(E), image(u, F.carrier), a)) = "+
											"field_norm(field_ring(M), image(t, K.carrier), j(a))",
										By(
											fieldM,
											topIso,
											originalExtension,
											originalBase,
											originalCharacteristic,
											inE,
											baseImages,
											TraceNormIsomorphism.At(E, M, b.TermAs[Set[B]]("image(u, F.carrier)"), j, point)),
									)
									imageValues := b.Have(
										"i sends the original relative values into K",
										"i(relative_trace(F, E, u, a)) ∈ K.carrier ∧ i(relative_norm(F, E, u, a)) ∈ K.carrier",
										BySets(baseIsomorphism, originalValues),
									)
									squareAtValues := b.Have(
										"the square commutes at the original relative values",
										"j(u(relative_trace(F, E, u, a))) = t(i(relative_trace(F, E, u, a))) ∧ "+
											"j(u(relative_norm(F, E, u, a))) = t(i(relative_norm(F, E, u, a)))",
										By(square, originalValues),
									)
									equalImages := b.Have(
										"t agrees on the two pairs of relative values",
										"t(relative_trace(K, M, t, j(a))) = t(i(relative_trace(F, E, u, a))) ∧ "+
											"t(relative_norm(K, M, t, j(a))) = t(i(relative_norm(F, E, u, a)))",
										By(originalValues, transportedValues, absoluteValues, squareAtValues),
									)
									b.Show(
										"cancel t on the carrier of K",
										By(
											transportedValues,
											imageValues,
											equalImages,
											tInjective,
											functions.InjectiveOnDef.At(b.TermAs[Set[C]]("K.carrier"), t)),
									)
								}),
							),
							Case(
								"the top isomorphism conjugates automorphisms",
								By(
									Normalized,
									fieldM,
									topIso,
									originalExtension,
									originalBase,
									baseImages,
									At(conjugateAutomorphism, E, M, a.TermAs[Set[B]]("image(u, F.carrier)"), j)),
							),
						),
					)
				})
		}),
})}
