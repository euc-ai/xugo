package separable_trace_norm

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/algebraic_closure"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/algebraic_element"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field_extension"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field_norm"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field_trace"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/registry"
)

// TraceNormTower gives transitivity of trace and norm in finite towers of
// characteristic zero and computes both on intermediate scalars.
var TraceNormTower = traceNormTowerThm{family.Add(registry.ProofEntry{
	Name: "TraceNormTower",
	Key:  "prop_3386f7820b358997",
	Reading: "Trace and norm compose in finite towers of characteristic " +
		"zero. On an intermediate element the upper trace multiplies by the " +
		"relative degree and the upper norm raises to that power.",
	Build: family.Sections(Statement{
		Binders: "∀L:field_ops(A). ∀T S:set(A). ∀x:A.",
		Hypotheses: []string{
			"field_on(L)",
			"characteristic_zero(field_ring(L))",
			"subfield(L, T)",
			"finite_extension(L, T, L.carrier)",
			"subfield(L, S)",
			"T ⊆ S",
			"x ∈ L.carrier",
		},
		Conclusion: "field_trace(L, T, x) = field_trace(restrict_field(L, S), T, field_trace(L, S, x)) ∧ " +
			"field_norm(field_ring(L), T, x) = " +
			"field_norm(restrict_ring(field_ring(L), S), T, field_norm(field_ring(L), S, x)) ∧ " +
			"(x ∈ S ⇒ " +
			"    field_trace(L, S, x) = monoid_pow(L.add, L.zero, x, extension_degree(L, S, L.carrier)) ∧ " +
			"    field_norm(field_ring(L), S, x) = " +
			"    monoid_pow(L.mul, L.one, x, extension_degree(L, S, L.carrier)))",
		Abbrev: Abbrev{
			{Name: "all", Text: "separable_embeddings(L, O, T, u)"},
			{Name: "outer", Text: "separable_embeddings(restrict_field(L, S), O, T, u)"},
			{Name: "restriction", Text: "λf:(A → B). λt:A. COND(t ∈ S, f(t), O.zero)"},
			{Name: "fibre", Text: "λv:(A → B). {f:A → B | f ∈ «all» ∧ «restriction»(f) = v}"},
			{Name: "overS", Text: "λv:(A → B). separable_embeddings(L, O, S, v)"},
			{Name: "scalarRing", Text: "restrict_ring(field_ring(L), S)"},
			{Name: "baseRing", Text: "restrict_ring(field_ring(L), T)"},
			{Name: "regular", Text: "regular_module(field_ring(L))"},
			{Name: "normS", Text: "field_norm(field_ring(L), S, x)"},
			{Name: "traceT", Text: "field_trace(restrict_field(L, S), T, field_trace(L, S, x))"},
			{Name: "normT", Text: "field_norm(«scalarRing», T, «normS»)"},
			{Name: "traceSum", Text: "λv:(A → B). module_sum(O.add, O.zero, «overS»(v), λf:(A → B). f(x))"},
			{Name: "normProduct", Text: "λv:(A → B). module_sum(O.mul, O.one, «overS»(v), λf:(A → B). f(x))"},
			{Name: "degreeTimesOne", Text: "monoid_pow(L.add, " +
				"    L.zero, " +
				"    L.one, " +
				"    extension_degree(L, S, L.carrier))"},
			{Name: "closureMap", Text: "λa:A. {(0, λn:num. a)}"},
			{Name: "closureImage", Text: "image(«closureMap», L.carrier)"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		// Zero padding makes restriction agree with the convention for embeddings defined on all of A.
		restrictionFibres := ctx.Lemma(Statement{
			Binders:    "∀L:field_ops(A). ∀O:field_ops(B). ∀T S:set(A). ∀u:(A → B).",
			Hypotheses: []string{"field_on(L)", "subfield(L, S)", "T ⊆ S"},
			Conclusion: "(∀f:(A → B). f ∈ «all» ⇒ «restriction»(f) ∈ «outer») ∧ " +
				"(∀v:(A → B). v ∈ «outer» ⇒ «fibre»(v) = «overS»(v))",
		}, func(
			a *Argument,
			L *Expr[FieldOps[A]],
			O *Expr[FieldOps[B]],
			T, S *Expr[Set[A]],
			u *Arrow[A, B],
			tower Fact,
		) {
			source := a.TermAs[module_record.RingOps[A]]("field_ring(L)")
			target := a.TermAs[module_record.RingOps[B]]("field_ring(O)")
			scalars := a.TermAs[module_record.RingOps[A]]("«scalarRing»")
			middle := a.TermAs[FieldOps[A]]("restrict_field(L, S)")
			topEmbeddings := SeparableEmbeddingsDef.At(L, O, T, u)
			middleEmbeddings := SeparableEmbeddingsDef.At(middle, O, T, u)
			a.Do(SplitConj(
				Case(
					"restriction sends an embedding of L to an embedding of S",
					Derive(func(b *Argument) {
						f := b.FixAs[Fun[A, B]]("f")
						inTop := b.Assume()
						embedding := b.Have(
							"the top embedding preserves ring operations and agrees with u on T",
							"ring_homomorphism(field_ring(L), field_ring(O), f) ∧ (∀t:A. t ∈ T ⇒ f(t) = u(t))",
							BySets(inTop, topEmbeddings))
						restricted := b.Have(
							"the same map is a ring homomorphism on S",
							"ring_homomorphism(«scalarRing», field_ring(O), f)",
							By(
								tower,
								embedding,
								field.SubfieldSubring.At(L, S),
								ring_homomorphism.RingHomRestrictSource.At(source, target, f, S)))
						carriers := b.Have(
							"both intermediate carriers are S",
							"«scalarRing».carrier = S ∧ restrict_field(L, S).carrier = S",
							By(
								field.RestrictFieldDef.At(L, S),
								field.FieldCarrierDef,
								module_record.RestrictRingDef.At(source, S),
								module_record.RingCarrierDef))
						zero := b.TermAs[B]("O.zero")
						normalized := b.Have(
							"zero padding preserves the restricted homomorphism",
							"ring_homomorphism(field_ring(restrict_field(L, S)), field_ring(O), «restriction»(f))",
							By(
								carriers,
								restricted,
								field.RestrictFieldRing.At(L, S),
								ring_homomorphism.RingHomNormalize.At(scalars, target, zero, f),
								functions.NormalizeOnDef.At(S, zero, f)))
						b.Show(
							"the restricted map agrees with u on T and vanishes off S",
							BySets(carriers, tower, embedding, normalized, middleEmbeddings))
					})),
				Case(
					"the fibre over v consists of all embeddings extending v",
					Derive(func(b *Argument) {
						v := b.FixAs[Fun[A, B]]("v")
						inMiddle := b.Assume()
						b.Do(Simp(Fwd(set_basic.Extension)))
						values := b.Have(
							"v agrees with u on T and is zero off S",
							"(∀t:A. t ∈ T ⇒ v(t) = u(t)) ∧ (∀t:A. t ∉ S ⇒ v(t) = O.zero)",
							BySets(inMiddle, middleEmbeddings))
						overV := SeparableEmbeddingsDef.At(L, O, S, v)
						b.FixAs[Fun[A, B]]("f")
						b.Iff()
						b.Forward(
							"an embedding in the fibre agrees with v on S",
							func(c *Argument, inFibre Fact) {
								restriction := c.Have(
									"f extends u and restricts to v",
									"f ∈ «all» ∧ «restriction»(f) = v",
									BySets(inFibre))
								c.Show(
									"agreement on S makes f an extension of v",
									BySets(restriction, topEmbeddings, overV))
							})
						b.Backward(
							"an extension of v lies in the fibre",
							func(c *Argument, extendsV Fact) {
								agrees := c.Have(
									"f and v agree throughout S",
									"∀t:A. t ∈ S ⇒ f(t) = v(t)",
									BySets(extendsV, overV))
								restriction := c.Have(
									"f restricts to v on S with matching zero padding",
									"«restriction»(f) = v",
									Funext(),
									BySets(agrees, values))
								overT := c.Have(
									"agreement passes from f through v to u on T",
									"∀t:A. t ∈ T ⇒ f(t) = u(t)",
									BySets(agrees, values, tower))
								extendsU := c.Have(
									"the map f also extends u",
									"f ∈ «all»",
									BySets(overT, extendsV, overV, topEmbeddings))
								c.Show(
									"f has the required restriction",
									BySets(restriction, extendsU))
							})
					})),
			))
		})

		regroup := ctx.Lemma(Statement{
			Binders: "∀L:field_ops(A). " +
				"∀O:field_ops(B). " +
				"∀T S:set(A). " +
				"∀u:(A → B). " +
				"∀x:A. " +
				"∀op:(B → B → B). " +
				"∀e:B.",
			Hypotheses: []string{
				"field_on(L)", "subfield(L, S)", "T ⊆ S",
				"finite(«all»)", "finite(«outer»)", "x ∈ L.carrier",
				"comm_monoid_on(O.carrier, op, e)",
			},
			Conclusion: "module_sum(op, e, «all», λf:(A → B). f(x)) = " +
				"module_sum(op, e, «outer», λv:(A → B). module_sum(op, e, «overS»(v), λf:(A → B). f(x)))",
		}, func(a *Argument, L *Expr[FieldOps[A]], O *Expr[FieldOps[B]], T, S *Expr[Set[A]],
			u *Arrow[A, B], x *Expr[A], op *Arrow2[B, B, B], e *Expr[B], h Fact,
		) {
			all := a.TermAs[Set[Fun[A, B]]]("«all»")
			outer := a.TermAs[Set[Fun[A, B]]]("«outer»")
			restriction := a.TermAs[Fun[Fun[A, B], Fun[A, B]]]("«restriction»")
			evaluation := a.TermAs[Fun[Fun[A, B], B]]("λf:(A → B). f(x)")
			fibres := a.Have(
				"restriction takes values in the intermediate embeddings and identifies their fibres",
				"image(«restriction», «all») ⊆ «outer» ∧ (∀v:(A → B). v ∈ «outer» ⇒ «fibre»(v) = «overS»(v))",
				By(h, At(restrictionFibres, L, O, T, S, u), set_image.ImageSubsetIff.At(restriction, all, outer)))
			values := a.Have(
				"every summand belongs to the target field",
				"∀f:(A → B). f ∈ «all» ⇒ f(x) ∈ O.carrier",
				Derive(func(b *Argument) {
					b.FixAs[Fun[A, B]]("f")
					inAll := b.Assume()
					hom := b.Have(
						"f is a ring homomorphism",
						"ring_homomorphism(field_ring(L), field_ring(O), f)",
						BySets(inAll, SeparableEmbeddingsDef.At(L, O, T, u)))
					b.Show(
						"f sends x into O",
						By(
							h,
							At(ring_homomorphism.MapIn.Read(hom), x),
							field.FieldRingDef.At(L),
							field.FieldRingDef.At(O),
							module_record.RingCarrierDef))
				}))
			monoid := a.Have(
				"the target operation is a commutative monoid",
				"comm_monoid_on(O.carrier, op, e)",
				By(h))
			// The finite fold uses addition and zero for trace, and multiplication and one for norm.
			grouped := a.Have(
				"fold the values over the fibres of restriction",
				"module_sum(op, e, «all», λf:(A → B). f(x)) = "+
					"module_sum(op, e, «outer», λv:(A → B). module_sum(op, e, «fibre»(v), λf:(A → B). f(x)))",
				By(
					values,
					fibres,
					h,
					finite_sum.ModuleSumFibres.Read(monoid).At(all, outer, restriction, evaluation)))
			fibreTotals := a.TermAs[Fun[Fun[A, B], B]](
				"λv:(A → B). module_sum(op, e, «fibre»(v), λf:(A → B). f(x))")
			extensionTotals := a.TermAs[Fun[Fun[A, B], B]](
				"λv:(A → B). module_sum(op, e, «overS»(v), λf:(A → B). f(x))")
			a.Show(
				"replace each restriction fibre by its set of extensions",
				By(grouped, fibres, finite_sum.ModuleSumCongruence.At(op, e, outer, fibreTotals, extensionTotals)))
		})

		inBase := ctx.Lemma(Statement{
			Binders: "∀L:field_ops(A). ∀S:set(A). ∀x:A.",
			Hypotheses: []string{
				"field_on(L)",
				"subfield(L, S)",
				"finite_extension(L, S, L.carrier)",
				"x ∈ L.carrier",
			},
			Conclusion: "field_trace(L, S, x) ∈ S ∧ «normS» ∈ S",
		}, func(a *Argument, L *Expr[FieldOps[A]], S *Expr[Set[A]], x *Expr[A], h Fact) {
			source := a.TermAs[module_record.RingOps[A]]("field_ring(L)")
			regular := a.TermAs[module_record.ModuleOps[A, A]]("«regular»")
			carrier := a.TermAs[Set[A]]("L.carrier")
			moduleCarrier := a.Have(
				"the regular module has the carrier of L",
				"«regular».carrier = L.carrier",
				By(
					module_record.RegularModuleDef.At(source),
					field.FieldRingDef.At(L),
					module_record.RingCarrierDef,
					module_record.ModCarrierDef))
			a.Do(SplitConj(
				Case(
					"linearity gives the trace its values in S",
					Derive(func(b *Argument) {
						linear := b.Have(
							"trace maps the regular module into its restriction to S",
							"module_homomorphism(«scalarRing», "+
								"    «regular», "+
								"    restrict_module(«regular», S), "+
								"    λz:A. field_trace(L, S, z))",
							By(h, field_trace.FieldTraceLinear.At(L, S)))
						b.Show(
							"x maps to an element of S",
							By(
								moduleCarrier,
								h,
								At(module_homomorphism.HomIn.Read(linear), x),
								module_record.RestrictModuleFields.At(regular, S)))
					})),
				Case(
					"the determinant defining the norm belongs to S",
					Derive(func(b *Argument) {
						basis, indexed := b.ObtainAs[Fun[Nat, A]](
							"choose an indexed basis of L over S",
							"∃e:(num → A). indexed_module_basis(«scalarRing», «regular», extension_degree(L, S, L.carrier), e)",
							By(
								Normalized,
								moduleCarrier,
								h,
								field_extension.DegreeIndexedBasis.At(L, S, carrier),
								field.CarrierSubfield.At(L),
								field.SubfieldSubset.At(L, S),
								module_record.RestrictModuleCarrier.At(regular)))
						b.Show(
							"the norm computed in the basis lies in S",
							By(
								h,
								indexed,
								field_norm.FieldNormFromBasis.At(
									L, S, x, b.TermAs[Nat]("extension_degree(L, S, L.carrier)"), basis)))
					})),
			))
		})

		inClosure := ctx.Lemma(Statement{
			Binders: "∀L:field_ops(A). ∀O:field_ops(B). ∀T S:set(A). ∀u:(A → B). ∀x:A.",
			Hypotheses: []string{
				"field_on(L)", "characteristic_zero(field_ring(L))",
				"subfield(L, T)", "finite_extension(L, T, L.carrier)",
				"subfield(L, S)", "T ⊆ S", "x ∈ L.carrier",
				"algebraically_closed_field_on(O)", "ring_homomorphism(field_ring(L), field_ring(O), u)",
			},
			Conclusion: "field_trace(L, T, x) = «traceT» ∧ field_norm(field_ring(L), T, x) = «normT»",
		}, func(a *Argument, L *Expr[FieldOps[A]], O *Expr[FieldOps[B]], T, S *Expr[Set[A]],
			u *Arrow[A, B], x *Expr[A], h Fact,
		) {
			source := a.TermAs[module_record.RingOps[A]]("field_ring(L)")
			target := a.TermAs[module_record.RingOps[B]]("field_ring(O)")
			carrier := a.TermAs[Set[A]]("L.carrier")
			middle := a.TermAs[FieldOps[A]]("restrict_field(L, S)")
			middleRing := a.TermAs[module_record.RingOps[A]]("field_ring(restrict_field(L, S))")
			outer := a.TermAs[Set[Fun[A, B]]]("«outer»")
			traceS := a.TermAs[A]("field_trace(L, S, x)")
			normS := a.TermAs[A]("«normS»")
			add := a.TermAs[Op[B]]("O.add")
			zero := a.TermAs[B]("O.zero")
			mul := a.TermAs[Op[B]]("O.mul")
			one := a.TermAs[B]("O.one")

			intermediate := a.Have(
				"the intermediate field has carrier S and the inherited ring operations",
				"field_on(restrict_field(L, S)) ∧ "+
					"restrict_field(L, S).carrier = S ∧ "+
					"subfield(restrict_field(L, S), T) ∧ "+
					"field_ring(restrict_field(L, S)) = «scalarRing» ∧ "+
					"restrict_ring(field_ring(restrict_field(L, S)), T) = «baseRing»",
				By(
					h,
					field.SubfieldFieldOn.At(L, S),
					field.RestrictFieldDef.At(L, S),
					field.FieldCarrierDef,
					field.SubfieldRestrict.At(L, S, T),
					field.RestrictFieldRing.At(L, S),
					field.RestrictFieldRecords.At(L, S, T)))
			finite := a.Have(
				"both stages of the tower are finite",
				"finite_extension(restrict_field(L, S), T, restrict_field(L, S).carrier) ∧ "+
					"finite_extension(L, S, L.carrier)",
				By(
					intermediate,
					h,
					field_extension.TowerFinite.At(L, T, S, carrier),
					field.CarrierSubfield.At(L),
					field.SubfieldSubset.At(L, S),
					field_extension.RestrictedFieldExtension.At(L, S, T, S)))
			characteristic := a.Have(
				"the intermediate field inherits characteristic zero",
				"characteristic_zero(field_ring(restrict_field(L, S)))",
				By(
					intermediate,
					h,
					ring.CharacteristicZeroDef.At(source),
					ring.CharacteristicZeroDef.At(middleRing),
					module_record.RestrictRingDef.At(source, S),
					module_record.RingAddDef))
			base := a.Have(
				"the same restriction of u embeds T in both descriptions of the tower",
				"ring_homomorphism(«baseRing», field_ring(O), u) ∧ "+
					"ring_homomorphism(restrict_ring(field_ring(restrict_field(L, S)), T), field_ring(O), u)",
				By(
					Normalized,
					intermediate,
					h,
					field.SubfieldSubring.At(L, T),
					ring_homomorphism.RingHomRestrictSource.At(source, target, u, T)))
			finiteEmbeddings := a.Have(
				"the sets of embeddings of L and S extending the base map are finite",
				"finite(«all») ∧ finite(«outer»)",
				By(
					characteristic,
					intermediate,
					h,
					finite,
					base,
					EmbeddingFibres.At(L, O, T, u),
					EmbeddingFibres.At(middle, O, T, u)))
			monoids := a.Have(
				"addition and multiplication in O are commutative monoids",
				"comm_monoid_on(O.carrier, O.add, O.zero) ∧ comm_monoid_on(O.carrier, O.mul, O.one)",
				By(
					h,
					algebraic_closure.AlgebraicallyClosedFieldOnIff.At(O),
					field.RingOn.At(O),
					comm_ring.AddMonoidOn.At(target),
					comm_ring.MulMonoidOn.At(target),
					field.FieldRingDef.At(O),
					module_record.RingCarrierDef))
			upperValues := a.Have(
				"the upper trace and norm belong to the intermediate field",
				"field_trace(L, S, x) ∈ restrict_field(L, S).carrier ∧ «normS» ∈ restrict_field(L, S).carrier",
				By(intermediate, h, finite, At(ctx.AtTypeVars(inBase, TypeBinder.BindA[A]()), L, S, x)))
			grouped := a.Have(
				"group the top embedding evaluations by their restrictions",
				"module_sum(O.add, O.zero, «all», λf:(A → B). f(x)) = "+
					"module_sum(O.add, O.zero, «outer», «traceSum») ∧ "+
					"module_sum(O.mul, O.one, «all», λf:(A → B). f(x)) = "+
					"module_sum(O.mul, O.one, «outer», «normProduct»)",
				By(
					finiteEmbeddings,
					h,
					monoids,
					At(regroup, L, O, T, S, u, x, add, zero),
					At(regroup, L, O, T, S, u, x, mul, one)))
			top := a.Have(
				"the full trace and norm have the grouped images under u",
				"u(field_trace(L, T, x)) = module_sum(O.add, O.zero, «outer», «traceSum») ∧ "+
					"u(field_norm(field_ring(L), T, x)) = module_sum(O.mul, O.one, «outer», «normProduct»)",
				By(grouped, h, base, TraceNormEmbeddings.At(L, O, T, u, x)))
			fibreValues := a.Have(
				"each fibre computes the upper trace and norm under its intermediate embedding",
				"∀v:(A → B). v ∈ «outer» ⇒ v(field_trace(L, S, x)) = «traceSum»(v) ∧ v(«normS») = «normProduct»(v)",
				Derive(func(b *Argument) {
					v := b.FixAs[Fun[A, B]]("v")
					embedding := b.Assume()
					hom := b.Have(
						"v is a ring homomorphism on S",
						"ring_homomorphism(«scalarRing», field_ring(O), v)",
						BySets(embedding, intermediate, SeparableEmbeddingsDef.At(middle, O, T, u)))
					b.Show(
						"apply the embedding formulas for L over S",
						By(h, finite, hom, TraceNormEmbeddings.At(L, O, S, v, x)))
				}))
			lowerTraceValues := a.TermAs[Fun[Fun[A, B], B]]("λv:(A → B). v(field_trace(L, S, x))")
			lowerNormValues := a.TermAs[Fun[Fun[A, B], B]]("λv:(A → B). v(«normS»)")
			traceTotals := a.TermAs[Fun[Fun[A, B], B]]("«traceSum»")
			normTotals := a.TermAs[Fun[Fun[A, B], B]]("«normProduct»")
			outerFold := a.Have(
				"the outer sum and product combine those upper values",
				"module_sum(O.add, O.zero, «outer», λv:(A → B). v(field_trace(L, S, x))) = "+
					"module_sum(O.add, O.zero, «outer», «traceSum») ∧ "+
					"module_sum(O.mul, O.one, «outer», λv:(A → B). v(«normS»)) = "+
					"module_sum(O.mul, O.one, «outer», «normProduct»)",
				By(
					fibreValues,
					finite_sum.ModuleSumCongruence.At(add, zero, outer, lowerTraceValues, traceTotals),
					finite_sum.ModuleSumCongruence.At(mul, one, outer, lowerNormValues, normTotals)))
			sameImages := a.Have(
				"applying the lower trace and norm produces the same images",
				"u(field_trace(L, T, x)) = u(«traceT») ∧ u(field_norm(field_ring(L), T, x)) = u(«normT»)",
				By(
					characteristic,
					top,
					outerFold,
					upperValues,
					intermediate,
					h,
					finite,
					base,
					TraceNormEmbeddings.At(middle, O, T, u, traceS),
					TraceNormEmbeddings.At(middle, O, T, u, normS)))
			baseValues := a.Have(
				"both sides of the two identities lie in T",
				"field_trace(L, T, x) ∈ T ∧ field_norm(field_ring(L), T, x) ∈ T ∧ «traceT» ∈ T ∧ «normT» ∈ T",
				By(
					Normalized,
					upperValues,
					intermediate,
					h,
					finite,
					At(ctx.AtTypeVars(inBase, TypeBinder.BindA[A]()), L, T, x),
					At(ctx.AtTypeVars(inBase, TypeBinder.BindA[A]()), middle, T, traceS),
					At(ctx.AtTypeVars(inBase, TypeBinder.BindA[A]()), middle, T, normS)))
			injective := a.Have(
				"the base embedding is injective on T",
				"injective_on(T, u)",
				By(
					h,
					base,
					algebraic_closure.AlgebraicallyClosedFieldOnIff.At(O),
					ring_homomorphism.SubfieldHomomorphismEmbedding.At(L, O, T, u)))
			a.Show(
				"cancel the base embedding on both identities",
				By(injective, sameImages, baseValues, functions.InjectiveOnDef.At(T, u)))
		})

		scalar := ctx.Lemma(Statement{
			Binders:    "∀L:field_ops(A). ∀S:set(A). ∀x:A.",
			Hypotheses: []string{"field_on(L)", "subfield(L, S)", "finite_extension(L, S, L.carrier)", "x ∈ S"},
			Conclusion: "field_trace(L, S, x) = " +
				"monoid_pow(L.add, L.zero, x, extension_degree(L, S, L.carrier)) ∧ " +
				"«normS» = monoid_pow(L.mul, L.one, x, extension_degree(L, S, L.carrier))",
		}, func(a *Argument, L *Expr[FieldOps[A]], S *Expr[Set[A]], x *Expr[A], h Fact) {
			source := a.TermAs[module_record.RingOps[A]]("field_ring(L)")
			regular := a.TermAs[module_record.ModuleOps[A, A]]("«regular»")
			scalars := a.TermAs[module_record.RingOps[A]]("«scalarRing»")
			carrier := a.TermAs[Set[A]]("L.carrier")
			degree := a.TermAs[Nat]("extension_degree(L, S, L.carrier)")
			a.Do(SplitConj(
				Case(
					"the trace adds x once for each dimension",
					Derive(func(b *Argument) {
						module := b.Have(
							"the regular module uses the addition and carrier of L",
							"«regular».carrier = L.carrier ∧ «regular».add = L.add ∧ «regular».zero = L.zero",
							By(
								module_record.RegularModuleDef.At(source),
								field.FieldRingDef.At(L),
								module_record.RingCarrierDef,
								module_record.ModCarrierDef,
								module_record.ModAddDef,
								module_record.ModZeroDef))
						trace := b.Have(
							"the scalar trace is the degree multiple of one times x",
							"field_trace(L, S, x) = L.mul(«degreeTimesOne», x)",
							By(
								Normalized,
								module,
								h,
								field_trace.FieldTraceOfScalar.At(L, S, x),
								field_extension.ExtensionDegreeDef.At(L, S, carrier),
								module_record.RestrictModuleCarrier.At(regular)))
						members := b.Have(
							"x and one both lie in L",
							"x ∈ L.carrier ∧ L.one ∈ L.carrier",
							BySets(h, field.SubfieldSubset.At(L, S), field.SubfieldOne.At(L, S)))
						scale := b.Have(
							"multiplication by x is linear over S",
							"module_homomorphism(«scalarRing», «regular», «regular», L.mul(x))",
							By(members, h, field_extension.MultiplicationLinear.At(L, S, x)))
						multiple := b.Have(
							"multiplication by x sends the repeated sum of one to the repeated sum of x",
							"L.mul(x, «degreeTimesOne») = monoid_pow(L.add, L.zero, x, extension_degree(L, S, L.carrier))",
							By(
								members,
								module,
								h,
								scale,
								module_homomorphism.HomMultiple.At(scalars, regular, regular,
									b.TermAs[Fun[A, A]]("L.mul(x)"), b.TermAs[A]("L.one"), degree),
								ring.MulOneOn.At(source, x),
								field.RingOn.At(L),
								comm_ring.RingOn.At(source),
								field.FieldRingDef.At(L),
								module_record.RingMulDef))
						b.Show(
							"the scalar trace is the sum of one copy of x per degree",
							By(
								multiple,
								trace,
								members,
								h,
								ring.NumeralCommuteOn.At(source, x, degree),
								field.RingOn.At(L),
								comm_ring.RingOn.At(source),
								field.FieldRingDef.At(L),
								module_record.RingMulDef))
					})),
				Case(
					"the scalar norm is the degree power",
					By(h, field_norm.FieldNormScalar.At(L, S, x))),
			))
		})

		return ctx.Theorem(headline, func(
			a *Argument,
			L *Expr[FieldOps[A]],
			T, S *Expr[Set[A]],
			x *Expr[A],
			h Fact,
		) {
			// The algebraic closure theorem gives the canonical map as singleton polynomial codes.
			type ClosureElement = Set[Prod[Nat, Fun[Nat, A]]]
			O, closure := a.ObtainAs[FieldOps[ClosureElement]](
				"choose an algebraic closure of L",
				"∃O:field_ops(set(prod(num, num → A))). "+
					"    field_on(O) ∧ "+
					"    algebraically_closed_field(O) ∧ "+
					"    subfield(O, «closureImage») ∧ "+
					"    ring_isomorphism(field_ring(L), restrict_ring(field_ring(O), «closureImage»), «closureMap»)",
				By(h, algebraic_closure.AlgebraicClosureFieldOn.At(L)))
			source := a.TermAs[module_record.RingOps[A]]("field_ring(L)")
			target := a.TermAs[module_record.RingOps[ClosureElement]]("field_ring(O)")
			imageRing := a.TermAs[module_record.RingOps[ClosureElement]](
				"restrict_ring(field_ring(O), «closureImage»)")
			closureImage := a.TermAs[Set[ClosureElement]]("«closureImage»")
			u := a.TermAs[Fun[A, ClosureElement]]("«closureMap»")
			embedding := a.Have(
				"the canonical map embeds L in the closed field O",
				"algebraically_closed_field_on(O) ∧ ring_homomorphism(field_ring(L), field_ring(O), «closureMap»)",
				By(
					closure,
					algebraic_closure.AlgebraicallyClosedFieldOnIff.At(O),
					ring_homomorphism.RingIsomorphismDef.At(source, imageRing, u),
					field.RingOn.At(O),
					field.SubfieldSubset.At(O, closureImage),
					ring_homomorphism.RingHomExtendTarget.At(source, target, u, closureImage)))
			carrier := a.TermAs[Set[A]]("L.carrier")
			finite := a.Have(
				"the upper extension is finite",
				"finite_extension(L, S, L.carrier)",
				By(
					h,
					field.CarrierSubfield.At(L),
					field.SubfieldSubset.At(L, S),
					field_extension.TowerFinite.At(L, T, S, carrier)))
			a.Show(
				"compose the trace and norm, and evaluate them on scalars from S",
				By(
					embedding,
					h,
					finite,
					At(
						ctx.AtTypeVars(inClosure, TypeBinder.BindA[A](), TypeBinder.BindB[ClosureElement]()),
						L,
						O,
						T,
						S,
						u,
						x),
					At(ctx.AtTypeVars(scalar, TypeBinder.BindA[A]()), L, S, x)))
		})
	}),
})}

// TraceNormComposite — for finite extensions given by embeddings u of F in E and v of E in L,
// in characteristic zero, the composite embeds F in L as a finite extension, the degrees
// multiply, and the relative trace and norm along the composite are the lower ones taken
// after the upper ones. The relative values are read in the images of F and E in L, where v
// identifies E with its image field and the tower formulas compose the trace and the norm.
var TraceNormComposite = traceNormCompositeThm{family.Add(registry.ProofEntry{
	Name: "TraceNormComposite",
	Key:  "prop_4fb726d9b61304f3",
	Reading: "For finite extensions represented by embeddings, pulled-back " +
		"traces and norms compose along towers, and the degrees multiply.",
	Build: family.Sections(Statement{
		Binders: "∀F:field_ops(A). ∀E:field_ops(B). ∀L:field_ops(C). ∀u:(A → B). ∀v:(B → C). ∀x:C.",
		Hypotheses: []string{
			"trace_base_map(F, E, u)",
			"trace_base_map(E, L, v)",
			"characteristic_zero(field_ring(F))",
			"x ∈ L.carrier",
		},
		Conclusion: "trace_base_map(F, L, λa:A. v(u(a))) ∧ " +
			"extension_degree(L, image(λa:A. v(u(a)), F.carrier), L.carrier) = " +
			"extension_degree(E, image(u, F.carrier), E.carrier) * " +
			"extension_degree(L, image(v, E.carrier), L.carrier) ∧ " +
			"relative_trace(F, L, λa:A. v(u(a)), x) = relative_trace(F, E, u, relative_trace(E, L, v, x)) ∧ " +
			"relative_norm(F, L, λa:A. v(u(a)), x) = relative_norm(F, E, u, relative_norm(E, L, v, x))",
		Abbrev: Abbrev{
			{Name: "compositeMap", Text: "λa:A. v(u(a))"},
			{Name: "baseInTop", Text: "image(«compositeMap», F.carrier)"},
			{Name: "middleField", Text: "restrict_field(L, image(v, E.carrier))"},
			{Name: "upperTrace", Text: "relative_trace(E, L, v, x)"},
			{Name: "upperNorm", Text: "relative_norm(E, L, v, x)"},
		},
	},
		func(ctx *Script, headline string) *GoalStackNode {
			imageTower := ctx.Lemma(Statement{
				Binders:    "∀F:field_ops(A). ∀E:field_ops(B). ∀L:field_ops(C). ∀u:(A → B). ∀v:(B → C).",
				Hypotheses: []string{"trace_base_map(F, E, u)", "trace_base_map(E, L, v)"},
				Conclusion: "ring_homomorphism(field_ring(F), field_ring(L), «compositeMap») ∧ " +
					"subfield(E, image(u, F.carrier)) ∧ " +
					"subfield(L, image(v, E.carrier)) ∧ " +
					"subfield(L, «baseInTop») ∧ " +
					"«baseInTop» = image(v, image(u, F.carrier)) ∧ " +
					"«baseInTop» ⊆ image(v, E.carrier)",
			},
				func(
					a *Argument,
					F *Expr[FieldOps[A]],
					E *Expr[FieldOps[B]],
					L *Expr[FieldOps[C]],
					u *Arrow[A, B],
					v *Arrow[B, C],
					lower, upper Fact,
				) {
					lowerEmbedding := a.Unfolded(lower, TraceBaseMapDef)
					upperEmbedding := a.Unfolded(upper, TraceBaseMapDef)
					compositeHom := a.Have(
						"the composite preserves the ring operations",
						"ring_homomorphism(field_ring(F), field_ring(L), «compositeMap»)",
						By(lowerEmbedding, upperEmbedding, ring_homomorphism.RingHomCompose),
					)
					lowerBase := a.Have(
						"the lower base image is a subfield of E",
						"subfield(E, image(u, F.carrier))",
						By(lowerEmbedding, ring_homomorphism.ImageSubfield),
					)
					middleImage := a.Have(
						"the image of E is a subfield of L",
						"subfield(L, image(v, E.carrier))",
						By(upperEmbedding, ring_homomorphism.ImageSubfield),
					)
					baseImage := a.Have(
						"the composite base image is a subfield of L",
						"subfield(L, «baseInTop»)",
						By(lowerEmbedding, upperEmbedding, compositeHom, ring_homomorphism.ImageSubfield),
					)
					imageComposition := a.Have(
						"the composite image is the successive image",
						"«baseInTop» = image(v, image(u, F.carrier))",
						BySets(),
					)
					nestedImages := a.Have(
						"the two image subfields are nested in L",
						"«baseInTop» ⊆ image(v, E.carrier)",
						BySets(lowerBase, field.SubfieldSubset.At(E, a.TermAs[Set[B]]("image(u, F.carrier)"))),
					)
					a.Show(
						"the composite embeds F, and the images of F and E are nested subfields",
						By(compositeHom, lowerBase, middleImage, baseImage, imageComposition, nestedImages),
					)
				})
			relativeTower := ctx.Lemma(Statement{
				Binders: "∀F:field_ops(A). ∀E:field_ops(B). ∀L:field_ops(C). ∀u:(A → B). ∀v:(B → C). ∀x:C.",
				Hypotheses: []string{
					"trace_base_map(F, E, u)",
					"trace_base_map(E, L, v)",
					"trace_base_map(F, L, «compositeMap»)",
					"characteristic_zero(field_ring(F))",
					"x ∈ L.carrier",
				},
				Conclusion: "relative_trace(F, L, «compositeMap», x) = relative_trace(F, E, u, «upperTrace») ∧ " +
					"relative_norm(F, L, «compositeMap», x) = relative_norm(F, E, u, «upperNorm»)",
			},
				func(
					a *Argument,
					F *Expr[FieldOps[A]],
					E *Expr[FieldOps[B]],
					L *Expr[FieldOps[C]],
					u *Arrow[A, B],
					v *Arrow[B, C],
					x *Expr[C],
					lower, upper, composite, charZero, inL Fact,
				) {
					ringE := a.TermAs[module_record.RingOps[B]]("field_ring(E)")
					ringL := a.TermAs[module_record.RingOps[C]]("field_ring(L)")
					embeddings := a.Have(
						"both stages and their composite are finite field embeddings",
						"field_on(F) ∧ "+
							"field_on(E) ∧ "+
							"field_on(L) ∧ "+
							"ring_homomorphism(field_ring(F), field_ring(E), u) ∧ "+
							"ring_homomorphism(field_ring(E), field_ring(L), v) ∧ "+
							"ring_homomorphism(field_ring(F), field_ring(L), «compositeMap») ∧ "+
							"finite_extension(E, image(u, F.carrier), E.carrier) ∧ "+
							"finite_extension(L, image(v, E.carrier), L.carrier) ∧ "+
							"finite_extension(L, «baseInTop», L.carrier)",
						By(
							lower,
							upper,
							composite,
							TraceBaseMapDef.At(F, E, u),
							TraceBaseMapDef.At(E, L, v),
							TraceBaseMapDef.At(F, L, a.TermAs[Fun[A, C]]("«compositeMap»"))),
					)
					characteristic := a.Have(
						"the middle and upper fields inherit characteristic zero",
						"characteristic_zero(field_ring(E)) ∧ characteristic_zero(field_ring(L))",
						By(
							charZero,
							embeddings,
							CharacteristicZeroAlongEmbedding.At(F, E, u),
							CharacteristicZeroAlongEmbedding.At(F, L, a.TermAs[Fun[A, C]]("«compositeMap»"))),
					)
					images := GroupPremises(lower, upper, At(imageTower, F, E, L, u, v))
					middleField := a.Have(
						"the middle image is a field with the restricted ring operations",
						"field_on(«middleField») ∧ "+
							"«middleField».carrier = image(v, E.carrier) ∧ "+
							"field_ring(«middleField») = restrict_ring(field_ring(L), image(v, E.carrier))",
						By(
							embeddings,
							images,
							field.SubfieldFieldOn.At(L, a.TermAs[Set[C]]("image(v, E.carrier)")),
							field.RestrictFieldDef.At(L, a.TermAs[Set[C]]("image(v, E.carrier)")),
							field.FieldCarrierDef,
							field.RestrictFieldRing.At(L, a.TermAs[Set[C]]("image(v, E.carrier)"))),
					)
					restrictedEmbedding := a.Have(
						"v lands in the ring carried by the middle image",
						"ring_homomorphism(field_ring(E), restrict_ring(field_ring(L), image(v, E.carrier)), v)",
						BySets(
							embeddings,
							images,
							field.SubfieldSubring.At(L, a.TermAs[Set[C]]("image(v, E.carrier)")),
							field.FieldRingDef.At(E),
							ring_homomorphism.RingHomCorestrict.At(ringE, ringL, v, a.TermAs[Set[C]]("image(v, E.carrier)"))),
					)
					middleIsomorphism := a.Have(
						"v identifies E with its image field",
						"ring_isomorphism(field_ring(E), field_ring(«middleField»), v)",
						By(
							embeddings,
							middleField,
							restrictedEmbedding,
							ring_homomorphism.FieldHomomorphismInjective.At(E, L, v),
							ring_homomorphism.RingIsomorphismDef.At(
								ringE, a.TermAs[module_record.RingOps[C]]("field_ring(«middleField»)"), v),
							field.FieldRingDef.At(E),
							field.FieldRingDef.At(a.TermAs[FieldOps[C]]("«middleField»")),
							module_record.RingCarrierDef),
					)
					compositeInjective := a.Have(
						"the composite embedding is injective on the base carrier",
						"injective_on(F.carrier, «compositeMap»)",
						By(
							embeddings,
							ring_homomorphism.FieldHomomorphismInjective.At(F, L, a.TermAs[Fun[A, C]]("«compositeMap»"))),
					)
					upperValues := a.Have(
						"the upper relative operations recover the values in the middle image",
						"«upperTrace» ∈ E.carrier ∧ "+
							"v(«upperTrace») = field_trace(L, image(v, E.carrier), x) ∧ "+
							"«upperNorm» ∈ E.carrier ∧ "+
							"v(«upperNorm») = field_norm(field_ring(L), image(v, E.carrier), x)",
						By(upper, inL, RelativeTraceNormValues.At(E, L, v, x)),
					)
					lowerTrace := a.Have(
						"the lower relative trace recovers its value in the original base image",
						"relative_trace(F, E, u, «upperTrace») ∈ F.carrier ∧ "+
							"u(relative_trace(F, E, u, «upperTrace»)) = field_trace(E, image(u, F.carrier), «upperTrace»)",
						By(upperValues, lower, RelativeTraceNormValues.At(F, E, u, a.TermAs[B]("«upperTrace»"))),
					)
					lowerNorm := a.Have(
						"the lower relative norm recovers its value in the original base image",
						"relative_norm(F, E, u, «upperNorm») ∈ F.carrier ∧ "+
							"u(relative_norm(F, E, u, «upperNorm»)) = "+
							"field_norm(field_ring(E), image(u, F.carrier), «upperNorm»)",
						By(upperValues, lower, RelativeTraceNormValues.At(F, E, u, a.TermAs[B]("«upperNorm»"))),
					)
					compositeValues := a.Have(
						"the composite relative operations recover their values in the top field",
						"relative_trace(F, L, «compositeMap», x) ∈ F.carrier ∧ "+
							"v(u(relative_trace(F, L, «compositeMap», x))) = field_trace(L, «baseInTop», x) ∧ "+
							"relative_norm(F, L, «compositeMap», x) ∈ F.carrier ∧ "+
							"v(u(relative_norm(F, L, «compositeMap», x))) = field_norm(field_ring(L), «baseInTop», x)",
						By(composite, inL, RelativeTraceNormValues.At(F, L, a.TermAs[Fun[A, C]]("«compositeMap»"), x)),
					)
					traceTransport := a.Have(
						"v transports the trace from E to the middle image",
						"v(field_trace(E, image(u, F.carrier), «upperTrace»)) = "+
							"field_trace(«middleField», image(v, image(u, F.carrier)), v(«upperTrace»))",
						By(
							embeddings,
							middleField,
							middleIsomorphism,
							images,
							characteristic,
							upperValues,
							TraceNormIsomorphism.At(
								E,
								a.TermAs[FieldOps[C]]("«middleField»"),
								a.TermAs[Set[B]]("image(u, F.carrier)"),
								v,
								a.TermAs[B]("«upperTrace»"))),
					)
					normTransport := a.Have(
						"v transports the norm from E to the middle image",
						"v(field_norm(field_ring(E), image(u, F.carrier), «upperNorm»)) = "+
							"field_norm(field_ring(«middleField»), image(v, image(u, F.carrier)), v(«upperNorm»))",
						By(
							embeddings,
							middleField,
							middleIsomorphism,
							images,
							characteristic,
							upperValues,
							TraceNormIsomorphism.At(
								E,
								a.TermAs[FieldOps[C]]("«middleField»"),
								a.TermAs[Set[B]]("image(u, F.carrier)"),
								v,
								a.TermAs[B]("«upperNorm»"))),
					)
					absoluteTower := a.Have(
						"trace and norm compose in the tower of image subfields",
						"field_trace(L, «baseInTop», x) = "+
							"field_trace(«middleField», «baseInTop», field_trace(L, image(v, E.carrier), x)) ∧ "+
							"field_norm(field_ring(L), «baseInTop», x) = "+
							"field_norm(restrict_ring(field_ring(L), image(v, E.carrier)), "+
							"    «baseInTop», "+
							"    field_norm(field_ring(L), image(v, E.carrier), x))",
						By(
							inL,
							embeddings,
							characteristic,
							images,
							TraceNormTower.At(L, a.TermAs[Set[C]]("«baseInTop»"), a.TermAs[Set[C]]("image(v, E.carrier)"), x)),
					)
					equalImages := a.Have(
						"the two relative values have equal images in the top field",
						"v(u(relative_trace(F, L, «compositeMap», x))) = v(u(relative_trace(F, E, u, «upperTrace»))) ∧ "+
							"v(u(relative_norm(F, L, «compositeMap», x))) = v(u(relative_norm(F, E, u, «upperNorm»)))",
						By(
							compositeValues,
							lowerTrace,
							lowerNorm,
							upperValues,
							traceTransport,
							normTransport,
							absoluteTower,
							images,
							middleField),
					)
					a.Show(
						"cancel the composite embedding in the two tower identities",
						By(
							compositeValues,
							lowerTrace,
							lowerNorm,
							equalImages,
							compositeInjective,
							functions.InjectiveOnDef.At(a.TermAs[Set[A]]("F.carrier"), a.TermAs[Fun[A, C]]("«compositeMap»"))),
					)
				})
			return ctx.Theorem(headline,
				func(
					a *Argument,
					F *Expr[FieldOps[A]],
					E *Expr[FieldOps[B]],
					L *Expr[FieldOps[C]],
					u *Arrow[A, B],
					v *Arrow[B, C],
					x *Expr[C],
					lower, upper, charZero, inL Fact,
				) {
					lowerEmbedding := a.Unfolded(lower, TraceBaseMapDef)
					upperEmbedding := a.Unfolded(upper, TraceBaseMapDef)
					images := GroupPremises(lower, upper, At(imageTower, F, E, L, u, v))
					transportedDegree := a.Have(
						"embedding E in L preserves the lower degree",
						"finite_extension(L, image(v, image(u, F.carrier)), image(v, E.carrier)) ∧ "+
							"extension_degree(L, image(v, image(u, F.carrier)), image(v, E.carrier)) = "+
							"extension_degree(E, image(u, F.carrier), E.carrier)",
						By(
							lowerEmbedding,
							upperEmbedding,
							images,
							field.SubfieldSubset.At(E, a.TermAs[Set[B]]("image(u, F.carrier)")),
							field.CarrierSubfield,
							algebraic_element.FieldEmbeddingFiniteDegree.At(
								E, L, v, a.TermAs[Set[B]]("image(u, F.carrier)"), a.TermAs[Set[B]]("E.carrier"))),
					)
					middleDegree := a.Have(
						"the lower degree is the degree of the middle image over the base image",
						"finite_extension(L, «baseInTop», image(v, E.carrier)) ∧ "+
							"extension_degree(L, «baseInTop», image(v, E.carrier)) = "+
							"extension_degree(E, image(u, F.carrier), E.carrier)",
						By(Normalized, images, transportedDegree),
					)
					towerDegree := a.Have(
						"the two finite degrees multiply in the tower of image subfields",
						"finite_extension(L, «baseInTop», L.carrier) ∧ "+
							"extension_degree(L, «baseInTop», L.carrier) = "+
							"extension_degree(L, «baseInTop», image(v, E.carrier)) * "+
							"extension_degree(L, image(v, E.carrier), L.carrier)",
						By(
							upperEmbedding,
							images,
							middleDegree,
							field.CarrierSubfield,
							field.SubfieldSubset,
							field_extension.TowerLaw.At(
								L,
								a.TermAs[Set[C]]("«baseInTop»"),
								a.TermAs[Set[C]]("image(v, E.carrier)"),
								a.TermAs[Set[C]]("L.carrier"))),
					)
					compositeBase := a.Have(
						"the composite presents the finite top extension",
						"trace_base_map(F, L, «compositeMap»)",
						By(lowerEmbedding, upperEmbedding, images, towerDegree, TraceBaseMapDef),
					)
					relativeComposition := a.Have(
						"the relative trace and norm compose",
						"relative_trace(F, L, «compositeMap», x) = relative_trace(F, E, u, «upperTrace») ∧ "+
							"relative_norm(F, L, «compositeMap», x) = relative_norm(F, E, u, «upperNorm»)",
						By(lower, upper, charZero, inL, compositeBase, At(relativeTower, F, E, L, u, v, x)),
					)
					a.Show(
						"compose the embeddings, their degrees and the relative trace and norm",
						SplitConjAll(
							Case(
								"the composite presents the finite top extension",
								By(compositeBase),
							),
							Case(
								"the degrees multiply",
								By(middleDegree, towerDegree),
							),
							Case(
								"the relative traces compose",
								By(relativeComposition),
							),
							Case(
								"the relative norms compose",
								By(relativeComposition),
							),
						),
					)
				})
		}),
})}
