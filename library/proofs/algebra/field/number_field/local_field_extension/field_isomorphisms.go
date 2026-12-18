// field_isomorphisms.go — maps between fields: an isomorphism read off a
// relation that is closed under the field operations, the relative norm and
// trace carried along an isomorphism, and characteristic zero carried along
// any ring map of fields.

package local_field_extension

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/separable_trace_norm"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/registry"
)

// RelationGraphIsomorphism — a relation between two fields that holds (1, 1), is closed
// under sums, differences and products, projects onto both fields and relates zero only to
// zero is the graph of a field isomorphism: the relation is functional, since the
// difference of two pairs over one element relates zero, and choosing a pair over each
// element gives the map.
var RelationGraphIsomorphism = relationGraphIsomorphismThm{family.Add(registry.ProofEntry{
	Name: "RelationGraphIsomorphism",
	Key:  "prop_c6ea85bd50efa365",
	Build: family.Theorem(Statement{
		Binders: "∀F:field_ops(A). ∀G:field_ops(B). ∀S:set(prod(A, B)).",
		Hypotheses: []string{
			"field_on(F)",
			"field_on(G)",
			"image(λp:prod(A, B). fst(p), S) = F.carrier",
			"image(λp:prod(A, B). snd(p), S) = G.carrier",
			"(F.one, G.one) ∈ S",
			"∀p q:prod(A, B). " +
				"    p ∈ S ∧ q ∈ S ⇒ " +
				"    (F.add(fst(p), fst(q)), G.add(snd(p), snd(q))) ∈ S ∧ " +
				"    (F.sub(fst(p), fst(q)), G.sub(snd(p), snd(q))) ∈ S ∧ " +
				"    (F.mul(fst(p), fst(q)), G.mul(snd(p), snd(q))) ∈ S",
			"∀p:prod(A, B). p ∈ S ∧ fst(p) = F.zero ⇒ snd(p) = G.zero",
		},
		Conclusion: "∃h:(A → B). " +
			"    ring_isomorphism(field_ring(F), field_ring(G), h) ∧ " +
			"    (∀p:prod(A, B). p ∈ S ⇒ h(fst(p)) = snd(p))",
	},
		func(
			a *Argument,
			F *Expr[FieldOps[A]],
			G *Expr[FieldOps[B]],
			S *Expr[Set[Prod[A, B]]],
			fieldF, fieldG, ontoF, ontoG, unitPair, closed, zeroPair Fact,
		) {
			functional := a.Have(
				"pairs of the relation over one element of F agree in G",
				"∀p q:prod(A, B). p ∈ S ∧ q ∈ S ∧ fst(p) = fst(q) ⇒ snd(p) = snd(q)",
				Derive(func(b *Argument) {
					p := b.FixAs[Prod[A, B]]("p")
					q := b.FixAs[Prod[A, B]]("q")
					sameFirst := b.Assume()
					coordinates := b.Have(
						"the coordinates of p and q lie in F and in G",
						"fst(p) ∈ F.carrier ∧ fst(q) ∈ F.carrier ∧ snd(p) ∈ G.carrier ∧ snd(q) ∈ G.carrier",
						BySets(ontoF, ontoG, sameFirst),
					)
					difference := b.Have(
						"the difference of p and q is related and has first coordinate zero",
						"(F.sub(fst(p), fst(q)), G.sub(snd(p), snd(q))) ∈ S ∧ "+
							"fst((F.sub(fst(p), fst(q)), G.sub(snd(p), snd(q)))) = F.zero",
						By(
							closed.At(p, q),
							fieldF,
							sameFirst,
							coordinates,
							At(field.RingOn.Inst[A](), F),
							At(
								comm_ring.SubEqZeroIffOn.Inst[A](),
								b.Term("field_ring(F)"),
								b.TermAs[A]("fst(p)"),
								b.TermAs[A]("fst(q)")),
							At(field.FieldRingDef.Inst[A](), F),
							module_record.RingCarrierDef,
							module_record.RingZeroDef,
							module_record.RingSubDef,
							At(
								pairs.Fst.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[B]()),
								b.TermAs[A]("F.sub(fst(p), fst(q))"),
								b.TermAs[B]("G.sub(snd(p), snd(q))"))),
					)
					b.Show(
						"so the difference in G is zero and the second coordinates agree",
						By(
							zeroPair.At(b.TermAs[Prod[A, B]]("(F.sub(fst(p), fst(q)), G.sub(snd(p), snd(q)))")),
							fieldG,
							difference,
							coordinates,
							At(
								pairs.Snd.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[B]()),
								b.TermAs[A]("F.sub(fst(p), fst(q))"),
								b.TermAs[B]("G.sub(snd(p), snd(q))")),
							At(field.RingOn.Inst[B](), G),
							At(
								comm_ring.SubEqZeroIffOn.Inst[B](),
								b.Term("field_ring(G)"),
								b.TermAs[B]("snd(p)"),
								b.TermAs[B]("snd(q)")),
							At(field.FieldRingDef.Inst[B](), G),
							module_record.RingCarrierDef),
					)
				}),
			)
			fibres := a.Have(
				"every element of F is the first coordinate of a pair of the relation",
				"∀x:A. x ∈ F.carrier ⇒ ∃p:prod(A, B). p ∈ S ∧ fst(p) = x",
				BySets(ontoF),
			)
			_, chosen := a.ObtainAs[Fun[A, Prod[A, B]]](
				"choose for each element of F a pair of the relation over it",
				"∃q:(A → prod(A, B)). ∀x:A. x ∈ F.carrier ⇒ q(x) ∈ S ∧ fst(q(x)) = x",
				By(
					fibres,
					At(
						functions.SurjectiveOnRightInverse.Inst(TypeBinder.BindA[Prod[A, B]](), TypeBinder.BindB[A]()),
						a.TermAs[Fun[Prod[A, B], A]]("λp:prod(A, B). fst(p)"),
						S,
						a.TermAs[Set[A]]("F.carrier"))),
				Named("q"),
			)
			h, hDef := a.LetAs[Fun[A, B]]("h", "λx:A. snd(q(x))")
			graph := a.Have(
				"the relation is the graph of h",
				"∀p:prod(A, B). p ∈ S ⇒ h(fst(p)) = snd(p)",
				Derive(func(b *Argument) {
					p := b.FixAs[Prod[A, B]]("p")
					related := b.Assume()
					first := b.Have(
						"the first coordinate of p lies in F",
						"fst(p) ∈ F.carrier",
						BySets(ontoF, related),
					)
					b.Show(
						"p and the chosen pair over fst(p) agree in their second coordinates",
						By(
							Normalized,
							chosen.At(b.TermAs[A]("fst(p)")),
							functional.At(b.TermAs[Prod[A, B]]("q(fst(p))"), p),
							hDef,
							first,
							related),
					)
				}),
			)
			onto := a.Have(
				"h maps F onto G",
				"image(h, F.carrier) = G.carrier",
				BySets(graph, ontoF, ontoG),
			)
			operations := a.Have(
				"h carries sums and products of F to sums and products of G",
				Statement{
					Binders: "∀x y:A.",
					Hypotheses: []string{
						"x ∈ F.carrier",
						"y ∈ F.carrier",
					},
					Conclusion: "h(F.add(x, y)) = G.add(h(x), h(y)) ∧ h(F.mul(x, y)) = G.mul(h(x), h(y))",
				},
				Derive(func(b *Argument) {
					x := b.FixAs[A]("x")
					y := b.FixAs[A]("y")
					inF := b.Assume()
					related := b.Have(
						"the sum and the product of the chosen pairs are related",
						"(F.add(x, y), G.add(h(x), h(y))) ∈ S ∧ (F.mul(x, y), G.mul(h(x), h(y))) ∈ S",
						By(
							Normalized,
							chosen.At(x),
							chosen.At(y),
							closed.At(b.TermAs[Prod[A, B]]("q(x)"), b.TermAs[Prod[A, B]]("q(y)")),
							hDef,
							inF),
					)
					b.Show(
						"h reads both pairs off the graph",
						By(
							graph.At(b.TermAs[Prod[A, B]]("(F.add(x, y), G.add(h(x), h(y)))")),
							graph.At(b.TermAs[Prod[A, B]]("(F.mul(x, y), G.mul(h(x), h(y)))")),
							related,
							pairs.Fst,
							pairs.Snd),
					)
				}),
			)
			unit := a.Have(
				"h sends the one of F to the one of G",
				"h(F.one) = G.one",
				By(
					Normalized,
					graph.At(a.TermAs[Prod[A, B]]("(F.one, G.one)")),
					unitPair,
					At(
						pairs.Fst.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[B]()),
						a.TermAs[A]("F.one"),
						a.TermAs[B]("G.one")),
					At(
						pairs.Snd.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[B]()),
						a.TermAs[A]("F.one"),
						a.TermAs[B]("G.one"))),
			)
			values := a.Have(
				"h maps F into G",
				"∀x:A. x ∈ F.carrier ⇒ h(x) ∈ G.carrier",
				BySets(onto),
			)
			rings := a.Have(
				"the field rings of F and G are commutative rings with the fields' operations",
				"comm_ring_on(field_ring(F)) ∧ "+
					"field_ring(F).add = F.add ∧ "+
					"field_ring(F).mul = F.mul ∧ "+
					"field_ring(F).one = F.one ∧ "+
					"field_ring(F).carrier = F.carrier ∧ "+
					"comm_ring_on(field_ring(G)) ∧ "+
					"field_ring(G).add = G.add ∧ "+
					"field_ring(G).mul = G.mul ∧ "+
					"field_ring(G).one = G.one ∧ "+
					"field_ring(G).carrier = G.carrier",
				By(
					fieldF,
					fieldG,
					At(field.RingOn.Inst[A](), F),
					At(field.RingOn.Inst[B](), G),
					At(field.FieldRingDef.Inst[A](), F),
					At(field.FieldRingDef.Inst[B](), G),
					module_record.RingAddDef,
					module_record.RingMulDef,
					module_record.RingOneDef,
					module_record.RingCarrierDef),
			)
			homomorphism := a.Have(
				"h is a ring homomorphism of the field rings",
				"ring_homomorphism(field_ring(F), field_ring(G), h)",
				By(
					operations,
					values,
					unit,
					rings,
					At(
						ring_homomorphism.RingHomomorphism.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[B]()),
						a.Term("field_ring(F)"),
						a.Term("field_ring(G)"),
						h)),
			)
			a.Take(h)
			a.Show(
				"a homomorphism of fields is injective, so h onto G is an isomorphism with the relation as graph",
				By(
					fieldF,
					fieldG,
					graph,
					onto,
					homomorphism,
					At(
						ring_homomorphism.FieldHomomorphismInjective.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[B]()),
						F,
						G,
						h),
					At(
						ring_homomorphism.RingIsomorphismDef.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[B]()),
						a.Term("field_ring(F)"),
						a.Term("field_ring(G)"),
						h),
					At(field.FieldRingDef.Inst[A](), F),
					At(field.FieldRingDef.Inst[B](), G),
					module_record.RingCarrierDef),
			)
		}),
})}

// RelativeNormTraceIsomorphism — an isomorphism h of the upper fields that commutes with
// the two embeddings of the base field preserves relative norm and trace: the transport of
// norm and trace through compatible isomorphisms, read with the identity on the base.
var RelativeNormTraceIsomorphism = relativeNormTraceIsomorphismThm{family.Add(registry.ProofEntry{
	Name: "RelativeNormTraceIsomorphism",
	Key:  "prop_ae4393d0a39a973a",
	Build: family.Sections(Statement{
		Binders: "∀F E M:field_ops(complex). ∀u t h:(complex → complex). ∀x:complex.",
		Hypotheses: []string{
			"trace_base_map(F, E, u)",
			"characteristic_zero(field_ring(F))",
			"field_on(M)",
			"ring_isomorphism(field_ring(E), field_ring(M), h)",
			"∀a:complex. a ∈ F.carrier ⇒ h(u(a)) = t(a)",
			"x ∈ E.carrier",
		},
		Conclusion: "relative_norm(F, M, t, h(x)) = relative_norm(F, E, u, x) ∧ " +
			"relative_trace(F, M, t, h(x)) = relative_trace(F, E, u, x)",
	},
		func(ctx *Script, headline string) *GoalStackNode {

			// The identity of a field is a ring isomorphism of the field onto itself.
			identity := ctx.Lemma("∀F:field_on(complex). "+
				"    ring_isomorphism(field_ring(F), field_ring(F), λt:complex. t)",
				func(a *Argument, F field.FieldFact[on.F]) {
					a.Show(
						"the identity is a ring isomorphism of F onto itself",
						By(
							F,
							At(field.RingOn.Inst[Complex](), a.TermAs[FieldOps[Complex]]("F")),
							At(ring_homomorphism.RingHomIdentity.Inst[Complex](), a.Term("field_ring(F)")),
							At(set_image.ImageIdentity.Inst[Complex](), a.TermAs[Set[Complex]]("field_ring(F).carrier")),
							At(
								functions.InjectiveOnDef.Inst(TypeBinder.BindA[Complex](), TypeBinder.BindB[Complex]()),
								a.TermAs[Set[Complex]]("field_ring(F).carrier"),
								a.TermAs[Fun[Complex, Complex]]("λt:complex. t")),
							At(
								ring_homomorphism.RingIsomorphismDef.Inst(TypeBinder.BindA[Complex](), TypeBinder.BindB[Complex]()),
								a.Term("field_ring(F)"),
								a.Term("field_ring(F)"),
								a.TermAs[Fun[Complex, Complex]]("λt:complex. t"))),
					)
				})

			return ctx.Theorem(headline, func(
				a *Argument, F, E, M *Expr[FieldOps[Complex]], u, t, h *Arrow[Complex, Complex],
				x *Expr[Complex], given Fact,
			) {
				id := a.TermAs[Fun[Complex, Complex]]("λa:complex. a")
				baseField := a.Have(
					"the base field carries its field structure",
					"field_on(F)",
					By(given, At(separable_trace_norm.TraceBaseMapDef, F, E, u)))
				comparison := a.Have(
					"h over the identity of F transports the norm and the trace along u to those along t",
					Statement{
						Binders: "∀a:complex.",
						Hypotheses: []string{
							"a ∈ E.carrier",
						},
						Conclusion: "relative_trace(F, M, t, h(a)) = relative_trace(F, E, u, a) ∧ " +
							"relative_norm(F, M, t, h(a)) = relative_norm(F, E, u, a)",
					},
					By(
						given,
						baseField,
						At(identity, F),
						separable_trace_norm.TraceNormTransport.At(F, E, F, M, u, id, h, t)))
				a.Show(
					"apply the norm and trace comparisons to x",
					By(given, comparison.At(x)))
			})
		}),
})}
