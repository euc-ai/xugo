// automorphism_conjugate.go — conjugation by a chart automorphism of the
// field, given as a permutation of the type: the conjugate of the map of a
// morphism of the étale site is the map of a morphism between the transported
// objects.

package curve_etale_automorphism

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/symmetric_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/scheme/etale/curve/curve_etale_objects"
	"github.com/euc-ai/xugo/library/proofs/scheme/invertible_lattice_pair"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// ChartEmbeddingImage — The conjugate of the map of a morphism of the étale site by a chart automorphism, normalized on the function field of the image of its target, is the map of a morphism between the images: on the image of the function field it is the conjugate, a ring homomorphism between the image function fields that fixes the base's charts, as the map does, and carries the image chart rings into the image chart rings.
var ChartEmbeddingImage = chartEmbeddingImageThm{family.Add(registry.ProofEntry{
	Name: "ChartEmbeddingImage",
	Key:  "prop_f3c3a75c53568d73",
	Build: family.Theorem(Statement{
		Binders: "∀F:field_on(A). " +
			"∀t:A. " +
			"∀A₀ A₁ A₀₁:set(A). " +
			"∀p:permutation(A). " +
			"∀V U:prod(set(A), prod(set(A), set(A))). " +
			"∀φ:(A → A).",
		Hypotheses: []string{
			"chart_automorphism(F, A₀, A₁, A₀₁, permutation_map(p))",
			"etale_chart_pair(F, t, A₀, A₁, V)",
			"etale_chart_pair(F, t, A₀, A₁, U)",
			"etale_chart_embedding(F, A₀, A₁, V, U, φ)",
		},
		Conclusion: "etale_chart_embedding(F, " +
			"    A₀, " +
			"    A₁, " +
			"    etale_chart_image(permutation_map(p), V), " +
			"    etale_chart_image(permutation_map(p), U), " +
			"    normalize_on(etale_chart_field(F, etale_chart_image(permutation_map(p), U)), " +
			"        F.zero, " +
			"        permutation_map(p) ∘ φ ∘ «τ»))",
	},
		func(
			a *Argument,
			F field.FieldFact[on.F],
			t *Expr[A],
			A0, A1, A01 *Expr[Set[A]],
			p *Expr[Permutation[A]],
			V, U *Expr[etaleChart],
			φ *Arrow[A, A],
			automorphism, source, target, embedding Fact,
		) {
			ambient := a.TermAs[FieldOps[A]]("F")
			sigma := a.TermAs[Fun[A, A]]("permutation_map(p)")
			conjugateMap := a.TermAs[Fun[A, A]]("permutation_map(p) ∘ φ ∘ «τ»")
			fieldOfU := a.TermAs[Set[A]]("etale_chart_field(F, U)")
			fieldOfImage := a.TermAs[Set[A]]("etale_chart_field(F, etale_chart_image(permutation_map(p), U))")
			kept := a.Have(
				"a chart automorphism is a ring automorphism of the field that keeps the base's charts",
				"ring_isomorphism(field_ring(F), field_ring(F), permutation_map(p)) ∧ "+
					"image(permutation_map(p), A₀) = A₀ ∧ "+
					"image(permutation_map(p), A₁) = A₁",
				By(
					automorphism,
					At(invertible_lattice_pair.ChartAutomorphismDef.Inst[A](), ambient, A0, A1, A01, sigma)))
			rings := a.Have(
				"the base's charts lie in the chart rings of U, inside its function "+
					"field, and the function fields and overlap rings lie in the field",
				"A₀ ⊆ fst(U) ∧ "+
					"A₁ ⊆ fst(snd(U)) ∧ "+
					"fst(U) ∪ fst(snd(U)) ⊆ etale_chart_field(F, U) ∧ "+
					"etale_chart_field(F, U) ⊆ F.carrier ∧ "+
					"etale_chart_field(F, V) ⊆ F.carrier ∧ "+
					"snd(snd(U)) ⊆ F.carrier ∧ "+
					"snd(snd(V)) ⊆ F.carrier",
				By(
					target,
					source,
					curve_etale_objects.EtaleChartPairRings.Read(F).At(t, A0, A1, U),
					curve_etale_objects.EtaleChartPairRings.Read(F).At(t, A0, A1, V)))
			fields := a.Have(
				"the function fields of the image triples are the images of the function fields",
				"etale_chart_field(F, etale_chart_image(permutation_map(p), U)) = "+
					"image(permutation_map(p), etale_chart_field(F, U)) ∧ "+
					"etale_chart_field(F, etale_chart_image(permutation_map(p), V)) = "+
					"image(permutation_map(p), etale_chart_field(F, V))",
				By(kept, rings, ChartFieldImage.Read(F).At(p, U), ChartFieldImage.Read(F).At(p, V)))
			parts := a.Conjuncts(
				a.Unfolded(embedding, curve_etale_objects.EtaleChartEmbeddingDef),
				"the map is zero off the function field of U",
				"the map is a ring homomorphism of the function field of U into that of V",
				"the map fixes the base's charts",
				"the map carries the first chart ring of U into that of V",
				"the map carries the second chart ring of U into that of V")
			fieldOfV := a.TermAs[Set[A]]("etale_chart_field(F, V)")
			fieldRing := a.TermAs[RingOps[A]]("field_ring(F)")
			subrings := a.Have(
				"the function fields of the two objects are subrings of the field",
				"subring(field_ring(F), etale_chart_field(F, U)) ∧ subring(field_ring(F), etale_chart_field(F, V))",
				By(
					rings,
					ring_homomorphism.Source.Read(parts[1]),
					ring_homomorphism.Target.Read(parts[1]),
					comm_ring.SubringRingOn.Read(field.RingOn.Read(F)).At(fieldOfU),
					comm_ring.SubringRingOn.Read(field.RingOn.Read(F)).At(fieldOfV)))
			restricted := a.Have(
				"restricted to each, the automorphism is an isomorphism onto its image",
				"ring_isomorphism(restrict_ring(field_ring(F), etale_chart_field(F, U)), "+
					"    restrict_ring(field_ring(F), image(permutation_map(p), etale_chart_field(F, U))), "+
					"    permutation_map(p)) ∧ "+
					"ring_isomorphism(restrict_ring(field_ring(F), etale_chart_field(F, V)), "+
					"    restrict_ring(field_ring(F), image(permutation_map(p), etale_chart_field(F, V))), "+
					"    permutation_map(p))",
				By(
					kept,
					subrings,
					ring_homomorphism.IsomorphismRestrict.At(fieldRing, fieldRing, sigma, fieldOfU),
					ring_homomorphism.IsomorphismRestrict.At(fieldRing, fieldRing, sigma, fieldOfV)))
			forth := a.Have(
				"so on the target it is a ring homomorphism onto the image",
				"ring_homomorphism(restrict_ring(field_ring(F), etale_chart_field(F, V)), "+
					"    restrict_ring(field_ring(F), image(permutation_map(p), etale_chart_field(F, V))), "+
					"    permutation_map(p))",
				By(
					restricted,
					ring_homomorphism.RingIsomorphismDef.At(
						a.TermAs[RingOps[A]]("restrict_ring(field_ring(F), etale_chart_field(F, V))"),
						a.TermAs[RingOps[A]](
							"restrict_ring(field_ring(F), image(permutation_map(p), etale_chart_field(F, V)))"),
						sigma)))
			undoes := a.Have(
				"the inverse permutation undoes it on the image of the source",
				Statement{
					Binders: "∀y:A.",
					Hypotheses: []string{
						"y ∈ image(permutation_map(p), etale_chart_field(F, U))",
					},
					Conclusion: "«τ»(y) ∈ etale_chart_field(F, U) ∧ permutation_map(p, «τ»(y)) = y",
				},
				By(symmetric_group.PermutationImageMember, symmetric_group.MapInverseRight))
			conjugateHom := a.Have(
				"the conjugate is a ring homomorphism between the images of the function fields",
				"ring_homomorphism( "+
					"    restrict_ring(field_ring(F), image(permutation_map(p), etale_chart_field(F, U))), "+
					"    restrict_ring(field_ring(F), image(permutation_map(p), etale_chart_field(F, V))), "+
					"    permutation_map(p) ∘ φ ∘ «τ»)",
				By(
					restricted,
					undoes,
					parts[1],
					forth,
					ring_homomorphism.ConjugateHomomorphism.At(a.TermAs[RingOps[A]](
						"restrict_ring(field_ring(F), etale_chart_field(F, U))"), a.TermAs[RingOps[A]](
						"restrict_ring(field_ring(F), "+
							"    image(permutation_map(p), etale_chart_field(F, U)))"), a.TermAs[RingOps[A]](
						"restrict_ring(field_ring(F), etale_chart_field(F, V))"), a.TermAs[RingOps[A]](
						"restrict_ring(field_ring(F), "+
							"    image(permutation_map(p), etale_chart_field(F, V)))"), sigma, a.TermAs[Fun[A, A]](
						"«τ»"), φ, sigma)))
			ψ, ψDef := a.LetAs[Fun[A, A]](
				"ψ",
				"normalize_on(etale_chart_field(F, etale_chart_image(permutation_map(p), U)), "+
					"    F.zero, "+
					"    permutation_map(p) ∘ φ ∘ «τ»)")
			conjugate := a.Have(
				"on the image of the function field of U the normalized map is the conjugate",
				Statement{
					Binders: "∀x:A.",
					Hypotheses: []string{
						"x ∈ image(permutation_map(p), etale_chart_field(F, U))",
					},
					Conclusion: "ψ(x) = permutation_map(p, φ(«τ»(x)))",
				},
				Derive(func(b *Argument) {
					x := b.FixAs[A]("x")
					member := b.Assume()
					b.Show(
						"there the normalized map is the composite itself",
						By(
							ψDef,
							member,
							fields,
							At(
								functions.NormalizeOnIn.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[A]()),
								fieldOfImage,
								b.TermAs[A]("F.zero"),
								conjugateMap,
								x),
							functions.ComposeApply))
				}))
			homomorphism := a.Have(
				"so the normalized map is a ring homomorphism between the function fields of the images",
				"ring_homomorphism(restrict_ring(field_ring(F), "+
					"        etale_chart_field(F, etale_chart_image(permutation_map(p), U))), "+
					"    restrict_ring(field_ring(F), "+
					"        etale_chart_field(F, etale_chart_image(permutation_map(p), V))), "+
					"    ψ)",
				By(
					conjugate,
					fields,
					conjugateHom,
					At(
						ring_homomorphism.RingHomCongruence.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[A]()),
						a.TermAs[RingOps[A]](
							"restrict_ring(field_ring(F), image(permutation_map(p), etale_chart_field(F, U)))"),
						a.TermAs[RingOps[A]](
							"restrict_ring(field_ring(F), image(permutation_map(p), etale_chart_field(F, V)))"),
						conjugateMap,
						ψ),
					functions.ComposeApply))
			fixes := a.Have(
				"it fixes the base's charts: the inverse keeps them, and the map fixes them",
				"∀x:A. x ∈ A₀ ∪ A₁ ⇒ ψ(x) = x",
				Derive(func(b *Argument) {
					x := b.FixAs[A]("x")
					member := b.Assume()
					back := b.Have(
						"the inverse keeps the base's charts",
						"«τ»(x) ∈ A₀ ∪ A₁",
						By(
							member,
							kept,
							symmetric_group.PermutationImageMember.At(p, A0, x),
							symmetric_group.PermutationImageMember.At(p, A1, x),
							set_basic.InUnion))
					inField := b.Have(
						"so the preimage lies in the function field of U",
						"«τ»(x) ∈ etale_chart_field(F, U)",
						BySets(back, rings))
					b.Show(
						"the conjugate of the map at a point of the base's charts is the point",
						By(
							back,
							inField,
							conjugate,
							parts[2],
							symmetric_group.PermutationImageMember.At(p, fieldOfU, x),
							At(symmetric_group.MapInverseRight.Inst[A](), p, x)))
				}))
			carries := a.Have(
				"it carries the image of each chart ring of U into the image of the chart ring of V",
				"image(ψ, image(permutation_map(p), fst(U))) ⊆ image(permutation_map(p), fst(V)) ∧ "+
					"image(ψ, image(permutation_map(p), fst(snd(U)))) ⊆ image(permutation_map(p), fst(snd(V)))",
				BySets(conjugate, parts[3], parts[4], rings, symmetric_group.MapInverse))
			a.Show(
				"the four clauses of an embedding between the image triples",
				By(
					ψDef,
					homomorphism,
					fixes,
					carries,
					At(
						curve_etale_objects.EtaleChartEmbeddingDef.Inst[A](),
						ambient,
						A0,
						A1,
						a.TermAs[etaleChart]("etale_chart_image(permutation_map(p), V)"),
						a.TermAs[etaleChart]("etale_chart_image(permutation_map(p), U)"),
						ψ),
					ChartImageComponents.At(sigma, U),
					ChartImageComponents.At(sigma, V),
					At(
						functions.NormalizeOnIdempotent.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[A]()),
						fieldOfImage,
						a.TermAs[A]("F.zero"),
						conjugateMap)))
		}),
})}
