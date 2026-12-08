// automorphism_transported.go — the transport along a chart automorphism
// of a biaffine base stays in the étale site: it carries objects to
// objects and morphisms to morphisms, and the transport along the inverse
// permutation, a chart automorphism too, undoes it.

package curve_etale_automorphism

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/symmetric_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/category/category"
	"github.com/euc-ai/xugo/library/proofs/scheme/etale/curve/curve_etale_objects"
	"github.com/euc-ai/xugo/library/proofs/scheme/invertible_lattice_pair"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/registry"
)

// ChartImageInverse — The transport of a triple of sets along a permutation and then along its inverse, in either order, is the triple.
var ChartImageInverse = chartImageInverseThm{family.Add(registry.ProofEntry{
	Name: "ChartImageInverse",
	Key:  "prop_d26f7aa097671f59",
	Build: family.Theorem(Statement{
		Binders: "∀p:permutation(A). ∀U:prod(set(A), prod(set(A), set(A))).",
		Conclusion: "etale_chart_image(permutation_map(p), etale_chart_image(«τ», U)) = U ∧ " +
			"etale_chart_image(«τ», etale_chart_image(permutation_map(p), U)) = U",
	},
		func(a *Argument, p *Expr[Permutation[A]], U *Expr[etaleChart]) {
			a.Show(
				"the transport is the triple of the images, the image of an image under "+
					"the inverse is the set, and a triple is the triple of its components",
				Simp(
					Fwd(EtaleChartImageDef),
					Fwd(pairs.Fst),
					Fwd(pairs.Snd),
					Fwd(symmetric_group.PermutationImageInverse),
					Fwd(pairs.PairEta)),
				Basic())
		}),
})}

// AutomorphismTransportInSite — The transport along a chart automorphism of a biaffine base carries the objects of the étale site to objects and its morphisms to morphisms: the image of a chart pair is a chart pair, and the normalized conjugate of an embedding is an embedding between the images.
var AutomorphismTransportInSite = automorphismTransportInSiteThm{family.Add(registry.ProofEntry{
	Name: "AutomorphismTransportInSite",
	Key:  "prop_db7bc1edc188c14f",
	Build: family.Theorem(Statement{
		Binders: "∀F:field_on(A). ∀t:A. ∀A₀ A₁ A₀₁:set(A). ∀p:permutation(A).",
		Hypotheses: []string{
			"A₀₁ ⊆ F.carrier",
			"biaffine(restrict_ring(field_ring(F), A₀₁), A₀, A₁, t, F.inv(t))",
			"chart_automorphism(F, A₀, A₁, A₀₁, permutation_map(p))",
		},
		Conclusion: "(∀U:prod(set(A), prod(set(A), set(A))). " +
			"    U ∈ «site».objects ⇒ curve_etale_automorphism(F, p).obj(U) ∈ «site».objects) ∧ " +
			"(∀f:morphism_triple(prod(set(A), prod(set(A), set(A))), A → A). " +
			"    f ∈ «site».morphisms ⇒ curve_etale_automorphism(F, p).map(f) ∈ «site».morphisms)",
	},
		func(
			a *Argument,
			F field.FieldFact[on.F],
			t *Expr[A],
			A0, A1, A01 *Expr[Set[A]],
			p *Expr[Permutation[A]],
			baseIn, base, automorphism Fact,
		) {
			ambient := a.TermAs[FieldOps[A]]("F")
			objects := a.Have(
				"the transport of an object is the image triple, a chart pair",
				Statement{
					Binders: "∀U:prod(set(A), prod(set(A), set(A))).",
					Hypotheses: []string{
						"U ∈ «site».objects",
					},
					Conclusion: "curve_etale_automorphism(F, p).obj(U) ∈ «site».objects",
				},
				Derive(func(b *Argument) {
					U := b.FixAs[etaleChart]("U")
					object := b.Assume()
					b.Show(
						"the image of a chart pair is a chart pair",
						By(
							baseIn,
							base,
							automorphism,
							object,
							ChartPairImage.Read(F).At(t, A0, A1, A01, p, U),
							curve_etale_objects.EtaleCategoryObjectIff.At(ambient, t, A0, A1, U),
							curve_etale_objects.EtaleCategoryObjectIff.At(
								ambient, t, A0, A1, b.TermAs[etaleChart]("etale_chart_image(permutation_map(p), U)")),
							At(TransportValues, ambient, p, U)))
				}))
			morphisms := a.Have(
				"the transport of a morphism goes between the image triples, with an embedding as its map",
				Statement{
					Binders: "∀f:morphism_triple(prod(set(A), prod(set(A), set(A))), A → A).",
					Hypotheses: []string{
						"f ∈ «site».morphisms",
					},
					Conclusion: "curve_etale_automorphism(F, p).map(f) ∈ «site».morphisms",
				},
				Derive(func(b *Argument) {
					f := b.FixAs[etaleArrow]("f")
					morphism := b.Assume()
					source := b.TermAs[etaleChart]("f.source")
					target := b.TermAs[etaleChart]("f.target")
					parts := b.Have(
						"a morphism is an embedding between two chart pairs",
						"etale_chart_pair(F, t, A₀, A₁, f.source) ∧ "+
							"etale_chart_pair(F, t, A₀, A₁, f.target) ∧ "+
							"etale_chart_embedding(F, A₀, A₁, f.source, f.target, f.map)",
						By(morphism, EtaleSiteParts.At(ambient, t, A0, A1, source, f, f)))
					b.Show(
						"the images of the two chart pairs are chart pairs, and the conjugate an embedding between them",
						By(
							baseIn,
							base,
							automorphism,
							parts,
							ChartPairImage.Read(F).At(t, A0, A1, A01, p, source),
							ChartPairImage.Read(F).At(t, A0, A1, A01, p, target),
							ChartEmbeddingImage.Read(F).At(t, A0, A1, A01, p, source, target, b.TermAs[Fun[A, A]]("f.map")),
							TransportValues.At(ambient, p, source, f),
							EtaleSiteParts.At(
								ambient, t, A0, A1, source, b.TermAs[etaleArrow]("curve_etale_automorphism(F, p).map(f)"), f),
							category.TripleSourceDef,
							category.TripleTargetDef,
							category.TripleMapDef))
				}))
			a.Show(
				"objects to objects and morphisms to morphisms",
				By(objects, morphisms))
		}),
})}

// AutomorphismTransportInverse — The inverse of a chart automorphism is a chart automorphism of the same base, and the transport along the automorphism undoes the transport along its inverse: on a triple because the image under the automorphism of an image under its inverse is the set, on a morphism because its map is zero off the function field of its target and the conjugate of the conjugate is the map there.
var AutomorphismTransportInverse = automorphismTransportInverseThm{family.Add(registry.ProofEntry{
	Name: "AutomorphismTransportInverse",
	Key:  "prop_816b9bca6618779a",
	Build: family.Theorem(Statement{
		Binders: "∀F:field_on(A). ∀t:A. ∀A₀ A₁ A₀₁:set(A). ∀p:permutation(A).",
		Hypotheses: []string{
			"chart_automorphism(F, A₀, A₁, A₀₁, permutation_map(p))",
		},
		Conclusion: "chart_automorphism(F, A₀, A₁, A₀₁, «τ») ∧ " +
			"(∀U:prod(set(A), prod(set(A), set(A))). " +
			"    curve_etale_automorphism(F, p).obj(«back».obj(U)) = U) ∧ " +
			"(∀f:morphism_triple(prod(set(A), prod(set(A), set(A))), A → A). " +
			"    f ∈ «site».morphisms ⇒ curve_etale_automorphism(F, p).map(«back».map(f)) = f)",
		Abbrev: Abbrev{
			{Name: "back", Text: "curve_etale_automorphism(F, permutation_inverse(p))"},
		},
	},
		func(
			a *Argument,
			F field.FieldFact[on.F],
			t *Expr[A],
			A0, A1, A01 *Expr[Set[A]],
			p *Expr[Permutation[A]],
			automorphism Fact,
		) {
			ambient := a.TermAs[FieldOps[A]]("F")
			fieldRing := a.TermAs[RingOps[A]]("field_ring(F)")
			inverse := a.TermAs[Permutation[A]]("permutation_inverse(p)")
			kept := a.Have(
				"a chart automorphism is a ring automorphism that keeps the base's three rings",
				"ring_isomorphism(field_ring(F), field_ring(F), permutation_map(p)) ∧ "+
					"image(permutation_map(p), A₀) = A₀ ∧ "+
					"image(permutation_map(p), A₁) = A₁ ∧ "+
					"image(permutation_map(p), A₀₁) = A₀₁",
				By(
					automorphism,
					At(
						invertible_lattice_pair.ChartAutomorphismDef.Inst[A](),
						ambient,
						A0,
						A1,
						A01,
						a.TermAs[Fun[A, A]]("permutation_map(p)"))))
			inverseAutomorphism := a.Have(
				"its inverse is a ring automorphism that keeps the three rings too",
				"chart_automorphism(F, A₀, A₁, A₀₁, «τ»)",
				By(
					kept,
					At(
						invertible_lattice_pair.ChartAutomorphismDef.Inst[A](),
						ambient,
						A0,
						A1,
						A01,
						a.TermAs[Fun[A, A]]("«τ»")),
					ring_homomorphism.PermutationIsomorphismInverse.At(fieldRing, p),
					symmetric_group.PermutationImageInverse.At(p, A0),
					symmetric_group.PermutationImageInverse.At(p, A1),
					symmetric_group.PermutationImageInverse.At(p, A01)))
			objects := a.Have(
				"on a triple, the image under the automorphism of the image under its inverse is the triple",
				"∀U:prod(set(A), prod(set(A), set(A))). curve_etale_automorphism(F, p).obj(«back».obj(U)) = U",
				Derive(func(b *Argument) {
					U := b.FixAs[etaleChart]("U")
					b.Show(
						"the two transports are the two images",
						By(
							At(
								TransportValues,
								ambient,
								p,
								b.TermAs[etaleChart]("etale_chart_image(«τ», U)")),
							At(TransportValues, ambient, inverse, U),
							ChartImageInverse.At(p, U)))
				}))
			morphisms := a.Have(
				"on a morphism, the conjugate of the conjugate is the map",
				Statement{
					Binders: "∀f:morphism_triple(prod(set(A), prod(set(A), set(A))), A → A).",
					Hypotheses: []string{
						"f ∈ «site».morphisms",
					},
					Conclusion: "curve_etale_automorphism(F, p).map(«back».map(f)) = f",
				},
				Derive(func(b *Argument) {
					f := b.FixAs[etaleArrow]("f")
					morphism := b.Assume()
					source := b.TermAs[etaleChart]("f.source")
					target := b.TermAs[etaleChart]("f.target")
					parts := b.Have(
						"a morphism is an embedding between two chart pairs",
						"etale_chart_pair(F, t, A₀, A₁, f.source) ∧ "+
							"etale_chart_pair(F, t, A₀, A₁, f.target) ∧ "+
							"etale_chart_embedding(F, A₀, A₁, f.source, f.target, f.map)",
						By(morphism, EtaleSiteParts.At(ambient, t, A0, A1, source, f, f)))
					normalized := b.Have(
						"the overlap ring of the target lies in the field, and the map is zero off its function field",
						"snd(snd(f.target)) ⊆ F.carrier ∧ "+
							"f.map = normalize_on(etale_chart_field(F, f.target), F.zero, f.map)",
						By(
							parts,
							curve_etale_objects.EtaleChartPairRings.Read(F).At(t, A0, A1, target),
							At(
								curve_etale_objects.EtaleChartEmbeddingDef.Inst[A](),
								ambient,
								A0,
								A1,
								source,
								target,
								b.TermAs[Fun[A, A]]("f.map"))))
					fieldImage := b.Have(
						"the function field of the image of the target "+
							"under the inverse is the image of its function field",
						"etale_chart_field(F, etale_chart_image(«τ», f.target)) = "+
							"image(«τ», etale_chart_field(F, f.target))",
						By(
							kept,
							normalized,
							ring_homomorphism.PermutationIsomorphismInverse.At(fieldRing, p),
							ChartFieldImage.Read(F).At(inverse, target)))
					_, ψDef := b.LetAs[Fun[A, A]](
						"ψ",
						"normalize_on(etale_chart_field(F, etale_chart_image(«τ», f.target)), "+
							"    F.zero, "+
							"    «τ» ∘ f.map ∘ permutation_map(permutation_inverse(permutation_inverse(p))))")
					undone := b.Have(
						"on the function field of the target, conjugating the inverse conjugate gives back the map",
						"∀x:A. x ∈ etale_chart_field(F, f.target) ⇒ permutation_map(p, ψ(«τ»(x))) = f.map(x)",
						Derive(func(c *Argument) {
							x := c.FixAs[A]("x")
							member := c.Assume()
							c.Show(
								"the inverse of the inverse is the automorphism, which undoes the inverse",
								By(
									ψDef,
									member,
									fieldImage,
									At(
										functions.NormalizeOnIn.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[A]()),
										c.TermAs[Set[A]]("etale_chart_field(F, etale_chart_image(«τ», f.target))"),
										c.TermAs[A]("F.zero"),
										c.TermAs[Fun[A, A]](
											"«τ» ∘ f.map ∘ permutation_map(permutation_inverse(permutation_inverse(p)))"),
										c.TermAs[A]("«τ»(x)")),
									functions.ComposeApply,
									symmetric_group.PermutationInverseInverse.At(p),
									symmetric_group.PermutationImageMember.At(
										inverse, c.TermAs[Set[A]]("etale_chart_field(F, f.target)"), c.TermAs[A]("«τ»(x)")),
									At(symmetric_group.MapInverseRight.Inst[A](), p, x),
									At(symmetric_group.MapInverseRight.Inst[A](), p, c.TermAs[A]("f.map(x)"))))
						}))
					inner := b.Have(
						"the transport along the inverse goes between the images under the inverse, with ψ as its map",
						"«back».map(f) = "+
							"mk_morphism(etale_chart_image(«τ», f.source), etale_chart_image(«τ», f.target), ψ)",
						By(ψDef, TransportValues.At(ambient, inverse, source, f)))
					outer := b.Have(
						"so the transport of that goes between the source "+
							"and the target, with the conjugate of ψ as its map",
						"curve_etale_automorphism(F, p).map(«back».map(f)) = "+
							"mk_morphism(f.source, "+
							"    f.target, "+
							"    normalize_on(etale_chart_field(F, f.target), F.zero, permutation_map(p) ∘ ψ ∘ «τ»))",
						inner.Rw(),
						By(
							TransportValues.At(ambient, p, source, b.TermAs[etaleArrow](
								"mk_morphism(etale_chart_image(«τ», f.source), etale_chart_image(«τ», f.target), ψ)")),
							category.TripleSourceDef,
							category.TripleTargetDef,
							category.TripleMapDef,
							ChartImageInverse.At(p, target),
							ChartImageInverse.At(p, source)))
					sameMap := b.Have(
						"the conjugate of ψ, normalized on the function field of the target, is the map",
						"normalize_on(etale_chart_field(F, f.target), F.zero, permutation_map(p) ∘ ψ ∘ «τ») = f.map",
						By(
							undone,
							normalized,
							At(
								functions.NormalizeOnEqIff.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[A]()),
								b.TermAs[Set[A]]("etale_chart_field(F, f.target)"),
								b.TermAs[A]("F.zero"),
								b.TermAs[Fun[A, A]]("permutation_map(p) ∘ ψ ∘ «τ»"),
								b.TermAs[Fun[A, A]]("f.map")),
							functions.ComposeApply))
					b.Show(
						"a morphism is its source, target and map",
						By(
							outer,
							sameMap,
							category.MorphismTripleData.Ext,
							category.TripleSourceDef,
							category.TripleTargetDef,
							category.TripleMapDef))
				}))
			a.Show(
				"the inverse is a chart automorphism, and the transport undoes its transport",
				By(inverseAutomorphism, objects, morphisms))
		}),
})}
