// Parallel arrows of the site are told apart by a lift, and so by any arrow into
// their common source: the push of a lift is faithful, and every arrow is an
// epimorphism.

package field_etale_site

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/category/category"
	"github.com/euc-ai/xugo/library/proofs/category/site/site_points"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/registry"
)

// FieldEtalePushFaithful — if parallel morphisms carry a lift to the same
// lift, their embeddings agree on the target field and hence are equal.
var FieldEtalePushFaithful = fieldEtalePushFaithfulThm{family.Add(registry.ProofEntry{
	Name: "FieldEtalePushFaithful", Key: "prop_2bb27122620fac28",
	Build: family.Theorem(Statement{
		Binders: "∀M:field_on(A). ∀K:set(A). ∀f g:morphism_triple(set(A), A → A). ∀y:(A → A).",
		Hypotheses: []string{
			"f ∈ field_etale_site(M, K).morphisms",
			"g ∈ field_etale_site(M, K).morphisms",
			"f.source = g.source",
			"f.target = g.target",
			"y ∈ field_etale_lifts(M, K, f.source)",
			"field_etale_push(f, y) = field_etale_push(g, y)",
		},
		Conclusion: "f = g",
	}, func(
		a *Argument,
		ambient field.FieldFact[on.M],
		K *Expr[Set[A]],
		f, g *Expr[MorphismTriple[Set[A], Fun[A, A]]],
		y *Arrow[A, A],
		fArrow, gArrow, sameSource, sameTarget, lift, samePush Fact,
	) {
		M := a.TermAs[FieldOps[A]]("M")
		source := a.TermAs[Set[A]]("f.source")
		hom := a.Have(
			"the lift is a field embedding into M",
			"ring_homomorphism(«r»(f.source), field_ring(M), y)",
			BySets(a.Unfolded(lift, FieldEtaleLiftsDef)))
		injective := a.Have(
			"the lift is injective on the common source, a subfield of M",
			"injective_on(f.source, y)",
			By(
				ambient,
				fArrow,
				FieldEtaleArrowIff.At(M, K, f),
				FieldEtaleObjectIff.At(M, K, source),
				hom,
				ring_homomorphism.SubfieldHomomorphismEmbedding.At(M, M, source, y)))
		fMap := a.Have(
			"the first arrow is a normalized ring map",
			"ring_homomorphism(«r»(f.target), «r»(f.source), f.map) ∧ "+
				"normalize_on(f.target, junk, f.map) = f.map",
			By(fArrow, FieldEtaleArrowIff.At(M, K, f)))
		gMap := a.Have(
			"the second arrow is a normalized ring map",
			"ring_homomorphism(«r»(g.target), «r»(g.source), g.map) ∧ "+
				"normalize_on(g.target, junk, g.map) = g.map",
			By(gArrow, FieldEtaleArrowIff.At(M, K, g)))
		into := a.Have(
			"both maps send their common target into their common source",
			"∀a:A. a ∈ f.target ⇒ f.map(a) ∈ f.source ∧ g.map(a) ∈ f.source",
			Derive(func(b *Argument) {
				t := b.FixAs[A]("a")
				inside := b.Assume()
				b.Show(
					"apply the carrier condition of each ring homomorphism",
					By(
						inside,
						sameSource,
						sameTarget,
						fMap,
						gMap,
						ring_homomorphism.MapIn.At(
							b.TermAs[RingOps[A]]("«r»(f.target)"),
							b.TermAs[RingOps[A]]("«r»(f.source)"),
							b.TermAs[Fun[A, A]]("f.map"),
							t),
						ring_homomorphism.MapIn.At(
							b.TermAs[RingOps[A]]("«r»(g.target)"),
							b.TermAs[RingOps[A]]("«r»(g.source)"),
							b.TermAs[Fun[A, A]]("g.map"),
							t)))
			}))
		normalized := a.Have(
			"the two normalized composites with y coincide",
			"normalize_on(f.target, junk, y ∘ f.map) = normalize_on(f.target, junk, y ∘ g.map)",
			By(samePush, sameTarget, FieldEtalePushDef.At(f, y), FieldEtalePushDef.At(g, y)))
		pushed := a.Have(
			"their values agree under y on the common target",
			"∀a:A. a ∈ f.target ⇒ y(f.map(a)) = y(g.map(a))",
			normalized.Simp(Fwd(functions.NormalizeOnEqIff), Fwd(functions.ComposeApply)),
			By(normalized))
		values := a.Have(
			"injectivity of y identifies the two field-map values",
			"∀a:A. a ∈ f.target ⇒ f.map(a) = g.map(a)",
			By(pushed, into, injective, functions.InjectiveOnDef))
		agree := a.Have(
			"the maps have the same normalization",
			"normalize_on(f.target, junk, f.map) = normalize_on(f.target, junk, g.map)",
			By(values, functions.NormalizeOnEqIff))
		maps := a.Have(
			"each map already is that normalization",
			"f.map = g.map",
			By(agree, fMap, gMap, sameTarget))
		a.Show(
			"the two triples agree on their endpoints and their map",
			By(sameSource, sameTarget, maps, category.MorphismTripleData.Ext))
	}),
})}

// fieldEtaleArrowEpimorphism — every arrow of the site is an epimorphism:
// parallel arrows that agree after a common arrow into their source are
// equal, since both push the lift that arrow makes of an inclusion to one lift.
var fieldEtaleArrowEpimorphism = fieldEtaleArrowEpimorphismThm{family.Add(registry.ProofEntry{
	Name: "fieldEtaleArrowEpimorphism", Key: "prop_957888d8640d9693",
	Build: family.Theorem(Statement{
		Binders: "∀M:field_on(A). ∀K:set(A). ∀f g h:morphism_triple(set(A), A → A).",
		Hypotheses: []string{
			"f ∈ field_etale_site(M, K).morphisms",
			"g ∈ field_etale_site(M, K).morphisms",
			"h ∈ field_etale_site(M, K).morphisms",
			"f.source = g.source",
			"f.target = g.target",
			"h.target = f.source",
			"field_etale_site(M, K).compose(f, h) = field_etale_site(M, K).compose(g, h)",
		},
		Conclusion: "f = g",
	}, func(
		a *Argument,
		ambient field.FieldFact[on.M],
		K *Expr[Set[A]],
		f, g, h *Expr[MorphismTriple[Set[A], Fun[A, A]]],
		fArrow, gArrow, hArrow, sameSource, sameTarget, compatible, equal Fact,
	) {
		M := a.TermAs[FieldOps[A]]("M")
		lifts := a.Have(
			"the lifts are a copresheaf on the field site",
			"site_copresheaf(field_etale_site(M, K), field_etale_lifts(M, K), field_etale_push)",
			By(FieldEtaleCopresheaf.Read(ambient).At(K)))
		pushIn := site_points.CopresheafPushes.Read(lifts).AsFact()
		pushComposite := site_points.CopresheafCompose.Read(lifts).AsFact()
		W := a.TermAs[Set[A]]("h.source")
		z := a.TermAs[Fun[A, A]]("«inclusion of»(h.source)")
		y := a.TermAs[Fun[A, A]]("field_etale_push(h, «inclusion of»(h.source))")
		lift := a.Have(
			"the inclusion is a lift on the source of h",
			"«inclusion of»(h.source) ∈ field_etale_lifts(M, K, h.source)",
			By(hArrow, FieldEtaleArrowIff.At(M, K, h), FieldEtaleInclusionLift.Read(ambient).At(K, W)))
		pushed := a.Have(
			"h carries the inclusion to a lift on the common source of f and g",
			"field_etale_push(h, «inclusion of»(h.source)) ∈ field_etale_lifts(M, K, f.source)",
			By(hArrow, lift, compatible, At(FieldEtaleEndpoints, M, K, h), pushIn.At(h, z)))
		agree := a.Have(
			"f and g agree at the lift obtained from h",
			"field_etale_push(f, field_etale_push(h, «inclusion of»(h.source))) = "+
				"field_etale_push(g, field_etale_push(h, «inclusion of»(h.source)))",
			By(
				hArrow,
				fArrow,
				gArrow,
				compatible,
				sameSource,
				lift,
				equal,
				At(FieldEtaleEndpoints, M, K, h),
				At(FieldEtaleEndpoints, M, K, f),
				At(FieldEtaleEndpoints, M, K, g),
				pushComposite.At(h, f, z),
				pushComposite.At(h, g, z)))
		a.Show(
			"faithfulness of the lift cancels the common incoming arrow",
			By(
				fArrow,
				gArrow,
				sameSource,
				sameTarget,
				pushed,
				agree,
				FieldEtalePushFaithful.Read(ambient).At(K, f, g, y)))
	}),
})}
