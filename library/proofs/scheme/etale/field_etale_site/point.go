// The embeddings into M are a point of the field site.

package field_etale_site

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/category/category"
	"github.com/euc-ai/xugo/library/proofs/category/site/site_points"
	"github.com/euc-ai/xugo/library/registry"
)

// FieldEtaleSitePointOn — over an algebraically closed M the embeddings of
// the objects into M, pushed along arrows, are a point of the field site.
var FieldEtaleSitePointOn = fieldEtaleSitePointOnThm{family.Add(registry.ProofEntry{
	Name: "FieldEtaleSitePointOn", Key: "prop_8751952b98ea555f",
	Build: family.Theorem(Statement{
		Binders:    "∀M:field_on(A). ∀K:set(A).",
		Hypotheses: []string{"algebraically_closed_field(M)", "subfield(M, K)"},
		Conclusion: "site_point(field_etale_site(M, K), " +
			"    field_etale_coverage(M, K), " +
			"    field_etale_lifts(M, K), " +
			"    field_etale_push)",
	}, func(a *Argument, ambient field.FieldFact[on.M], K *Expr[Set[A]], closed, base Fact) {
		M := a.TermAs[FieldOps[A]]("M")
		cat := a.Have(
			"the site is a category",
			"category(field_etale_site(M, K))",
			By(FieldEtaleCategory.Read(ambient).At(K)))
		copre := a.Have(
			"lifts form a covariant functor",
			"site_copresheaf(field_etale_site(M, K), field_etale_lifts(M, K), field_etale_push)",
			By(FieldEtaleCopresheaf.Read(ambient).At(K)))
		endpoints := At(FieldEtaleEndpoints, M, K)
		a.Show(
			"the lifts of the ambient geometric point give a point of the field site",
			Simp(Fwd(site_points.SitePointDef), Fwd(site_points.FilteringCopresheaf)),
			SplitConjAll(
				Case(
					"lifts are covariant in the object",
					By(copre)),
				Case(
					"the inclusion of K gives a lift",
					By(base, FieldEtalePointInhabited.Read(ambient).At(K))),
				Case(
					"two pointed objects have a common pointed refinement",
					Derive(func(b *Argument) {
						U := b.FixAs[Set[A]]("U")
						V := b.FixAs[Set[A]]("V")
						x := b.FixAs[Fun[A, A]]("x")
						y := b.FixAs[Fun[A, A]]("y")
						given := b.Assume()
						b.Show(
							"the common overfield of the two images gives the pointed span",
							Simp(Fwd(site_points.SitePointSpanDef)),
							By(given, closed, base, endpoints, FieldEtalePointPair.Read(ambient).At(K, U, V, x, y)))
					})),
				Case(
					"parallel arrows agreeing on a lift are equalized by the identity",
					Derive(func(b *Argument) {
						f := b.FixAs[fieldEtaleArrow]("f")
						g := b.FixAs[fieldEtaleArrow]("g")
						y := b.FixAs[Fun[A, A]]("y")
						given := b.Assume()
						same := b.Have(
							"the two arrows are equal by faithfulness at y",
							"f = g",
							By(given, endpoints.At(f), endpoints.At(g), FieldEtalePushFaithful.Read(ambient).At(K, f, g, y)))
						source := b.TermAs[Set[A]]("field_etale_site(M, K).source(f)")
						object := b.Have(
							"the source is an object",
							"field_etale_site(M, K).source(f) ∈ field_etale_site(M, K).objects",
							By(given, category.MorphismEnds.Read(cat).AsFact().At(f)))
						identity := b.Have(
							"the identity lies over the same object",
							"field_etale_site(M, K).identity(field_etale_site(M, K).source(f)) ∈ "+
								"field_etale_site(M, K).morphisms ∧ "+
								"field_etale_site(M, K).target( "+
								"    field_etale_site(M, K).identity(field_etale_site(M, K).source(f))) = "+
								"field_etale_site(M, K).source(f) ∧ "+
								"field_etale_site(M, K).source( "+
								"    field_etale_site(M, K).identity(field_etale_site(M, K).source(f))) = "+
								"field_etale_site(M, K).source(f)",
							By(object, category.IdentityMorphism.Read(cat).AsFact().At(source)))
						pushed := b.Have(
							"the identity preserves the given lift",
							"field_etale_push(field_etale_site(M, K).identity(field_etale_site(M, K).source(f)), y) = y",
							By(given, object, b.Unfolded(copre, site_points.SiteCopresheafDef)))
						pointedIdentity := b.Have(
							"the identity is an arrow of the point from the lift y to itself",
							"site_point_arrow(field_etale_site(M, K), "+
								"    field_etale_lifts(M, K), "+
								"    field_etale_push, "+
								"    field_etale_site(M, K).source(f), "+
								"    y, "+
								"    field_etale_site(M, K).identity(field_etale_site(M, K).source(f)), "+
								"    y)",
							Simp(Fwd(site_points.SitePointArrowDef)),
							By(given, identity, pushed))
						b.Take(
							b.TermAs[fieldEtaleArrow]("field_etale_site(M, K).identity(field_etale_site(M, K).source(f))"))
						b.Take(y)
						b.Show(
							"the identity with the original lift equalizes the arrows",
							By(same, pointedIdentity))
					})),
				Case(
					"every lift on a covered object comes from a member of the cover",
					Derive(func(b *Argument) {
						U := b.FixAs[Set[A]]("U")
						S := b.FixAs[Set[fieldEtaleArrow]]("S")
						x := b.FixAs[Fun[A, A]]("x")
						given := b.Assume()
						f, member := b.ObtainAs[fieldEtaleArrow](
							"choose an arrow in the nonempty cover",
							"∃f:morphism_triple(set(A), A → A). "+
								"    f ∈ S ∧ f ∈ field_etale_site(M, K).morphisms ∧ field_etale_site(M, K).target(f) = U",
							By(given, At(FieldEtaleCoverMembers, M, K, U, S)))
						b.Take(f)
						b.Show(
							"an embedding into the algebraically closed ambient field extends across f",
							By(
								given,
								closed,
								base,
								member,
								endpoints.At(f),
								FieldEtaleLiftAlongArrow.Read(ambient).At(K, f, x)))
					}))))
	}),
})}
