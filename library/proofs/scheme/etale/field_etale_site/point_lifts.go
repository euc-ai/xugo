// The inclusion into the ambient field is a lift at every object.

package field_etale_site

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/category/category"
	"github.com/euc-ai/xugo/library/proofs/category/site/site_points"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// FieldEtaleInclusionLift — the inclusion of a finite separable extension
// into the ambient field, normalized on that extension, lifts the point.
var FieldEtaleInclusionLift = fieldEtaleInclusionLiftThm{family.Add(registry.ProofEntry{
	Name: "FieldEtaleInclusionLift", Key: "prop_be922752a2b72a30",
	Build: family.Theorem(Statement{
		Binders:    "∀M:field_on(A). ∀K E:set(A).",
		Hypotheses: []string{"E ∈ field_etale_site(M, K).objects"},
		Conclusion: "«inclusion» ∈ field_etale_lifts(M, K, E)",
		Abbrev:     Abbrev{{Name: "inclusion", Text: "normalize_on(E, junk, λx:A. x)"}},
	}, func(a *Argument, ambient field.FieldFact[on.M], K, E *Expr[Set[A]], object Fact) {
		M := a.TermAs[FieldOps[A]]("M")
		data := a.Have(
			"E is a subfield containing K",
			"subfield(M, E) ∧ K ⊆ E",
			By(object, FieldEtaleObjectIff.At(M, K, E)))
		normalized := a.Have(
			"the inclusion of the subfield E, normalized off E, is a ring homomorphism into M",
			"ring_homomorphism(«r»(E), field_ring(M), «inclusion»)",
			By(
				data,
				ring_homomorphism.SubfieldInclusionHom.Read(ambient).At(E),
				ring_homomorphism.RingHomNormalize.At(a.TermAs[RingOps[A]]("«r»(E)"),
					a.TermAs[RingOps[A]]("field_ring(M)"),
					a.TermAs[A]("junk"),
					a.TermAs[Fun[A, A]]("λx:A. x"))))
		a.Show(
			"the normalized inclusion fixes K and is a lift over E",
			Simp(Fwd(FieldEtaleLiftsDef)),
			BySets(
				data,
				normalized,
				set_basic.SubsetDef,
				functions.NormalizeOnIn,
				functions.NormalizeOnIdempotent))
	}),
})}

// FieldEtaleConservative — once the embeddings into M give a point, that
// point detects covers. Any family hitting its inclusion lift is nonempty.
var FieldEtaleConservative = fieldEtaleConservativeThm{family.Add(registry.ProofEntry{
	Name: "FieldEtaleConservative", Key: "prop_47ff20a588801978",
	Build: family.Theorem(Statement{
		Binders: "∀M:field_on(A). ∀K:set(A). ∀X:set(I).",
		Hypotheses: []string{
			"site_point(field_etale_site(M, K), " +
				"    field_etale_coverage(M, K), " +
				"    field_etale_lifts(M, K), " +
				"    field_etale_push)",
			"¬(X = ∅)",
		},
		Conclusion: "conservative_points(field_etale_site(M, K), " +
			"    field_etale_coverage(M, K), " +
			"    X, " +
			"    λi:I. field_etale_lifts(M, K), " +
			"    λi:I. field_etale_push)",
	}, func(
		a *Argument,
		ambient field.FieldFact[on.M],
		K *Expr[Set[A]],
		X *Expr[Set[I]],
		point, inhabited Fact,
	) {
		cat := a.Have(
			"the normalized embeddings form a category",
			"category(field_etale_site(M, K))",
			By(FieldEtaleCategory.Read(ambient).At(K)))
		a.Show(
			"the point detects a covering family from any of its copies in X",
			Simp(Fwd(site_points.ConservativePointsDef)),
			SplitConj(
				Case(
					"every index names the given point",
					By(point)),
				Case(
					"a family hitting every lift is itself a covering refinement",
					Derive(func(b *Argument) {
						U := b.FixAs[Set[A]]("U")
						S := b.FixAs[Set[MorphismTriple[Set[A], Fun[A, A]]]]("S")
						reaches := b.Assume()
						lift := b.Have(
							"the inclusion of U into M lifts the point",
							"normalize_on(U, junk, λa:A. a) ∈ field_etale_lifts(M, K, U)",
							By(ambient, reaches, At(FieldEtaleInclusionLift, b.TermAs[FieldOps[A]]("M"), K, U)))
						nonempty := b.Have(
							"a member of S reaches the inclusion lift at an index of X",
							"¬(S = ∅)",
							By(inhabited, reaches, lift, set_basic.MemberNotEmpty.At(X), set_basic.MemberNotEmpty.At(S)))
						b.Take(S)
						b.Do(SplitConj(
							Case(
								"S is a nonempty family of arrows into U",
								Simp(Fwd(FieldEtaleCoverageDef)),
								BySets(nonempty, reaches)),
							Case(
								"each member refines itself by the identity of its source",
								Derive(func(c *Argument) {
									h := c.FixAs[MorphismTriple[Set[A], Fun[A, A]]]("h")
									member := c.Assume()
									morphism := c.Have(
										"h is an arrow of the site",
										"h ∈ field_etale_site(M, K).morphisms",
										By(reaches, member))
									c.Take(h)
									c.Take(c.TermAs[MorphismTriple[Set[A], Fun[A, A]]]("field_etale_site(M, K).identity(h.source)"))
									c.Show(
										"the identity at the source has the required ends and is a right unit for h",
										By(
											member,
											morphism,
											At(category.MorphismEnds.Read(cat), h),
											At(category.IdentityMorphism.Read(cat), c.TermAs[Set[A]]("h.source")),
											At(category.RightUnit.Read(cat), h)))
								}))))
					}))))
	}),
})}
