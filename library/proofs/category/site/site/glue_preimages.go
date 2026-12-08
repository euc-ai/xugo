// glue_preimages.go — under an objectwise injective map of sheaves of
// modules, local preimages over a covering family glue to a preimage.

package site

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/category/category"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/registry"
)

// GlueSectionPreimages — Under an objectwise injective map of sheaves,
// local preimages over a covering family glue to a global preimage.
var GlueSectionPreimages = glueSectionPreimagesThm{family.Add(registry.ProofEntry{
	Name: "GlueSectionPreimages",
	Key:  "prop_1ba1f5c9a9dc5a0",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A, M). " +
			"∀J:(A → set(set(M))). " +
			"∀F:(A → module_ops(B, D)). " +
			"∀res:(M → D → D). " +
			"∀G:(A → module_ops(B, E)). " +
			"∀res':(M → E → E). " +
			"∀φ:(A → D → E). " +
			"∀U:A. " +
			"∀s:E. " +
			"∀T:set(M).",
		Hypotheses: []string{
			"coverage(C, J)",
			"module_site_sheaf(R, C, J, F, res)",
			"module_site_sheaf(R, C, J, G, res')",
			"site_sheaf_map(R, C, F, res, G, res', φ)",
			"∀W:A. W ∈ C.objects ⇒ injective_on(F(W).carrier, φ(W))",
			"U ∈ C.objects",
			"s ∈ G(U).carrier",
			"T ∈ J(U)",
			"∀f:M. f ∈ T ⇒ (∃u:D. u ∈ F(C.source(f)).carrier ∧ φ(C.source(f), u) = res'(f, s))",
		},
		Conclusion: "∃u:D. u ∈ F(U).carrier ∧ φ(U, u) = s",
		Abbrev: Abbrev{
			{Name: "choices", Text: "λf:M. εu:D. u ∈ F(C.source(f)).carrier ∧ φ(C.source(f), u) = res'(f, s)"},
		},
	}, func(
		b *Argument,
		R *Expr[RingOps[B]],
		C *Expr[CategoryOps[A, M]],
		J *Arrow2[A, Set[M], Bool],
		F *Arrow[A, ModuleOps[B, D]],
		res *Arrow2[M, D, D],
		G *Arrow[A, ModuleOps[B, E]],
		resPrime *Arrow2[M, E, E],
		φ *Arrow2[A, D, E],
		U *Expr[A],
		s *Expr[E],
		T *Expr[Set[M]],
		given Fact,
	) {
		facts := b.Conjuncts(
			given,
			"the coverage",
			"the source sheaf",
			"the target sheaf",
			"the sheaf map",
			"injectivity on sections",
			"U is an object",
			"s is a section",
			"the cover of U",
			"the local preimages")
		coverage, sourceSheaf, targetSheaf, sheafMap := facts[0], facts[1], facts[2], facts[3]
		injective, section, localPreimages := facts[4], facts[6], facts[8]
		covers := b.Conjuncts(
			b.Unfolded(coverage, CoverageDef),
			"the category",
			"covering arrows",
			"identities",
			"pullbacks",
			"composite coverings")
		cat, arrowsInto := covers[0], covers[1]
		components := SheafMapLinear.Read(sheafMap).AsFact()
		natural := SheafMapNatural.Read(sheafMap).AsFact()
		source := b.Conjuncts(
			b.Unfolded(sourceSheaf, ModuleSiteSheafDef),
			"the source presheaf of modules",
			"the sheaf of source carriers")
		target := b.Conjuncts(
			b.Unfolded(targetSheaf, ModuleSiteSheafDef),
			"the target presheaf of modules",
			"the sheaf of target carriers")
		sourceCarriers, targetCarriers := source[1], target[1]
		sourceLaws := b.Conjuncts(
			b.Unfolded(sourceCarriers, SiteSheafDef),
			"a presheaf",
			"separatedness",
			"gluing")
		sourcePresheaf, gluing := sourceLaws[0], sourceLaws[2]
		targetLaws := b.Conjuncts(
			b.Unfolded(targetCarriers, SiteSheafDef),
			"a presheaf",
			"separatedness",
			"gluing")
		targetPresheaf, separated := targetLaws[0], targetLaws[1]
		sections := ReadPresheaf(b, sourcePresheaf)
		targetSections := ReadPresheaf(b, targetPresheaf)
		choose := b.Have(
			"the chosen local sections map to the restrictions of s",
			"∀f:M. f ∈ T ⇒ «choices»(f) ∈ F(C.source(f)).carrier ∧ φ(C.source(f), «choices»(f)) = res'(f, s)",
			Derive(func(c *Argument) {
				f := c.FixAs[M]("f")
				member := c.Assume()
				allowed := c.Have(
					"a preimage exists above the covering arrow",
					"∃u:D. u ∈ F(C.source(f)).carrier ∧ φ(C.source(f), u) = res'(f, s)",
					By(member, localPreimages.At(f)))
				c.Show(
					"the choice belongs to the preimage",
					By(allowed))
			}))
		arrows := b.Have(
			"members of T are morphisms into U",
			"∀f:M. f ∈ T ⇒ f ∈ C.morphisms ∧ C.target(f) = U",
			Derive(func(c *Argument) {
				f := c.FixAs[M]("f")
				c.Show(
					"the coverage gives the endpoint",
					By(given, c.Assume(), arrowsInto.At(U, T, f)))
			}))
		compatible := b.Have(
			"the chosen local sections agree on every common refinement",
			Statement{
				Binders: "∀f f' g g':M.",
				Hypotheses: []string{
					"f ∈ T",
					"f' ∈ T",
					"g ∈ C.morphisms",
					"g' ∈ C.morphisms",
					"C.target(g) = C.source(f)",
					"C.target(g') = C.source(f')",
					"C.source(g) = C.source(g')",
					"C.compose(f, g) = C.compose(f', g')",
				},
				Conclusion: "res(g, «choices»(f)) = res(g', «choices»(f'))",
			},
			Derive(func(c *Argument) {
				f, fPrime, g, gPrime := c.FixAs[M]("f"), c.FixAs[M]("f'"), c.FixAs[M]("g"), c.FixAs[M]("g'")
				span := c.Assume()
				W := c.TermAs[A]("C.source(g)")
				x := c.TermAs[D]("«choices»(f)")
				y := c.TermAs[D]("«choices»(f')")
				first := c.Have(
					"the first restricted preimage maps to the composite restriction of s",
					"res(g, «choices»(f)) ∈ F(C.source(g)).carrier ∧ "+
						"φ(C.source(g), res(g, «choices»(f))) = res'(C.compose(f,g), s)",
					By(
						section,
						span,
						arrows.At(f),
						choose.At(f),
						sections.Carry.At(g, x),
						natural.At(g, x),
						targetSections.TwoSteps.At(g, f, s)))
				second := c.Have(
					"the second restricted preimage maps to the same composite restriction",
					"res(g', «choices»(f')) ∈ F(C.source(g)).carrier ∧ "+
						"φ(C.source(g), res(g', «choices»(f'))) = res'(C.compose(f',g'), s)",
					By(
						section,
						span,
						arrows.At(fPrime),
						choose.At(fPrime),
						sections.Carry.At(gPrime, y),
						natural.At(gPrime, y),
						targetSections.TwoSteps.At(gPrime, fPrime, s)))
				inj := c.Have(
					"the section map at the common source is injective",
					"injective_on(F(C.source(g)).carrier, φ(C.source(g)))",
					By(span, category.MorphismEnds.Read(cat).AsFact().At(g), injective.At(W)))
				c.Show(
					"injectivity identifies the two restricted sections",
					By(
						first,
						second,
						span,
						c.Unfolded(inj, functions.InjectiveOnDef).At(res.Apply(g, x), res.Apply(gPrime, y))))
			}))
		u, glue := b.ObtainAs[D](
			"glue the locally chosen sections",
			"∃u:D. u ∈ F(U).carrier ∧ (∀f:M. f ∈ T ⇒ res(f, u) = «choices»(f))",
			By(given, choose, compatible, gluing.At(U, T, b.TermAs[Fun[M, D]]("«choices»"))))
		restriction := b.Conjuncts(
			glue,
			"the glued section",
			"its restrictions")
		glued, restricts := restriction[0], restriction[1]
		image := b.Have(
			"the image of the glued section is a target section",
			"φ(U, u) ∈ G(U).carrier",
			By(
				given,
				glued,
				components.At(U),
				module_homomorphism.HomIn.At(R, F.Apply(U), G.Apply(U), b.TermAs[Fun[D, E]]("φ(U)"), u)))
		agreement := b.Have(
			"the image and s have the same restrictions on T",
			"∀f:M. f ∈ T ⇒ res'(f, φ(U, u)) = res'(f, s)",
			Derive(func(c *Argument) {
				f := c.FixAs[M]("f")
				member := c.Assume()
				c.Show(
					"each local section lifts the corresponding restriction of s",
					By(member, arrows.At(f), glued, restricts.At(f), choose.At(f), natural.At(f, u)))
			}))
		b.Take(u)
		b.Show(
			"separatedness identifies the image of the glued section with s",
			By(given, glued, image, agreement, separated.At(U, T, φ.Apply(U, u), s)))
	}),
})}
