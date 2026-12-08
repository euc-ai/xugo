// component_extension.go — a cochain is determined by its values at the
// components of a decomposition, and any values there, natural in the
// object the component lives over, extend to a cochain; through a map of
// presheaves, lifts over the components lift a whole cochain.

package cech_complex

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/category/category"
	"github.com/euc-ai/xugo/library/proofs/category/site/site"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// CechExtendComponentValues — Values on the components of a
// decomposition extend to a natural cochain by restriction.
var CechExtendComponentValues = cechExtendComponentValuesThm{family.Add(registry.ProofEntry{
	Name: "CechExtendComponentValues",
	Key:  "prop_89b2e8df5473dab1",
	Build: family.Theorem(Statement{
		Binders: "∀C:category_ops(A, M). " +
			"∀F:(A → module_ops(B, D)). " +
			"∀res:(M → D → D). " +
			"∀S:set(M). " +
			"∀n:num. " +
			"∀N:set(prod(num, num → prod(M, M))). " +
			"∀v:(prod(num, num → prod(M, M)) → D).",
		Hypotheses: []string{
			"site_presheaf(C, λU:A. F(U).carrier, res)", "S ⊆ C.morphisms", "overlap_decomposition(C, S, n, N)",
			"∀c:prod(num, num → prod(M, M)). c ∈ N ⇒ v(c) ∈ «factor»(c).carrier",
		},
		Conclusion: "∃w:(prod(num, num → prod(M, M)) → D). " +
			"    w ∈ site_cech_terms(C, F, res, S, n) ∧ (∀c:prod(num, num → prod(M, M)). c ∈ N ⇒ w(c) = v(c))",
		Abbrev: Abbrev{
			{Name: "factor", Text: "λt:prod(num, num → prod(M, M)). F(overlap_source(C, t))"},
			{Name: "factors", Text: "λt:prod(num, num → prod(M, M)). λc:prod(num, num → prod(M, M)). λk:M. " +
				"    c ∈ N ∧ " +
				"    k ∈ C.morphisms ∧ " +
				"    C.source(k) = overlap_source(C, t) ∧ " +
				"    C.target(k) = overlap_source(C, c) ∧ " +
				"    t = overlap_pull(C, c, k)"},
		},
	}, func(
		b *Argument,
		C *Expr[CategoryOps[A, M]],
		F *Arrow[A, ModuleOps[B, D]],
		res *Arrow2[M, D, D],
		S *Expr[Set[M]],
		n *Expr[Nat],
		N *Expr[Set[overlapTuple]],
		v *Arrow[overlapTuple, D],
		given Fact,
	) {
		hypotheses := b.Conjuncts(
			given,
			"the carrier presheaf",
			"the family consists of morphisms",
			"the decomposition",
			"section values at components")
		carrierPresheaf, familyConsistsMorphisms, decomposition, sectionValuesComponents :=
			hypotheses[0], hypotheses[1], hypotheses[2], hypotheses[3]
		decomp := b.Conjuncts(
			b.Unfolded(decomposition, OverlapDecompositionDef),
			"all components are tuples",
			"the unique factorization through a component")
		presheaf := b.Conjuncts(
			b.Unfolded(carrierPresheaf, site.SitePresheafDef),
			"the category",
			"restriction preserves sections",
			"restriction along identities",
			"restriction along composites")
		w, extension := b.ObtainAs[Fun[overlapTuple, D]](
			"extend the component values along the factorization arrows",
			"∃w:(prod(num, num → prod(M, M)) → D). "+
				"    (∀t c:prod(num, num → prod(M, M)). ∀k:M. "+
				"        t ∈ overlap_tuples(C, S, n) ∧ «factors»(t, c, k) ⇒ w(t) = res(k, v(c))) ∧ "+
				"    (∀t:prod(num, num → prod(M, M)). t ∉ overlap_tuples(C, S, n) ⇒ w(t) = «factor»(t).zero)",
			By(
				decomposition,
				CechComponentsLift.At(C, S, n, N, res, v,
					b.TermAs[Fun[overlapTuple, D]]("λt:prod(num, num → prod(M, M)). «factor»(t).zero"))))
		rules := b.Conjuncts(
			extension,
			"the extended values on tuples",
			"the extended values off tuples")
		values := b.Have(
			"the extension takes section values at tuples",
			"∀t:prod(num, num → prod(M, M)). t ∈ overlap_tuples(C, S, n) ⇒ w(t) ∈ «factor»(t).carrier",
			Derive(func(c *Argument) {
				t := c.FixAs[overlapTuple]("t")
				valid := c.Assume()
				kComponent, k, factor := c.Obtain2As[overlapTuple, M](
					"choose the component and its factorization arrow",
					"∃c:prod(num, num → prod(M, M)). ∃k:M. «factors»(t, c, k)",
					By(valid, decomp[1].At(t)))
				c.Show(
					"restrict the component section along k",
					By(
						valid,
						factor,
						rules[0].At(t, kComponent, k),
						sectionValuesComponents.At(kComponent),
						presheaf[1].At(k, v.Apply(kComponent))))
			}))
		natural := b.Have(
			"the extension commutes with precomposition",
			Statement{
				Binders: "∀t:prod(num, num → prod(M, M)). ∀h:M.",
				Hypotheses: []string{
					"t ∈ overlap_tuples(C, S, n)",
					"h ∈ C.morphisms",
					"C.target(h) = overlap_source(C, t)",
				},
				Conclusion: "w(overlap_pull(C, t, h)) = res(h, w(t))",
			},
			Derive(func(c *Argument) {
				t, h := c.FixAs[overlapTuple]("t"), c.FixAs[M]("h")
				valid := c.Assume()
				cc, k, factor := c.Obtain2As[overlapTuple, M](
					"factor t through its component",
					"∃c:prod(num, num → prod(M, M)). ∃k:M. «factors»(t, c, k)",
					By(valid, decomp[1].At(t)))
				tuple := c.Have(
					"the component is a tuple",
					"c ∈ overlap_tuples(C, S, n)",
					BySets(decomp[0], factor, set_basic.SubsetDef))
				hk := c.TermAs[M]("C.compose(k, h)")
				th := c.TermAs[overlapTuple]("overlap_pull(C, t, h)")
				pulled := c.Have(
					"the pulled tuple has the same degree over the source of h",
					"overlap_pull(C, t, h) ∈ overlap_tuples(C, S, n) ∧ "+
						"overlap_source(C, overlap_pull(C, t, h)) = C.source(h)",
					By(presheaf[0], familyConsistsMorphisms, valid, OverlapPullTuple.At(C, S, n, t, h)))
				composite := c.Have(
					"the composite with h gives a factorization of the pulled tuple",
					"«factors»(overlap_pull(C, t, h), c, C.compose(k, h))",
					By(
						presheaf[0],
						valid,
						factor,
						tuple,
						pulled,
						category.CompositeMorphism.Read(presheaf[0]).AsFact().At(h, k),
						OverlapPullCompose.At(C, S, n, cc, k, h)))
				c.Show(
					"restrict along k and then h, or once along their composite",
					By(
						valid,
						factor,
						pulled,
						composite,
						rules[0].At(t, cc, k),
						rules[0].At(th, cc, hk),
						sectionValuesComponents.At(cc),
						presheaf[3].At(h, k, v.Apply(cc))))
			}))
		cochain := b.Have(
			"the extended function is a cochain",
			"w ∈ site_cech_terms(C, F, res, S, n)",
			By(values, rules[1], natural, InSiteCechTerms.At(C, F, res, S, n, w)))
		agrees := b.Have(
			"extension preserves every prescribed component value",
			"∀c:prod(num, num → prod(M, M)). c ∈ N ⇒ w(c) = v(c)",
			Derive(func(c *Argument) {
				cc := c.FixAs[overlapTuple]("c")
				component := c.Assume()
				tuple := c.Have(
					"the component is a tuple",
					"c ∈ overlap_tuples(C, S, n)",
					BySets(decomp[0], component, set_basic.SubsetDef))
				obj := c.Have(
					"the component lies over an object",
					"overlap_source(C, c) ∈ C.objects",
					By(presheaf[0], tuple, OverlapSourceObject.At(C, S, n, cc)))
				ident := c.TermAs[M]("C.identity(overlap_source(C, c))")
				U := c.TermAs[A]("overlap_source(C, c)")
				self := c.Have(
					"the component factors through itself via its identity",
					"«factors»(c, c, C.identity(overlap_source(C, c)))",
					By(
						component,
						obj,
						tuple,
						presheaf[0],
						category.IdentityMorphism.Read(presheaf[0]).AsFact().At(U),
						OverlapPullIdentity.At(C, S, n, cc)))
				c.Show(
					"restricting the component section along the identity fixes it",
					By(
						component,
						tuple,
						obj,
						self,
						sectionValuesComponents.At(cc),
						rules[0].At(cc, cc, ident),
						presheaf[2].At(U, v.Apply(cc))))
			}))
		b.Take(w)
		b.Show(
			"the extension has the desired values",
			By(Normalized, cochain, agrees))
	}),
})}

// CechMapLiftComponents lifts a cochain once its values at the
// components of a decomposition can be lifted.
var CechMapLiftComponents = cechMapLiftComponentsThm{family.Add(registry.ProofEntry{
	Name: "CechMapLiftComponents",
	Key:  "prop_38279dc96632bb83",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A, M). " +
			"∀F:(A → module_ops(B, D)). " +
			"∀res:(M → D → D). " +
			"∀G:(A → module_ops(B, E)). " +
			"∀res':(M → E → E). " +
			"∀S:set(M). " +
			"∀φ:(A → D → E). " +
			"∀n:num. " +
			"∀N:set(prod(num, num → prod(M, M))). " +
			"∀β:(prod(num, num → prod(M, M)) → E).",
		Hypotheses: []string{"module_site_presheaf(R, C, F, res)", "S ⊆ C.morphisms",
			"site_sheaf_map(R, C, F, res, G, res', φ)", "overlap_decomposition(C, S, n, N)",
			"β ∈ site_cech_terms(C, G, res', S, n)",
			"∀c:prod(num, num → prod(M, M)). c ∈ N ⇒ (∃x:D. x ∈ F(«W»(c)).carrier ∧ φ(«W»(c), x) = β(c))"},
		Conclusion: "∃α:(prod(num, num → prod(M, M)) → D). " +
			"    α ∈ site_cech_terms(C, F, res, S, n) ∧ «map»(α) = β",
		Abbrev: Abbrev{
			{Name: "map", Text: "site_cech_map(C, G, S, φ)"},
			{Name: "W", Text: "λt:prod(num, num → prod(M, M)). overlap_source(C, t)"},
		},
	}, func(
		b *Argument,
		R *Expr[RingOps[B]],
		C *Expr[CategoryOps[A, M]],
		F *Arrow[A, ModuleOps[B, D]],
		res *Arrow2[M, D, D],
		G *Arrow[A, ModuleOps[B, E]],
		resPrime *Arrow2[M, E, E],
		S *Expr[Set[M]],
		φ *Arrow2[A, D, E],
		n *Expr[Nat],
		N *Expr[Set[overlapTuple]],
		β *Arrow[overlapTuple, E],
		given Fact,
	) {
		hypotheses := b.Conjuncts(
			given,
			"the source presheaf",
			"the cover arrows",
			"a map of presheaves",
			"the decomposition",
			"the target cochain",
			"each component value lifts")
		sourcePresheaf, coverArrows, mapPresheaves, decomposition, targetCochain, eachComponentValue :=
			hypotheses[0], hypotheses[1], hypotheses[2], hypotheses[3], hypotheses[4], hypotheses[5]
		sets := site.ModulePresheafSets.Read(sourcePresheaf).AsFact()
		cat := b.Have(
			"the base of the site is a category",
			"category(C)",
			By(sets, site.SitePresheafDef.At(C, b.TermAs[Fun2[A, D, Bool]]("λW:A. F(W).carrier"), res)))
		components := b.Conjuncts(
			b.Unfolded(decomposition, OverlapDecompositionDef),
			"the components are tuples",
			"factorization through components")
		v, chosen := b.ObtainAs[Fun[overlapTuple, D]](
			"choose a lift at each component",
			"∃v:(prod(num, num → prod(M, M)) → D). ∀c:prod(num, num → prod(M, M)). "+
				"    c ∈ N ⇒ v(c) ∈ F(«W»(c)).carrier ∧ φ(«W»(c), v(c)) = β(c)",
			By(
				eachComponentValue,
				functions.ChooseOn.At(b.TermAs[Fun2[overlapTuple, D, Bool]](
					"λc:prod(num, num → prod(M, M)). λx:D. x ∈ F(«W»(c)).carrier ∧ φ(«W»(c), x) = β(c)"), N)))
		carried := b.Have(
			"the chosen lifts are sections over each component",
			"∀c:prod(num, num → prod(M, M)). c ∈ N ⇒ v(c) ∈ F(«W»(c)).carrier",
			By(Normalized, chosen))
		α, lift := b.ObtainAs[Fun[overlapTuple, D]](
			"extend the lifts to a cochain",
			"∃α:(prod(num, num → prod(M, M)) → D). "+
				"    α ∈ site_cech_terms(C, F, res, S, n) ∧ (∀c:prod(num, num → prod(M, M)). c ∈ N ⇒ α(c) = v(c))",
			By(sets, coverArrows, decomposition, carried, CechExtendComponentValues.At(C, F, res, S, n, N, v)))
		parts := b.Conjuncts(
			lift,
			"the extended cochain",
			"its component values")
		mapped := b.Have(
			"the image of the extended cochain is a cochain",
			"«map»(α) ∈ site_cech_terms(C, G, res', S, n)",
			By(
				cat,
				coverArrows,
				mapPresheaves,
				parts[0],
				CechMapTerms.At(R, C, F, res, G, resPrime, S, φ, n, α)))
		equal := b.Have(
			"the image agrees with the target on each component",
			"∀c:prod(num, num → prod(M, M)). c ∈ N ⇒ «map»(α, c) = β(c)",
			Derive(func(c *Argument) {
				k := c.FixAs[overlapTuple]("c")
				in := c.Assume()
				valid := c.Have(
					"the component is a tuple of degree n",
					"c ∈ overlap_tuples(C, S, n)",
					BySets(in, components[0], set_basic.SubsetDef))
				c.Show(
					"the chosen section maps to the target coordinate",
					By(in, valid, parts[1].At(k), chosen.At(k), CechMapAtDegree.At(C, G, S, φ, n, α, k)))
			}))
		b.Take(α)
		b.Show(
			"components determine the target cochain",
			By(
				parts[0],
				decomposition,
				targetCochain,
				mapped,
				equal,
				CechComponentsDetermine.At(C, G, resPrime, S, n, N, b.TermAs[Fun[overlapTuple, E]]("«map»(α)"), β)))
	}),
})}
