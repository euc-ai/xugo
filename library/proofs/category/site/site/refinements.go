// refinements.go — the refinement of one family of morphisms by another.
// A family each of whose members factors through a member of a second
// refines it, a functor one-to-one on morphisms carries refinements to
// refinements of the images, and two covering families of an object have
// a common covering refinement, the composites of one with the pullbacks
// of the other.

package site

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/category/category"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/registry"
)

// SiteRefinementDef — A refinement of one family of morphisms by another: each member of the second factors through a chosen member of the first.
var SiteRefinementDef = siteRefinementDefThm{family.Define(registry.DefEntry{
	Name:  "SiteRefinementDef",
	Key:   "prop_eeafb471f055f42c",
	Const: "site_refinement",
	Type:  "category_ops(A, M) → set(M) → set(M) → (M → prod(M, M)) → bool",
	Equations: []string{
		"∀C:category_ops(A, M). ∀S S':set(M). ∀ρ:(M → prod(M, M)). " +
			"    site_refinement(C, S, S', ρ) ⇔ " +
			"    (∀h:M. " +
			"        h ∈ S' ⇒ " +
			"        fst(ρ(h)) ∈ S ∧ " +
			"        snd(ρ(h)) ∈ C.morphisms ∧ " +
			"        C.source(snd(ρ(h))) = C.source(h) ∧ " +
			"        C.target(snd(ρ(h))) = C.source(fst(ρ(h))) ∧ " +
			"        C.compose(fst(ρ(h)), snd(ρ(h))) = h)",
	},
	Reading: "S' refines S through ρ: ρ sends a member h of S' to a member f of S and a morphism " +
		"k with f ∘ k = h. The choice ρ is data; two choices give homotopic maps of Čech complexes.",
})}

// refinementFromFactors — a family T each of whose members factors through
// a member of S refines S: a factorization chosen for each member is the
// refinement map.
var refinementFromFactors = refinementFromFactorsThm{family.Add(registry.ProofEntry{
	Name: "refinementFromFactors",
	Key:  "prop_efcfb98800a673d7",
	Build: family.Theorem(Statement{
		Binders:    "∀C:category_ops(A,M). ∀S T:set(M).",
		Hypotheses: []string{"∀h:M. h∈T ⇒ ∃p:prod(M,M). «factor»(h,p)"},
		Conclusion: "∃ρ:(M→prod(M,M)). site_refinement(C,S,T,ρ)",
		Abbrev: Abbrev{
			{Name: "factor", Text: "λh:M. λp:prod(M,M). " +
				"    fst(p)∈S ∧ " +
				"    snd(p)∈C.morphisms ∧ " +
				"    C.source(snd(p))=C.source(h) ∧ " +
				"    C.target(snd(p))=C.source(fst(p)) ∧ " +
				"    C.compose(fst(p),snd(p))=h"},
			{Name: "choose", Text: "λh:M. εp:prod(M,M). «factor»(h,p)"},
		},
	}, func(b *Argument, C *Expr[CategoryOps[A, M]], S, T *Expr[Set[M]], given Fact) {
		ρ := b.TermAs[Fun[M, Prod[M, M]]]("«choose»")
		selected := b.Have(
			"each member has the chosen refinement factor",
			"∀h:M. h∈T ⇒ «factor»(h,«choose»(h))",
			Derive(func(c *Argument) {
				h := c.FixAs[M]("h")
				exists := c.Have(
					"the refining member has a factor",
					"∃p:prod(M,M). «factor»(h,p)",
					By(c.Assume(), given.At(h)))
				c.Show(
					"the selected factor satisfies the refinement law",
					By(HilbertDenoted, exists))
			}))
		b.Take(ρ)
		b.Show(
			"the selected factorizations give a refinement",
			By(selected, SiteRefinementDef.At(C, S, T, ρ)))
	}),
})}

// CommonCoverRefinement — any two covering families S and S' of an object
// U have a common covering refinement: pull S' back along each member f of
// S to a covering family of the source of f, and compose; each composite
// factors through S by construction and through S' by the pullback.
var CommonCoverRefinement = commonCoverRefinementThm{family.Add(registry.ProofEntry{
	Name: "CommonCoverRefinement",
	Key:  "prop_c355af7553d25d89",
	Build: family.Theorem(Statement{
		Binders:    "∀C:category_ops(A,M). ∀J:(A→set(set(M))). ∀U:A. ∀S S':set(M).",
		Hypotheses: []string{"coverage(C,J)", "U∈C.objects", "S∈J(U)", "S'∈J(U)"},
		Conclusion: "∃T:set(M). ∃ρ τ:(M→prod(M,M)). " +
			"    T∈J(U) ∧ site_refinement(C,S,T,ρ) ∧ site_refinement(C,S',T,τ)",
		Abbrev: Abbrev{
			{Name: "local pullback", Text: "λf:M. λW:set(M). " +
				"    W∈J(C.source(f)) ∧ " +
				"    (∀h:M. " +
				"        h∈W ⇒ " +
				"        ∃g k:M. " +
				"            g∈S' ∧ " +
				"            k∈C.morphisms ∧ " +
				"            C.source(k)=C.source(h) ∧ " +
				"            C.target(k)=C.source(g) ∧ " +
				"            C.compose(g,k)=C.compose(f,h))"},
			{Name: "W", Text: "λf:M. εW:set(M). «local pullback»(f,W)"},
			{Name: "T", Text: "{C.compose(f,h):M | f:M,h:M | f∈S ∧ h∈«W»(f)}"},
		},
	}, func(
		b *Argument,
		C *Expr[CategoryOps[A, M]],
		J *Arrow2[A, Set[M], Bool],
		U *Expr[A],
		S, SPrime *Expr[Set[M]],
		given Fact,
	) {
		h := b.Conjuncts(
			given,
			"the coverage",
			"the site object",
			"the first covering family",
			"the second covering family")
		covers := b.Conjuncts(
			b.Unfolded(h[0], CoverageDef),
			"the category",
			"covering arrows",
			"identities",
			"local pullbacks",
			"composite covers")
		W := b.TermAs[Fun[M, Set[M]]]("«W»")
		T := b.TermAs[Set[M]]("«T»")
		arrows := b.Have(
			"each member of S is an arrow to U",
			"∀f:M. f∈S ⇒ f∈C.morphisms ∧ C.target(f)=U",
			Derive(func(c *Argument) {
				f := c.FixAs[M]("f")
				c.Show(
					"the coverage determines the target",
					By(given, c.Assume(), covers[1].At(U, S, f)))
			}))
		pulls := b.Have(
			"the chosen local covers realize the pullbacks",
			"∀f:M. f∈S ⇒ «local pullback»(f,«W»(f))",
			Derive(func(c *Argument) {
				f := c.FixAs[M]("f")
				exists := c.Have(
					"the pulled cover exists over this member",
					"∃W:set(M). «local pullback»(f,W)",
					By(given, c.Assume(), arrows.At(f), covers[3].At(U, SPrime, f)))
				c.Show(
					"choose a cover with these pullback factorizations",
					By(exists))
			}))
		cover := b.Have(
			"the composites form a cover of U",
			"«T»∈J(U)",
			By(given, pulls, covers[4].At(U, S, W)))
		shape := b.Have(
			"each member of the composite family is a member "+
				"f of S after an arrow h of the cover chosen over f",
			Statement{
				Binders: "∀u:M.",
				Hypotheses: []string{
					"u ∈ «T»",
				},
				Conclusion: "∃f h:M. " +
					"    f ∈ S ∧ " +
					"    h ∈ «W»(f) ∧ " +
					"    u = C.compose(f, h) ∧ " +
					"    h ∈ C.morphisms ∧ " +
					"    C.target(h) = C.source(f) ∧ " +
					"    C.source(u) = C.source(h)",
			},
			Derive(func(d *Argument) {
				d.FixAs[M]("u")
				f, h, decomp := d.Obtain2As[M, M](
					"read the member as a composite",
					"∃f h:M. f∈S ∧ h∈«W»(f) ∧ u=C.compose(f,h)",
					BySets(d.Assume()))
				V := d.TermAs[A]("C.source(f)")
				pullback := d.Have(
					"the chosen family covers the member source",
					"«W»(f)∈J(C.source(f))",
					By(decomp, pulls.At(f)))
				VObj := d.Have(
					"the first leg source is an object",
					"C.source(f)∈C.objects",
					By(decomp, arrows.At(f), category.MorphismEnds.Read(covers[0]).AsFact().At(f)))
				hEnds := d.Have(
					"the pulling arrow lands in the first member source",
					"h∈C.morphisms ∧ C.target(h)=C.source(f)",
					By(decomp, pullback, VObj, covers[1].At(V, d.TermAs[Set[M]]("«W»(f)"), h)))
				d.Take(f)
				d.Take(h)
				d.Show(
					"u has the source of the pulling arrow",
					By(
						Normalized,
						decomp,
						hEnds,
						arrows.At(f),
						category.CompositeMorphism.Read(covers[0]).AsFact().At(h, f)))
			}))
		throughS := b.Have(
			"each composite factors through S",
			Statement{
				Binders: "∀u:M.",
				Hypotheses: []string{
					"u ∈ «T»",
				},
				Conclusion: "∃p:prod(M, M). " +
					"    fst(p) ∈ S ∧ " +
					"    snd(p) ∈ C.morphisms ∧ " +
					"    C.source(snd(p)) = C.source(u) ∧ " +
					"    C.target(snd(p)) = C.source(fst(p)) ∧ " +
					"    C.compose(fst(p), snd(p)) = u",
			},
			Derive(func(d *Argument) {
				u := d.FixAs[M]("u")
				_, _, decomp := d.Unpack2As[M, M](GroupPremises(d.Assume(), shape.At(u)), "f", "h")
				d.Take(d.TermAs[Prod[M, M]]("(f,h)"))
				d.Show(
					"the pair (f, h) is the factorization",
					Simp(Fwd(pairs.Fst), Fwd(pairs.Snd)),
					By(decomp))
			}))
		throughSPrime := b.Have(
			"each composite factors through S'",
			Statement{
				Binders: "∀u:M.",
				Hypotheses: []string{
					"u ∈ «T»",
				},
				Conclusion: "∃p:prod(M, M). " +
					"    fst(p) ∈ S' ∧ " +
					"    snd(p) ∈ C.morphisms ∧ " +
					"    C.source(snd(p)) = C.source(u) ∧ " +
					"    C.target(snd(p)) = C.source(fst(p)) ∧ " +
					"    C.compose(fst(p), snd(p)) = u",
			},
			Derive(func(d *Argument) {
				u := d.FixAs[M]("u")
				f, h, decomp := d.Unpack2As[M, M](GroupPremises(d.Assume(), shape.At(u)), "f", "h")
				pullback := d.Conjuncts(
					GroupPremises(decomp, pulls.At(f)),
					"the cover chosen over f covers its source",
					"each of its members, composed with f, factors through S'")
				_, _, alt := d.Obtain2As[M, M](
					"the member h of the cover over f factors through S'",
					"∃g k:M. "+
						"    g ∈ S' ∧ "+
						"    k ∈ C.morphisms ∧ "+
						"    C.source(k) = C.source(h) ∧ "+
						"    C.target(k) = C.source(g) ∧ "+
						"    C.compose(g, k) = C.compose(f, h)",
					By(decomp, pullback[1].At(h)))
				d.Take(d.TermAs[Prod[M, M]]("(g,k)"))
				d.Show(
					"the pair (g, k) is the factorization",
					Simp(Fwd(pairs.Fst), Fwd(pairs.Snd)),
					By(Normalized, decomp, alt))
			}))
		ρ, first := b.ObtainAs[Fun[M, Prod[M, M]]](
			"choose the refinement of S",
			"∃ρ:(M→prod(M,M)). site_refinement(C,S,«T»,ρ)",
			By(throughS, refinementFromFactors.At(C, S, T)))
		τ, second := b.ObtainAs[Fun[M, Prod[M, M]]](
			"choose the refinement of S'",
			"∃τ:(M→prod(M,M)). site_refinement(C,S',«T»,τ)",
			By(throughSPrime, refinementFromFactors.At(C, SPrime, T)))
		b.Take(T)
		b.Take(ρ)
		b.Take(τ)
		b.Show(
			"the composite family covers and refines both covers",
			By(cover, first, second))
	}),
})}

// RefinementImage — a functor one-to-one on morphisms carries a
// refinement of one family of morphisms by another to a refinement of
// their images: the image of a member of the refining family is refined
// through the images of its chosen factors.
var RefinementImage = refinementImageThm{family.Add(registry.ProofEntry{
	Name: "RefinementImage",
	Key:  "prop_1f0363d95a8299f9",
	Build: family.Theorem(Statement{
		Binders: "∀C C':category_ops(A, M). " +
			"∀Θ:functor_ops(A, M, A, M). " +
			"∀S T:set(M). " +
			"∀ρ:(M → prod(M, M)).",
		Hypotheses: []string{
			"functor(C, C', Θ)",
			"injective_on(C.morphisms, Θ.map)",
			"S ⊆ C.morphisms",
			"T ⊆ C.morphisms",
			"site_refinement(C, S, T, ρ)",
		},
		Conclusion: "site_refinement(C', image(Θ.map, S), image(Θ.map, T), «refinement image»)",
		Abbrev: Abbrev{
			{Name: "refinement image", Text: "λh:M. " +
				"    (Θ.map(fst(ρ(inverse_on(C.morphisms, Θ.map, h)))), " +
				"        Θ.map(snd(ρ(inverse_on(C.morphisms, Θ.map, h)))))"},
		},
	}, func(
		a *Argument,
		C, CPrime *Expr[CategoryOps[A, M]],
		Θ *Expr[category.FunctorOps[A, M, A, M]],
		S, T *Expr[Set[M]],
		ρ *Arrow[M, Prod[M, M]],
		functor, oneToOne, refined, refining, refinement Fact,
	) {
		ends := category.FunctorMapEnds.Read(functor).AsFact()
		preserves := category.FunctorPreservesComposite.Read(functor).AsFact()
		push := a.TermAs[Fun[M, M]]("Θ.map")
		inRefined := a.Unfolded(refined, set_basic.SubsetDef)
		inRefining := a.Unfolded(refining, set_basic.SubsetDef)
		factors := a.Unfolded(refinement, SiteRefinementDef)
		law := a.Have(
			"each member of the image of T factors through the image of its chosen member of S",
			Statement{
				Binders: "∀h:M.",
				Hypotheses: []string{
					"h ∈ image(Θ.map, T)",
				},
				Conclusion: "fst(«refinement image»(h)) ∈ image(Θ.map, S) ∧ " +
					"snd(«refinement image»(h)) ∈ C'.morphisms ∧ " +
					"C'.source(snd(«refinement image»(h))) = C'.source(h) ∧ " +
					"C'.target(snd(«refinement image»(h))) = C'.source(fst(«refinement image»(h))) ∧ " +
					"C'.compose(fst(«refinement image»(h)), snd(«refinement image»(h))) = h",
			},
			Derive(func(c *Argument) {
				v := c.FixAs[M]("h")
				u, from := c.ObtainAs[M](
					"h is the image of a member u of T",
					"∃u:M. h = Θ.map(u) ∧ u ∈ T",
					By(c.Assume(), set_basic.InImage.At(push, T, v)))
				member, factor := c.TermAs[M]("fst(ρ(u))"), c.TermAs[M]("snd(ρ(u))")
				chosen := c.Have(
					"u factors through its chosen member of S",
					"fst(ρ(u)) ∈ S ∧ "+
						"snd(ρ(u)) ∈ C.morphisms ∧ "+
						"C.source(snd(ρ(u))) = C.source(u) ∧ "+
						"C.target(snd(ρ(u))) = C.source(fst(ρ(u))) ∧ "+
						"C.compose(fst(ρ(u)), snd(ρ(u))) = u",
					By(from, factors.At(u)))
				back := c.Have(
					"the preimage of h is u",
					"inverse_on(C.morphisms, Θ.map, h) = u",
					By(
						from,
						oneToOne,
						inRefining.At(u),
						functions.InverseOnLeft.At(c.TermAs[Set[M]]("C.morphisms"), push, u)))
				c.Show(
					"Θ carries the factorization of u to one of h",
					Simp(Fwd(pairs.Fst), Fwd(pairs.Snd)),
					back.Rw(),
					By(
						from,
						chosen,
						inRefining.At(u),
						inRefined.At(member),
						set_image.FunInImage.At(push, S, member),
						ends.At(u),
						ends.At(member),
						ends.At(factor),
						preserves.At(factor, member)))
			}))
		a.Show(
			"so the image of T refines the image of S",
			By(
				Normalized,
				law,
				SiteRefinementDef.At(
					CPrime,
					a.TermAs[Set[M]]("image(Θ.map, S)"),
					a.TermAs[Set[M]]("image(Θ.map, T)"),
					a.TermAs[Fun[M, Prod[M, M]]]("«refinement image»"))))
	}),
})}
