// Linear facts about presheaves of modules on a site: sheaves with a row
// short exact over every object form a short exact sequence of sheaves,
// the inverse of an isomorphism of presheaves is one, a short exact
// sequence keeps its exactness when its kernel is replaced by an isomorphic
// sheaf, maps of presheaves compose, and submodules decided on a covering
// family, the torsion of a scalar among them, form sheaves.

package site

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/submodule"
	"github.com/euc-ai/xugo/library/proofs/category/category"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/registry"
)

// SectionwiseShortExact — sheaves of modules and maps of sheaves whose row
// over every object is a short exact sequence of modules form a short exact
// sequence of sheaves: injective and exact over each object, and onto over
// each object, so onto locally on the identity cover.
var SectionwiseShortExact = sectionwiseShortExactThm{family.Add(registry.ProofEntry{
	Name: "SectionwiseShortExact",
	Key:  "prop_1e25317dce0aa169",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A, M). " +
			"∀J:(A → set(set(M))). " +
			"∀F':(A → module_ops(B, D)). " +
			"∀res':(M → D → D). " +
			"∀F:(A → module_ops(B, E)). " +
			"∀res:(M → E → E). " +
			"∀F'':(A → module_ops(B, H)). " +
			"∀res'':(M → H → H). " +
			"∀i:(A → D → E). " +
			"∀p:(A → E → H).",
		Hypotheses: []string{
			"coverage(C, J)",
			"module_site_sheaf(R, C, J, F', res')",
			"module_site_sheaf(R, C, J, F, res)",
			"module_site_sheaf(R, C, J, F'', res'')",
			"site_sheaf_map(R, C, F', res', F, res, i)",
			"site_sheaf_map(R, C, F, res, F'', res'', p)",
			"∀W:A. W ∈ C.objects ⇒ short_exact_modules(R, F'(W), F(W), F''(W), i(W), p(W))",
		},
		Conclusion: "site_short_exact(R, C, J, F', res', F, res, F'', res'', i, p)",
	}, func(
		b *Argument,
		R *Expr[RingOps[B]],
		C *Expr[CategoryOps[A, M]],
		J *Arrow2[A, Set[M], Bool],
		FPrime *Arrow[A, ModuleOps[B, D]],
		resPrime *Arrow2[M, D, D],
		F *Arrow[A, ModuleOps[B, E]],
		res *Arrow2[M, E, E],
		FDouble *Arrow[A, ModuleOps[B, H]],
		resDouble *Arrow2[M, H, H],
		i *Arrow2[A, D, E],
		p *Arrow2[A, E, H],
		h Fact,
	) {
		hs := b.Conjuncts(
			h,
			"the coverage",
			"F' is a sheaf",
			"F is a sheaf",
			"F'' is a sheaf",
			"i is a map of sheaves",
			"p is a map of sheaves",
			"the rows over the objects are short exact")
		categoryOn := b.Have(
			"the site has its category",
			"category(C)",
			By(hs[0], CoverageDef.At(C, J)))
		sections := b.Have(
			"the sections of F'' form a presheaf",
			"site_presheaf(C, λW:A. F''(W).carrier, res'')",
			By(
				hs[3],
				ModuleSiteSheafDef.At(R, C, J, FDouble, resDouble),
				ModuleSitePresheafDef.At(R, C, FDouble, resDouble)))
		presheaf := b.Conjuncts(
			b.Unfolded(sections, SitePresheafDef),
			"the category",
			"restriction keeps sections",
			"identity restrictions",
			"composite restrictions")
		row := func(c *Argument, W *Expr[A]) Fact {
			return module_homomorphism.ShortExactModules.At(R, FPrime.Apply(W), F.Apply(W), FDouble.Apply(W),
				c.TermAs[Fun[D, E]]("i(W)"), c.TermAs[Fun[E, H]]("p(W)"))
		}
		local := b.Have(
			"every section of F'' lifts to F on a covering family: on the identity cover",
			Statement{
				Binders:    "∀W:A. ∀s:H.",
				Hypotheses: []string{"W ∈ C.objects", "s ∈ F''(W).carrier"},
				Conclusion: "∃S:set(M). " +
					"    S ∈ J(W) ∧ " +
					"    (∀f:M. f ∈ S ⇒ (∃u:E. u ∈ F(C.source(f)).carrier ∧ p(C.source(f), u) = res''(f, s)))",
			},
			Derive(func(c *Argument) {
				W := c.FixAs[A]("W")
				s := c.FixAs[H]("s")
				given := c.Conjuncts(
					c.Assume(),
					"W is an object",
					"s is a section over W")
				cover := c.Have(
					"the identity of W is a covering family",
					"{C.identity(W)} ∈ J(W)",
					By(given[0], hs[0], CoverageDef.At(C, J)))
				onto := c.Have(
					"p is onto over W",
					"image(p(W), F(W).carrier) = F''(W).carrier",
					By(given[0], hs[6].At(W), row(c, W)))
				u, lift := c.ObtainAs[E](
					"so s = p(W, u) for a section u over W",
					"∃u:E. u ∈ F(W).carrier ∧ p(W, u) = s",
					BySets(
						given[1],
						onto,
						set_basic.InImage.At(c.TermAs[Fun[E, H]]("p(W)"), c.TermAs[Set[E]]("F(W).carrier"), s)))
				lifts := c.Have(
					"u lifts s over the one member of the identity cover",
					"∀f:M. f ∈ {C.identity(W)} ⇒ (∃u:E. u ∈ F(C.source(f)).carrier ∧ p(C.source(f), u) = res''(f, s))",
					Derive(func(d *Argument) {
						d.FixAs[M]("f")
						identity := d.Have(
							"the member is the identity of W",
							"f = C.identity(W)",
							BySets(d.Assume()))
						source := d.Have(
							"the identity of W has source W",
							"C.source(C.identity(W)) = W",
							By(given[0], category.IdentityMorphism.Read(categoryOn).AsFact().At(W)))
						fixed := d.Have(
							"restriction along the identity fixes s",
							"res''(C.identity(W), s) = s",
							By(given[0], given[1], presheaf[2].At(W, s)))
						d.Take(u)
						d.Show(
							"so p(W, u) = s is the restriction of s",
							identity.Rw(),
							source.Rw(),
							fixed.Rw(),
							By(lift))
					}))
				c.Take(c.TermAs[Set[M]]("{C.identity(W)}"))
				c.Show(
					"the identity cover is the covering family",
					By(cover, lifts))
			}))
		left := b.Have(
			"over each object i is injective and the row is exact",
			Statement{
				Binders:    "∀W:A.",
				Hypotheses: []string{"W ∈ C.objects"},
				Conclusion: "injective_on(F'(W).carrier, i(W)) ∧ " +
					"exact_at(F''(W).zero, F'(W).carrier, F(W).carrier, i(W), p(W))",
			},
			Derive(func(c *Argument) {
				W := c.FixAs[A]("W")
				c.Show(
					"the row over W is short exact",
					By(c.Assume(), hs[6].At(W), row(c, W)))
			}))
		b.Show(
			"sheaves, maps of sheaves, exact over each object "+
				"and onto locally: a short exact sequence of sheaves",
			By(
				hs[1],
				hs[2],
				hs[3],
				hs[4],
				hs[5],
				left,
				local,
				SiteShortExactDef.At(R, C, J, FPrime, resPrime, F, res, FDouble, resDouble, i, p)))
	}),
})}

// SiteSheafIsomorphismInverse — the inverses of the components of an
// isomorphism of presheaves of modules are an isomorphism of presheaves back:
// they commute with the restrictions because φ does and is one-to-one.
var SiteSheafIsomorphismInverse = siteSheafIsomorphismInverseThm{family.Add(registry.ProofEntry{
	Name: "SiteSheafIsomorphismInverse",
	Key:  "prop_49ee7fe2ed254785",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A, M). " +
			"∀F:(A → module_ops(B, D)). " +
			"∀res:(M → D → D). " +
			"∀G:(A → module_ops(B, E)). " +
			"∀res':(M → E → E). " +
			"∀φ:(A → D → E).",
		Hypotheses: []string{
			"module_site_presheaf(R, C, F, res)",
			"site_sheaf_isomorphism(R, C, F, res, G, res', φ)",
		},
		Conclusion: "site_sheaf_isomorphism(R, C, G, res', F, res, «ψ»)",
		Abbrev: Abbrev{
			{Name: "ψ", Text: "λU:A. inverse_on(F(U).carrier, φ(U))"},
		},
	}, func(
		b *Argument,
		R *Expr[RingOps[B]],
		C *Expr[CategoryOps[A, M]],
		F *Arrow[A, ModuleOps[B, D]],
		res *Arrow2[M, D, D],
		G *Arrow[A, ModuleOps[B, E]],
		resPrime *Arrow2[M, E, E],
		φ *Arrow2[A, D, E],
		presheaf, iso Fact,
	) {
		components := SheafIsomorphismComponent.Read(iso).AsFact()
		natural := SheafMapNatural.Read(SheafIsomorphismMap.Read(iso)).AsFact()
		restricts := ReadPresheaf(b, ModulePresheafSets.Read(presheaf).AsFact())
		ends := category.MorphismEnds.Read(restricts.Category).AsFact()
		inverse := b.Have(
			"the inverse component over an object is an isomorphism of modules",
			"∀U:A. U ∈ C.objects ⇒ module_isomorphism(R, G(U), F(U), «ψ»(U))",
			Derive(func(c *Argument) {
				U := c.FixAs[A]("U")
				c.Show(
					"invert the isomorphism over U",
					By(
						c.Assume(),
						components.At(U),
						module_homomorphism.IsomorphismInverse.At(R, F.Apply(U), G.Apply(U), c.TermAs[Fun[D, E]]("φ(U)"))))
			}))
		square := b.Have(
			"the inverse components commute with the restrictions",
			Statement{
				Binders:    "∀f:M. ∀y:E.",
				Hypotheses: []string{"f ∈ C.morphisms", "y ∈ G(C.target(f)).carrier"},
				Conclusion: "«ψ»(C.source(f), res'(f, y)) = res(f, «ψ»(C.target(f), y))",
			},
			Derive(func(c *Argument) {
				f, y := c.FixAs[M]("f"), c.FixAs[E]("y")
				in := c.Assume()
				V, W := c.TermAs[A]("C.source(f)"), c.TermAs[A]("C.target(f)")
				x := c.TermAs[D]("«ψ»(C.target(f), y)")
				preimage := c.Have(
					"the inverse over the target of f gives a preimage of y",
					"«ψ»(C.target(f), y) ∈ F(C.target(f)).carrier ∧ φ(C.target(f), «ψ»(C.target(f), y)) = y",
					By(
						in,
						ends.At(f),
						components.At(W),
						module_homomorphism.ModuleIsomorphismDef,
						functions.InverseOnIn.At(
							c.TermAs[Set[D]]("F(C.target(f)).carrier"), c.TermAs[Fun[D, E]]("φ(C.target(f))"), y),
						functions.InverseOnRight.At(
							c.TermAs[Set[D]]("F(C.target(f)).carrier"), c.TermAs[Fun[D, E]]("φ(C.target(f))"), y)))
				c.Show(
					"φ carries the restricted preimage to res'(f, y), and the inverse over the source undoes φ",
					By(
						in,
						ends.At(f),
						preimage,
						restricts.Carry.At(f, x),
						natural.At(f, x),
						components.At(V),
						module_homomorphism.ModuleIsomorphismDef,
						functions.InverseOnLeft.At(
							c.TermAs[Set[D]]("F(C.source(f)).carrier"),
							c.TermAs[Fun[D, E]]("φ(C.source(f))"),
							c.TermAs[D]("res(f, «ψ»(C.target(f), y))"))))
			}))
		b.Show(
			"the inverse components are a map of presheaves back, an isomorphism over each object",
			SiteSheafIsomorphismDef.Intro(
				Case(
					"the inverse components are a map of presheaves",
					SiteSheafMapDef.Intro(
						Case(
							"each inverse component is linear",
							By(inverse, module_homomorphism.ModuleIsomorphismDef)),
						Case(
							"the inverse components commute with the restrictions",
							By(square)))),
				Case(
					"each inverse component is an isomorphism of modules",
					By(inverse))))
	}),
})}

// SiteShortExactReplaceKernel — a short exact sequence of sheaves stays short
// exact when its kernel is replaced by an isomorphic sheaf: the inclusion
// after the isomorphism is a map of sheaves, one-to-one over every object with
// the image of the old inclusion, the kernel of the projection.
var SiteShortExactReplaceKernel = siteShortExactReplaceKernelThm{family.Add(registry.ProofEntry{
	Name: "SiteShortExactReplaceKernel",
	Key:  "prop_f477e183f3c48d7d",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A, M). " +
			"∀J:(A → set(set(M))). " +
			"∀F:(A → module_ops(B, D)). " +
			"∀r:(M → D → D). " +
			"∀G:(A → module_ops(B, E)). " +
			"∀s:(M → E → E). " +
			"∀T:(A → module_ops(B, H)). " +
			"∀t:(M → H → H). " +
			"∀S:(A → module_ops(B, I)). " +
			"∀v:(M → I → I). " +
			"∀i:(A → D → E). " +
			"∀p:(A → E → H). " +
			"∀φ:(A → I → D).",
		Hypotheses: []string{
			"site_short_exact(R, C, J, F, r, G, s, T, t, i, p)",
			"module_site_sheaf(R, C, J, S, v)",
			"site_sheaf_isomorphism(R, C, S, v, F, r, φ)",
		},
		Conclusion: "site_short_exact(R, C, J, S, v, G, s, T, t, «include», p)",
		Abbrev: Abbrev{
			{Name: "include", Text: "λU:A. λx:I. i(U, φ(U, x))"},
		},
	}, func(
		b *Argument,
		R *Expr[RingOps[B]],
		C *Expr[CategoryOps[A, M]],
		J *Arrow2[A, Set[M], Bool],
		F *Arrow[A, ModuleOps[B, D]],
		r *Arrow2[M, D, D],
		G *Arrow[A, ModuleOps[B, E]],
		s *Arrow2[M, E, E],
		T *Arrow[A, ModuleOps[B, H]],
		t *Arrow2[M, H, H],
		S *Arrow[A, ModuleOps[B, I]],
		v *Arrow2[M, I, I],
		i *Arrow2[A, D, E],
		p *Arrow2[A, E, H],
		φ *Arrow2[A, I, D],
		exact, source, iso Fact,
	) {
		row := b.Conjuncts(
			b.Unfolded(exact, SiteShortExactDef),
			"the kernel sheaf",
			"the middle sheaf",
			"the quotient sheaf",
			"the inclusion is a map of sheaves",
			"the projection is a map of sheaves",
			"over each object the inclusion is one-to-one with image the kernel of the projection",
			"the projection is onto locally")
		replacement := SheafIsomorphismMap.Read(iso)
		components := SheafIsomorphismComponent.Read(iso).AsFact()
		sheaf := b.Conjuncts(
			b.Unfolded(source, ModuleSiteSheafDef),
			"the sections of S are a presheaf of modules",
			"their carriers are a sheaf")
		ends := category.MorphismEnds.Read(
			ReadPresheaf(b, ModulePresheafSets.Read(sheaf[0]).AsFact()).Category).AsFact()
		linear := b.Have(
			"the new inclusion is linear over each object",
			"∀U:A. U ∈ C.objects ⇒ module_homomorphism(R, S(U), G(U), «include»(U))",
			Derive(func(c *Argument) {
				U := c.FixAs[A]("U")
				c.Show(
					"it is i(U) after φ(U)",
					By(
						c.Assume(),
						SheafMapLinear.Read(replacement).AsFact().At(U),
						SheafMapLinear.Read(row[3]).AsFact().At(U),
						module_homomorphism.HomCompose.At(
							R, S.Apply(U), F.Apply(U), G.Apply(U), c.TermAs[Fun[I, D]]("φ(U)"), c.TermAs[Fun[D, E]]("i(U)")),
						functions.ComposeApply))
			}))
		natural := b.Have(
			"the new inclusion commutes with the restrictions",
			Statement{
				Binders:    "∀f:M. ∀x:I.",
				Hypotheses: []string{"f ∈ C.morphisms", "x ∈ S(C.target(f)).carrier"},
				Conclusion: "«include»(C.source(f), v(f, x)) = s(f, «include»(C.target(f), x))",
			},
			Derive(func(c *Argument) {
				f, x := c.FixAs[M]("f"), c.FixAs[I]("x")
				in := c.Assume()
				W := c.TermAs[A]("C.target(f)")
				linearAtTarget := c.Have(
					"φ is linear over the target of f",
					"module_homomorphism(R, S(C.target(f)), F(C.target(f)), φ(C.target(f)))",
					By(in, ends.At(f), SheafMapLinear.Read(replacement).AsFact().At(W)))
				image := c.Have(
					"φ carries x to a section of F over the target of f",
					"φ(C.target(f), x) ∈ F(C.target(f)).carrier",
					By(in, module_homomorphism.HomIn.Read(linearAtTarget).AsFact().At(x)))
				c.Show(
					"φ and then i commute with the restrictions",
					By(
						in,
						image,
						SheafMapNatural.Read(replacement).AsFact().At(f, x),
						SheafMapNatural.Read(row[3]).AsFact().At(f, φ.Apply(W, x))))
			}))
		inclusion := b.Have(
			"over each object the new inclusion is one-to-one with the image of the old",
			Statement{
				Binders:    "∀U:A.",
				Hypotheses: []string{"U ∈ C.objects"},
				Conclusion: "injective_on(S(U).carrier, «include»(U)) ∧ " +
					"image(«include»(U), S(U).carrier) = image(i(U), F(U).carrier)",
			},
			Derive(func(c *Argument) {
				U := c.FixAs[A]("U")
				in := c.Assume()
				iU, φU := c.TermAs[Fun[D, E]]("i(U)"), c.TermAs[Fun[I, D]]("φ(U)")
				SU, FU := c.TermAs[Set[I]]("S(U).carrier"), c.TermAs[Set[D]]("F(U).carrier")
				bijective := c.Have(
					"φ(U) is one-to-one from the sections of S onto those of F",
					"injective_on(S(U).carrier, φ(U)) ∧ image(φ(U), S(U).carrier) = F(U).carrier",
					By(in, components.At(U), module_homomorphism.ModuleIsomorphismDef))
				into := c.Have(
					"φ(U) carries the sections of S into those of F",
					"∀x:I. x ∈ S(U).carrier ⇒ φ(U, x) ∈ F(U).carrier",
					BySets(bijective))
				composite := c.Have(
					"the new inclusion over U is i(U) after φ(U)",
					"«include»(U) = i(U) ∘ φ(U)",
					Funext(),
					Simp(Fwd(functions.ComposeApply)),
					Basic())
				c.Show(
					"a composite of one-to-one maps, with the image of i(U) on the image of φ(U)",
					Simp(Fwd(composite)),
					SplitConjAll(
						Case(
							"i(U) after φ(U) is one-to-one",
							By(into, bijective, in, row[5].At(U), functions.InjectiveOnCompose.At(iU, φU, SU, FU))),
						Case(
							"its image is the image of i(U)",
							By(Normalized, bijective, set_image.ImageCompose.At(iU, φU, SU)))))
			}))
		b.Show(
			"the row with the new inclusion is short exact",
			Simp(Fwd(SiteShortExactDef)),
			SplitConjAll(
				Case(
					"the new kernel is a sheaf",
					By(source)),
				Case(
					"the middle sheaf is unchanged",
					By(row[1])),
				Case(
					"the quotient sheaf is unchanged",
					By(row[2])),
				Case(
					"the new inclusion is a map of sheaves",
					SiteSheafMapDef.Intro(By(linear, natural))),
				Case(
					"the projection is unchanged",
					By(row[4])),
				Case(
					"the new inclusion is one-to-one over each object",
					By(inclusion)),
				Case(
					"over each object its image, that of the old inclusion, is the kernel of the projection",
					Simp(Fwd(module_homomorphism.ExactAtDef)),
					By(inclusion, row[5], module_homomorphism.ExactAtDef)),
				Case(
					"the projection is onto locally",
					By(row[6]))))
	}),
})}

// SiteSheafMapCompose — maps of presheaves of modules compose: on each object
// the composite is a composite of linear maps, and it commutes with
// restriction, the first map carrying sections to sections.
var SiteSheafMapCompose = siteSheafMapComposeThm{family.Add(registry.ProofEntry{
	Name: "SiteSheafMapCompose",
	Key:  "prop_3714f7da2a2fe390",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A, M). " +
			"∀F:(A → module_ops(B, D)). " +
			"∀res:(M → D → D). " +
			"∀G:(A → module_ops(B, E)). " +
			"∀r:(M → E → E). " +
			"∀L:(A → module_ops(B, Z)). " +
			"∀v:(M → Z → Z). " +
			"∀φ:(A → D → E). " +
			"∀ψ:(A → E → Z).",
		Hypotheses: []string{
			"category(C)",
			"site_sheaf_map(R, C, F, res, G, r, φ)",
			"site_sheaf_map(R, C, G, r, L, v, ψ)",
		},
		Conclusion: "site_sheaf_map(R, C, F, res, L, v, λW:A. λx:D. ψ(W, φ(W, x)))",
	}, func(
		a *Argument,
		R *Expr[RingOps[B]],
		C *Expr[CategoryOps[A, M]],
		F *Arrow[A, ModuleOps[B, D]],
		res *Arrow2[M, D, D],
		G *Arrow[A, ModuleOps[B, E]],
		r *Arrow2[M, E, E],
		L *Arrow[A, ModuleOps[B, Z]],
		v *Arrow2[M, Z, Z],
		φ *Arrow2[A, D, E],
		ψ *Arrow2[A, E, Z],
		cat, first, second Fact,
	) {
		φParts := a.Conjuncts(
			a.Unfolded(first, SiteSheafMapDef),
			"φ is linear on each object",
			"and commutes with restriction")
		ψParts := a.Conjuncts(
			a.Unfolded(second, SiteSheafMapDef),
			"ψ is linear on each object",
			"and commutes with restriction")
		linear := a.Have(
			"on each object the composite is linear",
			"∀U:A. U ∈ C.objects ⇒ module_homomorphism(R, F(U), L(U), λx:D. ψ(U, φ(U, x)))",
			Derive(func(b *Argument) {
				b.FixAs[A]("U")
				object := b.Assume()
				b.Show(
					"a composite of linear maps is linear",
					By(
						object,
						φParts[0],
						ψParts[0],
						At(
							module_homomorphism.HomCompose,
							b.Term("R"),
							b.Term("F(U)"),
							b.Term("G(U)"),
							b.Term("L(U)"),
							b.Term("φ(U)"),
							b.Term("ψ(U)")),
						functions.ComposeApply))
			}))
		natural := a.Have(
			"and it commutes with restriction",
			Statement{
				Binders: "∀f:M. ∀s:D.",
				Hypotheses: []string{
					"f ∈ C.morphisms",
					"s ∈ F(C.target(f)).carrier",
				},
				Conclusion: "ψ(C.source(f), φ(C.source(f), res(f, s))) = v(f, ψ(C.target(f), φ(C.target(f), s)))",
			},
			Derive(func(b *Argument) {
				f := b.FixAs[M]("f")
				b.FixAs[D]("s")
				given := b.Assume()
				target := b.Have(
					"the target of f is an object",
					"C.target(f) ∈ C.objects",
					By(given, category.MorphismEnds.Read(cat).AsFact().At(f)))
				section := b.Have(
					"so φ carries s to a section of G over it",
					"φ(C.target(f), s) ∈ G(C.target(f)).carrier",
					By(
						target,
						φParts[0],
						given,
						At(
							module_homomorphism.ModuleHomomorphismDef,
							b.Term("R"),
							b.Term("F(C.target(f))"),
							b.Term("G(C.target(f))"),
							b.Term("φ(C.target(f))"))))
				b.Show(
					"restrict through φ, then through ψ",
					By(section, φParts[1], ψParts[1], given))
			}))
		a.Show(
			"the composite is a map of presheaves",
			By(linear, natural, At(SiteSheafMapDef, R, C, F, res, L, v, a.Term("λW:A. λx:D. ψ(W, φ(W, x))"))))
	}),
})}

// SheafOfSubmodules — Submodules of the sections of a sheaf of modules that restriction keeps, with membership decided on a covering family, form a sheaf of modules: a compatible family glues in the sheaf, and the glued section is a member because its restrictions are.
var SheafOfSubmodules = sheafOfSubmodulesThm{family.Add(registry.ProofEntry{
	Name: "SheafOfSubmodules",
	Key:  "prop_979618185567009d",
	Reading: "T(U) is a set of sections over U, asked to be a submodule only over the objects. " +
		"The last hypothesis is the local nature of membership: a section of the sheaf over U " +
		"whose restrictions to the members of one covering family lie in T lies in T. Over an " +
		"object the empty family covers it makes T all of the sections, which are then one point.",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A, M). " +
			"∀J:(A → set(set(M))). " +
			"∀F:(A → module_ops(B, D)). " +
			"∀res:(M → D → D). " +
			"∀T:(A → set(D)).",
		Hypotheses: []string{
			"coverage(C, J)",
			"module_site_sheaf(R, C, J, F, res)",
			"∀U:A. U ∈ C.objects ⇒ submodule(R, F(U), T(U))",
			"∀f:M. ∀s:D. f ∈ C.morphisms ∧ s ∈ T(C.target(f)) ⇒ res(f, s) ∈ T(C.source(f))",
			"∀U:A. ∀S:set(M). ∀s:D. " +
				"    U ∈ C.objects ∧ S ∈ J(U) ∧ s ∈ F(U).carrier ∧ (∀f:M. f ∈ S ⇒ res(f, s) ∈ T(C.source(f))) ⇒ " +
				"    s ∈ T(U)",
		},
		Conclusion: "module_site_sheaf(R, C, J, λU:A. restrict_module(F(U), T(U)), res)",
	},
		func(
			a *Argument,
			R *Expr[module_record.RingOps[B]],
			C, J Term,
			F *Arrow[A, module_record.ModuleOps[B, D]],
			res Term,
			T *Arrow2[A, D, Bool],
			given Fact,
		) {
			facts := a.Conjuncts(
				given,
				"the coverage",
				"the sheaf",
				"a submodule over every object",
				"restriction keeps the submodules",
				"membership is decided on a covering family")
			coverage, sheaf, submodules, stable, local := facts[0], facts[1], facts[2], facts[3], facts[4]
			covers := a.Conjuncts(
				a.Unfolded(coverage, CoverageDef),
				"the category",
				"covering arrows",
				"identities",
				"pullbacks",
				"composite coverings")
			cat, arrowsInto := covers[0], covers[1]
			ends := category.MorphismEnds.Read(cat).AsFact()
			parts := a.Conjuncts(
				a.Unfolded(sheaf, ModuleSiteSheafDef),
				"the presheaf of modules",
				"the sheaf of carriers")
			presheaf := a.Conjuncts(
				a.Unfolded(parts[0], ModuleSitePresheafDef),
				"the ring of scalars",
				"the presheaf of carriers",
				"a module over every object",
				"linear restrictions")
			ring, modules, linear := presheaf[0], presheaf[2], presheaf[3]
			laws := a.Conjuncts(
				a.Unfolded(parts[1], SiteSheafDef),
				"a presheaf",
				"separatedness",
				"gluing")
			separated, gluing := laws[1], laws[2]
			restricts := a.Conjuncts(
				a.Unfolded(laws[0], SitePresheafDef),
				"the category",
				"restrictions keep sections",
				"the identity restricts trivially",
				"restrictions compose")
			subset := a.Have(
				"a member over an object is a section of the sheaf",
				"∀U:A. U ∈ C.objects ⇒ T(U) ⊆ F(U).carrier",
				By(submodules, submodule.SubmoduleSubset))
			subPresheaf := a.Have(
				"the members are a presheaf of sets under the same restrictions",
				"site_presheaf(C, T, res)",
				Unfold(SitePresheafDef),
				BySets(cat, stable, restricts[2], restricts[3], subset, ends))
			subModules := a.Have(
				"the submodules are a presheaf of modules",
				"module_site_presheaf(R, C, λU:A. restrict_module(F(U), T(U)), res)",
				Unfold(ModuleSitePresheafDef),
				SplitConj(
					Case(
						"a submodule of a module is a module",
						By(ring, subPresheaf, modules, submodules, submodule.SubmoduleModuleOn)),
					Case(
						"a linear map that keeps two submodules is linear between them",
						Derive(func(b *Argument) {
							f := b.Fix("f")
							arrow := b.Assume()
							b.Show(
								"the restriction along f, between the submodules over its ends",
								By(
									arrow,
									linear.At(f),
									submodules.At(b.TermAs[A]("C.target(f)")),
									submodules.At(b.TermAs[A]("C.source(f)")),
									ends.At(f),
									stable.At(f),
									At(
										module_homomorphism.HomRestrict.Inst(
											TypeBinder.BindA[B](), TypeBinder.BindB[D](), TypeBinder.BindC[D]()),
										R,
										b.TermAs[module_record.ModuleOps[B, D]]("F(C.target(f))"),
										b.TermAs[module_record.ModuleOps[B, D]]("F(C.source(f))"),
										b.TermAs[Fun[D, D]]("res(f)"),
										b.TermAs[Set[D]]("T(C.target(f))"),
										b.TermAs[Set[D]]("T(C.source(f))"))))
						}))))
			subSheaf := a.Have(
				"the members are a sheaf of sets",
				"site_sheaf(C, J, T, res)",
				Unfold(SiteSheafDef),
				SplitConj(
					Case(
						"two members with the same restrictions are equal as sections of the sheaf",
						BySets(subPresheaf, separated, subset)),
					Case(
						"a compatible family of members glues to a member",
						Derive(func(b *Argument) {
							U := b.Fix("U")
							S := b.Fix("S")
							σ := b.Fix("σ")
							family := b.Conjuncts(
								b.Assume(),
								"an object",
								"a covering family of it",
								"a member over each source",
								"compatible on common refinements")
							arrows := b.Have(
								"the members of the covering family are morphisms",
								"∀f:M. f ∈ S ⇒ f ∈ C.morphisms",
								By(arrowsInto, family[0], family[1]))
							sections := b.Have(
								"the family consists of sections of the sheaf",
								"∀f:M. f ∈ S ⇒ σ(f) ∈ F(C.source(f)).carrier",
								BySets(arrows, family[2], subset, ends))
							s, glued := b.Obtain(
								"the family glues to a section of the sheaf",
								"∃s:D. s ∈ F(U).carrier ∧ (∀f:M. f ∈ S ⇒ res(f, s) = σ(f))",
								By(gluing.At(U, S, σ), family[0], family[1], sections, family[3]))
							b.Show(
								"the glued section is a member, its restrictions being members",
								Witness(s),
								By(glued, local.At(U, S, s), family[0], family[1], family[2]))
						}))))
			a.Show(
				"a presheaf of modules whose carriers are a sheaf of sets",
				Unfold(ModuleSiteSheafDef),
				By(subModules, subSheaf))
		}),
})}

// ScalarTorsionSheaf — The sections of a sheaf of modules that a scalar annihilates form a sheaf of modules: they are the kernel of multiplication by the scalar, restriction is linear, and a section annihilated on a covering family is annihilated because the sheaf is separated.
var ScalarTorsionSheaf = scalarTorsionSheafThm{family.Add(registry.ProofEntry{
	Name: "ScalarTorsionSheaf",
	Key:  "prop_28004a0023aa3971",
	Reading: "The submodule over an object is the kernel of multiplication by " +
		"c, with the operations of the sheaf. For the integers and c = n it is the " +
		"n-torsion of a sheaf of abelian groups; at c = 0 it is the sheaf itself.",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A, M). " +
			"∀J:(A → set(set(M))). " +
			"∀F:(A → module_ops(B, D)). " +
			"∀res:(M → D → D). " +
			"∀c:B.",
		Hypotheses: []string{
			"coverage(C, J)",
			"module_site_sheaf(R, C, J, F, res)",
			"c ∈ R.carrier",
		},
		Conclusion: "module_site_sheaf(R, C, J, λU:A. restrict_module(F(U), «torsion»(U)), res)",
		Abbrev: Abbrev{
			// The sections over U that the scalar annihilates.
			{Name: "torsion", Text: "λU:A. {u:D | u ∈ F(U).carrier ∧ F(U).smul(c, u) = F(U).zero}"},
		},
	},
		func(
			a *Argument,
			R *Expr[module_record.RingOps[B]],
			C, J Term,
			F *Arrow[A, module_record.ModuleOps[B, D]],
			res Term,
			c *Expr[B],
			given Fact,
		) {
			facts := a.Conjuncts(
				given,
				"the coverage",
				"the sheaf",
				"the scalar")
			coverage, sheaf, scalar := facts[0], facts[1], facts[2]
			arrowsInto := a.Conjuncts(
				a.Unfolded(coverage, CoverageDef),
				"the category",
				"covering arrows",
				"identities",
				"pullbacks",
				"composite coverings")[1]
			parts := a.Conjuncts(
				a.Unfolded(sheaf, ModuleSiteSheafDef),
				"the presheaf of modules",
				"the sheaf of carriers")
			presheaf := a.Conjuncts(
				a.Unfolded(parts[0], ModuleSitePresheafDef),
				"the ring of scalars",
				"the presheaf of carriers",
				"a module over every object",
				"linear restrictions")
			modules, linear := presheaf[2], presheaf[3]
			separated := a.Conjuncts(
				a.Unfolded(parts[1], SiteSheafDef),
				"a presheaf",
				"separatedness",
				"gluing")[1]
			kernel := a.Have(
				"over every object the annihilated sections are a submodule",
				"∀U:A. U ∈ C.objects ⇒ submodule(R, F(U), «torsion»(U))",
				Derive(func(b *Argument) {
					U := b.FixAs[A]("U")
					object := b.Assume()
					sections := b.TermAs[module_record.ModuleOps[B, D]]("F(U)")
					multiply := b.Have(
						"multiplication by the scalar is linear",
						"module_homomorphism(R, F(U), F(U), λu:D. F(U).smul(c, u))",
						By(
							object,
							modules.At(U),
							scalar,
							module_homomorphism.HomIdentity.At(R, sections),
							module_homomorphism.HomScalarMultiple.At(
								R, sections, sections, b.TermAs[Fun[D, D]]("identity_map"), c),
							functions.IdentityApply))
					b.Show(
						"the kernel of a linear map is a submodule",
						By(module_homomorphism.KernelSubmodule.Read(multiply), group_homomorphism.GroupKernelDef))
				}))
			stable := a.Have(
				"a restriction of an annihilated section is annihilated",
				"∀f:M. ∀s:D. f ∈ C.morphisms ∧ s ∈ «torsion»(C.target(f)) ⇒ res(f, s) ∈ «torsion»(C.source(f))",
				Derive(func(b *Argument) {
					f := b.Fix("f")
					s := b.FixAs[D]("s")
					section := b.Assume()
					restriction := b.Have(
						"the restriction along f is linear",
						"module_homomorphism(R, F(C.target(f)), F(C.source(f)), res(f))",
						By(section, linear.At(f)))
					b.Show(
						"a linear map keeps sections, multiples and zero",
						BySets(
							section,
							scalar,
							module_homomorphism.HomIn.Read(restriction).AsFact().At(s),
							module_homomorphism.HomSmul.Read(restriction).AsFact().At(c, s),
							module_homomorphism.HomZero.Read(restriction)))
				}))
			local := a.Have(
				"a section annihilated on a covering family is annihilated",
				Statement{
					Binders: "∀U:A. ∀S:set(M). ∀s:D.",
					Hypotheses: []string{
						"U ∈ C.objects",
						"S ∈ J(U)",
						"s ∈ F(U).carrier",
						"∀f:M. f ∈ S ⇒ res(f, s) ∈ «torsion»(C.source(f))",
					},
					Conclusion: "s ∈ «torsion»(U)",
				},
				Derive(func(b *Argument) {
					U := b.FixAs[A]("U")
					S := b.Fix("S")
					s := b.FixAs[D]("s")
					family := b.Conjuncts(
						b.Assume(),
						"an object",
						"a covering family of it",
						"a section over it",
						"annihilated on every member")
					sections := b.TermAs[module_record.ModuleOps[B, D]]("F(U)")
					isModule := b.Have(
						"the sections over the object are a module",
						"module_on(R, F(U))",
						By(family[0], modules.At(U)))
					agree := b.Have(
						"the multiple of the section and zero have the same restrictions",
						"∀f:M. f ∈ S ⇒ res(f, F(U).smul(c, s)) = res(f, F(U).zero)",
						Derive(func(d *Argument) {
							f := d.Fix("f")
							member := d.Assume()
							arrow := d.Have(
								"a member of the covering family is a morphism into the object",
								"f ∈ C.morphisms ∧ C.target(f) = U",
								By(member, family[0], family[1], arrowsInto.At(U, S, f)))
							restriction := d.Have(
								"the restriction along f is linear on the sections over the object",
								"module_homomorphism(R, F(U), F(C.source(f)), res(f))",
								By(Normalized, arrow, linear.At(f)))
							d.Show(
								"both restrict to zero",
								BySets(
									family[2],
									scalar,
									member,
									family[3].At(f),
									module_homomorphism.HomSmul.Read(restriction).AsFact().At(c, s),
									module_homomorphism.HomZero.Read(restriction)))
						}))
					b.Show(
						"the sheaf is separated, so the multiple is zero",
						BySets(
							family[0],
							family[1],
							family[2],
							scalar,
							isModule,
							agree,
							separated.At(U, S, b.TermAs[D]("F(U).smul(c, s)"), b.TermAs[D]("F(U).zero")),
							kernel.At(U),
							module.SmulIn.At(R, sections, c, s),
							submodule.SubmoduleZero.At(R, sections, b.TermAs[Set[D]]("«torsion»(U)"))))
				}))
			a.Show(
				"submodules that restriction keeps, with membership decided on a covering family",
				By(
					coverage,
					sheaf,
					kernel,
					stable,
					local,
					At(SheafOfSubmodules, R, C, J, F, res, a.TermAs[Fun2[A, D, Bool]]("«torsion»"))))
		}),
})}
