package sheaf_cohomology_transport

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/category/category"
	"github.com/euc-ai/xugo/library/proofs/category/site/site"
	"github.com/euc-ai/xugo/library/proofs/category/site/site_isomorphism"
	"github.com/euc-ai/xugo/library/registry"
)

// siteTransportCanonicalCoefficients transports an arbitrary module presheaf by restriction along the inverse components.
var siteTransportCanonicalCoefficients = siteTransportCanonicalCoefficientsThm{family.Add(registry.ProofEntry{
	Name: "siteTransportCanonicalCoefficients",
	Key:  "prop_3afa7da5080f4d13",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A,M). " +
			"∀J:(A→set(set(M))). " +
			"∀F:(A→module_ops(B,D)). " +
			"∀res:(M→D→D). " +
			"∀Ψ:functor_ops(A,M,A,M). " +
			"∀ψ:(A→D→D). " +
			"∀η:(A→M). " +
			"∀G:(A→module_ops(B,E)). " +
			"∀r:(M→E→E).",
		Hypotheses: []string{
			"site_transport(R,C,J,F,res,C,J,F,res,Ψ,ψ)",
			"natural_isomorphism(C,C,identity_functor(C),Ψ,η)",
			"module_site_presheaf(R,C,G,r)",
		},
		Conclusion: "site_transport(R,C,J,G,r,C,J,G,r,Ψ,λW:A. r(«inverseComponent»(W)))",
	}, func(
		b *Argument,
		R *Expr[RingOps[B]],
		C *Expr[CategoryOps[A, M]],
		_ *Arrow2[A, Set[M], Bool],
		_ *Arrow[A, ModuleOps[B, D]],
		_ *Arrow2[M, D, D],
		Ψ *Expr[category.FunctorOps[A, M, A, M]],
		_ *Arrow2[A, D, D],
		η *Arrow[A, M],
		G *Arrow[A, ModuleOps[B, E]],
		r *Arrow2[M, E, E],
		given Fact,
	) {
		h := b.Conjuncts(
			given,
			"the site automorphism with its reference coefficient presheaf",
			"η is a natural isomorphism from the identity",
			"the new module presheaf")
		components := b.Conjuncts(
			GroupPremises(h[1], At(category.NaturalIsomorphismFromIdentity, C, Ψ, η)),
			"η(W) runs from W to Ψ.obj(W) with its inverse back",
			"the squares of η commute",
			"the squares of the inverses commute")
		autoSites := site_isomorphism.SiteTransportSites.Read(h[0])
		autoFunctor := category.IsomorphismOfCategoriesFunctor.Read(
			site_isomorphism.IsomorphismOfSitesCategories.Read(autoSites))
		laws := b.Conjuncts(
			b.Unfolded(site.ModulePresheafSets.Read(h[2]), site.SitePresheafDef),
			"the category",
			"restriction preserves membership",
			"identity restriction",
			"composition restriction")
		inverse := components[2]
		b.Do(site_isomorphism.SiteTransportDef.Intro(
			Case(
				"Ψ is an automorphism of the site",
				By(autoSites)),
			Case(
				"the inverse arrows induce section isomorphisms",
				Derive(func(c *Argument) {
					W := c.FixAs[A]("W")
					in := c.Assume()
					data := c.Conjuncts(
						GroupPremises(in, components[0].At(W)),
						"the forward component is a morphism",
						"its source",
						"its target",
						"the inverse component is a morphism",
						"its source",
						"its target",
						"the inverse after the forward",
						"the forward after the inverse")
					c.Show(
						"restriction along the inverse is an isomorphism over the prescribed ends",
						By(
							h[2],
							data[0],
							data[1],
							data[2],
							data[3],
							data[4],
							data[5],
							data[6],
							data[7],
							At(
								site.ModuleSitePresheafInverseArrow, R, C, G, r, c.Term("«inverseComponent»(W)"), c.Term("η(W)"))))
				})),
			Case(
				"restriction along the inverse components commutes with presheaf restriction",
				Derive(func(c *Argument) {
					f, s := c.FixAs[M]("f"), c.FixAs[E]("s")
					in := c.Conjuncts(
						c.Assume(),
						"the arrow",
						"the target section")
					U, V := c.TermAs[A]("C.source(f)"), c.TermAs[A]("C.target(f)")
					ends := c.Conjuncts(
						GroupPremises(in[0], category.MorphismEnds.Read(laws[0]).AsFact().At(f)),
						"the arrow source is an object",
						"the arrow target is an object")
					left := c.Conjuncts(
						GroupPremises(ends[0], components[0].At(U)),
						"η at the source is a morphism",
						"its source",
						"its target",
						"the inverse of η at the source is a morphism",
						"its source",
						"its target",
						"the inverse after the forward",
						"the forward after the inverse")
					right := c.Conjuncts(
						GroupPremises(ends[1], components[0].At(V)),
						"η at the target is a morphism",
						"its source",
						"its target",
						"the inverse of η at the target is a morphism",
						"its source",
						"its target",
						"the inverse after the forward",
						"the forward after the inverse")
					mapped := c.Conjuncts(
						GroupPremises(in[0], category.FunctorMapEnds.Read(autoFunctor).AsFact().At(f)),
						"the image is a morphism",
						"its source",
						"its target")
					lhs := c.Have(
						"the first composite restriction is along the left composite",
						"r(C.compose(f,«inverseComponent»(C.source(f))),s)=r(«inverseComponent»(C.source(f)),r(f,s))",
						By(
							in[0],
							in[1],
							left[3],
							left[5],
							laws[3].At(c.TermAs[M]("«inverseComponent»(C.source(f))"), f, s)))
					rhs := c.Have(
						"the second composite restriction is along the right composite",
						"r(C.compose(«inverseComponent»(C.target(f)),Ψ.map(f)),s)=r(Ψ.map(f),r( "+
							"        «inverseComponent»(C.target(f)),s))",
						By(
							in[1],
							mapped[0],
							mapped[2],
							right[3],
							right[4],
							right[5],
							laws[3].At(c.TermAs[M]("Ψ.map(f)"), c.TermAs[M]("«inverseComponent»(C.target(f))"), s)))
					c.Show(
						"the inverse component square identifies the two restrictions",
						By(in[0], lhs, rhs, inverse.At(f)))
				}))))
	}),
})}

// siteTransportReferenceCoefficient — when restricting ψ(W, s) along η(W)
// gives back s, ψ is restriction along the inverse of η: restrict that
// equation along the inverse component.
var siteTransportReferenceCoefficient = siteTransportReferenceCoefficientThm{family.Add(registry.ProofEntry{
	Name: "siteTransportReferenceCoefficient",
	Key:  "prop_7cbd2fe9d9ea7e55",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A, M). " +
			"∀J:(A → set(set(M))). " +
			"∀F:(A → module_ops(B, D)). " +
			"∀res:(M → D → D). " +
			"∀Ψ:functor_ops(A, M, A, M). " +
			"∀ψ:(A → D → D). " +
			"∀η:(A → M). " +
			"∀W:A. " +
			"∀s:D.",
		Hypotheses: []string{
			"site_transport(R, C, J, F, res, C, J, F, res, Ψ, ψ)",
			"natural_isomorphism(C, C, identity_functor(C), Ψ, η)",
			"module_site_presheaf(R, C, F, res)",
			"∀V:A. ∀x:D. V ∈ C.objects ∧ x ∈ F(V).carrier ⇒ res(η(V), ψ(V, x)) = x",
			"W ∈ C.objects",
			"s ∈ F(W).carrier",
		},
		Conclusion: "ψ(W, s) = res(«inverseComponent»(W), s)",
	}, func(
		b *Argument,
		R *Expr[RingOps[B]],
		C *Expr[CategoryOps[A, M]],
		_ *Arrow2[A, Set[M], Bool],
		F *Arrow[A, ModuleOps[B, D]],
		_ *Arrow2[M, D, D],
		Ψ *Expr[category.FunctorOps[A, M, A, M]],
		_ *Arrow2[A, D, D],
		η *Arrow[A, M],
		W *Expr[A],
		s *Expr[D],
		transport, natural, presheaf, restricts, object, section Fact,
	) {
		components := b.Conjuncts(
			GroupPremises(natural, At(category.NaturalIsomorphismFromIdentity, C, Ψ, η)),
			"η(W) runs from W to Ψ.obj(W) with its inverse back",
			"the squares of η commute",
			"the squares of the inverses commute")
		laws := b.Conjuncts(
			b.Unfolded(site.ModulePresheafSets.Read(presheaf), site.SitePresheafDef),
			"C is a category",
			"restriction keeps sections",
			"restriction along an identity is the identity",
			"restrictions compose")
		data := b.Conjuncts(
			GroupPremises(object, components[0].At(W)),
			"η(W) is a morphism",
			"its source",
			"its target",
			"its inverse is a morphism",
			"its source",
			"its target",
			"the inverse after η(W)",
			"η(W) after the inverse")
		image := b.TermAs[A]("Ψ.obj(W)")
		imageObject := b.Have(
			"the image of W is an object",
			"Ψ.obj(W) ∈ C.objects",
			By(
				Normalized,
				data[0],
				data[2],
				category.MorphismEnds.Read(laws[0]).AsFact().At(b.TermAs[M]("η(W)"))))
		isomorphism := b.Have(
			"ψ(W) is an isomorphism of the sections over W onto those over its image",
			"module_isomorphism(R, F(W), F(Ψ.obj(W)), ψ(W))",
			By(object, site_isomorphism.SiteTransportSections.Read(transport).AsFact().At(W)))
		linear := b.Have(
			"ψ(W) is linear",
			"module_homomorphism(R, F(W), F(Ψ.obj(W)), ψ(W))",
			By(
				isomorphism,
				module_homomorphism.ModuleIsomorphismDef.At(
					R, F.Apply(W), F.Apply(image), b.TermAs[Fun[D, D]]("ψ(W)"))))
		y := b.TermAs[D]("ψ(W, s)")
		member := b.Have(
			"ψ(W, s) is a section over the image of W",
			"ψ(W, s) ∈ F(Ψ.obj(W)).carrier",
			By(section, module_homomorphism.HomIn.Read(linear).AsFact().At(s)))
		back := b.Have(
			"restricting along η(W) and then along its inverse is restricting along the identity",
			"res(«inverseComponent»(W), res(η(W), ψ(W, s))) = ψ(W, s)",
			By(
				data[0],
				data[1],
				data[2],
				data[3],
				data[5],
				data[7],
				member,
				imageObject,
				laws[2].At(image, y),
				laws[3].At(b.TermAs[M]("«inverseComponent»(W)"), b.TermAs[M]("η(W)"), y)))
		b.Show(
			"restrict the equation at W along the inverse",
			By(Normalized, object, section, back, restricts.At(W, s)))
	}),
})}

// siteTransportCoefficientNaturality — a map φ of presheaves commutes with
// the transports ψ and χ that are restriction along the inverse of η: φ
// commutes with restriction.
var siteTransportCoefficientNaturality = siteTransportCoefficientNaturalityThm{family.Add(registry.ProofEntry{
	Name: "siteTransportCoefficientNaturality",
	Key:  "prop_da015afa1055b731",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A, M). " +
			"∀F:(A → module_ops(B, D)). " +
			"∀res:(M → D → D). " +
			"∀Ψ:functor_ops(A, M, A, M). " +
			"∀ψ:(A → D → D). " +
			"∀η:(A → M). " +
			"∀G:(A → module_ops(B, E)). " +
			"∀r:(M → E → E). " +
			"∀χ:(A → E → E). " +
			"∀φ:(A → D → E). " +
			"∀W:A. " +
			"∀s:D.",
		Hypotheses: []string{
			"natural_isomorphism(C, C, identity_functor(C), Ψ, η)",
			"site_sheaf_map(R, C, F, res, G, r, φ)",
			"∀V:A. ∀x:D. V ∈ C.objects ∧ x ∈ F(V).carrier ⇒ ψ(V, x) = res(«inverseComponent»(V), x)",
			"∀V:A. ∀y:E. V ∈ C.objects ∧ y ∈ G(V).carrier ⇒ χ(V, y) = r(«inverseComponent»(V), y)",
			"W ∈ C.objects",
			"s ∈ F(W).carrier",
		},
		Conclusion: "χ(W, φ(W, s)) = φ(Ψ.obj(W), ψ(W, s))",
	}, func(
		b *Argument,
		_ *Expr[RingOps[B]],
		C *Expr[CategoryOps[A, M]],
		_ *Arrow[A, ModuleOps[B, D]],
		_ *Arrow2[M, D, D],
		Ψ *Expr[category.FunctorOps[A, M, A, M]],
		_ *Arrow2[A, D, D],
		η *Arrow[A, M],
		_ *Arrow[A, ModuleOps[B, E]],
		_ *Arrow2[M, E, E],
		_ *Arrow2[A, E, E],
		_ *Arrow2[A, D, E],
		W *Expr[A],
		s *Expr[D],
		natural, sheafMap, sourceRead, targetRead, object, section Fact,
	) {
		components := b.Conjuncts(
			GroupPremises(natural, At(category.NaturalIsomorphismFromIdentity, C, Ψ, η)),
			"η(W) runs from W to Ψ.obj(W) with its inverse back",
			"the squares of η commute",
			"the squares of the inverses commute")
		mapLaws := b.Conjuncts(
			b.Unfolded(sheafMap, site.SiteSheafMapDef),
			"the section maps are linear",
			"the section maps commute with restriction")
		data := b.Conjuncts(
			GroupPremises(object, components[0].At(W)),
			"η(W) is a morphism",
			"its source",
			"its target",
			"its inverse is a morphism",
			"its source",
			"its target",
			"the inverse after η(W)",
			"η(W) after the inverse")
		linear := b.Have(
			"φ(W) is linear",
			"module_homomorphism(R, F(W), G(W), φ(W))",
			By(object, mapLaws[0].At(W)))
		image := b.TermAs[E]("φ(W, s)")
		member := b.Have(
			"φ(W, s) is a section of G over W",
			"φ(W, s) ∈ G(W).carrier",
			By(section, module_homomorphism.HomIn.Read(linear).AsFact().At(s)))
		commute := b.Have(
			"φ commutes with restriction along the inverse of η(W)",
			"φ(Ψ.obj(W), res(«inverseComponent»(W), s)) = r(«inverseComponent»(W), φ(W, s))",
			By(
				Normalized,
				section,
				data[3],
				data[4],
				data[5],
				mapLaws[1].At(b.TermAs[M]("«inverseComponent»(W)"), s)))
		b.Show(
			"both transports are restriction along the inverse",
			By(object, section, member, commute, sourceRead.At(W, s), targetRead.At(W, image)))
	}),
})}

// siteTransportSectionIdentityAt shows that the reference transport fixes sections at an identity component.
var siteTransportSectionIdentityAt = siteTransportSectionIdentityAtThm{family.Add(registry.ProofEntry{
	Name: "siteTransportSectionIdentityAt",
	Key:  "prop_6f332b1c19f40773",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A,M). " +
			"∀J:(A→set(set(M))). " +
			"∀F:(A→module_ops(B,D)). " +
			"∀res:(M→D→D). " +
			"∀Ψ:functor_ops(A,M,A,M). " +
			"∀ψ:(A→D→D). " +
			"∀η:(A→M). " +
			"∀U:A.",
		Hypotheses: []string{
			"site_transport(R,C,J,F,res,C,J,F,res,Ψ,ψ)",
			"natural_isomorphism(C,C,identity_functor(C),Ψ,η)",
			"module_site_presheaf(R,C,F,res)",
			"∀W:A. ∀s:D. W∈C.objects ∧ s∈F(W).carrier ⇒ res(η(W),ψ(W,s))=s",
			"U∈C.objects",
			"η(U)=C.identity(U)",
		},
		Conclusion: "Ψ.obj(U)=U ∧ «inverseComponent»(U)=C.identity(U) ∧ (∀s:D. s∈F(U).carrier ⇒ ψ(U,s)=s)",
	}, func(
		b *Argument,
		R *Expr[RingOps[B]],
		C *Expr[CategoryOps[A, M]],
		J *Arrow2[A, Set[M], Bool],
		F *Arrow[A, ModuleOps[B, D]],
		res *Arrow2[M, D, D],
		Ψ *Expr[category.FunctorOps[A, M, A, M]],
		ψ *Arrow2[A, D, D],
		η *Arrow[A, M],
		U *Expr[A],
		given Fact,
	) {
		h := b.Conjuncts(
			given,
			"the reference site transport",
			"η is a natural isomorphism from the identity",
			"the module presheaf",
			"compatibility with forward restriction",
			"the object",
			"the identity component")
		laws := b.Conjuncts(
			b.Unfolded(site.ModulePresheafSets.Read(h[2]), site.SitePresheafDef),
			"the category",
			"restriction preserves membership",
			"identity restriction",
			"composition restriction")
		object := b.Conjuncts(
			GroupPremises(h[1], h[4], h[5], At(category.NaturalIsomorphismFixedObject, C, Ψ, η, U)),
			"the object is fixed",
			"the inverse is the identity at the object")
		actionValue := b.Have(
			"the reference transport has the value of inverse restriction",
			"∀W:A. ∀s:D. W∈C.objects ∧ s∈F(W).carrier ⇒ ψ(W,s)=res(«inverseComponent»(W),s)",
			By(h[0], h[1], h[2], h[3], At(siteTransportReferenceCoefficient, R, C, J, F, res, Ψ, ψ, η)))
		b.Do(SplitConjAll(
			Case(
				"the image object is the given object",
				By(object[0])),
			Case(
				"the inverse arrow is the identity",
				By(object[1])),
			Case(
				"the reference transport fixes the module of sections",
				Derive(func(c *Argument) {
					s := c.FixAs[D]("s")
					c.Show(
						"the restriction along the identity is identity on sections",
						By(h[4], object[1], c.Assume(), actionValue.At(U, s), laws[2].At(U, s)))
				}))))
	}),
})}
