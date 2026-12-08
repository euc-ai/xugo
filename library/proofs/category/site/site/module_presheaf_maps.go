// Maps of presheaves of modules on a site: a family of linear maps that
// becomes natural after an injective map of presheaves, and a presheaf of
// modules carried isomorphically onto a sheaf of modules.

package site

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/category/category"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// SiteSheafMapThroughInjection — a family g of linear maps between two
// presheaves of modules is a map of presheaves when, followed by a map of
// presheaves read that is injective at every object, it is a map of
// presheaves h: naturality is reflected through read.
var SiteSheafMapThroughInjection = siteSheafMapThroughInjectionThm{family.Add(registry.ProofEntry{
	Name: "SiteSheafMapThroughInjection",
	Key:  "prop_990ffb9a9394a7f3",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A,M). " +
			"∀S:(A→module_ops(B,D)). " +
			"∀s:(M→D→D). " +
			"∀T:(A→module_ops(B,E)). " +
			"∀t:(M→E→E). " +
			"∀L:(A→module_ops(B,H)). " +
			"∀r:(M→H→H). " +
			"∀g:(A→D→E). " +
			"∀read:(A→E→H). " +
			"∀h:(A→D→H).",
		Hypotheses: []string{
			"category(C)",
			"module_site_presheaf(R,C,S,s)",
			"module_site_presheaf(R,C,T,t)",
			"site_sheaf_map(R,C,T,t,L,r,read)",
			"site_sheaf_map(R,C,S,s,L,r,h)",
			"∀U:A. U∈C.objects ⇒ module_homomorphism(R,S(U),T(U),g(U)) ∧ injective_on(T(U).carrier,read(U))",
			"∀U:A. ∀x:D. U∈C.objects ∧ x∈S(U).carrier ⇒ read(U,g(U,x))=h(U,x)",
		},
		Conclusion: "site_sheaf_map(R,C,S,s,T,t,g)",
	}, func(
		b *Argument,
		R *Expr[RingOps[B]],
		C *Expr[CategoryOps[A, M]],
		S *Arrow[A, ModuleOps[B, D]],
		s *Arrow2[M, D, D],
		T *Arrow[A, ModuleOps[B, E]],
		t *Arrow2[M, E, E],
		L *Arrow[A, ModuleOps[B, H]],
		r *Arrow2[M, H, H],
		_ *Arrow2[A, D, E],
		read *Arrow2[A, E, H],
		h *Arrow2[A, D, H],
		given Fact,
	) {
		facts := b.Conjuncts(
			given,
			"the category",
			"the source presheaf",
			"the target presheaf",
			"the target comparison is natural",
			"the composite is natural",
			"the component maps and injective comparison",
			"the values of the composite")
		linear := b.Have(
			"the candidate map is linear at each object",
			"∀U:A. U∈C.objects ⇒ module_homomorphism(R,S(U),T(U),g(U))",
			By(facts[5]))
		readNatural := b.Conjuncts(
			b.Unfolded(facts[3], SiteSheafMapDef),
			"the comparisons are linear",
			"the comparisons commute with restrictions")[1]
		hNatural := b.Conjuncts(
			b.Unfolded(facts[4], SiteSheafMapDef),
			"the composites are linear",
			"the composites commute with restrictions")[1]
		targetRestricts := b.Conjuncts(
			b.Unfolded(facts[2], ModuleSitePresheafDef),
			"the ring",
			"the carrier presheaf",
			"the object modules",
			"restrictions are linear")[3]
		sourceRestricts := b.Conjuncts(
			b.Unfolded(facts[1], ModuleSitePresheafDef),
			"the ring",
			"the carrier presheaf",
			"the object modules",
			"restrictions are linear")[3]
		natural := b.Have(
			"the candidate map commutes with restrictions",
			Statement{
				Binders: "∀f:M. ∀x:D.",
				Hypotheses: []string{
					"f ∈ C.morphisms",
					"x ∈ S(C.target(f)).carrier",
				},
				Conclusion: "g(C.source(f), s(f, x)) = t(f, g(C.target(f), x))",
			},
			Derive(func(c *Argument) {
				f, x := c.FixAs[M]("f"), c.FixAs[D]("x")
				input := c.Conjuncts(
					c.Assume(),
					"the morphism",
					"the source vector")
				ends := c.Have(
					"the morphism has object endpoints",
					"C.source(f)∈C.objects ∧ C.target(f)∈C.objects",
					By(input[0], category.MorphismEnds.Read(facts[0]).AsFact().At(f)))
				V, U := c.TermAs[A]("C.source(f)"), c.TermAs[A]("C.target(f)")
				atTarget := c.Have(
					"the candidate map is linear at the target of f",
					"module_homomorphism(R,S(C.target(f)),T(C.target(f)),g(C.target(f)))",
					By(ends, linear.At(U)))
				atSource := c.Have(
					"the candidate map is linear at the source of f",
					"module_homomorphism(R,S(C.source(f)),T(C.source(f)),g(C.source(f)))",
					By(ends, linear.At(V)))
				gx := c.Have(
					"the image at the target is a vector",
					"g(C.target(f),x)∈T(C.target(f)).carrier",
					By(input[1], module_homomorphism.HomIn.Read(atTarget).AsFact().At(x)))
				sLin := c.Have(
					"restriction in the source presheaf is linear",
					"module_homomorphism(R,S(C.target(f)),S(C.source(f)),s(f))",
					By(input[0], sourceRestricts.At(f)))
				tLin := c.Have(
					"restriction in the target presheaf is linear",
					"module_homomorphism(R,T(C.target(f)),T(C.source(f)),t(f))",
					By(input[0], targetRestricts.At(f)))
				sx := c.TermAs[D]("s(f,x)")
				sxIn := c.Have(
					"the source restriction is in its carrier",
					"s(f,x)∈S(C.source(f)).carrier",
					By(input[1], module_homomorphism.HomIn.Read(sLin).AsFact().At(x)))
				left := c.TermAs[E]("g(C.source(f),s(f,x))")
				right := c.TermAs[E]("t(f,g(C.target(f),x))")
				carriers := c.Have(
					"both compositions give vectors in the target module over the source",
					"g(C.source(f),s(f,x))∈T(C.source(f)).carrier ∧ t(f,g(C.target(f),x))∈T(C.source(f)).carrier",
					By(
						sxIn,
						gx,
						module_homomorphism.HomIn.Read(atSource).AsFact().At(sx),
						module_homomorphism.HomIn.Read(tLin).AsFact().At(c.TermAs[E]("g(C.target(f),x)"))))
				equal := c.Have(
					"the two vectors have the same compared value",
					"read(C.source(f),g(C.source(f),s(f,x)))=read(C.source(f),t(f,g(C.target(f),x)))",
					By(
						ends,
						input[0],
						input[1],
						gx,
						sxIn,
						facts[6].At(U, x),
						facts[6].At(V, sx),
						hNatural.At(f, x),
						readNatural.At(f, c.TermAs[E]("g(C.target(f),x)"))))
				inj := c.Have(
					"comparison over the source object is injective",
					"injective_on(T(C.source(f)).carrier,read(C.source(f)))",
					By(ends, facts[5].At(V)))
				c.Show(
					"injectivity gives commutation before the comparison",
					By(equal, carriers, c.Unfolded(inj, functions.InjectiveOnDef).At(left, right)))
			}))
		b.Show(
			"the linear natural transformation is a map of presheaves",
			Simp(Fwd(SiteSheafMapDef)),
			By(linear, natural))
	}),
})}

// ModuleSheafAlongIsomorphism — a family of modules over the objects of a
// site, with restrictions that keep sections, carried by isomorphisms
// commuting with restriction onto a sheaf of modules, is a sheaf of modules:
// the module presheaf laws and the sheaf condition are read through the
// isomorphisms.
var ModuleSheafAlongIsomorphism = moduleSheafAlongIsomorphismThm{family.Add(registry.ProofEntry{
	Name: "ModuleSheafAlongIsomorphism",
	Key:  "prop_8fd87c804d21e487",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A,M). " +
			"∀J:(A→set(set(M))). " +
			"∀F:(A→module_ops(B,D)). " +
			"∀r:(M→D→D). " +
			"∀G:(A→module_ops(B,E)). " +
			"∀s:(M→E→E). " +
			"∀φ:(A→D→E).",
		Hypotheses: []string{
			"coverage(C,J)", "module_site_sheaf(R,C,J,G,s)",
			"∀U:A. U∈C.objects ⇒ module_isomorphism(R,F(U),G(U),φ(U))",
			"∀f:M. ∀x:D. " +
				"    f∈C.morphisms ∧ x∈F(C.target(f)).carrier ⇒ φ(C.source(f),r(f,x))=s(f,φ(C.target(f),x))",
			"∀f:M. ∀x:D. f∈C.morphisms ∧ x∈F(C.target(f)).carrier ⇒ r(f,x)∈F(C.source(f)).carrier",
		},
		Conclusion: "module_site_sheaf(R,C,J,F,r)",
		Abbrev: Abbrev{
			{Name: "Fc", Text: "λU:A. F(U).carrier"}, {Name: "Gc", Text: "λU:A. G(U).carrier"},
			{Name: "ψ", Text: "λU:A. inverse_on(F(U).carrier,φ(U))"},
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
		_ *Arrow2[A, D, E],
		given Fact,
	) {
		h := b.Conjuncts(
			given,
			"the coverage",
			"the target module sheaf",
			"the pointwise isomorphisms",
			"naturality",
			"restrictions take sections to sections")
		cat := b.Have(
			"the coverage gives a category",
			"category(C)",
			By(h[0], CoverageCategory.At(C, J)))
		presheaf := b.Have(
			"the target is a presheaf of modules",
			"module_site_presheaf(R,C,G,s)",
			By(h[1], ModuleSiteSheafDef.At(R, C, J, G, s)))
		mod := b.Conjuncts(
			b.Unfolded(presheaf, ModuleSitePresheafDef),
			"the coefficient ring",
			"target carrier presheaf",
			"target modules",
			"target linear restrictions")
		presheafLaws := b.Conjuncts(
			b.Unfolded(mod[1], SitePresheafDef),
			"target category",
			"target restriction carrier law",
			"target identity law",
			"target composition law")
		carrierSheaf := b.Have(
			"the target carriers form a sheaf",
			"site_sheaf(C,J,«Gc»,s)",
			By(h[1], ModuleSiteSheafDef.At(R, C, J, G, s)))
		sheafLaws := b.Conjuncts(
			b.Unfolded(carrierSheaf, SiteSheafDef),
			"the target presheaf",
			"separatedness",
			"gluing")
		iso := b.Have(
			"each forward map is linear and bijective",
			Statement{
				Binders: "∀U:A.",
				Hypotheses: []string{
					"U ∈ C.objects",
				},
				Conclusion: "module_homomorphism(R, F(U), G(U), φ(U)) ∧ " +
					"injective_on(F(U).carrier, φ(U)) ∧ " +
					"image(φ(U), F(U).carrier) = G(U).carrier",
			},
			Derive(func(c *Argument) {
				U := c.FixAs[A]("U")
				c.Show(
					"read the pointwise isomorphism",
					By(
						c.Assume(),
						h[2].At(U),
						module_homomorphism.ModuleIsomorphismDef.At(
							R, F.Apply(U), G.Apply(U), c.TermAs[Fun[D, E]]("φ(U)"))))
			}))
		forward := b.Have(
			"forward maps preserve carrier membership and reflect equality",
			Statement{
				Binders: "∀U:A.",
				Hypotheses: []string{
					"U ∈ C.objects",
				},
				Conclusion: "(∀x:D. x ∈ F(U).carrier ⇒ φ(U, x) ∈ G(U).carrier) ∧ " +
					"(∀x y:D. x ∈ F(U).carrier ∧ y ∈ F(U).carrier ∧ φ(U, x) = φ(U, y) ⇒ x = y)",
			},
			Derive(func(c *Argument) {
				U := c.FixAs[A]("U")
				object := c.Assume()
				c.Show(
					"use the image carrier and injectivity",
					SplitConj(
						Case(
							"the image carrier",
							Derive(func(d *Argument) {
								d.FixAs[D]("x")
								d.Show(
									"the image is the target carrier",
									BySets(
										object,
										d.Assume(),
										iso.At(U),
										set_basic.InImage.At(
											c.TermAs[Fun[D, E]]("φ(U)"), d.TermAs[Set[D]]("F(U).carrier"), d.TermAs[E]("φ(U,x)"))))
							})),
						Case(
							"the forward map is injective",
							By(
								object,
								iso.At(U),
								functions.InjectiveOnDef.At(c.TermAs[Set[D]]("F(U).carrier"), c.TermAs[Fun[D, E]]("φ(U)")))),
					))
			}))
		backward := b.Have(
			"inverse maps take target sections to their preimages",
			"∀U:A. ∀y:E. U∈C.objects ∧ y∈G(U).carrier ⇒ «ψ»(U,y)∈F(U).carrier ∧ φ(U,«ψ»(U,y))=y",
			Derive(func(c *Argument) {
				U := c.FixAs[A]("U")
				y := c.FixAs[E]("y")
				in := c.Assume()
				carrier := c.TermAs[Set[D]]("F(U).carrier")
				c.Show(
					"surjectivity provides the inverse's defining preimage",
					By(
						in,
						iso.At(U),
						functions.InverseOnIn.At(carrier, c.TermAs[Fun[D, E]]("φ(U)"), y),
						functions.InverseOnRight.At(carrier, c.TermAs[Fun[D, E]]("φ(U)"), y)))
			}))
		ends := b.Have(
			"all morphism endpoints are objects",
			"∀f:M. f∈C.morphisms ⇒ C.source(f)∈C.objects ∧ C.target(f)∈C.objects",
			By(category.MorphismEnds.Read(cat)))
		linear := b.Have(
			"restrictions are conjugate to target restrictions by the component isomorphisms",
			"∀f:M. f∈C.morphisms ⇒ module_homomorphism(R,F(C.target(f)),F(C.source(f)),r(f))",
			Derive(func(c *Argument) {
				f := c.FixAs[M]("f")
				in := c.Assume()
				U, V := c.TermAs[A]("C.target(f)"), c.TermAs[A]("C.source(f)")
				FU, FV, GU, GV := F.Apply(U), F.Apply(V), G.Apply(U), G.Apply(V)
				inverse := c.TermAs[Fun[E, D]]("«ψ»(C.source(f))")
				push := c.Have(
					"apply the forward isomorphism and the target restriction",
					"module_homomorphism(R,F(C.target(f)),G(C.source(f)),s(f)∘φ(C.target(f)))",
					By(
						in,
						ends.At(f),
						iso.At(U),
						mod[3].At(f),
						module_homomorphism.HomCompose.At(
							R, FU, GU, GV, c.TermAs[Fun[D, E]]("φ(C.target(f))"), c.TermAs[Fun[E, E]]("s(f)"))))
				composite := c.TermAs[Fun[D, E]]("s(f)∘φ(C.target(f))")
				pull := c.Have(
					"the inverse component is linear",
					"module_homomorphism(R,G(C.source(f)),F(C.source(f)),«ψ»(C.source(f)))",
					By(
						in,
						ends.At(f),
						h[2].At(V),
						module_homomorphism.IsomorphismInverse.At(R, FV, GV, c.TermAs[Fun[D, E]]("φ(C.source(f))")),
						module_homomorphism.ModuleIsomorphismDef.At(R, GV, FV, inverse)))
				conjugate := c.Have(
					"the conjugate composite is linear",
					"module_homomorphism(R,F(C.target(f)),F(C.source(f)),«ψ»(C.source(f))∘(s(f)∘φ(C.target(f))))",
					By(push, pull, module_homomorphism.HomCompose.At(R, FU, GV, FV, composite, inverse)))
				agree := c.Have(
					"the source restriction is the conjugate on its carrier",
					"∀x:D. x∈F(C.target(f)).carrier ⇒ r(f,x)=(«ψ»(C.source(f))∘(s(f)∘φ(C.target(f))))(x)",
					Derive(func(d *Argument) {
						x := d.FixAs[D]("x")
						member := d.Assume()
						natural := d.Have(
							"forward restriction commutes with the map",
							"φ(C.source(f),r(f,x))=s(f,φ(C.target(f),x))",
							By(in, member, h[3].At(f, x)))
						leftInverse := d.Have(
							"apply the inverse to the image of the source restriction",
							"«ψ»(C.source(f),φ(C.source(f),r(f,x)))=r(f,x)",
							By(
								in,
								member,
								ends.At(f),
								iso.At(V),
								h[4].At(f, x),
								functions.InverseOnLeft.At(d.TermAs[Set[D]]("F(C.source(f)).carrier"),
									d.TermAs[Fun[D, E]]("φ(C.source(f))"), d.TermAs[D]("r(f,x)"))))
						innerComposition := functions.ComposeApply.At(
							d.TermAs[Fun[E, E]]("s(f)"), d.TermAs[Fun[D, E]]("φ(C.target(f))")).At(
							x)
						outerComposition := functions.ComposeApply.At(inverse, composite).At(x)
						d.Show(
							"compute the two composites and use naturality",
							By(natural, leftInverse, innerComposition, outerComposition))
					}))
				c.Show(
					"linearity transfers through equality on the carrier",
					By(
						conjugate,
						agree,
						module_homomorphism.HomCongruence.At(R, FU, FV,
							c.TermAs[Fun[D, D]]("«ψ»(C.source(f))∘(s(f)∘φ(C.target(f)))"), c.TermAs[Fun[D, D]]("r(f)"))))
			}))
		mods := b.Have(
			"each source object has a module",
			"∀U:A. U∈C.objects ⇒ module_on(R,F(U))",
			Derive(func(c *Argument) {
				U := c.FixAs[A]("U")
				object := c.Assume()
				hom := c.Have(
					"the component is linear",
					"module_homomorphism(R,F(U),G(U),φ(U))",
					By(object, iso.At(U)))
				c.Show(
					"the domain of a linear map is a module",
					By(module_homomorphism.HomSource.Read(hom)))
			}))
		sourcePresheaf := b.Have(
			"transport the identity and composition laws to the source carriers",
			"site_presheaf(C,«Fc»,r)",
			Unfold(SitePresheafDef),
			SplitConjAll(
				Case(
					"the category",
					By(cat)),
				Case(
					"restrictions preserve carrier membership",
					By(h[4])),
				Case(
					"identities act as identities",
					Derive(func(c *Argument) {
						U, x := c.FixAs[A]("U"), c.FixAs[D]("x")
						in := c.Assume()
						identity := c.TermAs[M]("C.identity(U)")
						c.Show(
							"apply the identity law in the target and reflect equality",
							By(
								Normalized,
								in,
								category.IdentityMorphism.Read(cat).AsFact().At(U),
								h[3].At(identity, x),
								h[4].At(identity, x),
								forward.At(U),
								presheafLaws[2].At(U, c.TermAs[E]("φ(U,x)"))))
					})),
				Case(
					"composites act as successive restrictions",
					Derive(func(c *Argument) {
						f, g, x := c.FixAs[M]("f"), c.FixAs[M]("g"), c.FixAs[D]("x")
						in := c.Assume()
						composite := c.TermAs[M]("C.compose(g,f)")
						from, to := c.TermAs[A]("C.source(f)"), c.TermAs[A]("C.target(g)")
						shape := c.Have(
							"the composite goes from the source of f to the target of g",
							"C.compose(g,f)∈C.morphisms ∧ "+
								"C.source(C.compose(g,f))=C.source(f) ∧ "+
								"C.target(C.compose(g,f))=C.target(g)",
							By(in, category.CompositeMorphism.Read(cat).AsFact().At(f, g)))
						rgx := c.TermAs[D]("r(g,x)")
						left, right := c.TermAs[D]("r(C.compose(g,f),x)"), c.TermAs[D]("r(f,r(g,x))")
						intermediate := c.Have(
							"the first restriction has the carrier of the intermediate object",
							"r(g,x)∈F(C.target(f)).carrier",
							By(in, h[4].At(g, x)))
						leftIn := c.Have(
							"the direct restriction is a section over the source",
							"r(C.compose(g,f),x)∈F(C.source(f)).carrier",
							By(in, shape, h[4].At(composite, x)))
						rightIn := c.Have(
							"the iterated restriction is a section over the source",
							"r(f,r(g,x))∈F(C.source(f)).carrier",
							By(in, intermediate, h[4].At(f, rgx)))
						fx := c.TermAs[E]("φ(C.target(g),x)")
						xIn := c.Have(
							"the image of the initial section is in the target carrier",
							"φ(C.target(g),x)∈G(C.target(g)).carrier",
							By(in, ends.At(g), forward.At(to)))
						targetEq := c.Have(
							"the target restrictions obey composition on the image",
							"s(C.compose(g,f),φ(C.target(g),x))=s(f,s(g,φ(C.target(g),x)))",
							By(in, xIn, presheafLaws[3].At(f, g, fx)))
						direct := c.Have(
							"naturality identifies the direct restriction",
							"φ(C.source(f),r(C.compose(g,f),x))=s(C.compose(g,f),φ(C.target(g),x))",
							By(in, shape, h[3].At(composite, x)))
						iterated := c.Have(
							"naturality identifies the iterated restriction",
							"φ(C.source(f),r(f,r(g,x)))=s(f,s(g,φ(C.target(g),x)))",
							By(in, intermediate, h[3].At(f, rgx), h[3].At(g, x)))
						injective := c.Have(
							"the component reflects equality of source sections",
							Statement{
								Binders: "∀x y:D.",
								Hypotheses: []string{
									"x ∈ F(C.source(f)).carrier",
									"y ∈ F(C.source(f)).carrier",
									"φ(C.source(f), x) = φ(C.source(f), y)",
								},
								Conclusion: "x = y",
							},
							By(in, ends.At(f), forward.At(from)))
						c.Show(
							"the component reflects the target composition law",
							By(Normalized, leftIn, rightIn, direct, iterated, targetEq, injective.At(left, right)))
					})),
			))
		sourceSheaf := b.Have(
			"the source carriers are a sheaf",
			"site_sheaf(C,J,«Fc»,r)",
			Unfold(SiteSheafDef),
			SplitConjAll(
				Case(
					"the carrier presheaf",
					By(sourcePresheaf)),
				Case(
					"separatedness transfers by forward naturality and injectivity",
					Derive(func(c *Argument) {
						U, S, x, y := c.FixAs[A]("U"), c.FixAs[Set[M]]("S"), c.FixAs[D]("x"), c.FixAs[D]("y")
						in := c.Assume()
						equal := c.Have(
							"the forward sections agree on the cover",
							"∀f:M. f∈S ⇒ s(f,φ(U,x))=s(f,φ(U,y))",
							Derive(func(d *Argument) {
								f := d.FixAs[M]("f")
								d.Show(
									"forward naturality reads equal restrictions",
									By(
										Normalized,
										in,
										d.Assume(),
										h[0],
										CoverageArrows.At(C, J, U, S, f),
										h[3].At(f, x),
										h[3].At(f, y)))
							}))
						c.Show(
							"the target separatedness and pointwise injectivity identify the sections",
							By(in, equal, forward.At(U), sheafLaws[1].At(U, S, c.TermAs[E]("φ(U,x)"), c.TermAs[E]("φ(U,y)"))))
					})),
				Case(
					"compatible families glue by taking a target glue back through the inverse",
					Derive(func(c *Argument) {
						U, S := c.FixAs[A]("U"), c.FixAs[Set[M]]("S")
						c.FixAs[Fun[M, D]]("σ")
						in := c.Assume()
						sections := c.Have(
							"the forward family consists of sections",
							"∀f:M. f∈S ⇒ φ(C.source(f),σ(f))∈G(C.source(f)).carrier",
							Derive(func(d *Argument) {
								f := d.FixAs[M]("f")
								d.Show(
									"the component sends the local section to a section",
									By(
										in,
										d.Assume(),
										h[0],
										CoverageArrows.At(C, J, U, S, f),
										ends.At(f),
										forward.At(d.TermAs[A]("C.source(f)"))))
							}))
						matches := c.Have(
							"the forward family is compatible on overlaps",
							Statement{
								Binders: "∀f f' g g':M.",
								Hypotheses: []string{
									"f ∈ S",
									"f' ∈ S",
									"g ∈ C.morphisms",
									"g' ∈ C.morphisms",
									"C.target(g) = C.source(f)",
									"C.target(g') = C.source(f')",
									"C.source(g) = C.source(g')",
									"C.compose(f, g) = C.compose(f', g')",
								},
								Conclusion: "s(g, φ(C.source(f), σ(f))) = s(g', φ(C.source(f'), σ(f')))",
							},
							Derive(func(d *Argument) {
								d.FixAs[M]("f")
								d.FixAs[M]("f'")
								g, g1 := d.FixAs[M]("g"), d.FixAs[M]("g'")
								d.Show(
									"naturality expresses compatibility over the common source",
									By(Normalized, in, d.Assume(), h[3].At(g, d.TermAs[D]("σ(f)")), h[3].At(g1, d.TermAs[D]("σ(f')"))))
							}))
						y, glue := c.ObtainAs[E](
							"glue the forward family in the target sheaf",
							"∃y:E. y∈G(U).carrier ∧ (∀f:M. f∈S ⇒ s(f,y)=φ(C.source(f),σ(f)))",
							By(in, sections, matches, sheafLaws[2].At(U, S, c.TermAs[Fun[M, E]]("λf:M. φ(C.source(f),σ(f))"))))
						x := c.TermAs[D]("«ψ»(U,y)")
						preimage := c.Have(
							"the target glue has its inverse section over the base",
							"«ψ»(U,y)∈F(U).carrier ∧ φ(U,«ψ»(U,y))=y",
							By(in, glue, backward.At(U, y)))
						c.Take(x)
						c.Show(
							"the inverse section restricts to each member of the family",
							SplitConj(
								Case(
									"the inverse section lies in the source carrier",
									By(preimage)),
								Case(
									"its restrictions are the given sections",
									Derive(func(d *Argument) {
										f := d.FixAs[M]("f")
										d.Show(
											"their forward images agree and the local component is injective",
											By(
												Normalized,
												in,
												d.Assume(),
												glue,
												preimage,
												h[0],
												CoverageArrows.At(C, J, U, S, f),
												ends.At(f),
												h[3].At(f, x),
												h[4].At(f, x),
												forward.At(d.TermAs[A]("C.source(f)"))))
									})),
							))
					})),
			))
		b.Show(
			"the transported restrictions and carrier sheaf define a sheaf of modules",
			By(
				mod[0],
				mods,
				linear,
				sourcePresheaf,
				sourceSheaf,
				ModuleSitePresheafDef.At(R, C, F, r),
				ModuleSiteSheafDef.At(R, C, J, F, r)))
	}),
})}
