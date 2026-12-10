// presheaf_short_exact.go — a short exact sequence of presheaves of modules
// gives a short exact sequence of Čech complexes on a family whose tuples
// decompose: degree by degree the maps of cochains are injective and exact in
// the middle because a cochain is read at the components, and onto because
// values at the components lift where the projection is onto and extend by
// naturality. A short exact sequence of sheaves is left exact on sections, so
// it gives one as soon as its projection is onto at the components.

package cech_complex

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/chain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/cohomology_long_exact"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/category/site/site"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/registry"
)

// cechExactDegreeOnComponents — the Čech cochains of one degree of a sequence
// of presheaves of modules, left exact over every object and onto over the
// components of a decomposition of the tuples of that degree, are a short
// exact sequence. Injectivity and exactness in the middle are read at each
// tuple, over its object: a kernel cochain lifts value by value, the lifts
// natural because i is injective. Only surjectivity reads the decomposition:
// a cochain of F” lifts at the components, where p is onto, and extends by
// naturality.
var cechExactDegreeOnComponents = cechExactDegreeOnComponentsThm{family.Add(registry.ProofEntry{
	Name: "cechExactDegreeOnComponents",
	Key:  "prop_34f52013441bd80e",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A, M). " +
			"∀F':(A → module_ops(B, D)). " +
			"∀res':(M → D → D). " +
			"∀F:(A → module_ops(B, E)). " +
			"∀res:(M → E → E). " +
			"∀F'':(A → module_ops(B, H)). " +
			"∀res'':(M → H → H). " +
			"∀i:(A → D → E). " +
			"∀p:(A → E → H). " +
			"∀S:set(M). " +
			"∀n:num. " +
			"∀N:set(prod(num, num → prod(M, M))).",
		Hypotheses: []string{
			"module_site_presheaf(R, C, F', res')",
			"module_site_presheaf(R, C, F, res)",
			"site_sheaf_map(R, C, F', res', F, res, i)",
			"site_sheaf_map(R, C, F, res, F'', res'', p)",
			"∀W:A. " +
				"    W ∈ C.objects ⇒ " +
				"    injective_on(F'(W).carrier, i(W)) ∧ " +
				"    exact_at(F''(W).zero, F'(W).carrier, F(W).carrier, i(W), p(W))",
			"S ⊆ C.morphisms",
			"overlap_decomposition(C, S, n, N)",
			"∀t:prod(num, num → prod(M, M)). t ∈ N ⇒ image(p(«W»(t)), F(«W»(t)).carrier) = F''(«W»(t)).carrier",
		},
		Conclusion: "injective_on(«kernel cochains», «incl») ∧ " +
			"exact_at(«zero», «kernel cochains», «middle», «incl», «proj») ∧ " +
			"image(«proj», «middle») = «last»",
		Abbrev: Abbrev{
			{Name: "W", Text: "λt:prod(num, num → prod(M, M)). overlap_source(C, t)"},
			{Name: "kernel cochains", Text: "site_cech_terms(C, F', res', S, n)"},
			{Name: "middle", Text: "site_cech_terms(C, F, res, S, n)"},
			{Name: "last", Text: "site_cech_terms(C, F'', res'', S, n)"},
			{Name: "incl", Text: "site_cech_map(C, F, S, i)"},
			{Name: "proj", Text: "site_cech_map(C, F'', S, p)"},
			{Name: "zero", Text: "λt:prod(num, num → prod(M, M)). F''(«W»(t)).zero"},
		},
	}, func(
		b *Argument,
		R *Expr[RingOps[B]],
		C *Expr[CategoryOps[A, M]],
		FPrime *Arrow[A, ModuleOps[B, D]],
		resPrime *Arrow2[M, D, D],
		F *Arrow[A, ModuleOps[B, E]],
		res *Arrow2[M, E, E],
		FDoublePrime *Arrow[A, ModuleOps[B, H]],
		resDoublePrime *Arrow2[M, H, H],
		i *Arrow2[A, D, E],
		p *Arrow2[A, E, H],
		S *Expr[Set[M]],
		n *Expr[Nat],
		N *Expr[Set[overlapTuple]],
		first, middlePresheaf, inclusionMap, projectionMap, objectwise, inMorphisms, decomposition, onComponents Fact,
	) {
		cat := site.PresheafCategory.Read(site.ModulePresheafSets.Read(first)).AsFact()
		components := b.Conjuncts(
			b.Unfolded(decomposition, OverlapDecompositionDef),
			"the components are tuples of degree n",
			"each tuple factors through one component")
		atTuples := b.Have(
			"over the object of each tuple of degree n the sequence of sections is left exact",
			Statement{
				Binders: "∀t:prod(num, num → prod(M, M)).",
				Hypotheses: []string{
					"t ∈ overlap_tuples(C, S, n)",
				},
				Conclusion: "injective_on(F'(«W»(t)).carrier, i(«W»(t))) ∧ " +
					"exact_at(F''(«W»(t)).zero, F'(«W»(t)).carrier, F(«W»(t)).carrier, i(«W»(t)), p(«W»(t)))",
			},
			Derive(func(c *Argument) {
				t := c.FixAs[overlapTuple]("t")
				c.Show(
					"the source of a tuple is an object",
					By(cat, c.Assume(), OverlapSourceObject.At(C, S, n, t), objectwise.At(c.TermAs[A]("«W»(t)"))))
			}))
		left := b.Conjuncts(
			GroupPremises(
				cat,
				inMorphisms,
				inclusionMap,
				projectionMap,
				objectwise,
				CechLeftExactDegree.At(R, C, FPrime, resPrime, F, res, FDoublePrime, resDoublePrime, i, p, S, n)),
			"the map of cochains is injective",
			"the composite kills every cochain")
		inclusion := b.TermAs[Fun[Fun[overlapTuple, D], Fun[overlapTuple, E]]]("«incl»")
		projection := b.TermAs[Fun[Fun[overlapTuple, E], Fun[overlapTuple, H]]]("«proj»")
		kernelCochains := b.TermAs[Set[Fun[overlapTuple, D]]]("«kernel cochains»")
		middle := b.TermAs[Set[Fun[overlapTuple, E]]]("«middle»")
		zero := b.TermAs[Fun[overlapTuple, H]]("«zero»")
		exact := b.Have(
			"the image of the kernel cochains is the kernel of the projection",
			"image(«incl», «kernel cochains») = group_kernel(«zero», «middle», «proj»)",
			Simp(Fwd(set_basic.Extension)),
			Derive(func(c *Argument) {
				β := c.FixAs[Fun[overlapTuple, E]]("β")
				im := set_basic.InImage.At(inclusion, kernelCochains, β)
				ker := group_homomorphism.GroupKernelDef.At(zero, middle, projection)
				c.Iff()
				c.Forward(
					"the image of a cochain of F' is a cochain of F that p kills",
					func(d *Argument, member Fact) {
						α, image := d.ObtainAs[Fun[overlapTuple, D]](
							"take the source cochain",
							"∃α:(prod(num, num → prod(M, M)) → D). α ∈ «kernel cochains» ∧ «incl»(α) = β",
							By(member, im))
						d.Show(
							"the composite is zero",
							BySets(
								image,
								left[1].At(α),
								ker,
								cat,
								inMorphisms,
								inclusionMap,
								CechMapTerms.At(R, C, FPrime, resPrime, F, res, S, i, n, α)))
					})
				c.Backward(
					"a cochain of F that p kills lifts value by value",
					func(d *Argument, member Fact) {
						in := d.Have(
							"β is a cochain of F that p kills",
							"β ∈ «middle» ∧ «proj»(β) = «zero»",
							BySets(member, ker))
						values := d.Have(
							"its value at each tuple of degree n has a preimage section of F'",
							Statement{
								Binders: "∀t:prod(num, num → prod(M, M)).",
								Hypotheses: []string{
									"t ∈ overlap_tuples(C, S, n)",
								},
								Conclusion: "∃s:D. s ∈ F'(«W»(t)).carrier ∧ i(«W»(t), s) = β(t)",
							},
							Derive(func(e *Argument) {
								t := e.FixAs[overlapTuple]("t")
								tuple := e.Assume()
								sequence := e.Conjuncts(
									GroupPremises(tuple, atTuples.At(t)),
									"i is injective over the tuple",
									"exactness over the tuple")
								killed := e.Have(
									"the value at t is a section of F that p kills",
									"β(t) ∈ F(«W»(t)).carrier ∧ p(«W»(t), β(t)) = F''(«W»(t)).zero",
									By(
										in,
										tuple,
										InSiteCechTerms.At(C, F, res, S, n, β),
										CechMapAtDegree.At(C, FDoublePrime, S, p, n, β, t)))
								e.Show(
									"exactness over the tuple's object gives the preimage",
									BySets(
										killed,
										e.Unfolded(sequence[1], module_homomorphism.ExactAtDef),
										group_homomorphism.GroupKernelDef,
										set_basic.InImage))
							}))
						d.Show(
							"the preimages are natural, so they form a cochain of F'",
							By(
								in,
								first,
								inMorphisms,
								inclusionMap,
								values,
								d.Have(
									"i is injective over every tuple of degree n",
									Statement{
										Binders: "∀t:prod(num, num → prod(M, M)).",
										Hypotheses: []string{
											"t ∈ overlap_tuples(C, S, n)",
										},
										Conclusion: "injective_on(F'(«W»(t)).carrier, i(«W»(t)))",
									},
									By(atTuples)),
								CechDegreeUniqueLift.At(R, C, FPrime, resPrime, F, res, S, i, n, β),
								im))
					})
			}))
		onto := b.Have(
			"the induced projection is onto in degree n",
			"image(«proj», «middle») = «last»",
			Simp(Fwd(set_basic.Extension)),
			Derive(func(c *Argument) {
				γ := c.FixAs[Fun[overlapTuple, H]]("γ")
				im := set_basic.InImage.At(projection, middle, γ)
				c.Iff()
				c.Forward(
					"the image consists of degree-n cochains",
					func(d *Argument, member Fact) {
						β, pre := d.ObtainAs[Fun[overlapTuple, E]](
							"choose the preimage",
							"∃β:(prod(num, num → prod(M, M)) → E). β ∈ «middle» ∧ «proj»(β) = γ",
							By(member, im))
						d.Show(
							"the projection preserves the cochain membership",
							By(
								Normalized,
								pre,
								cat,
								projectionMap,
								inMorphisms,
								CechMapTerms.At(R, C, F, res, FDoublePrime, resDoublePrime, S, p, n, β)))
					})
				c.Backward(
					"every component value is the image of a section",
					func(d *Argument, member Fact) {
						choices := d.Have(
							"each component section lifts",
							"∀t:prod(num, num → prod(M, M)). t ∈ N ⇒ (∃x:E. x ∈ F(«W»(t)).carrier ∧ p(«W»(t), x) = γ(t))",
							Derive(func(e *Argument) {
								t := e.FixAs[overlapTuple]("t")
								at := e.Assume()
								valid := e.Have(
									"the component is a degree-n tuple",
									"t ∈ overlap_tuples(C, S, n)",
									BySets(at, components[0]))
								onto := e.Have(
									"the projection is onto at the component source",
									"image(p(«W»(t)), F(«W»(t)).carrier) = F''(«W»(t)).carrier",
									By(at, onComponents.At(t)))
								section := e.Have(
									"the component value is a section of the quotient",
									"γ(t) ∈ F''(«W»(t)).carrier",
									By(valid, member, InSiteCechTerms.At(C, FDoublePrime, resDoublePrime, S, n, γ)))
								e.Show(
									"surjectivity supplies a section lifting the value",
									BySets(section, onto))
							}))
						d.Show(
							"the lifted component sections give a cochain lifting γ",
							By(
								member,
								middlePresheaf,
								projectionMap,
								inMorphisms,
								decomposition,
								choices,
								CechMapLiftComponents.At(R, C, F, res, FDoublePrime, resDoublePrime, S, p, n, N, γ),
								im))
					})
			}))
		b.Show(
			"the sequence of degree-n cochains is exact",
			By(
				left[0],
				onto,
				exact,
				module_homomorphism.ExactAtDef.At(zero, kernelCochains, middle, inclusion, projection)))
	}),
})}

// CechLeftExactDegree — over an injective, exact-in-the-middle sequence of
// presheaves of modules, the Čech cochains of one degree map injectively
// into the middle, and the composite of the two maps is zero: both are read
// at each tuple, over its source.
var CechLeftExactDegree = cechLeftExactDegreeThm{family.Add(registry.ProofEntry{
	Name: "CechLeftExactDegree",
	Key:  "prop_134f9666bf4d76b3",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A, M). " +
			"∀F':(A → module_ops(B, D)). " +
			"∀res':(M → D → D). " +
			"∀F:(A → module_ops(B, E)). " +
			"∀res:(M → E → E). " +
			"∀F'':(A → module_ops(B, H)). " +
			"∀res'':(M → H → H). " +
			"∀i:(A → D → E). " +
			"∀p:(A → E → H). " +
			"∀S:set(M). " +
			"∀n:num.",
		Hypotheses: []string{
			"category(C)",
			"S ⊆ C.morphisms",
			"site_sheaf_map(R, C, F', res', F, res, i)",
			"site_sheaf_map(R, C, F, res, F'', res'', p)",
			"∀W:A. " +
				"    W ∈ C.objects ⇒ " +
				"    injective_on(F'(W).carrier, i(W)) ∧ " +
				"    exact_at(F''(W).zero, F'(W).carrier, F(W).carrier, i(W), p(W))",
		},
		Conclusion: "injective_on(«kernel cochains», «incl») ∧ " +
			"(∀c:(prod(num, num → prod(M, M)) → D). " +
			"    c ∈ «kernel cochains» ⇒ «proj»(«incl»(c)) = site_cech_complex(R, C, F'', res'', S).zero)",
		Abbrev: Abbrev{
			{Name: "kernel cochains", Text: "site_cech_terms(C, F', res', S, n)"},
			{Name: "incl", Text: "site_cech_map(C, F, S, i)"},
			{Name: "proj", Text: "site_cech_map(C, F'', S, p)"},
		},
	}, func(
		b *Argument,
		R *Expr[RingOps[B]],
		C *Expr[CategoryOps[A, M]],
		FPrime *Arrow[A, ModuleOps[B, D]],
		resPrime *Arrow2[M, D, D],
		F *Arrow[A, ModuleOps[B, E]],
		res *Arrow2[M, E, E],
		FDoublePrime *Arrow[A, ModuleOps[B, H]],
		resDoublePrime *Arrow2[M, H, H],
		i *Arrow2[A, D, E],
		p *Arrow2[A, E, H],
		S *Expr[Set[M]],
		n *Expr[Nat],
		category, arrows, inclusion, projection, exact Fact,
	) {
		type MC = Fun[overlapTuple, E]
		type QC = Fun[overlapTuple, H]
		atTuples := b.Have(
			"over the source of a tuple of degree n the inclusion is injective and exact",
			Statement{
				Binders: "∀t:prod(num, num → prod(M, M)).",
				Hypotheses: []string{
					"t ∈ overlap_tuples(C, S, n)",
				},
				Conclusion: "injective_on(F'(overlap_source(C, t)).carrier, i(overlap_source(C, t))) ∧ " +
					"exact_at(F''(overlap_source(C, t)).zero, " +
					"    F'(overlap_source(C, t)).carrier, " +
					"    F(overlap_source(C, t)).carrier, " +
					"    i(overlap_source(C, t)), " +
					"    p(overlap_source(C, t)))",
			},
			Derive(func(c *Argument) {
				t := c.FixAs[overlapTuple]("t")
				in := c.Assume()
				c.Show(
					"the source of the tuple is an object",
					By(category, in, OverlapSourceObject.At(C, S, n, t), exact.At(c.TermAs[A]("overlap_source(C, t)"))))
			}))
		injective := b.Have(
			"the components are injective over the tuples, so the map of cochains is",
			"injective_on(«kernel cochains», «incl»)",
			By(atTuples, CechDegreeMapInjective.At(C, FPrime, resPrime, F, S, i, n)))
		composite := b.Have(
			"the composite kills every cochain",
			Statement{
				Binders: "∀c:(prod(num, num → prod(M, M)) → D).",
				Hypotheses: []string{
					"c ∈ «kernel cochains»",
				},
				Conclusion: "«proj»(«incl»(c)) = site_cech_complex(R, C, F'', res'', S).zero",
			},
			Derive(func(e *Argument) {
				c := e.FixAs[Fun[overlapTuple, D]]("c")
				in := e.Assume()
				img := e.TermAs[MC]("«incl»(c)")
				composed := e.TermAs[QC]("«proj»(«incl»(c))")
				degrees := e.Have(
					"both images are cochains of degree n",
					"«incl»(c) ∈ site_cech_terms(C, F, res, S, n) ∧ "+
						"«proj»(«incl»(c)) ∈ site_cech_terms(C, F'', res'', S, n)",
					By(
						category,
						arrows,
						inclusion,
						projection,
						in,
						CechMapTerms.At(R, C, FPrime, resPrime, F, res, S, i, n, c),
						CechMapTerms.At(R, C, F, res, FDoublePrime, resDoublePrime, S, p, n, img)))
				e.Show(
					"the composite is zero at every tuple",
					Funext(),
					Derive(func(f *Argument) {
						t := f.FixAs[overlapTuple]("t")
						f.Cases(f.Term("t ∈ overlap_tuples(C, S, n)"))
						f.When(
							"at a tuple of degree n the sequence is exact over its source",
							func(g *Argument, active Fact) {
								value := g.Have(
									"the value of c is a section of F'",
									"c(t) ∈ F'(overlap_source(C, t)).carrier",
									By(in, active, InSiteCechTerms.At(C, FPrime, resPrime, S, n, c)))
								middle := g.Unfolded(GroupPremises(active, atTuples.At(t)), module_homomorphism.ExactAtDef)
								killed := g.Have(
									"p kills the image of the value under i",
									"p(overlap_source(C, t), i(overlap_source(C, t), c(t))) = F''(overlap_source(C, t)).zero",
									By(
										value,
										middle,
										set_image.FunInImage.At(
											g.TermAs[Fun[D, E]]("i(overlap_source(C, t))"),
											g.TermAs[Set[D]]("F'(overlap_source(C, t)).carrier"),
											g.TermAs[D]("c(t)")),
										group_homomorphism.InKernel.At(
											g.TermAs[H]("F''(overlap_source(C, t)).zero"),
											g.TermAs[Set[E]]("F(overlap_source(C, t)).carrier"),
											g.TermAs[Fun[E, H]]("p(overlap_source(C, t))"),
											g.TermAs[E]("i(overlap_source(C, t), c(t))"))))
								g.Show(
									"both maps act on the value at t",
									By(
										active,
										killed,
										CechMapAtDegree.At(C, F, S, i, n, c, t),
										CechMapAtDegree.At(C, FDoublePrime, S, p, n, img, t)))
							})
						f.Otherwise(
							"off the tuples the composite is zero",
							func(g *Argument, off Fact) {
								g.Show(
									"a cochain of degree n is zero off its tuples",
									By(off, degrees, InSiteCechTerms.At(C, FDoublePrime, resDoublePrime, S, n, composed)))
							})
					}))
			}))
		b.Show(
			"both halves",
			By(injective, composite))
	}),
})}

// CechPresheafShortExactOnComponents — a sequence of presheaves of modules
// that is left exact over every object, and onto over the components of a
// decomposition of the tuples of each degree, gives a short exact sequence
// of Čech complexes.
var CechPresheafShortExactOnComponents = cechPresheafShortExactOnComponentsThm{family.Add(registry.ProofEntry{
	Name: "CechPresheafShortExactOnComponents", Key: "prop_b7fe61494611da21",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A, M). " +
			"∀F':(A → module_ops(B, D)). " +
			"∀res':(M → D → D). " +
			"∀F:(A → module_ops(B, E)). " +
			"∀res:(M → E → E). " +
			"∀F'':(A → module_ops(B, H)). " +
			"∀res'':(M → H → H). " +
			"∀i:(A → D → E). " +
			"∀p:(A → E → H). " +
			"∀S:set(M).",
		Hypotheses: []string{
			"module_site_presheaf(R, C, F', res')",
			"module_site_presheaf(R, C, F, res)",
			"module_site_presheaf(R, C, F'', res'')",
			"site_sheaf_map(R, C, F', res', F, res, i)",
			"site_sheaf_map(R, C, F, res, F'', res'', p)",
			"∀W:A. " +
				"    W ∈ C.objects ⇒ " +
				"    injective_on(F'(W).carrier, i(W)) ∧ " +
				"    exact_at(F''(W).zero, F'(W).carrier, F(W).carrier, i(W), p(W))",
			"S ⊆ C.morphisms",
			"∀n:num. ∃N:set(prod(num,num→prod(M,M))). " +
				"    overlap_decomposition(C,S,n,N) ∧ " +
				"    (∀t:prod(num,num→prod(M,M)). " +
				"        t∈N ⇒ " +
				"        image(p(overlap_source(C,t)),F(overlap_source(C,t)).carrier)=F''( " +
				"            overlap_source(C,t)).carrier)",
		},
		Conclusion: "short_exact_cochain_complexes(R, " +
			"    site_cech_complex(R, C, F', res', S), " +
			"    site_cech_complex(R, C, F, res, S), " +
			"    site_cech_complex(R, C, F'', res'', S), " +
			"    λn:num. site_cech_map(C, F, S, i), " +
			"    λn:num. site_cech_map(C, F'', S, p))",
		Abbrev: Abbrev{
			{Name: "kernel complex", Text: "site_cech_complex(R, C, F', res', S)"},
			{Name: "middle", Text: "site_cech_complex(R, C, F, res, S)"},
			{Name: "last", Text: "site_cech_complex(R, C, F'', res'', S)"},
			{Name: "incl", Text: "λn:num. site_cech_map(C, F, S, i)"},
			{Name: "proj", Text: "λn:num. site_cech_map(C, F'', S, p)"},
		},
	}, func(
		b *Argument,
		R *Expr[RingOps[B]],
		C *Expr[CategoryOps[A, M]],
		FPrime *Arrow[A, ModuleOps[B, D]],
		resPrime *Arrow2[M, D, D],
		F *Arrow[A, ModuleOps[B, E]],
		res *Arrow2[M, E, E],
		FDoublePrime *Arrow[A, ModuleOps[B, H]],
		resDoublePrime *Arrow2[M, H, H],
		i *Arrow2[A, D, E],
		p *Arrow2[A, E, H],
		S *Expr[Set[M]],
		given Fact,
	) {
		hypotheses := b.Conjuncts(
			given,
			"the first presheaf",
			"the middle presheaf",
			"the last presheaf",
			"the inclusion",
			"the projection",
			"objectwise short exactness",
			"the family of arrows",
			"decompositions")
		firstPresheaf, middlePresheaf, lastPresheaf, inclusion, projection, objectwiseShortExactness, familyArrows, decompositions :=
			hypotheses[0],
			hypotheses[1],
			hypotheses[2],
			hypotheses[3],
			hypotheses[4],
			hypotheses[5],
			hypotheses[6],
			hypotheses[7]
		left := b.Have(
			"the first Čech complex",
			"cochain_complex(R, «kernel complex»)",
			By(firstPresheaf, familyArrows, SiteCechComplex.At(R, C, FPrime, resPrime, S)))
		mid := b.Have(
			"the middle Čech complex",
			"cochain_complex(R, «middle»)",
			By(middlePresheaf, familyArrows, SiteCechComplex.At(R, C, F, res, S)))
		right := b.Have(
			"the last Čech complex",
			"cochain_complex(R, «last»)",
			By(lastPresheaf, familyArrows, SiteCechComplex.At(R, C, FDoublePrime, resDoublePrime, S)))
		incl := b.Have(
			"the inclusion is a cochain map",
			"cochain_map(R, «kernel complex», «middle», «incl»)",
			By(
				firstPresheaf,
				middlePresheaf,
				inclusion,
				familyArrows,
				CechCochainMap.At(R, C, FPrime, resPrime, F, res, S, i)))
		proj := b.Have(
			"the projection is a cochain map",
			"cochain_map(R, «middle», «last», «proj»)",
			By(
				middlePresheaf,
				lastPresheaf,
				projection,
				familyArrows,
				CechCochainMap.At(R, C, F, res, FDoublePrime, resDoublePrime, S, p)))
		inDegree := func(c *Argument) {
			n := c.FixAs[Nat]("n")
			N, decomposition := c.ObtainAs[Set[overlapTuple]](
				"choose the degree-n overlap components",
				"∃N:set(prod(num,num→prod(M,M))). "+
					"    overlap_decomposition(C,S,n,N) ∧ "+
					"    (∀t:prod(num,num→prod(M,M)). "+
					"        t∈N ⇒ "+
					"        image(p(overlap_source(C,t)),F(overlap_source(C,t)).carrier)=F''( "+
					"            overlap_source(C,t)).carrier)",
				By(decompositions.At(n)))
			data := c.Conjuncts(
				decomposition,
				"the chosen overlap decomposition",
				"the projection is onto on the chosen components")
			c.Show(
				"use exactness of the sequence of cochains on the components",
				By(
					firstPresheaf,
					middlePresheaf,
					inclusion,
					projection,
					objectwiseShortExactness,
					familyArrows,
					data[0],
					data[1],
					cechExactDegreeOnComponents.At(
						R, C, FPrime, resPrime, F, res, FDoublePrime, resDoublePrime, i, p, S, n, N)))
		}
		exact := b.Have(
			"the sequence is short exact in each degree",
			"exact_complexes(«kernel complex», «middle», «last», «incl», «proj»)",
			Simp(Fwd(chain_complex.ExactComplexesDef)),
			SplitConjAll(
				Case(
					"injectivity in every degree",
					Derive(inDegree)),
				Case(
					"middle exactness in every degree",
					Derive(inDegree)),
				Case(
					"surjectivity in every degree",
					Derive(inDegree)),
			))
		b.Show(
			"the three complexes and maps form a short exact sequence",
			Simp(Fwd(cohomology_long_exact.ShortExactCochainComplexes)),
			By(left, mid, right, incl, proj, exact))
	}),
})}

// CechSheafShortExactOnComponents — a short exact sequence of sheaves of
// modules whose projection is onto at the components of a decomposition of
// the tuples of each degree of a family of morphisms S gives a short exact
// sequence of Čech complexes on S: the sheaves' sections are left exact over
// every object, which is all CechPresheafShortExactOnComponents asks besides
// the components.
var CechSheafShortExactOnComponents = cechSheafShortExactOnComponentsThm{family.Add(registry.ProofEntry{
	Name: "CechSheafShortExactOnComponents",
	Key:  "prop_7a5046fa0b14a196",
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
			"∀p:(A → E → H). " +
			"∀S:set(M).",
		Hypotheses: []string{
			"site_short_exact(R, C, J, F', res', F, res, F'', res'', i, p)",
			"S ⊆ C.morphisms",
			"∀n:num. ∃N:set(prod(num, num → prod(M, M))). " +
				"    overlap_decomposition(C, S, n, N) ∧ " +
				"    (∀t:prod(num, num → prod(M, M)). " +
				"        t ∈ N ⇒ " +
				"        image(p(overlap_source(C, t)), F(overlap_source(C, t)).carrier) = " +
				"        F''(overlap_source(C, t)).carrier)",
		},
		Conclusion: "short_exact_cochain_complexes(R, " +
			"    site_cech_complex(R, C, F', res', S), " +
			"    site_cech_complex(R, C, F, res, S), " +
			"    site_cech_complex(R, C, F'', res'', S), " +
			"    λn:num. site_cech_map(C, F, S, i), " +
			"    λn:num. site_cech_map(C, F'', S, p))",
	}, func(
		b *Argument,
		R *Expr[RingOps[B]],
		C *Expr[CategoryOps[A, M]],
		J *Arrow2[A, Set[M], Bool],
		FPrime *Arrow[A, ModuleOps[B, D]],
		resPrime *Arrow2[M, D, D],
		F *Arrow[A, ModuleOps[B, E]],
		res *Arrow2[M, E, E],
		FDoublePrime *Arrow[A, ModuleOps[B, H]],
		resDoublePrime *Arrow2[M, H, H],
		i *Arrow2[A, D, E],
		p *Arrow2[A, E, H],
		S *Expr[Set[M]],
		short, arrows, onto Fact,
	) {
		parts := b.Conjuncts(
			b.Unfolded(short, site.SiteShortExactDef),
			"first sheaf",
			"middle sheaf",
			"last sheaf",
			"inclusion",
			"projection",
			"sectionwise left exactness",
			"local surjectivity")
		b.Show(
			"only the component sections must lift for the Čech row",
			By(
				site.ModuleSheafPresheaf.Read(parts[0]),
				site.ModuleSheafPresheaf.Read(parts[1]),
				site.ModuleSheafPresheaf.Read(parts[2]),
				parts[3],
				parts[4],
				parts[5],
				arrows,
				onto,
				CechPresheafShortExactOnComponents.At(
					R, C, FPrime, resPrime, F, res, FDoublePrime, resDoublePrime, i, p, S)))
	}),
})}

// CechPresheafShortExact — a sequence of presheaves of modules that is
// short exact over every object gives a short exact sequence of Čech
// complexes on a family of arrows whose tuples have decompositions in every
// degree.
var CechPresheafShortExact = cechPresheafShortExactThm{family.Add(registry.ProofEntry{
	Name: "CechPresheafShortExact",
	Key:  "prop_7e1e1cd2d08e615f",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A, M). " +
			"∀F':(A → module_ops(B, D)). " +
			"∀res':(M → D → D). " +
			"∀F:(A → module_ops(B, E)). " +
			"∀res:(M → E → E). " +
			"∀F'':(A → module_ops(B, H)). " +
			"∀res'':(M → H → H). " +
			"∀i:(A → D → E). " +
			"∀p:(A → E → H). " +
			"∀S:set(M).",
		Hypotheses: []string{
			"module_site_presheaf(R, C, F', res')",
			"module_site_presheaf(R, C, F, res)",
			"module_site_presheaf(R, C, F'', res'')",
			"site_sheaf_map(R, C, F', res', F, res, i)",
			"site_sheaf_map(R, C, F, res, F'', res'', p)",
			"∀W:A. W ∈ C.objects ⇒ short_exact_modules(R, F'(W), F(W), F''(W), i(W), p(W))",
			"S ⊆ C.morphisms",
			"∀n:num. ∃N:set(prod(num, num → prod(M, M))). overlap_decomposition(C, S, n, N)",
		},
		Conclusion: "short_exact_cochain_complexes(R, " +
			"    site_cech_complex(R, C, F', res', S), " +
			"    site_cech_complex(R, C, F, res, S), " +
			"    site_cech_complex(R, C, F'', res'', S), " +
			"    λn:num. site_cech_map(C, F, S, i), " +
			"    λn:num. site_cech_map(C, F'', S, p))",
	}, func(
		b *Argument,
		R *Expr[RingOps[B]],
		C *Expr[CategoryOps[A, M]],
		FPrime *Arrow[A, ModuleOps[B, D]],
		resPrime *Arrow2[M, D, D],
		F *Arrow[A, ModuleOps[B, E]],
		res *Arrow2[M, E, E],
		FDoublePrime *Arrow[A, ModuleOps[B, H]],
		resDoublePrime *Arrow2[M, H, H],
		i *Arrow2[A, D, E],
		p *Arrow2[A, E, H],
		S *Expr[Set[M]],
		first, middle, last, inclusion, projection, objectwise, inMorphisms, decompositions Fact,
	) {
		category := site.PresheafCategory.Read(site.ModulePresheafSets.Read(first)).AsFact()
		exactness := b.Have(
			"over every object the sequence of sections is short exact",
			Statement{
				Binders:    "∀W:A.",
				Hypotheses: []string{"W ∈ C.objects"},
				Conclusion: "injective_on(F'(W).carrier, i(W)) ∧ " +
					"exact_at(F''(W).zero, F'(W).carrier, F(W).carrier, i(W), p(W)) ∧ " +
					"image(p(W), F(W).carrier) = F''(W).carrier",
			},
			Derive(func(c *Argument) {
				W := c.FixAs[A]("W")
				c.Show(
					"read the short exact sequence of sections over W",
					By(
						c.Assume(),
						objectwise.At(W),
						module_homomorphism.ShortExactModules.At(
							R,
							FPrime.Apply(W),
							F.Apply(W),
							FDoublePrime.Apply(W),
							c.TermAs[Fun[D, E]]("i(W)"),
							c.TermAs[Fun[E, H]]("p(W)"))))
			}))
		components := b.Have(
			"in each degree the projection is onto over the components of a decomposition",
			"∀n:num. ∃N:set(prod(num, num → prod(M, M))). "+
				"    overlap_decomposition(C, S, n, N) ∧ "+
				"    (∀t:prod(num, num → prod(M, M)). "+
				"        t ∈ N ⇒ "+
				"        image(p(overlap_source(C, t)), F(overlap_source(C, t)).carrier) = "+
				"        F''(overlap_source(C, t)).carrier)",
			Derive(func(c *Argument) {
				n := c.FixAs[Nat]("n")
				N, decomposition := c.ObtainAs[Set[overlapTuple]](
					"choose a decomposition in degree n",
					"∃N:set(prod(num, num → prod(M, M))). overlap_decomposition(C, S, n, N)",
					By(decompositions.At(n)))
				c.Take(N)
				c.Show(
					"a component is a tuple, which lives over an object",
					SplitConjAll(
						Case(
							"the chosen family is a decomposition",
							By(decomposition)),
						Case(
							"over each component the projection is onto",
							Derive(func(d *Argument) {
								t := d.FixAs[overlapTuple]("t")
								component := d.Assume()
								tuple := d.Have(
									"the component is a tuple of degree n",
									"t ∈ overlap_tuples(C, S, n)",
									BySets(component, d.Unfolded(decomposition, OverlapDecompositionDef)))
								d.Show(
									"the sequence of sections over its object is short exact",
									By(
										category,
										tuple,
										OverlapSourceObject.At(C, S, n, t),
										exactness.At(d.TermAs[A]("overlap_source(C, t)"))))
							}))))
			}))
		b.Show(
			"the Čech complexes are a short exact sequence",
			By(
				first,
				middle,
				last,
				inclusion,
				projection,
				inMorphisms,
				components,
				b.Have(
					"over every object the sequence of sections is left exact",
					Statement{
						Binders:    "∀W:A.",
						Hypotheses: []string{"W ∈ C.objects"},
						Conclusion: "injective_on(F'(W).carrier, i(W)) ∧ " +
							"exact_at(F''(W).zero, F'(W).carrier, F(W).carrier, i(W), p(W))",
					},
					By(exactness)),
				At(
					CechPresheafShortExactOnComponents,
					R,
					C,
					FPrime,
					resPrime,
					F,
					res,
					FDoublePrime,
					resDoublePrime,
					i,
					p,
					S)))
	}),
	Reading: "Injectivity and exactness in the middle read no decomposition: they are read at each " +
		"tuple, over its object, where the sequence of sections is exact, and the lifts of a kernel " +
		"cochain are natural because i is injective. Only surjectivity reads the decompositions: a " +
		"cochain of F'' lifts at the components, where the projection is onto, and extends by naturality.",
})}
