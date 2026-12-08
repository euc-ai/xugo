package cech_complex

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/function_module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/submodule"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/category/site/site"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// InSiteCechTerms — a function on the tuples is a cochain of degree n
// exactly when it takes a section over the object of every tuple of degree
// n, is zero off those tuples, and commutes with pulling a tuple back.
var InSiteCechTerms = inSiteCechTermsThm{family.Add(registry.ProofEntry{
	Name: "InSiteCechTerms",
	Key:  "prop_f7f59f560a34bad",
	Build: family.Theorem(Statement{
		Binders: "∀C:category_ops(A, M). " +
			"∀F:(A → module_ops(B, D)). " +
			"∀res:(M → D → D). " +
			"∀S:set(M). " +
			"∀n:num. " +
			"∀α:(prod(num, num → prod(M, M)) → D).",
		Conclusion: "(α ∈ site_cech_terms(C, F, res, S, n)) ⇔ " +
			"(∀t:prod(num, num → prod(M, M)). t ∈ overlap_tuples(C, S, n) ⇒ α(t) ∈ «factor»(t).carrier) ∧ " +
			"(∀t:prod(num, num → prod(M, M)). t ∉ overlap_tuples(C, S, n) ⇒ α(t) = «factor»(t).zero) ∧ " +
			"(∀t:prod(num, num → prod(M, M)). ∀h:M. " +
			"    t ∈ overlap_tuples(C, S, n) ∧ h ∈ C.morphisms ∧ C.target(h) = overlap_source(C, t) ⇒ " +
			"    α(overlap_pull(C, t, h)) = res(h, α(t)))",
		Abbrev: Abbrev{
			{Name: "factor", Text: "λt:prod(num, num → prod(M, M)). F(overlap_source(C, t))"},
		},
	}, func(b *Argument) {
		b.Show(
			"unfold cochain membership and normalization",
			Simp(
				Fwd(SiteCechTermsDef),
				Fwd(set_basic.SetMemberDef.Inst[Fun[overlapTuple, D]]()),
				Fwd(set_basic.SetComprehensionDef.Inst[Fun[overlapTuple, D]]()),
				Fwd(set_basic.ComprehensionSpecDef.Inst[Fun[overlapTuple, D]]()),
				Fwd(indexed_functions.IndexedFunctionsDef)),
			BySets())
	}),
})}

// CechDegreeSubmodule — the cochains of one degree are a submodule of the
// product of the section modules over all tuples: they hold the zero family
// and are closed under sums and scalar multiples, coordinatewise.
var CechDegreeSubmodule = cechDegreeSubmoduleThm{family.Add(registry.ProofEntry{
	Name: "CechDegreeSubmodule",
	Key:  "prop_68e7cf424b61ca31",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A, M). " +
			"∀F:(A → module_ops(B, D)). " +
			"∀res:(M → D → D). " +
			"∀S:set(M). " +
			"∀n:num.",
		Hypotheses: []string{"module_site_presheaf(R, C, F, res)", "S ⊆ C.morphisms"},
		Conclusion: "submodule(R, «ambient», «terms»)",
		Abbrev: Abbrev{
			{Name: "all", Text: "{t:prod(num, num → prod(M, M)) | t ∈ overlap_tuples(C, S, fst(t))}"},
			{Name: "factor", Text: "λt:prod(num, num → prod(M, M)). F(overlap_source(C, t))"},
			{Name: "ambient", Text: "indexed_product_module(«all», «factor»)"},
			{Name: "terms", Text: "site_cech_terms(C, F, res, S, n)"},
			{Name: "cochain", Text: "λα:(prod(num, num → prod(M, M)) → D). " +
				"    (∀t:prod(num, num → prod(M, M)). " +
				"        t ∈ overlap_tuples(C, S, n) ⇒ α(t) ∈ «factor»(t).carrier) ∧ " +
				"    (∀t:prod(num, num → prod(M, M)). t ∉ overlap_tuples(C, S, n) ⇒ α(t) = «factor»(t).zero) ∧ " +
				"    (∀t:prod(num, num → prod(M, M)). ∀h:M. " +
				"        t ∈ overlap_tuples(C, S, n) ∧ h ∈ C.morphisms ∧ C.target(h) = overlap_source(C, t) ⇒ " +
				"        α(overlap_pull(C, t, h)) = res(h, α(t)))"},
		},
	}, func(
		b *Argument,
		R *Expr[RingOps[B]],
		C *Expr[CategoryOps[A, M]],
		F *Arrow[A, ModuleOps[B, D]],
		res *Arrow2[M, D, D],
		S *Expr[Set[M]],
		n *Expr[Nat],
		presheaf, members Fact,
	) {
		ambient := b.TermAs[ModuleOps[B, Fun[overlapTuple, D]]]("«ambient»")
		terms := b.TermAs[Set[Fun[overlapTuple, D]]]("«terms»")
		carriers := site.ModulePresheafSets.Read(presheaf).AsFact()
		modules := site.ModulePresheafModule.Read(presheaf).AsFact()
		linear := site.ModulePresheafLinear.Read(presheaf).AsFact()
		cat := b.Have(
			"the base is a category",
			"category(C)",
			By(carriers, site.SitePresheafDef.At(C, b.TermAs[Fun2[A, D, Bool]]("λU:A. F(U).carrier"), res)))
		mod := b.Have(
			"the product is a module",
			"module_on(R, «ambient»)",
			By(presheaf, SiteCechAmbientModule.At(R, C, F, res, S)))
		subset := b.Have(
			"every tuple of degree n is an index of the product",
			"∀t:prod(num, num → prod(M, M)). t ∈ overlap_tuples(C, S, n) ⇒ t ∈ «all»",
			Derive(func(c *Argument) {
				c.FixAs[overlapTuple]("t")
				member := c.Assume()
				degree := c.Have(
					"the tuple records its degree",
					"fst(t) = n",
					BySets(member, OverlapTuplesDef.At(C, S, n)))
				c.Show(
					"the product reads each tuple at its recorded degree",
					BySets(member, degree, pairs.Fst))
			}))
		section := func(c *Argument, t *Expr[overlapTuple], valid Fact) Fact {
			obj := c.Have(
				"the tuple lies over an object",
				"overlap_source(C, t) ∈ C.objects",
				By(cat, valid, OverlapSourceObject.At(C, S, n, t)))
			return c.Have(
				"the sections at the tuple form a module",
				"module_on(R, «factor»(t))",
				By(obj, modules.At(c.TermAs[A]("overlap_source(C, t)"))))
		}
		otherDegree := func(c *Argument, t *Expr[overlapTuple], inAmbient Fact) Fact {
			tuple := c.Have(
				"the tuple has its recorded degree",
				"t ∈ overlap_tuples(C, S, fst(t))",
				BySets(inAmbient))
			obj := c.Have(
				"the tuple lies over an object",
				"overlap_source(C, t) ∈ C.objects",
				By(cat, tuple, OverlapSourceObject.At(C, S, c.TermAs[Nat]("fst(t)"), t)))
			return c.Have(
				"the sections at the tuple form a module",
				"module_on(R, «factor»(t))",
				By(obj, modules.At(c.TermAs[A]("overlap_source(C, t)"))))
		}
		restrict := func(c *Argument, t *Expr[overlapTuple], h *Expr[M], valid Fact) Fact {
			return c.Have(
				"restriction at this tuple is linear",
				"module_homomorphism(R, «factor»(t), F(C.source(h)), res(h))",
				By(Normalized, valid, linear.At(h)))
		}
		inside := b.Have(
			"every cochain lies in the product",
			"«terms» ⊆ «ambient».carrier",
			Simp(Fwd(set_basic.SubsetDef)),
			Derive(func(c *Argument) {
				α := c.FixAs[Fun[overlapTuple, D]]("α")
				parts := c.Conjuncts(
					c.Have(
						"α is a cochain",
						"«cochain»(α)",
						By(c.Assume(), InSiteCechTerms.At(C, F, res, S, n, α))),
					"α has a section over each tuple of degree n",
					"α is zero off them",
					"α commutes with pulling back")
				αValues, αZeros := parts[0], parts[1]
				values := c.Have(
					"α has a section over every index of the product",
					"∀t:prod(num, num → prod(M, M)). t ∈ «all» ⇒ α(t) ∈ «factor»(t).carrier",
					Derive(func(d *Argument) {
						t := d.FixAs[overlapTuple]("t")
						active := d.Assume()
						d.Cases(d.Term("t ∈ overlap_tuples(C, S, n)"))
						d.When(
							"the tuple has degree n",
							func(e *Argument, inDegree Fact) {
								e.Show(
									"the value is a section",
									By(inDegree, αValues.At(t)))
							})
						d.Otherwise(
							"the tuple has another degree",
							func(e *Argument, offDegree Fact) {
								local := otherDegree(e, t, active)
								e.Show(
									"the value is the zero section",
									By(Normalized, offDegree, αZeros.At(t), group.OneIn.Read(module.AddGroupOn.Read(local))))
							})
					}))
				zeros := c.Have(
					"α is zero off the indices of the product",
					"∀t:prod(num, num → prod(M, M)). t ∉ «all» ⇒ α(t) = «factor»(t).zero",
					Derive(func(d *Argument) {
						t := d.FixAs[overlapTuple]("t")
						d.Show(
							"a tuple off the product is off degree n",
							By(d.Assume(), subset.At(t), αZeros.At(t)))
					}))
				indexed := indexed_functions.IndexedFunctionsDef.At(c.TermAs[Set[overlapTuple]]("«all»"),
					c.TermAs[Fun[overlapTuple, D]]("λt:prod(num, num → prod(M, M)). «factor»(t).zero"),
					c.TermAs[Fun2[overlapTuple, D, Bool]]("λt:prod(num, num → prod(M, M)). «factor»(t).carrier"))
				c.Show(
					"α is a normalized family of sections over the product's indices",
					BySets(indexed, values, zeros))
			}))
		zero := b.Have(
			"the zero family is a cochain",
			"«ambient».zero ∈ «terms»",
			Derive(func(c *Argument) {
				z := c.TermAs[Fun[overlapTuple, D]]("«ambient».zero")
				formula := c.Have(
					"the zero family takes each factor's zero",
					"∀t:prod(num, num → prod(M, M)). «ambient».zero(t) = «factor»(t).zero",
					Simp(Fwd(function_module.IndexedProductModuleDef), Fwd(module_record.ModZeroDef)),
					Basic())
				values := c.Have(
					"the zero section lies in each factor of degree n",
					Statement{
						Binders:    "∀t:prod(num, num → prod(M, M)).",
						Hypotheses: []string{"t ∈ overlap_tuples(C, S, n)"},
						Conclusion: "«ambient».zero(t) ∈ «factor»(t).carrier",
					},
					Derive(func(d *Argument) {
						t := d.FixAs[overlapTuple]("t")
						local := section(d, t, d.Assume())
						d.Show(
							"the factor contains its zero",
							By(formula.At(t), group.OneIn.Read(module.AddGroupOn.Read(local))))
					}))
				natural := c.Have(
					"restrictions preserve the zero family",
					Statement{
						Binders: "∀t:prod(num, num → prod(M, M)). ∀h:M.",
						Hypotheses: []string{
							"t ∈ overlap_tuples(C, S, n)",
							"h ∈ C.morphisms",
							"C.target(h) = overlap_source(C, t)",
						},
						Conclusion: "«ambient».zero(overlap_pull(C, t, h)) = res(h, «ambient».zero(t))",
					},
					Derive(func(d *Argument) {
						t, h := d.FixAs[overlapTuple]("t"), d.FixAs[M]("h")
						valid := d.Assume()
						pull := d.TermAs[overlapTuple]("overlap_pull(C, t, h)")
						d.Show(
							"the restriction preserves zero",
							By(
								members,
								valid,
								cat,
								formula.At(t),
								formula.At(pull),
								module_homomorphism.HomZero.Read(restrict(d, t, h, valid)),
								OverlapPullTuple.At(C, S, n, t, h)))
					}))
				c.Show(
					"the zero family satisfies the cochain conditions",
					By(values, natural, formula, InSiteCechTerms.At(C, F, res, S, n, z)))
			}))
		sums := b.Have(
			"the cochains are closed under addition",
			"∀α β:(prod(num, num → prod(M, M)) → D). α ∈ «terms» ∧ β ∈ «terms» ⇒ «ambient».add(α, β) ∈ «terms»",
			Derive(func(c *Argument) {
				α := c.FixAs[Fun[overlapTuple, D]]("α")
				β := c.FixAs[Fun[overlapTuple, D]]("β")
				both := c.Assume()
				first := c.Conjuncts(
					c.Have(
						"α is a cochain",
						"«cochain»(α)",
						By(both, InSiteCechTerms.At(C, F, res, S, n, α))),
					"α has a section over each tuple of degree n",
					"α is zero off them",
					"α commutes with pulling back")
				second := c.Conjuncts(
					c.Have(
						"β is a cochain",
						"«cochain»(β)",
						By(both, InSiteCechTerms.At(C, F, res, S, n, β))),
					"β has a section over each tuple of degree n",
					"β is zero off them",
					"β commutes with pulling back")
				αValues, αZeros, αNatural := first[0], first[1], first[2]
				βValues, βZeros, βNatural := second[0], second[1], second[2]
				σ, σDef := c.LetAs[Fun[overlapTuple, D]]("σ", "«ambient».add(α, β)")
				formula := c.Have(
					"the sum is taken coordinatewise on the tuples of degree n",
					"∀t:prod(num, num → prod(M, M)). t ∈ overlap_tuples(C, S, n) ⇒ σ(t) = «factor»(t).add(α(t), β(t))",
					σDef.Rw(),
					Simp(Fwd(function_module.IndexedProductModuleDef), Fwd(module_record.ModAddDef)),
					By(subset))
				values := c.Have(
					"the sum has a section over each tuple of degree n",
					"∀t:prod(num, num → prod(M, M)). t ∈ overlap_tuples(C, S, n) ⇒ σ(t) ∈ «factor»(t).carrier",
					Derive(func(d *Argument) {
						t := d.FixAs[overlapTuple]("t")
						active := d.Assume()
						local := section(d, t, active)
						d.Show(
							"the factor is closed under addition",
							By(
								active,
								formula.At(t),
								αValues.At(t),
								βValues.At(t),
								group.MulIn.Read(module.AddGroupOn.Read(local)).AsFact().At(
									d.TermAs[D]("α(t)"), d.TermAs[D]("β(t)"))))
					}))
				zeros := c.Have(
					"the sum is zero off the tuples of degree n",
					"∀t:prod(num, num → prod(M, M)). t ∉ overlap_tuples(C, S, n) ⇒ σ(t) = «factor»(t).zero",
					Derive(func(d *Argument) {
						t := d.FixAs[overlapTuple]("t")
						inactive := d.Assume()
						d.Cases(d.Term("t ∈ «all»"))
						d.When(
							"the tuple has another degree",
							func(e *Argument, inAmbient Fact) {
								local := otherDegree(e, t, inAmbient)
								e.Show(
									"the sum of two zero sections is zero",
									σDef.Rw(),
									Simp(Fwd(function_module.IndexedProductModuleDef), Fwd(module_record.ModAddDef)),
									By(
										Normalized,
										inactive,
										inAmbient,
										αZeros.At(t),
										βZeros.At(t),
										group.OneIn.Read(module.AddGroupOn.Read(local)),
										group.LeftIdentityOn.Read(module.AddGroupOn.Read(local)).AsFact().At(
											e.TermAs[D]("«factor»(t).zero"))))
							})
						d.Otherwise(
							"the tuple is no index of the product",
							func(e *Argument, off Fact) {
								e.Show(
									"the product takes the prescribed zero there",
									σDef.Rw(),
									Simp(Fwd(function_module.IndexedProductModuleDef), Fwd(module_record.ModAddDef)),
									By(off))
							})
					}))
				natural := c.Have(
					"the sum commutes with pulling back",
					Statement{
						Binders: "∀t:prod(num, num → prod(M, M)). ∀h:M.",
						Hypotheses: []string{
							"t ∈ overlap_tuples(C, S, n)",
							"h ∈ C.morphisms",
							"C.target(h) = overlap_source(C, t)",
						},
						Conclusion: "σ(overlap_pull(C, t, h)) = res(h, σ(t))",
					},
					Derive(func(d *Argument) {
						t, h := d.FixAs[overlapTuple]("t"), d.FixAs[M]("h")
						valid := d.Assume()
						pull := d.TermAs[overlapTuple]("overlap_pull(C, t, h)")
						pulled := d.Have(
							"the pulled tuple has degree n and lies over the source of h",
							"overlap_pull(C, t, h) ∈ overlap_tuples(C, S, n) ∧ "+
								"overlap_source(C, overlap_pull(C, t, h)) = C.source(h)",
							By(members, cat, valid, OverlapPullTuple.At(C, S, n, t, h)))
						d.Show(
							"restriction is additive",
							By(
								valid,
								pulled,
								formula.At(t),
								formula.At(pull),
								αValues.At(t),
								βValues.At(t),
								αNatural.At(t, h),
								βNatural.At(t, h),
								module_homomorphism.HomAdd.Read(restrict(d, t, h, valid)).AsFact().At(
									d.TermAs[D]("α(t)"), d.TermAs[D]("β(t)"))))
					}))
				c.Show(
					"the sum is a cochain",
					By(values, zeros, natural, InSiteCechTerms.At(C, F, res, S, n, σ)))
			}))
		scales := b.Have(
			"the cochains are closed under scalar multiplication",
			Statement{
				Binders: "∀r:B. ∀α:(prod(num, num → prod(M, M)) → D).",
				Hypotheses: []string{
					"r ∈ R.carrier",
					"α ∈ «terms»",
				},
				Conclusion: "«ambient».smul(r, α) ∈ «terms»",
			},
			Derive(func(c *Argument) {
				r := c.FixAs[B]("r")
				α := c.FixAs[Fun[overlapTuple, D]]("α")
				given := c.Assume()
				parts := c.Conjuncts(
					c.Have(
						"α is a cochain",
						"«cochain»(α)",
						By(given, InSiteCechTerms.At(C, F, res, S, n, α))),
					"α has a section over each tuple of degree n",
					"α is zero off them",
					"α commutes with pulling back")
				αValues, αZeros, αNatural := parts[0], parts[1], parts[2]
				μ, μDef := c.LetAs[Fun[overlapTuple, D]]("μ", "«ambient».smul(r, α)")
				formula := c.Have(
					"the multiple is taken coordinatewise on the tuples of degree n",
					"∀t:prod(num, num → prod(M, M)). t ∈ overlap_tuples(C, S, n) ⇒ μ(t) = «factor»(t).smul(r, α(t))",
					μDef.Rw(),
					Simp(Fwd(function_module.IndexedProductModuleDef), Fwd(module_record.ModSmulDef)),
					By(subset))
				values := c.Have(
					"the multiple has a section over each tuple of degree n",
					"∀t:prod(num, num → prod(M, M)). t ∈ overlap_tuples(C, S, n) ⇒ μ(t) ∈ «factor»(t).carrier",
					Derive(func(d *Argument) {
						t := d.FixAs[overlapTuple]("t")
						active := d.Assume()
						local := section(d, t, active)
						d.Show(
							"the factor is closed under scaling",
							By(
								given,
								active,
								formula.At(t),
								αValues.At(t),
								module.SmulIn.Read(local).AsFact().At(r, d.TermAs[D]("α(t)"))))
					}))
				zeros := c.Have(
					"the multiple is zero off the tuples of degree n",
					"∀t:prod(num, num → prod(M, M)). t ∉ overlap_tuples(C, S, n) ⇒ μ(t) = «factor»(t).zero",
					Derive(func(d *Argument) {
						t := d.FixAs[overlapTuple]("t")
						inactive := d.Assume()
						d.Cases(d.Term("t ∈ «all»"))
						d.When(
							"the tuple has another degree",
							func(e *Argument, inAmbient Fact) {
								local := otherDegree(e, t, inAmbient)
								e.Show(
									"a multiple of zero is zero",
									μDef.Rw(),
									Simp(Fwd(function_module.IndexedProductModuleDef), Fwd(module_record.ModSmulDef)),
									By(
										Normalized,
										given,
										inactive,
										inAmbient,
										αZeros.At(t),
										module.SmulZero.Read(local).AsFact().At(r)))
							})
						d.Otherwise(
							"the tuple is no index of the product",
							func(e *Argument, off Fact) {
								e.Show(
									"the product takes the prescribed zero there",
									μDef.Rw(),
									Simp(Fwd(function_module.IndexedProductModuleDef), Fwd(module_record.ModSmulDef)),
									By(off))
							})
					}))
				natural := c.Have(
					"the multiple commutes with pulling back",
					Statement{
						Binders: "∀t:prod(num, num → prod(M, M)). ∀h:M.",
						Hypotheses: []string{
							"t ∈ overlap_tuples(C, S, n)",
							"h ∈ C.morphisms",
							"C.target(h) = overlap_source(C, t)",
						},
						Conclusion: "μ(overlap_pull(C, t, h)) = res(h, μ(t))",
					},
					Derive(func(d *Argument) {
						t, h := d.FixAs[overlapTuple]("t"), d.FixAs[M]("h")
						valid := d.Assume()
						pull := d.TermAs[overlapTuple]("overlap_pull(C, t, h)")
						pulled := d.Have(
							"the pulled tuple has degree n and lies over the source of h",
							"overlap_pull(C, t, h) ∈ overlap_tuples(C, S, n) ∧ "+
								"overlap_source(C, overlap_pull(C, t, h)) = C.source(h)",
							By(members, cat, valid, OverlapPullTuple.At(C, S, n, t, h)))
						d.Show(
							"restriction is linear",
							By(
								given,
								valid,
								pulled,
								formula.At(t),
								formula.At(pull),
								αValues.At(t),
								αNatural.At(t, h),
								module_homomorphism.HomSmul.Read(restrict(d, t, h, valid)).AsFact().At(r, d.TermAs[D]("α(t)"))))
					}))
				c.Show(
					"the multiple is a cochain",
					By(values, zeros, natural, InSiteCechTerms.At(C, F, res, S, n, μ)))
			}))
		b.Show(
			"the cochains satisfy the submodule criterion",
			By(mod, inside, zero, sums, scales, submodule.SubmoduleCriterion.At(R, ambient, terms)))
	}),
})}
