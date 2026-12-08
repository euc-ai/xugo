// copresheaf_functions.go — the presheaf of functions on the sets of a
// covariant functor P, with values in modules N constant along P: over an
// object W the product of the N(x) for x in P(W), restricted along an arrow f
// by precomposing with P(f). Its finitely supported functions form a
// sub-presheaf when the fibres of P are finite.

package pointed_presheaf

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/function_module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/submodule"
	"github.com/euc-ai/xugo/library/proofs/category/category"
	"github.com/euc-ai/xugo/library/proofs/category/site/site"
	"github.com/euc-ai/xugo/library/proofs/category/site/site_points"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/registry"
)

// pointwiseFunctionMembership reads the carrier of a varying product
// as functions with the prescribed values at active and inactive indices.
var pointwiseFunctionMembership = pointwiseFunctionMembershipThm{family.Add(registry.ProofEntry{
	Name: "pointwiseFunctionMembership",
	Key:  "prop_10ead95627a99b9b",
	Build: family.Theorem(Statement{
		Binders: "∀Q:set(Z). ∀N:(Z → module_ops(B, D)). ∀u:(Z → D).",
		Conclusion: "(u ∈ indexed_product_module(Q, N).carrier) ⇔ " +
			"(∀x:Z. x ∈ Q ⇒ u(x) ∈ N(x).carrier) ∧ (∀x:Z. x ∉ Q ⇒ u(x) = N(x).zero)",
	}, func(b *Argument) {
		b.Show(
			"unfold the carrier of the indexed product",
			Simp(
				Fwd(function_module.IndexedProductModuleDef),
				Fwd(module_record.ModCarrierDef),
				Fwd(indexed_functions.IndexedFunctionsDef)),
			BySets())
	}),
})}

// copresheafPullbackHom — the restriction of the function presheaf along
// an arrow f is linear: precomposing with the copresheaf's map a(f) reads a
// function on the lifts over the target at a(f, x) for each lift x over the
// source, and each such evaluation is linear, so the family of them is
// (function_module.IndexedFamilyHom).
var copresheafPullbackHom = copresheafPullbackHomThm{family.Add(registry.ProofEntry{
	Name: "copresheafPullbackHom",
	Key:  "prop_f4bcf6406d89d7bd",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A, M). " +
			"∀P:(A → set(Z)). " +
			"∀a:(M → Z → Z). " +
			"∀N:(Z → module_ops(B, D)). " +
			"∀f:M.",
		Hypotheses: []string{
			"comm_ring_on(R)",
			"site_copresheaf(C, P, a)",
			"f ∈ C.morphisms",
			"∀W:A. ∀x:Z. W ∈ C.objects ∧ x ∈ P(W) ⇒ module_on(R, N(x))",
			"∀x:Z. x ∈ P(C.source(f)) ⇒ N(a(f, x)) = N(x)",
		},
		Conclusion: "module_homomorphism(R, «from», «to», «res»)",
		Abbrev: Abbrev{
			{Name: "from", Text: "indexed_product_module(P(C.target(f)), N)"},
			{Name: "to", Text: "indexed_product_module(P(C.source(f)), N)"},
			{Name: "res", Text: "copresheaf_pullback(C, P, a, N, f)"},
		},
	}, func(
		b *Argument,
		R *Expr[RingOps[B]],
		C *Expr[CategoryOps[A, M]],
		P *Arrow2[A, Z, Bool],
		a *Arrow2[M, Z, Z],
		N *Arrow[Z, ModuleOps[B, D]],
		f *Expr[M],
		ring, copresheaf, arrow, modules, coefficients Fact,
	) {
		laws := b.Conjuncts(
			b.Unfolded(copresheaf, site_points.SiteCopresheafDef),
			"the category",
			"a(f) carries the lifts over the source to lifts over the target",
			"the identity law",
			"the composition law")
		siteCategory, pushforward := laws[0], laws[1]
		ends := b.Have(
			"both ends of f are objects",
			"C.source(f) ∈ C.objects ∧ C.target(f) ∈ C.objects",
			By(arrow, category.MorphismEnds.Read(siteCategory).AsFact().At(f)))
		target := b.TermAs[Set[Z]]("P(C.target(f))")
		evaluations := b.Have(
			"at a lift x over the source, reading at a(f, x) is linear",
			"∀x:Z. x ∈ P(C.source(f)) ⇒ module_homomorphism(R, «from», N(x), λs:(Z → D). s(a(f, x)))",
			Derive(func(c *Argument) {
				x := c.FixAs[Z]("x")
				lift := c.Assume()
				c.Show(
					"evaluation of the product at the lift a(f, x) over the target",
					By(
						ring,
						lift,
						ends,
						arrow,
						modules.At(b.TermAs[A]("C.target(f)")),
						pushforward.At(f, x),
						coefficients.At(x),
						function_module.IndexedProductEvaluation.At(R, target, N, c.TermAs[Z]("a(f, x)"))))
			}))
		pullback := b.Have(
			"the restriction reads a function at a(f, x) over the source and is zero elsewhere",
			"«res» = λs:(Z → D). λx:Z. COND(x ∈ P(C.source(f)), s(a(f, x)), N(x).zero)",
			Funext(),
			Simp(Fwd(CopresheafPullbackDef)),
			Basic())
		b.Show(
			"the family of these evaluations is linear",
			By(
				pullback,
				evaluations,
				ends,
				ring,
				modules.At(b.TermAs[A]("C.source(f)")),
				modules.At(b.TermAs[A]("C.target(f)")),
				set_order.SubsetRefl.At(b.TermAs[Set[Z]]("P(C.source(f))")),
				function_module.IndexedProductModule.At(R, target, N),
				function_module.IndexedFamilyHom.At(R,
					b.TermAs[ModuleOps[B, Fun[Z, D]]]("«from»"),
					b.TermAs[Set[Z]]("P(C.source(f))"),
					b.TermAs[Set[Z]]("P(C.source(f))"),
					N,
					b.TermAs[Fun2[Z, Fun[Z, D], D]]("λx:Z. λs:(Z → D). s(a(f, x))"))))
	}),
})}

// CopresheafFunctionPresheaf makes the module-valued functions on the
// lifts of a copresheaf a presheaf by precomposing along each arrow.
var CopresheafFunctionPresheaf = copresheafFunctionPresheafThm{family.Add(registry.ProofEntry{
	Name: "CopresheafFunctionPresheaf",
	Key:  "prop_d9cea87764e47fb",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A, M). " +
			"∀P:(A → set(Z)). " +
			"∀a:(M → Z → Z). " +
			"∀N:(Z → module_ops(B, D)).",
		Hypotheses: []string{
			"comm_ring_on(R)", "site_copresheaf(C, P, a)",
			"∀W:A. ∀x:Z. W ∈ C.objects ∧ x ∈ P(W) ⇒ module_on(R, N(x))",
			"∀f:M. ∀x:Z. f ∈ C.morphisms ∧ x ∈ P(C.source(f)) ⇒ N(a(f, x)) = N(x)",
		},
		Conclusion: "module_site_presheaf(R, C, «products», «pullback»)",
	}, func(
		b *Argument,
		R *Expr[RingOps[B]],
		C *Expr[CategoryOps[A, M]],
		P *Arrow2[A, Z, Bool],
		a *Arrow2[M, Z, Z],
		N *Arrow[Z, ModuleOps[B, D]],
		given Fact,
	) {
		hypotheses := b.Conjuncts(
			given,
			"the scalar ring",
			"the copresheaf",
			"active factors are modules",
			"pushforward preserves coefficient modules")
		scalarRing, copresheaf, activeFactorsModules, pushforwardPreservesCoefficient :=
			hypotheses[0], hypotheses[1], hypotheses[2], hypotheses[3]
		cop := b.Conjuncts(
			b.Unfolded(copresheaf, site_points.SiteCopresheafDef),
			"the category",
			"pushforward",
			"identity law",
			"composition law")
		siteCategory, pushforward, identityLaw, compositionLaw := cop[0], cop[1], cop[2], cop[3]
		modules := b.Have(
			"each indexed product is a module",
			"∀W:A. W ∈ C.objects ⇒ module_on(R, «products»(W))",
			Derive(func(c *Argument) {
				W := c.FixAs[A]("W")
				c.Show(
					"take the product of the coefficient modules",
					By(
						scalarRing,
						c.Assume(),
						activeFactorsModules.At(W),
						function_module.IndexedProductModule.At(R, c.TermAs[Set[Z]]("P(W)"), N)))
			}))
		linear := b.Have(
			"the restriction along each arrow is linear",
			Statement{
				Binders: "∀f:M.",
				Hypotheses: []string{
					"f ∈ C.morphisms",
				},
				Conclusion: "module_homomorphism(R, " +
					"    «products»(C.target(f)), " +
					"    «products»(C.source(f)), " +
					"    «pullback»(f))",
			},
			Derive(func(c *Argument) {
				f := c.FixAs[M]("f")
				c.Show(
					"precomposition is linear",
					By(
						scalarRing,
						copresheaf,
						activeFactorsModules,
						c.Assume(),
						pushforwardPreservesCoefficient.At(f),
						copresheafPullbackHom.At(R, C, P, a, N, f)))
			}))
		carrier := b.Have(
			"the carriers form a site presheaf",
			"site_presheaf(C, λW:A. «products»(W).carrier, «pullback»)",
			Simp(Fwd(site.SitePresheafDef)),
			SplitConjAll(
				Case(
					"the category is C",
					By(siteCategory)),
				Case(
					"restrictions carry sections to sections",
					Derive(func(c *Argument) {
						f, u := c.FixAs[M]("f"), c.FixAs[Fun[Z, D]]("s")
						in := c.Assume()
						hom := c.Have(
							"the restriction is a module homomorphism",
							"module_homomorphism(R, «products»(C.target(f)), «products»(C.source(f)), «pullback»(f))",
							By(in, linear.At(f)))
						c.Show(
							"linearity includes the carrier law",
							By(in, module_homomorphism.HomIn.Read(hom).AsFact().At(u)))
					})),
				Case(
					"the identity fixes a section",
					Derive(func(c *Argument) {
						W, u := c.FixAs[A]("U"), c.FixAs[Fun[Z, D]]("s")
						in := c.Assume()
						identity := c.Have(
							"the identity has source U",
							"C.source(C.identity(U)) = U",
							By(in, category.IdentityMorphism.Read(siteCategory).AsFact().At(W)))
						c.Do(Funext(), Derive(func(d *Argument) {
							x := d.FixAs[Z]("x")
							d.Cases(d.Term("x ∈ P(U)"))
							d.When(
								"an active coordinate",
								func(e *Argument, active Fact) {
									e.Show(
										"the identity fixes the coordinate",
										Simp(Fwd(CopresheafPullbackDef), Fwd(identity), Fwd(active)),
										By(in, active, identityLaw.At(W, x)))
								})
							d.Otherwise(
								"an inactive coordinate",
								func(e *Argument, off Fact) {
									e.Show(
										"both sides have the normalized value",
										Simp(Fwd(CopresheafPullbackDef), Fwd(identity), Fwd(off)),
										By(in, off, pointwiseFunctionMembership.At(e.TermAs[Set[Z]]("P(U)"), N, u)))
								})
						}))
					})),
				Case(
					"restrictions compose",
					Derive(func(c *Argument) {
						f, g := c.FixAs[M]("f"), c.FixAs[M]("g")
						c.FixAs[Fun[Z, D]]("s")
						in := c.Assume()
						source := c.Have(
							"the composite has the source of f",
							"C.source(C.compose(g, f)) = C.source(f)",
							By(in, category.CompositeMorphism.Read(siteCategory).AsFact().At(f, g)))
						c.Do(Funext(), Derive(func(d *Argument) {
							x := d.FixAs[Z]("x")
							d.Cases(d.Term("x ∈ P(C.source(f))"))
							d.When(
								"an active coordinate",
								func(e *Argument, active Fact) {
									image := e.Have(
										"the pushed element is in the second arrow's source",
										"a(f, x) ∈ P(C.source(g))",
										By(in, active, pushforward.At(f, x)))
									e.Show(
										"the composite pushforward is the double pushforward",
										Simp(Fwd(CopresheafPullbackDef), Fwd(source), Fwd(active), Fwd(image)),
										By(in, active, compositionLaw.At(f, g, x)))
								})
							d.Otherwise(
								"an inactive coordinate",
								func(e *Argument, off Fact) {
									e.Show(
										"the two pullbacks are normalized off the source",
										Simp(Fwd(CopresheafPullbackDef), Fwd(source), Fwd(off)),
										Basic())
								})
						}))
					})),
			))
		b.Show(
			"the product modules and restrictions form a module presheaf",
			Simp(Fwd(site.ModuleSitePresheafDef)),
			By(scalarRing, carrier, modules, linear))
	}),
})}

// FiniteCopresheafFunctionPresheaf — the functions of finite support on the
// sets of a covariant functor, with values in modules constant along it, are
// a presheaf of modules when every morphism has finite fibres: the pullback
// of a finitely supported function is supported on the finitely many points
// over its support.
var FiniteCopresheafFunctionPresheaf = finiteCopresheafFunctionPresheafThm{family.Add(registry.ProofEntry{
	Name: "FiniteCopresheafFunctionPresheaf",
	Key:  "prop_8ff41bfd7bd2afc3",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A, M). " +
			"∀P:(A → set(Z)). " +
			"∀a:(M → Z → Z). " +
			"∀N:(Z → module_ops(B, D)).",
		Hypotheses: []string{
			"comm_ring_on(R)", "site_copresheaf(C, P, a)",
			"∀W:A. ∀x:Z. W ∈ C.objects ∧ x ∈ P(W) ⇒ module_on(R, N(x))",
			"∀f:M. ∀x:Z. f ∈ C.morphisms ∧ x ∈ P(C.source(f)) ⇒ N(a(f, x)) = N(x)",
			"∀f:M. ∀x:Z. " +
				"    f ∈ C.morphisms ∧ x ∈ P(C.target(f)) ⇒ finite({y:Z | y ∈ P(C.source(f)) ∧ a(f, y) = x})",
		},
		Conclusion: "module_site_presheaf(R, C, «finite products», «pullback»)",
	}, func(
		b *Argument,
		R *Expr[RingOps[B]],
		C *Expr[CategoryOps[A, M]],
		P *Arrow2[A, Z, Bool],
		a *Arrow2[M, Z, Z],
		N *Arrow[Z, ModuleOps[B, D]],
		given Fact,
	) {
		hypotheses := b.Conjuncts(
			given,
			"the ring",
			"the copresheaf",
			"the module factors",
			"the factors are preserved by pushforward",
			"finite fibres")
		ring, copresheaf, moduleFactors, factorsPreservedPushforward, finiteFibres :=
			hypotheses[0], hypotheses[1], hypotheses[2], hypotheses[3], hypotheses[4]
		cop := b.Conjuncts(
			b.Unfolded(copresheaf, site_points.SiteCopresheafDef),
			"the category",
			"pushforward",
			"identity law",
			"composition law")
		siteCategory, pushforward := cop[0], cop[1]
		all := b.Have(
			"the products with precomposition form a presheaf of modules",
			"module_site_presheaf(R, C, «products», «pullback»)",
			By(given, CopresheafFunctionPresheaf.At(R, C, P, a, N)))
		productSets := site.ModulePresheafSets.Read(all).AsFact()
		productModules := site.ModulePresheafModule.Read(all).AsFact()
		productLinear := site.ModulePresheafLinear.Read(all).AsFact()
		allSections := b.Conjuncts(
			b.Unfolded(productSets, site.SitePresheafDef),
			"the category of the site",
			"carrier preservation",
			"the identity fixes sections",
			"restriction composition")
		sub := b.Have(
			"finitely supported sections form submodules",
			"∀W:A. W ∈ C.objects ⇒ submodule(R, «products»(W), «finite sections»(W))",
			Derive(func(c *Argument) {
				W := c.FixAs[A]("W")
				c.Show(
					"apply the finite-support submodule criterion",
					By(
						c.Assume(),
						ring,
						moduleFactors.At(W),
						finitePointSupportSubmodule.At(R, c.TermAs[Set[Z]]("P(W)"), N)))
			}))
		finiteCarrier := b.Have(
			"the restricted carriers are the finite sections",
			"∀W:A. «finite products»(W).carrier = «finite sections»(W)",
			Simp(Fwd(module_record.RestrictModuleDef), Fwd(module_record.ModCarrierDef)),
			Basic())
		mod := b.Have(
			"each finite-support submodule inherits the module laws",
			"∀W:A. W ∈ C.objects ⇒ module_on(R, «finite products»(W))",
			Derive(func(c *Argument) {
				W := c.FixAs[A]("W")
				c.Show(
					"restrict the product record to the submodule",
					By(
						c.Assume(),
						productModules.At(W),
						sub.At(W),
						submodule.SubmoduleModuleOn.At(R, c.TermAs[ModuleOps[B, Fun[Z, D]]]("«products»(W)"),
							c.TermAs[Set[Fun[Z, D]]]("«finite sections»(W)"))))
			}))
		linear := b.Have(
			"precomposition gives linear restrictions of the finite-support modules",
			Statement{
				Binders: "∀f:M.",
				Hypotheses: []string{
					"f ∈ C.morphisms",
				},
				Conclusion: "module_homomorphism(R, " +
					"    «finite products»(C.target(f)), " +
					"    «finite products»(C.source(f)), " +
					"    «pullback»(f))",
			},
			Derive(func(c *Argument) {
				f := c.FixAs[M]("f")
				arrow := c.Assume()
				W, V := c.TermAs[A]("C.target(f)"), c.TermAs[A]("C.source(f)")
				ends := c.Have(
					"both ends of f are objects",
					"C.target(f) ∈ C.objects ∧ C.source(f) ∈ C.objects",
					By(arrow, category.MorphismEnds.Read(siteCategory).AsFact().At(f)))
				preserved := c.Have(
					"precomposition preserves finite support",
					Statement{
						Binders: "∀u:(Z → D).",
						Hypotheses: []string{
							"u ∈ «finite sections»(C.target(f))",
						},
						Conclusion: "«pullback»(f, u) ∈ «finite sections»(C.source(f))",
					},
					Derive(func(d *Argument) {
						u := d.FixAs[Fun[Z, D]]("u")
						in := d.Assume()
						sourceSupport := d.TermAs[Set[Z]]("«support»(C.target(f), u)")
						pulledSupport := d.TermAs[Set[Z]]("«support»(C.source(f), «pullback»(f, u))")
						pullback := d.TermAs[Set[Z]]("{x:Z | x ∈ P(C.source(f)) ∧ a(f, x) ∈ «support»(C.target(f), u)}")
						finiteDomain := d.Have(
							"the finite support has finite inverse image",
							"finite({x:Z | x ∈ P(C.source(f)) ∧ a(f, x) ∈ «support»(C.target(f), u)})",
							BySets(
								arrow,
								in,
								finiteFibres.At(f),
								finitePointPreimage.At(d.TermAs[Set[Z]]("P(C.source(f))"),
									sourceSupport, d.TermAs[Fun[Z, Z]]("a(f)"))))
						bound := d.Have(
							"the support of the pullback lies in that inverse image",
							"«support»(C.source(f), «pullback»(f, u)) ⊆ "+
								"{x:Z | x ∈ P(C.source(f)) ∧ a(f, x) ∈ «support»(C.target(f), u)}",
							Derive(func(e *Argument) {
								e.Do(Simp(Fwd(set_basic.SubsetDef)))
								x := e.FixAs[Z]("x")
								member := e.Assume()
								active := e.Have(
									"x lies in the source set",
									"x ∈ P(C.source(f))",
									BySets(member))
								push := e.Have(
									"the pushforward is a lift with the same coefficient record",
									"a(f, x) ∈ P(C.target(f)) ∧ N(a(f, x)) = N(x)",
									By(arrow, active, pushforward.At(f, x), factorsPreservedPushforward.At(f, x)))
								value := e.Have(
									"the pullback reads the value at the image",
									"«pullback»(f, u, x) = u(a(f, x))",
									Simp(Fwd(CopresheafPullbackDef), Fwd(active)),
									Basic())
								e.Show(
									"nonzero values arise only above nonzero values",
									BySets(active, member, push, value))
							}))
						carry := d.Have(
							"precomposition lands in the source product",
							"«pullback»(f, u) ∈ «products»(C.source(f)).carrier",
							BySets(arrow, in, allSections[1].At(f, u)))
						d.Show(
							"the pulled-back section has finite support",
							BySets(carry, bound, finiteDomain, finite_set.FiniteSubset.At(pullback, pulledSupport)))
					}))
				c.Show(
					"restrict the linear map to finite-support submodules",
					By(
						arrow,
						ends,
						productLinear.At(f),
						sub.At(W),
						sub.At(V),
						preserved,
						module_homomorphism.HomRestrict.At(
							R,
							c.TermAs[ModuleOps[B, Fun[Z, D]]]("«products»(C.target(f))"),
							c.TermAs[ModuleOps[B, Fun[Z, D]]]("«products»(C.source(f))"),
							c.TermAs[Fun[Fun[Z, D], Fun[Z, D]]]("«pullback»(f)"),
							c.TermAs[Set[Fun[Z, D]]]("«finite sections»(C.target(f))"),
							c.TermAs[Set[Fun[Z, D]]]("«finite sections»(C.source(f))"))))
			}))
		carrier := b.Have(
			"the finite-support carriers form a presheaf",
			"site_presheaf(C, λW:A. «finite products»(W).carrier, «pullback»)",
			Simp(Fwd(site.SitePresheafDef)),
			SplitConjAll(
				Case(
					"the category of the site",
					By(siteCategory)),
				Case(
					"restrictions preserve the finite carrier",
					Derive(func(c *Argument) {
						f, s := c.FixAs[M]("f"), c.FixAs[Fun[Z, D]]("s")
						in := c.Assume()
						hom := c.Have(
							"the finite restriction is linear",
							"module_homomorphism(R, "+
								"    «finite products»(C.target(f)), "+
								"    «finite products»(C.source(f)), "+
								"    «pullback»(f))",
							By(in, linear.At(f)))
						c.Show(
							"the finite restriction is defined on the carrier",
							By(in, module_homomorphism.HomIn.Read(hom).AsFact().At(s)))
					})),
				Case(
					"identities act as before",
					Derive(func(c *Argument) {
						W, u := c.FixAs[A]("U"), c.FixAs[Fun[Z, D]]("s")
						c.Show(
							"the identity law holds in the ambient product",
							BySets(c.Assume(), finiteCarrier.At(W), allSections[2].At(W, u)))
					})),
				Case(
					"composites act as before",
					Derive(func(c *Argument) {
						f, g, s := c.FixAs[M]("f"), c.FixAs[M]("g"), c.FixAs[Fun[Z, D]]("s")
						W := c.TermAs[A]("C.target(g)")
						c.Show(
							"the composition law holds in the ambient product",
							BySets(c.Assume(), finiteCarrier.At(W), allSections[3].At(f, g, s)))
					})),
			))
		b.Show(
			"the finite-support products give a module presheaf",
			Simp(Fwd(site.ModuleSitePresheafDef)),
			By(ring, carrier, mod, linear))
	}),
})}

// finitePointSupportSubmodule gives the finite-support submodule in a
// product of coefficient modules varying over the points.
var finitePointSupportSubmodule = finitePointSupportSubmoduleThm{family.Add(registry.ProofEntry{
	Name: "finitePointSupportSubmodule",
	Key:  "prop_bed80266c6adf552",
	Build: family.Theorem(Statement{
		Binders:    "∀R:ring_ops(B). ∀P:set(Z). ∀N:(Z → module_ops(B, D)).",
		Hypotheses: []string{"comm_ring_on(R)", "∀x:Z. x ∈ P ⇒ module_on(R, N(x))"},
		Conclusion: "submodule(R, indexed_product_module(P, N), «finite»)",
		Abbrev: Abbrev{
			{Name: "point support", Text: "λu:(Z → D). {x:Z | x ∈ P ∧ u(x) ≠ N(x).zero}"},
			{Name: "finite", Text: "{u:Z → D | " +
				"    u ∈ indexed_product_module(P, N).carrier ∧ finite(«point support»(u))}"},
		},
	}, func(
		b *Argument,
		R *Expr[RingOps[B]],
		P *Expr[Set[Z]],
		N *Arrow[Z, ModuleOps[B, D]],
		given Fact,
	) {
		hypotheses := b.Conjuncts(
			given,
			"the ring",
			"active coordinates are modules")
		activeCoordinatesModules := hypotheses[1]
		product := b.Have(
			"the ambient product is a module",
			"module_on(R, indexed_product_module(P, N))",
			By(given, function_module.IndexedProductModule.At(R, P, N)))
		subset := b.Have(
			"the finite sections lie in the product",
			"«finite» ⊆ indexed_product_module(P, N).carrier",
			BySets())
		zeroSupport := b.Have(
			"the zero section has empty support",
			"«point support»(indexed_product_module(P, N).zero) = ∅",
			Simp(Fwd(function_module.IndexedProductModuleDef), Fwd(module_record.ModZeroDef)),
			BySets())
		zero := b.Have(
			"the zero section has finite support",
			"indexed_product_module(P, N).zero ∈ «finite»",
			BySets(
				zeroSupport,
				At(finite_set.FiniteRules, b.TermAs[Z]("junk"), b.TermAs[Set[Z]]("∅")),
				group.OneIn.Read(module.AddGroupOn.Read(product))))
		add := b.Have(
			"the sum of finitely supported sections has finite support",
			"∀u v:(Z → D). u ∈ «finite» ∧ v ∈ «finite» ⇒ indexed_product_module(P, N).add(u, v) ∈ «finite»",
			Derive(func(c *Argument) {
				u, v := c.FixAs[Fun[Z, D]]("u"), c.FixAs[Fun[Z, D]]("v")
				in := c.Assume()
				closed := c.Have(
					"the sum lies in the product",
					"indexed_product_module(P, N).add(u, v) ∈ indexed_product_module(P, N).carrier",
					BySets(in, group.MulIn.Read(module.AddGroupOn.Read(product)).AsFact().At(u, v)))
				vanish := c.Have(
					"the sum vanishes at active coordinates where both summands vanish",
					Statement{
						Binders: "∀x:Z.",
						Hypotheses: []string{
							"x ∈ P",
							"u(x) = N(x).zero",
							"v(x) = N(x).zero",
						},
						Conclusion: "indexed_product_module(P, N).add(u, v, x) = N(x).zero",
					},
					Derive(func(d *Argument) {
						x := d.FixAs[Z]("x")
						conditions := d.Assume()
						factor := d.Have(
							"the factor is a module",
							"module_on(R, N(x))",
							By(conditions, activeCoordinatesModules.At(x)))
						zero := d.TermAs[D]("N(x).zero")
						addZ := d.Have(
							"adding two zeros gives zero",
							"N(x).add(N(x).zero, N(x).zero) = N(x).zero",
							By(
								group.OneIn.Read(module.AddGroupOn.Read(factor)),
								group.LeftIdentityOn.Read(module.AddGroupOn.Read(factor)).AsFact().At(zero)))
						d.Show(
							"the sum in the product is the coordinate sum",
							Simp(Fwd(function_module.IndexedProductModuleDef), Fwd(module_record.ModAddDef)),
							By(conditions, addZ))
					}))
				supported := c.Have(
					"the sum is supported on the union of the two supports",
					"«point support»(indexed_product_module(P, N).add(u, v)) ⊆ «point support»(u) ∪ «point support»(v)",
					BySets(vanish))
				cover := c.Have(
					"the union of the two supports is finite",
					"finite(«point support»(u) ∪ «point support»(v))",
					BySets(
						in,
						finite_set.FiniteUnionImp.At(
							c.TermAs[Set[Z]]("«point support»(u)"), c.TermAs[Set[Z]]("«point support»(v)"))))
				c.Show(
					"the sum is finitely supported in the product",
					BySets(
						closed,
						supported,
						cover,
						finite_set.FiniteSubset.At(c.TermAs[Set[Z]]("«point support»(u) ∪ «point support»(v)"),
							c.TermAs[Set[Z]]("«point support»(indexed_product_module(P, N).add(u, v))"))))
			}))
		scale := b.Have(
			"a scalar multiple of a finitely supported section has finite support",
			Statement{
				Binders: "∀r:B. ∀u:(Z → D).",
				Hypotheses: []string{
					"r ∈ R.carrier",
					"u ∈ «finite»",
				},
				Conclusion: "indexed_product_module(P, N).smul(r, u) ∈ «finite»",
			},
			Derive(func(c *Argument) {
				r, u := c.FixAs[B]("r"), c.FixAs[Fun[Z, D]]("u")
				in := c.Assume()
				closed := c.Have(
					"the scalar multiple lies in the product",
					"indexed_product_module(P, N).smul(r, u) ∈ indexed_product_module(P, N).carrier",
					BySets(in, module.SmulIn.Read(product).AsFact().At(r, u)))
				vanish := c.Have(
					"a scalar multiple vanishes where the section vanishes",
					"∀x:Z. x ∈ P ∧ u(x) = N(x).zero ⇒ indexed_product_module(P, N).smul(r, u, x) = N(x).zero",
					Derive(func(d *Argument) {
						x := d.FixAs[Z]("x")
						active := d.Assume()
						factor := d.Have(
							"the factor is a module",
							"module_on(R, N(x))",
							By(active, activeCoordinatesModules.At(x)))
						d.Show(
							"use the zero scalar-multiple law in the factor",
							Simp(Fwd(function_module.IndexedProductModuleDef), Fwd(module_record.ModSmulDef)),
							By(in, active, module.SmulZero.Read(factor).AsFact().At(r)))
					}))
				supported := c.Have(
					"the scalar multiple is supported on the support of u",
					"«point support»(indexed_product_module(P, N).smul(r, u)) ⊆ «point support»(u)",
					BySets(vanish))
				c.Show(
					"the scalar multiple is finitely supported in the product",
					BySets(
						in,
						closed,
						supported,
						finite_set.FiniteSubset.At(c.TermAs[Set[Z]]("«point support»(u)"),
							c.TermAs[Set[Z]]("«point support»(indexed_product_module(P, N).smul(r, u))"))))
			}))
		b.Show(
			"zero, addition and scalar multiplication preserve finite support",
			By(
				subset,
				zero,
				add,
				scale,
				submodule.SubmoduleCriterion.Read(product).AsFact().At(b.TermAs[Set[Fun[Z, D]]]("«finite»"))))
	}),
})}

// finitePointPreimage is the finite-fibre inverse image of a finite set.
var finitePointPreimage = finitePointPreimageThm{family.Add(registry.ProofEntry{
	Name: "finitePointPreimage",
	Key:  "prop_21d32766e5932232",
	Build: family.Theorem(Statement{
		Binders:    "∀X:set(Z). ∀Y:set(Z). ∀f:(Z → Z).",
		Hypotheses: []string{"finite(Y)", "∀y:Z. y ∈ Y ⇒ finite({x:Z | x ∈ X ∧ f(x) = y})"},
		Conclusion: "finite({x:Z | x ∈ X ∧ f(x) ∈ Y})",
	}, func(b *Argument, X, Y *Expr[Set[Z]], f *Arrow[Z, Z], given Fact) {
		fibres := b.TermAs[Fun[Z, Set[Z]]]("λy:Z. {x:Z | x ∈ X ∧ f(x) = y}")
		keep := b.TermAs[Fun2[Z, Z, Z]]("λy:Z. λx:Z. x")
		finite := b.Have(
			"the union of the finitely many finite fibres is finite",
			"finite({x:Z | y:Z, x:Z | y ∈ Y ∧ x ∈ {z:Z | z ∈ X ∧ f(z) = y}})",
			By(given, finite_set.FiniteProductDependent.At(keep, Y, fibres)))
		equal := b.Have(
			"the union of the fibres is the inverse image inside X",
			"{x:Z | y:Z, x:Z | y ∈ Y ∧ x ∈ {z:Z | z ∈ X ∧ f(z) = y}} = {x:Z | x ∈ X ∧ f(x) ∈ Y}",
			BySets())
		b.Show(
			"the inverse image inside X is finite",
			By(finite, equal))
	}),
})}
