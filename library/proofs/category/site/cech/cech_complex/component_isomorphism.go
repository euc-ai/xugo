package cech_complex

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/function_module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/category/site/site"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// cechComponentIsomorphism — Restriction to the components is a
// linear bijection with the product of their section modules.
var cechComponentIsomorphism = cechComponentIsomorphismThm{family.Add(registry.ProofEntry{
	Name: "cechComponentIsomorphism",
	Key:  "prop_b605f29f831f1223",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A, M). " +
			"∀F:(A → module_ops(B, D)). " +
			"∀res:(M → D → D). " +
			"∀S:set(M). " +
			"∀n:num. " +
			"∀N:set(prod(num, num → prod(M, M))).",
		Hypotheses: []string{
			"module_site_presheaf(R, C, F, res)",
			"S ⊆ C.morphisms",
			"overlap_decomposition(C, S, n, N)",
		},
		Conclusion: "module_isomorphism(R, «degree», «components», «evaluate»)",
		Abbrev: Abbrev{
			{Name: "terms", Text: "site_cech_terms(C, F, res, S, n)"},
			{Name: "factor", Text: "λt:prod(num, num → prod(M, M)). F(overlap_source(C, t))"},
			{Name: "degree", Text: "complex_module(site_cech_complex(R, C, F, res, S), n)"},
			{Name: "components", Text: "indexed_product_module(N, «factor»)"},
			{Name: "evaluate", Text: "λα:(prod(num, num → prod(M, M)) → D). λc:prod(num, num → prod(M, M)). " +
				"    COND(c ∈ N, α(c), «factor»(c).zero)"},
		},
	}, func(
		b *Argument,
		R *Expr[RingOps[B]],
		C *Expr[CategoryOps[A, M]],
		F *Arrow[A, ModuleOps[B, D]],
		res *Arrow2[M, D, D],
		S *Expr[Set[M]],
		n *Expr[Nat],
		N *Expr[Set[overlapTuple]],
		given Fact,
	) {
		parts := b.Conjuncts(
			given,
			"the module presheaf",
			"the family of morphisms",
			"the decomposition")
		ring := site.ModulePresheafRing.Read(parts[0])
		sets := site.ModulePresheafSets.Read(parts[0]).AsFact()
		modules := site.ModulePresheafModule.Read(parts[0]).AsFact()
		cat := b.Have(
			"the base is a category",
			"category(C)",
			By(sets, site.SitePresheafDef.At(C, b.TermAs[Fun2[A, D, Bool]]("λU:A. F(U).carrier"), res)))
		degree := b.Have(
			"the degree is a module",
			"module_on(R, «degree»)",
			By(given, CechDegreeModuleOn.At(R, C, F, res, S, n)))
		degreeOps := b.Have(
			"the degree reads the coordinate module operations",
			"«degree».carrier = «terms» ∧ "+
				"(∀t:prod(num, num → prod(M, M)). "+
				"    t ∈ overlap_tuples(C, S, n) ⇒ "+
				"    (∀α β:(prod(num, num → prod(M, M)) → D). "+
				"        «degree».add(α, β)(t) = «factor»(t).add(α(t), β(t))) ∧ "+
				"    (∀r:B. ∀α:(prod(num, num → prod(M, M)) → D). "+
				"        «degree».smul(r, α)(t) = «factor»(t).smul(r, α(t))))",
			By(CechDegreeOperations.At(R, C, F, res, S, n)))
		ops := b.Conjuncts(
			degreeOps,
			"the cochain carrier",
			"the active coordinate operations")
		subset := b.Have(
			"the components are tuples",
			"∀t:prod(num, num → prod(M, M)). t ∈ N ⇒ t ∈ overlap_tuples(C, S, n)",
			BySets(parts[2], OverlapDecompositionDef.At(C, S, n, N), set_basic.SubsetDef))
		factors := b.Have(
			"each component is over a module of sections",
			"∀t:prod(num, num → prod(M, M)). t ∈ N ⇒ module_on(R, «factor»(t))",
			Derive(func(c *Argument) {
				t := c.FixAs[overlapTuple]("t")
				c.Show(
					"the tuple source is an object",
					By(
						cat,
						c.Assume(),
						subset.At(t),
						OverlapSourceObject.At(C, S, n, t),
						modules.At(c.TermAs[A]("overlap_source(C, t)"))))
			}))
		componentMod := b.Have(
			"the product of component section modules is a module",
			"module_on(R, «components»)",
			By(
				ring,
				factors,
				function_module.IndexedProductModule.At(R, N,
					b.TermAs[Fun[overlapTuple, ModuleOps[B, D]]]("«factor»"))))
		membership := b.Have(
			"the normalized evaluation belongs to the product",
			"∀α:(prod(num, num → prod(M, M)) → D). α ∈ «degree».carrier ⇒ «evaluate»(α) ∈ «components».carrier",
			Derive(func(c *Argument) {
				α := c.FixAs[Fun[overlapTuple, D]]("α")
				member := c.Assume()
				values := c.Have(
					"cochains take section values at tuples",
					"∀t:prod(num, num → prod(M, M)). t ∈ overlap_tuples(C, S, n) ⇒ α(t) ∈ «factor»(t).carrier",
					By(member, ops[0], InSiteCechTerms.At(C, F, res, S, n, α)))
				c.Show(
					"evaluation has the required active values and zero elsewhere",
					Simp(Fwd(indexed_functions.IndexedFunctionsDef)),
					BySets(subset, values))
			}))
		linear := b.Have(
			"component evaluation is linear",
			"module_homomorphism(R, «degree», «components», «evaluate»)",
			Derive(func(c *Argument) {
				c.Do(Simp(Fwd(module_homomorphism.ModuleHomomorphismDef)), SplitConjAll(
					Case(
						"the domain is the degree module",
						By(degree)),
					Case(
						"the codomain is the component product",
						By(componentMod)),
					Case(
						"evaluation takes values in the product carrier",
						By(membership)),
					Case(
						"evaluation preserves sums",
						Derive(func(d *Argument) {
							α := d.FixAs[Fun[overlapTuple, D]]("α")
							β := d.FixAs[Fun[overlapTuple, D]]("β")
							d.Assume()
							d.Do(Funext(),
								Derive(func(e *Argument) {
									t := e.FixAs[overlapTuple]("t")
									e.Cases(e.Term("t ∈ N"))
									e.When(
										"a component",
										func(f *Argument, in Fact) {
											add := f.Have(
												"the source addition is pointwise at this component",
												"∀u v:(prod(num, num → prod(M, M)) → D). «degree».add(u, v)(t) = «factor»(t).add(u(t), v(t))",
												By(in, subset.At(t), ops[1].At(t)))
											f.Show(
												"both sums add the two component values",
												By(in, add.At(α, β)))
										})
									e.Otherwise(
										"a coordinate outside the components",
										func(f *Argument, off Fact) {
											f.Show(
												"both sides are the prescribed zero",
												By(off))
										})
								}))
						})),
					Case(
						"evaluation preserves scaling",
						Derive(func(d *Argument) {
							r := d.FixAs[B]("r")
							α := d.FixAs[Fun[overlapTuple, D]]("α")
							d.Assume()
							d.Do(Funext(),
								Derive(func(e *Argument) {
									t := e.FixAs[overlapTuple]("t")
									e.Cases(e.Term("t ∈ N"))
									e.When(
										"a component",
										func(f *Argument, in Fact) {
											scale := f.Have(
												"the source scaling is pointwise at this component",
												"∀r:B. ∀u:(prod(num, num → prod(M, M)) → D). «degree».smul(r, u)(t) = «factor»(t).smul(r, u(t))",
												By(in, subset.At(t), ops[1].At(t)))
											f.Show(
												"both sides scale the section at the component",
												By(in, scale.At(r, α)))
										})
									e.Otherwise(
										"a coordinate outside the components",
										func(f *Argument, off Fact) {
											f.Show(
												"both sides are zero",
												By(off))
										})
								}))
						})),
				))
			}))
		inject := b.Have(
			"component values determine the whole cochain",
			"injective_on(«degree».carrier, «evaluate»)",
			Simp(Fwd(functions.InjectiveOnDef)),
			Derive(func(c *Argument) {
				α := c.FixAs[Fun[overlapTuple, D]]("α")
				β := c.FixAs[Fun[overlapTuple, D]]("β")
				arg := c.Assume()
				eq := c.Have(
					"the two evaluations are equal at every coordinate",
					"∀t:prod(num, num → prod(M, M)). «evaluate»(α, t) = «evaluate»(β, t)",
					By(Normalized, arg))
				agree := c.Have(
					"the original cochains agree at components",
					"∀t:prod(num, num → prod(M, M)). t ∈ N ⇒ α(t) = β(t)",
					Derive(func(d *Argument) {
						t := d.FixAs[overlapTuple]("t")
						d.Show(
							"evaluation retains each active coordinate",
							By(d.Assume(), eq.At(t)))
					}))
				c.Show(
					"the component values determine the whole cochain",
					By(parts[2], ops[0], arg, agree, CechComponentsDetermine.At(C, F, res, S, n, N, α, β)))
			}))
		onto := b.Have(
			"every component family has a preimage",
			Statement{
				Binders: "∀v:(prod(num, num → prod(M, M)) → D).",
				Hypotheses: []string{
					"v ∈ «components».carrier",
				},
				Conclusion: "∃w:(prod(num, num → prod(M, M)) → D). w ∈ «degree».carrier ∧ «evaluate»(w) = v",
			},
			Derive(func(c *Argument) {
				v := c.FixAs[Fun[overlapTuple, D]]("v")
				member := c.Assume()
				indexed := c.Simplified(
					member,
					Fwd(function_module.IndexedProductModuleDef),
					Fwd(module_record.ModCarrierDef))
				read := c.Unfolded(indexed, indexed_functions.IndexedFunctionsDef)
				clauses := c.Conjuncts(
					read,
					"the component section values",
					"the off-component zeros")
				w, ext := c.ObtainAs[Fun[overlapTuple, D]](
					"extend the component values",
					"∃w:(prod(num, num → prod(M, M)) → D). "+
						"    w ∈ «terms» ∧ (∀t:prod(num, num → prod(M, M)). t ∈ N ⇒ w(t) = v(t))",
					By(given, sets, clauses[0], CechExtendComponentValues.At(C, F, res, S, n, N, v)))
				extension := c.Conjuncts(
					ext,
					"the extension is a cochain",
					"the extension agrees on the components")
				equal := c.Have(
					"evaluation of the extension is the component function",
					"«evaluate»(w) = v",
					Funext(),
					Derive(func(d *Argument) {
						t := d.FixAs[overlapTuple]("t")
						d.Show(
							"use the given values on N and the product zero off N",
							By(extension[1].At(t), clauses[1].At(t)))
					}))
				c.Take(w)
				c.Show(
					"the extension is a preimage in the degree",
					By(ops[0], extension[0], equal))
			}))
		image := b.Have(
			"the image under evaluation is the component carrier",
			"image(«evaluate», «degree».carrier) = «components».carrier",
			Simp(Fwd(set_basic.Extension)),
			Derive(func(c *Argument) {
				v := c.FixAs[Fun[overlapTuple, D]]("v")
				imageRule := set_basic.InImage.At(
					c.TermAs[Fun[Fun[overlapTuple, D], Fun[overlapTuple, D]]]("«evaluate»"),
					c.TermAs[Set[Fun[overlapTuple, D]]]("«degree».carrier"),
					v)
				c.Iff()
				c.Forward(
					"preimages evaluate to component families",
					func(d *Argument, in Fact) {
						w, witness := d.ObtainAs[Fun[overlapTuple, D]](
							"choose a cochain preimage",
							"∃w:(prod(num, num → prod(M, M)) → D). w ∈ «degree».carrier ∧ «evaluate»(w) = v",
							By(in, imageRule))
						d.Show(
							"the evaluation of the chosen cochain is in the target carrier",
							By(witness, membership.At(w)))
					})
				c.Backward(
					"component families lift to cochains",
					func(d *Argument, in Fact) {
						exists := d.Have(
							"there is a preimage in the degree carrier",
							"∃w:(prod(num, num → prod(M, M)) → D). w ∈ «degree».carrier ∧ «evaluate»(w) = v",
							By(in, onto.At(v)))
						d.Show(
							"the preimage witnesses image membership",
							By(exists, imageRule))
					})
			}))
		b.Show(
			"evaluation is a linear bijection",
			By(
				linear,
				inject,
				image,
				module_homomorphism.ModuleIsomorphismDef.At(
					R, b.TermAs[ModuleOps[B, Fun[overlapTuple, D]]]("«degree»"),
					b.TermAs[ModuleOps[B, Fun[overlapTuple, D]]]("«components»"),
					b.TermAs[Fun[Fun[overlapTuple, D], Fun[overlapTuple, D]]]("«evaluate»"))))
	}),
})}
