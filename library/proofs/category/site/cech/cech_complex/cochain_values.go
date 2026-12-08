// cochain_values.go — Čech cochains read through their values: two cochains
// of one degree agreeing at the tuples of that degree are equal; a map whose
// components kill the values of a cochain sends it to zero; and an
// isomorphism of presheaves carries exactness of the Čech complex back.

package cech_complex

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/chain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/cochain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/category/site/site"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/registry"
)

// CechCochainExtensionality — two cochains of degree n that agree at every
// tuple of degree n are equal: off those tuples both are zero.
var CechCochainExtensionality = cechCochainExtensionalityThm{family.Add(registry.ProofEntry{
	Name: "CechCochainExtensionality",
	Key:  "prop_80750d58486f4752",
	Build: family.Theorem(Statement{
		Binders: "∀C:category_ops(A, M). " +
			"∀F:(A → module_ops(B, D)). " +
			"∀res:(M → D → D). " +
			"∀S:set(M). " +
			"∀n:num. " +
			"∀α β:(prod(num, num → prod(M, M)) → D).",
		Hypotheses: []string{
			"α ∈ site_cech_terms(C, F, res, S, n)",
			"β ∈ site_cech_terms(C, F, res, S, n)",
			"∀t:prod(num, num → prod(M, M)). t ∈ overlap_tuples(C, S, n) ⇒ α(t) = β(t)",
		},
		Conclusion: "α = β",
	}, func(
		a *Argument,
		C *Expr[CategoryOps[A, M]],
		F *Arrow[A, ModuleOps[B, D]],
		res *Arrow2[M, D, D],
		S *Expr[Set[M]],
		n *Expr[Nat],
		α, β *Arrow[overlapTuple, D],
		αIn, βIn, agree Fact,
	) {
		αZero := a.Have(
			"α is zero off the tuples of degree n",
			"∀t:prod(num, num → prod(M, M)). t ∉ overlap_tuples(C, S, n) ⇒ α(t) = F(overlap_source(C, t)).zero",
			By(αIn, InSiteCechTerms.At(C, F, res, S, n, α)))
		βZero := a.Have(
			"so is β",
			"∀t:prod(num, num → prod(M, M)). t ∉ overlap_tuples(C, S, n) ⇒ β(t) = F(overlap_source(C, t)).zero",
			By(βIn, InSiteCechTerms.At(C, F, res, S, n, β)))
		a.Do(Funext())
		t := a.FixAs[overlapTuple]("t")
		a.Show(
			"at a tuple of degree n the values agree, and off them both are zero",
			By(Normalized, agree.At(t), αZero.At(t), βZero.At(t)))
	}),
})}

// CechMapZeroCochain — a map of presheaves whose components send the values
// of a cochain of degree n at the tuples of degree n to zero sends the
// cochain to the zero cochain.
var CechMapZeroCochain = cechMapZeroCochainThm{family.Add(registry.ProofEntry{
	Name: "CechMapZeroCochain",
	Key:  "prop_ed722f1d40c08491",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A, M). " +
			"∀F:(A → module_ops(B, D)). " +
			"∀res:(M → D → D). " +
			"∀G:(A → module_ops(B, E)). " +
			"∀r:(M → E → E). " +
			"∀φ:(A → D → E). " +
			"∀S:set(M). " +
			"∀n:num. " +
			"∀b:(prod(num, num → prod(M, M)) → D).",
		Hypotheses: []string{
			"module_site_presheaf(R, C, F, res)",
			"module_site_presheaf(R, C, G, r)",
			"site_sheaf_map(R, C, F, res, G, r, φ)",
			"S ⊆ C.morphisms",
			"b ∈ site_cech_terms(C, F, res, S, n)",
			"∀t:prod(num, num → prod(M, M)). " +
				"    t ∈ overlap_tuples(C, S, n) ⇒ φ(overlap_source(C, t), b(t)) = G(overlap_source(C, t)).zero",
		},
		Conclusion: "site_cech_map(C, G, S, φ, b) = site_cech_complex(R, C, G, r, S).zero",
	}, func(
		a *Argument,
		R *Expr[RingOps[B]],
		C *Expr[CategoryOps[A, M]],
		F *Arrow[A, ModuleOps[B, D]],
		res *Arrow2[M, D, D],
		G *Arrow[A, ModuleOps[B, E]],
		r *Arrow2[M, E, E],
		φ *Arrow2[A, D, E],
		S *Expr[Set[M]],
		n *Expr[Nat],
		b *Arrow[overlapTuple, D],
		given Fact,
	) {
		h := a.Conjuncts(
			given,
			"the source presheaf",
			"the target presheaf",
			"the map",
			"the cover is a family of morphisms",
			"the cochain",
			"the components kill its values")
		cochainMap := a.Have(
			"the map acts on Čech cochains",
			"cochain_map(R, "+
				"    site_cech_complex(R, C, F, res, S), "+
				"    site_cech_complex(R, C, G, r, S), "+
				"    λk:num. site_cech_map(C, G, S, φ))",
			By(h[0], h[1], h[2], h[3], CechCochainMap.At(R, C, F, res, G, r, S, φ)))
		linear := a.Have(
			"it is linear in degree n",
			"module_homomorphism(R, "+
				"    complex_module(site_cech_complex(R, C, F, res, S), n), "+
				"    complex_module(site_cech_complex(R, C, G, r, S), n), "+
				"    site_cech_map(C, G, S, φ))",
			By(cochain_complex.CochainMapHom.Read(cochainMap).AsFact().At(n)))
		degrees := a.Have(
			"the degree modules have the cochains of degree n for carriers",
			"complex_module(site_cech_complex(R, C, F, res, S), n).carrier = "+
				"site_cech_terms(C, F, res, S, n) ∧ "+
				"complex_module(site_cech_complex(R, C, G, r, S), n).carrier = site_cech_terms(C, G, r, S, n) ∧ "+
				"complex_module(site_cech_complex(R, C, G, r, S), n).zero = site_cech_complex(R, C, G, r, S).zero",
			Simp(
				Fwd(chain_complex.ComplexModuleDef),
				Fwd(module_record.ModCarrierDef),
				Fwd(module_record.ModZeroDef),
				Fwd(SiteCechComplexDef),
				Fwd(chain_complex.ComplexTermsDef)),
			Basic())
		image := a.Have(
			"the image is a cochain of degree n",
			"site_cech_map(C, G, S, φ, b) ∈ site_cech_terms(C, G, r, S, n)",
			By(h[4], degrees, module_homomorphism.HomIn.Read(linear).AsFact().At(b)))
		zero := a.Have(
			"so is the zero cochain",
			"site_cech_complex(R, C, G, r, S).zero ∈ site_cech_terms(C, G, r, S, n)",
			By(
				degrees,
				group.OneIn.Read(module.AddGroupOn.Read(module_homomorphism.HomTarget.Read(linear))).AsFact()))
		agree := a.Have(
			"the two agree at every tuple of degree n",
			Statement{
				Binders: "∀t:prod(num, num → prod(M, M)).",
				Hypotheses: []string{
					"t ∈ overlap_tuples(C, S, n)",
				},
				Conclusion: "site_cech_map(C, G, S, φ, b, t) = site_cech_complex(R, C, G, r, S).zero(t)",
			},
			Derive(func(c *Argument) {
				t := c.FixAs[overlapTuple]("t")
				in := c.Assume()
				degree := c.Have(
					"the tuple has degree n",
					"fst(t) = n",
					BySets(in, OverlapTuplesDef.At(C, S, n)))
				c.Show(
					"the component at the tuple is the zero section",
					Simp(Fwd(SiteCechMapDef), Fwd(degree), Fwd(in)),
					By(in, h[5].At(t), degrees, CechDegreeOperations.At(R, C, G, r, S, n)))
			}))
		a.Show(
			"cochains of degree n agreeing at the tuples of degree n are equal",
			By(
				image,
				zero,
				agree,
				At(
					CechCochainExtensionality,
					C,
					G,
					r,
					S,
					n,
					a.TermAs[Fun[overlapTuple, E]]("site_cech_map(C, G, S, φ, b)"),
					a.TermAs[Fun[overlapTuple, E]]("site_cech_complex(R, C, G, r, S).zero"))))
	}),
})}

// CechExactTransport — an isomorphism of presheaves of modules carries the
// exactness of the Čech complex of the target in a degree to that of the
// source: the inverse isomorphism maps the Čech complex of the target onto
// that of the source, which is a retract.
var CechExactTransport = cechExactTransportThm{family.Add(registry.ProofEntry{
	Name: "CechExactTransport",
	Key:  "prop_87c55f16e31ddd14",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A, M). " +
			"∀F:(A → module_ops(B, D)). " +
			"∀res:(M → D → D). " +
			"∀G:(A → module_ops(B, E)). " +
			"∀r:(M → E → E). " +
			"∀φ:(A → D → E). " +
			"∀S:set(M). " +
			"∀n:num.",
		Hypotheses: []string{
			"module_site_presheaf(R, C, F, res)",
			"module_site_presheaf(R, C, G, r)",
			"site_sheaf_isomorphism(R, C, F, res, G, r, φ)",
			"S ⊆ C.morphisms",
			"cocycles(«target», n) = coboundaries(«target», n)",
		},
		Conclusion: "cocycles(«source», n) = coboundaries(«source», n)",
		Abbrev: Abbrev{
			{Name: "source", Text: "site_cech_complex(R, C, F, res, S)"},
			{Name: "target", Text: "site_cech_complex(R, C, G, r, S)"},
			{Name: "inverse", Text: "λW:A. inverse_on(F(W).carrier, φ(W))"},
		},
	}, func(
		a *Argument,
		R *Expr[RingOps[B]],
		C *Expr[CategoryOps[A, M]],
		F *Arrow[A, ModuleOps[B, D]],
		res *Arrow2[M, D, D],
		G *Arrow[A, ModuleOps[B, E]],
		r *Arrow2[M, E, E],
		φ *Arrow2[A, D, E],
		S *Expr[Set[M]],
		n *Expr[Nat],
		given Fact,
	) {
		type FCo = Fun[overlapTuple, D]
		type GCo = Fun[overlapTuple, E]
		h := a.Conjuncts(
			given,
			"the source presheaf",
			"the target presheaf",
			"the isomorphism",
			"the cover is a family of morphisms",
			"the target complex is exact in degree n")
		psi := a.TermAs[Fun2[A, E, D]]("«inverse»")
		inverse := a.Have(
			"the inverse components are an isomorphism back",
			"site_sheaf_isomorphism(R, C, G, r, F, res, «inverse»)",
			By(h[0], h[2], site.SiteSheafIsomorphismInverse.At(R, C, F, res, G, r, φ)))
		source := a.Have(
			"the Čech cochains of the source form a complex",
			"cochain_complex(R, «source»)",
			By(h[0], h[3], SiteCechComplex.At(R, C, F, res, S)))
		target := a.Have(
			"so do those of the target",
			"cochain_complex(R, «target»)",
			By(h[1], h[3], SiteCechComplex.At(R, C, G, r, S)))
		forward := a.Have(
			"the isomorphism acts on cochains",
			"cochain_map(R, «source», «target», λk:num. site_cech_map(C, G, S, φ))",
			By(
				h[0],
				h[1],
				h[3],
				site.SheafIsomorphismMap.Read(h[2]).AsFact(),
				CechCochainMap.At(R, C, F, res, G, r, S, φ)))
		back := a.Have(
			"so does its inverse",
			"cochain_map(R, «target», «source», λk:num. site_cech_map(C, F, S, «inverse»))",
			By(
				h[0],
				h[1],
				h[3],
				site.SheafIsomorphismMap.Read(inverse).AsFact(),
				CechCochainMap.At(R, C, G, r, F, res, S, psi)))
		category := a.Have(
			"the site is a category",
			"category(C)",
			By(a.Unfolded(site.ModulePresheafSets.Read(h[0]).AsFact(), site.SitePresheafDef)))
		components := site.SheafIsomorphismComponent.Read(h[2]).AsFact()
		returns := a.Have(
			"the inverse brings every cochain of the source back",
			Statement{
				Binders: "∀x:(prod(num, num → prod(M, M)) → D).",
				Hypotheses: []string{
					"x ∈ «source».terms(n)",
				},
				Conclusion: "site_cech_map(C, F, S, «inverse», site_cech_map(C, G, S, φ, x)) = x",
			},
			Derive(func(c *Argument) {
				x := c.FixAs[FCo]("x")
				in := c.Assume()
				terms := c.Simplified(in, Fwd(SiteCechComplexDef), Fwd(chain_complex.ComplexTermsDef))
				forwardHom := c.Have(
					"the forward map is linear in degree n",
					"module_homomorphism(R, "+
						"    complex_module(«source», n), "+
						"    complex_module(«target», n), "+
						"    site_cech_map(C, G, S, φ))",
					By(cochain_complex.CochainMapHom.Read(forward).AsFact().At(n)))
				backHom := c.Have(
					"the backward map is linear in degree n",
					"module_homomorphism(R, "+
						"    complex_module(«target», n), "+
						"    complex_module(«source», n), "+
						"    site_cech_map(C, F, S, «inverse»))",
					By(cochain_complex.CochainMapHom.Read(back).AsFact().At(n)))
				fx := c.TermAs[GCo]("site_cech_map(C, G, S, φ, x)")
				returned := c.Have(
					"the returned cochain is a cochain of degree n",
					"site_cech_map(C, F, S, «inverse», site_cech_map(C, G, S, φ, x)) ∈ "+
						"site_cech_terms(C, F, res, S, n)",
					By(
						in,
						module_homomorphism.HomIn.Read(forwardHom).AsFact().At(x),
						module_homomorphism.HomIn.Read(backHom).AsFact().At(fx),
						chain_complex.ComplexModuleDef))
				values := c.Have(
					"at a tuple of degree n the inverse undoes the isomorphism",
					Statement{
						Binders: "∀t:prod(num, num → prod(M, M)).",
						Hypotheses: []string{
							"t ∈ overlap_tuples(C, S, n)",
						},
						Conclusion: "site_cech_map(C, F, S, «inverse», site_cech_map(C, G, S, φ, x), t) = x(t)",
					},
					Derive(func(d *Argument) {
						t := d.FixAs[overlapTuple]("t")
						active := d.Assume()
						W := d.TermAs[A]("overlap_source(C, t)")
						degree := d.Have(
							"the tuple has degree n",
							"fst(t) = n",
							BySets(active, OverlapTuplesDef.At(C, S, n)))
						object := d.Have(
							"its source is an object",
							"overlap_source(C, t) ∈ C.objects",
							By(category, active, OverlapSourceObject.At(C, S, n, t)))
						value := d.Have(
							"the value of x there is a section",
							"x(t) ∈ F(overlap_source(C, t)).carrier",
							By(terms, active, InSiteCechTerms.At(C, F, res, S, n, x)))
						iso := d.Have(
							"the component there is an isomorphism",
							"module_isomorphism(R, F(overlap_source(C, t)), G(overlap_source(C, t)), φ(overlap_source(C, t)))",
							By(object, components.At(W)))
						oneToOne := d.Have(
							"so it is one-to-one",
							"injective_on(F(overlap_source(C, t)).carrier, φ(overlap_source(C, t)))",
							By(
								iso,
								module_homomorphism.ModuleIsomorphismDef.At(
									R,
									F.Apply(W),
									G.Apply(W),
									d.TermAs[Fun[D, E]]("φ(overlap_source(C, t))"))))
						d.Show(
							"the inverse on the carrier undoes the component",
							Simp(Fwd(SiteCechMapDef), Fwd(degree), Fwd(active)),
							By(
								oneToOne,
								value,
								functions.InverseOnLeft.At(
									d.TermAs[Set[D]]("F(overlap_source(C, t)).carrier"),
									d.TermAs[Fun[D, E]]("φ(overlap_source(C, t))"),
									d.TermAs[D]("x(t)"))))
					}))
				c.Show(
					"cochains of degree n agreeing at the tuples of degree n are equal",
					By(
						returned,
						terms,
						values,
						At(
							CechCochainExtensionality,
							C,
							F,
							res,
							S,
							n,
							c.TermAs[FCo]("site_cech_map(C, F, S, «inverse», site_cech_map(C, G, S, φ, x))"),
							x)))
			}))
		a.Show(
			"the source complex is a retract of the exact target complex",
			By(
				source,
				back,
				forward,
				returns,
				h[4],
				Read(cochain_complex.RetractAcyclic, target).At(
					a.TermAs[chain_complex.ComplexOps[B, FCo]]("«source»"),
					a.TermAs[Fun2[Nat, GCo, FCo]]("λk:num. site_cech_map(C, F, S, «inverse»)"),
					a.TermAs[Fun2[Nat, FCo, GCo]]("λk:num. site_cech_map(C, G, S, φ)"),
					n)))
	}),
})}
