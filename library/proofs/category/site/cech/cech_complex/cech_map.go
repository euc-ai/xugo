// cech_map.go — the map of Čech complexes a map of presheaves of modules
// induces. It is applied coordinate by coordinate: at a tuple it is the map
// of sections over the object the tuple lives over, so naturality makes
// the image of a cochain a cochain, the product's universal property makes
// it linear, and it commutes with deleting an entry of a tuple, so with
// every coface and with their alternating sums: a cochain map.

package cech_complex

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/chain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/cochain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/function_module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/category/site/site"
	"github.com/euc-ai/xugo/library/registry"
)

// CechMapAtDegree — at a tuple of degree n the induced map of cochains is
// the map of sections over the object the tuple lives over.
var CechMapAtDegree = cechMapAtDegreeThm{family.Add(registry.ProofEntry{
	Name: "CechMapAtDegree",
	Key:  "prop_b7a676dbca70d37c",
	Build: family.Theorem(Statement{
		Binders: "∀C:category_ops(A, M). " +
			"∀G:(A → module_ops(B, E)). " +
			"∀S:set(M). " +
			"∀φ:(A → D → E). " +
			"∀n:num. " +
			"∀α:(prod(num, num → prod(M, M)) → D). " +
			"∀t:prod(num, num → prod(M, M)).",
		Hypotheses: []string{"t ∈ overlap_tuples(C, S, n)"},
		Conclusion: "site_cech_map(C, G, S, φ, α, t) = φ(overlap_source(C, t), α(t))",
	}, func(
		b *Argument,
		C *Expr[CategoryOps[A, M]],
		G *Arrow[A, ModuleOps[B, E]],
		S *Expr[Set[M]],
		φ *Arrow2[A, D, E],
		n *Expr[Nat],
		α *Arrow[overlapTuple, D],
		t *Expr[overlapTuple],
		tuple Fact,
	) {
		degree := b.Have(
			"the tuple records the degree n",
			"fst(t) = n",
			By(tuple, InOverlapTuples.At(C, S, n, t)))
		b.Show(
			"evaluate at the active coordinate",
			Simp(Fwd(SiteCechMapDef), Fwd(degree), Fwd(tuple)),
			Basic())
	}),
})}

// CechMapTerms — a map of presheaves carries the cochains of degree n of
// F to the cochains of degree n of G: applied to a section the map gives a
// section, applied to the zero of a coordinate it gives the zero, and its
// naturality keeps the image compatible with pulling a tuple back.
var CechMapTerms = cechMapTermsThm{family.Add(registry.ProofEntry{
	Name: "CechMapTerms",
	Key:  "prop_dc71dbb62115a4b5",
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
			"∀α:(prod(num, num → prod(M, M)) → D).",
		Hypotheses: []string{
			"category(C)",
			"S ⊆ C.morphisms",
			"site_sheaf_map(R, C, F, res, G, res', φ)",
			"α ∈ site_cech_terms(C, F, res, S, n)",
		},
		Conclusion: "«image» ∈ site_cech_terms(C, G, res', S, n)",
		Abbrev: Abbrev{
			{Name: "image", Text: "site_cech_map(C, G, S, φ, α)"},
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
		α *Arrow[overlapTuple, D],
		category, inMorphisms, maps, cochain Fact,
	) {
		linear := site.SheafMapLinear.Read(maps).AsFact()
		laws := b.Conjuncts(
			b.Simplified(cochain, Fwd(InSiteCechTerms)),
			"α takes sections over the tuples of degree n",
			"α is zero off them",
			"α commutes with pulling a tuple back")
		sections, zeroOff, naturalLaw := laws[0], laws[1], laws[2]
		onTuple := b.Have(
			"at a tuple of degree n the image is a section",
			Statement{
				Binders:    "∀t:prod(num, num → prod(M, M)).",
				Hypotheses: []string{"t ∈ overlap_tuples(C, S, n)"},
				Conclusion: "«image»(t) ∈ G(overlap_source(C, t)).carrier",
			},
			Derive(func(c *Argument) {
				t := c.FixAs[overlapTuple]("t")
				tuple := c.Assume()
				W := c.TermAs[A]("overlap_source(C, t)")
				hom := c.Have(
					"the map of sections over the tuple's object is linear",
					"module_homomorphism(R, F(overlap_source(C, t)), G(overlap_source(C, t)), φ(overlap_source(C, t)))",
					By(tuple, category, OverlapSourceObject.At(C, S, n, t), linear.At(W)))
				c.Show(
					"the image of a section is a section",
					By(
						Normalized,
						tuple,
						CechMapAtDegree.At(C, G, S, φ, n, α, t),
						sections.At(t),
						module_homomorphism.HomIn.Read(hom).AsFact().At(c.TermAs[D]("α(t)"))))
			}))
		offTuple := b.Have(
			"off the tuples of degree n the image is zero",
			Statement{
				Binders:    "∀t:prod(num, num → prod(M, M)).",
				Hypotheses: []string{"t ∉ overlap_tuples(C, S, n)"},
				Conclusion: "«image»(t) = G(overlap_source(C, t)).zero",
			},
			Derive(func(c *Argument) {
				t := c.FixAs[overlapTuple]("t")
				off := c.Assume()
				c.Cases(c.Term("t ∈ overlap_tuples(C, S, fst(t))"))
				c.When(
					"a tuple of another degree: the map sends the zero to the zero",
					func(d *Argument, tuple Fact) {
						W := d.TermAs[A]("overlap_source(C, t)")
						hom := d.Have(
							"the map of sections over the tuple's object is linear",
							"module_homomorphism(R, F(overlap_source(C, t)), G(overlap_source(C, t)), φ(overlap_source(C, t)))",
							By(category, tuple, OverlapSourceObject.At(C, S, d.TermAs[Nat]("fst(t)"), t), linear.At(W)))
						d.Show(
							"the map of sections preserves zero",
							Simp(Fwd(SiteCechMapDef), Fwd(tuple)),
							By(Normalized, off, zeroOff.At(t), module_homomorphism.HomZero.Read(hom)))
					})
				c.Otherwise(
					"no tuple at all: the map takes the target's zero",
					func(d *Argument, inactive Fact) {
						d.Show(
							"the map is zero off the tuples",
							Simp(Fwd(SiteCechMapDef), Fwd(inactive)),
							Basic())
					})
			}))
		natural := b.Have(
			"the image commutes with pulling a tuple back",
			Statement{
				Binders: "∀t:prod(num, num → prod(M, M)). ∀h:M.",
				Hypotheses: []string{
					"t ∈ overlap_tuples(C, S, n)",
					"h ∈ C.morphisms",
					"C.target(h) = overlap_source(C, t)",
				},
				Conclusion: "«image»(overlap_pull(C, t, h)) = res'(h, «image»(t))",
			},
			Derive(func(c *Argument) {
				t, h := c.FixAs[overlapTuple]("t"), c.FixAs[M]("h")
				arrow := c.Assume()
				pulled := c.TermAs[overlapTuple]("overlap_pull(C, t, h)")
				c.Show(
					"the map of sections commutes with the restriction along h",
					By(
						arrow,
						category,
						inMorphisms,
						OverlapPullTuple.At(C, S, n, t, h),
						CechMapAtDegree.At(C, G, S, φ, n, α, t),
						CechMapAtDegree.At(C, G, S, φ, n, α, pulled),
						sections.At(t),
						naturalLaw.At(t, h),
						site.SheafMapNatural.Read(maps).AsFact().At(h, c.TermAs[D]("α(t)"))))
			}))
		b.Show(
			"it takes sections, vanishes off degree n and commutes with pulling back",
			By(
				onTuple,
				offTuple,
				natural,
				InSiteCechTerms.At(C, G, resPrime, S, n, b.TermAs[Fun[overlapTuple, E]]("«image»"))))
	}),
})}

// CechMapLinear — in every degree the map of cochains a map of presheaves
// induces is linear. On the product of the section modules over all tuples
// it is the product of the maps of sections (function_module.IndexedMapHom),
// and it carries the cochains of degree n into those of degree n
// (CechMapTerms), so it restricts to them (module_homomorphism.HomRestrict).
var CechMapLinear = cechMapLinearThm{family.Add(registry.ProofEntry{
	Name: "CechMapLinear",
	Key:  "prop_b62ec545fc76729c",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A, M). " +
			"∀F:(A → module_ops(B, D)). " +
			"∀res:(M → D → D). " +
			"∀G:(A → module_ops(B, E)). " +
			"∀res':(M → E → E). " +
			"∀S:set(M). " +
			"∀φ:(A → D → E). " +
			"∀n:num.",
		Hypotheses: []string{
			"module_site_presheaf(R, C, F, res)",
			"module_site_presheaf(R, C, G, res')",
			"S ⊆ C.morphisms",
			"site_sheaf_map(R, C, F, res, G, res', φ)",
		},
		Conclusion: "module_homomorphism(R, «from», «to», «map»)",
		Abbrev: Abbrev{
			{Name: "from", Text: "complex_module(site_cech_complex(R, C, F, res, S), n)"},
			{Name: "to", Text: "complex_module(site_cech_complex(R, C, G, res', S), n)"},
			{Name: "map", Text: "site_cech_map(C, G, S, φ)"},
			{Name: "all", Text: "{t:prod(num, num → prod(M, M)) | t ∈ overlap_tuples(C, S, fst(t))}"},
			{Name: "target coordinates", Text: "indexed_product_module(«all», " +
				"    λt:prod(num, num → prod(M, M)). G(overlap_source(C, t)))"},
		},
	}, func(
		a *Argument,
		R *Expr[RingOps[B]],
		C *Expr[CategoryOps[A, M]],
		F *Arrow[A, ModuleOps[B, D]],
		res *Arrow2[M, D, D],
		G *Arrow[A, ModuleOps[B, E]],
		resPrime *Arrow2[M, E, E],
		S *Expr[Set[M]],
		φ *Arrow2[A, D, E],
		n *Expr[Nat],
		source, target, inMorphisms, maps Fact,
	) {
		category := a.Have(
			"the base is a category",
			"category(C)",
			By(site.ModulePresheafSets.Read(source), site.SitePresheafDef))
		linear := site.SheafMapLinear.Read(maps).AsFact()
		coordinates := a.Have(
			"over every tuple the map of sections is linear",
			Statement{
				Binders:    "∀t:prod(num, num → prod(M, M)).",
				Hypotheses: []string{"t ∈ «all»"},
				Conclusion: "module_homomorphism(R, " +
					"    F(overlap_source(C, t)), " +
					"    G(overlap_source(C, t)), " +
					"    φ(overlap_source(C, t)))",
			},
			Derive(func(b *Argument) {
				t := b.FixAs[overlapTuple]("t")
				tuple := b.Assume()
				b.Show(
					"the tuple lives over an object",
					BySets(
						tuple,
						category,
						OverlapSourceObject.At(C, S, b.TermAs[Nat]("fst(t)"), t),
						linear.At(b.TermAs[A]("overlap_source(C, t)"))))
			}))
		product := a.Have(
			"the map is the product of the maps of sections",
			"indexed_module_map(«all», "+
				"    λt:prod(num, num → prod(M, M)). G(overlap_source(C, t)), "+
				"    λt:prod(num, num → prod(M, M)). φ(overlap_source(C, t))) = "+
				"«map»",
			Funext(),
			Derive(func(b *Argument) {
				b.FixAs[Fun[overlapTuple, D]]("α")
				b.FixAs[overlapTuple]("t")
				b.Show(
					"both read the map of sections at a tuple and the zero elsewhere",
					Simp(Fwd(function_module.IndexedModuleMapDef), Fwd(SiteCechMapDef)),
					BySets())
			}))
		onProducts := a.Have(
			"on the products over all tuples the map is linear",
			"module_homomorphism(R, «coordinates», «target coordinates», «map»)",
			By(
				product,
				coordinates,
				site.ModulePresheafRing.Read(source),
				function_module.IndexedMapHom.At(R,
					a.TermAs[Set[overlapTuple]]("«all»"),
					a.TermAs[Fun[overlapTuple, ModuleOps[B, D]]](
						"λt:prod(num, num → prod(M, M)). F(overlap_source(C, t))"),
					a.TermAs[Fun[overlapTuple, ModuleOps[B, E]]](
						"λt:prod(num, num → prod(M, M)). G(overlap_source(C, t))"),
					a.TermAs[Fun2[overlapTuple, D, E]]("λt:prod(num, num → prod(M, M)). φ(overlap_source(C, t))"))))
		cochains := a.Have(
			"it carries the cochains of degree n to cochains of degree n",
			Statement{
				Binders:    "∀α:(prod(num, num → prod(M, M)) → D).",
				Hypotheses: []string{"α ∈ site_cech_terms(C, F, res, S, n)"},
				Conclusion: "«map»(α) ∈ site_cech_terms(C, G, res', S, n)",
			},
			By(category, inMorphisms, maps, CechMapTerms))
		a.Show(
			"so it restricts to the cochains of degree n",
			By(
				onProducts,
				cochains,
				SiteCechDegreeModule.At(R, C, F, res, S, n),
				SiteCechDegreeModule.At(R, C, G, resPrime, S, n),
				source,
				target,
				inMorphisms,
				CechDegreeSubmodule.At(R, C, F, res, S, n),
				CechDegreeSubmodule.At(R, C, G, resPrime, S, n),
				module_homomorphism.HomRestrict))
	}),
})}

// CechCochainMap — a map of presheaves of modules induces a cochain map of
// Čech complexes: it is linear in every degree and, applied coordinate by
// coordinate, commutes with deleting an entry of a tuple, so with every
// coface and with their alternating sums (cochain_complex.CofaceCochainMap).
var CechCochainMap = cechCochainMapThm{family.Add(registry.ProofEntry{
	Name: "CechCochainMap",
	Key:  "prop_2ebc0342d28241ff",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A, M). " +
			"∀F:(A → module_ops(B, D)). " +
			"∀res:(M → D → D). " +
			"∀G:(A → module_ops(B, E)). " +
			"∀res':(M → E → E). " +
			"∀S:set(M). " +
			"∀φ:(A → D → E).",
		Hypotheses: []string{
			"module_site_presheaf(R, C, F, res)",
			"module_site_presheaf(R, C, G, res')",
			"S ⊆ C.morphisms",
			"site_sheaf_map(R, C, F, res, G, res', φ)",
		},
		Conclusion: "cochain_map(R, «from», «to», λn:num. «map»)",
		Abbrev: Abbrev{
			{Name: "from", Text: "site_cech_complex(R, C, F, res, S)"},
			{Name: "to", Text: "site_cech_complex(R, C, G, res', S)"},
			{Name: "map", Text: "site_cech_map(C, G, S, φ)"},
			{Name: "target coface", Text: "λn:num. " +
				"λi:num. " +
				"λβ:(prod(num, num → prod(M, M)) → E). " +
				"λt:prod(num, num → prod(M, M)). " +
				"    COND(t ∈ overlap_tuples(C, S, n + 1), β(overlap_delete(t, i)), G(overlap_source(C, t)).zero)"},
		},
	}, func(
		a *Argument,
		R *Expr[RingOps[B]],
		C *Expr[CategoryOps[A, M]],
		F *Arrow[A, ModuleOps[B, D]],
		res *Arrow2[M, D, D],
		G *Arrow[A, ModuleOps[B, E]],
		resPrime *Arrow2[M, E, E],
		S *Expr[Set[M]],
		φ *Arrow2[A, D, E],
		source, target, inMorphisms, maps Fact,
	) {
		category := a.Have(
			"the base is a category",
			"category(C)",
			By(site.ModulePresheafSets.Read(source), site.SitePresheafDef))
		terms := a.Have(
			"the terms of the Čech complex are the cochains",
			"«from».terms = site_cech_terms(C, F, res, S)",
			Simp(Fwd(SiteCechComplexDef), Fwd(chain_complex.ComplexTermsDef)),
			Basic())
		commute := a.Have(
			"the map commutes with each coface",
			Statement{
				Binders: "∀n i:num. ∀u:(prod(num, num → prod(M, M)) → D).",
				Hypotheses: []string{
					"u ∈ «from».terms(n)",
					"i ≤ n + 1",
				},
				Conclusion: "«map»(«coface»(n, i, u)) = «target coface»(n, i, «map»(u))",
			},
			Derive(func(b *Argument) {
				n, i := b.FixAs[Nat]("n"), b.FixAs[Nat]("i")
				u := b.FixAs[Fun[overlapTuple, D]]("u")
				ranges := b.Assume()
				next := b.TermAs[Nat]("n + 1")
				cochain := b.Have(
					"u is a cochain of degree n",
					"u ∈ site_cech_terms(C, F, res, S, n)",
					By(ranges, terms))
				coface := b.TermAs[Fun[overlapTuple, D]]("«coface»(n, i, u)")
				b.Do(Funext())
				t := b.FixAs[overlapTuple]("t")
				b.Cases(b.Term("t ∈ overlap_tuples(C, S, n + 1)"))
				b.When(
					"at a tuple of degree n + 1 both sides map u at the face",
					func(c *Argument, tuple Fact) {
						c.Show(
							"the face lives over the same object",
							By(
								tuple,
								CechMapAtDegree.At(C, G, S, φ, next, coface, t),
								OverlapFaceTuple.At(C, S, n, i, t),
								CechMapAtDegree.At(C, G, S, φ, n, u, c.TermAs[overlapTuple]("overlap_delete(t, i)"))))
					})
				b.Otherwise(
					"off the tuples of degree n + 1 both sides are zero",
					func(c *Argument, off Fact) {
						c.Show(
							"the image of a cochain of degree n + 1 vanishes there",
							By(
								off,
								c.Have(
									"the image of the coface is a cochain of degree n + 1",
									"«map»(«coface»(n, i, u)) ∈ site_cech_terms(C, G, res', S, n + 1)",
									By(
										category,
										inMorphisms,
										maps,
										cochain,
										CechCofaceCochain.At(C, F, res, S, n, i, u),
										CechMapTerms.At(R, C, F, res, G, resPrime, S, φ, next, coface))),
								InSiteCechTerms.At(
									C, G, resPrime, S, next, c.TermAs[Fun[overlapTuple, E]]("«map»(«coface»(n, i, u))"))))
					})
			}))
		a.Show(
			"a linear map commuting with every coface is a cochain map",
			By(
				a.Have(
					"the cofaces of F are linear",
					Statement{
						Binders:    "∀n i:num.",
						Hypotheses: []string{"i ≤ n + 1"},
						Conclusion: "module_homomorphism(R, " +
							"    complex_module(«from», n), " +
							"    complex_module(«from», n + 1), " +
							"    «coface»(n, i))",
					},
					By(source, inMorphisms, CechCofaceLinear)),
				a.Have(
					"the map is linear in every degree",
					"∀n:num. module_homomorphism(R, complex_module(«from», n), complex_module(«to», n), «map»)",
					By(source, target, inMorphisms, maps, CechMapLinear)),
				commute,
				a.Have(
					"the differential of F is the alternating sum of its cofaces",
					Statement{
						Binders:    "∀n:num. ∀u:(prod(num, num → prod(M, M)) → D).",
						Hypotheses: []string{"u ∈ «from».terms(n)"},
						Conclusion: "«from».d(n, u) = " +
							"module_sum(«from».add, " +
							"    «from».zero, " +
							"    0 .. n + 1, " +
							"    λi:num. «from».smul(alternating_sign(R.one, R.neg, i), «coface»(n, i, u)))",
					},
					By(source, inMorphisms, CechDifferentialAlternating)),
				a.Have(
					"so is the differential of G",
					Statement{
						Binders:    "∀n:num. ∀v:(prod(num, num → prod(M, M)) → E).",
						Hypotheses: []string{"v ∈ «to».terms(n)"},
						Conclusion: "«to».d(n, v) = " +
							"module_sum(«to».add, " +
							"    «to».zero, " +
							"    0 .. n + 1, " +
							"    λi:num. «to».smul(alternating_sign(R.one, R.neg, i), «target coface»(n, i, v)))",
					},
					By(target, inMorphisms, CechDifferentialAlternating)),
				cochain_complex.CofaceCochainMap.At(R,
					a.TermAs[chain_complex.ComplexOps[B, Fun[overlapTuple, D]]]("«from»"),
					a.TermAs[chain_complex.ComplexOps[B, Fun[overlapTuple, E]]]("«to»"),
					a.TermAs[Fun3[Nat, Nat, Fun[overlapTuple, D], Fun[overlapTuple, D]]]("«coface»"),
					a.TermAs[Fun3[Nat, Nat, Fun[overlapTuple, E], Fun[overlapTuple, E]]]("«target coface»"),
					a.TermAs[Fun2[Nat, Fun[overlapTuple, D], Fun[overlapTuple, E]]]("λn:num. «map»"))))
	}),
})}
