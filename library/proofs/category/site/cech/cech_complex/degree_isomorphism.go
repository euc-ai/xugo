// degree_isomorphism.go — a map of presheaves of modules acts on Čech
// cochains degree by degree, value by value. Injective components give an
// injective map of cochains; where every value of a cochain of the target
// has a preimage section, the preimages are again a cochain, so an
// isomorphism of presheaves gives a bijection of cochains in every degree.

package cech_complex

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/category/site/site"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/registry"
)

// CechDegreeMapInjective — a family of maps injective on the sections over
// the source of every tuple of degree n is injective on Čech cochains of
// degree n: two cochains with the same image agree at every tuple.
var CechDegreeMapInjective = cechDegreeMapInjectiveThm{family.Add(registry.ProofEntry{
	Name: "CechDegreeMapInjective",
	Key:  "prop_e6a6a44f4bda7789",
	Build: family.Theorem(Statement{
		Binders: "∀C:category_ops(A, M). " +
			"∀F:(A → module_ops(B, D)). " +
			"∀res:(M → D → D). " +
			"∀G:(A → module_ops(B, E)). " +
			"∀S:set(M). " +
			"∀φ:(A → D → E). " +
			"∀n:num.",
		Hypotheses: []string{
			"∀t:prod(num, num → prod(M, M)). " +
				"    t ∈ overlap_tuples(C, S, n) ⇒ " +
				"    injective_on(F(overlap_source(C, t)).carrier, φ(overlap_source(C, t)))",
		},
		Conclusion: "injective_on(site_cech_terms(C, F, res, S, n), site_cech_map(C, G, S, φ))",
	}, func(
		a *Argument,
		C *Expr[CategoryOps[A, M]],
		F *Arrow[A, ModuleOps[B, D]],
		res *Arrow2[M, D, D],
		G *Arrow[A, ModuleOps[B, E]],
		S *Expr[Set[M]],
		φ *Arrow2[A, D, E],
		n *Expr[Nat],
		injective Fact,
	) {
		a.Show(
			"cochains with the same image agree at every tuple",
			Simp(Fwd(functions.InjectiveOnDef)),
			Derive(func(b *Argument) {
				u, v := b.FixAs[Fun[overlapTuple, D]]("u"), b.FixAs[Fun[overlapTuple, D]]("v")
				given := b.Assume()
				uLaws, vLaws := InSiteCechTerms.At(C, F, res, S, n, u), InSiteCechTerms.At(C, F, res, S, n, v)
				b.Show(
					"compare the two cochains value by value",
					Funext(),
					Derive(func(c *Argument) {
						t := c.FixAs[overlapTuple]("t")
						c.Cases(c.Term("t ∈ overlap_tuples(C, S, n)"))
						c.When(
							"at a tuple of degree n the component identifies the values",
							func(d *Argument, active Fact) {
								sections := d.Have(
									"both values are sections over the source of t",
									"u(t) ∈ F(overlap_source(C, t)).carrier ∧ v(t) ∈ F(overlap_source(C, t)).carrier",
									By(given, active, uLaws, vLaws))
								images := d.Have(
									"the component sends the two values to one section",
									"φ(overlap_source(C, t), u(t)) = φ(overlap_source(C, t), v(t))",
									By(given, active, CechMapAtDegree.At(C, G, S, φ, n, u, t), CechMapAtDegree.At(C, G, S, φ, n, v, t)))
								component := d.Unfolded(GroupPremises(active, injective.At(t)), functions.InjectiveOnDef)
								d.Show(
									"the component is injective",
									By(sections, images, component.At(d.TermAs[D]("u(t)"), d.TermAs[D]("v(t)"))))
							})
						c.Otherwise(
							"off the tuples both cochains are zero",
							func(d *Argument, off Fact) {
								d.Show(
									"both values are the zero section",
									By(off, given, uLaws, vLaws))
							})
					}))
			}))
	}),
})}

// CechDegreeUniqueLift — a cochain of G whose value at every tuple has a
// preimage section, under a map of presheaves injective over the tuples,
// is the image of a cochain of F: the preimages are natural because their
// restrictions have the same image as the preimages of the restrictions.
var CechDegreeUniqueLift = cechDegreeUniqueLiftThm{family.Add(registry.ProofEntry{
	Name: "CechDegreeUniqueLift",
	Key:  "prop_eb14f48faf2e1420",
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
			"∀β:(prod(num, num → prod(M, M)) → E).",
		Hypotheses: []string{
			"module_site_presheaf(R, C, F, res)",
			"S ⊆ C.morphisms",
			"site_sheaf_map(R, C, F, res, G, res', φ)",
			"∀t:prod(num, num → prod(M, M)). " +
				"    t ∈ overlap_tuples(C, S, n) ⇒ " +
				"    injective_on(F(overlap_source(C, t)).carrier, φ(overlap_source(C, t)))",
			"β ∈ site_cech_terms(C, G, res', S, n)",
			"∀t:prod(num, num → prod(M, M)). " +
				"    t ∈ overlap_tuples(C, S, n) ⇒ " +
				"    ∃s:D. s ∈ F(overlap_source(C, t)).carrier ∧ φ(overlap_source(C, t), s) = β(t)",
		},
		Conclusion: "∃u:(prod(num, num → prod(M, M)) → D). " +
			"    u ∈ site_cech_terms(C, F, res, S, n) ∧ «map»(u) = β",
		Abbrev: Abbrev{
			{Name: "map", Text: "site_cech_map(C, G, S, φ)"},
			{Name: "u", Text: "λt:prod(num, num → prod(M, M)). " +
				"    COND(t ∈ overlap_tuples(C, S, n), " +
				"        (εs:D. s ∈ F(overlap_source(C, t)).carrier ∧ φ(overlap_source(C, t), s) = β(t)), " +
				"        F(overlap_source(C, t)).zero)"},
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
		β *Arrow[overlapTuple, E],
		presheaf, arrows, maps, injective, cochain, preimages Fact,
	) {
		sections := site.ModulePresheafSets.Read(presheaf).AsFact()
		laws := b.Conjuncts(
			b.Unfolded(sections, site.SitePresheafDef),
			"the category",
			"restriction carries sections",
			"the identity restricts trivially",
			"restrictions compose")
		siteCategory, restrictionCloses := laws[0], laws[1]
		natural := site.SheafMapNatural.Read(maps).AsFact()
		βLaws := InSiteCechTerms.At(C, G, resPrime, S, n, β)
		local := b.Have(
			"at each tuple the chosen value is a preimage section",
			Statement{
				Binders: "∀t:prod(num, num → prod(M, M)).",
				Hypotheses: []string{
					"t ∈ overlap_tuples(C, S, n)",
				},
				Conclusion: "«u»(t) ∈ F(overlap_source(C, t)).carrier ∧ φ(overlap_source(C, t), «u»(t)) = β(t)",
			},
			Derive(func(c *Argument) {
				t := c.FixAs[overlapTuple]("t")
				in := c.Assume()
				c.Show(
					"read the chosen preimage",
					Simp(Fwd(in)),
					By(HilbertDenoted, in, preimages.At(t)))
			}))
		off := b.Have(
			"off the tuples the chosen family is zero",
			Statement{
				Binders: "∀t:prod(num, num → prod(M, M)).",
				Hypotheses: []string{
					"t ∉ overlap_tuples(C, S, n)",
				},
				Conclusion: "«u»(t) = F(overlap_source(C, t)).zero",
			},
			Derive(func(c *Argument) {
				c.FixAs[overlapTuple]("t")
				c.Show(
					"read the inactive branch",
					Simp(Fwd(c.Assume())),
					Basic())
			}))
		pulled := b.Have(
			"the chosen preimages commute with the restrictions",
			Statement{
				Binders: "∀t:prod(num, num → prod(M, M)). ∀k:M.",
				Hypotheses: []string{
					"t ∈ overlap_tuples(C, S, n)",
					"k ∈ C.morphisms",
					"C.target(k) = overlap_source(C, t)",
				},
				Conclusion: "«u»(overlap_pull(C, t, k)) = res(k, «u»(t))",
			},
			Derive(func(c *Argument) {
				t, k := c.FixAs[overlapTuple]("t"), c.FixAs[M]("k")
				in := c.Assume()
				p := c.TermAs[overlapTuple]("overlap_pull(C, t, k)")
				u := c.TermAs[D]("«u»(t)")
				tuple := c.Have(
					"the pulled tuple has degree n and lives over the source of k",
					"overlap_pull(C, t, k) ∈ overlap_tuples(C, S, n) ∧ "+
						"overlap_source(C, overlap_pull(C, t, k)) = C.source(k)",
					By(in, arrows, siteCategory, OverlapPullTuple.At(C, S, n, t, k)))
				same := c.Have(
					"both sections over the source of k have the image of β there",
					"«u»(overlap_pull(C, t, k)) ∈ F(C.source(k)).carrier ∧ "+
						"res(k, «u»(t)) ∈ F(C.source(k)).carrier ∧ "+
						"φ(C.source(k), «u»(overlap_pull(C, t, k))) = φ(C.source(k), res(k, «u»(t)))",
					By(
						Normalized,
						in,
						tuple,
						cochain,
						local.At(t),
						local.At(p),
						restrictionCloses.At(k, u),
						natural.At(k, u),
						βLaws))
				component := c.Unfolded(GroupPremises(tuple, injective.At(p)), functions.InjectiveOnDef)
				c.Show(
					"the component over the source of k is injective",
					By(
						tuple,
						same,
						component.At(c.TermAs[D]("«u»(overlap_pull(C, t, k))"), c.TermAs[D]("res(k, «u»(t))"))))
			}))
		u := b.TermAs[Fun[overlapTuple, D]]("«u»")
		uIn := b.Have(
			"the chosen preimages are a cochain of degree n",
			"«u» ∈ site_cech_terms(C, F, res, S, n)",
			By(local, off, pulled, InSiteCechTerms.At(C, F, res, S, n, u)))
		image := b.TermAs[Fun[overlapTuple, E]]("«map»(«u»)")
		imageIn := b.Have(
			"its image is a cochain of G",
			"«map»(«u») ∈ site_cech_terms(C, G, res', S, n)",
			By(siteCategory, arrows, maps, uIn, CechMapTerms.At(R, C, F, res, G, resPrime, S, φ, n, u)))
		b.Take(u)
		b.Show(
			"the image of the preimages is β",
			SplitConj(
				Case(
					"the preimages are a cochain",
					By(uIn)),
				Case(
					"the image recovers β at every tuple",
					Funext(),
					Derive(func(c *Argument) {
						t := c.FixAs[overlapTuple]("t")
						c.Cases(c.Term("t ∈ overlap_tuples(C, S, n)"))
						c.When(
							"at a tuple of degree n the preimage maps to the value of β",
							func(d *Argument, in Fact) {
								d.Show(
									"read the chosen section's image",
									By(in, local.At(t), CechMapAtDegree.At(C, G, S, φ, n, u, t)))
							})
						c.Otherwise(
							"off the tuples both cochains are zero",
							func(d *Argument, out Fact) {
								d.Show(
									"both values are the zero section",
									By(out, cochain, imageIn, βLaws, InSiteCechTerms.At(C, G, resPrime, S, n, image)))
							})
					}))))
	}),
})}

// CechDegreeMapBijection — an isomorphism of presheaves of modules induces,
// in every degree, a bijection from the Čech cochains of F onto those of G:
// it is injective because its components are, and onto because the
// preimages of the values of a cochain of G form a cochain of F.
var CechDegreeMapBijection = cechDegreeMapBijectionThm{family.Add(registry.ProofEntry{
	Name: "CechDegreeMapBijection",
	Key:  "prop_3134f6340a761605",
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
			"S ⊆ C.morphisms",
			"site_sheaf_isomorphism(R, C, F, res, G, res', φ)",
		},
		Conclusion: "injective_on(«cochains», «map») ∧ " +
			"image(«map», «cochains») = site_cech_terms(C, G, res', S, n)",
		Abbrev: Abbrev{
			{Name: "cochains", Text: "site_cech_terms(C, F, res, S, n)"},
			{Name: "map", Text: "site_cech_map(C, G, S, φ)"},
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
		presheaf, arrows, iso Fact,
	) {
		category := b.Have(
			"the base is a category",
			"category(C)",
			By(site.ModulePresheafSets.Read(presheaf), site.SitePresheafDef))
		maps := site.SheafIsomorphismMap.Read(iso)
		components := site.SheafIsomorphismComponent.Read(iso).AsFact()
		isomorphic := b.Have(
			"over the source of every tuple of degree n the component is an isomorphism",
			Statement{
				Binders: "∀t:prod(num, num → prod(M, M)).",
				Hypotheses: []string{
					"t ∈ overlap_tuples(C, S, n)",
				},
				Conclusion: "injective_on(F(overlap_source(C, t)).carrier, φ(overlap_source(C, t))) ∧ " +
					"image(φ(overlap_source(C, t)), F(overlap_source(C, t)).carrier) = G(overlap_source(C, t)).carrier",
			},
			Derive(func(c *Argument) {
				t := c.FixAs[overlapTuple]("t")
				in := c.Assume()
				W := c.TermAs[A]("overlap_source(C, t)")
				c.Show(
					"read the isomorphism over the source of t",
					By(
						category,
						in,
						OverlapSourceObject.At(C, S, n, t),
						components.At(W),
						module_homomorphism.ModuleIsomorphismDef.At(
							R, F.Apply(W), G.Apply(W), c.TermAs[Fun[D, E]]("φ(overlap_source(C, t))"))))
			}))
		injective := b.Have(
			"the map of cochains is injective",
			"injective_on(«cochains», «map»)",
			By(isomorphic, CechDegreeMapInjective.At(C, F, res, G, S, φ, n)))
		cochains := b.TermAs[Set[Fun[overlapTuple, D]]]("«cochains»")
		forward := b.TermAs[Fun[Fun[overlapTuple, D], Fun[overlapTuple, E]]]("«map»")
		into := b.Have(
			"the map sends cochains of F to cochains of G",
			"image(«map», «cochains») ⊆ site_cech_terms(C, G, res', S, n)",
			Simp(Fwd(set_image.ImageSubsetIff)),
			Derive(func(c *Argument) {
				α := c.FixAs[Fun[overlapTuple, D]]("α")
				c.Show(
					"the image is a cochain",
					By(category, arrows, maps, c.Assume(), CechMapTerms.At(R, C, F, res, G, resPrime, S, φ, n, α)))
			}))
		onto := b.Have(
			"every cochain of G is the image of a cochain of F",
			"site_cech_terms(C, G, res', S, n) ⊆ image(«map», «cochains»)",
			Simp(Fwd(set_basic.SubsetDef)),
			Derive(func(c *Argument) {
				β := c.FixAs[Fun[overlapTuple, E]]("β")
				cochain := c.Assume()
				values := c.Have(
					"each value of β has a preimage section",
					Statement{
						Binders: "∀t:prod(num, num → prod(M, M)).",
						Hypotheses: []string{
							"t ∈ overlap_tuples(C, S, n)",
						},
						Conclusion: "∃s:D. s ∈ F(overlap_source(C, t)).carrier ∧ φ(overlap_source(C, t), s) = β(t)",
					},
					Derive(func(d *Argument) {
						t := d.FixAs[overlapTuple]("t")
						in := d.Assume()
						f := d.TermAs[Fun[D, E]]("φ(overlap_source(C, t))")
						s := d.TermAs[Set[D]]("F(overlap_source(C, t)).carrier")
						d.Show(
							"the component is onto the sections of G",
							By(
								in,
								cochain,
								isomorphic.At(t),
								InSiteCechTerms.At(C, G, resPrime, S, n, β),
								set_image.ExistsInImage.At(f, s, d.TermAs[Fun[E, Bool]]("λy:E. y = β(t)"))))
					}))
				c.Show(
					"the preimages form a cochain mapping to β",
					By(
						presheaf,
						arrows,
						maps,
						isomorphic,
						cochain,
						values,
						CechDegreeUniqueLift.At(R, C, F, res, G, resPrime, S, φ, n, β),
						set_image.ExistsInImage.At(
							forward,
							cochains,
							c.TermAs[Fun[Fun[overlapTuple, E], Bool]]("λy:(prod(num, num → prod(M, M)) → E). y = β"))))
			}))
		b.Show(
			"both halves of the bijection",
			By(
				injective,
				into,
				onto,
				set_order.SubsetAntisym.At(
					b.TermAs[Set[Fun[overlapTuple, E]]]("image(«map», «cochains»)"),
					b.TermAs[Set[Fun[overlapTuple, E]]]("site_cech_terms(C, G, res', S, n)"))))
	}),
})}
