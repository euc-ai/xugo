// refinement_cochain_map.go — the map of Čech complexes a refinement
// induces. A refinement ρ of S by S' sends a tuple of S' to the tuple of S
// whose entries are the chosen factorizations: the object it lives over
// does not change, and refining commutes with deleting an entry and with
// pulling back. Reading a cochain at the refined tuples is therefore
// linear and commutes with every coface, so it is a cochain map; the
// prism (refinement_prism.go) makes any two refinements homotopic, and on
// first cohomology a covering refinement is injective
// (first_refinement_injective.go).

package cech_refinement

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/chain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/cochain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/function_module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/category/category"
	"github.com/euc-ai/xugo/library/proofs/category/site/cech/cech_complex"
	"github.com/euc-ai/xugo/library/proofs/category/site/site"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// OverlapRefineDelete — refining a face of a tuple of positive degree is
// taking the same face of its refinement: both keep the entries other than
// the i-th, each refined, and the degree drops by one on both sides.
var OverlapRefineDelete = overlapRefineDeleteThm{family.Add(registry.ProofEntry{
	Name: "OverlapRefineDelete",
	Key:  "prop_14e3d9c3edddfcc9",
	Build: family.Theorem(Statement{
		Binders: "∀C:category_ops(A, M). ∀ρ:(M → prod(M, M)). ∀t:prod(num, num → prod(M, M)). ∀i:num.",
		Hypotheses: []string{
			"0 < fst(t)",
		},
		Conclusion: "overlap_refine(C, ρ, overlap_delete(t, i)) = " +
			"overlap_delete(overlap_refine(C, ρ, t), i)",
	}, func(
		a *Argument,
		C *Expr[CategoryOps[A, M]],
		ρ *Arrow[M, Prod[M, M]],
		t *Expr[overlapTuple],
		i *Expr[Nat],
		positive Fact,
	) {
		a.Show(
			"both sides keep the entries other than the i-th, each refined",
			Simp(
				Fwd(OverlapRefineDef),
				Fwd(cech_complex.OverlapDeleteDef),
				Fwd(pairs.Fst),
				Fwd(pairs.Snd),
				Fwd(pairs.PairEq)),
			SplitConj(
				Case(
					"the degree drops by one on both sides",
					Refl()),
				Case(
					"each remaining entry is refined the same way",
					Funext(),
					Derive(func(b *Argument) {
						b.FixAs[Nat]("j")
						b.Cases(b.Term("j < fst(t)"))
						b.When(
							"an entry below the degree",
							func(c *Argument, below Fact) {
								c.Show(
									"both refine the shifted entry of t",
									ByArith(below, positive))
							})
						b.Otherwise(
							"an entry at or past the degree",
							func(c *Argument, past Fact) {
								c.Show(
									"both entries are junk",
									ByArith(past, positive))
							})
					}))))
	}),
})}

// OverlapRefinePull — refining a tuple pulled back along h is pulling back
// its refinement along h: the members are read the same way, and each refined
// leg composed with h regroups by associativity, h ending at the tuple's object
// where every leg starts.
var OverlapRefinePull = overlapRefinePullThm{family.Add(registry.ProofEntry{
	Name: "OverlapRefinePull",
	Key:  "prop_3165138f9bf58f2e",
	Build: family.Theorem(Statement{
		Binders: "∀C:category_ops(A, M). " +
			"∀S S':set(M). " +
			"∀ρ:(M → prod(M, M)). " +
			"∀n:num. " +
			"∀t:prod(num, num → prod(M, M)). " +
			"∀h:M.",
		Hypotheses: []string{
			"category(C)",
			"site_refinement(C, S, S', ρ)",
			"t ∈ overlap_tuples(C, S', n)",
			"h ∈ C.morphisms",
			"C.target(h) = overlap_source(C, t)",
		},
		Conclusion: "overlap_refine(C, ρ, overlap_pull(C, t, h)) = " +
			"overlap_pull(C, overlap_refine(C, ρ, t), h)",
		Abbrev: Abbrev{
			{Name: "f", Text: "λj:num. fst(snd(t, j))"},
			{Name: "g", Text: "λj:num. snd(snd(t, j))"},
			{Name: "k", Text: "λj:num. snd(ρ(«f»(j)))"},
		},
	}, func(
		b *Argument,
		C *Expr[CategoryOps[A, M]],
		S, SPrime *Expr[Set[M]],
		ρ *Arrow[M, Prod[M, M]],
		n *Expr[Nat],
		t *Expr[overlapTuple],
		h *Expr[M],
		given Fact,
	) {
		a := b.Conjuncts(
			given,
			"the category",
			"the refinement",
			"the overlap tuple",
			"the precomposing arrow",
			"the target of the arrow")
		tuple := b.Conjuncts(
			b.Unfolded(a[2], cech_complex.OverlapTuplesDef),
			"the degree",
			"the entries",
			"the padding")
		refinement := b.Unfolded(a[1], site.SiteRefinementDef)
		assoc := category.Assoc.Read(a[0]).AsFact()
		proj := pairs.Snd.Inst(TypeBinder.BindA[Nat](), TypeBinder.BindB[Fun[Nat, Prod[M, M]]]())
		rules := Simp(
			Fwd(OverlapRefineDef),
			Fwd(cech_complex.OverlapPullDef),
			Fwd(pairs.PairEq),
			Fwd(pairs.Fst),
			Fwd(proj),
			Fwd(tuple[0]))
		b.Do(rules, SplitConj(
			Case(
				"the degree does not change",
				Refl()),
			Case(
				"each entry is the same composite",
				Funext(),
				Derive(func(c *Argument) {
					j := c.FixAs[Nat]("j")
					c.Cases(c.Term("j ≤ n"))
					c.When(
						"a valid index",
						func(d *Argument, inside Fact) {
							f := d.TermAs[M]("«f»(j)")
							g, k := d.TermAs[M]("«g»(j)"), d.TermAs[M]("«k»(j)")
							eq := d.Have(
								"the two successive compositions associate",
								"C.compose(«k»(j), C.compose(«g»(j), h)) = C.compose(C.compose(«k»(j), «g»(j)), h)",
								By(
									inside,
									a[3],
									a[4],
									tuple[1].At(j),
									refinement.At(f),
									cech_complex.OverlapSourceDef.At(C, t),
									assoc.At(h, g, k)))
							d.Show(
								"the two legs have the same composite",
								Simp(Fwd(inside), Fwd(pairs.Fst), Fwd(pairs.Snd)),
								By(eq))
						})
					c.Otherwise(
						"past the degree",
						func(d *Argument, outside Fact) {
							d.Show(
								"both padded entries are junk",
								Simp(Fwd(outside)),
								Basic())
						})
				})),
		))
	}),
})}

// CechReadingLinear — reading cochains at a map φ of tuples is linear when
// the reading lands in the cochains and φ carries a tuple of degree n of S' to
// a tuple of degree m of S over an object with the same sections. Into the
// product over all tuples the reading is the family of evaluations at φ(t),
// each linear into the sections over φ(t), which are those over t; it lands
// in the cochains, a submodule of that product.
var CechReadingLinear = cechReadingLinearThm{family.Add(registry.ProofEntry{
	Name: "CechReadingLinear",
	Key:  "prop_73cfe31286965311",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A, M). " +
			"∀F:(A → module_ops(B, D)). " +
			"∀res:(M → D → D). " +
			"∀S S':set(M). " +
			"∀m n:num. " +
			"∀φ:(prod(num, num → prod(M, M)) → prod(num, num → prod(M, M))).",
		Hypotheses: []string{
			"module_site_presheaf(R, C, F, res)",
			"S ⊆ C.morphisms",
			"S' ⊆ C.morphisms",
			"∀t:prod(num, num → prod(M, M)). " +
				"    t ∈ overlap_tuples(C, S', n) ⇒ " +
				"    φ(t) ∈ overlap_tuples(C, S, m) ∧ F(overlap_source(C, φ(t))) = F(overlap_source(C, t))",
			"∀α:(prod(num, num → prod(M, M)) → D). " +
				"    α ∈ site_cech_terms(C, F, res, S, m) ⇒ «read at φ»(α) ∈ site_cech_terms(C, F, res, S', n)",
		},
		Conclusion: "module_homomorphism(R, " +
			"    complex_module(site_cech_complex(R, C, F, res, S), m), " +
			"    complex_module(site_cech_complex(R, C, F, res, S'), n), " +
			"    «read at φ»)",
		Abbrev: Abbrev{
			{Name: "read at φ", Text: "λα:(prod(num, num → prod(M, M)) → D). λt:prod(num, num → prod(M, M)). " +
				"    COND(t ∈ overlap_tuples(C, S', n), α(φ(t)), F(overlap_source(C, t)).zero)"},
			{Name: "all'", Text: "{t:prod(num, num → prod(M, M)) | t ∈ overlap_tuples(C, S', fst(t))}"},
		},
	}, func(
		a *Argument,
		R *Expr[RingOps[B]],
		C *Expr[CategoryOps[A, M]],
		F *Arrow[A, ModuleOps[B, D]],
		res *Arrow2[M, D, D],
		S, SPrime *Expr[Set[M]],
		m, n *Expr[Nat],
		φ *Arrow[overlapTuple, overlapTuple],
		presheaf, inMorphisms, inMorphismsPrime, tuples, cochains Fact,
	) {
		evaluations := a.Have(
			"at a tuple of degree n the coordinate is evaluation at φ(t), linear into the sections over t",
			Statement{
				Binders: "∀t:prod(num, num → prod(M, M)).",
				Hypotheses: []string{
					"t ∈ overlap_tuples(C, S', n)",
				},
				Conclusion: "module_homomorphism(R, " +
					"    complex_module(site_cech_complex(R, C, F, res, S), m), " +
					"    F(overlap_source(C, t)), " +
					"    λα:(prod(num, num → prod(M, M)) → D). α(φ(t)))",
			},
			Derive(func(b *Argument) {
				t := b.FixAs[overlapTuple]("t")
				tuple := b.Assume()
				b.Show(
					"φ(t) is a tuple of degree m over an object with the sections over t",
					By(
						tuple,
						tuples.At(t),
						presheaf,
						inMorphisms,
						cech_complex.CechEvaluationLinear.At(R, C, F, res, S, m, b.TermAs[overlapTuple]("φ(t)"))))
			}))
		coordinates := a.Have(
			"over every tuple the sections form a module",
			"∀t:prod(num, num → prod(M, M)). t ∈ «all'» ⇒ module_on(R, F(overlap_source(C, t)))",
			Derive(func(b *Argument) {
				t := b.FixAs[overlapTuple]("t")
				tuple := b.Assume()
				b.Show(
					"the tuple lives over an object",
					BySets(tuple, cech_complex.CechCoordinateModule.At(R, C, F, res, SPrime, t), presheaf))
			}))
		inclusion := a.Have(
			"the tuples of degree n are among all tuples",
			"overlap_tuples(C, S', n) ⊆ «all'»",
			Simp(Fwd(set_basic.SubsetDef)),
			Derive(func(b *Argument) {
				t := b.FixAs[overlapTuple]("t")
				tuple := b.Assume()
				b.Show(
					"a tuple records its degree",
					BySets(
						tuple,
						b.Have(
							"the tuple records its degree",
							"fst(t) = n",
							By(tuple, cech_complex.InOverlapTuples.At(C, SPrime, n, t)))))
			}))
		ambient := a.Have(
			"into the product over all tuples the map is linear",
			"module_homomorphism(R, "+
				"    complex_module(site_cech_complex(R, C, F, res, S), m), "+
				"    indexed_product_module(«all'», λt:prod(num, num → prod(M, M)). F(overlap_source(C, t))), "+
				"    «read at φ»)",
			By(
				presheaf,
				inMorphisms,
				evaluations,
				coordinates,
				inclusion,
				cech_complex.CechDegreeModuleOn.At(R, C, F, res, S, m),
				function_module.IndexedFamilyHom.At(R,
					a.TermAs[ModuleOps[B, Fun[overlapTuple, D]]](
						"complex_module(site_cech_complex(R, C, F, res, S), m)"),
					a.TermAs[Set[overlapTuple]]("«all'»"),
					a.TermAs[Set[overlapTuple]]("overlap_tuples(C, S', n)"),
					a.TermAs[Fun[overlapTuple, ModuleOps[B, D]]](
						"λt:prod(num, num → prod(M, M)). F(overlap_source(C, t))"),
					a.TermAs[Fun2[overlapTuple, Fun[overlapTuple, D], D]](
						"λt:prod(num, num → prod(M, M)). λα:(prod(num, num → prod(M, M)) → D). α(φ(t))"))))
		a.Show(
			"and it lands in the cochains of degree n",
			By(
				ambient,
				presheaf,
				inMorphismsPrime,
				cochains,
				cech_complex.SiteCechDegreeModule.At(R, C, F, res, S, m),
				cech_complex.SiteCechDegreeModule.At(R, C, F, res, SPrime, n),
				cech_complex.CechDegreeSubmodule.At(R, C, F, res, SPrime, n),
				module_homomorphism.HomCorestrict))
	}),
})}

// cechTupleMapLinear — reading cochains at a map φ of tuples is linear.
// When φ carries the tuples of degree n of S' to tuples of degree m of S
// over the same object and commutes with pulling a tuple back, the map
// α ↦ (t ↦ α(φ(t)) on the tuples of degree n, zero elsewhere) carries the
// cochains of degree m on S to cochains of degree n on S', natural because
// φ commutes with pulling back, and so linearly (CechReadingLinear). The
// refinement maps and the faces of the prism are of this form.
var cechTupleMapLinear = cechTupleMapLinearThm{family.Add(registry.ProofEntry{
	Name: "cechTupleMapLinear",
	Key:  "prop_838d3e04a9a0a0c3",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A, M). " +
			"∀F:(A → module_ops(B, D)). " +
			"∀res:(M → D → D). " +
			"∀S S':set(M). " +
			"∀m n:num. " +
			"∀φ:(prod(num, num → prod(M, M)) → prod(num, num → prod(M, M))).",
		Hypotheses: []string{
			"module_site_presheaf(R, C, F, res)",
			"S ⊆ C.morphisms",
			"S' ⊆ C.morphisms",
			"∀t:prod(num, num → prod(M, M)). " +
				"    t ∈ overlap_tuples(C, S', n) ⇒ " +
				"    φ(t) ∈ overlap_tuples(C, S, m) ∧ overlap_source(C, φ(t)) = overlap_source(C, t)",
			"∀t:prod(num, num → prod(M, M)). ∀h:M. " +
				"    t ∈ overlap_tuples(C, S', n) ∧ h ∈ C.morphisms ∧ C.target(h) = overlap_source(C, t) ⇒ " +
				"    φ(overlap_pull(C, t, h)) = overlap_pull(C, φ(t), h)",
		},
		Conclusion: "module_homomorphism(R, " +
			"    complex_module(site_cech_complex(R, C, F, res, S), m), " +
			"    complex_module(site_cech_complex(R, C, F, res, S'), n), " +
			"    «read at φ»)",
		Abbrev: Abbrev{
			{Name: "read at φ", Text: "λα:(prod(num, num → prod(M, M)) → D). λt:prod(num, num → prod(M, M)). " +
				"    COND(t ∈ overlap_tuples(C, S', n), α(φ(t)), F(overlap_source(C, t)).zero)"},
		},
	}, func(
		a *Argument,
		R *Expr[RingOps[B]],
		C *Expr[CategoryOps[A, M]],
		F *Arrow[A, ModuleOps[B, D]],
		res *Arrow2[M, D, D],
		S, SPrime *Expr[Set[M]],
		m, n *Expr[Nat],
		φ *Arrow[overlapTuple, overlapTuple],
		presheaf, inMorphisms, inMorphismsPrime, tuples, pullbacks Fact,
	) {
		category := a.Have(
			"the base is a category",
			"category(C)",
			By(site.ModulePresheafSets.Read(presheaf), site.SitePresheafDef))
		cochains := a.Have(
			"a cochain of degree m on S, read at φ, is a cochain of degree n on S'",
			Statement{
				Binders: "∀α:(prod(num, num → prod(M, M)) → D).",
				Hypotheses: []string{
					"α ∈ site_cech_terms(C, F, res, S, m)",
				},
				Conclusion: "«read at φ»(α) ∈ site_cech_terms(C, F, res, S', n)",
			},
			Derive(func(b *Argument) {
				b.FixAs[Fun[overlapTuple, D]]("α")
				laws := b.Conjuncts(
					b.Simplified(b.Assume(), Fwd(cech_complex.InSiteCechTerms)),
					"α takes sections over the tuples of degree m",
					"α is zero off them",
					"α commutes with pulling a tuple back")
				sections, naturalLaw := laws[0], laws[2]
				values := b.Have(
					"at a tuple of degree n the value is α at φ(t), over the same object",
					Statement{
						Binders: "∀t:prod(num, num → prod(M, M)).",
						Hypotheses: []string{
							"t ∈ overlap_tuples(C, S', n)",
						},
						Conclusion: "«read at φ»(α, t) ∈ F(overlap_source(C, t)).carrier",
					},
					Derive(func(c *Argument) {
						t := c.FixAs[overlapTuple]("t")
						tuple := c.Assume()
						c.Show(
							"α at φ(t)",
							By(Normalized, tuple, tuples.At(t), sections))
					}))
				natural := b.Have(
					"φ commutes with pulling the tuple back",
					Statement{
						Binders: "∀t:prod(num, num → prod(M, M)). ∀h:M.",
						Hypotheses: []string{
							"t ∈ overlap_tuples(C, S', n)",
							"h ∈ C.morphisms",
							"C.target(h) = overlap_source(C, t)",
						},
						Conclusion: "«read at φ»(α, overlap_pull(C, t, h)) = res(h, «read at φ»(α, t))",
					},
					Derive(func(c *Argument) {
						t, h := c.FixAs[overlapTuple]("t"), c.FixAs[M]("h")
						arrow := c.Assume()
						c.Show(
							"pull φ(t) back and use that α commutes with pulling back",
							By(
								arrow,
								category,
								inMorphismsPrime,
								cech_complex.OverlapPullTuple.At(C, SPrime, n, t, h),
								tuples.At(t),
								pullbacks.At(t, h),
								naturalLaw.At(c.TermAs[overlapTuple]("φ(t)"), h)))
					}))
				b.Show(
					"it takes sections, vanishes off degree n and commutes with pulling back",
					By(
						values,
						natural,
						cech_complex.InSiteCechTerms.At(
							C, F, res, SPrime, n, b.TermAs[Fun[overlapTuple, D]]("«read at φ»(α)"))))
			}))
		a.Show(
			"reading at φ lands in the cochains, so it is linear",
			By(
				presheaf,
				inMorphisms,
				inMorphismsPrime,
				tuples,
				cochains,
				CechReadingLinear.At(R, C, F, res, S, SPrime, m, n, φ)))
	}),
})}

// CechRefinementAtDegree — on a cochain of degree n the refinement map reads it
// at the refined tuple of each tuple of degree n, and is zero elsewhere.
var CechRefinementAtDegree = cechRefinementAtDegreeThm{family.Add(registry.ProofEntry{
	Name: "CechRefinementAtDegree",
	Key:  "prop_e4791b0a183bb33d",
	Build: family.Theorem(Statement{
		Binders: "∀C:category_ops(A, M). " +
			"∀F:(A → module_ops(B, D)). " +
			"∀res:(M → D → D). " +
			"∀S S':set(M). " +
			"∀ρ:(M → prod(M, M)). " +
			"∀n:num. " +
			"∀α:(prod(num, num → prod(M, M)) → D). " +
			"∀t:prod(num, num → prod(M, M)).",
		Hypotheses: []string{
			"category(C)",
			"S ⊆ C.morphisms",
			"S' ⊆ C.morphisms",
			"site_refinement(C, S, S', ρ)",
			"α ∈ site_cech_terms(C, F, res, S, n)",
		},
		Conclusion: "site_cech_refinement(C, F, S', ρ, α, t) = " +
			"COND(t ∈ overlap_tuples(C, S', n), α(overlap_refine(C, ρ, t)), F(overlap_source(C, t)).zero)",
	}, func(
		b *Argument,
		C *Expr[CategoryOps[A, M]],
		F *Arrow[A, ModuleOps[B, D]],
		res *Arrow2[M, D, D],
		S, SPrime *Expr[Set[M]],
		ρ *Arrow[M, Prod[M, M]],
		n *Expr[Nat],
		α *Arrow[overlapTuple, D],
		t *Expr[overlapTuple],
		given Fact,
	) {
		hypotheses := b.Conjuncts(
			given,
			"the category",
			"S consists of arrows",
			"S prime consists of arrows",
			"the refinement",
			"the cochain")
		category, sConsistsArrows, sPrimeConsists, refinement, cochain :=
			hypotheses[0], hypotheses[1], hypotheses[2], hypotheses[3], hypotheses[4]
		b.Cases(b.Term("t ∈ overlap_tuples(C, S', n)"))
		b.When(
			"a tuple of degree n",
			func(c *Argument, in Fact) {
				deg := c.Have(
					"the tuple has degree n",
					"fst(t) = n",
					BySets(in, cech_complex.OverlapTuplesDef.At(C, SPrime, n)))
				c.Show(
					"the refinement reads the value at the refined tuple",
					Simp(Fwd(SiteCechRefinementDef), Fwd(deg), Fwd(in)),
					Basic())
			})
		b.Otherwise(
			"outside degree n",
			func(c *Argument, off Fact) {
				c.Cases(c.Term("t ∈ overlap_tuples(C, S', fst(t))"))
				c.When(
					"a tuple of another degree",
					func(d *Argument, active Fact) {
						degree := d.TermAs[Nat]("fst(t)")
						diff := d.Have(
							"the stored degree differs from n",
							"fst(t) ≠ n",
							By(active, off))
						out := d.Have(
							"the refined tuple is outside degree n",
							"overlap_refine(C, ρ, t) ∉ overlap_tuples(C, S, n)",
							BySets(diff, cech_complex.OverlapTuplesDef.At(C, S, n), OverlapRefineDef.At(C, ρ, t), pairs.Fst))
						src := d.Have(
							"the refined tuple has the same source",
							"overlap_source(C, overlap_refine(C, ρ, t)) = overlap_source(C, t)",
							By(
								category,
								sConsistsArrows,
								sPrimeConsists,
								refinement,
								active,
								OverlapRefineTuple.At(C, SPrime, S, ρ, degree, t)))
						d.Show(
							"the cochain vanishes at a tuple of a different degree",
							Simp(Fwd(SiteCechRefinementDef), Fwd(active), Fwd(off)),
							By(cochain, out, src, cech_complex.InSiteCechTerms.At(C, F, res, S, n, α)))
					})
				c.Otherwise(
					"not an overlap tuple",
					func(d *Argument, inactive Fact) {
						d.Show(
							"the refinement is defined to give zero",
							Simp(Fwd(SiteCechRefinementDef), Fwd(inactive), Fwd(off)),
							Basic())
					})
			})
	}),
})}

// CechRefinementTerms carries normalized, natural cochains to
// normalized, natural cochains in the same degree.
var CechRefinementTerms = cechRefinementTermsThm{family.Add(registry.ProofEntry{
	Name: "CechRefinementTerms",
	Key:  "prop_e3e1644332b02513",
	Build: family.Theorem(Statement{
		Binders: "∀C:category_ops(A, M). " +
			"∀F:(A → module_ops(B, D)). " +
			"∀res:(M → D → D). " +
			"∀S S':set(M). " +
			"∀ρ:(M → prod(M, M)). " +
			"∀n:num. " +
			"∀α:(prod(num, num → prod(M, M)) → D).",
		Hypotheses: []string{
			"category(C)",
			"S ⊆ C.morphisms",
			"S' ⊆ C.morphisms",
			"site_refinement(C, S, S', ρ)",
			"α ∈ site_cech_terms(C, F, res, S, n)",
		},
		Conclusion: "«map»(α) ∈ site_cech_terms(C, F, res, S', n)",
		Abbrev:     Abbrev{{Name: "map", Text: "site_cech_refinement(C, F, S', ρ)"}},
	}, func(
		b *Argument,
		C *Expr[CategoryOps[A, M]],
		F *Arrow[A, ModuleOps[B, D]],
		res *Arrow2[M, D, D],
		S, SPrime *Expr[Set[M]],
		ρ *Arrow[M, Prod[M, M]],
		n *Expr[Nat],
		α *Arrow[overlapTuple, D],
		given Fact,
	) {
		hypotheses := b.Conjuncts(
			given,
			"the category",
			"S consists of arrows",
			"S prime consists of arrows",
			"the refinement",
			"the cochain")
		category, sPrimeConsists, cochain := hypotheses[0], hypotheses[2], hypotheses[4]
		src := cech_complex.InSiteCechTerms.At(C, F, res, S, n, α)
		b.Do(Simp(Fwd(cech_complex.InSiteCechTerms)), SplitConjAll(
			Case(
				"values lie in the local section modules",
				Derive(func(c *Argument) {
					t := c.FixAs[overlapTuple]("t")
					in := c.Assume()
					c.Show(
						"the refined tuple lies over the same local module",
						By(
							given,
							in,
							src,
							OverlapRefineTuple.At(C, SPrime, S, ρ, n, t),
							CechRefinementAtDegree.At(C, F, res, S, SPrime, ρ, n, α, t)))
				})),
			Case(
				"outside the degree the values are zero",
				Derive(func(c *Argument) {
					t := c.FixAs[overlapTuple]("t")
					c.Show(
						"the refined cochain is normalized",
						By(given, c.Assume(), CechRefinementAtDegree.At(C, F, res, S, SPrime, ρ, n, α, t)))
				})),
			Case(
				"the values are natural under precomposition",
				Derive(func(c *Argument) {
					t, hArrow := c.FixAs[overlapTuple]("t"), c.FixAs[M]("h")
					in := c.Assume()
					pulled := c.TermAs[overlapTuple]("overlap_pull(C, t, h)")
					pull := c.Have(
						"the pulled tuple is in the refining family in the same degree",
						"overlap_pull(C, t, h) ∈ overlap_tuples(C, S', n)",
						By(category, sPrimeConsists, in, cech_complex.OverlapPullTuple.At(C, SPrime, n, t, hArrow)))
					known := c.Have(
						"the refined tuple is in the original family over the same source",
						"overlap_refine(C, ρ, t) ∈ overlap_tuples(C, S, n) ∧ "+
							"overlap_source(C, overlap_refine(C, ρ, t)) = overlap_source(C, t)",
						By(given, in, OverlapRefineTuple.At(C, SPrime, S, ρ, n, t)))
					commute := c.Have(
						"refining and pulling the tuple commute",
						"overlap_refine(C, ρ, overlap_pull(C, t, h)) = overlap_pull(C, overlap_refine(C, ρ, t), h)",
						By(given, in, OverlapRefinePull.At(C, S, SPrime, ρ, n, t, hArrow)))
					natural := c.Have(
						"the original cochain is natural at the refined tuple",
						"α(overlap_pull(C, overlap_refine(C, ρ, t), h)) = res(h, α(overlap_refine(C, ρ, t)))",
						By(cochain, in, known, src))
					c.Show(
						"combine the refined evaluations and naturality",
						By(
							given,
							in,
							pull,
							commute,
							natural,
							CechRefinementAtDegree.At(C, F, res, S, SPrime, ρ, n, α, t),
							CechRefinementAtDegree.At(C, F, res, S, SPrime, ρ, n, α, pulled)))
				})),
		))
	}),
})}

// CechRefinementLinear — in every degree the refinement map is linear:
// on the cochains of degree n it reads a cochain at the refined tuples,
// which lie in S over the same object and commute with pulling back.
var CechRefinementLinear = cechRefinementLinearThm{family.Add(registry.ProofEntry{
	Name: "CechRefinementLinear",
	Key:  "prop_98a9c00c1d3fb35a",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A, M). " +
			"∀F:(A → module_ops(B, D)). " +
			"∀res:(M → D → D). " +
			"∀S S':set(M). " +
			"∀ρ:(M → prod(M, M)). " +
			"∀n:num.",
		Hypotheses: []string{
			"module_site_presheaf(R, C, F, res)",
			"S ⊆ C.morphisms",
			"S' ⊆ C.morphisms",
			"site_refinement(C, S, S', ρ)",
		},
		Conclusion: "module_homomorphism(R, «from», «to», «map»)",
		Abbrev: Abbrev{
			{Name: "from", Text: "complex_module(site_cech_complex(R, C, F, res, S), n)"},
			{Name: "to", Text: "complex_module(site_cech_complex(R, C, F, res, S'), n)"},
			{Name: "map", Text: "site_cech_refinement(C, F, S', ρ)"},
			{Name: "read at the refined tuples", Text: "λα:(prod(num, num → prod(M, M)) → D). " +
				"λt:prod(num, num → prod(M, M)). " +
				"    COND(t ∈ overlap_tuples(C, S', n), α(overlap_refine(C, ρ, t)), F(overlap_source(C, t)).zero)"},
		},
	}, func(
		b *Argument,
		R *Expr[RingOps[B]],
		C *Expr[CategoryOps[A, M]],
		F *Arrow[A, ModuleOps[B, D]],
		res *Arrow2[M, D, D],
		S, SPrime *Expr[Set[M]],
		ρ *Arrow[M, Prod[M, M]],
		n *Expr[Nat],
		given Fact,
	) {
		hypotheses := b.Conjuncts(
			given,
			"the module presheaf",
			"S consists of arrows",
			"S' consists of arrows",
			"the refinement")
		modulePresheaf, sConsistsArrows, sConsistsArrows2, refinement :=
			hypotheses[0], hypotheses[1], hypotheses[2], hypotheses[3]
		category := b.Have(
			"the base is a category",
			"category(C)",
			By(site.ModulePresheafSets.Read(modulePresheaf), site.SitePresheafDef))
		read := b.Have(
			"reading a cochain of degree n at the refined tuples is linear",
			"module_homomorphism(R, «from», «to», «read at the refined tuples»)",
			By(
				modulePresheaf,
				sConsistsArrows,
				sConsistsArrows2,
				b.Have(
					"a refined tuple of degree n lies in S over the same object",
					Statement{
						Binders: "∀t:prod(num, num → prod(M, M)).",
						Hypotheses: []string{
							"t ∈ overlap_tuples(C, S', n)",
						},
						Conclusion: "overlap_refine(C, ρ, t) ∈ overlap_tuples(C, S, n) ∧ " +
							"overlap_source(C, overlap_refine(C, ρ, t)) = overlap_source(C, t)",
					},
					Derive(func(c *Argument) {
						t := c.FixAs[overlapTuple]("t")
						c.Show(
							"refining keeps the degree and the object",
							By(
								category,
								sConsistsArrows,
								sConsistsArrows2,
								refinement,
								c.Assume(),
								OverlapRefineTuple.At(C, SPrime, S, ρ, n, t)))
					})),
				b.Have(
					"refining commutes with pulling a tuple back",
					Statement{
						Binders: "∀t:prod(num, num → prod(M, M)). ∀h:M.",
						Hypotheses: []string{
							"t ∈ overlap_tuples(C, S', n)",
							"h ∈ C.morphisms",
							"C.target(h) = overlap_source(C, t)",
						},
						Conclusion: "overlap_refine(C, ρ, overlap_pull(C, t, h)) = " +
							"overlap_pull(C, overlap_refine(C, ρ, t), h)",
					},
					Derive(func(c *Argument) {
						t, hArrow := c.FixAs[overlapTuple]("t"), c.FixAs[M]("h")
						c.Show(
							"the refined legs are composed with h",
							By(category, refinement, c.Assume(), OverlapRefinePull.At(C, S, SPrime, ρ, n, t, hArrow)))
					})),
				At(
					cechTupleMapLinear,
					R,
					C,
					F,
					res,
					S,
					SPrime,
					n,
					n,
					b.TermAs[Fun[overlapTuple, overlapTuple]](
						"λt:prod(num, num → prod(M, M)). overlap_refine(C, ρ, t)"))))
		b.Show(
			"on the cochains of degree n the refinement map reads them at the refined tuples",
			By(
				read,
				cech_complex.CechDegreeOperations.At(R, C, F, res, S, n),
				b.Have(
					"on the cochains of degree n the two maps agree",
					Statement{
						Binders: "∀α:(prod(num, num → prod(M, M)) → D).",
						Hypotheses: []string{
							"α ∈ site_cech_terms(C, F, res, S, n)",
						},
						Conclusion: "«map»(α) = «read at the refined tuples»(α)",
					},
					Derive(func(c *Argument) {
						α := c.FixAs[Fun[overlapTuple, D]]("α")
						cochain := c.Assume()
						c.Do(Funext())
						t := c.FixAs[overlapTuple]("t")
						c.Show(
							"the refinement map at a tuple",
							By(
								category,
								sConsistsArrows,
								sConsistsArrows2,
								refinement,
								cochain,
								CechRefinementAtDegree.At(C, F, res, S, SPrime, ρ, n, α, t)))
					})),
				module_homomorphism.HomCongruence))
	}),
})}

// CechRefinementCochainMap — refinement is a map of Čech complexes: it is
// linear in every degree and commutes with every coface, refining a tuple
// commuting with deleting one of its entries, so it commutes with their
// alternating sums (cochain_complex.CofaceCochainMap).
var CechRefinementCochainMap = cechRefinementCochainMapThm{family.Add(registry.ProofEntry{
	Name: "CechRefinementCochainMap",
	Key:  "prop_fbb18f3f33aaa049",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A, M). " +
			"∀F:(A → module_ops(B, D)). " +
			"∀res:(M → D → D). " +
			"∀S S':set(M). " +
			"∀ρ:(M → prod(M, M)).",
		Hypotheses: []string{
			"module_site_presheaf(R, C, F, res)",
			"S ⊆ C.morphisms",
			"S' ⊆ C.morphisms",
			"site_refinement(C, S, S', ρ)",
		},
		Conclusion: "cochain_map(R, " +
			"    «cechRefined», " +
			"    «cechRefining», " +
			"    λn:num. site_cech_refinement(C, F, S', ρ))",
		Abbrev: Abbrev{
			{Name: "coface'", Text: "λn:num. " +
				"λi:num. " +
				"λα:(prod(num, num → prod(M, M)) → D). " +
				"λt:prod(num, num → prod(M, M)). " +
				"    COND(t ∈ overlap_tuples(C, S', n + 1), " +
				"        α(overlap_delete(t, i)), " +
				"        F(overlap_source(C, t)).zero)"},
		},
	}, func(
		b *Argument,
		R *Expr[RingOps[B]],
		C *Expr[CategoryOps[A, M]],
		F *Arrow[A, ModuleOps[B, D]],
		res *Arrow2[M, D, D],
		S, SPrime *Expr[Set[M]],
		ρ *Arrow[M, Prod[M, M]],
		given Fact,
	) {
		hypotheses := b.Conjuncts(
			given,
			"the module presheaf",
			"S consists of arrows",
			"S' consists of arrows",
			"the refinement")
		modulePresheaf, sConsistsArrows, sConsistsArrows2, refinement :=
			hypotheses[0], hypotheses[1], hypotheses[2], hypotheses[3]
		category := b.Have(
			"the base is a category",
			"category(C)",
			By(site.ModulePresheafSets.Read(modulePresheaf), site.SitePresheafDef))
		terms := b.Have(
			"the terms of the Čech complex are the cochains",
			"«cechRefined».terms = site_cech_terms(C, F, res, S)",
			Simp(Fwd(cech_complex.SiteCechComplexDef), Fwd(chain_complex.ComplexTermsDef)),
			Basic())
		commute := b.Have(
			"refining commutes with each coface",
			Statement{
				Binders: "∀n i:num. ∀u:(prod(num, num → prod(M, M)) → D).",
				Hypotheses: []string{
					"u ∈ «cechRefined».terms(n)",
					"i ≤ n + 1",
				},
				Conclusion: "site_cech_refinement(C, F, S', ρ, «coface»(n, i, u)) = " +
					"«coface'»(n, i, site_cech_refinement(C, F, S', ρ, u))",
			},
			Derive(func(c *Argument) {
				n, i := c.FixAs[Nat]("n"), c.FixAs[Nat]("i")
				u := c.FixAs[Fun[overlapTuple, D]]("u")
				ranges := c.Assume()
				next := c.TermAs[Nat]("n + 1")
				cochain := c.Have(
					"u is a cochain of degree n on S",
					"u ∈ site_cech_terms(C, F, res, S, n)",
					By(ranges, terms))
				coface := c.TermAs[Fun[overlapTuple, D]]("«coface»(n, i, u)")
				face := c.Have(
					"its coface is a cochain of degree n + 1",
					"«coface»(n, i, u) ∈ site_cech_terms(C, F, res, S, n + 1)",
					By(category, sConsistsArrows, cochain, cech_complex.CechCofaceCochain.At(C, F, res, S, n, i, u)))
				c.Do(Funext())
				t := c.FixAs[overlapTuple]("t")
				c.Cases(c.Term("t ∈ overlap_tuples(C, S', n + 1)"))
				c.When(
					"at a tuple of degree n + 1 both sides read u at the refined face",
					func(d *Argument, tuple Fact) {
						positive := d.Have(
							"t has positive degree",
							"0 < fst(t)",
							ByArith(tuple, cech_complex.InOverlapTuples.At(C, SPrime, next, t)))
						d.Show(
							"refining the face of t is deleting the entry of its refinement",
							By(
								category,
								sConsistsArrows,
								sConsistsArrows2,
								refinement,
								tuple,
								face,
								cochain,
								positive,
								CechRefinementAtDegree.At(C, F, res, S, SPrime, ρ, next, coface, t),
								OverlapRefineTuple.At(C, SPrime, S, ρ, next, t),
								cech_complex.OverlapFaceTuple.At(C, SPrime, n, i, t),
								CechRefinementAtDegree.At(
									C, F, res, S, SPrime, ρ, n, u, d.TermAs[overlapTuple]("overlap_delete(t, i)")),
								OverlapRefineDelete.At(C, ρ, t, i)))
					})
				c.Otherwise(
					"off the tuples of degree n + 1 both sides are zero",
					func(d *Argument, off Fact) {
						d.Show(
							"the refinement of a cochain of degree n + 1 vanishes there",
							By(
								category,
								sConsistsArrows,
								sConsistsArrows2,
								refinement,
								off,
								face,
								CechRefinementAtDegree.At(C, F, res, S, SPrime, ρ, next, coface, t)))
					})
			}))
		b.Show(
			"a linear map commuting with every coface is a cochain map",
			By(
				b.Have(
					"the cofaces on S are linear",
					Statement{
						Binders:    "∀n i:num.",
						Hypotheses: []string{"i ≤ n + 1"},
						Conclusion: "module_homomorphism(R, " +
							"    complex_module(«cechRefined», n), " +
							"    complex_module(«cechRefined», n + 1), " +
							"    «coface»(n, i))",
					},
					By(modulePresheaf, sConsistsArrows, cech_complex.CechCofaceLinear)),
				b.Have(
					"refinement is linear in every degree",
					"∀n:num. "+
						"    module_homomorphism(R, "+
						"        complex_module(«cechRefined», n), "+
						"        complex_module(«cechRefining», n), "+
						"        site_cech_refinement(C, F, S', ρ))",
					By(given, CechRefinementLinear)),
				commute,
				b.Have(
					"the differential on S is the alternating sum of its cofaces",
					Statement{
						Binders:    "∀n:num. ∀u:(prod(num, num → prod(M, M)) → D).",
						Hypotheses: []string{"u ∈ «cechRefined».terms(n)"},
						Conclusion: "«cechRefined».d(n, u) = " +
							"module_sum(«cechRefined».add, " +
							"    «cechRefined».zero, " +
							"    0 .. n + 1, " +
							"    λi:num. «cechRefined».smul(alternating_sign(R.one, R.neg, i), «coface»(n, i, u)))",
					},
					By(modulePresheaf, sConsistsArrows, cech_complex.CechDifferentialAlternating)),
				b.Have(
					"so is the differential on S'",
					Statement{
						Binders:    "∀n:num. ∀v:(prod(num, num → prod(M, M)) → D).",
						Hypotheses: []string{"v ∈ «cechRefining».terms(n)"},
						Conclusion: "«cechRefining».d(n, v) = " +
							"module_sum(«cechRefining».add, " +
							"    «cechRefining».zero, " +
							"    0 .. n + 1, " +
							"    λi:num. «cechRefining».smul(alternating_sign(R.one, R.neg, i), «coface'»(n, i, v)))",
					},
					By(modulePresheaf, sConsistsArrows2, cech_complex.CechDifferentialAlternating)),
				cochain_complex.CofaceCochainMap.At(R,
					b.TermAs[chain_complex.ComplexOps[B, Fun[overlapTuple, D]]]("«cechRefined»"),
					b.TermAs[chain_complex.ComplexOps[B, Fun[overlapTuple, D]]]("«cechRefining»"),
					b.TermAs[Fun3[Nat, Nat, Fun[overlapTuple, D], Fun[overlapTuple, D]]]("«coface»"),
					b.TermAs[Fun3[Nat, Nat, Fun[overlapTuple, D], Fun[overlapTuple, D]]]("«coface'»"),
					b.TermAs[Fun2[Nat, Fun[overlapTuple, D], Fun[overlapTuple, D]]](
						"λn:num. site_cech_refinement(C, F, S', ρ)"))))
	}),
})}

// CechRefinementDifferential — the refinement map commutes with the Čech
// differentials, one square of the cochain map.
var CechRefinementDifferential = cechRefinementDifferentialThm{family.Add(registry.ProofEntry{
	Name: "CechRefinementDifferential",
	Key:  "prop_253037c67f2df3e8",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A, M). " +
			"∀F:(A → module_ops(B, D)). " +
			"∀res:(M → D → D). " +
			"∀S S':set(M). " +
			"∀ρ:(M → prod(M, M)). " +
			"∀n:num. " +
			"∀α:(prod(num, num → prod(M, M)) → D).",
		Hypotheses: []string{
			"module_site_presheaf(R, C, F, res)",
			"S ⊆ C.morphisms",
			"S' ⊆ C.morphisms",
			"site_refinement(C, S, S', ρ)",
			"α ∈ site_cech_terms(C, F, res, S, n)",
		},
		Conclusion: "«map»(site_cech_differential(R, C, F, S, n, α)) = " +
			"site_cech_differential(R, C, F, S', n, «map»(α))",
		Abbrev: Abbrev{
			{Name: "map", Text: "site_cech_refinement(C, F, S', ρ)"},
		},
	}, func(
		b *Argument,
		R *Expr[RingOps[B]],
		C *Expr[CategoryOps[A, M]],
		F *Arrow[A, ModuleOps[B, D]],
		res *Arrow2[M, D, D],
		S, SPrime *Expr[Set[M]],
		ρ *Arrow[M, Prod[M, M]],
		n *Expr[Nat],
		α *Arrow[overlapTuple, D],
		given Fact,
	) {
		b.Show(
			"the square of the cochain map at α",
			By(
				given,
				b.Have(
					"the two complexes have the cochains as terms and the face sums as differentials",
					"site_cech_complex(R, C, F, res, S).terms = site_cech_terms(C, F, res, S) ∧ "+
						"site_cech_complex(R, C, F, res, S).d = site_cech_differential(R, C, F, S) ∧ "+
						"site_cech_complex(R, C, F, res, S').d = site_cech_differential(R, C, F, S')",
					Simp(
						Fwd(cech_complex.SiteCechComplexDef),
						Fwd(chain_complex.ComplexTermsDef),
						Fwd(chain_complex.ComplexDifferentialDef)),
					Basic()),
				cochain_complex.CochainMapSquare.At(R,
					b.TermAs[chain_complex.ComplexOps[B, Fun[overlapTuple, D]]]("site_cech_complex(R, C, F, res, S)"),
					b.TermAs[chain_complex.ComplexOps[B, Fun[overlapTuple, D]]]("site_cech_complex(R, C, F, res, S')"),
					b.TermAs[Fun2[Nat, Fun[overlapTuple, D], Fun[overlapTuple, D]]](
						"λn:num. site_cech_refinement(C, F, S', ρ)"),
					n, α),
				CechRefinementCochainMap.At(R, C, F, res, S, SPrime, ρ)))
	}),
})}

// CechRefinement — a refinement ρ of S by S' induces a cochain map of Čech
// complexes; any two refinements give homotopic maps, the homotopy being
// the alternating sum of the faces of the prism; and for a sheaf, when S'
// covers U and the members of S are morphisms into U, the map on first
// cohomology is injective.
var CechRefinement = cechRefinementThm{family.Add(registry.ProofEntry{
	Name: "CechRefinement",
	Key:  "prop_6228a84e860ac46b",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A, M). " +
			"∀F:(A → module_ops(B, D)). " +
			"∀res:(M → D → D). " +
			"∀S S':set(M). " +
			"∀ρ:(M → prod(M, M)).",
		Hypotheses: []string{
			"module_site_presheaf(R, C, F, res)",
			"S ⊆ C.morphisms",
			"S' ⊆ C.morphisms",
			"site_refinement(C, S, S', ρ)",
		},
		Conclusion: "cochain_map(R, " +
			"    «cechRefined», " +
			"    «cechRefining», " +
			"    λn:num. site_cech_refinement(C, F, S', ρ)) ∧ " +
			"(∀ρ':(M → prod(M, M)). " +
			"    site_refinement(C, S, S', ρ') ⇒ " +
			"    (∃h:(num → (prod(num, num → prod(M, M)) → D) → prod(num, num → prod(M, M)) → D). " +
			"        cochain_homotopy(R, " +
			"            «cechRefined», " +
			"            «cechRefining», " +
			"            λn:num. site_cech_refinement(C, F, S', ρ), " +
			"            λn:num. site_cech_refinement(C, F, S', ρ'), " +
			"            h))) ∧ " +
			"(∀J:(A → set(set(M))). ∀U:A. " +
			"    coverage(C, J) ∧ " +
			"    module_site_sheaf(R, C, J, F, res) ∧ " +
			"    U ∈ C.objects ∧ " +
			"    (∀f:M. f ∈ S ⇒ C.target(f) = U) ∧ " +
			"    S' ∈ J(U) ⇒ " +
			"    injective_on(cohomology(«cechRefined», 1), " +
			"        cohomology_map(«cechRefining», λn:num. site_cech_refinement(C, F, S', ρ), 1)))",
	}, func(
		b *Argument,
		R *Expr[RingOps[B]],
		C *Expr[CategoryOps[A, M]],
		F *Arrow[A, ModuleOps[B, D]],
		res *Arrow2[M, D, D],
		S, SPrime *Expr[Set[M]],
		ρ *Arrow[M, Prod[M, M]],
		given Fact,
	) {
		b.Show(
			"the refinement satisfies the three cohomological properties",
			SplitConjAll(
				Case(
					"refinement defines a cochain map",
					By(given, CechRefinementCochainMap.At(R, C, F, res, S, SPrime, ρ))),
				Case(
					"any two refinements give homotopic cochain maps",
					Derive(func(c *Argument) {
						τ := c.FixAs[Fun[M, Prod[M, M]]]("ρ'")
						in := c.Assume()
						c.Take(c.Term("λm:num. λα:(prod(num, num → prod(M, M)) → D). " +
							"    module_sum(«cechRefining».add, " +
							"        «cechRefining».zero, " +
							"        {i:num | i < m}, " +
							"        λi:num. " +
							"            «cechRefining».smul(alternating_sign(R.one, R.neg, i), " +
							"                site_cech_prism(C, F, S', ρ, ρ', m - 1, i, α)))"))
						c.Show(
							"the alternating sum of the faces of the prism",
							By(in, given, cechRefinementHomotopy.At(R, C, F, res, S, SPrime, ρ, τ)))
					})),
				Case(
					"a covering refinement is injective on first cohomology",
					Derive(func(c *Argument) {
						J, U := c.FixAs[Fun2[A, Set[M], Bool]]("J"), c.FixAs[A]("U")
						c.Show(
							"descend a primitive from the refining cover",
							By(given, c.Assume(), CechRefinementFirstInjective.At(R, C, F, res, S, SPrime, ρ, J, U)))
					})),
			))
	}),
})}
