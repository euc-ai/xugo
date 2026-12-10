// cech_complex.go — the Čech complex is a cochain complex. Its i-th coface
// in degree n reads a cochain at the i-th face of each tuple of degree
// n + 1, «coface»(n, i, α)(t) = α(overlap_delete(t, i)), which keeps the
// object the tuple lives over, so no restriction enters; each coface is
// linear, two of them commute as the cosimplicial identities say, because
// deleting two entries in either order leaves one tuple, and the
// differential is their alternating sum, coordinate by coordinate. So
// cochain_complex.AlternatingCofaceComplex applies. Under a decomposition
// the cochains of degree p are the product of the sections over the
// components.

package cech_complex

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/chain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/cochain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/function_module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/submodule"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/category/site/site"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// CechCoordinateModule — over a tuple of any degree the sections form a
// module: the tuple lives over an object.
var CechCoordinateModule = cechCoordinateModuleThm{family.Add(registry.ProofEntry{
	Name: "CechCoordinateModule",
	Key:  "prop_da65f0c7397bcb2c",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A, M). " +
			"∀F:(A → module_ops(B, D)). " +
			"∀res:(M → D → D). " +
			"∀S:set(M). " +
			"∀t:prod(num, num → prod(M, M)).",
		Hypotheses: []string{
			"module_site_presheaf(R, C, F, res)",
			"t ∈ overlap_tuples(C, S, fst(t))",
		},
		Conclusion: "module_on(R, F(overlap_source(C, t)))",
	}, func(
		a *Argument,
		R *Expr[RingOps[B]],
		C *Expr[CategoryOps[A, M]],
		F *Arrow[A, ModuleOps[B, D]],
		res *Arrow2[M, D, D],
		S *Expr[Set[M]],
		t *Expr[overlapTuple],
		presheaf, tuple Fact,
	) {
		a.Show(
			"the sections over an object form a module",
			By(
				tuple,
				site.ModulePresheafModule.Read(presheaf),
				site.PresheafCategory.Read(site.ModulePresheafSets.Read(presheaf)),
				OverlapSourceObject.At(C, S, a.TermAs[Nat]("fst(t)"), t)))
	}),
})}

// CechEvaluationLinear — at a tuple of degree n, evaluation is a linear map
// from the cochains of degree n to the sections over the tuple's object:
// the cochains are a submodule of the product over all tuples, and
// evaluation at an index of a product is linear.
var CechEvaluationLinear = cechEvaluationLinearThm{family.Add(registry.ProofEntry{
	Name: "CechEvaluationLinear",
	Key:  "prop_9d42c482fddce8c3",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A, M). " +
			"∀F:(A → module_ops(B, D)). " +
			"∀res:(M → D → D). " +
			"∀S:set(M). " +
			"∀n:num. " +
			"∀t:prod(num, num → prod(M, M)).",
		Hypotheses: []string{
			"module_site_presheaf(R, C, F, res)",
			"S ⊆ C.morphisms",
			"t ∈ overlap_tuples(C, S, n)",
		},
		Conclusion: "module_homomorphism(R, " +
			"    complex_module(site_cech_complex(R, C, F, res, S), n), " +
			"    F(overlap_source(C, t)), " +
			"    λα:(prod(num, num → prod(M, M)) → D). α(t))",
		Abbrev: Abbrev{
			{Name: "all", Text: "{t:prod(num, num → prod(M, M)) | t ∈ overlap_tuples(C, S, fst(t))}"},
		},
	}, func(
		a *Argument,
		R *Expr[RingOps[B]],
		C *Expr[CategoryOps[A, M]],
		F *Arrow[A, ModuleOps[B, D]],
		res *Arrow2[M, D, D],
		S *Expr[Set[M]],
		n *Expr[Nat],
		t *Expr[overlapTuple],
		presheaf, inMorphisms, tuple Fact,
	) {
		degree := a.Have(
			"the tuple records its degree",
			"fst(t) = n",
			By(tuple, InOverlapTuples.At(C, S, n, t)))
		a.Show(
			"evaluation on the product, restricted to the cochains",
			By(
				tuple,
				degree,
				presheaf,
				inMorphisms,
				site.ModulePresheafRing.Read(presheaf),
				CechCoordinateModule,
				SiteCechDegreeModule.At(R, C, F, res, S, n),
				CechDegreeSubmodule.At(R, C, F, res, S, n),
				function_module.IndexedProductEvaluation.At(R,
					a.TermAs[Set[overlapTuple]]("«all»"),
					a.TermAs[Fun[overlapTuple, ModuleOps[B, D]]](
						"λt:prod(num, num → prod(M, M)). F(overlap_source(C, t))"),
					t),
				module_homomorphism.HomRestrictSource))
	}),
})}

// CechCofaceCochain — a coface of a cochain of degree n is a cochain of
// degree n + 1: a face of a tuple lives over the same object, and deleting
// an entry commutes with pulling the tuple back.
var CechCofaceCochain = cechCofaceCochainThm{family.Add(registry.ProofEntry{
	Name: "CechCofaceCochain",
	Key:  "prop_1a40d36049b69bb9",
	Build: family.Theorem(Statement{
		Binders: "∀C:category_ops(A, M). " +
			"∀F:(A → module_ops(B, D)). " +
			"∀res:(M → D → D). " +
			"∀S:set(M). " +
			"∀n i:num. " +
			"∀α:(prod(num, num → prod(M, M)) → D).",
		Hypotheses: []string{
			"category(C)",
			"S ⊆ C.morphisms",
			"α ∈ site_cech_terms(C, F, res, S, n)",
		},
		Conclusion: "«coface»(n, i, α) ∈ site_cech_terms(C, F, res, S, n + 1)",
	}, func(
		a *Argument,
		C *Expr[CategoryOps[A, M]],
		F *Arrow[A, ModuleOps[B, D]],
		res *Arrow2[M, D, D],
		S *Expr[Set[M]],
		n, i *Expr[Nat],
		α *Arrow[overlapTuple, D],
		category, inMorphisms, cochain Fact,
	) {
		next := a.TermAs[Nat]("n + 1")
		laws := a.Conjuncts(
			a.Simplified(cochain, Fwd(InSiteCechTerms)),
			"α takes sections over the tuples of degree n",
			"α is zero off them",
			"α commutes with pulling a tuple back")
		sections, naturalLaw := laws[0], laws[2]
		values := a.Have(
			"at a tuple of degree n + 1 the value is α at a face over the same object",
			Statement{
				Binders: "∀t:prod(num, num → prod(M, M)).",
				Hypotheses: []string{
					"t ∈ overlap_tuples(C, S, n + 1)",
				},
				Conclusion: "«coface»(n, i, α, t) ∈ F(overlap_source(C, t)).carrier",
			},
			Derive(func(b *Argument) {
				t := b.FixAs[overlapTuple]("t")
				tuple := b.Assume()
				b.Show(
					"α at the face",
					By(tuple, OverlapFaceTuple.At(C, S, n, i, t), sections))
			}))
		natural := a.Have(
			"deleting an entry commutes with pulling the tuple back",
			Statement{
				Binders: "∀t:prod(num, num → prod(M, M)). ∀h:M.",
				Hypotheses: []string{
					"t ∈ overlap_tuples(C, S, n + 1)",
					"h ∈ C.morphisms",
					"C.target(h) = overlap_source(C, t)",
				},
				Conclusion: "«coface»(n, i, α, overlap_pull(C, t, h)) = res(h, «coface»(n, i, α, t))",
			},
			Derive(func(b *Argument) {
				t, h := b.FixAs[overlapTuple]("t"), b.FixAs[M]("h")
				arrow := b.Assume()
				face := b.TermAs[overlapTuple]("overlap_delete(t, i)")
				positive := b.Have(
					"the tuple has positive degree",
					"0 < fst(t)",
					ByArith(arrow, InOverlapTuples.At(C, S, next, t)))
				b.Show(
					"pull the face back and use that α commutes with pulling back",
					By(
						arrow,
						positive,
						category,
						inMorphisms,
						OverlapPullTuple.At(C, S, next, t, h),
						OverlapFaceTuple.At(C, S, n, i, t),
						OverlapDeletePull.At(C, t, i, h),
						naturalLaw.At(face, h)))
			}))
		a.Show(
			"the coface takes sections, vanishes off degree n + 1 and commutes with pulling back",
			By(
				values,
				natural,
				InSiteCechTerms.At(C, F, res, S, next, a.TermAs[Fun[overlapTuple, D]]("«coface»(n, i, α)"))))
	}),
})}

// CechCofaceLinear — each coface is a linear map from the cochains of
// degree n to those of degree n + 1: into the product over all tuples it is
// the family of evaluations at the faces, linear by the product's universal
// property, and it lands in the cochains.
var CechCofaceLinear = cechCofaceLinearThm{family.Add(registry.ProofEntry{
	Name: "CechCofaceLinear",
	Key:  "prop_2aed5ea449049aea",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A, M). " +
			"∀F:(A → module_ops(B, D)). " +
			"∀res:(M → D → D). " +
			"∀S:set(M). " +
			"∀n i:num.",
		Hypotheses: []string{
			"module_site_presheaf(R, C, F, res)",
			"S ⊆ C.morphisms",
		},
		Conclusion: "module_homomorphism(R, «degree»(n), «degree»(n + 1), «coface»(n, i))",
		Abbrev: Abbrev{
			{Name: "degree", Text: "λk:num. complex_module(site_cech_complex(R, C, F, res, S), k)"},
			{Name: "all", Text: "{t:prod(num, num → prod(M, M)) | t ∈ overlap_tuples(C, S, fst(t))}"},
		},
	}, func(
		a *Argument,
		R *Expr[RingOps[B]],
		C *Expr[CategoryOps[A, M]],
		F *Arrow[A, ModuleOps[B, D]],
		res *Arrow2[M, D, D],
		S *Expr[Set[M]],
		n, i *Expr[Nat],
		presheaf, inMorphisms Fact,
	) {
		next := a.TermAs[Nat]("n + 1")
		category := site.PresheafCategory.Read(site.ModulePresheafSets.Read(presheaf)).AsFact()
		faces := a.Have(
			"at a tuple of degree n + 1 the coordinate is evaluation at a face, which is linear",
			Statement{
				Binders: "∀t:prod(num, num → prod(M, M)).",
				Hypotheses: []string{
					"t ∈ overlap_tuples(C, S, n + 1)",
				},
				Conclusion: "module_homomorphism(R, " +
					"    «degree»(n), " +
					"    F(overlap_source(C, t)), " +
					"    λα:(prod(num, num → prod(M, M)) → D). α(overlap_delete(t, i)))",
			},
			Derive(func(b *Argument) {
				t := b.FixAs[overlapTuple]("t")
				tuple := b.Assume()
				b.Show(
					"the face is a tuple of degree n over the same object",
					By(
						tuple,
						presheaf,
						inMorphisms,
						OverlapFaceTuple.At(C, S, n, i, t),
						CechEvaluationLinear.At(R, C, F, res, S, n, b.TermAs[overlapTuple]("overlap_delete(t, i)"))))
			}))
		coordinates := a.Have(
			"over every tuple the sections form a module",
			"∀t:prod(num, num → prod(M, M)). t ∈ «all» ⇒ module_on(R, F(overlap_source(C, t)))",
			Derive(func(b *Argument) {
				t := b.FixAs[overlapTuple]("t")
				tuple := b.Assume()
				b.Show(
					"the tuple lives over an object",
					BySets(tuple, CechCoordinateModule.At(R, C, F, res, S, t), presheaf))
			}))
		inclusion := a.Have(
			"the tuples of degree n + 1 are among all tuples",
			"overlap_tuples(C, S, n + 1) ⊆ «all»",
			Simp(Fwd(set_basic.SubsetDef)),
			Derive(func(b *Argument) {
				t := b.FixAs[overlapTuple]("t")
				tuple := b.Assume()
				degree := b.Have(
					"the tuple records its degree",
					"fst(t) = n + 1",
					By(tuple, InOverlapTuples.At(C, S, next, t)))
				b.Show(
					"so it is a tuple of its own degree",
					BySets(tuple, degree))
			}))
		ambient := a.Have(
			"into the product over all tuples the coface is linear",
			"module_homomorphism(R, «degree»(n), «coordinates», «coface»(n, i))",
			By(
				presheaf,
				inMorphisms,
				faces,
				coordinates,
				inclusion,
				CechDegreeModuleOn.At(R, C, F, res, S, n),
				function_module.IndexedFamilyHom.At(R,
					a.TermAs[ModuleOps[B, Fun[overlapTuple, D]]]("«degree»(n)"),
					a.TermAs[Set[overlapTuple]]("«all»"),
					a.TermAs[Set[overlapTuple]]("overlap_tuples(C, S, n + 1)"),
					a.TermAs[Fun[overlapTuple, ModuleOps[B, D]]](
						"λt:prod(num, num → prod(M, M)). F(overlap_source(C, t))"),
					a.TermAs[Fun2[overlapTuple, Fun[overlapTuple, D], D]](
						"λt:prod(num, num → prod(M, M)). λα:(prod(num, num → prod(M, M)) → D). α(overlap_delete(t, i))"))))
		a.Show(
			"and it lands in the cochains of degree n + 1",
			By(
				ambient,
				presheaf,
				inMorphisms,
				category,
				CechCofaceCochain,
				SiteCechDegreeModule.At(R, C, F, res, S, n),
				SiteCechDegreeModule.At(R, C, F, res, S, next),
				CechDegreeSubmodule.At(R, C, F, res, S, next),
				module_homomorphism.HomCorestrict))
	}),
})}

// cechDifferentialCofaces — the Čech differential is the alternating sum
// of the cofaces in the product over all tuples: at a tuple of degree
// n + 1 a sum in the product is computed in the sections over the tuple,
// and off those tuples both sides are zero, the sum being a cochain of
// degree n + 1.
var cechDifferentialCofaces = cechDifferentialCofacesThm{family.Add(registry.ProofEntry{
	Name: "cechDifferentialCofaces",
	Key:  "prop_73f9327531eaec78",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A, M). " +
			"∀F:(A → module_ops(B, D)). " +
			"∀res:(M → D → D). " +
			"∀S:set(M). " +
			"∀n:num. " +
			"∀u:(prod(num, num → prod(M, M)) → D).",
		Hypotheses: []string{
			"module_site_presheaf(R, C, F, res)",
			"S ⊆ C.morphisms",
			"u ∈ site_cech_terms(C, F, res, S, n)",
		},
		Conclusion: "site_cech_differential(R, C, F, S, n, u) = " +
			"module_sum(«coordinates».add, «coordinates».zero, 0 .. n + 1, «signed»)",
		Abbrev: Abbrev{
			{Name: "signed", Text: "λi:num. " +
				"    «coordinates».smul(alternating_sign(R.one, R.neg, i), «coface»(n, i, u))"},
			{Name: "all", Text: "{t:prod(num, num → prod(M, M)) | t ∈ overlap_tuples(C, S, fst(t))}"},
		},
	}, func(
		a *Argument,
		R *Expr[RingOps[B]],
		C *Expr[CategoryOps[A, M]],
		F *Arrow[A, ModuleOps[B, D]],
		res *Arrow2[M, D, D],
		S *Expr[Set[M]],
		n *Expr[Nat],
		u *Arrow[overlapTuple, D],
		presheaf, inMorphisms, cochain Fact,
	) {
		next := a.TermAs[Nat]("n + 1")
		ring := site.ModulePresheafRing.Read(presheaf)
		category := site.PresheafCategory.Read(site.ModulePresheafSets.Read(presheaf)).AsFact()
		terms := CechDegreeSubmodule.At(R, C, F, res, S, next)
		coordinates := a.TermAs[ModuleOps[B, Fun[overlapTuple, D]]]("«coordinates»")
		cochains := a.TermAs[Set[Fun[overlapTuple, D]]]("site_cech_terms(C, F, res, S, n + 1)")
		summands := a.Have(
			"each signed coface of u is a cochain of degree n + 1",
			"∀i:num. «signed»(i) ∈ site_cech_terms(C, F, res, S, n + 1)",
			By(
				cochain,
				inMorphisms,
				presheaf,
				category,
				terms,
				CechCofaceCochain,
				submodule.SubmoduleSmul,
				comm_ring.AlternatingSignIn.Read(ring)))
		a.Do(Funext())
		t := a.FixAs[overlapTuple]("t")
		a.Cases(a.Term("t ∈ overlap_tuples(C, S, n + 1)"))
		a.When(
			"at a tuple of degree n + 1 the sum is taken in the sections over the tuple",
			func(b *Argument, tuple Fact) {
				active := b.Have(
					"t is a tuple of its own degree",
					"t ∈ «all»",
					BySets(tuple, InOverlapTuples.At(C, S, next, t)))
				ambient := b.Have(
					"each signed coface lies in the product over all tuples",
					"∀i:num. i ∈ 0 .. n + 1 ⇒ «signed»(i) ∈ «coordinates».carrier",
					By(
						summands,
						presheaf,
						inMorphisms,
						terms,
						submodule.SubmoduleSubset.At(R, coordinates, cochains),
						set_basic.SubsetDef))
				sum := b.Have(
					"the value of the sum at t is the sum of the values",
					"module_sum(«coordinates».add, «coordinates».zero, 0 .. n + 1, «signed», t) = "+
						"module_sum(F(overlap_source(C, t)).add, "+
						"    F(overlap_source(C, t)).zero, "+
						"    0 .. n + 1, "+
						"    λi:num. «signed»(i, t))",
					By(
						ambient,
						active,
						presheaf,
						ring,
						CechCoordinateModule,
						num_segment.Finite.At(b.TermAs[Nat]("0"), next),
						function_module.IndexedProductSumApply.At(R,
							b.TermAs[Set[overlapTuple]]("«all»"),
							b.TermAs[Fun[overlapTuple, ModuleOps[B, D]]](
								"λt:prod(num, num → prod(M, M)). F(overlap_source(C, t))"),
							b.TermAs[Set[Nat]]("0 .. n + 1"),
							b.TermAs[Fun[Nat, Fun[overlapTuple, D]]]("«signed»"),
							t)))
				values := b.Have(
					"each value is u at a face, scaled by its sign",
					"∀i:num. "+
						"    «signed»(i, t) = "+
						"    F(overlap_source(C, t)).smul(alternating_sign(R.one, R.neg, i), u(overlap_delete(t, i)))",
					By(active, tuple))
				b.Show(
					"so it is the alternating sum of u at the faces of t",
					By(
						tuple,
						sum,
						values,
						SiteCechDifferentialDef.At(R, C, F, S, n, u, t),
						finite_sum.ModuleSumCongruence))
			})
		a.Otherwise(
			"off degree n + 1 both sides are zero, the sum being a cochain of degree n + 1",
			func(b *Argument, off Fact) {
				sum := b.Have(
					"the sum is a cochain of degree n + 1",
					"module_sum(«coordinates».add, «coordinates».zero, 0 .. n + 1, «signed») ∈ "+
						"site_cech_terms(C, F, res, S, n + 1)",
					By(
						summands,
						presheaf,
						inMorphisms,
						terms,
						SiteCechAmbientModule.At(R, C, F, res, S),
						num_segment.Finite.At(b.TermAs[Nat]("0"), next),
						submodule.SubmoduleModuleSum.At(R, coordinates, cochains,
							b.TermAs[Set[Nat]]("0 .. n + 1"),
							b.TermAs[Fun[Nat, Fun[overlapTuple, D]]]("«signed»"))))
				b.Show(
					"a cochain of degree n + 1 is zero there",
					By(
						off,
						sum,
						SiteCechDifferentialDef.At(R, C, F, S, n, u, t),
						InSiteCechTerms.At(C, F, res, S, next,
							b.TermAs[Fun[overlapTuple, D]](
								"module_sum(«coordinates».add, «coordinates».zero, 0 .. n + 1, «signed»)"))))
			})
	}),
})}

// SiteCechComplexTerms — the terms of the Čech complex are the Čech
// cochains, degree by degree: they are its record's terms.
var SiteCechComplexTerms = siteCechComplexTermsThm{family.Add(registry.ProofEntry{
	Name: "SiteCechComplexTerms",
	Key:  "prop_8e9ff4c1b1b9250b",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A, M). " +
			"∀F:(A → module_ops(B, D)). " +
			"∀res:(M → D → D). " +
			"∀S:set(M).",
		Conclusion: "«cech»(S).terms = site_cech_terms(C, F, res, S)",
	}, func(
		a *Argument,
		R *Expr[RingOps[B]],
		C *Expr[CategoryOps[A, M]],
		F *Arrow[A, ModuleOps[B, D]],
		res *Arrow2[M, D, D],
		S *Expr[Set[M]],
	) {
		a.Show(
			"read the terms off the complex's record",
			Simp(Fwd(SiteCechComplexDef), Fwd(chain_complex.ComplexTermsDef)),
			Basic())
	}),
})}

// SiteCechComplexDifferential — the differential of the Čech complex is the
// alternating face sum: it is its record's differential.
var SiteCechComplexDifferential = siteCechComplexDifferentialThm{family.Add(registry.ProofEntry{
	Name: "SiteCechComplexDifferential",
	Key:  "prop_e27c2b52fab481e6",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A, M). " +
			"∀F:(A → module_ops(B, D)). " +
			"∀res:(M → D → D). " +
			"∀S:set(M).",
		Conclusion: "«cech»(S).d = site_cech_differential(R, C, F, S)",
	}, func(
		a *Argument,
		R *Expr[RingOps[B]],
		C *Expr[CategoryOps[A, M]],
		F *Arrow[A, ModuleOps[B, D]],
		res *Arrow2[M, D, D],
		S *Expr[Set[M]],
	) {
		a.Show(
			"read the differential off the complex's record",
			Simp(Fwd(SiteCechComplexDef), Fwd(chain_complex.ComplexDifferentialDef)),
			Basic())
	}),
})}

// SiteCechComplex — The Čech complex of a presheaf of modules on a family
// of morphisms is a cochain complex, and under a decomposition its cochains
// of degree p are the product of the sections over the components.
var SiteCechComplex = siteCechComplexThm{family.Add(registry.ProofEntry{
	Name: "SiteCechComplex",
	Key:  "prop_ed66d54c131a0ce",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A, M). " +
			"∀F:(A → module_ops(B, D)). " +
			"∀res:(M → D → D). " +
			"∀S:set(M).",
		Hypotheses: []string{
			"module_site_presheaf(R, C, F, res)",
			"S ⊆ C.morphisms",
		},
		Conclusion: "cochain_complex(R, «cech»(S)) ∧ " +
			"(∀p:num. ∀N:set(prod(num, num → prod(M, M))). " +
			"    overlap_decomposition(C, S, p, N) ⇒ " +
			"    module_isomorphism(R, " +
			"        complex_module(«cech»(S), p), " +
			"        indexed_product_module(N, λc:prod(num, num → prod(M, M)). F(overlap_source(C, c))), " +
			"        λα:(prod(num, num → prod(M, M)) → D). λc:prod(num, num → prod(M, M)). " +
			"            COND(c ∈ N, α(c), F(overlap_source(C, c)).zero)))",
		Abbrev: Abbrev{
			{Name: "all", Text: "{t:prod(num, num → prod(M, M)) | t ∈ overlap_tuples(C, S, fst(t))}"},
		},
	},
		func(
			a *Argument,
			R *Expr[RingOps[B]],
			C *Expr[CategoryOps[A, M]],
			F *Arrow[A, ModuleOps[B, D]],
			res *Arrow2[M, D, D],
			S *Expr[Set[M]],
			presheaf, inMorphisms Fact,
		) {
			modules := a.Have(
				"every degree is a module",
				"∀n:num. module_on(R, complex_module(«cech»(S), n))",
				By(presheaf, inMorphisms, CechDegreeModuleOn))
			cofaces := a.Have(
				"every coface is linear",
				Statement{
					Binders: "∀n i:num.",
					Hypotheses: []string{
						"i ≤ n + 1",
					},
					Conclusion: "module_homomorphism(R, " +
						"    complex_module(«cech»(S), n), " +
						"    complex_module(«cech»(S), n + 1), " +
						"    «coface»(n, i))",
				},
				By(presheaf, inMorphisms, CechCofaceLinear))
			identities := a.Have(
				"deleting two entries in either order leaves one tuple",
				Statement{
					Binders: "∀n i j:num. ∀u:(prod(num, num → prod(M, M)) → D).",
					Hypotheses: []string{
						"u ∈ «cech»(S).terms(n)",
						"i < j",
						"j ≤ n + 2",
					},
					Conclusion: "«coface»(n + 1, j, «coface»(n, i, u)) = «coface»(n + 1, i, «coface»(n, j - 1, u))",
				},
				Derive(func(b *Argument) {
					b.FixAs[Nat]("n")
					i, j := b.FixAs[Nat]("i"), b.FixAs[Nat]("j")
					b.FixAs[Fun[overlapTuple, D]]("u")
					ranges := b.Assume()
					next := b.TermAs[Nat]("n + 1")
					b.Do(Funext())
					t := b.FixAs[overlapTuple]("t")
					b.Cases(b.Term("t ∈ overlap_tuples(C, S, n + 1 + 1)"))
					b.When(
						"at a tuple of degree n + 2 both sides read u at one double face",
						func(c *Argument, tuple Fact) {
							c.Show(
								"each first face is a tuple of degree n + 1, and the double faces agree",
								By(
									tuple,
									ranges,
									OverlapFaceTuple.At(C, S, next, j, t),
									OverlapFaceTuple.At(C, S, next, i, t),
									OverlapDeleteTwice.At(t, i, j)))
						})
					b.Otherwise(
						"off degree n + 2 both sides are zero",
						func(c *Argument, off Fact) {
							c.Show(
								"the coface vanishes there",
								By(off))
						})
				}))
			operations := a.Conjuncts(
				a.Have(
					"the complex carries the product's operations",
					"«cech»(S).add = «coordinates».add ∧ "+
						"«cech»(S).zero = «coordinates».zero ∧ "+
						"«cech»(S).smul = «coordinates».smul",
					Simp(
						Fwd(SiteCechComplexDef),
						Fwd(chain_complex.ComplexAddDef),
						Fwd(chain_complex.ComplexZeroDef),
						Fwd(chain_complex.ComplexSmulDef)),
					Basic()),
				"the addition",
				"the zero",
				"the scaling")
			differential := a.Have(
				"the differential is the alternating sum of the cofaces",
				Statement{
					Binders: "∀n:num. ∀u:(prod(num, num → prod(M, M)) → D).",
					Hypotheses: []string{
						"u ∈ «cech»(S).terms(n)",
					},
					Conclusion: "«cech»(S).d(n, u) = " +
						"module_sum(«cech»(S).add, " +
						"    «cech»(S).zero, " +
						"    0 .. n + 1, " +
						"    λi:num. «cech»(S).smul(alternating_sign(R.one, R.neg, i), «coface»(n, i, u)))",
				},
				By(
					presheaf,
					inMorphisms,
					operations[0],
					operations[1],
					operations[2],
					SiteCechComplexTerms.At(R, C, F, res, S),
					SiteCechComplexDifferential.At(R, C, F, res, S),
					cechDifferentialCofaces))
			a.Do(SplitConj(
				Case(
					"the alternating sum of linear cofaces satisfying the cosimplicial identities is a differential",
					By(
						modules,
						cofaces,
						identities,
						differential,
						cochain_complex.AlternatingCofaceComplex.At(R,
							a.TermAs[chain_complex.ComplexOps[B, Fun[overlapTuple, D]]]("«cech»(S)"),
							a.TermAs[Fun3[Nat, Nat, Fun[overlapTuple, D], Fun[overlapTuple, D]]]("«coface»")))),
				Case(
					"components identify the degree with the product of section modules",
					Derive(func(b *Argument) {
						p := b.FixAs[Nat]("p")
						N := b.FixAs[Set[overlapTuple]]("N")
						b.Show(
							"the coordinate evaluation is a module isomorphism",
							By(presheaf, inMorphisms, b.Assume(), cechComponentIsomorphism.At(R, C, F, res, S, p, N)))
					})),
			))
		}),
	Reading: "The complex needs no decomposition and S need not cover anything: S is " +
		"asked only to consist of morphisms, which makes a tuple composed with a morphism " +
		"a tuple. The second clause is Yoneda's lemma at each component; it reads the " +
		"module laws of the product only at the components, which live over objects.",
})}

// CechDifferentialCochain — the differential carries a cochain of degree n
// to a cochain of degree n + 1: the Čech complex is a cochain complex.
var CechDifferentialCochain = cechDifferentialCochainThm{family.Add(registry.ProofEntry{
	Name: "CechDifferentialCochain",
	Key:  "prop_1861d24c329ebc39",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A, M). " +
			"∀F:(A → module_ops(B, D)). " +
			"∀res:(M → D → D). " +
			"∀S:set(M). " +
			"∀n:num. " +
			"∀α:(prod(num, num → prod(M, M)) → D).",
		Hypotheses: []string{
			"module_site_presheaf(R, C, F, res)",
			"S ⊆ C.morphisms",
			"α ∈ site_cech_terms(C, F, res, S, n)",
		},
		Conclusion: "site_cech_differential(R, C, F, S, n, α) ∈ site_cech_terms(C, F, res, S, n + 1)",
	}, func(
		a *Argument,
		R *Expr[RingOps[B]],
		C *Expr[CategoryOps[A, M]],
		F *Arrow[A, ModuleOps[B, D]],
		res *Arrow2[M, D, D],
		S *Expr[Set[M]],
		n *Expr[Nat],
		α *Arrow[overlapTuple, D],
		presheaf, inMorphisms, cochain Fact,
	) {
		complex := a.Have(
			"the Čech complex is a cochain complex",
			"cochain_complex(R, «cech»(S))",
			By(presheaf, inMorphisms, SiteCechComplex.At(R, C, F, res, S)))
		a.Show(
			"the coboundary of a cochain complex lands one degree up",
			By(
				cochain,
				SiteCechComplexTerms.At(R, C, F, res, S),
				SiteCechComplexDifferential.At(R, C, F, res, S),
				cochain_complex.CochainCoboundaryIn.Read(complex).At(n, α)))
	}),
})}

// CechDifferentialAlternating — the differential of the Čech complex is
// the alternating sum of its cofaces, written in the operations of the
// complex: at a cochain of degree n, d(n, u) = Σ_{i ∈ 0 .. n + 1} (−1)ⁱ
// «coface»(n, i, u). The form cochain_complex.CofaceCochainMap and
// cochain_complex.CofaceCochainHomotopy read a coface complex in.
var CechDifferentialAlternating = cechDifferentialAlternatingThm{family.Add(registry.ProofEntry{
	Name: "CechDifferentialAlternating",
	Key:  "prop_b21c1cf4f83f9dbb",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A, M). " +
			"∀F:(A → module_ops(B, D)). " +
			"∀res:(M → D → D). " +
			"∀S:set(M). " +
			"∀n:num. " +
			"∀u:(prod(num, num → prod(M, M)) → D).",
		Hypotheses: []string{
			"module_site_presheaf(R, C, F, res)",
			"S ⊆ C.morphisms",
			"u ∈ «cech»(S).terms(n)",
		},
		Conclusion: "«cech»(S).d(n, u) = " +
			"module_sum(«cech»(S).add, " +
			"    «cech»(S).zero, " +
			"    0 .. n + 1, " +
			"    λi:num. «cech»(S).smul(alternating_sign(R.one, R.neg, i), «coface»(n, i, u)))",
		Abbrev: Abbrev{
			{Name: "all", Text: "{t:prod(num, num → prod(M, M)) | t ∈ overlap_tuples(C, S, fst(t))}"},
		},
	}, func(
		a *Argument,
		R *Expr[RingOps[B]],
		C *Expr[CategoryOps[A, M]],
		F *Arrow[A, ModuleOps[B, D]],
		res *Arrow2[M, D, D],
		S *Expr[Set[M]],
		n *Expr[Nat],
		u *Arrow[overlapTuple, D],
		presheaf, inMorphisms, cochain Fact,
	) {
		a.Show(
			"the complex carries the product's operations and the alternating face sum as its differential",
			By(
				presheaf,
				inMorphisms,
				a.Have(
					"the complex carries the product's operations",
					"«cech»(S).add = «coordinates».add ∧ "+
						"«cech»(S).zero = «coordinates».zero ∧ "+
						"«cech»(S).smul = «coordinates».smul",
					Simp(
						Fwd(SiteCechComplexDef),
						Fwd(chain_complex.ComplexAddDef),
						Fwd(chain_complex.ComplexZeroDef),
						Fwd(chain_complex.ComplexSmulDef)),
					Basic()),
				SiteCechComplexTerms.At(R, C, F, res, S),
				SiteCechComplexDifferential.At(R, C, F, res, S),
				cochain,
				cechDifferentialCofaces.At(R, C, F, res, S, n, u)))
	}),
})}
