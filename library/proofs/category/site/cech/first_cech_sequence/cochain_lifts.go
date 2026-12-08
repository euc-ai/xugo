// Cochains lifted along a short exact sequence: a lift of the restrictions
// of a section of the quotient has a coboundary that is the image of a
// cocycle of the kernel; two cochains of the middle term with one image
// differ by the image of a cochain of the kernel; and when the middle term
// has no first Čech cohomology, the connecting map is onto the first Čech
// cohomology of the kernel, with kernel the image of the middle sections.

package first_cech_sequence

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/chain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/cochain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/category/site/cech/cech_complex"
	"github.com/euc-ai/xugo/library/proofs/category/site/site"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/registry"
)

// firstCechClass is the Go type of a first Čech class: a set of pairs of a
// covering family and a cochain on it.
type firstCechClass[D TypePhantom] = Set[Prod[Set[M], Fun[overlapTuple, D]]]

type overlapTuple = Prod[Nat, Fun[Nat, Prod[M, M]]]

// CechLiftConnectingCocycle — for a short exact sequence 0 → F' → F → F” → 0,
// a 0-cochain b of F lifting the restrictions of a section of F” to a
// covering family has a coboundary that is the image of a 1-cocycle of F':
// the coboundary is sent to the coboundary of the restrictions, which is
// zero, so it lies in F', and the image of its coboundary is zero, so by
// injectivity in degree two it is a cocycle.
var CechLiftConnectingCocycle = cechLiftConnectingCocycleThm{family.Add(registry.ProofEntry{
	Name: "CechLiftConnectingCocycle",
	Key:  "prop_7653a6976cff3754",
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
			"∀U:A. " +
			"∀s:H. " +
			"∀S:set(M). " +
			"∀b:(prod(num, num → prod(M, M)) → E).",
		Hypotheses: []string{
			"coverage(C, J)",
			"site_short_exact(R, C, J, F', res', F, res, F'', res'', i, p)",
			"U ∈ C.objects",
			"S ∈ J(U)",
			"s ∈ F''(U).carrier",
			"b ∈ site_cech_terms(C, F, res, S, 0)",
			"site_cech_map(C, F'', S, p, b) = site_cech_augmentation(C, F'', res'', S, s)",
		},
		Conclusion: "∃c:(prod(num, num → prod(M, M)) → D). " +
			"    c ∈ cocycles(«kernel complex», 1) ∧ site_cech_map(C, F, S, i, c) = «middle complex».d(0, b)",
		Abbrev: Abbrev{
			{Name: "kernel complex", Text: "site_cech_complex(R, C, F', res', S)"},
			{Name: "middle complex", Text: "site_cech_complex(R, C, F, res, S)"},
			{Name: "quotient complex", Text: "site_cech_complex(R, C, F'', res'', S)"},
		},
	}, func(
		a *Argument,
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
		U *Expr[A],
		s *Expr[H],
		S *Expr[Set[M]],
		b *Arrow[overlapTuple, E],
		given Fact,
	) {
		type KCo = Fun[overlapTuple, D]
		type MCo = Fun[overlapTuple, E]
		type QCo = Fun[overlapTuple, H]
		h := a.Conjuncts(
			given,
			"the coverage",
			"the short exact sequence",
			"the base object",
			"the covering family",
			"the section of the quotient",
			"the lift is a 0-cochain",
			"the lift maps to the restrictions of the section")
		laws := a.Conjuncts(
			a.Unfolded(h[1], site.SiteShortExactDef),
			"the kernel sheaf",
			"the middle sheaf",
			"the quotient sheaf",
			"the inclusion map",
			"the quotient map",
			"objectwise injectivity and exactness",
			"local surjectivity")
		kernelSheaf, middleSheaf, quotientSheaf, inclusionMap, quotientMap, objectwiseExact :=
			laws[0], laws[1], laws[2], laws[3], laws[4], laws[5]
		arrows := a.Have(
			"the cover is a family of morphisms",
			"S ⊆ C.morphisms",
			Simp(Fwd(set_basic.SubsetDef)),
			Derive(func(e *Argument) {
				f := e.FixAs[M]("f")
				e.Show(
					"a member of a covering family is a morphism",
					By(h[2], h[3], e.Assume(), site.CoverageArrows.Read(h[0]).AsFact().At(U, S, f)))
			}))
		pre := a.Conjuncts(
			a.Have(
				"the sequence terms are presheaves of modules",
				"module_site_presheaf(R, C, F', res') ∧ "+
					"module_site_presheaf(R, C, F, res) ∧ "+
					"module_site_presheaf(R, C, F'', res'')",
				By(
					kernelSheaf,
					middleSheaf,
					quotientSheaf,
					site.ModuleSiteSheafDef.At(R, C, J, FPrime, resPrime),
					site.ModuleSiteSheafDef.At(R, C, J, F, res),
					site.ModuleSiteSheafDef.At(R, C, J, FDoublePrime, resDoublePrime))),
			"the kernel presheaf",
			"the middle presheaf",
			"the quotient presheaf")
		complexes := a.Have(
			"the kernel and middle complexes are cochain complexes",
			"cochain_complex(R, «kernel complex») ∧ cochain_complex(R, «middle complex»)",
			By(
				arrows,
				pre[0],
				pre[1],
				cech_complex.SiteCechComplex.At(R, C, FPrime, resPrime, S),
				cech_complex.SiteCechComplex.At(R, C, F, res, S)))
		qmap := a.Have(
			"the quotient is a cochain map",
			"cochain_map(R, «middle complex», «quotient complex», λm:num. site_cech_map(C, F'', S, p))",
			By(
				arrows,
				quotientMap,
				pre[1],
				pre[2],
				cech_complex.CechCochainMap.At(R, C, F, res, FDoublePrime, resDoublePrime, S, p)))
		inc := a.Have(
			"the inclusion is a cochain map",
			"cochain_map(R, «kernel complex», «middle complex», λm:num. site_cech_map(C, F, S, i))",
			By(
				arrows,
				inclusionMap,
				pre[0],
				pre[1],
				cech_complex.CechCochainMap.At(R, C, FPrime, resPrime, F, res, S, i)))
		zero, one, two := a.Ctx().Nat(0), a.Ctx().Nat(1), a.Ctx().Nat(2)
		qs := a.TermAs[chain_complex.ComplexOps[B, QCo]]("«quotient complex»")
		db := a.TermAs[MCo]("«middle complex».d(0, b)")
		augCycle := a.Have(
			"the restrictions of the section are a 0-cocycle",
			"site_cech_augmentation(C, F'', res'', S, s) ∈ cocycles(«quotient complex», 0)",
			By(
				h[0],
				h[2],
				h[3],
				h[4],
				pre[2],
				site.CoveringFamilyArrows.At(C, J, U, S),
				cech_complex.CechAugmentationCocycle.At(R, C, FDoublePrime, resDoublePrime, U, S, s)))
		support := a.Have(
			"the lift is a cochain of the middle complex",
			"b ∈ «middle complex».terms(0)",
			Simp(Fwd(cech_complex.SiteCechComplexDef), Fwd(chain_complex.ComplexTermsDef)),
			By(h[5]))
		augKills := a.Have(
			"the quotient differential kills the restrictions of the section",
			"«quotient complex».d(0, site_cech_augmentation(C, F'', res'', S, s)) = «quotient complex».zero",
			BySets(augCycle, cochain_complex.CocyclesDef.At(qs, zero)))
		succ := a.Have(
			"one is the successor of zero",
			"0 + 1 = 1",
			ByArith())
		pKills := a.Have(
			"the quotient map kills the coboundary of the lift",
			"site_cech_map(C, F'', S, p, «middle complex».d(0, b)) = «quotient complex».zero",
			By(support, h[6], augKills, succ, cochain_complex.CochainMapSquare.Read(qmap).AsFact().At(zero, b)))
		dbIn := a.Have(
			"the coboundary is a cochain of degree one",
			"«middle complex».d(0, b) ∈ site_cech_terms(C, F, res, S, 1)",
			Simp(Fwd(cech_complex.SiteCechComplexDef), Fwd(chain_complex.ComplexDifferentialDef)),
			By(arrows, pre[1], h[5], succ, cech_complex.CechDifferentialCochain.At(R, C, F, res, S, zero, b)))
		c, from := a.ObtainAs[KCo](
			"lift the coboundary through the inclusion",
			"∃c:(prod(num, num → prod(M, M)) → D). "+
				"    c ∈ site_cech_terms(C, F', res', S, 1) ∧ "+
				"    site_cech_map(C, F, S, i, c) = «middle complex».d(0, b)",
			By(
				h[1],
				arrows,
				pKills,
				dbIn,
				At(
					CechTermKernelPreimage,
					R,
					C,
					J,
					FPrime,
					resPrime,
					F,
					res,
					FDoublePrime,
					resDoublePrime,
					i,
					p,
					S,
					one,
					db)))
		term1 := a.Have(
			"the preimage is a cochain of the kernel complex",
			"c ∈ «kernel complex».terms(1)",
			Simp(Fwd(cech_complex.SiteCechComplexDef), Fwd(chain_complex.ComplexTermsDef)),
			By(from))
		tuplewise := a.Have(
			"over the source of a tuple of degree two the inclusion is injective",
			Statement{
				Binders:    "∀t:prod(num, num → prod(M, M)).",
				Hypotheses: []string{"t ∈ overlap_tuples(C, S, 2)"},
				Conclusion: "injective_on(F'(overlap_source(C, t)).carrier, i(overlap_source(C, t)))",
			},
			Derive(func(e *Argument) {
				t := e.FixAs[overlapTuple]("t")
				in := e.Assume()
				e.Show(
					"the source of the tuple is an object",
					By(
						site.CoverageCategory.Read(h[0]).AsFact(),
						in,
						cech_complex.OverlapSourceObject.At(C, S, two, t),
						objectwiseExact.At(e.TermAs[A]("overlap_source(C, t)"))))
			}))
		injective := a.Have(
			"the inclusion in degree two is injective",
			"injective_on(«kernel complex».terms(2), site_cech_map(C, F, S, i))",
			Simp(Fwd(cech_complex.SiteCechComplexDef), Fwd(chain_complex.ComplexTermsDef)),
			By(tuplewise, cech_complex.CechDegreeMapInjective.At(C, FPrime, resPrime, F, S, i, two)))
		kernel := a.Have(
			"the inclusion has no kernel in degree two",
			Statement{
				Binders: "∀x:(prod(num, num → prod(M, M)) → D).",
				Hypotheses: []string{
					"x ∈ «kernel complex».terms(2)",
					"site_cech_map(C, F, S, i, x) = «middle complex».zero",
				},
				Conclusion: "x = «kernel complex».zero",
			},
			Derive(func(e *Argument) {
				x := e.FixAs[KCo]("x")
				in := e.Assume()
				i2 := e.Have(
					"the inclusion is linear in degree two",
					"module_homomorphism(R, "+
						"    complex_module(«kernel complex», 2), "+
						"    complex_module(«middle complex», 2), "+
						"    site_cech_map(C, F, S, i))",
					By(cochain_complex.CochainMapHom.Read(inc).AsFact().At(two)))
				origin := e.Have(
					"the zero cochain lies in degree two and maps to zero",
					"«kernel complex».zero ∈ «kernel complex».terms(2) ∧ "+
						"site_cech_map(C, F, S, i, «kernel complex».zero) = «middle complex».zero",
					By(
						chain_complex.ComplexModuleDef,
						module_record.ModCarrierDef,
						module_record.ModZeroDef,
						group.OneIn.Read(module.AddGroupOn.Read(module_homomorphism.HomSource.Read(i2))),
						module_homomorphism.HomZero.Read(i2)))
				e.Show(
					"injectivity in degree two identifies x with zero",
					By(
						in,
						origin,
						e.Unfolded(injective, functions.InjectiveOnDef).At(x, e.TermAs[KCo]("«kernel complex».zero"))))
			}))
		middle := a.Have(
			"the middle complex is a cochain complex",
			"cochain_complex(R, «middle complex»)",
			By(complexes))
		kernelComplex := a.Have(
			"the kernel complex is a cochain complex",
			"cochain_complex(R, «kernel complex»)",
			By(complexes))
		boundary := a.Have(
			"the coboundary of the lift is a coboundary of degree one",
			"«middle complex».d(0, b) ∈ coboundaries(«middle complex», 1)",
			By(
				support,
				succ,
				cochain_complex.CoboundariesSucc.Read(middle).AsFact().At(zero),
				set_image.FunInImage.At(
					a.TermAs[Fun[MCo, MCo]]("«middle complex».d(0)"),
					a.TermAs[Set[MCo]]("«middle complex».terms(0)"),
					b)))
		image := a.Have(
			"the image of the preimage is a coboundary, hence a cocycle",
			"site_cech_map(C, F, S, i, c) ∈ cocycles(«middle complex», 1)",
			BySets(from, boundary, cochain_complex.CoboundariesSubsetCocycles.Read(middle).AsFact().At(one)))
		cycle := a.Have(
			"the preimage is a cocycle, its image being one",
			"c ∈ cocycles(«kernel complex», 1)",
			By(inc, kernel, term1, image, cochain_complex.TrivialKernelReflectsCocycle.Read(kernelComplex)))
		a.Take(c)
		a.Show(
			"the preimage is the cocycle",
			By(cycle, from))
	}),
})}

// CechEqualProjectionsDifference — two cochains of the middle term of a short
// exact sequence with one image in the quotient differ by the image of a
// cochain of the kernel.
var CechEqualProjectionsDifference = cechEqualProjectionsDifferenceThm{family.Add(registry.ProofEntry{
	Name: "CechEqualProjectionsDifference",
	Key:  "prop_e100f4b1749adea3",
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
			"∀S:set(M). " +
			"∀n:num. " +
			"∀u v:(prod(num, num → prod(M, M)) → E).",
		Hypotheses: []string{
			"site_short_exact(R, C, J, F', res', F, res, F'', res'', i, p)",
			"S ⊆ C.morphisms",
			"u ∈ site_cech_terms(C, F, res, S, n)",
			"v ∈ site_cech_terms(C, F, res, S, n)",
			"site_cech_map(C, F'', S, p, u) = site_cech_map(C, F'', S, p, v)",
		},
		Conclusion: "∃c:(prod(num, num → prod(M, M)) → D). " +
			"    c ∈ site_cech_terms(C, F', res', S, n) ∧ " +
			"    site_cech_map(C, F, S, i, c) = «middle complex».add(u, «middle complex».neg(v))",
		Abbrev: Abbrev{
			{Name: "middle complex", Text: "site_cech_complex(R, C, F, res, S)"},
			{Name: "quotient complex", Text: "site_cech_complex(R, C, F'', res'', S)"},
		},
	}, func(
		a *Argument,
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
		n *Expr[Nat],
		u, v *Arrow[overlapTuple, E],
		given Fact,
	) {
		type MCo = Fun[overlapTuple, E]
		type QCo = Fun[overlapTuple, H]
		h := a.Conjuncts(
			given,
			"the short exact sequence",
			"the cover is a family of morphisms",
			"the first cochain",
			"the second cochain",
			"the two have one image")
		laws := a.Conjuncts(
			a.Unfolded(h[0], site.SiteShortExactDef),
			"the kernel sheaf",
			"the middle sheaf",
			"the quotient sheaf",
			"the inclusion map",
			"the quotient map",
			"objectwise injectivity and exactness",
			"local surjectivity")
		middleSheaf, quotientSheaf, quotientMap := laws[1], laws[2], laws[4]
		preF := a.Have(
			"the middle sheaf is a presheaf of modules",
			"module_site_presheaf(R, C, F, res)",
			By(middleSheaf, site.ModuleSiteSheafDef.At(R, C, J, F, res)))
		preQ := a.Have(
			"the quotient sheaf is a presheaf of modules",
			"module_site_presheaf(R, C, F'', res'')",
			By(quotientSheaf, site.ModuleSiteSheafDef.At(R, C, J, FDoublePrime, resDoublePrime)))
		cochainMap := a.Have(
			"the quotient map acts on Čech cochains",
			"cochain_map(R, «middle complex», «quotient complex», λk:num. site_cech_map(C, F'', S, p))",
			By(
				preF,
				preQ,
				h[1],
				quotientMap,
				cech_complex.CechCochainMap.At(R, C, F, res, FDoublePrime, resDoublePrime, S, p)))
		linear := a.Have(
			"it is linear in degree n",
			"module_homomorphism(R, "+
				"    complex_module(«middle complex», n), "+
				"    complex_module(«quotient complex», n), "+
				"    site_cech_map(C, F'', S, p))",
			By(cochain_complex.CochainMapHom.Read(cochainMap).AsFact().At(n)))
		degrees := a.Have(
			"the degree modules compute with the cochain operations",
			"complex_module(«middle complex», n).carrier = site_cech_terms(C, F, res, S, n) ∧ "+
				"complex_module(«middle complex», n).add = «middle complex».add ∧ "+
				"complex_module(«middle complex», n).neg = «middle complex».neg ∧ "+
				"complex_module(«quotient complex», n).zero = «quotient complex».zero",
			Simp(
				Fwd(chain_complex.ComplexModuleDef),
				Fwd(module_record.ModCarrierDef),
				Fwd(module_record.ModAddDef),
				Fwd(module_record.ModNegDef),
				Fwd(module_record.ModZeroDef),
				Fwd(cech_complex.SiteCechComplexDef),
				Fwd(chain_complex.ComplexTermsDef)),
			Basic())
		Mn := a.TermAs[ModuleOps[B, MCo]]("complex_module(«middle complex», n)")
		Qn := a.TermAs[ModuleOps[B, QCo]]("complex_module(«quotient complex», n)")
		pMap := a.TermAs[Fun[MCo, QCo]]("site_cech_map(C, F'', S, p)")
		difference := a.Have(
			"the difference is a cochain of degree n",
			"«middle complex».add(u, «middle complex».neg(v)) ∈ site_cech_terms(C, F, res, S, n)",
			By(h[2], h[3], degrees, linear, module_homomorphism.HomSub.At(R, Mn, Qn, pMap, u, v)))
		killed := a.Have(
			"the quotient map kills the difference",
			"site_cech_map(C, F'', S, p, «middle complex».add(u, «middle complex».neg(v))) = "+
				"«quotient complex».zero",
			By(
				h[2],
				h[3],
				h[4],
				degrees,
				linear,
				module_homomorphism.HomSubEqualImages.At(R, Mn, Qn, pMap, u, v)))
		a.Show(
			"the difference lifts through the inclusion",
			By(
				h[0],
				h[1],
				difference,
				killed,
				At(
					CechTermKernelPreimage,
					R,
					C,
					J,
					FPrime,
					resPrime,
					F,
					res,
					FDoublePrime,
					resDoublePrime,
					i,
					p,
					S,
					n,
					a.TermAs[MCo]("«middle complex».add(u, «middle complex».neg(v))"))))
	}),
})}

// CechConnectingOntoKernel — when the middle term of a short exact sequence
// 0 → F' → F → F” → 0 has no first Čech cohomology at U, the connecting map is
// a linear map onto the first Čech cohomology of F' at U, and its kernel is
// the image of the sections of F over U.
var CechConnectingOntoKernel = cechConnectingOntoKernelThm{family.Add(registry.ProofEntry{
	Name: "CechConnectingOntoKernel",
	Key:  "prop_1378dd6d72bbfdfa",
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
			"∀U:A.",
		Hypotheses: []string{
			"coverage(C, J)",
			"site_short_exact(R, C, J, F', res', F, res, F'', res'', i, p)",
			"U ∈ C.objects",
			"∀γ:set(prod(set(M), prod(num, num → prod(M, M)) → E)). γ ∈ «first».carrier ⇒ γ = «first».zero",
		},
		Conclusion: "module_homomorphism(R, F''(U), «firstKernel», «connecting») ∧ " +
			"image(«connecting», F''(U).carrier) = «firstKernel».carrier ∧ " +
			"group_kernel(«firstKernel».zero, F''(U).carrier, «connecting») = image(p(U), F(U).carrier)",
		Abbrev: Abbrev{
			{Name: "firstKernel", Text: "site_first_cohomology(R, C, J, F', res', U)"},
			{Name: "connecting", Text: "site_connecting_map(R, C, J, F', res', F, res, F'', res'', i, p, U)"},
			{Name: "firstI", Text: "site_first_cohomology_map(R, C, J, F, res, U, i)"},
		},
	}, func(
		a *Argument,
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
		U *Expr[A],
		given Fact,
	) {
		type KClass = firstCechClass[D]
		type FClass = firstCechClass[E]
		h := a.Conjuncts(
			given,
			"the coverage",
			"the short exact sequence",
			"the object",
			"the middle term has no first Čech cohomology")
		sequence := a.Conjuncts(
			GroupPremises(
				h[0],
				h[1],
				h[2],
				At(CechFirstSequence, R, C, J, FPrime, resPrime, F, res, FDoublePrime, resDoublePrime, i, p, U)),
			"the connecting map is linear",
			"the first inclusion is linear",
			"the first projection is linear",
			"exactness at the quotient sections",
			"exactness at the first cohomology of the kernel",
			"exactness at the first cohomology of the middle",
			"naturality of the connecting map")
		connecting := a.TermAs[Fun[H, KClass]]("«connecting»")
		firstI := a.TermAs[Fun[KClass, FClass]]("«firstI»")
		kernel := a.Have(
			"the kernel of the connecting map is the image of the middle sections",
			"group_kernel(«firstKernel».zero, F''(U).carrier, «connecting») = image(p(U), F(U).carrier)",
			By(
				sequence[3],
				module_homomorphism.ExactAtDef.At(
					a.TermAs[KClass]("«firstKernel».zero"),
					a.TermAs[Set[E]]("F(U).carrier"),
					a.TermAs[Set[H]]("F''(U).carrier"),
					a.TermAs[Fun[E, H]]("p(U)"),
					connecting)))
		image := a.Have(
			"the image of the connecting map is the kernel of the first inclusion",
			"image(«connecting», F''(U).carrier) = group_kernel(«first».zero, «firstKernel».carrier, «firstI»)",
			By(
				sequence[4],
				module_homomorphism.ExactAtDef.At(
					a.TermAs[FClass]("«first».zero"),
					a.TermAs[Set[H]]("F''(U).carrier"),
					a.TermAs[Set[KClass]]("«firstKernel».carrier"),
					connecting,
					firstI)))
		onto := a.Have(
			"every class of the kernel is a connecting image",
			"image(«connecting», F''(U).carrier) = «firstKernel».carrier",
			Derive(func(c *Argument) {
				members := c.Have(
					"the connecting image and the first Čech cohomology of the kernel have the same classes",
					"∀γ:set(prod(set(M), prod(num, num → prod(M, M)) → D)). "+
						"    γ ∈ image(«connecting», F''(U).carrier) ⇔ γ ∈ «firstKernel».carrier",
					Derive(func(d *Argument) {
						gamma := d.FixAs[KClass]("γ")
						inKernel := group_homomorphism.InKernel.At(
							d.TermAs[FClass]("«first».zero"),
							d.TermAs[Set[KClass]]("«firstKernel».carrier"),
							firstI,
							gamma)
						d.Iff()
						d.Forward(
							"a connecting image lies in the kernel of the first inclusion",
							func(e *Argument, in Fact) {
								e.Show(
									"the kernel lies in its source",
									By(in, image, inKernel))
							})
						d.Backward(
							"the first inclusion sends every class to zero",
							func(e *Argument, in Fact) {
								mapped := e.TermAs[FClass]("«firstI»(γ)")
								carrier := e.Have(
									"the image of the class is a class of the middle term",
									"«firstI»(γ) ∈ «first».carrier",
									By(in, module_homomorphism.HomIn.Read(sequence[1]).AsFact().At(gamma)))
								e.Show(
									"it is zero, and exactness gives the connecting preimage",
									By(in, carrier, h[3].At(mapped), image, inKernel))
							})
					}))
				c.Show(
					"two sets with the same members are equal",
					By(
						members,
						set_basic.Extension.At(
							c.TermAs[Set[KClass]]("image(«connecting», F''(U).carrier)"),
							c.TermAs[Set[KClass]]("«firstKernel».carrier"))))
			}))
		a.Show(
			"the connecting map is linear and onto, with the image of the middle sections for its kernel",
			By(sequence[0], onto, kernel))
	}),
})}
