// leray.go — Leray's theorem, and the two towers of connecting maps whose
// comparison it is: the Čech tower on the covering family and the Godement
// tower over U, each read on the sections over U.

package sheaf_cech_comparison

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/chain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/cochain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/cohomology_long_exact"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/category/site/cech/cech_complex"
	"github.com/euc-ai/xugo/library/proofs/category/site/godement/godement_acyclic"
	"github.com/euc-ai/xugo/library/proofs/category/site/sheaf_cohomology"
	"github.com/euc-ai/xugo/library/proofs/category/site/site"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/registry"
)

// lerayCechTowerOnSections — on a covering family S of U whose overlap
// components carry no cohomology of F in positive degrees, the Čech tower of
// the rows of the Godement resolution, read on the sections of Z^(n+1) over U
// through their Čech classes of degree 0, is a homomorphism onto the Čech
// classes of F of degree n + 1 whose kernel is the image of the sections of
// G^n under d^n. On the rows lerayCechRows makes exact the tower presents
// those classes as the cokernel of the class map of d^n out of the classes of
// G^n (CoconnectingTowerIsomorphism), and the classes of sections, isomorphisms
// natural in d^n, carry that cokernel back to the sections
// (CokernelAlongIsomorphisms).
var lerayCechTowerOnSections = lerayCechTowerOnSectionsThm{family.Add(registry.ProofEntry{
	Name: "lerayCechTowerOnSections",
	Key:  "prop_ebf909f248e0f1fa",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A, M). " +
			"∀J:(A → set(set(M))). " +
			"∀X:set(I). " +
			"∀P:(I → A → set(Z)). " +
			"∀a:(I → M → Z → Z). " +
			"∀F:(A → module_ops(B, D)). " +
			"∀res:(M → D → D). " +
			"∀U:A. " +
			"∀S:set(M). " +
			"∀n:num.",
		Hypotheses: []string{
			"decomposable_coverage(C, J)",
			"conservative_points(C, J, X, P, a)",
			"module_site_sheaf(R, C, J, F, res)",
			"U ∈ C.objects",
			"S ∈ J(U)",
			"«acyclicOverlaps»(S)",
		},
		Conclusion: "module_homomorphism(R, " +
			"    «godementCycleSheaf»(n + 1, U), " +
			"    cohomology_module(«lerayCechF», n + 1), " +
			"    «lerayCechTower»(n) ∘ «cycleClass») ∧ " +
			"image(«lerayCechTower»(n) ∘ «cycleClass», «godementCycleSheaf»(n + 1, U).carrier) = " +
			"cohomology_module(«lerayCechF», n + 1).carrier ∧ " +
			"group_kernel(cohomology_module(«lerayCechF», n + 1).zero, " +
			"    «godementCycleSheaf»(n + 1, U).carrier, " +
			"    «lerayCechTower»(n) ∘ «cycleClass») = " +
			"image(«godementDifferential»(n, U), «godementTerm»(n, U).carrier)",
		Abbrev: Abbrev{
			{Name: "cycleClass", Text: "cech_section_class(R, " +
				"    C, " +
				"    «godementCycleSheaf»(n + 1), " +
				"    «godementRestriction»(n + 1), " +
				"    S)"},
		},
	}, func(
		arg *Argument,
		R *Expr[RingOps[B]],
		C *Expr[CategoryOps[A, M]],
		J *Arrow2[A, Set[M], Bool],
		X *Expr[Set[I]],
		P *Expr[Fun3[I, A, Z, Bool]],
		a *Expr[Fun3[I, M, Z, Z]],
		F *Arrow[A, ModuleOps[B, D]],
		res *Arrow2[M, D, D],
		U *Expr[A],
		S *Expr[Set[M]],
		n *Expr[Nat],
		decomposable, points, sheaf, object, covers, acyclic Fact,
	) {
		type cechTrees = cechCochain[treeClass]
		cover := cech_complex.DecomposableCoverageCoverage.Read(decomposable)
		zero := arg.TermAs[Nat]("0")
		resolution := arg.Conjuncts(
			GroupPremises(
				cover, points, sheaf, sheaf_cohomology.GodementKernelRows.At(R, C, J, X, P, a, F, res)),
			"the rows 0 → Z^k → G^k → Z^(k+1) → 0 of the Godement resolution are short exact",
			"and so is its foot")
		// Its row at n: the sheaves G^n and Z^(n+1), and the differential d^n between them.
		row := arg.Simplified(resolution[0].At(n))
		termSheaf := site.ShortExactSheaf.Read(row)
		cycleSheaf := site.ShortExactQuotientSheaf.Read(row)
		projection := site.ShortExactProjection.Read(row)
		Gn := arg.TermAs[sheafOfTrees]("«godementTerm»(n)")
		rn := arg.TermAs[treeRestriction]("«godementRestriction»(n)")
		Zn1 := arg.TermAs[sheafOfTrees]("«godementCycleSheaf»(n + 1)")
		rn1 := arg.TermAs[treeRestriction]("«godementRestriction»(n + 1)")
		dn := arg.TermAs[treeMap]("«godementDifferential»(n)")
		cechRows := arg.Conjuncts(
			GroupPremises(
				decomposable,
				points,
				sheaf,
				object,
				covers,
				acyclic,
				lerayCechRows.At(R, C, J, X, P, a, F, res, U, S)),
			"the Čech rows 0 → Z^k → G^k → Z^(k+1) → 0 on S are short exact",
			"and so is their foot",
			"and the Čech complexes of the G^k have no cohomology in positive degrees")
		cechF := arg.TermAs[chain_complex.ComplexOps[B, cechCochain[D]]]("«lerayCechF»")
		cechZn1 := arg.TermAs[chain_complex.ComplexOps[B, cechTrees]]("«lerayCechZ»(n + 1)")
		cechProjection := arg.TermAs[Fun2[Nat, cechTrees, cechTrees]]("«lerayCechProj»(n)")
		cechExact := arg.Have(
			"so each Čech complex of the G^k is exact in every positive degree",
			"∀k m:num. cochain_exact_at(«lerayCechG»(k), m + 1)",
			By(cechRows[2], cochain_complex.CochainExactAtDef))
		tower := GroupPremises(
			cechRows[0],
			cechRows[1],
			cechExact,
			cohomology_long_exact.CoconnectingTowerIsomorphism.At(
				R,
				cechF,
				arg.TermAs[Fun[Nat, chain_complex.ComplexOps[B, cechTrees]]]("«lerayCechZ»"),
				arg.TermAs[Fun[Nat, chain_complex.ComplexOps[B, cechTrees]]]("«lerayCechG»"),
				arg.TermAs[Fun3[Nat, Nat, cechTrees, cechTrees]]("«lerayCechIncl»"),
				arg.TermAs[Fun3[Nat, Nat, cechTrees, cechTrees]]("«lerayCechProj»"),
				arg.TermAs[Fun2[Nat, cechCochain[D], cechTrees]]("«lerayCechUnit»"),
				n))
		cechRow := arg.Simplified(cechRows[0].At(n))
		classMap := GroupPremises(
			cohomology_long_exact.ShortExactCochainQuotientComplex.Read(cechRow),
			cohomology_long_exact.ShortExactCochainProjectionMap.Read(cechRow),
			cochain_complex.CohomologyMapHom.Read(
				cohomology_long_exact.ShortExactCochainMiddleComplex.Read(cechRow)).At(
				cechZn1, cechProjection, zero))
		// The sections and their Čech classes: an isomorphism on Z^(n+1) and on
		// G^n, natural in d^n.
		cycleClasses := GroupPremises(
			cover, cycleSheaf, object, covers, cech_complex.CechZeroSections.At(R, C, J, Zn1, rn1, U, S))
		termClasses := GroupPremises(
			cover, termSheaf, object, covers, cech_complex.CechZeroSections.At(R, C, J, Gn, rn, U, S))
		natural := GroupPremises(
			cover,
			site.ModuleSheafPresheaf.Read(termSheaf),
			site.ModuleSheafPresheaf.Read(cycleSheaf),
			projection,
			object,
			covers,
			At(cech_complex.CechZeroSectionsNaturality, R, C, J, Gn, rn, Zn1, rn1, dn, U, S))
		Xs := arg.TermAs[ModuleOps[B, treeClass]]("«godementCycleSheaf»(n + 1, U)")
		Ys := arg.TermAs[ModuleOps[B, treeClass]]("«godementTerm»(n, U)")
		Xc := arg.TermAs[ModuleOps[B, Set[cechTrees]]]("cohomology_module(«lerayCechZ»(n + 1), 0)")
		Yc := arg.TermAs[ModuleOps[B, Set[cechTrees]]]("cohomology_module(«lerayCechG»(n), 0)")
		K := arg.TermAs[ModuleOps[B, Set[cechCochain[D]]]]("cohomology_module(«lerayCechF», n + 1)")
		T := arg.TermAs[Fun[Set[cechTrees], Set[cechCochain[D]]]]("«lerayCechTower»(n)")
		α := arg.TermAs[Fun[treeClass, Set[cechTrees]]]("«cycleClass»")
		β := arg.TermAs[Fun[treeClass, Set[cechTrees]]](
			"cech_section_class(R, C, «godementTerm»(n), «godementRestriction»(n), S)")
		d := arg.TermAs[Fun[treeClass, treeClass]]("«godementDifferential»(n, U)")
		q := arg.TermAs[Fun[Set[cechTrees], Set[cechTrees]]](
			"cohomology_map(«lerayCechZ»(n + 1), «lerayCechProj»(n), 0)")
		arg.Show(
			"the classes of sections carry the tower's cokernel "+
				"back to the sections: its kernel is the image of d^n",
			By(
				cycleClasses,
				termClasses,
				GroupPremises(object, site.SheafMapLinear.Read(projection).AsFact().At(U)),
				classMap,
				natural,
				tower,
				module_homomorphism.CokernelAlongIsomorphisms.At(R, Xs, Xc, Ys, Yc, K, α, β, d, q, T)))
	}),
})}

// lerayGodementTowerOnSections — the Godement tower of the rows of the
// Godement resolution of F over U, read on the sections of Z^(n+1) over U
// through their Godement classes of degree 0, is a homomorphism onto the
// Godement classes of F of degree n + 1 whose kernel is the image of the
// sections of G^n under d^n: the twin of lerayCechTowerOnSections, on the
// rows GodementCohomologyTower makes exact, which need nothing of a cover.
var lerayGodementTowerOnSections = lerayGodementTowerOnSectionsThm{family.Add(registry.ProofEntry{
	Name: "lerayGodementTowerOnSections",
	Key:  "prop_6c11b983413a5a63",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A, M). " +
			"∀J:(A → set(set(M))). " +
			"∀X:set(I). " +
			"∀P:(I → A → set(Z)). " +
			"∀a:(I → M → Z → Z). " +
			"∀F:(A → module_ops(B, D)). " +
			"∀res:(M → D → D). " +
			"∀U:A. " +
			"∀n:num.",
		Hypotheses: []string{
			"coverage(C, J)",
			"conservative_points(C, J, X, P, a)",
			"module_site_sheaf(R, C, J, F, res)",
			"U ∈ C.objects",
		},
		Conclusion: "module_homomorphism(R, " +
			"    «godementCycleSheaf»(n + 1, U), " +
			"    cohomology_module(«lerayGodementF», n + 1), " +
			"    «lerayGodementTower»(n) ∘ «cycleClass») ∧ " +
			"image(«lerayGodementTower»(n) ∘ «cycleClass», «godementCycleSheaf»(n + 1, U).carrier) = " +
			"cohomology_module(«lerayGodementF», n + 1).carrier ∧ " +
			"group_kernel(cohomology_module(«lerayGodementF», n + 1).zero, " +
			"    «godementCycleSheaf»(n + 1, U).carrier, " +
			"    «lerayGodementTower»(n) ∘ «cycleClass») = " +
			"image(«godementDifferential»(n, U), «godementTerm»(n, U).carrier)",
		Abbrev: Abbrev{
			{Name: "cycleClass", Text: "godement_section_class(R, " +
				"    C, " +
				"    X, " +
				"    P, " +
				"    a, " +
				"    «godementCycleSheaf»(n + 1), " +
				"    «godementRestriction»(n + 1), " +
				"    U)"},
		},
	}, func(
		arg *Argument,
		R *Expr[RingOps[B]],
		C *Expr[CategoryOps[A, M]],
		J *Arrow2[A, Set[M], Bool],
		X *Expr[Set[I]],
		P *Expr[Fun3[I, A, Z, Bool]],
		a *Expr[Fun3[I, M, Z, Z]],
		F *Arrow[A, ModuleOps[B, D]],
		res *Arrow2[M, D, D],
		U *Expr[A],
		n *Expr[Nat],
		cover, points, sheaf, object Fact,
	) {
		type godementTrees = leraySheafCochain[treeClass]
		type godementCochain = leraySheafCochain[D]
		zero := arg.TermAs[Nat]("0")
		resolution := arg.Conjuncts(
			GroupPremises(
				cover, points, sheaf, sheaf_cohomology.GodementKernelRows.At(R, C, J, X, P, a, F, res)),
			"the rows 0 → Z^k → G^k → Z^(k+1) → 0 of the Godement resolution are short exact",
			"and so is its foot")
		// Its row at n: the sheaves G^n and Z^(n+1), and the differential d^n between them.
		row := arg.Simplified(resolution[0].At(n))
		termSheaf := site.ShortExactSheaf.Read(row)
		cycleSheaf := site.ShortExactQuotientSheaf.Read(row)
		projection := site.ShortExactProjection.Read(row)
		Gn := arg.TermAs[sheafOfTrees]("«godementTerm»(n)")
		rn := arg.TermAs[treeRestriction]("«godementRestriction»(n)")
		Zn1 := arg.TermAs[sheafOfTrees]("«godementCycleSheaf»(n + 1)")
		rn1 := arg.TermAs[treeRestriction]("«godementRestriction»(n + 1)")
		dn := arg.TermAs[treeMap]("«godementDifferential»(n)")
		godementRows := arg.Conjuncts(
			GroupPremises(
				cover,
				points,
				sheaf,
				object,
				godement_acyclic.GodementCohomologyTower.At(R, C, J, X, P, a, F, res, U)),
			"the Godement rows 0 → Z^k → G^k → Z^(k+1) → 0 over U are short exact",
			"and so is their foot",
			"and the Godement complexes of the G^k have no cohomology in positive degrees")
		godementF := arg.TermAs[chain_complex.ComplexOps[B, godementCochain]]("«lerayGodementF»")
		godementZn1 := arg.TermAs[chain_complex.ComplexOps[B, godementTrees]]("«lerayGodementZ»(n + 1)")
		godementProjection := arg.TermAs[Fun2[Nat, godementTrees, godementTrees]]("«lerayGodementProj»(n)")
		godementExact := arg.Have(
			"so each Godement complex of the G^k is exact in every positive degree",
			"∀k m:num. cochain_exact_at(«lerayGodementG»(k), m + 1)",
			By(godementRows[2], cochain_complex.CochainExactAtDef))
		tower := GroupPremises(
			godementRows[0],
			godementRows[1],
			godementExact,
			cohomology_long_exact.CoconnectingTowerIsomorphism.At(
				R,
				godementF,
				arg.TermAs[Fun[Nat, chain_complex.ComplexOps[B, godementTrees]]]("«lerayGodementZ»"),
				arg.TermAs[Fun[Nat, chain_complex.ComplexOps[B, godementTrees]]]("«lerayGodementG»"),
				arg.TermAs[Fun3[Nat, Nat, godementTrees, godementTrees]]("«lerayGodementIncl»"),
				arg.TermAs[Fun3[Nat, Nat, godementTrees, godementTrees]]("«lerayGodementProj»"),
				arg.TermAs[Fun2[Nat, godementCochain, godementTrees]]("«lerayGodementUnit»"),
				n))
		godementRow := arg.Simplified(godementRows[0].At(n))
		classMap := GroupPremises(
			cohomology_long_exact.ShortExactCochainQuotientComplex.Read(godementRow),
			cohomology_long_exact.ShortExactCochainProjectionMap.Read(godementRow),
			cochain_complex.CohomologyMapHom.Read(
				cohomology_long_exact.ShortExactCochainMiddleComplex.Read(godementRow)).At(
				godementZn1, godementProjection, zero))
		// The sections and their Godement classes: an isomorphism on Z^(n+1) and on
		// G^n, natural in d^n.
		cycleClasses := GroupPremises(
			cover,
			points,
			cycleSheaf,
			object,
			sheaf_cohomology.GodementZeroSections.At(R, C, J, X, P, a, Zn1, rn1, U))
		termClasses := GroupPremises(
			cover,
			points,
			termSheaf,
			object,
			sheaf_cohomology.GodementZeroSections.At(R, C, J, X, P, a, Gn, rn, U))
		natural := GroupPremises(
			cover,
			points,
			termSheaf,
			cycleSheaf,
			projection,
			object,
			At(sheaf_cohomology.GodementZeroSectionsNaturality, R, C, J, X, P, a, Gn, rn, Zn1, rn1, dn, U))
		Xs := arg.TermAs[ModuleOps[B, treeClass]]("«godementCycleSheaf»(n + 1, U)")
		Ys := arg.TermAs[ModuleOps[B, treeClass]]("«godementTerm»(n, U)")
		Xc := arg.TermAs[ModuleOps[B, Set[godementTrees]]]("cohomology_module(«lerayGodementZ»(n + 1), 0)")
		Yc := arg.TermAs[ModuleOps[B, Set[godementTrees]]]("cohomology_module(«lerayGodementG»(n), 0)")
		K := arg.TermAs[ModuleOps[B, Set[godementCochain]]]("cohomology_module(«lerayGodementF», n + 1)")
		T := arg.TermAs[Fun[Set[godementTrees], Set[godementCochain]]]("«lerayGodementTower»(n)")
		α := arg.TermAs[Fun[treeClass, Set[godementTrees]]]("«cycleClass»")
		β := arg.TermAs[Fun[treeClass, Set[godementTrees]]](
			"godement_section_class(R, C, X, P, a, «godementTerm»(n), «godementRestriction»(n), U)")
		d := arg.TermAs[Fun[treeClass, treeClass]]("«godementDifferential»(n, U)")
		q := arg.TermAs[Fun[Set[godementTrees], Set[godementTrees]]](
			"cohomology_map(«lerayGodementZ»(n + 1), «lerayGodementProj»(n), 0)")
		arg.Show(
			"the classes of sections carry the tower's cokernel "+
				"back to the sections: its kernel is the image of d^n",
			By(
				cycleClasses,
				termClasses,
				GroupPremises(object, site.SheafMapLinear.Read(projection).AsFact().At(U)),
				classMap,
				natural,
				tower,
				module_homomorphism.CokernelAlongIsomorphisms.At(R, Xs, Xc, Ys, Yc, K, α, β, d, q, T)))
	}),
})}

// LerayAcyclicCover — Leray's theorem: for a covering family S of U whose
// overlaps, decomposed into components in each degree, carry no cohomology of
// the sheaf in positive degrees, the comparison is an isomorphism from the
// Čech cohomology of S to the cohomology of the sheaf over U. In degree 0 both
// sides are the sections over U, and the comparison goes back through the one
// identification and on through the other. In degree n + 1 it is the Godement
// tower after a choice of preimage under the Čech tower, both read on the
// sections of Z^(n+1) over U; the two are onto with one kernel
// (lerayCechTowerOnSections, lerayGodementTowerOnSections), and such a pair
// induces an isomorphism (CommonKernelPreimageIsomorphism). The hypothesis is
// spent once, in lerayCechTowerOnSections, through lerayCechRows, which keeps
// the Godement rows exact on S; the Godement tower over U needs nothing of S.
var LerayAcyclicCover = lerayAcyclicCoverThm{family.Add(registry.ProofEntry{
	Name: "LerayAcyclicCover",
	Key:  "prop_7e0f454ed0372f0f",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A, M). " +
			"∀J:(A → set(set(M))). " +
			"∀X:set(I). " +
			"∀P:(I → A → set(Z)). " +
			"∀a:(I → M → Z → Z). " +
			"∀F:(A → module_ops(B, D)). " +
			"∀res:(M → D → D). " +
			"∀U:A. " +
			"∀S:set(M). " +
			"∀p:num.",
		Hypotheses: []string{
			"decomposable_coverage(C, J)",
			"conservative_points(C, J, X, P, a)",
			"module_site_sheaf(R, C, J, F, res)",
			"U ∈ C.objects",
			"S ∈ J(U)",
			"«acyclicOverlaps»(S)",
		},
		Conclusion: "module_isomorphism(R, " +
			"    cohomology_module(site_cech_complex(R, C, F, res, S), p), " +
			"    sheaf_cohomology(R, C, X, P, a, F, res, U, p), " +
			"    leray_comparison(R, C, X, P, a, F, res, U, S, p))",
	}, func(
		arg *Argument,
		R *Expr[RingOps[B]],
		C *Expr[CategoryOps[A, M]],
		J *Arrow2[A, Set[M], Bool],
		X *Expr[Set[I]],
		P *Expr[Fun3[I, A, Z, Bool]],
		a *Expr[Fun3[I, M, Z, Z]],
		F *Arrow[A, ModuleOps[B, D]],
		res *Arrow2[M, D, D],
		U *Expr[A],
		S *Expr[Set[M]],
		p *Expr[Nat],
		decomposable, points, sheaf, object, covers, acyclic Fact,
	) {
		type godementCochain = leraySheafCochain[D]
		cover := cech_complex.DecomposableCoverageCoverage.Read(decomposable)
		arg.Cases(arg.TermAs[Bool]("p = 0"))
		arg.When(
			"in degree 0 both sides are the sections over U: back "+
				"through the Čech identification, on through the Godement one",
			func(b *Argument, zero Fact) {
				degree := b.TermAs[Nat]("0")
				cechClasses := b.TermAs[ModuleOps[B, Set[cechCochain[D]]]](
					"cohomology_module(«lerayCechF», 0)")
				cechSections := b.TermAs[Fun[D, Set[cechCochain[D]]]]("cech_section_class(R, C, F, res, S)")
				b.Show(
					"by its definition the comparison in degree 0 is the Čech "+
						"classes of sections, inverted, followed by the Godement classes",
					By(
						zero,
						LerayComparisonDef.At(R, C, X, P, a, F, res, U, S, degree),
						sheaf_cohomology.SheafCohomologyDef.At(R, C, X, P, a, F, res, U, degree),
						GroupPremises(
							cover, sheaf, object, covers, cech_complex.CechZeroSections.At(R, C, J, F, res, U, S)),
						GroupPremises(
							cover,
							points,
							sheaf,
							object,
							sheaf_cohomology.GodementZeroSections.At(R, C, J, X, P, a, F, res, U)),
						module_homomorphism.IsomorphismInverse.At(R, F.Apply(U), cechClasses, cechSections),
						module_homomorphism.IsomorphismCompose.At(
							R,
							cechClasses,
							F.Apply(U),
							b.TermAs[ModuleOps[B, Set[godementCochain]]]("cohomology_module(«lerayGodementF», 0)"),
							b.TermAs[Fun[Set[cechCochain[D]], D]](
								"inverse_on(F(U).carrier, cech_section_class(R, C, F, res, S))"),
							b.TermAs[Fun[D, Set[godementCochain]]]("godement_section_class(R, C, X, P, a, F, res, U)"))))
			})
		arg.Otherwise(
			"in degree n + 1 both towers, read on the sections of Z^(n+1) over U, are onto with one kernel",
			func(b *Argument, positive Fact) {
				n, successor := b.UnpackAs[Nat](GroupPremises(positive, nat_arith.NonzeroIsSucc.At(p)), "n")
				next := b.TermAs[Nat]("n + 1")
				shift := b.Have(
					"the degree n + 1 is not zero, and n is one less than it",
					"n + 1 - 1 = n ∧ ¬(n + 1 = 0)",
					ByArith())
				b.Show(
					"by its definition the comparison in degree n + 1 is the Godement "+
						"tower after a preimage under the Čech tower; the two have one kernel",
					By(
						successor,
						shift,
						LerayComparisonDef.At(R, C, X, P, a, F, res, U, S, next),
						sheaf_cohomology.SheafCohomologyDef.At(R, C, X, P, a, F, res, U, next),
						GroupPremises(
							decomposable,
							points,
							sheaf,
							object,
							covers,
							acyclic,
							lerayCechTowerOnSections.At(R, C, J, X, P, a, F, res, U, S, n)),
						GroupPremises(
							cover,
							points,
							sheaf,
							object,
							lerayGodementTowerOnSections.At(R, C, J, X, P, a, F, res, U, n)),
						module_homomorphism.CommonKernelPreimageIsomorphism.At(
							R,
							b.TermAs[ModuleOps[B, treeClass]]("«godementCycleSheaf»(n + 1, U)"),
							b.TermAs[ModuleOps[B, Set[cechCochain[D]]]]("cohomology_module(«lerayCechF», n + 1)"),
							b.TermAs[ModuleOps[B, Set[godementCochain]]]("cohomology_module(«lerayGodementF», n + 1)"),
							b.TermAs[Fun[treeClass, Set[cechCochain[D]]]](
								"«lerayCechTower»(n) ∘ "+
									"cech_section_class(R, C, «godementCycleSheaf»(n + 1), «godementRestriction»(n + 1), S)"),
							b.TermAs[Fun[treeClass, Set[godementCochain]]](
								"«lerayGodementTower»(n) ∘ "+
									"godement_section_class(R, "+
									"    C, "+
									"    X, "+
									"    P, "+
									"    a, "+
									"    «godementCycleSheaf»(n + 1), "+
									"    «godementRestriction»(n + 1), "+
									"    U)"))))
			})
	}),
	Reading: "The acyclicity is asked on the components of one decomposition of each degree's " +
		"overlap tuples, the intersections of the members on an open-set site, not on every tuple: " +
		"a tuple's source may be any object mapping into the overlap, a disc covered by itself has " +
		"an annulus among its degree-0 tuples, and a hypothesis on all of them is never met there. " +
		"The decomposable coverage makes a decomposition exist; its components are determined up to " +
		"isomorphism, so the choice of N does not matter. Only the Čech side reads it, to make the " +
		"Godement terms onto the kernel sheaves at the components; the Godement side over U needs " +
		"nothing. For S = ∅ covering U no point lifts to U, both sides are zero and N = ∅ serves.",
})}
