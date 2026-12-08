package sheaf_cech_comparison

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/chain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/cohomology_long_exact"
	"github.com/euc-ai/xugo/library/proofs/category/site/cech/cech_complex"
	"github.com/euc-ai/xugo/library/proofs/category/site/godement/godement_acyclic"
	"github.com/euc-ai/xugo/library/proofs/category/site/godement/godement_germ_families"
	"github.com/euc-ai/xugo/library/proofs/category/site/sheaf_cohomology"
	"github.com/euc-ai/xugo/library/proofs/category/site/site"
	"github.com/euc-ai/xugo/library/proofs/category/site/site_points"
	"github.com/euc-ai/xugo/library/registry"
)

type lerayKernelCech = Fun[lerayOverlapTuple, treeClass]

type lerayKernelGodement = leraySheafCochain[treeClass]

// lerayKernelCohomology — along the kernel rows of the Godement resolution,
// whose terms are acyclic on the cover, the Čech and the Godement cohomology
// of each kernel sheaf agree in every positive degree.
var lerayKernelCohomology = lerayKernelCohomologyThm{family.Add(registry.ProofEntry{
	Name: "lerayKernelCohomology", Key: "prop_ae30adfe4af84c43",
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
			"∀n k:num.",
		Hypotheses: []string{
			"coverage(C, J)",
			"conservative_points(C, J, X, P, a)",
			"U ∈ C.objects",
			"S ∈ J(U)",
			"∀j:num. «row»(j) ∧ «onto»(j)",
			"∀j m:num. " +
				"    0 < m ⇒ " +
				"    cocycles(«termC»(j), m) = coboundaries(«termC»(j), m) ∧ " +
				"    cocycles(«termQ»(j), m) = coboundaries(«termQ»(j), m)",
		},
		Conclusion: "module_isomorphic(R, " +
			"    cohomology_module(«KC»(k), n + 1), " +
			"    cohomology_module(«KQ»(k), n + 1))",
		Abbrev: Abbrev{
			{Name: "cycles", Text: "λn:num. λU:A. " +
				"    group_kernel(«godementTerm»(n + 1, U).zero, " +
				"        «godementTerm»(n, U).carrier, " +
				"        «godementDifferential»(n, U))"},
			{Name: "cycleSheaf", Text: "λn:num. λU:A. restrict_module(«godementTerm»(n, U), «cycles»(n, U))"},
			{Name: "include", Text: "λV:A. λs:set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))). s"},
			{Name: "ontoAt", Text: "λk:num. " +
				"λN:set(prod(num, num → prod(M, M))). " +
				"∀t:prod(num, num → prod(M, M)). " +
				"    t ∈ N ⇒ " +
				"    image(«godementDifferential»(k, overlap_source(C, t)), " +
				"        «godementTerm»(k, overlap_source(C, t)).carrier) = " +
				"    «cycleSheaf»(k + 1, overlap_source(C, t)).carrier"},
			{Name: "row", Text: "λk:num. " +
				"    site_short_exact(R, " +
				"        C, " +
				"        J, " +
				"        «cycleSheaf»(k), " +
				"        «godementRestriction»(k), " +
				"        «godementTerm»(k), " +
				"        «godementRestriction»(k), " +
				"        «cycleSheaf»(k + 1), " +
				"        «godementRestriction»(k + 1), " +
				"        «include», " +
				"        «godementDifferential»(k))"},
			{Name: "onto", Text: "λk:num. ∀m:num. ∃N:set(prod(num, num → prod(M, M))). " +
				"    overlap_decomposition(C, S, m, N) ∧ «ontoAt»(k, N)"},
			{Name: "termC", Text: "λk:num. " +
				"    site_cech_complex(R, C, «godementTerm»(k), «godementRestriction»(k), S)"},
			{Name: "termQ", Text: "λk:num. " +
				"    godement_complex(R, C, X, P, a, «godementTerm»(k), «godementRestriction»(k), U)"},
			{Name: "KC", Text: "λk:num. site_cech_complex(R, C, «cycleSheaf»(k), «godementRestriction»(k), S)"},
			{Name: "KQ", Text: "λk:num. " +
				"    godement_complex(R, C, X, P, a, «cycleSheaf»(k), «godementRestriction»(k), U)"},
			{Name: "iC", Text: "λk:num. λm:num. site_cech_map(C, «godementTerm»(k), S, «include»)"},
			{Name: "pC", Text: "λk:num. λm:num. " +
				"    site_cech_map(C, «cycleSheaf»(k + 1), S, «godementDifferential»(k))"},
			{Name: "iQ", Text: "λk:num. λm:num. " +
				"    godement_complex_map(R, " +
				"        C, " +
				"        X, " +
				"        P, " +
				"        a, " +
				"        «godementTerm»(k), " +
				"        «godementRestriction»(k), " +
				"        U, " +
				"        «include»)"},
			{Name: "pQ", Text: "λk:num. λm:num. " +
				"    godement_complex_map(R, " +
				"        C, " +
				"        X, " +
				"        P, " +
				"        a, " +
				"        «cycleSheaf»(k + 1), " +
				"        «godementRestriction»(k + 1), " +
				"        U, " +
				"        «godementDifferential»(k))"},
		},
	}, func(
		b *Argument,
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
		n, k *Expr[Nat],
		given Fact,
	) {
		h := b.Conjuncts(
			given,
			"coverage",
			"conservative points",
			"covered object",
			"cover",
			"kernel rows",
			"acyclic middle terms")
		eachPoint := site_points.ConservativePointsArePoints.Read(h[1]).AsFact()
		KC := b.TermAs[Fun[Nat, chain_complex.ComplexOps[B, lerayKernelCech]]]("«KC»")
		KQ := b.TermAs[Fun[Nat, chain_complex.ComplexOps[B, lerayKernelGodement]]]("«KQ»")
		TC := b.TermAs[Fun[Nat, chain_complex.ComplexOps[B, lerayKernelCech]]]("«termC»")
		TQ := b.TermAs[Fun[Nat, chain_complex.ComplexOps[B, lerayKernelGodement]]]("«termQ»")
		iC := b.TermAs[Fun3[Nat, Nat, lerayKernelCech, lerayKernelCech]]("«iC»")
		pC := b.TermAs[Fun3[Nat, Nat, lerayKernelCech, lerayKernelCech]]("«pC»")
		iQ := b.TermAs[Fun3[Nat, Nat, lerayKernelGodement, lerayKernelGodement]]("«iQ»")
		pQ := b.TermAs[Fun3[Nat, Nat, lerayKernelGodement, lerayKernelGodement]]("«pQ»")
		context := func(c *Argument) (first, middle, last *Expr[Fun[A, ModuleOps[B, treeClass]]], restriction, nextRestriction *Expr[Fun2[M, treeClass, treeClass]], inc, proj *Expr[Fun2[A, treeClass, treeClass]]) {
			return c.TermAs[Fun[A, ModuleOps[B, treeClass]]]("«cycleSheaf»(j)"),
				c.TermAs[Fun[A, ModuleOps[B, treeClass]]]("«godementTerm»(j)"),
				c.TermAs[Fun[A, ModuleOps[B, treeClass]]]("«cycleSheaf»(j+1)"),
				c.TermAs[Fun2[M, treeClass, treeClass]]("«godementRestriction»(j)"),
				c.TermAs[Fun2[M, treeClass, treeClass]]("«godementRestriction»(j+1)"),
				c.TermAs[Fun2[A, treeClass, treeClass]]("«include»"),
				c.TermAs[Fun2[A, treeClass, treeClass]]("«godementDifferential»(j)")
		}
		rows := b.Have(
			"the kernel rows give short exact sequences of both kinds of cochains",
			"∀j:num. "+
				"    short_exact_cochain_complexes(R,«KC»(j),«termC»(j),«KC»(j+1),«iC»(j),«pC»(j)) ∧ "+
				"    short_exact_cochain_complexes(R,«KQ»(j),«termQ»(j),«KQ»(j+1),«iQ»(j),«pQ»(j))",
			Derive(func(c *Argument) {
				j := c.FixAs[Nat]("j")
				first, middle, last, r, rnext, inc, proj := context(c)
				c.Show(
					"use the short exact sheaf row and its overlap-component lifting",
					By(
						h[0],
						eachPoint,
						h[2],
						h[3],
						h[4].At(j),
						At(lerayExactRows, R, C, J, X, P, a, first, r, middle, r, last, rnext, inc, proj, U, S)))
			}))
		first := b.Have(
			"first Čech and Godement cohomology agree for every left kernel",
			"∀j:num. module_isomorphic(R,cohomology_module(«KC»(j),1),cohomology_module(«KQ»(j),1))",
			Derive(func(c *Argument) {
				j := c.FixAs[Nat]("j")
				one := c.TermAs[Nat]("1")
				positive := c.Have(
					"one is positive",
					"0<1",
					ByArith())
				first, middle, last, r, rnext, inc, proj := context(c)
				c.Show(
					"both first cohomology modules are isomorphic to the same section quotient",
					By(
						h[0],
						h[1],
						h[2],
						h[3],
						h[4].At(j),
						rows.At(j),
						positive,
						h[5].At(j, one),
						At(lerayFirstFromRows, R, C, J, X, P, a, first, r, middle, r, last, rnext, inc, proj, U, S)))
			}))
		b.Show(
			"shift the positive-degree comparison along the two families of exact rows",
			By(
				rows,
				h[5],
				first,
				At(
					cohomology_long_exact.PositiveCohomologyComparisonInduction, R, KC, KQ, TC, TQ, iC, pC, iQ, pQ, n)))
	}),
})}

// lerayPositive — Leray's theorem in positive degree: when the Godement
// complexes are exact in positive degrees over the overlaps of a cover S of U,
// the Čech cohomology on S and the sheaf cohomology over U agree in every
// positive degree.
var lerayPositive = lerayPositiveThm{family.Add(registry.ProofEntry{
	Name: "lerayPositive", Key: "prop_b0a64a1a81b4a538",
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
			"∀q n:num. ∀t:prod(num, num → prod(M, M)). " +
				"    t ∈ overlap_tuples(C, S, q) ∧ 0 < n ⇒ " +
				"    cocycles(godement_complex(R, C, X, P, a, F, res, overlap_source(C, t)), n) = " +
				"    coboundaries(godement_complex(R, C, X, P, a, F, res, overlap_source(C, t)), n)",
		},
		Conclusion: "module_isomorphic(R, " +
			"    cohomology_module(site_cech_complex(R, C, F, res, S), n + 1), " +
			"    cohomology_module(«Q»(U), n + 1))",
		Abbrev: Abbrev{
			{Name: "Q", Text: "λU:A. godement_complex(R, C, X, P, a, F, res, U)"},
			{Name: "cycles", Text: "λn:num. λU:A. " +
				"    group_kernel(«godementTerm»(n + 1, U).zero, " +
				"        «godementTerm»(n, U).carrier, " +
				"        «godementDifferential»(n, U))"},
			{Name: "cycleSheaf", Text: "λn:num. λU:A. restrict_module(«godementTerm»(n, U), «cycles»(n, U))"},
			{Name: "include", Text: "λV:A. λs:set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))). s"},
			{Name: "ontoAt", Text: "λk:num. " +
				"λN:set(prod(num, num → prod(M, M))). " +
				"∀t:prod(num, num → prod(M, M)). " +
				"    t ∈ N ⇒ " +
				"    image(«godementDifferential»(k, overlap_source(C, t)), " +
				"        «godementTerm»(k, overlap_source(C, t)).carrier) = " +
				"    «cycleSheaf»(k + 1, overlap_source(C, t)).carrier"},
			{Name: "row", Text: "λk:num. " +
				"    site_short_exact(R, " +
				"        C, " +
				"        J, " +
				"        «cycleSheaf»(k), " +
				"        «godementRestriction»(k), " +
				"        «godementTerm»(k), " +
				"        «godementRestriction»(k), " +
				"        «cycleSheaf»(k + 1), " +
				"        «godementRestriction»(k + 1), " +
				"        «include», " +
				"        «godementDifferential»(k))"},
			{Name: "onto", Text: "λk:num. ∀m:num. ∃N:set(prod(num, num → prod(M, M))). " +
				"    overlap_decomposition(C, S, m, N) ∧ «ontoAt»(k, N)"},
			{Name: "unit", Text: "godement_unit(R, C, X, P, a, F, res)"},
			{Name: "augmented", Text: "site_short_exact(R, " +
				"    C, " +
				"    J, " +
				"    F, " +
				"    res, " +
				"    «godementTerm»(0), " +
				"    «godementRestriction»(0), " +
				"    «cycleSheaf»(1), " +
				"    «godementRestriction»(1), " +
				"    «unit», " +
				"    «godementDifferential»(0))"},
			{Name: "termC", Text: "λk:num. " +
				"    site_cech_complex(R, C, «godementTerm»(k), «godementRestriction»(k), S)"},
			{Name: "termQ", Text: "λk:num. " +
				"    godement_complex(R, C, X, P, a, «godementTerm»(k), «godementRestriction»(k), U)"},
			{Name: "KC", Text: "λk:num. site_cech_complex(R, C, «cycleSheaf»(k), «godementRestriction»(k), S)"},
			{Name: "KQ", Text: "λk:num. " +
				"    godement_complex(R, C, X, P, a, «cycleSheaf»(k), «godementRestriction»(k), U)"},
			{Name: "pC", Text: "λk:num. λm:num. " +
				"    site_cech_map(C, «cycleSheaf»(k + 1), S, «godementDifferential»(k))"},
			{Name: "pQ", Text: "λk:num. λm:num. " +
				"    godement_complex_map(R, " +
				"        C, " +
				"        X, " +
				"        P, " +
				"        a, " +
				"        «cycleSheaf»(k + 1), " +
				"        «godementRestriction»(k + 1), " +
				"        U, " +
				"        «godementDifferential»(k))"},
			{Name: "initialC", Text: "short_exact_cochain_complexes(R, " +
				"    site_cech_complex(R, C, F, res, S), " +
				"    «termC»(0), " +
				"    «KC»(1), " +
				"    λm:num. site_cech_map(C, «godementTerm»(0), S, «unit»), " +
				"    «pC»(0))"},
			{Name: "initialQ", Text: "short_exact_cochain_complexes(R, " +
				"    «Q»(U), " +
				"    «termQ»(0), " +
				"    «KQ»(1), " +
				"    λm:num. " +
				"        godement_complex_map(R, " +
				"            C, " +
				"            X, " +
				"            P, " +
				"            a, " +
				"            «godementTerm»(0), " +
				"            «godementRestriction»(0), " +
				"            U, " +
				"            «unit»), " +
				"    «pQ»(0))"},
		},
	}, func(
		b *Argument,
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
		given Fact,
	) {
		h := b.Conjuncts(
			given,
			"decomposable coverage",
			"conservative points",
			"the coefficient sheaf",
			"the covered object",
			"the cover",
			"acyclic on the overlaps")
		eachPoint := site_points.ConservativePointsArePoints.Read(h[1]).AsFact()
		cover := b.Have(
			"the site has coverage",
			"coverage(C,J)",
			By(h[0], cech_complex.DecomposableCoverageDef.At(C, J)))
		presheaf := b.Have(
			"the coefficients form a module presheaf",
			"module_site_presheaf(R,C,F,res)",
			By(b.Unfolded(h[2], site.ModuleSiteSheafDef)))
		rows := b.Have(
			"the consecutive kernel rows are short exact and onto on the components",
			"∀k:num. «row»(k) ∧ «onto»(k)",
			By(h[0], h[1], presheaf, h[3], h[4], h[5], At(lerayResolutionRows, R, C, J, X, P, a, F, res, U, S)))
		acyclic := b.Have(
			"the middle terms of the rows are acyclic in both cohomologies",
			Statement{
				Binders: "∀k m:num.",
				Hypotheses: []string{
					"0 < m",
				},
				Conclusion: "cocycles(«termC»(k), m) = coboundaries(«termC»(k), m) ∧ " +
					"cocycles(«termQ»(k), m) = coboundaries(«termQ»(k), m)",
			},
			Derive(func(c *Argument) {
				k := c.FixAs[Nat]("k")
				m := c.FixAs[Nat]("m")
				positive := c.Assume()
				term := c.Conjuncts(
					c.Have(
						"the Godement term of degree k is acyclic in both cohomologies",
						"cech_acyclic(R, C, J, «godementTerm»(k), «godementRestriction»(k)) ∧ "+
							"sheaf_acyclic(R, C, X, P, a, «godementTerm»(k), «godementRestriction»(k))",
						By(
							h[0],
							cover,
							eachPoint,
							presheaf,
							At(godement_acyclic.GodementTermsCechAcyclic, R, C, J, X, P, a, F, res, k),
							At(godement_acyclic.GodementTermsAcyclic, R, C, J, X, P, a, F, res, k))),
					"Čech-acyclic",
					"sheaf-acyclic")
				c.Show(
					"read both acyclicities on the cover S of U in degree m",
					By(
						h[3],
						h[4],
						positive,
						c.Unfolded(term[0], godement_germ_families.CechAcyclicDef).At(U, S, m),
						c.Unfolded(term[1], sheaf_cohomology.SheafAcyclicDef).At(U, m)))
			}))
		zero, one := b.TermAs[Nat]("0"), b.TermAs[Nat]("1")
		term := b.TermAs[Fun[A, ModuleOps[B, treeClass]]]("«godementTerm»(0)")
		last := b.TermAs[Fun[A, ModuleOps[B, treeClass]]]("«cycleSheaf»(1)")
		r0 := b.TermAs[Fun2[M, treeClass, treeClass]]("«godementRestriction»(0)")
		r1 := b.TermAs[Fun2[M, treeClass, treeClass]]("«godementRestriction»(1)")
		unit := b.TermAs[Fun2[A, D, treeClass]]("«unit»")
		p := b.TermAs[Fun2[A, treeClass, treeClass]]("«godementDifferential»(0)")
		augmented := b.Have(
			"the augmented resolution gives a short exact row",
			"«augmented»",
			By(
				cover,
				h[1],
				h[2],
				rows.At(zero),
				At(sheaf_cohomology.GodementAugmentationShortExact, R, C, J, X, P, a, F, res)))
		initial := b.Have(
			"the first Čech and Godement cochain rows are short exact",
			"«initialC» ∧ «initialQ»",
			By(
				cover,
				eachPoint,
				h[3],
				h[4],
				augmented,
				rows.At(zero),
				At(lerayExactRows, R, C, J, X, P, a, F, res, term, r0, last, r1, unit, p, U, S)))
		b.Cases(b.Term("n=0"))
		b.When(
			"the requested degree is one",
			func(c *Argument, equal Fact) {
				positive := c.Have(
					"one is positive",
					"0<1",
					ByArith())
				degree := c.Have(
					"n plus one is one",
					"n+1=1",
					ByArith(equal))
				c.Show(
					"reduce first cohomology to the common quotient of section modules",
					Simp(Fwd(degree)),
					By(
						cover,
						h[1],
						h[3],
						h[4],
						augmented,
						initial,
						positive,
						acyclic.At(zero, one),
						At(lerayFirstFromRows, R, C, J, X, P, a, F, res, term, r0, last, r1, unit, p, U, S)))
			})
		b.Otherwise(
			"the requested degree is at least two",
			func(c *Argument, nonzero Fact) {
				positive := c.Have(
					"the preceding degree is positive",
					"0<n",
					ByArith(nonzero))
				nextPositive := c.Have(
					"the requested degree is positive",
					"0<n+1",
					ByArith())
				q, prev := c.ObtainAs[Nat](
					"write the preceding degree as a successor",
					"∃q:num. n=q+1",
					Derive(func(d *Argument) {
						d.Take(d.TermAs[Nat]("n-1"))
						d.Show(
							"subtract one from the preceding degree",
							ByArith(nonzero))
					}))
				compares := c.Have(
					"the degree-one kernel has the same cohomology in the preceding degree",
					"module_isomorphic(R,cohomology_module(«KC»(1),n),cohomology_module(«KQ»(1),n))",
					Simp(Fwd(prev)),
					By(
						cover,
						h[1],
						h[3],
						h[4],
						rows,
						acyclic,
						At(lerayKernelCohomology, R, C, J, X, P, a, F, res, U, S, q)))
				c.Show(
					"shift the preceding kernel comparison along the augmented row",
					By(
						initial,
						positive,
						nextPositive,
						acyclic.At(zero, n),
						acyclic.At(zero, c.TermAs[Nat]("n+1")),
						compares,
						At(
							cohomology_long_exact.CoconnectingComparison,
							R,
							c.Term("site_cech_complex(R,C,F,res,S)"),
							c.Term("«termC»(0)"),
							c.Term("«KC»(1)"),
							c.Term("λm:num. site_cech_map(C,«godementTerm»(0),S,«unit»)"),
							c.Term("«pC»(0)"),
							c.Term("«Q»(U)"),
							c.Term("«termQ»(0)"),
							c.Term("«KQ»(1)"),
							c.Term(
								"λm:num. godement_complex_map(R,C,X,P,a,«godementTerm»(0),«godementRestriction»(0),U,«unit»)"),
							c.Term("«pQ»(0)"),
							n)))
			})
	}),
})}
