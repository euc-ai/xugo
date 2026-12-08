package godement_acyclic

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/category/site/godement/godement_terms"
	"github.com/euc-ai/xugo/library/proofs/category/site/sheaf_cohomology"
	"github.com/euc-ai/xugo/library/proofs/category/site/site"
	"github.com/euc-ai/xugo/library/proofs/category/site/site_points"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/registry"
)

// GodementCohomologyTower — at an object U, the Godement complexes of the
// kernels Z(k) of the successive differentials and of the terms G(k) of the
// resolution form short exact sequences 0 → Z(k) → G(k) → Z(k + 1) → 0, with
// 0 → F → G(0) → Z(1) → 0 at their foot, and the complexes of the terms have
// no cohomology in positive degrees (GodementTermsAcyclic).
var GodementCohomologyTower = godementCohomologyTowerThm{family.Add(registry.ProofEntry{
	Name: "GodementCohomologyTower",
	Key:  "prop_1b154cc6b9704132",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A,M). " +
			"∀J:(A→set(set(M))). " +
			"∀X:set(I). " +
			"∀P:(I→A→set(Z)). " +
			"∀a:(I→M→Z→Z). " +
			"∀F:(A→module_ops(B,D)). " +
			"∀res:(M→D→D). " +
			"∀U:A.",
		Hypotheses: []string{
			"coverage(C,J)",
			"conservative_points(C,J,X,P,a)",
			"module_site_sheaf(R,C,J,F,res)",
			"U∈C.objects",
		},
		Conclusion: "(∀k:num. " +
			"    short_exact_cochain_complexes( " +
			"        R,«QZ»(k),«QG»(k),«QZ»(k+1),«towerInclusion»(k),«towerProjection»(k))) ∧ " +
			"short_exact_cochain_complexes(R,«QF»,«QG»(0),«QZ»(1),«towerUnit»,«towerProjection»(0)) ∧ " +
			"(∀k m:num. cocycles(«QG»(k), m + 1) = coboundaries(«QG»(k), m + 1))",
		Abbrev: Abbrev{
			{Name: "terms", Text: "godement_module(R, C, X, P, a, F, res)"},
			{Name: "restrict", Text: "godement_restriction(R, C, X, P, a, F, res)"},
			{Name: "d", Text: "godement_differential(R, C, X, P, a, F, res)"},
			{Name: "cycles", Text: "λn:num. λU:A. " +
				"    group_kernel(«terms»(n + 1, U).zero, «terms»(n, U).carrier, «d»(n, U))"},
			{Name: "cycleSheaf", Text: "λn:num. λU:A. restrict_module(«terms»(n, U), «cycles»(n, U))"},
			{Name: "include", Text: "λV:A. λs:set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))). s"},
			{Name: "row", Text: "λk:num. " +
				"    site_short_exact( " +
				"        R,C,J,«cycleSheaf»(k),«restrict»(k),«terms»(k),«restrict»(k),«cycleSheaf»(k+1),«restrict»(k+1),«include»,«d»( " +
				"            k))"},
			{Name: "unit", Text: "godement_unit(R,C,X,P,a,F,res)"},
			{Name: "augmented", Text: "site_short_exact( " +
				"    R,C,J,F,res,«terms»(0),«restrict»(0),«cycleSheaf»(1),«restrict»(1),«unit»,«d»(0))"},
			{Name: "QF", Text: "godement_complex(R,C,X,P,a,F,res,U)"},
			{Name: "QG", Text: "λk:num. godement_complex(R,C,X,P,a,«terms»(k),«restrict»(k),U)"},
			{Name: "QZ", Text: "λk:num. godement_complex(R,C,X,P,a,«cycleSheaf»(k),«restrict»(k),U)"},
			{Name: "towerInclusion", Text: "λk:num. λm:num. " +
				"    godement_complex_map(R,C,X,P,a,«terms»(k),«restrict»(k),U,«include»)"},
			{Name: "towerProjection", Text: "λk:num. λm:num. " +
				"    godement_complex_map(R,C,X,P,a,«cycleSheaf»(k+1),«restrict»(k+1),U,«d»(k))"},
			{Name: "towerUnit", Text: "λm:num. " +
				"    godement_complex_map(R,C,X,P,a,«terms»(0),«restrict»(0),U,«unit»)"},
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
		given Fact,
	) {
		h := b.Conjuncts(
			given,
			"the coverage",
			"the conservative points",
			"the coefficient sheaf",
			"the object")
		eachPoint := site_points.ConservativePointsArePoints.Read(h[1]).AsFact()
		coverage := h[0]
		pre := b.Have(
			"the coefficient sheaf is a module presheaf",
			"module_site_presheaf(R,C,F,res)",
			By(h[2], site.ModuleSiteSheafDef.At(R, C, J, F, res)))
		kernelRows := b.Conjuncts(
			GroupPremises(
				coverage, h[1], h[2], At(sheaf_cohomology.GodementKernelRows, R, C, J, X, P, a, F, res)),
			"the rows between successive kernels are short exact",
			"so is the augmentation row")
		rows := kernelRows[0]
		b.Do(SplitConjAll(
			Case(
				"the tower rows give short exact sequences of section complexes",
				Derive(func(c *Argument) {
					k := c.FixAs[Nat]("k")
					c.Show(
						"apply the exactness of the Godement complexes to this row",
						By(
							coverage,
							eachPoint,
							h[3],
							rows.At(k),
							At(
								sheaf_cohomology.SheafCohomologyLongExact,
								R,
								C,
								J,
								X,
								P,
								a,
								c.Term("«cycleSheaf»(k)"),
								c.Term("«restrict»(k)"),
								c.Term("«terms»(k)"),
								c.Term("«restrict»(k)"),
								c.Term("«cycleSheaf»(k+1)"),
								c.Term("«restrict»(k+1)"),
								c.Term("«include»"),
								c.Term("«d»(k)"),
								U)))
				})),
			Case(
				"the augmentation row also gives a short exact sequence of section complexes",
				Derive(func(c *Argument) {
					one := c.Have(
						"the successor of zero is one",
						"0+1=1",
						ByArith())
					c.Show(
						"apply the exactness of the Godement complexes to the augmentation",
						By(
							coverage,
							eachPoint,
							h[3],
							kernelRows[1],
							one,
							At(
								sheaf_cohomology.SheafCohomologyLongExact,
								R,
								C,
								J,
								X,
								P,
								a,
								F,
								res,
								c.Term("«terms»(0)"),
								c.Term("«restrict»(0)"),
								c.Term("«cycleSheaf»(1)"),
								c.Term("«restrict»(1)"),
								c.Term("«unit»"),
								c.Term("«d»(0)"),
								U)))
				})),
			Case(
				"the complexes of the terms are exact in positive degrees",
				Derive(func(c *Argument) {
					k := c.FixAs[Nat]("k")
					c.FixAs[Nat]("m")
					acyclic := c.Unfolded(
						c.Have(
							"the term of degree k is acyclic",
							"sheaf_acyclic(R,C,X,P,a,«terms»(k),«restrict»(k))",
							By(coverage, eachPoint, pre, At(GodementTermsAcyclic, R, C, J, X, P, a, F, res, k))),
						sheaf_cohomology.SheafAcyclicDef)
					c.Show(
						"read acyclicity at U in the positive degree m + 1",
						By(
							h[3],
							c.Have(
								"m + 1 is positive",
								"0<m+1",
								ByArith()),
							acyclic.At(U, c.TermAs[Nat]("m+1"))))
				}))))
	}),
})}

// GodementTermsAcyclic — every term of the Godement resolution of a
// presheaf of modules is acyclic: the term of degree zero is the sheaf of
// families of germs of the presheaf, and the term of degree q + 1 that of
// the term of degree q, up to natural isomorphisms
// (GodementLevelGermIsomorphisms), and a sheaf of families of germs is
// acyclic (GodementAcyclicFromGermFamilies).
var GodementTermsAcyclic = godementTermsAcyclicThm{family.Add(registry.ProofEntry{
	Name: "GodementTermsAcyclic",
	Key:  "prop_fb6b5a3f85ddf10d",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A, M). " +
			"∀J:(A → set(set(M))). " +
			"∀X:set(I). " +
			"∀P:(I → A → set(Z)). " +
			"∀a:(I → M → Z → Z). " +
			"∀F:(A → module_ops(B, D)). " +
			"∀res:(M → D → D). " +
			"∀k:num.",
		Hypotheses: []string{
			"coverage(C, J)",
			"«sitePoints»",
			"module_site_presheaf(R, C, F, res)",
		},
		Conclusion: "sheaf_acyclic(R, C, X, P, a, «terms»(k), «restrict»(k))",
		Abbrev: Abbrev{
			{Name: "terms", Text: "godement_module(R, C, X, P, a, F, res)"},
			{Name: "restrict", Text: "godement_restriction(R, C, X, P, a, F, res)"},
			{Name: "leaves", Text: "godement_sheaf(C, X, P, a, F, res)"},
			{Name: "leafRes", Text: "godement_sheaf_restriction(C, X, P, a, F, res)"},
			{Name: "subtrees", Text: "λq:num. godement_sheaf(C, X, P, a, «terms»(q), «restrict»(q))"},
			{Name: "subtreeRes", Text: "λq:num. " +
				"    godement_sheaf_restriction(C, X, P, a, «terms»(q), «restrict»(q))"},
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
		k *Expr[Nat],
		coverage, points, presheaf Fact,
	) {
		presheaves := b.Have(
			"every term is a presheaf of modules",
			"∀j:num. module_site_presheaf(R, C, «terms»(j), «restrict»(j))",
			Derive(func(c *Argument) {
				j := c.FixAs[Nat]("j")
				c.Show(
					"the term of degree j is a sheaf of modules",
					By(
						coverage,
						points,
						presheaf,
						At(godement_terms.GodementLevelsSheaves, R, C, J, X, P, a, F, res, j),
						site.ModuleSiteSheafDef.At(
							R,
							C,
							J,
							c.TermAs[Fun[A, ModuleOps[B, treeClass]]]("«terms»(j)"),
							c.TermAs[Fun2[M, treeClass, treeClass]]("«restrict»(j)"))))
			}))
		b.Cases(b.Term("k = 0"))
		b.When(
			"the term of degree zero is the sheaf of families of germs of the presheaf",
			func(c *Argument, zero Fact) {
				degree := c.TermAs[Nat]("0")
				phi, iso := c.ObtainAs[Fun2[A, treeClass, germFamily]](
					"the natural isomorphism onto the families of germs",
					"∃φ:(A → "+
						"        set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))) → "+
						"        (prod(I, Z) → set(prod(A, prod(Z, D))))). "+
						"    site_sheaf_map(R, C, «terms»(0), «restrict»(0), «leaves», «leafRes», φ) ∧ "+
						"    (∀V:A. V ∈ C.objects ⇒ module_isomorphism(R, «terms»(0, V), «leaves»(V), φ(V)))",
					By(
						coverage,
						points,
						presheaf,
						At(godement_terms.GodementLevelGermIsomorphisms, R, C, J, X, P, a, F, res, degree)))
				c.Show(
					"a sheaf isomorphic to a sheaf of families of germs is acyclic",
					Simp(Fwd(zero)),
					By(
						coverage,
						points,
						presheaf,
						presheaves.At(degree),
						iso,
						At(
							GodementAcyclicFromGermFamilies,
							R,
							C,
							J,
							X,
							P,
							a,
							F,
							res,
							c.Term("«terms»(0)"),
							c.Term("«restrict»(0)"),
							phi)))
			})
		b.Otherwise(
			"the term of degree q + 1 is the sheaf of families of germs of the term of degree q",
			func(c *Argument, positive Fact) {
				q, successor := c.ObtainAs[Nat](
					"k is the successor of some q",
					"∃q:num. k = q + 1",
					By(positive, nat_arith.NonzeroIsSucc.At(k)))
				phi, iso := c.ObtainAs[Fun2[A, treeClass, sourceSubtreeFamily]](
					"the natural isomorphism onto the families of germs of the term of degree q",
					"∃φ:(A → "+
						"        set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))) → "+
						"        (prod(I, Z) → "+
						"            set(prod(A, prod(Z, set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))))))). "+
						"    site_sheaf_map(R, "+
						"        C, "+
						"        «terms»(q + 1), "+
						"        «restrict»(q + 1), "+
						"        «subtrees»(q), "+
						"        «subtreeRes»(q), "+
						"        φ) ∧ "+
						"    (∀V:A. V ∈ C.objects ⇒ module_isomorphism(R, «terms»(q + 1, V), «subtrees»(q, V), φ(V)))",
					By(
						coverage,
						points,
						presheaf,
						At(godement_terms.GodementLevelGermIsomorphisms, R, C, J, X, P, a, F, res, q)))
				c.Show(
					"a sheaf isomorphic to a sheaf of families of germs is acyclic",
					Simp(Fwd(successor)),
					By(
						coverage,
						points,
						presheaves.At(q),
						presheaves.At(c.TermAs[Nat]("q + 1")),
						iso,
						At(
							GodementAcyclicFromGermFamilies,
							R,
							C,
							J,
							X,
							P,
							a,
							c.Term("«terms»(q)"),
							c.Term("«restrict»(q)"),
							c.Term("«terms»(q + 1)"),
							c.Term("«restrict»(q + 1)"),
							phi)))
			})
	}),
})}
