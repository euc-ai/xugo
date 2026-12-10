// leray_cech_rows.go — the Čech rows on an acyclic cover: the rows of the
// Godement resolution stay short exact on the Čech complexes of a covering
// family whose overlap components carry no cohomology in positive degrees.

package sheaf_cech_comparison

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/category/site/cech/cech_complex"
	"github.com/euc-ai/xugo/library/proofs/category/site/godement/godement_acyclic"
	"github.com/euc-ai/xugo/library/proofs/category/site/godement/godement_complex"
	"github.com/euc-ai/xugo/library/proofs/category/site/godement/godement_germ_families"
	"github.com/euc-ai/xugo/library/proofs/category/site/sheaf_cohomology"
	"github.com/euc-ai/xugo/library/proofs/category/site/site"
	"github.com/euc-ai/xugo/library/proofs/category/site/site_points"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/registry"
)

// lerayCechRows — on a covering family S of U whose overlap components carry
// no cohomology of F in positive degrees, the Čech complexes on S of the rows
// 0 → Z^k → G^k → Z^(k+1) → 0 of the Godement resolution of F are short exact,
// with 0 → F → G^0 → Z^1 → 0 at their foot, and the complexes of the terms G^k
// have no cohomology in positive degrees. Over a component W the Godement
// complex of F is exact in degree k + 1 exactly when G^k(W) is onto
// Z^(k+1)(W) (GodementExactIffTermOnto), so the acyclicity makes each row's
// projection onto at the components, which is all a Čech row asks of its
// sheaves (CechSheafShortExactOnComponents); and every Godement term is
// Čech-acyclic (GodementTermsCechAcyclic). It is the Čech twin of
// godement_acyclic.GodementCohomologyTower, the same three facts for the
// Godement complexes over U, where no hypothesis on a cover is needed.
var lerayCechRows = lerayCechRowsThm{family.Add(registry.ProofEntry{
	Name: "lerayCechRows",
	Key:  "prop_ebed396ee1b1b2b1",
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
			"∀S:set(M).",
		Hypotheses: []string{
			"decomposable_coverage(C, J)",
			"conservative_points(C, J, X, P, a)",
			"module_site_sheaf(R, C, J, F, res)",
			"U ∈ C.objects",
			"S ∈ J(U)",
			"«acyclicOverlaps»(S)",
		},
		Conclusion: "(∀k:num. " +
			"    short_exact_cochain_complexes(R, " +
			"        «lerayCechZ»(k), " +
			"        «lerayCechG»(k), " +
			"        «lerayCechZ»(k + 1), " +
			"        «lerayCechIncl»(k), " +
			"        «lerayCechProj»(k))) ∧ " +
			"short_exact_cochain_complexes(R, " +
			"    «lerayCechF», " +
			"    «lerayCechG»(0), " +
			"    «lerayCechZ»(1), " +
			"    «lerayCechUnit», " +
			"    «lerayCechProj»(0)) ∧ " +
			"(∀k m:num. cocycles(«lerayCechG»(k), m + 1) = coboundaries(«lerayCechG»(k), m + 1))",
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
		decomposable, points, sheaf, object, covers, acyclic Fact,
	) {
		cover := cech_complex.DecomposableCoverageCoverage.Read(decomposable)
		eachPoint := site_points.ConservativePointsArePoints.Read(points).AsFact()
		presheaf := site.ModuleSheafPresheaf.Read(sheaf)
		category := site.CoverageCategory.Read(cover)
		arrows := arg.Have(
			"the covering family consists of morphisms",
			"S ⊆ C.morphisms",
			BySets(object, covers, site.CoverageArrows.Read(cover)))
		resolution := arg.Conjuncts(
			GroupPremises(
				cover, points, sheaf, sheaf_cohomology.GodementKernelRows.At(R, C, J, X, P, a, F, res)),
			"the rows 0 → Z^k → G^k → Z^(k+1) → 0 of the Godement resolution are short exact",
			"and so is its foot 0 → F → G^0 → Z^1 → 0")
		onto := arg.Have(
			"on the components of S, every differential of the resolution is onto the next kernel",
			"∀k m:num. ∃N:set(prod(num, num → prod(M, M))). "+
				"    overlap_decomposition(C, S, m, N) ∧ "+
				"    (∀t:prod(num, num → prod(M, M)). "+
				"        t ∈ N ⇒ "+
				"        image(«godementDifferential»(k, overlap_source(C, t)), "+
				"            «godementTerm»(k, overlap_source(C, t)).carrier) = "+
				"        «godementCycleSheaf»(k + 1, overlap_source(C, t)).carrier)",
			Derive(func(b *Argument) {
				k := b.FixAs[Nat]("k")
				m := b.FixAs[Nat]("m")
				N, components := b.UnpackAs[Set[overlapTuple]](acyclic.At(m), "N")
				given := b.Conjuncts(
					components,
					"N decomposes the overlaps of degree m",
					"F has no cohomology in positive degrees over the members of N")
				tuples := b.Conjuncts(
					b.Unfolded(given[0], cech_complex.OverlapDecompositionDef),
					"the members of N are overlap tuples",
					"every overlap tuple is pulled back from exactly one of them")
				b.Take(N)
				b.Show(
					"N decomposes the overlaps, and over each member the differential is onto",
					SplitConj(
						Case(
							"N is the decomposition",
							By(given[0])),
						Case(
							"over a member of N, the differential of degree k is onto the cycles of degree k + 1",
							Derive(func(c *Argument) {
								t := c.FixAs[overlapTuple]("t")
								member := c.Assume()
								W := c.TermAs[A]("overlap_source(C, t)")
								tuple := c.Have(
									"t is an overlap tuple of degree m",
									"t ∈ overlap_tuples(C, S, m)",
									BySets(member, tuples[0]))
								source := c.Have(
									"its source is an object of the site",
									"overlap_source(C, t) ∈ C.objects",
									By(tuple, category, cech_complex.OverlapSourceObject.At(C, S, m, t)))
								complex := c.Have(
									"the Godement sections of F over it form a cochain complex",
									"cochain_complex(R, godement_complex(R, C, X, P, a, F, res, overlap_source(C, t)))",
									By(
										cover,
										eachPoint,
										presheaf,
										source,
										godement_complex.GodementComplexes.At(
											R, C, J, X, P, a, F, res, W)))
								positive := c.Have(
									"the degree k + 1 is positive",
									"0 < k + 1",
									ByArith())
								cycles := c.Have(
									"there the cycles of degree k + 1 are differentials of degree k",
									"«godementCycles»(k + 1, overlap_source(C, t)) ⊆ "+
										"image(«godementDifferential»(k, overlap_source(C, t)), "+
										"    «godementTerm»(k, overlap_source(C, t)).carrier)",
									By(
										positive,
										member,
										given[1].At(t, c.TermAs[Nat]("k + 1")),
										complex,
										godement_complex.GodementExactIffTermOnto.At(R, C, X, P, a, F, res, W, k)))
								c.Show(
									"and every differential of degree k is a cycle",
									By(
										cycles,
										source,
										resolution[0].At(k),
										site.ShortExactProjection.At(
											R,
											C,
											J,
											c.TermAs[sheafOfTrees]("«godementCycleSheaf»(k)"),
											c.TermAs[treeRestriction]("«godementRestriction»(k)"),
											c.TermAs[sheafOfTrees]("«godementTerm»(k)"),
											c.TermAs[treeRestriction]("«godementRestriction»(k)"),
											c.TermAs[sheafOfTrees]("«godementCycleSheaf»(k + 1)"),
											c.TermAs[treeRestriction]("«godementRestriction»(k + 1)"),
											c.TermAs[treeMap]("«include»"),
											c.TermAs[treeMap]("«godementDifferential»(k)")),
										At(
											site.SiteSheafMapSections,
											R,
											C,
											c.TermAs[sheafOfTrees]("«godementTerm»(k)"),
											c.TermAs[treeRestriction]("«godementRestriction»(k)"),
											c.TermAs[sheafOfTrees]("«godementCycleSheaf»(k + 1)"),
											c.TermAs[treeRestriction]("«godementRestriction»(k + 1)"),
											c.TermAs[treeMap]("«godementDifferential»(k)"),
											W),
										set_image.ImageSubsetIff,
										set_order.SubsetAntisym))
							}))))
			}))
		arg.Show(
			"the Čech rows on S are short exact and their middles acyclic",
			SplitConjAll(
				Case(
					"each row 0 → Z^k → G^k → Z^(k+1) → 0 stays exact on S, its projection onto on the components",
					Derive(func(b *Argument) {
						k := b.FixAs[Nat]("k")
						b.Show(
							"read the row at k on S",
							By(
								resolution[0].At(k),
								arrows,
								onto.At(k),
								At(cech_complex.CechSheafShortExactOnComponents,
									R,
									C,
									J,
									b.TermAs[sheafOfTrees]("«godementCycleSheaf»(k)"),
									b.TermAs[treeRestriction]("«godementRestriction»(k)"),
									b.TermAs[sheafOfTrees]("«godementTerm»(k)"),
									b.TermAs[treeRestriction]("«godementRestriction»(k)"),
									b.TermAs[sheafOfTrees]("«godementCycleSheaf»(k + 1)"),
									b.TermAs[treeRestriction]("«godementRestriction»(k + 1)"),
									b.TermAs[treeMap]("«include»"),
									b.TermAs[treeMap]("«godementDifferential»(k)"),
									S)))
					})),
				Case(
					"and so does the foot 0 → F → G^0 → Z^1 → 0",
					By(
						resolution[1],
						arrows,
						onto.At(arg.TermAs[Nat]("0")),
						At(cech_complex.CechSheafShortExactOnComponents,
							R,
							C,
							J,
							F,
							res,
							arg.TermAs[sheafOfTrees]("«godementTerm»(0)"),
							arg.TermAs[treeRestriction]("«godementRestriction»(0)"),
							arg.TermAs[sheafOfTrees]("«godementCycleSheaf»(1)"),
							arg.TermAs[treeRestriction]("«godementRestriction»(1)"),
							arg.TermAs[Fun2[A, D, treeClass]]("godement_unit(R, C, X, P, a, F, res)"),
							arg.TermAs[treeMap]("«godementDifferential»(0)"),
							S))),
				Case(
					"every Godement term is Čech-acyclic, on S in particular",
					Derive(func(b *Argument) {
						k := b.FixAs[Nat]("k")
						b.FixAs[Nat]("m")
						positive := b.Have(
							"the degree m + 1 is positive",
							"0 < m + 1",
							ByArith())
						b.Show(
							"read the acyclicity of G^k on S in degree m + 1",
							By(
								positive,
								object,
								covers,
								eachPoint,
								decomposable,
								presheaf,
								godement_acyclic.GodementTermsCechAcyclic.At(R, C, J, X, P, a, F, res, k),
								godement_germ_families.CechAcyclicDef.At(
									R,
									C,
									J,
									b.TermAs[sheafOfTrees]("«godementTerm»(k)"),
									b.TermAs[treeRestriction]("«godementRestriction»(k)"))))
					}))))
	}),
})}
