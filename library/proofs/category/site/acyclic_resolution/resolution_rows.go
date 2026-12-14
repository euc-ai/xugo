package acyclic_resolution

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/chain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/cochain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/category/site/sheaf_cohomology"
	"github.com/euc-ai/xugo/library/proofs/category/site/site"
	"github.com/euc-ai/xugo/library/registry"
)

// ResolutionKernelRows — the differential gives a short exact row from each
// cocycle sheaf through its term to the next cocycle sheaf. The augmentation
// identifies the first kernel with the resolved sheaf.
var ResolutionKernelRows = resolutionKernelRowsThm{family.Add(registry.ProofEntry{
	Name: "ResolutionKernelRows",
	Key:  "prop_6365596d1b520edd",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A, M). " +
			"∀J:(A → set(set(M))). " +
			"∀F:(A → module_ops(B, D)). " +
			"∀res:(M → D → D). " +
			"∀E:(A → complex_ops(B, H)). " +
			"∀r:(num → M → H → H). " +
			"∀ε:(A → D → H).",
		Hypotheses: []string{
			"coverage(C, J)",
			"module_site_sheaf(R, C, J, F, res)",
			"site_resolution(R, C, J, F, res, E, r, ε)",
		},
		Conclusion: "(∀j:num. «cycleRow»(j)) ∧ " +
			"site_short_exact(R, " +
			"    C, " +
			"    J, " +
			"    F, " +
			"    res, " +
			"    «complexTerm»(0), " +
			"    r(0), " +
			"    «resCycles»(1), " +
			"    r(1), " +
			"    ε, " +
			"    «differential»(0))",
		Abbrev: Abbrev{
			{Name: "differential", Text: "λj:num. λW:A. E(W).d(j)"},
			{Name: "cycleRow", Text: "λj:num. " +
				"    site_short_exact(R, " +
				"        C, " +
				"        J, " +
				"        «resCycles»(j), " +
				"        r(j), " +
				"        «complexTerm»(j), " +
				"        r(j), " +
				"        «resCycles»(j + 1), " +
				"        r(j + 1), " +
				"        λW:A. λv:H. v, " +
				"        «differential»(j))"},
			{Name: "differentialKernel", Text: "λj:num. λW:A. " +
				"    group_kernel(«complexTerm»(j + 1, W).zero, «complexTerm»(j, W).carrier, E(W).d(j))"},
			{Name: "kernelSheaf", Text: "λj:num. λW:A. " +
				"    restrict_module(«complexTerm»(j, W), «differentialKernel»(j, W))"},
		},
	}, func(
		b *Argument,
		R *Expr[RingOps[B]], C *Expr[CategoryOps[A, M]], J *Arrow2[A, Set[M], Bool],
		F *Arrow[A, ModuleOps[B, D]], res *Arrow2[M, D, D],
		E *Arrow[A, ComplexOps[B, H]], r *Expr[Fun3[Nat, M, H, H]], ε *Arrow2[A, D, H],
		cover, sheaf, resolution Fact,
	) {
		complex := b.Have(
			"the resolution is a sheaf of cochain complexes",
			"site_sheaf_complex(R, C, J, E, r)",
			By(resolution, site.ResolutionComplex.At(R, C, J, F, res, E, r, ε)))
		termSheaves := b.Have(
			"each term is a sheaf of modules",
			"∀q:num. module_site_sheaf(R, C, J, «complexTerm»(q), r(q))",
			By(site.SheafComplexTermSheaf.Read(complex)))
		differentials := b.Have(
			"the differentials are maps of sheaves",
			"∀q:num. "+
				"    site_sheaf_map(R, "+
				"        C, "+
				"        «complexTerm»(q), "+
				"        r(q), "+
				"        «complexTerm»(q + 1), "+
				"        r(q + 1), "+
				"        «differential»(q))",
			By(site.SheafComplexDifferentialMap.Read(complex)))
		rows := b.Have(
			"the rows between successive cocycle sheaves are short exact",
			"∀j:num. «cycleRow»(j)",
			Derive(func(c *Argument) {
				j := c.FixAs[Nat]("j")
				square := c.Have(
					"two successive differentials of sections compose to zero",
					Statement{
						Binders:    "∀W:A. ∀s:H.",
						Hypotheses: []string{"W ∈ C.objects", "s ∈ «complexTerm»(j, W).carrier"},
						Conclusion: "E(W).d(j + 1, E(W).d(j, s)) = «complexTerm»(j + 1 + 1, W).zero",
					},
					Simp(
						Fwd(chain_complex.ComplexModuleDef),
						Fwd(module_record.ModCarrierDef),
						Fwd(module_record.ModZeroDef)),
					Derive(func(d *Argument) {
						W, s := d.FixAs[A]("W"), d.FixAs[H]("s")
						onObject := d.Assume()
						d.Show(
							"apply the square-zero law to the complex of sections",
							By(
								complex,
								onObject,
								site.SheafComplexCochainComplex.At(R, C, J, E, r, W),
								cochain_complex.CochainCoboundaryTwice.At(R, E.Apply(W), j, s)))
					}))
				local := c.Have(
					"a section in the kernel is locally a boundary",
					Statement{
						Binders:    "∀W:A. ∀s:H.",
						Hypotheses: []string{"W ∈ C.objects", "s ∈ «differentialKernel»(j + 1, W)"},
						Conclusion: "∃S:set(M). " +
							"    S ∈ J(W) ∧ " +
							"    (∀f:M. " +
							"        f ∈ S ⇒ " +
							"        ∃v:H. " +
							"            v ∈ «complexTerm»(j, C.source(f)).carrier ∧ E(C.source(f)).d(j, v) = r(j + 1, f, s))",
					},
					Simp(
						Fwd(chain_complex.ComplexModuleDef),
						Fwd(module_record.ModCarrierDef),
						Fwd(module_record.ModZeroDef),
						Rev(cochain_complex.CocyclesKernel)),
					Derive(func(d *Argument) {
						W, s := d.FixAs[A]("W"), d.FixAs[H]("s")
						cocycle := d.Assume()
						d.Show(
							"apply local exactness to the cocycle over W",
							By(resolution, cocycle, site.ResolutionLocallyExact.At(R, C, J, F, res, E, r, ε, j, W, s)))
					}))
				kernelRow := c.Have(
					"the kernel inclusion and differential form a short exact row",
					"site_short_exact(R, "+
						"    C, "+
						"    J, "+
						"    «kernelSheaf»(j), "+
						"    r(j), "+
						"    «complexTerm»(j), "+
						"    r(j), "+
						"    «kernelSheaf»(j + 1), "+
						"    r(j + 1), "+
						"    λW:A. λv:H. v, "+
						"    «differential»(j))",
					By(
						cover,
						termSheaves,
						differentials,
						square,
						local,
						sheaf_cohomology.SheafComplexKernelShortExact.At(R, C, J,
							c.TermAs[Fun2[Nat, A, ModuleOps[B, H]]]("«complexTerm»"),
							r, c.TermAs[Fun3[Nat, A, H, H]]("«differential»"), j)))
				c.Show(
					"the differential kernels are the cocycles",
					Simp(Fwd(cochain_complex.CocyclesKernel), Fwd(chain_complex.ComplexModuleDef)),
					By(c.Simplified(
						kernelRow,
						Fwd(chain_complex.ComplexModuleDef),
						Fwd(module_record.ModCarrierDef),
						Fwd(module_record.ModZeroDef))))
			}))
		b.Do(SplitConjAll(
			Case(
				"the ordinary rows are short exact",
				By(rows)),
			Case(
				"the augmentation identifies the first kernel with F",
				Derive(func(c *Argument) {
					one := c.Have(
						"the successor of zero is one",
						"0 + 1 = 1",
						ByArith())
					c.Show(
						"replace the degree-zero kernel by F using the augmentation",
						By(
							rows.At(c.TermAs[Nat]("0")),
							sheaf,
							resolution,
							one,
							site.ResolutionAugmentation.At(R, C, J, F, res, E, r, ε),
							site.SiteShortExactReplaceKernel.At(R, C, J,
								c.TermAs[Fun[A, ModuleOps[B, H]]]("«resCycles»(0)"),
								c.TermAs[Fun2[M, H, H]]("r(0)"),
								c.TermAs[Fun[A, ModuleOps[B, H]]]("«complexTerm»(0)"),
								c.TermAs[Fun2[M, H, H]]("r(0)"),
								c.TermAs[Fun[A, ModuleOps[B, H]]]("«resCycles»(1)"),
								c.TermAs[Fun2[M, H, H]]("r(1)"), F, res,
								c.TermAs[Fun2[A, H, H]]("λW:A. λv:H. v"),
								c.TermAs[Fun2[A, H, H]]("«differential»(0)"), ε)))
				}))))
	}),
})}

// ResolutionGodementRows — the short exact rows of a resolution give
// short exact rows of Godement complexes over U, starting with the
// Godement complex of the resolved sheaf.
var ResolutionGodementRows = resolutionGodementRowsThm{family.Add(registry.ProofEntry{
	Name: "ResolutionGodementRows",
	Key:  "prop_f4ea088b259d3319",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A, M). " +
			"∀J:(A → set(set(M))). " +
			"∀X:set(I). " +
			"∀P:(I → A → set(Z)). " +
			"∀a:(I → M → Z → Z). " +
			"∀F:(A → module_ops(B, D)). " +
			"∀res:(M → D → D). " +
			"∀E:(A → complex_ops(B, H)). " +
			"∀r:(num → M → H → H). " +
			"∀ε:(A → D → H). " +
			"∀U:A.",
		Hypotheses: []string{
			"coverage(C, J)",
			"∀i:I. i ∈ X ⇒ site_point(C, J, P(i), a(i))",
			"module_site_sheaf(R, C, J, F, res)",
			"site_resolution(R, C, J, F, res, E, r, ε)",
			"U ∈ C.objects",
		},
		Conclusion: "(∀j:num. " +
			"    short_exact_cochain_complexes(R, " +
			"        «GZ»(j), " +
			"        «GE»(j), " +
			"        «GZ»(j + 1), " +
			"        «resInclusion»(j), " +
			"        «resProjection»(j))) ∧ " +
			"short_exact_cochain_complexes(R, «GF», «GE»(0), «GZ»(1), «resUnit», «resProjection»(0))",
	}, func(
		b *Argument,
		R *Expr[RingOps[B]], C *Expr[CategoryOps[A, M]], J *Arrow2[A, Set[M], Bool],
		X *Expr[Set[I]], P *Expr[Fun3[I, A, Z, Bool]], a *Expr[Fun3[I, M, Z, Z]],
		F *Arrow[A, ModuleOps[B, D]], res *Arrow2[M, D, D],
		E *Arrow[A, ComplexOps[B, H]], r *Expr[Fun3[Nat, M, H, H]], ε *Arrow2[A, D, H], U *Expr[A],
		cover, eachPoint, sheaf, resolution, object Fact,
	) {
		rows := b.Conjuncts(
			GroupPremises(cover, sheaf, resolution, At(ResolutionKernelRows, R, C, J, F, res, E, r, ε)),
			"the rows between successive cocycle sheaves are short exact",
			"the augmented row is short exact")
		b.Do(SplitConjAll(
			Case(
				"the ordinary rows give short exact sequences of Godement complexes",
				Derive(func(c *Argument) {
					j := c.FixAs[Nat]("j")
					c.Show(
						"take the Godement complexes of the row in degree j",
						By(
							cover,
							eachPoint,
							object,
							rows[0].At(j),
							sheaf_cohomology.SheafCohomologyLongExact.At(R, C, J, X, P, a,
								c.TermAs[Fun[A, ModuleOps[B, H]]]("«resCycles»(j)"), c.TermAs[Fun2[M, H, H]]("r(j)"),
								c.TermAs[Fun[A, ModuleOps[B, H]]]("«complexTerm»(j)"), c.TermAs[Fun2[M, H, H]]("r(j)"),
								c.TermAs[Fun[A, ModuleOps[B, H]]]("«resCycles»(j + 1)"), c.TermAs[Fun2[M, H, H]]("r(j + 1)"),
								c.TermAs[Fun2[A, H, H]]("λW:A. λv:H. v"),
								c.TermAs[Fun2[A, H, H]]("λW:A. E(W).d(j)"), U)))
				})),
			Case(
				"the augmented row gives the foot of the Godement tower",
				Derive(func(c *Argument) {
					one := c.Have(
						"the successor of zero is one",
						"0 + 1 = 1",
						ByArith())
					c.Show(
						"take the Godement complexes of the augmented row",
						By(
							cover,
							eachPoint,
							object,
							rows[1],
							one,
							sheaf_cohomology.SheafCohomologyLongExact.At(R, C, J, X, P, a, F, res,
								c.TermAs[Fun[A, ModuleOps[B, H]]]("«complexTerm»(0)"), c.TermAs[Fun2[M, H, H]]("r(0)"),
								c.TermAs[Fun[A, ModuleOps[B, H]]]("«resCycles»(1)"), c.TermAs[Fun2[M, H, H]]("r(1)"),
								ε, c.TermAs[Fun2[A, H, H]]("λW:A. E(W).d(0)"), U)))
				}))))
	}),
})}
