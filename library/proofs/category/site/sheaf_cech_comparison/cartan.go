package sheaf_cech_comparison

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/category/site/cech/cech_complex"
	"github.com/euc-ai/xugo/library/proofs/category/site/godement/godement_complex"
	"github.com/euc-ai/xugo/library/proofs/category/site/sheaf_cohomology"
	"github.com/euc-ai/xugo/library/proofs/category/site/site"
	"github.com/euc-ai/xugo/library/proofs/category/site/site_points"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/registry"
)

// CechAcyclicIsAcyclic — Cartan's criterion: a sheaf with no Čech cohomology
// in positive degrees on any covering family of any object has no cohomology
// in positive degrees. The section projection to each successive Godement
// kernel is onto because the kernel before it has no first Čech cohomology,
// and the short exact Čech rows carry Čech acyclicity to the next kernel.
var CechAcyclicIsAcyclic = cechAcyclicIsAcyclicThm{family.Add(registry.ProofEntry{
	Name: "CechAcyclicIsAcyclic",
	Key:  "prop_e2de49b5140d596e",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A, M). " +
			"∀J:(A → set(set(M))). " +
			"∀X:set(I). " +
			"∀P:(I → A → set(Z)). " +
			"∀a:(I → M → Z → Z). " +
			"∀F:(A → module_ops(B, D)). " +
			"∀res:(M → D → D).",
		Hypotheses: []string{
			"decomposable_coverage(C, J)",
			"conservative_points(C, J, X, P, a)",
			"module_site_sheaf(R, C, J, F, res)",
			"cech_acyclic(R, C, J, F, res)",
		},
		Conclusion: "sheaf_acyclic(R, C, X, P, a, F, res)",
		Abbrev: Abbrev{
			{Name: "Q", Text: "λU:A. godement_complex(R, C, X, P, a, F, res, U)"},
			{Name: "cycles", Text: "λn:num. λU:A. " +
				"    group_kernel(«godementTerm»(n + 1, U).zero, " +
				"        «godementTerm»(n, U).carrier, " +
				"        «godementDifferential»(n, U))"},
			{Name: "cycleSheaf", Text: "λn:num. λU:A. restrict_module(«godementTerm»(n, U), «cycles»(n, U))"},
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
		given Fact,
	) {
		h := b.Conjuncts(
			given,
			"decomposable coverage",
			"conservative points",
			"the coefficient sheaf",
			"Čech acyclicity")
		eachPoint := site_points.ConservativePointsArePoints.Read(h[1]).AsFact()
		cover := b.Have(
			"the site has coverage",
			"coverage(C,J)",
			By(h[0], cech_complex.DecomposableCoverageDef.At(C, J)))
		presheaf := b.Have(
			"the coefficients form a module presheaf",
			"module_site_presheaf(R,C,F,res)",
			By(b.Unfolded(h[2], site.ModuleSiteSheafDef)))
		b.Show(
			"positive-degree cocycles have a term preimage over each object",
			Simp(Fwd(sheaf_cohomology.SheafAcyclicDef)),
			Derive(func(c *Argument) {
				U := c.FixAs[A]("U")
				c.FixAs[Nat]("m")
				data := c.Conjuncts(
					c.Assume(),
					"U is an object",
					"the degree is positive")
				n, index := c.ObtainAs[Nat](
					"write the degree as a successor",
					"∃n:num. m=n+1",
					Derive(func(d *Argument) {
						d.Take(d.TermAs[Nat]("m-1"))
						d.Show(
							"the predecessor has successor m",
							ByArith(data[1]))
					}))
				complex := c.Have(
					"the resolution forms a complex over U",
					"cochain_complex(R,«Q»(U))",
					By(
						cover,
						eachPoint,
						presheaf,
						data[0],
						At(godement_complex.GodementComplexes, R, C, J, X, P, a, F, res, U)))
				result := c.Conjuncts(
					GroupPremises(given, At(cartanKernelProjectionOnto, R, C, J, X, P, a, F, res, n)),
					"the term projection lifts sections on every object",
					"the successor kernel is Čech acyclic")
				carrier := c.Have(
					"the kernel sheaf of degree n + 1 has the cycles as its sections",
					"«cycleSheaf»(n+1,U).carrier=«cycles»(n+1,U)",
					Simp(Fwd(module_record.RestrictModuleDef), Fwd(module_record.ModCarrierDef)),
					Basic())
				c.Show(
					"the degree m cocycles coincide with coboundaries",
					index.Rw(),
					By(
						data[0],
						complex,
						result[0].At(U),
						carrier,
						set_order.SubsetRefl.At(c.TermAs[Set[treeClass]]("«cycles»(n+1,U)")),
						At(godement_complex.GodementExactIffTermOnto, R, C, X, P, a, F, res, U, n)))
			}))
	}),
})}
