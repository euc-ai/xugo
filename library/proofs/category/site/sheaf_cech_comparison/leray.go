package sheaf_cech_comparison

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/category/site/cech/cech_complex"
	"github.com/euc-ai/xugo/library/proofs/category/site/sheaf_cohomology"
	"github.com/euc-ai/xugo/library/registry"
)

// LerayAcyclicCover — Leray's theorem: for a covering family S of U on whose
// every finite overlap the sheaf has no cohomology in positive degrees, the
// Čech cohomology of S is the cohomology of the sheaf on U. The Godement
// resolution gives short exact rows of Čech and of Godement cochains whose
// middle terms are acyclic in both theories; dimension shifting compares the
// two sequences, their first terms both the cokernel of one map on sections.
var LerayAcyclicCover = lerayAcyclicCoverThm{family.Add(registry.ProofEntry{
	Name: "LerayAcyclicCover",
	Key:  "prop_4ea9752e71fd91bd",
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
			"∀q n:num. ∀t:prod(num, num → prod(M, M)). " +
				"    t ∈ overlap_tuples(C, S, q) ∧ 0 < n ⇒ " +
				"    cocycles(godement_complex(R, C, X, P, a, F, res, overlap_source(C, t)), n) = " +
				"    coboundaries(godement_complex(R, C, X, P, a, F, res, overlap_source(C, t)), n)",
		},
		Conclusion: "module_isomorphic(R, " +
			"    cohomology_module(site_cech_complex(R, C, F, res, S), p), " +
			"    sheaf_cohomology(R, C, X, P, a, F, res, U, p))",
	},
		func(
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
			p *Expr[Nat],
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
			cover := b.Have(
				"the site has coverage",
				"coverage(C,J)",
				By(h[0], cech_complex.DecomposableCoverageDef.At(C, J)))
			b.Cases(b.Term("p=0"))
			b.When(
				"the requested degree is zero",
				func(c *Argument, zero Fact) {
					c.Show(
						"degree zero on both sides is the module of sections",
						Simp(Fwd(zero)),
						By(cover, h[1], h[2], h[3], h[4], At(lerayDegreeZero, R, C, J, X, P, a, F, res, U, S)))
				})
			b.Otherwise(
				"the requested degree is positive",
				func(c *Argument, nonzero Fact) {
					n, degree := c.ObtainAs[Nat](
						"write the positive degree as a successor",
						"∃n:num. p=n+1",
						Derive(func(d *Argument) {
							d.Take(d.TermAs[Nat]("p-1"))
							d.Show(
								"subtracting one gives the predecessor",
								ByArith(nonzero))
						}))
					c.Show(
						"compare the two cohomologies using the exact resolution rows",
						Simp(Fwd(degree), Fwd(sheaf_cohomology.SheafCohomologyDef)),
						By(given, At(lerayPositive, R, C, J, X, P, a, F, res, U, S, n)))
				})
		}),
})}
