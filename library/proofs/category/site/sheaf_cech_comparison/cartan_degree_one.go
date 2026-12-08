package sheaf_cech_comparison

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/chain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/cochain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/category/site/cech/cech_complex"
	"github.com/euc-ai/xugo/library/proofs/category/site/godement/godement_complex"
	"github.com/euc-ai/xugo/library/proofs/category/site/sheaf_cohomology"
	"github.com/euc-ai/xugo/library/proofs/category/site/site"
	"github.com/euc-ai/xugo/library/proofs/category/site/site_points"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// cechAcyclicFirstExact — a Čech-acyclic sheaf has no first sheaf
// cohomology: its first sheaf cohomology is its first Čech cohomology
// (FirstCohomologyIsCech), whose every class is zero.
var cechAcyclicFirstExact = cechAcyclicFirstExactThm{family.Add(registry.ProofEntry{
	Name: "cechAcyclicFirstExact",
	Key:  "prop_168673aa19cdbad5",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A, M). " +
			"∀J:(A → set(set(M))). " +
			"∀X:set(I). " +
			"∀P:(I → A → set(Z)). " +
			"∀a:(I → M → Z → Z). " +
			"∀F:(A → module_ops(B, D)). " +
			"∀res:(M → D → D). " +
			"∀U:A.",
		Hypotheses: []string{
			"decomposable_coverage(C, J)",
			"conservative_points(C, J, X, P, a)",
			"module_site_sheaf(R, C, J, F, res)",
			"cech_acyclic(R, C, J, F, res)",
			"U ∈ C.objects",
		},
		Conclusion: "cocycles(«Q», 1) = coboundaries(«Q», 1)",
		Abbrev: Abbrev{
			{Name: "Q", Text: "godement_complex(R, C, X, P, a, F, res, U)"},
			{Name: "H", Text: "sheaf_cohomology(R, C, X, P, a, F, res, U, 1)"},
			{Name: "first", Text: "site_first_cohomology(R, C, J, F, res, U)"},
			{Name: "compare", Text: "sheaf_cech_comparison(R, C, J, X, P, a, F, res, U)"},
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
			"decomposable coverage",
			"conservative points",
			"the coefficient sheaf",
			"Čech acyclicity",
			"U is an object")
		cover := b.Have(
			"there is a coverage",
			"coverage(C,J)",
			By(h[0], cech_complex.DecomposableCoverageDef.At(C, J)))
		V := b.TermAs[ModuleOps[B, Set[cochainTreeFamily]]]("«H»")
		W := b.TermAs[ModuleOps[B, acyclicCechClass]]("«first»")
		iso := b.Have(
			"the sheaf and Čech first cohomologies are isomorphic",
			"module_isomorphism(R,«H»,«first»,«compare»)",
			By(h[0], h[1], h[2], h[4], At(FirstCohomologyIsCech, R, C, J, X, P, a, F, res, U)))
		linear := b.Have(
			"the comparison is linear",
			"module_homomorphism(R,«H»,«first»,«compare»)",
			By(b.Unfolded(iso, module_homomorphism.ModuleIsomorphismDef)))
		zero := b.Have(
			"zero belongs to the first Čech module",
			"«first».zero∈«first».carrier",
			By(group.OneIn.Read(module.AddGroupOn.Read(module_homomorphism.HomTarget.Read(linear)))))
		onlyZero := b.Have(
			"the first Čech module has only its zero class",
			"«first».carrier={«first».zero}",
			Simp(Fwd(set_basic.Extension), Fwd(set_basic.InSing)),
			Derive(func(c *Argument) {
				gamma := c.FixAs[acyclicCechClass]("γ")
				c.Iff()
				c.Forward(
					"each first Čech class equals zero",
					func(d *Argument, member Fact) {
						d.Show(
							"use exactness of every covering Čech complex",
							By(cover, h[2], h[4], h[3], member, At(acyclicFirstCechTrivial, R, C, J, F, res, U, gamma)))
					})
				c.Backward(
					"the zero class belongs to the carrier",
					func(d *Argument, equal Fact) {
						identity := d.Have(
							"the representative equals the zero class",
							"γ=«first».zero",
							Simp(Fwd(set_basic.Extension)),
							By(equal))
						d.Show(
							"substitute the zero class",
							identity.Rw(),
							By(zero))
					})
			}))
		isomorphic := b.Have(
			"the two first cohomology modules are isomorphic",
			"module_isomorphic(R,«H»,«first»)",
			By(iso, module_homomorphism.IsomorphicOfIsomorphism))
		trivial := b.Have(
			"the first sheaf cohomology is also trivial",
			"«H».carrier={«H».zero}",
			By(isomorphic, onlyZero, At(module_homomorphism.IsomorphicSingletonCarrier, R, V, W)))
		Q := b.TermAs[chain_complex.ComplexOps[B, cochainTreeFamily]]("«Q»")
		one := b.TermAs[Nat]("1")
		classes := b.Have(
			"so the first Godement cohomology has the zero class alone",
			"cohomology(«Q»,1)={coboundaries(«Q»,1)}",
			By(
				b.Simplified(trivial, Fwd(sheaf_cohomology.SheafCohomologyDef)),
				cochain_complex.CohomologyClassCarrier.At(Q, one)))
		complex := b.Have(
			"the Godement cochains over U form a complex",
			"cochain_complex(R,«Q»)",
			By(
				cover,
				site_points.ConservativePointsArePoints.Read(h[1]),
				b.Unfolded(h[2], site.ModuleSiteSheafDef),
				h[4],
				At(godement_complex.GodementComplexes, R, C, J, X, P, a, F, res, U)))
		b.Show(
			"one class means every cocycle is a coboundary",
			By(classes, cochain_complex.CohomologyTrivialIffExact.Read(complex).At(one)))
	}),
})}
