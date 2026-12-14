// acyclic_resolution_vanishing.go — the one-step case of an acyclic
// resolution: a sheaf with a short exact sequence into two sheaves without
// cohomology over an object in positive degrees has none there in degrees
// two and above.

package acyclic_resolution

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/cochain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/cohomology_long_exact"
	"github.com/euc-ai/xugo/library/proofs/category/site/sheaf_cohomology"
	"github.com/euc-ai/xugo/library/proofs/category/site/site"
	"github.com/euc-ai/xugo/library/registry"
)

// AcyclicResolutionVanishing — let 0 → F → K → Q → 0 be a short exact
// sequence of sheaves of modules on a pointed site, and U an object at which
// K has no cohomology from degree two on and Q none in positive degrees. Then
// F has no cohomology at U in degrees two and above: the sequence gives a
// short exact sequence of the complexes of sections of the Godement
// resolutions over U (sheaf_cohomology.SheafCohomologyLongExact), and in
// degree n = m + 1 the complex of F sits between that of K in degree m + 1
// and that of Q in degree m, both exact there
// (sheaf_cohomology.SheafCohomologyTrivialIffExact), so it is exact in degree
// n (cohomology_long_exact.SubcomplexVanishing).
var AcyclicResolutionVanishing = acyclicResolutionVanishingThm{family.Add(registry.ProofEntry{
	Name: "AcyclicResolutionVanishing",
	Key:  "prop_ff5c2a7d56b592a5",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A, M). " +
			"∀J:(A → set(set(M))). " +
			"∀X:set(I). " +
			"∀P:(I → A → set(Z)). " +
			"∀a:(I → M → Z → Z). " +
			"∀F:(A → module_ops(B, D)). " +
			"∀res:(M → D → D). " +
			"∀K:(A → module_ops(B, E)). " +
			"∀resK:(M → E → E). " +
			"∀Q:(A → module_ops(B, H)). " +
			"∀resQ:(M → H → H). " +
			"∀i:(A → D → E). " +
			"∀p:(A → E → H). " +
			"∀U:A. " +
			"∀n:num.",
		Hypotheses: []string{
			"coverage(C, J)",
			"∀k:I. k ∈ X ⇒ site_point(C, J, P(k), a(k))",
			"site_short_exact(R, C, J, F, res, K, resK, Q, resQ, i, p)",
			"U ∈ C.objects",
			"∀m:num. 2 ≤ m ⇒ «cohomology»(K, resK, m).carrier = {«cohomology»(K, resK, m).zero}",
			"∀m:num. 1 ≤ m ⇒ «cohomology»(Q, resQ, m).carrier = {«cohomology»(Q, resQ, m).zero}",
			"2 ≤ n",
		},
		Conclusion: "«cohomology»(F, res, n).carrier = {«cohomology»(F, res, n).zero}",
		Abbrev: Abbrev{
			// The cohomology over U of a sheaf of modules, and the complex of sections of its Godement
			// resolution there.
			{Name: "cohomology", Text: "λS:(A → module_ops(B, D)). λr:(M → D → D). λm:num. " +
				"    sheaf_cohomology(R, C, X, P, a, S, r, U, m)"},
			{Name: "godement", Text: "λS:(A → module_ops(B, D)). λr:(M → D → D). " +
				"    godement_complex(R, C, X, P, a, S, r, U)"},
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
		K *Arrow[A, ModuleOps[B, E]],
		resK *Arrow2[M, E, E],
		Q *Arrow[A, ModuleOps[B, H]],
		resQ *Arrow2[M, H, H],
		i *Arrow2[A, D, E],
		p *Arrow2[A, E, H],
		U *Expr[A],
		n *Expr[Nat],
		coverage, points, short, object, acyclicK, acyclicQ, two Fact,
	) {
		sequence := b.Have(
			"the short exact sequence of sheaves gives a short exact sequence "+
				"of the complexes of sections of the Godement resolutions over U",
			"short_exact_cochain_complexes(R, "+
				"    «godement»(F, res), "+
				"    «godement»(K, resK), "+
				"    «godement»(Q, resQ), "+
				"    λd:num. godement_complex_map(R, C, X, P, a, K, resK, U, i), "+
				"    λd:num. godement_complex_map(R, C, X, P, a, Q, resQ, U, p))",
			By(coverage, points, short, object, sheaf_cohomology.SheafCohomologyLongExact))
		m, mDef := b.LetAs[Nat]("m", "n - 1")
		next := b.TermAs[Nat]("m + 1")
		degree := b.Have(
			"n is m + 1 with m at least one",
			"n = m + 1 ∧ 1 ≤ m ∧ 2 ≤ m + 1",
			ByArith(two, mDef))
		middle := b.Have(
			"K has no cohomology in degree m + 1, so its Godement complex is exact there",
			"cochain_exact_at(«godement»(K, resK), m + 1)",
			By(
				degree,
				cochain_complex.CochainExactAtDef,
				acyclicK.At(next),
				coverage,
				points,
				site.ModuleSheafPresheaf.Read(site.ShortExactSheaf.Read(short)),
				object,
				At(sheaf_cohomology.SheafCohomologyTrivialIffExact, R, C, J, X, P, a, K, resK, U, next)))
		right := b.Have(
			"Q has no cohomology in degree m, so its Godement complex is exact there",
			"cochain_exact_at(«godement»(Q, resQ), m)",
			By(
				degree,
				cochain_complex.CochainExactAtDef,
				acyclicQ.At(m),
				coverage,
				points,
				site.ModuleSheafPresheaf.Read(site.ShortExactQuotientSheaf.Read(short)),
				object,
				At(sheaf_cohomology.SheafCohomologyTrivialIffExact, R, C, J, X, P, a, Q, resQ, U, m)))
		exact := b.Have(
			"so the complex of F is exact in degree m + 1, which is n",
			"cochain_exact_at(«godement»(F, res), n)",
			By(degree, right, middle, cohomology_long_exact.SubcomplexVanishing.Read(sequence).At(m)))
		b.Show(
			"and its cohomology in degree n is zero",
			By(
				exact,
				cochain_complex.CochainExactAtDef,
				coverage,
				points,
				site.ModuleSheafPresheaf.Read(site.ShortExactSubSheaf.Read(short)),
				object,
				At(sheaf_cohomology.SheafCohomologyTrivialIffExact, R, C, J, X, P, a, F, res, U, n)))
	}),
})}
