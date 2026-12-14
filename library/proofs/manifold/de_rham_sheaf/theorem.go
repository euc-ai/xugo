// theorem.go — the de Rham theorem in its sheaf form: the de Rham complexes of
// the open sets of a manifold are an acyclic resolution of the locally
// constant real functions, so on every open set their cohomology is the sheaf
// cohomology of those functions, compatibly with restriction.

package de_rham_sheaf

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/chain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/cochain_complex"
	"github.com/euc-ai/xugo/library/proofs/category/site/open_site"
	"github.com/euc-ai/xugo/library/proofs/category/site/sheaf_cohomology"
	"github.com/euc-ai/xugo/library/proofs/manifold/de_rham"
	"github.com/euc-ai/xugo/library/proofs/manifold/smooth_manifold"
	"github.com/euc-ai/xugo/library/registry"
)

// DeRhamSheafTheorem — the de Rham theorem in its sheaf form: on every open set
// U of a smooth manifold the comparison is an isomorphism from the de Rham
// cohomology of U to the sheaf cohomology over U of the locally constant real
// functions, and it commutes with restriction to an open subset. The de Rham
// complexes resolve the locally constant functions (PoincareSheafResolution)
// by sheaves without higher cohomology (DifferentialFormSheafAcyclic), so the
// comparison of an acyclic resolution on the open site applies
// (OpenSiteResolutionComparison), its restriction clause the one here.
var DeRhamSheafTheorem = deRhamSheafTheoremThm{family.Add(registry.ProofEntry{
	Name: "DeRhamSheafTheorem",
	Key:  "prop_d8d98fd4ec1a4ba",
	Reading: "On every open set of every smooth manifold, compact or not, connected or not, the de " +
		"Rham cohomology is the sheaf cohomology of the locally constant real functions, through a fixed " +
		"map. U = ⋃M.topology gives the manifold's own de Rham complex (DifferentialFormSheafComplex); U " +
		"= ∅ gives zero on both sides. The restriction of a class to V restricts its forms, which is the " +
		"pullback along the inclusion of V in U; the Godement side restricts as the sheaf does.",
	Build: family.Theorem(Statement{
		Binders: "∀M:smooth_manifold_on(A). ∀U:set(A). ∀k:num.",
		Hypotheses: []string{
			"U ∈ M.topology",
		},
		Conclusion: "module_isomorphism(real_ring, " +
			"    de_rham_cohomology_module(open_submanifold(M, U), k), " +
			"    «sheafCohomology»(U, k), " +
			"    de_rham_sheaf_comparison(M, U, k)) ∧ " +
			"(∀V:set(A). ∀c:set(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real). " +
			"    V ∈ M.topology ∧ V ⊆ U ∧ c ∈ de_rham_cohomology_module(open_submanifold(M, U), k).carrier ⇒ " +
			"    de_rham_sheaf_comparison(M, " +
			"        V, " +
			"        k, " +
			"        cohomology_map(de_rham_sheaf(M, V), " +
			"            λj:num. «formRestrict»(j, mk_morphism(V, U, ⊤)), " +
			"            k, " +
			"            c)) = " +
			"    cohomology_map(«godement»(V), " +
			"        λm:num. " +
			"        λγ:(num → set(prod(num, num → prod(A, bool)) → prod(set(A), prod(bool, A → real)))). " +
			"        λq:num. " +
			"            godement_restriction(real_ring, " +
			"                open_site(M.topology), " +
			"                ⋃M.topology, " +
			"                open_site_lifts, " +
			"                «push», " +
			"                «realConstants», " +
			"                «constantRestrict», " +
			"                q, " +
			"                mk_morphism(V, U, ⊤), " +
			"                γ(q)), " +
			"        k, " +
			"        de_rham_sheaf_comparison(M, U, k, c)))",
		Abbrev: Abbrev{
			{Name: "formGodement", Text: "λj:num. " +
				"    godement_complex(real_ring, " +
				"        open_site(M.topology), " +
				"        ⋃M.topology, " +
				"        open_site_lifts, " +
				"        «push», " +
				"        λW:set(A). complex_module(de_rham_sheaf(M, W), j), " +
				"        «formRestrict»(j), " +
				"        U)"},
		},
	}, func(a *Argument, manifold Fact, U *Expr[Set[A]], k *Expr[Nat], uOpen Fact) {
		M := a.TermAs[smooth_manifold.ManifoldOps[A]]("M")
		T := a.TermAs[Set[Set[A]]]("M.topology")
		topology := smooth_manifold.SmoothManifoldTopology.Read(manifold)
		resolution := a.Have(
			"the de Rham complexes of the open sets resolve the locally constant real functions",
			"site_resolution(real_ring, "+
				"    open_site(M.topology), "+
				"    open_site_coverage(M.topology), "+
				"    «realConstants», "+
				"    «constantRestrict», "+
				"    de_rham_sheaf(M), "+
				"    «formRestrict», "+
				"    «functionForm»)",
			By(manifold, PoincareSheafResolution.At(M)))
		acyclic := a.Have(
			"over U the forms of each degree have no sheaf cohomology in positive degrees",
			"∀j m:num. cochain_exact_at(«formGodement»(j), m + 1)",
			Derive(func(b *Argument) {
				j := b.FixAs[Nat]("j")
				b.FixAs[Nat]("m")
				positive := b.Have(
					"the successor degree is positive",
					"0 < m + 1",
					ByArith())
				b.Show(
					"the j-forms are an acyclic sheaf, and U is an object of the open site",
					Simp(Fwd(cochain_complex.CochainExactAtDef)),
					By(
						manifold,
						positive,
						uOpen,
						open_site.OpenSiteParts.At(T),
						DifferentialFormSheafAcyclic.At(M, j),
						sheaf_cohomology.SheafAcyclicDef))
			}))
		comparison := a.Conjuncts(
			GroupPremises(
				topology,
				resolution,
				uOpen,
				acyclic,
				open_site.OpenSiteResolutionComparison.At(
					T,
					a.TermAs[Fun[Set[A], chain_complex.ComplexOps[Real, manifoldForm]]]("de_rham_sheaf(M)"),
					a.TermAs[Fun3[Nat, openArrow, manifoldForm, manifoldForm]]("«formRestrict»"),
					a.TermAs[Fun2[Set[A], Fun[A, Real], manifoldForm]]("«functionForm»"),
					U,
					k)),
			"the comparison of the acyclic resolution is an isomorphism over U",
			"and it commutes with restriction to an open V inside U")
		a.Show(
			"the comparison is an isomorphism over U and commutes with restriction to V",
			SplitConj(
				Case(
					"the de Rham cohomology of U is the cohomology of the resolution over "+
						"U, and the comparison is an isomorphism onto the sheaf cohomology",
					Simp(Fwd(DeRhamSheafComparisonDef), Fwd(de_rham.CohomologyModuleDef), Rev(DeRhamSheafDef)),
					By(comparison[0])),
				Case(
					"restriction to V is the comparison's naturality along the inclusion of V in U",
					Derive(func(b *Argument) {
						V := b.FixAs[Set[A]]("V")
						c := b.FixAs[Set[manifoldForm]]("c")
						given := b.Conjuncts(
							b.Assume(),
							"V is open",
							"V lies in U",
							"c is a de Rham class over U")
						deRhamU := b.TermAs[chain_complex.ComplexOps[Real, manifoldForm]]("de_rham_sheaf(M, U)")
						class := b.Have(
							"c is a cohomology class of the de Rham complex over U",
							"c ∈ cohomology(de_rham_sheaf(M, U), k)",
							By(
								Normalized,
								given[2],
								de_rham.CohomologyModuleDef.At(
									b.TermAs[smooth_manifold.ManifoldOps[A]]("open_submanifold(M, U)"), k),
								DeRhamSheafDef.At(M, U),
								cochain_complex.CohomologyClassCarrier.At(deRhamU, k)))
						b.Show(
							"the restriction clause of the comparison, at V and c",
							Simp(Fwd(DeRhamSheafComparisonDef)),
							By(given[0], given[1], class, comparison[1].At(V, c)))
					}))))
	}),
})}
