// resolution_comparison.go — the comparison of an acyclic resolution on the
// open site: for a resolution of the locally constant real functions whose
// terms have no sheaf cohomology in positive degrees over an open set U, the
// comparison is an isomorphism over U onto the sheaf cohomology and commutes
// with restriction to a smaller open set.

package open_site

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/chain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/category/category"
	"github.com/euc-ai/xugo/library/proofs/category/site/acyclic_resolution"
	"github.com/euc-ai/xugo/library/proofs/topology/topological_space"
	"github.com/euc-ai/xugo/library/registry"
)

// OpenSiteResolutionComparison — on the open site of a topology, a resolution
// of the locally constant real functions whose terms have no sheaf cohomology
// in positive degrees over an open set U computes their sheaf cohomology over
// U: the comparison is an isomorphism, and it commutes with restriction to an
// open V ⊆ U. The open covers are a coverage with the points of the space a
// conservative family of points, the locally constant functions are a sheaf,
// and U is an object; so the comparison of an acyclic resolution applies, and
// its naturality along the inclusion of V in U is the restriction clause.
var OpenSiteResolutionComparison = openSiteResolutionComparisonThm{family.Add(registry.ProofEntry{
	Name: "OpenSiteResolutionComparison",
	Key:  "prop_f19ba846e5a89791",
	Build: family.Theorem(Statement{
		Binders: "∀T:set(set(A)). " +
			"∀E:(set(A) → complex_ops(real, D)). " +
			"∀r:(num → morphism_triple(set(A), bool) → D → D). " +
			"∀ε:(set(A) → (A → real) → D). " +
			"∀U:set(A). " +
			"∀k:num.",
		Hypotheses: []string{
			"is_topology(T)",
			"site_resolution(real_ring, " +
				"    open_site(T), " +
				"    open_site_coverage(T), " +
				"    «constants», " +
				"    «constantRestrict», " +
				"    E, " +
				"    r, " +
				"    ε)",
			"U ∈ T",
			"∀j m:num. cochain_exact_at(«termGodement»(j), m + 1)",
		},
		Conclusion: "module_isomorphism(real_ring, " +
			"    cohomology_module(E(U), k), " +
			"    sheaf_cohomology(real_ring, " +
			"        open_site(T), " +
			"        ⋃T, " +
			"        open_site_lifts, " +
			"        «push», " +
			"        «constants», " +
			"        «constantRestrict», " +
			"        U, " +
			"        k), " +
			"    «comparison»(U)) ∧ " +
			"(∀V:set(A). ∀c:set(D). " +
			"    V ∈ T ∧ V ⊆ U ∧ c ∈ cohomology(E(U), k) ⇒ " +
			"    «comparison»(V, cohomology_map(E(V), λj:num. r(j, mk_morphism(V, U, ⊤)), k, c)) = " +
			"    cohomology_map(godement_complex(real_ring, " +
			"            open_site(T), " +
			"            ⋃T, " +
			"            open_site_lifts, " +
			"            «push», " +
			"            «constants», " +
			"            «constantRestrict», " +
			"            V), " +
			"        λm:num. " +
			"        λγ:(num → set(prod(num, num → prod(A, bool)) → prod(set(A), prod(bool, A → real)))). " +
			"        λq:num. " +
			"            godement_restriction(real_ring, " +
			"                open_site(T), " +
			"                ⋃T, " +
			"                open_site_lifts, " +
			"                «push», " +
			"                «constants», " +
			"                «constantRestrict», " +
			"                q, " +
			"                mk_morphism(V, U, ⊤), " +
			"                γ(q)), " +
			"        k, " +
			"        «comparison»(U, c)))",
		Abbrev: Abbrev{
			{Name: "termGodement", Text: "λj:num. " +
				"    godement_complex(real_ring, " +
				"        open_site(T), " +
				"        ⋃T, " +
				"        open_site_lifts, " +
				"        «push», " +
				"        λW:set(A). complex_module(E(W), j), " +
				"        r(j), " +
				"        U)"},
			{Name: "comparison", Text: "λW:set(A). " +
				"    sheaf_resolution_comparison(real_ring, " +
				"        open_site(T), " +
				"        ⋃T, " +
				"        open_site_lifts, " +
				"        «push», " +
				"        «constants», " +
				"        «constantRestrict», " +
				"        E, " +
				"        r, " +
				"        ε, " +
				"        W, " +
				"        k)"},
		},
	}, func(
		a *Argument,
		T *Expr[Set[Set[A]]],
		E *Expr[Fun[Set[A], chain_complex.ComplexOps[Real, D]]],
		r *Expr[Fun3[Nat, inclusion, D, D]],
		ε *Expr[Fun2[Set[A], Fun[A, Real], D]],
		U *Expr[Set[A]],
		k *Expr[Nat],
		topology topological_space.IsTopologyFact[on.T],
		resolution, uOpen, acyclic Fact,
	) {
		coverage := a.Have(
			"the open covers are a coverage of the open site",
			"coverage(open_site(T), open_site_coverage(T))",
			By(topology, OpenSiteCoverage.At[A, D](T)))
		points := a.Have(
			"the points of the space are a conservative family of points of the open site",
			"conservative_points(open_site(T), open_site_coverage(T), ⋃T, open_site_lifts, «push»)",
			By(topology, OpenSiteConservativePoints.At[A, D](T)))
		constants := a.Have(
			"the locally constant real functions are a sheaf of real modules on the open site",
			"module_site_sheaf(real_ring, "+
				"    open_site(T), "+
				"    open_site_coverage(T), "+
				"    «constants», "+
				"    «constantRestrict»)",
			By(topology, LocallyConstantRealSheaf.At(T)))
		object := a.Have(
			"U is an object of the open site",
			"U ∈ open_site(T).objects",
			By(uOpen, OpenSiteParts.At(T)))
		a.Show(
			"the comparison is an isomorphism over U and commutes with restriction to V",
			SplitConj(
				Case(
					"the comparison of an acyclic resolution is an isomorphism onto the sheaf cohomology",
					By(
						acyclic,
						coverage,
						object,
						points,
						constants,
						resolution,
						acyclic_resolution.AcyclicResolutionComparison)),
				Case(
					"restriction to V is the comparison's naturality along the inclusion of V in U",
					Derive(func(b *Argument) {
						b.FixAs[Set[A]]("V")
						c := b.FixAs[Set[D]]("c")
						given := b.Assume()
						arrow := b.Have(
							"the inclusion of V in U is a morphism of the open site from V to U",
							"mk_morphism(V, U, ⊤) ∈ open_site(T).morphisms ∧ "+
								"open_site(T).source(mk_morphism(V, U, ⊤)) = V ∧ "+
								"open_site(T).target(mk_morphism(V, U, ⊤)) = U",
							By(uOpen, given, OpenSiteParts.At(T)))
						naturality := acyclic_resolution.AcyclicResolutionComparisonNaturality.At[
							Real, Set[A], inclusion, A, Bool, Fun[A, Real], D, Real, Real](
							b.TermAs[module_record.RingOps[Real]]("real_ring"),
							b.TermAs[category.CategoryOps[Set[A], inclusion]]("open_site(T)"),
							b.TermAs[Fun2[Set[A], Set[inclusion], Bool]]("open_site_coverage(T)"),
							b.TermAs[Set[A]]("⋃T"),
							b.TermAs[Fun3[A, Set[A], Bool, Bool]]("open_site_lifts"),
							b.TermAs[Fun3[A, inclusion, Bool, Bool]]("«push»"),
							b.TermAs[Fun[Set[A], module_record.ModuleOps[Real, Fun[A, Real]]]]("«constants»"),
							b.TermAs[Fun2[inclusion, Fun[A, Real], Fun[A, Real]]]("«constantRestrict»"),
							E,
							r,
							ε,
							U,
							k,
							c)
						b.Show(
							"the restriction square of the naturality, at the inclusion of V in U",
							By(coverage, object, given, arrow, points, constants, resolution, naturality))
					}))))
	}),
})}
