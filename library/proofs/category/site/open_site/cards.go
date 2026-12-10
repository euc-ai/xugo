// cards.go — the open_site cards: the open sets of a space as a site whose
// sheaves are the sheaves of the topology, its points, the representative
// tuples of its overlaps, the sheaf of locally constant functions, and the
// acyclicity of a sheaf with partition operators.

package open_site

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/cochain_complex"
	"github.com/euc-ai/xugo/library/proofs/category/preorder_category"
	"github.com/euc-ai/xugo/library/proofs/category/site/cech/cech_complex"
	"github.com/euc-ai/xugo/library/proofs/category/site/cech/pointed_presheaf"
	"github.com/euc-ai/xugo/library/proofs/category/site/sheaf_cech_comparison"
	"github.com/euc-ai/xugo/library/proofs/category/site/sheaf_cohomology"
	"github.com/euc-ai/xugo/library/proofs/category/site/site"
	"github.com/euc-ai/xugo/library/proofs/category/site/site_points"
	"github.com/euc-ai/xugo/library/proofs/topology/connected"
	"github.com/euc-ai/xugo/library/proofs/topology/presheaf"
	"github.com/euc-ai/xugo/library/registry"
)

var OpenSiteCoverage = openSiteCoverageThm{family.Add(registry.ProofEntry{
	Name: "OpenSiteCoverage",
	Key:  "prop_d1989c0fd31f408a",
	Deps: []registry.EntryLike{
		OpenSiteDef,
		OpenSiteCoverageDef,
		preorder_category.PreorderCategory,
		preorder_category.PreorderCategoryThin,
		site.CoverageDef,
		site.SiteSheafDef,
		presheaf.Sheaf,
	},
	Reading: "A morphism of the site is the inclusion «incl»(V, U) of its source in its " +
		"target, so the topology's restriction from U to V is res at «incl»(V, U), and res is read " +
		"at nothing else. The topology is load-bearing twice: a cover pulls back along V ⊆ U to " +
		"the traces of its members on V, open only in a topology, and presheaf's first conjunct is " +
		"is_topology(T). The empty family covers ∅ on both sides, so a sheaf has one section over ∅.",
	Build: family.Card(Statement{
		Binders:    "∀T:set(set(A)).",
		Hypotheses: []string{"is_topology(T)"},
		Conclusion: "coverage(open_site(T), open_site_coverage(T)) ∧ " +
			"(∀F:(set(A) → set(D)). ∀res:(morphism_triple(set(A), bool) → D → D). " +
			"    site_sheaf(open_site(T), open_site_coverage(T), F, res) ⇔ " +
			"    sheaf(T, F, λU:set(A). λV:set(A). res(«incl»(V, U))))",
	},
		"The inclusions are a category (PreorderCategory) with one morphism between two open "+
			"sets (PreorderCategoryThin). The one-member family of the identity covers; a cover S of "+
			"U pulls back along V ⊆ U to the inclusions of V ∩ W, W a source of S, whose composites "+
			"with V ⊆ U factor through the members; covers of the members compose to a cover of U. A "+
			"covering family of U is an open cover written as inclusions, and two members' sections "+
			"are compatible on the site exactly when they agree on every open subset of the two "+
			"sources, which by the composition law is agreement on the intersection: the locality "+
			"and gluing clauses of site_sheaf and of sheaf translate member by member."),
})}

var OpenSiteConservativePoints = openSiteConservativePointsThm{family.Add(registry.ProofEntry{
	Name: "OpenSiteConservativePoints",
	Key:  "prop_ef08a94f05751950",
	Deps: []registry.EntryLike{
		OpenSiteCoverage,
		OpenSiteLiftsDef,
		preorder_category.PreorderCategoryThin,
		site_points.ConservativePointsDef,
		site_points.SiteGermEqual,
	},
	Reading: "The point x of the space is a point of the site with the one lift ⊤ to each open " +
		"set holding x, pushed by the identity. A family of inclusions into U reaching every lift of " +
		"every point covers U, U lying in ⋃T, so it is its own refining covering family. The germ " +
		"clause asks s and t to be sections over their sets: a germ holds its own section only then.",
	Build: family.Card(Statement{
		Binders:    "∀T:set(set(A)).",
		Hypotheses: []string{"is_topology(T)"},
		Conclusion: "conservative_points(open_site(T), " +
			"    open_site_coverage(T), " +
			"    ⋃T, " +
			"    open_site_lifts, " +
			"    «push») ∧ " +
			"(∀F:(set(A) → set(D)). ∀res:(morphism_triple(set(A), bool) → D → D). ∀x:A. ∀U V:set(A). ∀s t:D. " +
			"    site_presheaf(open_site(T), F, res) ∧ U ∈ T ∧ V ∈ T ∧ x ∈ U ∧ x ∈ V ∧ s ∈ F(U) ∧ t ∈ F(V) ⇒ " +
			"    (site_germ(open_site(T), open_site_lifts(x), «push»(x), F, res, U, ⊤, s) = " +
			"        site_germ(open_site(T), open_site_lifts(x), «push»(x), F, res, V, ⊤, t) ⇔ " +
			"        (∃W:set(A). " +
			"            W ∈ T ∧ x ∈ W ∧ W ⊆ U ∧ W ⊆ V ∧ res(«incl»(W, U), s) = res(«incl»(W, V), t))))",
	},
		"The lifts of x are a filtering copresheaf: x lies in some open set, two open "+
			"sets holding x have their intersection below both, and two inclusions with the "+
			"same ends are one (PreorderCategoryThin); a cover of U holding x has a member "+
			"holding x. Conservativity: a family into U whose sources hold every point of U "+
			"covers U, so S' = S with identities. The germs: SiteGermEqual at the lifts ⊤, "+
			"a pointed span from W being the inclusions of an open W holding x into U and V."),
})}

var OpenCoverOverlapComponents = openCoverOverlapComponentsThm{family.Add(registry.ProofEntry{
	Name: "OpenCoverOverlapComponents",
	Key:  "prop_c6f8b30ed2fb7a98",
	Deps: []registry.EntryLike{
		OpenSiteCoverage,
		OpenOverlapTupleDef,
		preorder_category.PreorderCategoryThin,
		cech_complex.OverlapDecompositionCriterion,
		cech_complex.DecomposableCoverageDef,
		pointed_presheaf.OverlapFibreDecompositionDef,
	},
	Reading: "The members of S are morphisms into the one open set U: a family whose members have " +
		"two targets has no tuple pairing them, while its representatives would still pair them. A " +
		"representative may live over ∅. The hypotheses on P are those of the points (P(V) = V), of the " +
		"charts whose domain lies in V and of the simplices whose image lies in V, each pushed by the " +
		"identity; no site_copresheaf is asked, P(V ∩ W) = P(V) ∩ P(W) making P monotone. The deletion " +
		"identity holds for every i: an i past p + 1 deletes the last member, as i = p + 1 does.",
	Build: family.Card(Statement{
		Binders:    "∀T:set(set(A)).",
		Hypotheses: []string{"is_topology(T)"},
		Conclusion: "(∀U:set(A). ∀S:set(morphism_triple(set(A), bool)). ∀p:num. " +
			"    «into»(U, S) ⇒ overlap_decomposition(open_site(T), S, p, «components»(S, p))) ∧ " +
			"decomposable_coverage(open_site(T), open_site_coverage(T)) ∧ " +
			"(∀U:set(A). " +
			"∀S:set(morphism_triple(set(A), bool)). " +
			"∀P:(set(A) → set(Z)). " +
			"∀a:(morphism_triple(set(A), bool) → Z → Z). " +
			"∀p:num. " +
			"    «into»(U, S) ∧ " +
			"    (∀f:morphism_triple(set(A), bool). ∀z:Z. " +
			"        f ∈ open_site(T).morphisms ∧ z ∈ P(f.source) ⇒ a(f, z) = z) ∧ " +
			"    (∀V W:set(A). V ∈ T ∧ W ∈ T ⇒ P(V ∩ W) = P(V) ∩ P(W)) ⇒ " +
			"    overlap_fibre_decomposition(open_site(T), P, a, S, p, «components»(S, p))) ∧ " +
			"(∀p i:num. ∀f:(num → morphism_triple(set(A), bool)). " +
			"    overlap_delete(open_overlap_tuple(p + 1, f), i) = " +
			"    overlap_pull(open_site(T), " +
			"        open_overlap_tuple(p, λj:num. f(COND(j < i, j, j + 1))), " +
			"        «incl»(⋂{f(j).source:set(A) | j:num | j ≤ p + 1}, " +
			"            ⋂{f(COND(j < i, j, j + 1)).source:set(A) | j:num | j ≤ p})))",
		Abbrev: Abbrev{
			{Name: "into", Text: "λU:set(A). " +
				"λS:set(morphism_triple(set(A), bool)). " +
				"∀f:morphism_triple(set(A), bool). " +
				"    f ∈ S ⇒ f ∈ open_site(T).morphisms ∧ f.target = U"},
			{Name: "components", Text: "λS:set(morphism_triple(set(A), bool)). λp:num. " +
				"    {open_overlap_tuple(p, f) | " +
				"        f:(num → morphism_triple(set(A), bool)) | " +
				"        ∀j:num. j ≤ p ⇒ f(j) ∈ S}"},
		},
	},
		"A tuple t of degree p over W has members f(0), …, f(p) and morphisms W → "+
			"f(j).source, so W lies in their intersection, which is open; t is the representative "+
			"open_overlap_tuple(p, f) pulled back by the inclusion of W, and the representative "+
			"and the inclusion are unique, the representative reading only f(0), …, f(p) and the "+
			"site being thin (OverlapDecompositionCriterion). For P: lifts z over the members "+
			"with one image are one z, lying in the intersection's P by induction on p, and the "+
			"identity push carries it to itself. The deletion is a computation: both sides pair "+
			"the kept members with the inclusion of the larger intersection, the site's composite "+
			"of two inclusions being the inclusion of the first source in the last target."),
})}

var LocallyConstantSheaf = locallyConstantSheafThm{family.Add(registry.ProofEntry{
	Name: "LocallyConstantSheaf",
	Key:  "prop_ab69787767a8c97",
	Deps: []registry.EntryLike{
		OpenSiteCoverage,
		OpenCoverOverlapComponents,
		LocallyConstantSheafDef,
		pointed_presheaf.CopresheafFunctionPresheaf,
		pointed_presheaf.PointedFunctionsSeparated,
		pointed_presheaf.PointedFunctionsGlue,
		site.SheafOfSubmodules,
		connected.ConnectedClopen,
	},
	Reading: "«restrict» is the table's, at this N: zero off the smaller set. Over a " +
		"disconnected U the sections may take a different constant on each component, so the " +
		"constant presheaf is not a sheaf and this is. Nonemptiness is what makes the constants " +
		"inject, and connectedness what makes them onto; over ∅ the one section is the zero function.",
	Build: family.Card(Statement{
		Binders: "∀R:ring_ops(B). ∀T:set(set(A)). ∀N:module_ops(B, D).",
		Hypotheses: []string{
			"is_topology(T)",
			"comm_ring_on(R)",
			"module_on(R, N)",
		},
		Conclusion: "module_site_sheaf(R, " +
			"    open_site(T), " +
			"    open_site_coverage(T), " +
			"    locally_constant_sheaf(T, N), " +
			"    «restrict») ∧ " +
			"locally_constant_sheaf(T, N, ∅).carrier = {λx:A. N.zero} ∧ " +
			"(∀U:set(A). " +
			"    U ∈ T ∧ ¬(U = ∅) ∧ connected_in(T, U) ⇒ " +
			"    module_isomorphism(R, " +
			"        N, " +
			"        locally_constant_sheaf(T, N, U), " +
			"        λc:D. λx:A. COND(x ∈ U, c, N.zero)))",
	},
		"The N-valued functions on the points, zero off U, are the functions on the copresheaf "+
			"P(U) = U pushed by the identity, and «restrict» is its pull-back: a presheaf of "+
			"modules (CopresheafFunctionPresheaf), separated and glued over the representatives of "+
			"OpenCoverOverlapComponents (PointedFunctionsSeparated, PointedFunctionsGlue). Local "+
			"constancy is a submodule condition read on a cover, so SheafOfSubmodules gives the "+
			"sheaf. Over a connected open U the set where a section takes its value at a point is "+
			"open and closed in U (ConnectedClopen), so the section is that constant."),
})}

var FineSheafAcyclic = fineSheafAcyclicThm{family.Add(registry.ProofEntry{
	Name: "FineSheafAcyclic",
	Key:  "prop_36c759b90f0bc2f",
	Deps: []registry.EntryLike{
		OpenSiteConservativePoints,
		OpenCoverOverlapComponents,
		OpenPartitionOperatorsDef,
		cech_complex.CechDifferentialAlternating,
		cochain_complex.FirstCodegeneracyAcyclic,
		sheaf_cech_comparison.CechAcyclicIsAcyclic,
		sheaf_cohomology.SheafAcyclicDef,
	},
	Reading: "Only the sheaf's linear structure and its restrictions are read: no action of " +
		"functions, so the forms and the cochains of either singular kind are covered alike. The " +
		"sum over the members is infinite in general; it is finite near each point, and the sheaf " +
		"condition glues the local sums. The second clause asks operators on every covering family " +
		"of every open set, ∅ included, where a sheaf's one section makes the operators exist.",
	Build: family.Card(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀T:set(set(A)). " +
			"∀F:(set(A) → module_ops(B, D)). " +
			"∀res:(morphism_triple(set(A), bool) → D → D).",
		Hypotheses: []string{
			"is_topology(T)",
			"module_site_sheaf(R, open_site(T), open_site_coverage(T), F, res)",
		},
		Conclusion: "(∀U:set(A). " +
			"∀S:set(morphism_triple(set(A), bool)). " +
			"∀e:(morphism_triple(set(A), bool) → set(A) → D → D). " +
			"∀n:num. " +
			"    U ∈ T ∧ " +
			"    S ∈ open_site_coverage(T, U) ∧ " +
			"    open_partition_operators(R, T, F, res, U, S, e) ∧ " +
			"    0 < n ⇒ " +
			"    cocycles(«cech»(S), n) = coboundaries(«cech»(S), n)) ∧ " +
			"((∀U:set(A). ∀S:set(morphism_triple(set(A), bool)). " +
			"        U ∈ T ∧ S ∈ open_site_coverage(T, U) ⇒ " +
			"        (∃e:(morphism_triple(set(A), bool) → set(A) → D → D). " +
			"            open_partition_operators(R, T, F, res, U, S, e))) ⇒ " +
			"    sheaf_acyclic(R, open_site(T), ⋃T, open_site_lifts, «push», F, res))",
		Abbrev: Abbrev{
			{Name: "cech", Text: "λS:set(morphism_triple(set(A), bool)). " +
				"    site_cech_complex(R, open_site(T), F, res, S)"},
		},
	},
		"A cochain is read at the representatives of OpenCoverOverlapComponents. Contract it by h(c) "+
			"on the tuple of f(0), …, f(p−1) = the sum over the members g of S of e(g, W, c on the tuple "+
			"g, f(0), …, f(p−1)), W the intersection: near each point a finite sum, glued by the sheaf "+
			"condition. Inserting a first member and removing it is the identity, which is the partition "+
			"sum; removing a later entry commutes with h, which is e's naturality; so "+
			"FirstCodegeneracyAcyclic, with the alternating sum of CechDifferentialAlternating, kills the "+
			"positive Čech cohomology on S. With operators on every covering family the sheaf is Čech "+
			"acyclic for the coverage, and CechAcyclicIsAcyclic, over the decomposable coverage and the "+
			"conservative points of the site, makes its Godement cohomology vanish in positive degrees."),
})}
