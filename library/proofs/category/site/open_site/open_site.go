// open_site.go — the open site read as its parts: its objects are the open
// sets, the source and target of a morphism are the ends of its triple, and
// a morphism is the inclusion of one open set in another; and the locally
// constant real functions as a sheaf of real modules on it.

package open_site

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/category/category"
	"github.com/euc-ai/xugo/library/proofs/category/preorder_category"
	"github.com/euc-ai/xugo/library/proofs/real/real_ring"
	"github.com/euc-ai/xugo/library/proofs/topology/topological_space"
	"github.com/euc-ai/xugo/library/registry"
)

// OpenSiteParts — the objects of the open site of T are the members of T;
// a morphism's source and target are the ends of its triple; and a triple
// is a morphism exactly when both its ends are open, the source lies in the
// target, and it is the inclusion of the one in the other. The site is the
// preorder of inclusion on T assembled from its hom sets, whose datum
// between two open sets is ⊤ when the first lies in the second, and a
// triple is determined by its ends and its datum.
var OpenSiteParts = openSitePartsThm{family.Add(registry.ProofEntry{
	Name: "OpenSiteParts",
	Key:  "prop_6ebc30c7dc787ac4",
	Build: family.Theorem("∀T:set(set(A)). "+
		"    open_site(T).objects = T ∧ "+
		"    (∀f:morphism_triple(set(A), bool). "+
		"        open_site(T).source(f) = f.source ∧ open_site(T).target(f) = f.target) ∧ "+
		"    (∀f:morphism_triple(set(A), bool). "+
		"        f ∈ open_site(T).morphisms ⇔ "+
		"        f.source ∈ T ∧ f.target ∈ T ∧ f.source ⊆ f.target ∧ f = «incl»(f.source, f.target))",
		func(a *Argument, T *Expr[Set[Set[A]]]) {
			a.Show(
				"the open site is the category the inclusion order assembles on T, read off its frame",
				Simp(
					Fwd(OpenSiteDef),
					Fwd(preorder_category.PreorderCategoryDef),
					Fwd(category.CategoryFromHomDef)),
				SplitConjAll(
					Case(
						"its objects are the open sets",
						Basic()),
					Case(
						"the source and the target of a morphism are the ends of its triple",
						Basic()),
					Case(
						"a morphism carries the datum ⊤ between open sets, the source inside "+
							"the target, and a triple is determined by its ends and its datum",
						BySets(category.MorphismTripleData.Ext))))
		}),
})}

// LocallyConstantRealSheaf — on the site of the open sets of a space the
// locally constant real functions are a sheaf of real modules: the real
// numbers are a module over themselves, and the locally constant functions
// with values in a module form a sheaf (LocallyConstantSheaf).
var LocallyConstantRealSheaf = locallyConstantRealSheafThm{family.Add(registry.ProofEntry{
	Name: "LocallyConstantRealSheaf",
	Key:  "prop_9bfa212645026f29",
	Build: family.Theorem(Statement{
		Binders:    "∀T:set(set(A)).",
		Hypotheses: []string{"is_topology(T)"},
		Conclusion: "module_site_sheaf(real_ring, " +
			"    open_site(T), " +
			"    open_site_coverage(T), " +
			"    «constants», " +
			"    «constantRestrict»)",
	}, func(a *Argument, T *Expr[Set[Set[A]]], topology topological_space.IsTopologyFact[on.T]) {
		a.Show(
			"the locally constant functions into the real numbers, a module over themselves",
			By(
				topology,
				real_ring.CommRingOn,
				module.RegularModuleOn.Read(real_ring.CommRingOn),
				LocallyConstantSheaf.At(
					a.TermAs[module_record.RingOps[Real]]("real_ring"),
					T,
					a.TermAs[module_record.ModuleOps[Real, Real]]("regular_module(real_ring)"))))
	}),
})}
