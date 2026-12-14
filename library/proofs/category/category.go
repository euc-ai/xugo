// Package category is the aggregator for category theory: a category
// as a record of two carrier sets with its source, target, identity
// and composition, the functors between categories, and the
// construction of a category from its hom data, by which every category
// the corpus builds is assembled with its laws proved once — the
// subsets of a type, a preorder. Above them: the Yoneda lemma with
// presheaves valued in the sets of any type. The simplex category, the
// nerve, the quasi-categories and the homotopy category are
// simplicial/'s.
//
// site/ holds the sites: a coverage on a category that need not have
// fibre products, presheaves and sheaves of modules on it, its points
// and stalks; Čech cohomology by the common refinements of the members
// of a cover, with the first cohomology of a sheaf as a colimit over
// the covers and its six-term sequence; and the cohomology of a sheaf
// by the Godement resolution along a conservative family of points.
package category

import (
	_ "github.com/euc-ai/xugo/library/proofs/category/category"
	_ "github.com/euc-ai/xugo/library/proofs/category/preorder_category"
	_ "github.com/euc-ai/xugo/library/proofs/category/set_category"
	_ "github.com/euc-ai/xugo/library/proofs/category/site/acyclic_resolution"
	_ "github.com/euc-ai/xugo/library/proofs/category/site/cech/cech_complex"
	_ "github.com/euc-ai/xugo/library/proofs/category/site/cech/cech_pullback"
	_ "github.com/euc-ai/xugo/library/proofs/category/site/cech/cech_refinement"
	_ "github.com/euc-ai/xugo/library/proofs/category/site/cech/cech_transport"
	_ "github.com/euc-ai/xugo/library/proofs/category/site/cech/first_cech"
	_ "github.com/euc-ai/xugo/library/proofs/category/site/cech/first_cech_sequence"
	_ "github.com/euc-ai/xugo/library/proofs/category/site/cech/pointed_presheaf"
	_ "github.com/euc-ai/xugo/library/proofs/category/site/godement/godement_acyclic"
	_ "github.com/euc-ai/xugo/library/proofs/category/site/godement/godement_coefficients"
	_ "github.com/euc-ai/xugo/library/proofs/category/site/godement/godement_complex"
	_ "github.com/euc-ai/xugo/library/proofs/category/site/godement/godement_germ_families"
	_ "github.com/euc-ai/xugo/library/proofs/category/site/godement/godement_terms"
	_ "github.com/euc-ai/xugo/library/proofs/category/site/godement/godement_tree_transport"
	_ "github.com/euc-ai/xugo/library/proofs/category/site/godement/godement_trees"
	_ "github.com/euc-ai/xugo/library/proofs/category/site/open_site"
	_ "github.com/euc-ai/xugo/library/proofs/category/site/sheaf_cech_comparison"
	_ "github.com/euc-ai/xugo/library/proofs/category/site/sheaf_cohomology"
	_ "github.com/euc-ai/xugo/library/proofs/category/site/sheaf_cohomology_transport"
	_ "github.com/euc-ai/xugo/library/proofs/category/site/site"
	_ "github.com/euc-ai/xugo/library/proofs/category/site/site_isomorphism"
	_ "github.com/euc-ai/xugo/library/proofs/category/site/site_kummer_cohomology"
	_ "github.com/euc-ai/xugo/library/proofs/category/site/site_points"
	_ "github.com/euc-ai/xugo/library/proofs/category/yoneda"
)
