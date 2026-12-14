package de_rham_kunneth

import (
	_ "embed"

	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/manifold/de_rham_cover"
	"github.com/euc-ai/xugo/library/proofs/real/real_ring"
	"github.com/euc-ai/xugo/library/registry"
)

//go:embed de_rham_kunneth.cnf.pb
var familyCNF []byte

// family reads the cover chapter's table and adds the cover of a
// product by cylinders over a two-open cover and the comparison
// statement an induction over finite good covers carries.
var family = registry.NewFamily("manifold/de_rham_kunneth", familyCNF).
	WithInstance(comm_ring.CommRing, real_ring.CommRing).
	WithCoerceDomain(RealDomain).
	WithOuterAbbrev(de_rham_cover.ChapterAbbrev).
	WithAbbrev(Abbrev{
		{Name: "product intersection", Text: "open_submanifold(product_manifold(M, N), " +
			"    set_cross(U, ⋃N.topology) ∩ set_cross(V, ⋃N.topology))"},
		{Name: "product cover exact", Text: "short_exact_cochain_complexes(real_ring, " +
			"    de_rham_complex(product_manifold(M, N)), " +
			"    de_rham_cover_complex(product_manifold(M, N), " +
			"        set_cross(U, ⋃N.topology), " +
			"        set_cross(V, ⋃N.topology)), " +
			"    de_rham_complex(«product intersection»), " +
			"    (λj:num. " +
			"        de_rham_cover_restriction(product_manifold(M, N), " +
			"            set_cross(U, ⋃N.topology), " +
			"            set_cross(V, ⋃N.topology))), " +
			"    (λj:num. " +
			"        de_rham_cover_difference(product_manifold(M, N), " +
			"            set_cross(U, ⋃N.topology), " +
			"            set_cross(V, ⋃N.topology))))"},
		{Name: "open comparison", Text: "λO:set(A). λj:num. " +
			"    module_isomorphism(real_ring, " +
			"        de_rham_kunneth_module(open_submanifold(M, O), j, E), " +
			"        de_rham_cohomology_module(product_manifold(open_submanifold(M, O), N), j), " +
			"        de_rham_kunneth_map(open_submanifold(M, O), N, j, E))"},
	})
