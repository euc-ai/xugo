package manifold_diagonal

import (
	_ "embed"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	_ "github.com/euc-ai/xugo/library/proofs/manifold/de_rham"
	_ "github.com/euc-ai/xugo/library/proofs/manifold/form_integral"
	"github.com/euc-ai/xugo/library/proofs/manifold/tangent"
	"github.com/euc-ai/xugo/library/proofs/real/real_ring"
	"github.com/euc-ai/xugo/library/registry"
)

//go:embed manifold_diagonal.cnf.pb
var familyCNF []byte

// family reads the tangent chapter's table and adds the notation of a
// diagonal neighbourhood: the embedded tangent disk submanifold, the open
// target submanifold in the product, and the diagonal slice.
var family = registry.NewFamily("manifold/manifold_diagonal", familyCNF).
	WithInstance(comm_ring.CommRing, real_ring.CommRing).
	WithCoerceDomain(RealDomain).
	WithOuterAbbrev(tangent.ChapterAbbrev).
	WithAbbrev(Abbrev{
		{Name: "diagonal slice", Text: "λM:manifold_ops(A). λa:A. λQ:set(prod(A, A)). " +
			"    {b:A | b ∈ ⋃M.topology ∧ (a, b) ∈ Q}"},
		{Name: "disk manifold", Text: "λM:manifold_ops(A). λN:num. λi:(A → num → real). λa:real. " +
			"    open_submanifold(tangent_manifold(M), embedded_tangent_disk(M, N, i, a))"},
		{Name: "diagonal target manifold", Text: "λM:manifold_ops(A). λQ:set(prod(A, A)). " +
			"    open_submanifold(product_manifold(M, M), Q)"},
	})
