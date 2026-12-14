package thom_form

import (
	_ "embed"
	. "github.com/euc-ai/xugo/library/authoring"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/module/hom_module"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	_ "github.com/euc-ai/xugo/library/proofs/manifold/de_rham_betti"
	_ "github.com/euc-ai/xugo/library/proofs/manifold/de_rham_kunneth"
	_ "github.com/euc-ai/xugo/library/proofs/manifold/manifold_diagonal"
	_ "github.com/euc-ai/xugo/library/proofs/manifold/manifold_embedding"
	_ "github.com/euc-ai/xugo/library/proofs/manifold/riemannian"
	"github.com/euc-ai/xugo/library/proofs/real/real_ring"
	_ "github.com/euc-ai/xugo/library/proofs/vector/angular_form"
	_ "github.com/euc-ai/xugo/library/proofs/vector/vec_form"
	_ "github.com/euc-ai/xugo/library/proofs/vector/vec_integral"
	"github.com/euc-ai/xugo/library/registry"
)

//go:embed thom_form.cnf.pb
var familyCNF []byte

var family = registry.NewFamily("manifold/thom_form", familyCNF).
	WithInstance(comm_ring.CommRing, real_ring.CommRing).
	WithCoerceDomain(RealDomain).
	WithAbbrev(Abbrev{
		{Name: "punctured manifold",
			Text: "open_submanifold(tangent_manifold(M), tangent_punctured(M))"},
		{Name: "inner disk",
			Text: "λg:(prod(set(A), A → num → real) → (num → real) → num → num → real). λa:real. " +
				"    {p:prod(A, prod(set(A), A → num → real) → num → real) | " +
				"        p ∈ tangent_bundle(M) ∧ riemannian_pairing(M, g, fst(p), snd(p), snd(p)) < a}"},
		{Name: "first coordinates",
			Text: "λz:(num → real). λi:num. COND(i < M.dim, z(i), &0)"},
		{Name: "fiber coordinates",
			Text: "λz:(num → real). λi:num. COND(i < M.dim, z(M.dim + i), &0)"},
	})
