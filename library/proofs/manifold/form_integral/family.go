package form_integral

import (
	_ "embed"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/manifold/differential_form"
	"github.com/euc-ai/xugo/library/proofs/real/real_ring"
	"github.com/euc-ai/xugo/library/registry"
)

//go:embed form_integral.cnf.pb
var familyCNF []byte

var family = registry.NewFamily("manifold/form_integral", familyCNF).
	WithInstance(comm_ring.CommRing, real_ring.CommRing).
	WithCoerceDomain(RealDomain).
	WithOuterAbbrev(differential_form.ChapterAbbrev).
	WithAbbrev(Abbrev{
		{Name: "product coordinates", Text: "λM:manifold_ops(A). " +
			"λN:manifold_ops(B). " +
			"λy:(num → real). " +
			"λz:(num → real). " +
			"λi:num. " +
			"    COND(i < M.dim, y(i), COND(i < M.dim + N.dim, z(i - M.dim), &0))"},
		{Name: "fiber frame", Text: "λM:manifold_ops(A). " +
			"λN:manifold_ops(B). " +
			"λk:num. " +
			"λP:(num → num → real). " +
			"λQ:(num → num → real). " +
			"λi:num. " +
			"λj:num. " +
			"    COND(i < M.dim + N.dim ∧ j < k + N.dim, " +
			"        COND(j < k, COND(i < M.dim, P(i, j), &0), COND(i < M.dim, &0, Q(i - M.dim, j - k))), " +
			"        &0)"},
		{Name: "positive atlas", Text: "λM:manifold_ops(A). " +
			"    {c:prod(set(A), A → num → real) | positive_manifold_chart(M, c)}"},
		{Name: "positive domains", Text: "λM:manifold_ops(A). " +
			"    {U:set(A) | ∃e:prod(set(A), A → num → real). positive_manifold_chart(M, e) ∧ U = fst(e)}"},
		{Name: "reflection", Text: "λy:(num → real). λi:num. COND(i = 0, -y(i), y(i))"},
		{Name: "reflected chart", Text: "λc:prod(set(A), A → num → real). (fst(c), «reflection» ∘ snd(c))"},
	})
