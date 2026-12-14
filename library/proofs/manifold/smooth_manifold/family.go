package smooth_manifold

import (
	_ "embed"

	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/real/real_ring"
	"github.com/euc-ai/xugo/library/registry"
)

//go:embed smooth_manifold.cnf.pb
var familyCNF []byte

var family = registry.NewFamily("manifold/smooth_manifold", familyCNF).
	WithInstance(comm_ring.CommRing, real_ring.CommRing).
	WithCoerceDomain(RealDomain).
	WithAbbrev(Abbrev{
		{Name: "chart image", Text: "λc:prod(set(A), A → num → real). image(snd(c), fst(c))"},
		{Name: "chart inverse", Text: "λc:prod(set(A), A → num → real). inverse_on(fst(c), snd(c))"},
		{Name: "bump", Text: "λf:(A → real). " +
			"    smooth_manifold_function(M, f) ∧ " +
			"    compact_in(M.topology, function_support(M.topology, &0, f)) ∧ " +
			"    (∃U:set(A). U ∈ C ∧ function_support(M.topology, &0, f) ⊆ U) ∧ " +
			"    (∀x:A. &0 ≤ f(x) ∧ f(x) ≤ &1)"},
		{Name: "product chart", Text: "λM:manifold_ops(A). " +
			"λN:manifold_ops(B). " +
			"λc:prod(set(A), A → num → real). " +
			"λd:prod(set(B), B → num → real). " +
			"    (set_cross(fst(c), fst(d)), " +
			"        λp:prod(A, B). λi:num. " +
			"            COND(i < M.dim, " +
			"                snd(c)(fst(p), i), " +
			"                COND(i < M.dim + N.dim, snd(d)(snd(p), i - M.dim), &0)))"},
		{Name: "overlap", Text: "λc:prod(set(A), A → num → real). λd:prod(set(A), A → num → real). " +
			"    image(snd(c), fst(c) ∩ fst(d))"},
		{Name: "chart cut", Text: "λc:prod(set(A), A → num → real). λV:set(A). (fst(c) ∩ V, snd(c))"},
		{Name: "transition", Text: "λc:prod(set(A), A → num → real). λd:prod(set(A), A → num → real). " +
			"    snd(d) ∘ «chart inverse»(c)"},
		{Name: "compatible atlas", Text: "λM:manifold_ops(A). " +
			"    {c:prod(set(A), A → num → real) | compatible_chart(M, c)}"},
		{Name: "chartPreimage", Text: "λc:prod(set(A), A → num → real). λf:(A → B). λE:set(B). " +
			"    {x:A | x ∈ fst(c) ∧ f(x) ∈ E}"},
		{Name: "map domain", Text: "λc:prod(set(A), A → num → real). " +
			"λd:prod(set(B), B → num → real). " +
			"λf:(A → B). " +
			"    image(snd(c), «chartPreimage»(c, f, fst(d)))"},
		{Name: "coordinate map", Text: "λc:prod(set(A), A → num → real). " +
			"λd:prod(set(B), B → num → real). " +
			"λf:(A → B). " +
			"    snd(d) ∘ f ∘ «chart inverse»(c)"},
	})

// ChapterAbbrev supplies the chart overlap and coordinate-map notation
// to chapters whose objects are families over compatible charts.
var ChapterAbbrev = family.ChapterAbbrev()
