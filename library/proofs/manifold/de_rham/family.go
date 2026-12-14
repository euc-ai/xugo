package de_rham

import (
	_ "embed"
	. "github.com/euc-ai/xugo/library/authoring"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/module/chain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/manifold/differential_form"
	"github.com/euc-ai/xugo/library/proofs/real/real_ring"
	"github.com/euc-ai/xugo/library/registry"
)

//go:embed de_rham.cnf.pb
var familyCNF []byte

var family = registry.NewFamily("manifold/de_rham", familyCNF).
	WithInstance(comm_ring.CommRing, real_ring.CommRing).
	WithCoerceDomain(RealDomain).
	WithOuterAbbrev(differential_form.ChapterAbbrev).
	WithAbbrev(Abbrev{
		{Name: "time point", Text: "λt:real. λi:num. COND(i = 0, t, &0)"},
		{Name: "cylinder manifold", Text: "λM:manifold_ops(A). λJ:set(num → real). " +
			"    product_manifold(M, euclidean_open_manifold(1, J))"},
		{Name: "cylinder chart", Text: "λM:manifold_ops(A). " +
			"λJ:set(num → real). " +
			"λc:prod(set(A), A → num → real). " +
			"    (set_cross(fst(c), J), " +
			"        λp:prod(A, num → real). λi:num. " +
			"            COND(i < M.dim, snd(c)(fst(p), i), COND(i < M.dim + 1, snd(p)(i - M.dim), &0)))"},
		{Name: "endpoint", Text: "λt:real. λx:A. (x, «time point»(t))"},
		{Name: "euclidean cohomology", Text: "λn:num. λO:set(num → real). λq:num. " +
			"    de_rham_cohomology_module(euclidean_open_manifold(n, O), q)"},
		{Name: "convex section", Text: "λa:(num → real). λx:A. (a, x)"},
	})

// ChapterAbbrev supplies the cylinder, endpoint and Euclidean cohomology
// notation to the chapters cut from the de Rham complex.
var ChapterAbbrev = family.ChapterAbbrev()
