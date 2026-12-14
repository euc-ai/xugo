// family.go — the de_rham_sheaf family manifest: the registry handle every
// member registers into, the chapter's table of the terms its statements
// share, and the family's ONE shared recorded CNF cache.
//
//	XUGO_RECORD_FAMILY_CNF=de_rham_sheaf.<Name> go test -run TestRecordFamilyCNF ./library/integrity/gates/
//	XUGO_FAMILY_CNF_GC=manifold/de_rham_sheaf go test -run TestRecordFamilyCNF ./library/integrity/gates/

package de_rham_sheaf

import (
	_ "embed"

	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/category/site/open_site"
	"github.com/euc-ai/xugo/library/proofs/real/real_ring"
	"github.com/euc-ai/xugo/library/registry"
)

//go:embed de_rham_sheaf.cnf.pb
var familyCNF []byte

// family is the family handle. The chapter reads under the open site's
// table: the action of an inclusion on the points, and the sheaf of locally
// constant real functions with its restriction. Its own table names the
// sheaf cohomology of those functions, the restriction of forms along an
// inclusion (one map in every degree), and the augmentation that reads a
// function as a 0-form.
var family = registry.NewFamily("manifold/de_rham_sheaf", familyCNF).
	WithInstance(comm_ring.CommRing, real_ring.CommRing).
	WithCoerceDomain(RealDomain).
	WithOuterAbbrev(open_site.ChapterAbbrev).
	WithAbbrev(Abbrev{
		{Name: "realConstants", Text: "locally_constant_sheaf(M.topology, regular_module(real_ring))"},
		{Name: "sheafCohomology", Text: "λU:set(A). λk:num. " +
			"    sheaf_cohomology(real_ring, " +
			"        open_site(M.topology), " +
			"        ⋃M.topology, " +
			"        open_site_lifts, " +
			"        «push», " +
			"        «realConstants», " +
			"        «constantRestrict», " +
			"        U, " +
			"        k)"},
		{Name: "formRestrict", Text: "λq:num. λf:morphism_triple(set(A), bool). " +
			"    manifold_form_restrict(M, f.source)"},
		{Name: "functionForm", Text: "λU:set(A). λf:(A → real). " +
			"    manifold_function_form(open_submanifold(M, U), f)"},
		{Name: "zero", Text: "λx:(num → real). λP:(num → num → real). &0"},
		{Name: "zero family", Text: "λc:prod(set(A), A → num → real). «zero»"},
		{Name: "godement", Text: "λW:set(A). " +
			"    godement_complex(real_ring, " +
			"        open_site(M.topology), " +
			"        ⋃M.topology, " +
			"        open_site_lifts, " +
			"        «push», " +
			"        «realConstants», " +
			"        «constantRestrict», " +
			"        W)"},
		{Name: "cycles", Text: "λW:set(A). " +
			"    restrict_module(complex_module(de_rham_sheaf(M, W), 0), cocycles(de_rham_sheaf(M, W), 0))"},
		{Name: "cutOff", Text: "λV:set(A). " +
			"λW:set(A). " +
			"λω:(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real). " +
			"    manifold_form_extend_zero(open_submanifold(M, W), " +
			"        W ∩ V, " +
			"        manifold_form_weight(open_submanifold(M, W ∩ V), normalize_on(W ∩ V, &0, ψ), ω))"},
		{Name: "operators", Text: "λf:morphism_triple(set(A), bool). " +
			"λW:set(A). " +
			"λω:(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real). " +
			"    manifold_form_extend_zero(open_submanifold(M, W), " +
			"        W ∩ f.source, " +
			"        manifold_form_weight(open_submanifold(M, W ∩ f.source), " +
			"            normalize_on(W ∩ f.source, &0, φ(f.source)), " +
			"            ω))"},
	})

// ChapterAbbrev is the chapter's table, for the families that state over the de Rham sheaf.
var ChapterAbbrev = family.ChapterAbbrev()
