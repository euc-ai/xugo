// family.go — the cech_pullback family manifest: the registry handle every
// member registers into, and the family's ONE shared recorded CNF cache.
//
//	XUGO_RECORD_FAMILY=cech_pullback.<Name> go test -count=1 -v -run '^TestRecordFamily$' ./library/integrity/gates/
//	XUGO_FAMILY_GC=category/site/cech/cech_pullback go test -count=1 -v -run '^TestRecordFamily$' ./library/integrity/gates/

package cech_pullback

import (
	_ "embed"

	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/category/site/cech/cech_refinement"
	"github.com/euc-ai/xugo/library/registry"
)

//go:embed cech_pullback.cnf.pb
var familyCNF []byte

// family is the family handle. The recorder derives
// cech_pullback/cech_pullback.cnf.pb from the name's basename, and the
// registered entry prefix is `cech_pullback.<Member>`.
//
// The chapter reads cech_refinement's table under its own.
var family = registry.NewFamily("category/site/cech/cech_pullback", familyCNF).WithOuterAbbrev(
	cech_refinement.ChapterAbbrev).WithAbbrev(Abbrev{
	{Name: "pulled presheaf", Text: "λU:A. G(Θ.obj(U))"},
	{Name: "pulled restriction", Text: "λf:M. res(Θ.map(f))"},
	{Name: "image cech", Text: "site_cech_complex(R, D, G, res, image(Θ.map, S))"},
	{Name: "pulled cech", Text: "site_cech_complex(R, C, «pulled presheaf», «pulled restriction», S)"},
	{Name: "pulled terms", Text: "λn:num. " +
		"    site_cech_terms(C, «pulled presheaf», «pulled restriction», S, n)"},
	{Name: "cech pullback", Text: "site_cech_pullback(C, Θ, G, S)"},
	{Name: "image identity", Text: "λf:N. (f, D.identity(D.source(f)))"},
	// Θ lifts tuples over U: every tuple of the image of a family of
	// morphisms into U is the image of a tuple of the family, with any
	// members whose images are its members.
	{Name: "lifting", Text: "∀S':set(M). ∀q:num. ∀y:prod(num, num → prod(N, N)). ∀u:(num → M). " +
		"    (∀f:M. f ∈ S' ⇒ f ∈ C.morphisms ∧ C.target(f) = U) ∧ " +
		"    y ∈ overlap_tuples(D, image(Θ.map, S'), q) ∧ " +
		"    (∀j:num. j ≤ q ⇒ u(j) ∈ S' ∧ Θ.map(u(j)) = fst(snd(y, j))) ⇒ " +
		"    (∃d:prod(num, num → prod(M, M)). " +
		"        d ∈ overlap_tuples(C, S', q) ∧ " +
		"        overlap_image(Θ, d) = y ∧ " +
		"        (∀j:num. j ≤ q ⇒ fst(snd(d, j)) = u(j)))"},
})
