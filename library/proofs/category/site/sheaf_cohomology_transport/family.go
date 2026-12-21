// family.go — the sheaf_cohomology_transport family manifest: the registry handle every member
// registers into, the chapter's table of the terms its statements share, and the family's ONE
// shared recorded CNF cache.
//
//	XUGO_RECORD_FAMILY=sheaf_cohomology_transport.<Name> go test -count=1 -v -run '^TestRecordFamily$' ./library/integrity/gates/
//	XUGO_FAMILY_GC=category/site/sheaf_cohomology_transport go test -count=1 -v -run '^TestRecordFamily$' ./library/integrity/gates/

package sheaf_cohomology_transport

import (
	_ "embed"

	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/category/site/godement/godement_tree_transport"
	"github.com/euc-ai/xugo/library/registry"
)

//go:embed sheaf_cohomology_transport.cnf.pb
var familyCNF []byte

// family is the family handle. The recorder derives
// sheaf_cohomology_transport/sheaf_cohomology_transport.cnf.pb from the name's basename, and the
// registered entry prefix is `sheaf_cohomology_transport.<Member>`. The chapter reads
// godement_tree_transport's table under its own. The table names the hypothesis that each index of
// the transported family X' names a point of its site, the inverse components of a natural
// isomorphism η, and the transport of cochains and of classes.
var family = registry.NewFamily(
	"category/site/sheaf_cohomology_transport", familyCNF).WithOuterAbbrev(
	godement_tree_transport.ChapterAbbrev).WithAbbrev(Abbrev{
	{Name: "targetSitePoints", Text: "∀i:I. i ∈ X' ⇒ site_point(C', J', P'(i), a'(i))"},
	{Name: "inverseComponent", Text: "λW:A. category_inverse(C, η(W))"},
	// The transport of a class of degree n over W is the cochain transport at
	// the family constantly equal to the class.
	{Name: "cochainTransport", Text: "godement_complex_transport(R, " +
		"    C', " +
		"    X', " +
		"    P', " +
		"    a', " +
		"    F', " +
		"    res', " +
		"    X, " +
		"    P, " +
		"    Θ, " +
		"    θ, " +
		"    β, " +
		"    μ)"},
	{Name: "classTransport", Text: "λn:num. " +
		"λW:A. " +
		"λs:set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))). " +
		"    «cochainTransport»(W, λm:num. s, n)"},
})
