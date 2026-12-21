// family.go — the godement_tree_transport family manifest: the registry handle every member
// registers into, the chapter's table of the terms its statements share, and the family's ONE
// shared recorded CNF cache.
//
//	XUGO_RECORD_FAMILY=godement_tree_transport.<Name> go test -count=1 -v -run '^TestRecordFamily$' ./library/integrity/gates/
//	XUGO_FAMILY_GC=category/site/godement/godement_tree_transport go test -count=1 -v -run '^TestRecordFamily$' ./library/integrity/gates/

package godement_tree_transport

import (
	_ "embed"

	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/category/site/godement/godement_complex"
	"github.com/euc-ai/xugo/library/registry"
)

//go:embed godement_tree_transport.cnf.pb
var familyCNF []byte

// family is the family handle. The recorder derives
// godement_tree_transport/godement_tree_transport.cnf.pb from the name's basename, and the
// registered entry prefix is `godement_tree_transport.<Member>`. The chapter reads
// godement_complex's table under its own. The table names a lift appended to a chain, the images of
// a path and of a node of a tree along an isomorphism of sites with points, the transports of the
// site and of its points, and a transport of trees.
var family = registry.NewFamily(
	"category/site/godement/godement_tree_transport", familyCNF).WithOuterAbbrev(
	godement_complex.ChapterAbbrev).WithAbbrev(Abbrev{
	// A chain with one more entry q at its end, carrier's tuple_snoc on the
	// entries.
	{Name: "appendLift", Text: "λp:prod(num, num → prod(I, Z)). λq:prod(I, Z). " +
		"    (fst(p) + 1, tuple_snoc(fst(p), snd(p), q))"},
	// The transport of trees along an isomorphism of sites with points: a
	// path p through the objects o over U goes to the path of the images of
	// its entries, the entry at j by the component of μ at the object it
	// lifts to; a node goes to the image of its object, of its lift and of
	// its section; a tree τ' is a transport of τ when it takes the image of
	// each path of τ to the image of the node.
	{Name: "pathImage", Text: "λβ:(I → I). " +
		"λμ:(I → A → Z → Z). " +
		"λU:A. " +
		"λo:(prod(num, num → prod(I, Z)) → A). " +
		"λp:prod(num, num → prod(I, Z)). " +
		"    (fst(p), " +
		"        λj:num. " +
		"            COND(j < fst(p), " +
		"                (β(fst(snd(p, j))), " +
		"                    μ(fst(snd(p, j)), " +
		"                        COND(j = 0, U, o(godement_chain_prefix(p, j))), " +
		"                        snd(snd(p, j)))), " +
		"                junk))"},
	{Name: "nodeImage", Text: "λΘ:functor_ops(A, M, A, M). " +
		"λμ:(I → A → Z → Z). " +
		"λθ:(A → D → E). " +
		"λτ:(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))). " +
		"λp:prod(num, num → prod(I, Z)). " +
		"    (Θ.obj(fst(τ(p))), " +
		"        μ(fst(snd(p, fst(p) - 1)), fst(τ(p)), fst(snd(τ(p)))), " +
		"        θ(fst(τ(p)), snd(snd(τ(p)))))"},
	{Name: "siteTransport", Text: "site_transport(R, C, J, F, res, C', J', F', res', Θ, θ)"},
	{Name: "pointTransport", Text: "site_points_transport(C, X, P, a, X', P', a', Θ, β, μ)"},
	{Name: "treeTransport", Text: "λτ:(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))). " +
		"λτ':(prod(num, num → prod(I, Z)) → prod(A, prod(Z, E))). " +
		"∀c:prod(num, num → prod(I, Z)). " +
		"∀ℓ:num. " +
		"    0 < ℓ ∧ " +
		"    ℓ ≤ n + 1 ∧ " +
		"    c ∈ godement_paths(X, P, U, λw:prod(num, num → prod(I, Z)). fst(τ(w)), ℓ) ⇒ " +
		"    τ'(«pathImage»(β, μ, U, λw:prod(num, num → prod(I, Z)). fst(τ(w)), c)) = " +
		"    «nodeImage»(Θ, μ, θ, τ, c)"},
})

// ChapterAbbrev is the chapter's table as the chapters that read under
// it name it (registry.Family.WithOuterAbbrev).
var ChapterAbbrev = family.ChapterAbbrev()
