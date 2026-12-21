// family.go — the pointed_presheaf family manifest: the registry handle every
// member registers into, and the family's ONE shared recorded CNF cache.
//
//	XUGO_RECORD_FAMILY=pointed_presheaf.<Name> go test -count=1 -v -run '^TestRecordFamily$' ./library/integrity/gates/
//	XUGO_FAMILY_GC=category/site/cech/pointed_presheaf go test -count=1 -v -run '^TestRecordFamily$' ./library/integrity/gates/

package pointed_presheaf

import (
	_ "embed"

	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/registry"
)

//go:embed pointed_presheaf.cnf.pb
var familyCNF []byte

// family is the family handle. The recorder derives
// pointed_presheaf/pointed_presheaf.cnf.pb from the name's basename, and the
// registered entry prefix is `pointed_presheaf.<Member>`.
var family = registry.NewFamily("category/site/cech/pointed_presheaf", familyCNF).WithAbbrev(Abbrev{
	{Name: "pullback", Text: "copresheaf_pullback(C, P, a, N)"},
	{Name: "products", Text: "λW:A. indexed_product_module(P(W), N)"},
	{Name: "support", Text: "λW:A. λv:(Z → D). {z:Z | z ∈ P(W) ∧ v(z) ≠ N(z).zero}"},
	{Name: "finite sections", Text: "λW:A. " +
		"    {v:Z → D | v ∈ «products»(W).carrier ∧ finite(«support»(W, v))}"},
	{Name: "finite products", Text: "λW:A. restrict_module(«products»(W), «finite sections»(W))"},
	{Name: "common image", Text: "λy:(num → prod(M, Z)). a(fst(y(0)), snd(y(0)))"},
})
