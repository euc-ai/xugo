// family.go — the tensor_coordinates family manifest: the registry handle every
// member registers into, and the family's ONE shared recorded CNF cache.
//
//	XUGO_RECORD_FAMILY=tensor_coordinates.<Name> go test -count=1 -v -run '^TestRecordFamily$' ./library/integrity/gates/
//	XUGO_FAMILY_GC=tensor/tensor_coordinates go test -count=1 -v -run '^TestRecordFamily$' ./library/integrity/gates/

package tensor_coordinates

import (
	_ "embed"

	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/registry"
)

//go:embed tensor_coordinates.cnf.pb
var familyCNF []byte

// family is the family handle. The recorder derives
// tensor_coordinates/tensor_coordinates.cnf.pb from the name's basename, and the registered entry
// prefix is `tensor_coordinates.<Member>`.
var family = registry.NewFamily("vector/tensor/tensor_coordinates", familyCNF).WithAbbrev(Abbrev{
	// The choices of one label of Λ(s) at each site s of K, λk. 0 elsewhere:
	// the basis of the coordinate arrays on K.
	{Name: "box", Text: "λΛ:(B → set(num → num)). λK:set(B). indexed_functions(K, λs:B. λk:num. 0, Λ)"},
	// The coordinate arrays on K: the free module on the choices over K.
	{Name: "coords", Text: "λΛ:(B → set(num → num)). λK:set(B). free_module_record(R, «box»(Λ, K))"},
	// The site tensor whose coefficients are the array w on K: the labels
	// Λ(s) at the sites of K, the one label λk. 0 elsewhere.
	{Name: "onSites", Text: "λΛ:(B → set(num → num)). λK:set(B). λw:((B → num → num) → A). " +
		"    site_tensor_of(λt:B. COND(t ∈ K, Λ(t), {λk:num. 0}), w)"},
	// The juxtaposition of an array u on S and an array v on J ∖ S: the
	// array on J whose entry at a choice is the product of the entries at
	// its two parts.
	{Name: "join", Text: "λΛ:(B → set(num → num)). " +
		"λu:((B → num → num) → A). " +
		"λv:((B → num → num) → A). " +
		"λy:(B → num → num). " +
		"    COND(y ∈ «box»(Λ, J), " +
		"        u(normalize_on(S, λk:num. 0, y)) * v(normalize_on(J ∖ S, λk:num. 0, y)), " +
		"        R.zero)"},
})
