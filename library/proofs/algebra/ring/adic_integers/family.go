// family.go — the adic_integers family manifest: the registry handle
// every member registers into, and the family's ONE shared recorded CNF
// cache.
//
//	XUGO_RECORD_FAMILY=adic_integers.<Name> go test -count=1 -v -run '^TestRecordFamily$' ./library/integrity/gates/
//	XUGO_FAMILY_GC=algebra/ring/adic_integers go test -count=1 -v -run '^TestRecordFamily$' ./library/integrity/gates/

package adic_integers

import (
	_ "embed"

	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/registry"
)

//go:embed adic_integers.cnf.pb
var familyCNF []byte

// family is the family handle. The recorder derives
// adic_integers/adic_integers.cnf.pb from the name's basename, and the
// registered entry prefix is `adic_integers.<Member>`.
var family = registry.NewFamily("algebra/ring/adic_integers", familyCNF).WithAbbrev(Abbrev{
	{Name: "power", Text: "λl:num. λv:num. int_pow(int_of_num(l),v)"},
	{Name: "shift", Text: "λl:num. λv:num. λa:(num → int). λk:num. div(a(v+k),«power»(l,v))"},
	{Name: "generator", Text: "λl:num. λv:num. integer_map(adic_integer_ring(l),«power»(l,v))"},
	{Name: "inverseAt", Text: "λl:num. λa:(num → int). λk:num. λv:int. " +
		"    0 ≤ v ∧ v < «power»(l,k) ∧ rem(a(k)*v,«power»(l,k)) = rem(1,«power»(l,k))"},
})
