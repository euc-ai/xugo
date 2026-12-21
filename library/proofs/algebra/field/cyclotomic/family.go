// family.go — the cyclotomic family manifest: the registry handle every member
// registers into, and the family's one shared recorded CNF cache.
//
//	XUGO_RECORD_FAMILY=cyclotomic.<Member> go test -count=1 -v -run '^TestRecordFamily$' ./library/integrity/gates/
//	XUGO_FAMILY_GC=algebra/field/cyclotomic go test -count=1 -v -run '^TestRecordFamily$' ./library/integrity/gates/

package cyclotomic

import (
	_ "embed"

	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/registry"
)

//go:embed cyclotomic.cnf.pb
var familyCNF []byte

var family = registry.NewFamily("algebra/field/cyclotomic", familyCNF).WithAbbrev(Abbrev{
	{Name: "xⁿ−1", Text: "basis_vector(n) - basis_vector(0)"},
	{Name: "primitive", Text: "{z:A | z ∈ L.carrier ∧ group_element_order(field_units(L), z) = n}"},
})
