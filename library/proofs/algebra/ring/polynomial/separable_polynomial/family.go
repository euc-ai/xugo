// family.go — the separable_polynomial family manifest: the registry handle
// every member registers into, and the family's ONE shared recorded CNF
// cache.
//
//	XUGO_RECORD_FAMILY=separable_polynomial.<Name> go test -count=1 -v -run '^TestRecordFamily$' ./library/integrity/gates/
//	XUGO_FAMILY_GC=algebra/ring/polynomial/separable_polynomial go test -count=1 -v -run '^TestRecordFamily$' ./library/integrity/gates/

package separable_polynomial

import (
	_ "embed"

	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial_division"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial_roots"
	"github.com/euc-ai/xugo/library/registry"
)

//go:embed separable_polynomial.cnf.pb
var familyCNF []byte

// family is the family handle. The recorder derives
// separable_polynomial/separable_polynomial.cnf.pb from the name's basename,
// and the registered entry prefix is `separable_polynomial.<Member>`.
var family = registry.NewFamily(
	"algebra/ring/polynomial/separable_polynomial", familyCNF).WithOuterAbbrev(
	polynomial_division.ChapterAbbrev, polynomial_roots.ChapterAbbrev).WithAbbrev(Abbrev{
	{Name: "xⁿ−1", Text: "basis_vector(n) - basis_vector(0)"},
})
