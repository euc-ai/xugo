// family.go — the free_complex_duality family manifest: the registry
// handle every member registers into, and the family's ONE shared
// recorded CNF cache.
//
//	XUGO_RECORD_FAMILY=free_complex_duality.<Name> go test -count=1 -v -run '^TestRecordFamily$' ./library/integrity/gates/
//	XUGO_FAMILY_GC=algebra/module/free_complex_duality go test -count=1 -v -run '^TestRecordFamily$' ./library/integrity/gates/

package free_complex_duality

import (
	_ "embed"

	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/registry"
)

//go:embed free_complex_duality.cnf.pb
var familyCNF []byte

// family is the family handle. The recorder derives
// free_complex_duality/free_complex_duality.cnf.pb from the name's
// basename, and the registered entry prefix is
// `free_complex_duality.<Member>`.
//
// The chapter's table names a map read in coordinates: «in coordinates»(ε,
// φ, ρ) is a ↦ ρ(φ(ε(a))), the map φ between the expansion ε of the source
// generators and the coordinates ρ of the target; «boundary in
// coordinates»(P, e, r, n) is the boundary out of degree n + 1 so read,
// a ↦ r(n)(P.d(n + 1)(e(n + 1)(a))). «pairing»(n, c, x) is ⟨c, x⟩, the
// pairing of an N-valued cochain c of degree n of the dual with an n-chain
// x: the linear extension of c from the generators, read at the
// coordinates r(n)(x). It is written over the names R, N and r that every
// statement of the dual binds, the ring, the coefficient module and the
// coordinates.
var family = registry.NewFamily("algebra/module/free_complex_duality", familyCNF).WithAbbrev(Abbrev{
	{Name: "in coordinates", Text: "λε:((I → A) → B). λφ:(B → D). λρ:(D → E → A). λa:(I → A). " +
		"    ρ(φ(ε(a)))"},
	{
		Name: "boundary in coordinates",
		Text: "λP:complex_ops(A, B). λε:(num → (I → A) → B). λρ:(num → B → I → A). λn:num. " +
			"    «in coordinates»(ε(n + 1), P.d(n + 1), ρ(n))",
	},
	{Name: "pairing", Text: "λn:num. λc:(I → C). λx:B. " +
		"    free_lift(R.zero, N.add, N.zero, N.smul, c, r(n)(x))"},
})
