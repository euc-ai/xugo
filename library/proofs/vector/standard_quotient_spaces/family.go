// family.go — the standard_quotient_spaces family manifest: the registry
// handle every member registers into, and the family's ONE shared
// recorded CNF cache. Proof files carry entry vars; they never call
// InstallCNFCache — the replay harness installs familyCNF env-side
// before every member's Build.
//
// pb maintenance (recipes in gates/record_family_test.go's header):
//
//	XUGO_RECORD_FAMILY=standard_quotient_spaces.<Member> go test -count=1 -v -run '^TestRecordFamily$' ./library/integrity/gates/
//	XUGO_FAMILY_GC=vector/standard_quotient_spaces go test -count=1 -v -run '^TestRecordFamily$' ./library/integrity/gates/
//
// The two envs take DIFFERENT forms: XUGO_RECORD_FAMILY takes the registered
// member name, which carries the family's BASE name; XUGO_FAMILY_GC takes the
// family's FULL domain path.

package standard_quotient_spaces

import (
	_ "embed"

	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/real/real_ring"
	"github.com/euc-ai/xugo/library/registry"
)

//go:embed standard_quotient_spaces.cnf.pb
var familyCNF []byte

// family is the family handle, bound to the real ring as the euclidean
// chapters are, so that its statements spell `vec⟨n⟩(u)` and the norm with
// the ring left implicit; an unanchored numeral `&k` is a real one. The
// chapter's table names «circle»(t), the point (cos 2πt, sin 2πt) of the
// plane, which the circle's, the torus's and the arcs' statements share.
var family = registry.NewFamily("vector/standard_quotient_spaces", familyCNF).
	WithInstance(comm_ring.CommRing, real_ring.CommRing).
	WithCoerceDomain(RealDomain).
	WithAbbrev(Abbrev{
		{Name: "circle", Text: "λt:real. λi:num. " +
			"    COND(i = 0, cos(&2 * pi * t), COND(i = 1, sin(&2 * pi * t), &0))"},
	})
