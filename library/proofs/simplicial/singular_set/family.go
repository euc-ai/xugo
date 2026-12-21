// family.go — the singular_set family manifest: the registry handle every
// member registers into, the real ring's instance, and the family's ONE
// shared recorded CNF cache.
// Proof files carry entry vars; they never call InstallCNFCache — the
// replay harness installs familyCNF env-side before every member's Build.
//
// pb maintenance (recipes in gates/record_family_test.go's header):
//
//	XUGO_RECORD_FAMILY=singular_set.<Member> go test -count=1 -v -run '^TestRecordFamily$' ./library/integrity/gates/
//	XUGO_FAMILY_GC=simplicial/singular_set go test -count=1 -v -run '^TestRecordFamily$' ./library/integrity/gates/
//
// The two envs take DIFFERENT forms: XUGO_RECORD_FAMILY takes the registered
// member name, which carries the family's BASE name; XUGO_FAMILY_GC takes the
// family's FULL domain path.

package singular_set

import (
	_ "embed"

	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/real/real_ring"
	"github.com/euc-ai/xugo/library/registry"
)

//go:embed singular_set.cnf.pb
var familyCNF []byte

// family is the family handle; the registered entry prefix is
// `singular_set.<Member>`. The chapter declares no vocabulary rows and no
// abbreviation table: it mints its constants through its definition
// entries and reads the rest elsewhere, the standard simplices from
// euclidean_simplex, the maps out of them from continuous, and the record
// a simplicial set is from simplicial_set. The standard simplices are
// real, so the family reads the real ring's instance, which binds the
// components a vector of ℝⁿ leaves unspelled (e₀ is `basis_vector(0)`),
// and a bare `&n` reads as a real (the coerce domain).
var family = registry.NewFamily("simplicial/singular_set", familyCNF).
	WithInstance(comm_ring.CommRing, real_ring.CommRing).
	WithCoerceDomain(RealDomain)
