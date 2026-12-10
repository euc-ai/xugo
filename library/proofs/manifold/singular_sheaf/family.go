// family.go — the singular_sheaf family manifest: the registry handle every
// member registers into, and the family's ONE shared recorded CNF cache.
//
//	XUGO_RECORD_FAMILY_CNF=singular_sheaf.<Name> go test -run TestRecordFamilyCNF ./library/integrity/gates/
//	XUGO_FAMILY_CNF_GC=manifold/singular_sheaf go test -run TestRecordFamilyCNF ./library/integrity/gates/

package singular_sheaf

import (
	_ "embed"

	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/real/real_ring"
	"github.com/euc-ai/xugo/library/proofs/simplicial/singular_local_cochain"
	"github.com/euc-ai/xugo/library/registry"
)

//go:embed singular_sheaf.cnf.pb
var familyCNF []byte

// family is the family handle. The chapter reads singular_local_cochain's
// table (and, through it, open_site's): the cochains of K over an open set
// and their restriction, their local quotient with its restriction and
// augmentation, the same over a simplicial subset K′, and the constant sheaf.
var family = registry.NewFamily("manifold/singular_sheaf", familyCNF).
	WithInstance(comm_ring.CommRing, real_ring.CommRing).
	WithCoerceDomain(RealDomain).
	WithOuterAbbrev(singular_local_cochain.ChapterAbbrev)
