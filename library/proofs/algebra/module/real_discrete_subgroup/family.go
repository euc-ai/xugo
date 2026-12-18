// family.go — the real_discrete_subgroup family manifest: the registry
// handle every member registers into, and the family's recorded CNF cache.
//
//	XUGO_RECORD_FAMILY_CNF=real_discrete_subgroup.<Name> go test -run TestRecordFamilyCNF ./library/integrity/gates/

package real_discrete_subgroup

import (
	_ "embed"

	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/registry"
)

//go:embed real_discrete_subgroup.cnf.pb
var familyCNF []byte

// The chapter's numbers are reals: an `&` no operand anchors is ℝ's
// embedding, by the declaration on the handle.
var family = registry.NewFamily(
	"algebra/module/real_discrete_subgroup", familyCNF).WithCoerceDomain(
	RealDomain)
