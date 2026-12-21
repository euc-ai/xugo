// family.go — the angular_form family manifest: the registry handle every
// member registers into, and the family's ONE shared recorded CNF cache.
//
//	XUGO_RECORD_FAMILY=angular_form.<Name> go test -count=1 -v -run '^TestRecordFamily$' ./library/integrity/gates/
//	XUGO_FAMILY_GC=vector/angular_form go test -count=1 -v -run '^TestRecordFamily$' ./library/integrity/gates/

package angular_form

import (
	_ "embed"

	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/real/real_ring"
	_ "github.com/euc-ai/xugo/library/proofs/vector/form_homotopy"
	_ "github.com/euc-ai/xugo/library/proofs/vector/vec_form"
	"github.com/euc-ai/xugo/library/registry"
)

//go:embed angular_form.cnf.pb
var familyCNF []byte

// family is the family handle. The chapter works at ℝ, as vec_form does:
// the instance binds the ring's components, so a statement spells
// `vec⟨n⟩(z)` and `⟪y, y⟫_n`. Its definitions spell constants vec_form and
// form_homotopy mint, so the two packages are imported for their mints.
var family = registry.NewFamily("vector/angular_form", familyCNF).
	WithInstance(comm_ring.CommRing, real_ring.CommRing).
	WithCoerceDomain(RealDomain)
