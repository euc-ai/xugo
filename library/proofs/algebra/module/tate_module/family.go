// family.go — the tate_module family manifest: the registry handle every
// member registers into, the chapter whose abbreviation table it reads
// under, and the family's ONE shared recorded CNF cache.
//
//	XUGO_RECORD_FAMILY=tate_module.<Name> go test -count=1 -v -run '^TestRecordFamily$' ./library/integrity/gates/
//	XUGO_FAMILY_GC=algebra/module/tate_module go test -count=1 -v -run '^TestRecordFamily$' ./library/integrity/gates/

package tate_module

import (
	_ "embed"

	"github.com/euc-ai/xugo/library/proofs/algebra/group/abelian_torsion"
	"github.com/euc-ai/xugo/library/registry"
)

//go:embed tate_module.cnf.pb
var familyCNF []byte

// family is the family handle. The recorder derives
// tate_module/tate_module.cnf.pb from the name's basename, and the
// registered entry prefix is `tate_module.<Member>`.
//
// The statements of the rank read off the fixed-point counts read under
// abelian_torsion's table: the fixed points of σ^(ℓ^k) over the binders
// G, σ and l, and the map σ − 1 written in the group.
var family = registry.NewFamily("algebra/module/tate_module", familyCNF).WithOuterAbbrev(
	abelian_torsion.ChapterAbbrev)
