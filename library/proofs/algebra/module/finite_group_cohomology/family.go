// family.go — the finite_group_cohomology family manifest: the registry
// handle every member registers into, and the family's ONE shared
// recorded CNF cache.
//
//	XUGO_RECORD_FAMILY=finite_group_cohomology.<Name> go test -count=1 -v -run '^TestRecordFamily$' ./library/integrity/gates/
//	XUGO_FAMILY_GC=algebra/module/finite_group_cohomology go test -count=1 -v -run '^TestRecordFamily$' ./library/integrity/gates/

package finite_group_cohomology

import (
	_ "embed"

	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/group_cohomology"
	"github.com/euc-ai/xugo/library/registry"
)

//go:embed finite_group_cohomology.cnf.pb
var familyCNF []byte

// family is the family handle. The recorder derives
// finite_group_cohomology/finite_group_cohomology.cnf.pb from the name's
// basename, and the registered entry prefix is
// `finite_group_cohomology.<Member>`.
var family = registry.NewFamily(
	"algebra/module/finite_group_cohomology", familyCNF).WithOuterAbbrev(
	group_cohomology.ChapterAbbrev).WithAbbrev(Abbrev{
	{Name: "normKernel", Text: "group_kernel(M.zero, M.carrier, group_module_norm(G, M, act))"},
	{Name: "difference", Text: "λp:(C → B). " +
		"    function_module(M, G.carrier).add(λy:C. COND(y ∈ G.carrier, act(s, p(y)), M.zero), " +
		"        function_module(M, G.carrier).neg(coinduced_action(G, M, s, p)))"},
})

// ChapterAbbrev is the chapter's table as the chapters that read under
// it name it (registry.Family.WithOuterAbbrev).
var ChapterAbbrev = family.ChapterAbbrev()
