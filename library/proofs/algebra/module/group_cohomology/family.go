// family.go — the group_cohomology family manifest: the registry handle
// every member registers into, and the family's ONE shared recorded CNF
// cache.
//
//	XUGO_RECORD_FAMILY=group_cohomology.<Name> go test -count=1 -v -run '^TestRecordFamily$' ./library/integrity/gates/
//	XUGO_FAMILY_GC=algebra/module/group_cohomology go test -count=1 -v -run '^TestRecordFamily$' ./library/integrity/gates/

package group_cohomology

import (
	_ "embed"

	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/registry"
)

//go:embed group_cohomology.cnf.pb
var familyCNF []byte

// family is the family handle. The recorder derives
// group_cohomology/group_cohomology.cnf.pb from the name's basename,
// and the registered entry prefix is `group_cohomology.<Member>`.
var family = registry.NewFamily("algebra/module/group_cohomology", familyCNF).WithAbbrev(Abbrev{
	{Name: "oneTuple", Text: "λg:C. family_cons(g, λj:num. G.one)"},
	{Name: "uncurryHeadTail", Text: "λP:(C → ((num → C) → B)). λt:(num → C). " +
		"    P(t(0), tuple_drop(1, t))"},
	{Name: "curryHeadTail", Text: "λu:((num → C) → B). λh:C. λt:(num → C). u(family_cons(h, t))"},
	{Name: "coinducedRecord", Text: "mk_module(λx:((num → C) → B). λy:((num → C) → B). " +
		"        «uncurryHeadTail»( " +
		"            function_module(M, G.carrier).add(«curryHeadTail»(x), «curryHeadTail»(y))), " +
		"    «uncurryHeadTail»(function_module(M, G.carrier).zero), " +
		"    λx:((num → C) → B). " +
		"        «uncurryHeadTail»(function_module(M, G.carrier).neg(«curryHeadTail»(x))), " +
		"    λr:A. λx:((num → C) → B). " +
		"        «uncurryHeadTail»(function_module(M, G.carrier).smul(r, «curryHeadTail»(x))), " +
		"    λx:((num → C) → B). «curryHeadTail»(x) ∈ function_module(M, G.carrier).carrier)"},
	{Name: "coinducedStepAction", Text: "λh:C. λx:((num → C) → B). " +
		"    «uncurryHeadTail»(coinduced_action(G, M, h, «curryHeadTail»(x)))"},
	{Name: "sameHostEmbedding", Text: "λu:((num → C) → B). " +
		"    «uncurryHeadTail»(λh:C. COND(h ∈ G.carrier, act(h, u), M.zero))"},
	{Name: "sameHostEvaluation", Text: "λu:((num → C) → B). «curryHeadTail»(u, G.one)"},
	{Name: "augmentation", Text: "λp:(C → B). " +
		"    module_sum(M.add, M.zero, G.carrier, λx:C. act(G.inv(x), p(x)))"},
})

// ChapterAbbrev is the chapter's table as the chapters that read under
// it name it (registry.Family.WithOuterAbbrev).
var ChapterAbbrev = family.ChapterAbbrev()
