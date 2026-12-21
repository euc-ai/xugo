// family.go — the index_convexity family manifest: the registry handle every
// member registers into, and the family's ONE shared recorded CNF cache.
//
//	XUGO_RECORD_FAMILY=index_convexity.<Name> go test -count=1 -v -run '^TestRecordFamily$' ./library/integrity/gates/
//	XUGO_FAMILY_GC=vector/tensor/index_convexity go test -count=1 -v -run '^TestRecordFamily$' ./library/integrity/gates/

package index_convexity

import (
	_ "embed"

	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/placed_networks"
	"github.com/euc-ai/xugo/library/registry"
)

//go:embed index_convexity.cnf.pb
var familyCNF []byte

// family is the family handle. The recorder derives
// index_convexity/index_convexity.cnf.pb from the name's basename, and the registered entry
// prefix is `index_convexity.<Member>`.
//
// Its statements spell the wired tensor and the terms of the exterior split
// as placed_networks writes them, and read that chapter's table.
var family = registry.NewFamily("vector/tensor/index_convexity", familyCNF).WithOuterAbbrev(
	placed_networks.ChapterAbbrev).WithAbbrev(Abbrev{
	// The entries of L_i D_j with the labels at the wire's ends exchanged:
	// the contraction D_j from the label r, then the creation L_i onto the
	// label s.
	{Name: "transposed", Text: "λi:num. λr:num. λs:num. λj:num. " +
		"    module_sum(R.add, " +
		"        R.zero, " +
		"        {g:num | g < nat_pow(2, Q)}, " +
		"        λg:num. exterior_create(R, Q, i, s, g) * exterior_contract(R, Q, j, g, r))"},
})
