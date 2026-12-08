// family.go — the cech_transport family manifest: the registry handle every
// member registers into, and the family's ONE shared recorded CNF cache.
//
//	XUGO_RECORD_FAMILY_CNF=cech_transport.<Name> go test -run TestRecordFamilyCNF ./library/integrity/gates/
//	XUGO_FAMILY_CNF_GC=category/site/cech/cech_transport go test -run TestRecordFamilyCNF ./library/integrity/gates/

package cech_transport

import (
	_ "embed"

	"github.com/euc-ai/xugo/library/proofs/category/site/cech/first_cech_sequence"
	"github.com/euc-ai/xugo/library/proofs/category/site/site_isomorphism"
	"github.com/euc-ai/xugo/library/registry"
)

//go:embed cech_transport.cnf.pb
var familyCNF []byte

// family is the family handle. The recorder derives
// cech_transport/cech_transport.cnf.pb from the name's basename, and the
// registered entry prefix is `cech_transport.<Member>`.
//
// The chapter reads first_cech_sequence's table and site_isomorphism's table under its own.
var family = registry.NewFamily("category/site/cech/cech_transport", familyCNF).WithOuterAbbrev(
	first_cech_sequence.ChapterAbbrev,
	site_isomorphism.ChapterAbbrev)
