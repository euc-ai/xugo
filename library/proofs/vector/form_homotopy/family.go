// family.go — the form_homotopy family manifest: the registry handle every
// member registers into, the chapter's table of the terms its statements
// share, and the family's ONE shared recorded CNF cache.
//
//	XUGO_RECORD_FAMILY=form_homotopy.<Name> go test -count=1 -v -run '^TestRecordFamily$' ./library/integrity/gates/
//	XUGO_FAMILY_GC=vector/form_homotopy go test -count=1 -v -run '^TestRecordFamily$' ./library/integrity/gates/

package form_homotopy

import (
	_ "embed"

	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/real/real_ring"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_form"
	"github.com/euc-ai/xugo/library/registry"
)

//go:embed form_homotopy.cnf.pb
var familyCNF []byte

// family is the family handle. The chapter reads under vec_form's table,
// and through it euclidean_topology's «append»(x, t), the point (x, t) of
// ℝⁿ⁺¹. Its own table names the time frame «time frame»(m, Q): the time
// vector e_n followed by the first m columns of Q cut to n rows.
var family = registry.NewFamily("vector/form_homotopy", familyCNF).
	WithInstance(comm_ring.CommRing, real_ring.CommRing).
	WithCoerceDomain(RealDomain).
	WithOuterAbbrev(vec_form.ChapterAbbrev).
	WithAbbrev(Abbrev{
		{Name: "time frame", Text: "λm:num. λQ:(num → num → real). λi:num. λj:num. " +
			"    COND(j = 0, basis_vector(n, i), COND(i < n ∧ j < m + 1, Q(i, j - 1), &0))"},
	})
