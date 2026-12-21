// family.go — the matrix family manifest: the registry handle every
// member registers into, and the family's one shared recorded CNF
// cache.
//
//	XUGO_RECORD_FAMILY=matrix.<Member> go test -count=1 -v -run '^TestRecordFamily$' ./library/integrity/gates/
//	XUGO_FAMILY_GC=vector/matrix go test -count=1 -v -run '^TestRecordFamily$' ./library/integrity/gates/

package matrix

import (
	_ "embed"

	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/registry"
)

//go:embed matrix.cnf.pb
var familyCNF []byte

// family is the family handle; the recorder derives
// matrix/matrix.cnf.pb from the name's basename, and the registered
// entry prefix is `matrix.<Member>`. The chapter states its laws over
// an arbitrary commutative ring, as vec_space and dot do, so it binds no
// instance: a carrier applies them by citing its own ring.
var family = registry.NewFamily("vector/matrix", familyCNF).WithAbbrev(Abbrev{
	// The column map of an n × n matrix P: the coordinate vector w goes to the vector whose row r is the
	// sum over k < n of P(r, k) * w(k).
	{Name: "column map", Text: "λw:(num → A). λr:num. " +
		"    module_sum(c.add, c.zero, {k:num | k < n}, λk:num. P(r, k) * w(k))"},
	// The linear combination P + c·Q of two matrices over the ring R, entry by entry.
	{Name: "linear combination", Text: "λc:A. " +
		"λP:(num → num → A). " +
		"λQ:(num → num → A). " +
		"λi:num. " +
		"λj:num. " +
		"    R.add(P(i, j), R.mul(c, Q(i, j)))"},
	// The scalar multiple c·P of a matrix over the ring R, entry by entry.
	{Name: "scalar multiple", Text: "λc:A. λP:(num → num → A). λi:num. λj:num. R.mul(c, P(i, j))"},
	// The zero matrix over the ring R.
	{Name: "zero matrix", Text: "λi:num. λj:num. R.zero"},
})

// ChapterAbbrev is the chapter's table as the chapters that read under
// it name it (registry.Family.WithOuterAbbrev).
var ChapterAbbrev = family.ChapterAbbrev()
