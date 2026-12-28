package disk_window_connection

import (
	_ "embed"

	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/registry"
)

//go:embed disk_window_connection.cnf.pb
var familyCNF []byte

// family is the chapter's handle. Its table holds the pinch and the walk of the thread as every
// statement of the chapter writes them: the pinch over a port map σ, its stubs b, the stub index k
// and the new vertex c, port 1 of c sewn to b(k + 1) and port 2 to b(k), the walk taking port 3 of c
// at k and port 0 at k + 1, with the tables g and the width h where the tables are read; it is the
// hook of ThreadHook at u = c, p = b(k + 1) and q = b(k). The threaded walk is over the new vertex u
// and the stubs b.
var family = registry.NewFamily(
	"graph/port_map/disk_compression/disk_window_connection", familyCNF).WithCoerceDomain(
	RealDomain).WithAbbrev(Abbrev{
	{Name: "joined map", Text: "λd:prod(num, num). " +
		"    COND(d = (c, 1), b(k + 1), COND(d = b(k + 1), (c, 1), COND(fst(d) ∈ {c}, d, σ(d))))"},
	{Name: "pinched map", Text: "λd:prod(num, num). " +
		"    COND(d = (c, 2), b(k), COND(d = b(k), (c, 2), «joined map»(d)))"},
	{Name: "pinched walk", Text: "λi:num. COND(i = k, (c, 3), COND(i = k + 1, (c, 0), b(i)))"},
	{Name: "pinched tables", Text: "λv:num. λz:(num → num). " +
		"    COND(v = c, " +
		"        COND((∀p:num. p < 4 ⇒ z(p) < 2 ^ h) ∧ z(0) = z(1) ∧ z(2) = z(3), " +
		"            int_of_num(1), " +
		"            int_of_num(0)), " +
		"        g(v, z))"},
	{Name: "threaded walk", Text: "λi:num. COND(i = 0, (u, 0), b(i))"},
})
