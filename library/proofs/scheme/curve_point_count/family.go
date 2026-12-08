package curve_point_count

import (
	_ "embed"

	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/registry"
)

//go:embed curve_point_count.cnf.pb
var familyCNF []byte

var family = registry.NewFamily("scheme/curve_point_count", familyCNF).WithAbbrev(Abbrev{
	{Name: "ambientRing", Text: "restrict_ring(field_ring(X.ambient), X.functions)"},
	{Name: "ambientPoint", Text: "curve_closed_point( " +
		"    restrict_ring(field_ring(X.ambient), X.functions), X.chart0, X.chart1, X.overlap)"},
	{Name: "ambientPointDegree", Text: "curve_closed_degree( " +
		"    restrict_ring(field_ring(X.ambient), X.functions), X.constants, X.chart0, X.chart1)"},
	{Name: "scOver", Text: "λp:prod(bool, A → A). λP:prod(set(A), set(A)). " +
		"    (fst(p) ⇔ fst(P) = X.chart0) ∧ " +
		"    ring_kernel(X.ambient.zero, point_chart(X.chart0, X.chart1, P), snd(p)) = " +
		"    point_ideal(X.chart0, P)"},
})
