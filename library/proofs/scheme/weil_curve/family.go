package weil_curve

import (
	_ "embed"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/scheme/geometric_curve"
	"github.com/euc-ai/xugo/library/registry"
	"github.com/euc-ai/xugo/prover/proof"
)

//go:embed weil_curve.cnf.pb
var familyCNF []byte

// family is the family handle. Its table names the terms of a curve X, bound once
// as ∀X:geometric_curve_on(A): the ring of its function field, its genus, the
// numerator of its zeta function, its effective-divisor series, its point counts,
// the size q of its constants read in ℝ, and the families of reciprocal roots of
// its numerator. A statement that binds X further in, as the presentations do, writes
// the term out.
var family = registry.NewFamily("scheme/weil_curve", familyCNF).WithCoerceDomain(
	proof.RealDomain).WithOuterAbbrev(
	geometric_curve.ChapterAbbrev).WithAbbrev(Abbrev{
	{Name: "functionRing", Text: "restrict_ring(field_ring(X.ambient), X.functions)"},
	{Name: "genus", Text: "curve_genus(«functionRing», X.constants, X.chart0, X.chart1, X.overlap)"},
	{Name: "numerator", Text: "curve_zeta_numerator(«functionRing», " +
		"    X.constants, " +
		"    X.chart0, " +
		"    X.chart1, " +
		"    X.overlap)"},
	{Name: "effective", Text: "curve_effective_count(«functionRing», " +
		"    X.constants, " +
		"    X.chart0, " +
		"    X.chart1, " +
		"    X.overlap)"},
	{Name: "count", Text: "curve_extension_count(field_ring(X.ambient), " +
		"    X.constants, " +
		"    X.chart0, " +
		"    X.chart1, " +
		"    X.overlap)"},
	{Name: "q", Text: "real_of_num(card(X.constants))"},
	{Name: "reciprocalRoots", Text: "λa:(num → complex). " +
		"    curve_reciprocal_roots(«functionRing», X.constants, X.chart0, X.chart1, X.overlap, a)"},
})
