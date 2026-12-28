// family.go — the weak_compositions family manifest: the registry handle every
// member registers into and the family's recorded CNF cache.

package weak_compositions

import (
	_ "embed"

	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/registry"
)

//go:embed weak_compositions.cnf.pb
var familyCNF []byte

// family is the family handle. Its statements write `&` for the embedding
// of the natural numbers into the real line.
var family = registry.NewFamily("nat_num/weak_compositions", familyCNF).WithCoerceDomain(
	RealDomain).WithAbbrev(Abbrev{
	// Tables with row totals u and the mean of a function of their first column.
	{Name: "rowTables", Text: "λJ:set(num). λu:(num → num). " +
		"    indexed_functions(J, λi:num. λc:num. 0, λi:num. weak_compositions(n, u(i)))"},
	{Name: "columnMean", Text: "λJ:set(num). λu:(num → num). λf:((num → num) → real). " +
		"    (Σ_{w∈«rowTables»(J, u)} f(λi:num. w(i, 0))) / &card(«rowTables»(J, u))"},
	// The gap in column j and the waiting time expression for a and b rows.
	{Name: "weightedGap", Text: "λa b j:num. (&b - &j) * &binomial(a + j - 1, j) / &2 ^ (a + j)"},
	{Name: "waitMin", Text: "λa b:num. &b - (Σ_{j<b} «weightedGap»(a, b, j))"},
	// The rows of a table of two blocks of k, and the excess of the smaller block
	// sum of a column over the threshold B.
	{Name: "convVars", Text: "{r:num | r < 2 * k}"},
	{Name: "convGain", Text: "λv:(num → num). nat_min(Σ_{i<k} v(i), Σ_{i<k} v(k + i)) - B"},
})
