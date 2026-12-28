package radon_representation

import (
	_ "embed"

	. "github.com/euc-ai/xugo/library/authoring"
	_ "github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	_ "github.com/euc-ai/xugo/library/proofs/measure/measure_space"
	_ "github.com/euc-ai/xugo/library/proofs/measure/outer_measure"
	_ "github.com/euc-ai/xugo/library/proofs/nat_num/peano"
	_ "github.com/euc-ai/xugo/library/proofs/real/extended_nonneg_real"
	_ "github.com/euc-ai/xugo/library/proofs/real/real_topology"
	_ "github.com/euc-ai/xugo/library/proofs/real/tower/real_construction"
	_ "github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	_ "github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	_ "github.com/euc-ai/xugo/library/proofs/topology/continuous"
	_ "github.com/euc-ai/xugo/library/proofs/topology/countability"
	_ "github.com/euc-ai/xugo/library/proofs/topology/topological_space"
	"github.com/euc-ai/xugo/library/registry"
)

//go:embed radon_representation.cnf.pb
var familyCNF []byte

// family is the chapter's handle. Its table names the terms the chapter's
// statements share, each written over the binders those statements bind:
// for a functional L on the test functions of a space T, «support»(f) is
// the closure of the set where f is nonzero; f is «subordinate» to W when
// it is a test with values in [0, 1] and support in W; «values»(W) are the
// values of L at the tests subordinate to W, and «mass»(W) is their
// supremum; «integral»(g) is the integral of g against the outer measure
// of L on the Borel sets.
var family = registry.NewFamily("measure/radon_representation", familyCNF).WithAbbrev(Abbrev{
	{Name: "support", Text: "λf:(A → real). closure(T, {x:A | f(x) ≠ &0})"},
	{Name: "subordinate", Text: "λW:set(A). λf:(A → real). " +
		"    f ∈ radon_tests(T) ∧ «support»(f) ⊆ W ∧ (∀x:A. &0 ≤ f(x) ∧ f(x) ≤ &1)"},
	{Name: "values", Text: "λW:set(A). " +
		"    {extended_of_real(L(f)):extended_nonneg_real | f:A → real | «subordinate»(W, f)}"},
	{Name: "mass", Text: "λW:set(A). extended_sup(«values»(W))"},
	{Name: "integral", Text: "λg:(A → real). " +
		"    measure_integral(⋃T, borel_sets(T), radon_outer(T, L), g)"},
})
