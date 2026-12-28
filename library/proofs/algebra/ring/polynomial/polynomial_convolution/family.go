// family.go — the polynomial_convolution family manifest: the registry handle
// every member registers into and the family's recorded CNF cache.

package polynomial_convolution

import (
	_ "embed"

	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/registry"
)

//go:embed polynomial_convolution.cnf.pb
var familyCNF []byte

// family is the family handle. Its statements are over the ring of polynomials
// with integer coefficients in the two blocks X and Y of k indeterminates.
var family = registry.NewFamily(
	"algebra/ring/polynomial/polynomial_convolution", familyCNF).WithAbbrev(Abbrev{
	// The two blocks of variables, their convolution and the projection to bidegree (a, b).
	{Name: "convVars", Text: "{r:num | r < 2 * k}"},
	{Name: "convRing", Text: "polynomial_algebra_ring(int_ring, «convVars»)"},
	{Name: "convX", Text: "λi:num. polynomial_algebra_var(int_ring, i)"},
	{Name: "convY", Text: "λi:num. polynomial_algebra_var(int_ring, k + i)"},
	{Name: "convDiag", Text: "λm:num. {i:num | i < k ∧ i ≤ m ∧ m - i < k}"},
	{Name: "convTerm", Text: "λm i:num. «convRing».mul(«convX»(i), «convY»(m - i))"},
	{Name: "convCoeff", Text: "λm:num. " +
		"    module_sum(«convRing».add, «convRing».zero, «convDiag»(m), «convTerm»(m))"},
	{Name: "convOutputs", Text: "{m:num | m < 2 * k - 1}"},
	{Name: "biPart", Text: "λa b:num. λQ:((num → num) → int). λμ:(num → num). " +
		"    COND(Σ_{r<k} μ(r) = a ∧ Σ_{r<k} μ(k + r) = b, Q(μ), int_ring.zero)"},
	// The integer span of products with a prescribed residual bidegree.
	{Name: "convModule", Text: "scalar_restriction(polynomial_algebra_const(int_ring), " +
		"    regular_module(«convRing»))"},
	{Name: "bigrade", Text: "λr s:num. " +
		"    {ν:num → num | ν ∈ monomials(«convVars») ∧ Σ_{i<k} ν(i) = r ∧ Σ_{i<k} ν(k + i) = s}"},
	{Name: "convPowers", Text: "λw:(num → num). monomial_eval(«convRing», «convCoeff», w)"},
	{Name: "convBasis", Text: "λμ:(num → num). delta_at(int_ring.zero, int_ring.one, μ)"},
	{Name: "convProd", Text: "λw v:(num → num). «convRing».mul(«convPowers»(w), «convBasis»(v))"},
})
