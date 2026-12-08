package ring_formula_combinators

import (
	_ "embed"

	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial_formula"
	"github.com/euc-ai/xugo/library/registry"
)

//go:embed ring_formula_combinators.cnf.pb
var familyCNF []byte

// family is the family handle. Its statements read polynomial_formula's
// table: the parameter ring «parameterRing»(U) and the specialization
// «specialized»(R, ρ, g) of a polynomial over the parameter polynomials.
var family = registry.NewFamily(
	"algebra/field/ring_formula_combinators", familyCNF).WithOuterAbbrev(
	polynomial_formula.ChapterAbbrev)
