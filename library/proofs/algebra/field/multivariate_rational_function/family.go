package multivariate_rational_function

import (
	_ "embed"
	"github.com/euc-ai/xugo/library/registry"
)

//go:embed multivariate_rational_function.cnf.pb
var familyCNF []byte

// family is the family handle. A rational function in the formal variables
// over the coefficient type A is an element of the carrier of the fraction
// field of the polynomial algebra: a class of pairs of polynomials, the type
// `rational_function(A)` the chapters above spell for the scalars of a window
// system.
var family = registry.NewFamily("algebra/field/multivariate_rational_function", familyCNF).
	WithTypeAlias("rational_function(A)", "set(prod((num → num) → A, (num → num) → A))")
