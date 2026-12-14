package dirichlet_series

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/registry"
)

var LandauSingularity = landauSingularityThm{family.Add(registry.ProofEntry{
	Name: "LandauSingularity",
	Key:  "prop_6b1dfcbc7ba4ed58",
	Reading: "A Dirichlet series with nonnegative real coefficients and finite " +
		"convergence abscissa c has no holomorphic continuation through the real point c.",
	Deps: []registry.EntryLike{
		DirichletSeriesLocalMajorant,
		DirichletSeriesDerivative,
	},
	Build: family.Card(Statement{
		Binders: "∀a:(num → real). ∀c:real.",
		Hypotheses: []string{
			"∀n:num. &0 ≤ a(n)",
			"∀x:real. " +
				"    (∃l:complex. dirichlet_sums(λn:num. complex_of_real(a(n)), complex_of_real(x), l)) ⇒ c ≤ x",
			"∀x:real. c < x ⇒ ∃l:complex. dirichlet_sums(λn:num. complex_of_real(a(n)), complex_of_real(x), l)",
		},
		Conclusion: "¬∃r:real. ∃f:(complex → complex). " +
			"    &0 < r ∧ " +
			"    holomorphic_on({z:complex | |z - complex_of_real(c)| < r}, f) ∧ " +
			"    (∀x:real. " +
			"        c < x ∧ x < c + r ⇒ " +
			"        dirichlet_sums(λn:num. complex_of_real(a(n)), complex_of_real(x), f(complex_of_real(x))))",
	},
		"H24 · §3 · Arith/Thesis/Positive. Expand just to the right of c. In the leftward "+
			"Taylor expansion the differentiated terms form a nonnegative double series. A "+
			"regular disk crossing c would permit interchange and give convergence to its "+
			"left. Group ideals with the same integer norm before applying this argument."),
})}
