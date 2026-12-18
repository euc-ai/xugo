// cards.go — the L-series on the line Re s = 1, stated ahead of its proof.

package dirichlet_l_function

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/complex/riemann_zeta"
	"github.com/euc-ai/xugo/library/registry"
)

var LSeriesNonzeroOnLine = lSeriesNonzeroOnLineThm{family.Add(registry.ProofEntry{
	Name: "LSeriesNonzeroOnLine",
	Key:  "prop_11b3cfd8b2bbcc85",
	Reading: "The L-series of a non-principal Dirichlet character has no zero on the line Re s = " +
		"1. The character is any non-principal one, real or not, and the point 1 itself is included.",
	Deps: []registry.EntryLike{
		LSeriesConverges,
		LSeriesHolomorphic,
		LSeriesNonzeroAtOne,
		riemann_zeta.MertensInequality,
		riemann_zeta.ZetaContinuation,
		riemann_zeta.ZetaHolomorphic,
	},
	Build: family.Card(Statement{
		Binders: "∀q:num. ∀χ:(num → complex). ∀s:complex.",
		Hypotheses: []string{
			"dirichlet_character(q, χ)",
			"0 < q",
			"∃n:num. nat_coprime(n, q) ∧ χ(n) ≠ &1",
			"re(s) = &1",
		},
		Conclusion: "dirichlet_series(χ, s) ≠ &0",
	},
		"At s = 1 this is the non-vanishing at 1. At s = 1 + it with t ≠ 0, Mertens' inequality for "+
			"the completely multiplicative f(n) = χ(n)·n^(−it) gives ζ(σ)³·∣L(σ + it, χ)∣⁴·∣L(σ + 2it, "+
			"χ²)∣ ≥ 1 for σ > 1. As σ → 1⁺ the first factor is O((σ − 1)⁻³), a zero at 1 + it would make "+
			"the second O((σ − 1)⁴), and the third stays bounded: for χ² non-principal by its holomorphy "+
			"on Re s > 0, and for χ² principal because it is ζ times the Euler factors 1 − p^(−s) at the "+
			"primes dividing q, with ζ holomorphic at 1 + 2it ≠ 1. The product would tend to 0."),
})}
