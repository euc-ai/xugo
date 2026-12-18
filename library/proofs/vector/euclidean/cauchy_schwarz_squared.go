package euclidean

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/real/real_ring"
	"github.com/euc-ai/xugo/library/proofs/vector/dot"
	"github.com/euc-ai/xugo/library/registry"
)

// CauchySchwarzSquared — the square of the form at (u, v) is at most the
// product of the forms at (u, u) and (v, v): Cauchy–Schwarz at u and at −u
// bounds ⟨u, v⟩ by ‖u‖‖v‖ on either side, and the squared norms are the
// forms back.
var CauchySchwarzSquared = cauchySchwarzSquaredThm{family.Add(registry.ProofEntry{
	Name: "CauchySchwarzSquared",
	Key:  "prop_89b7066da86ddc67",
	Build: family.Theorem(
		"∀n:num. ∀u v:(num → real). ⟪u, v⟫_n ^ 2 ≤ ⟪u, u⟫_n * ⟪v, v⟫_n",
		func(a *Argument, n *Expr[Nat], u, v *Vec[Real, DimN]) {
			minusOne := a.TermAs[Real]("-&1")
			a.Show(
				"Cauchy–Schwarz at u and at −u",
				ByArith(
					CauchySchwarz.At(u, v),
					CauchySchwarz.At(a.VecAs[Real, DimN]("(-&1) • u"), v),
					dot.SmulLeft.Read(real_ring.CommRing).At(minusOne, u, v),
					NormSmul.At(minusOne, u),
					NormPow2.At(u),
					NormPow2.At(v)))
		}),
})}
