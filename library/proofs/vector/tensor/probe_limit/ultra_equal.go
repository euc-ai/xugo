package probe_limit

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/real/real_sgn_abs"

	"github.com/euc-ai/xugo/library/registry"
)

// UltraEqualSym — reversing the endpoints preserves the absolute difference
// at every index, so the sets tested at each tolerance are unchanged.
var UltraEqualSym = ultraEqualSymThm{family.Add(registry.ProofEntry{
	Name: "UltraEqualSym",
	Key:  "prop_e2dc620346242cfb",
	Build: family.Theorem(Statement{
		Binders:    "∀U:set(set(D)). ∀X Y:(D → real).",
		Hypotheses: []string{"ultra_equal(U, X, Y)"},
		Conclusion: "ultra_equal(U, Y, X)",
	}, func(a *Argument, U *Expr[Set[Set[D]]], X, Y *Arrow[D, Real], equal Fact) {
		bounds := a.Unfolded(equal, UltraEqualDef)
		a.Show(
			"Use the same bounds in reverse order",
			Simp(Fwd(UltraEqualDef), Fwd(real_sgn_abs.AbsSubComm)),
			By(bounds))
	}),
})}
