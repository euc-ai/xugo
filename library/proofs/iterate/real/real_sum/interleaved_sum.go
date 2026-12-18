package real_sum

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/real/real_ring"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/registry"
)

// InterleavedSum — a sum over the first s + 2t indices is the sum over the
// first s plus, pair by pair, the entries at s + 2l and s + 2l + 1: the
// interleaved split of a commutative monoid's sum, read at real addition.
var InterleavedSum = interleavedSumThm{family.Add(registry.ProofEntry{
	Name: "InterleavedSum",
	Key:  "prop_c003439b1ce10a45",
	Build: family.Theorem(
		"∀s t:num. ∀F:(num → real). "+
			"    Σ_{j<s + 2 * t} F(j) = Σ_{i<s} F(i) + Σ_{l<t} (F(s + 2 * l) + F(s + 2 * l + 1))",
		func(a *Argument, s, t *Expr[Nat], F *Arrow[Nat, Real]) {
			all := a.TermAs[Set[Nat]]("{j:num | j < s + 2 * t}")
			first := a.TermAs[Set[Nat]]("{i:num | i < s}")
			pairs := a.TermAs[Set[Nat]]("{l:num | l < t}")
			a.Show(
				"Σ is the sum of ℝ's additive monoid, where the split holds",
				By(
					finite_sum.ModuleSumInterleaved.Read(real_ring.AddMonoid).At(s, t, F),
					RealModuleSum.At(F, all),
					RealModuleSum.At(F, first),
					RealModuleSum.At(a.TermAs[Fun[Nat, Real]]("λl:num. F(s + 2 * l) + F(s + 2 * l + 1)"), pairs),
					num_segment.FiniteBelowStrict.At(a.TermAs[Nat]("s + 2 * t")),
					num_segment.FiniteBelowStrict.At(s),
					num_segment.FiniteBelowStrict.At(t)))
		}),
})}
