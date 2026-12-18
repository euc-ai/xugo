package real_product

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/real/real_ring"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/registry"
)

// InterleavedProduct — a product over the first s + 2t indices is the product
// over the first s times, pair by pair, the entries at s + 2l and s + 2l + 1:
// the interleaved split of a commutative monoid's sum, read at real
// multiplication.
var InterleavedProduct = interleavedProductThm{family.Add(registry.ProofEntry{
	Name: "InterleavedProduct",
	Key:  "prop_ca94e3267edc3315",
	Build: family.Theorem(
		"∀s t:num. ∀F:(num → real). "+
			"    Π_{j<s + 2 * t} F(j) = (Π_{i<s} F(i)) * Π_{l<t} (F(s + 2 * l) * F(s + 2 * l + 1))",
		func(a *Argument, s, t *Expr[Nat], F *Arrow[Nat, Real]) {
			all := a.TermAs[Set[Nat]]("{j:num | j < s + 2 * t}")
			first := a.TermAs[Set[Nat]]("{i:num | i < s}")
			pairs := a.TermAs[Set[Nat]]("{l:num | l < t}")
			product := finite_sum.ModuleSumIteratedOp.Read(real_ring.MulMonoid)
			a.Show(
				"Π is the iterated product of ℝ's multiplicative monoid, where the split holds",
				Simp(Fwd(RealProductDef)),
				By(
					finite_sum.ModuleSumInterleaved.Read(real_ring.MulMonoid).At(s, t, F),
					product.At(all, F),
					product.At(first, F),
					product.At(pairs, a.TermAs[Fun[Nat, Real]]("λl:num. F(s + 2 * l) * F(s + 2 * l + 1)")),
					num_segment.FiniteBelowStrict.At(a.TermAs[Nat]("s + 2 * t")),
					num_segment.FiniteBelowStrict.At(s),
					num_segment.FiniteBelowStrict.At(t)))
		}),
})}
