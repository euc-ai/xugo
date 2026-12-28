package marked_system

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_field"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/registry"
)

// BatchProductAdditive — the batch product distributes over pointwise
// addition in each argument. The degree tests select the same terms on
// both sides, so addition passes through both finite sums and the padding.
var BatchProductAdditive = batchProductAdditiveThm{family.Add(registry.ProofEntry{
	Name: "BatchProductAdditive",
	Key:  "prop_bd6c6d0175455370",
	Build: family.Sections("∀N:num. ∀δ:complex. ∀v w z:(num → complex). "+
		"    batch_product(N, δ, λi:num. v(i) + w(i), z) = "+
		"    (λi:num. batch_product(N, δ, v, z, i) + batch_product(N, δ, w, z, i)) ∧ "+
		"    batch_product(N, δ, v, λi:num. w(i) + z(i)) = "+
		"    (λi:num. batch_product(N, δ, v, w, i) + batch_product(N, δ, v, z, i))",
		func(ctx *Script, headline string) *GoalStackNode {
			sumAdd := ctx.Lemma("∀N:num. ∀f g:(num → complex). "+
				"    module_sum(complex_add, &0, {i:num | i < N}, λi:num. f(i) + g(i)) = "+
				"    module_sum(complex_add, &0, {i:num | i < N}, f) + "+
				"    module_sum(complex_add, &0, {i:num | i < N}, g)",
				func(a *Argument, N *Expr[Nat], f, g *Arrow[Nat, Complex]) {
					addition := comm_ring.AddMonoidOn.Read(complex_field.CommRingOn)
					a.Show(
						"split the sum over the first N indices",
						By(num_segment.FiniteBelowStrict.At(N), finite_sum.ModuleSumAdd.Read(addition)))
				})
			padAdd := ctx.Lemma("∀p:bool. ∀x y:complex. COND(p, x + y, &0) = COND(p, x, &0) + COND(p, y, &0)",
				func(a *Argument, p *Expr[Bool], x, y *Expr[Complex]) {
					addition := comm_ring.AddMonoid.Read(complex_field.CommRing)
					a.Show(
						"two omitted contributions still sum to zero",
						By(comm_monoid.LeftIdentity.Read(addition)))
				})
			selectAdd := ctx.Lemma("∀p:bool. ∀x y u v:complex. "+
				"    COND(p, x + y, u + v) = COND(p, x, u) + COND(p, y, v)",
				func(a *Argument, p *Expr[Bool], x, y, u, v *Expr[Complex]) {
					a.Show(
						"select the same branch for both summands",
						Basic())
				})
			return ctx.Theorem(headline,
				func(a *Argument, N *Expr[Nat], δ *Expr[Complex], v, w, z *Arrow[Nat, Complex]) {
					a.Show(
						"distribute each product and sum the direct and wrapped terms separately",
						Simp(
							Fwd(BatchProductDef),
							Fwd(comm_ring.RightDistrib.Read(complex_field.CommRing)),
							Fwd(comm_ring.LeftDistrib.Read(complex_field.CommRing)),
							Fwd(padAdd),
							Fwd(selectAdd),
							Fwd(sumAdd)),
						Basic())
				})
		}),
})}
