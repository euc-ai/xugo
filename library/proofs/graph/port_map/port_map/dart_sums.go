package port_map

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/iterate/monoidal"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/real/real_ring"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_product"
	"github.com/euc-ai/xugo/library/registry"
)

// PortDartSum — a sum over the darts of finitely many vertices is the sum,
// over the vertices, of the values at their four ports: the darts are the
// product of the vertices with the ports, summed fibre by fibre.
var PortDartSum = portDartSumThm{family.Add(registry.ProofEntry{
	Name: "PortDartSum",
	Key:  "prop_fffb79e9bbb1f018",
	Build: family.Theorem(Statement{
		Binders:    "∀V:set(num). ∀f:(prod(num, num) → real).",
		Hypotheses: []string{"finite(V)"},
		Conclusion: "Σ_{d∈port_darts(V)} f(d) = Σ_{v∈V} Σ_{i<4} f((v, i))",
	}, func(a *Argument, V *Expr[Set[Nat]], f *Arrow[dart, Real], finite Fact) {
		ports := a.TermAs[Set[Nat]]("{i:num | i < 4}")
		values := a.TermAs[Fun2[Nat, Nat, Real]]("λv:num. λi:num. f((v, i))")
		a.Show(
			"sum the four darts in each fibre of the vertex projection",
			Simp(Fwd(PortDartsDef), Fwd(real_sum.RealSumDef)),
			By(
				finite,
				real_ring.MonoidalAdd,
				num_segment.FiniteBelowStrict.At(a.TermAs[Nat]("4")),
				set_product.SetCrossDef.At(V, ports),
				pairs.PairedLambda.At(values),
				pairs.PairEta.Inst(TypeBinder.BindA[Nat](), TypeBinder.BindB[Nat]()),
				monoidal.Fubini.At(
					a.TermAs[Op[Real]]("real_add"),
					V,
					a.TermAs[Fun2[Nat, Nat, Bool]]("λv:num. {i:num | i < 4}"),
					values)))
	}),
})}

// PortFlowTerminalSum — read along an injective listing b of its terminals,
// a flow sums to zero: PortFlowBoundaryBalance sums it over the set of
// terminals, which b lists once each.
var PortFlowTerminalSum = portFlowTerminalSumThm{family.Add(registry.ProofEntry{
	Name: "PortFlowTerminalSum",
	Key:  "prop_f6c0bebbea865813",
	Build: family.Theorem(Statement{
		Binders: "∀V:set(num). " +
			"∀σ:(prod(num, num) → prod(num, num)). " +
			"∀n:num. " +
			"∀b:(num → prod(num, num)). " +
			"∀x:(prod(num, num) → real).",
		Hypotheses: []string{
			"port_map_on(V, σ)",
			"injective_on({i:num | i < n}, b)",
			"port_boundary(n, b) ⊆ port_open(V, σ)",
			"port_flow(V, σ, port_boundary(n, b), x)",
		},
		Conclusion: "Σ_{i<n} x(b(i)) = &0",
	}, func(
		a *Argument,
		V *Expr[Set[Nat]],
		σ *Arrow[dart, dart],
		n *Expr[Nat],
		b *Arrow[Nat, dart],
		x *Arrow[dart, Real],
		mapped, injective, opens, flow Fact,
	) {
		total := a.Have(
			"a flow sums to zero over the set of its terminals",
			"sum(port_boundary(n, b), x) = &0",
			By(
				mapped,
				opens,
				flow,
				PortFlowBoundaryBalance.At(V, σ, a.TermAs[Set[dart]]("port_boundary(n, b)"), x)))
		a.Show(
			"which b lists once each",
			By(
				injective,
				total,
				PortBoundaryDef.At(n, b),
				real_sum.Image.At(a.TermAs[Set[Nat]]("{i:num | i < n}"), b, x),
				functions.ComposeApply))
	}),
})}
