package disk_value

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/port_map"
	"github.com/euc-ai/xugo/library/registry"
)

// DiskBoundaryValueFourPorts — a boundary value reads the table of a vertex only at words cut at
// its four ports: replacing every table f(v) by its restriction λy. f(v, λi. COND(i < 4, y(i), 0))
// to such words does not change the boundary value. The contraction a boundary value unfolds to
// reads the table of v at λi. COND(i < 4, y((v, i)), 0), which cutting at four ports leaves as it
// is.
var DiskBoundaryValueFourPorts = diskBoundaryValueFourPortsThm{family.Add(registry.ProofEntry{
	Name: "DiskBoundaryValueFourPorts",
	Key:  "prop_ce6eee15064d1fbe",
	Build: family.Theorem(Statement{
		Binders: "∀V:set(num). " +
			"∀σ:(prod(num, num) → prod(num, num)). " +
			"∀n h:num. " +
			"∀b:(num → prod(num, num)). " +
			"∀f:(num → (num → num) → int). " +
			"∀x:(num → num).",
		Conclusion: "disk_boundary_value(V, " +
			"    σ, " +
			"    n, " +
			"    b, " +
			"    h, " +
			"    λv:num. λy:(num → num). f(v, λi:num. COND(i < 4, y(i), 0)), " +
			"    x) = " +
			"disk_boundary_value(V, σ, n, b, h, f, x)",
	},
		func(
			a *Argument,
			V *Expr[Set[Nat]],
			σ *Arrow[Prod[Nat, Nat], Prod[Nat, Nat]],
			n, h *Expr[Nat],
			b *Arrow[Nat, Prod[Nat, Nat]],
			f *Arrow2[Nat, Fun[Nat, Nat], Int],
			x *Arrow[Nat, Nat],
		) {
			a.Show(
				"the contraction the value unfolds to reads the table of v at λi. "+
					"COND(i < 4, y((v, i)), 0), which cutting at four ports leaves as it is",
				Simp(Fwd(DiskBoundaryValueDef), Fwd(port_map.PortContractDef)),
				Basic())
		}),
})}
