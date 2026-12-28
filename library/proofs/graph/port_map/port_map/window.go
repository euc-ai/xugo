package port_map

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/registry"
)

// PortPatchWindow — a patch is a connected window with a stub: the port map, its distinct stubs
// among the open darts, connectedness and a stub are the five clauses of either side.
var PortPatchWindow = portPatchWindowThm{family.Add(registry.ProofEntry{
	Name: "PortPatchWindow",
	Key:  "prop_f5d911b2c961257c",
	Build: family.Theorem(
		"∀V:set(num). ∀σ:(prod(num, num) → prod(num, num)). ∀n:num. ∀b:(num → prod(num, num)). "+
			"    port_patch(V, σ, n, b) ⇔ port_window(V, σ, n, b) ∧ graph_connected(V, port_simple(σ)) ∧ 0 < n",
		func(a *Argument, V *Expr[Set[Nat]], σ *Arrow[dart, dart], n *Expr[Nat], b *Arrow[Nat, dart]) {
			a.Show(
				"both sides are the same five clauses",
				By(PortPatchDef.At(V, σ, n, b), At(PortWindowDef, V, σ, n, b)))
		}),
})}

// PortBoundaryOpenStub — a stub among the open darts is a dart of V, at a vertex of V and a port
// below 4, that σ leaves fixed.
var PortBoundaryOpenStub = portBoundaryOpenStubThm{family.Add(registry.ProofEntry{
	Name: "PortBoundaryOpenStub",
	Key:  "prop_318530ea1402b45c",
	Build: family.Theorem(Statement{
		Binders: "∀V:set(num). " +
			"∀σ:(prod(num, num) → prod(num, num)). " +
			"∀s i:num. " +
			"∀b:(num → prod(num, num)).",
		Hypotheses: []string{
			"port_boundary(s, b) ⊆ port_open(V, σ)",
			"i < s",
		},
		Conclusion: "b(i) ∈ port_darts(V) ∧ fst(b(i)) ∈ V ∧ snd(b(i)) < 4 ∧ σ(b(i)) = b(i)",
	}, func(
		a *Argument,
		V *Expr[Set[Nat]],
		σ *Arrow[dart, dart],
		s, i *Expr[Nat],
		b *Arrow[Nat, dart],
		opened, stub Fact,
	) {
		open := a.Have(
			"b(i) is open",
			"b(i) ∈ port_open(V, σ)",
			BySets(stub, opened, PortBoundaryDef.At(s, b)))
		a.Show(
			"an open dart is a dart of V that σ fixes",
			BySets(open, PortOpenDef.At(V, σ), PortDartMember.At(V, b.Apply(i))))
	}),
})}

// PortMapFinite — a port map has finitely many vertices.
var PortMapFinite = portMapFiniteThm{family.Add(registry.ProofEntry{
	Name: "PortMapFinite",
	Key:  "prop_b77789196873d835",
	Build: family.Theorem(Statement{
		Binders: "∀V:set(num). ∀σ:(prod(num, num) → prod(num, num)).",
		Hypotheses: []string{
			"port_map_on(V, σ)",
		},
		Conclusion: "finite(V)",
	}, func(a *Argument, V *Expr[Set[Nat]], σ *Arrow[dart, dart], mapped Fact) {
		a.Show(
			"finiteness is the first clause of a port map",
			By(mapped, PortMapOnDef.At(V, σ)))
	}),
})}
