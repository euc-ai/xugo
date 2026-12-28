package panel_certificate

import (
	"github.com/euc-ai/xugo/library/registry"
)

// PanelLabelDef — the panel label of a vertex v: its name p(v) plus M times the number whose base
// n + 1 digit at port j sums the indices plus one of the terminals b(i) at the dart (v, j).
var PanelLabelDef = panelLabelDefThm{family.Define(registry.DefEntry{
	Name:  "PanelLabelDef",
	Key:   "prop_b4384304e30740e1",
	Deps:  []registry.EntryLike{},
	Const: "panel_label",
	Type:  "num → num → (num → prod(num, num)) → (num → num) → num → num",
	Equations: []string{
		"∀M n:num. ∀b:(num → prod(num, num)). ∀p:(num → num). ∀v:num. " +
			"    panel_label(M, n, b, p, v) = " +
			"    p(v) + " +
			"    M * " +
			"    nat_sum({j:num | j < 4}, " +
			"        λj:num. (n + 1) ^ j * nat_sum({i:num | i < n ∧ b(i) = (v, j)}, λi:num. i + 1))",
	},
})}

// PortRootedTestDef — the rooted test over names q of the panel labels: a vertex labelled a whose
// label y passes the tree test on the names, holds the first terminal where its depth is 0, and
// reads its own label behind the port of each of its terminals, at the same port.
var PortRootedTestDef = portRootedTestDefThm{family.Define(registry.DefEntry{
	Name:  "PortRootedTestDef",
	Key:   "prop_7c3d8a65c47ccad7",
	Deps:  []registry.EntryLike{},
	Const: "port_rooted_test",
	Type: "num → " +
		"num → " +
		"num → " +
		"(num → num) → " +
		"num → " +
		"num → " +
		"(num → num) → " +
		"(num → num) → " +
		"(num → num) → " +
		"bool",
	Equations: []string{
		"∀M n B:num. ∀q:(num → num). ∀a y:num. ∀P Q Z:(num → num). " +
			"    port_rooted_test(M, n, B, q, a, y, P, Q, Z) ⇔ " +
			"    port_tree_test(B, q(a), y, P, λi:num. q(Q(i)), Z) ∧ " +
			"    («depth»(y) = 0 ⇒ «first»(a)) ∧ " +
			"    (∀k:num. k < 4 ∧ «digit»(a, k) ≠ 0 ⇒ Q(k) = a ∧ P(k) = k)",
	},
})}

// PortTestLocalDef — a radius-one test reads the rows behind the ports only at the four ports: two
// readings that agree there pass it together.
var PortTestLocalDef = portTestLocalDefThm{family.Define(registry.DefEntry{
	Name:  "PortTestLocalDef",
	Key:   "prop_2001c38f18ef7862",
	Deps:  []registry.EntryLike{},
	Const: "port_test_local",
	Type:  "(num → num → (num → num) → (num → num) → (num → num) → bool) → bool",
	Equations: []string{
		"∀t:(num → num → (num → num) → (num → num) → (num → num) → bool). " +
			"    port_test_local(t) ⇔ " +
			"    (∀a x:num. ∀P Q Z P' Q' Z':(num → num). " +
			"        (∀i:num. i < 4 ⇒ P'(i) = P(i) ∧ Q'(i) = Q(i) ∧ Z'(i) = Z(i)) ∧ t(a, x, P, Q, Z) ⇒ " +
			"        t(a, x, P', Q', Z'))",
	},
})}

// PortMarkedDef — the marks ρ list the n terminals b: terminal i sits at port 0 of a vertex of V
// marked i + 1, and every marked vertex of V carries a terminal at port 0.
var PortMarkedDef = portMarkedDefThm{family.Define(registry.DefEntry{
	Name:  "PortMarkedDef",
	Key:   "prop_96bde9ffeec2fd78",
	Deps:  []registry.EntryLike{},
	Const: "port_marked",
	Type:  "set(num) → num → (num → num) → (num → prod(num, num)) → bool",
	Equations: []string{
		"∀V:set(num). ∀n:num. ∀ρ:(num → num). ∀b:(num → prod(num, num)). " +
			"    port_marked(V, n, ρ, b) ⇔ " +
			"    (∀i:num. i < n ⇒ fst(b(i)) ∈ V ∧ ρ(fst(b(i))) = i + 1 ∧ snd(b(i)) = 0) ∧ " +
			"    (∀v:num. v ∈ V ∧ ρ(v) ≠ 0 ⇒ ∃i:num. i < n ∧ b(i) = (v, 0))",
	},
})}

// PortPanelDef — a panel: a port map whose marks ρ list n terminals that make it a patch and a
// disk.
var PortPanelDef = portPanelDefThm{family.Define(registry.DefEntry{
	Name: "PortPanelDef",
	Key:  "prop_ea8c939afa1ab44d",
	Deps: []registry.EntryLike{
		PortMarkedDef,
	},
	Const: "port_panel",
	Type:  "set(num) → (prod(num, num) → prod(num, num)) → num → (num → num) → bool",
	Equations: []string{
		"∀V:set(num). ∀σ:(prod(num, num) → prod(num, num)). ∀n:num. ∀ρ:(num → num). " +
			"    port_panel(V, σ, n, ρ) ⇔ " +
			"    ∃b:(num → prod(num, num)). " +
			"        port_marked(V, n, ρ, b) ∧ port_patch(V, σ, n, b) ∧ port_disk(V, σ, n, b)",
	},
})}
