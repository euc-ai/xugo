package panel_naming

import (
	"github.com/euc-ai/xugo/library/registry"
)

// PortNameTestDef — the naming test. A vertex of mark a reads its label x and, behind its four
// ports, the reverse ports P and the labels Z; a label packs in base B the count of marked
// vertices of its subtree, the name (the root field), the depth, the parent port and the size of
// its subtree. The test asks for a mark at most n and a name below M; for the depth to drop by at
// most one across a port; at the mark 1 for depth, port and name 0 and the count n; elsewhere for
// the parent port to be the first port one level up; for the size and the count to add those of
// the ports leading one level down (port_child); for the name behind such a port to be this name
// plus the start of the port, one past the sizes behind the earlier such ports; and at a marked
// vertex for port 0 to read, behind it at port 0, the vertex's own name. The marks Q behind the
// ports are not read.
var PortNameTestDef = portNameTestDefThm{family.Define(registry.DefEntry{
	Name:  "PortNameTestDef",
	Key:   "prop_d525af460cc77539",
	Deps:  []registry.EntryLike{},
	Const: "port_name_test",
	Type:  "num → num → num → num → num → (num → num) → (num → num) → (num → num) → bool",
	Equations: []string{
		"∀M n B a x:num. ∀P Q Z:(num → num). " +
			"    port_name_test(M, n, B, a, x, P, Q, Z) ⇔ " +
			"    a ≤ n ∧ " +
			"    «root»(x) < M ∧ " +
			"    (∀i:num. i < 4 ⇒ «depth»(x) ≤ «depth»(Z(i)) + 1) ∧ " +
			"    (a = 1 ⇒ «depth»(x) = 0 ∧ «port»(x) = 0 ∧ «root»(x) = 0 ∧ rem(x, B) = n) ∧ " +
			"    (a ≠ 1 ⇒ " +
			"        «port»(x) < 4 ∧ " +
			"        «depth»(Z(«port»(x))) + 1 = «depth»(x) ∧ " +
			"        (∀i:num. i < «port»(x) ⇒ «depth»(Z(i)) + 1 ≠ «depth»(x))) ∧ " +
			"    «total»(x) = «start»(x, P, Z, 4) ∧ " +
			"    rem(x, B) = " +
			"    COND(a = 0, 0, 1) + " +
			"    nat_sum({i:num | i < 4}, λi:num. COND(port_child(B, x, P, Z, i), rem(Z(i), B), 0)) ∧ " +
			"    (∀i:num. " +
			"        i < 4 ∧ port_child(B, x, P, Z, i) ⇒ «root»(Z(i)) = «root»(x) + «start»(x, P, Z, i)) ∧ " +
			"    (a ≠ 0 ⇒ P(0) = 0 ∧ «root»(Z(0)) = «root»(x))",
	},
})}
