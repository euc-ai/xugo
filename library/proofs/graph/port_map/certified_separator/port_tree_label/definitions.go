package port_tree_label

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/registry"
)

var PortChecksDef = portChecksDefThm{family.Define(registry.DefEntry{
	Name:  "PortChecksDef",
	Key:   "prop_36dbe0291e9ca412",
	Deps:  []registry.EntryLike{},
	Const: "port_checks",
	Type: "(num → bool) → " +
		"(prod(num, num) → prod(num, num)) → " +
		"(num → num) → " +
		"num → " +
		"(num → num → (num → num) → (num → num) → (num → num) → bool) → " +
		"(num → num) → " +
		"bool",
	Equations: []string{
		"∀V:set(num). " +
			"∀σ:(prod(num, num) → prod(num, num)). " +
			"∀p:(num → num). " +
			"∀a:num. " +
			"∀t:(num → num → (num → num) → (num → num) → (num → num) → bool). " +
			"∀z:(num → num). " +
			"    port_checks(V, σ, p, a, t, z) ⇔ " +
			"    z ∈ indexed_functions(V, λu:num. 0, λu:num. {j:num | j < a}) ∧ " +
			"    (∀u:num. " +
			"        u ∈ V ⇒ " +
			"        t(p(u), " +
			"            z(u), " +
			"            λi:num. COND(i < 4, snd(σ((u, i))), 0), " +
			"            λi:num. COND(i < 4, p(fst(σ((u, i)))), 0), " +
			"            λi:num. COND(i < 4, z(fst(σ((u, i)))), 0)))",
	},
})}

var PortNamesDef = portNamesDefThm{family.Define(registry.DefEntry{
	Name:  "PortNamesDef",
	Key:   "prop_82c77384effac483",
	Deps:  []registry.EntryLike{},
	Const: "port_names",
	Type:  "(num → bool) → num → (num → num) → bool",
	Equations: []string{
		"∀V:set(num). ∀M:num. ∀p:(num → num). " +
			"    port_names(V, M, p) ⇔ injective_on(V, p) ∧ (∀u:num. u ∈ V ⇒ p(u) < M)",
	},
})}

// PortTreeTestDef — the radius-one test of a spanning-tree label. A label x
// packs five fields in base B: the size of the component in the lowest digit,
// then the name of the root, the depth below the root and the port towards
// the parent, and the subtree total above them. A vertex named a reads its
// own label x, the reverse ports P, the names Q and the labels Z behind its
// four ports; a port is a real edge where the name behind it is not a. The
// test asks that the root's name is the least name seen and a has depth 0
// exactly when it is the root's name; that root and size agree across every
// edge and the depth drops by at most one along it; that the root has port 0
// and size equal to its total; that any other vertex names as parent its
// first port towards depth one less; and that the total is one more than the
// totals behind the ports whose vertex names this vertex as its parent.
var PortTreeTestDef = portTreeTestDefThm{family.Define(registry.DefEntry{
	Name:  "PortTreeTestDef",
	Key:   "prop_49ddafb178978279",
	Deps:  []registry.EntryLike{},
	Const: "port_tree_test",
	Type:  "num → num → num → (num → num) → (num → num) → (num → num) → bool",
	Equations: []string{
		"∀B a x:num. ∀P Q Z:(num → num). " +
			"    port_tree_test(B, a, x, P, Q, Z) ⇔ " +
			"    «root»(x) ≤ a ∧ " +
			"    («depth»(x) = 0 ⇔ a = «root»(x)) ∧ " +
			"    (∀i:num. " +
			"        i < 4 ∧ Q(i) ≠ a ⇒ " +
			"        «root»(Z(i)) = «root»(x) ∧ rem(Z(i), B) = rem(x, B) ∧ «depth»(x) ≤ «depth»(Z(i)) + 1) ∧ " +
			"    («depth»(x) = 0 ⇒ «port»(x) = 0 ∧ rem(x, B) = «total»(x)) ∧ " +
			"    (0 < «depth»(x) ⇒ " +
			"        «port»(x) < 4 ∧ " +
			"        Q(«port»(x)) ≠ a ∧ " +
			"        «depth»(Z(«port»(x))) + 1 = «depth»(x) ∧ " +
			"        (∀i:num. i < «port»(x) ∧ Q(i) ≠ a ⇒ «depth»(Z(i)) + 1 ≠ «depth»(x))) ∧ " +
			"    «total»(x) = " +
			"    1 + " +
			"    sum({i:num | i < 4}, " +
			"        λi:num. " +
			"            COND(Q(i) ≠ a ∧ «depth»(Z(i)) = «depth»(x) + 1 ∧ «port»(Z(i)) = P(i), " +
			"                «total»(Z(i)), " +
			"                0))",
	},
})}

// PortChildDef — port i of a vertex labelled x leads one level down: the label Z(i) behind it is
// one level deeper than x and names the reverse port P(i) as its parent port.
var PortChildDef = portChildDefThm{family.Define(registry.DefEntry{
	Name:  "PortChildDef",
	Key:   "prop_1bafd3abb37fa5f3",
	Deps:  []registry.EntryLike{},
	Const: "port_child",
	Type:  "num → num → (num → num) → (num → num) → num → bool",
	Equations: []string{
		"∀B x:num. ∀P Z:(num → num). ∀i:num. " +
			"    port_child(B, x, P, Z, i) ⇔ «depth»(Z(i)) = «depth»(x) + 1 ∧ «port»(Z(i)) = P(i)",
	},
})}

// PortPassesDef — a vertex named a with label x, reading the reverse ports P, the names Q and the
// labels Z behind its ports, passes the test t: the test reads the three rows cut off at the four
// ports, as the checks hand them over.
var PortPassesDef = portPassesDefThm{family.Define(registry.DefEntry{
	Name:  "PortPassesDef",
	Key:   "prop_6ccaee7e1bf0cfce",
	Deps:  []registry.EntryLike{},
	Const: "port_passes",
	Type: "(num → num → (num → num) → (num → num) → (num → num) → bool) → " +
		"num → " +
		"num → " +
		"(num → num) → " +
		"(num → num) → " +
		"(num → num) → " +
		"bool",
	Equations: []string{
		"∀t:(num → num → (num → num) → (num → num) → (num → num) → bool). ∀a x:num. ∀P Q Z:(num → num). " +
			"    port_passes(t, a, x, P, Q, Z) ⇔ " +
			"    t(a, " +
			"        x, " +
			"        λi:num. COND(i < 4, P(i), 0), " +
			"        λi:num. COND(i < 4, Q(i), 0), " +
			"        λi:num. COND(i < 4, Z(i), 0))",
	},
})}

// PortChecksPasses — a labeling passes the checks of a test exactly when it labels V below the
// alphabet bound and every vertex of V passes the test on what it reads at its four ports.
var PortChecksPasses = portChecksPassesThm{family.Add(registry.ProofEntry{
	Name: "PortChecksPasses",
	Key:  "prop_89e8280ab4ef54fc",
	Build: family.Theorem(Statement{
		Binders: "∀V:set(num). " +
			"∀σ:(prod(num, num) → prod(num, num)). " +
			"∀p:(num → num). " +
			"∀a:num. " +
			"∀t:(num → num → (num → num) → (num → num) → (num → num) → bool). " +
			"∀z:(num → num).",
		Conclusion: "port_checks(V, σ, p, a, t, z) ⇔ " +
			"z ∈ indexed_functions(V, λu:num. 0, λu:num. {j:num | j < a}) ∧ " +
			"(∀u:num. " +
			"    u ∈ V ⇒ " +
			"    port_passes(t, " +
			"        p(u), " +
			"        z(u), " +
			"        λi:num. snd(σ((u, i))), " +
			"        λi:num. p(«far»(u, i)), " +
			"        λi:num. z(«far»(u, i))))",
	}, func(
		arg *Argument,
		V *Expr[Set[Nat]],
		σ *Arrow[portDart, portDart],
		p *Arrow[Nat, Nat],
		a *Expr[Nat],
		t Term,
		z *Arrow[Nat, Nat],
	) {
		arg.Show(
			"both sides hand the test the rows cut off at the four ports",
			Simp(Fwd(PortPassesDef)),
			By(PortChecksDef))
	}),
})}

// PortNamesOnVertices — whether a naming is one-to-one and below M is read on the vertices alone:
// two namings that agree on V are both distinct names below M or neither is.
var PortNamesOnVertices = portNamesOnVerticesThm{family.Add(registry.ProofEntry{
	Name: "PortNamesOnVertices",
	Key:  "prop_fe66136a10356fc0",
	Build: family.Theorem(Statement{
		Binders: "∀V:set(num). ∀M:num. ∀p q:(num → num).",
		Hypotheses: []string{
			"∀u:num. u ∈ V ⇒ p(u) = q(u)",
		},
		Conclusion: "port_names(V, M, p) ⇔ port_names(V, M, q)",
	}, func(
		a *Argument,
		V *Expr[Set[Nat]],
		M *Expr[Nat],
		p, q *Arrow[Nat, Nat],
		agree Fact,
	) {
		a.Do(Simp(Fwd(PortNamesDef), Fwd(functions.InjectiveOnDef)))
		a.Iff()
		a.Forward(
			"distinct names below M read through p are distinct names below M read through q",
			func(b *Argument, named Fact) {
				b.Show(
					"the namings agree on V",
					By(named, agree))
			})
		a.Backward(
			"and back",
			func(b *Argument, named Fact) {
				b.Show(
					"the namings agree on V",
					By(named, agree))
			})
	}),
})}
