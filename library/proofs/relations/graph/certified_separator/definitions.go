package certified_separator

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/registry"
)

var PortMultiplicityDef = portMultiplicityDefThm{family.Define(registry.DefEntry{
	Name:  "PortMultiplicityDef",
	Key:   "prop_704a0dff57346a78",
	Deps:  []registry.EntryLike{},
	Const: "port_multiplicity",
	Type:  "(num → bool) → (prod(num, num) → prod(num, num)) → (num → num) → num → num → num",
	Equations: []string{
		"∀V:(num → bool). ∀σ:(prod(num, num) → prod(num, num)). ∀p:(num → num). ∀i:num. ∀j:num. " +
			"    port_multiplicity(V, σ, p, i, j) = " +
			"    card({d:prod(num, num) | d ∈ port_darts(V) ∧ p(fst(d)) = i ∧ p(fst(σ(d))) = j})",
	},
})}

var PortLoadDef = portLoadDefThm{family.Define(registry.DefEntry{
	Name: "PortLoadDef",
	Key:  "prop_1ae99136bee5fb61",
	Deps: []registry.EntryLike{
		PortMultiplicityDef,
	},
	Const: "port_load",
	Type:  "(num → bool) → (prod(num, num) → prod(num, num)) → (num → num) → num → num → num",
	Equations: []string{
		"∀V:set(num). ∀σ:(prod(num, num) → prod(num, num)). ∀p:(num → num). ∀Q:num. ∀i:num. " +
			"    port_load(V, σ, p, Q, i) = " +
			"    card({v:num | v ∈ V ∧ p(v) = i}) + " +
			"    Q * nat_sum(image(p, V) ∖ {i}, port_multiplicity(V, σ, p, i))",
	},
})}

var PortCandidatesDef = portCandidatesDefThm{family.Define(registry.DefEntry{
	Name: "PortCandidatesDef",
	Key:  "prop_f7594297cca6f60",
	Deps: []registry.EntryLike{
		PortLoadDef,
		PortMultiplicityDef,
	},
	Const: "port_candidates",
	Type: "(num → bool) → " +
		"(prod(num, num) → prod(num, num)) → " +
		"(num → num) → " +
		"num → " +
		"(num → num) → " +
		"num → " +
		"(num → bool)",
	Equations: []string{
		"∀V:(num → bool). " +
			"∀σ:(prod(num, num) → prod(num, num)). " +
			"∀p:(num → num). " +
			"∀Q:num. " +
			"∀f:(num → num). " +
			"∀i:num. " +
			"    port_candidates(V, σ, p, Q, f, i) = " +
			"    {j:num | " +
			"        j ∈ image(p, V) ∧ " +
			"        f(j) = j ∧ " +
			"        (port_load(V, σ, p, Q, i) < port_load(V, σ, p, Q, j) ∨ " +
			"            (port_load(V, σ, p, Q, i) = port_load(V, σ, p, Q, j) ∧ j < i)) ∧ " +
			"        port_load(V, σ, p, Q, i) < 1024 * Q * port_multiplicity(V, σ, p, i, j)}",
	},
})}

var PortMergeDef = portMergeDefThm{family.Define(registry.DefEntry{
	Name: "PortMergeDef",
	Key:  "prop_e032ee7079af64",
	Deps: []registry.EntryLike{
		PortCandidatesDef,
	},
	Const: "port_merge",
	Type: "(num → bool) → " +
		"(prod(num, num) → prod(num, num)) → " +
		"(num → num) → " +
		"num → " +
		"(num → num) → " +
		"bool",
	Equations: []string{
		"∀V:(num → bool). ∀σ:(prod(num, num) → prod(num, num)). ∀p:(num → num). ∀Q:num. ∀f:(num → num). " +
			"    port_merge(V, σ, p, Q, f) ⇔ " +
			"    ∀i:num. " +
			"        f(i) = " +
			"        COND(i ∈ image(p, V) ∧ port_candidates(V, σ, p, Q, f, i) ≠ ∅, " +
			"            εj:num. " +
			"                j ∈ port_candidates(V, σ, p, Q, f, i) ∧ " +
			"                (∀h:num. h ∈ port_candidates(V, σ, p, Q, f, i) ⇒ j ≤ h), " +
			"            i)",
	},
})}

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

var PortSchemeDef = portSchemeDefThm{family.Define(registry.DefEntry{
	Name: "PortSchemeDef",
	Key:  "prop_dbd94f092a509df0",
	Deps: []registry.EntryLike{
		PortChecksDef,
		PortNamesDef,
	},
	Const: "port_scheme",
	Type: "num → " +
		"num → " +
		"num → " +
		"num → " +
		"(num → num → (num → num) → (num → num) → (num → num) → bool) → " +
		"(num → num) → " +
		"bool",
	Equations: []string{
		"∀a:num. " +
			"∀K:num. " +
			"∀M:num. " +
			"∀A:num. " +
			"∀t:(num → num → (num → num) → (num → num) → (num → num) → bool). " +
			"∀r:(num → num). " +
			"    port_scheme(a, K, M, A, t, r) ⇔ " +
			"    ∀V:set(num). ∀σ:(prod(num, num) → prod(num, num)). ∀p:(num → num). " +
			"        port_map_on(V, σ) ∧ port_names(V, M, p) ⇒ " +
			"        (∃!z:(num → num). port_checks(V, σ, p, A, t, z)) ∧ " +
			"        (∀z:(num → num). " +
			"            port_checks(V, σ, p, A, t, z) ⇒ " +
			"            port_clusters(V, σ, λu:num. r(z(u))) ∧ " +
			"            (∀u:num. " +
			"                u ∈ V ⇒ " +
			"                (∃v:num. v ∈ V ∧ p(v) = r(z(u)) ∧ r(z(v)) = r(z(u))) ∧ " +
			"                card({v:num | v ∈ V ∧ r(z(v)) = r(z(u))}) ≤ K) ∧ " +
			"            (∀k:num. " +
			"                port_sparse(V, σ, k) ⇒ a * port_cross(V, σ, λu:num. r(z(u))) ≤ card(V) + K * k))",
	},
})}

var PortTestInputDef = portTestInputDefThm{family.Define(registry.DefEntry{
	Name:  "PortTestInputDef",
	Key:   "prop_d4c4224e94a71228",
	Deps:  []registry.EntryLike{},
	Const: "port_test_input",
	Type:  "num → num → num → (num → num) → (num → num) → (num → num) → num",
	Equations: []string{
		"∀d:num. ∀p:num. ∀z:num. ∀u:(num → num). ∀v:(num → num). ∀w:(num → num). " +
			"    port_test_input(d, p, z, u, v, w) = " +
			"    p + " +
			"    2 ^ d * z + " +
			"    nat_sum({i:num | i < 4}, " +
			"        λi:num. 2 ^ (2 * d + (2 * d + 2) * i) * (u(i) + 4 * (v(i) + 2 ^ d * w(i))))",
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
	Abbrev: Abbrev{
		{Name: "root", Text: "λy:num. rem(div(y, B), B)"},
		{Name: "depth", Text: "λy:num. rem(div(div(y, B), B), B)"},
		{Name: "port", Text: "λy:num. rem(div(div(div(y, B), B), B), B)"},
		{Name: "total", Text: "λy:num. div(div(div(div(y, B), B), B), B)"},
	},
})}
