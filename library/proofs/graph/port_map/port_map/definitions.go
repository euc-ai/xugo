package port_map

import (
	"github.com/euc-ai/xugo/library/registry"
)

var PortDartsDef = portDartsDefThm{family.Define(registry.DefEntry{
	Name:  "PortDartsDef",
	Key:   "prop_6677ac2638011e78",
	Deps:  []registry.EntryLike{},
	Const: "port_darts",
	Type:  "(num → bool) → (prod(num, num) → bool)",
	Equations: []string{
		"∀V:(num → bool). port_darts(V) = set_cross(V, {i:num | i < 4})",
	},
})}

var PortMapOnDef = portMapOnDefThm{family.Define(registry.DefEntry{
	Name: "PortMapOnDef",
	Key:  "prop_6bfd79d2115d7a8c",
	Deps: []registry.EntryLike{
		PortDartsDef,
	},
	Const: "port_map_on",
	Type:  "(num → bool) → (prod(num, num) → prod(num, num)) → bool",
	Equations: []string{
		"∀V:(num → bool). ∀σ:(prod(num, num) → prod(num, num)). " +
			"    port_map_on(V, σ) ⇔ " +
			"    finite(V) ∧ " +
			"    (∀d:prod(num, num). d ∉ port_darts(V) ⇒ σ(d) = d) ∧ " +
			"    (∀d:prod(num, num). d ∈ port_darts(V) ⇒ σ(d) ∈ port_darts(V) ∧ σ(σ(d)) = d)",
	},
})}

var PortOpenDef = portOpenDefThm{family.Define(registry.DefEntry{
	Name: "PortOpenDef",
	Key:  "prop_ee16ee763905ecf1",
	Deps: []registry.EntryLike{
		PortDartsDef,
	},
	Const: "port_open",
	Type:  "(num → bool) → (prod(num, num) → prod(num, num)) → (prod(num, num) → bool)",
	Equations: []string{
		"∀V:(num → bool). ∀σ:(prod(num, num) → prod(num, num)). " +
			"    port_open(V, σ) = {d:prod(num, num) | d ∈ port_darts(V) ∧ σ(d) = d}",
	},
})}

var PortStepDef = portStepDefThm{family.Define(registry.DefEntry{
	Name:  "PortStepDef",
	Key:   "prop_bfe3a9a76858d7c8",
	Deps:  []registry.EntryLike{},
	Const: "port_step",
	Type:  "(prod(num, num) → prod(num, num)) → num → num → bool",
	Equations: []string{
		"∀σ:(prod(num, num) → prod(num, num)). ∀u:num. ∀v:num. " +
			"    port_step(σ, u, v) ⇔ ∃i:num. i < 4 ∧ fst(σ((u, i))) = v",
	},
})}

var PortSimpleDef = portSimpleDefThm{family.Define(registry.DefEntry{
	Name: "PortSimpleDef",
	Key:  "prop_b8731921d9635e51",
	Deps: []registry.EntryLike{
		PortStepDef,
	},
	Const: "port_simple",
	Type:  "(prod(num, num) → prod(num, num)) → num → num → bool",
	Equations: []string{
		"∀σ:(prod(num, num) → prod(num, num)). ∀u:num. ∀v:num. " +
			"    port_simple(σ, u, v) ⇔ u ≠ v ∧ port_step(σ, u, v)",
	},
})}

var PortClustersDef = portClustersDefThm{family.Define(registry.DefEntry{
	Name: "PortClustersDef",
	Key:  "prop_957c781b26c83ea2",
	Deps: []registry.EntryLike{
		PortSimpleDef,
	},
	Const: "port_clusters",
	Type:  "(num → bool) → (prod(num, num) → prod(num, num)) → (num → num) → bool",
	Equations: []string{
		"∀V:set(num). ∀σ:(prod(num, num) → prod(num, num)). ∀p:(num → num). " +
			"    port_clusters(V, σ, p) ⇔ " +
			"    ∀i:num. i ∈ image(p, V) ⇒ graph_connected({v:num | v ∈ V ∧ p(v) = i}, port_simple(σ))",
	},
})}

var PortCrossDef = portCrossDefThm{family.Define(registry.DefEntry{
	Name: "PortCrossDef",
	Key:  "prop_6d1d11fcf56439bd",
	Deps: []registry.EntryLike{
		PortDartsDef,
	},
	Const: "port_cross",
	Type:  "(num → bool) → (prod(num, num) → prod(num, num)) → (num → num) → num",
	Equations: []string{
		"∀V:(num → bool). ∀σ:(prod(num, num) → prod(num, num)). ∀p:(num → num). " +
			"    port_cross(V, σ, p) = card({d:prod(num, num) | d ∈ port_darts(V) ∧ p(fst(d)) ≠ p(fst(σ(d)))})",
	},
})}

var PortArcsDef = portArcsDefThm{family.Define(registry.DefEntry{
	Name: "PortArcsDef",
	Key:  "prop_ff061f04a8a7aee",
	Deps: []registry.EntryLike{
		PortDartsDef,
	},
	Const: "port_arcs",
	Type: "(num → bool) → " +
		"(prod(num, num) → prod(num, num)) → " +
		"(num → num) → " +
		"(num → bool) → " +
		"(prod(num, num) → bool)",
	Equations: []string{
		"∀V:(num → bool). ∀σ:(prod(num, num) → prod(num, num)). ∀p:(num → num). ∀S:(num → bool). " +
			"    port_arcs(V, σ, p, S) = " +
			"    {a:prod(num, num) | " +
			"        a ∈ set_cross(S, S) ∧ " +
			"        fst(a) ≠ snd(a) ∧ " +
			"        (∃d:prod(num, num). d ∈ port_darts(V) ∧ a = (p(fst(d)), p(fst(σ(d)))))}",
	},
})}

var PortStatesDef = portStatesDefThm{family.Define(registry.DefEntry{
	Name:  "PortStatesDef",
	Key:   "prop_e8ae46d7eb32f735",
	Deps:  []registry.EntryLike{},
	Const: "port_states",
	Type:  "(prod(num, num) → bool) → num → ((prod(num, num) → num) → bool)",
	Equations: []string{
		"∀D:(prod(num, num) → bool). ∀m:num. " +
			"    port_states(D, m) = " +
			"    indexed_functions(D, λd:prod(num, num). 0, λd:prod(num, num). {i:num | i < m})",
	},
})}

var PortContractDef = portContractDefThm{family.Define(registry.DefEntry{
	Name: "PortContractDef",
	Key:  "prop_9426aa4855be3189",
	Deps: []registry.EntryLike{
		PortDartsDef,
		PortStatesDef,
	},
	Const: "port_contract",
	Type: "(num → bool) → " +
		"(prod(num, num) → prod(num, num)) → " +
		"num → " +
		"(num → (num → num) → int) → " +
		"(prod(num, num) → num) → " +
		"int",
	Equations: []string{
		"∀V:(num → bool). " +
			"∀σ:(prod(num, num) → prod(num, num)). " +
			"∀m:num. " +
			"∀w:(num → (num → num) → int). " +
			"∀x:(prod(num, num) → num). " +
			"    port_contract(V, σ, m, w, x) = " +
			"    int_sum({y:prod(num, num) → num | " +
			"            y ∈ port_states(port_darts(V), m) ∧ " +
			"            (∀d:prod(num, num). " +
			"                d ∈ port_darts(V) ⇒ y(d) = y(σ(d)) ∧ (σ(d) = d ⇒ y(d) = x(d)))}, " +
			"        λy:(prod(num, num) → num). " +
			"            int_product(V, λv:num. w(v, λi:num. COND(i < 4, y((v, i)), 0))))",
	},
})}

var PortAreaDef = portAreaDefThm{family.Define(registry.DefEntry{
	Name:  "PortAreaDef",
	Key:   "prop_ca2fecf696d9560a",
	Deps:  []registry.EntryLike{},
	Const: "port_area",
	Type:  "num → (num → real) → (num → real) → real",
	Equations: []string{
		"∀n:num. ∀x:(num → real). ∀y:(num → real). " +
			"    port_area(n, x, y) = " +
			"    real_sum({j:num | j < n}, " +
			"        λj:num. real_sum({i:num | i < j}, λi:num. x(i) * y(j) - y(i) * x(j)))",
	},
})}

var PortFlowDef = portFlowDefThm{family.Define(registry.DefEntry{
	Name: "PortFlowDef",
	Key:  "prop_5f2fd68fdcd50755",
	Deps: []registry.EntryLike{
		PortDartsDef,
	},
	Const: "port_flow",
	Type: "(num → bool) → " +
		"(prod(num, num) → prod(num, num)) → " +
		"(prod(num, num) → bool) → " +
		"(prod(num, num) → real) → " +
		"bool",
	Equations: []string{
		"∀V:set(num). " +
			"∀σ:(prod(num, num) → prod(num, num)). " +
			"∀C:set(prod(num, num)). " +
			"∀x:(prod(num, num) → real). " +
			"    port_flow(V, σ, C, x) ⇔ " +
			"    (∀d:prod(num, num). d ∈ port_darts(V) ∧ d ∉ C ⇒ x(d) = -x(σ(d))) ∧ " +
			"    (∀v:num. v ∈ V ⇒ real_sum({i:num | i < 4}, λi:num. x((v, i))) = &0)",
	},
})}

var PortTotalDef = portTotalDefThm{family.Define(registry.DefEntry{
	Name: "PortTotalDef",
	Key:  "prop_27a0f3ad147e7ab7",
	Deps: []registry.EntryLike{
		PortAreaDef,
	},
	Const: "port_total",
	Type:  "(num → bool) → (prod(num, num) → real) → (prod(num, num) → real) → real",
	Equations: []string{
		"∀V:(num → bool). ∀x:(prod(num, num) → real). ∀y:(prod(num, num) → real). " +
			"    port_total(V, x, y) = real_sum(V, λv:num. port_area(4, λi:num. x((v, i)), λi:num. y((v, i))))",
	},
})}

var PortLimitedDef = portLimitedDefThm{family.Define(registry.DefEntry{
	Name: "PortLimitedDef",
	Key:  "prop_f859c8b3baf24b52",
	Deps: []registry.EntryLike{
		PortDartsDef,
		PortFlowDef,
		PortTotalDef,
	},
	Const: "port_limited",
	Type:  "(num → bool) → (prod(num, num) → prod(num, num)) → num → bool",
	Equations: []string{
		"∀V:(num → bool). ∀σ:(prod(num, num) → prod(num, num)). ∀k:num. " +
			"    port_limited(V, σ, k) ⇔ " +
			"    ∃a:(num → prod(num, num) → real). ∀x y:(prod(num, num) → real). " +
			"        port_flow(V, σ, ∅, x) ∧ " +
			"        port_flow(V, σ, ∅, y) ∧ " +
			"        (∀i:num. i < k ⇒ real_sum(port_darts(V), λd:prod(num, num). a(i, d) * x(d)) = &0) ⇒ " +
			"        port_total(V, x, y) = &0",
	},
})}

var PortBoundaryDef = portBoundaryDefThm{family.Define(registry.DefEntry{
	Name:  "PortBoundaryDef",
	Key:   "prop_9b7819dc0e8c5196",
	Deps:  []registry.EntryLike{},
	Const: "port_boundary",
	Type:  "num → (num → prod(num, num)) → (prod(num, num) → bool)",
	Equations: []string{
		"∀n:num. ∀b:(num → prod(num, num)). port_boundary(n, b) = image(b, {i:num | i < n})",
	},
})}

var PortDiskDef = portDiskDefThm{family.Define(registry.DefEntry{
	Name: "PortDiskDef",
	Key:  "prop_4215227c8c5978bf",
	Deps: []registry.EntryLike{
		PortAreaDef,
		PortBoundaryDef,
		PortFlowDef,
		PortTotalDef,
	},
	Const: "port_disk",
	Type:  "(num → bool) → (prod(num, num) → prod(num, num)) → num → (num → prod(num, num)) → bool",
	Equations: []string{
		"∀V:(num → bool). ∀σ:(prod(num, num) → prod(num, num)). ∀n:num. ∀b:(num → prod(num, num)). " +
			"    port_disk(V, σ, n, b) ⇔ " +
			"    ∀x y:(prod(num, num) → real). " +
			"        port_flow(V, σ, port_boundary(n, b), x) ∧ port_flow(V, σ, port_boundary(n, b), y) ⇒ " +
			"        port_total(V, x, y) = port_area(n, λi:num. x(b(i)), λi:num. y(b(i)))",
	},
})}

var PortLiftDef = portLiftDefThm{family.Define(registry.DefEntry{
	Name:  "PortLiftDef",
	Key:   "prop_2f0ffeaac273a1ec",
	Deps:  []registry.EntryLike{},
	Const: "port_lift",
	Type:  "num → (prod(num, num) → num → real) → (num → real) → prod(num, num) → real",
	Equations: []string{
		"∀n:num. ∀a:(prod(num, num) → num → real). ∀x:(num → real). ∀d:prod(num, num). " +
			"    port_lift(n, a, x, d) = real_sum({i:num | i < n}, λi:num. a(d, i) * x(i))",
	},
})}

var PortRotDef = portRotDefThm{family.Define(registry.DefEntry{
	Name:  "PortRotDef",
	Key:   "prop_3424ff546e5ed44a",
	Deps:  []registry.EntryLike{},
	Const: "port_rot",
	Type:  "prod(num, num) → prod(num, num)",
	Equations: []string{
		"∀d:prod(num, num). port_rot(d) = (fst(d), rem(snd(d) + 1, 4))",
	},
})}

var PortRunDef = portRunDefThm{family.Define(registry.DefEntry{
	Name: "PortRunDef",
	Key:  "prop_773b8d5d6f91dbfd",
	Deps: []registry.EntryLike{
		PortRotDef,
	},
	Const: "port_run",
	Type: "(prod(num, num) → prod(num, num)) → " +
		"(prod(num, num) → bool) → " +
		"prod(num, num) → " +
		"prod(num, num) → " +
		"bool",
	Equations: []string{
		"∀σ:(prod(num, num) → prod(num, num)). " +
			"∀C:set(prod(num, num)). " +
			"∀d:prod(num, num). " +
			"∀e:prod(num, num). " +
			"    port_run(σ, C, d, e) ⇔ " +
			"    reflexive_transitive_closure(λu:prod(num, num). λv:prod(num, num). " +
			"            (snd(u) < 4 ∧ u ∉ C ∧ port_rot(σ(u)) = v) ∨ " +
			"            (snd(v) < 4 ∧ v ∉ C ∧ port_rot(σ(v)) = u), " +
			"        d, " +
			"        e)",
	},
})}

var PortRunsDef = portRunsDefThm{family.Define(registry.DefEntry{
	Name: "PortRunsDef",
	Key:  "prop_1c33ebbc9178327",
	Deps: []registry.EntryLike{
		PortBoundaryDef,
		PortDartsDef,
		PortRunDef,
	},
	Const: "port_runs",
	Type: "(num → bool) → " +
		"(prod(num, num) → prod(num, num)) → " +
		"num → " +
		"(num → prod(num, num)) → " +
		"((prod(num, num) → bool) → bool)",
	Equations: []string{
		"∀V:(num → bool). ∀σ:(prod(num, num) → prod(num, num)). ∀n:num. ∀b:(num → prod(num, num)). " +
			"    port_runs(V, σ, n, b) = " +
			"    image(λd:prod(num, num). " +
			"            {e:prod(num, num) | e ∈ port_darts(V) ∧ port_run(σ, port_boundary(n, b), d, e)}, " +
			"        port_darts(V))",
	},
})}

var PortSparseDef = portSparseDefThm{family.Define(registry.DefEntry{
	Name: "PortSparseDef",
	Key:  "prop_af410a46ba5f650",
	Deps: []registry.EntryLike{
		PortArcsDef,
		PortClustersDef,
	},
	Const: "port_sparse",
	Type:  "(num → bool) → (prod(num, num) → prod(num, num)) → num → bool",
	Equations: []string{
		"∀V:(num → bool). ∀σ:(prod(num, num) → prod(num, num)). ∀k:num. " +
			"    port_sparse(V, σ, k) ⇔ " +
			"    ∀p:(num → num). ∀S:set(num). " +
			"        port_clusters(V, σ, p) ∧ S ⊆ image(p, V) ⇒ " +
			"        card(port_arcs(V, σ, p, S)) ≤ 200 * (card(S) + k)",
	},
})}

var PortNeighboursDef = portNeighboursDefThm{family.Define(registry.DefEntry{
	Name:  "PortNeighboursDef",
	Key:   "prop_eca978cdd98ad2fe",
	Deps:  []registry.EntryLike{},
	Const: "port_neighbours",
	Type:  "(prod(num, num) → bool) → num → (num → bool)",
	Equations: []string{
		"∀A:set(prod(num, num)). ∀v:num. port_neighbours(A, v) = {u:num | (v, u) ∈ A}",
	},
})}

var PortRowFlowDef = portRowFlowDefThm{family.Define(registry.DefEntry{
	Name: "PortRowFlowDef",
	Key:  "prop_e7166e1fa6b9c54d",
	Deps: []registry.EntryLike{
		PortNeighboursDef,
	},
	Const: "port_row_flow",
	Type:  "(num → bool) → (prod(num, num) → bool) → (prod(num, num) → real) → bool",
	Equations: []string{
		"∀S:set(num). ∀A:set(prod(num, num)). ∀x:(prod(num, num) → real). " +
			"    port_row_flow(S, A, x) ⇔ " +
			"    (∀u v:num. (u, v) ∈ A ⇒ x((u, v)) = -x((v, u))) ∧ " +
			"    (∀u:num. u ∈ S ⇒ real_sum(port_neighbours(A, u), λv:num. x((u, v))) = &0)",
	},
})}

var PortRowsDef = portRowsDefThm{family.Define(registry.DefEntry{
	Name: "PortRowsDef",
	Key:  "prop_61f8d45c52b3703a",
	Deps: []registry.EntryLike{
		PortAreaDef,
		PortNeighboursDef,
		PortRowFlowDef,
	},
	Const: "port_rows",
	Type:  "(num → bool) → (prod(num, num) → bool) → num → (num → num → num) → bool",
	Equations: []string{
		"∀S:set(num). ∀A:(prod(num, num) → bool). ∀k:num. ∀r:(num → num → num). " +
			"    port_rows(S, A, k, r) ⇔ " +
			"    (∀u:num. " +
			"        u ∈ S ⇒ " +
			"        image(r(u), {i:num | i < card(port_neighbours(A, u))}) = port_neighbours(A, u)) ∧ " +
			"    (∃a:(num → prod(num, num) → real). ∀x y:(prod(num, num) → real). " +
			"        port_row_flow(S, A, x) ∧ " +
			"        port_row_flow(S, A, y) ∧ " +
			"        (∀i:num. i < k ⇒ real_sum(A, λd:prod(num, num). a(i, d) * x(d)) = &0) ⇒ " +
			"        real_sum(S, " +
			"            λu:num. " +
			"                port_area(card(port_neighbours(A, u)), " +
			"                    λi:num. x((u, r(u, i))), " +
			"                    λi:num. y((u, r(u, i))))) = " +
			"        &0)",
	},
})}

var PortDegreesOfFreedomDef = portDegreesOfFreedomDefThm{family.Define(registry.DefEntry{
	Name: "PortDegreesOfFreedomDef",
	Key:  "prop_2c58318613b9c961",
	Deps: []registry.EntryLike{
		PortDartsDef,
	},
	Const: "port_degrees_of_freedom",
	Type:  "(num → bool) → ((prod(num, num) → real) → bool) → num → bool",
	Equations: []string{
		"∀V:(num → bool). ∀P:((prod(num, num) → real) → bool). ∀n:num. " +
			"    port_degrees_of_freedom(V, P, n) ⇔ " +
			"    ∃B:set(prod(num, num)). " +
			"        B ⊆ port_darts(V) ∧ " +
			"        card(B) = n ∧ " +
			"        (∀t:(prod(num, num) → real). ∃x:(prod(num, num) → real). " +
			"            P(x) ∧ " +
			"            (∀d:prod(num, num). d ∈ B ⇒ x(d) = t(d)) ∧ " +
			"            (∀y:(prod(num, num) → real). " +
			"                P(y) ∧ (∀d:prod(num, num). d ∈ B ⇒ y(d) = t(d)) ⇒ " +
			"                ∀d:prod(num, num). d ∈ port_darts(V) ⇒ x(d) = y(d)))",
	},
})}

var CornerGradientDef = cornerGradientDefThm{family.Define(registry.DefEntry{
	Name: "CornerGradientDef",
	Key:  "prop_7c41aef0db0a2d09",
	Deps: []registry.EntryLike{
		PortBoundaryDef,
		PortDartsDef,
		PortRotDef,
		PortRunDef,
	},
	Const: "corner_gradient",
	Type: "(num → bool) → " +
		"(prod(num, num) → prod(num, num)) → " +
		"num → " +
		"(num → prod(num, num)) → " +
		"(prod(num, num) → real) → " +
		"bool",
	Equations: []string{
		"∀V:(num → bool). " +
			"∀σ:(prod(num, num) → prod(num, num)). " +
			"∀n:num. " +
			"∀b:(num → prod(num, num)). " +
			"∀x:(prod(num, num) → real). " +
			"    corner_gradient(V, σ, n, b, x) ⇔ " +
			"    ∃f:(prod(num, num) → real). " +
			"        (∀d e:prod(num, num). " +
			"            d ∈ port_darts(V) ∧ e ∈ port_darts(V) ∧ port_run(σ, port_boundary(n, b), d, e) ⇒ " +
			"            f(d) = f(e)) ∧ " +
			"        (∀d:prod(num, num). d ∈ port_darts(V) ⇒ x(d) = f(port_rot(d)) - f(d))",
	},
})}

var PortInternalDef = portInternalDefThm{family.Define(registry.DefEntry{
	Name: "PortInternalDef",
	Key:  "prop_b907fa21eb2aa37f",
	Deps: []registry.EntryLike{
		PortDartsDef,
	},
	Const: "port_internal",
	Type:  "(num → bool) → (prod(num, num) → prod(num, num)) → prod(num, num) → prod(num, num)",
	Equations: []string{
		"∀U:(num → bool). ∀σ:(prod(num, num) → prod(num, num)). ∀d:prod(num, num). " +
			"    port_internal(U, σ, d) = COND(d ∈ port_darts(U) ∧ σ(d) ∈ port_darts(U), σ(d), d)",
	},
})}

// PortPatchDef — a patch: a connected four-port map with n > 0 terminals, b
// marking n distinct open darts in order.
var PortPatchDef = portPatchDefThm{family.Define(registry.DefEntry{
	Name: "PortPatchDef",
	Key:  "prop_f5ea6b7dd44f3e59",
	Deps: []registry.EntryLike{
		PortMapOnDef,
		PortSimpleDef,
		PortBoundaryDef,
		PortOpenDef,
	},
	Const: "port_patch",
	Type:  "(num → bool) → (prod(num, num) → prod(num, num)) → num → (num → prod(num, num)) → bool",
	Equations: []string{
		"∀V:(num → bool). ∀σ:(prod(num, num) → prod(num, num)). ∀n:num. ∀b:(num → prod(num, num)). " +
			"    port_patch(V, σ, n, b) ⇔ " +
			"    port_map_on(V, σ) ∧ " +
			"    graph_connected(V, port_simple(σ)) ∧ " +
			"    0 < n ∧ " +
			"    injective_on({i:num | i < n}, b) ∧ " +
			"    port_boundary(n, b) ⊆ port_open(V, σ)",
	},
})}

// PortWindowDef — a window: a four-port map on V with k stubs, c listing them once each among the
// open darts. A patch is a connected window with a stub (PortPatchWindow).
var PortWindowDef = portWindowDefThm{family.Define(registry.DefEntry{
	Name: "PortWindowDef",
	Key:  "prop_647bfd9fb1b3dca0",
	Deps: []registry.EntryLike{
		PortMapOnDef,
		PortBoundaryDef,
		PortOpenDef,
	},
	Const: "port_window",
	Type:  "(num → bool) → (prod(num, num) → prod(num, num)) → num → (num → prod(num, num)) → bool",
	Equations: []string{
		"∀V:set(num). ∀σ:(prod(num, num) → prod(num, num)). ∀k:num. ∀c:(num → prod(num, num)). " +
			"    port_window(V, σ, k, c) ⇔ " +
			"    port_map_on(V, σ) ∧ injective_on({i:num | i < k}, c) ∧ port_boundary(k, c) ⊆ port_open(V, σ)",
	},
})}

// PortLiftsDef — W lifts along c, cut at C: every pair of lists x, y of k values summing to zero is
// taken by two flows of W cut at C, at the darts c(i), with the area of the lists for their total.
var PortLiftsDef = portLiftsDefThm{family.Define(registry.DefEntry{
	Name: "PortLiftsDef",
	Key:  "prop_f1d15cc031501fd7",
	Deps: []registry.EntryLike{
		PortAreaDef,
		PortFlowDef,
		PortTotalDef,
	},
	Const: "port_lifts",
	Type: "(num → bool) → " +
		"(prod(num, num) → prod(num, num)) → " +
		"(prod(num, num) → bool) → " +
		"num → " +
		"(num → prod(num, num)) → " +
		"bool",
	Equations: []string{
		"∀W:set(num). " +
			"∀σ:(prod(num, num) → prod(num, num)). " +
			"∀C:set(prod(num, num)). " +
			"∀k:num. " +
			"∀c:(num → prod(num, num)). " +
			"    port_lifts(W, σ, C, k, c) ⇔ " +
			"    (∀x y:(num → real). " +
			"        Σ_{i<k} x(i) = &0 ∧ Σ_{i<k} y(i) = &0 ⇒ " +
			"        ∃f g:(prod(num, num) → real). " +
			"            port_flow(W, σ, C, f) ∧ " +
			"            port_flow(W, σ, C, g) ∧ " +
			"            (∀i:num. i < k ⇒ f(c(i)) = x(i) ∧ g(c(i)) = y(i)) ∧ " +
			"            port_total(W, f, g) = port_area(k, x, y))",
	},
})}

// PortDartMapDef — a map π of vertices carries a dart to the dart of π's image at the same port.
var PortDartMapDef = portDartMapDefThm{family.Define(registry.DefEntry{
	Name:  "PortDartMapDef",
	Key:   "prop_18ddd48f6a1bb6c7",
	Deps:  []registry.EntryLike{},
	Const: "port_dart_map",
	Type:  "(num → num) → prod(num, num) → prod(num, num)",
	Equations: []string{
		"∀π:(num → num). ∀d:prod(num, num). port_dart_map(π, d) = (π(fst(d)), snd(d))",
	},
})}

// PortIsomorphismDef — π is an isomorphism of the port map μ on V onto τ on U: it maps V one-to-one
// onto U and carries each dart of V with its μ-mate to a dart of U with its τ-mate.
var PortIsomorphismDef = portIsomorphismDefThm{family.Define(registry.DefEntry{
	Name: "PortIsomorphismDef",
	Key:  "prop_3a1e6dcdffbece72",
	Deps: []registry.EntryLike{
		PortDartsDef,
		PortDartMapDef,
	},
	Const: "port_isomorphism",
	Type: "(num → bool) → " +
		"(prod(num, num) → prod(num, num)) → " +
		"(num → bool) → " +
		"(prod(num, num) → prod(num, num)) → " +
		"(num → num) → " +
		"bool",
	Equations: []string{
		"∀V U:set(num). ∀μ τ:(prod(num, num) → prod(num, num)). ∀π:(num → num). " +
			"    port_isomorphism(V, μ, U, τ, π) ⇔ " +
			"    bijective_on(V, U, π) ∧ " +
			"    (∀d:prod(num, num). d ∈ port_darts(V) ⇒ port_dart_map(π, μ(d)) = τ(port_dart_map(π, d)))",
	},
})}
