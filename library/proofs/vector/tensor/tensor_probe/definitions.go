package tensor_probe

import (
	"github.com/euc-ai/xugo/library/registry"
)

var ProbeTableDef = probeTableDefThm{family.Define(registry.DefEntry{
	Name:  "ProbeTableDef",
	Key:   "prop_925ef18c982da042",
	Deps:  []registry.EntryLike{},
	Const: "probe_table",
	Type:  "set(num) → (num → (num → real) → real) → bool",
	Equations: []string{
		"∀B:set(num). ∀f:(num → (num → real) → real). " +
			"    probe_table(B, f) ⇔ " +
			"    finite(B) ∧ " +
			"    (∀l:num. " +
			"        l ∈ B ⇒ " +
			"        pl_profile(f(l)) ∧ " +
			"        (∃a b:real. " +
			"            &0 < a ∧ " +
			"            (∀x:(num → real). " +
			"                vec⟨2⟩(real_of_num(0), x) ∧ (‖x‖_2 ≤ a ∨ b ≤ ‖x‖_2) ⇒ f(l, x) ≤ &0)))",
	},
})}

var ProbeStageDef = probeStageDefThm{family.Define(registry.DefEntry{
	Name:  "ProbeStageDef",
	Key:   "prop_66bed863559c1977",
	Deps:  []registry.EntryLike{},
	Const: "probe_stage",
	Type: "ring_ops(A) → " +
		"(site_tensor(A, num → real) → real) → " +
		"set(num) → " +
		"((num → real) → num → num → num) → " +
		"set(num) → " +
		"(num → num → A) → " +
		"(num → (num → real) → real) → " +
		"real → " +
		"real → " +
		"bool",
	Equations: []string{
		"∀R:ring_ops(A). " +
			"∀H:(site_tensor(A, num → real) → real). " +
			"∀E:set(num). " +
			"∀V:((num → real) → num → num → num). " +
			"∀B:set(num). " +
			"∀z:(num → num → A). " +
			"∀f:(num → (num → real) → real). " +
			"∀t u:real. " +
			"    probe_stage(R, H, E, V, B, z, f, t, u) ⇔ " +
			"    ∀e:real. " +
			"        &0 < e ⇒ " +
			"        ∃d:real. " +
			"            &0 < d ∧ " +
			"            (∀g:(num → (num → real) → real). ∀w:real. " +
			"                mask_bill(R, H, E, V, B, z, g, t, w) ∧ " +
			"                (∀l:num. ∀x:(num → real). " +
			"                    l ∈ B ∧ vec⟨2⟩(real_of_num(0), x) ⇒ " +
			"                    f(l, x) - d ≤ g(l, x) ∧ g(l, x) ≤ f(l, x)) ⇒ " +
			"                |w - u| < e)",
	},
})}

var ProbeCostDef = probeCostDefThm{family.Define(registry.DefEntry{
	Name: "ProbeCostDef",
	Key:  "prop_f88887d102a763ee",
	Deps: []registry.EntryLike{
		ProbeStageDef,
	},
	Const: "probe_cost",
	Type: "ring_ops(A) → " +
		"(site_tensor(A, num → real) → real) → " +
		"set(num) → " +
		"((num → real) → num → num → num) → " +
		"set(num) → " +
		"(num → num → A) → " +
		"(num → (num → real) → real) → " +
		"real",
	Equations: []string{
		"∀R:ring_ops(A). " +
			"∀H:(site_tensor(A, num → real) → real). " +
			"∀E:set(num). " +
			"∀V:((num → real) → num → num → num). " +
			"∀B:set(num). " +
			"∀z:(num → num → A). " +
			"∀f:(num → (num → real) → real). " +
			"    probe_cost(R, H, E, V, B, z, f) = " +
			"    real_limsup(λn:num. εu:real. probe_stage(R, H, E, V, B, z, f, &(n + 1), u))",
	},
})}

var ProbeSeedDef = probeSeedDefThm{family.Define(registry.DefEntry{
	Name:  "ProbeSeedDef",
	Key:   "prop_dfb3a0c0c7dd3351",
	Deps:  []registry.EntryLike{},
	Const: "probe_seed",
	Type: "set(num) → " +
		"((num → real) → num → num → num) → " +
		"set(num) → " +
		"(num → num → A) → " +
		"(num → (num → real) → real) → " +
		"(num → A) → " +
		"((num → real) → real) → " +
		"bool",
	Equations: []string{
		"∀E:set(num). " +
			"∀V:((num → real) → num → num → num). " +
			"∀B:set(num). " +
			"∀z:(num → num → A). " +
			"∀f:(num → (num → real) → real). " +
			"∀y:(num → A). " +
			"∀g:((num → real) → real). " +
			"    probe_seed(E, V, B, z, f, y, g) ⇔ " +
			"    (∃l:num. l ∈ B ∧ (∀e:num. e ∈ E ⇒ y(e) = z(l, e)) ∧ g = f(l)) ∨ " +
			"    (∃S:set(num → real). " +
			"        finite(S) ∧ " +
			"        S ⊆ {x:num → real | vec⟨2⟩(real_of_num(0), x)} ∧ " +
			"        (λi:num. real_of_num(0)) ∈ S ∧ " +
			"        decodes_signal(E, V, y, S) ∧ " +
			"        g = plane_support(S))",
	},
})}

var SignalGroupDef = signalGroupDefThm{family.Define(registry.DefEntry{
	Name:  "SignalGroupDef",
	Key:   "prop_e24a6ae96e59214f",
	Deps:  []registry.EntryLike{},
	Const: "signal_group",
	Type:  "ring_ops(A) → set(num) → group_ops(num → A)",
	Equations: []string{
		"∀R:ring_ops(A). ∀B:set(num). " +
			"    signal_group(R, B) = " +
			"    mk_group(fun_add(R.add), " +
			"        λi:num. R.zero, " +
			"        fun_neg(R.neg), " +
			"        indexed_functions(B, λi:num. R.zero, λi:num. R.carrier))",
	},
})}

var JointCopiesDef = jointCopiesDefThm{family.Define(registry.DefEntry{
	Name:  "JointCopiesDef",
	Key:   "prop_51a5e329e92b94a5",
	Deps:  []registry.EntryLike{},
	Const: "joint_copies",
	Type: "set(num) → " +
		"((num → real) → num → num → num) → " +
		"set(num) → " +
		"(num → num → A) → " +
		"(num → set(num → real)) → " +
		"((num → real) → num → num → num) → " +
		"bool",
	Equations: []string{
		"∀E:set(num). " +
			"∀V:((num → real) → num → num → num). " +
			"∀I:set(num). " +
			"∀y:(num → num → A). " +
			"∀U:(num → set(num → real)). " +
			"∀W:((num → real) → num → num → num). " +
			"    joint_copies(E, V, I, y, U, W) ⇔ " +
			"    centered_labels(E, W) ∧ " +
			"    finite(I) ∧ " +
			"    (∀i:num. i ∈ I ⇒ finite(U(i)) ∧ (∀x:(num → real). x ∈ U(i) ⇒ vec⟨2⟩(&0, x))) ∧ " +
			"    (∀x:(num → real). ∀a b:num. " +
			"        a ∈ E ∧ b ∈ E ⇒ " +
			"        (V(x, a) = V(x, b) ∧ (∀i:num. i ∈ I ∧ x ∈ U(i) ⇒ y(i, a) = y(i, b)) ⇔ W(x, a) = W(x, b)))",
	},
})}
