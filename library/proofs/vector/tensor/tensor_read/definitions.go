package tensor_read

import (
	"github.com/euc-ai/xugo/library/registry"
)

var ReadCoverDef = readCoverDefThm{family.Define(registry.DefEntry{
	Name:  "ReadCoverDef",
	Key:   "prop_bf88a66c706688b8",
	Deps:  []registry.EntryLike{},
	Const: "read_cover",
	Type:  "num → (num → set(num → real)) → ((num → real) → real) → bool",
	Equations: []string{
		"∀n:num. ∀U:(num → set(num → real)). ∀f:((num → real) → real). " +
			"    read_cover(n, U, f) ⇔ " +
			"    0 < n ∧ " +
			"    (∀i:num. " +
			"        i < n ⇒ " +
			"        finite(U(i)) ∧ " +
			"        U(i) ⊆ {x:num → real | vec⟨2⟩(real_of_num(0), x)} ∧ " +
			"        (λi:num. real_of_num(0)) ∈ U(i)) ∧ " +
			"    (∀x:(num → real). " +
			"        vec⟨2⟩(real_of_num(0), x) ⇒ f(x) = inf({plane_support(U(i), x):real | i:num | i < n}))",
	},
})}

var SharedSignalDef = sharedSignalDefThm{family.Define(registry.DefEntry{
	Name:  "SharedSignalDef",
	Key:   "prop_79edeeb8ec53188e",
	Deps:  []registry.EntryLike{},
	Const: "shared_signal",
	Type: "group_ops(B) → " +
		"set(num) → " +
		"((num → real) → num → num → num) → " +
		"(num → B) → " +
		"num → " +
		"(num → set(num → real)) → " +
		"set(num) → " +
		"((num → real) → num → num → num) → " +
		"bool",
	Equations: []string{
		"∀G:group_ops(B). " +
			"∀E:set(num). " +
			"∀V:((num → real) → num → num → num). " +
			"∀z:(num → B). " +
			"∀n:num. " +
			"∀U:(num → set(num → real)). " +
			"∀I:set(num). " +
			"∀W:((num → real) → num → num → num). " +
			"    shared_signal(G, E, V, z, n, U, I, W) ⇔ " +
			"    centered_labels(I, W) ∧ " +
			"    (∃p:(num → num). ∃s:(num → num → B). " +
			"        (∀a:num. " +
			"            a ∈ I ⇒ " +
			"            p(a) ∈ E ∧ " +
			"            (∀i:num. i < n ⇒ s(a, i) ∈ G.carrier) ∧ " +
			"            module_sum(G.mul, G.one, {i:num | i < n}, s(a)) = z(p(a))) ∧ " +
			"        (∀e:num. ∀u:(num → B). " +
			"            e ∈ E ∧ " +
			"            (∀i:num. i < n ⇒ u(i) ∈ G.carrier) ∧ " +
			"            module_sum(G.mul, G.one, {i:num | i < n}, u) = z(e) ⇒ " +
			"            ∃a:num. a ∈ I ∧ p(a) = e ∧ (∀i:num. i < n ⇒ s(a, i) = u(i))) ∧ " +
			"        (∀x:(num → real). ∀a b:num. " +
			"            a ∈ I ∧ b ∈ I ⇒ " +
			"            (W(x, a) = W(x, b) ⇔ " +
			"                V(x, p(a)) = V(x, p(b)) ∧ (∀i:num. i < n ∧ x ∈ U(i) ⇒ s(a, i) = s(b, i)))))",
	},
})}

var ReadCostDef = readCostDefThm{family.Define(registry.DefEntry{
	Name: "ReadCostDef",
	Key:  "prop_a4878674df738525",
	Deps: []registry.EntryLike{
		ReadCoverDef,
		SharedSignalDef,
	},
	Const: "read_cost",
	Type: "ring_ops(A) → " +
		"(site_tensor(A, num → real) → real) → " +
		"group_ops(B) → " +
		"set(num) → " +
		"((num → real) → num → num → num) → " +
		"(num → B) → " +
		"((num → real) → real) → " +
		"real",
	Equations: []string{
		"∀R:ring_ops(A). " +
			"∀H:(site_tensor(A, num → real) → real). " +
			"∀G:group_ops(B). " +
			"∀E:set(num). " +
			"∀V:((num → real) → num → num → num). " +
			"∀z:(num → B). " +
			"∀f:((num → real) → real). " +
			"    read_cost(R, H, G, E, V, z, f) = " +
			"    εb:real. " +
			"    ∃n:num. " +
			"    ∃U:(num → set(num → real)). " +
			"    ∃I:set(num). " +
			"    ∃W:((num → real) → num → num → num). " +
			"        read_cover(n, U, f) ∧ " +
			"        shared_signal(G, E, V, z, n, U, I, W) ∧ " +
			"        b = " +
			"        signal_price(R, H, I, W) - " +
			"        signal_price(R, H, E, V) - " +
			"        log(&card(G.carrier)) * " +
			"        half_arc(λx:(num → real). (Σ_{i<n} plane_support(U(i), x)) - f(x))",
	},
})}

var KnowledgeDef = knowledgeDefThm{family.Define(registry.DefEntry{
	Name: "KnowledgeDef",
	Key:  "prop_f52475c5072dfd72",
	Deps: []registry.EntryLike{
		ReadCostDef,
		ReadCoverDef,
	},
	Const: "knowledge",
	Type: "ring_ops(A) → " +
		"(site_tensor(A, num → real) → real) → " +
		"group_ops(B) → " +
		"set(num) → " +
		"((num → real) → num → num → num) → " +
		"(num → B) → " +
		"((num → real) → real) → " +
		"bool",
	Equations: []string{
		"∀R:ring_ops(A). " +
			"∀H:(site_tensor(A, num → real) → real). " +
			"∀G:group_ops(B). " +
			"∀E:set(num). " +
			"∀V:((num → real) → num → num → num). " +
			"∀z:(num → B). " +
			"∀f:((num → real) → real). " +
			"    knowledge(R, H, G, E, V, z, f) ⇔ " +
			"    (∃n:num. ∃U:(num → set(num → real)). read_cover(n, U, f)) ∧ " +
			"    (∀I:set(num). ∀W:((num → real) → num → num → num). ∀p:(num → num). " +
			"        centered_labels(I, W) ∧ " +
			"        image(p, I) ⊆ E ∧ " +
			"        (∀a b:num. ∀x:(num → real). " +
			"            a ∈ I ∧ b ∈ I ∧ W(x, a) = W(x, b) ⇒ V(x, p(a)) = V(x, p(b))) ⇒ " +
			"        read_cost(R, H, G, I, W, λi:num. z(p(i)), f) = &0)",
	},
})}

var LinearViewDef = linearViewDefThm{family.Define(registry.DefEntry{
	Name:  "LinearViewDef",
	Key:   "prop_259487d337057aba",
	Deps:  []registry.EntryLike{},
	Const: "linear_view",
	Type: "num → " +
		"num → " +
		"(num → num → num) → " +
		"set(num) → " +
		"(num → num → real) → " +
		"(num → num → num) → " +
		"num → " +
		"num → " +
		"num",
	Equations: []string{
		"∀m:num. " +
			"∀a:num. " +
			"∀z:(num → num → num). " +
			"∀I:set(num). " +
			"∀v:(num → num → real). " +
			"∀L:(num → num → num). " +
			"∀e:num. " +
			"∀i:num. " +
			"    linear_view(m, a, z, I, v, L, e, i) = rem(Σ_{j<a} L(i, j) * z(e, j), m)",
	},
})}

var ReadGroupDef = readGroupDefThm{family.Define(registry.DefEntry{
	Name:  "ReadGroupDef",
	Key:   "prop_ade7e150fcd18715",
	Deps:  []registry.EntryLike{},
	Const: "read_group",
	Type:  "num → group_ops(B) → bool",
	Equations: []string{
		"∀q:num. ∀G:group_ops(B). " +
			"    read_group(q, G) ⇔ " +
			"    cyclic_group(G) ∧ finite(G.carrier) ∧ (∃e:num. 0 < e ∧ card(G.carrier) = q ^ e)",
	},
})}

var ReadableProfileDef = readableProfileDefThm{family.Define(registry.DefEntry{
	Name: "ReadableProfileDef",
	Key:  "prop_4d5385b88a979564",
	Deps: []registry.EntryLike{
		ReadCoverDef,
	},
	Const: "readable_profile",
	Type:  "((num → real) → real) → bool",
	Equations: []string{
		"∀f:((num → real) → real). " +
			"    readable_profile(f) ⇔ ∃n:num. ∃U:(num → set(num → real)). read_cover(n, U, f)",
	},
})}

var JointReadDef = jointReadDefThm{family.Define(registry.DefEntry{
	Name: "JointReadDef",
	Key:  "prop_14ce5640aa2ba2f8",
	Deps: []registry.EntryLike{
		ReadCoverDef,
	},
	Const: "joint_read",
	Type: "set(num) → " +
		"((num → real) → num → num → num) → " +
		"(num → group_ops(B)) → " +
		"(num → num → B) → " +
		"(num → (num → real) → real) → " +
		"num → " +
		"(num → set(num)) → " +
		"(num → ((num → real) → num → num → num)) → " +
		"(num → num → num) → " +
		"(num → num) → " +
		"(num → num → set(num → real)) → " +
		"bool",
	Equations: []string{
		"∀E:set(num). " +
			"∀V:((num → real) → num → num → num). " +
			"∀G:(num → group_ops(B)). " +
			"∀z:(num → num → B). " +
			"∀f:(num → (num → real) → real). " +
			"∀l:num. " +
			"∀I:(num → set(num)). " +
			"∀W:(num → ((num → real) → num → num → num)). " +
			"∀p:(num → num → num). " +
			"∀m:(num → num). " +
			"∀U:(num → num → set(num → real)). " +
			"    joint_read(E, V, G, z, f, l, I, W, p, m, U) ⇔ " +
			"    I(0) = E ∧ " +
			"    W(0) = V ∧ " +
			"    (∀e:num. e ∈ E ⇒ p(0, e) = e) ∧ " +
			"    (∃t:(num → num → num). ∀i:num. " +
			"        i < l ⇒ " +
			"        read_cover(m(i), U(i), f(i)) ∧ " +
			"        (∀a:num. a ∈ I(i + 1) ⇒ p(i + 1, a) = p(i, t(i, a))) ∧ " +
			"        centered_labels(I(i + 1), W(i + 1)) ∧ " +
			"        (∃s:(num → num → B). " +
			"            (∀a:num. " +
			"                a ∈ I(i + 1) ⇒ " +
			"                t(i, a) ∈ I(i) ∧ " +
			"                (∀j:num. j < m(i) ⇒ s(a, j) ∈ G(i).carrier) ∧ " +
			"                module_sum(G(i).mul, G(i).one, {j:num | j < m(i)}, s(a)) = " +
			"                (λh:num. z(i, p(i, h)))(t(i, a))) ∧ " +
			"            (∀e:num. ∀u:(num → B). " +
			"                e ∈ I(i) ∧ " +
			"                (∀j:num. j < m(i) ⇒ u(j) ∈ G(i).carrier) ∧ " +
			"                module_sum(G(i).mul, G(i).one, {j:num | j < m(i)}, u) = " +
			"                (λh:num. z(i, p(i, h)))(e) ⇒ " +
			"                ∃a:num. a ∈ I(i + 1) ∧ t(i, a) = e ∧ (∀j:num. j < m(i) ⇒ s(a, j) = u(j))) ∧ " +
			"            (∀x:(num → real). ∀a b:num. " +
			"                a ∈ I(i + 1) ∧ b ∈ I(i + 1) ⇒ " +
			"                (W(i + 1)(x, a) = W(i + 1)(x, b) ⇔ " +
			"                    W(i)(x, t(i, a)) = W(i)(x, t(i, b)) ∧ " +
			"                    (∀j:num. j < m(i) ∧ x ∈ U(i)(j) ⇒ s(a, j) = s(b, j))))))",
	},
})}

var JointBillDef = jointBillDefThm{family.Define(registry.DefEntry{
	Name:  "JointBillDef",
	Key:   "prop_bc728a9fd55ace7f",
	Deps:  []registry.EntryLike{},
	Const: "joint_bill",
	Type: "ring_ops(A) → " +
		"(site_tensor(A, num → real) → real) → " +
		"(num → group_ops(B)) → " +
		"(num → num → B) → " +
		"(num → (num → real) → real) → " +
		"num → " +
		"(num → set(num)) → " +
		"(num → ((num → real) → num → num → num)) → " +
		"(num → num → num) → " +
		"(num → num) → " +
		"(num → num → set(num → real)) → " +
		"real",
	Equations: []string{
		"∀R:ring_ops(A). " +
			"∀H:(site_tensor(A, num → real) → real). " +
			"∀G:(num → group_ops(B)). " +
			"∀z:(num → num → B). " +
			"∀f:(num → (num → real) → real). " +
			"∀l:num. " +
			"∀I:(num → set(num)). " +
			"∀W:(num → ((num → real) → num → num → num)). " +
			"∀p:(num → num → num). " +
			"∀m:(num → num). " +
			"∀U:(num → num → set(num → real)). " +
			"    joint_bill(R, H, G, z, f, l, I, W, p, m, U) = " +
			"    signal_price(R, H, I(l), W(l)) - " +
			"    signal_price(R, H, I(0), W(0)) - " +
			"    (Σ_{i<l} log(&card(G(i).carrier)) * " +
			"        half_arc(λx:(num → real). (Σ_{j<m(i)} plane_support(U(i, j), x)) - f(i, x)))",
	},
})}

var LinearCopiesDef = linearCopiesDefThm{family.Define(registry.DefEntry{
	Name: "LinearCopiesDef",
	Key:  "prop_51fab0ffb01743c",
	Deps: []registry.EntryLike{
		LinearViewDef,
	},
	Const: "linear_copies",
	Type: "set(num) → " +
		"((num → real) → num → num → num) → " +
		"num → " +
		"num → " +
		"(num → num → num) → " +
		"set(num) → " +
		"(num → num → real) → " +
		"(num → num → num) → " +
		"((num → real) → num → num → num) → " +
		"bool",
	Equations: []string{
		"∀E:set(num). " +
			"∀V:((num → real) → num → num → num). " +
			"∀m:num. " +
			"∀a:num. " +
			"∀z:(num → num → num). " +
			"∀I:set(num). " +
			"∀v:(num → num → real). " +
			"∀L:(num → num → num). " +
			"∀W:((num → real) → num → num → num). " +
			"    linear_copies(E, V, m, a, z, I, v, L, W) ⇔ " +
			"    centered_labels(E, W) ∧ " +
			"    (∀x:(num → real). ∀u w:num. " +
			"        u ∈ E ∧ w ∈ E ⇒ " +
			"        (W(x, u) = W(x, w) ⇔ " +
			"            V(x, u) = V(x, w) ∧ " +
			"            (∀i:num. " +
			"                i ∈ I ∧ v(i) = x ⇒ " +
			"                linear_view(m, a, z, I, v, L, u, i) = linear_view(m, a, z, I, v, L, w, i))))",
	},
})}

var ReadDerivationDef = readDerivationDefThm{family.Define(registry.DefEntry{
	Name: "ReadDerivationDef",
	Key:  "prop_415b6b5105114791",
	Deps: []registry.EntryLike{
		ReadCoverDef,
		ReadGroupDef,
		ReadableProfileDef,
	},
	Const: "read_derivation",
	Type: "num → " +
		"set(num) → " +
		"((num → real) → num → num → num) → " +
		"(group_ops(B) → (num → B) → ((num → real) → real) → bool) → " +
		"bool",
	Equations: []string{
		"∀q:num. " +
			"∀E:set(num). " +
			"∀V:((num → real) → num → num → num). " +
			"∀D:(group_ops(B) → (num → B) → ((num → real) → real) → bool). " +
			"    read_derivation(q, E, V, D) ⇔ " +
			"    (∀G:group_ops(B). ∀z:(num → B). ∀f:((num → real) → real). " +
			"        read_group(q, G) ∧ " +
			"        image(z, E) ⊆ G.carrier ∧ " +
			"        readable_profile(f) ∧ " +
			"        ((∀i j:num. i ∈ E ∧ j ∈ E ⇒ z(i) = z(j)) ∨ " +
			"            (∃U:set(num → real). read_cover(1, λi:num. U, f) ∧ decodes_signal(E, V, z, U))) ⇒ " +
			"        D(G, z, f)) ∧ " +
			"    (∀G:group_ops(B). ∀z:(num → B). ∀f:((num → real) → real). " +
			"        read_group(q, G) ∧ image(z, E) ⊆ G.carrier ∧ readable_profile(f) ∧ D(G, z, f) ⇒ " +
			"        (∀g:((num → real) → real). " +
			"            readable_profile(g) ∧ (∀x:(num → real). vec⟨2⟩(&0, x) ⇒ g(x) ≤ f(x)) ⇒ " +
			"            D(G, z, g)) ∧ " +
			"        (∀K:group_ops(B). ∀u:(B → B). " +
			"            read_group(q, K) ∧ group_homomorphism(G, K, u) ⇒ D(K, λi:num. u(z(i)), f)) ∧ " +
			"        (∀g:((num → real) → real). ∀w:(num → B). " +
			"            readable_profile(g) ∧ image(w, E) ⊆ G.carrier ∧ D(G, w, g) ⇒ " +
			"            D(G, λi:num. G.mul(z(i), w(i)), λx:(num → real). min(f(x), g(x))) ∧ " +
			"            ((∀i:num. i ∈ E ⇒ z(i) = w(i)) ⇒ D(G, z, λx:(num → real). max(f(x), g(x))))) ∧ " +
			"        (∀K L:group_ops(B). ∀w:(num → B). ∀g:((num → real) → real). ∀b:(B → B → B). " +
			"            read_group(q, K) ∧ " +
			"            read_group(q, L) ∧ " +
			"            readable_profile(g) ∧ " +
			"            D(K, w, g) ∧ " +
			"            image(w, E) ⊆ K.carrier ∧ " +
			"            (∀u:B. u ∈ G.carrier ⇒ group_homomorphism(K, L, b(u))) ∧ " +
			"            (∀v:B. v ∈ K.carrier ⇒ group_homomorphism(G, L, λu:B. b(u, v))) ⇒ " +
			"            D(L, λi:num. b(z(i), w(i)), plane_convolution(f, g))))",
	},
})}

var ReadProvableDef = readProvableDefThm{family.Define(registry.DefEntry{
	Name: "ReadProvableDef",
	Key:  "prop_7dfb2604d015461f",
	Deps: []registry.EntryLike{
		ReadDerivationDef,
		ReadGroupDef,
		ReadableProfileDef,
	},
	Const: "read_provable",
	Type: "num → " +
		"set(num) → " +
		"((num → real) → num → num → num) → " +
		"group_ops(B) → " +
		"(num → B) → " +
		"((num → real) → real) → " +
		"bool",
	Equations: []string{
		"∀q:num. " +
			"∀E:set(num). " +
			"∀V:((num → real) → num → num → num). " +
			"∀G:group_ops(B). " +
			"∀z:(num → B). " +
			"∀f:((num → real) → real). " +
			"    read_provable(q, E, V, G, z, f) ⇔ " +
			"    read_group(q, G) ∧ " +
			"    image(z, E) ⊆ G.carrier ∧ " +
			"    readable_profile(f) ∧ " +
			"    (∀D:(group_ops(B) → (num → B) → ((num → real) → real) → bool). " +
			"        read_derivation(q, E, V, D) ⇒ D(G, z, f))",
	},
})}

var DepthRulesDef = depthRulesDefThm{family.Define(registry.DefEntry{
	Name:  "DepthRulesDef",
	Key:   "prop_d0557770eb3e87af",
	Deps:  []registry.EntryLike{},
	Const: "depth_rules",
	Type:  "ring_ops(A) → num → (A → ((num → real) → real) → bool) → bool",
	Equations: []string{
		"∀R:ring_ops(A). ∀q:num. ∀D:(A → ((num → real) → real) → bool). " +
			"    depth_rules(R, q, D) ⇔ " +
			"    (∀x y:A. ∀f g:((num → real) → real). " +
			"        x ∈ R.carrier ∧ y ∈ R.carrier ∧ D(x, f) ∧ D(y, g) ⇒ " +
			"        D(R.add(x, y), λu:(num → real). min(f(u), g(u))) ∧ " +
			"        ((∃x:(num → real). ∃b:real. " +
			"                vec⟨2⟩(real_of_num(0), x) ∧ " +
			"                (∀y:(num → real). " +
			"                    vec⟨2⟩(real_of_num(0), y) ⇒ b ≤ f(y) + g(vec_add(real_sub, x, y)))) ⇒ " +
			"            D(R.mul(x, y), plane_convolution(f, g))) ∧ " +
			"        (x = y ⇒ D(x, λu:(num → real). max(f(u), g(u))))) ∧ " +
			"    (∀x:A. ∀f:((num → real) → real). ∀j:num. " +
			"        x ∈ R.carrier ∧ D(x, f) ⇒ " +
			"        D(monoid_pow(R.mul, R.one, x, q ^ j), " +
			"            λu:(num → real). &(q ^ j) * f(λi:num. u(i) / &(q ^ j))))",
	},
})}

var SignalRingDef = signalRingDefThm{family.Define(registry.DefEntry{
	Name:  "SignalRingDef",
	Key:   "prop_46b8f92621e8e0fb",
	Deps:  []registry.EntryLike{},
	Const: "signal_ring",
	Type:  "ring_ops(A) → ring_ops(num → A)",
	Equations: []string{
		"∀R:ring_ops(A). " +
			"    signal_ring(R) = " +
			"    mk_ring(fun_add(R.add), " +
			"        λi:num. R.zero, " +
			"        fun_neg(R.neg), " +
			"        fun_add(R.mul), " +
			"        λi:num. R.one, " +
			"        fun_add(R.sub), " +
			"        {x:num → A | ∀i:num. x(i) ∈ R.carrier})",
	},
})}

var FormalDepthDef = formalDepthDefThm{family.Define(registry.DefEntry{
	Name: "FormalDepthDef",
	Key:  "prop_be28028591b01c1f",
	Deps: []registry.EntryLike{
		DepthRulesDef,
	},
	Const: "formal_depth",
	Type: "ring_ops(A) → " +
		"num → " +
		"(A → ((num → real) → real) → bool) → " +
		"A → " +
		"((num → real) → real) → " +
		"bool",
	Equations: []string{
		"∀R:ring_ops(A). ∀q:num. ∀P:(A → ((num → real) → real) → bool). ∀x:A. ∀f:((num → real) → real). " +
			"    formal_depth(R, q, P, x, f) ⇔ " +
			"    ∀D:(A → ((num → real) → real) → bool). " +
			"        depth_rules(R, q, D) ∧ (∀y:A. ∀g:((num → real) → real). P(y, g) ⇒ D(y, g)) ⇒ D(x, f)",
	},
})}
