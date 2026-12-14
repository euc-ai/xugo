package spectral_transfer

import (
	"github.com/euc-ai/xugo/library/registry"
)

var TagAboveDef = tagAboveDefThm{family.Define(registry.DefEntry{
	Name:  "TagAboveDef",
	Key:   "prop_33cca42a450c7ccb",
	Deps:  []registry.EntryLike{},
	Const: "tag_above",
	Type:  "((num → real) → real) → ((num → real) → real) → real → bool",
	Equations: []string{
		"∀f:((num → real) → real). ∀Q:((num → real) → real). ∀g:real. " +
			"    tag_above(f, Q, g) ⇔ " +
			"    ∃A:set(num → real). ∃δ:real. " +
			"        finite(A) ∧ " +
			"        &0 < δ ∧ " +
			"        (∀X:(num → real). digit_plane(X) ∧ momentum_near(Q, A, δ, X(0), X(1)) ⇒ g + δ ≤ f(X))",
	},
})}

var TagTargetDef = tagTargetDefThm{family.Define(registry.DefEntry{
	Name:  "TagTargetDef",
	Key:   "prop_517a74b8faf198a0",
	Deps:  []registry.EntryLike{},
	Const: "tag_target",
	Type:  "set(((num → real) → real)) → (((num → real) → real) → real) → bool",
	Equations: []string{
		"∀D:set(((num → real) → real)). ∀g:(((num → real) → real) → real). " +
			"    tag_target(D, g) ⇔ " +
			"    momentum_closed(D) ∧ " +
			"    (∀Q:((num → real) → real). " +
			"        Q ∈ D ⇒ " +
			"        &0 < g(Q) ∧ " +
			"        (∀ε:real. " +
			"            &0 < ε ⇒ " +
			"            ∃A:set(num → real). ∃δ:real. " +
			"                finite(A) ∧ " +
			"                &0 < δ ∧ " +
			"                (∀P:((num → real) → real). " +
			"                    P ∈ D ∧ (∀a:(num → real). a ∈ A ⇒ |P(a) - Q(a)| < δ) ⇒ |g(P) - g(Q)| < ε)))",
	},
})}

var TagCutsDef = tagCutsDefThm{family.Define(registry.DefEntry{
	Name:  "TagCutsDef",
	Key:   "prop_5def5a800ce76e4",
	Deps:  []registry.EntryLike{},
	Const: "tag_cuts",
	Type:  "set(prod((num → real), real)) → bool",
	Equations: []string{
		"∀C:set(prod((num → real), real)). " +
			"    tag_cuts(C) ⇔ finite(C) ∧ C ≠ ∅ ∧ (∀a:prod((num → real), real). a ∈ C ⇒ snd(a) ≠ &0)",
	},
})}

var TagCellDef = tagCellDefThm{family.Define(registry.DefEntry{
	Name:  "TagCellDef",
	Key:   "prop_6bd5320b45a2ba0",
	Deps:  []registry.EntryLike{},
	Const: "tag_cell",
	Type: "set(prod((num → real), real)) → " +
		"set(prod((num → real), real)) → " +
		"((num → real) → real) → " +
		"bool",
	Equations: []string{
		"∀C:set(prod((num → real), real)). ∀B:set(prod((num → real), real)). ∀Q:((num → real) → real). " +
			"    tag_cell(C, B, Q) ⇔ " +
			"    ∀a:prod((num → real), real). " +
			"        a ∈ C ⇒ " +
			"        (a ∈ B ⇒ momentum_bound(snd(a)) < Q(fst(a))) ∧ " +
			"        (a ∉ B ⇒ Q(fst(a)) < momentum_bound(snd(a)))",
	},
})}

var TagResidueFieldDef = tagResidueFieldDefThm{family.Define(registry.DefEntry{
	Name:  "TagResidueFieldDef",
	Key:   "prop_fcb2c2e832d3e9b0",
	Deps:  []registry.EntryLike{},
	Const: "tag_residue_field",
	Type: "field_ops(complex) → " +
		"set(complex) → " +
		"num → " +
		"field_ops(num → real) → " +
		"(complex → num → real) → " +
		"bool",
	Equations: []string{
		"∀K:field_ops(complex). " +
			"∀v:set(complex). " +
			"∀p:num. " +
			"∀k:field_ops(num → real). " +
			"∀ρ:(complex → num → real). " +
			"    tag_residue_field(K, v, p, k, ρ) ⇔ " +
			"    field_on(k) ∧ " +
			"    finite(k.carrier) ∧ " +
			"    ring_homomorphism(tensor_valuation_ring(K, v), field_ring(k), ρ) ∧ " +
			"    image(ρ, tensor_valuation_ring(K, v).carrier) = k.carrier ∧ " +
			"    {a:complex | a ∈ tensor_valuation_ring(K, v).carrier ∧ ρ(a) = k.zero} = " +
			"    image(λb:complex. complex_of_real(&p) * b, tensor_valuation_ring(K, v).carrier)",
	},
})}

var TagLayersDef = tagLayersDefThm{family.Define(registry.DefEntry{
	Name:  "TagLayersDef",
	Key:   "prop_8cc661a6633fa5a5",
	Deps:  []registry.EntryLike{},
	Const: "tag_layers",
	Type: "num → " +
		"field_ops(num → real) → " +
		"ring_ops(num → real) → " +
		"((num → real) → (num → real)) → " +
		"(num → (num → real) → set((num → real) → real)) → " +
		"bool",
	Equations: []string{
		"∀m:num. " +
			"∀k:field_ops(num → real). " +
			"∀A:ring_ops(num → real). " +
			"∀ι:((num → real) → (num → real)). " +
			"∀S:(num → (num → real) → set((num → real) → real)). " +
			"    tag_layers(m, k, A, ι, S) ⇔ " +
			"    ring_homomorphism(field_ring(k), A, ι) ∧ " +
			"    S(m, A.one) ⊆ {momentum_origin} ∧ " +
			"    (∀x:(num → real). " +
			"        x ∈ A.carrier ⇒ " +
			"        S(0, x) = ∅ ∧ " +
			"        (S(m, x) = ∅ ⇔ x = A.zero) ∧ " +
			"        (∀i:num. " +
			"            momentum_closed(S(i, x)) ∧ " +
			"            S(i, x) ⊆ S(m, x) ∧ " +
			"            S(i, x) ⊆ S(i + 1, x) ∧ " +
			"            (∀a:(num → real). a ∈ k.carrier ⇒ S(i, A.mul(ι(a), x)) ⊆ S(i, x)) ∧ " +
			"            (∀y:(num → real). y ∈ A.carrier ⇒ S(i, A.add(x, y)) ⊆ S(i, x) ∪ S(i, y))))",
	},
})}

var TagPartitionDef = tagPartitionDefThm{family.Define(registry.DefEntry{
	Name: "TagPartitionDef",
	Key:  "prop_f5ba48a09f2c8eea",
	Deps: []registry.EntryLike{
		TagAboveDef,
		TagCellDef,
	},
	Const: "tag_partition",
	Type: "field_ops(complex) → " +
		"set(complex) → " +
		"set(num) → " +
		"((num → real) → num → num → num) → " +
		"prod(set(prod(num, (num → real))), set(prod((num → (num → num) → complex), (num → real)))) → " +
		"set(prod((num → real), real)) → " +
		"(num → (num → num) → complex) → " +
		"real → " +
		"(set(prod((num → real), real)) → (num → (num → num) → complex)) → " +
		"(set(prod((num → real), real)) → ((num → real) → real)) → " +
		"bool",
	Equations: []string{
		"∀K:field_ops(complex). " +
			"∀v:set(complex). " +
			"∀E:set(num). " +
			"∀V:((num → real) → num → num → num). " +
			"∀T:prod(set(prod(num, (num → real))), set(prod((num → (num → num) → complex), (num → real)))). " +
			"∀C:set(prod((num → real), real)). " +
			"∀x:(num → (num → num) → complex). " +
			"∀G:real. " +
			"∀Y:(set(prod((num → real), real)) → (num → (num → num) → complex)). " +
			"∀L:(set(prod((num → real), real)) → ((num → real) → real)). " +
			"    tag_partition(K, v, E, V, T, C, x, G, Y, L) ⇔ " +
			"    x = " +
			"    module_sum(tag_signals(tensor_valuation_ring(K, v), E, tag_rows(T)).add, " +
			"        tag_signals(tensor_valuation_ring(K, v), E, tag_rows(T)).zero, " +
			"        {B:set(prod((num → real), real)) | B ⊆ C}, " +
			"        Y) ∧ " +
			"    (∀B:set(prod((num → real), real)). " +
			"        B ⊆ C ⇒ " +
			"        tag_taps(tensor_valuation_ring(K, v), E, V, T, Y(B), L(B)) ∧ " +
			"        tag_at(tensor_valuation_ring(K, v), E, V, T, Y(B), (λi:num. real_of_num(0))) ∧ " +
			"        (∀X:(num → real). &0 ≤ L(B, X)) ∧ " +
			"        (∀Q:((num → real) → real). momentum(Q) ∧ ¬tag_cell(C, B, Q) ⇒ tag_above(L(B), Q, G)))",
	},
})}

var TagFailDef = tagFailDefThm{family.Define(registry.DefEntry{
	Name: "TagFailDef",
	Key:  "prop_eebfb476705b490b",
	Deps: []registry.EntryLike{
		TagAboveDef,
	},
	Const: "tag_fail",
	Type: "field_ops(complex) → " +
		"set(complex) → " +
		"num → " +
		"num → " +
		"set(num) → " +
		"((num → real) → num → num → num) → " +
		"prod(set(prod(num, (num → real))), set(prod((num → (num → num) → complex), (num → real)))) → " +
		"real → " +
		"num → " +
		"(num → (num → num) → complex) → " +
		"set(((num → real) → real))",
	Equations: []string{
		"∀K:field_ops(complex). " +
			"∀v:set(complex). " +
			"∀m:num. " +
			"∀p:num. " +
			"∀E:set(num). " +
			"∀V:((num → real) → num → num → num). " +
			"∀T:prod(set(prod(num, (num → real))), set(prod((num → (num → num) → complex), (num → real)))). " +
			"∀G:real. " +
			"∀j:num. " +
			"∀x:(num → (num → num) → complex). " +
			"    tag_fail(K, v, m, p, E, V, T, G, j, x) = " +
			"    {Q:((num → real) → real) | " +
			"        momentum(Q) ∧ " +
			"        0 < j ∧ " +
			"        ¬(∃f:((num → real) → real). " +
			"                tag_valid(tensor_valuation_ring(K, v), " +
			"                    E, " +
			"                    V, " +
			"                    T, " +
			"                    m, " +
			"                    p, " +
			"                    x, " +
			"                    COND(j ≤ m, j, m), " +
			"                    f) ∧ " +
			"                tag_above(f, Q, G))}",
	},
})}

var TagSuccessDef = tagSuccessDefThm{family.Define(registry.DefEntry{
	Name: "TagSuccessDef",
	Key:  "prop_3e64c08dcdbbc3a4",
	Deps: []registry.EntryLike{
		TagAboveDef,
	},
	Const: "tag_success",
	Type: "field_ops(complex) → " +
		"set(complex) → " +
		"num → " +
		"num → " +
		"set(num) → " +
		"((num → real) → num → num → num) → " +
		"prod(set(prod(num, (num → real))), set(prod((num → (num → num) → complex), (num → real)))) → " +
		"set(((num → real) → real)) → " +
		"(((num → real) → real) → real) → " +
		"num → " +
		"(num → complex) → " +
		"real → " +
		"bool",
	Equations: []string{
		"∀K:field_ops(complex). " +
			"∀v:set(complex). " +
			"∀m:num. " +
			"∀p:num. " +
			"∀E:set(num). " +
			"∀V:((num → real) → num → num → num). " +
			"∀T:prod(set(prod(num, (num → real))), set(prod((num → (num → num) → complex), (num → real)))). " +
			"∀D:set(((num → real) → real)). " +
			"∀g:(((num → real) → real) → real). " +
			"∀j:num. " +
			"∀z:(num → complex). " +
			"∀ε:real. " +
			"    tag_success(K, v, m, p, E, V, T, D, g, j, z, ε) ⇔ " +
			"    ∃U:prod(set(prod(num, (num → real))), " +
			"            set(prod((num → (num → num) → complex), (num → real)))). " +
			"    ∃d:real. " +
			"    ∃f:((num → real) → real). " +
			"        tag_path(tensor_valuation_ring(K, v), E, V, T, U, d) ∧ " +
			"        d ≤ ε ∧ " +
			"        tag_valid(tensor_valuation_ring(K, v), E, V, U, m, p, tag_label(E, z), j, f) ∧ " +
			"        (∀Q:((num → real) → real). Q ∈ D ⇒ tag_above(f, Q, g(Q)))",
	},
})}

var TagInitialDef = tagInitialDefThm{family.Define(registry.DefEntry{
	Name: "TagInitialDef",
	Key:  "prop_97e0b31a99d9dadf",
	Deps: []registry.EntryLike{
		TagAboveDef,
		TagResidueFieldDef,
	},
	Const: "tag_initial",
	Type: "field_ops(complex) → " +
		"set(complex) → " +
		"num → " +
		"num → " +
		"set(num) → " +
		"((num → real) → num → num → num) → " +
		"prod(set(prod(num, (num → real))), set(prod((num → (num → num) → complex), (num → real)))) → " +
		"field_ops(num → real) → " +
		"ring_ops(num → real) → " +
		"((num → real) → (num → real)) → " +
		"(num → (num → real) → set((num → real) → real)) → " +
		"(complex → num → real) → " +
		"((num → num → real) → num → real) → " +
		"real → " +
		"bool",
	Equations: []string{
		"∀K:field_ops(complex). " +
			"∀v:set(complex). " +
			"∀m:num. " +
			"∀p:num. " +
			"∀E:set(num). " +
			"∀V:((num → real) → num → num → num). " +
			"∀T:prod(set(prod(num, (num → real))), set(prod((num → (num → num) → complex), (num → real)))). " +
			"∀k:field_ops(num → real). " +
			"∀A:ring_ops(num → real). " +
			"∀ι:((num → real) → (num → real)). " +
			"∀S:(num → (num → real) → set((num → real) → real)). " +
			"∀ρ:(complex → num → real). " +
			"∀φ:((num → num → real) → num → real). " +
			"∀G:real. " +
			"    tag_initial(K, v, m, p, E, V, T, k, A, ι, S, ρ, φ, G) ⇔ " +
			"    tag_residue_field(K, v, p, k, ρ) ∧ " +
			"    test_map(E, k, A, ι, φ) ∧ " +
			"    (∀w:(num → complex). ∀i:num. ∀f:((num → real) → real). ∀Q:((num → real) → real). " +
			"        image(w, E) ⊆ tensor_valuation_ring(K, v).carrier ∧ " +
			"        tag_valid(tensor_valuation_ring(K, v), E, V, T, m, p, tag_label(E, w), i, f) ∧ " +
			"        momentum(Q) ∧ " +
			"        tag_above(f, Q, G) ⇒ " +
			"        Q ∉ S(i, φ(λe:num. ρ(w(e)))))",
	},
})}

var TagLimitDef = tagLimitDefThm{family.Define(registry.DefEntry{
	Name: "TagLimitDef",
	Key:  "prop_d6f7113ee35e98b6",
	Deps: []registry.EntryLike{
		TagCutsDef,
		TagFailDef,
		TagPartitionDef,
	},
	Const: "tag_limit",
	Type: "field_ops(complex) → " +
		"set(complex) → " +
		"num → " +
		"num → " +
		"set(num) → " +
		"((num → real) → num → num → num) → " +
		"prod(set(prod(num, (num → real))), set(prod((num → (num → num) → complex), (num → real)))) → " +
		"ring_ops(num → real) → " +
		"(num → (num → real) → set((num → real) → real)) → " +
		"set(set(prod(set((num → real)), prod(set(prod((num → real), real)), num)))) → " +
		"(prod(set((num → real)), prod(set(prod((num → real), real)), num)) → " +
		"    prod(set(prod(num, (num → real))), " +
		"        set(prod((num → (num → num) → complex), (num → real))))) → " +
		"(prod(set((num → real)), prod(set(prod((num → real), real)), num)) → real) → " +
		"(prod(set((num → real)), prod(set(prod((num → real), real)), num)) → " +
		"    ((num → real) → (num → (num → num) → complex))) → " +
		"bool",
	Equations: []string{
		"∀K:field_ops(complex). " +
			"∀v:set(complex). " +
			"∀m:num. " +
			"∀p:num. " +
			"∀E:set(num). " +
			"∀V:((num → real) → num → num → num). " +
			"∀T:prod(set(prod(num, (num → real))), set(prod((num → (num → num) → complex), (num → real)))). " +
			"∀A:ring_ops(num → real). " +
			"∀S:(num → (num → real) → set((num → real) → real)). " +
			"∀U:set(set(prod(set((num → real)), prod(set(prod((num → real), real)), num)))). " +
			"∀W:(prod(set((num → real)), prod(set(prod((num → real), real)), num)) → " +
			"        prod(set(prod(num, (num → real))), " +
			"            set(prod((num → (num → num) → complex), (num → real))))). " +
			"∀G:(prod(set((num → real)), prod(set(prod((num → real), real)), num)) → real). " +
			"∀X:(prod(set((num → real)), prod(set(prod((num → real), real)), num)) → " +
			"        ((num → real) → (num → (num → num) → complex))). " +
			"    tag_limit(K, v, m, p, E, V, T, A, S, U, W, G, X) ⇔ " +
			"    (∀x y:(num → real). x ∈ A.carrier ∧ y ∈ A.carrier ⇒ A.mul(x, y) ∈ A.carrier) ∧ " +
			"    ultra_on(U) ∧ " +
			"    {i:prod(set((num → real)), prod(set(prod((num → real), real)), num)) | " +
			"        tag_system(tensor_valuation_ring(K, v), E, V, W(i)) ∧ &0 < G(i)} ∈ " +
			"    U ∧ " +
			"    (∀x:(num → real). ∀y:(num → real). ∀a:num. ∀Q:((num → real) → real). " +
			"        x ∈ A.carrier ∧ y ∈ A.carrier ⇒ " +
			"        {i:prod(set((num → real)), prod(set(prod((num → real), real)), num)) | " +
			"            tag_at(tensor_valuation_ring(K, v), " +
			"                E, " +
			"                V, " +
			"                W(i), " +
			"                X(i, x), " +
			"                (λi:num. real_of_num(0))) ∧ " +
			"            tag_fail(K, " +
			"                v, " +
			"                m, " +
			"                p, " +
			"                E, " +
			"                V, " +
			"                W(i), " +
			"                G(i), " +
			"                m, " +
			"                tag_signals(tensor_valuation_ring(K, v), E, tag_rows(W(i))).sub( " +
			"                    X(i, A.mul(x, y)), " +
			"                    tag_signals(tensor_valuation_ring(K, v), E, tag_rows(W(i))).mul(X(i, x), " +
			"                        X(i, y)))) = " +
			"            ∅} ∈ " +
			"        U ∧ " +
			"        (Q ∈ S(a, x) ⇔ " +
			"            momentum(Q) ∧ " +
			"            (∀B:set(num → real). ∀δ:real. " +
			"                finite(B) ∧ &0 < δ ⇒ " +
			"                {i:prod(set((num → real)), prod(set(prod((num → real), real)), num)) | " +
			"                    ∃P:((num → real) → real). " +
			"                        P ∈ tag_fail(K, v, m, p, E, V, W(i), G(i), a, X(i, x)) ∧ " +
			"                        (∀u:(num → real). u ∈ B ⇒ |P(u) - Q(u)| < δ)} ∈ " +
			"                U))) ∧ " +
			"    (∀C:set(prod((num → real), real)). ∀x:(num → real). ∀y:(num → real). " +
			"        tag_cuts(C) ∧ x ∈ A.carrier ∧ y ∈ A.carrier ⇒ " +
			"        {i:prod(set((num → real)), prod(set(prod((num → real), real)), num)) | " +
			"            ∃B:set(prod((num → real), real)). " +
			"                C ⊆ B ∧ " +
			"                tag_cuts(B) ∧ " +
			"                (∃Y:(set(prod((num → real), real)) → (num → (num → num) → complex)). " +
			"                ∃L:(set(prod((num → real), real)) → ((num → real) → real)). " +
			"                    tag_partition(K, v, E, V, W(i), B, X(i, x), G(i), Y, L)) ∧ " +
			"                (∃Y:(set(prod((num → real), real)) → (num → (num → num) → complex)). " +
			"                ∃L:(set(prod((num → real), real)) → ((num → real) → real)). " +
			"                    tag_partition(K, v, E, V, W(i), B, X(i, y), G(i), Y, L))} ∈ " +
			"        U)",
	},
})}
