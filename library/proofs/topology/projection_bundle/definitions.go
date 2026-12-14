package projection_bundle

import (
	"github.com/euc-ai/xugo/library/registry"
)

var ProjectionDef = projectionDefThm{family.Define(registry.DefEntry{
	Name: "ProjectionDef",
	Key:  "prop_32e834759586ac62",
	Reading: "The bound is P.size, shared by every " +
		"point. Dimension zero and the empty base are allowed.",
	Deps:  []registry.EntryLike{ProjectionBundleOpsData.Fields[0], ProjectionBundleOpsData.Fields[1]},
	Const: "continuous_projection_bundle",
	Type:  "set(set(A)) → projection_bundle_ops(A) → bool",
	Equations: []string{
		"∀T:set(set(A)). ∀P:projection_bundle_ops(A). " +
			"    continuous_projection_bundle(T, P) ⇔ " +
			"    is_topology(T) ∧ " +
			"    (∀i j:num. " +
			"        i < P.size ∧ j < P.size ⇒ " +
			"        continuous_map(T, complex_topology, λx:A. P.projection(x, i, j))) ∧ " +
			"    (∀x:A. ∀i j:num. " +
			"        x ∉ ⋃T ∨ P.size ≤ i ∨ P.size ≤ j ⇒ P.projection(x, i, j) = complex_of_real(&0)) ∧ " +
			"    (∀x:A. ∀i j:num. " +
			"        x ∈ ⋃T ∧ i < P.size ∧ j < P.size ⇒ " +
			"        P.projection(x, i, j) = complex_conj(P.projection(x, j, i)) ∧ " +
			"        module_sum(complex_add, " +
			"            complex_of_real(&0), " +
			"            {k:num | k < P.size}, " +
			"            λk:num. P.projection(x, i, k) * P.projection(x, k, j)) = " +
			"        P.projection(x, i, j))",
	},
})}

var TrivialDef = trivialDefThm{family.Define(registry.DefEntry{
	Name:  "TrivialDef",
	Key:   "prop_dfd82fbfa9eadef3",
	Deps:  []registry.EntryLike{ProjectionBundleOpsData.Inj},
	Const: "projection_trivial",
	Type:  "set(set(A)) → num → projection_bundle_ops(A)",
	Equations: []string{
		"∀T:set(set(A)). ∀r:num. " +
			"    projection_trivial(T, r) = " +
			"    mk_projection_bundle(r, " +
			"        λx:A. λi:num. λj:num. " +
			"            COND(x ∈ ⋃T ∧ i < r ∧ i = j, complex_of_real(&1), complex_of_real(&0)))",
	},
})}

var MapDef = mapDefThm{family.Define(registry.DefEntry{
	Name: "MapDef",
	Key:  "prop_5fc3cd4ad6ad289",
	Deps: []registry.EntryLike{
		ProjectionDef,
		ProjectionBundleOpsData.Fields[0],
		ProjectionBundleOpsData.Fields[1],
	},
	Const: "continuous_projection_map",
	Type: "set(set(A)) → " +
		"projection_bundle_ops(A) → " +
		"projection_bundle_ops(A) → " +
		"(A → num → num → complex) → " +
		"bool",
	Equations: []string{
		"∀T:set(set(A)). ∀P Q:projection_bundle_ops(A). ∀U:(A → num → num → complex). " +
			"    continuous_projection_map(T, P, Q, U) ⇔ " +
			"    continuous_projection_bundle(T, P) ∧ " +
			"    continuous_projection_bundle(T, Q) ∧ " +
			"    (∀i j:num. " +
			"        i < Q.size ∧ j < P.size ⇒ continuous_map(T, complex_topology, λx:A. U(x, i, j))) ∧ " +
			"    (∀x:A. ∀i j:num. x ∉ ⋃T ∨ Q.size ≤ i ∨ P.size ≤ j ⇒ U(x, i, j) = complex_of_real(&0)) ∧ " +
			"    (∀x:A. ∀i j:num. " +
			"        x ∈ ⋃T ∧ i < Q.size ∧ j < P.size ⇒ " +
			"        module_sum(complex_add, " +
			"            complex_of_real(&0), " +
			"            {k:num | k < Q.size}, " +
			"            λk:num. Q.projection(x, i, k) * U(x, k, j)) = " +
			"        U(x, i, j) ∧ " +
			"        module_sum(complex_add, " +
			"            complex_of_real(&0), " +
			"            {k:num | k < P.size}, " +
			"            λk:num. U(x, i, k) * P.projection(x, k, j)) = " +
			"        U(x, i, j))",
	},
})}

var InverseDef = inverseDefThm{family.Define(registry.DefEntry{
	Name:  "InverseDef",
	Key:   "prop_620a51fdd97b8e3b",
	Deps:  []registry.EntryLike{ProjectionBundleOpsData.Fields[0], ProjectionBundleOpsData.Fields[1]},
	Const: "projection_inverse_on",
	Type: "set(A) → " +
		"projection_bundle_ops(A) → " +
		"projection_bundle_ops(A) → " +
		"(A → num → num → complex) → " +
		"(A → num → num → complex) → " +
		"bool",
	Equations: []string{
		"∀K:set(A). ∀P Q:projection_bundle_ops(A). ∀U V:(A → num → num → complex). " +
			"    projection_inverse_on(K, P, Q, U, V) ⇔ " +
			"    (∀x:A. ∀i j:num. " +
			"        x ∈ K ∧ i < P.size ∧ j < P.size ⇒ " +
			"        module_sum(complex_add, " +
			"            complex_of_real(&0), " +
			"            {k:num | k < Q.size}, " +
			"            λk:num. V(x, i, k) * U(x, k, j)) = " +
			"        P.projection(x, i, j)) ∧ " +
			"    (∀x:A. ∀i j:num. " +
			"        x ∈ K ∧ i < Q.size ∧ j < Q.size ⇒ " +
			"        module_sum(complex_add, " +
			"            complex_of_real(&0), " +
			"            {k:num | k < P.size}, " +
			"            λk:num. U(x, i, k) * V(x, k, j)) = " +
			"        Q.projection(x, i, j))",
	},
})}

var IsomorphicDef = isomorphicDefThm{family.Define(registry.DefEntry{
	Name:  "IsomorphicDef",
	Key:   "prop_ed9ca357f58830d4",
	Deps:  []registry.EntryLike{MapDef, InverseDef},
	Const: "projection_isomorphic",
	Type:  "set(set(A)) → projection_bundle_ops(A) → projection_bundle_ops(A) → bool",
	Equations: []string{
		"∀T:set(set(A)). ∀P Q:projection_bundle_ops(A). " +
			"    projection_isomorphic(T, P, Q) ⇔ " +
			"    ∃U V:(A → num → num → complex). " +
			"        continuous_projection_map(T, P, Q, U) ∧ " +
			"        continuous_projection_map(T, Q, P, V) ∧ " +
			"        projection_inverse_on(⋃T, P, Q, U, V)",
	},
})}

var SumDef = sumDefThm{family.Define(registry.DefEntry{
	Name: "SumDef",
	Key:  "prop_9e19ad8752e7d8f7",
	Deps: []registry.EntryLike{
		ProjectionBundleOpsData.Inj,
		ProjectionBundleOpsData.Fields[0],
		ProjectionBundleOpsData.Fields[1],
	},
	Const: "projection_sum",
	Type:  "projection_bundle_ops(A) → projection_bundle_ops(A) → projection_bundle_ops(A)",
	Equations: []string{
		"∀P Q:projection_bundle_ops(A). " +
			"    projection_sum(P, Q) = " +
			"    mk_projection_bundle(P.size + Q.size, " +
			"        λx:A. λi:num. λj:num. " +
			"            COND(i < P.size ∧ j < P.size, " +
			"                P.projection(x, i, j), " +
			"                COND(P.size ≤ i ∧ P.size ≤ j ∧ i < P.size + Q.size ∧ j < P.size + Q.size, " +
			"                    Q.projection(x, i - P.size, j - P.size), " +
			"                    complex_of_real(&0))))",
	},
})}

var TensorDef = tensorDefThm{family.Define(registry.DefEntry{
	Name: "TensorDef",
	Key:  "prop_4efbe13e86b74d5a",
	Deps: []registry.EntryLike{
		ProjectionBundleOpsData.Inj,
		ProjectionBundleOpsData.Fields[0],
		ProjectionBundleOpsData.Fields[1],
	},
	Const: "projection_tensor",
	Type:  "projection_bundle_ops(A) → projection_bundle_ops(A) → projection_bundle_ops(A)",
	Equations: []string{
		"∀P Q:projection_bundle_ops(A). " +
			"    projection_tensor(P, Q) = " +
			"    mk_projection_bundle(P.size * Q.size, " +
			"        λx:A. λi:num. λj:num. " +
			"            COND(i < P.size * Q.size ∧ j < P.size * Q.size, " +
			"                P.projection(x, nat_div(i, Q.size), nat_div(j, Q.size)) * " +
			"                Q.projection(x, nat_mod(i, Q.size), nat_mod(j, Q.size)), " +
			"                complex_of_real(&0)))",
	},
})}

var PullbackDef = pullbackDefThm{family.Define(registry.DefEntry{
	Name: "PullbackDef",
	Key:  "prop_4bbf00536e00638b",
	Deps: []registry.EntryLike{
		ProjectionBundleOpsData.Inj,
		ProjectionBundleOpsData.Fields[0],
		ProjectionBundleOpsData.Fields[1],
	},
	Const: "projection_pullback",
	Type:  "set(set(A)) → (A → B) → projection_bundle_ops(B) → projection_bundle_ops(A)",
	Equations: []string{
		"∀T:set(set(A)). ∀f:(A → B). ∀P:projection_bundle_ops(B). " +
			"    projection_pullback(T, f, P) = " +
			"    mk_projection_bundle(P.size, " +
			"        λx:A. λi:num. λj:num. COND(x ∈ ⋃T, P.projection(f(x), i, j), complex_of_real(&0)))",
	},
})}

var RankDef = rankDefThm{family.Define(registry.DefEntry{
	Name:  "RankDef",
	Key:   "prop_91950295d029a093",
	Deps:  []registry.EntryLike{ProjectionBundleOpsData.Fields[0], ProjectionBundleOpsData.Fields[1]},
	Const: "projection_rank",
	Type:  "projection_bundle_ops(A) → A → num",
	Equations: []string{
		"∀P:projection_bundle_ops(A). ∀x:A. " +
			"    projection_rank(P, x) = " +
			"    εr:num. real_sum({i:num | i < P.size}, λi:num. re(P.projection(x, i, i))) = &r",
	},
})}

var TotalSpaceDef = totalSpaceDefThm{family.Define(registry.DefEntry{
	Name:  "TotalSpaceDef",
	Key:   "prop_67fef921ab6e269e",
	Deps:  []registry.EntryLike{ProjectionBundleOpsData.Fields[0], ProjectionBundleOpsData.Fields[1]},
	Const: "projection_total_space",
	Type:  "set(set(A)) → projection_bundle_ops(A) → set(prod(A, num → complex))",
	Equations: []string{
		"∀T:set(set(A)). ∀P:projection_bundle_ops(A). " +
			"    projection_total_space(T, P) = " +
			"    {p:prod(A, num → complex) | " +
			"        fst(p) ∈ ⋃T ∧ " +
			"        (∀i:num. P.size ≤ i ⇒ snd(p)(i) = complex_of_real(&0)) ∧ " +
			"        (∀i:num. " +
			"            i < P.size ⇒ " +
			"            module_sum(complex_add, " +
			"                complex_of_real(&0), " +
			"                {k:num | k < P.size}, " +
			"                λk:num. P.projection(fst(p), i, k) * snd(p)(k)) = " +
			"            snd(p)(i))}",
	},
})}

var TotalTopologyDef = totalTopologyDefThm{family.Define(registry.DefEntry{
	Name:  "TotalTopologyDef",
	Key:   "prop_fb1e19b94e5e3981",
	Deps:  []registry.EntryLike{TotalSpaceDef, ProjectionBundleOpsData.Fields[0]},
	Const: "projection_total_topology",
	Type:  "set(set(A)) → projection_bundle_ops(A) → set(set(prod(A, num → complex)))",
	Equations: []string{
		"∀T:set(set(A)). ∀P:projection_bundle_ops(A). " +
			"    projection_total_topology(T, P) = " +
			"    subtopology(product_topology(T, complex_coordinate_topology(P.size)), " +
			"        projection_total_space(T, P))",
	},
})}
