package tensor_local_price

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	"github.com/euc-ai/xugo/library/registry"
)

var ModularIndicesDef = modularIndicesDefThm{family.Define(registry.DefEntry{
	Name:  "ModularIndicesDef",
	Key:   "prop_cd927d4f4c46ef94",
	Deps:  []registry.EntryLike{},
	Const: "modular_indices",
	Type:  "set(B) → site_tensor(complex, B) → set(B → num → num)",
	Equations: []string{
		"∀S:set(B). ∀T:site_tensor(complex, B). " +
			"    modular_indices(S, T) = indexed_functions(S, λs:B. λk:num. 0, T.labels)",
	},
})}

// ModularIndexMembership: a word on the sites is an index of a tensor X on S exactly when it takes a label of
// X at every site — off S the only label is zero, which an index takes there.
var ModularIndexMembership = modularIndexMembershipThm{family.Add(registry.ProofEntry{
	Name: "ModularIndexMembership",
	Key:  "prop_228518e46d9a60ea",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(complex). ∀S:set(B). ∀X:site_tensor(complex, B). ∀x:(B → num → num).",
		Hypotheses: []string{
			"site_tensor_on(R, S, X)",
		},
		Conclusion: "x ∈ modular_indices(S, X) ⇔ ∀s:B. x(s) ∈ X.labels(s)",
	},
		func(
			a *Argument,
			R *Expr[RingOps[Complex]],
			S *Expr[Set[B]],
			X *Expr[SiteTensor[Complex, B]],
			x *Arrow2[B, Nat, Nat],
			onX Fact,
		) {
			padding := a.Have(
				"off S the only label is zero",
				"∀s:B. s ∉ S ⇒ X.labels(s) = {λk:num. 0}",
				By(
					onX,
					At(site_tensor.SiteTensorOnDef.Inst(TypeBinder.BindA[Complex](), TypeBinder.BindB[B]()), R, S, X)),
			)
			a.Do(
				Simp(Fwd(ModularIndicesDef), Fwd(indexed_functions.IndexedFunctionsDef)),
			)
			a.Iff()
			a.Forward(
				"an index takes a label at every site",
				func(b *Argument, index Fact) {
					s := b.FixAs[B]("s")
					indexParts := b.Conjuncts(
						index,
						"on S it takes labels",
						"off S it is zero")
					b.Cases(b.TermAs[Bool]("s ∈ S"))
					b.When(
						"on S the coordinate is a label",
						func(c *Argument, inS Fact) {
							c.Show(
								"the index takes a label at s",
								By(inS, indexParts[0].At(s)))
						})
					b.Otherwise(
						"off S the coordinate is zero, the only label there",
						func(c *Argument, outS Fact) {
							c.Show(
								"zero is the label at s",
								BySets(outS, padding.At(s), indexParts[1].At(s)))
						})
				})
			a.Backward(
				"a word labelled at every site is an index",
				func(b *Argument, labelled Fact) {
					zeroOff := b.Have(
						"off S the word is zero",
						"∀s:B. s ∉ S ⇒ x(s) = λk:num. 0",
						Derive(func(c *Argument) {
							s := c.FixAs[B]("s")
							outS := c.Assume()
							c.Show(
								"the only label off S is zero",
								BySets(outS, padding.At(s), labelled.At(s)))
						}),
					)
					b.Show(
						"so it is labelled on S and zero off it",
						BySets(Normalized, labelled, zeroOff),
					)
				})
		}),
})}

var ModularScaleDef = modularScaleDefThm{family.Define(registry.DefEntry{
	Name:  "ModularScaleDef",
	Key:   "prop_7a74c911c3327794",
	Deps:  []registry.EntryLike{},
	Const: "modular_scale",
	Type:  "complex → site_tensor(complex, B) → site_tensor(complex, B)",
	Equations: []string{
		"∀a:complex. ∀T:site_tensor(complex, B). " +
			"    modular_scale(a, T) = site_tensor_of(T.labels, λy:(B → num → num). a * T.coeff(y))",
	},
})}

var TensorPlaceNormDef = tensorPlaceNormDefThm{family.Define(registry.DefEntry{
	Name: "TensorPlaceNormDef",
	Key:  "prop_77dfa22f6a3e9dbc",
	Deps: []registry.EntryLike{
		ModularIndicesDef,
	},
	Const: "tensor_place_norm",
	Type: "field_ops(complex) → " +
		"set(complex) → " +
		"set(num → real) → " +
		"site_tensor(complex, num → real) → " +
		"real",
	Equations: []string{
		"∀K:field_ops(complex). " +
			"∀P:set(complex). " +
			"∀S:set(num → real). " +
			"∀T:site_tensor(complex, num → real). " +
			"    tensor_place_norm(K, P, S, T) = " +
			"    sup({exp(nf_log_abs(K, P, T.coeff(x))):real | " +
			"            x:((num → real) → num → num) | " +
			"            x ∈ modular_indices(S, T) ∧ T.coeff(x) ≠ complex_of_real(real_of_num(0))} ∪ " +
			"        {real_of_num(0)})",
	},
})}

var TensorValuationRingDef = tensorValuationRingDefThm{family.Define(registry.DefEntry{
	Name:  "TensorValuationRingDef",
	Key:   "prop_9ac77b2738d8f092",
	Deps:  []registry.EntryLike{},
	Const: "tensor_valuation_ring",
	Type:  "field_ops(complex) → set(complex) → ring_ops(complex)",
	Equations: []string{
		"∀K:field_ops(complex). ∀P:set(complex). " +
			"    tensor_valuation_ring(K, P) = " +
			"    restrict_ring(field_ring(K), " +
			"        subring_localization(field_ring(K), ring_of_integers(field_ring(K)), P))",
	},
})}

var TensorResidueScalarDef = tensorResidueScalarDefThm{family.Define(registry.DefEntry{
	Name:  "TensorResidueScalarDef",
	Key:   "prop_6718ad56e1b50aee",
	Deps:  []registry.EntryLike{},
	Const: "tensor_residue_scalar",
	Type:  "field_ops(complex) → set(complex) → complex → set(complex)",
	Equations: []string{
		"∀K:field_ops(complex). ∀P:set(complex). ∀z:complex. " +
			"    tensor_residue_scalar(K, P, z) = " +
			"    ideal_quotient_projection(nf_integers(K), " +
			"        P, " +
			"        εa:complex. a ∈ ring_of_integers(field_ring(K)) ∧ (z = a ∨ nf_log_abs(K, P, z - a) < &0))",
	},
})}

var TensorResidueDef = tensorResidueDefThm{family.Define(registry.DefEntry{
	Name: "TensorResidueDef",
	Key:  "prop_35df10db10f41fc7",
	Deps: []registry.EntryLike{
		TensorResidueScalarDef,
	},
	Const: "tensor_residue",
	Type: "field_ops(complex) → " +
		"set(complex) → " +
		"site_tensor(complex, num → real) → " +
		"site_tensor(set(complex), num → real)",
	Equations: []string{
		"∀K:field_ops(complex). ∀P:set(complex). ∀T:site_tensor(complex, num → real). " +
			"    tensor_residue(K, P, T) = " +
			"    site_tensor_of(T.labels, " +
			"        λx:((num → real) → num → num). tensor_residue_scalar(K, P, T.coeff(x)))",
	},
})}

var IntegralRestrictionDef = integralRestrictionDefThm{family.Define(registry.DefEntry{
	Name: "IntegralRestrictionDef",
	Key:  "prop_e7b4aa8b9dc57812",
	Deps: []registry.EntryLike{
		TensorValuationRingDef,
	},
	Const: "integral_restriction",
	Type: "field_ops(complex) → " +
		"set(complex) → " +
		"set(B) → " +
		"site_tensor(complex, B) → " +
		"site_tensor(complex, B) → " +
		"bool",
	Equations: []string{
		"∀K:field_ops(complex). " +
			"∀P:set(complex). " +
			"∀S:set(B). " +
			"∀X:site_tensor(complex, B). " +
			"∀Y:site_tensor(complex, B). " +
			"    integral_restriction(K, P, S, X, Y) ⇔ " +
			"    site_tensor_on(field_ring(K), S, Y) ∧ " +
			"    reflexive_transitive_closure(λU:site_tensor(complex, B). " +
			"        λV:site_tensor(complex, B). " +
			"        ∃i:B. " +
			"        ∃L:set(num → num). " +
			"        ∃M:((num → num) → (num → num) → complex). " +
			"            i ∈ S ∧ " +
			"            finite(L) ∧ " +
			"            (∀x y:(num → num). M(x, y) ∈ tensor_valuation_ring(K, P).carrier) ∧ " +
			"            U = site_map(field_ring(K), i, L, M, V), " +
			"        X, " +
			"        Y)",
	},
})}

var LocalTensorSoftDef = localTensorSoftDefThm{family.Define(registry.DefEntry{
	Name:  "LocalTensorSoftDef",
	Key:   "prop_4e1257e2d73fa3a0",
	Deps:  []registry.EntryLike{},
	Const: "local_tensor_soft",
	Type:  "real → real → real → real",
	Equations: []string{
		"∀w:real. ∀x:real. ∀y:real. " +
			"    local_tensor_soft(w, x, y) = COND(w = &0, max(x, y), w * log(exp(x / w) + exp(y / w)))",
	},
})}

var LocalPriceDef = localPriceDefThm{family.Define(registry.DefEntry{
	Name: "LocalPriceDef",
	Key:  "prop_7a232b0c64cb7f4f",
	Deps: []registry.EntryLike{
		IntegralRestrictionDef,
		LocalTensorSoftDef,
		ModularScaleDef,
		TensorPlaceNormDef,
	},
	Const: "local_price",
	Type: "field_ops(complex) → " +
		"set(complex) → " +
		"real → " +
		"(site_tensor(complex, num → real) → real) → " +
		"bool",
	Equations: []string{
		"∀K:field_ops(complex). ∀P:set(complex). ∀t:real. ∀p:(site_tensor(complex, num → real) → real). " +
			"    local_price(K, P, t, p) ⇔ " +
			"    p(site_unit⟨A:complex, B:num → real⟩(complex_ring)) = &0 ∧ " +
			"    (∀S:set(num → real). ∀T:site_tensor(complex, num → real). " +
			"        S ⊆ vec_plane ∧ " +
			"        S ≠ ∅ ∧ " +
			"        site_tensor_on(field_ring(K), S, T) ∧ " +
			"        site_nonzero(field_ring(K), T) ⇒ " +
			"        (∀z:complex. " +
			"            z ∈ K.carrier ∧ z ≠ complex_of_real(real_of_num(0)) ⇒ " +
			"            p(modular_scale(z, T)) = p(T) + t * nf_log_abs(K, P, z)) ∧ " +
			"        t * log(tensor_place_norm(K, P, S, T)) ≤ p(T)) ∧ " +
			"    (∀S:set(num → real). " +
			"    ∀T:site_tensor(complex, num → real). " +
			"    ∀U:site_tensor(complex, num → real). " +
			"        S ⊆ vec_plane ∧ " +
			"        S ≠ ∅ ∧ " +
			"        site_tensor_on(field_ring(K), S, T) ∧ " +
			"        site_nonzero(field_ring(K), T) ∧ " +
			"        site_tensor_on(field_ring(K), S, U) ∧ " +
			"        site_nonzero(field_ring(K), U) ⇒ " +
			"        p(site_product(complex_ring, T, U)) = p(T) + p(U) ∧ " +
			"        (integral_restriction(K, P, S, T, U) ⇒ p(T) ≤ p(U)) ∧ " +
			"        p(site_direct_sum(complex_ring, S, T, U)) = " +
			"        local_tensor_soft(plane_width(S), p(T), p(U)))",
	},
})}

var LocalSlopeDef = localSlopeDefThm{family.Define(registry.DefEntry{
	Name: "LocalSlopeDef",
	Key:  "prop_c5030959405e32ac",
	Deps: []registry.EntryLike{
		TensorResidueDef,
		TensorValuationRingDef,
	},
	Const: "local_slope",
	Type: "field_ops(complex) → " +
		"set(complex) → " +
		"(site_tensor(complex, num → real) → real) → " +
		"(site_tensor(set(complex), num → real) → real) → " +
		"bool",
	Equations: []string{
		"∀K:field_ops(complex). " +
			"∀P:set(complex). " +
			"∀p:(site_tensor(complex, num → real) → real). " +
			"∀J:(site_tensor(set(complex), num → real) → real). " +
			"    local_slope(K, P, p, J) ⇔ " +
			"    geom_price(ideal_quotient_ring(nf_integers(K), P), J) ∧ " +
			"    (∀S:set(num → real). ∀T:site_tensor(complex, num → real). " +
			"        S ⊆ vec_plane ∧ " +
			"        S ≠ ∅ ∧ " +
			"        site_tensor_on(tensor_valuation_ring(K, P), S, T) ∧ " +
			"        site_nonzero(ideal_quotient_ring(nf_integers(K), P), tensor_residue(K, P, T)) ⇒ " +
			"        J(tensor_residue(K, P, T)) ≤ p(T))",
	},
})}

var TensorLocalCostDef = tensorLocalCostDefThm{family.Define(registry.DefEntry{
	Name: "TensorLocalCostDef",
	Key:  "prop_4d6518f120aa85b6",
	Deps: []registry.EntryLike{
		TensorPlaceNormDef,
	},
	Const: "tensor_local_cost",
	Type: "field_ops(complex) → " +
		"set(complex) → " +
		"real → " +
		"(site_tensor(complex, num → real) → real) → " +
		"set(num → real) → " +
		"site_tensor(complex, num → real) → " +
		"real",
	Equations: []string{
		"∀K:field_ops(complex). " +
			"∀P:set(complex). " +
			"∀t:real. " +
			"∀H:(site_tensor(complex, num → real) → real). " +
			"∀S:set(num → real). " +
			"∀T:site_tensor(complex, num → real). " +
			"    tensor_local_cost(K, P, t, H, S, T) = H(T) + t * log(tensor_place_norm(K, P, S, T))",
	},
})}

var TensorPriceDomainDef = tensorPriceDomainDefThm{family.Define(registry.DefEntry{
	Name:  "TensorPriceDomainDef",
	Key:   "prop_f27104efc6444516",
	Deps:  []registry.EntryLike{},
	Const: "tensor_price_domain",
	Type:  "set(site_tensor(complex, num → real))",
	Equations: []string{
		"tensor_price_domain = " +
			"{T:site_tensor(complex, num → real) | " +
			"    ∃K:field_ops(complex). ∃S:set(num → real). " +
			"        nf_host(K) ∧ " +
			"        S ⊆ vec_plane ∧ " +
			"        S ≠ ∅ ∧ " +
			"        site_tensor_on(field_ring(K), S, T) ∧ " +
			"        site_nonzero(field_ring(K), T)}",
	},
})}

var TensorArchNormDef = tensorArchNormDefThm{family.Define(registry.DefEntry{
	Name: "TensorArchNormDef",
	Key:  "prop_88597b684d5bf3e4",
	Deps: []registry.EntryLike{
		ModularIndicesDef,
	},
	Const: "tensor_arch_norm",
	Type:  "set(num → real) → site_tensor(complex, num → real) → (complex → complex) → real",
	Equations: []string{
		"∀S:set(num → real). ∀T:site_tensor(complex, num → real). ∀u:(complex → complex). " +
			"    tensor_arch_norm(S, T, u) = " +
			"    real_sqrt( " +
			"        real_sum(modular_indices(S, T), λx:((num → real) → num → num). |u(T.coeff(x))| ^ 2))",
	},
})}

var TensorLocalBoundDef = tensorLocalBoundDefThm{family.Define(registry.DefEntry{
	Name: "TensorLocalBoundDef",
	Key:  "prop_9106281968e6bb32",
	Deps: []registry.EntryLike{
		TensorLocalCostDef,
	},
	Const: "tensor_local_bound",
	Type: "field_ops(complex) → " +
		"set(complex) → " +
		"real → " +
		"(site_tensor(complex, num → real) → real) → " +
		"(site_tensor(complex, num → real) → real) → " +
		"bool",
	Equations: []string{
		"∀K:field_ops(complex). " +
			"∀P:set(complex). " +
			"∀t:real. " +
			"∀H:(site_tensor(complex, num → real) → real). " +
			"∀p:(site_tensor(complex, num → real) → real). " +
			"    tensor_local_bound(K, P, t, H, p) ⇔ " +
			"    ∀S:set(num → real). ∀T:site_tensor(complex, num → real). " +
			"        S ⊆ vec_plane ∧ " +
			"        S ≠ ∅ ∧ " +
			"        site_tensor_on(field_ring(K), S, T) ∧ " +
			"        site_nonzero(field_ring(K), T) ⇒ " +
			"        p(T) ≤ tensor_local_cost(K, P, t, H, S, T)",
	},
})}

var TensorPriceBoxDef = tensorPriceBoxDefThm{family.Define(registry.DefEntry{
	Name: "TensorPriceBoxDef",
	Key:  "prop_269df6f00ea62fee",
	Deps: []registry.EntryLike{
		ModularIndicesDef,
		TensorPriceDomainDef,
	},
	Const: "tensor_price_box",
	Type:  "set((site_tensor(complex, num → real) → real))",
	Equations: []string{
		"tensor_price_box = " +
			"{H:(site_tensor(complex, num → real) → real) | " +
			"    (∀T:site_tensor(complex, num → real). T ∉ tensor_price_domain ⇒ H(T) = &0) ∧ " +
			"    (∀K:field_ops(complex). ∀S:set(num → real). ∀T:site_tensor(complex, num → real). " +
			"        nf_host(K) ∧ " +
			"        S ⊆ vec_plane ∧ " +
			"        S ≠ ∅ ∧ " +
			"        site_tensor_on(field_ring(K), S, T) ∧ " +
			"        site_nonzero(field_ring(K), T) ⇒ " +
			"        &0 ≤ H(T) ∧ H(T) ≤ plane_width(S) * log(&card(modular_indices(S, T))))}",
	},
})}

var TensorArchCostDef = tensorArchCostDefThm{family.Define(registry.DefEntry{
	Name: "TensorArchCostDef",
	Key:  "prop_69a775c57d4f5416",
	Deps: []registry.EntryLike{
		TensorArchNormDef,
	},
	Const: "tensor_arch_cost",
	Type:  "field_ops(complex) → set(num → real) → site_tensor(complex, num → real) → real",
	Equations: []string{
		"∀K:field_ops(complex). ∀S:set(num → real). ∀T:site_tensor(complex, num → real). " +
			"    tensor_arch_cost(K, S, T) = " +
			"    real_sum(nf_embeddings(K), λu:(complex → complex). log(tensor_arch_norm(S, T, u))) / " +
			"    &nf_degree(K)",
	},
})}

var TensorSampleScoreDef = tensorSampleScoreDefThm{family.Define(registry.DefEntry{
	Name: "TensorSampleScoreDef",
	Key:  "prop_d57fc943a6cef0de",
	Deps: []registry.EntryLike{
		TensorArchCostDef,
	},
	Const: "tensor_sample_score",
	Type: "field_ops(complex) → " +
		"set(num → real) → " +
		"site_tensor(complex, num → real) → " +
		"(site_tensor(complex, num → real) → real) → " +
		"set(set(complex)) → " +
		"real → " +
		"(set(complex) → site_tensor(complex, num → real) → real) → " +
		"bool",
	Equations: []string{
		"∀K:field_ops(complex). " +
			"∀S:set(num → real). " +
			"∀T:site_tensor(complex, num → real). " +
			"∀H:(site_tensor(complex, num → real) → real). " +
			"∀V:set(set(complex)). " +
			"∀t:real. " +
			"∀p:(set(complex) → site_tensor(complex, num → real) → real). " +
			"    tensor_sample_score(K, S, T, H, V, t, p) ⇔ " +
			"    &0 ≤ " +
			"    real_sum(V, λP:set(complex). nf_weight(K, P) * (p(P, T) - H(T))) + " +
			"    t * tensor_arch_cost(K, S, T)",
	},
})}

var TensorSampleDef = tensorSampleDefThm{family.Define(registry.DefEntry{
	Name: "TensorSampleDef",
	Key:  "prop_6034d28a942811d9",
	Deps: []registry.EntryLike{
		LocalPriceDef,
		TensorLocalBoundDef,
		TensorSampleScoreDef,
	},
	Const: "tensor_sample",
	Type: "field_ops(complex) → " +
		"set(num → real) → " +
		"site_tensor(complex, num → real) → " +
		"(site_tensor(complex, num → real) → real) → " +
		"set(set(complex)) → " +
		"real → " +
		"(set(complex) → site_tensor(complex, num → real) → real) → " +
		"bool",
	Equations: []string{
		"∀K:field_ops(complex). " +
			"∀S:set(num → real). " +
			"∀T:site_tensor(complex, num → real). " +
			"∀H:(site_tensor(complex, num → real) → real). " +
			"∀V:set(set(complex)). " +
			"∀t:real. " +
			"∀p:(set(complex) → site_tensor(complex, num → real) → real). " +
			"    tensor_sample(K, S, T, H, V, t, p) ⇔ " +
			"    tensor_sample_score(K, S, T, H, V, t, p) ∧ " +
			"    (∀P:set(complex). P ∈ V ⇒ local_price(K, P, t, p(P)) ∧ tensor_local_bound(K, P, t, H, p(P)))",
	},
})}

var TensorComparisonAtDef = tensorComparisonAtDefThm{family.Define(registry.DefEntry{
	Name: "TensorComparisonAtDef",
	Key:  "prop_eca216ff9730c9d9",
	Deps: []registry.EntryLike{
		TensorSampleDef,
	},
	Const: "tensor_comparison_at",
	Type:  "field_ops(complex) → (site_tensor(complex, num → real) → real) → bool",
	Equations: []string{
		"∀K:field_ops(complex). ∀H:(site_tensor(complex, num → real) → real). " +
			"    tensor_comparison_at(K, H) ⇔ " +
			"    geom_price(field_ring(K), H) ∧ " +
			"    (∀S:set(num → real). ∀T:site_tensor(complex, num → real). ∀V:set(set(complex)). ∀t:real. " +
			"        S ⊆ vec_plane ∧ " +
			"        S ≠ ∅ ∧ " +
			"        site_tensor_on(field_ring(K), S, T) ∧ " +
			"        site_nonzero(field_ring(K), T) ∧ " +
			"        site_tensor_on(nf_integers(K), S, T) ∧ " +
			"        finite(V) ∧ " +
			"        (∀P:set(complex). P ∈ V ⇒ nf_prime(K, P)) ∧ " +
			"        &0 < t ⇒ " +
			"        ∃p:(set(complex) → site_tensor(complex, num → real) → real). " +
			"            tensor_sample(K, S, T, H, V, t, p))",
	},
})}

var AdelicComparisonDef = adelicComparisonDefThm{family.Define(registry.DefEntry{
	Name: "AdelicComparisonDef",
	Key:  "prop_a5b29450e15e553",
	Deps: []registry.EntryLike{
		TensorComparisonAtDef,
		TensorPriceBoxDef,
	},
	Const: "adelic_comparison",
	Type:  "(site_tensor(complex, num → real) → real) → bool",
	Equations: []string{
		"∀H:(site_tensor(complex, num → real) → real). " +
			"    adelic_comparison(H) ⇔ " +
			"    H ∈ tensor_price_box ∧ (∀K:field_ops(complex). nf_host(K) ⇒ tensor_comparison_at(K, H))",
	},
})}
