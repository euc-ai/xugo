// definitions.go — the definitional layer of tensor functionals: the structure
// `tensor_functional(K, ν, p)` with its five axioms — ν is the logarithm of a non-archimedean
// absolute value on K, p is ν on scalars, and on the nonzero tensors over K on a finite nonempty
// set of sites of the plane p adds on tensor products, does not increase under an integral
// restriction, and at a direct sum is the soft maximum at the width of the set.

package tensor_functional

import (
	. "github.com/euc-ai/xugo/library/authoring"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/field/ultrametric_log_abs"
	"github.com/euc-ai/xugo/library/registry"
)

// TensorFunctional — p is a tensor functional of the field K with the
// valuation -ν: ν is the logarithm of a non-archimedean absolute value on K;
// p is ν on scalars; and on the nonzero tensors over K on a finite nonempty
// set S of sites of the plane p adds on tensor products, does not increase
// under an integral restriction, and at a direct sum on S is the soft
// maximum at the width of S.
var TensorFunctional = tensorFunctionalThm{family.DefineStructure(registry.DefEntry{
	Name:    "TensorFunctional",
	Key:     "prop_7efa0ec5e525ef7f",
	Const:   "tensor_functional",
	Subject: "p",
	Type:    "field_ops(A) → (A → real) → (site_tensor(A, num → real) → real) → bool",
	Equations: []string{
		"∀K:field_ops(A). ∀ν:(A → real). ∀p:(site_tensor(A, num → real) → real). " +
			"    tensor_functional(K, ν, p) ⇔ " +
			"    ultrametric_log_abs(K, ν) ∧ " +
			"    (∀c:A. " +
			"        c ∈ K.carrier ∧ c ≠ K.zero ⇒ " +
			"        p(site_scalar⟨A:A, B:num → real⟩(field_ring(K), c)) = ν(c)) ∧ " +
			"    (∀S:set(num → real). ∀T U:site_tensor(A, num → real). " +
			"        S ⊆ vec_plane ∧ " +
			"        S ≠ ∅ ∧ " +
			"        site_tensor_on(field_ring(K), S, T) ∧ " +
			"        site_nonzero(field_ring(K), T) ∧ " +
			"        site_tensor_on(field_ring(K), S, U) ∧ " +
			"        site_nonzero(field_ring(K), U) ⇒ " +
			"        p(site_product(field_ring(K), T, U)) = p(T) + p(U)) ∧ " +
			"    (∀S:set(num → real). ∀T U:site_tensor(A, num → real). " +
			"        S ⊆ vec_plane ∧ " +
			"        S ≠ ∅ ∧ " +
			"        site_tensor_on(field_ring(K), S, T) ∧ " +
			"        site_nonzero(field_ring(K), T) ∧ " +
			"        site_tensor_on(field_ring(K), S, U) ∧ " +
			"        site_nonzero(field_ring(K), U) ∧ " +
			"        simultaneous_restriction(K, ν, S, {0}, λe:num. T, λe:num. U) ⇒ " +
			"        p(T) ≤ p(U)) ∧ " +
			"    (∀S:set(num → real). ∀T U:site_tensor(A, num → real). " +
			"        S ⊆ vec_plane ∧ " +
			"        S ≠ ∅ ∧ " +
			"        site_tensor_on(field_ring(K), S, T) ∧ " +
			"        site_nonzero(field_ring(K), T) ∧ " +
			"        site_tensor_on(field_ring(K), S, U) ∧ " +
			"        site_nonzero(field_ring(K), U) ⇒ " +
			"        p(site_direct_sum(field_ring(K), S, T, U)) = " +
			"        local_tensor_soft(plane_width(S), p(T), p(U)))",
	},

	Reading: "ν is the negative of the valuation, the logarithm of an absolute " +
		"value: an element of K is integral when it is zero or ν is at most zero there. " +
		"The trivial valuation is ν identically zero. Zero tensors are outside every clause.",
})}

// TensorFunctionalValuation — ν is the logarithm of a non-archimedean
// absolute value on K.
var TensorFunctionalValuation = tensorFunctionalValuationThm{family.Add(registry.ProofEntry{
	Name:  "TensorFunctionalValuation",
	Key:   "prop_dcc7350ce36fb89d",
	Build: TensorFunctional.Axiom("ultrametric_log_abs(K, ν)"),
})}

// TensorFunctionalScalar — at a nonzero scalar c, p is ν(c).
var TensorFunctionalScalar = tensorFunctionalScalarThm{family.Add(registry.ProofEntry{
	Name: "TensorFunctionalScalar",
	Key:  "prop_6b60600e32161c71",
	Build: TensorFunctional.Axiom(Statement{
		Binders: "∀c:A.",
		Hypotheses: []string{
			"c ∈ K.carrier",
			"c ≠ K.zero",
		},
		Conclusion: "p(site_scalar⟨A:A, B:num → real⟩(field_ring(K), c)) = ν(c)",
	}),
})}

// TensorFunctionalProduct — on nonzero tensors over K on a finite nonempty
// set of sites of the plane, p adds on tensor products.
var TensorFunctionalProduct = tensorFunctionalProductThm{family.Add(registry.ProofEntry{
	Name: "TensorFunctionalProduct",
	Key:  "prop_a09dec78b11f0ce2",
	Build: TensorFunctional.Axiom(Statement{
		Binders: "∀S:set(num → real). ∀T U:site_tensor(A, num → real).",
		Hypotheses: []string{
			"S ⊆ vec_plane",
			"S ≠ ∅",
			"site_tensor_on(field_ring(K), S, T)",
			"site_nonzero(field_ring(K), T)",
			"site_tensor_on(field_ring(K), S, U)",
			"site_nonzero(field_ring(K), U)",
		},
		Conclusion: "p(site_product(field_ring(K), T, U)) = p(T) + p(U)",
	}),
})}

// TensorFunctionalRestriction — on nonzero tensors over K on a finite
// nonempty set of sites of the plane, p does not increase under an integral
// restriction.
var TensorFunctionalRestriction = tensorFunctionalRestrictionThm{family.Add(registry.ProofEntry{
	Name: "TensorFunctionalRestriction",
	Key:  "prop_515f49f152bee21c",
	Build: TensorFunctional.Axiom(Statement{
		Binders: "∀S:set(num → real). ∀T U:site_tensor(A, num → real).",
		Hypotheses: []string{
			"S ⊆ vec_plane",
			"S ≠ ∅",
			"site_tensor_on(field_ring(K), S, T)",
			"site_nonzero(field_ring(K), T)",
			"site_tensor_on(field_ring(K), S, U)",
			"site_nonzero(field_ring(K), U)",
			"simultaneous_restriction(K, ν, S, {0}, λe:num. T, λe:num. U)",
		},
		Conclusion: "p(T) ≤ p(U)",
	}),
})}

// TensorFunctionalDirectSum — on nonzero tensors over K on a finite
// nonempty set S of sites of the plane, p at a direct sum on S is the soft
// maximum at the width of S.
var TensorFunctionalDirectSum = tensorFunctionalDirectSumThm{family.Add(registry.ProofEntry{
	Name: "TensorFunctionalDirectSum",
	Key:  "prop_a352bd24a242289c",
	Build: TensorFunctional.Axiom(Statement{
		Binders: "∀S:set(num → real). ∀T U:site_tensor(A, num → real).",
		Hypotheses: []string{
			"S ⊆ vec_plane",
			"S ≠ ∅",
			"site_tensor_on(field_ring(K), S, T)",
			"site_nonzero(field_ring(K), T)",
			"site_tensor_on(field_ring(K), S, U)",
			"site_nonzero(field_ring(K), U)",
		},
		Conclusion: "p(site_direct_sum(field_ring(K), S, T, U)) = " +
			"local_tensor_soft(plane_width(S), p(T), p(U))",
	}),
})}
