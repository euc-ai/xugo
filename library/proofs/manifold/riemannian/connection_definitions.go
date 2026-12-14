// The coframe structure coefficients give the skew torsion-free connection explicitly.

package riemannian

import (
	_ "github.com/euc-ai/xugo/library/proofs/vector/vec_form"
	"github.com/euc-ai/xugo/library/registry"
)

var structureCoefficientsDef = structureCoefficientsDefThm{family.Define(registry.DefEntry{
	Name:  "structureCoefficientsDef",
	Key:   "prop_b878003ea1a65149",
	Const: "riemannian_structure_coefficients",
	Type: "num → " +
		"set(num → real) → " +
		"((num → real) → num → num → real) → " +
		"((num → real) → num → num → real) → " +
		"(num → real) → " +
		"num → " +
		"num → " +
		"num → " +
		"real",
	Dimensions: []string{"n"},
	Deps:       []registry.EntryLike{coframeDef},
	Reading: "The last two indices are the two ordered frame vectors fed into dθ. This fixes " +
		"the sign of the structure coefficients; all inactive indices and points outside U give zero.",
	Equations: []string{
		"∀n:num. " +
			"∀U:set(num → real). " +
			"∀G E:((num → real) → num → num → real). " +
			"∀y:(num → real). " +
			"∀a b d:num. " +
			"    riemannian_structure_coefficients⟨n⟩(U, G, E, y, a, b, d) = " +
			"    COND(a < n ∧ b < n ∧ d < n ∧ y ∈ U, " +
			"        vec_exterior_derivative⟨n⟩(U, " +
			"            1, " +
			"            riemannian_coframe⟨n⟩(U, G, E, a, 0), " +
			"            y, " +
			"            «frame pair»(n, E, y, b, d)), " +
			"        &0)",
	},
})}

var ConnectionDef = connectionDefThm{family.Define(registry.DefEntry{
	Name:  "ConnectionDef",
	Key:   "prop_2851a302b8a6b32a",
	Const: "riemannian_connection",
	Type: "num → " +
		"set(num → real) → " +
		"((num → real) → num → num → real) → " +
		"((num → real) → num → num → real) → " +
		"(num → num → (num → real) → (num → num → real) → real)",
	Dimensions: []string{"n"},
	Deps:       []registry.EntryLike{structureCoefficientsDef, coframeDef},
	Reading: "The coefficient of θ^d in A_ab is one half of c^a_bd + c^b_da " +
		"- c^d_ab. This sign gives dθ+A∧θ=0. The connection is a square matrix of " +
		"one-forms on U in a local orthonormal frame, normalized outside U.",
	Equations: []string{
		"∀n:num. " +
			"∀U:set(num → real). " +
			"∀G E:((num → real) → num → num → real). " +
			"∀a b:num. " +
			"∀y:(num → real). " +
			"∀P:(num → num → real). " +
			"    riemannian_connection⟨n⟩(U, G, E, a, b, y, P) = " +
			"    COND(a < n ∧ b < n ∧ y ∈ U, " +
			"        (&1 / &2) * " +
			"        (Σ_{d<n} (riemannian_structure_coefficients⟨n⟩(U, G, E, y, a, b, d) + riemannian_structure_coefficients⟨n⟩(U, G, E, y, b, d, a) - riemannian_structure_coefficients⟨n⟩(U, G, E, y, d, a, b)) * " +
			"            riemannian_coframe⟨n⟩(U, G, E, d, 0, y, P)), " +
			"        &0)",
	},
})}
