// definitions.go — the ring of ℓ-adic integers on compatible residue
// sequences, and the module an inverse limit of ℓ-power torsion modules
// is over it.

package adic_integers

import (
	_ "github.com/euc-ai/xugo/library/proofs/algebra/module/derived_limit"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/module/principal_ideal_domain"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/ring/characteristic_zero"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/ring/integral_domain"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_homomorphism"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_ideal"
	_ "github.com/euc-ai/xugo/library/proofs/int_num/int_div_rem"
	_ "github.com/euc-ai/xugo/library/proofs/int_num/int_pow"
	_ "github.com/euc-ai/xugo/library/proofs/int_num/int_real_lift"
	_ "github.com/euc-ai/xugo/library/proofs/nat_num/nat_prime"
	"github.com/euc-ai/xugo/library/registry"
)

// AdicIntegerRingDef — The ℓ-adic integers: compatible residues modulo ℓ^k, with residuewise operations.
var AdicIntegerRingDef = adicIntegerRingDefThm{family.Define(registry.DefEntry{
	Name:  "AdicIntegerRingDef",
	Key:   "prop_9beeb59820ee7482",
	Const: "adic_integer_ring",
	Type:  "num → ring_ops(num → int)",
	Equations: []string{
		"∀l:num. " +
			"    adic_integer_ring(l) = " +
			"    mk_ring(λa:(num → int). λb:(num → int). λk:num. int_rem(a(k) + b(k), int_pow(&l, k)), " +
			"        λk:num. 0, " +
			"        λa:(num → int). λk:num. int_rem(-a(k), int_pow(&l, k)), " +
			"        λa:(num → int). λb:(num → int). λk:num. int_rem(a(k) * b(k), int_pow(&l, k)), " +
			"        λk:num. int_rem(1, int_pow(&l, k)), " +
			"        λa:(num → int). λb:(num → int). λk:num. int_rem(a(k) - b(k), int_pow(&l, k)), " +
			"        {a:(num → int) | " +
			"            ∀k:num. 0 ≤ a(k) ∧ a(k) < int_pow(&l, k) ∧ int_rem(a(k + 1), int_pow(&l, k)) = a(k)})",
	},
	Reading: "A point is a sequence whose k-th term is the residue modulo ℓ^k, so its " +
		"term at 0 is 0 and the one of the ring is 0 there and 1 above. At ℓ = 1 the ring " +
		"is the zero ring, and at ℓ = 0 the carrier is empty: the theorems ask ℓ to be prime.",
})}

// AdicLimitModuleDef — The inverse limit of a tower of abelian groups, a residue sequence acting coordinate by coordinate.
var AdicLimitModuleDef = adicLimitModuleDefThm{family.Define(registry.DefEntry{
	Name:  "AdicLimitModuleDef",
	Key:   "prop_6481a3bf4a397b59",
	Const: "adic_limit_module",
	Type:  "(num → module_ops(int, B)) → (num → B → B) → module_ops(num → int, num → B)",
	Equations: []string{
		"∀M:(num → module_ops(int, B)). ∀f:(num → B → B). " +
			"    adic_limit_module(M, f) = " +
			"    mk_module(sequence_module(M).add, " +
			"        sequence_module(M).zero, " +
			"        sequence_module(M).neg, " +
			"        λa:(num → int). λs:(num → B). λk:num. M(k).smul(a(k), s(k)), " +
			"        inverse_limit(M, f))",
	},
	Reading: "The scalar a acts on the k-th coordinate through its k-th residue, an integer. " +
		"The record does not read ℓ; it is a module over the ℓ-adic integers once ℓ^k annihilates " +
		"the k-th module, which is what makes the action independent of the representative.",
})}
