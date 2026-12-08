package exterior_basis

import (
	"github.com/euc-ai/xugo/library/registry"
)

var MaskDef = maskDefThm{family.Define(registry.DefEntry{
	Name:  "MaskDef",
	Key:   "prop_d2ca5e69b067e777",
	Const: "exterior_mask",
	Type:  "num → num → set(num)",
	Equations: []string{
		"∀r a:num. exterior_mask(r, a) = {i:num | i < r ∧ nat_mod(nat_div(a, nat_pow(2, i)), 2) = 1}",
	},
})}

// ExteriorBelowDef — `exterior_below(r, a, i)`: the number of digits of a's
// mask below i, the exponent of the exterior basis's sign.
var ExteriorBelowDef = exteriorBelowDefThm{family.Define(registry.DefEntry{
	Name:  "ExteriorBelowDef",
	Key:   "prop_48e65883f39f8304",
	Deps:  []registry.EntryLike{MaskDef},
	Const: "exterior_below",
	Type:  "num → num → num → num",
	Equations: []string{
		"∀r a i:num. exterior_below(r, a, i) = card({k:num | k ∈ exterior_mask(r, a) ∧ k < i})",
	},
})}

var SlotDef = slotDefThm{family.Define(registry.DefEntry{
	Name:  "SlotDef",
	Key:   "prop_b2565c77a91fbf3b",
	Deps:  []registry.EntryLike{MaskDef, ExteriorBelowDef},
	Const: "exterior_slot",
	Type:  "num → num → num → num",
	Equations: []string{
		"∀r a k:num. " +
			"    exterior_slot(r, a, k) = εi:num. i ∈ exterior_mask(r, a) ∧ exterior_below(r, a, i) = k",
	},
})}

var CliffordMatrixDef = cliffordMatrixDefThm{family.Define(registry.DefEntry{
	Name:  "CliffordMatrixDef",
	Key:   "prop_d8fc88a74f7c354",
	Deps:  []registry.EntryLike{MaskDef, ExteriorBelowDef},
	Const: "koszul_ambient_matrix",
	Type:  "num → (num → complex) → num → num → complex",
	Equations: []string{
		"∀r:num. ∀v:(num → complex). ∀a b:num. " +
			"    koszul_ambient_matrix(r, v, a, b) = " +
			"    COND(a < nat_pow(2, r) ∧ b < nat_pow(2, r), " +
			"        module_sum(complex_add, " +
			"            complex_of_real(&0), " +
			"            {i:num | i < r}, " +
			"            λi:num. " +
			"                COND(i ∉ exterior_mask(r, b) ∧ " +
			"                    exterior_mask(r, a) = insert(i, exterior_mask(r, b)), " +
			"                    COND(nat_mod(exterior_below(r, b, i), 2) = 0, v(i), -v(i)), " +
			"                    COND(i ∉ exterior_mask(r, a) ∧ " +
			"                        exterior_mask(r, b) = insert(i, exterior_mask(r, a)), " +
			"                        COND(nat_mod(exterior_below(r, a, i), 2) = 0, " +
			"                            complex_conj(v(i)), " +
			"                            -complex_conj(v(i))), " +
			"                        complex_of_real(&0)))), " +
			"        complex_of_real(&0))",
	},
})}

// PowerDef — `exterior_power(R, r, P, a, b)`: the matrix of the exterior
// power of the r × r matrix P in the binary basis, the minor of P on the
// rows of a's digits and the columns of b's, both in increasing order, and
// 0 between basis vectors of different degrees.
var PowerDef = powerDefThm{family.Define(registry.DefEntry{
	Name:  "PowerDef",
	Key:   "prop_7a25b43704752b7f",
	Deps:  []registry.EntryLike{MaskDef, SlotDef},
	Const: "exterior_power",
	Type:  "ring_ops(A) → num → (num → num → A) → num → num → A",
	Equations: []string{
		"∀R:ring_ops(A). ∀r:num. ∀P:(num → num → A). ∀a b:num. " +
			"    exterior_power(R, r, P, a, b) = " +
			"    COND(a < nat_pow(2, r) ∧ " +
			"        b < nat_pow(2, r) ∧ " +
			"        card(exterior_mask(r, a)) = card(exterior_mask(r, b)), " +
			"        determinant(R, " +
			"            card(exterior_mask(r, a)), " +
			"            λi:num. λj:num. P(exterior_slot(r, a, i), exterior_slot(r, b, j))), " +
			"        R.zero)",
	},
	Reading: "Only the entries of P below r are read. At a = b = 0 " +
		"the entry is the determinant of the empty matrix, the ring's one.",
})}

// CreateDef — `exterior_create(R, r, i)` is the matrix of the wedge with
// the generator i on the exterior algebra over R with r generators, in
// the binary basis: it takes the basis vector of b to that of b with the
// digit i added, signed by the parity of b's digits below i, and kills
// the basis vectors that already have the digit i.
var CreateDef = createDefThm{family.Define(registry.DefEntry{
	Name:  "CreateDef",
	Key:   "prop_e6768d57477d970d",
	Deps:  []registry.EntryLike{MaskDef, ExteriorBelowDef},
	Const: "exterior_create",
	Type:  "ring_ops(A) → num → num → num → num → A",
	Equations: []string{
		"∀R:ring_ops(A). ∀r i a b:num. " +
			"    exterior_create(R, r, i, a, b) = " +
			"    COND(i ∉ exterior_mask(r, b) ∧ exterior_mask(r, a) = insert(i, exterior_mask(r, b)), " +
			"        alternating_sign(R.one, R.neg, exterior_below(r, b, i)), " +
			"        R.zero)",
	},
})}

// ContractDef — `exterior_contract(R, r, j)` is the matrix of the
// contraction with the dual of the generator j: it takes the basis vector
// of b to that of b with the digit j removed, signed by the parity of b's
// digits below j, and kills the basis vectors without the digit j.
var ContractDef = contractDefThm{family.Define(registry.DefEntry{
	Name:  "ContractDef",
	Key:   "prop_cb92d25b1e660f5f",
	Deps:  []registry.EntryLike{MaskDef, ExteriorBelowDef},
	Const: "exterior_contract",
	Type:  "ring_ops(A) → num → num → num → num → A",
	Equations: []string{
		"∀R:ring_ops(A). ∀r j a b:num. " +
			"    exterior_contract(R, r, j, a, b) = " +
			"    COND(j ∈ exterior_mask(r, b) ∧ exterior_mask(r, a) = delete(exterior_mask(r, b), j), " +
			"        alternating_sign(R.one, R.neg, exterior_below(r, b, j)), " +
			"        R.zero)",
	},
})}
