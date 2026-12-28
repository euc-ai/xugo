package two_slot_length

import (
	"github.com/euc-ai/xugo/library/registry"
)

var SlotPairModuleDef = slotPairModuleDefThm{family.Define(registry.DefEntry{
	Name:  "SlotPairModuleDef",
	Key:   "prop_80b5ec44ef3029d1",
	Deps:  []registry.EntryLike{},
	Const: "slot_pair_module",
	Type: "num → " +
		"set(complex) → " +
		"num → " +
		"num → " +
		"module_ops(num → num → set(complex), " +
		"    prod(set(num → num → set(complex)), set(num → num → set(complex))))",
	Equations: []string{
		"∀p:num. ∀O:set(complex). ∀j m:num. " +
			"    slot_pair_module(p, O, j, m) = " +
			"    product_module(quotient_module(regular_module(tilt_witt_ring(p, O)), " +
			"            ideal_span(tilt_witt_ring(p, O), {witt_xi(p, O, 0)})), " +
			"        quotient_module(regular_module(tilt_witt_ring(p, O)), " +
			"            ideal_span(tilt_witt_ring(p, O), " +
			"                {monoid_pow(tilt_witt_ring(p, O).mul, " +
			"                        tilt_witt_ring(p, O).one, " +
			"                        witt_xi(p, O, j), " +
			"                        m)})))",
	},
	Reading: "The module of two slots on one component over the Witt vectors A of the tilt: the " +
		"sum of A modulo ξ_0, a slot of order one at shift 0, and A modulo ξ_j^m, a slot of order m " +
		"at shift j. An element is a pair of residue classes. At m = 0 the second summand is zero.",
})}

var SlotPairClassDef = slotPairClassDefThm{family.Define(registry.DefEntry{
	Name:  "SlotPairClassDef",
	Key:   "prop_c60b36c5a4bdb96f",
	Deps:  []registry.EntryLike{},
	Const: "slot_pair_class",
	Type: "num → " +
		"set(complex) → " +
		"num → " +
		"num → " +
		"(num → num → set(complex)) → " +
		"(num → num → set(complex)) → " +
		"prod(set(num → num → set(complex)), set(num → num → set(complex)))",
	Equations: []string{
		"∀p:num. ∀O:set(complex). ∀j m:num. ∀a c:(num → num → set(complex)). " +
			"    slot_pair_class(p, O, j, m, a, c) = " +
			"    (ideal_quotient_projection(tilt_witt_ring(p, O), " +
			"            ideal_span(tilt_witt_ring(p, O), {witt_xi(p, O, 0)}), " +
			"            a), " +
			"        ideal_quotient_projection(tilt_witt_ring(p, O), " +
			"            ideal_span(tilt_witt_ring(p, O), " +
			"                {monoid_pow(tilt_witt_ring(p, O).mul, " +
			"                        tilt_witt_ring(p, O).one, " +
			"                        witt_xi(p, O, j), " +
			"                        m)}), " +
			"            c))",
	},
	Reading: "The element of the module of two slots with representatives " +
		"a and c: the class of a modulo ξ_0 and the class of c modulo ξ_j^m.",
})}

var SlotPairDiagonalDef = slotPairDiagonalDefThm{family.Define(registry.DefEntry{
	Name: "SlotPairDiagonalDef",
	Key:  "prop_b8f0f2deff3171c",
	Deps: []registry.EntryLike{
		SlotPairClassDef,
	},
	Const: "slot_pair_diagonal",
	Type: "num → " +
		"set(complex) → " +
		"num → " +
		"num → " +
		"set(prod(set(num → num → set(complex)), set(num → num → set(complex))))",
	Equations: []string{
		"∀p:num. ∀O:set(complex). ∀j m:num. " +
			"    slot_pair_diagonal(p, O, j, m) = " +
			"    {slot_pair_class(p, O, j, m, a, a) | " +
			"        a:(num → num → set(complex)) | " +
			"        a ∈ tilt_witt_ring(p, O).carrier}",
	},
	Reading: "The diagonal of the module of two slots: the pairs " +
		"of classes that one Witt vector represents in both slots at once.",
})}

var SlotPairCorrectionsDef = slotPairCorrectionsDefThm{family.Define(registry.DefEntry{
	Name: "SlotPairCorrectionsDef",
	Key:  "prop_947e7beeffe053ab",
	Deps: []registry.EntryLike{
		SlotPairModuleDef,
		SlotPairDiagonalDef,
	},
	Const: "slot_pair_corrections",
	Type: "num → " +
		"set(complex) → " +
		"num → " +
		"num → " +
		"(num → num → set(complex)) → " +
		"(num → num → set(complex)) → " +
		"set(prod(set(num → num → set(complex)), set(num → num → set(complex))))",
	Equations: []string{
		"∀p:num. ∀O:set(complex). ∀j m:num. ∀h b:(num → num → set(complex)). " +
			"    slot_pair_corrections(p, O, j, m, h, b) = " +
			"    {slot_pair_module(p, O, j, m).smul(h, " +
			"            slot_pair_module(p, O, j, m).add(d, slot_pair_module(p, O, j, m).smul(b, n))) | " +
			"        d:prod(set(num → num → set(complex)), set(num → num → set(complex))), " +
			"        n:prod(set(num → num → set(complex)), set(num → num → set(complex))) | " +
			"        d ∈ slot_pair_diagonal(p, O, j, m) ∧ n ∈ slot_pair_module(p, O, j, m).carrier}",
	},
	Reading: "The submodule h·(D + b·N) of the module N of two slots, D its " +
		"diagonal. With b = 1 it is h·N, with b = 0 it is h·D, and with h = 1 it is D + b·N.",
})}

var SlotPairCokernelDef = slotPairCokernelDefThm{family.Define(registry.DefEntry{
	Name: "SlotPairCokernelDef",
	Key:  "prop_696f5c93ec2886f1",
	Deps: []registry.EntryLike{
		SlotPairModuleDef,
		SlotPairCorrectionsDef,
	},
	Const: "slot_pair_cokernel",
	Type: "num → " +
		"set(complex) → " +
		"num → " +
		"num → " +
		"(num → num → set(complex)) → " +
		"(num → num → set(complex)) → " +
		"module_ops(num → num → set(complex), " +
		"    set(prod(set(num → num → set(complex)), set(num → num → set(complex)))))",
	Equations: []string{
		"∀p:num. ∀O:set(complex). ∀j m:num. ∀h b:(num → num → set(complex)). " +
			"    slot_pair_cokernel(p, O, j, m, h, b) = " +
			"    quotient_module(slot_pair_module(p, O, j, m), slot_pair_corrections(p, O, j, m, h, b))",
	},
})}

var SlotPairEnergyLengthDef = slotPairEnergyLengthDefThm{family.Define(registry.DefEntry{
	Name: "SlotPairEnergyLengthDef",
	Key:  "prop_bb0d317c6928141b",
	Deps: []registry.EntryLike{
		SlotPairCokernelDef,
	},
	Const: "slot_pair_energy_length",
	Type:  "num → set(complex) → num → num → num → real → real → real",
	Equations: []string{
		"∀p:num. ∀O:set(complex). ∀j m P:num. ∀x y:real. " +
			"    slot_pair_energy_length(p, O, j, m, P, x, y) = " +
			"    sup({tilt_length(p, " +
			"                O, " +
			"                slot_pair_cokernel(p, " +
			"                    O, " +
			"                    j, " +
			"                    m, " +
			"                    tilt_witt_ring(p, O).mul(integer_map(tilt_witt_ring(p, O), int_of_num(P)), " +
			"                        witt_teichmuller(tilt_ring(p, O), z)), " +
			"                    witt_teichmuller(tilt_ring(p, O), w))) | " +
			"            z:(num → set(complex)), " +
			"            w:(num → set(complex)) | " +
			"            z ∈ tilt_ring(p, O).carrier ∧ " +
			"            z ≠ tilt_ring(p, O).zero ∧ " +
			"            w ∈ tilt_ring(p, O).carrier ∧ " +
			"            w ≠ tilt_ring(p, O).zero ∧ " +
			"            tilt_value(p, O, z) ≤ x ∧ " +
			"            tilt_value(p, O, w) ≤ y})",
	},
	Reading: "The colength of two slots at real energies x and y, with the integer P " +
		"for prefix: the supremum of the lengths of the cokernels whose two Teichmüller " +
		"representatives have values at most x and at most y. It is meant for x ≥ 0 and y ≥ 0.",
})}

// WindowContactDef — the contact of the two windows at the place of the
// valuation ring O above the prime p, at the first power of p: the sum, over
// the labels g, of the number M of far leaves times log p / p times the
// integral against du/u² over the frequencies u at which the label g lies in
// the near band and the label Fr∘g at the frequency p · u in the far band, Fr
// the Frobenius of the place in the group of the host field.
var WindowContactDef = windowContactDefThm{family.Define(registry.DefEntry{
	Name:  "WindowContactDef",
	Key:   "prop_48ef7f5734908665",
	Const: "window_contact",
	Type:  "double_window → num → set(complex) → real",
	Equations: []string{
		"∀𝒲:double_window. ∀p:num. ∀O:set(complex). " +
			"    window_contact(𝒲, p, O) = " +
			"    Σ_{g∈nf_group(𝒲.host).carrier} &window_far_leaves(𝒲.offset) * " +
			"    log(&p) / " +
			"    &p * " +
			"    lebesgue_integral(λu:real. " +
			"            window_band(𝒲.base, 𝒲.width, permutation_identity, &0, g, u) * " +
			"            window_band(𝒲.base, " +
			"                𝒲.width, " +
			"                𝒲.frobenius, " +
			"                𝒲.offset, " +
			"                place_frobenius(p, O, 𝒲.host) * g, " +
			"                &p * u) / " +
			"            u ^ 2)",
	},
	Reading: "It is the term of the shift one of the cross term of the two windows at the place. " +
		"With l < u the ends of the frequencies of the near band that p carries into the far band, it is " +
		"M · log p / p · (1/l − 1/u) times the number of labels over the identity of the base field that " +
		"the Frobenius of the place carries to labels over the Frobenius class of the window, and it " +
		"vanishes unless exp(x − b) < p < exp(x + b). Tapping the difference of a near and a far output " +
		"modulo a power of p, with the jets of both supplied, costs this much less than its capacity.",
})}
