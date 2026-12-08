// definitions.go — the sheaves of the étale site of a curve held by two
// charts that its cohomology is computed from: the units, the roots of
// unity, the units of the function field and the divisors, and the map
// that sends a function to its divisor.

package curve_etale_sheaves

import (
	_ "github.com/euc-ai/xugo/library/proofs/algebra/field/algebraic_element"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/field/field_automorphism"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/field/galois_cohomology"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/group/group_homomorphism"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/group/group_isomorphism"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/group/quotient_group"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/group/symmetric_group"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/module/chain_complex"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/module/function_module"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/module/linear_independence"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/module/tate_module"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/ring/adic_integers"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/ring/characteristic_zero"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_ideal"
	_ "github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	_ "github.com/euc-ai/xugo/library/proofs/category/category"
	_ "github.com/euc-ai/xugo/library/proofs/category/site/cech/cech_complex"
	_ "github.com/euc-ai/xugo/library/proofs/category/site/cech/cech_transport"
	_ "github.com/euc-ai/xugo/library/proofs/category/site/cech/first_cech"
	_ "github.com/euc-ai/xugo/library/proofs/category/site/cech/first_cech_sequence"
	_ "github.com/euc-ai/xugo/library/proofs/category/site/cech/pointed_presheaf"
	_ "github.com/euc-ai/xugo/library/proofs/category/site/sheaf_cohomology"
	_ "github.com/euc-ai/xugo/library/proofs/category/site/site"
	_ "github.com/euc-ai/xugo/library/proofs/category/site/site_isomorphism"
	_ "github.com/euc-ai/xugo/library/proofs/category/site/site_points"
	_ "github.com/euc-ai/xugo/library/proofs/int_num/int_real_lift"
	_ "github.com/euc-ai/xugo/library/proofs/nat_num/nat_prime"
	_ "github.com/euc-ai/xugo/library/proofs/scheme/curve_degree"
	_ "github.com/euc-ai/xugo/library/proofs/scheme/curve_tate_module"
	_ "github.com/euc-ai/xugo/library/proofs/scheme/etale/curve/curve_etale_objects"
	_ "github.com/euc-ai/xugo/library/proofs/scheme/geometric_curve"
	_ "github.com/euc-ai/xugo/library/proofs/scheme/kummer_pair"
	_ "github.com/euc-ai/xugo/library/proofs/scheme/regular_point"
	"github.com/euc-ai/xugo/library/registry"
)

// EtaleUnitsDef — The units of the functions regular on an object, as a module over the integers.
var EtaleUnitsDef = etaleUnitsDefThm{family.Define(registry.DefEntry{
	Name:  "EtaleUnitsDef",
	Key:   "prop_4ddaf1fa4ab57bee",
	Const: "etale_units",
	Type:  "field_ops(A) → prod(set(A), prod(set(A), set(A))) → module_ops(int, A)",
	Equations: []string{
		"∀F:field_ops(A). ∀U:prod(set(A), prod(set(A), set(A))). " +
			"    etale_units(F, U) = " +
			"    group_integer_module(restrict_group(field_units(F), " +
			"            {u:A | ring_unit(restrict_ring(field_ring(F), fst(U) ∩ fst(snd(U))), u)}))",
	},
	Reading: "The functions regular on the object are the common members of its two " +
		"chart rings; their units are a group under the product of the field, read as a " +
		"module over the integers with the product as its sum, the one of the field as its " +
		"zero and an integer acting by the power. Along a morphism a section is carried by " +
		"the morphism's map of functions. This is the multiplicative group of the site.",
})}

// EtaleRootsOfUnityDef — The n-th roots of unity among the functions regular on an object.
var EtaleRootsOfUnityDef = etaleRootsOfUnityDefThm{family.Define(registry.DefEntry{
	Name:  "EtaleRootsOfUnityDef",
	Key:   "prop_9da02e1c185a422b",
	Const: "etale_roots_of_unity",
	Type:  "field_ops(A) → num → prod(set(A), prod(set(A), set(A))) → module_ops(int, A)",
	Equations: []string{
		"∀F:field_ops(A). ∀n:num. ∀U:prod(set(A), prod(set(A), set(A))). " +
			"    etale_roots_of_unity(F, n, U) = " +
			"    restrict_module(etale_units(F, U), " +
			"        {u:A | u ∈ etale_units(F, U).carrier ∧ monoid_pow(F.mul, F.one, u, n) = F.one})",
	},
	Deps: []registry.EntryLike{EtaleUnitsDef},
	Reading: "The submodule of the units cut by the n-th power, with the units' operations. " +
		"At n = 0 it is all the units and at n = 1 only the one. On a connected object over an " +
		"algebraically closed field of constants these are the n-th roots of unity of the constants.",
})}

// EtaleRationalUnitsDef — The nonzero members of the function field of an object, as a module over the integers.
var EtaleRationalUnitsDef = etaleRationalUnitsDefThm{family.Define(registry.DefEntry{
	Name:  "EtaleRationalUnitsDef",
	Key:   "prop_51c19ef6dda29e0c",
	Const: "etale_rational_units",
	Type:  "field_ops(A) → prod(set(A), prod(set(A), set(A))) → module_ops(int, A)",
	Equations: []string{
		"∀F:field_ops(A). ∀U:prod(set(A), prod(set(A), set(A))). " +
			"    etale_rational_units(F, U) = " +
			"    group_integer_module(restrict_group(field_units(F), etale_chart_field(F, U) ∖ {F.zero}))",
	},
	Reading: "The multiplicative group of the function field, the units of the " +
		"generic point: a sheaf that depends on the object only through its function " +
		"field. It holds the units of the object, and the quotient is the divisors.",
})}

// EtaleDivisorsDef — The divisors of an object: the integer functions of finite support on its closed points.
var EtaleDivisorsDef = etaleDivisorsDefThm{family.Define(registry.DefEntry{
	Name:  "EtaleDivisorsDef",
	Key:   "prop_16299e260667b595",
	Const: "etale_divisors",
	Type: "field_ops(A) → " +
		"prod(set(A), prod(set(A), set(A))) → " +
		"module_ops(int, prod(set(A), set(A)) → int)",
	Equations: []string{
		"∀F:field_ops(A). ∀U:prod(set(A), prod(set(A), set(A))). " +
			"    etale_divisors(F, U) = " +
			"    restrict_module(indexed_product_module(etale_chart_points(F, U), " +
			"            λP:prod(set(A), set(A)). regular_module(int_ring)), " +
			"        {s:prod(set(A), set(A)) → int | " +
			"            s ∈ " +
			"            indexed_product_module(etale_chart_points(F, U), " +
			"                λP:prod(set(A), set(A)). regular_module(int_ring)).carrier ∧ " +
			"            finite({x:prod(set(A), set(A)) | " +
			"                    x ∈ etale_chart_points(F, U) ∧ s(x) ≠ regular_module(int_ring).zero})})",
	},
	Reading: "A divisor is zero off the closed points of the object and nonzero " +
		"at finitely many of them. The record is the module of finitely supported " +
		"functions of pointed_presheaf.PointedPresheafCechAcyclic at the closed points " +
		"with the integers at each; along a morphism a divisor is pulled back by the " +
		"map of closed points, with no multiplicity, the morphisms being unramified.",
})}

// EtaleDivisorMapDef — The divisor of a function on an object: its order at each closed point.
var EtaleDivisorMapDef = etaleDivisorMapDefThm{family.Define(registry.DefEntry{
	Name:  "EtaleDivisorMapDef",
	Key:   "prop_f506206c48d658d0",
	Const: "etale_divisor_map",
	Type:  "field_ops(A) → prod(set(A), prod(set(A), set(A))) → A → prod(set(A), set(A)) → int",
	Equations: []string{
		"∀F:field_ops(A). ∀U:prod(set(A), prod(set(A), set(A))). ∀g:A. ∀P:prod(set(A), set(A)). " +
			"    etale_divisor_map(F, U, g, P) = " +
			"    COND(P ∈ etale_chart_points(F, U), " +
			"        regular_point_order(restrict_ring(field_ring(F), etale_chart_field(F, U)), " +
			"            fst(U), " +
			"            fst(snd(U)), " +
			"            P, " +
			"            g), " +
			"        int_of_num(0))",
	},
	Reading: "The order is regular_point_order in the function field of the object, " +
		"positive at a zero; off the closed points the value is zero. For a nonzero function on " +
		"a regular object it has finite support, so it is a divisor, and the map is additive " +
		"from the product of functions to the sum of divisors. Nothing is asked of g here.",
})}
