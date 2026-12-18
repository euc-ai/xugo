package unit_theorem

import (
	"github.com/euc-ai/xugo/library/registry"
)

var NfUnitsDef = nfUnitsDefThm{family.Define(registry.DefEntry{
	Name:  "NfUnitsDef",
	Key:   "prop_67129e7d391e520d",
	Deps:  []registry.EntryLike{},
	Const: "nf_units",
	Type:  "field_ops(complex) → set(complex)",
	Equations: []string{
		"∀K:field_ops(complex). nf_units(K) = {x:complex | ring_unit(nf_integers(K), x)}",
	},
})}

var NfRootsDef = nfRootsDefThm{family.Define(registry.DefEntry{
	Name:  "NfRootsDef",
	Key:   "prop_832fee346a8a6f67",
	Deps:  []registry.EntryLike{},
	Const: "nf_roots",
	Type:  "field_ops(complex) → set(complex)",
	Equations: []string{
		"∀K:field_ops(complex). " +
			"    nf_roots(K) = " +
			"    {x:complex | " +
			"        x ∈ K.carrier ∧ " +
			"        (∃n:num. 0 < n ∧ monoid_pow(complex_mul, complex_of_real(&1), x, n) = &1)}",
	},
})}

var NfCoverDef = nfCoverDefThm{family.Define(registry.DefEntry{
	Name: "NfCoverDef",
	Key:  "prop_e2d9a70a3c7bde24",
	Deps: []registry.EntryLike{
		NfUnitsDef,
	},
	Const: "nf_cover",
	Type:  "field_ops(complex) → real → bool",
	Equations: []string{
		"∀K:field_ops(complex). ∀R:real. " +
			"    nf_cover(K, R) ⇔ " +
			"    &0 ≤ R ∧ " +
			"    (∀t:((complex → complex) → real). " +
			"        Σ_{u∈nf_arch(K)} real_of_num(nf_mult(u)) * t(u) = &0 ⇒ " +
			"        ∃x:complex. " +
			"            x ∈ nf_units(K) ∧ " +
			"            (∀u:(complex → complex). u ∈ nf_arch(K) ⇒ |log(|u(x)|) - t(u)| ≤ R))",
	},
})}

var NfArchChartDef = nfArchChartDefThm{family.Define(registry.DefEntry{
	Name:  "NfArchChartDef",
	Key:   "prop_991517f4a511a1e",
	Deps:  []registry.EntryLike{},
	Const: "nf_arch_chart",
	Type:  "field_ops(complex) → num → (num → complex → complex) → bool",
	Equations: []string{
		"∀K:field_ops(complex). ∀n:num. ∀u:(num → complex → complex). " +
			"    nf_arch_chart(K, n, u) ⇔ n = card(nf_arch(K)) ∧ image(u, {i:num | i < n}) = nf_arch(K)",
	},
})}

var NfUnitStripDef = nfUnitStripDefThm{family.Define(registry.DefEntry{
	Name: "NfUnitStripDef",
	Key:  "prop_921de6fc74f3f0b2",
	Deps: []registry.EntryLike{
		NfArchChartDef,
	},
	Const: "nf_unit_strip",
	Type: "field_ops(complex) → " +
		"num → " +
		"(num → complex → complex) → " +
		"set(complex) → " +
		"set(num → real) → " +
		"bool",
	Equations: []string{
		"∀K:field_ops(complex). " +
			"∀n:num. " +
			"∀u:(num → complex → complex). " +
			"∀U:set(complex). " +
			"∀B:set(num → real). " +
			"    nf_unit_strip(K, n, u, U, B) ⇔ " +
			"    nf_arch_chart(K, n, u) ∧ " +
			"    B ∈ borel_sets(euclidean_topology(n)) ∧ " +
			"    (∀x:(num → real). ∃a:complex. " +
			"        a ∈ U ∧ (λi:num. COND(i < n, x(i) + log(|u(i, a)|), &0)) ∈ B) ∧ " +
			"    (∀x y:(num → real). ∀a:complex. " +
			"        x ∈ B ∧ y ∈ B ∧ a ∈ U ∧ (∀i:num. i < n ⇒ x(i) = y(i) + log(|u(i, a)|)) ⇒ x = y) ∧ " +
			"    (∃R:real. ∀x:(num → real). ∀i j:num. x ∈ B ∧ i < n ∧ j < n ⇒ |x(i) - x(j)| ≤ R) ∧ " +
			"    (∀x:(num → real). ∀r:real. x ∈ B ⇒ (λj:num. COND(j < n, x(j) + r, &0)) ∈ B)",
	},
})}

var NfUnitBasisDef = nfUnitBasisDefThm{family.Define(registry.DefEntry{
	Name: "NfUnitBasisDef",
	Key:  "prop_f11921e6f54a0184",
	Reading: "u lists the places as u(0), …, u(n − 1), and the units ε(0), …, ε(n − 2) are a " +
		"basis of the unit logarithms: their logarithm vectors, completed by the column 𝟙, form a " +
		"nonsingular matrix, and the logarithm vector of every unit is an integer combination of theirs.",
	Deps: []registry.EntryLike{
		NfUnitsDef,
		NfArchChartDef,
	},
	Const: "nf_unit_basis",
	Type:  "field_ops(complex) → num → (num → complex → complex) → (num → complex) → bool",
	Equations: []string{
		"∀K:field_ops(complex). ∀n:num. ∀u:(num → complex → complex). ∀ε:(num → complex). " +
			"    nf_unit_basis(K, n, u, ε) ⇔ " +
			"    nf_arch_chart(K, n, u) ∧ " +
			"    0 < n ∧ " +
			"    (∀j:num. j < n - 1 ⇒ ε(j) ∈ nf_units(K)) ∧ " +
			"    determinant(real_ring, n, λi j:num. COND(j < n - 1, log(|u(i, ε(j))|), &1)) ≠ &0 ∧ " +
			"    (∀x:complex. " +
			"        x ∈ nf_units(K) ⇒ " +
			"        ∃k:(num → int). ∀i:num. " +
			"            i < n ⇒ log(|u(i, x)|) = Σ_{j<n - 1} real_of_int(k(j)) * log(|u(i, ε(j))|))",
	},
})}
