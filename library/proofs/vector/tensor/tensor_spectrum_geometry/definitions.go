package tensor_spectrum_geometry

import (
	"github.com/euc-ai/xugo/library/registry"
)

var SiteNonzeroDef = siteNonzeroDefThm{family.Define(registry.DefEntry{
	Name:  "SiteNonzeroDef",
	Key:   "prop_54c0334de4abe221",
	Deps:  []registry.EntryLike{},
	Const: "site_nonzero",
	Type:  "ring_ops(A) → site_tensor(A, B) → bool",
	Equations: []string{
		"∀R:ring_ops(A). ∀T:site_tensor(A, B). " +
			"    site_nonzero(R, T) ⇔ ∃x:(B → num → num). T.coeff(x) ≠ R.zero",
	},
})}

var CompactSpectrumDef = compactSpectrumDefThm{family.Define(registry.DefEntry{
	Name:  "CompactSpectrumDef",
	Key:   "prop_51e6ee000ad77fef",
	Deps:  []registry.EntryLike{},
	Const: "compact_spectrum",
	Type:  "ring_ops(A) → set(B) → set(site_tensor(A, B) → real)",
	Equations: []string{
		"∀R:ring_ops(A). ∀J:set(B). " +
			"    compact_spectrum(R, J) = " +
			"    {f:(site_tensor(A, B) → real) | " +
			"        asymptotic_spectrum(R, J, f) ∧ " +
			"        (∀T:site_tensor(A, B). ¬site_tensor_on(R, J, T) ⇒ f(T) = &0)}",
	},
})}

var SpectrumTopologyDef = spectrumTopologyDefThm{family.Define(registry.DefEntry{
	Name: "SpectrumTopologyDef",
	Key:  "prop_ccc66c2112835955",
	Deps: []registry.EntryLike{
		CompactSpectrumDef,
	},
	Const: "spectrum_topology",
	Type:  "ring_ops(A) → set(B) → set(set(site_tensor(A, B) → real))",
	Equations: []string{
		"∀R:ring_ops(A). ∀J:set(B). " +
			"    spectrum_topology(R, J) = " +
			"    subtopology(indexed_product_topology({T:site_tensor(A, B) | site_tensor_on(R, J, T)}, " +
			"            λT:site_tensor(A, B). real_of_num(0), " +
			"            λT:site_tensor(A, B). real_topology), " +
			"        compact_spectrum(R, J))",
	},
})}

var SitePowerDef = sitePowerDefThm{family.Define(registry.DefEntry{
	Name:  "SitePowerDef",
	Key:   "prop_b5f2c2a45899ee86",
	Deps:  []registry.EntryLike{},
	Const: "site_power",
	Type:  "ring_ops(A) → site_tensor(A, B) → num → site_tensor(A, B)",
	Equations: []string{
		"∀R:ring_ops(A). ∀T:site_tensor(A, B). ∀n:num. " +
			"    site_power(R, T, n) = monoid_pow(site_product(R), site_unit(R), T, n)",
	},
})}

var PowerCopiesDef = powerCopiesDefThm{family.Define(registry.DefEntry{
	Name: "PowerCopiesDef",
	Key:  "prop_ef3d24e54ea4916b",
	Deps: []registry.EntryLike{
		SitePowerDef,
	},
	Const: "power_copies",
	Type:  "ring_ops(A) → set(B) → site_tensor(A, B) → site_tensor(A, B) → num → num → bool",
	Equations: []string{
		"∀R:ring_ops(A). ∀J:set(B). ∀T U:site_tensor(A, B). ∀n k:num. " +
			"    power_copies(R, J, T, U, n, k) ⇔ " +
			"    site_restriction(R, " +
			"        J, " +
			"        site_power(R, T, n), " +
			"        site_product(R, site_diagonal(R, J, number_labels(k)), site_power(R, U, n)))",
	},
})}
