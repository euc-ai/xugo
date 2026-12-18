package short_row

import (
	"github.com/euc-ai/xugo/library/registry"
)

var WindowIntervalOrderDef = windowIntervalOrderDefThm{family.Define(registry.DefEntry{
	Name:  "WindowIntervalOrderDef",
	Key:   "prop_19e4cad13c67395",
	Deps:  []registry.EntryLike{},
	Const: "window_interval_order",
	Type:  "double_window → permutation(complex) → real → real → num",
	Equations: []string{
		"∀𝒲:double_window. ∀g:permutation(complex). ∀v w:real. " +
			"    window_interval_order(𝒲, g, v, w) = " +
			"    COND(∀u:real. " +
			"            v ≤ u ∧ u ≤ w ⇒ window_band(𝒲.base, 𝒲.width, permutation_identity, &0, g, u) = &1, " +
			"        1, " +
			"        0) + " +
			"    window_far_leaves(𝒲.offset) * " +
			"    COND(∀u:real. " +
			"            v ≤ u ∧ u ≤ w ⇒ window_band(𝒲.base, 𝒲.width, 𝒲.frobenius, 𝒲.offset, g, u) = &1, " +
			"        1, " +
			"        0)",
	},
	Reading: "The number of marks of the tree that cover the whole frequency interval [v, w] at " +
		"the label g: the one mark of the near leaf when the near band holds the interval, and the " +
		"marks of all the far leaves when the far band does. It is the order of the jet the marks " +
		"supply on the interval. It is read at v ≤ w only, an empty interval being covered by every mark.",
})}

var ShortRowPoleDef = shortRowPoleDefThm{family.Define(registry.DefEntry{
	Name: "ShortRowPoleDef",
	Key:  "prop_ff17504151512e9a",
	Deps: []registry.EntryLike{
		WindowIntervalOrderDef,
	},
	Const: "short_row_pole",
	Type:  "double_window → permutation(complex) → real → num → set(complex) → num",
	Equations: []string{
		"∀𝒲:double_window. ∀σ:permutation(complex). ∀δ:real. ∀n:num. ∀P:set(complex). " +
			"    short_row_pole(𝒲, σ, δ, n, P) = " +
			"    COND(nf_unramified(𝒲.host, nf_below(𝒲.host, P)), " +
			"        Σ_{φ∈{φ:permutation(complex) | φ ∈ nf_group(𝒲.host).carrier ∧ (∀a:complex. a ∈ nf_integers(𝒲.host).carrier ⇒ permutation_map(φ, a) - monoid_pow(complex_mul, &1, a, nf_below(𝒲.host, P)) ∈ P)}} window_interval_order(𝒲, permutation_inverse(φ) * σ, exp(&n * δ) / &nf_below(𝒲.host, P), exp(&(n + 1) * δ) / &nf_below(𝒲.host, P)), " +
			"        0)",
	},
	Reading: "The order of the pole that the band of index n at the ratio exp δ, the " +
		"frequencies from exp(n·δ) to exp((n + 1)·δ), allows a row of the label σ at the prime P of " +
		"E. Above a prime p unramified in E it is the interval order of the band divided by p at " +
		"the label φ⁻¹σ, φ the Frobenius element of P: in a Galois field one element of the group " +
		"satisfies the congruence, and the sum runs over it alone. Above a ramified prime it is zero.",
})}

var ShortRowDef = shortRowDefThm{family.Define(registry.DefEntry{
	Name: "ShortRowDef",
	Key:  "prop_656f2846e9bb3621",
	Deps: []registry.EntryLike{
		ShortRowPoleDef,
	},
	Const: "short_row",
	Type:  "double_window → permutation(complex) → real → real → num → complex → bool",
	Equations: []string{
		"∀𝒲:double_window. ∀σ:permutation(complex). ∀η δ:real. ∀n:num. ∀χ:complex. " +
			"    short_row(𝒲, σ, η, δ, n, χ) ⇔ " +
			"    χ ∈ 𝒲.host.carrier ∧ " +
			"    χ ≠ &0 ∧ " +
			"    (∀P:set(complex). " +
			"        nf_prime(𝒲.host, P) ⇒ -&short_row_pole(𝒲, σ, δ, n, P) ≤ nf_order(𝒲.host, P, χ)) ∧ " +
			"    (∀u:(complex → complex). " +
			"        u ∈ nf_embeddings(𝒲.host) ⇒ log(|u(χ)|) ≤ exp(&n * δ) * (η - window_depth_drop(𝒲)))",
	},
	Reading: "χ is a short scalar row of the label σ on the band of index n at the ratio exp δ, " +
		"within the tolerance η: a nonzero element of E whose pole at each prime of E is at most the " +
		"one the band allows there, so that it is integral at every other prime, and whose logarithm " +
		"at every embedding is at most the lower end exp(n·δ) of the band times η less the depth drop.",
})}

var ShortRowSupplyDef = shortRowSupplyDefThm{family.Define(registry.DefEntry{
	Name: "ShortRowSupplyDef",
	Key:  "prop_828a90e863a624fd",
	Deps: []registry.EntryLike{
		ShortRowDef,
	},
	Const: "short_row_supply",
	Type:  "double_window → bool",
	Equations: []string{
		"∀𝒲:double_window. " +
			"    short_row_supply(𝒲) ⇔ " +
			"    ∀η:real. " +
			"        &0 < η ⇒ " +
			"        ∃δ₀:real. " +
			"            &0 < δ₀ ∧ " +
			"            (∀δ:real. " +
			"                &0 < δ ∧ δ < δ₀ ⇒ " +
			"                ∃n₀:num. ∀n:num. ∀σ:permutation(complex). " +
			"                    n₀ ≤ n ∧ σ ∈ nf_group(𝒲.host).carrier ⇒ " +
			"                    ∃χ:complex. short_row(𝒲, σ, η, δ, n, χ))",
	},
	Reading: "For every tolerance and every sufficiently small band ratio, every band from " +
		"some index on has a short row at every label of the group of E. It is a hypothesis on " +
		"the arithmetic of E for the two windows of the width b at the element c and the height x.",
})}
