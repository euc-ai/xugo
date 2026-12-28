package dedekind_euler

import (
	"github.com/euc-ai/xugo/library/registry"
)

var NfPowerCountDef = nfPowerCountDefThm{family.Define(registry.DefEntry{
	Name:  "NfPowerCountDef",
	Key:   "prop_18421b1e1d1b1f23",
	Deps:  []registry.EntryLike{},
	Const: "nf_power_count",
	Type:  "field_ops(complex) → num → num → num",
	Equations: []string{
		"∀K:field_ops(complex). ∀p j:num. " +
			"    nf_power_count(K, p, j) = " +
			"    Σ_{P∈{P:set(complex) | P ∈ nf_above(K, p) ∧ nf_f(K, P) ∣ j}} nf_f(K, P)",
	},
	Reading: "The sum of the residue degrees of the primes of K above p whose degree divides j. " +
		"For a number field K, a prime p and j ≥ 1 it is the coefficient at p^j of −ζ′/ζ, ζ the " +
		"Dedekind zeta function of K, divided by log p, at the ramified primes as well; where p is " +
		"unramified it is the number of embeddings of K that the j-th power of a Frobenius element at p " +
		"fixes. At j = 0 every degree divides, and it is the sum of all the residue degrees above p. At " +
		"a p that is not a prime the sum runs over the primes of K that contain p and carries no meaning.",
})}

var NfMangoldtDef = nfMangoldtDefThm{family.Define(registry.DefEntry{
	Name: "NfMangoldtDef",
	Key:  "prop_344382698db81ae7",
	Deps: []registry.EntryLike{
		NfPowerCountDef,
	},
	Const: "nf_mangoldt",
	Type:  "field_ops(complex) → num → real",
	Equations: []string{
		"∀K:field_ops(complex). ∀n:num. " +
			"    nf_mangoldt(K, n) = " +
			"    Σ_{q∈{q:prod(num, num) | nat_prime(fst(q)) ∧ 0 < snd(q) ∧ fst(q) ^ snd(q) = n}} &nf_power_count(K, fst(q), snd(q)) * " +
			"    log(&fst(q))",
	},
	Reading: "The von Mangoldt function of K at n: the prime-power count of K at (p, j) times " +
		"log p where n is the power p^j of a prime with j ≥ 1, and zero at every other n, 0 and 1 " +
		"among them. The index set holds the one way of writing n as such a power, or is empty.",
})}

var NfBudgetWeightDef = nfBudgetWeightDefThm{family.Define(registry.DefEntry{
	Name: "NfBudgetWeightDef",
	Key:  "prop_3e0adffeb75d97f7",
	Deps: []registry.EntryLike{
		NfPowerCountDef,
	},
	Const: "nf_budget_weight",
	Type:  "field_ops(complex) → real → num → num → real",
	Equations: []string{
		"∀K:field_ops(complex). ∀a:real. ∀p j:num. " +
			"    nf_budget_weight(K, a, p, j) = &1 + a - a * &nf_power_count(K, p, j)",
	},
	Reading: "The weight 1 + a − a·nf_power_count(K, p, j) on the prime powers, read at K " +
		"and a as a function of (p, j). Times log p it is the coefficient at p^j of (1 + a) times " +
		"the von Mangoldt series of the integers less a times that of K. For the rational field " +
		"the count is 1 at every prime power and the weight is 1, whatever a; for a number field " +
		"of degree d it lies between 1 + a − a·d and 1 + a at a prime p when a ≥ 0. Nothing is " +
		"asked of a or of K, and off the primes the count and with it the weight carry no meaning.",
})}

var SplitPrimeSupplyDef = splitPrimeSupplyDefThm{family.Define(registry.DefEntry{
	Name:  "SplitPrimeSupplyDef",
	Key:   "prop_c9d465b53c42154c",
	Deps:  []registry.EntryLike{},
	Const: "split_prime_supply",
	Type:  "field_ops(complex) → bool",
	Equations: []string{
		"∀E:field_ops(complex). " +
			"    split_prime_supply(E) ⇔ " +
			"    ∃M:real. ∀X:real. " +
			"        M ≤ X ⇒ " +
			"        X ≤ " +
			"        &2 * &nf_degree(E) * log(&2 * X) * &card({p:num | nf_split(E, p) ∧ X < &p ∧ &p ≤ &2 * X})",
	},
	Reading: "Enough completely split primes: past some point every range (X, 2X] holds at " +
		"least X/(2·[E:ℚ]·log 2X) rational primes that split completely in E. Nothing is asked of E.",
})}
