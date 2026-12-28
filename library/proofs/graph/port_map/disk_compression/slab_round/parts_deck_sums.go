package slab_round

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/registry"
)

// KitSlabPartsDeckSums — the sums over a configuration of the deck at one input: its parts are finitely many
// descriptors, its volume, its exponent and each of its charges are the sums over its parts of the sums over
// their windows, its parts hold at most n terminals, and 36α times the stubs of its parts is at most its
// volume. Each is the deck's clause at the input, the sums read at the mass q^θ of a record, the exponent
// and a charge, and the cut at the mass, which is positive.
var KitSlabPartsDeckSums = kitSlabPartsDeckSumsThm{family.Add(registry.ProofEntry{
	Name: "KitSlabPartsDeckSums",
	Key:  "prop_5b7a4dc1680d5026",
	Reading: "R are the records of the deck, with terminals t, bits β, heats θ, exponents " +
		"e, charges c(j, k) and numeric sockets κ; n is the number of terminals and q^θ the " +
		"mass of a record. X₀ are the descriptors: U(x) is the window of x, s(x) the number " +
		"of its stubs and ρ(x, u) its rows, and P(T) are the parts of a configuration T. ι is " +
		"the input. The hypotheses are clauses of KitSlabParts' «deck» as they stand there, " +
		"and the conclusion is its «parts» clauses on a configuration of the deck.",
	Build: family.Theorem(Statement{
		Binders: "∀K α d n:num. " +
			"∀R:set(A). " +
			"∀t β θ:(A → num). " +
			"∀e:(A → int). " +
			"∀c:(A → num → int). " +
			"∀κ:(A → num → prod(num, num)). " +
			"∀X₀:set(C). " +
			"∀U:(C → set(num)). " +
			"∀s:(C → num). " +
			"∀ρ:(C → num → A). " +
			"∀P:(set(A) → set(C)). " +
			"∀ι:(num → num).",
		Hypotheses: []string{
			"2 ≤ α",
			"∀y:(num → num). ∀T:set(A). " +
				"    T ∈ disk_configurations(R, n, t, β, κ, y) ⇒ T ⊆ R ∧ finite(P(T)) ∧ P(T) ⊆ X₀",
			"∀y:(num → num). ∀T:set(A). " +
				"    T ∈ disk_configurations(R, n, t, β, κ, y) ⇒ " +
				"    (∀h:(A → num). Σ_{j∈T} h(j) = Σ_{x∈P(T)} Σ_{u∈U(x)} h(ρ(x, u))) ∧ " +
				"    (∀h:(A → int). Σ_{j∈T} h(j) = Σ_{x∈P(T)} Σ_{u∈U(x)} h(ρ(x, u)))",
			"∀y:(num → num). ∀T:set(A). " +
				"    T ∈ disk_configurations(R, n, t, β, κ, y) ⇒ " +
				"    Σ_{x∈P(T)} card({u:num | u ∈ U(x) ∧ t(ρ(x, u)) ≠ 0}) ≤ n",
			"∀y:(num → num). ∀T:set(A). ∀μ:(A → num). " +
				"    T ∈ disk_configurations(R, n, t, β, κ, y) ∧ (∀j:A. j ∈ T ⇒ 0 < μ(j)) ⇒ " +
				"    36 * α * Σ_{x∈P(T)} s(x) ≤ Σ_{j∈T} μ(j)",
		},
		Conclusion: "(∀T:set(A). " +
			"    T ∈ disk_configurations(R, n, t, β, κ, ι) ⇒ T ⊆ R ∧ finite(P(T)) ∧ P(T) ⊆ X₀) ∧ " +
			"(∀T:set(A). " +
			"    T ∈ disk_configurations(R, n, t, β, κ, ι) ⇒ " +
			"    Σ_{q∈T} «q»(α, K) ^ θ(q) = Σ_{x∈P(T)} Σ_{u∈U(x)} «q»(α, K) ^ θ(ρ(x, u))) ∧ " +
			"(∀T:set(A). " +
			"    T ∈ disk_configurations(R, n, t, β, κ, ι) ⇒ " +
			"    Σ_{q∈T} e(q) = Σ_{x∈P(T)} Σ_{u∈U(x)} e(ρ(x, u))) ∧ " +
			"(∀k:num. ∀T:set(A). " +
			"    T ∈ disk_configurations(R, n, t, β, κ, ι) ∧ k < d ⇒ " +
			"    Σ_{q∈T} c(q, k) = Σ_{x∈P(T)} Σ_{u∈U(x)} c(ρ(x, u), k)) ∧ " +
			"(∀T:set(A). " +
			"    T ∈ disk_configurations(R, n, t, β, κ, ι) ⇒ " +
			"    Σ_{x∈P(T)} card({u:num | u ∈ U(x) ∧ t(ρ(x, u)) ≠ 0}) ≤ n) ∧ " +
			"(∀T:set(A). " +
			"    T ∈ disk_configurations(R, n, t, β, κ, ι) ⇒ " +
			"    36 * α * Σ_{x∈P(T)} s(x) ≤ Σ_{q∈T} «q»(α, K) ^ θ(q))",
		Abbrev: Abbrev{},
	},
		func(
			a *Argument,
			K, α, d, n *Expr[Nat],
			R *Expr[Set[A]],
			t, β, θ *Arrow[A, Nat],
			e *Arrow[A, Int],
			c *Arrow2[A, Nat, Int],
			κ *Arrow2[A, Nat, Prod[Nat, Nat]],
			X0 *Expr[Set[C]],
			U *Arrow[C, Set[Nat]],
			s *Arrow[C, Nat],
			ρ *Arrow2[C, Nat, A],
			P *Arrow[Set[A], Set[C]],
			ι *Arrow[Nat, Nat],
			shrink, parts, sums, terminals, cut Fact,
		) {
			mass := a.TermAs[Fun[A, Nat]]("λj:A. «q»(α, K) ^ θ(j)")
			a.Show(
				"each clause is the deck's at the input ι",
				SplitConjAll(
					Case(
						"the parts of a configuration are finitely many descriptors",
						Derive(func(p *Argument) {
							T := p.FixAs[Set[A]]("T")
							configured := p.Assume()
							p.Show(
								"as the deck states at ι",
								By(parts.At(ι, T), configured))
						})),
					Case(
						"its volume is the sum over its parts of the volumes of their windows",
						Derive(func(p *Argument) {
							T := p.FixAs[Set[A]]("T")
							configured := p.Assume()
							over := p.Conjuncts(
								GroupPremises(configured, sums.At(ι, T)),
								"a sum of naturals over T runs over the parts and their windows",
								"and so does a sum of integers")
							naturals := over[0]
							p.Show(
								"the sum of the masses q^θ is one",
								By(naturals.At(mass)))
						})),
					Case(
						"its exponent is the sum over its parts of the exponents of their windows",
						Derive(func(p *Argument) {
							T := p.FixAs[Set[A]]("T")
							configured := p.Assume()
							over := p.Conjuncts(
								GroupPremises(configured, sums.At(ι, T)),
								"a sum of naturals over T runs over the parts and their windows",
								"and so does a sum of integers")
							integers := over[1]
							p.Show(
								"the sum of the exponents is one",
								By(integers.At(e)))
						})),
					Case(
						"each of its charges is the sum over its parts of the charges of their windows",
						Derive(func(p *Argument) {
							p.FixAs[Nat]("k")
							T := p.FixAs[Set[A]]("T")
							given := p.Assume()
							over := p.Conjuncts(
								GroupPremises(given, sums.At(ι, T)),
								"a sum of naturals over T runs over the parts and their windows",
								"and so does a sum of integers")
							integers := over[1]
							p.Show(
								"the sum of the charges k is one",
								By(integers.At(p.TermAs[Fun[A, Int]]("λj:A. c(j, k)"))))
						})),
					Case(
						"its parts hold at most n terminals",
						Derive(func(p *Argument) {
							T := p.FixAs[Set[A]]("T")
							configured := p.Assume()
							p.Show(
								"as the deck states at ι",
								By(terminals.At(ι, T), configured))
						})),
					Case(
						"36α times the stubs of its parts is at most its volume",
						Derive(func(p *Argument) {
							T := p.FixAs[Set[A]]("T")
							configured := p.Assume()
							positive := p.Have(
								"the mass of a record is positive, q being positive",
								"∀j:A. j ∈ T ⇒ 0 < «q»(α, K) ^ θ(j)",
								ByArith(shrink))
							p.Show(
								"so the deck's cut bound holds at the mass",
								By(cut.At(ι, T, mass), configured, positive))
						}))))
		}),
})}
