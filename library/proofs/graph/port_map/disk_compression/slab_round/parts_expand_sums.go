package slab_round

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/disk_compression/kit_deck"
	"github.com/euc-ai/xugo/library/proofs/iterate/int/int_sum"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/registry"
)

// KitSlabPartsExpandSums — the sums over an expansion: at one input, for a configuration T of the deck and a
// choice z of alternatives of its parts, the volume of the expansion is the sum over the parts of the volumes
// of the chosen windows, its exponent the sum over the parts of the exponent of the part with its shift, and
// each of its charges the sum of the tariffs of the chosen alternatives. The parts of T are finitely many
// descriptors and their chosen windows finite, so a sum over the expansion runs over the parts and the
// vertices of their chosen windows (ExpansionSums); the window sums of the exponent and of a charge are the
// tariffs'.
var KitSlabPartsExpandSums = kitSlabPartsExpandSumsThm{family.Add(registry.ProofEntry{
	Name: "KitSlabPartsExpandSums",
	Key:  "prop_a58a35d9a85fc3b9",
	Reading: "R are the records of the deck, with terminals t, bits β, heats θ, exponents e, " +
		"charges c(j, k) and numeric sockets κ. X₀ are the descriptors: U(x) and ρ(x, u) are the " +
		"window and the rows of x, and P(T) are the parts of a configuration T. Γ(x) are the " +
		"alternatives of x; the vertex u of the window of the alternative j is the new record ((x, " +
		"j), u), with heat «new heat», exponent e₁ and charges c₁. ι is the input, «expand» the " +
		"expansion of a choice of alternatives and «tariff» ClipGate's tariff of an alternative.",
	Build: family.Theorem(Statement{
		Binders: "∀K M α w d n:num. " +
			"∀R:set(A). " +
			"∀t β θ:(A → num). " +
			"∀e:(A → int). " +
			"∀c:(A → num → int). " +
			"∀κ:(A → num → prod(num, num)). " +
			"∀X₀:set(C). " +
			"∀U:(C → set(num)). " +
			"∀ρ:(C → num → A). " +
			"∀P:(set(A) → set(C)). " +
			"∀Γ:(C → disk_alternatives(num)). " +
			"∀e₁:(prod(prod(C, num), num) → int). " +
			"∀c₁:(prod(prod(C, num), num) → num → int). " +
			"∀ι:(num → num).",
		Hypotheses: []string{
			"∀y:(num → num). ∀T:set(A). T ∈ disk_configurations(R, n, t, β, κ, y) ⇒ finite(P(T)) ∧ P(T) ⊆ X₀",
			"∀x:C. ∀j:num. x ∈ X₀ ∧ j < Γ(x).count ⇒ finite(Γ(x).window(j))",
			"∀x:C. ∀j:num. " +
				"    x ∈ X₀ ∧ j < Γ(x).count ⇒ " +
				"    Σ_{u∈Γ(x).window(j)} e₁(((x, j), u)) = Σ_{u∈U(x)} e(ρ(x, u)) + Γ(x).exponent(j)",
			"∀x:C. ∀j k:num. " +
				"    x ∈ X₀ ∧ j < Γ(x).count ∧ k < d + 4 ⇒ " +
				"    Σ_{u∈Γ(x).window(j)} c₁(((x, j), u), k) = «tariff»(α, K, M, w, d, U, ρ, θ, e, c, Γ, x, j, k)",
		},
		Conclusion: "(∀T:set(A). ∀z:(C → num). " +
			"    T ∈ disk_configurations(R, n, t, β, κ, ι) ∧ z ∈ «choices»(P(T)) ⇒ " +
			"    Σ_{q∈«expand»(P(T), z)} «q»(α, K) ^ «new heat»(q) = " +
			"    Σ_{x∈P(T)} Σ_{u∈Γ(x).window(z(x))} «q»(α, K) ^ Γ(x).heat(z(x), u)) ∧ " +
			"(∀T:set(A). ∀z:(C → num). " +
			"    T ∈ disk_configurations(R, n, t, β, κ, ι) ∧ z ∈ «choices»(P(T)) ⇒ " +
			"    Σ_{q∈«expand»(P(T), z)} e₁(q) = Σ_{x∈P(T)} (Σ_{u∈U(x)} e(ρ(x, u)) + Γ(x).exponent(z(x)))) ∧ " +
			"(∀k:num. ∀T:set(A). ∀z:(C → num). " +
			"    T ∈ disk_configurations(R, n, t, β, κ, ι) ∧ z ∈ «choices»(P(T)) ∧ k < d + 4 ⇒ " +
			"    Σ_{q∈«expand»(P(T), z)} c₁(q, k) = " +
			"    Σ_{x∈P(T)} «tariff»(α, K, M, w, d, U, ρ, θ, e, c, Γ, x, z(x), k))",
		Abbrev: Abbrev{
			{Name: "expand", Text: "λG:set(C). λz:(C → num). " +
				"    {r:prod(prod(C, num), num) | " +
				"        r ∈ disk_catalog_records(X₀, Γ) ∧ fst(fst(r)) ∈ G ∧ snd(fst(r)) = z(fst(fst(r)))}"},
			{Name: "choices", Text: "λG:set(C). indexed_functions(G, λx:C. 0, λx:C. {i:num | i < Γ(x).count})"},
			{Name: "tariff", Text: "λα:num. " +
				"λK:num. " +
				"λM:num. " +
				"λw:num. " +
				"λd:num. " +
				"λU:(C → set(num)). " +
				"λρ:(C → num → A). " +
				"λθ:(A → num). " +
				"λe:(A → int). " +
				"λc:(A → num → int). " +
				"λΓ:(C → disk_alternatives(num)). " +
				"λx:C. " +
				"λj:num. " +
				"λk:num. " +
				"    disk_clip_tariff(d, " +
				"        λi:num. Σ_{u∈U(x)} c(ρ(x, u), i), " +
				"        Σ_{u∈U(x)} e(ρ(x, u)), " +
				"        &(Σ_{u∈U(x)} «q»(α, K) ^ θ(ρ(x, u))), " +
				"        &(«density»(α, K) * disk_low_shift(«low»(α, K, M) * (2 * w), Γ(x).exponent(j))), " +
				"        k)"},
		},
	},
		func(
			a *Argument,
			K, M, α, w, d, n *Expr[Nat],
			R *Expr[Set[A]],
			t, β, θ *Arrow[A, Nat],
			e *Arrow[A, Int],
			c *Arrow2[A, Nat, Int],
			κ *Arrow2[A, Nat, Prod[Nat, Nat]],
			X0 *Expr[Set[C]],
			U *Arrow[C, Set[Nat]],
			ρ *Arrow2[C, Nat, A],
			P *Arrow[Set[A], Set[C]],
			Γ Term,
			e1 *Arrow[Prod[Prod[C, Nat], Nat], Int],
			c1 *Arrow2[Prod[Prod[C, Nat], Nat], Nat, Int],
			ι *Arrow[Nat, Nat],
			parts, newWindows, exponents, charges Fact,
		) {
			over := a.Have(
				"a sum over an expansion runs over the parts and the vertices of their "+
					"chosen windows, each chosen alternative being one of its descriptor's",
				Statement{
					Binders: "∀T:set(A). ∀z:(C → num).",
					Hypotheses: []string{
						"T ∈ disk_configurations(R, n, t, β, κ, ι)",
						"z ∈ «choices»(P(T))",
					},
					Conclusion: "(∀f:(prod(prod(C, num), num) → int). " +
						"    Σ_{r∈«expand»(P(T), z)} f(r) = Σ_{x∈P(T)} Σ_{u∈Γ(x).window(z(x))} f(((x, z(x)), u))) ∧ " +
						"(∀f:(prod(prod(C, num), num) → num). " +
						"    Σ_{r∈«expand»(P(T), z)} f(r) = Σ_{x∈P(T)} Σ_{u∈Γ(x).window(z(x))} f(((x, z(x)), u))) ∧ " +
						"(∀x:C. x ∈ P(T) ⇒ x ∈ X₀ ∧ z(x) < Γ(x).count)",
				},
				Derive(func(p *Argument) {
					T := p.FixAs[Set[A]]("T")
					z := p.FixAs[Fun[C, Nat]]("z")
					given := p.Conjuncts(
						p.Assume(),
						"T is a configuration of the deck",
						"z chooses an alternative for each part of T")
					configured, choice := given[0], given[1]
					partsT := P.Apply(T)
					finitelyMany := p.Simplified(GroupPremises(configured, parts.At(ι, T)))
					chosen := p.Have(
						"the alternative chosen for a part is an alternative of a descriptor",
						"∀x:C. x ∈ P(T) ⇒ x ∈ X₀ ∧ z(x) < Γ(x).count",
						Derive(func(q *Argument) {
							x := q.FixAs[C]("x")
							part := q.Assume()
							q.Show(
								"a part is a descriptor, and a choice takes its values below the count",
								BySets(
									part,
									choice,
									finitelyMany,
									indexed_functions.IndexedFunctionsCoordinate.At(
										partsT,
										q.TermAs[Fun[C, Nat]]("λx:C. 0"),
										q.TermAs[Fun[C, Set[Nat]]]("λx:C. {i:num | i < Γ(x).count}"),
										x,
										z)))
						}))
					chosenWindows := p.Have(
						"the chosen window of a part is finite",
						"∀x:C. x ∈ P(T) ⇒ finite(Γ(x).window(z(x)))",
						Derive(func(q *Argument) {
							x := q.FixAs[C]("x")
							part := q.Assume()
							q.Show(
								"as the window of an alternative",
								By(chosen.At(x), part, newWindows.At(x, q.TermAs[Nat]("z(x)"))))
						}))
					p.Show(
						"so ExpansionSums applies at the parts of T and the choice z",
						By(finitelyMany, chosenWindows, choice, chosen, At(kit_deck.ExpansionSums, X0, Γ, U, partsT, z)))
				}))
			a.Show(
				"the three sums over an expansion",
				SplitConjAll(
					Case(
						"the volume of an expansion is the sum of the volumes of the chosen windows",
						Derive(func(p *Argument) {
							T := p.FixAs[Set[A]]("T")
							z := p.FixAs[Fun[C, Nat]]("z")
							given := p.Assume()
							summed := p.Conjuncts(
								GroupPremises(given, over.At(T, z)),
								"a sum of integers over the expansion runs over the chosen windows",
								"so does a sum of naturals",
								"and the chosen alternatives are alternatives")
							naturals := summed[1]
							volume := p.Simplified(
								naturals.At(p.TermAs[Fun[Prod[Prod[C, Nat], Nat], Nat]](
									"λq:prod(prod(C, num), num). «q»(α, K) ^ «new heat»(q)")),
								Fwd(pairs.Fst),
								Fwd(pairs.Snd))
							p.Show(
								"the sum of the masses q^θ is one",
								By(volume))
						})),
					Case(
						"its exponent is the sum over the parts of the exponent of the part with its shift",
						Derive(func(p *Argument) {
							T := p.FixAs[Set[A]]("T")
							z := p.FixAs[Fun[C, Nat]]("z")
							given := p.Assume()
							summed := p.Conjuncts(
								GroupPremises(given, over.At(T, z)),
								"a sum of integers over the expansion runs over the chosen windows",
								"so does a sum of naturals",
								"and the chosen alternatives are alternatives")
							integers, alternative := summed[0], summed[2]
							window := p.Have(
								"the exponents of a chosen window sum to the exponent of its part with the shift",
								Statement{
									Binders: "∀x:C.",
									Hypotheses: []string{
										"x ∈ P(T)",
									},
									Conclusion: "Σ_{u∈Γ(x).window(z(x))} e₁(((x, z(x)), u)) = " +
										"Σ_{u∈U(x)} e(ρ(x, u)) + Γ(x).exponent(z(x))",
								},
								Derive(func(q *Argument) {
									x := q.FixAs[C]("x")
									part := q.Assume()
									q.Show(
										"the tariffs' exponent at the chosen alternative",
										By(exponents.At(x, q.TermAs[Nat]("z(x)")), alternative.At(x), part))
								}))
							p.Show(
								"summed over the parts",
								By(
									window,
									integers.At(e1),
									int_sum.Congruence.At(
										P.Apply(T),
										p.TermAs[Fun[C, Int]]("λx:C. Σ_{u∈Γ(x).window(z(x))} e₁(((x, z(x)), u))"),
										p.TermAs[Fun[C, Int]]("λx:C. Σ_{u∈U(x)} e(ρ(x, u)) + Γ(x).exponent(z(x))"))))
						})),
					Case(
						"each of its charges is the sum of the tariffs of the chosen alternatives",
						Derive(func(p *Argument) {
							k := p.FixAs[Nat]("k")
							T := p.FixAs[Set[A]]("T")
							z := p.FixAs[Fun[C, Nat]]("z")
							given := p.Conjuncts(
								p.Assume(),
								"T is a configuration of the deck",
								"z chooses an alternative for each part of T",
								"k is a coordinate of the tariff")
							configured, choice, coordinate := given[0], given[1], given[2]
							summed := p.Conjuncts(
								GroupPremises(configured, choice, over.At(T, z)),
								"a sum of integers over the expansion runs over the chosen windows",
								"so does a sum of naturals",
								"and the chosen alternatives are alternatives")
							integers, alternative := summed[0], summed[2]
							window := p.Have(
								"the charges k of a chosen window sum to the tariff of its alternative",
								Statement{
									Binders:    "∀x:C.",
									Hypotheses: []string{"x ∈ P(T)"},
									Conclusion: "Σ_{u∈Γ(x).window(z(x))} c₁(((x, z(x)), u), k) = " +
										"«tariff»(α, K, M, w, d, U, ρ, θ, e, c, Γ, x, z(x), k)",
								},
								Derive(func(q *Argument) {
									x := q.FixAs[C]("x")
									part := q.Assume()
									q.Show(
										"the tariffs' charge at the chosen alternative",
										By(charges.At(x, q.TermAs[Nat]("z(x)"), k), alternative.At(x), part, coordinate))
								}))
							p.Show(
								"summed over the parts",
								By(
									window,
									integers.At(p.TermAs[Fun[Prod[Prod[C, Nat], Nat], Int]](
										"λq:prod(prod(C, num), num). c₁(q, k)")),
									int_sum.Congruence.At(
										P.Apply(T),
										p.TermAs[Fun[C, Int]]("λx:C. Σ_{u∈Γ(x).window(z(x))} c₁(((x, z(x)), u), k)"),
										p.TermAs[Fun[C, Int]](
											"λx:C. «tariff»(α, K, M, w, d, U, ρ, θ, e, c, Γ, x, z(x), k)"))))
						}))))
		}),
})}
