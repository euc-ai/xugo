// kummer_first_cohomology.go — the first cohomology of the n-th roots of
// unity on the geometric curve is the group of Kummer classes of level n, for
// every n prime to the characteristic, by one family of isomorphisms that
// commutes with the Frobenius and turns the l-th powers into the transitions.

package curve_etale_first_cohomology

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/symmetric_group"
	"github.com/euc-ai/xugo/library/registry"
)

// KummerFirstCohomology — For n prime to the characteristic, the first cohomology of the n-th roots of unity on the geometric curve is the group of Kummer classes of level n, compatibly with the Frobenius and with the transition maps.
var KummerFirstCohomology = kummerFirstCohomologyThm{family.Add(registry.ProofEntry{
	Name: "KummerFirstCohomology",
	Key:  "prop_894bd1b0c899658f",
	Build: family.Theorem(
		"∀X:geometric_curve_on(A). "+
			"∃ψ:(num → "+
			"        set(prod(set(morphism_triple(prod(set(A), prod(set(A), set(A))), A → A)), "+
			"                prod(num, "+
			"                    num → "+
			"                    prod(morphism_triple(prod(set(A), prod(set(A), set(A))), A → A), "+
			"                        morphism_triple(prod(set(A), prod(set(A), set(A))), A → A))) → "+
			"                A)) → "+
			"        set(prod(prod(set(A), set(A)), A))). "+
			"    (∀n:num. "+
			"        «primeToCharacteristic»(n) ⇒ "+
			"        module_isomorphism(int_ring, "+
			"            «firstCohomology»(etale_roots_of_unity(«separableField», n), «geometricBase»), "+
			"            group_integer_module(«geometricKummer»(n)), "+
			"            ψ(n)) ∧ "+
			"        (∀p:permutation(A). "+
			"        ∀γ:set(prod(set(morphism_triple(prod(set(A), prod(set(A), set(A))), A → A)), "+
			"                    prod(num, "+
			"                        num → "+
			"                        prod(morphism_triple(prod(set(A), prod(set(A), set(A))), A → A), "+
			"                            morphism_triple(prod(set(A), prod(set(A), set(A))), A → A))) → "+
			"                    A)). "+
			"            «frobeniusExtends»(p) ∧ "+
			"            γ ∈ "+
			"            «firstCohomology»(etale_roots_of_unity(«separableField», n), "+
			"                «geometricBase»).carrier ⇒ "+
			"            ψ(n, «transportOnFirst»(p, etale_roots_of_unity(«separableField», n), γ)) = "+
			"            «frobeniusOnKummer»(ψ(n, γ)))) ∧ "+
			"    (∀n l:num. "+
			"    ∀γ:set(prod(set(morphism_triple(prod(set(A), prod(set(A), set(A))), A → A)), "+
			"                prod(num, "+
			"                    num → "+
			"                    prod(morphism_triple(prod(set(A), prod(set(A), set(A))), A → A), "+
			"                        morphism_triple(prod(set(A), prod(set(A), set(A))), A → A))) → "+
			"                A)). "+
			"        «primeToCharacteristic»(l * n) ∧ "+
			"        γ ∈ "+
			"        «firstCohomology»(etale_roots_of_unity(«separableField», l * n), "+
			"            «geometricBase»).carrier ⇒ "+
			"        ψ(n, "+
			"            site_first_cohomology_map(int_ring, "+
			"                «etaleSite», "+
			"                «etaleCovers», "+
			"                etale_roots_of_unity(«separableField», n), "+
			"                «pullback», "+
			"                «geometricBase», "+
			"                «powerMap»(l), "+
			"                γ)) = "+
			"        «geometricKummerTransition»(n, l, ψ(l * n, γ)))",
		func(
			a *Argument,
			x Fact,
		) {
			unitsFirst := a.Conjuncts(
				GroupPremises(FirstCohomologyOfUnits.Read(x)),
				"the units over the curve are the nonzero closed constants",
				"and their first cohomology is the classes of invertible pairs")
			Φ, classes := a.UnpackAs[Fun[firstClass, pairClassClass]](unitsFirst[1], "Φ")
			units := a.Conjuncts(
				classes,
				"Φ is an isomorphism of the first cohomology of the units with the classes of pairs",
				"carrying the connecting image of a divisor to the class of its pair",
				"and commuting with every extension of the Frobenius")
			levels := a.Have(
				"at each level prime to the characteristic H¹ of the roots of unity "+
					"is the Kummer classes, first components Φ of the induced class",
				"∀m:num. "+
					"∃ψ:(set(prod(set(morphism_triple(prod(set(A), prod(set(A), set(A))), A → A)), "+
					"                prod(num, "+
					"                    num → "+
					"                    prod(morphism_triple(prod(set(A), prod(set(A), set(A))), A → A), "+
					"                        morphism_triple(prod(set(A), prod(set(A), set(A))), A → A))) → "+
					"                A)) → "+
					"        set(prod(prod(set(A), set(A)), A))). "+
					"    «primeToCharacteristic»(m) ⇒ "+
					"    module_isomorphism(int_ring, "+
					"        «firstCohomology»(etale_roots_of_unity(«separableField», m), «geometricBase»), "+
					"        group_integer_module(«geometricKummer»(m)), "+
					"        ψ) ∧ "+
					"    (∀δ:set(prod(set(morphism_triple(prod(set(A), prod(set(A), set(A))), A → A)), "+
					"                prod(num, "+
					"                    num → "+
					"                    prod(morphism_triple(prod(set(A), prod(set(A), set(A))), A → A), "+
					"                        morphism_triple(prod(set(A), prod(set(A), set(A))), A → A))) → "+
					"                A)). "+
					"        δ ∈ "+
					"        «firstCohomology»(etale_roots_of_unity(«separableField», m), «geometricBase»).carrier ⇒ "+
					"        image(fst, ψ(δ)) = "+
					"        Φ(site_first_cohomology_map(int_ring, "+
					"                «etaleSite», "+
					"                «etaleCovers», "+
					"                etale_units(«separableField»), "+
					"                «pullback», "+
					"                «geometricBase», "+
					"                λU:prod(set(A), prod(set(A), set(A))). λu:A. u, "+
					"                δ)))",
				a.ForEach(func(m *Expr[Nat]) Action {
					return By(units[0], KummerIdentification.Read(x).At(m, Φ))
				}))
			ψ, identified := a.ObtainAs[Fun2[Nat, firstClass, kummerClass]](
				"choose one at every level",
				"∃ψ:(num → "+
					"        set(prod(set(morphism_triple(prod(set(A), prod(set(A), set(A))), A → A)), "+
					"                prod(num, "+
					"                    num → "+
					"                    prod(morphism_triple(prod(set(A), prod(set(A), set(A))), A → A), "+
					"                        morphism_triple(prod(set(A), prod(set(A), set(A))), A → A))) → "+
					"                A)) → "+
					"        set(prod(prod(set(A), set(A)), A))). "+
					"∀m:num. "+
					"    «primeToCharacteristic»(m) ⇒ "+
					"    module_isomorphism(int_ring, "+
					"        «firstCohomology»(etale_roots_of_unity(«separableField», m), «geometricBase»), "+
					"        group_integer_module(«geometricKummer»(m)), "+
					"        ψ(m)) ∧ "+
					"    (∀δ:set(prod(set(morphism_triple(prod(set(A), prod(set(A), set(A))), A → A)), "+
					"                prod(num, "+
					"                    num → "+
					"                    prod(morphism_triple(prod(set(A), prod(set(A), set(A))), A → A), "+
					"                        morphism_triple(prod(set(A), prod(set(A), set(A))), A → A))) → "+
					"                A)). "+
					"        δ ∈ "+
					"        «firstCohomology»(etale_roots_of_unity(«separableField», m), «geometricBase»).carrier ⇒ "+
					"        image(fst, ψ(m, δ)) = "+
					"        Φ(site_first_cohomology_map(int_ring, "+
					"                «etaleSite», "+
					"                «etaleCovers», "+
					"                etale_units(«separableField»), "+
					"                «pullback», "+
					"                «geometricBase», "+
					"                λU:prod(set(A), prod(set(A), set(A))). λu:A. u, "+
					"                δ)))",
				By(levels))
			a.Take(ψ)
			frobenius := a.Have(
				"each ψ(n) commutes with every extension of the Frobenius",
				Statement{
					Binders: "∀n:num. " +
						"∀p:permutation(A). " +
						"∀γ:set(prod(set(morphism_triple(prod(set(A), prod(set(A), set(A))), A → A)), " +
						"            prod(num, " +
						"                num → " +
						"                prod(morphism_triple(prod(set(A), prod(set(A), set(A))), A → A), " +
						"                    morphism_triple(prod(set(A), prod(set(A), set(A))), A → A))) → " +
						"            A)).",
					Hypotheses: []string{
						"«primeToCharacteristic»(n)",
						"«frobeniusExtends»(p)",
						"γ ∈ «firstCohomology»(etale_roots_of_unity(«separableField», n), «geometricBase»).carrier",
					},
					Conclusion: "ψ(n, «transportOnFirst»(p, etale_roots_of_unity(«separableField», n), γ)) = " +
						"«frobeniusOnKummer»(ψ(n, γ))",
				},
				Derive(func(b *Argument) {
					n := b.FixAs[Nat]("n")
					p := b.FixAs[symmetric_group.Permutation[A]]("p")
					γ := b.FixAs[firstClass]("γ")
					given := b.Assume()
					level := b.Conjuncts(
						GroupPremises(given, identified.At(n)),
						"ψ(n) is an isomorphism",
						"whose first components are Φ of the induced class of units")
					b.Show(
						"ψ(n) and Φ are compatible, and Φ commutes with the Frobenius",
						By(
							given,
							units[2],
							level[0],
							level[1],
							KummerFirstFrobenius.Read(x).At(
								n,
								Φ,
								b.TermAs[Fun[firstClass, kummerClass]]("ψ(n)"),
								p,
								γ)))
				}))
			transition := a.Have(
				"and the l-th power from level l·n to level n is the transition of the Kummer classes",
				Statement{
					Binders: "∀n l:num. " +
						"∀γ:set(prod(set(morphism_triple(prod(set(A), prod(set(A), set(A))), A → A)), " +
						"            prod(num, " +
						"                num → " +
						"                prod(morphism_triple(prod(set(A), prod(set(A), set(A))), A → A), " +
						"                    morphism_triple(prod(set(A), prod(set(A), set(A))), A → A))) → " +
						"            A)).",
					Hypotheses: []string{
						"«primeToCharacteristic»(l * n)",
						"γ ∈ «firstCohomology»(etale_roots_of_unity(«separableField», l * n), «geometricBase»).carrier",
					},
					Conclusion: "ψ(n, " +
						"    site_first_cohomology_map(int_ring, " +
						"        «etaleSite», " +
						"        «etaleCovers», " +
						"        etale_roots_of_unity(«separableField», n), " +
						"        «pullback», " +
						"        «geometricBase», " +
						"        «powerMap»(l), " +
						"        γ)) = " +
						"«geometricKummerTransition»(n, l, ψ(l * n, γ))",
				},
				Derive(func(b *Argument) {
					n := b.FixAs[Nat]("n")
					l := b.FixAs[Nat]("l")
					γ := b.FixAs[firstClass]("γ")
					given := b.Conjuncts(
						b.Assume(),
						"l·n is prime to the characteristic",
						"γ is a class of the l·n-th roots of unity")
					b.Show(
						"the identifications at levels n and l·n are compatible with Φ",
						By(given[0], given[1], units[0], identified, KummerFirstTransition.Read(x).At(n, l, Φ, ψ, γ)))
				}))
			a.Show(
				"ψ is the family of isomorphisms",
				By(identified, frobenius, transition))
		}),
	Reading: "One family of isomorphisms serves every level, which is what lets the levels " +
		"ℓ^j be passed to the limit. The Kummer classes are the classes of an invertible pair " +
		"with a trivialization of its n-th power: this is the description of a torsor under " +
		"the n-th roots of unity in the model of lattice pairs. n prime to the characteristic " +
		"is asked through n being nonzero in the field, as the Kummer cover asks it.",
})}
