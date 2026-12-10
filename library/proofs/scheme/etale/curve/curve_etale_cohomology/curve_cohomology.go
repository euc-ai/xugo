// curve_cohomology.go — the étale cohomology of the geometric curve with
// coefficients the roots of unity of order a power of a prime other than the
// characteristic, in every degree and in the limit, with the Frobenius on it.

package curve_etale_cohomology

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group_isomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/derived_limit"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/linear_independence"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/adic_integers"
	"github.com/euc-ai/xugo/library/proofs/category/site/sheaf_cech_comparison"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/scheme/curve_tate_module"
	"github.com/euc-ai/xugo/library/proofs/scheme/etale/curve/curve_etale_first_cohomology"
	"github.com/euc-ai/xugo/library/proofs/scheme/etale/curve/curve_etale_sheaves"
	"github.com/euc-ai/xugo/library/proofs/scheme/etale/curve/curve_etale_site"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// EtaleCohomologyOfCurve — The étale cohomology of a curve over the algebraic closure of a finite field: with coefficients the ℓ^r-th roots of unity, ℓ a prime other than the characteristic, it is a product of 1, 2g and 1 cyclic groups of order ℓ^r in degrees 0, 1 and 2 and vanishes above; the first is the ℓ^r-torsion of the classes of degree zero, compatibly with the Frobenius, which multiplies by the number of constants in degree 0 and is the identity in degree 2; and the ℓ-adic limits are free of ranks 1, 2g and 1, the first cohomology being the Tate module.
//
// Every power of ℓ is prime to the characteristic (PrimePowerPrimeToCharacteristic).
// Degrees zero and two, their Frobenius and their ℓ-adic limits are
// CurveAdicCohomology, and the vanishing above two is the Kummer sequence's
// (EtaleCohomologyOfRootsOfUnity). In degree one each level is the
// ℓ^r-torsion of the classes of degree zero (RootsOfUnityFirstCohomology), a
// product of 2g cyclic groups (GeometricPicZeroDivisible). The ℓ-adic first
// cohomology is the limit of the first Čech cohomology through the
// comparisons (AdicFirstCohomologyIsCech), and that limit is the Tate module
// with a basis of 2g members (CurveAdicFirstCohomology): the inverse of the
// comparisons carries the basis back, and ψ after the comparisons is the
// isomorphism onto the Tate module. The Frobenius keeps the ℓ-adic first
// cohomology because the comparisons of its image are a compatible sequence,
// hence the comparisons of one, which agrees with the image level by level,
// each comparison being one-to-one and the Frobenius acting on each level, its
// extensions keeping the two charts (FrobeniusExtensionKeepsCharts,
// rootsTransportIsomorphism); the same square carries it to the Frobenius on
// the Tate module.
var EtaleCohomologyOfCurve = etaleCohomologyOfCurveThm{family.Add(registry.ProofEntry{
	Name: "EtaleCohomologyOfCurve",
	Key:  "prop_844cd9ca78d91b07",
	Build: family.Theorem(Statement{
		Binders: "∀X:geometric_curve_on(A). ∀l:num.",
		Hypotheses: []string{
			"nat_prime(l)",
			"¬(l ∣ card(X.constants))",
		},
		Conclusion: "(∀r:num. " +
			"    group_isomorphic(module_additive_group(«cohomology»(«roots»(l, r), 0)), " +
			"        cyclic_power_group(l ^ r, 1)) ∧ " +
			"    group_isomorphic(module_additive_group(«cohomology»(«roots»(l, r), 1)), " +
			"        cyclic_power_group(l ^ r, 2 * «genus»)) ∧ " +
			"    group_isomorphic(module_additive_group(«cohomology»(«roots»(l, r), 2)), " +
			"        cyclic_power_group(l ^ r, 1)) ∧ " +
			"    (∀i:num. " +
			"        3 ≤ i ⇒ " +
			"        «cohomology»(«roots»(l, r), i).carrier = {«cohomology»(«roots»(l, r), i).zero}) ∧ " +
			"    (∃ψ:(set(num → " +
			"                set(prod(num, num → prod(set(A), A → A)) → " +
			"                    prod(prod(set(A), prod(set(A), set(A))), prod(A → A, A)))) → " +
			"            set(prod(set(A), set(A)))). " +
			"        group_isomorphism(module_additive_group(«cohomology»(«roots»(l, r), 1)), " +
			"            «geometricPicZeroTorsion»(l ^ r), " +
			"            ψ) ∧ " +
			"        (∀p:permutation(A). " +
			"        ∀κ:set(num → " +
			"                set(prod(num, num → prod(set(A), A → A)) → " +
			"                    prod(prod(set(A), prod(set(A), set(A))), prod(A → A, A)))). " +
			"            «frobeniusExtends»(p) ∧ κ ∈ «cohomology»(«roots»(l, r), 1).carrier ⇒ " +
			"            ψ(«transportOnCohomology»(p, «roots»(l, r), 1, κ)) = «frobeniusOnClasses»(ψ(κ)))) ∧ " +
			"    (∀p:permutation(A). " +
			"    ∀κ:set(num → " +
			"            set(prod(num, num → prod(set(A), A → A)) → " +
			"                prod(prod(set(A), prod(set(A), set(A))), prod(A → A, A)))). " +
			"        «frobeniusExtends»(p) ⇒ " +
			"        (κ ∈ «cohomology»(«roots»(l, r), 0).carrier ⇒ " +
			"            «transportOnCohomology»(p, «roots»(l, r), 0, κ) = " +
			"            «cohomology»(«roots»(l, r), 0).smul(int_of_num(card(X.constants)), κ)) ∧ " +
			"        (κ ∈ «cohomology»(«roots»(l, r), 2).carrier ⇒ " +
			"            «transportOnCohomology»(p, «roots»(l, r), 2, κ) = κ))) ∧ " +
			"(∃e:(num → " +
			"        num → " +
			"        set(num → " +
			"            set(prod(num, num → prod(set(A), A → A)) → " +
			"                prod(prod(set(A), prod(set(A), set(A))), prod(A → A, A))))). " +
			"    indexed_module_basis(adic_integer_ring(l), «adicCohomology»(l, 0), 1, e)) ∧ " +
			"(∃e:(num → " +
			"        num → " +
			"        set(num → " +
			"            set(prod(num, num → prod(set(A), A → A)) → " +
			"                prod(prod(set(A), prod(set(A), set(A))), prod(A → A, A))))). " +
			"    indexed_module_basis(adic_integer_ring(l), «adicCohomology»(l, 1), 2 * «genus», e)) ∧ " +
			"(∃e:(num → " +
			"        num → " +
			"        set(num → " +
			"            set(prod(num, num → prod(set(A), A → A)) → " +
			"                prod(prod(set(A), prod(set(A), set(A))), prod(A → A, A))))). " +
			"    indexed_module_basis(adic_integer_ring(l), «adicCohomology»(l, 2), 1, e)) ∧ " +
			"(∃ψ:((num → " +
			"            set(num → " +
			"                set(prod(num, num → prod(set(A), A → A)) → " +
			"                    prod(prod(set(A), prod(set(A), set(A))), prod(A → A, A))))) → " +
			"        num → " +
			"        set(prod(set(A), set(A)))). " +
			"    module_isomorphism(adic_integer_ring(l), " +
			"        «adicCohomology»(l, 1), " +
			"        tate_module(«geometricPicZero», l), " +
			"        ψ) ∧ " +
			"    (∀p:permutation(A). " +
			"    ∀s:(num → " +
			"            set(num → " +
			"                set(prod(num, num → prod(set(A), A → A)) → " +
			"                    prod(prod(set(A), prod(set(A), set(A))), prod(A → A, A))))). " +
			"        «frobeniusExtends»(p) ∧ s ∈ «adicCohomology»(l, 1).carrier ⇒ " +
			"        «transportOnAdicCohomology»(p, l, 1, s) ∈ «adicCohomology»(l, 1).carrier ∧ " +
			"        ψ(«transportOnAdicCohomology»(p, l, 1, s)) = «frobeniusOnTate»(ψ(s)))) ∧ " +
			"(∀p:permutation(A). " +
			"∀s:(num → " +
			"        set(num → " +
			"            set(prod(num, num → prod(set(A), A → A)) → " +
			"                prod(prod(set(A), prod(set(A), set(A))), prod(A → A, A))))). " +
			"    «frobeniusExtends»(p) ⇒ " +
			"    (s ∈ «adicCohomology»(l, 0).carrier ⇒ " +
			"        «transportOnAdicCohomology»(p, l, 0, s) = " +
			"        «adicCohomology»(l, 0).smul( " +
			"            integer_map(adic_integer_ring(l), int_of_num(card(X.constants))), s)) ∧ " +
			"    (s ∈ «adicCohomology»(l, 2).carrier ⇒ «transportOnAdicCohomology»(p, l, 2, s) = s))",
		Abbrev: Abbrev{
			// The inverse of the comparisons on the ℓ-adic first cohomology.
			{Name: "inverse", Text: "inverse_on(«adicCohomology»(l, 1).carrier, «comparisons»(l))"},
		},
	}, func(a *Argument, x Fact, l *Expr[Nat], prime Fact) {
		powers := a.Have(
			"every power of l is prime to the characteristic",
			"∀r:num. «primeToCharacteristic»(l ^ r)",
			a.ForEach(func(r *Expr[Nat]) Action {
				return By(prime, curve_etale_first_cohomology.PrimePowerPrimeToCharacteristic.Read(x).At(l, r))
			}))
		primeL := a.Have(
			"l itself among them",
			"«primeToCharacteristic»(l)",
			By(Normalized, powers.At(a.TermAs[Nat]("1")), nat_arith.PowOne.At(l)))
		even := a.Conjuncts(
			GroupPremises(prime, CurveAdicCohomology.Read(x).At(l)),
			"at each level degrees zero and two are cyclic of order l^r, the Frobenius "+
				"the number of constants on the first and the identity on the second",
			"the l-adic cohomology in degree zero is free of rank one",
			"and in degree two",
			"the l-adic Frobenius is the number of constants in degree zero and the identity in degree two")
		cech := a.Conjuncts(
			GroupPremises(primeL, AdicFirstCohomologyIsCech.Read(x).At(l)),
			"the l-adic first cohomology is the limit of the first Čech cohomology through the comparisons",
			"which commute with the action of an automorphism keeping the two charts")
		comparisonParts := a.Conjuncts(
			a.Unfolded(cech[0], module_homomorphism.ModuleIsomorphismDef),
			"the comparisons are linear",
			"one-to-one",
			"and onto the limit of the first Čech cohomology")
		first := a.Conjuncts(
			GroupPremises(prime, curve_etale_first_cohomology.CurveAdicFirstCohomology.Read(x).At(l)),
			"the limit of the first Čech cohomology is the Tate module, compatibly with the Frobenius",
			"and has a basis of 2g members")
		tateMap, tate := a.UnpackAs[Fun[Fun[Nat, firstClass], Fun[Nat, pairClassClass]]](first[0], "ψ")
		tateParts := a.Conjuncts(
			tate,
			"ψ is an isomorphism onto the Tate module",
			"and the Frobenius on Čech classes keeps the limit and goes to the Frobenius on the Tate module")
		basis, basisIn := a.UnpackAs[Fun[Nat, Fun[Nat, firstClass]]](first[1], "e")
		adicRing := a.TermAs[RingOps[Fun[Nat, Int]]]("adic_integer_ring(l)")
		adicCohomology := a.TermAs[ModuleOps[Fun[Nat, Int], Fun[Nat, godementClass]]](
			"«adicCohomology»(l, 1)")
		adicFirst := a.TermAs[ModuleOps[Fun[Nat, Int], Fun[Nat, firstClass]]]("«adicFirst»(l)")
		comparisons := a.TermAs[Fun[Fun[Nat, godementClass], Fun[Nat, firstClass]]]("«comparisons»(l)")
		godementLevel := a.Term("«godementLevel»(l, 1)")
		godementStep := a.Term("«godementStep»(l, 1)")
		composite := a.TermAs[Fun[Fun[Nat, godementClass], Fun[Nat, pairClassClass]]](
			"ψ ∘ «comparisons»(l)")
		frobenius := a.Have(
			"the Frobenius keeps the l-adic first cohomology, and ψ after "+
				"the comparisons carries it to the Frobenius on the Tate module",
			Statement{
				Binders: "∀p:permutation(A). " +
					"∀s:(num → " +
					"        set(num → " +
					"            set(prod(num, num → prod(set(A), A → A)) → " +
					"                prod(prod(set(A), prod(set(A), set(A))), prod(A → A, A))))).",
				Hypotheses: []string{
					"«frobeniusExtends»(p)",
					"s ∈ «adicCohomology»(l, 1).carrier",
				},
				Conclusion: "«transportOnAdicCohomology»(p, l, 1, s) ∈ «adicCohomology»(l, 1).carrier ∧ " +
					"(ψ ∘ «comparisons»(l))(«transportOnAdicCohomology»(p, l, 1, s)) = " +
					"«frobeniusOnTate»((ψ ∘ «comparisons»(l))(s))",
			},
			Derive(func(b *Argument) {
				p := b.FixAs[Permutation[A]]("p")
				s := b.FixAs[Fun[Nat, godementClass]]("s")
				given := b.Conjuncts(
					b.Assume(),
					"p is an automorphism of the separable closure",
					"p is the Frobenius on the geometric field",
					"s is a compatible sequence of classes")
				chart := b.Simplified(
					GroupPremises(given[0], given[1], curve_etale_sheaves.FrobeniusExtensionKeepsCharts.Read(x).At(p)))
				compared := b.TermAs[Fun[Nat, firstClass]]("«comparisons»(l, s)")
				image := b.TermAs[Fun[Nat, firstClass]]("«comparisons»(l, «transportOnAdicCohomology»(p, l, 1, s))")
				// The linearity of the comparisons is unfolded from their isomorphism, an untyped fact, so the
				// membership of their value at s is read from it on the untyped surface.
				square := b.Have(
					"the comparisons carry the image of s to the Čech Frobenius of their "+
						"value at s, which stays in the limit and goes to the Tate Frobenius",
					"«comparisons»(l, «transportOnAdicCohomology»(p, l, 1, s)) = "+
						"«transportOnAdicFirst»(p, l, «comparisons»(l, s)) ∧ "+
						"«transportOnAdicFirst»(p, l, «comparisons»(l, s)) ∈ «adicFirst»(l).carrier ∧ "+
						"ψ(«transportOnAdicFirst»(p, l, «comparisons»(l, s))) = «frobeniusOnTate»(ψ(«comparisons»(l, s)))",
					By(
						given[0],
						given[1],
						given[2],
						chart,
						module_homomorphism.HomIn.Read(comparisonParts[0]).AsFact().At(s),
						cech[1].At(p, s),
						tateParts[1].At(p, compared)))
				u, preimage := b.ObtainAs[Fun[Nat, godementClass]](
					"they are the comparisons of a compatible sequence u, the comparisons being onto",
					"∃u:(num → "+
						"        set(num → "+
						"            set(prod(num, num → prod(set(A), A → A)) → "+
						"                prod(prod(set(A), prod(set(A), set(A))), prod(A → A, A))))). "+
						"    u ∈ «adicCohomology»(l, 1).carrier ∧ "+
						"    «comparisons»(l, u) = «comparisons»(l, «transportOnAdicCohomology»(p, l, 1, s))",
					By(
						square,
						comparisonParts[2],
						set_basic.InImage.At(
							comparisons, b.TermAs[Set[Fun[Nat, godementClass]]]("«adicCohomology»(l, 1).carrier"), image)),
					Named("u"))
				agree := b.Have(
					"u is the image of s at every level, the comparison there being one-to-one",
					"∀j:num. u(j) = «transportOnCohomology»(p, «roots»(l, j), 1, s(j))",
					Derive(func(c *Argument) {
						c.FixAs[Nat]("j")
						level := c.TermAs[Nat]("l ^ j")
						classes := c.Have(
							"s(j) and u(j) are classes of level j",
							"s(j) ∈ «cohomology»(«roots»(l, j), 1).carrier ∧ u(j) ∈ «cohomology»(«roots»(l, j), 1).carrier",
							By(
								given[2],
								preimage,
								At(adic_integers.AdicLimitModuleDef, godementLevel, godementStep),
								At(derived_limit.InverseLimitMembership, godementLevel, godementStep, s),
								At(derived_limit.InverseLimitMembership, godementLevel, godementStep, u)))
						transported := c.Have(
							"so is the image of s(j), the Frobenius acting on the classes of level j",
							"«transportOnCohomology»(p, «roots»(l, j), 1, s(j)) ∈ «cohomology»(«roots»(l, j), 1).carrier",
							By(
								chart,
								classes,
								rootsTransportIsomorphism.Read(x).At(level, p, c.TermAs[Nat]("1")),
								module_homomorphism.ModuleIsomorphismDef,
								module_homomorphism.HomIn))
						oneToOne := c.Have(
							"the comparison of level j is one-to-one",
							"injective_on(«cohomology»(«roots»(l, j), 1).carrier, «comparison»(«roots»(l, j)))",
							By(
								curve_etale_site.CurveEtaleSite.Read(x),
								curve_etale_site.EtalePlacesConservative.Read(x),
								curve_etale_sheaves.RootsOfUnitySheaf.Read(x).At(level),
								At(
									sheaf_cech_comparison.FirstCohomologyIsCech,
									c.Term("int_ring"),
									c.Term("«etaleSite»"),
									c.Term("«etaleCovers»"),
									c.Term("«places»"),
									c.Term("«placeLifts»"),
									c.Term("«liftImage»"),
									c.Term("«roots»(l, j)"),
									c.Term("«pullback»"),
									c.Term("«geometricBase»")),
								module_homomorphism.ModuleIsomorphismDef))
						same := c.Have(
							"and it takes u(j) and the image of s(j) to one class",
							"«comparison»(«roots»(l, j), u(j)) = "+
								"«comparison»(«roots»(l, j), «transportOnCohomology»(p, «roots»(l, j), 1, s(j)))",
							By(preimage))
						c.Show(
							"so u(j) is the image of s(j)",
							By(oneToOne, transported, classes, same, functions.InjectiveOnDef))
					}))
				b.Do(SplitConj(
					Case(
						"so the image of s is u, a compatible sequence",
						By(agree, preimage)),
					Case(
						"and ψ after the comparisons carries it to the Frobenius on the Tate module",
						By(square, functions.ComposeApply.At(tateMap, comparisons)))))
			}))
		a.Do(SplitConjAll(
			Case(
				"at each level: degrees zero and two from the l-adic theorem, "+
					"degree one from the classes of degree zero, and nothing above two",
				Derive(func(b *Argument) {
					r := b.FixAs[Nat]("r")
					level := b.TermAs[Nat]("l ^ r")
					firstGroup := b.TermAs[GroupOps[godementClass]](
						"module_additive_group(«cohomology»(«roots»(l, r), 1))")
					torsion := b.TermAs[GroupOps[pairClassClass]]("«geometricPicZeroTorsion»(l ^ r)")
					torsionIso := b.Have(
						"the first cohomology is isomorphic to the l^r-torsion of the classes of degree zero",
						"group_isomorphic(module_additive_group(«cohomology»(«roots»(l, r), 1)), "+
							"    «geometricPicZeroTorsion»(l ^ r))",
						By(
							powers.At(r),
							RootsOfUnityFirstCohomology.Read(x).At(level),
							group_isomorphism.GroupIsomorphicDef.At(firstGroup, torsion)))
					cyclic := b.Have(
						"which is a product of 2g cyclic groups of order l^r",
						"group_isomorphic(module_additive_group(«cohomology»(«roots»(l, r), 1)), "+
							"    cyclic_power_group(l ^ r, 2 * «genus»))",
						By(
							torsionIso,
							prime,
							curve_tate_module.GeometricPicZeroDivisible.Read(x).At(l),
							group_isomorphism.IsomorphicTrans.At(
								firstGroup,
								torsion,
								b.TermAs[GroupOps[Fun[Nat, Nat]]]("cyclic_power_group(l ^ r, 2 * «genus»)"))))
					b.Show(
						"degrees zero and two with their Frobenius, the l^r-torsion in degree one, and nothing above two",
						By(
							powers.At(r),
							even[0].At(r),
							cyclic,
							RootsOfUnityFirstCohomology.Read(x).At(level),
							EtaleCohomologyOfRootsOfUnity.Read(x).At(level)))
				})),
			Case(
				"the l-adic cohomology in degree zero is free of rank one",
				By(even[1])),
			Case(
				"the inverse of the comparisons carries the basis of 2g members to the l-adic first cohomology",
				Derive(func(b *Argument) {
					inverse := b.TermAs[Fun[Fun[Nat, firstClass], Fun[Nat, godementClass]]]("«inverse»")
					b.Take(b.TermAs[Fun[Nat, Fun[Nat, godementClass]]]("«inverse» ∘ e"))
					b.Show(
						"an isomorphism carries a basis to a basis",
						By(
							basisIn,
							cech[0],
							module_homomorphism.IsomorphismInverse.At(adicRing, adicCohomology, adicFirst, comparisons),
							linear_independence.IndexedBasisTransport.At(
								adicRing,
								adicFirst,
								adicCohomology,
								inverse,
								b.TermAs[Nat]("2 * «genus»"),
								basis)))
				})),
			Case(
				"the l-adic cohomology in degree two is free of rank one",
				By(even[2])),
			Case(
				"ψ after the comparisons is the isomorphism onto the Tate module",
				Derive(func(b *Argument) {
					b.Take(composite)
					b.Show(
						"a composite of isomorphisms, the Frobenius kept and carried",
						By(
							cech[0],
							tateParts[0],
							module_homomorphism.IsomorphismCompose.At(
								adicRing,
								adicCohomology,
								adicFirst,
								b.TermAs[ModuleOps[Fun[Nat, Int], Fun[Nat, pairClassClass]]]("tate_module(«geometricPicZero», l)"),
								comparisons,
								tateMap),
							frobenius))
				})),
			Case(
				"the l-adic Frobenius is the number of constants in degree zero and the identity in degree two",
				By(even[3]))))
	}),
	Reading: "Everything here is proved by counting and on the curve: no Jacobian enters, " +
		"and the statement does not depend on the trace of the Frobenius on the Tate module. " +
		"The coefficients are the roots of unity and the Frobenius the arithmetic one, which " +
		"is the form the proof produces; with constant coefficients and the geometric " +
		"Frobenius the degrees zero and two exchange their roles. The genus is that of the " +
		"curve over its finite field of constants. The cohomology is the cohomology of the " +
		"Godement resolution along the geometric points, at the terminal object of the site, " +
		"whose objects are a basis of the étale schemes over the curve and not all of them.",
})}
