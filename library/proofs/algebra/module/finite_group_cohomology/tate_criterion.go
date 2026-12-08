package finite_group_cohomology

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/cyclic_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_group/finite_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_group/sylow"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group_action"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group_isomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/quotient_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/cochain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/group_cohomology"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/group_module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/inflation_restriction"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// subgroupVanishingRestricts — The hypotheses on the first two
// cohomology groups pass to a subgroup.
var subgroupVanishingRestricts = subgroupVanishingRestrictsThm{family.Add(registry.ProofEntry{
	Name: "subgroupVanishingRestricts",
	Key:  "prop_2ca68af04b6e5683",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). ∀G:group_ops(C). ∀M:module_ops(A, B). ∀act:(C → B → B). ∀H L:set(C).",
		Hypotheses: []string{
			"subgroup(G, H)",
			"∀K:set(C). subgroup(G, K) ⇒ «vanishesInLowDegrees»(restrict_group(G, K))",
			"subgroup(restrict_group(G, H), L)",
		},
		Conclusion: "«vanishesInLowDegrees»(restrict_group(restrict_group(G, H), L))",
		Abbrev: Abbrev{
			{Name: "vanishesInLowDegrees", Text: "λJ:group_ops(C). " +
				"    (cocycles(group_cochain_complex(R, J, M, act), 1) = " +
				"        coboundaries(group_cochain_complex(R, J, M, act), 1)) ∧ " +
				"    (cocycles(group_cochain_complex(R, J, M, act), 2) = " +
				"        coboundaries(group_cochain_complex(R, J, M, act), 2))"},
		},
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		G *Expr[GroupOps[C]],
		M *Expr[ModuleOps[A, B]],
		act *Arrow2[C, B, B],
		H, L *Expr[Set[C]],
		given Fact,
	) {
		parts := a.Conjuncts(
			given,
			"H is a subgroup of G",
			"the first two degrees vanish on every subgroup of G",
			"L is a subgroup of H")
		isH, vanishing, sub := parts[0], parts[1], parts[2]
		nested := a.Have(
			"restricting to H and then to L is restricting to L",
			"restrict_group(restrict_group(G, H), L) = restrict_group(G, L)",
			Simp(group.GroupOpsData.Parts, Fwd(group.RestrictGroupDef)),
			Basic())
		a.Show(
			"a subgroup of H is a subgroup of G, where the first two degrees vanish",
			Simp(Fwd(nested)),
			By(vanishing, isH, sub, group_isomorphism.SubgroupTrans.At(G, H, L)))
	}),
})}

// pGroupCohomologyTrivial — Tate's criterion for p-groups by induction
// on the group order, using a normal subgroup of index p.
var pGroupCohomologyTrivial = pGroupCohomologyTrivialThm{family.Add(registry.ProofEntry{
	Name: "pGroupCohomologyTrivial",
	Key:  "prop_6a8b94a4bc699349",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). " +
			"∀M:module_ops(A, B). " +
			"∀act:(C → B → B). " +
			"∀p:num. " +
			"∀G:group_ops(C). " +
			"∀n:num.",
		Hypotheses: []string{
			"nat_prime(p)",
			"p_group(G, p)",
			"group_module(R, G, M, act)",
			"∀H:set(C). subgroup(G, H) ⇒ «vanishesInLowDegrees»(restrict_group(G, H))",
			"0 < n",
		},
		Conclusion: "cocycles(group_cochain_complex(R, G, M, act), n) = " +
			"coboundaries(group_cochain_complex(R, G, M, act), n)",
		Abbrev: Abbrev{
			{Name: "vanishesInLowDegrees", Text: "λJ:group_ops(C). " +
				"    (cocycles(group_cochain_complex(R, J, M, act), 1) = " +
				"        coboundaries(group_cochain_complex(R, J, M, act), 1)) ∧ " +
				"    (cocycles(group_cochain_complex(R, J, M, act), 2) = " +
				"        coboundaries(group_cochain_complex(R, J, M, act), 2))"},
			{Name: "vanishesAtDegree", Text: "λJ:group_ops(C). λi:num. " +
				"    cocycles(group_cochain_complex(R, J, M, act), i) = " +
				"    coboundaries(group_cochain_complex(R, J, M, act), i)"},
			{Name: "invariants", Text: "λJ:group_ops(C). λH:set(C). " +
				"    restrict_module(M, group_invariants(restrict_group(J, H), M.carrier, act))"},
			{Name: "quotientCochains", Text: "λJ:group_ops(C). λH:set(C). " +
				"    group_cochain_complex(R, quotient_group(J, H), «invariants»(J, H), coset_action(act))"},
		},
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		M *Expr[ModuleOps[A, B]],
		act *Arrow2[C, B, B],
		p *Expr[Nat],
		G *Expr[GroupOps[C]],
		n *Expr[Nat],
		given Fact,
	) {
		type Cochain = Fun[Fun[Nat, C], B]
		hypotheses := a.Conjuncts(
			given,
			"p is prime",
			"G is a p-group",
			"G acts on M",
			"the first two degrees vanish on every subgroup",
			"the degree is positive")
		prime := hypotheses[0]
		induction := a.Have(
			"such p-groups have zero cohomology by induction on their order",
			Statement{
				Binders: "∀m:num. ∀J:group_ops(C).",
				Hypotheses: []string{
					"p_group(J, p)",
					"group_module(R, J, M, act)",
					"∀H:set(C). subgroup(J, H) ⇒ «vanishesInLowDegrees»(restrict_group(J, H))",
					"card(J.carrier) = m",
				},
				Conclusion: "∀i:num. 0 < i ⇒ «vanishesAtDegree»(J, i)",
			},
			ByInduction(nat_order.StrongInduction,
				Case(
					"reduce to a smaller normal subgroup and a cyclic quotient",
					Derive(func(b *Argument) {
						b.FixAs[Nat]("m")
						earlier := b.Assume()
						J := b.FixAs[GroupOps[C]]("J")
						assumptions := b.Conjuncts(
							b.Assume(),
							"J is a p-group",
							"J acts on M",
							"the low degrees vanish on subgroups",
							"J has order m")
						pGroupJ, actedJ, lowOnSubgroups, order :=
							assumptions[0], assumptions[1], assumptions[2], assumptions[3]
						finite := finite_group.PGroupFinite.Read(pGroupJ)
						carrier := b.TermAs[Set[C]]("J.carrier")
						groupOn := group_action.ActingGroup.Read(group_module.GroupModuleAction.Read(actedJ))
						low := b.Have(
							"the first two degrees vanish for J itself",
							"«vanishesInLowDegrees»(J)",
							Derive(func(c *Argument) {
								self := c.Have(
									"restriction to the entire carrier keeps the group",
									"restrict_group(J, J.carrier) = J",
									Simp(group.GroupOpsData.Parts, Fwd(group.RestrictGroupDef)),
									Basic())
								c.Show(
									"the carrier is a subgroup",
									By(self, lowOnSubgroups.At(carrier), group.CarrierSubgroupOn.Read(groupOn)))
							}))
						b.Cases(b.Term("1 < card(J.carrier)"))
						b.Otherwise(
							"a group of order one has no positive cohomology: its order kills every class",
							func(c *Argument, small Fact) {
								unit := c.Have(
									"J has order one",
									"card(J.carrier) = 1",
									ByArith(small, finite, finite_group.CarrierCardPositive.Read(groupOn)))
								i := c.FixAs[Nat]("i")
								positive := c.Assume()
								complex := c.Have(
									"the cochains of J form a complex",
									"cochain_complex(R, group_cochain_complex(R, J, M, act))",
									By(actedJ, group_cohomology.GroupCochainComplex.At(R, J, M, act)))
								cocycleGroup := c.Conjuncts(
									cochain_complex.CocycleGroup.Read(complex).At(i),
									"the cocycles of J form a group",
									"the coboundaries are a subgroup of it")
								contained := c.Have(
									"every cocycle is its own first power, which the order of J kills",
									"cocycles(group_cochain_complex(R, J, M, act), i) ⊆ "+
										"coboundaries(group_cochain_complex(R, J, M, act), i)",
									Simp(Fwd(set_basic.SubsetDef)),
									Derive(func(d *Argument) {
										z := d.FixAs[Cochain]("z")
										member := d.Assume()
										d.Show(
											"restriction and corestriction at the order one",
											By(
												actedJ,
												finite,
												positive,
												unit,
												member,
												group_cohomology.RestrictionCorestriction.At(R, J, M, act, i),
												group.PowOne.Read(cocycleGroup[0]).AsFact().At(z)))
									}))
								c.Show(
									"so the cocycles are the coboundaries",
									BySets(contained, cochain_complex.CoboundariesSubsetCocycles.Read(complex).At(i)))
							})
						b.When(
							"a larger p-group has a smaller normal subgroup with prime quotient",
							func(c *Argument, large Fact) {
								H, picked := c.ObtainAs[Set[C]](
									"choose the subgroup of prime index",
									"∃H:set(C). "+
										"    normal_subgroup(J, H) ∧ "+
										"    p_group(restrict_group(J, H), p) ∧ "+
										"    card(H) < card(J.carrier) ∧ "+
										"    card(quotient_group(J, H).carrier) = p",
									By(groupOn, pGroupJ, prime, large, At(sylow.PGroupNormalPrimeQuotient, J, p)))
								K := c.TermAs[GroupOps[C]]("restrict_group(J, H)")
								JH := c.TermAs[GroupOps[Set[C]]]("quotient_group(J, H)")
								invariants := c.TermAs[ModuleOps[A, B]]("«invariants»(J, H)")
								quotAct := c.TermAs[Fun2[Set[C], B, B]]("coset_action(act)")
								one := c.TermAs[Nat]("1")
								two := c.TermAs[Nat]("2")
								isH := c.Have(
									"the chosen H is a subgroup",
									"subgroup(J, H)",
									By(picked, group.NormalSubgroupSubgroup.At(J, H)))
								hAct := c.Have(
									"the action restricts",
									"group_module(R, restrict_group(J, H), M, act)",
									By(actedJ, isH, At(group_module.GroupModuleRestrict, R, J, M, act, H)))
								hLow := c.Have(
									"the vanishing hypotheses restrict to H",
									Statement{
										Binders: "∀L:set(C).",
										Hypotheses: []string{
											"subgroup(restrict_group(J, H), L)",
										},
										Conclusion: "«vanishesInLowDegrees»(restrict_group(restrict_group(J, H), L))",
									},
									By(isH, lowOnSubgroups, At(subgroupVanishingRestricts, R, J, M, act, H)))
								size := c.Have(
									"the order of the restricted group is card(H)",
									"card(restrict_group(J, H).carrier) = card(H)",
									Simp(Fwd(group.RestrictGroupDef)),
									Basic())
								hSize := c.TermAs[Nat]("card(H)")
								vanished := c.Have(
									"by induction H has no positive cohomology",
									"∀i:num. 0 < i ⇒ «vanishesAtDegree»(restrict_group(J, H), i)",
									ByArith(order, picked, size, hAct, hLow, earlier.At(hSize, K)))
								quotient := c.Have(
									"the quotient is a finite group",
									"finite(quotient_group(J, H).carrier) ∧ group_on(quotient_group(J, H))",
									By(
										finite,
										groupOn,
										picked,
										quotient_group.QuotientGroupOn.At(J, H),
										quotient_group.LeftCosetsFinite.At(c.TermAs[Fun2[C, C, C]]("J.mul"), carrier, H),
										quotient_group.QuotientGroupDef))
								quotientModule := c.Have(
									"the invariants of H are a module of the quotient",
									"group_module(R, quotient_group(J, H), «invariants»(J, H), coset_action(act))",
									By(picked, actedJ, vanished, At(inflation_restriction.InflateVanishing, R, J, M, act, H, one)))
								cyclic := c.Have(
									"the quotient of prime order is cyclic",
									"cyclic_group(quotient_group(J, H))",
									By(prime, picked, quotient, At(cyclic_group.PrimeOrderCyclic, JH, p)))
								s, generator := c.ObtainAs[Set[C]](
									"choose a cyclic generator of the quotient",
									"∃s:set(C). "+
										"    s ∈ quotient_group(J, H).carrier ∧ "+
										"    quotient_group(J, H).carrier = cyclic_subgroup(quotient_group(J, H), s)",
									By(cyclic, cyclic_group.CyclicGroupDef.At(JH)))
								quotientLow := c.Have(
									"inflation transfers vanishing in degrees one and two to the quotient",
									"cocycles(«quotientCochains»(J, H), 1) = coboundaries(«quotientCochains»(J, H), 1) ∧ "+
										"cocycles(«quotientCochains»(J, H), 2) = coboundaries(«quotientCochains»(J, H), 2)",
									By(
										picked,
										actedJ,
										low,
										vanished,
										At(inflation_restriction.InflateVanishing, R, J, M, act, H, one),
										At(inflation_restriction.InflateVanishing, R, J, M, act, H, two)))
								i := c.FixAs[Nat]("i")
								positive := c.Assume()
								quotientVanishes := c.Have(
									"cyclic periodicity gives vanishing for the quotient in degree i",
									"cocycles(«quotientCochains»(J, H), i) = coboundaries(«quotientCochains»(J, H), i)",
									By(
										quotientModule,
										quotient,
										quotientLow,
										generator,
										positive,
										At(cyclicCohomologyTrivial, R, JH, invariants, quotAct, s, i)))
								c.Show(
									"and inflation carries it to J",
									By(
										picked,
										actedJ,
										vanished,
										positive,
										quotientVanishes,
										At(inflation_restriction.InflateVanishing, R, J, M, act, H, i)))
							})
					}),
				)))
		a.Show(
			"apply the size induction at G and n",
			By(given, induction.At(a.TermAs[Nat]("card(G.carrier)"), G)))
	}),
})}

// CohomologicallyTrivial — Tate's criterion: a module of a finite group
// whose first and second cohomology vanish on every subgroup has no
// cohomology in any positive degree. Sylow subgroups detect the
// cohomology, and on a p-group an induction on the order through a
// normal subgroup of index p reduces it to a cyclic quotient.
var CohomologicallyTrivial = cohomologicallyTrivialThm{family.Add(registry.ProofEntry{
	Name: "CohomologicallyTrivial",
	Key:  "prop_f5c7411fe489a861",
	Reading: "The hypothesis is read at every subgroup, the whole group and the " +
		"trivial one included. The conclusion holds at every subgroup too, by the " +
		"statement applied to it. Negative degrees and Tate cohomology are not stated.",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). ∀G:group_ops(C). ∀M:module_ops(A, B). ∀act:(C → B → B). ∀n:num.",
		Hypotheses: []string{
			"group_module(R, G, M, act)",
			"finite(G.carrier)",
			"∀H:set(C). " +
				"    subgroup(G, H) ⇒ " +
				"    cocycles(group_cochain_complex(R, restrict_group(G, H), M, act), 1) = " +
				"    coboundaries(group_cochain_complex(R, restrict_group(G, H), M, act), 1) ∧ " +
				"    cocycles(group_cochain_complex(R, restrict_group(G, H), M, act), 2) = " +
				"    coboundaries(group_cochain_complex(R, restrict_group(G, H), M, act), 2)",
			"0 < n",
		},
		Conclusion: "cocycles(group_cochain_complex(R, G, M, act), n) = " +
			"coboundaries(group_cochain_complex(R, G, M, act), n)",
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		G *Expr[GroupOps[C]],
		M *Expr[ModuleOps[A, B]],
		act *Arrow2[C, B, B],
		n *Expr[Nat],
		given Fact,
	) {
		locally := a.Have(
			"all Sylow subgroups have vanishing cohomology",
			Statement{
				Binders:    "∀p:num. ∀P:set(C).",
				Hypotheses: []string{"nat_prime(p)", "sylow_subgroup(G, p, P)"},
				Conclusion: "cocycles(group_cochain_complex(R, restrict_group(G, P), M, act), n) = " +
					"coboundaries(group_cochain_complex(R, restrict_group(G, P), M, act), n)",
			},
			Derive(func(b *Argument) {
				p := b.FixAs[Nat]("p")
				P := b.FixAs[Set[C]]("P")
				chosen := b.Conjuncts(
					b.Assume(),
					"p is prime",
					"P is a Sylow p-subgroup")
				prime, sylowP := chosen[0], chosen[1]
				isP := sylow.SylowSubgroupSubgroup.Read(sylowP)
				pgroup := finite_group.PSubgroupPGroup.Read(sylow.SylowSubgroupPSubgroup.Read(sylowP))
				K := b.TermAs[GroupOps[C]]("restrict_group(G, P)")
				action := b.Have(
					"the action restricts to the Sylow subgroup",
					"group_module(R, restrict_group(G, P), M, act)",
					By(given, isP, At(group_module.GroupModuleRestrict, R, G, M, act, P)))
				hypotheses := b.Have(
					"the first two degrees vanish on subgroups of P",
					Statement{
						Binders:    "∀L:set(C).",
						Hypotheses: []string{"subgroup(restrict_group(G, P), L)"},
						Conclusion: "cocycles(group_cochain_complex(R, restrict_group(restrict_group(G, P), L), M, act), " +
							"    1) = " +
							"coboundaries(group_cochain_complex(R, restrict_group(restrict_group(G, P), L), M, act), 1) ∧ " +
							"cocycles(group_cochain_complex(R, restrict_group(restrict_group(G, P), L), M, act), 2) = " +
							"coboundaries(group_cochain_complex(R, restrict_group(restrict_group(G, P), L), M, act), 2)",
					},
					By(given, isP, At(subgroupVanishingRestricts, R, G, M, act, P)))
				b.Show(
					"the p-group induction gives vanishing in degree n",
					By(given, prime, pgroup, action, hypotheses, At(pGroupCohomologyTrivial, R, M, act, p, K, n)))
			}))
		a.Show(
			"Sylow subgroups detect vanishing in positive degree",
			By(given, locally, At(SylowDetectsCohomology, R, G, M, act, n)))
	}),
})}
