package group_module

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group_action"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/quotient_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/submodule"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// GroupInvariantsMembership — A fixed vector lies in the acted-on set and
// is fixed by every element of the acting group.
var GroupInvariantsMembership = groupInvariantsMembershipThm{family.Add(registry.ProofEntry{
	Name: "GroupInvariantsMembership",
	Key:  "prop_241bfcf594ceb3cc",
	Build: family.Theorem(Statement{
		Binders:    "∀G:group_ops(C). ∀X:set(B). ∀act:(C → B → B). ∀x:B.",
		Conclusion: "x ∈ group_invariants(G, X, act) ⇔ x ∈ X ∧ (∀g:C. g ∈ G.carrier ⇒ act(g, x) = x)",
	}, func(a *Argument) {
		a.Show(
			"read membership in the invariant set",
			BySets(GroupInvariantsDef))
	}),
})}

// GroupInvariantsSubmodule — The vectors fixed by a group acting linearly form a submodule.
var GroupInvariantsSubmodule = groupInvariantsSubmoduleThm{family.Add(registry.ProofEntry{
	Name: "GroupInvariantsSubmodule",
	Key:  "prop_4a311fcdde6b55ce",
	Build: family.Theorem(Statement{
		Binders:    "∀R:ring_ops(A). ∀G:group_ops(C). ∀M:module_ops(A, B). ∀act:(C → B → B).",
		Hypotheses: []string{"group_module(R, G, M, act)"},
		Conclusion: "submodule(R, M, group_invariants(G, M.carrier, act))",
		Abbrev:     Abbrev{},
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		G *Expr[GroupOps[C]],
		M *Expr[ModuleOps[A, B]],
		act *Arrow2[C, B, B],
		given Fact,
	) {
		moduleOn := GroupModuleModule.Read(given)
		linear := Read(GroupModuleLinear, given)
		additive := a.Have(
			"the vectors form an additive group",
			"group_on(module_additive_group(M))",
			By(module.AddGroupOn.Read(moduleOn)))
		zero := a.Have(
			"zero lies in the coefficient carrier",
			"M.zero ∈ M.carrier",
			By(group.OneIn.Read(additive)))
		addClosed := a.Have(
			"sums stay in the coefficient carrier",
			"∀u v:B. u ∈ M.carrier ∧ v ∈ M.carrier ⇒ M.add(u, v) ∈ M.carrier",
			By(group.MulIn.Read(additive)))
		negClosed := a.Have(
			"negatives stay in the coefficient carrier",
			"∀u:B. u ∈ M.carrier ⇒ M.neg(u) ∈ M.carrier",
			By(group.InvIn.Read(additive)))
		a.Show(
			"the fixed vectors form a submodule",
			Simp(Fwd(submodule.SubmoduleDef)),
			SplitConj(
				Case(
					"fixed vectors form an additive subgroup",
					Simp(Fwd(group.SubgroupDef), Fwd(module_record.ModuleAdditiveGroupDef)),
					SplitConjAll(
						Case(
							"every fixed vector lies in the coefficient carrier",
							Simp(Fwd(set_basic.SubsetDef), Fwd(GroupInvariantsMembership)),
							BySets()),
						Case(
							"every linear action keeps zero",
							Simp(Fwd(GroupInvariantsMembership)),
							By(zero, linear, module_homomorphism.HomZero)),
						Case(
							"fixed vectors are closed under addition",
							Derive(func(b *Argument) {
								u := b.FixAs[B]("u")
								v := b.FixAs[B]("v")
								members := b.Simplified(b.Assume(), Fwd(GroupInvariantsMembership))
								b.Do(Simp(Fwd(GroupInvariantsMembership)), SplitConj(
									Case(
										"the sum lies in the coefficient carrier",
										By(members, addClosed.At(u, v))),
									Case(
										"each action preserves the sum",
										Derive(func(c *Argument) {
											g := c.FixAs[C]("g")
											inG := c.Assume()
											c.Show(
												"linearity preserves the sum of fixed vectors",
												By(
													inG,
													members,
													linear.At(g),
													module_homomorphism.HomAdd.At(R, M, M, c.TermAs[Fun[B, B]]("act(g)"), u, v)))
										})),
								))
							})),
						Case(
							"fixed vectors are closed under negation",
							Derive(func(b *Argument) {
								u := b.FixAs[B]("u")
								member := b.Simplified(b.Assume(), Fwd(GroupInvariantsMembership))
								b.Do(Simp(Fwd(GroupInvariantsMembership)), SplitConj(
									Case(
										"the negative lies in the coefficient carrier",
										By(member, negClosed.At(u))),
									Case(
										"each action preserves the negative",
										Derive(func(c *Argument) {
											g := c.FixAs[C]("g")
											inG := c.Assume()
											c.Show(
												"linearity preserves the negative of a fixed vector",
												By(
													inG,
													member,
													linear.At(g),
													module_homomorphism.HomNeg.At(R, M, M, c.TermAs[Fun[B, B]]("act(g)"), u)))
										})),
								))
							})),
					)),
				Case(
					"fixed vectors are closed under scaling",
					Derive(func(b *Argument) {
						r := b.FixAs[A]("r")
						u := b.FixAs[B]("u")
						member := b.Simplified(b.Assume(), Fwd(GroupInvariantsMembership))
						b.Do(Simp(Fwd(GroupInvariantsMembership)), SplitConj(
							Case(
								"the scalar multiple lies in the coefficient module",
								By(moduleOn, member, module.SmulIn.At(R, M, r, u))),
							Case(
								"each group element fixes the scalar multiple",
								Derive(func(c *Argument) {
									g := c.FixAs[C]("g")
									inG := c.Assume()
									c.Show(
										"the linear action preserves scalar multiples of fixed vectors",
										By(
											inG,
											member,
											linear.At(g),
											module_homomorphism.HomSmul.At(R, M, M, c.TermAs[Fun[B, B]]("act(g)"), r, u)))
								})),
						))
					})),
			))
	}),
})}

// normalInvariantStable — The whole group preserves the invariant
// vectors of a normal subgroup.
var normalInvariantStable = normalInvariantStableThm{family.Add(registry.ProofEntry{
	Name: "normalInvariantStable",
	Key:  "prop_7a9a56e91f36d165",
	Build: family.Theorem(Statement{
		Binders: "∀G:group_ops(C). ∀X:set(B). ∀act:(C → B → B). ∀H:set(C). ∀g:C. ∀x:B.",
		Hypotheses: []string{
			"group_action(G, X, act)",
			"normal_subgroup(G, H)",
			"g ∈ G.carrier",
			"x ∈ group_invariants(restrict_group(G, H), X, act)",
		},
		Conclusion: "act(g, x) ∈ group_invariants(restrict_group(G, H), X, act)",
	}, func(
		a *Argument,
		G *Expr[GroupOps[C]],
		X *Expr[Set[B]],
		act *Arrow2[C, B, B],
		H *Expr[Set[C]],
		g *Expr[C],
		x *Expr[B],
		given Fact,
	) {
		facts := a.Conjuncts(
			given,
			"G acts on X",
			"H is normal",
			"g belongs to G",
			"x is H-invariant")
		action, normal, inG := facts[0], facts[1], facts[2]
		groupOn := a.Have(
			"the acting group is a group",
			"group_on(G)",
			By(group_action.ActingGroup.Read(action)))
		invariants := a.Simplified(facts[3], Fwd(GroupInvariantsMembership), Fwd(group.RestrictGroupDef))
		inX := a.Have(
			"x belongs to the set acted on",
			"x ∈ X",
			By(invariants))
		subgroup := a.Have(
			"H is a subgroup",
			"subgroup(G, H)",
			By(group.NormalSubgroupSubgroup.Read(normal)))
		a.Show(
			"the translated vector still satisfies the two invariant conditions",
			Simp(Fwd(GroupInvariantsMembership), Fwd(group.RestrictGroupDef)),
			SplitConj(
				Case(
					"the translated vector remains in X",
					By(action, inG, inX, group_action.ActIn.At(G, X, act, g, x))),
				Case(
					"H fixes the translate",
					Derive(func(b *Argument) {
						h := b.FixAs[C]("h")
						inH := b.Assume()
						inv := b.Have(
							"the inverse of g belongs to G",
							"G.inv(g) ∈ G.carrier",
							By(groupOn, inG, group.InvIn))
						conjugate := b.TermAs[C]("G.mul(G.mul(G.inv(g), h), g)")
						hInG := b.Have(
							"h belongs to G",
							"h ∈ G.carrier",
							BySets(inH, group.SubgroupSubset.Read(subgroup)))
						inHConj := b.Have(
							"normality puts the conjugate of h in H",
							"G.mul(G.mul(G.inv(g), h), g) ∈ H",
							By(
								Normalized,
								inv,
								inH,
								group.InvInvOn.At(G, g),
								groupOn,
								inG,
								group.NormalSubgroupConjugate.Read(normal).AsFact().At(b.TermAs[C]("G.inv(g)"), h)))
						inGConj := b.Have(
							"the conjugate also belongs to G",
							"G.mul(G.mul(G.inv(g), h), g) ∈ G.carrier",
							BySets(inHConj, group.SubgroupSubset.Read(subgroup)))
						hg := b.TermAs[C]("G.mul(h, g)")
						hgIn := b.Have(
							"the product h times g lies in G",
							"G.mul(h, g) ∈ G.carrier",
							By(groupOn, hInG, inG, group.MulIn.At(G, h, g)))
						product := b.Have(
							"h times g equals g times the conjugate",
							"G.mul(h, g) = G.mul(g, G.mul(G.mul(G.inv(g), h), g))",
							By(
								groupOn,
								inG,
								hInG,
								inv,
								hgIn,
								group.AssocOn.At(G, b.TermAs[C]("G.inv(g)"), h, g),
								group.MulInvCancelLeftOn.At(G, g, hg)))
						fixed := b.Have(
							"the conjugate of h fixes x",
							"act(G.mul(G.mul(G.inv(g), h), g), x) = x",
							By(inHConj, invariants))
						b.Show(
							"h acting on g acting on x is g acting on the fixed vector x",
							By(
								product,
								fixed,
								action,
								inG,
								inX,
								hInG,
								inGConj,
								group_action.ActMul.At(G, X, act, h, g, x),
								group_action.ActMul.At(G, X, act, g, conjugate, x)))
					})),
			))
	}),
})}

// CosetActionOnRepresentative — A coset acts on a fixed vector by
// the action of any of its representatives.
var CosetActionOnRepresentative = cosetActionOnRepresentativeThm{family.Add(registry.ProofEntry{
	Name: "CosetActionOnRepresentative",
	Key:  "prop_b23e0330f46d7b75",
	Build: family.Theorem(Statement{
		Binders: "∀G:group_ops(C). ∀X:set(B). ∀act:(C → B → B). ∀H:set(C). ∀g:C. ∀x:B.",
		Hypotheses: []string{
			"group_action(G, X, act)",
			"subgroup(G, H)",
			"g ∈ G.carrier",
			"x ∈ group_invariants(restrict_group(G, H), X, act)",
		},
		Conclusion: "coset_action(act, coset_map(G.mul, H, g), x) = act(g, x)",
	}, func(
		a *Argument,
		G *Expr[GroupOps[C]],
		X *Expr[Set[B]],
		act *Arrow2[C, B, B],
		H *Expr[Set[C]],
		g *Expr[C],
		x *Expr[B],
		given Fact,
	) {
		facts := a.Conjuncts(
			given,
			"G acts on X",
			"H is a subgroup",
			"g belongs to G",
			"x is H-invariant")
		action, subgroup, inG := facts[0], facts[1], facts[2]
		groupOn := a.Have(
			"the acting group is a group",
			"group_on(G)",
			By(group_action.ActingGroup.Read(action)))
		invariant := a.Simplified(facts[3], Fwd(GroupInvariantsMembership), Fwd(group.RestrictGroupDef))
		inX := a.Have(
			"x belongs to X",
			"x ∈ X",
			By(invariant))
		rep := a.TermAs[C]("εr:C. r ∈ coset_map(G.mul, H, g)")
		gMember := a.Have(
			"g belongs to its coset",
			"g ∈ coset_map(G.mul, H, g)",
			By(groupOn, subgroup, inG, group.CosetMapDef, group.InOwnLeftCosetOn))
		nonempty := a.Have(
			"the coset has a representative",
			"∃r:C. r ∈ coset_map(G.mul, H, g)",
			Witness(g),
			By(gMember))
		_, chosen := a.ObtainChosen(
			"choose a representative from the nonempty coset",
			"∃r:C. r ∈ coset_map(G.mul, H, g)",
			nonempty)
		repIn := a.Have(
			"the representative is a member of G",
			"(εr:C. r ∈ coset_map(G.mul, H, g)) ∈ G.carrier",
			BySets(
				chosen,
				groupOn,
				inG,
				group.SubgroupSubset.Read(subgroup),
				group.LeftCosetIn,
				group.CosetMapDef))
		offset := a.TermAs[C]("G.mul(G.inv(g), (εr:C. r ∈ coset_map(G.mul, H, g)))")
		left := a.Have(
			"the chosen representative belongs to the left coset gH",
			"(εr:C. r ∈ coset_map(G.mul, H, g)) ∈ left_coset(G.mul, g, H)",
			By(chosen, group.CosetMapDef.At(a.TermAs[Op[C]]("G.mul"), H)))
		inH := a.Have(
			"the chosen representative differs from g by an element of H",
			"G.mul(G.inv(g), (εr:C. r ∈ coset_map(G.mul, H, g))) ∈ H",
			By(
				groupOn,
				inG,
				repIn,
				left,
				group.SubgroupSubset.Read(subgroup),
				group.InLeftCosetOn.At(G, g, rep, H)))
		offsetIn := a.Have(
			"the offset belongs to G",
			"G.mul(G.inv(g), (εr:C. r ∈ coset_map(G.mul, H, g))) ∈ G.carrier",
			BySets(inH, group.SubgroupSubset.Read(subgroup)))
		fixed := a.Have(
			"the offset fixes x",
			"act(G.mul(G.inv(g), (εr:C. r ∈ coset_map(G.mul, H, g))), x) = x",
			By(inH, invariant))
		product := a.Have(
			"g times the offset is the representative",
			"G.mul(g, G.mul(G.inv(g), (εr:C. r ∈ coset_map(G.mul, H, g)))) = "+
				"(εr:C. r ∈ coset_map(G.mul, H, g))",
			By(groupOn, inG, repIn, group.MulInvCancelLeftOn.At(G, g, rep)))
		a.Show(
			"the chosen representative and g have the same effect",
			Simp(Fwd(CosetActionDef)),
			By(action, inG, inX, offsetIn, fixed, product, group_action.ActMul.At(G, X, act, g, offset, x)))
	}),
})}

// quotientInvariantsAction — The action on points fixed by a normal
// subgroup factors through the quotient group.
var quotientInvariantsAction = quotientInvariantsActionThm{family.Add(registry.ProofEntry{
	Name: "quotientInvariantsAction",
	Key:  "prop_fe2c4c6a77087e59",
	Build: family.Theorem(Statement{
		Binders: "∀G:group_ops(C). ∀X:set(B). ∀act:(C → B → B). ∀H:set(C).",
		Hypotheses: []string{
			"group_action(G, X, act)",
			"normal_subgroup(G, H)",
		},
		Conclusion: "group_action(quotient_group(G, H), «fixedPoints», coset_action(act))",
		Abbrev: Abbrev{
			{Name: "fixedPoints", Text: "group_invariants(restrict_group(G, H), X, act)"},
		},
	}, func(
		a *Argument,
		G *Expr[GroupOps[C]],
		X *Expr[Set[B]],
		act *Arrow2[C, B, B],
		H *Expr[Set[C]],
		given Fact,
	) {
		parts := a.Conjuncts(
			given,
			"G acts on X",
			"H is normal")
		action, normal := parts[0], parts[1]
		groupOn := a.Have(
			"G is a group",
			"group_on(G)",
			By(group_action.ActingGroup.Read(action)))
		subgroup := a.Have(
			"H is a subgroup",
			"subgroup(G, H)",
			By(group.NormalSubgroupSubgroup.Read(normal)))
		Q := a.TermAs[GroupOps[Set[C]]]("quotient_group(G, H)")
		pi := a.TermAs[Fun[C, Set[C]]]("coset_map(G.mul, H)")
		projection := a.Have(
			"the coset map is an onto group homomorphism",
			"group_homomorphism(G, quotient_group(G, H), coset_map(G.mul, H)) ∧ "+
				"image(coset_map(G.mul, H), G.carrier) = quotient_group(G, H).carrier",
			By(groupOn, normal, quotient_group.QuotientProjectionOn.At(G, H)))
		onto := a.Conjuncts(
			projection,
			"the projection is a homomorphism",
			"the projection is onto")
		stable := a.Have(
			"each ambient group element keeps the fixed points invariant",
			"∀g:C. ∀x:B. g ∈ G.carrier ∧ x ∈ «fixedPoints» ⇒ act(g, x) ∈ «fixedPoints»",
			By(action, normal, normalInvariantStable))
		evaluation := a.Have(
			"evaluate the action using a representative",
			Statement{
				Binders:    "∀g:C. ∀x:B.",
				Hypotheses: []string{"g ∈ G.carrier", "x ∈ «fixedPoints»"},
				Conclusion: "coset_action(act, coset_map(G.mul, H)(g), x) = act(g, x)",
			},
			Derive(func(b *Argument) {
				g := b.FixAs[C]("g")
				x := b.FixAs[B]("x")
				member := b.Assume()
				b.Show(
					"apply the representative identity",
					By(action, subgroup, member, At(CosetActionOnRepresentative, G, X, act, H, g, x)))
			}))
		a.Show(
			"the quotient action satisfies the group action laws",
			group_action.GroupAction.Intro(
				Case(
					"the quotient is a group",
					By(groupOn, normal, quotient_group.QuotientGroupOn.At(G, H))),
				Case(
					"each coset preserves the fixed points",
					Derive(func(b *Argument) {
						b.FixAs[Set[C]]("D")
						x := b.FixAs[B]("x")
						member := b.Assume()
						g, rep := b.ObtainAs[C](
							"choose a representative of D",
							"∃g:C. g ∈ G.carrier ∧ coset_map(G.mul, H)(g) = D",
							BySets(onto[1], member))
						b.Show(
							"the representative keeps the fixed points invariant",
							By(member, rep, stable.At(g, x), evaluation.At(g, x)))
					})),
				Case(
					"the identity coset acts trivially",
					Derive(func(b *Argument) {
						x := b.FixAs[B]("x")
						member := b.Assume()
						inX := b.Have(
							"a fixed point belongs to X",
							"x ∈ X",
							BySets(member, GroupInvariantsDef))
						one := b.TermAs[C]("G.one")
						b.Show(
							"represent the identity coset by the identity of G",
							By(
								member,
								inX,
								group.OneIn.Read(groupOn),
								group_homomorphism.MapOne.Read(onto[0]),
								evaluation.At(one, x),
								action,
								group_action.ActOne.At(G, X, act, x)))
					})),
				Case(
					"the action of a product is the composite of the actions",
					Derive(func(b *Argument) {
						b.FixAs[Set[C]]("D")
						b.FixAs[Set[C]]("E")
						x := b.FixAs[B]("x")
						member := b.Assume()
						g, gRep := b.ObtainAs[C](
							"choose a representative of D",
							"∃g:C. g ∈ G.carrier ∧ coset_map(G.mul, H)(g) = D",
							BySets(onto[1], member))
						h, hRep := b.ObtainAs[C](
							"choose a representative of E",
							"∃h:C. h ∈ G.carrier ∧ coset_map(G.mul, H)(h) = E",
							BySets(onto[1], member))
						gh := b.TermAs[C]("G.mul(g, h)")
						hx := b.TermAs[B]("act(h, x)")
						inX := b.Have(
							"a fixed point belongs to X",
							"x ∈ X",
							BySets(member, GroupInvariantsDef))
						product := b.Have(
							"represent the product by g times h",
							"G.mul(g, h) ∈ G.carrier ∧ coset_map(G.mul, H)(G.mul(g, h)) = quotient_group(G, H).mul(D, E)",
							By(
								groupOn,
								gRep,
								hRep,
								group.MulIn.At(G, g, h),
								onto[0],
								group_homomorphism.MapMul.At(G, Q, pi, g, h)))
						kept := b.Have(
							"h acting on x stays fixed",
							"act(h, x) ∈ «fixedPoints»",
							By(member, hRep, stable.At(h, x)))
						b.Show(
							"evaluate using the three representatives",
							By(
								member,
								inX,
								gRep,
								hRep,
								product,
								kept,
								evaluation.At(g, hx),
								evaluation.At(h, x),
								evaluation.At(gh, x),
								action,
								group_action.ActMul.At(G, X, act, g, h, x)))
					})),
			))
	}),
})}

// QuotientInvariantsModule — The invariants of a normal subgroup
// form a module of the quotient group.
var QuotientInvariantsModule = quotientInvariantsModuleThm{family.Add(registry.ProofEntry{
	Name: "QuotientInvariantsModule",
	Key:  "prop_6645557e5f8c6f4a",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). ∀G:group_ops(C). ∀M:module_ops(A, B). ∀act:(C → B → B). ∀H:set(C).",
		Hypotheses: []string{
			"group_module(R, G, M, act)",
			"normal_subgroup(G, H)",
		},
		Conclusion: "group_module(R, quotient_group(G, H), «fixedModule», coset_action(act))",
		Abbrev: Abbrev{
			{Name: "fixedVectors", Text: "group_invariants(restrict_group(G, H), M.carrier, act)"},
			{Name: "fixedModule", Text: "restrict_module(M, «fixedVectors»)"},
		},
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		G *Expr[GroupOps[C]],
		M *Expr[ModuleOps[A, B]],
		act *Arrow2[C, B, B],
		H *Expr[Set[C]],
		given Fact,
	) {
		facts := a.Conjuncts(
			given,
			"G acts linearly on M",
			"H is normal")
		moduleOn := GroupModuleModule.Read(facts[0])
		action := GroupModuleAction.Read(facts[0])
		groupOn := a.Have(
			"G is a group",
			"group_on(G)",
			By(group_action.ActingGroup.Read(action)))
		subgroup := a.Have(
			"H is a subgroup",
			"subgroup(G, H)",
			By(group.NormalSubgroupSubgroup.Read(facts[1])))
		hGroup := a.TermAs[GroupOps[C]]("restrict_group(G, H)")
		hAction := a.Have(
			"H acts on M",
			"group_module(R, restrict_group(G, H), M, act)",
			By(facts[0], subgroup, At(GroupModuleRestrict, R, G, M, act, H)))
		fixed := a.Have(
			"the H-invariant vectors form a submodule",
			"submodule(R, M, «fixedVectors»)",
			By(hAction, At(GroupInvariantsSubmodule, R, hGroup, M, act)))
		S := a.TermAs[Set[B]]("«fixedVectors»")
		X := a.TermAs[Set[B]]("M.carrier")
		N := a.TermAs[ModuleOps[A, B]]("«fixedModule»")
		projection := a.Have(
			"the coset map is onto",
			"image(coset_map(G.mul, H), G.carrier) = quotient_group(G, H).carrier",
			By(groupOn, facts[1], quotient_group.QuotientProjectionOn.At(G, H)))
		stable := a.Have(
			"each ambient group element keeps the fixed vectors invariant",
			"∀g:C. ∀x:B. g ∈ G.carrier ∧ x ∈ «fixedVectors» ⇒ act(g, x) ∈ «fixedVectors»",
			By(action, facts[1], normalInvariantStable))
		linear := Read(GroupModuleLinear, facts[0])
		a.Show(
			"the quotient group acts linearly on the fixed module",
			GroupModuleDef.Intro(
				Case(
					"the fixed vectors are a module",
					By(moduleOn, fixed, submodule.SubmoduleModuleOn)),
				Case(
					"the quotient acts on the fixed vectors",
					By(action, facts[1], At(quotientInvariantsAction, G, X, act, H))),
				Case(
					"each quotient action is linear on the fixed submodule",
					Derive(func(b *Argument) {
						b.FixAs[Set[C]]("D")
						member := b.Assume()
						g, chosen := b.ObtainAs[C](
							"choose a representative of the acting coset",
							"∃g:C. g ∈ G.carrier ∧ coset_map(G.mul, H)(g) = D",
							BySets(projection, member))
						f := b.TermAs[Fun[B, B]]("act(g)")
						acts := b.TermAs[Fun[B, B]]("coset_action(act, D)")
						endomorphism := b.Have(
							"the representative acts linearly on the fixed module",
							"module_homomorphism(R, «fixedModule», «fixedModule», act(g))",
							By(chosen, fixed, linear.At(g), stable.At(g), module_homomorphism.HomRestrict.At(R, M, M, f, S, S)))
						agrees := b.Have(
							"the coset action agrees on the fixed carrier",
							"∀x:B. x ∈ «fixedModule».carrier ⇒ coset_action(act, D, x) = act(g, x)",
							Simp(Fwd(module_record.RestrictModuleDef)),
							Derive(func(c *Argument) {
								x := c.FixAs[B]("x")
								invariant := c.Assume()
								c.Show(
									"use the representative identity",
									By(action, subgroup, chosen, invariant, At(CosetActionOnRepresentative, G, X, act, H, g, x)))
							}))
						b.Show(
							"the coset action is therefore linear",
							By(endomorphism, agrees, module_homomorphism.HomCongruence.At(R, N, N, f, acts)))
					})),
			))
	}),
})}

// EquivariantQuotientFixedMap — a homomorphism of modules of G is one of
// modules of G/H between the invariants of the normal subgroup H: it keeps
// the invariants, and a coset acts on both sides through a representative.
var EquivariantQuotientFixedMap = equivariantQuotientFixedMapThm{family.Add(registry.ProofEntry{
	Name: "EquivariantQuotientFixedMap",
	Key:  "prop_99e73a71d6e28086",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). " +
			"∀G:group_ops(C). " +
			"∀M:module_ops(A, B). " +
			"∀act:(C → B → B). " +
			"∀N:module_ops(A, D). " +
			"∀β:(C → D → D). " +
			"∀H:set(C). " +
			"∀f:(B → D).",
		Hypotheses: []string{
			"group_module_homomorphism(R, G, M, act, N, β, f)",
			"normal_subgroup(G, H)",
		},
		Conclusion: "group_module_homomorphism(R, " +
			"    quotient_group(G, H), " +
			"    «sourceFixed», " +
			"    coset_action(act), " +
			"    «targetFixed», " +
			"    coset_action(β), " +
			"    f)",
		Abbrev: Abbrev{
			{Name: "sourceInvariants", Text: "group_invariants(restrict_group(G, H), M.carrier, act)"},
			{Name: "targetInvariants", Text: "group_invariants(restrict_group(G, H), N.carrier, β)"},
			{Name: "sourceFixed", Text: "restrict_module(M, «sourceInvariants»)"},
			{Name: "targetFixed", Text: "restrict_module(N, «targetInvariants»)"},
		},
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		G *Expr[GroupOps[C]],
		M *Expr[ModuleOps[A, B]],
		act *Arrow2[C, B, B],
		N *Expr[ModuleOps[A, D]],
		β *Arrow2[C, D, D],
		H *Expr[Set[C]],
		f *Arrow[B, D],
		equivariant, normal Fact,
	) {
		source, target := GroupModuleHomSource.Read(equivariant), GroupModuleHomTarget.Read(equivariant)
		linear := GroupModuleHomLinear.Read(equivariant)
		commute := Read(GroupModuleHomEquivariant, equivariant)
		sub := a.Have(
			"H is a subgroup",
			"subgroup(G, H)",
			By(group.NormalSubgroupSubgroup.Read(normal)))
		subSource := a.Have(
			"H acts on M",
			"group_module(R, restrict_group(G, H), M, act)",
			By(source, sub, GroupModuleRestrict.At(R, G, M, act, H)))
		subTarget := a.Have(
			"and on N",
			"group_module(R, restrict_group(G, H), N, β)",
			By(target, sub, GroupModuleRestrict.At(R, G, N, β, H)))
		groupOn := group_action.ActingGroup.Read(GroupModuleAction.Read(source))
		keeps := a.Have(
			"f keeps the invariants of H",
			"∀x:B. x ∈ «sourceInvariants» ⇒ f(x) ∈ «targetInvariants»",
			Derive(func(b *Argument) {
				x := b.FixAs[B]("x")
				fixed := b.Conjuncts(
					b.Simplified(b.Assume(), Fwd(GroupInvariantsMembership), Fwd(group.RestrictGroupDef)),
					"x lies in M",
					"H fixes x")
				b.Do(Simp(Fwd(GroupInvariantsMembership), Fwd(group.RestrictGroupDef)))
				b.Do(SplitConj(
					Case(
						"f(x) lies in N",
						By(fixed[0], Read(module_homomorphism.HomIn, linear).At(x))),
					Case(
						"H fixes f(x)",
						Derive(func(c *Argument) {
							g := c.FixAs[C]("g")
							member := c.Assume()
							inG := c.Have(
								"g lies in G",
								"g ∈ G.carrier",
								BySets(member, group.SubgroupSubset.Read(sub)))
							c.Show(
								"g moves f(x) as it moves x",
								By(Normalized, member, inG, fixed[0], fixed[1].At(g), commute.At(g, x)))
						})),
				))
			}))
		restricted := a.Have(
			"f is linear between the invariants",
			"module_homomorphism(R, «sourceFixed», «targetFixed», f)",
			By(
				linear,
				keeps,
				GroupInvariantsSubmodule.Read(subSource),
				GroupInvariantsSubmodule.Read(subTarget),
				module_homomorphism.HomRestrict.At(R, M, N, f,
					a.TermAs[Set[B]]("«sourceInvariants»"), a.TermAs[Set[D]]("«targetInvariants»"))))
		projection := a.Conjuncts(
			GroupPremises(normal, quotient_group.QuotientProjectionOn.Read(groupOn).At(H)),
			"the projection is a homomorphism",
			"onto G/H")
		cosets := a.Have(
			"f commutes with the action of each coset",
			Statement{
				Binders: "∀y:set(C). ∀x:B.",
				Hypotheses: []string{
					"y ∈ quotient_group(G, H).carrier",
					"x ∈ «sourceFixed».carrier",
				},
				Conclusion: "f(coset_action(act, y, x)) = coset_action(β, y, f(x))",
			},
			Derive(func(b *Argument) {
				b.FixAs[Set[C]]("y")
				x := b.FixAs[B]("x")
				members := b.Simplified(b.Assume(), Fwd(module_record.RestrictModuleFields))
				g, pre := b.ObtainAs[C](
					"y is the coset of some g",
					"∃g:C. y = coset_map(G.mul, H)(g) ∧ g ∈ G.carrier",
					BySets(members, projection[1]))
				fx := b.TermAs[D]("f(x)")
				b.Show(
					"both cosets act through the representative g",
					By(
						members,
						pre,
						keeps.At(x),
						commute,
						CosetActionOnRepresentative.At(G, b.TermAs[Set[B]]("M.carrier"), act, H, g, x),
						CosetActionOnRepresentative.At(G, b.TermAs[Set[D]]("N.carrier"), β, H, g, fx),
						GroupModuleAction.Read(source),
						GroupModuleAction.Read(target),
						sub,
						GroupInvariantsMembership))
			}))
		sourceQuotient := a.Have(
			"G/H acts on the invariants in M",
			"group_module(R, quotient_group(G, H), «sourceFixed», coset_action(act))",
			By(source, normal, QuotientInvariantsModule.At(R, G, M, act, H)))
		targetQuotient := a.Have(
			"and on those in N",
			"group_module(R, quotient_group(G, H), «targetFixed», coset_action(β))",
			By(target, normal, QuotientInvariantsModule.At(R, G, N, β, H)))
		a.Show(
			"a linear map of the invariants commuting with the cosets",
			GroupModuleHomomorphismDef.Intro(By(sourceQuotient, targetQuotient, restricted, cosets)))
	}),
})}
