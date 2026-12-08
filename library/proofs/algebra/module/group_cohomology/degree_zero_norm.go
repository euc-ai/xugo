// degree_zero_norm.go — norms in degree zero. Corestriction after
// restriction: the norm over a transversal of a subgroup H of finite index
// carries a point fixed by H to a point fixed by G, and on a point whose
// image is fixed by G it multiplies that image by the index. Read on
// 0-cocycles, a cocycle whose restriction to H lifts lifts after
// multiplying by the index. The norm over the whole of a finite group is
// linear.

package group_cohomology

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group_action"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/quotient_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/cochain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/group_module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// cosetNormLift — for an equivariant map f : M → N and a point x of M fixed
// by a subgroup H of finite index whose image is fixed by G, the norm
// y = Σ_D r(D)·x over a left transversal r of H is fixed by G, and
// f(y) = [G:H]·f(x).
var cosetNormLift = cosetNormLiftThm{family.Add(registry.ProofEntry{
	Name: "cosetNormLift",
	Key:  "prop_b0009aab662a4b35",
	Build: family.Sections(Statement{
		Binders: "∀R:ring_ops(A). " +
			"∀G:group_ops(C). " +
			"∀M:module_ops(A, B). " +
			"∀act:(C → B → B). " +
			"∀N:module_ops(A, D). " +
			"∀β:(C → D → D). " +
			"∀f:(B → D). " +
			"∀H:set(C). " +
			"∀x:B.",
		Hypotheses: []string{
			"group_module_homomorphism(R, G, M, act, N, β, f)",
			"subgroup(G, H)",
			"finite(left_cosets(G.mul, G.carrier, H))",
			"x ∈ M.carrier",
			"∀h:C. h ∈ H ⇒ act(h, x) = x",
			"∀g:C. g ∈ G.carrier ⇒ β(g, f(x)) = f(x)",
		},
		Conclusion: "∃y:B. " +
			"    y ∈ M.carrier ∧ " +
			"    (∀g:C. g ∈ G.carrier ⇒ act(g, y) = y) ∧ " +
			"    f(y) = monoid_pow(N.add, N.zero, f(x), card(left_cosets(G.mul, G.carrier, H)))",
		Abbrev: Abbrev{
			{Name: "norm", Text: "module_sum(M.add, " +
				"    M.zero, " +
				"    left_cosets(G.mul, G.carrier, H), " +
				"    λD:set(C). act(r(D), x))"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		translates := ctx.Lemma(Statement{
			Binders: "∀G:group_ops(C). " +
				"∀H:set(C). " +
				"∀X:set(B). " +
				"∀act:(C → B → B). " +
				"∀r:(set(C) → C). " +
				"∀x:B. " +
				"∀g:C. " +
				"∀D:set(C).",
			Hypotheses: []string{
				"subgroup(G, H)",
				"group_action(G, X, act)",
				"left_transversal(G, H, r)",
				"x ∈ X",
				"∀h:C. h ∈ H ⇒ act(h, x) = x",
				"g ∈ G.carrier",
				"D ∈ left_cosets(G.mul, G.carrier, H)",
			},
			Conclusion: "act(g, act(r(D), x)) = act(r(left_coset(G.mul, g, D)), x)",
		}, func(
			a *Argument,
			G *Expr[GroupOps[C]],
			H *Expr[Set[C]],
			X *Expr[Set[B]],
			act *Arrow2[C, B, B],
			r *Arrow[Set[C], C],
			x *Expr[B],
			g *Expr[C],
			D *Expr[Set[C]],
			subgroup, action, transversal, xIn, fixed, gIn, DIn Fact,
		) {
			groupOn := group_action.ActingGroup.Read(action)
			represents := a.Have(
				"r(D) is a point of G whose coset is D",
				"r(D) ∈ G.carrier ∧ D = left_coset(G.mul, r(D), H)",
				By(DIn, a.Unfolded(transversal, quotient_group.LeftTransversalDef).At(D)))
			representative := a.TermAs[C]("r(D)")
			product := a.Have(
				"g·r(D) lies in G",
				"G.mul(g, r(D)) ∈ G.carrier",
				By(gIn, represents, At(group.MulIn.Read(groupOn), g, representative)))
			subset := a.Have(
				"H lies in G",
				"H ⊆ G.carrier",
				By(subgroup, group.SubgroupSubset))
			translated := a.Have(
				"gD is the coset of g·r(D)",
				"left_coset(G.mul, g, D) = left_coset(G.mul, G.mul(g, r(D)), H)",
				By(gIn, represents, subset, At(group.TranslateCoset.Read(groupOn), g, representative, H)))
			coordinates := a.Have(
				"g·r(D) is r(gD) times a point of H",
				"r(left_coset(G.mul, g, D)) ∈ G.carrier ∧ "+
					"G.mul(G.inv(r(left_coset(G.mul, g, D))), G.mul(g, r(D))) ∈ H ∧ "+
					"G.mul(r(left_coset(G.mul, g, D)), G.mul(G.inv(r(left_coset(G.mul, g, D))), G.mul(g, r(D)))) = "+
					"G.mul(g, r(D))",
				By(
					subgroup,
					transversal,
					product,
					translated,
					At(quotient_group.LeftTransversalCoordinates.Read(groupOn), H, r, a.TermAs[C]("G.mul(g, r(D))"))))
			coordinate := a.Have(
				"the point of H lies in G",
				"G.mul(G.inv(r(left_coset(G.mul, g, D))), G.mul(g, r(D))) ∈ G.carrier",
				BySets(subset, coordinates))
			a.Show(
				"acting by g·r(D) is acting by r(gD) after a point of H, which fixes x",
				By(
					action,
					fixed,
					gIn,
					xIn,
					represents,
					coordinates,
					coordinate,
					At(group_action.ActMul.Read(action), g, representative, x),
					At(
						group_action.ActMul.Read(action),
						a.TermAs[C]("r(left_coset(G.mul, g, D))"),
						a.TermAs[C]("G.mul(G.inv(r(left_coset(G.mul, g, D))), G.mul(g, r(D)))"),
						x)))
		})
		summandsIn := ctx.Lemma(Statement{
			Binders: "∀G:group_ops(C). ∀H:set(C). ∀X:set(B). ∀act:(C → B → B). ∀r:(set(C) → C). ∀x:B.",
			Hypotheses: []string{
				"group_action(G, X, act)",
				"left_transversal(G, H, r)",
				"x ∈ X",
			},
			Conclusion: "∀D:set(C). D ∈ left_cosets(G.mul, G.carrier, H) ⇒ act(r(D), x) ∈ X",
		}, func(
			a *Argument,
			G *Expr[GroupOps[C]],
			H *Expr[Set[C]],
			X *Expr[Set[B]],
			act *Arrow2[C, B, B],
			r *Arrow[Set[C], C],
			x *Expr[B],
			action, transversal, xIn Fact,
		) {
			D := a.FixAs[Set[C]]("D")
			DIn := a.Assume()
			a.Show(
				"r(D) lies in G, which keeps X",
				By(
					DIn,
					xIn,
					a.Unfolded(transversal, quotient_group.LeftTransversalDef).At(D),
					At(group_action.ActIn.Read(action), a.TermAs[C]("r(D)"), x)))
		})
		normFixed := ctx.Lemma(Statement{
			Binders: "∀R:ring_ops(A). " +
				"∀G:group_ops(C). " +
				"∀M:module_ops(A, B). " +
				"∀act:(C → B → B). " +
				"∀H:set(C). " +
				"∀r:(set(C) → C). " +
				"∀x:B.",
			Hypotheses: []string{
				"group_module(R, G, M, act)",
				"subgroup(G, H)",
				"finite(left_cosets(G.mul, G.carrier, H))",
				"left_transversal(G, H, r)",
				"x ∈ M.carrier",
				"∀h:C. h ∈ H ⇒ act(h, x) = x",
			},
			Conclusion: "«norm» ∈ M.carrier ∧ (∀g:C. g ∈ G.carrier ⇒ act(g, «norm») = «norm»)",
		}, func(
			a *Argument,
			R *Expr[RingOps[A]],
			G *Expr[GroupOps[C]],
			M *Expr[ModuleOps[A, B]],
			act *Arrow2[C, B, B],
			H *Expr[Set[C]],
			r *Arrow[Set[C], C],
			x *Expr[B],
			acts, subgroup, finiteIndex, transversal, xIn, fixed Fact,
		) {
			moduleOn := group_module.GroupModuleModule.Read(acts)
			action := group_module.GroupModuleAction.Read(acts)
			groupOn := group_action.ActingGroup.Read(action)
			cosets := a.TermAs[Set[Set[C]]]("left_cosets(G.mul, G.carrier, H)")
			summand := a.TermAs[Fun[Set[C], B]]("λD:set(C). act(r(D), x)")
			summands := a.Have(
				"every term of the norm lies in M",
				"∀D:set(C). D ∈ left_cosets(G.mul, G.carrier, H) ⇒ act(r(D), x) ∈ M.carrier",
				By(action, transversal, xIn, At(summandsIn, G, H, a.TermAs[Set[B]]("M.carrier"), act, r, x)))
			cosetAction := a.Have(
				"translation acts on the cosets",
				"group_action(G, left_cosets(G.mul, G.carrier, H), λg:C. λD:set(C). left_coset(G.mul, g, D))",
				Simp(Fwd(group.LeftCosetDef)),
				By(groupOn, subgroup, group_action.CosetAction.At(G, H)))
			a.Show(
				"the norm lies in M and is fixed by G",
				SplitConj(
					Case(
						"a finite sum of points of M lies in M",
						By(finiteIndex, summands, At(module.ModuleSumIn.Read(moduleOn), cosets, summand))),
					Case(
						"translation by g permutes the cosets, and g carries each term to the term of the translate",
						Derive(func(b *Argument) {
							g := b.FixAs[C]("g")
							gIn := b.Assume()
							permutes := b.Have(
								"translation by g permutes the cosets",
								"injective_on(left_cosets(G.mul, G.carrier, H), λD:set(C). left_coset(G.mul, g, D)) ∧ "+
									"image(λD:set(C). left_coset(G.mul, g, D), left_cosets(G.mul, G.carrier, H)) = "+
									"left_cosets(G.mul, G.carrier, H)",
								By(gIn, At(group_action.ActPermutes.Read(cosetAction), g)))
							termwise := b.Have(
								"acting on the sum acts on each term",
								"act(g, «norm») = "+
									"module_sum(M.add, M.zero, left_cosets(G.mul, G.carrier, H), λD:set(C). act(g, act(r(D), x)))",
								By(
									gIn,
									finiteIndex,
									summands,
									At(group_module.GroupModuleLinear.Read(acts), g),
									module_homomorphism.HomSum.At(R, M, M, b.TermAs[Fun[B, B]]("act(g)"), cosets, summand)))
							translatedIn := b.Have(
								"the terms at the translated cosets lie in M",
								"∀D:set(C). D ∈ left_cosets(G.mul, G.carrier, H) ⇒ act(r(left_coset(G.mul, g, D)), x) ∈ M.carrier",
								Derive(func(c *Argument) {
									D := c.FixAs[Set[C]]("D")
									DIn := c.Assume()
									c.Show(
										"the translate of a coset is a coset",
										By(DIn, gIn, summands, At(group_action.ActIn.Read(cosetAction), g, D)))
								}))
							reindexed := b.Have(
								"reindexing by the permutation keeps the sum",
								"module_sum(M.add, "+
									"    M.zero, "+
									"    left_cosets(G.mul, G.carrier, H), "+
									"    λD:set(C). act(r(left_coset(G.mul, g, D)), x)) = "+
									"«norm»",
								By(
									finiteIndex,
									permutes,
									translatedIn,
									At(
										finite_sum.ModuleSumImage.Read(module.AddMonoidOn.Read(moduleOn)),
										cosets,
										b.TermAs[Fun2[Set[C], C, Bool]]("λD:set(C). left_coset(G.mul, g, D)"),
										summand)))
							b.Show(
								"each term moves to the term of the translated coset",
								By(
									termwise,
									reindexed,
									At(translates, G, H, b.TermAs[Set[B]]("M.carrier"), act, r, x, g),
									subgroup,
									action,
									transversal,
									xIn,
									fixed,
									gIn,
									finite_sum.ModuleSumCongruence.At(
										b.TermAs[Fun2[B, B, B]]("M.add"),
										b.TermAs[B]("M.zero"),
										cosets,
										b.TermAs[Fun[Set[C], B]]("λD:set(C). act(g, act(r(D), x))"),
										b.TermAs[Fun[Set[C], B]]("λD:set(C). act(r(left_coset(G.mul, g, D)), x)"))))
						})),
				))
		})
		normImage := ctx.Lemma(Statement{
			Binders: "∀R:ring_ops(A). " +
				"∀G:group_ops(C). " +
				"∀M:module_ops(A, B). " +
				"∀act:(C → B → B). " +
				"∀N:module_ops(A, D). " +
				"∀β:(C → D → D). " +
				"∀f:(B → D). " +
				"∀H:set(C). " +
				"∀r:(set(C) → C). " +
				"∀x:B.",
			Hypotheses: []string{
				"group_module_homomorphism(R, G, M, act, N, β, f)",
				"finite(left_cosets(G.mul, G.carrier, H))",
				"left_transversal(G, H, r)",
				"x ∈ M.carrier",
				"∀g:C. g ∈ G.carrier ⇒ β(g, f(x)) = f(x)",
			},
			Conclusion: "f(«norm») = monoid_pow(N.add, N.zero, f(x), card(left_cosets(G.mul, G.carrier, H)))",
		}, func(
			a *Argument,
			R *Expr[RingOps[A]],
			G *Expr[GroupOps[C]],
			M *Expr[ModuleOps[A, B]],
			act *Arrow2[C, B, B],
			N *Expr[ModuleOps[A, D]],
			β *Arrow2[C, D, D],
			f *Arrow[B, D],
			H *Expr[Set[C]],
			r *Arrow[Set[C], C],
			x *Expr[B],
			hom, finiteIndex, transversal, xIn, imageFixed Fact,
		) {
			linear := group_module.GroupModuleHomLinear.Read(hom)
			action := group_module.GroupModuleAction.Read(group_module.GroupModuleHomSource.Read(hom))
			cosets := a.TermAs[Set[Set[C]]]("left_cosets(G.mul, G.carrier, H)")
			summands := a.Have(
				"every term of the norm lies in M",
				"∀D:set(C). D ∈ left_cosets(G.mul, G.carrier, H) ⇒ act(r(D), x) ∈ M.carrier",
				By(action, transversal, xIn, At(summandsIn, G, H, a.TermAs[Set[B]]("M.carrier"), act, r, x)))
			termwise := a.Have(
				"f of the sum is the sum of the images",
				"f(«norm») = "+
					"module_sum(N.add, N.zero, left_cosets(G.mul, G.carrier, H), λD:set(C). f(act(r(D), x)))",
				By(
					linear,
					finiteIndex,
					summands,
					module_homomorphism.HomSum.At(
						R, M, N, f, cosets, a.TermAs[Fun[Set[C], B]]("λD:set(C). act(r(D), x)"))))
			constant := a.Have(
				"each image is f(x): f commutes with the action, and G fixes f(x)",
				"∀D:set(C). D ∈ left_cosets(G.mul, G.carrier, H) ⇒ f(act(r(D), x)) = f(x)",
				Derive(func(b *Argument) {
					D := b.FixAs[Set[C]]("D")
					DIn := b.Assume()
					representative := b.TermAs[C]("r(D)")
					b.Show(
						"f(r(D)·x) = r(D)·f(x) = f(x)",
						By(
							DIn,
							xIn,
							b.Unfolded(transversal, quotient_group.LeftTransversalDef).At(D),
							imageFixed.At(representative),
							At(group_module.GroupModuleHomEquivariant.Read(hom), representative, x)))
				}))
			image := a.Have(
				"f(x) lies in N",
				"f(x) ∈ N.carrier",
				By(xIn, At(module_homomorphism.HomIn.Read(linear), x)))
			a.Show(
				"a finite sum of copies of f(x) is a multiple of f(x)",
				By(
					termwise,
					finiteIndex,
					image,
					finite_sum.ModuleSumCongruence.At(
						a.TermAs[Fun2[D, D, D]]("N.add"),
						a.TermAs[D]("N.zero"),
						cosets,
						a.TermAs[Fun[Set[C], D]]("λD:set(C). f(act(r(D), x))"),
						a.TermAs[Fun[Set[C], D]]("λD:set(C). f(x)")),
					constant,
					At(
						finite_sum.ModuleSumConstant.Read(
							module.AddMonoidOn.Read(module_homomorphism.HomTarget.Read(linear))),
						cosets,
						a.TermAs[D]("f(x)"))))
		})
		return ctx.Theorem(headline, func(
			a *Argument,
			R *Expr[RingOps[A]],
			G *Expr[GroupOps[C]],
			M *Expr[ModuleOps[A, B]],
			act *Arrow2[C, B, B],
			N *Expr[ModuleOps[A, D]],
			β *Arrow2[C, D, D],
			f *Arrow[B, D],
			H *Expr[Set[C]],
			x *Expr[B],
			hom, subgroup, finiteIndex, xIn, fixed, imageFixed Fact,
		) {
			acts := group_module.GroupModuleHomSource.Read(hom)
			groupOn := group_action.ActingGroup.Read(group_module.GroupModuleAction.Read(acts))
			subset := a.Have(
				"H lies in G",
				"H ⊆ G.carrier",
				By(subgroup, group.SubgroupSubset))
			r, transversal := a.ObtainAs[Fun[Set[C], C]](
				"choose a representative in every left coset of H",
				"∃r:(set(C) → C). left_transversal(G, H, r)",
				By(subset, At(quotient_group.LeftTransversalExists.Read(groupOn), H)))
			a.Take(a.TermAs[B]("«norm»"))
			a.Show(
				"the norm is fixed by G and f carries it to the index times f(x)",
				By(
					acts,
					subgroup,
					finiteIndex,
					transversal,
					xIn,
					fixed,
					hom,
					imageFixed,
					At(normFixed, R, G, M, act, H, r, x),
					At(normImage, R, G, M, act, N, β, f, H, r, x)))
		})
	}),
})}

// zeroDegreeNormLift — the transfer in degree zero: for an equivariant map
// f : M → N and a 0-cocycle w of G in N whose restriction to H is f of a
// 0-cocycle u of H in M, the index [G:H] times w is f of a 0-cocycle of G
// in M. Evaluation at the empty tuple identifies 0-cocycles with
// invariants, where the norm over a transversal does the lifting.
var zeroDegreeNormLift = zeroDegreeNormLiftThm{family.Add(registry.ProofEntry{
	Name: "zeroDegreeNormLift",
	Key:  "prop_3701c65d2b6c1f64",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). " +
			"∀G:group_ops(C). " +
			"∀M:module_ops(A, B). " +
			"∀act:(C → B → B). " +
			"∀N:module_ops(A, D). " +
			"∀β:(C → D → D). " +
			"∀f:(B → D). " +
			"∀H:set(C). " +
			"∀w:((num → C) → D). " +
			"∀u:((num → C) → B).",
		Hypotheses: []string{
			"group_module_homomorphism(R, G, M, act, N, β, f)",
			"subgroup(G, H)",
			"finite(left_cosets(G.mul, G.carrier, H))",
			"w ∈ cocycles(«targetCochains», 0)",
			"u ∈ cocycles(«subgroupCochains», 0)",
			"(λt:(num → C). f(u(t))) = «restriction»(N, 0, w)",
		},
		Conclusion: "∃y:((num → C) → B). " +
			"    y ∈ cocycles(«sourceCochains», 0) ∧ " +
			"    (λt:(num → C). f(y(t))) = monoid_pow(«targetCochains».add, «targetCochains».zero, w, «index»)",
		Abbrev: Abbrev{
			{Name: "sourceCochains", Text: "group_cochain_complex(R, G, M, act)"},
			{Name: "targetCochains", Text: "group_cochain_complex(R, G, N, β)"},
			{Name: "subgroupCochains", Text: "group_cochain_complex(R, restrict_group(G, H), M, act)"},
			{Name: "restriction", Text: "λN:module_ops(A, B). λk:num. " +
				"    group_cochain_pullback(restrict_group(G, H), N, λx:C. x, k)"},
			{Name: "index", Text: "card(left_cosets(G.mul, G.carrier, H))"},
			{Name: "emptyTuple", Text: "λj:num. G.one"},
			{Name: "evaluation", Text: "λc:((num → C) → D). c(«emptyTuple»)"},
		},
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		G *Expr[GroupOps[C]],
		M *Expr[ModuleOps[A, B]],
		act *Arrow2[C, B, B],
		N *Expr[ModuleOps[A, D]],
		β *Arrow2[C, D, D],
		f *Arrow[B, D],
		H *Expr[Set[C]],
		w *Arrow[Fun[Nat, C], D],
		u *Arrow[Fun[Nat, C], B],
		hom, subgroup, finiteIndex, wCocycle, uCocycle, lifts Fact,
	) {
		sourceModule := group_module.GroupModuleHomSource.Read(hom)
		targetModule := group_module.GroupModuleHomTarget.Read(hom)
		subgroupModule := a.Have(
			"H acts on M",
			"group_module(R, restrict_group(G, H), M, act)",
			By(sourceModule, subgroup, group_module.GroupModuleRestrict.At(R, G, M, act, H)))
		restricted := a.TermAs[GroupOps[C]]("restrict_group(G, H)")
		zeroSource := a.Unfolded(
			GroupPremises(sourceModule, GroupCohomologyZero.At(R, G, M, act)),
			module_homomorphism.ModuleIsomorphismDef)
		zeroSubgroup := a.Unfolded(
			GroupPremises(subgroupModule, GroupCohomologyZero.At(R, restricted, M, act)),
			module_homomorphism.ModuleIsomorphismDef)
		target := a.Conjuncts(
			a.Unfolded(
				GroupPremises(targetModule, GroupCohomologyZero.At(R, G, N, β)),
				module_homomorphism.ModuleIsomorphismDef),
			"evaluation is linear on the 0-cocycles of N",
			"a 0-cocycle of N is determined by its value",
			"the values of the 0-cocycles of N are the points G fixes")
		emptyTuple := a.TermAs[Fun[Nat, C]]("«emptyTuple»")
		onEmpty := a.Have(
			"the empty tuple is the 0-tuple of H",
			"(λj:num. G.one) ∈ group_tuples(restrict_group(G, H), 0)",
			By(GroupTuplesZero.At(restricted), group.RestrictGroupDef.At(G, H), set_basic.InSing))
		values := a.Have(
			"f(u) and w agree at the empty tuple",
			"f(u(«emptyTuple»)) = w(«emptyTuple»)",
			By(
				lifts,
				onEmpty,
				GroupCochainPullbackDef.At(
					restricted, N, a.TermAs[Fun[C, C]]("λx:C. x"), a.TermAs[Nat]("0"), w, emptyTuple)))
		uFixed := a.Have(
			"the value of u is a point of M fixed by H",
			"u(«emptyTuple») ∈ M.carrier ∧ (∀h:C. h ∈ H ⇒ act(h, u(«emptyTuple»)) = u(«emptyTuple»))",
			BySets(uCocycle, zeroSubgroup, group_module.GroupInvariantsDef, group.RestrictGroupDef))
		wFixed := a.Have(
			"the value of w is fixed by G",
			"∀g:C. g ∈ G.carrier ⇒ β(g, f(u(«emptyTuple»))) = f(u(«emptyTuple»))",
			BySets(wCocycle, values, target[2], group_module.GroupInvariantsDef))
		_, norm := a.ObtainAs[B](
			"the norm over a transversal of H lifts the index times f(u) at the empty tuple",
			"∃z:B. "+
				"    z ∈ M.carrier ∧ "+
				"    (∀g:C. g ∈ G.carrier ⇒ act(g, z) = z) ∧ "+
				"    f(z) = monoid_pow(N.add, N.zero, f(u(«emptyTuple»)), «index»)",
			By(
				hom,
				subgroup,
				finiteIndex,
				uFixed,
				wFixed,
				cosetNormLift.At(R, G, M, act, N, β, f, H, a.TermAs[B]("u(«emptyTuple»)"))))
		y, lifted := a.ObtainAs[Fun[Fun[Nat, C], B]](
			"a point of M fixed by G is the value of a 0-cocycle of G",
			"∃y:((num → C) → B). y ∈ cocycles(«sourceCochains», 0) ∧ y(«emptyTuple») = z",
			BySets(norm, zeroSource, group_module.GroupInvariantsDef))
		yParts := a.Conjuncts(
			lifted,
			"y is a 0-cocycle of G",
			"y takes the value z")
		sourceComplex := a.Have(
			"the cochains of G in M form a complex",
			"cochain_complex(R, «sourceCochains»)",
			By(sourceModule, GroupCochainComplex.At(R, G, M, act)))
		targetComplex := a.Have(
			"the cochains of G in N form a complex",
			"cochain_complex(R, «targetCochains»)",
			By(targetModule, GroupCochainComplex.At(R, G, N, β)))
		fy := a.Have(
			"f∘y is a 0-cocycle of N",
			"(λt:(num → C). f(y(t))) ∈ cocycles(«targetCochains», 0)",
			By(
				yParts[0],
				targetComplex,
				hom,
				GroupCoefficientCochainMap.At(R, G, M, act, N, β, f),
				cochain_complex.CochainMapCocycles.Read(sourceComplex).At(
					a.TermAs[ComplexOps[A, Fun[Fun[Nat, C], D]]]("«targetCochains»"),
					a.TermAs[Fun3[Nat, Fun[Fun[Nat, C], B], Fun[Nat, C], D]](
						"λn:num. λc:((num → C) → B). λt:(num → C). f(c(t))"),
					a.TermAs[Nat]("0"))))
		cocycleModule := a.TermAs[ModuleOps[A, Fun[Fun[Nat, C], D]]](
			"restrict_module(complex_module(«targetCochains», 0), cocycles(«targetCochains», 0))")
		wIn := a.Have(
			"w lies in the module of 0-cocycles of N",
			"w ∈ restrict_module(complex_module(«targetCochains», 0), cocycles(«targetCochains», 0)).carrier",
			By(
				wCocycle,
				module_record.RestrictModuleFields.At(
					a.TermAs[ModuleOps[A, Fun[Fun[Nat, C], D]]]("complex_module(«targetCochains», 0)"),
					a.TermAs[Set[Fun[Fun[Nat, C], D]]]("cocycles(«targetCochains», 0)"))))
		multiple := a.Simplified(
			GroupPremises(
				target[0],
				wIn,
				module_homomorphism.HomMultiple.At(
					R,
					cocycleModule,
					a.TermAs[ModuleOps[A, D]]("restrict_module(N, group_invariants(G, N.carrier, β))"),
					a.TermAs[Fun[Fun[Fun[Nat, C], D], D]]("«evaluation»"),
					w,
					a.TermAs[Nat]("«index»"))))
		a.Take(y)
		a.Show(
			"f∘y and the index times w are 0-cocycles of N with one value",
			By(
				Normalized,
				yParts[0],
				yParts[1],
				fy,
				multiple,
				norm,
				values,
				target[1],
				At(functions.InjectiveOnDef,
					a.TermAs[Set[Fun[Fun[Nat, C], D]]]("cocycles(«targetCochains», 0)"),
					a.TermAs[Fun[Fun[Fun[Nat, C], D], D]]("«evaluation»"))))
	}),
})}
