// Dimension shifting for inflation and restriction. A module M of G embeds
// in its coinduced module, carried into M's own type of functions on
// sequences, with the complement of M as quotient. The coinduced module has
// no cohomology for G or for a normal subgroup H, and its vectors fixed by
// H, the functions on G/H, none for G/H; on the invariants of H the row
// stays short exact when H has no first cohomology in M. Pulling cochains
// back along a map of groups commutes with applying a linear map to their
// values, and so with the connecting maps of the rows, which carry
// inflation–restriction for the quotient in degree n to M in degree n + 1.

package inflation_restriction

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group_action"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/quotient_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/chain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/cochain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/cohomology_long_exact"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/function_module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/group_cohomology"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/group_module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/registry"
)

// quotientInvariantsExact — a short exact sequence of modules of G stays
// short exact on the invariants of a normal subgroup H when H has no first
// cohomology in the first term.
var quotientInvariantsExact = quotientInvariantsExactThm{family.Add(registry.ProofEntry{
	Name: "quotientInvariantsExact",
	Key:  "prop_3f94bd497cb40383",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). " +
			"∀G:group_ops(C). " +
			"∀M:module_ops(A, B). " +
			"∀act:(C → B → B). " +
			"∀P:module_ops(A, D). " +
			"∀β:(C → D → D). " +
			"∀N:module_ops(A, E). " +
			"∀γ:(C → E → E). " +
			"∀H:set(C). " +
			"∀i:(B → D). " +
			"∀p:(D → E).",
		Hypotheses: []string{
			"group_module_homomorphism(R, G, M, act, P, β, i)",
			"group_module_homomorphism(R, G, P, β, N, γ, p)",
			"short_exact_modules(R, M, P, N, i, p)",
			"normal_subgroup(G, H)",
			"cocycles(«cochainsM», 1) = coboundaries(«cochainsM», 1)",
		},
		Conclusion: "short_exact_modules(R, «fixedM», «fixedP», «fixedN», i, p)",
		Abbrev: Abbrev{
			{Name: "invariantsM", Text: "group_invariants(restrict_group(G, H), M.carrier, act)"},
			{Name: "invariantsP", Text: "group_invariants(restrict_group(G, H), P.carrier, β)"},
			{Name: "invariantsN", Text: "group_invariants(restrict_group(G, H), N.carrier, γ)"},
			{Name: "fixedM", Text: "restrict_module(M, «invariantsM»)"},
			{Name: "fixedP", Text: "restrict_module(P, «invariantsP»)"},
			{Name: "fixedN", Text: "restrict_module(N, «invariantsN»)"},
			{Name: "cochainsM", Text: "group_cochain_complex(R, restrict_group(G, H), M, act)"},
			{Name: "cochainsP", Text: "group_cochain_complex(R, restrict_group(G, H), P, β)"},
			{Name: "cochainsN", Text: "group_cochain_complex(R, restrict_group(G, H), N, γ)"},
			{Name: "include", Text: "λn:num. λc:((num → C) → B). λt:(num → C). i(c(t))"},
			{Name: "project", Text: "λn:num. λc:((num → C) → D). λt:(num → C). p(c(t))"},
			{Name: "empty", Text: "λj:num. restrict_group(G, H).one"},
		},
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		G *Expr[GroupOps[C]],
		M *Expr[ModuleOps[A, B]],
		act *Arrow2[C, B, B],
		P *Expr[ModuleOps[A, D]],
		β *Arrow2[C, D, D],
		N *Expr[ModuleOps[A, E]],
		γ *Arrow2[C, E, E],
		H *Expr[Set[C]],
		i *Arrow[B, D],
		p *Arrow[D, E],
		inclusion, projection, exact, normal, vanishes Fact,
	) {
		type CochainP = Fun[Fun[Nat, C], D]
		type CochainN = Fun[Fun[Nat, C], E]
		zero := a.TermAs[Nat]("0")
		cochainsN := a.TermAs[chain_complex.ComplexOps[A, CochainN]]("«cochainsN»")
		project := a.TermAs[Fun2[Nat, CochainP, CochainN]]("«project»")
		sub := a.Have(
			"H is a subgroup",
			"subgroup(G, H)",
			By(group.NormalSubgroupSubgroup.Read(normal)))
		inclusionK := a.Have(
			"i is a homomorphism of modules of H",
			"group_module_homomorphism(R, restrict_group(G, H), M, act, P, β, i)",
			By(inclusion, sub, group_module.GroupModuleHomRestrict.At(R, G, M, act, P, β, i, H)))
		projectionK := a.Have(
			"and so is p",
			"group_module_homomorphism(R, restrict_group(G, H), P, β, N, γ, p)",
			By(projection, sub, group_module.GroupModuleHomRestrict.At(R, G, P, β, N, γ, p, H)))
		sequence := a.Conjuncts(
			a.Unfolded(exact, module_homomorphism.ShortExactModules),
			"i is linear",
			"p is linear",
			"i is one-to-one",
			"the sequence is exact at P",
			"p is onto")
		linearI := group_module.GroupModuleHomLinear.Read(a.Have(
			"i is a homomorphism of modules of G/H between the invariants",
			"group_module_homomorphism(R, "+
				"    quotient_group(G, H), "+
				"    «fixedM», "+
				"    coset_action(act), "+
				"    «fixedP», "+
				"    coset_action(β), "+
				"    i)",
			By(inclusion, normal, group_module.EquivariantQuotientFixedMap.At(R, G, M, act, P, β, H, i))))
		linearP := group_module.GroupModuleHomLinear.Read(a.Have(
			"and so is p",
			"group_module_homomorphism(R, "+
				"    quotient_group(G, H), "+
				"    «fixedP», "+
				"    coset_action(β), "+
				"    «fixedN», "+
				"    coset_action(γ), "+
				"    p)",
			By(projection, normal, group_module.EquivariantQuotientFixedMap.At(R, G, P, β, N, γ, H, p))))
		insideM := a.Have(
			"the invariants of M lie in M",
			"«invariantsM» ⊆ M.carrier",
			BySets(group_module.GroupInvariantsMembership))
		insideP := a.Have(
			"those of P lie in P",
			"«invariantsP» ⊆ P.carrier",
			BySets(group_module.GroupInvariantsMembership))
		injective := a.Have(
			"i is one-to-one on the invariants",
			"injective_on(«fixedM».carrier, i)",
			By(sequence[2], insideM, module_record.RestrictModuleFields, functions.InjectiveOnSubset))
		sequenceAtP := a.Have(
			"exactness at P, element by element",
			"(∀s:B. s ∈ M.carrier ⇒ i(s) ∈ P.carrier ∧ p(i(s)) = N.zero) ∧ "+
				"(∀t:D. t ∈ P.carrier ∧ p(t) = N.zero ⇒ (∃s:B. s ∈ M.carrier ∧ i(s) = t))",
			By(sequence[3], module_homomorphism.ExactAtElementwise))
		injectiveM := a.Unfolded(sequence[2], functions.InjectiveOnDef)
		images := a.Have(
			"the image of an invariant is an invariant p kills",
			"∀m:B. m ∈ «invariantsM» ⇒ i(m) ∈ «invariantsP» ∧ p(i(m)) = N.zero",
			Derive(func(b *Argument) {
				m := b.FixAs[B]("m")
				member := b.Assume()
				b.Show(
					"i keeps the invariants, and p kills the image of i",
					By(
						member,
						insideM,
						set_basic.SubsetDef,
						sequenceAtP,
						Read(module_homomorphism.HomIn, linearI).At(m),
						module_record.RestrictModuleFields))
			}))
		preimages := a.Have(
			"an invariant p kills comes from an invariant",
			"∀x:D. x ∈ «invariantsP» ∧ p(x) = N.zero ⇒ (∃m:B. m ∈ «invariantsM» ∧ i(m) = x)",
			Derive(func(b *Argument) {
				b.FixAs[D]("x")
				members := b.Assume()
				m, pre := b.ObtainAs[B](
					"x = i(m) for some m in M",
					"∃m:B. m ∈ M.carrier ∧ i(m) = x",
					By(members, insideP, set_basic.SubsetDef, sequenceAtP))
				fixed := b.Have(
					"H fixes m, since i is one-to-one and H fixes i(m) = x",
					"∀h:C. h ∈ restrict_group(G, H).carrier ⇒ act(h, m) = m",
					Derive(func(c *Argument) {
						h := c.FixAs[C]("h")
						inH := c.Assume()
						hm := c.TermAs[B]("act(h, m)")
						xFixed := c.Have(
							"h fixes x",
							"β(h, x) = x",
							By(inH, members, group_module.GroupInvariantsMembership))
						moved := c.Have(
							"i(h·m) = h·i(m) = h·x = x = i(m)",
							"i(act(h, m)) = i(m)",
							By(Normalized, inH, pre, xFixed, Read(group_module.GroupModuleHomEquivariant, inclusionK).At(h, m)))
						c.Show(
							"i is one-to-one on M",
							By(
								inH,
								pre,
								moved,
								At(
									group_action.ActIn.Read(
										group_module.GroupModuleAction.Read(group_module.GroupModuleHomSource.Read(inclusionK))),
									h,
									m),
								injectiveM.At(hm, m)))
					}))
				b.Take(m)
				b.Show(
					"m is an invariant",
					By(pre, fixed, group_module.GroupInvariantsMembership))
			}))
		middle := a.Have(
			"the invariants of P killed by p are the images of the invariants of M",
			"exact_at(«fixedN».zero, «fixedM».carrier, «fixedP».carrier, i, p)",
			By(images, preimages, module_record.RestrictModuleFields, module_homomorphism.ExactAtElementwise))
		row := a.Have(
			"the cochains of H with values in the sequence form a short exact row",
			"short_exact_cochain_complexes(R, «cochainsM», «cochainsP», «cochainsN», «include», «project»)",
			By(
				inclusionK,
				projectionK,
				sequence[2],
				sequence[3],
				sequence[4],
				group_cohomology.GroupCohomologyLongExact))
		classesOnto := a.Have(
			"in degree zero every class of N comes from P, H having no first cohomology in M",
			"image(cohomology_map(«cochainsN», «project», 0), cohomology(«cochainsP», 0)) = "+
				"cohomology(«cochainsN», 0)",
			By(
				row,
				vanishes,
				a.Unfolded(
					Read(cohomology_long_exact.CohomologyProjectionOnto, row).At(zero),
					cochain_complex.CochainExactAtDef)))
		subP, subN :=
			group_module.GroupModuleHomTarget.Read(inclusionK),
			group_module.GroupModuleHomTarget.Read(projectionK)
		complexP, complexN :=
			group_cohomology.GroupCochainComplex.Read(subP), group_cohomology.GroupCochainComplex.Read(subN)
		evaluationP := a.Unfolded(
			group_cohomology.GroupCohomologyZero.Read(subP), module_homomorphism.ModuleIsomorphismDef)
		evaluationN := a.Unfolded(
			group_cohomology.GroupCohomologyZero.Read(subN), module_homomorphism.ModuleIsomorphismDef)
		onto := a.Have(
			"p carries the invariants of P onto those of N",
			"image(p, «invariantsP») = «invariantsN»",
			Simp(Fwd(set_basic.Extension)),
			Derive(func(b *Argument) {
				b.FixAs[E]("y")
				b.Iff()
				b.Forward(
					"p keeps the invariants",
					func(c *Argument, member Fact) {
						x, pre := c.ObtainAs[D](
							"y = p(x) for an invariant x",
							"∃x:D. y = p(x) ∧ x ∈ «invariantsP»",
							By(member, set_basic.InImage))
						c.Show(
							"an image of an invariant is an invariant",
							By(pre, Read(module_homomorphism.HomIn, linearP).At(x), module_record.RestrictModuleFields))
					})
				b.Backward(
					"an invariant of N lifts to one of P",
					func(c *Argument, member Fact) {
						cocycle, lift := c.ObtainAs[CochainN](
							"y is the value at the empty tuple of a zero-cocycle of H",
							"∃c:((num → C) → E). c ∈ cocycles(«cochainsN», 0) ∧ c(«empty») = y",
							By(
								member,
								evaluationN,
								module_record.RestrictModuleFields,
								chain_complex.ComplexModuleDef,
								set_basic.InImage))
						classOfC := c.TermAs[Set[CochainN]]("left_coset(«cochainsN».add, c, coboundaries(«cochainsN», 0))")
						class := c.Have(
							"its class is a class of degree zero",
							"left_coset(«cochainsN».add, c, coboundaries(«cochainsN», 0)) ∈ cohomology(«cochainsN», 0)",
							By(lift, cochain_complex.InCohomology.Read(complexN).AsFact().At(zero, classOfC)))
						s, image := c.ObtainAs[Set[CochainP]](
							"the image of a class of P",
							"∃s:set((num → C) → D). "+
								"    s ∈ cohomology(«cochainsP», 0) ∧ "+
								"    cohomology_map(«cochainsN», «project», 0, s) = "+
								"    left_coset(«cochainsN».add, c, coboundaries(«cochainsN», 0))",
							By(
								class,
								classesOnto,
								set_basic.InImage.At(
									c.TermAs[Fun[Set[CochainP], Set[CochainN]]]("cohomology_map(«cochainsN», «project», 0)"),
									c.TermAs[Set[Set[CochainP]]]("cohomology(«cochainsP», 0)"),
									classOfC)))
						u, rep := c.ObtainAs[CochainP](
							"of a zero-cocycle u",
							"∃u:((num → C) → D). "+
								"    s = left_coset(«cochainsP».add, u, coboundaries(«cochainsP», 0)) ∧ "+
								"    u ∈ cocycles(«cochainsP», 0)",
							By(image, cochain_complex.InCohomology.Read(complexP).AsFact().At(zero, s)))
						projectMap := cohomology_long_exact.ShortExactCochainProjectionMap.Read(row)
						projected := c.Have(
							"p ∘ u is a zero-cocycle with the class of p ∘ u",
							"«project»(0, u) ∈ cocycles(«cochainsN», 0) ∧ "+
								"cohomology_map(«cochainsN», «project», 0, s) = "+
								"left_coset(«cochainsN».add, «project»(0, u), coboundaries(«cochainsN», 0))",
							By(
								rep,
								projectMap,
								complexP,
								complexN,
								cochain_complex.CochainMapCocycles.Read(complexP).AsFact().At(cochainsN, project, zero),
								cochain_complex.CohomologyMapCoset.Read(complexP).AsFact().At(cochainsN, project, zero, u)))
						pu := c.TermAs[CochainN]("«project»(0, u)")
						classes := c.Conjuncts(
							cochain_complex.CohomologyClassEq.Read(complexN).AsFact().At(zero),
							"a class is zero for a coboundary",
							"a coboundary added keeps the class",
							"two classes agree for cocycles differing by a coboundary")
						difference := c.Have(
							"c and p ∘ u differ by a coboundary of degree zero",
							"«cochainsN».add(«cochainsN».neg(c), «project»(0, u)) ∈ coboundaries(«cochainsN», 0)",
							By(lift, image, projected, classes[2].At(cocycle, pu)))
						zeroBoundaries := c.Have(
							"in degree zero the only coboundary is the zero",
							"coboundaries(«cochainsN», 0) = {«cochainsN».zero}",
							Simp(Fwd(cochain_complex.CoboundariesDef)),
							Basic())
						cocycleGroup := c.Have(
							"the zero-cocycles of N form a group under the addition",
							"group_on(mk_group(«cochainsN».add, «cochainsN».zero, «cochainsN».neg, cocycles(«cochainsN», 0)))",
							By(cochain_complex.CocycleGroup.Read(complexN).AsFact().At(zero)))
						same := c.Have(
							"in degree zero a class has one cocycle, so c = p ∘ u",
							"c = «project»(0, u)",
							By(
								lift,
								projected,
								difference,
								zeroBoundaries,
								set_basic.InSing,
								Read(group.InvMulEqOneOn, cocycleGroup).At(cocycle, pu)))
						invariant := c.Have(
							"u(«empty») is an invariant of P",
							"u(«empty») ∈ «invariantsP»",
							By(
								rep,
								evaluationP,
								module_record.RestrictModuleFields,
								set_image.FunInImage.At(
									c.TermAs[Fun[CochainP, D]]("λc:((num → C) → D). c(«empty»)"),
									c.TermAs[Set[CochainP]]("cocycles(«cochainsP», 0)"),
									u)))
						c.Show(
							"y = p(u(«empty»))",
							By(
								lift,
								same,
								invariant,
								set_image.FunInImage.At(p, c.TermAs[Set[D]]("«invariantsP»"), c.TermAs[D]("u(«empty»)"))))
					})
			}))
		a.Show(
			"linear maps of the invariants, one-to-one, exact in the middle and onto",
			Simp(Fwd(module_homomorphism.ShortExactModules)),
			By(linearI, linearP, injective, middle, onto, module_record.RestrictModuleFields))
	}),
})}

// coinducedQuotientFixedAcyclic — for a normal subgroup H of G, the
// functions from G to M that H fixes, a module of G/H, have no cohomology in
// positive degree: pulling back along G → G/H makes them a retract of the
// functions on G/H, the coinduced module of G/H.
var coinducedQuotientFixedAcyclic = coinducedQuotientFixedAcyclicThm{family.Add(registry.ProofEntry{
	Name: "coinducedQuotientFixedAcyclic",
	Key:  "prop_d8de11c360fdc04a",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). ∀G:group_ops(C). ∀M:module_ops(A, B). ∀H:set(C). ∀n:num.",
		Hypotheses: []string{
			"module_on(R, M)",
			"group_on(G)",
			"normal_subgroup(G, H)",
			"0 < n",
		},
		Conclusion: "cocycles(«fixedCochains», n) = coboundaries(«fixedCochains», n)",
		Abbrev: Abbrev{
			{Name: "fixedFunctions", Text: "group_invariants(restrict_group(G, H), " +
				"    function_module(M, G.carrier).carrier, " +
				"    coinduced_action(G, M))"},
			{Name: "fixedModule", Text: "restrict_module(function_module(M, G.carrier), «fixedFunctions»)"},
			{Name: "fixedCochains", Text: "group_cochain_complex(R, " +
				"    quotient_group(G, H), " +
				"    «fixedModule», " +
				"    coset_action(coinduced_action(G, M)))"},
			{Name: "quotientFunctions", Text: "function_module(M, quotient_group(G, H).carrier)"},
			{Name: "quotientAction", Text: "coinduced_action(quotient_group(G, H), M)"},
			{Name: "pullback", Text: "λv:(set(C) → B). λx:C. COND(x ∈ G.carrier, v(left_coset(x, H)), M.zero)"},
			{Name: "descend", Text: "λu:(C → B). λD:set(C). " +
				"    COND(D ∈ quotient_group(G, H).carrier, u(r(D)), M.zero)"},
		},
	},
		func(
			a *Argument,
			R *Expr[RingOps[A]],
			G *Expr[GroupOps[C]],
			M *Expr[ModuleOps[A, B]],
			H *Expr[Set[C]],
			n *Expr[Nat],
			moduleM, groupG, normal, positive Fact,
		) {
			subgroup := a.Have(
				"H is a subgroup of G",
				"subgroup(G, H)",
				By(normal, group.NormalSubgroupSubgroup))
			inG := a.Have(
				"H lies in G",
				"H ⊆ G.carrier",
				By(subgroup, group.SubgroupSubset))
			quotient := a.Have(
				"G/H is a group",
				"group_on(quotient_group(G, H))",
				By(groupG, normal, quotient_group.QuotientGroupOn))
			cosets := a.Have(
				"the points of G/H are the left cosets of H",
				"quotient_group(G, H).carrier = left_cosets(G.carrier, H)",
				Simp(Fwd(quotient_group.QuotientGroupDef)),
				Basic())
			r, transversal := a.ObtainAs[Fun[Set[C], C]](
				"choose a representative in each coset of H",
				"∃r:(set(C) → C). left_transversal(G, H, r)",
				By(groupG, inG, quotient_group.LeftTransversalExists))
			represents := a.Have(
				"each coset of H is the coset of its representative",
				"∀D:set(C). D ∈ quotient_group(G, H).carrier ⇒ r(D) ∈ G.carrier ∧ D = left_coset(r(D), H)",
				By(cosets, transversal, quotient_group.LeftTransversalDef))

			coinduced := a.Have(
				"the functions on G form a module of G",
				"group_module(R, G, function_module(M, G.carrier), coinduced_action(G, M))",
				By(groupG, moduleM, group_cohomology.CoinducedAcyclic.At(R, G, M)))
			quotientCoinduced := a.Conjuncts(
				GroupPremises(moduleM, group_cohomology.CoinducedAcyclic.Read(quotient).At(R, M)),
				"the functions on G/H form a module of G/H",
				"without cohomology in positive degree")
			fixedModule := a.Have(
				"the functions fixed by H form a module of G/H",
				"group_module(R, quotient_group(G, H), «fixedModule», coset_action(coinduced_action(G, M)))",
				By(coinduced, normal, group_module.QuotientInvariantsModule))
			restricted := a.Have(
				"H acts on the functions on G",
				"group_module(R, restrict_group(G, H), function_module(M, G.carrier), coinduced_action(G, M))",
				By(coinduced, subgroup, group_module.GroupModuleRestrict))
			fixedSubmodule := a.Have(
				"the functions fixed by H are a submodule",
				"submodule(R, function_module(M, G.carrier), «fixedFunctions»)",
				By(restricted, group_module.GroupInvariantsSubmodule))
			identity := a.Have(
				"the identity of M is linear",
				"module_homomorphism(R, M, M, λy:B. y)",
				By(moduleM, module_homomorphism.HomIdentity.At(R, M), functions.IdentityApply))
			quotientCarrier := a.TermAs[Set[Set[C]]]("quotient_group(G, H).carrier")
			carrier := a.TermAs[Set[C]]("G.carrier")

			pullLinear := a.Have(
				"pulling back along the projection is linear",
				"module_homomorphism(R, «quotientFunctions», function_module(M, G.carrier), «pullback»)",
				By(
					moduleM,
					identity,
					function_module.PointwiseMapHom.At(
						R,
						M,
						M,
						quotientCarrier,
						carrier,
						a.TermAs[Fun[C, Set[C]]]("λx:C. left_coset(x, H)"),
						a.TermAs[Fun2[C, B, B]]("λt:C. λy:B. y"))))
			lands := a.Have(
				"a pulled back function is constant on the cosets of H",
				"∀v:(set(C) → B). v ∈ «quotientFunctions».carrier ⇒ «pullback»(v) ∈ «fixedFunctions»",
				Derive(func(b *Argument) {
					b.FixAs[Fun[Set[C], B]]("v")
					vIn := b.Assume()
					pulled := b.Have(
						"it is a function on G",
						"«pullback»(v) ∈ function_module(M, G.carrier).carrier",
						By(vIn, module_homomorphism.HomIn.Read(pullLinear)))
					constant := b.Have(
						"no point of H moves it",
						"∀h:C. h ∈ H ⇒ coinduced_action(G, M, h, «pullback»(v)) = «pullback»(v)",
						Derive(func(c *Argument) {
							h := c.FixAs[C]("h")
							hIn := c.Assume()
							c.Do(Funext())
							x := c.FixAs[C]("x")
							c.Do(Simp(Fwd(group_module.CoinducedActionDef)))
							c.Cases(c.Term("x ∈ G.carrier"))
							c.When(
								"on G, x·h lies in the coset of x",
								func(d *Argument, xIn Fact) {
									hInG := d.Have(
										"h lies in G",
										"h ∈ G.carrier",
										BySets(hIn, inG))
									moved := d.Have(
										"x·h lies in G",
										"x * h ∈ G.carrier",
										By(groupG, xIn, hInG, group.MulIn))
									same := d.Have(
										"x and x·h have one coset, x⁻¹·(x·h) = h lying in H",
										"left_coset(x, H) = left_coset(x * h, H)",
										By(
											groupG,
											subgroup,
											xIn,
											hInG,
											moved,
											hIn,
											group.InvMulCancelLeftOn.At(G, x, h),
											group.LeftCosetEqOn.At(G, x, d.TermAs[C]("x * h"), H)))
									d.Show(
										"so the pullback takes one value at both",
										By(xIn, moved, same))
								})
							c.Otherwise(
								"off G both sides vanish",
								func(d *Argument, xOut Fact) {
									d.Show(
										"both are zero",
										By(xOut))
								})
						}))
					b.Show(
						"so H fixes it",
						By(pulled, constant, group_module.GroupInvariantsMembership, group.RestrictGroupDef))
				}))
			pullIntoFixed := a.Have(
				"so pulling back is a linear map into the functions fixed by H",
				"module_homomorphism(R, «quotientFunctions», «fixedModule», «pullback»)",
				By(pullLinear, fixedSubmodule, lands, module_homomorphism.HomCorestrict))
			pullEquivariant := a.Have(
				"pulling back commutes with the actions of G/H",
				Statement{
					Binders: "∀D:set(C). ∀v:(set(C) → B).",
					Hypotheses: []string{
						"D ∈ quotient_group(G, H).carrier",
						"v ∈ «quotientFunctions».carrier",
					},
					Conclusion: "«pullback»(«quotientAction»(D, v)) = " +
						"coset_action(coinduced_action(G, M), D, «pullback»(v))",
				},
				Derive(func(b *Argument) {
					D := b.FixAs[Set[C]]("D")
					v := b.FixAs[Fun[Set[C], B]]("v")
					given := b.Conjuncts(
						b.Assume(),
						"D is a coset of H",
						"v is a function on G/H")
					rep := b.Conjuncts(
						GroupPremises(given[0], represents.At(D)),
						"r(D) lies in G",
						"D is the coset of r(D)")
					representative := b.MemberOf[on.Any](b.TermAs[C]("r(D)"), rep[0])
					projected := b.Have(
						"so the projection carries r(D) to D",
						"coset_map(G.mul, H)(r(D)) = D",
						By(rep[1], group.CosetMapDef))
					onRep := b.Have(
						"on a function fixed by H, D acts as r(D) does",
						"coset_action(coinduced_action(G, M), D, «pullback»(v)) = "+
							"coinduced_action(G, M, r(D), «pullback»(v))",
						By(
							projected,
							subgroup,
							given[1],
							lands.At(v),
							group_module.CosetActionOnRepresentative.Read(group_module.GroupModuleAction.Read(coinduced)).At(
								H,
								representative,
								b.TermAs[Fun[C, B]]("«pullback»(v)"))))
					pointwise := b.Have(
						"both read v at the coset of x·r(D)",
						"«pullback»(«quotientAction»(D, v)) = coinduced_action(G, M, r(D), «pullback»(v))",
						Funext(),
						Derive(func(c *Argument) {
							x := c.FixAs[C]("x")
							c.Do(Simp(Fwd(group_module.CoinducedActionDef)))
							c.Cases(c.Term("x ∈ G.carrier"))
							c.When(
								"on G the coset of x·r(D) is the product of the coset of x with D",
								func(d *Argument, xIn Fact) {
									moved := d.Have(
										"x·r(D) lies in G",
										"x * r(D) ∈ G.carrier",
										By(groupG, xIn, rep[0], group.MulIn))
									coset := d.Have(
										"the coset of x lies in G/H",
										"left_coset(x, H) ∈ quotient_group(G, H).carrier",
										By(groupG, inG, xIn, cosets, quotient_group.LeftCosetInLeftCosets.At(G, H, x)))
									product := d.Have(
										"multiplying cosets multiplies representatives",
										"quotient_group(G, H).mul(left_coset(x, H), D) = left_coset(x * r(D), H)",
										By(
											groupG,
											normal,
											xIn,
											rep[0],
											rep[1],
											quotient_group.QuotientGroupDef,
											quotient_group.LeftCosetMulOn.At(G, H, x, d.TermAs[C]("r(D)"))))
									d.Show(
										"both are v at that coset",
										By(xIn, moved, coset, product))
								})
							c.Otherwise(
								"off G both sides vanish",
								func(d *Argument, xOut Fact) {
									d.Show(
										"both are zero",
										By(xOut))
								})
						}))
					b.Show(
						"so pulling back commutes with D",
						By(pointwise, onRep))
				}))
			pullHom := a.Have(
				"pulling back is a homomorphism of modules of G/H",
				"group_module_homomorphism(R, "+
					"    quotient_group(G, H), "+
					"    «quotientFunctions», "+
					"    «quotientAction», "+
					"    «fixedModule», "+
					"    coset_action(coinduced_action(G, M)), "+
					"    «pullback»)",
				group_module.GroupModuleHomomorphismDef.Intro(By(
					quotientCoinduced[0],
					fixedModule,
					pullIntoFixed,
					pullEquivariant)))

			descendLinear := a.Have(
				"reading a function on G at the representatives is linear",
				"module_homomorphism(R, function_module(M, G.carrier), «quotientFunctions», «descend»)",
				By(
					moduleM,
					identity,
					function_module.PointwiseMapHom.At(
						R, M, M, carrier, quotientCarrier, r, a.TermAs[Fun2[Set[C], B, B]]("λt:set(C). λy:B. y"))))
			descendFromFixed := a.Have(
				"so is its restriction to the functions fixed by H",
				"module_homomorphism(R, «fixedModule», «quotientFunctions», «descend»)",
				By(descendLinear, fixedSubmodule, module_homomorphism.HomRestrictSource))
			section := a.Have(
				"descending a pulled back function gives it back",
				"∀v:(set(C) → B). v ∈ «quotientFunctions».carrier ⇒ «descend»(«pullback»(v)) = v",
				Derive(func(b *Argument) {
					b.FixAs[Fun[Set[C], B]]("v")
					vIn := b.Assume()
					b.Do(Funext())
					D := b.FixAs[Set[C]]("D")
					b.Cases(b.Term("D ∈ quotient_group(G, H).carrier"))
					b.When(
						"on a coset, the representative projects back to it",
						func(c *Argument, DIn Fact) {
							c.Show(
								"v is read at D",
								By(DIn, represents.At(D)))
						})
					b.Otherwise(
						"off the cosets, v vanishes",
						func(c *Argument, DOut Fact) {
							zero := c.Have(
								"v vanishes off the cosets",
								"v(D) = M.zero",
								BySets(
									DOut,
									vIn,
									function_module.FunctionModuleDef,
									module_record.ModCarrierDef,
									function_module.FunModuleDef))
							c.Show(
								"both are zero",
								By(DOut, zero))
						})
				}))
			retract := a.Have(
				"pulling back the values at the representatives gives a function fixed by H back",
				"∀u:(C → B). u ∈ «fixedModule».carrier ⇒ «pullback»(«descend»(u)) = u",
				Derive(func(b *Argument) {
					u := b.FixAs[Fun[C, B]]("u")
					uIn := b.Assume()
					fixedU := b.Have(
						"H fixes u",
						"u ∈ «fixedFunctions»",
						By(uIn, module_record.RestrictModuleFields))
					fixed := b.Conjuncts(
						b.Simplified(fixedU, Fwd(group_module.GroupInvariantsMembership), Fwd(group.RestrictGroupDef)),
						"u is a function on G",
						"which every point of H fixes")
					b.Do(Funext())
					x := b.FixAs[C]("x")
					b.Cases(b.Term("x ∈ G.carrier"))
					b.When(
						"on G, x is its representative times a point of H",
						func(c *Argument, xIn Fact) {
							coordinates := c.Conjuncts(
								GroupPremises(
									groupG, subgroup, transversal, xIn, quotient_group.LeftTransversalCoordinates.At(G, H, r, x)),
								"the representative of the coset of x lies in G",
								"it differs from x by a point of H",
								"x is the representative times that point")
							representative := c.TermAs[C]("r(left_coset(x, H))")
							h := c.TermAs[C]("G.inv(r(left_coset(x, H))) * x")
							moved := c.Have(
								"that point of H moves u nowhere, at the representative either",
								"coinduced_action(G, M, G.inv(r(left_coset(x, H))) * x, u, r(left_coset(x, H))) = "+
									"u(r(left_coset(x, H)))",
								By(coordinates[1], fixed[1].At(h)))
							same := c.Have(
								"so u takes one value at x and at its representative",
								"u(r(left_coset(x, H))) = u(x)",
								By(
									coordinates[0],
									coordinates[2],
									moved,
									group_module.CoinducedActionDef.At(G, M, h, u, representative)))
							coset := c.Have(
								"the coset of x lies in G/H",
								"left_coset(x, H) ∈ quotient_group(G, H).carrier",
								By(groupG, inG, xIn, cosets, quotient_group.LeftCosetInLeftCosets.At(G, H, x)))
							c.Show(
								"the pullback of the descent reads u at the representative",
								By(xIn, coset, same))
						})
					b.Otherwise(
						"off G, u vanishes",
						func(c *Argument, xOut Fact) {
							zero := c.Have(
								"u vanishes off G",
								"u(x) = M.zero",
								BySets(
									xOut,
									fixed[0],
									function_module.FunctionModuleDef,
									module_record.ModCarrierDef,
									function_module.FunModuleDef))
							c.Show(
								"both are zero",
								By(xOut, zero))
						})
				}))
			descendHom := a.Have(
				"so descending is a homomorphism of modules of G/H",
				"group_module_homomorphism(R, "+
					"    quotient_group(G, H), "+
					"    «fixedModule», "+
					"    coset_action(coinduced_action(G, M)), "+
					"    «quotientFunctions», "+
					"    «quotientAction», "+
					"    «descend»)",
				By(pullHom, descendFromFixed, section, retract, group_module.GroupModuleHomInverse))
			a.Show(
				"the functions fixed by H are a retract of the "+
					"functions on G/H, which have no cohomology in degree n",
				By(
					pullHom,
					descendHom,
					retract,
					quotientCoinduced[1].At(n),
					positive,
					group_cohomology.SplitCoefficientAcyclicity))
		}),
})}

// sameHostCoinducedFixedAcyclic — the coinduced module of M carried into
// M's own type by uncurrying keeps the property of the coinduced module that
// its vectors fixed by a normal subgroup H have no cohomology of G/H in
// positive degree: uncurrying and currying restrict to inverse homomorphisms
// of modules of G/H between the two modules of invariants.
var sameHostCoinducedFixedAcyclic = sameHostCoinducedFixedAcyclicThm{family.Add(registry.ProofEntry{
	Name: "sameHostCoinducedFixedAcyclic",
	Key:  "prop_c8dcf48cc8b97f06",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). ∀G:group_ops(C). ∀M:module_ops(A, (num → C) → B). ∀H:set(C). ∀n:num.",
		Hypotheses: []string{
			"module_on(R, M)",
			"group_on(G)",
			"normal_subgroup(G, H)",
			"0 < n",
		},
		Conclusion: "cocycles(«hostFixedCochains», n) = coboundaries(«hostFixedCochains», n)",
		Abbrev: Abbrev{
			{Name: "hostFixed", Text: "group_invariants(restrict_group(G, H), " +
				"    «coinducedRecord».carrier, " +
				"    «coinducedStepAction»)"},
			{Name: "hostFixedCochains", Text: "group_cochain_complex(R, " +
				"    quotient_group(G, H), " +
				"    restrict_module(«coinducedRecord», «hostFixed»), " +
				"    coset_action(«coinducedStepAction»))"},
			{Name: "fixedFunctions", Text: "group_invariants(restrict_group(G, H), " +
				"    function_module(M, G.carrier).carrier, " +
				"    coinduced_action(G, M))"},
			{Name: "fixedModule", Text: "restrict_module(function_module(M, G.carrier), «fixedFunctions»)"},
			{Name: "fixedCochains", Text: "group_cochain_complex(R, " +
				"    quotient_group(G, H), " +
				"    «fixedModule», " +
				"    coset_action(coinduced_action(G, M)))"},
		},
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		G *Expr[GroupOps[C]],
		M *Expr[ModuleOps[A, Fun[Fun[Nat, C], B]]],
		H *Expr[Set[C]],
		n *Expr[Nat],
		moduleM, groupG, normal, positive Fact,
	) {
		type W = Fun[Fun[Nat, C], B]
		type P = Fun[C, W]
		zero := a.TermAs[W]("M.zero")
		coinduced := a.Have(
			"the functions on G form a module of G",
			"group_module(R, G, function_module(M, G.carrier), coinduced_action(G, M))",
			By(groupG, moduleM, group_cohomology.CoinducedAcyclic.At(R, G, M)))
		curried := a.Have(
			"currying undoes uncurrying",
			"∀y:(C → ((num → C) → B)). «curryHeadTail»(«uncurryHeadTail»(y)) = y",
			a.ForEach(
				func(y *Expr[P]) Action { return By(At(group_cohomology.GroupTupleHeadTailCurrying, y, zero)) }))
		uncurried := a.Have(
			"and uncurrying undoes currying",
			"∀x:((num → C) → B). «uncurryHeadTail»(«curryHeadTail»(x)) = x",
			a.ForEach(
				func(x *Expr[W]) Action {
					return By(At(group_cohomology.GroupTupleHeadTailCurrying, a.TermAs[P]("λh:C. M.zero"), x))
				}))
		carrier := a.Have(
			"so a function of sequences is in the host copy when its curried form is in the coinduced module",
			"(λx:((num → C) → B). "+
				"    «curryHeadTail»(x) ∈ function_module(M, G.carrier).carrier ∧ "+
				"    «uncurryHeadTail»(«curryHeadTail»(x)) = x) = "+
				"(λx:((num → C) → B). «curryHeadTail»(x) ∈ function_module(M, G.carrier).carrier)",
			Funext(),
			a.ForEach(func(x *Expr[W]) Action { return By(uncurried) }))
		transport := a.Conjuncts(
			a.Have(
				"uncurrying and currying are inverse homomorphisms of "+
					"modules of G between the coinduced module and its host copy",
				"group_module_homomorphism(R, "+
					"    G, "+
					"    function_module(M, G.carrier), "+
					"    coinduced_action(G, M), "+
					"    «coinducedRecord», "+
					"    «coinducedStepAction», "+
					"    «uncurryHeadTail») ∧ "+
					"group_module_homomorphism(R, "+
					"    G, "+
					"    «coinducedRecord», "+
					"    «coinducedStepAction», "+
					"    function_module(M, G.carrier), "+
					"    coinduced_action(G, M), "+
					"    «curryHeadTail»)",
				By(
					coinduced,
					curried,
					carrier,
					At(
						group_module.GroupModuleEmbeddingTransport,
						R,
						G,
						a.TermAs[ModuleOps[A, P]]("function_module(M, G.carrier)"),
						a.TermAs[Fun2[C, P, P]]("coinduced_action(G, M)"),
						a.TermAs[Fun[P, W]]("«uncurryHeadTail»"),
						a.TermAs[Fun[W, P]]("«curryHeadTail»")))),
			"uncurrying is a homomorphism of modules of G",
			"and so is currying")
		uncurryFixed := a.Have(
			"uncurrying restricts to the vectors fixed by H, as a homomorphism of modules of G/H",
			"group_module_homomorphism(R, "+
				"    quotient_group(G, H), "+
				"    «fixedModule», "+
				"    coset_action(coinduced_action(G, M)), "+
				"    restrict_module(«coinducedRecord», «hostFixed»), "+
				"    coset_action(«coinducedStepAction»), "+
				"    «uncurryHeadTail»)",
			By(transport[0], normal, group_module.EquivariantQuotientFixedMap))
		curryFixed := a.Have(
			"and so does currying",
			"group_module_homomorphism(R, "+
				"    quotient_group(G, H), "+
				"    restrict_module(«coinducedRecord», «hostFixed»), "+
				"    coset_action(«coinducedStepAction»), "+
				"    «fixedModule», "+
				"    coset_action(coinduced_action(G, M)), "+
				"    «curryHeadTail»)",
			By(transport[1], normal, group_module.EquivariantQuotientFixedMap))
		acyclic := a.Have(
			"the functions on G fixed by H have no cohomology of G/H in degree n",
			"cocycles(«fixedCochains», n) = coboundaries(«fixedCochains», n)",
			By(moduleM, groupG, normal, positive, coinducedQuotientFixedAcyclic))
		a.Show(
			"their host copy is a retract of them, so neither has it",
			By(uncurryFixed, curryFixed, uncurried, acyclic, group_cohomology.SplitCoefficientAcyclicity))
	}),
})}

// sameHostInflationShiftRow — a module of G whose vectors are functions on
// sequences embeds in its coinduced module carried into the same type, with
// the complement of the image as quotient: the row is short exact, and the
// middle term has no cohomology in positive degree for G, for a normal
// subgroup H, or, on its vectors fixed by H, for G/H.
var sameHostInflationShiftRow = sameHostInflationShiftRowThm{family.Add(registry.ProofEntry{
	Name: "sameHostInflationShiftRow",
	Key:  "prop_3ac3fbcf590bbaff",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). " +
			"∀G:group_ops(C). " +
			"∀M:module_ops(A,(num→C)→B). " +
			"∀act:(C→((num→C)→B)→((num→C)→B)). " +
			"∀H:set(C).",
		Hypotheses: []string{"group_module(R,G,M,act)", "normal_subgroup(G,H)"},
		Conclusion: "group_module_homomorphism( " +
			"    R,G,M,act,«coinducedRecord»,«coinducedStepAction»,«sameHostEmbedding») ∧ " +
			"group_module_homomorphism( " +
			"    R,G,«coinducedRecord»,«coinducedStepAction»,«shiftedCoefficients»,«shiftedAction»,«projectShifted») ∧ " +
			"short_exact_modules( " +
			"    R,M,«coinducedRecord»,«shiftedCoefficients»,«sameHostEmbedding»,«projectShifted») ∧ " +
			"group_module(R,G,«shiftedCoefficients»,«shiftedAction») ∧ " +
			"(∀m:num. 0<m ⇒ cocycles(«sameHostGroupCochains»,m)=coboundaries(«sameHostGroupCochains»,m)) ∧ " +
			"(∀m:num. " +
			"    0<m ⇒ cocycles(«sameHostSubgroupCochains»,m)=coboundaries(«sameHostSubgroupCochains»,m)) ∧ " +
			"(∀m:num. 0<m ⇒ cocycles(«sameHostFixedCochains»,m)=coboundaries(«sameHostFixedCochains»,m))",
		Abbrev: Abbrev{
			{Name: "sameHostFixedVectors", Text: "group_invariants( " +
				"    restrict_group(G,H),«coinducedRecord».carrier,«coinducedStepAction»)"},
			{Name: "sameHostFixedModule", Text: "restrict_module(«coinducedRecord»,«sameHostFixedVectors»)"},
			{Name: "sameHostFixedCochains", Text: "group_cochain_complex( " +
				"    R,quotient_group(G,H),«sameHostFixedModule»,coset_action(«coinducedStepAction»))"},
			{Name: "shiftedCoefficients", Text: "restrict_module(«coinducedRecord»,group_kernel( " +
				"        M.zero,«coinducedRecord».carrier,«sameHostEvaluation»))"},
			{Name: "projectShifted", Text: "λx:((num→C)→B). " +
				"    «coinducedRecord».add(x,«coinducedRecord».neg(«sameHostEmbedding»(«sameHostEvaluation»(x))))"},
			{Name: "shiftedAction", Text: "λh:C. λx:((num→C)→B). «projectShifted»(«coinducedStepAction»(h,x))"},
			{Name: "sameHostGroupCochains", Text: "group_cochain_complex( " +
				"    R,G,«coinducedRecord»,«coinducedStepAction»)"},
			{Name: "sameHostSubgroupCochains", Text: "group_cochain_complex( " +
				"    R,restrict_group(G,H),«coinducedRecord»,«coinducedStepAction»)"},
		},
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		G *Expr[GroupOps[C]],
		M *Expr[ModuleOps[A, Fun[Fun[Nat, C], B]]],
		act Term,
		H *Expr[Set[C]],
		h Fact,
	) {
		given := a.Conjuncts(
			h,
			"coefficient action",
			"normal subgroup")
		action := group_module.GroupModuleAction.Read(given[0])
		gOn := a.Have(
			"the ambient record is a group",
			"group_on(G)",
			By(group_action.ActingGroup.Read(action)))
		carrier := a.TermAs[Set[C]]("G.carrier")
		allGroup := a.Have(
			"the carrier is a subgroup",
			"subgroup(G,G.carrier)",
			By(group.CarrierSubgroupOn.Read(gOn)))
		subgroup := a.Have(
			"the normal subgroup is a subgroup",
			"subgroup(G,H)",
			By(given[1], group.NormalSubgroupSubgroup.At(G, H)))
		self := a.Have(
			"restricting to the whole carrier recovers G",
			"restrict_group(G,G.carrier)=G",
			Simp(group.GroupOpsData.Parts, Fwd(group.RestrictGroupDef)),
			Basic())
		coinduced := a.Have(
			"coinduction embeds the coefficients and has a linear retraction",
			"group_module_homomorphism(R,G,M,act,«coinducedRecord»,«coinducedStepAction»,«sameHostEmbedding») ∧ "+
				"module_homomorphism(R,«coinducedRecord»,M,«sameHostEvaluation») ∧ "+
				"(∀u:((num→C)→B). u∈M.carrier ⇒ «sameHostEvaluation»(«sameHostEmbedding»(u))=u) ∧ "+
				"(∀K:set(C). ∀k:num. "+
				"    subgroup(G,K) ⇒ "+
				"    cocycles(group_cochain_complex(R,restrict_group(G,K),«coinducedRecord»,«coinducedStepAction»),k+1)=coboundaries( "+
				"        group_cochain_complex(R,restrict_group(G,K),«coinducedRecord»,«coinducedStepAction»),k+1))",
			By(given[0], At(group_cohomology.CoinducedSequenceTransport, R, G, M, act)))
		data := a.Conjuncts(
			coinduced,
			"equivariant embedding",
			"linear retraction",
			"left inverse",
			"acyclic on subgroups")
		projected := a.Have(
			"the shifted module is the quotient by the embedding",
			"group_module_homomorphism( "+
				"    R,G,«coinducedRecord»,«coinducedStepAction»,«shiftedCoefficients»,«shiftedAction»,«projectShifted») ∧ "+
				"injective_on(M.carrier,«sameHostEmbedding») ∧ "+
				"exact_at( "+
				"    «shiftedCoefficients».zero,M.carrier,«coinducedRecord».carrier,«sameHostEmbedding»,«projectShifted») ∧ "+
				"image(«projectShifted»,«coinducedRecord».carrier)=«shiftedCoefficients».carrier",
			By(
				data[0],
				data[1],
				data[2],
				At(
					group_module.SplitGroupModuleProjection,
					R,
					G,
					M,
					a.TermAs[ModuleOps[A, Fun[Fun[Nat, C], B]]]("«coinducedRecord»"),
					act,
					a.Term("«coinducedStepAction»"),
					a.TermAs[Fun[Fun[Fun[Nat, C], B], Fun[Fun[Nat, C], B]]]("«sameHostEmbedding»"),
					a.TermAs[Fun[Fun[Fun[Nat, C], B], Fun[Fun[Nat, C], B]]]("«sameHostEvaluation»"))))
		projData := a.Conjuncts(
			projected,
			"equivariant projection",
			"injective inclusion",
			"exact middle",
			"onto projection")
		exact := a.Have(
			"the coefficient sequence is short exact",
			"short_exact_modules( "+
				"    R,M,«coinducedRecord»,«shiftedCoefficients»,«sameHostEmbedding»,«projectShifted»)",
			By(
				data[0],
				projData[0],
				projData[1],
				projData[2],
				projData[3],
				group_module.GroupModuleHomLinear.Read(data[0]),
				group_module.GroupModuleHomLinear.Read(projData[0]),
				module_homomorphism.ShortExactModules))
		shiftedModule := group_module.GroupModuleHomTarget.Read(projData[0])
		ambientVanishes := a.Have(
			"coinduction is acyclic on G",
			"∀m:num. 0<m ⇒ cocycles(«sameHostGroupCochains»,m)=coboundaries(«sameHostGroupCochains»,m)",
			Derive(func(b *Argument) {
				m := b.FixAs[Nat]("m")
				nz := b.Have(
					"the degree is nonzero",
					"m≠0",
					ByArith(b.Assume()))
				k, step := b.ObtainAs[Nat](
					"write the degree as a successor",
					"∃k:num. m=k+1",
					By(nz, nat_arith.NonzeroIsSucc.At(m)))
				b.Show(
					"use acyclicity on the whole carrier",
					By(step, self, allGroup, data[3].At(carrier, k)))
			}))
		subgroupVanishes := a.Have(
			"coinduction is acyclic on H",
			"∀m:num. 0<m ⇒ cocycles(«sameHostSubgroupCochains»,m)=coboundaries(«sameHostSubgroupCochains»,m)",
			Derive(func(b *Argument) {
				m := b.FixAs[Nat]("m")
				nz := b.Have(
					"the degree is nonzero",
					"m≠0",
					ByArith(b.Assume()))
				k, step := b.ObtainAs[Nat](
					"write the degree as a successor",
					"∃k:num. m=k+1",
					By(nz, nat_arith.NonzeroIsSucc.At(m)))
				b.Show(
					"use acyclicity on the subgroup",
					By(step, subgroup, data[3].At(H, k)))
			}))
		quotientVanishes := a.Have(
			"fixed coinduced coefficients are acyclic on the quotient",
			"∀m:num. 0<m ⇒ cocycles(«sameHostFixedCochains»,m)=coboundaries(«sameHostFixedCochains»,m)",
			Derive(func(b *Argument) {
				m := b.FixAs[Nat]("m")
				b.Show(
					"descend coinduced functions to the quotient",
					By(
						b.Assume(),
						group_module.GroupModuleModule.Read(given[0]),
						gOn,
						given[1],
						At(sameHostCoinducedFixedAcyclic, R, G, M, H, m)))
			}))
		a.Show(
			"assemble the shifted coefficient row and three acyclicity statements",
			By(data[0], projData[0], exact, shiftedModule, ambientVanishes, subgroupVanishes, quotientVanishes))
	}),
})}

// cochainPullbackCoefficientSquare — pulling a cochain back along φ commutes
// with applying a linear map f to its values.
var cochainPullbackCoefficientSquare = cochainPullbackCoefficientSquareThm{family.Add(registry.ProofEntry{
	Name: "cochainPullbackCoefficientSquare",
	Key:  "prop_c45d7287550b5a8c",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). " +
			"∀K:group_ops(C). " +
			"∀M:module_ops(A, B). " +
			"∀N:module_ops(A, D). " +
			"∀φ:(C → E). " +
			"∀f:(B → D). " +
			"∀n:num. " +
			"∀u:((num → E) → B).",
		Hypotheses: []string{
			"module_homomorphism(R, M, N, f)",
		},
		Conclusion: "group_cochain_pullback(K, N, φ, n, λv:(num → E). f(u(v))) = " +
			"λt:(num → C). f(group_cochain_pullback(K, M, φ, n, u, t))",
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		K *Expr[GroupOps[C]],
		M *Expr[ModuleOps[A, B]],
		N *Expr[ModuleOps[A, D]],
		φ *Arrow[C, E],
		f *Arrow[B, D],
		n *Expr[Nat],
		u *Arrow[Fun[Nat, E], B],
		linear Fact,
	) {
		a.Do(Funext())
		a.FixAs[Fun[Nat, C]]("t")
		a.Cases(a.Term("t ∈ group_tuples(K, n)"))
		a.When(
			"on a tuple of K",
			func(b *Argument, tuple Fact) {
				b.Show(
					"both read u along φ",
					Simp(Fwd(group_cohomology.GroupCochainPullbackDef), Fwd(tuple)),
					Basic())
			})
		a.Otherwise(
			"off the tuples of K",
			func(b *Argument, off Fact) {
				b.Show(
					"f keeps the zero",
					Simp(Fwd(group_cohomology.GroupCochainPullbackDef), Fwd(off)),
					By(module_homomorphism.HomZero.Read(linear)))
			})
	}),
})}

// inflationRestrictionExactCochainRows — a short exact sequence of modules
// of G gives short exact rows of cochains for G, for a normal subgroup H,
// and, when H has no first cohomology in the first term, for G/H with
// values in the invariants of H.
var inflationRestrictionExactCochainRows = inflationRestrictionExactCochainRowsThm{family.Add(registry.ProofEntry{
	Name: "inflationRestrictionExactCochainRows",
	Key:  "prop_454e94e05ee1be02",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). " +
			"∀G:group_ops(C). " +
			"∀M:module_ops(A, B). " +
			"∀act:(C → B → B). " +
			"∀P:module_ops(A, D). " +
			"∀β:(C → D → D). " +
			"∀N:module_ops(A, E). " +
			"∀γ:(C → E → E). " +
			"∀H:set(C). " +
			"∀i:(B → D). " +
			"∀p:(D → E).",
		Hypotheses: []string{
			"group_module_homomorphism(R, G, M, act, P, β, i)",
			"group_module_homomorphism(R, G, P, β, N, γ, p)",
			"short_exact_modules(R, M, P, N, i, p)",
			"normal_subgroup(G, H)",
			"cocycles(«subgroupM», 1) = coboundaries(«subgroupM», 1)",
		},
		Conclusion: "short_exact_cochain_complexes(R, " +
			"    «groupM», " +
			"    «groupP», " +
			"    «groupN», " +
			"    «include», " +
			"    «project») ∧ " +
			"short_exact_cochain_complexes(R, «subgroupM», «subgroupP», «subgroupN», «include», «project») ∧ " +
			"short_exact_cochain_complexes(R, " +
			"    «quotientM», " +
			"    «quotientP», " +
			"    «quotientN», " +
			"    «includeQuotient», " +
			"    «projectQuotient»)",
		Abbrev: Abbrev{
			{Name: "fixedM", Text: "restrict_module(M, " +
				"    group_invariants(restrict_group(G, H), M.carrier, act))"},
			{Name: "fixedP", Text: "restrict_module(P, group_invariants(restrict_group(G, H), P.carrier, β))"},
			{Name: "fixedN", Text: "restrict_module(N, group_invariants(restrict_group(G, H), N.carrier, γ))"},
			{Name: "groupM", Text: "group_cochain_complex(R, G, M, act)"},
			{Name: "groupP", Text: "group_cochain_complex(R, G, P, β)"},
			{Name: "groupN", Text: "group_cochain_complex(R, G, N, γ)"},
			{Name: "subgroupM", Text: "group_cochain_complex(R, restrict_group(G, H), M, act)"},
			{Name: "subgroupP", Text: "group_cochain_complex(R, restrict_group(G, H), P, β)"},
			{Name: "subgroupN", Text: "group_cochain_complex(R, restrict_group(G, H), N, γ)"},
			{Name: "quotientM", Text: "group_cochain_complex(R, " +
				"    quotient_group(G, H), " +
				"    «fixedM», " +
				"    coset_action(act))"},
			{Name: "quotientP", Text: "group_cochain_complex(R, " +
				"    quotient_group(G, H), " +
				"    «fixedP», " +
				"    coset_action(β))"},
			{Name: "quotientN", Text: "group_cochain_complex(R, " +
				"    quotient_group(G, H), " +
				"    «fixedN», " +
				"    coset_action(γ))"},
			{Name: "include", Text: "λn:num. λc:((num → C) → B). λt:(num → C). i(c(t))"},
			{Name: "project", Text: "λn:num. λc:((num → C) → D). λt:(num → C). p(c(t))"},
			{Name: "includeQuotient", Text: "λn:num. λc:((num → set(C)) → B). λt:(num → set(C)). i(c(t))"},
			{Name: "projectQuotient", Text: "λn:num. λc:((num → set(C)) → D). λt:(num → set(C)). p(c(t))"},
		},
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		G *Expr[GroupOps[C]],
		M *Expr[ModuleOps[A, B]],
		act *Arrow2[C, B, B],
		P *Expr[ModuleOps[A, D]],
		β *Arrow2[C, D, D],
		N *Expr[ModuleOps[A, E]],
		γ *Arrow2[C, E, E],
		H *Expr[Set[C]],
		i *Arrow[B, D],
		p *Arrow[D, E],
		inclusion, projection, exact, normal, vanishes Fact,
	) {
		sequence := a.Conjuncts(
			a.Unfolded(exact, module_homomorphism.ShortExactModules),
			"i is linear",
			"p is linear",
			"i is one-to-one",
			"the sequence is exact at P",
			"p is onto")
		sub := a.Have(
			"H is a subgroup",
			"subgroup(G, H)",
			By(group.NormalSubgroupSubgroup.Read(normal)))
		invariants := a.Conjuncts(
			a.Unfolded(
				a.Have(
					"the invariants of H form a short exact sequence",
					"short_exact_modules(R, «fixedM», «fixedP», «fixedN», i, p)",
					By(
						inclusion,
						projection,
						exact,
						normal,
						vanishes,
						quotientInvariantsExact.At(R, G, M, act, P, β, N, γ, H, i, p))),
				module_homomorphism.ShortExactModules),
			"i is linear on the invariants",
			"p is linear on the invariants",
			"i is one-to-one on them",
			"the sequence of invariants is exact in the middle",
			"p is onto the invariants of N")
		inclusionK := a.Have(
			"i is a homomorphism of modules of H",
			"group_module_homomorphism(R, restrict_group(G, H), M, act, P, β, i)",
			By(inclusion, sub, group_module.GroupModuleHomRestrict.At(R, G, M, act, P, β, i, H)))
		projectionK := a.Have(
			"and so is p",
			"group_module_homomorphism(R, restrict_group(G, H), P, β, N, γ, p)",
			By(projection, sub, group_module.GroupModuleHomRestrict.At(R, G, P, β, N, γ, p, H)))
		inclusionQ := a.Have(
			"i is a homomorphism of modules of G/H on the invariants",
			"group_module_homomorphism(R, "+
				"    quotient_group(G, H), "+
				"    «fixedM», "+
				"    coset_action(act), "+
				"    «fixedP», "+
				"    coset_action(β), "+
				"    i)",
			By(inclusion, normal, group_module.EquivariantQuotientFixedMap.At(R, G, M, act, P, β, H, i)))
		projectionQ := a.Have(
			"and so is p",
			"group_module_homomorphism(R, "+
				"    quotient_group(G, H), "+
				"    «fixedP», "+
				"    coset_action(β), "+
				"    «fixedN», "+
				"    coset_action(γ), "+
				"    p)",
			By(projection, normal, group_module.EquivariantQuotientFixedMap.At(R, G, P, β, N, γ, H, p)))
		a.Do(SplitConjAll(
			Case(
				"the row of G",
				By(
					inclusion,
					projection,
					sequence[2],
					sequence[3],
					sequence[4],
					group_cohomology.GroupCohomologyLongExact.At(R, G, M, act, P, β, N, γ, i, p))),
			Case(
				"the row of H",
				By(
					inclusionK,
					projectionK,
					sequence[2],
					sequence[3],
					sequence[4],
					group_cohomology.GroupCohomologyLongExact)),
			Case(
				"the row of G/H on the invariants",
				By(
					invariants[2],
					invariants[3],
					invariants[4],
					inclusionQ,
					projectionQ,
					group_cohomology.GroupCohomologyLongExact)),
		))
	}),
})}

// groupPullbackConnectingNaturality — pulling cochains back along a map φ of
// groups commutes with the connecting maps of two short exact rows that
// apply the same linear i and p to the values.
var groupPullbackConnectingNaturality = groupPullbackConnectingNaturalityThm{family.Add(registry.ProofEntry{
	Name: "groupPullbackConnectingNaturality",
	Key:  "prop_8c916ab178540b9f",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). " +
			"∀G:group_ops(C). " +
			"∀φ:(C → F). " +
			"∀M:module_ops(A, B). " +
			"∀P:module_ops(A, D). " +
			"∀N:module_ops(A, E). " +
			"∀i:(B → D). " +
			"∀p:(D → E). " +
			"∀Lzero:complex_ops(A, (num → F) → B). " +
			"∀Lone:complex_ops(A, (num → F) → D). " +
			"∀Ltwo:complex_ops(A, (num → F) → E). " +
			"∀Tzero:complex_ops(A, (num → C) → B). " +
			"∀Tone:complex_ops(A, (num → C) → D). " +
			"∀Ttwo:complex_ops(A, (num → C) → E). " +
			"∀n:num. " +
			"∀s:set((num → F) → E).",
		Hypotheses: []string{
			"short_exact_cochain_complexes(R, Lzero, Lone, Ltwo, «includeL», «projectL»)",
			"short_exact_cochain_complexes(R, Tzero, Tone, Ttwo, «includeT», «projectT»)",
			"cochain_map(R, Lzero, Tzero, «pullbackLeft»)",
			"cochain_map(R, Lone, Tone, «pullbackMiddle»)",
			"cochain_map(R, Ltwo, Ttwo, «pullbackRight»)",
			"module_homomorphism(R, M, P, i)",
			"module_homomorphism(R, P, N, p)",
			"s ∈ cohomology(Ltwo, n)",
		},
		Conclusion: "cohomology_map(Tzero, " +
			"    «pullbackLeft», " +
			"    n + 1, " +
			"    coconnecting_hom(Lzero, Lone, «includeL», «projectL», n, s)) = " +
			"coconnecting_hom(Tzero, " +
			"    Tone, " +
			"    «includeT», " +
			"    «projectT», " +
			"    n, " +
			"    cohomology_map(Ttwo, «pullbackRight», n, s))",
		Abbrev: Abbrev{
			{Name: "pullbackLeft", Text: "λk:num. group_cochain_pullback(G, M, φ, k)"},
			{Name: "pullbackMiddle", Text: "λk:num. group_cochain_pullback(G, P, φ, k)"},
			{Name: "pullbackRight", Text: "λk:num. group_cochain_pullback(G, N, φ, k)"},
			{Name: "includeL", Text: "λk:num. λu:((num → F) → B). λt:(num → F). i(u(t))"},
			{Name: "projectL", Text: "λk:num. λu:((num → F) → D). λt:(num → F). p(u(t))"},
			{Name: "includeT", Text: "λk:num. λu:((num → C) → B). λt:(num → C). i(u(t))"},
			{Name: "projectT", Text: "λk:num. λu:((num → C) → D). λt:(num → C). p(u(t))"},
		},
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		G *Expr[GroupOps[C]],
		φ *Arrow[C, F],
		M *Expr[ModuleOps[A, B]],
		P *Expr[ModuleOps[A, D]],
		N *Expr[ModuleOps[A, E]],
		i *Arrow[B, D],
		p *Arrow[D, E],
		Lzero *Expr[chain_complex.ComplexOps[A, Fun[Fun[Nat, F], B]]],
		Lone *Expr[chain_complex.ComplexOps[A, Fun[Fun[Nat, F], D]]],
		Ltwo *Expr[chain_complex.ComplexOps[A, Fun[Fun[Nat, F], E]]],
		Tzero *Expr[chain_complex.ComplexOps[A, Fun[Fun[Nat, C], B]]],
		Tone *Expr[chain_complex.ComplexOps[A, Fun[Fun[Nat, C], D]]],
		Ttwo *Expr[chain_complex.ComplexOps[A, Fun[Fun[Nat, C], E]]],
		n *Expr[Nat],
		s *Expr[Set[Fun[Fun[Nat, F], E]]],
		given Fact,
	) {
		hyps := a.Conjuncts(
			given,
			"the row of the source group",
			"the row of G",
			"pulling back is a cochain map on the left",
			"in the middle",
			"and on the right",
			"i is linear",
			"p is linear",
			"s is a class")
		includeSquare := a.Have(
			"pulling back commutes with i on the values",
			"∀k:num. ∀u:((num → F) → B). "+
				"    «pullbackMiddle»(k, «includeL»(k, u)) = «includeT»(k, «pullbackLeft»(k, u))",
			Derive(func(b *Argument) {
				k := b.FixAs[Nat]("k")
				u := b.FixAs[Fun[Fun[Nat, F], B]]("u")
				b.Show(
					"pull back, then apply i",
					By(hyps[5], cochainPullbackCoefficientSquare.At(R, G, M, P, φ, i, k, u)))
			}))
		projectSquare := a.Have(
			"and with p",
			"∀k:num. ∀u:((num → F) → D). "+
				"    «pullbackRight»(k, «projectL»(k, u)) = «projectT»(k, «pullbackMiddle»(k, u))",
			Derive(func(b *Argument) {
				k := b.FixAs[Nat]("k")
				u := b.FixAs[Fun[Fun[Nat, F], D]]("u")
				b.Show(
					"pull back, then apply p",
					By(hyps[6], cochainPullbackCoefficientSquare.At(R, G, P, N, φ, p, k, u)))
			}))
		a.Show(
			"a map of short exact rows commutes with the connecting maps",
			By(
				hyps[0],
				hyps[1],
				hyps[2],
				hyps[3],
				hyps[4],
				hyps[7],
				includeSquare,
				projectSquare,
				cohomology_long_exact.CoconnectingNaturality))
	}),
})}

// inflationRestrictionConnectingSquares — inflation from G/H and restriction
// to H commute with the connecting maps of the rows a short exact sequence
// of modules of G gives.
var inflationRestrictionConnectingSquares = inflationRestrictionConnectingSquaresThm{family.Add(registry.ProofEntry{
	Name: "inflationRestrictionConnectingSquares",
	Key:  "prop_91ac706dec5512a1",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). " +
			"∀G:group_ops(C). " +
			"∀M:module_ops(A, B). " +
			"∀act:(C → B → B). " +
			"∀P:module_ops(A, D). " +
			"∀β:(C → D → D). " +
			"∀N:module_ops(A, E). " +
			"∀γ:(C → E → E). " +
			"∀H:set(C). " +
			"∀i:(B → D). " +
			"∀p:(D → E). " +
			"∀n:num.",
		Hypotheses: []string{
			"group_module_homomorphism(R, G, M, act, P, β, i)",
			"group_module_homomorphism(R, G, P, β, N, γ, p)",
			"short_exact_modules(R, M, P, N, i, p)",
			"normal_subgroup(G, H)",
			"cocycles(«subgroupM», 1) = coboundaries(«subgroupM», 1)",
		},
		Conclusion: "(∀s:set((num → set(C)) → E). " +
			"    s ∈ cohomology(«quotientN», n) ⇒ " +
			"    cohomology_map(«groupM», «inflateM», n + 1, «quotientConnecting»(s)) = " +
			"    «groupConnecting»(cohomology_map(«groupN», «inflateN», n, s))) ∧ " +
			"(∀s:set((num → C) → E). " +
			"    s ∈ cohomology(«groupN», n) ⇒ " +
			"    cohomology_map(«subgroupM», «restrictM», n + 1, «groupConnecting»(s)) = " +
			"    «subgroupConnecting»(cohomology_map(«subgroupN», «restrictN», n, s)))",
		Abbrev: Abbrev{
			{Name: "fixedM", Text: "restrict_module(M, " +
				"    group_invariants(restrict_group(G, H), M.carrier, act))"},
			{Name: "fixedP", Text: "restrict_module(P, group_invariants(restrict_group(G, H), P.carrier, β))"},
			{Name: "fixedN", Text: "restrict_module(N, group_invariants(restrict_group(G, H), N.carrier, γ))"},
			{Name: "groupM", Text: "group_cochain_complex(R, G, M, act)"},
			{Name: "groupP", Text: "group_cochain_complex(R, G, P, β)"},
			{Name: "groupN", Text: "group_cochain_complex(R, G, N, γ)"},
			{Name: "subgroupM", Text: "group_cochain_complex(R, restrict_group(G, H), M, act)"},
			{Name: "subgroupP", Text: "group_cochain_complex(R, restrict_group(G, H), P, β)"},
			{Name: "subgroupN", Text: "group_cochain_complex(R, restrict_group(G, H), N, γ)"},
			{Name: "quotientM", Text: "group_cochain_complex(R, " +
				"    quotient_group(G, H), " +
				"    «fixedM», " +
				"    coset_action(act))"},
			{Name: "quotientP", Text: "group_cochain_complex(R, " +
				"    quotient_group(G, H), " +
				"    «fixedP», " +
				"    coset_action(β))"},
			{Name: "quotientN", Text: "group_cochain_complex(R, " +
				"    quotient_group(G, H), " +
				"    «fixedN», " +
				"    coset_action(γ))"},
			{Name: "include", Text: "λn:num. λc:((num → C) → B). λt:(num → C). i(c(t))"},
			{Name: "project", Text: "λn:num. λc:((num → C) → D). λt:(num → C). p(c(t))"},
			{Name: "includeQuotient", Text: "λn:num. λc:((num → set(C)) → B). λt:(num → set(C)). i(c(t))"},
			{Name: "projectQuotient", Text: "λn:num. λc:((num → set(C)) → D). λt:(num → set(C)). p(c(t))"},
			{Name: "inflateM", Text: "λk:num. group_cochain_pullback(G, M, coset_map(G.mul, H), k)"},
			{Name: "inflateP", Text: "λk:num. group_cochain_pullback(G, P, coset_map(G.mul, H), k)"},
			{Name: "inflateN", Text: "λk:num. group_cochain_pullback(G, N, coset_map(G.mul, H), k)"},
			{Name: "restrictM", Text: "λk:num. group_cochain_pullback(restrict_group(G, H), M, λx:C. x, k)"},
			{Name: "restrictP", Text: "λk:num. group_cochain_pullback(restrict_group(G, H), P, λx:C. x, k)"},
			{Name: "restrictN", Text: "λk:num. group_cochain_pullback(restrict_group(G, H), N, λx:C. x, k)"},
			{Name: "groupConnecting", Text: "coconnecting_hom(«groupM», «groupP», «include», «project», n)"},
			{Name: "subgroupConnecting", Text: "coconnecting_hom(«subgroupM», " +
				"    «subgroupP», " +
				"    «include», " +
				"    «project», " +
				"    n)"},
			{Name: "quotientConnecting", Text: "coconnecting_hom(«quotientM», " +
				"    «quotientP», " +
				"    «includeQuotient», " +
				"    «projectQuotient», " +
				"    n)"},
		},
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		G *Expr[GroupOps[C]],
		M *Expr[ModuleOps[A, B]],
		act *Arrow2[C, B, B],
		P *Expr[ModuleOps[A, D]],
		β *Arrow2[C, D, D],
		N *Expr[ModuleOps[A, E]],
		γ *Arrow2[C, E, E],
		H *Expr[Set[C]],
		i *Arrow[B, D],
		p *Arrow[D, E],
		n *Expr[Nat],
		inclusion, projection, exact, normal, vanishes Fact,
	) {
		type Cochain[V TypePhantom] = Fun[Fun[Nat, C], V]
		type QuotientCochain[V TypePhantom] = Fun[Fun[Nat, Set[C]], V]
		rows := a.Conjuncts(
			a.Have(
				"the rows of G, H and G/H are short exact",
				"short_exact_cochain_complexes(R, «groupM», «groupP», «groupN», «include», «project») ∧ "+
					"short_exact_cochain_complexes(R, «subgroupM», «subgroupP», «subgroupN», «include», «project») ∧ "+
					"short_exact_cochain_complexes(R, "+
					"    «quotientM», "+
					"    «quotientP», "+
					"    «quotientN», "+
					"    «includeQuotient», "+
					"    «projectQuotient»)",
				By(
					inclusion,
					projection,
					exact,
					normal,
					vanishes,
					inflationRestrictionExactCochainRows.At(R, G, M, act, P, β, N, γ, H, i, p))),
			"the row of G",
			"the row of H",
			"the row of G/H")
		moduleM, moduleP :=
			group_module.GroupModuleHomSource.Read(inclusion), group_module.GroupModuleHomTarget.Read(inclusion)
		moduleN := group_module.GroupModuleHomTarget.Read(projection)
		linearI, linearP :=
			group_module.GroupModuleHomLinear.Read(inclusion),
			group_module.GroupModuleHomLinear.Read(projection)
		sub := a.Have(
			"H is a subgroup",
			"subgroup(G, H)",
			By(group.NormalSubgroupSubgroup.Read(normal)))
		inflations := a.Have(
			"inflation is a cochain map on each term",
			"cochain_map(R, «quotientM», «groupM», «inflateM») ∧ "+
				"cochain_map(R, «quotientP», «groupP», «inflateP») ∧ "+
				"cochain_map(R, «quotientN», «groupN», «inflateN»)",
			By(
				moduleM,
				moduleP,
				moduleN,
				normal,
				quotientInflationCochainMap.At(R, G, M, act, H),
				quotientInflationCochainMap.At(R, G, P, β, H),
				quotientInflationCochainMap.At(R, G, N, γ, H)))
		restrictions := a.Have(
			"and so is restriction",
			"cochain_map(R, «groupM», «subgroupM», «restrictM») ∧ "+
				"cochain_map(R, «groupP», «subgroupP», «restrictP») ∧ "+
				"cochain_map(R, «groupN», «subgroupN», «restrictN»)",
			By(
				moduleM,
				moduleP,
				moduleN,
				sub,
				group_cohomology.SubgroupRestrictionCochainMap.At(R, G, M, act, H),
				group_cohomology.SubgroupRestrictionCochainMap.At(R, G, P, β, H),
				group_cohomology.SubgroupRestrictionCochainMap.At(R, G, N, γ, H)))
		a.Do(SplitConj(
			Case(
				"inflation, pullback along the projection, commutes with the connecting maps",
				Derive(func(b *Argument) {
					b.FixAs[Set[QuotientCochain[E]]]("s")
					b.Show(
						"the rows of G/H and G",
						By(b.Assume(), rows[2], rows[0], inflations, linearI, linearP, groupPullbackConnectingNaturality))
				})),
			Case(
				"restriction, pullback along the inclusion, commutes with the connecting maps",
				Derive(func(b *Argument) {
					b.FixAs[Set[Cochain[E]]]("s")
					b.Show(
						"the rows of G and H",
						By(b.Assume(), rows[0], rows[1], restrictions, linearI, linearP, groupPullbackConnectingNaturality))
				})),
		))
	}),
})}

// inflationRestrictionDegreeShift — inflation–restriction in degree n for
// the third term of a short exact sequence gives it in degree n + 1 for the
// first, when the middle term has no cohomology in the degrees the three
// connecting maps need: they carry the classes across, and they commute with
// inflation and restriction.
var inflationRestrictionDegreeShift = inflationRestrictionDegreeShiftThm{family.Add(registry.ProofEntry{
	Name: "inflationRestrictionDegreeShift",
	Key:  "prop_ce25becab3010d6d",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). " +
			"∀G:group_ops(C). " +
			"∀M:module_ops(A, B). " +
			"∀act:(C → B → B). " +
			"∀P:module_ops(A, D). " +
			"∀β:(C → D → D). " +
			"∀N:module_ops(A, E). " +
			"∀γ:(C → E → E). " +
			"∀H:set(C). " +
			"∀i:(B → D). " +
			"∀p:(D → E). " +
			"∀n:num.",
		Hypotheses: []string{
			"group_module_homomorphism(R, G, M, act, P, β, i)",
			"group_module_homomorphism(R, G, P, β, N, γ, p)",
			"short_exact_modules(R, M, P, N, i, p)",
			"normal_subgroup(G, H)",
			"cocycles(«leftSubgroupCochains», 1) = coboundaries(«leftSubgroupCochains», 1)",
			"cocycles(«middleGroupCochains», n) = coboundaries(«middleGroupCochains», n)",
			"cocycles(«middleGroupCochains», n + 1) = coboundaries(«middleGroupCochains», n + 1)",
			"cocycles(«middleSubgroupCochains», n) = coboundaries(«middleSubgroupCochains», n)",
			"cocycles(«middleQuotientCochains», n + 1) = coboundaries(«middleQuotientCochains», n + 1)",
			"injective_on(cohomology(«rightQuotientCochains», n), «upperInflation»)",
			"exact_at(coboundaries(«rightSubgroupCochains», n), " +
				"    cohomology(«rightQuotientCochains», n), " +
				"    cohomology(«rightGroupCochains», n), " +
				"    «upperInflation», " +
				"    «upperRestriction»)",
		},
		Conclusion: "injective_on(cohomology(«leftQuotientCochains»,n+1),«lowerInflation») ∧ " +
			"exact_at( " +
			"    coboundaries(«leftSubgroupCochains»,n+1),cohomology(«leftQuotientCochains»,n+1),cohomology(«leftGroupCochains»,n+1),«lowerInflation»,«lowerRestriction»)",
		Abbrev: Abbrev{
			{Name: "sourceFixedVectors", Text: "group_invariants(restrict_group(G,H),M.carrier,act)"},
			{Name: "sourceFixedModule", Text: "restrict_module(M,«sourceFixedVectors»)"},
			{Name: "middleFixedVectors", Text: "group_invariants(restrict_group(G,H),P.carrier,β)"},
			{Name: "rightFixedVectors", Text: "group_invariants(restrict_group(G,H),N.carrier,γ)"},
			{Name: "middleFixedModule", Text: "restrict_module(P,«middleFixedVectors»)"},
			{Name: "rightFixedModule", Text: "restrict_module(N,«rightFixedVectors»)"},
			{Name: "leftSubgroupCochains", Text: "group_cochain_complex(R,restrict_group(G,H),M,act)"},
			{Name: "middleSubgroupCochains", Text: "group_cochain_complex(R,restrict_group(G,H),P,β)"},
			{Name: "rightSubgroupCochains", Text: "group_cochain_complex(R,restrict_group(G,H),N,γ)"},
			{Name: "includeCoefficients", Text: "λn:num. λc:((num→C)→B). λt:(num→C). i(c(t))"},
			{Name: "projectCoefficients", Text: "λn:num. λc:((num→C)→D). λt:(num→C). p(c(t))"},
			{Name: "leftGroupCochains", Text: "group_cochain_complex(R,G,M,act)"},
			{Name: "middleGroupCochains", Text: "group_cochain_complex(R,G,P,β)"},
			{Name: "rightGroupCochains", Text: "group_cochain_complex(R,G,N,γ)"},
			{Name: "leftQuotientCochains", Text: "group_cochain_complex( " +
				"    R,quotient_group(G,H),«sourceFixedModule»,coset_action(act))"},
			{Name: "middleQuotientCochains", Text: "group_cochain_complex( " +
				"    R,quotient_group(G,H),«middleFixedModule»,coset_action(β))"},
			{Name: "rightQuotientCochains", Text: "group_cochain_complex( " +
				"    R,quotient_group(G,H),«rightFixedModule»,coset_action(γ))"},
			{Name: "includeQuotientCoefficients", Text: "λn:num. λc:((num→set(C))→B). λt:(num→set(C)). " +
				"    i(c(t))"},
			{Name: "projectQuotientCoefficients", Text: "λn:num. λc:((num→set(C))→D). λt:(num→set(C)). " +
				"    p(c(t))"},
			{Name: "inflateLeft", Text: "λk:num. group_cochain_pullback(G,M,coset_map(G.mul,H),k)"},
			{Name: "restrictLeft", Text: "λk:num. group_cochain_pullback(restrict_group(G,H),M,λx:C. x,k)"},
			{Name: "inflateRight", Text: "λk:num. group_cochain_pullback(G,N,coset_map(G.mul,H),k)"},
			{Name: "restrictRight", Text: "λk:num. group_cochain_pullback(restrict_group(G,H),N,λx:C. x,k)"},
			{Name: "groupConnecting", Text: "coconnecting_hom( " +
				"    «leftGroupCochains»,«middleGroupCochains»,«includeCoefficients»,«projectCoefficients»,n)"},
			{Name: "subgroupConnecting", Text: "coconnecting_hom( " +
				"    «leftSubgroupCochains»,«middleSubgroupCochains»,«includeCoefficients»,«projectCoefficients»,n)"},
			{Name: "quotientConnecting", Text: "coconnecting_hom( " +
				"    «leftQuotientCochains»,«middleQuotientCochains»,«includeQuotientCoefficients»,«projectQuotientCoefficients»,n)"},
			{Name: "upperInflation", Text: "cohomology_map(«rightGroupCochains»,«inflateRight»,n)"},
			{Name: "upperRestriction", Text: "cohomology_map(«rightSubgroupCochains»,«restrictRight»,n)"},
			{Name: "lowerInflation", Text: "cohomology_map(«leftGroupCochains»,«inflateLeft»,n+1)"},
			{Name: "lowerRestriction", Text: "cohomology_map(«leftSubgroupCochains»,«restrictLeft»,n+1)"},
		},
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		G *Expr[GroupOps[C]],
		M *Expr[ModuleOps[A, B]],
		act Term,
		P *Expr[ModuleOps[A, D]],
		β Term,
		N *Expr[ModuleOps[A, E]],
		γ Term,
		H *Expr[Set[C]],
		i, p Term,
		n *Expr[Nat],
		h Fact,
	) {
		ambient := a.Conjuncts(
			h,
			"equivariant inclusion",
			"equivariant projection",
			"short exact coefficient sequence",
			"normal subgroup",
			"subgroup H¹ vanishes",
			"ambient middle vanishing in degree n",
			"ambient middle vanishing in degree n+1",
			"subgroup middle vanishing in degree n",
			"quotient middle vanishing in degree n+1",
			"upper injectivity",
			"upper exactness")
		rows := a.Have(
			"three short exact cochain rows",
			"short_exact_cochain_complexes( "+
				"    R,«leftGroupCochains»,«middleGroupCochains»,«rightGroupCochains»,«includeCoefficients»,«projectCoefficients») ∧ "+
				"short_exact_cochain_complexes( "+
				"    R,«leftSubgroupCochains»,«middleSubgroupCochains»,«rightSubgroupCochains»,«includeCoefficients»,«projectCoefficients») ∧ "+
				"short_exact_cochain_complexes( "+
				"    R,«leftQuotientCochains»,«middleQuotientCochains»,«rightQuotientCochains»,«includeQuotientCoefficients»,«projectQuotientCoefficients»)",
			By(
				ambient[0],
				ambient[1],
				ambient[2],
				ambient[3],
				ambient[4],
				At(inflationRestrictionExactCochainRows, R, G, M, act, P, β, N, γ, H, i, p)))
		shortExact := a.Conjuncts(
			rows,
			"the ambient short exact row",
			"the subgroup short exact row",
			"the quotient short exact row")
		leftG, middleG, rightG :=
			a.Term("«leftGroupCochains»"), a.Term("«middleGroupCochains»"), a.Term("«rightGroupCochains»")
		leftH, middleH, rightH :=
			a.Term("«leftSubgroupCochains»"),
			a.Term("«middleSubgroupCochains»"),
			a.Term("«rightSubgroupCochains»")
		leftQ, middleQ, rightQ :=
			a.Term("«leftQuotientCochains»"),
			a.Term("«middleQuotientCochains»"),
			a.Term("«rightQuotientCochains»")
		include, project := a.Term("«includeCoefficients»"), a.Term("«projectCoefficients»")
		includeQ, projectQ :=
			a.Term("«includeQuotientCoefficients»"), a.Term("«projectQuotientCoefficients»")
		ambientCohomology := a.Have(
			"the ambient connecting map is a bijection",
			"image(«groupConnecting»,cohomology(«rightGroupCochains»,n))=cohomology(«leftGroupCochains»,n+1) ∧ "+
				"injective_on(cohomology(«rightGroupCochains»,n),«groupConnecting»)",
			By(
				shortExact[0],
				ambient[5],
				ambient[6],
				a.Unfolded(
					GroupPremises(
						shortExact[0],
						At(cohomology_long_exact.CoconnectingOnto, R, leftG, middleG, rightG, include, project, n)),
					cochain_complex.CochainExactAtDef),
				a.Unfolded(
					GroupPremises(
						shortExact[0],
						At(cohomology_long_exact.CoconnectingInjective, R, leftG, middleG, rightG, include, project, n)),
					cochain_complex.CochainExactAtDef)))
		subgroupCohomology := a.Have(
			"the subgroup connecting map is injective and carries zero to zero",
			"injective_on(cohomology(«rightSubgroupCochains»,n),«subgroupConnecting») ∧ "+
				"«subgroupConnecting»(coboundaries(«rightSubgroupCochains»,n))=coboundaries( "+
				"    «leftSubgroupCochains»,n+1) ∧ "+
				"coboundaries(«rightSubgroupCochains»,n)∈cohomology(«rightSubgroupCochains»,n)",
			By(
				shortExact[1],
				ambient[7],
				a.Unfolded(
					GroupPremises(
						shortExact[1],
						At(cohomology_long_exact.CoconnectingInjective, R, leftH, middleH, rightH, include, project, n)),
					cochain_complex.CochainExactAtDef),
				At(cohomology_long_exact.CoconnectingZero, R, leftH, middleH, rightH, include, project, n),
				cohomology_long_exact.ShortExactCochainQuotientComplex.Read(shortExact[1]),
				At(cochain_complex.CohomologyZeroClass, R, rightH, n)))
		quotientCohomology := a.Have(
			"the quotient connecting map is onto",
			"image(«quotientConnecting»,cohomology(«rightQuotientCochains»,n))=cohomology( "+
				"    «leftQuotientCochains»,n+1)",
			By(
				shortExact[2],
				ambient[8],
				a.Unfolded(
					GroupPremises(
						shortExact[2],
						At(cohomology_long_exact.CoconnectingOnto, R, leftQ, middleQ, rightQ, includeQ, projectQ, n)),
					cochain_complex.CochainExactAtDef)))
		squares := a.Have(
			"the connecting maps commute with inflation and restriction",
			"(∀s:set((num→set(C))→E). "+
				"    s∈cohomology(«rightQuotientCochains»,n) ⇒ "+
				"    «lowerInflation»(«quotientConnecting»(s))=«groupConnecting»(«upperInflation»(s))) ∧ "+
				"(∀s:set((num→C)→E). "+
				"    s∈cohomology(«rightGroupCochains»,n) ⇒ "+
				"    «lowerRestriction»(«groupConnecting»(s))=«subgroupConnecting»(«upperRestriction»(s)))",
			By(
				ambient[0],
				ambient[1],
				ambient[2],
				ambient[3],
				ambient[4],
				At(inflationRestrictionConnectingSquares, R, G, M, act, P, β, N, γ, H, i, p, n)))
		restriction := a.Have(
			"restriction is a cochain map on the quotient coefficients",
			"cochain_map(R,«rightGroupCochains»,«rightSubgroupCochains»,«restrictRight»)",
			By(
				group_module.GroupModuleHomTarget.Read(ambient[1]),
				group.NormalSubgroupSubgroup.Read(ambient[3]),
				At(group_cohomology.SubgroupRestrictionCochainMap, R, G, N, γ, H)))
		preserves := a.Have(
			"restriction takes cohomology classes to cohomology classes",
			Statement{
				Binders: "∀s:set((num → C) → E).",
				Hypotheses: []string{
					"s ∈ cohomology(«rightGroupCochains», n)",
				},
				Conclusion: "«upperRestriction»(s) ∈ cohomology(«rightSubgroupCochains», n)",
			},
			Derive(func(b *Argument) {
				s := b.FixAs[Set[Fun[Fun[Nat, C], E]]]("s")
				in := b.Assume()
				b.Show(
					"apply the cochain map to a representative",
					By(
						in,
						restriction,
						cohomology_long_exact.ShortExactCochainQuotientComplex.Read(shortExact[0]),
						cohomology_long_exact.ShortExactCochainQuotientComplex.Read(shortExact[1]),
						At(
							cochain_complex.CohomologyMapClass,
							R,
							b.Term("«rightGroupCochains»"),
							b.Term("«rightSubgroupCochains»"),
							b.Term("«restrictRight»"),
							n,
							s)))
			}))
		a.Show(
			"transport exactness along the three connecting bijections",
			By(
				ambient[9],
				ambient[10],
				ambientCohomology,
				subgroupCohomology,
				quotientCohomology,
				squares,
				preserves,
				At(
					module_homomorphism.ExactAcrossBijections,
					a.Term("cohomology(«rightQuotientCochains»,n)"),
					a.Term("cohomology(«rightGroupCochains»,n)"),
					a.Term("cohomology(«rightSubgroupCochains»,n)"),
					a.Term("cohomology(«leftQuotientCochains»,n+1)"),
					a.Term("cohomology(«leftGroupCochains»,n+1)"),
					a.Term("coboundaries(«rightSubgroupCochains»,n)"),
					a.Term("coboundaries(«leftSubgroupCochains»,n+1)"),
					a.Term("«upperInflation»"),
					a.Term("«upperRestriction»"),
					a.Term("«lowerInflation»"),
					a.Term("«lowerRestriction»"),
					a.Term("«quotientConnecting»"),
					a.Term("«groupConnecting»"),
					a.Term("«subgroupConnecting»"))))
	}),
})}
