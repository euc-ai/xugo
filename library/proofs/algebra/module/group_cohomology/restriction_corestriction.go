// restriction_corestriction.go — the index of a subgroup H of finite
// index kills the cocycles whose restriction to H is a coboundary, by
// dimension shifting: the bound holds in degree zero, where a cocycle
// restricting to zero is zero, passes from degree n to n + 1 along a short
// exact sequence 0 → M → P → P/M → 0 with P acyclic for G and for H, and
// passes back to M from a split embedding into a module on one host type.
// At the trivial subgroup, whose cohomology vanishes in positive degrees,
// it is the order bound.

package group_cohomology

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
	"github.com/euc-ai/xugo/library/proofs/algebra/module/group_module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// restrictionInDegreeZero — a 0-cochain whose restriction to a subgroup is
// a coboundary is zero: G and the subgroup have the same one 0-tuple, so
// restriction keeps a 0-cochain, and the only 0-coboundary is zero.
var restrictionInDegreeZero = restrictionInDegreeZeroThm{family.Add(registry.ProofEntry{
	Name: "restrictionInDegreeZero",
	Key:  "prop_238dbb025998d076",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). " +
			"∀G:group_ops(C). " +
			"∀M:module_ops(A, B). " +
			"∀act:(C → B → B). " +
			"∀H:set(C). " +
			"∀c:((num → C) → B).",
		Hypotheses: []string{
			"c ∈ cocycles(«cochains», 0)",
			"«restriction»(M, 0, c) ∈ coboundaries(«subgroupCochains», 0)",
		},
		Conclusion: "c = «cochains».zero",
		Abbrev: Abbrev{
			{Name: "cochains", Text: "group_cochain_complex(R, G, M, act)"},
			{Name: "subgroupCochains", Text: "group_cochain_complex(R, restrict_group(G, H), M, act)"},
			{Name: "restriction", Text: "λN:module_ops(A, B). λk:num. " +
				"    group_cochain_pullback(restrict_group(G, H), N, λx:C. x, k)"},
		},
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		G *Expr[GroupOps[C]],
		M *Expr[ModuleOps[A, B]],
		act *Arrow2[C, B, B],
		H *Expr[Set[C]],
		c *Arrow[Fun[Nat, C], B],
		cocycle, restricted Fact,
	) {
		subgroupTuples := a.Have(
			"the only 0-tuple of the subgroup is the identity sequence of G",
			"group_tuples(restrict_group(G, H), 0) = {λj:num. G.one}",
			By(
				GroupTuplesZero.At(a.TermAs[GroupOps[C]]("restrict_group(G, H)")),
				group.RestrictGroupDef.At(G, H)))
		terms := a.Have(
			"the 0-cochains are the functions supported on the identity sequence",
			"«cochains».terms(0) = fun_module(M.zero, M.carrier, {λj:num. G.one})",
			By(Normalized, GroupCochainComplexDef, chain_complex.ComplexTermsDef, GroupTuplesZero.At(G)))
		supported := a.Have(
			"c is supported on the identity sequence",
			"c ∈ fun_module(M.zero, M.carrier, {λj:num. G.one})",
			BySets(
				cocycle,
				terms,
				cochain_complex.CocyclesDef.At(
					a.TermAs[ComplexOps[A, Fun[Fun[Nat, C], B]]]("«cochains»"), a.TermAs[Nat]("0"))))
		kept := a.Have(
			"restriction keeps a 0-cochain",
			"«restriction»(M, 0, c) = c",
			Derive(func(b *Argument) {
				b.Do(Funext())
				b.FixAs[Fun[Nat, C]]("t")
				b.Cases(b.Term("t ∈ group_tuples(restrict_group(G, H), 0)"))
				b.When(
					"on the identity sequence restriction reads c there",
					func(d *Argument, onTuple Fact) {
						d.Show(
							"the pullback along the identity map is c at t",
							Simp(Fwd(GroupCochainPullbackDef), Fwd(onTuple)),
							Basic())
					})
				b.Otherwise(
					"off the identity sequence both sides are zero",
					func(d *Argument, offTuple Fact) {
						d.Show(
							"c vanishes off its support",
							Simp(Fwd(GroupCochainPullbackDef), Fwd(offTuple)),
							BySets(
								offTuple,
								subgroupTuples,
								supported,
								function_module.FunModuleDef.At(
									d.TermAs[B]("M.zero"),
									d.TermAs[Set[B]]("M.carrier"),
									d.TermAs[Set[Fun[Nat, C]]]("{λj:num. G.one}"))))
					})
			}))
		onlyZero := a.Have(
			"the only 0-coboundary of the subgroup is its zero",
			"coboundaries(«subgroupCochains», 0) = {«subgroupCochains».zero}",
			By(cochain_complex.CoboundariesDef.At(
				a.TermAs[ComplexOps[A, Fun[Fun[Nat, C], B]]]("«subgroupCochains»"), a.TermAs[Nat]("0"))))
		sameZero := a.Have(
			"the two complexes have the same zero cochain",
			"«subgroupCochains».zero = «cochains».zero",
			By(GroupCochainComplexDef, chain_complex.ComplexZeroDef))
		a.Show(
			"c is its own restriction, a 0-coboundary, so it is zero",
			By(kept, restricted, onlyZero, sameZero, set_basic.InSing))
	}),
})}

// restrictionGroupStep — one step of dimension shifting for the index
// bound: for a short exact sequence 0 → M → P → N → 0 of modules of G with
// P acyclic for G in degree n + 1 (and for H in degree n when n is
// positive), the bound for N in degree n gives the bound for M in degree
// n + 1. In degree zero the norm over a transversal stands in for the
// bound for N.
var restrictionGroupStep = restrictionGroupStepThm{family.Add(registry.ProofEntry{
	Name: "restrictionGroupStep",
	Key:  "prop_abe119f44eaaaeda",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). " +
			"∀G:group_ops(C). " +
			"∀H:set(C). " +
			"∀M:module_ops(A, B). " +
			"∀act:(C → B → B). " +
			"∀P:module_ops(A, D). " +
			"∀α:(C → D → D). " +
			"∀N:module_ops(A, E). " +
			"∀β:(C → E → E). " +
			"∀i:(B → D). " +
			"∀p:(D → E). " +
			"∀n:num. " +
			"∀c:((num → C) → B).",
		Hypotheses: []string{
			"subgroup(G, H)",
			"finite(left_cosets(G.mul, G.carrier, H))",
			"group_module_homomorphism(R, G, M, act, P, α, i)",
			"group_module_homomorphism(R, G, P, α, N, β, p)",
			"short_exact_modules(R, M, P, N, i, p)",
			"cocycles(«middleCochains», n + 1) = coboundaries(«middleCochains», n + 1)",
			"n ≠ 0 ⇒ cocycles(«subgroupMiddle», n) = coboundaries(«subgroupMiddle», n)",
			"n ≠ 0 ⇒ " +
				"∀w:((num → C) → E). " +
				"    w ∈ cocycles(«quotientCochains», n) ∧ " +
				"    «restriction»(N, n, w) ∈ coboundaries(«subgroupQuotient», n) ⇒ " +
				"    monoid_pow(«quotientCochains».add, «quotientCochains».zero, w, «index») ∈ " +
				"    coboundaries(«quotientCochains», n)",
			"c ∈ cocycles(«sourceCochains», n + 1)",
			"«restriction»(M, n + 1, c) ∈ coboundaries(«subgroupSource», n + 1)",
		},
		Conclusion: "monoid_pow(«sourceCochains».add, «sourceCochains».zero, c, «index») ∈ " +
			"coboundaries(«sourceCochains», n + 1)",
		Abbrev: Abbrev{
			{Name: "sourceCochains", Text: "group_cochain_complex(R, G, M, act)"},
			{Name: "middleCochains", Text: "group_cochain_complex(R, G, P, α)"},
			{Name: "quotientCochains", Text: "group_cochain_complex(R, G, N, β)"},
			{Name: "subgroupSource", Text: "group_cochain_complex(R, restrict_group(G, H), M, act)"},
			{Name: "subgroupMiddle", Text: "group_cochain_complex(R, restrict_group(G, H), P, α)"},
			{Name: "subgroupQuotient", Text: "group_cochain_complex(R, restrict_group(G, H), N, β)"},
			{Name: "restriction", Text: "λN:module_ops(A, B). λk:num. " +
				"    group_cochain_pullback(restrict_group(G, H), N, λx:C. x, k)"},
			{Name: "index", Text: "card(left_cosets(G.mul, G.carrier, H))"},
			{Name: "include", Text: "λk:num. λu:((num → C) → B). λt:(num → C). i(u(t))"},
			{Name: "project", Text: "λk:num. λu:((num → C) → D). λt:(num → C). p(u(t))"},
		},
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		G *Expr[GroupOps[C]],
		H *Expr[Set[C]],
		M *Expr[ModuleOps[A, B]],
		act *Arrow2[C, B, B],
		P *Expr[ModuleOps[A, D]],
		α *Arrow2[C, D, D],
		N *Expr[ModuleOps[A, E]],
		β *Arrow2[C, E, E],
		i *Arrow[B, D],
		p *Arrow[D, E],
		n *Expr[Nat],
		c *Arrow[Fun[Nat, C], B],
		subgroup, finiteIndex, include, project, exact Fact,
		middleAcyclic, subgroupMiddleAcyclic, quotientBound, cocycle, restricted Fact,
	) {
		sequence := a.Unfolded(exact, module_homomorphism.ShortExactModules)
		restrictedGroup := a.TermAs[GroupOps[C]]("restrict_group(G, H)")
		next := a.TermAs[Nat]("n + 1")
		includeCochains := a.TermAs[Fun3[Nat, Fun[Fun[Nat, C], B], Fun[Nat, C], D]]("«include»")
		projectCochains := a.TermAs[Fun3[Nat, Fun[Fun[Nat, C], D], Fun[Nat, C], E]]("«project»")
		ambientRow := a.Have(
			"0 → M → P → N → 0 gives a short exact sequence of the cochains of G",
			"short_exact_cochain_complexes(R, "+
				"    «sourceCochains», "+
				"    «middleCochains», "+
				"    «quotientCochains», "+
				"    «include», "+
				"    «project»)",
			By(include, project, sequence, GroupCohomologyLongExact.At(R, G, M, act, P, α, N, β, i, p)))
		subgroupInclude := a.Have(
			"i is a homomorphism of modules of H",
			"group_module_homomorphism(R, restrict_group(G, H), M, act, P, α, i)",
			By(include, subgroup, group_module.GroupModuleHomRestrict.At(R, G, M, act, P, α, i, H)))
		subgroupProject := a.Have(
			"p is a homomorphism of modules of H",
			"group_module_homomorphism(R, restrict_group(G, H), P, α, N, β, p)",
			By(project, subgroup, group_module.GroupModuleHomRestrict.At(R, G, P, α, N, β, p, H)))
		subgroupRow := a.Have(
			"and a short exact sequence of the cochains of H",
			"short_exact_cochain_complexes(R, "+
				"    «subgroupSource», "+
				"    «subgroupMiddle», "+
				"    «subgroupQuotient», "+
				"    «include», "+
				"    «project»)",
			By(
				subgroupInclude,
				subgroupProject,
				sequence,
				GroupCohomologyLongExact.At(R, restrictedGroup, M, act, P, α, N, β, i, p)))
		middleRestriction := a.Have(
			"restriction to H is a map of the cochains of P",
			"cochain_map(R, «middleCochains», «subgroupMiddle», «restriction»(P))",
			By(
				group_module.GroupModuleHomTarget.Read(include),
				subgroup,
				SubgroupRestrictionCochainMap.At(R, G, P, α, H)))
		includeSquare := a.Have(
			"restriction commutes with i at c",
			"«restriction»(P, n + 1, «include»(n + 1, c)) = «include»(n + 1, «restriction»(M, n + 1, c))",
			By(
				group_module.GroupModuleHomLinear.Read(include),
				module_homomorphism.HomZero.At(R, M, P, i),
				restrictionCoefficientSquare.At(G, M, P, i, H, next, c)))
		projectSquare := a.Have(
			"and with p in degree n",
			Statement{
				Binders: "∀y:((num → C) → D).",
				Hypotheses: []string{
					"y ∈ «middleCochains».terms(n)",
				},
				Conclusion: "«project»(n, «restriction»(P, n, y)) = «restriction»(N, n, «project»(n, y))",
			},
			Derive(func(b *Argument) {
				y := b.FixAs[Fun[Fun[Nat, C], D]]("y")
				b.Assume()
				b.Show(
					"p sends the zero of P to the zero of N",
					By(
						group_module.GroupModuleHomLinear.Read(project),
						module_homomorphism.HomZero.At(R, P, N, p),
						restrictionCoefficientSquare.At(G, P, N, p, H, n, y)))
			}))
		bound := a.Have(
			"the index times a quotient cocycle whose restriction to H lifts itself lifts",
			Statement{
				Binders: "∀z:((num → C) → E).",
				Hypotheses: []string{
					"z ∈ cocycles(«quotientCochains», n)",
					"∃v:((num → C) → D). v ∈ cocycles(«subgroupMiddle», n) ∧ «project»(n, v) = «restriction»(N, n, z)",
				},
				Conclusion: "∃y:((num → C) → D). " +
					"    y ∈ cocycles(«middleCochains», n) ∧ " +
					"    «project»(n, y) = monoid_pow(«quotientCochains».add, «quotientCochains».zero, z, «index»)",
			},
			Derive(func(b *Argument) {
				z := b.FixAs[Fun[Fun[Nat, C], E]]("z")
				given := b.Assume()
				parts := b.Conjuncts(
					given,
					"z is an n-cocycle of N",
					"its restriction to H is the projection of an n-cocycle of H in P")
				v, lifting := b.UnpackAs[Fun[Fun[Nat, C], D]](parts[1], "v")
				b.Cases(b.Term("n = 0"))
				b.When(
					"in degree zero the norm over a transversal of H lifts the index times z",
					func(d *Argument, isZero Fact) {
						d.Show(
							"the degree-zero transfer",
							By(
								isZero,
								project,
								subgroup,
								finiteIndex,
								parts[0],
								lifting,
								zeroDegreeNormLift.At(R, G, P, α, N, β, p, H, z, v)))
					})
				b.Otherwise(
					"in positive degree the restriction of z is a coboundary, where the bound for N applies",
					func(d *Argument, positive Fact) {
						subgroupMiddleComplex := cohomology_long_exact.ShortExactCochainMiddleComplex.Read(subgroupRow)
						vParts := d.Conjuncts(
							lifting,
							"v is an n-cocycle of H in P",
							"p carries v to the restriction of z")
						vBoundary := d.Have(
							"v is a coboundary, P being acyclic for H in degree n",
							"v ∈ coboundaries(«subgroupMiddle», n)",
							By(positive, subgroupMiddleAcyclic, vParts[0]))
						zRestricted := d.Have(
							"so the restriction of z, its image under p, is a coboundary of H in N",
							"«restriction»(N, n, z) ∈ coboundaries(«subgroupQuotient», n)",
							By(
								vBoundary,
								vParts[1],
								cohomology_long_exact.ShortExactCochainQuotientComplex.Read(subgroupRow),
								cohomology_long_exact.ShortExactCochainProjectionMap.Read(subgroupRow),
								cochain_complex.CochainMapCocycles.Read(subgroupMiddleComplex).At(
									d.TermAs[ComplexOps[A, Fun[Fun[Nat, C], E]]]("«subgroupQuotient»"), projectCochains, n)))
						killed := d.Have(
							"the bound for N kills the index times z",
							"monoid_pow(«quotientCochains».add, «quotientCochains».zero, z, «index») ∈ "+
								"coboundaries(«quotientCochains», n)",
							By(positive, quotientBound, parts[0], zRestricted))
						y, lift := d.ObtainAs[Fun[Fun[Nat, C], D]](
							"a coboundary of N lifts to a coboundary of P",
							"∃y:((num → C) → D). "+
								"    y ∈ coboundaries(«middleCochains», n) ∧ "+
								"    «project»(n, y) = monoid_pow(«quotientCochains».add, «quotientCochains».zero, z, «index»)",
							By(
								ambientRow,
								killed,
								cohomology_long_exact.ShortExactCochainProjectionMap.Read(ambientRow),
								cohomology_long_exact.ShortExactCochainDegreewise.Read(ambientRow),
								chain_complex.ExactComplexesDef,
								cochain_complex.CoboundaryLift.At(
									R,
									d.TermAs[ComplexOps[A, Fun[Fun[Nat, C], D]]]("«middleCochains»"),
									d.TermAs[ComplexOps[A, Fun[Fun[Nat, C], E]]]("«quotientCochains»"),
									projectCochains,
									n,
									d.TermAs[Fun[Fun[Nat, C], E]](
										"monoid_pow(«quotientCochains».add, «quotientCochains».zero, z, «index»)"))))
						d.Take(y)
						d.Show(
							"a coboundary is a cocycle",
							BySets(
								lift,
								cochain_complex.CoboundariesSubsetCocycles.Read(
									cohomology_long_exact.ShortExactCochainMiddleComplex.Read(ambientRow)).At(n)))
					})
			}))
		a.Show(
			"dimension shifting along the two rows carries the bound down to M",
			By(
				ambientRow,
				subgroupRow,
				middleRestriction,
				includeSquare,
				projectSquare,
				middleAcyclic,
				bound,
				cocycle,
				restricted,
				a.Unfolded(cohomology_long_exact.DimensionShiftMultiple.At(
					R,
					a.TermAs[ComplexOps[A, Fun[Fun[Nat, C], B]]]("«sourceCochains»"),
					a.TermAs[ComplexOps[A, Fun[Fun[Nat, C], D]]]("«middleCochains»"),
					a.TermAs[ComplexOps[A, Fun[Fun[Nat, C], E]]]("«quotientCochains»"),
					includeCochains,
					projectCochains,
					a.TermAs[ComplexOps[A, Fun[Fun[Nat, C], B]]]("«subgroupSource»"),
					a.TermAs[ComplexOps[A, Fun[Fun[Nat, C], D]]]("«subgroupMiddle»"),
					a.TermAs[ComplexOps[A, Fun[Fun[Nat, C], E]]]("«subgroupQuotient»"),
					includeCochains,
					projectCochains,
					a.TermAs[Fun3[Nat, Fun[Fun[Nat, C], B], Fun[Nat, C], B]]("«restriction»(M)"),
					a.TermAs[Fun3[Nat, Fun[Fun[Nat, C], D], Fun[Nat, C], D]]("«restriction»(P)"),
					a.TermAs[Fun3[Nat, Fun[Fun[Nat, C], E], Fun[Nat, C], E]]("«restriction»(N)"),
					n,
					a.TermAs[Nat]("«index»"),
					c), cochain_complex.CochainExactAtDef)))
	}),
})}

// restrictionFixedHost — when every module of G on one host type embeds,
// with a linear retraction, into a module of the same type that has no
// cohomology in positive degrees for G and for H, the index of H kills in
// every degree the cocycles whose restriction to H is a coboundary.
var restrictionFixedHost = restrictionFixedHostThm{family.Add(registry.ProofEntry{
	Name: "restrictionFixedHost",
	Key:  "prop_ee0335f47a58ba2a",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). " +
			"∀G:group_ops(C). " +
			"∀H:set(C). " +
			"∀n:num. " +
			"∀M:module_ops(A, B). " +
			"∀act:(C → B → B). " +
			"∀c:((num → C) → B).",
		Hypotheses: []string{
			"subgroup(G, H)",
			"finite(left_cosets(G.mul, G.carrier, H))",
			"∀N:module_ops(A, B). ∀β:(C → B → B). " +
				"    group_module(R, G, N, β) ⇒ " +
				"    ∃P:module_ops(A, B). ∃α:(C → B → B). ∃i e:(B → B). " +
				"        group_module_homomorphism(R, G, N, β, P, α, i) ∧ " +
				"        module_homomorphism(R, P, N, e) ∧ " +
				"        (∀u:B. u ∈ N.carrier ⇒ e(i(u)) = u) ∧ " +
				"        (∀k:num. " +
				"            cocycles(group_cochain_complex(R, G, P, α), k + 1) = " +
				"            coboundaries(group_cochain_complex(R, G, P, α), k + 1) ∧ " +
				"            cocycles(group_cochain_complex(R, restrict_group(G, H), P, α), k + 1) = " +
				"            coboundaries(group_cochain_complex(R, restrict_group(G, H), P, α), k + 1))",
			"group_module(R, G, M, act)",
			"c ∈ cocycles(group_cochain_complex(R, G, M, act), n)",
			"group_cochain_pullback(restrict_group(G, H), M, λx:C. x, n, c) ∈ " +
				"coboundaries(group_cochain_complex(R, restrict_group(G, H), M, act), n)",
		},
		Conclusion: "monoid_pow(group_cochain_complex(R, G, M, act).add, " +
			"    group_cochain_complex(R, G, M, act).zero, " +
			"    c, " +
			"    card(left_cosets(G.mul, G.carrier, H))) ∈ " +
			"coboundaries(group_cochain_complex(R, G, M, act), n)",
		Abbrev: Abbrev{
			{Name: "restrictionKills", Text: "λM:module_ops(A, B). " +
				"λact:(C → B → B). " +
				"λn:num. " +
				"∀c:((num → C) → B). " +
				"    c ∈ cocycles(group_cochain_complex(R, G, M, act), n) ∧ " +
				"    group_cochain_pullback(restrict_group(G, H), M, λx:C. x, n, c) ∈ " +
				"    coboundaries(group_cochain_complex(R, restrict_group(G, H), M, act), n) ⇒ " +
				"    monoid_pow(group_cochain_complex(R, G, M, act).add, " +
				"        group_cochain_complex(R, G, M, act).zero, " +
				"        c, " +
				"        card(left_cosets(G.mul, G.carrier, H))) ∈ " +
				"    coboundaries(group_cochain_complex(R, G, M, act), n)"},
			{Name: "complement", Text: "restrict_module(P, group_kernel(M.zero, P.carrier, e))"},
			{Name: "project", Text: "λx:B. P.add(x, P.neg(i(e(x))))"},
			{Name: "projectedAction", Text: "λg:C. λz:B. «project»(α(g, z))"},
		},
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		G *Expr[GroupOps[C]],
		H *Expr[Set[C]],
		subgroup, finiteIndex, splits Fact,
	) {
		a.Induct("n")
		a.Base(
			"in degree zero a cocycle whose restriction is a coboundary is zero",
			func(b *Argument) {
				M := b.FixAs[ModuleOps[A, B]]("M")
				act := b.FixAs[Fun2[C, B, B]]("act")
				c := b.FixAs[Fun[Fun[Nat, C], B]]("c")
				given := b.Conjuncts(
					b.Assume(),
					"G acts on M",
					"c is a 0-cocycle",
					"its restriction is a 0-coboundary")
				acts, parts := given[0], given[1:]
				zero := b.Have(
					"c is zero",
					"c = group_cochain_complex(R, G, M, act).zero",
					By(parts[0], parts[1], restrictionInDegreeZero.At(R, G, M, act, H, c)))
				complex := b.Have(
					"the cochains of G form a complex",
					"cochain_complex(R, group_cochain_complex(R, G, M, act))",
					By(acts, GroupCochainComplex.At(R, G, M, act)))
				degreeZero := b.Have(
					"the 0-cochains form a module",
					"module_on(R, complex_module(group_cochain_complex(R, G, M, act), 0))",
					By(cochain_complex.CochainModules.Read(complex).At(b.TermAs[Nat]("0"))))
				additive := module.AddGroupOn.Read(degreeZero)
				cochains := b.TermAs[ComplexOps[A, Fun[Fun[Nat, C], B]]]("group_cochain_complex(R, G, M, act)")
				multiple := b.Have(
					"every multiple of zero is zero",
					"monoid_pow(group_cochain_complex(R, G, M, act).add, "+
						"    group_cochain_complex(R, G, M, act).zero, "+
						"    c, "+
						"    card(left_cosets(G.mul, G.carrier, H))) = "+
						"group_cochain_complex(R, G, M, act).zero",
					By(
						zero,
						group.OnePow.Read(additive).At(b.TermAs[Nat]("card(left_cosets(G.mul, G.carrier, H))")),
						module_record.ModuleAdditiveGroupDef,
						chain_complex.ComplexModuleDef.At(cochains, b.TermAs[Nat]("0"))))
				b.Show(
					"zero is the one 0-coboundary",
					By(multiple, cochain_complex.CoboundariesDef.At(cochains, b.TermAs[Nat]("0")), set_basic.InSing))
			})
		a.Step(
			"a split embedding into a module acyclic for G and H shifts the degree by one",
			func(b *Argument, ih Fact) {
				n := b.TermAs[Nat]("n")
				M := b.FixAs[ModuleOps[A, B]]("M")
				act := b.FixAs[Fun2[C, B, B]]("act")
				c := b.FixAs[Fun[Fun[Nat, C], B]]("c")
				given := b.Conjuncts(
					b.Simplified(b.Assume(), Fwd(nat_arith.Add1)),
					"G acts on M",
					"c is a cocycle of degree n + 1",
					"its restriction is a coboundary")
				acts := given[0]
				P, α, i, e, split := b.Unpack4As[ModuleOps[A, B], Fun2[C, B, B], Fun[B, B], Fun[B, B]](
					GroupPremises(acts, splits.At(M, act)),
					"P",
					"α",
					"i",
					"e")
				parts := b.Conjuncts(
					split,
					"i embeds M equivariantly into P",
					"e is linear",
					"e retracts i",
					"P has no cohomology in positive degrees for G and for H")
				sequence := b.Conjuncts(
					GroupPremises(
						parts[0], parts[1], parts[2], group_module.SplitGroupModuleProjection.At(R, G, M, P, act, α, i, e)),
					"the projection onto the complement of M is equivariant",
					"i is injective",
					"the sequence is exact at P",
					"the projection is onto the complement")
				quotientModule := group_module.GroupModuleHomTarget.Read(sequence[0])
				exact := b.Have(
					"so 0 → M → P → P/M → 0 is short exact",
					"short_exact_modules(R, M, P, «complement», i, «project»)",
					module_homomorphism.ShortExactModules.Intro(By(
						group_module.GroupModuleHomLinear.Read(parts[0]),
						group_module.GroupModuleHomLinear.Read(sequence[0]),
						sequence[1],
						sequence[2],
						sequence[3])))
				acyclicG := b.Have(
					"P has no cohomology for G in degree n + 1",
					"cocycles(group_cochain_complex(R, G, P, α), n + 1) = "+
						"coboundaries(group_cochain_complex(R, G, P, α), n + 1)",
					By(parts[3].At(n)))
				acyclicH := b.Have(
					"P has no cohomology for H in degree n when n is positive",
					Statement{
						Hypotheses: []string{
							"n ≠ 0",
						},
						Conclusion: "cocycles(group_cochain_complex(R, restrict_group(G, H), P, α), n) = " +
							"coboundaries(group_cochain_complex(R, restrict_group(G, H), P, α), n)",
					},
					By(Normalized, parts[3], nat_arith.NonzeroIsSucc))
				complementBound := b.Have(
					"the bound in degree n holds for the complement",
					"n ≠ 0 ⇒ «restrictionKills»(«complement», «projectedAction», n)",
					By(
						quotientModule,
						ih.At(b.TermAs[ModuleOps[A, B]]("«complement»"), b.TermAs[Fun2[C, B, B]]("«projectedAction»"))))
				b.Show(
					"the sequence 0 → M → P → P/M → 0 shifts the bound from the complement to M",
					Simp(Fwd(nat_arith.Add1)),
					By(
						subgroup,
						finiteIndex,
						parts[0],
						sequence[0],
						exact,
						acyclicG,
						acyclicH,
						complementBound,
						given[1],
						given[2],
						restrictionGroupStep.At(
							R,
							G,
							H,
							M,
							act,
							P,
							α,
							b.TermAs[ModuleOps[A, B]]("«complement»"),
							b.TermAs[Fun2[C, B, B]]("«projectedAction»"),
							i,
							b.TermAs[Fun[B, B]]("«project»"),
							n,
							c)))
			})
	}),
})}

// restrictionFromRetract — the index bound passes to a retract: when M
// maps equivariantly into N by f with an equivariant retraction g, and the
// index of H kills every cocycle of N whose restriction to H is a
// coboundary, it kills such cocycles of M too, carried there by f and back
// by g.
var restrictionFromRetract = restrictionFromRetractThm{family.Add(registry.ProofEntry{
	Name: "restrictionFromRetract",
	Key:  "prop_c7faf042108d273a",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). " +
			"∀G:group_ops(C). " +
			"∀M:module_ops(A, B). " +
			"∀act:(C → B → B). " +
			"∀N:module_ops(A, D). " +
			"∀β:(C → D → D). " +
			"∀f:(B → D). " +
			"∀g:(D → B). " +
			"∀H:set(C). " +
			"∀n:num. " +
			"∀c:((num → C) → B).",
		Hypotheses: []string{
			"group_module_homomorphism(R, G, M, act, N, β, f)",
			"group_module_homomorphism(R, G, N, β, M, act, g)",
			"∀u:B. u ∈ M.carrier ⇒ g(f(u)) = u",
			"subgroup(G, H)",
			"∀w:((num → C) → D). " +
				"    w ∈ cocycles(«targetCochains», n) ∧ " +
				"    «restriction»(N, n, w) ∈ coboundaries(«subgroupTarget», n) ⇒ " +
				"    monoid_pow(«targetCochains».add, «targetCochains».zero, w, «index») ∈ " +
				"    coboundaries(«targetCochains», n)",
			"c ∈ cocycles(«sourceCochains», n)",
			"«restriction»(M, n, c) ∈ coboundaries(«subgroupSource», n)",
		},
		Conclusion: "monoid_pow(«sourceCochains».add, «sourceCochains».zero, c, «index») ∈ " +
			"coboundaries(«sourceCochains», n)",
		Abbrev: Abbrev{
			{Name: "sourceCochains", Text: "group_cochain_complex(R, G, M, act)"},
			{Name: "targetCochains", Text: "group_cochain_complex(R, G, N, β)"},
			{Name: "subgroupSource", Text: "group_cochain_complex(R, restrict_group(G, H), M, act)"},
			{Name: "subgroupTarget", Text: "group_cochain_complex(R, restrict_group(G, H), N, β)"},
			{Name: "restriction", Text: "λN:module_ops(A, B). λk:num. " +
				"    group_cochain_pullback(restrict_group(G, H), N, λx:C. x, k)"},
			{Name: "index", Text: "card(left_cosets(G.mul, G.carrier, H))"},
			{Name: "pushed", Text: "λt:(num → C). f(c(t))"},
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
		g *Arrow[D, B],
		H *Expr[Set[C]],
		n *Expr[Nat],
		c *Arrow[Fun[Nat, C], B],
		include, retract, retracts, subgroup, bound, cocycle, restricted Fact,
	) {
		restrictedGroup := a.TermAs[GroupOps[C]]("restrict_group(G, H)")
		sourceCochains := a.TermAs[ComplexOps[A, Fun[Fun[Nat, C], B]]]("«sourceCochains»")
		targetCochains := a.TermAs[ComplexOps[A, Fun[Fun[Nat, C], D]]]("«targetCochains»")
		pushForward := a.TermAs[Fun3[Nat, Fun[Fun[Nat, C], B], Fun[Nat, C], D]](
			"λk:num. λu:((num → C) → B). λt:(num → C). f(u(t))")
		pullBack := a.TermAs[Fun3[Nat, Fun[Fun[Nat, C], D], Fun[Nat, C], B]](
			"λk:num. λv:((num → C) → D). λt:(num → C). g(v(t))")
		pushed := a.TermAs[Fun[Fun[Nat, C], D]]("«pushed»")
		sourceComplex := a.Have(
			"the cochains of G in M form a complex",
			"cochain_complex(R, «sourceCochains»)",
			By(group_module.GroupModuleHomSource.Read(include), GroupCochainComplex.At(R, G, M, act)))
		targetComplex := a.Have(
			"the cochains of G in N form a complex",
			"cochain_complex(R, «targetCochains»)",
			By(group_module.GroupModuleHomTarget.Read(include), GroupCochainComplex.At(R, G, N, β)))
		subgroupInclude := a.Have(
			"f is a homomorphism of modules of H",
			"group_module_homomorphism(R, restrict_group(G, H), M, act, N, β, f)",
			By(include, subgroup, group_module.GroupModuleHomRestrict.At(R, G, M, act, N, β, f, H)))
		subgroupSourceComplex := a.Have(
			"the cochains of H in M form a complex",
			"cochain_complex(R, «subgroupSource»)",
			By(
				group_module.GroupModuleHomSource.Read(subgroupInclude),
				GroupCochainComplex.At(R, restrictedGroup, M, act)))
		subgroupTargetComplex := a.Have(
			"the cochains of H in N form a complex",
			"cochain_complex(R, «subgroupTarget»)",
			By(
				group_module.GroupModuleHomTarget.Read(subgroupInclude),
				GroupCochainComplex.At(R, restrictedGroup, N, β)))
		pushedCocycle := a.Have(
			"f carries c to a cocycle of N",
			"«pushed» ∈ cocycles(«targetCochains», n)",
			By(
				cocycle,
				targetComplex,
				include,
				GroupCoefficientCochainMap.At(R, G, M, act, N, β, f),
				cochain_complex.CochainMapCocycles.Read(sourceComplex).At(targetCochains, pushForward, n)))
		commutes := a.Have(
			"restriction to H commutes with f",
			"«restriction»(N, n, «pushed») = (λt:(num → C). f(«restriction»(M, n, c, t)))",
			By(
				group_module.GroupModuleHomLinear.Read(include),
				module_homomorphism.HomZero.At(R, M, N, f),
				restrictionCoefficientSquare.At(G, M, N, f, H, n, c)))
		pushedRestricted := a.Have(
			"so f∘c restricts to a coboundary of H",
			"«restriction»(N, n, «pushed») ∈ coboundaries(«subgroupTarget», n)",
			By(
				commutes,
				restricted,
				subgroupTargetComplex,
				subgroupInclude,
				GroupCoefficientCochainMap.At(R, restrictedGroup, M, act, N, β, f),
				cochain_complex.CochainMapCocycles.Read(subgroupSourceComplex).At(
					a.TermAs[ComplexOps[A, Fun[Fun[Nat, C], D]]]("«subgroupTarget»"), pushForward, n)))
		killed := a.Have(
			"the index kills f∘c",
			"monoid_pow(«targetCochains».add, «targetCochains».zero, «pushed», «index») ∈ "+
				"coboundaries(«targetCochains», n)",
			By(pushedCocycle, pushedRestricted, bound.At(pushed)))
		cochain := a.Have(
			"c is an n-cochain of M",
			"c ∈ fun_module(M.zero, M.carrier, group_tuples(G, n))",
			BySets(cocycle, cochain_complex.CocyclesDef.At(sourceCochains, n)))
		pushedCochain := a.Have(
			"f∘c is an n-cochain of N",
			"«pushed» ∈ «targetCochains».terms(n)",
			BySets(pushedCocycle, cochain_complex.CocyclesDef.At(targetCochains, n)))
		recovered := a.Have(
			"g undoes f on the values of c",
			"(λt:(num → C). g(f(c(t)))) = c",
			Derive(func(b *Argument) {
				b.Do(Funext())
				b.FixAs[Fun[Nat, C]]("t")
				b.Show(
					"c(t) lies in M, where g undoes f",
					BySets(
						retracts.At(b.TermAs[B]("c(t)")),
						cochain,
						function_module.FunModuleDef.At(
							b.TermAs[B]("M.zero"),
							b.TermAs[Set[B]]("M.carrier"),
							b.TermAs[Set[Fun[Nat, C]]]("group_tuples(G, n)"))))
			}))
		retractCochains := a.Have(
			"g induces a cochain map back",
			"cochain_map(R, "+
				"    «targetCochains», "+
				"    «sourceCochains», "+
				"    λk:num. λv:((num → C) → D). λt:(num → C). g(v(t)))",
			By(retract, GroupCoefficientCochainMap.At(R, G, N, β, M, act, g)))
		carried := a.Have(
			"g carries the index times f∘c to the index times c",
			"(λt:(num → C). "+
				"    g(monoid_pow(«targetCochains».add, «targetCochains».zero, «pushed», «index», t))) = "+
				"monoid_pow(«sourceCochains».add, «sourceCochains».zero, c, «index»)",
			By(
				pushedCochain,
				recovered,
				At(cochain_complex.CochainMapHom.Read(retractCochains), n),
				module_homomorphism.HomMultiple.At(
					R,
					a.TermAs[ModuleOps[A, Fun[Fun[Nat, C], D]]]("complex_module(«targetCochains», n)"),
					a.TermAs[ModuleOps[A, Fun[Fun[Nat, C], B]]]("complex_module(«sourceCochains», n)"),
					a.TermAs[Fun2[Fun[Fun[Nat, C], D], Fun[Nat, C], B]]("λv:((num → C) → D). λt:(num → C). g(v(t))"),
					pushed,
					a.TermAs[Nat]("«index»")),
				chain_complex.ComplexModuleDef.At(targetCochains, n),
				chain_complex.ComplexModuleDef.At(sourceCochains, n)))
		a.Show(
			"a cochain map carries coboundaries to coboundaries",
			By(
				killed,
				carried,
				sourceComplex,
				retractCochains,
				cochain_complex.CochainMapCocycles.Read(targetComplex).At(sourceCochains, pullBack, n)))
	}),
})}

// trivialGroupAcyclic — a group whose only member is its identity has no
// cohomology in positive degrees: each of its modules is a retract of its
// coinduced module, by evaluation at the identity.
var trivialGroupAcyclic = trivialGroupAcyclicThm{family.Add(registry.ProofEntry{
	Name: "trivialGroupAcyclic",
	Key:  "prop_2ecf59cc06a1a6de",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). ∀G:group_ops(C). ∀M:module_ops(A, B). ∀act:(C → B → B). ∀n:num.",
		Hypotheses: []string{
			"group_module(R, G, M, act)",
			"G.carrier = {G.one}",
			"0 < n",
		},
		Conclusion: "cocycles(«cochains», n) = coboundaries(«cochains», n)",
		Abbrev: Abbrev{
			{Name: "cochains", Text: "group_cochain_complex(R, G, M, act)"},
			{Name: "coinducedCochains", Text: "group_cochain_complex(R, " +
				"    G, " +
				"    function_module(M, G.carrier), " +
				"    coinduced_action(G, M))"},
			{Name: "embed", Text: "λx:B. λt:C. COND(t ∈ G.carrier, act(t, x), M.zero)"},
			{Name: "evaluate", Text: "λφ:(C → B). φ(G.one)"},
		},
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		G *Expr[GroupOps[C]],
		M *Expr[ModuleOps[A, B]],
		act *Arrow2[C, B, B],
		n *Expr[Nat],
		module, trivial, positive Fact,
	) {
		moduleOn := group_module.GroupModuleModule.Read(module)
		acting := group_module.GroupModuleAction.Read(module)
		groupOn := a.Have(
			"G is a group",
			"group_on(G)",
			By(group_action.ActingGroup.Read(acting)))
		one := a.Have(
			"the identity is a member of G",
			"G.one ∈ G.carrier",
			By(group.OneIn.Read(groupOn)))
		embedding := a.Have(
			"M embeds equivariantly into its coinduced module",
			"group_module_homomorphism(R, "+
				"    G, "+
				"    M, "+
				"    act, "+
				"    function_module(M, G.carrier), "+
				"    coinduced_action(G, M), "+
				"    «embed»)",
			By(module, CoinducedEmbedding.At(R, G, M, act)))
		coinduced := group_module.GroupModuleHomTarget.Read(embedding)
		acyclic := a.Have(
			"the coinduced module has no cohomology in degree n",
			"cocycles(«coinducedCochains», n) = coboundaries(«coinducedCochains», n)",
			By(groupOn, moduleOn, positive, CoinducedAcyclic.At(R, G, M)))
		evaluation := a.Have(
			"evaluation at the identity is linear",
			"module_homomorphism(R, function_module(M, G.carrier), M, «evaluate»)",
			By(
				moduleOn,
				function_module.FunctionModuleEvaluation.At(
					R, M, a.TermAs[Set[C]]("G.carrier"), a.TermAs[C]("G.one"))))
		equivariant := a.Have(
			"evaluation commutes with the action of the identity, the only member of G",
			Statement{
				Binders: "∀g:C. ∀φ:(C → B).",
				Hypotheses: []string{
					"g ∈ G.carrier",
					"φ ∈ function_module(M, G.carrier).carrier",
				},
				Conclusion: "«evaluate»(coinduced_action(G, M, g, φ)) = act(g, «evaluate»(φ))",
			},
			Derive(func(b *Argument) {
				b.FixAs[C]("g")
				φ := b.FixAs[Fun[C, B]]("φ")
				members := b.Assume()
				parts := b.Conjuncts(
					members,
					"g is a member of G",
					"φ is a coinduced cochain")
				isOne := b.Have(
					"g is the identity",
					"g = G.one",
					BySets(parts[0], trivial))
				value := b.Have(
					"φ(G.one) lies in M",
					"φ(G.one) ∈ M.carrier",
					By(parts[1], module_homomorphism.HomIn.Read(evaluation).At(b.MemberOf[on.Any](φ, parts[1]))))
				b.Show(
					"the identity acts trivially on both modules",
					By(
						Normalized,
						isOne,
						group_action.ActOne.Read(acting).At(b.MemberOf[on.Any](b.TermAs[B]("φ(G.one)"), value)),
						group_action.ActOne.Read(group_module.GroupModuleAction.Read(coinduced)).At(
							b.MemberOf[on.Any](φ, parts[1]))))
			}))
		retraction := a.Have(
			"evaluation is a homomorphism of modules of G",
			"group_module_homomorphism(R, "+
				"    G, "+
				"    function_module(M, G.carrier), "+
				"    coinduced_action(G, M), "+
				"    M, "+
				"    act, "+
				"    «evaluate»)",
			group_module.GroupModuleHomomorphismDef.Intro(By(coinduced, module, evaluation, equivariant)))
		retracts := a.Have(
			"evaluating the embedding at the identity gives back the point",
			"∀x:B. x ∈ M.carrier ⇒ «evaluate»(«embed»(x)) = x",
			Derive(func(b *Argument) {
				x := b.FixAs[B]("x")
				inM := b.Assume()
				b.Show(
					"the identity acts trivially",
					By(one, inM, group_action.ActOne.Read(acting).At(b.MemberOf[on.Any](x, inM))))
			}))
		a.Show(
			"M is a retract of its acyclic coinduced module",
			By(
				retraction,
				embedding,
				retracts,
				acyclic,
				SplitCoefficientAcyclicity.At(
					R,
					G,
					a.TermAs[ModuleOps[A, Fun[C, B]]]("function_module(M, G.carrier)"),
					M,
					a.TermAs[Fun2[C, Fun[C, B], Fun[C, B]]]("coinduced_action(G, M)"),
					act,
					a.TermAs[Fun[Fun[C, B], B]]("«evaluate»"),
					a.TermAs[Fun[B, Fun[C, B]]]("«embed»"),
					n)))
	}),
})}

// restrictionFiniteOrder — for a finite group the index bound at the
// trivial subgroup is the order bound: there the index is the order of the
// group, and the restriction of a cocycle of positive degree is a
// coboundary.
var restrictionFiniteOrder = restrictionFiniteOrderThm{family.Add(registry.ProofEntry{
	Name: "restrictionFiniteOrder",
	Key:  "prop_4e85a2dae26c7bc4",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). " +
			"∀G:group_ops(C). " +
			"∀M:module_ops(A, B). " +
			"∀act:(C → B → B). " +
			"∀n:num. " +
			"∀c:((num → C) → B).",
		Hypotheses: []string{
			"group_module(R, G, M, act)",
			"∀H:set(C). ∀u:((num → C) → B). " +
				"    subgroup(G, H) ∧ " +
				"    finite(left_cosets(G.mul, G.carrier, H)) ∧ " +
				"    u ∈ cocycles(«cochains», n) ∧ " +
				"    group_cochain_pullback(restrict_group(G, H), M, λx:C. x, n, u) ∈ " +
				"    coboundaries(group_cochain_complex(R, restrict_group(G, H), M, act), n) ⇒ " +
				"    monoid_pow(«cochains».add, «cochains».zero, u, card(left_cosets(G.mul, G.carrier, H))) ∈ " +
				"    coboundaries(«cochains», n)",
			"finite(G.carrier)",
			"0 < n",
			"c ∈ cocycles(«cochains», n)",
		},
		Conclusion: "monoid_pow(«cochains».add, «cochains».zero, c, card(G.carrier)) ∈ " +
			"coboundaries(«cochains», n)",
		Abbrev: Abbrev{
			{Name: "cochains", Text: "group_cochain_complex(R, G, M, act)"},
			{Name: "trivialCochains", Text: "group_cochain_complex(R, restrict_group(G, {G.one}), M, act)"},
			{Name: "restriction", Text: "λN:module_ops(A, B). λk:num. " +
				"    group_cochain_pullback(restrict_group(G, {G.one}), N, λx:C. x, k)"},
		},
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		G *Expr[GroupOps[C]],
		M *Expr[ModuleOps[A, B]],
		act *Arrow2[C, B, B],
		n *Expr[Nat],
		c *Arrow[Fun[Nat, C], B],
		module, bound, finiteGroup, positive, cocycle Fact,
	) {
		groupOn := a.Have(
			"G is a group",
			"group_on(G)",
			By(group_action.ActingGroup.Read(group_module.GroupModuleAction.Read(module))))
		trivial := a.Have(
			"the identity alone is a subgroup",
			"subgroup(G, {G.one})",
			By(group.TrivialSubgroupOn.Read(groupOn)))
		identity := a.TermAs[Set[C]]("{G.one}")
		finiteIndex := a.Have(
			"the trivial subgroup has finitely many cosets",
			"finite(left_cosets(G.mul, G.carrier, {G.one}))",
			By(
				finiteGroup,
				quotient_group.LeftCosetsFinite.At(
					a.TermAs[Fun2[C, C, C]]("G.mul"), a.TermAs[Set[C]]("G.carrier"), identity)))
		index := a.Have(
			"the index of the trivial subgroup is the order of G",
			"card(left_cosets(G.mul, G.carrier, {G.one})) = card(G.carrier)",
			ByArith(
				finiteGroup,
				trivial,
				quotient_group.LagrangeIndex.Read(groupOn).At(identity),
				cardinality.CardSing.At(a.TermAs[C]("G.one"))))
		trivialModule := a.Have(
			"the trivial subgroup acts on M",
			"group_module(R, restrict_group(G, {G.one}), M, act)",
			By(module, trivial, group_module.GroupModuleRestrict.At(R, G, M, act, identity)))
		trivialCarrier := a.Have(
			"the trivial subgroup has only its identity",
			"restrict_group(G, {G.one}).carrier = {restrict_group(G, {G.one}).one}",
			By(group.RestrictGroupDef.At(G, identity)))
		restriction := a.Have(
			"restriction to the trivial subgroup is a cochain map",
			"cochain_map(R, «cochains», «trivialCochains», «restriction»(M))",
			By(module, trivial, SubgroupRestrictionCochainMap.At(R, G, M, act, identity)))
		ambientComplex := a.Have(
			"the cochains of G form a complex",
			"cochain_complex(R, «cochains»)",
			By(module, GroupCochainComplex.At(R, G, M, act)))
		trivialComplex := a.Have(
			"the cochains of the trivial subgroup form a complex",
			"cochain_complex(R, «trivialCochains»)",
			By(
				trivialModule,
				GroupCochainComplex.At(R, a.TermAs[GroupOps[C]]("restrict_group(G, {G.one})"), M, act)))
		restrictedCocycle := a.Have(
			"the restriction of c is a cocycle",
			"«restriction»(M, n, c) ∈ cocycles(«trivialCochains», n)",
			By(
				cocycle,
				restriction,
				trivialComplex,
				Read(cochain_complex.CochainMapCocycles, ambientComplex).At(
					a.TermAs[ComplexOps[A, Fun[Fun[Nat, C], B]]]("«trivialCochains»"),
					a.TermAs[Fun3[Nat, Fun[Fun[Nat, C], B], Fun[Nat, C], B]]("«restriction»(M)"),
					n)))
		restrictedCoboundary := a.Have(
			"the trivial subgroup has no cohomology in positive degrees",
			"«restriction»(M, n, c) ∈ coboundaries(«trivialCochains», n)",
			By(
				restrictedCocycle,
				trivialModule,
				trivialCarrier,
				positive,
				trivialGroupAcyclic.At(R, a.TermAs[GroupOps[C]]("restrict_group(G, {G.one})"), M, act, n)))
		a.Show(
			"the index bound at the trivial subgroup is the order bound",
			By(index, trivial, finiteIndex, cocycle, restrictedCoboundary, bound.At(identity, c)))
	}),
})}

// RestrictionCorestriction — a cocycle whose restriction to a subgroup H of
// finite index is a coboundary is killed by the index [G:H], and the order
// of a finite group kills its cohomology in positive degrees. The proof
// shifts dimension: on one host type every module of G embeds, with a
// linear retraction, into a module with no cohomology in positive degrees
// for G and for H, so the bound passes down a degree at a time from degree
// zero, where the norm over a transversal of H gives it; the order bound
// is the index bound at the trivial subgroup.
var RestrictionCorestriction = restrictionCorestrictionThm{family.Add(registry.ProofEntry{
	Name: "RestrictionCorestriction",
	Key:  "prop_e92a9970fba21fe3",
	Build: family.Sections(Statement{
		Binders: "∀R:ring_ops(A). ∀G:group_ops(C). ∀M:module_ops(A, B). ∀act:(C → B → B). ∀n:num.",
		Hypotheses: []string{
			"group_module(R, G, M, act)",
		},
		Conclusion: "(∀H:set(C). ∀c:((num → C) → B). " +
			"    subgroup(G, H) ∧ " +
			"    finite(left_cosets(G.mul, G.carrier, H)) ∧ " +
			"    c ∈ cocycles(«cochains», n) ∧ " +
			"    group_cochain_pullback(restrict_group(G, H), M, λx:C. x, n, c) ∈ " +
			"    coboundaries(group_cochain_complex(R, restrict_group(G, H), M, act), n) ⇒ " +
			"    monoid_pow(«cochains».add, «cochains».zero, c, card(left_cosets(G.mul, G.carrier, H))) ∈ " +
			"    coboundaries(«cochains», n)) ∧ " +
			"(finite(G.carrier) ∧ 0 < n ⇒ " +
			"    (∀c:((num → C) → B). " +
			"        c ∈ cocycles(«cochains», n) ⇒ " +
			"        monoid_pow(«cochains».add, «cochains».zero, c, card(G.carrier)) ∈ " +
			"        coboundaries(«cochains», n)))",
		Abbrev: Abbrev{
			{Name: "cochains", Text: "group_cochain_complex(R, G, M, act)"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		type Sequence = Fun[Fun[Nat, C], B]
		// The host type of functions on sequences is closed under
		// coinduction, the coinduced functions on G curried at the first
		// entry of a sequence, so the dimension shift can stay on one type.
		hostSplit := ctx.Lemma(Statement{
			Binders: "∀R:ring_ops(A). ∀G:group_ops(C). ∀H:set(C).",
			Hypotheses: []string{
				"subgroup(G, H)",
			},
			Conclusion: "∀M:module_ops(A, (num → C) → B). ∀act:(C → ((num → C) → B) → ((num → C) → B)). " +
				"    group_module(R, G, M, act) ⇒ " +
				"    ∃P:module_ops(A, (num → C) → B). " +
				"    ∃α:(C → ((num → C) → B) → ((num → C) → B)). " +
				"    ∃i e:(((num → C) → B) → ((num → C) → B)). " +
				"        group_module_homomorphism(R, G, M, act, P, α, i) ∧ " +
				"        module_homomorphism(R, P, M, e) ∧ " +
				"        (∀u:((num → C) → B). u ∈ M.carrier ⇒ e(i(u)) = u) ∧ " +
				"        (∀k:num. " +
				"            cocycles(group_cochain_complex(R, G, P, α), k + 1) = " +
				"            coboundaries(group_cochain_complex(R, G, P, α), k + 1) ∧ " +
				"            cocycles(group_cochain_complex(R, restrict_group(G, H), P, α), k + 1) = " +
				"            coboundaries(group_cochain_complex(R, restrict_group(G, H), P, α), k + 1))",
		}, func(a *Argument, R *Expr[RingOps[A]], G *Expr[GroupOps[C]], H *Expr[Set[C]], subgroup Fact) {
			M := a.FixAs[ModuleOps[A, Sequence]]("M")
			act := a.FixAs[Fun2[C, Sequence, Sequence]]("act")
			acts := a.Assume()
			groupOn := a.Have(
				"G is a group",
				"group_on(G)",
				By(group_action.ActingGroup.Read(group_module.GroupModuleAction.Read(acts))))
			whole := a.Have(
				"G is its own subgroup",
				"subgroup(G, G.carrier)",
				By(group.CarrierSubgroupOn.Read(groupOn)))
			restoredWhole := a.Have(
				"restricting G to its carrier gives G back",
				"restrict_group(G, G.carrier) = G",
				By(group.RestrictGroupDef.At(G, a.TermAs[Set[C]]("G.carrier")), group.GroupOpsData.Ext))
			coinduced := a.Have(
				"the coinduced module, carried to the host type, is split and acyclic for every subgroup",
				"group_module_homomorphism(R, "+
					"    G, "+
					"    M, "+
					"    act, "+
					"    «coinducedRecord», "+
					"    «coinducedStepAction», "+
					"    «sameHostEmbedding») ∧ "+
					"module_homomorphism(R, «coinducedRecord», M, «sameHostEvaluation») ∧ "+
					"(∀u:((num → C) → B). u ∈ M.carrier ⇒ «sameHostEvaluation»(«sameHostEmbedding»(u)) = u) ∧ "+
					"(∀J:set(C). ∀k:num. "+
					"    subgroup(G, J) ⇒ "+
					"    cocycles(group_cochain_complex(R, "+
					"            restrict_group(G, J), "+
					"            «coinducedRecord», "+
					"            «coinducedStepAction»), "+
					"        k + 1) = "+
					"    coboundaries(group_cochain_complex(R, "+
					"            restrict_group(G, J), "+
					"            «coinducedRecord», "+
					"            «coinducedStepAction»), "+
					"        k + 1))",
				By(acts, CoinducedSequenceTransport.At(R, G, M, act)))
			a.Take(a.TermAs[ModuleOps[A, Sequence]]("«coinducedRecord»"))
			a.Take(a.TermAs[Fun2[C, Sequence, Sequence]]("«coinducedStepAction»"))
			a.Take(a.TermAs[Fun[Sequence, Sequence]]("«sameHostEmbedding»"))
			a.Take(a.TermAs[Fun[Sequence, Sequence]]("«sameHostEvaluation»"))
			a.Show(
				"the coinduced module is the split acyclic module, G being the subgroup on its own carrier",
				By(subgroup, whole, restoredWhole, coinduced))
		})
		// The index bound for M is read off the bound on the host type
		// through the constant sequences, which embed M with a retraction.
		indexBound := ctx.Lemma(Statement{
			Binders: "∀R:ring_ops(A). ∀G:group_ops(C). ∀M:module_ops(A, B). ∀act:(C → B → B). ∀n:num.",
			Hypotheses: []string{
				"group_module(R, G, M, act)",
			},
			Conclusion: "∀H:set(C). ∀c:((num → C) → B). " +
				"    subgroup(G, H) ∧ " +
				"    finite(left_cosets(G.mul, G.carrier, H)) ∧ " +
				"    c ∈ cocycles(group_cochain_complex(R, G, M, act), n) ∧ " +
				"    group_cochain_pullback(restrict_group(G, H), M, λx:C. x, n, c) ∈ " +
				"    coboundaries(group_cochain_complex(R, restrict_group(G, H), M, act), n) ⇒ " +
				"    monoid_pow(group_cochain_complex(R, G, M, act).add, " +
				"        group_cochain_complex(R, G, M, act).zero, " +
				"        c, " +
				"        card(left_cosets(G.mul, G.carrier, H))) ∈ " +
				"    coboundaries(group_cochain_complex(R, G, M, act), n)",
			Abbrev: Abbrev{
				{Name: "constant", Text: "λx:B. λt:(num → C). x"},
				{Name: "value", Text: "λu:((num → C) → B). u(λj:num. G.one)"},
				{Name: "hostModule", Text: "mk_module( " +
					"    λx:((num → C) → B). λy:((num → C) → B). «constant»(M.add(«value»(x), «value»(y))), " +
					"    «constant»(M.zero), " +
					"    λx:((num → C) → B). «constant»(M.neg(«value»(x))), " +
					"    λr:A. λx:((num → C) → B). «constant»(M.smul(r, «value»(x))), " +
					"    λx:((num → C) → B). «value»(x) ∈ M.carrier ∧ «constant»(«value»(x)) = x)"},
				{Name: "hostAction", Text: "λh:C. λx:((num → C) → B). «constant»(act(h, «value»(x)))"},
				{Name: "hostCochains", Text: "group_cochain_complex(R, G, «hostModule», «hostAction»)"},
				{Name: "restriction", Text: "λN:module_ops(A, B). λk:num. " +
					"    group_cochain_pullback(restrict_group(G, H), N, λx:C. x, k)"},
			},
		}, func(
			a *Argument,
			R *Expr[RingOps[A]],
			G *Expr[GroupOps[C]],
			M *Expr[ModuleOps[A, B]],
			act *Arrow2[C, B, B],
			n *Expr[Nat],
			acts Fact,
		) {
			H := a.FixAs[Set[C]]("H")
			c := a.FixAs[Sequence]("c")
			given := a.Assume()
			parts := a.Conjuncts(
				given,
				"H is a subgroup",
				"H has finite index",
				"c is a cocycle",
				"its restriction to H is a coboundary")
			constant := a.TermAs[Fun[B, Sequence]]("«constant»")
			value := a.TermAs[Fun[Sequence, B]]("«value»")
			hostModule := a.TermAs[ModuleOps[A, Sequence]]("«hostModule»")
			hostAction := a.TermAs[Fun2[C, Sequence, Sequence]]("«hostAction»")
			retracts := a.Have(
				"a constant sequence takes its value at the identity sequence",
				"∀x:B. «value»(«constant»(x)) = x",
				Derive(func(b *Argument) {
					b.FixAs[B]("x")
					b.Show(
						"the constant sequence is constant",
						Refl())
				}))
			transported := a.Conjuncts(
				GroupPremises(
					acts, retracts, group_module.GroupModuleEmbeddingTransport.At(R, G, M, act, constant, value)),
				"the constant sequences embed M equivariantly into the host",
				"and taking the value retracts them equivariantly")
			hostActs := group_module.GroupModuleHomTarget.Read(transported[0])
			splits := a.Have(
				"on the host type every module of G embeds, split, into one acyclic for G and for H",
				Statement{
					Binders: "∀N:module_ops(A, (num → C) → B). ∀β:(C → ((num → C) → B) → (num → C) → B).",
					Hypotheses: []string{
						"group_module(R, G, N, β)",
					},
					Conclusion: "∃P:module_ops(A, (num → C) → B). " +
						"∃α:(C → ((num → C) → B) → (num → C) → B). " +
						"∃i e:(((num → C) → B) → (num → C) → B). " +
						"    group_module_homomorphism(R, G, N, β, P, α, i) ∧ " +
						"    module_homomorphism(R, P, N, e) ∧ " +
						"    (∀u:((num → C) → B). u ∈ N.carrier ⇒ e(i(u)) = u) ∧ " +
						"    (∀k:num. " +
						"        cocycles(group_cochain_complex(R, G, P, α), k + 1) = " +
						"        coboundaries(group_cochain_complex(R, G, P, α), k + 1) ∧ " +
						"        cocycles(group_cochain_complex(R, restrict_group(G, H), P, α), k + 1) = " +
						"        coboundaries(group_cochain_complex(R, restrict_group(G, H), P, α), k + 1))",
				},
				By(parts[0], At(hostSplit, R, G, H)))
			hostBound := a.Have(
				"so the index kills the host cocycles whose restriction to H is a coboundary",
				Statement{
					Binders: "∀w:((num → C) → (num → C) → B).",
					Hypotheses: []string{
						"w ∈ cocycles(«hostCochains», n)",
						"«restriction»(«hostModule», n, w) ∈ " +
							"coboundaries(group_cochain_complex(R, restrict_group(G, H), «hostModule», «hostAction»), n)",
					},
					Conclusion: "monoid_pow(«hostCochains».add, " +
						"    «hostCochains».zero, " +
						"    w, " +
						"    card(left_cosets(G.mul, G.carrier, H))) ∈ " +
						"coboundaries(«hostCochains», n)",
				},
				By(
					parts[0],
					parts[1],
					splits,
					hostActs,
					At(
						restrictionFixedHost.Inst(
							TypeBinder.BindA[A](), TypeBinder.BindC[C](), TypeBinder.BindB[Sequence]()),
						R,
						G,
						H)))
			a.Show(
				"the retraction carries the bound back to M",
				By(
					transported[0],
					transported[1],
					retracts,
					parts[0],
					hostBound,
					parts[2],
					parts[3],
					restrictionFromRetract.At(R, G, M, act, hostModule, hostAction, constant, value, H, n, c)))
		})
		return ctx.Theorem(headline, func(
			a *Argument,
			R *Expr[RingOps[A]],
			G *Expr[GroupOps[C]],
			M *Expr[ModuleOps[A, B]],
			act *Arrow2[C, B, B],
			n *Expr[Nat],
			acts Fact,
		) {
			bound := a.Have(
				"the index kills the cocycles whose restriction to a subgroup of finite index is a coboundary",
				Statement{
					Binders: "∀H:set(C). ∀c:((num → C) → B).",
					Hypotheses: []string{
						"subgroup(G, H)",
						"finite(left_cosets(G.mul, G.carrier, H))",
						"c ∈ cocycles(«cochains», n)",
						"group_cochain_pullback(restrict_group(G, H), M, λx:C. x, n, c) ∈ " +
							"coboundaries(group_cochain_complex(R, restrict_group(G, H), M, act), n)",
					},
					Conclusion: "monoid_pow(«cochains».add, " +
						"    «cochains».zero, " +
						"    c, " +
						"    card(left_cosets(G.mul, G.carrier, H))) ∈ " +
						"coboundaries(«cochains», n)",
				},
				By(acts, At(indexBound, R, G, M, act, n)))
			a.Show(
				"and at the trivial subgroup the index is the order",
				By(acts, bound, At(restrictionFiniteOrder, R, G, M, act, n)))
		})
	}),
	Reading: "Corestriction is not minted: the first statement is what it is used for. Applied to " +
		"a Sylow p-subgroup it says that restriction to it is injective on the classes of p-power " +
		"order, the index being prime to p. In the first statement the degree may be zero, where it " +
		"holds trivially; in the second it may not, since the order need not annihilate the invariants.",
})}
