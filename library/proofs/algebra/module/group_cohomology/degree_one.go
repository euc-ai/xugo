package group_cohomology

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/abelian_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group_action"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/chain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/cochain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/function_module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/group_module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/carrier"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/registry"
)

// GroupTupleTwo — two members g, h of G, g prepended to the one-tuple of
// h, form a tuple of length two.
var GroupTupleTwo = groupTupleTwoThm{family.Add(registry.ProofEntry{
	Name: "GroupTupleTwo",
	Key:  "prop_1e9ed2f28f25fb9a",
	Build: family.Theorem(Statement{
		Binders:    "∀G:group_ops(C). ∀g h:C.",
		Hypotheses: []string{"g ∈ G.carrier", "h ∈ G.carrier"},
		Conclusion: "family_cons(g, «oneTuple»(h)) ∈ group_tuples(G, 2)",
	}, func(a *Argument, G *Expr[GroupOps[C]], g, h *Expr[C], given Fact) {
		a.Show(
			"h is a one-tuple, and g is prepended to it",
			By(
				given,
				GroupTupleOne.At(G, h),
				GroupTuplePrepend.At(G, a.TermAs[Nat]("1"), g, a.TermAs[Fun[Nat, C]]("«oneTuple»(h)"))))
	}),
})}

// GroupTupleOneCanonical — a tuple of length one is its first entry
// prepended to the empty tuple.
var GroupTupleOneCanonical = groupTupleOneCanonicalThm{family.Add(registry.ProofEntry{
	Name: "GroupTupleOneCanonical",
	Key:  "prop_9a29c6221e95173a",
	Build: family.Theorem(Statement{
		Binders:    "∀G:group_ops(C). ∀t:(num → C).",
		Hypotheses: []string{"t ∈ group_tuples(G, 1)"},
		Conclusion: "t = «oneTuple»(t(0))",
	}, func(a *Argument, G *Expr[GroupOps[C]], t *Arrow[Nat, C], tuple Fact) {
		other := a.Have(
			"nonzero positions start at one",
			"∀j:num. j ≠ 0 ⇒ 1 ≤ j",
			ByArith())
		a.Show(
			"the first position is t(0) and the other positions are identities",
			Funext(),
			StripQuant(),
			Simp(Fwd(carrier.PrependEntries)),
			BySets(tuple, GroupTuplesDef, other))
	}),
})}

// GroupCoboundaryOneAt — At a pair (g,h) the coboundary is g·c(h) − c(gh) + c(g).
var GroupCoboundaryOneAt = groupCoboundaryOneAtThm{family.Add(registry.ProofEntry{
	Name: "GroupCoboundaryOneAt",
	Key:  "prop_43fcc25ca9aa1b8",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). " +
			"∀G:group_ops(C). " +
			"∀M:module_ops(A, B). " +
			"∀act:(C → B → B). " +
			"∀c:((num → C) → B). " +
			"∀t:(num → C).",
		Hypotheses: []string{
			"module_on(R, M)",
			"c ∈ fun_module(M.zero, M.carrier, group_tuples(G, 1))",
			"t ∈ group_tuples(G, 2)",
		},
		Conclusion: "group_cochain_complex(R, G, M, act).d(1, c, t) = " +
			"act(t(0), c(«oneTuple»(t(1)))) + (-c(«oneTuple»(t(0) * t(1))) + c(«oneTuple»(t(0))))",
		Abbrev: Abbrev{
			{Name: "summands", Text: "λi:num. " +
				"    alternating_sign(R.one, R.neg, i + 1) • c(group_tuple_face(G, 1, i, t))"},
		},
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		G *Expr[GroupOps[C]],
		M *Expr[ModuleOps[A, B]],
		act *Arrow2[C, B, B],
		c *Arrow[Fun[Nat, C], B],
		t *Arrow[Nat, C],
		given Fact,
	) {
		h := a.Conjuncts(
			given,
			"M is a module",
			"c is a one-cochain",
			"t is a two-tuple")
		zero := a.TermAs[Nat]("0")
		one := a.TermAs[Nat]("1")
		interval := a.Have(
			"the face indices are zero and one",
			"{i:num | i ≤ 1} = {0, 1}",
			BySets(num_segment.BelowClauses, nat_arith.OneIsSucZero))
		values := a.Have(
			"the three values are in the coefficient module",
			"c(«oneTuple»(t(0))) ∈ M.carrier ∧ "+
				"c(«oneTuple»(t(1))) ∈ M.carrier ∧ "+
				"c(«oneTuple»(G.mul(t(0), t(1)))) ∈ M.carrier",
			BySets(h[1], function_module.FunModuleDef))
		beforeOne := a.Have(
			"only zero is below one",
			"∀j:num. j < 1 ⇔ j = 0",
			ByArith())
		two := a.Have(
			"one plus one is two",
			"1 + 1 = 2",
			ByArith())
		tail := a.Have(
			"dropping the first entry leaves a one-tuple, the singleton of the second entry",
			"tuple_drop(1, t) = «oneTuple»(t(1))",
			ByArith(
				h[2],
				At(GroupTupleHeadTail, G, one, t),
				At(GroupTupleOneCanonical, G, a.TermAs[Fun[Nat, C]]("tuple_drop(1, t)")),
				carrier.TupleDropDef.At(one, t, zero)))
		faces := a.Have(
			"the two faces multiply the pair and drop the last entry",
			"group_tuple_face(G, 1, 0, t) = «oneTuple»(G.mul(t(0), t(1))) ∧ "+
				"group_tuple_face(G, 1, 1, t) = «oneTuple»(t(0))",
			SplitConj(
				Case(
					"the first face multiplies the adjacent entries",
					Funext(),
					Derive(func(b *Argument) {
						j := b.FixAs[Nat]("j")
						b.Show(
							"the product at 0, and past it the identity padding of the tail",
							Simp(
								Fwd(GroupTupleFaceDef),
								Fwd(carrier.PrependEntries),
								Fwd(nat_order.LessThanZeroClause),
								Fwd(nat_arith.AddLeftZeroClause)),
							By(tail, beforeOne.At(zero), carrier.PrependEntries, carrier.TupleDropDef.At(one, t, j)))
					})),
				Case(
					"the last face leaves only the first entry",
					Funext(),
					StripQuant(),
					Simp(Fwd(GroupTupleFaceDef), Fwd(carrier.PrependEntries), Fwd(beforeOne)),
					By(nat_arith.OneNotZero))))
		signs := a.Have(
			"the two signs are negative and positive",
			"alternating_sign(R.one, R.neg, 0 + 1) = R.neg(R.one) ∧ "+
				"alternating_sign(R.one, R.neg, 1 + 1) = R.one",
			Simp(Rev(nat_arith.Add1), Fwd(nat_arith.OneIsSucZero), Fwd(group.AlternatingSignDef)),
			By(
				group.InvInvOn.Read(
					abelian_group.GroupOn.Read(comm_ring.AddGroupOn.Read(module.RingOn.Read(h[0])))),
				comm_ring.OneIn.Read(module.RingOn.Read(h[0]))))
		x := a.TermAs[B]("c(«oneTuple»(t(0)))")
		y := a.TermAs[B]("c(«oneTuple»(G.mul(t(0), t(1))))")
		terms := a.Have(
			"the face contributions are minus c(gh) and c(g)",
			"«summands»(0) = M.neg(c(«oneTuple»(G.mul(t(0), t(1))))) ∧ «summands»(1) = c(«oneTuple»(t(0)))",
			By(
				values,
				faces,
				signs,
				module.NegOneSmul.Read(h[0]).AsFact().At(y),
				module.SmulOne.Read(h[0]).AsFact().At(x)))
		inside := a.Have(
			"both contributions lie in the module",
			"«summands»(0) ∈ M.carrier ∧ «summands»(1) ∈ M.carrier",
			By(values, terms, group.InvIn.Read(module.AddGroupOn.Read(h[0])).AsFact().At(y)))
		monoid := module.AddMonoidOn.Read(h[0])
		singleton := a.TermAs[Set[Nat]]("{1}")
		summands := a.TermAs[Fun[Nat, B]]("«summands»")
		single := a.Have(
			"the singleton sum is the second contribution",
			"module_sum(M.add, M.zero, {1}, «summands») = c(«oneTuple»(t(0)))",
			By(
				inside,
				terms,
				At(finite_sum.ModuleSumSingle.Read(monoid), singleton, one, summands),
				set_basic.InSing.At(one, one),
				set_order.SubsetRefl.At(singleton)))
		sum := a.Have(
			"the sum over the two faces adds the two contributions",
			"module_sum(M.add, M.zero, {0, 1}, «summands») = "+
				"M.add(M.neg(c(«oneTuple»(G.mul(t(0), t(1))))), c(«oneTuple»(t(0))))",
			BySets(
				inside,
				terms,
				single,
				At(finite_sum.ModuleSumInsert.Read(monoid), singleton, zero, summands),
				finite_set.FiniteSing.At(one),
				nat_arith.OneNotZero))
		a.Show(
			"expand the differential on the two-tuple",
			Simp(
				Fwd(GroupCochainComplexDef),
				Fwd(chain_complex.ComplexDifferentialDef),
				Fwd(GroupCoboundaryDef),
				Fwd(two),
				Fwd(interval),
				Fwd(sum),
				Fwd(tail)),
			By(h[2]))
	}),
})}

// GroupCoboundaryOutside — Coboundaries vanish outside the tuples of their degree.
var GroupCoboundaryOutside = groupCoboundaryOutsideThm{family.Add(registry.ProofEntry{
	Name: "GroupCoboundaryOutside",
	Key:  "prop_435e211b70475d2d",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). " +
			"∀G:group_ops(C). " +
			"∀M:module_ops(A, B). " +
			"∀act:(C → B → B). " +
			"∀n:num. " +
			"∀c:((num → C) → B). " +
			"∀t:(num → C).",
		Hypotheses: []string{"t ∉ group_tuples(G, n + 1)"},
		Conclusion: "group_cochain_complex(R, G, M, act).d(n, c, t) = M.zero",
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		G *Expr[GroupOps[C]],
		M *Expr[ModuleOps[A, B]],
		act *Arrow2[C, B, B],
		n *Expr[Nat],
		c *Arrow[Fun[Nat, C], B],
		t *Arrow[Nat, C],
		off Fact,
	) {
		a.Show(
			"the differential is zero off its domain",
			Simp(
				Fwd(GroupCochainComplexDef),
				Fwd(chain_complex.ComplexDifferentialDef),
				Fwd(GroupCoboundaryDef)),
			By(off))
	}),
})}

// GroupCocycleCondition — A cochain is a cocycle exactly when it is a
// cochain of its degree whose coboundary is the zero cochain.
var GroupCocycleCondition = groupCocycleConditionThm{family.Add(registry.ProofEntry{
	Name: "GroupCocycleCondition",
	Key:  "prop_3d7075e1c35ed41c",
	Build: family.Theorem(
		"∀R:ring_ops(A). "+
			"∀G:group_ops(C). "+
			"∀M:module_ops(A, B). "+
			"∀act:(C → B → B). "+
			"∀n:num. "+
			"∀c:((num → C) → B). "+
			"    c ∈ cocycles(group_cochain_complex(R, G, M, act), n) ⇔ "+
			"    c ∈ fun_module(M.zero, M.carrier, group_tuples(G, n)) ∧ "+
			"    group_coboundary(R, G, M, act, n, c) = (λt:(num → C). M.zero)",
		func(
			a *Argument,
			R *Expr[RingOps[A]],
			G *Expr[GroupOps[C]],
			M *Expr[ModuleOps[A, B]],
			act *Arrow2[C, B, B],
			n *Expr[Nat],
			c *Arrow[Fun[Nat, C], B],
		) {
			a.Show(
				"the complex's terms in degree n are the n-cochains, its "+
					"differential the coboundary, its zero the zero cochain",
				Simp(
					Fwd(cochain_complex.CocyclesDef),
					Fwd(GroupCochainComplexDef),
					Fwd(chain_complex.ComplexTermsDef),
					Fwd(chain_complex.ComplexDifferentialDef),
					Fwd(chain_complex.ComplexZeroDef),
					Fwd(function_module.FunZeroDef)),
				BySets())
		}),
})}

// GroupCocycleOneCrossed — A 1-cochain is a cocycle exactly when it is a
// crossed homomorphism, c(gh) = c(g) + g·c(h) for all g and h in the group.
var GroupCocycleOneCrossed = groupCocycleOneCrossedThm{family.Add(registry.ProofEntry{
	Name: "GroupCocycleOneCrossed",
	Key:  "prop_59bb6318bac3c293",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). " +
			"∀G:group_ops(C). " +
			"∀M:module_ops(A, B). " +
			"∀act:(C → B → B). " +
			"∀c:((num → C) → B).",
		Hypotheses: []string{"group_module(R, G, M, act)"},
		Conclusion: "c ∈ cocycles(group_cochain_complex(R, G, M, act), 1) ⇔ " +
			"c ∈ fun_module(M.zero, M.carrier, group_tuples(G, 1)) ∧ " +
			"(∀g h:C. " +
			"    g ∈ G.carrier ∧ h ∈ G.carrier ⇒ " +
			"    c(«oneTuple»(G.mul(g, h))) = c(«oneTuple»(g)) + act(g, c(«oneTuple»(h))))",
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		G *Expr[GroupOps[C]],
		M *Expr[ModuleOps[A, B]],
		act *Arrow2[C, B, B],
		c *Arrow[Fun[Nat, C], B],
		acted Fact,
	) {
		one := a.TermAs[Nat]("1")
		mod := group_module.GroupModuleModule.Read(acted)
		action := group_module.GroupModuleAction.Read(acted)
		condition := At(GroupCocycleCondition, R, G, M, act, one, c)
		a.Iff()
		a.Forward(
			"the coboundary vanishing at the pair (g, h) is the crossed rule at g and h",
			func(b *Argument, cocycle Fact) {
				parts := b.Conjuncts(
					b.Have(
						"a cocycle is a 1-cochain whose coboundary is the zero cochain",
						"c ∈ fun_module(M.zero, M.carrier, group_tuples(G, 1)) ∧ "+
							"group_coboundary(R, G, M, act, 1, c) = (λt:(num → C). M.zero)",
						By(cocycle, condition)),
					"c is a 1-cochain",
					"its coboundary is the zero cochain")
				cochain, vanishes := parts[0], parts[1]
				crossed := b.Have(
					"c is a crossed homomorphism",
					Statement{
						Binders:    "∀g h:C.",
						Hypotheses: []string{"g ∈ G.carrier", "h ∈ G.carrier"},
						Conclusion: "c(«oneTuple»(G.mul(g, h))) = c(«oneTuple»(g)) + act(g, c(«oneTuple»(h)))",
					},
					Derive(func(d *Argument) {
						g, h := d.FixAs[C]("g"), d.FixAs[C]("h")
						members := d.Assume()
						t, tDef := d.LetAs[Fun[Nat, C]]("t", "family_cons(g, «oneTuple»(h))")
						pair := d.Have(
							"g and h form a two-tuple",
							"t ∈ group_tuples(G, 2)",
							By(Normalized, members, tDef, At(GroupTupleTwo, G, g, h)))
						entries := d.Have(
							"its entries are g and h",
							"t(0) = g ∧ t(1) = h",
							Simp(Fwd(tDef), Fwd(carrier.PrependEntries)),
							ByArith())
						atPair := d.Have(
							"the coboundary vanishes at the pair",
							"group_cochain_complex(R, G, M, act).d(1, c, t) = M.zero",
							Simp(Fwd(GroupCochainComplexDef), Fwd(chain_complex.ComplexDifferentialDef), Fwd(vanishes)),
							Basic())
						formula := d.Have(
							"there it is g·c(h) − c(gh) + c(g)",
							"act(g, c(«oneTuple»(h))) + (-c(«oneTuple»(G.mul(g, h))) + c(«oneTuple»(g))) = M.zero",
							By(mod, cochain, pair, entries, atPair, At(GroupCoboundaryOneAt, R, G, M, act, c, t)))
						values := d.Have(
							"the values at g, h and gh lie in M",
							"c(«oneTuple»(g)) ∈ M.carrier ∧ "+
								"c(«oneTuple»(h)) ∈ M.carrier ∧ "+
								"c(«oneTuple»(G.mul(g, h))) ∈ M.carrier",
							BySets(cochain, function_module.FunModuleDef))
						translate := d.Have(
							"g carries c(h) into M",
							"act(g, c(«oneTuple»(h))) ∈ M.carrier",
							By(members, values, group_action.ActIn.Read(action)))
						d.Show(
							"solve the vanishing coboundary for c(gh)",
							ByChase(Depth(0), mod, values, translate, formula))
					}))
				b.Show(
					"c is a 1-cochain and a crossed homomorphism",
					By(cochain, crossed))
			})
		a.Backward(
			"the crossed rule cancels the coboundary at every pair, and off the pairs it is zero",
			func(b *Argument, given Fact) {
				parts := b.Conjuncts(
					given,
					"c is a 1-cochain",
					"c is a crossed homomorphism")
				cochain, crossed := parts[0], parts[1]
				zero := b.Have(
					"the coboundary of c is the zero cochain",
					"group_coboundary(R, G, M, act, 1, c) = (λt:(num → C). M.zero)",
					Derive(func(d *Argument) {
						d.Do(Funext())
						t := d.FixAs[Fun[Nat, C]]("t")
						d.Cases(d.Term("t ∈ group_tuples(G, 2)"))
						d.When(
							"at a pair the crossed rule cancels the three terms",
							func(e *Argument, pair Fact) {
								positions := e.Have(
									"both entries stand before the padding",
									"0 < 2 ∧ 1 < 2",
									ByArith())
								entries := e.Have(
									"the entries of the pair lie in G",
									"t(0) ∈ G.carrier ∧ t(1) ∈ G.carrier",
									BySets(pair, positions, GroupTuplesDef.At(G, e.TermAs[Nat]("2"))))
								values := e.Have(
									"the values at the entries and at their product lie in M",
									"c(«oneTuple»(t(0))) ∈ M.carrier ∧ "+
										"c(«oneTuple»(t(1))) ∈ M.carrier ∧ "+
										"c(«oneTuple»(G.mul(t(0), t(1)))) ∈ M.carrier",
									BySets(cochain, function_module.FunModuleDef))
								translate := e.Have(
									"the first entry carries c of the second into M",
									"act(t(0), c(«oneTuple»(t(1)))) ∈ M.carrier",
									By(entries, values, group_action.ActIn.Read(action)))
								rule := e.Have(
									"the crossed rule at the two entries",
									"c(«oneTuple»(G.mul(t(0), t(1)))) = c(«oneTuple»(t(0))) + act(t(0), c(«oneTuple»(t(1))))",
									By(entries, crossed))
								formula := e.Have(
									"the coboundary at the pair is g·c(h) − c(gh) + c(g)",
									"group_coboundary(R, G, M, act, 1, c, t) = "+
										"act(t(0), c(«oneTuple»(t(1)))) + (-c(«oneTuple»(G.mul(t(0), t(1)))) + c(«oneTuple»(t(0))))",
									By(
										mod,
										cochain,
										pair,
										GroupCochainComplexDef,
										chain_complex.ComplexDifferentialDef,
										At(GroupCoboundaryOneAt, R, G, M, act, c, t)))
								e.Show(
									"so it vanishes",
									ByChase(Depth(0), mod, values, translate, rule, formula))
							})
						d.Otherwise(
							"off the pairs the coboundary is zero",
							func(e *Argument, off Fact) {
								e.Show(
									"the coboundary vanishes off the tuples of its degree",
									By(
										off,
										GroupCochainComplexDef,
										chain_complex.ComplexDifferentialDef,
										At(GroupCoboundaryOutside, R, G, M, act, one, c, t)))
							})
					}))
				b.Show(
					"so c is a cocycle",
					By(cochain, zero, condition))
			})
	}),
})}
