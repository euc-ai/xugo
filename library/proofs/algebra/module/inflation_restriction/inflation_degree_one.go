// Inflation and restriction in degree one, by cocycles. A one-cochain is
// read through its values on the one-tuples; a cocycle is a crossed map and
// a coboundary the crossed map g ↦ g·y − y. A cocycle of G that is a
// coboundary on the normal subgroup H is, after subtracting a coboundary,
// zero on H, hence constant on the cosets of H with values in the
// invariants of H, and so the inflation of a cocycle of G/H; a primitive of
// an inflated cocycle is fixed by H. Together these give the exact sequence
// 0 → H¹(G/H, M^H) → H¹(G, M) → H¹(H, M).

package inflation_restriction

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group_action"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/quotient_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/chain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/cochain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/function_module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/group_cohomology"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/group_module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/submodule"
	"github.com/euc-ai/xugo/library/proofs/cartesian/carrier"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// oneCochainCoordinates assembles a normalized one-cochain with the
// prescribed values at the canonical singletons.
var oneCochainCoordinates = oneCochainCoordinatesThm{family.Add(registry.ProofEntry{
	Name: "oneCochainCoordinates",
	Key:  "prop_3c66c676a2efe749",
	Build: family.Theorem(Statement{
		Binders:    "∀G:group_ops(C). ∀M:module_ops(A, B). ∀b:(C → B).",
		Hypotheses: []string{"M.zero ∈ M.carrier", "∀g:C. g ∈ G.carrier ⇒ b(g) ∈ M.carrier"},
		Conclusion: "«cochain» ∈ fun_module(M.zero, M.carrier, group_tuples(G, 1)) ∧ " +
			"(∀g:C. g ∈ G.carrier ⇒ «cochain»(«oneTuple»(g)) = b(g))",
		Abbrev: Abbrev{
			{Name: "cochain", Text: "λt:(num → C). COND(t ∈ group_tuples(G, 1), b(t(0)), M.zero)"},
		},
	}, func(a *Argument, G *Expr[GroupOps[C]], M *Expr[ModuleOps[A, B]], b *Arrow[C, B], given Fact) {
		values := a.Conjuncts(
			given,
			"the module contains zero",
			"the values lie in the module")
		low := a.Have(
			"position zero is below one",
			"0 < 1",
			ByArith())
		val := a.Have(
			"each singleton tuple has a value in the coefficients",
			"∀t:(num → C). t ∈ group_tuples(G, 1) ⇒ b(t(0)) ∈ M.carrier",
			Derive(func(c *Argument) {
				c.FixAs[Fun[Nat, C]]("t")
				c.Show(
					"the first coordinate lies in G",
					BySets(
						c.Assume(),
						low,
						group_cohomology.GroupTuplesDef.At(G, c.Ctx().Nat(1)),
						values[1].At(c.TermAs[C]("t(0)"))))
			}))
		carried := a.Have(
			"the assembled cochain takes values in the coefficient carrier",
			"∀t:(num → C). «cochain»(t) ∈ M.carrier",
			Derive(func(c *Argument) {
				t := c.FixAs[Fun[Nat, C]]("t")
				c.Cases(c.Term("t ∈ group_tuples(G, 1)"))
				c.When(
					"a one-tuple",
					func(d *Argument, in Fact) {
						d.Show(
							"use the prescribed value",
							By(in, val.At(t)))
					})
				c.Otherwise(
					"off degree one",
					func(d *Argument, off Fact) {
						d.Show(
							"the coefficient zero belongs to the carrier",
							By(off, values[0]))
					})
			}))
		normalized := a.Have(
			"the assembled cochain vanishes off degree one",
			"∀t:(num → C). t ∉ group_tuples(G, 1) ⇒ «cochain»(t) = M.zero",
			Derive(func(c *Argument) {
				c.FixAs[Fun[Nat, C]]("t")
				c.Show(
					"the definition gives zero",
					By(c.Assume()))
			}))
		a.Do(SplitConj(
			Case(
				"the assembled function has the required support and normalization",
				BySets(
					carried,
					normalized,
					function_module.FunModuleDef.At(
						a.TermAs[B]("M.zero"),
						a.TermAs[Set[B]]("M.carrier"),
						a.TermAs[Set[Fun[Nat, C]]]("group_tuples(G, 1)")))),
			Case(
				"read the function at a canonical singleton",
				Derive(func(c *Argument) {
					g := c.FixAs[C]("g")
					c.Show(
						"the one-tuple is a tuple and its first entry is g",
						By(c.Assume(), group_cohomology.GroupTupleOne.At(G, g), carrier.PrependEntries))
				})),
		))
	}),
})}

// pullbackSingleton evaluates the pullback of a one-cochain at a
// canonical singleton.
var pullbackSingleton = pullbackSingletonThm{family.Add(registry.ProofEntry{
	Name: "pullbackSingleton",
	Key:  "prop_ded4ef08be4fc1ae",
	Build: family.Theorem(Statement{
		Binders: "∀G:group_ops(C). " +
			"∀H:group_ops(D). " +
			"∀M:module_ops(A, B). " +
			"∀f:(D → C). " +
			"∀c:((num → C) → B). " +
			"∀x:D.",
		Hypotheses: []string{"group_on(H)", "group_on(G)", "group_homomorphism(H, G, f)", "x ∈ H.carrier"},
		Conclusion: "group_cochain_pullback(H, M, f, 1, c, family_cons(x, λj:num. H.one)) = " +
			"c(«oneTuple»(f(x)))",
	}, func(
		a *Argument,
		G *Expr[GroupOps[C]],
		H *Expr[GroupOps[D]],
		M *Expr[ModuleOps[A, B]],
		f *Arrow[D, C],
		c *Arrow[Fun[Nat, C], B],
		x *Expr[D],
		given Fact,
	) {
		parts := a.Conjuncts(
			given,
			"the source group",
			"the target group",
			"the homomorphism",
			"the source element")
		neutral := a.Have(
			"f preserves the identity",
			"f(H.one) = G.one",
			By(parts[0], parts[1], parts[2], group_homomorphism.MapOne.Read(parts[2])))
		mapped := a.Have(
			"f applied coordinatewise gives the target one-tuple",
			"(λj:num. f(family_cons(x, λi:num. H.one, j))) = «oneTuple»(f(x))",
			Funext(),
			Simp(Fwd(carrier.PrependEntries)),
			Derive(func(d *Argument) {
				d.FixAs[Nat]("j")
				d.Cases(d.Term("j = 0"))
				d.When(
					"coordinate zero",
					func(e *Argument, at Fact) {
						e.Show(
							"read f at x",
							By(at))
					})
				d.Otherwise(
					"padding",
					func(e *Argument, off Fact) {
						e.Show(
							"the image of the identity is the identity",
							By(off, neutral))
					})
			}))
		tuple := a.Have(
			"the source singleton is a valid tuple",
			"family_cons(x, λj:num. H.one) ∈ group_tuples(H, 1)",
			By(parts[3], group_cohomology.GroupTupleOne.At(H, x)))
		a.Show(
			"evaluate the pullback",
			Simp(Fwd(group_cohomology.GroupCochainPullbackDef), Fwd(tuple)),
			By(mapped))
	}),
})}

// oneCoboundaryValues characterizes normalized coboundaries of degree
// one by the values of the coboundary of a single coefficient.
var oneCoboundaryValues = oneCoboundaryValuesThm{family.Add(registry.ProofEntry{
	Name: "oneCoboundaryValues",
	Key:  "prop_a6e55508f6b4c2ec",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). " +
			"∀G:group_ops(C). " +
			"∀M:module_ops(A, B). " +
			"∀act:(C → B → B). " +
			"∀c:((num → C) → B).",
		Hypotheses: []string{
			"group_module(R, G, M, act)",
			"c ∈ fun_module(M.zero, M.carrier, group_tuples(G, 1))",
		},
		Conclusion: "(c ∈ coboundaries(«complex», 1)) ⇔ " +
			"(∃y:B. y ∈ M.carrier ∧ (∀g:C. g ∈ G.carrier ⇒ c(«oneTuple»(g)) = M.add(act(g, y), M.neg(y))))",
		Abbrev: Abbrev{
			{Name: "complex", Text: "group_cochain_complex(R, G, M, act)"},
			{Name: "empty", Text: "λj:num. G.one"},
		},
	}, func(
		b *Argument,
		R *Expr[RingOps[A]],
		G *Expr[GroupOps[C]],
		M *Expr[ModuleOps[A, B]],
		act *Arrow2[C, B, B],
		c *Arrow[Fun[Nat, C], B],
		given Fact,
	) {
		facts := b.Conjuncts(
			given,
			"the group module",
			"c is normalized in degree one")
		complex := b.Have(
			"the group cochain complex",
			"cochain_complex(R, «complex»)",
			By(group_cohomology.GroupCochainComplex.Read(facts[0])))
		mod := group_module.GroupModuleModule.Read(facts[0])
		zero := b.Ctx().Nat(0)
		emptyIn := b.Have(
			"the constant identity sequence is the empty tuple",
			"«empty» ∈ group_tuples(G, 0)",
			BySets(group_cohomology.GroupTuplesZero.At(G)))
		zeroTerms := b.Have(
			"the degree-zero terms are the normalized functions on empty tuples",
			"«complex».terms(0) = fun_module(M.zero, M.carrier, group_tuples(G, 0))",
			Simp(Fwd(group_cohomology.GroupCochainComplexDef), Fwd(chain_complex.ComplexTermsDef)),
			Refl())
		firstImage := b.Have(
			"the first coboundaries are the image of the degree-zero differential",
			"coboundaries(«complex», 1) = image(«complex».d(0), «complex».terms(0))",
			ByArith(cochain_complex.CoboundariesSucc.Read(complex).AsFact().At(zero)))
		at := b.Have(
			"the differential of a zero-cochain at a group element",
			Statement{
				Binders: "∀b:((num → C) → B). ∀g:C.",
				Hypotheses: []string{
					"b(«empty») ∈ M.carrier",
					"g ∈ G.carrier",
				},
				Conclusion: "«complex».d(0, b, «oneTuple»(g)) = M.add(act(g, b(«empty»)), M.neg(b(«empty»)))",
			},
			Derive(func(d *Argument) {
				f, g := d.FixAs[Fun[Fun[Nat, C], B]]("b"), d.FixAs[C]("g")
				in := d.Assume()
				t := d.TermAs[Fun[Nat, C]]("«oneTuple»(g)")
				d.Show(
					"evaluate the degree-zero differential on a one-tuple, whose first entry is g",
					Simp(Fwd(group_cohomology.GroupCochainComplexDef), Fwd(chain_complex.ComplexDifferentialDef)),
					By(
						in,
						mod,
						group_cohomology.GroupTupleOne.At(G, g),
						group_cohomology.GroupCoboundaryZeroAt.At(R, G, M, act, f, t),
						carrier.PrependEntries.At(g, d.TermAs[Fun[Nat, C]]("«empty»"), zero)))
			}))
		b.Iff()
		b.Forward(
			"read the coefficient of a primitive",
			func(d *Argument, boundary Fact) {
				f, pre := d.ObtainAs[Fun[Fun[Nat, C], B]](
					"choose a degree-zero primitive",
					"∃b:((num → C) → B). b ∈ «complex».terms(0) ∧ «complex».d(0, b) = c",
					BySets(boundary, firstImage))
				member := d.Have(
					"the primitive takes a coefficient value on the empty tuple",
					"b(«empty») ∈ M.carrier",
					BySets(pre, zeroTerms, emptyIn, function_module.FunModuleDef))
				y := d.TermAs[B]("b(«empty»)")
				d.Take(y)
				d.Do(SplitConj(
					Case(
						"the value is a coefficient",
						By(member)),
					Case(
						"the coboundary has the stated values",
						Derive(func(e *Argument) {
							g := e.FixAs[C]("g")
							e.Show(
								"compute the coboundary from the primitive's empty tuple",
								By(e.Assume(), pre, member, at.At(f, g)))
						})),
				))
			})
		b.Backward(
			"the displayed values are the coboundary of a zero-cochain",
			func(d *Argument, principal Fact) {
				_, values := d.UnpackAs[B](principal, "y")
				f, primitive := d.LetAs[Fun[Fun[Nat, C], B]](
					"b", "λt:(num → C). COND(t ∈ group_tuples(G, 0), y, M.zero)")
				conditions := d.Conjuncts(
					values,
					"y is a coefficient",
					"the values of the prescribed coboundary")
				zeroIn := d.Have(
					"the coefficient zero is in the carrier",
					"M.zero ∈ M.carrier",
					By(group.OneIn.Read(module.AddGroupOn.Read(mod))))
				form := d.Have(
					"b has normalized values",
					"∀t:(num → C). b(t) ∈ M.carrier ∧ (t ∉ group_tuples(G, 0) ⇒ b(t) = M.zero)",
					Derive(func(e *Argument) {
						e.FixAs[Fun[Nat, C]]("t")
						e.Cases(e.Term("t ∈ group_tuples(G, 0)"))
						e.When(
							"the empty tuple",
							func(k *Argument, valid Fact) {
								k.Show(
									"the chosen value is a coefficient",
									By(conditions[0], valid, primitive))
							})
						e.Otherwise(
							"outside degree zero",
							func(k *Argument, off Fact) {
								k.Show(
									"the prescribed value is the coefficient zero",
									By(off, primitive, zeroIn))
							})
					}))
				term := d.Have(
					"b is a degree-zero cochain",
					"b ∈ «complex».terms(0)",
					BySets(
						form,
						function_module.FunModuleDef.At(
							d.TermAs[B]("M.zero"),
							d.TermAs[Set[B]]("M.carrier"),
							d.TermAs[Set[Fun[Nat, C]]]("group_tuples(G, 0)"))))
				emptyValue := d.Have(
					"b has the chosen value on the empty tuple",
					"b(«empty») = y ∧ b(«empty») ∈ M.carrier",
					By(values, primitive, emptyIn))
				diff := d.Have(
					"the differential of b is c",
					"«complex».d(0, b) = c",
					Funext(),
					Derive(func(e *Argument) {
						t := e.FixAs[Fun[Nat, C]]("t")
						e.Cases(e.Term("t ∈ group_tuples(G, 1)"))
						e.When(
							"a singleton tuple",
							func(k *Argument, member Fact) {
								g := k.TermAs[C]("t(0)")
								index := k.Have(
									"zero is below one",
									"0 < 1",
									ByArith())
								in := k.Have(
									"t(0) belongs to G",
									"t(0) ∈ G.carrier",
									BySets(index, member, group_cohomology.GroupTuplesDef.At(G, k.Ctx().Nat(1))))
								k.Show(
									"a one-tuple is its canonical singleton",
									By(in, member, emptyValue, values, group_cohomology.GroupTupleOneCanonical.At(G, t), at.At(f, g)))
							})
						e.Otherwise(
							"off the one-tuples",
							func(k *Argument, off Fact) {
								rightZero := k.Have(
									"c is zero outside the one-tuples",
									"c(t) = M.zero",
									BySets(off, facts[1], function_module.FunModuleDef))
								k.Show(
									"the differential also takes zero there",
									ByArith(off, rightZero, group_cohomology.GroupCoboundaryOutside.At(R, G, M, act, zero, f, t)))
							})
					}))
				d.Show(
					"the primitive witnesses membership in the coboundaries",
					BySets(term, diff, firstImage))
			})
	}),
})}

// oneCocycleAtIdentity — a one-cocycle vanishes at the identity: the
// crossed law at (1, 1) makes its value there its own double.
var oneCocycleAtIdentity = oneCocycleAtIdentityThm{family.Add(registry.ProofEntry{
	Name: "oneCocycleAtIdentity",
	Key:  "prop_461f8694ab8abb45",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). " +
			"∀G:group_ops(C). " +
			"∀M:module_ops(A, B). " +
			"∀act:(C → B → B). " +
			"∀c:((num → C) → B).",
		Hypotheses: []string{
			"group_module(R, G, M, act)",
			"c ∈ cocycles(group_cochain_complex(R, G, M, act), 1)",
		},
		Conclusion: "c(«oneTuple»(G.one)) = M.zero",
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		G *Expr[GroupOps[C]],
		M *Expr[ModuleOps[A, B]],
		act *Arrow2[C, B, B],
		c *Arrow[Fun[Nat, C], B],
		acted, cocycle Fact,
	) {
		action := group_module.GroupModuleAction.Read(acted)
		groupOn := group_action.ActingGroup.Read(action)
		law := a.Conjuncts(
			a.Have(
				"a cocycle is a normalized crossed map",
				"c ∈ fun_module(M.zero, M.carrier, group_tuples(G, 1)) ∧ "+
					"(∀g h:C. "+
					"    g ∈ G.carrier ∧ h ∈ G.carrier ⇒ "+
					"    c(«oneTuple»(g * h)) = c(«oneTuple»(g)) + act(g, c(«oneTuple»(h))))",
				By(acted, cocycle, group_cohomology.GroupCocycleOneCrossed.At(R, G, M, act, c))),
			"a cocycle is a normalized one-cochain",
			"which satisfies the crossed law")
		one := a.TermAs[C]("G.one")
		u := a.TermAs[B]("c(«oneTuple»(G.one))")
		oneIn := a.Have(
			"the identity belongs to G",
			"G.one ∈ G.carrier",
			By(group.OneIn.Read(groupOn)))
		value := a.Have(
			"the value at the identity is a coefficient",
			"c(«oneTuple»(G.one)) ∈ M.carrier",
			BySets(law[0], oneIn, group_cohomology.GroupTupleOne.At(G, one), function_module.FunModuleDef))
		idempotent := a.Have(
			"the value at the identity is its own double",
			"c(«oneTuple»(G.one)) = M.add(c(«oneTuple»(G.one)), c(«oneTuple»(G.one)))",
			By(
				value,
				oneIn,
				law[1].At(one, one),
				group.LeftIdentityOn.Read(groupOn).AsFact().At(one),
				group_action.ActOne.Read(action).AsFact().At(u)))
		add := module.AddGroupOn.Read(group_module.GroupModuleModule.Read(acted))
		a.Show(
			"cancellation forces the value to be zero",
			By(
				value,
				idempotent,
				group.OneIn.Read(add),
				group.RightIdentityOn.Read(add).AsFact().At(u),
				group.LeftCancelOn.Read(add).AsFact().At(u, u, a.TermAs[B]("M.zero"))))
	}),
})}

// crossedMapFixedValues — A crossed homomorphism vanishing on a normal
// subgroup has fixed values and is constant on right products by the subgroup.
var crossedMapFixedValues = crossedMapFixedValuesThm{family.Add(registry.ProofEntry{
	Name: "crossedMapFixedValues",
	Key:  "prop_86bea8cfabf09518",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). " +
			"∀G:group_ops(C). " +
			"∀M:module_ops(A, B). " +
			"∀act:(C → B → B). " +
			"∀H:set(C). " +
			"∀b:(C → B). " +
			"∀g:C.",
		Hypotheses: []string{
			"group_module(R, G, M, act)",
			"normal_subgroup(G, H)",
			"∀x:C. x ∈ G.carrier ⇒ b(x) ∈ M.carrier",
			"∀x y:C. x ∈ G.carrier ∧ y ∈ G.carrier ⇒ b(G.mul(x, y)) = M.add(b(x), act(x, b(y)))",
			"∀h:C. h ∈ H ⇒ b(h) = M.zero",
			"g ∈ G.carrier",
		},
		Conclusion: "b(g) ∈ group_invariants(restrict_group(G, H), M.carrier, act) ∧ " +
			"(∀h:C. h ∈ H ⇒ b(G.mul(g, h)) = b(g))",
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		G *Expr[GroupOps[C]],
		M *Expr[ModuleOps[A, B]],
		act *Arrow2[C, B, B],
		H *Expr[Set[C]],
		b *Arrow[C, B],
		g *Expr[C],
		given Fact,
	) {
		parts := a.Conjuncts(
			given,
			"the action is linear",
			"H is normal",
			"b takes module values",
			"b satisfies the crossed law",
			"b vanishes on H",
			"g lies in G")
		inG := parts[5]
		coefficients := group_module.GroupModuleModule.Read(parts[0])
		action := group_module.GroupModuleAction.Read(parts[0])
		groupOn := a.Have(
			"G is a group",
			"group_on(G)",
			By(group_action.ActingGroup.Read(action)))
		subgroup := a.Have(
			"H is a subgroup",
			"subgroup(G, H)",
			By(group.NormalSubgroupSubgroup.Read(parts[1])))
		hSubset := group.SubgroupSubset.Read(subgroup)
		additive := module.AddGroupOn.Read(coefficients)
		bIn := a.Have(
			"b(g) lies in the coefficient carrier",
			"b(g) ∈ M.carrier",
			By(inG, parts[2].At(g)))
		gLinear := a.Have(
			"g acts linearly",
			"module_homomorphism(R, M, M, act(g))",
			By(inG, group_module.GroupModuleLinear.Read(parts[0])))
		rightFixed := a.Have(
			"multiplication on the right by H preserves b(g)",
			"∀h:C. h ∈ H ⇒ b(G.mul(g, h)) = b(g)",
			Derive(func(c *Argument) {
				h := c.FixAs[C]("h")
				member := c.Assume()
				groupMember := c.Have(
					"h belongs to the ambient group",
					"h ∈ G.carrier",
					BySets(member, hSubset))
				law := c.Have(
					"the crossed law at g and h",
					"b(G.mul(g, h)) = M.add(b(g), act(g, b(h)))",
					By(inG, groupMember, parts[3].At(g, h)))
				c.Show(
					"the zero value at h makes the added term zero",
					By(
						member,
						bIn,
						law,
						parts[4].At(h),
						module_homomorphism.HomZero.Read(gLinear),
						group.RightIdentityOn.Read(additive)))
			}))
		translatedFixed := a.Have(
			"each element of H fixes b(g)",
			"∀h:C. h ∈ H ⇒ act(h, b(g)) = b(g)",
			Derive(func(c *Argument) {
				h := c.FixAs[C]("h")
				member := c.Assume()
				hIn := c.Have(
					"h belongs to the ambient group",
					"h ∈ G.carrier",
					BySets(member, hSubset))
				inverse := c.Have(
					"the inverse of g belongs to G",
					"G.inv(g) ∈ G.carrier",
					By(groupOn, inG, group.InvIn))
				gInverse := c.TermAs[C]("G.inv(g)")
				k := c.TermAs[C]("G.mul(G.mul(G.inv(g), h), g)")
				conjugate := c.Have(
					"the conjugate of h by the inverse of g lies in H",
					"G.mul(G.mul(G.inv(g), h), g) ∈ H",
					By(
						Normalized,
						groupOn,
						inG,
						inverse,
						member,
						group.InvInvOn.At(G, g),
						group.NormalSubgroupConjugate.Read(parts[1]).AsFact().At(gInverse, h)))
				hg := c.TermAs[C]("G.mul(h, g)")
				hgIn := c.Have(
					"the product h times g belongs to G",
					"G.mul(h, g) ∈ G.carrier",
					By(groupOn, hIn, inG, group.MulIn.At(G, h, g)))
				reordered := c.Have(
					"h times g is g times the conjugate",
					"G.mul(h, g) = G.mul(g, G.mul(G.mul(G.inv(g), h), g))",
					By(
						groupOn,
						inG,
						hIn,
						inverse,
						hgIn,
						group.AssocOn.At(G, gInverse, h, g),
						group.MulInvCancelLeftOn.At(G, g, hg)))
				value := c.Have(
					"b(hg) equals b(g)",
					"b(G.mul(h, g)) = b(g)",
					By(reordered, conjugate, rightFixed.At(k)))
				hb := c.Have(
					"h acting on b(g) is a coefficient vector",
					"act(h, b(g)) ∈ M.carrier",
					By(hIn, bIn, At(group_action.ActIn.Read(action), h, b.Apply(g))))
				c.Show(
					"the crossed law gives the same value as h acting on b(g)",
					By(
						Normalized,
						hIn,
						inG,
						member,
						value,
						hb,
						parts[3].At(h, g),
						parts[4].At(h),
						group.LeftIdentityOn.Read(additive)))
			}))
		a.Show(
			"the crossed map descends with fixed values",
			Simp(Fwd(group_module.GroupInvariantsMembership), Fwd(group.RestrictGroupDef)),
			By(bIn, translatedFixed, rightFixed))
	}),
})}

// crossedMapFactorsThroughQuotient — A crossed map that vanishes on the
// normal subgroup descends to a crossed map with values in the fixed module.
var crossedMapFactorsThroughQuotient = crossedMapFactorsThroughQuotientThm{family.Add(registry.ProofEntry{
	Name: "crossedMapFactorsThroughQuotient",
	Key:  "prop_7023991fee68c13c",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). " +
			"∀G:group_ops(C). " +
			"∀M:module_ops(A, B). " +
			"∀act:(C → B → B). " +
			"∀H:set(C). " +
			"∀b:(C → B).",
		Hypotheses: []string{
			"group_module(R, G, M, act)",
			"normal_subgroup(G, H)",
			"∀g:C. g ∈ G.carrier ⇒ b(g) ∈ M.carrier",
			"∀g h:C. g ∈ G.carrier ∧ h ∈ G.carrier ⇒ b(G.mul(g, h)) = M.add(b(g), act(g, b(h)))",
			"∀h:C. h ∈ H ⇒ b(h) = M.zero",
		},
		Conclusion: "∃q:(set(C) → B). " +
			"    (∀g:C. g ∈ G.carrier ⇒ q(coset_map(G.mul, H)(g)) = b(g)) ∧ " +
			"    (∀X:set(C). X ∈ quotient_group(G, H).carrier ⇒ q(X) ∈ «fixedVectors») ∧ " +
			"    (∀X Y:set(C). " +
			"        X ∈ quotient_group(G, H).carrier ∧ Y ∈ quotient_group(G, H).carrier ⇒ " +
			"        q(quotient_group(G, H).mul(X, Y)) = M.add(q(X), coset_action(act, X, q(Y))))",
		Abbrev: Abbrev{
			{Name: "fixedVectors", Text: "group_invariants(restrict_group(G, H), M.carrier, act)"},
		},
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		G *Expr[GroupOps[C]],
		M *Expr[ModuleOps[A, B]],
		act *Arrow2[C, B, B],
		H *Expr[Set[C]],
		b *Arrow[C, B],
		given Fact,
	) {
		parts := a.Conjuncts(
			given,
			"the group acts on M",
			"H is normal",
			"b has module values",
			"b is crossed",
			"b vanishes on H")
		X := a.TermAs[Set[B]]("M.carrier")
		pi := a.TermAs[Fun[C, Set[C]]]("coset_map(G.mul, H)")
		carrier := a.TermAs[Set[C]]("G.carrier")
		action := group_module.GroupModuleAction.Read(parts[0])
		onG := a.Have(
			"the acting group is a group",
			"group_on(G)",
			By(group_action.ActingGroup.Read(action)))
		subgroup := a.Have(
			"H is a subgroup",
			"subgroup(G, H)",
			By(group.NormalSubgroupSubgroup.Read(parts[1])))
		projection := a.Have(
			"the projection is an onto homomorphism",
			"group_homomorphism(G, quotient_group(G, H), coset_map(G.mul, H)) ∧ "+
				"image(coset_map(G.mul, H), G.carrier) = quotient_group(G, H).carrier",
			By(onG, parts[1], quotient_group.QuotientProjectionOn.At(G, H)))
		maps := a.Conjuncts(
			projection,
			"the projection is a homomorphism",
			"the projection is onto")
		fixed := a.Have(
			"b takes fixed values and ignores right factors in H",
			"∀g:C. g ∈ G.carrier ⇒ b(g) ∈ «fixedVectors» ∧ (∀h:C. h ∈ H ⇒ b(G.mul(g, h)) = b(g))",
			By(given, At(crossedMapFixedValues, R, G, M, act, H, b)))
		fibres := a.Have(
			"b agrees on fibres of the coset projection",
			Statement{
				Binders: "∀g h:C.",
				Hypotheses: []string{
					"g ∈ G.carrier",
					"h ∈ G.carrier",
					"coset_map(G.mul, H)(g) = coset_map(G.mul, H)(h)",
				},
				Conclusion: "b(g) = b(h)",
			},
			Derive(func(c *Argument) {
				g := c.FixAs[C]("g")
				h := c.FixAs[C]("h")
				members := c.Assume()
				inH := c.Have(
					"the elements differ by a right factor in H",
					"G.mul(G.inv(g), h) ∈ H",
					By(onG, subgroup, members, group.CosetMapDef, group.LeftCosetEqOn.At(G, g, h, H)))
				ignores := c.Have(
					"b is unchanged by the offset",
					"b(G.mul(g, G.mul(G.inv(g), h))) = b(g)",
					By(members, inH, fixed.At(g)))
				c.Show(
					"multiplying g by the offset gives h",
					By(Normalized, members, onG, ignores, group.MulInvCancelLeftOn.At(G, g, h)))
			}))
		q, qDef := a.LetAs[Fun[Set[C], B]](
			"q", "λD:set(C). b(inverse_on(G.carrier, coset_map(G.mul, H), D))")
		agrees := a.Have(
			"the descended function gives b on every representative",
			"∀g:C. g ∈ G.carrier ⇒ q(coset_map(G.mul, H)(g)) = b(g)",
			Derive(func(c *Argument) {
				g := c.FixAs[C]("g")
				member := c.Assume()
				D := c.TermAs[Set[C]]("coset_map(G.mul, H)(g)")
				chosen := c.TermAs[C]("inverse_on(G.carrier, coset_map(G.mul, H), coset_map(G.mul, H)(g))")
				onImage := c.Have(
					"the coset is in the image of the projection",
					"coset_map(G.mul, H)(g) ∈ image(coset_map(G.mul, H), G.carrier)",
					BySets(member))
				c.Show(
					"any chosen representative gives the same value",
					By(
						qDef,
						member,
						onImage,
						fibres.At(g, chosen),
						functions.InverseOnRight.At(carrier, pi, D),
						functions.InverseOnIn.At(carrier, pi, D)))
			}))
		valued := a.Have(
			"the descended function takes fixed values",
			"∀D:set(C). D ∈ quotient_group(G, H).carrier ⇒ q(D) ∈ «fixedVectors»",
			Derive(func(c *Argument) {
				D := c.FixAs[Set[C]]("D")
				member := c.Assume()
				rep := c.TermAs[C]("inverse_on(G.carrier, coset_map(G.mul, H), D)")
				c.Show(
					"its value is b at a representative",
					By(qDef, member, maps[1], fixed.At(rep), functions.InverseOnIn.At(carrier, pi, D)))
			}))
		crossed := a.Have(
			"the descended function satisfies the crossed law",
			Statement{
				Binders:    "∀D E:set(C).",
				Hypotheses: []string{"D ∈ quotient_group(G, H).carrier", "E ∈ quotient_group(G, H).carrier"},
				Conclusion: "q(quotient_group(G, H).mul(D, E)) = M.add(q(D), coset_action(act, D, q(E)))",
			},
			Derive(func(c *Argument) {
				c.FixAs[Set[C]]("D")
				c.FixAs[Set[C]]("E")
				members := c.Assume()
				g, gRep := c.ObtainAs[C](
					"a representative of D",
					"∃g:C. g ∈ G.carrier ∧ coset_map(G.mul, H)(g) = D",
					BySets(members, maps[1]))
				h, hRep := c.ObtainAs[C](
					"a representative of E",
					"∃h:C. h ∈ G.carrier ∧ coset_map(G.mul, H)(h) = E",
					BySets(members, maps[1]))
				gh := c.TermAs[C]("G.mul(g, h)")
				acts := c.Have(
					"D acts on q(E) as g does on b(h)",
					"coset_action(act, D, q(E)) = act(g, b(h))",
					By(
						Normalized,
						action,
						subgroup,
						agrees.At(h),
						fixed.At(h),
						gRep,
						hRep,
						At(group_module.CosetActionOnRepresentative, G, X, act, H, g, b.Apply(h))))
				c.Show(
					"apply the crossed law at the two representatives",
					By(
						onG,
						gRep,
						hRep,
						acts,
						agrees.At(g),
						agrees.At(h),
						agrees.At(gh),
						parts[3].At(g, h),
						group.MulIn.At(G, g, h),
						maps[0],
						group_homomorphism.MapMul.Read(maps[0]).AsFact().At(g, h)))
			}))
		a.Take(q)
		a.Show(
			"the descended crossed map has all three properties",
			By(agrees, valued, crossed))
	}),
})}

// oneCocycleDescent — a one-cocycle of G whose values vanish on the normal
// subgroup H descends to G/H: it is the inflation of a one-cocycle of G/H
// with values in the invariants of H.
var oneCocycleDescent = oneCocycleDescentThm{family.Add(registry.ProofEntry{
	Name: "oneCocycleDescent",
	Key:  "prop_dee0ede4c6b85c98",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). " +
			"∀G:group_ops(C). " +
			"∀M:module_ops(A, B). " +
			"∀act:(C → B → B). " +
			"∀H:set(C). " +
			"∀c:((num → C) → B).",
		Hypotheses: []string{
			"group_module(R, G, M, act)", "normal_subgroup(G, H)",
			"c ∈ cocycles(group_cochain_complex(R, G, M, act), 1)",
			"∀h:C. h ∈ H ⇒ c(«oneTuple»(h)) = M.zero",
		},
		Conclusion: "∃q:((num → set(C)) → B). " +
			"    q ∈ cocycles(«quotient complex», 1) ∧ " +
			"    group_cochain_pullback(G, M, coset_map(G.mul, H), 1, q) = c",
		Abbrev: Abbrev{
			{Name: "fixed set", Text: "group_invariants(restrict_group(G, H), M.carrier, act)"},
			{Name: "fixed", Text: "restrict_module(M, «fixed set»)"},
			{Name: "quotient complex", Text: "group_cochain_complex(R, " +
				"    quotient_group(G, H), " +
				"    «fixed», " +
				"    coset_action(act))"},
			{Name: "value", Text: "λg:C. c(«oneTuple»(g))"},
		},
	}, func(
		b *Argument,
		R *Expr[RingOps[A]],
		G *Expr[GroupOps[C]],
		M *Expr[ModuleOps[A, B]],
		act *Arrow2[C, B, B],
		H *Expr[Set[C]],
		c *Arrow[Fun[Nat, C], B],
		given Fact,
	) {
		h := b.Conjuncts(
			given,
			"the group module",
			"H is normal",
			"the cocycle",
			"vanishing on H")
		law := b.Conjuncts(
			b.Have(
				"a cocycle is a normalized crossed map",
				"c ∈ fun_module(M.zero, M.carrier, group_tuples(G, 1)) ∧ "+
					"(∀g h:C. g ∈ G.carrier ∧ h ∈ G.carrier ⇒ «value»(g * h) = «value»(g) + act(g, «value»(h)))",
				By(h[0], h[2], group_cohomology.GroupCocycleOneCrossed.At(R, G, M, act, c))),
			"a cocycle is a normalized one-cochain",
			"which satisfies the crossed law")
		Q := b.TermAs[GroupOps[Set[C]]]("quotient_group(G, H)")
		N := b.TermAs[ModuleOps[A, B]]("«fixed»")
		π := b.TermAs[Fun[C, Set[C]]]("coset_map(G.mul, H)")
		actN := b.TermAs[Fun2[Set[C], B, B]]("coset_action(act)")
		action := group_module.GroupModuleAction.Read(h[0])
		GOn := group_action.ActingGroup.Read(action).AsFact()
		QOn := b.Have(
			"the quotient is a group",
			"group_on(quotient_group(G, H))",
			By(GOn, h[1], quotient_group.QuotientGroupOn.At(G, H)))
		projection := b.Have(
			"the quotient projection is a group homomorphism",
			"group_homomorphism(G, quotient_group(G, H), coset_map(G.mul, H))",
			By(GOn, h[1], quotient_group.QuotientProjectionOn.At(G, H)))
		qModule := b.Have(
			"the invariants form a module for the quotient group",
			"group_module(R, quotient_group(G, H), «fixed», coset_action(act))",
			By(h[0], h[1], At(group_module.QuotientInvariantsModule, R, G, M, act, H)))
		NOn := group_module.GroupModuleModule.Read(qModule)
		values := b.Have(
			"the ambient singleton values lie in the module",
			"∀g:C. g ∈ G.carrier ⇒ «value»(g) ∈ M.carrier",
			Derive(func(a *Argument) {
				g := a.FixAs[C]("g")
				a.Show(
					"the canonical singleton is a valid tuple",
					BySets(a.Assume(), law[0], group_cohomology.GroupTupleOne.At(G, g), function_module.FunModuleDef))
			}))
		qValue, descended := b.ObtainAs[Fun[Set[C], B]](
			"descend the values to the quotient",
			"∃v:(set(C) → B). "+
				"    (∀g:C. g ∈ G.carrier ⇒ v(coset_map(G.mul, H)(g)) = «value»(g)) ∧ "+
				"    (∀x:set(C). x ∈ quotient_group(G, H).carrier ⇒ v(x) ∈ «fixed set») ∧ "+
				"    (∀x y:set(C). "+
				"        x ∈ quotient_group(G, H).carrier ∧ y ∈ quotient_group(G, H).carrier ⇒ "+
				"        v(quotient_group(G, H).mul(x, y)) = M.add(v(x), coset_action(act, x, v(y))))",
			By(
				h[0],
				h[1],
				h[3],
				values,
				law[1],
				At(crossedMapFactorsThroughQuotient, R, G, M, act, H, b.TermAs[Fun[C, B]]("«value»"))))
		laws := b.Conjuncts(
			descended,
			"values on coset representatives",
			"values in the invariants",
			"the crossed relation on the quotient")
		good := b.Have(
			"the quotient values are in the invariant carrier",
			"∀x:set(C). x ∈ quotient_group(G, H).carrier ⇒ v(x) ∈ «fixed».carrier",
			By(laws[1]))
		q, defined := b.LetAs[Fun[Fun[Nat, Set[C]], B]](
			"q", "λt:(num → set(C)). COND(t ∈ group_tuples(quotient_group(G, H), 1), v(t(0)), «fixed».zero)")
		normalized := b.Have(
			"the normalized quotient cochain has the prescribed values",
			"q ∈ fun_module(«fixed».zero, «fixed».carrier, group_tuples(quotient_group(G, H), 1)) ∧ "+
				"(∀x:set(C). x ∈ quotient_group(G, H).carrier ⇒ q(«quotientOneTuple»(x)) = v(x))",
			By(
				defined,
				good,
				group.OneIn.Read(module.AddGroupOn.Read(NOn)),
				At(oneCochainCoordinates, Q, N, qValue)))
		pieces := b.Conjuncts(
			normalized,
			"the quotient one-cochain",
			"its singleton values")
		qCrossed := b.Have(
			"the normalized quotient cochain satisfies the crossed relation",
			Statement{
				Binders: "∀x y:set(C).",
				Hypotheses: []string{
					"x ∈ quotient_group(G, H).carrier",
					"y ∈ quotient_group(G, H).carrier",
				},
				Conclusion: "q(«quotientOneTuple»(quotient_group(G, H).mul(x, y))) = " +
					"«fixed».add(q(«quotientOneTuple»(x)), coset_action(act, x, q(«quotientOneTuple»(y))))",
			},
			Derive(func(a *Argument) {
				x, y := a.FixAs[Set[C]]("x"), a.FixAs[Set[C]]("y")
				in := a.Assume()
				xy := a.TermAs[Set[C]]("quotient_group(G, H).mul(x, y)")
				a.Show(
					"apply the crossed relation of the descended values",
					By(
						in,
						group.MulIn.Read(QOn).AsFact().At(x, y),
						pieces[1].At(x),
						pieces[1].At(y),
						pieces[1].At(xy),
						laws[2].At(x, y),
						module_record.RestrictModuleDef,
						module_record.ModAddDef))
			}))
		closed := b.Have(
			"the descended cochain is closed",
			"q ∈ cocycles(«quotient complex», 1)",
			By(pieces[0], qModule, qCrossed, group_cohomology.GroupCocycleOneCrossed.At(R, Q, N, actN, q)))
		equal := b.Have(
			"the quotient cochain inflates to c",
			"group_cochain_pullback(G, M, coset_map(G.mul, H), 1, q) = c",
			Funext(),
			Derive(func(a *Argument) {
				t := a.FixAs[Fun[Nat, C]]("t")
				a.Cases(a.Term("t ∈ group_tuples(G, 1)"))
				a.When(
					"a canonical singleton of G",
					func(d *Argument, valid Fact) {
						g := d.TermAs[C]("t(0)")
						D := d.TermAs[Set[C]]("coset_map(G.mul, H)(t(0))")
						fits := d.Have(
							"zero is below one",
							"0 < 1",
							ByArith())
						member := d.Have(
							"the entry lies in G",
							"t(0) ∈ G.carrier",
							BySets(valid, fits, group_cohomology.GroupTuplesDef.At(G, d.Ctx().Nat(1))))
						d.Show(
							"the descended value agrees with the old singleton value",
							By(
								GOn,
								QOn,
								projection,
								member,
								valid,
								laws[0].At(g),
								pieces[1].At(D),
								group_homomorphism.MapIn.Read(projection).AsFact().At(g),
								group_cohomology.GroupTupleOneCanonical.At(G, t),
								At(pullbackSingleton, Q, G, M, π, q, g)))
					})
				a.Otherwise(
					"off the one-tuples",
					func(d *Argument, off Fact) {
						d.Show(
							"both cochains vanish off the tuples",
							Simp(Fwd(group_cohomology.GroupCochainPullbackDef), Fwd(off)),
							BySets(off, law[0], function_module.FunModuleDef))
					})
			}))
		b.Take(q)
		b.Show(
			"the descended cocycle inflates to the original one",
			By(closed, equal))
	}),
})}

// oneRestrictionBoundaryReduction — a one-cocycle of G whose restriction to
// the normal subgroup H is a coboundary is an inflated cocycle of G/H plus
// a coboundary of G: subtract the coboundary of the primitive found on H,
// and what is left vanishes on H and descends.
var oneRestrictionBoundaryReduction = oneRestrictionBoundaryReductionThm{family.Add(registry.ProofEntry{
	Name: "oneRestrictionBoundaryReduction",
	Key:  "prop_6f92fe3b2378e00f",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). " +
			"∀G:group_ops(C). " +
			"∀M:module_ops(A, B). " +
			"∀act:(C → B → B). " +
			"∀H:set(C). " +
			"∀c:((num → C) → B).",
		Hypotheses: []string{
			"group_module(R, G, M, act)",
			"normal_subgroup(G, H)",
			"c ∈ cocycles(«complex», 1)",
			"«res»(c) ∈ coboundaries(«sub complex», 1)",
		},
		Conclusion: "∃q:((num → set(C)) → B). ∃b:((num → C) → B). " +
			"    q ∈ cocycles(«quotient complex», 1) ∧ " +
			"    b ∈ coboundaries(«complex», 1) ∧ " +
			"    c = «complex».add(«infl»(q), b)",
		Abbrev: Abbrev{
			{Name: "fixed", Text: "restrict_module(M, group_invariants(restrict_group(G, H), M.carrier, act))"},
			{Name: "complex", Text: "group_cochain_complex(R, G, M, act)"},
			{Name: "sub complex", Text: "group_cochain_complex(R, restrict_group(G, H), M, act)"},
			{Name: "quotient complex", Text: "group_cochain_complex(R, " +
				"    quotient_group(G, H), " +
				"    «fixed», " +
				"    coset_action(act))"},
			{Name: "res", Text: "group_cochain_pullback(restrict_group(G, H), M, λx:C. x, 1)"},
			{Name: "infl", Text: "group_cochain_pullback(G, M, coset_map(G.mul, H), 1)"},
		},
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		G *Expr[GroupOps[C]],
		M *Expr[ModuleOps[A, B]],
		act *Arrow2[C, B, B],
		H *Expr[Set[C]],
		c *Arrow[Fun[Nat, C], B],
		given Fact,
	) {
		h := a.Conjuncts(
			given,
			"the ambient group module",
			"the normal subgroup",
			"the ambient cocycle",
			"the restricted coboundary")
		HGroup := a.TermAs[GroupOps[C]]("restrict_group(G, H)")
		rc := a.TermAs[Fun[Fun[Nat, C], B]]("«res»(c)")
		one := a.Ctx().Nat(1)
		sub := a.Have(
			"H is a subgroup",
			"subgroup(G, H)",
			By(group.NormalSubgroupSubgroup.Read(h[1])))
		HMod := a.Have(
			"H acts linearly on M",
			"group_module(R, restrict_group(G, H), M, act)",
			By(h[0], sub, At(group_module.GroupModuleRestrict, R, G, M, act, H)))
		MOn := group_module.GroupModuleModule.Read(h[0])
		complex := a.Have(
			"the ambient cochains form a complex",
			"cochain_complex(R, «complex»)",
			By(group_cohomology.GroupCochainComplex.Read(h[0])))
		subComplex := a.Have(
			"the subgroup cochains form a complex",
			"cochain_complex(R, «sub complex»)",
			By(group_cohomology.GroupCochainComplex.Read(HMod)))
		subCocycle := a.Have(
			"the restricted coboundary is a cocycle",
			"«res»(c) ∈ cocycles(«sub complex», 1)",
			BySets(h[3], cochain_complex.CoboundariesSubsetCocycles.Read(subComplex).AsFact().At(one)))
		subNormal := a.Have(
			"so a normalized one-cochain",
			"«res»(c) ∈ fun_module(M.zero, M.carrier, group_tuples(restrict_group(G, H), 1))",
			By(subCocycle, group_cohomology.GroupCocycleCondition.At(R, HGroup, M, act, one, rc)))
		y, primitive := a.ObtainAs[B](
			"take a primitive of the restriction",
			"∃y:B. "+
				"    y ∈ M.carrier ∧ "+
				"    (∀g:C. "+
				"        g ∈ restrict_group(G, H).carrier ⇒ "+
				"        «res»(c, family_cons(g, λj:num. restrict_group(G, H).one)) = M.add(act(g, y), M.neg(y)))",
			By(HMod, h[3], subNormal, At(oneCoboundaryValues, R, HGroup, M, act, rc)))
		yParts := a.Conjuncts(
			primitive,
			"the primitive is a coefficient",
			"the values of its coboundary on H")
		b, bDef := a.LetAs[Fun[Fun[Nat, C], B]]("b",
			"λt:(num → C). COND(t ∈ group_tuples(G, 1), M.add(act(t(0), y), M.neg(y)), M.zero)")
		principal := a.TermAs[Fun[C, B]]("λg:C. M.add(act(g, y), M.neg(y))")
		add := module.AddGroupOn.Read(MOn)
		values := a.Have(
			"the values g·y − y are coefficients",
			"∀g:C. g ∈ G.carrier ⇒ M.add(act(g, y), M.neg(y)) ∈ M.carrier",
			Derive(func(d *Argument) {
				g := d.FixAs[C]("g")
				gy, ny := d.TermAs[B]("act(g, y)"), d.TermAs[B]("M.neg(y)")
				d.Show(
					"action, negation and addition keep the carrier",
					By(
						d.Assume(),
						yParts[0],
						At(group_action.ActIn.Read(group_module.GroupModuleAction.Read(h[0])), g, y),
						group.InvIn.Read(add).AsFact().At(y),
						group.MulIn.Read(add).AsFact().At(gy, ny)))
			}))
		coords := a.Have(
			"b is the normalized one-cochain with the values g·y − y",
			"b ∈ fun_module(M.zero, M.carrier, group_tuples(G, 1)) ∧ "+
				"(∀g:C. g ∈ G.carrier ⇒ b(«oneTuple»(g)) = M.add(act(g, y), M.neg(y)))",
			By(bDef, values, group.OneIn.Read(add), At(oneCochainCoordinates, G, M, principal)))
		bParts := a.Conjuncts(
			coords,
			"b is a normalized one-cochain",
			"its values")
		bBoundary := a.Have(
			"b is the coboundary of y",
			"b ∈ coboundaries(«complex», 1)",
			By(h[0], bParts[0], bParts[1], yParts[0], At(oneCoboundaryValues, R, G, M, act, b)))
		bClosed := a.Have(
			"the ambient boundary is closed",
			"b ∈ cocycles(«complex», 1)",
			BySets(bBoundary, cochain_complex.CoboundariesSubsetCocycles.Read(complex).AsFact().At(one)))
		degree := a.Have(
			"the first term is a module",
			"module_on(R, complex_module(«complex», 1))",
			By(cochain_complex.CochainModules.Read(complex).AsFact().At(one)))
		cocycles := a.Have(
			"the one-cocycles form a submodule",
			"submodule(R, complex_module(«complex», 1), cocycles(«complex», 1))",
			By(cochain_complex.CocyclesSubmodule.Read(complex).AsFact().At(one)))
		diff, difference := a.LetAs[Fun[Fun[Nat, C], B]]("r", "«complex».add(c, «complex».neg(b))")
		neg := a.TermAs[Fun[Fun[Nat, C], B]]("«complex».neg(b)")
		negClosed := a.Have(
			"the negative of the boundary is a cocycle",
			"«complex».neg(b) ∈ cocycles(«complex», 1)",
			By(bClosed, submodule.SubmoduleNeg.Read(cocycles).AsFact().At(b)))
		diffClosed := a.Have(
			"the difference is a cocycle",
			"r ∈ cocycles(«complex», 1)",
			By(h[2], difference, negClosed, submodule.SubmoduleAdd.Read(cocycles).AsFact().At(c, neg)))
		cTerm := a.Have(
			"c lies in the first ambient term",
			"c ∈ «complex».terms(1)",
			BySets(h[2], cochain_complex.CocyclesDef))
		bTerm := a.Have(
			"b lies in the first ambient term",
			"b ∈ «complex».terms(1)",
			BySets(bClosed, cochain_complex.CocyclesDef))
		cNormal := a.Have(
			"c is a normalized one-cochain",
			"c ∈ fun_module(M.zero, M.carrier, group_tuples(G, 1))",
			By(h[2], group_cohomology.GroupCocycleCondition.At(R, G, M, act, one, c)))
		agree := a.Have(
			"c and b agree on H",
			"∀g:C. g ∈ H ⇒ c(«oneTuple»(g)) = b(«oneTuple»(g))",
			Derive(func(d *Argument) {
				g := d.FixAs[C]("g")
				in := d.Assume()
				member := d.Have(
					"the subgroup element belongs to G",
					"g ∈ G.carrier",
					BySets(in, group.SubgroupSubset.Read(sub)))
				tuple := d.Have(
					"the singleton is a subgroup tuple",
					"«oneTuple»(g) ∈ group_tuples(restrict_group(G, H), 1)",
					By(in, group_cohomology.GroupTupleOne.At(HGroup, g), group.RestrictGroupDef))
				rValue := d.Have(
					"restriction reads the same tuple",
					"«res»(c, «oneTuple»(g)) = c(«oneTuple»(g))",
					Simp(Fwd(group_cohomology.GroupCochainPullbackDef), Fwd(tuple)),
					Basic())
				d.Show(
					"the primitive gives the same value on the subgroup",
					By(in, member, yParts[1], rValue, bParts[1].At(g), group.RestrictGroupDef))
			}))
		vanishes := a.Have(
			"the adjusted cocycle vanishes at subgroup elements",
			"∀g:C. g ∈ H ⇒ r(«oneTuple»(g)) = M.zero",
			Derive(func(d *Argument) {
				g := d.FixAs[C]("g")
				in := d.Assume()
				u := d.TermAs[B]("c(«oneTuple»(g))")
				member := d.Have(
					"g lies in the ambient group",
					"g ∈ G.carrier",
					BySets(in, group.SubgroupSubset.Read(sub)))
				value := d.Have(
					"the value of c is a coefficient",
					"c(«oneTuple»(g)) ∈ M.carrier",
					BySets(member, cNormal, group_cohomology.GroupTupleOne.At(G, g), function_module.FunModuleDef))
				cancel := d.Have(
					"a coefficient cancels with its negative",
					"M.add(c(«oneTuple»(g)), M.neg(c(«oneTuple»(g)))) = M.zero",
					By(value, group.RightInverseOn.Read(add).AsFact().At(u)))
				d.Show(
					"subtract the equal singleton values",
					difference.Rw(),
					Simp(
						Fwd(group_cohomology.GroupCochainComplexDef),
						Fwd(chain_complex.ComplexAddDef),
						Fwd(chain_complex.ComplexNegDef),
						Fwd(function_module.FunAddDef),
						Fwd(function_module.FunNegDef)),
					By(in, agree.At(g), cancel))
			}))
		q, descent := a.ObtainAs[Fun[Fun[Nat, Set[C]], B]](
			"descend the adjusted cocycle",
			"∃q:((num → set(C)) → B). q ∈ cocycles(«quotient complex», 1) ∧ «infl»(q) = r",
			By(h[0], h[1], diffClosed, vanishes, At(oneCocycleDescent, R, G, M, act, H, diff)))
		a.Take(q)
		a.Take(b)
		a.Show(
			"adding the boundary back recovers the original cocycle",
			By(
				descent,
				bBoundary,
				difference,
				cTerm,
				bTerm,
				chain_complex.ComplexModuleDef,
				module_record.ModCarrierDef,
				module_record.ModAddDef,
				module_record.ModNegDef,
				group.InvMulCancelRightOn.Read(module.AddGroupOn.Read(degree)).AsFact().At(b, c)))
	}),
})}

// oneInflationRestrictionBoundary shows that the restriction of an
// inflated one-cocycle has zero values and hence is a coboundary.
var oneInflationRestrictionBoundary = oneInflationRestrictionBoundaryThm{family.Add(registry.ProofEntry{
	Name: "oneInflationRestrictionBoundary",
	Key:  "prop_bf5b554d082bf8e0",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). " +
			"∀G:group_ops(C). " +
			"∀M:module_ops(A, B). " +
			"∀act:(C → B → B). " +
			"∀H:set(C). " +
			"∀q:((num → set(C)) → B).",
		Hypotheses: []string{
			"group_module(R, G, M, act)",
			"normal_subgroup(G, H)",
			"q ∈ cocycles(«quotient complex», 1)",
		},
		Conclusion: "«res»(«infl»(q)) ∈ coboundaries(«sub complex», 1)",
		Abbrev: Abbrev{
			{Name: "fixed", Text: "restrict_module(M, group_invariants(restrict_group(G, H), M.carrier, act))"},
			{Name: "sub complex", Text: "group_cochain_complex(R, restrict_group(G, H), M, act)"},
			{Name: "quotient complex", Text: "group_cochain_complex(R, " +
				"    quotient_group(G, H), " +
				"    «fixed», " +
				"    coset_action(act))"},
			{Name: "res", Text: "group_cochain_pullback(restrict_group(G, H), M, λx:C. x, 1)"},
			{Name: "infl", Text: "group_cochain_pullback(G, M, coset_map(G.mul, H), 1)"},
		},
	}, func(
		b *Argument,
		R *Expr[RingOps[A]],
		G *Expr[GroupOps[C]],
		M *Expr[ModuleOps[A, B]],
		act *Arrow2[C, B, B],
		H *Expr[Set[C]],
		q *Arrow[Fun[Nat, Set[C]], B],
		given Fact,
	) {
		h := b.Conjuncts(
			given,
			"the ambient group module",
			"H is normal",
			"the quotient cocycle")
		Q := b.TermAs[GroupOps[Set[C]]]("quotient_group(G, H)")
		N := b.TermAs[ModuleOps[A, B]]("«fixed»")
		π := b.TermAs[Fun[C, Set[C]]]("coset_map(G.mul, H)")
		subG := b.TermAs[GroupOps[C]]("restrict_group(G, H)")
		quotAction := b.TermAs[Fun2[Set[C], B, B]]("coset_action(act)")
		zero, one := b.Ctx().Nat(0), b.Ctx().Nat(1)
		action := group_module.GroupModuleAction.Read(h[0])
		GOn := group_action.ActingGroup.Read(action).AsFact()
		sub := b.Have(
			"H is a subgroup",
			"subgroup(G, H)",
			By(group.NormalSubgroupSubgroup.Read(h[1])))
		QOn := b.Have(
			"the quotient is a group",
			"group_on(quotient_group(G, H))",
			By(GOn, h[1], quotient_group.QuotientGroupOn.At(G, H)))
		projection := b.Have(
			"the quotient projection is a homomorphism",
			"group_homomorphism(G, quotient_group(G, H), coset_map(G.mul, H))",
			By(GOn, h[1], quotient_group.QuotientProjectionOn.At(G, H)))
		kernel := b.Have(
			"H is the kernel of the projection",
			"group_kernel(quotient_group(G, H).one, G.carrier, coset_map(G.mul, H)) = H",
			By(
				GOn,
				sub,
				quotient_group.ProjectionKernelOn.At(G, H),
				quotient_group.QuotientGroupDef.At(G, H),
				group.GroupOneDef))
		fixedMod := b.Have(
			"the quotient acts on the fixed module",
			"group_module(R, quotient_group(G, H), «fixed», coset_action(act))",
			By(h[0], h[1], At(group_module.QuotientInvariantsModule, R, G, M, act, H)))
		qZero := b.Have(
			"q vanishes on the quotient identity singleton",
			"q(«quotientOneTuple»(quotient_group(G, H).one)) = M.zero",
			By(
				fixedMod,
				h[2],
				At(oneCocycleAtIdentity, R, Q, N, quotAction, q),
				module_record.RestrictModuleDef,
				module_record.ModZeroDef))
		vanishes := b.Have(
			"restriction of the inflation is the zero function",
			"«res»(«infl»(q)) = (λt:(num → C). M.zero)",
			Funext(),
			Derive(func(c *Argument) {
				t := c.FixAs[Fun[Nat, C]]("t")
				c.Cases(c.Term("t ∈ group_tuples(restrict_group(G, H), 1)"))
				c.When(
					"a subgroup singleton",
					func(d *Argument, valid Fact) {
						g := d.TermAs[C]("t(0)")
						index := d.Have(
							"zero is below one",
							"0 < 1",
							ByArith())
						in := d.Have(
							"the first coordinate lies in H",
							"t(0) ∈ H",
							BySets(valid, index, group_cohomology.GroupTuplesDef.At(subG, one)))
						rep := d.Have(
							"the subgroup singleton is the ambient singleton of its first coordinate",
							"t = «oneTuple»(t(0))",
							By(valid, group_cohomology.GroupTupleOneCanonical.At(subG, t), group.RestrictGroupDef))
						image := d.Have(
							"the first coordinate projects to the quotient identity",
							"t(0) ∈ G.carrier ∧ coset_map(G.mul, H)(t(0)) = quotient_group(G, H).one",
							BySets(
								in,
								kernel,
								group_homomorphism.GroupKernelDef.At(
									d.TermAs[Set[C]]("quotient_group(G, H).one"), d.TermAs[Set[C]]("G.carrier"), π)))
						read := d.Have(
							"inflation evaluates at the canonical singleton",
							"«infl»(q, «oneTuple»(t(0))) = q(«quotientOneTuple»(coset_map(G.mul, H)(t(0))))",
							By(image, GOn, QOn, projection, At(pullbackSingleton, Q, G, M, π, q, g)))
						restrict := d.Have(
							"restriction does not change the input tuple",
							"«res»(«infl»(q), t) = «infl»(q, t)",
							Simp(Fwd(group_cohomology.GroupCochainPullbackDef), Fwd(valid)),
							Basic())
						d.Show(
							"the inflated value is the value at the quotient identity",
							By(rep, image, read, restrict, qZero))
					})
				c.Otherwise(
					"off the subgroup tuples",
					func(d *Argument, off Fact) {
						d.Show(
							"restriction uses zero off its support",
							Simp(Fwd(group_cohomology.GroupCochainPullbackDef), Fwd(off)),
							Basic())
					})
			}))
		subMod := b.Have(
			"the subgroup acts on M",
			"group_module(R, restrict_group(G, H), M, act)",
			By(h[0], sub, At(group_module.GroupModuleRestrict, R, G, M, act, H)))
		complex := b.Have(
			"the subgroup cochains form a complex",
			"cochain_complex(R, «sub complex»)",
			By(group_cohomology.GroupCochainComplex.Read(subMod)))
		zeroIs := b.Have(
			"the subgroup zero is the constant coefficient zero",
			"«sub complex».zero = (λt:(num → C). M.zero)",
			Simp(Fwd(group_cohomology.GroupCochainComplexDef), Fwd(chain_complex.ComplexZeroDef)),
			Funext(),
			StripQuant(),
			Simp(Fwd(function_module.FunZeroDef)),
			Basic())
		degree := b.Have(
			"the degree-zero term is a module",
			"module_on(R, complex_module(«sub complex», 0))",
			By(cochain_complex.CochainModules.Read(complex).AsFact().At(zero)))
		diff := b.Have(
			"the degree-zero differential is linear",
			"module_homomorphism(R, "+
				"    complex_module(«sub complex», 0), "+
				"    complex_module(«sub complex», 1), "+
				"    «sub complex».d(0))",
			ByArith(cochain_complex.CochainCoboundaryHom.Read(complex).AsFact().At(zero)))
		image := b.Have(
			"the first boundaries are the image of the zero-degree differential",
			"coboundaries(«sub complex», 1) = image(«sub complex».d(0), «sub complex».terms(0))",
			ByArith(cochain_complex.CoboundariesSucc.Read(complex).AsFact().At(zero)))
		zeroTerm := b.Have(
			"the zero cochain is in degree zero",
			"«sub complex».zero ∈ «sub complex».terms(0)",
			By(group.OneIn.Read(module.AddGroupOn.Read(degree))))
		mapped := b.Have(
			"the degree-zero differential sends zero to zero",
			"«sub complex».d(0, «sub complex».zero) = «sub complex».zero",
			By(module_homomorphism.HomZero.Read(diff)))
		zeroBoundary := b.Have(
			"the zero cochain is a boundary",
			"«sub complex».zero ∈ coboundaries(«sub complex», 1)",
			BySets(image, zeroTerm, mapped))
		b.Show(
			"the restricted cochain is the zero boundary",
			By(Normalized, vanishes, zeroIs, zeroBoundary))
	}),
})}

// oneInflationReflectsBoundaries descends a primitive of an inflated
// one-cocycle. Its values on H force the primitive to be fixed by H.
var oneInflationReflectsBoundaries = oneInflationReflectsBoundariesThm{family.Add(registry.ProofEntry{
	Name: "oneInflationReflectsBoundaries",
	Key:  "prop_6efdc5b9b1ea094d",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). " +
			"∀G:group_ops(C). " +
			"∀M:module_ops(A, B). " +
			"∀act:(C → B → B). " +
			"∀H:set(C). " +
			"∀q:((num → set(C)) → B).",
		Hypotheses: []string{
			"group_module(R, G, M, act)",
			"normal_subgroup(G, H)",
			"q ∈ cocycles(«quotient complex», 1)",
			"«pull» ∈ coboundaries(«complex», 1)",
		},
		Conclusion: "q ∈ coboundaries(«quotient complex», 1)",
		Abbrev: Abbrev{
			{Name: "fixed", Text: "restrict_module(M, group_invariants(restrict_group(G, H), M.carrier, act))"},
			{Name: "quotient complex", Text: "group_cochain_complex(R, " +
				"    quotient_group(G, H), " +
				"    «fixed», " +
				"    coset_action(act))"},
			{Name: "complex", Text: "group_cochain_complex(R, G, M, act)"},
			{Name: "pull", Text: "group_cochain_pullback(G, M, coset_map(G.mul, H), 1, q)"},
		},
	}, func(
		b *Argument,
		R *Expr[RingOps[A]],
		G *Expr[GroupOps[C]],
		M *Expr[ModuleOps[A, B]],
		act *Arrow2[C, B, B],
		H *Expr[Set[C]],
		q *Arrow[Fun[Nat, Set[C]], B],
		given Fact,
	) {
		h := b.Conjuncts(
			given,
			"the group module",
			"H is normal",
			"q is a quotient cocycle",
			"the inflated cochain is a boundary")
		Q := b.TermAs[GroupOps[Set[C]]]("quotient_group(G, H)")
		N := b.TermAs[ModuleOps[A, B]]("«fixed»")
		π := b.TermAs[Fun[C, Set[C]]]("coset_map(G.mul, H)")
		quotAction := b.TermAs[Fun2[Set[C], B, B]]("coset_action(act)")
		pull := b.TermAs[Fun[Fun[Nat, C], B]]("«pull»")
		one := b.Ctx().Nat(1)
		X := b.TermAs[Set[B]]("M.carrier")
		action := group_module.GroupModuleAction.Read(h[0])
		GOn := group_action.ActingGroup.Read(action).AsFact()
		mod := group_module.GroupModuleModule.Read(h[0])
		sub := b.Have(
			"H is a subgroup",
			"subgroup(G, H)",
			By(group.NormalSubgroupSubgroup.Read(h[1])))
		quot := b.Have(
			"the fixed coefficients form a quotient-group module",
			"group_module(R, quotient_group(G, H), «fixed», coset_action(act))",
			By(given, At(group_module.QuotientInvariantsModule, R, G, M, act, H)))
		QOn := b.Have(
			"the quotient is a group",
			"group_on(quotient_group(G, H))",
			By(GOn, h[1], quotient_group.QuotientGroupOn.At(G, H)))
		project := b.Have(
			"the quotient projection is an onto group homomorphism",
			"group_homomorphism(G, quotient_group(G, H), coset_map(G.mul, H)) ∧ "+
				"image(coset_map(G.mul, H), G.carrier) = quotient_group(G, H).carrier",
			By(GOn, h[1], quotient_group.QuotientProjectionOn.At(G, H)))
		projection := b.Conjuncts(
			project,
			"the projection is a homomorphism",
			"the projection is onto")
		normalQ := b.Have(
			"q is a normalized one-cochain",
			"q ∈ fun_module(«fixed».zero, «fixed».carrier, group_tuples(quotient_group(G, H), 1))",
			By(h[2], group_cohomology.GroupCocycleCondition.At(R, Q, N, quotAction, one, q)))
		QId := b.Have(
			"a quotient cocycle vanishes on the identity singleton",
			"q(«quotientOneTuple»(quotient_group(G, H).one)) = «fixed».zero",
			By(quot, h[2], At(oneCocycleAtIdentity, R, Q, N, quotAction, q)))
		complex := b.Have(
			"the ambient cochains form a complex",
			"cochain_complex(R, «complex»)",
			By(group_cohomology.GroupCochainComplex.Read(h[0])))
		pullClosed := b.Have(
			"the inflated cochain is a cocycle",
			"«pull» ∈ cocycles(«complex», 1)",
			BySets(h[3], cochain_complex.CoboundariesSubsetCocycles.Read(complex).AsFact().At(one)))
		normalPull := b.Have(
			"the inflated boundary is a normalized one-cochain",
			"«pull» ∈ fun_module(M.zero, M.carrier, group_tuples(G, 1))",
			By(pullClosed, group_cohomology.GroupCocycleCondition.At(R, G, M, act, one, pull)))
		y, value := b.ObtainAs[B](
			"choose the ambient coboundary coefficient",
			"∃y:B. y ∈ M.carrier ∧ (∀g:C. g ∈ G.carrier ⇒ «pull»(«oneTuple»(g)) = M.add(act(g, y), M.neg(y)))",
			By(h[0], h[3], normalPull, At(oneCoboundaryValues, R, G, M, act, pull)))
		parts := b.Conjuncts(
			value,
			"the coefficient lies in M",
			"the values of its ambient coboundary")
		padded := b.Have(
			"the values of the pullback read the quotient cocycle on its singleton",
			"∀g:C. g ∈ G.carrier ⇒ «pull»(«oneTuple»(g)) = q(«quotientOneTuple»(coset_map(G.mul, H)(g)))",
			Derive(func(c *Argument) {
				g := c.FixAs[C]("g")
				c.Show(
					"evaluate pullback at a singleton",
					By(c.Assume(), GOn, QOn, projection[0], At(pullbackSingleton, Q, G, M, π, q, g)))
			}))
		kernel := b.Have(
			"the subgroup is precisely the kernel of the projection",
			"group_kernel(quotient_group(G, H).one, G.carrier, coset_map(G.mul, H)) = H",
			By(
				GOn,
				h[1],
				sub,
				quotient_group.ProjectionKernelOn.At(G, H),
				quotient_group.QuotientGroupDef.At(G, H),
				group.GroupOneDef))
		fixed := b.Have(
			"the primitive is fixed by each element of H",
			"∀g:C. g ∈ H ⇒ act(g, y) = y",
			Derive(func(c *Argument) {
				g := c.FixAs[C]("g")
				in := c.Assume()
				hData := c.Have(
					"the subgroup element maps to the identity of the quotient",
					"g ∈ G.carrier ∧ coset_map(G.mul, H)(g) = quotient_group(G, H).one",
					BySets(
						in,
						kernel,
						group_homomorphism.GroupKernelDef.At(
							c.TermAs[Set[C]]("quotient_group(G, H).one"), c.TermAs[Set[C]]("G.carrier"), π)))
				vanish := c.Have(
					"the coboundary of y vanishes at g",
					"M.add(act(g, y), M.neg(y)) = M.zero",
					By(
						hData,
						QId,
						padded.At(g),
						parts[1].At(g),
						module_record.RestrictModuleDef,
						module_record.ModZeroDef))
				gy, ny := c.TermAs[B]("act(g, y)"), c.TermAs[B]("M.neg(y)")
				add := module.AddGroupOn.Read(mod)
				terms := c.Have(
					"the translated value and minus y are coefficients",
					"act(g, y) ∈ M.carrier ∧ M.neg(y) ∈ M.carrier",
					By(
						hData,
						parts[0],
						At(group_action.ActIn.Read(action), g, y),
						group.InvIn.Read(add).AsFact().At(y)))
				c.Show(
					"zero difference means the element fixes y",
					By(
						terms,
						vanish,
						parts[0],
						module.AddComm.Read(mod).AsFact().At(gy, ny),
						group.InvMulEqOneOn.Read(add).AsFact().At(y, gy)))
			}))
		inN := b.Have(
			"the primitive lies in the fixed submodule",
			"y ∈ «fixed».carrier",
			Simp(
				Fwd(module_record.RestrictModuleDef),
				Fwd(module_record.ModCarrierDef),
				Fwd(group_module.GroupInvariantsMembership),
				Fwd(group.RestrictGroupDef)),
			By(parts[0], fixed))
		principal := b.Have(
			"the quotient singleton values are the coboundary of y in the fixed module",
			Statement{
				Binders: "∀D:set(C).",
				Hypotheses: []string{
					"D ∈ quotient_group(G, H).carrier",
				},
				Conclusion: "q(«quotientOneTuple»(D)) = «fixed».add(coset_action(act, D, y), «fixed».neg(y))",
			},
			Derive(func(c *Argument) {
				c.FixAs[Set[C]]("D")
				in := c.Assume()
				g, representative := c.ObtainAs[C](
					"choose an ambient representative",
					"∃g:C. g ∈ G.carrier ∧ coset_map(G.mul, H)(g) = D",
					BySets(in, projection[1]))
				c.Show(
					"the quotient action on y is the action of its representative",
					Simp(
						Fwd(module_record.RestrictModuleDef),
						Fwd(module_record.ModAddDef),
						Fwd(module_record.ModNegDef)),
					By(
						representative,
						padded.At(g),
						parts[1].At(g),
						inN,
						action,
						sub,
						At(group_module.CosetActionOnRepresentative, G, X, act, H, g, y)))
			}))
		b.Show(
			"the primitive y gives a quotient coboundary",
			By(quot, normalQ, inN, principal, At(oneCoboundaryValues, R, Q, N, quotAction, q)))
	}),
})}

type oneCochainHost = Fun[Fun[Nat, C], B]
type quotientOneCochainHost = Fun[Fun[Nat, Set[C]], B]

// oneInflationRestrictionExact is the degree-one inflation–restriction
// sequence, using the quotient action on the normal subgroup invariants.
var oneInflationRestrictionExact = oneInflationRestrictionExactThm{family.Add(registry.ProofEntry{
	Name: "oneInflationRestrictionExact",
	Key:  "prop_e651b62786a60406",
	Build: family.Theorem(Statement{
		Binders:    "∀R:ring_ops(A). ∀G:group_ops(C). ∀M:module_ops(A, B). ∀act:(C → B → B). ∀H:set(C).",
		Hypotheses: []string{"group_module(R, G, M, act)", "normal_subgroup(G, H)"},
		Conclusion: "injective_on(cohomology(«Q», 1), «cohomology inflation») ∧ " +
			"exact_at(«B subgroup», " +
			"    cohomology(«Q», 1), " +
			"    cohomology(«G», 1), " +
			"    «cohomology inflation», " +
			"    «cohomology restriction»)",
		Abbrev: Abbrev{
			{Name: "fixed", Text: "restrict_module(M, group_invariants(restrict_group(G, H), M.carrier, act))"},
			{Name: "G", Text: "group_cochain_complex(R, G, M, act)"},
			{Name: "H", Text: "group_cochain_complex(R, restrict_group(G, H), M, act)"},
			{Name: "Q", Text: "group_cochain_complex(R, quotient_group(G, H), «fixed», coset_action(act))"},
			{Name: "B subgroup", Text: "coboundaries(«H», 1)"},
			{Name: "B group", Text: "coboundaries(«G», 1)"},
			{Name: "B quotient", Text: "coboundaries(«Q», 1)"},
			{Name: "infl", Text: "λn:num. group_cochain_pullback(G, M, coset_map(G.mul, H), n)"},
			{Name: "res", Text: "λn:num. group_cochain_pullback(restrict_group(G, H), M, λx:C. x, n)"},
			{Name: "cohomology inflation", Text: "cohomology_map(«G», «infl», 1)"},
			{Name: "cohomology restriction", Text: "cohomology_map(«H», «res», 1)"},
			{Name: "classQ", Text: "λq:((num → set(C)) → B). left_coset(«Q».add, q, «B quotient»)"},
			{Name: "classG", Text: "λc:((num → C) → B). left_coset(«G».add, c, «B group»)"},
			{Name: "classH", Text: "λc:((num → C) → B). left_coset(«H».add, c, «B subgroup»)"},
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
		parts := a.Conjuncts(
			given,
			"the ambient group module",
			"H is normal")
		GC := a.TermAs[chain_complex.ComplexOps[A, oneCochainHost]]("«G»")
		HC := a.TermAs[chain_complex.ComplexOps[A, oneCochainHost]]("«H»")
		infl := a.TermAs[Fun2[Nat, quotientOneCochainHost, oneCochainHost]]("«infl»")
		res := a.TermAs[Fun2[Nat, oneCochainHost, oneCochainHost]]("«res»")
		infH := a.TermAs[Fun[Set[quotientOneCochainHost], Set[oneCochainHost]]]("«cohomology inflation»")
		one := a.Ctx().Nat(1)
		cohQ := a.TermAs[Set[Set[quotientOneCochainHost]]]("cohomology(«Q», 1)")
		sub := a.Have(
			"H is a subgroup",
			"subgroup(G, H)",
			By(group.NormalSubgroupSubgroup.Read(parts[1])))
		sMod := a.Have(
			"the subgroup acts on M",
			"group_module(R, restrict_group(G, H), M, act)",
			By(parts[0], sub, At(group_module.GroupModuleRestrict, R, G, M, act, H)))
		qMod := a.Have(
			"the quotient acts on the invariant coefficients",
			"group_module(R, quotient_group(G, H), «fixed», coset_action(act))",
			By(given, At(group_module.QuotientInvariantsModule, R, G, M, act, H)))
		GOn := a.Have(
			"G has its cochain complex",
			"cochain_complex(R, «G»)",
			By(group_cohomology.GroupCochainComplex.Read(parts[0])))
		HOn := a.Have(
			"H has its cochain complex",
			"cochain_complex(R, «H»)",
			By(group_cohomology.GroupCochainComplex.Read(sMod)))
		QOn := a.Have(
			"the quotient has its cochain complex",
			"cochain_complex(R, «Q»)",
			By(group_cohomology.GroupCochainComplex.Read(qMod)))
		iMap := a.Have(
			"inflation is a cochain map",
			"cochain_map(R, «Q», «G», «infl»)",
			By(given, At(quotientInflationCochainMap, R, G, M, act, H)))
		pMap := a.Have(
			"restriction is a cochain map",
			"cochain_map(R, «G», «H», «res»)",
			By(parts[0], sub, At(group_cohomology.SubgroupRestrictionCochainMap, R, G, M, act, H)))
		iHom := a.Have(
			"inflation is linear on one-cochains",
			"module_homomorphism(R, complex_module(«Q», 1), complex_module(«G», 1), «infl»(1))",
			By(cochain_complex.CochainMapHom.Read(iMap).AsFact().At(one)))
		iClosed := a.Have(
			"inflation preserves closed cochains",
			"∀q:((num → set(C)) → B). q ∈ cocycles(«Q», 1) ⇒ «infl»(1, q) ∈ cocycles(«G», 1)",
			By(QOn, GOn, iMap, cochain_complex.CochainMapCocycles.Read(QOn).AsFact().At(GC, infl, one)))
		pClosed := a.Have(
			"restriction preserves closed cochains",
			"∀c:((num → C) → B). c ∈ cocycles(«G», 1) ⇒ «res»(1, c) ∈ cocycles(«H», 1)",
			By(GOn, HOn, pMap, cochain_complex.CochainMapCocycles.Read(GOn).AsFact().At(HC, res, one)))
		testH := a.Have(
			"a subgroup class vanishes precisely on a boundary",
			"∀c:((num → C) → B). c ∈ cocycles(«H», 1) ⇒ («classH»(c) = «B subgroup» ⇔ c ∈ «B subgroup»)",
			By(cochain_complex.CohomologyClassEq.Read(HOn).AsFact().At(one)))
		addBoundary := a.Have(
			"adding an ambient boundary does not change the class",
			Statement{
				Binders: "∀u v:((num → C) → B).",
				Hypotheses: []string{
					"u ∈ cocycles(«G», 1)",
					"v ∈ «B group»",
				},
				Conclusion: "«classG»(«G».add(u, v)) = «classG»(u)",
			},
			By(cochain_complex.CohomologyClassEq.Read(GOn).AsFact().At(one)))
		qSame := a.Have(
			"equality of two quotient cohomology classes",
			Statement{
				Binders: "∀u v:((num → set(C)) → B).",
				Hypotheses: []string{
					"u ∈ cocycles(«Q», 1)",
					"v ∈ cocycles(«Q», 1)",
				},
				Conclusion: "«classQ»(u) = «classQ»(v) ⇔ «Q».add(«Q».neg(u), v) ∈ «B quotient»",
			},
			By(cochain_complex.CohomologyClassEq.Read(QOn).AsFact().At(one)))
		gSame := a.Have(
			"equality of two ambient cohomology classes",
			Statement{
				Binders: "∀u v:((num → C) → B).",
				Hypotheses: []string{
					"u ∈ cocycles(«G», 1)",
					"v ∈ cocycles(«G», 1)",
				},
				Conclusion: "«classG»(u) = «classG»(v) ⇔ «G».add(«G».neg(u), v) ∈ «B group»",
			},
			By(cochain_complex.CohomologyClassEq.Read(GOn).AsFact().At(one)))
		qSub := a.Have(
			"quotient one-cocycles form a submodule",
			"submodule(R, complex_module(«Q», 1), cocycles(«Q», 1))",
			By(cochain_complex.CocyclesSubmodule.Read(QOn).AsFact().At(one)))
		inj := a.Have(
			"inflation is injective on the quotient cohomology",
			"injective_on(cohomology(«Q», 1), «cohomology inflation»)",
			Simp(Fwd(functions.InjectiveOnDef)),
			Derive(func(b *Argument) {
				ξ, η := b.FixAs[Set[quotientOneCochainHost]]("ξ"), b.FixAs[Set[quotientOneCochainHost]]("η")
				in := b.Assume()
				u, rep := b.ObtainAs[quotientOneCochainHost](
					"take a representative of ξ",
					"∃u:((num → set(C)) → B). ξ = «classQ»(u) ∧ u ∈ cocycles(«Q», 1)",
					By(in, cochain_complex.InCohomology.Read(QOn).AsFact().At(one, ξ)))
				v, rep2 := b.ObtainAs[quotientOneCochainHost](
					"take a representative of η",
					"∃v:((num → set(C)) → B). η = «classQ»(v) ∧ v ∈ cocycles(«Q», 1)",
					By(in, cochain_complex.InCohomology.Read(QOn).AsFact().At(one, η)))
				uImage, vImage := b.TermAs[oneCochainHost]("«infl»(1, u)"), b.TermAs[oneCochainHost]("«infl»(1, v)")
				mapped := b.Have(
					"the inflated representatives have the same ambient class",
					"«classG»(«infl»(1, u)) = «classG»(«infl»(1, v))",
					By(
						in,
						rep,
						rep2,
						iMap,
						QOn,
						GOn,
						cochain_complex.CohomologyMapCoset.Read(QOn).AsFact().At(GC, infl, one, u),
						cochain_complex.CohomologyMapCoset.Read(QOn).AsFact().At(GC, infl, one, v)))
				isBoundary := b.Have(
					"the difference of the inflated cocycles is an ambient boundary",
					"«G».add(«G».neg(«infl»(1, u)), «infl»(1, v)) ∈ «B group»",
					By(rep, rep2, mapped, iClosed.At(u), iClosed.At(v), gSame.At(uImage, vImage)))
				neg := b.TermAs[quotientOneCochainHost]("«Q».neg(u)")
				diff := b.TermAs[quotientOneCochainHost]("«Q».add(«Q».neg(u), v)")
				negClosed := b.Have(
					"the negated cocycle is a cocycle",
					"«Q».neg(u) ∈ cocycles(«Q», 1)",
					By(rep, submodule.SubmoduleNeg.Read(qSub).AsFact().At(u)))
				closed := b.Have(
					"the quotient difference is a cocycle",
					"«Q».add(«Q».neg(u), v) ∈ cocycles(«Q», 1)",
					By(negClosed, rep2, submodule.SubmoduleAdd.Read(qSub).AsFact().At(neg, v)))
				inTerms := b.Have(
					"the cochains lie in the first term",
					"u ∈ «Q».terms(1) ∧ v ∈ «Q».terms(1) ∧ «Q».neg(u) ∈ «Q».terms(1)",
					BySets(rep, rep2, negClosed, cochain_complex.CocyclesDef))
				diffImage := b.Have(
					"the inflated difference equals the difference of the inflations",
					"«infl»(1, «Q».add(«Q».neg(u), v)) = «G».add(«G».neg(«infl»(1, u)), «infl»(1, v))",
					By(
						inTerms,
						module_homomorphism.HomNeg.Read(iHom).AsFact().At(u),
						module_homomorphism.HomAdd.Read(iHom).AsFact().At(neg, v)))
				source := b.Have(
					"the quotient difference is a boundary",
					"«Q».add(«Q».neg(u), v) ∈ «B quotient»",
					By(given, closed, diffImage, isBoundary, At(oneInflationReflectsBoundaries, R, G, M, act, H, diff)))
				b.Show(
					"the original representatives have the same class",
					By(rep, rep2, source, qSame.At(u, v)))
			}))
		exact := a.Have(
			"the image of inflation equals the kernel of restriction",
			"image(«cohomology inflation», cohomology(«Q», 1)) = "+
				"group_kernel(«B subgroup», cohomology(«G», 1), «cohomology restriction»)",
			Simp(Fwd(set_basic.Extension)),
			Derive(func(b *Argument) {
				ξ := b.FixAs[Set[oneCochainHost]]("ξ")
				inKernel := group_homomorphism.GroupKernelDef.At(
					b.TermAs[Set[oneCochainHost]]("«B subgroup»"),
					b.TermAs[Set[Set[oneCochainHost]]]("cohomology(«G», 1)"),
					b.TermAs[Fun[Set[oneCochainHost], Set[oneCochainHost]]]("«cohomology restriction»"))
				inImage := set_basic.InImage.At(infH, cohQ, ξ)
				b.Iff()
				b.Forward(
					"an inflated class restricts to zero",
					func(c *Argument, member Fact) {
						η, lift := c.ObtainAs[Set[quotientOneCochainHost]](
							"choose a quotient cohomology class mapping to ξ",
							"∃η:set((num → set(C)) → B). η ∈ cohomology(«Q», 1) ∧ «cohomology inflation»(η) = ξ",
							By(member, inImage))
						q, rep := c.ObtainAs[quotientOneCochainHost](
							"choose a closed quotient representative",
							"∃q:((num → set(C)) → B). η = «classQ»(q) ∧ q ∈ cocycles(«Q», 1)",
							By(lift, cochain_complex.InCohomology.Read(QOn).AsFact().At(one, η)))
						u := c.TermAs[oneCochainHost]("«infl»(1, q)")
						v := c.TermAs[oneCochainHost]("«res»(1, «infl»(1, q))")
						ambient := c.Have(
							"ξ is represented by the inflated cocycle",
							"ξ = «classG»(«infl»(1, q))",
							By(
								lift,
								rep,
								QOn,
								GOn,
								iMap,
								cochain_complex.CohomologyMapCoset.Read(QOn).AsFact().At(GC, infl, one, q)))
						closed := c.Have(
							"the inflated cochain is a cocycle",
							"«infl»(1, q) ∈ cocycles(«G», 1)",
							By(rep, iClosed.At(q)))
						zero := c.Have(
							"the restricted inflated cocycle is a boundary",
							"«res»(1, «infl»(1, q)) ∈ «B subgroup»",
							By(given, rep, At(oneInflationRestrictionBoundary, R, G, M, act, H, q)))
						c.Show(
							"restriction gives the class of a boundary",
							BySets(
								ambient,
								closed,
								zero,
								GOn,
								HOn,
								pMap,
								pClosed.At(u),
								testH.At(v),
								inKernel,
								cochain_complex.InCohomology.Read(GOn).AsFact().At(one, ξ),
								cochain_complex.CohomologyMapCoset.Read(GOn).AsFact().At(HC, res, one, u)))
					})
				b.Backward(
					"a class restricting to zero is inflated",
					func(c *Argument, member Fact) {
						in := c.Have(
							"ξ is a cohomology class whose restriction is zero",
							"ξ ∈ cohomology(«G», 1) ∧ «cohomology restriction»(ξ) = «B subgroup»",
							BySets(member, inKernel))
						u, rep := c.ObtainAs[oneCochainHost](
							"choose a representative for ξ",
							"∃c:((num → C) → B). ξ = «classG»(c) ∧ c ∈ cocycles(«G», 1)",
							By(in, cochain_complex.InCohomology.Read(GOn).AsFact().At(one, ξ)))
						v := c.TermAs[oneCochainHost]("«res»(1, c)")
						restriction := c.Have(
							"the restricted cocycle represents the zero class",
							"«classH»(«res»(1, c)) = «B subgroup»",
							By(
								in,
								rep,
								pMap,
								GOn,
								HOn,
								cochain_complex.CohomologyMapCoset.Read(GOn).AsFact().At(HC, res, one, u)))
						isBoundary := c.Have(
							"the restricted representative is a boundary",
							"«res»(1, c) ∈ «B subgroup»",
							By(rep, pClosed.At(u), restriction, testH.At(v)))
						q, b, reduced := c.Obtain2As[quotientOneCochainHost, oneCochainHost](
							"write the cocycle as an inflation plus a boundary",
							"∃q:((num → set(C)) → B). ∃b:((num → C) → B). "+
								"    q ∈ cocycles(«Q», 1) ∧ b ∈ «B group» ∧ c = «G».add(«infl»(1, q), b)",
							By(given, rep, isBoundary, At(oneRestrictionBoundaryReduction, R, G, M, act, H, u)))
						w := c.TermAs[oneCochainHost]("«infl»(1, q)")
						η := c.TermAs[Set[quotientOneCochainHost]]("«classQ»(q)")
						quotClass := c.Have(
							"q represents a quotient cohomology class",
							"«classQ»(q) ∈ cohomology(«Q», 1)",
							By(reduced, cochain_complex.InCohomology.Read(QOn).AsFact().At(one, η)))
						same := c.Have(
							"removing the boundary preserves ξ",
							"ξ = «classG»(«infl»(1, q))",
							By(rep, reduced, iClosed.At(q), addBoundary.At(w, b)))
						c.Show(
							"ξ is the inflation of the class of q",
							BySets(
								same,
								reduced,
								quotClass,
								iMap,
								QOn,
								GOn,
								cochain_complex.CohomologyMapCoset.Read(QOn).AsFact().At(GC, infl, one, q)))
					})
			}))
		a.Show(
			"inflation is injective and its image is the kernel of restriction",
			By(inj, exact, module_homomorphism.ExactAtDef))
	}),
})}
