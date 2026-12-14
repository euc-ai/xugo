// cyclic.go — the cohomology of a finite cyclic group. With s a generator,
// the coinduced module F of functions on G sits in two short exact
// sequences of modules of G,
//
//	0 → M → F → K → 0   (m ↦ (x ↦ x·m), then D(p) = s·p − p(· s)),
//	0 → K → F → M → 0   (the inclusion, then ε(p) = Σ x⁻¹·p(x)),
//
// K the kernel of the augmentation ε. F has no cohomology in positive
// degrees, so the connecting maps of the two long exact sequences give
// Hⁿ(M) ≅ Hⁿ⁺¹(K) ≅ Hⁿ⁺²(M) for n ≥ 1, and the degree-one ends compute
// H¹(M) and H¹(K) ≅ H²(M) from the invariants.

package finite_group_cohomology

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/cyclic_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group_action"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/quotient_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/chain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/cochain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/cohomology_long_exact"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/function_module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/group_cohomology"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/group_module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/inflation_restriction"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/submodule"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_parity"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/registry"
)

// coinducedDifferenceEquivariant — when s commutes with every member of
// G, D(p) = s·p − p(· s), the action of s on the values less the
// coinduced action of s, is an endomorphism of the coinduced module of G.
var coinducedDifferenceEquivariant = coinducedDifferenceEquivariantThm{family.Add(registry.ProofEntry{
	Name: "coinducedDifferenceEquivariant",
	Key:  "prop_e81e060e9cb31fb0",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). ∀G:group_ops(C). ∀M:module_ops(A, B). ∀act:(C → B → B). ∀s:C.",
		Hypotheses: []string{
			"group_module(R, G, M, act)",
			"s ∈ G.carrier",
			"∀x:C. x ∈ G.carrier ⇒ s * x = x * s",
		},
		Conclusion: "group_module_homomorphism(R, " +
			"    G, " +
			"    function_module(M, G.carrier), " +
			"    coinduced_action(G, M), " +
			"    function_module(M, G.carrier), " +
			"    coinduced_action(G, M), " +
			"    «difference»)",
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		G *Expr[GroupOps[C]],
		M *Expr[ModuleOps[A, B]],
		act *Arrow2[C, B, B],
		acted Fact,
		s *Expr[C],
		sIn, central Fact,
	) {
		coefficients := group_module.GroupModuleModule.Read(acted)
		grp := group_action.ActingGroup.Read(group_module.GroupModuleAction.Read(acted))
		additive := module.AddGroupOn.Read(coefficients)
		coinduced := a.Have(
			"the coinduced action makes the functions on G a module of G",
			"group_module(R, G, function_module(M, G.carrier), coinduced_action(G, M))",
			By(coefficients, grp, group_cohomology.CoinducedAcyclic))
		space := a.TermAs[ModuleOps[A, Fun[C, B]]]("function_module(M, G.carrier)")
		carrier := a.TermAs[Set[C]]("G.carrier")
		a.Show(
			"D is linear and commutes with the coinduced action",
			Simp(Fwd(group_module.GroupModuleHomomorphismDef)),
			SplitConj(
				Case(
					"D is the difference of s acting on the values and the coinduced action of s, both linear",
					By(
						coinduced,
						coefficients,
						sIn,
						function_module.PointwiseMapHom.At(
							R,
							M,
							M,
							carrier,
							carrier,
							a.TermAs[Fun[C, C]]("λt:C. t"),
							a.TermAs[Fun2[C, B, B]]("λt:C. act(s)")),
						At(group_module.GroupModuleLinear.Read(acted), s),
						At(group_module.GroupModuleLinear.Read(coinduced), s),
						module_homomorphism.HomDiff.At(
							R,
							space,
							space,
							a.TermAs[Fun2[Fun[C, B], C, B]]("λp:(C → B). λy:C. COND(y ∈ G.carrier, act(s, p(y)), M.zero)"),
							a.TermAs[Fun2[Fun[C, B], C, B]]("coinduced_action(G, M, s)")))),
				Case(
					"right translation by g commutes with D, as g commutes with s",
					Derive(func(b *Argument) {
						g := b.FixAs[C]("g")
						b.FixAs[Fun[C, B]]("p")
						gIn := b.Assume()
						b.Do(Funext())
						x := b.FixAs[C]("x")
						b.Do(Simp(
							Fwd(group_module.CoinducedActionDef),
							Fwd(function_module.FunAddDef),
							Fwd(function_module.FunNegDef)))
						b.Cases(b.Term("x ∈ G.carrier"))
						b.When(
							"at x in G both sides are s·p(x g) − p(x g s), as x s g = x g s",
							func(c *Argument, xIn Fact) {
								c.Do(By(
									grp,
									sIn,
									xIn,
									gIn,
									central.At(g),
									At(group.AssocOn.Read(grp), x, s, g),
									At(group.AssocOn.Read(grp), x, g, s),
									group.MulIn))
							})
						b.Otherwise(
							"off G both sides are zero",
							func(c *Argument, xOut Fact) {
								c.Do(By(
									xOut,
									At(group.RightInverseOn.Read(additive), c.TermAs[B]("M.zero")),
									group.OneIn.Read(additive)))
							})
					}))))
	}),
})}

// twistedDifference — when s commutes with every member of G, D reads, on
// the twisted values x⁻¹·p(x), as their difference along s:
// (x s)⁻¹·D(p)(x) = x⁻¹·p(x) − (x s)⁻¹·p(x s) at every x in G.
var twistedDifference = twistedDifferenceThm{family.Add(registry.ProofEntry{
	Name: "twistedDifference",
	Key:  "prop_99b39d5a0b6fdb21",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). " +
			"∀G:group_ops(C). " +
			"∀M:module_ops(A, B). " +
			"∀act:(C → B → B). " +
			"∀s:C. " +
			"∀p:(C → B). " +
			"∀x:C.",
		Hypotheses: []string{
			"group_module(R, G, M, act)",
			"s ∈ G.carrier",
			"∀y:C. y ∈ G.carrier ⇒ s * y = y * s",
			"p ∈ function_module(M, G.carrier).carrier",
			"x ∈ G.carrier",
		},
		Conclusion: "act(G.inv(x * s), «difference»(p, x)) = " +
			"act(G.inv(x), p(x)) + -act(G.inv(x * s), p(x * s))",
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		G *Expr[GroupOps[C]],
		M *Expr[ModuleOps[A, B]],
		act *Arrow2[C, B, B],
		acted Fact,
		s *Expr[C],
		sIn, central Fact,
		p *Arrow[C, B],
		pIn Fact,
		x *Expr[C],
		xIn Fact,
	) {
		action := group_module.GroupModuleAction.Read(acted)
		grp := group_action.ActingGroup.Read(action)
		inverse := a.TermAs[C]("G.inv(x * s)")
		cancel := a.Have(
			"(x s)⁻¹ s is x⁻¹, s commuting with x",
			"G.inv(x * s) * s = G.inv(x)",
			By(
				sIn,
				xIn,
				central.At(x),
				At(group.InvMulOn.Read(grp), s, x),
				At(group.InvMulCancelRightOn.Read(grp), s, a.TermAs[C]("G.inv(x)")),
				group.InvIn.Read(grp)))
		linear := a.Have(
			"(x s)⁻¹ acts linearly on M",
			"module_homomorphism(R, M, M, act(G.inv(x * s)))",
			By(
				sIn,
				xIn,
				At(group_module.GroupModuleLinear.Read(acted), inverse),
				group.InvIn.Read(grp),
				group.MulIn.Read(grp)))
		values := a.Have(
			"p(x), p(x s) and s·p(x) lie in M",
			"p(x) ∈ M.carrier ∧ p(x * s) ∈ M.carrier ∧ act(s, p(x)) ∈ M.carrier",
			By(pIn, sIn, action, group_action.ActIn, function_module.FunctionModuleValueIn))
		a.Show(
			"(x s)⁻¹ distributes over s·p(x) − p(x s), and (x s)⁻¹ s = x⁻¹",
			Simp(
				Fwd(function_module.FunctionModuleDef),
				Fwd(function_module.FunAddDef),
				Fwd(function_module.FunNegDef),
				Fwd(group_module.CoinducedActionDef)),
			By(
				cancel,
				values,
				sIn,
				xIn,
				module_homomorphism.HomAdd.At(R, M, M, a.TermAs[Fun[B, B]]("act(G.inv(x * s))"),
					a.TermAs[B]("act(s, p(x))"), a.TermAs[B]("-p(x * s)")),
				module_homomorphism.HomNeg.At(
					R, M, M, a.TermAs[Fun[B, B]]("act(G.inv(x * s))"), a.TermAs[B]("p(x * s)")),
				group_action.ActMul.At(G, a.TermAs[Set[B]]("M.carrier"), act, inverse, s, a.TermAs[B]("p(x)")),
				linear,
				action,
				group.InvIn.Read(grp),
				group.MulIn.Read(grp),
				group.InvIn.Read(module.AddGroupOn.Read(group_module.GroupModuleModule.Read(acted)))))
	}),
})}

// cyclicDifferenceKernel — for G generated by s, the functions D kills are
// exactly the x ↦ x·m: D kills x ↦ x·m as s x = x s, and when D kills p
// the twisted values x⁻¹·p(x) are invariant under s, hence all equal to
// p(1).
var cyclicDifferenceKernel = cyclicDifferenceKernelThm{family.Add(registry.ProofEntry{
	Name: "cyclicDifferenceKernel",
	Key:  "prop_ca5e0e22adf8c63d",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). ∀G:group_ops(C). ∀M:module_ops(A, B). ∀act:(C → B → B). ∀s:C.",
		Hypotheses: []string{
			"group_module(R, G, M, act)",
			"s ∈ G.carrier",
			"G.carrier = cyclic_subgroup(G, s)",
		},
		Conclusion: "exact_at(function_module(M, G.carrier).zero, " +
			"    M.carrier, " +
			"    function_module(M, G.carrier).carrier, " +
			"    «embed», " +
			"    «difference»)",
		Abbrev: Abbrev{
			{Name: "embed", Text: "λm:B. λx:C. COND(x ∈ G.carrier, act(x, m), M.zero)"},
		},
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		G *Expr[GroupOps[C]],
		M *Expr[ModuleOps[A, B]],
		act *Arrow2[C, B, B],
		acted Fact,
		s *Expr[C],
		sIn, generates Fact,
	) {
		action := group_module.GroupModuleAction.Read(acted)
		grp := group_action.ActingGroup.Read(action)
		additive := module.AddGroupOn.Read(group_module.GroupModuleModule.Read(acted))
		carrier := a.TermAs[Set[B]]("M.carrier")
		central := a.Have(
			"s commutes with every member of G, the group it generates",
			"∀x:C. x ∈ G.carrier ⇒ s * x = x * s",
			By(grp, sIn, generates, cyclic_group.CyclicGeneratorCentral))
		embedding := a.Have(
			"x ↦ x·m is a linear map of M into the coinduced module",
			"module_homomorphism(R, M, function_module(M, G.carrier), «embed»)",
			By(acted, group_cohomology.CoinducedEmbedding, group_module.GroupModuleHomLinear))
		killed := a.Have(
			"x ↦ x·m lies in the coinduced module and D kills it: at x in G, s·(x·m) = (s x)·m = (x s)·m",
			Statement{
				Binders:    "∀m:B.",
				Hypotheses: []string{"m ∈ M.carrier"},
				Conclusion: "«embed»(m) ∈ function_module(M, G.carrier).carrier ∧ " +
					"«difference»(«embed»(m)) = function_module(M, G.carrier).zero",
			},
			Derive(func(b *Argument) {
				m := b.FixAs[B]("m")
				mIn := b.Assume()
				b.Show(
					"x ↦ x·m is linear in m, and D(x ↦ x·m) vanishes point by point",
					SplitConj(
						Case(
							"x ↦ x·m lies in the coinduced module",
							By(mIn, module_homomorphism.HomIn.Read(embedding))),
						Case(
							"D kills it",
							Derive(func(c *Argument) {
								c.Do(Funext())
								x := c.FixAs[C]("x")
								c.Do(Simp(
									Fwd(function_module.FunctionModuleDef),
									Fwd(function_module.FunAddDef),
									Fwd(function_module.FunNegDef),
									Fwd(function_module.FunZeroDef),
									Fwd(group_module.CoinducedActionDef)))
								c.Cases(c.Term("x ∈ G.carrier"))
								c.When(
									"at x in G the two terms are (s x)·m and (x s)·m",
									func(d *Argument, xIn Fact) {
										d.Do(By(
											xIn,
											sIn,
											mIn,
											central.At(x),
											action,
											group_action.ActMul.At(G, carrier, act, s, x, m),
											At(group.RightInverseOn.Read(additive), d.TermAs[B]("act(x * s, m)")),
											group_action.ActIn.At(G, carrier, act, d.TermAs[C]("x * s"), m),
											group.MulIn.Read(grp)))
									})
								c.Otherwise(
									"off G both terms are zero",
									func(d *Argument, xOut Fact) {
										d.Do(By(
											xOut,
											At(group.RightInverseOn.Read(additive), d.TermAs[B]("M.zero")),
											group.OneIn.Read(additive)))
									})
							}))))
			}))
		recovered := a.Have(
			"a function p that D kills is x ↦ x·p(1)",
			Statement{
				Binders: "∀p:(C → B).",
				Hypotheses: []string{
					"p ∈ function_module(M, G.carrier).carrier",
					"«difference»(p) = function_module(M, G.carrier).zero",
				},
				Conclusion: "∃m:B. m ∈ M.carrier ∧ «embed»(m) = p",
			},
			Derive(func(b *Argument) {
				p := b.FixAs[Fun[C, B]]("p")
				given := b.Conjuncts(
					b.Assume(),
					"p lies in the coinduced module",
					"D kills p")
				pIn, pKilled := given[0], given[1]
				invariant := b.Have(
					"the twisted values x⁻¹·p(x) are invariant under s",
					"∀x:C. x ∈ G.carrier ⇒ act(G.inv(x * s), p(x * s)) = act(G.inv(x), p(x))",
					Derive(func(c *Argument) {
						x := c.FixAs[C]("x")
						xIn := c.Assume()
						zero := c.Have(
							"D(p) vanishes at x",
							"«difference»(p, x) = M.zero",
							pKilled.Rw(),
							Simp(Fwd(function_module.FunctionModuleDef), Fwd(function_module.FunZeroDef)),
							Refl())
						xs := c.TermAs[C]("x * s")
						difference := c.Have(
							"so the difference of the twisted values, (x s)⁻¹·D(p)(x), is zero",
							"act(G.inv(x), p(x)) + -act(G.inv(x * s), p(x * s)) = M.zero",
							By(
								zero,
								acted,
								sIn,
								central,
								pIn,
								xIn,
								At(twistedDifference, R, G, M, act, s, p, x),
								module_homomorphism.HomZero.At(R, M, M, c.TermAs[Fun[B, B]]("act(G.inv(x * s))")),
								At(group_module.GroupModuleLinear.Read(acted), c.TermAs[C]("G.inv(x * s)")),
								At(group.InvIn.Read(grp), xs),
								At(group.MulIn.Read(grp), x, s)))
						values := c.Have(
							"both twisted values lie in M",
							"act(G.inv(x), p(x)) ∈ M.carrier ∧ act(G.inv(x * s), p(x * s)) ∈ M.carrier",
							By(
								pIn,
								xIn,
								sIn,
								action,
								group_action.ActIn,
								group.InvIn.Read(grp),
								group.MulIn.Read(grp),
								function_module.FunctionModuleValueIn))
						c.Show(
							"so the two twisted values agree",
							By(
								difference,
								values,
								At(group.InvUniqueOn.Read(additive), c.TermAs[B]("act(G.inv(x), p(x))"),
									c.TermAs[B]("-act(G.inv(x * s), p(x * s))")),
								At(group.InvInvOn.Read(additive), c.TermAs[B]("act(G.inv(x * s), p(x * s))")),
								group.InvIn.Read(additive)))
					}))
				constant := b.Have(
					"so they all equal 1⁻¹·p(1) = p(1)",
					"∀x:C. x ∈ G.carrier ⇒ act(G.inv(x), p(x)) = p(G.one)",
					Derive(func(c *Argument) {
						x := c.FixAs[C]("x")
						xIn := c.Assume()
						c.Show(
							"a function invariant under the generator is constant",
							By(
								xIn,
								pIn,
								sIn,
								generates,
								invariant,
								At(Read(cyclic_group.GeneratorInvariantConstant, grp), s,
									c.TermAs[Fun[C, B]]("λy:C. act(G.inv(y), p(y))"), x),
								group.InvOneOn.Read(grp),
								group_action.ActOne.Read(action),
								At(function_module.FunctionModuleValueIn, M, c.TermAs[Set[C]]("G.carrier"), p,
									c.TermAs[C]("G.one"))))
					}))
				b.Take(b.TermAs[B]("p(G.one)"))
				b.Show(
					"p is x ↦ x·p(1)",
					SplitConj(
						Case(
							"p(1) lies in M",
							By(pIn, function_module.FunctionModuleValueIn)),
						Case(
							"x·p(1) and p(x) agree at every x",
							Derive(func(c *Argument) {
								c.Do(Funext())
								x := c.FixAs[C]("x")
								c.Cases(c.Term("x ∈ G.carrier"))
								c.When(
									"at x in G, x·p(1) = x·(x⁻¹·p(x)) = p(x)",
									func(d *Argument, xIn Fact) {
										d.Do(By(
											xIn,
											pIn,
											constant.At(x),
											action,
											group_action.InvActCancel.At(G, carrier, act, d.TermAs[C]("G.inv(x)"), d.TermAs[B]("p(x)")),
											At(group.InvInvOn.Read(grp), x),
											group.InvIn.Read(grp),
											function_module.FunctionModuleValueIn))
									})
								c.Otherwise(
									"off G both are zero",
									func(d *Argument, xOut Fact) {
										d.Do(BySets(xOut, pIn, function_module.FunctionModuleDef, function_module.FunModuleDef))
									})
							}))))
			}))
		a.Show(
			"so D kills exactly the image of M",
			By(
				killed,
				recovered,
				module_homomorphism.ExactAtElementwise.At(
					a.TermAs[Fun[C, B]]("function_module(M, G.carrier).zero"),
					carrier,
					a.TermAs[Set[Fun[C, B]]]("function_module(M, G.carrier).carrier"),
					a.TermAs[Fun2[B, C, B]]("«embed»"),
					a.TermAs[Fun2[Fun[C, B], C, B]]("«difference»"))))
	}),
})}

// cyclicPrimitive — on a finite group generated by s, a function F with
// values in M and sum zero has a primitive along s: some P with
// P(x s) = P(x) + F(x) on G. G is the powers sʲ below the order of s, and
// the prefix sums of j ↦ F(sʲ) give P(sʲ).
var cyclicPrimitive = cyclicPrimitiveThm{family.Add(registry.ProofEntry{
	Name: "cyclicPrimitive",
	Key:  "prop_54363cb8ce74e1d5",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). ∀G:group_ops(C). ∀M:module_ops(A, B). ∀s:C. ∀F:(C → B).",
		Hypotheses: []string{
			"module_on(R, M)",
			"group_on(G)",
			"finite(G.carrier)",
			"s ∈ G.carrier",
			"G.carrier = cyclic_subgroup(G, s)",
			"∀x:C. x ∈ G.carrier ⇒ F(x) ∈ M.carrier",
			"module_sum(M.add, M.zero, G.carrier, F) = M.zero",
		},
		Conclusion: "∃P:(C → B). ∀x:C. x ∈ G.carrier ⇒ P(x) ∈ M.carrier ∧ P(x * s) = P(x) + F(x)",
		Abbrev: Abbrev{
			{Name: "powers", Text: "λj:num. monoid_pow(G.mul, G.one, s, j)"},
			{Name: "exponents", Text: "{j:num | j < group_element_order(G, s)}"},
			{Name: "coordinate", Text: "λx:C. inverse_on(«exponents», «powers», x)"},
			{Name: "next", Text: "λi:num. COND(i + 1 = group_element_order(G, s), 0, i + 1)"},
		},
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		G *Expr[GroupOps[C]],
		M *Expr[ModuleOps[A, B]],
		s *Expr[C],
		F *Arrow[C, B],
		given Fact,
	) {
		parts := a.Conjuncts(
			given,
			"M is a module",
			"G is a group",
			"G is finite",
			"s lies in G",
			"s generates G",
			"F takes its values in M",
			"F sums to zero over G")
		coefficients, grp, finite, sIn, generates, values, total :=
			parts[0], parts[1], parts[2], parts[3], parts[4], parts[5], parts[6]
		order := a.TermAs[Nat]("group_element_order(G, s)")
		exponents := a.TermAs[Set[Nat]]("«exponents»")
		powers := a.TermAs[Fun[Nat, C]]("«powers»")
		positive := a.Have(
			"s has positive order, G being finite",
			"0 < group_element_order(G, s)",
			By(grp, sIn, finite, cyclic_group.FiniteOrderPositive))
		enumerated := a.Have(
			"G is the powers of s below its order, all distinct",
			"image(«powers», «exponents») = G.carrier ∧ injective_on(«exponents», «powers»)",
			By(
				generates,
				positive,
				sIn,
				At(cyclic_group.CyclicSubgroupPowersBelowOrder.Read(grp), s),
				At(cyclic_group.PowersBelowOrderInjective.Read(grp), s)))
		powersIn := a.Have(
			"F takes its values in M at the powers of s",
			"∀j:num. j < group_element_order(G, s) ⇒ F(«powers»(j)) ∈ M.carrier",
			By(values, sIn, group.PowIn.Read(grp)))
		sumZero := a.Have(
			"so F(sʲ) sums to zero over the exponents below the order",
			"module_sum(M.add, M.zero, «exponents», λj:num. F(«powers»(j))) = M.zero",
			By(
				total,
				enumerated,
				powersIn,
				num_segment.FiniteBelowStrict.At(order),
				finite_sum.ModuleSumImage.Read(module.AddMonoidOn.Read(coefficients)).At(
					exponents, powers, F)))
		_, steps := a.ObtainAs[Fun[Nat, B]](
			"take a primitive of j ↦ F(sʲ) around the cycle of exponents",
			"∃q:(num → B). ∀i:num. "+
				"    i < group_element_order(G, s) ⇒ q(i) ∈ M.carrier ∧ q(«next»(i)) = q(i) + F(«powers»(i))",
			By(
				coefficients,
				powersIn,
				sumZero,
				finite_sum.ModuleSumCyclicPrimitive.Read(module.AddMonoidOn.Read(coefficients)).At(
					a.TermAs[Fun[Nat, B]]("λj:num. F(«powers»(j))"), order)))
		a.Take(a.TermAs[Fun[C, B]]("λx:C. q(«coordinate»(x))"))
		x := a.FixAs[C]("x")
		xIn := a.Assume()
		coordinate := a.TermAs[Nat]("«coordinate»(x)")
		located := a.Have(
			"x is sᶜ for its coordinate c below the order",
			"«coordinate»(x) < group_element_order(G, s) ∧ «powers»(«coordinate»(x)) = x",
			By(
				xIn,
				enumerated,
				functions.InverseOnIn.At(exponents, powers, x),
				functions.InverseOnRight.At(exponents, powers, x)))
		succPower := a.Have(
			"x s is sᶜ⁺¹",
			"«powers»(«coordinate»(x) + 1) = x * s",
			By(
				located,
				sIn,
				At(group.PowAdd.Read(grp), s, coordinate, a.TermAs[Nat]("1")),
				At(group.PowOne.Read(grp), s)))
		nextPower := a.Have(
			"x s is the power of s at the next exponent around the cycle",
			"«next»(«coordinate»(x)) < group_element_order(G, s) ∧ «powers»(«next»(«coordinate»(x))) = x * s",
			Derive(func(b *Argument) {
				b.Cases(b.Term("«coordinate»(x) + 1 = group_element_order(G, s)"))
				b.When(
					"at the last exponent, sᶜ⁺¹ is the identity, the power at 0",
					func(c *Argument, last Fact) {
						c.Do(By(last, positive, succPower, cyclic_group.PowOrderIsOne.At(G, s), comm_monoid.MonoidPowDef))
					})
				b.Otherwise(
					"before it, the next exponent is c + 1",
					func(c *Argument, earlier Fact) {
						c.Do(By(
							earlier,
							succPower,
							c.Have(
								"c + 1 is below the order",
								"«coordinate»(x) + 1 < group_element_order(G, s)",
								ByArith(earlier, located))))
					})
			}))
		shifted := a.Have(
			"so the coordinate of x s is the next exponent",
			"«coordinate»(x * s) = «next»(«coordinate»(x))",
			By(
				nextPower,
				enumerated,
				functions.InverseOnLeft.At(exponents, powers, a.TermAs[Nat]("«next»(«coordinate»(x))"))))
		a.Show(
			"so P(x s) = q(c + 1) = q(c) + F(sᶜ) = P(x) + F(x)",
			By(located, shifted, steps.At(coordinate)))
	}),
})}

// augmentationKillsDifference — when s commutes with every member of the
// finite group G, the augmentation kills D: ε is linear, ε(s·p) = s·ε(p)
// as x⁻¹ s = s x⁻¹, and ε(p(· s)) = s·ε(p) as ε is a homomorphism of
// modules of G.
var augmentationKillsDifference = augmentationKillsDifferenceThm{family.Add(registry.ProofEntry{
	Name: "augmentationKillsDifference",
	Key:  "prop_f0b61e9659eaf42c",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). " +
			"∀G:group_ops(C). " +
			"∀M:module_ops(A, B). " +
			"∀act:(C → B → B). " +
			"∀s:C. " +
			"∀p:(C → B).",
		Hypotheses: []string{
			"group_module(R, G, M, act)",
			"finite(G.carrier)",
			"s ∈ G.carrier",
			"∀x:C. x ∈ G.carrier ⇒ s * x = x * s",
			"p ∈ function_module(M, G.carrier).carrier",
		},
		Conclusion: "«augmentation»(«difference»(p)) = M.zero",
		Abbrev: Abbrev{
			{Name: "values", Text: "λp:(C → B). λy:C. COND(y ∈ G.carrier, act(s, p(y)), M.zero)"},
		},
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		G *Expr[GroupOps[C]],
		M *Expr[ModuleOps[A, B]],
		act *Arrow2[C, B, B],
		acted, finite Fact,
		s *Expr[C],
		sIn, central Fact,
		p *Arrow[C, B],
		pIn Fact,
	) {
		action := group_module.GroupModuleAction.Read(acted)
		grp := group_action.ActingGroup.Read(action)
		carrier := a.TermAs[Set[B]]("M.carrier")
		groupCarrier := a.TermAs[Set[C]]("G.carrier")
		space := a.TermAs[ModuleOps[A, Fun[C, B]]]("function_module(M, G.carrier)")
		augmentation := a.Have(
			"ε is a homomorphism of modules of G",
			"group_module_homomorphism(R, "+
				"    G, "+
				"    function_module(M, G.carrier), "+
				"    coinduced_action(G, M), "+
				"    M, "+
				"    act, "+
				"    «augmentation»)",
			By(acted, finite, group_cohomology.CoinducedAugmentationEquivariant))
		terms := a.Have(
			"on G, x⁻¹·(s·p(x)) = s·(x⁻¹·p(x)), x⁻¹ commuting with s",
			Statement{
				Binders:    "∀x:C.",
				Hypotheses: []string{"x ∈ G.carrier"},
				Conclusion: "act(G.inv(x), «values»(p, x)) = act(s, act(G.inv(x), p(x))) ∧ " +
					"act(G.inv(x), p(x)) ∈ M.carrier",
			},
			Derive(func(b *Argument) {
				x := b.FixAs[C]("x")
				xIn := b.Assume()
				xInv := b.TermAs[C]("G.inv(x)")
				value := b.TermAs[B]("p(x)")
				b.Show(
					"both are (x⁻¹ s)·p(x)",
					By(
						xIn,
						sIn,
						pIn,
						central.At(xInv),
						At(group.InvIn.Read(grp), x),
						action,
						group_action.ActMul.At(G, carrier, act, xInv, s, value),
						group_action.ActMul.At(G, carrier, act, s, xInv, value),
						group_action.ActIn.At(G, carrier, act, xInv, value),
						function_module.FunctionModuleValueIn.At(M, groupCarrier, p, x)))
			}))
		onValues := a.Have(
			"so ε(s·p) = s·ε(p)",
			"«augmentation»(«values»(p)) = act(s, «augmentation»(p))",
			By(
				finite,
				terms,
				sIn,
				finite_sum.ModuleSumCongruence.At(
					a.TermAs[Op[B]]("M.add"),
					a.TermAs[B]("M.zero"),
					groupCarrier,
					a.TermAs[Fun[C, B]]("λx:C. act(G.inv(x), «values»(p, x))"),
					a.TermAs[Fun[C, B]]("λx:C. act(s, act(G.inv(x), p(x)))")),
				module_homomorphism.HomSum.At(R, M, M, a.TermAs[Fun[B, B]]("act(s)"), groupCarrier,
					a.TermAs[Fun[C, B]]("λx:C. act(G.inv(x), p(x))")),
				At(group_module.GroupModuleLinear.Read(acted), s)))
		members := a.Have(
			"s·p and p(· s) lie in the coinduced module",
			"«values»(p) ∈ function_module(M, G.carrier).carrier ∧ "+
				"coinduced_action(G, M, s, p) ∈ function_module(M, G.carrier).carrier",
			By(
				sIn,
				pIn,
				group_module.GroupModuleModule.Read(acted),
				At(group_module.GroupModuleLinear.Read(acted), s),
				function_module.PointwiseMapHom.At(
					R,
					M,
					M,
					groupCarrier,
					groupCarrier,
					a.TermAs[Fun[C, C]]("λt:C. t"),
					a.TermAs[Fun2[C, B, B]]("λt:C. act(s)")),
				module_homomorphism.HomIn,
				group_action.ActIn.Read(
					group_module.GroupModuleAction.Read(group_module.GroupModuleHomSource.Read(augmentation)))))
		linear := group_module.GroupModuleHomLinear.Read(augmentation)
		a.Show(
			"ε is linear and ε(p(· s)) = s·ε(p), so ε(D(p)) = s·ε(p) − s·ε(p) = 0",
			By(
				onValues,
				sIn,
				pIn,
				members,
				At(module_homomorphism.HomAdd.Read(linear), a.TermAs[Fun[C, B]]("«values»(p)"),
					a.TermAs[Fun[C, B]]("function_module(M, G.carrier).neg(coinduced_action(G, M, s, p))")),
				module_homomorphism.HomNeg.At(R, space, M, a.TermAs[Fun[Fun[C, B], B]]("«augmentation»"),
					a.TermAs[Fun[C, B]]("coinduced_action(G, M, s, p)")),
				linear,
				At(group_module.GroupModuleHomEquivariant.Read(augmentation), s, p),
				group.InvIn.Read(
					module.AddGroupOn.Read(
						group_module.GroupModuleModule.Read(group_module.GroupModuleHomSource.Read(augmentation)))),
				At(group.RightInverseOn.Read(module.AddGroupOn.Read(group_module.GroupModuleModule.Read(acted))),
					a.TermAs[B]("act(s, «augmentation»(p))")),
				module_homomorphism.HomIn.Read(linear),
				action,
				group_action.ActIn))
	}),
})}

// liftZeroAugmentation — for a finite group G generated by s, a function q
// on G whose augmentation is zero is D of a function: the twisted values
// w(x) = (x s)⁻¹·q(x) sum to s⁻¹·ε(q) = 0, so they have a primitive P
// along s, and p(x) = x·(−P(x)), whose twisted values −P differ along s by
// w, has (x s)⁻¹·D(p)(x) = w(x), so D(p) = q.
var liftZeroAugmentation = liftZeroAugmentationThm{family.Add(registry.ProofEntry{
	Name: "liftZeroAugmentation",
	Key:  "prop_1e200d05df9b76ed",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). " +
			"∀G:group_ops(C). " +
			"∀M:module_ops(A, B). " +
			"∀act:(C → B → B). " +
			"∀s:C. " +
			"∀q:(C → B).",
		Hypotheses: []string{
			"group_module(R, G, M, act)",
			"finite(G.carrier)",
			"s ∈ G.carrier",
			"G.carrier = cyclic_subgroup(G, s)",
			"q ∈ function_module(M, G.carrier).carrier",
			"«augmentation»(q) = M.zero",
		},
		Conclusion: "∃p:(C → B). p ∈ function_module(M, G.carrier).carrier ∧ «difference»(p) = q",
		Abbrev: Abbrev{
			{Name: "lift", Text: "λx:C. COND(x ∈ G.carrier, act(x, -P(x)), M.zero)"},
		},
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		G *Expr[GroupOps[C]],
		M *Expr[ModuleOps[A, B]],
		act *Arrow2[C, B, B],
		acted, finite Fact,
		s *Expr[C],
		sIn, generates Fact,
		q *Arrow[C, B],
		qIn, balanced Fact,
	) {
		action := group_module.GroupModuleAction.Read(acted)
		grp := group_action.ActingGroup.Read(action)
		coefficients := group_module.GroupModuleModule.Read(acted)
		additive := module.AddGroupOn.Read(coefficients)
		carrier := a.TermAs[Set[B]]("M.carrier")
		groupCarrier := a.TermAs[Set[C]]("G.carrier")
		sInv := a.TermAs[C]("G.inv(s)")
		central := a.Have(
			"s commutes with every member of G, the group it generates",
			"∀x:C. x ∈ G.carrier ⇒ s * x = x * s",
			By(grp, sIn, generates, cyclic_group.CyclicGeneratorCentral))
		weights := a.Have(
			"(x s)⁻¹·q(x) is s⁻¹·(x⁻¹·q(x)), and x⁻¹·q(x) lies in M",
			Statement{
				Binders: "∀x:C.",
				Hypotheses: []string{
					"x ∈ G.carrier",
				},
				Conclusion: "act(G.inv(x * s), q(x)) = act(G.inv(s), act(G.inv(x), q(x))) ∧ " +
					"act(G.inv(x), q(x)) ∈ M.carrier",
			},
			Derive(func(b *Argument) {
				x := b.FixAs[C]("x")
				xIn := b.Assume()
				xInv := b.TermAs[C]("G.inv(x)")
				value := b.TermAs[B]("q(x)")
				b.Show(
					"(x s)⁻¹ = s⁻¹ x⁻¹",
					By(
						sIn,
						xIn,
						qIn,
						At(group.InvMulOn.Read(grp), x, s),
						group.InvIn.Read(grp),
						action,
						group_action.ActMul.At(G, carrier, act, sInv, xInv, value),
						group_action.ActIn.At(G, carrier, act, xInv, value),
						function_module.FunctionModuleValueIn.At(M, groupCarrier, q, x)))
			}))
		total := a.Have(
			"so the twisted values w(x) = (x s)⁻¹·q(x) sum to s⁻¹·ε(q) = 0",
			"module_sum(M.add, M.zero, G.carrier, λx:C. act(G.inv(x * s), q(x))) = M.zero",
			By(
				finite,
				weights,
				balanced,
				sIn,
				finite_sum.ModuleSumCongruence.At(
					a.TermAs[Op[B]]("M.add"),
					a.TermAs[B]("M.zero"),
					groupCarrier,
					a.TermAs[Fun[C, B]]("λx:C. act(G.inv(x * s), q(x))"),
					a.TermAs[Fun[C, B]]("λx:C. act(G.inv(s), act(G.inv(x), q(x)))")),
				module_homomorphism.HomSum.At(R, M, M, a.TermAs[Fun[B, B]]("act(G.inv(s))"), groupCarrier,
					a.TermAs[Fun[C, B]]("λx:C. act(G.inv(x), q(x))")),
				At(group_module.GroupModuleLinear.Read(acted), sInv),
				At(group.InvIn.Read(grp), s),
				module_homomorphism.HomZero.At(R, M, M, a.TermAs[Fun[B, B]]("act(G.inv(s))"))))
		_, primitive := a.ObtainAs[Fun[C, B]](
			"take a primitive P of w along s",
			"∃P:(C → B). ∀x:C. x ∈ G.carrier ⇒ P(x) ∈ M.carrier ∧ P(x * s) = P(x) + act(G.inv(x * s), q(x))",
			By(
				finite,
				total,
				generates,
				sIn,
				qIn,
				coefficients,
				grp,
				At(cyclicPrimitive, R, G, M, s, a.TermAs[Fun[C, B]]("λx:C. act(G.inv(x * s), q(x))")),
				action,
				group_action.ActIn,
				group.InvIn.Read(grp),
				group.MulIn.Read(grp),
				function_module.FunctionModuleValueIn))
		lift := a.TermAs[Fun[C, B]]("«lift»")
		liftIn := a.Have(
			"p(x) = x·(−P(x)) on G, zero off G, lies in the coinduced module",
			"«lift» ∈ function_module(M, G.carrier).carrier",
			Simp(Fwd(function_module.FunctionModuleDef), Fwd(function_module.FunModuleDef)),
			BySets(
				primitive,
				group_action.ActIn.Read(action),
				group.InvIn.Read(additive),
				group.OneIn.Read(additive)))
		twisted := a.Have(
			"its twisted values are −P",
			Statement{
				Binders: "∀x:C.",
				Hypotheses: []string{
					"x ∈ G.carrier",
				},
				Conclusion: "act(G.inv(x), act(x, -P(x))) = -P(x) ∧ " +
					"act(G.inv(x * s), act(x * s, -P(x * s))) = -P(x * s)",
			},
			Derive(func(b *Argument) {
				x := b.FixAs[C]("x")
				xIn := b.Assume()
				xs := b.TermAs[C]("x * s")
				b.Show(
					"x⁻¹ undoes x",
					By(
						primitive.At(x),
						primitive.At(xs),
						sIn,
						xIn,
						action,
						group_action.InvActCancel.At(G, carrier, act, x, b.TermAs[B]("-P(x)")),
						group_action.InvActCancel.At(G, carrier, act, xs, b.TermAs[B]("-P(x * s)")),
						group.InvIn.Read(additive),
						group.MulIn.Read(grp)))
			}))
		difference := a.Have(
			"D maps the coinduced module into itself",
			"«difference»(«lift») ∈ function_module(M, G.carrier).carrier",
			By(
				liftIn,
				module_homomorphism.HomIn.Read(group_module.GroupModuleHomLinear.Read(a.Have(
					"D is a homomorphism of modules of G",
					"group_module_homomorphism(R, "+
						"    G, "+
						"    function_module(M, G.carrier), "+
						"    coinduced_action(G, M), "+
						"    function_module(M, G.carrier), "+
						"    coinduced_action(G, M), "+
						"    «difference»)",
					By(acted, sIn, central, coinducedDifferenceEquivariant))))))
		a.Take(lift)
		a.Show(
			"p lies in the coinduced module and D(p) = q point by point",
			SplitConj(
				Case(
					"p lies in the coinduced module",
					By(liftIn)),
				Case(
					"D(p) and q agree at every x",
					Derive(func(b *Argument) {
						b.Do(Funext())
						x := b.FixAs[C]("x")
						b.Cases(b.Term("x ∈ G.carrier"))
						b.When(
							"at x in G, (x s)⁻¹·D(p)(x) = −P(x) + P(x s) = w(x) = (x s)⁻¹·q(x)",
							func(c *Argument, xIn Fact) {
								xs := c.TermAs[C]("x * s")
								inverse := c.TermAs[C]("G.inv(x * s)")
								xsIn := c.Have(
									"x s lies in G",
									"x * s ∈ G.carrier",
									By(xIn, sIn, group.MulIn.Read(grp)))
								weight := c.Have(
									"w(x) lies in M",
									"act(G.inv(x * s), q(x)) ∈ M.carrier",
									By(
										xsIn,
										qIn,
										At(group.InvIn.Read(grp), xs),
										group_action.ActIn.At(G, carrier, act, inverse, c.TermAs[B]("q(x)")),
										action,
										function_module.FunctionModuleValueIn.At(M, groupCarrier, q, x)))
								twistedEqual := c.Have(
									"(x s)⁻¹ takes D(p)(x) and q(x) to the same twisted value",
									"act(G.inv(x * s), «difference»(«lift», x)) = act(G.inv(x * s), q(x))",
									By(
										xsIn,
										weight,
										twisted.At(x),
										primitive.At(x),
										primitive.At(xs),
										sIn,
										xIn,
										liftIn,
										central,
										At(twistedDifference, R, G, M, act, s, lift, x),
										acted,
										At(group.InvInvOn.Read(additive), c.TermAs[B]("P(x * s)")),
										At(group.InvMulCancelLeftOn.Read(additive), c.TermAs[B]("P(x)"),
											c.TermAs[B]("act(G.inv(x * s), q(x))"))))
								c.Do(By(
									twistedEqual,
									sIn,
									xIn,
									qIn,
									difference,
									action,
									group_action.InvActCancel.At(G, carrier, act, inverse, c.TermAs[B]("q(x)")),
									group_action.InvActCancel.At(G, carrier, act, inverse, c.TermAs[B]("«difference»(«lift», x)")),
									At(group.InvInvOn.Read(grp), xs),
									group.MulIn.Read(grp),
									group.InvIn.Read(grp),
									function_module.FunctionModuleValueIn))
							})
						b.Otherwise(
							"off G both are zero",
							func(c *Argument, xOut Fact) {
								vanishes := c.Have(
									"q vanishes off G",
									"q(x) = M.zero",
									BySets(xOut, qIn, function_module.FunctionModuleDef, function_module.FunModuleDef))
								c.Do(
									Simp(
										Fwd(function_module.FunAddDef),
										Fwd(function_module.FunNegDef),
										Fwd(group_module.CoinducedActionDef)),
									By(
										xOut,
										vanishes,
										At(group.RightInverseOn.Read(additive), c.TermAs[B]("M.zero")),
										group.OneIn.Read(additive)))
							})
					}))))
	}),
})}

// cyclicDifferenceImage — for a finite group G generated by s, D maps the
// coinduced module onto the kernel of the augmentation.
var cyclicDifferenceImage = cyclicDifferenceImageThm{family.Add(registry.ProofEntry{
	Name: "cyclicDifferenceImage",
	Key:  "prop_5f2c0abdf262a4ab",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). ∀G:group_ops(C). ∀M:module_ops(A, B). ∀act:(C → B → B). ∀s:C.",
		Hypotheses: []string{
			"group_module(R, G, M, act)",
			"finite(G.carrier)",
			"s ∈ G.carrier",
			"G.carrier = cyclic_subgroup(G, s)",
		},
		Conclusion: "exact_at(M.zero, " +
			"    function_module(M, G.carrier).carrier, " +
			"    function_module(M, G.carrier).carrier, " +
			"    «difference», " +
			"    «augmentation»)",
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		G *Expr[GroupOps[C]],
		M *Expr[ModuleOps[A, B]],
		act *Arrow2[C, B, B],
		acted, finite Fact,
		s *Expr[C],
		sIn, generates Fact,
	) {
		grp := group_action.ActingGroup.Read(group_module.GroupModuleAction.Read(acted))
		central := a.Have(
			"s commutes with every member of G, the group it generates",
			"∀x:C. x ∈ G.carrier ⇒ s * x = x * s",
			By(grp, sIn, generates, cyclic_group.CyclicGeneratorCentral))
		difference := group_module.GroupModuleHomLinear.Read(a.Have(
			"D is a homomorphism of modules of G",
			"group_module_homomorphism(R, "+
				"    G, "+
				"    function_module(M, G.carrier), "+
				"    coinduced_action(G, M), "+
				"    function_module(M, G.carrier), "+
				"    coinduced_action(G, M), "+
				"    «difference»)",
			By(acted, sIn, central, coinducedDifferenceEquivariant)))
		into := a.Have(
			"D maps the coinduced module into the kernel of ε",
			Statement{
				Binders:    "∀p:(C → B).",
				Hypotheses: []string{"p ∈ function_module(M, G.carrier).carrier"},
				Conclusion: "«difference»(p) ∈ function_module(M, G.carrier).carrier ∧ " +
					"«augmentation»(«difference»(p)) = M.zero",
			},
			By(
				acted,
				finite,
				sIn,
				central,
				module_homomorphism.HomIn.Read(difference),
				augmentationKillsDifference))
		onto := a.Have(
			"and reaches every function of augmentation zero",
			Statement{
				Binders: "∀q:(C → B).",
				Hypotheses: []string{
					"q ∈ function_module(M, G.carrier).carrier",
					"«augmentation»(q) = M.zero",
				},
				Conclusion: "∃p:(C → B). p ∈ function_module(M, G.carrier).carrier ∧ «difference»(p) = q",
			},
			By(acted, finite, sIn, generates, liftZeroAugmentation))
		a.Show(
			"so the image of D is the kernel of ε",
			By(
				into,
				onto,
				module_homomorphism.ExactAtElementwise.At(
					a.TermAs[B]("M.zero"),
					a.TermAs[Set[Fun[C, B]]]("function_module(M, G.carrier).carrier"),
					a.TermAs[Set[Fun[C, B]]]("function_module(M, G.carrier).carrier"),
					a.TermAs[Fun2[Fun[C, B], C, B]]("«difference»"),
					a.TermAs[Fun[Fun[C, B], B]]("«augmentation»"))))
	}),
})}

// cyclicEmbeddingSequence — for a finite group G generated by s, the
// cochains of 0 → M → F → K → 0 form a short exact sequence of complexes:
// m ↦ (x ↦ x·m) embeds M in the coinduced module F onto the kernel of D
// (cyclicDifferenceKernel), and D maps F onto the kernel K of the
// augmentation (cyclicDifferenceImage), commuting with the action of G.
var cyclicEmbeddingSequence = cyclicEmbeddingSequenceThm{family.Add(registry.ProofEntry{
	Name: "cyclicEmbeddingSequence",
	Key:  "prop_dd89addf0331bbe5",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). ∀G:group_ops(C). ∀M:module_ops(A, B). ∀act:(C → B → B). ∀s:C.",
		Hypotheses: []string{
			"group_module(R, G, M, act)",
			"finite(G.carrier)",
			"s ∈ G.carrier",
			"G.carrier = cyclic_subgroup(G, s)",
		},
		Conclusion: "short_exact_cochain_complexes(R, " +
			"    «cochains», " +
			"    «coinducedCochains», " +
			"    «kernelCochains», " +
			"    λn:num. λc:((num → C) → B). λt:(num → C). «embed»(c(t)), " +
			"    λn:num. λc:((num → C) → C → B). λt:(num → C). «difference»(c(t)))",
		Abbrev: Abbrev{
			{Name: "kernel", Text: "restrict_module(function_module(M, G.carrier), " +
				"    group_kernel(M.zero, function_module(M, G.carrier).carrier, «augmentation»))"},
			{Name: "embed", Text: "λm:B. λx:C. COND(x ∈ G.carrier, act(x, m), M.zero)"},
			{Name: "cochains", Text: "group_cochain_complex(R, G, M, act)"},
			{Name: "coinducedCochains", Text: "group_cochain_complex(R, " +
				"    G, " +
				"    function_module(M, G.carrier), " +
				"    coinduced_action(G, M))"},
			{Name: "kernelCochains", Text: "group_cochain_complex(R, G, «kernel», coinduced_action(G, M))"},
		},
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		G *Expr[GroupOps[C]],
		M *Expr[ModuleOps[A, B]],
		act *Arrow2[C, B, B],
		acted, finite Fact,
		s *Expr[C],
		sIn, generates Fact,
	) {
		grp := group_action.ActingGroup.Read(group_module.GroupModuleAction.Read(acted))
		space := a.TermAs[ModuleOps[A, Fun[C, B]]]("function_module(M, G.carrier)")
		rightAction := a.TermAs[Fun3[C, Fun[C, B], C, B]]("coinduced_action(G, M)")
		kernel := a.TermAs[ModuleOps[A, Fun[C, B]]]("«kernel»")
		coinduced := a.Conjuncts(
			GroupPremises(
				grp, group_module.GroupModuleModule.Read(acted), At(group_cohomology.CoinducedAcyclic, R, G, M)),
			"G acts on the coinduced module F",
			"F has no cohomology in positive degrees")
		central := a.Have(
			"s commutes with every member of G, the group it generates",
			"∀x:C. x ∈ G.carrier ⇒ s * x = x * s",
			By(grp, sIn, generates, cyclic_group.CyclicGeneratorCentral))
		augmentation := a.Conjuncts(
			GroupPremises(acted, finite, At(group_cohomology.CoinducedAugmentationEquivariant, R, G, M, act)),
			"ε is a homomorphism of modules of G",
			"onto M")
		augmentationSequence := a.Conjuncts(
			GroupPremises(acted, finite, At(group_cohomology.CoinducedAugmentationSequence, R, G, M, act)),
			"its kernel K is a module of G",
			"0 → K → F → M → 0 gives a short exact sequence of cochain complexes")
		image := a.Have(
			"D maps F onto K",
			"exact_at(M.zero, "+
				"    function_module(M, G.carrier).carrier, "+
				"    function_module(M, G.carrier).carrier, "+
				"    «difference», "+
				"    «augmentation»)",
			By(acted, finite, sIn, generates, cyclicDifferenceImage))
		equivariant := a.Have(
			"D is a homomorphism of modules of G from F to F",
			"group_module_homomorphism(R, "+
				"    G, "+
				"    function_module(M, G.carrier), "+
				"    coinduced_action(G, M), "+
				"    function_module(M, G.carrier), "+
				"    coinduced_action(G, M), "+
				"    «difference»)",
			By(acted, sIn, central, coinducedDifferenceEquivariant))
		onto := a.Have(
			"whose image is K",
			"image(«difference», function_module(M, G.carrier).carrier) = «kernel».carrier",
			By(image, module_homomorphism.ExactAtDef, module_record.RestrictModuleFields))
		into := a.Have(
			"so D takes F into K",
			Statement{
				Binders: "∀p:(C → B).",
				Hypotheses: []string{
					"p ∈ function_module(M, G.carrier).carrier",
				},
				Conclusion: "«difference»(p) ∈ " +
					"group_kernel(M.zero, function_module(M, G.carrier).carrier, «augmentation»)",
			},
			By(image, module_homomorphism.ExactAtDef, set_image.FunInImage))
		difference := a.Have(
			"so D is a homomorphism of modules of G from F onto K",
			"group_module_homomorphism(R, "+
				"    G, "+
				"    function_module(M, G.carrier), "+
				"    coinduced_action(G, M), "+
				"    «kernel», "+
				"    coinduced_action(G, M), "+
				"    «difference»)",
			Simp(Fwd(group_module.GroupModuleHomomorphismDef)),
			By(
				coinduced[0],
				augmentationSequence[0],
				group_module.GroupModuleHomEquivariant.Read(equivariant),
				module_homomorphism.HomCorestrict.At(
					R,
					space,
					space,
					a.TermAs[Fun2[Fun[C, B], C, B]]("«difference»"),
					a.TermAs[Set[Fun[C, B]]](
						"group_kernel(M.zero, function_module(M, G.carrier).carrier, «augmentation»)")),
				group_module.GroupModuleHomLinear.Read(equivariant),
				module_homomorphism.KernelSubmodule.Read(group_module.GroupModuleHomLinear.Read(augmentation[0])),
				into))
		a.Show(
			"so 0 → M → F → K → 0 gives a short exact sequence of cochain complexes",
			By(
				acted,
				sIn,
				generates,
				difference,
				onto,
				group_cohomology.CoinducedEmbedding,
				cyclicDifferenceKernel,
				module_record.RestrictModuleFields,
				At(group_cohomology.GroupCohomologyLongExact, R, G, M, act, space, rightAction, kernel, rightAction,
					a.TermAs[Fun2[B, C, B]]("«embed»"), a.TermAs[Fun2[Fun[C, B], C, B]]("«difference»"))))
	}),
})}

// cyclicDimensionShift — for a finite group G generated by s and K the
// kernel of the augmentation of the coinduced module F, the connecting maps
// of 0 → M → F → K → 0 and 0 → K → F → M → 0 shift cohomology by one in
// every positive degree n, F having no cohomology there (CoinducedAcyclic):
// Hⁿ(M) ≅ Hⁿ⁺¹(K) and Hⁿ(K) ≅ Hⁿ⁺¹(M).
var cyclicDimensionShift = cyclicDimensionShiftThm{family.Add(registry.ProofEntry{
	Name: "cyclicDimensionShift",
	Key:  "prop_f4f04cdbc30d28d3",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). ∀G:group_ops(C). ∀M:module_ops(A, B). ∀act:(C → B → B). ∀s:C. ∀n:num.",
		Hypotheses: []string{
			"group_module(R, G, M, act)",
			"finite(G.carrier)",
			"s ∈ G.carrier",
			"G.carrier = cyclic_subgroup(G, s)",
			"0 < n",
		},
		Conclusion: "module_isomorphic(R, " +
			"    group_cohomology(R, G, M, act, n), " +
			"    group_cohomology(R, G, «kernel», coinduced_action(G, M), n + 1)) ∧ " +
			"module_isomorphic(R, " +
			"    group_cohomology(R, G, «kernel», coinduced_action(G, M), n), " +
			"    group_cohomology(R, G, M, act, n + 1))",
		Abbrev: Abbrev{
			{Name: "kernel", Text: "restrict_module(function_module(M, G.carrier), " +
				"    group_kernel(M.zero, function_module(M, G.carrier).carrier, «augmentation»))"},
			{Name: "embed", Text: "λm:B. λx:C. COND(x ∈ G.carrier, act(x, m), M.zero)"},
			{Name: "cochains", Text: "group_cochain_complex(R, G, M, act)"},
			{Name: "coinducedCochains", Text: "group_cochain_complex(R, " +
				"    G, " +
				"    function_module(M, G.carrier), " +
				"    coinduced_action(G, M))"},
			{Name: "kernelCochains", Text: "group_cochain_complex(R, G, «kernel», coinduced_action(G, M))"},
		},
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		G *Expr[GroupOps[C]],
		M *Expr[ModuleOps[A, B]],
		act *Arrow2[C, B, B],
		acted, finite Fact,
		s *Expr[C],
		sIn, generates Fact,
		n *Expr[Nat],
		positive Fact,
	) {
		grp := group_action.ActingGroup.Read(group_module.GroupModuleAction.Read(acted))
		cochains := a.TermAs[ComplexOps[A, Fun[Fun[Nat, C], B]]]("«cochains»")
		coinducedCochains := a.TermAs[ComplexOps[A, Fun2[Fun[Nat, C], C, B]]]("«coinducedCochains»")
		kernelCochains := a.TermAs[ComplexOps[A, Fun2[Fun[Nat, C], C, B]]]("«kernelCochains»")
		coinduced := a.Conjuncts(
			GroupPremises(
				grp, group_module.GroupModuleModule.Read(acted), At(group_cohomology.CoinducedAcyclic, R, G, M)),
			"G acts on the coinduced module F",
			"F has no cohomology in positive degrees")
		augmentationSequence := a.Conjuncts(
			GroupPremises(acted, finite, At(group_cohomology.CoinducedAugmentationSequence, R, G, M, act)),
			"its kernel K is a module of G",
			"0 → K → F → M → 0 gives a short exact sequence of cochain complexes")
		embeddingSequence := a.Have(
			"0 → M → F → K → 0 gives a short exact sequence of cochain complexes",
			"short_exact_cochain_complexes(R, "+
				"    «cochains», "+
				"    «coinducedCochains», "+
				"    «kernelCochains», "+
				"    λn:num. λc:((num → C) → B). λt:(num → C). «embed»(c(t)), "+
				"    λn:num. λc:((num → C) → C → B). λt:(num → C). «difference»(c(t)))",
			By(acted, finite, sIn, generates, cyclicEmbeddingSequence))
		acyclic := a.Have(
			"F has no cohomology in degrees n and n + 1",
			"cocycles(«coinducedCochains», n) = coboundaries(«coinducedCochains», n) ∧ "+
				"cocycles(«coinducedCochains», n + 1) = coboundaries(«coinducedCochains», n + 1)",
			By(
				coinduced[1],
				positive,
				a.Have(
					"n + 1 is positive",
					"0 < n + 1",
					ByArith(positive))))
		a.Show(
			"so the two connecting maps are isomorphisms",
			Simp(Fwd(group_cohomology.GroupCohomologyDef)),
			SplitConj(
				Case(
					"Hⁿ(M) ≅ Hⁿ⁺¹(K), by the connecting map of 0 → K → F → M → 0",
					By(
						augmentationSequence[1],
						positive,
						acyclic,
						module_homomorphism.IsomorphicOfIsomorphism,
						a.Unfolded(GroupPremises(augmentationSequence[1], At(
							cohomology_long_exact.CoconnectingIsomorphism,
							R,
							kernelCochains,
							coinducedCochains,
							cochains,
							a.Term("λn:num. λc:((num → C) → C → B). λt:(num → C). c(t)"),
							a.Term("λn:num. λc:((num → C) → C → B). λt:(num → C). «augmentation»(c(t))"),
							n)), cochain_complex.CochainExactAtDef))),
				Case(
					"Hⁿ(K) ≅ Hⁿ⁺¹(M), by the connecting map of 0 → M → F → K → 0",
					By(
						embeddingSequence,
						positive,
						acyclic,
						module_homomorphism.IsomorphicOfIsomorphism,
						a.Unfolded(GroupPremises(embeddingSequence, At(
							cohomology_long_exact.CoconnectingIsomorphism,
							R,
							cochains,
							coinducedCochains,
							kernelCochains,
							a.Term("λn:num. λc:((num → C) → B). λt:(num → C). «embed»(c(t))"),
							a.Term("λn:num. λc:((num → C) → C → B). λt:(num → C). «difference»(c(t))"),
							n)), cochain_complex.CochainExactAtDef)))))
	}),
})}

// CyclicPeriodicity — the cohomology of a finite cyclic group is periodic
// of period two in positive degrees: Hⁿ(G, M) ≅ Hⁿ⁺²(G, M) for n ≥ 1,
// through Hⁿ(M) ≅ Hⁿ⁺¹(K) ≅ Hⁿ⁺²(M) with K the kernel of the
// augmentation of the coinduced module.
var CyclicPeriodicity = cyclicPeriodicityThm{family.Add(registry.ProofEntry{
	Name: "CyclicPeriodicity",
	Key:  "prop_840066f92a44dc43",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). ∀G:group_ops(C). ∀M:module_ops(A, B). ∀act:(C → B → B). ∀s:C. ∀n:num.",
		Hypotheses: []string{
			"group_module(R, G, M, act)",
			"finite(G.carrier)",
			"s ∈ G.carrier",
			"G.carrier = cyclic_subgroup(G, s)",
			"0 < n",
		},
		Conclusion: "module_isomorphic(R, " +
			"    group_cohomology(R, G, M, act, n), " +
			"    group_cohomology(R, G, M, act, n + 2))",
		Abbrev: Abbrev{
			{Name: "kernel", Text: "restrict_module(function_module(M, G.carrier), " +
				"    group_kernel(M.zero, " +
				"        function_module(M, G.carrier).carrier, " +
				"        λp:(C → B). module_sum(M.add, M.zero, G.carrier, λx:C. act(G.inv(x), p(x)))))"},
		},
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		G *Expr[GroupOps[C]],
		M *Expr[ModuleOps[A, B]],
		act *Arrow2[C, B, B],
		acted, finite Fact,
		s *Expr[C],
		sIn, generates Fact,
		n *Expr[Nat],
		positive Fact,
	) {
		next := a.TermAs[Nat]("n + 1")
		shifts := a.Have(
			"Hⁿ(M) ≅ Hⁿ⁺¹(K) by the shift at n, and Hⁿ⁺¹(K) ≅ Hⁿ⁺²(M) by the shift at n + 1",
			"module_isomorphic(R, "+
				"    group_cohomology(R, G, M, act, n), "+
				"    group_cohomology(R, G, «kernel», coinduced_action(G, M), n + 1)) ∧ "+
				"module_isomorphic(R, "+
				"    group_cohomology(R, G, «kernel», coinduced_action(G, M), n + 1), "+
				"    group_cohomology(R, G, M, act, n + 2))",
			By(
				acted,
				finite,
				sIn,
				generates,
				positive,
				a.Have(
					"n + 1 is positive and n + 1 + 1 = n + 2",
					"0 < n + 1 ∧ n + 1 + 1 = n + 2",
					ByArith(positive)),
				At(cyclicDimensionShift, R, G, M, act, s, n),
				At(cyclicDimensionShift, R, G, M, act, s, next)))
		a.Show(
			"so Hⁿ(M) ≅ Hⁿ⁺²(M)",
			By(
				shifts,
				At(module_homomorphism.IsomorphicTrans,
					R,
					a.TermAs[ModuleOps[A, Set[Fun[Fun[Nat, C], B]]]]("group_cohomology(R, G, M, act, n)"),
					a.TermAs[ModuleOps[A, Set[Fun2[Fun[Nat, C], C, B]]]](
						"group_cohomology(R, G, «kernel», coinduced_action(G, M), n + 1)"),
					a.TermAs[ModuleOps[A, Set[Fun[Fun[Nat, C], B]]]]("group_cohomology(R, G, M, act, n + 2)"))))
	}),
})}

// GroupModuleNormKillsDifferences — for a member s of a finite group G
// acting on M, the norm N kills (s − 1)M: the terms g·(s·m) of N(s·m) are
// the (g s)·m, the terms of N(m) reindexed by right translation by s, so
// N(s·m) = N(m), and N is linear.
var GroupModuleNormKillsDifferences = groupModuleNormKillsDifferencesThm{family.Add(registry.ProofEntry{
	Name: "GroupModuleNormKillsDifferences",
	Key:  "prop_7b7b6742dcfdda46",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). ∀G:group_ops(C). ∀M:module_ops(A, B). ∀act:(C → B → B). ∀s:C.",
		Hypotheses: []string{
			"group_module(R, G, M, act)",
			"finite(G.carrier)",
			"s ∈ G.carrier",
		},
		Conclusion: "image(λx:B. act(s, x) + -x, M.carrier) ⊆ " +
			"group_kernel(M.zero, M.carrier, group_module_norm(G, M, act))",
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		G *Expr[GroupOps[C]],
		M *Expr[ModuleOps[A, B]],
		act *Arrow2[C, B, B],
		acted, finite Fact,
		s *Expr[C],
		sIn Fact,
	) {
		action := group_module.GroupModuleAction.Read(acted)
		norm := a.TermAs[Fun[B, B]]("group_module_norm(G, M, act)")
		linear := a.Have(
			"the norm is linear",
			"module_homomorphism(R, M, M, group_module_norm(G, M, act))",
			By(acted, finite, group_module.GroupModuleNormLinear))
		kills := a.Have(
			"N(s·m − m) = 0 for every m in M",
			Statement{
				Binders:    "∀m:B.",
				Hypotheses: []string{"m ∈ M.carrier"},
				Conclusion: "act(s, m) + -m ∈ group_kernel(M.zero, M.carrier, group_module_norm(G, M, act))",
			},
			Derive(func(b *Argument) {
				m := b.FixAs[B]("m")
				mIn := b.Assume()
				moved := b.Have(
					"s·m lies in M",
					"act(s, m) ∈ M.carrier",
					By(mIn, sIn, action, group_action.ActIn))
				reindexed := b.Have(
					"the terms g·(s·m) of N(s·m) are the (g s)·m",
					"module_sum(M.add, M.zero, G.carrier, λg:C. act(g, act(s, m))) = "+
						"module_sum(M.add, M.zero, G.carrier, λg:C. act(g * s, m))",
					By(
						b.Have(
							"each g·(s·m) is (g s)·m",
							"∀g:C. g ∈ G.carrier ⇒ act(g, act(s, m)) = act(g * s, m)",
							By(mIn, sIn, action, group_action.ActMul)),
						finite_sum.ModuleSumCongruence))
				invariant := b.Have(
					"so N(s·m) = N(m), the sum of the g·m reindexed by right translation by s",
					"group_module_norm(G, M, act, act(s, m)) = group_module_norm(G, M, act, m)",
					Simp(Fwd(group_module.GroupModuleNormDef)),
					By(
						reindexed,
						finite,
						sIn,
						group_action.ActingGroup.Read(action),
						b.Have(
							"the g·m lie in M",
							"∀g:C. g ∈ G.carrier ⇒ act(g, m) ∈ M.carrier",
							By(mIn, action, group_action.ActIn)),
						finite_sum.ModuleSumRightTranslation.Read(
							module.AddMonoidOn.Read(group_module.GroupModuleModule.Read(acted))).At(
							G, s, b.TermAs[Fun[C, B]]("λg:C. act(g, m)"))))
				b.Show(
					"N(s·m − m) = N(s·m) − N(m) = 0",
					By(
						group_homomorphism.InKernel,
						module_homomorphism.HomSub.At(R, M, M, norm, act.Apply(s, m), m),
						module_homomorphism.HomSubEqualImages.At(R, M, M, norm, act.Apply(s, m), m),
						linear,
						mIn,
						moved,
						invariant))
			}))
		a.Show(
			"so (s − 1)M lies in the kernel of N",
			BySets(kills))
	}),
})}

// cyclicDegreeOne — for a finite group G generated by s, H¹(M) is
// ker N / (s − 1)M and H¹(K) is M^G / N M, K the kernel of the
// augmentation. F has no first cohomology, so GroupFirstCohomologyCokernel gives
// H¹(M) ≅ K^G / D(F^G) and H¹(K) ≅ M^G / ε(F^G); the invariants F^G are
// the constants, on which ε is the norm and D is m ↦ s·m − m, and the
// constants of K are those of ker N.
var cyclicDegreeOne = cyclicDegreeOneThm{family.Add(registry.ProofEntry{
	Name: "cyclicDegreeOne",
	Key:  "prop_65c4c260ed8af9d",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). ∀G:group_ops(C). ∀M:module_ops(A, B). ∀act:(C → B → B). ∀s:C.",
		Hypotheses: []string{
			"group_module(R, G, M, act)",
			"finite(G.carrier)",
			"s ∈ G.carrier",
			"G.carrier = cyclic_subgroup(G, s)",
		},
		Conclusion: "module_isomorphic(R, «odd», group_cohomology(R, G, M, act, 1)) ∧ " +
			"module_isomorphic(R, «even», group_cohomology(R, G, «kernel», coinduced_action(G, M), 1))",
		Abbrev: Abbrev{
			{Name: "kernel", Text: "restrict_module(function_module(M, G.carrier), " +
				"    group_kernel(M.zero, function_module(M, G.carrier).carrier, «augmentation»))"},
			{Name: "embed", Text: "λm:B. λx:C. COND(x ∈ G.carrier, act(x, m), M.zero)"},
			{Name: "constant", Text: "λm:B. λx:C. COND(x ∈ G.carrier, m, M.zero)"},
			{Name: "invariants", Text: "group_invariants(G, " +
				"    function_module(M, G.carrier).carrier, " +
				"    coinduced_action(G, M))"},
			{Name: "kernelInvariants", Text: "group_invariants(G, «kernel».carrier, coinduced_action(G, M))"},
			{Name: "differences", Text: "image(λx:B. act(s, x) + -x, M.carrier)"},
			{Name: "odd", Text: "quotient_module(restrict_module(M, «normKernel»), «differences»)"},
			{Name: "even", Text: "quotient_module(restrict_module(M, group_invariants(G, M.carrier, act)), " +
				"    image(group_module_norm(G, M, act), M.carrier))"},
			{Name: "coinducedCochains", Text: "group_cochain_complex(R, " +
				"    G, " +
				"    function_module(M, G.carrier), " +
				"    coinduced_action(G, M))"},
		},
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		G *Expr[GroupOps[C]],
		M *Expr[ModuleOps[A, B]],
		act *Arrow2[C, B, B],
		acted, finite Fact,
		s *Expr[C],
		sIn, generates Fact,
	) {
		action := group_module.GroupModuleAction.Read(acted)
		grp := group_action.ActingGroup.Read(action)
		coefficients := group_module.GroupModuleModule.Read(acted)
		carrier := a.TermAs[Set[B]]("M.carrier")
		space := a.TermAs[ModuleOps[A, Fun[C, B]]]("function_module(M, G.carrier)")
		rightAction := a.TermAs[Fun3[C, Fun[C, B], C, B]]("coinduced_action(G, M)")
		constant := a.TermAs[Fun2[B, C, B]]("«constant»")
		augmentationMap := a.TermAs[Fun[Fun[C, B], B]]("«augmentation»")
		coinduced := a.Conjuncts(
			GroupPremises(grp, coefficients, At(group_cohomology.CoinducedAcyclic, R, G, M)),
			"G acts on the coinduced module F",
			"F has no cohomology in positive degrees")
		acyclicOne := a.Have(
			"F has no first cohomology",
			"cocycles(«coinducedCochains», 1) = coboundaries(«coinducedCochains», 1)",
			By(coinduced[1]))
		augmentationSequence := a.Conjuncts(
			GroupPremises(acted, finite, At(group_cohomology.CoinducedAugmentationSequence, R, G, M, act)),
			"K is a module of G",
			"0 → K → F → M → 0 gives a short exact sequence of cochain complexes")
		constants := a.Conjuncts(
			GroupPremises(acted, At(group_cohomology.CoinducedInvariantConstants, R, G, M, act)),
			"the invariants of F are the constants",
			"taking constants is linear",
			"and one-to-one")
		normOnConstants := a.Have(
			"on a constant m the augmentation is the norm N(m)",
			"∀m:B. m ∈ M.carrier ⇒ «augmentation»(«constant»(m)) = group_module_norm(G, M, act, m)",
			By(acted, finite, group_cohomology.CoinducedAugmentationConstant))
		evenImage := a.Have(
			"so ε(F^G) is N(M)",
			"image(«augmentation», «invariants») = image(group_module_norm(G, M, act), M.carrier)",
			By(
				constants[0],
				normOnConstants,
				functions.ComposeApply.At(augmentationMap, constant),
				set_image.ImageCompose.At(augmentationMap, constant, carrier),
				set_image.ImageCongruence.At(a.TermAs[Fun[B, B]]("«augmentation» ∘ «constant»"),
					a.TermAs[Fun[B, B]]("group_module_norm(G, M, act)"), carrier)))
		even := a.Have(
			"H¹(K) is M^G / ε(F^G) = M^G / N M",
			"module_isomorphic(R, «even», group_cohomology(R, G, «kernel», coinduced_action(G, M), 1))",
			By(
				evenImage,
				acted,
				coinduced[0],
				augmentationSequence[1],
				acyclicOne,
				At(
					group_cohomology.GroupFirstCohomologyCokernel,
					R,
					G,
					a.TermAs[ModuleOps[A, Fun[C, B]]]("«kernel»"),
					rightAction,
					space,
					rightAction,
					M,
					act,
					a.TermAs[Fun2[Fun[C, B], C, B]]("λx:(C → B). x"),
					a.TermAs[Fun[Fun[C, B], B]]("«augmentation»"))))
		additive := module.AddGroupOn.Read(coefficients)
		normKernel := a.TermAs[Set[B]]("«normKernel»")
		zero := a.TermAs[B]("M.zero")
		norm := a.TermAs[Fun[B, B]]("group_module_norm(G, M, act)")
		differences := a.TermAs[Set[B]]("«differences»")
		differenceMap := a.TermAs[Fun[Fun[C, B], Fun[C, B]]]("«difference»")
		kernelModule := a.TermAs[ModuleOps[A, Fun[C, B]]]("«kernel»")
		invariantKernel := a.TermAs[ModuleOps[A, Fun[C, B]]](
			"restrict_module(«kernel», «kernelInvariants»)")
		cokernel := a.TermAs[ModuleOps[A, Set[Fun[C, B]]]](
			"quotient_module(restrict_module(«kernel», «kernelInvariants»), image(«difference», «invariants»))")
		oddCokernel := a.Have(
			"H¹(M) is K^G / D(F^G), from 0 → M → F → K → 0",
			"module_isomorphic(R, "+
				"    quotient_module(restrict_module(«kernel», «kernelInvariants»), "+
				"        image(«difference», «invariants»)), "+
				"    group_cohomology(R, G, M, act, 1))",
			By(
				coinduced[0],
				augmentationSequence[0],
				acyclicOne,
				GroupPremises(acted, finite, sIn, generates, At(cyclicEmbeddingSequence, R, G, M, act, s)),
				At(
					group_cohomology.GroupFirstCohomologyCokernel,
					R,
					G,
					M,
					act,
					space,
					rightAction,
					kernelModule,
					rightAction,
					a.TermAs[Fun2[B, C, B]]("«embed»"),
					differenceMap)))
		onConstants := a.Have(
			"on a constant m, D is the constant s·m − m",
			"∀m:B. m ∈ M.carrier ⇒ «difference»(«constant»(m)) = «constant»(act(s, m) + -m)",
			Derive(func(b *Argument) {
				b.FixAs[B]("m")
				b.Assume()
				b.Do(Funext())
				b.FixAs[C]("y")
				b.Do(Simp(
					Fwd(function_module.FunctionModuleDef),
					Fwd(function_module.FunAddDef),
					Fwd(function_module.FunNegDef),
					Fwd(group_module.CoinducedActionDef)))
				b.Cases(b.Term("y ∈ G.carrier"))
				b.When(
					"at y in G, y s lies in G too",
					func(c *Argument, yIn Fact) { c.Do(By(yIn, sIn, group.MulIn.Read(grp))) })
				b.Otherwise(
					"off G both sides are zero",
					func(c *Argument, yOut Fact) {
						c.Do(By(
							yOut,
							At(group.RightInverseOn.Read(additive), c.TermAs[B]("M.zero")),
							group.OneIn.Read(additive)))
					})
			}))
		linearNorm := a.Have(
			"the norm is linear",
			"module_homomorphism(R, M, M, group_module_norm(G, M, act))",
			By(acted, finite, group_module.GroupModuleNormLinear))
		kernelInvariants := a.Have(
			"the invariants of K are the constants of norm zero, ε being the norm on constants",
			"«kernelInvariants» = image(«constant», «normKernel»)",
			Derive(func(b *Argument) {
				b.Do(Simp(Fwd(set_basic.Extension)))
				b.FixAs[Fun[C, B]]("p")
				b.Do(Simp(Fwd(set_basic.InImage)))
				b.Iff()
				b.Forward(
					"an invariant of K is a constant of norm zero",
					func(c *Argument, pIn Fact) {
						parts := c.Have(
							"p is an invariant function of augmentation zero",
							"p ∈ «invariants» ∧ «augmentation»(p) = M.zero",
							Simp(Fwd(group_module.GroupInvariantsDef)),
							By(c.Simplified(
								pIn,
								Fwd(group_module.GroupInvariantsDef),
								Fwd(module_record.RestrictModuleFields),
								Fwd(group_homomorphism.GroupKernelDef))))
						m, made := c.ObtainAs[B](
							"so p is a constant m",
							"∃m:B. m ∈ M.carrier ∧ p = «constant»(m)",
							By(parts, constants[0], set_basic.InImage))
						c.Show(
							"whose norm is ε(p) = 0",
							By(made, parts, normOnConstants.At(m), At(group_homomorphism.InKernel, zero, carrier, norm, m)))
					})
				b.Backward(
					"a constant of norm zero is an invariant of K",
					func(c *Argument, isConstant Fact) {
						m, made := c.UnpackAs[B](isConstant, "m")
						inKernel := c.Have(
							"m lies in M and has norm zero",
							"m ∈ M.carrier ∧ group_module_norm(G, M, act, m) = M.zero",
							By(made, At(group_homomorphism.InKernel, zero, carrier, norm, m)))
						invariant := c.Have(
							"the constant m is an invariant function, of augmentation N(m) = 0",
							"«constant»(m) ∈ «invariants» ∧ «augmentation»(«constant»(m)) = M.zero",
							By(inKernel, normOnConstants.At(m), constants[0], At(set_image.FunInImage, constant, carrier, m)))
						c.Show(
							"so it lies in K and is invariant",
							Simp(
								Fwd(group_module.GroupInvariantsDef),
								Fwd(module_record.RestrictModuleFields),
								Fwd(group_homomorphism.GroupKernelDef)),
							By(made, c.Simplified(invariant, Fwd(group_module.GroupInvariantsDef))))
					})
			}))
		restricted := a.Have(
			"on the kernel of the norm, which lies in M, the constants are linear and one-to-one",
			"module_homomorphism(R, "+
				"    restrict_module(M, «normKernel»), "+
				"    function_module(M, G.carrier), "+
				"    «constant») ∧ "+
				"injective_on(«normKernel», «constant»)",
			By(
				constants[1],
				constants[2],
				module_homomorphism.KernelSubmodule.Read(linearNorm),
				a.Have(
					"the kernel of the norm lies in M",
					"«normKernel» ⊆ M.carrier",
					BySets(group_homomorphism.GroupKernelDef)),
				At(module_homomorphism.HomRestrictSource, R, M, space, constant, normKernel),
				At(functions.InjectiveOnSubset, constant, normKernel, carrier)))
		restrictIso := a.Have(
			"so they map the kernel of the norm isomorphically onto the constants of norm zero, which are K^G",
			"module_isomorphism(R, "+
				"    restrict_module(M, «normKernel»), "+
				"    restrict_module(«kernel», «kernelInvariants»), "+
				"    «constant»)",
			By(
				restricted,
				kernelInvariants,
				module_record.RestrictModuleFields,
				At(module_record.RestrictModuleTwice, space,
					a.TermAs[Set[Fun[C, B]]](
						"group_kernel(M.zero, function_module(M, G.carrier).carrier, «augmentation»)"),
					a.TermAs[Set[Fun[C, B]]]("«kernelInvariants»")),
				At(module_homomorphism.IsomorphismOntoImage, R,
					a.TermAs[ModuleOps[A, B]]("restrict_module(M, «normKernel»)"), space, constant)))
		differenceLinear := a.Have(
			"m ↦ s·m − m is linear, s acting linearly",
			"module_homomorphism(R, M, M, λx:B. act(s, x) + -x)",
			By(
				coefficients,
				sIn,
				At(group_module.GroupModuleLinear.Read(acted), s),
				At(module_homomorphism.HomIdentity, R, M),
				At(
					module_homomorphism.HomDiff,
					R,
					M,
					M,
					a.TermAs[Fun[B, B]]("act(s)"),
					a.TermAs[Fun[B, B]]("identity_map")),
				functions.IdentityApply))
		differenceSub := a.Have(
			"so (s − 1)M, the image of a linear map, is a submodule of the kernel of the norm",
			"submodule(R, restrict_module(M, «normKernel»), «differences»)",
			By(
				module_homomorphism.ImageSubmodule.Read(differenceLinear),
				GroupPremises(acted, finite, sIn, At(GroupModuleNormKillsDifferences, R, G, M, act, s)),
				At(submodule.SubmoduleRestrict, R, M, normKernel, differences)))
		pointwise := a.Have(
			"on M, D after the constants is the constants after s − 1",
			"∀m:B. m ∈ M.carrier ⇒ («difference» ∘ «constant»)(m) = («constant» ∘ (λx:B. act(s, x) + -x))(m)",
			By(
				onConstants,
				At(functions.ComposeApply, differenceMap, constant),
				At(functions.ComposeApply, constant, a.TermAs[Fun[B, B]]("λx:B. act(s, x) + -x"))))
		imagesAgree := a.Have(
			"so D(F^G) is the constants on (s − 1)M",
			"image(«difference», «invariants») = image(«constant», «differences»)",
			By(
				constants[0],
				At(set_image.ImageCompose, differenceMap, constant, carrier),
				At(set_image.ImageCompose, constant, a.TermAs[Fun[B, B]]("λx:B. act(s, x) + -x"), carrier),
				GroupPremises(pointwise, At(
					set_image.ImageCongruence,
					a.TermAs[Fun[B, Fun[C, B]]]("«difference» ∘ «constant»"),
					a.TermAs[Fun[B, Fun[C, B]]]("«constant» ∘ (λx:B. act(s, x) + -x)"),
					carrier))))
		oddQuotient := a.Have(
			"so ker N / (s − 1)M ≅ K^G / D(F^G)",
			"module_isomorphic(R, "+
				"    «odd», "+
				"    quotient_module(restrict_module(«kernel», «kernelInvariants»), "+
				"        image(«difference», «invariants»)))",
			By(
				restrictIso,
				differenceSub,
				imagesAgree,
				At(
					module_homomorphism.QuotientIsomorphism,
					R,
					a.TermAs[ModuleOps[A, B]]("restrict_module(M, «normKernel»)"),
					invariantKernel,
					constant,
					differences),
				At(
					module_homomorphism.IsomorphicOfIsomorphism,
					R,
					a.TermAs[ModuleOps[A, Set[B]]]("«odd»"),
					cokernel,
					a.TermAs[Fun[Set[B], Set[Fun[C, B]]]]("λx:set(B). image(«constant», x)"))))
		a.Show(
			"H¹(M) ≅ ker N / (s − 1)M and H¹(K) ≅ M^G / N M",
			By(
				even,
				oddQuotient,
				oddCokernel,
				At(module_homomorphism.IsomorphicTrans, R, a.TermAs[ModuleOps[A, Set[B]]]("«odd»"), cokernel,
					a.TermAs[ModuleOps[A, Set[Fun[Fun[Nat, C], B]]]]("group_cohomology(R, G, M, act, 1)"))))
	}),
})}

// CyclicGroupCohomology — for a finite group G generated by s, the odd
// cohomology is ker N / (s − 1)M and the even cohomology in positive degree
// is M^G / N M: by cyclicDegreeOne these compute H¹(M) and H¹(K), which the
// shift at degree one carries to H²(M), and the cohomology repeats with
// period two.
var CyclicGroupCohomology = cyclicGroupCohomologyThm{family.Add(registry.ProofEntry{
	Name: "CyclicGroupCohomology",
	Key:  "prop_34af5e6233dd1d24",
	Reading: "The two degrees 2i + 1 and 2i + 2 run over all positive degrees as i " +
		"runs over the naturals. For the trivial group both quotients are zero. The " +
		"isomorphisms are asserted to exist; they are the periodicity maps, not named here.",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). ∀G:group_ops(C). ∀M:module_ops(A, B). ∀act:(C → B → B). ∀s:C. ∀i:num.",
		Hypotheses: []string{
			"group_module(R, G, M, act)",
			"finite(G.carrier)",
			"s ∈ G.carrier",
			"G.carrier = cyclic_subgroup(G, s)",
		},
		Conclusion: "module_isomorphic(R, «odd», group_cohomology(R, G, M, act, 2 * i + 1)) ∧ " +
			"module_isomorphic(R, «even», group_cohomology(R, G, M, act, 2 * i + 2))",
		Abbrev: Abbrev{
			{Name: "odd", Text: "quotient_module(restrict_module(M, «normKernel»), " +
				"    image(λx:B. act(s, x) + -x, M.carrier))"},
			{Name: "even", Text: "quotient_module(restrict_module(M, group_invariants(G, M.carrier, act)), " +
				"    image(group_module_norm(G, M, act), M.carrier))"},
			{Name: "kernel", Text: "restrict_module(function_module(M, G.carrier), " +
				"    group_kernel(M.zero, " +
				"        function_module(M, G.carrier).carrier, " +
				"        λp:(C → B). module_sum(M.add, M.zero, G.carrier, λx:C. act(G.inv(x), p(x)))))"},
		},
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		G *Expr[GroupOps[C]],
		M *Expr[ModuleOps[A, B]],
		act *Arrow2[C, B, B],
		acted, finite Fact,
		s *Expr[C],
		sIn, generates Fact,
		i *Expr[Nat],
	) {
		odd := a.TermAs[ModuleOps[A, Set[B]]]("«odd»")
		even := a.TermAs[ModuleOps[A, Set[B]]]("«even»")
		degreeOne := a.Conjuncts(
			GroupPremises(acted, finite, sIn, generates, At(cyclicDegreeOne, R, G, M, act, s)),
			"H¹(M) is ker N / (s − 1)M",
			"H¹(K) is M^G / N M")
		shift := a.Have(
			"the shift at degree one carries H¹(K) to H²(M)",
			"module_isomorphic(R, "+
				"    group_cohomology(R, G, «kernel», coinduced_action(G, M), 1), "+
				"    group_cohomology(R, G, M, act, 2))",
			By(acted, finite, sIn, generates, At(cyclicDimensionShift, R, G, M, act, s, a.TermAs[Nat]("1"))))
		a.Induct(i)
		a.Base(
			"in degrees one and two the quotients are H¹(M) and H¹(K) ≅ H²(M)",
			By(
				degreeOne[0],
				degreeOne[1],
				shift,
				At(module_homomorphism.IsomorphicTrans, R, even,
					a.TermAs[ModuleOps[A, Set[Fun2[Fun[Nat, C], C, B]]]](
						"group_cohomology(R, G, «kernel», coinduced_action(G, M), 1)"),
					a.TermAs[ModuleOps[A, Set[Fun[Fun[Nat, C], B]]]]("group_cohomology(R, G, M, act, 2)"))))
		a.Step(
			"two degrees up, the cohomology repeats",
			func(b *Argument, ih Fact) {
				periodic := b.Have(
					"Hⁿ(M) ≅ Hⁿ⁺²(M) at n = 2i + 1 and at n = 2i + 2",
					"module_isomorphic(R, "+
						"    group_cohomology(R, G, M, act, 2 * i + 1), "+
						"    group_cohomology(R, G, M, act, 2 * i + 1 + 2)) ∧ "+
						"module_isomorphic(R, "+
						"    group_cohomology(R, G, M, act, 2 * i + 2), "+
						"    group_cohomology(R, G, M, act, 2 * i + 2 + 2))",
					By(
						acted,
						finite,
						sIn,
						generates,
						b.Have(
							"both degrees are positive",
							"0 < 2 * i + 1 ∧ 0 < 2 * i + 2",
							ByArith()),
						At(CyclicPeriodicity, R, G, M, act, s, b.TermAs[Nat]("2 * i + 1")),
						At(CyclicPeriodicity, R, G, M, act, s, b.TermAs[Nat]("2 * i + 2"))))
				b.Show(
					"so the quotients compute degrees 2i + 3 and 2i + 4",
					By(
						ih,
						periodic,
						b.Have(
							"which are 2(i + 1) + 1 and 2(i + 1) + 2",
							"2 * suc(i) + 1 = 2 * i + 1 + 2 ∧ 2 * suc(i) + 2 = 2 * i + 2 + 2",
							ByArith()),
						At(module_homomorphism.IsomorphicTrans, R, odd,
							b.TermAs[ModuleOps[A, Set[Fun[Fun[Nat, C], B]]]]("group_cohomology(R, G, M, act, 2 * i + 1)"),
							b.TermAs[ModuleOps[A, Set[Fun[Fun[Nat, C], B]]]]("group_cohomology(R, G, M, act, 2 * i + 1 + 2)")),
						At(module_homomorphism.IsomorphicTrans, R, even,
							b.TermAs[ModuleOps[A, Set[Fun[Fun[Nat, C], B]]]]("group_cohomology(R, G, M, act, 2 * i + 2)"),
							b.TermAs[ModuleOps[A, Set[Fun[Fun[Nat, C], B]]]]("group_cohomology(R, G, M, act, 2 * i + 2 + 2)"))))
			})
	}),
})}

// cyclicCohomologyTrivial — For a finite cyclic group, vanishing in
// degrees one and two gives vanishing in every positive degree.
var cyclicCohomologyTrivial = cyclicCohomologyTrivialThm{family.Add(registry.ProofEntry{
	Name: "cyclicCohomologyTrivial",
	Key:  "prop_d61897a8dd3f9a71",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). ∀G:group_ops(C). ∀M:module_ops(A, B). ∀act:(C → B → B). ∀s:C. ∀n:num.",
		Hypotheses: []string{
			"group_module(R, G, M, act)",
			"finite(G.carrier)",
			"s ∈ G.carrier",
			"G.carrier = cyclic_subgroup(G, s)",
			"cocycles(«cochains», 1) = coboundaries(«cochains», 1)",
			"cocycles(«cochains», 2) = coboundaries(«cochains», 2)",
			"0 < n",
		},
		Conclusion: "cocycles(«cochains», n) = coboundaries(«cochains», n)",
		Abbrev: Abbrev{
			{Name: "cochains", Text: "group_cochain_complex(R, G, M, act)"},
			{Name: "cohomologyAt", Text: "λk:num. group_cohomology(R, G, M, act, k)"},
			{Name: "oddQuotient", Text: "quotient_module(restrict_module(M, «normKernel»), " +
				"    image(λx:B. M.add(act(s, x), M.neg(x)), M.carrier))"},
			{Name: "evenQuotient", Text: "quotient_module( " +
				"    restrict_module(M, group_invariants(G, M.carrier, act)), " +
				"    image(group_module_norm(G, M, act), M.carrier))"},
		},
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		G *Expr[GroupOps[C]],
		M *Expr[ModuleOps[A, B]],
		act *Arrow2[C, B, B],
		s *Expr[C],
		n *Expr[Nat],
		given Fact,
	) {
		one := a.TermAs[Nat]("1")
		two := a.TermAs[Nat]("2")
		zero := a.TermAs[Nat]("0")
		Q := a.TermAs[chain_complex.ComplexOps[A, Fun[Fun[Nat, C], B]]]("«cochains»")
		complex := a.Have(
			"group cochains form a complex",
			"cochain_complex(R, «cochains»)",
			By(given, group_cohomology.GroupCochainComplex.At(R, G, M, act)))
		base := a.Have(
			"cyclic periodicity identifies the first two groups",
			"module_isomorphic(R, «oddQuotient», «cohomologyAt»(1)) ∧ "+
				"module_isomorphic(R, «evenQuotient», «cohomologyAt»(2))",
			ByArith(given, CyclicGroupCohomology.At(R, G, M, act, s, zero)))
		odd := a.TermAs[ModuleOps[A, Set[B]]]("«oddQuotient»")
		even := a.TermAs[ModuleOps[A, Set[B]]]("«evenQuotient»")
		first := a.TermAs[ModuleOps[A, Set[Fun[Fun[Nat, C], B]]]]("«cohomologyAt»(1)")
		second := a.TermAs[ModuleOps[A, Set[Fun[Fun[Nat, C], B]]]]("«cohomologyAt»(2)")
		firstVanishes := a.Have(
			"the first cohomology module is zero",
			"«cohomologyAt»(1).carrier = {«cohomologyAt»(1).zero}",
			Simp(Fwd(group_cohomology.GroupCohomologyDef)),
			By(
				given,
				complex,
				a.Unfolded(
					GroupPremises(complex, At(cochain_complex.CohomologyTrivialIffExact, R, Q, one)),
					cochain_complex.CochainExactAtDef),
				At(cochain_complex.CohomologyClassCarrier, Q, one)))
		secondVanishes := a.Have(
			"the second cohomology module is zero",
			"«cohomologyAt»(2).carrier = {«cohomologyAt»(2).zero}",
			Simp(Fwd(group_cohomology.GroupCohomologyDef)),
			By(
				given,
				complex,
				a.Unfolded(
					GroupPremises(complex, At(cochain_complex.CohomologyTrivialIffExact, R, Q, two)),
					cochain_complex.CochainExactAtDef),
				At(cochain_complex.CohomologyClassCarrier, Q, two)))
		oddSingleton := a.Have(
			"the odd periodic quotient is zero",
			"«oddQuotient».carrier = {«oddQuotient».zero}",
			By(base, firstVanishes, At(module_homomorphism.IsomorphicSingletonCarrier, R, odd, first)))
		evenSingleton := a.Have(
			"the even periodic quotient is zero",
			"«evenQuotient».carrier = {«evenQuotient».zero}",
			By(base, secondVanishes, At(module_homomorphism.IsomorphicSingletonCarrier, R, even, second)))
		singleton := a.Have(
			"cohomology in degree n is zero by its parity",
			"«cohomologyAt»(n).carrier = {«cohomologyAt»(n).zero}",
			Derive(func(b *Argument) {
				b.Cases(b.Term("nat_even n"))
				b.When(
					"an even positive degree is two more than a double",
					func(c *Argument, evenDegree Fact) {
						k, doubled := c.ObtainAs[Nat](
							"an even degree is twice a natural number",
							"∃k:num. n = 2 * k",
							By(evenDegree, nat_parity.EvenIffDouble.At(n)))
						nonzero := c.Have(
							"the half is positive",
							"k ≠ 0",
							ByArith(given, doubled))
						_, half := c.ObtainAs[Nat](
							"take the predecessor j of the positive half",
							"∃j:num. k = j + 1",
							By(nonzero, nat_arith.NonzeroIsSucc.At(k)))
						j := c.TermAs[Nat]("j")
						degree := c.Have(
							"n is two more than twice its predecessor",
							"n = 2 * j + 2",
							ByArith(doubled, half))
						period := c.Have(
							"the same even quotient computes degree n",
							"module_isomorphic(R, «evenQuotient», «cohomologyAt»(n))",
							Simp(Fwd(degree)),
							By(given, CyclicGroupCohomology.At(R, G, M, act, s, j)))
						cohomology := c.TermAs[ModuleOps[A, Set[Fun[Fun[Nat, C], B]]]]("«cohomologyAt»(n)")
						c.Show(
							"the even quotient has only zero",
							By(period, evenSingleton, At(module_homomorphism.IsomorphicSingletonCarrier, R, even, cohomology)))
					})
				b.Otherwise(
					"an odd degree is one more than a double",
					func(c *Argument, notEven Fact) {
						oddDegree := c.Have(
							"the degree is odd",
							"nat_odd n",
							By(notEven, nat_parity.EvenOrOdd.At(n)))
						j, doubled := c.ObtainAs[Nat](
							"choose the half of the preceding degree",
							"∃j:num. n = suc(2 * j)",
							By(oddDegree, nat_parity.OddIffSucDouble.At(n)))
						degree := c.Have(
							"n is one more than a double",
							"n = 2 * j + 1",
							ByArith(doubled))
						period := c.Have(
							"the same odd quotient computes degree n",
							"module_isomorphic(R, «oddQuotient», «cohomologyAt»(n))",
							Simp(Fwd(degree)),
							By(given, CyclicGroupCohomology.At(R, G, M, act, s, j)))
						cohomology := c.TermAs[ModuleOps[A, Set[Fun[Fun[Nat, C], B]]]]("«cohomologyAt»(n)")
						c.Show(
							"the odd quotient has only zero",
							By(period, oddSingleton, At(module_homomorphism.IsomorphicSingletonCarrier, R, odd, cohomology)))
					})
			}))
		classes := a.Simplified(singleton, Fwd(group_cohomology.GroupCohomologyDef))
		a.Show(
			"every cocycle is a coboundary",
			By(
				complex,
				classes,
				a.Unfolded(
					GroupPremises(complex, At(cochain_complex.CohomologyTrivialIffExact, R, Q, n)),
					cochain_complex.CochainExactAtDef),
				At(cochain_complex.CohomologyClassCarrier, Q, n)))
	}),
})}

// CyclicSecondVanishing — a finite cyclic group whose norm on a module has
// the invariants as its image has no second cohomology: by periodicity it is
// the quotient of the invariants by the norms.
var CyclicSecondVanishing = cyclicSecondVanishingThm{family.Add(registry.ProofEntry{
	Name: "CyclicSecondVanishing",
	Key:  "prop_566251e5e8afda89",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). ∀G:group_ops(C). ∀U:module_ops(A,B). ∀act:(C → B → B). ∀s:C.",
		Hypotheses: []string{
			"group_module(R,G,U,act)", "finite(G.carrier)", "s ∈ G.carrier", "G.carrier = cyclic_subgroup(G,s)",
			"«N» = group_invariants(G,U.carrier,act)",
		},
		Conclusion: "cocycles(«C»,2) = coboundaries(«C»,2)",
		Abbrev: Abbrev{
			{Name: "N", Text: "image(group_module_norm(G,U,act),U.carrier)"},
			{Name: "C", Text: "group_cochain_complex(R,G,U,act)"},
			{Name: "Q", Text: "quotient_module(restrict_module(U,group_invariants(G,U.carrier,act)),«N»)"},
			{Name: "H2", Text: "group_cohomology(R,G,U,act,2)"},
		},
	}, func(a *Argument, R *Expr[RingOps[A]], G *Expr[group.GroupOps[C]], U *Expr[ModuleOps[A, B]],
		act *Expr[Fun2[C, B, B]], s *Expr[C], given Fact) {
		Cochains := a.TermAs[chain_complex.ComplexOps[A, Fun[Fun[Nat, C], B]]]("«C»")
		I := a.TermAs[Set[B]]("group_invariants(G,U.carrier,act)")
		N := a.TermAs[Set[B]]("«N»")
		Q := a.TermAs[ModuleOps[A, Set[B]]]("«Q»")
		H2 := a.TermAs[ModuleOps[A, Set[Fun[Fun[Nat, C], B]]]]("«H2»")
		two := a.TermAs[Nat]("2")
		zero := a.TermAs[Nat]("0")
		complex := a.Have(
			"the group cochains form a complex",
			"cochain_complex(R,«C»)",
			By(given, group_cohomology.GroupCochainComplex.At(R, G, U, act)))
		even := a.Have(
			"degree two is the first positive even degree",
			"2 * 0 + 2 = 2",
			ByArith())
		periodicity := a.Have(
			"periodicity identifies second cohomology with the norm quotient",
			"module_isomorphic(R,«Q»,«H2»)",
			By(given, even, CyclicGroupCohomology.At(R, G, U, act, s, zero)))
		action := a.Have(
			"G acts on the carrier of U",
			"group_action(G, U.carrier, act)",
			By(given, group_module.GroupModuleDef.At(R, G, U, act)))
		groupOn := a.Have(
			"G is a group",
			"group_on(G)",
			By(action, group_action.ActingGroup.At(G, a.TermAs[Set[B]]("U.carrier"), act)))
		whole := a.Have(
			"G is a normal subgroup of itself",
			"normal_subgroup(G, G.carrier)",
			Simp(Fwd(group.NormalSubgroupDef)),
			By(group.CarrierSubgroupOn.Read(groupOn), group.MulIn.Read(groupOn), group.InvIn.Read(groupOn)))
		vacuous := a.Have(
			"no degree lies strictly between 0 and 1",
			Statement{
				Binders: "∀i:num.",
				Hypotheses: []string{
					"0 < i",
					"i < 1",
				},
				Conclusion: "cocycles(group_cochain_complex(R, restrict_group(G, G.carrier), U, act), i) = " +
					"coboundaries(group_cochain_complex(R, restrict_group(G, G.carrier), U, act), i)",
			},
			Derive(func(b *Argument) {
				b.FixAs[Nat]("i")
				between := b.Assume()
				b.Show(
					"0 < i < 1 is impossible",
					ByArith(between))
			}))
		quotientModule := a.Conjuncts(
			GroupPremises(
				given,
				whole,
				vacuous,
				inflation_restriction.InflationRestrictionQuotient.At(
					R, G, U, act, a.TermAs[Set[C]]("G.carrier"), a.TermAs[Nat]("1"))),
			"the quotient of G by itself acts on the invariants",
			"inflation is one-to-one in degree one",
			"inflation and restriction are exact in degree one")[0]
		sameInvariants := a.Have(
			"the invariants of G as a subgroup of itself are the invariants of G",
			"group_invariants(restrict_group(G, G.carrier), U.carrier, act) = "+
				"group_invariants(G, U.carrier, act)",
			Simp(Fwd(group_module.GroupInvariantsDef), Fwd(group.RestrictGroupDef), Fwd(group.GroupCarrierDef)),
			Basic())
		invariants := a.Have(
			"the invariant coefficients form a module",
			"module_on(R,restrict_module(U,group_invariants(G,U.carrier,act)))",
			By(
				quotientModule,
				sameInvariants,
				group_module.GroupModuleDef.At(
					R,
					a.TermAs[group.GroupOps[Set[C]]]("quotient_group(G, G.carrier)"),
					a.TermAs[ModuleOps[A, B]](
						"restrict_module(U, group_invariants(restrict_group(G, G.carrier), U.carrier, act))"),
					a.TermAs[Fun2[Set[C], B, B]]("coset_action(act)"))))
		additive := module.AddGroupOn.Read(invariants)
		restricted := module_record.RestrictModuleDef.At(U, I)
		subgroup := a.Have(
			"the norm image is the whole additive subgroup of the invariants",
			"subgroup(module_additive_group(restrict_module(U,group_invariants(G,U.carrier,act))),«N»)",
			By(given, restricted, group.CarrierSubgroupOn.Read(additive)))
		quotient := a.Have(
			"the norm quotient has just its zero class",
			"«Q».carrier = {«Q».zero}",
			Simp(Fwd(submodule.QuotientModuleDef), Fwd(module_record.RestrictModuleDef)),
			By(given, subgroup, quotient_group.QuotientTrivialIff.Read(additive).At(N)))
		trivial := a.Have(
			"the cohomology module has just its zero class",
			"«H2».carrier = {«H2».zero}",
			By(periodicity, quotient, module_homomorphism.IsomorphicSingletonCarrier.At(R, Q, H2)))
		positive := a.Have(
			"degree two is positive",
			"0 < 2",
			ByArith())
		a.Show(
			"each degree-two cocycle is a coboundary",
			By(
				complex,
				trivial,
				positive,
				group_cohomology.GroupCohomologyDef.At(R, G, U, act, two),
				cochain_complex.CohomologyClassCarrier.At(Cochains, two),
				a.Unfolded(
					GroupPremises(complex, cochain_complex.CohomologyTrivialIffExact.At(R, Cochains, two)),
					cochain_complex.CochainExactAtDef)))
	}),
})}
