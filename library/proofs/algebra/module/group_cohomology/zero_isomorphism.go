package group_cohomology

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group_action"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/chain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/cochain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/cohomology_long_exact"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/function_module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/group_module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/submodule"
	"github.com/euc-ai/xugo/library/proofs/datatypes/datatype_universe"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/registry"
)

// GroupCohomologyZero — Evaluation at the empty tuple identifies the
// 0-cocycles with the invariants.
var GroupCohomologyZero = groupCohomologyZeroThm{family.Add(registry.ProofEntry{
	Name: "GroupCohomologyZero",
	Key:  "prop_7d13a7e87b2e3a05",
	Build: family.Sections(Statement{
		Binders:    "∀R:ring_ops(A). ∀G:group_ops(C). ∀M:module_ops(A, B). ∀act:(C → B → B).",
		Hypotheses: []string{"group_module(R, G, M, act)"},
		Conclusion: "module_isomorphism(R, " +
			"    «cocycleModule», " +
			"    restrict_module(M, group_invariants(G, M.carrier, act)), " +
			"    «evaluation»)",
		Abbrev: Abbrev{
			{Name: "cochains", Text: "group_cochain_complex(R, G, M, act)"},
			{Name: "emptyTuple", Text: "λj:num. G.one"},
			{Name: "evaluation", Text: "λc:((num → C) → B). c(«emptyTuple»)"},
			{Name: "cocycleModule", Text: "restrict_module(complex_module(«cochains», 0), " +
				"    cocycles(«cochains», 0))"},
			{Name: "zeroExtension", Text: "λt:(num → C). COND(t = «emptyTuple», m, M.zero)"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		cochainDegreeModule := ctx.Lemma(
			"∀R:ring_ops(A). ∀G:group_ops(C). ∀M:module_ops(A, B). ∀act:(C → B → B). ∀n:num. "+
				"    complex_module(«cochains», n) = function_module(M, group_tuples(G, n))",
			func(
				a *Argument,
				R *Expr[RingOps[A]],
				G *Expr[GroupOps[C]],
				M *Expr[ModuleOps[A, B]],
				act *Arrow2[C, B, B],
				n *Expr[Nat],
			) {
				a.Show(
					"the common operations are pointwise and the degree's support is the set of its tuples",
					Simp(
						Fwd(chain_complex.ComplexModuleDef),
						Fwd(GroupCochainComplexDef),
						Fwd(chain_complex.ComplexAddDef),
						Fwd(chain_complex.ComplexZeroDef),
						Fwd(chain_complex.ComplexNegDef),
						Fwd(chain_complex.ComplexSmulDef),
						Fwd(chain_complex.ComplexTermsDef),
						Fwd(function_module.FunctionModuleDef)),
					Basic())
			})
		vanishing := ctx.Lemma(Statement{
			Binders: "∀R:ring_ops(A). " +
				"∀G:group_ops(C). " +
				"∀M:module_ops(A, B). " +
				"∀act:(C → B → B). " +
				"∀c:((num → C) → B).",
			Hypotheses: []string{
				"group_module(R, G, M, act)",
				"c(«emptyTuple») ∈ M.carrier",
			},
			Conclusion: "group_coboundary(R, G, M, act, 0, c) = fun_zero⟨D:num → C⟩(M.zero) ⇔ " +
				"(∀g:C. g ∈ G.carrier ⇒ act(g, c(«emptyTuple»)) = c(«emptyTuple»))",
		}, func(
			a *Argument,
			R *Expr[RingOps[A]],
			G *Expr[GroupOps[C]],
			M *Expr[ModuleOps[A, B]],
			act *Arrow2[C, B, B],
			c *Arrow[Fun[Nat, C], B],
			given Fact,
		) {
			parts := a.Conjuncts(
				given,
				"M carries the group action",
				"the value of the empty tuple is in M")
			acted, valueIn := parts[0], parts[1]
			mod := group_module.GroupModuleModule.Read(acted)
			action := group_module.GroupModuleAction.Read(acted)
			additive := module.AddGroupOn.Read(mod)
			value := a.TermAs[B]("c(«emptyTuple»)")
			minusValue := a.TermAs[B]("M.neg(c(«emptyTuple»))")
			rightInverse := At(group.RightInverseOn.Read(additive), value)
			cancel := a.Have(
				"subtracting the empty tuple's value gives zero exactly at that value",
				"∀u:B. u ∈ M.carrier ⇒ (M.add(u, M.neg(c(«emptyTuple»))) = M.zero ⇔ u = c(«emptyTuple»))",
				Derive(func(b *Argument) {
					u := b.FixAs[B]("u")
					uIn := b.Assume()
					b.Show(
						"cancel the common right summand",
						By(
							valueIn,
							uIn,
							At(group.InvIn.Read(additive), value),
							rightInverse,
							At(group.RightCancelOn.Read(additive), minusValue, u, value)))
				}))
			a.Iff()
			a.Forward(
				"read the vanishing coboundary on the one-tuple beginning with g",
				func(b *Argument, zero Fact) {
					g := b.FixAs[C]("g")
					inGroup := b.Assume()
					tuple := b.TermAs[Fun[Nat, C]]("«oneTuple»(g)")
					atTuple := b.Have(
						"the coboundary is zero at the tuple beginning with g",
						"group_coboundary(R, G, M, act, 0, c, «oneTuple»(g)) = M.zero",
						zero.Rw(),
						Simp(Fwd(function_module.FunZeroDef)),
						Basic())
					b.Show(
						"the degree-zero coboundary formula and additive cancellation give the fixed value",
						By(
							atTuple,
							mod,
							valueIn,
							inGroup,
							At(cancel, b.TermAs[B]("act(g, c(«emptyTuple»))")),
							At(GroupTupleOne, G, g),
							datatype_universe.FamilyCons,
							At(GroupCoboundaryZeroAt, R, G, M, act, c, tuple),
							At(group_action.ActIn.Read(action), g, value)))
				})
			a.Backward(
				"a fixed value gives zero coboundary at every sequence",
				func(b *Argument, fixed Fact) {
					b.Do(Funext())
					t := b.FixAs[Fun[Nat, C]]("t")
					b.Do(Simp(Fwd(function_module.FunZeroDef)))
					b.Cases(b.Term("t ∈ group_tuples(G, 1)"))
					b.When(
						"the first element fixes the value, so the two summands cancel",
						func(d *Argument, tuple Fact) {
							d.Show(
								"the tuple starts in the group and its coboundary subtracts the value from itself",
								By(
									mod,
									valueIn,
									tuple,
									At(fixed, d.TermAs[C]("t(0)")),
									At(GroupTupleHeadTail, G, d.TermAs[Nat]("0"), t),
									At(GroupCoboundaryZeroAt, R, G, M, act, c, t),
									rightInverse))
						})
					b.Otherwise(
						"the coboundary is zero outside the one-tuples",
						func(d *Argument, offTuple Fact) {
							d.Show(
								"the off-tuple case of the formula is the zero value",
								Simp(Fwd(GroupCoboundaryDef), Fwd(nat_arith.AddLeftZeroClause)),
								By(offTuple))
						})
				})
		})
		cocycle := ctx.Lemma(Statement{
			Binders: "∀R:ring_ops(A). " +
				"∀G:group_ops(C). " +
				"∀M:module_ops(A, B). " +
				"∀act:(C → B → B). " +
				"∀c:((num → C) → B).",
			Hypotheses: []string{"group_module(R, G, M, act)"},
			Conclusion: "c ∈ cocycles(«cochains», 0) ⇔ " +
				"c ∈ fun_module(M.zero, M.carrier, {«emptyTuple»}) ∧ " +
				"c(«emptyTuple») ∈ group_invariants(G, M.carrier, act)",
		}, func(
			a *Argument,
			R *Expr[RingOps[A]],
			G *Expr[GroupOps[C]],
			M *Expr[ModuleOps[A, B]],
			act *Arrow2[C, B, B],
			c *Arrow[Fun[Nat, C], B],
			acted Fact,
		) {
			a.Show(
				"a 0-cochain is a cocycle exactly when the group fixes its value at the empty tuple",
				Simp(
					Fwd(cochain_complex.CocyclesDef),
					Fwd(GroupCochainComplexDef),
					Fwd(chain_complex.ComplexTermsDef),
					Fwd(chain_complex.ComplexDifferentialDef),
					Fwd(chain_complex.ComplexZeroDef),
					Fwd(GroupTuplesZero),
					Fwd(group_module.GroupInvariantsDef),
					Fwd(function_module.FunModuleDef)),
				BySets(
					acted,
					At(
						ctx.AtTypeVars(vanishing, TypeBinder.BindA[A](), TypeBinder.BindB[B](), TypeBinder.BindC[C]()),
						R,
						G,
						M,
						act,
						c)))
		})
		evaluate := ctx.Lemma(Statement{
			Binders:    "∀R:ring_ops(A). ∀M:module_ops(A, B). ∀S:set(D). ∀z:D.",
			Hypotheses: []string{"module_on(R, M)"},
			Conclusion: "module_homomorphism(R, function_module(M, S), M, λf:(D → B). f(z))",
		}, func(
			a *Argument,
			R *Expr[RingOps[A]],
			M *Expr[ModuleOps[A, B]],
			S *Expr[Set[D]],
			z *Expr[D],
			mod Fact,
		) {
			functionsOn := a.Have(
				"functions with the given support form a module",
				"module_on(R, function_module(M, S))",
				By(At(function_module.FunModuleOn.Read(mod), S)))
			functionsRecord := a.Simplified(
				functionsOn,
				Fwd(function_module.FunctionModuleDef),
				Fwd(function_module.FunModuleDef),
				Fwd(function_module.FunAddDef),
				Fwd(function_module.FunSmulDef))
			a.Show(
				"evaluation preserves the pointwise addition and scaling and takes values in M",
				Simp(
					Fwd(module_homomorphism.ModuleHomomorphismDef.Inst(
						TypeBinder.BindA[A](), TypeBinder.BindB[Fun[D, B]](), TypeBinder.BindC[B]())),
					Fwd(function_module.FunctionModuleDef),
					Fwd(module_record.ModCarrierDef),
					Fwd(module_record.ModAddDef),
					Fwd(module_record.ModSmulDef),
					Fwd(function_module.FunAddDef),
					Fwd(function_module.FunSmulDef),
					Fwd(function_module.FunModuleDef)),
				BySets(mod, functionsRecord))
		})
		return ctx.Theorem(headline, func(
			a *Argument,
			R *Expr[RingOps[A]],
			G *Expr[GroupOps[C]],
			M *Expr[ModuleOps[A, B]],
			act *Arrow2[C, B, B],
			acted Fact,
		) {
			mod := group_module.GroupModuleModule.Read(acted)
			zero := a.TermAs[Nat]("0")
			support := a.TermAs[Set[Fun[Nat, C]]]("group_tuples(G, 0)")
			empty := a.TermAs[Fun[Nat, C]]("«emptyTuple»")
			linear := a.Have(
				"evaluation at the empty tuple is linear on the 0-cochains",
				"module_homomorphism(R, complex_module(«cochains», 0), M, «evaluation»)",
				By(
					Normalized,
					mod,
					At(
						ctx.AtTypeVars(
							cochainDegreeModule, TypeBinder.BindA[A](), TypeBinder.BindB[B](), TypeBinder.BindC[C]()),
						R,
						G,
						M,
						act,
						zero),
					At(
						ctx.AtTypeVars(
							evaluate, TypeBinder.BindA[A](), TypeBinder.BindB[B](), TypeBinder.BindD[Fun[Nat, C]]()),
						R,
						M,
						support,
						empty)))
			complex := a.Have(
				"the group cochains form a complex",
				"cochain_complex(R, «cochains»)",
				By(acted, GroupCochainComplex.At(R, G, M, act)))
			cocycles := a.Have(
				"the 0-cocycles are a submodule of the 0-cochains",
				"submodule(R, complex_module(«cochains», 0), cocycles(«cochains», 0))",
				By(At(cochain_complex.CocyclesSubmodule.Read(complex), zero)))
			degreeZero := a.TermAs[ModuleOps[A, Fun[Fun[Nat, C], B]]]("complex_module(«cochains», 0)")
			source := a.TermAs[Set[Fun[Fun[Nat, C], B]]]("cocycles(«cochains», 0)")
			eval := a.TermAs[Fun[Fun[Fun[Nat, C], B], B]]("«evaluation»")
			restricted := a.Have(
				"evaluation restricts to a homomorphism on the cocycle submodule",
				"module_homomorphism(R, «cocycleModule», M, «evaluation»)",
				By(linear, cocycles, module_homomorphism.HomRestrictSource.At(R, degreeZero, M, eval, source)))
			cocycleAt := ctx.AtTypeVars(
				cocycle, TypeBinder.BindA[A](), TypeBinder.BindB[B](), TypeBinder.BindC[C]())
			injective := a.Have(
				"0-cocycles are determined by their value at the empty tuple",
				"injective_on(cocycles(«cochains», 0), «evaluation»)",
				Simp(Fwd(functions.InjectiveOnDef)),
				Derive(func(b *Argument) {
					x := b.FixAs[Fun[Fun[Nat, C], B]]("x")
					y := b.FixAs[Fun[Fun[Nat, C], B]]("y")
					given := b.Assume()
					xSupported := b.Have(
						"the first cocycle vanishes away from the empty tuple",
						"x ∈ fun_module(M.zero, M.carrier, {«emptyTuple»})",
						By(given, acted, At(cocycleAt, R, G, M, act, x)))
					ySupported := b.Have(
						"the second cocycle vanishes away from the empty tuple",
						"y ∈ fun_module(M.zero, M.carrier, {«emptyTuple»})",
						By(given, acted, At(cocycleAt, R, G, M, act, y)))
					b.Do(Funext())
					b.FixAs[Fun[Nat, C]]("t")
					b.Cases(b.Term("t = «emptyTuple»"))
					b.When(
						"the evaluations are equal at the empty tuple",
						func(d *Argument, atEmpty Fact) {
							d.Do(By(Normalized, given, atEmpty))
						})
					b.Otherwise(
						"both cocycles are zero off the empty tuple",
						func(d *Argument, offEmpty Fact) {
							d.Do(BySets(
								offEmpty,
								xSupported,
								ySupported,
								function_module.FunModuleDef.At(
									d.TermAs[B]("M.zero"),
									d.TermAs[Set[B]]("M.carrier"),
									d.TermAs[Set[Fun[Nat, C]]]("{«emptyTuple»}"))))
						})
				}))
			image := a.Have(
				"the image of evaluation is exactly the set of fixed points",
				"image(«evaluation», cocycles(«cochains», 0)) = group_invariants(G, M.carrier, act)",
				Simp(Fwd(set_basic.Extension)),
				Derive(func(b *Argument) {
					b.FixAs[B]("m")
					b.Do(Simp(Fwd(set_basic.InImage)))
					b.Iff()
					b.Forward(
						"a value in the image is fixed by the cocycle characterization",
						func(d *Argument, preimage Fact) {
							c, lifts := d.UnpackAs[Fun[Fun[Nat, C], B]](preimage, "c")
							d.Do(By(lifts, acted, At(cocycleAt, R, G, M, act, c)))
						})
					b.Backward(
						"extend each fixed point by zero outside the empty tuple",
						func(d *Argument, fixed Fact) {
							extension := d.TermAs[Fun[Fun[Nat, C], B]]("«zeroExtension»")
							supported := d.Have(
								"the extension takes values in M and vanishes away from the empty tuple",
								"«zeroExtension» ∈ fun_module(M.zero, M.carrier, {«emptyTuple»})",
								Simp(Fwd(function_module.FunModuleDef)),
								BySets(
									fixed,
									group.OneIn.Read(module.AddGroupOn.Read(mod)),
									group_module.GroupInvariantsDef.At(G, d.TermAs[Set[B]]("M.carrier"), act)))
							d.Show(
								"the extension is a cocycle with the required value",
								Witness(extension),
								By(fixed, supported, acted, At(cocycleAt, R, G, M, act, extension)))
						})
				}))
			carrier := a.Have(
				"the restriction has the 0-cocycles as its carrier",
				"«cocycleModule».carrier = cocycles(«cochains», 0)",
				Simp(Fwd(module_record.RestrictModuleDef), Fwd(module_record.ModCarrierDef)),
				Basic())
			a.Show(
				"the injective evaluation is an isomorphism onto its image",
				By(
					carrier,
					image,
					injective,
					restricted,
					module_homomorphism.IsomorphismOntoImage.At(
						R, a.TermAs[ModuleOps[A, Fun[Fun[Nat, C], B]]]("«cocycleModule»"), M, eval)))
		})
	}),
	Reading: "The coboundaries of degree zero are the zero cochain alone, so the cohomology " +
		"of degree zero is the set of singletons of the cocycles: this is H⁰(G, M) = M^G.",
})}

// GroupFirstCohomologyCokernel — when the cochains of modules M', M, M” of G form
// a short exact sequence of complexes and H¹(G, M) = 0, H¹(G, M') is the
// cokernel of p on the invariants: M”^G / p(M^G) ≅ H¹(G, M'). The
// degree-zero cocycles are the invariants (GroupCohomologyZero), and
// cohomology_long_exact.CohomologyOneCokernel computes H¹.
var GroupFirstCohomologyCokernel = groupFirstCohomologyCokernelThm{family.Add(registry.ProofEntry{
	Name: "GroupFirstCohomologyCokernel",
	Key:  "prop_7dcc8f51a3939c9",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). " +
			"∀G:group_ops(C). " +
			"∀M':module_ops(A, B). " +
			"∀act':(C → B → B). " +
			"∀M:module_ops(A, D). " +
			"∀act:(C → D → D). " +
			"∀M'':module_ops(A, E). " +
			"∀act'':(C → E → E). " +
			"∀i:(B → D). " +
			"∀p:(D → E).",
		Hypotheses: []string{
			"group_module(R, G, M, act)",
			"group_module(R, G, M'', act'')",
			"short_exact_cochain_complexes(R, " +
				"    «subcomplex», " +
				"    «complex», " +
				"    «quotientComplex», " +
				"    «inclusion», " +
				"    «projection»)",
			"cocycles(«complex», 1) = coboundaries(«complex», 1)",
		},
		Conclusion: "module_isomorphic(R, " +
			"    quotient_module(restrict_module(M'', group_invariants(G, M''.carrier, act'')), " +
			"        image(p, group_invariants(G, M.carrier, act))), " +
			"    group_cohomology(R, G, M', act', 1))",
		Abbrev: Abbrev{
			{Name: "subcomplex", Text: "group_cochain_complex(R, G, M', act')"},
			{Name: "complex", Text: "group_cochain_complex(R, G, M, act)"},
			{Name: "quotientComplex", Text: "group_cochain_complex(R, G, M'', act'')"},
			{Name: "inclusion", Text: "λn:num. λc:((num → C) → B). λt:(num → C). i(c(t))"},
			{Name: "projection", Text: "λn:num. λc:((num → C) → D). λt:(num → C). p(c(t))"},
			{Name: "zeroCocycles", Text: "restrict_module(complex_module(«quotientComplex», 0), " +
				"    cocycles(«quotientComplex», 0))"},
			{Name: "evaluation", Text: "λc:((num → C) → E). c(λj:num. G.one)"},
		},
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		G *Expr[GroupOps[C]],
		MPrime *Expr[ModuleOps[A, B]],
		actPrime *Arrow2[C, B, B],
		M *Expr[ModuleOps[A, D]],
		act *Arrow2[C, D, D],
		MDoublePrime *Expr[ModuleOps[A, E]],
		actDoublePrime *Arrow2[C, E, E],
		i *Arrow[B, D],
		p *Arrow[D, E],
		middleModule, quotientModule, cochainSequence, acyclic Fact,
	) {
		cokernel := a.Have(
			"H¹(M') is the cokernel of p on the degree-zero cocycles",
			"module_isomorphic(R, "+
				"    quotient_module(«zeroCocycles», image(«projection»(0), cocycles(«complex», 0))), "+
				"    cohomology_module(«subcomplex», 1))",
			By(
				cochainSequence,
				acyclic,
				cochain_complex.CochainExactAtDef,
				cohomology_long_exact.CohomologyOneCokernel))
		middleZero := a.Conjuncts(
			a.Unfolded(
				GroupPremises(middleModule, At(GroupCohomologyZero, R, G, M, act)),
				module_homomorphism.ModuleIsomorphismDef),
			"evaluation at the empty tuple is linear on the degree-zero cocycles of M",
			"one-to-one",
			"onto the invariants of M")
		quotientZero := a.Have(
			"evaluation at the empty tuple is an isomorphism of "+
				"the degree-zero cocycles of M'' onto its invariants",
			"module_isomorphism(R, "+
				"    «zeroCocycles», "+
				"    restrict_module(M'', group_invariants(G, M''.carrier, act'')), "+
				"    «evaluation»)",
			By(quotientModule, GroupCohomologyZero))
		middleComplex := cohomology_long_exact.ShortExactCochainMiddleComplex.Read(cochainSequence)
		cochainProjection := cohomology_long_exact.ShortExactCochainProjectionMap.Read(cochainSequence)
		zero := a.TermAs[Nat]("0")
		images := a.Have(
			"p maps the degree-zero cocycles of M into those of M'', where they form a submodule",
			"submodule(R, «zeroCocycles», image(«projection»(0), cocycles(«complex», 0)))",
			By(
				middleComplex,
				cohomology_long_exact.ShortExactCochainQuotientComplex.Read(cochainSequence),
				cochainProjection,
				At(cochain_complex.CochainMapHom, R, a.TermAs[ComplexOps[A, Fun[Fun[Nat, C], D]]]("«complex»"),
					a.TermAs[ComplexOps[A, Fun[Fun[Nat, C], E]]]("«quotientComplex»"),
					a.TermAs[Fun3[Nat, Fun[Fun[Nat, C], D], Fun[Nat, C], E]]("«projection»"), zero),
				At(cochain_complex.CocyclesSubmodule.Read(middleComplex), zero),
				module_homomorphism.HomImageSubmodule,
				At(
					cochain_complex.CochainMapCocycles.Read(middleComplex),
					a.TermAs[ComplexOps[A, Fun[Fun[Nat, C], E]]]("«quotientComplex»"),
					a.TermAs[Fun3[Nat, Fun[Fun[Nat, C], D], Fun[Nat, C], E]]("«projection»"),
					zero),
				set_image.ImageSubsetIff,
				submodule.SubmoduleRestrict))
		evaluated := a.Have(
			"evaluation takes p of the cocycles of M to p of the invariants of M",
			"image(«evaluation», image(«projection»(0), cocycles(«complex», 0))) = "+
				"image(p, group_invariants(G, M.carrier, act))",
			By(
				middleZero[2],
				module_record.RestrictModuleFields,
				set_image.ImageSquare.At(
					a.TermAs[Fun[Fun[Fun[Nat, C], D], Fun[Fun[Nat, C], E]]]("«projection»(0)"),
					a.TermAs[Fun[Fun[Fun[Nat, C], E], E]]("«evaluation»"),
					a.TermAs[Fun[Fun[Fun[Nat, C], D], D]]("λc:((num → C) → D). c(λj:num. G.one)"),
					p,
					a.TermAs[Set[Fun[Fun[Nat, C], D]]]("cocycles(«complex», 0)"))))
		zeroCocycles := a.TermAs[ModuleOps[A, Fun[Fun[Nat, C], E]]]("«zeroCocycles»")
		invariants := a.TermAs[ModuleOps[A, E]](
			"restrict_module(M'', group_invariants(G, M''.carrier, act''))")
		evaluation := a.TermAs[Fun[Fun[Fun[Nat, C], E], E]]("«evaluation»")
		pushed := a.TermAs[Set[Fun[Fun[Nat, C], E]]]("image(«projection»(0), cocycles(«complex», 0))")
		cokernelModule := a.TermAs[ModuleOps[A, Set[Fun[Fun[Nat, C], E]]]](
			"quotient_module(«zeroCocycles», image(«projection»(0), cocycles(«complex», 0)))")
		transportedModule := a.TermAs[ModuleOps[A, Set[E]]](
			"quotient_module(restrict_module(M'', group_invariants(G, M''.carrier, act'')), " +
				"    image(«evaluation», image(«projection»(0), cocycles(«complex», 0))))")
		transport := a.TermAs[Fun2[Set[Fun[Fun[Nat, C], E]], E, Bool]](
			"λx:set((num → C) → E). image(«evaluation», x)")
		transported := a.Have(
			"so evaluation carries the cokernel onto M''^G / p(M^G)",
			"module_isomorphic(R, "+
				"    quotient_module(restrict_module(M'', group_invariants(G, M''.carrier, act'')), "+
				"        image(p, group_invariants(G, M.carrier, act))), "+
				"    quotient_module(«zeroCocycles», image(«projection»(0), cocycles(«complex», 0))))",
			By(
				evaluated,
				images,
				quotientZero,
				module_homomorphism.QuotientIsomorphism.At(R, zeroCocycles, invariants, evaluation, pushed),
				module_homomorphism.IsomorphismInverse.At(R, cokernelModule, transportedModule, transport),
				module_homomorphism.IsomorphicOfIsomorphism.At(R, transportedModule, cokernelModule,
					a.TermAs[Fun2[Set[E], Fun[Fun[Nat, C], E], Bool]]("inverse_on( "+
						"    quotient_module(«zeroCocycles», image(«projection»(0), cocycles(«complex», 0))).carrier, "+
						"    λx:set((num → C) → E). image(«evaluation», x))"))))
		a.Show(
			"so M''^G / p(M^G) ≅ H¹(M')",
			Simp(Fwd(GroupCohomologyDef)),
			By(transported, cokernel, module_homomorphism.IsomorphicTrans))
	}),
})}
