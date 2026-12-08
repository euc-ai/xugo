// cochain_complex.go — the inhomogeneous cochains of a group module form a
// cochain complex. The coboundary of a degree-n cochain c is the
// alternating sum of its cofaces: δ⁰c(t) = t₀·c(t₁, …, t_{n+1}) and
// δ^{i+1}c(t) = c(t₀, …, tᵢtᵢ₊₁, …, t_{n+1}), each zero off the tuples of
// degree n + 1. Each coface is linear, being pointwise a homomorphism of
// the coefficients, and the cofaces satisfy the cosimplicial identities,
// the faces of a tuple commuting as faces do; so the alternating coface
// complex of chain_complex applies.

package group_cohomology

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group_action"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/chain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/cochain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/function_module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/group_module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/carrier"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/registry"
)

// cochainDegreeModule — the degree-n module of the group cochain complex
// is the module of M-valued functions on the tuples of degree n.
var cochainDegreeModule = cochainDegreeModuleThm{family.Add(registry.ProofEntry{
	Name: "cochainDegreeModule",
	Key:  "prop_a245a27ea76bff56",
	Build: family.Theorem(
		"∀R:ring_ops(A). ∀G:group_ops(C). ∀M:module_ops(A, B). ∀act:(C → B → B). ∀n:num. "+
			"    complex_module(group_cochain_complex(R, G, M, act), n) = "+
			"    function_module(M, group_tuples(G, n))",
		func(
			a *Argument,
			R *Expr[RingOps[A]],
			G *Expr[GroupOps[C]],
			M *Expr[ModuleOps[A, B]],
			act *Arrow2[C, B, B],
			n *Expr[Nat],
		) {
			a.Show(
				"both are the pointwise operations on the functions on the tuples of degree n",
				Simp(
					Fwd(GroupCochainComplexDef),
					Fwd(chain_complex.ComplexModuleDef),
					Fwd(function_module.FunctionModuleDef)),
				Refl())
		}),
})}

// GroupCochainComplex — the inhomogeneous cochains of a group module form
// a cochain complex, its coboundary the alternating sum of the cofaces
// (cochain_complex.AlternatingCofaceComplex).
var GroupCochainComplex = groupCochainComplexThm{family.Add(registry.ProofEntry{
	Name: "GroupCochainComplex",
	Key:  "prop_24cda47ea4cc0d39",
	Build: family.Sections(Statement{
		Binders: "∀R:ring_ops(A). ∀G:group_ops(C). ∀M:module_ops(A, B). ∀act:(C → B → B).",
		Hypotheses: []string{
			"group_module(R, G, M, act)",
		},
		Conclusion: "cochain_complex(R, group_cochain_complex(R, G, M, act))",
		Abbrev: Abbrev{
			{Name: "coface", Text: "λn:num. λi:num. λc:((num → C) → B). λt:(num → C). " +
				"    COND(t ∈ group_tuples(G, n + 1), " +
				"        COND(i = 0, act(t(0), c(tuple_drop(1, t))), c(group_tuple_face(G, n, i - 1, t))), " +
				"        M.zero)"},
			{Name: "cochains", Text: "group_cochain_complex(R, G, M, act)"},
		},
	},
		func(ctx *Script, headline string) *GoalStackNode {
			cofaceHom := ctx.Lemma(Statement{
				Binders: "∀R:ring_ops(A). ∀G:group_ops(C). ∀M:module_ops(A, B). ∀act:(C → B → B). ∀n i:num.",
				Hypotheses: []string{
					"group_module(R, G, M, act)",
				},
				Conclusion: "module_homomorphism(R, " +
					"    function_module(M, group_tuples(G, n)), " +
					"    function_module(M, group_tuples(G, n + 1)), " +
					"    «coface»(n, i))",
			},
				func(
					a *Argument,
					R *Expr[RingOps[A]],
					G *Expr[GroupOps[C]],
					M *Expr[ModuleOps[A, B]],
					act *Arrow2[C, B, B],
					n, i *Expr[Nat],
					groupModule Fact,
				) {
					coefficients := group_module.GroupModuleModule.Read(groupModule)
					linear := group_module.GroupModuleLinear.Read(groupModule)
					source := a.TermAs[Set[Fun[Nat, C]]]("group_tuples(G, n)")
					target := a.TermAs[Set[Fun[Nat, C]]]("group_tuples(G, n + 1)")
					a.Cases(a.TermAs[Bool]("i = 0"))
					a.When(
						"δ⁰ acts by the first entry on the tail",
						func(b *Argument, first Fact) {
							heads := b.Have(
								"the first entry of a tuple of degree n + 1 acts linearly",
								"∀t:(num → C). t ∈ group_tuples(G, n + 1) ⇒ module_homomorphism(R, M, M, act(t(0)))",
								Derive(func(c *Argument) {
									t := c.FixAs[Fun[Nat, C]]("t")
									tuple := c.Assume()
									c.Show(
										"t(0) lies in G",
										By(tuple, linear, GroupTupleHeadTail.At(G, n, t)))
								}))
							b.Show(
								"a pointwise homomorphism of the function modules",
								Simp(Fwd(first)),
								By(
									coefficients,
									heads,
									At(function_module.PointwiseMapHom, R, M, M, source, target,
										b.TermAs[Fun[Fun[Nat, C], Fun[Nat, C]]]("λt:(num → C). tuple_drop(1, t)"),
										b.TermAs[Fun2[Fun[Nat, C], B, B]]("λt:(num → C). act(t(0))"))))
						})
					a.Otherwise(
						"δ^{i+1} reads the cochain at a face",
						func(b *Argument, later Fact) {
							b.Show(
								"a pointwise homomorphism of the function modules, the identity at every point",
								Simp(Fwd(later)),
								By(
									coefficients,
									module_homomorphism.HomIdentity,
									functions.IdentityApply,
									At(function_module.PointwiseMapHom, R, M, M, source, target,
										b.TermAs[Fun[Fun[Nat, C], Fun[Nat, C]]]("λt:(num → C). group_tuple_face(G, n, i - 1, t)"),
										b.TermAs[Fun2[Fun[Nat, C], B, B]]("λt:(num → C). identity_map"))))
						})
				})
			cofacesCommute := ctx.Lemma(Statement{
				Binders: "∀G:group_ops(C). " +
					"∀M:module_ops(A, B). " +
					"∀act:(C → B → B). " +
					"∀n i j:num. " +
					"∀c:((num → C) → B).",
				Hypotheses: []string{
					"group_action(G, M.carrier, act)",
					"c ∈ fun_module(M.zero, M.carrier, group_tuples(G, n))",
					"i < j",
					"j ≤ n + 2",
				},
				Conclusion: "«coface»(n + 1, j, «coface»(n, i, c)) = «coface»(n + 1, i, «coface»(n, j - 1, c))",
			},
				func(
					a *Argument,
					G *Expr[GroupOps[C]],
					M *Expr[ModuleOps[A, B]],
					act *Arrow2[C, B, B],
					n, i, j *Expr[Nat],
					c *Arrow[Fun[Nat, C], B],
					action, cochain, below, inRange Fact,
				) {
					laws := a.Conjuncts(
						a.Unfolded(action, group_action.GroupAction),
						"G is a group",
						"G maps M to itself",
						"the identity acts trivially",
						"acting by a product is acting twice")
					grp, compose := laws[0], laws[3]
					values := a.Have(
						"c takes its values in M",
						"∀u:(num → C). c(u) ∈ M.carrier",
						BySets(a.Unfolded(cochain, function_module.FunModuleDef)))
					next := a.TermAs[Nat]("n + 1")
					a.Do(Funext())
					t := a.FixAs[Fun[Nat, C]]("t")
					onTuples := a.Assuming(
						a.TermAs[Bool]("t ∈ group_tuples(G, n + 2)"),
						"off the tuples of degree n + 2 both composites vanish",
						Given(func(b *Argument, off Fact) {
							b.Show(
								"both are zero there",
								ByArith(off))
						}))
					headTail := a.Have(
						"t(0) lies in G and the tail of t has degree n + 1",
						"t(0) ∈ G.carrier ∧ tuple_drop(1, t) ∈ group_tuples(G, n + 1)",
						ByArith(onTuples, GroupTupleHeadTail.At(G, next, t)))
					faces := a.Have(
						"every face of t has degree n + 1",
						"∀m:num. m ≤ n + 1 ⇒ group_tuple_face(G, n + 1, m, t) ∈ group_tuples(G, n + 1)",
						Derive(func(b *Argument) {
							m := b.FixAs[Nat]("m")
							inside := b.Assume()
							b.Show(
								"a face of a tuple",
								ByArith(grp, onTuples, inside, GroupTupleFaceIn.At(G, next, m, t)))
						}))
					a.Cases(a.TermAs[Bool]("i = 0"))
					a.When(
						"the inner coface is δ⁰",
						func(b *Argument, first Fact) {
							b.Cases(b.TermAs[Bool]("j = 1"))
							b.When(
								"δ¹δ⁰ and δ⁰δ⁰: acting by t₀t₁ is acting by t₁, then by t₀",
								func(d *Argument, second Fact) {
									all := d.Have(
										"the entries of t before the padding lie in G",
										"∀k:num. k < n + 2 ⇒ t(k) ∈ G.carrier",
										BySets(d.Unfolded(onTuples, GroupTuplesDef)))
									entries := d.Have(
										"so do t(0) and t(1)",
										"t(0) ∈ G.carrier ∧ t(1) ∈ G.carrier",
										ByArith(all))
									product := d.Have(
										"the face at 0 begins with t(0)·t(1), and its tail skips both",
										"group_tuple_face(G, n + 1, 0, t, 0) = t(0) * t(1) ∧ "+
											"tuple_drop(1, group_tuple_face(G, n + 1, 0, t)) = tuple_drop(2, t)",
										By(At(initialFaceHeadTail, G, n, t)))
									skipped := d.Have(
										"the tail of t begins with t(1), and its own tail skips both",
										"tuple_drop(1, t, 0) = t(1) ∧ tuple_drop(1, tuple_drop(1, t)) = tuple_drop(2, t)",
										SplitConj(
											Case(
												"the first entry of the tail is the second entry of t",
												Simp(Fwd(carrier.TupleDropDef)),
												ByArith()),
											Case(
												"dropping one entry twice drops two",
												Funext(),
												Derive(func(e *Argument) {
													e.FixAs[Nat]("k")
													e.Show(
														"coordinate by coordinate",
														Simp(Fwd(carrier.TupleDropDef)),
														ByArith())
												}))))
									twice := d.Have(
										"acting by t(0)·t(1) is acting by t(1), then by t(0)",
										"act(t(0) * t(1), c(tuple_drop(2, t))) = act(t(0), act(t(1), c(tuple_drop(2, t))))",
										By(entries, values, compose))
									d.Show(
										"both composites act twice",
										ByArith(first, second, below, inRange, onTuples, headTail, faces, entries, product, skipped, twice))
								})
							b.Otherwise(
								"δʲδ⁰ and δ⁰δ^{j−1}: the face keeps t₀ and faces the tail",
								func(d *Argument, laterJ Fact) {
									shifted := d.Have(
										"the face at j − 1 keeps t(0), and its tail is the face of the tail at j − 2",
										"group_tuple_face(G, n + 1, j - 1 - 1 + 1, t, 0) = t(0) ∧ "+
											"tuple_drop(1, group_tuple_face(G, n + 1, j - 1 - 1 + 1, t)) = "+
											"group_tuple_face(G, n, j - 1 - 1, tuple_drop(1, t))",
										By(At(laterFaceHeadTail, G, n, d.TermAs[Nat]("j - 1 - 1"), t)))
									d.Show(
										"both composites act by t(0) on the same face of the tail",
										ByArith(laterJ, first, onTuples, shifted, headTail, faces, below, inRange))
								})
						})
					a.Otherwise(
						"δʲδⁱ and δⁱδ^{j−1} with 0 < i: the faces of t commute",
						func(b *Argument, laterI Fact) {
							bounds := b.Have(
								"the faces are taken at i − 1 < j − 1 ≤ n + 1",
								"i - 1 < j - 1 ∧ j - 1 ≤ n + 1",
								ByArith(laterI, below, inRange))
							commute := b.Have(
								"so they commute",
								"group_tuple_face(G, n, i - 1, group_tuple_face(G, n + 1, j - 1, t)) = "+
									"group_tuple_face(G, n, j - 1 - 1, group_tuple_face(G, n + 1, i - 1, t))",
								By(
									grp,
									onTuples,
									bounds,
									At(multiplicationFacesCommute, G, n, b.TermAs[Nat]("i - 1"), b.TermAs[Nat]("j - 1"), t)))
							b.Show(
								"both composites read c at the same face of a face",
								ByArith(
									laterI,
									below,
									inRange,
									onTuples,
									commute,
									faces.At(b.TermAs[Nat]("i - 1")),
									faces.At(b.TermAs[Nat]("j - 1"))))
						})
				})
			coboundaryCofaceSum := ctx.Lemma(Statement{
				Binders: "∀R:ring_ops(A). " +
					"∀G:group_ops(C). " +
					"∀M:module_ops(A, B). " +
					"∀act:(C → B → B). " +
					"∀n:num. " +
					"∀c:((num → C) → B).",
				Hypotheses: []string{
					"group_module(R, G, M, act)",
					"c ∈ fun_module(M.zero, M.carrier, group_tuples(G, n))",
				},
				Conclusion: "group_coboundary(R, G, M, act, n, c) = " +
					"module_sum(fun_add(M.add), " +
					"    fun_zero(M.zero), " +
					"    0 .. n + 1, " +
					"    λi:num. fun_smul(M.smul, alternating_sign(R.one, R.neg, i), «coface»(n, i, c)))",
			},
				func(
					a *Argument,
					R *Expr[RingOps[A]],
					G *Expr[GroupOps[C]],
					M *Expr[ModuleOps[A, B]],
					act *Arrow2[C, B, B],
					n *Expr[Nat],
					c *Arrow[Fun[Nat, C], B],
					groupModule, cochain Fact,
				) {
					coefficients := group_module.GroupModuleModule.Read(groupModule)
					action := group_module.GroupModuleAction.Read(groupModule)
					actionLaws := a.Conjuncts(
						a.Unfolded(action, group_action.GroupAction),
						"G is a group",
						"G maps M to itself",
						"the identity acts trivially",
						"acting by a product is acting twice")
					closed := actionLaws[1]
					ring := a.Have(
						"the scalars form a commutative ring",
						"comm_ring_on(R)",
						By(coefficients, module.RingOn))
					signs := a.Have(
						"the signs are scalars",
						"∀i:num. alternating_sign(R.one, R.neg, i) ∈ R.carrier",
						By(comm_ring.AlternatingSignIn.Read(ring)))
					values := a.Have(
						"c takes its values in M",
						"∀u:(num → C). c(u) ∈ M.carrier",
						BySets(a.Unfolded(cochain, function_module.FunModuleDef)))
					zeroIn := group.OneIn.Read(module.AddGroupOn.Read(coefficients))
					cofaceValues := a.Have(
						"every coface of c takes its values in M",
						"∀i:num. ∀t:(num → C). «coface»(n, i, c, t) ∈ M.carrier",
						Derive(func(b *Argument) {
							b.FixAs[Nat]("i")
							t := b.FixAs[Fun[Nat, C]]("t")
							b.Show(
								"on a tuple t(0) acts on a value of c, or it is a value of c; off the tuples it is zero",
								By(closed, values, GroupTupleHeadTail.At(G, n, t), zeroIn))
						}))
					smulValues := a.Have(
						"so do the signed cofaces",
						Statement{
							Binders: "∀i:num. ∀z:(num → C).",
							Hypotheses: []string{
								"i ∈ 0 .. n + 1",
							},
							Conclusion: "fun_smul(M.smul, alternating_sign(R.one, R.neg, i), «coface»(n, i, c), z) ∈ M.carrier",
						},
						Simp(Fwd(function_module.FunSmulDef)),
						By(cofaceValues, signs, coefficients, module.SmulIn))
					a.Do(Funext())
					t := a.FixAs[Fun[Nat, C]]("t")
					indices := a.TermAs[Set[Nat]]("0 .. n + 1")
					pointwise := a.Have(
						"the sum of the signed cofaces is computed at t",
						"module_sum(fun_add(M.add), "+
							"    fun_zero(M.zero), "+
							"    0 .. n + 1, "+
							"    λi:num. fun_smul(M.smul, alternating_sign(R.one, R.neg, i), «coface»(n, i, c)), "+
							"    t) = "+
							"module_sum(M.add, "+
							"    M.zero, "+
							"    0 .. n + 1, "+
							"    λi:num. alternating_sign(R.one, R.neg, i) • «coface»(n, i, c, t))",
						CalcEq(
							Leg(
								a.TermAs[B]("module_sum(M.add, "+
									"    M.zero, "+
									"    0 .. n + 1, "+
									"    λi:num. fun_smul(M.smul, alternating_sign(R.one, R.neg, i), «coface»(n, i, c), t))"),
								"a finite sum of functions is evaluated pointwise",
								By(
									smulValues,
									coefficients,
									num_segment.Finite.At(a.TermAs[Nat]("0"), a.TermAs[Nat]("n + 1")),
									At(function_module.ModuleSumApply, R, M, indices,
										a.TermAs[Fun[Nat, Fun[Fun[Nat, C], B]]](
											"λi:num. fun_smul(M.smul, alternating_sign(R.one, R.neg, i), «coface»(n, i, c))"),
										t))),
							FinalLeg(
								"each scaled function is scaled at t",
								Simp(Fwd(function_module.FunSmulDef)),
								Refl()),
						))
					terms := a.Have(
						"the signed cofaces at t lie in M",
						"∀i:num. i ≤ n + 1 ⇒ alternating_sign(R.one, R.neg, i) • «coface»(n, i, c, t) ∈ M.carrier",
						By(cofaceValues, signs, coefficients, module.SmulIn))
					a.Cases(a.TermAs[Bool]("t ∈ group_tuples(G, n + 1)"))
					a.When(
						"on the tuples of degree n + 1 the sum is δ⁰c(t) plus the signed faces",
						func(b *Argument, onTuples Fact) {
							first := b.Have(
								"split off the first signed coface",
								"module_sum(M.add, "+
									"    M.zero, "+
									"    0 .. n + 1, "+
									"    λi:num. alternating_sign(R.one, R.neg, i) • «coface»(n, i, c, t)) = "+
									"alternating_sign(R.one, R.neg, 0) • «coface»(n, 0, c, t) + "+
									"module_sum(M.add, "+
									"    M.zero, "+
									"    0 .. n, "+
									"    λi:num. alternating_sign(R.one, R.neg, i + 1) • «coface»(n, i + 1, c, t))",
								By(terms, finite_sum.ModuleSumSegmentFirst.Read(module.AddMonoidOn.Read(coefficients))))
							head := b.Have(
								"the first sign is one, and δ⁰c(t) is t(0) acting on c at the tail",
								"alternating_sign(R.one, R.neg, 0) • «coface»(n, 0, c, t) = act(t(0), c(tuple_drop(1, t)))",
								Simp(Fwd(group.AlternatingSignDef)),
								By(closed, values, coefficients, onTuples, module.SmulOne, GroupTupleHeadTail.At(G, n, t)))
							rest := b.Have(
								"and the later cofaces read c at the faces",
								"module_sum(M.add, "+
									"    M.zero, "+
									"    0 .. n, "+
									"    λi:num. alternating_sign(R.one, R.neg, i + 1) • «coface»(n, i + 1, c, t)) = "+
									"module_sum(M.add, "+
									"    M.zero, "+
									"    {i:num | i ≤ n}, "+
									"    λi:num. alternating_sign(R.one, R.neg, i + 1) • c(group_tuple_face(G, n, i, t)))",
								Simp(Fwd(num_segment.Below)),
								ByArith(onTuples, finite_sum.ModuleSumCongruence, num_segment.MembershipFromZero))
							b.Show(
								"the coboundary at t",
								Simp(Fwd(GroupCoboundaryDef)),
								By(head, rest, first, pointwise))
						})
					a.Otherwise(
						"off the tuples both are zero",
						func(b *Argument, off Fact) {
							zeros := b.Have(
								"every signed coface vanishes at t",
								"∀i:num. i ∈ 0 .. n + 1 ⇒ alternating_sign(R.one, R.neg, i) • «coface»(n, i, c, t) = M.zero",
								By(off, signs, coefficients, module.SmulZero))
							b.Show(
								"a sum of zeros",
								Simp(Fwd(GroupCoboundaryDef)),
								By(
									pointwise,
									zeros,
									coefficients,
									num_segment.Finite.At(b.TermAs[Nat]("0"), b.TermAs[Nat]("n + 1")),
									module.AddMonoidOn.At(R, M),
									At(finite_sum.ModuleSumIdentity,
										b.TermAs[Set[B]]("M.carrier"),
										b.TermAs[Op[B]]("M.add"),
										b.TermAs[B]("M.zero"),
										indices,
										b.TermAs[Fun[Nat, B]]("λi:num. alternating_sign(R.one, R.neg, i) • «coface»(n, i, c, t)"))))
						})
				})
			return ctx.Theorem(headline,
				func(
					a *Argument,
					R *Expr[RingOps[A]],
					G *Expr[GroupOps[C]],
					M *Expr[ModuleOps[A, B]],
					act *Arrow2[C, B, B],
					groupModule Fact,
				) {
					coefficients := group_module.GroupModuleModule.Read(groupModule)
					action := group_module.GroupModuleAction.Read(groupModule)
					operations := a.Have(
						"the cochains of degree n are the M-valued functions on its tuples, under the pointwise operations",
						"∀n:num. "+
							"    «cochains».terms(n) = fun_module(M.zero, M.carrier, group_tuples(G, n)) ∧ "+
							"    «cochains».add = fun_add(M.add) ∧ "+
							"    «cochains».zero = fun_zero(M.zero) ∧ "+
							"    «cochains».smul = fun_smul(M.smul) ∧ "+
							"    «cochains».d(n) = group_coboundary(R, G, M, act, n)",
						Simp(
							Fwd(GroupCochainComplexDef),
							Fwd(chain_complex.ComplexTermsDef),
							Fwd(chain_complex.ComplexAddDef),
							Fwd(chain_complex.ComplexZeroDef),
							Fwd(chain_complex.ComplexSmulDef),
							Fwd(chain_complex.ComplexDifferentialDef)),
						Basic())
					modules := a.Have(
						"every degree is a module",
						"∀n:num. module_on(R, complex_module(«cochains», n))",
						By(cochainDegreeModule, function_module.FunModuleOn.Read(coefficients)))
					cofaces := a.Have(
						"every coface is a homomorphism",
						Statement{
							Binders: "∀n i:num.",
							Hypotheses: []string{
								"i ≤ n + 1",
							},
							Conclusion: "module_homomorphism(R, " +
								"    complex_module(«cochains», n), " +
								"    complex_module(«cochains», n + 1), " +
								"    «coface»(n, i))",
						},
						By(groupModule, cochainDegreeModule, cofaceHom))
					identities := a.Have(
						"the cofaces satisfy the cosimplicial identities",
						Statement{
							Binders: "∀n i j:num. ∀u:((num → C) → B).",
							Hypotheses: []string{
								"u ∈ «cochains».terms(n)",
								"i < j",
								"j ≤ n + 2",
							},
							Conclusion: "«coface»(n + 1, j, «coface»(n, i, u)) = «coface»(n + 1, i, «coface»(n, j - 1, u))",
						},
						By(action, operations, cofacesCommute))
					differential := a.Have(
						"and the coboundary is their alternating sum",
						Statement{
							Binders: "∀n:num. ∀u:((num → C) → B).",
							Hypotheses: []string{
								"u ∈ «cochains».terms(n)",
							},
							Conclusion: "«cochains».d(n, u) = " +
								"module_sum(«cochains».add, " +
								"    «cochains».zero, " +
								"    0 .. n + 1, " +
								"    λi:num. «cochains».smul(alternating_sign(i), «coface»(n, i, u)))",
						},
						By(groupModule, operations, coboundaryCofaceSum))
					a.Show(
						"an alternating coface complex",
						By(
							modules,
							cofaces,
							identities,
							differential,
							At(
								cochain_complex.AlternatingCofaceComplex,
								R,
								a.TermAs[chain_complex.ComplexOps[A, Fun[Fun[Nat, C], B]]]("«cochains»"),
								a.TermAs[Fun3[Nat, Nat, Fun[Fun[Nat, C], B], Fun[Fun[Nat, C], B]]]("«coface»"))))
				})
		}),
})}
