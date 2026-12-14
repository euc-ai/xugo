// coinduced.go — the coinduced module of a module M of a group G, the
// functions G → M under right translation: it has no cohomology in
// positive degrees, on G or on any subgroup, and M embeds in it. For a
// finite group the augmentation p ↦ Σ x⁻¹·p(x) maps it onto M, its kernel
// giving a second short exact sequence, and its invariants are the
// constants, on which the augmentation is the norm. The host copy carries
// it back into M's own type when M's vectors are functions of sequences.

package group_cohomology

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group_action"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/quotient_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/chain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/cochain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/function_module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/group_module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/carrier"
	"github.com/euc-ai/xugo/library/proofs/datatypes/datatype_universe"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/registry"
)

// CoinducedAcyclic — the functions from a group G to a module N, G acting by
// right translation, form a module of G, the coinduced module, and it has no
// cohomology in positive degrees: the contraction h(c)(t)(y) = c(y·t)(1),
// which puts y in front of the tuple t and reads the cochain at the identity,
// satisfies d ∘ h + h ∘ d = id.
var CoinducedAcyclic = coinducedAcyclicThm{family.Add(registry.ProofEntry{
	Name: "CoinducedAcyclic",
	Key:  "prop_9c4ee617bdba7b99",
	Build: family.Sections(Statement{
		Binders: "∀R:ring_ops(A). ∀G:group_ops(C). ∀N:module_ops(A, B).",
		Hypotheses: []string{
			"group_on(G)",
			"module_on(R, N)",
		},
		Conclusion: "group_module(R, G, function_module(N, G.carrier), coinduced_action(G, N)) ∧ " +
			"(∀n:num. 0 < n ⇒ cocycles(«cochains», n) = coboundaries(«cochains», n))",
		Abbrev: Abbrev{
			{Name: "cochains", Text: "group_cochain_complex(R, " +
				"    G, " +
				"    function_module(N, G.carrier), " +
				"    coinduced_action(G, N))"},
			{Name: "coboundary", Text: "group_coboundary(R, " +
				"    G, " +
				"    function_module(N, G.carrier), " +
				"    coinduced_action(G, N))"},
			{Name: "contraction", Text: "λn:num. λc:((num → C) → C → B). λt:(num → C). λy:C. " +
				"    COND(t ∈ group_tuples(G, n) ∧ y ∈ G.carrier, c(family_cons(y, t), G.one), N.zero)"},
			{Name: "head", Text: "λc:((num → C) → C → B). λt:(num → C). λx:C. " +
				"    c(family_cons(x * t(0), tuple_drop(1, t)), G.one)"},
			{Name: "faces", Text: "λn:num. λc:((num → C) → C → B). λt:(num → C). λx:C. " +
				"    module_sum(N.add, " +
				"        N.zero, " +
				"        {i:num | i ≤ n}, " +
				"        λi:num. " +
				"            alternating_sign(i + 1) • c(family_cons(x, group_tuple_face(G, n, i, t)), G.one))"},
		},
	},
		func(ctx *Script, headline string) *GoalStackNode {
			translateSupported := ctx.Lemma(Statement{
				Binders: "∀G:group_ops(C). ∀N:module_ops(A, B). ∀g:C. ∀φ:(C → B).",
				Hypotheses: []string{
					"N.zero ∈ N.carrier",
					"φ ∈ fun_module(N.zero, N.carrier, G.carrier)",
				},
				Conclusion: "coinduced_action(G, N, g, φ) ∈ fun_module(N.zero, N.carrier, G.carrier)",
			},
				func(
					a *Argument,
					G *Expr[GroupOps[C]],
					N *Expr[ModuleOps[A, B]],
					g *Expr[C],
					φ *Arrow[C, B],
					zeroIn, supported Fact,
				) {
					values := a.Unfolded(supported, function_module.FunModuleDef)
					a.Show(
						"a translate takes values in N, and is zero off G",
						Simp(Fwd(group_module.CoinducedActionDef), Fwd(function_module.FunModuleDef)),
						BySets(values, zeroIn))
				})
			coinducedModule := ctx.Lemma(Statement{
				Binders: "∀R:ring_ops(A). ∀G:group_ops(C). ∀N:module_ops(A, B).",
				Hypotheses: []string{
					"group_on(G)",
					"module_on(R, N)",
				},
				Conclusion: "group_module(R, G, function_module(N, G.carrier), coinduced_action(G, N))",
			},
				func(
					a *Argument,
					R *Expr[RingOps[A]],
					G *Expr[GroupOps[C]],
					N *Expr[ModuleOps[A, B]],
					grp group.GroupFact[on.G],
					coefficients module.ModuleFact[on.R, on.N],
				) {
					zeroIn := group.OneIn.Read(module.AddGroupOn.Read(coefficients))
					support := a.TermAs[Set[C]]("G.carrier")
					a.Show(
						"right translation is a linear action of G on the functions on G",
						group_module.GroupModuleDef.Intro(
							Case(
								"the functions on G form a module",
								By(function_module.FunModuleOn.Read(coefficients).At(support))),
							Case(
								"right translation is an action of G",
								group_action.GroupAction.Intro(
									Case(
										"the acting group is G",
										By(grp)),
									Case(
										"a translate of a function on G is a function on G",
										Derive(func(b *Argument) {
											g := b.FixAs[C]("g")
											φ := b.FixAs[Fun[C, B]]("φ")
											members := b.Assume()
											b.Show(
												"translation keeps the values in N and the zero off G",
												By(zeroIn, members, At(translateSupported, G, N, g, φ)))
										})),
									Case(
										"translation by the identity fixes a function on G",
										Derive(func(b *Argument) {
											b.FixAs[Fun[C, B]]("φ")
											member := b.Assume()
											b.Do(Funext())
											y := b.FixAs[C]("y")
											b.Show(
												"on G, y · 1 = y; off G both sides are zero",
												Simp(Fwd(group_module.CoinducedActionDef)),
												BySets(member, group.RightIdentityOn.Read(grp), function_module.FunModuleDef))
											_ = y
										})),
									Case(
										"translation by a product is translation by its factors in turn",
										Derive(func(b *Argument) {
											g := b.FixAs[C]("g")
											h := b.FixAs[C]("h")
											b.FixAs[Fun[C, B]]("φ")
											members := b.Assume()
											b.Do(Funext())
											y := b.FixAs[C]("y")
											b.Show(
												"y(gh) = (yg)h, and yg lies in G",
												Simp(Fwd(group_module.CoinducedActionDef)),
												By(members, group.MulIn.Read(grp), group.AssocOn.Read(grp)))
											_, _, _ = g, h, y
										})),
								)),
							Case(
								"each translation is linear: it reads a function at y · g on G",
								Derive(func(b *Argument) {
									b.FixAs[C]("g")
									b.Assume()
									translation := b.Have(
										"translation by g is the identity of N read at y · g on G",
										"coinduced_action(G, N, g) = "+
											"(λφ:(C → B). λy:C. COND(y ∈ G.carrier, identity_map(φ(y * g)), N.zero))",
										Funext(),
										Derive(func(c *Argument) {
											c.FixAs[Fun[C, B]]("φ")
											c.FixAs[C]("y")
											c.Show(
												"at each point",
												Simp(Fwd(group_module.CoinducedActionDef), Fwd(functions.IdentityApply)),
												Basic())
										}))
									b.Show(
										"pointwise maps of linear maps are linear",
										By(
											translation,
											coefficients,
											module_homomorphism.HomIdentity.At(R, N),
											function_module.PointwiseMapHom.At(
												R,
												N,
												N,
												support,
												support,
												b.TermAs[Fun[C, C]]("λy:C. y * g"),
												b.TermAs[Fun2[C, B, B]]("λy:C. identity_map"))))
								})),
						))
				})
			firstFaceOfPrepend := ctx.Lemma(
				"∀G:group_ops(C). ∀n:num. ∀t:(num → C). ∀x:C. "+
					"    group_tuple_face(G, n + 1, 0, family_cons(x, t)) = family_cons(x * t(0), tuple_drop(1, t))",
				func(a *Argument, G *Expr[GroupOps[C]], n *Expr[Nat], t *Arrow[Nat, C], x *Expr[C]) {
					a.Show(
						"the first face multiplies x into t(0), and the later entries of t follow",
						Funext(),
						Derive(func(b *Argument) {
							b.FixAs[Nat]("j")
							b.Cases(b.Term("j = 0"))
							b.When(
								"the first entry is x · t(0)",
								func(c *Argument, zero Fact) {
									c.Show(
										"the face multiplies the first two entries",
										Simp(Fwd(GroupTupleFaceDef), Fwd(carrier.PrependEntries)),
										ByArith(zero))
								})
							b.Otherwise(
								"a later entry j is t(j)",
								func(c *Argument, positive Fact) {
									successor := c.Have(
										"j is (j − 1) + 1",
										"j - 1 + 1 = j",
										ByArith(positive))
									c.Show(
										"the face shifts the later entries down by one",
										Simp(Fwd(GroupTupleFaceDef), Fwd(carrier.PrependEntries), Fwd(carrier.TupleDropDef)),
										ByArith(positive, successor))
								})
						}))
				})
			laterFaceOfPrepend := ctx.Lemma(
				"∀G:group_ops(C). ∀n i:num. ∀t:(num → C). ∀x:C. "+
					"    group_tuple_face(G, n + 1, i + 1, family_cons(x, t)) = "+
					"    family_cons(x, group_tuple_face(G, n, i, t))",
				func(a *Argument, G *Expr[GroupOps[C]], n, i *Expr[Nat], t *Arrow[Nat, C], x *Expr[C]) {
					a.Show(
						"a later face keeps x in front of the face of t",
						Funext(),
						Derive(func(b *Argument) {
							b.FixAs[Nat]("j")
							b.Do(Simp(Fwd(GroupTupleFaceDef), Fwd(carrier.PrependEntries)))
							comparisons := b.Have(
								"past the first entry, each comparison with i + 1 is the comparison of j − 1 with i",
								"(j = 0 ⇒ j < i + 1) ∧ "+
									"(j ≠ 0 ⇒ (j < i + 1 ⇔ j - 1 < i) ∧ (j = i + 1 ⇔ j - 1 = i) ∧ j - 1 + 1 = j) ∧ "+
									"(i + 1 < n + 1 ⇔ i < n)",
								ByArith())
							shifts := b.Have(
								"and the entries of x prepended to t read t one place down",
								"i + 1 ≠ 0 ∧ i + 1 - 1 = i ∧ i + 1 + 1 ≠ 0 ∧ i + 1 + 1 - 1 = i + 1 ∧ j + 1 ≠ 0 ∧ j + 1 - 1 = j",
								ByArith())
							b.Show(
								"entry by entry",
								By(comparisons, shifts))
						}))
				})
			evaluateCoboundary := ctx.Lemma(Statement{
				Binders: "∀R:ring_ops(A). " +
					"∀G:group_ops(C). " +
					"∀N:module_ops(A, B). " +
					"∀n:num. " +
					"∀c:((num → C) → C → B). " +
					"∀t:(num → C). " +
					"∀x:C.",
				Hypotheses: []string{
					"module_on(R, N)",
					"∀u:(num → C). c(u) ∈ fun_module(N.zero, N.carrier, G.carrier)",
					"t ∈ group_tuples(G, n + 1)",
					"x ∈ G.carrier",
				},
				Conclusion: "«coboundary»(n, c, t, x) = " +
					"c(tuple_drop(1, t), x * t(0)) + " +
					"module_sum(N.add, " +
					"    N.zero, " +
					"    {i:num | i ≤ n}, " +
					"    λi:num. alternating_sign(i + 1) • c(group_tuple_face(G, n, i, t), x))",
			},
				func(
					a *Argument,
					R *Expr[RingOps[A]],
					G *Expr[GroupOps[C]],
					N *Expr[ModuleOps[A, B]],
					n *Expr[Nat],
					c *Arrow2[Fun[Nat, C], C, B],
					t *Arrow[Nat, C],
					x *Expr[C],
					coefficients module.ModuleFact[on.R, on.N],
					supported, tuple, member Fact,
				) {
					values := a.Have(
						"c takes its values in N",
						"∀u:(num → C). ∀y:C. c(u, y) ∈ N.carrier",
						BySets(supported, function_module.FunModuleDef))
					signs := comm_ring.AlternatingSignIn.Read(module.RingOn.Read(coefficients))
					signedFaces := a.Have(
						"so does each signed face value",
						"∀i:num. ∀y:C. alternating_sign(i + 1) • c(group_tuple_face(G, n, i, t), y) ∈ N.carrier",
						Derive(func(b *Argument) {
							i := b.FixAs[Nat]("i")
							y := b.FixAs[C]("y")
							face := b.TermAs[Fun[Nat, C]]("group_tuple_face(G, n, i, t)")
							b.Show(
								"a scalar times a value of c",
								By(values.At(face, y), signs.At(b.TermAs[Nat]("i + 1")), module.SmulIn.Read(coefficients)))
							_ = i
						}))
					faceIndices := a.TermAs[Set[Nat]]("{i:num | i ≤ n}")
					pointwise := a.Have(
						"the sum of the signed face cochains, read at x, is the sum of their values at x",
						"module_sum(fun_add(N.add), "+
							"    fun_zero(N.zero), "+
							"    {i:num | i ≤ n}, "+
							"    λi:num. λy:C. alternating_sign(i + 1) • c(group_tuple_face(G, n, i, t), y), "+
							"    x) = "+
							"module_sum(N.add, "+
							"    N.zero, "+
							"    {i:num | i ≤ n}, "+
							"    λi:num. alternating_sign(i + 1) • c(group_tuple_face(G, n, i, t), x))",
						By(
							signedFaces,
							num_segment.FiniteBelow.At(n),
							function_module.ModuleSumApply.Read(coefficients).At(
								faceIndices,
								a.TermAs[Fun2[Nat, C, B]](
									"λi:num. λy:C. alternating_sign(i + 1) • c(group_tuple_face(G, n, i, t), y)"),
								x)))
					a.Show(
						"on a tuple the coboundary is the translated first term plus the signed faces",
						Simp(
							Fwd(group_module.CoinducedActionDef),
							Fwd(GroupCoboundaryDef),
							Fwd(function_module.FunctionModuleDef),
							Fwd(function_module.FunAddDef),
							Fwd(function_module.FunSmulDef)),
						pointwise.Simp(Fwd(function_module.FunAddDef)),
						By(pointwise, member, tuple))
				})
			shiftSigns := ctx.Lemma(Statement{
				Binders: "∀R:ring_ops(A). ∀N:module_ops(A, B). ∀n:num. ∀b:B. ∀F:(num → B).",
				Hypotheses: []string{
					"module_on(R, N)",
					"b ∈ N.carrier",
					"∀i:num. F(i) ∈ N.carrier",
				},
				Conclusion: "module_sum(N.add, " +
					"    N.zero, " +
					"    {j:num | j ≤ n + 1}, " +
					"    λj:num. alternating_sign(j + 1) • family_cons(b, F, j)) = " +
					"-b + -module_sum(N.add, N.zero, {i:num | i ≤ n}, λi:num. alternating_sign(i + 1) • F(i))",
			},
				func(
					a *Argument,
					R *Expr[RingOps[A]],
					N *Expr[ModuleOps[A, B]],
					n *Expr[Nat],
					b *Expr[B],
					F *Arrow[Nat, B],
					coefficients module.ModuleFact[on.R, on.N],
					first, rest Fact,
				) {
					// b prepended to F reads b at 0 and F one place back after it.
					a.Do(Simp(Fwd(carrier.PrependEntries)))
					signs := comm_ring.AlternatingSignIn.Read(module.RingOn.Read(coefficients))
					prepended := a.TermAs[Fun[Nat, B]]("λj:num. alternating_sign(j + 1) • COND(j = 0, b, F(j - 1))")
					original := a.TermAs[Fun[Nat, B]]("λi:num. alternating_sign(i + 1) • F(i)")
					prependedIn := a.Have(
						"the signed terms of the longer sum lie in N",
						"∀j:num. j ≤ n + 1 ⇒ alternating_sign(j + 1) • COND(j = 0, b, F(j - 1)) ∈ N.carrier",
						Derive(func(c *Argument) {
							j := c.FixAs[Nat]("j")
							c.Assume()
							c.Show(
								"a sign times b or a value of F",
								By(
									first,
									rest.At(c.TermAs[Nat]("j - 1")),
									signs.At(c.TermAs[Nat]("j + 1")),
									module.SmulIn.Read(coefficients)))
							_ = j
						}))
					originalIn := a.Have(
						"and so do the signed terms of the shorter sum",
						"∀i:num. i ∈ {i:num | i ≤ n} ⇒ alternating_sign(i + 1) • F(i) ∈ N.carrier",
						Derive(func(c *Argument) {
							i := c.FixAs[Nat]("i")
							c.Assume()
							c.Show(
								"a sign times a value of F",
								By(rest.At(i), signs.At(c.TermAs[Nat]("i + 1")), module.SmulIn.Read(coefficients)))
						}))
					split := a.Have(
						"split off the first term, -b, and shift the rest back by one",
						"module_sum(N.add, "+
							"    N.zero, "+
							"    {j:num | j ≤ n + 1}, "+
							"    λj:num. alternating_sign(j + 1) • COND(j = 0, b, F(j - 1))) = "+
							"alternating_sign(1) • b + "+
							"module_sum(N.add, N.zero, {i:num | i ≤ n}, λi:num. alternating_sign(i + 1 + 1) • F(i))",
						Simp(Fwd(num_segment.Below)),
						ByArith(
							prependedIn,
							finite_sum.ModuleSumCongruence,
							finite_sum.ModuleSumSegmentFirst.Read(module.AddMonoidOn.Read(coefficients)).At(n, prepended)))
					negated := a.Have(
						"each later sign is the negative of the one before",
						Statement{
							Binders:    "∀i:num.",
							Hypotheses: []string{"i ∈ {i:num | i ≤ n}"},
							Conclusion: "alternating_sign(i + 1 + 1) • F(i) = -(alternating_sign(i + 1) • F(i))",
						},
						Derive(func(c *Argument) {
							i := c.FixAs[Nat]("i")
							c.Assume()
							next := c.Have(
								"the sign at i + 2 is minus the sign at i + 1",
								"alternating_sign(i + 1 + 1) = -alternating_sign(i + 1)",
								Simp(Rev(nat_arith.Add1), Fwd(group.AlternatingSignDef)),
								TrivialNormalized())
							c.Show(
								"pull the minus sign out of the scalar",
								By(next, rest.At(i), signs.At(c.TermAs[Nat]("i + 1")), module.NegSmul.Read(coefficients)))
						}))
					firstSign := a.Have(
						"the first sign is −1, so the first term is −b",
						"alternating_sign(1) • b = -b",
						Simp(Fwd(nat_arith.OneIsSucZero), Fwd(group.AlternatingSignDef)),
						By(first, module.NegOneSmul.Read(coefficients)))
					indices := a.TermAs[Set[Nat]]("{i:num | i ≤ n}")
					a.Show(
						"split off the first term, then pull the minus signs out of the sum",
						CalcEq(
							Leg(
								a.TermAs[B]("alternating_sign(1) • b + "+
									"module_sum(N.add, N.zero, {i:num | i ≤ n}, λi:num. alternating_sign(i + 1 + 1) • F(i))"),
								"the first term, and the shifted rest",
								By(split)),
							Leg(
								a.TermAs[B](
									"-b + module_sum(N.add, N.zero, {i:num | i ≤ n}, λi:num. -(alternating_sign(i + 1) • F(i)))"),
								"the first sign is −1, and each later sign negates the one before",
								By(
									firstSign,
									negated,
									finite_sum.ModuleSumCongruence.At(
										a.TermAs[Op[B]]("N.add"),
										a.TermAs[B]("N.zero"),
										indices,
										a.TermAs[Fun[Nat, B]]("λi:num. alternating_sign(i + 1 + 1) • F(i)"),
										a.TermAs[Fun[Nat, B]]("λi:num. -(alternating_sign(i + 1) • F(i))")))),
							FinalLeg(
								"a sum of negatives is the negative of the sum",
								By(
									originalIn,
									num_segment.FiniteBelow.At(n),
									finite_sum.ModuleSumNeg.Read(module.AddAbelianGroupOn.Read(coefficients)).At(indices, original))),
						))
				})
			contractionSupport := ctx.Lemma(Statement{
				Binders: "∀G:group_ops(C). ∀N:module_ops(A, B). ∀n:num. ∀c:((num → C) → C → B).",
				Hypotheses: []string{
					"N.zero ∈ N.carrier",
					"∀u:(num → C). c(u) ∈ fun_module(N.zero, N.carrier, G.carrier)",
				},
				Conclusion: "«contraction»(n, c) ∈ " +
					"fun_module(fun_zero⟨A:B, D:C⟩(N.zero), " +
					"    fun_module(N.zero, N.carrier, G.carrier), " +
					"    group_tuples(G, n))",
			},
				func(
					a *Argument,
					G *Expr[GroupOps[C]],
					N *Expr[ModuleOps[A, B]],
					n *Expr[Nat],
					c *Arrow2[Fun[Nat, C], C, B],
					zeroIn, supported Fact,
				) {
					values := a.Have(
						"c takes its values in N",
						"∀u:(num → C). ∀y:C. c(u, y) ∈ N.carrier",
						BySets(supported, function_module.FunModuleDef))
					a.Show(
						"the contraction takes its values in N, zero off G and off the tuples of degree n",
						Simp(Fwd(function_module.FunModuleDef), Fwd(function_module.FunZeroDef)),
						BySets(zeroIn, values))
				})
			zeroOutsideSupport := ctx.Lemma(Statement{
				Binders: "∀G:group_ops(C). " +
					"∀N:module_ops(A, B). " +
					"∀n:num. " +
					"∀c:((num → C) → C → B). " +
					"∀t:(num → C). " +
					"∀x:C.",
				Hypotheses: []string{
					"c ∈ fun_module(fun_zero(N.zero), fun_module(N.zero, N.carrier, G.carrier), group_tuples(G, n))",
					"¬(t ∈ group_tuples(G, n) ∧ x ∈ G.carrier)",
				},
				Conclusion: "c(t, x) = N.zero",
			},
				func(
					a *Argument,
					G *Expr[GroupOps[C]],
					N *Expr[ModuleOps[A, B]],
					n *Expr[Nat],
					c *Arrow2[Fun[Nat, C], C, B],
					t *Arrow[Nat, C],
					x *Expr[C],
					cochain, outside Fact,
				) {
					opened := a.Unfolded(cochain, function_module.FunModuleDef)
					a.Show(
						"off the tuples c is the zero function, and on a tuple its value is zero off G",
						BySets(opened, outside, function_module.FunModuleDef, function_module.FunZeroDef))
				})
			contractionIdentity := ctx.Lemma(Statement{
				Binders: "∀R:ring_ops(A). " +
					"∀G:group_ops(C). " +
					"∀N:module_ops(A, B). " +
					"∀n:num. " +
					"∀c:((num → C) → C → B). " +
					"∀t:(num → C). " +
					"∀x:C.",
				Hypotheses: []string{
					"group_on(G)",
					"module_on(R, N)",
					"∀u:(num → C). c(u) ∈ fun_module(N.zero, N.carrier, G.carrier)",
					"t ∈ group_tuples(G, n + 1)",
					"x ∈ G.carrier",
				},
				Conclusion: "«coboundary»(n, «contraction»(n, c), t, x) + " +
					"«coboundary»(n + 1, c, family_cons(x, t), G.one) = " +
					"c(t, x)",
			},
				func(
					a *Argument,
					R *Expr[RingOps[A]],
					G *Expr[GroupOps[C]],
					N *Expr[ModuleOps[A, B]],
					n *Expr[Nat],
					c *Arrow2[Fun[Nat, C], C, B],
					t *Arrow[Nat, C],
					x *Expr[C],
					grp group.GroupFact[on.G],
					coefficients module.ModuleFact[on.R, on.N],
					supported, tuple, member Fact,
				) {
					additive := module.AddGroupOn.Read(coefficients)
					zeroIn := group.OneIn.Read(additive)
					signs := comm_ring.AlternatingSignIn.Read(module.RingOn.Read(coefficients))
					values := a.Have(
						"c takes its values in N",
						"∀u:(num → C). ∀y:C. c(u, y) ∈ N.carrier",
						BySets(supported, function_module.FunModuleDef))
					contracted := a.Have(
						"the contraction of c is a cochain of degree n",
						"«contraction»(n, c) ∈ "+
							"fun_module(fun_zero⟨A:B, D:C⟩(N.zero), "+
							"    fun_module(N.zero, N.carrier, G.carrier), "+
							"    group_tuples(G, n))",
						By(zeroIn, supported, At(contractionSupport, G, N, n, c)))
					lowered := a.Have(
						"so its values lie in the coinduced module",
						"∀u:(num → C). «contraction»(n, c, u) ∈ fun_module(N.zero, N.carrier, G.carrier)",
						BySets(
							contracted,
							function_module.FunModuleDef.At(
								a.TermAs[Fun[C, B]]("fun_zero(N.zero)"),
								a.TermAs[Set[Fun[C, B]]]("fun_module(N.zero, N.carrier, G.carrier)"),
								a.TermAs[Set[Fun[Nat, C]]]("group_tuples(G, n)"))))
					parts := a.Conjuncts(
						GroupPremises(tuple, GroupTupleHeadTail.At(G, n, t)),
						"t(0) lies in G",
						"and the tail of t is a tuple of degree n")
					headIn, tailTuple := parts[0], parts[1]
					translated := a.Have(
						"x · t(0) lies in G",
						"x * t(0) ∈ G.carrier",
						By(member, headIn, group.MulIn.Read(grp)))
					faceTuples := a.Have(
						"each face of t is a tuple of degree n",
						"∀i:num. i ≤ n ⇒ group_tuple_face(G, n, i, t) ∈ group_tuples(G, n)",
						Derive(func(b *Argument) {
							i := b.FixAs[Nat]("i")
							b.Show(
								"a face of an (n + 1)-tuple",
								By(grp, tuple, GroupTupleFaceIn.At(G, n, i, t)))
						}))
					faceIndices := a.TermAs[Set[Nat]]("{i:num | i ≤ n}")
					agree := a.Have(
						"at a face of t and at x, the contraction is c at x prepended to the face",
						Statement{
							Binders:    "∀i:num.",
							Hypotheses: []string{"i ∈ {i:num | i ≤ n}"},
							Conclusion: "alternating_sign(i + 1) • «contraction»(n, c, group_tuple_face(G, n, i, t), x) = " +
								"alternating_sign(i + 1) • c(family_cons(x, group_tuple_face(G, n, i, t)), G.one)",
						},
						Derive(func(b *Argument) {
							i := b.FixAs[Nat]("i")
							inRange := b.Assume()
							bounded := b.Have(
								"i is at most n",
								"i ≤ n",
								BySets(inRange))
							b.Show(
								"the face is a tuple of degree n, and x lies in G",
								By(bounded, member, faceTuples.At(i)))
						}))
					contractedFaces := a.Have(
						"so the signed sum of the contraction over the faces is the sum of the faces",
						"module_sum(N.add, "+
							"    N.zero, "+
							"    {i:num | i ≤ n}, "+
							"    λi:num. alternating_sign(i + 1) • «contraction»(n, c, group_tuple_face(G, n, i, t), x)) = "+
							"«faces»(n, c, t, x)",
						By(
							agree,
							finite_sum.ModuleSumCongruence.At(
								a.TermAs[Op[B]]("N.add"),
								a.TermAs[B]("N.zero"),
								faceIndices,
								a.TermAs[Fun[Nat, B]](
									"λi:num. alternating_sign(i + 1) • «contraction»(n, c, group_tuple_face(G, n, i, t), x)"),
								a.TermAs[Fun[Nat, B]](
									"λi:num. alternating_sign(i + 1) • c(family_cons(x, group_tuple_face(G, n, i, t)), G.one)"))))
					coboundaryOfContraction := a.Have(
						"the coboundary of the contraction at (t, x) is the head term plus the signed faces",
						"«coboundary»(n, «contraction»(n, c), t, x) = «head»(c, t, x) + «faces»(n, c, t, x)",
						By(
							contractedFaces,
							translated,
							tailTuple,
							At(evaluateCoboundary, R, G, N, n, a.TermAs[Fun2[Fun[Nat, C], C, B]]("«contraction»(n, c)"), t, x),
							coefficients,
							lowered,
							tuple,
							member))
					prepended := a.TermAs[Fun[Nat, C]]("family_cons(x, t)")
					longer := a.Have(
						"x prepended to t is a tuple of degree n + 2",
						"family_cons(x, t) ∈ group_tuples(G, n + 1 + 1)",
						By(tuple, member, GroupTuplePrepend.At(G, a.TermAs[Nat]("n + 1"), x, t)))
					facesOfPrepended := a.Have(
						"its faces are the head face, then x prepended to the faces of t",
						"∀j:num. "+
							"    alternating_sign(j + 1) • c(group_tuple_face(G, n + 1, j, family_cons(x, t)), G.one) = "+
							"    alternating_sign(j + 1) • "+
							"    family_cons(«head»(c, t, x), "+
							"        λi:num. c(family_cons(x, group_tuple_face(G, n, i, t)), G.one), "+
							"        j)",
						Derive(func(b *Argument) {
							j := b.FixAs[Nat]("j")
							entry := carrier.PrependEntries.At(
								b.TermAs[B]("«head»(c, t, x)"),
								b.TermAs[Fun[Nat, B]]("λi:num. c(family_cons(x, group_tuple_face(G, n, i, t)), G.one)"),
								j)
							b.Cases(b.Term("j = 0"))
							b.When(
								"the face at 0 multiplies x into t(0)",
								func(d *Argument, zero Fact) {
									d.Show(
										"by the first face of a prepended tuple",
										By(zero, entry, At(firstFaceOfPrepend, G, n, t, x)))
								})
							b.Otherwise(
								"a later face keeps x in front of a face of t",
								func(d *Argument, positive Fact) {
									successor := d.Have(
										"j is (j − 1) + 1",
										"j - 1 + 1 = j",
										ByArith(positive))
									d.Show(
										"by the later faces of a prepended tuple",
										By(positive, successor, entry, At(laterFaceOfPrepend, G, n, d.TermAs[Nat]("j - 1"), t, x)))
								})
						}))
					headIn2 := a.Have(
						"the head term lies in N",
						"«head»(c, t, x) ∈ N.carrier",
						By(values))
					facesIn := a.Have(
						"and so does each value at x prepended to a face",
						"∀i:num. c(family_cons(x, group_tuple_face(G, n, i, t)), G.one) ∈ N.carrier",
						By(values))
					contractionOfCoboundary := a.Have(
						"the contraction of the coboundary at (t, x) is c(t, x) minus the head term and the signed faces",
						"«coboundary»(n + 1, c, family_cons(x, t), G.one) = "+
							"c(t, x) + (-«head»(c, t, x) + -«faces»(n, c, t, x))",
						By(
							datatype_universe.FamilyCons,
							carrier.TailOfPrepend.At(x, t),
							facesOfPrepended,
							longer,
							group.OneIn.Read(grp),
							group.LeftIdentityOn.Read(grp),
							member,
							coefficients,
							supported,
							finite_sum.ModuleSumCongruence,
							At(evaluateCoboundary, R, G, N, a.TermAs[Nat]("n + 1"), c, prepended, a.TermAs[C]("G.one")),
							At(
								shiftSigns,
								R,
								N,
								n,
								a.TermAs[B]("«head»(c, t, x)"),
								a.TermAs[Fun[Nat, B]]("λi:num. c(family_cons(x, group_tuple_face(G, n, i, t)), G.one)")),
							headIn2,
							facesIn))
					signedFacesIn := a.Have(
						"the signed faces sum to a member of N",
						"«faces»(n, c, t, x) ∈ N.carrier",
						By(
							facesIn,
							signs,
							num_segment.FiniteBelow.At(n),
							module.SmulIn.Read(coefficients),
							module.ModuleSumIn.Read(coefficients).At(
								faceIndices,
								a.TermAs[Fun[Nat, B]](
									"λi:num. alternating_sign(i + 1) • c(family_cons(x, group_tuple_face(G, n, i, t)), G.one)"))))
					a.Do(coboundaryOfContraction.Rw(), contractionOfCoboundary.Rw())
					a.Show(
						"the head term and the signed faces cancel, leaving c(t, x)",
						ByChase(Depth(0), coefficients, headIn2, signedFacesIn, values.At(t, x)))
				})
			return ctx.Theorem(headline, func(
				a *Argument,
				R *Expr[RingOps[A]],
				G *Expr[GroupOps[C]],
				N *Expr[ModuleOps[A, B]],
				grp group.GroupFact[on.G],
				coefficients module.ModuleFact[on.R, on.N],
			) {
				type Cochain = Fun[Fun[Nat, C], Fun[C, B]]
				additive := module.AddGroupOn.Read(coefficients)
				zeroIn := group.OneIn.Read(additive)
				action := a.TermAs[Fun2[C, Fun[C, B], Fun[C, B]]]("coinduced_action(G, N)")
				functions := a.TermAs[ModuleOps[A, Fun[C, B]]]("function_module(N, G.carrier)")
				contraction := a.TermAs[Fun2[Nat, Cochain, Cochain]]("«contraction»")
				groupModule := a.Have(
					"right translation makes the functions on G a module of G",
					"group_module(R, G, function_module(N, G.carrier), coinduced_action(G, N))",
					By(grp, coefficients, At(coinducedModule, R, G, N)))
				complex := a.Have(
					"its cochains form a complex",
					"cochain_complex(R, «cochains»)",
					By(groupModule, GroupCochainComplex.At(R, G, functions, action)))
				terms := a.Have(
					"a cochain of degree n is a function on the n-tuples with values in the coinduced module",
					"∀n:num. "+
						"    «cochains».terms(n) = "+
						"    fun_module(fun_zero⟨A:B, D:C⟩(N.zero), "+
						"        fun_module(N.zero, N.carrier, G.carrier), "+
						"        group_tuples(G, n))",
					Simp(
						Fwd(GroupCochainComplexDef),
						Fwd(chain_complex.ComplexTermsDef),
						Fwd(function_module.FunctionModuleDef),
						Fwd(module_record.ModCarrierDef),
						Fwd(module_record.ModZeroDef)),
					Basic())
				differential := a.Have(
					"the coboundary of the complex is the inhomogeneous coboundary",
					"∀n:num. «cochains».d(n) = «coboundary»(n)",
					Simp(Fwd(GroupCochainComplexDef), Fwd(chain_complex.ComplexDifferentialDef)),
					Basic())
				pointwiseAddition := a.Have(
					"the coinduced module adds functions pointwise",
					"function_module(N, G.carrier).add = fun_add(N.add)",
					Simp(Fwd(function_module.FunctionModuleDef), Fwd(module_record.ModAddDef)),
					Basic())
				cochainValues := a.Have(
					"a cochain of degree n + 1 takes its values in the coinduced module",
					Statement{
						Binders:    "∀n:num. ∀c:((num → C) → C → B).",
						Hypotheses: []string{"c ∈ «cochains».terms(n + 1)"},
						Conclusion: "∀u:(num → C). c(u) ∈ fun_module(N.zero, N.carrier, G.carrier)",
					},
					Derive(func(b *Argument) {
						b.FixAs[Nat]("n")
						b.FixAs[Cochain]("c")
						cochain := b.Assume()
						b.Show(
							"the values of a function on the tuples in the coinduced module",
							BySets(
								cochain,
								function_module.FunModuleDef.At(
									b.TermAs[Fun[C, B]]("fun_zero(N.zero)"),
									b.TermAs[Set[Fun[C, B]]]("fun_module(N.zero, N.carrier, G.carrier)"),
									b.TermAs[Set[Fun[Nat, C]]]("group_tuples(G, n + 1)"))))
					}))
				lowers := a.Have(
					"the contraction lowers the degree by one",
					Statement{
						Binders:    "∀n:num. ∀c:((num → C) → C → B).",
						Hypotheses: []string{"c ∈ «cochains».terms(n + 1)"},
						Conclusion: "«contraction»(n, c) ∈ «cochains».terms(n)",
					},
					Derive(func(b *Argument) {
						n := b.FixAs[Nat]("n")
						c := b.FixAs[Cochain]("c")
						cochain := b.Assume()
						values := GroupPremises(cochain, cochainValues.At(n, c))
						b.Show(
							"the contraction of a cochain with values in the coinduced module",
							By(terms, zeroIn, values, At(contractionSupport, G, N, n, c)))
					}))
				keepsZero := a.Have(
					"the contraction of the zero cochain is zero",
					"∀n:num. «contraction»(n, «cochains».zero) = «cochains».zero",
					Derive(func(b *Argument) {
						b.FixAs[Nat]("n")
						b.Show(
							"both are zero at every tuple and point",
							Simp(
								Fwd(GroupCochainComplexDef),
								Fwd(chain_complex.ComplexZeroDef),
								Fwd(function_module.FunctionModuleDef),
								Fwd(module_record.ModZeroDef),
								Fwd(function_module.FunZeroDef)),
							Basic())
					}))
				homotopy := a.Have(
					"d ∘ h + h ∘ d is the identity on the cochains of positive degree",
					Statement{
						Binders:    "∀n:num. ∀c:((num → C) → C → B).",
						Hypotheses: []string{"c ∈ «cochains».terms(n + 1)"},
						Conclusion: "«cochains».add(«cochains».d(n)(«contraction»(n, c)), " +
							"    «contraction»(n + 1, «cochains».d(n + 1)(c))) = " +
							"c",
					},
					Derive(func(b *Argument) {
						n := b.FixAs[Nat]("n")
						c := b.FixAs[Cochain]("c")
						cochain := b.Assume()
						values := GroupPremises(cochain, cochainValues.At(n, c))
						contracted := b.TermAs[Cochain]("«contraction»(n, c)")
						image := b.Have(
							"the coboundary of the contraction is a cochain of degree n + 1",
							"«coboundary»(n, «contraction»(n, c)) ∈ "+
								"fun_module(fun_zero⟨A:B, D:C⟩(N.zero), "+
								"    fun_module(N.zero, N.carrier, G.carrier), "+
								"    group_tuples(G, n + 1))",
							By(
								cochain,
								lowers.At(n, c),
								terms,
								differential,
								cochain_complex.CochainCoboundaryIn.Read(complex).At(n, contracted)))
						b.Do(
							Simp(
								Fwd(GroupCochainComplexDef),
								Fwd(chain_complex.ComplexAddDef),
								Fwd(chain_complex.ComplexDifferentialDef),
								Fwd(pointwiseAddition)))
						t := b.FixAs[Fun[Nat, C]]("t")
						x := b.FixAs[C]("x")
						b.Cases(b.Term("t ∈ group_tuples(G, n + 1) ∧ x ∈ G.carrier"))
						b.When(
							"on the tuples and on G, by the pointwise identity",
							func(d *Argument, active Fact) {
								d.Show(
									"d(h(c)) + h(d(c)) = c at (t, x)",
									Simp(Fwd(function_module.FunAddDef)),
									By(grp, coefficients, values, active, At(contractionIdentity, R, G, N, n, c, t, x)))
							})
						b.Otherwise(
							"off the tuples or off G, every term is zero",
							func(d *Argument, inactive Fact) {
								nextDegree := d.TermAs[Nat]("n + 1")
								d.Show(
									"zero plus zero is zero",
									Simp(Fwd(function_module.FunAddDef)),
									By(
										inactive,
										image,
										cochain,
										terms,
										zeroIn,
										group.RightIdentityOn.Read(additive),
										At(zeroOutsideSupport, G, N, nextDegree, c, t, x),
										At(
											zeroOutsideSupport,
											G,
											N,
											nextDegree,
											d.TermAs[Cochain]("«coboundary»(n, «contraction»(n, c))"),
											t,
											x)))
							})
					}))
				vanishing := a.Have(
					"so every cocycle of positive degree is a coboundary",
					"∀n:num. 0 < n ⇒ cocycles(«cochains», n) = coboundaries(«cochains», n)",
					Derive(func(b *Argument) {
						degree := b.FixAs[Nat]("n")
						positive := b.Assume()
						nonzero := b.Have(
							"a positive degree is not zero",
							"n ≠ 0",
							ByArith(positive))
						m, successor := b.ObtainAs[Nat](
							"so it is m + 1 for some m",
							"∃m:num. n = m + 1",
							By(nonzero, nat_arith.NonzeroIsSucc.At(degree)))
						b.Show(
							"by the contracting homotopy in degree m + 1",
							By(
								successor,
								lowers.At(m),
								keepsZero.At(b.TermAs[Nat]("m + 1")),
								homotopy.At(m),
								b.Unfolded(
									cochain_complex.ContractingHomotopyAcyclic.Read(complex).At(contraction, m),
									cochain_complex.CochainExactAtDef)))
					}))
				a.Show(
					"the coinduced module, and its vanishing cohomology",
					By(groupModule, vanishing))
			})
		}),
	Reading: "The coinduced module is function_module(N, G.carrier): all functions on the type of " +
		"G with values in N and zero off the carrier of G; degree zero, the invariants, is left out.",
})}

// CoinducedEmbedding — a module M of G embeds in its coinduced module by
// x ↦ (t ↦ t·x on G, zero off G): the map is linear, as each t acts
// linearly, commutes with the actions, and is one-to-one, as its value at
// the identity is x.
var CoinducedEmbedding = coinducedEmbeddingThm{family.Add(registry.ProofEntry{
	Name: "CoinducedEmbedding",
	Key:  "prop_852157ed0685acef",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). ∀G:group_ops(C). ∀M:module_ops(A, B). ∀act:(C → B → B).",
		Hypotheses: []string{
			"group_module(R, G, M, act)",
		},
		Conclusion: "group_module_homomorphism(R, " +
			"    G, " +
			"    M, " +
			"    act, " +
			"    function_module(M, G.carrier), " +
			"    coinduced_action(G, M), " +
			"    «embed») ∧ " +
			"injective_on(M.carrier, «embed»)",
		Abbrev: Abbrev{
			{Name: "embed", Text: "λx:B. λt:C. COND(t ∈ G.carrier, act(t, x), M.zero)"},
		},
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		G *Expr[GroupOps[C]],
		M *Expr[ModuleOps[A, B]],
		act *Arrow2[C, B, B],
		given Fact,
	) {
		coefficients := group_module.GroupModuleModule.Read(given)
		action := group_module.GroupModuleAction.Read(given)
		grp := group_action.ActingGroup.Read(action)
		X := a.TermAs[Set[B]]("M.carrier")
		support := a.TermAs[Set[C]]("G.carrier")
		coinducedModule := a.Have(
			"the coinduced module is a module of G",
			"group_module(R, G, function_module(M, G.carrier), coinduced_action(G, M))",
			By(grp, coefficients, CoinducedAcyclic.At(R, G, M)))
		linear := a.Have(
			"the embedding is linear: each t of G acts linearly",
			"module_homomorphism(R, M, function_module(M, G.carrier), «embed»)",
			By(
				coefficients,
				group_module.GroupModuleLinear.Read(given),
				function_module.PaddedFamilyHom.At(R, M, M, support, act)))
		equivariant := a.Have(
			"the embedding carries g·x to the translate of the embedding of x by g",
			Statement{
				Binders:    "∀g:C. ∀x:B.",
				Hypotheses: []string{"g ∈ G.carrier", "x ∈ M.carrier"},
				Conclusion: "«embed»(act(g, x)) = coinduced_action(G, M, g, «embed»(x))",
			},
			Derive(func(b *Argument) {
				g := b.FixAs[C]("g")
				x := b.FixAs[B]("x")
				members := b.Assume()
				b.Do(Funext())
				p := b.FixAs[C]("p")
				b.Do(Simp(Fwd(group_module.CoinducedActionDef)))
				b.Cases(b.Term("p ∈ G.carrier"))
				b.When(
					"on G, p · (g · x) = (p g) · x, and p g lies in G",
					func(c *Argument, inG Fact) {
						c.Show(
							"acting by p g is acting by g, then p",
							By(inG, members, group.MulIn.Read(grp), group_action.ActMul.At(G, X, act, p, g, x), action))
					})
				b.Otherwise(
					"off G both sides are zero",
					func(c *Argument, offG Fact) {
						c.Show(
							"zero",
							By(offG))
					})
			}))
		injective := a.Have(
			"the embedding is one-to-one: its value at the identity is x",
			"injective_on(M.carrier, «embed»)",
			Unfold(functions.InjectiveOnDef),
			Derive(func(b *Argument) {
				x := b.FixAs[B]("x")
				y := b.FixAs[B]("y")
				members := b.Assume()
				one := b.Have(
					"the identity lies in G",
					"G.one ∈ G.carrier",
					By(group.OneIn.Read(grp)))
				b.Show(
					"read both embeddings at the identity",
					By(
						members,
						one,
						group_action.ActOne.At(G, X, act, x),
						group_action.ActOne.At(G, X, act, y),
						action))
			}))
		homomorphism := a.Have(
			"the embedding is a homomorphism of modules of G",
			"group_module_homomorphism(R, "+
				"    G, "+
				"    M, "+
				"    act, "+
				"    function_module(M, G.carrier), "+
				"    coinduced_action(G, M), "+
				"    «embed»)",
			group_module.GroupModuleHomomorphismDef.Intro(
				Case(
					"M is a module of G",
					By(given)),
				Case(
					"and so is its coinduced module",
					By(coinducedModule)),
				Case(
					"the embedding is linear",
					By(linear)),
				Case(
					"and commutes with the actions",
					By(equivariant)),
			))
		a.Show(
			"a one-to-one homomorphism of modules of G",
			By(homomorphism, injective))
	}),
})}

// CoinducedAugmentationEquivariant — for a finite group G, the
// augmentation ε(p) = Σ_{x ∈ G} x⁻¹·p(x) is a homomorphism of modules of G
// from the coinduced module onto M: each of its terms is evaluation at x
// followed by x⁻¹, right translation by g is absorbed by reindexing the
// sum, and a function supported at the identity has its value there as
// augmentation.
var CoinducedAugmentationEquivariant = coinducedAugmentationEquivariantThm{family.Add(registry.ProofEntry{
	Name: "CoinducedAugmentationEquivariant",
	Key:  "prop_390591bd8b1195c8",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). ∀G:group_ops(C). ∀M:module_ops(A, B). ∀act:(C → B → B).",
		Hypotheses: []string{
			"group_module(R, G, M, act)",
			"finite(G.carrier)",
		},
		Conclusion: "group_module_homomorphism(R, " +
			"    G, " +
			"    function_module(M, G.carrier), " +
			"    coinduced_action(G, M), " +
			"    M, " +
			"    act, " +
			"    «augmentation») ∧ " +
			"image(«augmentation», function_module(M, G.carrier).carrier) = M.carrier",
		Abbrev: Abbrev{
			{Name: "pointMass", Text: "λm:B. λy:C. COND(y = G.one, m, M.zero)"},
		},
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		G *Expr[GroupOps[C]],
		M *Expr[ModuleOps[A, B]],
		act *Arrow2[C, B, B],
		acted, finite Fact,
	) {
		coefficients := group_module.GroupModuleModule.Read(acted)
		action := group_module.GroupModuleAction.Read(acted)
		grp := group_action.ActingGroup.Read(action)
		carrier := a.TermAs[Set[C]]("G.carrier")
		space := a.TermAs[ModuleOps[A, Fun[C, B]]]("function_module(M, G.carrier)")
		augmentation := a.TermAs[Fun[Fun[C, B], B]]("«augmentation»")
		coinduced := a.Have(
			"the coinduced action makes the functions on G a module of G",
			"group_module(R, G, function_module(M, G.carrier), coinduced_action(G, M))",
			By(coefficients, grp, CoinducedAcyclic))
		terms := a.Have(
			"each term p ↦ x⁻¹·p(x) is evaluation at x followed by x⁻¹",
			Statement{
				Binders: "∀x:C.",
				Hypotheses: []string{
					"x ∈ G.carrier",
				},
				Conclusion: "module_homomorphism(R, " +
					"    function_module(M, G.carrier), " +
					"    M, " +
					"    λp:(C → B). act(G.inv(x), p(x)))",
			},
			Derive(func(b *Argument) {
				x := b.FixAs[C]("x")
				xIn := b.Assume()
				b.Show(
					"a composite of linear maps is linear",
					By(
						xIn,
						coefficients,
						function_module.FunctionModuleEvaluation.At(R, M, carrier, x),
						At(group_module.GroupModuleLinear.Read(acted), b.TermAs[C]("G.inv(x)")),
						group.InvIn.Read(grp),
						module_homomorphism.HomCompose.At(
							R,
							space,
							M,
							M,
							b.TermAs[Fun[Fun[C, B], B]]("λp:(C → B). p(x)"),
							b.TermAs[Fun[B, B]]("act(G.inv(x))")),
						functions.ComposeApply))
			}))
		linear := a.Have(
			"so ε, a finite sum of linear maps, is linear",
			"module_homomorphism(R, function_module(M, G.carrier), M, «augmentation»)",
			By(
				finite,
				terms,
				coefficients,
				function_module.FunModuleOn,
				module_homomorphism.HomFiniteSum.At(
					R,
					space,
					M,
					carrier,
					a.TermAs[Fun2[C, Fun[C, B], B]]("λx:C. λp:(C → B). act(G.inv(x), p(x))"))))
		equivariant := a.Have(
			"right translation by g is absorbed by reindexing the sum",
			Statement{
				Binders:    "∀g:C. ∀p:(C → B).",
				Hypotheses: []string{"g ∈ G.carrier", "p ∈ function_module(M, G.carrier).carrier"},
				Conclusion: "«augmentation»(coinduced_action(G, M, g, p)) = act(g, «augmentation»(p))",
			},
			Derive(func(b *Argument) {
				g := b.FixAs[C]("g")
				p := b.FixAs[Fun[C, B]]("p")
				given := b.Assume()
				pointwise := b.Have(
					"x⁻¹·p(x g) is g·((x g)⁻¹·p(x g)), as g (x g)⁻¹ = x⁻¹",
					Statement{
						Binders: "∀x:C.",
						Hypotheses: []string{
							"x ∈ G.carrier",
						},
						Conclusion: "act(G.inv(x), coinduced_action(G, M, g, p, x)) = act(g, act(G.inv(x * g), p(x * g)))",
					},
					Derive(func(c *Argument) {
						x := c.FixAs[C]("x")
						xIn := c.Assume()
						xg := c.TermAs[C]("x * g")
						c.Show(
							"the action of a product is the composite of the actions",
							By(
								xIn,
								given,
								group_module.CoinducedActionDef,
								action,
								group_action.ActMul.At(
									G, c.TermAs[Set[B]]("M.carrier"), act, g, c.TermAs[C]("G.inv(x * g)"), c.TermAs[B]("p(x * g)")),
								At(group.InvMulOn.Read(grp), x, g),
								At(group.MulInvCancelLeftOn.Read(grp), g, c.TermAs[C]("G.inv(x)")),
								group.MulIn.Read(grp),
								group.InvIn.Read(grp),
								function_module.FunctionModuleValueIn.At(M, carrier, p, xg)))
					}))
				values := b.Have(
					"the terms lie in M",
					"∀x:C. x ∈ G.carrier ⇒ act(G.inv(x), p(x)) ∈ M.carrier ∧ act(g, act(G.inv(x), p(x))) ∈ M.carrier",
					By(
						given,
						action,
						group_action.ActIn,
						group.InvIn.Read(grp),
						At(function_module.FunctionModuleValueIn, M, carrier, p)))
				b.Show(
					"so ε(p(· g)) is the sum of g·(x⁻¹·p(x)) reindexed by x ↦ x g, from which g comes out",
					By(
						finite,
						pointwise,
						values,
						given,
						finite_sum.ModuleSumCongruence.At(
							b.TermAs[Op[B]]("M.add"),
							b.TermAs[B]("M.zero"),
							carrier,
							b.TermAs[Fun[C, B]]("λx:C. act(G.inv(x), coinduced_action(G, M, g, p, x))"),
							b.TermAs[Fun[C, B]]("λx:C. act(g, act(G.inv(x * g), p(x * g)))")),
						finite_sum.ModuleSumRightTranslation.Read(module.AddMonoidOn.Read(coefficients)).At(
							G, g, b.TermAs[Fun[C, B]]("λx:C. act(g, act(G.inv(x), p(x)))")),
						module_homomorphism.HomSum.At(
							R,
							M,
							M,
							b.TermAs[Fun[B, B]]("act(g)"),
							carrier,
							b.TermAs[Fun[C, B]]("λx:C. act(G.inv(x), p(x))")),
						coefficients,
						At(group_module.GroupModuleLinear.Read(acted), g),
						grp))
			}))
		pointMass := a.Have(
			"a function supported at the identity lies in the "+
				"coinduced module, with its value there as augmentation",
			Statement{
				Binders: "∀m:B.",
				Hypotheses: []string{
					"m ∈ M.carrier",
				},
				Conclusion: "«pointMass»(m) ∈ function_module(M, G.carrier).carrier ∧ " +
					"«augmentation»(«pointMass»(m)) = m",
			},
			Derive(func(b *Argument) {
				b.FixAs[B]("m")
				mIn := b.Assume()
				one := group.OneIn.Read(grp)
				member := b.Have(
					"it takes its values in M and vanishes off G, where the identity lies",
					"«pointMass»(m) ∈ function_module(M, G.carrier).carrier",
					Simp(Fwd(function_module.FunctionModuleDef), Fwd(function_module.FunModuleDef)),
					BySets(mIn, one, group.OneIn.Read(module.AddGroupOn.Read(coefficients))))
				values := b.Have(
					"its terms lie in M",
					"∀y:C. y ∈ G.carrier ⇒ act(G.inv(y), «pointMass»(m, y)) ∈ M.carrier",
					Derive(func(c *Argument) {
						y := c.FixAs[C]("y")
						yIn := c.Assume()
						c.Show(
							"y⁻¹ lies in G and acts on M, where the value lies",
							By(
								yIn,
								member,
								action,
								At(group.InvIn.Read(grp), y),
								function_module.FunctionModuleValueIn.At(M, carrier, c.TermAs[Fun[C, B]]("«pointMass»(m)"), y),
								group_action.ActIn.At(
									G,
									c.TermAs[Set[B]]("M.carrier"),
									act,
									c.TermAs[C]("G.inv(y)"),
									c.TermAs[B]("«pointMass»(m, y)"))))
					}))
				off := b.Have(
					"away from the identity the terms vanish",
					"∀y:C. y ∈ G.carrier ∧ y ≠ G.one ⇒ act(G.inv(y), «pointMass»(m, y)) = M.zero",
					By(module_homomorphism.HomZero, group_module.GroupModuleLinear.Read(acted), group.InvIn.Read(grp)))
				at := b.Have(
					"at the identity the term is m",
					"act(G.inv(G.one), «pointMass»(m, G.one)) = m",
					By(Normalized, mIn, group.InvOneOn.Read(grp), group_action.ActOne.Read(action)))
				b.Show(
					"so the augmentation is the one term at the identity",
					By(
						member,
						values,
						off,
						at,
						one,
						finite,
						finite_sum.ModuleSumAtOneIndex.Read(module.AddMonoidOn.Read(coefficients)).At(
							carrier,
							b.TermAs[C]("G.one"),
							b.TermAs[Fun[C, B]]("λy:C. act(G.inv(y), «pointMass»(m, y))"))))
			}))
		into := a.Have(
			"ε takes the coinduced module into M",
			"image(«augmentation», function_module(M, G.carrier).carrier) ⊆ M.carrier",
			By(set_image.ImageSubsetIff, module_homomorphism.HomIn.Read(linear)))
		section := a.Have(
			"and the functions supported at the identity into the coinduced module",
			"image(«pointMass», M.carrier) ⊆ function_module(M, G.carrier).carrier",
			By(set_image.ImageSubsetIff, pointMass))
		a.Show(
			"so ε is a homomorphism of modules of G onto M",
			SplitConj(
				Case(
					"ε is linear and commutes with the actions",
					By(acted, coinduced, linear, equivariant, group_module.GroupModuleHomomorphismDef)),
				Case(
					"every member of M is the augmentation of a function supported at the identity",
					By(
						into,
						section,
						pointMass,
						set_image.ImageEqOfSection.At(
							augmentation,
							a.TermAs[Fun2[B, C, B]]("«pointMass»"),
							a.TermAs[Set[B]]("M.carrier"),
							a.TermAs[Set[Fun[C, B]]]("function_module(M, G.carrier).carrier"))))))
	}),
})}

// CoinducedAugmentationSequence — for a finite group G, the kernel K of the
// augmentation of the coinduced module F is a module of G, and the cochains
// of 0 → K → F → M → 0 form a short exact sequence of complexes: the
// augmentation is a homomorphism of modules of G onto M
// (CoinducedAugmentationEquivariant), whose kernel kernelSequence takes.
var CoinducedAugmentationSequence = coinducedAugmentationSequenceThm{family.Add(registry.ProofEntry{
	Name: "CoinducedAugmentationSequence",
	Key:  "prop_be3ac5221d311160",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). ∀G:group_ops(C). ∀M:module_ops(A, B). ∀act:(C → B → B).",
		Hypotheses: []string{
			"group_module(R, G, M, act)",
			"finite(G.carrier)",
		},
		Conclusion: "group_module(R, G, «kernel», coinduced_action(G, M)) ∧ " +
			"short_exact_cochain_complexes(R, " +
			"    «kernelCochains», " +
			"    «coinducedCochains», " +
			"    group_cochain_complex(R, G, M, act), " +
			"    λn:num. λc:((num → C) → C → B). λt:(num → C). c(t), " +
			"    λn:num. λc:((num → C) → C → B). λt:(num → C). «augmentation»(c(t)))",
		Abbrev: Abbrev{
			{Name: "kernel", Text: "restrict_module(function_module(M, G.carrier), " +
				"    group_kernel(M.zero, function_module(M, G.carrier).carrier, «augmentation»))"},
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
	) {
		augmentation := a.Conjuncts(
			GroupPremises(acted, finite, At(CoinducedAugmentationEquivariant, R, G, M, act)),
			"ε is a homomorphism of modules of G",
			"onto M")
		a.Show(
			"so its kernel is a module of G, and 0 → K → F → M → 0 is short exact on cochains",
			By(
				augmentation[0],
				augmentation[1],
				At(kernelSequence, R, G,
					a.TermAs[ModuleOps[A, Fun[C, B]]]("function_module(M, G.carrier)"),
					a.TermAs[Fun3[C, Fun[C, B], C, B]]("coinduced_action(G, M)"),
					M,
					act,
					a.TermAs[Fun[Fun[C, B], B]]("«augmentation»"))))
	}),
})}

// CoinducedInvariantConstants — the functions on G invariant under the
// coinduced action are the constants on G: p(x) = p(1 · x) = p(1), and a
// constant is unchanged by right translation within G. Taking constants is
// linear and one-to-one, its value at 1 recovering the constant.
var CoinducedInvariantConstants = coinducedInvariantConstantsThm{family.Add(registry.ProofEntry{
	Name: "CoinducedInvariantConstants",
	Key:  "prop_6933e40b4b269d63",
	Build: family.Theorem(Statement{
		Binders:    "∀R:ring_ops(A). ∀G:group_ops(C). ∀M:module_ops(A, B). ∀act:(C → B → B).",
		Hypotheses: []string{"group_module(R, G, M, act)"},
		Conclusion: "group_invariants(G, " +
			"    function_module(M, G.carrier).carrier, " +
			"    coinduced_action(G, M)) = " +
			"image(«constant», M.carrier) ∧ " +
			"module_homomorphism(R, M, function_module(M, G.carrier), «constant») ∧ " +
			"injective_on(M.carrier, «constant»)",
		Abbrev: Abbrev{{Name: "constant", Text: "λm:B. λx:C. COND(x ∈ G.carrier, m, M.zero)"}},
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		G *Expr[GroupOps[C]],
		M *Expr[ModuleOps[A, B]],
		act *Arrow2[C, B, B],
		acted Fact,
	) {
		coefficients := group_module.GroupModuleModule.Read(acted)
		grp := group_action.ActingGroup.Read(group_module.GroupModuleAction.Read(acted))
		zeroIn := group.OneIn.Read(module.AddGroupOn.Read(coefficients))
		constants := a.Have(
			"constants are invariant functions on G",
			Statement{
				Binders: "∀m:B.",
				Hypotheses: []string{
					"m ∈ M.carrier",
				},
				Conclusion: "«constant»(m) ∈ " +
					"group_invariants(G, function_module(M, G.carrier).carrier, coinduced_action(G, M))",
			},
			Derive(func(b *Argument) {
				b.FixAs[B]("m")
				mIn := b.Assume()
				b.Do(Simp(
					Fwd(group_module.GroupInvariantsDef),
					Fwd(function_module.FunctionModuleDef),
					Fwd(function_module.FunModuleDef),
					Fwd(group_module.CoinducedActionDef)))
				b.Show(
					"a constant takes the same value at x g as at x",
					BySets(mIn, zeroIn, grp, group.MulIn))
			}))
		invariantsAreConstants := a.Have(
			"an invariant function p is the constant p(1)",
			Statement{
				Binders: "∀p:(C → B).",
				Hypotheses: []string{
					"p ∈ group_invariants(G, function_module(M, G.carrier).carrier, coinduced_action(G, M))",
				},
				Conclusion: "p(G.one) ∈ M.carrier ∧ «constant»(p(G.one)) = p",
			},
			Derive(func(b *Argument) {
				b.FixAs[Fun[C, B]]("p")
				pIn := b.Simplified(
					b.Assume(),
					Fwd(group_module.GroupInvariantsDef),
					Fwd(group_module.CoinducedActionDef))
				parts := b.Conjuncts(
					pIn,
					"p is a function on G",
					"p is invariant")
				b.Show(
					"p(x) = p(1 · x) = p(1) on G, and both vanish off G",
					SplitConj(
						Case(
							"p(1) lies in M",
							By(parts[0], function_module.FunctionModuleValueIn)),
						Case(
							"p is constant on G",
							Derive(func(c *Argument) {
								c.Do(Funext())
								x := c.FixAs[C]("x")
								c.Cases(c.Term("x ∈ G.carrier"))
								c.When(
									"at x in G, invariance under x gives p(1 · x) = p(1)",
									func(d *Argument, xIn Fact) {
										d.Do(By(xIn, parts[1], group.OneIn.Read(grp), At(group.LeftIdentityOn.Read(grp), x)))
									})
								c.Otherwise(
									"off G both vanish",
									func(d *Argument, xOut Fact) {
										d.Do(BySets(xOut, parts[0], function_module.FunctionModuleDef, function_module.FunModuleDef))
									})
							}))))
			}))
		additive := module.AddGroupOn.Read(coefficients)
		linear := a.Have(
			"taking constants is linear: the function operations are pointwise",
			"module_homomorphism(R, M, function_module(M, G.carrier), «constant»)",
			module_homomorphism.ModuleHomomorphismDef.Intro(
				Case(
					"M is a module",
					By(coefficients)),
				Case(
					"so is the coinduced module",
					By(coefficients, function_module.FunModuleOn)),
				Case(
					"a constant is a function on G",
					BySets(constants, group_module.GroupInvariantsDef)),
				Case(
					"constants add pointwise",
					Derive(func(b *Argument) {
						b.FixAs[B]("u")
						b.FixAs[B]("v")
						b.Assume()
						b.Do(Funext())
						b.FixAs[C]("x")
						b.Do(Simp(Fwd(function_module.FunctionModuleDef), Fwd(function_module.FunAddDef)))
						b.Cases(b.Term("x ∈ G.carrier"))
						b.When(
							"on G both are u + v",
							func(c *Argument, xIn Fact) { c.Do(By(xIn)) })
						b.Otherwise(
							"off G both are zero",
							func(c *Argument, xOut Fact) {
								c.Do(By(xOut, zeroIn, At(group.RightIdentityOn.Read(additive), c.TermAs[B]("M.zero"))))
							})
					})),
				Case(
					"constants scale pointwise",
					Derive(func(b *Argument) {
						b.FixAs[A]("r")
						b.FixAs[B]("u")
						scalar := b.Assume()
						b.Do(Funext())
						b.FixAs[C]("x")
						b.Do(Simp(Fwd(function_module.FunctionModuleDef), Fwd(function_module.FunSmulDef)))
						b.Cases(b.Term("x ∈ G.carrier"))
						b.When(
							"on G both are r • u",
							func(c *Argument, xIn Fact) { c.Do(By(xIn)) })
						b.Otherwise(
							"off G both are zero",
							func(c *Argument, xOut Fact) {
								c.Do(By(xOut, scalar, module.SmulZero.Read(coefficients)))
							})
					}))))
		a.Show(
			"so the invariants are the constants, and taking constants is linear and one-to-one",
			SplitConjAll(
				Case(
					"the invariant functions are the constants",
					Derive(func(b *Argument) {
						b.Do(Simp(Fwd(set_basic.Extension)))
						b.FixAs[Fun[C, B]]("p")
						b.Do(Simp(Fwd(set_basic.InImage)))
						b.Iff()
						b.Forward(
							"an invariant function is a constant",
							func(c *Argument, pIn Fact) {
								c.Show(
									"namely the constant p(1)",
									By(pIn, invariantsAreConstants))
							})
						b.Backward(
							"a constant is invariant",
							func(c *Argument, isConstant Fact) {
								_, made := c.UnpackAs[B](isConstant, "m")
								c.Show(
									"by the above",
									By(made, constants))
							})
					})),
				Case(
					"taking constants is linear",
					By(linear)),
				Case(
					"and one-to-one, the constant u having value u at 1",
					Derive(func(b *Argument) {
						b.Do(Simp(Fwd(functions.InjectiveOnDef)))
						b.FixAs[B]("u")
						b.FixAs[B]("v")
						parts := b.Conjuncts(
							b.Assume(),
							"u lies in M",
							"v lies in M",
							"the constants agree")
						values := b.Have(
							"so do their values at 1",
							"«constant»(u, G.one) = «constant»(v, G.one)",
							parts[2].CongrArg(b.Term("λq:(C → B). q(G.one)")),
							Basic())
						b.Show(
							"which are u and v",
							By(Normalized, values, group.OneIn.Read(grp)))
					}))))
	}),
})}

// CoinducedAugmentationConstant — for a finite group G, the augmentation
// of the constant function m on G is the norm N(m) = Σ_{g ∈ G} g·m: its
// terms are x⁻¹·m, and x ↦ x⁻¹ maps G onto itself.
var CoinducedAugmentationConstant = coinducedAugmentationConstantThm{family.Add(registry.ProofEntry{
	Name: "CoinducedAugmentationConstant",
	Key:  "prop_3af4aa79bf472b36",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). ∀G:group_ops(C). ∀M:module_ops(A, B). ∀act:(C → B → B). ∀m:B.",
		Hypotheses: []string{
			"group_module(R, G, M, act)",
			"finite(G.carrier)",
			"m ∈ M.carrier",
		},
		Conclusion: "«augmentation»(«constant»(m)) = group_module_norm(G, M, act, m)",
		Abbrev: Abbrev{
			{Name: "constant", Text: "λm:B. λx:C. COND(x ∈ G.carrier, m, M.zero)"},
		},
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		G *Expr[GroupOps[C]],
		M *Expr[ModuleOps[A, B]],
		act *Arrow2[C, B, B],
		acted, finite Fact,
		m *Expr[B],
		mIn Fact,
	) {
		action := group_module.GroupModuleAction.Read(acted)
		grp := group_action.ActingGroup.Read(action)
		carrier := a.TermAs[Set[C]]("G.carrier")
		inverse := a.TermAs[Fun[C, C]]("G.inv")
		oneToOne := a.Have(
			"x ↦ x⁻¹ is one-to-one on G, each element being the inverse of its inverse",
			"injective_on(G.carrier, G.inv)",
			Simp(Fwd(functions.InjectiveOnDef)),
			By(group.InvInvOn.Read(grp)))
		onto := a.Have(
			"so it maps G onto G",
			"injective_on(G.carrier, G.inv) ∧ image(G.inv, G.carrier) = G.carrier",
			By(finite, oneToOne, group.InvIn.Read(grp), cardinality.InjectiveImpImage.At(carrier, inverse)))
		terms := a.Have(
			"on G the terms are x⁻¹·m, in M",
			Statement{
				Binders:    "∀x:C.",
				Hypotheses: []string{"x ∈ G.carrier"},
				Conclusion: "act(G.inv(x), «constant»(m, x)) = act(G.inv(x), m) ∧ act(G.inv(x), m) ∈ M.carrier",
			},
			By(mIn, group_action.ActIn.Read(action), group.InvIn.Read(grp)))
		a.Show(
			"Σ_x x⁻¹·m reindexed by x ↦ x⁻¹ is Σ_y y·m",
			By(
				terms,
				finite,
				onto,
				group_module.GroupModuleNormDef,
				finite_sum.ModuleSumCongruence.At(
					a.TermAs[Op[B]]("M.add"),
					a.TermAs[B]("M.zero"),
					carrier,
					a.TermAs[Fun[C, B]]("λx:C. act(G.inv(x), «constant»(m, x))"),
					a.TermAs[Fun[C, B]]("λx:C. act(G.inv(x), m)")),
				finite_sum.ModuleSumImage.Read(
					module.AddMonoidOn.Read(group_module.GroupModuleModule.Read(acted))).At(
					carrier,
					inverse,
					a.TermAs[Fun[C, B]]("λy:C. act(y, m)"))))
	}),
})}

// coinducedRestrictAcyclic — the coinduced module of G has no cohomology on
// a subgroup H in positive degrees: with a representative r(D) chosen in
// each left coset D, reading φ at r(D)h makes a function on G a function on
// H with values in the functions on the cosets, equivariantly for H, and
// assembling inverts the reading, so the coinduced module of G is a retract
// of the coinduced module of H, which has none (CoinducedAcyclic).
var coinducedRestrictAcyclic = coinducedRestrictAcyclicThm{family.Add(registry.ProofEntry{
	Name: "coinducedRestrictAcyclic",
	Key:  "prop_57b171677250544b",
	Build: family.Sections(Statement{
		Binders: "∀R:ring_ops(A). ∀G:group_ops(C). ∀M:module_ops(A, B). ∀H:set(C). ∀n:num.",
		Hypotheses: []string{
			"group_on(G)",
			"subgroup(G, H)",
			"module_on(R, M)",
		},
		Conclusion: "cocycles(«ambientCochains», n + 1) = coboundaries(«ambientCochains», n + 1)",
		Abbrev: Abbrev{
			{Name: "pointCoset", Text: "λx:C. left_coset(G.mul, x, H)"},
			{Name: "cosetCoordinate", Text: "λx:C. G.inv(r(«pointCoset»(x))) * x"},
			{Name: "cosetFunctions", Text: "function_module(M, left_cosets(G.mul, G.carrier, H))"},
			{Name: "subgroupFunctions", Text: "function_module(«cosetFunctions», H)"},
			{Name: "readCosetFunctions", Text: "λφ:(C → B). λh:C. λD:set(C). " +
				"    COND(h ∈ H ∧ D ∈ left_cosets(G.mul, G.carrier, H), φ(r(D) * h), M.zero)"},
			{Name: "assembleCosetFunctions", Text: "λψ:(C → set(C) → B). λx:C. " +
				"    COND(x ∈ G.carrier, ψ(«cosetCoordinate»(x), «pointCoset»(x)), M.zero)"},
			{Name: "readFiber", Text: "λh:C. λφ:(C → B). λD:set(C). " +
				"    COND(D ∈ left_cosets(G.mul, G.carrier, H), φ(r(D) * h), M.zero)"},
			{Name: "ambientCochains", Text: "group_cochain_complex(R, " +
				"    restrict_group(G, H), " +
				"    function_module(M, G.carrier), " +
				"    coinduced_action(G, M))"},
			{Name: "subgroupCochains", Text: "group_cochain_complex(R, " +
				"    restrict_group(G, H), " +
				"    «subgroupFunctions», " +
				"    coinduced_action(restrict_group(G, H), «cosetFunctions»))"},
		},
	},
		func(ctx *Script, headline string) *GoalStackNode {
			type Coset = Set[C]
			type Subgroup = Fun2[C, Coset, B]
			coordinatesUnderRightTranslation := ctx.Lemma(Statement{
				Binders: "∀G:group_ops(C). ∀H:set(C). ∀r:(set(C) → C). ∀x h:C.",
				Hypotheses: []string{
					"group_on(G)",
					"subgroup(G, H)",
					"left_transversal(G, H, r)",
					"x ∈ G.carrier",
					"h ∈ H",
				},
				Conclusion: "x * h ∈ G.carrier ∧ " +
					"«pointCoset»(x * h) = «pointCoset»(x) ∧ " +
					"«cosetCoordinate»(x * h) = «cosetCoordinate»(x) * h",
			},
				func(
					a *Argument,
					G *Expr[GroupOps[C]],
					H *Expr[Set[C]],
					r *Arrow[Set[C], C],
					grp group.GroupFact[on.G],
					subgroup, representatives Fact,
					x, h *Expr[C],
					xInG, inH Fact,
				) {
					contained := a.Have(
						"H lies in G",
						"H ⊆ G.carrier",
						By(subgroup, group.SubgroupSubset))
					hInG := a.Have(
						"so h lies in G",
						"h ∈ G.carrier",
						BySets(contained, inH))
					product := a.Have(
						"x h lies in G",
						"x * h ∈ G.carrier",
						By(xInG, hInG, At(group.MulIn.Read(grp), x, h)))
					cancel := a.Have(
						"x⁻¹ (x h) is h, a member of H",
						"G.inv(x) * (x * h) = h",
						By(xInG, hInG, At(group.InvMulCancelLeftOn.Read(grp), x, h)))
					sameCoset := a.Have(
						"so x h lies in the coset of x",
						"left_coset(G.mul, x * h, H) = left_coset(G.mul, x, H)",
						By(
							Normalized,
							xInG,
							inH,
							product,
							subgroup,
							cancel,
							At(group.LeftCosetEqOn.Read(grp), x, a.TermAs[C]("x * h"), H)))
					representative := a.Have(
						"the representative of the coset of x lies in G",
						"r(left_coset(G.mul, x, H)) ∈ G.carrier",
						By(
							subgroup,
							representatives,
							xInG,
							At(quotient_group.LeftTransversalCoordinates.Read(grp), H, r, x)))
					inverse := a.Have(
						"and so does its inverse",
						"G.inv(r(left_coset(G.mul, x, H))) ∈ G.carrier",
						By(group.InvIn.Read(grp), representative))
					a.Show(
						"x h has the coset of x, and its coordinate is the coordinate of x times h",
						By(
							xInG,
							hInG,
							product,
							sameCoset,
							inverse,
							At(group.AssocOn.Read(grp), a.TermAs[C]("G.inv(r(«pointCoset»(x)))"), x, h)))
				})
			assembleAfterReading := ctx.Lemma(Statement{
				Binders: "∀R:ring_ops(A). " +
					"∀G:group_ops(C). " +
					"∀M:module_ops(A, B). " +
					"∀H:set(C). " +
					"∀r:(set(C) → C). " +
					"∀φ:(C → B).",
				Hypotheses: []string{
					"group_on(G)",
					"subgroup(G, H)",
					"module_on(R, M)",
					"left_transversal(G, H, r)",
					"φ ∈ function_module(M, G.carrier).carrier",
				},
				Conclusion: "«assembleCosetFunctions»(«readCosetFunctions»(φ)) = φ",
			},
				func(
					a *Argument,
					R *Expr[RingOps[A]],
					G *Expr[GroupOps[C]],
					M *Expr[ModuleOps[A, B]],
					H *Expr[Set[C]],
					r *Arrow[Set[C], C],
					grp group.GroupFact[on.G],
					subgroup Fact,
					_ module.ModuleFact[on.R, on.M],
					representatives Fact,
					φ *Arrow[C, B],
					member Fact,
				) {
					contained := a.Have(
						"H lies in G",
						"H ⊆ G.carrier",
						By(subgroup, group.SubgroupSubset))
					a.Do(Funext())
					x := a.FixAs[C]("x")
					a.Cases(a.Term("x ∈ G.carrier"))
					a.When(
						"on G, the representative of the coset of x times the coordinate of x is x",
						func(b *Argument, inG Fact) {
							coset := b.Have(
								"the coset of x is a left coset of H",
								"left_coset(G.mul, x, H) ∈ left_cosets(G.mul, G.carrier, H)",
								By(contained, inG, At(quotient_group.LeftCosetInLeftCosets.Read(grp), H, x)))
							recovered := b.Have(
								"the coordinate lies in H, and the representative times it is x",
								"«cosetCoordinate»(x) ∈ H ∧ r(«pointCoset»(x)) * «cosetCoordinate»(x) = x",
								By(
									subgroup,
									representatives,
									inG,
									At(quotient_group.LeftTransversalCoordinates.Read(grp), H, r, x)))
							b.Show(
								"so assembling reads φ at x",
								By(inG, coset, recovered))
						})
					a.Otherwise(
						"off G both are zero",
						func(b *Argument, offG Fact) {
							values := b.Simplified(
								member,
								Fwd(function_module.FunctionModuleDef),
								Fwd(module_record.ModCarrierDef),
								Fwd(function_module.FunModuleDef))
							b.Show(
								"φ vanishes off G",
								BySets(values, offG))
						})
				})
			readFiberLinear := ctx.Lemma(Statement{
				Binders: "∀R:ring_ops(A). " +
					"∀G:group_ops(C). " +
					"∀M:module_ops(A, B). " +
					"∀H:set(C). " +
					"∀r:(set(C) → C). " +
					"∀h:C.",
				Hypotheses: []string{"module_on(R, M)"},
				Conclusion: "module_homomorphism(R, " +
					"    function_module(M, G.carrier), " +
					"    «cosetFunctions», " +
					"    «readFiber»(h))",
			},
				func(
					a *Argument,
					R *Expr[RingOps[A]],
					G *Expr[GroupOps[C]],
					M *Expr[ModuleOps[A, B]],
					H *Expr[Set[C]],
					r *Arrow[Set[C], C],
					h *Expr[C],
					coefficients module.ModuleFact[on.R, on.M],
				) {
					functions := a.TermAs[ModuleOps[A, Fun[C, B]]]("function_module(M, G.carrier)")
					evaluations := a.Have(
						"reading a function on G at r(D) h is linear",
						"∀D:set(C). module_homomorphism(R, function_module(M, G.carrier), M, λφ:(C → B). φ(r(D) * h))",
						Derive(func(b *Argument) {
							b.FixAs[Coset]("D")
							b.Show(
								"evaluation at a point",
								By(
									coefficients,
									function_module.FunctionModuleEvaluation.At(
										R,
										M,
										b.TermAs[Set[C]]("G.carrier"),
										b.TermAs[C]("r(D) * h"))))
						}))
					a.Show(
						"one reading at each coset is one linear map into the functions on the cosets",
						By(
							coefficients,
							evaluations,
							function_module.FunModuleOn.Read(coefficients).At(a.TermAs[Set[C]]("G.carrier")),
							function_module.PaddedFamilyHom.At(
								R,
								functions,
								M,
								a.TermAs[Set[Coset]]("left_cosets(G.mul, G.carrier, H)"),
								a.TermAs[Fun2[Coset, Fun[C, B], B]]("λD:set(C). λφ:(C → B). φ(r(D) * h)"))))
				})
			readLinear := ctx.Lemma(Statement{
				Binders:    "∀R:ring_ops(A). ∀G:group_ops(C). ∀M:module_ops(A, B). ∀H:set(C). ∀r:(set(C) → C).",
				Hypotheses: []string{"module_on(R, M)"},
				Conclusion: "module_homomorphism(R, " +
					"    function_module(M, G.carrier), " +
					"    «subgroupFunctions», " +
					"    «readCosetFunctions»)",
			},
				func(
					a *Argument,
					R *Expr[RingOps[A]],
					G *Expr[GroupOps[C]],
					M *Expr[ModuleOps[A, B]],
					H *Expr[Set[C]],
					r *Arrow[Set[C], C],
					coefficients module.ModuleFact[on.R, on.M],
				) {
					functions := a.TermAs[ModuleOps[A, Fun[C, B]]]("function_module(M, G.carrier)")
					cosetFunctions := a.TermAs[ModuleOps[A, Fun[Coset, B]]]("«cosetFunctions»")
					fibers := a.Have(
						"reading at a fixed h of H is linear",
						"∀h:C. module_homomorphism(R, function_module(M, G.carrier), «cosetFunctions», «readFiber»(h))",
						Derive(func(b *Argument) {
							h := b.FixAs[C]("h")
							b.Show(
								"by the reading at each coset",
								By(coefficients, At(readFiberLinear, R, G, M, H, r, h)))
						}))
					padded := a.Have(
						"so is the family of these readings over H",
						"module_homomorphism(R, "+
							"    function_module(M, G.carrier), "+
							"    «subgroupFunctions», "+
							"    λφ:(C → B). λh:C. COND(h ∈ H, «readFiber»(h, φ), «cosetFunctions».zero))",
						By(
							fibers,
							function_module.FunModuleOn.Read(coefficients).At(a.TermAs[Set[C]]("G.carrier")),
							function_module.FunModuleOn.Read(coefficients).At(
								a.TermAs[Set[Coset]]("left_cosets(G.mul, G.carrier, H)")),
							function_module.PaddedFamilyHom.At(
								R,
								functions,
								cosetFunctions,
								H,
								a.TermAs[Fun3[C, Fun[C, B], Coset, B]]("«readFiber»"))))
					same := a.Have(
						"which is the reading of a function on H and the cosets",
						"(λφ:(C → B). λh:C. COND(h ∈ H, «readFiber»(h, φ), «cosetFunctions».zero)) = «readCosetFunctions»",
						Funext(),
						Derive(func(b *Argument) {
							b.FixAs[Fun[C, B]]("φ")
							b.FixAs[C]("h")
							b.FixAs[Coset]("D")
							b.Do(Simp(
								Fwd(function_module.FunctionModuleDef),
								Fwd(module_record.ModZeroDef),
								Fwd(function_module.FunZeroDef)))
							b.Cases(b.Term("h ∈ H"))
							b.When(
								"at h in H only the coset is checked",
								func(c *Argument, inH Fact) {
									c.Show(
										"the same reading",
										By(inH))
								})
							b.Otherwise(
								"off H both are zero",
								func(c *Argument, offH Fact) {
									c.Show(
										"zero",
										By(offH))
								})
						}))
					a.Show(
						"the reading is linear",
						By(same, padded))
				})
			assembleLinear := ctx.Lemma(Statement{
				Binders:    "∀R:ring_ops(A). ∀G:group_ops(C). ∀M:module_ops(A, B). ∀H:set(C). ∀r:(set(C) → C).",
				Hypotheses: []string{"module_on(R, M)"},
				Conclusion: "module_homomorphism(R, " +
					"    «subgroupFunctions», " +
					"    function_module(M, G.carrier), " +
					"    «assembleCosetFunctions»)",
			},
				func(
					a *Argument,
					R *Expr[RingOps[A]],
					G *Expr[GroupOps[C]],
					M *Expr[ModuleOps[A, B]],
					H *Expr[Set[C]],
					r *Arrow[Set[C], C],
					coefficients module.ModuleFact[on.R, on.M],
				) {
					cosets := a.TermAs[Set[Coset]]("left_cosets(G.mul, G.carrier, H)")
					cosetFunctions := a.TermAs[ModuleOps[A, Fun[Coset, B]]]("«cosetFunctions»")
					subgroupFunctions := a.TermAs[ModuleOps[A, Subgroup]]("«subgroupFunctions»")
					cosetModule := a.Have(
						"the functions on the cosets form a module",
						"module_on(R, «cosetFunctions»)",
						By(function_module.FunModuleOn.Read(coefficients).At(cosets)))
					subgroupModule := a.Have(
						"and so do the functions on H valued in them",
						"module_on(R, «subgroupFunctions»)",
						By(function_module.FunModuleOn.Read(cosetModule).At(H)))
					evaluations := a.Have(
						"reading ψ at the coordinate and the coset of a point is linear",
						"∀x:C. "+
							"    module_homomorphism(R, "+
							"        «subgroupFunctions», "+
							"        M, "+
							"        λψ:(C → set(C) → B). ψ(«cosetCoordinate»(x), «pointCoset»(x)))",
						Derive(func(b *Argument) {
							b.FixAs[C]("x")
							coordinate := b.TermAs[C]("«cosetCoordinate»(x)")
							coset := b.TermAs[Coset]("«pointCoset»(x)")
							atCoordinate := b.Have(
								"evaluation at the coordinate is linear",
								"module_homomorphism(R, "+
									"    «subgroupFunctions», "+
									"    «cosetFunctions», "+
									"    λψ:(C → set(C) → B). ψ(«cosetCoordinate»(x)))",
								By(cosetModule, function_module.FunctionModuleEvaluation.At(R, cosetFunctions, H, coordinate)))
							atCoset := b.Have(
								"and so is evaluation at the coset",
								"module_homomorphism(R, «cosetFunctions», M, λf:(set(C) → B). f(«pointCoset»(x)))",
								By(coefficients, function_module.FunctionModuleEvaluation.At(R, M, cosets, coset)))
							b.Show(
								"and they compose",
								By(
									atCoordinate,
									atCoset,
									module_homomorphism.HomCompose.At(
										R,
										subgroupFunctions,
										cosetFunctions,
										M,
										b.TermAs[Fun[Subgroup, Fun[Coset, B]]]("λψ:(C → set(C) → B). ψ(«cosetCoordinate»(x))"),
										b.TermAs[Fun[Fun[Coset, B], B]]("λf:(set(C) → B). f(«pointCoset»(x))")),
									functions.ComposeApply))
						}))
					a.Show(
						"one reading at each point of G is one linear map into the functions on G",
						By(
							coefficients,
							subgroupModule,
							evaluations,
							function_module.PaddedFamilyHom.At(
								R,
								subgroupFunctions,
								M,
								a.TermAs[Set[C]]("G.carrier"),
								a.TermAs[Fun2[C, Subgroup, B]](
									"λx:C. λψ:(C → set(C) → B). ψ(«cosetCoordinate»(x), «pointCoset»(x))"))))
				})
			readCommutes := ctx.Lemma(Statement{
				Binders: "∀R:ring_ops(A). " +
					"∀G:group_ops(C). " +
					"∀M:module_ops(A, B). " +
					"∀H:set(C). " +
					"∀r:(set(C) → C). " +
					"∀g:C. " +
					"∀φ:(C → B).",
				Hypotheses: []string{
					"group_on(G)",
					"subgroup(G, H)",
					"module_on(R, M)",
					"left_transversal(G, H, r)",
					"g ∈ H",
				},
				Conclusion: "«readCosetFunctions»(coinduced_action(G, M, g, φ)) = " +
					"coinduced_action(restrict_group(G, H), «cosetFunctions», g, «readCosetFunctions»(φ))",
			},
				func(
					a *Argument,
					R *Expr[RingOps[A]],
					G *Expr[GroupOps[C]],
					M *Expr[ModuleOps[A, B]],
					H *Expr[Set[C]],
					r *Arrow[Set[C], C],
					grp group.GroupFact[on.G],
					subgroup Fact,
					_ module.ModuleFact[on.R, on.M],
					representatives Fact,
					g *Expr[C],
					φ *Arrow[C, B],
					gInH Fact,
				) {
					contained := a.Have(
						"H lies in G",
						"H ⊆ G.carrier",
						By(subgroup, group.SubgroupSubset))
					a.Do(Funext())
					h := a.FixAs[C]("h")
					D := a.FixAs[Coset]("D")
					a.Do(Simp(
						Fwd(group_module.CoinducedActionDef),
						Fwd(group.RestrictGroupDef),
						Fwd(function_module.FunctionModuleDef),
						Fwd(function_module.FunZeroDef)))
					a.Cases(a.Term("h ∈ H ∧ D ∈ left_cosets(G.mul, G.carrier, H)"))
					a.When(
						"for h in H and a coset D, r(D)(h g) = (r(D) h) g",
						func(b *Argument, supported Fact) {
							inG := b.Have(
								"h and g lie in G",
								"h ∈ G.carrier ∧ g ∈ G.carrier",
								BySets(supported, gInH, contained))
							product := b.Have(
								"h g lies in H",
								"h * g ∈ H",
								By(subgroup, supported, gInH, group.SubgroupMul.Inst[C]().At(G, H, h, g)))
							representative := b.Have(
								"the representative of D lies in G",
								"r(D) ∈ G.carrier",
								By(b.Unfolded(representatives, quotient_group.LeftTransversalDef), supported))
							translated := b.Have(
								"so does r(D) h",
								"r(D) * h ∈ G.carrier",
								By(group.MulIn.Read(grp), representative, inG))
							b.Show(
								"associativity",
								By(
									representative,
									supported,
									translated,
									product,
									inG,
									At(group.AssocOn.Read(grp), b.TermAs[C]("r(D)"), h, g)))
						})
					a.Otherwise(
						"otherwise both are zero",
						func(b *Argument, unsupported Fact) {
							b.Show(
								"zero",
								By(unsupported))
						})
					_ = D
				})
			assembleCommutes := ctx.Lemma(Statement{
				Binders: "∀R:ring_ops(A). " +
					"∀G:group_ops(C). " +
					"∀M:module_ops(A, B). " +
					"∀H:set(C). " +
					"∀r:(set(C) → C). " +
					"∀g:C. " +
					"∀ψ:(C → set(C) → B).",
				Hypotheses: []string{
					"group_on(G)",
					"subgroup(G, H)",
					"module_on(R, M)",
					"left_transversal(G, H, r)",
					"g ∈ H",
				},
				Conclusion: "«assembleCosetFunctions»( " +
					"    coinduced_action(restrict_group(G, H), «cosetFunctions», g, ψ)) = " +
					"coinduced_action(G, M, g, «assembleCosetFunctions»(ψ))",
			},
				func(
					a *Argument,
					R *Expr[RingOps[A]],
					G *Expr[GroupOps[C]],
					M *Expr[ModuleOps[A, B]],
					H *Expr[Set[C]],
					r *Arrow[Set[C], C],
					grp group.GroupFact[on.G],
					subgroup Fact,
					_ module.ModuleFact[on.R, on.M],
					representatives Fact,
					g *Expr[C],
					ψ *Arrow2[C, Set[C], B],
					gInH Fact,
				) {
					a.Do(Funext())
					y := a.FixAs[C]("y")
					a.Do(Simp(
						Fwd(group_module.CoinducedActionDef),
						Fwd(group.RestrictGroupDef),
						Fwd(function_module.FunctionModuleDef),
						Fwd(function_module.FunZeroDef)))
					a.Cases(a.Term("y ∈ G.carrier"))
					a.When(
						"for y in G, y g has the coset of y and its coordinate times g",
						func(b *Argument, inG Fact) {
							coordinate := b.Have(
								"the coordinate of y lies in H",
								"«cosetCoordinate»(y) ∈ H",
								By(
									subgroup,
									representatives,
									inG,
									At(quotient_group.LeftTransversalCoordinates.Read(grp), H, r, y)))
							translated := b.Have(
								"right multiplication by g keeps the coset and multiplies the coordinate by g",
								"y * g ∈ G.carrier ∧ "+
									"«pointCoset»(y * g) = «pointCoset»(y) ∧ "+
									"«cosetCoordinate»(y * g) = «cosetCoordinate»(y) * g",
								By(grp, subgroup, representatives, inG, gInH, At(coordinatesUnderRightTranslation, G, H, r, y, g)))
							b.Show(
								"the two read ψ at the same coordinate and coset",
								By(inG, coordinate, translated))
						})
					a.Otherwise(
						"off G both are zero",
						func(b *Argument, offG Fact) {
							b.Show(
								"zero",
								By(offG))
						})
				})
			cosetMapsEquivariant := ctx.Lemma(Statement{
				Binders: "∀R:ring_ops(A). ∀G:group_ops(C). ∀M:module_ops(A, B). ∀H:set(C). ∀r:(set(C) → C).",
				Hypotheses: []string{
					"group_on(G)",
					"subgroup(G, H)",
					"module_on(R, M)",
					"left_transversal(G, H, r)",
					"group_module(R, restrict_group(G, H), function_module(M, G.carrier), coinduced_action(G, M))",
					"group_module(R, " +
						"    restrict_group(G, H), " +
						"    «subgroupFunctions», " +
						"    coinduced_action(restrict_group(G, H), «cosetFunctions»))",
				},
				Conclusion: "group_module_homomorphism(R, " +
					"    restrict_group(G, H), " +
					"    function_module(M, G.carrier), " +
					"    coinduced_action(G, M), " +
					"    «subgroupFunctions», " +
					"    coinduced_action(restrict_group(G, H), «cosetFunctions»), " +
					"    «readCosetFunctions») ∧ " +
					"group_module_homomorphism(R, " +
					"    restrict_group(G, H), " +
					"    «subgroupFunctions», " +
					"    coinduced_action(restrict_group(G, H), «cosetFunctions»), " +
					"    function_module(M, G.carrier), " +
					"    coinduced_action(G, M), " +
					"    «assembleCosetFunctions»)",
			},
				func(
					a *Argument,
					R *Expr[RingOps[A]],
					G *Expr[GroupOps[C]],
					M *Expr[ModuleOps[A, B]],
					H *Expr[Set[C]],
					r *Arrow[Set[C], C],
					grp group.GroupFact[on.G],
					subgroup Fact,
					coefficients module.ModuleFact[on.R, on.M],
					representatives, ambient, coinduced Fact,
				) {
					carrier := a.Have(
						"the group H restricted to has carrier H",
						"restrict_group(G, H).carrier = H",
						Simp(Fwd(group.RestrictGroupDef)),
						Refl())
					reading := a.Have(
						"reading the coset coordinates is a homomorphism of modules of H",
						"group_module_homomorphism(R, "+
							"    restrict_group(G, H), "+
							"    function_module(M, G.carrier), "+
							"    coinduced_action(G, M), "+
							"    «subgroupFunctions», "+
							"    coinduced_action(restrict_group(G, H), «cosetFunctions»), "+
							"    «readCosetFunctions»)",
						group_module.GroupModuleHomomorphismDef.Intro(
							Case(
								"the coinduced module of G is a module of H",
								By(ambient)),
							Case(
								"and so is the coinduced module of H",
								By(coinduced)),
							Case(
								"the reading is linear",
								By(coefficients, At(readLinear, R, G, M, H, r))),
							Case(
								"and commutes with the actions of H",
								By(carrier, grp, subgroup, coefficients, representatives, At(readCommutes, R, G, M, H, r))),
						))
					assembling := a.Have(
						"and so is assembling them",
						"group_module_homomorphism(R, "+
							"    restrict_group(G, H), "+
							"    «subgroupFunctions», "+
							"    coinduced_action(restrict_group(G, H), «cosetFunctions»), "+
							"    function_module(M, G.carrier), "+
							"    coinduced_action(G, M), "+
							"    «assembleCosetFunctions»)",
						group_module.GroupModuleHomomorphismDef.Intro(
							Case(
								"the coinduced module of H is a module of H",
								By(coinduced)),
							Case(
								"and so is the coinduced module of G",
								By(ambient)),
							Case(
								"assembling is linear",
								By(coefficients, At(assembleLinear, R, G, M, H, r))),
							Case(
								"and commutes with the actions of H",
								By(carrier, grp, subgroup, coefficients, representatives, At(assembleCommutes, R, G, M, H, r))),
						))
					a.Show(
						"both maps",
						By(reading, assembling))
				})
			acyclicWithRepresentatives := ctx.Lemma(Statement{
				Binders: "∀R:ring_ops(A). " +
					"∀G:group_ops(C). " +
					"∀M:module_ops(A, B). " +
					"∀H:set(C). " +
					"∀r:(set(C) → C). " +
					"∀n:num.",
				Hypotheses: []string{
					"group_on(G)",
					"subgroup(G, H)",
					"module_on(R, M)",
					"left_transversal(G, H, r)",
				},
				Conclusion: "cocycles(«ambientCochains», n + 1) = coboundaries(«ambientCochains», n + 1)",
			},
				func(
					a *Argument,
					R *Expr[RingOps[A]],
					G *Expr[GroupOps[C]],
					M *Expr[ModuleOps[A, B]],
					H *Expr[Set[C]],
					r *Arrow[Set[C], C],
					grp group.GroupFact[on.G],
					subgroup Fact,
					coefficients module.ModuleFact[on.R, on.M],
					representatives Fact,
					n *Expr[Nat],
				) {
					K := a.TermAs[GroupOps[C]]("restrict_group(G, H)")
					cosetFunctions := a.TermAs[ModuleOps[A, Fun[Coset, B]]]("«cosetFunctions»")
					functions := a.TermAs[ModuleOps[A, Fun[C, B]]]("function_module(M, G.carrier)")
					coinducedG := a.Have(
						"the coinduced module of G is a module of G",
						"group_module(R, G, function_module(M, G.carrier), coinduced_action(G, M))",
						By(grp, coefficients, CoinducedAcyclic.At(R, G, M)))
					ambient := a.Have(
						"and so of H",
						"group_module(R, restrict_group(G, H), function_module(M, G.carrier), coinduced_action(G, M))",
						By(
							subgroup,
							coinducedG,
							At(
								group_module.GroupModuleRestrict,
								R,
								G,
								functions,
								a.TermAs[Fun3[C, Fun[C, B], C, B]]("coinduced_action(G, M)"),
								H)))
					subgroupGroup := a.Have(
						"H is a group",
						"group_on(restrict_group(G, H))",
						By(subgroup, At(group.SubgroupGroupOn.Read(grp), H)))
					cosetModule := a.Have(
						"the functions on the cosets form a module",
						"module_on(R, «cosetFunctions»)",
						By(function_module.FunModuleOn.Read(coefficients).At(
							a.TermAs[Set[Coset]]("left_cosets(G.mul, G.carrier, H)"))))
					coinducedH := a.Have(
						"their coinduced module of H is a module of H",
						"group_module(R, "+
							"    restrict_group(G, H), "+
							"    «subgroupFunctions», "+
							"    coinduced_action(restrict_group(G, H), «cosetFunctions»))",
						By(subgroupGroup, cosetModule, group.RestrictGroupDef, CoinducedAcyclic.At(R, K, cosetFunctions)))
					maps := a.Have(
						"reading and assembling are homomorphisms of modules of H",
						"group_module_homomorphism(R, "+
							"    restrict_group(G, H), "+
							"    function_module(M, G.carrier), "+
							"    coinduced_action(G, M), "+
							"    «subgroupFunctions», "+
							"    coinduced_action(restrict_group(G, H), «cosetFunctions»), "+
							"    «readCosetFunctions») ∧ "+
							"group_module_homomorphism(R, "+
							"    restrict_group(G, H), "+
							"    «subgroupFunctions», "+
							"    coinduced_action(restrict_group(G, H), «cosetFunctions»), "+
							"    function_module(M, G.carrier), "+
							"    coinduced_action(G, M), "+
							"    «assembleCosetFunctions»)",
						By(
							grp,
							subgroup,
							coefficients,
							representatives,
							ambient,
							coinducedH,
							At(cosetMapsEquivariant, R, G, M, H, r)))
					retraction := a.Have(
						"assembling the coset coordinates read off a function on G gives the function back",
						Statement{
							Binders:    "∀φ:(C → B).",
							Hypotheses: []string{"φ ∈ function_module(M, G.carrier).carrier"},
							Conclusion: "«assembleCosetFunctions»(«readCosetFunctions»(φ)) = φ",
						},
						Derive(func(b *Argument) {
							φ := b.FixAs[Fun[C, B]]("φ")
							member := b.Assume()
							b.Show(
								"each point is its coset's representative times its coordinate",
								By(
									grp,
									subgroup,
									coefficients,
									representatives,
									member,
									At(assembleAfterReading, R, G, M, H, r, φ)))
						}))
					positive := a.Have(
						"the degree n + 1 is positive",
						"0 < n + 1",
						ByArith())
					subgroupVanishes := a.Have(
						"the coinduced module of H has no cohomology in degree n + 1",
						"cocycles(«subgroupCochains», n + 1) = coboundaries(«subgroupCochains», n + 1)",
						By(
							positive,
							subgroupGroup,
							cosetModule,
							group.RestrictGroupDef,
							CoinducedAcyclic.At(R, K, cosetFunctions)))
					a.Show(
						"so neither has the coinduced module of G, a retract of it",
						By(
							maps,
							retraction,
							subgroupVanishes,
							At(
								SplitCoefficientAcyclicity,
								R,
								K,
								a.TermAs[ModuleOps[A, Subgroup]]("«subgroupFunctions»"),
								functions,
								a.Term("coinduced_action(restrict_group(G, H), «cosetFunctions»)"),
								a.TermAs[Fun3[C, Fun[C, B], C, B]]("coinduced_action(G, M)"),
								a.TermAs[Fun2[Subgroup, C, B]]("«assembleCosetFunctions»"),
								a.TermAs[Fun3[Fun[C, B], C, Coset, B]]("«readCosetFunctions»"),
								a.TermAs[Nat]("n + 1"))))
				})
			return ctx.Theorem(headline,
				func(
					a *Argument,
					R *Expr[RingOps[A]],
					G *Expr[GroupOps[C]],
					M *Expr[ModuleOps[A, B]],
					H *Expr[Set[C]],
					grp group.GroupFact[on.G],
					subgroup Fact,
					coefficients module.ModuleFact[on.R, on.M],
				) {
					n := a.FixAs[Nat]("n")
					contained := a.Have(
						"H lies in G",
						"H ⊆ G.carrier",
						By(subgroup, group.SubgroupSubset))
					r, representatives := a.UnpackAs[Fun[Coset, C]](
						GroupPremises(contained, At(quotient_group.LeftTransversalExists.Read(grp), H)), "r")
					a.Show(
						"with a left transversal r of H",
						By(grp, subgroup, coefficients, representatives, At(acyclicWithRepresentatives, R, G, M, H, r, n)))
				})
		}),
})}

// GroupTupleHeadTailCurrying — a function of a group element and a sequence is a
// function of one sequence and back: uncurrying reads a sequence's head and
// tail, currying prepends the element to the sequence, and the two are
// inverse.
var GroupTupleHeadTailCurrying = groupTupleHeadTailCurryingThm{family.Add(registry.ProofEntry{
	Name: "GroupTupleHeadTailCurrying",
	Key:  "prop_7c58c65eb3c04ee3",
	Build: family.Theorem(Statement{
		Binders:    "∀P:(C → ((num → C) → B)). ∀u:((num → C) → B).",
		Conclusion: "«uncurryHeadTail»(«curryHeadTail»(u)) = u ∧ «curryHeadTail»(«uncurryHeadTail»(P)) = P",
	}, func(a *Argument, P *Arrow2[C, Fun[Nat, C], B], u *Arrow[Fun[Nat, C], B]) {
		a.Show(
			"the conversions are inverse",
			SplitConj(
				Case(
					"a sequence is its head prepended to its tail",
					Funext(),
					Derive(func(b *Argument) {
						t := b.FixAs[Fun[Nat, C]]("t")
						b.Show(
							"by the reconstruction of a sequence",
							By(Normalized, carrier.PrependHeadTail.At(t)))
					})),
				Case(
					"the head and tail of g prepended to t are g and t",
					Funext(),
					Derive(func(b *Argument) {
						g := b.FixAs[C]("g")
						t := b.FixAs[Fun[Nat, C]]("t")
						b.Show(
							"the head of g prepended to t is g, and its tail is t",
							By(Normalized, carrier.PrependEntries, carrier.TailOfPrepend.At(g, t)))
					})),
			))
	}),
})}

// CoinducedSequenceTransport — for a module M of G whose vectors are
// functions of sequences, the coinduced module of M carried back into M's
// own type by uncurrying: M embeds in it equivariantly, evaluation at the
// identity splits the embedding linearly, and it has no cohomology in
// positive degrees on any subgroup. The coinduced module consists of
// functions G → M, a type one level up; uncurrying them into functions of
// one sequence keeps the coefficients of a degree induction in one type.
var CoinducedSequenceTransport = coinducedSequenceTransportThm{family.Add(registry.ProofEntry{
	Name: "CoinducedSequenceTransport",
	Key:  "prop_9b69132d7ac60b95",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). " +
			"∀G:group_ops(C). " +
			"∀M:module_ops(A, (num → C) → B). " +
			"∀act:(C → ((num → C) → B) → ((num → C) → B)).",
		Hypotheses: []string{
			"group_module(R, G, M, act)",
		},
		Conclusion: "group_module_homomorphism(R, " +
			"    G, " +
			"    M, " +
			"    act, " +
			"    «coinducedRecord», " +
			"    «coinducedStepAction», " +
			"    «sameHostEmbedding») ∧ " +
			"module_homomorphism(R, «coinducedRecord», M, «sameHostEvaluation») ∧ " +
			"(∀u:((num → C) → B). u ∈ M.carrier ⇒ «sameHostEvaluation»(«sameHostEmbedding»(u)) = u) ∧ " +
			"(∀H:set(C). ∀n:num. " +
			"    subgroup(G, H) ⇒ " +
			"    cocycles(«coinducedSubgroupComplex»(H), n + 1) = " +
			"    coboundaries(«coinducedSubgroupComplex»(H), n + 1))",
		Abbrev: Abbrev{
			{Name: "coinducedEmbeddingMap", Text: "λu:((num → C) → B). λh:C. " +
				"    COND(h ∈ G.carrier, act(h, u), M.zero)"},
			{Name: "coinducedSubgroupComplex", Text: "λH:set(C). " +
				"    group_cochain_complex(R, restrict_group(G, H), «coinducedRecord», «coinducedStepAction»)"},
		},
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		G *Expr[GroupOps[C]],
		M *Expr[ModuleOps[A, Fun[Fun[Nat, C], B]]],
		act *Arrow2[C, Fun[Fun[Nat, C], B], Fun[Fun[Nat, C], B]],
		given Fact,
	) {
		type W = Fun[Fun[Nat, C], B]
		type P = Fun[C, W]
		coinduced := a.TermAs[ModuleOps[A, P]]("function_module(M, G.carrier)")
		host := a.TermAs[ModuleOps[A, W]]("«coinducedRecord»")
		coinducedAction := a.TermAs[Fun2[C, P, P]]("coinduced_action(G, M)")
		hostAction := a.TermAs[Fun2[C, W, W]]("«coinducedStepAction»")
		uncurry := a.TermAs[Fun[P, W]]("«uncurryHeadTail»")
		curry := a.TermAs[Fun[W, P]]("«curryHeadTail»")
		embedding := a.TermAs[Fun[W, P]]("«coinducedEmbeddingMap»")
		atIdentity := a.TermAs[Fun[P, W]]("λy:(C → ((num → C) → B)). y(G.one)")
		zero := a.TermAs[W]("M.zero")
		action := group_module.GroupModuleAction.Read(given)
		curried := a.Have(
			"currying undoes uncurrying",
			"∀y:(C → ((num → C) → B)). «curryHeadTail»(«uncurryHeadTail»(y)) = y",
			a.ForEach(func(y *Expr[P]) Action { return By(At(GroupTupleHeadTailCurrying, y, zero)) }))
		uncurried := a.Have(
			"and uncurrying undoes currying",
			"∀x:((num → C) → B). «uncurryHeadTail»(«curryHeadTail»(x)) = x",
			a.ForEach(
				func(x *Expr[W]) Action {
					return By(At(GroupTupleHeadTailCurrying, a.TermAs[P]("λh:C. M.zero"), x))
				}))
		carrier := a.Have(
			"so a function of sequences is in the host copy when its curried form is in the coinduced module",
			"(λx:((num → C) → B). "+
				"    «curryHeadTail»(x) ∈ function_module(M, G.carrier).carrier ∧ "+
				"    «uncurryHeadTail»(«curryHeadTail»(x)) = x) = "+
				"(λx:((num → C) → B). «curryHeadTail»(x) ∈ function_module(M, G.carrier).carrier)",
			Funext(),
			a.ForEach(func(x *Expr[W]) Action { return By(uncurried) }))
		inclusion := a.Have(
			"M embeds in its coinduced module, equivariantly and linearly",
			"group_module_homomorphism(R, "+
				"    G, "+
				"    M, "+
				"    act, "+
				"    function_module(M, G.carrier), "+
				"    coinduced_action(G, M), "+
				"    «coinducedEmbeddingMap»)",
			By(given, CoinducedEmbedding.At(R, G, M, act)))
		coinducedModule := group_module.GroupModuleHomTarget.Read(inclusion)
		transport := a.Conjuncts(
			a.Have(
				"uncurrying and currying are inverse equivariant "+
					"linear maps of the coinduced module and its host copy",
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
					coinducedModule,
					curried,
					carrier,
					At(group_module.GroupModuleEmbeddingTransport, R, G, coinduced, coinducedAction, uncurry, curry))),
			"uncurrying is equivariant and linear",
			"and so is currying")
		uncurryHom, curryHom := transport[0], transport[1]
		retraction := a.Have(
			"evaluation at the identity is linear",
			"module_homomorphism(R, function_module(M, G.carrier), M, λy:(C → ((num → C) → B)). y(G.one))",
			By(
				group_module.GroupModuleModule.Read(given),
				function_module.FunctionModuleEvaluation.At(
					R, M, a.TermAs[Set[C]]("G.carrier"), a.TermAs[C]("G.one"))))
		evaluation := a.Have(
			"evaluating the curried form at the identity is the host evaluation",
			"((λy:(C → ((num → C) → B)). y(G.one)) ∘ «curryHeadTail») = «sameHostEvaluation»",
			Funext(),
			a.ForEach(func(x *Expr[W]) Action { return Chain(Simp(Fwd(functions.ComposeApply)), Basic()) }))
		fixes := a.Have(
			"evaluation at the identity undoes the embedding",
			"∀u:((num → C) → B). u ∈ M.carrier ⇒ «sameHostEvaluation»(«sameHostEmbedding»(u)) = u",
			Derive(func(b *Argument) {
				u := b.FixAs[W]("u")
				member := b.Assume()
				one := b.Have(
					"the identity of G lies in G",
					"G.one ∈ G.carrier",
					By(group.OneIn.Read(group_action.ActingGroup.Read(action))))
				b.Show(
					"the embedding at the identity is the identity acting on u",
					Simp(Fwd(curried), Fwd(one)),
					By(action, member, group_action.ActOne.At(G, b.TermAs[Set[W]]("M.carrier"), act, u)))
			}))
		acyclic := a.Have(
			"the host copy has no cohomology in positive degrees on any subgroup",
			Statement{
				Binders:    "∀H:set(C). ∀n:num.",
				Hypotheses: []string{"subgroup(G, H)"},
				Conclusion: "cocycles(«coinducedSubgroupComplex»(H), n + 1) = " +
					"coboundaries(«coinducedSubgroupComplex»(H), n + 1)",
			},
			Derive(func(b *Argument) {
				H := b.FixAs[Set[C]]("H")
				n := b.FixAs[Nat]("n")
				subgroup := b.Assume()
				K := b.TermAs[GroupOps[C]]("restrict_group(G, H)")
				restricted := b.Have(
					"the coinduced action restricts to H",
					"group_module(R, restrict_group(G, H), function_module(M, G.carrier), coinduced_action(G, M))",
					By(
						coinducedModule,
						subgroup,
						At(group_module.GroupModuleRestrict, R, G, coinduced, coinducedAction, H)))
				restrictedTransport := b.Have(
					"so uncurrying and currying are equivariant on H",
					"group_module_homomorphism(R, "+
						"    restrict_group(G, H), "+
						"    function_module(M, G.carrier), "+
						"    coinduced_action(G, M), "+
						"    «coinducedRecord», "+
						"    «coinducedStepAction», "+
						"    «uncurryHeadTail») ∧ "+
						"group_module_homomorphism(R, "+
						"    restrict_group(G, H), "+
						"    «coinducedRecord», "+
						"    «coinducedStepAction», "+
						"    function_module(M, G.carrier), "+
						"    coinduced_action(G, M), "+
						"    «curryHeadTail»)",
					By(
						restricted,
						curried,
						carrier,
						At(group_module.GroupModuleEmbeddingTransport, R, K, coinduced, coinducedAction, uncurry, curry)))
				vanishes := b.Have(
					"the coinduced module has no cohomology in degree n + 1 on H",
					"cocycles(group_cochain_complex(R, "+
						"        restrict_group(G, H), "+
						"        function_module(M, G.carrier), "+
						"        coinduced_action(G, M)), "+
						"    n + 1) = "+
						"coboundaries(group_cochain_complex(R, "+
						"        restrict_group(G, H), "+
						"        function_module(M, G.carrier), "+
						"        coinduced_action(G, M)), "+
						"    n + 1)",
					By(
						group_action.ActingGroup.Read(action),
						subgroup,
						group_module.GroupModuleModule.Read(given),
						At(coinducedRestrictAcyclic, R, G, M, H, n)))
				b.Show(
					"and the host copy is a retract of it",
					By(
						restrictedTransport,
						uncurried,
						vanishes,
						At(
							SplitCoefficientAcyclicity,
							R,
							K,
							coinduced,
							host,
							coinducedAction,
							hostAction,
							uncurry,
							curry,
							b.TermAs[Nat]("n + 1"))))
			}))
		a.Show(
			"the embedding through the host copy splits by evaluation "+
				"at the identity, and the host copy is acyclic on subgroups",
			By(
				inclusion,
				uncurryHom,
				fixes,
				group_module.GroupModuleHomLinear.Read(curryHom),
				retraction,
				evaluation,
				acyclic,
				At(
					group_module.GroupCoefficientHomCompose,
					R,
					G,
					M,
					coinduced,
					host,
					act,
					coinducedAction,
					hostAction,
					embedding,
					uncurry),
				module_homomorphism.HomCompose.At(R, host, coinduced, M, curry, atIdentity)))
	}),
})}
