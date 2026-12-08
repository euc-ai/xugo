// split_embedding.go — a module of a group split by an equivariant
// embedding with a linear retraction: the complement of the image is a
// module of the group, and the projection onto it is a homomorphism of
// modules of the group.

package group_module

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group_action"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/submodule"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// SplitGroupModuleProjection — an equivariant embedding i: M → P of modules
// of G with a linear retraction e (e ∘ i the identity on M) splits P: the
// complement ker e is a module of G under the projected action, the
// projection x ↦ x − i(e(x)) is a homomorphism of modules of G onto it, and
// M → P → ker e is exact. The complement stands for the quotient P/M inside
// P's own type, so a degree induction keeps one coefficient type.
var SplitGroupModuleProjection = splitGroupModuleProjectionThm{family.Add(registry.ProofEntry{
	Name: "SplitGroupModuleProjection",
	Key:  "prop_b72f41377fc576ef",
	Build: family.Sections(Statement{
		Binders: "∀R:ring_ops(A). " +
			"∀G:group_ops(C). " +
			"∀M:module_ops(A, B). " +
			"∀P:module_ops(A, D). " +
			"∀act:(C → B → B). " +
			"∀alpha:(C → D → D). " +
			"∀i:(B → D). " +
			"∀e:(D → B).",
		Hypotheses: []string{
			"group_module_homomorphism(R, G, M, act, P, alpha, i)",
			"module_homomorphism(R, P, M, e)",
			"∀u:B. u ∈ M.carrier ⇒ e(i(u)) = u",
		},
		Conclusion: "group_module_homomorphism(R, " +
			"    G, " +
			"    P, " +
			"    alpha, " +
			"    «complement», " +
			"    «projectedAction», " +
			"    «project») ∧ " +
			"injective_on(M.carrier, i) ∧ " +
			"exact_at(«complement».zero, M.carrier, P.carrier, i, «project») ∧ " +
			"image(«project», P.carrier) = «complement».carrier",
		Abbrev: Abbrev{
			{Name: "complement", Text: "restrict_module(P, group_kernel(M.zero, P.carrier, e))"},
			{Name: "project", Text: "λx:D. x + -i(e(x))"},
			{Name: "projectedAction", Text: "λg:C. λz:D. «project»(alpha(g, z))"},
		},
	},
		func(ctx *Script, headline string) *GoalStackNode {
			projectionDecomposition := ctx.Lemma(Statement{
				Binders: "∀R:ring_ops(A). ∀M:module_ops(A, B). ∀P:module_ops(A, D). ∀i:(B → D). ∀e:(D → B).",
				Hypotheses: []string{
					"module_homomorphism(R, M, P, i)",
					"module_homomorphism(R, P, M, e)",
					"∀u:B. u ∈ M.carrier ⇒ e(i(u)) = u",
				},
				Conclusion: "module_homomorphism(R, P, «complement», «project») ∧ " +
					"(∀x:D. x ∈ «complement».carrier ⇒ «project»(x) = x) ∧ " +
					"(∀x:D. x ∈ P.carrier ⇒ «project»(x) + i(e(x)) = x) ∧ " +
					"(∀u:B. u ∈ M.carrier ⇒ «project»(i(u)) = «complement».zero)",
			},
				func(
					a *Argument,
					R *Expr[RingOps[A]],
					M *Expr[ModuleOps[A, B]],
					P *Expr[ModuleOps[A, D]],
					i *Arrow[B, D],
					e *Arrow[D, B],
					embedding, retraction, section Fact,
				) {
					additive := module.AddGroupOn.Read(module_homomorphism.HomSource.Read(retraction))
					idempotent := a.Have(
						"e undoes i ∘ e",
						"∀x:D. x ∈ P.carrier ⇒ e(i(e(x))) = e(x)",
						By(section, retraction, module_homomorphism.HomIn))
					projection := a.Have(
						"the projection is linear onto ker e and fixes ker e",
						"module_homomorphism(R, P, «complement», «project») ∧ "+
							"(∀x:D. x ∈ group_kernel(M.zero, P.carrier, e) ⇒ «project»(x) = x)",
						By(
							embedding,
							retraction,
							idempotent,
							module_homomorphism.KernelRetractionFromInnerInverse.At(R, P, M, e, i)))
					decomposition := a.Have(
						"each x of P is its projection plus i(e(x))",
						"∀x:D. x ∈ P.carrier ⇒ «project»(x) + i(e(x)) = x",
						Derive(func(b *Argument) {
							x := b.FixAs[D]("x")
							member := b.Assume()
							image := b.Have(
								"i(e(x)) lies in P",
								"i(e(x)) ∈ P.carrier",
								By(
									member,
									At(module_homomorphism.HomIn.Read(embedding), b.TermAs[B]("e(x)")),
									At(module_homomorphism.HomIn.Read(retraction), x)))
							b.Show(
								"x − i(e(x)) + i(e(x)) = x",
								By(member, image, At(group.InvMulCancelRightOn.Read(additive), b.TermAs[D]("i(e(x))"), x)))
						}))
					kills := a.Have(
						"the projection kills the image of i",
						"∀u:B. u ∈ M.carrier ⇒ «project»(i(u)) = «complement».zero",
						Derive(func(b *Argument) {
							u := b.FixAs[B]("u")
							member := b.Assume()
							image := b.Have(
								"i(u) lies in P",
								"i(u) ∈ P.carrier",
								By(member, At(module_homomorphism.HomIn.Read(embedding), u)))
							b.Show(
								"i(u) − i(e(i(u))) = i(u) − i(u) = 0",
								Simp(Fwd(module_record.RestrictModuleDef)),
								By(
									Normalized,
									member,
									section,
									image,
									At(
										group.RightInverseOn.Read(module.AddGroupOn.Read(module_homomorphism.HomTarget.Read(embedding))),
										b.TermAs[D]("i(u)"))))
						}))
					a.Show(
						"the projection and its three properties",
						By(projection, decomposition, kills, module_record.RestrictModuleCarrier))
				})
			projectionExactness := ctx.Lemma(Statement{
				Binders: "∀R:ring_ops(A). ∀M:module_ops(A, B). ∀P:module_ops(A, D). ∀i:(B → D). ∀e:(D → B).",
				Hypotheses: []string{
					"module_homomorphism(R, M, P, i)",
					"module_homomorphism(R, P, M, e)",
					"∀u:B. u ∈ M.carrier ⇒ e(i(u)) = u",
				},
				Conclusion: "injective_on(M.carrier, i) ∧ " +
					"exact_at(«complement».zero, M.carrier, P.carrier, i, «project») ∧ " +
					"image(«project», P.carrier) = «complement».carrier",
			},
				func(
					a *Argument,
					R *Expr[RingOps[A]],
					M *Expr[ModuleOps[A, B]],
					P *Expr[ModuleOps[A, D]],
					i *Arrow[B, D],
					e *Arrow[D, B],
					embedding, retraction, section Fact,
				) {
					decomposition := a.Conjuncts(
						GroupPremises(embedding, retraction, section, At(projectionDecomposition, R, M, P, i, e)),
						"the projection is linear onto the complement",
						"it fixes the complement",
						"each x of P is its projection plus i(e(x))",
						"it kills the image of i")
					kernel := a.Have(
						"ker e is a submodule of P",
						"submodule(R, P, group_kernel(M.zero, P.carrier, e))",
						By(retraction, module_homomorphism.KernelSubmodule))
					inside := a.Have(
						"so the complement lies in P",
						"«complement».carrier ⊆ P.carrier",
						By(kernel, submodule.SubmoduleSubset, module_record.RestrictModuleCarrier))
					injective := a.Have(
						"i is one-to-one, e undoing it",
						"injective_on(M.carrier, i)",
						Unfold(functions.InjectiveOnDef),
						By(section))
					exact := a.Have(
						"the image of i is the kernel of the projection",
						"exact_at(«complement».zero, M.carrier, P.carrier, i, «project»)",
						Simp(
							Fwd(module_homomorphism.ExactAtDef),
							Fwd(set_basic.Extension),
							Fwd(group_homomorphism.InKernel),
							Fwd(set_basic.InImage)),
						Derive(func(b *Argument) {
							x := b.FixAs[D]("x")
							b.Iff()
							b.Forward(
								"the projection kills i(z)",
								func(c *Argument, image Fact) {
									c.Show(
										"by the decomposition",
										By(
											module_homomorphism.HomIn.Read(embedding),
											image,
											decomposition[3],
											module_record.RestrictModuleFields))
								})
							b.Backward(
								"an x the projection kills is i(e(x))",
								func(c *Argument, killed Fact) {
									c.Take(c.TermAs[B]("e(x)"))
									parts := c.Have(
										"e(x) lies in M and i(e(x)) in P",
										"e(x) ∈ M.carrier ∧ i(e(x)) ∈ P.carrier",
										By(
											killed,
											At(module_homomorphism.HomIn.Read(retraction), x),
											At(module_homomorphism.HomIn.Read(embedding), c.TermAs[B]("e(x)"))))
									c.Show(
										"x = 0 + i(e(x))",
										By(
											parts,
											killed,
											decomposition[2],
											module_record.RestrictModuleFields,
											At(
												group.LeftIdentityOn.Read(module.AddGroupOn.Read(module_homomorphism.HomSource.Read(retraction))),
												c.TermAs[D]("i(e(x))"))))
								})
						}))
					onto := a.Have(
						"the projection is onto the complement, fixing each of its members",
						"image(«project», P.carrier) = «complement».carrier",
						Simp(Fwd(set_basic.Extension), Fwd(set_basic.InImage)),
						Derive(func(b *Argument) {
							b.FixAs[D]("y")
							b.Iff()
							b.Backward(
								"a projection lies in the complement",
								func(c *Argument, image Fact) {
									x, value := c.UnpackAs[D](image, "x")
									c.Show(
										"the projection maps P into the complement",
										By(Normalized, value, At(module_homomorphism.HomIn.Read(decomposition[0]), x)))
								})
							b.Forward(
								"a member of the complement is its own projection",
								func(c *Argument, member Fact) {
									c.Take(c.TermAs[D]("y"))
									c.Show(
										"y lies in P and the projection fixes it",
										By(member, inside, decomposition[1], set_basic.SubsetDef))
								})
						}))
					a.Show(
						"one-to-one, exact, and onto",
						By(injective, exact, onto))
				})
			projectionAbsorbs := ctx.Lemma(Statement{
				Binders: "∀R:ring_ops(A). " +
					"∀G:group_ops(C). " +
					"∀M:module_ops(A, B). " +
					"∀P:module_ops(A, D). " +
					"∀act:(C → B → B). " +
					"∀alpha:(C → D → D). " +
					"∀i:(B → D). " +
					"∀e:(D → B). " +
					"∀g:C. " +
					"∀x:D.",
				Hypotheses: []string{
					"group_module_homomorphism(R, G, M, act, P, alpha, i)",
					"module_homomorphism(R, P, M, e)",
					"∀u:B. u ∈ M.carrier ⇒ e(i(u)) = u",
					"g ∈ G.carrier",
					"x ∈ P.carrier",
				},
				Conclusion: "«projectedAction»(g, «project»(x)) = «projectedAction»(g, x)",
			},
				func(
					a *Argument,
					R *Expr[RingOps[A]],
					G *Expr[GroupOps[C]],
					M *Expr[ModuleOps[A, B]],
					P *Expr[ModuleOps[A, D]],
					act *Arrow2[C, B, B],
					alpha *Arrow2[C, D, D],
					i *Arrow[B, D],
					e *Arrow[D, B],
					equivariant, retraction, section Fact,
					g *Expr[C],
					x *Expr[D],
					inG, inP Fact,
				) {
					embedding := GroupModuleHomLinear.Read(equivariant)
					additive := module.AddGroupOn.Read(module_homomorphism.HomSource.Read(retraction))
					decomposition := a.Conjuncts(
						GroupPremises(embedding, retraction, section, At(projectionDecomposition, R, M, P, i, e)),
						"the projection is linear onto the complement",
						"it fixes the complement",
						"each x of P is its projection plus i(e(x))",
						"it kills the image of i")
					translation := a.Have(
						"g acts linearly on P",
						"module_homomorphism(R, P, P, alpha(g))",
						By(inG, GroupModuleLinear.Read(GroupModuleHomTarget.Read(equivariant))))
					value := a.Have(
						"e(x) lies in M",
						"e(x) ∈ M.carrier",
						By(inP, At(module_homomorphism.HomIn.Read(retraction), x)))
					image := a.Have(
						"so i(e(x)) lies in P",
						"i(e(x)) ∈ P.carrier",
						By(value, At(module_homomorphism.HomIn.Read(embedding), a.TermAs[B]("e(x)"))))
					projected := a.Have(
						"and so does the projection of x",
						"«project»(x) ∈ P.carrier",
						By(
							inP,
							image,
							At(group.InvIn.Read(additive), a.TermAs[D]("i(e(x))")),
							At(group.MulIn.Read(additive), x, a.TermAs[D]("-i(e(x))"))))
					translatedValue := a.Have(
						"g · e(x) lies in M",
						"act(g, e(x)) ∈ M.carrier",
						By(
							inG,
							value,
							At(
								group_action.ActIn.Read(GroupModuleAction.Read(GroupModuleHomSource.Read(equivariant))),
								g,
								a.TermAs[B]("e(x)"))))
					commutes := a.Have(
						"g · i(e(x)) = i(g · e(x))",
						"alpha(g, i(e(x))) = i(act(g, e(x)))",
						By(inG, value, GroupModuleHomEquivariant.Read(equivariant)))
					split := a.Have(
						"g · x is g · project(x) + g · i(e(x))",
						"alpha(g, x) = alpha(g, «project»(x)) + alpha(g, i(e(x)))",
						By(
							projected,
							image,
							inP,
							decomposition[2],
							At(
								module_homomorphism.HomAdd.Read(translation), a.TermAs[D]("«project»(x)"), a.TermAs[D]("i(e(x))"))))
					translates := a.Have(
						"both translates lie in P",
						"alpha(g, «project»(x)) ∈ P.carrier ∧ alpha(g, i(e(x))) ∈ P.carrier",
						By(
							projected,
							image,
							At(module_homomorphism.HomIn.Read(translation), a.TermAs[D]("«project»(x)")),
							At(module_homomorphism.HomIn.Read(translation), a.TermAs[D]("i(e(x))"))))
					projectedSplit := a.Have(
						"projecting the split",
						"«projectedAction»(g, x) = "+
							"«complement».add(«projectedAction»(g, «project»(x)), «projectedAction»(g, i(e(x))))",
						By(
							translates,
							split,
							At(
								module_homomorphism.HomAdd.Read(decomposition[0]),
								a.TermAs[D]("alpha(g, «project»(x))"),
								a.TermAs[D]("alpha(g, i(e(x)))"))))
					vanishes := a.Have(
						"the second part is in the image of i, which the projection kills",
						"«projectedAction»(g, i(e(x))) = «complement».zero",
						By(Normalized, commutes, decomposition[3], translatedValue))
					inComplement := a.Have(
						"the first part lies in the complement",
						"«projectedAction»(g, «project»(x)) ∈ «complement».carrier",
						By(
							translates,
							At(module_homomorphism.HomIn.Read(decomposition[0]), a.TermAs[D]("alpha(g, «project»(x))"))))
					a.Show(
						"so the two projected translates agree",
						By(
							projectedSplit,
							vanishes,
							inComplement,
							At(
								group.RightIdentityOn.Read(
									module.AddGroupOn.Read(module_homomorphism.HomTarget.Read(decomposition[0]))),
								a.TermAs[D]("«projectedAction»(g, «project»(x))"))))
				})
			projectionEquivariant := ctx.Lemma(Statement{
				Binders: "∀R:ring_ops(A). " +
					"∀G:group_ops(C). " +
					"∀M:module_ops(A, B). " +
					"∀P:module_ops(A, D). " +
					"∀act:(C → B → B). " +
					"∀alpha:(C → D → D). " +
					"∀i:(B → D). " +
					"∀e:(D → B).",
				Hypotheses: []string{
					"group_module_homomorphism(R, G, M, act, P, alpha, i)",
					"module_homomorphism(R, P, M, e)",
					"∀u:B. u ∈ M.carrier ⇒ e(i(u)) = u",
				},
				Conclusion: "group_module_homomorphism(R, G, P, alpha, «complement», «projectedAction», «project»)",
			},
				func(
					a *Argument,
					R *Expr[RingOps[A]],
					G *Expr[GroupOps[C]],
					M *Expr[ModuleOps[A, B]],
					P *Expr[ModuleOps[A, D]],
					act *Arrow2[C, B, B],
					alpha *Arrow2[C, D, D],
					i *Arrow[B, D],
					e *Arrow[D, B],
					equivariant, retraction, section Fact,
				) {
					ambient := GroupModuleHomTarget.Read(equivariant)
					action := GroupModuleAction.Read(ambient)
					decomposition := a.Conjuncts(
						GroupPremises(
							GroupModuleHomLinear.Read(equivariant),
							retraction,
							section,
							At(projectionDecomposition, R, M, P, i, e)),
						"the projection is linear onto the complement",
						"it fixes the complement",
						"each x of P is its projection plus i(e(x))",
						"it kills the image of i")
					kernel := a.Have(
						"ker e is a submodule of P",
						"submodule(R, P, group_kernel(M.zero, P.carrier, e))",
						By(retraction, module_homomorphism.KernelSubmodule))
					inside := a.Have(
						"so the complement lies in P",
						"«complement».carrier ⊆ P.carrier",
						By(kernel, submodule.SubmoduleSubset, module_record.RestrictModuleCarrier))
					linear := a.Have(
						"each projected translation is linear on the complement",
						Statement{
							Binders:    "∀g:C.",
							Hypotheses: []string{"g ∈ G.carrier"},
							Conclusion: "module_homomorphism(R, «complement», «complement», λz:D. «projectedAction»(g, z))",
						},
						Derive(func(b *Argument) {
							b.FixAs[C]("g")
							inG := b.Assume()
							translation := b.Have(
								"g acts linearly on P",
								"module_homomorphism(R, P, P, alpha(g))",
								By(inG, GroupModuleLinear.Read(ambient)))
							restricted := b.Have(
								"and so on the complement, into P",
								"module_homomorphism(R, «complement», P, alpha(g))",
								By(translation, kernel, module_homomorphism.HomRestrictSource))
							complement := b.TermAs[ModuleOps[A, D]]("«complement»")
							b.Show(
								"followed by the projection",
								By(
									restricted,
									decomposition[0],
									module_homomorphism.HomCompose.At(
										R,
										complement,
										P,
										complement,
										b.TermAs[Fun[D, D]]("alpha(g)"),
										b.TermAs[Fun[D, D]]("«project»")),
									functions.ComposeApply))
						}))
					closed := a.Have(
						"the projected translations keep the complement",
						Statement{
							Binders:    "∀g:C. ∀z:D.",
							Hypotheses: []string{"g ∈ G.carrier", "z ∈ «complement».carrier"},
							Conclusion: "«projectedAction»(g, z) ∈ «complement».carrier",
						},
						By(linear, module_homomorphism.HomIn))
					identity := a.Have(
						"the identity fixes the complement",
						"∀z:D. z ∈ «complement».carrier ⇒ «projectedAction»(G.one, z) = z",
						By(group_action.ActOne.Read(action), inside, decomposition[1], set_basic.SubsetDef))
					products := a.Have(
						"a product acts by its factors in turn",
						Statement{
							Binders:    "∀g h:C. ∀z:D.",
							Hypotheses: []string{"g ∈ G.carrier", "h ∈ G.carrier", "z ∈ «complement».carrier"},
							Conclusion: "«projectedAction»(g * h, z) = «projectedAction»(g, «projectedAction»(h, z))",
						},
						Derive(func(b *Argument) {
							g := b.FixAs[C]("g")
							h := b.FixAs[C]("h")
							z := b.FixAs[D]("z")
							members := b.Assume()
							inP := b.Have(
								"z lies in P",
								"z ∈ P.carrier",
								BySets(inside, members))
							translated := b.Have(
								"so does h · z",
								"alpha(h, z) ∈ P.carrier",
								By(members, inP, At(group_action.ActIn.Read(action), h, z)))
							composed := b.Have(
								"on P, g h acts as h and then g",
								"alpha(g * h, z) = alpha(g, alpha(h, z))",
								By(members, inP, At(group_action.ActMul.Read(action), g, h, z)))
							b.Show(
								"and the projection in between is absorbed",
								By(
									composed,
									members,
									translated,
									equivariant,
									retraction,
									section,
									At(projectionAbsorbs, R, G, M, P, act, alpha, i, e, g, b.TermAs[D]("alpha(h, z)"))))
						}))
					complementAction := a.Have(
						"the projected translations are an action of G on the complement",
						"group_action(G, «complement».carrier, «projectedAction»)",
						group_action.GroupAction.Intro(
							Case(
								"the acting group is G",
								By(group_action.ActingGroup.Read(action))),
							Case(
								"they keep the complement",
								By(closed)),
							Case(
								"the identity fixes it",
								By(identity)),
							Case(
								"and products act in turn",
								By(products)),
						))
					complementModule := a.Have(
						"the complement is a module of G",
						"group_module(R, G, «complement», «projectedAction»)",
						GroupModuleDef.Intro(
							Case(
								"the complement is a module",
								By(module_homomorphism.HomTarget.Read(decomposition[0]))),
							Case(
								"G acts on it",
								By(complementAction)),
							Case(
								"linearly",
								By(linear)),
						))
					a.Show(
						"the projection is a homomorphism of modules of G",
						GroupModuleHomomorphismDef.Intro(
							Case(
								"P is a module of G",
								By(ambient)),
							Case(
								"and so is the complement",
								By(complementModule)),
							Case(
								"the projection is linear",
								By(decomposition[0])),
							Case(
								"and absorbs into the projected translations",
								By(equivariant, retraction, section, At(projectionAbsorbs, R, G, M, P, act, alpha, i, e))),
						))
				})
			return ctx.Theorem(headline,
				func(
					a *Argument,
					R *Expr[RingOps[A]],
					G *Expr[GroupOps[C]],
					M *Expr[ModuleOps[A, B]],
					P *Expr[ModuleOps[A, D]],
					act *Arrow2[C, B, B],
					alpha *Arrow2[C, D, D],
					i *Arrow[B, D],
					e *Arrow[D, B],
					equivariant, retraction, section Fact,
				) {
					a.Show(
						"the projection is a homomorphism of modules of G, and the sequence is exact",
						By(
							equivariant,
							retraction,
							section,
							GroupModuleHomLinear.Read(equivariant),
							At(projectionEquivariant, R, G, M, P, act, alpha, i, e),
							At(projectionExactness, R, M, P, i, e)))
				})
		}),
})}
