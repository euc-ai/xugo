// Inflation along a homomorphism of groups. A homomorphism φ: G → Q and a
// module N of Q inside a module M of G, Q acting through φ as G does, give
// a cochain map from the cochains of Q to those of G: pull back along φ,
// then include N in M. The quotient map G → G/H with the invariants of H
// is the case of inflation. Pulling back along two maps in turn is pulling
// back along their composite, and along a map that is the identity on the
// group it is the identity on cochains.

package inflation_restriction

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group_action"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/quotient_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/cochain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/function_module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/group_cohomology"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/group_module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/registry"
)

// InflationCochainMap — pulling cochains back along a homomorphism φ: G → Q
// is a cochain map from the cochains of Q with values in N to those of G
// with values in M, when N sits in M linearly and Q acts on N through φ as G
// acts on M.
var InflationCochainMap = inflationCochainMapThm{family.Add(registry.ProofEntry{
	Name: "InflationCochainMap",
	Key:  "prop_d638a7597fea3540",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). " +
			"∀G:group_ops(C). " +
			"∀M:module_ops(A, B). " +
			"∀act:(C → B → B). " +
			"∀Q:group_ops(D). " +
			"∀N:module_ops(A, B). " +
			"∀β:(D → B → B). " +
			"∀φ:(C → D).",
		Hypotheses: []string{
			"group_module(R, G, M, act)",
			"group_module(R, Q, N, β)",
			"group_homomorphism(G, Q, φ)",
			"module_homomorphism(R, N, M, λx:B. x)",
			"∀g:C. ∀x:B. g ∈ G.carrier ∧ x ∈ N.carrier ⇒ β(φ(g), x) = act(g, x)",
		},
		Conclusion: "cochain_map(R, «source», «target», λn:num. group_cochain_pullback(G, M, φ, n))",
		Abbrev: Abbrev{
			{Name: "source", Text: "group_cochain_complex(R, Q, N, β)"},
			{Name: "pulled", Text: "group_cochain_complex(R, G, N, λg:C. β(φ(g)))"},
			{Name: "target", Text: "group_cochain_complex(R, G, M, act)"},
		},
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		G *Expr[GroupOps[C]],
		M *Expr[ModuleOps[A, B]],
		act *Arrow2[C, B, B],
		Q *Expr[GroupOps[D]],
		N *Expr[ModuleOps[A, B]],
		β *Arrow2[D, B, B],
		φ *Arrow[C, D],
		acted, quotientActed, hom, included, compatible Fact,
	) {
		pulledAction := a.TermAs[Fun2[C, B, B]]("λg:C. β(φ(g))")
		pulled := a.Have(
			"G acts on N through φ",
			"group_module(R, G, N, λg:C. β(φ(g)))",
			By(hom, quotientActed, At(group_module.GroupModuleAlongHom, R, G, Q, N, β, φ)))
		equivariant := a.Have(
			"the inclusion of N in M is equivariant for G",
			"group_module_homomorphism(R, G, N, λg:C. β(φ(g)), M, act, λx:B. x)",
			group_module.GroupModuleHomomorphismDef.Intro(By(pulled, acted, included, compatible)))
		pullback := a.Have(
			"pulling back along φ is a cochain map into the cochains of G with values in N",
			"cochain_map(R, «source», «pulled», λn:num. group_cochain_pullback(G, N, φ, n))",
			By(hom, quotientActed, pulled, At(group_cohomology.GroupHomCochainPullback, R, G, Q, N, β, φ)))
		inclusion := a.Have(
			"including the values is a cochain map",
			"cochain_map(R, «pulled», «target», λn:num. λc:((num → C) → B). c)",
			By(
				equivariant,
				At(
					group_cohomology.GroupCoefficientCochainMap,
					R,
					G,
					N,
					pulledAction,
					M,
					act,
					a.TermAs[Fun[B, B]]("λx:B. x"))))
		composite := a.Have(
			"so is the composite",
			"cochain_map(R, «source», «target», λn:num. group_cochain_pullback(G, N, φ, n))",
			By(pullback, inclusion, cochain_complex.CochainMapCompose))
		zero := a.Have(
			"N and M have one zero",
			"N.zero = M.zero",
			By(module_homomorphism.HomZero.Read(included)))
		mask := a.Have(
			"the pullback reads its module only through the zero",
			"(λn:num. group_cochain_pullback(G, N, φ, n)) = (λn:num. group_cochain_pullback(G, M, φ, n))",
			Simp(Fwd(group_cohomology.GroupCochainPullbackDef), Fwd(zero)),
			Basic())
		a.Show(
			"so the composite is pullback along φ",
			By(Normalized, composite, mask))
	}),
})}

// cochainPullbackCompose — pulling a cochain back along g and then along a
// homomorphism f is pulling it back along any map that agrees with g ∘ f
// on the group, the two modules having one zero.
var cochainPullbackCompose = cochainPullbackComposeThm{family.Add(registry.ProofEntry{
	Name: "cochainPullbackCompose",
	Key:  "prop_81257875eb294dab",
	Build: family.Theorem(Statement{
		Binders: "∀K:group_ops(E). " +
			"∀H:group_ops(D). " +
			"∀M N:module_ops(A, B). " +
			"∀f:(E → D). " +
			"∀g:(D → C). " +
			"∀h:(E → C). " +
			"∀n:num. " +
			"∀u:((num → C) → B).",
		Hypotheses: []string{
			"group_homomorphism(K, H, f)",
			"N.zero = M.zero",
			"∀x:E. x ∈ K.carrier ⇒ g(f(x)) = h(x)",
		},
		Conclusion: "group_cochain_pullback(K, M, f, n, group_cochain_pullback(H, N, g, n, u)) = " +
			"group_cochain_pullback(K, M, h, n, u)",
	}, func(
		a *Argument,
		K *Expr[GroupOps[E]],
		H *Expr[GroupOps[D]],
		M, N *Expr[ModuleOps[A, B]],
		f *Arrow[E, D],
		g *Arrow[D, C],
		h *Arrow[E, C],
		n *Expr[Nat],
		u *Arrow[Fun[Nat, C], B],
		hom, zero, agree Fact,
	) {
		groupK := group_homomorphism.Source.Read(hom)
		a.Do(Funext())
		t := a.FixAs[Fun[Nat, E]]("t")
		a.Cases(a.Term("t ∈ group_tuples(K, n)"))
		a.When(
			"on a tuple of K",
			func(b *Argument, tuple Fact) {
				image := b.Have(
					"f carries it to a tuple of H",
					"(λj:num. f(t(j))) ∈ group_tuples(H, n)",
					By(hom, tuple, At(group_cohomology.GroupTupleImages, K, H, f, n, t)))
				entries := b.Have(
					"every entry of a tuple is in K",
					"∀j:num. t(j) ∈ K.carrier",
					Derive(func(c *Argument) {
						j := c.FixAs[Nat]("j")
						bounds := c.Conjuncts(
							c.Unfolded(tuple, group_cohomology.GroupTuplesDef),
							"the entries below n are in K",
							"the later ones are the identity")
						c.Cases(c.Term("j < n"))
						c.When(
							"an entry below n",
							func(d *Argument, below Fact) {
								d.Show(
									"it is in K",
									By(below, bounds[0].At(j)))
							})
						c.Otherwise(
							"the padding",
							func(d *Argument, notBelow Fact) {
								later := d.Have(
									"j is at least n",
									"n ≤ j",
									ByArith(notBelow))
								d.Show(
									"the identity is in K",
									By(Normalized, later, bounds[1].At(j), group.OneIn.Read(groupK)))
							})
					}))
				same := b.Have(
					"g ∘ f and h agree along the tuple",
					"(λj:num. g(f(t(j)))) = (λj:num. h(t(j)))",
					Funext(),
					Derive(func(c *Argument) {
						j := c.FixAs[Nat]("j")
						c.Show(
							"g ∘ f agrees with h on K",
							By(entries.At(j), agree))
					}))
				b.Show(
					"both read u at the same tuple",
					Simp(Fwd(group_cohomology.GroupCochainPullbackDef), Fwd(tuple), Fwd(image)),
					same.Rw(),
					Basic())
			})
		a.Otherwise(
			"off the tuples of K",
			func(b *Argument, off Fact) {
				b.Show(
					"both are the zero",
					Simp(Fwd(group_cohomology.GroupCochainPullbackDef), Fwd(off)),
					By(zero))
			})
	}),
})}

// cochainPullbackIdentity — pulling a cochain back along a map that is the
// identity on the group gives the cochain back.
var cochainPullbackIdentity = cochainPullbackIdentityThm{family.Add(registry.ProofEntry{
	Name: "cochainPullbackIdentity",
	Key:  "prop_4f64ae522cda1aed",
	Build: family.Theorem(Statement{
		Binders: "∀K:group_ops(C). ∀M:module_ops(A, B). ∀h:(C → C). ∀n:num. ∀u:((num → C) → B).",
		Hypotheses: []string{
			"group_on(K)",
			"∀x:C. x ∈ K.carrier ⇒ h(x) = x",
			"u ∈ fun_module(M.zero, M.carrier, group_tuples(K, n))",
		},
		Conclusion: "group_cochain_pullback(K, M, h, n, u) = u",
	}, func(
		a *Argument,
		K *Expr[GroupOps[C]],
		M *Expr[ModuleOps[A, B]],
		h *Arrow[C, C],
		n *Expr[Nat],
		u *Arrow[Fun[Nat, C], B],
		groupK, identity, cochain Fact,
	) {
		a.Do(Funext())
		a.FixAs[Fun[Nat, C]]("t")
		a.Cases(a.Term("t ∈ group_tuples(K, n)"))
		a.When(
			"on a tuple of K",
			func(b *Argument, tuple Fact) {
				fixed := b.Have(
					"h fixes every entry of the tuple",
					"(λj:num. h(t(j))) = t",
					Funext(),
					Derive(func(c *Argument) {
						j := c.FixAs[Nat]("j")
						bounds := c.Conjuncts(
							c.Unfolded(tuple, group_cohomology.GroupTuplesDef),
							"the entries below n are in K",
							"the later ones are the identity")
						c.Cases(c.Term("j < n"))
						c.When(
							"an entry below n",
							func(d *Argument, below Fact) {
								d.Show(
									"h fixes it",
									By(below, bounds[0].At(j), identity))
							})
						c.Otherwise(
							"the padding",
							func(d *Argument, notBelow Fact) {
								later := d.Have(
									"j is at least n",
									"n ≤ j",
									ByArith(notBelow))
								d.Show(
									"h fixes the identity",
									By(later, bounds[1].At(j), group.OneIn.Read(groupK), identity))
							})
					}))
				b.Show(
					"u is read at t itself",
					Simp(Fwd(group_cohomology.GroupCochainPullbackDef), Fwd(tuple)),
					fixed.Rw(),
					Basic())
			})
		a.Otherwise(
			"off the tuples of K",
			func(b *Argument, off Fact) {
				b.Show(
					"a cochain vanishes there",
					Simp(Fwd(group_cohomology.GroupCochainPullbackDef), Fwd(off)),
					BySets(off, cochain, function_module.FunModuleDef))
			})
	}),
})}

// quotientInflationCochainMap — inflation from the quotient by a normal
// subgroup H, with values in the invariants of H, is a cochain map.
var quotientInflationCochainMap = quotientInflationCochainMapThm{family.Add(registry.ProofEntry{
	Name: "quotientInflationCochainMap",
	Key:  "prop_7ad70fac48723626",
	Build: family.Theorem(Statement{
		Binders:    "∀R:ring_ops(A). ∀G:group_ops(C). ∀M:module_ops(A, B). ∀act:(C → B → B). ∀H:set(C).",
		Hypotheses: []string{"group_module(R, G, M, act)", "normal_subgroup(G, H)"},
		Conclusion: "cochain_map(R, " +
			"    «quotient complex», " +
			"    «ambient complex», " +
			"    λn:num. group_cochain_pullback(G, M, coset_map(G.mul, H), n))",
		Abbrev: Abbrev{
			{Name: "invariants", Text: "group_invariants(restrict_group(G, H), M.carrier, act)"},
			{Name: "fixed module", Text: "restrict_module(M, «invariants»)"},
			{Name: "quotient complex", Text: "group_cochain_complex(R, " +
				"    quotient_group(G, H), " +
				"    «fixed module», " +
				"    coset_action(act))"},
			{Name: "ambient complex", Text: "group_cochain_complex(R, G, M, act)"},
		},
	}, func(
		b *Argument,
		R *Expr[RingOps[A]],
		G *Expr[GroupOps[C]],
		M *Expr[ModuleOps[A, B]],
		act *Arrow2[C, B, B],
		H *Expr[Set[C]],
		acted, normal Fact,
	) {
		action := group_module.GroupModuleAction.Read(acted)
		groupOn := group_action.ActingGroup.Read(action)
		sub := b.Have(
			"H is a subgroup",
			"subgroup(G, H)",
			By(group.NormalSubgroupSubgroup.Read(normal)))
		hModule := b.Have(
			"H acts on M",
			"group_module(R, restrict_group(G, H), M, act)",
			By(acted, sub, At(group_module.GroupModuleRestrict, R, G, M, act, H)))
		linear := b.Have(
			"the invariants sit in M linearly",
			"module_homomorphism(R, «fixed module», M, λx:B. x)",
			By(
				group_module.GroupModuleModule.Read(acted),
				group_module.GroupInvariantsSubmodule.Read(hModule),
				module_homomorphism.HomRestrictSource.At(
					R, M, M, b.TermAs[Fun[B, B]]("λx:B. x"), b.TermAs[Set[B]]("«invariants»")),
				module_homomorphism.HomIdentity.At(R, M),
				functions.IdentityApply))
		commute := b.Have(
			"a coset acts on an invariant through any representative",
			Statement{
				Binders: "∀g:C. ∀x:B.",
				Hypotheses: []string{
					"g ∈ G.carrier",
					"x ∈ «fixed module».carrier",
				},
				Conclusion: "coset_action(act, coset_map(G.mul, H)(g), x) = act(g, x)",
			},
			Derive(func(c *Argument) {
				g, x := c.FixAs[C]("g"), c.FixAs[B]("x")
				c.Show(
					"read the coset action at the representative g",
					By(
						action,
						sub,
						c.Assume(),
						module_record.RestrictModuleFields,
						At(group_module.CosetActionOnRepresentative, G, b.TermAs[Set[B]]("M.carrier"), act, H, g, x)))
			}))
		quotientModule := b.Have(
			"the quotient acts on the invariants",
			"group_module(R, quotient_group(G, H), «fixed module», coset_action(act))",
			By(acted, normal, At(group_module.QuotientInvariantsModule, R, G, M, act, H)))
		projection := b.Have(
			"the projection is a homomorphism onto the quotient",
			"group_homomorphism(G, quotient_group(G, H), coset_map(G.mul, H))",
			By(groupOn, normal, quotient_group.QuotientProjectionOn.At(G, H)))
		b.Show(
			"inflation is pullback along the projection",
			By(
				acted,
				quotientModule,
				projection,
				linear,
				commute,
				At(InflationCochainMap,
					R, G, M, act,
					b.TermAs[GroupOps[Set[C]]]("quotient_group(G, H)"),
					b.TermAs[ModuleOps[A, B]]("«fixed module»"),
					b.TermAs[Fun2[Set[C], B, B]]("coset_action(act)"),
					b.TermAs[Fun[C, Set[C]]]("coset_map(G.mul, H)"))))
	}),
})}

// groupModuleCongruence — a module of a group stays one under any action
// that agrees with its own on the group and the module: the laws read the
// action nowhere else.
var groupModuleCongruence = groupModuleCongruenceThm{family.Add(registry.ProofEntry{
	Name: "groupModuleCongruence",
	Key:  "prop_bfd052c9ec8fcdef",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). ∀G:group_ops(C). ∀M:module_ops(A, B). ∀act act':(C → B → B).",
		Hypotheses: []string{
			"group_module(R, G, M, act)",
			"∀g:C. ∀x:B. g ∈ G.carrier ∧ x ∈ M.carrier ⇒ act'(g, x) = act(g, x)",
		},
		Conclusion: "group_module(R, G, M, act')",
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		G *Expr[GroupOps[C]],
		M *Expr[ModuleOps[A, B]],
		act, actPrime *Arrow2[C, B, B],
		acted, agree Fact,
	) {
		action := group_module.GroupModuleAction.Read(acted)
		X := a.TermAs[Set[B]]("M.carrier")
		groupOn := group_action.ActingGroup.Read(action)
		moved := a.Have(
			"G acts on the carrier by act'",
			"group_action(G, M.carrier, act')",
			group_action.GroupAction.Intro(
				Case(
					"G is a group",
					By(groupOn)),
				Case(
					"act' keeps the carrier",
					Derive(func(b *Argument) {
						g, x := b.FixAs[C]("g"), b.FixAs[B]("x")
						b.Show(
							"act' is act there",
							By(Normalized, b.Assume(), agree.At(g, x), action, group_action.ActIn.At(G, X, act, g, x)))
					})),
				Case(
					"the identity acts trivially",
					Derive(func(b *Argument) {
						x := b.FixAs[B]("x")
						one := b.TermAs[C]("G.one")
						b.Show(
							"act' is act at the identity",
							By(
								b.Assume(),
								group.OneIn.Read(groupOn),
								agree.At(one, x),
								action,
								group_action.ActOne.At(G, X, act, x)))
					})),
				Case(
					"products act one factor after the other",
					Derive(func(b *Argument) {
						g, h, x := b.FixAs[C]("g"), b.FixAs[C]("h"), b.FixAs[B]("x")
						members := b.Assume()
						gh, hx := b.TermAs[C]("G.mul(g, h)"), b.TermAs[B]("act(h, x)")
						b.Show(
							"act' is act at each step",
							By(
								members,
								action,
								group.MulIn.Read(groupOn).AsFact().At(g, h),
								group_action.ActIn.At(G, X, act, h, x),
								agree.At(gh, x),
								agree.At(h, x),
								agree.At(g, hx),
								group_action.ActMul.At(G, X, act, g, h, x)))
					})),
			))
		linear := a.Have(
			"each g acts linearly by act'",
			"∀g:C. g ∈ G.carrier ⇒ module_homomorphism(R, M, M, act'(g))",
			Derive(func(b *Argument) {
				g := b.FixAs[C]("g")
				member := b.Assume()
				b.Show(
					"act'(g) agrees with the linear act(g) on M",
					By(
						member,
						Read(group_module.GroupModuleLinear, acted).At(g),
						agree,
						module_homomorphism.HomCongruence.At(
							R, M, M, b.TermAs[Fun[B, B]]("act(g)"), b.TermAs[Fun[B, B]]("act'(g)"))))
			}))
		a.Show(
			"the laws of a module of G",
			group_module.GroupModuleDef.Intro(By(group_module.GroupModuleModule.Read(acted), moved, linear)))
	}),
})}
