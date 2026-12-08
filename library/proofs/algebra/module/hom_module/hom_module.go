// hom_module.go — the module of homomorphisms between two modules on
// sets: the homomorphisms M → N, read as zero off M so that they form a
// set of functions closed under the pointwise operations, which make
// it a module over the same ring. Composing after a homomorphism
// N → L is a homomorphism of these modules, one-to-one when the
// homomorphism is, and exact in the middle of a left-exact sequence:
// Hom(M, −) is left exact. The maps of a commutative ring R, a module
// over itself, into a module W are the multiplications x ↦ x · v by the
// vectors v of W, each determined by its value at one: Hom(R, W) is W.

package hom_module

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/function_module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/submodule"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
	"github.com/euc-ai/xugo/prover/proof"
)

// HomSetDef — `hom_set(R, M, N)`: the homomorphisms M → N that are
// zero off M.
var HomSetDef = homSetDefThm{family.Define(registry.DefEntry{
	Name:  "HomSetDef",
	Const: "hom_set",
	Type:  "ring_ops(A) → module_ops(A, B) → module_ops(A, C) → set(B → C)",
	Key:   "prop_b9f093255ac1536",

	Equations: []string{
		"∀R:ring_ops(A). ∀M:module_ops(A, B). ∀N:module_ops(A, C). " +
			"    hom_set(R, M, N) = " +
			"    {f:(B → C) | module_homomorphism(R, M, N, f) ∧ (∀u:B. u ∉ M.carrier ⇒ f(u) = N.zero)}",
	},
})}

// InHomSet — a map lies in hom_set(R, M, N) exactly when it is a
// homomorphism of M into N that is zero off M: the set-builder of
// HomSetDef, read at one map.
var InHomSet = inHomSetThm{family.Add(registry.ProofEntry{
	Name: "InHomSet",
	Key:  "prop_1344fadcebc0b9e",
	Build: family.Theorem("∀R:ring_ops(A). ∀M:module_ops(A, B). ∀N:module_ops(A, C). ∀g:(B → C). "+
		"    g ∈ hom_set(R, M, N) ⇔ "+
		"    module_homomorphism(R, M, N, g) ∧ (∀u:B. u ∉ M.carrier ⇒ g(u) = N.zero)",
		func(
			a *Argument,
			R *Expr[RingOps[A]],
			M *Expr[ModuleOps[A, B]],
			N *Expr[ModuleOps[A, C]],
			g *Arrow[B, C],
		) {
			a.Show(
				"hom_set gathers the homomorphisms that are zero off M",
				Simp(Fwd(HomSetDef)),
				BySets())
		}),
})}

// HomModuleDef — `hom_module(R, M, N)`: the homomorphisms M → N that are
// zero off M, under the pointwise operations of N.
var HomModuleDef = homModuleDefThm{family.Define(registry.DefEntry{
	Name: "HomModuleDef", Const: "hom_module",
	Key:  "prop_e51b04fb53b29e9",
	Type: "ring_ops(A) → module_ops(A, B) → module_ops(A, C) → module_ops(A, B → C)",
	Equations: []string{
		"∀R:ring_ops(A). ∀M:module_ops(A, B). ∀N:module_ops(A, C). " +
			"    hom_module(R, M, N) = " +
			"    mk_module(fun_add⟨D:B⟩(N.add), " +
			"        fun_zero⟨D:B⟩(N.zero), " +
			"        fun_neg⟨D:B⟩(N.neg), " +
			"        fun_smul⟨D:B⟩(N.smul), " +
			"        hom_set(R, M, N))",
	},
	Deps: []registry.EntryLike{HomSetDef},
})}

// HomSetModuleOn — the homomorphisms form a module under the pointwise
// operations: they are a submodule of the module of all functions into N
// that vanish off M. A homomorphism vanishing off M is such a function,
// its values lying in N; the function module's operations keep a function
// in it, and they keep a homomorphism one, each law of the zero map, of
// f + g, of −f and of c • f being a computation in N at the values of f
// and g — c • f commutes with scaling since the scalars commute.
var HomSetModuleOn = homSetModuleOnThm{family.Add(registry.ProofEntry{
	Name: "HomSetModuleOn",
	Key:  "prop_4d3d39a8ce2e33f",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). ∀M:module_ops(A, B). ∀N:module_ops(A, C).",
		Hypotheses: []string{
			"module_on(R, M)",
			"module_on(R, N)",
		},
		Conclusion: "module_on(R, hom_module(R, M, N))",
	},
		func(
			a *Argument,
			R *Expr[RingOps[A]],
			M *Expr[ModuleOps[A, B]],
			N *Expr[ModuleOps[A, C]],
			modules Fact,
		) {
			parts := a.Conjuncts(
				modules,
				"M is a module over R",
				"and so is N")
			moduleM, moduleN := parts[0], parts[1]

			functionModule := a.Have(
				"the functions into N vanishing off M are a module over R",
				"module_on(R, function_module(N, M.carrier))",
				By(function_module.FunModuleOn.Read(moduleN)))
			pointwise := module.AddGroupOn.Read(functionModule)
			member := a.Have(
				"a member of hom_set is a homomorphism among those "+
					"functions: on M its values lie in N, and off M they are zero",
				"∀f:(B → C). "+
					"    f ∈ hom_set(R, M, N) ⇔ "+
					"    f ∈ fun_module(N.zero, N.carrier, M.carrier) ∧ module_homomorphism(R, M, N, f)",
				Simp(Fwd(InHomSet), Fwd(function_module.FunModuleDef)),
				BySets(module_homomorphism.HomIn, group.OneIn.Read(module.AddGroupOn.Read(moduleN))))

			zeroHom := a.Have(
				"the zero map is a homomorphism",
				"module_homomorphism(R, M, N, fun_zero(N.zero))",
				Simp(Fwd(module_homomorphism.ModuleHomomorphismDef), Fwd(function_module.FunZeroDef)),
				ByChase(Depth(0), moduleM, moduleN))
			zeroIn := a.Have(
				"so it is a member, the zero of the function module",
				"fun_zero(N.zero) ∈ hom_set(R, M, N)",
				By(member.At(a.TermAs[Fun[B, C]]("fun_zero(N.zero)")), group.OneIn.Read(pointwise), zeroHom))
			addIn := a.Have(
				"a sum of members is a member",
				Statement{
					Binders: "∀f g:(B → C).",
					Hypotheses: []string{
						"f ∈ hom_set(R, M, N)",
						"g ∈ hom_set(R, M, N)",
					},
					Conclusion: "fun_add(N.add, f, g) ∈ hom_set(R, M, N)",
				},
				Derive(func(b *Argument) {
					f, g := b.FixAs[Fun[B, C]](), b.FixAs[Fun[B, C]]()
					members := b.Assume()
					homs := b.Have(
						"f and g are homomorphisms",
						"module_homomorphism(R, M, N, f) ∧ module_homomorphism(R, M, N, g)",
						By(member.At(f), member.At(g), members))
					sumHom := b.Have(
						"so is f + g: at u it is f(u) + g(u)",
						"module_homomorphism(R, M, N, fun_add(N.add, f, g))",
						Simp(Fwd(module_homomorphism.ModuleHomomorphismDef), Fwd(function_module.FunAddDef)),
						ByChase(Depth(0), moduleM, moduleN, homs))
					b.Show(
						"so f + g is a member: the function module is closed under the sum",
						By(
							member.At(b.TermAs[Fun[B, C]]("fun_add(N.add, f, g)")),
							member.At(f),
							member.At(g),
							members,
							group.MulIn.Read(pointwise).AsFact().At(f, g),
							sumHom))
				}))
			negIn := a.Have(
				"a negation of a member is a member",
				"∀f:(B → C). f ∈ hom_set(R, M, N) ⇒ fun_neg(N.neg, f) ∈ hom_set(R, M, N)",
				Derive(func(b *Argument) {
					f := b.FixAs[Fun[B, C]]()
					fIn := b.Assume()
					fHom := b.Have(
						"f is a homomorphism",
						"module_homomorphism(R, M, N, f)",
						By(member.At(f), fIn))
					negHom := b.Have(
						"so is -f: at u it is -f(u)",
						"module_homomorphism(R, M, N, fun_neg(N.neg, f))",
						By(module_homomorphism.HomPointwiseNeg.Read(fHom), function_module.FunNegDef))
					b.Show(
						"so -f is a member: the function module is closed under the negation",
						By(
							member.At(b.TermAs[Fun[B, C]]("fun_neg(N.neg, f)")),
							member.At(f),
							fIn,
							group.InvIn.Read(pointwise).AsFact().At(f),
							negHom))
				}))
			smulIn := a.Have(
				"a scaled member is a member",
				Statement{
					Binders: "∀c:A. ∀f:(B → C).",
					Hypotheses: []string{
						"c ∈ R.carrier",
						"f ∈ hom_set(R, M, N)",
					},
					Conclusion: "fun_smul(N.smul, c, f) ∈ hom_set(R, M, N)",
				},
				Derive(func(b *Argument) {
					c, f := b.FixAs[A](), b.FixAs[Fun[B, C]]()
					given := b.Conjuncts(
						b.Assume(),
						"c is a scalar",
						"f is a member")
					scalar, fIn := given[0], given[1]
					fHom := b.Have(
						"f is a homomorphism",
						"module_homomorphism(R, M, N, f)",
						By(member.At(f), fIn))
					scaledHom := b.Have(
						"so is c • f: at u it is c • f(u), and the scalars commute",
						"module_homomorphism(R, M, N, fun_smul(N.smul, c, f))",
						Simp(Fwd(module_homomorphism.ModuleHomomorphismDef), Fwd(function_module.FunSmulDef)),
						ByChase(Depth(0), moduleM, moduleN, scalar, fHom))
					b.Show(
						"so c • f is a member: the function module is closed under scaling",
						By(
							member.At(b.TermAs[Fun[B, C]]("fun_smul(N.smul, c, f)")),
							member.At(f),
							scalar,
							fIn,
							module.SmulIn.Read(functionModule).AsFact().At(c, f),
							scaledHom))
				}))

			inFunctions := a.Have(
				"every member lies in the function module",
				"∀f:(B → C). f ∈ hom_set(R, M, N) ⇒ f ∈ fun_module(N.zero, N.carrier, M.carrier)",
				a.ForEach(func(f *Expr[Fun[B, C]]) Action { return By(member.At(f)) }))
			subgroup := a.Have(
				"the members are a subgroup of the function module under the pointwise addition",
				"subgroup(mk_group(fun_add(N.add), "+
					"        fun_zero(N.zero), "+
					"        fun_neg(N.neg), "+
					"        fun_module(N.zero, N.carrier, M.carrier)), "+
					"    hom_set(R, M, N))",
				By(inFunctions, zeroIn, addIn, negIn, group.SubgroupDef, set_basic.SubsetDef))
			isSubmodule := a.Have(
				"closed under scaling, a submodule of it",
				"submodule(R, function_module(N, M.carrier), hom_set(R, M, N))",
				Simp(
					Fwd(submodule.SubmoduleDef),
					Fwd(module_record.ModuleAdditiveGroupDef),
					Fwd(function_module.FunctionModuleDef),
					Fwd(module_record.ModAddDef),
					Fwd(module_record.ModZeroDef),
					Fwd(module_record.ModNegDef),
					Fwd(module_record.ModSmulDef),
					Fwd(module_record.ModCarrierDef)),
				Derive(func(b *Argument) {
					u, c := b.FixAs[Fun[B, C]](), b.FixAs[A]()
					b.Show(
						"the additive subgroup and the scalar closure give the submodule conditions",
						By(subgroup, smulIn.At(c, u)))
				}))
			restricted := a.Have(
				"hom_module(R, M, N) is the function module restricted to hom_set: the same pointwise operations",
				"hom_module(R, M, N) = restrict_module(function_module(N, M.carrier), hom_set(R, M, N))",
				Simp(
					Fwd(HomModuleDef),
					Fwd(module_record.RestrictModuleDef),
					Fwd(function_module.FunctionModuleDef)),
				Refl())
			a.Show(
				"a submodule is a module on its own",
				restricted.Rw(),
				By(submodule.SubmoduleModuleOn.Read(functionModule), isSubmodule))
		}),
})}

// PostComposeHom — composing after a homomorphism g: N → L is a
// homomorphism Hom(M, N) → Hom(M, L). Both are modules over R, and a
// member f of Hom(M, N) takes its values in N: on M it maps into N, and
// off M its value is N.zero. So g ∘ f is a homomorphism of M into L that
// is zero off M, g carrying N.zero to L.zero; and at each point g carries
// f(u) + h(u) and c • f(u) to the sum and the scaling of its values, the
// pointwise operations of Hom(M, L).
var PostComposeHom = postComposeHomThm{family.Add(registry.ProofEntry{
	Name: "PostComposeHom",
	Key:  "prop_6af221f151a0c807",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). " +
			"∀M:module_ops(A, B). " +
			"∀N:module_ops(A, C). " +
			"∀L:module_ops(A, D). " +
			"∀g:(C → D).",
		Hypotheses: []string{
			"module_on(R, M)",
			"module_homomorphism(R, N, L, g)",
		},
		Conclusion: "module_homomorphism(R, hom_module(R, M, N), hom_module(R, M, L), λf:(B → C). g ∘ f)",
	},
		func(
			a *Argument,
			R *Expr[RingOps[A]],
			M *Expr[ModuleOps[A, B]],
			N *Expr[ModuleOps[A, C]],
			L *Expr[ModuleOps[A, D]],
			g *Arrow[C, D],
			given Fact,
		) {
			parts := a.Conjuncts(
				given,
				"M is a module over R",
				"g is a homomorphism of N into L")
			moduleM, linear := parts[0], parts[1]
			moduleN, moduleL :=
				module_homomorphism.HomSource.Read(linear), module_homomorphism.HomTarget.Read(linear)
			source := a.Have(
				"Hom(M, N) is a module over R",
				"module_on(R, hom_module(R, M, N))",
				By(HomSetModuleOn.At(R, M, N), moduleM, moduleN))
			target := a.Have(
				"and so is Hom(M, L)",
				"module_on(R, hom_module(R, M, L))",
				By(HomSetModuleOn.At(R, M, L), moduleM, moduleL))

			values := a.Have(
				"a member of Hom(M, N) takes its values in N: on M it maps into N, and off M its value is N.zero",
				"∀f:(B → C). ∀u:B. f ∈ hom_set(R, M, N) ⇒ f(u) ∈ N.carrier",
				Derive(func(b *Argument) {
					f, u := b.FixAs[Fun[B, C]](), b.FixAs[B]()
					fIn := b.Assume()
					member := InHomSet.At(R, M, N, f)
					b.Cases(b.Term("u ∈ M.carrier"))
					b.When(
						"on M, f is a homomorphism into N",
						func(c *Argument, uIn Fact) {
							c.Show(
								"f carries u into N",
								By(member, fIn, uIn, module_homomorphism.HomIn.At(R, M, N, f, u)))
						})
					b.Otherwise(
						"off M, f(u) is N.zero, a vector of N",
						func(c *Argument, uOut Fact) {
							zero := c.Have(
								"f vanishes at u",
								"f(u) = N.zero",
								By(member, fIn, uOut))
							c.Show(
								"N.zero lies in N",
								zero.Rw(),
								Cite(group.OneIn.Read(module.AddGroupOn.Read(moduleN))))
						})
				}))
			lands := a.Have(
				"composing after g keeps a member: g ∘ f is a homomorphism of M into L, zero off M",
				"∀f:(B → C). f ∈ hom_set(R, M, N) ⇒ g ∘ f ∈ hom_set(R, M, L)",
				Derive(func(b *Argument) {
					f := b.FixAs[Fun[B, C]]()
					fIn := b.Assume()
					fParts := b.Conjuncts(
						b.Have(
							"f is a homomorphism of M into N that vanishes off M",
							"module_homomorphism(R, M, N, f) ∧ (∀u:B. u ∉ M.carrier ⇒ f(u) = N.zero)",
							By(InHomSet.At(R, M, N, f), fIn)),
						"f is a homomorphism of M into N",
						"f vanishes off M")
					fHom, fZero := fParts[0], fParts[1]
					composite := b.Have(
						"g ∘ f is a homomorphism of M into L, the composite of two homomorphisms",
						"module_homomorphism(R, M, L, g ∘ f)",
						By(module_homomorphism.HomCompose.At(R, M, N, L, f, g), fHom, linear))
					vanishes := b.Have(
						"off M, g ∘ f takes the value g(N.zero), which is L.zero",
						"∀u:B. u ∉ M.carrier ⇒ (g ∘ f)(u) = L.zero",
						Derive(func(c *Argument) {
							u := c.FixAs[B]()
							uOutside := c.Assume()
							c.Show(
								"g carries N.zero to L.zero",
								Simp(Fwd(functions.ComposeApply)),
								GroupPremises(uOutside, fZero.At(u)).Rw(),
								Cite(module_homomorphism.HomZero.Read(linear)))
						}))
					b.Show(
						"so g ∘ f is a member of Hom(M, L)",
						By(InHomSet.At(R, M, L, b.TermAs[Fun[B, D]]("g ∘ f")), composite, vanishes))
				}))
			adds := a.Have(
				"composing after g carries the pointwise sum of members to the pointwise sum of the composites",
				Statement{
					Binders: "∀f h:(B → C).",
					Hypotheses: []string{
						"f ∈ hom_set(R, M, N)",
						"h ∈ hom_set(R, M, N)",
					},
					Conclusion: "g ∘ fun_add(N.add, f, h) = fun_add(L.add, g ∘ f, g ∘ h)",
				},
				Derive(func(b *Argument) {
					f, h := b.FixAs[Fun[B, C]](), b.FixAs[Fun[B, C]]()
					members := b.Assume()
					b.Do(Funext(), Simp(Fwd(functions.ComposeApply), Fwd(function_module.FunAddDef)))
					u := b.FixAs[B]("u")
					b.Show(
						"g(f(u) + h(u)) is g(f(u)) + g(h(u)), f(u) and h(u) lying in N",
						By(
							members,
							values.At(f, u),
							values.At(h, u),
							module_homomorphism.HomAdd.Read(linear).AsFact().At(b.TermAs[C]("f(u)"), b.TermAs[C]("h(u)"))))
				}))
			scales := a.Have(
				"composing after g carries the pointwise scaling of "+
					"a member to the pointwise scaling of the composite",
				Statement{
					Binders: "∀c:A. ∀f:(B → C).",
					Hypotheses: []string{
						"c ∈ R.carrier",
						"f ∈ hom_set(R, M, N)",
					},
					Conclusion: "g ∘ fun_smul(N.smul, c, f) = fun_smul(L.smul, c, g ∘ f)",
				},
				Derive(func(b *Argument) {
					c, f := b.FixAs[A](), b.FixAs[Fun[B, C]]()
					hypotheses := b.Assume()
					b.Do(Funext(), Simp(Fwd(functions.ComposeApply), Fwd(function_module.FunSmulDef)))
					u := b.FixAs[B]("u")
					b.Show(
						"g(c • f(u)) is c • g(f(u)), f(u) lying in N",
						By(
							hypotheses,
							values.At(f, u),
							module_homomorphism.HomSmul.Read(linear).AsFact().At(c, b.TermAs[C]("f(u)"))))
				}))
			a.Show(
				"spelled out at the two modules of homomorphisms, each condition of a homomorphism is a fact above",
				Simp(Fwd(module_homomorphism.ModuleHomomorphismDef)),
				By(source, target, lands, adds, scales))
		}),
})}

// PostComposeInjective — composing after a map one-to-one on N is
// one-to-one on the homomorphisms M → N: two homomorphisms with one
// composite agree on M, where their values lie in N and g separates them,
// and off M both are zero.
var PostComposeInjective = postComposeInjectiveThm{family.Add(registry.ProofEntry{
	Name: "PostComposeInjective",
	Key:  "prop_7d8615e68bc506da",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). ∀M:module_ops(A, B). ∀N:module_ops(A, C). ∀g:(C → D). ∀f h:(B → C).",
		Hypotheses: []string{
			"injective_on(N.carrier, g)",
			"f ∈ hom_set(R, M, N)",
			"h ∈ hom_set(R, M, N)",
			"g ∘ f = g ∘ h",
		},
		Conclusion: "f = h",
	},
		func(
			a *Argument,
			R *Expr[RingOps[A]],
			M *Expr[ModuleOps[A, B]],
			N *Expr[ModuleOps[A, C]],
			g *Arrow[C, D],
			f, h *Arrow[B, C],
			given Fact,
		) {
			parts := a.Conjuncts(
				given,
				"g is one-to-one on N",
				"f is a homomorphism of M into N, zero off M",
				"so is h",
				"g ∘ f = g ∘ h")
			oneToOne, fIn, hIn, composites := parts[0], parts[1], parts[2], parts[3]
			fMember := a.Conjuncts(
				a.Simplified(fIn, Fwd(InHomSet)),
				"f is a homomorphism of M into N",
				"f vanishes off M")
			hMember := a.Conjuncts(
				a.Simplified(hIn, Fwd(InHomSet)),
				"h is a homomorphism of M into N",
				"h vanishes off M")
			separates := a.Unfolded(oneToOne, functions.InjectiveOnDef)
			a.Do(Funext())
			u := a.FixAs[B]("u")
			a.Cases(a.Term("u ∈ M.carrier"))
			a.When(
				"on M, f(u) and h(u) lie in N, and g takes them to one value",
				func(b *Argument, uIn Fact) {
					um := proof.MemberOf(u, uIn)
					atU := b.Have(
						"g ∘ f and g ∘ h agree at u",
						"(g ∘ f)(u) = (g ∘ h)(u)",
						composites.Rw(),
						Basic())
					b.Show(
						"g separates f(u) and h(u), two points of N",
						By(
							separates.At(f.Apply(u), h.Apply(u)),
							b.Simplified(atU, Fwd(functions.ComposeApply)),
							module_homomorphism.HomIn.Read(fMember[0]).At(um),
							module_homomorphism.HomIn.Read(hMember[0]).At(um)))
				})
			a.Otherwise(
				"off M, f(u) and h(u) are both N.zero",
				func(b *Argument, uOut Fact) {
					b.Show(
						"f(u) = N.zero = h(u)",
						CalcEq(
							Leg(
								b.TermAs[C]("N.zero"),
								"f vanishes off M",
								By(fMember[1].At(u), uOut)),
							FinalLeg(
								"and so does h",
								By(hMember[1].At(u), uOut)),
						))
				})
		}),
})}

// HomLeftExact — Hom(M, −) is exact in the middle of a left-exact
// sequence: for i: N → L linear and one-to-one with image the kernel of
// a map p: L → K that keeps zero, the homomorphisms M → L that p kills
// are those through i. A homomorphism h that p kills takes M into the
// kernel of p, the image of i, and so lifts through the inverse of i on
// that image.
var HomLeftExact = homLeftExactThm{family.Add(registry.ProofEntry{
	Name: "HomLeftExact",
	Key:  "prop_ea5ab2f016974682",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). " +
			"∀M:module_ops(A, B). " +
			"∀N:module_ops(A, C). " +
			"∀L:module_ops(A, D). " +
			"∀K:module_ops(A, E). " +
			"∀i:(C → D). " +
			"∀p:(D → E).",
		Hypotheses: []string{
			"module_on(R, M)",
			"module_homomorphism(R, N, L, i)",
			"p(L.zero) = K.zero",
			"injective_on(N.carrier, i)",
			"exact_at(K.zero, N.carrier, L.carrier, i, p)",
		},
		Conclusion: "exact_at(fun_zero⟨D:B⟩(K.zero), " +
			"    hom_set(R, M, N), " +
			"    hom_set(R, M, L), " +
			"    λf:(B → C). i ∘ f, " +
			"    λf:(B → D). p ∘ f)",
	},
		func(a *Argument, R *Expr[RingOps[A]], M *Expr[ModuleOps[A, B]], N *Expr[ModuleOps[A, C]],
			L *Expr[ModuleOps[A, D]], K *Expr[ModuleOps[A, E]], i *Arrow[C, D], p *Arrow[D, E],
			source module.ModuleFact[on.R, on.M], iLinear, pZero, oneToOne, exact Fact) {
			kZero := a.TermAs[E]("K.zero")
			nCarrier, lCarrier := a.TermAs[Set[C]]("N.carrier"), a.TermAs[Set[D]]("L.carrier")
			// Exactness is an equation of two sets of maps, the image of i ∘ − and the
			// kernel of p ∘ −; equal sets have the same members, so each h is in both or neither.
			a.Do(Simp(Fwd(module_homomorphism.ExactAtDef)), Simp(Fwd(set_basic.Extension)))
			h := a.FixAs[Fun[B, D]]("h")
			a.Iff()
			a.Backward(
				"a homomorphism killed by p lifts through the inverse of i onto its image",
				func(b *Argument, killed Fact) {
					kernel := b.Have(
						"h is normalized and p kills it",
						"h ∈ hom_set(R, M, L) ∧ p ∘ h = fun_zero(K.zero)",
						BySets(killed, group_homomorphism.InKernel))
					hLinear := b.Have(
						"h is linear",
						"module_homomorphism(R, M, L, h)",
						BySets(kernel, InHomSet.At(R, M, L, h)))
					I, imageDef := b.LetAs[Set[D]]("I", "image(i, N.carrier)")
					restricted := b.TermAs[ModuleOps[A, D]]("restrict_module(L, I)")
					inverse := b.TermAs[Fun[D, C]]("inverse_on(N.carrier, i)")
					ontoImage := b.Have(
						"i identifies N with its image in L",
						"module_isomorphism(R, N, restrict_module(L, I), i)",
						By(
							Normalized,
							imageDef,
							oneToOne,
							iLinear,
							module_homomorphism.IsomorphismOntoImage.At(R, N, L, i)))
					valuesInImage := b.Have(
						"h takes every point of M into the image of i",
						"∀x:B. x ∈ M.carrier ⇒ h(x) ∈ I",
						Derive(func(c *Argument) {
							x := c.FixAs[B]("x")
							xIn := c.Assume()
							valueInKernel := c.Have(
								"h(x) lies in L and is killed by p",
								"h(x) ∈ L.carrier ∧ p(h(x)) = K.zero",
								By(
									xIn,
									kernel,
									module_homomorphism.HomIn.Read(hLinear).At(proof.MemberOf(x, xIn)),
									functions.ComposeApply.At(p, h),
									function_module.FunZeroDef.At(kZero, x)))
							c.Show(
								"exactness places h(x) in I",
								BySets(
									imageDef,
									valueInKernel,
									exact,
									module_homomorphism.ExactAtDef.At(
										kZero, nCarrier, lCarrier, i, p),
									group_homomorphism.InKernel.At(
										kZero, lCarrier, p, c.TermAs[D]("h(x)"))))
						}))
					corestricted := b.Have(
						"h is linear into the image submodule",
						"module_homomorphism(R, M, restrict_module(L, I), h)",
						By(
							module_homomorphism.ImageSubmodule.Read(iLinear),
							valuesInImage,
							imageDef,
							hLinear,
							module_homomorphism.HomCorestrict.At(R, M, L, h, I)))
					inverseLinear := b.Have(
						"the inverse on the image is linear",
						"module_homomorphism(R, restrict_module(L, I), N, inverse_on(N.carrier, i))",
						By(
							ontoImage,
							module_homomorphism.IsomorphismInverse.At(R, N, restricted, i),
							module_homomorphism.ModuleIsomorphismDef.At(R, restricted, N, inverse)))
					q, qDef := b.LetAs[Fun[B, C]]("q", "inverse_on(N.carrier, i) ∘ h")
					qLinear := b.Have(
						"pulling h back along i gives a linear map into N",
						"module_homomorphism(R, M, N, q)",
						By(
							Normalized,
							qDef,
							corestricted,
							inverseLinear,
							module_homomorphism.HomCompose.At(R, M, restricted, N, h, inverse)))
					qZero := b.Have(
						"the pullback is zero off M because the inverse preserves zero",
						"∀x:B. x ∉ M.carrier ⇒ q(x) = N.zero",
						By(
							module_homomorphism.HomZero.Read(inverseLinear),
							qDef,
							kernel,
							InHomSet.At(R, M, L, h),
							functions.ComposeApply.At(inverse, h)))
					recovers := b.Have(
						"composing the pullback with i recovers h everywhere",
						"i ∘ q = h",
						Derive(func(c *Argument) {
							c.Do(Funext())
							x := c.FixAs[B]("x")
							c.Cases(c.TermAs[Bool]("x ∈ M.carrier"))
							c.When(
								"on M the inverse recovers the point h(x) of the image",
								func(d *Argument, xIn Fact) {
									d.Show(
										"i(q(x)) = h(x)",
										By(
											Normalized,
											valuesInImage.At(x),
											qDef,
											imageDef,
											xIn,
											functions.InverseOnRight.At(nCarrier, i, d.TermAs[D]("h(x)")),
											functions.ComposeApply.At(i, q),
											functions.ComposeApply.At(inverse, h)))
								})
							c.Otherwise(
								"off M both h and i composed with q vanish",
								func(d *Argument, xOut Fact) {
									d.Show(
										"i sends q(x) = N.zero to h(x) = L.zero",
										By(
											module_homomorphism.HomZero.Read(iLinear),
											xOut,
											qZero.At(x),
											kernel,
											InHomSet.At(R, M, L, h),
											functions.ComposeApply.At(i, q)))
								})
						}))
					b.Show(
						"the normalized pullback q witnesses membership in the postcomposition image",
						BySets(qZero, recovers, qLinear, InHomSet.At(R, M, N, q)))
				})
			a.Forward(
				"postcomposition through i is killed by p",
				func(b *Argument, inImage Fact) {
					j, factors := b.ObtainAs[Fun[B, C]](
						"choose a normalized factor j of h through i",
						"∃j:(B → C). j ∈ hom_set(R, M, N) ∧ h = i ∘ j",
						BySets(inImage),
						Named("j"))
					postLinear := b.Have(
						"postcomposing by i is linear on homomorphism modules",
						"module_homomorphism(R, hom_module(R, M, N), hom_module(R, M, L), λf:(B → C). i ∘ f)",
						By(source, iLinear, PostComposeHom.At(R, M, N, L, i)))
					hIn := b.Have(
						"the composite h is normalized",
						"h ∈ hom_set(R, M, L)",
						By(Normalized, factors, module_homomorphism.HomIn.Read(postLinear).AsFact().At(j)))
					jLinear := b.Have(
						"the factor j is linear",
						"module_homomorphism(R, M, N, j)",
						BySets(factors, InHomSet.At(R, M, N, j)))
					killed := b.Have(
						"p kills h on M and off M",
						"p ∘ h = fun_zero(K.zero)",
						Derive(func(c *Argument) {
							c.Do(Funext())
							x := c.FixAs[B]("x")
							c.Cases(c.TermAs[Bool]("x ∈ M.carrier"))
							c.When(
								"on M exactness kills i(j(x))",
								func(d *Argument, xIn Fact) {
									d.Show(
										"p(h(x)) = K.zero",
										By(
											Normalized,
											xIn,
											factors,
											exact,
											module_homomorphism.HomIn.Read(jLinear).At(proof.MemberOf(x, xIn)),
											module_homomorphism.ExactComposeZero.At(
												kZero, nCarrier, lCarrier, i, p, d.TermAs[C]("j(x)")),
											functions.ComposeApply.At(p, h),
											functions.ComposeApply.At(i, j),
											function_module.FunZeroDef.At(kZero, x)))
								})
							c.Otherwise(
								"off M the normalization of h and preservation of zero suffice",
								func(d *Argument, xOut Fact) {
									d.Show(
										"p(h(x)) = p(L.zero) = K.zero",
										By(
											pZero,
											xOut,
											hIn,
											InHomSet.At(R, M, L, h),
											functions.ComposeApply.At(p, h),
											function_module.FunZeroDef.At(kZero, x)))
								})
						}))
					b.Show(
						"h belongs to the kernel of postcomposition by p",
						BySets(
							killed,
							hIn,
							group_homomorphism.InKernel.At(
								b.TermAs[Fun[B, E]]("fun_zero(K.zero)"), b.TermAs[Set[Fun[B, D]]]("hom_set(R, M, L)"),
								b.TermAs[Fun2[Fun[B, D], B, E]]("λf:(B → D). p ∘ f"), h)))
				})
		}),
})}

// ---------------------------------------------------------------------------
// The maps out of the ring: Hom(R, W) is W by evaluation at one
// ---------------------------------------------------------------------------

// RegularHomIsScalarMap — every map of the regular module R into W, zero
// off R, is multiplication by its value at one: on R, x is x · one and the
// map is R-linear, and off R both sides are the zero of W.
var RegularHomIsScalarMap = regularHomIsScalarMapThm{family.Add(registry.ProofEntry{
	Name: "RegularHomIsScalarMap",
	Key:  "prop_1927825a47413c27",
	Build: family.Theorem(Statement{
		Binders:    "∀R:comm_ring_on(A). ∀W:module_ops(A, B). ∀ψ:(A → B). ∀x:A.",
		Hypotheses: []string{"ψ ∈ hom_set(R, regular_module(R), W)"},
		Conclusion: "ψ(x) = COND(x ∈ R.carrier, W.smul(x, ψ(R.one)), W.zero)",
	},
		func(
			a *Argument,
			R comm_ring.CommRingFact[on.R],
			W *Expr[ModuleOps[A, B]],
			ψ *Arrow[A, B],
			x *Expr[A],
			normalized Fact,
		) {
			expanded := a.Unfolded(normalized, HomSetDef)
			linear := a.Have(
				"the normalized map is linear on the regular module",
				"module_homomorphism(R, regular_module(R), W, ψ)",
				By(expanded))
			a.Cases(a.TermAs[Bool]("x ∈ R.carrier"))
			a.When(
				"linearity at x times one determines the map on the carrier",
				func(b *Argument, xIn Fact) {
					b.Show(
						"ψ(x) = x · ψ(one), since x = x · one and ψ is linear",
						By(
							Normalized,
							comm_ring.OneIn.Read(R),
							xIn,
							comm_monoid.RightIdentityOn.Read(comm_ring.MulMonoidOn.Read(R)).AsFact().At(x),
							module_homomorphism.HomSmul.Read(linear).AsFact().At(x, b.TermAs[A]("R.one"))))
				})
			a.Otherwise(
				"the normalized map vanishes off the carrier",
				func(b *Argument, xOut Fact) {
					b.Show(
						"the zero extension determines the remaining values",
						BySets(xOut, expanded))
				})
		}),
})}

// ScalarMapIsRegularHom — for a vector v of a module W over R,
// multiplication x ↦ x · v on R, zero off R, is a map of the regular
// module into W: each condition of a homomorphism is a module law of W
// read at v.
var ScalarMapIsRegularHom = scalarMapIsRegularHomThm{family.Add(registry.ProofEntry{
	Name: "ScalarMapIsRegularHom",
	Key:  "prop_3ec29221a12c5b0",
	Build: family.Theorem(Statement{
		Binders:    "∀R:comm_ring_on(A). ∀W:module_ops(A, B). ∀v:B.",
		Hypotheses: []string{"module_on(R, W)", "v ∈ W.carrier"},
		Conclusion: "(λx:A. COND(x ∈ R.carrier, W.smul(x, v), W.zero)) ∈ hom_set(R, regular_module(R), W)",
	},
		func(a *Argument, R comm_ring.CommRingFact[on.R], W *Expr[ModuleOps[A, B]], v *Expr[B], h Fact) {
			parts := a.Conjuncts(
				h,
				"W is a module over R",
				"v lies in W")
			linear := a.Have(
				"the normalized scalar map is linear",
				"module_homomorphism(R, regular_module(R), W, λx:A. COND(x ∈ R.carrier, W.smul(x, v), W.zero))",
				Unfold(module_homomorphism.ModuleHomomorphismDef),
				SplitConjAll(
					Case(
						"the source, the regular module, is a module over R",
						By(module.RegularModuleOn.Read(R))),
					Case(
						"the target W is a module over R",
						By(parts[0])),
					Case(
						"the map carries R into W: u · v lies in W for u in R",
						Derive(func(b *Argument) {
							u := b.FixAs[A]("u")
							uIn := b.Assume()
							b.Show(
								"scalar multiplication preserves the carrier",
								By(uIn, parts[1], module.SmulIn.Read(parts[0]).AsFact().At(u, v)))
						})),
					Case(
						"the map preserves addition: (u + w) · v = u · v + w · v",
						Derive(func(b *Argument) {
							u, w := b.FixAs[A]("u"), b.FixAs[A]("w")
							inputs := b.Assume()
							b.Show(
								"addition of scalars distributes over v",
								By(
									parts[1],
									inputs,
									comm_ring.AddIn.Read(R).AsFact().At(u, w),
									module.SmulAddRight.Read(parts[0]).AsFact().At(u, w, v)))
						})),
					Case(
						"the map preserves scalar multiplication: (c * u) · v = c · (u · v)",
						Derive(func(b *Argument) {
							c, u := b.FixAs[A]("c"), b.FixAs[A]("u")
							inputs := b.Assume()
							b.Show(
								"the action associates with scalar multiplication",
								By(
									parts[1],
									inputs,
									comm_ring.MulIn.Read(R).AsFact().At(c, u),
									module.SmulMul.Read(parts[0]).AsFact().At(c, u, v)))
						}))))
			a.Show(
				"the map is linear and zero off the regular module",
				BySets(
					linear,
					HomSetDef.At(a.TermAs[RingOps[A]]("R"), a.TermAs[ModuleOps[A, A]]("regular_module(R)"), W)))
		}),
})}
