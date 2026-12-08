// module_sum.go — finite sums in a module on a set: the finite sum of
// a commutative monoid on a set (finite_sum) at the monoid of the
// vectors under + (AddMonoidOn), and the laws that read the module
// itself, its scaling.

package module

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/registry"
)

// ModuleSumIn — a sum of vectors is a vector: finite_sum.ModuleSumIn at the
// monoid of the vectors under + (AddMonoidOn).
var ModuleSumIn = moduleSumInThm{family.Add(registry.ProofEntry{
	Name: "ModuleSumIn",
	Key:  "prop_de6c6d92bf4f1dfb",
	Build: ModuleOn.Law(Statement{
		Binders: "∀s:set(D). ∀F:(D → B).",
		Hypotheses: []string{
			"finite(s)",
			"∀x:D. x ∈ s ⇒ F(x) ∈ M.carrier",
		},
		Conclusion: "module_sum(M.add, M.zero, s, F) ∈ M.carrier",
	},
		func(a *Argument, module ModuleFact[on.R, on.M], s *Expr[Set[D]], F *Arrow[D, B], hypotheses Fact) {
			a.Show(
				"the vectors are a commutative monoid under +, and "+
					"a fold of its members over a finite set is a member",
				By(hypotheses, finite_sum.ModuleSumIn.Read(AddMonoidOn.Read(module)).At(s, F)))
		}),
})}

// ModuleSumConstant — a sum of one vector over a finite index set is that
// vector scaled by the size of the set, the size being the ring's one
// added to itself: v is R.one • v at every index, the sum of these scales
// v by the sum of the ones (ModuleSumSmulRight), and the sum of the ones
// is a constant fold in the scalars' additive monoid.
var ModuleSumConstant = moduleSumConstantThm{family.Add(registry.ProofEntry{
	Name: "ModuleSumConstant",
	Key:  "prop_c9ecf9166e94fa07",
	Build: ModuleOn.Law(Statement{
		Binders: "∀s:set(D). ∀v:B.",
		Hypotheses: []string{
			"finite(s)",
			"v ∈ M.carrier",
		},
		Conclusion: "module_sum(M.add, M.zero, s, λi:D. v) = monoid_pow(R.add, R.zero, R.one, card(s)) • v",
	},
		func(a *Argument, module ModuleFact[on.R, on.M], s *Expr[Set[D]], v *Expr[B], hypotheses Fact) {
			parts := a.Conjuncts(
				hypotheses,
				"s is finite",
				"v is a vector")
			finS, vIn := parts[0], parts[1]
			vM := a.MemberOf[on.M](v, vIn)
			ring := RingOn.Read(module)
			oneIn := comm_ring.OneIn.Read(ring)
			a.Show(
				"write v as R.one • v, factor it out, and count the scalar ones",
				CalcEq(
					Leg(
						a.TermAs[B]("module_sum(M.add, M.zero, s, λi:D. R.one • v)"),
						"the ring's one scales v to v",
						By(SmulOne.Read(module).At(vM), finite_sum.ModuleSumCongruence)),
					Leg(
						a.TermAs[B]("module_sum(R.add, R.zero, s, λi:D. R.one) • v"),
						"a sum of scalars scales v to the sum of its multiples",
						By(
							finS,
							vIn,
							oneIn,
							ModuleSumSmulRight.Read(module).AsFact().At(s, a.TermAs[Fun[D, A]]("λi:D. R.one"), v))),
					FinalLeg(
						"the sum of the ones over s is one taken card(s) times",
						By(
							finS,
							oneIn,
							finite_sum.ModuleSumConstant.Read(comm_ring.AddMonoidOn.Read(ring)).AsFact().At(
								s, a.TermAs[A]("R.one"))))))
		}),
})}

// ModuleSumSmul — induction on the finite index set: both empty sums are
// M.zero, which every scalar fixes; a new index x adds F(x) to the sum
// over the indices before it, c distributes over the two members of M,
// the claim carried there scales the rest, and c • F(x), again a member
// of M, is the term x adds to the scaled sum.
var ModuleSumSmul = moduleSumSmulThm{family.Add(registry.ProofEntry{
	Name: "ModuleSumSmul",
	Key:  "prop_71af3528e91abba0",
	Build: ModuleOn.Law(Statement{
		Binders: "∀s:set(D). ∀c:A. ∀F:(D → B).",
		Hypotheses: []string{
			"finite(s)",
			"c ∈ R.carrier",
			"∀x:D. x ∈ s ⇒ F(x) ∈ M.carrier",
		},
		Conclusion: "c • module_sum(M.add, M.zero, s, F) = module_sum(M.add, M.zero, s, λx:D. c • F(x))",
	},
		func(
			a *Argument,
			module ModuleFact[on.R, on.M],
			s *Expr[Set[D]],
			c *Expr[A],
			F *Arrow[D, B],
			hypotheses Fact,
		) {
			parts := a.Conjuncts(
				hypotheses,
				"s is finite",
				"c is a scalar",
				"F lies in M on s")
			finS, scalar, onS := parts[0], parts[1], parts[2]
			cR := a.MemberOf[on.R](c, scalar)
			scaled := a.TermAs[Fun[D, B]]("λx:D. c • F(x)")
			a.Show(
				"the induction carries the equation to every finite index set on which F lies in M, s among them",
				ByInduction(finite_set.FiniteInductFreshOn, finS, onS,
					Case(
						"both empty sums are M.zero, which every scalar fixes",
						By(SmulZero.Read(module).At(cR), finite_sum.ModuleSumEmpty)),
					Case(
						"one more index x: c distributes over F(x) and the sum "+
							"before it, and c • F(x) is the term x adds to the scaled sum",
						Derive(func(b *Argument) {
							x := b.FixAs[D]()
							t := b.FixAs[Set[D]]()
							carried := b.Conjuncts(
								b.Assume(),
								"c scales the sum over t termwise",
								"x is a new index of t",
								"t is finite",
								"F(x) lies in M",
								"F lies in M on t")
							rest, notIn, finT, fxIn, onT := carried[0], carried[1], carried[2], carried[3], carried[4]
							fx := b.MemberOf[on.M](F.Apply(x), fxIn)
							sumT := b.MemberOf[on.M](b.TermAs[B]("module_sum(M.add, M.zero, t, F)"),
								b.Have(
									"the sum over t lies in M",
									"module_sum(M.add, M.zero, t, F) ∈ M.carrier",
									By(finT, onT, ModuleSumIn.Read(module).At(t, F))))
							scaledFx := SmulIn.Read(module).At(cR, fx) // c • F(x): M is closed under scaling
							scaledOnT := b.Have(
								"and so does c • F(y) at every index y of t",
								"∀y:D. y ∈ t ⇒ c • F(y) ∈ M.carrier",
								b.ForEach(func(y *Expr[D]) Action {
									return By(onT.At(y), scalar, SmulIn.Read(module))
								}))
							b.Show(
								"c times the sum over insert(x, t) is the scaled sum over insert(x, t)",
								CalcEq(
									Leg(
										b.TermAs[B]("c • (F(x) + module_sum(M.add, M.zero, t, F))"),
										"x is a new index of t",
										By(finT, notIn, fxIn, onT, finite_sum.ModuleSumInsert.Read(AddMonoidOn.Read(module)).At(t, x, F))),
									Leg(
										b.TermAs[B]("c • F(x) + c • module_sum(M.add, M.zero, t, F)"),
										"c distributes over a sum of two members of M",
										By(SmulAddLeft.Read(module).At(cR, fx, sumT))),
									Leg(
										b.TermAs[B]("c • F(x) + module_sum(M.add, M.zero, t, λy:D. c • F(y))"),
										"the claim carried to t",
										By(rest)),
									FinalLeg(
										"x is a new index of t, and c • F(x) the term it adds to the scaled sum",
										By(
											finT,
											notIn,
											scaledFx,
											scaledOnT,
											finite_sum.ModuleSumInsert.Read(AddMonoidOn.Read(module)).At(t, x, scaled))),
								))
						}))))
		}),
})}

// ModuleSumSmulRight — induction on the finite index set: both empty
// sums are a zero, and the ring's zero scales v to M.zero; a new index x
// adds a(x) to the ring's sum over the indices before it, the sum of two
// scalars distributes over v, the claim carried there scales v by the
// rest, and a(x) • v, a member of M, is the term x adds to the module's
// sum. The ring's sum is the fold of the scalars' monoid under +, where
// the fold laws are read.
var ModuleSumSmulRight = moduleSumSmulRightThm{family.Add(registry.ProofEntry{
	Name: "ModuleSumSmulRight",
	Key:  "prop_92723e741d8b6dc8",
	Build: ModuleOn.Law(Statement{
		Binders: "∀s:set(D). ∀a:(D → A). ∀v:B.",
		Hypotheses: []string{
			"finite(s)",
			"∀x:D. x ∈ s ⇒ a(x) ∈ R.carrier",
			"v ∈ M.carrier",
		},
		Conclusion: "module_sum(R.add, R.zero, s, a) • v = module_sum(M.add, M.zero, s, λx:D. a(x) • v)",
	},
		func(
			arg *Argument,
			module ModuleFact[on.R, on.M],
			s *Expr[Set[D]],
			a *Arrow[D, A],
			v *Expr[B],
			hypotheses Fact,
		) {
			parts := arg.Conjuncts(
				hypotheses,
				"s is finite",
				"a is a scalar on s",
				"v is a vector")
			finS, onS, vIn := parts[0], parts[1], parts[2]
			vM := arg.MemberOf[on.M](v, vIn)
			scalars := comm_ring.AddMonoidOn.Read(RingOn.Read(module))
			ringAdd, ringZero := arg.TermAs[Op[A]]("R.add"), arg.TermAs[A]("R.zero")
			vecAdd, vecZero := arg.TermAs[Op[B]]("M.add"), arg.TermAs[B]("M.zero")
			scaled := arg.TermAs[Fun[D, B]]("λx:D. a(x) • v")
			arg.Show(
				"the induction carries the equation to every finite index set on which a is a scalar, s among them",
				ByInduction(finite_set.FiniteInductFreshOn, finS, onS,
					Case(
						"both empty sums are a zero, and the ring's zero scales v to M.zero",
						By(
							ZeroSmul.Read(module).At(vM),
							finite_sum.ModuleSumEmpty.At(ringAdd, ringZero, a),
							finite_sum.ModuleSumEmpty.At(vecAdd, vecZero, scaled))),
					Case(
						"one more index x: a(x) plus the ring's sum before it distributes "+
							"over v, and a(x) • v is the term x adds to the module's sum",
						Derive(func(b *Argument) {
							x := b.FixAs[D]()
							t := b.FixAs[Set[D]]()
							carried := b.Conjuncts(
								b.Assume(),
								"the ring's sum over t scales v to the module's",
								"x is a new index of t",
								"t is finite",
								"a(x) is a scalar",
								"a is a scalar on t")
							rest, notIn, finT, axIn, onT := carried[0], carried[1], carried[2], carried[3], carried[4]
							ax := b.MemberOf[on.R](a.Apply(x), axIn)
							sumT := b.MemberOf[on.R](b.TermAs[A]("module_sum(R.add, R.zero, t, a)"),
								b.Have(
									"the ring's sum over t is a scalar",
									"module_sum(R.add, R.zero, t, a) ∈ R.carrier",
									By(finT, onT, finite_sum.ModuleSumIn.Read(scalars).At(t, a))))
							axv := SmulIn.Read(module).At(ax, vM) // a(x) • v: M is closed under scaling
							scaledOnT := b.Have(
								"and so does a(y) • v at every index y of t",
								"∀y:D. y ∈ t ⇒ a(y) • v ∈ M.carrier",
								b.ForEach(func(y *Expr[D]) Action {
									return By(onT.At(y), vIn, SmulIn.Read(module))
								}))
							b.Show(
								"the ring's sum over insert(x, t) scales v to the module's sum over insert(x, t)",
								CalcEq(
									Leg(
										b.TermAs[B]("(a(x) + module_sum(R.add, R.zero, t, a)) • v"),
										"x is a new index of t for the ring's sum",
										By(finT, notIn, axIn, onT, finite_sum.ModuleSumInsert.Read(scalars).At(t, x, a))),
									Leg(
										b.TermAs[B]("a(x) • v + module_sum(R.add, R.zero, t, a) • v"),
										"a sum of two scalars distributes over v",
										By(SmulAddRight.Read(module).At(ax, sumT, vM))),
									Leg(
										b.TermAs[B]("a(x) • v + module_sum(M.add, M.zero, t, λy:D. a(y) • v)"),
										"the claim carried to t",
										By(rest)),
									FinalLeg(
										"x is a new index of t, and a(x) • v the term it adds to the module's sum",
										By(
											finT,
											notIn,
											axv,
											scaledOnT,
											finite_sum.ModuleSumInsert.Read(AddMonoidOn.Read(module)).At(t, x, scaled))),
								))
						}))))
		}),
})}
