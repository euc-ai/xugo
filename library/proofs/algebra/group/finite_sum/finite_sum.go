// finite_sum.go — the finite sum of a commutative monoid on a set: the
// fold of a family over a finite index set under the operation, from
// the identity. The whole-type iterated operation (iterate/monoidal)
// takes its neutral element from the type; a monoid on a set names its
// own, so the sum is its own definition. The fold's step reads the
// family on the index set only — off it the step is the identity — so a
// sum is determined by the family's values on its indices, and the
// fold's laws hold for a step closed and left-commutative on the carrier
// (cardinality's fold laws within a set), which a family valued in the
// carrier supplies.

package finite_sum

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/iterate/monoidal"
	"github.com/euc-ai/xugo/library/proofs/iterate/nat/nat_sum"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_algebra"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/proofs/sets/set_product"
	"github.com/euc-ai/xugo/library/registry"
)

// ModuleSumDef — `module_sum(add, zero, s, F)`: the sum of F(x) over x
// in s under the addition add, folded from zero; an index off s
// contributes nothing. A module's sum is `module_sum(M.add, M.zero, s,
// F)`, a ring's `module_sum(R.add, R.zero, s, F)`.
var ModuleSumDef = moduleSumDefThm{family.Define(registry.DefEntry{
	Name:  "ModuleSumDef",
	Key:   "prop_58b48b83a303e625",
	Const: "module_sum",
	Type:  "(B → B → B) → B → set(D) → (D → B) → B",
	Equations: []string{
		"∀add:(B → B → B). ∀zero:B. ∀s:set(D). ∀F:(D → B). " +
			"    module_sum(add, zero, s, F) = set_fold((λx:D. λa:B. COND(x ∈ s, add(F(x), a), a)), s, zero)",
	},
})}

// ModuleSumEmpty — the empty sum is the fold over ∅ of a step that acts
// at no index, so it returns its start untouched.
var ModuleSumEmpty = moduleSumEmptyThm{family.Add(registry.ProofEntry{
	Name: "ModuleSumEmpty",
	Key:  "prop_33561642a5bcdcf0",
	Build: family.Theorem("∀add:(B → B → B). ∀zero:B. ∀F:(D → B). module_sum(add, zero, ∅, F) = zero",
		func(a *Argument, add *Arrow2[B, B, B], zero *Expr[B], F *Arrow[D, B]) {
			a.Show(
				"no index lies in ∅: the step is the identity, and the fold over ∅ is zero",
				Unfold(ModuleSumDef),
				Simp(Fwd(set_basic.NotInEmpty.Inst[D]())),
				By(cardinality.FiniteRecursion))
		}),
})}

// ModuleSumCongruence — a sum reads its family on the index set only:
// the two folds run one step function, so they are one fold.
var ModuleSumCongruence = moduleSumCongruenceThm{family.Add(registry.ProofEntry{
	Name: "ModuleSumCongruence",
	Key:  "prop_b00f87ee0df34e62",
	Build: family.Theorem(Statement{
		Binders: "∀add:(B → B → B). ∀zero:B. ∀s:set(D). ∀F G:(D → B).",
		Hypotheses: []string{
			"∀x:D. x ∈ s ⇒ F(x) = G(x)",
		},
		Conclusion: "module_sum(add, zero, s, F) = module_sum(add, zero, s, G)",
	},
		func(
			a *Argument,
			add *Arrow2[B, B, B],
			zero *Expr[B],
			s *Expr[Set[D]],
			F, G *Arrow[D, B],
			agree Fact,
		) {
			a.Do(Unfold(ModuleSumDef))
			steps := a.Have(
				"the two steps are one function",
				"(λx:D. λa:B. COND(x ∈ s, add(F(x), a), a)) = (λx:D. λa:B. COND(x ∈ s, add(G(x), a), a))",
				Derive(func(b *Argument) {
					b.Do(Funext())
					x := b.FixAs[D]()
					b.FixAs[B]()
					b.Cases(b.Term("x ∈ s"))
					b.When(
						"on s the families agree",
						func(c *Argument, inS Fact) {
							c.Show(
								"both steps add the same term",
								By(Normalized, agree.At(x), inS))
						})
					b.Otherwise(
						"off s both steps return the accumulator",
						func(c *Argument, offS Fact) {
							c.Show(
								"both steps are the identity",
								By(offS))
						})
				}))
			a.Show(
				"so the two folds over s from zero are one fold",
				steps.Rw(),
				Basic())
		}),
})}

// ---------------------------------------------------------------------------
// The fold of a commutative monoid on a set
// ---------------------------------------------------------------------------

// A module's sum is this fold at the monoid of its vectors under +
// (module.AddMonoidOn), and a ring's finite product at the ring's monoid under *
// (comm_ring.MulMonoidOn).

// ModuleSumInsert — the fold's insert law under a commutative
// monoid on c: one more index x combines its term F(x) with the fold
// over the indices before it. The step of an index set on which F lies
// in c keeps c, and left-commutes there since op associates and
// commutes on c; so the fold over insert(x, s) applies its step at the
// new index x last, which combines F(x), and over s that step agrees
// with the step of s index by index, so the two fold alike.
var ModuleSumInsert = moduleSumInsertThm{family.Add(registry.ProofEntry{
	Name: "ModuleSumInsert",
	Key:  "prop_cf08261e71e93380",
	Reading: "Only the monoid's laws on c are read — closure, associativity, commutativity and e " +
		"∈ c — so a ring's product folds by it: comm_monoid_on(R.carrier, R.mul, R.one) holds in " +
		"every commutative ring, the zero ring included. F is asked to lie in c at x and on s only; " +
		"off insert(x, s) it is not read. F(x) ∈ c is load-bearing: with op(u, v) = u, a commutative " +
		"monoid on c = {e}, F(y) = e and F(x) = a ≠ e, the two orders fold {x, y} to a and to e, " +
		"SetFoldDef's specification is unsatisfiable and module_sum is the ε's arbitrary value. " +
		"Inside c the guarded step is closed and left-commutative, all FiniteRecursionWithin reads.",
	Build: comm_monoid.CommMonoidOn.Law(Statement{
		Binders: "∀s:set(D). ∀x:D. ∀F:(D → A).",
		Hypotheses: []string{
			"finite(s)",
			"x ∉ s",
			"F(x) ∈ c",
			"∀y:D. y ∈ s ⇒ F(y) ∈ c",
		},
		Conclusion: "module_sum(op, e, insert(x, s), F) = op(F(x), module_sum(op, e, s, F))",
	},
		func(
			a *Argument,
			monoid comm_monoid.CommMonoidFact[on.C],
			s *Expr[Set[D]],
			x *Expr[D],
			_ *Arrow[D, A],
			hypotheses Fact,
		) {
			parts := a.Conjuncts(
				hypotheses,
				"s is finite",
				"x is not an index of s",
				"F(x) lies in c",
				"F lies in c on s")
			finite, notIn, fxIn, onS := parts[0], parts[1], parts[2], parts[3]
			identityIn := a.Have(
				"the folds start in c",
				"e ∈ c",
				By(comm_monoid.IdentityIn.Read(monoid)))
			onInsert := a.Have(
				"F lies in c on insert(x, s)",
				"∀y:D. y ∈ insert(x, s) ⇒ F(y) ∈ c",
				By(fxIn, onS, set_basic.ForallInInsert.At(a.TermAs[Set[D]]("λy:D. F(y) ∈ c"), x, s)))

			stepDef := a.Let("step", a.Term("λt:set(D). λy:D. λz:A. COND(y ∈ t, op(F(y), z), z)"))
			foldIsSetFold := a.Have(
				"a fold over t is the set fold of the step of t",
				"∀t:set(D). module_sum(op, e, t, F) = set_fold(step(t), t, e)",
				stepDef.Rw(),
				Unfold(ModuleSumDef))
			keeps := a.Have(
				"the step of an index set on which F lies in c keeps c",
				"∀t:set(D). (∀y:D. y ∈ t ⇒ F(y) ∈ c) ⇒ ∀y:D. ∀z:A. z ∈ c ⇒ step(t, y, z) ∈ c",
				Derive(func(b *Argument) {
					b.FixAs[Set[D]]("t")
					onT := b.Assume()
					y := b.FixAs[D]("y")
					z := b.FixAs[A]("z")
					zIn := b.Assume()
					b.Cases(b.Term("y ∈ t"))
					b.When(
						"at an index of t the step combines F(y), a member of c, with z",
						func(d *Argument, inT Fact) {
							u := d.MemberOf[on.C](d.TermAs[A]("F(y)"), d.Have(
								"F(y) lies in c",
								"F(y) ∈ c",
								By(onT.At(y), inT)))
							d.Show(
								"c is closed under op",
								stepDef.Rw(),
								By(inT, comm_monoid.OpIn.Read(monoid).At(u, d.MemberOf[on.C](z, zIn))))
						})
					b.Otherwise(
						"off t the step returns z",
						func(d *Argument, offT Fact) {
							d.Show(
								"which lies in c",
								stepDef.Rw(),
								By(offT, zIn))
						})
				}))
			leftComm := a.Have(
				"and left-commutes there",
				"∀t:set(D). "+
					"    (∀y:D. y ∈ t ⇒ F(y) ∈ c) ⇒ "+
					"    ∀y₁ y₂:D. ∀z:A. z ∈ c ⇒ step(t, y₁, step(t, y₂, z)) = step(t, y₂, step(t, y₁, z))",
				Derive(func(b *Argument) {
					b.FixAs[Set[D]]("t")
					onT := b.Assume()
					y1 := b.FixAs[D]("y₁")
					y2 := b.FixAs[D]("y₂")
					z := b.FixAs[A]("z")
					zIn := b.Assume()
					b.Cases(b.Term("y₁ ∈ t ∧ y₂ ∈ t"))
					b.When(
						"at two indices of t the steps combine F(y₁) and F(y₂) with z, in either order",
						func(d *Argument, both Fact) {
							u := d.MemberOf[on.C](d.TermAs[A]("F(y₁)"), d.Have(
								"F(y₁) lies in c",
								"F(y₁) ∈ c",
								By(onT.At(y1), both)))
							v := d.MemberOf[on.C](d.TermAs[A]("F(y₂)"), d.Have(
								"so does F(y₂)",
								"F(y₂) ∈ c",
								By(onT.At(y2), both)))
							d.Show(
								"F(y₁) and F(y₂) pass each other in front of z, op associating and commuting on c",
								stepDef.Rw(),
								By(both, comm_monoid.LeftCommOn.Read(monoid).At(u, v, d.MemberOf[on.C](z, zIn))))
						})
					b.Otherwise(
						"one of the two steps is the identity, and both sides apply the other",
						func(d *Argument, notBoth Fact) {
							d.Show(
								"both sides are the other step at z",
								stepDef.Rw(),
								By(notBoth))
						})
				}))

			ins := a.TermAs[Set[D]]("insert(x, s)")
			stepIns := a.TermAs[Fun2[D, A, A]]("step(insert(x, s))")
			stepS := a.TermAs[Fun2[D, A, A]]("step(s)")
			identity := a.TermAs[A]("e")
			carrier := a.TermAs[Set[A]]("c")
			agree := a.Have(
				"at an index of s both steps combine F(y)",
				"∀y:D. y ∈ s ⇒ step(insert(x, s), y) = step(s, y)",
				Derive(func(b *Argument) {
					y := b.FixAs[D]("y")
					inS := b.Assume()
					b.Show(
						"an index of s lies in insert(x, s)",
						stepDef.Rw(),
						By(inS, set_basic.InInsert.At(s, x, y)))
				}))
			foldsAgree := a.Have(
				"so the two steps fold alike over s",
				"set_fold(step(insert(x, s)), s, e) = set_fold(step(s), s, e)",
				By(
					cardinality.FoldOfAgreeingStepsWithin.At(s, stepIns, stepS, identity, carrier),
					finite,
					identityIn,
					agree,
					onInsert,
					onS,
					keeps.At(ins),
					keeps.At(s),
					leftComm.At(ins),
					leftComm.At(s)))
			a.Show(
				"the fold over insert(x, s) is F(x) combined with the fold over s",
				CalcEq(
					Leg(
						a.TermAs[A]("set_fold(step(insert(x, s)), insert(x, s), e)"),
						"a fold is the set fold of its step",
						By(foldIsSetFold.At(ins))),
					Leg(
						a.TermAs[A]("step(insert(x, s), x, set_fold(step(insert(x, s)), s, e))"),
						"x is a new index: the fold applies the step at x last",
						By(
							cardinality.FiniteRecursionWithin.At(stepIns, identity, carrier),
							finite,
							notIn,
							identityIn,
							onInsert,
							keeps.At(ins),
							leftComm.At(ins))),
					Leg(
						a.TermAs[A]("op(F(x), set_fold(step(insert(x, s)), s, e))"),
						"x lies in insert(x, s), so the step at x combines F(x)",
						stepDef.Rw(),
						By(set_basic.InInsert.At(s, x, x))),
					Leg(
						a.TermAs[A]("op(F(x), set_fold(step(s), s, e))"),
						"the two steps fold alike over s",
						By(Normalized, foldsAgree)),
					FinalLeg(
						"which is the fold over s",
						By(Normalized, foldIsSetFold.At(s))),
				))
		}),
})}

// ModuleSumDelete — the fold's delete law under a commutative
// monoid on c: an index x of s splits its term off the fold. s is x laid
// back into delete(s, x), where x is a new index (InsertDelete, InDelete),
// so the fold over s combines F(x) with the fold over delete(s, x)
// (ModuleSumInsert).
var ModuleSumDelete = moduleSumDeleteThm{family.Add(registry.ProofEntry{
	Name: "ModuleSumDelete",
	Key:  "prop_8f8882b4f69c8b8f",
	Build: comm_monoid.CommMonoidOn.Law(Statement{
		Binders: "∀s:set(D). ∀x:D. ∀F:(D → A).",
		Hypotheses: []string{
			"finite(s)",
			"x ∈ s",
			"∀y:D. y ∈ s ⇒ F(y) ∈ c",
		},
		Conclusion: "module_sum(op, e, s, F) = op(F(x), module_sum(op, e, delete(s, x), F))",
	},
		func(
			a *Argument,
			monoid comm_monoid.CommMonoidFact[on.C],
			s *Expr[Set[D]],
			x *Expr[D],
			F *Arrow[D, A],
			hypotheses Fact,
		) {
			parts := a.Conjuncts(
				hypotheses,
				"s is finite",
				"x is an index of s",
				"F lies in c on s")
			finS, xIn, onS := parts[0], parts[1], parts[2]
			rest := a.TermAs[Set[D]]("delete(s, x)")
			onRest := a.Have(
				"F lies in c on delete(s, x), a part of s",
				"∀y:D. y ∈ delete(s, x) ⇒ F(y) ∈ c",
				a.ForEach(func(y *Expr[D]) Action {
					return By(onS.At(y), set_basic.InDelete.At(s, y, x))
				}))
			a.Show(
				"the fold over s is the fold over insert(x, delete(s, x))",
				CalcEq(
					Leg(
						a.TermAs[A]("module_sum(op, e, insert(x, delete(s, x)), F)"),
						"x laid back into delete(s, x) is s",
						By(Normalized, xIn, set_algebra.InsertDelete.At(s, x))),
					FinalLeg(
						"x is a new index of delete(s, x)",
						By(
							finS,
							finite_set.FiniteDeleteImp.At(s, x),
							set_basic.InDelete.At(s, x, x),
							onS.At(x),
							xIn,
							onRest,
							ModuleSumInsert.Read(monoid).At(rest, x, F))),
				))
		}),
})}

// ModuleSumAbsorbing — under a commutative monoid on c, a fold
// with an absorbing term is that term: a finite product with a zero
// factor is zero. The fold over s splits its term at x off the fold over
// delete(s, x) (ModuleSumDelete); that term is z, the rest lies in
// c (ModuleSumIn), and z combined with a member of c is z.
var ModuleSumAbsorbing = moduleSumAbsorbingThm{family.Add(registry.ProofEntry{
	Name: "ModuleSumAbsorbing",
	Key:  "prop_258928272c00bf49",
	Build: comm_monoid.CommMonoidOn.Law(Statement{
		Binders: "∀s:set(D). ∀x:D. ∀z:A. ∀F:(D → A).",
		Hypotheses: []string{
			"finite(s)",
			"x ∈ s",
			"F(x) = z",
			"∀y:D. y ∈ s ⇒ F(y) ∈ c",
			"∀a:A. a ∈ c ⇒ op(z, a) = z",
		},
		Conclusion: "module_sum(op, e, s, F) = z",
	},
		func(
			a *Argument,
			monoid comm_monoid.CommMonoidFact[on.C],
			s *Expr[Set[D]],
			x *Expr[D],
			_ *Expr[A],
			F *Arrow[D, A],
			hypotheses Fact,
		) {
			parts := a.Conjuncts(
				hypotheses,
				"s is finite",
				"x is an index of s",
				"the term at x is z",
				"F lies in c on s",
				"z absorbs every member of c")
			finS, xIn, fxIsZ, onS, absorbs := parts[0], parts[1], parts[2], parts[3], parts[4]
			rest := a.TermAs[Set[D]]("delete(s, x)")
			restIn := a.Have(
				"the fold over delete(s, x), a finite part of s, lies in c",
				"module_sum(op, e, delete(s, x), F) ∈ c",
				By(
					finS,
					onS,
					finite_set.FiniteDeleteImp.At(s, x),
					set_basic.InDelete,
					ModuleSumIn.Read(monoid).At(rest, F)))
			a.Show(
				"the fold over s is z",
				CalcEq(
					Leg(
						a.TermAs[A]("op(z, module_sum(op, e, delete(s, x), F))"),
						"the fold splits off its term at x, which is z",
						By(Normalized, finS, xIn, fxIsZ, onS, ModuleSumDelete.Read(monoid).At(s, x, F))),
					FinalLeg(
						"z absorbs the fold over the rest, a member of c",
						By(absorbs, restIn)),
				))
		}),
})}

// ModuleSumIn — a fold under a commutative monoid on c of a
// family valued in c on a finite index set lies in c: by induction on
// the index set, the empty fold is e, a member of c, and a new index
// combines its term with the fold over the indices before it, two
// members of c, which op keeps in c.
var ModuleSumIn = moduleSumInThm{family.Add(registry.ProofEntry{
	Name: "ModuleSumIn",
	Key:  "prop_685fd980bb62f026",
	Reading: "Finiteness is load-bearing: over an infinite index set " +
		"the fold is unspecified. Over ∅ the fold is e, which lies in c.",
	Build: comm_monoid.CommMonoidOn.Law(Statement{
		Binders: "∀s:set(D). ∀F:(D → A).",
		Hypotheses: []string{
			"finite(s)",
			"∀x:D. x ∈ s ⇒ F(x) ∈ c",
		},
		Conclusion: "module_sum(op, e, s, F) ∈ c",
	},
		func(
			a *Argument,
			monoid comm_monoid.CommMonoidFact[on.C],
			s *Expr[Set[D]],
			F *Arrow[D, A],
			hypotheses Fact,
		) {
			a.Show(
				"the induction carries membership to every finite index set on which F lies in c, s among them",
				ByInduction(finite_set.FiniteInductFreshOn, hypotheses,
					Case(
						"the empty fold is e, a member of c",
						By(comm_monoid.IdentityIn.Read(monoid), ModuleSumEmpty)),
					Case(
						"one more index combines a member of c with a member of c",
						Derive(func(b *Argument) {
							x := b.FixAs[D]()
							t := b.FixAs[Set[D]]()
							carried := b.Conjuncts(
								b.Assume(),
								"the fold over t lies in c",
								"x is a new index of t",
								"t is finite",
								"F(x) lies in c",
								"F lies in c on t")
							rest, notIn, finT, fxIn, onT := carried[0], carried[1], carried[2], carried[3], carried[4]
							peel := b.Have(
								"x is a new index: the fold over insert(x, t) combines F(x) with the fold over t",
								"module_sum(op, e, insert(x, t), F) = op(F(x), module_sum(op, e, t, F))",
								By(notIn, finT, fxIn, onT, ModuleSumInsert.Read(monoid).At(t, x, F)))
							b.Show(
								"op keeps two members of c in c",
								By(
									peel,
									comm_monoid.OpIn.Read(monoid).At(
										b.MemberOf[on.C](F.Apply(x), fxIn),
										b.MemberOf[on.C](b.TermAs[A]("module_sum(op, e, t, F)"), rest))))
						}))))
		}),
})}

// ModuleSumAsFold — under a commutative monoid on c, a finite sum of a
// family valued in c at every index is the plain fold of its terms, the
// guard on the index set dropped: the plain step and the guarded step
// agree at the indices of s, and each is closed and left-commutative on
// c — the guarded one being at each index a plain step or the identity —
// so the two fold s from e alike. The family lies in c at every index, not
// only on s: the plain fold is chosen among the folds that take the step at
// each fresh point of every finite set, and a step that leaves c at an index
// off s may admit no such fold.
var ModuleSumAsFold = moduleSumAsFoldThm{family.Add(registry.ProofEntry{
	Name: "ModuleSumAsFold",
	Key:  "prop_44855af148b6d4f1",
	Build: comm_monoid.CommMonoidOn.Law(Statement{
		Binders: "∀s:set(D). ∀F:(D → A).",
		Hypotheses: []string{
			"finite(s)",
			"∀x:D. F(x) ∈ c",
		},
		Conclusion: "module_sum(op, e, s, F) = set_fold(λx:D. λa:A. op(F(x), a), s, e)",
		Abbrev: Abbrev{
			{Name: "guarded", Text: "λx:D. λz:A. COND(x ∈ s, op(F(x), z), z)"},
		},
	},
		func(
			a *Argument,
			monoid comm_monoid.CommMonoidFact[on.C],
			s *Expr[Set[D]],
			F *Arrow[D, A],
			finite, values Fact,
		) {
			plainClosed := a.Have(
				"each plain step keeps c",
				"∀x:D. ∀z:A. z ∈ c ⇒ op(F(x), z) ∈ c",
				By(values, comm_monoid.OpIn.Read(monoid)))
			plainCommutes := a.Have(
				"and two plain steps commute on c",
				"∀x y:D. ∀z:A. z ∈ c ⇒ op(F(x), op(F(y), z)) = op(F(y), op(F(x), z))",
				By(values, comm_monoid.LeftCommOn.Read(monoid)))
			agree := a.Have(
				"at an index of s the guarded step is the plain step",
				"∀x:D. x ∈ s ⇒ op(F(x)) = «guarded»(x)",
				BySets(Normalized))
			guardedClosed := a.Have(
				"each guarded step keeps c, being a plain step or the identity",
				"∀x:D. ∀z:A. z ∈ c ⇒ «guarded»(x, z) ∈ c",
				By(plainClosed))
			guardedCommutes := a.Have(
				"and two guarded steps commute on c",
				"∀x y:D. ∀z:A. z ∈ c ⇒ «guarded»(x, «guarded»(y, z)) = «guarded»(y, «guarded»(x, z))",
				By(plainCommutes))
			a.Show(
				"the sum is the fold of the guarded step, which folds s from e as the plain step does",
				Unfold(ModuleSumDef),
				By(
					finite,
					comm_monoid.IdentityIn.Read(monoid),
					agree,
					plainClosed,
					plainCommutes,
					guardedClosed,
					guardedCommutes,
					cardinality.FoldOfAgreeingStepsWithin.At(
						s,
						a.TermAs[Fun2[D, A, A]]("λx:D. λa:A. op(F(x), a)"),
						a.TermAs[Fun2[D, A, A]]("«guarded»"),
						a.TermAs[A]("e"),
						a.TermAs[Set[A]]("c"))))
		}),
})}

// ModuleSumImage — under a commutative monoid on c, the fold over
// the image of a map g injective on the index set is the fold of the
// composite over the index set: by induction on the index set, the image
// of ∅ is ∅, and both empty folds are e; a new index x of t sends g(x)
// to a new point of the image of t, since a source of g(x) in t would be
// x itself by injectivity on insert(x, t), so the image of insert(x, t)
// is the image of t with g(x) added, and both folds over the enlarged
// sets peel the same term F(g(x)) off the claim carried to t.
var ModuleSumImage = moduleSumImageThm{family.Add(registry.ProofEntry{
	Name: "ModuleSumImage",
	Key:  "prop_810620a2d79cc3f8",
	Reading: "Injectivity on s is load-bearing: two indices with one " +
		"image would fold their term twice on the right and once on the left. " +
		"F is read at the images of s only, where it is asked to lie in c.",
	Build: comm_monoid.CommMonoidOn.Law(Statement{
		Binders: "∀s:set(D). ∀g:(D → E). ∀F:(E → A).",
		Hypotheses: []string{
			"finite(s)",
			"injective_on(s, g)",
			"∀x:D. x ∈ s ⇒ F(g(x)) ∈ c",
		},
		Conclusion: "module_sum(op, e, image(g, s), F) = module_sum(op, e, s, λx:D. F(g(x)))",
	},
		func(
			a *Argument,
			monoid comm_monoid.CommMonoidFact[on.C],
			s *Expr[Set[D]],
			g *Arrow[D, E],
			F *Arrow[E, A],
			finiteS, injective, imagesInC Fact,
		) {
			composite := a.TermAs[Fun[D, A]]("λx:D. F(g(x))")
			a.Show(
				"the induction carries the equation to every finite "+
					"index set on which F ∘ g lies in c, s among them",
				ByInduction(finite_set.FiniteInductFreshOn, finiteS, imagesInC, Generalizing(injective),
					Case(
						"the image of ∅ is ∅, and both empty folds are e",
						Derive(func(b *Argument) {
							emptyImage := b.Have(
								"g carries nothing out of ∅",
								"image(g, ∅) = ∅",
								By(set_image.ImageEqEmpty.At(g, b.TermAs[Set[D]]("∅⟨A:D⟩"))))
							b.Show(
								"both folds are over ∅",
								By(emptyImage, ModuleSumEmpty))
						})),
					Case(
						"one more index x sends g(x) to a new point of the image, and both folds peel off F(g(x))",
						Derive(func(b *Argument) {
							x := b.FixAs[D]()
							t := b.FixAs[Set[D]]()
							carried := b.Conjuncts(
								b.Assume(),
								"the equation over t, for g injective on t",
								"x is a new index of t",
								"t is finite",
								"F(g(x)) lies in c",
								"F(g(y)) lies in c at every index y of t")
							claimT, notIn, finT, fgxIn, onT := carried[0], carried[1], carried[2], carried[3], carried[4]
							injective := b.Assume() // g is injective on insert(x, t)
							gx := g.Apply(x)
							imageT := b.TermAs[Set[E]]("image(g, t)")
							injectiveT := b.Have(
								"g is injective on t, a part of insert(x, t)",
								"injective_on(t, g)",
								BySets(injective, functions.InjectiveOnSubset.At(g, t, b.TermAs[Set[D]]("insert(x, t)"))))
							fresh := b.Have(
								"g(x) is a new point of the image of t",
								"g(x) ∉ image(g, t)",
								Derive(func(c *Argument) {
									inImage := c.SupposeNot()
									y, source := c.ObtainAs[D](
										"then g(x) is g(y) for some y in t",
										"∃y:D. g(x) = g(y) ∧ y ∈ t",
										By(inImage, set_basic.InImage.At(g, t, gx)))
									same := c.Have(
										"x and y lie in insert(x, t), where g identifies only equal points",
										"x = y",
										By(
											source,
											c.Unfolded(injective, functions.InjectiveOnDef).At(x, y),
											set_basic.InInsert.At(t, x, x),
											set_basic.InInsert.At(t, x, y)))
									c.Show(
										"so x, being y, lies in t, and x is a new index of t",
										By(Normalized, same, source, notIn))
								}))
							onImage := b.Have(
								"F lies in c on the image of t",
								"∀z:E. z ∈ image(g, t) ⇒ F(z) ∈ c",
								By(onT, set_image.ForallInImage.At(g, t, b.TermAs[Set[E]]("λz:E. F(z) ∈ c"))))
							b.Show(
								"the fold over the image of insert(x, t) is the fold of the composite over insert(x, t)",
								CalcEq(
									Leg(
										b.TermAs[A]("module_sum(op, e, insert(g(x), image(g, t)), F)"),
										"the image of insert(x, t) is the image of t with g(x) added",
										By(Normalized, set_image.ImageClauses.At(g, x, t))),
									Leg(
										b.TermAs[A]("op(F(g(x)), module_sum(op, e, image(g, t), F))"),
										"g(x) is a new point of the image of t",
										By(
											finT,
											finite_set.FiniteImage.At(g, t),
											fresh,
											fgxIn,
											onImage,
											ModuleSumInsert.Read(monoid).At(imageT, gx, F))),
									Leg(
										b.TermAs[A]("op(F(g(x)), module_sum(op, e, t, λy:D. F(g(y))))"),
										"the claim carried to t",
										By(claimT, injectiveT)),
									FinalLeg(
										"x is a new index of t, and F(g(x)) the term it adds to the fold of the composite",
										By(finT, notIn, fgxIn, onT, ModuleSumInsert.Read(monoid).At(t, x, composite))),
								))
						}))))
		}),
})}

// ModuleSumFibres — under a commutative monoid on c, a fold over a
// finite set s is the fold, over a finite set t containing the image of s
// under f, of the folds over the fibres of f. By induction on t, for the
// points of s that f sends into t: over ∅ there are none, and a new point b
// of t splits its fibre off the points sent into the rest.
var ModuleSumFibres = moduleSumFibresThm{family.Add(registry.ProofEntry{
	Name: "ModuleSumFibres",
	Key:  "prop_90c03aef6292bc04",
	Build: comm_monoid.CommMonoidOn.Law(Statement{
		Binders: "∀s:set(D). ∀t:set(E). ∀f:(D → E). ∀F:(D → A).",
		Hypotheses: []string{
			"finite(s)",
			"finite(t)",
			"image(f, s) ⊆ t",
			"∀x:D. x ∈ s ⇒ F(x) ∈ c",
		},
		Conclusion: "module_sum(op, e, s, F) = module_sum(op, e, t, «fibreTotals»)",
		Abbrev: Abbrev{
			// The points of s that f sends to z, and those it sends into u.
			{Name: "fibre", Text: "λz:E. {x:D | x ∈ s ∧ f(x) = z}"},
			{Name: "sentInto", Text: "λu:set(E). {x:D | x ∈ s ∧ f(x) ∈ u}"},
			// The fold of F over each fibre.
			{Name: "fibreTotals", Text: "λz:E. module_sum(op, e, «fibre»(z), F)"},
		},
	},
		func(
			a *Argument,
			monoid comm_monoid.CommMonoidFact[on.C],
			s *Expr[Set[D]],
			t *Expr[Set[E]],
			f *Arrow[D, E],
			F *Arrow[D, A],
			hypotheses Fact,
		) {
			parts := a.Conjuncts(
				hypotheses,
				"s is finite",
				"t is finite",
				"f maps s into t",
				"F lies in c on s")
			finS, finT, into, onS := parts[0], parts[1], parts[2], parts[3]
			totalsIn := a.Have(
				"the fold over each fibre lies in c",
				"∀z:E. «fibreTotals»(z) ∈ c",
				a.ForEach(func(z *Expr[E]) Action {
					return By(finS, onS, finite_set.FiniteRestrict, ModuleSumIn.Read(monoid))
				}))
			grouped := a.Have(
				"the fold over the points of s that f sends into t is the fold over t of the fibre totals",
				"module_sum(op, e, «sentInto»(t), F) = module_sum(op, e, t, «fibreTotals»)",
				ByInduction(finite_set.FiniteInductFresh, finT,
					Case(
						"over ∅ no point is sent, and both folds are empty",
						Derive(func(b *Argument) {
							none := b.Have(
								"no point of s is sent into ∅",
								"«sentInto»(∅) = ∅",
								BySets())
							b.Show(
								"both folds are over ∅",
								By(none, ModuleSumEmpty))
						})),
					Case(
						"a new point b of t splits its fibre off the points sent into the rest",
						Derive(func(b *Argument) {
							point := b.FixAs[E]("b")
							r := b.FixAs[Set[E]]("r")
							carried := b.Conjuncts(
								b.Assume(),
								"the grouping over r",
								"b is a new point of r",
								"r is finite")
							claimR, fresh, finR := carried[0], carried[1], carried[2]
							fibre := b.TermAs[Set[D]]("«fibre»(b)")
							rest := b.TermAs[Set[D]]("«sentInto»(r)")
							split := b.Have(
								"a point sent into insert(b, r) is sent to b or into r",
								"«sentInto»(insert(b, r)) = «fibre»(b) ∪ «sentInto»(r)",
								BySets())
							apart := b.Have(
								"and not both, b lying outside r",
								"disjoint(«fibre»(b), «sentInto»(r))",
								BySets(fresh))
							onParts := b.Have(
								"F lies in c on both parts, which lie in s",
								"∀x:D. x ∈ «fibre»(b) ∨ x ∈ «sentInto»(r) ⇒ F(x) ∈ c",
								b.ForEach(func(x *Expr[D]) Action { return By(onS.At(x)) }))
							b.Show(
								"so the grouping holds over insert(b, r)",
								CalcEq(
									Leg(
										b.TermAs[A]("op(«fibreTotals»(b), module_sum(op, e, «sentInto»(r), F))"),
										"the fibre over b and the points sent into r are disjoint finite parts",
										By(
											finS,
											onParts,
											split,
											apart,
											finite_set.FiniteRestrict.At(s, b.TermAs[Set[D]]("λx:D. f(x) = b")),
											finite_set.FiniteRestrict.At(s, b.TermAs[Set[D]]("λx:D. f(x) ∈ r")),
											ModuleSumDisjointUnion.Read(monoid).At(fibre, rest, F))),
									Leg(
										b.TermAs[A]("op(«fibreTotals»(b), module_sum(op, e, r, «fibreTotals»))"),
										"the grouping over r",
										By(claimR)),
									FinalLeg(
										"b is a new point of r",
										By(
											finR,
											fresh,
											totalsIn,
											ModuleSumInsert.Read(monoid).At(r, point, b.TermAs[Fun[E, A]]("«fibreTotals»"))))))
						}))))
			covered := a.Have(
				"f sends every point of s into t",
				"«sentInto»(t) = s",
				BySets(into))
			a.Show(
				"so the fold over s is the fold over t of the fibre totals",
				By(grouped, covered))
		}),
})}

// ModuleSumReindex — a sum over the indices below n is unchanged when an
// injective self-map σ of those indices is applied to them first. An
// injective self-map of the indices below n is onto them, and summing G over
// the image of an injective σ is summing G ∘ σ.
var ModuleSumReindex = moduleSumReindexThm{family.Add(registry.ProofEntry{
	Name: "ModuleSumReindex",
	Key:  "prop_79333d54ad45778b",
	Build: comm_monoid.CommMonoidOn.Law(Statement{
		Binders: "∀n:num. ∀σ:(num → num). ∀G:(num → A).",
		Hypotheses: []string{
			"∀a:num. a < n ⇒ σ(a) < n",
			"injective_on({a:num | a < n}, σ)",
			"∀a:num. a < n ⇒ G(a) ∈ c",
		},
		Conclusion: "module_sum(op, e, {a:num | a < n}, λa:num. G(σ(a))) = " +
			"module_sum(op, e, {a:num | a < n}, G)",
	},
		func(
			arg *Argument,
			monoid comm_monoid.CommMonoidFact[on.C],
			n *Expr[Nat],
			σ *Arrow[Nat, Nat],
			G *Arrow[Nat, A],
			into, injective, inC Fact,
		) {
			below := arg.TermAs[Set[Nat]]("{a:num | a < n}")
			onto := arg.Have(
				"every index below n is σ of one, σ being injective on them",
				"∀j:num. j < n ⇒ ∃i:num. i < n ∧ σ(i) = j",
				By(into, injective, functions.InjectiveOnDef, num_segment.BelowStrictInjectiveOnto))
			image := arg.Have(
				"so σ maps the indices below n onto themselves",
				"image(σ, {a:num | a < n}) = {a:num | a < n}",
				BySets(onto, into))
			arg.Show(
				"the sum of G ∘ σ is the sum of G over the image of σ, which is all of them",
				CalcEq(
					Leg(
						arg.TermAs[A]("module_sum(op, e, image(σ, {a:num | a < n}), G)"),
						"σ is injective, so summing G over its image is summing G ∘ σ",
						By(
							into,
							inC,
							injective,
							ModuleSumImage.Read(monoid).At(below, σ, G),
							num_segment.FiniteBelowStrict.At(n))),
					FinalLeg(
						"the image is all the indices below n",
						By(image))))
		}),
})}

// ModuleSumRightTranslation — a sum over a finite group is unchanged when
// the index is translated on the right by a member h: x ↦ x * h is
// one-to-one on the group, so it maps the group onto itself
// (cardinality.InjectiveImpImage), and ModuleSumImage reindexes.
var ModuleSumRightTranslation = moduleSumRightTranslationThm{family.Add(registry.ProofEntry{
	Name: "ModuleSumRightTranslation",
	Key:  "prop_c8c217c2fe6661e",
	Build: comm_monoid.CommMonoidOn.Law(Statement{
		Binders: "∀G:group_on(D). ∀h:D. ∀F:(D → A).",
		Hypotheses: []string{
			"finite(G.carrier)",
			"h ∈ G.carrier",
			"∀x:D. x ∈ G.carrier ⇒ F(x) ∈ c",
		},
		Conclusion: "module_sum(op, e, G.carrier, λx:D. F(x * h)) = module_sum(op, e, G.carrier, F)",
	},
		func(
			a *Argument,
			monoid comm_monoid.CommMonoidFact[on.C],
			G group.GroupFact[on.G],
			h *Expr[D],
			F *Arrow[D, A],
			hypotheses Fact,
		) {
			parts := a.Conjuncts(
				hypotheses,
				"G is finite",
				"h lies in G",
				"F takes its values in c")
			finite, hIn, values := parts[0], parts[1], parts[2]
			carrier := a.TermAs[Set[D]]("G.carrier")
			translate := a.TermAs[Fun[D, D]]("λx:D. x * h")
			permutes := a.Have(
				"right translation by h is a one-to-one map of G into G",
				"injective_on(G.carrier, λx:D. x * h) ∧ (∀x:D. x ∈ G.carrier ⇒ x * h ∈ G.carrier)",
				By(G, hIn, functions.InjectiveOnDef, group.RightCancelOn, group.MulIn))
			a.Show(
				"so it maps G onto G, and the sum is reindexed along it",
				By(
					finite,
					values,
					permutes,
					cardinality.InjectiveImpImage.At(carrier, translate),
					ModuleSumImage.Read(monoid).At(carrier, translate, F)))
		}),
})}

// ModuleSumMonoidHomomorphism — a map h that keeps the identity and
// carries the operation of a commutative monoid on c to a second
// operation carries a fold of a family valued in c to the fold of its
// images under the second operation, from the second identity. The
// images of c are a commutative monoid under op₂ with identity e₂, as
// the homomorphic image of one (comm_monoid.ImageCommMonoidOn). Then
// induction on the finite index set: both empty folds are e₂ = h(e); a
// new index x peels F(x) off the fold over c, h splits op(F(x), rest),
// the rest lying in c, and h(F(x)) peels off the fold of the images
// under the monoid on the images.
var ModuleSumMonoidHomomorphism = moduleSumMonoidHomomorphismThm{family.Add(registry.ProofEntry{
	Name: "ModuleSumMonoidHomomorphism",
	Key:  "prop_139f745afe1ec38e",
	Reading: "Nothing is asked of op₂ beyond what h carries: it is read at " +
		"images of c only. h(e) = e₂ is load-bearing at s = ∅, and h is asked to " +
		"carry op to op₂ on c only. A ring map's multiplicative part is such an " +
		"h, at the monoid comm_monoid_on(R.carrier, R.mul, R.one) of its source.",
	Build: comm_monoid.CommMonoidOn.Law(Statement{
		Binders: "∀op₂:(B → B → B). ∀e₂:B. ∀h:(A → B). ∀s:set(D). ∀F:(D → A).",
		Hypotheses: []string{
			"h(e) = e₂",
			"∀u v:A. u ∈ c ∧ v ∈ c ⇒ h(op(u, v)) = op₂(h(u), h(v))",
			"finite(s)",
			"∀x:D. x ∈ s ⇒ F(x) ∈ c",
		},
		Conclusion: "h(module_sum(op, e, s, F)) = module_sum(op₂, e₂, s, λx:D. h(F(x)))",
	},
		func(
			a *Argument,
			c *Expr[Set[A]],
			op *Arrow2[A, A, A],
			e *Expr[A],
			monoid comm_monoid.CommMonoidFact[on.C],
			op2 *Arrow2[B, B, B],
			e2 *Expr[B],
			h *Arrow[A, B],
			s *Expr[Set[D]],
			F *Arrow[D, A],
			hypotheses Fact,
		) {
			parts := a.Conjuncts(
				hypotheses,
				"h keeps the identity",
				"h carries op to op₂ on c",
				"s is finite",
				"F lies in c on s")
			keepsE, keepsOp, finS, onS := parts[0], parts[1], parts[2], parts[3]
			images := a.TermAs[Set[B]]("image(h, c)")
			imageMonoid := a.Have(
				"the images of c are a commutative monoid under op₂, with identity e₂",
				"comm_monoid_on(image(h, c), op₂, e₂)",
				By(comm_monoid.ImageCommMonoidOn.Read(monoid).At(op2, e2, images, h), keepsOp, keepsE))
			imagesOfF := a.TermAs[Fun[D, B]]("λx:D. h(F(x))")
			a.Show(
				"the induction carries the equation to every finite index set on which F lies in c, s among them",
				ByInduction(finite_set.FiniteInductFreshOn, finS, onS,
					Case(
						"both empty folds are e₂ = h(e)",
						By(Normalized, keepsE, ModuleSumEmpty.At(op, e, F), ModuleSumEmpty.At(op2, e2, imagesOfF))),
					Case(
						"one more index x: F(x) peels off the fold over c, h "+
							"splits op, and h(F(x)) peels off the fold of the images",
						Derive(func(b *Argument) {
							x := b.FixAs[D]()
							t := b.FixAs[Set[D]]()
							carried := b.Conjuncts(
								b.Assume(),
								"h carries the fold over t to the fold of the images",
								"x is a new index of t",
								"t is finite",
								"F(x) lies in c",
								"F lies in c on t")
							rest, notIn, finT, fxIn, onT := carried[0], carried[1], carried[2], carried[3], carried[4]
							fx, foldT := F.Apply(x), b.TermAs[A]("module_sum(op, e, t, F)")
							foldIn := b.Have(
								"the fold over t lies in c",
								"module_sum(op, e, t, F) ∈ c",
								By(finT, onT, ModuleSumIn.Read(monoid).At(t, F)))
							imagesOnT := b.Have(
								"h(F(y)) is an image at every index y of t",
								"∀y:D. y ∈ t ⇒ h(F(y)) ∈ image(h, c)",
								b.ForEach(func(y *Expr[D]) Action {
									return By(onT.At(y), set_image.FunInImage.At(h, c, F.Apply(y)))
								}))
							b.Show(
								"h of the fold over insert(x, t) is the fold of the images over insert(x, t)",
								CalcEq(
									Leg(
										b.TermAs[B]("h(op(F(x), module_sum(op, e, t, F)))"),
										"x is a new index of t: F(x) peels off the fold over c",
										By(finT, notIn, fxIn, onT, ModuleSumInsert.Read(monoid).At(t, x, F))),
									Leg(
										b.TermAs[B]("op₂(h(F(x)), h(module_sum(op, e, t, F)))"),
										"F(x) and the fold over t lie in c, where h carries op to op₂",
										By(fxIn, foldIn, keepsOp.At(fx, foldT))),
									Leg(
										b.TermAs[B]("op₂(h(F(x)), module_sum(op₂, e₂, t, λy:D. h(F(y))))"),
										"the claim carried to t",
										By(rest)),
									FinalLeg(
										"x is a new index of t: h(F(x)) peels off the fold of the images, under the monoid on the images",
										By(
											finT,
											notIn,
											fxIn,
											set_image.FunInImage.At(h, c, fx),
											imagesOnT,
											ModuleSumInsert.Read(imageMonoid).At(t, x, imagesOfF))),
								))
						}))))
		}),
})}

// ModuleSumConstant — under a commutative monoid on c, a fold of
// one member a of c over a finite index set is a combined with itself as
// many times as the set has members: by induction on the index set, the
// empty fold is e, which is a⁰, and a new index combines one more a
// with the fold before it while the count grows by one.
var ModuleSumConstant = moduleSumConstantThm{family.Add(registry.ProofEntry{
	Name: "ModuleSumConstant",
	Key:  "prop_a9bc63ef1e3f4a8b",
	Build: comm_monoid.CommMonoidOn.Law(Statement{
		Binders: "∀s:set(D). ∀a:A.",
		Hypotheses: []string{
			"finite(s)",
			"a ∈ c",
		},
		Conclusion: "module_sum(op, e, s, λx:D. a) = a ^ card(s)",
	},
		func(
			arg *Argument,
			monoid comm_monoid.CommMonoidFact[on.C],
			s *Expr[Set[D]],
			a *Expr[A],
			hypotheses Fact,
		) {
			parts := arg.Conjuncts(
				hypotheses,
				"s is finite",
				"a lies in c")
			finS, aIn := parts[0], parts[1]
			constant := arg.TermAs[Fun[D, A]]("λx:D. a")
			arg.Show(
				"the induction carries the count to every finite index set, s among them",
				ByInduction(finite_set.FiniteInductFresh, finS,
					Case(
						"the empty fold is e, which is a ^ 0, ∅ having no members",
						Simp(Fwd(ModuleSumEmpty), Fwd(cardinality.CardClauses), Fwd(comm_monoid.MonoidPowDef)),
						Basic()),
					Case(
						"a new index combines one more a with the fold, and the count grows by one",
						Derive(func(b *Argument) {
							x := b.FixAs[D]("x")
							t := b.FixAs[Set[D]]("t")
							carried := b.Conjuncts(
								b.Assume(),
								"the fold over t counts t",
								"x is a new index of t",
								"t is finite")
							rest, notIn, finT := carried[0], carried[1], carried[2]
							onT := b.Have(
								"a lies in c at every index of t",
								"∀y:D. y ∈ t ⇒ a ∈ c",
								b.ForEach(func(_ *Expr[D]) Action { return By(aIn) }))
							b.Show(
								"the fold over insert(x, t) is a combined with itself card(insert(x, t)) times",
								CalcEq(
									Leg(
										b.TermAs[A]("op(a, module_sum(op, e, t, λx:D. a))"),
										"x is a new index of t, where the fold combines one more a",
										By(finT, notIn, aIn, onT, ModuleSumInsert.Read(monoid).At(t, x, constant))),
									Leg(
										b.TermAs[A]("op(a, a ^ card(t))"),
										"the claim carried to t",
										By(Normalized, rest)),
									Leg(
										b.TermAs[A]("a ^ suc(card(t))"),
										"one more factor of a is the next power",
										Simp(Fwd(comm_monoid.MonoidPowDef)),
										Basic()),
									FinalLeg(
										"and insert(x, t) has one member more than t",
										By(Normalized, finT, notIn, cardinality.InsertCountsOneMore.At(t, x))),
								))
						}))))
		}),
})}

// ModuleSumIdentity — under a commutative monoid on c, a fold of a
// family that is e at every index of a finite set is e: the family is
// the constant e on the index set, the fold of a constant is its power to
// the count (ModuleSumConstant), and every power of e is e.
var ModuleSumIdentity = moduleSumIdentityThm{family.Add(registry.ProofEntry{
	Name: "ModuleSumIdentity",
	Key:  "prop_ca6515f17b768e53",
	Build: comm_monoid.CommMonoidOn.Law(Statement{
		Binders: "∀s:set(D). ∀F:(D → A).",
		Hypotheses: []string{
			"finite(s)",
			"∀x:D. x ∈ s ⇒ F(x) = e",
		},
		Conclusion: "module_sum(op, e, s, F) = e",
	},
		func(
			a *Argument,
			monoid comm_monoid.CommMonoidFact[on.C],
			s *Expr[Set[D]],
			F *Arrow[D, A],
			hypotheses Fact,
		) {
			parts := a.Conjuncts(
				hypotheses,
				"s is finite",
				"F is e on s")
			finS, identityOnS := parts[0], parts[1]
			op, identity := a.TermAs[Op[A]]("op"), a.TermAs[A]("e")
			identityIn := a.MemberOf[on.C](identity, comm_monoid.IdentityIn.Read(monoid))
			a.Show(
				"the fold of F is the fold of the constant e, card(s) copies of e, which combine to e",
				CalcEq(
					Leg(
						a.TermAs[A]("module_sum(op, e, s, λx:D. e)"),
						"F is e at every index of s",
						By(identityOnS, ModuleSumCongruence.At(op, identity, s, F, a.TermAs[Fun[D, A]]("λx:D. e")))),
					Leg(
						a.TermAs[A]("e ^ card(s)"),
						"a fold of the constant e counts the index set",
						By(finS, ModuleSumConstant.Read(monoid).At(s, identityIn))),
					FinalLeg(
						"and every power of e is e",
						By(comm_monoid.IdentityPowOn.Read(monoid).At(a.TermAs[Nat]("card(s)")))),
				))
		}),
})}

// ModuleSumAdd — under a commutative monoid on c, the fold of the
// termwise combination of two families valued in c combines their folds:
// by induction on the index set, both sides are e over ∅; a new index x
// puts op(F(x), G(x)) in front of the fold over the indices before it,
// which the claim carried there splits, and the four members of c regroup
// into F(x) before the fold of F and G(x) before the fold of G.
var ModuleSumAdd = moduleSumAddThm{family.Add(registry.ProofEntry{
	Name: "ModuleSumAdd",
	Key:  "prop_41ac3003e2d81720",
	Build: comm_monoid.CommMonoidOn.Law(Statement{
		Binders: "∀s:set(D). ∀F G:(D → A).",
		Hypotheses: []string{
			"finite(s)",
			"∀x:D. x ∈ s ⇒ F(x) ∈ c ∧ G(x) ∈ c",
		},
		Conclusion: "module_sum(op, e, s, λx:D. op(F(x), G(x))) = " +
			"op(module_sum(op, e, s, F), module_sum(op, e, s, G))",
	},
		func(
			a *Argument,
			monoid comm_monoid.CommMonoidFact[on.C],
			s *Expr[Set[D]],
			F, G *Arrow[D, A],
			hypotheses Fact,
		) {
			identity := a.MemberOf[on.C](a.TermAs[A]("e"), comm_monoid.IdentityIn.Read(monoid))
			termwise := a.TermAs[Fun[D, A]]("λx:D. op(F(x), G(x))")
			a.Show(
				"the induction carries the equation to every finite "+
					"index set on which F and G lie in c, s among them",
				ByInduction(finite_set.FiniteInductFreshOn, hypotheses,
					Case(
						"both empty folds are e, and e combined with e is e",
						By(ModuleSumEmpty, comm_monoid.LeftIdentityOn.Read(monoid).At(identity))),
					Case(
						"one more index x puts op(F(x), G(x)) in front, and the four members of c regroup",
						Derive(func(b *Argument) {
							x := b.FixAs[D]()
							t := b.FixAs[Set[D]]()
							carried := b.Conjuncts(
								b.Assume(),
								"the termwise fold over t splits",
								"x is a new index of t",
								"t is finite",
								"F(x) lies in c",
								"so does G(x)",
								"F and G lie in c on t")
							rest, notIn, finT, fxIn, gxIn, onT :=
								carried[0], carried[1], carried[2], carried[3], carried[4], carried[5]
							onTF := b.Have(
								"F lies in c on t",
								"∀y:D. y ∈ t ⇒ F(y) ∈ c",
								b.ForEach(func(y *Expr[D]) Action { return By(onT.At(y)) }))
							onTG := b.Have(
								"so does G",
								"∀y:D. y ∈ t ⇒ G(y) ∈ c",
								b.ForEach(func(y *Expr[D]) Action { return By(onT.At(y)) }))
							onTTermwise := b.Have(
								"and so does the termwise combination, c being closed under op",
								"∀y:D. y ∈ t ⇒ op(F(y), G(y)) ∈ c",
								b.ForEach(func(y *Expr[D]) Action {
									return By(onT.At(y), comm_monoid.OpIn.Read(monoid))
								}))
							fx := b.MemberOf[on.C](F.Apply(x), fxIn)
							gx := b.MemberOf[on.C](G.Apply(x), gxIn)
							foldF := b.MemberOf[on.C](b.TermAs[A]("module_sum(op, e, t, F)"),
								b.Have(
									"the fold of F over t lies in c",
									"module_sum(op, e, t, F) ∈ c",
									By(finT, onTF, ModuleSumIn.Read(monoid).At(t, F))))
							foldG := b.MemberOf[on.C](b.TermAs[A]("module_sum(op, e, t, G)"),
								b.Have(
									"so does the fold of G",
									"module_sum(op, e, t, G) ∈ c",
									By(finT, onTG, ModuleSumIn.Read(monoid).At(t, G))))
							// c is closed under op: the combinations the regrouping passes through are members.
							fgx := comm_monoid.OpIn.Read(monoid).At(fx, gx)
							folds := comm_monoid.OpIn.Read(monoid).At(foldF, foldG)
							gxFoldG := comm_monoid.OpIn.Read(monoid).At(gx, foldG)
							b.Show(
								"the termwise fold over insert(x, t) combines the folds of F and of G over insert(x, t)",
								CalcEq(
									Leg(
										b.TermAs[A]("op(op(F(x), G(x)), module_sum(op, e, t, λy:D. op(F(y), G(y))))"),
										"x is a new index of t, and op(F(x), G(x)) the term it adds",
										By(finT, notIn, fgx, onTTermwise, ModuleSumInsert.Read(monoid).At(t, x, termwise))),
									Leg(
										b.TermAs[A]("op(op(F(x), G(x)), op(module_sum(op, e, t, F), module_sum(op, e, t, G)))"),
										"the claim carried to t",
										By(rest)),
									Leg(
										b.TermAs[A]("op(op(F(x), module_sum(op, e, t, F)), op(G(x), module_sum(op, e, t, G)))"),
										"G(x) passes the fold of F, op associating and commuting on c",
										By(
											comm_monoid.AssocOn.Read(monoid).At(fx, gx, folds),
											comm_monoid.LeftCommOn.Read(monoid).At(gx, foldF, foldG),
											comm_monoid.AssocOn.Read(monoid).At(fx, foldF, gxFoldG))),
									FinalLeg(
										"x is a new index of t for F and for G",
										By(
											finT,
											notIn,
											fxIn,
											gxIn,
											onTF,
											onTG,
											ModuleSumInsert.Read(monoid).At(t, x, F),
											ModuleSumInsert.Read(monoid).At(t, x, G))),
								))
						}))))
		}),
})}

// ModuleSumIteratedOp — under a commutative monoid on the whole type, the
// fold from the monoid's identity is the mechanism's iterated operation:
// by induction on the index set, both empty folds are the identity, which
// is the operation's neutral element, and a new index combines its term
// with the fold before it on both sides.
var ModuleSumIteratedOp = moduleSumIteratedOpThm{family.Add(registry.ProofEntry{
	Name: "ModuleSumIteratedOp",
	Key:  "prop_a5d173f84aee97f2",
	Build: comm_monoid.CommMonoid.Law(Statement{
		Binders:    "∀s:set(D). ∀F:(D → A).",
		Hypotheses: []string{"finite(s)"},
		Conclusion: "module_sum(op, e, s, F) = iterated_op(op, s, F)",
	},
		func(a *Argument, monoid Fact, s *Expr[Set[D]], F *Arrow[D, A], finS Fact) {
			op, e := a.TermAs[Op[A]]("op"), a.TermAs[A]("e")
			onUniverse := a.Have(
				"the monoid is the monoid on its whole carrier",
				"comm_monoid_on(𝕌, op, e)",
				By(comm_monoid.CommMonoidOnUniverse.At(op, e), monoid))
			folding := comm_monoid.Monoidal.Read(monoid)
			a.Show(
				"the two folds agree by induction on their index set",
				ByInduction(finite_set.FiniteInductFresh, finS,
					Case(
						"both empty folds are the identity",
						By(ModuleSumEmpty.At(op, e, F), monoidal.Clauses.Read(folding), comm_monoid.Neutral.Read(monoid))),
					Case(
						"a fresh index contributes the same new term",
						Derive(func(b *Argument) {
							x := b.FixAs[D]("x")
							t := b.FixAs[Set[D]]("t")
							induction := b.Assume()
							b.Show(
								"the insertion clauses agree by the induction hypothesis",
								By(
									induction,
									ModuleSumInsert.Read(onUniverse).At(t, x, F),
									monoidal.OneTurn.Read(folding).At(t, x, F),
									set_basic.InUniv))
						}))))
		}),
})}

// ModuleSumDisjointUnion — under a commutative monoid on c, the fold
// over two disjoint finite index sets together combines the two folds.
// Induction on t, s held fixed: over ∅ the union is s and the empty fold is
// e, the identity of op; an index x added to t lies outside s by
// disjointness, so x is new to s ∪ t as well as to t, and peeling F(x) off
// both sides leaves the claim carried to t, F(x) passing the fold over s.
var ModuleSumDisjointUnion = moduleSumDisjointUnionThm{family.Add(registry.ProofEntry{
	Name: "ModuleSumDisjointUnion",
	Key:  "prop_81780495f259df36",
	Build: comm_monoid.CommMonoidOn.Law(Statement{
		Binders: "∀s t:set(D). ∀F:(D → A).",
		Hypotheses: []string{
			"finite(s)",
			"finite(t)",
			"disjoint(s, t)",
			"∀x:D. x ∈ s ∨ x ∈ t ⇒ F(x) ∈ c",
		},
		Conclusion: "module_sum(op, e, s ∪ t, F) = op(module_sum(op, e, s, F), module_sum(op, e, t, F))",
	},
		func(
			a *Argument,
			monoid comm_monoid.CommMonoidFact[on.C],
			s, t *Expr[Set[D]],
			F *Arrow[D, A],
			hypotheses Fact,
		) {
			parts := a.Conjuncts(
				hypotheses,
				"s is finite",
				"t is finite",
				"s and t are disjoint",
				"F lies in c on s and on t")
			finS, finT, disjointST, onST := parts[0], parts[1], parts[2], parts[3]
			onS := a.Have(
				"F lies in c on s",
				"∀x:D. x ∈ s ⇒ F(x) ∈ c",
				a.ForEach(func(x *Expr[D]) Action { return By(onST.At(x)) }))
			onT := a.Have(
				"and on t",
				"∀x:D. x ∈ t ⇒ F(x) ∈ c",
				a.ForEach(func(x *Expr[D]) Action { return By(onST.At(x)) }))
			sumS := a.MemberOf[on.C](a.TermAs[A]("module_sum(op, e, s, F)"),
				a.Have(
					"so the fold over s lies in c",
					"module_sum(op, e, s, F) ∈ c",
					By(finS, onS, ModuleSumIn.Read(monoid).At(s, F))))
			a.Show(
				"the induction carries the split to every finite index "+
					"set disjoint from s on which F lies in c, t among them",
				ByInduction(finite_set.FiniteInductFreshOn, finT, onT, Generalizing(disjointST),
					Case(
						"over ∅ the union is s, and the empty fold is e, the identity of op",
						Derive(func(b *Argument) {
							emptyUnion := b.Have(
								"∅ adds no index to s",
								"s ∪ ∅ = s",
								BySets())
							b.Show(
								"the fold over s is itself combined with e",
								By(emptyUnion, ModuleSumEmpty, comm_monoid.RightIdentityOn.Read(monoid).At(sumS)))
						})),
					Case(
						"one more index x lies outside s, and combines F(x) with both sides",
						Derive(func(b *Argument) {
							x := b.FixAs[D]()
							r := b.FixAs[Set[D]]("r")
							carried := b.Conjuncts(
								b.Assume(),
								"the split over r, for r disjoint from s",
								"x is a new index of r",
								"r is finite",
								"F(x) lies in c",
								"F lies in c on r")
							claimR, notIn, finR, fxIn, onR := carried[0], carried[1], carried[2], carried[3], carried[4]
							disjoint := b.Assume() // s and insert(x, r) are disjoint
							disjointR := b.Have(
								"s and r, a part of insert(x, r), are disjoint",
								"disjoint(s, r)",
								BySets(disjoint))
							sumR := b.MemberOf[on.C](b.TermAs[A]("module_sum(op, e, r, F)"),
								b.Have(
									"the fold over r lies in c",
									"module_sum(op, e, r, F) ∈ c",
									By(finR, onR, ModuleSumIn.Read(monoid).At(r, F))))
							fresh := b.Have(
								"x lies in insert(x, r), which s misses, and not in r: x is a new index of s ∪ r",
								"x ∉ s ∪ r",
								BySets(disjoint, notIn))
							finUnion := b.Have(
								"s ∪ r is finite",
								"finite(s ∪ r)",
								By(finS, finR, finite_set.FiniteUnion.At(s, r)))
							onUnion := b.Have(
								"F lies in c on s ∪ r",
								"∀y:D. y ∈ s ∪ r ⇒ F(y) ∈ c",
								b.ForEach(func(y *Expr[D]) Action {
									return BySets(onS.At(y), onR.At(y))
								}))
							reindex := b.Have(
								"adding x to r adds it to s ∪ r",
								"s ∪ insert(x, r) = insert(x, s ∪ r)",
								BySets())
							fx := b.MemberOf[on.C](F.Apply(x), fxIn)
							b.Show(
								"the fold over s ∪ insert(x, r) combines the fold over s with the fold over insert(x, r)",
								CalcEq(
									Leg(
										b.TermAs[A]("module_sum(op, e, insert(x, s ∪ r), F)"),
										"adding x to r adds it to s ∪ r",
										By(Normalized, reindex)),
									Leg(
										b.TermAs[A]("op(F(x), module_sum(op, e, s ∪ r, F))"),
										"x is a new index of s ∪ r",
										By(
											finUnion,
											fresh,
											fxIn,
											onUnion,
											ModuleSumInsert.Read(monoid).At(b.TermAs[Set[D]]("s ∪ r"), x, F))),
									Leg(
										b.TermAs[A]("op(F(x), op(module_sum(op, e, s, F), module_sum(op, e, r, F)))"),
										"the claim carried to r",
										By(claimR, disjointR)),
									Leg(
										b.TermAs[A]("op(module_sum(op, e, s, F), op(F(x), module_sum(op, e, r, F)))"),
										"F(x) passes the fold over s",
										By(comm_monoid.LeftCommOn.Read(monoid).At(fx, sumS, sumR))),
									FinalLeg(
										"x is a new index of r",
										By(finR, notIn, fxIn, onR, ModuleSumInsert.Read(monoid).At(r, x, F))),
								))
						}))))
		}),
})}

// ModuleSumCross — under a commutative monoid on c, a double fold over
// two finite index sets is the fold over the pairs. Induction on s: over ∅
// there is no row and no pair, and both folds are e. A new index x combines
// its row, the fold over t of F(x, ·), with the fold of the rows; on the
// right, the pairs over insert(x, s) are the pairs (x, y), y in t, together
// with the pairs over s, two disjoint finite sets, and the fold over the
// pairs (x, y) is the row of x, since y ↦ (x, y) is injective and the
// projections undo the pairing.
var ModuleSumCross = moduleSumCrossThm{family.Add(registry.ProofEntry{
	Name: "ModuleSumCross",
	Key:  "prop_70b516902d2f183",
	Build: comm_monoid.CommMonoidOn.Law(Statement{
		Binders: "∀s:set(D). ∀t:set(E). ∀F:(D → E → A).",
		Hypotheses: []string{
			"finite(s)",
			"finite(t)",
			"∀x:D. ∀y:E. x ∈ s ∧ y ∈ t ⇒ F(x, y) ∈ c",
		},
		Conclusion: "module_sum(op, e, s, λx:D. module_sum(op, e, t, λy:E. F(x, y))) = " +
			"module_sum(op, e, set_cross(s, t), λp:prod(D, E). F(fst(p), snd(p)))",
	},
		func(
			a *Argument,
			monoid comm_monoid.CommMonoidFact[on.C],
			s *Expr[Set[D]],
			t *Expr[Set[E]],
			_ *Arrow2[D, E, A],
			hypotheses Fact,
		) {
			parts := a.Conjuncts(
				hypotheses,
				"s is finite",
				"t is finite",
				"F lies in c on s × t")
			finS, finT, onST := parts[0], parts[1], parts[2]
			summand := a.TermAs[Fun[Prod[D, E], A]]("λp:prod(D, E). F(fst(p), snd(p))")
			projectFirst := pairs.Fst.Inst(TypeBinder.BindA[D](), TypeBinder.BindB[E]())
			projectSecond := pairs.Snd.Inst(TypeBinder.BindA[D](), TypeBinder.BindB[E]())
			crossFolds := a.TermAs[Set[Set[D]]](
				"λr:set(D). " +
					"    module_sum(op, e, r, λx:D. module_sum(op, e, t, λy:E. F(x, y))) = " +
					"    module_sum(op, e, set_cross(r, t), λp:prod(D, E). F(fst(p), snd(p)))")
			rowInC := a.TermAs[Set[D]]("λx:D. ∀y:E. y ∈ t ⇒ F(x, y) ∈ c")
			a.Show(
				"the induction carries the equation to every finite index set whose rows lie in c, s among them",
				ByInduction(finite_set.FiniteInductFreshOn.At(crossFolds, rowInC, s), finS, onST,
					Case(
						"over ∅ there is no row and no pair, and both folds are e",
						Derive(func(b *Argument) {
							emptyCross := b.Have(
								"no pair has its first component in ∅",
								"set_cross(∅⟨A:D⟩, t) = ∅",
								BySets(set_product.CrossEmptyIff.At(b.TermAs[Set[D]]("∅⟨A:D⟩"), t)))
							b.Show(
								"both folds are over ∅",
								By(emptyCross, ModuleSumEmpty))
						})),
					Case(
						"one more index x combines its row on the left and the pairs (x, y), y in t, on the right",
						Derive(func(b *Argument) {
							x := b.FixAs[D]()
							r := b.FixAs[Set[D]]("r")
							carried := b.Conjuncts(
								b.Assume(),
								"the equation over r",
								"x is a new index of r",
								"r is finite",
								"F(x, y) lies in c for every y in t",
								"F lies in c on r × t")
							claimR, notIn, finR, onRow, onR := carried[0], carried[1], carried[2], carried[3], carried[4]
							row := b.TermAs[Fun[E, A]]("λy:E. F(x, y)")
							rows := b.TermAs[Fun[D, A]]("λz:D. module_sum(op, e, t, λy:E. F(z, y))")
							rowIn := b.Have(
								"so the row of x, a finite fold of members of c, lies in c",
								"module_sum(op, e, t, λy:E. F(x, y)) ∈ c",
								By(finT, onRow, ModuleSumIn.Read(monoid).At(t, row)))
							rowsIn := b.Have(
								"and so does the row of every index of r",
								"∀z:D. z ∈ r ⇒ module_sum(op, e, t, λy:E. F(z, y)) ∈ c",
								By(finT, onR, ModuleSumIn.Read(monoid)))
							pairing := b.TermAs[Fun[E, Prod[D, E]]]("λy:E. (x, y)")
							pairsAtX := b.TermAs[Set[Prod[D, E]]]("image(λy:E. (x, y), t)")
							pairsOverR := b.TermAs[Set[Prod[D, E]]]("set_cross(r, t)")
							split := b.Have(
								"a pair over insert(x, r) has first component x or one in r",
								"set_cross(insert(x, r), t) = image(λy:E. (x, y), t) ∪ set_cross(r, t)",
								Unfold(set_product.SetCrossDef),
								BySets())
							disjoint := b.Have(
								"x is not in r, so no pair (x, y) lies over r",
								"disjoint(image(λy:E. (x, y), t), set_cross(r, t))",
								BySets(notIn, set_product.InCross))
							finAtX := b.Have(
								"the pairs (x, y), y in t, are finitely many",
								"finite(image(λy:E. (x, y), t))",
								By(finT, finite_set.FiniteImage.At(pairing, t)))
							finOverR := b.Have(
								"and so are the pairs over r",
								"finite(set_cross(r, t))",
								By(finR, finT, finite_set.FiniteProduct.At(r, t)))
							onParts := b.Have(
								"both parts lie in insert(x, r) × t, where the summand lies in c",
								"∀p:prod(D, E). p ∈ image(λy:E. (x, y), t) ∨ p ∈ set_cross(r, t) ⇒ F(fst(p), snd(p)) ∈ c",
								BySets(onRow, onR, split, set_product.InCrossProjections))
							injective := b.Have(
								"y ↦ (x, y) is injective, pairs being equal componentwise",
								"injective_on(t, λy:E. (x, y))",
								Unfold(functions.InjectiveOnDef),
								b.ForEach(func(u *Expr[E]) Action {
									return b.ForEach(func(v *Expr[E]) Action { return By(pairs.PairEq.At(x, u, x, v)) })
								}))
							onImage := b.Have(
								"at the pair (x, y) the summand is F(x, y), in c for y in t",
								"∀y:E. y ∈ t ⇒ F(fst((x, y)), snd((x, y))) ∈ c",
								Simp(Fwd(projectFirst), Fwd(projectSecond)),
								By(onRow))
							b.Show(
								"the fold of the rows over insert(x, r) is the fold over insert(x, r) × t",
								CalcEq(
									Leg(
										b.TermAs[A](
											"op(module_sum(op, e, t, λy:E. F(x, y)), "+
												"    module_sum(op, e, r, λz:D. module_sum(op, e, t, λy:E. F(z, y))))"),
										"x is a new index of r: its row comes off the fold of the rows",
										By(finR, notIn, rowIn, rowsIn, ModuleSumInsert.Read(monoid).At(r, x, rows))),
									Leg(
										b.TermAs[A](
											"op(module_sum(op, e, t, λy:E. F(x, y)), "+
												"    module_sum(op, e, set_cross(r, t), λp:prod(D, E). F(fst(p), snd(p))))"),
										"the equation carried to r",
										By(claimR)),
									Leg(
										b.TermAs[A](
											"op(module_sum(op, e, t, λy:E. F(fst((x, y)), snd((x, y)))), "+
												"    module_sum(op, e, set_cross(r, t), λp:prod(D, E). F(fst(p), snd(p))))"),
										"the projections undo the pairing",
										Simp(Fwd(projectFirst), Fwd(projectSecond)),
										Basic()),
									Leg(
										b.TermAs[A](
											"op(module_sum(op, e, image(λy:E. (x, y), t), λp:prod(D, E). F(fst(p), snd(p))), "+
												"    module_sum(op, e, set_cross(r, t), λp:prod(D, E). F(fst(p), snd(p))))"),
										"the row of x is the fold over the pairs (x, y), y ↦ (x, y) being injective",
										By(finT, injective, onImage, ModuleSumImage.Read(monoid).At(t, pairing, summand))),
									Leg(
										b.TermAs[A](
											"module_sum(op, e, image(λy:E. (x, y), t) ∪ set_cross(r, t), λp:prod(D, E). F(fst(p), snd(p)))"),
										"the two parts are disjoint finite sets",
										By(
											finAtX,
											finOverR,
											disjoint,
											onParts,
											Read(ModuleSumDisjointUnion, monoid).At(pairsAtX, pairsOverR, summand))),
									FinalLeg(
										"together they are the pairs over insert(x, r)",
										By(split)),
								))
						}))))
		}),
})}

// ModuleSumIndexedFunctionsInsert — under a commutative monoid on c, a fold
// over the functions on insert(a, K) is the fold over the value v at a of
// the folds over the functions on K, each with v laid at a. The functions
// over insert(a, K) are the values of X(a) laid at a over the functions over
// K (IndexedFunctionsInsert), that is the image of the pairs X(a) × (functions
// over K) under laying, and laying tells the pairs apart since a ∉ K. So the
// fold over them is the fold over the pairs (ModuleSumImage), and that
// is the double fold (ModuleSumCross).
var ModuleSumIndexedFunctionsInsert = moduleSumIndexedFunctionsInsertThm{family.Add(registry.ProofEntry{
	Name: "ModuleSumIndexedFunctionsInsert",
	Key:  "prop_916dcd4fe554ad8b",
	Build: comm_monoid.CommMonoidOn.Law(Statement{
		Binders: "∀K:set(I). ∀a:I. ∀z:(I → D). ∀X:(I → set(D)). ∀F:((I → D) → A).",
		Hypotheses: []string{
			"finite(K)",
			"a ∉ K",
			"∀i:I. i ∈ insert(a, K) ⇒ finite(X(i))",
			"∀f:(I → D). f ∈ indexed_functions(insert(a, K), z, X) ⇒ F(f) ∈ c",
		},
		Conclusion: "module_sum(op, e, indexed_functions(insert(a, K), z, X), F) = " +
			"module_sum(op, " +
			"    e, " +
			"    X(a), " +
			"    λv:D. " +
			"        module_sum(op, e, indexed_functions(K, z, X), λf:(I → D). F(λi:I. COND(i = a, v, f(i)))))",
		Abbrev: Abbrev{
			{Name: "pairs", Text: "set_cross(X(a), indexed_functions(K, z, X))"},
			{Name: "lay", Text: "λp:prod(D, I → D). λi:I. COND(i = a, fst(p), snd(p)(i))"},
		},
	},
		func(
			arg *Argument,
			monoid comm_monoid.CommMonoidFact[on.C],
			K *Expr[Set[I]],
			a *Expr[I],
			z *Arrow[I, D],
			X *Arrow[I, Set[D]],
			F *Arrow[Fun[I, D], A],
			hypotheses Fact,
		) {
			parts := arg.Conjuncts(
				hypotheses,
				"K is finite",
				"a is a new index of K",
				"every factor over insert(a, K) is finite",
				"F lies in c on the functions over insert(a, K)")
			finK, notIn, finFactors, onFunctions := parts[0], parts[1], parts[2], parts[3]
			factorA := X.Apply(a)
			overK := arg.TermAs[Set[Fun[I, D]]]("indexed_functions(K, z, X)")
			pairSet := arg.TermAs[Set[Prod[D, Fun[I, D]]]]("«pairs»")
			lay := arg.TermAs[Fun[Prod[D, Fun[I, D]], Fun[I, D]]]("«lay»")
			image := arg.Have(
				"the functions over insert(a, K), the values of X(a) laid "+
					"at a over the functions over K, are the lays of the pairs",
				"indexed_functions(insert(a, K), z, X) = image(«lay», «pairs»)",
				Simp(Fwd(indexed_functions.IndexedFunctionsInsert), Fwd(set_basic.Extension)),
				Derive(func(b *Argument) {
					b.FixAs[Fun[I, D]]("f")
					b.Iff()
					b.Forward(
						"a value v of X(a) laid at a over a function g over K is the lay of the pair (v, g)",
						func(d *Argument, member Fact) {
							v, g, laid := d.Unpack2As[D, Fun[I, D]](member, "v", "g")
							d.Show(
								"(v, g) is one of the pairs, and laying it gives f",
								By(
									laid,
									set_image.FunInImage.At(lay, pairSet, d.TermAs[Prod[D, Fun[I, D]]]("(v, g)")),
									set_product.InCross.At(factorA, overK, v, g),
									pairs.Fst.At(v, g),
									pairs.Snd.At(v, g)))
						})
					b.Backward(
						"the lay of a pair p is its first component laid at a over its second",
						func(d *Argument, member Fact) {
							p, source := d.UnpackAs[Prod[D, Fun[I, D]]](d.Simplified(member, Fwd(set_basic.InImage)), "p")
							d.Show(
								"the components of p lie in X(a) and among the functions over K",
								By(source, set_product.InCrossProjections.At(factorA, overK, p)))
						})
				}))
			injective := arg.Have(
				"laying tells the pairs apart",
				"injective_on(«pairs», «lay»)",
				Unfold(functions.InjectiveOnDef),
				Derive(func(b *Argument) {
					p := b.FixAs[Prod[D, Fun[I, D]]]("p")
					q := b.FixAs[Prod[D, Fun[I, D]]]("q")
					given := b.Conjuncts(
						b.Assume(),
						"p is one of the pairs",
						"so is q",
						"p and q lay to one function")
					pIn, qIn, same := given[0], given[1], given[2]
					agree := b.Have(
						"at an index of K, which is not a, the two lays are snd(p) and snd(q), so these agree",
						"∀i:I. i ∈ K ⇒ snd(p)(i) = snd(q)(i)",
						By(same, notIn))
					second := b.Have(
						"so snd(p) and snd(q), functions over K that agree on K, are equal",
						"snd(p) = snd(q)",
						By(
							pIn,
							qIn,
							agree,
							set_product.InCrossProjections.At(factorA, overK, p),
							set_product.InCrossProjections.At(factorA, overK, q),
							indexed_functions.IndexedFunctionsExtensional.At(
								K,
								z,
								X,
								b.TermAs[Fun[I, D]]("snd(p)"),
								b.TermAs[Fun[I, D]]("snd(q)"))))
					b.Show(
						"at a the two lays are fst(p) and fst(q), and a pair is the pair of its components",
						By(same, second, pairs.PairEta.At(p), pairs.PairEta.At(q)))
				}))
			finA := arg.Have(
				"X(a) is finite, a being an index of insert(a, K)",
				"finite(X(a))",
				By(finFactors.At(a), set_basic.InInsert.At(K, a, a)))
			finOverK := arg.Have(
				"the functions over K are finitely many, K and its factors being finite",
				"finite(indexed_functions(K, z, X))",
				By(
					finK,
					finFactors,
					indexed_functions.IndexedFunctionsFinite.At(K, z, X),
					At(set_basic.InInsert, K, a)))
			onLaid := arg.Have(
				"F lies in c at every lay of a value of X(a) over a "+
					"function over K, each a function over insert(a, K)",
				"∀v:D. ∀g:(I → D). v ∈ X(a) ∧ g ∈ indexed_functions(K, z, X) ⇒ F(λi:I. COND(i = a, v, g(i))) ∈ c",
				By(arg.Simplified(onFunctions, Fwd(indexed_functions.IndexedFunctionsInsert))))
			arg.Show(
				"the fold over the functions on insert(a, K) is the fold over the pairs, which is the double fold",
				CalcEq(
					Leg(
						arg.TermAs[A](
							"module_sum(op, e, «pairs», λp:prod(D, I → D). F(λi:I. COND(i = a, fst(p), snd(p)(i))))"),
						"the functions over insert(a, K) are the lays of the finitely many pairs, which laying tells apart",
						By(
							image,
							finA,
							finOverK,
							finite_set.FiniteProduct.At(factorA, overK),
							injective,
							onLaid,
							At(set_product.InCrossProjections, factorA, overK),
							ModuleSumImage.Read(monoid).At(pairSet, lay, F))),
					FinalLeg(
						"a fold over the pairs is the fold over v in X(a) of the folds over the functions g over K",
						By(
							finA,
							finOverK,
							onLaid,
							ModuleSumCross.Read(monoid).At(
								factorA,
								overK,
								arg.TermAs[Fun2[D, Fun[I, D], A]]("λv:D. λg:(I → D). F(λi:I. COND(i = a, v, g(i)))")))),
				))
		}),
})}

// PowNatSum — a member x of a commutative monoid raised to a finite sum of
// naturals is the product of its powers at the summands: k ↦ xᵏ takes
// zero to the identity and a sum of exponents to the product of the powers
// (PowAddOn), so it carries the finite sum, which is the fold of the
// naturals under +, to the fold of the powers
// (ModuleSumMonoidHomomorphism).
var PowNatSum = powNatSumThm{family.Add(registry.ProofEntry{
	Name: "PowNatSum",
	Key:  "prop_139624f9a100d1a5",
	Build: comm_monoid.CommMonoidOn.Law(Statement{
		Binders: "∀x:A. ∀s:set(D). ∀m:(D → num).",
		Hypotheses: []string{
			"x ∈ c",
			"finite(s)",
		},
		Conclusion: "x ^ nat_sum(s, m) = module_sum(op, e, s, λi:D. x ^ m(i))",
	},
		func(
			a *Argument,
			monoid comm_monoid.CommMonoidFact[on.C],
			x *Member[A, on.C],
			s *Expr[Set[D]],
			m *Arrow[D, Nat],
			finite Fact,
		) {
			plus := a.TermAs[Op[Nat]]("(+)")
			op := a.TermAs[Op[A]]("op")
			identity := a.TermAs[A]("e")
			power := a.TermAs[Fun[Nat, A]]("λj:num. x ^ j")
			asFold := a.Have(
				"the finite sum of naturals is the fold of the naturals under +",
				"nat_sum(s, m) = module_sum((+), 0, s, m)",
				By(
					Normalized,
					finite,
					nat_sum.CommMonoidNatAdd,
					nat_sum.NatSumDef,
					ModuleSumIteratedOp.At(plus, a.TermAs[Nat]("0"), s, m)))
			zero := a.Have(
				"the zeroth power is the identity",
				"x ^ 0 = e",
				By(comm_monoid.MonoidPowDef))
			additive := a.Have(
				"the power at a sum of exponents is the product of the powers",
				"∀u v:num. x ^ (u + v) = op(x ^ u, x ^ v)",
				By(x, comm_monoid.PowAddOn.Read(monoid)))
			naturals := a.Have(
				"the naturals are a commutative monoid under + on the whole type",
				"comm_monoid_on(𝕌, (+), 0)",
				By(nat_sum.CommMonoidNatAdd, comm_monoid.CommMonoidOnUniverse))
			a.Show(
				"so k ↦ x ^ k carries the fold of the naturals to the fold of the powers",
				By(
					asFold,
					zero,
					additive,
					finite,
					set_basic.InUniv,
					ModuleSumMonoidHomomorphism.Read(naturals).At(op, identity, power, s, m)))
		}),
})}

// ModuleSumSupport — a fold over a finite set does not see the indices
// where its term is the identity: over a commutative monoid on c, one such
// index at a time joins the part t, each combining e with the fold before it.
var ModuleSumSupport = moduleSumSupportThm{family.Add(registry.ProofEntry{
	Name: "ModuleSumSupport",
	Key:  "prop_57478d8ea0c0e8fa",
	Build: comm_monoid.CommMonoidOn.Law(Statement{
		Binders: "∀s t:set(D). ∀F:(D → A).",
		Hypotheses: []string{
			"finite(s)",
			"t ⊆ s",
			"∀x:D. x ∈ s ⇒ F(x) ∈ c",
			"∀x:D. x ∈ s ∧ x ∉ t ⇒ F(x) = e",
		},
		Conclusion: "module_sum(op, e, s, F) = module_sum(op, e, t, F)",
	},
		func(
			a *Argument,
			monoid comm_monoid.CommMonoidFact[on.C],
			s, t *Expr[Set[D]],
			F *Arrow[D, A],
			hypotheses Fact,
		) {
			parts := a.Conjuncts(
				hypotheses,
				"s is finite",
				"t is a part of s",
				"F lies in c on s",
				"F is e on s off t")
			finS, tSub, onS, offT := parts[0], parts[1], parts[2], parts[3]
			finT := a.Have(
				"t, a part of a finite set, is finite",
				"finite(t)",
				By(finS, tSub, finite_set.FiniteSubset.At(t, s)))
			onT := a.Have(
				"F lies in c on t",
				"∀x:D. x ∈ t ⇒ F(x) ∈ c",
				a.ForEach(func(x *Expr[D]) Action { return BySets(tSub, onS.At(x)) }))
			foldT := a.MemberOf[on.C](a.TermAs[A]("module_sum(op, e, t, F)"),
				a.Have(
					"so the fold over t lies in c",
					"module_sum(op, e, t, F) ∈ c",
					By(finT, onT, ModuleSumIn.Read(monoid).At(t, F))))
			rest := a.Have(
				"the rest of s is finite, and each of its indices lies off t with term e, a member of c",
				"finite(s ∖ t) ∧ (∀x:D. x ∈ s ∖ t ⇒ x ∉ t ∧ F(x) ∈ c ∧ F(x) = e)",
				By(finS, onS, offT, finite_set.FiniteDiff.At(s, t), set_basic.InDiff))
			enlarged := a.Have(
				"joining the rest of s to t leaves the fold unchanged",
				"module_sum(op, e, (s ∖ t) ∪ t, F) = module_sum(op, e, t, F)",
				ByInduction(
					finite_set.FiniteInductFreshOn.At(
						a.TermAs[Set[Set[D]]]("λu:set(D). module_sum(op, e, u ∪ t, F) = module_sum(op, e, t, F)"),
						a.TermAs[Set[D]]("λx:D. x ∉ t ∧ F(x) ∈ c ∧ F(x) = e"),
						a.TermAs[Set[D]]("s ∖ t")),
					rest,
					Case(
						"joining nothing changes nothing",
						Simp(Fwd(set_algebra.UnionEmpty)),
						Refl()),
					Case(
						"one more index contributes e in front of the fold before it",
						Derive(func(b *Argument) {
							x := b.FixAs[D]("x")
							u := b.FixAs[Set[D]]("u")
							carried := b.Conjuncts(
								b.Assume(),
								"joining u leaves the fold unchanged",
								"x is a new index of u",
								"u is finite",
								"x lies off t",
								"F(x) lies in c",
								"F(x) is e",
								"the indices of u lie off t with term e")
							ih, notInU, finU, offTx, fxIn, fxUnit, onU :=
								carried[0], carried[1], carried[2], carried[3], carried[4], carried[5], carried[6]
							joined := b.TermAs[Set[D]]("u ∪ t")
							finJoined := b.Have(
								"u ∪ t is finite",
								"finite(u ∪ t)",
								By(finU, finT, finite_set.FiniteUnion.At(u, t)))
							notInJoined := b.Have(
								"x is a new index of u ∪ t",
								"x ∉ u ∪ t",
								BySets(notInU, offTx))
							onJoined := b.Have(
								"F lies in c on u ∪ t",
								"∀y:D. y ∈ u ∪ t ⇒ F(y) ∈ c",
								b.ForEach(func(y *Expr[D]) Action {
									return BySets(onT.At(y), onU.At(y))
								}))
							b.Show(
								"the fold over insert(x, u ∪ t) puts e in front of the fold over t",
								Simp(Rev(set_algebra.InsertUnionEq)),
								By(
									ih,
									fxUnit,
									fxIn,
									finJoined,
									notInJoined,
									onJoined,
									ModuleSumInsert.Read(monoid).At(joined, x, F),
									comm_monoid.LeftIdentityOn.Read(monoid).At(foldT)))
						}))))
			split := a.Have(
				"s is the rest of s together with t",
				"s = (s ∖ t) ∪ t",
				BySets(tSub))
			a.Show(
				"the fold over s is the fold over t",
				CalcEq(
					Leg(
						a.TermAs[A]("module_sum(op, e, (s ∖ t) ∪ t, F)"),
						"s is the rest of s together with t",
						By(Normalized, split)),
					FinalLeg(
						"and joining that rest changes nothing",
						By(enlarged))))
		}),
})}

// ModuleSumSupportedImage — if F takes the value e outside the image
// of an injection from s into t, fold F over t by folding F ∘ g over s.
// Discard the identity terms, then count each image index once.
var ModuleSumSupportedImage = moduleSumSupportedImageThm{family.Add(registry.ProofEntry{
	Name: "ModuleSumSupportedImage",
	Key:  "prop_f930d52c6969b5eb",
	Build: comm_monoid.CommMonoidOn.Law(Statement{
		Binders: "∀t:set(E). ∀s:set(D). ∀g:(D → E). ∀F:(E → A).",
		Hypotheses: []string{
			"finite(t)",
			"finite(s)",
			"image(g, s) ⊆ t",
			"injective_on(s, g)",
			"∀y:E. y ∈ t ⇒ F(y) ∈ c",
			"∀y:E. y ∈ t ∧ y ∉ image(g, s) ⇒ F(y) = e",
		},
		Conclusion: "module_sum(op, e, t, F) = module_sum(op, e, s, λx:D. F(g(x)))",
	},
		func(
			a *Argument,
			monoid comm_monoid.CommMonoidFact[on.C],
			t *Expr[Set[E]],
			s *Expr[Set[D]],
			g *Arrow[D, E],
			F *Arrow[E, A],
			finiteT, finiteS, imageSubset, injective, onT, offImage Fact,
		) {
			onImage := a.Have(
				"g maps s into t, where F takes values in c",
				"∀x:D. x ∈ s ⇒ F(g(x)) ∈ c",
				a.ForEach(func(x *Expr[D]) Action { return BySets(imageSubset, onT.At(g.Apply(x))) }))
			a.Show(
				"fold F over t by running through s",
				CalcEq(
					Leg(
						a.TermAs[A]("module_sum(op, e, image(g, s), F)"),
						"discard the identity terms outside the image",
						By(finiteT, imageSubset, onT, offImage, ModuleSumSupport.Read(monoid))),
					FinalLeg(
						"each image index has exactly one preimage in s",
						By(finiteS, injective, onImage, ModuleSumImage.Read(monoid)))))
		}),
})}

// ModuleSumSingle — a fold over a part t of {x} is F(x), when F(x) is e
// should x lie off t: the fold over t is the fold over {x}, one term before
// the empty fold.
var ModuleSumSingle = moduleSumSingleThm{family.Add(registry.ProofEntry{
	Name: "ModuleSumSingle",
	Key:  "prop_388c00e860c34814",
	Build: comm_monoid.CommMonoidOn.Law(Statement{
		Binders: "∀t:set(D). ∀x:D. ∀F:(D → A).",
		Hypotheses: []string{
			"t ⊆ {x}",
			"F(x) ∈ c",
			"x ∉ t ⇒ F(x) = e",
		},
		Conclusion: "module_sum(op, e, t, F) = F(x)",
	},
		func(
			a *Argument,
			monoid comm_monoid.CommMonoidFact[on.C],
			t *Expr[Set[D]],
			x *Expr[D],
			F *Arrow[D, A],
			hypotheses Fact,
		) {
			parts := a.Conjuncts(
				hypotheses,
				"t is a part of {x}",
				"F(x) lies in c",
				"F(x) is e should x lie off t")
			tSub, inC, offT := parts[0], parts[1], parts[2]
			single := a.TermAs[Set[D]]("{x}")
			onSingle := a.Have(
				"F lies in c on {x}",
				"∀y:D. y ∈ {x} ⇒ F(y) ∈ c",
				a.ForEach(func(y *Expr[D]) Action {
					return By(Normalized, inC, set_basic.InSing.At(y, x))
				}))
			offPart := a.Have(
				"and is e on {x} off t",
				"∀y:D. y ∈ {x} ∧ y ∉ t ⇒ F(y) = e",
				a.ForEach(func(y *Expr[D]) Action { return By(offT, set_basic.InSing.At(y, x)) }))
			emptyFinite := a.Have(
				"∅ is finite",
				"finite(∅⟨A:D⟩)",
				By(finite_set.FiniteRules))
			nothingInEmpty := a.Have(
				"and F lies in c at every index of ∅",
				"∀y:D. y ∈ ∅ ⇒ F(y) ∈ c",
				a.ForEach(func(y *Expr[D]) Action { return By(set_basic.NotInEmpty.At(y)) }))
			a.Show(
				"the fold over t is the fold over {x}, which is F(x)",
				CalcEq(
					Leg(
						a.TermAs[A]("module_sum(op, e, {x}, F)"),
						"the indices of {x} off t have term e",
						By(
							finite_set.FiniteSing.At(x),
							tSub,
							onSingle,
							offPart,
							ModuleSumSupport.Read(monoid).At(single, t, F))),
					Leg(
						a.TermAs[A]("op(F(x), module_sum(op, e, ∅, F))"),
						"x is a new index of the empty set",
						By(
							emptyFinite,
							inC,
							nothingInEmpty,
							set_basic.NotInEmpty.At(x),
							ModuleSumInsert.Read(monoid).At(a.TermAs[Set[D]]("∅"), x, F))),
					Leg(
						a.TermAs[A]("op(F(x), e)"),
						"the empty fold is e",
						By(ModuleSumEmpty)),
					FinalLeg(
						"e is the unit",
						By(inC, comm_monoid.RightIdentityOn.Read(monoid).AsFact().At(F.Apply(x))))))
		}),
})}

// ModuleSumAtOneIndex — a sum whose terms are e on s off one index x of s
// is its term at x: F is e on s off {x}, so the sum over s is the sum over
// {x} (ModuleSumSupport), and a sum over {x} is F(x)
// (ModuleSumSingle).
var ModuleSumAtOneIndex = moduleSumAtOneIndexThm{family.Add(registry.ProofEntry{
	Name: "ModuleSumAtOneIndex",
	Key:  "prop_ec2016999af0c755",
	Build: comm_monoid.CommMonoidOn.Law(Statement{
		Binders: "∀s:set(D). ∀x:D. ∀F:(D → A).",
		Hypotheses: []string{
			"finite(s)",
			"x ∈ s",
			"∀y:D. y ∈ s ⇒ F(y) ∈ c",
			"∀y:D. y ∈ s ∧ y ≠ x ⇒ F(y) = e",
		},
		Conclusion: "module_sum(op, e, s, F) = F(x)",
	},
		func(
			a *Argument,
			monoid comm_monoid.CommMonoidFact[on.C],
			s *Expr[Set[D]],
			x *Expr[D],
			F *Arrow[D, A],
			hypotheses Fact,
		) {
			parts := a.Conjuncts(
				hypotheses,
				"s is finite",
				"x is an index of s",
				"F lies in c on s",
				"F is e on s off x")
			finS, xIn, onS, offX := parts[0], parts[1], parts[2], parts[3]
			single := a.TermAs[Set[D]]("{x}")
			offSingle := a.Have(
				"F is e on s off {x}",
				"∀y:D. y ∈ s ∧ y ∉ {x} ⇒ F(y) = e",
				a.ForEach(func(y *Expr[D]) Action {
					return By(offX.At(y), set_basic.InSing.At(y, x))
				}))
			fx := a.Have(
				"F(x) lies in c",
				"F(x) ∈ c",
				By(onS.At(x), xIn))
			a.Show(
				"the sum over s is its term at x",
				CalcEq(
					Leg(
						a.TermAs[A]("module_sum(op, e, {x}, F)"),
						"F is e on s off x, so the sum over s shrinks to {x}",
						By(
							finS,
							set_order.SingSubset.At(s, x),
							xIn,
							onS,
							offSingle,
							ModuleSumSupport.Read(monoid).At(s, single, F))),
					FinalLeg(
						"and a sum over {x} is its one term",
						By(
							fx,
							set_order.SubsetRefl.At(single),
							set_basic.InSing.At(x, x),
							ModuleSumSingle.Read(monoid).At(single, x, F))),
				))
		}),
})}

// SupportSumAdditive — a sum over the support of a divisor, each point
// reading its coefficient through a map that carries add to the monoid's
// operation, is additive in the divisor: all three sums run over one
// finite set holding the supports, where the terms split. The
// coefficients ask for no structure beyond zero added to itself being
// zero, which puts the support of the sum inside that set; a divisor's
// integers under addition are the instance.
var SupportSumAdditive = supportSumAdditiveThm{family.Add(registry.ProofEntry{
	Name: "SupportSumAdditive",
	Key:  "prop_235b967b7fa30a79",
	Build: comm_monoid.CommMonoidOn.Law(Statement{
		Binders: "∀s:set(B). ∀add:(C → C → C). ∀zero:C. ∀D E:(B → C). ∀F:(B → C → A).",
		Hypotheses: []string{
			"add(zero, zero) = zero",
			"finite(s)",
			"∀P:B. D(P) ≠ zero ⇒ P ∈ s",
			"∀P:B. E(P) ≠ zero ⇒ P ∈ s",
			"∀P:B. " +
				"    P ∈ s ⇒ " +
				"    (∀n:C. F(P, n) ∈ c) ∧ F(P, zero) = e ∧ (∀i j:C. F(P, add(i, j)) = op(F(P, i), F(P, j)))",
		},
		Conclusion: "«supportSum»(λP:B. add(D(P), E(P))) = op(«supportSum»(D), «supportSum»(E))",
		Abbrev: Abbrev{
			{Name: "supportSum", Text: "λG:(B → C). module_sum(op, e, fun_support(zero, G), λP:B. F(P, G(P)))"},
		},
	},
		func(
			a *Argument,
			monoid comm_monoid.CommMonoidFact[on.C],
			s *Expr[Set[B]],
			add *Arrow2[C, C, C],
			zero *Expr[C],
			D, E *Arrow[B, C],
			F *Arrow2[B, C, A],
			hypotheses Fact,
		) {
			parts := a.Conjuncts(
				hypotheses,
				"zero added to zero is zero",
				"s is finite",
				"s holds the support of D",
				"s holds the support of E",
				"F carries add to op at each point of s")
			idempotent, finS, inSD, inSE, laws := parts[0], parts[1], parts[2], parts[3], parts[4]
			members := a.Have(
				"F lies in c at each point of s",
				"∀P:B. ∀n:C. P ∈ s ⇒ F(P, n) ∈ c",
				Derive(func(b *Argument) {
					P := b.FixAs[B]("P")
					b.FixAs[C]("n")
					inS := b.Assume()
					b.Show(
						"the first law at P",
						By(Normalized, inS, laws.At(P)))
				}))
			unit := a.Have(
				"F at zero is e at each point of s",
				"∀P:B. P ∈ s ⇒ F(P, zero) = e",
				Derive(func(b *Argument) {
					P := b.FixAs[B]("P")
					inS := b.Assume()
					b.Show(
						"the second law at P",
						By(inS, laws.At(P)))
				}))
			splits := a.Have(
				"F carries add to op at each point of s",
				"∀P:B. ∀i j:C. P ∈ s ⇒ F(P, add(i, j)) = op(F(P, i), F(P, j))",
				Derive(func(b *Argument) {
					P := b.FixAs[B]("P")
					b.FixAs[C]("i")
					b.FixAs[C]("j")
					inS := b.Assume()
					b.Show(
						"the third law at P",
						By(Normalized, inS, laws.At(P)))
				}))
			enlarge := a.Have(
				"a sum over a support held by s is the sum over s",
				Statement{
					Binders:    "∀G:(B → C).",
					Hypotheses: []string{"∀P:B. G(P) ≠ zero ⇒ P ∈ s"},
					Conclusion: "module_sum(op, e, s, λP:B. F(P, G(P))) = «supportSum»(G)",
				},
				Derive(func(b *Argument) {
					b.FixAs[Fun[B, C]]("G")
					inS := b.Assume()
					part := b.Have(
						"the support of G is a part of s",
						"fun_support(zero, G) ⊆ s",
						BySets(inS))
					onS := b.Have(
						"the term lies in c on s",
						"∀P:B. P ∈ s ⇒ F(P, G(P)) ∈ c",
						Derive(func(c *Argument) {
							P := c.FixAs[B]("P")
							inS := c.Assume()
							c.Show(
								"F lies in c at P",
								By(inS, members.At(P, c.TermAs[C]("G(P)"))))
						}))
					offSupport := b.Have(
						"off the support the term is F at zero, which is e",
						"∀P:B. P ∈ s ∧ P ∉ fun_support(zero, G) ⇒ F(P, G(P)) = e",
						Derive(func(c *Argument) {
							P := c.FixAs[B]("P")
							off := c.Conjuncts(
								c.Assume(),
								"P lies in s",
								"G vanishes at P")
							vanishes := c.Have(
								"G vanishes at P",
								"G(P) = zero",
								BySets(off[1]))
							c.Show(
								"F at zero is e at P",
								vanishes.Rw(),
								By(off[0], unit.At(P)))
						}))
					b.Show(
						"the sum over s drops the indices with term e",
						By(
							finS,
							part,
							onS,
							offSupport,
							At(ModuleSumSupport.Read(monoid),
								s,
								b.TermAs[Set[B]]("fun_support(zero, G)"),
								b.TermAs[Fun[B, A]]("λP:B. F(P, G(P))"))))
				}))
			inSSum := a.Have(
				"s holds the support of the sum of D and E",
				"∀P:B. add(D(P), E(P)) ≠ zero ⇒ P ∈ s",
				Derive(func(b *Argument) {
					P := b.FixAs[B]("P")
					nonzero := b.Assume()
					off := b.SupposeNot()
					b.Show(
						"off s both coefficients are zero, and zero added to zero is zero",
						By(Normalized, nonzero, off, inSD.At(P), inSE.At(P), idempotent))
				}))
			product := a.TermAs[Fun2[A, A, A]]("op")
			unitElement := a.TermAs[A]("e")
			termD := a.TermAs[Fun[B, A]]("λP:B. F(P, D(P))")
			termE := a.TermAs[Fun[B, A]]("λP:B. F(P, E(P))")
			a.Show(
				"all three sums run over s, where the terms split",
				CalcEq(
					Leg(
						a.TermAs[A]("module_sum(op, e, s, λP:B. F(P, add(D(P), E(P))))"),
						"s holds the support of the sum",
						By(inSSum, enlarge.At(a.TermAs[Fun[B, C]]("λP:B. add(D(P), E(P))")))),
					Leg(
						a.TermAs[A]("module_sum(op, e, s, λP:B. op(F(P, D(P)), F(P, E(P))))"),
						"the terms split at each point of s",
						By(
							splits,
							ModuleSumCongruence.At(
								product,
								unitElement,
								s,
								a.TermAs[Fun[B, A]]("λP:B. F(P, add(D(P), E(P)))"),
								a.TermAs[Fun[B, A]]("λP:B. op(F(P, D(P)), F(P, E(P)))")))),
					Leg(
						a.TermAs[A]("op(module_sum(op, e, s, λP:B. F(P, D(P))), module_sum(op, e, s, λP:B. F(P, E(P))))"),
						"the sum of the products is the product of the sums",
						By(finS, members, ModuleSumAdd.Read(monoid).At(s, termD, termE))),
					FinalLeg(
						"each of the two is its sum over its support",
						By(inSD, inSE, enlarge.At(D), enlarge.At(E)))))
		}),
})}
