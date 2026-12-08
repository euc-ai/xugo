// fold.go — the chapter's fold part: list_fold over a concatenation and a
// mapped list, the fold of a constant list, the product of a list in a
// commutative monoid and its laws, the fold reached by descent along a grade,
// and list_sum and list_product, the folds at addition and multiplication.

package list

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/registry"
)

// FoldAppend — a fold over a concatenation is the fold over the
// first list started at the fold over the second. By induction on l,
// with f, b and m fixed. The empty list in front of m is m and a fold
// over nil returns its starting value, so at nil both sides are the
// fold over m. At a head in front, list_append's step clause exposes that
// head, list_fold's step clause then puts f(h, …) in front on both sides,
// and the hypothesis identifies the folds standing inside.
var FoldAppend = foldAppendThm{family.Add(registry.ProofEntry{
	Name: "FoldAppend",
	Key:  "prop_5acad73eb893a578",
	Build: family.Theorem("∀f:(A → B → B). ∀b:B. ∀l m:list(A). "+
		"    list_fold(f, list_append(l, m), b) = list_fold(f, l, list_fold(f, m, b))",
		func(a *Argument, f *Arrow2[A, B, B], b *Expr[B], l, m *Expr[List[A]]) {
			a.Induct(l)
			a.Base(
				"l = nil: the concatenation is m and the fold over nil is "+
					"its starting value, so both sides are list_fold(f, m, b)",
				Simp(Fwd(ListAppendDef), Fwd(ListFoldDef)),
				Refl())
			a.Step(
				"l = cons(h, t): both sides put f(h, …) in front, and the hypothesis identifies what stands inside",
				// The branch is `step`, not the usual `b`: the statement's
				// own starting value is bound to that letter here.
				func(step *Argument, ih Fact) {
					step.Show(
						"the inner folds, list_fold(f, list_append(t, m), b) and "+
							"list_fold(f, t, list_fold(f, m, b)), agree by the hypothesis",
						Simp(Fwd(ListAppendDef), Fwd(ListFoldDef)),
						ih.Rw(),
						TrivialNormalized())
				})
		}),
})}

// FoldMap — folding the image of a list under f is folding the list with f
// applied at each step. By induction on l: at nil both folds are e, and at a
// head h both put op(f(h), …) in front of the folds of the tails, which agree
// by the hypothesis.
var FoldMap = foldMapThm{family.Add(registry.ProofEntry{
	Name: "FoldMap",
	Key:  "prop_b8fe9869f03898f2",
	Build: family.Theorem("∀f:(A → B). ∀op:(B → C → C). ∀e:C. ∀l:list(A). "+
		"    list_fold(op, list_map(f, l), e) = list_fold(λa:A. λz:C. op(f(a), z), l, e)",
		func(a *Argument, f *Arrow[A, B], op *Arrow2[B, C, C], e *Expr[C], l *Expr[List[A]]) {
			mapped := Fwd(ListMapDef.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[B]()))
			foldImage := Fwd(ListFoldDef.Inst(TypeBinder.BindA[B](), TypeBinder.BindB[C]()))
			foldList := Fwd(ListFoldDef.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[C]()))
			a.Induct(l)
			a.Base(
				"at nil both folds are e",
				Simp(mapped, foldImage, foldList),
				Refl())
			a.Step(
				"at a head h both folds put op(f(h), …) in front of the folds of the tails",
				func(b *Argument, ih Fact) {
					b.Show(
						"the folds of the tails agree by the hypothesis",
						Simp(mapped, foldImage, foldList),
						By(Normalized, ih))
				})
		}),
})}

// ConstantListFold — folding a list all of whose entries are x is taking
// x to the power of its length: one factor of x for each entry.
var ConstantListFold = constantListFoldThm{family.Add(registry.ProofEntry{
	Name: "ConstantListFold",
	Key:  "prop_4c077fce63dc000",
	Build: family.Theorem(Statement{
		Binders: "∀op:(A → A → A). ∀e x:A. ∀l:list(A).",
		Hypotheses: []string{
			"∀y:A. list_member(y, l) ⇒ y = x",
		},
		Conclusion: "list_fold(op, l, e) = monoid_pow(op, e, x, list_length(l))",
	},
		func(a *Argument, op *Arrow2[A, A, A], e, x *Expr[A]) {
			a.Induct("l")
			a.Base(
				"the empty list folds to e, which is x to the power 0",
				By(Normalized, ListFoldDef, ListLengthDef, comm_monoid.MonoidPowDef))
			a.Step(
				"one more entry, which is x, is one more factor of x",
				func(b *Argument, ih Fact) {
					b.Show(
						"the head is x and the tail folds to x to its length",
						Simp(Fwd(ListFoldDef), Fwd(ListLengthDef), Fwd(comm_monoid.MonoidPowDef), Fwd(ListMemberDef)),
						By(ih))
				})
		}),
})}

// CommMonoidFold — the product of a list of members of a commutative monoid
// is a member, and the product started at a member a instead of the unit is a
// times the product. Opening list_monoid_product, by induction on the list:
// the empty list's product is its start, and a member in front is one more
// factor, regrouped by associativity. The product multiplies each entry on
// the right, the fold of cons(h, t) being op(fold of t, h), as the coset
// products that read these laws are written.
var CommMonoidFold = commMonoidFoldThm{family.Add(registry.ProofEntry{
	Name: "CommMonoidFold",
	Key:  "prop_8263b78f186caadc",
	Build: family.Theorem(Statement{
		Abbrev: Abbrev{
			{Name: "fold", Text: "λl:list(A). list_fold(λy:A. λz:A. op(z, y), l, e)"},
		},
		Binders: "∀S:comm_monoid_on(A). ∀l:list(A).",
		Hypotheses: []string{
			"∀y:A. list_member(y, l) ⇒ y ∈ S",
		},
		Conclusion: "list_monoid_product(op, e, l) ∈ S ∧ " +
			"(∀a:A. a ∈ S ⇒ list_monoid_product(op, a, l) = op(a, list_monoid_product(op, e, l)))",
	},
		func(a *Argument, S comm_monoid.CommMonoidFact[on.S]) {
			a.Do(Simp(Fwd(ListMonoidProductDef)))
			a.Induct("l")
			a.Base(
				"the empty list folds to its start: e lies in S, and a is a times e",
				Simp(Fwd(ListFoldDef), Fwd(ListMemberDef)),
				By(comm_monoid.IdentityIn.Read(S), comm_monoid.RightIdentityOn.Read(S)))
			a.Step(
				"a member h in front is one more factor of the fold",
				func(b *Argument, ih Fact) {
					b.StepArgs("h", "t")
					members := b.Assume()
					parts := b.Have(
						"h lies in S, and so does every member of the tail",
						"h ∈ S ∧ (∀y:A. list_member(y, t) ⇒ y ∈ S)",
						By(members, ListMemberDef))
					tail := b.Have(
						"so the tail folds into S, and from a to a times its fold",
						"«fold»(t) ∈ S ∧ (∀a:A. a ∈ S ⇒ list_fold(λy:A. λz:A. op(z, y), t, a) = op(a, «fold»(t)))",
						By(parts, ih))
					b.Show(
						"the tail's fold times h lies in S, and regroups past a",
						Simp(Fwd(ListFoldDef)),
						By(comm_monoid.OpIn.Read(S), comm_monoid.AssocOn.Read(S), parts, tail))
				})
		}),
})}

// CommMonoidFoldAppend — in a commutative monoid, the product of a
// concatenation of two lists of members is the product of their products.
// The fold over l before b is the fold over l started at the fold over b
// (FoldAppend), which is that product times the product of l (CommMonoidFold).
var CommMonoidFoldAppend = commMonoidFoldAppendThm{family.Add(registry.ProofEntry{
	Name: "CommMonoidFoldAppend",
	Key:  "prop_9859822a51120914",
	Build: family.Theorem(Statement{
		Binders: "∀S:comm_monoid_on(A). ∀l b:list(A).",
		Hypotheses: []string{
			"∀x:A. list_member(x, l) ⇒ x ∈ S",
			"∀x:A. list_member(x, b) ⇒ x ∈ S",
		},
		Conclusion: "list_monoid_product(op, e, list_append(l, b)) = " +
			"op(list_monoid_product(op, e, b), list_monoid_product(op, e, l))",
	},
		func(
			a *Argument,
			S comm_monoid.CommMonoidFact[on.S],
			l, b *Expr[List[A]],
			lIn, bIn Fact,
		) {
			e := a.TermAs[A]("e")
			folded := a.Have(
				"b's product lies in S",
				"list_monoid_product(op, e, b) ∈ S",
				By(bIn, CommMonoidFold.Read(S).At(b)))
			started := a.Have(
				"started at the product of b, the product of l is the product of b times that of l",
				"list_monoid_product(op, list_monoid_product(op, e, b), l) = "+
					"op(list_monoid_product(op, e, b), list_monoid_product(op, e, l))",
				By(folded, lIn, CommMonoidFold.Read(S).At(l)))
			a.Show(
				"the product over l before b is the product over l started at the product over b",
				By(
					started,
					ListMonoidProductDef,
					At(
						FoldAppend.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[A]()),
						a.TermAs[Op[A]]("λy:A. λz:A. op(z, y)"),
						e,
						l,
						b)))
		}),
})}

// CommMonoidFoldRepeat — in a commutative monoid, the n-fold repetition of a
// list of members of T ⊆ S has its members in T, n times the length of the
// list, and its product is the n-th power of the list's product. By induction
// on n: one more repetition puts the list in front (CommMonoidFoldAppend), and
// the two products commute.
var CommMonoidFoldRepeat = commMonoidFoldRepeatThm{family.Add(registry.ProofEntry{
	Name: "CommMonoidFoldRepeat",
	Key:  "prop_eeaefeccf5c9345c",
	Build: family.Theorem(Statement{
		Binders: "∀S:comm_monoid_on(A). ∀T:set(A). ∀l:list(A). ∀n:num.",
		Hypotheses: []string{
			"T ⊆ S",
			"∀y:A. list_member(y, l) ⇒ y ∈ T",
		},
		Conclusion: "(∀y:A. list_member(y, monoid_pow(list_append, nil, l, n)) ⇒ y ∈ T) ∧ " +
			"list_length(monoid_pow(list_append, nil, l, n)) = list_length(l) * n ∧ " +
			"list_monoid_product(op, e, monoid_pow(list_append, nil, l, n)) = " +
			"monoid_pow(op, e, list_monoid_product(op, e, l), n)",
	},
		func(
			a *Argument,
			S comm_monoid.CommMonoidFact[on.S],
			T *Expr[Set[A]],
			l *Expr[List[A]],
			tInS, lInT Fact,
		) {
			a.Induct("n")
			a.Base(
				"no repetition is the empty list, of length 0, whose product is e",
				Simp(
					Fwd(comm_monoid.MonoidPowDef),
					Fwd(ListMonoidProductDef),
					Fwd(ListFoldDef),
					Fwd(ListLengthDef),
					Fwd(ListMemberDef)),
				ByArith())
			a.Step(
				"one more repetition puts l in front of the n-fold one",
				func(b *Argument, ih Fact) {
					previous := b.Conjuncts(
						ih,
						"the members of the n-fold repetition lie in T",
						"its length is n times that of l",
						"its product is the n-th power of the product of l")
					repeated := b.TermAs[List[A]]("monoid_pow(list_append, nil, l, n)")
					inMonoid := b.Have(
						"the members of l and of the n-fold repetition lie in S",
						"(∀y:A. list_member(y, l) ⇒ y ∈ S) ∧ "+
							"(∀y:A. list_member(y, monoid_pow(list_append, nil, l, n)) ⇒ y ∈ S)",
						BySets(tInS, lInT, previous[0]))
					appended := b.Have(
						"l in front of the repetition: the product of the two products",
						"list_monoid_product(op, e, list_append(l, monoid_pow(list_append, nil, l, n))) = "+
							"op(list_monoid_product(op, e, monoid_pow(list_append, nil, l, n)), list_monoid_product(op, e, l))",
						By(inMonoid, CommMonoidFoldAppend.Read(S).At(l, repeated)))
					products := b.Have(
						"both products lie in S",
						"list_monoid_product(op, e, monoid_pow(list_append, nil, l, n)) ∈ S ∧ "+
							"list_monoid_product(op, e, l) ∈ S",
						By(inMonoid, CommMonoidFold.Read(S).At(l), CommMonoidFold.Read(S).At(repeated)))
					commuted := b.Have(
						"and op commutes them",
						"op(list_monoid_product(op, e, monoid_pow(list_append, nil, l, n)), "+
							"    list_monoid_product(op, e, l)) = "+
							"op(list_monoid_product(op, e, l), list_monoid_product(op, e, monoid_pow(list_append, nil, l, n)))",
						By(
							products,
							At(
								comm_monoid.CommOn.Read(S),
								b.TermAs[A]("list_monoid_product(op, e, monoid_pow(list_append, nil, l, n))"),
								b.TermAs[A]("list_monoid_product(op, e, l)"))))
					members := b.Have(
						"a member of l in front of the repetition lies in T",
						"∀y:A. list_member(y, list_append(l, monoid_pow(list_append, nil, l, n))) ⇒ y ∈ T",
						Derive(func(c *Argument) {
							y := c.FixAs[A]("y")
							member := c.Assume()
							c.Show(
								"it is a member of l or of the repetition",
								By(lInT, previous[0], member, MemberAppend.Inst[A]().At(y, l, repeated)))
						}))
					b.Show(
						"its members lie in T, its length is n + 1 times that of l, and its product is the n + 1-th power",
						Simp(Fwd(comm_monoid.MonoidPowDef)),
						ByArith(
							members,
							commuted,
							appended,
							products,
							previous[1],
							previous[2],
							LengthAppend.Inst[A]().At(l, repeated),
							nat_arith.MulSuc.At(b.TermAs[Nat]("list_length(l)"), b.TermAs[Nat]("n"))))
				})
		}),
})}

// GradedFoldFactorization — factorization by descent along a grade: if the
// only element of grade 0 is e, and every element of grade n + 1 is op(y, p)
// with y of grade n and p in T, then every element of grade n is the product
// in op, with unit e, of a list of n elements of T. By induction on n: at
// grade 0 the empty list, and at grade n + 1 the factor p put in front of the
// list that factors y, which the product multiplies in on the right.
var GradedFoldFactorization = gradedFoldFactorizationThm{family.Add(registry.ProofEntry{
	Name: "GradedFoldFactorization",
	Key:  "prop_f2711a69e815d86f",
	Build: family.Theorem(Statement{
		Binders: "∀G:(num → A → bool). ∀T:set(A). ∀op:(A → A → A). ∀e:A. ∀n:num. ∀x:A.",
		Hypotheses: []string{
			"∀z:A. G(0, z) ⇒ z = e",
			"∀j:num. ∀z:A. G(suc(j), z) ⇒ ∃p y:A. p ∈ T ∧ G(j, y) ∧ z = op(y, p)",
			"G(n, x)",
		},
		Conclusion: "∃l:list(A). " +
			"    list_length(l) = n ∧ (∀p:A. list_member(p, l) ⇒ p ∈ T) ∧ list_monoid_product(op, e, l) = x",
	},
		func(
			a *Argument,
			G *Arrow2[Nat, A, Bool],
			T *Expr[Set[A]],
			op *Arrow2[A, A, A],
			e *Expr[A],
			bottom, descent Fact,
		) {
			a.Induct("n")
			a.Base(
				"an element of grade 0 is e, the product of the empty list",
				func(b *Argument) {
					b.FixAs[A]("x")
					graded := b.Assume()
					b.Take(b.TermAs[List[A]]("nil"))
					b.Show(
						"the empty list has length 0 and no members, and its product is e",
						Simp(Fwd(ListLengthDef), Fwd(ListMemberDef), Fwd(ListMonoidProductDef), Fwd(ListFoldDef)),
						By(bottom, graded))
				})
			a.Step(
				"an element of grade n + 1 is an element y of grade n times p in T, and y factors",
				func(b *Argument, ih Fact) {
					b.FixAs[A]("x")
					graded := b.Assume()
					_, _, split := b.Obtain2(
						"split off a factor p in T, leaving y of grade n",
						"∃p y:A. p ∈ T ∧ G(n, y) ∧ x = op(y, p)",
						By(descent, graded))
					_, tail := b.Obtain(
						"factor y as a list of n elements of T",
						"∃l:list(A). "+
							"    list_length(l) = n ∧ (∀s:A. list_member(s, l) ⇒ s ∈ T) ∧ list_monoid_product(op, e, l) = y",
						By(ih, split))
					b.Take(b.TermAs[List[A]]("cons(p, l)"))
					b.Show(
						"p in front of that list has length n + 1, members in T, and product op(y, p) = x",
						Simp(Fwd(ListLengthDef), Fwd(ListMemberDef), Fwd(ListMonoidProductDef), Fwd(ListFoldDef)),
						By(Normalized, split, tail, ListMonoidProductDef))
				})
		}),
})}

// ListSumClauses — what a consumer of list_sum computes with. The
// definition states it as a fold, which is what makes it the list-side
// twin of Σ over a set; a reader summing a list wants its recursion
// instead. The two are one unfolding apart and no induction is
// involved: the fold already has a clause at nil and a clause at cons,
// and list_sum is that fold at a single operation and a single
// starting element.
var ListSumClauses = listSumClausesThm{family.Add(registry.ProofEntry{
	Name: "ListSumClauses",
	Key:  "prop_835e0b71cd0f767e",
	Build: family.Theorem("list_sum(nil) = 0 ∧ "+
		"∀h:num. ∀t:list(num). list_sum(cons(h, t)) = h + list_sum(t)",
		func(a *Argument) {
			// A sum of a list of naturals folds naturals into a
			// natural, so the fold is read at that one instance.
			foldOfNaturals := ListFoldDef.Inst(TypeBinder.BindA[Nat](), TypeBinder.BindB[Nat]())
			a.Show(
				"each clause is list_fold's own, at addition and started from 0",
				Simp(Fwd(ListSumDef), Fwd(foldOfNaturals)),
				TrivialNormalized())
		}),
})}

// ListSumAppend — a sum over a concatenation splits into the two sums.
// It is the law the listing correspondence reads when it sums over a
// set built from two lists.
//
// By induction on l with m fixed. list_append and list_sum both recurse on
// the first list, so each side peels one constructor at a time, and an
// addition law absorbs what the peeling leaves: the left zero clause at
// nil, associativity at a head in front, where the head has to move
// across the bracket the hypothesis introduces.
var ListSumAppend = listSumAppendThm{family.Add(registry.ProofEntry{
	Name: "ListSumAppend",
	Key:  "prop_18975a49d7d83077",
	Build: family.Theorem("∀l m:list(num). list_sum(list_append(l, m)) = list_sum(l) + list_sum(m)",
		func(a *Argument, l, m *Expr[List[Nat]]) {
			// Only lists of naturals are summed, so concatenation is
			// read at that one instance.
			concatenationOfNaturals := ListAppendDef.Inst[Nat]()

			a.Induct(l)
			a.Base(
				"l = nil: the concatenation is m and the empty list sums "+
					"to 0, which the left zero clause of addition absorbs",
				Simp(Fwd(concatenationOfNaturals), Fwd(ListSumClauses), Fwd(nat_arith.AddLeftZeroClause)),
				Refl())
			a.Step(
				"l = cons(h, t): the head is pulled out of both sums, "+
					"and associativity of addition regroups it with the tail's",
				func(b *Argument, ih Fact) {
					b.Show(
						"the hypothesis replaces list_sum(list_append(t, m)) by "+
							"list_sum(t) + list_sum(m), and only the bracketing then differs",
						Simp(Fwd(concatenationOfNaturals), Fwd(ListSumClauses)),
						ih.Rw(),
						Simp(Fwd(nat_arith.AddAssoc)),
						Refl())
				})
		}),
})}

// ListSumReverse — reversing a list does not change its sum. What makes
// it cheap is that addition commutes: that law is the entire content.
//
// By induction on l. At nil reversal leaves the empty list empty and
// both sides read list_sum(nil). At a cons the head travels to the far
// end, so the reversal is the reversed tail with a one-element list
// behind it; ListSumAppend splits that sum into the two summands, the
// hypothesis folds the first back to the tail's own sum, and the
// singleton contributes its head alone, the right-hand zero clause of
// addition absorbing the empty tail. The head then sits behind the
// tail's sum where the other side has it in front, and commutativity
// of addition is what turns the one into the other.
var ListSumReverse = listSumReverseThm{family.Add(registry.ProofEntry{
	Name: "ListSumReverse",
	Key:  "prop_2f210e4cff2c59db",
	Build: family.Theorem("∀l:list(num). list_sum(list_reverse(l)) = list_sum(l)",
		func(a *Argument, l *Expr[List[Nat]]) {
			// Only lists of naturals are summed, so reversal is read at
			// that one instance.
			reversalOfNaturals := ListReverseDef.Inst[Nat]()

			a.Induct(l)
			a.Base(
				"l = nil: reversal leaves the empty list empty, and both sides read list_sum(nil)",
				Simp(Fwd(reversalOfNaturals)),
				Refl())
			a.Step(
				"l = cons(h, t): the head goes behind the reversed tail, "+
					"and commutativity of addition brings it back in front",
				func(b *Argument, ih Fact) {
					b.Show(
						"the hypothesis folds the reversed tail's sum back, and "+
							"the sides then differ only in the order of the summands",
						Simp(Fwd(reversalOfNaturals), Fwd(ListSumAppend), Fwd(ListSumClauses), Fwd(nat_arith.AddZero)),
						ih.Rw(),
						Simp(Fwd(nat_arith.AddSym)),
						Refl())
				})
		}),
})}

// ListProductClauses — the recursion list_product computes with, read off
// the fold exactly as ListSumClauses reads list_sum's: one unfolding, the
// fold's own clause at nil and at cons, at multiplication and started
// from 1.
var ListProductClauses = listProductClausesThm{family.Add(registry.ProofEntry{
	Name: "ListProductClauses",
	Key:  "prop_bbdd41fafe036a1d",
	Build: family.Theorem("list_product(nil) = 1 ∧ "+
		"∀h:num. ∀t:list(num). list_product(cons(h, t)) = h * list_product(t)",
		func(a *Argument) {
			foldOfNaturals := ListFoldDef.Inst(TypeBinder.BindA[Nat](), TypeBinder.BindB[Nat]())
			a.Show(
				"each clause is list_fold's own, at multiplication and started from 1",
				Simp(Fwd(ListProductDef), Fwd(foldOfNaturals)),
				TrivialNormalized())
		}),
})}

// CommMonoidFoldConsRepeatAppend — in a commutative monoid, x in front of the
// n-fold repetition of b followed by l, all of whose members lie in T ⊆ S, has
// its members in T, is one longer than l and n copies of b, and its product is
// x times the product of l times the n-th power of the product of b. The
// repetition's product is the power (CommMonoidFoldRepeat), the repetition
// before l has the product of the two products (CommMonoidFoldAppend), and x
// in front is one more factor, commuted to the front.
var CommMonoidFoldConsRepeatAppend = commMonoidFoldConsRepeatAppendThm{family.Add(registry.ProofEntry{
	Name: "CommMonoidFoldConsRepeatAppend",
	Key:  "prop_2e9971a7801c06c9",
	Build: family.Theorem(Statement{
		Binders: "∀S:comm_monoid_on(A). ∀T:set(A). ∀x:A. ∀l b:list(A). ∀n:num.",
		Hypotheses: []string{
			"T ⊆ S",
			"x ∈ T",
			"∀y:A. list_member(y, l) ⇒ y ∈ T",
			"∀y:A. list_member(y, b) ⇒ y ∈ T",
		},
		Conclusion: "(∀y:A. " +
			"    list_member(y, cons(x, list_append(monoid_pow(list_append, nil, b, n), l))) ⇒ y ∈ T) ∧ " +
			"list_length(cons(x, list_append(monoid_pow(list_append, nil, b, n), l))) = " +
			"suc(list_length(l) + list_length(b) * n) ∧ " +
			"list_monoid_product(op, e, cons(x, list_append(monoid_pow(list_append, nil, b, n), l))) = " +
			"op(x, op(list_monoid_product(op, e, l), monoid_pow(op, e, list_monoid_product(op, e, b), n)))",
	},
		func(
			a *Argument,
			S comm_monoid.CommMonoidFact[on.S],
			T *Expr[Set[A]],
			x *Expr[A],
			l, b *Expr[List[A]],
			n *Expr[Nat],
			given Fact,
		) {
			h := a.Conjuncts(
				given,
				"T lies in S",
				"x lies in T",
				"the members of l lie in T",
				"the members of b lie in T")
			tInS, xInT, lInT, bInT := h[0], h[1], h[2], h[3]
			repeated := a.TermAs[List[A]]("monoid_pow(list_append, nil, b, n)")
			word := a.TermAs[List[A]]("list_append(monoid_pow(list_append, nil, b, n), l)")
			repetition := a.Have(
				"the n-fold repetition of b has its members in T, n "+
					"times the length of b, and its product is the n-th power",
				"(∀y:A. list_member(y, monoid_pow(list_append, nil, b, n)) ⇒ y ∈ T) ∧ "+
					"list_length(monoid_pow(list_append, nil, b, n)) = list_length(b) * n ∧ "+
					"list_monoid_product(op, e, monoid_pow(list_append, nil, b, n)) = "+
					"monoid_pow(op, e, list_monoid_product(op, e, b), n)",
				By(tInS, bInT, CommMonoidFoldRepeat.Read(S).At(T, b, n)))
			power := a.Conjuncts(
				repetition,
				"the members of the repetition lie in T",
				"its length is n times that of b",
				"its product is the n-th power of the product of b")[2]
			members := a.Have(
				"the members of the repetition before l lie in T",
				"∀y:A. list_member(y, list_append(monoid_pow(list_append, nil, b, n), l)) ⇒ y ∈ T",
				Derive(func(c *Argument) {
					y := c.FixAs[A]("y")
					member := c.Assume()
					c.Show(
						"it is a member of the repetition or of l",
						By(repetition, lInT, member, At(MemberAppend.Inst[A](), y, repeated, l)))
				}))
			inMonoid := a.Have(
				"the members of the repetition, of l and of the repetition before l, and x, lie in S",
				"(∀y:A. list_member(y, monoid_pow(list_append, nil, b, n)) ⇒ y ∈ S) ∧ "+
					"(∀y:A. list_member(y, l) ⇒ y ∈ S) ∧ "+
					"(∀y:A. list_member(y, list_append(monoid_pow(list_append, nil, b, n), l)) ⇒ y ∈ S) ∧ "+
					"x ∈ S",
				BySets(repetition, members, tInS, xInT, lInT))
			appended := a.Have(
				"the repetition before l has the product of the two products",
				"list_monoid_product(op, e, list_append(monoid_pow(list_append, nil, b, n), l)) = "+
					"op(list_monoid_product(op, e, l), list_monoid_product(op, e, monoid_pow(list_append, nil, b, n)))",
				By(inMonoid, CommMonoidFoldAppend.Read(S).At(repeated, l)))
			product := a.Have(
				"the product of the repetition before l lies in S",
				"list_monoid_product(op, e, list_append(monoid_pow(list_append, nil, b, n), l)) ∈ S",
				By(inMonoid, CommMonoidFold.Read(S).At(word)))
			commuted := a.Have(
				"op commutes that product with x",
				"op(list_monoid_product(op, e, list_append(monoid_pow(list_append, nil, b, n), l)), x) = "+
					"op(x, list_monoid_product(op, e, list_append(monoid_pow(list_append, nil, b, n), l)))",
				By(
					product,
					inMonoid,
					At(
						comm_monoid.CommOn.Read(S),
						a.TermAs[A]("list_monoid_product(op, e, list_append(monoid_pow(list_append, nil, b, n), l))"),
						x)))
			front := a.Have(
				"x in front is one more factor, on the right",
				"list_monoid_product(op, e, cons(x, list_append(monoid_pow(list_append, nil, b, n), l))) = "+
					"op(list_monoid_product(op, e, list_append(monoid_pow(list_append, nil, b, n), l)), x)",
				Simp(Fwd(ListMonoidProductDef), Fwd(ListFoldDef)),
				TrivialNormalized())
			whole := a.Have(
				"so its product is x times the product of l times the n-th power of the product of b",
				"list_monoid_product(op, e, cons(x, list_append(monoid_pow(list_append, nil, b, n), l))) = "+
					"op(x, op(list_monoid_product(op, e, l), monoid_pow(op, e, list_monoid_product(op, e, b), n)))",
				By(front, commuted, appended, power))
			a.Show(
				"x in front: its members lie in T, it is one longer, and its product is the product above",
				Simp(Fwd(ListMemberDef), Fwd(ListLengthDef)),
				ByArith(members, xInT, whole, repetition, LengthAppend.Inst[A]().At(repeated, l)))
		}),
})}
