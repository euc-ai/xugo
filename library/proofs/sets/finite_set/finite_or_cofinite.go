package finite_set

import (
	. "github.com/euc-ai/xugo/library/authoring"
	sb "github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// FiniteOrCofiniteNot — a predicate finite or cofinite in T stays so when it
// is negated: the points of T where it holds and those where it fails
// exchange places.
var FiniteOrCofiniteNot = finiteOrCofiniteNotThm{family.Add(registry.ProofEntry{
	Name: "FiniteOrCofiniteNot",
	Key:  "prop_3f6d6065c05873a8",
	Build: family.Theorem(Statement{
		Binders:    "∀T:set(A). ∀p:(A → bool).",
		Hypotheses: []string{"finite_or_cofinite_in(T, p)"},
		Conclusion: "finite_or_cofinite_in(T, λx:A. ¬p(x))",
	}, func(a *Argument, T *Expr[Set[A]], p *Arrow[A, Bool], either Fact) {
		a.Show(
			"the two slices of T exchange places",
			By(
				either,
				FiniteOrCofiniteInDef.At(T, p),
				FiniteOrCofiniteInDef.At(T, a.TermAs[Fun[A, Bool]]("λx:A. ¬p(x)"))))
	}),
})}

// FiniteOrCofiniteCongruence — two predicates that agree on T are finite or
// cofinite in T together: they cut T into the same two slices.
var FiniteOrCofiniteCongruence = finiteOrCofiniteCongruenceThm{family.Add(registry.ProofEntry{
	Name: "FiniteOrCofiniteCongruence",
	Key:  "prop_75790afca57a6d12",
	Build: family.Theorem(Statement{
		Binders:    "∀T:set(A). ∀p q:(A → bool).",
		Hypotheses: []string{"∀x:A. x ∈ T ⇒ (p(x) ⇔ q(x))"},
		Conclusion: "finite_or_cofinite_in(T, p) ⇔ finite_or_cofinite_in(T, q)",
	}, Opening(Unfold(FiniteOrCofiniteInDef), func(
		a *Argument,
		T *Expr[Set[A]],
		p, q *Arrow[A, Bool],
		agree Fact,
	) {
		slices := a.Have(
			"p and q cut T into the same two slices",
			"{x:A | x ∈ T ∧ p(x)} = {x:A | x ∈ T ∧ q(x)} ∧ {x:A | x ∈ T ∧ ¬p(x)} = {x:A | x ∈ T ∧ ¬q(x)}",
			Simp(Fwd(sb.Extension)),
			By(agree))
		a.Show(
			"the same two slices are finite",
			By(slices))
	})),
})}

// FiniteOrCofiniteComplement — a predicate is finite or cofinite in T exactly
// when the points of T where it holds are finitely many or leave finitely
// many points of T out: the points of T where it fails are the rest of T.
var FiniteOrCofiniteComplement = finiteOrCofiniteComplementThm{family.Add(registry.ProofEntry{
	Name: "FiniteOrCofiniteComplement",
	Key:  "prop_5fe54ccd58e0441f",
	Build: family.Theorem(Statement{
		Binders: "∀T:set(A). ∀p:(A → bool).",
		Conclusion: "finite_or_cofinite_in(T, p) ⇔ " +
			"finite({x:A | x ∈ T ∧ p(x)}) ∨ finite(T ∖ {x:A | x ∈ T ∧ p(x)})",
	}, func(a *Argument, T *Expr[Set[A]], p *Arrow[A, Bool]) {
		complement := a.Have(
			"the points of T where p fails are the rest of T",
			"T ∖ {x:A | x ∈ T ∧ p(x)} = {x:A | x ∈ T ∧ ¬p(x)}",
			BySets())
		a.Show(
			"so the definition reads",
			complement.Rw(),
			By(FiniteOrCofiniteInDef.At(T, p)))
	}),
})}

// FiniteOrCofiniteAnd — the conjunction of two predicates finite or cofinite
// in T is finite or cofinite in T: it holds only where both conjuncts hold,
// so a conjunct holding finitely often bounds it, and it fails only where
// one of them fails, a union of two finite sets when both are cofinite.
var FiniteOrCofiniteAnd = finiteOrCofiniteAndThm{family.Add(registry.ProofEntry{
	Name: "FiniteOrCofiniteAnd",
	Key:  "prop_ac9aca3d9dfd9671",
	Build: family.Theorem(Statement{
		Binders:    "∀T:set(A). ∀p q:(A → bool).",
		Hypotheses: []string{"finite_or_cofinite_in(T, p)", "finite_or_cofinite_in(T, q)"},
		Conclusion: "finite_or_cofinite_in(T, λx:A. p(x) ∧ q(x))",
	}, func(a *Argument, T *Expr[Set[A]], p, q *Arrow[A, Bool], forP, forQ Fact) {
		both := a.TermAs[Set[A]]("{x:A | x ∈ T ∧ p(x) ∧ q(x)}")
		fails := a.TermAs[Set[A]]("{x:A | x ∈ T ∧ ¬(p(x) ∧ q(x))}")
		yesP := a.TermAs[Set[A]]("{x:A | x ∈ T ∧ p(x)}")
		yesQ := a.TermAs[Set[A]]("{x:A | x ∈ T ∧ q(x)}")
		noP := a.TermAs[Set[A]]("{x:A | x ∈ T ∧ ¬p(x)}")
		noQ := a.TermAs[Set[A]]("{x:A | x ∈ T ∧ ¬q(x)}")
		inside := a.Have(
			"the conjunction holds only where both conjuncts hold, and fails only where one of them fails",
			"{x:A | x ∈ T ∧ p(x) ∧ q(x)} ⊆ {x:A | x ∈ T ∧ p(x)} ∧ "+
				"{x:A | x ∈ T ∧ p(x) ∧ q(x)} ⊆ {x:A | x ∈ T ∧ q(x)} ∧ "+
				"{x:A | x ∈ T ∧ ¬(p(x) ∧ q(x))} ⊆ {x:A | x ∈ T ∧ ¬p(x)} ∪ {x:A | x ∈ T ∧ ¬q(x)}",
			BySets())
		a.Show(
			"a conjunct holding finitely often bounds the conjunction, "+
				"and two finite complements bound where it fails",
			By(
				forP,
				forQ,
				inside,
				FiniteOrCofiniteInDef.At(T, p),
				FiniteOrCofiniteInDef.At(T, q),
				FiniteOrCofiniteInDef.At(T, a.TermAs[Fun[A, Bool]]("λx:A. p(x) ∧ q(x)")),
				FiniteSubset.At(both, yesP),
				FiniteSubset.At(both, yesQ),
				FiniteSubset.At(fails, a.TermAs[Set[A]]("{x:A | x ∈ T ∧ ¬p(x)} ∪ {x:A | x ∈ T ∧ ¬q(x)}")),
				FiniteUnionImp.At(noP, noQ)))
	}),
})}

// FiniteConjunctionClosed — a class of predicates that holds the true
// predicate and is closed under conjunction holds the conjunction of any
// finitely many of its members: adjoin the indices one at a time.
var FiniteConjunctionClosed = finiteConjunctionClosedThm{family.Add(registry.ProofEntry{
	Name: "FiniteConjunctionClosed",
	Key:  "prop_82489aa889ed2d0a",
	Build: family.Theorem(Statement{
		Binders: "∀P:((C → bool) → bool). ∀I:set(B). ∀D:(B → C → bool).",
		Hypotheses: []string{
			"P(λx:C. ⊤)",
			"∀f g:(C → bool). P(f) ∧ P(g) ⇒ P(λx:C. f(x) ∧ g(x))",
			"finite(I)",
			"∀i:B. i ∈ I ⇒ P(D(i))",
		},
		Conclusion: "P(λx:C. ∀i:B. i ∈ I ⇒ D(i, x))",
	}, func(
		a *Argument,
		P *Expr[Set[Set[C]]],
		I *Expr[Set[B]],
		D *Arrow2[B, C, Bool],
		top, conj, finite, members Fact,
	) {
		a.Show(
			"adjoin the indices one at a time",
			ByInduction(FiniteInductFreshOn, finite, members,
				Case(
					"over no index the conjunction is the true predicate",
					Derive(func(b *Argument) {
						empty := b.Have(
							"the conjunction over no index holds everywhere",
							"(λx:C. ∀i:B. i ∈ ∅ ⇒ D(i, x)) = (λx:C. ⊤)",
							BySets())
						b.Show(
							"the true predicate lies in the class",
							By(top, empty))
					})),
				Case(
					"a fresh index conjoins one more member",
					Derive(func(b *Argument) {
						b.FixAs[B]("i")
						b.FixAs[Set[B]]("J")
						step := b.Assume()
						split := b.Have(
							"over the larger index set the conjunction takes the new member beside the old conjunction",
							"(λx:C. ∀j:B. j ∈ insert(i, J) ⇒ D(j, x)) = (λx:C. D(i, x) ∧ (∀j:B. j ∈ J ⇒ D(j, x)))",
							BySets())
						b.Show(
							"the two conjuncts lie in the class",
							By(step, split, conj.At(b.TermAs[Set[C]]("D(i)"), b.TermAs[Set[C]]("λx:C. ∀j:B. j ∈ J ⇒ D(j, x)"))))
					}))))
	}),
})}

// FiniteOrCofiniteUnion — a union over finitely many cases, each finite
// or cofinite inside a fixed domain, is finite or cofinite in that domain.
var FiniteOrCofiniteUnion = finiteOrCofiniteUnionThm{family.Add(registry.ProofEntry{
	Name: "FiniteOrCofiniteUnion",
	Key:  "prop_14888a167097e952",
	Build: family.Theorem(Statement{
		Abbrev: Abbrev{
			{Name: "sliceAt", Text: "λi:B. {x:A | x ∈ S ∧ D(i,x)}"},
			{Name: "missingAt", Text: "λi:B. {x:A | x ∈ S ∧ ¬D(i,x)}"},
			{Name: "covered", Text: "{x:A | x ∈ S ∧ (∃i:B. i ∈ I ∧ D(i,x))}"},
			{Name: "missing", Text: "{x:A | x ∈ S ∧ ¬(∃i:B. i ∈ I ∧ D(i,x))}"},
		},
		Binders:    "∀S:set(A). ∀I:set(B). ∀D:(B → A → bool).",
		Hypotheses: []string{"finite(I)", "∀i:B. i ∈ I ⇒ finite_or_cofinite_in(S, D(i))"},
		Conclusion: "finite_or_cofinite_in(S, λx:A. ∃i:B. i ∈ I ∧ D(i, x))",
	}, Opening(Unfold(FiniteOrCofiniteInDef), func(
		a *Argument,
		S *Expr[Set[A]],
		I *Expr[Set[B]],
		D *Arrow[B, Fun[A, Bool]],
		indices, cases Fact,
	) {
		a.Cases(a.TermAs[Bool]("∃i:B. i ∈ I ∧ finite(«missingAt»(i))"))
		a.When(
			"one case covers all but finitely many points",
			func(b *Argument, some Fact) {
				i, finite := b.UnpackAs[B](some, "i")
				subset := b.Have(
					"a point missed by the union is missed by this case",
					"«missing» ⊆ «missingAt»(i)",
					BySets(finite))
				b.Show(
					"the union misses a subset of a finite set",
					By(
						Normalized,
						finite,
						subset,
						FiniteSubset.At(b.TermAs[Set[A]]("«missing»"), b.TermAs[Set[A]]("«missingAt»(i)"))))
				_ = i
			})
		a.Otherwise(
			"every case then covers a finite set",
			func(b *Argument, none Fact) {
				each := b.Have(
					"only the finite alternative is available in each case",
					"∀i:B. i ∈ I ⇒ finite(«sliceAt»(i))",
					Derive(func(d *Argument) {
						i := d.FixAs[B]("i")
						member := d.Assume()
						ex := d.Have(
							"a finite complement at this index would supply a cofinite case",
							"finite(«missingAt»(i)) ⇒ ∃j:B. j ∈ I ∧ finite(«missingAt»(j))",
							Derive(func(e *Argument) {
								small := e.Assume()
								e.Take(i)
								e.Show(
									"take the selected index itself",
									By(small, member))
							}))
						d.Show(
							"discard its cofinite alternative",
							By(member, cases.At(i), none, ex))
					}))
				coll := b.TermAs[Set[Set[A]]]("image(«sliceAt»,I)")
				rows := b.TermAs[Fun[B, Set[A]]]("«sliceAt»")
				fam := b.Have(
					"there are finitely many sets in the union",
					"finite(image(«sliceAt»,I))",
					By(indices, FiniteImage.At(rows, I)))
				members := b.Have(
					"all those sets are finite",
					"∀Z:set(A). Z ∈ image(«sliceAt»,I) ⇒ finite(Z)",
					Derive(func(d *Argument) {
						Z := d.FixAs[Set[A]]("Z")
						mem := d.Assume()
						i, repr := d.ObtainAs[B](
							"take an index for the set",
							"∃i:B. Z=«sliceAt»(i) ∧ i ∈ I",
							By(mem, sb.InImage.At(rows, I, Z)),
							Named("i"))
						d.Show(
							"the set at this index is finite",
							By(repr, each.At(i)))
					}))
				eq := b.Have(
					"their union is exactly the covered locus",
					"⋃image(«sliceAt»,I)=«covered»",
					Simp(Fwd(sb.Extension)),
					BySets(sb.BigUnionDef.At(coll)))
				b.Show(
					"take a finite union of finite sets",
					By(eq, fam, members, FiniteFiniteUnions.At(coll)))
			})
	})),
})}

// DichotomyOnCofiniteSubset — a predicate finite or cofinite on a subset
// retains that dichotomy when finitely many points are added to the domain.
var DichotomyOnCofiniteSubset = dichotomyOnCofiniteSubsetThm{family.Add(registry.ProofEntry{
	Name: "DichotomyOnCofiniteSubset",
	Key:  "prop_d73453438ff0ba66",
	Build: family.Theorem(Statement{
		Binders:    "∀S T:set(A). ∀p:(A → bool).",
		Hypotheses: []string{"finite(S ∖ T)", "finite_or_cofinite_in(T, p)"},
		Conclusion: "finite_or_cofinite_in(S, p)",
	}, Opening(Unfold(FiniteOrCofiniteInDef), func(
		a *Argument,
		S, T *Expr[Set[A]],
		p *Arrow[A, Bool],
		finite, choice Fact,
	) {
		transfer := a.Have(
			"a finite slice gains only finitely many points",
			"∀q:(A → bool). finite({x:A | x ∈ T ∧ q(x)}) ⇒ finite({x:A | x ∈ S ∧ q(x)})",
			Derive(func(b *Argument) {
				b.FixAs[Fun[A, Bool]]("q")
				small := b.Assume()
				source := b.TermAs[Set[A]]("{x:A | x ∈ T ∧ q(x)}")
				extra := b.TermAs[Set[A]]("S ∖ T")
				cover := b.TermAs[Set[A]]("{x:A | x ∈ T ∧ q(x)} ∪ (S ∖ T)")
				dest := b.TermAs[Set[A]]("{x:A | x ∈ S ∧ q(x)}")
				union := b.Have(
					"the finite slice together with the added points is finite",
					"finite({x:A | x ∈ T ∧ q(x)} ∪ (S ∖ T))",
					By(small, finite, FiniteUnionImp.At(source, extra)))
				inc := b.Have(
					"these two sets cover the slice in S",
					"{x:A | x ∈ S ∧ q(x)} ⊆ {x:A | x ∈ T ∧ q(x)} ∪ (S ∖ T)",
					BySets())
				b.Show(
					"the slice is contained in the finite union",
					By(inc, union, FiniteSubset.At(dest, cover)))
			}))
		a.Show(
			"apply the finite-slice assertion to the predicate and its complement",
			By(choice, transfer.At(p), transfer.At(a.TermAs[Fun[A, Bool]]("λx:A. ¬p(x)"))))
	})),
})}

// CofiniteCoverFiniteSubcover — a cover of P by sets each missing only
// finitely many points of P has a finite subcover: choose for each point of P
// an index whose set holds it; past one point q, the set of q's index misses
// finitely many points, and their own indices cover them. An empty P is
// covered by no index.
var CofiniteCoverFiniteSubcover = cofiniteCoverFiniteSubcoverThm{family.Add(registry.ProofEntry{
	Name: "CofiniteCoverFiniteSubcover",
	Key:  "prop_da13a203be70c806",
	Build: family.Theorem(Statement{
		Binders: "∀P:set(B). ∀K:set(A). ∀V:(A → set(B)).",
		Hypotheses: []string{
			"∀p:B. p ∈ P ⇒ ∃a:A. a ∈ K ∧ p ∈ V(a)",
			"∀a:A. a ∈ K ⇒ finite(P ∖ V(a))",
		},
		Conclusion: "∃C:set(A). finite(C) ∧ C ⊆ K ∧ (∀p:B. p ∈ P ⇒ ∃a:A. a ∈ C ∧ p ∈ V(a))",
	}, func(a *Argument, P *Expr[Set[B]], K *Expr[Set[A]], V *Arrow[A, Set[B]], cover, cofinite Fact) {
		g, choice := a.ObtainAs[Fun[B, A]](
			"choose for each point of P an index whose set holds it",
			"∃g:(B → A). ∀p:B. p ∈ P ⇒ g(p) ∈ K ∧ p ∈ V(g(p))",
			By(cover),
			Named("g"))
		a.Cases(a.TermAs[Bool]("∃q:B. q ∈ P"))
		a.When(
			"past a point q of P, take the index of q and those of the points its set misses",
			func(b *Argument, nonempty Fact) {
				q, inP := b.UnpackAs[B](nonempty, "q")
				missed := b.TermAs[Set[B]]("P ∖ V(g(q))")
				points := b.TermAs[Set[B]]("insert(q, P ∖ V(g(q)))")
				b.Take(b.TermAs[Set[A]]("image(g, insert(q, P ∖ V(g(q))))"))
				b.Do(SplitConjAll(
					Case(
						"the set of q's index misses finitely many points, so there are finitely many indices",
						By(
							choice.At(q),
							inP,
							cofinite.At(b.TermAs[A]("g(q)")),
							FiniteImage.At(g, points),
							FiniteInsert.At(q, missed))),
					Case(
						"every chosen index lies in K",
						BySets(choice, inP)),
					Case(
						"a point in the set of q's index is covered by it, any other by its own index",
						BySets(choice, inP))))
			})
		a.Otherwise(
			"with no point in P, the empty family covers it",
			func(b *Argument, empty Fact) {
				b.Take(b.TermAs[Set[A]]("∅"))
				b.Do(SplitConj(
					Case(
						"the empty family is finite and lies in K",
						BySets(FiniteRules)),
					Case(
						"and covers P, which has no point",
						BySets(empty))))
			})
	}),
})}
