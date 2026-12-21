package int_ring

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// FiniteLeastValue — an integer function on a finite set with a point j
// takes a least value there. By induction on the finite set: a new point x
// is least when it lies below every point of the rest, and otherwise some
// point of the rest lies below it, so the rest has a least point, which
// stays least.
var FiniteLeastValue = finiteLeastValueThm{family.Add(registry.ProofEntry{
	Name: "FiniteLeastValue",
	Key:  "prop_38fac98845930448",
	Build: family.Theorem(Statement{
		Binders:    "∀u:(B → int). ∀T:set(B). ∀j:B.",
		Hypotheses: []string{"finite(T)", "j ∈ T"},
		Conclusion: "∃m:B. m ∈ T ∧ (∀i:B. i ∈ T ⇒ u(m) ≤ u(i))",
	}, func(a *Argument, u *Arrow[B, Int], T *Expr[Set[B]], j *Expr[B], finite, member Fact) {
		inducted := a.Have(
			"every finite set is empty or has a point of least value",
			"T = ∅ ∨ (∃m:B. m ∈ T ∧ (∀i:B. i ∈ T ⇒ u(m) ≤ u(i)))",
			ByInduction(finite_set.FiniteInductFresh, finite,
				Case(
					"the empty set is empty",
					Basic()),
				Case(
					"a new point is least, or the least point of the rest stays least",
					Derive(func(b *Argument) {
						x := b.FixAs[B]("x")
						b.FixAs[Set[B]]("s")
						carried := b.Conjuncts(
							b.Assume(),
							"s is empty or has a least point",
							"x is new to s",
							"s is finite")
						b.Do(Right())
						b.Cases(b.TermAs[Bool]("∀i:B. i ∈ s ⇒ u(x) ≤ u(i)"))
						b.When(
							"x lies below every point of s, so it is least",
							func(c *Argument, below Fact) {
								c.Take(x)
								c.Show(
									"x is a point of insert(x, s), below itself and all of s",
									Simp(Fwd(set_basic.ForallInInsert), Fwd(set_basic.InInsert)),
									By(below, LessEqRefl))
							})
						b.Otherwise(
							"some point of s lies below x, so s has a least point, which stays least",
							func(c *Argument, notBelow Fact) {
								i, witness := c.ObtainAs[B](
									"some point of s lies strictly below x",
									"∃i:B. i ∈ s ∧ u(i) < u(x)",
									By(notBelow, NotLessEq))
								m, least := c.ObtainAs[B](
									"that point makes s nonempty, so s has a least point",
									"∃m:B. m ∈ s ∧ (∀i:B. i ∈ s ⇒ u(m) ≤ u(i))",
									BySets(carried[0], witness))
								parts := c.Conjuncts(
									least,
									"m lies in s",
									"m is least in s")
								c.Take(m)
								c.Show(
									"m lies in insert(x, s), below x through the point of s below x",
									Simp(Fwd(set_basic.ForallInInsert), Fwd(set_basic.InInsert)),
									By(parts[1].At(i), parts[1], parts[0], witness, LessEqOfLessThan, LessEqTrans))
							})
					}))))
		a.Show(
			"T has the point j, so it is not empty",
			BySets(inducted, member))
	}),
})}

// FiniteLeastValueWhere — an integer function takes a least value among the points of a finite
// set at which a property holds, when it holds at one of them: those points form a finite set
// with the point j, on which FiniteLeastValue gives a least point.
var FiniteLeastValueWhere = finiteLeastValueWhereThm{family.Add(registry.ProofEntry{
	Name: "FiniteLeastValueWhere",
	Key:  "prop_90c36cd6cb84faf3",
	Build: family.Theorem(Statement{
		Binders:    "∀u:(B → int). ∀T:set(B). ∀Q:(B → bool). ∀j:B.",
		Hypotheses: []string{"finite(T)", "j ∈ T", "Q(j)"},
		Conclusion: "∃m:B. m ∈ T ∧ Q(m) ∧ (∀i:B. i ∈ T ∧ Q(i) ⇒ u(m) ≤ u(i))",
	}, func(
		a *Argument,
		u *Arrow[B, Int],
		T *Expr[Set[B]],
		Q *Arrow[B, Bool],
		j *Expr[B],
		finite, member, holds Fact,
	) {
		where := a.TermAs[Set[B]]("{x:B | x ∈ T ∧ Q(x)}")
		m, least := a.ObtainAs[B](
			"the points of T at which Q holds are finitely many, j among them, so u is least at one of them",
			"∃m:B. m ∈ {x:B | x ∈ T ∧ Q(x)} ∧ (∀i:B. i ∈ {x:B | x ∈ T ∧ Q(x)} ⇒ u(m) ≤ u(i))",
			By(
				finite,
				a.Have(
					"they lie in T",
					"{x:B | x ∈ T ∧ Q(x)} ⊆ T",
					BySets()),
				a.Have(
					"j is one of them",
					"j ∈ {x:B | x ∈ T ∧ Q(x)}",
					BySets(member, holds)),
				finite_set.FiniteSubset.At(where, T),
				FiniteLeastValue.At(u, where, j)))
		a.Take(m)
		a.Show(
			"m is a point of T at which Q holds, and u is least there",
			BySets(least))
	}),
})}
