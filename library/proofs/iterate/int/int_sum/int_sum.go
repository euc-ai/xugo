// Integer sums inherit from the fold mechanism their recursion, their agreement
// with the module chapter's fold, and the cast of a natural-number sum.

package int_sum

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_embed"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_ring"
	"github.com/euc-ai/xugo/library/proofs/iterate/monoidal"
	"github.com/euc-ai/xugo/library/proofs/iterate/nat/nat_sum"
	"github.com/euc-ai/xugo/library/registry"
)

// IntSumClauses — the recursion at ℤ's addition.
var IntSumClauses = intSumClausesThm{family.Add(registry.ProofEntry{
	Name: "IntSumClauses",
	Key:  "prop_ad74b3b551176fad",
	Build: family.Theorem(
		"(∀f:(A → int). sum(∅, f) = &0) ∧ "+
			"(∀g:(C → int). ∀x:C. ∀s:set(C). "+
			"    finite(s) ⇒ sum(insert(x, s), g) = COND(x ∈ s, sum(s, g), g(x) + sum(s, g)))",
		func(a *Argument) {
			a.Do(Unfold(IntSumDef), By(monoidal.Clauses, int_ring.MonoidalAdd, int_ring.NeutralAdd))
		}),
})}

// IntModuleSum — a finite sum in the integer additive module is the integer
// sum: the module chapter's fold from a monoid's identity is the iterated
// operation, and Σ is that operation at integer addition.
var IntModuleSum = intModuleSumThm{family.Add(registry.ProofEntry{
	Name: "IntModuleSum",
	Key:  "prop_6bcba432336ef6eb",
	Build: family.Theorem(Statement{
		Binders:    "∀f:(A → int). ∀s:set(A).",
		Hypotheses: []string{"finite(s)"},
		Conclusion: "module_sum(int_add, &0, s, f) = sum(s, f)",
	}, func(a *Argument, f *Arrow[A, Int], s *Expr[Set[A]], finite Fact) {
		a.Show(
			"Σ is the iterated operation at integer addition, which the fold is",
			Unfold(IntSumDef),
			By(finite, finite_sum.ModuleSumIteratedOp.Read(int_ring.AddMonoid).At(s, f)))
	}),
})}

// IntOfNatSum — the cast of a finite sum of natural numbers is the sum of the
// casts: the transfer law for folds, read at the cast from addition on ℕ to
// addition on ℤ.
var IntOfNatSum = intOfNatSumThm{family.Add(registry.ProofEntry{
	Name: "IntOfNatSum",
	Key:  "prop_d8b9d4df37c46270",
	Build: family.Theorem(Statement{
		Binders:    "∀s:set(A). ∀f:(A → num).",
		Hypotheses: []string{"finite(s)"},
		Conclusion: "int_of_num(sum(s, f)) = sum(s, λx:A. int_of_num(f(x)))",
	}, func(a *Argument, s *Expr[Set[A]], f *Arrow[A, Nat], finite Fact) {
		// Each sum is the fold at its carrier's addition.
		a.Do(Unfold(nat_sum.NatSumDef), Unfold(IntSumDef))
		fixesNeutral := a.Have(
			"the cast fixes the neutral element",
			"int_of_num(neutral_elem(λi:num. λj:num. i + j)) = neutral_elem(int_add)",
			Simp(Fwd(nat_sum.NeutralNatAdd), Fwd(int_ring.NeutralAdd)),
			Refl())
		a.Show(
			"so the transfer law carries the fold across the cast, which crosses addition",
			By(
				finite,
				fixesNeutral,
				monoidal.Homomorphic,
				nat_sum.MonoidalNatAdd,
				int_ring.MonoidalAdd,
				int_embed.OfNumAdd))
	}),
})}
