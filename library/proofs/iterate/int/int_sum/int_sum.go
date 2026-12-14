// Integer sums inherit from the fold mechanism their recursion, their agreement
// with the module chapter's fold, and the cast of a natural-number sum; the
// degree, a sum over the support, is additive.

package int_sum

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_embed"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_ring"
	"github.com/euc-ai/xugo/library/proofs/iterate/monoidal"
	"github.com/euc-ai/xugo/library/proofs/iterate/nat/nat_sum"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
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

// IntDegreeAdditive — the degree of the sum of two integer functions with
// finite supports is the sum of their degrees: the three sums run over the two
// supports together, where the coefficients of the sum split
// (finite_sum.SupportSumAdditive).
var IntDegreeAdditive = intDegreeAdditiveThm{family.Add(registry.ProofEntry{
	Name: "IntDegreeAdditive",
	Key:  "prop_6a447a0534c3196a",
	Build: family.Theorem(Statement{
		Binders: "∀D E:(A → int).",
		Hypotheses: []string{
			"finite(fun_support(int_of_num(0), D))",
			"finite(fun_support(int_of_num(0), E))",
		},
		Conclusion: "int_degree(λx:A. D(x) + E(x)) = int_degree(D) + int_degree(E)",
		Abbrev: Abbrev{
			// The points where D or E does not vanish.
			{Name: "supports", Text: "fun_support(int_of_num(0), D) ∪ fun_support(int_of_num(0), E)"},
		},
	}, func(a *Argument, D, E *Arrow[A, Int], finiteD, finiteE Fact) {
		supportD := a.TermAs[Set[A]]("fun_support(int_of_num(0), D)")
		supportE := a.TermAs[Set[A]]("fun_support(int_of_num(0), E)")
		supportSum := a.TermAs[Set[A]]("fun_support(int_of_num(0), λx:A. D(x) + E(x))")
		supports := a.TermAs[Set[A]]("«supports»")
		sum := a.TermAs[Fun[A, Int]]("λx:A. D(x) + E(x)")
		both := a.Have(
			"the two supports together are finite",
			"finite(«supports»)",
			By(finiteD, finiteE, finite_set.FiniteUnion.At(supportD, supportE)))
		inD := a.Have(
			"they hold the support of D",
			"∀x:A. D(x) ≠ int_of_num(0) ⇒ x ∈ «supports»",
			BySets())
		inE := a.Have(
			"and the support of E",
			"∀x:A. E(x) ≠ int_of_num(0) ⇒ x ∈ «supports»",
			BySets())
		inSum := a.Have(
			"and the support of D + E, whose coefficient vanishes where both do",
			"∀x:A. D(x) + E(x) ≠ int_of_num(0) ⇒ x ∈ «supports»",
			Derive(func(b *Argument) {
				b.FixAs[A]("x")
				nonzero := b.Assume()
				off := b.SupposeNot()
				vanishes := b.Have(
					"off the two supports both coefficients vanish",
					"D(x) = int_of_num(0) ∧ E(x) = int_of_num(0)",
					BySets(off))
				b.Show(
					"so their sum vanishes",
					ByArith(nonzero, vanishes))
			}))
		finiteSum := a.Have(
			"so the support of D + E is finite",
			"finite(fun_support(int_of_num(0), λx:A. D(x) + E(x)))",
			BySets(both, inSum, finite_set.FiniteSubset.At(supportSum, supports)))
		integers := a.Have(
			"the integers are a commutative monoid under addition",
			"comm_monoid_on(𝕌, int_add, 0)",
			By(
				int_ring.AddMonoid,
				comm_monoid.CommMonoidOnUniverse.At(a.TermAs[Fun2[Int, Int, Int]]("int_add"), a.TermAs[Int]("0"))))
		split := a.Have(
			"over the two supports together the coefficients of D + E split",
			"module_sum(int_add, 0, fun_support(int_of_num(0), λx:A. D(x) + E(x)), λx:A. D(x) + E(x)) = "+
				"module_sum(int_add, 0, fun_support(int_of_num(0), D), D) + "+
				"module_sum(int_add, 0, fun_support(int_of_num(0), E), E)",
			By(
				both,
				inD,
				inE,
				set_basic.InUniv,
				finite_sum.SupportSumAdditive.Read(integers).At(
					supports,
					a.TermAs[Fun2[Int, Int, Int]]("int_add"),
					a.TermAs[Int]("0"),
					D,
					E,
					a.TermAs[Fun2[A, Int, Int]]("λP:A. λn:int. n"))))
		a.Show(
			"each sum over a support is a degree",
			By(
				split,
				finiteD,
				finiteE,
				finiteSum,
				IntDegreeDef,
				IntModuleSum.At(D, supportD),
				IntModuleSum.At(E, supportE),
				IntModuleSum.At(sum, supportSum)))
	}),
})}
