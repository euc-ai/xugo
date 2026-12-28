// Integer sums, the fold at integer addition. The chapter takes from the fold
// mechanism the recursion, the agreement with the module chapter's fold and the
// cast of a natural-number sum, and proves the termwise laws, the recursion along
// the numbers below a bound with summation by parts, the exchange of finite
// double sums (exchange.go) and the binomial convolutions of differences
// (binomial_convolution.go); the degree, a sum over the support, is additive.

package int_sum

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_embed"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_ring"
	"github.com/euc-ai/xugo/library/proofs/iterate/monoidal"
	"github.com/euc-ai/xugo/library/proofs/iterate/nat/nat_sum"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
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

// BelowClauses — Σ's recursion at the half-open range {i | i < n}: the
// empty range sums to zero, and one more index on top of the range adds
// that term. The fold's own clause at the range, read at integer addition.
var BelowClauses = belowClausesThm{family.Add(registry.ProofEntry{
	Name: "BelowClauses",
	Key:  "prop_eefdef358bcfdd0",
	Build: family.Theorem("∀f:(num → int). "+
		"    Σ_{i<0} f(i) = 0 ∧ (∀n:num. Σ_{i<n + 1} f(i) = Σ_{i<n} f(i) + f(n))",
		func(a *Argument) {
			a.Do(
				Unfold(IntSumDef),
				By(monoidal.BelowClauses, int_ring.MonoidalAdd, int_ring.NeutralAdd, nat_arith.Add1))
		}),
})}

// SumBelowPeelFirst — a sum over the numbers below k + 1 is its first term
// plus the sum of the others, counted from 0 again: by induction on k, the
// last term peeled off both sides.
var SumBelowPeelFirst = sumBelowPeelFirstThm{family.Add(registry.ProofEntry{
	Name: "SumBelowPeelFirst",
	Key:  "prop_48556ebee4a6f0b0",
	Build: family.Theorem("∀k:num. ∀f:(num → int). Σ_{i<k + 1} f(i) = f(0) + Σ_{i<k} f(i + 1)",
		func(a *Argument, k *Expr[Nat]) {
			a.Induct(k)
			a.Base(
				"below 1 the sum is the one term f(0)",
				Simp(Fwd(BelowClauses)),
				ByArith())
			a.Step(
				"the last term peeled off both sides of the hypothesis at k",
				func(b *Argument, ih Fact) {
					b.Show(
						"the sums below k + 2 and k + 1 differ by their last terms",
						ByArith(ih, BelowClauses, nat_arith.Add1))
				})
		}),
})}

// SumBelowReflect — a sum over the numbers up to N may be read from the top
// down. By induction on N: the term at N + 1 is the last term of the sum
// read upward and the first of the sum read downward, and what is left of
// the downward sum is the sum up to N read downward.
var SumBelowReflect = sumBelowReflectThm{family.Add(registry.ProofEntry{
	Name: "SumBelowReflect",
	Key:  "prop_ee67907572e21ab7",
	Build: family.Theorem("∀N:num. ∀f:(num → int). Σ_{a<N + 1} f(a) = Σ_{a<N + 1} f(N - a)",
		func(a *Argument, N *Expr[Nat]) {
			a.Induct(N)
			a.Base(
				"up to 0 both sums are the one term f(0)",
				ByArith(BelowClauses))
			a.Step(
				"the new term f(N + 1) is the last read upward and the first read downward",
				func(b *Argument, ih Fact) {
					f := b.FixAs[Fun[Nat, Int]]()
					b.Show(
						"peel it off the top of the one sum and the bottom of the other",
						ByArith(
							ih.At(f),
							BelowClauses.At(f),
							SumBelowPeelFirst.At(b.TermAs[Nat]("N + 1"), b.TermAs[Fun[Nat, Int]]("λa:num. f(suc(N) - a)")),
							nat_arith.Add1))
				})
		}),
})}

// Congruence — a sum sees the summand only on the index set, so two
// summands agreeing there give the same sum.
var Congruence = congruenceThm{family.Add(registry.ProofEntry{
	Name: "Congruence",
	Key:  "prop_8baffd91c68819bf",
	Build: family.Theorem(Statement{
		Binders:    "∀s:set(A). ∀g f:(A → int).",
		Hypotheses: []string{"∀x:A. x ∈ s ⇒ g(x) = f(x)"},
		Conclusion: "Σ_{x∈s} g(x) = Σ_{x∈s} f(x)",
	}, func(a *Argument) {
		a.Do(Unfold(IntSumDef), By(monoidal.Congruence, int_ring.MonoidalAdd))
	}),
})}

// Image — a sum over the image of a map one-to-one on the index set is the sum over the index set
// of the summand read after the map: no two indices land on one point, so the fold at ℤ's
// addition meets each value once.
var Image = imageThm{family.Add(registry.ProofEntry{
	Name: "Image",
	Key:  "prop_8b7bbf0242bf6cd5",
	Build: family.Theorem(Statement{
		Binders:    "∀s:set(A). ∀f:(A → B). ∀g:(B → int).",
		Hypotheses: []string{"injective_on(s, f)"},
		Conclusion: "Σ_{y∈image(f, s)} g(y) = Σ_{x∈s} g(f(x))",
	}, func(a *Argument) {
		a.Do(
			Unfold(IntSumDef),
			By(Normalized, monoidal.Image, int_ring.MonoidalAdd, functions.ComposeApply))
	}),
})}

// Sub — a finite sum of differences is the difference of the sums: the
// differences plus the subtrahends sum, pointwise, to the minuends.
var Sub = subThm{family.Add(registry.ProofEntry{
	Name: "Sub",
	Key:  "prop_c6e3e5253721f107",
	Build: family.Theorem(Statement{
		Binders:    "∀s:set(A). ∀f g:(A → int).",
		Hypotheses: []string{"finite(s)"},
		Conclusion: "Σ_{x∈s} (f(x) - g(x)) = Σ_{x∈s} f(x) - Σ_{x∈s} g(x)",
	}, func(a *Argument, s *Expr[Set[A]], f, g *Arrow[A, Int], finite Fact) {
		add := a.TermAs[Op[Int]]("int_add")
		a.Do(Unfold(IntSumDef))
		a.Show(
			"the sums of the differences and of g add up, term by term, to the sum of f",
			ByArith(
				finite,
				monoidal.Pointwise.At(add, a.TermAs[Fun[A, Int]]("λx:A. f(x) - g(x)"), g, s),
				monoidal.Congruence.At(add, s, a.TermAs[Fun[A, Int]]("λx:A. int_add(f(x) - g(x), g(x))"), f),
				int_ring.MonoidalAdd))
	}),
})}

// ScalarLeft — a constant factor comes out of a finite sum: multiplication
// by c fixes zero and carries addition to addition.
var ScalarLeft = scalarLeftThm{family.Add(registry.ProofEntry{
	Name: "ScalarLeft",
	Key:  "prop_d519db96a7abb8e0",
	Build: family.Theorem(Statement{
		Binders:    "∀c:int. ∀s:set(A). ∀f:(A → int).",
		Hypotheses: []string{"finite(s)"},
		Conclusion: "Σ_{x∈s} c * f(x) = c * Σ_{x∈s} f(x)",
	}, func(a *Argument, c *Expr[Int], s *Expr[Set[A]], f *Arrow[A, Int], finite Fact) {
		add := a.TermAs[Op[Int]]("int_add")
		a.Do(Unfold(IntSumDef))
		a.Show(
			"multiplication by c is a homomorphism of the sum",
			ByArith(
				finite,
				monoidal.Homomorphic.At(add, add, a.TermAs[Fun[Int, Int]]("λx:int. c * x"), s, f),
				int_ring.MonoidalAdd,
				int_ring.NeutralAdd))
	}),
})}

// Vanish — a sum whose terms all vanish is zero: each term is the neutral element of
// the fold.
var Vanish = vanishThm{family.Add(registry.ProofEntry{
	Name: "Vanish",
	Key:  "prop_23452bd3883d33da",
	Build: family.Theorem(Statement{
		Binders:    "∀s:set(A). ∀f:(A → int).",
		Hypotheses: []string{"∀x:A. x ∈ s ⇒ f(x) = 0"},
		Conclusion: "Σ_{x∈s} f(x) = 0",
	}, func(a *Argument, s *Expr[Set[A]], f *Arrow[A, Int], vanishes Fact) {
		a.Show(
			"every term is the neutral element of the sum",
			Unfold(IntSumDef),
			By(vanishes, monoidal.EqNeutral, int_ring.MonoidalAdd, int_ring.NeutralAdd))
	}),
})}

// SummationByParts — Abel's summation: summing H against a sequence c
// and subtracting the same sum with H read one step ahead leaves the
// boundary terms at 0 and n and the sum of H, one step ahead, against the
// differences of c. By induction on n, each step adding one term to each
// sum.
var SummationByParts = summationByPartsThm{family.Add(registry.ProofEntry{
	Name: "SummationByParts",
	Key:  "prop_b37792a6d2546d65",
	Build: family.Theorem(
		"∀n:num. ∀c H:(num → int). "+
			"    Σ_{r<n} c(r) * H(r) - Σ_{r<n} c(r) * H(r + 1) = "+
			"    c(0) * H(0) - c(n) * H(n) + Σ_{r<n} (c(r + 1) - c(r)) * H(r + 1)",
		func(a *Argument, n *Expr[Nat]) {
			a.Induct(n)
			a.Base(
				"over the empty range the sums vanish and the boundary terms cancel",
				ByArith(BelowClauses))
			a.Step(
				"raising the range by one adds the top term of each sum",
				func(b *Argument, ih Fact) {
					c := b.FixAs[Fun[Nat, Int]]()
					H := b.FixAs[Fun[Nat, Int]]()
					b.Show(
						"c(n)·H(n) − c(n)·H(n + 1) is the new boundary term traded for the new difference",
						ByArith(
							ih.At(c, H),
							BelowClauses.At(b.TermAs[Fun[Nat, Int]]("λr:num. c(r) * H(r)")),
							BelowClauses.At(b.TermAs[Fun[Nat, Int]]("λr:num. c(r) * H(r + 1)")),
							BelowClauses.At(b.TermAs[Fun[Nat, Int]]("λr:num. (c(r + 1) - c(r)) * H(r + 1)")),
							nat_arith.Add1))
				})
		}),
})}

// MatchScaled — sums over a finite set whose terms match after scaling match after
// the same scaling: c times each f(x) is d times g(x), so c times the sum of f is d
// times the sum of g. Each factor comes out of its sum, and the scaled sums match
// term by term.
var MatchScaled = matchScaledThm{family.Add(registry.ProofEntry{
	Name: "MatchScaled",
	Key:  "prop_15d950b42a8de0ff",
	Build: family.Theorem(Statement{
		Binders: "∀s:set(A). ∀f g:(A → int). ∀c d:int.",
		Hypotheses: []string{
			"finite(s)",
			"∀x:A. x ∈ s ⇒ c * f(x) = d * g(x)",
		},
		Conclusion: "c * (Σ_{x∈s} f(x)) = d * Σ_{x∈s} g(x)",
	}, func(a *Argument, s *Expr[Set[A]], f, g *Arrow[A, Int], c, d *Expr[Int], finite, termwise Fact) {
		a.Show(
			"take both factors out of the sums and compare the scaled sums term by term",
			By(
				Normalized,
				finite,
				termwise,
				ScalarLeft.At(c, s, f),
				ScalarLeft.At(d, s, g),
				Congruence.At(
					s,
					a.TermAs[Fun[A, Int]]("λx:A. c * f(x)"),
					a.TermAs[Fun[A, Int]]("λx:A. d * g(x)"))))
	}),
})}

// ScaleTermwise — a constant factor enters a finite sum term by term: when c times each
// f(x) is g(x), c times the sum of f is the sum of g. The factor comes out of the sum
// of the c·f(x), which matches the sum of g term by term.
var ScaleTermwise = scaleTermwiseThm{family.Add(registry.ProofEntry{
	Name: "ScaleTermwise",
	Key:  "prop_ce90c2b650e672f0",
	Build: family.Theorem(Statement{
		Binders: "∀s:set(A). ∀f g:(A → int). ∀c:int.",
		Hypotheses: []string{
			"finite(s)",
			"∀x:A. x ∈ s ⇒ c * f(x) = g(x)",
		},
		Conclusion: "c * Σ_{x∈s} f(x) = Σ_{x∈s} g(x)",
	}, func(a *Argument, s *Expr[Set[A]], f, g *Arrow[A, Int], c *Expr[Int], finite, termwise Fact) {
		a.Show(
			"the factor comes out of the sum of the scaled terms, which match g",
			By(
				Normalized,
				finite,
				termwise,
				ScalarLeft.At(c, s, f),
				Congruence.At(s, a.TermAs[Fun[A, Int]]("λx:A. c * f(x)"), g)))
	}),
})}

// Combine — a sum of a linear combination of two families is the same linear
// combination of their sums.
var Combine = combineThm{family.Add(registry.ProofEntry{
	Name: "Combine",
	Key:  "prop_2f0e10b5fea4af26",
	Build: family.Theorem(Statement{
		Binders:    "∀s:set(A). ∀f g:(A → int). ∀c d:int.",
		Hypotheses: []string{"finite(s)"},
		Conclusion: "Σ_{x∈s} (c * f(x) + d * g(x)) = c * (Σ_{x∈s} f(x)) + d * Σ_{x∈s} g(x)",
	}, func(a *Argument, s *Expr[Set[A]], f, g *Arrow[A, Int], c, d *Expr[Int], finite Fact) {
		a.Show(
			"the sum is additive, and multiplication by a constant passes through it",
			ByArith(
				finite,
				int_ring.MonoidalAdd,
				int_ring.NeutralAdd,
				IntSumDef,
				At(monoidal.Pointwise, a.TermAs[Op[Int]]("int_add"),
					a.TermAs[Fun[A, Int]]("λx:A. c * f(x)"), a.TermAs[Fun[A, Int]]("λx:A. d * g(x)"), s),
				At(monoidal.Homomorphic, a.TermAs[Op[Int]]("int_add"), a.TermAs[Op[Int]]("int_add"),
					a.TermAs[Fun[Int, Int]]("λx:int. c * x"), s, f),
				At(monoidal.Homomorphic, a.TermAs[Op[Int]]("int_add"), a.TermAs[Op[Int]]("int_add"),
					a.TermAs[Fun[Int, Int]]("λx:int. d * x"), s, g)))
	}),
})}

// Superset — enlarging the index set by points where the summand vanishes does not move
// the sum: the fold mechanism's enlargement law read at integer addition.
var Superset = supersetThm{family.Add(registry.ProofEntry{
	Name: "Superset",
	Key:  "prop_74b88420109ee742",
	Build: family.Theorem(Statement{
		Binders:    "∀u v:set(A). ∀f:(A → int).",
		Hypotheses: []string{"u ⊆ v", "∀x:A. x ∈ v ∧ x ∉ u ⇒ f(x) = 0"},
		Conclusion: "Σ_{x∈u} f(x) = Σ_{x∈v} f(x)",
	}, func(a *Argument, u, v *Expr[Set[A]], f *Arrow[A, Int], sub, silent Fact) {
		a.Show(
			"the points of v outside u add the neutral element",
			Unfold(IntSumDef),
			By(
				sub,
				silent,
				int_ring.MonoidalAdd,
				int_ring.NeutralAdd,
				At(monoidal.Superset, a.TermAs[Op[Int]]("int_add"), u, v, f)))
	}),
})}
