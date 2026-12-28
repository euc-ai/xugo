package gate_program

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/iterate/nat/nat_sum"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_div_mod"
	"github.com/euc-ai/xugo/library/registry"
)

// The program algebra at two rates. A program of a·T + b·t gates is priced at a
// operations on wide words, each within T gates, and b on narrow words or single
// bits, each within t gates; every step below charges one unit of the rate its
// operation runs at, so a composite program's price is read off its shape. A unit
// holds at least 514 gates, the test of truth that ForallTest starts from: one gate
// for falsity, one for the word 0 and 512 for the equality that negates it. A unit
// that holds an operation on words of D bits holds its 256(D + 1) gates and 514 more.

// RatedAndTest — the conjunction of two tests costs one gate unit t more.
var RatedAndTest = ratedAndTestThm{family.Add(registry.ProofEntry{
	Name: "RatedAndTest",
	Key:  "prop_cd0dba829c12f22f",
	Build: family.Theorem(Statement{
		Binders: "∀m T t a₁ b₁ a₂ b₂:num. ∀P R:(num → bool).",
		Hypotheses: []string{
			"514 ≤ t",
			"diag_program(m, 1, a₁ * T + b₁ * t, λx:num. bit_value(P(x)))",
			"diag_program(m, 1, a₂ * T + b₂ * t, λx:num. bit_value(R(x)))",
		},
		Conclusion: "diag_program(m, 1, (a₁ + a₂) * T + (b₁ + b₂ + 1) * t, λx:num. bit_value(P(x) ∧ R(x)))",
	}, func(
		a *Argument,
		m, T, t, a1, b1, a2, b2 *Expr[Nat],
		P, R *Arrow[Nat, Bool],
		rate, left, right Fact,
	) {
		fits := a.Have(
			"the conjunction gate fits in one unit t",
			"a₁ * T + b₁ * t + (a₂ * T + b₂ * t) + 512 ≤ (a₁ + a₂) * T + (b₁ + b₂ + 1) * t",
			ByArith(rate))
		a.Show(
			"the conjunction of the two tests, padded",
			By(fits, left, right, AndTest, GatePadding))
	}),
})}

// RatedNotTest — the negation of a test costs one gate unit t more.
var RatedNotTest = ratedNotTestThm{family.Add(registry.ProofEntry{
	Name: "RatedNotTest",
	Key:  "prop_5487ceeb30429baa",
	Build: family.Theorem(Statement{
		Binders: "∀m T t a₁ b₁:num. ∀P:(num → bool).",
		Hypotheses: []string{
			"0 < m",
			"514 ≤ t",
			"diag_program(m, 1, a₁ * T + b₁ * t, λx:num. bit_value(P(x)))",
		},
		Conclusion: "diag_program(m, 1, a₁ * T + (b₁ + 1) * t, λx:num. bit_value(¬P(x)))",
	}, func(a *Argument, m, T, t, a1, b1 *Expr[Nat], P *Arrow[Nat, Bool], positive, rate, test Fact) {
		fits := a.Have(
			"the negation's two gates fit in one unit t",
			"a₁ * T + b₁ * t + 1 + 512 ≤ a₁ * T + (b₁ + 1) * t",
			ByArith(rate))
		a.Show(
			"the negated test, padded",
			By(fits, positive, test, NotTest, GatePadding))
	}),
})}

// RatedImpliesTest — an implication between two tests, the negation of P ∧ ¬R, costs
// three gate units t more.
var RatedImpliesTest = ratedImpliesTestThm{family.Add(registry.ProofEntry{
	Name: "RatedImpliesTest",
	Key:  "prop_b915921cb18fd8ae",
	Build: family.Theorem(Statement{
		Binders: "∀m T t a₁ b₁ a₂ b₂:num. ∀P R:(num → bool).",
		Hypotheses: []string{
			"0 < m",
			"514 ≤ t",
			"diag_program(m, 1, a₁ * T + b₁ * t, λx:num. bit_value(P(x)))",
			"diag_program(m, 1, a₂ * T + b₂ * t, λx:num. bit_value(R(x)))",
		},
		Conclusion: "diag_program(m, 1, (a₁ + a₂) * T + (b₁ + b₂ + 3) * t, λx:num. bit_value(P(x) ⇒ R(x)))",
	}, func(
		a *Argument,
		m, T, t, a1, b1, a2, b2 *Expr[Nat],
		P, R *Arrow[Nat, Bool],
		positive, rate, left, right Fact,
	) {
		notR := a.Have(
			"the test of ¬R",
			"diag_program(m, 1, a₂ * T + (b₂ + 1) * t, λx:num. bit_value(¬R(x)))",
			By(positive, rate, right, RatedNotTest))
		both := a.Have(
			"the test of P ∧ ¬R",
			"diag_program(m, 1, (a₁ + a₂) * T + (b₁ + (b₂ + 1) + 1) * t, λx:num. bit_value(P(x) ∧ ¬R(x)))",
			By(rate, left, notR, RatedAndTest))
		cost := a.TermAs[Nat]("(a₁ + a₂) * T + (b₁ + (b₂ + 1) + 1) * t")
		negated := a.Have(
			"its negation",
			"diag_program(m, "+
				"    1, "+
				"    (a₁ + a₂) * T + (b₁ + (b₂ + 1) + 1) * t + 1 + 512, "+
				"    λx:num. bit_value(¬(P(x) ∧ ¬R(x))))",
			By(positive, both, At(NotTest, m, cost, a.TermAs[Fun[Nat, Bool]]("λx:num. P(x) ∧ ¬R(x)"))))
		fits := a.Have(
			"the negation's two gates fit in the third unit t",
			"(a₁ + a₂) * T + (b₁ + (b₂ + 1) + 1) * t + 1 + 512 ≤ (a₁ + a₂) * T + (b₁ + b₂ + 3) * t",
			ByArith(rate))
		padded := a.Have(
			"the negation, padded",
			"diag_program(m, 1, (a₁ + a₂) * T + (b₁ + b₂ + 3) * t, λx:num. bit_value(¬(P(x) ∧ ¬R(x))))",
			By(fits, negated, GatePadding))
		a.Show(
			"¬(P ∧ ¬R) is P ⇒ R",
			By(padded))
	}),
})}

// RatedOrTest — a disjunction of two tests, the implication ¬P ⇒ R, costs four gate units t
// more.
var RatedOrTest = ratedOrTestThm{family.Add(registry.ProofEntry{
	Name: "RatedOrTest",
	Key:  "prop_40be60bd8a915563",
	Build: family.Theorem(Statement{
		Binders: "∀m T t a₁ b₁ a₂ b₂:num. ∀P R:(num → bool).",
		Hypotheses: []string{
			"0 < m",
			"514 ≤ t",
			"diag_program(m, 1, a₁ * T + b₁ * t, λx:num. bit_value(P(x)))",
			"diag_program(m, 1, a₂ * T + b₂ * t, λx:num. bit_value(R(x)))",
		},
		Conclusion: "diag_program(m, 1, (a₁ + a₂) * T + (b₁ + b₂ + 4) * t, λx:num. bit_value(P(x) ∨ R(x)))",
	}, func(
		a *Argument,
		m, T, t, a1, b1, a2, b2 *Expr[Nat],
		P, R *Arrow[Nat, Bool],
		positive, rate, left, right Fact,
	) {
		notP := a.Have(
			"the test of ¬P",
			"diag_program(m, 1, a₁ * T + (b₁ + 1) * t, λx:num. bit_value(¬P(x)))",
			By(positive, rate, left, At(RatedNotTest, m, T, t, a1, b1, P)))
		implies := a.Have(
			"the test of ¬P ⇒ R",
			"diag_program(m, 1, (a₁ + a₂) * T + (b₁ + b₂ + 4) * t, λx:num. bit_value(¬P(x) ⇒ R(x)))",
			ByArith(
				positive,
				rate,
				notP,
				right,
				At(RatedImpliesTest, m, T, t, a1, a.TermAs[Nat]("b₁ + 1"), a2, b2,
					a.TermAs[Fun[Nat, Bool]]("λx:num. ¬P(x)"), R)))
		a.Show(
			"¬P ⇒ R is P ∨ R",
			By(implies))
	}),
})}

// RatedForallTest — K tests give the test of all K conditions at one gate unit t
// for each and one more.
var RatedForallTest = ratedForallTestThm{family.Add(registry.ProofEntry{
	Name: "RatedForallTest",
	Key:  "prop_3276f5e1c5ca972",
	Build: family.Theorem(Statement{
		Binders: "∀m T t a₁ b₁:num. ∀P:(num → num → bool). ∀K:num.",
		Hypotheses: []string{
			"0 < m",
			"514 ≤ t",
			"∀s:num. s < K ⇒ diag_program(m, 1, a₁ * T + b₁ * t, λx:num. bit_value(P(s, x)))",
		},
		Conclusion: "diag_program(m, " +
			"    1, " +
			"    K * a₁ * T + (K * (b₁ + 1) + 1) * t, " +
			"    λx:num. bit_value(∀s:num. s < K ⇒ P(s, x)))",
	}, func(
		a *Argument,
		m, T, t, a1, b1 *Expr[Nat],
		P *Arrow2[Nat, Nat, Bool],
		K *Expr[Nat],
		positive, rate, tests Fact,
	) {
		fits := a.Have(
			"each conjunction gate and the test of truth fit in a unit t",
			"K * (a₁ * T + b₁ * t + 512) + 514 ≤ K * a₁ * T + (K * (b₁ + 1) + 1) * t",
			ByArith(rate))
		a.Show(
			"the test of all K conditions, padded",
			By(fits, positive, tests, ForallTest, GatePadding))
	}),
})}

// RatedExistsTest — K tests give the test that one of the K conditions holds, the
// negation of the test that all fail, at two gate units t for each and two more.
var RatedExistsTest = ratedExistsTestThm{family.Add(registry.ProofEntry{
	Name: "RatedExistsTest",
	Key:  "prop_9d5591f38fcd17ce",
	Build: family.Theorem(Statement{
		Binders: "∀m T t a₁ b₁:num. ∀P:(num → num → bool). ∀K:num.",
		Hypotheses: []string{
			"0 < m",
			"514 ≤ t",
			"∀s:num. s < K ⇒ diag_program(m, 1, a₁ * T + b₁ * t, λx:num. bit_value(P(s, x)))",
		},
		Conclusion: "diag_program(m, " +
			"    1, " +
			"    K * a₁ * T + (K * (b₁ + 2) + 2) * t, " +
			"    λx:num. bit_value(∃s:num. s < K ∧ P(s, x)))",
	}, func(
		a *Argument,
		m, T, t, a1, b1 *Expr[Nat],
		P *Arrow2[Nat, Nat, Bool],
		K *Expr[Nat],
		positive, rate, tests Fact,
	) {
		fails := a.Have(
			"each condition has a test of its failure",
			"∀s:num. s < K ⇒ diag_program(m, 1, a₁ * T + (b₁ + 1) * t, λx:num. bit_value(¬P(s, x)))",
			Derive(func(b *Argument) {
				s := b.FixAs[Nat]("s")
				below := b.Assume()
				b.Show(
					"the negated test of condition s",
					By(
						positive,
						rate,
						tests.At(s),
						below,
						At(RatedNotTest, m, T, t, a1, b1, b.TermAs[Fun[Nat, Bool]]("λx:num. P(s, x)"))))
			}))
		none := a.Have(
			"the test that all K conditions fail",
			"diag_program(m, "+
				"    1, "+
				"    K * a₁ * T + (K * (b₁ + 1 + 1) + 1) * t, "+
				"    λx:num. bit_value(∀s:num. s < K ⇒ ¬P(s, x)))",
			By(
				positive,
				rate,
				fails,
				At(RatedForallTest, m, T, t, a1, a.TermAs[Nat]("b₁ + 1"),
					a.TermAs[Fun[Nat, Fun[Nat, Bool]]]("λs x:num. ¬P(s, x)"), K)))
		negated := a.Have(
			"its negation",
			"diag_program(m, "+
				"    1, "+
				"    K * a₁ * T + (K * (b₁ + 1 + 1) + 1) * t + 1 + 512, "+
				"    λx:num. bit_value(¬(∀s:num. s < K ⇒ ¬P(s, x))))",
			By(
				positive,
				none,
				At(NotTest, m, a.TermAs[Nat]("K * a₁ * T + (K * (b₁ + 1 + 1) + 1) * t"),
					a.TermAs[Fun[Nat, Bool]]("λx:num. ∀s:num. s < K ⇒ ¬P(s, x)"))))
		fits := a.Have(
			"the negation's two gates fit in a unit t",
			"K * a₁ * T + (K * (b₁ + 1 + 1) + 1) * t + 1 + 512 ≤ K * a₁ * T + (K * (b₁ + 2) + 2) * t",
			ByArith(rate))
		padded := a.Have(
			"the negation, padded",
			"diag_program(m, "+
				"    1, "+
				"    K * a₁ * T + (K * (b₁ + 2) + 2) * t, "+
				"    λx:num. bit_value(¬(∀s:num. s < K ⇒ ¬P(s, x))))",
			By(fits, negated, GatePadding))
		a.Show(
			"not all fail is one holds",
			By(padded))
	}),
})}

// TestAgrees — a test of a condition is a test of any condition equivalent to it on
// the inputs.
var TestAgrees = testAgreesThm{family.Add(registry.ProofEntry{
	Name: "TestAgrees",
	Key:  "prop_cc24994b317e9ac7",
	Build: family.Theorem(Statement{
		Binders: "∀m n:num. ∀P R:(num → bool).",
		Hypotheses: []string{
			"diag_program(m, 1, n, λx:num. bit_value(P(x)))",
			"∀x:num. x < 2 ^ m ⇒ (P(x) ⇔ R(x))",
		},
		Conclusion: "diag_program(m, 1, n, λx:num. bit_value(R(x)))",
	}, func(a *Argument, m, n *Expr[Nat], P, R *Arrow[Nat, Bool], test, same Fact) {
		values := a.Have(
			"equivalent conditions have the same truth value",
			"∀x:num. x < 2 ^ m ⇒ bit_value(P(x)) = bit_value(R(x))",
			Derive(func(b *Argument) {
				x := b.FixAs[Nat]("x")
				below := b.Assume()
				b.Show(
					"the two conditions agree at x",
					By(below, same.At(x)))
			}))
		a.Show(
			"so the program of the one tests the other",
			By(
				test,
				values,
				DiagProgramAgrees.At(m, a.TermAs[Nat]("1"), n,
					a.TermAs[Fun[Nat, Nat]]("λx:num. bit_value(P(x))"),
					a.TermAs[Fun[Nat, Nat]]("λx:num. bit_value(R(x))"))))
	}),
})}

// RatedEqualTestWide — the equality of two words of D bits, charged one unit T.
var RatedEqualTestWide = ratedEqualTestWideThm{family.Add(registry.ProofEntry{
	Name: "RatedEqualTestWide",
	Key:  "prop_da580dc943997e76",
	Build: family.Theorem(Statement{
		Binders: "∀m D T t a₁ b₁ a₂ b₂:num. ∀U V:(num → num).",
		Hypotheses: []string{
			"0 < D",
			"256 * (D + 1) + 514 ≤ T",
			"diag_program(m, D, a₁ * T + b₁ * t, U)",
			"diag_program(m, D, a₂ * T + b₂ * t, V)",
		},
		Conclusion: "diag_program(m, 1, (a₁ + a₂ + 1) * T + (b₁ + b₂) * t, λx:num. bit_value(U(x) = V(x)))",
	}, func(
		a *Argument,
		m, D, T, t, a1, b1, a2, b2 *Expr[Nat],
		U, V *Arrow[Nat, Nat],
		wide, rate, left, right Fact,
	) {
		fits := a.Have(
			"the equality fits in one unit T",
			"a₁ * T + b₁ * t + (a₂ * T + b₂ * t) + 256 * (D + 1) + 1 ≤ (a₁ + a₂ + 1) * T + (b₁ + b₂) * t",
			ByArith(rate))
		a.Show(
			"the equality test, padded",
			By(fits, wide, left, right, EqualTest, GatePadding))
	}),
})}

// RatedEqualTestNarrow — the equality of two words of D bits, charged one unit t.
var RatedEqualTestNarrow = ratedEqualTestNarrowThm{family.Add(registry.ProofEntry{
	Name: "RatedEqualTestNarrow",
	Key:  "prop_5a586a04488219cc",
	Build: family.Theorem(Statement{
		Binders: "∀m D T t a₁ b₁ a₂ b₂:num. ∀U V:(num → num).",
		Hypotheses: []string{
			"0 < D",
			"256 * (D + 1) + 514 ≤ t",
			"diag_program(m, D, a₁ * T + b₁ * t, U)",
			"diag_program(m, D, a₂ * T + b₂ * t, V)",
		},
		Conclusion: "diag_program(m, 1, (a₁ + a₂) * T + (b₁ + b₂ + 1) * t, λx:num. bit_value(U(x) = V(x)))",
	}, func(
		a *Argument,
		m, D, T, t, a1, b1, a2, b2 *Expr[Nat],
		U, V *Arrow[Nat, Nat],
		wide, rate, left, right Fact,
	) {
		fits := a.Have(
			"the equality fits in one unit t",
			"a₁ * T + b₁ * t + (a₂ * T + b₂ * t) + 256 * (D + 1) + 1 ≤ (a₁ + a₂) * T + (b₁ + b₂ + 1) * t",
			ByArith(rate))
		a.Show(
			"the equality test, padded",
			By(fits, wide, left, right, EqualTest, GatePadding))
	}),
})}

// RatedLessTestWide — the order of two words of D bits, charged one unit T.
var RatedLessTestWide = ratedLessTestWideThm{family.Add(registry.ProofEntry{
	Name: "RatedLessTestWide",
	Key:  "prop_d90919ed142dc2eb",
	Build: family.Theorem(Statement{
		Binders: "∀m D T t a₁ b₁ a₂ b₂:num. ∀U V:(num → num).",
		Hypotheses: []string{
			"0 < D",
			"256 * (D + 1) + 514 ≤ T",
			"diag_program(m, D, a₁ * T + b₁ * t, U)",
			"diag_program(m, D, a₂ * T + b₂ * t, V)",
		},
		Conclusion: "diag_program(m, 1, (a₁ + a₂ + 1) * T + (b₁ + b₂) * t, λx:num. bit_value(U(x) < V(x)))",
	}, func(
		a *Argument,
		m, D, T, t, a1, b1, a2, b2 *Expr[Nat],
		U, V *Arrow[Nat, Nat],
		wide, rate, left, right Fact,
	) {
		fits := a.Have(
			"the comparison fits in one unit T",
			"a₁ * T + b₁ * t + (a₂ * T + b₂ * t) + 256 * (D + 1) + 1 ≤ (a₁ + a₂ + 1) * T + (b₁ + b₂) * t",
			ByArith(rate))
		a.Show(
			"the order test, padded",
			By(fits, wide, left, right, LessTest, GatePadding))
	}),
})}

// RatedLessTestNarrow — the order of two words of D bits, charged one unit t.
var RatedLessTestNarrow = ratedLessTestNarrowThm{family.Add(registry.ProofEntry{
	Name: "RatedLessTestNarrow",
	Key:  "prop_634f0ffb556bc5e7",
	Build: family.Theorem(Statement{
		Binders: "∀m D T t a₁ b₁ a₂ b₂:num. ∀U V:(num → num).",
		Hypotheses: []string{
			"0 < D",
			"256 * (D + 1) + 514 ≤ t",
			"diag_program(m, D, a₁ * T + b₁ * t, U)",
			"diag_program(m, D, a₂ * T + b₂ * t, V)",
		},
		Conclusion: "diag_program(m, 1, (a₁ + a₂) * T + (b₁ + b₂ + 1) * t, λx:num. bit_value(U(x) < V(x)))",
	}, func(
		a *Argument,
		m, D, T, t, a1, b1, a2, b2 *Expr[Nat],
		U, V *Arrow[Nat, Nat],
		wide, rate, left, right Fact,
	) {
		fits := a.Have(
			"the comparison fits in one unit t",
			"a₁ * T + b₁ * t + (a₂ * T + b₂ * t) + 256 * (D + 1) + 1 ≤ (a₁ + a₂) * T + (b₁ + b₂ + 1) * t",
			ByArith(rate))
		a.Show(
			"the order test, padded",
			By(fits, wide, left, right, LessTest, GatePadding))
	}),
})}

// RatedLessEqTestWide — the order U(x) ≤ V(x) of two words of D bits, the negation of
// V(x) < U(x), charged one unit T and one unit t.
var RatedLessEqTestWide = ratedLessEqTestWideThm{family.Add(registry.ProofEntry{
	Name: "RatedLessEqTestWide",
	Key:  "prop_43173688aeb311fe",
	Build: family.Theorem(Statement{
		Binders: "∀m D T t a₁ b₁ a₂ b₂:num. ∀U V:(num → num).",
		Hypotheses: []string{
			"0 < m",
			"0 < D",
			"256 * (D + 1) + 514 ≤ T",
			"514 ≤ t",
			"diag_program(m, D, a₁ * T + b₁ * t, U)",
			"diag_program(m, D, a₂ * T + b₂ * t, V)",
		},
		Conclusion: "diag_program(m, " +
			"    1, " +
			"    (a₁ + a₂ + 1) * T + (b₁ + b₂ + 1) * t, " +
			"    λx:num. bit_value(U(x) ≤ V(x)))",
	}, func(
		a *Argument,
		m, D, T, t, a1, b1, a2, b2 *Expr[Nat],
		U, V *Arrow[Nat, Nat],
		positive, wide, wideRate, rate, left, right Fact,
	) {
		above := a.Have(
			"the test of V(x) < U(x)",
			"diag_program(m, 1, (a₁ + a₂ + 1) * T + (b₁ + b₂) * t, λx:num. bit_value(V(x) < U(x)))",
			ByArith(wide, wideRate, left, right, At(RatedLessTestWide, m, D, T, t, a2, b2, a1, b1, V, U)))
		negated := a.Have(
			"its negation",
			"diag_program(m, 1, (a₁ + a₂ + 1) * T + (b₁ + b₂ + 1) * t, λx:num. bit_value(¬(V(x) < U(x))))",
			ByArith(
				positive,
				rate,
				above,
				At(RatedNotTest, m, T, t, a.TermAs[Nat]("a₁ + a₂ + 1"), a.TermAs[Nat]("b₁ + b₂"),
					a.TermAs[Fun[Nat, Bool]]("λx:num. V(x) < U(x)"))))
		same := a.Have(
			"V(x) is not below U(x) exactly when U(x) is at most V(x)",
			"∀x:num. x < 2 ^ m ⇒ (¬(V(x) < U(x)) ⇔ U(x) ≤ V(x))",
			ByArith())
		a.Show(
			"so it tests U(x) ≤ V(x)",
			By(
				negated,
				same,
				At(TestAgrees, m, a.TermAs[Nat]("(a₁ + a₂ + 1) * T + (b₁ + b₂ + 1) * t"),
					a.TermAs[Fun[Nat, Bool]]("λx:num. ¬(V(x) < U(x))"),
					a.TermAs[Fun[Nat, Bool]]("λx:num. U(x) ≤ V(x)"))))
	}),
})}

// RatedLessEqTestNarrow — the order U(x) ≤ V(x) of two words of D bits, the negation of
// V(x) < U(x), charged two units t.
var RatedLessEqTestNarrow = ratedLessEqTestNarrowThm{family.Add(registry.ProofEntry{
	Name: "RatedLessEqTestNarrow",
	Key:  "prop_f10ec793a7df5d88",
	Build: family.Theorem(Statement{
		Binders: "∀m D T t a₁ b₁ a₂ b₂:num. ∀U V:(num → num).",
		Hypotheses: []string{
			"0 < m",
			"0 < D",
			"256 * (D + 1) + 514 ≤ t",
			"diag_program(m, D, a₁ * T + b₁ * t, U)",
			"diag_program(m, D, a₂ * T + b₂ * t, V)",
		},
		Conclusion: "diag_program(m, 1, (a₁ + a₂) * T + (b₁ + b₂ + 2) * t, λx:num. bit_value(U(x) ≤ V(x)))",
	}, func(
		a *Argument,
		m, D, T, t, a1, b1, a2, b2 *Expr[Nat],
		U, V *Arrow[Nat, Nat],
		positive, wide, rate, left, right Fact,
	) {
		above := a.Have(
			"the test of V(x) < U(x)",
			"diag_program(m, 1, (a₁ + a₂) * T + (b₁ + b₂ + 1) * t, λx:num. bit_value(V(x) < U(x)))",
			ByArith(wide, rate, left, right, At(RatedLessTestNarrow, m, D, T, t, a2, b2, a1, b1, V, U)))
		negated := a.Have(
			"its negation",
			"diag_program(m, 1, (a₁ + a₂) * T + (b₁ + b₂ + 2) * t, λx:num. bit_value(¬(V(x) < U(x))))",
			ByArith(
				positive,
				rate,
				above,
				At(RatedNotTest, m, T, t, a.TermAs[Nat]("a₁ + a₂"), a.TermAs[Nat]("b₁ + b₂ + 1"),
					a.TermAs[Fun[Nat, Bool]]("λx:num. V(x) < U(x)"))))
		same := a.Have(
			"V(x) is not below U(x) exactly when U(x) is at most V(x)",
			"∀x:num. x < 2 ^ m ⇒ (¬(V(x) < U(x)) ⇔ U(x) ≤ V(x))",
			ByArith())
		a.Show(
			"so it tests U(x) ≤ V(x)",
			By(
				negated,
				same,
				At(TestAgrees, m, a.TermAs[Nat]("(a₁ + a₂) * T + (b₁ + b₂ + 2) * t"),
					a.TermAs[Fun[Nat, Bool]]("λx:num. ¬(V(x) < U(x))"),
					a.TermAs[Fun[Nat, Bool]]("λx:num. U(x) ≤ V(x)"))))
	}),
})}

// RatedSumProgram — the sum of two words of D bits that stays below 2^D, charged one
// unit t.
var RatedSumProgram = ratedSumProgramThm{family.Add(registry.ProofEntry{
	Name: "RatedSumProgram",
	Key:  "prop_f4ea6cdefd4c17ac",
	Build: family.Theorem(Statement{
		Binders: "∀m D T t a₁ b₁ a₂ b₂:num. ∀U V:(num → num).",
		Hypotheses: []string{
			"0 < D",
			"256 * (D + 1) + 514 ≤ t",
			"diag_program(m, D, a₁ * T + b₁ * t, U)",
			"diag_program(m, D, a₂ * T + b₂ * t, V)",
			"∀x:num. x < 2 ^ m ⇒ U(x) + V(x) < 2 ^ D",
		},
		Conclusion: "diag_program(m, D, (a₁ + a₂) * T + (b₁ + b₂ + 1) * t, λx:num. U(x) + V(x))",
	}, func(a *Argument, m, D, T, t, a1, b1, a2, b2 *Expr[Nat], U, V *Arrow[Nat, Nat],
		wide, rate, left, right, small Fact) {
		fits := a.Have(
			"the addition fits in one unit t",
			"a₁ * T + b₁ * t + (a₂ * T + b₂ * t) + 256 * (D + 1) ≤ (a₁ + a₂) * T + (b₁ + b₂ + 1) * t",
			ByArith(rate))
		a.Show(
			"the sum, padded",
			By(fits, wide, left, right, small, SumProgram, GatePadding))
	}),
})}

// RatedSelectProgram — the word a test selects between two words of D bits, charged
// one unit t.
var RatedSelectProgram = ratedSelectProgramThm{family.Add(registry.ProofEntry{
	Name: "RatedSelectProgram",
	Key:  "prop_d7a2f318346bf4e6",
	Build: family.Theorem(Statement{
		Binders: "∀m D T t a₁ b₁ a₂ b₂ a₃ b₃:num. ∀P:(num → bool). ∀U V:(num → num).",
		Hypotheses: []string{
			"0 < D",
			"256 * (D + 1) + 514 ≤ t",
			"diag_program(m, 1, a₁ * T + b₁ * t, λx:num. bit_value(P(x)))",
			"diag_program(m, D, a₂ * T + b₂ * t, U)",
			"diag_program(m, D, a₃ * T + b₃ * t, V)",
		},
		Conclusion: "diag_program(m, " +
			"    D, " +
			"    (a₁ + a₂ + a₃) * T + (b₁ + b₂ + b₃ + 1) * t, " +
			"    λx:num. COND(P(x), U(x), V(x)))",
	}, func(
		a *Argument,
		m, D, T, t, a1, b1, a2, b2, a3, b3 *Expr[Nat],
		P *Arrow[Nat, Bool],
		U, V *Arrow[Nat, Nat],
		wide, rate, test, left, right Fact,
	) {
		fits := a.Have(
			"the selection fits in one unit t",
			"a₂ * T + b₂ * t + (a₃ * T + b₃ * t) + 1 + (a₁ * T + b₁ * t) + 256 * (D + 1) ≤ "+
				"(a₁ + a₂ + a₃) * T + (b₁ + b₂ + b₃ + 1) * t",
			ByArith(rate))
		a.Show(
			"the selection, padded",
			By(fits, wide, test, left, right, SelectProgram, GatePadding))
	}),
})}

// RatedShiftProgram — a word of D bits shifted up by j places, while it stays below
// 2^D, charged one unit t.
var RatedShiftProgram = ratedShiftProgramThm{family.Add(registry.ProofEntry{
	Name: "RatedShiftProgram",
	Key:  "prop_34b5843f73a297c8",
	Build: family.Theorem(Statement{
		Binders: "∀m D T t a₁ b₁ j:num. ∀U:(num → num).",
		Hypotheses: []string{
			"0 < m",
			"0 < D",
			"256 * (D + 1) + 514 ≤ t",
			"diag_program(m, D, a₁ * T + b₁ * t, U)",
			"∀x:num. x < 2 ^ m ⇒ 2 ^ j * U(x) < 2 ^ D",
		},
		Conclusion: "diag_program(m, D, a₁ * T + (b₁ + 1) * t, λx:num. 2 ^ j * U(x))",
	}, func(
		a *Argument,
		m, D, T, t, a1, b1, j *Expr[Nat],
		U *Arrow[Nat, Nat],
		positive, wide, rate, word, small Fact,
	) {
		fits := a.Have(
			"the shift's two gates fit in one unit t",
			"a₁ * T + b₁ * t + 2 ≤ a₁ * T + (b₁ + 1) * t",
			ByArith(rate))
		a.Show(
			"the shifted word, padded",
			By(fits, positive, wide, word, small, ShiftProgram, GatePadding))
	}),
})}

// RatedConstantMultiple — a multiple of a word by a constant of k bits, while it stays
// below 2^D, charged k copies of the word and a unit t for each bit and one more.
var RatedConstantMultiple = ratedConstantMultipleThm{family.Add(registry.ProofEntry{
	Name: "RatedConstantMultiple",
	Key:  "prop_ab6d98fdf91ffb47",
	Build: family.Theorem(Statement{
		Binders: "∀m D T t a₁ b₁ k c:num. ∀U:(num → num).",
		Hypotheses: []string{
			"0 < m",
			"0 < D",
			"256 * (D + 1) + 514 ≤ t",
			"c < 2 ^ k",
			"diag_program(m, D, a₁ * T + b₁ * t, U)",
			"∀x:num. x < 2 ^ m ⇒ c * U(x) < 2 ^ D",
		},
		Conclusion: "diag_program(m, D, k * a₁ * T + (k * (b₁ + 1) + 1) * t, λx:num. c * U(x))",
	}, func(a *Argument, m, D, T, t, a1, b1, k, c *Expr[Nat], U *Arrow[Nat, Nat],
		positive, wide, rate, bits, word, small Fact) {
		fits := a.Have(
			"each doubling and addition fits in one unit t",
			"k * (a₁ * T + b₁ * t + 256 * (D + 1) + 2) + 1 ≤ k * a₁ * T + (k * (b₁ + 1) + 1) * t",
			ByArith(rate))
		a.Show(
			"the multiple, padded",
			By(fits, positive, wide, bits, word, small, ConstantMultipleProgram, GatePadding))
	}),
})}

// RatedConstant — a constant word of D bits costs two units t: the test of truth, and
// a masked wiring of its bit onto the bits of the constant.
var RatedConstant = ratedConstantThm{family.Add(registry.ProofEntry{
	Name: "RatedConstant",
	Key:  "prop_26e92aef96c5e01c",
	Build: family.Theorem(Statement{
		Binders: "∀m D T t c:num.",
		Hypotheses: []string{
			"0 < m",
			"0 < D",
			"256 * (D + 1) + 514 ≤ t",
			"c < 2 ^ D",
		},
		Conclusion: "diag_program(m, D, 0 * T + 2 * t, λx:num. c)",
	}, func(a *Argument, m, D, T, t, c *Expr[Nat], positive, wide, rate, small Fact) {
		one := a.TermAs[Nat]("1")
		falsity := a.Have(
			"the test of falsity, in one gate",
			"diag_program(m, 1, 1, λx:num. bit_value(⊥))",
			By(positive, At(FalseTest, m, one)))
		truth := a.Have(
			"its negation is the test of truth",
			"diag_program(m, 1, 1 + 1 + 512, λx:num. bit_value(¬⊥))",
			By(positive, falsity, At(NotTest, m, one, a.TermAs[Fun[Nat, Bool]]("λx:num. ⊥"))))
		bitsOfC := a.TermAs[Set[Nat]]("{j:num | word_bit(j, c)}")
		spread := a.TermAs[Fun[Nat, Nat]](
			"λy:num. word_of_bits(D, λi:num. i ∈ {j:num | word_bit(j, c)} ∧ word_bit(0, y))")
		wiring := a.Have(
			"the true bit wired onto the bits of c",
			"diag_program(1, "+
				"    D, "+
				"    1, "+
				"    λy:num. word_of_bits(D, λi:num. i ∈ {j:num | word_bit(j, c)} ∧ word_bit(0, y)))",
			By(At(MaskedWiringProgram, one, D, one, bitsOfC, a.TermAs[Fun[Nat, Nat]]("λi:num. 0"))))
		run := a.Have(
			"the wiring run on the test of truth",
			"diag_program(m, "+
				"    D, "+
				"    1 + 1 + 512 + 1, "+
				"    λx:num. word_of_bits(D, λi:num. i ∈ {j:num | word_bit(j, c)} ∧ word_bit(0, bit_value(¬⊥))))",
			By(
				truth,
				wiring,
				At(SequentialProgram, m, one, a.TermAs[Nat]("1 + 1 + 512"), D, one,
					a.TermAs[Fun[Nat, Nat]]("λx:num. bit_value(¬⊥)"), spread)))
		value := a.Have(
			"the wired word is c",
			"word_of_bits(D, λi:num. i ∈ {j:num | word_bit(j, c)} ∧ word_bit(0, bit_value(¬⊥))) = c",
			ByArith(small, BitOfBitValue, WordOfLowBits, nat_div_mod.ModLessThan))
		fits := a.Have(
			"the test of truth and the wiring fit in two units t",
			"1 + 1 + 512 + 1 ≤ 0 * T + 2 * t",
			ByArith(rate))
		constant := a.Have(
			"so the program computes c",
			"diag_program(m, D, 1 + 1 + 512 + 1, λx:num. c)",
			By(value, run))
		a.Show(
			"the constant word, padded",
			By(constant, fits, wide, GatePadding))
	}),
})}

// RatedSumBelow — the sum of K words of D bits that stays below 2^D, charged the K
// words, a unit t for each addition (RatedSumProgram) and two for the empty sum.
var RatedSumBelow = ratedSumBelowThm{family.Add(registry.ProofEntry{
	Name: "RatedSumBelow",
	Key:  "prop_d197ff3a3bedd61",
	Build: family.Theorem(Statement{
		Binders: "∀m D T t a₁ b₁:num. ∀F:(num → num → num). ∀K:num.",
		Hypotheses: []string{
			"0 < m",
			"0 < D",
			"256 * (D + 1) + 514 ≤ t",
			"∀s:num. s < K ⇒ diag_program(m, D, a₁ * T + b₁ * t, λx:num. F(s, x))",
			"∀x:num. x < 2 ^ m ⇒ Σ_{s<K} F(s, x) < 2 ^ D",
		},
		Conclusion: "diag_program(m, D, K * a₁ * T + (K * (b₁ + 1) + 2) * t, λx:num. Σ_{s<K} F(s, x))",
	}, func(a *Argument, m, D, T, t, a1, b1 *Expr[Nat], F *Arrow2[Nat, Nat, Nat]) {
		a.Induct("K")
		a.Base(
			"the empty sum is the constant 0",
			func(b *Argument) {
				given := b.Assume()
				parts := b.Conjuncts(
					given,
					"m is positive",
					"D is positive",
					"the narrow rate",
					"no words",
					"no bound")
				zeroWord := b.Have(
					"the constant 0",
					"diag_program(m, D, 0 * T + 2 * t, λx:num. 0)",
					ByArith(parts[0], parts[1], parts[2], At(RatedConstant, m, D, T, t, b.TermAs[Nat]("0"))))
				empty := b.Have(
					"the empty sum is 0",
					"∀x:num. x < 2 ^ m ⇒ 0 = Σ_{s<0} F(s, x)",
					ByArith(nat_sum.BelowClauses))
				b.Show(
					"the program of the empty sum",
					ByArith(empty, zeroWord, DiagProgramAgrees))
			})
		a.Step(
			"one word more: the sum below K and the word K, added",
			func(b *Argument, ih Fact) {
				given := b.Assume()
				parts := b.Conjuncts(
					given,
					"m is positive",
					"D is positive",
					"the narrow rate",
					"the words below K + 1",
					"the bound below K + 1")
				split := b.Have(
					"the sum below K + 1 is the sum below K and the word K",
					"∀x:num. x < 2 ^ m ⇒ Σ_{s<K} F(s, x) + F(K, x) = Σ_{s<suc(K)} F(s, x)",
					By(nat_sum.BelowClauses))
				whole := b.Have(
					"the two stay below 2^D",
					"∀x:num. x < 2 ^ m ⇒ Σ_{s<K} F(s, x) + F(K, x) < 2 ^ D",
					By(parts[4], split))
				partial := b.Have(
					"so does the sum below K",
					"∀x:num. x < 2 ^ m ⇒ Σ_{s<K} F(s, x) < 2 ^ D",
					ByArith(whole))
				earlier := b.Have(
					"the words below K have programs",
					"∀s:num. s < K ⇒ diag_program(m, D, a₁ * T + b₁ * t, λx:num. F(s, x))",
					ByArith(parts[3]))
				sumK := b.Have(
					"the sum below K",
					"diag_program(m, D, K * a₁ * T + (K * (b₁ + 1) + 2) * t, λx:num. Σ_{s<K} F(s, x))",
					By(ih, parts[0], parts[1], parts[2], earlier, partial))
				last := b.Have(
					"the word K",
					"diag_program(m, D, a₁ * T + b₁ * t, λx:num. F(K, x))",
					ByArith(parts[3]))
				added := b.Have(
					"their sum, at one unit t more",
					"diag_program(m, "+
						"    D, "+
						"    (K * a₁ + a₁) * T + (K * (b₁ + 1) + 2 + b₁ + 1) * t, "+
						"    λx:num. Σ_{s<K} F(s, x) + F(K, x))",
					By(
						parts[1],
						parts[2],
						sumK,
						last,
						whole,
						At(
							RatedSumProgram,
							m,
							D,
							T,
							t,
							b.TermAs[Nat]("K * a₁"),
							b.TermAs[Nat]("K * (b₁ + 1) + 2"),
							a1,
							b1,
							b.TermAs[Fun[Nat, Nat]]("λx:num. Σ_{s<K} F(s, x)"),
							b.TermAs[Fun[Nat, Nat]]("λx:num. F(K, x)"))))
				padded := b.Have(
					"which is the price of K + 1 words",
					"diag_program(m, "+
						"    D, "+
						"    suc(K) * a₁ * T + (suc(K) * (b₁ + 1) + 2) * t, "+
						"    λx:num. Σ_{s<K} F(s, x) + F(K, x))",
					ByArith(added))
				b.Show(
					"it is the sum below K + 1",
					By(
						split,
						padded,
						DiagProgramAgrees.At(m, D,
							b.TermAs[Nat]("suc(K) * a₁ * T + (suc(K) * (b₁ + 1) + 2) * t"),
							b.TermAs[Fun[Nat, Nat]]("λx:num. Σ_{s<K} F(s, x) + F(K, x)"),
							b.TermAs[Fun[Nat, Nat]]("λx:num. Σ_{s<suc(K)} F(s, x)"))))
			})
	}),
})}
