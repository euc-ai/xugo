package engine

import (
	"context"
	"testing"

	"github.com/euc-ai/xugo/ext/dsl"
	"github.com/stretchr/testify/require"
)

// TestByArith_DivisorCleared: a divisor of strict sign is cleared from a
// comparison wherever its quotient stands — a factor, a summand, a whole
// side — and whether the comparison is the goal or a premise (omega
// real_clear.go).
func TestByArith_DivisorCleared(t *testing.T) {
	if testing.Short() {
		t.Skip("needs the corpus and the production bundles")
	}
	e := byArithEngine(t)
	strips := []string{"strip_quant", "strip_imp"}
	runByArithRows(t, e, []byArithRow{
		// vec_null.CompactNullSlices: δ := 2B/P, and `4δ < d` wanted from
		// `P·d > 8B`.
		{"a scaled quotient under a cast divisor",
			"∀B d:real. ∀P:num. &0 < B ∧ &0 < d ∧ &0 < real_of_num(P) ∧ &8 * B < &P * d ⇒ &4 * (&2 * B / &P) < d",
			strips, []int{0}},
		{"the cast divisor's sign a num fact",
			"∀B d:real. ∀P:num. 0 < P ∧ &8 * B < &P * d ⇒ &4 * (&2 * B / &P) < d",
			strips, []int{0}},
		{"the quotient a summand of the goal",
			"∀a b c v:real. &0 < v ∧ a + c * v ≤ b * v ⇒ a / v + c ≤ b",
			strips, []int{0}},
		{"a subtraction in the goal's numerator",
			"∀f p q v:real. &0 < v ∧ f - p ≤ q * v ⇒ (f - p) / v ≤ q",
			strips, []int{0}},
		{"a subtraction beside the goal's quotient",
			"∀a p q v:real. &0 < v ∧ a ≤ (p - q) * v ⇒ a / v ≤ p - q",
			strips, []int{0}},
		{"the quotient in a premise",
			"∀a b v:real. &0 < v ∧ a / v ≤ b ⇒ a ≤ b * v",
			strips, []int{0}},
		{"the quotient a summand of a premise",
			"∀a b c v:real. &0 < v ∧ a / v + c ≤ b ⇒ a + c * v ≤ b * v",
			strips, []int{0}},
		// vec_integral.FubiniPlane's two.
		{"an inverse in a premise and another in the goal",
			"∀δ K:real. real_inv(δ) < K ∧ &0 < δ ⇒ real_inv(K) < δ",
			strips, []int{0}},
		{"a product of two quotients in the goal",
			"∀x C a b:real. &0 < a ∧ &0 < b ∧ a * b * real_abs(x) ≤ C ⇒ real_abs(x) ≤ C * (&1 / a) * (&1 / b)",
			strips, []int{0}},
		{"an equation goal with a subtraction in its numerator",
			"∀f p q x c:real. x ≠ c ∧ f - p = q * (x - c) ⇒ q = (f - p) / (x - c)",
			strips, []int{0}},
		{"an equation premise",
			"∀a b v:real. v ≠ &0 ∧ a / v = b ⇒ a = b * v",
			strips, []int{0}},
		// The cleared comparison is a premise like any other: the products
		// pass multiplies it, a split's branch reads it at its pin, and a
		// divisor's own quotient cancels in it. The leaves are those of
		// real_rpow.RpowHeadSumBound, euclidean_topology.ContinuousIffCoordinates
		// and tauberian.NewmanTauberian.
		{"a premise divided for the goal's sake",
			"∀x s R S:real. ∀N:num. 0 < N ∧ &0 < x ∧ x * s + &1 ≤ R ∧ s + R / &N = S ⇒ S ≤ R * (&1 / &N + &1 / x)",
			strips, []int{0}},
		{"an operator beside the quotient, the divisor a cast sum",
			"∀a r:real. ∀n:num. &0 < r ⇒ real_abs(a - a) < r / (&n + &1)",
			strips, []int{0}},
		{"a quotient inside the divisor",
			"∀C ε:real. &0 < C ∧ &0 < ε ⇒ (&3 * C) / (&1 + (&3 * C) / ε) < ε",
			strips, []int{0}},
		// black_scholes.BlackScholesTerminal's leaf: an equation whose
		// divisors σ and √u have a sign only as the product σ·√u, scaled by
		// σ·√u and no further, where the premise scaled by k meets it.
		{"an equation goal scaled as far as it divides",
			"∀k σ:real. ∀u:num → real. ∀n:num. k * real_pow(real_sqrt(u(n)), 2) = k * u(n) ∧ &0 < σ * real_sqrt(u(n)) ⇒ " +
				"(k * u(n)) / (σ * real_sqrt(u(n))) = (k / real_pow(σ, 2)) * (σ * real_sqrt(u(n)))",
			strips, []int{0}},
		{"a product divisor on the product's sign, in a premise",
			"∀a b σ s:real. &0 < σ * s ∧ a / (σ * s) ≤ b ⇒ a ≤ b * (σ * s)",
			strips, []int{0}},
		{"a product divisor on a derived sign",
			"∀a b σ s:real. &1 ≤ σ * s ∧ a ≤ b * (σ * s) ⇒ a / (σ * s) ≤ b",
			strips, []int{0}},
		{"a divisor that is a quotient",
			"∀a b p q:real. &0 < p ∧ &0 < q ∧ a ≤ b * (p / q) ⇒ a / (p / q) ≤ b",
			strips, []int{0}},
	})
}

// TestByArith_DivisorClearedSplitPremises is the first row of
// TestByArith_DivisorCleared as the session met it: the premise split into
// its four conjuncts and each named.
func TestByArith_DivisorClearedSplitPremises(t *testing.T) {
	if testing.Short() {
		t.Skip("needs the corpus and the production bundles")
	}
	e := byArithEngine(t)
	ctx := context.Background()
	info, err := e.CreateSession(ctx)
	require.NoError(t, err)
	s, err := e.getSession(info.ID)
	require.NoError(t, err)
	stmt := "∀B d:real. ∀P:num. &0 < B ∧ &0 < d ∧ &0 < real_of_num(P) ∧ &8 * B < &P * d ⇒ &4 * (&2 * B / &P) < d"
	parsed := dsl.ParsePropTextInScope(stmt, &dsl.ParseScope{
		ConstResolver: envConstResolver(s.env), StrictResolution: true, FreshenMetaLetters: true,
	})
	require.Empty(t, parsed.Errors)
	s.mu.Lock()
	gid := s.AddGoal(parsed.Prop)
	s.mu.Unlock()
	zero := 0
	for _, step := range []TacticReq{
		{Type: "strip_quant"}, {Type: "strip_imp"}, {Type: "split_conj", HypIndex: &zero},
	} {
		res, err := e.ApplyStep(ctx, info.ID, &ApplyStepRequest{GoalID: gid, Tactic: step})
		require.NoError(t, err, step.Type)
		require.Len(t, res.Produced, 1, step.Type)
		gid = res.Produced[0].GoalID
	}
	idx := func(i int) *int { return &i }
	res, err := e.ApplyStep(ctx, info.ID, &ApplyStepRequest{GoalID: gid, Tactic: TacticReq{
		Type: "by", Arith: true,
		ByHyps: []ByHypSpec{{HypIndex: idx(0)}, {HypIndex: idx(1)}, {HypIndex: idx(2)}, {HypIndex: idx(3)}},
	}})
	require.NoError(t, err)
	require.Equal(t, "close", res.Effect)
}

// TestByArith_DivisorNotClearedWithoutItsSign: the sign is the closer's
// side condition and must be strict; an ordering is not multiplied through
// on a divisor only known not to be zero.
func TestByArith_DivisorNotClearedWithoutItsSign(t *testing.T) {
	if testing.Short() {
		t.Skip("needs the corpus and the production bundles")
	}
	e := byArithEngine(t)
	ctx := context.Background()
	idx := func(i int) *int { return &i }
	for _, stmt := range []string{
		"∀a b v:real. a ≤ b * v ⇒ a / v ≤ b",
		"∀a b v:real. &0 ≤ v ∧ a ≤ b * v ⇒ a / v ≤ b",
		"∀a b v:real. v ≠ &0 ∧ a ≤ b * v ⇒ a / v ≤ b",
		"∀a b v:real. v ≠ &0 ∧ a / v ≤ b ⇒ a ≤ b * v",
	} {
		t.Run(stmt, func(t *testing.T) {
			info, err := e.CreateSession(ctx)
			require.NoError(t, err)
			s, err := e.getSession(info.ID)
			require.NoError(t, err)
			parsed := dsl.ParsePropTextInScope(stmt, &dsl.ParseScope{
				ConstResolver: envConstResolver(s.env), StrictResolution: true, FreshenMetaLetters: true,
			})
			require.Empty(t, parsed.Errors)
			s.mu.Lock()
			gid := s.AddGoal(parsed.Prop)
			s.mu.Unlock()
			for _, typ := range []string{"strip_quant", "strip_imp"} {
				res, err := e.ApplyStep(ctx, info.ID, &ApplyStepRequest{GoalID: gid, Tactic: TacticReq{Type: typ}})
				require.NoError(t, err, typ)
				gid = res.Produced[0].GoalID
			}
			res, err := e.ApplyStep(ctx, info.ID, &ApplyStepRequest{GoalID: gid,
				Tactic: TacticReq{Type: "by", Arith: true, ByHyps: []ByHypSpec{{HypIndex: idx(0)}}}})
			if err == nil {
				require.NotEqual(t, "close", res.Effect, "closed with no strict sign for the divisor")
			}
		})
	}
}
