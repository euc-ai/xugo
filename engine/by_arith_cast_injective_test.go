package engine

import (
	"context"
	"testing"

	"github.com/stretchr/testify/require"
)

// TestByArith_NumGoalUnderCastFacts: a num comparison whose facts are
// stated about the casts of its terms is decided at the casts and read
// back through the cast's injectivity and order (OfNumEq, OfNumLe,
// OfNumLt): no `int_embed.OfNumEq` is handed over for the step back.
func TestByArith_NumGoalUnderCastFacts(t *testing.T) {
	if testing.Short() {
		t.Skip("needs the corpus and the production bundles")
	}
	strips := []string{"strip_quant", "strip_imp"}
	runByArithRows(t, byArithEngine(t), []byArithRow{
		{"two images equal to zero",
			"∀x y:num. int_of_num(x) = &0 ∧ int_of_num(y) = &0 ⇒ x = 0 ∧ y = 0", strips, []int{0}},
		{"an image that is a sum of two it bounds",
			"∀x y z:num. z ≤ x ∧ z ≤ y ∧ int_of_num(z) = int_of_num(x) + int_of_num(y) ⇒ x = 0", strips, []int{0}},
		{"an order of images",
			"∀x y:num. int_of_num(x) ≤ int_of_num(y) ⇒ x ≤ y", strips, []int{0}},
		{"a strict order of images",
			"∀x y:num. int_of_num(x) < int_of_num(y) + &1 ⇒ x ≤ y", strips, []int{0}},
		{"a difference of images",
			"∀x y:num. int_of_num(x) - int_of_num(y) = &0 ⇒ x = y", strips, []int{0}},
		{"the antecedent of a hypothesis",
			"∀x y:num. int_of_num(x) = &0 ∧ (x = 0 ⇒ y ≤ 1) ⇒ y ≤ 1", strips, []int{0}},
		{"a num goal spelled with ≥",
			"∀x y:num. int_of_num(y) ≤ int_of_num(x) ⇒ x ≥ y", strips, []int{0}},
		{"a num goal spelled with >",
			"∀x y:num. int_of_num(y) < int_of_num(x) ⇒ x > y", strips, []int{0}},
		{"over the reals",
			"∀x y:num. real_of_num(x) ≤ real_of_num(y) ∧ real_of_num(y) ≤ real_of_num(x) ⇒ x = y", strips, []int{0}},
		// ℝ is not discrete: `&1 < &m` is read back as `2 ≤ m` through the
		// strict spelling, `&m < &2` as `m ≤ 1`.
		{"a strict real bound read as a num step",
			"∀m:num. ∀r:real. &1 < r ∧ r ≤ real_of_num(m) ⇒ 2 ≤ m", strips, []int{0}},
		{"a strict real bound read as a num ceiling",
			"∀m:num. ∀r:real. real_of_num(m) < r ∧ r < &2 ⇒ m ≤ 1", strips, []int{0}},
	})
}

// TestByArith_NumGoalUnderCastFacts_NoFalseReading: the step back is the
// cast's injectivity and order, no more: `&x ≤ &1` leaves x one of two
// values, and the closer does not decide `x = 0`.
func TestByArith_NumGoalUnderCastFacts_NoFalseReading(t *testing.T) {
	if testing.Short() {
		t.Skip("needs the corpus and the production bundles")
	}
	e := byArithEngine(t)
	zero := 0
	sid, gid := bareArithLeaf(t, e, "∀x:num. int_of_num(x) ≤ &1 ⇒ x = 0", "strip_quant", "strip_imp")
	res, err := e.ApplyStep(context.Background(), sid, &ApplyStepRequest{
		GoalID: gid, Tactic: TacticReq{Type: "by", Arith: true, ByHyps: []ByHypSpec{{HypIndex: &zero}}},
	})
	require.NoError(t, err)
	require.False(t, res.Success, "at x = 1 the hypothesis holds and the goal does not")
}
