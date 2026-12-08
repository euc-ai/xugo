package engine

import (
	"context"
	"testing"

	"github.com/euc-ai/xugo/ext/dsl"
	"github.com/stretchr/testify/require"
)

// TestByArith_StructureRing_NamedPower: a constant defined as a monoid
// power, `polynomial_pow(p, n) = monoid_pow(polynomial_mul,
// basis_vector(0), p, n)`, is the power of the ring whose multiplication
// and one those are (omega structure_ring.go, the power's spellings): at
// the polynomial ring `by {arith:true}` multiplies it out at a literal
// exponent with no Unfold of the definition first — in the goal, in a
// premise, under a subtraction, with a difference for its base — and an
// atom at a variable exponent lies in the carrier by its base. Under
// another ring's operations the same constant is no power of this ring
// and stays an atom.
func TestByArith_StructureRing_NamedPower(t *testing.T) {
	if testing.Short() {
		t.Skip("needs the corpus and the production bundles")
	}
	e := byArithEngine(t)
	carrier := "{p:(num → A) | polynomial_over(R.carrier, p)}"
	ring := "∀R:ring_ops(A). comm_ring_on(polynomial_ring(R)) ⇒ ∀g:(num → A). g ∈ " + carrier + " ⇒ "
	strips := []string{"strip_quant", "strip_imp", "strip_quant", "strip_imp"}
	runByArithRowsIn(t, e, constSyntax(), []byArithRow{
		{"the first power is the base",
			ring + "polynomial_pow(g, 1) = g", strips, []int{0, 1}},
		{"the zeroth power is the one polynomial",
			ring + "polynomial_pow(g, 0) = basis_vector(0)", strips, []int{0, 1}},
		{"a cube is the square times the base",
			ring + "polynomial_pow(g, 3) = polynomial_mul(polynomial_pow(g, 2), g)", strips, []int{0, 1}},
		{"a square under a subtraction",
			ring + "vec_sub(polynomial_pow(g, 2), polynomial_mul(g, g)) = vec_zero", strips, []int{0, 1}},
		{"the square of a difference",
			"∀R:ring_ops(A). comm_ring_on(polynomial_ring(R)) ⇒ ∀g f:(num → A). g ∈ " + carrier + " ∧ f ∈ " + carrier +
				" ⇒ polynomial_pow(vec_sub(g, f), 2) = vec_sub(vec_add(polynomial_mul(g, g), polynomial_mul(f, f)), " +
				"vec_add(polynomial_mul(g, f), polynomial_mul(g, f)))",
			strips, []int{0, 1}},
		{"a power at a variable exponent is an atom of the carrier",
			ring + "∀n:num. polynomial_mul(polynomial_pow(g, n), g) = polynomial_mul(g, polynomial_pow(g, n))",
			append(append([]string{}, strips...), "strip_quant"), []int{0, 1}},
		{"a square in a premise",
			"∀R:ring_ops(A). comm_ring_on(polynomial_ring(R)) ⇒ ∀g f:(num → A). g ∈ " + carrier + " ∧ f ∈ " + carrier +
				" ∧ vec_add(polynomial_pow(g, 2), g) = f ⇒ vec_add(g, polynomial_mul(g, g)) = f",
			strips, []int{0, 1}},
	})

	// At the ring over R, the constant applied to S's operations names the
	// power of another multiplication: no power of this ring.
	ctx := context.Background()
	idx := func(i int) *int { return &i }
	stmt := "∀R S:ring_ops(A). comm_ring_on(polynomial_ring(R)) ⇒ " +
		"∀g:(num → A). g ∈ {p:(num → A) | polynomial_over(R.zero, R.carrier, p)} ⇒ " +
		"polynomial_pow(S.add, S.zero, S.mul, S.one, g, 1) = g"
	info, err := e.CreateSession(ctx)
	require.NoError(t, err)
	s, err := e.getSession(info.ID)
	require.NoError(t, err)
	parsed := dsl.ParsePropTextInScope(stmt, &dsl.ParseScope{
		ConstResolver: envConstResolver(s.env), StrictResolution: true, FreshenMetaLetters: true, Syntax: constSyntax(),
	})
	require.Empty(t, parsed.Errors, "add-goal %q", stmt)
	s.mu.Lock()
	gid := s.AddGoal(parsed.Prop)
	s.mu.Unlock()
	for _, typ := range strips {
		res, err := e.ApplyStep(ctx, info.ID, &ApplyStepRequest{GoalID: gid, Tactic: TacticReq{Type: typ}})
		require.NoError(t, err, "strip %s", typ)
		require.Len(t, res.Produced, 1, "strip %s", typ)
		gid = res.Produced[0].GoalID
	}
	res, err := e.ApplyStep(ctx, info.ID, &ApplyStepRequest{GoalID: gid,
		Tactic: TacticReq{Type: "by", Arith: true, ByHyps: []ByHypSpec{{HypIndex: idx(0)}, {HypIndex: idx(1)}}}})
	require.True(t, err != nil || res.Effect != "close", "read the power of another ring's multiplication as this ring's")
}
