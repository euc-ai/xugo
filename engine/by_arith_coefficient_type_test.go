package engine

import (
	"context"
	"testing"

	"github.com/euc-ai/xugo/ext/dsl"
	"github.com/stretchr/testify/require"
)

// TestByArith_CoefficientIsReadAtThePremisesCarrier: the coefficient of
// a scaled premise is read at the type of the equation it scales. A
// cast written `&q` beside an equation over ℤ is the integer the goal
// prints as `&q₀`, and beside one over ℝ the real. A coefficient of
// another carrier is refused where it is read, naming the type the
// premise asks for.
func TestByArith_CoefficientIsReadAtThePremisesCarrier(t *testing.T) {
	e := byArithEngine(t)
	ctx := context.Background()
	idx := func(i int) *int { return &i }
	open := func(t *testing.T, stmt string, premises int) (sid, gid string) {
		t.Helper()
		info, err := e.CreateSession(ctx)
		require.NoError(t, err)
		s, err := e.getSession(info.ID)
		require.NoError(t, err)
		parsed := dsl.ParsePropTextInScope(stmt, &dsl.ParseScope{
			ConstResolver: envConstResolver(s.env), StrictResolution: true, FreshenMetaLetters: true,
		})
		require.Empty(t, parsed.Errors, "add-goal %q", stmt)
		s.mu.Lock()
		gid = s.AddGoal(parsed.Prop)
		s.mu.Unlock()
		strips := []string{"strip_quant"}
		for i := 0; i < premises; i++ {
			strips = append(strips, "strip_imp")
		}
		for _, typ := range strips {
			res, err := e.ApplyStep(ctx, info.ID, &ApplyStepRequest{GoalID: gid, Tactic: TacticReq{Type: typ}})
			require.NoError(t, err)
			require.Len(t, res.Produced, 1)
			gid = res.Produced[0].GoalID
		}
		return info.ID, gid
	}
	by := func(sid, gid string, hyps ...ByHypSpec) (*StepResult, error) {
		return e.ApplyStep(ctx, sid, &ApplyStepRequest{GoalID: gid, Tactic: TacticReq{Type: "by", Arith: true, ByHyps: hyps}})
	}
	// Three equations in relay, the coefficient on the middle one.
	relay := func(coefficient string) []ByHypSpec {
		return []ByHypSpec{{HypIndex: idx(0)}, {HypIndex: idx(1), Coefficient: coefficient}, {HypIndex: idx(2)}}
	}

	rows := []struct {
		name, stmt   string
		coefficients []string
	}{
		{"a cast over ℤ",
			"∀q:num. ∀p r a b u v c d:int. p + r = a + b ⇒ a + b = u + v ⇒ u + v = c + d ⇒ " +
				"(p + r) * int_of_num(q) = (c + d) * int_of_num(q)",
			[]string{"&q", "int_of_num(q)"}},
		{"a numeral over ℤ",
			"∀p r a b u v c d w:int. p + r = a + b ⇒ a + b = u + v ⇒ u + v = c + d ⇒ " +
				"(p + r) * (w + int_of_num(2)) = (c + d) * (w + int_of_num(2))",
			[]string{"w + &2", "w + int_of_num(2)"}},
		{"a cast over ℝ",
			"∀q:num. ∀p r a b u v c d:real. p + r = a + b ⇒ a + b = u + v ⇒ u + v = c + d ⇒ (p + r) * &q = (c + d) * &q",
			[]string{"&q", "real_of_num(q)"}},
	}
	for _, r := range rows {
		t.Run(r.name, func(t *testing.T) {
			sid, gid := open(t, r.stmt, 3)
			// The middle equation of the relay, times the cofactor, holds
			// no monomial the premises or the goal spell, so it is not
			// read there and the close needs its coefficient.
			bare, err := by(sid, gid, relay("")...)
			require.True(t, err != nil || bare.Effect != "close", "closed without the coefficient")
			for _, c := range r.coefficients {
				sid, gid := open(t, r.stmt, 3)
				res, err := by(sid, gid, relay(c)...)
				require.NoError(t, err, "coefficient %q", c)
				require.Equal(t, "close", res.Effect, "coefficient %q did not close", c)
			}
		})
	}

	t.Run("a coefficient of another carrier is refused where it is read", func(t *testing.T) {
		sid, gid := open(t, "∀x:real. ∀p r u v:int. p + r = u * v ⇒ x = x ⇒ (p + r) * u = u * v * u", 1)
		res, err := by(sid, gid, ByHypSpec{HypIndex: idx(0), Coefficient: "x"})
		require.NoError(t, err)
		require.NotEqual(t, "close", res.Effect)
		require.NotEmpty(t, res.Diagnostics)
		require.Contains(t, res.Diagnostics[0].Message, "coefficient, read at int")
		require.Contains(t, res.Diagnostics[0].Message, "term has type real but expected int")
	})
}
