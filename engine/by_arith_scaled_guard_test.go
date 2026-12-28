package engine

import (
	"context"
	"testing"

	"github.com/euc-ai/xugo/ext/dsl"
	"github.com/stretchr/testify/require"
)

// scaledGoal adds stmt to a fresh session and strips it, returning the
// session and the goal the strips leave.
func scaledGoal(t *testing.T, e *Engine, stmt string, strips ...string) (sid, gid string) {
	t.Helper()
	ctx := context.Background()
	info, err := e.CreateSession(ctx)
	require.NoError(t, err)
	s, err := e.getSession(info.ID)
	require.NoError(t, err)
	parsed := dsl.ParsePropTextInScope(stmt, &dsl.ParseScope{
		ConstResolver: envConstResolver(s.env), StrictResolution: true, FreshenMetaLetters: true,
		Syntax: constSyntax(),
	})
	require.Empty(t, parsed.Errors, "add-goal %q", stmt)
	s.mu.Lock()
	gid = s.AddGoal(parsed.Prop)
	s.mu.Unlock()
	for _, typ := range strips {
		res, err := e.ApplyStep(ctx, info.ID, &ApplyStepRequest{GoalID: gid, Tactic: TacticReq{Type: typ}})
		require.NoError(t, err, typ)
		require.Len(t, res.Produced, 1, typ)
		gid = res.Produced[0].GoalID
	}
	return info.ID, gid
}

// TestByArith_ScaledGuardedInstance: a coefficient on a GUARDED
// instance — a resident law `∀y. y ∈ s ⇒ l = r` grounded at a point
// whose guard another premise states, the Go `Scaled(c, GroupPremises(
// xIn, law.At(x)))` — scales the equation behind the guard: the guard
// is discharged from the premises of the list, in whatever order they
// stand, before the congruence is read off the instance. Over ℝ and at
// a field on a carrier set alike. At the field the close needs the
// coefficient; over ℝ the instance is read at the cofactor the goal's
// monomials give it and the unscaled list closes too.
func TestByArith_ScaledGuardedInstance(t *testing.T) {
	e := byArithEngine(t)
	ctx := context.Background()
	rows := []struct {
		name, stmt string
		strips     []string
		law, guard string
		others     []string
		point, c   string
		// unscaled reports whether the list closes with no coefficient.
		unscaled bool
	}{
		{"over ℝ",
			"∀s:set(real). ∀g:real→real. ∀q b c e x:real. (∀y:real. y ∈ s ⇒ g(y) + q = b + c) ⇒ x ∈ s ⇒ " +
				"e * g(x) + e * q = e * (b + c)",
			[]string{"strip_quant", "strip_imp", "strip_imp"},
			"∀", "x₀ ∈ s₀", nil, "x₀", "e₀", true},
		{"at a field on a carrier set",
			"∀F:field_ops(A). ∀s:set(A). ∀g:A→A. ∀u e x:A. field_on(F) ⇒ " +
				"(∀y:A. y ∈ s ⇒ F.add(g(y), u) = F.add(e, e)) ⇒ x ∈ s ⇒ " +
				"g(x) ∈ F.carrier ∧ u ∈ F.carrier ∧ e ∈ F.carrier ⇒ " +
				"F.add(F.mul(e, g(x)), F.mul(e, u)) = F.add(F.mul(e, e), F.mul(e, e))",
			[]string{"strip_quant", "strip_imp", "strip_imp", "strip_imp", "strip_imp"},
			"∀", "x₀ ∈ s₀", []string{"field_on(", "∈ field_carrier"}, "x₀", "e₀", false},
	}
	for _, r := range rows {
		for _, guardFirst := range []bool{true, false} {
			name := r.name + ", the guard listed after the instance"
			if guardFirst {
				name = r.name + ", the guard listed before the instance"
			}
			t.Run(name, func(t *testing.T) {
				sid, gid := scaledGoal(t, e, r.stmt, r.strips...)
				var hyps []ByHypSpec
				for _, sub := range r.others {
					hyps = append(hyps, ByHypSpec{HypIndex: byHypContaining(t, e, sid, gid, sub)})
				}
				guard := ByHypSpec{HypIndex: byHypContaining(t, e, sid, gid, r.guard)}
				law := ByHypSpec{HypIndex: byHypContaining(t, e, sid, gid, r.law), Terms: []string{r.point}}
				// Unscaled, the instance does not combine by integers
				// with the goal, and it holds no product the goal's
				// monomials are multiples of: at a field it is not
				// read, over ℝ it is read at the cofactor they give it.
				bare, err := e.ApplyStep(ctx, sid, &ApplyStepRequest{GoalID: gid,
					Tactic: TacticReq{Type: "by", Arith: true, ByHyps: append(append([]ByHypSpec{}, hyps...), guard, law)}})
				require.Equal(t, r.unscaled, err == nil && bare.Effect == "close", "the unscaled list")
				if r.unscaled {
					sid, gid = scaledGoal(t, e, r.stmt, r.strips...)
				}
				law.Coefficient = r.c
				if guardFirst {
					hyps = append(hyps, guard, law)
				} else {
					hyps = append(hyps, law, guard)
				}
				res, err := e.ApplyStep(ctx, sid, &ApplyStepRequest{GoalID: gid,
					Tactic: TacticReq{Type: "by", Arith: true, ByHyps: hyps}})
				require.NoError(t, err)
				require.Equal(t, "close", res.Effect, "the scaled guarded instance did not close: %+v", res.Diagnostics)
			})
		}
	}
}

// TestByArith_ScaledGuardedInstance_GuardMissing: a scaled instance
// whose guard no premise of the list supplies is refused, and the
// refusal names the guard — the congruence is read off an equation, and
// an implication is none.
func TestByArith_ScaledGuardedInstance_GuardMissing(t *testing.T) {
	e := byArithEngine(t)
	ctx := context.Background()
	sid, gid := scaledGoal(t, e,
		"∀s:set(real). ∀g:real→real. ∀q b c e x:real. (∀y:real. y ∈ s ⇒ g(y) + q = b * c) ⇒ x ∈ s ⇒ "+
			"e * g(x) + e * q = e * (b * c)",
		"strip_quant", "strip_imp", "strip_imp")
	res, err := e.ApplyStep(ctx, sid, &ApplyStepRequest{GoalID: gid, Tactic: TacticReq{Type: "by", Arith: true,
		ByHyps: []ByHypSpec{{HypIndex: byHypContaining(t, e, sid, gid, "∀"), Terms: []string{"x₀"}, Coefficient: "e₀"}}}})
	failure := ""
	switch {
	case err != nil:
		failure = err.Error()
	default:
		require.NotEqual(t, "close", res.Effect, "closed with the guard supplied by no premise")
		require.NotEmpty(t, res.Diagnostics)
		failure = res.Diagnostics[0].Message
	}
	require.Contains(t, failure, "still guarded: the premises do not supply x₀ ∈ s₀", "the refusal names the guard: %s", failure)
}

// TestByArith_ScaledCoefficientMemberFromInstance: the congruence of a
// scaled premise stays resident until the closer has read it, whatever
// the closer does to the other premises first. Here the coefficient's
// membership in the carrier is a conjunct of a guarded instance — the
// Go `ByArith(field, xIn, values.At(x), members, Scaled(g(x), eq))` with
// values `∀y. y ∈ s ⇒ g(y) ∈ F.carrier ∧ g(y) ≠ F.zero` — so the closer
// resolves that instance before it decides the goal, and the congruence
// `g(x)·(u·v) = g(x)·1` must still be there when it does.
func TestByArith_ScaledCoefficientMemberFromInstance(t *testing.T) {
	e := byArithEngine(t)
	ctx := context.Background()
	stmt := "∀F:field_ops(A). ∀s:set(A). ∀g:A→A. ∀u v x:A. field_on(F) ⇒ " +
		"(∀y:A. y ∈ s ⇒ g(y) ∈ F.carrier ∧ g(y) ≠ F.zero) ⇒ x ∈ s ⇒ " +
		"u ∈ F.carrier ∧ v ∈ F.carrier ⇒ F.mul(u, v) = F.one ⇒ " +
		"F.mul(v, F.mul(g(x), u)) = g(x)"
	strips := []string{"strip_quant", "strip_imp", "strip_imp", "strip_imp", "strip_imp", "strip_imp"}
	for _, order := range []string{"the instance first", "the scaled premise first"} {
		t.Run(order, func(t *testing.T) {
			sid, gid := scaledGoal(t, e, stmt, strips...)
			field := ByHypSpec{HypIndex: byHypContaining(t, e, sid, gid, "field_on(")}
			values := ByHypSpec{HypIndex: byHypContaining(t, e, sid, gid, "∀"), Terms: []string{"x₀"}}
			guard := ByHypSpec{HypIndex: byHypContaining(t, e, sid, gid, "x₀ ∈ s₀")}
			members := ByHypSpec{HypIndex: byHypContaining(t, e, sid, gid, "u₀ ∈ field_carrier")}
			eq := ByHypSpec{HypIndex: byHypContaining(t, e, sid, gid, "= field_one"), Coefficient: "g₀(x₀)"}
			hyps := []ByHypSpec{field, guard, values, members, eq}
			if order == "the scaled premise first" {
				hyps = []ByHypSpec{eq, field, members, values, guard}
			}
			res, err := e.ApplyStep(ctx, sid, &ApplyStepRequest{GoalID: gid,
				Tactic: TacticReq{Type: "by", Arith: true, ByHyps: hyps}})
			require.NoError(t, err)
			require.Equal(t, "close", res.Effect, "the scaled premise did not close: %+v", res.Diagnostics)
		})
	}
}

// TestByArith_ScaledPremiseUnderNormalized: the congruence is there for
// the closer's first firing too, where a shaping's Basic() ran between
// the installs and the close (`ByArith(Normalized, …, Scaled(c, eq))`):
// Basic() rewrites by the leaf's equations as the closer's mop-up does.
// Where another premise's equation respells the scaled one on the way —
// `p + q = (u·v)·w` beside the scaled `((u·v)·w)·t = 1` — the congruence
// put back is that of the equation as the leaf then spells it,
// `c·((p + q)·t) = c·1`.
func TestByArith_ScaledPremiseUnderNormalized(t *testing.T) {
	e := byArithEngine(t)
	ctx := context.Background()
	rows := []struct {
		name, stmt string
		strips     []string
		others     []string
		scaled, c  string
	}{
		{"the equation as installed",
			"∀F:field_ops(A). ∀u v w:A. field_on(F) ⇒ u ∈ F.carrier ∧ v ∈ F.carrier ∧ w ∈ F.carrier ⇒ " +
				"F.mul(u, v) = F.one ⇒ F.mul(v, F.mul(w, u)) = w",
			[]string{"strip_quant", "strip_imp", "strip_imp", "strip_imp"},
			[]string{"field_on(", "u₀ ∈ field_carrier"}, "= field_one", "w₀"},
		{"the equation respelled by another premise",
			"∀F:field_ops(A). ∀u v w t p q c:A. field_on(F) ⇒ " +
				"u ∈ F.carrier ∧ v ∈ F.carrier ∧ w ∈ F.carrier ∧ t ∈ F.carrier ∧ p ∈ F.carrier ∧ q ∈ F.carrier ∧ c ∈ F.carrier ⇒ " +
				"F.add(p, q) = F.mul(F.mul(u, v), w) ⇒ F.mul(F.mul(F.mul(u, v), w), t) = F.one ⇒ " +
				"F.mul(F.mul(t, F.mul(F.mul(u, v), w)), c) = c",
			[]string{"strip_quant", "strip_imp", "strip_imp", "strip_imp", "strip_imp"},
			[]string{"field_on(", "u₀ ∈ field_carrier", "field_add(F₀, p₀, q₀) = "}, "= field_one", "c₀"},
	}
	for _, r := range rows {
		for _, normalized := range []bool{false, true} {
			name := r.name
			if normalized {
				name += ", Normalized"
			}
			t.Run(name, func(t *testing.T) {
				sid, gid := scaledGoal(t, e, r.stmt, r.strips...)
				var hyps []ByHypSpec
				for _, sub := range r.others {
					hyps = append(hyps, ByHypSpec{HypIndex: byHypContaining(t, e, sid, gid, sub)})
				}
				hyps = append(hyps, ByHypSpec{HypIndex: byHypContaining(t, e, sid, gid, r.scaled), Coefficient: r.c})
				req := TacticReq{Type: "by", Arith: true, ByHyps: hyps}
				if normalized {
					req.ByShape = &ByShapeReq{Normalized: true}
				}
				res, err := e.ApplyStep(ctx, sid, &ApplyStepRequest{GoalID: gid, Tactic: req})
				require.NoError(t, err)
				require.Equal(t, "close", res.Effect, "the scaled premise did not close: %+v", res.Diagnostics)
			})
		}
	}
}

// TestByArith_ScaledPremise_Members: the two readings above as a chapter
// writes them. Each session close is emitted as a Go member, compiled
// and replayed: a scaled guarded instance listed beside the fact that
// states its guard, `ByArith(xIn, Scaled(e, At(law, x)))`; and a scaled
// equation beside a guarded instance the closer resolves before it can
// decide the goal, whose mop-up rewrites the congruence
// `e·(p + q + r) = e·(b·c)` by `p + q + r = b·c` on the way.
func TestByArith_ScaledPremise_Members(t *testing.T) {
	installTestNatBundle()
	installTestRealBundle()
	rows := []struct {
		name, stmt  string
		strips      int
		hyps        func(at func(prefix string) *int) []ByHypSpec
		pkg, member string
		spelled     string
	}{
		{"a scaled guarded instance",
			"∀s:set(real). ∀g:real→real. ∀q b c e x:real. (∀y:real. y ∈ s ⇒ g(y) + q = b * c) ⇒ x ∈ s ⇒ " +
				"e * g(x) + e * q = e * (b * c)",
			2,
			func(at func(string) *int) []ByHypSpec {
				return []ByHypSpec{
					{HypIndex: at("x₀ ∈ s₀")},
					{HypIndex: at("∀"), Terms: []string{"x₀"}, Coefficient: "e₀"},
				}
			},
			"zzscaledguarded", "ZzScaledGuarded", "Scaled(e, At("},
		{"a scaled equation beside an instance the closer resolves first",
			"∀s:set(real). ∀g:real→real. ∀p q r b c e x:real. (∀y:real. y ∈ s ⇒ g(y) = e * (b * c) + &1) ⇒ x ∈ s ⇒ " +
				"p + q + r = b * c ⇒ e * p + e * q + e * r + &1 = g(x)",
			3,
			func(at func(string) *int) []ByHypSpec {
				return []ByHypSpec{
					{HypIndex: at("x₀ ∈ s₀")},
					{HypIndex: at("∀"), Terms: []string{"x₀"}},
					{HypIndex: at("((p₀ + q₀) + r₀) ="), Coefficient: "e₀"},
				}
			},
			"zzscaledkept", "ZzScaledKept", "Scaled(e, "},
	}
	for _, r := range rows {
		t.Run(r.name, func(t *testing.T) {
			e, s := boundSession(t, "real/real_field")
			addTextGoal(t, s, r.stmt)
			applyOnSoleGoal(t, e, s.ID, TacticReq{Type: "strip_quant"})
			for range r.strips {
				applyOnSoleGoal(t, e, s.ID, TacticReq{Type: "strip_imp"})
			}
			at := func(prefix string) *int { return hypAt(t, e, s, sole, prefix) }
			res := applyOnSoleGoal(t, e, s.ID, TacticReq{Type: "by", Arith: true, ByHyps: r.hyps(at)})
			require.Equal(t, "close", res.Effect, "the scaled premise did not close: %+v", res.Diagnostics)
			src := emitInto(t, e, s, r.pkg, r.member)
			require.Contains(t, src, r.spelled, "--- source: ---\n%s", src)
			replayEmitted(t, r.pkg, r.member, src)
		})
	}
}
