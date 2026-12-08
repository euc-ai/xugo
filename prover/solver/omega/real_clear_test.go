package omega

// Clearing a divisor (real_clear.go): a comparison that holds a quotient is
// read multiplied through by the divisor, on the divisor's sign, wherever
// the quotient stands in it and on whichever side of the turnstile the
// comparison stands.

import (
	"strings"
	"testing"

	"github.com/euc-ai/xugo/ext"
	"github.com/euc-ai/xugo/ext/dsl"
)

type clearRow struct {
	name string
	hyps []Term
	goal Term
}

func runClearRows(t *testing.T, rows []clearRow) {
	t.Helper()
	for _, r := range rows {
		t.Run(r.name, func(t *testing.T) {
			if !realDecides(t, r.hyps, r.goal) {
				t.Errorf("declined %v under %v", r.goal, r.hyps)
			}
		})
	}
}

// TestRealClear_QuotientInTheGoal: the quotient is a factor, a summand or a
// whole side of the goal, and the divisor's sign is the context's.
func TestRealClear_QuotientInTheGoal(t *testing.T) {
	installTestBundle(t)
	// The divisor a cast: `&0 < &P ∧ &8 * B < &P * d ⊢ &4 * (&2 * B / &P) < d`.
	P := realOfNumT(ext.Var(ext.TermName("P"), dsl.NumType))
	B, d := rr("B"), rr("d")
	four, two, eight := realLit(4), realLit(2), realLit(8)
	castGoal := realLtT(realStarT(four, realDivT(realStarT(two, B), P)), d)
	castHyps := []Term{
		realLtT(realLit(0), B), realLtT(realLit(0), d), realLtT(realLit(0), P),
		realLtT(realStarT(eight, B), realStarT(P, d)),
	}
	runClearRows(t, []clearRow{
		{"a scaled quotient under a cast divisor", castHyps, castGoal},
		{"a scaled quotient",
			[]Term{pb("&0 < B"), pb("&0 < d"), pb("&0 < p"), pb("&8 * B < p * d")}, pb("&4 * (&2 * B / p) < d")},
		{"the quotient a factor", []Term{pb("&0 < v"), pb("&2 * a <= b * v")}, pb("&2 * (a / v) <= b")},
		{"the quotient a summand", []Term{pb("&0 < v"), pb("a + c * v <= b * v")}, pb("a / v + c <= b")},
		{"the quotient a whole side", []Term{pb("&0 < v"), pb("a <= b * v")}, pb("a / v <= b")},
		{"a quotient on each side", []Term{pb("&0 < v"), pb("a <= b + c * v")}, pb("a / v <= b / v + c")},
		{"a negative divisor turns the comparison", []Term{pb("v < &0"), pb("b * v <= &2 * a")}, pb("&2 * (a / v) <= b")},
		{"two divisors",
			[]Term{pb("&0 < v"), pb("&0 < w"), pb("a * w + c * v <= b * v * w")}, pb("a / v + c / w <= b")},
		{"a divisor that is a product",
			[]Term{pb("&0 < a"), pb("&0 < b"), pb("a * b * x <= c")}, pb("x <= c * (&1 / a) * (&1 / b)")},
		{"a divisor twice", []Term{pb("&0 < v"), pb("a <= b * v * v")}, pb("a / v / v <= b")},
		{"a difference for a divisor", []Term{pb("c < x"), pb("a <= p * (x - c)")}, pb("&2 * (a / (x - c)) <= &2 * p")},
		{"a subtraction in the numerator", []Term{pb("&0 < v"), pb("f - p <= q * v")}, pb("(f - p) / v <= q")},
		{"a subtraction beside the quotient", []Term{pb("&0 < v"), pb("a <= (p - q) * v")}, pb("a / v <= p - q")},
		{"an inverse standing alone", []Term{pb("&0 < K"), pb("&1 < K * e")}, realLtT(realInvT(rr("K")), rr("e"))},
	})
}

// TestRealClear_QuotientInAHypothesis: the same quotient, the comparison
// that holds it a hypothesis.
func TestRealClear_QuotientInAHypothesis(t *testing.T) {
	installTestBundle(t)
	runClearRows(t, []clearRow{
		{"the quotient a whole side", []Term{pb("&0 < v"), pb("a / v <= b")}, pb("a <= b * v")},
		{"the quotient a factor", []Term{pb("&0 < v"), pb("&2 * (a / v) <= b")}, pb("&2 * a <= b * v")},
		{"the quotient a summand", []Term{pb("&0 < v"), pb("a / v + c <= b")}, pb("a + c * v <= b * v")},
		{"strict", []Term{pb("&0 < v"), pb("a / v < b")}, pb("a < b * v")},
		{"a negative divisor turns the comparison", []Term{pb("v < &0"), pb("a / v <= b")}, pb("b * v <= a")},
		{"two divisors",
			[]Term{pb("&0 < v"), pb("&0 < w"), pb("a / v + c / w <= b")}, pb("a * w + c * v <= b * v * w")},
		{"a quotient in the hypothesis and another in the goal",
			[]Term{pb("&0 < e"), pb("&0 < K"), realLtT(realInvT(rr("e")), rr("K"))}, realLtT(realInvT(rr("K")), rr("e"))},
		{"a difference for a divisor", []Term{pb("c < x"), pb("(f - p) / (x - c) <= q")}, pb("f - p <= q * (x - c)")},
	})
}

// TestRealClear_Equations: an equation is multiplied through on weaker
// evidence, that the divisor is not zero.
func TestRealClear_Equations(t *testing.T) {
	installTestBundle(t)
	runClearRows(t, []clearRow{
		{"the goal's quotient a whole side", []Term{pb("~(v = &0)"), pb("a = b * v")}, pb("a / v = b")},
		{"the goal's quotient a factor", []Term{pb("~(v = &0)"), pb("&2 * a = b * v")}, pb("&2 * (a / v) = b")},
		{"a subtraction in the goal's numerator",
			[]Term{pb("~(x = c)"), pb("f - p = q * (x - c)")}, pb("q = (f - p) / (x - c)")},
		{"the hypothesis's quotient", []Term{pb("~(v = &0)"), pb("a / v = b")}, pb("a = b * v")},
		{"the hypothesis's quotient a summand", []Term{pb("~(v = &0)"), pb("a / v + c = b")}, pb("a + c * v = b * v")},
		{"a difference quotient", []Term{pb("~(x = c)"), pb("(f - p) / (x - c) = q")}, pb("f - p = q * (x - c)")},
		{"an equation hypothesis toward an ordering", []Term{pb("~(v = &0)"), pb("a / v = b"), pb("b * v <= c")}, pb("a <= c")},
	})
}

// TestRealClear_AFactLikeAnyPremise: the cleared comparison is a hypothesis
// of the refutation, so the products pass multiplies it, a split's branch
// reads it at its pin, and a divisor's own quotient cancels in it.
func TestRealClear_AFactLikeAnyPremise(t *testing.T) {
	installTestBundle(t)
	// |a − a| < r / (&n + &1): the divisor's sign is the cast's, and the
	// branch's pin meets the cleared comparison through it.
	castDivisor := realPlusT(realOfNumT(ext.Var(ext.TermName("n"), dsl.NumType)), realLit(1))
	runClearRows(t, []clearRow{
		{"a quotient by a divisor past one", []Term{pb("&0 < v"), pb("&0 <= x"), pb("&1 <= v")}, pb("x / v <= x")},
		{"the same quotient in a hypothesis",
			[]Term{pb("&0 < v"), pb("&0 <= x"), pb("&1 <= v"), pb("y <= x / v")}, pb("y <= x")},
		{"squares over one divisor", []Term{pb("&0 < v"), pb("&0 <= a"), pb("a <= b")}, pb("a * a / v <= b * b / v")},
		{"a cleared hypothesis times another",
			[]Term{pb("&0 < v"), pb("a / v <= b"), pb("&0 <= c")}, pb("a * c <= b * v * c")},
		{"a cleared equation times another divisor's sign",
			[]Term{pb("&0 < x"), pb("&0 < n"), pb("x * s + &1 <= R"), pb("s + R / n = S")},
			pb("S <= R * (&1 / n + &1 / x)")},
		{"a quotient inside the divisor",
			[]Term{pb("&0 < C"), pb("&0 < e")}, pb("(&3 * C) / (&1 + (&3 * C) / e) < e")},
		// black_scholes.BlackScholesTerminal: the goal divides by σ·s on
		// one side and by σ once more than it holds σ on the other, and is
		// scaled by σ·s and no further, where the scaled premise meets it.
		{"an equation scaled as far as it divides",
			[]Term{pb("k * real_pow(s, 2) = k * u"), pb("&0 < g * s")},
			pb("(k * u) / (g * s) = (k / real_pow(g, 2)) * (g * s)")},
		{"an operator beside the quotient, the divisor's sign derived",
			[]Term{pb("&0 < r")},
			realLtT(realAbsT(realSubT(rr("a"), rr("a"))), realDivT(rr("r"), castDivisor))},
	})
}

// TestRealClear_DivisorsAndEvidence crosses the divisors a quotient is
// written over, each with a form of the evidence the hypotheses may hold
// for it, with the places a quotient stands in a comparison: every pair
// closes. Z stands for the divisor; a premise that holds it is written for
// a positive divisor and turned for a negative one.
func TestRealClear_DivisorsAndEvidence(t *testing.T) {
	installTestBundle(t)
	type divisor struct {
		z        string
		evidence []string
		negative bool
		nonzero  bool // the evidence is only that the divisor is not zero
	}
	divisors := []divisor{
		{z: "v", evidence: []string{"&0 < v"}},
		{z: "v", evidence: []string{"v < &0"}, negative: true},
		{z: "v", evidence: []string{"&1 <= v"}},
		{z: "v", evidence: []string{"~(v = &0)"}, nonzero: true},
		{z: "(g * s)", evidence: []string{"&0 < g * s"}},
		{z: "(g * s)", evidence: []string{"&0 < s * g"}},
		{z: "(g * s)", evidence: []string{"&0 < g", "&0 < s"}},
		{z: "(g * s)", evidence: []string{"g < &0", "&0 < s"}, negative: true},
		{z: "(g * s)", evidence: []string{"g < &0", "s < &0"}},
		{z: "(g * s)", evidence: []string{"g * s < &0"}, negative: true},
		{z: "(g * s)", evidence: []string{"&1 <= g * s"}},
		{z: "(g * s)", evidence: []string{"~(g = &0)", "~(s = &0)"}, nonzero: true},
		{z: "(g * s)", evidence: []string{"~(g * s = &0)"}, nonzero: true},
		{z: "(v + w)", evidence: []string{"&0 < v", "&0 <= w"}},
		{z: "(v + w)", evidence: []string{"&0 < v + w"}},
		{z: "(x - c)", evidence: []string{"c < x"}},
		{z: "(x - c)", evidence: []string{"x < c"}, negative: true},
		{z: "(x - c)", evidence: []string{"~(x = c)"}, nonzero: true},
		{z: "real_pow(v, 2)", evidence: []string{"&0 < v"}},
		{z: "real_pow(v, 2)", evidence: []string{"v < &0"}},
		{z: "real_pow(v, 2)", evidence: []string{"~(v = &0)"}},
		{z: "(v * v)", evidence: []string{"~(v = &0)"}},
		{z: "(&2 * v)", evidence: []string{"&0 < v"}},
		{z: "(v * &3)", evidence: []string{"&0 < v"}},
		{z: "(p / q)", evidence: []string{"&0 < p", "&0 < q"}},
		{z: "(g * s * w)", evidence: []string{"&0 < g", "&0 < s", "&0 < w"}},
		{z: "(g * s * w)", evidence: []string{"&0 < g * s", "&0 < w"}},
		{z: "(g * s * w)", evidence: []string{"&0 < g * s * w"}},
		{z: "(g * (s + w))", evidence: []string{"&0 < g", "&0 < s", "&0 < w"}},
		{z: "(v + &1)", evidence: []string{"&0 <= v"}},
	}
	type standing struct {
		name     string
		goal     string
		premises []string
		ordering bool // needs the divisor's sign
		positive bool // stated for a positive divisor only
	}
	standings := []standing{
		{name: "the quotient on the left, ≤", goal: "a / Z <= b", premises: []string{"a <= b * Z"}, ordering: true},
		{name: "the quotient on the left, <", goal: "a / Z < b", premises: []string{"a < b * Z"}, ordering: true},
		{name: "the quotient on the right, ≤", goal: "b <= a / Z", premises: []string{"b * Z <= a"}, ordering: true},
		{name: "the quotient on the right, <", goal: "b < a / Z", premises: []string{"b * Z < a"}, ordering: true},
		{name: "the quotient on the left, =", goal: "a / Z = b", premises: []string{"a = b * Z"}},
		{name: "the quotient on the right, =", goal: "b = a / Z", premises: []string{"a = b * Z"}},
		{name: "the premise spelled Z * b", goal: "a / Z <= b", premises: []string{"a <= Z * b"}, ordering: true},
		{name: "the numerator a sum", goal: "(a + c) / Z <= b", premises: []string{"a + c <= b * Z"}, ordering: true},
		{name: "the numerator a difference", goal: "(a - c) / Z <= b", premises: []string{"a - c <= b * Z"}, ordering: true},
		{name: "the other side a sum", goal: "a / Z <= b + c", premises: []string{"a <= (b + c) * Z"}, ordering: true},
		{name: "the other side a difference", goal: "a / Z <= b - c", premises: []string{"a <= (b - c) * Z"}, ordering: true},
		{name: "the other side a product", goal: "a / Z <= b * c", premises: []string{"a <= b * c * Z"}, ordering: true},
		{name: "a stronger premise", goal: "a / Z < b", premises: []string{"a + &1 <= b * Z"}, ordering: true, positive: true},
		{name: "the numerator holds the divisor", goal: "(a * Z) / Z <= b", premises: []string{"a <= b"}, ordering: true},
		{name: "the numerator holds the divisor, =", goal: "(a * Z) / Z = a"},
		{name: "both sides over the divisor", goal: "a / Z <= b / Z", premises: []string{"a <= b"}, ordering: true, positive: true},
		{name: "both sides over the divisor, =", goal: "a / Z = b / Z", premises: []string{"a = b"}},
		{name: "the sign of the quotient", goal: "&0 < a / Z", premises: []string{"&0 < a"}, ordering: true, positive: true},
		{name: "the weak sign of the quotient", goal: "&0 <= a / Z", premises: []string{"&0 <= a"}, ordering: true, positive: true},
		{name: "the quotient against one", goal: "a / Z <= &1", premises: []string{"a <= Z"}, ordering: true, positive: true},
		{name: "the quotient against one, =", goal: "a / Z = &1", premises: []string{"a = Z"}},
		{name: "the divisor on both sides of an equation", goal: "a / Z = b * Z", premises: []string{"a = b * Z * Z"}},
		{name: "squares over the divisor", goal: "a * a / Z <= b * b / Z", premises: []string{"&0 <= a", "a <= b"}, ordering: true, positive: true},
		{name: "a factor in front of the quotient", goal: "&2 * (a / Z) <= b", premises: []string{"&2 * a <= b * Z"}, ordering: true},
		{name: "a summand beside the quotient", goal: "a / Z + c <= b", premises: []string{"a + c * Z <= b * Z"}, ordering: true},
		{name: "the quotient in a hypothesis", goal: "a <= b * Z", premises: []string{"a / Z <= b"}, ordering: true},
		{name: "the quotient in a hypothesis, =", goal: "a = b * Z", premises: []string{"a / Z = b"}},
	}
	turned := func(premise string) string {
		for _, op := range []string{" <= ", " < "} {
			if l, r, ok := strings.Cut(premise, op); ok {
				return r + op + l
			}
		}
		return premise
	}
	for _, d := range divisors {
		for _, st := range standings {
			if d.nonzero && st.ordering || d.negative && st.positive {
				continue
			}
			var hyps []Term
			for _, e := range d.evidence {
				hyps = append(hyps, pb(e))
			}
			for _, premise := range st.premises {
				holdsDivisor := strings.Contains(premise, "Z")
				premise = strings.ReplaceAll(premise, "Z", d.z)
				if d.negative && holdsDivisor {
					premise = turned(premise)
				}
				hyps = append(hyps, pb(premise))
			}
			goal := pb(strings.ReplaceAll(st.goal, "Z", d.z))
			if !realDecides(t, hyps, goal) {
				t.Errorf("divisor %s on %v, %s: declined %v under %v", d.z, d.evidence, st.name, goal, hyps)
			}
		}
	}
}

// TestRealClear_NeedsItsEvidence: nothing is multiplied through without the
// divisor's sign, an ordering is not on evidence that the divisor is only
// nonzero, and a bound the cleared rows do not give is declined.
func TestRealClear_NeedsItsEvidence(t *testing.T) {
	installTestBundle(t)
	declines := []clearRow{
		{"no sign", []Term{pb("a <= b * v")}, pb("a / v <= b")},
		{"no sign for a product divisor", []Term{pb("a <= b * (g * s)")}, pb("a / (g * s) <= b")},
		{"a weak sign for a product divisor", []Term{pb("&0 <= g * s"), pb("a <= b * (g * s)")}, pb("a / (g * s) <= b")},
		{"a sign for one factor of a product divisor", []Term{pb("&0 < g"), pb("a <= b * (g * s)")}, pb("a / (g * s) <= b")},
		{"a weak sign", []Term{pb("&0 <= v"), pb("a <= b * v")}, pb("a / v <= b")},
		{"an ordering on a nonzero divisor", []Term{pb("~(v = &0)"), pb("a <= b * v")}, pb("a / v <= b")},
		{"an ordering in a hypothesis on a nonzero divisor", []Term{pb("~(v = &0)"), pb("a / v <= b")}, pb("a <= b * v")},
		{"the wrong direction", []Term{pb("v < &0"), pb("a <= b * v")}, pb("a / v <= b")},
		{"a bound the hypothesis does not give", []Term{pb("&0 < v"), pb("&2 * a <= b * v")}, pb("&3 * (a / v) <= b")},
		{"an equation with no evidence", []Term{pb("a = b * v")}, pb("a / v = b")},
	}
	for _, r := range declines {
		t.Run(r.name, func(t *testing.T) {
			if realDecides(t, r.hyps, r.goal) {
				t.Errorf("closed %v under %v", r.goal, r.hyps)
			}
		})
	}
}
