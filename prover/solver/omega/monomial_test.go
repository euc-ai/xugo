package omega

// A monomial's factors with their exponents (monomial.go): the normal
// spelling, the product of two monomials, a power read at a literal
// exponent of any size and at a symbolic one, the model and the proof
// agreeing on each, and the factor readers' unrolled view.

import (
	"math/big"
	"slices"
	"testing"

	"github.com/euc-ai/xugo/ext"
	"github.com/euc-ai/xugo/ext/prop"
)

func natPow(base Term, c int64) Term { return expT(base, ext.MakeNumeral(big.NewInt(c))) }

// natProves reports whether the full ring proves l = r over num, and that
// the proof is of that equation.
func natProves(t *testing.T, l, r Term) bool {
	t.Helper()
	w, ok := RingProveFull(l, r)
	if !ok {
		return false
	}
	if !prop.Lhs(w).AlphaEquals(l) || !prop.Rhs(w).AlphaEquals(r) {
		t.Errorf("the ring's proof is of %v", w.Conclusion())
	}
	return true
}

// TestMonomial_NormalSpelling: a monomial is spelled with one factor for
// each base, sorted by base, the base alone at exponent one.
func TestMonomial_NormalSpelling(t *testing.T) {
	installTestBundle(t)
	defer installExpTestBundle(t, true)()
	a, b := numVar("a"), numVar("b")
	for _, r := range []struct {
		in   Term
		want Term
	}{
		{tn("a * a"), natPow(a, 2)},
		{tn("a * (b * a) * a"), star(natPow(a, 3), b)},
		{star(natPow(a, 2), natPow(a, 3)), natPow(a, 5)},
		{star(star(b, natPow(a, 100)), natPow(b, 49)), star(natPow(a, 100), natPow(b, 50))},
		{natPow(natPow(a, 10), 5), natPow(a, 50)},
		{natPow(star(a, b), 1000), star(natPow(a, 1000), natPow(b, 1000))},
		{natPow(a, 1), a},
	} {
		lf, ok := natDomain.linOf(r.in)
		if !ok || !sameLinForm(lf, linAtom(r.want)) {
			t.Errorf("%v is read as %v, want the monomial %v", r.in, natDomain.buildTerm(lf), r.want)
			continue
		}
		proved, w, ok := natRing.normalizeProof(r.in)
		if !ok || !sameLinForm(proved, lf) || !prop.Lhs(w).AlphaEquals(r.in) {
			t.Errorf("%v: the proof's form diverges from the model's", r.in)
		}
	}
	if lf, ok := natDomain.linOf(natPow(a, 0)); !ok || !sameLinForm(lf, linConst(integerOne)) {
		t.Error("a zeroth power is not read as one")
	}
}

// TestMonomial_LiteralExponents: products and powers of powers at
// exponents past any unfolding, over an atom, a product and a sum that is
// too large to expand and so stands as the base it is.
func TestMonomial_LiteralExponents(t *testing.T) {
	installTestBundle(t)
	defer installExpTestBundle(t, true)()
	p, q := numVar("P"), numVar("Q")
	sum := tn("M + n + 2")
	rows := []struct {
		name string
		l, r Term
	}{
		{"P^100·P^50", star(natPow(p, 100), natPow(p, 50)), natPow(p, 150)},
		{"(P^10)^5", natPow(natPow(p, 10), 5), natPow(p, 50)},
		{"P^20·P^13", star(natPow(p, 20), natPow(p, 13)), natPow(p, 33)},
		{"P^150·P^850", star(natPow(p, 150), natPow(p, 850)), natPow(p, 1000)},
		{"P·P^7·P^8", star(star(p, natPow(p, 7)), natPow(p, 8)), natPow(p, 16)},
		{"(P·Q)^300", natPow(star(p, q), 300), star(natPow(p, 300), natPow(q, 300))},
		{"a sum past the fuse, as a base", star(natPow(sum, 100), natPow(sum, 50)), natPow(sum, 150)},
		{"a power of that base's power", natPow(natPow(sum, 10), 5), natPow(sum, 50)},
		{"a sum within the fuse, expanded", natPow(tn("a + b"), 3),
			tn("a * a * a + 3 * (a * a * b) + 3 * (a * b * b) + b * b * b")},
		{"its square by squares", natPow(tn("a + b"), 8), star(natPow(tn("a + b"), 4), natPow(tn("a + b"), 4))},
		{"a literal base past the bound", star(natPow(Numeral(10), 600), natPow(Numeral(10), 400)), natPow(Numeral(10), 1000)},
		{"a literal power within the bound", star(natPow(Numeral(2), 20), natPow(Numeral(2), 20)), natPow(Numeral(2), 40)},
	}
	for _, r := range rows {
		t.Run(r.name, func(t *testing.T) {
			if !natProves(t, r.l, r.r) {
				t.Errorf("the ring declined %v = %v", r.l, r.r)
			}
		})
	}
	if natProves(t, natPow(p, 100), natPow(p, 101)) {
		t.Error("two powers of one base at different exponents were identified")
	}
}

// TestMonomial_SymbolicExponents: a power at a symbolic exponent is its
// base's factor under the exponent's normal form over num — exponents add
// under a product, multiply under a power, distribute over a product, and
// a literal base keeps the literal part of its exponent as a coefficient.
func TestMonomial_SymbolicExponents(t *testing.T) {
	installTestBundle(t)
	defer installExpTestBundle(t, true)()
	x, y, m, n := numVar("x"), numVar("y"), numVar("m"), numVar("n")
	two := Numeral(2)
	rows := []struct {
		name string
		l, r Term
	}{
		{"exponents equal by num's ring", expT(x, tn("n + 1 + 1")), expT(x, tn("n + 2"))},
		{"exponents commuted", expT(x, plus(m, n)), expT(x, plus(n, m))},
		{"the step law", star(x, expT(x, n)), expT(x, tn("n + 1"))},
		{"the step law at suc", star(x, expT(x, n)), expT(x, sucT(n))},
		{"the sum law", star(expT(x, m), expT(x, n)), expT(x, plus(m, n))},
		{"a literal base's step", star(two, expT(two, n)), expT(two, tn("n + 1"))},
		{"a literal base's literal part", expT(two, tn("n + 3")), star(Numeral(8), expT(two, n))},
		{"a power of a power", expT(expT(x, m), n), expT(x, star(m, n))},
		{"a power of a product", expT(star(x, y), n), star(expT(x, n), expT(y, n))},
		{"a power of a product of powers", expT(star(natPow(x, 2), y), n), star(expT(x, tn("2 * n")), expT(y, n))},
		{"a coefficient under a symbolic exponent", expT(tn("3 * x"), n), star(expT(Numeral(3), n), expT(x, n))},
		{"a sum's power times the sum", star(expT(tn("a + b"), n), expT(tn("a + b"), m)), expT(tn("a + b"), plus(n, m))},
	}
	for _, r := range rows {
		t.Run(r.name, func(t *testing.T) {
			if !natProves(t, r.l, r.r) {
				t.Errorf("the ring declined %v = %v", r.l, r.r)
			}
		})
	}
	if natProves(t, expT(x, n), expT(x, m)) {
		t.Error("two powers at different exponents were identified")
	}
	if natProves(t, expT(x, n), expT(y, n)) {
		t.Error("two powers of different bases were identified")
	}
}

// TestMonomial_RealAndIntTwins: the same readings over ℝ and ℤ; ℤ's bundle
// has no law of a product's power, and a product under a symbolic exponent
// stays the one factor it is there.
func TestMonomial_RealAndIntTwins(t *testing.T) {
	installTestBundle(t)
	n, m := numVar("n"), numVar("m")
	x, y := rr("x"), rr("y")
	for name, eq := range map[string][2]Term{
		"ℝ x^100·x^50":           {realStarT(realPowT(x, Numeral(100)), realPowT(x, Numeral(50))), realPowT(x, Numeral(150))},
		"ℝ x^20·x^13":            {realStarT(realPowT(x, Numeral(20)), realPowT(x, Numeral(13))), realPowT(x, Numeral(33))},
		"ℝ the step law":         {realStarT(x, realPowT(x, n)), realPowT(x, tn("n + 1"))},
		"ℝ the sum law":          {realStarT(realPowT(x, m), realPowT(x, n)), realPowT(x, plus(m, n))},
		"ℝ a power of a product": {realPowT(realStarT(x, y), n), realStarT(realPowT(x, n), realPowT(y, n))},
		"ℝ a power of a power":   {realPowT(realPowT(x, m), n), realPowT(x, star(m, n))},
	} {
		if _, ok := RealRingProveFull(eq[0], eq[1]); !ok {
			t.Errorf("%s: the ring declined %v = %v", name, eq[0], eq[1])
		}
	}
	u, w := intVar("u"), intVar("w")
	for name, eq := range map[string][2]Term{
		"ℤ u^100·u^50":         {intStarT(intPowT(u, Numeral(100)), intPowT(u, Numeral(50))), intPowT(u, Numeral(150))},
		"ℤ (u·w)^40":           {intPowT(intStarT(u, w), Numeral(40)), intStarT(intPowT(u, Numeral(40)), intPowT(w, Numeral(40)))},
		"ℤ the step law":       {intStarT(u, intPowT(u, n)), intPowT(u, tn("n + 1"))},
		"ℤ a power of a power": {intPowT(intPowT(u, m), n), intPowT(u, star(m, n))},
	} {
		if _, ok := IntRingProveFull(eq[0], eq[1]); !ok {
			t.Errorf("%s: the ring declined %v = %v", name, eq[0], eq[1])
		}
	}
	product := intPowT(intStarT(u, w), n)
	if lf, ok := intDomain.linOf(product); !ok || !sameLinForm(lf, linAtom(product)) {
		t.Errorf("ℤ: a product under a symbolic exponent is read as %v", intDomain.buildTerm(lf))
	}
}

// TestMonomial_ModelProofLockstep: the proof of a power proves the form
// the model reads, over the shapes the reading branches on.
func TestMonomial_ModelProofLockstep(t *testing.T) {
	installTestBundle(t)
	defer installExpTestBundle(t, true)()
	n, m := numVar("n"), numVar("m")
	bases := []Term{tn("x"), tn("x * y"), tn("3 * x"), tn("x * x * y"), tn("x + y"), tn("x + y + 1"), Numeral(0), Numeral(1), Numeral(7)}
	exponents := []Term{Numeral(0), Numeral(1), Numeral(2), Numeral(7), Numeral(33), Numeral(1000),
		n, tn("n + 1"), tn("2 * n + 5"), star(m, n), tn("n + m + 300")}
	for _, base := range bases {
		for _, e := range exponents {
			power := expT(base, e)
			model, ok := natDomain.linOf(power)
			if !ok {
				t.Errorf("linOf declined %v", power)
				continue
			}
			proved, w, ok := natRing.normalizeProof(power)
			if !ok || !sameLinForm(model, proved) {
				t.Errorf("%v: the model reads %v, the proof %v", power, natDomain.buildTerm(model), natDomain.buildTerm(proved))
				continue
			}
			if !prop.Lhs(w).AlphaEquals(power) || !prop.Rhs(w).AlphaEquals(natDomain.buildTerm(proved)) {
				t.Errorf("%v: the proof is of %v", power, w.Conclusion())
			}
			// The form is a fixpoint: its own term reads as it.
			if again, ok := natDomain.linOf(natDomain.buildTerm(model)); !ok || !sameLinForm(again, model) {
				t.Errorf("%v: its normal term reads as another form", power)
			}
		}
	}
}

// TestMonomial_UnrolledFactors: the factor readers' view of a monomial —
// each factor as often as its exponent says, a symbolic exponent summand
// by summand — and the way back.
func TestMonomial_UnrolledFactors(t *testing.T) {
	installTestBundle(t)
	x, y, n := numVar("x"), numVar("y"), numVar("n")
	spell := func(ts []Term) []string {
		out := make([]string, len(ts))
		for i, t := range ts {
			out[i] = ext.PrintTerm(t)
		}
		return out
	}
	rows := []struct {
		m    Term
		want []Term
	}{
		{star(natPow(x, 3), y), []Term{x, x, x, y}},
		{expT(x, tn("2 * n + 1")), []Term{x, expT(x, n), expT(x, n)}},
		{natPow(x, 1000), []Term{natPow(x, 1000)}},
		{star(natPow(x, 30), natPow(y, 30)), append(slices.Repeat([]Term{x}, 30), natPow(y, 30))},
	}
	for _, r := range rows {
		got := natDomain.flatFactors(r.m)
		if !slices.EqualFunc(got, r.want, Term.AlphaEquals) {
			t.Errorf("flatFactors(%v) = %v, want %v", r.m, spell(got), spell(r.want))
		}
		if back := natRing.monoProductOf(got); !back.AlphaEquals(r.m) {
			t.Errorf("monoProductOf(flatFactors(%v)) = %v", r.m, back)
		}
	}
}

// TestMonomial_ExponentsEqualUnderHypotheses: two monomials of one base
// whose exponents are equal only under the hypotheses are one unknown to
// the leaf's last reading (atom_arguments.go).
func TestMonomial_ExponentsEqualUnderHypotheses(t *testing.T) {
	installTestBundle(t)
	defer installExpTestBundle(t, true)()
	x, k, m, n := numVar("x"), numVar("k"), numVar("m"), numVar("n")
	hyps := []Term{le(m, n), le(n, m)} // m = n, by no equation the leaf states
	rows := []struct {
		name string
		goal Term
	}{
		{"two powers", eqT(expT(x, m), expT(x, n))},
		{"a product of two powers and a power", eqT(star(expT(x, m), expT(x, k)), expT(x, plus(n, k)))},
		{"under a coefficient and a second base", le(star(Numeral(3), star(expT(x, m), k)), star(Numeral(3), star(k, expT(x, n))))},
	}
	policy := ArithPolicy{Nat: true, Real: true, Int: true, Applications: true, Stop: t.Context()}
	for _, r := range rows {
		t.Run(r.name, func(t *testing.T) {
			ctx := NewArithCtxWithPolicy(hyps, policy, nil)
			leaf, from, to, ok := ctx.LeafAtomArguments(r.goal)
			if !ok || leaf.Concl == nil {
				t.Fatalf("the leaf spells no two monomials that are equal in %v", r.goal)
			}
			read := prop.Rhs(leaf.Concl)
			if w := ArithDecideWithHyps(hyps)(read); w == nil || !prop.Rhs(w).Equals(prop.T) {
				t.Errorf("read %v (rewrote %v to %v), which the decider does not close", read, from, to)
			}
			for _, h := range leaf.Concl.Hyps() {
				if !slices.ContainsFunc(hyps, h.AlphaEquals) {
					t.Errorf("the reading rests on %v", h)
				}
			}
		})
	}
	// Without the bounds the exponents are not equal, and nothing is read.
	ctx := NewArithCtxWithPolicy(nil, policy, nil)
	if _, _, _, ok := ctx.LeafAtomArguments(rows[0].goal); ok {
		t.Error("two powers were identified with nothing to decide their exponents equal")
	}
}
