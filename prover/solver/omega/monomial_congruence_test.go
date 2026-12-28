package omega

import (
	"slices"
	"testing"

	"github.com/euc-ai/xugo/ext"
	"github.com/euc-ai/xugo/ext/prop"
)

// TestMonomialCongruence_Decides: an equation holds at every monomial a
// product of its own divides, whatever its other side — a monomial, a
// number, a sum — at each number carrier, and at none it does not divide.
func TestMonomialCongruence_Decides(t *testing.T) {
	installTestBundle(t)
	defer installExpTestBundle(t, true)()
	a, b, c, d := numVar("a"), numVar("b"), numVar("c"), numVar("d")
	closes := func(w *prop.PropWrapper) bool { return w != nil && prop.Rhs(w).Equals(prop.T) }

	x, y, p, q, r := rr("x"), rr("y"), rr("p"), rr("q"), rr("r")
	law := eqT(realPowT(x, c), realStarT(realPowT(x, a), realPowT(x, b)))
	unit := eqT(realStarT(q, q), realLit(1))
	for _, row := range []struct {
		name string
		hyps []Term
		goal Term
	}{
		{"times a cofactor", []Term{law},
			eqT(realStarT(realStarT(y, realPowT(x, a)), realPowT(x, b)), realStarT(y, realPowT(x, c)))},
		{"times a power of its own base", []Term{law},
			eqT(realStarT(realStarT(realPowT(x, a), realPowT(x, d)), realPowT(x, b)), realStarT(realPowT(x, c), realPowT(x, d)))},
		{"a product that equals an atom", []Term{eqT(p, realStarT(q, r))},
			eqT(realStarT(realStarT(y, q), r), realStarT(y, p))},
		{"two equations, one after the other",
			[]Term{law, eqT(realPowT(x, d), realStarT(realPowT(x, c), realPowT(x, b)))},
			eqT(realStarT(realStarT(realPowT(x, a), realPowT(x, b)), realPowT(x, b)), realPowT(x, d))},
		{"under an ordering", []Term{law, realLeT(realStarT(y, realPowT(x, c)), p)},
			realLeT(realStarT(realStarT(y, realPowT(x, a)), realPowT(x, b)), p)},
		{"a product that equals a number", []Term{unit},
			eqT(realStarT(realStarT(q, y), realNegT(q)), realNegT(y))},
		{"stated as a product, met as a power", []Term{unit},
			eqT(y, realStarT(realPowT(q, Numeral(2)), y))},
		{"stated as a power, met as a product", []Term{eqT(realPowT(q, Numeral(2)), realLit(1))},
			eqT(realStarT(realStarT(q, y), q), y)},
		{"a product inside a higher power", []Term{unit},
			eqT(realStarT(realPowT(q, Numeral(3)), y), realStarT(q, y))},
		{"a product that equals a sum", []Term{eqT(realStarT(q, q), realPlusT(r, realLit(1)))},
			eqT(realStarT(realStarT(q, y), q), realPlusT(realStarT(r, y), y))},
		{"a product of two bases", []Term{eqT(realStarT(q, r), realLit(1))},
			eqT(realStarT(realStarT(r, y), q), y)},
		{"a product that equals a number, under an ordering", []Term{unit, realLeT(y, p)},
			realLeT(realStarT(realStarT(q, y), q), p)},
	} {
		if !closes(RealArithDecideWithHyps(row.hyps)(row.goal)) {
			t.Errorf("ℝ %s: declined %v under %v", row.name, row.goal, row.hyps)
		}
	}
	if closes(RealArithDecideWithHyps([]Term{law})(eqT(realStarT(y, realPowT(x, a)), realStarT(y, realPowT(x, c))))) {
		t.Error("ℝ: an equation was read at a monomial neither of its sides divides")
	}

	k := numVar("k")
	natLaw := eqT(expT(k, c), star(expT(k, a), expT(k, b)))
	natGoal := eqT(star(star(expT(k, a), expT(k, d)), expT(k, b)), star(expT(k, c), expT(k, d)))
	if !closes(ArithDecideWithHyps([]Term{natLaw})(natGoal)) {
		t.Errorf("ℕ: declined %v under %v", natGoal, natLaw)
	}
	natUnit := eqT(star(k, k), Numeral(1))
	natAt := eqT(star(star(k, d), k), d)
	if !closes(ArithDecideWithHyps([]Term{natUnit})(natAt)) {
		t.Errorf("ℕ: declined %v under %v", natAt, natUnit)
	}

	u := intVar("u")
	intLaw := eqT(intPowT(u, c), intStarT(intPowT(u, a), intPowT(u, b)))
	intGoal := eqT(intStarT(intStarT(intPowT(u, a), intPowT(u, d)), intPowT(u, b)), intStarT(intPowT(u, c), intPowT(u, d)))
	if !closes(IntArithDecideWithHyps([]Term{intLaw})(intGoal)) {
		t.Errorf("ℤ: declined %v under %v", intGoal, intLaw)
	}
	w := intVar("w")
	intUnit := eqT(intStarT(u, u), intLit(1))
	intAt := eqT(intStarT(intStarT(u, w), u), w)
	if !closes(IntArithDecideWithHyps([]Term{intUnit})(intAt)) {
		t.Errorf("ℤ: declined %v under %v", intAt, intUnit)
	}
}

// TestMonomialCongruence_Rows: a row is its equation with both sides times
// the cofactor, resting on the equation alone; a set with no equation that
// holds a product, or none a product of which divides a monomial of the
// set, is given none, and no set more than the cap.
func TestMonomialCongruence_Rows(t *testing.T) {
	installTestBundle(t)
	defer installExpTestBundle(t, true)()
	a, b, c := numVar("a"), numVar("b"), numVar("c")
	x, y, z := rr("x"), rr("y"), rr("z")
	law := eqT(realPowT(x, c), realStarT(realPowT(x, a), realPowT(x, b)))
	equation := LinConstraint{Lhs: realPowT(x, c), Rhs: realStarT(realPowT(x, a), realPowT(x, b)), Op: opEQ}
	bound := LinConstraint{Lhs: realStarT(y, realPowT(x, plus(a, b))), Rhs: z, Op: opLE}

	rows := realRing.monomialCongruences([]LinConstraint{equation, bound})
	if len(rows) != 1 {
		t.Fatalf("%d rows for one equation and one monomial a product of it divides", len(rows))
	}
	row := rows[0]
	if row.Op != opEQ || !row.Lhs.AlphaEquals(realStarT(equation.Lhs, y)) || !row.Rhs.AlphaEquals(realStarT(equation.Rhs, y)) {
		t.Errorf("the row reads %v = %v, want the equation's sides times %v", row.Lhs, row.Rhs, y)
	}
	if at, _ := realDomain.productsOf(row); !slices.ContainsFunc(at, realDomain.atomsOf([]LinConstraint{bound})[0].AlphaEquals) {
		t.Errorf("the row is not read at the monomial of %v: its products are %v", bound.Lhs, at)
	}
	if !row.HypProof.Conclusion().AlphaEquals(eqT(row.Lhs, row.Rhs)) {
		t.Errorf("the row's proof concludes %v", row.HypProof.Conclusion())
	}
	for _, h := range row.HypProof.Hyps() {
		if !h.AlphaEquals(law) {
			t.Errorf("the row rests on %v", h)
		}
	}

	if rows := realRing.monomialCongruences([]LinConstraint{bound}); rows != nil {
		t.Errorf("%d rows with no equation", len(rows))
	}
	apart := LinConstraint{Lhs: realStarT(y, realPowT(x, a)), Rhs: z, Op: opLE}
	if rows := realRing.monomialCongruences([]LinConstraint{equation, apart}); rows != nil {
		t.Errorf("%d rows at a monomial no product of the equation divides", len(rows))
	}
	// An equation of bare atoms holds no product, and is read nowhere.
	bare := LinConstraint{Lhs: y, Rhs: realPlusT(z, realLit(1)), Op: opEQ}
	if rows := realRing.monomialCongruences([]LinConstraint{bare, bound}); rows != nil {
		t.Errorf("%d rows from an equation of bare atoms", len(rows))
	}
	// An equation that feeds itself, `x ^ a = x ^ a * x ^ b`, is read again
	// at every monomial it brings, and stops at the cap.
	grows := LinConstraint{Lhs: realPowT(x, a), Rhs: realStarT(realPowT(x, a), realPowT(x, b)), Op: opEQ}
	if rows := realRing.monomialCongruences([]LinConstraint{grows, apart}); len(rows) != monomialCongruenceCap {
		t.Errorf("%d rows from an equation that feeds itself, want the cap %d", len(rows), monomialCongruenceCap)
	}
}

// castPowerBundle binds the bridges the cast basis reads a cast by, the
// power's among them, and the sign of a power of a nonnegative base.
func castPowerBundle(t *testing.T, withPower bool) {
	t.Helper()
	m, n, x := numVar("m"), numVar("n"), rr("x")
	ForAll := ext.ForAll
	bundle := &RealLemmaBundle{
		OfNumAdd:  prop.Assume(ForAll(m, n)(eqT(realOfNumT(plus(m, n)), realPlusT(realOfNumT(m), realOfNumT(n))))),
		OfNumMul:  prop.Assume(ForAll(m, n)(eqT(realOfNumT(star(m, n)), realStarT(realOfNumT(m), realOfNumT(n))))),
		PowNonneg: prop.Assume(ForAll(x, n)(imply(realLeT(realLit(0), x), realLeT(realLit(0), realPowT(x, n))))),
	}
	if withPower {
		bundle.OfNumPow = prop.Assume(ForAll(m, n)(eqT(realPowT(realOfNumT(m), n), realOfNumT(expT(m, n)))))
	}
	SetRealLemmaBundle(bundle)
	t.Cleanup(func() { SetRealLemmaBundle(nil) })
}

// TestCastBasis_Power: a cast of a power is read as the power of the cast,
// so a product of such casts and the cast of the product's power are one
// monomial, a cast of a square is the square of the cast, and the power
// keeps the sign the cast had; with the bridge unbound the cast is the
// one unknown it was.
func TestCastBasis_Power(t *testing.T) {
	installTestBundle(t)
	defer installExpTestBundle(t, true)()
	castPowerBundle(t, true)
	a, b, k, n := numVar("a"), numVar("b"), numVar("k"), numVar("n")
	x, y := rr("x"), rr("y")
	two := Numeral(2)
	cast := func(base, e Term) Term { return realOfNumT(expT(base, e)) }

	merged, ok1 := realDomain.linOf(cast(two, plus(a, b)))
	apart, ok2 := realDomain.linOf(realStarT(cast(two, a), cast(two, b)))
	if !ok1 || !ok2 || !sameLinForm(merged, apart) {
		t.Errorf("&(2^(a+b)) reads as %v and &(2^a)·&(2^b) as %v", realDomain.buildTerm(merged), realDomain.buildTerm(apart))
	}
	for name, eq := range map[string][2]Term{
		"casts of powers multiply": {realStarT(x, cast(two, plus(a, b))), realStarT(realStarT(x, cast(two, a)), cast(two, b))},
		"a cast of a square":       {cast(k, two), realStarT(realOfNumT(k), realOfNumT(k))},
		"a cast and the power":     {cast(k, n), realPowT(realOfNumT(k), n)},
	} {
		if _, ok := RealRingProveFull(eq[0], eq[1]); !ok {
			t.Errorf("%s: the ring declined %v = %v", name, eq[0], eq[1])
		}
	}
	scaled := realLeT(realStarT(y, cast(k, n)), cast(k, n))
	if w := RealArithDecideWithHyps([]Term{realLeT(y, realLit(1))})(scaled); w == nil || !prop.Rhs(w).Equals(prop.T) {
		t.Errorf("declined %v: a power over a cast lost the cast's sign", scaled)
	}

	castPowerBundle(t, false)
	if lf, ok := realDomain.linOf(cast(k, n)); !ok || !sameLinForm(lf, linAtom(cast(k, n))) {
		t.Errorf("with no bridge bound &(k^n) reads as %v", realDomain.buildTerm(lf))
	}
}

// TestInverseBasis_Power: the inverse of a power is the product of the
// inverses of the factors its exponent unrolls to, so a quotient by a
// power is a ring identity away from the quotients by those factors and is
// cleared by them; the inverse of a power that is one factor is the atom
// it was.
func TestInverseBasis_Power(t *testing.T) {
	installTestBundle(t)
	defer installExpTestBundle(t, true)()
	a, b, n := numVar("a"), numVar("b"), numVar("n")
	x := rr("x")
	one := realLit(1)
	for name, eq := range map[string][2]Term{
		"a sum of exponents": {realInvT(realPowT(x, plus(a, b))), realStarT(realInvT(realPowT(x, a)), realInvT(realPowT(x, b)))},
		"a square":           {realInvT(realPowT(x, Numeral(2))), realStarT(realInvT(x), realInvT(x))},
		"the step":           {realInvT(realPowT(x, plus(n, Numeral(1)))), realStarT(realInvT(x), realInvT(realPowT(x, n)))},
		"two quotients": {realDivT(one, realPowT(x, plus(a, b))),
			realStarT(realDivT(one, realPowT(x, a)), realDivT(one, realPowT(x, b)))},
	} {
		if _, ok := RealRingProveFull(eq[0], eq[1]); !ok {
			t.Errorf("%s: the ring declined %v = %v", name, eq[0], eq[1])
		}
	}
	hyps := []Term{realLtT(realLit(0), realPowT(x, a)), realLeT(realLit(2), realPowT(x, b))}
	goal := realLeT(realDivT(one, realPowT(x, plus(a, b))), realDivT(one, realPowT(x, a)))
	if w := RealArithDecideWithHyps(hyps)(goal); w == nil || !prop.Rhs(w).Equals(prop.T) {
		t.Errorf("declined %v under %v", goal, hyps)
	}
	single := realInvT(realPowT(x, n))
	if lf, ok := realDomain.linOf(single); !ok || !sameLinForm(lf, linAtom(single)) {
		t.Errorf("the inverse of one factor reads as %v", realDomain.buildTerm(lf))
	}
	if _, ok := realDomain.inverseProduct(single); ok {
		t.Error("the inverse of one factor in its own spelling was respelled")
	}
	if slices.ContainsFunc([]*Domain{natDomain, intDomain}, func(d *Domain) bool { return d.inverseOfPower }) {
		t.Error("a domain with no inverse reads the inverse of a power")
	}
}
