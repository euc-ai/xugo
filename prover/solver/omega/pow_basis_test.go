package omega

// The pow basis (pow_basis.go, monomial.go powerOf, ring.go's mirrored
// branch): a `real_pow`/`int_pow`/`nat_pow` is read as the monomial it
// denotes, so a power and a written-out product are one unknown. These tests
// pin the two spellings meeting, the lockstep between the model and the
// proof, a symbolic exponent, a base that carries a subtraction, num's twin,
// and that the term itself is untouched so the pow handlers still see what
// the author wrote.

import (
	"slices"
	"testing"

	"github.com/euc-ai/xugo/ext"
	"github.com/euc-ai/xugo/ext/dsl"
	"github.com/euc-ai/xugo/ext/prop"
)

// TestPowBasis_SpellingsMeet: the two spellings of a square are one atom, in
// either direction, and the wave's own mixed-spelling leaf closes.
func TestPowBasis_SpellingsMeet(t *testing.T) {
	installTestBundle(t)
	rows := []struct {
		name string
		hyps []Term
		goal Term
	}{
		{"pow in the hypothesis, product in the goal",
			[]Term{pb("real_pow(x, 2) <= y")}, pb("x * x <= y")},
		{"product in the hypothesis, pow in the goal",
			[]Term{pb("x * x <= y")}, pb("real_pow(x, 2) <= y")},
		{"a cube expands too",
			[]Term{pb("real_pow(x, 3) <= y")}, pb("x * x * x <= y")},
		{"a power of a sum expands",
			[]Term{pb("real_pow(x + y, 2) <= z")}, pb("x * x + &2 * (x * y) + y * y <= z")},
		{"the SquareRootExists leaf, whose two facts were spelled differently",
			[]Term{pb("&0 < y"), pb("&0 <= x"), pb("real_pow(x, 2) <= y"), pb("&2 * x <= x * x + &1")},
			pb("x <= y + &1")},
	}
	for _, r := range rows {
		t.Run(r.name, func(t *testing.T) {
			if !realDecides(t, r.hyps, r.goal) {
				t.Errorf("declined %v under %v", r.goal, r.hyps)
			}
		})
	}
}

// TestPowBasis_SquareSignRow: an even power is an even monomial, so the sign
// rows (real_sign_rows.go) price it with no hypothesis — the two passes meet.
func TestPowBasis_SquareSignRow(t *testing.T) {
	installTestBundle(t)
	if !realDecides(t, []Term{pb("real_pow(x, 2) <= y")}, pb("&0 <= y")) {
		t.Error("an even power must carry its own nonnegativity into the rows")
	}
}

// TestPowBasis_SymbolicExponentIsOneFactor: a power at a symbolic exponent
// is its base under that exponent, one factor, and says nothing of the
// square; and a literal exponent past any unfolding is one factor as well.
func TestPowBasis_SymbolicExponentIsOneFactor(t *testing.T) {
	installTestBundle(t)
	n := ext.Var(ext.TermName("n"), dsl.NumType)
	power := realPowT(rr("x"), n)
	if realDecides(t, []Term{realLeT(power, rr("y"))}, pb("x * x <= y")) {
		t.Error("a symbolic exponent is not the square")
	}
	for _, p := range []Term{power, realPowT(rr("x"), Numeral(expUnfoldMax+1)), realPowT(rr("x"), Numeral(1000))} {
		lf, ok := realDomain.linOf(p)
		if !ok || !sameLinForm(lf, linAtom(p)) {
			t.Errorf("%v is read as %v, want the one factor it is", p, realDomain.buildTerm(lf))
		}
	}
}

// TestPowBasis_SubNegBaseIsItsProduct: a base carrying a subtraction or a
// negation is read as the same base in a written-out product is. linOf reads
// the power as the monomial of its factors, the base's difference one atom;
// the proof side proves that form; and the signed normalizer multiplies the
// power out to the polynomial it multiplies the product out to.
func TestPowBasis_SubNegBaseIsItsProduct(t *testing.T) {
	installTestBundle(t)
	for _, base := range []string{"x - w", "-x", "(x - w) * y", "x + (y - w)"} {
		b := rr(base)
		power, product := realPowT(b, Numeral(2)), realStarT(b, b)
		if _, _, ok := realDomain.readPower(power); !ok {
			t.Errorf("readPower declined real_pow(%s, 2)", base)
		}
		model, ok := realDomain.linOf(power)
		written, okWritten := realDomain.linOf(product)
		if !ok || !okWritten || !sameLinForm(model, written) {
			t.Errorf("real_pow(%s, 2) read as %v, its product as %v", base,
				realDomain.buildTerm(model), realDomain.buildTerm(written))
		}
		proved, w, ok := realRing.normalizeProof(power)
		if !ok || !sameLinForm(model, proved) || !prop.Lhs(w).AlphaEquals(power) {
			t.Errorf("real_pow(%s, 2): the proof form diverges from the model", base)
		}
		if !realSubneg.hasSubNeg(power) {
			t.Errorf("real_pow(%s, 2) carries its base's sub/neg", base)
		}
		pp, np, wp, ok := realSubneg.signedNorm(power)
		pw, nw, _, okWritten := realSubneg.signedNorm(product)
		if !ok || !okWritten || !sameLinForm(pp, pw) || !sameLinForm(np, nw) {
			t.Errorf("real_pow(%s, 2) and its product differ in signed form", base)
		} else if !prop.Lhs(wp).AlphaEquals(power) {
			t.Errorf("real_pow(%s, 2): the signed form is proved of %v", base, prop.Lhs(wp))
		}
	}
	// A power the signed normalizer does not multiply out carries nothing:
	// a symbolic exponent.
	n := ext.Var(ext.TermName("n"), dsl.NumType)
	if realSubneg.hasSubNeg(realPowT(rr("x - w"), n)) {
		t.Error("a symbolic power is one factor, whatever its base")
	}
}

// TestPowBasis_SubNegBaseUnderACofactor: the power of a difference is its
// product wherever it stands — multiplied by another unknown, on either side
// of the square guard (subneg.go moveAcrossCmp), and in its sign.
func TestPowBasis_SubNegBaseUnderACofactor(t *testing.T) {
	installTestBundle(t)
	rows := []struct {
		name string
		hyps []Term
		goal Term
	}{
		{"times a variable, a subtraction beside it", nil,
			pb("y * real_pow(x - m, 2) = y * x * x - &2 * y * x * m + y * m * m")},
		{"times a variable, the square the only subtraction", nil,
			pb("y * real_pow(x - m, 2) + &2 * y * x * m = y * x * x + y * m * m")},
		{"a cube times a variable", nil,
			pb("y * real_pow(x - m, 3) = y * x * x * x - &3 * y * x * x * m + &3 * y * x * m * m - y * m * m * m")},
		{"the power in a hypothesis, the product in the goal",
			[]Term{pb("y * real_pow(x - m, 2) <= c")}, pb("y * ((x - m) * (x - m)) <= c")},
		{"the product in a hypothesis, the power in the goal",
			[]Term{pb("y * ((x - m) * (x - m)) <= c")}, pb("y * real_pow(x - m, 2) <= c")},
		{"the square's sign bounds what it is below",
			[]Term{pb("real_pow(x - m, 2) <= c")}, pb("&0 <= c")},
		{"the square's sign times a positive factor",
			[]Term{pb("&0 < y")}, pb("&0 <= y * real_pow(x - m, 2)")},
		{"the square of a nonzero difference is positive",
			[]Term{pb("~(x = m)")}, pb("&0 < real_pow(x - m, 2)")},
		{"a negation under a cofactor", nil, pb("y * real_pow(-x, 2) = y * x * x")},
	}
	for _, r := range rows {
		t.Run(r.name, func(t *testing.T) {
			if !realDecides(t, r.hyps, r.goal) {
				t.Errorf("declined %v under %v", r.goal, r.hyps)
			}
		})
	}
	x, m, y := intVar("x"), intVar("m"), intVar("y")
	square := intPowT(intSubT(x, m), Numeral(2))
	xx, mm, xm := intStarT(x, x), intStarT(m, m), intStarT(x, m)
	identity := eqT(intPlusT(intStarT(y, square), intStarT(intLit(2), intStarT(y, xm))),
		intPlusT(intStarT(y, xx), intStarT(y, mm)))
	if !intDecides(t, nil, identity) {
		t.Errorf("declined %v over ℤ", identity)
	}
}

// TestPowBasis_ModelProofLockstep is the contract the runtime asserts: the
// proof of a power proves the form the extraction reads. A drift here is a
// panic inside normalizeProof, so exercise both halves directly, at small
// exponents and past every unfolding, over an atom, a product and a sum.
func TestPowBasis_ModelProofLockstep(t *testing.T) {
	installTestBundle(t)
	for _, text := range []string{"x", "x * y", "&3 * x", "x + y", "x + y + &1"} {
		for _, c := range []uint64{2, 5, 33, 64, 1000} {
			powTerm := realPowT(rr(text), Numeral(c))
			lf, w, ok := realRing.normalizeProof(powTerm)
			if !ok {
				t.Fatalf("normalizeProof declined real_pow(%s, %d)", text, c)
			}
			if !prop.Lhs(w).AlphaEquals(powTerm) || !prop.Rhs(w).AlphaEquals(realDomain.buildTerm(lf)) {
				t.Errorf("real_pow(%s, %d): normalizeProof proves %v", text, c, w.Conclusion())
			}
			if model, ok := realDomain.linOf(powTerm); !ok || !sameLinForm(model, lf) {
				t.Errorf("real_pow(%s, %d): the model and the proof forms diverge", text, c)
			}
		}
	}
	for c := uint64(0); c <= 4; c++ {
		base := rr("x")
		powTerm := realPowT(base, Numeral(c))
		unfold := realPowUnfold(base, c)
		if unfold == nil {
			t.Fatalf("realPowUnfold declined c=%d inside the cap", c)
		}
		if chain := realDomain.powChain(base, c); !prop.Rhs(unfold).AlphaEquals(chain) {
			t.Errorf("c=%d: the unfold proves %v, its chain is %v", c, prop.Rhs(unfold), chain)
		}
		lf, w, ok := realRing.normalizeProof(powTerm)
		if !ok {
			t.Fatalf("normalizeProof declined real_pow(x, %d)", c)
		}
		if !prop.Lhs(w).AlphaEquals(powTerm) {
			t.Errorf("c=%d: normalizeProof proves about %v, want %v", c, prop.Lhs(w), powTerm)
		}
		model, ok := realDomain.linOf(powTerm)
		if !ok {
			t.Fatalf("linOf declined real_pow(x, %d)", c)
		}
		if !sameLinForm(model, lf) {
			t.Errorf("c=%d: model form %v, proof form %v", c, realDomain.buildTerm(model), realDomain.buildTerm(lf))
		}
	}
}

// TestPowBasis_IntTwin: int_pow reads the same way, through intRing's unfold.
func TestPowBasis_IntTwin(t *testing.T) {
	installTestBundle(t)
	x, y := intVar("x"), intVar("y")
	sq := intStarT(x, x)
	hyp := intLeT(intPowT(x, Numeral(2)), y)
	if _, ok := IntLinProve(slices.Values([]Term{hyp}), intLeT(sq, y)); !ok {
		t.Error("IntLinProve declined int_pow(x,2) ≤ y ⊢ x·x ≤ y")
	}
	lf, w, ok := intRing.normalizeProof(intPowT(x, Numeral(2)))
	if !ok {
		t.Fatal("intRing.normalizeProof declined int_pow(x, 2)")
	}
	model, ok := intDomain.linOf(intPowT(x, Numeral(2)))
	if !ok || !sameLinForm(model, lf) {
		t.Error("the int model and proof forms diverge on int_pow(x, 2)")
	}
	if !prop.Lhs(w).AlphaEquals(intPowT(x, Numeral(2))) {
		t.Errorf("normalizeProof proves about %v", prop.Lhs(w))
	}
}

// TestPowBasis_NumTwin: nat_pow reads the same way, through natRing's chain
// unfold (nat_exp.go natPowChainUnfold) — a power and a written-out product
// are one unknown over num, the model and the unfold agree chain for chain,
// the simp step's own unfold keeps its c=2 shortcut, and the bounded-variable
// enumeration still fires on a comparison the basis reads as a product.
func TestPowBasis_NumTwin(t *testing.T) {
	installTestBundle(t)
	installEnumBundle(t)
	restore := installExpTestBundle(t, true)
	defer restore()
	a := numVar("a")
	for c := uint64(0); c <= 4; c++ {
		powTerm := ext.Apply(natExp, a, Numeral(c))
		unfold := natPowChainUnfold(a, c)
		if unfold == nil {
			t.Fatalf("natPowChainUnfold declined c=%d inside the cap", c)
		}
		if chain := natDomain.powChain(a, c); !prop.Rhs(unfold).AlphaEquals(chain) {
			t.Errorf("c=%d: the unfold proves %v, its chain is %v", c, prop.Rhs(unfold), chain)
		}
		lf, w, ok := natRing.normalizeProof(powTerm)
		if !ok {
			t.Fatalf("normalizeProof declined nat_pow(a, %d)", c)
		}
		if !prop.Lhs(w).AlphaEquals(powTerm) {
			t.Errorf("c=%d: normalizeProof proves about %v, want %v", c, prop.Lhs(w), powTerm)
		}
		model, ok := natDomain.linOf(powTerm)
		if !ok || !sameLinForm(model, lf) {
			t.Errorf("c=%d: the num model and proof forms diverge on nat_pow(a, %d)", c, c)
		}
	}
	// The simp step's unfold is untouched: c=2 is still the shortcut `a·a`.
	if w := expUnfold(a, 2); w == nil || !prop.Rhs(w).AlphaEquals(star(a, a)) {
		t.Error("expUnfold must keep its c=2 shortcut `a·a` beside the chain unfold")
	}
	b, x, y := numVar("b"), numVar("x"), numVar("y")
	sq := func(t Term) Term { return expT(t, Numeral(2)) }
	rows := []struct {
		name string
		hyps []Term
		goal Term
	}{
		{"the binomial square, bare", nil,
			eqT(sq(plus(a, b)), plus(plus(sq(a), star(star(Numeral(2), a), b)), sq(b)))},
		{"pow in the hypothesis, product in the goal", []Term{le(sq(x), y)}, le(star(x, x), y)},
		{"product in the hypothesis, pow in the goal", []Term{le(star(x, x), y)}, le(sq(x), y)},
		{"a cube beside its product", []Term{le(expT(x, Numeral(3)), y)}, le(star(star(x, x), x), y)},
		{"bounded enumeration still fires on the square", []Term{le(x, Numeral(2))}, le(sq(x), Numeral(4))},
	}
	for _, r := range rows {
		t.Run(r.name, func(t *testing.T) {
			w := ArithDecideWithHyps(r.hyps)(r.goal)
			if w == nil || !prop.Rhs(w).AlphaEquals(prop.T) {
				t.Errorf("declined %v under %v", r.goal, r.hyps)
			}
		})
	}
	// A symbolic exponent is one factor, its base under the exponent.
	n := numVar("n")
	symbolic := ext.Apply(natExp, a, n)
	if lf, ok := natDomain.linOf(symbolic); !ok || !sameLinForm(lf, linAtom(symbolic)) {
		t.Error("a power at a symbolic num exponent is not read as the one factor it is")
	}
}

// TestPowBasis_SubNegBaseExpansionRow: an even power whose base carries
// sub/neg is the square its product is, one unknown under the square guard,
// and so keeps the sign a square has; beside it the expansion row gives that
// unknown its polynomial (subneg.go expansionRow), so an identity that needs
// the power multiplied out closes — in either spelling of the square.
func TestPowBasis_SubNegBaseExpansionRow(t *testing.T) {
	installTestBundle(t)
	closes := []struct {
		name string
		hyps []Term
		goal Term
	}{
		{"an even power forgets a negation", nil, pb("real_pow(-x, 2) = real_pow(x, 2)")},
		{"the power of a negation against the product", nil, pb("real_pow(-x, 2) = x * x")},
		{"a negated literal squared", nil, pb("real_pow(-&1, 2) = &1")},
		{"an odd power keeps it", nil, pb("real_pow(-x, 3) = -(x * x * x)")},
		{"a square of a difference, identity", nil, pb("real_pow(x - y, 2) + &2 * (x * y) = x * x + y * y")},
	}
	for _, r := range closes {
		t.Run(r.name, func(t *testing.T) {
			if !realDecides(t, r.hyps, r.goal) {
				t.Errorf("declined %v under %v", r.goal, r.hyps)
			}
		})
	}
}

// TestPowBasis_SubNegBaseExpansionRowIntTwin: the same row over ℤ.
func TestPowBasis_SubNegBaseExpansionRowIntTwin(t *testing.T) {
	installTestBundle(t)
	x := intVar("x")
	goal := eqT(intPowT(intNegT(x), Numeral(2)), intStarT(x, x))
	if !intDecides(t, nil, goal) {
		t.Errorf("declined %v", goal)
	}
}
