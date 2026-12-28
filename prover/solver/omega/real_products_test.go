package omega

// The degree-2 products pass (real_products.go): the nlinarith shapes close,
// the result rests on the goal's hypotheses, and a context with nothing
// nonlinear in it is left to the linear layer.

import (
	"fmt"
	"slices"
	"testing"

	"github.com/euc-ai/xugo/ext"
	"github.com/euc-ai/xugo/ext/prop"
)

func TestRealProducts_NlinarithShapes(t *testing.T) {
	installTestBundle(t)
	closes := []struct {
		name string
		hyps []Term
		goal Term
	}{
		{"the converse of a sign row: x·y = 1 ∧ 0 < x ⊢ 0 < y",
			[]Term{pb("x * y = &1"), pb("&0 < x")}, pb("&0 < y")},
		{"a square root's sign: 0 ≤ s ∧ s·s = y ∧ 0 < y ⊢ 0 < s",
			[]Term{pb("&0 <= s"), pb("s * s = y"), pb("&0 < y")}, pb("&0 < s")},
		{"a product of two hypotheses: a ≤ b ∧ c ≤ d ⊢ a·d + b·c ≤ a·c + b·d",
			[]Term{pb("a <= b"), pb("c <= d")}, pb("a * d + b * c <= a * c + b * d")},
		{"mixed strictness: 0 < a ∧ 0 ≤ b ∧ a·b ≤ c ⊢ 0 ≤ c",
			[]Term{pb("&0 < a"), pb("&0 <= b"), pb("a * b <= c")}, pb("&0 <= c")},
		{"a strict difference times a non-strict one: a point of a segment",
			[]Term{pb("&0 <= t"), pb("t <= &1"), pb("x < y")}, pb("x <= t * x + (&1 - t) * y")},
		{"a strict difference times a non-strict one: a slack product",
			[]Term{pb("t <= &1"), pb("A < r")}, pb("&0 <= (&1 - t) * (r - A)")},
		{"two strict bounds times two non-strict ones: a product below one",
			[]Term{pb("&0 - &1 < a"), pb("a < &1"), pb("&0 <= b"), pb("b <= &1")}, pb("a * b < &1")},
		{"a bound squared: 0 ≤ a ∧ a ≤ b ⊢ a·a ≤ b·b",
			[]Term{pb("&0 <= a"), pb("a <= b")}, pb("a * a <= b * b")},
		{"a strict product: 0 < a ∧ 0 < b ⊢ 0 < a·b + a",
			[]Term{pb("&0 < a"), pb("&0 < b")}, pb("&0 < a * b + a")},
		{"an equation times a sign: x·y = z ∧ 0 ≤ x ∧ 0 ≤ y ⊢ 0 ≤ z",
			[]Term{pb("x * y = z"), pb("&0 <= x"), pb("&0 <= y")}, pb("&0 <= z")},
		{"a goal through ≥", []Term{pb("x * y = &1"), pb("&0 < x")}, pb("y > &0")},
	}
	for _, r := range closes {
		t.Run(r.name, func(t *testing.T) {
			if !realDecides(t, r.hyps, r.goal) {
				t.Errorf("declined %v under %v", r.goal, r.hyps)
			}
		})
	}
	// The equality atom under the same facts decides to ⊥ — the ≠ goal.
	if w := RealArithDecideWithHyps([]Term{pb("x * y = &1"), pb("&0 < x")})(pb("y = &0")); w == nil || !prop.Rhs(w).Equals(prop.F) {
		t.Error("x·y = 1 ∧ 0 < x must decide y = 0 to ⊥")
	}
	declines := []struct {
		name string
		hyps []Term
		goal Term
	}{
		{"nothing bounds c: a ≤ b ⊢ a·c ≤ b·c", []Term{pb("a <= b")}, pb("a * c <= b * c")},
		{"a false claim: 0 ≤ a ⊢ a·a ≤ a", []Term{pb("&0 <= a")}, pb("a * a <= a")},
		{"a false claim with an equation: x·y = 1 ⊢ 0 < y", []Term{pb("x * y = &1")}, pb("&0 < y")},
	}
	for _, r := range declines {
		t.Run(r.name, func(t *testing.T) {
			if realDecides(t, r.hyps, r.goal) {
				t.Errorf("decided %v under %v, which does not follow", r.goal, r.hyps)
			}
		})
	}
}

// TestRealProducts_HypSubset: the products are cut back, so the result's
// hypotheses are the goal's and nothing injected survives.
func TestRealProducts_HypSubset(t *testing.T) {
	installTestBundle(t)
	hyps := []Term{pb("x * y = &1"), pb("&0 < x")}
	w, ok := realProveProducts(hyps, pb("&0 < y"))
	if !ok {
		t.Fatal("realProveProducts declined x·y = 1 ∧ 0 < x ⊢ 0 < y")
	}
	if !w.Conclusion().AlphaEquals(pb("&0 < y")) {
		t.Errorf("conclusion = %v", w.Conclusion())
	}
	for i := 0; i < w.NumHyps(); i++ {
		if !slices.ContainsFunc(hyps, w.Hyp(i).AlphaEquals) {
			t.Errorf("stray hypothesis %v not among the goal's", w.Hyp(i))
		}
	}
}

// TestRealProducts_LinearContextDeclines: with no product monomial anywhere
// the pass does not run — a linear question is the linear layer's.
func TestRealProducts_LinearContextDeclines(t *testing.T) {
	installTestBundle(t)
	if _, ok := realProveProducts([]Term{pb("a <= b")}, pb("a <= b + &1")); ok {
		t.Error("the products pass must leave a linear context alone")
	}
	cs := realDomain.hypConstraints(slices.Values([]Term{pb("a <= b"), pb("b < a")}))
	if realHasProductContent(cs) {
		t.Error("a linear constraint set reported product content")
	}
}

// TestRealProducts_Facts: the base differences and their products are built
// as stated — `{l ≤ r} ⊢ &0 ≤ r − l`, and `{…} ⊢ &0 ≤ d₁·d₂`.
func TestRealProducts_Facts(t *testing.T) {
	installTestBundle(t)
	w := prop.Assume(pb("a <= b"))
	f, ok := realDiffFact(rr("a"), rr("b"), w, false)
	if !ok {
		t.Fatal("realDiffFact declined a ≤ b")
	}
	if !f.proof.Conclusion().AlphaEquals(pb("&0 <= b - a")) {
		t.Errorf("difference fact concludes %v", f.proof.Conclusion())
	}
	if f.proof.NumHyps() != 1 || !f.proof.Hyp(0).AlphaEquals(pb("a <= b")) {
		t.Errorf("difference fact rests on %v", f.proof.Hyps())
	}
	cs := realDomain.hypConstraints(slices.Values([]Term{pb("a <= b"), pb("&0 < c")}))
	pairs, _ := productPairs(productDifferences(cs, realReadsConstraint))
	facts := realProductFacts(cs, pairs)
	if len(facts) != 3 {
		t.Fatalf("two facts give three products, got %d", len(facts))
	}
	want := []Term{pb("&0 <= (b - a) * (b - a)"), pb("&0 <= (b - a) * c"), pb("&0 < c * c")}
	for i, f := range facts {
		if !f.Conclusion().AlphaEquals(want[i]) {
			t.Errorf("product %d concludes %v, want %v", i, f.Conclusion(), want[i])
		}
	}
}

// TestRealWeakenLt: the weakening reads neither side, so a difference
// carrying a subtraction — which the linear prover does not take as a goal
// side — weakens as a variable does, over the strict fact's own hypotheses.
func TestRealWeakenLt(t *testing.T) {
	installTestBundle(t)
	x, y, tt := realVar("x"), realVar("y"), realVar("t")
	for _, d := range []Term{y, realSubT(y, x), realSubT(realLit(1), tt), realStarT(realSubT(y, x), tt)} {
		strict := realLtT(realLit(0), d)
		w := realWeakenLt(realLit(0), d, prop.Assume(strict))
		if !w.Conclusion().AlphaEquals(realLeT(realLit(0), d)) {
			t.Errorf("conclusion = %v; want &0 ≤ %v", w.Conclusion(), d)
		}
		if w.NumHyps() != 1 || !w.Hyp(0).AlphaEquals(strict) {
			t.Errorf("weakening of %v does not rest on the strict fact alone", strict)
		}
	}
}

// realProductsContext is what the products pass reads for `{hyps} ⊢ goal`:
// the hypotheses beside the negated goal, and their constraints.
func realProductsContext(t *testing.T, hyps []Term, goal Term) ([]Term, []LinConstraint) {
	t.Helper()
	_, nTerm, _, ok := realNegateGoal(goal)
	if !ok {
		t.Fatalf("no negation of the goal %s", ext.PrintTerm(goal))
	}
	all := append(slices.Clone(hyps), nTerm)
	return all, realDomain.hypConstraints(slices.Values(all))
}

// realModelFacts is the facts the proving half is given for a context: the
// products and the multiples the model's refutation names, proved.
// refutable=false where the model declines.
func realModelFacts(t *testing.T, cs []LinConstraint) (products []productPair, multiples []equationMultiple, pairs int, facts []*prop.PropWrapper, refutable bool) {
	t.Helper()
	all, _ := productPairs(productDifferences(cs, realReadsConstraint))
	products, multiples, refutable = realProductsModel(cs, all)
	if !refutable {
		return nil, nil, len(all), nil, false
	}
	facts = realProductFacts(cs, products)
	if len(facts) != len(products) {
		t.Fatalf("the model named %d products and %d were proved", len(products), len(facts))
	}
	return products, multiples, len(all), append(facts, realRing.multipleFacts(cs, multiples)...), true
}

// TestRealProducts_ProvesTheModelsProducts: the model's refutation names the
// rows it combines — products fewer than the pairs, equations at cofactors
// — and those alone, proved, refute: the proving half is not at every pair
// on these shapes.
func TestRealProducts_ProvesTheModelsProducts(t *testing.T) {
	installTestBundle(t)
	shapes := []struct {
		name      string
		hyps      []Term
		goal      Term
		multiples int
	}{
		{"x·y = 1 ∧ 0 < x ⊢ 0 < y", []Term{pb("x * y = &1"), pb("&0 < x")}, pb("&0 < y"), 0},
		{"a ≤ b ∧ c ≤ d ⊢ a·d + b·c ≤ a·c + b·d",
			[]Term{pb("a <= b"), pb("c <= d")}, pb("a * d + b * c <= a * c + b * d"), 0},
		{"0 < a ∧ 0 ≤ b ∧ a·b ≤ c ⊢ 0 ≤ c", []Term{pb("&0 < a"), pb("&0 <= b"), pb("a * b <= c")}, pb("&0 <= c"), 0},
		{"0 ≤ a ∧ a ≤ b ⊢ a·a ≤ b·b", []Term{pb("&0 <= a"), pb("a <= b")}, pb("a * a <= b * b"), 0},
		{"−1 < a < 1 ∧ 0 ≤ b ≤ 1 ⊢ a·b < 1",
			[]Term{pb("&0 - &1 < a"), pb("a < &1"), pb("&0 <= b"), pb("b <= &1")}, pb("a * b < &1"), 0},
		// The negated goal is the equation y = &0, and x·y is in sight: the
		// equation times x says x·y = &0 beside x·y = &1. No product is in
		// it, and no sign.
		{"x·y = 1 ∧ 0 < x ⊢ y ≠ 0", []Term{pb("x * y = &1"), pb("&0 < x")}, not(eqT(rr("y"), realLit(0))), 1},
		// An equation between sums, read at the cofactor e that a·e gives
		// each of its atoms.
		{"a + b = c ∧ c·e ≤ 1 ⊢ a·e + b·e ≤ 1", []Term{pb("a + b = c"), pb("c * e <= &1")}, pb("a * e + b * e <= &1"), 1},
		// A product of two inequalities beside an equation at a cofactor:
		// (y − x)·(z − 0) ≥ 0 gives x·z ≤ y·z, and u = y times z turns y·z
		// into u·z.
		{"x ≤ y ∧ 0 ≤ z ∧ u = y ⊢ x·z ≤ u·z", []Term{pb("x <= y"), pb("&0 <= z"), pb("u = y")}, pb("x * z <= u * z"), 1},
	}
	for _, r := range shapes {
		t.Run(r.name, func(t *testing.T) {
			all, cs := realProductsContext(t, r.hyps, r.goal)
			products, multiples, pairs, facts, refutable := realModelFacts(t, cs)
			if !refutable {
				t.Fatal("the model declined")
			}
			if len(products) >= pairs {
				t.Errorf("the model named %d products of %d pairs", len(products), pairs)
			}
			if len(multiples) != r.multiples {
				t.Errorf("the model named %d equations at cofactors, want %d", len(multiples), r.multiples)
			}
			if _, ok := realRefuteWithProducts(all, facts); !ok {
				t.Errorf("the %d rows the model named do not refute, proved", len(facts))
			}
			w, ok := realProveProducts(r.hyps, r.goal)
			if !ok {
				t.Fatal("realProveProducts declined")
			}
			for i := 0; i < w.NumHyps(); i++ {
				if !slices.ContainsFunc(r.hyps, w.Hyp(i).AlphaEquals) {
					t.Errorf("stray hypothesis %v not among the goal's", w.Hyp(i))
				}
			}
		})
	}

	// The pair is the product of the differences it names.
	_, cs := realProductsContext(t, []Term{pb("a <= b"), pb("c <= d")}, pb("a * d + b * c <= a * c + b * d"))
	products, _, _, facts, _ := realModelFacts(t, cs)
	if len(facts) != 1 || !facts[0].Conclusion().AlphaEquals(pb("&0 <= (b - a) * (d - c)")) {
		t.Errorf("the model named %d products for (b − a)·(d − c); the first proved is %v", len(products), facts)
	}

	// The multiple is the equation's two sides times the cofactor.
	_, cs = realProductsContext(t, []Term{pb("a + b = c"), pb("c * e <= &1")}, pb("a * e + b * e <= &1"))
	_, multiples, _, facts, _ := realModelFacts(t, cs)
	if len(facts) != 1 || !facts[0].Conclusion().AlphaEquals(pb("(a + b) * e = c * e")) {
		t.Errorf("the model named %d multiples for (a + b)·e = c·e; the first proved is %v", len(multiples), facts)
	}
}

// TestEquationMultiples: an equation is read at the cofactor every monomial
// in sight gives one of its own — a bare atom of it as a product of it —
// once a cofactor, at no monomial it holds whole, and not at all past the
// bound.
func TestEquationMultiples(t *testing.T) {
	installTestBundle(t)
	cofactors := func(sight []Term, bound int, context ...Term) ([]string, bool) {
		cs := realDomain.hypConstraints(slices.Values(context))
		multiples, ok := realDomain.equationMultiples(cs, sight, bound)
		var out []string
		for _, m := range multiples {
			out = append(out, fmt.Sprintf("%d:%s", m.constraint, ext.PrintTerm(m.cofactor)))
		}
		return out, ok
	}
	a, b, c, e, f := rr("a"), rr("b"), rr("c"), rr("e"), rr("f")
	at := func(i int, cofactor Term) string { return fmt.Sprintf("%d:%s", i, ext.PrintTerm(cofactor)) }

	// a + b = c at a·e, b·f and c·e: the cofactors e and f, e once. The
	// inequality before it is no equation, and the bare atom a gives none.
	sight := []Term{realStarT(a, e), a, realStarT(b, f), realStarT(c, e)}
	got, ok := cofactors(sight, 8, pb("a <= b"), pb("a + b = c"))
	if want := []string{at(1, e), at(1, f)}; !ok || !slices.Equal(got, want) {
		t.Errorf("a + b = c: cofactors %v, want %v", got, want)
	}

	// A product of the equation divides as a bare atom does, and is not
	// read at itself: a·b = c at a·b and at a·b·e gives e alone, with c·e
	// giving e a second time.
	sight = []Term{realStarT(a, b), realStarT(realStarT(a, b), e), realStarT(c, e)}
	got, ok = cofactors(sight, 8, pb("a * b = c"))
	if want := []string{at(0, e)}; !ok || !slices.Equal(got, want) {
		t.Errorf("a·b = c: cofactors %v, want %v", got, want)
	}

	// An exponent is taken out of an exponent: a·a = c at a·a·a gives a.
	sight = []Term{realStarT(realStarT(a, a), a)}
	got, ok = cofactors(sight, 8, pb("a * a = c"))
	if want := []string{at(0, a)}; !ok || !slices.Equal(got, want) {
		t.Errorf("a·a = c: cofactors %v, want %v", got, want)
	}

	// Two equations, each at its own cofactors, in the order of the context.
	sight = []Term{realStarT(a, e), realStarT(b, f)}
	got, ok = cofactors(sight, 8, pb("b = c"), pb("a = c"))
	if want := []string{at(0, f), at(1, e)}; !ok || !slices.Equal(got, want) {
		t.Errorf("two equations: cofactors %v, want %v", got, want)
	}

	// Two cofactors are within a bound of two and past a bound of one.
	sight = []Term{realStarT(a, e), realStarT(b, f)}
	if got, ok := cofactors(sight, 2, pb("a + b = c")); !ok || len(got) != 2 {
		t.Errorf("a bound of two: cofactors %v, ok=%v", got, ok)
	}
	if got, ok := cofactors(sight, 1, pb("a + b = c")); ok || got != nil {
		t.Errorf("a bound of one: cofactors %v, ok=%v", got, ok)
	}
}

// TestRealProducts_ModelReadsSignRows: a refutation that needs a product of
// two hypotheses and a square's unconditional sign is the model's to find —
// it reads the sign rows the proving half reads — in the context that
// states it, where no hypothesis bounds the squared term and no case split
// opens.
func TestRealProducts_ModelReadsSignRows(t *testing.T) {
	installTestBundle(t)
	hyps := []Term{pb("a <= b"), pb("c <= d")}
	goal := pb("a * d + b * c <= a * c + b * d + x * x")
	_, cs := realProductsContext(t, hyps, goal)
	products, _, _, _, refutable := realModelFacts(t, cs)
	if !refutable {
		t.Fatal("the model declined a product beside a square's sign")
	}
	if len(products) != 1 {
		t.Errorf("the model named %d products, the refutation is one product and the square's sign", len(products))
	}
	w, ok := realProveProducts(hyps, goal)
	if !ok {
		t.Fatal("realProveProducts declined a product beside a square's sign")
	}
	for i := 0; i < w.NumHyps(); i++ {
		if !slices.ContainsFunc(hyps, w.Hyp(i).AlphaEquals) {
			t.Errorf("stray hypothesis %v not among the goal's", w.Hyp(i))
		}
	}
	if !realDecides(t, hyps, goal) {
		t.Error("the decider declined a product beside a square's sign")
	}
}

// TestProductPairs: every inequality of the context is multiplied with
// every other and with itself, and an equation with none; a context with
// more pairs than the bound is multiplied not at all.
func TestProductPairs(t *testing.T) {
	installTestBundle(t)
	y := rr("y")
	pairsOf := func(context ...Term) ([]productPair, bool) {
		cs := realDomain.hypConstraints(slices.Values(context))
		return productPairs(productDifferences(cs, realReadsConstraint))
	}

	// Two comparisons: three products.
	pairs, ok := pairsOf(realLeT(rr("a"), y), realLtT(rr("b"), y))
	want := []productPair{{0, 0}, {0, 1}, {1, 1}}
	if !ok || !slices.Equal(pairs, want) {
		t.Errorf("two comparisons: pairs %v, want %v", pairs, want)
	}

	// An equation between two comparisons is no factor.
	pairs, ok = pairsOf(realLeT(rr("a"), y), eqT(rr("b"), y), realLtT(rr("c"), y))
	want = []productPair{{0, 0}, {0, 2}, {2, 2}}
	if !ok || !slices.Equal(pairs, want) {
		t.Errorf("an equation between two comparisons: pairs %v, want %v", pairs, want)
	}
	if pairs, ok = pairsOf(eqT(rr("a"), y), eqT(rr("b"), y)); !ok || len(pairs) != 0 {
		t.Errorf("two equations: pairs %v, ok=%v", pairs, ok)
	}

	// Thirty-four comparisons are 595 pairs, within the bound; thirty-five
	// are 630.
	var context []Term
	for i := 0; i < 34; i++ {
		context = append(context, realLeT(rr(fmt.Sprintf("x%d", i)), y))
	}
	if pairs, ok := pairsOf(context...); !ok || len(pairs) != 595 {
		t.Errorf("thirty-four comparisons: %d pairs, ok=%v", len(pairs), ok)
	}
	if pairs, ok := pairsOf(append(context, realLeT(rr("x34"), y))...); ok {
		t.Errorf("thirty-five comparisons: %d pairs within a bound of %d", len(pairs), productPairBound)
	}
}

// TestRealProducts_ThirteenDifferences: twelve hypotheses and the negated
// goal are thirteen differences, and the refutation is three products of
// the hypotheses, the last hypothesis in one of them — a point of one
// triangle in barycentric coordinates of another. No difference is left
// out of the products for its place in the context.
func TestRealProducts_ThirteenDifferences(t *testing.T) {
	installTestBundle(t)
	var hyps []Term
	for _, name := range []string{"s0", "s1", "s2", "s3", "t0", "t1", "t2", "t3"} {
		hyps = append(hyps, realLeT(realLit(0), rr(name)))
	}
	for _, i := range []string{"0", "1", "2", "3"} {
		hyps = append(hyps, realLeT(realPlusT(rr("s"+i), rr("t"+i)), realLit(1)))
	}
	goal := pb("s0 * s3 + s0 * t3 <= s0 + s1 * s3 + s2 * t3")
	if !realDecides(t, hyps, goal) {
		t.Errorf("declined %v under %v", goal, hyps)
	}
	// The same with the hypotheses the other way round.
	slices.Reverse(hyps)
	if !realDecides(t, hyps, goal) {
		t.Errorf("declined %v under the hypotheses reversed", goal)
	}
}

// TestRealProducts_GoalBesideUnitFacts: a quotient by a power brings unit
// facts enough to fill the cap, and the product the refutation needs is
// one of the negated goal's — the last step of Cauchy's estimate, `|a|·rⁿ
// ≤ M` from `2π|a| ≤ M/rⁿ⁺¹·2πr`.
func TestRealProducts_GoalBesideUnitFacts(t *testing.T) {
	installTestBundle(t)
	defer installExpTestBundle(t, true)()
	n := numVar("n")
	M, r, a, p := rr("M"), rr("r"), rr("a"), rr("p")
	quotient := realDivT(M, realPowT(r, plus(n, Numeral(1))))
	power := realPowT(r, n)
	twoP := realStarT(realLit(2), p)
	hyps := []Term{
		eqT(realStarT(realStarT(quotient, r), power), M),
		realLeT(realStarT(a, twoP), realStarT(quotient, realStarT(twoP, r))),
		realLtT(realLit(0), r),
		realLtT(realLit(0), p),
		realLtT(realLit(0), power),
	}
	goal := realLeT(realStarT(a, power), M)
	if !realDecides(t, hyps, goal) {
		t.Errorf("declined %v under %v", goal, hyps)
	}
}

// TestRealProducts_EquationAtASquareOverADifference: a product whose only
// subtraction sits in a square is one unknown of the linear reader, and
// its expansion row is that unknown's other reading (subneg.go). The
// monomials the expansion spells are the context's own, so an equation is
// read at the cofactors they give it: under `f = h` the square `(f − h)·(f
// − h)` is zero as `f·f + h·h = 2·f·h` holds, and its sign denies the
// equation.
func TestRealProducts_EquationAtASquareOverADifference(t *testing.T) {
	installTestBundle(t)
	eq, square := pb("f = h"), pb("(f - h) * (f - h) = &0")
	for _, r := range []struct {
		name string
		hyps []Term
		goal Term
	}{
		{"the square written out", []Term{eq}, pb("f * f + h * h = &2 * f * h")},
		{"the square over the difference", []Term{eq}, square},
		{"its upper bound alone", []Term{eq}, pb("(f - h) * (f - h) <= &0")},
	} {
		t.Run(r.name, func(t *testing.T) {
			if !realDecides(t, r.hyps, r.goal) {
				t.Errorf("declined %v under %v", r.goal, r.hyps)
			}
		})
	}
	if _, ok := realProveDecAtom(slices.Values([]Term{pb("&0 < (f - h) * (f - h)")}), not(eq)); !ok {
		t.Error("a positive square of f − h must deny f = h")
	}
	if w := RealArithDecideWithHyps([]Term{not(square)})(eq); w == nil || !prop.Rhs(w).Equals(prop.F) {
		t.Error("a square of f − h that is not zero must decide f = h to ⊥")
	}
}
