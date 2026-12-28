package omega

import (
	"context"
	"slices"
	"strings"
	"testing"

	"github.com/euc-ai/xugo/core"
	"github.com/euc-ai/xugo/ext"
	"github.com/euc-ai/xugo/ext/prop"
	"github.com/euc-ai/xugo/utils"
)

// A decision is cut off inside one leaf: the leaf's own work polls the
// decision's context, and so does every decision a handler of it makes
// for a branch or an enriched context.

// requireCut runs run under a context that is already done and fails
// unless it is cut off there, at a poll whose place names where.
func requireCut(t *testing.T, where string, run func(ctx context.Context)) {
	t.Helper()
	ctx, cancel := context.WithCancel(t.Context())
	cancel()
	defer func() {
		t.Helper()
		r := recover()
		cut, ok := utils.AsCut(r)
		if !ok {
			t.Fatalf("ran to its end under a context that is done (recovered %v): no unit of it polled the context", r)
		}
		if cut.Cause != context.Canceled {
			t.Fatalf("cut cause = %v, want context canceled", cut.Cause)
		}
		if !strings.Contains(cut.Where, where) {
			t.Fatalf("cut off %q, want a poll %q", cut.Where, where)
		}
	}()
	run(ctx)
}

// TestIntDecision_HandlersPollTheDecisionsContext: the ladder of an
// integer decision polls before its handlers, and each handler that
// decides a branch or an enriched context through a decision of its own
// hands the context to it. Each row calls one of them under a context
// that is done: a handler that built its decision under no context ran
// to its end.
func TestIntDecision_HandlersPollTheDecisionsContext(t *testing.T) {
	x, y, d := intVar("x"), intVar("y"), intVar("d")
	n0, n1, n2 := numVar("n0"), numVar("n1"), numVar("n2")
	const ladder = "inside an integer decision, before one of its handlers"
	for _, row := range []struct {
		name  string
		where string
		run   func(ctx context.Context)
	}{
		{"the ladder", ladder, func(ctx context.Context) {
			intProverNoSignSplit(ctx)(slices.Values([]Term{intLtT(x, y)}), intLtT(y, x))
		}},
		{"a divisibility hypothesis read as an equation", ladder, func(ctx context.Context) {
			intDividesSkolem(ctx, []Term{intDividesT(d, x)}, intLtT(x, x))
		}},
		{"the sign split of a variable", ladder, func(ctx context.Context) {
			intImageSplit(ctx, nil, intLeT(intLit(0), intStarT(x, x)))
		}},
		{"an equation eliminated across the hypotheses", ladder, func(ctx context.Context) {
			a, b := intVar("a"), intVar("b")
			hyps := []Term{eqT(a, intOfNumT(n0)), eqT(intPlusT(a, b), intOfNumT(n1))}
			intElimEqHyps(ctx, hyps, intLtT(intStarT(a, intOfNumT(n2)), b))
		}},
		{"the values of a bounded variable", "before an integer Boolean branch", func(ctx context.Context) {
			hyps := []Term{intLeT(intLit(0), x), intLeT(x, intLit(2))}
			intProveBoundedEnum(ctx, hyps, intLeT(intStarT(x, x), intLit(4)))
		}},
	} {
		t.Run(row.name, func(t *testing.T) { requireCut(t, row.where, row.run) })
	}
}

// TestStructureRing_ADecisionPollsBeforeEachLaw: the structure ring's
// decide leaf polls the decision's context before each law it reads, on
// a carrier set and on the whole type alike, so the leaf is cut off
// inside its normal form and not after it.
func TestStructureRing_ADecisionPollsBeforeEachLaw(t *testing.T) {
	fa := installFakeStructureRing(t)
	w := fa.abstract()
	x, y := w.x("x"), w.x("y")
	xy := w.p(x, y)
	goal := core.Eq(w.t(xy, xy), w.p(w.p(w.t(x, x), w.t(w.p(w.one, w.one), w.t(x, y))), w.t(y, y)))
	for _, row := range []struct {
		name string
		hyps []Term
	}{
		{"on a carrier set", []Term{w.SOn, w.in(x), w.in(y)}},
		{"on the whole type", []Term{w.S}},
	} {
		t.Run(row.name, func(t *testing.T) {
			requireCut(t, "inside a structure ring decision, before a law is read", func(ctx context.Context) {
				policy := ArithPolicy{Nat: true, Structure: true, StructureInstances: true, Stop: ctx}
				_, decide := structureLeaves(row.hyps, policy, nil)
				decide(goal)
			})
			// Under a context that is never done the same leaf decides.
			policy := ArithPolicy{Nat: true, Structure: true, StructureInstances: true, Stop: context.Background()}
			_, decide := structureLeaves(row.hyps, policy, nil)
			if decided := decide(goal); decided == nil {
				t.Fatalf("the leaf declined the binomial square under %v", row.hyps)
			}
		})
	}
}

// TestRingVocab_ANormalFormPollsItsContext: the vocabulary a decision
// normalizes with (under) polls the decision's context inside a normal
// form, which on a product of sums multiplied out is seconds of one
// call; the vocabulary as it is declared polls nothing, and a nil poll
// leaves it as it is.
func TestRingVocab_ANormalFormPollsItsContext(t *testing.T) {
	a, b, c := numVar("ringCutA"), numVar("ringCutB"), numVar("ringCutC")
	product := star(plus(a, b), plus(b, c))
	if natRing.under(nil) != natRing {
		t.Fatal("a nil poll does not leave the vocabulary as it is")
	}
	if _, w, ok := natRing.normalizeProof(product); !ok || w == nil {
		t.Fatal("the declared vocabulary declined the product")
	}
	const inside = "inside a ring normal form"
	for _, row := range []struct {
		name string
		run  func(ctx context.Context)
	}{
		{"a normal form", func(ctx context.Context) {
			natRing.under(utils.Stopper(ctx)).normalizeProof(product)
		}},
		{"a full normal form", func(ctx context.Context) {
			natRing.under(utils.Stopper(ctx)).normalizeFull(product)
		}},
		{"the ring_nf rewrite's subterm", func(ctx context.Context) {
			ringNormalizeLeaf(product, ArithPolicy{Nat: true, Stop: ctx}, utils.Stopper(ctx))
		}},
	} {
		t.Run(row.name, func(t *testing.T) { requireCut(t, inside, row.run) })
	}
}

// TestNatDecision_LinearRunsPollTheDecisionsContext: the linear prover of
// a natural-number decision (proveLinThenIntWithin) reads the decision's
// context inside its refutations, and the handlers that make most of the
// chain's linear runs on a comparison of products, the positivity of the
// products in sight, the scaling and the cancellation, make them with
// it. Each row runs one under a context that is done, on a question no
// other test asks (the linear prover keeps its answers): a run made with
// the prover of no context ran to its end.
func TestNatDecision_LinearRunsPollTheDecisionsContext(t *testing.T) {
	a, b, p, q := numVar("natCutA"), numVar("natCutB"), numVar("natCutP"), numVar("natCutQ")
	const inside = "inside a ring normal form"
	// The scaling and the cancellation read these laws of the bundle and
	// decline without them, before any linear run.
	m, n, k := numVar("m"), numVar("n"), numVar("k")
	law := func(c Term) *prop.PropWrapper { return prop.WrapProp(core.TestThm(c)) }
	SetNatLemmaBundle(&NatLemmaBundle{
		PosIffNonzero:     law(ext.ForAll(n)(eqT(not(eqT(n, natZero)), lt(natZero, n)))),
		MulEqCancel:       law(ext.ForAll(m, n, k)(eqT(eqT(star(m, n), star(m, k)), or(eqT(m, natZero), eqT(n, k))))),
		LessEqMulCancel:   law(ext.ForAll(m, n, k)(eqT(le(star(m, n), star(m, k)), or(eqT(m, natZero), le(n, k))))),
		LessThanMulCancel: law(ext.ForAll(m, n, k)(eqT(lt(star(m, n), star(m, k)), ext.Apply(prop.AND, not(eqT(m, natZero)), lt(n, k))))),
	})
	t.Cleanup(func() { SetNatLemmaBundle(nil) })
	for _, row := range []struct {
		name string
		run  func(ctx context.Context)
	}{
		{"the linear prover", func(ctx context.Context) {
			proveLinThenIntWithin(ctx)(slices.Values([]Term{lt(a, b)}), le(a, b))
		}},
		{"the chain", func(ctx context.Context) {
			proveDecAtomChain(ctx, []Term{lt(p, q)}, le(p, q))
		}},
		{"the positivity of a product", func(ctx context.Context) {
			hyps := []Term{lt(natZero, p), lt(natZero, a)}
			natProvePositive(proveLinThenIntWithin(ctx), hyps, star(p, a))
		}},
		{"a scaled comparison", func(ctx context.Context) {
			hyps := []Term{le(a, b)}
			natProveScaled(proveLinThenIntWithin(ctx), hyps, le(star(q, a), star(q, b)))
		}},
		// Strict comparisons: their cancellation asks nothing of the
		// factor's positivity, so the one linear run is the handler's own.
		{"a cancelled hypothesis", func(ctx context.Context) {
			hyps := []Term{lt(star(q, b), star(q, p))}
			natCancelFacts(proveLinThenIntWithin(ctx), hyps)
		}},
		{"a cancelled goal", func(ctx context.Context) {
			hyps := []Term{lt(star(p, b), star(p, q))}
			natProveCancelled(proveLinThenIntWithin(ctx), hyps, lt(b, q))
		}},
	} {
		t.Run(row.name, func(t *testing.T) { requireCut(t, inside, row.run) })
	}
	// Under no deadline the same prover answers, and is proveLinThenInt's.
	x, y := numVar("natCutX"), numVar("natCutY")
	if w, ok := proveLinThenIntWithin(context.Background())(slices.Values([]Term{lt(x, y)}), le(x, y)); !ok || w == nil {
		t.Fatal("the linear prover under no deadline declined x < y ⊢ x ≤ y")
	}
}

// readOnce is a context that is done to every reader of its Done channel
// but the first: a handler's poll at its own entry passes, and whatever
// the handler then builds with the context is cut off at its first poll.
type readOnce struct {
	context.Context
	read *bool
}

func (c readOnce) Done() <-chan struct{} {
	done := make(chan struct{})
	if *c.read {
		close(done)
	}
	*c.read = true
	return done
}

func (c readOnce) Err() error { return context.Canceled }

// TestNatDecision_DivisionFamilyReadsTheDecisionsContext: the division
// family makes its linear runs with the decision's linear prover — the
// side conditions of an atom's facts (a dividend below its divisor, a
// divisor shown nonzero), the run on the enriched hypotheses, and the
// runs of a case of the split on a divisor. A leaf of a hundred quotients
// and residues by one divisor asks the side conditions a hundred times in
// each case: made with the prover of no context, those runs are tens of
// seconds between two polls of the split. Each row runs one under a
// context that is done, on a question no other test asks; the case, which
// polls at its entry, under one that is done after that poll.
func TestNatDecision_DivisionFamilyReadsTheDecisionsContext(t *testing.T) {
	defer installDivModTestBundle(t)()
	m, n, q := numVar("divCutM"), numVar("divCutN"), numVar("divCutQ")
	a, b := numVar("divCutA"), numVar("divCutB")
	c, d := numVar("divCutC"), numVar("divCutD")
	const inside = "inside a ring normal form"
	for _, row := range []struct {
		name string
		run  func(ctx context.Context)
	}{
		{"a dividend below its divisor", func(ctx context.Context) {
			divModFacts(proveLinThenIntWithin(ctx), []Term{modT(m, n)}, []Term{lt(m, q)})
		}},
		{"a divisor shown nonzero", func(ctx context.Context) {
			proveNeqZero(proveLinThenIntWithin(ctx), a, []Term{lt(b, a)})
		}},
		{"the run on the enriched hypotheses", func(ctx context.Context) {
			proveLinDivMod(proveLinThenIntWithin(ctx), nil, le(divT(c, Numeral(3)), plus(c, d)))
		}},
	} {
		t.Run(row.name, func(t *testing.T) { requireCut(t, inside, row.run) })
	}
	t.Run("a case of the split on a divisor", func(t *testing.T) {
		x, y, z := numVar("divCutX"), numVar("divCutY"), numVar("divCutZ")
		defer func() {
			cut, ok := utils.AsCut(recover())
			if !ok {
				t.Fatal("the case ran to its end: its linear runs were made with the prover of no context")
			}
			if cut.Where != inside {
				t.Fatalf("cut off %q, want a poll %q", cut.Where, inside)
			}
		}()
		proveBranchDecAtom(readOnce{t.Context(), new(bool)}, []Term{lt(modT(x, y), z)}, lt(x, z), nil)
	})
	// Under no deadline the family answers as it did.
	u, v := numVar("divCutU"), numVar("divCutV")
	if _, ok := proveLinDivMod(proveLinThenIntWithin(context.Background()), nil, le(modT(u, v), u)); !ok {
		t.Fatal("the family under no deadline declined nat_mod(u, v) ≤ u")
	}
}
