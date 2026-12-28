package marked_system

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/registry"
)

// RawSlotDepthStep propagates slot depths through a gate on both rays.
// A nonzero tag marks a remainder. Route a pair to the sum of its
// degrees, with tag one if either input is a remainder.
var RawSlotDepthStep = rawSlotDepthStepThm{family.Add(registry.ProofEntry{
	Name: "RawSlotDepthStep",
	Key:  "prop_b084dbae1db18111",
	Build: family.Theorem(Statement{
		Binders: "∀I J O:prod(real, real). ∀ε z e Δ:real. ∀L:num. ∀s t:prod(num, num).",
		Hypotheses: []string{
			"fst(I) ≤ snd(I)",
			"fst(J) ≤ snd(J)",
			"sector_between(I, O, J)",
			"&1 / &2 - ε ≤ gate_share(I, J, O)",
			"&1 / &2 - ε ≤ gate_share(J, I, O)",
			"&0 ≤ ε",
			"&0 ≤ Δ",
			"Δ ≤ &1",
			"0 < L",
			"fst(s) ≤ L",
			"fst(t) ≤ L",
		},
		Conclusion: "«depth»(2 * L, Δ / &2, e + &2 * ε, «w») ≤ gate_equilibrium_depth(I, J, O, «u», «v»)",
		Abbrev: Abbrev{
			{Name: "w", Text: "(fst(s) + fst(t), COND(snd(s) = 0 ∧ snd(t) = 0, 0, 1))"},
			{Name: "fraction", Text: "λn:num. λk:prod(num, num). &fst(k) / &n"},
			{Name: "gain", Text: "λδ:real. λk:prod(num, num). COND(snd(k) = 0, &0, COND(z < &0, &1, δ))"},
			{Name: "depth", Text: "λn:num. λδ h:real. λk:prod(num, num). " +
				"    («gain»(δ, k) - «fraction»(n, k)) * z - h * |z|"},
			{Name: "u", Text: "«depth»(L, Δ, e, s)"},
			{Name: "v", Text: "«depth»(L, Δ, e, t)"},
		},
	}, func(
		a *Argument,
		I, J, O *Expr[Prod[Real, Real]],
		ε, z, e, Δ *Expr[Real],
		L *Expr[Nat],
		s, t *Expr[Prod[Nat, Nat]],
		left, right, between, first, second, loss, nonnegative, atMostOne, positive, sBound, tBound Fact,
	) {
		fractions := a.Have(
			"Both input degrees lie between zero and the level length",
			"&0 ≤ «fraction»(L, s) ∧ «fraction»(L, s) ≤ &1 ∧ &0 ≤ «fraction»(L, t) ∧ «fraction»(L, t) ≤ &1",
			ByArith(positive, sBound, tBound))
		midpoint := a.Have(
			"Adding the degrees and doubling the length averages the two fractions",
			"«fraction»(2 * L, «w») = («fraction»(L, s) + «fraction»(L, t)) / &2",
			ByArith(positive, pairs.Fst))
		gains := a.Have(
			"Each input gain is zero, Δ or one",
			"&0 ≤ «gain»(Δ, s) ∧ «gain»(Δ, s) ≤ &1 ∧ &0 ≤ «gain»(Δ, t) ∧ «gain»(Δ, t) ≤ &1",
			ByArith(atMostOne, nonnegative))
		routed := a.Have(
			"One remainder covers the half gain for nonnegative z, "+
				"and the full gain gives the lower bound for negative z",
			"«gain»(Δ / &2, «w») * z ≤ («gain»(Δ, s) + «gain»(Δ, t)) / &2 * z",
			ByArith(nonnegative, pairs.Snd))

		u := a.TermAs[Real]("«u»")
		v := a.TermAs[Real]("«v»")
		average := a.Have(
			"The gate loses at most ε times the difference of the two depths",
			"(«u» + «v») / &2 - ε * |«u» - «v»| ≤ gate_equilibrium_depth(I, J, O, «u», «v»)",
			By(left, right, between, first, second, GateDepthAverage.At(I, J, O, u, v, ε)))
		spread := a.Have(
			"The common error cancels, leaving at most one unit each from gains and fractions",
			"|«u» - «v»| ≤ &2 * |z|",
			ByArith(fractions, gains))
		a.Show(
			"Use the routed gain at the midpoint and add twice the share error",
			ByArith(midpoint, routed, loss, average, spread))
	}),
})}
