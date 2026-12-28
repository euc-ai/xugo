package disk_bundle_round

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/disk_compression/catalog_round"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/disk_compression/disk_knit"
	"github.com/euc-ai/xugo/library/proofs/iterate/nat/nat_sum"
	"github.com/euc-ai/xugo/library/registry"
)

// ClipBudget — an accepted choice of alternatives keeps the budget: give the parts P of an old
// term, of positive masses m, the alternatives j < r(i) with exponent shifts ε(i, j), and charge
// them ClipGate's tariff at density 2δ. A choice z that the clipped gate accepts with a
// nonpositive new exponent comes from an old term that the old gate G accepts with a
// nonpositive exponent, of volume (the sum of the masses of its parts) at most N, exponent at
// least −L·w·N and at most N/(2δ) alternatives of low shift (ClipGate); it has at most N parts,
// each of mass at least 1. When each alternative's new mass m' is paid by the allowance of
// RoundVolume, the terminals fit N and the stubs the volume, the new volume shrinks by a and the
// new exponent stays above −2L·w·N, hence above −D once 2L·w·N ≤ D.
var ClipBudget = clipBudgetThm{family.Add(registry.ProofEntry{
	Name: "ClipBudget",
	Key:  "prop_5ab8f0258f4919f5",
	Build: family.Theorem(Statement{
		Binders: "∀P:set(A). " +
			"∀r m t s:(A → num). " +
			"∀m':(A → num → num). " +
			"∀e:(A → int). " +
			"∀ε c:(A → num → int). " +
			"∀G:disk_gate. " +
			"∀z:(A → num). " +
			"∀a K δ L w N D:num. " +
			"∀b:int.",
		Hypotheses: []string{
			"finite(P)",
			"0 < L",
			"0 < w",
			"∀i:A. i ∈ P ⇒ 0 < m(i)",
			"4 * a * K * Σ_{i∈P} t(i) ≤ N",
			"36 * a * Σ_{i∈P} s(i) ≤ Σ_{i∈P} m(i)",
			"2 * L * w * N ≤ D",
			"∀i:A. ∀j:num. i ∈ P ∧ j < r(i) ⇒ -&(L * w) ≤ ε(i, j)",
			"∀i:A. ∀j:num. " +
				"    i ∈ P ∧ j < r(i) ⇒ " +
				"    4 * a * m'(i, j) ≤ " +
				"    m(i) + " +
				"    4 * a * K * t(i) + " +
				"    36 * a * s(i) + " +
				"    δ * (disk_low_shift(L * w, ε(i, j)) + disk_high_shift(2 * (2 * δ) * L * w, ε(i, j)))",
			"z ∈ «choices»",
			"disk_gate_passes(disk_clip_gate(G, N, L * w * N), b, «new charges»)",
			"b + Σ_{i∈P} e(i) + Σ_{i∈P} ε(i, z(i)) ≤ &0",
		},
		Conclusion: "a * Σ_{i∈P} m'(i, z(i)) ≤ N ∧ " +
			"-&D ≤ b + Σ_{i∈P} e(i) + Σ_{i∈P} ε(i, z(i)) ∧ " +
			"disk_gate_passes(G, b, λk:num. Σ_{i∈P} c(i, k)) ∧ " +
			"b + Σ_{i∈P} e(i) ≤ &0 ∧ " +
			"Σ_{i∈P} m(i) ≤ N",
		Abbrev: Abbrev{
			{Name: "choices", Text: "indexed_functions(P, λi:A. 0, λi:A. {j:num | j < r(i)})"},
			{Name: "new charges", Text: "λk:num. " +
				"    Σ_{i∈P} disk_clip_tariff(G.size, c(i), e(i), &m(i), &(2 * δ * disk_low_shift(L * w, ε(i, z(i)))), k)"},
		},
	},
		func(
			arg *Argument,
			P *Expr[Set[A]],
			r, m, t, s *Arrow[A, Nat],
			mPrime *Arrow2[A, Nat, Nat],
			e *Arrow[A, Int],
			ε, c *Arrow2[A, Nat, Int],
			G *Expr[disk_knit.DiskGate],
			z *Arrow[A, Nat],
			a, K, δ, L, w, N, D *Expr[Nat],
			b *Expr[Int],
			finiteP, positiveL, positiveW, positiveMass, terminals, stubs, depth, lower, allowance, choice,
			newAccepted, newExponent Fact,
		) {
			chosen := arg.Have(
				"each part's chosen alternative is one of its alternatives",
				"∀i:A. i ∈ P ⇒ z(i) < r(i)",
				Derive(func(f *Argument) {
					f.FixAs[A]("i")
					inP := f.Assume()
					f.Show(
						"read the choice at i",
						ByIndex(inP, choice))
				}))
			shifts := arg.TermAs[Fun[A, Int]]("λi:A. ε(i, z(i))")
			clip := arg.Have(
				"ClipGate: G passes the parts, of mass at most N, inside the depth and with few deep alternatives",
				"disk_gate_passes(G, b, λk:num. Σ_{i∈P} c(i, k)) ∧ "+
					"b + Σ_{i∈P} e(i) ≤ &0 ∧ "+
					"Σ_{i∈P} m(i) ≤ N ∧ "+
					"-&(L * w * N) ≤ b + Σ_{i∈P} e(i) ∧ "+
					"2 * δ * Σ_{i∈P} disk_low_shift(L * w, ε(i, z(i))) ≤ N",
				By(
					finiteP,
					newAccepted,
					newExponent,
					At(catalog_round.ClipGate, P, c, e, shifts, m, G, arg.TermAs[Nat]("2 * δ"), L, w, N, b)))
			few := arg.Have(
				"the masses are positive, so there are at most N parts",
				"card(P) ≤ N",
				ByArith(clip, nat_sum.CardLeSumOfPositive.At(P, m), finiteP, positiveMass))
			fits := arg.Have(
				"and the stubs, within the volume, fit N",
				"36 * a * Σ_{i∈P} s(i) ≤ N",
				ByArith(stubs, clip))
			shrink := arg.Have(
				"RoundVolume pays the chosen alternatives' masses and bounds the new exponent",
				"a * Σ_{i∈P} m'(i, z(i)) ≤ N ∧ -&(2 * L * w * N) ≤ b + Σ_{i∈P} e(i) + Σ_{i∈P} ε(i, z(i))",
				By(
					finiteP,
					positiveL,
					positiveW,
					few,
					clip,
					terminals,
					fits,
					newExponent,
					lower,
					allowance,
					chosen,
					At(
						catalog_round.RoundVolume,
						P,
						m,
						arg.TermAs[Fun[A, Nat]]("λi:A. m'(i, z(i))"),
						t,
						s,
						shifts,
						a,
						K,
						δ,
						L,
						w,
						N,
						arg.TermAs[Int]("b + Σ_{i∈P} e(i)"))))
			arg.Show(
				"the depth D covers 2L·w·N, and the facts at G are ClipGate's",
				ByArith(depth, shrink, clip))
		}),
})}
