package price_crossing

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/real/real_archimedean"
	"github.com/euc-ai/xugo/library/proofs/real/real_order_ring"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/vector/fermion_channels"
	"github.com/euc-ai/xugo/library/proofs/vector/fock_space"
	"github.com/euc-ai/xugo/library/registry"
)

// PaddedCrossing — for energies H, K ≤ M the identity on the pairs of states of energy at
// most H and K factors through two channels of (2M + 1)³·D(H + K + σ) and
// (2M + 1)³·D(H + K − σ) indices, D counting the states of energy at most a bound. The
// factors are FermionChannels', each channel indexed by the pairs of a state of its
// energy and one of the (2M + 1)³ blocks.
var PaddedCrossing = paddedCrossingThm{family.Add(registry.ProofEntry{
	Name: "PaddedCrossing",
	Key:  "prop_d1a12eec9719a489",
	Build: family.Theorem(Statement{
		Binders:    "∀H K σ:real. ∀M:num.",
		Hypotheses: []string{"H ≤ &M", "K ≤ &M"},
		Conclusion: "crossing_matrices(occupation_count(H), " +
			"    occupation_count(K), " +
			"    (2 * M + 1) ^ 3 * occupation_count(H + K + σ), " +
			"    (2 * M + 1) ^ 3 * occupation_count(H + K - σ))",
		Abbrev: Abbrev{
			{Name: "Blocks", Text: "{β:num | β < (2 * M + 1) ^ 3}"},
		},
	}, func(a *Argument, H, K, σ *Expr[Real], M *Expr[Nat], boundH, boundK Fact) {
		F, G, P, Q, factors := a.Unpack4(
			GroupPremises(boundH, boundK, fermion_channels.FermionChannels.At(H, K, σ, M)), "F", "G", "P", "Q")
		channels := a.Have(
			"each channel is finite, with (2M + 1)³ indices for each of its states",
			"finite(set_cross(occupation_states(H + K + σ), «Blocks»)) ∧ "+
				"card(set_cross(occupation_states(H + K + σ), «Blocks»)) = "+
				"occupation_count(H + K + σ) * (2 * M + 1) ^ 3 ∧ "+
				"finite(set_cross(occupation_states(H + K - σ), «Blocks»)) ∧ "+
				"card(set_cross(occupation_states(H + K - σ), «Blocks»)) = "+
				"occupation_count(H + K - σ) * (2 * M + 1) ^ 3",
			By(
				fock_space.OccupationFinite.At(a.TermAs[Real]("H + K + σ")),
				fock_space.OccupationFinite.At(a.TermAs[Real]("H + K - σ")),
				At(num_segment.FiniteBelowStrict, a.TermAs[Nat]("(2 * M + 1) ^ 3")),
				At(num_segment.CardBelowStrict, a.TermAs[Nat]("(2 * M + 1) ^ 3")),
				OccupationCountDef.At(a.TermAs[Real]("H + K + σ")),
				OccupationCountDef.At(a.TermAs[Real]("H + K - σ")),
				At(
					finite_set.FiniteProduct,
					a.TermAs[Set[Set[Nat]]]("occupation_states(H + K + σ)"),
					a.TermAs[Set[Nat]]("«Blocks»")),
				At(
					finite_set.FiniteProduct,
					a.TermAs[Set[Set[Nat]]]("occupation_states(H + K - σ)"),
					a.TermAs[Set[Nat]]("«Blocks»")),
				At(
					cardinality.CardProduct,
					a.TermAs[Set[Set[Nat]]]("occupation_states(H + K + σ)"),
					a.TermAs[Set[Nat]]("«Blocks»")),
				At(
					cardinality.CardProduct,
					a.TermAs[Set[Set[Nat]]]("occupation_states(H + K - σ)"),
					a.TermAs[Set[Nat]]("«Blocks»"))))
		a.Show(
			"so the factors of FermionChannels make the states of energy at most H and K cross",
			ByArith(
				factors,
				channels,
				fock_space.OccupationFinite.At(H),
				fock_space.OccupationFinite.At(K),
				OccupationCountDef.At(H),
				OccupationCountDef.At(K),
				At(CrossingFromFamilies, a.TermAs[Set[Set[Nat]]]("occupation_states(H)"),
					a.TermAs[Set[Set[Nat]]]("occupation_states(K)"),
					a.TermAs[Set[Prod[Set[Nat], Nat]]]("set_cross(occupation_states(H + K + σ), «Blocks»)"),
					a.TermAs[Set[Prod[Set[Nat], Nat]]]("set_cross(occupation_states(H + K - σ), «Blocks»)"),
					F,
					G,
					P,
					Q)))
	}),
})}

// ScaledCrossing — at energies scaled by n, the states of energy at most h·n and k·n cross
// through the states of energy at most (h + k ± s + e)·n once n is large, for every e > 0.
// The padded crossing at energies h·n, k·n ≤ n₀·n, with n₀ ≥ |h| + |k|, has channels of
// (2n₀n + 1)³·D(h·n + k·n ± s·n) indices; the energy slack e·n multiplies the number of
// states by more than that padding once n is large (OccupationGrowth), so the channels
// enlarge to D((h + k ± s + e)·n) (CrossingMonotone).
var ScaledCrossing = scaledCrossingThm{family.Add(registry.ProofEntry{
	Name: "ScaledCrossing",
	Key:  "prop_c3a0dac1a38a9d0b",
	Build: family.Theorem(Statement{
		Binders:    "∀h k s e:real.",
		Hypotheses: []string{"&0 < e"},
		Conclusion: "∃N:num. ∀n:num. " +
			"    N ≤ n ⇒ " +
			"    crossing_matrices(occupation_count(h * &n), " +
			"        occupation_count(k * &n), " +
			"        occupation_count((h + k + s + e) * &n), " +
			"        occupation_count((h + k - s + e) * &n))",
	}, func(a *Argument, h, k, s, e *Expr[Real], positive Fact) {
		_, above := a.UnpackAs[Nat](At(real_archimedean.ExistsNumAbove, a.TermAs[Real]("|h| + |k|")), "n₀")
		N, growth := a.UnpackAs[Nat](GroupPremises(positive, OccupationGrowth.At(
			a.TermAs[Real]("|h| + |k| + |s|"),
			e,
			a.TermAs[Nat]("2 * n₀"),
			a.TermAs[Nat]("3"))), "N")
		a.Take(N)
		n := a.FixAs[Nat]("n")
		past := a.Assume()
		scaled := a.Have(
			"the energies h·n and k·n are at most n₀·n",
			"h * &n ≤ &(n₀ * n) ∧ k * &n ≤ &(n₀ * n)",
			ByArith(
				above,
				At(real_order_ring.LessEqMulRight, h, a.TermAs[Real]("&n₀"), a.TermAs[Real]("&n")),
				At(real_order_ring.LessEqMulRight, k, a.TermAs[Real]("&n₀"), a.TermAs[Real]("&n"))))
		bounded := a.Have(
			"both channel energies h·n + k·n ± s·n are at most (|h| + |k| + |s|)·n",
			"h * &n + k * &n + s * &n ≤ (|h| + |k| + |s|) * &n ∧ "+
				"h * &n + k * &n - s * &n ≤ (|h| + |k| + |s|) * &n",
			ByArith(
				At(real_order_ring.LessEqMulRight, h, a.TermAs[Real]("|h|"), a.TermAs[Real]("&n")),
				At(real_order_ring.LessEqMulRight, k, a.TermAs[Real]("|k|"), a.TermAs[Real]("&n")),
				At(real_order_ring.LessEqMulRight, s, a.TermAs[Real]("|s|"), a.TermAs[Real]("&n")),
				At(
					real_order_ring.LessEqMulRight, a.TermAs[Real]("-s"), a.TermAs[Real]("|s|"), a.TermAs[Real]("&n"))))
		absorbed := a.Have(
			"past N the slack absorbs the padding of both channels",
			"(2 * (n₀ * n) + 1) ^ 3 * occupation_count(h * &n + k * &n + s * &n) ≤ "+
				"occupation_count((h + k + s + e) * &n) ∧ "+
				"(2 * (n₀ * n) + 1) ^ 3 * occupation_count(h * &n + k * &n - s * &n) ≤ "+
				"occupation_count((h + k - s + e) * &n)",
			ByArith(
				positive,
				bounded,
				past,
				growth.At(n, a.TermAs[Real]("h * &n + k * &n + s * &n")),
				growth.At(n, a.TermAs[Real]("h * &n + k * &n - s * &n")),
				OccupationMonotone.At(a.TermAs[Real]("h * &n + k * &n + s * &n + e * &n"),
					a.TermAs[Real]("(h + k + s + e) * &n")),
				OccupationMonotone.At(a.TermAs[Real]("h * &n + k * &n - s * &n + e * &n"),
					a.TermAs[Real]("(h + k - s + e) * &n"))))
		a.Show(
			"the padded crossing at energies h·n, k·n ≤ n₀·n, its channels enlarged by the slack",
			By(
				scaled,
				absorbed,
				PaddedCrossing.At(a.TermAs[Real]("h * &n"),
					a.TermAs[Real]("k * &n"),
					a.TermAs[Real]("s * &n"),
					a.TermAs[Nat]("n₀ * n")),
				CrossingMonotone.At(a.TermAs[Nat]("occupation_count(h * &n)"),
					a.TermAs[Nat]("occupation_count(k * &n)"),
					a.TermAs[Nat]("(2 * (n₀ * n) + 1) ^ 3 * occupation_count(h * &n + k * &n + s * &n)"),
					a.TermAs[Nat]("(2 * (n₀ * n) + 1) ^ 3 * occupation_count(h * &n + k * &n - s * &n)"),
					a.TermAs[Nat]("occupation_count((h + k + s + e) * &n)"),
					a.TermAs[Nat]("occupation_count((h + k - s + e) * &n)"))))
	}),
})}

// FermionFactors — the two factorizations the fermions give: the state counts at energies
// h·n and k·n cross through the counts at (h + k ± s + e)·n once n is large
// (ScaledCrossing), and there are Fock mode coefficients Y and binomial minors P
// (FockModesExist, MinorsExist) whose binomially weighted supercommutator, summed over
// the states below a cutoff, is the signed minor on the diagonal (FockSupercommutator),
// and stays so on states of one weight with its first factor read through fock_eval
// (FockEvalChannels).
var FermionFactors = fermionFactorsThm{family.Add(registry.ProofEntry{
	Name: "FermionFactors",
	Key:  "prop_22d7fa39b4432dd8",
	Reading: "On finite occupation states the binomially weighted supercommutator of the Fock mode " +
		"coefficients, with its first factor read through fock_eval or not, recovers the signed binomial " +
		"minor coefficient by coefficient. The two shifted channels factor the identity over the integers.",
	Build: family.Theorem(Statement{
		Binders: "∀h k s:real.",
		Conclusion: "(∀e:real. " +
			"    &0 < e ⇒ " +
			"    ∃N:num. ∀n:num. " +
			"        N ≤ n ⇒ " +
			"        crossing_matrices(occupation_count(h * &n), " +
			"            occupation_count(k * &n), " +
			"            occupation_count((h + k + s + e) * &n), " +
			"            occupation_count((h + k - s + e) * &n))) ∧ " +
			"(∃Y:(set(num) → int → set(num) → set(num) → int). ∃P:(set(num) → set(num) → int). " +
			"    fock_modes(Y) ∧ " +
			"    fock_minor(λi k:num. int_of_num(binomial(i + k, i)), P) ∧ " +
			"    (∀I J U V:set(num). ∀s₁:int. ∀L:num. " +
			"        finite(I) ∧ " +
			"        finite(J) ∧ " +
			"        finite(U) ∧ " +
			"        finite(V) ∧ " +
			"        0 < card(I) ∧ " +
			"        card(I) = card(J) ∧ " +
			"        2 * L + 2 = fock_weight(I) + fock_weight(J) ⇒ " +
			"        ∃N:num. ∀n:num. " +
			"            N ≤ n ⇒ " +
			"            U ∈ fock_cut(n) ∧ " +
			"            V ∈ fock_cut(n) ∧ " +
			"            (-int_of_num(1)) ^ (binomial(card(I), 2) + Σ_{i∈I} i) * " +
			"            P(I, J) * " +
			"            COND(U = V, int_of_num(1), int_of_num(0)) = " +
			"            fock_weighted_supercommutator(Y, n, I, J, L, s₁, s₁, U, V) ∧ " +
			"            (fock_weight(U) = fock_weight(V) ⇒ " +
			"                (-int_of_num(1)) ^ (binomial(card(I), 2) + Σ_{i∈I} i) * " +
			"                P(I, J) * " +
			"                COND(U = V, int_of_num(1), int_of_num(0)) = " +
			"                Σ_{a<L + 1} (-int_of_num(1)) ^ a * " +
			"                int_of_num(binomial(L, a)) * " +
			"                (Σ_{Z∈fock_cut(n)} fock_eval(Y, I, U, Z) * Y(J, s₁ - int_of_num(a), Z, V) - " +
			"                    (-int_of_num(1)) ^ (card(I) * card(J)) * " +
			"                    Σ_{Z∈fock_cut(n)} Y(J, s₁ - int_of_num(a), U, Z) * " +
			"                    fock_eval(Y, I, Z, V)))))",
	}, func(a *Argument, h, k, s *Expr[Real]) {
		a.Show(
			"the crossing at scaled energies, and the Fock modes with the binomial minors",
			SplitConj(
				Case(
					"the states of energy at most h·n and k·n cross through the slackened channels",
					By(At(ScaledCrossing, h, k, s))),
				Case(
					"the Fock mode coefficients and the binomial minors",
					Derive(func(b *Argument) {
						Y, modes := b.Unpack(fock_space.FockModesExist, "Y")
						P, minor := b.Unpack(
							fermion_channels.MinorsExist.At(
								b.TermAs[Fun2[Nat, Nat, Int]]("λi k:num. int_of_num(binomial(i + k, i))")),
							"P")
						b.Take(Y)
						b.Take(P)
						b.Show(
							"recover the minor from the supercommutator, with the first factor evaluated or not",
							SplitConj(
								Case(
									"Y is a family of Fock modes and P of binomial minors",
									By(modes, minor)),
								Case(
									"past a cutoff N the supercommutator stabilizes, and on "+
										"states of one weight its first factor may be evaluated",
									Derive(func(c *Argument) {
										I := c.FixAs[Set[Nat]]("I")
										J := c.FixAs[Set[Nat]]("J")
										U := c.FixAs[Set[Nat]]("U")
										V := c.FixAs[Set[Nat]]("V")
										s1 := c.FixAs[Int]("s₁")
										L := c.FixAs[Nat]("L")
										held := c.Assume()
										N, stable := c.Unpack(
											GroupPremises(modes, minor, held, At(fock_space.FockSupercommutator, Y, P, I, J, U, V, s1, L)), "N")
										c.Take(N)
										n := c.FixAs[Nat]("n")
										past := c.Assume()
										c.Show(
											"FockSupercommutator past N, and FockEvalChannels at the cutoff n",
											By(modes, held, stable.At(n), past, At(fock_space.FockEvalChannels, Y, I, J, U, V, s1, L, n)))
									}))))
					}))))
	}),
})}
