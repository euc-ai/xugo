package disk_bundle_round

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/disk_compression/disk_knit"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/registry"
)

// BundleRound — one round on a bundle: when every old configuration of every occurrence is cut
// into parts, the new configurations over it are the expansions of the choices of one alternative
// for each part, and the weights are sums over labellings of products of part values that expand
// in the alternatives' values, the bundle sum of the new configurations at the clipped gate is
// within 2^(-2N) modulo 2 of the bundle sum of the old configurations at the gate G, and every
// tuple of new configurations that the clipped gate accepts has a times its volume at most N and
// its exponent at least −D.
//
// The tuples of configurations, one for each occurrence, are the terms of FibredRound, and the
// pairs of an occurrence and a part of its configuration the parts of a tuple. The round's
// hypotheses on one occurrence give the fibres of the new tuples over the old ones and the
// count of the old tuples of small volume (bundleFibres), the sums of a tuple over its pairs
// (bundleOldSums, bundleNewSums) and its weight as a sum over the tuples of labellings
// (bundleWeights); the hypotheses on a descriptor are read at the pairs, and FibredRound at
// these data is the statement.
var BundleRound = bundleRoundThm{family.Add(registry.ProofEntry{
	Name: "BundleRound",
	Key:  "prop_d13771f16995ad96",
	Reading: "J is the set of occurrences of a bundle and b its exterior exponent. At occurrence " +
		"i, O(i) and Q(i) are the old and the new configurations, sets of records with masses μ and " +
		"μ', exponents e and e', gate charges c and c' and weights ω and ω' of a whole configuration; " +
		"R(i) holds the old records, fewer than 2^u of them. π(i) sends a new configuration to the old " +
		"one under it. An old configuration T is cut into the parts P(i, T), descriptors of X₀(i); a " +
		"descriptor x has r(i, x) alternatives, mass m, old exponent η and old charges γ, t terminals " +
		"and s stubs, and its alternative j has mass m' and exponent shift ε and is charged ClipGate's " +
		"tariff at density 2δ, window L and width w. ξ(i, T) expands a choice of alternatives into a " +
		"new configuration, Λ(i, T) are the labellings the weights sum over, at most 2^(H·s) of them " +
		"for s stubs, and φ and ψ the values of a part and of its alternatives at a labelling, bounded " +
		"by 2^(F·w). n(i) bounds the terminals of occurrence i; N is the round's quota, a the shrink " +
		"factor and D the depth. A tuple of labellings takes an arbitrary label off the occurrences.",
	Build: family.Sections(Statement{
		Binders: "∀J:set(num). " +
			"∀O:(num → set(set(A))). " +
			"∀Q:(num → set(set(B))). " +
			"∀R:(num → set(A)). " +
			"∀π:(num → set(B) → set(A)). " +
			"∀X₀:(num → set(C)). " +
			"∀P:(num → set(A) → set(C)). " +
			"∀ξ:(num → set(A) → (C → num) → set(B)). " +
			"∀Λ:(num → set(A) → set(E)). " +
			"∀ω:(num → set(A) → int). " +
			"∀ω':(num → set(B) → int). " +
			"∀φ:(num → set(A) → E → C → int). " +
			"∀ψ:(num → set(A) → E → C → num → int). " +
			"∀μ:(num → A → num). " +
			"∀μ':(num → B → num). " +
			"∀e:(num → A → int). " +
			"∀e':(num → B → int). " +
			"∀c:(num → A → num → int). " +
			"∀c':(num → B → num → int). " +
			"∀r m t s:(num → C → num). " +
			"∀m':(num → C → num → num). " +
			"∀η:(num → C → int). " +
			"∀ε γ:(num → C → num → int). " +
			"∀G:disk_gate. " +
			"∀n:(num → num). " +
			"∀a K δ F L w u H N D:num. " +
			"∀b:int.",
		Hypotheses: []string{
			"finite(J)",
			"card(J) ≤ N",
			"0 < a",
			"0 < δ",
			"0 < w",
			"0 < u",
			"8 * (2 * δ) * (F + 2) ≤ L",
			"H + 2 * u + 2 ≤ F * w",
			"2 * L * w * N ≤ D",
			"4 * a * K * Σ_{i∈J} n(i) ≤ N",
			"∀i:num. i ∈ J ⇒ finite(R(i)) ∧ card(R(i)) < 2 ^ u",
			"∀i:num. ∀q:A. i ∈ J ∧ q ∈ R(i) ⇒ 0 < μ(i, q)",
			"∀i:num. i ∈ J ⇒ finite(Q(i))",
			"∀i:num. ∀S:set(B). i ∈ J ∧ S ∈ Q(i) ⇒ π(i, S) ∈ O(i)",
			"∀i:num. ∀T:set(A). i ∈ J ∧ T ∈ O(i) ⇒ T ⊆ R(i) ∧ finite(P(i, T)) ∧ P(i, T) ⊆ X₀(i)",
			"∀i:num. ∀T:set(A). " +
				"    i ∈ J ∧ T ∈ O(i) ⇒ " +
				"    bijective_on(«choices»(i, T), {S:set(B) | S ∈ Q(i) ∧ π(i, S) = T}, ξ(i, T))",
			"∀i:num. ∀T:set(A). i ∈ J ∧ T ∈ O(i) ⇒ Σ_{q∈T} μ(i, q) = Σ_{x∈P(i, T)} m(i, x)",
			"∀i:num. ∀T:set(A). i ∈ J ∧ T ∈ O(i) ⇒ Σ_{q∈T} e(i, q) = Σ_{x∈P(i, T)} η(i, x)",
			"∀i k:num. ∀T:set(A). " +
				"    i ∈ J ∧ T ∈ O(i) ∧ k < G.size ⇒ Σ_{q∈T} c(i, q, k) = Σ_{x∈P(i, T)} γ(i, x, k)",
			"∀i:num. ∀T:set(A). i ∈ J ∧ T ∈ O(i) ⇒ Σ_{x∈P(i, T)} t(i, x) ≤ n(i)",
			"∀i:num. ∀T:set(A). i ∈ J ∧ T ∈ O(i) ⇒ 36 * a * Σ_{x∈P(i, T)} s(i, x) ≤ Σ_{q∈T} μ(i, q)",
			"∀i:num. ∀T:set(A). ∀z:(C → num). " +
				"    i ∈ J ∧ T ∈ O(i) ∧ z ∈ «choices»(i, T) ⇒ " +
				"    Σ_{q∈ξ(i, T, z)} μ'(i, q) = Σ_{x∈P(i, T)} m'(i, x, z(x))",
			"∀i:num. ∀T:set(A). ∀z:(C → num). " +
				"    i ∈ J ∧ T ∈ O(i) ∧ z ∈ «choices»(i, T) ⇒ " +
				"    Σ_{q∈ξ(i, T, z)} e'(i, q) = Σ_{x∈P(i, T)} (η(i, x) + ε(i, x, z(x)))",
			"∀i k:num. ∀T:set(A). ∀z:(C → num). " +
				"    i ∈ J ∧ T ∈ O(i) ∧ z ∈ «choices»(i, T) ∧ k < G.size + 4 ⇒ " +
				"    Σ_{q∈ξ(i, T, z)} c'(i, q, k) = Σ_{x∈P(i, T)} «tariff»(i, x, z(x), k)",
			"∀i:num. ∀T:set(A). " +
				"    i ∈ J ∧ T ∈ O(i) ⇒ finite(Λ(i, T)) ∧ card(Λ(i, T)) ≤ 2 ^ (H * Σ_{x∈P(i, T)} s(i, x))",
			"∀i:num. ∀T:set(A). i ∈ J ∧ T ∈ O(i) ⇒ ω(i, T) = Σ_{ζ∈Λ(i, T)} Π_{x∈P(i, T)} φ(i, T, ζ, x)",
			"∀i:num. ∀T:set(A). ∀z:(C → num). " +
				"    i ∈ J ∧ T ∈ O(i) ∧ z ∈ «choices»(i, T) ⇒ " +
				"    ω'(i, ξ(i, T, z)) = Σ_{ζ∈Λ(i, T)} Π_{x∈P(i, T)} ψ(i, T, ζ, x, z(x))",
			"∀i:num. ∀T:set(A). ∀ζ:E. ∀x:C. " +
				"    i ∈ J ∧ T ∈ O(i) ∧ ζ ∈ Λ(i, T) ∧ x ∈ P(i, T) ⇒ " +
				"    |φ(i, T, ζ, x)| ≤ 2 ^ (F * w) ∧ " +
				"    real_of_int(φ(i, T, ζ, x)) = " +
				"    Σ_{j<r(i, x)} real_zpow(&2, ε(i, x, j)) * real_of_int(ψ(i, T, ζ, x, j))",
			"∀i:num. ∀T:set(A). ∀ζ:E. ∀x:C. ∀j:num. " +
				"    i ∈ J ∧ T ∈ O(i) ∧ ζ ∈ Λ(i, T) ∧ x ∈ P(i, T) ∧ j < r(i, x) ⇒ |ψ(i, T, ζ, x, j)| ≤ 2 ^ (F * w)",
			"∀Y:(num → set(A)). " +
				"    Y ∈ disk_accepted_tuples(J, O, e, c, G, b) ∧ Π_{i∈J} ω(i, Y(i)) ≠ &0 ⇒ " +
				"    Σ_{i∈J} Σ_{q∈Y(i)} μ(i, q) ≤ N",
			"∀i:num. ∀x:C. i ∈ J ∧ x ∈ X₀(i) ⇒ 0 < m(i, x) ∧ r(i, x) ≤ 2 ^ (F * w)",
			"∀i:num. ∀x:C. ∀j:num. i ∈ J ∧ x ∈ X₀(i) ∧ j < r(i, x) ⇒ -&(L * w) ≤ ε(i, x, j)",
			"∀i:num. ∀x:C. ∀j:num. " +
				"    i ∈ J ∧ x ∈ X₀(i) ∧ j < r(i, x) ⇒ " +
				"    4 * a * m'(i, x, j) ≤ " +
				"    m(i, x) + " +
				"    4 * a * K * t(i, x) + " +
				"    36 * a * s(i, x) + " +
				"    δ * (disk_low_shift(L * w, ε(i, x, j)) + disk_high_shift(2 * (2 * δ) * L * w, ε(i, x, j)))",
		},
		Conclusion: "real_near(1, " +
			"    &1 / &2 ^ (2 * N), " +
			"    disk_bundle_sum(J, O, e, ω, c, G, b), " +
			"    disk_bundle_sum(J, Q, e', ω', c', disk_clip_gate(G, N, L * w * N), b)) ∧ " +
			"(∀Y:(num → set(B)). " +
			"    Y ∈ disk_accepted_tuples(J, Q, e', c', disk_clip_gate(G, N, L * w * N), b) ⇒ " +
			"    a * Σ_{i∈J} Σ_{q∈Y(i)} μ'(i, q) ≤ N ∧ -&D ≤ b + Σ_{i∈J} Σ_{q∈Y(i)} e'(i, q))",
		Abbrev: Abbrev{
			{Name: "choices", Text: "λi:num. λT:set(A). " +
				"    indexed_functions(P(i, T), λx:C. 0, λx:C. {j:num | j < r(i, x)})"},
			{Name: "tariff", Text: "λi:num. λx:C. λj:num. λk:num. " +
				"    disk_clip_tariff(G.size, " +
				"        γ(i, x), " +
				"        η(i, x), " +
				"        &m(i, x), " +
				"        &(2 * δ * disk_low_shift(L * w, ε(i, x, j))), " +
				"        k)"},
			{Name: "old tuples", Text: "indexed_functions(J, λi:num. ∅, O)"},
			{Name: "new tuples", Text: "indexed_functions(J, λi:num. ∅, Q)"},
			{Name: "old accepted", Text: "disk_accepted_tuples(J, O, e, c, G, b)"},
			{Name: "small tuples", Text: "{Y:num → set(A) | " +
				"    Y ∈ «old tuples» ∧ Σ_{i∈J} Σ_{q∈Y(i)} μ(i, q) ≤ N}"},
			{Name: "small accepted", Text: "{Y:num → set(A) | " +
				"    Y ∈ «old accepted» ∧ Σ_{i∈J} Σ_{q∈Y(i)} μ(i, q) ≤ N}"},
			{Name: "pairs", Text: "λY:(num → set(A)). " +
				"    {p:prod(num, C) | fst(p) ∈ J ∧ snd(p) ∈ P(fst(p), Y(fst(p)))}"},
			{Name: "joint", Text: "λY:(num → set(A)). " +
				"    indexed_functions(«pairs»(Y), " +
				"        λp:prod(num, C). 0, " +
				"        λp:prod(num, C). {j:num | j < r(fst(p), snd(p))})"},
			{Name: "tuple", Text: "λY:(num → set(A)). λz:(prod(num, C) → num). λi:num. " +
				"    COND(i ∈ J, ξ(i, Y(i), λx:C. z((i, x))), ∅)"},
			{Name: "under", Text: "λS:(num → set(B)). λi:num. COND(i ∈ J, π(i, S(i)), ∅)"},
			{Name: "labellings", Text: "λY:(num → set(A)). " +
				"    indexed_functions(J, λi:num. εy:E. ⊤, λi:num. Λ(i, Y(i)))"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		fibresOf := bundleFibres(ctx)
		oldSumsOf := bundleOldSums(ctx)
		newSumsOf := bundleNewSums(ctx)
		weightsOf := bundleWeights(ctx)
		return ctx.Theorem(headline, func(
			arg *Argument,
			J *Expr[Set[Nat]],
			O *Arrow[Nat, Set[Set[A]]],
			Q *Arrow[Nat, Set[Set[B]]],
			R *Arrow[Nat, Set[A]],
			π *Arrow2[Nat, Set[B], Set[A]],
			X0 *Arrow[Nat, Set[C]],
			P *Arrow2[Nat, Set[A], Set[C]],
			ξ *Expr[Fun3[Nat, Set[A], Fun[C, Nat], Set[B]]],
			Λ *Arrow2[Nat, Set[A], Set[E]],
			ω *Arrow2[Nat, Set[A], Int],
			ωPrime *Arrow2[Nat, Set[B], Int],
			φ *Expr[Fun[Nat, Fun3[Set[A], E, C, Int]]],
			ψ *Expr[Fun2[Nat, Set[A], Fun3[E, C, Nat, Int]]],
			μ *Arrow2[Nat, A, Nat],
			μPrime *Arrow2[Nat, B, Nat],
			e *Arrow2[Nat, A, Int],
			ePrime *Arrow2[Nat, B, Int],
			c *Expr[Fun3[Nat, A, Nat, Int]],
			cPrime *Expr[Fun3[Nat, B, Nat, Int]],
			r, m, t, s *Arrow2[Nat, C, Nat],
			mPrime *Expr[Fun3[Nat, C, Nat, Nat]],
			η *Arrow2[Nat, C, Int],
			ε, γ *Expr[Fun3[Nat, C, Nat, Int]],
			G *Expr[disk_knit.DiskGate],
			n *Arrow[Nat, Nat],
			a, K, δ, F, L, w, u, H, N, D *Expr[Nat],
			b *Expr[Int],
			finiteJ, fewOccurrences, shrinks, dense, wide, recordWidth, window, errorBudget, depth Fact,
			terminalBudget, records, positiveMass, finiteNew, under, cut, fibres Fact,
			masses, exponents, charges, terminals, stubs, newMasses, newExponents, newCharges Fact,
			labels, weights, newWeights, partValues, alternativeValues, oldBudget Fact,
			alternatives, shifts, tariff Fact,
		) {
			gateSize := arg.TermAs[Nat]("G.size")
			expansions := arg.Have(
				"the new configurations over an old one are the one-to-one image of its choices",
				Statement{
					Binders: "∀i:num. ∀T:set(A).",
					Hypotheses: []string{
						"i ∈ J",
						"T ∈ O(i)",
					},
					Conclusion: "{S:set(B) | S ∈ Q(i) ∧ π(i, S) = T} = image(ξ(i, T), «choices»(i, T)) ∧ " +
						"injective_on(«choices»(i, T), ξ(i, T))",
				},
				Unfold(functions.BijectiveOnDef),
				By(fibres))
			// The tuples of configurations, one for each occurrence, are the terms of
			// FibredRound, and the pairs of an occurrence and a part the parts of a tuple.
			tuples := arg.Conjuncts(
				GroupPremises(
					finiteJ,
					fewOccurrences,
					recordWidth,
					records,
					positiveMass,
					finiteNew,
					under,
					cut,
					expansions,
					At(fibresOf, J, O, Q, R, π, X0, P, ξ, μ, r, u, N)),
				"the old tuples are finitely many",
				"the new tuples are finitely many",
				"the old tuples of volume at most N number at most 2^(2uN)",
				"the old configurations under a new tuple form an old tuple",
				"the new tuples over an old tuple are the expansions of its joint choices, one for each")
			finiteOld, finiteNewTuples, fewSmall, underOld, fibresOver :=
				tuples[0], tuples[1], tuples[2], tuples[3], tuples[4]
			joints := arg.Have(
				"so the expansion of an old tuple is one to one from its joint choices onto the new tuples over it",
				Statement{
					Binders: "∀Y:(num → set(A)).",
					Hypotheses: []string{
						"Y ∈ «old tuples»",
					},
					Conclusion: "bijective_on(«joint»(Y), " +
						"    {S:num → set(B) | S ∈ «new tuples» ∧ «under»(S) = Y}, " +
						"    «tuple»(Y))",
				},
				Unfold(functions.BijectiveOnDef),
				By(fibresOver))
			oldSums := arg.Have(
				"an old tuple has finitely many pairs, of descriptors; its volume, "+
					"exponent and charges are sums over them, within the two budgets",
				Statement{
					Binders: "∀Y:(num → set(A)).",
					Hypotheses: []string{
						"Y ∈ «old tuples»",
					},
					Conclusion: "finite(«pairs»(Y)) ∧ " +
						"(∀x:prod(num, C). " +
						"    x ∈ «pairs»(Y) ⇒ " +
						"    fst(x) ∈ J ∧ Y(fst(x)) ∈ O(fst(x)) ∧ snd(x) ∈ P(fst(x), Y(fst(x))) ∧ snd(x) ∈ X₀(fst(x))) ∧ " +
						"Σ_{i∈J} Σ_{q∈Y(i)} μ(i, q) = Σ_{x∈«pairs»(Y)} m(fst(x), snd(x)) ∧ " +
						"Σ_{i∈J} Σ_{q∈Y(i)} e(i, q) = Σ_{x∈«pairs»(Y)} η(fst(x), snd(x)) ∧ " +
						"(∀k:num. k < G.size ⇒ Σ_{i∈J} Σ_{q∈Y(i)} c(i, q, k) = Σ_{x∈«pairs»(Y)} γ(fst(x), snd(x), k)) ∧ " +
						"4 * a * K * Σ_{x∈«pairs»(Y)} t(fst(x), snd(x)) ≤ N ∧ " +
						"36 * a * Σ_{x∈«pairs»(Y)} s(fst(x), snd(x)) ≤ Σ_{i∈J} Σ_{q∈Y(i)} μ(i, q)",
				},
				By(
					finiteJ,
					terminalBudget,
					cut,
					masses,
					exponents,
					charges,
					terminals,
					stubs,
					At(oldSumsOf, J, O, R, X0, P, μ, e, c, m, t, s, η, γ, n, a, K, gateSize, N)))
			finiteCut := arg.Have(
				"an old configuration is cut into finitely many parts",
				"∀i:num. ∀T:set(A). i ∈ J ∧ T ∈ O(i) ⇒ finite(P(i, T))",
				By(cut))
			newSums := arg.Have(
				"the tuple of expansions of a joint choice has volume, exponent and "+
					"charges the sums over the pairs of those of the chosen alternatives",
				Statement{
					Binders: "∀Y:(num → set(A)). ∀Z:(prod(num, C) → num).",
					Hypotheses: []string{
						"Y ∈ «old tuples»",
						"Z ∈ «joint»(Y)",
					},
					Conclusion: "Σ_{i∈J} Σ_{q∈«tuple»(Y, Z, i)} μ'(i, q) = " +
						"Σ_{x∈«pairs»(Y)} m'(fst(x), snd(x), Z(x)) ∧ " +
						"Σ_{i∈J} Σ_{q∈«tuple»(Y, Z, i)} e'(i, q) = " +
						"Σ_{x∈«pairs»(Y)} (η(fst(x), snd(x)) + ε(fst(x), snd(x), Z(x))) ∧ " +
						"(∀k:num. " +
						"    k < G.size + 4 ⇒ " +
						"    Σ_{i∈J} Σ_{q∈«tuple»(Y, Z, i)} c'(i, q, k) = " +
						"    Σ_{x∈«pairs»(Y)} «tariff»(fst(x), snd(x), Z(x), k))",
				},
				By(
					finiteJ,
					finiteCut,
					newMasses,
					newExponents,
					newCharges,
					At(
						newSumsOf,
						J,
						O,
						P,
						ξ,
						μPrime,
						ePrime,
						cPrime,
						r,
						mPrime,
						η,
						ε,
						arg.TermAs[Fun[Nat, Fun3[C, Nat, Nat, Int]]]("«tariff»"),
						gateSize)))
			weightSums := arg.Have(
				"an old tuple has few tuples of labellings, and its weight and the "+
					"weights of its expansions are sums over them of products over the pairs",
				Statement{
					Binders: "∀Y:(num → set(A)).",
					Hypotheses: []string{
						"Y ∈ «old tuples»",
					},
					Conclusion: "finite(«labellings»(Y)) ∧ " +
						"card(«labellings»(Y)) ≤ 2 ^ (H * Σ_{x∈«pairs»(Y)} s(fst(x), snd(x))) ∧ " +
						"(∀y:(num → E). ∀x:prod(num, C). " +
						"    y ∈ «labellings»(Y) ∧ x ∈ «pairs»(Y) ⇒ y(fst(x)) ∈ Λ(fst(x), Y(fst(x)))) ∧ " +
						"Π_{i∈J} ω(i, Y(i)) = " +
						"Σ_{y∈«labellings»(Y)} Π_{x∈«pairs»(Y)} φ(fst(x), Y(fst(x)), y(fst(x)), snd(x)) ∧ " +
						"(∀Z:(prod(num, C) → num). " +
						"    Z ∈ «joint»(Y) ⇒ " +
						"    Π_{i∈J} ω'(i, «tuple»(Y, Z, i)) = " +
						"    Σ_{y∈«labellings»(Y)} Π_{x∈«pairs»(Y)} ψ(fst(x), Y(fst(x)), y(fst(x)), snd(x), Z(x)))",
				},
				By(
					finiteJ,
					finiteCut,
					labels,
					weights,
					newWeights,
					At(weightsOf, J, O, P, ξ, Λ, ω, ωPrime, φ, ψ, r, s, H)))

			// The error budget and the count of the accepted old tuples of small volume.
			slack := arg.Have(
				"N times the label, count and slack bits is within N times the error budget",
				"H * N + 2 * u * N + 2 * N ≤ F * w * N",
				ByArith(errorBudget))
			smallAccepted := arg.TermAs[Set[Fun[Nat, Set[A]]]]("«small accepted»")
			small := arg.TermAs[Set[Fun[Nat, Set[A]]]]("«small tuples»")
			nested := arg.Have(
				"an accepted old tuple of volume at most N is an old tuple of volume at most N",
				"«small accepted» ⊆ «small tuples» ∧ «small tuples» ⊆ «old tuples»",
				BySets())
			finiteSmall := arg.Have(
				"the old tuples of volume at most N are finitely many",
				"finite(«small tuples»)",
				By(
					finiteOld,
					nested,
					finite_set.FiniteSubset.At(small, arg.TermAs[Set[Fun[Nat, Set[A]]]]("«old tuples»"))))
			fewAccepted := arg.Have(
				"so the accepted old tuples of volume at most N number at most 2^(2uN)",
				"card(«small accepted») ≤ 2 ^ (2 * u * N)",
				ByArith(fewSmall, nested, finiteSmall, cardinality.CardSubset.At(smallAccepted, small)))

			// The hypotheses on a descriptor of an occurrence, read at the pairs of a tuple.
			pairIn := arg.Have(
				"a pair of a tuple is an occurrence with a part of its configuration, a descriptor",
				Statement{
					Binders: "∀Y:(num → set(A)). ∀x:prod(num, C).",
					Hypotheses: []string{
						"Y ∈ «old tuples»",
						"x ∈ «pairs»(Y)",
					},
					Conclusion: "fst(x) ∈ J ∧ " +
						"Y(fst(x)) ∈ O(fst(x)) ∧ " +
						"snd(x) ∈ P(fst(x), Y(fst(x))) ∧ " +
						"snd(x) ∈ X₀(fst(x))",
				},
				By(oldSums))
			labelIn := arg.Have(
				"a tuple of labellings labels the configuration at the occurrence of every pair",
				Statement{
					Binders: "∀Y:(num → set(A)). ∀y:(num → E). ∀x:prod(num, C).",
					Hypotheses: []string{
						"Y ∈ «old tuples»",
						"y ∈ «labellings»(Y)",
						"x ∈ «pairs»(Y)",
					},
					Conclusion: "y(fst(x)) ∈ Λ(fst(x), Y(fst(x)))",
				},
				By(weightSums))
			partValuesAt := arg.Have(
				"the value of a pair at a tuple of labellings is "+
					"bounded and expands in the values of its alternatives",
				Statement{
					Binders: "∀Y:(num → set(A)). ∀y:(num → E). ∀x:prod(num, C).",
					Hypotheses: []string{
						"Y ∈ «old tuples»",
						"y ∈ «labellings»(Y)",
						"x ∈ «pairs»(Y)",
					},
					Conclusion: "|φ(fst(x), Y(fst(x)), y(fst(x)), snd(x))| ≤ 2 ^ (F * w) ∧ " +
						"real_of_int(φ(fst(x), Y(fst(x)), y(fst(x)), snd(x))) = " +
						"Σ_{j<r(fst(x), snd(x))} real_zpow(&2, ε(fst(x), snd(x), j)) * " +
						"real_of_int(ψ(fst(x), Y(fst(x)), y(fst(x)), snd(x), j))",
				},
				By(pairIn, labelIn, partValues))
			alternativeValuesAt := arg.Have(
				"the values of the alternatives of a pair are bounded",
				Statement{
					Binders: "∀Y:(num → set(A)). ∀y:(num → E). ∀x:prod(num, C). ∀j:num.",
					Hypotheses: []string{
						"Y ∈ «old tuples»",
						"y ∈ «labellings»(Y)",
						"x ∈ «pairs»(Y)",
						"j < r(fst(x), snd(x))",
					},
					Conclusion: "|ψ(fst(x), Y(fst(x)), y(fst(x)), snd(x), j)| ≤ 2 ^ (F * w)",
				},
				By(pairIn, labelIn, alternativeValues))
			alternativesAt := arg.Have(
				"a pair has positive mass and at most 2^(Fw) alternatives",
				Statement{
					Binders: "∀Y:(num → set(A)). ∀x:prod(num, C).",
					Hypotheses: []string{
						"Y ∈ «old tuples»",
						"x ∈ «pairs»(Y)",
					},
					Conclusion: "0 < m(fst(x), snd(x)) ∧ r(fst(x), snd(x)) ≤ 2 ^ (F * w)",
				},
				By(pairIn, alternatives))
			shiftsAt := arg.Have(
				"the exponent shift of an alternative of a pair is at least −Lw",
				Statement{
					Binders: "∀Y:(num → set(A)). ∀x:prod(num, C). ∀j:num.",
					Hypotheses: []string{
						"Y ∈ «old tuples»",
						"x ∈ «pairs»(Y)",
						"j < r(fst(x), snd(x))",
					},
					Conclusion: "-&(L * w) ≤ ε(fst(x), snd(x), j)",
				},
				By(pairIn, shifts))
			tariffAt := arg.Have(
				"the mass of an alternative of a pair is within the tariff",
				Statement{
					Binders: "∀Y:(num → set(A)). ∀x:prod(num, C). ∀j:num.",
					Hypotheses: []string{
						"Y ∈ «old tuples»",
						"x ∈ «pairs»(Y)",
						"j < r(fst(x), snd(x))",
					},
					Conclusion: "4 * a * m'(fst(x), snd(x), j) ≤ " +
						"m(fst(x), snd(x)) + " +
						"4 * a * K * t(fst(x), snd(x)) + " +
						"36 * a * s(fst(x), snd(x)) + " +
						"δ * " +
						"(disk_low_shift(L * w, ε(fst(x), snd(x), j)) + " +
						"    disk_high_shift(2 * (2 * δ) * L * w, ε(fst(x), snd(x), j)))",
				},
				By(pairIn, tariff))
			// FibredRound at the tuples: the volume, exponent, charges and weight of a tuple
			// are the sums and the product over the occurrences.
			arg.Show(
				"the round over the fibres of the tuples of new configurations over the old ones",
				Unfold(disk_knit.DiskBundleSumDef),
				Unfold(disk_knit.DiskAcceptedTuplesDef),
				By(
					shrinks,
					dense,
					wide,
					window,
					depth,
					oldBudget,
					finiteOld,
					finiteNewTuples,
					underOld,
					joints,
					slack,
					fewAccepted,
					oldSums,
					newSums,
					weightSums,
					partValuesAt,
					alternativeValuesAt,
					alternativesAt,
					shiftsAt,
					tariffAt,
					At(
						FibredRound,
						arg.TermAs[Set[Fun[Nat, Set[A]]]]("«old tuples»"),
						arg.TermAs[Set[Fun[Nat, Set[B]]]]("«new tuples»"),
						arg.TermAs[Fun[Fun[Nat, Set[B]], Fun[Nat, Set[A]]]]("«under»"),
						arg.TermAs[Fun[Fun[Nat, Set[A]], Set[Prod[Nat, C]]]]("«pairs»"),
						arg.TermAs[Fun2[Fun[Nat, Set[A]], Fun[Prod[Nat, C], Nat], Fun[Nat, Set[B]]]]("«tuple»"),
						arg.TermAs[Fun[Fun[Nat, Set[A]], Set[Fun[Nat, E]]]]("«labellings»"),
						arg.TermAs[Fun[Fun[Nat, Set[A]], Nat]]("λY:(num → set(A)). Σ_{i∈J} Σ_{q∈Y(i)} μ(i, q)"),
						arg.TermAs[Fun[Fun[Nat, Set[B]], Nat]]("λY:(num → set(B)). Σ_{i∈J} Σ_{q∈Y(i)} μ'(i, q)"),
						arg.TermAs[Fun[Fun[Nat, Set[A]], Int]]("λY:(num → set(A)). Σ_{i∈J} Σ_{q∈Y(i)} e(i, q)"),
						arg.TermAs[Fun[Fun[Nat, Set[A]], Int]]("λY:(num → set(A)). Π_{i∈J} ω(i, Y(i))"),
						arg.TermAs[Fun[Fun[Nat, Set[B]], Int]]("λY:(num → set(B)). Σ_{i∈J} Σ_{q∈Y(i)} e'(i, q)"),
						arg.TermAs[Fun[Fun[Nat, Set[B]], Int]]("λY:(num → set(B)). Π_{i∈J} ω'(i, Y(i))"),
						arg.TermAs[Fun2[Fun[Nat, Set[A]], Nat, Int]](
							"λY:(num → set(A)). λk:num. Σ_{i∈J} Σ_{q∈Y(i)} c(i, q, k)"),
						arg.TermAs[Fun2[Fun[Nat, Set[B]], Nat, Int]](
							"λY:(num → set(B)). λk:num. Σ_{i∈J} Σ_{q∈Y(i)} c'(i, q, k)"),
						arg.TermAs[Fun3[Fun[Nat, Set[A]], Fun[Nat, E], Prod[Nat, C], Int]](
							"λY:(num → set(A)). λy:(num → E). λx:prod(num, C). φ(fst(x), Y(fst(x)), y(fst(x)), snd(x))"),
						arg.TermAs[Fun3[Fun[Nat, Set[A]], Fun[Nat, E], Prod[Nat, C], Fun[Nat, Int]]](
							"λY:(num → set(A)). λy:(num → E). λx:prod(num, C). λj:num. "+
								"    ψ(fst(x), Y(fst(x)), y(fst(x)), snd(x), j)"),
						arg.TermAs[Fun2[Fun[Nat, Set[A]], Prod[Nat, C], Nat]](
							"λY:(num → set(A)). λx:prod(num, C). r(fst(x), snd(x))"),
						arg.TermAs[Fun2[Fun[Nat, Set[A]], Prod[Nat, C], Nat]](
							"λY:(num → set(A)). λx:prod(num, C). m(fst(x), snd(x))"),
						arg.TermAs[Fun2[Fun[Nat, Set[A]], Prod[Nat, C], Nat]](
							"λY:(num → set(A)). λx:prod(num, C). t(fst(x), snd(x))"),
						arg.TermAs[Fun2[Fun[Nat, Set[A]], Prod[Nat, C], Nat]](
							"λY:(num → set(A)). λx:prod(num, C). s(fst(x), snd(x))"),
						arg.TermAs[Fun3[Fun[Nat, Set[A]], Prod[Nat, C], Nat, Nat]](
							"λY:(num → set(A)). λx:prod(num, C). λj:num. m'(fst(x), snd(x), j)"),
						arg.TermAs[Fun2[Fun[Nat, Set[A]], Prod[Nat, C], Int]](
							"λY:(num → set(A)). λx:prod(num, C). η(fst(x), snd(x))"),
						arg.TermAs[Fun3[Fun[Nat, Set[A]], Prod[Nat, C], Nat, Int]](
							"λY:(num → set(A)). λx:prod(num, C). λj:num. ε(fst(x), snd(x), j)"),
						arg.TermAs[Fun3[Fun[Nat, Set[A]], Prod[Nat, C], Nat, Int]](
							"λY:(num → set(A)). λx:prod(num, C). γ(fst(x), snd(x))"),
						G,
						a,
						K,
						δ,
						F,
						L,
						w,
						arg.TermAs[Nat]("2 * u * N"),
						H,
						N,
						D,
						b)))
		})
	}),
})}
