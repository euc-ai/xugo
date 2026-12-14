package ordered_windows

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring"
	"github.com/euc-ai/xugo/library/registry"
)

var BlockOperators = blockOperatorsThm{family.Add(registry.ProofEntry{
	Name: "BlockOperators",
	Key:  "prop_960d3dfa6cf631ef",
	Reading: "Finite block products and ordered square-zero convolutions " +
		"are associative over a unital ring. Equal slot colors reduce " +
		"convolution to multiplicities weighted by the number of subset choices.",
	Deps: []registry.EntryLike{
		ring.EndomorphismRingOn,
		ring.MulAssocOn,
		ring.LeftDistribSumOn,
		ring.RightDistribSumOn,
		finite_sum.ModuleSumSwap,
	},
	Build: family.Card(Statement{
		Binders: "∀R:ring_ops(A). " +
			"∀n:num. " +
			"∀S:set(num). " +
			"∀X Y Z:(num → num → A). " +
			"∀F G H:(set(num) → num → num → A). " +
			"∀c:(num → num). " +
			"∀f g:((num → num) → A).",
		Hypotheses: []string{
			"ring_on(R)",
			"finite(S)",
			"clock_block(R, n, X)",
			"clock_block(R, n, Y)",
			"clock_block(R, n, Z)",
			"clock_series(R, n, S, F)",
			"clock_series(R, n, S, G)",
			"clock_series(R, n, S, H)",
			"∀U:set(num). U ⊆ S ⇒ f(slot_counts(c, U)) ∈ R.carrier ∧ g(slot_counts(c, U)) ∈ R.carrier",
		},
		Conclusion: "matrix_agree(n, " +
			"    matrix_product(R, n, matrix_product(R, n, X, Y), Z), " +
			"    matrix_product(R, n, X, matrix_product(R, n, Y, Z))) ∧ " +
			"clock_equal(R, " +
			"    n, " +
			"    S, " +
			"    clock_convolution(R, n, clock_convolution(R, n, F, G), H), " +
			"    clock_convolution(R, n, F, clock_convolution(R, n, G, H))) ∧ " +
			"slot_product(R, λU:set(num). f(slot_counts(c, U)), λU:set(num). g(slot_counts(c, U)), S) = " +
			"module_sum(R.add, " +
			"    R.zero, " +
			"    image(λU:set(num). slot_counts(c, U), {U:set(num) | U ⊆ S}), " +
			"    λd:(num → num). " +
			"        monoid_pow(R.add, " +
			"            R.zero, " +
			"            R.mul(f(d), g(λi:num. slot_counts(c, S, i) - d(i))), " +
			"            card({U:set(num) | U ⊆ S ∧ slot_counts(c, U) = d})))",
	},
		"C11 · §19 · Clock/Window/Series. Expand a block as a sum over paths, interchange the "+
			"two finite additive sums and retain the order of every product. Partition a subset "+
			"into three disjoint parts for associativity. Group subsets with the same count vector "+
			"to obtain the integer multiplicities, also for endomorphisms of an abelian group."),
})}

var OrderedFactorization = orderedFactorizationThm{family.Add(registry.ProofEntry{
	Name: "OrderedFactorization",
	Key:  "prop_af01148250576a23",
	Reading: "Every unit series has a unique descending factorization by slope intervals. " +
		"Inverses retain their support and a common interval has the same factor in any two partitions.",
	Deps: []registry.EntryLike{
		BlockOperators,
	},
	Build: family.Card(Statement{
		Binders: "∀R:ring_ops(A). " +
			"∀n:num. " +
			"∀S:set(num). " +
			"∀t:(num → real). " +
			"∀E:(set(num) → num → num → A). " +
			"∀l:num. " +
			"∀P:(num → real → bool).",
		Hypotheses: []string{
			"ring_on(R)",
			"finite(S)",
			"clock_series(R, n, S, E)",
			"clock_partition(l, P)",
		},
		Conclusion: "∃F W:(num → set(num) → num → num → A). " +
			"    clock_factors(R, n, S, t, E, l, P, F, W) ∧ " +
			"    (∀m:num. ∀Q:(num → real → bool). ∀G H:(num → set(num) → num → num → A). " +
			"        clock_partition(m, Q) ∧ clock_factors(R, n, S, t, E, m, Q, G, H) ⇒ " +
			"        ∀i j:num. " +
			"            i < l ∧ j < m ∧ P(i) = Q(j) ⇒ " +
			"            clock_equal(R, n, S, F(i), G(j)) ∧ clock_equal(R, n, S, W(i), H(j)))",
	},
		"C01 · Lemma 19.1 · Clock/Window/Series. Along a composable path both signed displacement "+
			"and degree add, so each resulting slope is a weighted mean. Use the finite geometric "+
			"inverse. Subtract lower-degree products and assign each remaining block to its unique "+
			"interval. Pass to a common refinement to compare partitions without dividing by factorials."),
})}

var ForcedExpression = forcedExpressionThm{family.Add(registry.ProofEntry{
	Name: "ForcedExpression",
	Key:  "prop_16b2bba2cd211491",
	Reading: "Integer diagonals, single blocks, addition and composition admit " +
		"a unique matrix evaluation with syntactic costs and fast-pad witnesses. " +
		"Homogeneity controls central rescaling of every low and pad letter.",
	Deps: []registry.EntryLike{
		BlockOperators,
	},
	Build: family.Card(Statement{
		Binders: "∀R:ring_ops(A). " +
			"∀n B:num. " +
			"∀t:(num → real). " +
			"∀a:real. " +
			"∀f:(num → num → num). " +
			"∀h:num. " +
			"∀T:(num → num → num → A). " +
			"∀u:num. " +
			"∀z:A.",
		Hypotheses: []string{
			"ring_on(R)",
			"clock_tree(n, B, f, h)",
			"∀i:num. i ≤ 2 * B ⇒ clock_block(R, n, T(i))",
			"clock_homogeneous(f, h, u)",
			"z ∈ R.carrier",
			"∀x:A. x ∈ R.carrier ⇒ R.mul(z, x) = R.mul(x, z)",
		},
		Conclusion: "(∃l w d c:(num → num). ∃P:set(num). clock_metrics(B, t, a, f, h, l, w, d, c, P)) ∧ " +
			"(∃X:(num → num → num → A). " +
			"    clock_evaluation(R, n, f, h, T, X) ∧ " +
			"    (∀Y:(num → num → num → A). " +
			"        clock_evaluation(R, n, f, h, T, Y) ⇒ matrix_agree(n, X(h), Y(h)))) ∧ " +
			"(∀i j:num. " +
			"    i < n ∧ j < n ⇒ " +
			"    clock_value(R, " +
			"        n, " +
			"        f, " +
			"        h, " +
			"        λk:num. λx:num. λy:num. COND(k = 0, T(k, x, y), R.mul(z, T(k, x, y))), " +
			"        i, " +
			"        j) = " +
			"    R.mul(monoid_pow(R.mul, R.one, z, u), clock_value(R, n, f, h, T, i, j)))",
	},
		"C13 · Lemma 19.4 · Clock/Formula/Expr. Induct over the numbered subexpressions. "+
			"Count repeated uses at every occurrence and keep zero-coefficient paths in the "+
			"degree bound. A diagonal forces only at zero, a block must hit the "+
			"destination-first test, sums require both children and products require either. "+
			"In a product act on the right first. Recheck the witness after any rewrite."),
})}

var SlotCancellation = slotCancellationThm{family.Add(registry.ProofEntry{
	Name: "SlotCancellation",
	Key:  "prop_8cf80e58e39d9bb1",
	Reading: "For a chosen slot of a polarized commuting word, discard " +
		"every block strictly on one chosen side of a window without changing " +
		"its inverse factor. If no block survives, the full coefficient vanishes.",
	Deps: []registry.EntryLike{
		OrderedFactorization,
	},
	Build: family.Card(Statement{
		Binders: "∀R:ring_ops(A). " +
			"∀n:num. " +
			"∀S:set(num). " +
			"∀t:(num → real). " +
			"∀E:(set(num) → num → num → A). " +
			"∀l:num. " +
			"∀P:(num → real → bool). " +
			"∀F W:(num → set(num) → num → num → A). " +
			"∀T:(num → num → num → A). " +
			"∀d h:num. " +
			"∀u:bool. " +
			"∀L:(num → num → A).",
		Hypotheses: []string{
			"ring_on(R)",
			"finite(S)",
			"clock_partition(l, P)",
			"clock_factors(R, n, S, t, E, l, P, F, W)",
			"polarized_word(R, n, S, T, E)",
			"h ∈ S",
			"d < l",
			"clock_block(R, n, L)",
			"∀i j:num. " +
				"    i < n ∧ j < n ⇒ " +
				"    L(i, j) = " +
				"    COND(∀x:real. P(d, x) ⇒ COND(u, x < t(i) - t(j), t(i) - t(j) < x), R.zero, T(h, i, j))",
		},
		Conclusion: "∃G H:(num → set(num) → num → num → A). " +
			"    clock_factors(R, n, S, t, end_slot(R, n, S, E, h, u, L), l, P, G, H) ∧ " +
			"    clock_equal(R, n, S, W(d), H(d)) ∧ " +
			"    ((∀i j:num. i < n ∧ j < n ⇒ L(i, j) = R.zero) ⇒ " +
			"        ∀i j:num. i < n ∧ j < n ⇒ W(d, S, i, j) = R.zero)",
	},
		"C02 · Lemma 19.2 · Clock/Window/Cancellation. Move the complete letter to the "+
			"appropriate end before splitting it. Keep that order fixed, absorb the discarded "+
			"piece into the outer interval and invoke uniqueness for the middle factor. "+
			"Square-zero multilinearity suffices for the split pieces. They need not commute."),
})}

var FastSlowNewton = fastSlowNewtonThm{family.Add(registry.ProofEntry{
	Name: "FastSlowNewton",
	Key:  "prop_2bca19fd1bb06351",
	Reading: "The two-sided noncommutative Newton iteration doubles the correct degree at each " +
		"step. Beyond twice the truncation parameter it gives both threshold factors and their inverses.",
	Deps: []registry.EntryLike{
		ForcedExpression,
		OrderedFactorization,
	},
	Build: family.Card(Statement{
		Binders: "∀R:ring_ops(A). " +
			"∀n:num. " +
			"∀S:set(num). " +
			"∀t:(num → real). " +
			"∀E:(set(num) → num → num → A). " +
			"∀a:real. " +
			"∀k m:num.",
		Hypotheses: []string{
			"ring_on(R)",
			"finite(S)",
			"clock_series(R, n, S, E)",
			"card(S) ≤ 2 * k",
			"2 * k < 2 ^ m",
		},
		Conclusion: "∃F G:(num → set(num) → num → num → A). ∃X Y:(set(num) → num → num → A). " +
			"    clock_equal(R, n, S, F(0), clock_identity(R, n)) ∧ " +
			"    clock_equal(R, n, S, G(0), clock_identity(R, n)) ∧ " +
			"    (∀l:num. " +
			"        l < m ⇒ " +
			"        clock_equal(R, " +
			"            n, " +
			"            S, " +
			"            F(l + 1), " +
			"            clock_convolution(R, " +
			"                n, " +
			"                clock_update(R, " +
			"                    n, " +
			"                    S, " +
			"                    t, " +
			"                    clock_convolution(R, n, clock_convolution(R, n, F(l), E), G(l)), " +
			"                    a, " +
			"                    ⊤), " +
			"                F(l))) ∧ " +
			"        clock_equal(R, " +
			"            n, " +
			"            S, " +
			"            G(l + 1), " +
			"            clock_convolution(R, " +
			"                n, " +
			"                G(l), " +
			"                clock_update(R, " +
			"                    n, " +
			"                    S, " +
			"                    t, " +
			"                    clock_convolution(R, n, clock_convolution(R, n, F(l), E), G(l)), " +
			"                    a, " +
			"                    ⊥)))) ∧ " +
			"    (∀l:num. " +
			"        l ≤ m ⇒ " +
			"        slope_support(R, n, S, t, F(l), λx:real. a ≤ x) ∧ " +
			"        slope_support(R, n, S, t, G(l), λx:real. x < a) ∧ " +
			"        (∀U:set(num). " +
			"            U ⊆ S ∧ card(U) < 2 ^ l ⇒ " +
			"            matrix_agree(n, " +
			"                clock_convolution(R, n, clock_convolution(R, n, F(l), E), G(l))(U), " +
			"                clock_identity(R, n)(U)))) ∧ " +
			"    window_inverse(R, n, S, F(m), X) ∧ " +
			"    window_inverse(R, n, S, G(m), Y) ∧ " +
			"    clock_equal(R, n, S, E, clock_convolution(R, n, X, Y)) ∧ " +
			"    slope_support(R, n, S, t, X, λx:real. a ≤ x) ∧ " +
			"    slope_support(R, n, S, t, Y, λx:real. x < a)",
	},
		"C16 · Lemma 19.4 · Clock/Window/Newton. Start with the identity on both sides. "+
			"Project FEG minus one to fast and slow slopes, multiply F on the left by one minus "+
			"the fast error and G on the right by one minus the slow error. Every remaining "+
			"error contains at least two old errors. Use C01 for support and uniqueness."),
})}

var BitIdentity = bitIdentityThm{family.Add(registry.ProofEntry{
	Name: "BitIdentity",
	Key:  "prop_8b504b7b1d8e06c5",
	Reading: "An idempotent bit is the sum of the prescribed binomial slow terms and inverse fast " +
		"coefficients of orders k through 2k−1. The scalar coefficients are bounded by 2·3^(2k−1).",
	Deps: []registry.EntryLike{
		SlotCancellation,
	},
	Build: family.Card(Statement{
		Binders: "∀R:ring_ops(A). " +
			"∀n:num. " +
			"∀S:set(num). " +
			"∀t:(num → real). " +
			"∀k:num. " +
			"∀a:real. " +
			"∀M:(num → num → A). " +
			"∀E F G W:(set(num) → num → num → A).",
		Hypotheses: []string{
			"ring_on(R)",
			"finite(S)",
			"2 ≤ k",
			"&0 < a",
			"S = {r:num | r < 2 * k - 1}",
			"clock_block(R, n, M)",
			"matrix_agree(n, matrix_product(R, n, M, M), M)",
			"polarized_word(R, n, S, λh:num. M, E)",
			"slope_support(R, n, S, t, F, λx:real. a ≤ x) ∧ " +
				"slope_support(R, n, S, t, G, λx:real. x < a) ∧ " +
				"clock_equal(R, n, S, E, clock_convolution(R, n, F, G)) ∧ " +
				"window_inverse(R, n, S, F, W)",
		},
		Conclusion: "(∀h:num. " +
			"    h < 2 * k ⇒ " +
			"    |bit_coefficient(k, h)| ≤ int_of_num(2 * 3 ^ (2 * k - 1)) ∧ " +
			"    |(int_of_num(1) + (-int_of_num(1)) ^ h) * bit_coefficient(k, h)| ≤ " +
			"    int_of_num(2 * 3 ^ (2 * k - 1))) ∧ " +
			"(∀i j:num. " +
			"    i < n ∧ j < n ⇒ " +
			"    M(i, j) = " +
			"    R.add(module_sum(R.add, " +
			"            R.zero, " +
			"            {h:num | 1 ≤ h ∧ h < 2 * k}, " +
			"            λh:num. clock_scalar(R, bit_coefficient(k, h), G({r:num | r < h}, i, j))), " +
			"        module_sum(R.add, " +
			"            R.zero, " +
			"            {h:num | k ≤ h ∧ h < 2 * k}, " +
			"            λh:num. " +
			"                matrix_product(R, " +
			"                    n, " +
			"                    W({r:num | r < h}), " +
			"                    λu:num. λv:num. " +
			"                        R.add(clock_scalar(R, " +
			"                                -bit_coefficient(k, h), " +
			"                                matrix_identity(R, n, u, v)), " +
			"                            clock_scalar(R, " +
			"                                (int_of_num(1) + (-int_of_num(1)) ^ h) * bit_coefficient(k, h), " +
			"                                M(u, v))))(i, j))))",
	},
		"C03 · Lemma 19.3 · Clock/Bits/Result. Polarize the upper half of the binomial expansion. "+
			"Expand the slow factor as inverse fast times the exponential in that order. The Hasse "+
			"derivatives at zero and one annihilate the first k−1 positive orders by idempotence. Collect "+
			"the two right coefficients and bound the absolute coefficient sum by the trinomial expansion."),
})}

var PackedNewton = packedNewtonThm{family.Add(registry.ProofEntry{
	Name: "PackedNewton",
	Key:  "prop_5ff40f4b46af4a4a",
	Reading: "A middle-window coefficient with a designated pad has a packed " +
		"expression forcing a fast pad. Its leaves grow at most linearly in degree times " +
		"the round budget and its mass at most exponentially in degree with that base.",
	Deps: []registry.EntryLike{
		ForcedExpression,
		FastSlowNewton,
		OrderedFactorization,
	},
	Build: family.Card(Statement{
		Binders: "∀R:ring_ops(A). " +
			"∀n q m B k d:num. " +
			"∀a b:real. " +
			"∀t:(num → real). " +
			"∀S:set(num). " +
			"∀u:(num → num).",
		Hypotheses: []string{
			"ring_on(R)",
			"clock_parameters(q, m, B, k, d, a, b)",
			"&n ≤ exp(&B ^ 4)",
			"∀i j:num. i < n ∧ j < n ⇒ t(i) - t(j) ≤ &4 / &q",
			"finite(S)",
			"card(S) ≤ 2 * k",
			"∀i:num. i ∈ S ⇒ u(i) ≤ 2 * B",
			"∃i:num. i ∈ S ∧ B < u(i)",
		},
		Conclusion: "max(&100, max(&n ^ 2, (&2 * &k + &1) ^ (2 * B + 4))) ^ (7 * B ^ 2 + 13) ≤ " +
			"exp(&B ^ 16) ∧ " +
			"2 * k < 2 ^ B ^ 2 ∧ " +
			"(∃f:(num → num → num). ∃h:num. " +
			"    clock_tree(n, B, f, h) ∧ " +
			"    (∃l w Dg c:(num → num). ∃P:set(num). " +
			"        clock_metrics(B, t, a, f, h, l, w, Dg, c, P) ∧ " +
			"        Dg(h) ≤ card(S) ∧ " +
			"        c(h) ≤ card({i:num | i ∈ S ∧ 0 < u(i) ∧ u(i) ≤ B}) ∧ " +
			"        h ∈ P ∧ " +
			"        &l(h) ≤ " +
			"        &card(S) * max(&100, max(&n ^ 2, (&2 * &k + &1) ^ (2 * B + 4))) ^ (7 * B ^ 2 + 13) ∧ " +
			"        &w(h) ≤ " +
			"        (max(&100, max(&n ^ 2, (&2 * &k + &1) ^ (2 * B + 4))) ^ (7 * B ^ 2 + 13)) ^ card(S)) ∧ " +
			"    clock_homogeneous(f, h, card({i:num | i ∈ S ∧ 0 < u(i)})) ∧ " +
			"    (∀T:(num → num → num → A). " +
			"    ∀E:(set(num) → num → num → A). " +
			"    ∀F W:(num → set(num) → num → num → A). " +
			"        (∀i:num. i ≤ 2 * B ⇒ clock_block(R, n, T(i))) ∧ " +
			"        polarized_word(R, n, S, λi:num. T(u(i)), E) ∧ " +
			"        clock_factors(R, " +
			"            n, " +
			"            S, " +
			"            t, " +
			"            E, " +
			"            3, " +
			"            λi:num. λx:real. COND(i = 0, b ≤ x, COND(i = 1, a ≤ x ∧ x < b, x < a)), " +
			"            F, " +
			"            W) ⇒ " +
			"        matrix_agree(n, clock_value(R, n, f, h, T), W(1, S))))",
	},
		"C14 · Lemma 19.4 · Clock/Formula/Packed. Keep the expressions from the two Newton thresholds. "+
			"Mask the pad below the lower threshold and take W times the upper marked factor minus the lower "+
			"marked factor times W. Both branches force a fast pad before cancellation. Group equal colors "+
			"by counts, charge seven powers of the base per round and thirteen for insertion and assembly."),
})}

var CorrectionFormula = correctionFormulaThm{family.Add(registry.ProofEntry{
	Name: "CorrectionFormula",
	Key:  "prop_9671af90496b80e",
	Reading: "One correction expression passes the multiplicity test for every " +
		"assignment of letters in the ring. It forces a fast pad, has degree at most 2k, " +
		"low degree at most d−m, scaled degree d, and satisfies both exponential budgets.",
	Deps: []registry.EntryLike{
		OrderedFactorization,
		SlotCancellation,
		BitIdentity,
		ForcedExpression,
		PackedNewton,
	},
	Build: family.Card(Statement{
		Binders: "∀R:ring_ops(A). ∀n q m B k d:num. ∀a b:real. ∀t:(num → real).",
		Hypotheses: []string{
			"ring_on(R)",
			"clock_parameters(q, m, B, k, d, a, b)",
			"&n ≤ exp(&B ^ 4)",
			"∀i j:num. i < n ∧ j < n ⇒ t(i) - t(j) ≤ &4 / &q",
		},
		Conclusion: "∃f:(num → num → num). ∃h:num. clock_formula(R, n, q, m, B, k, d, a, b, t, f, h)",
	},
		"C04 · Lemma 19.4 · Clock/Formula/API. Compile the polarized bit identity into insertion "+
			"templates. Apply C02 only to whole commuting letters. Preserve the fast pad syntactically "+
			"by C14. Sum the templates, track the low and pad counts separately and bound leaves by "+
			"exp(B^30) and mass by exp(m B^30). The window test leaves full credit plus a slow remainder."),
})}
