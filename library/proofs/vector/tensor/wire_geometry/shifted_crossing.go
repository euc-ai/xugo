package wire_geometry

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/real/real_archimedean"
	"github.com/euc-ai/xugo/library/proofs/real/real_exp_log"
	"github.com/euc-ai/xugo/library/proofs/real/real_function_limits"
	"github.com/euc-ai/xugo/library/proofs/real/real_order_ring"
	"github.com/euc-ai/xugo/library/proofs/real/real_rpow"
	"github.com/euc-ai/xugo/library/proofs/real/real_sequences"
	"github.com/euc-ai/xugo/library/proofs/real/real_sqrt"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/vector/fock_space"
	"github.com/euc-ai/xugo/library/registry"
)

// ShiftedCrossing — the state counts at quadratic energy cutoffs give the two input rates
// and the two shifted channel rates. The integer factorization uses polynomial padding,
// whose logarithm contributes zero to the limiting bit rates.
var ShiftedCrossing = shiftedCrossingThm{family.Add(registry.ProofEntry{
	Name: "ShiftedCrossing",
	Key:  "prop_624682b5d53471d3",
	Reading: "Two wires with positive input bit rates t and u admit integral decompositions " +
		"with intermediate bit rates tending to √(t²+u²+δ) and √(t²+u²−δ) whenever ∣δ∣<t²+u².",
	Build: family.Sections(Statement{
		Binders: "∀t u s:real.",
		Hypotheses: []string{
			"&0 < t",
			"&0 < u",
			"|s| < t ^ 2 + u ^ 2",
		},
		Conclusion: "∃a b p q:(num → num). " +
			"    (∀i:num. " +
			"        0 < i ⇒ " +
			"        0 < a(i) ∧ " +
			"        0 < b(i) ∧ " +
			"        0 < p(i) ∧ " +
			"        0 < q(i) ∧ " +
			"        crossing_matrices(a(i), b(i), p(i), q(i))) ∧ " +
			"    (λi:num. log(&a(i)) / (&i * log(&2))) ⟶ t ∧ " +
			"    (λi:num. log(&b(i)) / (&i * log(&2))) ⟶ u ∧ " +
			"    (λi:num. log(&p(i)) / (&i * log(&2))) ⟶ real_sqrt(t ^ 2 + u ^ 2 + s) ∧ " +
			"    (λi:num. log(&q(i)) / (&i * log(&2))) ⟶ real_sqrt(t ^ 2 + u ^ 2 - s)",
		Abbrev: Abbrev{
			{Name: "Area", Text: "lebesgue_integral(λz:real. COND(&0 ≤ z, log(&1 + exp(-z)), &0))"},
			{Name: "EnergyRate", Text: "λh:real. log(&occupation_count(h)) / real_sqrt(h)"},
			{Name: "Cut", Text: "λx c d:real. λi:num. x * (d / c) ^ 2 * &i ^ 2"},
			{Name: "States", Text: "λx c d:real. λi:num. occupation_count(«Cut»(x, c, d, i))"},
			{Name: "PadBase", Text: "λM i:num. 2 * (M * i ^ 2) + 1"},
			{Name: "Pad", Text: "λM i:num. «PadBase»(M, i) ^ 3"},
			{Name: "Overhead", Text: "λM i:num. λd:real. log(&(«Pad»(M, i))) / (&i * d)"},
			{Name: "PaddedStates", Text: "λx c:real. λM i:num. «Pad»(M, i) * «States»(x, c, log(&2), i)"},
			{Name: "Plus", Text: "λt u s:real. t ^ 2 + u ^ 2 + s"},
			{Name: "Minus", Text: "λt u s:real. t ^ 2 + u ^ 2 - s"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		occupied := ctx.Lemma(Statement{
			Binders:    "∀H:real.",
			Hypotheses: []string{"&0 ≤ H"},
			Conclusion: "0 < occupation_count(H)",
		}, func(a *Argument, H *Expr[Real], nonnegative Fact) {
			emptyState := a.Have(
				"the empty state has energy zero",
				"∅⟨A:num⟩ ∈ occupation_states(H)",
				BySets(
					nonnegative,
					fock_space.OccupationStatesDef.At(H),
					real_sum.Clauses.Inst(TypeBinder.BindA[Nat](), TypeBinder.BindC[Nat]()),
					finite_set.FiniteRules.Inst[Nat]()))
			count := a.Have(
				"the finite set contains a state, so its cardinality is not zero",
				"card(occupation_states(H)) ≠ 0",
				By(
					Normalized,
					emptyState,
					At(set_basic.MemberNotEmpty, a.TermAs[Set[Set[Nat]]]("occupation_states(H)")),
					fock_space.OccupationFinite.At(H),
					At(cardinality.CardEqZero, a.TermAs[Set[Set[Nat]]]("occupation_states(H)"))))
			a.Show(
				"the state count is positive",
				ByArith(count, OccupationCountDef.At(H)))
		})
		scaled := ctx.Lemma(Statement{
			Binders: "∀x c d:real.",
			Hypotheses: []string{
				"&0 < x", "&0 < c", "&0 < d",
				"real_limit_at_pos_infinity(«EnergyRate», c)",
			},
			Conclusion: "(λi:num. log(&(«States»(x, c, d, i))) / (&i * d)) ⟶ real_sqrt(x)",
		}, func(a *Argument, x, c, d *Expr[Real], positive, positiveC, positiveD, rate Fact) {
			energy := a.TermAs[Fun[Nat, Real]]("λi:num. «Cut»(x, c, d, i)")
			density := a.TermAs[Fun[Nat, Real]]("λi:num. «EnergyRate»(«Cut»(x, c, d, i))")
			normalization := a.TermAs[Real]("real_sqrt(x) / c")
			positiveScale := a.Have(
				"the quadratic scale is positive",
				"&0 < x * (d / c) ^ 2",
				ByArith(positive, positiveC, positiveD))
			sampled := a.Have(
				"the sampled energies pass every bound, so the sampled rates tend to c",
				"(λi:num. «EnergyRate»(«Cut»(x, c, d, i))) ⟶ c",
				By(
					rate,
					positiveScale,
					At(real_sequences.SquareMultipleEventuallyAbove, a.TermAs[Real]("x * (d / c) ^ 2")),
					At(real_function_limits.LimitAtPosInfinityImpSequential,
						a.TermAs[Fun[Real, Real]]("«EnergyRate»"), c, energy),
					At(functions.ComposeApply, a.TermAs[Fun[Real, Real]]("«EnergyRate»"), energy)))
			normalized := a.Have(
				"rescaling by the root of x divided by c gives the desired limit",
				"(λi:num. (real_sqrt(x) / c) * «EnergyRate»(«Cut»(x, c, d, i))) ⟶ real_sqrt(x)",
				ByArith(positiveC, sampled, At(real_sequences.LimitScale, density, c, normalization)))
			conversion := a.Have(
				"at positive indices the scale converts the square-root denominator into i times d",
				Statement{
					Binders:    "∀i:num.",
					Hypotheses: []string{"1 ≤ i"},
					Conclusion: "(real_sqrt(x) / c) * «EnergyRate»(«Cut»(x, c, d, i)) = " +
						"log(&(«States»(x, c, d, i))) / (&i * d)",
				},
				Derive(func(b *Argument) {
					b.FixAs[Nat]("i")
					later := b.Assume()
					square := b.Have(
						"the proposed root is nonnegative and squares to the cutoff",
						"«Cut»(x, c, d, i) = (real_sqrt(x) * (d / c) * &i) ^ 2 ∧ &0 ≤ real_sqrt(x) * (d / c) * &i",
						ByArith(later, positive, positiveC, positiveD, real_sqrt.SqrtPos.At(x), real_sqrt.SqrtPowTwo.At(x)))
					root := b.Have(
						"the square root is i times d over c times the root of x",
						"real_sqrt(«Cut»(x, c, d, i)) = real_sqrt(x) * (d / c) * &i",
						By(
							square,
							real_sqrt.SqrtUnique.At(
								b.TermAs[Real]("«Cut»(x, c, d, i)"),
								b.TermAs[Real]("real_sqrt(x) * (d / c) * &i"))))
					b.Show(
						"the factors of the denominator cancel",
						ByArith(later, positive, positiveC, positiveD, root, real_sqrt.SqrtPos.At(x)))
				}))
			a.Show(
				"the bit-rate sequence has that limit",
				By(
					conversion,
					normalized,
					At(real_sequences.LimitEventuallyEqual,
						a.TermAs[Fun[Nat, Real]]("λi:num. (real_sqrt(x) / c) * «EnergyRate»(«Cut»(x, c, d, i))"),
						a.TermAs[Fun[Nat, Real]]("λi:num. log(&(«States»(x, c, d, i))) / (&i * d)"),
						a.TermAs[Real]("real_sqrt(x)"), a.TermAs[Nat]("1"))))
		})
		overhead := ctx.Lemma(Statement{
			Binders:    "∀d:real. ∀M:num.",
			Hypotheses: []string{"&0 < d"},
			Conclusion: "(λi:num. «Overhead»(M, i, d)) ⟶ &0",
		}, func(a *Argument, d *Expr[Real], M *Expr[Nat], positive Fact) {
			zero := a.TermAs[Real]("&0")
			upperSequence := a.TermAs[Fun[Nat, Real]]("λi:num. (&9 / d) * (log(&i) / &i)")
			upperLimit := a.Have(
				"nine times the logarithmic ratio divided by d tends to zero",
				"(λi:num. (&9 / d) * (log(&i) / &i)) ⟶ &0",
				ByArith(
					real_rpow.LogOverIndexTendsToZero,
					At(real_sequences.LimitScale,
						a.TermAs[Fun[Nat, Real]]("λi:num. log(&i) / &i"), zero, a.TermAs[Real]("&9 / d"))))
			bounded := a.Have(
				"the padding is squeezed between zero and the logarithmic bound",
				"∀i:num. 2 * M + 1 ≤ i ⇒ &0 ≤ «Overhead»(M, i, d) ∧ «Overhead»(M, i, d) ≤ &9 / d * (log(&i) / &i)",
				Derive(func(b *Argument) {
					i := b.FixAs[Nat]("i")
					past := b.Assume()
					square := b.TermAs[Nat]("i ^ 2")
					one := b.TermAs[Nat]("1")
					cubic := b.Have(
						"the padding base is bounded by the cube of i",
						"«PadBase»(M, i) ≤ i ^ 3",
						ByArith(
							past,
							b.Have(
								"the index square is at least one",
								"1 ≤ i ^ 2",
								ByArith(past, At(nat_order.LessEqMul2, one, i, one, i))),
							At(nat_order.LessEqMul2, b.TermAs[Nat]("2 * M + 1"), i, square, square)))
					baseBound := b.Have(
						"the logarithm of the padding base is at most three times log i",
						"log(&(«PadBase»(M, i))) ≤ &3 * log(&i)",
						ByArith(
							past,
							cubic,
							At(real_exp_log.LogPowerLessEq,
								b.TermAs[Nat]("«PadBase»(M, i)"), i, one, b.TermAs[Nat]("3"))))
					logPad := b.Have(
						"cubing triples the logarithm",
						"log(&(«Pad»(M, i))) = &3 * log(&(«PadBase»(M, i)))",
						ByArith(real_exp_log.LogPow.At(b.TermAs[Real]("&(«PadBase»(M, i))"), b.TermAs[Nat]("3"))))
					nonnegative := b.Have(
						"the padding factor is at least one, so its logarithm is nonnegative",
						"&0 ≤ log(&(«Pad»(M, i)))",
						ByArith(real_exp_log.LogNonneg.At(b.TermAs[Real]("&(«Pad»(M, i))"))))
					b.Show(
						"divide the bounds by the positive bit-rate denominator",
						ByArith(past, positive, baseBound, logPad, nonnegative))
				}))
			a.Show(
				"the normalized overhead vanishes",
				By(
					bounded,
					upperLimit,
					At(real_sequences.LimitConst, zero),
					At(real_sequences.LimitSqueeze, a.TermAs[Fun[Nat, Real]]("λi:num. &0"),
						a.TermAs[Fun[Nat, Real]]("λi:num. «Overhead»(M, i, d)"),
						upperSequence, zero, a.TermAs[Nat]("2 * M + 1"))))
		})
		padded := ctx.Lemma(Statement{
			Binders: "∀d l:real. ∀M:num. ∀x:(num → num).",
			Hypotheses: []string{
				"&0 < d",
				"∀i:num. 0 < i ⇒ 0 < x(i)",
				"(λi:num. log(&x(i)) / (&i * d)) ⟶ l",
			},
			Conclusion: "(λi:num. log(&(«Pad»(M, i) * x(i))) / (&i * d)) ⟶ l",
		}, func(
			a *Argument,
			d, l *Expr[Real],
			M *Expr[Nat],
			x *Arrow[Nat, Nat],
			positive, counts, limit Fact,
		) {
			zero := a.TermAs[Real]("&0")
			overheads := a.TermAs[Fun[Nat, Real]]("λi:num. «Overhead»(M, i, d)")
			rates := a.TermAs[Fun[Nat, Real]]("λi:num. log(&x(i)) / (&i * d)")
			combinedLimit := a.Have(
				"adding the vanishing overhead preserves the limit",
				"(λi:num. «Overhead»(M, i, d) + log(&x(i)) / (&i * d)) ⟶ l",
				ByArith(
					positive,
					At(overhead, d, M),
					limit,
					At(real_sequences.LimitAdd, overheads, rates, zero, l)))
			productRate := a.Have(
				"the log of each positive padded count is the sum of the two logarithms",
				Statement{
					Binders:    "∀i:num.",
					Hypotheses: []string{"1 ≤ i"},
					Conclusion: "«Overhead»(M, i, d) + log(&x(i)) / (&i * d) = log(&(«Pad»(M, i) * x(i))) / (&i * d)",
				},
				Derive(func(b *Argument) {
					i := b.FixAs[Nat]("i")
					later := b.Assume()
					b.Show(
						"normalize the logarithm of the product",
						ByArith(
							later,
							positive,
							counts.At(i),
							real_exp_log.LogMul.At(b.TermAs[Real]("&(«Pad»(M, i))"), b.TermAs[Real]("&x(i)"))))
				}))
			a.Show(
				"the product has the original bit-rate limit",
				By(
					productRate,
					combinedLimit,
					At(real_sequences.LimitEventuallyEqual,
						a.TermAs[Fun[Nat, Real]]("λi:num. «Overhead»(M, i, d) + log(&x(i)) / (&i * d)"),
						a.TermAs[Fun[Nat, Real]]("λi:num. log(&(«Pad»(M, i) * x(i))) / (&i * d)"), l, a.TermAs[Nat]("1"))))
		})
		return ctx.Theorem(headline, func(
			a *Argument,
			t, u, s *Expr[Real],
			positiveT, positiveU, shiftBound Fact,
		) {
			c, cDef := a.LetAs[Real]("c", "&2 * real_sqrt(«Area»)")
			logTwo := a.TermAs[Real]("log(&2)")
			scale := a.TermAs[Real]("(log(&2) / c) ^ 2")
			first := a.TermAs[Real]("t ^ 2")
			second := a.TermAs[Real]("u ^ 2")
			total := a.TermAs[Real]("t ^ 2 + u ^ 2")
			plus := a.TermAs[Real]("«Plus»(t, u, s)")
			minus := a.TermAs[Real]("«Minus»(t, u, s)")
			positiveConstants := a.Have(
				"the energy-rate constant and the logarithm of two are positive",
				"&0 < c ∧ &0 < log(&2)",
				ByArith(
					cDef,
					LevelIntegralPositive,
					real_sqrt.SqrtPos.At(a.TermAs[Real]("«Area»")),
					real_exp_log.LogPos.At(a.TermAs[Real]("&2"))))
			cutoffs := a.Have(
				"the strict shift bound makes both channel coefficients positive",
				"&0 < t ^ 2 ∧ &0 < u ^ 2 ∧ &0 < «Plus»(t, u, s) ∧ &0 < «Minus»(t, u, s)",
				ByArith(positiveT, positiveU, shiftBound))
			M, above := a.UnpackAs[Nat](At(real_archimedean.ExistsNumAbove,
				a.TermAs[Real]("(t ^ 2 + u ^ 2) * (log(&2) / c) ^ 2")), "M")
			a.Take(a.TermAs[Fun[Nat, Nat]]("λi:num. «States»(t ^ 2, c, log(&2), i)"))
			a.Take(a.TermAs[Fun[Nat, Nat]]("λi:num. «States»(u ^ 2, c, log(&2), i)"))
			a.Take(a.TermAs[Fun[Nat, Nat]]("λi:num. «PaddedStates»(«Plus»(t, u, s), c, M, i)"))
			a.Take(a.TermAs[Fun[Nat, Nat]]("λi:num. «PaddedStates»(«Minus»(t, u, s), c, M, i)"))

			nonempty := a.Have(
				"each positive quadratic energy coefficient gives positive state counts",
				"∀x:real. &0 < x ⇒ ∀i:num. 0 < i ⇒ 0 < «States»(x, c, log(&2), i)",
				Derive(func(b *Argument) {
					b.FixAs[Real]("x")
					positive := b.Assume()
					b.FixAs[Nat]("i")
					later := b.Assume()
					b.Show(
						"the cutoff is nonnegative and contains the empty state",
						ByArith(
							positiveConstants,
							positive,
							later,
							At(occupied, b.TermAs[Real]("«Cut»(x, c, log(&2), i)"))))
				}))
			finiteCrossing := a.Have(
				"the count sequences cross through the padded channels at each positive index",
				Statement{
					Binders:    "∀i:num.",
					Hypotheses: []string{"0 < i"},
					Conclusion: "0 < «States»(t ^ 2, c, log(&2), i) ∧ " +
						"0 < «States»(u ^ 2, c, log(&2), i) ∧ " +
						"0 < «PaddedStates»(«Plus»(t, u, s), c, M, i) ∧ " +
						"0 < «PaddedStates»(«Minus»(t, u, s), c, M, i) ∧ " +
						"crossing_matrices(«States»(t ^ 2, c, log(&2), i), " +
						"    «States»(u ^ 2, c, log(&2), i), " +
						"    «PaddedStates»(«Plus»(t, u, s), c, M, i), " +
						"    «PaddedStates»(«Minus»(t, u, s), c, M, i))",
				},
				Derive(func(b *Argument) {
					i := b.FixAs[Nat]("i")
					later := b.Assume()
					H := b.TermAs[Real]("«Cut»(t ^ 2, c, log(&2), i)")
					K := b.TermAs[Real]("«Cut»(u ^ 2, c, log(&2), i)")
					offset := b.TermAs[Real]("«Cut»(s, c, log(&2), i)")
					cap := b.TermAs[Nat]("M * i ^ 2")
					square := b.TermAs[Real]("&i ^ 2")
					bound := b.Have(
						"the finite cutoff M times i squared bounds both input energies",
						"«Cut»(t ^ 2, c, log(&2), i) ≤ &(M * i ^ 2) ∧ «Cut»(u ^ 2, c, log(&2), i) ≤ &(M * i ^ 2)",
						ByArith(
							above,
							positiveConstants,
							At(real_order_ring.LessEqMulRight, first, total, scale),
							At(real_order_ring.LessEqMulRight, second, total, scale),
							At(real_order_ring.LessEqMulRight,
								b.TermAs[Real]("t ^ 2 * (log(&2) / c) ^ 2"), b.TermAs[Real]("&M"), square),
							At(real_order_ring.LessEqMulRight,
								b.TermAs[Real]("u ^ 2 * (log(&2) / c) ^ 2"), b.TermAs[Real]("&M"), square)))
					shifted := b.Have(
						"the two shifted cutoffs are the sum of the inputs plus or minus the offset",
						"«Cut»(t ^ 2, c, log(&2), i) + «Cut»(u ^ 2, c, log(&2), i) + «Cut»(s, c, log(&2), i) = "+
							"«Cut»(«Plus»(t, u, s), c, log(&2), i) ∧ "+
							"«Cut»(t ^ 2, c, log(&2), i) + «Cut»(u ^ 2, c, log(&2), i) - «Cut»(s, c, log(&2), i) = "+
							"«Cut»(«Minus»(t, u, s), c, log(&2), i)",
						ByArith())
					factors := b.Have(
						"the padded channels factor the identity over the integers",
						"crossing_matrices(«States»(t ^ 2, c, log(&2), i), "+
							"    «States»(u ^ 2, c, log(&2), i), "+
							"    «PaddedStates»(«Plus»(t, u, s), c, M, i), "+
							"    «PaddedStates»(«Minus»(t, u, s), c, M, i))",
						By(bound, shifted, PaddedCrossing.At(H, K, offset, cap)))
					positive := b.Have(
						"each of the four underlying state counts is positive",
						"0 < «States»(t ^ 2, c, log(&2), i) ∧ "+
							"0 < «States»(u ^ 2, c, log(&2), i) ∧ "+
							"0 < «States»(«Plus»(t, u, s), c, log(&2), i) ∧ "+
							"0 < «States»(«Minus»(t, u, s), c, log(&2), i)",
						By(
							cutoffs,
							later,
							nonempty.At(first, i),
							nonempty.At(second, i),
							nonempty.At(plus, i),
							nonempty.At(minus, i)))
					b.Show(
						"padding preserves positivity, and the factors give the crossing",
						ByArith(positive, factors))
				}))

			rate := a.Have(
				"the square-root energy rate is c",
				"real_limit_at_pos_infinity(«EnergyRate», c)",
				By(cDef, EnergyRates))
			inputRoots := a.Have(
				"the positive square roots of the input coefficients are t and u",
				"real_sqrt(t ^ 2) = t ∧ real_sqrt(u ^ 2) = u",
				ByArith(
					positiveT,
					positiveU,
					real_sqrt.SqrtUnique.At(first, t),
					real_sqrt.SqrtUnique.At(second, u)))
			firstLimit := a.Have(
				"the first input has the rate given by its positive square root",
				"(λi:num. log(&(«States»(t ^ 2, c, log(&2), i))) / (&i * log(&2))) ⟶ real_sqrt(t ^ 2)",
				By(rate, positiveConstants, cutoffs, At(scaled, first, c, logTwo)))
			secondLimit := a.Have(
				"the second input has the rate given by its positive square root",
				"(λi:num. log(&(«States»(u ^ 2, c, log(&2), i))) / (&i * log(&2))) ⟶ real_sqrt(u ^ 2)",
				By(rate, positiveConstants, cutoffs, At(scaled, second, c, logTwo)))
			plusLimit := a.Have(
				"the channel with +s retains its state-count rate after padding",
				"(λi:num. log(&(«PaddedStates»(«Plus»(t, u, s), c, M, i))) / (&i * log(&2))) ⟶ "+
					"real_sqrt(«Plus»(t, u, s))",
				By(
					positiveConstants,
					a.Have(
						"its underlying counts are positive",
						"∀i:num. 0 < i ⇒ 0 < «States»(«Plus»(t, u, s), c, log(&2), i)",
						By(cutoffs, nonempty.At(plus))),
					a.Have(
						"its unpadded rate is the square root with +s",
						"(λi:num. log(&(«States»(«Plus»(t, u, s), c, log(&2), i))) / (&i * log(&2))) ⟶ "+
							"real_sqrt(«Plus»(t, u, s))",
						By(rate, positiveConstants, cutoffs, At(scaled, plus, c, logTwo))),
					At(padded, logTwo, a.TermAs[Real]("real_sqrt(«Plus»(t, u, s))"), M,
						a.TermAs[Fun[Nat, Nat]]("λi:num. «States»(«Plus»(t, u, s), c, log(&2), i)"))))
			minusLimit := a.Have(
				"the channel with −s retains its state-count rate after padding",
				"(λi:num. log(&(«PaddedStates»(«Minus»(t, u, s), c, M, i))) / (&i * log(&2))) ⟶ "+
					"real_sqrt(«Minus»(t, u, s))",
				By(
					positiveConstants,
					a.Have(
						"its underlying counts are positive",
						"∀i:num. 0 < i ⇒ 0 < «States»(«Minus»(t, u, s), c, log(&2), i)",
						By(cutoffs, nonempty.At(minus))),
					a.Have(
						"its unpadded rate is the square root with −s",
						"(λi:num. log(&(«States»(«Minus»(t, u, s), c, log(&2), i))) / (&i * log(&2))) ⟶ "+
							"real_sqrt(«Minus»(t, u, s))",
						By(rate, positiveConstants, cutoffs, At(scaled, minus, c, logTwo))),
					At(padded, logTwo, a.TermAs[Real]("real_sqrt(«Minus»(t, u, s))"), M,
						a.TermAs[Fun[Nat, Nat]]("λi:num. «States»(«Minus»(t, u, s), c, log(&2), i)"))))
			a.Show(
				"the four sequences have the specified bit rates and cross at every positive index",
				By(finiteCrossing, firstLimit, secondLimit, plusLimit, minusLimit, inputRoots))
		})
	}),
})}
