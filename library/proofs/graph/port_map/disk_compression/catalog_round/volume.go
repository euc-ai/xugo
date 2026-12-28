package catalog_round

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/iterate/int/int_sum"
	"github.com/euc-ai/xugo/library/proofs/iterate/nat/nat_sum"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/registry"
)

// CooledVolume — a part left alone cools by one degree, and its volume shrinks by the factor 4a it
// is charged: on at most K vertices of heats h, the cooled volume Σ q^(h − 1), times 4a, is paid by
// the old volume Σ q^h and 4a·K per terminal, once the part has a terminal or a warm vertex. Cooling
// divides each power of q by q except at heat 0, where it adds at most q, so q times the cooled
// volume is at most the volume plus q·K; and q·K is paid K + 1 times over, by the terminals or by
// the warm vertex, whose power alone is at least q.
var CooledVolume = cooledVolumeThm{family.Add(registry.ProofEntry{
	Name: "CooledVolume",
	Key:  "prop_5d45d843251a98cf",
	Build: family.Theorem(Statement{
		Binders: "∀V:set(A). ∀h:(A → num). ∀a K t:num.",
		Hypotheses: []string{
			"finite(V)",
			"card(V) ≤ K",
			"0 < t ∨ (∃v:A. v ∈ V ∧ 0 < h(v))",
		},
		Conclusion: "4 * a * «cooled» ≤ «volume» + 4 * a * K * t",
		Abbrev: Abbrev{
			{Name: "volume", Text: "Σ_{v∈V} «q»(a, K) ^ h(v)"},
			{Name: "cooled", Text: "Σ_{v∈V} «q»(a, K) ^ (h(v) - 1)"},
		},
	}, func(
		arg *Argument,
		V *Expr[Set[A]],
		h *Arrow[A, Nat],
		a, K, t *Expr[Nat],
		finite, small, warm Fact,
	) {
		q := arg.TermAs[Nat]("«q»(a, K)")
		cooling := arg.Have(
			"cooling by one degree divides a power of q by q, and adds at most q at heat 0",
			"∀n:num. «q»(a, K) * «q»(a, K) ^ (n - 1) ≤ «q»(a, K) ^ n + «q»(a, K)",
			Derive(func(b *Argument) {
				b.FixAs[Nat]("n")
				b.Cases(b.TermAs[Bool]("n = 0"))
				b.When(
					"at heat 0 the cooled power is 1",
					func(c *Argument, zero Fact) {
						c.Show(
							"so q times it is q",
							ByArith(zero))
					})
				b.Otherwise(
					"above 0 the power is q times the cooled one",
					func(c *Argument, positive Fact) {
						predecessor := c.Have(
							"n is the successor of n − 1",
							"n - 1 + 1 = n",
							ByArith(positive))
						c.Show(
							"by the law of exponents",
							ByArith(
								Normalized,
								predecessor,
								nat_arith.PowAdd.At(q, c.TermAs[Nat]("n - 1"), c.TermAs[Nat]("1"))))
					})
			}))
		scaled := arg.Have(
			"q times the cooled volume is at most the volume plus q·K",
			"«q»(a, K) * «cooled» ≤ «volume» + «q»(a, K) * K",
			ByArith(
				finite,
				small,
				cooling,
				nat_sum.ScalarLeft.At(q, arg.TermAs[Fun[A, Nat]]("λv:A. «q»(a, K) ^ (h(v) - 1)"), V),
				nat_sum.Monotone.At(
					V,
					arg.TermAs[Fun[A, Nat]]("λv:A. «q»(a, K) * «q»(a, K) ^ (h(v) - 1)"),
					arg.TermAs[Fun[A, Nat]]("λv:A. «q»(a, K) ^ h(v) + «q»(a, K)")),
				nat_sum.Add.At(
					arg.TermAs[Fun[A, Nat]]("λv:A. «q»(a, K) ^ h(v)"), arg.TermAs[Fun[A, Nat]]("λv:A. «q»(a, K)"), V),
				nat_sum.SumConst.At(V, q)))
		budget := arg.Have(
			"the volume and q·K fit in K + 1 allowances",
			"«volume» + «q»(a, K) * K ≤ (K + 1) * («volume» + 4 * a * K * t)",
			Derive(func(b *Argument) {
				b.Cases(b.TermAs[Bool]("0 < t"))
				b.When(
					"a part with a terminal pays q·K = 4a·K·(K + 1) from its terminals",
					func(c *Argument, terminal Fact) {
						c.Show(
							"as t ≥ 1",
							ByArith(terminal))
					})
				b.Otherwise(
					"a part with no terminal has a warm vertex",
					func(c *Argument, noTerminal Fact) {
						v, hot := c.ObtainAs[A](
							"a vertex of positive heat",
							"∃v:A. v ∈ V ∧ 0 < h(v)",
							By(warm, noTerminal))
						floor := c.Have(
							"whose power alone is at least q",
							"«q»(a, K) ≤ «volume»",
							ByArith(
								finite,
								hot,
								nat_order.LessEqSelfPow.At(q, h.Apply(v)),
								nat_sum.TermLeSum.At(arg.TermAs[Fun[A, Nat]]("λv:A. «q»(a, K) ^ h(v)"), V, v)))
						c.Show(
							"so K·q is at most K times the volume",
							ByArith(floor))
					})
			}))
		multiplied := arg.Have(
			"times K + 1, 4a times the cooled volume is q times it",
			"(K + 1) * (4 * a * «cooled») ≤ (K + 1) * («volume» + 4 * a * K * t)",
			ByArith(scaled, budget))
		arg.Show(
			"cancelling K + 1",
			ByArith(multiplied))
	}),
})}

// FreshAlternative — the local bounds of an alternative a part with no terminal and no heat is
// expanded into, at patch width w: an alternative whose exponent shifts neither low (2e ≤ −L·w) nor
// high (e ≥ 2B·L·w, B being the density, twice the damage) lies strictly inside the calm window
// (−(L − M)·w, 2B·L·w) of the patch rule, as 2M < L; and an alternative of n ≤ 9k vertices, for a
// part of s ≤ K vertices with k ≤ 4s stubs, has its volume at heat 0 paid by the stubs at rate
// 36a, and its volume at heat K by the damage 144aK·q^K, as n ≤ 36K.
var FreshAlternative = freshAlternativeThm{family.Add(registry.ProofEntry{
	Name: "FreshAlternative",
	Key:  "prop_ff906518bb7fa2bc",
	Build: family.Theorem(Statement{
		Binders: "∀e:int. ∀a K M L w n k s:num.",
		Hypotheses: []string{
			"2 * M < L",
			"n ≤ 9 * k",
			"k ≤ 4 * s",
			"s ≤ K",
		},
		Conclusion: "(disk_low_shift(L * w, e) = 0 ∧ " +
			"    disk_high_shift(2 * «density»(a, K) * L * w, e) = 0 ⇒ " +
			"    -int_of_num((L - M) * w) < e ∧ e < int_of_num(2 * «density»(a, K) * L * w)) ∧ " +
			"4 * a * n ≤ 36 * a * k ∧ " +
			"4 * a * (n * «q»(a, K) ^ K) ≤ «damage»(a, K)",
	}, func(
		arg *Argument,
		e *Expr[Int],
		a, K, M, L, w, n, k, s *Expr[Nat],
		margin, piece, stubs, small Fact,
	) {
		window := arg.Have(
			"an alternative neither low nor high lies strictly inside the calm window",
			Statement{
				Hypotheses: []string{
					"disk_low_shift(L * w, e) = 0",
					"disk_high_shift(2 * «density»(a, K) * L * w, e) = 0",
				},
				Conclusion: "-int_of_num((L - M) * w) < e ∧ e < int_of_num(2 * «density»(a, K) * L * w)",
			},
			Derive(func(b *Argument) {
				shifts := b.Assume()
				calm := b.Have(
					"the exponent is neither low nor high",
					"¬(2 * e ≤ -int_of_num(L * w)) ∧ ¬(int_of_num(2 * «density»(a, K) * L * w) ≤ e)",
					ByArith(
						shifts,
						At(DiskLowShiftDef, b.TermAs[Nat]("L * w"), e),
						At(DiskHighShiftDef, b.TermAs[Nat]("2 * «density»(a, K) * L * w"), e)))
				split := b.Have(
					"L − M plus M is L, as M < L",
					"L - M + M = L",
					ByArith(margin))
				inIntegers := b.Have(
					"so in the integers L − M is L less M, and 2M·w ≤ L·w",
					"2 * M * w ≤ L * w ∧ int_of_num(L - M) = int_of_num(L) - int_of_num(M)",
					ByArith(margin, split))
				b.Show(
					"so 2e > −L·w ≥ −2(L − M)·w",
					ByArith(calm, inIntegers))
			}))
		count := arg.Have(
			"the alternative has at most 36K vertices",
			"n ≤ 36 * K",
			ByArith(piece, stubs, small))
		arg.Show(
			"so its volume at heat 0 is paid by its stubs, and at heat K by the damage",
			ByArith(window, piece, count))
	}),
})}

// RoundVolume — the volume shrinks over a round: if each part's new volume m', times 4a, is paid by
// its old volume m, 4aK per terminal, 36a per stub and δ per exceptional exponent shift, low or
// high, the old volumes, terminals and stubs are within N at their rates, and the shifts pass the
// clip at the density B = 2δ and the old exponent d, then a times the new volume is within N and
// the new exponent is at least −2L·w·N. A round applies this with δ the damage of its schedule.
// The clip bounds the low shifts (2δ·Σ ≤ N) and so the high ones (ClipHighCount), so the
// allowances add up to at most 4N; and each shift is at least −L·w.
var RoundVolume = roundVolumeThm{family.Add(registry.ProofEntry{
	Name: "RoundVolume",
	Key:  "prop_3f40153c65544d0b",
	Build: family.Theorem(Statement{
		Binders: "∀I:set(A). ∀m m' t k:(A → num). ∀ε:(A → int). ∀a K δ L w N:num. ∀d:int.",
		Hypotheses: []string{
			"finite(I)",
			"0 < L",
			"0 < w",
			"card(I) ≤ N",
			"Σ_{i∈I} m(i) ≤ N",
			"4 * a * K * Σ_{i∈I} t(i) ≤ N",
			"36 * a * Σ_{i∈I} k(i) ≤ N",
			"-int_of_num(L * w * N) ≤ d",
			"2 * δ * Σ_{i∈I} disk_low_shift(L * w, ε(i)) ≤ N",
			"d + Σ_{i∈I} ε(i) ≤ int_of_num(0)",
			"∀i:A. i ∈ I ⇒ -int_of_num(L * w) ≤ ε(i)",
			"∀i:A. " +
				"    i ∈ I ⇒ " +
				"    4 * a * m'(i) ≤ " +
				"    m(i) + " +
				"    4 * a * K * t(i) + " +
				"    36 * a * k(i) + " +
				"    δ * (disk_low_shift(L * w, ε(i)) + disk_high_shift(2 * (2 * δ) * L * w, ε(i)))",
		},
		Conclusion: "a * Σ_{i∈I} m'(i) ≤ N ∧ -int_of_num(2 * L * w * N) ≤ d + Σ_{i∈I} ε(i)",
		Abbrev: Abbrev{
			{Name: "high shifts", Text: "{i:A | i ∈ I ∧ int_of_num(2 * (2 * δ) * L * w) ≤ ε(i)}"},
		},
	}, func(
		arg *Argument,
		I *Expr[Set[A]],
		m, mʹ, t, k *Arrow[A, Nat],
		ε *Arrow[A, Int],
		a, K, δ, L, w, N *Expr[Nat],
		d *Expr[Int],
		finite, positiveL, positiveW, few, volume, terminals, stubs, oldExponent, lowCount, total, floor, eachPaid Fact,
	) {
		highCount := arg.Have(
			"the clip bounds the high shifts as it bounds the low ones",
			"2 * δ * card(«high shifts») ≤ N",
			By(
				finite,
				positiveL,
				positiveW,
				few,
				floor,
				oldExponent,
				total,
				At(ClipHighCount, I, ε, arg.TermAs[Nat]("2 * δ"), L, w, N, d)))
		highShifts := arg.Have(
			"the high shifts number the indicators of a high shift",
			"Σ_{i∈I} disk_high_shift(2 * (2 * δ) * L * w, ε(i)) = card(«high shifts»)",
			Unfold(DiskHighShiftDef),
			By(
				finite,
				nat_sum.CountByIndicator.At(
					I,
					arg.TermAs[Fun[A, Bool]]("λi:A. int_of_num(2 * (2 * δ) * L * w) ≤ ε(i)"))))
		lowShift := arg.TermAs[Fun[A, Nat]]("λi:A. disk_low_shift(L * w, ε(i))")
		highShift := arg.TermAs[Fun[A, Nat]]("λi:A. disk_high_shift(2 * (2 * δ) * L * w, ε(i))")
		allowance := arg.TermAs[Fun[A, Nat]](
			"λi:A. " +
				"    m(i) + " +
				"    4 * a * K * t(i) + " +
				"    36 * a * k(i) + " +
				"    δ * (disk_low_shift(L * w, ε(i)) + disk_high_shift(2 * (2 * δ) * L * w, ε(i)))")
		paid := arg.Have(
			"summed over the parts, 4a times the new volume is paid by the allowances",
			"4 * a * Σ_{i∈I} m'(i) ≤ "+
				"Σ_{i∈I} m(i) + "+
				"4 * a * K * Σ_{i∈I} t(i) + "+
				"36 * a * Σ_{i∈I} k(i) + "+
				"δ * Σ_{i∈I} disk_low_shift(L * w, ε(i)) + "+
				"δ * Σ_{i∈I} disk_high_shift(2 * (2 * δ) * L * w, ε(i))",
			ByArith(
				finite,
				eachPaid,
				nat_sum.ScalarLeft.At(arg.TermAs[Nat]("4 * a"), mʹ, I),
				nat_sum.Monotone.At(I, arg.TermAs[Fun[A, Nat]]("λi:A. 4 * a * m'(i)"), allowance),
				nat_sum.Add.At(
					arg.TermAs[Fun[A, Nat]]("λi:A. m(i) + 4 * a * K * t(i) + 36 * a * k(i)"),
					arg.TermAs[Fun[A, Nat]](
						"λi:A. δ * (disk_low_shift(L * w, ε(i)) + disk_high_shift(2 * (2 * δ) * L * w, ε(i)))"),
					I),
				nat_sum.Add.At(
					arg.TermAs[Fun[A, Nat]]("λi:A. m(i) + 4 * a * K * t(i)"),
					arg.TermAs[Fun[A, Nat]]("λi:A. 36 * a * k(i)"),
					I),
				nat_sum.Add.At(m, arg.TermAs[Fun[A, Nat]]("λi:A. 4 * a * K * t(i)"), I),
				nat_sum.ScalarLeft.At(arg.TermAs[Nat]("4 * a * K"), t, I),
				nat_sum.ScalarLeft.At(arg.TermAs[Nat]("36 * a"), k, I),
				nat_sum.ScalarLeft.At(
					δ,
					arg.TermAs[Fun[A, Nat]](
						"λi:A. disk_low_shift(L * w, ε(i)) + disk_high_shift(2 * (2 * δ) * L * w, ε(i))"),
					I),
				nat_sum.Add.At(lowShift, highShift, I)))
		fewer := arg.Have(
			"card(I) ≤ N, scaled by L·w",
			"card(I) * (L * w) ≤ N * (L * w)",
			ByArith(few))
		shifts := arg.Have(
			"each shift is at least −L·w, so they add up to at least −L·w·N",
			"-int_of_num(L * w * N) ≤ Σ_{i∈I} ε(i)",
			ByArith(
				finite,
				floor,
				fewer,
				At(int_sum.Monotone, I, arg.TermAs[Fun[A, Int]]("λi:A. -int_of_num(L * w)"), ε),
				At(int_sum.Const, I, arg.TermAs[Int]("-int_of_num(L * w)"))))
		arg.Show(
			"so a times the new volume is within N, and the new exponent at least −2L·w·N",
			ByArith(volume, terminals, stubs, lowCount, highCount, highShifts, paid, oldExponent, shifts))
	}),
})}
