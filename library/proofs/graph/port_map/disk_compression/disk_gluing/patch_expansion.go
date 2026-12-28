package disk_gluing

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/disk_compression/disk_crossing"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/disk_compression/polygon_web"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/disk_value"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/port_map"
	"github.com/euc-ai/xugo/library/proofs/iterate/nat/nat_sum"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_div_mod"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_monus"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/real/real_dyadic"
	"github.com/euc-ai/xugo/library/proofs/real/real_int"
	"github.com/euc-ai/xugo/library/proofs/real/real_pow"
	"github.com/euc-ai/xugo/library/proofs/real/real_ring"
	"github.com/euc-ai/xugo/library/proofs/real/real_zpow"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/registry"
)

// DiskPieceWindows — an integer function T of the first s letters, at most 2^(Hw + P + G) in size
// and near on every word below 2^w (modulo 2^((L + H)w), within 2^-((L + H)w)) to a dyadic sum of
// m ≤ 2^G pieces at most 2^P in size, is an exact dyadic sum of m + 2(P + G + 3) pieces with
// exponents in [−Lw, (H + M)w]: the pieces whose exponents fall in the window [−Lw, Hw), the
// signed digits of the integer above the window at the exponents Hw + k, and those of the integer
// below it at −Lw + k, k ≤ P + G + 2 ≤ Mw (DyadicWindowSplit, DiskDigitPieces); the size of T is
// what bounds the integer above the window. The split is made at the word cut to its first s
// letters, so its two integers read only those letters and their digits are table pieces; a piece
// outside the window is replaced by the zero table at −Lw. Only the pieces of the window can have
// an exponent strictly between −(L − M)w and Hw, and they keep their narrow table bound n ≤ h.
var DiskPieceWindows = diskPieceWindowsThm{family.Add(registry.ProofEntry{
	Name: "DiskPieceWindows",
	Key:  "prop_41b1bd52a9822102",
	Build: family.Sections(Statement{
		Binders: "∀s w h n L H M m P G:num. " +
			"∀c:(num → int). " +
			"∀g:(num → (num → num) → int). " +
			"∀T:((num → num) → int).",
		Hypotheses: []string{
			"0 < s",
			"s * w ≤ h",
			"n ≤ h",
			"M ≤ L",
			"P + G + 2 ≤ M * w",
			"m ≤ 2 ^ G",
			"∀j:num. j < m ⇒ disk_bounded_piece(s, w, n, g(j))",
			"∀j:num. ∀x:(num → num). j < m ⇒ |real_of_int(g(j, x))| ≤ &2 ^ P",
			"∀x y:(num → num). (∀i:num. i < s ⇒ x(i) = y(i)) ⇒ T(x) = T(y)",
			"∀x:(num → num). " +
				"    (∀i:num. i < s ⇒ x(i) < 2 ^ w) ⇒ " +
				"    |real_of_int(T(x))| ≤ &2 ^ (H * w + P + G) ∧ " +
				"    real_near((L + H) * w, " +
				"        &1 / &2 ^ ((L + H) * w), " +
				"        real_of_int(T(x)), " +
				"        Σ_{j<m} real_zpow(&2, c(j)) * real_of_int(g(j, x)))",
		},
		Conclusion: "∃F:(num → (num → num) → int). ∃e:(num → int). " +
			"    (∀j:num. " +
			"        j < m + 2 * (P + G + 3) ⇒ " +
			"        -(L * w) ≤ e(j) ∧ " +
			"        e(j) ≤ (H + M) * w ∧ " +
			"        disk_bounded_piece(s, w, h, F(j)) ∧ " +
			"        (-((L - M) * w) < e(j) ∧ e(j) < H * w ⇒ disk_bounded_piece(s, w, n, F(j)))) ∧ " +
			"    (∀x:(num → num). " +
			"        (∀i:num. i < s ⇒ x(i) < 2 ^ w) ⇒ " +
			"        real_of_int(T(x)) = Σ_{j<m + 2 * (P + G + 3)} real_zpow(&2, e(j)) * real_of_int(F(j, x)))",
		Abbrev: Abbrev{
			{Name: "central", Text: "λx:(num → num). λj:num. " +
				"    COND(-int_of_num(L * w) ≤ c(j) ∧ c(j) < int_of_num(H * w), " +
				"        real_zpow(&2, c(j)) * real_of_int(g(j, x)), " +
				"        &0)"},
			{Name: "cut", Text: "λx:(num → num). λi:num. COND(i < s, x(i), 0)"},
			{Name: "zero piece", Text: "λx:(num → num). int_of_num(0)"},
			{Name: "exponents", Text: "λj:num. " +
				"    COND(j < m, " +
				"        COND(-int_of_num(L * w) ≤ c(j) ∧ c(j) < int_of_num(H * w), c(j), -int_of_num(L * w)), " +
				"        COND(j < m + (P + G + 3), " +
				"            int_of_num(H * w) + int_of_num(j - m), " +
				"            -int_of_num(L * w) + int_of_num(j - (m + (P + G + 3)))))"},
			{Name: "pieces", Text: "λq r:(num → (num → num) → int). λj:num. " +
				"    COND(j < m, " +
				"        COND(-int_of_num(L * w) ≤ c(j) ∧ c(j) < int_of_num(H * w), g(j), «zero piece»), " +
				"        COND(j < m + (P + G + 3), q(j - m), r(j - (m + (P + G + 3)))))"},
			{Name: "term", Text: "λq r:(num → (num → num) → int). λx:(num → num). λj:num. " +
				"    real_zpow(&2, «exponents»(j)) * real_of_int(«pieces»(q, r, j, x))"},
		},
	}, diskPieceWindowsSections),
})}

func diskPieceWindowsSections(ctx *Script, headline string) *GoalStackNode {
	// A block of signed digits placed at the exponents z + k is the integer they expand,
	// scaled by 2^z.
	digitBlock := ctx.Lemma(
		"∀z:int. ∀D:num. ∀f:(num → int). "+
			"    Σ_{k<D} real_zpow(&2, z + int_of_num(k)) * real_of_int(f(k)) = "+
			"    real_zpow(&2, z) * real_of_int(Σ_{k<D} f(k) * 2 ^ k)",
		func(a *Argument, z *Expr[Int], D *Expr[Nat], f *Arrow[Nat, Int]) {
			two := a.TermAs[Real]("&2")
			cast := a.Have(
				"the integer sum read as a real is the sum of its terms read as reals",
				"real_of_int(Σ_{k<D} f(k) * 2 ^ k) = Σ_{k<D} real_of_int(f(k)) * &2 ^ k",
				Simp(
					Fwd(num_segment.FiniteBelowStrict),
					Fwd(real_int.MulBridge),
					Fwd(real_int.OfNumBridge),
					Fwd(real_pow.OfNumPow),
					Fwd(real_int.IntSumBridge)),
				Refl())
			commuted := a.Have(
				"with each power of two written first",
				"Σ_{k<D} real_of_int(f(k)) * &2 ^ k = Σ_{k<D} &2 ^ k * real_of_int(f(k))",
				ByArith(real_sum.CongruenceEverywhere.At(
					a.TermAs[Set[Nat]]("{k:num | k < D}"),
					a.TermAs[Fun[Nat, Real]]("λk:num. real_of_int(f(k)) * &2 ^ k"),
					a.TermAs[Fun[Nat, Real]]("λk:num. &2 ^ k * real_of_int(f(k))"))))
			powers := a.Have(
				"2^(z + k) is 2^z·2^k",
				"∀k:num. k < D ⇒ real_zpow(&2, z + int_of_num(k)) = real_zpow(&2, z) * &2 ^ k",
				Derive(func(b *Argument) {
					k := b.FixAs[Nat]("k")
					b.Show(
						"by the law of exponents",
						By(real_zpow.ZpowAdd.At(two, z, b.TermAs[Int]("int_of_num(k)")), real_zpow.ZpowOfNum.At(two, k)))
				}))
			scaled := a.Have(
				"so the common factor 2^z comes out of the sum",
				"Σ_{k<D} real_zpow(&2, z + int_of_num(k)) * real_of_int(f(k)) = "+
					"real_zpow(&2, z) * Σ_{k<D} &2 ^ k * real_of_int(f(k))",
				By(
					powers,
					real_sum.ScaledWeights.At(
						D,
						a.TermAs[Real]("real_zpow(&2, z)"),
						a.TermAs[Fun[Nat, Real]]("λk:num. &2 ^ k"),
						a.TermAs[Fun[Nat, Real]]("λk:num. real_zpow(&2, z + int_of_num(k))"),
						a.TermAs[Fun[Nat, Real]]("λk:num. real_of_int(f(k))"))))
			a.Show(
				"and what is left is the integer the digits expand",
				By(cast, commuted, scaled))
		})

	// Integers chosen at every word below 2^w, read at the word cut to its first s letters, keep
	// their bounds and the split of T, and read only those letters: the cut of a word below 2^w is
	// below 2^w, words that agree below s have one cut, and T and the pieces read a word and its cut
	// alike.
	chosenAtCut := ctx.Lemma(Statement{
		Binders: "∀s w n m L H B:num. " +
			"∀c:(num → int). " +
			"∀g:(num → (num → num) → int). " +
			"∀T Q R:((num → num) → int).",
		Hypotheses: []string{
			"∀j:num. j < m ⇒ disk_bounded_piece(s, w, n, g(j))",
			"∀x y:(num → num). (∀i:num. i < s ⇒ x(i) = y(i)) ⇒ T(x) = T(y)",
			"∀x:(num → num). " +
				"    (∀i:num. i < s ⇒ x(i) < 2 ^ w) ⇒ " +
				"    |Q(x)| ≤ 2 ^ B ∧ " +
				"    |R(x)| ≤ 2 ^ B ∧ " +
				"    real_of_int(T(x)) = " +
				"    Σ_{j<m} «central»(x, j) + &2 ^ (H * w) * real_of_int(Q(x)) + real_of_int(R(x)) / &2 ^ (L * w)",
		},
		Conclusion: "(∀x:(num → num). " +
			"    (∀i:num. i < s ⇒ x(i) < 2 ^ w) ⇒ |Q(«cut»(x))| ≤ 2 ^ B ∧ |R(«cut»(x))| ≤ 2 ^ B) ∧ " +
			"(∀x:(num → num). " +
			"    (∀i:num. i < s ⇒ x(i) < 2 ^ w) ⇒ " +
			"    real_of_int(T(x)) = " +
			"    Σ_{j<m} «central»(x, j) + " +
			"    &2 ^ (H * w) * real_of_int(Q(«cut»(x))) + " +
			"    real_of_int(R(«cut»(x))) / &2 ^ (L * w)) ∧ " +
			"(∀x y:(num → num). " +
			"    (∀i:num. i < s ⇒ x(i) = y(i)) ⇒ Q(«cut»(x)) = Q(«cut»(y)) ∧ R(«cut»(x)) = R(«cut»(y)))",
	},
		func(
			a *Argument,
			s, w, n, m, L, H, B *Expr[Nat],
			c *Arrow[Nat, Int],
			g *Arrow2[Nat, Fun[Nat, Nat], Int],
			T, Q, R *Arrow[Fun[Nat, Nat], Int],
			narrowPieces, local, chosen Fact,
		) {
			keeps := a.Have(
				"the cut keeps the first s letters",
				"∀x:(num → num). ∀i:num. i < s ⇒ «cut»(x, i) = x(i)",
				ByArith())
			sameCut := a.Have(
				"words that agree below s have one cut",
				"∀x y:(num → num). (∀i:num. i < s ⇒ x(i) = y(i)) ⇒ «cut»(x) = «cut»(y)",
				Derive(func(b *Argument) {
					b.FixAs[Fun[Nat, Nat]]("x")
					b.FixAs[Fun[Nat, Nat]]("y")
					agree := b.Assume()
					b.Show(
						"the two cuts agree at every position",
						Funext(),
						Derive(func(d *Argument) {
							d.FixAs[Nat]("i")
							d.Show(
								"below s both read the common letter, from s on both read 0",
								By(agree))
						}))
				}))
			cutFits := a.Have(
				"the cut of a word below 2^w is below 2^w",
				"∀x:(num → num). (∀i:num. i < s ⇒ x(i) < 2 ^ w) ⇒ (∀i:num. i < s ⇒ «cut»(x, i) < 2 ^ w)",
				Derive(func(b *Argument) {
					b.FixAs[Fun[Nat, Nat]]("x")
					word := b.Assume()
					b.Show(
						"below s the cut reads the word",
						ByArith(word))
				}))
			pieceLocal := a.Have(
				"a piece reads the word and its cut alike",
				"∀x:(num → num). ∀j:num. j < m ⇒ g(j, «cut»(x)) = g(j, x)",
				Derive(func(b *Argument) {
					x := b.FixAs[Fun[Nat, Nat]]("x")
					j := b.FixAs[Nat]("j")
					index := b.Assume()
					b.Show(
						"pieces read only their first s letters",
						By(
							index,
							narrowPieces.At(j),
							keeps.At(x),
							disk_value.DiskBoundedPieceLocal.At(
								s,
								w,
								n,
								b.TermAs[Fun[Fun[Nat, Nat], Int]]("g(j)"),
								b.TermAs[Fun[Nat, Nat]]("«cut»(x)"),
								x)))
				}))
			a.Show(
				"at the cut of a word below 2^w, Q and R keep their bounds "+
					"and the split of T, and read only the first s letters",
				SplitConjAll(
					Case(
						"at a word below 2^w, Q and R at the cut keep their bounds",
						Derive(func(b *Argument) {
							x := b.FixAs[Fun[Nat, Nat]]("x")
							word := b.Assume()
							b.Show(
								"the cut word is below 2^w",
								By(word, cutFits.At(x), chosen.At(b.TermAs[Fun[Nat, Nat]]("«cut»(x)"))))
						})),
					Case(
						"and the split at the cut is the split at x",
						Derive(func(b *Argument) {
							x := b.FixAs[Fun[Nat, Nat]]("x")
							word := b.Assume()
							cut := b.TermAs[Fun[Nat, Nat]]("«cut»(x)")
							central := b.Have(
								"the central parts at x and at its cut agree term by term",
								"∀j:num. j < m ⇒ «central»(«cut»(x), j) = «central»(x, j)",
								Derive(func(d *Argument) {
									j := d.FixAs[Nat]("j")
									index := d.Assume()
									d.Show(
										"the pieces read x and its cut alike",
										By(index, pieceLocal.At(x, j)))
								}))
							sums := b.Have(
								"so the central sums agree",
								"Σ_{j<m} «central»(«cut»(x), j) = Σ_{j<m} «central»(x, j)",
								By(
									central,
									real_sum.Congruence.At(
										b.TermAs[Set[Nat]]("{j:num | j < m}"),
										b.TermAs[Fun[Nat, Real]]("λj:num. «central»(«cut»(x), j)"),
										b.TermAs[Fun[Nat, Real]]("λj:num. «central»(x, j)"))))
							same := b.Have(
								"T reads x and its cut alike",
								"T(«cut»(x)) = T(x)",
								By(keeps, local.At(cut, x)))
							split := b.Have(
								"the chosen split at the cut word",
								"real_of_int(T(«cut»(x))) = "+
									"Σ_{j<m} «central»(«cut»(x), j) + "+
									"&2 ^ (H * w) * real_of_int(Q(«cut»(x))) + "+
									"real_of_int(R(«cut»(x))) / &2 ^ (L * w)",
								By(word, cutFits.At(x), chosen.At(cut)))
							b.Show(
								"T(x) is T at its cut",
								By(same, split, sums))
						})),
					Case(
						"and words that agree below s have one cut",
						Derive(func(b *Argument) {
							x := b.FixAs[Fun[Nat, Nat]]("x")
							y := b.FixAs[Fun[Nat, Nat]]("y")
							agree := b.Assume()
							b.Show(
								"the two words have one cut",
								By(agree, sameCut.At(x, y)))
						}))))
		})

	return ctx.Theorem(headline, func(
		a *Argument,
		s, w, h, n, L, H, M, m, P, G *Expr[Nat],
		c *Arrow[Nat, Int],
		g *Arrow2[Nat, Fun[Nat, Nat], Int],
		T *Arrow[Fun[Nat, Nat], Int],
		positive, lettersFit, narrowFits, lowerM, room, few, narrowPieces, sizes, local, near Fact,
	) {
		D := a.TermAs[Nat]("P + G + 3")
		width := a.TermAs[Nat]("P + G + 2")
		lowEnd := a.TermAs[Int]("-int_of_num(L * w)")
		highEnd := a.TermAs[Int]("int_of_num(H * w)")
		products := a.Have(
			"M·w ≤ L·w, as M ≤ L",
			"M * w ≤ L * w",
			ByArith(lowerM))
		monus := a.Have(
			"so (L − M)·w + M·w = L·w",
			"(L - M) * w + M * w = L * w",
			ByArith(products, nat_monus.RightSubDistrib.At(L, M, w)))

		// The window split at each word, its two integers chosen once for all words.
		perWord := a.Have(
			"at a word below 2^w the window split of T(x) has integer parts q and r",
			"∀x:(num → num). ∃q r:int. "+
				"    (∀i:num. i < s ⇒ x(i) < 2 ^ w) ⇒ "+
				"    |q| ≤ 2 ^ (P + G + 2) ∧ "+
				"    |r| ≤ 2 ^ (P + G + 2) ∧ "+
				"    real_of_int(T(x)) = "+
				"    Σ_{j<m} «central»(x, j) + &2 ^ (H * w) * real_of_int(q) + real_of_int(r) / &2 ^ (L * w)",
			Derive(func(b *Argument) {
				x := b.FixAs[Fun[Nat, Nat]]("x")
				b.Cases(b.TermAs[Bool]("∀i:num. i < s ⇒ x(i) < 2 ^ w"))
				b.When(
					"on a word below 2^w the window [−Lw, Hw) splits T(x)",
					func(d *Argument, word Fact) {
						terms := d.Have(
							"each piece is an integer at most 2^P in size",
							"∀j:num. j < m ⇒ integer(real_of_int(g(j, x))) ∧ |real_of_int(g(j, x))| ≤ &2 ^ P",
							By(sizes, real_int.RepresentativeIsInteger))
						_, _, split := d.Obtain2As[Real, Real](
							"T(x) is its central part, plus 2^(Hw)·Q, plus R/2^(Lw), Q and R integers",
							"∃Q R:real. "+
								"    integer(Q) ∧ "+
								"    integer(R) ∧ "+
								"    |Q| ≤ &2 ^ (P + G + 2) ∧ "+
								"    |R| ≤ &2 ^ (P + G + 2) ∧ "+
								"    real_of_int(T(x)) = Σ_{j<m} «central»(x, j) + &2 ^ (H * w) * Q + R / &2 ^ (L * w)",
							ByArith(
								word,
								near.At(x),
								terms,
								few,
								real_int.RepresentativeIsInteger.At(T.Apply(x)),
								real_dyadic.DyadicWindowSplit.At(
									d.TermAs[Real]("real_of_int(T(x))"),
									m,
									P,
									G,
									d.TermAs[Nat]("L * w"),
									d.TermAs[Nat]("H * w"),
									d.TermAs[Nat]("(L + H) * w"),
									d.TermAs[Nat]("(L + H) * w"),
									c,
									d.TermAs[Fun[Nat, Real]]("λj:num. real_of_int(g(j, x))"))))
						back := d.Have(
							"Q and R are the reals of their integer parts",
							"real_of_int(int_of_real(Q)) = Q ∧ real_of_int(int_of_real(R)) = R",
							By(split, real_int.IntOfRealMembership))
						d.Take(d.TermAs[Int]("int_of_real(Q)"))
						d.Take(d.TermAs[Int]("int_of_real(R)"))
						d.Show(
							"the integer parts keep the bounds and the split",
							ByArith(
								back,
								split,
								real_int.LessEqBridge,
								real_int.AbsBridge,
								real_int.OfNumBridge,
								real_pow.OfNumPow))
					})
				b.Otherwise(
					"off the alphabet nothing is asked",
					func(d *Argument, offWord Fact) {
						d.Take(d.TermAs[Int]("int_of_num(0)"))
						d.Take(d.TermAs[Int]("int_of_num(0)"))
						d.Show(
							"the word is not below 2^w",
							By(offWord))
					})
			}))
		Q, R, chosen := a.Obtain2As[Fun[Fun[Nat, Nat], Int], Fun[Fun[Nat, Nat], Int]](
			"so integers Q(x) and R(x) can be chosen at every word at once",
			"∃Q R:((num → num) → int). ∀x:(num → num). "+
				"    (∀i:num. i < s ⇒ x(i) < 2 ^ w) ⇒ "+
				"    |Q(x)| ≤ 2 ^ (P + G + 2) ∧ "+
				"    |R(x)| ≤ 2 ^ (P + G + 2) ∧ "+
				"    real_of_int(T(x)) = "+
				"    Σ_{j<m} «central»(x, j) + &2 ^ (H * w) * real_of_int(Q(x)) + real_of_int(R(x)) / &2 ^ (L * w)",
			By(perWord))

		// Read at the word cut to its first s letters, Q and R depend on those letters alone.
		cutParts := a.Conjuncts(
			GroupPremises(narrowPieces, local, chosen, At(chosenAtCut, s, w, n, m, L, H, width, c, g, T, Q, R)),
			"at the cut of a word below 2^w, Q and R are at most 2^(P + G + 2) in size",
			"T(x) splits with the integers chosen at the cut of x",
			"Q and R at the cut read only the first s letters")
		bounded, atCut, localQR := cutParts[0], cutParts[1], cutParts[2]

		// Their signed digits are table pieces.
		_, digitsQ := a.ObtainAs[Fun2[Nat, Fun[Nat, Nat], Int]](
			"the signed digits Dq of Q at the cut are table pieces",
			"∃Dq:(num → (num → num) → int). "+
				"    (∀k:num. disk_bounded_piece(s, w, h, Dq(k))) ∧ "+
				"    (∀x:(num → num). "+
				"        (∀i:num. i < s ⇒ x(i) < 2 ^ w) ⇒ Q(«cut»(x)) = Σ_{k<P + G + 2 + 1} Dq(k, x) * 2 ^ k)",
			By(
				positive,
				lettersFit,
				localQR,
				bounded,
				disk_value.DiskDigitPieces.At(
					s,
					w,
					h,
					width,
					a.TermAs[Fun[Fun[Nat, Nat], Int]]("λx:(num → num). Q(«cut»(x))"))))
		_, digitsR := a.ObtainAs[Fun2[Nat, Fun[Nat, Nat], Int]](
			"and so are the signed digits Dr of R at the cut",
			"∃Dr:(num → (num → num) → int). "+
				"    (∀k:num. disk_bounded_piece(s, w, h, Dr(k))) ∧ "+
				"    (∀x:(num → num). "+
				"        (∀i:num. i < s ⇒ x(i) < 2 ^ w) ⇒ R(«cut»(x)) = Σ_{k<P + G + 2 + 1} Dr(k, x) * 2 ^ k)",
			By(
				positive,
				lettersFit,
				localQR,
				bounded,
				disk_value.DiskDigitPieces.At(
					s,
					w,
					h,
					width,
					a.TermAs[Fun[Fun[Nat, Nat], Int]]("λx:(num → num). R(«cut»(x))"))))
		highDigits := a.Conjuncts(
			digitsQ,
			"the digits of Q are pieces",
			"they expand Q at the cut")
		lowDigits := a.Conjuncts(
			digitsR,
			"the digits of R are pieces",
			"they expand R at the cut")
		zero := a.Have(
			"the zero table is a piece",
			"disk_bounded_piece(s, w, h, «zero piece»)",
			ByArith(
				positive,
				lettersFit,
				disk_value.DiskTablePiece.At(
					s,
					w,
					h,
					a.TermAs[Fun[Fun[Nat, Nat], Int]]("λy:(num → num). int_of_num(0)"))))

		a.Take(a.TermAs[Fun2[Nat, Fun[Nat, Nat], Int]]("«pieces»(Dq, Dr)"))
		a.Take(a.TermAs[Fun[Nat, Int]]("«exponents»"))
		a.Show(
			"the pieces of the window, then the digits of Q above it and of R below it",
			SplitConj(
				Case(
					"every exponent lies in [−Lw, (H + M)w], and only the "+
						"window's pieces fall strictly between −(L − M)w and Hw",
					Derive(func(b *Argument) {
						j := b.FixAs[Nat]("j")
						inRange := b.Assume()
						b.Cases(b.TermAs[Bool]("j < m"))
						b.When(
							"a piece of the sum",
							func(d *Argument, inSum Fact) {
								d.Cases(d.TermAs[Bool]("-int_of_num(L * w) ≤ c(j) ∧ c(j) < int_of_num(H * w)"))
								d.When(
									"in the window it is kept, at its exponent, and widened to h",
									func(e *Argument, window Fact) {
										e.Show(
											"its exponent is below Hw ≤ (H + M)w",
											ByArith(
												window,
												inSum,
												narrowFits,
												narrowPieces.At(j),
												disk_value.DiskBoundedPieceWiden.At(
													s,
													w,
													n,
													h,
													e.TermAs[Fun[Fun[Nat, Nat], Int]]("g(j)"))))
									})
								d.Otherwise(
									"outside the window it is replaced by the zero table at −Lw, below −(L − M)w",
									func(e *Argument, outside Fact) {
										e.Cases(e.TermAs[Bool]("-int_of_num(L * w) ≤ c(j)"))
										e.When(
											"its exponent reaches Hw",
											func(f *Argument, above Fact) {
												f.Show(
													"−Lw ≤ −(L − M)w",
													ByArith(Normalized, above, outside, inSum, zero, monus))
											})
										e.Otherwise(
											"its exponent is below −Lw",
											func(f *Argument, below Fact) {
												f.Show(
													"−Lw ≤ −(L − M)w",
													ByArith(Normalized, below, inSum, zero, monus))
											})
									})
							})
						b.Otherwise(
							"a digit",
							func(d *Argument, beyond Fact) {
								d.Cases(d.TermAs[Bool]("j < m + (P + G + 3)"))
								d.When(
									"a digit of Q, at Hw + (j − m) ≤ (H + M)w",
									func(e *Argument, high Fact) {
										digit := e.Have(
											"j − m ≤ P + G + 2 ≤ Mw",
											"j - m ≤ M * w",
											ByArith(beyond, high, room))
										e.Show(
											"its exponent is at least Hw",
											ByArith(Normalized, beyond, high, digit, highDigits[0].At(e.TermAs[Nat]("j - m"))))
									})
								d.Otherwise(
									"a digit of R, at −Lw + (j − m − (P + G + 3)) ≤ −(L − M)w",
									func(e *Argument, low Fact) {
										digit := e.Have(
											"j − m − (P + G + 3) ≤ P + G + 2 ≤ Mw",
											"j - (m + (P + G + 3)) ≤ M * w",
											ByArith(inRange, room))
										e.Show(
											"its exponent is at most −Lw + Mw",
											ByArith(
												Normalized,
												beyond,
												low,
												digit,
												monus,
												lowDigits[0].At(e.TermAs[Nat]("j - (m + (P + G + 3))"))))
									})
							})
					})),
				Case(
					"on a word below 2^w the three blocks sum to the central part, 2^(Hw)·Q and R/2^(Lw)",
					Derive(func(b *Argument) {
						x := b.FixAs[Fun[Nat, Nat]]("x")
						word := b.Assume()
						windowTerms := b.Have(
							"below m a term is the central term",
							"∀j:num. j < m ⇒ «term»(Dq, Dr, x, j) = «central»(x, j)",
							Derive(func(d *Argument) {
								d.FixAs[Nat]("j")
								inSum := d.Assume()
								d.Show(
									"inside the window it is the piece, outside it the zero table",
									By(
										inSum,
										real_int.OfNumBridge.At(d.TermAs[Nat]("0")),
										real_ring.MulRightZero.At(d.TermAs[Real]("real_zpow(&2, -int_of_num(L * w))"))))
							}))
						windowSum := b.Have(
							"so the first block is the central part",
							"Σ_{j<m} «term»(Dq, Dr, x, j) = Σ_{j<m} «central»(x, j)",
							By(
								windowTerms,
								real_sum.Congruence.At(
									b.TermAs[Set[Nat]]("{j:num | j < m}"),
									b.TermAs[Fun[Nat, Real]]("λj:num. «term»(Dq, Dr, x, j)"),
									b.TermAs[Fun[Nat, Real]]("λj:num. «central»(x, j)"))))
						highTerms := b.Have(
							"the k-th term of the second block is the k-th digit of Q at Hw + k",
							Statement{
								Binders: "∀k:num.",
								Hypotheses: []string{
									"k < P + G + 3",
								},
								Conclusion: "«term»(Dq, Dr, x, m + k) = " +
									"real_zpow(&2, int_of_num(H * w) + int_of_num(k)) * real_of_int(Dq(k, x))",
							},
							Derive(func(d *Argument) {
								d.FixAs[Nat]("k")
								digit := d.Assume()
								place := d.Have(
									"m + k is past m and before m + P + G + 3",
									"¬(m + k < m) ∧ m + k < m + (P + G + 3) ∧ m + k - m = k",
									ByArith(digit))
								d.Show(
									"so it is in the second block",
									By(place))
							}))
						lowTerms := b.Have(
							"the k-th term of the third block is the k-th digit of R at −Lw + k",
							Statement{
								Binders: "∀k:num.",
								Hypotheses: []string{
									"k < P + G + 3",
								},
								Conclusion: "«term»(Dq, Dr, x, m + (P + G + 3) + k) = " +
									"real_zpow(&2, -int_of_num(L * w) + int_of_num(k)) * real_of_int(Dr(k, x))",
							},
							Derive(func(d *Argument) {
								d.FixAs[Nat]("k")
								d.Assume()
								place := d.Have(
									"m + (P + G + 3) + k is past both blocks",
									"¬(m + (P + G + 3) + k < m) ∧ "+
										"¬(m + (P + G + 3) + k < m + (P + G + 3)) ∧ "+
										"m + (P + G + 3) + k - (m + (P + G + 3)) = k",
									ByArith())
								d.Show(
									"so it is in the third block",
									By(place))
							}))
						count := b.Have(
							"P + G + 2 + 1 is P + G + 3",
							"P + G + 2 + 1 = P + G + 3",
							ByArith())
						expansions := b.Have(
							"Q and R at the cut are the integers their digits expand",
							"Q(«cut»(x)) = Σ_{k<P + G + 3} Dq(k, x) * 2 ^ k ∧ R(«cut»(x)) = Σ_{k<P + G + 3} Dr(k, x) * 2 ^ k",
							By(count, word, highDigits[1].At(x), lowDigits[1].At(x)))
						highSum := b.Have(
							"so the second block is 2^(Hw)·Q",
							"Σ_{k<P + G + 3} «term»(Dq, Dr, x, m + k) = &2 ^ (H * w) * real_of_int(Q(«cut»(x)))",
							By(
								highTerms,
								expansions,
								real_sum.Congruence.At(
									b.TermAs[Set[Nat]]("{k:num | k < P + G + 3}"),
									b.TermAs[Fun[Nat, Real]]("λk:num. «term»(Dq, Dr, x, m + k)"),
									b.TermAs[Fun[Nat, Real]](
										"λk:num. real_zpow(&2, int_of_num(H * w) + int_of_num(k)) * real_of_int(Dq(k, x))")),
								At(digitBlock, highEnd, D, b.TermAs[Fun[Nat, Int]]("λk:num. Dq(k, x)")),
								real_zpow.ZpowOfNum.At(b.TermAs[Real]("&2"), b.TermAs[Nat]("H * w"))))
						lowSum := b.Have(
							"and the third block is R/2^(Lw)",
							"Σ_{k<P + G + 3} «term»(Dq, Dr, x, m + (P + G + 3) + k) = real_of_int(R(«cut»(x))) / &2 ^ (L * w)",
							ByArith(
								lowTerms,
								expansions,
								real_sum.Congruence.At(
									b.TermAs[Set[Nat]]("{k:num | k < P + G + 3}"),
									b.TermAs[Fun[Nat, Real]]("λk:num. «term»(Dq, Dr, x, m + (P + G + 3) + k)"),
									b.TermAs[Fun[Nat, Real]](
										"λk:num. real_zpow(&2, -int_of_num(L * w) + int_of_num(k)) * real_of_int(Dr(k, x))")),
								At(digitBlock, lowEnd, D, b.TermAs[Fun[Nat, Int]]("λk:num. Dr(k, x)")),
								real_zpow.ZpowNeg.At(b.TermAs[Real]("&2"), b.TermAs[Int]("int_of_num(L * w)")),
								real_zpow.ZpowOfNum.At(b.TermAs[Real]("&2"), b.TermAs[Nat]("L * w"))))
						blocks := b.Have(
							"the index range is the three blocks",
							"m + 2 * (P + G + 3) = m + (P + G + 3) + (P + G + 3)",
							ByArith())
						terms := b.TermAs[Fun[Nat, Real]]("λj:num. «term»(Dq, Dr, x, j)")
						b.Show(
							"so the sum over the three blocks is T(x)",
							By(
								blocks,
								word,
								atCut.At(x),
								windowSum,
								highSum,
								lowSum,
								real_sum.BelowSplit.At(b.TermAs[Nat]("m + (P + G + 3)"), D, terms),
								real_sum.BelowSplit.At(m, D, terms)))
					}))))
	})
}

// PatchWindows — under the crossing rule a port map on at most K vertices has, past a width W,
// an exact dyadic expansion of its boundary value into at most 2^(2w) bounded pieces whose
// exponents lie in [−Lw, (H + M)w], only those strictly between −(L − M)w and Hw needing the
// narrow tables. The map compiles to a web of cost 8 on 4K sites (PortMapPolygonWeb), which
// uncrosses, accurate to 2^-((L + H)w), into at most 2^w straight webs (PolygonUncrossing); each
// glues to an exact sum of narrow pieces (DiskGluing), and the pieces of all leaves, listed as
// one sequence, are made exact by the windows of DiskPieceWindows. The counts are polynomial in
// w against 2^w, so they fit below 2^(2w) once w is large.
var PatchWindows = patchWindowsThm{family.Add(registry.ProofEntry{
	Name: "PatchWindows",
	Key:  "prop_8dab3211babf1b53",
	Reading: "One exact dyadic expansion works for every exterior assignment. Its " +
		"exponents occupy a bounded window and the interior terms use narrow local tables.",
	Build: family.Sections(Statement{
		Binders: "∀K:num.",
		Hypotheses: []string{
			"disk_crossing_rule",
			"0 < K",
		},
		Conclusion: "∃M:num. 0 < M ∧ (∀L H:num. 2 * M < L ∧ 2 * M < H ⇒ «windowed expansion»(M, L, H))",
		Abbrev: Abbrev{
			{Name: "windowed expansion", Text: "λM L H:num. " +
				"∃W:num. " +
				"∀V:set(num). " +
				"∀σ:(prod(num, num) → prod(num, num)). " +
				"∀s:num. " +
				"∀b:(num → prod(num, num)). " +
				"∀w:num. " +
				"∀f:(num → (num → num) → int). " +
				"    W ≤ w ∧ " +
				"    port_map_on(V, σ) ∧ " +
				"    card(V) ≤ K ∧ " +
				"    0 < s ∧ " +
				"    injective_on({i:num | i < s}, b) ∧ " +
				"    port_boundary(s, b) ⊆ port_open(V, σ) ∧ " +
				"    (∀v:num. ∀y:(num → num). v ∈ V ⇒ |real_of_int(f(v, y))| ≤ &2 ^ w) ⇒ " +
				"    ∃m:num. ∃F:(num → (num → num) → int). ∃e:(num → int). " +
				"        m ≤ 2 ^ (2 * w) ∧ " +
				"        (∀i:num. " +
				"            i < m ⇒ " +
				"            -int_of_num(L * w) ≤ e(i) ∧ " +
				"            e(i) ≤ int_of_num((H + M) * w) ∧ " +
				"            disk_bounded_piece(s, w, 1000 * (K + 1) * w, F(i)) ∧ " +
				"            (-int_of_num((L - M) * w) < e(i) ∧ e(i) < int_of_num(H * w) ⇒ " +
				"                disk_bounded_piece(s, w, 1000 * w, F(i)))) ∧ " +
				"        (∀x:(num → num). " +
				"            (∀i:num. i < s ⇒ x(i) < 2 ^ w) ⇒ " +
				"            real_of_int(disk_boundary_value(V, σ, s, b, w, f, x)) = " +
				"            Σ_{i<m} real_zpow(&2, e(i)) * real_of_int(F(i, x)))"},
		},
	}, patchWindowsSections),
})}

func patchWindowsSections(ctx *Script, headline string) *GoalStackNode {
	// The pieces of finitely many rows, c(y) of them in row y, are listed as one sequence:
	// the pairs (y, i) with i < c(y) are finite, at most card(Y)·B of them, and an enumeration
	// of the pairs turns the double sum into a single one (Fubini over the pairs, then Image
	// along the enumeration).
	flatten := ctx.Lemma(Statement{
		Binders: "∀Y:set(num → num). ∀c:((num → num) → num). ∀B:num.",
		Hypotheses: []string{
			"finite(Y)",
			"∀y:(num → num). y ∈ Y ⇒ c(y) ≤ B",
		},
		Conclusion: "∃n:num. ∃p:(num → num → num). ∃q:(num → num). " +
			"    n ≤ card(Y) * B ∧ " +
			"    (∀j:num. j < n ⇒ p(j) ∈ Y ∧ q(j) < c(p(j))) ∧ " +
			"    (∀G:((num → num) → num → real). Σ_{y∈Y} Σ_{i<c(y)} G(y, i) = Σ_{j<n} G(p(j), q(j)))",
		Abbrev: Abbrev{
			{Name: "pairs", Text: "{(y, i) | y:(num → num), i:num | y ∈ Y ∧ i ∈ {k:num | k < c(y)}}"},
		},
	},
		func(
			a *Argument,
			Y *Expr[Set[Fun[Nat, Nat]]],
			c *Arrow[Fun[Nat, Nat], Nat],
			B *Expr[Nat],
			finite, bounded Fact,
		) {
			pairSet := a.TermAs[Set[Prod[Fun[Nat, Nat], Nat]]]("«pairs»")
			rows := a.TermAs[Fun[Fun[Nat, Nat], Set[Nat]]]("λy:(num → num). {k:num | k < c(y)}")
			count := a.Have(
				"the pairs (y, i), i < c(y), are finite, as many as the rows add up to",
				"finite(«pairs») ∧ card(«pairs») = Σ_{y∈Y} card({k:num | k < c(y)})",
				By(
					finite,
					num_segment.FiniteBelowStrict,
					finite_set.FiniteProductDependent.At(
						a.TermAs[Fun2[Fun[Nat, Nat], Nat, Prod[Fun[Nat, Nat], Nat]]]("λy:(num → num). λi:num. (y, i)"),
						Y,
						rows),
					nat_sum.CardProductDependent.At(Y, rows)))
			rowSizes := a.Have(
				"each row has at most B pairs",
				"∀y:(num → num). y ∈ Y ⇒ card({k:num | k < c(y)}) ≤ B",
				By(bounded, num_segment.CardBelowStrict))
			few := a.Have(
				"so there are at most card(Y)·B pairs",
				"Σ_{y∈Y} card({k:num | k < c(y)}) ≤ card(Y) * B",
				ByArith(
					finite,
					rowSizes,
					nat_sum.Monotone.At(
						Y,
						a.TermAs[Fun[Fun[Nat, Nat], Nat]]("λy:(num → num). card({k:num | k < c(y)})"),
						a.TermAs[Fun[Fun[Nat, Nat], Nat]]("λy:(num → num). B")),
					nat_sum.SumConst.At(Y, B)))
			_, listing := a.ObtainAs[Fun[Nat, Prod[Fun[Nat, Nat], Nat]]](
				"the pairs are listed by the numbers below their count",
				"∃π:(num → prod(num → num, num)). "+
					"    (∀i:num. i < card(«pairs») ⇒ π(i) ∈ «pairs») ∧ "+
					"    (∀z:prod(num → num, num). z ∈ «pairs» ⇒ ∃i:num. i < card(«pairs») ∧ π(i) = z) ∧ "+
					"    injective_on({i:num | i < card(«pairs»)}, π)",
				By(count, num_segment.FiniteEnumeration.At(pairSet)))
			listed := a.Conjuncts(
				listing,
				"the listing runs in the pairs",
				"it reaches every pair",
				"it repeats none")
			a.Take(a.TermAs[Nat]("card(«pairs»)"))
			a.Take(a.TermAs[Fun[Nat, Fun[Nat, Nat]]]("λj:num. fst(π(j))"))
			a.Take(a.TermAs[Fun[Nat, Nat]]("λj:num. snd(π(j))"))
			a.Show(
				"the coordinates of the listing",
				SplitConj(
					Case(
						"there are at most card(Y)·B of them, each a pair of a row",
						SplitConj(
							Case(
								"at most card(Y)·B",
								ByArith(count, few)),
							Case(
								"each listed pair is (y, i) with y ∈ Y and i < c(y)",
								Derive(func(b *Argument) {
									j := b.FixAs[Nat]("j")
									index := b.Assume()
									b.Show(
										"it is one of the pairs",
										By(index, listed[0].At(j), pairs.Fst, pairs.Snd))
								})))),
					Case(
						"and they list the double sum once",
						Derive(func(b *Argument) {
							G := b.FixAs[Fun2[Fun[Nat, Nat], Nat, Real]]("G")
							image := b.Have(
								"the pairs are the image of the listing",
								"«pairs» = image(π, {i:num | i < card(«pairs»)})",
								BySets(listed[0], listed[1]))
							value := b.TermAs[Fun[Prod[Fun[Nat, Nat], Nat], Real]]("λz:prod(num → num, num). G(fst(z), snd(z))")
							listedSum := b.Have(
								"the sum over the pairs is the sum along the listing",
								"Σ_{z∈«pairs»} G(fst(z), snd(z)) = Σ_{j<card(«pairs»)} G(fst(π(j)), snd(π(j)))",
								By(
									image,
									listed[2],
									real_sum.Image.At(
										b.TermAs[Set[Nat]]("{i:num | i < card(«pairs»)}"),
										b.TermAs[Fun[Nat, Prod[Fun[Nat, Nat], Nat]]]("π"),
										value),
									functions.ComposeApply))
							b.Show(
								"the double sum is the sum over the pairs",
								By(finite, num_segment.FiniteBelowStrict, listedSum, real_sum.Fubini.At(Y, rows, G)))
						}))))
		})

	// Past a width W, with M = 60000K + 4: the map compiles to a web, the web uncrosses into at most
	// 2^w straight webs, each leaf glues to narrow pieces, and the windows make the listed pieces
	// exact. The digits of the two end corrections reach P + G + 2 = 15·s·1000w + 2w + 2 places past
	// the window [−Lw, Hw), at most 60000K·w + 4w = Mw for s ≤ 4K and w ≥ 1.
	perWidth := ctx.Lemma(Statement{
		Binders: "∀K:num.",
		Hypotheses: []string{
			"disk_crossing_rule",
			"0 < K",
		},
		Conclusion: "∀L H:num. " +
			"    2 * (60000 * K + 4) < L ∧ 2 * (60000 * K + 4) < H ⇒ «windowed expansion»(60000 * K + 4, L, H)",
	},
		func(a *Argument, K *Expr[Nat], rule, positive Fact) {
			L := a.FixAs[Nat]("L")
			H := a.FixAs[Nat]("H")
			sides := a.Conjuncts(
				a.Assume(),
				"2M < L",
				"2M < H")
			N := a.TermAs[Nat]("4 * K")
			_, _, uncross := a.Unpack2As[Nat, Nat](
				GroupPremises(
					rule, disk_crossing.PolygonUncrossing.At(N, a.TermAs[Nat]("8"), a.TermAs[Nat]("L + H"))),
				"M₀",
				"E")
			_, leafRoom := a.UnpackAs[Nat](
				nat_div_mod.PowTwoOvertakesPolynomial.At(
					a.TermAs[Nat]("2 * (4 * K) * (E + 32)"), a.TermAs[Nat]("4 * (4 * K)")),
				"U₁")
			// 240020K is 4·60000K and some slack: four times the P + G + 3 digits is
			// 60000·s·w + 8w + 12 ≤ 240020K·w + 1 for s ≤ 4K, K ≥ 1 and w ≥ 1.
			_, digitRoom := a.UnpackAs[Nat](
				nat_div_mod.PowTwoOvertakesPolynomial.At(a.TermAs[Nat]("240020 * K"), a.TermAs[Nat]("1")),
				"U₀")
			a.Take(a.TermAs[Nat]("M₀ + U₀ + U₁ + (4 * K) ^ 2 + 1"))
			V := a.FixAs[Set[Nat]]("V")
			σ := a.FixAs[Fun[Prod[Nat, Nat], Prod[Nat, Nat]]]("σ")
			s := a.FixAs[Nat]("s")
			walk := a.FixAs[Fun[Nat, Prod[Nat, Nat]]]("b")
			w := a.FixAs[Nat]("w")
			f := a.FixAs[Fun2[Nat, Fun[Nat, Nat], Int]]("f")
			given := a.Conjuncts(
				a.Assume(),
				"w is past W",
				"σ is a port map on V",
				"V has at most K vertices",
				"s is positive",
				"b is injective on its s positions",
				"b runs through open darts",
				"the tables are bounded by 2^w")
			large, portMap, small, positiveS, injective, open, tables :=
				given[0], given[1], given[2], given[3], given[4], given[5], given[6]
			fewPorts := a.Have(
				"a boundary of s open darts has s ≤ 4K",
				"s ≤ 4 * K",
				ByArith(portMap, injective, open, small, port_map.PortBoundaryCount.At(V, σ, s, walk)))
			_, _, web := a.Obtain2As[Fun[Prod[Nat, Nat], Nat], Fun3[Nat, Nat, Fun[Nat, Nat], Real]](
				"the map compiles to a web of cost 8 on 4K sites",
				"∃u:(prod(num, num) → num). ∃g:(num → num → (num → num) → real). "+
					"    polygon_web(4 * K, s, w, u, g, 8) ∧ "+
					"    (∀x:(num → num). "+
					"        (∀i:num. i < s ⇒ x(i) < 2 ^ w) ⇒ "+
					"        polygon_value(4 * K, s, w, u, g, x) = "+
					"        real_of_int(disk_boundary_value(V, σ, s, b, w, f, x)))",
				By(
					portMap,
					small,
					positiveS,
					injective,
					open,
					tables,
					polygon_web.PortMapPolygonWeb.At(K, V, σ, s, walk, w, f)))
			webParts := a.Conjuncts(
				web,
				"u and g form a web of cost 8",
				"its value is the boundary value")
			thresholds := a.Have(
				"w is past each threshold, and k = ⌊w/((4K)² + 1)⌋ is positive",
				"M₀ ≤ w ∧ U₀ ≤ w ∧ U₁ ≤ w ∧ 1 ≤ w ∧ 0 < div(w, (4 * K) ^ 2 + 1)",
				ByArith(
					large,
					nat_div_mod.LessEqRightDivEq.At(a.TermAs[Nat]("(4 * K) ^ 2 + 1"), w, a.TermAs[Nat]("1"))))
			_, _, _, leaves := a.Obtain3As[Set[Fun[Nat, Nat]], Fun2[Fun[Nat, Nat], Prod[Nat, Nat], Nat], Fun[Fun[Nat, Nat], Fun3[Nat, Nat, Fun[Nat, Nat], Real]]](
				"it uncrosses into at most 2^w straight webs of cost E, near it to 2^-((L + H)w)",
				"∃Y:set(num → num). "+
					"∃v:((num → num) → prod(num, num) → num). "+
					"∃h:((num → num) → num → num → (num → num) → real). "+
					"    finite(Y) ∧ "+
					"    card(Y) ≤ 2 ^ w ∧ "+
					"    (∀y:(num → num). "+
					"        y ∈ Y ⇒ "+
					"        polygon_web(4 * K, s, w, v(y), h(y), E) ∧ "+
					"        polygon_straight(4 * K, div(w, (4 * K) ^ 2 + 1), v(y))) ∧ "+
					"    (∀x:(num → num). "+
					"        (∀i:num. i < s ⇒ x(i) < 2 ^ w) ⇒ "+
					"        real_near((L + H) * w, "+
					"            &1 / &2 ^ ((L + H) * w), "+
					"            polygon_value(4 * K, s, w, u, g, x), "+
					"            Σ_{y∈Y} polygon_value(4 * K, s, w, v(y), h(y), x)))",
				By(
					thresholds,
					webParts[0],
					uncross.At(
						w, s, a.TermAs[Fun[Prod[Nat, Nat], Nat]]("u"), a.TermAs[Fun3[Nat, Nat, Fun[Nat, Nat], Real]]("g"))))
			leafParts := a.Conjuncts(
				leaves,
				"finitely many leaves",
				"at most 2^w of them",
				"each a straight web of cost E",
				"near the web in sum")
			perLeaf := a.Have(
				"each leaf glues to an exact sum of narrow pieces",
				Statement{
					Binders:    "∀y:(num → num).",
					Hypotheses: []string{"y ∈ Y"},
					Conclusion: "∃c:num. ∃F:(num → (num → num) → int). ∃e:(num → int). " +
						"    c ≤ (2 * (4 * K) * (E + 32) * w + 1) ^ (4 * (4 * K)) ∧ " +
						"    (∀i:num. i < c ⇒ disk_bounded_piece(s, w, 1000 * w, F(i))) ∧ " +
						"    (∀x:(num → num). " +
						"        (∀i:num. i < s ⇒ x(i) < 2 ^ w) ⇒ " +
						"        polygon_value(4 * K, s, w, v(y), h(y), x) = " +
						"        Σ_{i<c} real_zpow(&2, e(i)) * real_of_int(F(i, x)))",
				},
				Derive(func(d *Argument) {
					y := d.FixAs[Fun[Nat, Nat]]("y")
					inY := d.Assume()
					d.Show(
						"by disk gluing at the leaf",
						By(
							inY,
							thresholds,
							leafParts[2].At(y),
							DiskGluing.At(
								N,
								s,
								w,
								d.TermAs[Fun[Prod[Nat, Nat], Nat]]("v(y)"),
								d.TermAs[Fun3[Nat, Nat, Fun[Nat, Nat], Real]]("h(y)"),
								d.TermAs[Nat]("div(w, (4 * K) ^ 2 + 1)"),
								d.TermAs[Nat]("E"))))
				}))
			_, _, _, glued := a.Obtain3As[Fun[Fun[Nat, Nat], Nat], Fun3[Fun[Nat, Nat], Nat, Fun[Nat, Nat], Int], Fun2[Fun[Nat, Nat], Nat, Int]](
				"so the gluings can be chosen at every leaf at once",
				"∃c:((num → num) → num). "+
					"∃F:((num → num) → num → (num → num) → int). "+
					"∃e:((num → num) → num → int). "+
					"∀y:(num → num). "+
					"    y ∈ Y ⇒ "+
					"    c(y) ≤ (2 * (4 * K) * (E + 32) * w + 1) ^ (4 * (4 * K)) ∧ "+
					"    (∀i:num. i < c(y) ⇒ disk_bounded_piece(s, w, 1000 * w, F(y, i))) ∧ "+
					"    (∀x:(num → num). "+
					"        (∀i:num. i < s ⇒ x(i) < 2 ^ w) ⇒ "+
					"        polygon_value(4 * K, s, w, v(y), h(y), x) = "+
					"        Σ_{i<c(y)} real_zpow(&2, e(y, i)) * real_of_int(F(y, i, x)))",
				By(perLeaf))
			_, _, _, flat := a.Obtain3As[Nat, Fun[Nat, Fun[Nat, Nat]], Fun[Nat, Nat]](
				"the pieces of all leaves are listed as one sequence",
				"∃n:num. ∃p:(num → num → num). ∃q:(num → num). "+
					"    n ≤ card(Y) * (2 * (4 * K) * (E + 32) * w + 1) ^ (4 * (4 * K)) ∧ "+
					"    (∀j:num. j < n ⇒ p(j) ∈ Y ∧ q(j) < c(p(j))) ∧ "+
					"    (∀G:((num → num) → num → real). Σ_{y∈Y} Σ_{i<c(y)} G(y, i) = Σ_{j<n} G(p(j), q(j)))",
				By(
					leafParts[0],
					glued,
					At(
						flatten,
						a.TermAs[Set[Fun[Nat, Nat]]]("Y"),
						a.TermAs[Fun[Fun[Nat, Nat], Nat]]("c"),
						a.TermAs[Nat]("(2 * (4 * K) * (E + 32) * w + 1) ^ (4 * (4 * K))"))))
			flatParts := a.Conjuncts(
				flat,
				"n ≤ card(Y)·(2N(E + 32)w + 1)^(4N)",
				"the listing runs through the pieces",
				"and through their sum")
			// DiskPieceWindows is read at P = 15·s·1000w, a narrow piece being at most 2^P in size
			// (DiskBoundedPieceBound at h = 1000w), and at G = 2w, the pieces being at most 2^G.
			sizes := a.Have(
				"the arithmetic of the windows: s·w ≤ h, M ≤ L, P + "+
					"2w + 2 ≤ Mw, and the web is at most 2^(Hw + P + 2w)",
				"s * w ≤ 1000 * (K + 1) * w ∧ "+
					"1000 * w ≤ 1000 * (K + 1) * w ∧ "+
					"60000 * K + 4 ≤ L ∧ "+
					"15 * s * (1000 * w) + 2 * w + 2 ≤ (60000 * K + 4) * w ∧ "+
					"(8 + 32) * (4 * K) * w ≤ H * w + 15 * s * (1000 * w) + 2 * w",
				ByArith(fewPorts, thresholds, sides[0], sides[1]))
			doubleWidth := a.Have(
				"2w is w + w",
				"2 * w = w + w",
				ByArith())
			square := a.Have(
				"so 2^(2w) is 2^w·2^w",
				"2 ^ (2 * w) = 2 ^ w * 2 ^ w",
				doubleWidth.Rw(),
				By(nat_arith.PowAdd.At(a.TermAs[Nat]("2"), w, w)))
			leafCount := a.Have(
				"twice the pieces are at most 2^w·2^w, as 2(2N(E + 32)w + 1)^(4N) ≤ 2^w",
				"2 * n ≤ 2 ^ w * 2 ^ w",
				ByArith(flatParts[0], leafParts[1], thresholds, leafRoom.At(w)))
			digitCount := a.Have(
				"four times the digits, at most 240020K·w + 1, are at most 2^w",
				"4 * (15 * s * (1000 * w) + 2 * w + 3) ≤ 2 ^ w",
				ByArith(
					fewPorts,
					thresholds,
					positive,
					digitRoom.At(w),
					nat_arith.PowOne.At(a.TermAs[Nat]("240020 * K * w + 1"))))
			count := a.Have(
				"so all the pieces fit below 2^(2w)",
				"n + 2 * (15 * s * (1000 * w) + 2 * w + 3) ≤ 2 ^ (2 * w) ∧ n ≤ 2 ^ (2 * w)",
				ByArith(leafCount, digitCount, square))
			narrowPieces := a.Have(
				"the listed pieces are narrow",
				"∀j:num. j < n ⇒ disk_bounded_piece(s, w, 1000 * w, F(p(j), q(j)))",
				Derive(func(d *Argument) {
					j := d.FixAs[Nat]("j")
					index := d.Assume()
					d.Show(
						"each is a piece of its leaf",
						By(index, flatParts[1].At(j), glued.At(d.TermAs[Fun[Nat, Nat]]("p(j)"))))
				}))
			pieceSizes := a.Have(
				"and at most 2^(15·s·1000w) in size",
				"∀j:num. ∀x:(num → num). j < n ⇒ |real_of_int(F(p(j), q(j), x))| ≤ &2 ^ (15 * s * (1000 * w))",
				Derive(func(d *Argument) {
					j := d.FixAs[Nat]("j")
					x := d.FixAs[Fun[Nat, Nat]]("x")
					index := d.Assume()
					d.Show(
						"by the bound on pieces",
						ByArith(
							index,
							narrowPieces.At(j),
							disk_value.DiskBoundedPieceBound.At(
								s,
								w,
								d.TermAs[Nat]("1000 * w"),
								d.TermAs[Fun[Fun[Nat, Nat], Int]]("F(p(j), q(j))"),
								x),
							real_int.AbsBridge,
							real_int.LessEqBridge,
							real_int.OfNumBridge,
							real_pow.OfNumPow))
				}))
			near := a.Have(
				"on a word below 2^w the boundary value is bounded and near the listed sum",
				Statement{
					Binders: "∀x:(num → num).",
					Hypotheses: []string{
						"∀i:num. i < s ⇒ x(i) < 2 ^ w",
					},
					Conclusion: "|real_of_int(disk_boundary_value(V, σ, s, b, w, f, x))| ≤ " +
						"&2 ^ (H * w + 15 * s * (1000 * w) + 2 * w) ∧ " +
						"real_near((L + H) * w, " +
						"    &1 / &2 ^ ((L + H) * w), " +
						"    real_of_int(disk_boundary_value(V, σ, s, b, w, f, x)), " +
						"    Σ_{j<n} real_zpow(&2, e(p(j), q(j))) * real_of_int(F(p(j), q(j), x)))",
				},
				Derive(func(d *Argument) {
					x := d.FixAs[Fun[Nat, Nat]]("x")
					word := d.Assume()
					leafSum := d.Have(
						"the leaves' values are the listed pieces",
						"Σ_{y∈Y} polygon_value(4 * K, s, w, v(y), h(y), x) = "+
							"Σ_{j<n} real_zpow(&2, e(p(j), q(j))) * real_of_int(F(p(j), q(j), x))",
						By(
							word,
							glued,
							flatParts[2].At(d.TermAs[Fun2[Fun[Nat, Nat], Nat, Real]](
								"λy:(num → num). λi:num. real_zpow(&2, e(y, i)) * real_of_int(F(y, i, x))")),
							real_sum.Congruence.At(
								d.TermAs[Set[Fun[Nat, Nat]]]("Y"),
								d.TermAs[Fun[Fun[Nat, Nat], Real]]("λy:(num → num). polygon_value(4 * K, s, w, v(y), h(y), x)"),
								d.TermAs[Fun[Fun[Nat, Nat], Real]](
									"λy:(num → num). Σ_{i<c(y)} real_zpow(&2, e(y, i)) * real_of_int(F(y, i, x))"))))
					d.Show(
						"the web's value is the boundary value, at most 2^((8 + 32)·4K·w), and the uncrossing is near",
						ByArith(
							word,
							webParts[1].At(x),
							webParts[0],
							leafParts[3].At(x),
							leafSum,
							sizes,
							polygon_web.PolygonValueDyadic.At(
								N,
								s,
								w,
								d.TermAs[Fun[Prod[Nat, Nat], Nat]]("u"),
								d.TermAs[Fun3[Nat, Nat, Fun[Nat, Nat], Real]]("g"),
								d.TermAs[Nat]("8"),
								x),
							real_pow.PowMonoExp.At(
								d.TermAs[Real]("&2"),
								d.TermAs[Nat]("(8 + 32) * (4 * K) * w"),
								d.TermAs[Nat]("H * w + 15 * s * (1000 * w) + 2 * w"))))
				}))
			local := a.Have(
				"the boundary value reads only the first s letters",
				Statement{
					Binders: "∀x y:(num → num).",
					Hypotheses: []string{
						"∀i:num. i < s ⇒ x(i) = y(i)",
					},
					Conclusion: "disk_boundary_value(V, σ, s, b, w, f, x) = disk_boundary_value(V, σ, s, b, w, f, y)",
				},
				Derive(func(d *Argument) {
					x := d.FixAs[Fun[Nat, Nat]]("x")
					y := d.FixAs[Fun[Nat, Nat]]("y")
					agree := d.Assume()
					d.Show(
						"its open labels are read off those letters",
						By(agree, disk_value.DiskBoundaryValueCongruence.At(V, σ, s, w, walk, f, f, x, y)))
				}))
			_, _, windows := a.Obtain2As[Fun2[Nat, Fun[Nat, Nat], Int], Fun[Nat, Int]](
				"the windows make the listed sum exact",
				"∃F₁:(num → (num → num) → int). ∃e₁:(num → int). "+
					"    (∀j:num. "+
					"        j < n + 2 * (15 * s * (1000 * w) + 2 * w + 3) ⇒ "+
					"        -(L * w) ≤ e₁(j) ∧ "+
					"        e₁(j) ≤ (H + (60000 * K + 4)) * w ∧ "+
					"        disk_bounded_piece(s, w, 1000 * (K + 1) * w, F₁(j)) ∧ "+
					"        (-((L - (60000 * K + 4)) * w) < e₁(j) ∧ e₁(j) < H * w ⇒ "+
					"            disk_bounded_piece(s, w, 1000 * w, F₁(j)))) ∧ "+
					"    (∀x:(num → num). "+
					"        (∀i:num. i < s ⇒ x(i) < 2 ^ w) ⇒ "+
					"        real_of_int(disk_boundary_value(V, σ, s, b, w, f, x)) = "+
					"        Σ_{j<n + 2 * (15 * s * (1000 * w) + 2 * w + 3)} real_zpow(&2, e₁(j)) * "+
					"        real_of_int(F₁(j, x)))",
				ByArith(
					positiveS,
					sizes,
					count,
					narrowPieces,
					pieceSizes,
					local,
					near,
					DiskPieceWindows.At(
						s,
						w,
						a.TermAs[Nat]("1000 * (K + 1) * w"),
						a.TermAs[Nat]("1000 * w"),
						L,
						H,
						a.TermAs[Nat]("60000 * K + 4"),
						a.TermAs[Nat]("n"),
						a.TermAs[Nat]("15 * s * (1000 * w)"),
						a.TermAs[Nat]("2 * w"),
						a.TermAs[Fun[Nat, Int]]("λj:num. e(p(j), q(j))"),
						a.TermAs[Fun2[Nat, Fun[Nat, Nat], Int]]("λj:num. F(p(j), q(j))"),
						a.TermAs[Fun[Fun[Nat, Nat], Int]]("λx:(num → num). disk_boundary_value(V, σ, s, b, w, f, x)"))))
			a.Take(a.TermAs[Nat]("n + 2 * (15 * s * (1000 * w) + 2 * w + 3)"))
			a.Take(a.TermAs[Fun2[Nat, Fun[Nat, Nat], Int]]("F₁"))
			a.Take(a.TermAs[Fun[Nat, Int]]("e₁"))
			a.Show(
				"the window pieces, at most 2^(2w) of them",
				By(windows, count))
		})

	return ctx.Theorem(headline, func(a *Argument, K *Expr[Nat], rule, positive Fact) {
		a.Take(a.TermAs[Nat]("60000 * K + 4"))
		a.Show(
			"M = 60000K + 4 leaves room for the digits of the two end corrections",
			SplitConj(
				Case(
					"M is positive",
					ByArith()),
				Case(
					"and past a width W every port map on at most K vertices has the expansion",
					By(rule, positive, At(perWidth, K)))))
	})
}

// PatchAlternatives — under the crossing rule a part whose tables are bounded by 2^w and vanish at
// labels from 2^w on expands, past a width W, into at most 2^(2w) alternative windows: disks on at
// most 3s vertices with the part's s stubs, tables within 2^(1000(K + 1)w), within 2^(1000w) when
// the exponent lies in the calm window (−(L − M)w, Hw), and exponents in [−Lw, (H + M)w], so that
// at every word of stub labels the part's boundary value over the wide alphabet is the sum of the
// alternatives' boundary values, each scaled by 2 to its exponent. PatchWindows expands the part
// below 2^w into pieces at the widths 1000w and 1000(K + 1)w; each piece is the boundary value of
// a disk on at most 3s vertices at its width, whose tables are cut at that width and, at the
// stubs, at 2^w. A table so cut lies within every width from its own up. Below 2^w the cut
// changes nothing (BoundaryValueStubMask, PortContractWiden); from 2^w on a stub reads a label
// that both the part and every cut window refuse there (BoundaryValueDeadStub), and both sides
// are 0.
var PatchAlternatives = patchAlternativesThm{family.Add(registry.ProofEntry{
	Name: "PatchAlternatives",
	Key:  "prop_78798dda8c49815e",
	Build: family.Sections(Statement{
		Binders: "∀K:num.",
		Hypotheses: []string{
			"disk_crossing_rule",
			"0 < K",
		},
		Conclusion: "∃M:num. " +
			"    0 < M ∧ " +
			"    (∀L H:num. " +
			"        2 * M < L ∧ 2 * M < H ⇒ " +
			"        ∃W:num. " +
			"        ∀w:num. " +
			"        ∀U:set(num). " +
			"        ∀τ:(prod(num, num) → prod(num, num)). " +
			"        ∀s:num. " +
			"        ∀b:(num → prod(num, num)). " +
			"        ∀f:(num → (num → num) → int). " +
			"            W ≤ w ∧ " +
			"            port_window(U, τ, s, b) ∧ " +
			"            card(U) ≤ K ∧ " +
			"            0 < s ∧ " +
			"            disk_tables_within(U, w, f) ⇒ " +
			"            ∃m:num. " +
			"            ∃V:(num → set(num)). " +
			"            ∃σ:(num → prod(num, num) → prod(num, num)). " +
			"            ∃c:(num → num → prod(num, num)). " +
			"            ∃g:(num → num → (num → num) → int). " +
			"            ∃e:(num → int). " +
			"                m ≤ 2 ^ (2 * w) ∧ " +
			"                (∀i:num. " +
			"                    i < m ⇒ " +
			"                    port_window(V(i), σ(i), s, c(i)) ∧ " +
			"                    card(V(i)) ≤ 3 * s ∧ " +
			"                    port_disk(V(i), σ(i), s, c(i)) ∧ " +
			"                    -int_of_num(L * w) ≤ e(i) ∧ " +
			"                    e(i) ≤ int_of_num((H + M) * w) ∧ " +
			"                    disk_tables_within(V(i), 1000 * (K + 1) * w, g(i)) ∧ " +
			"                    (-int_of_num((L - M) * w) < e(i) ∧ e(i) < int_of_num(H * w) ⇒ " +
			"                        disk_tables_within(V(i), 1000 * w, g(i)))) ∧ " +
			"                (∀y:(num → num). " +
			"                    real_of_int(disk_boundary_value(U, τ, s, b, 1000 * (K + 1) * w, f, y)) = " +
			"                    Σ_{i<m} real_zpow(&2, e(i)) * " +
			"                    real_of_int( " +
			"                        disk_boundary_value(V(i), σ(i), s, c(i), 1000 * (K + 1) * w, g(i), y))))",
	}, func(ctx *Script, headline string) *GoalStackNode {
		// A table cut at 2^n, and at 2^w on the ports of S, from a table bounded by 2^n on V lies
		// within every width from n up: the cut keeps the bound and refuses every label from 2^n on.
		cutWithin := ctx.Lemma(Statement{
			Binders: "∀V:set(num). ∀S:set(prod(num, num)). ∀t T:(num → (num → num) → int). ∀n w h:num.",
			Hypotheses: []string{
				"∀v:num. ∀x:(num → num). v ∈ V ⇒ |t(v, x)| ≤ 2 ^ n",
				"∀v:num. ∀y:(num → num). " +
					"    T(v, y) = " +
					"    COND((∀p:num. p < 4 ⇒ y(p) < 2 ^ n) ∧ (∀p:num. p < 4 ∧ (v, p) ∈ S ⇒ y(p) < 2 ^ w), " +
					"        t(v, y), " +
					"        0)",
				"n ≤ h",
			},
			Conclusion: "disk_tables_within(V, h, T)",
		}, func(
			a *Argument,
			V *Expr[Set[Nat]],
			S *Expr[Set[Prod[Nat, Nat]]],
			t, T *Arrow2[Nat, Fun[Nat, Nat], Int],
			n, w, h *Expr[Nat],
			bounded, cut, wider Fact,
		) {
			powers := a.Have(
				"2^n is at most 2^h",
				"2 ^ n ≤ 2 ^ h",
				By(wider, nat_order.PowTwoMonotone.At(n, h)))
			a.Show(
				"the cut keeps a table bounded by 2^n and drops every label from 2^h on",
				Unfold(disk_value.DiskTablesWithinDef),
				SplitConj(
					Case(
						"the cut table is bounded by 2^h",
						Derive(func(b *Argument) {
							v := b.FixAs[Nat]("v")
							y := b.FixAs[Fun[Nat, Nat]]("y")
							vertex := b.Assume()
							piece := b.Have(
								"the table at v is bounded by 2^n",
								"|t(v, y)| ≤ 2 ^ n",
								By(bounded.At(v, y), vertex))
							b.Show(
								"so is its cut",
								ByArith(powers, cut.At(v, y), piece))
						})),
					Case(
						"and drops every label from 2^h on",
						Derive(func(b *Argument) {
							v := b.FixAs[Nat]("v")
							y := b.FixAs[Fun[Nat, Nat]]("y")
							b.FixAs[Nat]("p")
							label := b.Assume()
							over := b.Have(
								"the label at p is past 2^n",
								"p < 4 ∧ ¬(y(p) < 2 ^ n)",
								ByArith(powers, label))
							b.Show(
								"so the cut drops it",
								By(cut.At(v, y), over))
						}))))
		})
		return ctx.Theorem(headline, func(a *Argument, K *Expr[Nat], rule, positive Fact) {
			M, windowed := a.UnpackAs[Nat](GroupPremises(rule, positive, PatchWindows.At(K)), "M")
			window := a.Conjuncts(
				windowed,
				"M is positive",
				"every pair of windows wider than 2M has a width past which each patch expands")
			marginPositive, windowsExpand := window[0], window[1]
			a.Take(M)
			a.Show(
				"the M of the patch expansion serves every part",
				SplitConj(
					Case(
						"M is positive",
						By(marginPositive)),
					Case(
						"past the width of a pair of wide windows each part expands into cut windows",
						Derive(func(b *Argument) {
							L := b.FixAs[Nat]("L")
							H := b.FixAs[Nat]("H")
							wide := b.Assume()
							W, expand := b.UnpackAs[Nat](GroupPremises(wide, windowsExpand.At(L, H)), "W")
							b.Take(W)
							w := b.FixAs[Nat]("w")
							U := b.FixAs[Set[Nat]]("U")
							τ := b.FixAs[Fun[Prod[Nat, Nat], Prod[Nat, Nat]]]("τ")
							s := b.FixAs[Nat]("s")
							stubs := b.FixAs[Fun[Nat, Prod[Nat, Nat]]]("b")
							f := b.FixAs[Fun2[Nat, Fun[Nat, Nat], Int]]("f")
							part := b.Conjuncts(
								b.Assume(),
								"w is past W",
								"τ is a window on U",
								"of at most K vertices",
								"the part has a stub",
								"and its tables lie within 2^w")
							past, window, small, stubbed, within := part[0], part[1], part[2], part[3], part[4]
							windowParts := b.Conjuncts(
								b.Unfolded(window, port_map.PortWindowDef),
								"τ is a port map on U",
								"its stubs are listed once each",
								"at open darts")
							mapped, listed, opened := windowParts[0], windowParts[1], windowParts[2]
							tables := b.Conjuncts(
								b.Unfolded(within, disk_value.DiskTablesWithinDef),
								"its tables are bounded by 2^w",
								"and vanish at labels from 2^w on")
							bounded, vanishing := tables[0], tables[1]
							inReals := b.Have(
								"the tables are bounded by 2^w in the reals",
								"∀v:num. ∀y:(num → num). v ∈ U ⇒ |real_of_int(f(v, y))| ≤ &2 ^ w",
								Derive(func(c *Argument) {
									v := c.FixAs[Nat]("v")
									y := c.FixAs[Fun[Nat, Nat]]("y")
									vertex := c.Assume()
									c.Show(
										"read the integer bound in the reals",
										ByArith(
											bounded.At(v, y),
											vertex,
											At(real_int.AbsBridge, c.TermAs[Int]("f(v, y)")),
											At(real_int.LessEqBridge, c.TermAs[Int]("|f(v, y)|"), c.TermAs[Int]("2 ^ w")),
											At(real_int.OfNumBridge, c.TermAs[Nat]("2 ^ w"))))
								}))
							m, _, e, expansion := b.Unpack3As[Nat, Fun2[Nat, Fun[Nat, Nat], Int], Fun[Nat, Int]](
								GroupPremises(
									past,
									mapped,
									small,
									stubbed,
									listed,
									opened,
									inReals,
									expand.At(U, τ, s, stubs, w, f)),
								"m",
								"F",
								"e")
							patch := b.Conjuncts(
								expansion,
								"there are at most 2^(2w) pieces",
								"each a piece within its window",
								"and they expand the boundary value below 2^w")
							count, windows, expands := patch[0], patch[1], patch[2]
							_, widthDef := b.LetAs[Fun[Nat, Nat]](
								"width",
								"λi:num. "+
									"    COND(-int_of_num((L - M) * w) < e(i) ∧ e(i) < int_of_num(H * w), "+
									"        1000 * w, "+
									"        1000 * (K + 1) * w)")
							atWidth := b.Have(
								"each piece is a piece at its width, narrow in the calm window and wide elsewhere",
								Statement{
									Binders:    "∀i:num.",
									Hypotheses: []string{"i < m"},
									Conclusion: "disk_bounded_piece(s, w, width(i), F(i)) ∧ " +
										"width(i) ≤ 1000 * (K + 1) * w ∧ " +
										"(-int_of_num((L - M) * w) < e(i) ∧ e(i) < int_of_num(H * w) ⇒ width(i) = 1000 * w)",
								},
								Derive(func(c *Argument) {
									i := c.FixAs[Nat]("i")
									index := c.Assume()
									c.Cases(c.TermAs[Bool]("-int_of_num((L - M) * w) < e(i) ∧ e(i) < int_of_num(H * w)"))
									c.When(
										"in the calm window the width is the narrow one",
										func(d *Argument, calm Fact) {
											narrow := d.Have(
												"the width is 1000w, below the wide one",
												"width(i) = 1000 * w ∧ 1000 * w ≤ 1000 * (K + 1) * w",
												ByArith(widthDef, calm))
											d.Show(
												"so the narrow piece serves",
												By(windows.At(i), index, narrow, calm))
										})
									c.Otherwise(
										"outside it the width is the wide one",
										func(d *Argument, outside Fact) {
											wideWidth := d.Have(
												"the width is 1000(K + 1)w",
												"width(i) = 1000 * (K + 1) * w",
												By(outside, widthDef))
											d.Show(
												"so the wide piece serves",
												By(outside, windows.At(i), index, wideWidth, nat_order.LessEqRefl))
										})
								}))
							disks := b.Have(
								"each piece is the boundary value of a disk at its width",
								Statement{
									Binders:    "∀i:num.",
									Hypotheses: []string{"i < m"},
									Conclusion: "∃V:set(num). " +
										"∃σ:(prod(num, num) → prod(num, num)). " +
										"∃c:(num → prod(num, num)). " +
										"∃t:(num → (num → num) → int). " +
										"    port_map_on(V, σ) ∧ " +
										"    card(V) ≤ 3 * s ∧ " +
										"    injective_on({k:num | k < s}, c) ∧ " +
										"    port_boundary(s, c) ⊆ port_open(V, σ) ∧ " +
										"    port_disk(V, σ, s, c) ∧ " +
										"    (∀v:num. ∀x:(num → num). v ∈ V ⇒ |t(v, x)| ≤ 2 ^ width(i)) ∧ " +
										"    (∀x:(num → num). " +
										"        F(i, x) = " +
										"        COND(∀k:num. k < s ⇒ x(k) < 2 ^ w, disk_boundary_value(V, σ, s, c, width(i), t, x), 0))",
								},
								Derive(func(c *Argument) {
									i := c.FixAs[Nat]("i")
									index := c.Assume()
									c.Show(
										"unfold the piece at its width",
										By(
											atWidth.At(i),
											index,
											At(
												disk_value.DiskBoundedPieceDef,
												s,
												w,
												c.TermAs[Nat]("width(i)"),
												c.TermAs[Fun[Fun[Nat, Nat], Int]]("F(i)"))))
								}))
							V, σ, newStubs, _, chosen := b.Obtain4As[
								Fun[Nat, Set[Nat]],
								Fun2[Nat, Prod[Nat, Nat], Prod[Nat, Nat]],
								Fun2[Nat, Nat, Prod[Nat, Nat]],
								Fun3[Nat, Nat, Fun[Nat, Nat], Int]](
								"choose such a disk for every piece",
								"∃V:(num → set(num)). "+
									"∃σ:(num → prod(num, num) → prod(num, num)). "+
									"∃c:(num → num → prod(num, num)). "+
									"∃t:(num → num → (num → num) → int). "+
									"∀i:num. "+
									"    i < m ⇒ "+
									"    port_map_on(V(i), σ(i)) ∧ "+
									"    card(V(i)) ≤ 3 * s ∧ "+
									"    injective_on({k:num | k < s}, c(i)) ∧ "+
									"    port_boundary(s, c(i)) ⊆ port_open(V(i), σ(i)) ∧ "+
									"    port_disk(V(i), σ(i), s, c(i)) ∧ "+
									"    (∀v:num. ∀x:(num → num). v ∈ V(i) ⇒ |t(i, v, x)| ≤ 2 ^ width(i)) ∧ "+
									"    (∀x:(num → num). "+
									"        F(i, x) = "+
									"        COND(∀k:num. k < s ⇒ x(k) < 2 ^ w, "+
									"            disk_boundary_value(V(i), σ(i), s, c(i), width(i), t(i), x), "+
									"            0))",
								By(disks))
							table, tableDef := b.LetAs[Fun3[Nat, Nat, Fun[Nat, Nat], Int]](
								"table",
								"λi:num. λv:num. λy:(num → num). "+
									"    COND((∀p:num. p < 4 ⇒ y(p) < 2 ^ width(i)) ∧ "+
									"        (∀p:num. p < 4 ∧ (v, p) ∈ port_boundary(s, c(i)) ⇒ y(p) < 2 ^ w), "+
									"        t(i, v, y), "+
									"        0)")
							type cutDisk struct{ mapped, small, listed, opened, isDisk, bounded, value Fact }
							diskOf := func(c *Argument, i *Expr[Nat], index Fact) cutDisk {
								is := c.Conjuncts(
									GroupPremises(index, chosen.At(i)),
									"the disk is a port map",
									"on at most 3s vertices",
									"its stubs are listed once each",
									"at open darts",
									"it is a disk",
									"its tables are bounded by 2 to its width",
									"and the piece is its boundary value below 2^w")
								return cutDisk{
									mapped: is[0], small: is[1], listed: is[2], opened: is[3],
									isDisk: is[4], bounded: is[5], value: is[6],
								}
							}
							finiteU := b.Have(
								"the part has finitely many vertices",
								"finite(U)",
								By(mapped, port_map.PortMapFinite.At(U, τ)))
							b.Take(m)
							b.Take(V)
							b.Take(σ)
							b.Take(newStubs)
							b.Take(table)
							b.Take(e)
							b.Show(
								"the cut disks of the pieces are the alternatives",
								SplitConj(
									Case(
										"at most 2^(2w) of them, each a disk window within its width",
										SplitConj(
											Case(
												"at most 2^(2w) of them",
												By(count)),
											Case(
												"each a disk window within its width, its exponent in the window",
												Derive(func(c *Argument) {
													i := c.FixAs[Nat]("i")
													index := c.Assume()
													disk := diskOf(c, i, index)
													widths := c.Conjuncts(
														GroupPremises(index, atWidth.At(i)),
														"the piece at its width",
														"the width at most the wide one",
														"and the narrow one in the calm window")
													widest, calmNarrow := widths[1], widths[2]
													tableAt := c.Have(
														"the cut table at a vertex and a labelling",
														"∀v:num. ∀y:(num → num). "+
															"    table(i, v, y) = "+
															"    COND((∀p:num. p < 4 ⇒ y(p) < 2 ^ width(i)) ∧ "+
															"        (∀p:num. p < 4 ∧ (v, p) ∈ port_boundary(s, c(i)) ⇒ y(p) < 2 ^ w), "+
															"        t(i, v, y), "+
															"        0)",
														By(Normalized, tableDef))
													within := c.Have(
														"the cut table lies within every width from its own up",
														"∀h:num. width(i) ≤ h ⇒ disk_tables_within(V(i), h, table(i))",
														Derive(func(d *Argument) {
															h := d.FixAs[Nat]("h")
															wider := d.Assume()
															d.Show(
																"as the cut of a table bounded by 2 to that width",
																By(
																	disk.bounded,
																	tableAt,
																	wider,
																	At(
																		cutWithin,
																		d.TermAs[Set[Nat]]("V(i)"),
																		d.TermAs[Set[Prod[Nat, Nat]]]("port_boundary(s, c(i))"),
																		d.TermAs[Fun2[Nat, Fun[Nat, Nat], Int]]("t(i)"),
																		d.TermAs[Fun2[Nat, Fun[Nat, Nat], Int]]("table(i)"),
																		d.TermAs[Nat]("width(i)"),
																		w,
																		h)))
														}))
													wideWithin := c.Have(
														"the cut table lies within the wide width",
														"disk_tables_within(V(i), 1000 * (K + 1) * w, table(i))",
														By(within.At(c.TermAs[Nat]("1000 * (K + 1) * w")), widest))
													narrowWithin := c.Have(
														"and within the narrow one in the calm window",
														Statement{
															Hypotheses: []string{
																"-int_of_num((L - M) * w) < e(i)",
																"e(i) < int_of_num(H * w)",
															},
															Conclusion: "disk_tables_within(V(i), 1000 * w, table(i))",
														},
														By(within.At(c.TermAs[Nat]("1000 * w")), calmNarrow, nat_order.LessEqRefl))
													c.Show(
														"so the alternative is the piece's disk with its cut table",
														By(
															disk.mapped,
															disk.small,
															disk.listed,
															disk.opened,
															disk.isDisk,
															GroupPremises(index, windows.At(i)),
															wideWithin,
															narrowWithin,
															port_map.PortWindowDef.At(
																c.TermAs[Set[Nat]]("V(i)"),
																c.TermAs[Fun[Prod[Nat, Nat], Prod[Nat, Nat]]]("σ(i)"),
																s,
																c.TermAs[Fun[Nat, Prod[Nat, Nat]]]("c(i)"))))
												})))),
									Case(
										"and they expand the part's boundary value at every word of stub labels",
										Derive(func(c *Argument) {
											y := c.FixAs[Fun[Nat, Nat]]("y")
											short := c.Have(
												"w is at most the wide width",
												"w ≤ 1000 * (K + 1) * w",
												ByArith())
											old := c.Have(
												"the part's tables vanish from 2^w on, so its wide boundary value is the one at width w",
												"disk_boundary_value(U, τ, s, b, 1000 * (K + 1) * w, f, y) = "+
													"disk_boundary_value(U, τ, s, b, w, f, y)",
												Unfold(disk_value.DiskBoundaryValueDef),
												By(
													finiteU,
													vanishing,
													short,
													At(
														disk_value.PortContractWiden,
														U,
														τ,
														w,
														c.TermAs[Nat]("1000 * (K + 1) * w"),
														f,
														c.TermAs[Fun[Prod[Nat, Nat], Nat]]("λd:prod(num, num). sum({i:num | i < s ∧ b(i) = d}, y)"))))
											c.Cases(c.TermAs[Bool]("∀k:num. k < s ⇒ y(k) < 2 ^ w"))
											c.When(
												"every stub label lies below 2^w",
												func(d *Argument, below Fact) {
													values := d.Have(
														"each piece is the boundary value of its cut disk",
														Statement{
															Binders:    "∀i:num.",
															Hypotheses: []string{"i < m"},
															Conclusion: "F(i, y) = disk_boundary_value(V(i), σ(i), s, c(i), 1000 * (K + 1) * w, table(i), y)",
														},
														Derive(func(g *Argument) {
															i := g.FixAs[Nat]("i")
															index := g.Assume()
															disk := diskOf(g, i, index)
															narrow := g.Have(
																"below 2^w the piece is its disk's boundary value at its width",
																"F(i, y) = disk_boundary_value(V(i), σ(i), s, c(i), width(i), t(i), y)",
																By(disk.value.At(y), below))
															finiteV := g.Have(
																"the disk has finitely many vertices",
																"finite(V(i))",
																By(
																	disk.mapped,
																	port_map.PortMapFinite.At(
																		g.TermAs[Set[Nat]]("V(i)"),
																		g.TermAs[Fun[Prod[Nat, Nat], Prod[Nat, Nat]]]("σ(i)"))))
															g.Show(
																"which the cut table gives at the wide width",
																By(
																	narrow,
																	tableDef,
																	below,
																	finiteV,
																	disk.listed,
																	disk.opened,
																	GroupPremises(index, atWidth.At(i)),
																	At(
																		disk_value.BoundaryValueStubMask,
																		g.TermAs[Set[Nat]]("V(i)"),
																		g.TermAs[Fun[Prod[Nat, Nat], Prod[Nat, Nat]]]("σ(i)"),
																		s,
																		g.TermAs[Fun[Nat, Prod[Nat, Nat]]]("c(i)"),
																		w,
																		g.TermAs[Nat]("width(i)"),
																		g.TermAs[Nat]("1000 * (K + 1) * w"),
																		g.TermAs[Fun2[Nat, Fun[Nat, Nat], Int]]("t(i)"),
																		y)))
														}))
													terms := d.Have(
														"so the terms of the expansion are the scaled boundary values of the cut disks",
														Statement{
															Binders:    "∀i:num.",
															Hypotheses: []string{"i < m"},
															Conclusion: "real_zpow(&2, e(i)) * real_of_int(F(i, y)) = " +
																"real_zpow(&2, e(i)) * " +
																"real_of_int(disk_boundary_value(V(i), σ(i), s, c(i), 1000 * (K + 1) * w, table(i), y))",
														},
														By(values))
													sums := d.Have(
														"and the two sums agree",
														"Σ_{i<m} real_zpow(&2, e(i)) * real_of_int(F(i, y)) = "+
															"Σ_{i<m} real_zpow(&2, e(i)) * "+
															"real_of_int(disk_boundary_value(V(i), σ(i), s, c(i), 1000 * (K + 1) * w, table(i), y))",
														By(terms, real_sum.Congruence))
													d.Show(
														"so the part's boundary value expands into the cut disks",
														By(old, expands.At(y), below, sums))
												})
											c.Otherwise(
												"some stub label reaches 2^w",
												func(d *Argument, reached Fact) {
													k, high := d.ObtainAs[Nat](
														"a stub k carries a label from 2^w on",
														"∃k:num. k < s ∧ 2 ^ w ≤ y(k)",
														By(reached, nat_order.NotLessThan))
													stub := d.Conjuncts(
														high,
														"k is a stub",
														"its label reaches 2^w")
													isStub, reaches := stub[0], stub[1]
													oldZero := d.Have(
														"so the part's boundary value is 0, its tables refusing the stub's label",
														"disk_boundary_value(U, τ, s, b, 1000 * (K + 1) * w, f, y) = 0",
														By(
															finiteU,
															listed,
															opened,
															isStub,
															reaches,
															vanishing,
															At(
																disk_value.BoundaryValueDeadStub,
																U,
																τ,
																s,
																stubs,
																d.TermAs[Nat]("1000 * (K + 1) * w"),
																w,
																f,
																y,
																k)))
													newZero := d.Have(
														"and so is each cut disk's, its cut refusing the label at its own stub k",
														"∀i:num. i < m ⇒ disk_boundary_value(V(i), σ(i), s, c(i), 1000 * (K + 1) * w, table(i), y) = 0",
														Derive(func(g *Argument) {
															i := g.FixAs[Nat]("i")
															index := g.Assume()
															disk := diskOf(g, i, index)
															finiteV := g.Have(
																"the disk has finitely many vertices",
																"finite(V(i))",
																By(
																	disk.mapped,
																	port_map.PortMapFinite.At(
																		g.TermAs[Set[Nat]]("V(i)"),
																		g.TermAs[Fun[Prod[Nat, Nat], Prod[Nat, Nat]]]("σ(i)"))))
															onBoundary := g.Have(
																"its stub c(i, k) lies on its boundary",
																"c(i, k) ∈ port_boundary(s, c(i))",
																BySets(
																	isStub,
																	set_image.FunInImage.At(
																		g.TermAs[Fun[Nat, Prod[Nat, Nat]]]("c(i)"),
																		g.TermAs[Set[Nat]]("{j:num | j < s}"),
																		k),
																	port_map.PortBoundaryDef))
															refusedHere := g.Have(
																"the cut table refuses a label past 2^w at the stub's port",
																Statement{
																	Binders: "∀z:(num → num).",
																	Hypotheses: []string{
																		"fst(c(i, k)) ∈ V(i)",
																		"snd(c(i, k)) < 4",
																		"2 ^ w ≤ z(snd(c(i, k)))",
																	},
																	Conclusion: "table(i, fst(c(i, k)), z) = 0",
																},
																Derive(func(j *Argument) {
																	j.FixAs[Fun[Nat, Nat]]("z")
																	read := j.Conjuncts(
																		j.Assume(),
																		"the stub sits at a vertex of the disk",
																		"at a port below 4",
																		"whose label reaches 2^w")
																	port, past := read[1], read[2]
																	spent := j.Have(
																		"the stub's port reads a label past 2^w",
																		"snd(c(i, k)) < 4 ∧ "+
																			"(fst(c(i, k)), snd(c(i, k))) ∈ port_boundary(s, c(i)) ∧ "+
																			"¬(z(snd(c(i, k))) < 2 ^ w)",
																		By(
																			port,
																			past,
																			onBoundary,
																			pairs.PairEta.At(j.TermAs[Prod[Nat, Nat]]("c(i, k)")),
																			nat_order.NotLessThan))
																	j.Show(
																		"so the cut at the stubs drops it",
																		By(tableDef, spent))
																}))
															g.Show(
																"so the cut disk's boundary value vanishes at the stub",
																By(
																	finiteV,
																	disk.listed,
																	disk.opened,
																	isStub,
																	reaches,
																	refusedHere,
																	At(
																		disk_value.BoundaryValueDeadStub,
																		g.TermAs[Set[Nat]]("V(i)"),
																		g.TermAs[Fun[Prod[Nat, Nat], Prod[Nat, Nat]]]("σ(i)"),
																		s,
																		g.TermAs[Fun[Nat, Prod[Nat, Nat]]]("c(i)"),
																		g.TermAs[Nat]("1000 * (K + 1) * w"),
																		w,
																		g.TermAs[Fun2[Nat, Fun[Nat, Nat], Int]]("table(i)"),
																		y,
																		k)))
														}))
													terms := d.Have(
														"so every term of the expansion is 0",
														Statement{
															Binders:    "∀i:num.",
															Hypotheses: []string{"i < m"},
															Conclusion: "real_zpow(&2, e(i)) * " +
																"real_of_int(disk_boundary_value(V(i), σ(i), s, c(i), 1000 * (K + 1) * w, table(i), y)) = " +
																"&0",
														},
														ByArith(newZero, At(real_int.OfNumBridge, d.TermAs[Nat]("0"))))
													d.Show(
														"and both sides are 0",
														By(
															oldZero,
															terms,
															At(
																real_sum.EqZero,
																d.TermAs[Set[Nat]]("{i:num | i < m}"),
																d.TermAs[Fun[Nat, Real]]("λi:num. "+
																	"    real_zpow(&2, e(i)) * "+
																	"    real_of_int(disk_boundary_value(V(i), σ(i), s, c(i), 1000 * (K + 1) * w, table(i), y))")),
															At(real_int.OfNumBridge, d.TermAs[Nat]("0"))))
												})
										}))))
						}))))
		})
	}),
})}
