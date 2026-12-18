// strict_copies.go — strict comparison at every Strassen character gives one
// copy bound at every exponent: the characters, read as points of the product
// of real lines, form a compact set on which the gap has a positive minimum;
// one exponent then doubles the gap, a favorable block balances its scale,
// and iterating the block covers every exponent.

package strassen_preorder

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/real/real_archimedean"
	"github.com/euc-ai/xugo/library/proofs/real/real_exp_log"
	"github.com/euc-ai/xugo/library/proofs/real/real_order_field"
	"github.com/euc-ai/xugo/library/proofs/real/real_order_ring"
	"github.com/euc-ai/xugo/library/proofs/real/real_pow"
	"github.com/euc-ai/xugo/library/proofs/real/real_topology"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/topology/compact"
	"github.com/euc-ai/xugo/library/proofs/topology/product_topology"
	"github.com/euc-ai/xugo/library/proofs/topology/real_valued"
	"github.com/euc-ai/xugo/library/proofs/topology/topological_space"
	"github.com/euc-ai/xugo/library/registry"
)

// StrictCopies — when every Strassen character is strictly smaller at x than
// at y, one positive copy count k bounds every positive power: xⁿ ≤ k·yⁿ. A
// compactness argument over the characters gives one exponent j at which
// 2·f(x)ʲ ≤ f(y)ʲ for every character f, so some power of 2·xʲ lies below
// copies of the same power of yʲ, a block with the same scale on both sides;
// iterating the block, with one bound for the shorter exponents, covers every
// exponent.
var StrictCopies = strictCopiesThm{family.Add(registry.ProofEntry{
	Name: "StrictCopies",
	Key:  "prop_549078c26a668ce1",
	Reading: "When every Strassen character takes a strictly smaller value at x than " +
		"at y, one positive copy count k gives xⁿ ≤ k·yⁿ at every positive exponent n.",
	Build: family.Sections(Statement{
		Binders: "∀S:strassen_order_on(A). ∀x y:A.",
		Hypotheses: []string{
			"x ∈ S.carrier",
			"y ∈ S.carrier",
			"∀f:(A → real). strassen_character(S, f) ⇒ f(x) < f(y)",
		},
		Conclusion: "∃k:num. 0 < k ∧ (∀n:num. 0 < n ⇒ «power»(x, n) ≤ «scaled»(y, n, k))",
		Abbrev: Abbrev{
			{Name: "power", Text: "λv:A. λn:num. monoid_pow(S.mul, S.one, v, n)"},
			{Name: "copies", Text: "λn:num. monoid_pow(S.add, S.zero, S.one, n)"},
			{Name: "scaled", Text: "λv:A. λn k:num. «copies»(k) * «power»(v, n)"},
			{Name: "stretch", Text: "λd B:real. &1 + d / B"},
			{Name: "product", Text: "indexed_product_topology(𝕌⟨A:A⟩, " +
				"    λv:A. real_of_num(0), " +
				"    λv:A. real_topology)"},
			{Name: "box", Text: "λB:(A → num). {f:(A → real) | ∀v:A. &0 ≤ f(v) ∧ f(v) ≤ &B(v)}"},
			{Name: "carrierPairs", Text: "λM:set(A). {p:prod(A, A) | fst(p) ∈ M ∧ snd(p) ∈ M}"},
			{Name: "multiplicativeAt", Text: "λm:(A → A → A). λp:prod(A, A). " +
				"    {f:(A → real) | f(m(fst(p), snd(p))) = f(fst(p)) * f(snd(p))}"},
			{Name: "multiplicative", Text: "λM:set(A). λm:(A → A → A). " +
				"    {f:(A → real) | ∀p:prod(A, A). p ∈ «carrierPairs»(M) ⇒ f ∈ «multiplicativeAt»(m, p)}"},
			{Name: "states", Text: "λM:set(A). λa:(A → A → A). λz:A. λr:(A → A → bool). " +
				"    {f:(A → real) | f(z) = &0} ∩ " +
				"    {f:(A → real) | ∀v:A. v ∈ 𝕌⟨A:A⟩ ∖ M ⇒ f(v) = &0} ∩ " +
				"    {f:(A → real) | ∀v:A. v ∈ M ⇒ &0 ≤ f(v)} ∩ " +
				"    {f:(A → real) | " +
				"        ∀p:prod(A, A). " +
				"            p ∈ {q:prod(A, A) | fst(q) ∈ M ∧ snd(q) ∈ M ∧ a(fst(q), snd(q)) ∈ M} ⇒ " +
				"            f(a(fst(p), snd(p))) = f(fst(p)) + f(snd(p))} ∩ " +
				"    {f:(A → real) | " +
				"        ∀p:prod(A, A). " +
				"            p ∈ {q:prod(A, A) | fst(q) ∈ M ∧ snd(q) ∈ M ∧ r(fst(q), snd(q))} ⇒ " +
				"            f(fst(p)) ≤ f(snd(p))}"},
			{Name: "normalized", Text: "λM:set(A). λa m:(A → A → A). λz u:A. λr:(A → A → bool). " +
				"    «states»(M, a, z, r) ∩ «multiplicative»(M, m) ∩ {f:(A → real) | f(u) = &1}"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		chars := strictCharacterSections(ctx)
		favorable := strictSpectralPowerGap(ctx, chars)
		fromBlock, smallCopies := strictCopyOrderSections(ctx)
		balanced := strictBalancedBlock(ctx, smallCopies)
		return ctx.Theorem(headline, func(
			a *Argument,
			order Fact,
			x, y *Expr[A],
			xIn, yIn, strict Fact,
		) {
			S := a.TermAs[StrassenOps[A]]("S")
			laws := readStrassenOrder(a, order)
			unitBelow := a.Have(
				"y lies above the unit, a character being positive there",
				"S.one ≤ y",
				Derive(func(b *Argument) {
					f, character := b.UnpackAs[Fun[A, Real]](
						GroupPremises(order, At(ctx.AtTypeVars(chars.exists, TypeBinder.BindA[A]()), S)),
						"f")
					zero, _, preserves := readStrassenCharacter(b, character)
					positive := b.Have(
						"f(y) exceeds f(x), which is nonnegative",
						"&0 < f(y)",
						ByArith(xIn, character, preserves.At(x, x), strict.At(f)))
					distinct := b.Have(
						"so f takes different values at y and at zero",
						"f(y) ≠ f(S.zero)",
						ByArith(positive, zero))
					nonzero := b.Have(
						"so y is not zero",
						"y ≠ S.zero",
						By(Normalized, distinct))
					b.Show(
						"a nonzero element lies above the unit",
						By(yIn, nonzero, laws.elements.At(y)))
				}))
			j, gap := a.UnpackAs[Nat](
				GroupPremises(
					order, xIn, yIn, strict, At(ctx.AtTypeVars(favorable, TypeBinder.BindA[A]()), S, x, y)),
				"j")
			gapParts := a.Conjuncts(
				gap,
				"j is positive",
				"every character puts 2·f(x)ʲ below f(y)ʲ")
			block := a.Have(
				"for some positive L and c, c copies of x^L lie below c copies of y^L",
				"∃L c:num. 0 < L ∧ 0 < c ∧ «scaled»(x, L, c) ≤ «scaled»(y, L, c)",
				By(
					order,
					xIn,
					yIn,
					gapParts[0],
					gapParts[1],
					At(ctx.AtTypeVars(balanced, TypeBinder.BindA[A]()), S, x, y, j)))
			a.Show(
				"iterate the balanced block, with one bound for the shorter exponents",
				By(
					order,
					xIn,
					yIn,
					unitBelow,
					block,
					At(ctx.AtTypeVars(fromBlock, TypeBinder.BindA[A]()), S, x, y)))
		})
	}),
})}

// strictBalancedBlock — at an exponent j where every character puts 2·f(x)ʲ
// below f(y)ʲ, 2·xʲ lies asymptotically below yʲ; a favorable block of that
// comparison, (2·xʲ)ⁿ ≤ k·yʲⁿ with k ≤ 2ⁿ, has the scale 2ⁿ on both sides.
func strictBalancedBlock(ctx *Script, smallCopies *GoalStackNode) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀S:strassen_order_on(A). ∀x y:A. ∀j:num.",
		Hypotheses: []string{
			"x ∈ S.carrier",
			"y ∈ S.carrier",
			"0 < j",
			"∀f:(A → real). strassen_character(S, f) ⇒ &2 * f(x) ^ j ≤ f(y) ^ j",
		},
		Conclusion: "∃L c:num. 0 < L ∧ 0 < c ∧ «scaled»(x, L, c) ≤ «scaled»(y, L, c)",
	}, func(a *Argument, order Fact, x, y *Expr[A], j *Expr[Nat], xIn, yIn, jPositive, favorable Fact) {
		S := a.TermAs[StrassenOps[A]]("S")
		laws := readStrassenOrder(a, order)
		two := a.TermAs[Nat]("2")
		C, X, Y := a.TermAs[A]("«copies»(2)"), a.TermAs[A]("«power»(x, j)"), a.TermAs[A]("«power»(y, j)")
		doubled := a.TermAs[A]("«scaled»(x, j, 2)")
		blocksIn := a.Have(
			"xʲ, 2·xʲ and yʲ lie in the carrier",
			"«power»(x, j) ∈ S.carrier ∧ «scaled»(x, j, 2) ∈ S.carrier ∧ «power»(y, j) ∈ S.carrier",
			By(order, xIn, yIn, PowerIn.At(S, x, j), PowerIn.At(S, y, j), ScaledIn.At(S, X, two)))
		spectral := a.Have(
			"every character puts 2·xʲ below yʲ",
			"∀f:(A → real). strassen_character(S, f) ⇒ f(«scaled»(x, j, 2)) ≤ f(«power»(y, j))",
			Derive(func(b *Argument) {
				f := b.FixAs[Fun[A, Real]]("f")
				character := b.Assume()
				_, _, operations := readStrassenCharacter(b, character)
				doubledValue := b.Have(
					"f sends 2·xʲ to 2·f(x)ʲ",
					"f(«scaled»(x, j, 2)) = &2 * f(x) ^ j",
					By(
						order,
						character,
						xIn,
						blocksIn,
						CopiesIn.At(S, two),
						CharacterPower.At(S, f, x, j),
						CharacterCopies.At(S, f, two),
						operations.At(C, X)))
				b.Show(
					"and yʲ to f(y)ʲ",
					By(order, character, yIn, favorable.At(f), doubledValue, CharacterPower.At(S, f, y, j)))
			}))
		asymptotic := a.Have(
			"so 2·xʲ lies asymptotically below yʲ",
			"subexp_copies(S, «scaled»(x, j, 2), «power»(y, j))",
			By(order, blocksIn, spectral, StrassenPreorder.At(S, doubled, Y)))
		n, k, bound := a.Unpack2As[Nat, Nat](
			GroupPremises(asymptotic, At(ctx.AtTypeVars(smallCopies, TypeBinder.BindA[A]()), S, doubled, Y)),
			"n",
			"k")
		parts := a.Conjuncts(
			bound,
			"n is positive",
			"k is positive",
			"k is at most 2ⁿ",
			"(2·xʲ)ⁿ lies below k copies of (yʲ)ⁿ")
		L, Q := a.TermAs[Nat]("j * n"), a.TermAs[Nat]("2 ^ n")
		xL, yL := a.TermAs[A]("«power»(x, j * n)"), a.TermAs[A]("«power»(y, j * n)")
		rewritten := a.Have(
			"(2·xʲ)ⁿ is 2ⁿ copies of x^(j·n), and (yʲ)ⁿ is y^(j·n)",
			"«scaled»(x, j * n, 2 ^ n) ≤ «scaled»(y, j * n, k)",
			By(
				parts[3],
				order,
				xIn,
				yIn,
				blocksIn,
				ScaledPow.At(S, X, two, n),
				At(comm_monoid.PowPowOn.Read(laws.multiplication), x, j, n),
				At(comm_monoid.PowPowOn.Read(laws.multiplication), y, j, n)))
		upward := a.Have(
			"k copies of y^(j·n) lie below 2ⁿ copies",
			"«scaled»(y, j * n, k) ≤ «scaled»(y, j * n, 2 ^ n)",
			By(order, yIn, parts[2], PowerIn.At(S, y, L), CopiesMonotone.At(S, yL, k, Q)))
		balanced := a.Have(
			"so both sides have the scale 2ⁿ",
			"«scaled»(x, j * n, 2 ^ n) ≤ «scaled»(y, j * n, 2 ^ n)",
			By(
				order,
				xIn,
				yIn,
				rewritten,
				upward,
				PowerIn.At(S, x, L),
				PowerIn.At(S, y, L),
				ScaledIn.At(S, xL, Q),
				ScaledIn.At(S, yL, k),
				ScaledIn.At(S, yL, Q),
				laws.operations.At(
					a.TermAs[A]("«scaled»(x, j * n, 2 ^ n)"),
					a.TermAs[A]("«scaled»(y, j * n, k)"),
					a.TermAs[A]("«scaled»(y, j * n, 2 ^ n)"))))
		a.Take(L)
		a.Take(Q)
		a.Show(
			"the exponent j·n and the scale 2ⁿ",
			SplitConjAll(
				Case(
					"j·n is positive",
					ByArith(jPositive, parts[0])),
				Case(
					"2ⁿ is positive",
					ByArith(nat_arith.PowEqZero.At(two, n))),
				Case(
					"2ⁿ copies of x^(j·n) lie below 2ⁿ copies of y^(j·n)",
					By(balanced))))
	})
}

// strictCopyOrderSections — iterating a balanced block c·x^L ≤ c·y^L into one
// copy bound at every exponent, and the favorable block at rate log 2 that
// supplies the balanced block.
func strictCopyOrderSections(ctx *Script) (fromBlock, smallCopies *GoalStackNode) {
	// Two comparisons of scaled products chain through their common scale d:
	// c·s ≤ d·t and d·p ≤ e·q give c·(s·p) ≤ e·(t·q).
	compose := ctx.Lemma(Statement{
		Binders: "∀S:strassen_order_on(A). ∀c d e s t p q:A.",
		Hypotheses: []string{
			"c ∈ S.carrier",
			"d ∈ S.carrier",
			"e ∈ S.carrier",
			"s ∈ S.carrier",
			"t ∈ S.carrier",
			"p ∈ S.carrier",
			"q ∈ S.carrier",
			"c * s ≤ d * t",
			"d * p ≤ e * q",
		},
		Conclusion: "c * (s * p) ≤ e * (t * q)",
	}, func(
		a *Argument,
		order Fact,
		c, d, e, s, t, p, q *Expr[A],
		cIn, dIn, eIn, sIn, tIn, pIn, qIn, first, second Fact,
	) {
		laws := readStrassenOrder(a, order)
		mulIn := comm_monoid.OpIn.Read(laws.multiplication)
		cs, dt, dp, eq :=
			a.TermAs[A]("c * s"), a.TermAs[A]("d * t"), a.TermAs[A]("d * p"), a.TermAs[A]("e * q")
		productsIn := a.Have(
			"the products involved lie in the carrier",
			"c * s ∈ S.carrier ∧ "+
				"d * t ∈ S.carrier ∧ "+
				"d * p ∈ S.carrier ∧ "+
				"e * q ∈ S.carrier ∧ "+
				"c * s * p ∈ S.carrier ∧ "+
				"d * t * p ∈ S.carrier ∧ "+
				"e * q * t ∈ S.carrier",
			By(
				cIn,
				dIn,
				eIn,
				sIn,
				tIn,
				pIn,
				qIn,
				At(mulIn, c, s),
				At(mulIn, d, t),
				At(mulIn, d, p),
				At(mulIn, e, q),
				At(mulIn, cs, p),
				At(mulIn, dt, p),
				At(mulIn, eq, t)))
		firstTimesP := a.Have(
			"multiply the first comparison by p",
			"c * s * p ≤ d * t * p",
			By(productsIn, pIn, first, laws.operations.At(cs, dt, p)))
		secondTimesT := a.Have(
			"multiply the second by t",
			"d * p * t ≤ e * q * t",
			By(productsIn, tIn, second, laws.operations.At(dp, eq, t)))
		meet := a.Have(
			"the two meet at d·t·p",
			"d * t * p = d * p * t",
			By(
				dIn,
				tIn,
				pIn,
				At(comm_monoid.AssocOn.Read(laws.multiplication), d, t, p),
				At(comm_monoid.AssocOn.Read(laws.multiplication), d, p, t),
				At(comm_monoid.CommOn.Read(laws.multiplication), t, p)))
		joined := a.Have(
			"join them",
			"c * s * p ≤ e * q * t",
			By(
				productsIn,
				firstTimesP,
				secondTimesT,
				meet,
				laws.operations.At(a.TermAs[A]("c * s * p"), a.TermAs[A]("d * t * p"), a.TermAs[A]("e * q * t"))))
		a.Show(
			"regroup each scale outside its product",
			By(
				joined,
				cIn,
				sIn,
				pIn,
				eIn,
				qIn,
				tIn,
				At(comm_monoid.AssocOn.Read(laws.multiplication), c, s, p),
				At(comm_monoid.AssocOn.Read(laws.multiplication), e, q, t),
				At(comm_monoid.CommOn.Read(laws.multiplication), q, t)))
	})

	// Iterating a block: when s·x^L ≤ s·y^L and s·xʰ ≤ t·yʰ for every h < L,
	// s·xⁿ ≤ t·yⁿ at every n, by strong induction, peeling off one block.
	repeat := ctx.Lemma(Statement{
		Binders: "∀S:strassen_order_on(A). ∀x y s t:A. ∀L:num.",
		Hypotheses: []string{
			"x ∈ S.carrier",
			"y ∈ S.carrier",
			"s ∈ S.carrier",
			"t ∈ S.carrier",
			"0 < L",
			"s * «power»(x, L) ≤ s * «power»(y, L)",
			"∀h:num. h < L ⇒ s * «power»(x, h) ≤ t * «power»(y, h)",
		},
		Conclusion: "∀n:num. s * «power»(x, n) ≤ t * «power»(y, n)",
	}, func(
		a *Argument,
		order Fact,
		x, y, s, t *Expr[A],
		L *Expr[Nat],
		xIn, yIn, sIn, tIn, positive, block, short Fact,
	) {
		S := a.TermAs[StrassenOps[A]]("S")
		laws := readStrassenOrder(a, order)
		a.Show(
			"by strong induction on n",
			ByInduction(nat_order.StrongInduction,
				Case(
					"compare at n from the smaller exponents",
					Derive(func(b *Argument) {
						n := b.FixAs[Nat]("n")
						induction := b.Assume()
						b.Cases(b.TermAs[Bool]("n < L"))
						b.When(
							"an exponent below L is a shorter exponent",
							func(c *Argument, below Fact) {
								c.Show(
									"use the bound for the shorter exponents",
									By(below, short.At(n)))
							})
						b.Otherwise(
							"an exponent n ≥ L is one block and n - L",
							func(c *Argument, atLeast Fact) {
								h := c.TermAs[Nat]("n - L")
								smaller := c.Have(
									"n - L is smaller than n",
									"n - L < n",
									ByArith(positive, atLeast))
								split := c.Have(
									"L and n - L add up to n",
									"L + (n - L) = n",
									ByArith(atLeast))
								xL, yL := c.TermAs[A]("«power»(x, L)"), c.TermAs[A]("«power»(y, L)")
								xh, yh := c.TermAs[A]("«power»(x, n - L)"), c.TermAs[A]("«power»(y, n - L)")
								joined := c.Have(
									"compose the block with the comparison at n - L",
									"s * («power»(x, L) * «power»(x, n - L)) ≤ t * («power»(y, L) * «power»(y, n - L))",
									By(
										order,
										xIn,
										yIn,
										sIn,
										tIn,
										PowerIn.At(S, x, L),
										PowerIn.At(S, y, L),
										PowerIn.At(S, x, h),
										PowerIn.At(S, y, h),
										block,
										smaller,
										induction.At(h),
										At(ctx.AtTypeVars(compose, TypeBinder.BindA[A]()), S, s, s, t, xL, yL, xh, yh)))
								c.Show(
									"the powers add their exponents",
									By(
										joined,
										split,
										xIn,
										yIn,
										At(comm_monoid.PowAddOn.Read(laws.multiplication), x, L, h),
										At(comm_monoid.PowAddOn.Read(laws.multiplication), y, L, h)))
							})
					}))))
	})

	// A favorable block at the rate log 2: an asymptotic comparison s ≲ t has a
	// positive n with sⁿ ≤ k·tⁿ for a positive k at most 2ⁿ.
	smallCopies = ctx.Lemma(Statement{
		Binders:    "∀S:strassen_ops(A). ∀s t:A.",
		Hypotheses: []string{"subexp_copies(S, s, t)"},
		Conclusion: "∃n k:num. 0 < n ∧ 0 < k ∧ k ≤ 2 ^ n ∧ «power»(s, n) ≤ «scaled»(t, n, k)",
	}, func(a *Argument, S *Expr[StrassenOps[A]], s, t *Expr[A], asymptotic Fact) {
		two := a.TermAs[Real]("&2")
		rate := a.Have(
			"log 2 is positive",
			"&0 < log(&2)",
			ByArith(real_exp_log.LogPos.At(two)))
		n, k, block := a.Unpack2As[Nat, Nat](
			GroupPremises(asymptotic, rate, AsymptoticFavorableBlock.At(S, s, t, a.TermAs[Real]("log(&2)"))),
			"n",
			"k")
		twoPower := a.TermAs[Real]("&2 ^ n")
		positive := a.Have(
			"2ⁿ is positive",
			"real_of_num(0) < real_of_num(2) ^ n",
			ByArith(real_pow.PowPos.At(two, n)))
		logBound := a.Have(
			"log k is at most n·log 2, the logarithm of 2ⁿ",
			"log(&k) ≤ log(&2 ^ n)",
			ByArith(block, real_exp_log.LogPow.At(two, n)))
		realBound := a.Have(
			"so k ≤ 2ⁿ, the logarithm being increasing",
			"real_of_num(k) ≤ real_of_num(2) ^ n",
			ByArith(block, positive, logBound, real_exp_log.LogLessIff.At(twoPower, a.TermAs[Real]("&k"))))
		a.Take(n)
		a.Take(k)
		a.Show(
			"the favorable block at n with k copies",
			SplitConjAll(
				Case(
					"n is positive",
					By(block)),
				Case(
					"k is positive",
					By(block)),
				Case(
					"k ≤ 2ⁿ in the natural numbers",
					ByArith(realBound, real_pow.OfNumPow.At(a.TermAs[Nat]("2"), n))),
				Case(
					"the block compares sⁿ with k copies of tⁿ",
					By(block))))
	})

	// One bound for the shorter exponents: one D serves the finitely many
	// h < L, each c·xʰ lying below copies of yʰ, which is not zero.
	tail := ctx.Lemma(Statement{
		Binders:    "∀S:strassen_order_on(A). ∀x y c:A. ∀L:num.",
		Hypotheses: []string{"x ∈ S.carrier", "y ∈ S.carrier", "c ∈ S.carrier", "S.one ≤ y"},
		Conclusion: "∃D:num. 0 < D ∧ (∀h:num. h < L ⇒ c * «power»(x, h) ≤ «scaled»(y, h, D))",
	}, func(a *Argument, order Fact, x, y, c *Expr[A], L *Expr[Nat], xIn, yIn, cIn, unitBelow Fact) {
		S := a.TermAs[StrassenOps[A]]("S")
		one := a.TermAs[A]("S.one")
		laws := readStrassenOrder(a, order)
		unitIn := a.Have(
			"the unit lies in the carrier",
			"S.one ∈ S.carrier",
			By(comm_monoid.IdentityIn.Read(laws.multiplication)))
		oneCopy := a.Have(
			"one copy is the unit",
			"«copies»(1) = S.one",
			By(unitIn, At(comm_monoid.PowOneOn.Read(laws.addition), one)))
		pointwise := a.Have(
			"each c·xⁱ lies below some number of copies of yⁱ",
			"∀i:num. ∃k:num. c * «power»(x, i) ≤ «scaled»(y, i, k)",
			Derive(func(b *Argument) {
				i := b.FixAs[Nat]("i")
				nonzero := b.Have(
					"yⁱ lies above the unit, so it is not zero",
					"«power»(y, i) ≠ S.zero",
					By(
						order,
						unitIn,
						yIn,
						unitBelow,
						UnitBelowPower.At(S, y, i),
						oneCopy,
						BelowZeroIsZero.At(S, one),
						CopiesNonzero.At(S, b.TermAs[Nat]("1"))))
				b.Show(
					"a nonzero element dominates c·xⁱ after enough copies",
					By(
						order,
						xIn,
						yIn,
						cIn,
						nonzero,
						PowerIn.At(S, x, i),
						PowerIn.At(S, y, i),
						At(comm_monoid.OpIn.Read(laws.multiplication), c, b.TermAs[A]("«power»(x, i)")),
						NonzeroCopiesDominate.At(S, b.TermAs[A]("c * «power»(x, i)"), b.TermAs[A]("«power»(y, i)"))))
			}))
		grows := a.Have(
			"a copy bound stays a bound as the count grows",
			"∀i k l:num. c * «power»(x, i) ≤ «scaled»(y, i, k) ∧ k ≤ l ⇒ c * «power»(x, i) ≤ «scaled»(y, i, l)",
			Derive(func(b *Argument) {
				i, k, l := b.FixAs[Nat]("i"), b.FixAs[Nat]("k"), b.FixAs[Nat]("l")
				parts := b.Conjuncts(
					b.Assume(),
					"k copies of yⁱ lie above c·xⁱ",
					"k ≤ l")
				yi := b.TermAs[A]("«power»(y, i)")
				b.Show(
					"k copies of yⁱ lie below l copies",
					By(
						order,
						xIn,
						yIn,
						cIn,
						parts[0],
						parts[1],
						PowerIn.At(S, x, i),
						PowerIn.At(S, y, i),
						At(comm_monoid.OpIn.Read(laws.multiplication), c, b.TermAs[A]("«power»(x, i)")),
						ScaledIn.At(S, yi, k),
						ScaledIn.At(S, yi, l),
						CopiesMonotone.At(S, yi, k, l),
						laws.operations.At(
							b.TermAs[A]("c * «power»(x, i)"),
							b.TermAs[A]("«scaled»(y, i, k)"),
							b.TermAs[A]("«scaled»(y, i, l)"))))
			}))
		a.Show(
			"one positive count serves the finitely many h < L",
			By(
				pointwise,
				grows,
				nat_order.CommonBoundBelow.At(
					a.TermAs[Fun2[Nat, Nat, Bool]]("λi k:num. c * «power»(x, i) ≤ «scaled»(y, i, k)"),
					L)))
	})

	// From a balanced block c·x^L ≤ c·y^L: iterating it gives c·xⁿ ≤ D·yⁿ at
	// every n, and xⁿ lies below c·xⁿ.
	fromBlock = ctx.Lemma(Statement{
		Binders: "∀S:strassen_order_on(A). ∀x y:A.",
		Hypotheses: []string{
			"x ∈ S.carrier",
			"y ∈ S.carrier",
			"S.one ≤ y",
			"∃L c:num. 0 < L ∧ 0 < c ∧ «scaled»(x, L, c) ≤ «scaled»(y, L, c)",
		},
		Conclusion: "∃k:num. 0 < k ∧ (∀n:num. 0 < n ⇒ «power»(x, n) ≤ «scaled»(y, n, k))",
	}, func(a *Argument, order Fact, x, y *Expr[A], xIn, yIn, unitBelow, balanced Fact) {
		S := a.TermAs[StrassenOps[A]]("S")
		one := a.TermAs[A]("S.one")
		laws := readStrassenOrder(a, order)
		L, c, block := a.Unpack2As[Nat, Nat](balanced, "L", "c")
		blockParts := a.Conjuncts(
			block,
			"L is positive",
			"c is positive",
			"c copies of x^L lie below c copies of y^L")
		C := a.TermAs[A]("«copies»(c)")
		scaleIn := a.Have(
			"c copies of the unit lie in the carrier",
			"«copies»(c) ∈ S.carrier",
			By(order, CopiesIn.At(S, c)))
		D, tailBound := a.UnpackAs[Nat](
			GroupPremises(
				order,
				xIn,
				yIn,
				scaleIn,
				unitBelow,
				At(ctx.AtTypeVars(tail, TypeBinder.BindA[A]()), S, x, y, C, L)),
			"D")
		tailParts := a.Conjuncts(
			tailBound,
			"D is positive",
			"D serves every h < L")
		all := a.Have(
			"iterating the block, c copies of xⁿ lie below D copies of yⁿ at every n",
			"∀n:num. «scaled»(x, n, c) ≤ «scaled»(y, n, D)",
			By(
				order,
				xIn,
				yIn,
				scaleIn,
				CopiesIn.At(S, D),
				blockParts[0],
				blockParts[2],
				tailParts[1],
				At(ctx.AtTypeVars(repeat, TypeBinder.BindA[A]()), S, x, y, C, a.TermAs[A]("«copies»(D)"), L)))
		a.Take(D)
		a.Show(
			"D serves every positive exponent",
			SplitConj(
				Case(
					"D is positive",
					By(tailParts[0])),
				Case(
					"xⁿ lies below c copies of it",
					Derive(func(b *Argument) {
						n := b.FixAs[Nat]("n")
						b.Assume()
						xn, yn := b.TermAs[A]("«power»(x, n)"), b.TermAs[A]("«power»(y, n)")
						more := b.Have(
							"one copy of xⁿ lies below c copies, c being positive",
							"«scaled»(x, n, 1) ≤ «scaled»(x, n, c)",
							ByArith(
								order,
								xIn,
								blockParts[1],
								PowerIn.At(S, x, n),
								CopiesMonotone.At(S, xn, b.TermAs[Nat]("1"), c)))
						below := b.Have(
							"one copy of xⁿ is xⁿ",
							"«power»(x, n) ≤ «scaled»(x, n, c)",
							By(
								order,
								xIn,
								more,
								PowerIn.At(S, x, n),
								comm_monoid.IdentityIn.Read(laws.multiplication),
								At(comm_monoid.PowOneOn.Read(laws.addition), one),
								At(comm_monoid.LeftIdentityOn.Read(laws.multiplication), xn)))
						b.Show(
							"and c copies of xⁿ lie below D copies of yⁿ",
							By(
								order,
								xIn,
								yIn,
								below,
								all.At(n),
								PowerIn.At(S, x, n),
								PowerIn.At(S, y, n),
								ScaledIn.At(S, xn, c),
								ScaledIn.At(S, yn, D),
								laws.operations.At(
									xn,
									b.TermAs[A]("«scaled»(x, n, c)"),
									b.TermAs[A]("«scaled»(y, n, D)"))))
					}))))
	})
	return fromBlock, smallCopies
}

// strictCharacterFacts — the facts about the characters of a Strassen
// preorder the spectral gap reads: one exists, each is bounded on an element
// by its copy bound, and each agrees on the carrier with one that vanishes
// off it, which is exactly a point of the closed set the character
// conditions cut out.
type strictCharacterFacts struct {
	exists           *GoalStackNode
	dominating       *GoalStackNode
	coordinateBounds *GoalStackNode
	normalized       *GoalStackNode
	conditions       *GoalStackNode
}

func strictCharacterSections(ctx *Script) strictCharacterFacts {
	// A character exists: the unit is not asymptotically below zero, and the
	// asymptotic order is again a Strassen preorder, so a character separates
	// them.
	exists := ctx.Lemma(Statement{
		Binders:    "∀S:strassen_order_on(A).",
		Conclusion: "∃f:(A → real). strassen_character(S, f)",
	}, func(a *Argument, order Fact) {
		S := a.TermAs[StrassenOps[A]]("S")
		one := a.TermAs[A]("S.one")
		zero := a.TermAs[A]("S.zero")
		laws := readStrassenOrder(a, order)
		identitiesIn := a.Have(
			"the unit and zero lie in the carrier",
			"S.one ∈ S.carrier ∧ S.zero ∈ S.carrier",
			By(comm_monoid.IdentityIn.Read(laws.multiplication), comm_monoid.IdentityIn.Read(laws.addition)))
		asymptotic := a.Have(
			"the asymptotic order is again a Strassen preorder",
			"strassen_order_on(strassen_asymptotic(S))",
			By(order, AsymptoticStrassenOrder.At(S)))
		asymptoticLaws := readStrassenOrder(a, asymptotic)
		separated := a.Have(
			"one copy of the unit is not asymptotically below zero copies",
			"¬subexp_copies(S, «copies»(1), «copies»(0))",
			ByArith(asymptoticLaws.naturals.At(a.TermAs[Nat]("1"), a.TermAs[Nat]("0"))))
		oneCopy := a.Have(
			"one copy is the unit",
			"«copies»(1) = S.one",
			By(identitiesIn, At(comm_monoid.PowOneOn.Read(laws.addition), one)))
		noCopies := a.Have(
			"zero copies are zero",
			"«copies»(0) = S.zero",
			Simp(Fwd(comm_monoid.MonoidPowDef)),
			Refl())
		apart := a.Have(
			"so the unit is not asymptotically below zero",
			"¬subexp_copies(S, S.one, S.zero)",
			By(separated, oneCopy, noCopies))
		a.Show(
			"a character separates the unit from zero",
			By(Normalized, order, identitiesIn, apart, SeparatingCharacter.At(S, one, zero)))
	})

	// Each element lies below some number of copies of the unit; choose one
	// such count at every element.
	dominating := ctx.Lemma(Statement{
		Binders:    "∀S:strassen_order_on(A).",
		Conclusion: "∃B:(A → num). ∀v:A. v ∈ S.carrier ⇒ v ≤ «copies»(B(v))",
	}, func(a *Argument, order Fact) {
		laws := readStrassenOrder(a, order)
		bounds := a.Have(
			"every element of the carrier lies below some number of copies of the unit",
			"∀v:A. v ∈ S.carrier ⇒ ∃k:num. v ≤ «copies»(k)",
			Derive(func(b *Argument) {
				v := b.FixAs[A]("v")
				vIn := b.Assume()
				b.Show(
					"the order bounds each element by copies of the unit",
					By(vIn, laws.elements.At(v)))
			}))
		a.Show(
			"choose a count at each element",
			By(
				bounds,
				functions.ChooseOn.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[Nat]()).At(
					a.TermAs[Fun2[A, Nat, Bool]]("λv:A. λk:num. v ≤ «copies»(k)"),
					a.TermAs[Set[A]]("S.carrier"))))
	})

	// A character is between 0 and k on an element below k copies of the unit.
	coordinateBounds := ctx.Lemma(Statement{
		Binders:    "∀S:strassen_order_on(A). ∀f:(A → real). ∀v:A. ∀k:num.",
		Hypotheses: []string{"strassen_character(S, f)", "v ∈ S.carrier", "v ≤ «copies»(k)"},
		Conclusion: "&0 ≤ f(v) ∧ f(v) ≤ &k",
	}, func(
		a *Argument,
		order Fact,
		f *Arrow[A, Real],
		v *Expr[A],
		k *Expr[Nat],
		character, vIn, below Fact,
	) {
		S := a.TermAs[StrassenOps[A]]("S")
		_, _, preserves := readStrassenCharacter(a, character)
		a.Show(
			"f is nonnegative and monotone, and sends k copies of the unit to k",
			By(
				order,
				character,
				vIn,
				below,
				CopiesIn.At(S, k),
				CharacterCopies.At(S, f, k),
				preserves.At(v, a.TermAs[A]("«copies»(k)"))))
	})

	// A function agreeing on the carrier with a character is a character: the
	// laws read its values on the carrier alone.
	agree := ctx.Lemma(Statement{
		Binders:    "∀S:strassen_order_on(A). ∀f g:(A → real).",
		Hypotheses: []string{"strassen_character(S, f)", "∀v:A. v ∈ S.carrier ⇒ g(v) = f(v)"},
		Conclusion: "strassen_character(S, g)",
	}, func(a *Argument, order Fact, f, g *Arrow[A, Real], character, same Fact) {
		one := a.TermAs[A]("S.one")
		zero := a.TermAs[A]("S.zero")
		laws := readStrassenOrder(a, order)
		fZero, fOne, preserves := readStrassenCharacter(a, character)
		zeroIn := a.Have(
			"zero lies in the carrier",
			"S.zero ∈ S.carrier",
			By(comm_monoid.IdentityIn.Read(laws.addition)))
		oneIn := a.Have(
			"the unit lies in the carrier",
			"S.one ∈ S.carrier",
			By(comm_monoid.IdentityIn.Read(laws.multiplication)))
		a.Show(
			"g has the values of f wherever the laws read them",
			Unfold(StrassenCharacterDef),
			SplitConjAll(
				Case(
					"g vanishes at zero",
					By(Normalized, zeroIn, fZero, same.At(zero))),
				Case(
					"g is one at the unit",
					By(Normalized, oneIn, fOne, same.At(one))),
				Case(
					"g has the laws of f at two elements, their sum and their product",
					Derive(func(b *Argument) {
						x, y := b.FixAs[A]("x"), b.FixAs[A]("y")
						both := b.Assume()
						b.Show(
							"the sum and the product lie in the carrier too",
							By(
								both,
								At(comm_monoid.OpIn.Read(laws.addition), x, y),
								At(comm_monoid.OpIn.Read(laws.multiplication), x, y),
								preserves.At(x, y),
								same.At(x),
								same.At(y),
								same.At(b.TermAs[A]("x + y")),
								same.At(b.TermAs[A]("x * y"))))
					}))))
	})

	// Every character agrees on the carrier with one that vanishes off it.
	normalized := ctx.Lemma(Statement{
		Binders:    "∀S:strassen_order_on(A). ∀f:(A → real).",
		Hypotheses: []string{"strassen_character(S, f)"},
		Conclusion: "∃g:(A → real). " +
			"    strassen_character(S, g) ∧ " +
			"    (∀v:A. v ∈ S.carrier ⇒ g(v) = f(v)) ∧ " +
			"    (∀v:A. v ∉ S.carrier ⇒ g(v) = &0)",
	}, func(a *Argument, order Fact, f *Arrow[A, Real], character Fact) {
		S := a.TermAs[StrassenOps[A]]("S")
		g, definition := a.LetAs[Fun[A, Real]]("g", "override_on(S.carrier, f, λv:A. real_of_num(0))")
		same := a.Have(
			"g agrees with f on the carrier",
			"∀v:A. v ∈ S.carrier ⇒ g(v) = f(v)",
			Derive(func(b *Argument) {
				b.FixAs[A]("v")
				b.Assume()
				b.Show(
					"the override keeps f on the carrier",
					definition.Rw(),
					Simp(Fwd(functions.OverrideOnDef)),
					Refl())
			}))
		off := a.Have(
			"and vanishes off it",
			"∀v:A. v ∉ S.carrier ⇒ g(v) = &0",
			Derive(func(b *Argument) {
				b.FixAs[A]("v")
				b.Assume()
				b.Show(
					"the override is zero off the carrier",
					definition.Rw(),
					Simp(Fwd(functions.OverrideOnDef)),
					Refl())
			}))
		a.Take(g)
		a.Show(
			"so g is a character",
			By(order, character, same, off, At(ctx.AtTypeVars(agree, TypeBinder.BindA[A]()), S, f, g)))
	})

	// The characters vanishing off the carrier are the points of the set the
	// conditions on a state, multiplicativity on the carrier and the value one
	// at the unit cut out.
	conditions := ctx.Lemma(Statement{
		Binders: "∀S:strassen_order_on(A). ∀f:(A → real).",
		Conclusion: "f ∈ «normalized»(S.carrier, S.add, S.mul, S.zero, S.one, strassen_le(S)) ⇔ " +
			"strassen_character(S, f) ∧ (∀v:A. v ∉ S.carrier ⇒ f(v) = &0)",
	}, func(a *Argument, order Fact, f *Arrow[A, Real]) {
		laws := readStrassenOrder(a, order)
		a.Iff()
		a.Forward(
			"a point of the set is a character vanishing off the carrier",
			func(b *Argument, point Fact) {
				zero := b.Have(
					"f vanishes at zero",
					"f(S.zero) = &0",
					BySets(point))
				one := b.Have(
					"f is one at the unit",
					"f(S.one) = &1",
					BySets(point))
				off := b.Have(
					"f vanishes off the carrier",
					"∀v:A. v ∉ S.carrier ⇒ f(v) = &0",
					BySets(point))
				sign := b.Have(
					"f is nonnegative on the carrier",
					"∀v:A. v ∈ S.carrier ⇒ &0 ≤ f(v)",
					BySets(point))
				additive := b.Have(
					"f is additive on the carrier",
					Statement{
						Binders: "∀p:prod(A, A).",
						Hypotheses: []string{
							"fst(p) ∈ S.carrier",
							"snd(p) ∈ S.carrier",
							"fst(p) + snd(p) ∈ S.carrier",
						},
						Conclusion: "f(fst(p) + snd(p)) = f(fst(p)) + f(snd(p))",
					},
					BySets(point))
				multiplicative := b.Have(
					"f is multiplicative on the carrier",
					Statement{
						Binders:    "∀p:prod(A, A).",
						Hypotheses: []string{"fst(p) ∈ S.carrier", "snd(p) ∈ S.carrier"},
						Conclusion: "f(fst(p) * snd(p)) = f(fst(p)) * f(snd(p))",
					},
					BySets(point))
				monotone := b.Have(
					"f is monotone on the carrier",
					"∀p:prod(A, A). fst(p) ∈ S.carrier ∧ snd(p) ∈ S.carrier ∧ fst(p) ≤ snd(p) ⇒ f(fst(p)) ≤ f(snd(p))",
					BySets(point))
				b.Show(
					"these are the laws of a character",
					SplitConj(
						Case(
							"f is a character",
							Unfold(StrassenCharacterDef),
							SplitConjAll(
								Case(
									"f vanishes at zero",
									By(zero)),
								Case(
									"f is one at the unit",
									By(one)),
								Case(
									"read the laws at the pair of two elements of the carrier",
									Derive(func(c *Argument) {
										x, y := c.FixAs[A]("x"), c.FixAs[A]("y")
										both := c.Assume()
										pair := c.TermAs[Prod[A, A]]("(x, y)")
										c.Show(
											"their sum lies in the carrier",
											By(
												both,
												At(comm_monoid.OpIn.Read(laws.addition), x, y),
												sign.At(x),
												additive.At(pair),
												multiplicative.At(pair),
												monotone.At(pair),
												pairs.Fst.At(x, y),
												pairs.Snd.At(x, y)))
									})))),
						Case(
							"f vanishes off the carrier",
							By(off))))
			})
		a.Backward(
			"a character vanishing off the carrier meets every condition",
			func(b *Argument, normalized Fact) {
				parts := b.Conjuncts(
					normalized,
					"f is a character",
					"f vanishes off the carrier")
				zero, one, preserves := readStrassenCharacter(b, parts[0])
				sign := b.Have(
					"f is nonnegative on the carrier",
					"∀v:A. v ∈ S.carrier ⇒ &0 ≤ f(v)",
					Derive(func(c *Argument) {
						v := c.FixAs[A]("v")
						vIn := c.Assume()
						c.Show(
							"the sign law at v",
							By(vIn, preserves.At(v, v)))
					}))
				atPairs := b.Have(
					"f is additive, multiplicative and monotone on the pairs of the carrier",
					Statement{
						Binders:    "∀p:prod(A, A).",
						Hypotheses: []string{"fst(p) ∈ S.carrier", "snd(p) ∈ S.carrier"},
						Conclusion: "f(fst(p) + snd(p)) = f(fst(p)) + f(snd(p)) ∧ " +
							"f(fst(p) * snd(p)) = f(fst(p)) * f(snd(p)) ∧ " +
							"(fst(p) ≤ snd(p) ⇒ f(fst(p)) ≤ f(snd(p)))",
					},
					Derive(func(c *Argument) {
						c.FixAs[Prod[A, A]]("p")
						both := c.Assume()
						c.Show(
							"the laws at the pair's coordinates",
							By(both, preserves.At(c.TermAs[A]("fst(p)"), c.TermAs[A]("snd(p)"))))
					}))
				b.Show(
					"the conditions are the laws",
					BySets(zero, one, parts[1], sign, atPairs))
			})
	})
	return strictCharacterFacts{
		exists:           exists,
		dominating:       dominating,
		coordinateBounds: coordinateBounds,
		normalized:       normalized,
		conditions:       conditions,
	}
}

func strictRealPowerGap(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders:    "∀d B:real.",
		Hypotheses: []string{"&0 < d", "&0 < B"},
		Conclusion: "∃j:num. 0 < j ∧ (∀s t:real. &0 ≤ s ∧ t ≤ B ∧ d ≤ t - s ⇒ &2 * s ^ j ≤ t ^ j)",
	}, func(a *Argument, d, B *Expr[Real], positiveD, positiveB Fact) {
		ratio := a.TermAs[Real]("d / B")
		positive := a.Have(
			"the relative margin is positive",
			"&0 < d / B",
			By(positiveD, positiveB, real_order_field.DivPos.At(d, B)))
		n, large := a.UnpackAs[Nat](
			GroupPremises(positive, real_archimedean.Archimedean.At(ratio, a.TermAs[Real]("&1"))), "n")
		twice := a.Have(
			"by Bernoulli's inequality, the n-th power of the stretch is at least two",
			"real_of_num(2) ≤ «stretch»(d, B) ^ n",
			ByArith(positive, large, real_pow.Bernoulli.At(ratio, n)))
		a.Take(n)
		a.Show(
			"the same exponent works for every pair at the stated margin",
			SplitConj(
				Case(
					"the stretching exponent is positive",
					Derive(func(b *Argument) {
						b.Cases(b.TermAs[Bool]("n = 0"))
						b.When(
							"exponent zero would give only one",
							func(c *Argument, zero Fact) {
								c.Show(
									"the stretching power is at least two",
									ByArith(zero, twice, real_pow.PowExpZeroClause.At(c.TermAs[Real]("«stretch»(d, B)"))))
							})
						b.Otherwise(
							"a nonzero natural exponent is positive",
							func(c *Argument, nonzero Fact) {
								c.Show(
									"apply natural positivity",
									ByArith(nonzero))
							})
					})),
				Case(
					"stretch the smaller value inside the larger value",
					Derive(func(b *Argument) {
						s, t := b.FixAs[Real]("s"), b.FixAs[Real]("t")
						bounds := b.Assume()
						clear := b.Have(
							"multiply the relative margin by the bound to recover the gap",
							"d / B * B = d",
							By(positiveB, real_order_field.EqDivMulLeft.At(ratio, d, B)))
						scale := b.Have(
							"the relative margin times the smaller value is at most the gap",
							"d / B * s ≤ d / B * B",
							ByArith(positive, positiveD, bounds, real_order_ring.LessEqMulLeft.At(ratio, s, B)))
						stretched := b.Have(
							"the stretched smaller value remains below the larger value",
							"«stretch»(d, B) * s ≤ t",
							ByArith(clear, scale, bounds))
						powerOrder := b.Have(
							"raising the stretched comparison to the chosen exponent preserves it",
							"(«stretch»(d, B) * s) ^ n ≤ t ^ n",
							ByArith(
								stretched,
								positive,
								bounds,
								real_pow.PowMonoBase.At(b.TermAs[Real]("«stretch»(d, B) * s"), t, n)))
						doubled := b.Have(
							"the stretch contributes at least two copies of the smaller power",
							"s ^ n * &2 ≤ s ^ n * «stretch»(d, B) ^ n",
							ByArith(
								twice,
								bounds,
								real_pow.PowNonneg.At(s, n),
								real_order_ring.LessEqMulLeft.At(
									b.TermAs[Real]("s ^ n"), b.TermAs[Real]("&2"), b.TermAs[Real]("«stretch»(d, B) ^ n"))))
						b.Show(
							"combine the power estimates",
							ByArith(doubled, powerOrder, real_pow.MulPowDistrib.At(b.TermAs[Real]("«stretch»(d, B)"), s, n)))
					}))))
	})
}

// strictSpectralPowerGap — when every character is strictly smaller at x than
// at y, one exponent j has 2·f(x)ʲ ≤ f(y)ʲ at every character f. The
// characters vanishing off the carrier and bounded by the copy bounds form a
// compact set of the product of real lines; f(y) - f(x) has a positive
// minimum on it, and every character agrees on the carrier with a point of
// it, so the gap is uniform and a real power estimate gives j.
func strictSpectralPowerGap(ctx *Script, chars strictCharacterFacts) *GoalStackNode {
	realGap := strictRealPowerGap(ctx)
	// The characters are points of the product of real lines indexed by A,
	// whose points are all the real functions on A.
	productSpace := ctx.Lemma("is_topology(«product») ∧ "+
		"⋃«product» = 𝕌⟨A:(A → real)⟩", func(a *Argument) {
		zero := a.TermAs[Fun[A, Real]]("λv:A. real_of_num(0)")
		a.Show(
			"a product of topologies is a topology, and the real line covers the reals",
			By(
				product_topology.IndexedProductTopology.At(
					a.TermAs[Set[A]]("𝕌⟨A:A⟩"),
					zero,
					a.TermAs[Fun[A, Set[Set[Real]]]]("λv:A. real_topology")),
				real_topology.RealSpace,
				product_topology.IndexedPowerWhole.At(zero, a.TermAs[Set[Set[Real]]]("real_topology"))))
	})
	// Every real function on A is a point of the product, so two continuous
	// real functions on it agree on a closed set of functions.
	closedEquation := ctx.Lemma(Statement{
		Binders: "∀F G:((A → real) → real).",
		Hypotheses: []string{
			"continuous_map(«product», real_topology, F)",
			"continuous_map(«product», real_topology, G)",
		},
		Conclusion: "closed_in(«product», {f:(A → real) | F(f) = G(f)})",
	}, func(a *Argument, F, G *Arrow[Fun[A, Real], Real], continuousF, continuousG Fact) {
		space := ctx.AtTypeVars(productSpace, TypeBinder.BindA[A]())
		everywhere := a.Have(
			"every function is a point of the product",
			"{f:(A → real) | f ∈ ⋃«product» ∧ F(f) = G(f)} = {f:(A → real) | F(f) = G(f)}",
			BySets(space))
		a.Show(
			"continuous real functions agree on a closed set",
			By(
				everywhere,
				space,
				continuousF,
				continuousG,
				real_valued.ClosedWhereEq.At(a.TermAs[Set[Set[Fun[A, Real]]]]("«product»"), F, G)))
	})
	// Multiplicativity on M is a closed condition: an intersection over the
	// pairs of M of closed equations between continuous functions.
	closedMultiplicative := ctx.Lemma(Statement{
		Binders:    "∀M:set(A). ∀m:(A → A → A).",
		Conclusion: "closed_in(«product», «multiplicative»(M, m))",
	}, func(a *Argument, M *Expr[Set[A]], m *Arrow2[A, A, A]) {
		T := a.TermAs[Set[Set[Fun[A, Real]]]]("«product»")
		zero := a.TermAs[Fun[A, Real]]("λv:A. real_of_num(0)")
		universe := a.TermAs[Set[A]]("𝕌⟨A:A⟩")
		factors := a.TermAs[Fun[A, Set[Set[Real]]]]("λv:A. real_topology")
		space := ctx.AtTypeVars(productSpace, TypeBinder.BindA[A]())
		atPair := a.Have(
			"each multiplicativity equation cuts out a closed set",
			"∀p:prod(A, A). p ∈ «carrierPairs»(M) ⇒ closed_in(«product», «multiplicativeAt»(m, p))",
			Derive(func(b *Argument) {
				b.FixAs[Prod[A, A]]("p")
				b.Assume()
				x, y, v := b.TermAs[A]("fst(p)"), b.TermAs[A]("snd(p)"), b.TermAs[A]("m(fst(p), snd(p))")
				atX := b.TermAs[Fun[Fun[A, Real], Real]]("λf:(A → real). f(fst(p))")
				atY := b.TermAs[Fun[Fun[A, Real], Real]]("λf:(A → real). f(snd(p))")
				coordinates := b.Have(
					"the coordinates at the two elements and at their product are continuous",
					"continuous_map(«product», real_topology, λf:(A → real). f(fst(p))) ∧ "+
						"continuous_map(«product», real_topology, λf:(A → real). f(snd(p))) ∧ "+
						"continuous_map(«product», real_topology, λf:(A → real). f(m(fst(p), snd(p))))",
					By(
						product_topology.IndexedProjectionContinuous.At(universe, zero, factors, x),
						product_topology.IndexedProjectionContinuous.At(universe, zero, factors, y),
						product_topology.IndexedProjectionContinuous.At(universe, zero, factors, v),
						set_basic.InUniv.At(x),
						set_basic.InUniv.At(y),
						set_basic.InUniv.At(v)))
				b.Show(
					"and so is the product of the first two",
					By(
						space,
						coordinates,
						real_valued.ContinuousRealMul.At(T, atX, atY),
						At(
							ctx.AtTypeVars(closedEquation, TypeBinder.BindA[A]()),
							b.TermAs[Fun[Fun[A, Real], Real]]("λf:(A → real). f(m(fst(p), snd(p)))"),
							b.TermAs[Fun[Fun[A, Real], Real]]("λf:(A → real). f(fst(p)) * f(snd(p))"))))
			}))
		a.Show(
			"an intersection of closed sets of the product is closed",
			By(
				space,
				atPair,
				topological_space.IndexedIntersClosedWhole.At(
					T,
					a.TermAs[Set[Prod[A, A]]]("«carrierPairs»(M)"),
					a.TermAs[Fun[Prod[A, A], Set[Fun[A, Real]]]]("λp:prod(A, A). «multiplicativeAt»(m, p)"))))
	})

	// The characters vanishing off the carrier and bounded by the copy bounds
	// form a nonempty compact set, and every character agrees on the carrier
	// with one of them.
	compactRepresentatives := ctx.Lemma(Statement{
		Binders:    "∀S:strassen_order_on(A). ∀B:(A → num).",
		Hypotheses: []string{"∀v:A. v ∈ S.carrier ⇒ v ≤ «copies»(B(v))"},
		Conclusion: "∃K:set(A → real). " +
			"    compact_in(«product», K) ∧ " +
			"    K ≠ ∅ ∧ " +
			"    (∀f:(A → real). f ∈ K ⇒ strassen_character(S, f)) ∧ " +
			"    (∀f:(A → real). " +
			"        strassen_character(S, f) ⇒ ∃g:(A → real). g ∈ K ∧ (∀v:A. v ∈ S.carrier ⇒ g(v) = f(v)))",
	}, func(a *Argument, order Fact, B *Arrow[A, Nat], dominated Fact) {
		S := a.TermAs[StrassenOps[A]]("S")
		le := a.TermAs[Fun2[A, A, Bool]]("strassen_le(S)")
		one := a.TermAs[A]("S.one")
		zero := a.TermAs[A]("S.zero")
		mul := a.TermAs[Fun2[A, A, A]]("S.mul")
		add := a.TermAs[Fun2[A, A, A]]("S.add")
		M := a.TermAs[Set[A]]("S.carrier")
		T := a.TermAs[Set[Set[Fun[A, Real]]]]("«product»")
		origin := a.TermAs[Fun[A, Real]]("λv:A. real_of_num(0)")
		space := ctx.AtTypeVars(productSpace, TypeBinder.BindA[A]())
		statesMultiplicative := a.Have(
			"the states multiplicative on the carrier form a closed set: two closed conditions",
			"closed_in(«product», "+
				"    «states»(S.carrier, S.add, S.zero, strassen_le(S)) ∩ «multiplicative»(S.carrier, S.mul))",
			By(
				space,
				StatesClosed.At(origin, M, M, add, zero, le),
				At(ctx.AtTypeVars(closedMultiplicative, TypeBinder.BindA[A]()), M, mul),
				topological_space.InterClosed.At(
					T,
					a.TermAs[Set[Fun[A, Real]]]("«states»(S.carrier, S.add, S.zero, strassen_le(S))"),
					a.TermAs[Set[Fun[A, Real]]]("«multiplicative»(S.carrier, S.mul)"))))
		unitAtOne := a.Have(
			"so is taking the value one at the unit, the coordinate there being continuous",
			"closed_in(«product», {f:(A → real) | f(S.one) = &1})",
			By(
				space,
				product_topology.IndexedProjectionContinuous.At(
					a.TermAs[Set[A]]("𝕌⟨A:A⟩"), origin, a.TermAs[Fun[A, Set[Set[Real]]]]("λv:A. real_topology"), one),
				set_basic.InUniv.At(one),
				real_valued.ContinuousRealConstant.At(T, a.TermAs[Real]("&1")),
				At(
					ctx.AtTypeVars(closedEquation, TypeBinder.BindA[A]()),
					a.TermAs[Fun[Fun[A, Real], Real]]("λf:(A → real). f(S.one)"),
					a.TermAs[Fun[Fun[A, Real], Real]]("λf:(A → real). &1"))))
		closed := a.Have(
			"so the character conditions form a closed set",
			"closed_in(«product», «normalized»(S.carrier, S.add, S.mul, S.zero, S.one, strassen_le(S)))",
			By(
				space,
				statesMultiplicative,
				unitAtOne,
				topological_space.InterClosed.At(
					T,
					a.TermAs[Set[Fun[A, Real]]](
						"«states»(S.carrier, S.add, S.zero, strassen_le(S)) ∩ «multiplicative»(S.carrier, S.mul)"),
					a.TermAs[Set[Fun[A, Real]]]("{f:(A → real) | f(S.one) = &1}"))))
		K, definition := a.LetAs[Set[Fun[A, Real]]](
			"K", "«box»(B) ∩ «normalized»(S.carrier, S.add, S.mul, S.zero, S.one, strassen_le(S))")
		compactK := a.Have(
			"K is compact: a closed set meeting the compact box of the copy bounds",
			"compact_in(«product», K)",
			definition.Rw(),
			By(
				real_topology.CoordinateBoxCompact.At(
					origin, a.TermAs[Fun[A, Real]]("λv:A. real_of_num(B(v))"), origin),
				closed,
				compact.CompactInterClosed.At(
					T,
					a.TermAs[Set[Fun[A, Real]]]("«box»(B)"),
					a.TermAs[Set[Fun[A, Real]]](
						"«normalized»(S.carrier, S.add, S.mul, S.zero, S.one, strassen_le(S))"))))
		charactersOfK := a.Have(
			"the points of K are characters",
			"∀f:(A → real). f ∈ K ⇒ strassen_character(S, f)",
			Derive(func(b *Argument) {
				f := b.FixAs[Fun[A, Real]]("f")
				inK := b.Assume()
				conditions := b.Have(
					"a point of K meets the character conditions",
					"f ∈ «normalized»(S.carrier, S.add, S.mul, S.zero, S.one, strassen_le(S))",
					BySets(b.Simplified(inK, Fwd(definition))))
				b.Show(
					"which make it a character",
					By(order, conditions, At(ctx.AtTypeVars(chars.conditions, TypeBinder.BindA[A]()), S, f)))
			}))
		representatives := a.Have(
			"every character agrees on the carrier with a point of K",
			Statement{
				Binders:    "∀f:(A → real).",
				Hypotheses: []string{"strassen_character(S, f)"},
				Conclusion: "∃g:(A → real). g ∈ K ∧ (∀v:A. v ∈ S.carrier ⇒ g(v) = f(v))",
			},
			Derive(func(b *Argument) {
				f := b.FixAs[Fun[A, Real]]("f")
				character := b.Assume()
				g, normalized := b.UnpackAs[Fun[A, Real]](
					GroupPremises(order, character, At(ctx.AtTypeVars(chars.normalized, TypeBinder.BindA[A]()), S, f)),
					"g")
				gParts := b.Conjuncts(
					normalized,
					"g is a character",
					"g agrees with f on the carrier",
					"g vanishes off the carrier")
				values := b.Have(
					"each value of g lies between 0 and the copy bound",
					"∀v:A. &0 ≤ g(v) ∧ g(v) ≤ &B(v)",
					Derive(func(c *Argument) {
						v := c.FixAs[A]("v")
						c.Cases(c.TermAs[Bool]("v ∈ S.carrier"))
						c.When(
							"on the carrier, v lies below B(v) copies of the unit",
							func(d *Argument, vIn Fact) {
								d.Show(
									"so g(v) lies between 0 and B(v)",
									By(
										order,
										gParts[0],
										vIn,
										dominated.At(v),
										At(
											ctx.AtTypeVars(chars.coordinateBounds, TypeBinder.BindA[A]()),
											S,
											g,
											v,
											d.TermAs[Nat]("B(v)"))))
							})
						c.Otherwise(
							"off the carrier, g(v) is zero",
							func(d *Argument, off Fact) {
								d.Show(
									"which lies between 0 and B(v)",
									ByArith(off, gParts[2].At(v)))
							})
					}))
				conditions := b.Have(
					"g meets the character conditions",
					"g ∈ «normalized»(S.carrier, S.add, S.mul, S.zero, S.one, strassen_le(S))",
					By(order, gParts[0], gParts[2], At(ctx.AtTypeVars(chars.conditions, TypeBinder.BindA[A]()), S, g)))
				inK := b.Have(
					"so g lies in K",
					"g ∈ K",
					definition.Rw(),
					BySets(values, conditions))
				b.Take(g)
				b.Show(
					"g is the point of K",
					By(inK, gParts[1]))
			}))
		nonempty := a.Have(
			"K is not empty, a character existing",
			"K ≠ ∅",
			Derive(func(b *Argument) {
				f, character := b.UnpackAs[Fun[A, Real]](
					GroupPremises(order, At(ctx.AtTypeVars(chars.exists, TypeBinder.BindA[A]()), S)),
					"f")
				_, represented := b.UnpackAs[Fun[A, Real]](GroupPremises(character, representatives.At(f)), "g")
				b.Show(
					"its representative is a point of K",
					BySets(represented))
			}))
		a.Take(K)
		a.Show(
			"K is the set",
			By(compactK, nonempty, charactersOfK, representatives))
	})

	return ctx.Lemma(Statement{
		Binders: "∀S:strassen_order_on(A). ∀x y:A.",
		Hypotheses: []string{
			"x ∈ S.carrier",
			"y ∈ S.carrier",
			"∀f:(A → real). strassen_character(S, f) ⇒ f(x) < f(y)",
		},
		Conclusion: "∃j:num. 0 < j ∧ (∀f:(A → real). strassen_character(S, f) ⇒ &2 * f(x) ^ j ≤ f(y) ^ j)",
	}, func(a *Argument, order Fact, x, y *Expr[A], xIn, yIn, strict Fact) {
		S := a.TermAs[StrassenOps[A]]("S")
		B, dominated := a.UnpackAs[Fun[A, Nat]](
			GroupPremises(order, At(ctx.AtTypeVars(chars.dominating, TypeBinder.BindA[A]()), S)),
			"B")
		K, representatives := a.UnpackAs[Set[Fun[A, Real]]](
			GroupPremises(
				order, dominated, At(ctx.AtTypeVars(compactRepresentatives, TypeBinder.BindA[A]()), S, B)),
			"K")
		kFacts := a.Conjuncts(
			representatives,
			"K is compact",
			"K is not empty",
			"the points of K are characters",
			"every character agrees on the carrier with a point of K")
		T := a.TermAs[Set[Set[Fun[A, Real]]]]("«product»")
		origin := a.TermAs[Fun[A, Real]]("λv:A. real_of_num(0)")
		universe := a.TermAs[Set[A]]("𝕌⟨A:A⟩")
		factors := a.TermAs[Fun[A, Set[Set[Real]]]]("λv:A. real_topology")
		space := ctx.AtTypeVars(productSpace, TypeBinder.BindA[A]())
		coordinates := a.Have(
			"the coordinates at x and at y are continuous",
			"continuous_map(«product», real_topology, λf:(A → real). f(x)) ∧ "+
				"continuous_map(«product», real_topology, λf:(A → real). f(y))",
			By(
				product_topology.IndexedProjectionContinuous.At(universe, origin, factors, x),
				product_topology.IndexedProjectionContinuous.At(universe, origin, factors, y),
				set_basic.InUniv.At(x),
				set_basic.InUniv.At(y)))
		difference := a.TermAs[Fun[Fun[A, Real], Real]]("λf:(A → real). f(y) - f(x)")
		differenceContinuous := a.Have(
			"so is the difference of the values at y and at x",
			"continuous_map(«product», real_topology, λf:(A → real). f(y) - f(x))",
			By(
				space,
				coordinates,
				real_valued.ContinuousRealSub.At(
					T,
					a.TermAs[Fun[Fun[A, Real], Real]]("λf:(A → real). f(y)"),
					a.TermAs[Fun[Fun[A, Real], Real]]("λf:(A → real). f(x)"))))
		g, least := a.UnpackAs[Fun[A, Real]](
			GroupPremises(
				differenceContinuous,
				kFacts[0],
				kFacts[1],
				real_valued.ContinuousCompactMinimum.At(T, difference, K)),
			"g")
		leastParts := a.Conjuncts(
			least,
			"g is a point of K",
			"the difference is least at g on K")
		gap := a.Have(
			"g is a character, so the least difference is positive",
			"&0 < g(y) - g(x)",
			ByArith(kFacts[2].At(g), leastParts[0], strict.At(g)))
		margin := a.Have(
			"the least difference bounds the difference at every character",
			"∀f:(A → real). strassen_character(S, f) ⇒ g(y) - g(x) ≤ f(y) - f(x)",
			Derive(func(b *Argument) {
				f := b.FixAs[Fun[A, Real]]("f")
				character := b.Assume()
				h, represented := b.UnpackAs[Fun[A, Real]](GroupPremises(character, kFacts[3].At(f)), "h")
				hParts := b.Conjuncts(
					represented,
					"h is a point of K",
					"h agrees with f on the carrier")
				b.Show(
					"f has the difference of its representative h in K",
					ByArith(hParts[0], xIn, yIn, hParts[1].At(x), hParts[1].At(y), leastParts[1].At(h)))
			}))
		bound := a.TermAs[Real]("real_of_num(B(y) + 1)")
		boundPositive := a.Have(
			"B(y) + 1 is positive",
			"real_of_num(0) < real_of_num(B(y) + 1)",
			ByArith())
		j, powers := a.UnpackAs[Nat](
			GroupPremises(gap, boundPositive, At(realGap, a.TermAs[Real]("g(y) - g(x)"), bound)),
			"j")
		powerParts := a.Conjuncts(
			powers,
			"j is positive",
			"j doubles the smaller power of two reals with the uniform gap")
		a.Take(j)
		a.Show(
			"one exponent serves every character",
			SplitConj(
				Case(
					"j is positive",
					By(powerParts[0])),
				Case(
					"apply the real estimate to the values at x and at y",
					Derive(func(b *Argument) {
						f := b.FixAs[Fun[A, Real]]("f")
						character := b.Assume()
						xValues := b.Have(
							"f(x) lies between 0 and the copy bound of x",
							"&0 ≤ f(x) ∧ f(x) ≤ &B(x)",
							By(
								order,
								character,
								xIn,
								dominated.At(x),
								At(
									ctx.AtTypeVars(chars.coordinateBounds, TypeBinder.BindA[A]()),
									S,
									f,
									x,
									b.TermAs[Nat]("B(x)"))))
						yValues := b.Have(
							"f(y) lies between 0 and the copy bound of y",
							"&0 ≤ f(y) ∧ f(y) ≤ &B(y)",
							By(
								order,
								character,
								yIn,
								dominated.At(y),
								At(
									ctx.AtTypeVars(chars.coordinateBounds, TypeBinder.BindA[A]()),
									S,
									f,
									y,
									b.TermAs[Nat]("B(y)"))))
						b.Show(
							"so 2·f(x)ʲ ≤ f(y)ʲ",
							ByArith(
								character,
								xValues,
								yValues,
								margin.At(f),
								powerParts[1].At(b.TermAs[Real]("f(x)"), b.TermAs[Real]("f(y)"))))
					}))))
	})
}
