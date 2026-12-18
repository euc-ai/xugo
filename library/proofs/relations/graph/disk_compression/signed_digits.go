package disk_compression

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_embed"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_ring"
	"github.com/euc-ai/xugo/library/proofs/iterate/int/int_sum"
	"github.com/euc-ai/xugo/library/proofs/iterate/monoidal"
	"github.com/euc-ai/xugo/library/proofs/iterate/nat/nat_sum"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_product"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/real/real_zpow"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/words/bit_set"
	"github.com/euc-ai/xugo/library/registry"
)

// BinaryExpansion — a number at most 2^H is the sum of the powers of two at its
// bits below H + 1: it lies below 2^(H+1), so it is the word those bits spell,
// and a word is the sum of the powers of two at its bits.
var BinaryExpansion = binaryExpansionThm{family.Add(registry.ProofEntry{
	Name: "BinaryExpansion",
	Key:  "prop_9688326d615814e5",
	Build: family.Theorem(Statement{
		Binders: "∀H n:num.",
		Hypotheses: []string{
			"n ≤ 2 ^ H",
		},
		Conclusion: "Σ_{i∈{i:num | i < H + 1 ∧ word_bit(i, n)}} 2 ^ i = n",
	},
		func(a *Argument, H, n *Expr[Nat], bounded Fact) {
			below := a.Have(
				"n lies below the next power of two",
				"n < 2 ^ (H + 1)",
				ByArith(
					bounded,
					At(nat_arith.PowAdd, a.TermAs[Nat]("2"), H, a.TermAs[Nat]("1")),
					nat_arith.PowOne,
					At(nat_arith.PowTwoNonzero, H)))
			word := a.Have(
				"n is the word of its bits below H + 1",
				"n = word_of_bits(H + 1, {i:num | word_bit(i, n)})",
				By(below, At(bit_set.WordOfBitSet, a.TermAs[Nat]("H + 1"), n)))
			a.Show(
				"a word is the sum of the powers of two at its bits",
				By(
					word,
					At(
						bit_set.WordOfBitsAsSum, a.TermAs[Nat]("H + 1"), a.TermAs[Set[Nat]]("{i:num | word_bit(i, n)}"))))
		}),
})}

// SgnMulAbs — an integer is its sign times its absolute value: the sign is −1,
// 0 or 1, the sign times the integer is its absolute value, and the absolute
// value vanishes only at zero.
var SgnMulAbs = sgnMulAbsThm{family.Add(registry.ProofEntry{
	Name: "SgnMulAbs",
	Key:  "prop_582c2c051bc434c6",
	Build: family.Theorem("∀z:int. sgn(z) * |z| = z",
		func(a *Argument, z *Expr[Int]) {
			a.Show(
				"the sign squares to one away from zero",
				ByArith(
					At(int_ring.SgnMulSelfIsAbs, z),
					At(int_ring.SgnTrichotomy, z),
					At(int_ring.AbsVanishes, z)))
		}),
})}

// SignedDigitExpansion — an integer of absolute value at most 2^H is a sum of
// signed binary digits below H + 1, each digit −1, 0 or 1: write it as its
// sign times the binary expansion of its absolute value, and give each index
// the sign where the absolute value has a bit and zero elsewhere.
var SignedDigitExpansion = signedDigitExpansionThm{family.Add(registry.ProofEntry{
	Name: "SignedDigitExpansion",
	Key:  "prop_37cd909d27222d71",
	Build: family.Sections(Statement{
		Binders: "∀H:num. ∀z:int.",
		Hypotheses: []string{
			"|z| ≤ 2 ^ H",
		},
		Conclusion: "∃f:(num → int). (∀i:num. |f(i)| ≤ 1) ∧ z = Σ_{i<H + 1} f(i) * 2 ^ i",
	}, signedDigitExpansionSections),
})}

func signedDigitExpansionSections(ctx *Script, headline string) *GoalStackNode {
	// The sign-magnitude form: z is its sign times the sum of the powers of
	// two at the bits of its absolute value.
	signMagnitude := ctx.Lemma(Statement{
		Binders: "∀H:num. ∀z:int.",
		Hypotheses: []string{
			"|z| ≤ 2 ^ H",
		},
		Conclusion: "∃B:set(num). ∃e:int. " +
			"    finite(B) ∧ B ⊆ {i:num | i < H + 1} ∧ |e| ≤ 1 ∧ z = Σ_{i∈B} e * 2 ^ i",
		Abbrev: Abbrev{
			{Name: "bits of z", Text: "{i:num | i < H + 1 ∧ word_bit(i, num_of_int(|z|))}"},
		},
	},
		func(a *Argument, H *Expr[Nat], z *Expr[Int], bounded Fact) {
			a.Take(a.TermAs[Set[Nat]]("«bits of z»"))
			a.Take(a.TermAs[Int]("sgn(z)"))
			below := a.Have(
				"the bits of |z| below H + 1 lie below H + 1",
				"«bits of z» ⊆ {i:num | i < H + 1}",
				BySets())
			finiteBits := a.Have(
				"the bits of |z| below H + 1 form a finite set",
				"finite(«bits of z»)",
				By(
					below,
					At(num_segment.FiniteBelowStrict, a.TermAs[Nat]("H + 1")),
					At(
						finite_set.FiniteSubset.Inst[Nat](),
						a.TermAs[Set[Nat]]("«bits of z»"),
						a.TermAs[Set[Nat]]("{i:num | i < H + 1}"))))
			magnitude := a.Have(
				"the absolute value of z is a natural number",
				"num_of_int(|z|) = |z|",
				By(At(int_ring.AbsNonneg, z), At(int_embed.NumOfIntSection, a.TermAs[Int]("|z|"))))
			magnitudeBound := a.Have(
				"that natural number is at most 2^H",
				"num_of_int(|z|) ≤ 2 ^ H",
				By(
					bounded,
					magnitude,
					At(int_embed.OfNumLe, a.TermAs[Nat]("num_of_int(|z|)"), a.TermAs[Nat]("2 ^ H"))))
			expansion := a.Have(
				"|z| is the sum of the powers of two at its bits",
				"Σ_{i∈«bits of z»} 2 ^ i = num_of_int(|z|)",
				By(magnitudeBound, At(BinaryExpansion, H, a.TermAs[Nat]("num_of_int(|z|)"))))
			cast := a.Have(
				"the sum of the powers keeps its value as an integer sum",
				"int_of_num(Σ_{i∈«bits of z»} 2 ^ i) = Σ_{i∈«bits of z»} 2 ^ i",
				By(
					finiteBits,
					At(
						int_sum.IntOfNatSum.Inst[Nat](),
						a.TermAs[Set[Nat]]("«bits of z»"),
						a.TermAs[Fun[Nat, Nat]]("λi:num. 2 ^ i"))))
			scaled := a.Have(
				"the sign distributes over the sum",
				"sgn(z) * (Σ_{i∈«bits of z»} 2 ^ i) = Σ_{i∈«bits of z»} sgn(z) * 2 ^ i",
				By(
					finiteBits,
					At(
						int_sum.ScalarLeft.Inst[Nat](),
						a.TermAs[Int]("sgn(z)"),
						a.TermAs[Set[Nat]]("«bits of z»"),
						a.TermAs[Fun[Nat, Int]]("λi:num. 2 ^ i"))))
			signRange := a.Have(
				"the sign lies between −1 and 1",
				"-1 ≤ sgn(z) ∧ sgn(z) ≤ 1",
				ByArith(At(int_ring.SgnTrichotomy, z)))
			signBound := a.Have(
				"the sign is at most one in absolute value",
				"|sgn(z)| ≤ 1",
				By(signRange, At(int_ring.AbsBounds, a.TermAs[Int]("sgn(z)"), a.TermAs[Int]("1"))))
			signed := a.Have(
				"z is its sign times the sum of the powers at the bits of |z|",
				"z = Σ_{i∈«bits of z»} sgn(z) * 2 ^ i",
				ByArith(At(SgnMulAbs, z), scaled, magnitude, cast, expansion))
			a.Show(
				"the bits of |z| and the sign of z give the expansion",
				By(finiteBits, below, signBound, signed))
		})

	return ctx.Theorem(headline, func(a *Argument, H *Expr[Nat], z *Expr[Int], bounded Fact) {
		_, _, form := a.Obtain2(
			"write z as a sign times a sum of powers of two",
			"∃B:set(num). ∃e:int. finite(B) ∧ B ⊆ {i:num | i < H + 1} ∧ |e| ≤ 1 ∧ z = Σ_{i∈B} e * 2 ^ i",
			By(bounded, At(signMagnitude, H, z)))
		parts := a.Conjuncts(
			form,
			"B is finite",
			"B lies below H + 1",
			"the sign is at most one in absolute value",
			"z is the signed sum over B")
		a.Take(a.TermAs[Fun[Nat, Int]]("λi:num. COND(i ∈ B, e, 0)"))
		a.Show(
			"give each index the sign on B and zero elsewhere",
			SplitConj(
				Case(
					"each digit is the sign or zero",
					Derive(func(b *Argument) {
						b.FixAs[Nat]("i")
						b.Cases(b.Term("i ∈ B"))
						b.When(
							"at an index of B the digit is the sign",
							func(c *Argument, inB Fact) {
								c.Show(
									"the sign is bounded",
									By(inB, parts[2]))
							})
						b.Otherwise(
							"off B the digit is zero",
							func(c *Argument, offB Fact) {
								c.Show(
									"zero is bounded",
									ByArith(offB))
							})
					})),
				Case(
					"the digit sum below H + 1 is the signed sum over B",
					Derive(func(b *Argument) {
						onB := b.Have(
							"on B each term is the sign times the power",
							"∀i:num. i ∈ B ⇒ e * 2 ^ i = COND(i ∈ B, e, 0) * 2 ^ i",
							Derive(func(c *Argument) {
								c.FixAs[Nat]("i")
								inB := c.Assume()
								c.Show(
									"the digit at an index of B is the sign",
									By(inB))
							}))
						sameSum := b.Have(
							"the two sums over B agree",
							"Σ_{i∈B} e * 2 ^ i = Σ_{i∈B} COND(i ∈ B, e, 0) * 2 ^ i",
							Unfold(int_sum.IntSumDef),
							By(
								onB,
								int_ring.MonoidalAdd,
								At(
									monoidal.Congruence.Inst(TypeBinder.BindA[Nat](), TypeBinder.BindB[Int]()),
									b.TermAs[Op[Int]]("int_add"),
									b.Term("B"),
									b.TermAs[Fun[Nat, Int]]("λi:num. e * 2 ^ i"),
									b.TermAs[Fun[Nat, Int]]("λi:num. COND(i ∈ B, e, 0) * 2 ^ i"))))
						offB := b.Have(
							"off B the terms vanish",
							"∀i:num. i ∈ {i:num | i < H + 1} ∧ i ∉ B ⇒ COND(i ∈ B, e, 0) * 2 ^ i = neutral_elem(int_add)",
							Derive(func(c *Argument) {
								c.FixAs[Nat]("i")
								outside := c.Assume()
								c.Show(
									"a zero digit gives a zero term",
									ByArith(outside, int_ring.NeutralAdd))
							}))
						extend := b.Have(
							"extending the sum from B to all indices below H + 1 adds zeros",
							"Σ_{i∈B} COND(i ∈ B, e, 0) * 2 ^ i = Σ_{i<H + 1} COND(i ∈ B, e, 0) * 2 ^ i",
							Unfold(int_sum.IntSumDef),
							By(
								parts[1],
								offB,
								At(
									monoidal.Superset.Inst(TypeBinder.BindA[Nat](), TypeBinder.BindB[Int]()),
									b.TermAs[Op[Int]]("int_add"),
									b.Term("B"),
									b.TermAs[Set[Nat]]("{i:num | i < H + 1}"),
									b.TermAs[Fun[Nat, Int]]("λi:num. COND(i ∈ B, e, 0) * 2 ^ i"))))
						b.Show(
							"z is the digit sum",
							By(parts[3], sameSum, extend))
					}))))
	})
}

// DyadicProduct — a finite product of powers of two is the power of two at the
// sum of the exponents: by induction on the index set, each new factor 2^e(x)
// adds e(x) to the exponent.
var DyadicProduct = dyadicProductThm{family.Add(registry.ProofEntry{
	Name: "DyadicProduct",
	Key:  "prop_89e71a375a856a3",
	Build: family.Theorem(Statement{
		Binders: "∀V:set(num). ∀e:(num → num).",
		Hypotheses: []string{
			"finite(V)",
		},
		Conclusion: "Π_{i∈V} real_zpow(&2, e(i)) = real_zpow(&2, sum(V, e))",
	},
		func(a *Argument, V *Expr[Set[Nat]], e *Arrow[Nat, Nat], finite Fact) {
			two := a.TermAs[Real]("&2")
			a.Show(
				"by induction on the finite set V",
				ByInduction(finite_set.FiniteInductFresh, finite,
					Case(
						"over ∅ both sides are 1",
						By(Normalized, real_product.ProductClauses, nat_sum.Clauses, At(real_zpow.ZpowZero, two))),
					Case(
						"a new index x multiplies the product by 2^e(x) and adds e(x) to the sum",
						Derive(func(b *Argument) {
							b.FixAs[Nat]("x")
							b.FixAs[Set[Nat]]("s")
							step := b.Assume()
							parts := b.Conjuncts(
								step,
								"the identity holds over s",
								"x is not in s",
								"s is finite")
							peel := b.Have(
								"the product over insert(x, s) peels off the factor at x",
								"Π_{i∈insert(x, s)} real_zpow(&2, e(i)) = real_zpow(&2, e(x)) * Π_{i∈s} real_zpow(&2, e(i))",
								By(parts[2], parts[1], real_product.ProductClauses))
							sumPeel := b.Have(
								"the sum over insert(x, s) adds e(x)",
								"sum(insert(x, s), e) = e(x) + sum(s, e)",
								By(parts[2], parts[1], nat_sum.Clauses))
							b.Show(
								"powers of two multiply by adding exponents",
								ByArith(
									parts[0],
									peel,
									sumPeel,
									At(real_zpow.ZpowAdd, two, b.TermAs[Int]("e(x)"), b.TermAs[Int]("sum(s, e)")),
									At(int_embed.OfNumAdd, b.TermAs[Nat]("e(x)"), b.TermAs[Nat]("sum(s, e)"))))
						}))))
		}),
})}
