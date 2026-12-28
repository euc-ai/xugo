package disk_value

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/port_map"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_embed"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_pow"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_ring"
	"github.com/euc-ai/xugo/library/proofs/iterate/int/int_sum"
	"github.com/euc-ai/xugo/library/proofs/iterate/monoidal"
	"github.com/euc-ai/xugo/library/proofs/iterate/nat/nat_product"
	"github.com/euc-ai/xugo/library/proofs/iterate/nat/nat_sum"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_int_product"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_product"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/real/real_int"
	"github.com/euc-ai/xugo/library/proofs/real/real_pow"
	"github.com/euc-ai/xugo/library/proofs/real/real_zpow"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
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

// SignedDigitChoice — signed digits can be chosen once for every integer: digits f(z, i) of size
// at most 1 for all z and i, which expand z below H + 1 whenever |z| ≤ 2^H. Up to 2^H they are
// the digits SignedDigitExpansion gives, and beyond it the digits 0 will do.
var SignedDigitChoice = signedDigitChoiceThm{family.Add(registry.ProofEntry{
	Name: "SignedDigitChoice",
	Key:  "prop_9d62a10f910d25f",
	Build: family.Theorem(
		"∀H:num. ∃f:(int → num → int). "+
			"    (∀z:int. ∀i:num. |f(z, i)| ≤ 1) ∧ (∀z:int. |z| ≤ 2 ^ H ⇒ z = Σ_{i<H + 1} f(z, i) * 2 ^ i)",
		func(a *Argument, H *Expr[Nat]) {
			each := a.Have(
				"every integer has digits of size at most 1, which expand it when it is at most 2^H",
				"∀z:int. ∃f:(num → int). (∀i:num. |f(i)| ≤ 1) ∧ (|z| ≤ 2 ^ H ⇒ z = Σ_{i<H + 1} f(i) * 2 ^ i)",
				Derive(func(b *Argument) {
					z := b.FixAs[Int]("z")
					b.Cases(b.TermAs[Bool]("|z| ≤ 2 ^ H"))
					b.When(
						"up to 2^H they are its signed digits",
						func(c *Argument, small Fact) {
							c.Show(
								"by the signed digit expansion",
								By(small, SignedDigitExpansion.At(H, z)))
						})
					b.Otherwise(
						"beyond 2^H the digits 0 will do",
						func(c *Argument, large Fact) {
							c.Take(c.TermAs[Fun[Nat, Int]]("λi:num. int_of_num(0)"))
							c.Show(
								"no expansion is asked of z",
								ByArith(large))
						})
				}))
			a.Show(
				"so the digits f(z, i) can be chosen for all integers z at once",
				By(each))
		}),
})}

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

// DiskBoundedPieceExpansion — a port disk whose integer vertex tables are
// bounded by powers of two with exponents of total at most B, and whose
// boundary value on the boundary words below 2^w is 2^K times a real function
// R, writes R as a sum of at most (B + 1)^card(V) bounded disk pieces, each
// scaled by a power of two whose exponent is at most L in absolute value
// (K ≤ L and B ≤ K + L): expand each table in signed binary digits,
// distribute the vertex products over the choices of one digit per vertex,
// factor 2^K out of the digit expansion and cancel it, and list the pieces of
// the digit assignments with their shifted exponents.
var DiskBoundedPieceExpansion = diskBoundedPieceExpansionThm{family.Add(registry.ProofEntry{
	Name: "DiskBoundedPieceExpansion",
	Key:  "prop_b3b80ba914d6937f",
	Build: family.Sections(Statement{
		Binders: "∀V:set(num). " +
			"∀σ:(prod(num, num) → prod(num, num)). " +
			"∀s w h:num. " +
			"∀b:(num → prod(num, num)). " +
			"∀H:(num → num). " +
			"∀f:(num → (num → num) → int). " +
			"∀B K L:num. " +
			"∀R:((num → num) → real).",
		Hypotheses: []string{
			"finite(V)",
			"port_map_on(V, σ)",
			"card(V) ≤ 3 * s",
			"injective_on({i:num | i < s}, b)",
			"port_boundary(s, b) ⊆ port_open(V, σ)",
			"port_disk(V, σ, s, b)",
			"sum(V, H) ≤ B",
			"K ≤ L",
			"B ≤ K + L",
			"∀v:num. ∀x:(num → num). v ∈ V ⇒ |f(v, x)| ≤ 2 ^ H(v)",
			"∀x:(num → num). " +
				"    (∀i:num. i < s ⇒ x(i) < 2 ^ w) ⇒ " +
				"    real_of_int(disk_boundary_value(V, σ, s, b, h, f, x)) = &2 ^ K * R(x)",
		},
		Conclusion: "∃m:num. ∃F:(num → (num → num) → int). ∃e:(num → int). " +
			"    m ≤ (B + 1) ^ card(V) ∧ " +
			"    (∀i:num. i < m ⇒ disk_bounded_piece(s, w, h, F(i)) ∧ |e(i)| ≤ L) ∧ " +
			"    (∀x:(num → num). " +
			"        (∀i:num. i < s ⇒ x(i) < 2 ^ w) ⇒ " +
			"        R(x) = Σ_{i<m} real_zpow(&2, e(i)) * real_of_int(F(i, x)))",
		Abbrev: Abbrev{
			{Name: "digit assignments", Text: "indexed_functions(V, " +
				"    λi:num. 0, " +
				"    λv:num. {j:num | j < H(v) + 1})"},
			{Name: "digit term", Text: "λd:(num → (num → num) → num → int). λa:(num → num). λx:(num → num). " +
				"    disk_boundary_value(V, σ, s, b, h, λv:num. λy:(num → num). d(v, y, a(v)), x)"},
			{Name: "piece", Text: "λd:(num → (num → num) → num → int). λa:(num → num). λx:(num → num). " +
				"    COND(∀i:num. i < s ⇒ x(i) < 2 ^ w, «digit term»(d, a, x), 0)"},
		},
	}, diskBoundedPieceExpansionSections),
})}

func diskBoundedPieceExpansionSections(ctx *Script, headline string) *GoalStackNode {
	// Read a binary expansion in the reals: the digits carry the weights 2^i.
	binaryExpansionInReals := ctx.Lemma(Statement{
		Binders: "∀H:num. ∀z:int. ∀f:(num → int).",
		Hypotheses: []string{
			"z = Σ_{i<H + 1} f(i) * 2 ^ i",
		},
		Conclusion: "real_of_int(z) = Σ_{i<H + 1} real_zpow(&2, i) * real_of_int(f(i))",
	},
		func(a *Argument, H *Expr[Nat], z *Expr[Int], f *Arrow[Nat, Int], digits Fact) {
			finiteDigits := a.Have(
				"the digit positions form a finite set",
				"finite({i:num | i < H + 1})",
				By(At(num_segment.FiniteBelowStrict, a.TermAs[Nat]("H + 1"))))
			realDigits := a.Have(
				"the real image of z is the sum of the real images of its terms",
				"real_of_int(z) = Σ_{i<H + 1} real_of_int(f(i) * 2 ^ i)",
				By(
					digits,
					finiteDigits,
					At(
						real_int.IntSumBridge.Inst[Nat](),
						a.TermAs[Set[Nat]]("{i:num | i < H + 1}"),
						a.TermAs[Fun[Nat, Int]]("λi:num. f(i) * 2 ^ i"))))
			terms := a.Have(
				"each term is its digit at the weight 2^i",
				Statement{
					Binders: "∀i:num.",
					Hypotheses: []string{
						"i ∈ {i:num | i < H + 1}",
					},
					Conclusion: "real_of_int(f(i) * 2 ^ i) = real_zpow(&2, i) * real_of_int(f(i))",
				},
				Derive(func(b *Argument) {
					i := b.FixAs[Nat]("i")
					b.Assume()
					power := b.Have(
						"2^i keeps its value in the reals",
						"real_of_int(2 ^ i) = &2 ^ i",
						By(
							Normalized,
							At(real_int.OfNumBridge, b.TermAs[Nat]("2 ^ i")),
							At(real_pow.OfNumPow, b.TermAs[Nat]("2"), i)))
					b.Show(
						"multiply by the digit",
						ByArith(
							power,
							At(real_zpow.ZpowOfNum, b.TermAs[Real]("&2"), i),
							At(real_int.MulBridge, b.TermAs[Int]("f(i)"), b.TermAs[Int]("2 ^ i"))))
				}))
			a.Show(
				"so the sums agree term by term",
				By(
					realDigits,
					terms,
					At(
						real_sum.Congruence.Inst[Nat](),
						a.TermAs[Set[Nat]]("{i:num | i < H + 1}"),
						a.TermAs[Fun[Nat, Real]]("λi:num. real_of_int(f(i) * 2 ^ i)"),
						a.TermAs[Fun[Nat, Real]]("λi:num. real_zpow(&2, i) * real_of_int(f(i))"))))
		})

	// Expand each local numerator in signed binary digits. Distribute the
	// vertex products to index the resulting contractions by digit choices.
	chooseLocalDigitTables := ctx.Lemma(Statement{
		Binders: "∀V:set(num). ∀H:(num → num). ∀f:(num → (num → num) → int).",
		Hypotheses: []string{
			"∀v:num. ∀x:(num → num). v ∈ V ⇒ |f(v, x)| ≤ 2 ^ H(v)",
		},
		Conclusion: "∃d:(num → (num → num) → num → int). ∀v:num. ∀x:(num → num). " +
			"    v ∈ V ⇒ " +
			"    (∀i:num. |d(v, x, i)| ≤ 1) ∧ " +
			"    real_of_int(f(v, x)) = Σ_{i<H(v) + 1} real_zpow(&2, i) * real_of_int(d(v, x, i))",
	},
		func(
			a *Argument,
			V *Expr[Set[Nat]],
			H *Arrow[Nat, Nat],
			f *Arrow2[Nat, Fun[Nat, Nat], Int],
			bounded Fact,
		) {
			everyWidth := a.Have(
				"for every width h the integers up to 2^h have signed digits",
				Statement{
					Binders: "∀h:num.",
					Hypotheses: []string{
						"h ∈ 𝕌",
					},
					Conclusion: "∃D:(int → num → int). " +
						"    (∀z:int. ∀i:num. |D(z, i)| ≤ 1) ∧ (∀z:int. |z| ≤ 2 ^ h ⇒ z = Σ_{i<h + 1} D(z, i) * 2 ^ i)",
				},
				By(SignedDigitChoice))
			_, digits := a.Obtain(
				"choose the digits for every width at once",
				"∃D:(num → int → num → int). ∀h:num. "+
					"    h ∈ 𝕌 ⇒ "+
					"    (∀z:int. ∀i:num. |D(h, z, i)| ≤ 1) ∧ "+
					"    (∀z:int. |z| ≤ 2 ^ h ⇒ z = Σ_{i<h + 1} D(h, z, i) * 2 ^ i)",
				By(
					everyWidth,
					At(
						functions.ChooseOn.Inst(TypeBinder.BindA[Nat](), TypeBinder.BindB[Fun2[Int, Nat, Int]]()),
						a.TermAs[Fun2[Nat, Fun2[Int, Nat, Int], Bool]](
							"λh:num. λD:(int → num → int). "+
								"    (∀z:int. ∀i:num. |D(z, i)| ≤ 1) ∧ (∀z:int. |z| ≤ 2 ^ h ⇒ z = Σ_{i<h + 1} D(z, i) * 2 ^ i)"),
						a.TermAs[Set[Nat]]("𝕌"))))
			a.Take(a.TermAs[Fun3[Nat, Fun[Nat, Nat], Nat, Int]]("λv:num. λx:(num → num). D(H(v), f(v, x))"))
			v := a.FixAs[Nat]("v")
			x := a.FixAs[Fun[Nat, Nat]]("x")
			inV := a.Assume()
			width := a.TermAs[Nat]("H(v)")
			value := a.TermAs[Int]("f(v, x)")
			anyWidth := a.Have(
				"H(v) is one of the widths",
				"H(v) ∈ 𝕌",
				BySets())
			expansion := a.Have(
				"f(v, x) is at most 2^H(v) in absolute value, so its chosen digits are signed and expand it",
				"(∀i:num. |D(H(v), f(v, x), i)| ≤ 1) ∧ f(v, x) = Σ_{i<H(v) + 1} D(H(v), f(v, x), i) * 2 ^ i",
				By(inV, anyWidth, bounded.At(v, x), digits.At(width)))
			a.Show(
				"the chosen digits are signed and expand f(v, x) in the reals",
				SplitConj(
					Case(
						"every digit is −1, 0 or 1",
						By(expansion)),
					Case(
						"the real value of f(v, x) is the sum of its digits at the weights 2^i",
						By(
							expansion,
							At(
								binaryExpansionInReals,
								width,
								value,
								a.TermAs[Fun[Nat, Int]]("λi:num. D(H(v), f(v, x), i)"))))))
		})

	// A product over V of finite sums, one sum of signed digits per vertex,
	// is the sum over the choices of one digit position per vertex.
	distributeVertexDigitExpansions := ctx.Lemma(Statement{
		Binders: "∀V:set(num). ∀S:set(A). ∀H:(num → num). ∀f:(num → A → int). ∀d:(num → A → num → int).",
		Hypotheses: []string{
			"finite(V)",
			"finite(S)",
			"∀v:num. ∀a:A. " +
				"    v ∈ V ∧ a ∈ S ⇒ " +
				"    real_of_int(f(v, a)) = Σ_{i<H(v) + 1} real_zpow(&2, i) * real_of_int(d(v, a, i))",
		},
		Conclusion: "Σ_{a∈S} real_of_int(Π_{v∈V} f(v, a)) = " +
			"Σ_{b∈«digit assignments»} real_zpow(&2, sum(V, b)) * real_of_int(Σ_{a∈S} Π_{v∈V} d(v, a, b(v)))",
	},
		func(
			arg *Argument,
			V *Expr[Set[Nat]],
			S *Expr[Set[A]],
			H *Arrow[Nat, Nat],
			f *Arrow2[Nat, A, Int],
			d *Expr[Fun3[Nat, A, Nat, Int]],
			finiteV, finiteS, expansions Fact,
		) {
			ranges := arg.TermAs[Fun2[Nat, Nat, Bool]]("λv:num. {j:num | j < H(v) + 1}")
			assignments := arg.TermAs[Set[Fun[Nat, Nat]]]("«digit assignments»")
			finiteRanges := arg.Have(
				"each vertex has finitely many digit positions",
				"∀v:num. v ∈ V ⇒ finite({j:num | j < H(v) + 1})",
				Derive(func(sub *Argument) {
					sub.FixAs[Nat]("v")
					sub.Assume()
					sub.Show(
						"the positions below H(v) + 1",
						By(num_segment.FiniteBelowStrict))
				}))
			finiteAssignments := arg.Have(
				"so there are finitely many digit assignments",
				"finite(«digit assignments»)",
				By(
					finiteV,
					finiteRanges,
					At(
						indexed_functions.IndexedFunctionsFinite.Inst(TypeBinder.BindA[Nat](), TypeBinder.BindI[Nat]()),
						V,
						arg.TermAs[Fun[Nat, Nat]]("λi:num. 0"),
						ranges)))
			perPoint := arg.Have(
				"at each a ∈ S the product of the vertex expansions distributes over the digit assignments",
				Statement{
					Binders: "∀a:A.",
					Hypotheses: []string{
						"a ∈ S",
					},
					Conclusion: "real_of_int(Π_{v∈V} f(v, a)) = " +
						"Σ_{b∈«digit assignments»} Π_{v∈V} real_zpow(&2, b(v)) * real_of_int(d(v, a, b(v)))",
				},
				Derive(func(sub *Argument) {
					sub.FixAs[A]("a")
					inS := sub.Assume()
					bridge := sub.Have(
						"the real image of the product is the product of the real images",
						"real_of_int(Π_{v∈V} f(v, a)) = Π_{v∈V} real_of_int(f(v, a))",
						By(
							finiteV,
							At(real_int_product.IntProductBridge.Inst[Nat](), V, sub.TermAs[Fun[Nat, Int]]("λv:num. f(v, a)"))))
					eachFactor := sub.Have(
						"each factor is its digit expansion",
						"∀v:num. v ∈ V ⇒ real_of_int(f(v, a)) = Σ_{i<H(v) + 1} real_zpow(&2, i) * real_of_int(d(v, a, i))",
						By(expansions, inS))
					factors := sub.Have(
						"so the product of the factors is the product of the expansions",
						"Π_{v∈V} real_of_int(f(v, a)) = Π_{v∈V} Σ_{i<H(v) + 1} real_zpow(&2, i) * real_of_int(d(v, a, i))",
						By(
							eachFactor,
							At(
								real_product.Congruence.Inst[Nat](),
								V,
								sub.TermAs[Fun[Nat, Real]]("λv:num. real_of_int(f(v, a))"),
								sub.TermAs[Fun[Nat, Real]]("λv:num. Σ_{i<H(v) + 1} real_zpow(&2, i) * real_of_int(d(v, a, i))"))))
					sub.Show(
						"a product of finite sums is the sum over the choices of one term from each",
						By(
							finiteV,
							finiteRanges,
							bridge,
							factors,
							At(
								real_product.IndexedProductsSum.Inst(TypeBinder.BindA[Nat](), TypeBinder.BindB[Nat]()),
								V,
								ranges,
								sub.TermAs[Fun[Nat, Nat]]("λi:num. 0"),
								sub.TermAs[Fun2[Nat, Nat, Real]]("λv:num. λi:num. real_zpow(&2, i) * real_of_int(d(v, a, i))"))))
				}))
			termwise := arg.Have(
				"summing over S",
				"Σ_{a∈S} real_of_int(Π_{v∈V} f(v, a)) = "+
					"Σ_{a∈S} Σ_{b∈«digit assignments»} Π_{v∈V} real_zpow(&2, b(v)) * real_of_int(d(v, a, b(v)))",
				By(
					perPoint,
					At(
						real_sum.Congruence.Inst[A](),
						S,
						arg.TermAs[Fun[A, Real]]("λa:A. real_of_int(Π_{v∈V} f(v, a))"),
						arg.TermAs[Fun[A, Real]](
							"λa:A. Σ_{b∈«digit assignments»} Π_{v∈V} real_zpow(&2, b(v)) * real_of_int(d(v, a, b(v)))"))))
			exchanged := arg.Have(
				"the two finite sums exchange",
				"Σ_{a∈S} (Σ_{b∈«digit assignments»} Π_{v∈V} real_zpow(&2, b(v)) * real_of_int(d(v, a, b(v)))) = "+
					"Σ_{b∈«digit assignments»} Σ_{a∈S} Π_{v∈V} real_zpow(&2, b(v)) * real_of_int(d(v, a, b(v)))",
				By(
					finiteS,
					finiteAssignments,
					At(
						real_sum.Swap.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[Fun[Nat, Nat]]()),
						S,
						assignments,
						arg.TermAs[Fun2[A, Fun[Nat, Nat], Real]](
							"λa:A. λb:(num → num). Π_{v∈V} real_zpow(&2, b(v)) * real_of_int(d(v, a, b(v)))"))))
			scaled := arg.Have(
				"for each assignment the powers of two combine and come out of the sum over S",
				Statement{
					Binders: "∀b:(num → num).",
					Hypotheses: []string{
						"b ∈ «digit assignments»",
					},
					Conclusion: "Σ_{a∈S} (Π_{v∈V} real_zpow(&2, b(v)) * real_of_int(d(v, a, b(v)))) = " +
						"real_zpow(&2, sum(V, b)) * real_of_int(Σ_{a∈S} Π_{v∈V} d(v, a, b(v)))",
				},
				Derive(func(sub *Argument) {
					assignment := sub.FixAs[Fun[Nat, Nat]]("b")
					sub.Assume()
					perTerm := sub.Have(
						"at each a ∈ S the powers of two combine and the integer product passes to the reals",
						Statement{
							Binders: "∀a:A.",
							Hypotheses: []string{
								"a ∈ S",
							},
							Conclusion: "Π_{v∈V} real_zpow(&2, b(v)) * real_of_int(d(v, a, b(v))) = " +
								"real_zpow(&2, sum(V, b)) * real_of_int(Π_{v∈V} d(v, a, b(v)))",
						},
						Derive(func(inner *Argument) {
							inner.FixAs[A]("a")
							inner.Assume()
							split := inner.Have(
								"a product of products is the product of the two products",
								"Π_{v∈V} real_zpow(&2, b(v)) * real_of_int(d(v, a, b(v))) = "+
									"(Π_{v∈V} real_zpow(&2, b(v))) * Π_{v∈V} real_of_int(d(v, a, b(v)))",
								By(
									finiteV,
									At(
										real_product.Pointwise.Inst[Nat](),
										V,
										inner.TermAs[Fun[Nat, Real]]("λv:num. real_zpow(&2, b(v))"),
										inner.TermAs[Fun[Nat, Real]]("λv:num. real_of_int(d(v, a, b(v)))"))))
							inner.Show(
								"the powers combine to 2^sum(V, b)",
								By(
									finiteV,
									split,
									At(DyadicProduct, V, assignment),
									At(
										real_int_product.IntProductBridge.Inst[Nat](),
										V,
										inner.TermAs[Fun[Nat, Int]]("λv:num. d(v, a, b(v))"))))
						}))
					summed := sub.Have(
						"so the sum over S is the sum of the scaled integer products",
						"Σ_{a∈S} (Π_{v∈V} real_zpow(&2, b(v)) * real_of_int(d(v, a, b(v)))) = "+
							"Σ_{a∈S} real_zpow(&2, sum(V, b)) * real_of_int(Π_{v∈V} d(v, a, b(v)))",
						By(
							perTerm,
							At(
								real_sum.Congruence.Inst[A](),
								S,
								sub.TermAs[Fun[A, Real]]("λa:A. Π_{v∈V} real_zpow(&2, b(v)) * real_of_int(d(v, a, b(v)))"),
								sub.TermAs[Fun[A, Real]]("λa:A. real_zpow(&2, sum(V, b)) * real_of_int(Π_{v∈V} d(v, a, b(v)))"))))
					sub.Show(
						"the common power of two comes out, and the integer sum passes to the reals",
						By(
							finiteS,
							summed,
							At(
								real_sum.ScalarLeft.Inst[A](),
								sub.TermAs[Real]("real_zpow(&2, sum(V, b))"),
								sub.TermAs[Fun[A, Real]]("λa:A. real_of_int(Π_{v∈V} d(v, a, b(v)))"),
								S),
							At(real_int.IntSumBridge.Inst[A](), S, sub.TermAs[Fun[A, Int]]("λa:A. Π_{v∈V} d(v, a, b(v))"))))
				}))
			arg.Show(
				"summing the scaled sums over the digit assignments",
				By(
					scaled,
					termwise,
					exchanged,
					At(
						real_sum.Congruence.Inst[Fun[Nat, Nat]](),
						assignments,
						arg.TermAs[Fun[Fun[Nat, Nat], Real]](
							"λb:(num → num). Σ_{a∈S} Π_{v∈V} real_zpow(&2, b(v)) * real_of_int(d(v, a, b(v)))"),
						arg.TermAs[Fun[Fun[Nat, Nat], Real]](
							"λb:(num → num). real_zpow(&2, sum(V, b)) * real_of_int(Σ_{a∈S} Π_{v∈V} d(v, a, b(v)))"))))
		})

	// The digit assignments within a total budget B of positions are
	// finitely many, at most (B + 1)^card(V), and each spends at most B.
	boundDigitAssignments := ctx.Lemma(Statement{
		Binders: "∀V:set(num). ∀H:(num → num). ∀B:num.",
		Hypotheses: []string{
			"finite(V)",
			"sum(V, H) ≤ B",
		},
		Conclusion: "finite(«digit assignments») ∧ " +
			"card(«digit assignments») ≤ (B + 1) ^ card(V) ∧ " +
			"(∀b:(num → num). b ∈ «digit assignments» ⇒ sum(V, b) ≤ B)",
	},
		func(a *Argument, V *Expr[Set[Nat]], H *Arrow[Nat, Nat], B *Expr[Nat], finiteV, budget Fact) {
			zero := a.TermAs[Fun[Nat, Nat]]("λi:num. 0")
			ranges := a.TermAs[Fun2[Nat, Nat, Bool]]("λv:num. {j:num | j < H(v) + 1}")
			finiteRanges := a.Have(
				"each vertex has finitely many digit positions",
				"∀v:num. v ∈ V ⇒ finite({j:num | j < H(v) + 1})",
				Derive(func(sub *Argument) {
					sub.FixAs[Nat]("v")
					sub.Assume()
					sub.Show(
						"the positions below H(v) + 1",
						By(num_segment.FiniteBelowStrict))
				}))
			a.Show(
				"the assignments are finitely many, at most (B + 1)^card(V), and each spends at most B",
				SplitConjAll(
					Case(
						"there are finitely many digit assignments",
						By(
							finiteV,
							finiteRanges,
							At(
								indexed_functions.IndexedFunctionsFinite.Inst(TypeBinder.BindA[Nat](), TypeBinder.BindI[Nat]()),
								V,
								zero,
								ranges))),
					Case(
						"there are at most (B + 1)^card(V) of them",
						Derive(func(sub *Argument) {
							size := sub.Have(
								"their number is the product of the numbers of positions",
								"has_size(«digit assignments», Π_{v∈V} card({j:num | j < H(v) + 1}))",
								By(
									finiteV,
									finiteRanges,
									At(
										nat_product.HasSizeIndexedFunctions.Inst(TypeBinder.BindA[Nat](), TypeBinder.BindI[Nat]()),
										V,
										zero,
										ranges)))
							rangeBound := sub.Have(
								"each vertex has at most B + 1 positions, H(v) being at most sum(V, H)",
								"∀v:num. v ∈ V ⇒ card({j:num | j < H(v) + 1}) ≤ B + 1",
								Derive(func(inner *Argument) {
									v := inner.FixAs[Nat]("v")
									inV := inner.Assume()
									inner.Show(
										"H(v) ≤ sum(V, H) ≤ B",
										ByArith(
											finiteV,
											budget,
											inV,
											At(nat_sum.TermLeSum.Inst[Nat](), H, V, v),
											At(num_segment.CardBelowStrict, inner.TermAs[Nat]("H(v) + 1"))))
								}))
							productBound := sub.Have(
								"so the product of the numbers of positions is at most (B + 1)^card(V)",
								"Π_{v∈V} card({j:num | j < H(v) + 1}) ≤ (B + 1) ^ card(V)",
								By(
									finiteV,
									rangeBound,
									At(
										nat_product.NatProductUpperBound.Inst[Nat](),
										V,
										sub.TermAs[Fun[Nat, Nat]]("λv:num. card({j:num | j < H(v) + 1})"),
										sub.TermAs[Nat]("B + 1"))))
							sub.Show(
								"which bounds the number of assignments",
								By(
									productBound,
									size,
									At(
										cardinality.HasSizeDef.Inst[Fun[Nat, Nat]](),
										sub.TermAs[Set[Fun[Nat, Nat]]]("«digit assignments»"),
										sub.TermAs[Nat]("Π_{v∈V} card({j:num | j < H(v) + 1})"))))
						})),
					Case(
						"each assignment spends at most B positions",
						Derive(func(sub *Argument) {
							b := sub.FixAs[Fun[Nat, Nat]]("b")
							assignment := sub.Assume()
							belowH := sub.Have(
								"each digit position is at most H(v)",
								"∀v:num. v ∈ V ⇒ b(v) ≤ H(v)",
								Derive(func(inner *Argument) {
									v := inner.FixAs[Nat]("v")
									inV := inner.Assume()
									position := inner.Have(
										"b(v) is a position below H(v) + 1",
										"b(v) ∈ {j:num | j < H(v) + 1}",
										By(
											assignment,
											inV,
											At(
												indexed_functions.IndexedFunctionsCoordinate.Inst(TypeBinder.BindA[Nat](), TypeBinder.BindI[Nat]()),
												V,
												zero,
												ranges,
												v,
												b)))
									below := inner.Have(
										"b(v) is below H(v) + 1",
										"b(v) < H(v) + 1",
										BySets(position))
									inner.Show(
										"so b(v) ≤ H(v)",
										ByArith(below))
								}))
							remainder := sub.Have(
								"each H(v) is b(v) plus what remains",
								"∀v:num. v ∈ V ⇒ b(v) + (H(v) - b(v)) = H(v)",
								Derive(func(inner *Argument) {
									v := inner.FixAs[Nat]("v")
									inV := inner.Assume()
									inner.Show(
										"as b(v) ≤ H(v)",
										ByArith(belowH.At(v), inV))
								}))
							split := sub.Have(
								"so sum(V, H) is sum(V, b) plus what remains",
								"sum(V, b) + (Σ_{v∈V} (H(v) - b(v))) = sum(V, H)",
								By(
									finiteV,
									remainder,
									At(nat_sum.Add.Inst[Nat](), b, sub.TermAs[Fun[Nat, Nat]]("λv:num. H(v) - b(v)"), V),
									At(
										nat_sum.Congruence.Inst[Nat](),
										V,
										H,
										sub.TermAs[Fun[Nat, Nat]]("λv:num. b(v) + (H(v) - b(v))"))))
							sub.Show(
								"hence sum(V, b) ≤ sum(V, H) ≤ B",
								ByArith(budget, split))
						}))))
		})

	// The real contraction of digit-expanded vertex weights is the sum, over
	// the digit assignments, of the power of two at the spent positions
	// times the contraction of the chosen digit tables.
	expandPortContractionIntoDigits := ctx.Lemma(Statement{
		Binders: "∀V:set(num). " +
			"∀σ:(prod(num, num) → prod(num, num)). " +
			"∀m:num. " +
			"∀H:(num → num). " +
			"∀f:(num → (num → num) → int). " +
			"∀d:(num → (num → num) → num → int). " +
			"∀x:(prod(num, num) → num).",
		Hypotheses: []string{
			"finite(V)",
			"∀v:num. ∀y:(num → num). " +
				"    v ∈ V ⇒ real_of_int(f(v, y)) = Σ_{i<H(v) + 1} real_zpow(&2, i) * real_of_int(d(v, y, i))",
		},
		Conclusion: "real_of_int(port_contract(V, σ, m, f, x)) = " +
			"Σ_{a∈«digit assignments»} real_zpow(&2, sum(V, a)) * " +
			"real_of_int(port_contract(V, σ, m, λv:num. λy:(num → num). d(v, y, a(v)), x))",
	},
		func(
			a *Argument,
			V *Expr[Set[Nat]],
			σ *Arrow[Prod[Nat, Nat], Prod[Nat, Nat]],
			m *Expr[Nat],
			H *Arrow[Nat, Nat],
			f *Arrow2[Nat, Fun[Nat, Nat], Int],
			d *Expr[Fun3[Nat, Fun[Nat, Nat], Nat, Int]],
			x *Arrow[Prod[Nat, Nat], Nat],
			finiteV, expansions Fact,
		) {
			states := a.TermAs[Set[Fun[Prod[Nat, Nat], Nat]]](
				"{y:prod(num, num) → num | " +
					"    y ∈ port_states(port_darts(V), m) ∧ " +
					"    (∀p:prod(num, num). p ∈ port_darts(V) ⇒ y(p) = y(σ(p)) ∧ (σ(p) = p ⇒ y(p) = x(p)))}")
			finiteDarts := a.Have(
				"V has finitely many darts",
				"finite(port_darts(V))",
				By(finiteV, At(port_map.PortDartsFinite, V)))
			finiteStates := a.Have(
				"so finitely many states",
				"finite(port_states(port_darts(V), m))",
				By(finiteDarts, At(PortStatesFinite, a.TermAs[Set[Prod[Nat, Nat]]]("port_darts(V)"), m)))
			inside := a.Have(
				"the compatible states are states",
				"{y:prod(num, num) → num | "+
					"    y ∈ port_states(port_darts(V), m) ∧ "+
					"    (∀p:prod(num, num). p ∈ port_darts(V) ⇒ y(p) = y(σ(p)) ∧ (σ(p) = p ⇒ y(p) = x(p)))} ⊆ "+
					"port_states(port_darts(V), m)",
				BySets())
			finiteCompatible := a.Have(
				"so they are finitely many",
				"finite({y:prod(num, num) → num | "+
					"        y ∈ port_states(port_darts(V), m) ∧ "+
					"        (∀p:prod(num, num). p ∈ port_darts(V) ⇒ y(p) = y(σ(p)) ∧ (σ(p) = p ⇒ y(p) = x(p)))})",
				By(
					finiteStates,
					inside,
					At(
						finite_set.FiniteSubset.Inst[Fun[Prod[Nat, Nat], Nat]](),
						states,
						a.TermAs[Set[Fun[Prod[Nat, Nat], Nat]]]("port_states(port_darts(V), m)"))))
			weights := a.Have(
				"at a vertex of V the weight of a compatible state is the digit expansion at its labels",
				Statement{
					Binders: "∀v:num. ∀y:(prod(num, num) → num).",
					Hypotheses: []string{
						"v ∈ V",
						"y ∈ " +
							"{y:prod(num, num) → num | " +
							"    y ∈ port_states(port_darts(V), m) ∧ " +
							"    (∀p:prod(num, num). p ∈ port_darts(V) ⇒ y(p) = y(σ(p)) ∧ (σ(p) = p ⇒ y(p) = x(p)))}",
					},
					Conclusion: "real_of_int(f(v, λi:num. COND(i < 4, y((v, i)), 0))) = " +
						"Σ_{i<H(v) + 1} real_zpow(&2, i) * real_of_int(d(v, λi:num. COND(i < 4, y((v, i)), 0), i))",
				},
				Derive(func(sub *Argument) {
					v := sub.FixAs[Nat]("v")
					sub.FixAs[Fun[Prod[Nat, Nat], Nat]]("y")
					located := sub.Assume()
					sub.Show(
						"the expansion of the weights at v, read at the labels of y",
						By(located, expansions.At(v, sub.TermAs[Fun[Nat, Nat]]("λi:num. COND(i < 4, y((v, i)), 0)"))))
				}))
			distributed := a.Have(
				"over the compatible states the digit expansions distribute over the assignments",
				"Σ_{y∈{y:prod(num, num) → num | y ∈ port_states(port_darts(V), m) ∧ (∀p:prod(num, num). p ∈ port_darts(V) ⇒ y(p) = y(σ(p)) ∧ (σ(p) = p ⇒ y(p) = x(p)))}} real_of_int(Π_{v∈V} f(v, λi:num. COND(i < 4, y((v, i)), 0))) = "+
					"Σ_{a∈«digit assignments»} real_zpow(&2, sum(V, a)) * "+
					"real_of_int( "+
					"    Σ_{y∈{y:prod(num, num) → num | y ∈ port_states(port_darts(V), m) ∧ (∀p:prod(num, num). p ∈ port_darts(V) ⇒ y(p) = y(σ(p)) ∧ (σ(p) = p ⇒ y(p) = x(p)))}} Π_{v∈V} d(v, λi:num. COND(i < 4, y((v, i)), 0), a(v)))",
				By(
					finiteV,
					finiteCompatible,
					weights,
					At(
						ctx.AtTypeVars(distributeVertexDigitExpansions, TypeBinder.BindA[Fun[Prod[Nat, Nat], Nat]]()),
						V,
						states,
						H,
						a.TermAs[Fun2[Nat, Fun[Prod[Nat, Nat], Nat], Int]](
							"λv:num. λy:(prod(num, num) → num). f(v, λi:num. COND(i < 4, y((v, i)), 0))"),
						a.TermAs[Fun3[Nat, Fun[Prod[Nat, Nat], Nat], Nat, Int]](
							"λv:num. λy:(prod(num, num) → num). λi:num. d(v, λj:num. COND(j < 4, y((v, j)), 0), i)"))))
			realContraction := a.Have(
				"in the reals the contraction sums the real weight products over the compatible states",
				"real_of_int(port_contract(V, σ, m, f, x)) = "+
					"Σ_{y∈{y:prod(num, num) → num | y ∈ port_states(port_darts(V), m) ∧ (∀p:prod(num, num). p ∈ port_darts(V) ⇒ y(p) = y(σ(p)) ∧ (σ(p) = p ⇒ y(p) = x(p)))}} real_of_int(Π_{v∈V} f(v, λi:num. COND(i < 4, y((v, i)), 0)))",
				By(
					finiteCompatible,
					At(port_map.PortContractDef, V, σ, m, f, x),
					At(
						real_int.IntSumBridge.Inst[Fun[Prod[Nat, Nat], Nat]](),
						states,
						a.TermAs[Fun[Fun[Prod[Nat, Nat], Nat], Int]](
							"λy:(prod(num, num) → num). Π_{v∈V} f(v, λi:num. COND(i < 4, y((v, i)), 0))"))))
			digitContractions := a.Have(
				"for each assignment the sum of the digit products is the contraction of the digit tables",
				Statement{
					Binders: "∀a:(num → num).",
					Hypotheses: []string{
						"a ∈ «digit assignments»",
					},
					Conclusion: "real_zpow(&2, sum(V, a)) * " +
						"real_of_int( " +
						"    Σ_{y∈{y:prod(num, num) → num | y ∈ port_states(port_darts(V), m) ∧ (∀p:prod(num, num). p ∈ port_darts(V) ⇒ y(p) = y(σ(p)) ∧ (σ(p) = p ⇒ y(p) = x(p)))}} Π_{v∈V} d(v, λi:num. COND(i < 4, y((v, i)), 0), a(v))) = " +
						"real_zpow(&2, sum(V, a)) * " +
						"real_of_int(port_contract(V, σ, m, λv:num. λy:(num → num). d(v, y, a(v)), x))",
				},
				Derive(func(sub *Argument) {
					sub.FixAs[Fun[Nat, Nat]]("a")
					sub.Assume()
					sub.Show(
						"by the definition of the contraction",
						By(At(
							port_map.PortContractDef,
							V,
							σ,
							m,
							sub.TermAs[Fun2[Nat, Fun[Nat, Nat], Int]]("λv:num. λy:(num → num). d(v, y, a(v))"),
							x)))
				}))
			a.Show(
				"summing over the assignments",
				By(
					digitContractions,
					realContraction,
					distributed,
					At(
						real_sum.Congruence.Inst[Fun[Nat, Nat]](),
						a.TermAs[Set[Fun[Nat, Nat]]]("«digit assignments»"),
						a.TermAs[Fun[Fun[Nat, Nat], Real]](
							"λa:(num → num). "+
								"    real_zpow(&2, sum(V, a)) * "+
								"    real_of_int( "+
								"        Σ_{y∈{y:prod(num, num) → num | y ∈ port_states(port_darts(V), m) ∧ (∀p:prod(num, num). p ∈ port_darts(V) ⇒ y(p) = y(σ(p)) ∧ (σ(p) = p ⇒ y(p) = x(p)))}} Π_{v∈V} d(v, λi:num. COND(i < 4, y((v, i)), 0), a(v)))"),
						a.TermAs[Fun[Fun[Nat, Nat], Real]](
							"λa:(num → num). "+
								"    real_zpow(&2, sum(V, a)) * "+
								"    real_of_int(port_contract(V, σ, m, λv:num. λy:(num → num). d(v, y, a(v)), x))"))))
		})

	// A disk whose weights are signed digits is a bounded piece, the
	// digits being at most 2^h in absolute value for every h.
	boundedPieceFromSignedDigits := ctx.Lemma(Statement{
		Binders: "∀V:set(num). " +
			"∀σ:(prod(num, num) → prod(num, num)). " +
			"∀s w h:num. " +
			"∀b:(num → prod(num, num)). " +
			"∀f:(num → (num → num) → int).",
		Hypotheses: []string{
			"port_map_on(V, σ)",
			"card(V) ≤ 3 * s",
			"injective_on({i:num | i < s}, b)",
			"port_boundary(s, b) ⊆ port_open(V, σ)",
			"port_disk(V, σ, s, b)",
			"∀v:num. ∀x:(num → num). v ∈ V ⇒ |f(v, x)| ≤ 1",
		},
		Conclusion: "disk_bounded_piece(s, " +
			"    w, " +
			"    h, " +
			"    λx:(num → num). " +
			"        COND(∀i:num. i < s ⇒ x(i) < 2 ^ w, disk_boundary_value(V, σ, s, b, h, f, x), 0))",
	},
		func(
			a *Argument,
			V *Expr[Set[Nat]],
			σ *Arrow[Prod[Nat, Nat], Prod[Nat, Nat]],
			s, w, h *Expr[Nat],
			b *Arrow[Nat, Prod[Nat, Nat]],
			f *Arrow2[Nat, Fun[Nat, Nat], Int],
			portMap, small, injective, open, disk, signed Fact,
		) {
			weightBound := a.Have(
				"a weight of absolute value at most 1 is at most 2^h",
				"∀v:num. ∀x:(num → num). v ∈ V ⇒ |f(v, x)| ≤ int_of_num(2 ^ h)",
				Derive(func(sub *Argument) {
					v := sub.FixAs[Nat]("v")
					x := sub.FixAs[Fun[Nat, Nat]]("x")
					inV := sub.Assume()
					sub.Show(
						"since 1 ≤ 2^h",
						ByArith(
							signed.At(v, x),
							inV,
							At(nat_order.PowPositive, sub.TermAs[Nat]("2"), h),
							At(int_embed.OfNumLe, sub.TermAs[Nat]("1"), sub.TermAs[Nat]("2 ^ h"))))
				}))
			a.Show(
				"the disk's own map, boundary and weights witness a bounded piece",
				Unfold(DiskBoundedPieceDef),
				Witness(V),
				Witness(σ),
				Witness(b),
				Witness(f),
				By(portMap, small, injective, open, disk, weightBound))
		})

	// A common power 2^K comes out of a dyadic sum, each exponent lowered by K.
	factorCommonDyadicScale := ctx.Lemma("∀T:set(A). ∀J:(A → num). ∀f:(A → int). ∀K:num. "+
		"    Σ_{a∈T} real_zpow(&2, J(a)) * real_of_int(f(a)) = "+
		"    &2 ^ K * Σ_{a∈T} real_zpow(&2, &J(a) - K) * real_of_int(f(a))",
		func(arg *Argument, T *Expr[Set[A]], J *Arrow[A, Nat], f *Arrow[A, Int], K *Expr[Nat]) {
			two := arg.TermAs[Real]("&2")
			termwise := arg.Have(
				"each term is 2^K times its rescaled term",
				Statement{
					Binders: "∀a:A.",
					Hypotheses: []string{
						"a ∈ T",
					},
					Conclusion: "real_zpow(&2, J(a)) * real_of_int(f(a)) = " +
						"&2 ^ K * (real_zpow(&2, &J(a) - K) * real_of_int(f(a)))",
				},
				Derive(func(sub *Argument) {
					sub.FixAs[A]("a")
					sub.Assume()
					sub.Show(
						"2^J(a) is 2^K times 2^(J(a) − K)",
						ByArith(
							At(real_zpow.ZpowOfNum, two, K),
							At(real_zpow.ZpowAdd, two, sub.TermAs[Int]("K"), sub.TermAs[Int]("&J(a) - K"))))
				}))
			arg.Show(
				"so 2^K comes out of the sum",
				By(
					termwise,
					At(
						real_sum.ScalarLeft.Inst[A](),
						arg.TermAs[Real]("&2 ^ K"),
						arg.TermAs[Fun[A, Real]]("λa:A. real_zpow(&2, &J(a) - K) * real_of_int(f(a))"),
						T),
					At(
						real_sum.Congruence.Inst[A](),
						T,
						arg.TermAs[Fun[A, Real]]("λa:A. real_zpow(&2, J(a)) * real_of_int(f(a))"),
						arg.TermAs[Fun[A, Real]]("λa:A. &2 ^ K * (real_zpow(&2, &J(a) - K) * real_of_int(f(a)))"))))
		})

	// A finite family of weighted disk terms is listed by the indices below
	// its cardinality, each listed term keeping its property and exponent bound.
	enumerateDiskTerms := ctx.Lemma(Statement{
		Binders: "∀T:set(A). ∀P:(A → bool). ∀F:(A → (num → num) → int). ∀e:(A → int). ∀L:num.",
		Hypotheses: []string{
			"finite(T)",
			"∀a:A. a ∈ T ⇒ P(a) ∧ |e(a)| ≤ L",
		},
		Conclusion: "∃G:(num → (num → num) → int). ∃q:(num → int). " +
			"    (∀i:num. i < card(T) ⇒ (∃a:A. a ∈ T ∧ P(a) ∧ G(i) = F(a) ∧ q(i) = e(a)) ∧ |q(i)| ≤ L) ∧ " +
			"    (∀x:(num → num). " +
			"        Σ_{a∈T} real_zpow(&2, e(a)) * real_of_int(F(a, x)) = " +
			"        Σ_{i<card(T)} real_zpow(&2, q(i)) * real_of_int(G(i, x)))",
	}, func(
		arg *Argument,
		T *Expr[Set[A]],
		P *Arrow[A, Bool],
		F *Arrow2[A, Fun[Nat, Nat], Int],
		e *Arrow[A, Int],
		L *Expr[Nat],
		finiteT, admissible Fact,
	) {
		count := arg.TermAs[Nat]("card(T)")
		indices := arg.TermAs[Set[Nat]]("{i:num | i < card(T)}")
		index, enumeration := arg.Obtain(
			"enumerate T by the indices below its cardinality",
			"∃index:(num → A). "+
				"    (∀i:num. i ∈ {j:num | j < card(T)} ⇒ index(i) ∈ T) ∧ "+
				"    (∀t:A. t ∈ T ⇒ ∃i:num. i ∈ {j:num | j < card(T)} ∧ index(i) = t) ∧ "+
				"    injective_on({i:num | i < card(T)}, index)",
			By(
				finiteT,
				At(cardinality.CardEqBijection.Inst(TypeBinder.BindA[Nat](), TypeBinder.BindB[A]()), indices, T),
				At(num_segment.FiniteBelowStrict, count),
				At(num_segment.CardBelowStrict, count)))
		parts := arg.Conjuncts(
			enumeration,
			"every index selects a term of T",
			"every term of T has an index",
			"distinct indices select distinct terms")
		selects, covers, distinct := parts[0], parts[1], parts[2]
		onto := arg.Have(
			"the enumeration covers T",
			"image(index, {i:num | i < card(T)}) = T",
			BySets(
				selects,
				covers,
				At(set_basic.Extension.Inst[A](),
					arg.TermAs[Set[A]]("image(index, {i:num | i < card(T)})"), T)))
		entries := arg.Have(
			"each listed term inherits the property and the exponent bound",
			Statement{
				Binders: "∀i:num.",
				Hypotheses: []string{
					"i < card(T)",
				},
				Conclusion: "(∃a:A. a ∈ T ∧ P(a) ∧ F(index(i)) = F(a) ∧ e(index(i)) = e(a)) ∧ |e(index(i))| ≤ L",
			},
			Derive(func(b *Argument) {
				i := b.FixAs[Nat]("i")
				below := b.Assume()
				inRange := b.Have(
					"i is an index of the enumeration",
					"i ∈ {j:num | j < card(T)}",
					BySets(below))
				term := b.TermAs[A]("index(i)")
				member := b.Have(
					"the listed term lies in T",
					"index(i) ∈ T",
					By(inRange, selects.At(i)))
				bounded := b.Have(
					"so it has the property and the exponent bound",
					"P(index(i)) ∧ |e(index(i))| ≤ L",
					By(member, admissible.At(term)))
				realized := b.Have(
					"the listed term is a term of T with its own table and exponent",
					"∃a:A. a ∈ T ∧ P(a) ∧ F(index(i)) = F(a) ∧ e(index(i)) = e(a)",
					Witness(term),
					By(member, bounded))
				b.Show(
					"so the listed entry is admissible",
					By(realized, bounded))
			}))
		sums := arg.Have(
			"the enumeration reindexes the weighted sum",
			"∀x:(num → num). "+
				"    Σ_{a∈T} real_zpow(&2, e(a)) * real_of_int(F(a, x)) = "+
				"    Σ_{i<card(T)} real_zpow(&2, e(index(i))) * real_of_int(F(index(i), x))",
			Derive(func(b *Argument) {
				b.FixAs[Fun[Nat, Nat]]("x")
				weight := b.TermAs[Fun[A, Real]]("λa:A. real_zpow(&2, e(a)) * real_of_int(F(a, x))")
				b.Show(
					"a sum over the image of an injective map is the sum of the composite",
					By(
						onto,
						distinct,
						At(real_sum.Image.Inst(TypeBinder.BindA[Nat](), TypeBinder.BindB[A]()), indices, index, weight),
						At(
							functions.ComposeApply.Inst(
								TypeBinder.BindA[Nat](), TypeBinder.BindB[A](), TypeBinder.BindC[Real]()),
							weight,
							index)))
			}))
		arg.Take(arg.TermAs[Fun2[Nat, Fun[Nat, Nat], Int]]("λi:num. F(index(i))"))
		arg.Take(arg.TermAs[Fun[Nat, Int]]("λi:num. e(index(i))"))
		arg.Show(
			"the listed tables and exponents realize the sum",
			By(entries, sums))
	})

	// Expanding each vertex table into signed binary digits expands the
	// boundary value into a sum over the digit assignments, weighted by the
	// powers of two the chosen digits carry.
	expandDiskIntoDigitTables := ctx.Lemma(Statement{
		Binders: "∀V:set(num). " +
			"∀σ:(prod(num, num) → prod(num, num)). " +
			"∀s h:num. " +
			"∀b:(num → prod(num, num)). " +
			"∀H:(num → num). " +
			"∀f:(num → (num → num) → int).",
		Hypotheses: []string{
			"finite(V)",
			"∀v:num. ∀y:(num → num). v ∈ V ⇒ |f(v, y)| ≤ 2 ^ H(v)",
		},
		Conclusion: "∃d:(num → (num → num) → num → int). " +
			"    (∀v:num. ∀y:(num → num). ∀i:num. v ∈ V ⇒ |d(v, y, i)| ≤ 1) ∧ " +
			"    (∀x:(num → num). " +
			"        real_of_int(disk_boundary_value(V, σ, s, b, h, f, x)) = " +
			"        Σ_{a∈«digit assignments»} real_zpow(&2, sum(V, a)) * " +
			"        real_of_int( " +
			"            disk_boundary_value(V, σ, s, b, h, λv:num. λy:(num → num). d(v, y, a(v)), x)))",
	},
		func(
			arg *Argument,
			V *Expr[Set[Nat]],
			σ *Arrow[Prod[Nat, Nat], Prod[Nat, Nat]],
			s, h *Expr[Nat],
			b *Arrow[Nat, Prod[Nat, Nat]],
			H *Arrow[Nat, Nat],
			f *Arrow2[Nat, Fun[Nat, Nat], Int],
			finiteV, bounded Fact,
		) {
			d, digits := arg.Obtain(
				"choose signed binary digits of every vertex table",
				"∃d:(num → (num → num) → num → int). ∀v:num. ∀x:(num → num). "+
					"    v ∈ V ⇒ "+
					"    (∀i:num. |d(v, x, i)| ≤ 1) ∧ "+
					"    real_of_int(f(v, x)) = Σ_{i<H(v) + 1} real_zpow(&2, i) * real_of_int(d(v, x, i))",
				By(bounded, At(chooseLocalDigitTables, V, H, f)))
			arg.Take(d)
			arg.Show(
				"the digits are signs, and the digit expansions of the tables expand the contraction",
				SplitConj(
					Case(
						"every digit is at most 1 in absolute value",
						By(digits)),
					Case(
						"at every boundary word the contraction expands over the digit assignments",
						Derive(func(sub *Argument) {
							sub.FixAs[Fun[Nat, Nat]]("x")
							sub.Show(
								"expand the contraction at the labels the word puts on the boundary",
								Unfold(DiskBoundaryValueDef),
								By(
									finiteV,
									digits,
									At(
										expandPortContractionIntoDigits,
										V,
										σ,
										sub.TermAs[Nat]("2 ^ h"),
										H,
										f,
										d,
										sub.TermAs[Fun[Prod[Nat, Nat], Nat]]("λp:prod(num, num). sum({i:num | i < s ∧ b(i) = p}, x)"))))
						}))))
		})

	return ctx.Theorem(headline, func(
		arg *Argument,
		V *Expr[Set[Nat]],
		σ *Arrow[Prod[Nat, Nat], Prod[Nat, Nat]],
		s, w, h *Expr[Nat],
		b *Arrow[Nat, Prod[Nat, Nat]],
		H *Arrow[Nat, Nat],
		f *Arrow2[Nat, Fun[Nat, Nat], Int],
		B, K, L *Expr[Nat],
		R *Arrow[Fun[Nat, Nat], Real],
		finiteV, portMap, small, injective, open, disk, budget, shiftBelow, budgetCover, bounded, scaled Fact,
	) {
		assignments := arg.TermAs[Set[Fun[Nat, Nat]]]("«digit assignments»")
		_, expansion := arg.Obtain(
			"expand the vertex tables into signed digits",
			"∃d:(num → (num → num) → num → int). "+
				"    (∀v:num. ∀y:(num → num). ∀i:num. v ∈ V ⇒ |d(v, y, i)| ≤ 1) ∧ "+
				"    (∀x:(num → num). "+
				"        real_of_int(disk_boundary_value(V, σ, s, b, h, f, x)) = "+
				"        Σ_{a∈«digit assignments»} real_zpow(&2, sum(V, a)) * real_of_int(«digit term»(d, a, x)))",
			By(finiteV, bounded, At(expandDiskIntoDigitTables, V, σ, s, h, b, H, f)))
		digits := arg.Conjuncts(
			expansion,
			"every digit is at most 1 in absolute value",
			"the boundary value expands over the digit assignments")
		counted := arg.Conjuncts(
			GroupPremises(finiteV, budget, At(boundDigitAssignments, V, H, B)),
			"there are finitely many digit assignments",
			"at most (B + 1)^card(V) of them",
			"each of total at most B")
		exponents := arg.Have(
			"shifted down by K, the total of each digit assignment is at most L in absolute value",
			"∀a:(num → num). a ∈ «digit assignments» ⇒ |int_of_num(sum(V, a)) - K| ≤ L",
			Derive(func(sub *Argument) {
				a := sub.FixAs[Fun[Nat, Nat]]("a")
				member := sub.Assume()
				sub.Show(
					"the total lies between 0 and B ≤ K + L, and K ≤ L",
					ByArith(counted[2].At(a), member, budgetCover, shiftBelow))
			}))
		pieces := arg.Have(
			"each digit assignment gives a bounded piece",
			"∀a:(num → num). a ∈ «digit assignments» ⇒ disk_bounded_piece(s, w, h, «piece»(d, a))",
			Derive(func(sub *Argument) {
				sub.FixAs[Fun[Nat, Nat]]("a")
				sub.Assume()
				signs := sub.Have(
					"its digit tables are signs",
					"∀v:num. ∀y:(num → num). v ∈ V ⇒ |d(v, y, a(v))| ≤ 1",
					Derive(func(c *Argument) {
						v := c.FixAs[Nat]("v")
						y := c.FixAs[Fun[Nat, Nat]]("y")
						vertex := c.Assume()
						c.Show(
							"a digit is at most 1 in absolute value",
							By(vertex, digits[0].At(v, y, c.TermAs[Nat]("a(v)"))))
					}))
				sub.Show(
					"a disk whose tables are signs gives a bounded piece",
					By(
						signs,
						small,
						injective,
						portMap,
						open,
						disk,
						At(
							boundedPieceFromSignedDigits,
							V,
							σ,
							s,
							w,
							h,
							b,
							sub.TermAs[Fun2[Nat, Fun[Nat, Nat], Int]]("λv:num. λy:(num → num). d(v, y, a(v))"))))
			}))
		G, q, listing := arg.Obtain2(
			"list the pieces and their shifted exponents by the indices below the number of digit assignments",
			"∃G:(num → (num → num) → int). ∃q:(num → int). "+
				"    (∀i:num. "+
				"        i < card(«digit assignments») ⇒ "+
				"        (∃a:(num → num). "+
				"            a ∈ «digit assignments» ∧ "+
				"            disk_bounded_piece(s, w, h, «piece»(d, a)) ∧ "+
				"            G(i) = «piece»(d, a) ∧ "+
				"            q(i) = &sum(V, a) - K) ∧ "+
				"        |q(i)| ≤ L) ∧ "+
				"    (∀x:(num → num). "+
				"        Σ_{a∈«digit assignments»} real_zpow(&2, &sum(V, a) - K) * "+
				"        real_of_int(«piece»(d, a, x)) = "+
				"        Σ_{i<card(«digit assignments»)} real_zpow(&2, q(i)) * real_of_int(G(i, x)))",
			By(
				counted[0],
				exponents,
				pieces,
				At(
					ctx.AtTypeVars(enumerateDiskTerms, TypeBinder.BindA[Fun[Nat, Nat]]()),
					assignments,
					arg.TermAs[Set[Fun[Nat, Nat]]]("λa:(num → num). disk_bounded_piece(s, w, h, «piece»(d, a))"),
					arg.TermAs[Fun2[Fun[Nat, Nat], Fun[Nat, Nat], Int]]("λa:(num → num). «piece»(d, a)"),
					arg.TermAs[Fun[Fun[Nat, Nat], Int]]("λa:(num → num). &sum(V, a) - K"),
					L)))
		listed := arg.Conjuncts(
			listing,
			"each listed piece comes from a digit assignment, with its exponent at most L",
			"the list realizes the sum of the pieces")
		realized := arg.Have(
			"at the boundary words below 2^w, R is the listed sum",
			Statement{
				Binders: "∀x:(num → num).",
				Hypotheses: []string{
					"∀i:num. i < s ⇒ x(i) < 2 ^ w",
				},
				Conclusion: "R(x) = Σ_{i<card(«digit assignments»)} real_zpow(&2, q(i)) * real_of_int(G(i, x))",
			},
			Derive(func(sub *Argument) {
				x := sub.FixAs[Fun[Nat, Nat]]("x")
				admissible := sub.Assume()
				atPieces := sub.Have(
					"at such a word each digit term is its piece",
					Statement{
						Binders: "∀a:(num → num).",
						Hypotheses: []string{
							"a ∈ «digit assignments»",
						},
						Conclusion: "real_zpow(&2, &sum(V, a) - K) * real_of_int(«digit term»(d, a, x)) = " +
							"real_zpow(&2, &sum(V, a) - K) * real_of_int(«piece»(d, a, x))",
					},
					Derive(func(c *Argument) {
						c.FixAs[Fun[Nat, Nat]]("a")
						c.Assume()
						c.Show(
							"the word is below 2^w",
							By(admissible))
					}))
				piecesSum := sub.Have(
					"so the digit expansion is the sum of the pieces",
					"Σ_{a∈«digit assignments»} real_zpow(&2, &sum(V, a) - K) * real_of_int(«digit term»(d, a, x)) = "+
						"Σ_{a∈«digit assignments»} real_zpow(&2, &sum(V, a) - K) * real_of_int(«piece»(d, a, x))",
					By(
						atPieces,
						real_sum.Congruence.At(
							assignments,
							sub.TermAs[Fun[Fun[Nat, Nat], Real]](
								"λa:(num → num). real_zpow(&2, &sum(V, a) - K) * real_of_int(«digit term»(d, a, x))"),
							sub.TermAs[Fun[Fun[Nat, Nat], Real]](
								"λa:(num → num). real_zpow(&2, &sum(V, a) - K) * real_of_int(«piece»(d, a, x))"))))
				shifted := sub.Have(
					"factoring 2^K out of the digit expansion lowers each exponent by K",
					"real_of_int(disk_boundary_value(V, σ, s, b, h, f, x)) = "+
						"&2 ^ K * "+
						"Σ_{a∈«digit assignments»} real_zpow(&2, &sum(V, a) - K) * "+
						"real_of_int(«digit term»(d, a, x))",
					By(
						digits[1].At(x),
						At(
							ctx.AtTypeVars(factorCommonDyadicScale, TypeBinder.BindA[Fun[Nat, Nat]]()),
							assignments,
							sub.TermAs[Fun[Fun[Nat, Nat], Nat]]("λa:(num → num). sum(V, a)"),
							sub.TermAs[Fun[Fun[Nat, Nat], Int]]("λa:(num → num). «digit term»(d, a, x)"),
							K)))
				doubled := sub.Have(
					"so 2^K · R(x) is 2^K times the sum of the pieces",
					"&2 ^ K * R(x) = "+
						"&2 ^ K * Σ_{a∈«digit assignments»} real_zpow(&2, &sum(V, a) - K) * real_of_int(«piece»(d, a, x))",
					By(admissible, scaled.At(x), shifted, piecesSum))
				cancelled := sub.Have(
					"2^K is positive, so it cancels",
					"R(x) = Σ_{a∈«digit assignments»} real_zpow(&2, &sum(V, a) - K) * real_of_int(«piece»(d, a, x))",
					ByArith(doubled, real_pow.PowPos.At(sub.TermAs[Real]("&2"), K)))
				sub.Show(
					"and the list realizes the sum of the pieces",
					By(cancelled, listed[1].At(x)))
			}))
		entries := arg.Have(
			"each listed piece is bounded, with its exponent at most L in absolute value",
			"∀i:num. i < card(«digit assignments») ⇒ disk_bounded_piece(s, w, h, G(i)) ∧ |q(i)| ≤ L",
			Derive(func(sub *Argument) {
				i := sub.FixAs[Nat]("i")
				inList := sub.Assume()
				entry := sub.Conjuncts(
					GroupPremises(inList, listed[0].At(i)),
					"the entry is the piece of a digit assignment",
					"its exponent is at most L")
				_, source := sub.Unpack(entry[0], "a")
				sub.Show(
					"the piece of a digit assignment is bounded",
					By(source, entry[1]))
			}))
		arg.Take(arg.TermAs[Nat]("card(«digit assignments»)"))
		arg.Take(G)
		arg.Take(q)
		arg.Show(
			"the list has at most (B + 1)^card(V) entries",
			By(counted[1], entries, realized))
	})
}

// DiskDigitPieces — a function of the first s letters of a word, at most 2^B in size on the words
// below 2^w, is a sum of B + 1 pieces weighted by the powers of two: its signed digits, chosen
// once for every integer (SignedDigitChoice), each read at the word as a table piece
// (DiskTablePiece).
var DiskDigitPieces = diskDigitPiecesThm{family.Add(registry.ProofEntry{
	Name: "DiskDigitPieces",
	Key:  "prop_862ec1fc3fe2ff25",
	Build: family.Theorem(Statement{
		Binders: "∀s w h B:num. ∀Q:((num → num) → int).",
		Hypotheses: []string{
			"0 < s",
			"s * w ≤ h",
			"∀x y:(num → num). (∀i:num. i < s ⇒ x(i) = y(i)) ⇒ Q(x) = Q(y)",
			"∀x:(num → num). (∀i:num. i < s ⇒ x(i) < 2 ^ w) ⇒ |Q(x)| ≤ 2 ^ B",
		},
		Conclusion: "∃D:(num → (num → num) → int). " +
			"    (∀k:num. disk_bounded_piece(s, w, h, D(k))) ∧ " +
			"    (∀x:(num → num). (∀i:num. i < s ⇒ x(i) < 2 ^ w) ⇒ Q(x) = Σ_{k<B + 1} D(k, x) * 2 ^ k)",
	},
		func(
			a *Argument,
			s, w, h, B *Expr[Nat],
			Q *Arrow[Fun[Nat, Nat], Int],
			positive, budget, local, bounded Fact,
		) {
			_, chosen := a.UnpackAs[Fun2[Int, Nat, Int]](SignedDigitChoice.At(B), "g")
			digits := a.Conjuncts(
				chosen,
				"every digit is at most 1 in size",
				"up to 2^B the digits expand the integer")
			a.Take(a.TermAs[Fun2[Nat, Fun[Nat, Nat], Int]](
				"λk:num. λx:(num → num). " +
					"    COND(∀i:num. i < s ⇒ x(i) < 2 ^ w, g(Q(λi:num. COND(i < s, x(i), 0)), k), 0)"))
			a.Show(
				"the k-th digit of Q, read at the word as a table piece, is the k-th piece",
				SplitConj(
					Case(
						"a digit table is bounded by 1 ≤ 2^h, so it is a piece",
						Derive(func(b *Argument) {
							k := b.FixAs[Nat]("k")
							table := b.Have(
								"the k-th digit table is bounded by 2^h",
								"∀y:(num → num). |g(Q(y), k)| ≤ 2 ^ h",
								Derive(func(c *Argument) {
									y := c.FixAs[Fun[Nat, Nat]]("y")
									c.Show(
										"a digit is at most 1 in size, and 2^h is at least 1",
										ByArith(
											digits[0].At(Q.Apply(y), k),
											int_pow.OfNumPow.At(c.TermAs[Nat]("2"), h),
											int_pow.PowPos.At(c.TermAs[Int]("int_of_num(2)"), h)))
								}))
							b.Show(
								"so the table piece reads it at the word cut to its first s letters",
								By(
									positive,
									budget,
									table,
									DiskTablePiece.At(s, w, h, b.TermAs[Fun[Fun[Nat, Nat], Int]]("λy:(num → num). g(Q(y), k)"))))
						})),
					Case(
						"on a word below 2^w the pieces read the digits of Q(x)",
						Derive(func(b *Argument) {
							x := b.FixAs[Fun[Nat, Nat]]("x")
							word := b.Assume()
							cut := b.Have(
								"Q reads only the first s letters of the word",
								"Q(λi:num. COND(i < s, x(i), 0)) = Q(x)",
								By(local.At(b.TermAs[Fun[Nat, Nat]]("λi:num. COND(i < s, x(i), 0)"), x)))
							expansion := b.Have(
								"Q(x) is at most 2^B, so its digits expand it",
								"Q(x) = Σ_{k<B + 1} g(Q(x), k) * 2 ^ k",
								By(word, bounded.At(x), digits[1].At(Q.Apply(x))))
							b.Show(
								"the word is below 2^w, so each piece reads a digit of Q(x)",
								By(word, cut, expansion))
						}))))
		}),
})}
