package gate_program

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_div_mod"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_monus"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/words/bit_set"
	"github.com/euc-ai/xugo/library/proofs/words/machine_word"
	"github.com/euc-ai/xugo/library/proofs/words/word_bits"
	"github.com/euc-ai/xugo/library/registry"
)

// PrefixCountProgram — the number of set bits among the first k bits of an m-bit input,
// 0 < k ≤ m, has a diagonal program of k·256(w + 1) gates at any width w with m < 2^w: the
// count of one bit is that bit, and each further bit is added to the count by an
// IncrementProgram reading the count and the bit, the count never reaching 2^w.
var PrefixCountProgram = prefixCountProgramThm{family.Add(registry.ProofEntry{
	Name: "PrefixCountProgram",
	Key:  "prop_811bd22cc28a9a74",
	Build: family.Sections(Statement{
		Binders: "∀m w k:num.",
		Hypotheses: []string{
			"m < 2 ^ w",
			"0 < k",
			"k ≤ m",
		},
		Conclusion: "diag_program(m, w, k * 256 * (w + 1), λx:num. card({i:num | i < k ∧ word_bit(i, x)}))",
	}, prefixCountSections),
})}

func prefixCountSections(ctx *Script, headline string) *GoalStackNode {
	// At most k of the indices below k satisfy P.
	countBound := ctx.Lemma(
		"∀k:num. ∀P:(num → bool). card({i:num | i < k ∧ P(i)}) ≤ k",
		func(a *Argument, k *Expr[Nat], P *Arrow[Nat, Bool]) {
			below := a.TermAs[Set[Nat]]("{x:num | x < k}")
			inside := a.Have(
				"the counted indices lie below k",
				"{i:num | i < k ∧ P(i)} ⊆ {x:num | x < k}",
				BySets())
			a.Show(
				"a subset of the k indices below k has at most k elements",
				ByArith(
					inside,
					num_segment.FiniteBelowStrict.At(k),
					num_segment.CardBelowStrict.At(k),
					cardinality.CardSubset.At(a.TermAs[Set[Nat]]("{i:num | i < k ∧ P(i)}"), below)))
		})
	// The count of the indices below k + 1 satisfying P adds P(k) to the count below k.
	countStep := ctx.Lemma(
		"∀k:num. ∀P:(num → bool). "+
			"    card({i:num | i < suc(k) ∧ P(i)}) = card({i:num | i < k ∧ P(i)}) + bit_value(P(k))",
		func(a *Argument, k *Expr[Nat], P *Arrow[Nat, Bool]) {
			counted := a.TermAs[Set[Nat]]("{i:num | i < k ∧ P(i)}")
			below := a.TermAs[Set[Nat]]("{x:num | x < k}")
			inside := a.Have(
				"the counted indices lie below k",
				"{i:num | i < k ∧ P(i)} ⊆ {x:num | x < k}",
				BySets())
			finite := a.Have(
				"there are finitely many of them",
				"finite({i:num | i < k ∧ P(i)})",
				By(inside, num_segment.FiniteBelowStrict.At(k), finite_set.FiniteSubset.At(counted, below)))
			value := machine_word.BitValueDef.At(P.Apply(k))
			a.Cases(P.Apply(k))
			a.When(
				"a set bit k is counted once more",
				func(b *Argument, set Fact) {
					added := b.Have(
						"the indices below k + 1 are those below k and k itself",
						"{i:num | i < suc(k) ∧ P(i)} = insert(k, {i:num | i < k ∧ P(i)})",
						Derive(func(c *Argument) {
							c.Do(Simp(Fwd(set_basic.Extension), Fwd(set_basic.InInsert)))
							c.FixAs[Nat]("x")
							c.Cases(c.TermAs[Bool]("x = k"))
							c.When(
								"k itself is counted",
								func(d *Argument, at Fact) {
									d.Show(
										"bit k is set",
										ByArith(at, set))
								})
							c.Otherwise(
								"another index is counted below k + 1 exactly when below k",
								func(d *Argument, other Fact) {
									d.Show(
										"x ≠ k",
										ByArith(other))
								})
						}))
					b.Show(
						"k is not among the indices below k",
						ByArith(set, finite, added, value, cardinality.InsertCountsOneMore.At(counted, k)))
				})
			a.Otherwise(
				"a clear bit k adds nothing",
				func(b *Argument, clear Fact) {
					same := b.Have(
						"the indices below k + 1 are those below k",
						"{i:num | i < suc(k) ∧ P(i)} = {i:num | i < k ∧ P(i)}",
						Derive(func(c *Argument) {
							c.Do(Simp(Fwd(set_basic.Extension)))
							c.FixAs[Nat]("x")
							c.Cases(c.TermAs[Bool]("x = k"))
							c.When(
								"k itself is not counted",
								func(d *Argument, at Fact) {
									d.Show(
										"bit k is clear",
										ByArith(at, clear))
								})
							c.Otherwise(
								"another index is counted below k + 1 exactly when below k",
								func(d *Argument, other Fact) {
									d.Show(
										"x ≠ k",
										ByArith(other))
								})
						}))
					b.Show(
						"so the count is unchanged",
						ByArith(clear, same, value))
				})
		})
	return ctx.Theorem(headline, func(a *Argument, m, w *Expr[Nat], fits Fact) {
		a.Induct("k")
		a.Base(
			"no count starts at 0 bits",
			ByArith())
		a.Step(
			"the count of k + 1 bits extends the count of k bits",
			func(b *Argument, earlier Fact) {
				inRange := b.Assume()
				k := b.TermAs[Nat]("k")
				n := b.TermAs[Nat]("256 * (w + 1)")
				wide := b.Have(
					"the width is positive, as m is",
					"0 < w",
					ByArith(inRange, fits, nat_order.LessThanPow.At(b.TermAs[Nat]("2"), b.TermAs[Nat]("0"), w)))
				b.Cases(b.TermAs[Bool]("k = 0"))
				b.When(
					"the count of the first bit is that bit",
					func(c *Argument, first Fact) {
						c.Do(first.Rw())
						bit := c.Have(
							"the first bit as a w-bit word",
							"diag_program(m, w, 256 * (w + 1), λx:num. bit_value(word_bit(0, x)))",
							ByArith(inRange, wide, InputBitProgram.At(m, w, n, c.TermAs[Nat]("0"))))
						counts := c.Have(
							"the count of the first bit is that bit",
							"∀x:num. x < 2 ^ m ⇒ bit_value(word_bit(0, x)) = card({i:num | i < suc(0) ∧ word_bit(i, x)})",
							Derive(func(d *Argument) {
								d.FixAs[Nat]("x")
								d.Assume()
								bits := d.TermAs[Fun[Nat, Bool]]("λi:num. word_bit(i, x)")
								zero := d.TermAs[Nat]("0")
								d.Show(
									"one more than the empty count",
									ByArith(At(countStep, zero, bits), At(countBound, zero, bits)))
							}))
						c.Show(
							"the program of the first bit counts it",
							ByArith(
								bit,
								counts,
								DiagProgramAgrees.At(
									m,
									w,
									n,
									c.TermAs[Fun[Nat, Nat]]("λx:num. bit_value(word_bit(0, x))"),
									c.TermAs[Fun[Nat, Nat]]("λx:num. card({i:num | i < suc(0) ∧ word_bit(i, x)})"))))
					})
				b.Otherwise(
					"a further bit is added to the count by an increment",
					func(c *Argument, later Fact) {
						counted := c.Have(
							"the first k bits are counted by k stages",
							"diag_program(m, w, k * 256 * (w + 1), λx:num. card({i:num | i < k ∧ word_bit(i, x)}))",
							ByArith(later, inRange, earlier))
						count, countDef := c.LetAs[Fun[Nat, Nat]]("count", "λx:num. card({i:num | i < k ∧ word_bit(i, x)})")
						increment, incrementDef := c.LetAs[Fun[Nat, Nat]](
							"increment", "λu:num. word_add(w, rem(u, 2 ^ w), bit_value(word_bit(2 * w, u)))")
						wiring, wiringDef := c.LetAs[Fun[Nat, Nat]]("wiring", "λj:num. COND(j < w, m + j, k)")
						routed := c.Have(
							"the increment reads the count and input bit k",
							"∀j:num. j < 2 * w + 1 ⇒ wiring(j) < m + w",
							ByArith(inRange, wiringDef))
						composed := c.Have(
							"the increment run after the count",
							"diag_program(m, "+
								"    w, "+
								"    k * 256 * (w + 1) + 256 * (w + 1), "+
								"    λx:num. "+
								"        increment(word_of_bits(2 * w + 1, λj:num. word_bit(wiring(j), x + 2 ^ m * count(x)))))",
							By(
								counted,
								countDef,
								incrementDef,
								routed,
								IncrementProgram.At(w),
								wide,
								ProgramComposition.At(m, w, c.TermAs[Nat]("k * 256 * (w + 1)"),
									c.TermAs[Nat]("2 * w + 1"), w, n, count, increment, wiring)))
						values := c.Have(
							"on an m-bit input the incremented count is the count one bit further",
							Statement{
								Binders:    "∀x:num.",
								Hypotheses: []string{"x < 2 ^ m"},
								Conclusion: "increment( " +
									"    word_of_bits(2 * w + 1, λj:num. word_bit(wiring(j), x + 2 ^ m * count(x)))) = " +
									"card({i:num | i < suc(k) ∧ word_bit(i, x)})",
							},
							Derive(func(d *Argument) {
								x := d.FixAs[Nat]("x")
								small := d.Assume()
								read := d.TermAs[Nat]("word_of_bits(2 * w + 1, λj:num. word_bit(wiring(j), x + 2 ^ m * count(x)))")
								bits := d.TermAs[Fun[Nat, Bool]]("λi:num. word_bit(i, x)")
								joined := d.TermAs[Nat]("x + 2 ^ m * count(x)")
								readWidth := d.TermAs[Nat]("2 * w + 1")
								bounded := d.Have(
									"the count of k bits is at most k, below 2^w",
									"count(x) ≤ k ∧ count(x) < 2 ^ w",
									ByArith(countDef, inRange, fits, At(countBound, k, bits)))
								lowWord := d.Have(
									"the low word read is the count",
									"rem(word_of_bits(2 * w + 1, λj:num. word_bit(wiring(j), x + 2 ^ m * count(x))), 2 ^ w) = count(x)",
									Derive(func(e *Argument) {
										agree := e.Have(
											"their bits below w agree",
											Statement{
												Binders:    "∀j:num.",
												Hypotheses: []string{"j < w"},
												Conclusion: "word_bit(j, " +
													"    rem(word_of_bits(2 * w + 1, λj:num. word_bit(wiring(j), x + 2 ^ m * count(x))), 2 ^ w)) ⇔ " +
													"word_bit(j, count(x))",
											},
											Derive(func(f *Argument) {
												j := f.FixAs[Nat]("j")
												below := f.Assume()
												f.Show(
													"bit j read is bit m + j of x followed by the count",
													ByArith(
														below,
														small,
														wiringDef,
														WiredWordBit.At(readWidth, wiring, joined, j),
														word_bits.LowWordBit.At(w, read, j),
														word_bits.ConcatenationBit.At(m, x, f.TermAs[Nat]("count(x)"), f.TermAs[Nat]("m + j"))))
											}))
										e.Show(
											"both are below 2^w",
											By(
												agree,
												bounded,
												nat_arith.PowTwoNonzero.At(w),
												nat_div_mod.Division.At(read, e.TermAs[Nat]("2 ^ w")),
												word_bits.BitsEqBounded.At(
													w,
													e.TermAs[Nat](
														"rem(word_of_bits(2 * w + 1, λj:num. word_bit(wiring(j), x + 2 ^ m * count(x))), 2 ^ w)"),
													e.TermAs[Nat]("count(x)"))))
									}))
								topBit := d.Have(
									"the top bit read is bit k of x",
									"word_bit(2 * w, word_of_bits(2 * w + 1, λj:num. word_bit(wiring(j), x + 2 ^ m * count(x)))) ⇔ "+
										"word_bit(k, x)",
									ByArith(
										inRange,
										small,
										wiringDef,
										WiredWordBit.At(readWidth, wiring, joined, d.TermAs[Nat]("2 * w")),
										word_bits.ConcatenationBit.At(m, x, d.TermAs[Nat]("count(x)"), k)))
								d.Show(
									"the count plus bit k stays below 2^w",
									ByArith(
										incrementDef,
										countDef,
										lowWord,
										topBit,
										bounded,
										inRange,
										fits,
										machine_word.WordAddDef.At(
											w, d.TermAs[Nat]("count(x)"), d.TermAs[Nat]("bit_value(word_bit(k, x))")),
										nat_div_mod.ModLessThan.At(
											d.TermAs[Nat]("count(x) + bit_value(word_bit(k, x))"), d.TermAs[Nat]("2 ^ w")),
										word_bits.BitValueBound.At(d.TermAs[Bool]("word_bit(k, x)")),
										At(countStep, k, bits)))
							}))
						c.Show(
							"the count one bit further, at k + 1 stages",
							ByArith(
								composed,
								values,
								DiagProgramAgrees.At(
									m,
									w,
									c.TermAs[Nat]("k * 256 * (w + 1) + 256 * (w + 1)"),
									c.TermAs[Fun[Nat, Nat]](
										"λx:num. increment(word_of_bits(2 * w + 1, λj:num. word_bit(wiring(j), x + 2 ^ m * count(x))))"),
									c.TermAs[Fun[Nat, Nat]]("λx:num. card({i:num | i < suc(k) ∧ word_bit(i, x)})"))))
					})
			})
	})
}

// FieldSelectionProgram — choosing, by the b address bits at the bottom of an input, one of
// the 2^b w-bit fields that follow them, the digit in base 2^w of the rest of the input that
// the address names, has a diagonal program of (2^b − 1)·256(w + 1) gates, a tree of
// selections. With no address bits the one field is read off the input
// wires. With b + 1 of them, the fields fall into a lower and an upper half of 2^b each:
// the selection over b address bits runs on each half, read through a wiring of the input
// that keeps the address bits and skips to the half, and a ConditionalProgram chooses
// between the two results by address bit b.
var FieldSelectionProgram = fieldSelectionProgramThm{family.Add(registry.ProofEntry{
	Name: "FieldSelectionProgram",
	Key:  "prop_b9600b02369d35f5",
	Build: family.Sections(Statement{
		Binders:    "∀w b:num.",
		Hypotheses: []string{"0 < w"},
		Conclusion: "diag_program(b + w * 2 ^ b, " +
			"    w, " +
			"    (2 ^ b - 1) * (256 * (w + 1)), " +
			"    λx:num. nat_digit(2 ^ w, div(x, 2 ^ b), rem(x, 2 ^ b)))",
	}, fieldSelectionSections),
})}

func fieldSelectionSections(ctx *Script, headline string) *GoalStackNode {
	// The half of x read through a wiring that keeps the b address bits and reads the 2^b
	// fields from b + c on holds the address of x, so the field it addresses is the field of x
	// at b + c + w·a, where a is the address.
	halfField := ctx.Lemma(Statement{
		Binders: "∀w b c x:num.",
		Conclusion: "rem(div(«half», 2 ^ (b + w * rem(«half», 2 ^ b))), 2 ^ w) = " +
			"rem(div(x, 2 ^ (b + c + w * rem(x, 2 ^ b))), 2 ^ w)",
		Abbrev: Abbrev{
			{Name: "half", Text: "word_of_bits(b + w * 2 ^ b, λj:num. word_bit(COND(j < b, j, j + c), x))"},
		},
	}, func(a *Argument, w, b, c, x *Expr[Nat]) {
		half := a.TermAs[Nat]("«half»")
		width := a.TermAs[Nat]("b + w * 2 ^ b")
		wiring := a.TermAs[Fun[Nat, Nat]]("λj:num. COND(j < b, j, j + c)")
		address := a.Have(
			"the half holds the address bits of x",
			"rem(«half», 2 ^ b) = rem(x, 2 ^ b)",
			Derive(func(d *Argument) {
				agree := d.Have(
					"they agree below b",
					"∀j:num. j < b ⇒ (word_bit(j, rem(«half», 2 ^ b)) ⇔ word_bit(j, rem(x, 2 ^ b)))",
					Derive(func(e *Argument) {
						j := e.FixAs[Nat]("j")
						below := e.Assume()
						e.Show(
							"below b the wiring reads bit j itself",
							ByArith(
								below,
								word_bits.LowWordBit.At(b, half, j),
								word_bits.LowWordBit.At(b, x, j),
								WiredWordBit.At(width, wiring, x, j)))
					}))
				d.Show(
					"both are b-bit words",
					By(
						agree,
						nat_div_mod.ModPowTwoLess.At(b, half),
						nat_div_mod.ModPowTwoLess.At(b, x),
						word_bits.BitsEqBounded.At(b, d.TermAs[Nat]("rem(«half», 2 ^ b)"), d.TermAs[Nat]("rem(x, 2 ^ b)"))))
			}))
		room := a.Have(
			"the addressed field ends inside the 2^b fields",
			"(rem(x, 2 ^ b) + 1) * w ≤ 2 ^ b * w",
			ByArith(nat_div_mod.ModPowTwoLess.At(b, x)))
		offset := a.TermAs[Nat]("b + w * rem(x, 2 ^ b)")
		shifted := a.TermAs[Nat]("b + c + w * rem(x, 2 ^ b)")
		agree := a.Have(
			"the two fields agree below w",
			Statement{
				Binders:    "∀t:num.",
				Hypotheses: []string{"t < w"},
				Conclusion: "word_bit(t, rem(div(«half», 2 ^ (b + w * rem(«half», 2 ^ b))), 2 ^ w)) ⇔ " +
					"word_bit(t, rem(div(x, 2 ^ (b + c + w * rem(x, 2 ^ b))), 2 ^ w))",
			},
			Derive(func(d *Argument) {
				t := d.FixAs[Nat]("t")
				below := d.Assume()
				d.Show(
					"bit b + w·a + t of the half is bit b + c + w·a + t of x",
					ByArith(
						below,
						room,
						address,
						At(WordOfBitsField, offset, w, half),
						WiredWordBit.At(w, d.TermAs[Fun[Nat, Nat]]("λj:num. b + w * rem(x, 2 ^ b) + j"), half, t),
						At(WordOfBitsField, shifted, w, x),
						WiredWordBit.At(w, d.TermAs[Fun[Nat, Nat]]("λj:num. b + c + w * rem(x, 2 ^ b) + j"), x, t),
						WiredWordBit.At(width, wiring, x, d.TermAs[Nat]("b + w * rem(x, 2 ^ b) + t"))))
			}))
		a.Show(
			"both are w-bit words",
			By(
				agree,
				nat_div_mod.ModPowTwoLess.At(w, a.TermAs[Nat]("div(«half», 2 ^ (b + w * rem(«half», 2 ^ b)))")),
				nat_div_mod.ModPowTwoLess.At(w, a.TermAs[Nat]("div(x, 2 ^ (b + c + w * rem(x, 2 ^ b)))")),
				word_bits.BitsEqBounded.At(
					w,
					a.TermAs[Nat]("rem(div(«half», 2 ^ (b + w * rem(«half», 2 ^ b))), 2 ^ w)"),
					a.TermAs[Nat]("rem(div(x, 2 ^ (b + c + w * rem(x, 2 ^ b))), 2 ^ w)"))))
	})
	// One more address bit: the selections over b address bits on the two halves of the
	// fields, chosen between by address bit b.
	step := ctx.Lemma(Statement{
		Binders: "∀w b:num.",
		Hypotheses: []string{
			"0 < w",
			"diag_program(b + w * 2 ^ b, " +
				"    w, " +
				"    (2 ^ b - 1) * (256 * (w + 1)), " +
				"    λx:num. rem(div(x, 2 ^ (b + w * rem(x, 2 ^ b))), 2 ^ w))",
		},
		Conclusion: "diag_program(suc(b) + w * 2 ^ suc(b), " +
			"    w, " +
			"    (2 ^ suc(b) - 1) * (256 * (w + 1)), " +
			"    λx:num. rem(div(x, 2 ^ (suc(b) + w * rem(x, 2 ^ suc(b)))), 2 ^ w))",
	}, func(a *Argument, w, b *Expr[Nat], wide, half Fact) {
		n := a.TermAs[Nat]("256 * (w + 1)")
		halfGates := a.TermAs[Nat]("(2 ^ b - 1) * (256 * (w + 1))")
		halfInputs := a.TermAs[Nat]("b + w * 2 ^ b")
		inputs := a.TermAs[Nat]("suc(b) + w * 2 ^ suc(b)")
		doubling := a.Have(
			"the number of fields doubles",
			"2 ^ suc(b) = 2 * 2 ^ b",
			By(nat_arith.NatPow))
		widths := a.Have(
			"the full width is the width of a half, the address bit b and the fields of the other half",
			"suc(b) + w * 2 ^ suc(b) = b + w * 2 ^ b + 1 + w * 2 ^ b",
			ByArith(Scaled(w, doubling)))
		sel, selDef := a.LetAs[Fun[Nat, Nat]](
			"sel", "λx:num. rem(div(x, 2 ^ (b + w * rem(x, 2 ^ b))), 2 ^ w)")
		lo, loDef := a.LetAs[Fun[Nat, Nat]](
			"lo", "λx:num. sel(word_of_bits(b + w * 2 ^ b, λj:num. word_bit(COND(j < b, j, j + 1), x)))")
		hi, hiDef := a.LetAs[Fun[Nat, Nat]](
			"hi",
			"λx:num. "+
				"    sel(word_of_bits(b + w * 2 ^ b, λj:num. word_bit(COND(j < b, j, j + (1 + w * 2 ^ b)), x)))")
		lower := a.Have(
			"selection on the lower half of the fields, read past address bit b",
			"diag_program(suc(b) + w * 2 ^ suc(b), w, (2 ^ b - 1) * (256 * (w + 1)), lo)",
			ByArith(
				half,
				widths,
				loDef,
				RewiredProgram.At(
					halfInputs,
					w,
					halfGates,
					inputs,
					sel,
					a.TermAs[Fun[Nat, Nat]]("λj:num. COND(j < b, j, j + 1)"))))
		upper := a.Have(
			"selection on the upper half of the fields, read past the lower half",
			"diag_program(suc(b) + w * 2 ^ suc(b), w, (2 ^ b - 1) * (256 * (w + 1)), hi)",
			ByArith(
				half,
				widths,
				hiDef,
				RewiredProgram.At(halfInputs, w, halfGates, inputs, sel,
					a.TermAs[Fun[Nat, Nat]]("λj:num. COND(j < b, j, j + (1 + w * 2 ^ b))"))))
		chosen := a.Have(
			"the choice between the two selections by address bit b",
			"diag_program(suc(b) + w * 2 ^ suc(b), "+
				"    w, "+
				"    (2 ^ b - 1) * (256 * (w + 1)) + (2 ^ b - 1) * (256 * (w + 1)) + 256 * (w + 1), "+
				"    λx:num. COND(word_bit(b, x), hi(x), lo(x)))",
			ByArith(wide, lower, upper, ConditionalProgram.At(inputs, w, halfGates, halfGates, b, lo, hi)))
		values := a.Have(
			"the field that b + 1 address bits address is the field "+
				"their low b bits address in the half bit b chooses",
			"∀x:num. "+
				"    COND(word_bit(b, x), hi(x), lo(x)) = "+
				"    rem(div(x, 2 ^ (suc(b) + w * rem(x, 2 ^ suc(b)))), 2 ^ w)",
			Derive(func(d *Argument) {
				x := d.FixAs[Nat]("x")
				bit := d.TermAs[Bool]("word_bit(b, x)")
				split := word_bits.LowBitsSplit.At(x, b)
				value := machine_word.BitValueDef.At(bit)
				d.Cases(bit)
				d.When(
					"a set address bit b addresses a field of the upper half",
					func(e *Argument, set Fact) {
						e.Show(
							"the field of the upper half at the low address bits, 2^b fields further on",
							ByArith(set, split, value, hiDef, selDef, At(halfField, w, b, e.TermAs[Nat]("1 + w * 2 ^ b"), x)))
					})
				d.Otherwise(
					"a clear address bit b addresses a field of the lower half",
					func(e *Argument, clear Fact) {
						e.Show(
							"the field of the lower half at the low address bits",
							ByArith(clear, split, value, loDef, selDef, At(halfField, w, b, e.TermAs[Nat]("1"), x)))
					})
			}))
		atLeastOne := a.Have(
			"a positive number of fields costs at least one choice",
			"256 * (w + 1) ≤ 2 ^ b * (256 * (w + 1))",
			ByArith(nat_arith.PowTwoNonzero.At(b)))
		one := a.TermAs[Nat]("1")
		gates := a.Have(
			"the tree on b + 1 address bits is two trees on b and one choice",
			"(2 ^ suc(b) - 1) * (256 * (w + 1)) = "+
				"(2 ^ b - 1) * (256 * (w + 1)) + (2 ^ b - 1) * (256 * (w + 1)) + 256 * (w + 1)",
			ByArith(
				Scaled(n, doubling),
				atLeastOne,
				nat_monus.RightSubDistrib.At(a.TermAs[Nat]("2 ^ suc(b)"), one, n),
				nat_monus.RightSubDistrib.At(a.TermAs[Nat]("2 ^ b"), one, n)))
		a.Show(
			"the circuit chooses the addressed field with (2^(b + 1) − 1)·256(w + 1) gates",
			ByArith(
				chosen,
				values,
				gates,
				DiagProgramAgrees.At(
					inputs,
					w,
					a.TermAs[Nat]("(2 ^ b - 1) * (256 * (w + 1)) + (2 ^ b - 1) * (256 * (w + 1)) + 256 * (w + 1)"),
					a.TermAs[Fun[Nat, Nat]]("λx:num. COND(word_bit(b, x), hi(x), lo(x))"),
					a.TermAs[Fun[Nat, Nat]]("λx:num. rem(div(x, 2 ^ (suc(b) + w * rem(x, 2 ^ suc(b)))), 2 ^ w)"))))
	})
	return ctx.Theorem(headline, func(a *Argument, w *Expr[Nat], wide Fact) {
		selection := a.Have(
			"a tree of selections reads the field from bit b + w·a on, a the address",
			"∀b:num. "+
				"    diag_program(b + w * 2 ^ b, "+
				"        w, "+
				"        (2 ^ b - 1) * (256 * (w + 1)), "+
				"        λx:num. rem(div(x, 2 ^ (b + w * rem(x, 2 ^ b))), 2 ^ w))",
			Derive(func(c *Argument) {
				c.Induct("b")
				c.Base(
					"with no address bits the one field is the input itself",
					func(d *Argument) {
						zero := d.TermAs[Nat]("0")
						identity := d.Have(
							"the w input wires in order",
							"diag_program(w, w, 0, λx:num. word_of_bits(w, λi:num. word_bit(i, x)))",
							ByArith(WiringProgram.At(w, w, d.TermAs[Fun[Nat, Nat]]("λi:num. i"))))
						agree := d.Have(
							"on a w-bit input the field at 0 is the input",
							Statement{
								Binders:    "∀x:num.",
								Hypotheses: []string{"x < 2 ^ w"},
								Conclusion: "word_of_bits(w, λi:num. word_bit(i, x)) = " +
									"rem(div(x, 2 ^ (0 + w * rem(x, 2 ^ 0))), 2 ^ w)",
							},
							Derive(func(e *Argument) {
								x := e.FixAs[Nat]("x")
								small := e.Assume()
								residue := e.Have(
									"with no address the field at 0 is the residue of x, which is x",
									"rem(div(x, 2 ^ (0 + w * rem(x, 2 ^ 0))), 2 ^ w) = x",
									ByArith(
										small,
										nat_div_mod.ModOne.At(x),
										nat_div_mod.DivOne.At(x),
										nat_div_mod.ModLessThan.At(x, e.TermAs[Nat]("2 ^ w"))))
								ownBits := e.TermAs[Set[Nat]]("λi:num. word_bit(i, x)")
								e.Show(
									"a w-bit word is the word of its bits",
									By(small, residue, bit_set.WordByBits.At(w, x, ownBits), set_basic.SetMemberDef))
							}))
						d.Show(
							"the identity wiring selects the one field",
							ByArith(
								identity,
								agree,
								DiagProgramAgrees.At(w, w, zero,
									d.TermAs[Fun[Nat, Nat]]("λx:num. word_of_bits(w, λi:num. word_bit(i, x))"),
									d.TermAs[Fun[Nat, Nat]]("λx:num. rem(div(x, 2 ^ (0 + w * rem(x, 2 ^ 0))), 2 ^ w)"))))
					})
				c.Step(
					"b + 1 address bits choose between the selections on the two halves of the fields",
					func(d *Argument, smaller Fact) {
						d.Show(
							"the selection step",
							By(wide, smaller, At(step, w, d.TermAs[Nat]("b"))))
					})
			}))
		b := a.FixAs[Nat]("b")
		two := a.TermAs[Nat]("2")
		fields := a.Have(
			"that field is the digit in base 2^w of the input above the address bits",
			"∀x:num. "+
				"    rem(div(x, 2 ^ (b + w * rem(x, 2 ^ b))), 2 ^ w) = "+
				"    nat_digit(2 ^ w, div(x, 2 ^ b), rem(x, 2 ^ b))",
			Derive(func(c *Argument) {
				x := c.FixAs[Nat]("x")
				address := c.TermAs[Nat]("rem(x, 2 ^ b)")
				c.Show(
					"dividing by 2^b and then by 2^(wa) divides by 2^(b + wa)",
					ByArith(
						nat_div_mod.DigitPowBase.At(two, w, c.TermAs[Nat]("div(x, 2 ^ b)"), address),
						nat_div_mod.DivDiv.At(x, c.TermAs[Nat]("2 ^ b"), c.TermAs[Nat]("2 ^ (w * rem(x, 2 ^ b))")),
						nat_arith.PowAdd.At(two, b, c.TermAs[Nat]("w * rem(x, 2 ^ b)"))))
			}))
		a.Show(
			"the selection tree computes the digit",
			By(
				selection.At(b),
				fields,
				DiagProgramAgrees.At(
					a.TermAs[Nat]("b + w * 2 ^ b"),
					w,
					a.TermAs[Nat]("(2 ^ b - 1) * (256 * (w + 1))"),
					a.TermAs[Fun[Nat, Nat]]("λx:num. rem(div(x, 2 ^ (b + w * rem(x, 2 ^ b))), 2 ^ w)"),
					a.TermAs[Fun[Nat, Nat]]("λx:num. nat_digit(2 ^ w, div(x, 2 ^ b), rem(x, 2 ^ b))"))))
	})
}

// RecordArithmetic — selecting the addressed one of 2^b fixed-width fields and counting the
// set bits of an input both have explicit gate budgets: the selection tree of
// FieldSelectionProgram, and PrefixCountProgram run over the whole input.
var RecordArithmetic = recordArithmeticThm{family.Add(registry.ProofEntry{
	Name: "RecordArithmetic",
	Key:  "prop_c4df5061e7c6fa1b",
	Reading: "Selecting the field addressed by b address bits among 2^b fields of width " +
		"w takes (2^b − 1)·256(w + 1) gates, and counting the set bits among the first m " +
		"bits of an input, 0 < m < 2^w, takes m·256(w + 1) gates, in the finite gate language.",
	Build: family.Theorem(Statement{
		Binders: "∀w b:num.",
		Hypotheses: []string{
			"0 < w",
		},
		Conclusion: "diag_program(b + w * 2 ^ b, " +
			"    w, " +
			"    (2 ^ b - 1) * (256 * (w + 1)), " +
			"    λx:num. nat_digit(2 ^ w, div(x, 2 ^ b), rem(x, 2 ^ b))) ∧ " +
			"(∀m:num. " +
			"    m < 2 ^ w ∧ 0 < m ⇒ " +
			"    diag_program(m, w, m * 256 * (w + 1), λx:num. card({i:num | i < m ∧ word_bit(i, x)})))",
	}, func(a *Argument, w, b *Expr[Nat], wide Fact) {
		counts := a.Have(
			"the set bits of an m-bit input are counted by m stages",
			Statement{
				Binders: "∀m:num.",
				Hypotheses: []string{
					"m < 2 ^ w",
					"0 < m",
				},
				Conclusion: "diag_program(m, w, m * 256 * (w + 1), λx:num. card({i:num | i < m ∧ word_bit(i, x)}))",
			},
			Derive(func(d *Argument) {
				m := d.FixAs[Nat]("m")
				bounds := d.Assume()
				d.Show(
					"the count of the first m bits",
					By(bounds, nat_order.LessEqRefl, PrefixCountProgram.At(m, w, m)))
			}))
		a.Show(
			"the selection tree and the counts",
			By(wide, counts, FieldSelectionProgram.At(w, b)))
	}),
})}
