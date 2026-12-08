// masks.go — the binary digits of a number below 2ʳ as a subset of
// {0, …, r − 1}: the mask read as the word bits below r, adding or
// removing one digit, the empty mask, the bijection with the subsets, the
// sign of passing a generator over the digits below it, the k-th digit in
// increasing order, and the count of the masks of each size.

package exterior_basis

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/nat_num/binomial"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_div_mod"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_parity"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/proofs/words/bit_arith"
	"github.com/euc-ai/xugo/library/proofs/words/machine_word"
	"github.com/euc-ai/xugo/library/proofs/words/word_bits"
	"github.com/euc-ai/xugo/library/registry"
)

// MaskWordBits — the mask contains exactly the set bits of a at positions below r.
var MaskWordBits = maskWordBitsThm{family.Add(registry.ProofEntry{
	Name: "MaskWordBits",
	Key:  "prop_156cf2d13d29cc11",
	Build: family.Theorem("∀r a:num. exterior_mask(r, a) = {i:num | i < r ∧ word_bit(i, a)}",
		func(arg *Argument, r, a *Expr[Nat]) {
			arg.Do(
				Simp(Fwd(MaskDef), Fwd(machine_word.WordBitDef), Fwd(nat_parity.OddIffModTwoOne)),
				Basic(),
			)
		}),
	Reading: "Places at or above r are cut off on both sides, so " +
		"a ≥ 2^r is allowed: its mask is that of its remainder mod 2^r.",
})}

// MaskFinite — a mask is a finite set: its digits lie in {0, …, r − 1}.
var MaskFinite = maskFiniteThm{family.Add(registry.ProofEntry{
	Name: "MaskFinite",
	Key:  "prop_201fd299ef0995bb",
	Build: family.Theorem("∀r a:num. finite(exterior_mask(r, a))",
		func(arg *Argument, r, a *Expr[Nat]) {
			arg.Show(
				"the digits of a below r lie in the finite set {0, …, r − 1}",
				BySets(
					MaskDef.At(r, a),
					finite_set.FiniteSubset.At(
						arg.TermAs[Set[Nat]]("exterior_mask(r, a)"), arg.TermAs[Set[Nat]]("{k:num | k < r}")),
					num_segment.FiniteBelowStrict.At(r)))
		}),
})}

// MaskInsert — adding 2ⁱ to a number whose digit i is 0 inserts i into its
// mask, and keeps a number below 2ʳ below 2ʳ: with no digit in common, a + 2ⁱ
// is the bitwise or of a and 2ⁱ, and the complement 2ʳ − 1 − a has the digit
// i, so it is at least 2ⁱ.
var MaskInsert = maskInsertThm{family.Add(registry.ProofEntry{
	Name: "MaskInsert",
	Key:  "prop_e13adaf34339f10c",
	Reading: "i < r is load-bearing: for i ≥ r adding 2ⁱ leaves the digits below r " +
		"alone, and the mask does not gain i. So is i ∉ mask(r, a), for the carry. The " +
		"mask equation holds for every a, a ≥ 2ʳ included; only the bound reads a < 2ʳ.",
	Build: family.Theorem(Statement{
		Binders:    "∀r a i:num.",
		Hypotheses: []string{"i < r", "i ∉ exterior_mask(r, a)"},
		Conclusion: "exterior_mask(r, a + nat_pow(2, i)) = insert(i, exterior_mask(r, a)) ∧ " +
			"(a < nat_pow(2, r) ⇒ a + nat_pow(2, i) < nat_pow(2, r))",
	},
		func(arg *Argument, r, a, i *Expr[Nat], below, absent Fact) {
			power := arg.TermAs[Nat]("nat_pow(2, i)")
			notDigit := arg.Have(
				"i is not a binary digit of a",
				"¬word_bit(i, a)",
				BySets(absent, below, MaskWordBits.At(r, a)))
			apart := arg.Have(
				"a and 2ⁱ have no binary digit in common",
				"∀k:num. ¬word_bit(k, word_and(a, nat_pow(2, i)))",
				arg.ForEach(func(k *Expr[Nat]) Action {
					return By(notDigit, word_bits.BitOfAnd.At(a, power, k), word_bits.BitPowTwo.At(i, k))
				}))
			join := arg.Have(
				"so their bitwise and is 0, and a + 2ⁱ is their bitwise or",
				"a + nat_pow(2, i) = word_or(a, nat_pow(2, i))",
				By(
					apart,
					word_bits.BitsEqAll.At(arg.TermAs[Nat]("word_and(a, nat_pow(2, i))"), arg.TermAs[Nat]("0")),
					word_bits.BitWordZero,
					bit_arith.OrDisjoint.At(a, power)))
			complement := arg.TermAs[Nat]("word_not(r, a)")
			arg.Do(SplitConj(
				Case(
					"the binary digits of a + 2ⁱ below r are those of a with i added",
					Simp(Fwd(MaskWordBits)),
					join.Rw(),
					Simp(Fwd(word_bits.BitOfOr), Fwd(word_bits.BitPowTwo)),
					BySets(below)),
				Case(
					"the complement 2ʳ − 1 − a of a has the digit i, so it is at least 2ⁱ",
					ByArith(
						notDigit,
						below,
						word_bits.BitNot.At(r, a, i),
						word_bits.BitValMod.At(complement, i),
						nat_div_mod.ModLessEq.At(complement, arg.TermAs[Nat]("nat_pow(2, i + 1)")),
						bit_arith.ValNot.At(r, a)))))
		}),
})}

// MaskDelete — a number whose digit i is 1 is at least 2ⁱ, and subtracting
// 2ⁱ from it removes i from its mask: a and 2ⁱ share the digit i alone, so
// a = 2ⁱ + (a xor 2ⁱ), and the digits of a xor 2ⁱ are those of a without i.
var MaskDelete = maskDeleteThm{family.Add(registry.ProofEntry{
	Name: "MaskDelete",
	Key:  "prop_4d8dc34c5b900422",
	Reading: "No bound on a is asked: i < r and 2ⁱ ≤ a both follow " +
		"from i being a digit of a below r, and the law holds for a ≥ 2ʳ.",
	Build: family.Theorem(Statement{
		Binders:    "∀r a i:num.",
		Hypotheses: []string{"i ∈ exterior_mask(r, a)"},
		Conclusion: "nat_pow(2, i) ≤ a ∧ " +
			"exterior_mask(r, a - nat_pow(2, i)) = delete(exterior_mask(r, a), i)",
	},
		func(arg *Argument, r, a, i *Expr[Nat], present Fact) {
			power := arg.TermAs[Nat]("nat_pow(2, i)")
			digit := arg.Have(
				"i is a binary digit of a",
				"word_bit(i, a)",
				BySets(present, MaskWordBits.At(r, a)))
			shared := arg.Have(
				"the binary digits a and 2ⁱ share are those of 2ⁱ",
				"∀k:num. word_bit(k, word_and(a, nat_pow(2, i))) ⇔ word_bit(k, nat_pow(2, i))",
				arg.ForEach(func(k *Expr[Nat]) Action {
					return By(digit, word_bits.BitOfAnd.At(a, power, k), word_bits.BitPowTwo.At(i, k))
				}))
			split := arg.Have(
				"so their bitwise and is 2ⁱ, and a = 2ⁱ + (a xor 2ⁱ)",
				"a = nat_pow(2, i) + word_xor(a, nat_pow(2, i))",
				ByArith(
					shared,
					word_bits.BitsEqAll.At(arg.TermAs[Nat]("word_and(a, nat_pow(2, i))"), power),
					bit_arith.AddAndXor.At(a, power)))
			rest := arg.Have(
				"a − 2ⁱ is a xor 2ⁱ",
				"a - nat_pow(2, i) = word_xor(a, nat_pow(2, i))",
				ByArith(split))
			arg.Do(SplitConj(
				Case(
					"2ⁱ is at most a",
					ByArith(split)),
				Case(
					"the binary digits of a − 2ⁱ below r are those of a with i removed",
					rest.Rw(),
					Simp(Fwd(MaskWordBits), Fwd(word_bits.BitOfXor), Fwd(word_bits.BitPowTwo)),
					BySets(digit))))
		}),
})}

// MaskEmpty — below 2ʳ only 0 has no binary digit.
var MaskEmpty = maskEmptyThm{family.Add(registry.ProofEntry{
	Name: "MaskEmpty",
	Key:  "prop_5d5a14e77e15c93c",
	Reading: "a < 2ʳ is load-bearing for ⇒: 2ʳ itself has " +
		"no digit below r. The direction ⇐ holds for every a.",
	Deps: []registry.EntryLike{MaskWordBits, word_bits.BitsEqBounded},
	Build: family.Card(Statement{
		Binders:    "∀r a:num.",
		Hypotheses: []string{"a < nat_pow(2, r)"},
		Conclusion: "exterior_mask(r, a) = ∅ ⇔ a = 0",
	},
		"the mask is the word bits below r (MaskWordBits), and two numbers below 2ʳ with the "+
			"same bits below r are equal (word_bits.BitsEqBounded), 0 being the number with none"),
})}

// MaskInjective — two numbers below 2ʳ with one mask are equal: a mask is the
// set of binary digits below r, and two numbers below 2ʳ with the same digits
// there are equal.
var MaskInjective = maskInjectiveThm{family.Add(registry.ProofEntry{
	Name: "MaskInjective",
	Key:  "prop_e2b7f5e817ac906a",
	Build: family.Theorem(Statement{
		Binders: "∀r a b:num.",
		Hypotheses: []string{
			"a < nat_pow(2, r)",
			"b < nat_pow(2, r)",
			"exterior_mask(r, a) = exterior_mask(r, b)",
		},
		Conclusion: "a = b",
	},
		func(arg *Argument, r, a, b *Expr[Nat], aBelow, bBelow, same Fact) {
			sameDigits := arg.Have(
				"with one mask, a and b have the same binary digits below r",
				"∀i:num. i < r ⇒ (word_bit(i, a) ⇔ word_bit(i, b))",
				BySets(same, MaskWordBits.At(r, a), MaskWordBits.At(r, b)))
			arg.Show(
				"two numbers below 2ʳ with the same binary digits below r are equal",
				By(sameDigits, aBelow, bBelow, word_bits.BitsEqBounded.At(r, a, b)))
		}),
})}

// MaskSurjective — every subset s of {0, …, r − 1} is the mask of a number
// below 2ʳ: the word of r binary digits whose digits are the elements of s.
var MaskSurjective = maskSurjectiveThm{family.Add(registry.ProofEntry{
	Name: "MaskSurjective",
	Key:  "prop_ebb01b45f81b2e43",
	Build: family.Theorem(Statement{
		Binders:    "∀r:num. ∀s:set(num).",
		Hypotheses: []string{"s ⊆ {i:num | i < r}"},
		Conclusion: "∃a:num. a < nat_pow(2, r) ∧ exterior_mask(r, a) = s",
	},
		func(arg *Argument, r *Expr[Nat], s *Expr[Set[Nat]], inside Fact) {
			arg.Take(arg.TermAs[Nat]("word_of_bits(r, s)"))
			digits := arg.Have(
				"its binary digits below r are the elements of s, which all lie below r",
				"exterior_mask(r, word_of_bits(r, s)) = s",
				Simp(Fwd(MaskWordBits), Fwd(word_bits.BitOfBitSet)),
				BySets(inside))
			arg.Show(
				"and a word of r binary digits is below 2ʳ",
				By(digits, word_bits.WordOfBitsBound.At(r, s)))
		}),
})}

// SignToggle — inserting the digit i into a mask adds one to the count of
// its digits below j exactly when i < j: the digits of a + 2ⁱ are those of a
// with i added, so below j they gain i when i < j and stay as they were
// otherwise; the digits of a below j are finitely many and i is not a digit
// of a, so the gain counts one more.
var SignToggle = signToggleThm{family.Add(registry.ProofEntry{
	Name: "SignToggle",
	Key:  "prop_b625f851f4bf9335",
	Reading: "The sign rule of the exterior basis: the generator i passes over the digits " +
		"below it. For i ≠ j, inserting i then j and inserting j then i pass over counts " +
		"whose sums differ by [i < j] + [j < i] = 1, so wedges with two distinct generators " +
		"anticommute, and so do a wedge and a contraction. At j = i the counts are equal.",
	Build: family.Theorem(Statement{
		Binders:    "∀r a i j:num.",
		Hypotheses: []string{"i < r", "i ∉ exterior_mask(r, a)"},
		Conclusion: "exterior_below(r, a + nat_pow(2, i), j) = exterior_below(r, a, j) + COND(i < j, 1, 0)",
		Abbrev: Abbrev{
			{Name: "digitsBelow", Text: "λb:num. {k:num | k ∈ exterior_mask(r, b) ∧ k < j}"},
		},
	},
		func(arg *Argument, r, a, i, j *Expr[Nat], below, absent Fact) {
			inserted := arg.Have(
				"adding 2ⁱ inserts the digit i into the mask",
				"exterior_mask(r, a + nat_pow(2, i)) = insert(i, exterior_mask(r, a))",
				By(below, absent, MaskInsert))
			arg.Do(Simp(Fwd(ExteriorBelowDef)))
			arg.Cases(arg.Term("i < j"))
			arg.When(
				"when i < j, the digit i joins the digits below j",
				func(b *Argument, before Fact) {
					gained := b.Have(
						"the digits of a + 2ⁱ below j are those of a below j, with i added",
						"«digitsBelow»(a + nat_pow(2, i)) = insert(i, «digitsBelow»(a))",
						BySets(inserted, before))
					bounded := b.Have(
						"the digits of a below j lie below j",
						"«digitsBelow»(a) ⊆ {k:num | k < j}",
						BySets())
					finite := b.Have(
						"so they are finitely many",
						"finite(«digitsBelow»(a))",
						By(bounded, finite_set.FiniteSubset, num_segment.FiniteBelowStrict.At(j)))
					digits := b.TermAs[Set[Nat]]("«digitsBelow»(a)")
					b.Show(
						"and i is not a digit of a, so the count rises by one",
						gained.Rw(),
						ByArith(finite, absent, before, cardinality.InsertCountsOneMore.At(digits, i)))
				})
			arg.Otherwise(
				"when j ≤ i, the digits below j are left alone",
				func(b *Argument, after Fact) {
					kept := b.Have(
						"the digits of a + 2ⁱ below j are those of a below j",
						"«digitsBelow»(a + nat_pow(2, i)) = «digitsBelow»(a)",
						BySets(inserted, after))
					b.Show(
						"so the count is unchanged",
						kept.Rw(),
						ByArith(after))
				})
		}),
})}

// SlotSpec — the k-th slot is the digit of the mask with exactly k digits
// below it.
var SlotSpec = slotSpecThm{family.Add(registry.ProofEntry{
	Name: "SlotSpec",
	Key:  "prop_31587857f085f2c4",
	Reading: "For k at least the mask's size the slot is the choice's arbitrary value " +
		"and nothing is claimed. The card gives existence only: that the slots below the " +
		"size are distinct (their counts differ) and exhaust the mask (an injection of " +
		"{0, …, k − 1} into a set of size k is onto) is a counting step its citers take.",
	Deps: []registry.EntryLike{cardinality.FiniteHasSize, cardinality.CardSubset},
	Build: family.Card(Statement{
		Binders:    "∀r a k:num.",
		Hypotheses: []string{"k < card(exterior_mask(r, a))"},
		Conclusion: "exterior_slot(r, a, k) ∈ exterior_mask(r, a) ∧ " +
			"exterior_below(r, a, exterior_slot(r, a, k)) = k",
	},
		"the choice is met once some digit of the mask has exactly k digits below it; the mask "+
			"is a finite set of numbers, and listing it in increasing order (induction on its size, "+
			"removing the largest element) puts at place k a digit with exactly k smaller ones"),
})}

// MaskLevelCard — the numbers below 2ʳ with l binary digits, the basis
// vectors of degree l of the exterior algebra on r generators, are
// binomial(r, l) in number: the mask map takes them one-to-one onto the
// l-element subsets of {0, …, r − 1}, and those are binomial(r, l) in number.
var MaskLevelCard = maskLevelCardThm{family.Add(registry.ProofEntry{
	Name: "MaskLevelCard",
	Key:  "prop_1440461d66af4e86",
	Build: family.Theorem(Statement{
		Binders:    "∀r l:num.",
		Conclusion: "card(«level») = binomial(r, l)",
		Abbrev: Abbrev{
			{Name: "level", Text: "{e:num | e < nat_pow(2, r) ∧ card(exterior_mask(r, e)) = l}"},
		},
	},
		func(arg *Argument, r, l *Expr[Nat]) {
			mask := arg.TermAs[Fun[Nat, Set[Nat]]]("exterior_mask(r)")
			level := arg.TermAs[Set[Nat]]("«level»")
			places := arg.TermAs[Set[Nat]]("{i:num | i < r}")
			injective := arg.Have(
				"the mask map is one-to-one on the numbers below 2ʳ with l digits",
				"injective_on(«level», exterior_mask(r))",
				By(At(MaskInjective, r), functions.InjectiveOnDef))
			image := arg.Have(
				"and takes them onto the l-element subsets of {0, …, r − 1}",
				"image(exterior_mask(r), «level») = {t:set(num) | t ⊆ {i:num | i < r} ∧ has_size(t, l)}",
				Simp(Fwd(set_basic.Extension)),
				Derive(func(b *Argument) {
					t := b.FixAs[Set[Nat]]("t")
					b.Iff()
					b.Forward(
						"the mask of a number with l digits is an l-element set of places below r",
						func(c *Argument, member Fact) {
							e, made := c.UnpackAs[Nat](c.Simplified(member, Fwd(set_basic.InImage)), "e")
							c.Show(
								"a mask lies in the finite set {0, …, r − 1}, so it is finite, and its card is l",
								BySets(
									made,
									MaskDef.At(r, e),
									num_segment.FiniteBelowStrict.At(r),
									finite_set.FiniteSubset.At(t, places),
									cardinality.HasSizeDef.At(t, l)))
						})
					b.Backward(
						"an l-element subset of {0, …, r − 1} is the mask of a number below 2ʳ",
						func(c *Argument, member Fact) {
							parts := c.Conjuncts(
								member,
								"t lies in {0, …, r − 1}",
								"t has l elements")
							inside, sized := parts[0], parts[1]
							a, made := c.UnpackAs[Nat](GroupPremises(inside, MaskSurjective.At(r, t)), "a")
							c.Show(
								"the digits of a are the l elements of t, so t is the mask of a number with l digits",
								By(made, sized, cardinality.CardOfSized.At(t, l), set_image.FunInImage.At(mask, level, a)))
						})
				}))
			count := arg.TermAs[Nat]("binomial(r, l)")
			arg.Show(
				"{0, …, r − 1} has binomial(r, l) subsets of l elements, and as many numbers have l digits",
				By(
					image,
					injective,
					num_segment.HasSizeBelowStrict.At(r),
					binomial.SubsetCount.At(r, l, places),
					cardinality.HasSizeImageInjEq.At(mask, level, count),
					cardinality.CardOfSized.At(level, count)))
		}),
})}
