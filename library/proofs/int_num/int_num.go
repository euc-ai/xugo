// Package int_num is the aggregator for ℤ's theory chapters: the
// families curating the integers.
//
// A family lands here when it is CLOSED IN ℤ — its statements quantify
// over int and its definitional layer reaches no further than int's own
// construction. That construction is from ℕ: an integer is a formal
// difference of naturals, int the quotient of pairs (a, b) by agreement
// of cross-sums (int_construction), every operation defined at classes.
// Two consequences shape the domain:
//
// - The elementary algebra of ℤ is checked at representatives: the
// ring, order, absolute-value and sign laws are facts of ℕ's arithmetic
// about the pairs an integer is the class of (int_ring).
// - What is NATIVE to ℤ beyond its ordered ring is everything
// discreteness gives and ℝ cannot: the ℕ↔ℤ boundary (int_embed), the
// division algorithm (int_div_rem), divisibility (int_divides) and
// congruence (int_congruence). A DERIVED operation gets its own chapter
// above the construction: int_pow is ℤ's power — the monoid power of
// its multiplication — kept out of int_construction so the
// construction itself stays power-free.
//
// ℤ's ORDER has no chapter, and that is not an omission. Its laws fall
// into three groups. Most are ordered-ring laws and so int_ring's,
// which carries the ones the corpus cites and the ones completing a
// pair it already holds; some are division facts wearing an order
// relation, and so int_div_rem's, by subject. The rest is discreteness
// — `x + &1 ≤ y ⇔ x < y` and its mirror — which is the one order fact
// ℝ does not share, so it is proved where the ℕ↔ℤ boundary already
// lives (int_embed's `Discrete`, which int_div_rem then spends
// throughout). Each group belongs to a chapter that exists; none of the
// three wants one of its own.
//
// ℕ's number theory is not defined by pushing its arguments through &
// and asking the question in ℤ:
// ℕ's divisibility, gcd, congruence and primality are defined inside ℕ
// (nat_num/nat_divides, nat_gcd, nat_cong, nat_prime). What this domain
// keeps of the crossing is the two
// transport laws, each beside the ℤ relation it lands in: divisibility's
// (int_divides.OfNumDivides) and congruence's (int_congruence.OfNumCongruent).
//
// The domain sits above nat_num and below real: ℤ inside ℝ — the reals
// that are integers and the embedding real_of_int — is real/real_int's.
//
// The blank imports below are the package's whole content: they trigger
// the families' registration into registry and give
// proofs/proofs.go one line per domain rather than one per family.
package int_num

import (
	_ "github.com/euc-ai/xugo/library/proofs/int_num/int_congruence"
	_ "github.com/euc-ai/xugo/library/proofs/int_num/int_construction"
	_ "github.com/euc-ai/xugo/library/proofs/int_num/int_div_rem"
	_ "github.com/euc-ai/xugo/library/proofs/int_num/int_divides"
	_ "github.com/euc-ai/xugo/library/proofs/int_num/int_embed"
	_ "github.com/euc-ai/xugo/library/proofs/int_num/int_pow"
	_ "github.com/euc-ai/xugo/library/proofs/int_num/int_ring"
	_ "github.com/euc-ai/xugo/library/proofs/int_num/quadratic_reciprocity"
	_ "github.com/euc-ai/xugo/library/proofs/int_num/quadratic_residue"
)
