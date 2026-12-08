// sequential.go — the sequential characterization (README, "The
// sequential characterization"): the chapter read against
// real_sequences, each limit followed along sequences, in both
// directions. A limit at a point is followed along the sequences that
// tend to the point without touching it, a limit within a set along
// those of its points, and the limits at +∞ and −∞ along the sequences
// that tend to +∞ — whose terms end up past every bound,
// `∀B. ∃N. ∀n. N ≤ n ⇒ B ≤ a(n)` — and to −∞ — below every bound,
// `∀B. ∃N. ∀n. N ≤ n ⇒ a(n) ≤ B`. One way, the limit carries every such
// sequence to a sequence tending to l; the other way, by contradiction,
// a function that carries every one so has the limit. Each −∞ member is
// its +∞ twin with the order reversed.
//
// The proofs read their limits alike. One way, the limits among the
// hypotheses are read as their ε-δ (ε-M at ±∞) and ε-N statements
// first, since unfolding the goal's real_converges_to opens every
// resident hypothesis it occurs in as well; the goal `f ∘ a ⟶ l` is
// then read as its ε-N statement, `o` unfolded so that the terms of
// f ∘ a are the values f(a(n)). The other way, the limit the hypothesis
// hands over, `f ∘ a₀ ⟶ l`, is read as its ε-N statement in the same
// way.
//
// The Argument receiver is `arg`, because the statements bind the
// sequence as `a`; a bare `a ⟶ c` is real_sequences' sequence limit,
// and `o` is the constant behind `∘`.

package real_function_limits

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/real/real_archimedean"
	"github.com/euc-ai/xugo/library/proofs/real/real_order_field"
	"github.com/euc-ai/xugo/library/proofs/real/real_ring"
	"github.com/euc-ai/xugo/library/proofs/real/real_sequences"
	"github.com/euc-ai/xugo/library/proofs/real/real_sgn_abs"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/registry"
)

// LimitAtImpSequential — a function limit carries every sequence that
// tends to the point without touching it to a sequence tending to the
// limit.
//
// Fix ε > 0. The function limit answers ε with a radius δ₀, inside whose
// punctured ball the values of f are within ε of l; the sequence limit,
// asked for δ₀ as its ε, answers with an index N₀ past which the terms
// are within δ₀ of c. Past N₀ a term is within δ₀ of c and, never being
// c, at a positive distance from it — a point of the punctured ball — so
// f carries it within ε of l.
var LimitAtImpSequential = limitAtImpSequentialThm{family.Add(registry.ProofEntry{
	Name: "LimitAtImpSequential",
	Key:  "prop_e68b287c2a246de5",
	Build: family.Theorem(Statement{
		Binders: "∀f:(real → real). ∀c l:real. ∀a:(num → real).",
		Hypotheses: []string{
			"f ⟶ l (at c)",
			"∀n:num. a(n) ≠ c",
			"a ⟶ c",
		},
		Conclusion: "f ∘ a ⟶ l",
	},
		func(
			arg *Argument,
			f *Arrow[Real, Real],
			c, l *Expr[Real],
			a *Arrow[Nat, Real],
			toL, avoid, toC Fact,
		) {
			near := arg.Unfolded(toL, RealLimitAtDef)
			approach := arg.Unfolded(toC, real_sequences.RealConvergesToDef)

			arg.Do(Unfold(real_sequences.RealConvergesToDef), Unfold(functions.ComposeApply))
			eps := arg.FixAs[Real]()
			pos := arg.Assume()
			d0, radius := arg.Obtain(
				"f ⟶ l (at c) at ε hands over a radius δ₀ inside which the values of f are within ε of l",
				"∃δ:real. &0 < δ ∧ ∀x:real. &0 < |x - c| ∧ |x - c| < δ ⇒ |f(x) - l| < ε",
				By(near.At(eps), pos))
			within := arg.Have(
				"on the punctured ball of radius δ₀ the values of f are within ε of l",
				"∀x:real. &0 < |x - c| ∧ |x - c| < δ₀ ⇒ |f(x) - l| < ε",
				By(radius))
			N0, tail := arg.Obtain(
				"a ⟶ c, asked for the positive radius δ₀ as its ε, hands "+
					"over an index N₀ past which the terms are within δ₀ of c",
				"∃N:num. ∀n:num. N ≤ n ⇒ |a(n) - c| < δ₀",
				By(approach.At(d0), radius))

			arg.Take(N0)
			n := arg.FixAs[Nat]()
			past := arg.Assume()
			point := a.Apply(n)
			inBall := arg.Have(
				"a(n) ≠ c makes a(n) − c nonzero, so |a(n) − c| is positive, "+
					"and past N₀ it is below δ₀: a(n) lies in the punctured ball",
				"&0 < |a(n) - c| ∧ |a(n) - c| < δ₀",
				By(
					real_sgn_abs.AbsPosIffNonzero.At(arg.TermAs[Real]("a(n) - c")),
					real_ring.SubEqZero.At(point, c),
					avoid.At(n),
					tail.At(n),
					past))
			arg.Show(
				"so f carries a(n) within ε of l",
				By(within.At(point), inBall))
		}),
})}

// LimitWithinImpSequential — a limit within a set carries every sequence
// of points of the set that tends to the point without touching it to a
// sequence tending to the limit.
//
// Fix ε > 0. The limit within s answers ε with a radius δ₀, at whose
// points of s on the punctured ball the values of f are within ε of l;
// the sequence limit, asked for δ₀ as its ε, answers with an index N₀
// past which the terms are within δ₀ of c. Past N₀ a term lies in s,
// within δ₀ of c and, never being c, at a positive distance from it — a
// point of s in the punctured ball — so f carries it within ε of l.
var LimitWithinImpSequential = limitWithinImpSequentialThm{family.Add(registry.ProofEntry{
	Name: "LimitWithinImpSequential",
	Key:  "prop_97d1ecf77155c786",
	Build: family.Theorem(Statement{
		Binders: "∀f:(real → real). ∀c l:real. ∀s:set(real). ∀a:(num → real).",
		Hypotheses: []string{
			"f ⟶ l (at c within s)",
			"∀n:num. a(n) ∈ s ∧ a(n) ≠ c",
			"a ⟶ c",
		},
		Conclusion: "f ∘ a ⟶ l",
	},
		func(
			arg *Argument,
			f *Arrow[Real, Real],
			c, l *Expr[Real],
			s *Expr[Set[Real]],
			a *Arrow[Nat, Real],
			toL, inSet, toC Fact,
		) {
			near := arg.Unfolded(toL, RealLimitWithinDef)
			approach := arg.Unfolded(toC, real_sequences.RealConvergesToDef)

			arg.Do(Unfold(real_sequences.RealConvergesToDef), Unfold(functions.ComposeApply))
			eps := arg.FixAs[Real]()
			pos := arg.Assume()
			d0, radius := arg.Obtain(
				"f ⟶ l (at c within s) at ε hands over a radius δ₀ at whose points "+
					"of s on the punctured ball the values of f are within ε of l",
				"∃δ:real. &0 < δ ∧ ∀x:real. x ∈ s ∧ &0 < |x - c| ∧ |x - c| < δ ⇒ |f(x) - l| < ε",
				By(near.At(eps), pos))
			within := arg.Have(
				"at the points of s on the punctured ball of radius δ₀ the values of f are within ε of l",
				"∀x:real. x ∈ s ∧ &0 < |x - c| ∧ |x - c| < δ₀ ⇒ |f(x) - l| < ε",
				By(radius))
			N0, tail := arg.Obtain(
				"a ⟶ c, asked for the positive radius δ₀ as its ε, hands "+
					"over an index N₀ past which the terms are within δ₀ of c",
				"∃N:num. ∀n:num. N ≤ n ⇒ |a(n) - c| < δ₀",
				By(approach.At(d0), radius))

			arg.Take(N0)
			n := arg.FixAs[Nat]()
			past := arg.Assume()
			point := a.Apply(n)
			inBall := arg.Have(
				"a(n) lies in s, a(n) ≠ c makes |a(n) − c| positive, and past "+
					"N₀ it is below δ₀: a(n) is a point of s in the punctured ball",
				"a(n) ∈ s ∧ &0 < |a(n) - c| ∧ |a(n) - c| < δ₀",
				By(
					real_sgn_abs.AbsPosIffNonzero.At(arg.TermAs[Real]("a(n) - c")),
					real_ring.SubEqZero.At(point, c),
					inSet.At(n),
					tail.At(n),
					past))
			arg.Show(
				"so f carries a(n) within ε of l",
				By(within.At(point), inBall))
		}),
})}

// SequentialImpLimitAt — a function that carries every sequence tending
// to c without touching it to a sequence tending to l tends to l at c.
// By contradiction: an ε the function limit fails at picks out, ball by
// ball, a sequence that f carries nowhere near l.
//
// Suppose not. Then some ε > 0 is answered by no radius: every punctured
// ball around c holds a point where f is not within ε of l. The ball of
// radius 1/(n + 1) holds one for each n, and choosing one for each n is a
// sequence that never touches c and tends to it, its n-th term being
// within 1/(n + 1) of c. The hypothesis carries it to a sequence of
// values tending to l, so past some index those values are within ε of
// l — and at that index the value is not.
var SequentialImpLimitAt = sequentialImpLimitAtThm{family.Add(registry.ProofEntry{
	Name: "SequentialImpLimitAt",
	Key:  "prop_52d894245b7ae389",
	Build: family.Sections(Statement{
		Binders: "∀f:(real → real). ∀c l:real.",
		Hypotheses: []string{
			"∀a:(num → real). (∀n:num. a(n) ≠ c) ∧ a ⟶ c ⇒ f ∘ a ⟶ l",
		},
		Conclusion: "f ⟶ l (at c)",
	},
		func(ctx *Script, headline string) *GoalStackNode {
			// The ε the definition fails at, then one bad point in each ball of
			// radius 1/(n + 1).
			badSequence := ctx.Lemma(Statement{
				Binders: "∀f:(real → real). ∀c l:real.",
				Hypotheses: []string{
					"¬(f ⟶ l (at c))",
				},
				Conclusion: "∃ε:real. " +
					"    &0 < ε ∧ " +
					"    (∃a:(num → real). ∀n:num. " +
					"        &0 < |a(n) - c| ∧ |a(n) - c| < real_inv(&n + &1) ∧ ¬(|f(a(n)) - l| < ε))",
			},
				func(arg *Argument, f *Arrow[Real, Real], c, l *Expr[Real], notLimit Fact) {
					fails := arg.Unfolded(notLimit, RealLimitAtDef)
					eps, failing := arg.Obtain(
						"f ⟶ l (at c) failing, some ε > 0 is answered by no radius: every "+
							"punctured ball around c holds a point where f is not within ε of l",
						"∃ε:real. &0 < ε ∧ ∀δ:real. &0 < δ ⇒ ∃x:real. (&0 < |x - c| ∧ |x - c| < δ) ∧ ¬(|f(x) - l| < ε)",
						By(fails))
					everyBall := arg.Have(
						"every punctured ball around c holds such a point",
						"∀δ:real. &0 < δ ⇒ ∃x:real. &0 < |x - c| ∧ |x - c| < δ ∧ ¬(|f(x) - l| < ε₀)",
						By(failing))
					pointPerIndex := arg.Have(
						"for each n the ball of radius 1/(n + 1) holds one",
						"∀n:num. ∃x:real. (&0 < |x - c| ∧ |x - c| < real_inv(&n + &1)) ∧ ¬(|f(x) - l| < ε₀)",
						Derive(func(b *Argument) {
							b.FixAs[Nat]()
							positive := b.Have(
								"1/(n + 1) is a positive radius, n + 1 being positive",
								"&0 < real_inv(&n + &1)",
								ByArith(real_order_field.InvPos.At(b.TermAs[Real]("&n + &1"))))
							b.Show(
								"so the punctured ball of that radius holds a point where f is not within ε of l",
								By(everyBall.At(b.TermAs[Real]("real_inv(&n + &1)")), positive))
						}))
					chosen := arg.Have(
						"choosing one point for each n is a sequence",
						"∃a:(num → real). ∀n:num. "+
							"    (&0 < |a(n) - c| ∧ |a(n) - c| < real_inv(&n + &1)) ∧ ¬(|f(a(n)) - l| < ε₀)",
						By(pointPerIndex))
					arg.Take(eps)
					arg.Show(
						"ε is positive, and that sequence is the one asked for",
						By(failing, chosen))
				})

			return ctx.Theorem(headline,
				func(arg *Argument, f *Arrow[Real, Real], c, l *Expr[Real], sequential Fact) {
					notLimit := arg.SupposeNot()
					eps, badEps := arg.Obtain(
						"then some ε > 0 has a sequence closing in on c at whose terms f is not within ε of l",
						"∃ε:real. "+
							"    &0 < ε ∧ "+
							"    ∃a:(num → real). ∀n:num. "+
							"        (&0 < |a(n) - c| ∧ |a(n) - c| < real_inv(&n + &1)) ∧ ¬(|f(a(n)) - l| < ε)",
						By(At(badSequence, f, c, l), notLimit))
					a0, badPoint := arg.Obtain(
						"call that sequence a₀",
						"∃a:(num → real). ∀n:num. "+
							"    (&0 < |a(n) - c| ∧ |a(n) - c| < real_inv(&n + &1)) ∧ ¬(|f(a(n)) - l| < ε₀)",
						By(badEps))

					avoid := arg.Have(
						"no term of a₀ is c: each lies at a positive distance from it",
						"∀n:num. a₀(n) ≠ c",
						Derive(func(b *Argument) {
							n := b.FixAs[Nat]()
							b.Show(
								"|a₀(n) − c| is positive, so a₀(n) − c is nonzero",
								By(
									badPoint.At(n),
									real_sgn_abs.AbsPosIffNonzero.At(b.TermAs[Real]("a₀(n) - c")),
									real_ring.SubEqZero.At(b.TermAs[Real]("a₀(n)"), c)))
						}))
					tends := arg.Have(
						"a₀ ⟶ c, its n-th term lying within 1/(n + 1) of c",
						"a₀ ⟶ c",
						By(real_sequences.WithinReciprocalConverges, badPoint))
					carried := arg.Have(
						"so f carries a₀ to a sequence tending to l",
						"f ∘ a₀ ⟶ l",
						By(sequential.At(a0), avoid, tends))

					valuesApproach := arg.Unfolded(
						arg.Unfolded(carried, real_sequences.RealConvergesToDef), functions.ComposeApply)
					N0, tail := arg.ObtainAs[Nat](
						"asked for ε₀, it hands over an index N₀ past which the values are within ε₀ of l",
						"∃N:num. ∀n:num. N ≤ n ⇒ |f(a₀(n)) - l| < ε₀",
						By(valuesApproach.At(eps), badEps))
					arg.Show(
						"at N₀ itself the value f(a₀(N₀)) is within ε₀ of l, and it is not",
						By(tail.At(N0), badPoint.At(N0), nat_order.LessEqRefl.At(N0)))
				})
		}),
})}

// SequentialImpLimitWithin — a function that carries every sequence of
// points of s tending to c without touching it to a sequence tending to
// l tends to l at c within s. By contradiction: an ε the limit within s
// fails at picks out, ball by ball, a sequence of points of s that f
// carries nowhere near l.
//
// Suppose not. Then some ε > 0 is answered by no radius: every punctured
// ball around c holds a point of s where f is not within ε of l. The ball
// of radius 1/(n + 1) holds one for each n, and choosing one for each n
// is a sequence of points of s that never touches c and tends to it, its
// n-th term being within 1/(n + 1) of c. The hypothesis carries it to a
// sequence of values tending to l, so past some index those values are
// within ε of l — and at that index the value is not.
var SequentialImpLimitWithin = sequentialImpLimitWithinThm{family.Add(registry.ProofEntry{
	Name: "SequentialImpLimitWithin",
	Key:  "prop_c3261a9d7d8c91b7",
	Build: family.Sections(Statement{
		Binders: "∀f:(real → real). ∀c l:real. ∀s:set(real).",
		Hypotheses: []string{
			"∀a:(num → real). (∀n:num. a(n) ∈ s ∧ a(n) ≠ c) ∧ a ⟶ c ⇒ f ∘ a ⟶ l",
		},
		Conclusion: "f ⟶ l (at c within s)",
	},
		func(ctx *Script, headline string) *GoalStackNode {
			// The ε the definition fails at, then one bad point of s in each
			// ball of radius 1/(n + 1).
			badSequence := ctx.Lemma(Statement{
				Binders: "∀f:(real → real). ∀c l:real. ∀s:set(real).",
				Hypotheses: []string{
					"¬(f ⟶ l (at c within s))",
				},
				Conclusion: "∃ε:real. " +
					"    &0 < ε ∧ " +
					"    (∃a:(num → real). ∀n:num. " +
					"        a(n) ∈ s ∧ &0 < |a(n) - c| ∧ |a(n) - c| < real_inv(&n + &1) ∧ ¬(|f(a(n)) - l| < ε))",
			},
				func(arg *Argument, f *Arrow[Real, Real], c, l *Expr[Real], s *Expr[Set[Real]], notLimit Fact) {
					fails := arg.Unfolded(notLimit, RealLimitWithinDef)
					eps, failing := arg.Obtain(
						"f ⟶ l (at c within s) failing, no radius answers some ε > 0: every "+
							"punctured ball around c holds a point of s where f is not within ε of l",
						"∃ε:real. "+
							"    &0 < ε ∧ ∀δ:real. &0 < δ ⇒ ∃x:real. (x ∈ s ∧ &0 < |x - c| ∧ |x - c| < δ) ∧ ¬(|f(x) - l| < ε)",
						By(fails))
					everyBall := arg.Have(
						"every punctured ball around c holds such a point of s",
						"∀δ:real. &0 < δ ⇒ ∃x:real. x ∈ s ∧ &0 < |x - c| ∧ |x - c| < δ ∧ ¬(|f(x) - l| < ε₀)",
						By(failing))
					pointPerIndex := arg.Have(
						"for each n the ball of radius 1/(n + 1) holds one",
						"∀n:num. ∃x:real. (x ∈ s ∧ &0 < |x - c| ∧ |x - c| < real_inv(&n + &1)) ∧ ¬(|f(x) - l| < ε₀)",
						Derive(func(b *Argument) {
							b.FixAs[Nat]()
							positive := b.Have(
								"1/(n + 1) is a positive radius, n + 1 being positive",
								"&0 < real_inv(&n + &1)",
								ByArith(real_order_field.InvPos.At(b.TermAs[Real]("&n + &1"))))
							b.Show(
								"so the punctured ball of that radius holds a point of s where f is not within ε of l",
								By(everyBall.At(b.TermAs[Real]("real_inv(&n + &1)")), positive))
						}))
					chosen := arg.Have(
						"choosing one point for each n is a sequence",
						"∃a:(num → real). ∀n:num. "+
							"    (a(n) ∈ s ∧ &0 < |a(n) - c| ∧ |a(n) - c| < real_inv(&n + &1)) ∧ ¬(|f(a(n)) - l| < ε₀)",
						By(pointPerIndex))
					arg.Take(eps)
					arg.Show(
						"ε is positive, and that sequence is the one asked for",
						By(failing, chosen))
				})

			return ctx.Theorem(headline,
				func(arg *Argument, f *Arrow[Real, Real], c, l *Expr[Real], s *Expr[Set[Real]], sequential Fact) {
					notLimit := arg.SupposeNot()
					eps, badEps := arg.Obtain(
						"then some ε > 0 has a sequence of points of s "+
							"closing in on c at whose terms f is not within ε of l",
						"∃ε:real. "+
							"    &0 < ε ∧ "+
							"    ∃a:(num → real). ∀n:num. "+
							"        (a(n) ∈ s ∧ &0 < |a(n) - c| ∧ |a(n) - c| < real_inv(&n + &1)) ∧ ¬(|f(a(n)) - l| < ε)",
						By(At(badSequence, f, c, l, s), notLimit))
					a0, badPoint := arg.Obtain(
						"call that sequence a₀",
						"∃a:(num → real). ∀n:num. "+
							"    (a(n) ∈ s ∧ &0 < |a(n) - c| ∧ |a(n) - c| < real_inv(&n + &1)) ∧ ¬(|f(a(n)) - l| < ε₀)",
						By(badEps))

					avoid := arg.Have(
						"every term of a₀ is a point of s other than c: each lies in s at a positive distance from c",
						"∀n:num. a₀(n) ∈ s ∧ a₀(n) ≠ c",
						Derive(func(b *Argument) {
							n := b.FixAs[Nat]()
							b.Show(
								"a₀(n) lies in s, and |a₀(n) − c| is positive, so a₀(n) − c is nonzero",
								By(
									badPoint.At(n),
									real_sgn_abs.AbsPosIffNonzero.At(b.TermAs[Real]("a₀(n) - c")),
									real_ring.SubEqZero.At(b.TermAs[Real]("a₀(n)"), c)))
						}))
					tends := arg.Have(
						"a₀ ⟶ c, its n-th term lying within 1/(n + 1) of c",
						"a₀ ⟶ c",
						By(real_sequences.WithinReciprocalConverges, badPoint))
					carried := arg.Have(
						"so f carries a₀ to a sequence tending to l",
						"f ∘ a₀ ⟶ l",
						By(sequential.At(a0), avoid, tends))

					valuesApproach := arg.Unfolded(
						arg.Unfolded(carried, real_sequences.RealConvergesToDef), functions.ComposeApply)
					N0, tail := arg.ObtainAs[Nat](
						"asked for ε₀, it hands over an index N₀ past which the values are within ε₀ of l",
						"∃N:num. ∀n:num. N ≤ n ⇒ |f(a₀(n)) - l| < ε₀",
						By(valuesApproach.At(eps), badEps))
					arg.Show(
						"at N₀ itself the value f(a₀(N₀)) is within ε₀ of l, and it is not",
						By(tail.At(N0), badPoint.At(N0), nat_order.LessEqRefl.At(N0)))
				})
		}),
})}

// LimitAtPosInfinityImpSequential — a function limit at +∞ carries every
// sequence that tends to +∞ to a sequence tending to the limit.
//
// Fix ε > 0. The function limit answers ε with a bound M₀ past which the
// values of f are within ε of l; the sequence, asked to pass M₀ + 1,
// answers with an index N₀ past which its terms are at least M₀ + 1. Past
// N₀ a term therefore lies beyond M₀, so f carries it within ε of l.
var LimitAtPosInfinityImpSequential = limitAtPosInfinityImpSequentialThm{family.Add(registry.ProofEntry{
	Name: "LimitAtPosInfinityImpSequential",
	Key:  "prop_273e78a046ef7f8e",
	Build: family.Theorem(Statement{
		Binders: "∀f:(real → real). ∀l:real. ∀a:(num → real).",
		Hypotheses: []string{
			"f ⟶ l (at +∞)",
			"∀B:real. ∃N:num. ∀n:num. N ≤ n ⇒ B ≤ a(n)",
		},
		Conclusion: "f ∘ a ⟶ l",
	},
		func(
			arg *Argument,
			f *Arrow[Real, Real],
			l *Expr[Real],
			a *Arrow[Nat, Real],
			toL, unbounded Fact,
		) {
			far := arg.Unfolded(toL, RealLimitAtPosInfinityDef)

			arg.Do(Unfold(real_sequences.RealConvergesToDef), Unfold(functions.ComposeApply))
			eps := arg.FixAs[Real]()
			pos := arg.Assume()
			_, beyond := arg.Obtain(
				"f ⟶ l (at +∞) at ε hands over a bound M₀ past which the values of f are within ε of l",
				"∃M:real. ∀x:real. M < x ⇒ |f(x) - l| < ε",
				By(far.At(eps), pos))
			// One past M₀, because the terms reach a bound only weakly, B ≤ a(n),
			// while f asks that M₀ be passed strictly, M₀ < x.
			N0, tail := arg.Obtain(
				"a tends to +∞: asked to pass M₀ + 1, it hands over "+
					"an index N₀ past which the terms are at least M₀ + 1",
				"∃N:num. ∀n:num. N ≤ n ⇒ M₀ + &1 ≤ a(n)",
				By(unbounded.At(arg.TermAs[Real]("M₀ + &1"))))

			arg.Take(N0)
			n := arg.FixAs[Nat]()
			past := arg.Assume()
			arg.Show(
				"past N₀ the term a(n) is at least M₀ + 1, so beyond M₀, and f carries it within ε of l",
				ByArith(beyond.At(a.Apply(n)), tail.At(n), past))
		}),
})}

// LimitAtNegInfinityImpSequential — a function limit at −∞ carries every
// sequence that tends to −∞ to a sequence tending to the limit.
//
// Fix ε > 0. The function limit answers ε with a bound M₀ below which the
// values of f are within ε of l; the sequence, asked to fall below M₀ − 1,
// answers with an index N₀ past which its terms are at most M₀ − 1. Past
// N₀ a term therefore lies below M₀, so f carries it within ε of l.
var LimitAtNegInfinityImpSequential = limitAtNegInfinityImpSequentialThm{family.Add(registry.ProofEntry{
	Name: "LimitAtNegInfinityImpSequential",
	Key:  "prop_9da75b50e920b80",
	Build: family.Theorem(Statement{
		Binders: "∀f:(real → real). ∀l:real. ∀a:(num → real).",
		Hypotheses: []string{
			"f ⟶ l (at -∞)",
			"∀B:real. ∃N:num. ∀n:num. N ≤ n ⇒ a(n) ≤ B",
		},
		Conclusion: "f ∘ a ⟶ l",
	},
		func(
			arg *Argument,
			f *Arrow[Real, Real],
			l *Expr[Real],
			a *Arrow[Nat, Real],
			toL, unbounded Fact,
		) {
			far := arg.Unfolded(toL, RealLimitAtNegInfinityDef)

			arg.Do(Unfold(real_sequences.RealConvergesToDef), Unfold(functions.ComposeApply))
			eps := arg.FixAs[Real]()
			pos := arg.Assume()
			_, below := arg.Obtain(
				"f ⟶ l (at -∞) at ε hands over a bound M₀ below which the values of f are within ε of l",
				"∃M:real. ∀x:real. x < M ⇒ |f(x) - l| < ε",
				By(far.At(eps), pos))
			// One below M₀, because the terms reach down to a bound only weakly,
			// a(n) ≤ B, while f asks to be strictly below M₀, x < M₀.
			N0, tail := arg.Obtain(
				"a tends to −∞: asked to fall below M₀ − 1, it hands "+
					"over an index N₀ past which the terms are at most M₀ − 1",
				"∃N:num. ∀n:num. N ≤ n ⇒ a(n) ≤ M₀ - &1",
				By(unbounded.At(arg.TermAs[Real]("M₀ - &1"))))

			arg.Take(N0)
			n := arg.FixAs[Nat]()
			past := arg.Assume()
			arg.Show(
				"past N₀ the term a(n) is at most M₀ − 1, so below M₀, and f carries it within ε of l",
				ByArith(below.At(a.Apply(n)), tail.At(n), past))
		}),
})}

// SequentialImpLimitAtPosInfinity — a function that carries every sequence
// tending to +∞ to a sequence tending to l tends to l at +∞. By
// contradiction: an ε the limit fails at picks out, past each natural, a
// point where f is not within ε of l.
//
// Suppose not. Then some ε > 0 is answered by no bound: past every M lies
// a point where f is not within ε of l. Past each natural n lies one, and
// choosing one for each n is a sequence whose n-th term exceeds n, so it
// tends to +∞: a bound B is reached by some natural N, and past N every
// term exceeds a natural at least N. The hypothesis carries it to a
// sequence of values tending to l, so past some index those values are
// within ε of l — and at that index the value is not.
var SequentialImpLimitAtPosInfinity = sequentialImpLimitAtPosInfinityThm{family.Add(registry.ProofEntry{
	Name: "SequentialImpLimitAtPosInfinity",
	Key:  "prop_337d690a61879bbb",
	Build: family.Sections(Statement{
		Binders: "∀f:(real → real). ∀l:real.",
		Hypotheses: []string{
			"∀a:(num → real). (∀B:real. ∃N:num. ∀n:num. N ≤ n ⇒ B ≤ a(n)) ⇒ f ∘ a ⟶ l",
		},
		Conclusion: "f ⟶ l (at +∞)",
	},
		func(ctx *Script, headline string) *GoalStackNode {
			// The ε the definition fails at, then one bad point past each natural.
			badSequence := ctx.Lemma(Statement{
				Binders: "∀f:(real → real). ∀l:real.",
				Hypotheses: []string{
					"¬(f ⟶ l (at +∞))",
				},
				Conclusion: "∃ε:real. &0 < ε ∧ (∃a:(num → real). ∀n:num. &n < a(n) ∧ ¬(|f(a(n)) - l| < ε))",
			},
				func(arg *Argument, f *Arrow[Real, Real], l *Expr[Real], notLimit Fact) {
					fails := arg.Unfolded(notLimit, RealLimitAtPosInfinityDef)
					eps, failing := arg.Obtain(
						"f ⟶ l (at +∞) failing, some ε > 0 is answered by no bound: "+
							"past every M lies a point where f is not within ε of l",
						"∃ε:real. &0 < ε ∧ ∀M:real. ∃x:real. M < x ∧ ¬(|f(x) - l| < ε)",
						By(fails))
					pointPerIndex := arg.Have(
						"in particular, past each natural n lies such a point",
						"∀n:num. ∃x:real. &n < x ∧ ¬(|f(x) - l| < ε₀)",
						By(failing))
					chosen := arg.Have(
						"choosing one point for each n is a sequence",
						"∃a:(num → real). ∀n:num. &n < a(n) ∧ ¬(|f(a(n)) - l| < ε₀)",
						By(pointPerIndex))
					arg.Take(eps)
					arg.Show(
						"ε is positive, and that sequence is the one asked for",
						By(failing, chosen))
				})

			return ctx.Theorem(headline,
				func(arg *Argument, f *Arrow[Real, Real], l *Expr[Real], sequential Fact) {
					notLimit := arg.SupposeNot()
					eps, badEps := arg.Obtain(
						"then some ε > 0 has a sequence, its n-th term past n, at whose terms f is not within ε of l",
						"∃ε:real. &0 < ε ∧ (∃a:(num → real). ∀n:num. &n < a(n) ∧ ¬(|f(a(n)) - l| < ε))",
						By(At(badSequence, f, l), notLimit))
					a0, badPoint := arg.Obtain(
						"call that sequence a₀",
						"∃a:(num → real). ∀n:num. &n < a(n) ∧ ¬(|f(a(n)) - l| < ε₀)",
						By(badEps))

					tends := arg.Have(
						"a₀ tends to +∞, its n-th term lying past n",
						"∀B:real. ∃N:num. ∀n:num. N ≤ n ⇒ B ≤ a₀(n)",
						Derive(func(b *Argument) {
							bound := b.FixAs[Real]()
							N0, above := b.ObtainAs[Nat](
								"some natural N₀ is at least B",
								"∃N:num. B ≤ &N",
								By(real_archimedean.ExistsNumAbove.At(bound)))
							b.Take(N0)
							n := b.FixAs[Nat]()
							past := b.Assume()
							b.Show(
								"a₀(n) lies past n, and n is at least N₀, which is at least B",
								ByArith(above, badPoint.At(n), past))
						}))
					carried := arg.Have(
						"so f carries a₀ to a sequence tending to l",
						"f ∘ a₀ ⟶ l",
						By(sequential.At(a0), tends))

					valuesApproach := arg.Unfolded(
						arg.Unfolded(carried, real_sequences.RealConvergesToDef), functions.ComposeApply)
					N0, tail := arg.ObtainAs[Nat](
						"asked for ε₀, it hands over an index N₀ past which the values are within ε₀ of l",
						"∃N:num. ∀n:num. N ≤ n ⇒ |f(a₀(n)) - l| < ε₀",
						By(valuesApproach.At(eps), badEps))
					arg.Show(
						"at N₀ itself the value f(a₀(N₀)) is within ε₀ of l, and it is not",
						By(tail.At(N0), badPoint.At(N0), nat_order.LessEqRefl.At(N0)))
				})
		}),
})}

// SequentialImpLimitAtNegInfinity — a function that carries every sequence
// tending to −∞ to a sequence tending to l tends to l at −∞. By
// contradiction: an ε the limit fails at picks out, below each −n, a point
// where f is not within ε of l.
//
// Suppose not. Then some ε > 0 is answered by no bound: below every M lies
// a point where f is not within ε of l. Below each −n lies one, and
// choosing one for each n is a sequence whose n-th term is below −n, so it
// tends to −∞: some natural N is at least −B, and past N every term lies
// below −n, which is at most −N, so at most B. The hypothesis carries it to
// a sequence of values tending to l, so past some index those values are
// within ε of l — and at that index the value is not.
var SequentialImpLimitAtNegInfinity = sequentialImpLimitAtNegInfinityThm{family.Add(registry.ProofEntry{
	Name: "SequentialImpLimitAtNegInfinity",
	Key:  "prop_428a8f27fdcf6c6e",
	Build: family.Sections(Statement{
		Binders: "∀f:(real → real). ∀l:real.",
		Hypotheses: []string{
			"∀a:(num → real). (∀B:real. ∃N:num. ∀n:num. N ≤ n ⇒ a(n) ≤ B) ⇒ f ∘ a ⟶ l",
		},
		Conclusion: "f ⟶ l (at -∞)",
	},
		func(ctx *Script, headline string) *GoalStackNode {
			// The ε the definition fails at, then one bad point below each −n.
			badSequence := ctx.Lemma(Statement{
				Binders: "∀f:(real → real). ∀l:real.",
				Hypotheses: []string{
					"¬(f ⟶ l (at -∞))",
				},
				Conclusion: "∃ε:real. &0 < ε ∧ (∃a:(num → real). ∀n:num. a(n) < -&n ∧ ¬(|f(a(n)) - l| < ε))",
			},
				func(arg *Argument, f *Arrow[Real, Real], l *Expr[Real], notLimit Fact) {
					fails := arg.Unfolded(notLimit, RealLimitAtNegInfinityDef)
					eps, failing := arg.Obtain(
						"f ⟶ l (at -∞) failing, some ε > 0 is answered by no bound: "+
							"below every M lies a point where f is not within ε of l",
						"∃ε:real. &0 < ε ∧ ∀M:real. ∃x:real. x < M ∧ ¬(|f(x) - l| < ε)",
						By(fails))
					pointPerIndex := arg.Have(
						"in particular, below each −n lies such a point",
						"∀n:num. ∃x:real. x < -&n ∧ ¬(|f(x) - l| < ε₀)",
						By(failing))
					chosen := arg.Have(
						"choosing one point for each n is a sequence",
						"∃a:(num → real). ∀n:num. a(n) < -&n ∧ ¬(|f(a(n)) - l| < ε₀)",
						By(pointPerIndex))
					arg.Take(eps)
					arg.Show(
						"ε is positive, and that sequence is the one asked for",
						By(failing, chosen))
				})

			return ctx.Theorem(headline,
				func(arg *Argument, f *Arrow[Real, Real], l *Expr[Real], sequential Fact) {
					notLimit := arg.SupposeNot()
					eps, badEps := arg.Obtain(
						"then some ε > 0 has a sequence, its n-th term below −n, at whose terms f is not within ε of l",
						"∃ε:real. &0 < ε ∧ (∃a:(num → real). ∀n:num. a(n) < -&n ∧ ¬(|f(a(n)) - l| < ε))",
						By(At(badSequence, f, l), notLimit))
					a0, badPoint := arg.Obtain(
						"call that sequence a₀",
						"∃a:(num → real). ∀n:num. a(n) < -&n ∧ ¬(|f(a(n)) - l| < ε₀)",
						By(badEps))

					tends := arg.Have(
						"a₀ tends to −∞, its n-th term lying below −n",
						"∀B:real. ∃N:num. ∀n:num. N ≤ n ⇒ a₀(n) ≤ B",
						Derive(func(b *Argument) {
							b.FixAs[Real]()
							N0, above := b.ObtainAs[Nat](
								"some natural N₀ is at least −B",
								"∃N:num. -B ≤ &N",
								By(real_archimedean.ExistsNumAbove.At(b.TermAs[Real]("-B"))))
							b.Take(N0)
							n := b.FixAs[Nat]()
							past := b.Assume()
							b.Show(
								"a₀(n) lies below −n, and n is at least N₀, which is at least −B",
								ByArith(above, badPoint.At(n), past))
						}))
					carried := arg.Have(
						"so f carries a₀ to a sequence tending to l",
						"f ∘ a₀ ⟶ l",
						By(sequential.At(a0), tends))

					valuesApproach := arg.Unfolded(
						arg.Unfolded(carried, real_sequences.RealConvergesToDef), functions.ComposeApply)
					N0, tail := arg.ObtainAs[Nat](
						"asked for ε₀, it hands over an index N₀ past which the values are within ε₀ of l",
						"∃N:num. ∀n:num. N ≤ n ⇒ |f(a₀(n)) - l| < ε₀",
						By(valuesApproach.At(eps), badEps))
					arg.Show(
						"at N₀ itself the value f(a₀(N₀)) is within ε₀ of l, and it is not",
						By(tail.At(N0), badPoint.At(N0), nat_order.LessEqRefl.At(N0)))
				})
		}),
})}
