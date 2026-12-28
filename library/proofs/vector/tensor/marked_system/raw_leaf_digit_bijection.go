package marked_system

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_places/number_field_places"
	"github.com/euc-ai/xugo/library/registry"
)

// RawLeafDigitBijection — the letters at a raw leaf correspond to the active
// residue digits. Synthesis specifies one local class at every prime, and
// expansion recovers the digits of a letter up to each prescribed length.
var RawLeafDigitBijection = rawLeafDigitBijectionThm{family.Add(registry.ProofEntry{
	Name: "RawLeafDigitBijection",
	Key:  "prop_29021ad4aeb42b9d",
	Build: family.Theorem(Statement{
		Binders: "∀E:field_ops(complex). " +
			"∀Θ:set(real). " +
			"∀x:real. " +
			"∀G p d H:num. " +
			"∀δ:complex. " +
			"∀μ:(num → num → num → complex). " +
			"∀B:tree_packet. " +
			"∀l:num. " +
			"∀S:set(set(complex)). " +
			"∀R:(set(complex) → set(complex)).",
		Hypotheses: []string{
			"batch_ring_on(E, Θ, x, G, δ, μ)",
			"tree_packet_on(E, x, G, B)",
			"packet_raw(E, x, G, p, d, H, μ, B)",
			"l ≤ window_far_leaves(x)",
			"finite(S)",
			"∀P:set(complex). P ∈ S ⇒ nf_prime(E, P)",
			"∀P:set(complex). P ∈ S ⇒ nf_order(E, P, δ) = 1",
			"δ ≠ &0",
			"calibration_batch(G) ≠ 0",
			"∀P:set(complex). nf_prime(E, P) ∧ P ∉ S ⇒ «L»(P) = 0",
			"∀P:set(complex). " +
				"    P ∈ S ⇒ ∀c:complex. c ∈ nf_integers(E).carrier ⇒ ∃!z:complex. «digit»(P, z) ∧ c - z ∈ P",
		},
		Conclusion: "(∀D:(set(complex) → num → complex). " +
			"    «valid»(D) ⇒ ∃!a:num. a ∈ B.letters(l) ∧ «fits»(a, D)) ∧ " +
			"(∀a:num. " +
			"    a ∈ B.letters(l) ⇒ " +
			"    ∃D:(set(complex) → num → complex). " +
			"        «valid»(D) ∧ " +
			"        «fits»(a, D) ∧ " +
			"        (∀F:(set(complex) → num → complex). " +
			"            «valid»(F) ∧ «fits»(a, F) ⇒ ∀P:set(complex). P ∈ S ⇒ «agree»(P, F(P), D(P))))",
		Abbrev: Abbrev{
			{Name: "digits", Text: "raw_digits(E, G, p, d, H)"},
			{Name: "L", Text: "λP:set(complex). div(«digits»(P), COND(l = 0, 2, 2 * window_far_leaves(x)))"},
			{Name: "vectors", Text: "batch_vectors(E, calibration_batch(G))"},
			{Name: "transform", Text: "batch_apply(calibration_batch(G), μ(l))"},
			{Name: "rep", Text: "λa:num. «transform»(B.decode(l, a))"},
			{Name: "lift", Text: "λj:num. λz:complex. λi:num. " +
				"    COND(i = rem(j, calibration_batch(G)), " +
				"        z * monoid_pow(complex_mul, &1, δ, div(j, calibration_batch(G))), " +
				"        &0)"},
			{Name: "terms", Text: "λf:(num → complex). λi j:num. «lift»(j, f(j), i)"},
			{Name: "sum", Text: "λk:num. λf:(num → complex). λi:num. " +
				"    module_sum(complex_add, &0, {j:num | j < k}, «terms»(f, i))"},
			{Name: "digit", Text: "λP:set(complex). λz:complex. z ∈ R(P) ∧ z ∈ nf_integers(E).carrier"},
			{Name: "prefix", Text: "λP:set(complex). λf:(num → complex). ∀j:num. " +
				"    j < «L»(P) ⇒ «digit»(P, f(j))"},
			{Name: "rest", Text: "λa:num. λP:set(complex). λf:(num → complex). λi:num. " +
				"    «rep»(a, i) - «sum»(«L»(P), f, i)"},
			{Name: "matches", Text: "λa:num. λP:set(complex). λf:(num → complex). " +
				"    «rest»(a, P, f) ∈ batch_digit_ideal(E, P, calibration_batch(G), «L»(P))"},
			{Name: "valid", Text: "λD:(set(complex) → num → complex). ∀P:set(complex). " +
				"    P ∈ S ⇒ «prefix»(P, D(P))"},
			{Name: "fits", Text: "λa:num. λD:(set(complex) → num → complex). ∀P:set(complex). " +
				"    P ∈ S ⇒ «matches»(a, P, D(P))"},
			{Name: "agree", Text: "λP:set(complex). λf g:(num → complex). ∀j:num. j < «L»(P) ⇒ f(j) = g(j)"},
			{Name: "sums", Text: "λD:(set(complex) → num → complex). λP:set(complex). «sum»(«L»(P), D(P))"},
			{Name: "expands", Text: "λa:num. λP:set(complex). λf:(num → complex). " +
				"    «prefix»(P, f) ∧ «matches»(a, P, f)"},
			{Name: "canonical", Text: "λa:num. λP:set(complex). λf:(num → complex). " +
				"    «expands»(a, P, f) ∧ (∀g:(num → complex). «expands»(a, P, g) ⇒ «agree»(P, g, f))"},
		},
	},
		func(
			arg *Argument,
			E *Expr[FieldOps[Complex]],
			Θ *Expr[Set[Real]],
			x *Expr[Real],
			G, p, d, H *Expr[Nat],
			δ *Expr[Complex],
			μ *Expr[Fun3[Nat, Nat, Nat, Complex]],
			B *Expr[TreePacket],
			l *Expr[Nat],
			S *Expr[Set[Set[Complex]]],
			R *Arrow[Set[Complex], Set[Complex]],
			batch, packet, raw, leaf, finite, primes, order, nonzero, width, support, residues Fact,
		) {
			N := arg.TermAs[Nat]("calibration_batch(G)")
			ring := arg.Unfolded(batch, BatchRingOnDef)
			host := arg.Have(
				"The batch field is a number field",
				"nf_host(E)",
				By(ring, number_field_places.NfGaloisDef.At(E)))
			integral := arg.Have(
				"The common parameter is integral",
				"δ ∈ nf_integers(E).carrier",
				By(ring))
			images := arg.Have(
				"Each transformed letter is an integral batch",
				"∀a:num. a ∈ B.letters(l) ⇒ «rep»(a) ∈ «vectors»",
				By(batch, packet, leaf, RawLeafIntegral))
			arg.Show(
				"Synthesis and expansion identify the letters with the active digits",
				SplitConj(
					Case(
						"Prescribe the digits and find the unique letter",
						Derive(func(b *Argument) {
							b.FixAs[Fun2[Set[Complex], Nat, Complex]]("D")
							valid := b.Assume()
							sums := b.Have(
								"The local digit sums are integral batches",
								"∀P:set(complex). P ∈ S ⇒ «sums»(D, P) ∈ «vectors»",
								Derive(func(c *Argument) {
									P := c.FixAs[Set[Complex]]("P")
									active := c.Assume()
									digits := c.TermAs[Fun[Nat, Complex]]("D(P)")
									length := c.TermAs[Nat]("«L»(P)")
									c.Show(
										"Synthesize the integral digits up to the prescribed length",
										By(
											host,
											active,
											primes.At(P),
											width,
											integral,
											nonzero,
											order.At(P),
											valid.At(P),
											BatchDigitSynthesis.At(E, P, N, δ, digits, length)))
								}))
							equivalent := b.Have(
								"Requiring the representative to be integral leaves the same letters",
								"∀a:num. "+
									"    a ∈ B.letters(l) ∧ «fits»(a, D) ⇔ a ∈ B.letters(l) ∧ («rep»(a) ∈ «vectors» ∧ «fits»(a, D))",
								By(images))
							values := b.TermAs[Fun2[Set[Complex], Nat, Complex]]("«sums»(D)")
							b.Show(
								"The raw alphabet represents these classes exactly once",
								Simp(Fwd(equivalent)),
								By(
									host,
									packet,
									raw,
									leaf,
									finite,
									primes,
									support,
									sums,
									RawLeafRepresentatives.At(E, x, G, p, d, H, μ, B, l, S, values)))
						})),
					Case(
						"Recover the digits of a given letter",
						Derive(func(b *Argument) {
							a := b.FixAs[Nat]("a")
							letter := b.Assume()
							local := b.Have(
								"At each prime the transformed letter has a unique digit prefix",
								"∀P:set(complex). P ∈ S ⇒ ∃f:(num → complex). «canonical»(a, P, f)",
								Derive(func(c *Argument) {
									P := c.FixAs[Set[Complex]]("P")
									active := c.Assume()
									v := c.TermAs[Fun[Nat, Complex]]("«rep»(a)")
									length := c.TermAs[Nat]("«L»(P)")
									c.Show(
										"Expand the integral batch using the specified residue representatives",
										By(
											host,
											active,
											primes.At(P),
											width,
											integral,
											nonzero,
											order.At(P),
											residues.At(P),
											letter,
											images.At(a),
											BatchDigitExpansion.At(E, P, N, δ, R.Apply(P), v, length)))
								}))
							D, chosen := b.ObtainAs[Fun2[Set[Complex], Nat, Complex]](
								"Choose these expansions simultaneously",
								"∃D:(set(complex) → num → complex). ∀P:set(complex). P ∈ S ⇒ «canonical»(a, P, D(P))",
								By(local))
							b.Take(D)
							b.Show(
								"Read the local conditions and uniqueness on each prefix",
								SplitConjAll(
									Case(
										"Every active digit is an integral residue representative",
										By(chosen)),
									Case(
										"The sums recover the transformed letter modulo each digit ideal",
										By(chosen)),
									Case(
										"Any other expansion agrees at every active position",
										By(chosen)),
								))
						}))))
		}),
})}
