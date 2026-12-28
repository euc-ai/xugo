package marked_system

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_places/number_field_places"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_div_mod"
	"github.com/euc-ai/xugo/library/proofs/real/real_exp_log"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/registry"
)

// RawLeafDigitSize counts the letters at any raw leaf by their active
// digits. Choose residue representatives at every prime and pad each
// expansion with zeros to count it exactly once.
var RawLeafDigitSize = rawLeafDigitSizeThm{family.Add(registry.ProofEntry{
	Name: "RawLeafDigitSize",
	Key:  "prop_c646e4a3b9abac2e",
	Build: family.Sections(Statement{
		Binders: "∀E:field_ops(complex). " +
			"∀Θ:set(real). " +
			"∀x:real. " +
			"∀G p d H:num. " +
			"∀δ:complex. " +
			"∀μ:(num → num → num → complex). " +
			"∀B:tree_packet. " +
			"∀l:num. " +
			"∀S:set(set(complex)).",
		Hypotheses: []string{
			"nf_host(E)",
			"batch_ring_on(E, Θ, x, G, δ, μ)",
			"tree_packet_on(E, x, G, B)",
			"packet_raw(E, x, G, p, d, H, μ, B)",
			"calibration_batch(G) ≠ 0",
			"l ≤ window_far_leaves(x)",
			"finite(S)",
			"∀P:set(complex). P ∈ S ⇒ nf_prime(E, P)",
			"∀P:set(complex). P ∈ S ⇒ nf_order(E, P, δ) = 1",
			"δ ≠ &0",
			"∀P:set(complex). nf_prime(E, P) ∧ P ∉ S ⇒ «digits»(P) = 0",
		},
		Conclusion: "log(&card(B.letters(l))) = Σ_{P∈S} «weight»(P)",
		Abbrev: Abbrev{
			{Name: "digits", Text: "raw_digits(E, G, p, d, H)"},
			{Name: "L", Text: "λP:set(complex). div(«digits»(P), COND(l = 0, 2, 2 * window_far_leaves(x)))"},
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
			{Name: "alphabet", Text: "λP T:set(complex). " +
				"    finite(T) ∧ " +
				"    T ⊆ nf_integers(E).carrier ∧ " +
				"    card(T) = number_ideal_norm(field_ring(E), P) ∧ " +
				"    (∀c:complex. " +
				"        c ∈ nf_integers(E).carrier ⇒ " +
				"        ∃!z:complex. z ∈ T ∧ z ∈ nf_integers(E).carrier ∧ c - z ∈ P)"},
			{Name: "allowed", Text: "λD:(set(complex) → num → complex). ∀P:set(complex). " +
				"    P ∈ S ⇒ ∀j:num. j < «L»(P) ⇒ D(P, j) ∈ R(P)"},
			{Name: "same", Text: "λD F:(set(complex) → num → complex). ∀P:set(complex). " +
				"    P ∈ S ⇒ «agree»(P, D(P), F(P))"},
			{Name: "correspondence", Text: "λq:((set(complex) → num → complex) → bool). " +
				"    (∀D:(set(complex) → num → complex). q(D) ⇒ ∃!a:num. a ∈ B.letters(l) ∧ «fits»(a, D)) ∧ " +
				"    (∀a:num. " +
				"        a ∈ B.letters(l) ⇒ " +
				"        ∃D:(set(complex) → num → complex). " +
				"            q(D) ∧ " +
				"            «fits»(a, D) ∧ " +
				"            (∀F:(set(complex) → num → complex). q(F) ∧ «fits»(a, F) ⇒ «same»(F, D)))"},
			{Name: "words", Text: "indexed_functions(S, " +
				"    λP:set(complex). λj:num. complex_of_real(&0), " +
				"    λP:set(complex). " +
				"        indexed_functions({i:num | i < «L»(P)}, λi:num. complex_of_real(&0), λi:num. R(P)))"},
			{Name: "weight", Text: "λP:set(complex). &«L»(P) * log(&number_ideal_norm(field_ring(E), P))"},
			{Name: "count", Text: "λP:set(complex). &«L»(P) * log(&card(R(P)))"},
		},
	},
		func(ctx *Script, headline string) *GoalStackNode {
			countLetters := ctx.Lemma(Statement{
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
					"nf_host(E)",
					"batch_ring_on(E, Θ, x, G, δ, μ)",
					"tree_packet_on(E, x, G, B)",
					"packet_raw(E, x, G, p, d, H, μ, B)",
					"calibration_batch(G) ≠ 0",
					"l ≤ window_far_leaves(x)",
					"finite(S)",
					"∀P:set(complex). P ∈ S ⇒ nf_prime(E, P)",
					"∀P:set(complex). P ∈ S ⇒ nf_order(E, P, δ) = 1",
					"δ ≠ &0",
					"∀P:set(complex). nf_prime(E, P) ∧ P ∉ S ⇒ «digits»(P) = 0",
					"∀P:set(complex). P ∈ S ⇒ «alphabet»(P, R(P))",
				},
				Conclusion: "log(&card(B.letters(l))) = Σ_{P∈S} «weight»(P)",
			},
				func(
					a *Argument,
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
					host, batch, packet, raw, width, leaf, finite, primes, order, nonzero, support, alphabets Fact,
				) {
					outside := a.Have(
						"There are no active digits off S",
						"∀P:set(complex). nf_prime(E, P) ∧ P ∉ S ⇒ «L»(P) = 0",
						By(Normalized, support, nat_div_mod.ZeroDiv))
					expansions := a.Have(
						"Each letter has one expansion up to agreement on the active digits",
						"«correspondence»(«valid»)",
						By(
							finite,
							nonzero,
							width,
							order,
							primes,
							alphabets,
							outside,
							leaf,
							packet,
							batch,
							raw,
							RawLeafDigitBijection.At(E, Θ, x, G, p, d, H, δ, μ, B, l, S, R)))
					integral := a.Have(
						"The chosen representatives are already integral",
						"∀D:(set(complex) → num → complex). «valid»(D) ⇔ «allowed»(D)",
						BySets(alphabets))
					digits := a.Have(
						"The alphabet condition alone suffices for the correspondence",
						"«correspondence»(«allowed»)",
						By(integral, expansions))
					respects := a.Have(
						"Changing unused digits preserves the represented letter",
						"∀a:num. ∀D F:(set(complex) → num → complex). «same»(D, F) ∧ «fits»(a, D) ⇒ «fits»(a, F)",
						Derive(func(b *Argument) {
							b.FixAs[Nat]("a")
							b.FixAs[Fun2[Set[Complex], Nat, Complex]]("D")
							b.FixAs[Fun2[Set[Complex], Nat, Complex]]("F")
							conditions := b.Assume()
							parts := b.Conjuncts(
								conditions,
								"The active prefixes agree",
								"The first array represents the letter")
							P := b.FixAs[Set[Complex]]("P")
							active := b.Assume()
							sums := b.Have(
								"The two prefix sums coincide at every coordinate",
								"∀i:num. «sum»(«L»(P), D(P), i) = «sum»(«L»(P), F(P), i)",
								Derive(func(c *Argument) {
									c.FixAs[Nat]("i")
									terms := c.Have(
										"Every summand uses an active digit",
										"∀j:num. j ∈ {k:num | k < «L»(P)} ⇒ «terms»(D(P), i, j) = «terms»(F(P), i, j)",
										BySets(parts[0].At(P), active))
									c.Show(
										"Sum the equal contributions",
										By(terms, finite_sum.ModuleSumCongruence))
								}))
							b.Show(
								"The two remainders are the same",
								Simp(Rev(sums)),
								By(active, parts[1]))
						}))
					letters := a.TermAs[Set[Nat]]("B.letters(l)")
					length := a.TermAs[Fun[Set[Complex], Nat]]("«L»")
					zero := a.TermAs[Complex]("&0")
					fits := a.TermAs[Fun2[Nat, Fun2[Set[Complex], Nat, Complex], Bool]]("«fits»")
					g, coding := a.UnpackAs[Fun3[Nat, Set[Complex], Nat, Complex]](
						GroupPremises(
							respects, digits, indexed_functions.PaddedWordEncoding.At(S, R, length, zero, letters, fits)),
						"g")
					finiteLetters := a.Have(
						"The packet has finitely many letters at this leaf",
						"finite(B.letters(l))",
						By(leaf, packet, TreePacketOnDef.At(E, x, G, B)))
					nonempty := a.Have(
						"Each finite alphabet contains a representative of zero",
						"∀P:set(complex). P ∈ S ⇒ finite(R(P)) ∧ R(P) ≠ ∅",
						Derive(func(b *Argument) {
							P := b.FixAs[Set[Complex]]("P")
							active := b.Assume()
							b.Show(
								"Zero is an integer of the field",
								BySets(
									host,
									alphabets.At(P),
									active,
									number_field_places.NaturalScalarInIntegers.At(E, b.TermAs[Nat]("0"))))
						}))
					size := a.Have(
						"Padding identifies the letters bijectively with the words",
						"card(B.letters(l)) = card(«words»)",
						By(finiteLetters, coding, cardinality.CardImageInj.At(g, letters)))
					a.Show(
						"Count the words and replace each alphabet size by its ideal norm",
						By(
							finite,
							nonempty,
							alphabets,
							size,
							real_sum.Congruence.At(
								S, a.TermAs[Fun[Set[Complex], Real]]("«count»"), a.TermAs[Fun[Set[Complex], Real]]("«weight»")),
							real_exp_log.LogWordCount.At(S, R, length, zero)))
				})
			return ctx.Theorem(headline,
				func(
					a *Argument,
					E *Expr[FieldOps[Complex]],
					Θ *Expr[Set[Real]],
					x *Expr[Real],
					G, p, d, H *Expr[Nat],
					δ *Expr[Complex],
					μ *Expr[Fun3[Nat, Nat, Nat, Complex]],
					B *Expr[TreePacket],
					l *Expr[Nat],
					S *Expr[Set[Set[Complex]]],
					host, batch, packet, raw, width, leaf, finite, primes, order, nonzero, support Fact,
				) {
					local := a.Have(
						"Every prime admits a complete set of residue representatives",
						"∀P:set(complex). P ∈ S ⇒ ∃T:set(complex). «alphabet»(P, T)",
						Derive(func(b *Argument) {
							P := b.FixAs[Set[Complex]]("P")
							active := b.Assume()
							b.Show(
								"Choose representatives of the residue field",
								By(host, primes.At(P), active, number_field_places.ResidueRepresentatives.At(E, P)))
						}))
					R, alphabets := a.ObtainAs[Fun[Set[Complex], Set[Complex]]](
						"Choose the alphabets simultaneously",
						"∃R:(set(complex) → set(complex)). ∀P:set(complex). P ∈ S ⇒ «alphabet»(P, R(P))",
						By(local))
					a.Show(
						"Count the letters using these alphabets",
						By(
							host,
							batch,
							packet,
							raw,
							width,
							leaf,
							finite,
							primes,
							order,
							nonzero,
							support,
							alphabets,
							At(countLetters, E, Θ, x, G, p, d, H, δ, μ, B, l, S, R)))
				})
		}),
})}
