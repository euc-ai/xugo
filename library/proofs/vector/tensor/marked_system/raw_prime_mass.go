package marked_system

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/double_window"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_divides"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/registry"
)

// RawPrimeMass computes the total logarithmic weight of the active primes.
// The near leaf uses exactly half the digits at each prime and carries
// half the packet width.
var RawPrimeMass = rawPrimeMassThm{family.Add(registry.ProofEntry{
	Name: "RawPrimeMass",
	Key:  "prop_4ea85ec9a90e1f24",
	Build: family.Theorem(Statement{
		Binders: "∀E:field_ops(complex). " +
			"∀Θ:set(real). " +
			"∀x:real. " +
			"∀G p d H:num. " +
			"∀δ:complex. " +
			"∀μ:(num → num → num → complex). " +
			"∀B:tree_packet. " +
			"∀F:set(num). " +
			"∀a₁ a₂ n:num. " +
			"∀S:set(set(complex)). " +
			"∀D:(set(complex) → field_ops(num)).",
		Hypotheses: []string{
			"nf_host(E)",
			"batch_ring_on(E, Θ, x, G, δ, μ)",
			"tree_packet_on(E, x, G, B)",
			"packet_raw(E, x, G, p, d, H, μ, B)",
			"calibration_batch(G) ≠ 0",
			"digit_frame(E, x, G, F, p, d, a₁, a₂, δ)",
			"H = raw_modulus(x, F, p, a₁, a₂, n)",
			"S = {P:set(complex) | nf_prime(E, P) ∧ 0 < «m»(P)}",
			"∀P:set(complex). P ∈ S ⇒ card(D(P).carrier) = number_ideal_norm(field_ring(E), P)",
		},
		Conclusion: "Σ_{P∈S} «fieldWeight»(P) = " +
			"&calibration_batch(G) * (&nf_degree(E) * raw_width(G, p, d, H))",
		Abbrev: Abbrev{
			{Name: "m", Text: "raw_digits(E, G, p, d, H)"},
			{Name: "logNorm", Text: "λP:set(complex). log(&number_ideal_norm(field_ring(E), P))"},
			{Name: "normWeight", Text: "λP:set(complex). &«m»(P) * «logNorm»(P)"},
			{Name: "fieldWeight", Text: "λP:set(complex). &«m»(P) * log(&card(D(P).carrier))"},
		},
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
			F *Expr[Set[Nat]],
			a1, a2, n *Expr[Nat],
			S *Expr[Set[Set[Complex]]],
			D *Arrow[Set[Complex], FieldOps[Nat]],
			host, batch, packet, raw, nonzero, frame, modulus, support, sizes Fact,
		) {
			active := a.Have(
				"The active primes are finite and δ has order one at each",
				"finite(S) ∧ (∀P:set(complex). P ∈ S ⇒ nf_order(E, P, δ) = 1)",
				support.Rw(),
				modulus.Rw(),
				By(host, frame, RawActivePrimes.At(E, x, G, F, p, d, a1, a2, n, δ)))
			primes := a.Have(
				"Every member of the support is prime",
				"∀P:set(complex). P ∈ S ⇒ nf_prime(E, P)",
				BySets(support))
			outside := a.Have(
				"Primes outside the support carry no digits",
				"∀P:set(complex). nf_prime(E, P) ∧ P ∉ S ⇒ «m»(P) = 0",
				BySets(support, nat_order.PosIffNonzero))
			zero := a.TermAs[Nat]("0")
			far := a.TermAs[Nat]("window_far_leaves(x)")
			uniformizer := a.Have(
				"The frame excludes a zero digit parameter",
				"δ ≠ &0",
				By(frame, DigitFrameDef.At(E, x, G, F, p, d, a1, a2, δ)))
			leaf := a.Have(
				"Zero is an admissible leaf index",
				"0 ≤ window_far_leaves(x)",
				By(nat_order.ZeroLessEq))
			size := a.Have(
				"Count the letters at the first leaf",
				"log(&card(B.letters(0))) = "+
					"Σ_{P∈S} &div(«m»(P), COND(0 = 0, 2, 2 * window_far_leaves(x))) * «logNorm»(P)",
				By(
					host,
					batch,
					packet,
					raw,
					nonzero,
					leaf,
					active,
					primes,
					uniformizer,
					outside,
					RawLeafDigitSize.At(E, Θ, x, G, p, d, H, δ, μ, B, zero, S)))
			near := a.Have(
				"The near leaf uses half the digits at every prime",
				"log(&card(B.letters(0))) = Σ_{P∈S} &div(«m»(P), 2) * «logNorm»(P)",
				By(size))
			even := a.Have(
				"Halving loses no digit",
				"∀P:set(complex). P ∈ S ⇒ 2 ∣ «m»(P)",
				Derive(func(b *Argument) {
					P := b.FixAs[Set[Complex]]("P")
					inside := b.Assume()
					two := b.TermAs[Nat]("2")
					b.Show(
						"Divisibility by twice the number of far leaves implies evenness",
						By(
							host,
							frame,
							modulus,
							inside,
							primes.At(P),
							RawDigitsDivisible.At(E, x, G, F, p, d, a1, a2, n, δ, P),
							nat_divides.DividesOwnMultiple.At(two, far),
							nat_divides.DividesTrans.At(
								two, b.TermAs[Nat]("2 * window_far_leaves(x)"), b.TermAs[Nat]("«m»(P)"))))
				}))
			mass := a.Have(
				"Replace the field sizes by the ideal norms and double the near leaf weight",
				"Σ_{P∈S} «fieldWeight»(P) = &2 * log(&card(B.letters(0)))",
				By(
					sizes,
					even,
					near,
					real_sum.Congruence.At(
						S,
						a.TermAs[Fun[Set[Complex], Real]]("«fieldWeight»"),
						a.TermAs[Fun[Set[Complex], Real]]("«normWeight»")),
					real_sum.HalvedEvenWeightedSum.At(
						S, a.TermAs[Fun[Set[Complex], Nat]]("«m»"), a.TermAs[Fun[Set[Complex], Real]]("«logNorm»"))))
			a.Show(
				"The near leaf takes half the packet width",
				ByArith(
					mass,
					packet,
					raw,
					leaf,
					RawLeafShareSize.At(E, x, G, p, d, H, μ, B, zero),
					double_window.WindowLeafShareDef.At(x, zero)))
		}),
})}
