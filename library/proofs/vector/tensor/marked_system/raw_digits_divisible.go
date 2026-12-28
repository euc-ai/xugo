package marked_system

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_places/number_field_places"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_embed"
	"github.com/euc-ai/xugo/library/proofs/iterate/nat/nat_product"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_divides"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_monus"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_prime"
	"github.com/euc-ai/xugo/library/registry"
)

// RawDigitsDivisible — every prime contributes a multiple of the full
// share denominator, and a positive count contains at least the frame
// increment or a whole batch. The modulus is a perfect power, so its
// order has the same divisor at ramified primes too.
var RawDigitsDivisible = rawDigitsDivisibleThm{family.Add(registry.ProofEntry{
	Name: "RawDigitsDivisible",
	Key:  "prop_7f172accb1cf2e04",
	Build: family.Sections(Statement{
		Binders: "∀E:field_ops(complex). " +
			"∀x:real. " +
			"∀G:num. " +
			"∀F:set(num). " +
			"∀p d a₁ a₂ n:num. " +
			"∀δ:complex. " +
			"∀P:set(complex).",
		Hypotheses: []string{
			"nf_host(E)",
			"digit_frame(E, x, G, F, p, d, a₁, a₂, δ)",
			"nf_prime(E, P)",
		},
		Conclusion: "«q» ∣ «m» ∧ (0 < «m» ⇒ calibration_batch(G) ≤ 8 * nf_degree(E) * «m»)",
		Abbrev: Abbrev{
			{Name: "q", Text: "2 * window_far_leaves(x)"},
			{Name: "M", Text: "Π_{t∈F} t"},
			{Name: "H", Text: "raw_modulus(x, F, p, a₁, a₂, n)"},
			{Name: "m", Text: "raw_digits(E, G, p, d, «H», P)"},
			{Name: "order", Text: "num_of_int(nf_order(E, P, complex_of_real(&«H»)))"},
			{Name: "block", Text: "calibration_batch(G) * «order»"},
			{Name: "increment", Text: "COND(complex_of_real(&p) ∈ P, d, 0)"},
			{Name: "root", Text: "λi j:num. p ^ (i - n) * «M» ^ j"},
			{Name: "rootOrder", Text: "λi j:num. num_of_int(nf_order(E, P, complex_of_real(&«root»(i, j))))"},
		},
	},
		func(ctx *Script, headline string) *GoalStackNode {
			scalarPower := rawScalarPower(ctx)
			orderPower := ctx.Lemma(Statement{
				Binders:    "∀E:field_ops(complex). ∀P:set(complex). ∀m q:num.",
				Hypotheses: []string{"nf_host(E)", "nf_prime(E, P)", "0 < m"},
				Conclusion: "num_of_int(nf_order(E, P, &(m ^ q))) = q * num_of_int(nf_order(E, P, &m))",
			}, func(
				a *Argument,
				E *Expr[FieldOps[Complex]],
				P *Expr[Set[Complex]],
				m, q *Expr[Nat],
				host, prime, positive Fact,
			) {
				natural := a.Have(
					"The order of the power is a natural multiple",
					"nf_order(E, P, &(m ^ q)) = int_of_num(q * num_of_int(nf_order(E, P, &m)))",
					By(host, prime, positive, At(scalarPower, E, P, m, q)))
				a.Show(
					"Read the natural order back from its image",
					By(natural, int_embed.OfNumRetract.At(a.TermAs[Nat]("q * num_of_int(nf_order(E, P, &m))"))))
			})
			return ctx.Theorem(headline, func(
				a *Argument,
				E *Expr[FieldOps[Complex]],
				x *Expr[Real],
				G *Expr[Nat],
				F *Expr[Set[Nat]],
				p, d, a1, a2, n *Expr[Nat],
				δ *Expr[Complex],
				P *Expr[Set[Complex]],
				host, frame, prime Fact,
			) {
				data := a.Unfolded(frame, DigitFrameDef)
				auxiliary := a.Have(
					"The splitting condition makes p prime",
					"nat_prime(p)",
					By(data, number_field_places.NfSplitDef.At(E, p), number_field_places.NfUnramifiedDef.At(E, p)))
				factors := a.Have(
					"Each fixed prime is at least two",
					"∀q:num. q ∈ F ⇒ 2 ≤ q",
					By(data, nat_prime.PrimeAtLeastTwo))
				product := a.Have(
					"The fixed product is positive even for the empty set",
					"1 ≤ «M»",
					ByArith(
						data,
						factors,
						nat_product.NatProductLowerBound.At(F, a.TermAs[Fun[Nat, Nat]]("λq:num. q"), a.TermAs[Nat]("2"))))
				base := a.Have(
					"The auxiliary prime is positive",
					"1 ≤ p",
					ByArith(auxiliary, nat_prime.PrimeAtLeastTwo.At(p)))
				q := a.TermAs[Nat]("«q»")
				u, first := a.ObtainAs[Nat](
					"Factor the share denominator from the auxiliary exponent",
					"∃u:num. a₁ = «q» * u",
					By(data, nat_divides.DividesFactor.At(q, a1)))
				_, second := a.ObtainAs[Nat](
					"Factor it from the fixed exponent as well",
					"∃v:num. a₂ = «q» * v",
					By(data, nat_divides.DividesFactor.At(q, a2)))
				remaining := a.Have(
					"Truncated subtraction removes whole multiples of the denominator",
					"a₁ - n * «q» = (u - n) * «q»",
					ByArith(first, nat_monus.RightSubDistrib.At(u, n, q)))
				power := a.Have(
					"The entire modulus is a power with that exponent",
					"«H» = «root»(u, v) ^ «q»",
					ByArith(remaining, second, RawModulusDef.At(x, F, p, a1, a2, n)))
				positive := a.Have(
					"The root is a product of positive integers",
					"0 < «root»(u, v)",
					ByArith(base, product))
				valuation := a.Have(
					"Take the order of the perfect power at this prime",
					"«order» = «q» * «rootOrder»(u, v)",
					By(host, prime, positive, power, At(orderPower, E, P, a.TermAs[Nat]("«root»(u, v)"), q)))
				multiple := a.Have(
					"Multiplication by the batch size preserves divisibility",
					"«q» ∣ «block»",
					ByArith(
						valuation,
						nat_divides.DividesOwnMultiple.At(q, a.TermAs[Nat]("calibration_batch(G) * «rootOrder»(u, v)"))))
				count := a.Have(
					"The digit count adds the frame increment only at primes above p",
					"«m» = «block» + «increment»",
					By(RawDigitsDef.At(E, G, p, d, a.TermAs[Nat]("«H»"))))
				increment := a.Have(
					"The increment is divisible and controls the batch size",
					"«q» ∣ d ∧ calibration_batch(G) ≤ 8 * nf_degree(E) * d",
					By(data))
				block := a.TermAs[Nat]("«block»")
				divisible := a.Have(
					"Either choice of increment preserves the common divisor",
					"«q» ∣ «m»",
					By(
						count,
						multiple,
						increment,
						nat_divides.DividesAddCancel.At(q, block, a.TermAs[Nat]("«increment»")),
						nat_divides.DividesZero.At(q)))
				alternatives := a.Have(
					"Without the increment only whole batches remain",
					"d ≤ «m» ∨ «m» = «block»",
					ByArith(count))
				N := a.TermAs[Nat]("calibration_batch(G)")
				batches := a.Have(
					"A nonzero multiple contains a full batch",
					"«block» = 0 ∨ calibration_batch(G) ≤ «block»",
					By(
						nat_divides.DividesOwnMultiple.At(N, a.TermAs[Nat]("«order»")),
						nat_divides.DividesLessEq.At(N, block)))
				active := a.Have(
					"An active prime contains the increment or a batch",
					"0 < «m» ⇒ d ≤ «m» ∨ calibration_batch(G) ≤ «m»",
					ByArith(alternatives, batches))
				a.Show(
					"The positive degree gives the stated bound in both cases",
					ByArith(divisible, active, increment, host, number_field_places.DegreePositive.At(E)))
			})
		}),
})}
