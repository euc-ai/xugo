package marked_system

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_places/number_field_places"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_ideal"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_field"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_embed"
	"github.com/euc-ai/xugo/library/proofs/iterate/monoidal"
	"github.com/euc-ai/xugo/library/proofs/iterate/nat/nat_product"
	"github.com/euc-ai/xugo/library/proofs/real/real_pow"
	"github.com/euc-ai/xugo/library/registry"
)

// RawDigitsSupport — an active prime lies above the auxiliary integer
// or a member of the fixed set. Outside the auxiliary ideal support a
// positive count forces the modulus into the prime, which must then
// contain a base of one of its power factors.
var RawDigitsSupport = rawDigitsSupportThm{family.Add(registry.ProofEntry{
	Name: "RawDigitsSupport",
	Key:  "prop_93f7c502b9b84f7a",
	Build: family.Theorem(Statement{
		Binders: "∀E:field_ops(complex). " +
			"∀x:real. " +
			"∀G:num. " +
			"∀F:set(num). " +
			"∀p d a₁ a₂ n:num. " +
			"∀P:set(complex).",
		Hypotheses: []string{
			"nf_host(E)",
			"nf_prime(E, P)",
			"0 < «m»",
		},
		Conclusion: "complex_of_real(&p) ∈ P ∨ (∃q:num. q ∈ F ∧ complex_of_real(&q) ∈ P)",
		Abbrev: Abbrev{
			{Name: "H", Text: "raw_modulus(x, F, p, a₁, a₂, n)"},
			{Name: "m", Text: "raw_digits(E, G, p, d, «H», P)"},
			{Name: "M", Text: "Π_{t∈F} t"},
			{Name: "k", Text: "a₁ - n * (2 * window_far_leaves(x))"},
		},
	},
		func(
			a *Argument,
			E *Expr[FieldOps[Complex]],
			x *Expr[Real],
			G *Expr[Nat],
			F *Expr[Set[Nat]],
			p, d, a1, a2, n *Expr[Nat],
			P *Expr[Set[Complex]],
			host, prime, active Fact,
		) {
			integers := a.TermAs[RingOps[Complex]]("nf_integers(E)")
			ideal := a.Have(
				"P is a prime ideal in the ring of integers",
				"prime_ideal(nf_integers(E), P) ∧ ring_ideal(nf_integers(E), P)",
				By(host, prime, number_field_places.NonzeroPrimeIdeal.At(E, P)))
			operations := a.Have(
				"The ring of integers inherits its operations from the host",
				"nf_integers(E).zero = E.zero ∧ "+
					"nf_integers(E).one = complex_of_real(&1) ∧ "+
					"nf_integers(E).mul = complex_mul",
				By(
					host,
					number_field_places.IntegerRingProjections.At(E),
					number_field_places.HostOperations.At(E)))
			zero := a.Have(
				"P contains zero",
				"E.zero ∈ P",
				By(ideal, operations, ring_ideal.IdealZero.At(integers, P)))
			unit := a.Have(
				"A proper ideal excludes one",
				"complex_of_real(&1) ∉ P",
				By(Normalized, ideal, operations, ring_ideal.PrimeIdealProper.At(integers, P)))
			integral := a.Have(
				"All natural scalars are integral",
				"∀j:num. complex_of_real(&j) ∈ nf_integers(E).carrier",
				By(host, At(number_field_places.NaturalScalarInIntegers, E)))
			H := a.TermAs[Nat]("«H»")
			vanishing := a.Have(
				"Outside P the modulus is nonzero and has order zero",
				"complex_of_real(&«H») ∉ P ⇒ num_of_int(nf_order(E, P, &«H»)) = 0",
				By(
					host,
					prime,
					zero,
					At(integral, H),
					number_field_places.IntegralOrder.At(E, P, a.TermAs[Complex]("complex_of_real(&«H»)")),
					int_embed.OfNumRetract.At(a.TermAs[Nat]("0"))))
			count := a.Have(
				"Only the auxiliary integer can contribute extra digits",
				"«m» = "+
					"calibration_batch(G) * num_of_int(nf_order(E, P, &«H»)) + COND(complex_of_real(&p) ∈ P, d, 0)",
				By(RawDigitsDef.At(E, G, p, d, H)))
			increment := a.Have(
				"With no full batch the positive count must come from the increment",
				"num_of_int(nf_order(E, P, &«H»)) = 0 ⇒ complex_of_real(&p) ∈ P",
				ByArith(count, active))
			support := a.Have(
				"P contains the auxiliary integer or the modulus",
				"complex_of_real(&p) ∈ P ∨ complex_of_real(&«H») ∈ P",
				By(vanishing, increment))

			closed := a.Have(
				"Natural scalars outside P are closed under multiplication",
				"∀i j:num. complex_of_real(&i) ∉ P ∧ complex_of_real(&j) ∉ P ⇒ complex_of_real(&(i * j)) ∉ P",
				Derive(func(b *Argument) {
					i, j := b.FixAs[Nat]("i"), b.FixAs[Nat]("j")
					outside := b.Assume()
					product := b.Have(
						"Embedding preserves the product",
						"complex_of_real(&(i * j)) = complex_of_real(&i) * complex_of_real(&j)",
						ByArith(complex_field.OfRealMul.At(b.TermAs[Real]("&i"), b.TermAs[Real]("&j"))))
					b.Show(
						"Primality would put one of the factors in P",
						By(
							Normalized,
							product,
							At(integral, i),
							At(integral, j),
							ideal,
							operations,
							outside,
							ring_ideal.PrimeIdealPrime.At(integers, P,
								b.TermAs[Complex]("complex_of_real(&i)"), b.TermAs[Complex]("complex_of_real(&j)"))))
				}))
			ring := a.Have(
				"The integers form a commutative ring",
				"comm_ring_on(nf_integers(E))",
				By(host, number_field_places.IntegersCommRing.At(E)))
			base := a.Have(
				"If P contains a power it contains the base",
				"∀i j:num. complex_of_real(&(i ^ j)) ∈ P ⇒ complex_of_real(&i) ∈ P",
				Derive(func(b *Argument) {
					i, j := b.FixAs[Nat]("i"), b.FixAs[Nat]("j")
					member := b.Assume()
					power := b.Have(
						"The embedded power is the power in the ring of integers",
						"monoid_pow(nf_integers(E).mul, nf_integers(E).one, complex_of_real(&i), j) ∈ P",
						By(
							operations,
							member,
							real_pow.OfNumPow.At(i, j),
							complex_field.OfRealPow.At(b.TermAs[Real]("&i"), j)))
					b.Show(
						"A prime ideal is radical",
						By(
							power,
							At(integral, i),
							ideal,
							ring,
							ring_ideal.PrimeIdealPow.At(integers, P, b.TermAs[Complex]("complex_of_real(&i)"), j)))
				}))
			factorization := a.Have(
				"The modulus factors into the two powers",
				"«H» = p ^ «k» * «M» ^ a₂",
				By(RawModulusDef.At(x, F, p, a1, a2, n)))
			factors := a.Have(
				"At least one base lies in P",
				"complex_of_real(&p) ∈ P ∨ complex_of_real(&«M») ∈ P",
				By(
					support,
					factorization,
					At(closed, a.TermAs[Nat]("p ^ «k»"), a.TermAs[Nat]("«M» ^ a₂")),
					At(base, p, a.TermAs[Nat]("«k»")),
					At(base, a.TermAs[Nat]("«M»"), a2)))
			fixed := a.Have(
				"If all fixed factors avoid P so does their product",
				"(∀i:num. i ∈ F ⇒ complex_of_real(&i) ∉ P) ⇒ complex_of_real(&«M») ∉ P",
				Derive(func(b *Argument) {
					outside := b.Assume()
					empty := b.Have(
						"The empty product is one",
						"complex_of_real(&neutral_elem((*))) ∉ P",
						By(unit, nat_product.NeutralNatMul))
					b.Show(
						"The product stays outside P by multiplicative closure",
						Simp(Fwd(nat_product.NatProductDef)),
						By(
							closed,
							empty,
							outside,
							nat_product.MonoidalNatMul,
							monoidal.Closed.At(b.TermAs[Op[Nat]]("(*)"),
								b.TermAs[Set[Nat]]("λj:num. complex_of_real(&j) ∉ P"),
								F, b.TermAs[Fun[Nat, Nat]]("λj:num. j"))))
				}))
			a.Show(
				"Unless P contains p it contains a member of the fixed set",
				By(factors, fixed))
		}),
})}
