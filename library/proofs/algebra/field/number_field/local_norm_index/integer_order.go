// integer_order.go — the order of a positive integer in the completion at P:
// the ramification index times the multiplicity of the prime p below P.

package local_norm_index

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/local_fields"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_places/number_field_places"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/valuation_order"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/characteristic_zero"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_embed"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_prime"
	"github.com/euc-ai/xugo/library/proofs/real/real_int"
	"github.com/euc-ai/xugo/library/registry"
)

// AdicIntegerOrder — in the completion of K at P, over the rational prime p
// with ramification index e, a positive integer m is nonzero of order e times
// the multiplicity of p in m. The integer p of the completion is the image of
// the integer p of K, so its order is the order of p at P, which is e: not
// negative, as p is an integer, and so e itself. As e > 0, the order of every
// positive integer follows from that of p.
var AdicIntegerOrder = adicIntegerOrderThm{family.Add(registry.ProofEntry{
	Name: "AdicIntegerOrder",
	Key:  "prop_7934cf2f14c18f32",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(complex). ∀P:set(complex). ∀m:num.",
		Hypotheses: []string{
			"nf_host(K)",
			"nf_prime(K, P)",
			"0 < m",
		},
		Conclusion: "integer_map(field_ring(adic_field(K, P)), &m) ≠ adic_field(K, P).zero ∧ " +
			"adic_order(K, P, integer_map(field_ring(adic_field(K, P)), &m)) = " +
			"&(nf_e(K, P) * nat_multiplicity(nf_below(K, P), m))",
	}, func(
		a *Argument,
		K *Expr[FieldOps[Complex]],
		P *Expr[Set[Complex]],
		m *Expr[Nat],
		host, prime, positive Fact,
	) {
		model := a.Have(
			"the chosen completion is an adic model of K at P",
			"adic_model(K, P, adic_field(K, P), adic_order(K, P), adic_map(K, P))",
			By(host, prime, local_fields.AdicModelChosen.At(K, P)))
		parts := a.Conjuncts(
			a.Unfolded(model, local_fields.AdicModelDef),
			"the completion is a field",
			"its order is a valuation",
			"K embeds into it by a ring homomorphism",
			"the embedding carries the order at P",
			"K is dense in it",
			"it is complete")
		fieldK := a.Have(
			"K is a field",
			"field_on(K)",
			By(host, number_field_places.NfHostDef, number_field.NumberFieldDef))
		b, basis := a.ObtainAs[Fun[Nat, Complex]](
			"K has an integral basis b",
			"∃b:(num → complex). integral_basis(field_ring(K), nf_degree(K), b)",
			By(host, number_field_places.HostIntegralBasis.At(K)))
		below := a.Have(
			"P lies over the rational prime p, with ramification index e > 0",
			"nat_prime(nf_below(K, P)) ∧ 0 < nf_e(K, P)",
			By(host, prime, basis, number_field_places.Places.At(K, b)))
		p := a.TermAs[Nat]("nf_below(K, P)")
		order := a.TermAs[Fun[Complex, Int]]("adic_order(K, P)")
		ringK := field.RingOn.Read(fieldK)
		ringL := field.RingOn.Read(parts[0])
		transported := a.Have(
			"the integer p of the completion is the image of the integer p of K",
			"integer_map(field_ring(adic_field(K, P)), &nf_below(K, P)) = "+
				"adic_map(K, P, integer_map(field_ring(K), &nf_below(K, P)))",
			By(
				parts[2],
				ring_homomorphism.RingMapNumeral.Read(parts[2]).At(p),
				characteristic_zero.IntegerMapOfNum.Read(ringK).At(p),
				characteristic_zero.IntegerMapOfNum.Read(ringL).At(p)))
		nonzeroInK := a.Have(
			"p is not zero in K",
			"integer_map(field_ring(K), &nf_below(K, P)) ≠ K.zero",
			ByArith(
				host,
				below,
				nat_prime.PrimeAtLeastTwo.At(p),
				number_field_places.HostOperations.At(K),
				real_int.OfNumBridge.At(p)))
		image := a.Have(
			"so p is nonzero in the completion, of the order it has at P",
			"integer_map(field_ring(adic_field(K, P)), &nf_below(K, P)) ≠ adic_field(K, P).zero ∧ "+
				"adic_order(K, P, integer_map(field_ring(adic_field(K, P)), &nf_below(K, P))) = "+
				"nf_order(K, P, integer_map(field_ring(K), &nf_below(K, P)))",
			By(
				fieldK,
				parts[0],
				nonzeroInK,
				parts[3],
				transported,
				parts[2],
				characteristic_zero.IntegerMapInCarrier.Read(ringK).At(a.TermAs[Int]("&nf_below(K, P)")),
				ring_homomorphism.FieldHomomorphismInjective.Read(fieldK).At(
					a.TermAs[FieldOps[Complex]]("adic_field(K, P)"), a.TermAs[Fun[Complex, Complex]]("adic_map(K, P)")),
				ring_homomorphism.ZeroIffImageZero.Read(parts[2]).AsFact().At(
					a.TermAs[Complex]("integer_map(field_ring(K), &nf_below(K, P))"))))
		nonnegative := a.Have(
			"an integer has order at least 0",
			"&0 ≤ adic_order(K, P, integer_map(field_ring(adic_field(K, P)), &nf_below(K, P)))",
			By(parts[0], parts[1], image, Read(valuation_order.IntegerOrderNonnegative, parts[0]).At(order, p)))
		ramification := a.Have(
			"so the order of p is the ramification index e",
			"adic_order(K, P, integer_map(field_ring(adic_field(K, P)), &nf_below(K, P))) = &nf_e(K, P)",
			By(
				host,
				nonnegative,
				image,
				number_field_places.NfEDef,
				number_field_places.HostOperations.At(K),
				real_int.OfNumBridge.At(p),
				int_embed.NumOfIntSection.At(
					a.TermAs[Int]("adic_order(K, P, integer_map(field_ring(adic_field(K, P)), &nf_below(K, P)))"))))
		positiveOrder := a.Have(
			"which is positive",
			"&0 < adic_order(K, P, integer_map(field_ring(adic_field(K, P)), &nf_below(K, P)))",
			ByArith(ramification, below))
		a.Show(
			"the order of m is the multiplicity of p in m times e",
			ByArith(
				parts[0],
				positive,
				ramification,
				positiveOrder,
				parts[1],
				below,
				image,
				Read(valuation_order.IntegerOrderAtPrime, parts[0]).At(order, p, m),
				int_embed.OfNumMul.At(
					a.TermAs[Nat]("nf_e(K, P)"), a.TermAs[Nat]("nat_multiplicity(nf_below(K, P), m)"))))
	}),
})}
