// relative_prime_splitting.go — the primes of an extension E of hosts above a
// nonzero prime P of F: they lie over the rational prime p below P and contract
// to P, their residue fields extend the residue field at P with degree f(W/P),
// orders restrict to them with the factor e(W/P), the absolute indices factor
// through P and the relative ones multiply along towers, and Σ e(W/P)·f(W/P) is
// [E : F], read off the multiplicity of p in the norms of one principal ideal of
// F computed in F and in E.

package number_field_places

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/finite_field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/ideal_norm"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/valuation_order"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ideal_factorization"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/quotient_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_ideal"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/subring_localization"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_field"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_embed"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_ring"
	"github.com/euc-ai/xugo/library/proofs/iterate/nat/nat_sum"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_div_mod"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_prime"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// RelativePrimeSplitting — above a nonzero prime P of F, an extension E has
// finitely many primes W, whose relative ramification indices and residue
// degrees satisfy Σ e(W/P)·f(W/P) = [E : F]; the absolute indices at W are those
// at P times the relative ones, orders at W restrict to e(W/P) times orders at
// P, and the relative indices multiply along a further extension. It gathers
// RelativeDegreeSum, RamificationProduct, ResidueExtension, OrderRestriction and
// RelativeIndicesTower.
var RelativePrimeSplitting = relativePrimeSplittingThm{family.Add(registry.ProofEntry{
	Name: "RelativePrimeSplitting",
	Key:  "prop_8aaefc9f375cc641",
	Reading: "For a finite extension, Σ_{w∣v} e(w/v)f(w/v) = [E:F]. Ramification " +
		"indices and residue degrees multiply along towers and orders restrict with factor e.",
	Build: family.Theorem(Statement{
		Binders: "∀F E:field_ops(complex). ∀P W:set(complex).",
		Hypotheses: []string{
			"nf_extension(F, E)",
			"nf_prime(F, P)",
			"W ∈ nf_fibre(F, E, P)",
		},
		Conclusion: "finite(nf_fibre(F, E, P)) ∧ " +
			"nat_sum(nf_fibre(F, E, P), λV:set(complex). nf_rel_e(F, E, P, V) * nf_rel_f(F, E, P, V)) = " +
			"extension_degree(E, F.carrier, E.carrier) ∧ " +
			"nf_e(E, W) = nf_e(F, P) * nf_rel_e(F, E, P, W) ∧ " +
			"nf_f(E, W) = nf_f(F, P) * nf_rel_f(F, E, P, W) ∧ " +
			"(∀x:complex. " +
			"    x ∈ F.carrier ∧ x ≠ &0 ⇒ " +
			"    nf_order(E, W, x) = int_of_num(nf_rel_e(F, E, P, W)) * nf_order(F, P, x)) ∧ " +
			"(∀L:field_ops(complex). ∀U:set(complex). " +
			"    nf_extension(E, L) ∧ U ∈ nf_fibre(E, L, W) ⇒ " +
			"    nf_rel_e(F, L, P, U) = nf_rel_e(F, E, P, W) * nf_rel_e(E, L, W, U) ∧ " +
			"    nf_rel_f(F, L, P, U) = nf_rel_f(F, E, P, W) * nf_rel_f(E, L, W, U))",
	}, func(
		a *Argument,
		F, E *Expr[FieldOps[Complex]],
		P, W *Expr[Set[Complex]],
		extension, prime, above Fact,
	) {
		orders := a.Have(
			"orders at W restrict to e(W/P) times orders at P",
			Statement{
				Binders: "∀x:complex.",
				Hypotheses: []string{
					"x ∈ F.carrier",
					"x ≠ &0",
				},
				Conclusion: "nf_order(E, W, x) = int_of_num(nf_rel_e(F, E, P, W)) * nf_order(F, P, x)",
			},
			Derive(func(b *Argument) {
				x := b.FixAs[Complex]("x")
				nonzero := b.Assume()
				b.Show(
					"at a nonzero element of F",
					By(extension, prime, above, nonzero, OrderRestriction.At(F, E, P, W, x)))
			}))
		tower := a.Have(
			"the relative indices multiply along a further extension",
			Statement{
				Binders: "∀L:field_ops(complex). ∀U:set(complex).",
				Hypotheses: []string{
					"nf_extension(E, L)",
					"U ∈ nf_fibre(E, L, W)",
				},
				Conclusion: "nf_rel_e(F, L, P, U) = nf_rel_e(F, E, P, W) * nf_rel_e(E, L, W, U) ∧ " +
					"nf_rel_f(F, L, P, U) = nf_rel_f(F, E, P, W) * nf_rel_f(E, L, W, U)",
			},
			Derive(func(b *Argument) {
				L := b.FixAs[FieldOps[Complex]]("L")
				U := b.FixAs[Set[Complex]]("U")
				upper := b.Assume()
				b.Show(
					"for U above W above P",
					By(extension, prime, above, upper, RelativeIndicesTower.At(F, E, P, W, L, U)))
			}))
		a.Show(
			"the degree sum, the products of the absolute indices, and the restriction of orders",
			By(
				extension,
				prime,
				above,
				RelativeDegreeSum.At(F, E, P),
				RamificationProduct.At(F, E, P, W),
				ResidueExtension.At(F, E, P, W),
				orders,
				tower))
	}),
})}

// CommonRationalPrime — a prime W of E above a nonzero prime P of F lies over the
// same rational prime as P: the rational prime below P lies in P and so in W, and
// a prime ideal holds only one rational prime.
var CommonRationalPrime = commonRationalPrimeThm{family.Add(registry.ProofEntry{
	Name: "CommonRationalPrime",
	Key:  "prop_8c57442dc2d2985",
	Build: family.Theorem(Statement{
		Binders: "∀F E:field_ops(complex). ∀P W:set(complex).",
		Hypotheses: []string{
			"nf_extension(F, E)",
			"nf_prime(F, P)",
			"W ∈ nf_fibre(F, E, P)",
		},
		Conclusion: "nf_below(E, W) = nf_below(F, P)",
	}, func(
		a *Argument,
		F, E *Expr[FieldOps[Complex]],
		P, W *Expr[Set[Complex]],
		extension, prime, above Fact,
	) {
		p := a.TermAs[Nat]("nf_below(F, P)")
		q := a.TermAs[Nat]("nf_below(E, W)")
		hosts := a.Have(
			"F and E are hosts",
			"nf_host(F) ∧ nf_host(E)",
			By(extension, NfExtensionDef.At(F, E)))
		primeW := a.Have(
			"W is a prime of E containing P",
			"nf_prime(E, W) ∧ P ⊆ W",
			By(extension, prime, above, PrimeAboveContraction.At(F, E, P, W)))
		placeP := a.Have(
			"P lies above the rational prime p below it",
			"nat_prime(nf_below(F, P)) ∧ P ∈ nf_above(F, nf_below(F, P))",
			By(hosts, prime, FinitePlaceData.At(F, P)))
		placeW := a.Have(
			"W lies above the rational prime q below it",
			"nat_prime(nf_below(E, W)) ∧ W ∈ nf_above(E, nf_below(E, W))",
			By(hosts, primeW, FinitePlaceData.At(E, W)))
		pInW := a.Have(
			"p lies in P, so in W",
			"complex_of_real(&nf_below(F, P)) ∈ W",
			BySets(placeP, primeW, NfAboveDef.At(F, p)))
		qInW := a.Have(
			"q lies in W",
			"complex_of_real(&nf_below(E, W)) ∈ W",
			BySets(placeW, NfAboveDef.At(E, q)))
		a.Show(
			"a prime ideal holds only one rational prime",
			By(hosts, primeW, placeP, placeW, pInW, qInW, RationalPrimeUnique.At(E, W, q, p)))
	}),
})}

// OrderRestriction — the order at a prime W of E above P of a nonzero element x
// of F is e(W/P) times its order at P. For x of nonnegative order compare with a
// uniformizer t at P, whose order at W is e(W/P); for x of negative order pass to
// x⁻¹, whose orders at P and at W are the negatives.
var OrderRestriction = orderRestrictionThm{family.Add(registry.ProofEntry{
	Name: "OrderRestriction",
	Key:  "prop_fbe356adc0d82b2d",
	Build: family.Sections(Statement{
		Binders: "∀F E:field_ops(complex). ∀P W:set(complex). ∀x:complex.",
		Hypotheses: []string{
			"nf_extension(F, E)",
			"nf_prime(F, P)",
			"W ∈ nf_fibre(F, E, P)",
			"x ∈ F.carrier",
			"x ≠ &0",
		},
		Conclusion: "nf_order(E, W, x) = nf_rel_e(F, E, P, W) * nf_order(F, P, x)",
	}, func(ctx *Script, headline string) *GoalStackNode {
		nonnegativeOrder := ctx.Lemma(Statement{
			Binders: "∀F E:field_ops(complex). ∀P W:set(complex). ∀x:complex.",
			Hypotheses: []string{
				"nf_extension(F, E)",
				"nf_prime(F, P)",
				"W ∈ nf_fibre(F, E, P)",
				"x ∈ F.carrier",
				"x ≠ &0",
				"0 ≤ nf_order(F, P, x)",
			},
			Conclusion: "nf_order(E, W, x) = nf_rel_e(F, E, P, W) * nf_order(F, P, x)",
		}, func(
			a *Argument,
			F, E *Expr[FieldOps[Complex]],
			P, W *Expr[Set[Complex]],
			x *Expr[Complex],
			extension, prime, above, inF, nonzero, nonnegative Fact,
		) {
			hosts := a.Have(
				"F and E are hosts",
				"nf_host(F) ∧ nf_host(E)",
				By(extension, NfExtensionDef.At(F, E)))
			zero := a.Have(
				"F has ℂ's zero",
				"F.zero = complex_of_real(&0)",
				By(hosts, HostComplexOperations.At(F)))
			integersInF := a.Have(
				"the integers of F lie in F",
				"nf_integers(F).carrier ⊆ F.carrier",
				By(hosts, FieldRingProjections.At(F)))
			primeInIntegers := a.Have(
				"P lies in the integers of F",
				"P ⊆ nf_integers(F).carrier",
				By(hosts, prime, NonzeroPrimeIdeal.At(F, P)))
			t, uniformizer := a.ObtainAs[Complex](
				"take a uniformizer t at P",
				"∃t:complex. t ∈ P ∧ t ≠ F.zero ∧ nf_order(F, P, t) = 1",
				By(hosts, prime, PrimeUniformizer.At(F, P)),
				Named("t"))
			tInF := a.Have(
				"t lies in F",
				"t ∈ F.carrier",
				BySets(uniformizer, integersInF, primeInIntegers))
			orderOfT := a.Have(
				"the order of t at W is e(W/P), the exponent of W in P𝒪_E",
				"nf_order(E, W, t) = nf_rel_e(F, E, P, W)",
				By(
					extension,
					prime,
					above,
					uniformizer,
					ExtendedPrimeUniformizerExponent.At(F, E, P, W, t),
					ExtendedPrimeExponent.At(F, E, P, W)))
			orderOfX := a.Have(
				"x has ord_P(x) times the order of t at W",
				"nf_order(E, W, x) = nf_order(F, P, x) * nf_order(E, W, t)",
				By(
					extension,
					prime,
					above,
					inF,
					nonzero,
					nonnegative,
					uniformizer,
					tInF,
					zero,
					OrderInExtension.At(F, E, P, W, t, x)))
			a.Show(
				"so e(W/P) · ord_P(x)",
				By(
					orderOfX,
					orderOfT,
					int_ring.MulSym.At(a.TermAs[Int]("nf_order(F, P, x)"), a.TermAs[Int]("nf_rel_e(F, E, P, W)"))))
		})
		return ctx.Theorem(headline, func(
			a *Argument,
			F, E *Expr[FieldOps[Complex]],
			P, W *Expr[Set[Complex]],
			x *Expr[Complex],
			extension, prime, above, inF, nonzero Fact,
		) {
			a.Cases(a.TermAs[Bool]("0 ≤ nf_order(F, P, x)"))
			a.When(
				"x of nonnegative order is the case above",
				func(b *Argument, nonnegative Fact) {
					b.Show(
						"compare with a uniformizer",
						By(extension, prime, above, inF, nonzero, nonnegative, At(nonnegativeOrder, F, E, P, W, x)))
				})
			a.Otherwise(
				"x of negative order: its inverse has nonnegative order",
				func(b *Argument, negative Fact) {
					inverse := b.TermAs[Complex]("complex_inv(x)")
					hosts := b.Have(
						"F and E are hosts, F inside E",
						"nf_host(F) ∧ nf_host(E) ∧ F.carrier ⊆ E.carrier",
						By(extension, NfExtensionDef.At(F, E)))
					opsF := b.Have(
						"F has ℂ's zero and inverse",
						"F.zero = complex_of_real(&0) ∧ F.inv = complex_inv",
						By(hosts, HostComplexOperations.At(F), HostRestriction.At(F)))
					opsE := b.Have(
						"so has E",
						"E.zero = complex_of_real(&0) ∧ E.inv = complex_inv",
						By(hosts, HostComplexOperations.At(E), HostRestriction.At(E)))
					fieldF := b.Have(
						"F is a field",
						"field_on(F)",
						By(hosts, IntegersSubring.At(F)))
					fieldE := b.Have(
						"E is a field",
						"field_on(E)",
						By(hosts, IntegersSubring.At(E)))
					nonzeroInF := b.Have(
						"x is a nonzero element of F",
						"x ∈ F.carrier ∧ x ≠ F.zero",
						BySets(inF, nonzero, opsF))
					nonzeroInE := b.Have(
						"and of E",
						"x ∈ E.carrier ∧ x ≠ E.zero",
						BySets(inF, nonzero, hosts, opsE))
					inverseInF := b.Have(
						"x⁻¹ is a nonzero element of F",
						"complex_inv(x) ∈ F.carrier ∧ complex_inv(x) ≠ F.zero",
						By(Normalized, inF, nonzero, fieldF, opsF, field.InvIn.At(F, x), field.InvEqZeroOn.At(F, x)))
					inverseAtP := b.Have(
						"inverting x negates its order at P",
						"nf_order(F, P, complex_inv(x)) = -nf_order(F, P, x)",
						By(
							Normalized,
							nonzeroInF,
							opsF,
							fieldF,
							FinitePlaceValuation.At(F, P),
							hosts,
							valuation_order.InverseOrder.At(F, b.TermAs[Fun[Complex, Int]]("nf_order(F, P)"))))
					inverseAtW := b.Have(
						"and at W",
						"nf_order(E, W, complex_inv(x)) = -nf_order(E, W, x)",
						By(
							Normalized,
							nonzeroInE,
							opsE,
							fieldE,
							FinitePlaceValuation.At(E, W),
							hosts,
							valuation_order.InverseOrder.At(E, b.TermAs[Fun[Complex, Int]]("nf_order(E, W)"))))
					inverseNonnegative := b.Have(
						"so x⁻¹ has nonnegative order at P",
						"0 ≤ nf_order(F, P, complex_inv(x))",
						ByArith(inverseAtP, negative))
					orderOfInverse := b.Have(
						"the case above applies to x⁻¹",
						"nf_order(E, W, complex_inv(x)) = nf_rel_e(F, E, P, W) * nf_order(F, P, complex_inv(x))",
						By(
							extension,
							prime,
							above,
							inverseInF,
							opsF,
							inverseNonnegative,
							At(nonnegativeOrder, F, E, P, W, inverse)))
					b.Show(
						"negate both sides back",
						By(
							inverseAtP,
							inverseAtW,
							orderOfInverse,
							int_ring.MulRightNeg.At(
								b.TermAs[Int]("nf_rel_e(F, E, P, W)"), b.TermAs[Int]("nf_order(F, P, x)")),
							int_ring.NegNeg.At(b.TermAs[Int]("nf_order(E, W, x)")),
							int_ring.NegNeg.At(b.TermAs[Int]("nf_rel_e(F, E, P, W) * nf_order(F, P, x)"))))
				})
		})
	}),
})}

// RamificationProduct — ramification indices multiply above a prime: for a prime
// W of E above P, e(W) = e(P)·e(W/P). Both absolute indices are orders of the one
// rational prime p below P and W, and the order of p at W is e(W/P) times its
// order at P.
var RamificationProduct = ramificationProductThm{family.Add(registry.ProofEntry{
	Name: "RamificationProduct",
	Key:  "prop_f43ba340a6ad99fa",
	Build: family.Theorem(Statement{
		Binders: "∀F E:field_ops(complex). ∀P W:set(complex).",
		Hypotheses: []string{
			"nf_extension(F, E)",
			"nf_prime(F, P)",
			"W ∈ nf_fibre(F, E, P)",
		},
		Conclusion: "nf_e(E, W) = nf_e(F, P) * nf_rel_e(F, E, P, W)",
	}, func(
		a *Argument,
		F, E *Expr[FieldOps[Complex]],
		P, W *Expr[Set[Complex]],
		extension, prime, above Fact,
	) {
		p := a.TermAs[Nat]("nf_below(F, P)")
		rationalPrime := a.TermAs[Complex]("complex_of_real(&nf_below(F, P))")
		hosts := a.Have(
			"F and E are hosts, F inside E",
			"nf_host(F) ∧ nf_host(E) ∧ F.carrier ⊆ E.carrier",
			By(extension, NfExtensionDef.At(F, E)))
		primeW := a.Have(
			"W is a prime of E containing P",
			"nf_prime(E, W) ∧ P ⊆ W",
			By(extension, prime, above, PrimeAboveContraction.At(F, E, P, W)))
		placeP := a.Have(
			"P lies above the rational prime p below it",
			"nat_prime(nf_below(F, P)) ∧ P ∈ nf_above(F, nf_below(F, P))",
			By(hosts, prime, FinitePlaceData.At(F, P)))
		sameRationalPrime := a.Have(
			"W lies above p as well",
			"nf_below(E, W) = nf_below(F, P)",
			By(extension, prime, above, CommonRationalPrime.At(F, E, P, W)))
		zeros := a.Have(
			"F and E have ℂ's zero",
			"F.zero = complex_of_real(&0) ∧ E.zero = complex_of_real(&0)",
			By(hosts, HostComplexOperations.At(F), HostComplexOperations.At(E)))
		primeInIntegers := a.Have(
			"P and W lie in the integers of F and of E",
			"P ⊆ nf_integers(F).carrier ∧ W ⊆ nf_integers(E).carrier",
			By(hosts, prime, primeW, NonzeroPrimeIdeal.At(F, P), NonzeroPrimeIdeal.At(E, W)))
		integersInF := a.Have(
			"the integers of F lie in F",
			"nf_integers(F).carrier ⊆ F.carrier",
			By(hosts, FieldRingProjections.At(F)))
		pIntegral := a.Have(
			"p lies in P ⊆ W, so it is an integer of F and of E, and an element of F",
			"complex_of_real(&nf_below(F, P)) ∈ nf_integers(F).carrier ∧ "+
				"complex_of_real(&nf_below(F, P)) ∈ nf_integers(E).carrier ∧ "+
				"complex_of_real(&nf_below(F, P)) ∈ F.carrier",
			BySets(placeP, primeW, primeInIntegers, integersInF, NfAboveDef.At(F, p)))
		pNonzero := a.Have(
			"p ≥ 2 is not zero in F or in E",
			"complex_of_real(&nf_below(F, P)) ≠ F.zero ∧ complex_of_real(&nf_below(F, P)) ≠ E.zero",
			ByArith(zeros, placeP, nat_prime.PrimeAtLeastTwo.At(p)))
		nonnegative := a.Have(
			"an integer has nonnegative order, so p does at P and at W",
			"0 ≤ nf_order(F, P, &nf_below(F, P)) ∧ 0 ≤ nf_order(E, W, &nf_below(F, P))",
			By(
				hosts,
				prime,
				primeW,
				pIntegral,
				pNonzero,
				IntegralOrder.At(F, P, rationalPrime),
				IntegralOrder.At(E, W, rationalPrime)))
		indexAtP := a.Have(
			"e(P) is the order of p at P",
			"nf_e(F, P) = nf_order(F, P, &nf_below(F, P))",
			By(
				nonnegative,
				NfEDef.At(F, P),
				int_embed.NumOfIntSection.At(a.TermAs[Int]("nf_order(F, P, &nf_below(F, P))"))))
		indexAtW := a.Have(
			"e(W) is the order of p at W",
			"nf_e(E, W) = nf_order(E, W, &nf_below(F, P))",
			By(
				nonnegative,
				sameRationalPrime,
				NfEDef.At(E, W),
				int_embed.NumOfIntSection.At(a.TermAs[Int]("nf_order(E, W, &nf_below(F, P))"))))
		restricted := a.Have(
			"the order of p at W is e(W/P) times its order at P",
			"nf_order(E, W, &nf_below(F, P)) = nf_rel_e(F, E, P, W) * nf_order(F, P, &nf_below(F, P))",
			By(
				extension,
				prime,
				above,
				pIntegral,
				pNonzero,
				zeros,
				OrderRestriction.At(F, E, P, W, rationalPrime)))
		a.Show(
			"so e(W) = e(P)·e(W/P)",
			By(
				indexAtW,
				indexAtP,
				restricted,
				int_embed.OfNumMul.At(a.TermAs[Nat]("nf_e(F, P)"), a.TermAs[Nat]("nf_rel_e(F, E, P, W)")),
				int_embed.OfNumEq.At(
					a.TermAs[Nat]("nf_e(E, W)"), a.TermAs[Nat]("nf_e(F, P) * nf_rel_e(F, E, P, W)")),
				int_ring.MulSym.At(a.TermAs[Int]("nf_e(F, P)"), a.TermAs[Int]("nf_rel_e(F, E, P, W)"))))
	}),
})}

// ResidueExtension — the residue field k_W at a prime W of E above P is a finite
// field containing, as the image k_P of the integers of F, a copy of the residue
// field at P; the degree [k_W : k_P] is the relative residue degree f(W/P), and
// f(W) = f(P)·f(W/P). Reduction modulo W restricted to the integers of F has
// kernel 𝒪_F ∩ W = P, so k_P is the residue field at P with N(P) elements, and
// counting k_W as a k_P-vector space compares p^f(W) with p^(f(P)·[k_W : k_P]).
var ResidueExtension = residueExtensionThm{family.Add(registry.ProofEntry{
	Name: "ResidueExtension",
	Key:  "prop_9ab6e25d496e09cc",
	Build: family.Theorem(Statement{
		Binders: "∀F E:field_ops(complex). ∀P W:set(complex).",
		Hypotheses: []string{
			"nf_extension(F, E)",
			"nf_prime(F, P)",
			"W ∈ nf_fibre(F, E, P)",
		},
		Conclusion: "field_on(«kW») ∧ " +
			"finite(«kW».carrier) ∧ " +
			"subfield(«kW», «kP») ∧ " +
			"card(«kP») = number_ideal_norm(field_ring(F), P) ∧ " +
			"extension_degree(«kW», «kP», «kW».carrier) = nf_rel_f(F, E, P, W) ∧ " +
			"nf_f(E, W) = nf_f(F, P) * nf_rel_f(F, E, P, W)",
		Abbrev: Abbrev{
			{Name: "kW", Text: "ideal_quotient_field(nf_integers(E), W)"},
			{Name: "kP", Text: "image(ideal_quotient_projection(nf_integers(E), W), nf_integers(F).carrier)"},
		},
	}, func(
		a *Argument,
		F, E *Expr[FieldOps[Complex]],
		P, W *Expr[Set[Complex]],
		extension, prime, above Fact,
	) {
		integersF := a.TermAs[RingOps[Complex]]("nf_integers(F)")
		integersE := a.TermAs[RingOps[Complex]]("nf_integers(E)")
		residuesP := a.TermAs[RingOps[Set[Complex]]]("ideal_quotient_ring(nf_integers(F), P)")
		residuesW := a.TermAs[RingOps[Set[Complex]]]("ideal_quotient_ring(nf_integers(E), W)")
		kW := a.TermAs[FieldOps[Set[Complex]]]("«kW»")
		kP := a.TermAs[Set[Set[Complex]]]("«kP»")
		reduction := a.TermAs[Fun[Complex, Set[Complex]]]("ideal_quotient_projection(nf_integers(E), W)")
		induced := a.TermAs[Fun[Set[Complex], Set[Complex]]](
			"induced_map(ideal_quotient_projection(nf_integers(E), W))")
		degree := a.TermAs[Nat]("extension_degree(«kW», «kP», «kW».carrier)")
		p := a.TermAs[Nat]("nf_below(F, P)")
		hosts := a.Have(
			"F and E are hosts",
			"nf_host(F) ∧ nf_host(E)",
			By(extension, NfExtensionDef.At(F, E)))
		primeW := a.Have(
			"W is a prime of E whose contraction to the integers of F is P",
			"nf_prime(E, W) ∧ P ⊆ W ∧ nf_integers(F).carrier ∩ W = P",
			By(extension, prime, above, PrimeAboveContraction.At(F, E, P, W)))
		integersInside := a.Have(
			"the integers of F lie in those of E",
			"nf_integers(F).carrier ⊆ nf_integers(E).carrier",
			By(extension, ExtensionSubfield.At(F, E)))
		rings := a.Have(
			"the integer rings are commutative",
			"comm_ring_on(nf_integers(F)) ∧ comm_ring_on(nf_integers(E))",
			By(hosts, IntegersCommRing.At(F), IntegersCommRing.At(E)))
		maximalP := a.Have(
			"P is a maximal ideal of the integers of F",
			"ring_ideal(nf_integers(F), P) ∧ maximal_ideal(nf_integers(F), P)",
			By(hosts, prime, NonzeroPrimeIdeal.At(F, P)))
		maximalW := a.Have(
			"W is a maximal ideal of the integers of E",
			"ring_ideal(nf_integers(E), W) ∧ maximal_ideal(nf_integers(E), W)",
			By(hosts, primeW, NonzeroPrimeIdeal.At(E, W)))
		residueFieldP := a.Have(
			"the residue field at P is finite with N(P) elements",
			"field_on(ideal_quotient_field(nf_integers(F), P)) ∧ "+
				"finite(ideal_quotient_field(nf_integers(F), P).carrier) ∧ "+
				"number_ideal_norm(field_ring(F), P) = card(ideal_quotient_field(nf_integers(F), P).carrier)",
			By(hosts, prime, ResidueField.At(F, P)))
		residueFieldW := a.Have(
			"so is the residue field at W",
			"field_on(«kW») ∧ finite(«kW».carrier) ∧ number_ideal_norm(field_ring(E), W) = card(«kW».carrier)",
			By(hosts, primeW, ResidueField.At(E, W)))
		normP := a.Have(
			"P lies over p and N(P) = p^f(P), with f(P) positive",
			"nat_prime(nf_below(F, P)) ∧ "+
				"0 < nf_f(F, P) ∧ "+
				"number_ideal_norm(field_ring(F), P) = nf_below(F, P) ^ nf_f(F, P)",
			By(hosts, prime, FinitePlaceData.At(F, P)))
		normW := a.Have(
			"W lies over p too, and N(W) = p^f(W)",
			"number_ideal_norm(field_ring(E), W) = nf_below(F, P) ^ nf_f(E, W)",
			By(
				Normalized,
				hosts,
				primeW,
				extension,
				prime,
				above,
				FinitePlaceData.At(E, W),
				CommonRationalPrime.At(F, E, P, W)))
		sameCarrier := a.Have(
			"the residue ring at P is the ring of the residue field",
			"ideal_quotient_ring(nf_integers(F), P).carrier = ideal_quotient_field(nf_integers(F), P).carrier",
			Simp(
				Rev(quotient_ring.IdealQuotientFieldRing.Inst[Complex]()),
				Fwd(field.FieldRingDef),
				Fwd(module_record.RingCarrierDef)),
			Basic())
		projection := a.Have(
			"reduction modulo W is a ring homomorphism with kernel W",
			"ring_homomorphism(nf_integers(E), "+
				"    ideal_quotient_ring(nf_integers(E), W), "+
				"    ideal_quotient_projection(nf_integers(E), W)) ∧ "+
				"ring_kernel(ideal_quotient_ring(nf_integers(E), W).zero, "+
				"    nf_integers(E).carrier, "+
				"    ideal_quotient_projection(nf_integers(E), W)) = "+
				"W",
			By(rings, maximalW, quotient_ring.IdealQuotientProjection.At(integersE, W)))
		restricted := a.Have(
			"so is its restriction to the integers of F",
			"ring_homomorphism(nf_integers(F), "+
				"    ideal_quotient_ring(nf_integers(E), W), "+
				"    ideal_quotient_projection(nf_integers(E), W))",
			By(
				extension,
				projection,
				IntegersInclusion.At(F, E),
				ring_homomorphism.RingHomCompose.At(
					integersF,
					integersE,
					residuesW,
					a.TermAs[Fun[Complex, Complex]]("λz:complex. z"),
					reduction)))
		kernel := a.Have(
			"whose kernel is 𝒪_F ∩ W = P",
			"ring_kernel(ideal_quotient_ring(nf_integers(E), W).zero, "+
				"    nf_integers(F).carrier, "+
				"    ideal_quotient_projection(nf_integers(E), W)) = "+
				"P",
			Simp(Fwd(set_basic.Extension)),
			Derive(func(b *Argument) {
				b.FixAs[Complex]("x")
				inP := b.Have(
					"x lies in P exactly when it is an integer of F in W",
					"x ∈ P ⇔ x ∈ nf_integers(F).carrier ∧ x ∈ W",
					BySets(primeW))
				inW := b.Have(
					"x lies in W exactly when it is an integer of E reducing to zero",
					"x ∈ W ⇔ "+
						"x ∈ nf_integers(E).carrier ∧ "+
						"ideal_quotient_projection(nf_integers(E), W, x) = ideal_quotient_ring(nf_integers(E), W).zero",
					BySets(
						projection,
						ring_homomorphism.RingKernelDef.At(
							b.TermAs[Set[Complex]]("ideal_quotient_ring(nf_integers(E), W).zero"),
							b.TermAs[Set[Complex]]("nf_integers(E).carrier"),
							reduction)))
				integral := b.Have(
					"an integer of F is one of E",
					"x ∈ nf_integers(F).carrier ⇒ x ∈ nf_integers(E).carrier",
					BySets(integersInside))
				inKernel := b.Have(
					"x lies in the kernel exactly when it is an integer of F reducing to zero",
					"x ∈ "+
						"ring_kernel(ideal_quotient_ring(nf_integers(E), W).zero, "+
						"    nf_integers(F).carrier, "+
						"    ideal_quotient_projection(nf_integers(E), W)) ⇔ "+
						"x ∈ nf_integers(F).carrier ∧ "+
						"ideal_quotient_projection(nf_integers(E), W, x) = ideal_quotient_ring(nf_integers(E), W).zero",
					BySets(ring_homomorphism.RingKernelDef.At(
						b.TermAs[Set[Complex]]("ideal_quotient_ring(nf_integers(E), W).zero"),
						b.TermAs[Set[Complex]]("nf_integers(F).carrier"),
						reduction)))
				b.Show(
					"the two descriptions agree",
					By(inP, inW, integral, inKernel))
			}))
		isomorphism := a.Have(
			"so the residue ring at P is isomorphic to k_P",
			"ring_isomorphism(ideal_quotient_ring(nf_integers(F), P), "+
				"    restrict_ring(ideal_quotient_ring(nf_integers(E), W), «kP»), "+
				"    induced_map(ideal_quotient_projection(nf_integers(E), W)))",
			By(
				Normalized,
				restricted,
				kernel,
				quotient_ring.KernelQuotientImage.At(integersF, residuesW, reduction)))
		imageCarrier := a.Have(
			"the restricted residue ring at W is carried by k_P",
			"restrict_ring(ideal_quotient_ring(nf_integers(E), W), «kP»).carrier = «kP»",
			By(module_record.RestrictRingDef, module_record.RingCarrierDef))
		injective := a.Have(
			"the induced map is injective on the residue ring at P, with image k_P",
			"injective_on(ideal_quotient_ring(nf_integers(F), P).carrier, "+
				"    induced_map(ideal_quotient_projection(nf_integers(E), W))) ∧ "+
				"image(induced_map(ideal_quotient_projection(nf_integers(E), W)), "+
				"    ideal_quotient_ring(nf_integers(F), P).carrier) = "+
				"«kP»",
			By(
				isomorphism,
				imageCarrier,
				ring_homomorphism.RingIsomorphismDef.At(
					residuesP,
					a.TermAs[RingOps[Set[Complex]]]("restrict_ring(ideal_quotient_ring(nf_integers(E), W), «kP»)"),
					induced)))
		sizeOfKP := a.Have(
			"k_P has as many elements as the residue field at P",
			"card(«kP») = card(ideal_quotient_field(nf_integers(F), P).carrier)",
			By(
				injective,
				residueFieldP,
				sameCarrier,
				cardinality.CardImageInj.At(
					induced,
					a.TermAs[Set[Set[Complex]]]("ideal_quotient_ring(nf_integers(F), P).carrier"))))
		intoField := a.Have(
			"reduction maps the integers of F into the ring of k_W",
			"ring_homomorphism(nf_integers(F), field_ring(«kW»), ideal_quotient_projection(nf_integers(E), W))",
			By(Normalized, restricted, quotient_ring.IdealQuotientFieldRing.At(integersE, W)))
		kernelP := a.Have(
			"an integer of F reduces to zero in k_W exactly when it lies in P",
			Statement{
				Binders: "∀x:complex.",
				Hypotheses: []string{
					"x ∈ nf_integers(F).carrier",
				},
				Conclusion: "ideal_quotient_projection(nf_integers(E), W, x) = «kW».zero ⇔ x ∈ P",
			},
			Derive(func(b *Argument) {
				b.FixAs[Complex]("x")
				integral := b.Assume()
				sameZero := b.Have(
					"k_W and the residue ring at W have one zero",
					"«kW».zero = ideal_quotient_ring(nf_integers(E), W).zero",
					By(
						quotient_ring.IdealQuotientFieldRing.At(integersE, W),
						field.FieldRingDef.At(kW),
						module_record.RingZeroDef))
				inKernel := b.Have(
					"x lies in the kernel exactly when it reduces to zero",
					"x ∈ "+
						"ring_kernel(ideal_quotient_ring(nf_integers(E), W).zero, "+
						"    nf_integers(F).carrier, "+
						"    ideal_quotient_projection(nf_integers(E), W)) ⇔ "+
						"x ∈ nf_integers(F).carrier ∧ "+
						"ideal_quotient_projection(nf_integers(E), W, x) = ideal_quotient_ring(nf_integers(E), W).zero",
					BySets(ring_homomorphism.RingKernelDef.At(
						b.TermAs[Set[Complex]]("ideal_quotient_ring(nf_integers(E), W).zero"),
						b.TermAs[Set[Complex]]("nf_integers(F).carrier"),
						reduction)))
				b.Show(
					"the kernel is P",
					By(Normalized, integral, inKernel, kernel, sameZero))
			}))
		subfield := a.Have(
			"the image of the integers of F under reduction by the maximal P is a subfield",
			"subfield(«kW», «kP»)",
			By(
				intoField,
				maximalP,
				residueFieldW,
				kernelP,
				rings,
				ring_homomorphism.MaximalKernelImageSubfield.At(integersF, kW, reduction, P)))
		size := a.Have(
			"k_W is a finite vector space over k_P",
			"card(«kW».carrier) = card(«kP») ^ extension_degree(«kW», «kP», «kW».carrier)",
			By(
				subfield,
				residueFieldW,
				field.CarrierSubfield.At(kW),
				field.SubfieldSubset.At(kW, kP),
				finite_field.FiniteSubfieldSize.At(kW, kP, a.TermAs[Set[Set[Complex]]]("«kW».carrier"))))
		powers := a.Have(
			"so p^f(W) = p^(f(P)·[k_W : k_P])",
			"nf_below(F, P) ^ nf_f(E, W) = "+
				"nf_below(F, P) ^ (nf_f(F, P) * extension_degree(«kW», «kP», «kW».carrier))",
			By(
				residueFieldW,
				residueFieldP,
				normP,
				normW,
				size,
				sizeOfKP,
				nat_arith.PowPow.At(p, a.TermAs[Nat]("nf_f(F, P)"), degree)))
		exponents := a.Have(
			"powers of p ≥ 2 are distinct, so f(W) = f(P)·[k_W : k_P]",
			"nf_f(E, W) = nf_f(F, P) * extension_degree(«kW», «kP», «kW».carrier)",
			ByArith(
				normP,
				powers,
				nat_prime.PrimeAtLeastTwo.At(p),
				nat_order.LessThanPow.At(
					p,
					a.TermAs[Nat]("nf_f(E, W)"),
					a.TermAs[Nat]("nf_f(F, P) * extension_degree(«kW», «kP», «kW».carrier)")),
				nat_order.LessThanPow.At(
					p,
					a.TermAs[Nat]("nf_f(F, P) * extension_degree(«kW», «kP», «kW».carrier)"),
					a.TermAs[Nat]("nf_f(E, W)"))))
		positiveDegree := a.Have(
			"f(P) is not zero",
			"nf_f(F, P) ≠ 0",
			ByArith(normP))
		relative := a.Have(
			"so [k_W : k_P] = f(W)/f(P) = f(W/P)",
			"extension_degree(«kW», «kP», «kW».carrier) = nf_rel_f(F, E, P, W)",
			By(
				exponents,
				positiveDegree,
				NfRelFDef.At(F, E, P, W),
				nat_div_mod.DivMult.At(a.TermAs[Nat]("nf_f(F, P)"), degree)))
		a.Show(
			"k_W is a finite extension of k_P of degree f(W/P)",
			By(residueFieldP, residueFieldW, sizeOfKP, subfield, relative, exponents))
	}),
})}

// RelativeIndicesTower — relative ramification indices and residue degrees
// multiply along a tower F ⊆ E ⊆ L: for U above W above P, e(U/P) = e(W/P)·e(U/W)
// and f(U/P) = f(W/P)·f(U/W). Each absolute index at U factors through W and
// through P directly, and the positive absolute index at P cancels.
var RelativeIndicesTower = relativeIndicesTowerThm{family.Add(registry.ProofEntry{
	Name: "RelativeIndicesTower",
	Key:  "prop_41c179de3307020b",
	Build: family.Theorem(Statement{
		Binders: "∀F E:field_ops(complex). ∀P W:set(complex). ∀L:field_ops(complex). ∀U:set(complex).",
		Hypotheses: []string{
			"nf_extension(F, E)",
			"nf_prime(F, P)",
			"W ∈ nf_fibre(F, E, P)",
			"nf_extension(E, L)",
			"U ∈ nf_fibre(E, L, W)",
		},
		Conclusion: "nf_rel_e(F, L, P, U) = nf_rel_e(F, E, P, W) * nf_rel_e(E, L, W, U) ∧ " +
			"nf_rel_f(F, L, P, U) = nf_rel_f(F, E, P, W) * nf_rel_f(E, L, W, U)",
	}, func(
		a *Argument,
		F, E *Expr[FieldOps[Complex]],
		P, W *Expr[Set[Complex]],
		L *Expr[FieldOps[Complex]],
		U *Expr[Set[Complex]],
		extension, prime, above, upperExtension, aboveW Fact,
	) {
		hosts := a.Have(
			"F and E are hosts, F inside E",
			"nf_host(F) ∧ nf_host(E) ∧ F.carrier ⊆ E.carrier",
			By(extension, NfExtensionDef.At(F, E)))
		upperHost := a.Have(
			"L is a host containing E",
			"nf_host(L) ∧ E.carrier ⊆ L.carrier",
			By(upperExtension, NfExtensionDef.At(E, L)))
		primeW := a.Have(
			"W is a prime of E containing P",
			"nf_prime(E, W) ∧ P ⊆ W",
			By(extension, prime, above, PrimeAboveContraction.At(F, E, P, W)))
		tower := a.Have(
			"so L is an extension of F",
			"nf_extension(F, L)",
			BySets(hosts, upperHost, NfExtensionDef.At(F, L)))
		primeU := a.Have(
			"U is a prime of L containing W",
			"nf_prime(L, U) ∧ W ⊆ U",
			BySets(aboveW, NfFibreDef.At(E, L, W)))
		aboveP := a.Have(
			"so U lies above P",
			"U ∈ nf_fibre(F, L, P)",
			BySets(primeU, primeW, NfFibreDef.At(F, L, P)))
		positive := a.Have(
			"the absolute indices at P are positive",
			"0 < nf_e(F, P) ∧ 0 < nf_f(F, P)",
			By(hosts, prime, FinitePlaceData.At(F, P)))
		ramificationW := a.Have(
			"e(W) = e(P)·e(W/P)",
			"nf_e(E, W) = nf_e(F, P) * nf_rel_e(F, E, P, W)",
			By(extension, prime, above, RamificationProduct.At(F, E, P, W)))
		ramificationUW := a.Have(
			"e(U) = e(W)·e(U/W)",
			"nf_e(L, U) = nf_e(E, W) * nf_rel_e(E, L, W, U)",
			By(upperExtension, primeW, aboveW, RamificationProduct.At(E, L, W, U)))
		ramificationUP := a.Have(
			"e(U) = e(P)·e(U/P)",
			"nf_e(L, U) = nf_e(F, P) * nf_rel_e(F, L, P, U)",
			By(tower, prime, aboveP, RamificationProduct.At(F, L, P, U)))
		residueW := a.Have(
			"f(W) = f(P)·f(W/P)",
			"nf_f(E, W) = nf_f(F, P) * nf_rel_f(F, E, P, W)",
			By(extension, prime, above, ResidueExtension.At(F, E, P, W)))
		residueUW := a.Have(
			"f(U) = f(W)·f(U/W)",
			"nf_f(L, U) = nf_f(E, W) * nf_rel_f(E, L, W, U)",
			By(upperExtension, primeW, aboveW, ResidueExtension.At(E, L, W, U)))
		residueUP := a.Have(
			"f(U) = f(P)·f(U/P)",
			"nf_f(L, U) = nf_f(F, P) * nf_rel_f(F, L, P, U)",
			By(tower, prime, aboveP, ResidueExtension.At(F, L, P, U)))
		ramification := a.Have(
			"cancel e(P) > 0",
			"nf_rel_e(F, L, P, U) = nf_rel_e(F, E, P, W) * nf_rel_e(E, L, W, U)",
			ByArith(positive, ramificationW, ramificationUW, ramificationUP))
		residue := a.Have(
			"cancel f(P) > 0",
			"nf_rel_f(F, L, P, U) = nf_rel_f(F, E, P, W) * nf_rel_f(E, L, W, U)",
			ByArith(positive, residueW, residueUW, residueUP))
		a.Show(
			"both indices multiply along the tower",
			By(ramification, residue))
	}),
})}

// PrimeContraction — a prime W of E above the rational prime p below a prime P
// of F contracts to a prime 𝒪_F ∩ W of F above p, and W lies over P exactly
// when that contraction is P. The contraction is the preimage of W under the
// inclusion of the integers, so prime, and it holds p, so it is nonzero.
var PrimeContraction = primeContractionThm{family.Add(registry.ProofEntry{
	Name: "PrimeContraction",
	Key:  "prop_104f54e378a14615",
	Build: family.Theorem(Statement{
		Binders: "∀F E:field_ops(complex). ∀P W:set(complex).",
		Hypotheses: []string{
			"nf_extension(F, E)",
			"nf_prime(F, P)",
			"W ∈ nf_above(E, nf_below(F, P))",
		},
		Conclusion: "nf_integers(F).carrier ∩ W ∈ nf_above(F, nf_below(F, P)) ∧ " +
			"(W ∈ nf_fibre(F, E, P) ⇔ nf_integers(F).carrier ∩ W = P)",
	}, func(
		a *Argument,
		F, E *Expr[FieldOps[Complex]],
		P, W *Expr[Set[Complex]],
		extension, prime, aboveP Fact,
	) {
		p := a.TermAs[Nat]("nf_below(F, P)")
		integersF := a.TermAs[RingOps[Complex]]("nf_integers(F)")
		integersE := a.TermAs[RingOps[Complex]]("nf_integers(E)")
		hosts := a.Have(
			"F and E are hosts",
			"nf_host(F) ∧ nf_host(E)",
			By(extension, NfExtensionDef.At(F, E)))
		primeW := a.Have(
			"W is a prime of E holding p",
			"nf_prime(E, W) ∧ complex_of_real(&nf_below(F, P)) ∈ W",
			BySets(aboveP, NfAboveDef.At(E, p)))
		primeIdealW := a.Have(
			"so a prime ideal of the integers of E",
			"prime_ideal(nf_integers(E), W)",
			By(primeW, NfPrimeDef.At(E, W)))
		rings := a.Have(
			"the integer rings are commutative",
			"comm_ring_on(nf_integers(F)) ∧ comm_ring_on(nf_integers(E))",
			By(hosts, IntegersCommRing.At(F), IntegersCommRing.At(E)))
		preimage := a.Have(
			"the preimage of W under the inclusion is 𝒪_F ∩ W",
			"preimage_on(nf_integers(F).carrier, λz:complex. z, W) = nf_integers(F).carrier ∩ W",
			BySets())
		contractionPrime := a.Have(
			"so 𝒪_F ∩ W is a prime ideal of the integers of F",
			"prime_ideal(nf_integers(F), nf_integers(F).carrier ∩ W)",
			By(
				Normalized,
				primeIdealW,
				rings,
				preimage,
				extension,
				IntegersInclusion.At(F, E),
				ring_homomorphism.PreimagePrime.At(
					integersF, integersE, a.TermAs[Fun[Complex, Complex]]("λz:complex. z"), W)))
		placeP := a.Have(
			"P lies above p, inside the integers of F",
			"nat_prime(nf_below(F, P)) ∧ P ∈ nf_above(F, nf_below(F, P)) ∧ P ⊆ nf_integers(F).carrier",
			By(hosts, prime, FinitePlaceData.At(F, P), NonzeroPrimeIdeal.At(F, P)))
		pInContraction := a.Have(
			"p lies in P and in W, so in 𝒪_F ∩ W",
			"complex_of_real(&nf_below(F, P)) ∈ nf_integers(F).carrier ∩ W",
			BySets(placeP, primeW, NfAboveDef.At(F, p)))
		pNonzero := a.Have(
			"p ≥ 2 is not zero",
			"complex_of_real(&nf_below(F, P)) ≠ &0",
			ByArith(placeP, nat_prime.PrimeAtLeastTwo.At(p)))
		contraction := a.Have(
			"so 𝒪_F ∩ W is a nonzero prime of F above p",
			"nf_integers(F).carrier ∩ W ∈ nf_above(F, nf_below(F, P))",
			BySets(
				contractionPrime,
				pInContraction,
				pNonzero,
				NfPrimeDef.At(F, a.TermAs[Set[Complex]]("nf_integers(F).carrier ∩ W")),
				NfAboveDef.At(F, p)))
		overP := a.Have(
			"W lies over P exactly when its contraction is P",
			"W ∈ nf_fibre(F, E, P) ⇔ nf_integers(F).carrier ∩ W = P",
			Derive(func(b *Argument) {
				b.Iff()
				b.Forward(
					"a prime over P contracts to P",
					func(c *Argument, overW Fact) {
						c.Show(
							"by the contraction of a prime above P",
							By(extension, prime, overW, PrimeAboveContraction.At(F, E, P, W)))
					})
				b.Backward(
					"a prime contracting to P contains P",
					func(c *Argument, contracts Fact) {
						c.Show(
							"so lies over P",
							BySets(primeW, contracts, NfFibreDef.At(F, E, P)))
					})
			}))
		a.Show(
			"the contraction and the criterion",
			By(contraction, overP))
	}),
})}

// IsolatedUniformizer — a nonzero prime P has an integral uniformizer lying in no
// other prime above the same rational prime p. Separate P from the other primes
// above p by an integer e that is 1 modulo P and lies in each of them; e is a unit
// modulo P², say e·c + y = 1 with y in P², and for a uniformizer t the integer
// x = t + (1 − t)·y is t modulo P², so of order 1, and is 1 modulo the others,
// x − 1 being (t − 1)·e·c.
var IsolatedUniformizer = isolatedUniformizerThm{family.Add(registry.ProofEntry{
	Name: "IsolatedUniformizer",
	Key:  "prop_154cd9d1b661965e",
	Build: family.Sections(Statement{
		Binders: "∀K:field_ops(complex). ∀P:set(complex).",
		Hypotheses: []string{
			"nf_host(K)",
			"nf_prime(K, P)",
		},
		Conclusion: "∃u:complex. " +
			"    u ∈ nf_integers(K).carrier ∧ " +
			"    u ≠ K.zero ∧ " +
			"    nf_order(K, P, u) = 1 ∧ " +
			"    (∀Q:set(complex). Q ∈ nf_above(K, nf_below(K, P)) ∧ Q ≠ P ⇒ u ∉ Q)",
	}, func(ctx *Script, headline string) *GoalStackNode {
		ringOperations := ctx.Lemma(Statement{
			Binders: "∀K:field_ops(complex).",
			Hypotheses: []string{
				"nf_host(K)",
			},
			Conclusion: "number_field(K) ∧ " +
				"field_on(K) ∧ " +
				"comm_ring_on(nf_integers(K)) ∧ " +
				"subring(field_ring(K), nf_integers(K).carrier) ∧ " +
				"nf_integers(K) = restrict_ring(field_ring(K), nf_integers(K).carrier) ∧ " +
				"nf_integers(K).one = complex_of_real(&1) ∧ " +
				"nf_integers(K).zero = K.zero ∧ " +
				"nf_integers(K).add = complex_add ∧ " +
				"nf_integers(K).mul = complex_mul ∧ " +
				"nf_integers(K).sub = complex_sub ∧ " +
				"nf_integers(K).neg = complex_neg ∧ " +
				"K.one = complex_of_real(&1) ∧ " +
				"K.add = complex_add ∧ " +
				"K.mul = complex_mul",
		}, func(a *Argument, K *Expr[FieldOps[Complex]], host Fact) {
			ringK := a.TermAs[RingOps[Complex]]("field_ring(K)")
			carrier := a.TermAs[Set[Complex]]("nf_integers(K).carrier")
			subring := a.Have(
				"the integers of K form a commutative subring of the field K",
				"number_field(K) ∧ "+
					"field_on(K) ∧ "+
					"comm_ring_on(nf_integers(K)) ∧ "+
					"subring(field_ring(K), nf_integers(K).carrier) ∧ "+
					"nf_integers(K) = restrict_ring(field_ring(K), nf_integers(K).carrier)",
				By(host, IntegersSubring.At(K), IntegersCommRing.At(K)))
			hostOperations := a.Have(
				"K computes with ℂ's one, sum, product and difference",
				"K.one = complex_of_real(&1) ∧ K.add = complex_add ∧ K.mul = complex_mul ∧ K.sub = complex_sub",
				By(host, HostComplexOperations.At(K), HostRestriction.At(K)))
			a.Show(
				"the integers carry the operations of K, which are ℂ's",
				By(
					subring,
					hostOperations,
					HostRingOperations.At(K),
					host,
					module_record.RestrictRingDef.At(ringK, carrier),
					field.FieldRingDef.At(K),
					module_record.RingOneDef,
					module_record.RingZeroDef,
					module_record.RingAddDef,
					module_record.RingMulDef,
					module_record.RingSubDef,
					module_record.RingNegDef))
		})
		outsideByOne := ctx.Lemma(Statement{
			Binders: "∀K:field_ops(complex). ∀Q:set(complex). ∀z:complex.",
			Hypotheses: []string{
				"nf_host(K)",
				"nf_prime(K, Q)",
				"z - complex_of_real(&1) ∈ Q",
			},
			Conclusion: "z ∉ Q",
		}, func(
			a *Argument,
			K *Expr[FieldOps[Complex]],
			Q *Expr[Set[Complex]],
			z *Expr[Complex],
			host, prime, nearOne Fact,
		) {
			integers := a.TermAs[RingOps[Complex]]("nf_integers(K)")
			ring := a.Have(
				"the integers of K form a commutative ring computing as ℂ does",
				"comm_ring_on(nf_integers(K)) ∧ "+
					"nf_integers(K).one = complex_of_real(&1) ∧ "+
					"nf_integers(K).add = complex_add ∧ "+
					"nf_integers(K).neg = complex_neg",
				By(host, At(ringOperations, K)))
			ideal := a.Have(
				"Q is a prime ideal of the integers",
				"prime_ideal(nf_integers(K), Q) ∧ ring_ideal(nf_integers(K), Q)",
				By(host, prime, NonzeroPrimeIdeal.At(K, Q)))
			oneOutside := a.Have(
				"the prime Q does not hold 1",
				"complex_of_real(&1) ∉ Q",
				By(Normalized, ring, ideal, ring_ideal.PrimeIdealProper.At(integers, Q)))
			difference := a.Have(
				"z − (z − 1) = 1",
				"z + -(z - complex_of_real(&1)) = complex_of_real(&1)",
				ByArith(complex_field.CommRing))
			a.Show(
				"if Q held z it would hold z − (z − 1) = 1",
				By(
					ring,
					ideal,
					nearOne,
					difference,
					oneOutside,
					ring_ideal.IdealSub.At(integers, Q, z, a.TermAs[Complex]("z - complex_of_real(&1)"))))
		})
		return ctx.Theorem(headline, func(
			a *Argument,
			K *Expr[FieldOps[Complex]],
			P *Expr[Set[Complex]],
			host, prime Fact,
		) {
			integers := a.TermAs[RingOps[Complex]]("nf_integers(K)")
			carrier := a.TermAs[Set[Complex]]("nf_integers(K).carrier")
			p := a.TermAs[Nat]("nf_below(K, P)")
			above := a.TermAs[Set[Set[Complex]]]("nf_above(K, nf_below(K, P))")
			square := a.TermAs[Set[Complex]]("ideal_pow(nf_integers(K), P, 2)")
			one := a.TermAs[Complex]("complex_of_real(&1)")
			two := a.TermAs[Nat]("2")
			ring := a.Have(
				"the integers of the field K form a commutative subring computing as ℂ does",
				"number_field(K) ∧ "+
					"field_on(K) ∧ "+
					"comm_ring_on(nf_integers(K)) ∧ "+
					"subring(field_ring(K), nf_integers(K).carrier) ∧ "+
					"nf_integers(K) = restrict_ring(field_ring(K), nf_integers(K).carrier) ∧ "+
					"nf_integers(K).one = complex_of_real(&1) ∧ "+
					"nf_integers(K).zero = K.zero ∧ "+
					"nf_integers(K).add = complex_add ∧ "+
					"nf_integers(K).mul = complex_mul ∧ "+
					"nf_integers(K).sub = complex_sub ∧ "+
					"nf_integers(K).neg = complex_neg ∧ "+
					"K.one = complex_of_real(&1) ∧ "+
					"K.add = complex_add ∧ "+
					"K.mul = complex_mul",
				By(host, At(ringOperations, K)))
			primeP := a.Have(
				"P is a maximal ideal of the integers",
				"prime_ideal(nf_integers(K), P) ∧ "+
					"ring_ideal(nf_integers(K), P) ∧ "+
					"maximal_ideal(nf_integers(K), P) ∧ "+
					"P ⊆ nf_integers(K).carrier",
				By(host, prime, NonzeroPrimeIdeal.At(K, P)))
			place := a.Have(
				"P lies above the rational prime p below it",
				"nat_prime(nf_below(K, P)) ∧ P ∈ nf_above(K, nf_below(K, P))",
				By(host, prime, FinitePlaceData.At(K, P)))
			finiteAbove := a.Have(
				"only finitely many primes lie above p",
				"finite(nf_above(K, nf_below(K, P)))",
				By(host, place, PrimeDegreeSum.At(K, p)))
			maximals := a.Have(
				"the primes above p are maximal ideals of the integers",
				"∀I:set(complex). I ∈ nf_above(K, nf_below(K, P)) ⇒ maximal_ideal(nf_integers(K), I)",
				Derive(func(b *Argument) {
					I := b.FixAs[Set[Complex]]("I")
					aboveI := b.Assume()
					primeI := b.Have(
						"I is a nonzero prime",
						"nf_prime(K, I)",
						BySets(aboveI, NfAboveDef.At(K, p)))
					b.Show(
						"so maximal",
						By(host, primeI, NonzeroPrimeIdeal.At(K, I)))
				}))
			e, separator := a.ObtainAs[Complex](
				"separate P from the other primes above p: e is 1 modulo P and lies in each of them",
				"∃e:complex. "+
					"    e ∈ nf_integers(K).carrier ∧ "+
					"    e - complex_of_real(&1) ∈ P ∧ "+
					"    (∀V:set(complex). V ∈ nf_above(K, nf_below(K, P)) ∧ V ≠ P ⇒ e ∈ V)",
				By(ring, place, finiteAbove, maximals, ring_ideal.MaximalSeparator.At(integers, above, P)),
				Named("e"))
			separates := a.Conjuncts(
				separator,
				"e is an integer",
				"e is 1 modulo P",
				"e lies in every other prime above p")
			eOutside := a.Have(
				"so e is not in P",
				"e ∉ P",
				By(host, prime, separates[1], At(outsideByOne, K, P, e)))
			c, y, unit := a.Obtain2As[Complex, Complex](
				"e is a unit modulo P²: e·c + y = 1 with y in P²",
				"∃c y:complex. "+
					"    c ∈ nf_integers(K).carrier ∧ "+
					"    y ∈ "+
					"    monoid_pow(fractional_mul(field_ring(K), nf_integers(K).carrier), "+
					"        nf_integers(K).carrier, "+
					"        P, "+
					"        2) ∧ "+
					"    K.add(K.mul(e, c), y) = K.one",
				By(
					ring,
					primeP,
					separates[0],
					eOutside,
					subring_localization.UnitModuloMaximalPowers.At(K, carrier, P, e, two)),
				Named("c", "y"))
			unitParts := a.Conjuncts(
				unit,
				"c is an integer",
				"y lies in P²",
				"e·c + y = 1")
			inSquare := a.Have(
				"y lies in the ideal P², and e·c + y = 1",
				"y ∈ ideal_pow(nf_integers(K), P, 2) ∧ e * c + y = complex_of_real(&1)",
				By(
					ring,
					primeP,
					unitParts[1],
					unitParts[2],
					ideal_factorization.IntegralPowAsFractional.At(K, carrier, P, two)))
			squareIdeal := a.Have(
				"P² is an ideal inside P",
				"ring_ideal(nf_integers(K), ideal_pow(nf_integers(K), P, 2)) ∧ ideal_pow(nf_integers(K), P, 2) ⊆ P",
				By(host, prime, PrimePowerExponents.At(K, P, two), PrimeFirstPowers.At(K, P)))
			t, uniformizer := a.ObtainAs[Complex](
				"take a uniformizer t at P",
				"∃t:complex. t ∈ P ∧ t ≠ K.zero ∧ nf_order(K, P, t) = 1",
				By(host, prime, PrimeUniformizer.At(K, P)),
				Named("t"))
			oneIntegral := a.Have(
				"1 is an integer",
				"complex_of_real(&1) ∈ nf_integers(K).carrier",
				By(Normalized, ring, comm_ring.OneIn.At(integers)))
			integral := a.Have(
				"t and y lie in P, so are integers",
				"t ∈ nf_integers(K).carrier ∧ y ∈ nf_integers(K).carrier",
				BySets(uniformizer, inSquare, primeP, squareIdeal))
			oneMinusT := a.TermAs[Complex]("complex_of_real(&1) - t")
			correctionTerm := a.TermAs[Complex]("(complex_of_real(&1) - t) * y")
			correction := a.Have(
				"(1 − t)·y lies in P²",
				"(complex_of_real(&1) - t) * y ∈ ideal_pow(nf_integers(K), P, 2)",
				By(
					ring,
					squareIdeal,
					oneIntegral,
					integral,
					inSquare,
					comm_ring.SubIn.At(integers, one, t),
					ring_ideal.IdealMul.At(integers, square, oneMinusT, y)))
			correctionInP := a.Have(
				"so in P",
				"(complex_of_real(&1) - t) * y ∈ P",
				BySets(squareIdeal, correction))
			x, xDef := a.LetAs[Complex]("x", "t + (complex_of_real(&1) - t) * y")
			xInP := a.Have(
				"x lies in P",
				"x ∈ P",
				xDef.Rw(),
				By(
					ring,
					primeP,
					uniformizer,
					correctionInP,
					ring_ideal.IdealAdd.At(integers, P, t, correctionTerm)))
			xIntegral := a.Have(
				"so x is an integer",
				"x ∈ nf_integers(K).carrier",
				BySets(xInP, primeP))
			orderBelowTwo := a.Have(
				"t has order 1",
				"¬(2 ≤ nf_order(K, P, t))",
				ByArith(uniformizer))
			tOutsideSquare := a.Have(
				"so t is not in P²",
				"t ∉ ideal_pow(nf_integers(K), P, 2)",
				By(host, prime, uniformizer, integral, orderBelowTwo, PrimePowerMembership.At(K, P, two, t)))
			nearT := a.Have(
				"x − t = (1 − t)·y lies in P²",
				"x - t ∈ ideal_pow(nf_integers(K), P, 2)",
				Derive(func(b *Argument) {
					difference := b.Have(
						"x − t is the correction (1 − t)·y",
						"x - t = (complex_of_real(&1) - t) * y",
						xDef.Rw(),
						ByArith(complex_field.CommRing))
					b.Show(
						"which lies in P²",
						By(difference, correction))
				}))
			xOutsideSquare := a.Have(
				"so x is not in P², or t = x − (x − t) would be",
				"x ∉ ideal_pow(nf_integers(K), P, 2)",
				Derive(func(b *Argument) {
					difference := b.Have(
						"x − (x − t) = t",
						"x + -(x - t) = t",
						ByArith(complex_field.CommRing))
					b.Show(
						"P² holds x − t, and t is not in P²",
						By(
							ring,
							squareIdeal,
							nearT,
							difference,
							tOutsideSquare,
							ring_ideal.IdealSub.At(integers, square, x, b.TermAs[Complex]("x - t"))))
				}))
			xNonzero := a.Have(
				"so x is not zero, P² holding 0",
				"x ≠ K.zero",
				By(Normalized, ring, squareIdeal, xOutsideSquare, ring_ideal.IdealZero.At(integers, square)))
			orderBounds := a.Have(
				"x lies in P but not in P²",
				"1 ≤ nf_order(K, P, x) ∧ ¬(2 ≤ nf_order(K, P, x))",
				By(
					host,
					prime,
					xInP,
					xIntegral,
					xNonzero,
					xOutsideSquare,
					PrimePowerMembership.At(K, P, a.TermAs[Nat]("1"), x),
					PrimePowerMembership.At(K, P, two, x),
					PrimeFirstPowers.At(K, P)))
			order := a.Have(
				"so x has order 1",
				"nf_order(K, P, x) = 1",
				ByArith(orderBounds))
			nearOne := a.Have(
				"x − 1 = (t − 1)·(e·c)",
				"x - complex_of_real(&1) = (t - complex_of_real(&1)) * (e * c)",
				Derive(func(b *Argument) {
					remainder := b.Have(
						"1 − y = e·c",
						"complex_of_real(&1) - y = e * c",
						ByArith(inSquare))
					factored := b.Have(
						"x − 1 = (t − 1)·(1 − y)",
						"x - complex_of_real(&1) = (t - complex_of_real(&1)) * (complex_of_real(&1) - y)",
						xDef.Rw(),
						ByArith(complex_field.CommRing))
					b.Show(
						"substitute e·c for 1 − y",
						By(Normalized, remainder, factored))
				}))
			tMinusOne := a.TermAs[Complex]("t - complex_of_real(&1)")
			others := a.Have(
				"x is 1 modulo every other prime above p, so lies in none of them",
				"∀Q:set(complex). Q ∈ nf_above(K, nf_below(K, P)) ∧ Q ≠ P ⇒ x ∉ Q",
				Derive(func(b *Argument) {
					Q := b.FixAs[Set[Complex]]("Q")
					other := b.Assume()
					primeQ := b.Have(
						"Q is a nonzero prime",
						"nf_prime(K, Q)",
						BySets(other, NfAboveDef.At(K, p)))
					idealQ := b.Have(
						"Q is an ideal of the integers",
						"ring_ideal(nf_integers(K), Q)",
						By(host, primeQ, NonzeroPrimeIdeal.At(K, Q)))
					multipleOfE := b.Have(
						"Q holds e, so e·c",
						"e * c ∈ Q",
						By(
							Normalized,
							ring,
							idealQ,
							other,
							separates[2].At(Q),
							unitParts[0],
							ring_ideal.IdealMul.At(integers, Q, c, e),
							comm_ring.MulComm.Read(complex_field.CommRing).At(e, c)))
					inQ := b.Have(
						"so x − 1 = (t − 1)·(e·c) lies in Q",
						"x - complex_of_real(&1) ∈ Q",
						By(
							Normalized,
							ring,
							idealQ,
							multipleOfE,
							oneIntegral,
							integral,
							nearOne,
							comm_ring.SubIn.At(integers, t, one),
							ring_ideal.IdealMul.At(integers, Q, tMinusOne, b.TermAs[Complex]("e * c"))))
					b.Show(
						"x is 1 modulo the prime Q, so not in it",
						By(host, primeQ, inQ, At(outsideByOne, K, Q, x)))
				}))
			a.Take(x)
			a.Show(
				"x is an integral uniformizer at P outside every other prime above p",
				By(xIntegral, xNonzero, order, others))
		})
	}),
})}

// RelativeDegreeSum — the fundamental identity: above a nonzero prime P of F
// there are finitely many primes Q of E, and Σ e(Q/P)·f(Q/P) = [E : F]. Take an
// integer x of F of order 1 at P outside the other primes above the rational
// prime p below P. The multiplicity of p in the norm of x𝒪_E is [E : F] times
// its multiplicity in the norm of x𝒪_F; the first is Σ f(Q)·ord_Q(x) over the
// primes Q of E above p, of which only those above P count, each with
// f(Q)·ord_Q(x) = f(P)·e(Q/P)·f(Q/P), and the second is f(P).
var RelativeDegreeSum = relativeDegreeSumThm{family.Add(registry.ProofEntry{
	Name: "RelativeDegreeSum",
	Key:  "prop_89605c88678c397",
	Build: family.Sections(Statement{
		Binders: "∀F E:field_ops(complex). ∀P:set(complex).",
		Hypotheses: []string{
			"nf_extension(F, E)",
			"nf_prime(F, P)",
		},
		Conclusion: "finite(nf_fibre(F, E, P)) ∧ " +
			"Σ_{Q∈nf_fibre(F, E, P)} nf_rel_e(F, E, P, Q) * nf_rel_f(F, E, P, Q) = " +
			"extension_degree(E, F.carrier, E.carrier)",
	}, func(ctx *Script, headline string) *GoalStackNode {
		finiteFibre := ctx.Lemma(Statement{
			Binders: "∀F E:field_ops(complex). ∀P:set(complex).",
			Hypotheses: []string{
				"nf_extension(F, E)",
				"nf_prime(F, P)",
			},
			Conclusion: "finite(nf_fibre(F, E, P)) ∧ nf_fibre(F, E, P) ⊆ nf_above(E, nf_below(F, P))",
		}, func(a *Argument, F, E *Expr[FieldOps[Complex]], P *Expr[Set[Complex]], extension, prime Fact) {
			p := a.TermAs[Nat]("nf_below(F, P)")
			hosts := a.Have(
				"F and E are hosts",
				"nf_host(F) ∧ nf_host(E)",
				By(extension, NfExtensionDef.At(F, E)))
			place := a.Have(
				"P lies above the rational prime p below it",
				"nat_prime(nf_below(F, P)) ∧ P ∈ nf_above(F, nf_below(F, P))",
				By(hosts, prime, FinitePlaceData.At(F, P)))
			pInP := a.Have(
				"p lies in P",
				"complex_of_real(&nf_below(F, P)) ∈ P",
				BySets(place, NfAboveDef.At(F, p)))
			inside := a.Have(
				"a prime of E containing P holds p",
				"nf_fibre(F, E, P) ⊆ nf_above(E, nf_below(F, P))",
				BySets(pInP, NfFibreDef.At(F, E, P), NfAboveDef.At(E, p)))
			finiteAbove := a.Have(
				"only finitely many primes of E lie above p",
				"finite(nf_above(E, nf_below(F, P)))",
				By(hosts, place, PrimeDegreeSum.At(E, p)))
			a.Show(
				"so finitely many lie above P",
				By(
					inside,
					finiteAbove,
					finite_set.FiniteSubset.At(
						a.TermAs[Set[Set[Complex]]]("nf_fibre(F, E, P)"),
						a.TermAs[Set[Set[Complex]]]("nf_above(E, nf_below(F, P))"))))
		})
		positiveNorm := ctx.Lemma(Statement{
			Binders: "∀K:field_ops(complex). ∀x:complex.",
			Hypotheses: []string{
				"nf_host(K)",
				"x ∈ nf_integers(K).carrier",
				"x ≠ K.zero",
			},
			Conclusion: "0 < number_ideal_norm(field_ring(K), image(K.mul(x), nf_integers(K).carrier))",
		}, func(a *Argument, K *Expr[FieldOps[Complex]], x *Expr[Complex], host, integral, nonzero Fact) {
			numberField := a.Have(
				"K is a number field whose integers form a commutative ring",
				"number_field(K) ∧ field_on(K) ∧ comm_ring_on(nf_integers(K))",
				By(host, IntegersSubring.At(K), IntegersCommRing.At(K)))
			principal := a.Have(
				"x𝒪_K is an ideal containing x",
				"ring_ideal(nf_integers(K), image(K.mul(x), nf_integers(K).carrier)) ∧ "+
					"x ∈ image(K.mul(x), nf_integers(K).carrier)",
				By(host, integral, IntegralPrincipalIdeal.At(K, x)))
			nonzeroIdeal := a.Have(
				"so a nonzero ideal",
				"image(K.mul(x), nf_integers(K).carrier) ≠ {K.zero}",
				BySets(nonzero, principal))
			a.Show(
				"a nonzero ideal has positive norm",
				By(
					nonzeroIdeal,
					principal,
					numberField,
					ideal_norm.IdealNormPositive.At(
						K, a.TermAs[Set[Complex]]("image(K.mul(x), nf_integers(K).carrier)")),
					NfIntegersDef.At(K)))
		})
		compareSums := ctx.Lemma(Statement{
			Binders: "∀F E:field_ops(complex). ∀P:set(complex). ∀x:complex.",
			Hypotheses: []string{
				"nf_extension(F, E)",
				"nf_prime(F, P)",
				"x ∈ nf_integers(F).carrier",
				"x ≠ F.zero",
				"nf_order(F, P, x) = 1",
				"∀Q:set(complex). Q ∈ nf_above(F, nf_below(F, P)) ∧ Q ≠ P ⇒ x ∉ Q",
				"Σ_{Q∈nf_above(E, nf_below(F, P))} nf_f(E, Q) * num_of_int(nf_order(E, Q, x)) = " +
					"extension_degree(E, F.carrier, E.carrier) * " +
					"Σ_{Q∈nf_above(F, nf_below(F, P))} nf_f(F, Q) * " +
					"num_of_int(nf_order(F, Q, x))",
			},
			Conclusion: "Σ_{Q∈nf_fibre(F, E, P)} nf_rel_e(F, E, P, Q) * nf_rel_f(F, E, P, Q) = " +
				"extension_degree(E, F.carrier, E.carrier)",
		}, func(
			a *Argument,
			F, E *Expr[FieldOps[Complex]],
			P *Expr[Set[Complex]],
			x *Expr[Complex],
			extension, prime, integral, nonzero, orderOne, isolated, multiplicities Fact,
		) {
			p := a.TermAs[Nat]("nf_below(F, P)")
			fibre := a.TermAs[Set[Set[Complex]]]("nf_fibre(F, E, P)")
			aboveF := a.TermAs[Set[Set[Complex]]]("nf_above(F, nf_below(F, P))")
			aboveE := a.TermAs[Set[Set[Complex]]]("nf_above(E, nf_below(F, P))")
			termF := a.TermAs[Fun[Set[Complex], Nat]](
				"λQ:set(complex). nf_f(F, Q) * num_of_int(nf_order(F, Q, x))")
			termE := a.TermAs[Fun[Set[Complex], Nat]](
				"λQ:set(complex). nf_f(E, Q) * num_of_int(nf_order(E, Q, x))")
			degrees := a.TermAs[Fun[Set[Complex], Nat]](
				"λQ:set(complex). nf_rel_e(F, E, P, Q) * nf_rel_f(F, E, P, Q)")
			fP := a.TermAs[Nat]("nf_f(F, P)")
			subfield := a.Have(
				"F and E are hosts, F inside E with its integers inside those of E",
				"nf_host(F) ∧ nf_host(E) ∧ F.carrier ⊆ E.carrier ∧ nf_integers(F).carrier ⊆ nf_integers(E).carrier",
				By(extension, ExtensionSubfield.At(F, E)))
			zeros := a.Have(
				"F and E have ℂ's zero",
				"F.zero = complex_of_real(&0) ∧ E.zero = complex_of_real(&0)",
				By(subfield, HostComplexOperations.At(F), HostComplexOperations.At(E)))
			xData := a.Have(
				"x is a nonzero element of F and a nonzero integer of E",
				"x ∈ F.carrier ∧ x ∈ nf_integers(E).carrier ∧ x ≠ complex_of_real(&0) ∧ x ≠ E.zero",
				BySets(integral, nonzero, subfield, zeros, FieldRingProjections.At(F)))
			place := a.Have(
				"P lies above p, with positive residue degree",
				"nat_prime(nf_below(F, P)) ∧ P ∈ nf_above(F, nf_below(F, P)) ∧ 0 < nf_f(F, P)",
				By(subfield, prime, FinitePlaceData.At(F, P)))
			fibreData := a.Have(
				"finitely many primes of E lie above P, all above p",
				"finite(nf_fibre(F, E, P)) ∧ nf_fibre(F, E, P) ⊆ nf_above(E, nf_below(F, P))",
				By(extension, prime, At(finiteFibre, F, E, P)))
			otherBase := a.Have(
				"x has order 0 at the other primes of F above p",
				Statement{
					Binders: "∀Q:set(complex).",
					Hypotheses: []string{
						"Q ∈ nf_above(F, nf_below(F, P))",
						"Q ∉ {P}",
					},
					Conclusion: "nf_f(F, Q) * num_of_int(nf_order(F, Q, x)) = 0",
				},
				Derive(func(b *Argument) {
					Q := b.FixAs[Set[Complex]]("Q")
					other := b.Assume()
					avoided := b.Have(
						"x is not in Q",
						"x ∉ Q",
						BySets(isolated, other))
					primeQ := b.Have(
						"Q is a nonzero prime",
						"nf_prime(F, Q)",
						BySets(other, NfAboveDef.At(F, p)))
					orderZero := b.Have(
						"an integer outside Q has order 0 at Q",
						"nf_order(F, Q, x) = 0",
						By(subfield, primeQ, integral, nonzero, avoided, IntegralOrder.At(F, Q, x)))
					b.Show(
						"so contributes 0",
						By(
							Normalized,
							orderZero,
							int_embed.OfNumRetract.At(b.TermAs[Nat]("0")),
							nat_arith.MulZero.At(b.TermAs[Nat]("nf_f(F, Q)"))))
				}))
			onlyP := a.Have(
				"so only P counts among the primes of F above p",
				"Σ_{Q∈nf_above(F, nf_below(F, P))} nf_f(F, Q) * num_of_int(nf_order(F, Q, x)) = "+
					"Σ_{Q∈{P}} nf_f(F, Q) * num_of_int(nf_order(F, Q, x))",
				Derive(func(b *Argument) {
					single := b.Have(
						"P is one of them",
						"{P} ⊆ nf_above(F, nf_below(F, P))",
						BySets(place))
					b.Show(
						"the sum over the larger set adds only zeros",
						By(single, otherBase, nat_sum.Superset.At(b.TermAs[Set[Set[Complex]]]("{P}"), aboveF, termF)))
				}))
			singleton := a.Have(
				"the sum over {P} is its one term",
				"Σ_{Q∈{P}} nf_f(F, Q) * num_of_int(nf_order(F, Q, x)) = nf_f(F, P) * num_of_int(nf_order(F, P, x))",
				By(Normalized, nat_sum.Clauses, finite_set.FiniteRules, set_basic.NotInEmpty, nat_arith.AddZero))
			baseSum := a.Have(
				"so the sum over F is f(P), x having order 1 at P",
				"Σ_{Q∈nf_above(F, nf_below(F, P))} nf_f(F, Q) * num_of_int(nf_order(F, Q, x)) = nf_f(F, P)",
				By(
					Normalized,
					onlyP,
					singleton,
					orderOne,
					int_embed.OfNumRetract.At(a.TermAs[Nat]("1")),
					nat_arith.MulOne.At(fP)))
			outsideFibre := a.Have(
				"x has order 0 at the primes of E above p that do not lie over P",
				Statement{
					Binders: "∀Q:set(complex).",
					Hypotheses: []string{
						"Q ∈ nf_above(E, nf_below(F, P))",
						"Q ∉ nf_fibre(F, E, P)",
					},
					Conclusion: "nf_f(E, Q) * num_of_int(nf_order(E, Q, x)) = 0",
				},
				Derive(func(b *Argument) {
					Q := b.FixAs[Set[Complex]]("Q")
					outside := b.Assume()
					contraction := b.Have(
						"Q contracts to a prime of F above p other than P",
						"nf_integers(F).carrier ∩ Q ∈ nf_above(F, nf_below(F, P)) ∧ nf_integers(F).carrier ∩ Q ≠ P",
						By(Normalized, extension, prime, outside, PrimeContraction.At(F, E, P, Q)))
					avoided := b.Have(
						"which does not hold x, an integer of F, so Q does not",
						"x ∉ Q",
						BySets(integral, isolated, contraction))
					primeQ := b.Have(
						"Q is a nonzero prime",
						"nf_prime(E, Q)",
						BySets(outside, NfAboveDef.At(E, p)))
					orderZero := b.Have(
						"an integer outside Q has order 0 at Q",
						"nf_order(E, Q, x) = 0",
						By(subfield, primeQ, xData, avoided, IntegralOrder.At(E, Q, x)))
					b.Show(
						"so contributes 0",
						By(
							Normalized,
							orderZero,
							int_embed.OfNumRetract.At(b.TermAs[Nat]("0")),
							nat_arith.MulZero.At(b.TermAs[Nat]("nf_f(E, Q)"))))
				}))
			onlyFibre := a.Have(
				"so only the primes above P count among those of E above p",
				"Σ_{Q∈nf_above(E, nf_below(F, P))} nf_f(E, Q) * num_of_int(nf_order(E, Q, x)) = "+
					"Σ_{Q∈nf_fibre(F, E, P)} nf_f(E, Q) * num_of_int(nf_order(E, Q, x))",
				By(fibreData, outsideFibre, nat_sum.Superset.At(fibre, aboveE, termE)))
			termwise := a.Have(
				"above P, ord_Q(x) = e(Q/P) and f(Q) = f(P)·f(Q/P)",
				Statement{
					Binders: "∀Q:set(complex).",
					Hypotheses: []string{
						"Q ∈ nf_fibre(F, E, P)",
					},
					Conclusion: "nf_f(E, Q) * num_of_int(nf_order(E, Q, x)) = " +
						"nf_f(F, P) * (nf_rel_e(F, E, P, Q) * nf_rel_f(F, E, P, Q))",
				},
				Derive(func(b *Argument) {
					Q := b.FixAs[Set[Complex]]("Q")
					above := b.Assume()
					relE := b.TermAs[Nat]("nf_rel_e(F, E, P, Q)")
					relF := b.TermAs[Nat]("nf_rel_f(F, E, P, Q)")
					order := b.Have(
						"the order of x at Q is e(Q/P) times its order 1 at P",
						"nf_order(E, Q, x) = nf_rel_e(F, E, P, Q)",
						By(
							extension,
							prime,
							above,
							orderOne,
							xData,
							OrderRestriction.At(F, E, P, Q, x),
							int_ring.MulRightIdentity))
					residue := b.Have(
						"f(Q) = f(P)·f(Q/P)",
						"nf_f(E, Q) = nf_f(F, P) * nf_rel_f(F, E, P, Q)",
						By(extension, prime, above, ResidueExtension.At(F, E, P, Q)))
					b.Show(
						"regroup the product",
						By(
							order,
							residue,
							int_embed.OfNumRetract.At(relE),
							nat_arith.MulAssoc.At(fP, relF, relE),
							nat_arith.MulSym.At(relF, relE)))
				}))
			fibreSum := a.Have(
				"so the sum over E is f(P) times Σ e(Q/P)·f(Q/P)",
				"Σ_{Q∈nf_above(E, nf_below(F, P))} nf_f(E, Q) * num_of_int(nf_order(E, Q, x)) = "+
					"nf_f(F, P) * Σ_{Q∈nf_fibre(F, E, P)} nf_rel_e(F, E, P, Q) * nf_rel_f(F, E, P, Q)",
				By(
					onlyFibre,
					termwise,
					fibreData,
					nat_sum.Congruence.At(
						fibre,
						termE,
						a.TermAs[Fun[Set[Complex], Nat]](
							"λQ:set(complex). nf_f(F, P) * (nf_rel_e(F, E, P, Q) * nf_rel_f(F, E, P, Q))")),
					nat_sum.ScalarLeft.At(fP, degrees, fibre)))
			a.Show(
				"comparing the two sums, cancel f(P) > 0",
				ByArith(place, multiplicities, baseSum, fibreSum))
		})
		return ctx.Theorem(headline, func(
			a *Argument,
			F, E *Expr[FieldOps[Complex]],
			P *Expr[Set[Complex]],
			extension, prime Fact,
		) {
			p := a.TermAs[Nat]("nf_below(F, P)")
			degree := a.TermAs[Nat]("extension_degree(E, F.carrier, E.carrier)")
			subfield := a.Have(
				"F and E are hosts, the integers of F inside those of E",
				"nf_host(F) ∧ nf_host(E) ∧ nf_integers(F).carrier ⊆ nf_integers(E).carrier",
				By(extension, ExtensionSubfield.At(F, E)))
			place := a.Have(
				"P lies above the rational prime p below it",
				"nat_prime(nf_below(F, P))",
				By(subfield, prime, FinitePlaceData.At(F, P)))
			fibreData := a.Have(
				"finitely many primes of E lie above P",
				"finite(nf_fibre(F, E, P))",
				By(extension, prime, At(finiteFibre, F, E, P)))
			x, isolating := a.ObtainAs[Complex](
				"take an integer x of F of order 1 at P outside the other primes above p",
				"∃x:complex. "+
					"    x ∈ nf_integers(F).carrier ∧ "+
					"    x ≠ F.zero ∧ "+
					"    nf_order(F, P, x) = 1 ∧ "+
					"    (∀Q:set(complex). Q ∈ nf_above(F, nf_below(F, P)) ∧ Q ≠ P ⇒ x ∉ Q)",
				By(subfield, prime, IsolatedUniformizer.At(F, P)),
				Named("x"))
			xParts := a.Conjuncts(
				isolating,
				"x is an integer of F",
				"x is not zero",
				"x has order 1 at P",
				"x lies in no other prime above p")
			upper := a.Have(
				"x is a nonzero integer of E as well",
				"x ≠ complex_of_real(&0) ∧ x ≠ E.zero ∧ x ∈ nf_integers(E).carrier",
				BySets(isolating, subfield, HostComplexOperations.At(F), HostComplexOperations.At(E)))
			baseMultiplicity := a.Have(
				"the multiplicity of p in the norm of x𝒪_F is Σ f(Q)·ord_Q(x) over the primes of F above p",
				"nat_multiplicity(nf_below(F, P), "+
					"    number_ideal_norm(field_ring(F), image(F.mul(x), nf_integers(F).carrier))) = "+
					"Σ_{Q∈nf_above(F, nf_below(F, P))} nf_f(F, Q) * num_of_int(nf_order(F, Q, x))",
				By(subfield, place, xParts[0], xParts[1], PrincipalNormMultiplicity.At(F, p, x)))
			upperMultiplicity := a.Have(
				"and in the norm of x𝒪_E the sum over the primes of E above p",
				"nat_multiplicity(nf_below(F, P), "+
					"    number_ideal_norm(field_ring(E), image(E.mul(x), nf_integers(E).carrier))) = "+
					"Σ_{Q∈nf_above(E, nf_below(F, P))} nf_f(E, Q) * num_of_int(nf_order(E, Q, x))",
				By(subfield, place, upper, PrincipalNormMultiplicity.At(E, p, x)))
			positive := a.Have(
				"the norm of x𝒪_F is positive",
				"0 < number_ideal_norm(field_ring(F), image(F.mul(x), nf_integers(F).carrier))",
				By(subfield, xParts[0], xParts[1], At(positiveNorm, F, x)))
			nonzeroNorm := a.Have(
				"so not zero",
				"number_ideal_norm(field_ring(F), image(F.mul(x), nf_integers(F).carrier)) ≠ 0",
				ByArith(positive))
			tower := a.Have(
				"the norm of x𝒪_E is that of x𝒪_F raised to [E : F]",
				"number_ideal_norm(field_ring(E), image(E.mul(x), nf_integers(E).carrier)) = "+
					"number_ideal_norm(field_ring(F), image(F.mul(x), nf_integers(F).carrier)) ^ "+
					"extension_degree(E, F.carrier, E.carrier)",
				By(extension, xParts[0], upper, PrincipalNormTower.At(F, E, x)))
			scaled := a.Have(
				"so the multiplicity of p in it is [E : F] times that in the norm of x𝒪_F",
				"nat_multiplicity(nf_below(F, P), "+
					"    number_ideal_norm(field_ring(E), image(E.mul(x), nf_integers(E).carrier))) = "+
					"extension_degree(E, F.carrier, E.carrier) * "+
					"nat_multiplicity(nf_below(F, P), "+
					"    number_ideal_norm(field_ring(F), image(F.mul(x), nf_integers(F).carrier)))",
				By(
					place,
					nonzeroNorm,
					tower,
					At(MultiplicityPow,
						p,
						a.TermAs[Nat]("number_ideal_norm(field_ring(F), image(F.mul(x), nf_integers(F).carrier))"),
						degree)))
			degreeSum := a.Have(
				"comparing the two sums gives Σ e(Q/P)·f(Q/P) = [E : F]",
				"Σ_{Q∈nf_fibre(F, E, P)} nf_rel_e(F, E, P, Q) * nf_rel_f(F, E, P, Q) = "+
					"extension_degree(E, F.carrier, E.carrier)",
				By(
					extension,
					prime,
					isolating,
					baseMultiplicity,
					upperMultiplicity,
					scaled,
					At(compareSums, F, E, P, x)))
			a.Show(
				"the fibre is finite and its degrees add up to [E : F]",
				By(fibreData, degreeSum))
		})
	}),
})}
