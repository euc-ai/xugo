// localized_integers.go — the integers of a host localized at a nonzero prime P: a
// discrete valuation ring inside the host, its members the elements of nonnegative
// order at P; over it, the integers of an extension E localized at P, free of rank
// [E:F] and approximated by the integers of E at the primes of E above P.

package number_field_places

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field_extension"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/integral_closure"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/ring_of_integers"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/valuation_order"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/int_lattice"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/linear_independence"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/principal_ideal_domain"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/submodule"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/fractional_ideal"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ideal_factorization"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/integral_domain"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/integral_element"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/local_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_ideal"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/subring_localization"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_field"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_embed"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/registry"
)

// LocalizationDomain — the integers of a host localized at a nonzero prime form an
// integral domain inside the host, the same ring whether read in ℂ or in the host,
// with the host's zero, one, addition and multiplication.
var LocalizationDomain = localizationDomainThm{family.Add(registry.ProofEntry{
	Name: "LocalizationDomain",
	Key:  "prop_c19622cf85812ba2",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(complex). ∀P:set(complex).",
		Hypotheses: []string{
			"nf_host(K)",
			"nf_prime(K, P)",
		},
		Conclusion: "«O» = restrict_ring(field_ring(K), nf_localized(K, K, P)) ∧ " +
			"nf_localized(K, K, P) ⊆ K.carrier ∧ " +
			"integral_domain_on(«O») ∧ " +
			"comm_ring_on(«O») ∧ " +
			"«O».carrier = nf_localized(K, K, P) ∧ " +
			"«O».zero = K.zero ∧ " +
			"«O».one = K.one ∧ " +
			"«O».add = K.add ∧ " +
			"«O».mul = K.mul",
		Abbrev: Abbrev{
			{Name: "O", Text: "restrict_ring(complex_ring, nf_localized(K, K, P))"},
		},
	}, func(a *Argument, K *Expr[FieldOps[Complex]], P *Expr[Set[Complex]], host, prime Fact) {
		local := a.TermAs[Set[Complex]]("nf_localized(K, K, P)")
		hostField := a.Have(
			"K is a number field, so a field",
			"number_field(K) ∧ field_on(K)",
			By(host, IntegersSubring.At(K)))
		restriction := a.Have(
			"the field ring of K is ℂ's ring restricted to K",
			"field_ring(K) = restrict_ring(complex_ring, K.carrier) ∧ field_ring(K).carrier = K.carrier",
			By(host, HostRestriction.At(K), HostRingOperations.At(K)))
		subring := a.Have(
			"the localization is a subring of K",
			"subring(field_ring(K), nf_localized(K, K, P))",
			By(host, prime, LocalizationSubring.At(K, P)))
		sameRing := a.Have(
			"so restricting ℂ's ring or K's ring to it gives one ring",
			"«O» = restrict_ring(field_ring(K), nf_localized(K, K, P))",
			By(
				Normalized,
				restriction,
				module_record.RestrictRingTwice.At(
					a.TermAs[RingOps[Complex]]("complex_ring"),
					a.TermAs[Set[Complex]]("K.carrier"),
					local)))
		domain := a.Have(
			"a subring of a field is an integral domain",
			"integral_domain_on(«O»)",
			By(Normalized, hostField, subring, sameRing, field.SubringOfFieldDomain.At(K, local)))
		projections := a.Have(
			"the ring restricted to the localization keeps its carrier and K's operations",
			"restrict_ring(field_ring(K), nf_localized(K, K, P)).carrier = nf_localized(K, K, P) ∧ "+
				"restrict_ring(field_ring(K), nf_localized(K, K, P)).zero = K.zero ∧ "+
				"restrict_ring(field_ring(K), nf_localized(K, K, P)).one = K.one ∧ "+
				"restrict_ring(field_ring(K), nf_localized(K, K, P)).add = K.add ∧ "+
				"restrict_ring(field_ring(K), nf_localized(K, K, P)).mul = K.mul",
			Simp(
				Fwd(module_record.RestrictRingDef),
				Fwd(field.FieldRingDef.Inst[Complex]()),
				Fwd(module_record.RingCarrierDef.Inst[Complex]()),
				Fwd(module_record.RingZeroDef.Inst[Complex]()),
				Fwd(module_record.RingOneDef),
				Fwd(module_record.RingAddDef),
				Fwd(module_record.RingMulDef)),
			Arith(),
			TrivialNormalized())
		a.Show(
			"so the localization is an integral domain inside K computing as K does",
			By(
				Normalized,
				sameRing,
				domain,
				projections,
				restriction,
				comm_ring.SubringSubset.At(a.TermAs[RingOps[Complex]]("field_ring(K)"), local),
				subring,
				integral_domain.Ring.At(a.TermAs[RingOps[Complex]]("«O»"))))
	}),
})}

// LocalizationUnits — an element of the localization at a nonzero prime is a unit
// of it exactly when it is nonzero of order zero: a nonzero x is a unit when x⁻¹
// lies in the localization, that is when ord(x⁻¹) = -ord(x) is nonnegative too.
var LocalizationUnits = localizationUnitsThm{family.Add(registry.ProofEntry{
	Name: "LocalizationUnits",
	Key:  "prop_9d69836b8ead3392",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(complex). ∀P:set(complex). ∀x:complex.",
		Hypotheses: []string{
			"nf_host(K)",
			"nf_prime(K, P)",
			"x ∈ nf_localized(K, K, P)",
		},
		Conclusion: "ring_unit(«O», x) ⇔ x ≠ K.zero ∧ nf_order(K, P, x) = 0",
		Abbrev: Abbrev{
			{Name: "O", Text: "restrict_ring(complex_ring, nf_localized(K, K, P))"},
		},
	}, func(
		a *Argument,
		K *Expr[FieldOps[Complex]],
		P *Expr[Set[Complex]],
		x *Expr[Complex],
		host, prime, local Fact,
	) {
		ring := a.TermAs[RingOps[Complex]]("«O»")
		domain := a.Have(
			"the localization is an integral domain inside K computing as K does",
			"«O» = restrict_ring(field_ring(K), nf_localized(K, K, P)) ∧ "+
				"nf_localized(K, K, P) ⊆ K.carrier ∧ "+
				"integral_domain_on(«O») ∧ "+
				"comm_ring_on(«O») ∧ "+
				"«O».carrier = nf_localized(K, K, P) ∧ "+
				"«O».zero = K.zero ∧ "+
				"«O».one = K.one ∧ "+
				"«O».add = K.add ∧ "+
				"«O».mul = K.mul",
			By(host, prime, LocalizationDomain.At(K, P)))
		hostField := a.Have(
			"K is a number field, so a field",
			"number_field(K) ∧ field_on(K)",
			By(host, IntegersSubring.At(K)))
		inK := a.Have(
			"x lies in K",
			"x ∈ K.carrier",
			BySets(local, domain))
		a.Cases(a.TermAs[Bool]("x = K.zero"))
		a.When(
			"zero is no unit: 0 · y = 0 differs from 1 in a domain",
			func(b *Argument, zero Fact) {
				oneNotZero := b.Have(
					"1 ≠ 0 in the localization",
					"«O».one ≠ «O».zero",
					By(domain, integral_domain.OneNotZero.At(ring)))
				b.Show(
					"so 0 is not a unit, nor nonzero",
					By(
						zero,
						oneNotZero,
						domain,
						ring_ideal.RingUnitDef.At(ring, x),
						At(comm_ring.MulLeftZeroOn.Inst[Complex](), ring)))
			})
		a.Otherwise(
			"a nonzero x is a unit exactly when x⁻¹, of order -ord(x), lies in the localization",
			func(b *Argument, nonzero Fact) {
				inverse := b.Have(
					"x⁻¹ is a nonzero element of K",
					"K.inv(x) ∈ K.carrier ∧ K.inv(x) ≠ K.zero",
					By(inK, nonzero, hostField, field.InvIn.At(K, x), field.InvEqZeroOn.At(K, x)))
				valuation := b.Have(
					"the order at P is a valuation of K",
					"valuation_order(field_ring(K), nf_order(K, P))",
					By(host, FinitePlaceValuation.At(K, P)))
				inverseOrder := b.Have(
					"ord(x⁻¹) = -ord(x)",
					"nf_order(K, P, K.inv(x)) = -nf_order(K, P, x)",
					By(
						hostField,
						valuation,
						inK,
						nonzero,
						valuation_order.InverseOrder.At(K, b.TermAs[Fun[Complex, Int]]("nf_order(K, P)"))))
				order := b.Have(
					"x lies in the localization, so ord(x) ≥ 0",
					"0 ≤ nf_order(K, P, x)",
					By(host, prime, local, inK, nonzero, LocalizationByOrder.At(K, P, x)))
				inverseLocal := b.Have(
					"x⁻¹ lies in the localization exactly when ord(x⁻¹) ≥ 0",
					"K.inv(x) ∈ nf_localized(K, K, P) ⇔ 0 ≤ nf_order(K, P, K.inv(x))",
					By(host, prime, inverse, LocalizationByOrder.At(K, P, b.TermAs[Complex]("K.inv(x)"))))
				unit := b.Have(
					"x is a unit exactly when x⁻¹ lies in the localization",
					"ring_unit(«O», x) ⇔ K.inv(x) ∈ nf_localized(K, K, P)",
					By(
						local,
						hostField,
						nonzero,
						domain,
						field.SubringUnitIffInverse.At(K, b.TermAs[Set[Complex]]("nf_localized(K, K, P)"), x)))
				b.Show(
					"so x is a unit exactly when ord(x) = 0",
					ByArith(nonzero, order, unit, inverseLocal, inverseOrder))
			})
	}),
})}

// LocalizationLocalRing — the localization of the integers of a host at a nonzero
// prime is a local ring: its nonunits are zero and the elements of positive order,
// and the order of a nonzero sum is at least the smaller order of its summands.
var LocalizationLocalRing = localizationLocalRingThm{family.Add(registry.ProofEntry{
	Name: "LocalizationLocalRing",
	Key:  "prop_757b524a04f8a366",
	Build: family.Sections(Statement{
		Binders: "∀K:field_ops(complex). ∀P:set(complex).",
		Hypotheses: []string{
			"nf_host(K)",
			"nf_prime(K, P)",
		},
		Conclusion: "local_ring_on(«O»)",
		Abbrev: Abbrev{
			{Name: "O", Text: "restrict_ring(complex_ring, nf_localized(K, K, P))"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		nonunitSum := ctx.Lemma(Statement{
			Binders: "∀K:field_ops(complex). ∀P:set(complex). ∀x y:complex.",
			Hypotheses: []string{
				"nf_host(K)",
				"nf_prime(K, P)",
				"x ∈ nf_localized(K, K, P)",
				"y ∈ nf_localized(K, K, P)",
				"¬ring_unit(«O», x)",
				"¬ring_unit(«O», y)",
			},
			Conclusion: "¬ring_unit(«O», K.add(x, y))",
		}, func(
			a *Argument,
			K *Expr[FieldOps[Complex]],
			P *Expr[Set[Complex]],
			x, y *Expr[Complex],
			host, prime, xLocal, yLocal, xNonunit, yNonunit Fact,
		) {
			operations := a.Have(
				"K and its field ring add as ℂ does, with zero 0",
				"K.add = complex_add ∧ K.zero = &0 ∧ field_ring(K).add = complex_add",
				By(host, HostComplexOperations.At(K), HostRingOperations.At(K)))
			a.Cases(a.TermAs[Bool]("x = K.zero"))
			a.When(
				"for x = 0 the sum is the nonunit y",
				func(b *Argument, xZero Fact) {
					sum := b.Have(
						"x + y = y",
						"K.add(x, y) = y",
						ByArith(operations, xZero))
					b.Show(
						"so the sum is no unit",
						By(Normalized, yNonunit, sum))
				})
			a.Otherwise(
				"a nonzero x is compared with y",
				func(b *Argument, xNonzero Fact) {
					b.Cases(b.TermAs[Bool]("y = K.zero"))
					b.When(
						"for y = 0 the sum is the nonunit x",
						func(c *Argument, yZero Fact) {
							sum := c.Have(
								"x + y = x",
								"K.add(x, y) = x",
								ByArith(operations, yZero))
							c.Show(
								"so the sum is no unit",
								By(Normalized, xNonunit, sum))
						})
					b.Otherwise(
						"two nonzero nonunits have positive order, and so has a nonzero sum of them",
						func(c *Argument, yNonzero Fact) {
							local := c.Have(
								"the localization is a subring of K inside K",
								"subring(field_ring(K), nf_localized(K, K, P)) ∧ nf_localized(K, K, P) ⊆ K.carrier",
								By(host, prime, LocalizationSubring.At(K, P), LocalizationDomain.At(K, P)))
							inK := c.Have(
								"x and y lie in K",
								"x ∈ K.carrier ∧ y ∈ K.carrier",
								BySets(xLocal, yLocal, local))
							xOrder := c.Have(
								"x lies in the localization, so ord(x) ≥ 0",
								"0 ≤ nf_order(K, P, x)",
								By(host, prime, inK, xLocal, xNonzero, LocalizationByOrder.At(K, P, x)))
							xPositive := c.Have(
								"a nonzero nonunit x has positive order",
								"0 < nf_order(K, P, x)",
								ByArith(host, prime, xLocal, xNonunit, xNonzero, xOrder, LocalizationUnits.At(K, P, x)))
							yOrder := c.Have(
								"so does y, so ord(y) ≥ 0",
								"0 ≤ nf_order(K, P, y)",
								By(host, prime, inK, yLocal, yNonzero, LocalizationByOrder.At(K, P, y)))
							yPositive := c.Have(
								"and so has y",
								"0 < nf_order(K, P, y)",
								ByArith(host, prime, yLocal, yNonunit, yNonzero, yOrder, LocalizationUnits.At(K, P, y)))
							sumLocal := c.Have(
								"x + y lies in the localization",
								"K.add(x, y) ∈ nf_localized(K, K, P)",
								By(
									operations,
									local,
									xLocal,
									yLocal,
									comm_ring.SubringAdd.At(
										c.TermAs[RingOps[Complex]]("field_ring(K)"),
										c.TermAs[Set[Complex]]("nf_localized(K, K, P)"),
										x,
										y)))
							unit := c.SupposeNot()
							unitOrder := c.Have(
								"a unit x + y would be nonzero of order zero",
								"K.add(x, y) ≠ K.zero ∧ nf_order(K, P, K.add(x, y)) = 0",
								By(host, prime, sumLocal, unit, LocalizationUnits.At(K, P, c.TermAs[Complex]("K.add(x, y)"))))
							bound := c.Have(
								"but the order of the nonzero sum is at least the smaller order",
								"COND(nf_order(K, P, x) ≤ nf_order(K, P, y), nf_order(K, P, x), nf_order(K, P, y)) ≤ "+
									"nf_order(K, P, K.add(x, y))",
								By(host, operations, inK, xNonzero, yNonzero, unitOrder, OrderSumLowerBound.At(K, P, x, y)))
							c.Show(
								"which is positive",
								ByArith(unitOrder, bound, xPositive, yPositive))
						})
				})
		})
		return ctx.Theorem(headline, func(
			a *Argument,
			K *Expr[FieldOps[Complex]],
			P *Expr[Set[Complex]],
			host, prime Fact,
		) {
			ring := a.TermAs[RingOps[Complex]]("«O»")
			domain := a.Have(
				"the localization is an integral domain inside K computing as K does",
				"«O» = restrict_ring(field_ring(K), nf_localized(K, K, P)) ∧ "+
					"nf_localized(K, K, P) ⊆ K.carrier ∧ "+
					"integral_domain_on(«O») ∧ "+
					"comm_ring_on(«O») ∧ "+
					"«O».carrier = nf_localized(K, K, P) ∧ "+
					"«O».zero = K.zero ∧ "+
					"«O».one = K.one ∧ "+
					"«O».add = K.add ∧ "+
					"«O».mul = K.mul",
				By(host, prime, LocalizationDomain.At(K, P)))
			oneNotZero := a.Have(
				"1 ≠ 0 in the domain",
				"«O».one ≠ «O».zero",
				By(domain, integral_domain.OneNotZero.At(ring)))
			a.Show(
				"a commutative ring with 1 ≠ 0 whose nonunits are closed under addition is local",
				By(domain, oneNotZero, host, prime, At(nonunitSum, K, P), local_ring.LocalRingOn.At(ring)))
		})
	}),
})}

// LocalizationPrincipalIdealDomain — the localization of the integers of a host at a
// nonzero prime is a principal ideal domain: a nonzero ideal is generated by any of
// its nonzero elements of least order, every element of the ideal being that
// element times a quotient of nonnegative order.
var LocalizationPrincipalIdealDomain = localizationPrincipalIdealDomainThm{family.Add(registry.ProofEntry{
	Name: "LocalizationPrincipalIdealDomain",
	Key:  "prop_7f522159e8bd6ffc",
	Build: family.Sections(Statement{
		Binders: "∀K:field_ops(complex). ∀P:set(complex).",
		Hypotheses: []string{
			"nf_host(K)",
			"nf_prime(K, P)",
		},
		Conclusion: "principal_ideal_domain(«O»)",
		Abbrev: Abbrev{
			{Name: "O", Text: "restrict_ring(complex_ring, nf_localized(K, K, P))"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		// The least value of v on the points of S other than z: the natural numbers
		// the nonnegative values of v name have a least element.
		leastValue := ctx.Lemma(Statement{
			Binders: "∀S:set(complex). ∀v:(complex → int). ∀z:complex.",
			Hypotheses: []string{
				"∃a:complex. a ∈ S ∧ a ≠ z",
				"∀x:complex. x ∈ S ∧ x ≠ z ⇒ 0 ≤ v(x)",
			},
			Conclusion: "∃a:complex. a ∈ S ∧ a ≠ z ∧ (∀x:complex. x ∈ S ∧ x ≠ z ⇒ v(a) ≤ v(x))",
		}, func(
			a *Argument,
			S *Expr[Set[Complex]],
			v *Arrow[Complex, Int],
			z *Expr[Complex],
			somePoint, nonnegative Fact,
		) {
			b, point := a.UnpackAs[Complex](somePoint, "b")
			attained := a.Have(
				"v(b) is a natural number taken as a value off z",
				"∃n:num. ∃c:complex. c ∈ S ∧ c ≠ z ∧ v(c) = n",
				Derive(func(c *Argument) {
					c.Take(c.TermAs[Nat]("num_of_int(v(b))"))
					c.Take(b)
					c.Show(
						"v(b) being nonnegative",
						By(nonnegative, point, int_embed.NumOfIntSection.At(c.TermAs[Int]("v(b)"))))
				}))
			n, least := a.ObtainAs[Nat](
				"so a least such natural number n is taken",
				"∃n:num. "+
					"    (∃c:complex. c ∈ S ∧ c ≠ z ∧ v(c) = n) ∧ "+
					"    (∀m:num. m < n ⇒ ¬∃c:complex. c ∈ S ∧ c ≠ z ∧ v(c) = m)",
				By(
					attained,
					nat_order.WellOrdering.At(a.TermAs[Set[Nat]]("λn:num. ∃c:complex. c ∈ S ∧ c ≠ z ∧ v(c) = n"))),
				Named("n"))
			parts := a.Conjuncts(
				least,
				"n is the value v(c) at some c off z",
				"no smaller natural number is a value off z")
			c, value := a.UnpackAs[Complex](parts[0], "c")
			below := a.Have(
				"v(c) is at most every value off z",
				"∀x:complex. x ∈ S ∧ x ≠ z ⇒ v(c) ≤ v(x)",
				Derive(func(b *Argument) {
					x := b.FixAs[Complex]("x")
					off := b.Assume()
					natural := b.Have(
						"v(x) is nonnegative, so a natural number",
						"v(x) = num_of_int(v(x))",
						By(nonnegative, off, int_embed.NumOfIntSection.At(b.TermAs[Int]("v(x)"))))
					taken := b.Have(
						"that natural number is a value off z",
						"∃b:complex. b ∈ S ∧ b ≠ z ∧ v(b) = num_of_int(v(x))",
						Derive(func(c *Argument) {
							c.Take(x)
							c.Show(
								"taken at x",
								By(off, natural))
						}))
					notBelow := b.Have(
						"so it is not below n",
						"¬(num_of_int(v(x)) < n)",
						By(parts[1].At(b.TermAs[Nat]("num_of_int(v(x))")), taken))
					atLeast := b.Have(
						"n ≤ num_of_int(v(x))",
						"n ≤ num_of_int(v(x))",
						ByArith(notBelow))
					b.Show(
						"so v(c) = n ≤ v(x)",
						By(Normalized, value, natural, atLeast, int_embed.OfNumLe.At(n, b.TermAs[Nat]("num_of_int(v(x))"))))
				}))
			a.Take(c)
			a.Show(
				"c is a point off z of least value",
				By(value, below))
		})
		// An element d of least order among the nonzero elements of an ideal I
		// divides each x of I: x = d · (d⁻¹x), and ord(d⁻¹x) = ord(x) - ord(d) ≥ 0.
		multipleOfLeast := ctx.Lemma(Statement{
			Binders: "∀K:field_ops(complex). ∀P I:set(complex). ∀d x:complex.",
			Hypotheses: []string{
				"nf_host(K)",
				"nf_prime(K, P)",
				"ring_ideal(«O», I)",
				"d ∈ I",
				"d ≠ K.zero",
				"∀y:complex. y ∈ I ∧ y ≠ K.zero ⇒ nf_order(K, P, d) ≤ nf_order(K, P, y)",
				"x ∈ I",
			},
			Conclusion: "x ∈ image(«O».mul(d), «O».carrier)",
		}, func(
			a *Argument,
			K *Expr[FieldOps[Complex]],
			P, I *Expr[Set[Complex]],
			d, x *Expr[Complex],
			host, prime, ideal, dIn, dNonzero, least, xIn Fact,
		) {
			localRing := a.TermAs[RingOps[Complex]]("«O»")
			fieldRing := a.TermAs[RingOps[Complex]]("field_ring(K)")
			inverse := a.TermAs[Complex]("K.inv(d)")
			quotient := a.TermAs[Complex]("K.mul(K.inv(d), x)")
			domain := a.Have(
				"the localization is an integral domain inside K computing as K does",
				"«O» = restrict_ring(field_ring(K), nf_localized(K, K, P)) ∧ "+
					"nf_localized(K, K, P) ⊆ K.carrier ∧ "+
					"integral_domain_on(«O») ∧ "+
					"comm_ring_on(«O») ∧ "+
					"«O».carrier = nf_localized(K, K, P) ∧ "+
					"«O».zero = K.zero ∧ "+
					"«O».one = K.one ∧ "+
					"«O».add = K.add ∧ "+
					"«O».mul = K.mul",
				By(host, prime, LocalizationDomain.At(K, P)))
			hostField := a.Have(
				"K is a number field, so a field",
				"number_field(K) ∧ field_on(K)",
				By(host, IntegersSubring.At(K)))
			operations := a.Have(
				"K computes with ℂ's operations, its field ring being ℂ's ring restricted to K",
				"K = restrict_field(complex_field_ops, K.carrier) ∧ "+
					"K.mul = complex_mul ∧ "+
					"K.inv = complex_inv ∧ "+
					"K.zero = complex_of_real(&0) ∧ "+
					"K.one = complex_of_real(&1) ∧ "+
					"K.sub = complex_sub ∧ "+
					"K.add = complex_add ∧ "+
					"field_ring(K) = restrict_ring(complex_ring, K.carrier) ∧ "+
					"nf_integers(K) = restrict_ring(complex_ring, nf_integers(K).carrier) ∧ "+
					"field_ring(K).carrier = K.carrier ∧ "+
					"field_ring(K).zero = K.zero ∧ "+
					"field_ring(K).mul = K.mul",
				By(host, HostOperations.At(K), HostRestriction.At(K), HostRingOperations.At(K)))
			inLocal := a.Have(
				"I lies in the localization",
				"I ⊆ nf_localized(K, K, P)",
				By(ideal, domain, ring_ideal.IdealSubset.At(localRing, I)))
			inK := a.Have(
				"so I lies in K",
				"I ⊆ K.carrier",
				BySets(inLocal, domain))
			dLocal := a.Have(
				"d is a nonzero element of the localization and of K",
				"d ∈ nf_localized(K, K, P) ∧ d ∈ K.carrier ∧ d ≠ K.zero",
				BySets(inLocal, inK, dIn, dNonzero))
			a.Cases(a.TermAs[Bool]("x = K.zero"))
			a.When(
				"0 = d · 0",
				func(b *Argument, zero Fact) {
					zeroLocal := b.Have(
						"0 lies in the localization",
						"K.zero ∈ nf_localized(K, K, P)",
						By(Normalized, domain, comm_ring.ZeroIn.At(localRing)))
					product := b.Have(
						"d · 0 = 0",
						"«O».mul(d, K.zero) = K.zero",
						ByArith(domain, operations))
					b.Show(
						"so 0 is a multiple of d",
						BySets(zero, product, zeroLocal, domain))
				})
			a.Otherwise(
				"a nonzero x is d times d⁻¹x, of order ord(x) - ord(d) ≥ 0",
				func(b *Argument, xNonzero Fact) {
					xInK := b.Have(
						"x lies in K",
						"x ∈ K.carrier",
						BySets(inK, xIn))
					inverseNonzero := b.Have(
						"d⁻¹ is a nonzero element of K",
						"K.inv(d) ∈ K.carrier ∧ K.inv(d) ≠ K.zero",
						By(hostField, dLocal, field.InvIn.At(K, d), field.InvEqZeroOn.At(K, d)))
					quotientInK := b.Have(
						"d⁻¹x lies in K",
						"K.mul(K.inv(d), x) ∈ K.carrier",
						By(
							hostField,
							operations,
							inverseNonzero,
							xInK,
							field.RingOn.At(K),
							comm_ring.MulIn.At(fieldRing, inverse, x)))
					valuation := b.Have(
						"the order at P is a valuation of K",
						"valuation_order(field_ring(K), nf_order(K, P))",
						By(host, FinitePlaceValuation.At(K, P)))
					quotientOrder := b.Have(
						"ord(d⁻¹x) = ord(x) - ord(d)",
						"nf_order(K, P, K.mul(K.inv(d), x)) = nf_order(K, P, x) - nf_order(K, P, d)",
						ByArith(
							host,
							inverseNonzero,
							dLocal,
							xInK,
							xNonzero,
							valuation,
							hostField,
							OrderProduct.At(K, P, inverse, x),
							HostComplexOperations.At(K),
							valuation_order.InverseOrder.At(K, b.TermAs[Fun[Complex, Int]]("nf_order(K, P)"))))
					orders := b.Have(
						"d has least order, so ord(d) ≤ ord(x)",
						"nf_order(K, P, d) ≤ nf_order(K, P, x)",
						By(least, xIn, xNonzero))
					nonnegative := b.Have(
						"so ord(d⁻¹x) ≥ 0",
						"0 ≤ nf_order(K, P, K.mul(K.inv(d), x))",
						ByArith(quotientOrder, orders))
					quotientLocal := b.Have(
						"so d⁻¹x lies in the localization",
						"K.mul(K.inv(d), x) ∈ nf_localized(K, K, P)",
						By(host, prime, quotientInK, nonnegative, LocalizationByOrder.At(K, P, quotient)))
					inverseLaw := b.Have(
						"d · d⁻¹ = 1",
						"K.mul(d, K.inv(d)) = K.one",
						By(hostField, dLocal, field.MulRightInverseOn.At(K, d)))
					ringK := b.Have(
						"the field ring of K is a ring",
						"ring_on(field_ring(K))",
						By(hostField, field.RingOn.At(K), comm_ring.RingOn.At(fieldRing)))
					regroup := b.Have(
						"d · (d⁻¹x) = (d · d⁻¹) · x",
						"K.mul(d, K.mul(K.inv(d), x)) = K.mul(K.mul(d, K.inv(d)), x)",
						By(ringK, operations, dLocal, inverseNonzero, xInK, ring.MulAssocOn.At(fieldRing, d, inverse, x)))
					unit := b.Have(
						"1 · x = x",
						"K.mul(K.one, x) = x",
						ByArith(operations))
					product := b.Have(
						"so d · (d⁻¹x) = x",
						"«O».mul(d, K.mul(K.inv(d), x)) = x",
						By(Normalized, domain, regroup, inverseLaw, unit))
					b.Show(
						"so x is a multiple of d",
						BySets(domain, quotientLocal, product))
				})
		})
		// An ideal of the localization is generated by 0, when it is zero, and
		// otherwise by any of its nonzero elements of least order.
		principalIdeal := ctx.Lemma(Statement{
			Binders: "∀K:field_ops(complex). ∀P I:set(complex).",
			Hypotheses: []string{
				"nf_host(K)",
				"nf_prime(K, P)",
				"ring_ideal(«O», I)",
			},
			Conclusion: "∃d:complex. d ∈ «O».carrier ∧ I = image(«O».mul(d), «O».carrier)",
		}, func(
			a *Argument,
			K *Expr[FieldOps[Complex]],
			P, I *Expr[Set[Complex]],
			host, prime, ideal Fact,
		) {
			ring := a.TermAs[RingOps[Complex]]("«O»")
			domain := a.Have(
				"the localization is an integral domain inside K computing as K does",
				"«O» = restrict_ring(field_ring(K), nf_localized(K, K, P)) ∧ "+
					"nf_localized(K, K, P) ⊆ K.carrier ∧ "+
					"integral_domain_on(«O») ∧ "+
					"comm_ring_on(«O») ∧ "+
					"«O».carrier = nf_localized(K, K, P) ∧ "+
					"«O».zero = K.zero ∧ "+
					"«O».one = K.one ∧ "+
					"«O».add = K.add ∧ "+
					"«O».mul = K.mul",
				By(host, prime, LocalizationDomain.At(K, P)))
			zeroLocal := a.Have(
				"0 lies in the localization",
				"K.zero ∈ nf_localized(K, K, P)",
				By(Normalized, domain, comm_ring.ZeroIn.At(ring)))
			inLocal := a.Have(
				"I lies in the localization",
				"I ⊆ nf_localized(K, K, P)",
				By(ideal, domain, ring_ideal.IdealSubset.At(ring, I)))
			inK := a.Have(
				"so I lies in K",
				"I ⊆ K.carrier",
				BySets(inLocal, domain))
			zeroIn := a.Have(
				"0 lies in I",
				"K.zero ∈ I",
				By(Normalized, ideal, domain, ring_ideal.IdealZero.At(ring, I)))
			a.Cases(a.TermAs[Bool]("I = {K.zero}"))
			a.When(
				"the zero ideal is generated by 0",
				func(b *Argument, zeroIdeal Fact) {
					multiples := b.Have(
						"the multiples of 0 are 0 alone",
						"image(«O».mul(K.zero), «O».carrier) = {K.zero}",
						BySets(domain, zeroLocal, At(comm_ring.MulLeftZeroOn.Inst[Complex](), ring)))
					b.Take(b.TermAs[Complex]("K.zero"))
					b.Show(
						"so I = (0)",
						By(zeroIdeal, zeroLocal, domain, multiples))
				})
			a.Otherwise(
				"a nonzero ideal is generated by an element of least order",
				func(b *Argument, nonzeroIdeal Fact) {
					some := b.Have(
						"I has a nonzero element",
						"∃d:complex. d ∈ I ∧ d ≠ K.zero",
						BySets(nonzeroIdeal, zeroIn))
					nonnegative := b.Have(
						"the nonzero elements of I lie in the localization, so have nonnegative order",
						"∀x:complex. x ∈ I ∧ x ≠ K.zero ⇒ 0 ≤ nf_order(K, P, x)",
						Derive(func(c *Argument) {
							x := c.FixAs[Complex]("x")
							xIn := c.Assume()
							member := c.Have(
								"x lies in the localization and in K",
								"x ∈ nf_localized(K, K, P) ∧ x ∈ K.carrier",
								BySets(inLocal, inK, xIn))
							c.Show(
								"so ord(x) ≥ 0",
								By(host, prime, member, xIn, LocalizationByOrder.At(K, P, x)))
						}))
					d, least := b.ObtainAs[Complex](
						"take d of least order among the nonzero elements of I",
						"∃d:complex. "+
							"    d ∈ I ∧ d ≠ K.zero ∧ (∀x:complex. x ∈ I ∧ x ≠ K.zero ⇒ nf_order(K, P, d) ≤ nf_order(K, P, x))",
						By(
							some,
							nonnegative,
							At(leastValue, I, b.TermAs[Fun[Complex, Int]]("nf_order(K, P)"), b.TermAs[Complex]("K.zero"))),
						Named("d"))
					dLocal := b.Have(
						"d is a nonzero element of the localization and of K",
						"d ∈ nf_localized(K, K, P) ∧ d ∈ K.carrier ∧ d ≠ K.zero",
						BySets(inLocal, inK, least))
					each := b.Have(
						"I holds the multiples of d",
						"∀c:complex. c ∈ «O».carrier ⇒ «O».mul(d, c) ∈ I",
						Derive(func(c *Argument) {
							w := c.FixAs[Complex]("c")
							wLocal := c.Assume()
							c.Show(
								"as an ideal holding d",
								By(
									Normalized,
									domain,
									ideal,
									least,
									dLocal,
									wLocal,
									ring_ideal.IdealMul.At(ring, I, w, d),
									comm_ring.MulCommOn.At(ring, d, w)))
						}))
					multiples := b.Have(
						"so the ideal generated by d lies in I",
						"image(«O».mul(d), «O».carrier) ⊆ I",
						BySets(each))
					divides := b.Have(
						"and d divides every element of I",
						"∀x:complex. x ∈ I ⇒ x ∈ image(«O».mul(d), «O».carrier)",
						Derive(func(c *Argument) {
							x := c.FixAs[Complex]("x")
							xIn := c.Assume()
							c.Show(
								"d having least order",
								By(host, prime, ideal, least, xIn, At(multipleOfLeast, K, P, I, d, x)))
						}))
					b.Take(d)
					b.Show(
						"so I is the ideal generated by d",
						BySets(dLocal, domain, divides, multiples))
				})
		})
		return ctx.Theorem(headline, func(
			a *Argument,
			K *Expr[FieldOps[Complex]],
			P *Expr[Set[Complex]],
			host, prime Fact,
		) {
			domain := a.Have(
				"the localization is an integral domain inside K computing as K does",
				"«O» = restrict_ring(field_ring(K), nf_localized(K, K, P)) ∧ "+
					"nf_localized(K, K, P) ⊆ K.carrier ∧ "+
					"integral_domain_on(«O») ∧ "+
					"comm_ring_on(«O») ∧ "+
					"«O».carrier = nf_localized(K, K, P) ∧ "+
					"«O».zero = K.zero ∧ "+
					"«O».one = K.one ∧ "+
					"«O».add = K.add ∧ "+
					"«O».mul = K.mul",
				By(host, prime, LocalizationDomain.At(K, P)))
			a.Show(
				"an integral domain whose ideals are principal",
				By(
					domain,
					host,
					prime,
					At(principalIdeal, K, P),
					principal_ideal_domain.PrincipalIdealDomainDef.At(a.TermAs[RingOps[Complex]]("«O»"))))
		})
	}),
})}

// LocalizationNotField — the localization of the integers of a host at a nonzero
// prime is not a field: a uniformizer at the prime is a nonzero element of it of
// order one, so no unit.
var LocalizationNotField = localizationNotFieldThm{family.Add(registry.ProofEntry{
	Name: "LocalizationNotField",
	Key:  "prop_a03a3a7642f7fb8e",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(complex). ∀P:set(complex).",
		Hypotheses: []string{
			"nf_host(K)",
			"nf_prime(K, P)",
		},
		Conclusion: "¬field_on(«Ofield»)",
		Abbrev: Abbrev{
			{Name: "Ofield", Text: "restrict_field(complex_field_ops, nf_localized(K, K, P))"},
		},
	}, func(a *Argument, K *Expr[FieldOps[Complex]], P *Expr[Set[Complex]], host, prime Fact) {
		t, uniformizer := a.ObtainAs[Complex](
			"take a uniformizer t at P",
			"∃t:complex. t ∈ P ∧ t ≠ K.zero ∧ nf_order(K, P, t) = 1",
			By(host, prime, PrimeUniformizer.At(K, P)),
			Named("t"))
		integers := a.Have(
			"P consists of integers of K, and the integers lie in the localization",
			"P ⊆ nf_integers(K).carrier ∧ nf_integers(K).carrier ⊆ nf_localized(K, K, P)",
			By(host, prime, NonzeroPrimeIdeal.At(K, P), LocalizationSubring.At(K, P)))
		local := a.Have(
			"so t lies in the localization",
			"t ∈ nf_localized(K, K, P)",
			BySets(uniformizer, integers))
		nonunit := a.Have(
			"t has order one, so it is no unit of the localization",
			"¬ring_unit(restrict_ring(complex_ring, nf_localized(K, K, P)), t)",
			ByArith(host, prime, local, uniformizer, LocalizationUnits.At(K, P, t)))
		record := a.Have(
			"read as a field record the localization has carrier itself and zero 0",
			"«Ofield».carrier = nf_localized(K, K, P) ∧ «Ofield».zero = &0",
			Simp(
				Fwd(complex_field.ComplexFieldOpsDef),
				Fwd(field.RestrictFieldDef),
				Fwd(field.FieldCarrierDef.Inst[Complex]()),
				Fwd(field.FieldZeroDef)),
			Arith(),
			TrivialNormalized())
		ring := a.Have(
			"and its field ring is the localized ring",
			"field_ring(«Ofield») = restrict_ring(complex_ring, nf_localized(K, K, P))",
			Simp(
				Fwd(complex_field.ComplexFieldOpsDef),
				Fwd(complex_field.ComplexRingDef),
				Fwd(field.FieldRingDef),
				Fwd(field.FieldAddDef),
				Fwd(field.FieldZeroDef),
				Fwd(field.FieldMulDef),
				Fwd(field.FieldOneDef),
				Fwd(field.FieldSubDef),
				Fwd(field.FieldCarrierDef),
				Fwd(field.RestrictFieldDef),
				Fwd(module_record.RestrictRingDef)),
			Arith(),
			TrivialNormalized())
		member := a.Have(
			"t is a nonzero member of that record",
			"t ∈ «Ofield».carrier ∧ t ≠ «Ofield».zero",
			By(Normalized, uniformizer, local, record, host, HostComplexOperations.At(K)))
		a.Show(
			"a field would make the nonzero t a unit",
			By(ring, member, nonunit, field.UnitIffNonzeroOn.At(a.TermAs[FieldOps[Complex]]("«Ofield»"), t)))
	}),
})}

// LocalizationFractionField — the host is the fraction field of the localization of
// its integers at a nonzero prime: it is the fraction field of its integers, and
// the integers lie in the localization.
var LocalizationFractionField = localizationFractionFieldThm{family.Add(registry.ProofEntry{
	Name: "LocalizationFractionField",
	Key:  "prop_8dca3490163dd7d7",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(complex). ∀P:set(complex).",
		Hypotheses: []string{
			"nf_host(K)",
			"nf_prime(K, P)",
		},
		Conclusion: "fraction_field_carrier(field_ring(K), nf_localized(K, K, P))",
	}, func(a *Argument, K *Expr[FieldOps[Complex]], P *Expr[Set[Complex]], host, prime Fact) {
		fieldRing := a.TermAs[RingOps[Complex]]("field_ring(K)")
		inside := a.Have(
			"the localization lies in K",
			"nf_localized(K, K, P) ⊆ field_ring(K).carrier",
			By(host, prime, LocalizationDomain.At(K, P), HostRingOperations.At(K)))
		integers := a.Have(
			"K is the fraction field of its integers, which lie in the localization",
			"fraction_field_carrier(field_ring(K), nf_integers(K).carrier) ∧ "+
				"nf_integers(K).carrier ⊆ nf_localized(K, K, P)",
			By(host, prime, IntegersFractionField.At(K), LocalizationSubring.At(K, P)))
		fractions := a.Have(
			"so every element of K is a fraction of elements of the localization",
			Statement{
				Binders: "∀z:complex.",
				Hypotheses: []string{
					"z ∈ field_ring(K).carrier",
				},
				Conclusion: "∃a b:complex. " +
					"    a ∈ nf_localized(K, K, P) ∧ " +
					"    b ∈ nf_localized(K, K, P) ∧ " +
					"    b ≠ field_ring(K).zero ∧ " +
					"    field_ring(K).mul(z, b) = a",
			},
			Derive(func(b *Argument) {
				b.FixAs[Complex]("z")
				inK := b.Assume()
				numerator, denominator, fraction := b.Obtain2As[Complex, Complex](
					"z · b = a for integers a and b ≠ 0",
					"∃a b:complex. "+
						"    a ∈ nf_integers(K).carrier ∧ "+
						"    b ∈ nf_integers(K).carrier ∧ "+
						"    b ≠ field_ring(K).zero ∧ "+
						"    field_ring(K).mul(z, b) = a",
					By(
						integers,
						inK,
						field.FractionFieldCarrierDef.At(fieldRing, b.TermAs[Set[Complex]]("nf_integers(K).carrier"))),
					Named("a", "b"))
				b.Take(numerator)
				b.Take(denominator)
				b.Show(
					"the integers lying in the localization",
					BySets(fraction, integers))
			}))
		a.Show(
			"so K is the fraction field of the localization",
			By(
				inside,
				fractions,
				field.FractionFieldCarrierDef.At(fieldRing, a.TermAs[Set[Complex]]("nf_localized(K, K, P)"))))
	}),
})}

// LocalizedIntegersFree — the integers of E localized at a nonzero prime P of F form
// a free module of rank [E:F] over the localization of the integers of F at P: they
// are finitely generated, by an integral basis of E, and torsion-free over a
// principal ideal domain, so free, and a basis of them is a basis of E over F.
var LocalizedIntegersFree = localizedIntegersFreeThm{family.Add(registry.ProofEntry{
	Name: "LocalizedIntegersFree",
	Key:  "prop_d83fd349ce681783",
	Build: family.Sections(Statement{
		Binders: "∀F E:field_ops(complex). ∀P:set(complex).",
		Hypotheses: []string{
			"nf_extension(F, E)",
			"nf_prime(F, P)",
		},
		Conclusion: "∃b:(num → complex). " +
			"    indexed_module_basis(«O», «M», extension_degree(E, F.carrier, E.carrier), b)",
		Abbrev: Abbrev{
			{Name: "O", Text: "restrict_ring(complex_ring, nf_localized(F, F, P))"},
			{Name: "M", Text: "restrict_module(regular_module(complex_ring), nf_localized(F, E, P))"},
			{Name: "V", Text: "regular_module(field_ring(E))"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		// The integers of E localized at P are the span of the integers of E over the
		// localization of the integers of F: both are the x ∈ E with b · x integral
		// for an integer b of F off P.
		localizedSpan := ctx.Lemma(Statement{
			Binders: "∀F E:field_ops(complex). ∀P:set(complex).",
			Hypotheses: []string{
				"nf_extension(F, E)",
				"nf_prime(F, P)",
			},
			Conclusion: "«O» = restrict_ring(field_ring(E), nf_localized(F, F, P)) ∧ " +
				"subring(field_ring(E), nf_localized(F, F, P)) ∧ " +
				"module_on(«O», «V») ∧ " +
				"nf_localized(F, E, P) = module_span(«O», «V», nf_integers(E).carrier) ∧ " +
				"submodule(«O», «V», nf_localized(F, E, P)) ∧ " +
				"module_on(«O», «M») ∧ " +
				"«M» = restrict_module(«V», nf_localized(F, E, P))",
		}, func(a *Argument, F, E *Expr[FieldOps[Complex]], P *Expr[Set[Complex]], extension, prime Fact) {
			upperRing := a.TermAs[RingOps[Complex]]("field_ring(E)")
			ring := a.TermAs[RingOps[Complex]]("«O»")
			upper := a.TermAs[module_record.ModuleOps[Complex, Complex]]("«V»")
			baseIntegers := a.TermAs[Set[Complex]]("nf_integers(F).carrier")
			upperIntegers := a.TermAs[Set[Complex]]("nf_integers(E).carrier")
			local := a.TermAs[Set[Complex]]("nf_localized(F, F, P)")
			upperLocal := a.TermAs[Set[Complex]]("nf_localized(F, E, P)")
			tower := a.Have(
				"F is a subfield of E, and the integers of F a subring of E inside those of E",
				"nf_host(F) ∧ "+
					"nf_host(E) ∧ "+
					"F.carrier ⊆ E.carrier ∧ "+
					"F = restrict_field(E, F.carrier) ∧ "+
					"field_ring(F) = restrict_ring(field_ring(E), F.carrier) ∧ "+
					"subfield(E, F.carrier) ∧ "+
					"integer_image(field_ring(F)) = integer_image(field_ring(E)) ∧ "+
					"nf_integers(F).carrier ⊆ nf_integers(E).carrier ∧ "+
					"subring(field_ring(E), nf_integers(F).carrier)",
				By(extension, ExtensionSubfield.At(F, E)))
			baseData := a.Have(
				"the integers of F are a commutative subring of F, whose fraction field F is",
				"number_field(F) ∧ "+
					"field_on(F) ∧ "+
					"nf_integers(F) = restrict_ring(field_ring(F), nf_integers(F).carrier) ∧ "+
					"subring(field_ring(F), nf_integers(F).carrier) ∧ "+
					"fraction_field_carrier(field_ring(F), nf_integers(F).carrier) ∧ "+
					"comm_ring_on(nf_integers(F))",
				By(tower, IntegersSubring.At(F), IntegersFractionField.At(F), IntegersCommRing.At(F)))
			upperData := a.Have(
				"and so are the integers of E in E",
				"number_field(E) ∧ "+
					"field_on(E) ∧ "+
					"nf_integers(E) = restrict_ring(field_ring(E), nf_integers(E).carrier) ∧ "+
					"subring(field_ring(E), nf_integers(E).carrier) ∧ "+
					"fraction_field_carrier(field_ring(E), nf_integers(E).carrier) ∧ "+
					"comm_ring_on(nf_integers(E))",
				By(tower, IntegersSubring.At(E), IntegersFractionField.At(E), IntegersCommRing.At(E)))
			baseOperations := a.Have(
				"F computes with ℂ's operations",
				"F = restrict_field(complex_field_ops, F.carrier) ∧ "+
					"F.mul = complex_mul ∧ "+
					"F.inv = complex_inv ∧ "+
					"F.zero = complex_of_real(&0) ∧ "+
					"F.one = complex_of_real(&1) ∧ "+
					"F.sub = complex_sub ∧ "+
					"F.add = complex_add ∧ "+
					"field_ring(F) = restrict_ring(complex_ring, F.carrier) ∧ "+
					"nf_integers(F) = restrict_ring(complex_ring, nf_integers(F).carrier) ∧ "+
					"field_ring(F).carrier = F.carrier ∧ "+
					"field_ring(F).zero = F.zero ∧ "+
					"field_ring(F).mul = F.mul",
				By(tower, HostOperations.At(F), HostRestriction.At(F), HostRingOperations.At(F)))
			upperOperations := a.Have(
				"and so does E",
				"E = restrict_field(complex_field_ops, E.carrier) ∧ "+
					"E.mul = complex_mul ∧ "+
					"E.inv = complex_inv ∧ "+
					"E.zero = complex_of_real(&0) ∧ "+
					"E.one = complex_of_real(&1) ∧ "+
					"E.sub = complex_sub ∧ "+
					"E.add = complex_add ∧ "+
					"field_ring(E) = restrict_ring(complex_ring, E.carrier) ∧ "+
					"nf_integers(E) = restrict_ring(complex_ring, nf_integers(E).carrier) ∧ "+
					"field_ring(E).carrier = E.carrier ∧ "+
					"field_ring(E).zero = E.zero ∧ "+
					"field_ring(E).mul = E.mul",
				By(tower, HostOperations.At(E), HostRestriction.At(E), HostRingOperations.At(E)))
			baseInE := a.Have(
				"the integers of F are E's ring restricted to them",
				"nf_integers(F) = restrict_ring(field_ring(E), nf_integers(F).carrier)",
				By(
					Normalized,
					baseData,
					tower,
					module_record.RestrictRingTwice.At(upperRing, a.TermAs[Set[Complex]]("F.carrier"), baseIntegers)))
			primeInE := a.Have(
				"so P is a prime of that ring",
				"prime_ideal(restrict_ring(field_ring(E), nf_integers(F).carrier), P)",
				By(Normalized, prime, baseInE, NfPrimeDef.At(F, P)))
			baseIntegersInF := a.Have(
				"the integers of F lie in F",
				"nf_integers(F).carrier ⊆ F.carrier",
				By(
					baseData,
					baseOperations,
					comm_ring.SubringSubset.At(a.TermAs[RingOps[Complex]]("field_ring(F)"), baseIntegers)))
			localizationF := a.Have(
				"the localization at P is the subring localization of the integers of F in F",
				"nf_localized(F, F, P) = subring_localization(field_ring(F), nf_integers(F).carrier, P)",
				By(tower, LocalizationAtPrime.At(F, P)))
			localizationE := a.Have(
				"and the same subring localization taken in E",
				"nf_localized(F, F, P) = subring_localization(field_ring(E), nf_integers(F).carrier, P)",
				By(
					Normalized,
					tower,
					upperData,
					primeInE,
					baseIntegersInF,
					localizationF,
					subring_localization.SubfieldLocalization.At(
						E, a.TermAs[Set[Complex]]("F.carrier"), baseIntegers, P)))
			subring := a.Have(
				"so the localization is a subring of E",
				"subring(field_ring(E), nf_localized(F, F, P))",
				By(
					Normalized,
					tower,
					upperData,
					primeInE,
					localizationE,
					subring_localization.LocalRingSubring.At(E, baseIntegers, P)))
			sameRing := a.Have(
				"restricting ℂ's ring or E's ring to it gives one ring",
				"«O» = restrict_ring(field_ring(E), nf_localized(F, F, P))",
				By(
					Normalized,
					upperOperations,
					module_record.RestrictRingTwice.At(
						a.TermAs[RingOps[Complex]]("complex_ring"),
						a.TermAs[Set[Complex]]("E.carrier"),
						local)))
			module := a.Have(
				"E is a module over its subring",
				"module_on(«O», «V»)",
				By(Normalized, upperData, subring, sameRing, fractional_ideal.FieldModuleOn.At(E, local)))
			upperOverBase := a.Have(
				"the integers of E form a module over the integers of F",
				"submodule(restrict_ring(field_ring(E), nf_integers(F).carrier), «V», nf_integers(E).carrier)",
				By(tower, upperData, fractional_ideal.SubringSubmodule.At(E, baseIntegers, upperIntegers)))
			cleared := a.Have(
				"their span over the localization is the x ∈ E with b · x integral for an integer b of F off P",
				"module_span(restrict_ring(field_ring(E), "+
					"        subring_localization(field_ring(E), nf_integers(F).carrier, P)), "+
					"    «V», "+
					"    nf_integers(E).carrier) = "+
					"{x:complex | "+
					"    x ∈ E.carrier ∧ "+
					"    (∃b:complex. b ∈ nf_integers(F).carrier ∧ b ∉ P ∧ E.mul(b, x) ∈ nf_integers(E).carrier)}",
				By(
					tower,
					upperData,
					primeInE,
					upperOverBase,
					subring_localization.LocalExtensionCleared.At(E, baseIntegers, P, upperIntegers)))
			members := a.Have(
				"an element of E is cleared by an integer of F off P on either side, as ℂ multiplies commutatively",
				"∀x:complex. "+
					"    x ∈ nf_localized(F, E, P) ⇔ "+
					"    x ∈ "+
					"    {x:complex | "+
					"        x ∈ E.carrier ∧ "+
					"        (∃b:complex. b ∈ nf_integers(F).carrier ∧ b ∉ P ∧ E.mul(b, x) ∈ nf_integers(E).carrier)}",
				Derive(func(b *Argument) {
					b.FixAs[Complex]("x")
					b.Iff()
					b.Forward(
						"x · e integral gives e · x integral",
						func(c *Argument, local Fact) {
							inE := c.Have(
								"x lies in E, and x · e is integral for an integer e of F off P",
								"x ∈ E.carrier ∧ (∃e:complex. e ∈ nf_integers(F).carrier ∧ e ∉ P ∧ x * e ∈ nf_integers(E).carrier)",
								BySets(local, NfLocalizedDef.At(F, E, P)))
							e, clears := c.ObtainAs[Complex](
								"take such an e",
								"∃e:complex. e ∈ nf_integers(F).carrier ∧ e ∉ P ∧ x * e ∈ nf_integers(E).carrier",
								By(inE),
								Named("e"))
							product := c.Have(
								"e · x = x · e",
								"E.mul(e, x) = x * e",
								ByArith(upperOperations))
							cleared := c.Have(
								"so e clears x in E's multiplication",
								"∃b:complex. b ∈ nf_integers(F).carrier ∧ b ∉ P ∧ E.mul(b, x) ∈ nf_integers(E).carrier",
								Derive(func(g *Argument) {
									g.Take(e)
									g.Show(
										"as x · e is integral",
										By(Normalized, clears, product))
								}))
							c.Show(
								"so x lies in the cleared set",
								BySets(inE, cleared))
						})
					b.Backward(
						"e · x integral gives x · e integral",
						func(c *Argument, inCleared Fact) {
							inE := c.Have(
								"x lies in E, and e · x is integral for an integer e of F off P",
								"x ∈ E.carrier ∧ "+
									"(∃e:complex. e ∈ nf_integers(F).carrier ∧ e ∉ P ∧ E.mul(e, x) ∈ nf_integers(E).carrier)",
								BySets(inCleared))
							e, clears := c.ObtainAs[Complex](
								"take such an e",
								"∃e:complex. e ∈ nf_integers(F).carrier ∧ e ∉ P ∧ E.mul(e, x) ∈ nf_integers(E).carrier",
								By(inE),
								Named("e"))
							product := c.Have(
								"e · x = x · e",
								"E.mul(e, x) = x * e",
								ByArith(upperOperations))
							cleared := c.Have(
								"so e clears x in ℂ's multiplication",
								"∃d:complex. d ∈ nf_integers(F).carrier ∧ d ∉ P ∧ x * d ∈ nf_integers(E).carrier",
								Derive(func(g *Argument) {
									g.Take(e)
									g.Show(
										"as e · x is integral",
										By(Normalized, clears, product))
								}))
							c.Show(
								"so x lies in the localization",
								BySets(inE, cleared, NfLocalizedDef.At(F, E, P)))
						})
				}))
			localized := a.Have(
				"so the integers of E localized at P are that set",
				"nf_localized(F, E, P) = "+
					"{x:complex | "+
					"    x ∈ E.carrier ∧ "+
					"    (∃b:complex. b ∈ nf_integers(F).carrier ∧ b ∉ P ∧ E.mul(b, x) ∈ nf_integers(E).carrier)}",
				BySets(members))
			span := a.Have(
				"so the integers of E localized at P are their span over the localization",
				"nf_localized(F, E, P) = module_span(«O», «V», nf_integers(E).carrier)",
				By(localized, cleared, localizationE, sameRing))
			carrier := a.Have(
				"E as a module over itself has carrier E",
				"«V».carrier = E.carrier",
				Simp(
					Fwd(module_record.RegularModuleDef),
					Fwd(module_record.ModCarrierDef.Inst(TypeBinder.BindA[Complex](), TypeBinder.BindB[Complex]())),
					Fwd(field.FieldRingDef),
					Fwd(module_record.RingCarrierDef)),
				Arith(),
				TrivialNormalized())
			integersInE := a.Have(
				"the integers of E lie in E",
				"nf_integers(E).carrier ⊆ «V».carrier",
				By(upperData, upperOperations, carrier, comm_ring.SubringSubset.At(upperRing, upperIntegers)))
			submoduleE := a.Have(
				"so they form a submodule",
				"submodule(«O», «V», nf_localized(F, E, P))",
				By(module, span, integersInE, submodule.SpanSubmodule.At(ring, upper, upperIntegers)))
			complexModule := a.Have(
				"ℂ's module restricted to them is that of ℂ's ring restricted to E",
				"«M» = "+
					"restrict_module(regular_module(restrict_ring(complex_ring, E.carrier)), nf_localized(F, E, P))",
				Simp(
					Fwd(module_record.RegularModuleDef),
					Fwd(module_record.RestrictModuleDef),
					Fwd(module_record.RestrictRingDef),
					Fwd(module_record.RingZeroDef),
					Fwd(module_record.RingMulDef),
					Fwd(module_record.ModAddDef),
					Fwd(module_record.ModZeroDef),
					Fwd(module_record.ModNegDef),
					Fwd(module_record.ModSmulDef)),
				Arith(),
				TrivialNormalized())
			sameModule := a.Have(
				"so it is E's module restricted to them",
				"«M» = restrict_module(«V», nf_localized(F, E, P))",
				By(Normalized, upperOperations, complexModule))
			restricted := a.Have(
				"so they form a module over the localization",
				"module_on(«O», «M»)",
				By(module, submoduleE, sameModule, submodule.SubmoduleModuleOn.At(ring, upper, upperLocal)))
			a.Show(
				"so the localized integers of E are the span of the integers of E over the localization",
				By(sameRing, subring, module, span, submoduleE, restricted, sameModule))
		})
		// An integral basis B of E lies in the integers of E localized at P, spans
		// them over the localization, and spans E over F.
		integralBasis := ctx.Lemma(Statement{
			Binders: "∀F E:field_ops(complex). ∀P:set(complex).",
			Hypotheses: []string{
				"nf_extension(F, E)",
				"nf_prime(F, P)",
			},
			Conclusion: "∃B:set(complex). " +
				"    finite(B) ∧ " +
				"    B ⊆ nf_localized(F, E, P) ∧ " +
				"    module_span(«O», «M», B) = nf_localized(F, E, P) ∧ " +
				"    module_span(field_ring(F), «V», B) = E.carrier",
		}, func(a *Argument, F, E *Expr[FieldOps[Complex]], P *Expr[Set[Complex]], extension, prime Fact) {
			baseRing := a.TermAs[RingOps[Complex]]("field_ring(F)")
			upperRing := a.TermAs[RingOps[Complex]]("field_ring(E)")
			ring := a.TermAs[RingOps[Complex]]("«O»")
			integerScalars := a.TermAs[RingOps[Complex]](
				"restrict_ring(field_ring(E), integer_image(field_ring(E)))")
			upper := a.TermAs[module_record.ModuleOps[Complex, Complex]]("«V»")
			upperIntegers := a.TermAs[Set[Complex]]("nf_integers(E).carrier")
			integersModule := a.TermAs[module_record.ModuleOps[Complex, Complex]](
				"restrict_module(«V», nf_integers(E).carrier)")
			upperLocal := a.TermAs[Set[Complex]]("nf_localized(F, E, P)")
			tower := a.Have(
				"F is a subfield of E, and the integers of F a subring of E inside those of E",
				"nf_host(F) ∧ "+
					"nf_host(E) ∧ "+
					"F.carrier ⊆ E.carrier ∧ "+
					"F = restrict_field(E, F.carrier) ∧ "+
					"field_ring(F) = restrict_ring(field_ring(E), F.carrier) ∧ "+
					"subfield(E, F.carrier) ∧ "+
					"integer_image(field_ring(F)) = integer_image(field_ring(E)) ∧ "+
					"nf_integers(F).carrier ⊆ nf_integers(E).carrier ∧ "+
					"subring(field_ring(E), nf_integers(F).carrier)",
				By(extension, ExtensionSubfield.At(F, E)))
			baseData := a.Have(
				"the integers of F are a commutative subring of F, whose fraction field F is",
				"number_field(F) ∧ "+
					"field_on(F) ∧ "+
					"nf_integers(F) = restrict_ring(field_ring(F), nf_integers(F).carrier) ∧ "+
					"subring(field_ring(F), nf_integers(F).carrier) ∧ "+
					"fraction_field_carrier(field_ring(F), nf_integers(F).carrier) ∧ "+
					"comm_ring_on(nf_integers(F))",
				By(tower, IntegersSubring.At(F), IntegersFractionField.At(F), IntegersCommRing.At(F)))
			upperData := a.Have(
				"and so are the integers of E in E",
				"number_field(E) ∧ "+
					"field_on(E) ∧ "+
					"nf_integers(E) = restrict_ring(field_ring(E), nf_integers(E).carrier) ∧ "+
					"subring(field_ring(E), nf_integers(E).carrier) ∧ "+
					"fraction_field_carrier(field_ring(E), nf_integers(E).carrier) ∧ "+
					"comm_ring_on(nf_integers(E))",
				By(tower, IntegersSubring.At(E), IntegersFractionField.At(E), IntegersCommRing.At(E)))
			baseOperations := a.Have(
				"F's field ring is ℂ's restricted to F",
				"field_ring(F) = restrict_ring(complex_ring, F.carrier) ∧ field_ring(F).carrier = F.carrier",
				By(tower, HostRestriction.At(F), HostRingOperations.At(F)))
			upperOperations := a.Have(
				"and E's is ℂ's restricted to E",
				"field_ring(E) = restrict_ring(complex_ring, E.carrier) ∧ field_ring(E).carrier = E.carrier",
				By(tower, HostRestriction.At(E), HostRingOperations.At(E)))
			span := a.Have(
				"the integers of E localized at P are their span over the localization",
				"«O» = restrict_ring(field_ring(E), nf_localized(F, F, P)) ∧ "+
					"subring(field_ring(E), nf_localized(F, F, P)) ∧ "+
					"module_on(«O», «V») ∧ "+
					"nf_localized(F, E, P) = module_span(«O», «V», nf_integers(E).carrier) ∧ "+
					"submodule(«O», «V», nf_localized(F, E, P)) ∧ "+
					"module_on(«O», «M») ∧ "+
					"«M» = restrict_module(«V», nf_localized(F, E, P))",
				By(extension, prime, At(localizedSpan, F, E, P)))
			baseIntegersLocal := a.Have(
				"the integers of F lie in their localization",
				"nf_integers(F).carrier ⊆ nf_localized(F, F, P)",
				By(extension, prime, tower, LocalizationSubring.At(F, P)))
			carrier := a.Have(
				"E as a module over itself has carrier E",
				"«V».carrier = E.carrier",
				Simp(
					Fwd(module_record.RegularModuleDef),
					Fwd(module_record.ModCarrierDef.Inst(TypeBinder.BindA[Complex](), TypeBinder.BindB[Complex]())),
					Fwd(field.FieldRingDef),
					Fwd(module_record.RingCarrierDef)),
				Arith(),
				TrivialNormalized())
			integersInE := a.Have(
				"the integers of E lie in E",
				"nf_integers(E).carrier ⊆ «V».carrier",
				By(upperData, upperOperations, carrier, comm_ring.SubringSubset.At(upperRing, upperIntegers)))
			integerImage := a.Have(
				"the rational integers lie in the integers of E and of F",
				"integer_image(field_ring(E)) ⊆ nf_integers(E).carrier ∧ "+
					"integer_image(field_ring(F)) ⊆ nf_integers(F).carrier",
				By(
					upperData,
					baseData,
					integral_closure.IntegralClosureSubring.At(E),
					integral_closure.IntegralClosureSubring.At(F)))
			characteristicZero := a.Have(
				"E has characteristic zero",
				"characteristic_zero(field_ring(E))",
				By(upperData, number_field.NumberFieldDef.At(E)))
			integerSubring := a.Have(
				"so the rational integers are a subring of E",
				"subring(field_ring(E), integer_image(field_ring(E)))",
				By(upperData, characteristicZero, int_lattice.IntegerRationalImagesStructure.At(E)))
			overIntegers := a.Have(
				"E is a module over them",
				"module_on(restrict_ring(field_ring(E), integer_image(field_ring(E))), «V»)",
				By(
					integerSubring,
					upperData,
					fractional_ideal.FieldModuleOn.At(E, a.TermAs[Set[Complex]]("integer_image(field_ring(E))"))))
			integersOverIntegers := a.Have(
				"and the integers of E are a submodule",
				"submodule(restrict_ring(field_ring(E), integer_image(field_ring(E))), "+
					"    «V», "+
					"    nf_integers(E).carrier)",
				By(
					upperData,
					integerImage,
					fractional_ideal.SubringSubmodule.At(
						E,
						a.TermAs[Set[Complex]]("integer_image(field_ring(E))"),
						upperIntegers)))
			lattice := a.Have(
				"the integers of E have a finite basis over the rational integers, a basis of E over ℚ",
				"full_integer_lattice(E, ring_of_integers(field_ring(E))) ∧ "+
					"(∃B:set(complex). "+
					"    finite(B) ∧ "+
					"    module_basis(restrict_ring(field_ring(E), integer_image(field_ring(E))), "+
					"        restrict_module(«V», ring_of_integers(field_ring(E))), "+
					"        B) ∧ "+
					"    module_basis(restrict_ring(field_ring(E), rational_image(E)), «V», B) ∧ "+
					"    card(B) = extension_degree(E, rational_image(E), E.carrier))",
				By(upperData, ring_of_integers.RingOfIntegersFreeRankN.At(E)))
			B, basis := a.ObtainAs[Set[Complex]](
				"take such an integral basis B",
				"∃B:set(complex). "+
					"    finite(B) ∧ "+
					"    module_basis(restrict_ring(field_ring(E), integer_image(field_ring(E))), "+
					"        restrict_module(«V», ring_of_integers(field_ring(E))), "+
					"        B) ∧ "+
					"    module_basis(restrict_ring(field_ring(E), rational_image(E)), «V», B) ∧ "+
					"    card(B) = extension_degree(E, rational_image(E), E.carrier)",
				By(lattice),
				Named("B"))
			integralBasis := a.Have(
				"so B is a basis of the integers of E over the rational integers",
				"module_basis(restrict_ring(field_ring(E), integer_image(field_ring(E))), "+
					"    restrict_module(«V», nf_integers(E).carrier), "+
					"    B)",
				By(basis, IntegerRingProjections.At(E)))
			restrictedCarrier := a.Have(
				"E restricted to its integers has the integers as carrier",
				"restrict_module(«V», nf_integers(E).carrier).carrier = nf_integers(E).carrier",
				Simp(Fwd(module_record.RestrictModuleDef), Fwd(module_record.ModCarrierDef)),
				Arith(),
				TrivialNormalized())
			bIntegral := a.Have(
				"B consists of integers of E",
				"B ⊆ nf_integers(E).carrier",
				By(
					integralBasis,
					restrictedCarrier,
					linear_independence.BasisInCarrier.At(integerScalars, integersModule, B)))
			bInE := a.Have(
				"so B lies in E",
				"B ⊆ «V».carrier",
				BySets(bIntegral, integersInE))
			integersSpan := a.Have(
				"B spans the integers of E over the rational integers",
				"module_span(restrict_ring(field_ring(E), integer_image(field_ring(E))), «V», B) = "+
					"nf_integers(E).carrier",
				By(
					overIntegers,
					integersOverIntegers,
					bIntegral,
					integralBasis,
					restrictedCarrier,
					linear_independence.SpanRestrict.At(integerScalars, upper, upperIntegers, B),
					linear_independence.ModuleBasisDef.At(integerScalars, integersModule, B)))
			integerScalarsLocal := a.Have(
				"the rational integers lie in the localization",
				"restrict_ring(field_ring(E), integer_image(field_ring(E))).carrier ⊆ «O».carrier",
				BySets(tower, baseIntegersLocal, integerImage))
			integersLocal := a.Have(
				"the integers of E lie in their localization",
				"nf_integers(E).carrier ⊆ nf_localized(F, E, P)",
				By(span, integersInE, submodule.SubsetSpan.At(ring, upper, upperIntegers)))
			bLocal := a.Have(
				"so B lies in it",
				"B ⊆ nf_localized(F, E, P)",
				BySets(bIntegral, integersLocal))
			localSpan := a.Have(
				"so B spans it over the localization, spanning the integers of E over the rational integers",
				"module_span(«O», «V», B) = nf_localized(F, E, P)",
				By(
					span,
					bInE,
					integersSpan,
					integerScalarsLocal,
					submodule.SpanOfSubringSpan.At(ring, upper, integerScalars, B)))
			localSpanM := a.Have(
				"and so it spans them in their own module",
				"module_span(«O», «M», B) = nf_localized(F, E, P)",
				By(span, bLocal, localSpan, linear_independence.SpanRestrict.At(ring, upper, upperLocal, B)))
			overF := a.Have(
				"E is a module over F",
				"module_on(field_ring(F), «V»)",
				By(
					Normalized,
					tower,
					upperData,
					field.SubfieldSubring.At(E, a.TermAs[Set[Complex]]("F.carrier")),
					fractional_ideal.FieldModuleOn.At(E, a.TermAs[Set[Complex]]("F.carrier"))))
			integerScalarsInF := a.Have(
				"the rational integers lie in F",
				"restrict_ring(field_ring(E), integer_image(field_ring(E))).carrier ⊆ field_ring(F).carrier",
				BySets(
					tower,
					integerImage,
					baseOperations,
					baseData,
					comm_ring.SubringSubset.At(baseRing, a.TermAs[Set[Complex]]("nf_integers(F).carrier"))))
			spanF := a.Have(
				"over F, B and the integers of E span the same",
				"module_span(field_ring(F), «V», nf_integers(E).carrier) = module_span(field_ring(F), «V», B)",
				By(
					integersSpan,
					overF,
					integerScalarsInF,
					bInE,
					submodule.SpanOfSubringSpan.At(baseRing, upper, integerScalars, B)))
			integersInSpanF := a.Have(
				"so that span holds the integers of E",
				"nf_integers(E).carrier ⊆ module_span(field_ring(F), «V», B)",
				By(spanF, submodule.SubsetSpan.At(baseRing, upper, upperIntegers)))
			a.Take(B)
			a.Show(
				"and spans E over F, E being the fractions of its integers",
				By(
					basis,
					bLocal,
					localSpanM,
					tower,
					upperData,
					bIntegral,
					integersInSpanF,
					integral_element.FiniteSubringSpansField.At(
						E, a.TermAs[Set[Complex]]("F.carrier"), upperIntegers, B)))
		})
		// A finite basis C of the localized integers of E over the localization at P
		// is a basis of E over F, so has [E:F] elements: C stays independent over the
		// fraction field F, and spans E, the F-span of an integral basis inside the
		// F-span of C.
		fieldBasis := ctx.Lemma(Statement{
			Binders: "∀F E:field_ops(complex). ∀P C:set(complex).",
			Hypotheses: []string{
				"nf_extension(F, E)",
				"nf_prime(F, P)",
				"finite(C)",
				"module_basis(«O», «M», C)",
			},
			Conclusion: "card(C) = extension_degree(E, F.carrier, E.carrier)",
		}, func(
			a *Argument,
			F, E *Expr[FieldOps[Complex]],
			P, C *Expr[Set[Complex]],
			extension, prime, finite, basis Fact,
		) {
			baseRing := a.TermAs[RingOps[Complex]]("field_ring(F)")
			ring := a.TermAs[RingOps[Complex]]("«O»")
			upper := a.TermAs[module_record.ModuleOps[Complex, Complex]]("«V»")
			localized := a.TermAs[module_record.ModuleOps[Complex, Complex]]("«M»")
			upperLocal := a.TermAs[Set[Complex]]("nf_localized(F, E, P)")
			spanF := a.TermAs[Set[Complex]]("module_span(field_ring(F), «V», C)")
			tower := a.Have(
				"F is a subfield of E, and the integers of F a subring of E inside those of E",
				"nf_host(F) ∧ "+
					"nf_host(E) ∧ "+
					"F.carrier ⊆ E.carrier ∧ "+
					"F = restrict_field(E, F.carrier) ∧ "+
					"field_ring(F) = restrict_ring(field_ring(E), F.carrier) ∧ "+
					"subfield(E, F.carrier) ∧ "+
					"integer_image(field_ring(F)) = integer_image(field_ring(E)) ∧ "+
					"nf_integers(F).carrier ⊆ nf_integers(E).carrier ∧ "+
					"subring(field_ring(E), nf_integers(F).carrier)",
				By(extension, ExtensionSubfield.At(F, E)))
			upperData := a.Have(
				"the integers of E are a commutative subring of E, whose fraction field E is",
				"number_field(E) ∧ "+
					"field_on(E) ∧ "+
					"nf_integers(E) = restrict_ring(field_ring(E), nf_integers(E).carrier) ∧ "+
					"subring(field_ring(E), nf_integers(E).carrier) ∧ "+
					"fraction_field_carrier(field_ring(E), nf_integers(E).carrier) ∧ "+
					"comm_ring_on(nf_integers(E))",
				By(tower, IntegersSubring.At(E), IntegersFractionField.At(E), IntegersCommRing.At(E)))
			baseOperations := a.Have(
				"F's field ring is ℂ's restricted to F",
				"field_ring(F) = restrict_ring(complex_ring, F.carrier) ∧ field_ring(F).carrier = F.carrier",
				By(tower, HostRestriction.At(F), HostRingOperations.At(F)))
			span := a.Have(
				"the integers of E localized at P are their span over the localization",
				"«O» = restrict_ring(field_ring(E), nf_localized(F, F, P)) ∧ "+
					"subring(field_ring(E), nf_localized(F, F, P)) ∧ "+
					"module_on(«O», «V») ∧ "+
					"nf_localized(F, E, P) = module_span(«O», «V», nf_integers(E).carrier) ∧ "+
					"submodule(«O», «V», nf_localized(F, E, P)) ∧ "+
					"module_on(«O», «M») ∧ "+
					"«M» = restrict_module(«V», nf_localized(F, E, P))",
				By(extension, prime, At(localizedSpan, F, E, P)))
			carrier := a.Have(
				"E as a module over itself has carrier E",
				"«V».carrier = E.carrier",
				Simp(
					Fwd(module_record.RegularModuleDef),
					Fwd(module_record.ModCarrierDef.Inst(TypeBinder.BindA[Complex](), TypeBinder.BindB[Complex]())),
					Fwd(field.FieldRingDef),
					Fwd(module_record.RingCarrierDef)),
				Arith(),
				TrivialNormalized())
			localizedCarrier := a.Have(
				"the localized integers of E carry their own module",
				"«M».carrier = nf_localized(F, E, P)",
				Simp(Fwd(module_record.RestrictModuleDef), Fwd(module_record.ModCarrierDef)),
				Arith(),
				TrivialNormalized())
			basisParts := a.Have(
				"C is independent over the localization and spans the localized integers",
				"module_independent(«O», «M», C) ∧ module_span(«O», «M», C) = nf_localized(F, E, P)",
				By(basis, localizedCarrier, linear_independence.ModuleBasisDef.At(ring, localized, C)))
			localInE := a.Have(
				"the localized integers lie in E",
				"nf_localized(F, E, P) ⊆ «V».carrier",
				By(span, submodule.SubmoduleSubset.At(ring, upper, upperLocal)))
			independentV := a.Have(
				"so C lies in them and is independent in E over the localization",
				"C ⊆ nf_localized(F, E, P) ∧ module_independent(«O», «V», C)",
				By(
					basisParts,
					span,
					localInE,
					linear_independence.IndependentRestrict.At(ring, upper, upperLocal, C)))
			cInE := a.Have(
				"C lies in E",
				"C ⊆ «V».carrier",
				BySets(independentV, localInE))
			spanV := a.Have(
				"C spans the localized integers in E",
				"module_span(«O», «V», C) = nf_localized(F, E, P)",
				By(basisParts, span, independentV, linear_independence.SpanRestrict.At(ring, upper, upperLocal, C)))
			localInF := a.Have(
				"the localization lies in F",
				"nf_localized(F, F, P) ⊆ F.carrier",
				By(tower, prime, LocalizationDomain.At(F, P)))
			fractions := a.Have(
				"F is the fraction field of the localization",
				"fraction_field_carrier(field_ring(F), nf_localized(F, F, P))",
				By(tower, prime, LocalizationFractionField.At(F, P)))
			independentF := a.Have(
				"so C is independent over F",
				"module_independent(field_ring(F), «V», C)",
				By(
					Normalized,
					tower,
					upperData,
					span,
					independentV,
					fractions,
					integral_element.IndependentOverFractionField.At(
						E,
						a.TermAs[Set[Complex]]("nf_localized(F, F, P)"),
						a.TermAs[Set[Complex]]("F.carrier"),
						C)))
			overF := a.Have(
				"E is a module over F",
				"module_on(field_ring(F), «V»)",
				By(
					Normalized,
					tower,
					upperData,
					field.SubfieldSubring.At(E, a.TermAs[Set[Complex]]("F.carrier")),
					fractional_ideal.FieldModuleOn.At(E, a.TermAs[Set[Complex]]("F.carrier"))))
			sameSpan := a.Have(
				"over F, C and the localized integers span the same",
				"module_span(field_ring(F), «V», nf_localized(F, E, P)) = module_span(field_ring(F), «V», C)",
				By(
					spanV,
					overF,
					localInF,
					span,
					baseOperations,
					cInE,
					submodule.SpanOfSubringSpan.At(baseRing, upper, ring, C)))
			localInSpan := a.Have(
				"so the F-span of C holds the localized integers",
				"nf_localized(F, E, P) ⊆ module_span(field_ring(F), «V», C)",
				By(sameSpan, submodule.SubsetSpan.At(baseRing, upper, upperLocal)))
			spanSubmodule := a.Have(
				"the F-span of C is a subspace",
				"submodule(field_ring(F), «V», module_span(field_ring(F), «V», C))",
				By(overF, cInE, submodule.SpanSubmodule.At(baseRing, upper, C)))
			spanInE := a.Have(
				"inside E",
				"module_span(field_ring(F), «V», C) ⊆ E.carrier",
				By(spanSubmodule, carrier, submodule.SubmoduleSubset.At(baseRing, upper, spanF)))
			B, integral := a.ObtainAs[Set[Complex]](
				"take an integral basis B of E",
				"∃B:set(complex). "+
					"    finite(B) ∧ "+
					"    B ⊆ nf_localized(F, E, P) ∧ "+
					"    module_span(«O», «M», B) = nf_localized(F, E, P) ∧ "+
					"    module_span(field_ring(F), «V», B) = E.carrier",
				By(extension, prime, At(integralBasis, F, E, P)),
				Named("B"))
			bInSpan := a.Have(
				"B lies in the localized integers, so in the F-span of C",
				"B ⊆ module_span(field_ring(F), «V», C)",
				BySets(integral, localInSpan))
			eInSpan := a.Have(
				"so the F-span of C holds E, the F-span of B",
				"E.carrier ⊆ module_span(field_ring(F), «V», C)",
				By(Normalized, integral, bInSpan, spanSubmodule, submodule.SpanLeast.At(baseRing, upper, B, spanF)))
			spansE := a.Have(
				"so C spans E over F",
				"module_span(field_ring(F), «V», C) = «V».carrier",
				BySets(eInSpan, spanInE))
			fieldBasis := a.Have(
				"so C is a basis of E over F",
				"module_basis(field_ring(F), «V», C)",
				By(independentF, spansE, linear_independence.ModuleBasisDef.At(baseRing, upper, C)))
			whole := a.Have(
				"E restricted to E is E",
				"restrict_module(«V», E.carrier) = «V»",
				By(carrier, module_record.RestrictModuleCarrier.At(upper)))
			subfield := a.Have(
				"E is a subfield of itself",
				"subfield(E, E.carrier)",
				By(upperData, field.CarrierSubfield.At(E)))
			a.Show(
				"so C has [E:F] elements",
				By(
					tower,
					upperData,
					finite,
					fieldBasis,
					whole,
					subfield,
					field_extension.BasisDegree.At(
						E,
						a.TermAs[Set[Complex]]("F.carrier"),
						a.TermAs[Set[Complex]]("E.carrier"),
						C)))
		})
		return ctx.Theorem(headline, func(
			a *Argument,
			F, E *Expr[FieldOps[Complex]],
			P *Expr[Set[Complex]],
			extension, prime Fact,
		) {
			ring := a.TermAs[RingOps[Complex]]("«O»")
			localized := a.TermAs[module_record.ModuleOps[Complex, Complex]]("«M»")
			degree := a.TermAs[Nat]("extension_degree(E, F.carrier, E.carrier)")
			indices := a.TermAs[Set[Nat]]("{i:num | i < extension_degree(E, F.carrier, E.carrier)}")
			hosts := a.Have(
				"F and E are hosts",
				"nf_host(F) ∧ nf_host(E)",
				By(extension, NfExtensionDef.At(F, E)))
			span := a.Have(
				"the integers of E localized at P are their span over the localization",
				"«O» = restrict_ring(field_ring(E), nf_localized(F, F, P)) ∧ "+
					"subring(field_ring(E), nf_localized(F, F, P)) ∧ "+
					"module_on(«O», «V») ∧ "+
					"nf_localized(F, E, P) = module_span(«O», «V», nf_integers(E).carrier) ∧ "+
					"submodule(«O», «V», nf_localized(F, E, P)) ∧ "+
					"module_on(«O», «M») ∧ "+
					"«M» = restrict_module(«V», nf_localized(F, E, P))",
				By(extension, prime, At(localizedSpan, F, E, P)))
			_, integral := a.ObtainAs[Set[Complex]](
				"take an integral basis B of E",
				"∃B:set(complex). "+
					"    finite(B) ∧ "+
					"    B ⊆ nf_localized(F, E, P) ∧ "+
					"    module_span(«O», «M», B) = nf_localized(F, E, P) ∧ "+
					"    module_span(field_ring(F), «V», B) = E.carrier",
				By(extension, prime, At(integralBasis, F, E, P)),
				Named("B"))
			localizedCarrier := a.Have(
				"the localized integers of E carry their own module",
				"«M».carrier = nf_localized(F, E, P)",
				Simp(Fwd(module_record.RestrictModuleDef), Fwd(module_record.ModCarrierDef)),
				Arith(),
				TrivialNormalized())
			finitelyGenerated := a.Have(
				"so the localized integers of E are finitely generated, by B",
				"module_finitely_generated(«O», «M»)",
				By(integral, localizedCarrier, principal_ideal_domain.FinitelyGeneratedDef.At(ring, localized)))
			principal := a.Have(
				"the localization is a principal ideal domain",
				"principal_ideal_domain(«O»)",
				By(hosts, prime, LocalizationPrincipalIdealDomain.At(F, P)))
			zero := a.Have(
				"the localization has zero 0",
				"«O».zero = &0",
				Simp(
					Fwd(complex_field.ComplexRingDef),
					Fwd(module_record.RestrictRingDef),
					Fwd(module_record.RingZeroDef)),
				Arith(),
				TrivialNormalized())
			moduleZero := a.Have(
				"their module has zero 0",
				"«M».zero = &0",
				Simp(
					Fwd(complex_field.ComplexRingDef),
					Fwd(module_record.RestrictModuleDef.Inst(TypeBinder.BindA[Complex](), TypeBinder.BindB[Complex]())),
					Fwd(module_record.RegularModuleDef),
					Fwd(module_record.RingZeroDef),
					Fwd(module_record.RingMulDef.Inst[Complex]()),
					Fwd(module_record.ModZeroDef),
					Fwd(module_record.ModSmulDef)),
				Arith(),
				TrivialNormalized())
			torsionFree := a.Have(
				"they are torsion-free: c · v = 0 with c ≠ 0 forces v = 0 in ℂ",
				"module_torsion_free(«O», «M»)",
				Unfold(principal_ideal_domain.TorsionFreeDef),
				Derive(func(b *Argument) {
					b.FixAs[Complex]("c")
					b.FixAs[Complex]("v")
					kills := b.Assume()
					b.Show(
						"ℂ has no zero divisors",
						ByArith(zero, moduleZero, kills))
				}))
			C, basis := a.ObtainAs[Set[Complex]](
				"so they have a finite basis C over the principal ideal domain",
				"∃C:set(complex). finite(C) ∧ module_basis(«O», «M», C)",
				By(
					principal,
					span,
					finitelyGenerated,
					torsionFree,
					principal_ideal_domain.FiniteTorsionFreeFree.At(ring, localized)),
				Named("C"))
			size := a.Have(
				"C has [E:F] elements",
				"card(C) = extension_degree(E, F.carrier, E.carrier)",
				By(extension, prime, basis, At(fieldBasis, F, E, P, C)))
			segment := a.Have(
				"so do the indices below [E:F]",
				"finite({i:num | i < extension_degree(E, F.carrier, E.carrier)}) ∧ "+
					"card({i:num | i < extension_degree(E, F.carrier, E.carrier)}) = "+
					"extension_degree(E, F.carrier, E.carrier)",
				By(num_segment.HasSizeBelowStrict.At(degree), cardinality.HasSizeDef.At(indices, degree)))
			b, enumeration := a.ObtainAs[Fun[Nat, Complex]](
				"so a bijection b from the indices onto C is taken",
				"∃b:(num → complex). "+
					"    (∀i:num. i ∈ {i:num | i < extension_degree(E, F.carrier, E.carrier)} ⇒ b(i) ∈ C) ∧ "+
					"    ((∀x:complex. "+
					"            x ∈ C ⇒ "+
					"            ∃i:num. i ∈ {i:num | i < extension_degree(E, F.carrier, E.carrier)} ∧ b(i) = x) ∧ "+
					"        injective_on({i:num | i < extension_degree(E, F.carrier, E.carrier)}, b))",
				By(size, basis, segment, cardinality.CardEqBijection.At(indices, C)),
				Named("b"))
			image := a.Have(
				"b enumerates C",
				"{b(i):complex | i:num | i < extension_degree(E, F.carrier, E.carrier)} = C",
				BySets(enumeration))
			a.Take(b)
			a.Show(
				"so b is a basis of [E:F] elements",
				By(
					enumeration,
					basis,
					image,
					linear_independence.IndexedModuleBasisDef.At(ring, localized, degree, b)))
		})
	}),
})}

// LocalizedApproximation — an element x of E whose denominators may be taken off a
// nonzero prime P of F is approximated by integers of E to any order r at all the
// primes of E above P: with x · d integral, d an integer of F off P, and d · c ≡ 1
// modulo Pʳ, the integer x · d · c differs from x by an element of order at least r.
var LocalizedApproximation = localizedApproximationThm{family.Add(registry.ProofEntry{
	Name: "LocalizedApproximation",
	Key:  "prop_6214c530a02f8695",
	Build: family.Sections(Statement{
		Binders: "∀F E:field_ops(complex). ∀P:set(complex). ∀r:num. ∀x:complex.",
		Hypotheses: []string{
			"nf_extension(F, E)",
			"nf_prime(F, P)",
			"x ∈ nf_localized(F, E, P)",
		},
		Conclusion: "∃a:complex. " +
			"    a ∈ nf_integers(E).carrier ∧ " +
			"    (∀W:set(complex). W ∈ nf_fibre(F, E, P) ⇒ x = a ∨ &r ≤ nf_order(E, W, x - a))",
	}, func(ctx *Script, headline string) *GoalStackNode {
		// At a prime W above P: (x - x · d · c) · d = x · d · z lies in Wʳ, as z
		// lies in Pʳ ⊆ Wʳ, and d, an integer off W, has order zero at W.
		atPrimeAbove := ctx.Lemma(Statement{
			Binders: "∀F E:field_ops(complex). ∀P W:set(complex). ∀r:num. ∀x d c z:complex.",
			Hypotheses: []string{
				"nf_extension(F, E)",
				"nf_prime(F, P)",
				"W ∈ nf_fibre(F, E, P)",
				"x ∈ E.carrier",
				"d ∈ nf_integers(F).carrier",
				"d ∉ P",
				"x * d ∈ nf_integers(E).carrier",
				"c ∈ nf_integers(F).carrier",
				"z ∈ ideal_pow(nf_integers(F), P, r)",
				"d * c + z = complex_of_real(&1)",
			},
			Conclusion: "x = x * d * c ∨ &r ≤ nf_order(E, W, x - x * d * c)",
		}, func(
			a *Argument,
			F, E *Expr[FieldOps[Complex]],
			P, W *Expr[Set[Complex]],
			r *Expr[Nat],
			x, d, c, z *Expr[Complex],
			extension, prime, above, xInE, dIntegral, dOff, cleared, cIntegral, zInPower, congruence Fact,
		) {
			upperIntegers := a.TermAs[RingOps[Complex]]("nf_integers(E)")
			upperRing := a.TermAs[RingOps[Complex]]("field_ring(E)")
			power := a.TermAs[Set[Complex]]("ideal_pow(nf_integers(E), W, r)")
			approximation := a.TermAs[Complex]("x * d * c")
			difference := a.TermAs[Complex]("x - x * d * c")
			tower := a.Have(
				"F is a subfield of E, and the integers of F lie in those of E",
				"nf_host(F) ∧ "+
					"nf_host(E) ∧ "+
					"F.carrier ⊆ E.carrier ∧ "+
					"F = restrict_field(E, F.carrier) ∧ "+
					"field_ring(F) = restrict_ring(field_ring(E), F.carrier) ∧ "+
					"subfield(E, F.carrier) ∧ "+
					"integer_image(field_ring(F)) = integer_image(field_ring(E)) ∧ "+
					"nf_integers(F).carrier ⊆ nf_integers(E).carrier ∧ "+
					"subring(field_ring(E), nf_integers(F).carrier)",
				By(extension, ExtensionSubfield.At(F, E)))
			upperData := a.Have(
				"the integers of E are a commutative subring of E",
				"number_field(E) ∧ "+
					"field_on(E) ∧ "+
					"nf_integers(E) = restrict_ring(field_ring(E), nf_integers(E).carrier) ∧ "+
					"subring(field_ring(E), nf_integers(E).carrier) ∧ "+
					"fraction_field_carrier(field_ring(E), nf_integers(E).carrier) ∧ "+
					"comm_ring_on(nf_integers(E))",
				By(tower, IntegersSubring.At(E), IntegersFractionField.At(E), IntegersCommRing.At(E)))
			operations := a.Have(
				"E computes with ℂ's operations",
				"E = restrict_field(complex_field_ops, E.carrier) ∧ "+
					"E.mul = complex_mul ∧ "+
					"E.inv = complex_inv ∧ "+
					"E.zero = complex_of_real(&0) ∧ "+
					"E.one = complex_of_real(&1) ∧ "+
					"E.sub = complex_sub ∧ "+
					"E.add = complex_add ∧ "+
					"field_ring(E) = restrict_ring(complex_ring, E.carrier) ∧ "+
					"nf_integers(E) = restrict_ring(complex_ring, nf_integers(E).carrier) ∧ "+
					"field_ring(E).carrier = E.carrier ∧ "+
					"field_ring(E).zero = E.zero ∧ "+
					"field_ring(E).mul = E.mul",
				By(tower, HostOperations.At(E), HostRestriction.At(E), HostRingOperations.At(E)))
			multiplication := a.Have(
				"the integers of E multiply as ℂ does",
				"nf_integers(E).mul = complex_mul",
				By(tower, IntegerRingProjections.At(E), HostComplexOperations.At(E)))
			upper := a.Have(
				"W is a prime of E containing P, meeting the integers of F in P",
				"nf_prime(E, W) ∧ P ⊆ W ∧ nf_integers(F).carrier ∩ W = P",
				By(extension, prime, above, PrimeAboveContraction.At(F, E, P, W)))
			powers := a.Have(
				"Pʳ ⊆ Wʳ",
				"ideal_pow(nf_integers(F), P, r) ⊆ ideal_pow(nf_integers(E), W, r)",
				By(extension, prime, above, PrimePowerInExtension.At(F, E, P, W, r)))
			remainder := a.Have(
				"so z lies in Wʳ",
				"z ∈ ideal_pow(nf_integers(E), W, r)",
				BySets(zInPower, powers))
			dOffW := a.Have(
				"d is an integer of E off W",
				"d ∈ nf_integers(E).carrier ∧ d ∉ W",
				BySets(dIntegral, dOff, tower, upper))
			powerIdeal := a.Have(
				"Wʳ is an ideal of the integers of E",
				"ring_ideal(nf_integers(E), ideal_pow(nf_integers(E), W, r))",
				By(upper, tower, upperData, PrimePowerExponents.At(E, W, r)))
			numeratorTimes := a.Have(
				"so the integer x · d times z lies in Wʳ",
				"x * d * z ∈ ideal_pow(nf_integers(E), W, r)",
				By(
					Normalized,
					powerIdeal,
					remainder,
					cleared,
					multiplication,
					ring_ideal.IdealMul.At(upperIntegers, power, a.TermAs[Complex]("x * d"), z)))
			zFormula := a.Have(
				"z = 1 - c · d",
				"z = complex_of_real(&1) - c * d",
				ByArith(congruence))
			clearedDifference := a.Have(
				"(x - x · d · c) · d = x · d · z",
				"(x - x * d * c) * d = x * d * z",
				ByArith(zFormula))
			differenceInPower := a.Have(
				"so (x - x · d · c) · d lies in Wʳ",
				"(x - x * d * c) * d ∈ ideal_pow(nf_integers(E), W, r)",
				By(clearedDifference, numeratorTimes))
			a.Cases(a.TermAs[Bool]("x = x * d * c"))
			a.When(
				"x = x · d · c is approximated exactly",
				func(b *Argument, exact Fact) {
					b.Show(
						"the first alternative",
						By(exact))
				})
			a.Otherwise(
				"a nonzero difference has order ord((x - x · d · c) · d) - ord(d) ≥ r",
				func(b *Argument, unequal Fact) {
					integersInE := b.Have(
						"the integers of E lie in E",
						"nf_integers(E).carrier ⊆ E.carrier",
						By(
							upperData,
							operations,
							comm_ring.SubringSubset.At(upperRing, b.TermAs[Set[Complex]]("nf_integers(E).carrier"))))
					dInE := b.Have(
						"d lies in E",
						"d ∈ E.carrier",
						BySets(dOffW, integersInE))
					cInE := b.Have(
						"c is an integer of E",
						"c ∈ nf_integers(E).carrier",
						BySets(tower, cIntegral))
					approximationIntegral := b.Have(
						"x · d · c is an integer of E",
						"x * d * c ∈ nf_integers(E).carrier",
						By(
							Normalized,
							upperData,
							cleared,
							cInE,
							multiplication,
							comm_ring.MulIn.At(upperIntegers, b.TermAs[Complex]("x * d"), c)))
					approximationInE := b.Have(
						"so it lies in E",
						"x * d * c ∈ E.carrier",
						BySets(approximationIntegral, integersInE))
					differenceInE := b.Have(
						"and so does the difference",
						"x - x * d * c ∈ E.carrier",
						By(
							Normalized,
							xInE,
							approximationInE,
							upperData,
							operations,
							field.RingOn.At(E),
							comm_ring.SubIn.At(upperRing, x, approximation)))
					differenceNonzero := b.Have(
						"the difference is not zero",
						"x - x * d * c ≠ E.zero",
						ByArith(unequal, operations))
					primeW := b.Have(
						"W is a nonzero prime ideal of the integers of E",
						"prime_ideal(nf_integers(E), W) ∧ "+
							"ring_ideal(nf_integers(E), W) ∧ "+
							"maximal_ideal(nf_integers(E), W) ∧ "+
							"W ≠ {E.zero} ∧ "+
							"invertible_fractional(field_ring(E), nf_integers(E).carrier, W) ∧ "+
							"W ⊆ nf_integers(E).carrier",
						By(tower, upper, NonzeroPrimeIdeal.At(E, W)))
					zeroInW := b.Have(
						"W holds 0",
						"E.zero ∈ W",
						By(IntegerRingProjections.At(E), primeW, ring_ideal.IdealZero.At(upperIntegers, W)))
					dNonzero := b.Have(
						"so d, off W, is not zero",
						"d ≠ E.zero",
						By(Normalized, dOffW, zeroInW))
					dOrder := b.Have(
						"d, an integer off W, has order zero at W",
						"nf_order(E, W, d) = 0",
						By(upper, tower, dOffW, dNonzero, IntegralOrder.At(E, W, d)))
					productOrder := b.Have(
						"the order of (x - x · d · c) · d is the sum of the orders",
						"nf_order(E, W, (x - x * d * c) * d) = nf_order(E, W, x - x * d * c) + nf_order(E, W, d)",
						By(
							upper,
							tower,
							operations,
							dInE,
							differenceInE,
							differenceNonzero,
							dNonzero,
							OrderProduct.At(E, W, difference, d)))
					productIntegral := b.Have(
						"(x - x · d · c) · d is an integer of E",
						"(x - x * d * c) * d ∈ nf_integers(E).carrier",
						BySets(powerIdeal, differenceInPower, ring_ideal.IdealSubset.At(upperIntegers, power)))
					productNonzero := b.Have(
						"and not zero",
						"(x - x * d * c) * d ≠ E.zero",
						ByArith(dNonzero, differenceNonzero, operations))
					productBound := b.Have(
						"so, lying in Wʳ, it has order at least r at W",
						"r ≤ nf_order(E, W, (x - x * d * c) * d)",
						By(
							tower,
							upper,
							productIntegral,
							differenceInPower,
							productNonzero,
							PrimePowerMembership.At(E, W, r, b.TermAs[Complex]("(x - x * d * c) * d"))))
					b.Show(
						"so the difference has order at least r at W",
						ByArith(productBound, productOrder, dOrder))
				})
		})
		return ctx.Theorem(headline, func(
			a *Argument,
			F, E *Expr[FieldOps[Complex]],
			P *Expr[Set[Complex]],
			r *Expr[Nat],
			x *Expr[Complex],
			extension, prime, local Fact,
		) {
			baseIntegers := a.TermAs[Set[Complex]]("nf_integers(F).carrier")
			inE := a.Have(
				"x lies in E, and x · d is integral for an integer d of F off P",
				"x ∈ E.carrier ∧ (∃d:complex. d ∈ nf_integers(F).carrier ∧ d ∉ P ∧ x * d ∈ nf_integers(E).carrier)",
				BySets(local, NfLocalizedDef.At(F, E, P)))
			d, cleared := a.ObtainAs[Complex](
				"take such a d",
				"∃d:complex. d ∈ nf_integers(F).carrier ∧ d ∉ P ∧ x * d ∈ nf_integers(E).carrier",
				By(inE),
				Named("d"))
			tower := a.Have(
				"F is a subfield of E, and the integers of F lie in those of E",
				"nf_host(F) ∧ "+
					"nf_host(E) ∧ "+
					"F.carrier ⊆ E.carrier ∧ "+
					"F = restrict_field(E, F.carrier) ∧ "+
					"field_ring(F) = restrict_ring(field_ring(E), F.carrier) ∧ "+
					"subfield(E, F.carrier) ∧ "+
					"integer_image(field_ring(F)) = integer_image(field_ring(E)) ∧ "+
					"nf_integers(F).carrier ⊆ nf_integers(E).carrier ∧ "+
					"subring(field_ring(E), nf_integers(F).carrier)",
				By(extension, ExtensionSubfield.At(F, E)))
			baseData := a.Have(
				"the integers of F are a commutative subring of F",
				"number_field(F) ∧ "+
					"field_on(F) ∧ "+
					"nf_integers(F) = restrict_ring(field_ring(F), nf_integers(F).carrier) ∧ "+
					"subring(field_ring(F), nf_integers(F).carrier) ∧ "+
					"fraction_field_carrier(field_ring(F), nf_integers(F).carrier) ∧ "+
					"comm_ring_on(nf_integers(F))",
				By(tower, IntegersSubring.At(F), IntegersFractionField.At(F), IntegersCommRing.At(F)))
			baseOperations := a.Have(
				"F computes with ℂ's operations",
				"F = restrict_field(complex_field_ops, F.carrier) ∧ "+
					"F.mul = complex_mul ∧ "+
					"F.inv = complex_inv ∧ "+
					"F.zero = complex_of_real(&0) ∧ "+
					"F.one = complex_of_real(&1) ∧ "+
					"F.sub = complex_sub ∧ "+
					"F.add = complex_add ∧ "+
					"field_ring(F) = restrict_ring(complex_ring, F.carrier) ∧ "+
					"nf_integers(F) = restrict_ring(complex_ring, nf_integers(F).carrier) ∧ "+
					"field_ring(F).carrier = F.carrier ∧ "+
					"field_ring(F).zero = F.zero ∧ "+
					"field_ring(F).mul = F.mul",
				By(tower, HostOperations.At(F), HostRestriction.At(F), HostRingOperations.At(F)))
			basePrime := a.Have(
				"P is a maximal ideal of the integers of F",
				"prime_ideal(nf_integers(F), P) ∧ "+
					"ring_ideal(nf_integers(F), P) ∧ "+
					"maximal_ideal(nf_integers(F), P) ∧ "+
					"P ≠ {F.zero} ∧ "+
					"invertible_fractional(field_ring(F), nf_integers(F).carrier, P) ∧ "+
					"P ⊆ nf_integers(F).carrier",
				By(tower, prime, NonzeroPrimeIdeal.At(F, P)))
			c, z, inverse := a.Obtain2As[Complex, Complex](
				"d, off the maximal P, is a unit modulo Pʳ: d · c + z = 1 with c an integer and z in Pʳ",
				"∃c z:complex. "+
					"    c ∈ nf_integers(F).carrier ∧ "+
					"    z ∈ "+
					"    monoid_pow(fractional_mul(field_ring(F), nf_integers(F).carrier), "+
					"        nf_integers(F).carrier, "+
					"        P, "+
					"        r) ∧ "+
					"    F.add(F.mul(d, c), z) = F.one",
				By(
					baseData,
					basePrime,
					cleared,
					baseOperations,
					subring_localization.UnitModuloMaximalPowers.At(F, baseIntegers, P, d, r)),
				Named("c", "z"))
			congruence := a.Have(
				"d · c + z = 1 in ℂ",
				"d * c + z = complex_of_real(&1)",
				By(Normalized, baseOperations, inverse))
			zInPower := a.Have(
				"z lies in the ideal power Pʳ",
				"z ∈ ideal_pow(nf_integers(F), P, r)",
				By(
					baseData,
					basePrime,
					inverse,
					ideal_factorization.IntegralPowAsFractional.At(F, baseIntegers, P, r)))
			multiplication := a.Have(
				"the integers of E multiply as ℂ does",
				"nf_integers(E).mul = complex_mul",
				By(tower, IntegerRingProjections.At(E), HostComplexOperations.At(E)))
			cIntegral := a.Have(
				"c is an integer of E",
				"c ∈ nf_integers(E).carrier",
				BySets(tower, inverse))
			upperData := a.Have(
				"the integers of E form a commutative ring",
				"comm_ring_on(nf_integers(E))",
				By(tower, IntegersCommRing.At(E)))
			integral := a.Have(
				"so x · d · c is an integer of E",
				"x * d * c ∈ nf_integers(E).carrier",
				By(
					Normalized,
					upperData,
					cleared,
					cIntegral,
					multiplication,
					comm_ring.MulIn.At(a.TermAs[RingOps[Complex]]("nf_integers(E)"), a.TermAs[Complex]("x * d"), c)))
			nearby := a.Have(
				"at every prime W above P it approximates x to order r",
				"∀W:set(complex). W ∈ nf_fibre(F, E, P) ⇒ x = x * d * c ∨ &r ≤ nf_order(E, W, x - x * d * c)",
				Derive(func(b *Argument) {
					W := b.FixAs[Set[Complex]]("W")
					above := b.Assume()
					b.Show(
						"by the estimate at one prime above P",
						By(
							extension,
							prime,
							above,
							inE,
							cleared,
							inverse,
							zInPower,
							congruence,
							At(atPrimeAbove, F, E, P, W, r, x, d, c, z)))
				}))
			a.Take(a.TermAs[Complex]("x * d * c"))
			a.Show(
				"so x · d · c is the integer sought",
				By(integral, nearby))
		})
	}),
})}

// LocalizedIntegerModule — at a nonzero prime P of F, below an extension E: P has a
// uniformizer, and the localization of the integers of F at P, the elements of F of
// nonnegative order, is a discrete valuation ring; over it the integers of E
// localized at P are free of rank [E:F]; integers of E approximate them to any order
// at the primes above P; and membership in the powers of P𝒪_E is read off the orders
// at those primes.
var LocalizedIntegerModule = localizedIntegerModuleThm{family.Add(registry.ProofEntry{
	Name: "LocalizedIntegerModule",
	Key:  "prop_cc2c8c1dd58d7e38",
	Reading: "At a nonzero finite prime v, the localized base ring is a discrete " +
		"valuation ring. The localized upper integers form a free module of rank [E:F] " +
		"over it. Upper integers approximate them to any order at the primes above v, and " +
		"the orders at those primes decide membership in the powers of the extended prime.",
	Build: family.Theorem(Statement{
		Binders: "∀F E:field_ops(complex). ∀P:set(complex).",
		Hypotheses: []string{
			"nf_extension(F, E)",
			"nf_prime(F, P)",
		},
		Conclusion: "(∃t:complex. " +
			"    t ∈ P ∧ " +
			"    nf_order(F, P, t) = int_of_num(1) ∧ " +
			"    (∀x:complex. " +
			"        x ∈ F.carrier ⇒ " +
			"        (x ∈ nf_localized(F, F, P) ⇔ x = &0 ∨ int_of_num(0) ≤ nf_order(F, P, x)))) ∧ " +
			"(∃b:(num → complex). " +
			"    indexed_module_basis(«O», «M», extension_degree(E, F.carrier, E.carrier), b)) ∧ " +
			"(∀r:num. ∀x:complex. " +
			"    x ∈ nf_localized(F, E, P) ⇒ " +
			"    ∃a:complex. " +
			"        a ∈ nf_integers(E).carrier ∧ " +
			"        (∀W:set(complex). " +
			"            W ∈ nf_fibre(F, E, P) ⇒ x = a ∨ int_of_num(r) ≤ nf_order(E, W, x - a))) ∧ " +
			"(∀r:num. ∀x:complex. " +
			"    x ∈ nf_integers(E).carrier ⇒ " +
			"    (x ∈ ideal_pow(nf_integers(E), ideal_span(nf_integers(E), P), r) ⇔ " +
			"        ∀W:set(complex). " +
			"            W ∈ nf_fibre(F, E, P) ⇒ " +
			"            x = &0 ∨ int_of_num(r * nf_rel_e(F, E, P, W)) ≤ nf_order(E, W, x))) ∧ " +
			"(local_ring_on(«O») ∧ " +
			"    principal_ideal_domain(«O») ∧ " +
			"    ¬field_on(restrict_field(complex_field_ops, nf_localized(F, F, P))))",
		Abbrev: Abbrev{
			{Name: "O", Text: "restrict_ring(complex_ring, nf_localized(F, F, P))"},
			{Name: "M", Text: "restrict_module(regular_module(complex_ring), nf_localized(F, E, P))"},
		},
	}, func(a *Argument, F, E *Expr[FieldOps[Complex]], P *Expr[Set[Complex]], extension, prime Fact) {
		hosts := a.Have(
			"F and E are hosts",
			"nf_host(F) ∧ nf_host(E)",
			By(extension, NfExtensionDef.At(F, E)))
		zero := a.Have(
			"F has zero 0",
			"F.zero = &0",
			By(hosts, HostComplexOperations.At(F)))
		t, uniformizer := a.ObtainAs[Complex](
			"take a uniformizer t at P",
			"∃t:complex. t ∈ P ∧ t ≠ F.zero ∧ nf_order(F, P, t) = 1",
			By(hosts, prime, PrimeUniformizer.At(F, P)),
			Named("t"))
		byOrder := a.Have(
			"an element of F lies in the localization exactly when it is zero or of nonnegative order",
			"∀x:complex. x ∈ F.carrier ⇒ (x ∈ nf_localized(F, F, P) ⇔ x = &0 ∨ 0 ≤ nf_order(F, P, x))",
			Derive(func(b *Argument) {
				x := b.FixAs[Complex]("x")
				inF := b.Assume()
				b.Show(
					"by the order test of the localization",
					By(Normalized, hosts, prime, zero, inF, LocalizationByOrder.At(F, P, x)))
			}))
		uniformized := a.Have(
			"so P has a uniformizer, and the localization is the elements of nonnegative order",
			"∃t:complex. "+
				"    t ∈ P ∧ "+
				"    nf_order(F, P, t) = 1 ∧ "+
				"    (∀x:complex. x ∈ F.carrier ⇒ (x ∈ nf_localized(F, F, P) ⇔ x = &0 ∨ 0 ≤ nf_order(F, P, x)))",
			Derive(func(b *Argument) {
				b.Take(t)
				b.Show(
					"t has order one",
					By(uniformizer, byOrder))
			}))
		a.Show(
			"the free module, the approximation, the membership test and "+
				"the discrete valuation ring, each a theorem of the chapter",
			By(
				extension,
				prime,
				hosts,
				uniformized,
				LocalizedIntegersFree.At(F, E, P),
				At(LocalizedApproximation, F, E, P),
				At(ExtendedPrimePowerMembership, F, E, P),
				LocalizationLocalRing.At(F, P),
				LocalizationPrincipalIdealDomain.At(F, P),
				LocalizationNotField.At(F, P)))
	}),
})}
