package valuation_tilt

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/algebraic_closure"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_places/number_field_places"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/quotient_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_ideal"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_field"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_prime"
	"github.com/euc-ai/xugo/library/proofs/real/rational"
	"github.com/euc-ai/xugo/library/proofs/real/real_int"
	"github.com/euc-ai/xugo/library/proofs/real/real_pow"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/registry"
)

// PlaceValuePower — the value of a power of a nonzero algebraic number x is
// the exponent times the value of x. The powers of x are nonzero algebraic
// numbers, the algebraic numbers being a ring, and the value is additive on
// products of those: by induction, x⁰ = 1 = x · x⁰ has value zero and
// x^(n+1) = x · xⁿ has value v(x) + n·v(x).
var PlaceValuePower = placeValuePowerThm{family.Add(registry.ProofEntry{
	Name: "PlaceValuePower",
	Key:  "prop_b19bcd2df26ec92",
	Build: family.Theorem(Statement{
		Binders: "∀p:num. ∀O:set(complex). ∀x:complex. ∀n:num.",
		Hypotheses: []string{
			"algebraic_valuation_ring(p, O)",
			"x ∈ algebraic_numbers",
			"x ≠ &0",
		},
		Conclusion: "place_value(p, O, monoid_pow(complex_mul, &1, x, n)) = &n * place_value(p, O, x)",
	},
		func(
			a *Argument,
			p *Expr[Nat],
			O *Expr[Set[Complex]],
			x *Expr[Complex],
			valuation, algebraic, nonzero Fact,
		) {
			ring := a.Have(
				"the algebraic numbers form a ring under the operations of ℂ",
				"comm_ring_on(restrict_ring(complex_ring, algebraic_numbers))",
				By(AlgebraicNumbersRing))
			powers := a.Have(
				"every power of x is a nonzero algebraic number",
				"∀k:num. "+
					"    monoid_pow(complex_mul, &1, x, k) ∈ algebraic_numbers ∧ "+
					"    monoid_pow(complex_mul, &1, x, k) ≠ &0",
				ByArith(comm_monoid.PowIn.Read(comm_ring.MulMonoidOn.Read(ring)), algebraic, nonzero))
			n := a.Binder("n")
			a.Induct(n)
			a.Base(
				"x⁰ is 1, which is x · x⁰, so its value is zero",
				ByArith(
					nonzero,
					powers.At(a.TermAs[Nat]("0")),
					valuation,
					algebraic,
					AlgebraicValuationLaws.At(p, O, x, a.TermAs[Complex]("monoid_pow(complex_mul, &1, x, 0)"))))
			a.Step(
				"x^(n+1) is x · xⁿ, of value v(x) + n·v(x)",
				func(b *Argument, ih Fact) {
					b.Show(
						"the value is additive on the product of x and xⁿ",
						ByArith(
							nonzero,
							powers.At(n),
							ih,
							valuation,
							algebraic,
							AlgebraicValuationLaws.At(p, O, x, b.TermAs[Complex]("monoid_pow(complex_mul, &1, x, n)")),
							comm_monoid.MonoidPowDef))
				})
		}),
})}

// AlgebraicValuationGroup — the values of the nonzero algebraic numbers at a
// valuation ring above p are exactly the rational multiples of log p. A
// nonzero algebraic x lies in a number field K, where its value is its order
// at the prime P that O cuts out over the ramification index of P, times
// log p (PlaceValueOrder). Conversely a rational r is m/d with m = ±k and
// d > 0. A d-th root w of p^k among the algebraic numbers, which are
// algebraically closed, has d·v(w) = v(p^k) = k·log p, and its inverse has
// the opposite value.
var AlgebraicValuationGroup = algebraicValuationGroupThm{family.Add(registry.ProofEntry{
	Name: "AlgebraicValuationGroup",
	Key:  "prop_ff9e52a7c2220850",
	Reading: "The values of the nonzero algebraic numbers at a " +
		"valuation ring above p are exactly the rational multiples of log p.",
	Build: family.Theorem(Statement{
		Binders: "∀p:num. ∀O:set(complex).",
		Hypotheses: []string{
			"algebraic_valuation_ring(p, O)",
		},
		Conclusion: "{place_value(p, O, x) | x:complex | x ∈ algebraic_numbers ∧ x ≠ &0} = " +
			"{r * log(&p) | r:real | rational(r)}",
	},
		func(a *Argument, p *Expr[Nat], O *Expr[Set[Complex]], valuation Fact) {
			prime := readValuationRingDef(a, valuation).prime
			hosts := a.Conjuncts(
				AlgebraicNumbersGaloisHost,
				"every number field inside ℂ consists of algebraic numbers",
				"finitely many algebraic numbers lie in a number field Galois over ℚ")[1]
			values := a.Have(
				"the value of a nonzero algebraic number is a rational multiple of log p",
				Statement{
					Binders: "∀x:complex.",
					Hypotheses: []string{
						"x ∈ algebraic_numbers",
						"x ≠ &0",
					},
					Conclusion: "∃r:real. rational(r) ∧ place_value(p, O, x) = r * log(&p)",
				},
				Derive(func(b *Argument) {
					x := b.FixAs[Complex]("x")
					given := b.Conjuncts(
						b.Assume(),
						"x is an algebraic number",
						"x is not zero")
					K, level := b.ObtainAs[FieldOps[Complex]](
						"x lies in a number field K Galois over ℚ",
						"∃K:field_ops(complex). nf_galois(K) ∧ {x} ⊆ K.carrier",
						By(
							given[0],
							finite_set.FiniteSing.At(x),
							set_order.SingSubset.At(b.TermAs[Set[Complex]]("algebraic_numbers"), x),
							hosts.At(b.TermAs[Set[Complex]]("{x}"))))
					hosted := b.Conjuncts(
						b.Have(
							"K is a number field holding x",
							"nf_host(K) ∧ x ∈ K.carrier",
							BySets(level, number_field_places.NfGaloisDef.At(K))),
						"K is a number field",
						"holding x")
					order := b.TermAs[Int]("nf_order(K, place_prime(O, K), x)")
					index := b.TermAs[Nat]("nf_e(K, place_prime(O, K))")
					orderReal := b.TermAs[Real]("real_of_int(nf_order(K, place_prime(O, K), x))")
					ratio := b.TermAs[Real](
						"real_of_int(nf_order(K, place_prime(O, K), x)) / &nf_e(K, place_prime(O, K))")
					isRational := b.Have(
						"the order of x at the prime P that O cuts out on K over the "+
							"ramification index of P is a quotient of integers, so rational",
						"rational(real_of_int(nf_order(K, place_prime(O, K), x)) / &nf_e(K, place_prime(O, K)))",
						By(
							rational.RationalDiv.At(orderReal, b.TermAs[Real]("&nf_e(K, place_prime(O, K))")),
							rational.IntegerRational.At(orderReal),
							real_int.RepresentativeIsInteger.At(order),
							rational.OfNumRational.At(index)))
					b.Take(ratio)
					b.Show(
						"the value of x is that ratio times log p",
						By(isRational, valuation, hosted[0], hosted[1], given[1], At(PlaceValueOrder, p, O, K, x)))
				}))
			algebraicField := a.TermAs[FieldOps[Complex]](
				"restrict_field(complex_field_ops, algebraic_numbers)")
			ring := a.Have(
				"the algebraic numbers form a ring under the operations of ℂ",
				"comm_ring_on(restrict_ring(complex_ring, algebraic_numbers))",
				By(AlgebraicNumbersRing))
			primeAlgebraic := a.Have(
				"which holds the natural number p",
				"complex_of_real(&p) ∈ algebraic_numbers",
				By(ring, At(complex_field.ComplexSubringNaturals, a.TermAs[Set[Complex]]("algebraic_numbers"), p)))
			roots := a.Have(
				"for every k and every positive d, (k/d)·log p is the value of a nonzero algebraic number",
				Statement{
					Binders: "∀k d:num.",
					Hypotheses: []string{
						"0 < d",
					},
					Conclusion: "∃w:complex. w ∈ algebraic_numbers ∧ w ≠ &0 ∧ place_value(p, O, w) = &k / &d * log(&p)",
				},
				Derive(func(b *Argument) {
					k := b.FixAs[Nat]("k")
					d := b.FixAs[Nat]("d")
					positive := b.Assume()
					primeC := b.TermAs[Complex]("complex_of_real(&p)")
					power := b.Have(
						"p^k is a nonzero algebraic number",
						"monoid_pow(complex_mul, &1, complex_of_real(&p), k) ∈ algebraic_numbers ∧ "+
							"monoid_pow(complex_mul, &1, complex_of_real(&p), k) ≠ &0",
						ByArith(
							At(comm_monoid.PowIn.Read(comm_ring.MulMonoidOn.Read(ring)), primeC, k),
							primeAlgebraic,
							prime,
							nat_prime.PrimeAtLeastTwo.At(p)))
					w, root := b.ObtainAs[Complex](
						"so p^k has a d-th root w among the algebraic numbers, an algebraically closed field",
						"∃w:complex. "+
							"    w ∈ algebraic_numbers ∧ "+
							"    w ≠ &0 ∧ "+
							"    monoid_pow(complex_mul, &1, w, d) = monoid_pow(complex_mul, &1, complex_of_real(&p), k)",
						By(
							positive,
							power,
							AlgebraicNumbersField,
							AlgebraicNumbersAlgebraicallyClosed,
							algebraic_closure.NthRootInClosedField.At(
								algebraicField,
								b.TermAs[Complex]("monoid_pow(complex_mul, &1, complex_of_real(&p), k)"),
								d),
							field.RestrictFieldDef))
					parts := b.Conjuncts(
						root,
						"w is an algebraic number",
						"w is not zero",
						"w is a d-th root of p^k")
					scaled := b.Have(
						"d·v(w) is the value of w^d = p^k, which is k·v(p) = k·log p",
						"&d * place_value(p, O, w) = &k * log(&p)",
						ByArith(
							parts[0],
							parts[1],
							parts[2],
							valuation,
							primeAlgebraic,
							prime,
							nat_prime.PrimeAtLeastTwo.At(p),
							At(PlaceValuePower, p, O, w, d),
							At(PlaceValuePower, p, O, primeC, k),
							AlgebraicValuationLaws.At(p, O, w, w)))
					b.Take(w)
					b.Show(
						"so v(w) is (k/d)·log p, d being positive",
						ByArith(parts[0], parts[1], positive, scaled))
				}))
			multiples := a.Have(
				"every rational multiple of log p is the value of a nonzero algebraic number",
				Statement{
					Binders: "∀r:real.",
					Hypotheses: []string{
						"rational(r)",
					},
					Conclusion: "∃x:complex. x ∈ algebraic_numbers ∧ x ≠ &0 ∧ place_value(p, O, x) = r * log(&p)",
				},
				Derive(func(b *Argument) {
					r := b.FixAs[Real]("r")
					isRational := b.Assume()
					m, d, fraction := b.Unpack2As[Int, Nat](
						GroupPremises(isRational, rational.RationalIntegerFraction.At(r)),
						"m",
						"d")
					quotient := b.Conjuncts(
						fraction,
						"d is positive",
						"r is m/d")
					k, sign := b.UnpackAs[Nat](real_int.RepresentativeIsPlusMinusNat.At(m), "k")
					w, root := b.UnpackAs[Complex](GroupPremises(quotient[0], roots.At(k, d)), "w")
					parts := b.Conjuncts(
						root,
						"w is an algebraic number",
						"w is not zero",
						"of value (k/d)·log p")
					b.Show(
						"the number is w or its inverse, as m is k or −k",
						sign.SplitDisj(
							LeftHolds(
								"m is k: w has value (k/d)·log p = r·log p",
								Given(func(c *Argument, plus Fact) {
									c.Take(w)
									c.Show(
										"its value (k/d)·log p is r·log p, r being m/d = k/d",
										ByArith(parts[0], parts[1], parts[2], quotient[1], plus))
								})),
							RightHolds(
								"m is −k: the inverse of w has value −(k/d)·log p = r·log p",
								Given(func(c *Argument, minus Fact) {
									inverse := c.TermAs[Complex]("complex_inv(w)")
									inverseAlgebraic := c.Have(
										"the inverse of w is an algebraic number",
										"complex_inv(w) ∈ algebraic_numbers",
										By(parts[0], AlgebraicNumbersField, field.InvIn.At(algebraicField, w), field.RestrictFieldDef))
									opposite := c.Have(
										"w · w⁻¹ is 1 = w⁰, of value zero, so w⁻¹ has the value opposite to that of w",
										"place_value(p, O, complex_inv(w)) = -place_value(p, O, w)",
										ByArith(
											parts[1],
											valuation,
											parts[0],
											inverseAlgebraic,
											At(PlaceValuePower, p, O, w, c.TermAs[Nat]("0")),
											AlgebraicValuationLaws.At(p, O, w, inverse)))
									c.Take(inverse)
									c.Show(
										"its value −(k/d)·log p is r·log p, r being m/d = −k/d",
										ByArith(parts[1], parts[2], quotient[1], minus, opposite, inverseAlgebraic))
								})),
						))
				}))
			a.Show(
				"so the values of the nonzero algebraic numbers and the rational multiples of log p are one set",
				BySets(values, multiples))
		}),
})}

// AlgebraicValuationPrimePower — the L-th power of p lies in a valuation ring O
// of the algebraic numbers above p, is not zero, and has value L log p. O is
// a ring under the operations of ℂ, so it holds the natural numbers
// (ComplexSubringNaturals), and p^L is one of them. It is the L-th power in
// ℂ of the nonzero algebraic number p, whose value is log p, so its value is
// L log p (PlaceValuePower).
var AlgebraicValuationPrimePower = algebraicValuationPrimePowerThm{family.Add(registry.ProofEntry{
	Name: "AlgebraicValuationPrimePower",
	Key:  "prop_28b9d6c94922c11e",
	Build: family.Theorem(Statement{
		Binders: "∀p:num. ∀O:set(complex). ∀L:num.",
		Hypotheses: []string{
			"algebraic_valuation_ring(p, O)",
		},
		Conclusion: "complex_of_real(&p ^ L) ∈ O ∧ " +
			"complex_of_real(&p ^ L) ≠ &0 ∧ " +
			"place_value(p, O, complex_of_real(&p ^ L)) = &L * log(&p)",
	},
		func(a *Argument, p *Expr[Nat], O *Expr[Set[Complex]], L *Expr[Nat], valuation Fact) {
			clauses := readValuationRingDef(a, valuation)
			algebraic := a.Have(
				"O lies in the algebraic numbers",
				"O ⊆ algebraic_numbers",
				By(clauses.subring, clauses.total, AlgebraicValuationIntegrallyClosed.At(O)))
			ringO := a.Conjuncts(
				GroupPremises(clauses.subring, clauses.total, PlaceIdealPrime.At(O)),
				"O is a commutative ring under the operations of ℂ",
				"place_ideal(O) is a prime ideal of O")[0]
			naturals := a.Have(
				"every natural number, a sum of ones, lies in the ring O",
				"∀n:num. complex_of_real(&n) ∈ O",
				By(ringO, At(complex_field.ComplexSubringNaturals, O)))
			pNonzero := a.Have(
				"p is not zero",
				"complex_of_real(&p) ≠ &0",
				ByArith(clauses.prime, nat_prime.PrimeAtLeastTwo.At(p)))
			pAlgebraic := a.Have(
				"p is an algebraic number",
				"complex_of_real(&p) ∈ algebraic_numbers",
				BySets(naturals.At(p), algebraic))
			primeC := a.TermAs[Complex]("complex_of_real(&p)")
			a.Show(
				"p^L is a natural number and the L-th power in ℂ of the nonzero p, whose value is log p",
				ByArith(
					valuation,
					pAlgebraic,
					pNonzero,
					naturals.At(a.TermAs[Nat]("p ^ L")),
					real_pow.OfNumPow.At(p, L),
					complex_field.OfRealPow.At(a.TermAs[Real]("&p"), L),
					At(PlaceValuePower, p, O, primeC, L),
					AlgebraicValuationLaws.At(p, O, primeC, primeC)))
		}),
})}

// AlgebraicValuationPowers — in a valuation ring O of the algebraic numbers
// above p, the multiples of p^L are zero and the elements of value at least
// L log p; they are the principal ideal of p^L, and the residue map onto the
// quotient by it is a surjective ring homomorphism vanishing exactly there.
// p^L lies in O with value L log p (AlgebraicValuationPrimePower), so a
// nonzero multiple p^L · y adds the nonnegative value of y to L log p, and a
// nonzero x of value at least L log p is p^L times x / p^L, an algebraic
// number of nonnegative value and so an element of O. The residue map is the
// projection onto the quotient ring, whose zero is the ideal itself.
var AlgebraicValuationPowers = algebraicValuationPowersThm{family.Add(registry.ProofEntry{
	Name: "AlgebraicValuationPowers",
	Key:  "prop_514d48b23565edf7",
	Reading: "The multiples of p^L in a valuation ring above p are zero and the elements of value at " +
		"least L log p. They form an ideal, the quotient by it is a commutative ring, and the residue " +
		"map onto the quotient is a surjective ring homomorphism that vanishes exactly on that ideal.",
	Build: family.Sections(Statement{
		Binders: "∀p:num. ∀O:set(complex). ∀L:num. ∀x:complex.",
		Hypotheses: []string{
			"algebraic_valuation_ring(p, O)",
			"x ∈ O",
		},
		Conclusion: "(x ∈ place_power(p, O, L) ⇔ x = &0 ∨ &L * log(&p) ≤ place_value(p, O, x)) ∧ " +
			"ring_ideal(restrict_ring(complex_ring, O), place_power(p, O, L)) ∧ " +
			"ring_homomorphism(restrict_ring(complex_ring, O), " +
			"    place_quotient(p, O, L), " +
			"    place_residue(p, O, L)) ∧ " +
			"image(place_residue(p, O, L), O) = place_quotient(p, O, L).carrier ∧ " +
			"(place_residue(p, O, L, x) = place_quotient(p, O, L).zero ⇔ x ∈ place_power(p, O, L))",
	},
		func(ctx *Script, headline string) *GoalStackNode {
			// The multiples of p^L in O, read through the value.
			multiples := ctx.Lemma(Statement{
				Binders: "∀p:num. ∀O:set(complex). ∀L:num. ∀x:complex.",
				Hypotheses: []string{
					"algebraic_valuation_ring(p, O)",
					"x ∈ O",
				},
				Conclusion: "x ∈ place_power(p, O, L) ⇔ x = &0 ∨ &L * log(&p) ≤ place_value(p, O, x)",
			},
				func(
					a *Argument,
					p *Expr[Nat],
					O *Expr[Set[Complex]],
					L *Expr[Nat],
					x *Expr[Complex],
					valuation, xIn Fact,
				) {
					clauses := readValuationRingDef(a, valuation)
					within := a.Conjuncts(
						GroupPremises(clauses.subring, clauses.total, AlgebraicValuationIntegrallyClosed.At(O)),
						"O lies in the algebraic numbers",
						"and is integrally closed in them")[0]
					power := a.Conjuncts(
						GroupPremises(valuation, At(AlgebraicValuationPrimePower, p, O, L)),
						"p^L lies in O",
						"p^L is not zero",
						"p^L has value L log p")
					c := a.TermAs[Complex]("complex_of_real(&p ^ L)")
					cAlgebraic := a.Have(
						"p^L is an algebraic number",
						"complex_of_real(&p ^ L) ∈ algebraic_numbers",
						BySets(power[0], within))
					a.Iff()
					a.Forward(
						"a multiple p^L · y with y in O is zero with y, and otherwise adds the value of y to L log p",
						func(b *Argument, multiple Fact) {
							y, form := b.UnpackAs[Complex](b.Unfolded(multiple, PlacePowerDef), "y")
							factor := b.Conjuncts(
								form,
								"y lies in O",
								"x = p^L · y")
							b.Cases(b.Term("y = &0"))
							b.When(
								"y = 0 makes x = 0",
								func(d *Argument, zero Fact) {
									d.Show(
										"x is zero",
										ByArith(zero, factor[1]))
								})
							b.Otherwise(
								"a nonzero y of O has nonnegative value, which the value of x adds to L log p",
								func(d *Argument, nonzero Fact) {
									yAlgebraic := d.Have(
										"y is an algebraic number",
										"y ∈ algebraic_numbers",
										BySets(factor[0], within))
									d.Show(
										"the value of x = p^L · y is L log p plus the nonnegative value of y",
										ByArith(
											nonzero,
											valuation,
											factor[0],
											factor[1],
											yAlgebraic,
											cAlgebraic,
											power[1],
											power[2],
											AlgebraicValuationLaws.At(p, O, c, y),
											AlgebraicValuationLaws.At(p, O, y, c)))
								})
						})
					a.Backward(
						"x is p^L times x / p^L, which lies in O when x is not zero",
						func(b *Argument, bound Fact) {
							b.Cases(b.Term("x = &0"))
							b.When(
								"x = 0 is p^L · x, a multiple of the element x of O",
								func(d *Argument, zero Fact) {
									d.Show(
										"x = p^L · x with x in O",
										BySets(
											xIn,
											d.Have(
												"x = p^L · x, both sides being zero",
												"x = complex_of_real(&p ^ L) * x",
												ByArith(zero)),
											PlacePowerDef.At(p, O, L)))
								})
							b.Otherwise(
								"x / p^L is a nonzero algebraic number of value v(x) − L log p ≥ 0, so an element of O",
								func(d *Argument, nonzero Fact) {
									q := d.TermAs[Complex]("x / complex_of_real(&p ^ L)")
									qAlgebraic := d.Have(
										"x / p^L is an algebraic number, the algebraic numbers being a field",
										"x / complex_of_real(&p ^ L) ∈ algebraic_numbers",
										By(
											xIn,
											within,
											power[0],
											AlgebraicNumbersField,
											field.DivIn.At(
												d.TermAs[FieldOps[Complex]]("restrict_field(complex_field_ops, algebraic_numbers)"),
												x,
												c),
											field.RestrictFieldDef,
											complex_field.ComplexFieldOpsDef,
											set_basic.SubsetDef))
									quotient := d.Have(
										"x / p^L is not zero, and p^L times it is x",
										"x / complex_of_real(&p ^ L) ≠ &0 ∧ x = complex_of_real(&p ^ L) * (x / complex_of_real(&p ^ L))",
										ByArith(nonzero, power[1]))
									qIn := d.Have(
										"x / p^L has value v(x) − L log p ≥ 0, so lies in O",
										"x / complex_of_real(&p ^ L) ∈ O",
										ByArith(
											nonzero,
											valuation,
											cAlgebraic,
											qAlgebraic,
											quotient,
											power[1],
											power[2],
											bound,
											AlgebraicValuationLaws.At(p, O, c, q),
											AlgebraicValuationLaws.At(p, O, q, c)))
									d.Show(
										"x = p^L · (x / p^L) is a multiple of p^L",
										BySets(qIn, quotient, PlacePowerDef.At(p, O, L)))
								})
						})
				})
			return ctx.Theorem(headline, func(
				a *Argument,
				p *Expr[Nat],
				O *Expr[Set[Complex]],
				L *Expr[Nat],
				x *Expr[Complex],
				valuation, xIn Fact,
			) {
				clauses := readValuationRingDef(a, valuation)
				ringO := a.Conjuncts(
					GroupPremises(clauses.subring, clauses.total, PlaceIdealPrime.At(O)),
					"O is a commutative ring under the operations of ℂ",
					"place_ideal(O) is a prime ideal of O")[0]
				power := a.Conjuncts(
					GroupPremises(valuation, At(AlgebraicValuationPrimePower, p, O, L)),
					"p^L lies in O",
					"p^L is not zero",
					"p^L has value L log p")
				ringOps := a.TermAs[module_record.RingOps[Complex]]("restrict_ring(complex_ring, O)")
				multiplesSet := a.TermAs[Set[Complex]]("place_power(p, O, L)")
				principal := a.Have(
					"the multiples of p^L are the ideal it generates in O",
					"place_power(p, O, L) = ideal_span(restrict_ring(complex_ring, O), {complex_of_real(&p ^ L)})",
					BySets(
						a.Have(
							"the ideal generated by p^L consists of the r · p^L with r in O",
							"ideal_span(restrict_ring(complex_ring, O), {complex_of_real(&p ^ L)}) = "+
								"{q:complex | ∃r:complex. r ∈ O ∧ q = r * complex_of_real(&p ^ L)}",
							By(
								power[0],
								At(ring_ideal.PrincipalIdealMultiples.Read(ringO), a.TermAs[Complex]("complex_of_real(&p ^ L)")),
								module_record.RestrictRingDef)),
						PlacePowerDef.At(p, O, L),
						comm_ring.MulComm.Read(complex_field.CommRing)))
				ideal := a.Have(
					"the multiples of p^L form an ideal of O",
					"ring_ideal(restrict_ring(complex_ring, O), place_power(p, O, L))",
					By(
						principal,
						power[0],
						ring_ideal.SpanIdeal.Read(ringO).At(a.TermAs[Set[Complex]]("{complex_of_real(&p ^ L)}")),
						module_record.RestrictRingDef,
						set_order.SingSubset))
				byValue := a.Have(
					"the multiples of p^L are zero and the elements of value at least L log p",
					"x ∈ place_power(p, O, L) ⇔ x = &0 ∨ &L * log(&p) ≤ place_value(p, O, x)",
					By(valuation, xIn, At(multiples, p, O, L, x)))
				projection := a.Have(
					"the residue map is the projection onto the quotient by that ideal, a surjective ring homomorphism",
					"ring_homomorphism(restrict_ring(complex_ring, O), "+
						"    place_quotient(p, O, L), "+
						"    place_residue(p, O, L)) ∧ "+
						"image(place_residue(p, O, L), O) = place_quotient(p, O, L).carrier",
					By(
						ringO,
						ideal,
						quotient_ring.IdealQuotientProjection.At(ringOps, multiplesSet),
						PlaceQuotientDef,
						PlaceResidueDef,
						module_record.RestrictRingDef))
				kernel := a.Have(
					"the zero of the quotient is the ideal, and the coset of x is the ideal exactly when x lies in it",
					"place_residue(p, O, L, x) = place_quotient(p, O, L).zero ⇔ x ∈ place_power(p, O, L)",
					By(
						ringO,
						ideal,
						xIn,
						quotient_ring.IdealQuotientProjectionDef.At(ringOps, multiplesSet, x),
						quotient_ring.CosetEqIdealIff.At(ringOps, multiplesSet, x),
						PlaceQuotientDef,
						PlaceResidueDef,
						quotient_ring.IdealQuotientRingDef,
						module_record.RestrictRingDef))
				a.Show(
					"the multiples of p^L by their value, the ideal they "+
						"form, and the residue map with its image and its zero",
					By(byValue, ideal, projection, kernel))
			})
		}),
})}
