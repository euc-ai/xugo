// local_price.go — a local price at a finite place of a number field is a
// tensor functional of the field, and so jointly convex under motion.

package tensor_functional

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_places/number_field_places"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_places/relative_primes"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/ultrametric_log_abs"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/relations/closure"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/set_algebra"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/proofs/vector/euclidean"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/index_placement"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/simultaneous_restriction"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_local_price"
	"github.com/euc-ai/xugo/library/registry"
)

// SimultaneousRestrictionAtPlace — at a finite place P of a number field K and a positive scale t,
// an integral restriction of one tensor to another for the valuation whose negative is
// t·log|·|_P is an integral restriction at P. It is a chain of site maps whose entries are zero or
// have t·log|·|_P at most zero (SimultaneousRestrictionOneIndex); such an entry is zero or, t being
// positive, has log|·|_P at most zero, so it lies in the localization of the integers at P, which is
// the ring the integral restrictions at P take their entries from.
var SimultaneousRestrictionAtPlace = simultaneousRestrictionAtPlaceThm{family.Add(registry.ProofEntry{
	Name: "SimultaneousRestrictionAtPlace",
	Key:  "prop_540e0785876437d0",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(complex). " +
			"∀P:set(complex). " +
			"∀t:real. " +
			"∀S:set(B). " +
			"∀T U:site_tensor(complex, B).",
		Hypotheses: []string{
			"nf_host(K)",
			"nf_prime(K, P)",
			"&0 < t",
			"simultaneous_restriction(K, λz:complex. t * nf_log_abs(K, P, z), S, {0}, λe:num. T, λe:num. U)",
		},
		Conclusion: "integral_restriction(K, P, S, T, U)",
		Abbrev: Abbrev{
			// One site map whose entries are zero or have t·log|·|_P at most zero, and one with
			// entries in the ring the integral restrictions at P take their entries from.
			{Name: "integralStep", Text: "λX Y:site_tensor(complex, B). " +
				"∃s:B. " +
				"∃L:set(num → num). " +
				"∃M:((num → num) → (num → num) → complex). " +
				"    s ∈ S ∧ " +
				"    finite(L) ∧ " +
				"    (∀u v:(num → num). " +
				"        M(u, v) ∈ {ξ:complex | ξ ∈ K.carrier ∧ (ξ = K.zero ∨ t * nf_log_abs(K, P, ξ) ≤ &0)}) ∧ " +
				"    X = site_map(field_ring(K), s, L, M, Y)"},
			{Name: "localStep", Text: "λX Y:site_tensor(complex, B). " +
				"∃s:B. " +
				"∃L:set(num → num). " +
				"∃M:((num → num) → (num → num) → complex). " +
				"    s ∈ S ∧ " +
				"    finite(L) ∧ " +
				"    (∀v u:(num → num). M(v, u) ∈ tensor_valuation_ring(K, P).carrier) ∧ " +
				"    X = site_map(field_ring(K), s, L, M, Y)"},
		},
	}, func(
		a *Argument,
		K *Expr[FieldOps[Complex]],
		P *Expr[Set[Complex]],
		t *Expr[Real],
		S *Expr[Set[B]],
		T, U *Expr[SiteTensor[Complex, B]],
		host, prime, positive, restricted Fact,
	) {
		localRing := a.Have(
			"the ring the integral restrictions at P take their "+
				"entries from is the localization of the integers at P",
			"tensor_valuation_ring(K, P).carrier = nf_localized(K, K, P)",
			By(
				host,
				relative_primes.LocalizationAtPrime.At(K, P),
				number_field_places.NfIntegersDef,
				tensor_local_price.TensorValuationRingDef,
				module_record.RestrictRingDef))
		integral := a.Have(
			"an entry of K that is zero or has t·log|·|_P at most zero lies in that ring",
			Statement{
				Binders: "∀x:complex.",
				Hypotheses: []string{
					"x ∈ K.carrier",
					"x = K.zero ∨ t * nf_log_abs(K, P, x) ≤ &0",
				},
				Conclusion: "x ∈ tensor_valuation_ring(K, P).carrier",
			},
			Derive(func(b *Argument) {
				x := b.FixAs[Complex]("x")
				given := b.Conjuncts(
					b.Assume(),
					"x lies in K",
					"x is zero or t·log|x|_P is at most zero")
				b.Cases(b.TermAs[Bool]("x = K.zero"))
				b.When(
					"zero lies in the localization at P",
					func(c *Argument, zero Fact) {
						c.Show(
							"the localization at P holds zero",
							By(
								Normalized,
								localRing,
								zero,
								host,
								prime,
								given[0],
								relative_primes.LocalizationByOrder.At(K, P, x)))
					})
				b.Otherwise(
					"a nonzero x has log|x|_P at most zero, t being positive",
					func(c *Argument, nonzero Fact) {
						atMostZero := c.Have(
							"log|x|_P is at most zero",
							"nf_log_abs(K, P, x) ≤ &0",
							ByArith(given[1], nonzero, positive))
						c.Show(
							"so x lies in the localization at P",
							By(
								Normalized,
								localRing,
								given[0],
								nonzero,
								atMostZero,
								host,
								prime,
								number_field_places.HostOperations.At(K),
								At(relative_primes.FiniteLogAbsLaws, K, P, x)))
					})
			}))
		weaker := a.Have(
			"so a site map with such entries is one with entries in that ring",
			"∀X Y:site_tensor(complex, B). «integralStep»(X, Y) ⇒ «localStep»(X, Y)",
			Derive(func(b *Argument) {
				b.FixAs[SiteTensor[Complex, B]]("X")
				b.FixAs[SiteTensor[Complex, B]]("Y")
				s, L, M, mapped := b.Unpack3As[B, Set[Fun[Nat, Nat]], Fun2[Fun[Nat, Nat], Fun[Nat, Nat], Complex]](
					b.Assume(), "s", "L", "M")
				b.Take(s)
				b.Take(L)
				b.Take(M)
				b.Show(
					"the site, the labels and the map are the same, and the entries lie in that ring",
					BySets(mapped, integral))
			}))
		a.Show(
			"U is a tensor on S over K, and the chain of such "+
				"site maps from U to T is one with entries in that ring",
			Unfold(tensor_local_price.IntegralRestrictionDef),
			By(
				restricted,
				weaker,
				simultaneous_restriction.SimultaneousRestrictionOneIndex.At(
					K,
					a.TermAs[Fun[Complex, Real]]("λz:complex. t * nf_log_abs(K, P, z)"),
					S,
					T,
					U),
				closure.ReflexiveTransitiveClosureMonotone.At(
					a.TermAs[Fun2[SiteTensor[Complex, B], SiteTensor[Complex, B], Bool]]("«integralStep»"),
					a.TermAs[Fun2[SiteTensor[Complex, B], SiteTensor[Complex, B], Bool]]("«localStep»"),
					T,
					U)))
	}),
})}

// LocalPriceFunctional — a local price at a finite place P of a number field K, at a positive
// scale t, is a tensor functional of K with t·log|·|_P the negative of the valuation. K takes its
// operations from the complex numbers, so over K the unit, the tensor product and the direct sum
// are those over ℂ for which the local price is stated. log|·|_P is the logarithm of an ultrametric
// absolute value on K, and so is its positive multiple t·log|·|_P. The scalar c is the unit tensor
// scaled by c, which p prices at t·log|c|_P, the unit costing nothing; and an integral restriction
// for t·log|·|_P is one at P.
var LocalPriceFunctional = localPriceFunctionalThm{family.Add(registry.ProofEntry{
	Name: "LocalPriceFunctional",
	Key:  "prop_6e69aefc3b92d4a3",
	Reading: "A local price at a finite place of a number field, at a " +
		"positive scale t, is a tensor functional of the field: the negative of " +
		"its valuation is t times the logarithm of the absolute value at the place.",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(complex). " +
			"∀P:set(complex). " +
			"∀t:real. " +
			"∀p:(site_tensor(complex, num → real) → real).",
		Hypotheses: []string{
			"nf_host(K)",
			"nf_prime(K, P)",
			"&0 < t",
			"local_price(K, P, t, p)",
		},
		Conclusion: "tensor_functional(K, λz:complex. t * nf_log_abs(K, P, z), p)",
	}, func(
		a *Argument,
		K *Expr[FieldOps[Complex]],
		P *Expr[Set[Complex]],
		t *Expr[Real],
		p *Arrow[SiteTensor[Complex, Fun[Nat, Real]], Real],
		host, prime, positive, local Fact,
	) {
		price := a.Conjuncts(
			a.Unfolded(local, tensor_local_price.LocalPriceDef),
			"p is zero at the unit tensor",
			"on a nonempty set of the plane p moves by t·log|z|_P when a nonzero "+
				"tensor is scaled by z, and is at least t·log of the place norm",
			"p adds on products, falls under integral restrictions and is the soft maximum on direct sums")
		ops := a.Conjuncts(
			a.Have(
				"K takes its zero, and its ring operations, from the complex numbers",
				"K.zero = &0 ∧ field_ring(K) = restrict_ring(complex_ring, K.carrier)",
				By(host, number_field_places.HostComplexArithmetic.At(K))),
			"the zero of K is 0",
			"K takes its ring operations from the complex numbers")
		zeroK, hostRing := ops[0], ops[1]
		isField := a.Have(
			"K is a field: the first clause of IntegersSubring",
			"field_on(K)",
			By(host, number_field_places.IntegersSubring.At(K)))
		ring := field.RingOn.Read(isField)
		placeValuation := a.Have(
			"log|·|_P is the logarithm of an ultrametric absolute value on K",
			"ultrametric_log_abs(K, λx:complex. nf_log_abs(K, P, x))",
			By(host, prime, number_field_places.NfLogAbsUltrametric.At(K, P)))
		F := a.TermAs[RingOps[Complex]]("field_ring(K)")
		plane := a.TermAs[Set[Fun[Nat, Real]]]("vec_plane")
		origin := a.TermAs[Fun[Nat, Real]]("λk:num. &0")
		site := a.TermAs[Set[Fun[Nat, Real]]]("{λk:num. &0}")
		unit := a.TermAs[SiteTensor[Complex, Fun[Nat, Real]]]("site_unit(complex_ring)")

		overComplex := a.Have(
			"the unit, the product and the direct sum read only the ring's "+
				"zero, one and multiplication, which K takes from the complex numbers",
			"site_unit⟨A:complex, B:num → real⟩(field_ring(K)) = site_unit(complex_ring) ∧ "+
				"(∀T U:site_tensor(complex, num → real). "+
				"    site_product(field_ring(K), T, U) = site_product(complex_ring, T, U)) ∧ "+
				"(∀S:set(num → real). ∀T U:site_tensor(complex, num → real). "+
				"    site_direct_sum(field_ring(K), S, T, U) = site_direct_sum(complex_ring, S, T, U))",
			Simp(
				Fwd(hostRing),
				Fwd(site_tensor.SiteUnitDef),
				Fwd(site_tensor.SiteProductDef),
				Fwd(site_tensor.SiteDirectSumDef),
				Fwd(module_record.RestrictRingDef)),
			Basic())
		originPlane := a.Have(
			"the origin is a point of the plane, a nonempty set of sites",
			"{λk:num. &0} ⊆ vec_plane ∧ {λk:num. &0} ≠ ∅",
			By(
				euclidean.OriginInPlane,
				set_order.SingSubset.At(plane, origin),
				set_algebra.InsertNotEmpty.At(a.TermAs[Set[Fun[Nat, Real]]]("∅"), origin)))
		unitOn := a.Have(
			"the unit tensor is a tensor at the origin over K, and it is nonzero since 1 ≠ 0 in K",
			"site_tensor_on(field_ring(K), {λk:num. &0}, site_unit(complex_ring)) ∧ "+
				"site_nonzero(field_ring(K), site_unit⟨A:complex, B:num → real⟩(complex_ring))",
			By(
				Normalized,
				overComplex,
				finite_set.FiniteSing.At(origin),
				site_tensor.UnitOn.Read(ring).At(site),
				At(site_tensor.UnitNonzero, F),
				field.OneNotZeroOn.Read(isField)))
		scaledUnit := a.Have(
			"the scalar c is the unit tensor scaled by c",
			"∀c:complex. "+
				"    site_scalar⟨A:complex, B:num → real⟩(field_ring(K), c) = "+
				"    modular_scale(c, site_unit(complex_ring))",
			Derive(func(b *Argument) {
				b.FixAs[Complex]("c")
				b.Show(
					"both carry the one label at every site, and the "+
						"coefficient c at the zero word and 0 at every other",
					Simp(
						Fwd(hostRing),
						Fwd(site_tensor.SiteScalarDef),
						Fwd(tensor_local_price.ModularScaleDef),
						Fwd(site_tensor.SiteUnitDef),
						Fwd(site_tensor.SiteLabelsDef),
						Fwd(site_tensor.SiteCoeffDef),
						Fwd(module_record.RestrictRingDef),
						Fwd(site_tensor.SiteTensorData.Inj)),
					SplitConj(
						Case(
							"the labels are the one label at every site",
							Refl()),
						Case(
							"the coefficients agree at every word",
							Funext(),
							Derive(func(d *Argument) {
								d.FixAs[Fun2[Fun[Nat, Real], Nat, Nat]]("y")
								d.Cases(d.TermAs[Bool]("∀s:num → real. ∀k:num. 0 = y(s, k)"))
								d.When(
									"at the zero word c times 1 is c",
									func(e *Argument, zero Fact) {
										e.Show(
											"both coefficients are c",
											ByArith(zero))
									})
								d.Otherwise(
									"at every other word c times 0 is 0",
									func(e *Argument, other Fact) {
										e.Show(
											"both coefficients are 0",
											Simp(Fwd(other)),
											ByArith())
									})
							}))))
			}))
		a.Show(
			"t·log|·|_P is the logarithm of an ultrametric absolute value "+
				"on the field K, and p has the laws of a tensor functional",
			TensorFunctional.Intro(
				Case(
					"t·log|·|_P is the log of an ultrametric absolute value on K, a positive multiple of log|·|_P",
					ByArith(positive, ultrametric_log_abs.LogAbsScale.Read(placeValuation).At(t))),
				Case(
					"p prices a nonzero scalar c at t·log|c|_P: it is the unit scaled by c, and the unit costs nothing",
					Derive(func(b *Argument) {
						c := b.FixAs[Complex]("c")
						given := b.Conjuncts(
							b.Assume(),
							"c lies in K",
							"c is not zero")
						b.Show(
							"the scaling law of p at the unit on the origin",
							ByArith(
								given[0],
								given[1],
								zeroK,
								price[0],
								price[1].At(site, unit),
								originPlane,
								unitOn,
								scaledUnit.At(c)))
					})),
				Case(
					"on a nonempty set S of the plane p adds on products, the product over K being that over ℂ",
					Derive(func(b *Argument) {
						S := b.FixAs[Set[Fun[Nat, Real]]]("S")
						T := b.FixAs[SiteTensor[Complex, Fun[Nat, Real]]]("T")
						U := b.FixAs[SiteTensor[Complex, Fun[Nat, Real]]]("U")
						tensors := b.Assume()
						b.Show(
							"the local price adds on products over ℂ",
							By(Normalized, tensors, overComplex, price[2].At(S, T, U)))
					})),
				Case(
					"an integral restriction for t·log|·|_P is one at P, under which p falls",
					Derive(func(b *Argument) {
						S := b.FixAs[Set[Fun[Nat, Real]]]("S")
						T := b.FixAs[SiteTensor[Complex, Fun[Nat, Real]]]("T")
						U := b.FixAs[SiteTensor[Complex, Fun[Nat, Real]]]("U")
						restricted := b.Assume()
						b.Show(
							"the local price falls under an integral restriction at P",
							By(
								restricted,
								price[2].At(S, T, U),
								host,
								prime,
								positive,
								At(SimultaneousRestrictionAtPlace, K, P, t, S, T, U)))
					})),
				Case(
					"on a direct sum p is the soft maximum at the width, the direct sum over K being that over ℂ",
					Derive(func(b *Argument) {
						S := b.FixAs[Set[Fun[Nat, Real]]]("S")
						T := b.FixAs[SiteTensor[Complex, Fun[Nat, Real]]]("T")
						U := b.FixAs[SiteTensor[Complex, Fun[Nat, Real]]]("U")
						tensors := b.Assume()
						b.Show(
							"the local price is the soft maximum on direct sums over ℂ",
							By(Normalized, tensors, overComplex, price[2].At(S, T, U)))
					}))))
	}),
})}

// LocalJointMotion — at a fixed nonzero tensor over a number field, a local price at a finite
// place is jointly convex in the sites of the legs, the site groups taken over the complex
// numbers: the local price is a tensor functional of the field, and the joint convexity of a
// tensor functional under motion is read at it. The field takes its ring operations from the
// complex numbers, and the nonzero test and the site groups read the ring only through its
// zero, so over the field's ring they are those over the complex numbers.
var LocalJointMotion = localJointMotionThm{family.Add(registry.ProofEntry{
	Name: "LocalJointMotion",
	Key:  "prop_64a5d5e0730ce023",
	Reading: "A local price at a finite place of a number field is jointly convex " +
		"under motion: moving every leg of a nonzero tensor the same fraction of the " +
		"way between two placements, the site groups taken over the complex numbers.",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(complex). " +
			"∀P:set(complex). " +
			"∀t:real. " +
			"∀p:(site_tensor(complex, num → real) → real). " +
			"∀I:set(num). " +
			"∀X:site_tensor(complex, num). " +
			"∀x y:(num → num → real). " +
			"∀a:real.",
		Hypotheses: []string{
			"nf_host(K)",
			"nf_prime(K, P)",
			"&0 < t",
			"local_price(K, P, t, p)",
			"site_tensor_on(field_ring(K), I, X)",
			"site_nonzero(complex_ring, X)",
			"&0 ≤ a",
			"a ≤ &1",
			"∀i:num. i ∈ I ⇒ vec⟨2⟩(real_of_num(0), x(i)) ∧ vec⟨2⟩(real_of_num(0), y(i))",
		},
		Conclusion: "p(site_group(complex_ring, X, λi:num. λj:num. (&1 - a) * x(i, j) + a * y(i, j))) ≤ " +
			"(&1 - a) * p(site_group(complex_ring, X, x)) + a * p(site_group(complex_ring, X, y))",
	}, func(
		arg *Argument,
		K *Expr[FieldOps[Complex]],
		P *Expr[Set[Complex]],
		t *Expr[Real],
		p *Arrow[SiteTensor[Complex, Fun[Nat, Real]], Real],
		I *Expr[Set[Nat]],
		X *Expr[SiteTensor[Complex, Nat]],
		x, y *Arrow2[Nat, Nat, Real],
		a *Expr[Real],
		host, prime, positive, local, onX, nonzero, aNonneg, aAtMostOne, legs Fact,
	) {
		functional := arg.Have(
			"the local price is a tensor functional of K, the negative of its valuation t·log|·|_P",
			"tensor_functional(K, λz:complex. t * nf_log_abs(K, P, z), p)",
			By(host, prime, positive, local, LocalPriceFunctional))
		hostRing := arg.Have(
			"K takes its ring operations from the complex numbers",
			"field_ring(K) = restrict_ring(complex_ring, K.carrier)",
			By(host, number_field_places.HostComplexArithmetic.At(K)))
		overComplex := arg.Have(
			"the nonzero test and the site groups read the ring only "+
				"through its zero, which K takes from the complex numbers",
			"(site_nonzero(field_ring(K), X) ⇔ site_nonzero(complex_ring, X)) ∧ "+
				"(∀z:num → num → real. site_group(field_ring(K), X, z) = site_group(complex_ring, X, z))",
			By(
				hostRing,
				module_record.RestrictRingDef,
				module_record.RingZeroDef,
				index_placement.SameZeroGroupNonzero.At[Complex, Nat, Fun[Nat, Real]](
					arg.TermAs[RingOps[Complex]]("field_ring(K)"),
					arg.TermAs[RingOps[Complex]]("complex_ring"))))
		arg.Show(
			"the joint convexity of the tensor functional, the legs of X "+
				"lying in the plane, for vec⟨2⟩(0, ·) is membership in the plane",
			By(
				TensorFunctionalConvexity.Read(functional).At(I, X, x, y, a),
				onX,
				nonzero,
				overComplex,
				legs,
				aNonneg,
				aAtMostOne))
	}),
})}
