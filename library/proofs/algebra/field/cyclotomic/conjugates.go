// conjugates.go — minimal polynomials over ℚ in a field of characteristic
// zero: the minimal polynomial of an algebraic integer has integer
// coefficients, and for an n-th root of unity ζ and a prime p not dividing
// n, ζ and ζᵖ have one minimal polynomial over ℚ (Dedekind's argument,
// reduction modulo p), and so, prime by prime, do ζ and ζᵏ for every k prime
// to n.

package cyclotomic

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/algebraic_closure"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/algebraic_element"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/finite_field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/rational_image"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/roots_of_unity"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/int_lattice"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/principal_ideal_domain"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/characteristic_zero"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/integral_element"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial_division"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial_evaluation"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/separable_polynomial"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_divides"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_divides"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_gcd"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_prime"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_space"
	"github.com/euc-ai/xugo/library/registry"
)

// MinimalPolynomialIntegerCoefficients — in a field of characteristic zero,
// the minimal polynomial over ℚ of an element integral over ℤ has integer
// coefficients (Gauss's lemma). ℤ is a principal ideal domain whose field of
// fractions is ℚ, so ℤ is integrally closed in ℚ; and the minimal polynomial
// over a field of an element integral over a ring integrally closed in that
// field has its coefficients in the ring.
var MinimalPolynomialIntegerCoefficients = minimalPolynomialIntegerCoefficientsThm{family.Add(registry.ProofEntry{
	Name: "MinimalPolynomialIntegerCoefficients",
	Key:  "prop_8cd16f896d2c4550",
	Build: family.Theorem(Statement{
		Binders: "∀L:field_on(A). ∀x:A.",
		Hypotheses: []string{
			"characteristic_zero(field_ring(L))",
			"x ∈ L.carrier",
			"integral_over(restrict_ring(field_ring(L), integer_image(field_ring(L))), x)",
		},
		Conclusion: "polynomial_over(integer_image(field_ring(L)), " +
			"    minimal_polynomial(L, rational_image(L), x))",
	}, func(a *Argument, L field.FieldFact[on.L], x *Member[A, on.L], characteristic, integral Fact) {
		integers := a.TermAs[Set[A]]("integer_image(field_ring(L))")
		rationals := a.TermAs[Set[A]]("rational_image(L)")
		images := int_lattice.IntegerRationalImagesStructure.Read(L)
		embedding := rational_image.RationalEmbedding.Read(L)
		closed := a.Have(
			"ℤ, a principal ideal domain whose field of fractions is ℚ, is integrally closed in ℚ",
			"integrally_closed_in(restrict_ring(field_ring(L), integer_image(field_ring(L))), "+
				"    rational_image(L))",
			By(
				characteristic,
				images,
				embedding,
				principal_ideal_domain.PrincipalIdealDomainIntegrallyClosed.Read(L).At(integers, rationals)))
		a.Show(
			"so the minimal polynomial over ℚ of x, integral over ℤ, has its coefficients in ℤ",
			By(
				characteristic,
				integral,
				closed,
				images,
				embedding,
				algebraic_closure.MinimalPolynomialOverClosed.Read(L).At(integers, rationals, x)))
	}),
})}

// rootOfUnityMinimalPolynomialIntegral — in a field of characteristic zero,
// the minimal polynomial over ℚ of an n-th root of unity z, n positive, has
// integer coefficients: z is a root of xⁿ − 1, monic with integer
// coefficients, so integral over ℤ, and Gauss's lemma applies.
var rootOfUnityMinimalPolynomialIntegral = rootOfUnityMinimalPolynomialIntegralThm{family.Add(registry.ProofEntry{
	Name: "rootOfUnityMinimalPolynomialIntegral",
	Key:  "prop_c2b2d1b92c855c8e",
	Build: family.Theorem(Statement{
		Binders: "∀L:field_on(A). ∀z:A. ∀n:num.",
		Hypotheses: []string{
			"characteristic_zero(field_ring(L))",
			"z ∈ L.carrier",
			"0 < n",
			"monoid_pow(L.mul, L.one, z, n) = L.one",
		},
		Conclusion: "polynomial_over(integer_image(field_ring(L)), " +
			"    minimal_polynomial(L, rational_image(L), z))",
	}, func(
		a *Argument,
		L field.FieldFact[on.L],
		z *Member[A, on.L],
		n *Expr[Nat],
		characteristic, positive, root Fact,
	) {
		ring := field.RingOn.Read(L)
		integral := a.Have(
			"z, a root of the monic integer polynomial xⁿ − 1, is integral over ℤ",
			"integral_over(restrict_ring(field_ring(L), integer_image(field_ring(L))), z)",
			By(
				positive,
				root,
				field.OneNotZeroOn.Read(L),
				separable_polynomial.PowerMinusOneMonic.Read(ring).At(n),
				separable_polynomial.PowerMinusOneRoot.Read(ring).At(n, z),
				integral_element.IntegralOverDef))
		a.Show(
			"so its minimal polynomial over ℚ has integer coefficients (Gauss's lemma)",
			By(characteristic, integral, MinimalPolynomialIntegerCoefficients.Read(L).At(z)))
	}),
})}

// RootOfUnityPrimeConjugate — for an n-th root of unity ζ in a field of
// characteristic zero and a prime p not dividing n, ζᵖ has the same minimal
// polynomial over ℚ as ζ (Dedekind). Let f be the minimal polynomial of ζ;
// it divides xⁿ − 1 = f h over ℚ. Gauss's lemma puts f in ℤ[x], and h, the
// quotient of xⁿ − 1 by the monic f, lies in ℤ[x] too. Were ζᵖ no root of
// f, it would be one of h, so ζ a root of H(x) = h(xᵖ), and f a divisor of H
// over ℚ, so over ℤ, f being monic. Reduce modulo p into an algebraically
// closed field of characteristic p, where f still divides H: at a root β of
// f, H(β) = h(βᵖ) = h(β)ᵖ vanishes, so β is a root of h too, a double root
// of xⁿ − 1, which is separable since p does not divide n. So f vanishes at
// ζᵖ, and being irreducible and monic over ℚ it is the minimal polynomial of
// ζᵖ. In the texts below, «H»(h) is h(xᵖ) for the cofactor h at hand.
var RootOfUnityPrimeConjugate = rootOfUnityPrimeConjugateThm{family.Add(registry.ProofEntry{
	Name: "RootOfUnityPrimeConjugate",
	Key:  "prop_92b3ee4defbed817",
	Build: family.Sections(Statement{
		Binders: "∀L:field_on(A). ∀ζ:A. ∀n p:num.",
		Hypotheses: []string{
			"characteristic_zero(field_ring(L))",
			"ζ ∈ L.carrier",
			"monoid_pow(L.mul, L.one, ζ, n) = L.one",
			"nat_prime(p)",
			"¬(p ∣ n)",
		},
		Conclusion: "minimal_polynomial(L, rational_image(L), monoid_pow(L.mul, L.one, ζ, p)) = " +
			"minimal_polynomial(L, rational_image(L), ζ)",
		Abbrev: Abbrev{
			{Name: "H", Text: "λh:(num → A). λj:num. COND(p ∣ j, h(div(j, p)), L.zero)"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		// In a closed field of characteristic p not dividing n, a factor f of
		// positive degree of xⁿ − 1 = f h, h with integer coefficients, does not
		// divide H = h(xᵖ): at a root β of f, H(β) = h(βᵖ) = h(β)ᵖ would vanish,
		// so β would be a root of h too, a double root of xⁿ − 1, which is
		// separable. The lemma names its field L; it is applied below at the
		// closed field M of characteristic p that the reduction maps into.
		modP := ctx.Lemma(Statement{
			Binders: "∀L:field_on(A). ∀p n:num. ∀f h:(num → A).",
			Hypotheses: []string{
				"algebraically_closed_field(L)",
				"ring_prime_characteristic(field_ring(L), p)",
				"¬(p ∣ n)",
				"polynomial_over(L.carrier, f)",
				"0 < polynomial_degree(f)",
				"polynomial_over(integer_image(field_ring(L)), h)",
				"polynomial_mul(f, h) = «xⁿ−1»",
			},
			Conclusion: "¬polynomial_divides(field_ring(L), f, «H»(h))",
		}, func(
			a *Argument,
			L field.FieldFact[on.L],
			p, n *Expr[Nat],
			f, h *Arrow[Nat, A],
			closed, characteristic, coprime, fOver, positive, hIntegral, factorization Fact,
		) {
			fieldRing := field.RingOn.Read(L)
			divides := a.SupposeNot()
			k, cofactor := a.ObtainAs[Fun[Nat, A]](
				"f divides H: H = f k",
				"∃k:(num → A). polynomial_over(L.carrier, k) ∧ «H»(h) = polynomial_mul(f, k)",
				By(divides, polynomial_division.PolynomialDividesDef))
			quotient := a.Conjuncts(
				cofactor,
				"k is over L",
				"H = f k")
			hOver := a.Have(
				"h is over L, the integers of L lying in L",
				"polynomial_over(L.carrier, h)",
				By(
					hIntegral,
					characteristic_zero.IntegerImageDef,
					characteristic_zero.IntegerMapHom.Read(fieldRing),
					polynomial.PolynomialOverMono))
			β, root := a.ObtainAs[A](
				"f, of positive degree over the closed field L, has a root β",
				"∃β:A. β ∈ L.carrier ∧ polynomial_eval(f, β) = L.zero",
				By(closed, positive, fOver, algebraic_closure.AlgebraicallyClosedDef))
			rootParts := a.Conjuncts(
				root,
				"β lies in L",
				"f vanishes at β")
			βm := a.MemberOf[on.L](β, rootParts[0])
			pPositive := a.Have(
				"p, the prime characteristic of L, is positive",
				"0 < p",
				ByArith(characteristic, ring.PrimeCharacteristicDef, nat_prime.PrimeAtLeastTwo))
			atRoot := a.Have(
				"H = f k vanishes at the root β of f",
				"polynomial_eval(«H»(h), β) = L.zero",
				By(
					rootParts[1],
					quotient[1],
					fOver,
					quotient[0],
					polynomial_evaluation.EvalMulRoot.Read(fieldRing).At(f, k, βm)))
			substituted := a.Have(
				"H(β) is h(βᵖ), so h vanishes at βᵖ",
				"polynomial_eval(h, monoid_pow(L.mul, L.one, β, p)) = L.zero",
				By(
					pPositive,
					atRoot,
					hOver,
					comm_ring.CarrierSubring.Read(fieldRing),
					polynomial_evaluation.EvalPowerSubstitution.Read(fieldRing).At(
						a.TermAs[Set[A]]("L.carrier"), p, h, βm)))
			vanishes := a.Have(
				"in characteristic p, h(βᵖ) = h(β)ᵖ, so h vanishes at β",
				"polynomial_eval(h, β) = L.zero",
				By(
					substituted,
					characteristic,
					hOver,
					hIntegral,
					finite_field.IntegerPolynomialFrobenius.Read(fieldRing).At(p, h, βm),
					polynomial_evaluation.EvalIn.Read(fieldRing).At(h, βm),
					field.PowEqZeroOn.Read(L)))
			numeralNonzero := a.Have(
				"n·1 ≠ 0 in L, p not dividing n",
				"monoid_pow(L.add, L.zero, L.one, n) ≠ L.zero",
				By(
					L,
					coprime,
					pPositive,
					characteristic,
					finite_field.FieldCharacteristicDef,
					finite_field.IntegerMapKernel.At(a.TermAs[FieldOps[A]]("L"), p, a.TermAs[Int]("int_of_num(n)")),
					characteristic_zero.IntegerMapOfNum.Read(fieldRing).At(n),
					int_divides.OfNumDivides.At(p, n)))
			a.Show(
				"so xⁿ − 1 = f h is separable and its factors share no root, yet β is a root of both",
				By(
					numeralNonzero,
					rootParts[1],
					vanishes,
					factorization,
					fOver,
					hOver,
					separable_polynomial.PowerMinusOneSeparable.Read(L).At(n),
					field.OneNotZeroOn.Read(L),
					separable_polynomial.SeparableFactorsShareNoRoot.Read(fieldRing).At(f, h, βm)))
		})

		// In characteristic zero, a monic factor f of xⁿ − 1 = f h over ℤ does not
		// divide h(xᵖ) over ℤ: reduce f, h and the cofactor modulo p into a closed
		// field of characteristic p, where the lemma above forbids the division.
		reduction := ctx.Lemma(Statement{
			Binders: "∀L:field_on(A). ∀p n:num. ∀f h:(num → A).",
			Hypotheses: []string{
				"characteristic_zero(field_ring(L))",
				"nat_prime(p)",
				"¬(p ∣ n)",
				"polynomial_over(integer_image(field_ring(L)), f)",
				"polynomial_monic(f)",
				"0 < polynomial_degree(f)",
				"polynomial_over(integer_image(field_ring(L)), h)",
				"polynomial_mul(f, h) = «xⁿ−1»",
			},
			Conclusion: "¬polynomial_divides(restrict_ring(field_ring(L), integer_image(field_ring(L))), " +
				"    f, " +
				"    «H»(h))",
		}, func(
			a *Argument,
			L field.FieldFact[on.L],
			p, n *Expr[Nat],
			f, h *Arrow[Nat, A],
			characteristic, prime, coprime, fIntegral, monic, positive, hIntegral, factorization Fact,
		) {
			fieldRing := field.RingOn.Read(L)
			integers := characteristic_zero.IntegerImageCommRing.Read(fieldRing)
			divides := a.SupposeNot()
			k, cofactor := a.ObtainAs[Fun[Nat, A]](
				"f divides H over ℤ: H = f k with k over ℤ",
				"∃k:(num → A). polynomial_over(integer_image(field_ring(L)), k) ∧ «H»(h) = polynomial_mul(f, k)",
				By(divides, polynomial_division.PolynomialDividesDef))
			quotient := a.Conjuncts(
				cofactor,
				"k is over ℤ",
				"H = f k")
			M, closedField := a.UnpackAs[field.FieldOps[algebraic_closure.ClosurePoint[Set[Int]]]](
				GroupPremises(prime, roots_of_unity.ClosedFieldOfCharacteristic.At(p)),
				"M")
			fieldParts := a.Conjuncts(
				closedField,
				"M is a field",
				"algebraically closed",
				"of characteristic p as a field, unread: the lemma above reads the ring's form, next",
				"p is the prime characteristic of its ring")
			fieldM, closed, characteristicP := fieldParts[0], fieldParts[1], fieldParts[3]
			ringM := field.RingOn.Read(fieldM)
			σ, σDef := a.LetAs[Fun[A, algebraic_closure.ClosurePoint[Set[Int]]]](
				"σ",
				"λc:A. integer_map(field_ring(M), integer_value(field_ring(L), c))")
			hom := a.Have(
				"σ is a ring homomorphism from the integers of L into M",
				"ring_homomorphism(restrict_ring(field_ring(L), integer_image(field_ring(L))), field_ring(M), σ)",
				By(
					characteristic,
					σDef,
					ringM,
					characteristic_zero.IntegerReduction.Read(fieldRing).At(
						a.TermAs[RingOps[algebraic_closure.ClosurePoint[Set[Int]]]]("field_ring(M)"))))
			keeps := a.Have(
				"σ keeps zero and one",
				"σ(L.zero) = M.zero ∧ σ(L.one) = M.one",
				By(ring_homomorphism.MapZero.Read(hom), ring_homomorphism.MapOne.Read(hom)))
			valued := a.Have(
				"σ takes its values among the integers of M",
				"∀x:A. σ(x) ∈ integer_image(field_ring(M))",
				σDef.Rw(),
				Derive(func(b *Argument) {
					b.FixAs[A]("x")
					b.Show(
						"the image of an integer under ℤ → M",
						By(
							set_basic.InUniv,
							ring_homomorphism.MapIn.Read(characteristic_zero.IntegerMapIntoImage.Read(ringM)).AsFact().At(
								b.TermAs[Int]("integer_value(field_ring(L), x)"))))
				}))
			images := a.Conjuncts(
				a.Have(
					"σ(f) and σ(k) are over M, σ(h) over the integers of M",
					"polynomial_over(M.carrier, λi:num. σ(f(i))) ∧ "+
						"polynomial_over(integer_image(field_ring(M)), λi:num. σ(h(i))) ∧ "+
						"polynomial_over(M.carrier, λi:num. σ(k(i)))",
					By(
						valued,
						keeps,
						fIntegral,
						hIntegral,
						quotient[0],
						ring_homomorphism.MapIn.Read(hom),
						polynomial.PolynomialOverMap)),
				"σ(f) is over M",
				"σ(h) is over the integers of M",
				"σ(k) is over M")
			fBar := a.TermAs[Fun[Nat, algebraic_closure.ClosurePoint[Set[Int]]]]("λi:num. σ(f(i))")
			leading := a.Have(
				"σ takes the leading coefficient one of f to one",
				"σ(f(polynomial_degree(f))) = M.one",
				By(keeps, monic, polynomial.PolynomialMonicDef))
			bounded := a.Have(
				"σ(f) vanishes past the degree of f",
				"vec⟨suc(polynomial_degree(f))⟩(λi:num. σ(f(i)))",
				By(
					keeps,
					fIntegral,
					polynomial.DegreeVec.At(a.TermAs[A]("L.zero"), a.TermAs[Set[A]]("integer_image(field_ring(L))"), f),
					polynomial.VecMap.AsFact().At(
						σ,
						a.TermAs[A]("L.zero"),
						a.TermAs[algebraic_closure.ClosurePoint[Set[Int]]]("M.zero"),
						a.TermAs[Nat]("suc(polynomial_degree(f))"),
						f)))
			degree := a.Have(
				"so σ(f) has the degree of f, which is positive",
				"0 < polynomial_degree(λi:num. σ(f(i)))",
				By(
					positive,
					leading,
					images[0],
					bounded,
					field.OneNotZeroOn.Read(fieldM),
					polynomial.DegreeExact.At(
						a.TermAs[algebraic_closure.ClosurePoint[Set[Int]]]("M.zero"),
						a.TermAs[Set[algebraic_closure.ClosurePoint[Set[Int]]]]("M.carrier"),
						fBar,
						a.TermAs[Nat]("polynomial_degree(f)"))))
			powerMinusOneCarried := a.Have(
				"σ carries xⁿ − 1 coefficient by coefficient to xⁿ − 1 over M",
				"∀m:num. "+
					"    σ(vec_sub(L.sub, basis_vector(L.zero, L.one, n), basis_vector(L.zero, L.one, 0), m)) = "+
					"    vec_sub(M.sub, basis_vector(M.zero, M.one, n), basis_vector(M.zero, M.one, 0), m)",
				Derive(func(b *Argument) {
					b.FixAs[Nat]("m")
					basis := b.Have(
						"σ carries each basis coefficient to the same coefficient over M",
						"∀j:num. σ(basis_vector(L.zero, L.one, j, m)) = basis_vector(M.zero, M.one, j, m)",
						Simp(Fwd(vec_space.BasisVectorDef)),
						By(keeps))
					b.Show(
						"and a difference to the difference of the images",
						Simp(Fwd(vec_space.VecSubDef)),
						By(
							basis,
							polynomial.BasisVectorOver.Read(integers),
							polynomial.CoefficientIn,
							ring_homomorphism.MapSub.Read(hom).AsFact().At(
								b.TermAs[A]("basis_vector(L.zero, L.one, n, m)"),
								b.TermAs[A]("basis_vector(L.zero, L.one, 0, m)"))))
				}))
			integersRecord := a.TermAs[RingOps[A]](
				"restrict_ring(field_ring(L), integer_image(field_ring(L)))")
			fieldRingM := a.TermAs[RingOps[algebraic_closure.ClosurePoint[Set[Int]]]]("field_ring(M)")
			multiplicative := a.Have(
				"for g over ℤ, σ(f g) = σ(f) σ(g)",
				Statement{
					Binders: "∀g:(num → A).",
					Hypotheses: []string{
						"polynomial_over(integer_image(field_ring(L)), g)",
					},
					Conclusion: "(λm:num. σ(polynomial_mul(f, g, m))) = " +
						"polynomial_mul(λi:num. σ(f(i)), λi:num. σ(g(i)))",
				},
				Derive(func(b *Argument) {
					g := b.FixAs[Fun[Nat, A]]("g")
					gIntegral := b.Assume()
					coefficients := b.Have(
						"f and g have their coefficients in ℤ",
						"∀i:num. f(i) ∈ integer_image(field_ring(L)) ∧ g(i) ∈ integer_image(field_ring(L))",
						By(fIntegral, gIntegral, polynomial.CoefficientIn))
					b.Show(
						"σ, a ring homomorphism on ℤ, passes through the convolution",
						By(
							coefficients,
							hom,
							ringM,
							integers,
							polynomial.ConvolutionRingMap.At(integersRecord, fieldRingM, σ, f, g)))
				}))
			factoredModP := a.Have(
				"so xⁿ − 1 = σ(f) σ(h) over M",
				"polynomial_mul(λi:num. σ(f(i)), λi:num. σ(h(i))) = "+
					"vec_sub(M.sub, basis_vector(M.zero, M.one, n), basis_vector(M.zero, M.one, 0))",
				By(powerMinusOneCarried, factorization, hIntegral, multiplicative.At(h)))
			substitutedFactored := a.Have(
				"and σ(f) σ(k) is σ(H), xᵖ substituted in σ(h)",
				"polynomial_mul(λi:num. σ(f(i)), λi:num. σ(k(i))) = λj:num. COND(p ∣ j, σ(h(div(j, p))), M.zero)",
				By(quotient[1], quotient[0], multiplicative.At(k), keeps))
			dividesM := a.Have(
				"so σ(f) divides σ(H) over M",
				"polynomial_divides(field_ring(M), λi:num. σ(f(i)), λj:num. COND(p ∣ j, σ(h(div(j, p))), M.zero))",
				By(substitutedFactored, images[2], polynomial_division.PolynomialDividesDef))
			a.Show(
				"which the closed field of characteristic p forbids",
				By(
					fieldM,
					closed,
					coprime,
					degree,
					factoredModP,
					characteristicP,
					dividesM,
					images[0],
					images[1],
					At(
						modP,
						M,
						p,
						n,
						fBar,
						a.TermAs[Fun[Nat, algebraic_closure.ClosurePoint[Set[Int]]]]("λi:num. σ(h(i))"))))
		})

		return ctx.Theorem(headline, func(
			a *Argument,
			L field.FieldFact[on.L],
			ζ *Expr[A],
			n, p *Expr[Nat],
			characteristic, ζIn, root, prime, coprime Fact,
		) {
			fieldRing := field.RingOn.Read(L)
			ζm := a.MemberOf[on.L](ζ, ζIn)
			positive := a.Have(
				"n is positive: p divides 0 and does not divide n",
				"0 < n",
				ByArith(coprime, nat_divides.DividesZero.At(p)))
			fieldOps := a.TermAs[FieldOps[A]]("L")
			integers := a.TermAs[Set[A]]("integer_image(field_ring(L))")
			rationals := a.TermAs[Set[A]]("rational_image(L)")
			powerMinusOne := a.TermAs[Fun[Nat, A]]("«xⁿ−1»")
			f, fDef := a.LetAs[Fun[Nat, A]]("f", "minimal_polynomial(L, rational_image(L), ζ)")
			fIntegral := a.Have(
				"f, the minimal polynomial of an n-th root of unity, has integer coefficients",
				"polynomial_over(integer_image(field_ring(L)), f)",
				By(
					Normalized,
					characteristic,
					positive,
					root,
					fDef,
					rootOfUnityMinimalPolynomialIntegral.Read(L).At(ζm, n)))
			fields := a.Conjuncts(
				a.Have(
					"ℚ is a subfield of L, and ℤ a subring of L inside it",
					"subfield(L, rational_image(L)) ∧ "+
						"integer_image(field_ring(L)) ⊆ rational_image(L) ∧ "+
						"subring(field_ring(L), integer_image(field_ring(L)))",
					By(
						characteristic,
						rational_image.RationalEmbedding.Read(L),
						int_lattice.IntegerRationalImagesStructure.Read(L))),
				"ℚ is a subfield of L",
				"ℤ lies in ℚ",
				"ℤ is a subring of L")
			rationalField, integersRational, integersSubring := fields[0], fields[1], fields[2]
			minimal := a.Conjuncts(
				GroupPremises(
					characteristic, positive, root, roots_of_unity.RootOfUnityMinimalPolynomial.Read(L).At(ζm, n)),
				"ζ is algebraic over ℚ",
				"its minimal polynomial f divides xⁿ − 1 over ℚ")
			algebraic, fDivides := minimal[0], minimal[1]
			fFacts := a.Conjuncts(
				a.Have(
					"f is monic, irreducible over ℚ, of positive degree",
					"polynomial_monic(f) ∧ "+
						"polynomial_irreducible(restrict_ring(field_ring(L), rational_image(L)), f) ∧ "+
						"0 < polynomial_degree(f)",
					By(
						fDef,
						ζm,
						rationalField,
						algebraic,
						algebraic_element.MinimalPolynomialSpec.Read(L).At(rationals, ζm),
						algebraic_element.MinimalPolynomialIrreducible.Read(L).At(rationals, ζm),
						algebraic_element.MinimalPolynomialPositive.Read(L).At(rationals, ζm))),
				"f is monic",
				"f is irreducible over ℚ",
				"f has positive degree")
			fMonic, fIrreducible, fPositive := fFacts[0], fFacts[1], fFacts[2]
			h, cofactor := a.ObtainAs[Fun[Nat, A]](
				"f divides xⁿ − 1 over ℚ: xⁿ − 1 = f h",
				"∃h:(num → A). polynomial_over(rational_image(L), h) ∧ «xⁿ−1» = polynomial_mul(f, h)",
				By(fDef, fDivides, polynomial_division.PolynomialDividesDef))
			quotient := a.Conjuncts(
				cofactor,
				"h is over ℚ",
				"xⁿ − 1 = f h")
			hOver := a.Have(
				"h is over L",
				"polynomial_over(L.carrier, h)",
				By(
					rationalField,
					quotient[0],
					field.SubfieldSubring.Read(L),
					comm_ring.SubringSubset,
					polynomial.PolynomialOverMono))
			hIntegral := a.Have(
				"h has integer coefficients too, f being monic over ℤ and xⁿ − 1 over ℤ",
				"polynomial_over(integer_image(field_ring(L)), h)",
				By(
					integersSubring,
					fIntegral,
					fMonic,
					positive,
					field.OneNotZeroOn.Read(L),
					separable_polynomial.PowerMinusOneMonic.Read(fieldRing).At(n),
					hOver,
					quotient[1],
					polynomial_division.MonicQuotientOver.Read(fieldRing).At(integers, f, powerMinusOne, h)))
			fOver := a.Have(
				"f is over L, ℤ lying in L",
				"polynomial_over(L.carrier, f)",
				By(integersSubring, fIntegral, comm_ring.SubringSubset, polynomial.PolynomialOverMono))
			powers := comm_ring.MulMonoidOn.Read(fieldRing)
			ζpm := comm_monoid.PowIn.Read(powers).At(ζm, p)
			atζp := a.Have(
				"ζᵖ is again an n-th root of unity, so a root of xⁿ − 1",
				"polynomial_eval(«xⁿ−1», monoid_pow(L.mul, L.one, ζ, p)) = L.zero",
				By(
					root,
					comm_monoid.RootOfUnityPowOn.Read(powers).At(ζm, n, p),
					separable_polynomial.PowerMinusOneRoot.Read(fieldRing).At(n, ζpm)))
			conjugate := a.Have(
				"ζᵖ is a root of f",
				"polynomial_eval(f, monoid_pow(L.mul, L.one, ζ, p)) = L.zero",
				Derive(func(b *Argument) {
					notRoot := b.SupposeNot()
					hRoot := b.Have(
						"then h vanishes at ζᵖ: xⁿ − 1 = f h does, and f does not",
						"polynomial_eval(h, monoid_pow(L.mul, L.one, ζ, p)) = L.zero",
						By(
							notRoot,
							atζp,
							quotient[1],
							fOver,
							hOver,
							polynomial_evaluation.EvalMul.Read(fieldRing).At(f, h, ζpm),
							polynomial_evaluation.EvalIn.Read(fieldRing),
							field.MulEqZeroOn.Read(L)))
					substitution := b.Conjuncts(
						b.Have(
							"so H(x) = h(xᵖ) has integer coefficients and vanishes at ζ",
							"polynomial_over(integer_image(field_ring(L)), «H»(h)) ∧ "+
								"polynomial_eval(«H»(h), ζ) = polynomial_eval(h, monoid_pow(L.mul, L.one, ζ, p))",
							ByArith(
								prime,
								integersSubring,
								hIntegral,
								nat_prime.PrimeAtLeastTwo.At(p),
								polynomial_evaluation.EvalPowerSubstitution.Read(fieldRing).At(integers, p, h, ζm))),
						"H has integer coefficients",
						"H(ζ) = h(ζᵖ)")
					substituted := b.TermAs[Fun[Nat, A]]("«H»(h)")
					k, cofactorH := b.ObtainAs[Fun[Nat, A]](
						"then f divides H over ℚ: H = f k",
						"∃k:(num → A). polynomial_over(rational_image(L), k) ∧ «H»(h) = polynomial_mul(f, k)",
						By(
							fDef,
							ζm,
							rationalField,
							algebraic,
							integersRational,
							substitution[0],
							substitution[1],
							hRoot,
							polynomial.PolynomialOverMono,
							algebraic_element.MinimalPolynomialDivides.Read(L).At(rationals, ζm, substituted),
							polynomial_division.PolynomialDividesDef))
					quotientH := b.Conjuncts(
						cofactorH,
						"k is over ℚ",
						"H = f k")
					kOver := b.Have(
						"k is over L",
						"polynomial_over(L.carrier, k)",
						By(
							rationalField,
							quotientH[0],
							field.SubfieldSubring.Read(L),
							comm_ring.SubringSubset,
							polynomial.PolynomialOverMono))
					dividesZ := b.Have(
						"and k has integer coefficients, f being monic over ℤ: f divides H over ℤ",
						"polynomial_divides(restrict_ring(field_ring(L), integer_image(field_ring(L))), f, «H»(h))",
						By(
							integersSubring,
							fIntegral,
							fMonic,
							substitution[0],
							kOver,
							quotientH[1],
							polynomial_division.MonicQuotientOver.Read(fieldRing).At(integers, f, substituted, k),
							polynomial_division.PolynomialDividesDef))
					b.Show(
						"which reduction modulo p forbids",
						By(
							L,
							characteristic,
							prime,
							coprime,
							fIntegral,
							fMonic,
							fPositive,
							hIntegral,
							quotient[1],
							dividesZ,
							At(reduction, fieldOps, p, n, f, h)))
				}))
			a.Show(
				"f, irreducible and monic over ℚ with root ζᵖ, is the minimal polynomial of ζᵖ",
				By(
					Normalized,
					rationalField,
					ζpm,
					fIrreducible,
					fMonic,
					conjugate,
					algebraic_element.MinimalPolynomialUnique.Read(L).At(rationals, ζpm, f)))
		})
	}),
})}

// RootOfUnityCoprimeConjugate — for an n-th root of unity ζ in a field of
// characteristic zero and k prime to n, ζᵏ has the same minimal polynomial
// over ℚ as ζ. By strong induction on k: 0 is prime to n only when n = 1,
// where ζ = ζⁿ = 1 = ζ⁰; ζ¹ is ζ; and any other k is p·m with p prime. Then p
// does not divide n and m is prime to n, so the prime case at the n-th root
// of unity ζᵐ and the induction hypothesis at m chain to the claim.
var RootOfUnityCoprimeConjugate = rootOfUnityCoprimeConjugateThm{family.Add(registry.ProofEntry{
	Name: "RootOfUnityCoprimeConjugate",
	Key:  "prop_fe452ec9d062fd63",
	Build: family.Theorem(Statement{
		Binders: "∀L:field_on(A). ∀ζ:A. ∀n k:num.",
		Hypotheses: []string{
			"characteristic_zero(field_ring(L))",
			"ζ ∈ L.carrier",
			"monoid_pow(L.mul, L.one, ζ, n) = L.one",
			"nat_coprime(k, n)",
		},
		Conclusion: "minimal_polynomial(L, rational_image(L), monoid_pow(L.mul, L.one, ζ, k)) = " +
			"minimal_polynomial(L, rational_image(L), ζ)",
	}, func(
		a *Argument,
		L field.FieldFact[on.L],
		ζ *Expr[A],
		n *Expr[Nat],
		characteristic, ζIn, root Fact,
	) {
		ζm := a.MemberOf[on.L](ζ, ζIn)
		powers := comm_ring.MulMonoidOn.Read(field.RingOn.Read(L))
		ζOne := comm_monoid.PowOneOn.Read(powers).At(ζm)
		a.Show(
			"by strong induction on k",
			ByInduction(nat_order.StrongInduction,
				Case(
					"k is 0, 1, or a prime times a smaller cofactor",
					Derive(func(b *Argument) {
						k := b.FixAs[Nat]("k")
						smaller := b.Assume()
						coprime := b.Assume()
						nonzero := b.Unless(
							b.TermAs[Bool]("k = 0"),
							"0 is prime to n only when n = 1, where ζ = ζⁿ = 1 = ζ⁰",
							Derive(func(c *Argument) {
								zero := c.Hyp("k = 0")
								unit := c.Have(
									"n divides 0 and itself, so n = 1",
									"n = 1",
									By(zero, coprime, nat_divides.DividesZero.At(n), nat_divides.DividesRefl.At(n), nat_gcd.Coprime))
								same := c.Have(
									"so ζ⁰ = 1 = ζⁿ = ζ¹ = ζ",
									"monoid_pow(L.mul, L.one, ζ, k) = ζ",
									By(zero, unit, root, ζOne, comm_monoid.MonoidPowDef))
								c.Do(same.Rw(), Basic())
							}))
						notOne := b.Unless(
							b.TermAs[Bool]("k = 1"),
							"ζ¹ is ζ",
							Derive(func(c *Argument) {
								c.Do(By(c.Hyp("k = 1"), ζOne))
							}))
						p, factor := b.ObtainAs[Nat](
							"k, neither 0 nor 1, has a prime factor p",
							"∃p:num. nat_prime(p) ∧ p ∣ k",
							ByArith(nonzero, notOne, nat_prime.PrimeFactor.At(k)))
						m, factorization := b.ObtainAs[Nat](
							"write k = p·m",
							"∃m:num. k = p * m",
							By(factor, nat_divides.DividesFactor.At(p, k)))
						coprimes := b.Conjuncts(
							b.Have(
								"as k = p·m is prime to n, p does not divide n and m is prime to n",
								"¬(p ∣ n) ∧ nat_coprime(m, n)",
								By(
									Normalized,
									coprime,
									factorization,
									factor,
									nat_gcd.CoprimeMul.At(p, m, n),
									nat_prime.PrimeCoprimeIffNotDivides.At(p))),
							"p does not divide n",
							"m is prime to n")
						ζmm := comm_monoid.PowIn.Read(powers).At(ζm, m)
						less := b.Have(
							"m < k, p being at least 2",
							"m < k",
							ByArith(factorization, nonzero, factor, nat_prime.PrimeAtLeastTwo.At(p)))
						b.Show(
							"the prime case at ζᵐ, then the induction hypothesis at m",
							CalcEq(
								Leg(
									b.TermAs[Fun[Nat, A]](
										"minimal_polynomial(L, "+
											"    rational_image(L), "+
											"    monoid_pow(L.mul, L.one, monoid_pow(L.mul, L.one, ζ, m), p))"),
									"ζᵏ = (ζᵐ)ᵖ, k being p·m",
									By(factorization, comm_monoid.PowPowOn.Read(powers).At(ζm, m, p), nat_arith.MulSym.At(m, p))),
								Leg(
									b.TermAs[Fun[Nat, A]]("minimal_polynomial(L, rational_image(L), monoid_pow(L.mul, L.one, ζ, m))"),
									"ζᵐ is an n-th root of unity and p a prime not dividing n",
									By(
										characteristic,
										root,
										comm_monoid.RootOfUnityPowOn.Read(powers).At(ζm, n, m),
										factor,
										coprimes[0],
										RootOfUnityPrimeConjugate.Read(L).At(ζmm, n, p))),
								FinalLeg(
									"the induction hypothesis at m",
									By(smaller.At(m), less, coprimes[1]))))
					}))))
	}),
})}
