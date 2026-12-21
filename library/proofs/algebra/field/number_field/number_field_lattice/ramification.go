// ramification.go — the discriminant controls ramification in the host field:
// a prime P above p lies below p alone, P is unramified unless p ∈ P², and p ∈
// P² makes p divide d_K, so every prime outside d_K is unramified.

package number_field_lattice

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/finite_field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/different"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/discriminant"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/integral_closure"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_places/number_field_places"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_places/relative_primes"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/ring_of_integers"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/characteristic_zero"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/quotient_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_ideal"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_divides"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_embed"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_ring"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_prime"
	"github.com/euc-ai/xugo/library/proofs/real/real_int"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/registry"
)

// BelowPrime — a prime P of the host field above the rational prime p lies
// below p alone: nf_below(K, P) = p. The integers in P form a prime ideal of ℤ
// containing the maximal ideal pℤ and missing 1, so equal to it; the prime
// nf_below(K, P) chosen below P lies in it, so p divides it and they are equal.
var BelowPrime = belowPrimeThm{family.Add(registry.ProofEntry{
	Name: "BelowPrime",
	Key:  "prop_cfad6d91d518ceb8",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(complex). ∀p:num. ∀P:set(complex).",
		Hypotheses: []string{
			"nf_host(K)",
			"nat_prime(p)",
			"P ∈ nf_above(K, p)",
		},
		Conclusion: "nf_below(K, P) = p",
		Abbrev: Abbrev{
			{Name: "O", Text: "ring_of_integers(field_ring(K))"},
			{Name: "R", Text: "restrict_ring(field_ring(K), «O»)"},
			{Name: "J", Text: "preimage_on(int_ring.carrier, integer_map(«R»), P)"},
			{Name: "pℤ", Text: "image(λn:int. p * n, 𝕌)"},
		},
	}, func(
		a *Argument,
		K *Expr[FieldOps[Complex]],
		p *Expr[Nat],
		P *Expr[Set[Complex]],
		host, prime, above Fact,
	) {
		q := a.TermAs[Nat]("nf_below(K, P)")
		chosen := a.Conjuncts(
			a.Have(
				"the prime chosen below P is a prime with P above it",
				"nat_prime(nf_below(K, P)) ∧ P ∈ nf_above(K, nf_below(K, P))",
				By(prime, above, number_field_places.NfBelowDef)),
			"nf_below(K, P) is prime",
			"P lies above it")
		numberField := a.Have(
			"the host field is a number field",
			"number_field(K)",
			By(host, number_field_places.NfHostDef))
		fieldK := a.Have(
			"a number field is a field",
			"field_on(K)",
			By(numberField, number_field.NumberFieldDef))
		subring := a.Have(
			"the algebraic integers form a subring 𝒪 of K",
			"subring(field_ring(K), «O»)",
			By(numberField, integral_closure.IntegralClosureSubring.Read(fieldK)))
		ringO := a.Have(
			"𝒪 is a commutative ring",
			"comm_ring_on(«R»)",
			By(subring, comm_ring.SubringRingOn.Read(field.RingOn.Read(fieldK))))
		integersRing := a.Have(
			"which is the ring of integers of the host",
			"nf_integers(K) = «R»",
			By(number_field_places.NfIntegersDef))
		integerMap := a.Have(
			"𝒪 and K map the integers alike",
			"∀z:int. integer_map(«R», z) = integer_map(field_ring(K), z)",
			By(characteristic_zero.IntegerMapDef))
		operations := a.Have(
			"and the integer z of K is the complex number z",
			"K.add = complex_add ∧ "+
				"K.zero = &0 ∧ "+
				"K.neg = complex_neg ∧ "+
				"K.mul = complex_mul ∧ "+
				"K.one = &1 ∧ "+
				"(∀z:int. integer_map(field_ring(K), z) = complex_of_real(real_of_int(z)))",
			By(host, number_field_places.HostOperations.At(K)))

		primeParts := a.Conjuncts(
			a.Have(
				"P is a prime ideal of 𝒪 holding p and nf_below(K, P)",
				"prime_ideal(«R», P) ∧ complex_of_real(&p) ∈ P ∧ complex_of_real(&nf_below(K, P)) ∈ P",
				BySets(
					above,
					chosen[1],
					integersRing,
					number_field_places.NfAboveDef,
					number_field_places.NfPrimeDef)),
			"P is a prime ideal",
			"p lies in P",
			"nf_below(K, P) lies in P")
		primeJ := a.Have(
			"so the integers in P form a prime ideal J of ℤ",
			"prime_ideal(int_ring, «J»)",
			By(
				primeParts[0],
				ringO,
				int_ring.CommRingOn,
				characteristic_zero.IntegerMapHomomorphism.Read(ringO),
				ring_homomorphism.PreimagePrime.At(
					a.TermAs[RingOps[Int]]("int_ring"),
					a.TermAs[RingOps[Complex]]("«R»"),
					a.TermAs[Fun[Int, Complex]]("integer_map(«R»)"),
					P)))
		members := a.Have(
			"holding p and nf_below(K, P)",
			"int_of_num(p) ∈ «J» ∧ int_of_num(nf_below(K, P)) ∈ «J»",
			BySets(
				primeParts[1],
				primeParts[2],
				integerMap,
				operations,
				functions.PreimageOnDef,
				real_int.OfNumBridge,
				int_ring.IntRingDef))
		maximal := a.Have(
			"pℤ is a maximal ideal of ℤ",
			"maximal_ideal(int_ring, «pℤ»)",
			By(
				Normalized,
				prime,
				finite_field.IntegerPrimeIdealMaximal.At(p),
				finite_field.IntegerPrincipalIdeal.At(p)))
		contains := a.Have(
			"contained in J",
			"«pℤ» ⊆ «J»",
			BySets(
				primeJ,
				members,
				ring_ideal.PrimeIdealIdeal,
				finite_field.IntegerPrincipalIdeal.At(p),
				ring_ideal.SpanLeast.At(
					a.TermAs[RingOps[Int]]("int_ring"),
					a.TermAs[Set[Int]]("{int_of_num(p)}"),
					a.TermAs[Set[Int]]("«J»"))))
		proper := a.Have(
			"J misses 1, P being proper",
			"int_of_num(1) ∉ «J»",
			BySets(
				primeParts[0],
				ring_ideal.PrimeIdealProper,
				characteristic_zero.IntegerMapHom.Read(ringO),
				functions.PreimageOnDef))
		equal := a.Have(
			"so J is pℤ",
			"«J» = «pℤ»",
			By(
				maximal,
				contains,
				proper,
				primeJ,
				ring_ideal.PrimeIdealIdeal,
				ring_ideal.MaximalIdealMaximal.At(
					a.TermAs[RingOps[Int]]("int_ring"),
					a.TermAs[Set[Int]]("«pℤ»"),
					a.TermAs[Set[Int]]("«J»")),
				int_ring.IntRingDef))
		divides := a.Have(
			"so p divides nf_below(K, P)",
			"p ∣ nf_below(K, P)",
			BySets(members, equal, int_divides.OfNumDivides.At(p, q), int_divides.IntDividesDef))
		a.Show(
			"a prime dividing a prime is that prime",
			By(divides, prime, chosen[0], nat_prime.PrimeDividesPrime.At(p, q)))
	}),
})}

// UnramifiedUnlessSquare — a prime P of the host field above p is unramified
// when p does not lie in P²: e(P) = 1. P is maximal, so P is the only prime of
// 𝒪 containing P, and the localized description of the powers of P reads
// p ∈ P¹ as ord_P(p) ≥ 1 and p ∉ P² as ord_P(p) < 2; e(P) is ord_P(p), P lying
// over p alone.
var UnramifiedUnlessSquare = unramifiedUnlessSquareThm{family.Add(registry.ProofEntry{
	Name: "UnramifiedUnlessSquare",
	Key:  "prop_6067f5288f0efc44",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(complex). ∀p:num. ∀P:set(complex).",
		Hypotheses: []string{
			"nf_host(K)",
			"nat_prime(p)",
			"P ∈ nf_above(K, p)",
			"complex_of_real(&p) ∉ ideal_pow(nf_integers(K), P, 2)",
		},
		Conclusion: "nf_e(K, P) = 1",
		Abbrev: Abbrev{
			{Name: "O", Text: "ring_of_integers(field_ring(K))"},
			{Name: "R", Text: "restrict_ring(field_ring(K), «O»)"},
		},
	}, func(
		a *Argument,
		K *Expr[FieldOps[Complex]],
		p *Expr[Nat],
		P *Expr[Set[Complex]],
		host, prime, above, notSquare Fact,
	) {
		O := a.TermAs[Set[Complex]]("«O»")
		R := a.TermAs[RingOps[Complex]]("«R»")
		pC := a.TermAs[Complex]("complex_of_real(&p)")

		below := a.Have(
			"P lies over p alone",
			"nf_below(K, P) = p",
			By(host, prime, above, BelowPrime.At(K, p, P)))
		index := a.Have(
			"so e(P) is the order of p at P",
			"nf_e(K, P) = num_of_int(nf_order(K, P, complex_of_real(&p)))",
			By(below, number_field_places.NfEDef))
		numberField := a.Have(
			"the host field is a number field",
			"number_field(K)",
			By(host, number_field_places.NfHostDef))
		fieldK := a.Have(
			"a number field is a field",
			"field_on(K)",
			By(numberField, number_field.NumberFieldDef))
		extension := a.Have(
			"K extends itself",
			"nf_extension(K, K)",
			By(host, number_field_places.NfExtensionDef, set_order.SubsetRefl))
		primeP := a.Conjuncts(
			a.Have(
				"P is a prime of K containing p",
				"nf_prime(K, P) ∧ complex_of_real(&p) ∈ P",
				BySets(above, number_field_places.NfAboveDef)),
			"P is a prime of K",
			"p lies in P")
		powers := a.Have(
			"the localized description of the powers of P",
			Statement{
				Binders:    "∀r:num. ∀x:complex.",
				Hypotheses: []string{"x ∈ nf_integers(K).carrier"},
				Conclusion: "x ∈ ideal_pow(nf_integers(K), ideal_span(nf_integers(K), P), r) ⇔ " +
					"(∀W:set(complex). " +
					"    W ∈ nf_fibre(K, K, P) ⇒ x = &0 ∨ &(r * nf_rel_e(K, K, P, W)) ≤ nf_order(K, W, x))",
			},
			By(extension, primeP[0], relative_primes.LocalizedIntegerModule.At(K, K, P)))

		subring := a.Have(
			"the algebraic integers form a subring 𝒪 of K",
			"subring(field_ring(K), «O»)",
			By(numberField, integral_closure.IntegralClosureSubring.Read(fieldK)))
		ringO := a.Have(
			"𝒪 is a commutative ring",
			"comm_ring_on(«R»)",
			By(subring, comm_ring.SubringRingOn.Read(field.RingOn.Read(fieldK))))
		integersRing := a.Have(
			"which is the ring of integers of the host",
			"nf_integers(K) = «R»",
			By(number_field_places.NfIntegersDef))
		idealP := a.Conjuncts(
			a.Have(
				"P is a nonzero prime ideal of 𝒪",
				"prime_ideal(«R», P) ∧ P ≠ {complex_of_real(&0)} ∧ ring_ideal(«R», P)",
				By(primeP[0], integersRing, number_field_places.NfPrimeDef, ring_ideal.PrimeIdealIdeal)),
			"P is a prime ideal",
			"P is nonzero",
			"P is an ideal")
		operations := a.Have(
			"K computes with ℂ's operations",
			"K.add = complex_add ∧ "+
				"K.zero = &0 ∧ "+
				"K.neg = complex_neg ∧ "+
				"K.mul = complex_mul ∧ "+
				"K.one = &1 ∧ "+
				"(∀z:int. integer_map(field_ring(K), z) = complex_of_real(real_of_int(z)))",
			By(host, number_field_places.HostOperations.At(K)))
		maximal := a.Have(
			"P, a nonzero prime of finite index, is maximal",
			"maximal_ideal(«R», P)",
			By(
				idealP[0],
				idealP[2],
				idealP[1],
				numberField,
				operations,
				ring_of_integers.NonzeroIdealFiniteIndex.Read(fieldK).At(P),
				quotient_ring.FiniteIndexPrimeMaximal.Read(ringO).At(P)))
		span := a.Have(
			"the ideal P spans itself",
			"ideal_span(nf_integers(K), P) = P",
			By(idealP[2], integersRing, ring_ideal.SpanOfIdeal))
		inFibre := a.Have(
			"P lies over P",
			"P ∈ nf_fibre(K, K, P)",
			BySets(primeP[0], number_field_places.NfFibreDef))
		onlyP := a.Have(
			"and is the only prime of 𝒪 over P, being maximal",
			"∀W:set(complex). W ∈ nf_fibre(K, K, P) ⇒ W = P",
			Derive(func(b *Argument) {
				W := b.FixAs[Set[Complex]]("W")
				overP := b.Simplified(
					b.Assume(),
					Fwd(number_field_places.NfFibreDef),
					Fwd(number_field_places.NfPrimeDef))
				b.Show(
					"a proper ideal containing the maximal ideal P is P",
					By(
						overP,
						maximal,
						integersRing,
						ring_ideal.PrimeIdealIdeal.At(R, W),
						ring_ideal.PrimeIdealProper.At(R, W),
						ring_ideal.MaximalIdealMaximal.At(R, P, W)))
			}))
		positive := a.Have(
			"e(P) is positive",
			"0 < nf_e(K, P)",
			Derive(func(b *Argument) {
				basis, integral := b.UnpackAs[Fun[Nat, Complex]](
					GroupPremises(host, number_field_places.HostIntegralBasis.At(K)), "b")
				b.Show(
					"as for every prime of K",
					By(host, integral, primeP[0], number_field_places.Places.At(K, basis)))
			}))
		relative := a.Have(
			"so P has relative index 1 over itself",
			"nf_rel_e(K, K, P, P) = 1",
			ByArith(positive, number_field_places.NfRelEDef))

		inside := a.Have(
			"P lies in 𝒪",
			"P ⊆ «O»",
			By(idealP[2], ring_ideal.IdealSubset))
		timesO := a.Have(
			"P·𝒪 = P",
			"ideal_mul(«R», P, «O») = P",
			By(
				inside,
				idealP[2],
				ring_ideal.IdealMulOne.Read(ringO).At(P),
				ring_ideal.IdealMulComm.Read(ringO).At(P, O),
				set_order.SubsetRefl.At(O)))
		successor := a.Have(
			"1 is the successor of 0",
			"suc(0) = 1",
			ByArith())
		firstPower := a.Have(
			"so P¹ = P",
			"ideal_pow(«R», P, 1) = P",
			By(
				timesO,
				successor,
				ring_ideal.IdealPowSuc.At(R, P, a.TermAs[Nat]("0")),
				ring_ideal.IdealPowZero.At(R, P)))
		nonzero := a.Have(
			"p is not zero",
			"complex_of_real(&p) ≠ complex_of_real(&0)",
			ByArith(prime, nat_prime.PrimeAtLeastTwo.At(p)))
		integer := a.Have(
			"p is an integer of K",
			"complex_of_real(&p) ∈ nf_integers(K).carrier",
			BySets(primeP[1], inside))

		inFirst := a.Have(
			"p lies in P¹",
			"complex_of_real(&p) ∈ ideal_pow(nf_integers(K), ideal_span(nf_integers(K), P), 1)",
			By(Normalized, span, primeP[1], firstPower, integersRing))
		lower := a.Have(
			"so p has order at least 1 at P",
			"&1 ≤ nf_order(K, P, complex_of_real(&p))",
			ByArith(powers.At(a.TermAs[Nat]("1"), pC), integer, inFirst, inFibre, relative, nonzero))
		W, outside := a.ObtainAs[Set[Complex]](
			"p is not in P², so some prime over P sees p with order below 2",
			"∃W:set(complex). "+
				"    W ∈ nf_fibre(K, K, P) ∧ ¬(&(2 * nf_rel_e(K, K, P, W)) ≤ nf_order(K, W, complex_of_real(&p)))",
			By(powers.At(a.TermAs[Nat]("2"), pC), integer, notSquare, span))
		witness := a.Conjuncts(
			outside,
			"W lies over P",
			"p has order below 2·e(W/P) at W")
		upper := a.Have(
			"that prime is P, so p has order below 2 at P",
			"nf_order(K, P, complex_of_real(&p)) < &2",
			ByArith(witness[1], onlyP.At(W), witness[0], relative))
		a.Show(
			"so the order is 1, and e(P) = 1",
			ByArith(index, lower, upper, int_embed.OfNumRetract.At(a.TermAs[Nat]("1"))))
	}),
})}

// DiscriminantRamification — every rational prime p not dividing the
// discriminant d_K of the host field is unramified, and only finitely many
// primes ramify. For a prime P above a prime q: if q lies in P², q divides d_K
// (RamifiedDividesDiscriminant); otherwise e(P) = 1 (UnramifiedUnlessSquare).
// So a ramified prime divides the nonzero integer d_K, which has finitely many
// prime divisors.
var DiscriminantRamification = discriminantRamificationThm{family.Add(registry.ProofEntry{
	Name: "DiscriminantRamification",
	Key:  "prop_b8e38714c3f8b8ff",
	Reading: "Every rational prime outside the integral discriminant " +
		"is unramified. The exceptional primes form a finite set.",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(complex). ∀p:num.",
		Hypotheses: []string{
			"nf_host(K)",
			"nat_prime(p)",
			"¬(int_of_num(p) ∣ integer_field_discriminant(K))",
		},
		Conclusion: "nf_unramified(K, p) ∧ finite({q:num | nat_prime(q) ∧ ¬nf_unramified(K, q)})",
	}, func(
		a *Argument,
		K *Expr[FieldOps[Complex]],
		p *Expr[Nat],
		host, prime, coprime Fact,
	) {
		d := a.TermAs[Int]("integer_field_discriminant(K)")
		absD := a.TermAs[Int]("|integer_field_discriminant(K)|")
		n := a.TermAs[Nat]("num_of_int(|integer_field_discriminant(K)|)")

		numberField := a.Have(
			"the host field is a number field",
			"number_field(K)",
			By(host, number_field_places.NfHostDef))
		fieldK := a.Have(
			"a number field is a field",
			"field_on(K)",
			By(numberField, number_field.NumberFieldDef))
		ramifiedDivides := a.Have(
			"a prime q in P², P a prime of the host above q, divides d_K",
			Statement{
				Binders: "∀q:num. ∀P:set(complex).",
				Hypotheses: []string{
					"nat_prime(q)",
					"P ∈ nf_above(K, q)",
					"complex_of_real(&q) ∈ ideal_pow(nf_integers(K), P, 2)",
				},
				Conclusion: "&q ∣ integer_field_discriminant(K)",
			},
			Derive(func(b *Argument) {
				q := b.FixAs[Nat]("q")
				P := b.FixAs[Set[Complex]]("P")
				given := b.Conjuncts(
					b.Assume(),
					"q is prime",
					"P lies above q",
					"q lies in P²")
				prime := b.Have(
					"P is a nonzero prime of the integers",
					"nf_prime(K, P)",
					BySets(given[1], number_field_places.NfAboveDef))
				maximal := b.Have(
					"so P is maximal",
					"maximal_ideal(restrict_ring(field_ring(K), ring_of_integers(field_ring(K))), P)",
					By(
						host,
						prime,
						number_field_places.NonzeroPrimeMaximal.At(K, P),
						number_field_places.NfIntegersDef))
				integer := b.Have(
					"the integer q of K is the complex number q",
					"integer_map(field_ring(K), &q) = complex_of_real(&q)",
					By(Normalized, host, number_field_places.HostOperations.At(K), real_int.OfNumBridge.At(q)))
				b.Show(
					"q in P² makes q divide d_K",
					By(
						numberField,
						given[0],
						maximal,
						given[2],
						integer,
						number_field_places.NfIntegersDef,
						different.RamifiedDividesDiscriminant.Read(fieldK).At(q, P)))
			}))
		unramified := a.Have(
			"every prime outside d_K is unramified",
			"∀q:num. nat_prime(q) ∧ ¬(&q ∣ integer_field_discriminant(K)) ⇒ nf_unramified(K, q)",
			Derive(func(b *Argument) {
				b.FixAs[Nat]("q")
				given := b.Assume()
				b.Show(
					"a prime P above q with q in P² would make q divide d_K, so q ∉ P² and e(P) = 1",
					By(given, host, number_field_places.NfUnramifiedDef, ramifiedDivides, UnramifiedUnlessSquare))
			}))

		basis, integral := a.UnpackAs[Fun[Nat, Complex]](
			GroupPremises(host, number_field_places.HostIntegralBasis.At(K)), "b")
		nonzero := a.Have(
			"d_K is nonzero",
			"integer_field_discriminant(K) ≠ &0",
			By(
				numberField,
				integral,
				discriminant.IntegralBasisDiscriminantIndependent.Read(fieldK).At(
					a.TermAs[Nat]("nf_degree(K)"), basis)))
		absolute := a.Have(
			"so |d_K| is a nonzero natural number",
			"num_of_int(|integer_field_discriminant(K)|) ≠ 0",
			ByArith(nonzero, int_embed.NumOfIntSection.At(absD), int_ring.AbsNonneg.At(d)))
		divisors := a.Have(
			"with finitely many prime divisors",
			"finite({q:num | nat_prime(q) ∧ q ∣ num_of_int(|integer_field_discriminant(K)|)})",
			By(absolute, nat_prime.PrimeDivisorsFinite.At(n)))
		ramifiedDivide := a.Have(
			"a ramified prime divides d_K",
			"∀q:num. nat_prime(q) ∧ ¬nf_unramified(K, q) ⇒ q ∣ num_of_int(|integer_field_discriminant(K)|)",
			Derive(func(b *Argument) {
				q := b.FixAs[Nat]("q")
				given := b.Assume()
				b.Show(
					"or it would be unramified",
					By(
						Normalized,
						unramified.At(q),
						given,
						int_divides.OfNumDivides.At(q, n),
						int_embed.NumOfIntSection.At(absD),
						int_ring.AbsNonneg.At(d),
						int_divides.AbsDividend.At(b.TermAs[Int]("int_of_num(q)"), d)))
			}))
		ramified := a.Have(
			"so the ramified primes are among the prime divisors of |d_K|",
			"{q:num | nat_prime(q) ∧ ¬nf_unramified(K, q)} ⊆ "+
				"{q:num | nat_prime(q) ∧ q ∣ num_of_int(|integer_field_discriminant(K)|)}",
			BySets(ramifiedDivide))
		a.Show(
			"p is unramified, and the ramified primes form a finite set",
			By(unramified.At(p), prime, coprime, divisors, ramified, finite_set.FiniteSubset))
	}),
})}
