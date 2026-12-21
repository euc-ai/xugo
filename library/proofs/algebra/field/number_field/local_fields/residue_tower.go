// residue_tower.go — the residue rings of the completion at a nonzero
// prime: the order of an integer reads its membership in the powers of the
// prime, the completion's integers reduce onto the integers modulo each
// power, and finitely many residues at every level make the closed unit
// ball sequentially compact.

package local_fields

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field_completion"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/ideal_norm"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/integral_closure"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_places/number_field_places"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_places/relative_primes"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_ideals"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/ring_of_integers"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/quotient_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/fractional_ideal"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ideal_colength"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ideal_factorization"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/quotient_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_ideal"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_field"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/relations/equivalence"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/registry"
)

// IntegersDedekindAtPrime — the integers 𝒪 of a number field K form a
// Dedekind subring of K, a commutative ring, and a nonzero prime P is a
// nonzero maximal invertible ideal of 𝒪. K is the field of fractions of 𝒪; a
// nonzero ideal of 𝒪 has finite index, which bounds its height; a prime of
// finite index is maximal.
var IntegersDedekindAtPrime = integersDedekindAtPrimeThm{family.Add(registry.ProofEntry{
	Name: "IntegersDedekindAtPrime",
	Key:  "prop_67858ee6e8372a5b",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(complex). ∀P:set(complex).",
		Hypotheses: []string{
			"nf_host(K)",
			"nf_prime(K, P)",
		},
		Conclusion: "number_field(K) ∧ " +
			"field_on(K) ∧ " +
			"dedekind_subring(K, «O») ∧ " +
			"comm_ring_on(«R») ∧ " +
			"maximal_ideal(«R», P) ∧ " +
			"P ≠ {K.zero} ∧ " +
			"invertible_fractional(field_ring(K), «O», P)",
		Abbrev: Abbrev{
			{Name: "O", Text: "ring_of_integers(field_ring(K))"},
			{Name: "R", Text: "restrict_ring(field_ring(K), «O»)"},
		},
	}, func(a *Argument, K *Expr[FieldOps[Complex]], P *Expr[Set[Complex]], host, prime Fact) {
		integers := a.TermAs[Set[Complex]]("«O»")
		ring := a.TermAs[module_record.RingOps[Complex]]("«R»")

		numberField := a.Have(
			"K is a number field",
			"number_field(K)",
			By(host, number_field_places.NfHostDef))
		fieldK := a.Have(
			"so a field",
			"field_on(K)",
			By(numberField, number_field.NumberFieldDef))
		subring := a.Have(
			"the algebraic integers form a subring of K",
			"subring(field_ring(K), «O»)",
			By(numberField, integral_closure.IntegralClosureSubring.Read(fieldK)))
		integerRing := a.Have(
			"so 𝒪 is a commutative ring",
			"comm_ring_on(«R»)",
			By(subring, comm_ring.SubringRingOn.Read(field.RingOn.Read(fieldK)).At(integers)))
		primeParts := a.Conjuncts(
			a.Have(
				"P is a nonzero prime ideal of 𝒪",
				"prime_ideal(«R», P) ∧ P ≠ {K.zero}",
				By(
					host,
					prime,
					number_field_places.NfPrimeDef,
					number_field_places.NfIntegersDef,
					number_field_places.HostOperations.At(K))),
			"P is prime",
			"P is not zero")
		heights := a.Have(
			"every nonzero ideal of 𝒪 has finite index, so finite height",
			"∀H:set(complex). ring_ideal(«R», H) ∧ H ≠ {K.zero} ⇒ finite_ideal_height(«R», H)",
			Derive(func(b *Argument) {
				H := b.FixAs[Set[Complex]]("H")
				nonzero := b.Assume()
				b.Show(
					"a finite quotient bounds the ideal height",
					By(
						numberField,
						nonzero,
						integerRing,
						ring_of_integers.NonzeroIdealFiniteIndex.Read(fieldK).At(H),
						ideal_factorization.FiniteQuotientIdealHeight.At(ring, H)))
			}))
		invertible := a.Have(
			"every nonzero maximal ideal of 𝒪 is invertible",
			Statement{
				Binders: "∀m:set(complex).",
				Hypotheses: []string{
					"maximal_ideal(«R», m)",
					"m ≠ {K.zero}",
				},
				Conclusion: "invertible_fractional(field_ring(K), «O», m)",
			},
			Derive(func(b *Argument) {
				m := b.FixAs[Set[Complex]]("m")
				nonzero := b.Assume()
				b.Show(
					"nonzero ideals of a number ring are invertible",
					By(
						numberField,
						nonzero,
						number_ideals.NumberRingFactorization.Read(fieldK).At(m),
						ring_ideal.MaximalIdealIdeal))
			}))
		maximal := a.Have(
			"P has finite index, so it is maximal",
			"maximal_ideal(«R», P)",
			By(
				integerRing,
				numberField,
				primeParts[0],
				primeParts[1],
				quotient_ring.FiniteIndexPrimeMaximal.At(ring, P),
				ring_of_integers.NonzeroIdealFiniteIndex.Read(fieldK).At(P),
				ring_ideal.PrimeIdealDef))
		fractions := a.Have(
			"K is the field of fractions of 𝒪",
			"fraction_field_carrier(field_ring(K), «O»)",
			By(numberField, ring_of_integers.RingOfIntegersFractionField.Read(fieldK)))
		dedekind := a.Have(
			"so 𝒪 is a Dedekind subring of K",
			"dedekind_subring(K, «O»)",
			Simp(Fwd(ideal_factorization.DedekindSubringDef)),
			By(subring, fractions, heights, invertible))
		a.Show(
			"and so P is invertible",
			By(numberField, fieldK, dedekind, integerRing, maximal, primeParts[1], invertible.At(P)))
	}),
})}

// PrimePowerByOrder — a nonzero integer x lies in the r-th power of a
// nonzero prime P exactly when its order at P is at least r. Pʳ is the
// ideal with exponent r at P and none elsewhere, and x𝒪 factors with
// exponent vector u, u(P) being the order of x. As x𝒪 is the least ideal
// holding x, x lies in Pʳ exactly when x𝒪 ⊆ Pʳ, that is when u dominates
// the exponents of Pʳ: when r ≤ u(P).
var PrimePowerByOrder = primePowerByOrderThm{family.Add(registry.ProofEntry{
	Name: "PrimePowerByOrder",
	Key:  "prop_e332f3f923457fe7",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(complex). ∀P:set(complex). ∀r:num. ∀x:complex.",
		Hypotheses: []string{
			"nf_host(K)",
			"nf_prime(K, P)",
			"x ∈ nf_integers(K).carrier",
			"x ≠ K.zero",
		},
		Conclusion: "x ∈ ideal_pow(nf_integers(K), P, r) ⇔ r ≤ nf_order(K, P, x)",
		Abbrev: Abbrev{
			{Name: "O", Text: "ring_of_integers(field_ring(K))"},
			{Name: "R", Text: "restrict_ring(field_ring(K), «O»)"},
			{Name: "Pr", Text: "ideal_pow(«R», P, r)"},
			{Name: "rP", Text: "λm:set(complex). COND(m = P, r, 0)"},
			{Name: "xO", Text: "image(K.mul(x), «O»)"},
		},
	}, func(
		a *Argument,
		K *Expr[FieldOps[Complex]],
		P *Expr[Set[Complex]],
		host, prime Fact,
		r *Expr[Nat],
		x *Expr[Complex],
		integral, nonzero Fact,
	) {
		integers := a.TermAs[Set[Complex]]("«O»")
		ring := a.TermAs[module_record.RingOps[Complex]]("«R»")
		power := a.TermAs[Set[Complex]]("«Pr»")
		delta := a.TermAs[Fun[Set[Complex], Nat]]("«rP»")
		principal := a.TermAs[Set[Complex]]("«xO»")

		dedekind := a.Conjuncts(
			GroupPremises(host, prime, IntegersDedekindAtPrime.At(K, P)),
			"K is a number field",
			"K is a field",
			"𝒪 is a Dedekind subring of K",
			"𝒪 is a commutative ring",
			"P is maximal",
			"P is not zero",
			"P is invertible")
		conditions := a.Conjuncts(
			a.Unfolded(dedekind[2], ideal_factorization.DedekindSubringDef),
			"𝒪 is a subring of K",
			"K is the field of fractions of 𝒪",
			"nonzero ideals of 𝒪 have finite height",
			"nonzero maximal ideals of 𝒪 are invertible")
		fieldK := dedekind[1]
		subring := conditions[0]
		integerRing := dedekind[3]
		idealP := a.Have(
			"P is an ideal of 𝒪",
			"ring_ideal(«R», P)",
			By(dedekind[4], ring_ideal.MaximalIdealIdeal))
		powerIdeal := a.Have(
			"so is Pʳ",
			"ring_ideal(«R», «Pr»)",
			By(integerRing, idealP, ring_ideal.IdealPowIdeal.At(ring, P, r)))

		// Pʳ is the product with exponent r at P and none elsewhere.
		finiteSupport := a.Have(
			"δ vanishes off P, so has finite support",
			"finite(fun_support(0, «rP»))",
			By(
				a.Have(
					"δ vanishes off P",
					"fun_support(0, «rP») ⊆ {P}",
					BySets()),
				finite_set.FiniteSubset,
				finite_set.FiniteSing))
		supported := a.Have(
			"δ is supported on P, a maximal invertible ideal",
			Statement{
				Binders: "∀m:set(complex).",
				Hypotheses: []string{
					"«rP»(m) ≠ 0",
				},
				Conclusion: "maximal_ideal(«R», m) ∧ invertible_fractional(field_ring(K), «O», m)",
			},
			By(dedekind[4], dedekind[6]))
		// The principal ideal x𝒪 and its factorization.
		xInteger := a.Have(
			"x is an algebraic integer",
			"x ∈ «O»",
			By(integral, number_field_places.NfIntegersDef))
		xInField := a.Have(
			"x lies in K",
			"x ∈ K.carrier",
			BySets(subring, xInteger, comm_ring.SubringSubset, field.FieldRingDef))
		operations := a.Have(
			"K computes with ℂ's operations",
			"K.mul = complex_mul ∧ K.zero = &0 ∧ K.one = &1",
			By(host, number_field_places.HostOperations.At(K)))
		xm := a.MemberOf[on.Any](x, xInField)
		submodule := a.Have(
			"x𝒪 is an 𝒪-submodule of K",
			"submodule(«R», regular_module(field_ring(K)), «xO»)",
			By(
				subring,
				fractional_ideal.SubringSubmodule.Read(fieldK).At(integers, integers),
				fractional_ideal.ScaleSubmodule.Read(fieldK).At(integers, integers, xm),
				set_order.SubsetRefl))
		ideal := a.Have(
			"lying in 𝒪, it is an ideal of 𝒪",
			"ring_ideal(«R», «xO»)",
			By(
				subring,
				submodule,
				a.Have(
					"x𝒪 lies in 𝒪",
					"«xO» ⊆ «O»",
					BySets(subring, xInteger, comm_ring.SubringMul, field.FieldRingDef)),
				fractional_ideal.IntegralIdealFractional.Read(fieldK).At(integers, principal)))
		unit := a.Have(
			"1 is an algebraic integer",
			"complex_of_real(&1) ∈ «O»",
			By(
				subring,
				operations,
				comm_ring.SubringOne.At(a.TermAs[module_record.RingOps[Complex]]("field_ring(K)"), integers),
				field.FieldRingDef))
		holdsX := a.Have(
			"x = x·1 lies in x𝒪",
			"x ∈ «xO»",
			BySets(
				unit,
				a.Have(
					"x = x·1",
					"x = x * complex_of_real(&1)",
					ByArith()),
				operations))
		u, factorization := a.ObtainAs[Fun[Set[Complex], Nat]](
			"factor x𝒪 into nonzero invertible maximal ideals",
			"∃u:(set(complex) → num). "+
				"    finite(fun_support(0, u)) ∧ "+
				"    (∀m:set(complex). "+
				"        u(m) ≠ 0 ⇒ "+
				"        maximal_ideal(«R», m) ∧ m ≠ {K.zero} ∧ invertible_fractional(field_ring(K), «O», m)) ∧ "+
				"    «xO» = ideal_exponent_product(«R», u)",
			By(
				subring,
				ideal,
				a.Have(
					"x𝒪 is not zero, as it holds x",
					"«xO» ≠ {K.zero}",
					BySets(holdsX, nonzero)),
				conditions[2].At(principal),
				a.Have(
					"every maximal ideal containing x𝒪 is invertible, holding x ≠ 0",
					"∀m:set(complex). maximal_ideal(«R», m) ∧ «xO» ⊆ m ⇒ invertible_fractional(field_ring(K), «O», m)",
					Derive(func(b *Argument) {
						m := b.FixAs[Set[Complex]]("m")
						above := b.Assume()
						b.Show(
							"m holds x ≠ 0, so m is not zero, and is invertible",
							By(
								above,
								b.Have(
									"m holds x ≠ 0, so m is not zero",
									"m ≠ {K.zero}",
									BySets(above, holdsX, nonzero)),
								conditions[3].At(m)))
					})),
				ideal_factorization.IdealFactorizationExists.Read(fieldK).At(integers, principal)))
		f := a.Conjuncts(
			factorization,
			"u has finite support",
			"u is supported on nonzero invertible maximal ideals",
			"x𝒪 is the product of u")
		exponents := a.Have(
			"the exponents of x𝒪 are u",
			"fractional_exponents(field_ring(K), «O», ideal_exponent_product(«R», u)) = "+
				"(λm:set(complex). int_of_num(u(m)))",
			By(
				dedekind[2],
				f[0],
				f[1],
				ideal_factorization.IntegralProductExponents.Read(fieldK).At(integers, u)))
		order := a.Have(
			"so x has order u(P) at P",
			"nf_order(K, P, x) = &u(P)",
			By(f[2], exponents, number_field_places.NfOrderDef, number_field_places.NfIntegersDef))

		// x ∈ Pʳ ⇔ x𝒪 ⊆ Pʳ ⇔ δ ≤ u ⇔ r ≤ u(P).
		absorbs := a.Have(
			"an ideal holding x holds x𝒪",
			"x ∈ «Pr» ⇒ «xO» ⊆ «Pr»",
			Derive(func(b *Argument) {
				inPower := b.Assume()
				b.Do(Simp(Fwd(set_basic.SubsetDef)))
				b.FixAs[Complex]("y")
				multiple := b.Assume()
				o, factor := b.ObtainAs[Complex](
					"y = x·o for an algebraic integer o",
					"∃o:complex. o ∈ «O» ∧ y = x * o",
					BySets(multiple, operations))
				oParts := b.Conjuncts(
					factor,
					"o is an algebraic integer",
					"y = x·o")
				absorbed := b.Have(
					"o·x lies in the ideal Pʳ",
					"K.mul(o, x) ∈ «Pr»",
					By(powerIdeal, oParts[0], inPower, ring_ideal.IdealMul.At(ring, power, o, x)))
				b.Show(
					"and y = o·x",
					By(
						absorbed,
						b.Have(
							"y = o·x",
							"y = K.mul(o, x)",
							ByArith(oParts[1], operations))))
			}))
		byExponents := a.Have(
			"x𝒪 ⊆ Pʳ exactly when u dominates δ",
			"«xO» ⊆ «Pr» ⇔ (∀m:set(complex). «rP»(m) ≤ u(m))",
			By(
				subring,
				f[0],
				f[1],
				finiteSupport,
				supported,
				f[2],
				integerRing,
				idealP,
				ideal_factorization.IdealPowExponentProduct.At(ring, P, r),
				ideal_factorization.IdealContainmentByExponents.Read(fieldK).At(integers, u, delta)))
		atP := a.Have(
			"u dominates δ exactly when r ≤ u(P)",
			"(∀m:set(complex). «rP»(m) ≤ u(m)) ⇔ r ≤ u(P)",
			Derive(func(b *Argument) {
				b.Iff()
				b.Forward(
					"read at P",
					func(c *Argument, dominates Fact) {
						c.Show(
							"δ(P) = r",
							By(dominates.At(P)))
					})
				b.Backward(
					"off P, δ vanishes",
					func(c *Argument, large Fact) {
						c.FixAs[Set[Complex]]("m")
						c.Cases(c.Term("m = P"))
						c.When(
							"at P, δ is r",
							func(d *Argument, isP Fact) {
								d.Show(
									"r ≤ u(P)",
									ByArith(large, isP))
							})
						c.Otherwise(
							"off P, δ is zero",
							func(d *Argument, offP Fact) {
								d.Show(
									"0 ≤ u(m)",
									ByArith(offP))
							})
					})
			}))
		a.Show(
			"x ∈ Pʳ ⇔ x𝒪 ⊆ Pʳ ⇔ r ≤ u(P), the order of x",
			By(
				absorbs,
				holdsX,
				byExponents,
				atP,
				a.Have(
					"r ≤ ord(x) exactly when r ≤ u(P)",
					"r ≤ nf_order(K, P, x) ⇔ r ≤ u(P)",
					ByArith(order)),
				number_field_places.NfIntegersDef,
				set_basic.SubsetDef))
	}),
})}

// AdicIdealOfIntegers — an integer x maps into the r-th ideal of the
// completion exactly when x lies in Pʳ. For x = 0 both hold. Otherwise the
// image of x is a nonzero element of the completion whose order is the order
// of x, and an integer of order at least r is what Pʳ holds.
var AdicIdealOfIntegers = adicIdealOfIntegersThm{family.Add(registry.ProofEntry{
	Name: "AdicIdealOfIntegers",
	Key:  "prop_40bfd987e6c40e10",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(complex). ∀P:set(complex). ∀r:num. ∀x:complex.",
		Hypotheses: []string{
			"nf_host(K)",
			"nf_prime(K, P)",
			"x ∈ nf_integers(K).carrier",
		},
		Conclusion: "adic_map(K, P, x) ∈ adic_ideal(K, P, r) ⇔ x ∈ ideal_pow(nf_integers(K), P, r)",
		Abbrev: Abbrev{
			{Name: "O", Text: "ring_of_integers(field_ring(K))"},
			{Name: "R", Text: "restrict_ring(field_ring(K), «O»)"},
		},
	}, func(
		a *Argument,
		K *Expr[FieldOps[Complex]],
		P *Expr[Set[Complex]],
		host, prime Fact,
		r *Expr[Nat],
		x *Expr[Complex],
		integral Fact,
	) {
		ring := a.TermAs[module_record.RingOps[Complex]]("«R»")
		power := a.TermAs[Set[Complex]]("ideal_pow(«R», P, r)")
		model := a.Conjuncts(
			a.Unfolded(GroupPremises(host, prime, AdicModelChosen.At(K, P)), AdicModelDef),
			"the completion is a field",
			"its order is a valuation",
			"K embeds into it",
			"the embedding keeps the order of K",
			"K is dense in it",
			"it is complete")
		dedekind := a.Conjuncts(
			GroupPremises(host, prime, IntegersDedekindAtPrime.At(K, P)),
			"K is a number field",
			"K is a field",
			"𝒪 is a Dedekind subring of K",
			"𝒪 is a commutative ring",
			"P is maximal",
			"P is not zero",
			"P is invertible")
		subring := a.Have(
			"𝒪 is a subring of K",
			"subring(field_ring(K), «O»)",
			By(dedekind[2], ideal_factorization.DedekindSubringDef))
		xInField := a.Have(
			"x lies in K",
			"x ∈ K.carrier",
			BySets(
				subring,
				integral,
				number_field_places.NfIntegersDef,
				comm_ring.SubringSubset,
				field.FieldRingDef))
		xm := a.MemberOf[on.Any](x, xInField)
		powerIdeal := a.Have(
			"Pʳ is an ideal of 𝒪",
			"ring_ideal(«R», ideal_pow(«R», P, r))",
			By(dedekind[3], dedekind[4], ring_ideal.MaximalIdealIdeal, ring_ideal.IdealPowIdeal.At(ring, P, r)))
		a.Cases(a.Term("x = K.zero"))
		a.When(
			"x = 0: its image 0 lies in every ideal of the completion, and 0 in Pʳ",
			func(b *Argument, zero Fact) {
				image := b.Have(
					"the image of 0 is 0",
					"adic_map(K, P, x) = adic_field(K, P).zero",
					By(zero, ring_homomorphism.MapZero.Read(model[2]), field.FieldRingDef))
				inIdeal := b.Have(
					"0 lies in the r-th ideal",
					"adic_field(K, P).zero ∈ adic_ideal(K, P, r)",
					Simp(Fwd(AdicIdealDef), Fwd(field_completion.AdicBallDef)),
					By(comm_ring.ZeroIn.Read(field.RingOn.Read(model[0]))))
				inPower := b.Have(
					"0 lies in Pʳ",
					"x ∈ ideal_pow(nf_integers(K), P, r)",
					By(zero, powerIdeal, ring_ideal.IdealZero.At(ring, power), number_field_places.NfIntegersDef))
				b.Show(
					"both sides hold",
					By(Normalized, image, inIdeal, inPower))
			})
		a.Otherwise(
			"x ≠ 0: its image has the order of x, and Pʳ holds the integers of order at least r",
			func(b *Argument, nonzero Fact) {
				image := b.Have(
					"the image of x is a nonzero element of the completion",
					"adic_map(K, P, x) ∈ adic_field(K, P).carrier ∧ adic_map(K, P, x) ≠ adic_field(K, P).zero",
					By(
						dedekind[1],
						model[0],
						nonzero,
						xm,
						ring_homomorphism.MapIn.Read(model[2]).At(xm),
						ring_homomorphism.ZeroIffImageZero.Read(model[2]).At(xm),
						ring_homomorphism.FieldHomomorphismInjective.Inst(
							TypeBinder.BindA[Complex](), TypeBinder.BindB[Complex]()).At(
							K,
							b.TermAs[FieldOps[Complex]]("adic_field(K, P)"),
							b.TermAs[Fun[Complex, Complex]]("adic_map(K, P)")),
						field.FieldRingDef))
				order := b.Have(
					"its order is the order of x",
					"adic_order(K, P, adic_map(K, P, x)) = nf_order(K, P, x)",
					By(model[3].At(x), nonzero, xInField))
				b.Do(Simp(Fwd(AdicIdealDef), Fwd(field_completion.AdicBallDef)))
				b.Show(
					"so it lies in the r-th ideal exactly when r ≤ ord(x), that is when x ∈ Pʳ",
					By(image, order, GroupPremises(host, prime, integral, nonzero, PrimePowerByOrder.At(K, P, r, x))))
			})
	}),
})}

// AdicIntegersDense — every element y of the valuation ring of the
// completion is congruent to an integer modulo the r-th ideal. Density gives
// z in K with y − z in the r-th ideal, so z = y − (y − z) lies in the
// valuation ring: z is zero or of order at least 0, which puts it in the
// localization of 𝒪 at P. Inverting denominators modulo Pʳ gives an integer a
// with z = a or ord(z − a) ≥ r, so z − a lies in the r-th ideal too, and
// y − a = (y − z) + (z − a).
var AdicIntegersDense = adicIntegersDenseThm{family.Add(registry.ProofEntry{
	Name: "AdicIntegersDense",
	Key:  "prop_4e2261468a7c3976",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(complex). ∀P:set(complex). ∀r:num. ∀y:complex.",
		Hypotheses: []string{
			"nf_host(K)",
			"nf_prime(K, P)",
			"y ∈ adic_ideal(K, P, 0)",
		},
		Conclusion: "∃x:complex. " +
			"    x ∈ nf_integers(K).carrier ∧ adic_field(K, P).sub(y, adic_map(K, P, x)) ∈ adic_ideal(K, P, r)",
		Abbrev: Abbrev{
			{Name: "B", Text: "adic_ball(adic_field(K, P), adic_order(K, P), r)"},
			{Name: "B0", Text: "adic_ball(adic_field(K, P), adic_order(K, P), 0)"},
			{Name: "d", Text: "adic_field(K, P).sub(y, adic_map(K, P, z))"},
			{Name: "e", Text: "adic_field(K, P).sub(adic_map(K, P, z), adic_map(K, P, a))"},
		},
	}, func(
		a *Argument,
		K *Expr[FieldOps[Complex]],
		P *Expr[Set[Complex]],
		host, prime Fact,
		r *Expr[Nat],
		y *Expr[Complex],
		valuationRing Fact,
	) {
		completion := a.TermAs[FieldOps[Complex]]("adic_field(K, P)")
		order := a.TermAs[Fun[Complex, Int]]("adic_order(K, P)")
		model := a.Conjuncts(
			a.Unfolded(GroupPremises(host, prime, AdicModelChosen.At(K, P)), AdicModelDef),
			"the completion is a field",
			"its order is a valuation",
			"K embeds into it",
			"the embedding keeps the order of K",
			"K is dense in it",
			"it is complete")
		completionField := model[0]
		valuation := model[1]
		embedding := model[2]
		fieldK := a.Have(
			"K is a field",
			"field_on(K)",
			By(host, number_field_places.NfHostDef, number_field.NumberFieldDef))
		inBall := a.Have(
			"y lies in the closed unit ball",
			"y ∈ «B0»",
			By(valuationRing, AdicIdealDef))
		yIn := a.Have(
			"so in the completion",
			"y ∈ adic_field(K, P).carrier",
			By(a.Simplified(valuationRing, Fwd(AdicIdealDef), Fwd(field_completion.AdicBallDef))))

		// Density: z in K with y − z in the r-th ball, z itself in the unit ball.
		z, near := a.ObtainAs[Complex](
			"K is dense: some z in K has y − z in the r-th ball",
			"∃z:complex. z ∈ K.carrier ∧ adic_field(K, P).sub(y, adic_map(K, P, z)) ∈ «B»",
			By(model[4].At(y, r), yIn))
		zParts := a.Conjuncts(
			near,
			"z lies in K",
			"y − z lies in the r-th ball")
		zm := a.MemberOf[on.Any](z, zParts[0])
		zImage := a.Have(
			"the image of z lies in the completion",
			"adic_map(K, P, z) ∈ adic_field(K, P).carrier",
			By(zm, ring_homomorphism.MapIn.Read(embedding).At(zm), field.FieldRingDef))
		dInBall := a.Have(
			"y − z lies in the unit ball, the balls shrinking as the radius grows",
			"«d» ∈ «B0»",
			ByArith(
				zParts[1],
				field_completion.AdicBallMono.At(
					completion, order, a.TermAs[Nat]("0"), r, a.TermAs[Complex]("«d»"))))
		zInBall := a.Have(
			"z = y − (y − z), a difference of two elements of the unit ball, so z is in it",
			"adic_map(K, P, z) ∈ «B0»",
			By(
				a.Have(
					"z = y − (y − z)",
					"adic_map(K, P, z) = adic_field(K, P).sub(y, «d»)",
					ByArith(completionField, yIn, zImage)),
				a.Have(
					"y − (y − z) lies in the unit ball",
					"adic_field(K, P).sub(y, «d») ∈ «B0»",
					By(
						valuation,
						inBall,
						dInBall,
						field_completion.AdicBallClosed.Read(completionField).At(
							order, a.TermAs[Nat]("0"), y, a.TermAs[Complex]("«d»"))))))
		zIntegralAtP := a.Have(
			"so z is 0 or of order at least 0 at P",
			"z = &0 ∨ &0 ≤ nf_order(K, P, z)",
			Derive(func(b *Argument) {
				b.Cases(b.Term("z = K.zero"))
				b.When(
					"z = 0",
					func(c *Argument, zero Fact) {
						c.Show(
							"K's zero is ℂ's",
							By(Normalized, zero, number_field_places.HostOperations.At(K), host))
					})
				b.Otherwise(
					"z ≠ 0: its image is nonzero, of the order of z",
					func(c *Argument, nonzero Fact) {
						imageNonzero := c.Have(
							"the image of z is not 0, K embedding into the completion",
							"adic_map(K, P, z) ≠ adic_field(K, P).zero",
							By(
								fieldK,
								completionField,
								nonzero,
								zm,
								ring_homomorphism.ZeroIffImageZero.Read(embedding).At(zm),
								ring_homomorphism.FieldHomomorphismInjective.Inst(
									TypeBinder.BindA[Complex](), TypeBinder.BindB[Complex]()).At(
									K, completion, c.TermAs[Fun[Complex, Complex]]("adic_map(K, P)")),
								field.FieldRingDef))
						c.Show(
							"a nonzero element of the unit ball has order at least 0",
							By(
								c.Simplified(zInBall, Fwd(field_completion.AdicBallDef)),
								imageNonzero,
								model[3].At(z),
								nonzero,
								zParts[0]))
					})
			}))
		// Inverting denominators modulo Pʳ: an integer a with z ≡ a.
		local := a.Conjuncts(
			GroupPremises(
				a.Have(
					"K extends itself",
					"nf_extension(K, K)",
					By(host, number_field_places.NfExtensionDef, set_order.SubsetRefl)),
				prime,
				relative_primes.LocalizedIntegerModule.At(K, K, P)),
			"P has a uniformizer, and the localization at P holds the elements of order at least 0",
			"the localization is free over the localization at P",
			"an element of the localization is an integer modulo every power above P",
			"an integer lies in a power of P exactly when its orders above P are large",
			"the localization at P is a local ring",
			"a principal ideal domain",
			"and not a field")
		zLocal := a.Have(
			"z lies in the localization of 𝒪 at P",
			"z ∈ nf_localized(K, K, P)",
			By(local[0], zParts[0], zIntegralAtP))
		integer, approximant := a.ObtainAs[Complex](
			"an integer a agrees with z modulo Pʳ",
			"∃a:complex. "+
				"    a ∈ nf_integers(K).carrier ∧ "+
				"    (∀W:set(complex). W ∈ nf_fibre(K, K, P) ⇒ z = a ∨ r ≤ nf_order(K, W, z - a))",
			By(local[2].At(r, z), zLocal))
		aParts := a.Conjuncts(
			approximant,
			"a is an integer",
			"a agrees with z modulo the r-th power of every prime above P")
		atP := a.Have(
			"in particular at P itself",
			"z = a ∨ r ≤ nf_order(K, P, z - a)",
			By(
				aParts[1].At(P),
				a.Have(
					"P lies above itself",
					"P ∈ nf_fibre(K, K, P)",
					BySets(prime, number_field_places.NfFibreDef))))
		subring := a.Have(
			"the algebraic integers form a subring of K",
			"subring(field_ring(K), ring_of_integers(field_ring(K)))",
			By(host, prime, IntegersDedekindAtPrime.At(K, P), ideal_factorization.DedekindSubringDef))
		aInField := a.Have(
			"a lies in K",
			"a ∈ K.carrier",
			BySets(
				aParts[0],
				subring,
				number_field_places.NfIntegersDef,
				comm_ring.SubringSubset,
				field.FieldRingDef))
		am := a.MemberOf[on.Any](integer, aInField)
		aImage := a.Have(
			"the image of a lies in the completion",
			"adic_map(K, P, a) ∈ adic_field(K, P).carrier",
			By(am, ring_homomorphism.MapIn.Read(embedding).At(am), field.FieldRingDef))
		difference := a.Have(
			"K subtracts as ℂ does",
			"K.sub(z, a) = z - a",
			By(
				Normalized,
				a.Have(
					"K is ℂ's field restricted to its carrier",
					"K = restrict_field(complex_field_ops, K.carrier)",
					By(host, number_field_places.NfHostDef)),
				field.RestrictFieldDef,
				complex_field.ComplexFieldOpsDef,
				field.FieldSubDef))
		differenceIn := a.Have(
			"z − a lies in K",
			"K.sub(z, a) ∈ K.carrier",
			By(zm, am, comm_ring.SubIn.Read(field.RingOn.Read(fieldK)).At(zm, am), field.FieldRingDef))
		mapsDifference := a.Have(
			"the image of z − a is the difference of the images",
			"adic_map(K, P, K.sub(z, a)) = «e»",
			By(zm, am, ring_homomorphism.MapSub.Read(embedding).At(zm, am), field.FieldRingDef))
		congruent := a.Have(
			"z − a lies in the r-th ball",
			"«e» ∈ «B»",
			Derive(func(b *Argument) {
				b.Cases(b.Term("z = a"))
				b.When(
					"z = a: the difference is 0",
					func(c *Argument, same Fact) {
						zero := c.Have(
							"the difference is 0",
							"«e» = adic_field(K, P).zero",
							ByArith(completionField, aImage, same))
						c.Do(Simp(Fwd(field_completion.AdicBallDef)))
						c.Show(
							"and 0 lies in every ball",
							By(zero, comm_ring.ZeroIn.Read(field.RingOn.Read(completionField))))
					})
				b.Otherwise(
					"z ≠ a: z − a has order at least r",
					func(c *Argument, distinct Fact) {
						dm := c.MemberOf[on.Any](c.TermAs[Complex]("K.sub(z, a)"), differenceIn)
						nonzero := c.Have(
							"z − a ≠ 0",
							"K.sub(z, a) ≠ K.zero",
							ByArith(distinct, difference, number_field_places.HostOperations.At(K), host))
						c.Do(Simp(Fwd(field_completion.AdicBallDef)))
						c.Show(
							"its image has the order of z − a, at least r",
							By(
								model[3].At(c.TermAs[Complex]("K.sub(z, a)")),
								nonzero,
								dm,
								difference,
								distinct,
								atP,
								mapsDifference,
								ring_homomorphism.MapIn.Read(embedding).At(dm),
								field.FieldRingDef))
					})
			}))
		split := a.Have(
			"y − a = (y − z) + (z − a)",
			"adic_field(K, P).sub(y, adic_map(K, P, a)) = adic_field(K, P).add(«d», «e»)",
			ByArith(completionField, yIn, zImage, aImage))
		sum := a.Have(
			"a sum of two elements of the r-th ball lies in it",
			"adic_field(K, P).add(«d», «e») ∈ «B»",
			By(
				valuation,
				zParts[1],
				congruent,
				field_completion.AdicBallClosed.Read(completionField).At(
					order, r, a.TermAs[Complex]("«d»"), a.TermAs[Complex]("«e»"))))
		a.Take(integer)
		a.Show(
			"so y − a lies in the r-th ideal",
			By(aParts[0], split, sum, AdicIdealDef))
	}),
})}

// PrimePowerNorm — the integers modulo Pʳ are finite in number, N(P)ʳ of
// them. By induction on r: P⁰ is 𝒪, of norm 1, and Pʳ⁺¹ is the product of
// Pʳ with the invertible ideal P, whose index is the product of the two
// indices.
var PrimePowerNorm = primePowerNormThm{family.Add(registry.ProofEntry{
	Name: "PrimePowerNorm",
	Key:  "prop_34353479170d99f1",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(complex). ∀P:set(complex). ∀r:num.",
		Hypotheses: []string{
			"nf_host(K)",
			"nf_prime(K, P)",
		},
		Conclusion: "finite(left_cosets(K.add, «O», ideal_pow(nf_integers(K), P, r))) ∧ " +
			"number_ideal_norm(field_ring(K), ideal_pow(nf_integers(K), P, r)) = " +
			"number_ideal_norm(field_ring(K), P) ^ r",
		Abbrev: Abbrev{
			{Name: "O", Text: "ring_of_integers(field_ring(K))"},
			{Name: "R", Text: "restrict_ring(field_ring(K), «O»)"},
		},
	}, func(a *Argument, K *Expr[FieldOps[Complex]], P *Expr[Set[Complex]], host, prime Fact) {
		integers := a.TermAs[Set[Complex]]("«O»")
		ring := a.TermAs[module_record.RingOps[Complex]]("«R»")
		dedekind := a.Conjuncts(
			GroupPremises(host, prime, IntegersDedekindAtPrime.At(K, P)),
			"K is a number field",
			"K is a field",
			"𝒪 is a Dedekind subring of K",
			"𝒪 is a commutative ring",
			"P is maximal",
			"P is not zero",
			"P is invertible")
		subring := a.Have(
			"𝒪 is a subring of K",
			"subring(field_ring(K), «O»)",
			By(dedekind[2], ideal_factorization.DedekindSubringDef))
		fieldK := dedekind[1]
		idealP := a.Have(
			"P is an ideal of 𝒪",
			"ring_ideal(«R», P)",
			By(dedekind[4], ring_ideal.MaximalIdealIdeal))
		finiteP := a.Have(
			"P has finite index",
			"finite(left_cosets(K.add, «O», P))",
			By(dedekind[0], idealP, dedekind[5], ring_of_integers.NonzeroIdealFiniteIndex.Read(fieldK).At(P)))
		a.Induct("r")
		a.Base(
			"P⁰ is 𝒪, of finite index 1",
			func(b *Argument) {
				whole := b.Have(
					"P⁰ is 𝒪",
					"ideal_pow(nf_integers(K), P, 0) = «O»",
					By(ring_ideal.IdealPowZero.At(ring, P), number_field_places.NfIntegersDef))
				b.Show(
					"𝒪 is a nonzero ideal of itself, of norm 1",
					By(
						Normalized,
						whole,
						dedekind[0],
						idealP,
						dedekind[5],
						ideal_norm.IdealNormPositive.Read(fieldK).At(P),
						b.Have(
							"𝒪 has finite index in itself, a nonzero ideal",
							"finite(left_cosets(K.add, «O», «O»))",
							By(
								dedekind[0],
								ring_ideal.CarrierIdeal.Read(dedekind[3]),
								b.Have(
									"𝒪 is not zero, holding P ≠ 0",
									"«O» ≠ {K.zero}",
									BySets(dedekind[5], ring_ideal.IdealSubset.At(ring, P), idealP, ring_ideal.IdealZero.At(ring, P))),
								ring_of_integers.NonzeroIdealFiniteIndex.Read(fieldK).At(integers))),
						nat_arith.NatPow))
			})
		a.Step(
			"Pʳ⁺¹ = Pʳ·P, and the index of a product by an invertible ideal multiplies",
			func(b *Argument, ih Fact) {
				r := b.TermAs[Nat]("r")
				previous := b.Conjuncts(
					ih,
					"Pʳ has finite index",
					"of norm N(P)ʳ")
				power := b.TermAs[Set[Complex]]("ideal_pow(«R», P, r)")
				powerIdeal := b.Have(
					"Pʳ is an ideal of 𝒪",
					"ring_ideal(«R», ideal_pow(«R», P, r))",
					By(dedekind[3], idealP, ring_ideal.IdealPowIdeal.At(ring, P, r)))
				product := b.Have(
					"Pʳ⁺¹ = Pʳ·P, a product of fractional ideals",
					"ideal_pow(nf_integers(K), P, r + 1) = fractional_mul(field_ring(K), «O», ideal_pow(«R», P, r), P)",
					By(
						nat_arith.Add1.At(r),
						ring_ideal.IdealPowSuc.At(ring, P, r),
						number_field_places.NfIntegersDef,
						ring_ideal.IdealMulComm.At(ring, P, power),
						ring_ideal.IdealSubset.At(ring, P),
						ring_ideal.IdealSubset.At(ring, power),
						dedekind[3],
						idealP,
						powerIdeal,
						subring,
						ideal_factorization.IntegralMulAsFractional.Read(fieldK).At(integers, power, P)))
				multiplied := b.Conjuncts(
					GroupPremises(
						subring,
						powerIdeal,
						idealP,
						dedekind[6],
						b.Have(
							"Pʳ has finite index",
							"finite(left_cosets(K.add, «O», ideal_pow(«R», P, r)))",
							By(previous[0], number_field_places.NfIntegersDef)),
						finiteP,
						ideal_colength.IdealIndexMultiplicative.Read(fieldK).At(integers, power, P)),
					"Pʳ·P has finite index",
					"the index of Pʳ·P is the product of the indices")
				norm := b.TermAs[Nat]("number_ideal_norm(field_ring(K), P)")
				productNorm := b.Have(
					"so N(Pʳ⁺¹) = N(P)ʳ·N(P)",
					"number_ideal_norm(field_ring(K), ideal_pow(nf_integers(K), P, r + 1)) = "+
						"number_ideal_norm(field_ring(K), P) ^ r * number_ideal_norm(field_ring(K), P)",
					By(
						product,
						multiplied[1],
						previous[1],
						number_field_places.NfIntegersDef,
						ideal_norm.NumberIdealNormAsIdealIndex))
				b.Show(
					"and Pʳ⁺¹ has finite index N(P)ʳ·N(P) = N(P)ʳ⁺¹",
					By(
						product,
						multiplied[0],
						productNorm,
						nat_arith.PowAdd.At(norm, r, b.TermAs[Nat]("1")),
						nat_arith.PowOne.At(norm),
						nat_arith.Add1.At(r)))
			})
	}),
})}

// AdicIdealCosets — on the valuation ring of the completion, lying in a
// coset of the n-th ideal is an equivalence. Each relation is a difference
// lying in the n-th ideal: x − x = 0, y − x is −(x − y), and z − x is
// (z − y) + (y − x).
var AdicIdealCosets = adicIdealCosetsThm{family.Add(registry.ProofEntry{
	Name: "AdicIdealCosets",
	Key:  "prop_85c41922fdff1b0",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(complex). ∀P:set(complex). ∀n:num.",
		Hypotheses: []string{
			"nf_host(K)",
			"nf_prime(K, P)",
		},
		Conclusion: "equivalence_on(adic_ideal(K, P, 0), " +
			"    λx y:complex. y ∈ left_coset(adic_field(K, P).add, x, adic_ideal(K, P, n)))",
		Abbrev: Abbrev{
			{Name: "B", Text: "adic_ball(adic_field(K, P), adic_order(K, P), n)"},
			{Name: "B0", Text: "adic_ball(adic_field(K, P), adic_order(K, P), 0)"},
		},
	}, func(
		a *Argument,
		K *Expr[FieldOps[Complex]],
		P *Expr[Set[Complex]],
		host, prime Fact,
		n *Expr[Nat],
	) {
		model := a.Conjuncts(
			a.Unfolded(GroupPremises(host, prime, AdicModelChosen.At(K, P)), AdicModelDef),
			"the completion is a field",
			"its order is a valuation",
			"K embeds into it",
			"the embedding keeps the order of K",
			"K is dense in it",
			"it is complete")
		completion := model[0]
		valuation := model[1]
		order := a.TermAs[Fun[Complex, Int]]("adic_order(K, P)")
		ball := a.TermAs[Set[Complex]]("«B»")
		inField := a.Have(
			"the balls lie in the completion",
			"«B» ⊆ adic_field(K, P).carrier ∧ «B0» ⊆ adic_field(K, P).carrier",
			Simp(Fwd(field_completion.AdicBallDef)),
			BySets())
		balls := a.Conjuncts(
			inField,
			"the n-th ball lies in the completion",
			"so does the unit ball")
		a.Do(Simp(Fwd(equivalence.EquivalenceOn), Fwd(AdicIdealDef)))
		a.Do(SplitConj(
			Case(
				"reflexive and symmetric",
				SplitConj(
					Case(
						"x − x = 0 lies in the n-th ball",
						Derive(func(b *Argument) {
							x := b.FixAs[Complex]("x")
							xIn := b.Assume()
							xm := b.MemberOf[on.Any](x, b.Have(
								"x lies in the completion",
								"x ∈ adic_field(K, P).carrier",
								BySets(xIn, balls[1])))
							zero := b.Have(
								"x − x = 0, which lies in the n-th ball",
								"adic_field(K, P).sub(x, x) ∈ «B»",
								By(
									b.Have(
										"x − x = 0",
										"adic_field(K, P).sub(x, x) = adic_field(K, P).zero",
										ByArith(completion, xm)),
									b.Have(
										"0 lies in the n-th ball",
										"adic_field(K, P).zero ∈ «B»",
										Simp(Fwd(field_completion.AdicBallDef)),
										By(comm_ring.ZeroIn.Read(field.RingOn.Read(completion))))))
							b.Show(
								"so x lies in its own coset",
								By(zero, balls[0], xm, field.FieldCosetMember.Read(completion).At(ball, xm, xm)))
						})),
					Case(
						"x − y = −(y − x) lies in the n-th ball",
						Derive(func(b *Argument) {
							x := b.FixAs[Complex]("x")
							y := b.FixAs[Complex]("y")
							in := b.Conjuncts(
								b.Assume(),
								"x lies in the unit ball",
								"y lies in the unit ball")
							related := b.Assume()
							xm := b.MemberOf[on.Any](x, b.Have(
								"x lies in the completion",
								"x ∈ adic_field(K, P).carrier",
								BySets(in[0], balls[1])))
							ym := b.MemberOf[on.Any](y, b.Have(
								"y lies in the completion",
								"y ∈ adic_field(K, P).carrier",
								BySets(in[1], balls[1])))
							forward := b.Have(
								"y − x lies in the n-th ball",
								"adic_field(K, P).sub(y, x) ∈ «B»",
								By(related, balls[0], xm, ym, field.FieldCosetMember.Read(completion).At(ball, xm, ym)))
							backward := b.Have(
								"so does its negative x − y",
								"adic_field(K, P).sub(x, y) ∈ «B»",
								By(
									b.Have(
										"x − y = −(y − x)",
										"adic_field(K, P).sub(x, y) = adic_field(K, P).neg(adic_field(K, P).sub(y, x))",
										ByArith(completion, xm, ym)),
									valuation,
									forward,
									field_completion.AdicBallClosed.Read(completion).At(
										order,
										n,
										b.TermAs[Complex]("adic_field(K, P).sub(y, x)"),
										b.TermAs[Complex]("adic_field(K, P).sub(y, x)"))))
							b.Show(
								"so x lies in the coset of y",
								By(backward, balls[0], xm, ym, field.FieldCosetMember.Read(completion).At(ball, ym, xm)))
						})))),
			Case(
				"z − x = (z − y) + (y − x) lies in the n-th ball",
				Derive(func(b *Argument) {
					x := b.FixAs[Complex]("x")
					y := b.FixAs[Complex]("y")
					z := b.FixAs[Complex]("z")
					in := b.Conjuncts(
						b.Assume(),
						"x lies in the unit ball",
						"y lies in the unit ball",
						"z lies in the unit ball")
					related := b.Conjuncts(
						b.Assume(),
						"y lies in the coset of x",
						"z lies in the coset of y")
					xm := b.MemberOf[on.Any](x, b.Have(
						"x lies in the completion",
						"x ∈ adic_field(K, P).carrier",
						BySets(in[0], balls[1])))
					ym := b.MemberOf[on.Any](y, b.Have(
						"y lies in the completion",
						"y ∈ adic_field(K, P).carrier",
						BySets(in[1], balls[1])))
					zm := b.MemberOf[on.Any](z, b.Have(
						"z lies in the completion",
						"z ∈ adic_field(K, P).carrier",
						BySets(in[2], balls[1])))
					first := b.Have(
						"y − x lies in the n-th ball",
						"adic_field(K, P).sub(y, x) ∈ «B»",
						By(related[0], balls[0], xm, ym, field.FieldCosetMember.Read(completion).At(ball, xm, ym)))
					second := b.Have(
						"z − y lies in the n-th ball",
						"adic_field(K, P).sub(z, y) ∈ «B»",
						By(related[1], balls[0], ym, zm, field.FieldCosetMember.Read(completion).At(ball, ym, zm)))
					total := b.Have(
						"so does their sum z − x",
						"adic_field(K, P).sub(z, x) ∈ «B»",
						By(
							b.Have(
								"z − x = (z − y) + (y − x)",
								"adic_field(K, P).sub(z, x) = "+
									"adic_field(K, P).add(adic_field(K, P).sub(z, y), adic_field(K, P).sub(y, x))",
								ByArith(completion, xm, ym, zm)),
							valuation,
							first,
							second,
							field_completion.AdicBallClosed.Read(completion).At(
								order,
								n,
								b.TermAs[Complex]("adic_field(K, P).sub(z, y)"),
								b.TermAs[Complex]("adic_field(K, P).sub(y, x)"))))
					b.Show(
						"so z lies in the coset of x",
						By(total, balls[0], xm, zm, field.FieldCosetMember.Read(completion).At(ball, xm, zm)))
				}))))
	}),
})}

// AdicCosetCount — the valuation ring of the completion has N(P)ʳ residue
// classes modulo the r-th ideal. Reduction carries the integers into the
// valuation ring, reads congruence modulo Pʳ as congruence modulo the r-th
// ideal (an integer lies in Pʳ exactly when its image lies in the r-th
// ideal), and meets every class (the integers are dense); so the classes of
// the valuation ring are counted by those of the integers modulo Pʳ, N(P)ʳ
// of them.
var AdicCosetCount = adicCosetCountThm{family.Add(registry.ProofEntry{
	Name: "AdicCosetCount",
	Key:  "prop_af9cfe6d388c88d0",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(complex). ∀P:set(complex). ∀r:num.",
		Hypotheses: []string{
			"nf_host(K)",
			"nf_prime(K, P)",
		},
		Conclusion: "finite( " +
			"    left_cosets(adic_field(K, P).add, adic_ideal(K, P, 0), adic_ideal(K, P, r))) ∧ " +
			"card(left_cosets(adic_field(K, P).add, adic_ideal(K, P, 0), adic_ideal(K, P, r))) = " +
			"number_ideal_norm(field_ring(K), P) ^ r",
		Abbrev: Abbrev{
			{Name: "O", Text: "ring_of_integers(field_ring(K))"},
			{Name: "Pr", Text: "ideal_pow(nf_integers(K), P, r)"},
			{Name: "Rel", Text: "λx y:complex. y ∈ left_coset(K.add, x, «Pr»)"},
			{Name: "Rel'", Text: "λx y:complex. y ∈ left_coset(adic_field(K, P).add, x, adic_ideal(K, P, r))"},
		},
	}, func(
		a *Argument,
		K *Expr[FieldOps[Complex]],
		P *Expr[Set[Complex]],
		host, prime Fact,
		r *Expr[Nat],
	) {
		integers := a.TermAs[Set[Complex]]("«O»")
		power := a.TermAs[Set[Complex]]("«Pr»")
		residues := a.TermAs[Set[Complex]]("adic_ideal(K, P, r)")
		model := a.Conjuncts(
			a.Unfolded(GroupPremises(host, prime, AdicModelChosen.At(K, P)), AdicModelDef),
			"the completion is a field",
			"its order is a valuation",
			"K embeds into it",
			"the embedding keeps the order of K",
			"K is dense in it",
			"it is complete")
		completion := model[0]
		embedding := model[2]
		dedekind := a.Conjuncts(
			GroupPremises(host, prime, IntegersDedekindAtPrime.At(K, P)),
			"K is a number field",
			"K is a field",
			"𝒪 is a Dedekind subring of K",
			"𝒪 is a commutative ring",
			"P is maximal",
			"P is not zero",
			"P is invertible")
		subring := a.Have(
			"𝒪 is a subring of K",
			"subring(field_ring(K), «O»)",
			By(dedekind[2], ideal_factorization.DedekindSubringDef))
		fieldK := dedekind[1]
		norm := a.Conjuncts(
			GroupPremises(host, prime, PrimePowerNorm.At(K, P, r)),
			"𝒪 has finitely many classes modulo Pʳ",
			"N(P)ʳ of them")
		powerInField := a.Have(
			"Pʳ lies in 𝒪, so in K",
			"«Pr» ⊆ K.carrier",
			BySets(
				subring,
				dedekind[3],
				ring_ideal.IdealSubset,
				ring_ideal.IdealPowIdeal,
				ring_ideal.MaximalIdealIdeal,
				dedekind[4],
				number_field_places.NfIntegersDef,
				comm_ring.SubringSubset,
				field.FieldRingDef))
		idealInField := a.Have(
			"the r-th ideal lies in the completion",
			"adic_ideal(K, P, r) ⊆ adic_field(K, P).carrier",
			Simp(Fwd(AdicIdealDef), Fwd(field_completion.AdicBallDef)),
			BySets())
		into := a.Have(
			"an integer reduces into the valuation ring",
			"∀x:complex. x ∈ «O» ⇒ adic_map(K, P, x) ∈ adic_ideal(K, P, 0)",
			Derive(func(b *Argument) {
				x := b.FixAs[Complex]("x")
				xIn := b.Assume()
				b.Show(
					"x lies in P⁰ = 𝒪",
					By(
						xIn,
						GroupPremises(
							host,
							prime,
							b.Have(
								"x is an integer of K",
								"x ∈ nf_integers(K).carrier",
								By(xIn, number_field_places.NfIntegersDef)),
							AdicIdealOfIntegers.At(K, P, b.TermAs[Nat]("0"), x)),
						ring_ideal.IdealPowZero))
			}))
		reads := a.Have(
			"two integers are congruent modulo Pʳ exactly when "+
				"their images are congruent modulo the r-th ideal",
			"∀x y:complex. x ∈ «O» ∧ y ∈ «O» ⇒ («Rel»(x, y) ⇔ «Rel'»(adic_map(K, P, x), adic_map(K, P, y)))",
			Derive(func(b *Argument) {
				x := b.FixAs[Complex]("x")
				y := b.FixAs[Complex]("y")
				in := b.Conjuncts(
					b.Assume(),
					"x is an integer",
					"y is an integer")
				xm := b.MemberOf[on.Any](x, b.Have(
					"x lies in K",
					"x ∈ K.carrier",
					BySets(in[0], subring, comm_ring.SubringSubset, field.FieldRingDef)))
				ym := b.MemberOf[on.Any](y, b.Have(
					"y lies in K",
					"y ∈ K.carrier",
					BySets(in[1], subring, comm_ring.SubringSubset, field.FieldRingDef)))
				ux := b.MemberOf[on.Any](
					b.TermAs[Complex]("adic_map(K, P, x)"),
					b.Have(
						"its image lies in the completion",
						"adic_map(K, P, x) ∈ adic_field(K, P).carrier",
						By(xm, ring_homomorphism.MapIn.Read(embedding).At(xm), field.FieldRingDef)))
				uy := b.MemberOf[on.Any](
					b.TermAs[Complex]("adic_map(K, P, y)"),
					b.Have(
						"its image lies in the completion",
						"adic_map(K, P, y) ∈ adic_field(K, P).carrier",
						By(ym, ring_homomorphism.MapIn.Read(embedding).At(ym), field.FieldRingDef)))
				difference := b.Have(
					"y − x is an integer",
					"K.sub(y, x) ∈ nf_integers(K).carrier",
					By(
						b.Have(
							"y − x = y + (−x)",
							"K.sub(y, x) = K.add(y, K.neg(x))",
							ByArith(fieldK, xm, ym)),
						in[0],
						in[1],
						subring,
						comm_ring.SubringAdd,
						comm_ring.SubringNeg,
						number_field_places.NfIntegersDef,
						field.FieldRingDef))
				b.Show(
					"both read as y − x lying in Pʳ: its image is the difference of the images",
					By(
						xm,
						ym,
						ux,
						uy,
						field.FieldCosetMember.Read(fieldK).At(power, xm, ym),
						powerInField,
						field.FieldCosetMember.Read(completion).At(residues, ux, uy),
						idealInField,
						ring_homomorphism.MapSub.Read(embedding).At(ym, xm),
						field.FieldRingDef,
						GroupPremises(
							host, prime, difference, AdicIdealOfIntegers.At(K, P, r, b.TermAs[Complex]("K.sub(y, x)")))))
			}))
		onto := a.Have(
			"every element of the valuation ring is congruent to an integer modulo the r-th ideal",
			"∀y:complex. y ∈ adic_ideal(K, P, 0) ⇒ ∃x:complex. x ∈ «O» ∧ «Rel'»(adic_map(K, P, x), y)",
			Derive(func(b *Argument) {
				y := b.FixAs[Complex]("y")
				yIn := b.Assume()
				x, close := b.ObtainAs[Complex](
					"the integers are dense: y − x lies in the r-th ideal for an integer x",
					"∃x:complex. "+
						"    x ∈ nf_integers(K).carrier ∧ adic_field(K, P).sub(y, adic_map(K, P, x)) ∈ adic_ideal(K, P, r)",
					By(host, prime, yIn, AdicIntegersDense.At(K, P, r, y)))
				parts := b.Conjuncts(
					close,
					"x is an integer",
					"y − x lies in the r-th ideal")
				xm := b.MemberOf[on.Any](x, b.Have(
					"x lies in K",
					"x ∈ K.carrier",
					BySets(
						parts[0],
						subring,
						number_field_places.NfIntegersDef,
						comm_ring.SubringSubset,
						field.FieldRingDef)))
				ux := b.MemberOf[on.Any](
					b.TermAs[Complex]("adic_map(K, P, x)"),
					b.Have(
						"its image lies in the completion",
						"adic_map(K, P, x) ∈ adic_field(K, P).carrier",
						By(xm, ring_homomorphism.MapIn.Read(embedding).At(xm), field.FieldRingDef)))
				ym := b.MemberOf[on.Any](y, b.Have(
					"y lies in the completion",
					"y ∈ adic_field(K, P).carrier",
					By(b.Simplified(yIn, Fwd(AdicIdealDef), Fwd(field_completion.AdicBallDef)))))
				b.Take(x)
				b.Show(
					"so y lies in the coset of the image of x",
					By(
						parts[0],
						parts[1],
						number_field_places.NfIntegersDef,
						idealInField,
						ux,
						ym,
						field.FieldCosetMember.Read(completion).At(residues, ux, ym)))
			}))
		congruence := a.Have(
			"congruence modulo the r-th ideal is an equivalence on the valuation ring",
			"equivalence_on(adic_ideal(K, P, 0), «Rel'»)",
			By(host, prime, AdicIdealCosets.At(K, P, r)))
		transfer := a.Conjuncts(
			GroupPremises(
				congruence,
				into,
				reads,
				onto,
				a.Have(
					"the integers have finitely many classes modulo Pʳ",
					"finite(quotient_on(«O», «Rel»))",
					By(norm[0], quotient_group.LeftCosetsDef)),
				At(
					equivalence.QuotientCountTransfer,
					integers,
					a.TermAs[Fun2[Complex, Complex, Bool]]("«Rel»"),
					a.TermAs[Set[Complex]]("adic_ideal(K, P, 0)"),
					a.TermAs[Fun2[Complex, Complex, Bool]]("«Rel'»"),
					a.TermAs[Fun[Complex, Complex]]("adic_map(K, P)"))),
			"the valuation ring has finitely many classes modulo the r-th ideal",
			"as many as the integers modulo Pʳ")
		a.Show(
			"the classes of the integers modulo Pʳ number N(Pʳ) = N(P)ʳ",
			By(
				transfer[0],
				transfer[1],
				norm[1],
				quotient_group.LeftCosetsDef,
				ideal_norm.IdealNormDef,
				field.FieldRingDef))
	}),
})}

// LocalResidueTower — the integers of K and the valuation ring of the
// completion at P agree modulo every power: an integer maps into the r-th
// ideal exactly when it lies in Pʳ, every element of the valuation ring is
// congruent to an integer, the valuation ring has N(P)ʳ residue classes
// modulo the r-th ideal, and it is sequentially compact. The first three are
// the valuation reading the kernel, density with denominators inverted
// modulo Pʳ, and the classes counted through the integers; the last is a
// diagonal subsequence through finitely many classes at every level,
// converging by completeness.
var LocalResidueTower = localResidueTowerThm{family.Add(registry.ProofEntry{
	Name: "LocalResidueTower",
	Key:  "prop_23763770992e0a71",
	Reading: "Reduction from the global integers gives compatible isomorphisms " +
		"𝒪_F/𝔭ʳ ≅ 𝒪ᵥ/𝔭ᵥʳ. The finite quotients yield compactness of the closed unit ball.",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(complex). ∀P:set(complex). ∀r:num.",
		Hypotheses: []string{
			"nf_host(K)",
			"nf_prime(K, P)",
		},
		Conclusion: "(∀x:complex. " +
			"    x ∈ nf_integers(K).carrier ⇒ " +
			"    (adic_map(K, P, x) ∈ adic_ideal(K, P, r) ⇔ x ∈ ideal_pow(nf_integers(K), P, r))) ∧ " +
			"(∀y:complex. " +
			"    y ∈ adic_ideal(K, P, 0) ⇒ " +
			"    ∃x:complex. " +
			"        x ∈ nf_integers(K).carrier ∧ " +
			"        adic_field(K, P).sub(y, adic_map(K, P, x)) ∈ adic_ideal(K, P, r)) ∧ " +
			"card(left_cosets(adic_field(K, P).add, adic_ideal(K, P, 0), adic_ideal(K, P, r))) = " +
			"number_ideal_norm(field_ring(K), P) ^ r ∧ " +
			"(∀a:(num → complex). " +
			"    (∀i:num. a(i) ∈ adic_ideal(K, P, 0)) ⇒ " +
			"    ∃y:complex. ∃k:(num → num). " +
			"        y ∈ adic_ideal(K, P, 0) ∧ " +
			"        (∀j:num. k(j) < k(suc(j))) ∧ " +
			"        (∀n:num. ∃m:num. ∀i:num. m ≤ i ⇒ adic_field(K, P).sub(a(k(i)), y) ∈ adic_ideal(K, P, n)))",
	}, func(
		a *Argument,
		K *Expr[FieldOps[Complex]],
		P *Expr[Set[Complex]],
		host, prime Fact,
		r *Expr[Nat],
	) {
		count := a.Conjuncts(
			GroupPremises(host, prime, AdicCosetCount.At(K, P, r)),
			"the valuation ring has finitely many classes modulo the r-th ideal",
			"N(P)ʳ of them")
		a.Do(SplitConjAll(
			Case(
				"an integer maps into the r-th ideal exactly when it lies in Pʳ",
				Derive(func(b *Argument) {
					x := b.FixAs[Complex]("x")
					integral := b.Assume()
					b.Show(
						"its order at P reads membership in Pʳ",
						By(GroupPremises(host, prime, integral, AdicIdealOfIntegers.At(K, P, r, x))))
				})),
			Case(
				"every element of the valuation ring is congruent to an integer modulo the r-th ideal",
				Derive(func(b *Argument) {
					y := b.FixAs[Complex]("y")
					inRing := b.Assume()
					b.Show(
						"by density, with denominators inverted modulo Pʳ",
						By(GroupPremises(host, prime, inRing, AdicIntegersDense.At(K, P, r, y))))
				})),
			Case(
				"the valuation ring has N(P)ʳ classes modulo the r-th ideal",
				By(count[1])),
			Case(
				"every sequence of the valuation ring has a subsequence converging in it",
				Derive(func(b *Argument) {
					seq := b.FixAs[Fun[Nat, Complex]]("a")
					terms := b.Assume()
					b.Show(
						"the valuation ring is sequentially compact",
						By(GroupPremises(host, prime, terms, AdicIntegersCompact.At(K, P, seq))))
				}))))
	}),
})}
