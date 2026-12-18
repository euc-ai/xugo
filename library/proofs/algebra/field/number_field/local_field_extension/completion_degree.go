// completion_degree.go — the degree e·f of the completion at W over the
// completion at P below it. The residue field at P is finite, of N(P)
// elements, a power of the rational prime below; the lift carries the
// valuation ring and the ideals at P into those at W; the residue field at
// W has degree f over that at P, with a basis lifted to integers of E; a
// combination of the lifted basis lies as deep as its least coefficient,
// scaled by e; and these, with the series expansion over the lifted basis
// and the powers of a uniformizer, give CompletionDegree.

package local_field_extension

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field_completion"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field_extension"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/finite_field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/ideal_norm"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/local_fields"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_lattice"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_places"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/separable_trace_norm"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/valuation_order"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/linear_independence"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_dimension"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/characteristic_zero"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/quotient_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_ideal"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_field"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_ring"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_prime"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/registry"
)

// PrimeNormPower — a nonzero prime P of a number field lies above a rational
// prime p, and its norm is pᶠ with f = f(P) > 0. The integers modulo P form a
// finite field with N(P) elements; its characteristic p is prime, p·1
// vanishes modulo P, so p lies in P; and a finite field of characteristic p
// has pᵉ elements for some e > 0.
var PrimeNormPower = primeNormPowerThm{family.Add(registry.ProofEntry{
	Name: "PrimeNormPower",
	Key:  "prop_f9aa49f8b894c100",
	Build: family.Theorem(Statement{
		Binders:    "∀K:field_ops(complex). ∀P:set(complex).",
		Hypotheses: []string{"nf_host(K)", "nf_prime(K, P)"},
		Conclusion: "nat_prime(nf_below(K, P)) ∧ " +
			"P ∈ nf_above(K, nf_below(K, P)) ∧ " +
			"0 < nf_f(K, P) ∧ " +
			"number_ideal_norm(field_ring(K), P) = nf_below(K, P) ^ nf_f(K, P)",
		Abbrev: Abbrev{
			{Name: "k", Text: "ideal_quotient_field(nf_integers(K), P)"},
		},
	}, func(a *Argument, K *Expr[FieldOps[Complex]], P *Expr[Set[Complex]], host, prime Fact) {
		dedekind := a.Conjuncts(
			GroupPremises(host, prime, local_fields.IntegersDedekindAtPrime.At(K, P)),
			"K is a number field",
			"K is a field",
			"𝒪 is a Dedekind subring of K",
			"𝒪 is a commutative ring",
			"P is maximal",
			"P is not zero",
			"P is invertible")
		integers := a.TermAs[module_record.RingOps[Complex]]("nf_integers(K)")
		carrier := a.TermAs[Set[Complex]]("nf_integers(K).carrier")
		ringFacts := a.Conjuncts(
			a.Have(
				"the integers form a commutative ring, in which P is a maximal ideal",
				"comm_ring_on(nf_integers(K)) ∧ maximal_ideal(nf_integers(K), P)",
				By(dedekind[3], dedekind[4], number_field_places.NfIntegersDef)),
			"the integers form a commutative ring",
			"P is a maximal ideal of them")
		commRing := ringFacts[0]
		ideal := a.Have(
			"P is an ideal of the integers",
			"ring_ideal(nf_integers(K), P) ∧ P ⊆ nf_integers(K).carrier",
			By(ringFacts[1], ring_ideal.MaximalIdealDef, ring_ideal.RingIdealDef))
		residue := a.Have(
			"the integers modulo P form a field",
			"field_on(«k»)",
			By(ringFacts[1], quotient_ring.QuotientFieldOn.Read(commRing)))
		first := a.Have(
			"P¹ is P",
			"ideal_pow(nf_integers(K), P, 1) = P",
			By(
				Normalized,
				ideal,
				nat_arith.OneIsSucZero,
				ring_ideal.IdealPowSuc.At(integers, P, a.TermAs[Nat]("0")),
				ring_ideal.IdealPowZero.At(integers, P),
				ring_ideal.IdealMulComm.Read(commRing).At(P, carrier),
				ring_ideal.IdealMulOne.Read(commRing).At(P),
				set_order.SubsetRefl.At(carrier)))
		count := a.Conjuncts(
			a.Have(
				"the residue field is finite, with N(P) elements",
				"finite(«k».carrier) ∧ card(«k».carrier) = number_ideal_norm(field_ring(K), P)",
				By(
					host,
					prime,
					first,
					local_fields.PrimePowerNorm.At(K, P, a.TermAs[Nat]("1")),
					quotient_ring.IdealQuotientFieldDef,
					number_field_places.NfIntegersDef,
					module_record.RestrictRingDef,
					ideal_norm.IdealNormDef)),
			"the residue field is finite",
			"it has N(P) elements")
		p, characteristic := a.ObtainAs[Nat](
			"a finite field has a prime characteristic p",
			"∃p:num. ring_prime_characteristic(field_ring(«k»), p)",
			By(count[0], finite_field.FiniteFieldCharacteristic.Read(residue)))
		numeral := a.Have(
			"p·1 among the integers is the rational integer p",
			"monoid_pow(nf_integers(K).add, nf_integers(K).zero, nf_integers(K).one, p) = complex_of_real(&p)",
			By(
				Normalized,
				host,
				number_field_places.HostOperations.At(K),
				complex_field.AddPowOne.At(p),
				number_field_places.NfIntegersDef,
				module_record.RestrictRingDef))
		integral := a.Have(
			"p is an integer of K",
			"complex_of_real(&p) ∈ nf_integers(K).carrier",
			By(
				numeral,
				characteristic_zero.IntegerMapOfNum.Read(commRing).At(p),
				characteristic_zero.IntegerMapInCarrier.Read(commRing).At(a.TermAs[Int]("int_of_num(p)"))))
		reduction := a.Have(
			"reduction modulo P is a ring homomorphism onto the residue field",
			"ring_homomorphism(nf_integers(K), field_ring(«k»), ideal_quotient_projection(nf_integers(K), P))",
			By(
				Normalized,
				ideal,
				quotient_ring.ProjectionHomomorphism.Read(commRing),
				quotient_ring.IdealQuotientFieldRing))
		vanishes := a.Have(
			"p·1 vanishes modulo P",
			"ideal_quotient_projection(nf_integers(K), P, complex_of_real(&p)) = field_ring(«k»).zero",
			By(
				numeral,
				characteristic,
				ring_homomorphism.RingMapNumeral.Read(reduction).At(p),
				ring.PrimeCharacteristicDef.Inst[Set[Complex]]()))
		coset := a.Simplified(
			vanishes,
			Fwd(quotient_ring.IdealQuotientProjectionDef),
			Fwd(quotient_ring.IdealQuotientFieldRing),
			Fwd(quotient_ring.IdealQuotientRingDef))
		inP := a.Have(
			"so p lies in P",
			"complex_of_real(&p) ∈ P",
			By(
				coset,
				ideal,
				integral,
				quotient_ring.CosetEqIdealIff.Read(commRing).At(
					P, a.MemberOf[on.Any](a.TermAs[Complex]("complex_of_real(&p)"), integral)),
				number_field_places.NfIntegersDef))
		above := a.Have(
			"P lies above the prime p",
			"nat_prime(p) ∧ P ∈ nf_above(K, p)",
			BySets(
				prime,
				characteristic,
				inP,
				ring.PrimeCharacteristicDef.Inst[Set[Complex]](),
				number_field_places.NfAboveDef))
		below := a.Have(
			"p is the prime below P",
			"nf_below(K, P) = p",
			By(host, above, number_field_lattice.BelowPrime.At(K, p, P)))
		e, size := a.ObtainAs[Nat](
			"a finite field of characteristic p has pᵉ elements for some e > 0",
			"∃e:num. 0 < e ∧ card(«k».carrier) = p ^ e",
			By(count[0], characteristic, finite_field.FiniteFieldSizePower.Read(residue).At(p)))
		norm := a.Have(
			"so N(P) is a power of p, and f(P) is the exponent chosen",
			"number_ideal_norm(field_ring(K), P) = p ^ nf_f(K, P)",
			By(HilbertDenoted, count[1], below, size, number_field_places.NfFDef))
		a.Show(
			"f(P) is positive, as N(P) = pᵉ exceeds p⁰ = 1",
			ByArith(
				below,
				norm,
				above,
				size,
				count[1],
				nat_prime.PrimeAtLeastTwo.At(p),
				nat_order.LessThanPow.At(p, a.TermAs[Nat]("0"), e)))
	}),
})}

// ballParts reads a membership x ∈ adic_ball(F, w, n) as its two
// conditions: x lies in F, and x is zero or of order at least n.
func ballParts(a *Argument, inBall Fact) []Fact {
	return a.Conjuncts(
		a.Unfolded(inBall, field_completion.AdicBallDef),
		"it lies in the field",
		"it is zero or of order at least the radius")
}

// AdicResidueField — the valuation ring 𝒪 of the completion at P is a
// commutative ring whose first ideal 𝔪 is maximal, and 𝒪/𝔪 is a finite
// field with N(P) elements. 𝒪 and 𝔪 are the closed and open unit balls of
// the order, so 𝒪 is a subring and 𝔪 a prime ideal of it; 𝔪 has N(P)
// classes in 𝒪, finitely many, so it is maximal.
var AdicResidueField = adicResidueFieldThm{family.Add(registry.ProofEntry{
	Name: "AdicResidueField",
	Key:  "prop_347c21a308f0df97",
	Build: family.Theorem(Statement{
		Binders:    "∀K:field_ops(complex). ∀P:set(complex).",
		Hypotheses: []string{"nf_host(K)", "nf_prime(K, P)"},
		Conclusion: "subring(field_ring(adic_field(K, P)), adic_ideal(K, P, 0)) ∧ " +
			"comm_ring_on(«OP») ∧ " +
			"maximal_ideal(«OP», adic_ideal(K, P, 1)) ∧ " +
			"field_on(«k») ∧ " +
			"finite(«k».carrier) ∧ " +
			"card(«k».carrier) = number_ideal_norm(field_ring(K), P)",
		Abbrev: Abbrev{
			{Name: "OP", Text: "restrict_ring(field_ring(adic_field(K, P)), adic_ideal(K, P, 0))"},
			{Name: "k", Text: "ideal_quotient_field(«OP», adic_ideal(K, P, 1))"},
		},
	}, func(a *Argument, K *Expr[FieldOps[Complex]], P *Expr[Set[Complex]], host, prime Fact) {
		model := chosenModel(a, host, prime, K, P)
		order := a.TermAs[Fun[Complex, Int]]("adic_order(K, P)")
		balls := a.Conjuncts(
			a.Simplified(
				GroupPremises(model[1], Read(field_completion.AdicBallSubring, model[0]).At(order)),
				Rev(local_fields.AdicIdealDef)),
			"the valuation ring is a subring of the completion",
			"its first ideal is a prime ideal of it")
		valuationRing := a.TermAs[Set[Complex]]("adic_ideal(K, P, 0)")
		maximalIdeal := a.TermAs[Set[Complex]]("adic_ideal(K, P, 1)")
		commRing := a.Have(
			"so it is a commutative ring",
			"comm_ring_on(«OP»)",
			By(balls[0], comm_ring.SubringRingOn.Read(field.RingOn.Read(model[0])).At(valuationRing)))
		classes := a.Conjuncts(
			GroupPremises(host, prime, local_fields.AdicCosetCount.At(K, P, a.TermAs[Nat]("1"))),
			"the first ideal has finitely many classes",
			"N(P) of them")
		maximal := a.Have(
			"a prime ideal of finite index is maximal",
			"maximal_ideal(«OP», adic_ideal(K, P, 1))",
			By(
				balls[1],
				classes[0],
				module_record.RestrictRingDef,
				quotient_ring.FiniteIndexPrimeMaximal.Read(commRing).At(maximalIdeal)))
		a.Show(
			"the residue field has the N(P) classes for its elements",
			By(
				balls[0],
				commRing,
				maximal,
				classes[0],
				classes[1],
				quotient_ring.QuotientFieldOn.Read(commRing).At(maximalIdeal),
				quotient_ring.IdealQuotientFieldDef,
				module_record.RestrictRingDef,
				nat_arith.PowOne))
	}),
})}

// AdicLiftIdeal — the lift reads the ideals of the completion at W: an
// element x of the completion at P lifts into the completion at W, and its
// lift lies in the n-th ideal there exactly when x is zero or n ≤ e·ord(x).
// The lift keeps zero, and multiplies the order of a nonzero x by e, its
// value nonzero since a homomorphism of fields is one to one.
var AdicLiftIdeal = adicLiftIdealThm{family.Add(registry.ProofEntry{
	Name: "AdicLiftIdeal",
	Key:  "prop_e3556f2db6f07dec",
	Build: family.Theorem(Statement{
		Binders: "∀F E:field_ops(complex). ∀P W:set(complex). ∀n:num. ∀x:complex.",
		Hypotheses: []string{
			"nf_extension(F, E)",
			"nf_prime(F, P)",
			"W ∈ nf_fibre(F, E, P)",
			"x ∈ adic_field(F, P).carrier",
		},
		Conclusion: "adic_lift(F, E, P, W, x) ∈ adic_field(E, W).carrier ∧ " +
			"(adic_lift(F, E, P, W, x) ∈ adic_ideal(E, W, n) ⇔ " +
			"    x = adic_field(F, P).zero ∨ &n ≤ &nf_rel_e(F, E, P, W) * adic_order(F, P, x))",
	}, func(
		a *Argument,
		F, E *Expr[FieldOps[Complex]],
		P, W *Expr[Set[Complex]],
		extension, prime, above Fact,
		n *Expr[Nat],
		x *Expr[Complex],
		xIn Fact,
	) {
		hosts := extensionHosts(a, extension, above)
		modelP := chosenModel(a, hosts[0], prime, F, P)
		modelW := chosenModel(a, hosts[1], hosts[3], E, W)
		lift := a.Conjuncts(
			GroupPremises(extension, prime, above, AdicLiftChosen.At(F, E, P, W)),
			"the lift is a ring homomorphism",
			"it extends F → E",
			"it multiplies orders by e")
		xm := a.MemberOf[on.Any](x, xIn)
		image := a.Have(
			"the lift of x lies in the completion at W",
			"adic_lift(F, E, P, W, x) ∈ adic_field(E, W).carrier",
			By(ring_homomorphism.MapIn.Read(lift[0]).At(xm), field.FieldRingDef))
		a.Cases(a.Term("x = adic_field(F, P).zero"))
		a.When(
			"x = 0: its lift is 0, in every ideal",
			func(b *Argument, zero Fact) {
				b.Show(
					"0 lies in the n-th ideal",
					Simp(Fwd(local_fields.AdicIdealDef), Fwd(field_completion.AdicBallDef)),
					By(zero, image, ring_homomorphism.MapZero.Read(lift[0]), field.FieldRingDef))
			})
		a.Otherwise(
			"x ≠ 0: its lift is nonzero, of order e·ord(x)",
			func(b *Argument, nonzero Fact) {
				unit := b.Have(
					"x is a unit of the completion at P",
					"x ∈ field_units(adic_field(F, P)).carrier",
					BySets(xIn, nonzero))
				order := b.Have(
					"the lift of x has order e·ord(x)",
					"adic_order(E, W, adic_lift(F, E, P, W, x)) = &nf_rel_e(F, E, P, W) * adic_order(F, P, x)",
					By(unit, lift[2].At(x)))
				liftNonzero := b.Have(
					"and is not 0, the lift being one to one",
					"adic_lift(F, E, P, W, x) ≠ adic_field(E, W).zero",
					By(
						nonzero,
						xm,
						modelP[0],
						modelW[0],
						ring_homomorphism.ZeroIffImageZero.Read(lift[0]).At(xm),
						ring_homomorphism.FieldHomomorphismInjective.Inst(
							TypeBinder.BindA[Complex](), TypeBinder.BindB[Complex]()).At(
							b.TermAs[FieldOps[Complex]]("adic_field(F, P)"),
							b.TermAs[FieldOps[Complex]]("adic_field(E, W)"),
							b.TermAs[Fun[Complex, Complex]]("adic_lift(F, E, P, W)")),
						field.FieldRingDef))
				b.Show(
					"so it lies in the n-th ideal exactly when n ≤ e·ord(x)",
					Simp(Fwd(local_fields.AdicIdealDef), Fwd(field_completion.AdicBallDef)),
					By(image, nonzero, order, liftNonzero))
			})
	}),
})}

// AdicResidueDegree — the residue field 𝒪_W/𝔪_W at W is a finite extension
// of degree f(W/P) of the residue field at P, embedded by reducing lifts.
// The lift carries 𝒪_P into 𝒪_W and reads 𝔪_P off 𝔪_W, so reduction of
// lifts is a homomorphism from 𝒪_P to the residue field at W whose zeros
// are 𝔪_P; its image is a subfield with N(P) elements, over which a field
// of N(W) elements has degree d with N(W) = N(P)ᵈ. Both norms are powers
// of the one prime p below, N(P) = p^f(P) and N(W) = p^f(W), and
// f(W) = f(P)·f(W/P), so d = f(W/P).
var AdicResidueDegree = adicResidueDegreeThm{family.Add(registry.ProofEntry{
	Name: "AdicResidueDegree",
	Key:  "prop_de61b076fc9a73a3",
	Build: family.Theorem(Statement{
		Binders: "∀F E:field_ops(complex). ∀P W:set(complex).",
		Hypotheses: []string{
			"nf_extension(F, E)",
			"nf_prime(F, P)",
			"W ∈ nf_fibre(F, E, P)",
		},
		Conclusion: "ring_homomorphism(«OP», field_ring(«kW»), «reduce») ∧ " +
			"(∀x:complex. x ∈ adic_ideal(F, P, 0) ⇒ («reduce»(x) = «kW».zero ⇔ x ∈ adic_ideal(F, P, 1))) ∧ " +
			"subfield(«kW», «kP») ∧ " +
			"finite_extension(«kW», «kP», «kW».carrier) ∧ " +
			"extension_degree(«kW», «kP», «kW».carrier) = nf_rel_f(F, E, P, W)",
		Abbrev: Abbrev{
			{Name: "OP", Text: "restrict_ring(field_ring(adic_field(F, P)), adic_ideal(F, P, 0))"},
			{Name: "kW", Text: "ideal_quotient_field(«O», adic_ideal(E, W, 1))"},
			{Name: "reduce", Text: "λx:complex. «rho»(«lift»(x))"},
			{Name: "kP", Text: "image(«reduce», adic_ideal(F, P, 0))"},
		},
	}, func(
		a *Argument,
		F, E *Expr[FieldOps[Complex]],
		P, W *Expr[Set[Complex]],
		extension, prime, above Fact,
	) {
		hosts := extensionHosts(a, extension, above)
		residueP := a.Conjuncts(
			GroupPremises(hosts[0], prime, At(AdicResidueField, F, P)),
			"𝒪_P is a subring",
			"𝒪_P is a commutative ring",
			"𝔪_P is maximal in it",
			"its residue field is a field",
			"finite",
			"with N(P) elements")
		residueW := a.Conjuncts(
			GroupPremises(hosts[1], hosts[3], At(AdicResidueField, E, W)),
			"𝒪_W is a subring",
			"𝒪_W is a commutative ring",
			"𝔪_W is maximal in it",
			"its residue field is a field",
			"finite",
			"with N(W) elements")
		lift := a.Conjuncts(
			GroupPremises(extension, prime, above, AdicLiftChosen.At(F, E, P, W)),
			"the lift is a ring homomorphism",
			"it extends F → E",
			"it multiplies orders by e")
		integral := a.Have(
			"the lift carries 𝒪_P into 𝒪_W, and reads 𝔪_P off 𝔪_W",
			Statement{
				Binders:    "∀x:complex.",
				Hypotheses: []string{"x ∈ adic_ideal(F, P, 0)"},
				Conclusion: "adic_lift(F, E, P, W, x) ∈ adic_ideal(E, W, 0) ∧ " +
					"(adic_lift(F, E, P, W, x) ∈ adic_ideal(E, W, 1) ⇔ x ∈ adic_ideal(F, P, 1))",
			},
			By(extension, prime, above, At(AdicLiftIntegers, F, E, P, W)))
		valuationRingP := a.TermAs[module_record.RingOps[Complex]]("«OP»")
		valuationRingW := a.TermAs[module_record.RingOps[Complex]]("«O»")
		maximalP := a.TermAs[Set[Complex]]("adic_ideal(F, P, 1)")
		maximalW := a.TermAs[Set[Complex]]("adic_ideal(E, W, 1)")
		liftMap := a.TermAs[Fun[Complex, Complex]]("adic_lift(F, E, P, W)")
		restricted := a.Have(
			"the lift restricts to a homomorphism 𝒪_P → 𝒪_W",
			"ring_homomorphism(«OP», «O», adic_lift(F, E, P, W))",
			By(
				lift[0],
				residueP[0],
				residueW[0],
				integral,
				module_record.RestrictRingDef,
				ring_homomorphism.RingHomRestrictSource.At(
					a.TermAs[module_record.RingOps[Complex]]("field_ring(adic_field(F, P))"),
					a.TermAs[module_record.RingOps[Complex]]("field_ring(adic_field(E, W))"),
					liftMap,
					a.TermAs[Set[Complex]]("adic_ideal(F, P, 0)")),
				ring_homomorphism.RingHomCorestrict.At(
					valuationRingP,
					a.TermAs[module_record.RingOps[Complex]]("field_ring(adic_field(E, W))"),
					liftMap,
					a.TermAs[Set[Complex]]("adic_ideal(E, W, 0)"))))
		reduction := a.Have(
			"reduction of lifts is a homomorphism from 𝒪_P to the residue field at W",
			"ring_homomorphism(«OP», field_ring(«kW»), «reduce»)",
			By(
				restricted,
				residueW[2],
				ring_ideal.MaximalIdealIdeal.At(valuationRingW, maximalW),
				quotient_ring.ProjectionHomomorphism.Read(residueW[1]).At(maximalW),
				quotient_ring.IdealQuotientFieldRing,
				ring_homomorphism.RingHomCompose.At(
					valuationRingP,
					valuationRingW,
					a.TermAs[module_record.RingOps[Set[Complex]]]("«Q»"),
					liftMap,
					a.TermAs[Fun[Complex, Set[Complex]]]("«rho»"))))
		zeros := a.Have(
			"its zeros on 𝒪_P are 𝔪_P",
			"∀x:complex. x ∈ adic_ideal(F, P, 0) ⇒ («reduce»(x) = «kW».zero ⇔ x ∈ adic_ideal(F, P, 1))",
			Derive(func(b *Argument) {
				x := b.FixAs[Complex]("x")
				parts := b.Conjuncts(
					GroupPremises(b.Assume(), integral.At(x)),
					"the lift of x lies in 𝒪_W",
					"it lies in 𝔪_W exactly when x lies in 𝔪_P")
				lifted := b.MemberOf[on.Any](b.TermAs[Complex]("adic_lift(F, E, P, W, x)"), parts[0])
				b.Show(
					"the class of the lift is zero exactly when the lift lies in 𝔪_W",
					Simp(
						Fwd(quotient_ring.IdealQuotientProjectionDef),
						Fwd(quotient_ring.IdealQuotientFieldDef),
						Fwd(module_record.RestrictRingDef)),
					By(
						parts[1],
						residueW[2],
						ring_ideal.MaximalIdealIdeal.At(valuationRingW, maximalW),
						quotient_ring.CosetEqIdealIff.Read(residueW[1]).At(maximalW, lifted),
						module_record.RestrictRingDef))
			}))
		within := a.Have(
			"𝔪_P lies in 𝒪_P",
			"adic_ideal(F, P, 1) ⊆ «OP».carrier",
			By(
				residueP[2],
				ring_ideal.MaximalIdealIdeal.At(valuationRingP, maximalP),
				ring_ideal.RingIdealDef,
				module_record.RestrictRingDef))
		count := a.Have(
			"the image of 𝒪_P has as many points as 𝒪_P has classes modulo 𝔪_P, N(P)",
			"finite(«kP») ∧ card(«kP») = number_ideal_norm(field_ring(F), P)",
			By(
				reduction,
				within,
				zeros,
				residueP[4],
				residueP[5],
				At(
					quotient_ring.ImageCountByKernel,
					valuationRingP,
					a.TermAs[module_record.RingOps[Set[Complex]]]("field_ring(«kW»)"),
					a.TermAs[Fun[Complex, Set[Complex]]]("«reduce»"),
					maximalP),
				quotient_ring.IdealQuotientFieldDef))
		residueFieldW := a.TermAs[FieldOps[Set[Complex]]]("«kW»")
		baseImage := a.TermAs[Set[Set[Complex]]]("«kP»")
		sub := a.Have(
			"the image is a subfield, the zeros of reduction being the maximal ideal 𝔪_P",
			"subfield(«kW», «kP»)",
			By(
				reduction,
				residueP[2],
				residueW[3],
				zeros,
				module_record.RestrictRingDef,
				ring_homomorphism.MaximalKernelImageSubfield.Read(residueP[1]).At(
					residueFieldW,
					a.TermAs[Fun[Complex, Set[Complex]]]("«reduce»"),
					maximalP)))
		degree := a.Have(
			"a residue field of N(W) elements has degree d over this subfield of N(P), and N(W) = N(P)ᵈ",
			"finite_extension(«kW», «kP», «kW».carrier) ∧ "+
				"number_ideal_norm(field_ring(E), W) = "+
				"number_ideal_norm(field_ring(F), P) ^ extension_degree(«kW», «kP», «kW».carrier)",
			By(
				sub,
				count,
				residueW[4],
				residueW[5],
				field.SubfieldSubset.At(residueFieldW, baseImage),
				field.CarrierSubfield.Read(residueW[3]),
				finite_field.FiniteSubfieldSize.Read(residueW[3]).At(
					baseImage, a.TermAs[Set[Set[Complex]]]("«kW».carrier")),
				quotient_ring.IdealQuotientFieldDef,
				module_record.RestrictRingDef))
		normP := a.Conjuncts(
			GroupPremises(hosts[0], prime, At(PrimeNormPower, F, P)),
			"the prime p below P is prime",
			"P lies above p",
			"f(P) > 0",
			"N(P) = p^f(P)")
		normW := a.Conjuncts(
			GroupPremises(hosts[1], hosts[3], At(PrimeNormPower, E, W)),
			"the prime below W is prime",
			"W lies above it",
			"f(W) > 0",
			"N(W) is its f(W)-th power")
		aboveW := a.Have(
			"W lies above the prime below P too, P lying in W",
			"W ∈ nf_above(E, nf_below(F, P))",
			BySets(above, hosts[3], normP[1], number_field_places.NfAboveDef, number_field_places.NfFibreDef))
		p := a.TermAs[Nat]("nf_below(F, P)")
		samePrime := a.Have(
			"so it is the prime below W",
			"nf_below(E, W) = nf_below(F, P)",
			By(hosts[1], normP[0], aboveW, number_field_lattice.BelowPrime.At(E, p, W)))
		splitting := a.Conjuncts(
			GroupPremises(extension, prime, above, number_field_places.RelativePrimeSplitting.At(F, E, P, W)),
			"the fibre is finite",
			"the local degrees sum to the degree",
			"e(W) = e(P)·e(W/P)",
			"f(W) = f(P)·f(W/P)",
			"orders multiply by e(W/P)",
			"towers multiply")
		fP := a.TermAs[Nat]("nf_f(F, P)")
		d := a.TermAs[Nat]("extension_degree(«kW», «kP», «kW».carrier)")
		left := a.TermAs[Nat]("nf_f(F, P) * nf_rel_f(F, E, P, W)")
		right := a.TermAs[Nat]("nf_f(F, P) * extension_degree(«kW», «kP», «kW».carrier)")
		normWAtP := a.Have(
			"so N(W) = p^f(W)",
			"number_ideal_norm(field_ring(E), W) = nf_below(F, P) ^ nf_f(E, W)",
			By(Normalized, normW[3], samePrime))
		exponent := a.Have(
			"so p^(f(P)·f(W/P)) = p^(f(P)·d), and the exponents agree",
			"nf_f(F, P) * nf_rel_f(F, E, P, W) = nf_f(F, P) * extension_degree(«kW», «kP», «kW».carrier)",
			ByArith(
				degree,
				normP[3],
				normWAtP,
				splitting[3],
				normP[0],
				nat_prime.PrimeAtLeastTwo.At(p),
				nat_arith.PowPow.At(p, fP, d),
				nat_order.LessThanPow.At(p, left, right),
				nat_order.LessThanPow.At(p, right, left)))
		a.Show(
			"and d = f(W/P), f(P) being positive",
			ByArith(reduction, zeros, sub, degree, exponent, normP[2]))
	}),
})}

// AdicLiftIntegers — the lift carries the valuation ring 𝒪_P into 𝒪_W, and
// an element of 𝒪_P lifts into 𝔪_W exactly when it lies in 𝔪_P: its lift
// is 0 with it or has e times its order, and for e ≥ 1, e·ord(x) ≥ 0 when
// ord(x) ≥ 0, and e·ord(x) ≥ 1 exactly when ord(x) ≥ 1.
var AdicLiftIntegers = adicLiftIntegersThm{family.Add(registry.ProofEntry{
	Name: "AdicLiftIntegers",
	Key:  "prop_ea532cec97d3ac65",
	Build: family.Theorem(Statement{
		Binders: "∀F E:field_ops(complex). ∀P W:set(complex). ∀x:complex.",
		Hypotheses: []string{
			"nf_extension(F, E)",
			"nf_prime(F, P)",
			"W ∈ nf_fibre(F, E, P)",
			"x ∈ adic_ideal(F, P, 0)",
		},
		Conclusion: "adic_lift(F, E, P, W, x) ∈ adic_ideal(E, W, 0) ∧ " +
			"(adic_lift(F, E, P, W, x) ∈ adic_ideal(E, W, 1) ⇔ x ∈ adic_ideal(F, P, 1))",
	}, func(
		a *Argument,
		F, E *Expr[FieldOps[Complex]],
		P, W *Expr[Set[Complex]],
		extension, prime, above Fact,
		x *Expr[Complex],
		xIn Fact,
	) {
		ramification := a.Have(
			"e(W/P) is positive",
			"0 < nf_rel_e(F, E, P, W)",
			By(extension, prime, above, RelativeRamificationPositive.At(F, E, P, W)))
		eInt := a.Have(
			"as an integer, e(W/P) ≥ 1",
			"int_of_num(0) ≤ int_of_num(nf_rel_e(F, E, P, W)) ∧ "+
				"int_of_num(1) ≤ int_of_num(nf_rel_e(F, E, P, W))",
			ByArith(ramification))
		scaling := a.Have(
			"multiplying by e ≥ 1 keeps an order nonnegative, and at least 1 exactly when it was",
			"∀t:int. (&0 ≤ t ⇒ &0 ≤ &nf_rel_e(F, E, P, W) * t) ∧ (&1 ≤ &nf_rel_e(F, E, P, W) * t ⇔ &1 ≤ t)",
			a.ForEach(func(t *Expr[Int]) Action {
				e := a.TermAs[Int]("int_of_num(nf_rel_e(F, E, P, W))")
				return ByArith(
					eInt,
					int_ring.LessEqMul.At(e, t),
					int_ring.LessEqMulLeft.At(e, a.TermAs[Int]("int_of_num(1)"), t),
					int_ring.LessEqMulLeft.At(e, t, a.TermAs[Int]("int_of_num(0)")))
			}))
		xParts := ballParts(a, a.Unfolded(xIn, local_fields.AdicIdealDef))
		small := a.Have(
			"x lies in 𝔪_P exactly when it is 0 or of order at least 1",
			"x ∈ adic_ideal(F, P, 1) ⇔ x = adic_field(F, P).zero ∨ &1 ≤ adic_order(F, P, x)",
			Simp(Fwd(local_fields.AdicIdealDef), Fwd(field_completion.AdicBallDef)),
			By(xParts[0]))
		atZero := a.Conjuncts(
			GroupPremises(
				extension, prime, above, xParts[0], At(AdicLiftIdeal, F, E, P, W, a.TermAs[Nat]("0"), x)),
			"the lift of x lies in the completion at W",
			"it lies in 𝒪_W exactly when x is 0 or e·ord(x) ≥ 0")
		atOne := a.Conjuncts(
			GroupPremises(
				extension, prime, above, xParts[0], At(AdicLiftIdeal, F, E, P, W, a.TermAs[Nat]("1"), x)),
			"the lift of x lies in the completion at W",
			"it lies in 𝔪_W exactly when x is 0 or e·ord(x) ≥ 1")
		a.Show(
			"for e ≥ 1, e·ord(x) ≥ 0 when ord(x) ≥ 0, and e·ord(x) ≥ 1 exactly when ord(x) ≥ 1",
			ByArith(xParts[1], small, atZero[1], atOne[1], scaling.At(a.TermAs[Int]("adic_order(F, P, x)"))))
	}),
})}

// AdicResidueBasis — the residue field at W has a basis over the residue
// field at P represented by integers of E: f(W/P) integers u₀, …, u_{f−1}
// of E such that every element of 𝒪_W is, modulo 𝔪_W, a combination of
// their images with lifted coefficients from 𝒪_P, and such a combination
// lies in 𝔪_W only when all its coefficients lie in 𝔪_P. Take an indexed
// basis of the residue field at W over the image of 𝒪_P, of length
// f(W/P), and represent each basis class by an integer of E, the integers
// being dense; reduction modulo 𝔪_W is a ring homomorphism, so it carries
// a combination of the lifts to the combination of the classes.
var AdicResidueBasis = adicResidueBasisThm{family.Add(registry.ProofEntry{
	Name: "AdicResidueBasis",
	Key:  "prop_12439b556ee74f91",
	Build: family.Theorem(Statement{
		Binders: "∀F E:field_ops(complex). ∀P W:set(complex).",
		Hypotheses: []string{
			"nf_extension(F, E)",
			"nf_prime(F, P)",
			"W ∈ nf_fibre(F, E, P)",
		},
		Conclusion: "∃u:(num → complex). " +
			"    (∀i:num. i < nf_rel_f(F, E, P, W) ⇒ u(i) ∈ nf_integers(E).carrier) ∧ " +
			"    adic_residue_basis(F, E, P, W, u)",
		Abbrev: Abbrev{
			{Name: "I", Text: "{i:num | i < nf_rel_f(F, E, P, W)}"},
			{Name: "kW", Text: "ideal_quotient_field(«O», adic_ideal(E, W, 1))"},
			{Name: "reduce", Text: "λx:complex. «rho»(«lift»(x))"},
			{Name: "kP", Text: "image(«reduce», adic_ideal(F, P, 0))"},
			{Name: "residueScalars", Text: "restrict_ring(field_ring(«kW»), «kP»)"},
			{Name: "space", Text: "restrict_module(regular_module(field_ring(«kW»)), «kW».carrier)"},
		},
	}, func(
		a *Argument,
		F, E *Expr[FieldOps[Complex]],
		P, W *Expr[Set[Complex]],
		extension, prime, above Fact,
	) {
		hosts := extensionHosts(a, extension, above)
		residueW := a.Conjuncts(
			GroupPremises(hosts[1], hosts[3], At(AdicResidueField, E, W)),
			"𝒪_W is a subring",
			"𝒪_W is a commutative ring",
			"𝔪_W is maximal in it",
			"its residue field is a field",
			"finite",
			"with N(W) elements")
		degree := a.Conjuncts(
			GroupPremises(extension, prime, above, At(AdicResidueDegree, F, E, P, W)),
			"reduction of lifts is a homomorphism",
			"its zeros on 𝒪_P are 𝔪_P",
			"its image is a subfield",
			"the residue field at W is finite over it",
			"of degree f(W/P)")
		residueField := a.TermAs[FieldOps[Set[Complex]]]("«kW»")
		base := a.TermAs[Set[Set[Complex]]]("«kP»")
		classes := a.TermAs[Set[Set[Complex]]]("«kW».carrier")
		valuationRing := a.TermAs[module_record.RingOps[Complex]]("«O»")
		maximal := a.TermAs[Set[Complex]]("adic_ideal(E, W, 1)")
		whole := field.CarrierSubfield.Read(residueW[3])
		inside := a.Have(
			"the image of 𝒪_P lies in the residue field at W",
			"«kP» ⊆ «kW».carrier",
			By(degree[2], field.SubfieldSubset.At(residueField, base)))
		b, basis := a.ObtainAs[Fun[Nat, Set[Complex]]](
			"an indexed basis of the residue field at W over that image, of length f(W/P)",
			"∃b:(num → set(complex)). indexed_module_basis(«residueScalars», «space», nf_rel_f(F, E, P, W), b)",
			By(
				degree[2],
				degree[3],
				degree[4],
				whole,
				inside,
				field_extension.DegreeIndexedBasis.Read(residueW[3]).At(base, classes)))
		vectors := a.Have(
			"the residue field at W is a vector space over the image",
			"module_on(«residueScalars», «space»)",
			By(degree[2], whole, inside, field_extension.ExtensionModuleOn.Read(residueW[3]).At(base, classes)))
		combination := a.Conjuncts(
			GroupPremises(
				vectors,
				basis,
				At(
					module_dimension.IndexedBasisCombination,
					a.TermAs[module_record.RingOps[Set[Complex]]]("«residueScalars»"),
					a.TermAs[module_record.ModuleOps[Set[Complex], Set[Complex]]]("«space»"),
					a.TermAs[Nat]("nf_rel_f(F, E, P, W)"),
					b)),
			"every class is a combination of the basis",
			"a vanishing combination has zero coefficients")
		ideal := a.Have(
			"𝔪_W is an ideal of 𝒪_W",
			"ring_ideal(«O», adic_ideal(E, W, 1))",
			By(residueW[2], ring_ideal.MaximalIdealIdeal.At(valuationRing, maximal)))
		projection := a.Have(
			"reduction modulo 𝔪_W is a ring homomorphism onto the residue field",
			"ring_homomorphism(«O», field_ring(«kW»), «rho») ∧ "+
				"image(«rho», adic_ideal(E, W, 0)) = «kW».carrier",
			By(
				ideal,
				quotient_ring.IdealQuotientProjection.Read(residueW[1]).At(maximal),
				quotient_ring.IdealQuotientFieldRing,
				field.FieldRingDef,
				module_record.RestrictRingDef))
		reduction := a.Conjuncts(
			projection,
			"reduction modulo 𝔪_W is a ring homomorphism",
			"onto the residue field")
		f := a.TermAs[Nat]("nf_rel_f(F, E, P, W)")
		indices := a.TermAs[Set[Nat]]("«I»")
		fieldRingW := a.TermAs[module_record.RingOps[Complex]]("field_ring(adic_field(E, W))")
		ringW := a.TermAs[Set[Complex]]("adic_ideal(E, W, 0)")
		lifts := a.Have(
			"each basis class is the class of an integer of E, the integers being dense in 𝒪_W",
			Statement{
				Binders:    "∀i:num.",
				Hypotheses: []string{"i < nf_rel_f(F, E, P, W)"},
				Conclusion: "∃x:complex. x ∈ nf_integers(E).carrier ∧ b(i) = «rho»(adic_map(E, W, x))",
			},
			Derive(func(c *Argument) {
				i := c.FixAs[Nat]("i")
				below := c.Assume()
				inClasses := c.Have(
					"b(i) is a class of 𝒪_W modulo 𝔪_W",
					"b(i) ∈ «kW».carrier",
					By(
						below,
						basis,
						linear_independence.IndexedBasisInCarrier.At(
							c.TermAs[module_record.RingOps[Set[Complex]]]("«residueScalars»"),
							c.TermAs[module_record.ModuleOps[Set[Complex], Set[Complex]]]("«space»"),
							f,
							b,
							i),
						module_record.RestrictModuleDef))
				y, yParts := c.ObtainAs[Complex](
					"the class of some y in 𝒪_W",
					"∃y:complex. y ∈ adic_ideal(E, W, 0) ∧ «rho»(y) = b(i)",
					BySets(reduction[1], inClasses))
				yIn := c.Conjuncts(
					yParts,
					"y lies in 𝒪_W",
					"its class is b(i)")
				x, near := c.ObtainAs[Complex](
					"an integer x of E with y − x in 𝔪_W",
					"∃x:complex. "+
						"    x ∈ nf_integers(E).carrier ∧ adic_field(E, W).sub(y, adic_map(E, W, x)) ∈ adic_ideal(E, W, 1)",
					By(hosts[1], hosts[3], yIn[0], local_fields.AdicIntegersDense.At(E, W, c.TermAs[Nat]("1"), y)))
				nearParts := c.Conjuncts(
					near,
					"x is an integer of E",
					"y − x lies in 𝔪_W")
				integral := c.Have(
					"x lies in 𝒪_W",
					"adic_map(E, W, x) ∈ adic_ideal(E, W, 0)",
					By(
						hosts[1],
						hosts[3],
						nearParts[0],
						local_fields.AdicIdealOfIntegers.At(E, W, c.TermAs[Nat]("0"), x),
						ring_ideal.IdealPowZero))
				c.Take(x)
				c.Show(
					"y and x have one class, their difference lying in 𝔪_W",
					By(
						nearParts[0],
						nearParts[1],
						yIn[1],
						ideal,
						quotient_ring.CosetEqIff.Read(residueW[1]).At(
							maximal,
							c.MemberOf[on.Any](y, yIn[0]),
							c.MemberOf[on.Any](c.TermAs[Complex]("adic_map(E, W, x)"), integral)),
						quotient_ring.IdealQuotientProjectionDef,
						module_record.RestrictRingDef))
			}))
		u, lifted := a.ObtainAs[Fun[Nat, Complex]](
			"choose such integers u(i)",
			"∃u:(num → complex). ∀i:num. "+
				"    i < nf_rel_f(F, E, P, W) ⇒ u(i) ∈ nf_integers(E).carrier ∧ b(i) = «rho»(adic_map(E, W, u(i)))",
			By(lifts))
		images := a.Have(
			"the uᵢ lie in 𝒪_W",
			"∀i:num. i < nf_rel_f(F, E, P, W) ⇒ adic_map(E, W, u(i)) ∈ adic_ideal(E, W, 0)",
			Derive(func(c *Argument) {
				c.FixAs[Nat]("i")
				below := c.Assume()
				c.Show(
					"an integer of E lies in 𝒪_W",
					By(
						hosts[1],
						hosts[3],
						below,
						lifted,
						local_fields.AdicIdealOfIntegers.At(E, W, c.TermAs[Nat]("0"), c.TermAs[Complex]("u(i)")),
						ring_ideal.IdealPowZero))
			}))
		reduceSum := a.Have(
			"reduction modulo 𝔪_W carries a combination of the uᵢ with lifted "+
				"coefficients to the combination of the basis with the reduced coefficients",
			Statement{
				Binders:    "∀c:(num → complex).",
				Hypotheses: []string{"∀i:num. i < nf_rel_f(F, E, P, W) ⇒ c(i) ∈ adic_ideal(F, P, 0)"},
				Conclusion: "module_sum(adic_field(E, W).add, " +
					"    adic_field(E, W).zero, " +
					"    «I», " +
					"    λi:num. adic_field(E, W).mul(adic_lift(F, E, P, W, c(i)), adic_map(E, W, u(i)))) ∈ " +
					"adic_ideal(E, W, 0) ∧ " +
					"«rho»(module_sum(adic_field(E, W).add, " +
					"        adic_field(E, W).zero, " +
					"        «I», " +
					"        λi:num. adic_field(E, W).mul(adic_lift(F, E, P, W, c(i)), adic_map(E, W, u(i))))) = " +
					"module_sum(«kW».add, «kW».zero, «I», λi:num. «kW».mul(«reduce»(c(i)), b(i)))",
			},
			Derive(func(c *Argument) {
				c.FixAs[Fun[Nat, Complex]]("c")
				cIn := c.Assume()
				terms := c.Have(
					"each term lies in 𝒪_W, and reduces to the product of the classes",
					Statement{
						Binders:    "∀i:num.",
						Hypotheses: []string{"i ∈ «I»"},
						Conclusion: "adic_field(E, W).mul(adic_lift(F, E, P, W, c(i)), adic_map(E, W, u(i))) ∈ " +
							"adic_ideal(E, W, 0) ∧ " +
							"«rho»(adic_field(E, W).mul(adic_lift(F, E, P, W, c(i)), adic_map(E, W, u(i)))) = " +
							"«kW».mul(«reduce»(c(i)), b(i))",
					},
					Derive(func(g *Argument) {
						i := g.FixAs[Nat]("i")
						below := g.Have(
							"i < f(W/P)",
							"i < nf_rel_f(F, E, P, W)",
							BySets(g.Assume()))
						ci := g.TermAs[Complex]("c(i)")
						coefficient := g.Have(
							"c(i) lies in 𝒪_P",
							"c(i) ∈ adic_ideal(F, P, 0)",
							By(below, cIn.At(i)))
						liftIn := g.Conjuncts(
							GroupPremises(extension, prime, above, coefficient, At(AdicLiftIntegers, F, E, P, W, ci)),
							"the lift of c(i) lies in 𝒪_W",
							"and in 𝔪_W exactly when c(i) lies in 𝔪_P")
						liftTerm := g.TermAs[Complex]("adic_lift(F, E, P, W, c(i))")
						imageTerm := g.TermAs[Complex]("adic_map(E, W, u(i))")
						imageIn := g.Have(
							"u(i) lies in 𝒪_W",
							"adic_map(E, W, u(i)) ∈ adic_ideal(E, W, 0)",
							By(below, images.At(i)))
						g.Show(
							"𝒪_W is closed under products, and reduction is multiplicative",
							By(
								below,
								lifted,
								residueW[0],
								comm_ring.SubringMul.At(fieldRingW, ringW, liftTerm, imageTerm),
								ring_homomorphism.MapMul.Read(reduction[0]).At(
									g.MemberOf[on.Any](liftTerm, liftIn[0]),
									g.MemberOf[on.Any](imageTerm, imageIn)),
								field.FieldRingDef,
								module_record.RestrictRingDef))
					}))
				summands := c.TermAs[Fun[Nat, Complex]](
					"λi:num. adic_field(E, W).mul(adic_lift(F, E, P, W, c(i)), adic_map(E, W, u(i)))")
				c.Show(
					"𝒪_W is closed under finite sums, and reduction carries a sum to the sum of the reductions",
					By(
						terms,
						num_segment.FiniteBelowStrict.At(f),
						finite_sum.ModuleSumIn.Read(comm_ring.AddMonoidOn.Read(residueW[1])).At(indices, summands),
						ring_homomorphism.MapSum.Read(reduction[0]).At(indices, summands),
						At(
							finite_sum.ModuleSumCongruence,
							c.TermAs[Op[Set[Complex]]]("«kW».add"),
							c.TermAs[Set[Complex]]("«kW».zero"),
							indices,
							c.TermAs[Fun[Nat, Set[Complex]]](
								"λi:num. «rho»(adic_field(E, W).mul(adic_lift(F, E, P, W, c(i)), adic_map(E, W, u(i))))"),
							c.TermAs[Fun[Nat, Set[Complex]]]("λi:num. «kW».mul(«reduce»(c(i)), b(i))")),
						field.FieldRingDef,
						module_record.RestrictRingDef))
			}))
		project := a.TermAs[Fun[Complex, Set[Complex]]]("«rho»")
		a.Take(u)
		a.Show(
			"the uᵢ represent the basis",
			Simp(Fwd(AdicResidueBasisDef)),
			SplitConjAll(
				Case(
					"they are integers of E",
					By(lifted)),
				Case(
					"they lie in 𝒪_W",
					By(images)),
				Case(
					"every element of 𝒪_W is a combination modulo 𝔪_W",
					Derive(func(c *Argument) {
						y := c.FixAs[Complex]("y")
						yIn := c.Assume()
						classY := c.Have(
							"the class of y lies in the residue field",
							"«rho»(y) ∈ «kW».carrier",
							By(yIn, reduction[1], set_image.FunInImage.At(project, ringW, y)))
						_, dParts := c.ObtainAs[Fun[Nat, Set[Complex]]](
							"write it as a combination of the basis",
							"∃d:(num → set(complex)). "+
								"    (∀i:num. i < nf_rel_f(F, E, P, W) ⇒ d(i) ∈ «kP») ∧ "+
								"    «rho»(y) = module_sum(«kW».add, «kW».zero, «I», λi:num. «kW».mul(d(i), b(i)))",
							By(
								classY,
								combination[0],
								module_record.RestrictModuleDef,
								module_record.RegularModuleDef,
								module_record.RestrictRingDef,
								field.FieldRingDef))
						d := c.Conjuncts(
							dParts,
							"its coefficients lie in the image of 𝒪_P",
							"it is the class of y")
						reductions := c.Have(
							"each coefficient is the reduction of the lift of an element of 𝒪_P",
							"∀i:num. i < nf_rel_f(F, E, P, W) ⇒ ∃x:complex. x ∈ adic_ideal(F, P, 0) ∧ d(i) = «reduce»(x)",
							BySets(d[0]))
						coefficients, cParts := c.ObtainAs[Fun[Nat, Complex]](
							"choose them",
							"∃c:(num → complex). ∀i:num. "+
								"    i < nf_rel_f(F, E, P, W) ⇒ c(i) ∈ adic_ideal(F, P, 0) ∧ d(i) = «reduce»(c(i))",
							By(reductions))
						cIn := c.Have(
							"they lie in 𝒪_P",
							"∀i:num. i < nf_rel_f(F, E, P, W) ⇒ c(i) ∈ adic_ideal(F, P, 0)",
							By(cParts))
						sums := c.Conjuncts(
							GroupPremises(cIn, reduceSum.At(coefficients)),
							"the combination of the lifts lies in 𝒪_W",
							"its class is the combination of the reduced coefficients")
						same := c.Have(
							"which is the combination of the dᵢ",
							"module_sum(«kW».add, «kW».zero, «I», λi:num. «kW».mul(d(i), b(i))) = "+
								"module_sum(«kW».add, «kW».zero, «I», λi:num. «kW».mul(«reduce»(c(i)), b(i)))",
							By(
								cParts,
								At(
									finite_sum.ModuleSumCongruence,
									c.TermAs[Op[Set[Complex]]]("«kW».add"),
									c.TermAs[Set[Complex]]("«kW».zero"),
									indices,
									c.TermAs[Fun[Nat, Set[Complex]]]("λi:num. «kW».mul(d(i), b(i))"),
									c.TermAs[Fun[Nat, Set[Complex]]]("λi:num. «kW».mul(«reduce»(c(i)), b(i))"))))
						combinationTerm := c.TermAs[Complex](
							"module_sum(adic_field(E, W).add, " +
								"    adic_field(E, W).zero, " +
								"    «I», " +
								"    λi:num. adic_field(E, W).mul(adic_lift(F, E, P, W, c(i)), adic_map(E, W, u(i))))")
						oneClass := c.Have(
							"y and the combination of the lifts have one class",
							"«rho»(y) = "+
								"«rho»(module_sum(adic_field(E, W).add, "+
								"        adic_field(E, W).zero, "+
								"        «I», "+
								"        λi:num. adic_field(E, W).mul(adic_lift(F, E, P, W, c(i)), adic_map(E, W, u(i)))))",
							By(d[1], same, sums[1]))
						cosets := c.Simplified(
							oneClass,
							Fwd(quotient_ring.IdealQuotientProjectionDef),
							Fwd(module_record.RestrictRingDef))
						c.Take(coefficients)
						c.Show(
							"so their difference lies in 𝔪_W",
							By(
								cIn,
								cosets,
								ideal,
								quotient_ring.CosetEqIff.Read(residueW[1]).At(
									maximal,
									c.MemberOf[on.Any](y, yIn),
									c.MemberOf[on.Any](combinationTerm, sums[0])),
								module_record.RestrictRingDef))
					})),
				Case(
					"a combination in 𝔪_W has its coefficients in 𝔪_P",
					Derive(func(c *Argument) {
						coefficients := c.FixAs[Fun[Nat, Complex]]("c")
						parts := c.Conjuncts(
							c.Assume(),
							"the coefficients lie in 𝒪_P",
							"the combination lies in 𝔪_W")
						sums := c.Conjuncts(
							GroupPremises(parts[0], reduceSum.At(coefficients)),
							"the combination of the lifts lies in 𝒪_W",
							"its class is the combination of the reduced coefficients")
						combinationTerm := c.TermAs[Complex](
							"module_sum(adic_field(E, W).add, " +
								"    adic_field(E, W).zero, " +
								"    «I», " +
								"    λi:num. adic_field(E, W).mul(adic_lift(F, E, P, W, c(i)), adic_map(E, W, u(i))))")
						zeroCoset := c.Have(
							"the combination of the lifts has the class of 0",
							"left_coset(adic_field(E, W).add, "+
								"    module_sum(adic_field(E, W).add, "+
								"        adic_field(E, W).zero, "+
								"        «I», "+
								"        λi:num. adic_field(E, W).mul(adic_lift(F, E, P, W, c(i)), adic_map(E, W, u(i)))), "+
								"    adic_ideal(E, W, 1)) = "+
								"adic_ideal(E, W, 1)",
							By(
								parts[1],
								ideal,
								quotient_ring.CosetEqIdealIff.Read(residueW[1]).At(
									maximal, c.MemberOf[on.Any](combinationTerm, sums[0])),
								module_record.RestrictRingDef))
						zeroClass := c.Have(
							"so it reduces to 0",
							"«rho»(module_sum(adic_field(E, W).add, "+
								"        adic_field(E, W).zero, "+
								"        «I», "+
								"        λi:num. adic_field(E, W).mul(adic_lift(F, E, P, W, c(i)), adic_map(E, W, u(i))))) = "+
								"«kW».zero",
							Simp(
								Fwd(quotient_ring.IdealQuotientProjectionDef),
								Fwd(quotient_ring.IdealQuotientFieldDef),
								Fwd(module_record.RestrictRingDef)),
							By(zeroCoset))
						vanishing := c.Have(
							"the combination of the reduced coefficients is 0",
							"module_sum(«kW».add, «kW».zero, «I», λi:num. «kW».mul(«reduce»(c(i)), b(i))) = «kW».zero",
							By(sums[1], zeroClass))
						inBase := c.Have(
							"the reduced coefficients lie in the image of 𝒪_P",
							"∀i:num. i < nf_rel_f(F, E, P, W) ⇒ «reduce»(c(i)) ∈ «kP»",
							BySets(parts[0]))
						zero := c.Have(
							"so they vanish, the basis being independent",
							"∀i:num. i < nf_rel_f(F, E, P, W) ⇒ «reduce»(c(i)) = «kW».zero",
							By(
								inBase,
								vanishing,
								combination[1].At(c.TermAs[Fun[Nat, Set[Complex]]]("λi:num. «reduce»(c(i))")),
								module_record.RestrictModuleDef,
								module_record.RegularModuleDef,
								module_record.RestrictRingDef,
								field.FieldRingDef))
						i := c.FixAs[Nat]("i")
						below := c.Assume()
						c.Show(
							"and a reduction vanishes only on 𝔪_P",
							By(below, parts[0].At(i), zero.At(i), degree[1].At(c.TermAs[Complex]("c(i)"))))
					}))))
	}),
})}

// AdicResidueOrder — for u₀, …, u_{f−1} of 𝒪_W whose combinations with
// coefficients of 𝒪_P lie in 𝔪_W only when the coefficients lie in 𝔪_P, a
// combination Σ c(i)·uᵢ with coefficients lifted from the completion at P
// lies in the n-th ideal at W exactly when every lifted coefficient does.
// One way the ideal holds the sums of products of its points with points
// of 𝒪_W. The other way, a combination with a nonzero coefficient has order
// e·ord(c(j)) for a nonzero coefficient c(j) of least order
// (AdicResidueLeastOrder), at most the order e·ord(c(i)) of every nonzero
// lifted coefficient.
var AdicResidueOrder = adicResidueOrderThm{family.Add(registry.ProofEntry{
	Name: "AdicResidueOrder",
	Key:  "prop_11f2dd90d817564a",
	Build: family.Theorem(Statement{
		Binders: "∀F E:field_ops(complex). ∀P W:set(complex). ∀u c:(num → complex). ∀n:num.",
		Hypotheses: []string{
			"nf_extension(F, E)",
			"nf_prime(F, P)",
			"W ∈ nf_fibre(F, E, P)",
			"∀i:num. i < nf_rel_f(F, E, P, W) ⇒ adic_map(E, W, u(i)) ∈ adic_ideal(E, W, 0)",
			"∀d:(num → complex). " +
				"    (∀i:num. i < nf_rel_f(F, E, P, W) ⇒ d(i) ∈ adic_ideal(F, P, 0)) ∧ " +
				"    «sum»(d) ∈ adic_ideal(E, W, 1) ⇒ " +
				"    ∀i:num. i < nf_rel_f(F, E, P, W) ⇒ d(i) ∈ adic_ideal(F, P, 1)",
			"∀i:num. i < nf_rel_f(F, E, P, W) ⇒ c(i) ∈ adic_field(F, P).carrier",
		},
		Conclusion: "«sum»(c) ∈ adic_ideal(E, W, n) ⇔ " +
			"(∀i:num. i < nf_rel_f(F, E, P, W) ⇒ adic_lift(F, E, P, W, c(i)) ∈ adic_ideal(E, W, n))",
		Abbrev: Abbrev{
			{Name: "sum", Text: "λd:(num → complex). " +
				"    module_sum(adic_field(E, W).add, " +
				"        adic_field(E, W).zero, " +
				"        {i:num | i < nf_rel_f(F, E, P, W)}, " +
				"        λi:num. adic_field(E, W).mul(adic_lift(F, E, P, W, d(i)), adic_map(E, W, u(i))))"},
		},
	}, func(
		a *Argument,
		F, E *Expr[FieldOps[Complex]],
		P, W *Expr[Set[Complex]],
		extension, prime, above Fact,
		u *Arrow[Nat, Complex],
		integral, independent Fact,
		c *Arrow[Nat, Complex],
		cIn Fact,
		n *Expr[Nat],
	) {
		hosts := extensionHosts(a, extension, above)
		modelW := chosenModel(a, hosts[1], hosts[3], E, W)
		orderW := a.TermAs[Fun[Complex, Int]]("adic_order(E, W)")
		indices := a.TermAs[Set[Nat]]("{i:num | i < nf_rel_f(F, E, P, W)}")
		ringW := field.RingOn.Read(modelW[0])
		closure := a.Have(
			"a combination whose lifted coefficients lie in a ball lies in it",
			Statement{
				Binders: "∀d:(num → complex). ∀m:num.",
				Hypotheses: []string{
					"∀i:num. i < nf_rel_f(F, E, P, W) ⇒ adic_lift(F, E, P, W, d(i)) ∈ adic_ideal(E, W, m)",
				},
				Conclusion: "«sum»(d) ∈ adic_ideal(E, W, m)",
			},
			Derive(func(b *Argument) {
				b.FixAs[Fun[Nat, Complex]]("d")
				m := b.FixAs[Nat]("m")
				small := b.Assume()
				terms := b.Have(
					"each term lies in the ball, a product of a point of it with a point of 𝒪_W",
					Statement{
						Binders:    "∀i:num.",
						Hypotheses: []string{"i ∈ {i:num | i < nf_rel_f(F, E, P, W)}"},
						Conclusion: "adic_field(E, W).mul(adic_lift(F, E, P, W, d(i)), adic_map(E, W, u(i))) ∈ " +
							"adic_ideal(E, W, m)",
					},
					Derive(func(g *Argument) {
						i := g.FixAs[Nat]("i")
						below := g.Have(
							"i < f(W/P)",
							"i < nf_rel_f(F, E, P, W)",
							BySets(g.Assume()))
						x := g.TermAs[Complex]("adic_lift(F, E, P, W, d(i))")
						y := g.TermAs[Complex]("adic_map(E, W, u(i))")
						xParts := ballParts(g, g.Unfolded(g.Have(
							"its lifted coefficient lies in the ball",
							"adic_lift(F, E, P, W, d(i)) ∈ adic_ideal(E, W, m)",
							By(below, small.At(i))), local_fields.AdicIdealDef))
						yParts := ballParts(g, g.Unfolded(g.Have(
							"uᵢ lies in 𝒪_W",
							"adic_map(E, W, u(i)) ∈ adic_ideal(E, W, 0)",
							By(below, integral.At(i))), local_fields.AdicIdealDef))
						xm := g.MemberOf[on.Any](x, xParts[0])
						ym := g.MemberOf[on.Any](y, yParts[0])
						g.Show(
							"orders add under products",
							Simp(Fwd(local_fields.AdicIdealDef), Fwd(field_completion.AdicBallDef)),
							ByArith(
								modelW[0],
								modelW[1],
								xParts[1],
								yParts[1],
								Read(valuation_order.OrderProductBound, modelW[0]).At(
									orderW, g.TermAs[Int]("&m"), g.TermAs[Int]("&0"), xm, ym),
								comm_ring.MulIn.Read(ringW).At(xm, ym)))
						_ = i
					}))
				monoid := b.Have(
					"the ball is an additive monoid",
					"comm_monoid_on(adic_ideal(E, W, m), adic_field(E, W).add, adic_field(E, W).zero)",
					By(
						modelW[1],
						Read(field_completion.AdicBallMonoid, modelW[0]).At(orderW, m),
						local_fields.AdicIdealDef))
				b.Show(
					"so it holds the finite sum of the terms",
					By(
						terms,
						num_segment.FiniteBelowStrict.At(b.TermAs[Nat]("nf_rel_f(F, E, P, W)")),
						finite_sum.ModuleSumIn.Read(monoid).At(
							indices,
							b.TermAs[Fun[Nat, Complex]](
								"λi:num. adic_field(E, W).mul(adic_lift(F, E, P, W, d(i)), adic_map(E, W, u(i)))"))))
			}))
		a.Iff()
		a.Backward(
			"a combination of points of the ball lies in it",
			func(b *Argument, small Fact) {
				b.Show(
					"the ball holds such combinations",
					By(small, closure.At(c, n)))
			})
		a.Forward(
			"a combination in the ball has its lifted coefficients in the ball",
			func(b *Argument, inBall Fact) {
				b.Cases(b.TermAs[Bool]("∃k:num. k < nf_rel_f(F, E, P, W) ∧ c(k) ≠ adic_field(F, P).zero"))
				b.Otherwise(
					"every coefficient is 0, and so is its lift",
					func(g *Argument, allZero Fact) {
						i := g.FixAs[Nat]("i")
						below := g.Assume()
						ciIn := g.Have(
							"c(i) lies in the completion at P",
							"c(i) ∈ adic_field(F, P).carrier",
							By(below, cIn.At(i)))
						g.Show(
							"the lift of 0 lies in every ideal",
							By(
								below,
								allZero,
								GroupPremises(
									extension, prime, above, ciIn, At(AdicLiftIdeal, F, E, P, W, n, g.TermAs[Complex]("c(i)")))))
					})
				b.When(
					"some coefficient is nonzero",
					func(g *Argument, some Fact) {
						k, kParts := g.UnpackAs[Nat](some, "k")
						kp := g.Conjuncts(
							kParts,
							"k < f",
							"c(k) ≠ 0")
						_, least := g.UnpackAs[Nat](
							GroupPremises(
								extension,
								prime,
								above,
								integral,
								independent,
								cIn,
								kp[0],
								kp[1],
								AdicResidueLeastOrder.At(F, E, P, W, u, c, k)),
							"j")
						leastParts := g.Conjuncts(
							least,
							"j < f(W/P)",
							"c(j) ≠ 0",
							"c(j) has least order among the nonzero coefficients",
							"the combination of the c(i) is nonzero",
							"of order e·ord(c(j))")
						inBallParts := ballParts(g, g.Unfolded(inBall, local_fields.AdicIdealDef))
						eNonnegative := g.Have(
							"e ≥ 0",
							"int_of_num(0) ≤ int_of_num(nf_rel_e(F, E, P, W))",
							ByArith())
						i := g.FixAs[Nat]("i")
						below := g.Assume()
						ciIn := g.Have(
							"c(i) lies in the completion at P",
							"c(i) ∈ adic_field(F, P).carrier",
							By(below, cIn.At(i)))
						liftI := g.Conjuncts(
							GroupPremises(
								extension, prime, above, ciIn, At(AdicLiftIdeal, F, E, P, W, n, g.TermAs[Complex]("c(i)"))),
							"the lift of c(i) lies in the completion at W",
							"it lies in the n-th ideal exactly when c(i) is 0 or n ≤ e·ord(c(i))")
						g.Show(
							"n ≤ e·ord(c(j)) ≤ e·ord(c(i)) for every nonzero c(i)",
							ByArith(
								below,
								liftI[1],
								leastParts[3],
								leastParts[4],
								inBallParts[1],
								leastParts[2].At(i),
								eNonnegative,
								int_ring.LessEqMulLeft.At(
									g.TermAs[Int]("int_of_num(nf_rel_e(F, E, P, W))"),
									g.TermAs[Int]("adic_order(F, P, c(j))"),
									g.TermAs[Int]("adic_order(F, P, c(i))"))))
					})
			})
	}),
})}

// CompletionDegree — for W above P, the lift of the completion at P into the
// completion at W extends F → E and multiplies orders by e, the completion at
// W is a finite extension of its image of degree e·f, and the order at W is
// the only valuation of the completion at W extending e times the order at P.
// The lift is the chosen one (AdicLiftChosen); the degree is AdicExtensionDegree,
// a basis of e·f products of lifted residue representatives and powers of a
// uniformizer; and uniqueness is AdicValuationUnique.
var CompletionDegree = completionDegreeThm{family.Add(registry.ProofEntry{
	Name: "CompletionDegree",
	Key:  "prop_bc09441b741b189c",
	Reading: "For w above v, the completion embedding gives degree ef and multiplies " +
		"orders by e. The absolute value extends uniquely to the specified completed extension.",
	Build: family.Theorem(Statement{
		Binders: "∀F E:field_ops(complex). ∀P W:set(complex).",
		Hypotheses: []string{
			"nf_extension(F, E)",
			"nf_prime(F, P)",
			"W ∈ nf_fibre(F, E, P)",
		},
		Conclusion: "trace_base_map(adic_field(F, P), adic_field(E, W), adic_lift(F, E, P, W)) ∧ " +
			"extension_degree(adic_field(E, W), adic_base(F, E, P, W), adic_field(E, W).carrier) = " +
			"nf_rel_e(F, E, P, W) * nf_rel_f(F, E, P, W) ∧ " +
			"(∀x:complex. x ∈ F.carrier ⇒ adic_lift(F, E, P, W, adic_map(F, P, x)) = adic_map(E, W, x)) ∧ " +
			"(∀x:complex. " +
			"    x ∈ field_units(adic_field(F, P)).carrier ⇒ " +
			"    adic_order(E, W, adic_lift(F, E, P, W, x)) = " +
			"    int_of_num(nf_rel_e(F, E, P, W)) * adic_order(F, P, x)) ∧ " +
			"(∀v:(complex → int). " +
			"    valuation_order(field_ring(adic_field(E, W)), v) ∧ " +
			"    (∀x:complex. " +
			"        x ∈ field_units(adic_field(F, P)).carrier ⇒ " +
			"        v(adic_lift(F, E, P, W, x)) = int_of_num(nf_rel_e(F, E, P, W)) * adic_order(F, P, x)) ⇒ " +
			"    ∀y:complex. y ∈ field_units(adic_field(E, W)).carrier ⇒ v(y) = adic_order(E, W, y))",
	}, func(
		a *Argument,
		F, E *Expr[FieldOps[Complex]],
		P, W *Expr[Set[Complex]],
		extension, prime, above Fact,
	) {
		hosts := extensionHosts(a, extension, above)
		modelP := chosenModel(a, hosts[0], prime, F, P)
		modelW := chosenModel(a, hosts[1], hosts[3], E, W)
		lift := a.Conjuncts(
			GroupPremises(extension, prime, above, AdicLiftChosen.At(F, E, P, W)),
			"the lift is a ring homomorphism",
			"it extends F → E",
			"it multiplies orders by e")
		degree := a.Conjuncts(
			GroupPremises(extension, prime, above, AdicExtensionDegree.At(F, E, P, W)),
			"the completion at W is a finite extension of the lift of the completion at P",
			"of degree e·f")
		a.Show(
			"the chosen lift, the degree e·f, and the uniqueness of the valuation",
			SplitConjAll(
				Case(
					"the lift makes the completion at W a finite extension of the completion at P",
					By(modelP[0], modelW[0], lift[0], degree[0], separable_trace_norm.TraceBaseMapDef, AdicBaseDef)),
				Case(
					"of degree e·f",
					By(degree[1])),
				Case(
					"the lift extends F → E",
					By(lift[1])),
				Case(
					"and multiplies orders by e",
					By(lift[2])),
				Case(
					"a valuation extending e·ord is the order at W",
					Derive(func(b *Argument) {
						v := b.FixAs[Fun[Complex, Int]]("v")
						hyp := b.Conjuncts(
							b.Assume(),
							"v is a valuation of the completion at W",
							"it extends e·ord")
						y := b.FixAs[Complex]("y")
						yUnit := b.Assume()
						b.Show(
							"by AdicValuationUnique",
							By(extension, prime, above, hyp[0], hyp[1], yUnit, AdicValuationUnique.At(F, E, P, W, v, y)))
					}))))
	}),
})}
