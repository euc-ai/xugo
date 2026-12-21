// unit_log.go — the logarithms of the units of a number field: a unit has
// order 0 at every prime, its logarithms sum to 0 over the places, the
// units in a bounded logarithmic box are finitely many, and the units of
// absolute value 1 everywhere are exactly the roots of unity.

package unit_theorem

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/integral_closure"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_lattice"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_places/number_field_places"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_places/relative_primes"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_ideals"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/integral_domain"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/integral_element"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_ideal"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_abs"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_field"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/real/real_exp_log"
	"github.com/euc-ai/xugo/library/proofs/real/real_order_ring"
	"github.com/euc-ai/xugo/library/proofs/real/real_pow"
	"github.com/euc-ai/xugo/library/proofs/real/real_sgn_abs"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/registry"
)

// UnitOrderZero — a unit of 𝒪_K has order 0 at every prime: x𝒪 = 𝒪 when
// x has an inverse in 𝒪, and 𝒪 has exponent 0 at every maximal ideal.
var UnitOrderZero = unitOrderZeroThm{family.Add(registry.ProofEntry{
	Name: "UnitOrderZero",
	Key:  "prop_277367940315a92c",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(complex). ∀P:set(complex). ∀x:complex.",
		Hypotheses: []string{
			"nf_host(K)",
			"x ∈ nf_units(K)",
		},
		Conclusion: "nf_order(K, P, x) = &0",
		Abbrev: Abbrev{
			{Name: "O", Text: "ring_of_integers(field_ring(K))"},
		},
	}, func(
		a *Argument,
		K *Expr[FieldOps[Complex]],
		P *Expr[Set[Complex]],
		x *Expr[Complex],
		host, unit Fact,
	) {
		numberField := a.Have(
			"the host field is a number field",
			"number_field(K)",
			By(host, number_field_places.NfHostDef))
		fieldK := a.Have(
			"a number field is a field",
			"field_on(K)",
			By(numberField, number_field.NumberFieldDef))
		parts := a.Conjuncts(
			GroupPremises(host, unit, UnitInverse.At(K, x)),
			"x is an integer",
			"x has an inverse in 𝒪")
		y, inverse := a.UnpackAs[Complex](parts[1], "y")
		cancel := a.Have(
			"multiplying by y and then by x is the identity",
			"∀z:complex. x * (y * z) = z",
			Derive(func(b *Argument) {
				z := b.FixAs[Complex]("z")
				b.Show(
					"x(yz) = (xy)z = z",
					By(
						Normalized,
						inverse,
						comm_monoid.Assoc.Read(complex_field.MulMonoid).At(x, y, z),
						comm_monoid.LeftIdentity.Read(complex_field.MulMonoid).At(z)))
			}))
		scaled := a.Have(
			"x𝒪 = 𝒪: x𝒪 ⊆ 𝒪, and every z in 𝒪 is x · yz",
			"image(K.mul(x), «O») = «O»",
			BySets(
				integral_closure.IntegralMul.Read(fieldK),
				host,
				numberField,
				cancel,
				parts[0],
				inverse,
				number_field_places.HostOperations))
		a.Show(
			"the order of x is the exponent of x𝒪 = 𝒪 at P, which is 0",
			By(
				fieldK,
				numberField,
				scaled,
				number_field_places.NfOrderDef,
				number_ideals.UnitIdealExponents.Read(fieldK)))
	}),
})}

// UnitLogSum — the logarithms of a unit, weighted by the places, sum to
// 0. The product formula reads it at x with no finite prime contributing,
// since x has order 0 at each, so the archimedean average of log|u(x)|
// over the embeddings vanishes; read over the places, each complex place
// standing for its conjugate pair, that is the weighted sum.
var UnitLogSum = unitLogSumThm{family.Add(registry.ProofEntry{
	Name: "UnitLogSum",
	Key:  "prop_2732887376274b79",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(complex). ∀x:complex.",
		Hypotheses: []string{
			"nf_host(K)",
			"x ∈ nf_units(K)",
		},
		Conclusion: "Σ_{u∈nf_arch(K)} real_of_num(nf_mult(u)) * log(|u(x)|) = &0",
		Abbrev: Abbrev{
			{Name: "O", Text: "ring_of_integers(field_ring(K))"},
		},
	}, func(a *Argument, K *Expr[FieldOps[Complex]], x *Expr[Complex], host, unit Fact) {
		xParts := a.Conjuncts(
			GroupPremises(host, unit, At(UnitInverseIn, K, x)),
			"x lies in K",
			"x is not zero",
			"its inverse is a unit",
			"x x⁻¹ = 1")
		inField, nonzero := xParts[0], xParts[1]
		noPrimes := a.Have(
			"x has order 0 at every prime",
			"nf_support(K, x) = ∅",
			BySets(host, unit, UnitOrderZero, number_field_places.NfSupportDef.At(K, x)))
		formula := a.Have(
			"the product formula at x",
			"(Σ_{u∈nf_embeddings(K)} log(|u(x)|)) / &nf_degree(K) + "+
				"Σ_{P∈nf_support(K, x)} nf_weight(K, P) * nf_log_abs(K, P, x) = "+
				"&0",
			By(host, inField, nonzero, relative_primes.ProductFormula.At(K, x)))
		finitePart := a.Have(
			"no prime contributes",
			"Σ_{P∈nf_support(K, x)} nf_weight(K, P) * nf_log_abs(K, P, x) = &0",
			BySets(noPrimes, real_sum.EqZero))
		average := a.Have(
			"so the archimedean average vanishes",
			"(Σ_{u∈nf_embeddings(K)} log(|u(x)|)) / &nf_degree(K) = &0",
			ByArith(formula, finitePart))
		embeddings := a.Have(
			"there are [K:ℚ] embeddings",
			"finite(nf_embeddings(K)) ∧ card(nf_embeddings(K)) = nf_degree(K)",
			By(host, number_field_places.HostIntegralBasis.At(K), number_field_places.Places))
		total := a.Have(
			"the sum of log|u(x)| over the embeddings is 0",
			"Σ_{u∈nf_embeddings(K)} log(|u(x)|) = &0",
			Derive(func(b *Argument) {
				degree := b.TermAs[Nat]("nf_degree(K)")
				b.Cases(b.Term("nf_degree(K) = 0"))
				b.When(
					"with no embeddings the sum is empty",
					func(c *Argument, zero Fact) {
						empty := c.Have(
							"there are no embeddings",
							"nf_embeddings(K) = ∅",
							By(
								Normalized,
								zero,
								embeddings,
								cardinality.CardEqZero.At(c.TermAs[Set[Fun[Complex, Complex]]]("nf_embeddings(K)"))))
						c.Show(
							"a sum over ∅ is 0",
							BySets(empty, real_sum.EqZero))
					})
				b.Otherwise(
					"otherwise the average is the sum divided by a positive degree",
					func(c *Argument, positive Fact) {
						degreePositive := c.Have(
							"the degree is positive",
							"&0 < real_of_num(nf_degree(K))",
							ByArith(positive, real_order_ring.OfNumLessThan.At(c.Ctx().Nat(0), degree)))
						c.Show(
							"a quotient by a positive number vanishes only with its numerator",
							ByArith(average, degreePositive))
					})
			}))
		a.Show(
			"read over the places, the sum over the embeddings is the weighted sum",
			By(
				host,
				total,
				number_field_lattice.ArchSum.At(
					K, a.TermAs[Fun[Fun[Complex, Complex], Real]]("λu:(complex → complex). log(|u(x)|)")),
				complex_abs.AbsConj))
	}),
})}

// UnitLogBox — a bounded logarithmic box holds finitely many units. A
// unit whose logarithms are at most R in absolute value at the places is
// an integer at most exp(R) at every embedding — at a place directly, at
// the conjugate of a place through |ū(x)| = |u(x)| — and the integers
// bounded at every embedding are finitely many.
var UnitLogBox = unitLogBoxThm{family.Add(registry.ProofEntry{
	Name: "UnitLogBox",
	Key:  "prop_2a9dce3746df0ded",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(complex). ∀R:real.",
		Hypotheses: []string{
			"nf_host(K)",
		},
		Conclusion: "finite(«logBox»)",
		Abbrev: Abbrev{
			{Name: "logBox", Text: "{x:complex | " +
				"    x ∈ nf_units(K) ∧ (∀u:(complex → complex). u ∈ nf_arch(K) ⇒ |log(|u(x)|)| ≤ R)}"},
		},
	}, func(a *Argument, K *Expr[FieldOps[Complex]], R *Expr[Real], host Fact) {
		logBound := a.Have(
			"a nonnegative t with |log t| ≤ R is at most exp(R)",
			"∀t:real. &0 ≤ t ∧ |log(t)| ≤ R ⇒ t ≤ exp(R)",
			Derive(func(b *Argument) {
				t := b.FixAs[Real]("t")
				bounds := b.Assume()
				b.Cases(b.Term("t = &0"))
				b.When(
					"0 is below the positive exp(R)",
					func(c *Argument, zero Fact) {
						c.Show(
							"0 ≤ exp(R)",
							ByArith(zero, real_exp_log.ExpPositive.At(R)))
					})
				b.Otherwise(
					"a positive t is exp(log t), and log t ≤ R",
					func(c *Argument, positive Fact) {
						c.Show(
							"t = exp(log t) ≤ exp(R)",
							ByArith(
								positive,
								bounds,
								real_exp_log.ExpLog.At(t),
								real_exp_log.ExpLessIff.At(R, c.TermAs[Real]("log(t)")),
								real_sgn_abs.RealAbsDef))
					})
			}))
		b, basis := a.UnpackAs[Fun[Nat, Complex]](
			GroupPremises(host, number_field_places.HostIntegralBasis.At(K)), "b")
		placesFacts := a.Conjuncts(
			GroupPremises(host, basis, number_field_places.Places.At(K, b)),
			"finitely many embeddings",
			"[K:ℚ] of them",
			"the primes above each p",
			"the embedding boxes are finite and bounded in coordinates",
			"the finite places")
		_, boxBounds := a.UnpackAs[Real](placesFacts[3], "C")
		boxes := a.Have(
			"every embedding box of nonnegative radius is finite",
			"∀r:real. &0 ≤ r ⇒ finite(nf_box(K, r))",
			By(boxBounds))
		expR := a.TermAs[Real]("exp(R)")
		finiteBox := a.Have(
			"in particular the box of radius exp(R)",
			"finite(nf_box(K, exp(R)))",
			ByArith(boxes.At(expR), real_exp_log.ExpPositive.At(R)))
		pointwise := a.Have(
			"a unit in the logarithmic box lies in the embedding box of radius exp(R)",
			"∀x:complex. x ∈ «logBox» ⇒ x ∈ nf_box(K, exp(R))",
			Derive(func(b *Argument) {
				b.FixAs[Complex]("x")
				given := b.Assume()
				facts := b.Conjuncts(
					b.Have(
						"x is a unit whose logarithms are at most R in absolute value",
						"x ∈ nf_units(K) ∧ (∀u:(complex → complex). u ∈ nf_arch(K) ⇒ |log(|u(x)|)| ≤ R)",
						BySets(given)),
					"x is a unit",
					"its logarithms are at most R in absolute value")
				ringUnit := b.Have(
					"x is a unit of the integer ring",
					"ring_unit(restrict_ring(field_ring(K), ring_of_integers(field_ring(K))), x)",
					BySets(facts[0], NfUnitsDef, number_field_places.NfIntegersDef))
				bounded := b.Have(
					"x is at most exp(R) at every embedding",
					"∀u:(complex → complex). u ∈ nf_embeddings(K) ⇒ |u(x)| ≤ exp(R)",
					Derive(func(c *Argument) {
						c.FixAs[Fun[Complex, Complex]]("u")
						embedding := c.Assume()
						value := c.TermAs[Complex]("u(x)")
						c.Show(
							"u or ū is a place, and |ū(x)| = |u(x)|",
							By(
								facts[1],
								embedding,
								number_field_lattice.ArchPlaces.At(K),
								logBound.At(c.TermAs[Real]("|u(x)|")),
								complex_abs.AbsConj.At(value),
								complex_abs.AbsNonneg.At(value)))
					}))
				b.Show(
					"x is an integer bounded at every embedding",
					Simp(Fwd(number_field_places.NfBoxDef)),
					BySets(bounded, ringUnit, ring_ideal.RingUnitDef, module_record.RestrictRingCarrier))
			}))
		inside := a.Have(
			"so the logarithmic box lies in the embedding box",
			"«logBox» ⊆ nf_box(K, exp(R))",
			BySets(pointwise))
		a.Show(
			"a subset of a finite set is finite",
			By(finiteBox, inside, finite_set.FiniteSubset))
	}),
})}

// RootOfUnityIntegral — a root of unity in the field is an algebraic
// integer: a power of it is 1, which is an integer, so it is integral over
// the integers, and the integers are integrally closed.
var RootOfUnityIntegral = rootOfUnityIntegralThm{family.Add(registry.ProofEntry{
	Name: "RootOfUnityIntegral",
	Key:  "prop_2f577f6e4920f4a7",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(complex). ∀z:complex. ∀n:num.",
		Hypotheses: []string{
			"nf_host(K)",
			"z ∈ K.carrier",
			"0 < n",
			"monoid_pow(complex_mul, &1, z, n) = &1",
		},
		Conclusion: "z ∈ «O»",
		Abbrev: Abbrev{
			{Name: "O", Text: "ring_of_integers(field_ring(K))"},
		},
	}, func(
		a *Argument,
		K *Expr[FieldOps[Complex]],
		z *Expr[Complex],
		n *Expr[Nat],
		host, inField, positive, root Fact,
	) {
		numberField := a.Have(
			"the host field is a number field",
			"number_field(K)",
			By(host, number_field_places.NfHostDef))
		fieldK := a.Have(
			"a number field is a field",
			"field_on(K)",
			By(numberField, number_field.NumberFieldDef))
		integers := a.TermAs[Set[Complex]]("«O»")
		power := a.Have(
			"in the field's own ring, zⁿ is 1, an integer, and 1 ≠ 0",
			"field_ring(K).one ≠ field_ring(K).zero ∧ "+
				"monoid_pow(field_ring(K).mul, field_ring(K).one, z, n) = K.one ∧ "+
				"K.one ∈ «O» ∧ "+
				"z ∈ field_ring(K).carrier",
			ByArith(
				host,
				numberField,
				root,
				inField,
				integral_closure.IntegersAreIntegral.Read(fieldK),
				number_field_places.HostOperations.At(K),
				At(field.FieldRingDef, K)))
		overIntegers := a.Have(
			"so z is integral over 𝒪",
			"integral_over(restrict_ring(field_ring(K), «O»), z)",
			By(
				numberField,
				positive,
				power,
				At(integral_element.IntegralFromPower.Read(field.RingOn.Read(fieldK)), integers, z, n),
				integral_closure.IntegralClosureSubring.Read(fieldK)))
		a.Show(
			"and 𝒪 is integrally closed",
			By(
				numberField,
				overIntegers,
				inField,
				At(integral_closure.IntegralTransitiveOverIntegers.Read(fieldK), integers, z),
				integral_closure.IntegralClosureSubring.Read(fieldK),
				set_order.SubsetRefl))
	}),
})}

// RootsAreUnits — a root of unity of the field is a unit of 𝒪_K and has
// absolute value 1 at every place. Its inverse is a root of unity too, so
// both are algebraic integers; and an embedding carries xⁿ = 1 to
// u(x)ⁿ = 1, whose absolute value is 1.
var RootsAreUnits = rootsAreUnitsThm{family.Add(registry.ProofEntry{
	Name: "RootsAreUnits",
	Key:  "prop_860adaa9946d9ecf",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(complex). ∀x:complex.",
		Hypotheses: []string{
			"nf_host(K)",
			"x ∈ nf_roots(K)",
		},
		Conclusion: "x ∈ nf_units(K) ∧ (∀u:(complex → complex). u ∈ nf_arch(K) ⇒ |u(x)| = &1)",
		Abbrev: Abbrev{
			{Name: "O", Text: "ring_of_integers(field_ring(K))"},
		},
	}, func(a *Argument, K *Expr[FieldOps[Complex]], x *Expr[Complex], host, root Fact) {
		rootFacts := a.Conjuncts(
			a.Have(
				"x lies in K and some positive power of it is 1",
				"x ∈ K.carrier ∧ (∃n:num. 0 < n ∧ monoid_pow(complex_mul, &1, x, n) = &1)",
				BySets(root, NfRootsDef)),
			"x lies in K",
			"some positive power of x is 1")
		inField := rootFacts[0]
		n, order := a.UnpackAs[Nat](rootFacts[1], "n")
		powerFacts := a.Conjuncts(
			order,
			"n is positive",
			"xⁿ = 1")
		positive, power := powerFacts[0], powerFacts[1]
		numberField := a.Have(
			"the host field is a number field",
			"number_field(K)",
			By(host, number_field_places.NfHostDef))
		fieldK := a.Have(
			"a number field is a field",
			"field_on(K)",
			By(numberField, number_field.NumberFieldDef))
		nonzero := a.Have(
			"0ⁿ = 0 ≠ 1, so x ≠ 0",
			"x ≠ &0",
			ByArith(
				positive,
				power,
				comm_ring.ZeroPowOn.Read(complex_field.CommRingOn).At(n),
				complex_field.ComplexRingDef))
		y := a.TermAs[Complex]("K.inv(x)")
		inverse := a.Have(
			"x has an inverse in K",
			"K.inv(x) ∈ K.carrier ∧ x * K.inv(x) = &1",
			By(
				Normalized,
				host,
				nonzero,
				inField,
				At(field.InvIn.Read(fieldK), x),
				At(field.MulRightInverseOn.Read(fieldK), x),
				number_field_places.HostOperations.At(K)))
		inversePower := a.Have(
			"(x⁻¹)ⁿ = (xⁿ)⁻¹ = 1",
			"monoid_pow(complex_mul, &1, K.inv(x), n) = &1",
			By(
				power,
				inverse,
				comm_monoid.PowInverse.Read(complex_field.MulMonoid).At(x, y, n),
				comm_monoid.LeftIdentity.Read(complex_field.MulMonoid)))
		inverseFacts := a.Conjuncts(
			inverse,
			"x⁻¹ lies in K",
			"x x⁻¹ = 1")
		integers := a.Have(
			"x and its inverse are roots of unity, so algebraic integers",
			"x ∈ «O» ∧ K.inv(x) ∈ «O»",
			By(
				host,
				positive,
				power,
				inversePower,
				inField,
				inverseFacts[0],
				RootOfUnityIntegral.At(K, x, n),
				RootOfUnityIntegral.At(K, y, n)))
		ringUnit := a.Have(
			"so x is a unit of the integer ring",
			"ring_unit(restrict_ring(field_ring(K), «O»), x)",
			By(
				host,
				integers,
				inverse,
				ring_ideal.RingUnitDef,
				module_record.RestrictRingDef,
				field.FieldRingDef,
				number_field_places.HostOperations))
		unitX := a.Have(
			"a unit of 𝒪_K",
			"x ∈ nf_units(K)",
			BySets(ringUnit, NfUnitsDef, number_field_places.NfIntegersDef))
		onCircle := a.Have(
			"at every place u(x)ⁿ = u(xⁿ) = 1, so |u(x)| = 1",
			"∀u:(complex → complex). u ∈ nf_arch(K) ⇒ |u(x)| = &1",
			Derive(func(b *Argument) {
				u := b.FixAs[Fun[Complex, Complex]]("u")
				place := b.Assume()
				embedding := b.Have(
					"a place is an embedding",
					"u ∈ nf_embeddings(K)",
					BySets(place, number_field_lattice.ArchPlaces.At(K)))
				image := b.Have(
					"u(x)ⁿ = u(xⁿ) = u(1) = 1",
					"monoid_pow(complex_mul, &1, u(x), n) = &1",
					By(host, power, inField, embedding, number_field_places.EmbeddingMultiplicativeLaws.At(K, u)))
				b.Show(
					"a root of unity in ℂ has absolute value 1",
					ByArith(positive, image, complex_abs.AbsRootOfUnity.At(b.TermAs[Complex]("u(x)"), n)))
			}))
		a.Show(
			"both assertions",
			By(unitX, onCircle))
	}),
})}

// UnitsOnCircleAreRoots — a unit of absolute value 1 at every place is a
// root of unity. All its powers are units with absolute value 1 at every
// place, so they lie in the logarithmic box of radius 0, which is finite;
// two powers xⁱ = xʲ with i < j then agree, and cancelling xⁱ ≠ 0 leaves
// x^(j − i) = 1.
var UnitsOnCircleAreRoots = unitsOnCircleAreRootsThm{family.Add(registry.ProofEntry{
	Name: "UnitsOnCircleAreRoots",
	Key:  "prop_c52652a95a6a1fb7",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(complex). ∀x:complex.",
		Hypotheses: []string{
			"nf_host(K)",
			"x ∈ nf_units(K)",
			"∀u:(complex → complex). u ∈ nf_arch(K) ⇒ |u(x)| = &1",
		},
		Conclusion: "x ∈ nf_roots(K)",
		Abbrev: Abbrev{
			{Name: "power", Text: "λk:num. monoid_pow(complex_mul, &1, x, k)"},
			{Name: "flat", Text: "{y:complex | " +
				"    y ∈ nf_units(K) ∧ (∀u:(complex → complex). u ∈ nf_arch(K) ⇒ |log(|u(y)|)| ≤ &0)}"},
		},
	}, func(a *Argument, K *Expr[FieldOps[Complex]], x *Expr[Complex], host, unit, onCircle Fact) {
		numberField := a.Have(
			"the host field is a number field",
			"number_field(K)",
			By(host, number_field_places.NfHostDef))
		fieldK := a.Have(
			"a number field is a field",
			"field_on(K)",
			By(numberField, number_field.NumberFieldDef))
		xParts := a.Conjuncts(
			GroupPremises(host, unit, At(UnitInverseIn, K, x)),
			"x lies in K",
			"x is not zero",
			"its inverse is a unit",
			"x x⁻¹ = 1")
		inField, nonzero := xParts[0], xParts[1]
		powers := a.Have(
			"every power of x is a unit of absolute value 1 at every place, so of logarithm 0",
			"∀k:num. monoid_pow(complex_mul, &1, x, k) ∈ «flat»",
			Derive(func(b *Argument) {
				k := b.FixAs[Nat]("k")
				powerUnit := b.Have(
					"a power of a unit is a unit",
					"monoid_pow(complex_mul, &1, x, k) ∈ nf_units(K)",
					By(host, unit, UnitPowerIn.At(K, x, k)))
				powerOnCircle := b.Have(
					"at every place |u(xᵏ)| = |u(x)|ᵏ = 1",
					"∀u:(complex → complex). u ∈ nf_arch(K) ⇒ |u(monoid_pow(complex_mul, &1, x, k))| = &1",
					Derive(func(c *Argument) {
						u := c.FixAs[Fun[Complex, Complex]]("u")
						place := c.Assume()
						embedding := c.Have(
							"a place is an embedding",
							"u ∈ nf_embeddings(K)",
							BySets(place, number_field_lattice.ArchPlaces.At(K)))
						mapped := c.Have(
							"u(xᵏ) = u(x)ᵏ",
							"u(monoid_pow(complex_mul, &1, x, k)) = monoid_pow(complex_mul, &1, u(x), k)",
							By(host, inField, embedding, number_field_places.EmbeddingMultiplicativeLaws.At(K, u)))
						c.Show(
							"|u(x)ᵏ| = |u(x)|ᵏ = 1ᵏ = 1",
							By(
								onCircle.At(u),
								place,
								mapped,
								complex_abs.AbsPow.At(c.TermAs[Complex]("u(x)"), k),
								real_pow.OnePow.At(k)))
					}))
				b.Show(
					"log 1 = 0",
					BySets(
						powerUnit,
						b.Have(
							"its logarithms vanish at every place",
							"∀u:(complex → complex). u ∈ nf_arch(K) ⇒ |log(|u(monoid_pow(complex_mul, &1, x, k))|)| ≤ &0",
							ByArith(powerOnCircle, real_exp_log.LogOne))))
			}))
		power := a.TermAs[Fun[Nat, Complex]]("«power»")
		finiteImage := a.Have(
			"the powers of x lie in the finite logarithmic box of radius 0",
			"finite(image(«power», 𝕌))",
			By(
				host,
				a.Have(
					"the powers of x lie in the box",
					"image(«power», 𝕌) ⊆ «flat»",
					BySets(powers)),
				UnitLogBox.At(K, a.TermAs[Real]("&0")),
				finite_set.FiniteSubset))
		notInjective := a.Have(
			"so k ↦ xᵏ is not one-to-one on the infinitely many naturals",
			"¬injective_on(𝕌, «power»)",
			By(
				finiteImage,
				finite_set.InfiniteImageInj.At(power, a.TermAs[Set[Nat]]("𝕌")),
				num_segment.Infinite,
				finite_set.InfiniteDef))
		repeat := a.Have(
			"two different powers agree",
			"∃i j:num. i ≠ j ∧ monoid_pow(complex_mul, &1, x, i) = monoid_pow(complex_mul, &1, x, j)",
			By(notInjective, functions.InjectiveOnDef, set_basic.InUniv))
		i, _, period := a.Obtain2As[Nat, Nat](
			"so xⁱ = xʲ with i < j",
			"∃i j:num. i < j ∧ monoid_pow(complex_mul, &1, x, i) = monoid_pow(complex_mul, &1, x, j)",
			Derive(func(b *Argument) {
				i, j, different := b.Unpack2As[Nat, Nat](repeat, "i", "j")
				b.Cases(b.Term("i < j"))
				b.When(
					"i is the smaller",
					func(c *Argument, smaller Fact) {
						c.Take(i)
						c.Take(j)
						c.Show(
							"as found",
							By(smaller, different))
					})
				b.Otherwise(
					"j is the smaller",
					func(c *Argument, larger Fact) {
						c.Take(j)
						c.Take(i)
						c.Show(
							"the same pair the other way round",
							ByArith(larger, different))
					})
			}),
			Named("i", "j"))
		periodFacts := a.Conjuncts(
			period,
			"i < j",
			"xⁱ = xʲ")
		gap := a.TermAs[Nat]("j - i")
		shift := a.Have(
			"i + (j − i) = j",
			"i + (j - i) = j",
			ByArith(periodFacts[0]))
		split := a.Have(
			"xʲ = xⁱ x^(j − i)",
			"monoid_pow(complex_mul, &1, x, i) * monoid_pow(complex_mul, &1, x, j - i) = "+
				"monoid_pow(complex_mul, &1, x, j)",
			By(shift, comm_monoid.PowAdd.Read(complex_field.MulMonoid).At(x, i, gap)))
		nonzeroPower := a.Have(
			"xⁱ ≠ 0, since x ≠ 0",
			"monoid_pow(complex_mul, &1, x, i) ≠ &0",
			By(
				Normalized,
				host,
				inField,
				nonzero,
				At(field.PowEqZeroOn.Read(fieldK), x, i),
				number_field_places.HostOperations.At(K)))
		xi := a.TermAs[Complex]("monoid_pow(complex_mul, &1, x, i)")
		periodic := a.Have(
			"cancelling xⁱ from xⁱ x^(j − i) = xⁱ leaves x^(j − i) = 1",
			"monoid_pow(complex_mul, &1, x, j - i) = &1",
			By(
				nonzeroPower,
				split,
				periodFacts[1],
				At(
					integral_domain.MulCancelLeft.Read(complex_field.ComplexIntegralDomain),
					xi,
					a.TermAs[Complex]("monoid_pow(complex_mul, &1, x, j - i)"),
					a.TermAs[Complex]("complex_of_real(&1)")),
				comm_monoid.RightIdentity.Read(complex_field.MulMonoid).At(xi),
				set_basic.InUniv))
		a.Show(
			"j − i is positive, so x is a root of unity in K",
			BySets(
				a.Have(
					"j − i is positive",
					"0 < j - i",
					ByArith(periodFacts[0])),
				periodic,
				inField,
				NfRootsDef))
	}),
})}

// UnitLog — the logarithmic embedding of the units: the roots of unity
// are the units of absolute value 1 at every place, and they are finitely
// many; the weighted logarithms of a unit sum to 0; and a bounded
// logarithmic box holds finitely many units. The roots of unity lie in the
// box of radius 0, since log 1 = 0.
var UnitLog = unitLogThm{family.Add(registry.ProofEntry{
	Name: "UnitLog",
	Key:  "prop_1131047d21df38ec",
	Reading: "The roots of unity are finitely many and are exactly the units of absolute value " +
		"1 at every place; the weighted logarithms of a unit sum to 0, so they lie in the weighted " +
		"zero-sum hyperplane; and a bounded logarithmic box holds finitely many units, which is " +
		"the discreteness of the logarithms. That the logarithms form a subgroup is not stated here.",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(complex).",
		Hypotheses: []string{
			"nf_host(K)",
		},
		Conclusion: "finite(nf_roots(K)) ∧ " +
			"nf_roots(K) = " +
			"{x:complex | x ∈ nf_units(K) ∧ (∀u:(complex → complex). u ∈ nf_arch(K) ⇒ |u(x)| = &1)} ∧ " +
			"(∀x:complex. x ∈ nf_units(K) ⇒ Σ_{u∈nf_arch(K)} real_of_num(nf_mult(u)) * log(|u(x)|) = &0) ∧ " +
			"(∀R:real. " +
			"    finite({x:complex | " +
			"            x ∈ nf_units(K) ∧ (∀u:(complex → complex). u ∈ nf_arch(K) ⇒ |log(|u(x)|)| ≤ R)}))",
	}, func(a *Argument, K *Expr[FieldOps[Complex]], host Fact) {
		roots := a.Have(
			"the roots of unity are the units of absolute value 1 at every place",
			"nf_roots(K) = "+
				"{x:complex | x ∈ nf_units(K) ∧ (∀u:(complex → complex). u ∈ nf_arch(K) ⇒ |u(x)| = &1)}",
			BySets(host, RootsAreUnits, UnitsOnCircleAreRoots))
		logZero := a.Have(
			"a root of unity is a unit with logarithm 0 at every place",
			Statement{
				Binders: "∀x:complex.",
				Hypotheses: []string{
					"x ∈ nf_roots(K)",
				},
				Conclusion: "x ∈ nf_units(K) ∧ (∀u:(complex → complex). u ∈ nf_arch(K) ⇒ |log(|u(x)|)| ≤ &0)",
			},
			ByArith(host, RootsAreUnits, real_exp_log.LogOne))
		flat := a.Have(
			"so the roots of unity lie in the logarithmic box of radius 0",
			"nf_roots(K) ⊆ "+
				"{x:complex | x ∈ nf_units(K) ∧ (∀u:(complex → complex). u ∈ nf_arch(K) ⇒ |log(|u(x)|)| ≤ &0)}",
			BySets(logZero))
		finiteRoots := a.Have(
			"which is finite",
			"finite(nf_roots(K))",
			By(host, flat, UnitLogBox.At(K, a.TermAs[Real]("&0")), finite_set.FiniteSubset))
		a.Show(
			"the four assertions",
			By(finiteRoots, roots, host, UnitLogSum, UnitLogBox))
	}),
})}
