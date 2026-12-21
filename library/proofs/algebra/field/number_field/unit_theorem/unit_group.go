// unit_group.go — the units of 𝒪_K form a group under the product of ℂ: a
// unit is an algebraic integer with an inverse among the algebraic integers,
// a product of units is a unit, and the inverse of a unit in the field is a
// unit.

package unit_theorem

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/integral_closure"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_places/number_field_places"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_ideal"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_abs"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_field"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_embed"
	"github.com/euc-ai/xugo/library/proofs/iterate/monoidal"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/manifold/topological_index"
	"github.com/euc-ai/xugo/library/proofs/real/real_exp_log"
	"github.com/euc-ai/xugo/library/proofs/real/real_int"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/registry"
)

// UnitProduct — a product of two units of 𝒪_K is a unit: the units of the
// commutative ring 𝒪_K are closed under its product, which is that of ℂ.
var UnitProduct = unitProductThm{family.Add(registry.ProofEntry{
	Name: "UnitProduct",
	Key:  "prop_5cbfacc6373431d9",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(complex). ∀x y:complex.",
		Hypotheses: []string{
			"nf_host(K)",
			"x ∈ nf_units(K)",
			"y ∈ nf_units(K)",
		},
		Conclusion: "x * y ∈ nf_units(K)",
		Abbrev: Abbrev{
			{Name: "O", Text: "ring_of_integers(field_ring(K))"},
			{Name: "R", Text: "restrict_ring(field_ring(K), «O»)"},
		},
	}, func(a *Argument, K *Expr[FieldOps[Complex]], x, y *Expr[Complex], host, xUnit, yUnit Fact) {
		numberField := a.Have(
			"the host field is a number field",
			"number_field(K)",
			By(host, number_field_places.NfHostDef))
		fieldK := a.Have(
			"a number field is a field",
			"field_on(K)",
			By(numberField, number_field.NumberFieldDef))
		subring := a.Have(
			"the algebraic integers form a subring of the field",
			"subring(field_ring(K), «O»)",
			By(numberField, integral_closure.IntegralClosureSubring.Read(fieldK)))
		integerRing := a.Have(
			"so the integer ring is commutative",
			"comm_ring_on(«R»)",
			By(
				subring,
				comm_ring.SubringRingOn.Read(field.RingOn.Read(fieldK)).At(a.TermAs[Set[Complex]]("«O»"))))
		units := a.Have(
			"x and y are units of the integer ring",
			"ring_unit(«R», x) ∧ ring_unit(«R», y)",
			BySets(xUnit, yUnit, NfUnitsDef, number_field_places.NfIntegersDef))
		product := a.Have(
			"so is their product, which is the product of ℂ",
			"ring_unit(«R», x * y)",
			By(
				host,
				units,
				module_record.RestrictRingDef,
				field.FieldRingDef,
				number_field_places.HostOperations,
				ring_ideal.RingUnitMul.Read(integerRing).At(x, y)))
		a.Show(
			"a unit of the integer ring is a unit of 𝒪_K",
			BySets(product, NfUnitsDef, number_field_places.NfIntegersDef))
	}),
})}

// UnitInverse — a unit of 𝒪_K is an algebraic integer with an inverse
// among the algebraic integers: a unit of the integer ring, whose
// operations are those of ℂ.
var UnitInverse = unitInverseThm{family.Add(registry.ProofEntry{
	Name: "UnitInverse",
	Key:  "prop_f41c8e1bd9c02fc2",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(complex). ∀x:complex.",
		Hypotheses: []string{
			"nf_host(K)",
			"x ∈ nf_units(K)",
		},
		Conclusion: "x ∈ «O» ∧ (∃y:complex. y ∈ «O» ∧ x * y = &1)",
		Abbrev: Abbrev{
			{Name: "O", Text: "ring_of_integers(field_ring(K))"},
		},
	}, func(a *Argument, K *Expr[FieldOps[Complex]], x *Expr[Complex], host, unit Fact) {
		ringUnit := a.Have(
			"x is a unit of the integer ring",
			"ring_unit(restrict_ring(field_ring(K), «O»), x)",
			BySets(unit, NfUnitsDef, number_field_places.NfIntegersDef))
		a.Show(
			"the integer ring computes with ℂ's operations",
			By(
				host,
				ringUnit,
				ring_ideal.RingUnitDef,
				module_record.RestrictRingDef,
				number_field_places.HostOperations,
				field.FieldRingDef))
	}),
})}

// UnitInverseIn — a unit of 𝒪_K is a nonzero element of the field whose
// inverse in the field is again a unit: an element of a subring is a unit
// there exactly when its inverse lies in the subring, and the inverse of
// the inverse is the element itself.
var UnitInverseIn = unitInverseInThm{family.Add(registry.ProofEntry{
	Name: "UnitInverseIn",
	Key:  "prop_2da2b58071d4a515",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(complex). ∀x:complex.",
		Hypotheses: []string{
			"nf_host(K)",
			"x ∈ nf_units(K)",
		},
		Conclusion: "x ∈ K.carrier ∧ x ≠ &0 ∧ K.inv(x) ∈ nf_units(K) ∧ x * K.inv(x) = &1",
		Abbrev: Abbrev{
			{Name: "O", Text: "ring_of_integers(field_ring(K))"},
			{Name: "R", Text: "restrict_ring(field_ring(K), «O»)"},
		},
	}, func(a *Argument, K *Expr[FieldOps[Complex]], x *Expr[Complex], host, unit Fact) {
		numberField := a.Have(
			"the host field is a number field",
			"number_field(K)",
			By(host, number_field_places.NfHostDef))
		fieldK := a.Have(
			"a number field is a field",
			"field_on(K)",
			By(numberField, number_field.NumberFieldDef))
		integers := a.TermAs[Set[Complex]]("«O»")
		inside := a.Have(
			"the algebraic integers lie in the field",
			"«O» ⊆ K.carrier",
			By(
				numberField,
				integral_closure.IntegralClosureSubring.Read(fieldK),
				comm_ring.SubringRingOn.Read(field.RingOn.Read(fieldK)).At(integers),
				field.FieldRingDef))
		parts := a.Conjuncts(
			GroupPremises(host, unit, UnitInverse.At(K, x)),
			"x is an integer",
			"x has an inverse in 𝒪")
		_, inverse := a.UnpackAs[Complex](parts[1], "y")
		nonzero := a.Have(
			"so x is not zero",
			"x ≠ &0",
			ByArith(inverse))
		inField := a.Have(
			"x lies in the field",
			"x ∈ K.carrier",
			BySets(parts[0], inside))
		ringUnit := a.Have(
			"x is a unit of the integer ring",
			"ring_unit(«R», x)",
			BySets(unit, NfUnitsDef, number_field_places.NfIntegersDef))
		inverseIn := a.Have(
			"a unit of a subring has its inverse in the subring",
			"K.inv(x) ∈ «O»",
			By(
				host,
				inside,
				nonzero,
				ringUnit,
				number_field_places.HostOperations,
				field.SubringUnitIffInverse.Read(fieldK).At(integers, x)))
		inverseUnit := a.Have(
			"the inverse is a nonzero integer whose inverse x is an integer",
			"ring_unit(«R», K.inv(x))",
			By(
				host,
				inside,
				nonzero,
				inField,
				inverseIn,
				parts[0],
				number_field_places.HostOperations,
				At(field.InvEqZeroOn.Read(fieldK), x),
				At(field.InvInvOn.Read(fieldK), x),
				field.SubringUnitIffInverse.Read(fieldK).At(integers, a.TermAs[Complex]("K.inv(x)"))))
		inverseInUnits := a.Have(
			"so the inverse is a unit of 𝒪_K",
			"K.inv(x) ∈ nf_units(K)",
			BySets(inverseUnit, NfUnitsDef, number_field_places.NfIntegersDef))
		a.Show(
			"a nonzero element of the field times its inverse is one",
			By(
				host,
				nonzero,
				inField,
				inverseInUnits,
				number_field_places.HostOperations,
				At(field.MulRightInverseOn.Read(fieldK), x)))
	}),
})}

// UnitPowerIn — a power xⁿ of a unit of 𝒪_K is a unit: the units of the
// commutative ring 𝒪_K are closed under its powers, which are those of ℂ.
var UnitPowerIn = unitPowerInThm{family.Add(registry.ProofEntry{
	Name: "UnitPowerIn",
	Key:  "prop_fec726a3662a20ec",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(complex). ∀x:complex. ∀n:num.",
		Hypotheses: []string{
			"nf_host(K)",
			"x ∈ nf_units(K)",
		},
		Conclusion: "monoid_pow(complex_mul, &1, x, n) ∈ nf_units(K)",
		Abbrev: Abbrev{
			{Name: "O", Text: "ring_of_integers(field_ring(K))"},
			{Name: "R", Text: "restrict_ring(field_ring(K), «O»)"},
		},
	}, func(a *Argument, K *Expr[FieldOps[Complex]], x *Expr[Complex], n *Expr[Nat], host, unit Fact) {
		numberField := a.Have(
			"the host field is a number field",
			"number_field(K)",
			By(host, number_field_places.NfHostDef))
		fieldK := a.Have(
			"a number field is a field",
			"field_on(K)",
			By(numberField, number_field.NumberFieldDef))
		subring := a.Have(
			"the algebraic integers form a subring of the field",
			"subring(field_ring(K), «O»)",
			By(numberField, integral_closure.IntegralClosureSubring.Read(fieldK)))
		integerRing := a.Have(
			"so the integer ring is commutative",
			"comm_ring_on(«R»)",
			By(
				subring,
				comm_ring.SubringRingOn.Read(field.RingOn.Read(fieldK)).At(a.TermAs[Set[Complex]]("«O»"))))
		ringUnit := a.Have(
			"x is a unit of the integer ring",
			"ring_unit(«R», x)",
			BySets(unit, NfUnitsDef, number_field_places.NfIntegersDef))
		powerUnit := a.Have(
			"so is its power, the power of ℂ",
			"ring_unit(«R», monoid_pow(complex_mul, &1, x, n))",
			By(
				host,
				ringUnit,
				module_record.RestrictRingDef,
				field.FieldRingDef,
				number_field_places.HostOperations,
				ring_ideal.RingUnitPow.Read(integerRing).At(x, n)))
		a.Show(
			"a unit of the integer ring is a unit of 𝒪_K",
			BySets(powerUnit, NfUnitsDef, number_field_places.NfIntegersDef))
	}),
})}

// UnitPower — a power xⁿ of a unit is a unit, and at an embedding
// log|u(xⁿ)| = n·log|u(x)|: the units of 𝒪_K are closed under powers
// (UnitPowerIn), an embedding maps xⁿ to u(x)ⁿ, and the logarithm takes the
// power out.
var UnitPower = unitPowerThm{family.Add(registry.ProofEntry{
	Name: "UnitPower",
	Key:  "prop_a2e5e47afbb224c6",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(complex). ∀u:(complex → complex). ∀x:complex. ∀n:num.",
		Hypotheses: []string{
			"nf_host(K)",
			"u ∈ nf_embeddings(K)",
			"x ∈ nf_units(K)",
		},
		Conclusion: "«xⁿ» ∈ nf_units(K) ∧ log(|u(«xⁿ»)|) = &n * log(|u(x)|)",
		Abbrev: Abbrev{
			{Name: "xⁿ", Text: "monoid_pow(complex_mul, &1, x, n)"},
		},
	}, func(
		a *Argument,
		K *Expr[FieldOps[Complex]],
		u *Arrow[Complex, Complex],
		x *Expr[Complex],
		n *Expr[Nat],
		host, embedding, unit Fact,
	) {
		inUnits := a.Have(
			"a power of a unit is a unit",
			"«xⁿ» ∈ nf_units(K)",
			By(host, unit, UnitPowerIn.At(K, x, n)))
		inverse := a.Conjuncts(
			GroupPremises(host, unit, At(UnitInverseIn, K, x)),
			"x lies in K",
			"x is not zero",
			"its inverse is a unit",
			"x x⁻¹ = 1")
		image := a.Have(
			"u(xⁿ) = u(x)ⁿ",
			"u(«xⁿ») = monoid_pow(complex_mul, &1, u(x), n)",
			By(host, embedding, inverse[0], number_field_places.EmbeddingMultiplicativeLaws.At(K, u)))
		a.Show(
			"|u(x)ⁿ| = |u(x)|ⁿ with |u(x)| > 0, and log takes the power out",
			By(
				inUnits,
				image,
				complex_abs.AbsPow.At(u.Apply(x), n),
				GroupPremises(
					host, embedding, inverse[0], inverse[1], number_field_places.EmbeddingAbsPositive.At(K, u, x)),
				real_exp_log.LogPow.At(a.TermAs[Real]("|u(x)|"), n)))
	}),
})}

// UnitLogInverse — at an embedding the inverse of a unit has the opposite
// logarithm: log|u(x)| + log|u(x⁻¹)| = log|u(x x⁻¹)| = log|u(1)| = 0.
var UnitLogInverse = unitLogInverseThm{family.Add(registry.ProofEntry{
	Name: "UnitLogInverse",
	Key:  "prop_614f5f40a3c29cbd",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(complex). ∀u:(complex → complex). ∀x:complex.",
		Hypotheses: []string{
			"nf_host(K)",
			"u ∈ nf_embeddings(K)",
			"x ∈ nf_units(K)",
		},
		Conclusion: "log(|u(K.inv(x))|) = -log(|u(x)|)",
	}, func(
		a *Argument,
		K *Expr[FieldOps[Complex]],
		u *Arrow[Complex, Complex],
		x *Expr[Complex],
		host, embedding, unit Fact,
	) {
		xParts := a.Conjuncts(
			GroupPremises(host, unit, At(UnitInverseIn, K, x)),
			"x lies in K",
			"x is not zero",
			"its inverse is a unit",
			"x x⁻¹ = 1")
		inverse := a.TermAs[Complex]("K.inv(x)")
		inverseParts := a.Conjuncts(
			GroupPremises(host, xParts[2], At(UnitInverseIn, K, inverse)),
			"x⁻¹ lies in K",
			"x⁻¹ is not zero",
			"its inverse is a unit",
			"x⁻¹ x⁻¹⁻¹ = 1")
		one := a.Have(
			"u(1) = 1",
			"u(&1) = &1",
			By(host, embedding, number_field_places.EmbeddingMultiplicativeLaws.At(K, u)))
		a.Show(
			"log|u(x)| + log|u(x⁻¹)| = log|u(x x⁻¹)| = log 1 = 0",
			ByArith(
				xParts[3],
				one,
				real_exp_log.LogOne,
				GroupPremises(
					host,
					embedding,
					xParts[0],
					xParts[1],
					inverseParts[0],
					inverseParts[1],
					At(number_field_places.EmbeddingLogMul, K, u, x, inverse))))
	}),
})}

// UnitZpow — a signed power xᵏ of a unit in the multiplicative group of the
// field is a unit, and at an embedding log|u(xᵏ)| = k·log|u(x)|: for k ≥ 0
// it is the power x^k, and for k < 0 the inverse of the power x^(−k).
var UnitZpow = unitZpowThm{family.Add(registry.ProofEntry{
	Name: "UnitZpow",
	Key:  "prop_b7f7dd68ab1c0287",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(complex). ∀u:(complex → complex). ∀x:complex. ∀k:int.",
		Hypotheses: []string{
			"nf_host(K)",
			"u ∈ nf_embeddings(K)",
			"x ∈ nf_units(K)",
		},
		Conclusion: "«xᵏ» ∈ nf_units(K) ∧ log(|u(«xᵏ»)|) = real_of_int(k) * log(|u(x)|)",
		Abbrev: Abbrev{
			{Name: "xᵏ", Text: "group_zpow(field_units(K), x, k)"},
		},
	}, func(
		a *Argument,
		K *Expr[FieldOps[Complex]],
		u *Arrow[Complex, Complex],
		x *Expr[Complex],
		k *Expr[Int],
		host, embedding, unit Fact,
	) {
		value := a.Have(
			"xᵏ is x^k for k ≥ 0 and the inverse of x^(−k) otherwise",
			"«xᵏ» = "+
				"COND(&0 ≤ k, "+
				"    monoid_pow(complex_mul, &1, x, num_of_int(k)), "+
				"    K.inv(monoid_pow(complex_mul, &1, x, num_of_int(-k))))",
			By(
				host,
				topological_index.GroupZpowDef,
				field.FieldUnitsDef,
				group.GroupMulDef,
				group.GroupOneDef,
				group.GroupInvDef,
				number_field_places.HostOperations))
		a.Cases(a.Term("&0 ≤ k"))
		a.When(
			"for k ≥ 0 it is the power x^k",
			func(b *Argument, nonnegative Fact) {
				m := b.TermAs[Nat]("num_of_int(k)")
				b.Show(
					"x^k is a unit with log|u(x^k)| = k·log|u(x)|",
					ByArith(
						value,
						nonnegative,
						GroupPremises(host, embedding, unit, At(UnitPower, K, u, x, m)),
						GroupPremises(nonnegative, int_embed.NumOfIntSection.At(k)),
						real_int.OfNumBridge.At(m)))
			})
		a.Otherwise(
			"for k < 0 it is the inverse of the power x^(−k)",
			func(b *Argument, negative Fact) {
				m := b.TermAs[Nat]("num_of_int(-k)")
				power := b.Conjuncts(
					GroupPremises(host, embedding, unit, At(UnitPower, K, u, x, m)),
					"x^(−k) is a unit",
					"log|u(x^(−k))| = −k·log|u(x)|")
				inverse := b.Conjuncts(
					GroupPremises(
						host,
						power[0],
						At(UnitInverseIn, K, b.TermAs[Complex]("monoid_pow(complex_mul, &1, x, num_of_int(-k))"))),
					"x^(−k) lies in K",
					"x^(−k) is not zero",
					"its inverse is a unit",
					"x^(−k) times its inverse is 1")
				opposite := b.Have(
					"−k is a natural number",
					"&0 ≤ -k",
					ByArith(negative))
				cast := b.Have(
					"as a real number, −k is the natural number num_of_int(−k)",
					"real_of_int(-k) = &num_of_int(-k)",
					By(
						Normalized,
						GroupPremises(opposite, int_embed.NumOfIntSection.At(b.TermAs[Int]("-k"))),
						real_int.OfNumBridge.At(m)))
				b.Show(
					"the inverse of x^(−k) is a unit with the opposite logarithm, k·log|u(x)|",
					ByArith(
						value,
						negative,
						inverse[2],
						power[1],
						GroupPremises(
							host,
							embedding,
							power[0],
							At(UnitLogInverse, K, u, b.TermAs[Complex]("monoid_pow(complex_mul, &1, x, num_of_int(-k))"))),
						cast,
						Scaled(b.TermAs[Real]("log(|u(x)|)"), real_int.NegBridge.At(k))))
			})
	}),
})}

// UnitOneIn — 1 is a unit of 𝒪_K: the one of the commutative ring 𝒪_K, the
// one of ℂ, is a unit there.
var UnitOneIn = unitOneInThm{family.Add(registry.ProofEntry{
	Name: "UnitOneIn",
	Key:  "prop_2cde09f41f392437",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(complex).",
		Hypotheses: []string{
			"nf_host(K)",
		},
		Conclusion: "complex_of_real(&1) ∈ nf_units(K)",
		Abbrev: Abbrev{
			{Name: "O", Text: "ring_of_integers(field_ring(K))"},
			{Name: "R", Text: "restrict_ring(field_ring(K), «O»)"},
		},
	}, func(a *Argument, K *Expr[FieldOps[Complex]], host Fact) {
		numberField := a.Have(
			"the host field is a number field",
			"number_field(K)",
			By(host, number_field_places.NfHostDef))
		fieldK := a.Have(
			"a number field is a field",
			"field_on(K)",
			By(numberField, number_field.NumberFieldDef))
		subring := a.Have(
			"the algebraic integers form a subring of the field",
			"subring(field_ring(K), «O»)",
			By(numberField, integral_closure.IntegralClosureSubring.Read(fieldK)))
		integerRing := a.Have(
			"so the integer ring is commutative",
			"comm_ring_on(«R»)",
			By(
				subring,
				comm_ring.SubringRingOn.Read(field.RingOn.Read(fieldK)).At(a.TermAs[Set[Complex]]("«O»"))))
		ringUnit := a.Have(
			"the one of the integer ring, the one of ℂ, is a unit there",
			"ring_unit(«R», &1)",
			By(
				host,
				module_record.RestrictRingDef,
				field.FieldRingDef,
				number_field_places.HostOperations,
				ring_ideal.OneUnit.Read(integerRing)))
		a.Show(
			"a unit of the integer ring is a unit of 𝒪_K",
			BySets(ringUnit, NfUnitsDef, number_field_places.NfIntegersDef))
	}),
})}

// UnitOne — 1 is a unit of 𝒪_K (UnitOneIn), and at an embedding
// log|u(1)| = 0: an embedding keeps the one.
var UnitOne = unitOneThm{family.Add(registry.ProofEntry{
	Name: "UnitOne",
	Key:  "prop_97c459cd131b733f",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(complex). ∀u:(complex → complex).",
		Hypotheses: []string{
			"nf_host(K)",
			"u ∈ nf_embeddings(K)",
		},
		Conclusion: "complex_of_real(&1) ∈ nf_units(K) ∧ log(|u(&1)|) = &0",
	}, func(a *Argument, K *Expr[FieldOps[Complex]], u *Arrow[Complex, Complex], host, embedding Fact) {
		one := a.Have(
			"u(1) = 1",
			"u(&1) = &1",
			By(host, embedding, number_field_places.EmbeddingMultiplicativeLaws.At(K, u)))
		a.Show(
			"1 is a unit, and log|u(1)| = log 1 = 0",
			ByArith(UnitOneIn.At(K), host, one, real_exp_log.LogOne))
	}),
})}

// UnitPowerProduct — a finite product Π_j f(j)^k(j) of signed powers of
// units is a unit, and at an embedding its logarithm is Σ_j k(j)·log|u(f(j))|.
// By induction on the finite index set: the empty product is 1, and
// adjoining a fresh index multiplies in one more signed power of a unit.
var UnitPowerProduct = unitPowerProductThm{family.Add(registry.ProofEntry{
	Name: "UnitPowerProduct",
	Key:  "prop_317bc96692519f6b",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(complex). " +
			"∀u:(complex → complex). " +
			"∀J:set(A). " +
			"∀f:(A → complex). " +
			"∀k:(A → int).",
		Hypotheses: []string{
			"nf_host(K)",
			"u ∈ nf_embeddings(K)",
			"finite(J)",
			"∀j:A. j ∈ J ⇒ f(j) ∈ nf_units(K)",
		},
		Conclusion: "«P» ∈ nf_units(K) ∧ log(|u(«P»)|) = Σ_{j∈J} real_of_int(k(j)) * log(|u(f(j))|)",
		Abbrev: Abbrev{
			{Name: "P", Text: "Π_{j∈J} group_zpow(field_units(K), f(j), k(j))"},
		},
	}, func(
		a *Argument,
		K *Expr[FieldOps[Complex]],
		u *Arrow[Complex, Complex],
		J *Expr[Set[A]],
		host, embedding, finiteJ Fact,
	) {
		a.Show(
			"by induction on the finite index set, adjoining one fresh index at a time",
			ByInduction(
				finite_set.FiniteInductFresh,
				finiteJ,
				Case(
					"the empty product is the unit 1, with logarithm the empty sum 0",
					Unfold(complex_field.ComplexProductDef),
					Simp(Fwd(real_sum.Clauses)),
					By(
						GroupPremises(host, embedding, At(UnitOne, K, u)),
						monoidal.Clauses,
						comm_monoid.Monoidal,
						comm_monoid.Neutral,
						complex_field.MulMonoid)),
				Case(
					"adjoining a fresh index i to a finite set s",
					Derive(func(b *Argument) {
						b.FixAs[A]("i")
						b.FixAs[Set[A]]("s")
						step := b.Conjuncts(
							b.Assume(),
							"the claim holds over s",
							"i is not in s",
							"s is finite")
						f := b.FixAs[Fun[A, Complex]]("f")
						k := b.FixAs[Fun[A, Int]]("k")
						units := b.Assume()
						onS := b.Have(
							"the factors over s are units",
							"∀j:A. j ∈ s ⇒ f(j) ∈ nf_units(K)",
							BySets(units))
						atI := b.Have(
							"and so is f(i)",
							"f(i) ∈ nf_units(K)",
							BySets(units))
						overS := b.Conjuncts(
							GroupPremises(onS, step[0].At(f, k)),
							"the product over s is a unit",
							"its logarithm is the sum over s")
						rest := b.TermAs[Complex]("Π_{j∈s} group_zpow(field_units(K), f(j), k(j))")
						power := b.Conjuncts(
							GroupPremises(
								host, embedding, atI, At(UnitZpow, K, u, b.TermAs[Complex]("f(i)"), b.TermAs[Int]("k(i)"))),
							"f(i)^k(i) is a unit",
							"its logarithm is k(i)·log|u(f(i))|")
						first := b.TermAs[Complex]("group_zpow(field_units(K), f(i), k(i))")
						firstParts := b.Conjuncts(
							GroupPremises(host, power[0], At(UnitInverseIn, K, first)),
							"f(i)^k(i) lies in K",
							"f(i)^k(i) is not zero",
							"its inverse is a unit",
							"times its inverse it is 1")
						restParts := b.Conjuncts(
							GroupPremises(host, overS[0], At(UnitInverseIn, K, rest)),
							"the rest lies in K",
							"the rest is not zero",
							"its inverse is a unit",
							"times its inverse it is 1")
						peel := b.Have(
							"adjoining i multiplies the product by f(i)^k(i) and adds its term to the sum",
							"Π_{j∈insert(i, s)} group_zpow(field_units(K), f(j), k(j)) = "+
								"group_zpow(field_units(K), f(i), k(i)) * Π_{j∈s} group_zpow(field_units(K), f(j), k(j)) ∧ "+
								"Σ_{j∈insert(i, s)} real_of_int(k(j)) * log(|u(f(j))|) = "+
								"real_of_int(k(i)) * log(|u(f(i))|) + Σ_{j∈s} real_of_int(k(j)) * log(|u(f(j))|)",
							Unfold(complex_field.ComplexProductDef),
							By(
								monoidal.Clauses,
								comm_monoid.Monoidal,
								comm_monoid.Neutral,
								complex_field.MulMonoid,
								real_sum.Clauses,
								step[1],
								step[2]))
						b.Show(
							"a product of units is a unit, and the logarithm adds over it",
							ByArith(
								peel,
								overS[1],
								power[1],
								GroupPremises(host, power[0], overS[0], At(UnitProduct, K, first, rest)),
								GroupPremises(
									host,
									embedding,
									firstParts[0],
									firstParts[1],
									restParts[0],
									restParts[1],
									At(number_field_places.EmbeddingLogMul, K, u, first, rest))))
					}))))
	}),
})}
