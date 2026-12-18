package tensor_rational_modular

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/characteristic_zero"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_abs"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_field"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/real/real_int"
	"github.com/euc-ai/xugo/library/proofs/real/real_pow"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// ComplexIntegerMap: ℂ maps each integer k to the real number k.
var ComplexIntegerMap = complexIntegerMapThm{family.Add(registry.ProofEntry{
	Name: "ComplexIntegerMap",
	Key:  "prop_1bdac54ca3b06551",
	Build: family.Theorem("∀z:int. integer_map(complex_ring, z) = &real_of_int(z)",
		func(a *Argument) {
			embedding := a.TermAs[Fun[Int, Complex]]("λk:int. complex_of_real(real_of_int(k))")
			unique := a.Have(
				"the integer map of ℂ is the one additive map into ℂ sending 1 to 1",
				Statement{
					Binders: "∀f:(int → complex).",
					Hypotheses: []string{
						"image(f, 𝕌) ⊆ complex_ring.carrier",
						"f(1) = complex_ring.one",
						"∀a b:int. f(a + b) = f(a) + f(b)",
					},
					Conclusion: "f = integer_map(complex_ring)",
				},
				By(
					characteristic_zero.IntegerMapHom.At(a.TermAs[module_record.RingOps[Complex]]("complex_ring")),
					complex_field.CommRingOn),
			)
			inCarrier := a.Have(
				"every complex number lies in the carrier of ℂ",
				"image(λk:int. complex_of_real(real_of_int(k)), 𝕌) ⊆ complex_ring.carrier",
				BySets(),
			)
			one := a.Have(
				"the real embedding sends 1 to 1",
				"(λk:int. complex_of_real(real_of_int(k)))(int_of_num(1)) = complex_ring.one",
				By(Normalized, complex_field.ComplexRingDef, real_int.OfNumBridge.At(a.TermAs[Nat]("1"))),
			)
			additive := a.Have(
				"and is additive",
				"∀a b:int. "+
					"    (λk:int. complex_of_real(real_of_int(k)))(a + b) = "+
					"    (λk:int. complex_of_real(real_of_int(k)))(a) + (λk:int. complex_of_real(real_of_int(k)))(b)",
				By(Normalized, real_int.AddBridge, complex_field.OfRealAdd),
			)
			same := a.Have(
				"so it is the integer map",
				"(λk:int. &real_of_int(k)) = integer_map(complex_ring)",
				By(unique.At(embedding), additive, one, inCarrier),
			)
			a.Show(
				"read at each integer",
				By(same))
		}),
})}

// ComplexNaturalPower: in ℂ the n-th power of a natural number a is the natural number a^n.
var ComplexNaturalPower = complexNaturalPowerThm{family.Add(registry.ProofEntry{
	Name: "ComplexNaturalPower",
	Key:  "prop_5cf0087f00352ab3",
	Build: family.Theorem("∀a n:num. monoid_pow(complex_mul, &1, &a, n) = &(a ^ n)",
		func(arg *Argument, a, n *Expr[Nat]) {
			arg.Show(
				"powers of reals in ℂ are the real powers, and powers of naturals in ℝ the natural powers",
				By(complex_field.OfRealPow.At(arg.TermAs[Real]("&a"), n), real_pow.OfNumPow.At(a, n)),
			)
		}),
})}

// ComplexIntegerImage: the integers of ℂ are the complex numbers k for an integer k.
var ComplexIntegerImage = complexIntegerImageThm{family.Add(registry.ProofEntry{
	Name: "ComplexIntegerImage",
	Key:  "prop_90cab786df5531de",
	Build: family.Theorem("∀z:complex. z ∈ integer_image(complex_ring) ⇔ ∃k:int. z = &real_of_int(k)",
		func(a *Argument, z *Expr[Complex]) {
			a.Iff()
			a.Forward(
				"an integer of ℂ is the image of an integer k",
				func(b *Argument, integer Fact) {
					k, image := b.UnpackAs[Int](
						b.Simplified(integer, Fwd(characteristic_zero.IntegerImageDef), Fwd(set_basic.InImage)), "k")
					b.Take(k)
					b.Show(
						"ℂ maps k to the real number k",
						By(Normalized, image, ComplexIntegerMap.At(k)))
				})
			a.Backward(
				"the complex number k is the image of k",
				func(b *Argument, real Fact) {
					k, value := b.UnpackAs[Int](real, "k")
					b.Do(Simp(Fwd(characteristic_zero.IntegerImageDef), Fwd(set_basic.InImage)))
					b.Take(k)
					b.Show(
						"ℂ maps k to the real number k",
						By(value, ComplexIntegerMap.At(k), set_basic.InUniv))
				})
		}),
})}

// IntegerImageFolds: finite sums and finite products of integers of ℂ are integers of ℂ — the integer image
// is a subring, closed under both folds.
var IntegerImageFolds = integerImageFoldsThm{family.Add(registry.ProofEntry{
	Name: "IntegerImageFolds",
	Key:  "prop_6def38efb665c5a6",
	Build: family.Theorem(Statement{
		Binders: "∀S:set(B). ∀f:(B → complex).",
		Hypotheses: []string{
			"finite(S)",
			"∀i:B. i ∈ S ⇒ f(i) ∈ integer_image(complex_ring)",
		},
		Conclusion: "module_sum(complex_add, &0, S, f) ∈ integer_image(complex_ring) ∧ " +
			"module_sum(complex_mul, &1, S, f) ∈ integer_image(complex_ring)",
	},
		func(a *Argument, S *Expr[Set[B]], f *Arrow[B, Complex], finiteS, integral Fact) {
			integerRing := a.Have(
				"the integer subring of the complex ring is commutative",
				"comm_ring_on(restrict_ring(complex_ring, integer_image(complex_ring)))",
				By(
					At(characteristic_zero.IntegerImageCommRing.Inst[Complex](), a.Term("complex_ring")),
					complex_field.CommRingOn),
			)
			additive := a.Have(
				"the integer image is closed under addition with unit zero",
				"comm_monoid_on(integer_image(complex_ring), complex_add, &0)",
				By(
					integerRing,
					At(
						comm_ring.AddMonoidOn.Inst[Complex](),
						a.Term("restrict_ring(complex_ring, integer_image(complex_ring))")),
					At(
						module_record.RestrictRingDef.Inst[Complex](),
						a.Term("complex_ring"),
						a.TermAs[Set[Complex]]("integer_image(complex_ring)"))),
			)
			multiplicative := a.Have(
				"the integer image is closed under multiplication with unit one",
				"comm_monoid_on(integer_image(complex_ring), complex_mul, &1)",
				By(
					integerRing,
					At(
						comm_ring.MulMonoidOn.Inst[Complex](),
						a.Term("restrict_ring(complex_ring, integer_image(complex_ring))")),
					At(
						module_record.RestrictRingDef.Inst[Complex](),
						a.Term("complex_ring"),
						a.TermAs[Set[Complex]]("integer_image(complex_ring)"))),
			)
			a.Show(
				"preserve integrality under both finite folds",
				SplitConj(
					Case(
						"the finite sum is in the integer image",
						By(finiteS, integral, At(finite_sum.ModuleSumIn.Read(additive), S, f)),
					),
					Case(
						"the finite product is in the integer image",
						By(finiteS, integral, At(finite_sum.ModuleSumIn.Read(multiplicative), S, f)),
					),
				),
			)
		}),
})}

// IntegerProductBound: a product of two integers of ℂ bounded by u and v is an integer of ℂ bounded by u · v.
var IntegerProductBound = integerProductBoundThm{family.Add(registry.ProofEntry{
	Name: "IntegerProductBound",
	Key:  "prop_1fb02d941c4c115d",
	Build: family.Theorem(Statement{
		Binders: "∀x y:complex. ∀u v:real.",
		Hypotheses: []string{
			"x ∈ integer_image(complex_ring)",
			"y ∈ integer_image(complex_ring)",
			"|x| ≤ u",
			"|y| ≤ v",
		},
		Conclusion: "x * y ∈ integer_image(complex_ring) ∧ |x * y| ≤ u * v",
	},
		func(
			a *Argument,
			x, y *Expr[Complex],
			u, v *Expr[Real],
			xIntegral, yIntegral, xBound, yBound Fact,
		) {
			integerRing := a.Have(
				"integral scalars form a commutative subring of the ambient field",
				"comm_ring_on(restrict_ring(complex_ring, integer_image(complex_ring)))",
				By(
					At(characteristic_zero.IntegerImageCommRing.Inst[Complex](), a.Term("complex_ring")),
					complex_field.CommRingOn),
			)
			a.Show(
				"apply the scalar arithmetic to the embedded integers",
				SplitConj(
					Case(
						"multiplication preserves the integer image",
						By(
							xIntegral,
							yIntegral,
							At(comm_ring.MulIn.Read(integerRing), x, y),
							At(
								module_record.RestrictRingDef.Inst[Complex](),
								a.Term("complex_ring"),
								a.TermAs[Set[Complex]]("integer_image(complex_ring)"))),
					),
					Case(
						"multiplicativity of absolute value gives the product bound",
						ByArith(
							Normalized,
							xBound,
							yBound,
							At(complex_abs.AbsMul, x, y),
							At(complex_abs.AbsNonneg, x),
							At(complex_abs.AbsNonneg, y)),
					),
				),
			)
		}),
})}

// ProductAbsBound: a finite product of complex numbers each at most h in absolute value is at most h^card(S),
// by induction on the finite set of factors.
var ProductAbsBound = productAbsBoundThm{family.Add(registry.ProofEntry{
	Name: "ProductAbsBound",
	Key:  "prop_c2fb10d5ffdb62f7",
	Build: family.Theorem(Statement{
		Binders: "∀S:set(B). ∀F:(B → complex). ∀h:real.",
		Hypotheses: []string{
			"finite(S)",
			"&0 ≤ h",
			"∀s:B. s ∈ S ⇒ |F(s)| ≤ h",
		},
		Conclusion: "|module_sum(complex_mul, &1, S, F)| ≤ h ^ card(S)",
	},
		func(
			a *Argument,
			S *Expr[Set[B]],
			F *Arrow[B, Complex],
			h *Expr[Real],
			finiteS, hNonnegative, bounded Fact,
		) {
			a.Show(
				"evaluate the fold over the empty set",
				ByInduction(finite_set.FiniteInductFreshOn.Inst[B](), finiteS, bounded,
					Case(
						"the empty product has unit absolute value",
						Simp(
							Fwd(real_pow.PowExpZeroClause),
							Fwd(complex_abs.AbsOfReal),
							Fwd(finite_sum.ModuleSumEmpty),
							Fwd(cardinality.CardClauses)),
						ByArith(Normalized),
					),
					Case(
						"extend the bound after inserting the new factor",
						Derive(func(b *Argument) {
							x := b.FixAs[B]("x")
							t := b.FixAs[Set[B]]("t")
							given := b.Conjuncts(
								b.Assume(),
								"the product over t is at most h^card(t)",
								"x is new to t",
								"t is finite",
								"F(x) is at most h",
								"so is every factor over t")
							split := b.Have(
								"separate the contribution of the inserted index",
								"module_sum(complex_mul, &1, insert(x, t), F) = F(x) * module_sum(complex_mul, &1, t, F)",
								BySets(
									Normalized,
									given[2],
									given[1],
									At(
										finite_sum.ModuleSumInsert.Read(comm_ring.MulMonoidOn.Read(complex_field.CommRingOn)),
										t,
										x,
										F)),
							)
							count := b.Have(
								"the fresh index increases the number of factors by one",
								"card(insert(x, t)) = suc(card(t))",
								By(given[2], given[1], cardinality.CardClauses),
							)
							absolute := b.Have(
								"take absolute values using multiplicativity",
								"|module_sum(complex_mul, &1, insert(x, t), F)| = |F(x)| * |module_sum(complex_mul, &1, t, F)|",
								By(
									split,
									At(
										complex_abs.AbsMul,
										b.TermAs[Complex]("F(x)"),
										b.TermAs[Complex]("module_sum(complex_mul, &1, t, F)"))),
							)
							bound := b.Have(
								"multiply the entry and induction bounds",
								"|F(x)| * |module_sum(complex_mul, &1, t, F)| ≤ h * h ^ card(t)",
								ByArith(
									Normalized,
									given[3],
									given[0],
									hNonnegative,
									At(complex_abs.AbsNonneg, b.TermAs[Complex]("F(x)")),
									At(complex_abs.AbsNonneg, b.TermAs[Complex]("module_sum(complex_mul, &1, t, F)"))),
							)
							b.Show(
								"apply the scalar arithmetic to cardinality of the finite set",
								Simp(Fwd(count), Fwd(real_pow.PowExpSucClause)),
								ByArith(Normalized, absolute, bound),
							)

						}),
					),
				),
			)
		}),
})}

// IntegerFoldBounds: for integers of ℂ each at most h in absolute value, their finite sum is an integer of
// ℂ at most card(S) · h and their finite product one at most h^card(S).
var IntegerFoldBounds = integerFoldBoundsThm{family.Add(registry.ProofEntry{
	Name: "IntegerFoldBounds",
	Key:  "prop_571d9b60df5be9e1",
	Build: family.Theorem(Statement{
		Binders: "∀S:set(B). ∀f:(B → complex). ∀h:real.",
		Hypotheses: []string{
			"finite(S)",
			"&0 ≤ h",
			"∀x:B. x ∈ S ⇒ f(x) ∈ integer_image(complex_ring) ∧ |f(x)| ≤ h",
		},
		Conclusion: "module_sum(complex_add, &0, S, f) ∈ integer_image(complex_ring) ∧ " +
			"|module_sum(complex_add, &0, S, f)| ≤ &card(S) * h ∧ " +
			"module_sum(complex_mul, &1, S, f) ∈ integer_image(complex_ring) ∧ " +
			"|module_sum(complex_mul, &1, S, f)| ≤ h ^ card(S)",
	},
		func(
			a *Argument,
			S *Expr[Set[B]],
			f *Arrow[B, Complex],
			h *Expr[Real],
			finiteS, hNonnegative, terms Fact,
		) {
			integral := a.Have(
				"sums and products of integral entries remain integral",
				"module_sum(complex_add, &0, S, f) ∈ integer_image(complex_ring) ∧ "+
					"module_sum(complex_mul, &1, S, f) ∈ integer_image(complex_ring)",
				By(finiteS, terms, IntegerImageFolds.At(S, f)),
			)
			sumBound := a.Have(
				"bound the absolute value of the sum by the sum of uniform bounds",
				"|module_sum(complex_add, &0, S, f)| ≤ Σ_{x∈S} h",
				By(
					finiteS,
					terms,
					At(complex_abs.AbsSumDominated.Inst[B](), S, f, a.TermAs[Fun[B, Real]]("λx:B. h"))),
			)
			constantSum := a.Have(
				"evaluate the sum of the constant bound by the set cardinality",
				"Σ_{x∈S} h = &card(S) * h",
				ByArith(Normalized, finiteS, At(real_sum.Const.Inst[B](), S, h)),
			)
			a.Show(
				"apply the preceding facts about the embedded integers",
				By(finiteS, terms, constantSum, sumBound, hNonnegative, integral, ProductAbsBound.At(S, f, h)),
			)
		}),
})}

// ConstantFactorProduct: a constant factor d comes out of a finite product of complex numbers as
// d^card(S), by induction on the finite set of factors.
var ConstantFactorProduct = constantFactorProductThm{family.Add(registry.ProofEntry{
	Name: "ConstantFactorProduct",
	Key:  "prop_72e60505c30ccfa",
	Build: family.Theorem(Statement{
		Binders: "∀d:complex. ∀f:(B → complex). ∀S:set(B).",
		Hypotheses: []string{
			"finite(S)",
		},
		Conclusion: "module_sum(complex_mul, &1, S, λi:B. d * f(i)) = " +
			"monoid_pow(complex_mul, &1, d, card(S)) * module_sum(complex_mul, &1, S, f)",
	},
		func(a *Argument, d *Expr[Complex], f *Arrow[B, Complex], S *Expr[Set[B]], finiteS Fact) {

			multiplicative := a.Have(
				"complex multiplication with unit one is a commutative monoid",
				"comm_monoid_on(𝕌, complex_mul, &1)",
				By(
					complex_field.CommRingOn,
					At(comm_ring.MulMonoidOn.Inst[Complex](), a.Term("complex_ring")),
					complex_field.ComplexRingDef),
			)
			a.Do(
				ByInduction(finite_set.FiniteInductFresh.Inst[B](), finiteS,
					Case(
						"the empty product has no scalar factors",
						Simp(Fwd(finite_sum.ModuleSumEmpty), Fwd(cardinality.CardClauses), Fwd(comm_monoid.MonoidPowDef)),
						ByArith(complex_field.Field),
					),
					Case(
						"inserting a point contributes one more copy of the scalar",
						Derive(func(b *Argument) {
							x := b.FixAs[B]("x")
							t := b.FixAs[Set[B]]("t")
							given := b.Conjuncts(
								b.Assume(),
								"the scaled product over t is d^card(t) times the product",
								"x is new to t",
								"t is finite")
							everyComplex := b.Have(
								"every complex scalar is in the monoid carrier",
								"∀z:complex. z ∈ 𝕌",
								BySets(),
							)
							splitPlain := b.Have(
								"separate the new value from the unscaled product",
								"module_sum(complex_mul, &1, insert(x, t), f) = f(x) * module_sum(complex_mul, &1, t, f)",
								By(given[2], given[1], everyComplex, At(finite_sum.ModuleSumInsert.Read(multiplicative), t, x, f)),
							)
							splitScaled := b.Have(
								"separate the new scaled factor from the scaled product",
								"module_sum(complex_mul, &1, insert(x, t), λi:B. d * f(i)) = "+
									"d * f(x) * module_sum(complex_mul, &1, t, λi:B. d * f(i))",
								By(
									given[2],
									given[1],
									everyComplex,
									At(
										finite_sum.ModuleSumInsert.Read(
											multiplicative),
										t,
										x,
										b.TermAs[Fun[B, Complex]]("λi:B. d * f(i)"))),
							)
							count := b.Have(
								"the fresh site raises the cardinality by one",
								"card(insert(x, t)) = suc(card(t))",
								By(given[2], given[1], cardinality.CardClauses),
							)
							power := b.Have(
								"record the change in the scalar exponent",
								"monoid_pow(complex_mul, &1, d, card(insert(x, t))) = d * monoid_pow(complex_mul, &1, d, card(t))",
								By(count, comm_monoid.MonoidPowDef),
							)
							b.Show(
								"commute the factors and apply the induction identity",
								By(
									given[0],
									splitPlain,
									splitScaled,
									power,
									At(
										comm_monoid.Interchange.Read(complex_field.MulMonoid),
										d,
										b.TermAs[Complex]("f(x)"),
										b.TermAs[Complex]("monoid_pow(complex_mul, &1, d, card(t))"),
										b.TermAs[Complex]("module_sum(complex_mul, &1, t, f)"))),
							)

						}),
					),
				),
			)

		}),
})}
