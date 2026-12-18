package tensor_rational_modular

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/integral_closure"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/rational_image"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/integral_domain"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_abs"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_field"
	"github.com/euc-ai/xugo/library/proofs/real/real_int"
	"github.com/euc-ai/xugo/library/proofs/real/real_pow"
	"github.com/euc-ai/xugo/library/registry"
)

// WindowBound: a scalar in a window of height h lies in the modular base and has absolute value at most 2^h —
// 2^h · z is a rational integer, so z is rational, and the inclusion into ℂ is one of the embeddings the
// window bounds.
var WindowBound = windowBoundThm{family.Add(registry.ProofEntry{
	Name: "WindowBound",
	Key:  "prop_621cee8ee347a6ed",
	Build: family.Theorem(Statement{
		Binders: "∀h:num. ∀z:complex.",
		Hypotheses: []string{
			"modular_window(modular_base, h, z)",
		},
		Conclusion: "z ∈ modular_base.carrier ∧ |z| ≤ &2 ^ h",
	},
		func(a *Argument, h *Expr[Nat], z *Expr[Complex], window Fact) {
			bounds := a.Conjuncts(
				a.Unfolded(window, ModularWindowDef),
				"2^h · z is an algebraic integer of the modular base",
				"every embedding of z is at most 2^h")
			d, dDef := a.LetAs[Complex]("d", "complex_of_real(&2 ^ h)")
			dRational := a.Have(
				"the denominator 2^h lies in the modular base",
				"d ∈ modular_base.carrier",
				By(
					dDef,
					real_pow.OfNumPow.At(a.TermAs[Nat]("2"), h),
					ModularBaseNaturals.At(a.TermAs[Nat]("2 ^ h"))),
			)
			dNonzero := a.Have(
				"and is nonzero",
				"d ≠ complex_of_real(&0)",
				ByArith(
					dDef,
					real_pow.PowPos.At(a.TermAs[Real]("&2"), h),
					complex_field.OfRealInjective.At(a.TermAs[Real]("&2 ^ h"), a.TermAs[Real]("&0"))),
			)
			cleared := a.Have(
				"d · z, an algebraic integer, lies in the modular base",
				"d * z ∈ modular_base.carrier",
				BySets(
					bounds[0],
					At(integral_closure.RingOfIntegersDef.Inst[Complex](), a.Term("field_ring(modular_base)"))),
			)
			division := a.Have(
				"the modular base divides as ℂ does",
				"modular_base.div = complex_div",
				By(
					ModularBaseDef,
					field.RestrictFieldDef.At(
						a.TermAs[FieldOps[Complex]]("complex_field_ops"),
						a.TermAs[Set[Complex]]("rational_image(complex_field_ops)")),
					field.FieldDivDef,
					complex_field.ComplexFieldOpsDef),
			)
			quotient := a.Have(
				"so d · z / d lies in the modular base",
				"d * z / d ∈ modular_base.carrier",
				By(
					ModularBaseField,
					dRational,
					cleared,
					division,
					field.DivIn.At(a.TermAs[FieldOps[Complex]]("modular_base"), a.TermAs[Complex]("d * z"), d)),
			)
			product := a.Have(
				"d times the quotient is d · z",
				"d * (d * z / d) = d * z",
				By(
					dNonzero,
					field.DivLeftMul.At(
						a.TermAs[FieldOps[Complex]]("complex_field_ops"), a.TermAs[Complex]("d * z"), d),
					complex_field.Field),
			)
			cancelled := a.Have(
				"cancelling d, the quotient is z",
				"d * z / d = z",
				By(
					dNonzero,
					product,
					complex_field.ComplexIntegralDomain,
					a.Have(
						"d, z and the quotient are complex numbers",
						"d ∈ complex_ring.carrier ∧ z ∈ complex_ring.carrier ∧ d * z / d ∈ complex_ring.carrier",
						BySets()),
					integral_domain.MulCancelLeft.At(
						a.TermAs[module_record.RingOps[Complex]]("complex_ring"), d, a.TermAs[Complex]("d * z / d"), z)),
			)
			rational := a.Have(
				"so z lies in the modular base",
				"z ∈ modular_base.carrier",
				By(Normalized, cancelled, quotient))
			inclusion := a.TermAs[Fun[Complex, Complex]]("λz:complex. COND(z ∈ modular_base.carrier, z, &0)")
			fixed := a.Have(
				"the inclusion into ℂ fixes z",
				"(λz:complex. COND(z ∈ modular_base.carrier, z, &0))(z) = z",
				By(rational),
			)
			a.Show(
				"and the inclusion is an embedding the window bounds",
				By(rational, bounds[1].At(inclusion), ModularBaseEmbedding, fixed),
			)
		}),
})}

// WindowDyadic: a scalar in a window of height h becomes a rational integer when multiplied by 2^h.
var WindowDyadic = windowDyadicThm{family.Add(registry.ProofEntry{
	Name: "WindowDyadic",
	Key:  "prop_6cce4a7a2a3f8562",
	Build: family.Theorem(Statement{
		Binders: "∀h:num. ∀z:complex.",
		Hypotheses: []string{
			"modular_window(modular_base, h, z)",
		},
		Conclusion: "∃t:int. &(&2 ^ h) * z = &real_of_int(t)",
	},
		func(a *Argument, h *Expr[Nat], z *Expr[Complex], window Fact) {
			bounds := a.Conjuncts(
				a.Unfolded(window, ModularWindowDef),
				"2^h · z is an algebraic integer of the modular base",
				"every embedding of z is at most 2^h")
			t, integer := a.ObtainAs[Int](
				"an algebraic integer of the modular base is a rational integer t",
				"∃t:int. complex_of_real(&2 ^ h) * z = integer_map(complex_ring, t)",
				By(bounds[0], ModularBaseIntegers.At(a.TermAs[Complex]("complex_of_real(&2 ^ h) * z"))),
				Named("t"),
			)
			a.Take(t)
			a.Show(
				"ℂ maps t to the real number t",
				By(integer, ComplexIntegerMap.At(t)))
		}),
})}

// ScaledWindow: multiplied by 2^h, a scalar in a window of height h is a rational integer of absolute value at
// most 2^h · 2^h.
var ScaledWindow = scaledWindowThm{family.Add(registry.ProofEntry{
	Name: "ScaledWindow",
	Key:  "prop_103ac5ca2531edba",
	Build: family.Theorem(Statement{
		Binders: "∀h:num. ∀x:complex.",
		Hypotheses: []string{
			"modular_window(modular_base, h, x)",
		},
		Conclusion: "&(&2 ^ h) * x ∈ integer_image(complex_ring) ∧ |&(&2 ^ h) * x| ≤ &2 ^ h * &2 ^ h",
	},
		func(a *Argument, h *Expr[Nat], x *Expr[Complex], window Fact) {
			bound := a.Have(
				"x is at most 2^h in absolute value",
				"|x| ≤ &2 ^ h",
				By(window, WindowBound.At(h, x)),
			)
			a.Do(
				SplitConj(
					Case(
						"2^h · x is a rational integer",
						By(
							window,
							WindowDyadic.At(h, x),
							ComplexIntegerImage.At(a.TermAs[Complex]("complex_of_real(&2 ^ h) * x"))),
					),
					Case(
						"and the absolute value multiplies",
						ByArith(
							Normalized,
							bound,
							complex_abs.AbsMul.At(a.TermAs[Complex]("complex_of_real(&2 ^ h)"), x),
							complex_abs.AbsOfReal.At(a.TermAs[Real]("&2 ^ h")),
							real_pow.PowNonneg.At(a.TermAs[Real]("&2"), h)),
					),
				),
			)
		}),
})}

// ErrorDigit: a scalar of the modular base within the error of height h is within 1 / 2^h of 2^h · t for a
// rational integer t, its high digit.
var ErrorDigit = errorDigitThm{family.Add(registry.ProofEntry{
	Name: "ErrorDigit",
	Key:  "prop_703c11815154b735",
	Build: family.Theorem(Statement{
		Binders: "∀h:num. ∀x:complex.",
		Hypotheses: []string{
			"x ∈ modular_base.carrier",
			"modular_error(modular_base, h, x)",
		},
		Conclusion: "∃t:int. |x - complex_of_real(&2 ^ h) * &real_of_int(t)| ≤ &1 / &2 ^ h",
	},
		func(a *Argument, h *Expr[Nat], x *Expr[Complex], rational, nearDyadic Fact) {
			z, digit := a.ObtainAs[Complex](
				"the error test gives an algebraic integer z with every embedding of x − 2^h · z small",
				"∃z:complex. "+
					"    z ∈ ring_of_integers(field_ring(modular_base)) ∧ "+
					"    (∀u:(complex → complex). "+
					"        u ∈ nf_embeddings(modular_base) ⇒ |u(x - &(&2 ^ h) * z)| ≤ &1 / &2 ^ h)",
				By(nearDyadic, ModularErrorDef),
				Named("z"),
			)
			high := a.Conjuncts(
				digit,
				"z is an algebraic integer",
				"every embedding of x − 2^h · z is small")
			ring := a.Have(
				"the scalar ring of the modular base is a commutative ring",
				"comm_ring_on(field_ring(modular_base))",
				By(ModularBaseField, field.RingOn.At(a.TermAs[FieldOps[Complex]]("modular_base"))),
			)
			operations := a.Conjuncts(
				a.Have(
					"the modular base multiplies and subtracts as ℂ does",
					"field_ring(modular_base).mul = complex_mul ∧ "+
						"field_ring(modular_base).sub = complex_sub ∧ "+
						"field_ring(modular_base).carrier = modular_base.carrier",
					By(ModularBaseDef, field.FieldRingDef, field.RestrictFieldDef, complex_field.ComplexFieldOpsDef),
				),
				"its multiplication is that of ℂ",
				"its subtraction is that of ℂ",
				"its ring and field share a carrier")
			modularRing := a.TermAs[module_record.RingOps[Complex]]("field_ring(modular_base)")
			d, dDef := a.LetAs[Complex]("d", "complex_of_real(&2 ^ h)")
			dRational := a.Have(
				"the denominator 2^h lies in the modular base",
				"d ∈ field_ring(modular_base).carrier",
				By(
					dDef,
					operations[2],
					real_pow.OfNumPow.At(a.TermAs[Nat]("2"), h),
					ModularBaseNaturals.At(a.TermAs[Nat]("2 ^ h"))),
			)
			zRational := a.Have(
				"so does the algebraic integer z",
				"z ∈ field_ring(modular_base).carrier",
				BySets(high[0], At(integral_closure.RingOfIntegersDef.Inst[Complex](), modularRing)),
			)
			scaled := a.Have(
				"and so does 2^h · z",
				"d * z ∈ field_ring(modular_base).carrier",
				By(ring, dRational, zRational, operations[0], comm_ring.MulIn.At(modularRing, d, z)),
			)
			residual := a.Have(
				"so the residual x − 2^h · z lies in the modular base",
				"x - d * z ∈ modular_base.carrier",
				By(
					ring,
					rational,
					scaled,
					operations[1],
					operations[2],
					comm_ring.SubIn.At(modularRing, x, a.TermAs[Complex]("d * z"))),
			)
			inclusion := a.TermAs[Fun[Complex, Complex]]("λz:complex. COND(z ∈ modular_base.carrier, z, &0)")
			fixed := a.Have(
				"the inclusion into ℂ fixes the residual",
				"(λz:complex. COND(z ∈ modular_base.carrier, z, &0))(x - d * z) = x - d * z",
				By(residual),
			)
			small := a.Have(
				"the inclusion is an embedding, so the residual is at most 1 / 2^h",
				"|x - d * z| ≤ &1 / &2 ^ h",
				By(high[1].At(inclusion), ModularBaseEmbedding, fixed),
			)
			t, integer := a.ObtainAs[Int](
				"the algebraic integer z is a rational integer t",
				"∃t:int. z = integer_map(complex_ring, t)",
				By(high[0], ModularBaseIntegers.At(z)),
				Named("t"),
			)
			a.Take(t)
			a.Show(
				"t is the high digit",
				By(small, integer, ComplexIntegerMap.At(t)))
		}),
})}

// CommonDenominator: a finite set of scalars of the modular base has a common denominator, a positive natural
// number d with d · x a rational integer for each x of the set.
var CommonDenominator = commonDenominatorThm{family.Add(registry.ProofEntry{
	Name: "CommonDenominator",
	Key:  "prop_e75f7b9f52dac47d",
	Build: family.Theorem(Statement{
		Binders: "∀C:set(complex).",
		Hypotheses: []string{
			"finite(C)",
			"C ⊆ modular_base.carrier",
		},
		Conclusion: "∃d:num. 0 < d ∧ (∀x:complex. x ∈ C ⇒ ∃z:int. &d * x = &real_of_int(z))",
	},
		func(a *Argument, C *Expr[Set[Complex]], finiteC, inBase Fact) {
			rationalC := a.Have(
				"the scalars of C are rational numbers",
				"C ⊆ rational_image(complex_field_ops)",
				By(inBase, ModularBaseEmbedding),
			)
			k, denominator := a.ObtainAs[Nat](
				"finitely many rational numbers share a positive denominator k",
				"∃k:num. "+
					"    0 < k ∧ "+
					"    (∀x:complex. "+
					"        x ∈ C ⇒ "+
					"        field_ring(complex_field_ops).mul(integer_map(field_ring(complex_field_ops), k), x) ∈ "+
					"        integer_image(field_ring(complex_field_ops)))",
				By(
					finiteC,
					rationalC,
					complex_field.FieldOn,
					complex_field.ComplexFieldCharacteristicZero,
					rational_image.FiniteRationalDenominator.At(a.TermAs[FieldOps[Complex]]("complex_field_ops"), C)),
				Named("k"),
			)
			clears := a.Conjuncts(
				denominator,
				"k is positive",
				"k clears every scalar of C")
			natural := a.Have(
				"ℂ maps the integer k to the natural number k",
				"integer_map(field_ring(complex_field_ops), k) = &k",
				By(
					Normalized,
					ComplexIntegerMap.At(a.TermAs[Int]("k")),
					complex_field.ComplexFieldRing,
					real_int.OfNumBridge.At(k)),
			)
			a.Take(k)
			a.Show(
				"k is the common denominator",
				SplitConj(
					Case(
						"k is positive",
						By(clears[0])),
					Case(
						"k · x is a rational integer for every x of C",
						Derive(func(b *Argument) {
							x := b.FixAs[Complex]("x")
							inC := b.Assume()
							integer := b.Have(
								"k · x is an integer of ℂ",
								"complex_of_real(&k) * x ∈ integer_image(complex_ring)",
								By(clears[1].At(x), inC, natural, complex_field.ComplexFieldRing),
							)
							b.Show(
								"that is, a rational integer",
								By(integer, ComplexIntegerImage))
						}),
					),
				),
			)
		}),
})}
