// ideal_exponents.go — the integers of a host as a Dedekind subring of it,
// where the signed exponent calculus of ideal_factorization applies: nonzero
// ideals are invertible, and principal fractional ideals are fractional
// ideals whose members are read off their generator.

package number_field_places

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_ideals"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/ring_of_integers"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/submodule"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/fractional_ideal"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ideal_factorization"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_ideal"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/registry"
)

// NonzeroIdealInvertible — a nonzero ideal of the integers is an invertible
// fractional ideal.
var NonzeroIdealInvertible = nonzeroIdealInvertibleThm{family.Add(registry.ProofEntry{
	Name: "NonzeroIdealInvertible",
	Key:  "prop_e1e2c4c2909cc556",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(complex). ∀I:set(complex).",
		Hypotheses: []string{
			"nf_host(K)",
			"ring_ideal(nf_integers(K), I)",
			"I ≠ {nf_integers(K).zero}",
		},
		Conclusion: "invertible_fractional(field_ring(K), nf_integers(K).carrier, I)",
	},
		func(a *Argument, K *Expr[FieldOps[Complex]], I *Expr[Set[Complex]], given Fact) {
			numberField := a.Have(
				"K is a number field",
				"field_on(K) ∧ number_field(K)",
				By(given, IntegersSubring.At(K)),
			)
			integralClosureIdeal := a.Have(
				"I is a nonzero ideal of the ring of integers of K",
				"ring_ideal(restrict_ring(field_ring(K), ring_of_integers(field_ring(K))), I) ∧ I ≠ {K.zero}",
				By(Normalized, given, At(NfIntegersDef.Inst[Complex](), K), IntegerRingProjections.At(K)),
			)
			a.Show(
				"every nonzero ideal of a number ring is invertible",
				By(
					numberField,
					integralClosureIdeal,
					At(number_ideals.NumberRingFactorization.Inst[Complex](), K, I),
					IntegerRingProjections.At(K),
				))

		}),
})}

func unguardedFiniteProductSection(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀U:set(B). ∀op:(B → B → B). ∀e:B. ∀s:set(A). ∀f:(A → B).",
		Hypotheses: []string{
			"comm_monoid_on(U, op, e)",
			"finite(s)",
			"∀x:A. f(x) ∈ U",
		},
		Conclusion: "module_sum(op, e, s, f) = set_fold(λx:A. λy:B. op(f(x), y), s, e)",
	},
		func(
			a *Argument,
			U *Expr[Set[B]],
			op *Arrow2[B, B, B],
			e *Expr[B],
			s *Expr[Set[A]],
			f *Arrow[A, B],
			given Fact,
		) {
			identityInCarrier := a.Have(
				"The monoid unit belongs to its carrier",
				"e ∈ U",
				By(given, At(comm_monoid.IdentityIn.Inst[B](), U, op, e)),
			)
			factorsPreserveCarrier := a.Have(
				"Multiplication by any factor preserves the carrier",
				"∀x:A. ∀z:B. z ∈ U ⇒ op(f(x), z) ∈ U",
				By(given, At(comm_monoid.OpIn.Inst[B](), U, op, e)),
			)
			factorsCommute := a.Have(
				"Two factor multiplications commute on the carrier",
				"∀x y:A. ∀z:B. z ∈ U ⇒ op(f(x), op(f(y), z)) = op(f(y), op(f(x), z))",
				By(given, At(comm_monoid.LeftCommOn.Inst[B](), U, op, e)),
			)
			guardedAtMember := a.Have(
				"The guarded and ordinary factors agree on the index set",
				"∀x:A. x ∈ s ⇒ op(f(x)) = λz:B. COND(x ∈ s, op(f(x), z), z)",
				BySets(Normalized),
			)
			guardedClosure := a.Have(
				"The guarded factor preserves the monoid carrier",
				"∀x:A. ∀z:B. z ∈ U ⇒ COND(x ∈ s, op(f(x), z), z) ∈ U",
				Derive(func(a *Argument) {
					x := a.FixAs[A]("x")
					z := a.FixAs[B]("z")
					membership := a.Assume()
					a.Show(
						"either branch stays in U",
						By(membership, factorsPreserveCarrier.At(x, z)))
				}),
			)
			guardedCommutation := a.Have(
				"The guarded factors commute on the monoid carrier",
				Statement{
					Binders: "∀x y:A. ∀z:B.",
					Hypotheses: []string{
						"z ∈ U",
					},
					Conclusion: "COND(x ∈ s, op(f(x), COND(y ∈ s, op(f(y), z), z)), COND(y ∈ s, op(f(y), z), z)) = " +
						"COND(y ∈ s, op(f(y), COND(x ∈ s, op(f(x), z), z)), COND(x ∈ s, op(f(x), z), z))",
				},
				Derive(func(a *Argument) {
					x := a.FixAs[A]("x")
					y := a.FixAs[A]("y")
					z := a.FixAs[B]("z")
					member := a.Assume()
					a.Show(
						"each branch commutes, or is the identity",
						By(member, factorsCommute.At(x, y, z)))
				}),
			)
			equalFolds := a.Have(
				"The two finite folds agree on the index set",
				"set_fold(λx:A. λy:B. op(f(x), y), s, e) = set_fold(λx:A. λy:B. COND(x ∈ s, op(f(x), y), y), s, e)",
				By(
					factorsCommute,
					guardedCommutation,
					factorsPreserveCarrier,
					guardedClosure,
					guardedAtMember,
					identityInCarrier,
					given,
					At(
						cardinality.FoldOfAgreeingStepsWithin.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[B]()),
						s,
						a.TermAs[Fun2[A, B, B]]("λx:A. λy:B. op(f(x), y)"),
						a.TermAs[Fun2[A, B, B]]("λx:A. λy:B. COND(x ∈ s, op(f(x), y), y)"),
						e,
						U),
				),
			)
			a.Show(
				"the finite product is the fold with the ordinary steps",
				By(
					equalFolds,
					At(finite_sum.ModuleSumDef.Inst(TypeBinder.BindB[B](), TypeBinder.BindD[A]()), op, e, s, f),
				))
		})
}

// IntegersDedekind — the integers of a host are a Dedekind subring of it, the
// ring of integers restricted from K: K holds their fractions, every nonzero
// ideal has finite index and so finite height, and every nonzero maximal ideal
// is a nonzero ideal, so invertible.
var IntegersDedekind = integersDedekindThm{family.Add(registry.ProofEntry{
	Name: "IntegersDedekind",
	Key:  "prop_dac846c55bb63eba",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(complex).",
		Hypotheses: []string{
			"nf_host(K)",
		},
		Conclusion: "field_on(K) ∧ dedekind_subring(K, nf_integers(K).carrier) ∧ nf_integers(K) = «R»",
		Abbrev: Abbrev{
			{Name: "R", Text: "restrict_ring(field_ring(K), nf_integers(K).carrier)"},
		},
	}, func(a *Argument, K *Expr[FieldOps[Complex]], host Fact) {
		ring := a.TermAs[module_record.RingOps[Complex]]("«R»")
		structure := a.Have(
			"K is a number field, its integers a subring carrying the restricted ring",
			"field_on(K) ∧ "+
				"number_field(K) ∧ "+
				"subring(field_ring(K), nf_integers(K).carrier) ∧ "+
				"nf_integers(K) = «R»",
			By(host, IntegersSubring.At(K)))
		projections := a.Have(
			"the integers compute with K's addition and zero on the integral closure",
			"nf_integers(K).add = K.add ∧ "+
				"nf_integers(K).zero = K.zero ∧ "+
				"nf_integers(K).carrier = ring_of_integers(field_ring(K))",
			By(IntegerRingProjections.At(K)))
		fractions := a.Have(
			"K is the fraction field of its integers",
			"fraction_field_carrier(field_ring(K), nf_integers(K).carrier)",
			By(structure, projections, At(ring_of_integers.RingOfIntegersFractionField.Inst[Complex](), K)))
		integerRing := a.Have(
			"the integers form a commutative ring",
			"comm_ring_on(«R»)",
			By(Normalized, host, structure, IntegersCommRing.At(K)))
		heights := a.Have(
			"every nonzero ideal of the integers has finite index, so finite height",
			"∀H:set(complex). ring_ideal(«R», H) ∧ H ≠ {K.zero} ⇒ finite_ideal_height(«R», H)",
			Derive(func(b *Argument) {
				H := b.FixAs[Set[Complex]]("H")
				nonzero := b.Assume()
				finiteIndex := b.Have(
					"H has finite index in the integers",
					"finite(left_cosets(«R».add, «R».carrier, H))",
					By(
						structure,
						projections,
						nonzero,
						At(ring_of_integers.NonzeroIdealFiniteIndex.Inst[Complex](), K, H)))
				b.Show(
					"a finite quotient bounds the ideal height",
					By(integerRing, nonzero, finiteIndex, ideal_factorization.FiniteQuotientIdealHeight.At(ring, H)))
			}))
		maximal := a.Have(
			"a nonzero maximal ideal of the integers is a nonzero ideal, so invertible",
			Statement{
				Binders: "∀m:set(complex).",
				Hypotheses: []string{
					"maximal_ideal(«R», m)",
					"m ≠ {K.zero}",
				},
				Conclusion: "invertible_fractional(field_ring(K), nf_integers(K).carrier, m)",
			},
			Derive(func(b *Argument) {
				m := b.FixAs[Set[Complex]]("m")
				nonzero := b.Assume()
				ideal := b.Have(
					"m is an ideal",
					"ring_ideal(«R», m)",
					By(nonzero, ring_ideal.MaximalIdealIdeal.At(ring, m)))
				b.Show(
					"a nonzero ideal of the integers is invertible",
					By(host, structure, projections, ideal, nonzero, NonzeroIdealInvertible.At(K, m)))
			}))
		a.Show(
			"the integers satisfy the four conditions of a Dedekind subring",
			Simp(Fwd(ideal_factorization.DedekindSubringDef)),
			By(structure, fractions, heights, maximal))
	}),
})}

// ClearDenominator — a nonzero element of a host is a quotient a/d of nonzero
// algebraic integers: K is the fraction field of its integers, and
// a = x · d is nonzero as a product of nonzero elements.
var ClearDenominator = clearDenominatorThm{family.Add(registry.ProofEntry{
	Name: "ClearDenominator",
	Key:  "prop_2f054d73fa45039e",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(complex). ∀x:complex.",
		Hypotheses: []string{
			"nf_host(K)",
			"x ∈ K.carrier",
			"x ≠ K.zero",
		},
		Conclusion: "∃a d:complex. " +
			"    a ∈ nf_integers(K).carrier ∧ d ∈ nf_integers(K).carrier ∧ a ≠ K.zero ∧ d ≠ K.zero ∧ x * d = a",
	}, func(
		a *Argument,
		K *Expr[FieldOps[Complex]],
		x *Expr[Complex],
		given Fact,
	) {
		numberField := a.Have(
			"K is a number field",
			"field_on(K) ∧ number_field(K)",
			By(given, IntegersSubring.At(K)),
		)
		fractionsOfIntegers := a.Have(
			"K is the fraction field of its integers",
			"fraction_field_carrier(field_ring(K), nf_integers(K).carrier)",
			By(
				numberField,
				At(ring_of_integers.RingOfIntegersFractionField.Inst[Complex](), K),
				IntegerRingProjections.At(K),
			),
		)
		nativeProduct := a.Have(
			"the field ring of K multiplies as ℂ does and contains the integers",
			"field_ring(K).carrier = K.carrier ∧ "+
				"field_ring(K).mul = complex_mul ∧ "+
				"nf_integers(K).carrier ⊆ K.carrier",
			By(given, FieldRingProjections.At(K)),
		)
		elementInRing := a.Have(
			"x lies in the field ring",
			"x ∈ field_ring(K).carrier",
			By(given, nativeProduct),
		)
		num, den, fraction := a.Obtain2As[Complex, Complex](
			"x · d = a for integers a and d with d ≠ 0",
			"∃a d:complex. "+
				"    a ∈ nf_integers(K).carrier ∧ "+
				"    d ∈ nf_integers(K).carrier ∧ "+
				"    d ≠ field_ring(K).zero ∧ "+
				"    field_ring(K).mul(x, d) = a",
			By(
				fractionsOfIntegers,
				elementInRing,
				At(
					field.FractionFieldCarrierDef.Inst[Complex](),
					a.Term("field_ring(K)"),
					a.TermAs[Set[Complex]]("nf_integers(K).carrier"))),
			Named("a", "d"),
		)
		denominatorInField := a.Have(
			"d is a nonzero element of K",
			"d ∈ K.carrier ∧ d ≠ K.zero",
			BySets(fraction, nativeProduct),
		)
		nonzeroNumerator := a.Have(
			"a = x · d is a product of nonzero elements, so a ≠ 0",
			"a ≠ K.zero ∧ x * d = a",
			By(
				Normalized,
				fraction,
				denominatorInField,
				nativeProduct,
				numberField,
				given,
				field.MulEqZeroOn.At(K, x, den),
				HostComplexOperations.At(K)),
		)
		a.Take(num)
		a.Take(den)
		a.Show(
			"a and d clear the denominator of x",
			By(nonzeroNumerator, fraction, denominatorInField))
	}),
})}

// PrincipalFractionalSubmodule — the multiples of a host element by the
// integers form a submodule of the host over its integers.
var PrincipalFractionalSubmodule = principalFractionalSubmoduleThm{family.Add(registry.ProofEntry{
	Name: "PrincipalFractionalSubmodule",
	Key:  "prop_58a5761304da43f",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(complex). ∀x:complex.",
		Hypotheses: []string{
			"nf_host(K)",
			"x ∈ K.carrier",
		},
		Conclusion: "submodule(nf_integers(K), " +
			"    regular_module(field_ring(K)), " +
			"    image(K.mul(x), nf_integers(K).carrier))",
	},
		func(a *Argument, K *Expr[FieldOps[Complex]], x *Expr[Complex], given Fact) {
			integerSubringData := a.Have(
				"K is a field and its integers a subring, carrying the restricted ring",
				"field_on(K) ∧ "+
					"subring(field_ring(K), nf_integers(K).carrier) ∧ "+
					"nf_integers(K) = restrict_ring(field_ring(K), nf_integers(K).carrier)",
				By(given, IntegersSubring.At(K)),
			)
			integersAreSubmodule := a.Have(
				"the integers are a submodule of K over themselves",
				"submodule(restrict_ring(field_ring(K), nf_integers(K).carrier), "+
					"    regular_module(field_ring(K)), "+
					"    nf_integers(K).carrier)",
				By(
					integerSubringData,
					At(
						fractional_ideal.SubringSubmodule.Inst[Complex](),
						K,
						a.TermAs[Set[Complex]]("nf_integers(K).carrier"),
						a.TermAs[Set[Complex]]("nf_integers(K).carrier")),
					At(set_order.SubsetRefl.Inst[Complex](), a.TermAs[Set[Complex]]("nf_integers(K).carrier"))),
			)
			a.Show(
				"so are their multiples by x",
				By(
					Normalized,
					integerSubringData,
					given,
					integersAreSubmodule,
					At(
						fractional_ideal.ScaleSubmodule.Inst[Complex](),
						K,
						a.TermAs[Set[Complex]]("nf_integers(K).carrier"),
						a.TermAs[Set[Complex]]("nf_integers(K).carrier"),
						x)))

		}),
})}

// PrincipalIdealMembership — a submodule of the host over its integers contains
// the principal fractional ideal of x exactly when it contains x: x = x · 1 is
// in (x), and a submodule containing x contains every multiple c · x by an
// integer c.
var PrincipalIdealMembership = principalIdealMembershipThm{family.Add(registry.ProofEntry{
	Name: "PrincipalIdealMembership",
	Key:  "prop_8b55abf737500645",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(complex). ∀I:set(complex). ∀x:complex.",
		Hypotheses: []string{
			"nf_host(K)",
			"submodule(nf_integers(K), regular_module(field_ring(K)), I)",
			"x ∈ K.carrier",
		},
		Conclusion: "image(K.mul(x), nf_integers(K).carrier) ⊆ I ⇔ x ∈ I",
	}, func(
		a *Argument,
		K *Expr[FieldOps[Complex]],
		I *Expr[Set[Complex]],
		x *Expr[Complex],
		given Fact,
	) {
		structure := a.Have(
			"K is a field, its integers a commutative ring with the unit of K",
			"field_on(K) ∧ comm_ring_on(nf_integers(K)) ∧ nf_integers(K).one = K.one",
			By(given, IntegersSubring.At(K), IntegersCommRing.At(K), IntegerRingProjections.At(K)))
		a.Iff()
		a.Forward(
			"(x) ⊆ I gives x ∈ I",
			func(b *Argument, contained Fact) {
				oneIntegral := b.Have(
					"1 is an integer",
					"K.one ∈ nf_integers(K).carrier",
					By(structure, At(comm_ring.OneIn.Inst[Complex](), b.Term("nf_integers(K)"))),
				)
				timesOne := b.Have(
					"x · 1 = x",
					"K.mul(x, K.one) = x",
					ByArith(given, structure, HostComplexOperations.At(K)))
				b.Show(
					"so x = x · 1 lies in (x) ⊆ I",
					BySets(timesOne, oneIntegral, contained))
			})
		a.Backward(
			"x ∈ I gives (x) ⊆ I",
			func(b *Argument, xInI Fact) {
				scalarAction := b.Have(
					"the regular module acts by multiplication in K",
					"regular_module(field_ring(K)).smul = K.mul",
					Simp(Fwd(module_record.RegularModuleDef), Fwd(module_record.ModSmulDef), Fwd(field.FieldRingDef)),
					Basic(),
				)
				multiples := b.Have(
					"every integer multiple of x lies in I",
					"∀c:complex. c ∈ nf_integers(K).carrier ⇒ K.mul(x, c) ∈ I",
					Derive(func(c *Argument) {
						scalar := c.FixAs[Complex]("c")
						integral := c.Assume()
						scaled := c.Have(
							"I is closed under scalars: c · x ∈ I",
							"K.mul(c, x) ∈ I",
							By(
								given,
								xInI,
								integral,
								scalarAction,
								At(
									submodule.SubmoduleSmul.Inst(TypeBinder.BindA[Complex](), TypeBinder.BindB[Complex]()),
									c.Term("nf_integers(K)"),
									c.Term("regular_module(field_ring(K))"),
									I,
									scalar,
									x),
							))
						commute := c.Have(
							"c · x = x · c",
							"K.mul(c, x) = K.mul(x, c)",
							Derive(func(d *Argument) {
								product := d.Have(
									"c · x = x · c in ℂ",
									"c * x = x * c",
									ByArith())
								d.Show(
									"K multiplies as ℂ does",
									By(Normalized, product, given, HostComplexOperations.At(K)))
							}),
						)
						c.Show(
							"so x · c ∈ I",
							By(Normalized, commute, scaled))
					}),
				)
				b.Show(
					"(x) is the set of the multiples x · c",
					BySets(multiples))
			})
	}),
})}
