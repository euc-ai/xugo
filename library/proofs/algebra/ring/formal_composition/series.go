// series.go — formal series in finitely many variables over a commutative
// ring: coefficient functions on the monomials, added coefficient by
// coefficient and multiplied by the convolution of the polynomials, form a
// commutative ring for every set of variables, which holds the polynomials
// and the constants; a larger set of variables holds the series of a
// smaller one. The chapter's summary statement closes the file: the ring,
// the inclusion, and substitution with its truncations (compose.go).

package formal_composition

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/function_module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial_algebra"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_monus"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/registry"
)

// FormalSeriesPolynomials — a polynomial in the variables of I is a formal
// series in them: its coefficients lie in the carrier, and it vanishes off
// its support, which lies among the monomials of I.
var FormalSeriesPolynomials = formalSeriesPolynomialsThm{family.Add(registry.ProofEntry{
	Name: "FormalSeriesPolynomials",
	Key:  "prop_1f98ab3b03d0f087",
	Build: family.Theorem(Statement{
		Binders:    "∀R:ring_ops(A). ∀I:set(num). ∀f:((num → num) → A).",
		Hypotheses: []string{"f ∈ polynomial_algebra(R, I)"},
		Conclusion: "f ∈ formal_series_ring(R, I).carrier",
	},
		func(
			a *Argument,
			R *Expr[RingOps[A]],
			I *Expr[Set[Nat]],
			f *Arrow[Fun[Nat, Nat], A],
			polynomial Fact,
		) {
			coefficients := a.Simplified(polynomial, Fwd(polynomial_algebra.PolynomialAlgebraMember))
			a.Show(
				"its coefficients lie in the carrier and vanish off its support, among the monomials of I",
				Simp(Fwd(FormalSeriesRingDef)),
				BySets(coefficients))
		}),
})}

// FormalSeriesMember — a coefficient function is a formal series in the
// variables of I exactly when its coefficients lie in the carrier and
// vanish off the monomials of I.
var FormalSeriesMember = formalSeriesMemberThm{family.Add(registry.ProofEntry{
	Name: "FormalSeriesMember",
	Key:  "prop_13dc0cb10bfbc3ba",
	Build: family.Theorem(
		"∀R:ring_ops(A). ∀I:set(num). ∀p:((num → num) → A). "+
			"    p ∈ formal_series_ring(R, I).carrier ⇔ "+
			"    (∀m:(num → num). p(m) ∈ R.carrier) ∧ (∀m:(num → num). m ∉ monomials(I) ⇒ p(m) = R.zero)",
		func(a *Argument, R *Expr[RingOps[A]], I *Expr[Set[Nat]], p *Arrow[Fun[Nat, Nat], A]) {
			a.Show(
				"the carrier is the set of such functions",
				Simp(Fwd(FormalSeriesRingDef)),
				BySets())
		}),
})}

// FormalSeriesMulIn — the product of two formal series in the variables
// of I is one: each coefficient is a finite sum of products of
// coefficients, and a nonzero coefficient of the product sits at the sum
// of a monomial where the first factor is nonzero and one where the second
// is, both monomials of I and so their sum one too.
var FormalSeriesMulIn = formalSeriesMulInThm{family.Add(registry.ProofEntry{
	Name: "FormalSeriesMulIn",
	Key:  "prop_27b6f4edf23c2442",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). ∀I:set(num). ∀p q:((num → num) → A).",
		Hypotheses: []string{
			"comm_ring_on(R)",
			"p ∈ formal_series_ring(R, I).carrier",
			"q ∈ formal_series_ring(R, I).carrier",
		},
		Conclusion: "polynomial_algebra_mul(R, p, q) ∈ formal_series_ring(R, I).carrier",
	},
		func(
			a *Argument,
			R *Expr[RingOps[A]],
			I *Expr[Set[Nat]],
			p, q *Arrow[Fun[Nat, Nat], A],
			ring, pIn, qIn Fact,
		) {
			pParts := a.Conjuncts(
				a.Simplified(pIn, Fwd(FormalSeriesRingDef)),
				"every coefficient of p lies in the carrier",
				"p vanishes off the monomials of I")
			qParts := a.Conjuncts(
				a.Simplified(qIn, Fwd(FormalSeriesRingDef)),
				"every coefficient of q lies in the carrier",
				"q vanishes off the monomials of I")
			inCarrier := a.Have(
				"every coefficient of the product lies in the carrier",
				"∀m:(num → num). polynomial_algebra_mul(R, p, q, m) ∈ R.carrier",
				Derive(func(b *Argument) {
					m := b.FixAs[Fun[Nat, Nat]]("m")
					b.Cases(b.TermAs[Bool]("finite_support(0, m)"))
					b.When(
						"at a finitely supported m it is a finite sum of products of coefficients",
						func(c *Argument, finite Fact) {
							c.Show(
								"each product lying in the carrier, so does the sum",
								Simp(Fwd(polynomial_algebra.PolynomialAlgebraMulDef)),
								By(
									pParts[0],
									qParts[0],
									finite,
									comm_ring.MulIn.Read(ring),
									polynomial_algebra.MonomialsBelowFinite.At(m),
									finite_sum.ModuleSumIn.Read(comm_ring.AddMonoidOn.Read(ring))))
						})
					b.Otherwise(
						"elsewhere it is R.zero",
						Simp(Fwd(polynomial_algebra.PolynomialAlgebraMulDef)),
						By(comm_ring.ZeroIn.Read(ring)))
				}))
			vanishes := a.Have(
				"the product vanishes off the monomials of I",
				"∀m:(num → num). m ∉ monomials(I) ⇒ polynomial_algebra_mul(R, p, q, m) = R.zero",
				Derive(func(b *Argument) {
					m := b.FixAs[Fun[Nat, Nat]]("m")
					outside := b.Assume()
					nonzero := b.SupposeNot()
					support := b.Conjuncts(
						GroupPremises(
							ring,
							pParts[0],
							qParts[0],
							nonzero,
							polynomial_algebra.PolynomialAlgebraMulSupport.At(R, p, q, m)),
						"m is finitely supported",
						"some m₁ below m has p(m₁) and q(m − m₁) nonzero")
					m1, term := b.UnpackAs[Fun[Nat, Nat]](support[1], "m₁")
					pieces := b.Conjuncts(
						term,
						"m₁ lies below m",
						"p is nonzero at m₁",
						"q is nonzero at m − m₁")
					rest := b.TermAs[Fun[Nat, Nat]]("λx:num. m(x) - m₁(x)")
					sum := b.Have(
						"exponent by exponent, m is m₁ plus m − m₁",
						"(λx:num. m₁(x) + (m(x) - m₁(x))) = m",
						Funext(),
						ByArith(pieces[0]))
					b.Show(
						"so m is the sum of two monomials of I, p being nonzero at the first and q at the second",
						By(
							outside,
							sum,
							pieces[1],
							pieces[2],
							pParts[1].At(m1),
							qParts[1].At(rest),
							polynomial_algebra.MonomialAddIn.At(I, m1, rest)))
				}))
			a.Show(
				"so the product is a series in the variables of I",
				Simp(Fwd(FormalSeriesRingDef)),
				By(inCarrier, vanishes))
		}),
})}

// FormalSeriesMulOne — the one polynomial is a unit for the product of
// formal series: multiplying by the term R.one at the monomial of the
// constants keeps every coefficient at a finitely supported monomial, and
// at a monomial of infinite support both sides vanish.
var FormalSeriesMulOne = formalSeriesMulOneThm{family.Add(registry.ProofEntry{
	Name: "FormalSeriesMulOne",
	Key:  "prop_ed1c57b0f7954ac1",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). ∀I:set(num). ∀p:((num → num) → A).",
		Hypotheses: []string{
			"comm_ring_on(R)",
			"p ∈ formal_series_ring(R, I).carrier",
		},
		Conclusion: "polynomial_algebra_mul(R, polynomial_algebra_one(R), p) = p",
	},
		func(
			a *Argument,
			R *Expr[RingOps[A]],
			I *Expr[Set[Nat]],
			p *Arrow[Fun[Nat, Nat], A],
			ring, pIn Fact,
		) {
			pParts := a.Conjuncts(
				a.Simplified(pIn, Fwd(FormalSeriesRingDef)),
				"every coefficient of p lies in the carrier",
				"p vanishes off the monomials of I")
			a.Do(
				Simp(
					Fwd(polynomial_algebra.PolynomialAlgebraOneDef),
					Fwd(polynomial_algebra.PolynomialAlgebraTermMul),
					Fwd(comm_ring.OneIn.Read(ring)),
					Fwd(pParts[0])),
				Funext())
			m := a.FixAs[Fun[Nat, Nat]]("m")
			finite := a.Assuming(
				a.Term("finite_support(0, m)"),
				"at an m of infinite support both sides are R.zero",
				Given(func(b *Argument, infinite Fact) {
					b.Show(
						"p vanishes at m, which is no monomial of I",
						By(
							infinite,
							pParts[1].At(m),
							polynomial_algebra.MonomialSupport.At(I, m),
							function_module.FiniteSupportDef))
				}))
			a.Show(
				"every m lies above the exponent zero, m − 0 is m, and R.one is the unit of the product",
				Simp(Fwd(nat_monus.Sub)),
				By(
					finite,
					pParts[0].At(m),
					nat_order.ZeroLessEq,
					comm_monoid.LeftIdentityOn.Read(comm_ring.MulMonoidOn.Read(ring)).AsFact().At(p.Apply(m))))
		}),
})}

// FormalSeriesCommRingOn — the formal series in the variables of I over a
// commutative ring are a commutative ring: the sum, zero and negation are
// those of the module of functions valued in the ring and vanishing off
// the monomials of I; the product is closed, commutative, associative and
// distributive by the laws of the convolution, which ask only that the
// coefficients lie in the carrier, and the one polynomial is its unit; the
// difference is the sum of the negation coefficient by coefficient.
var FormalSeriesCommRingOn = formalSeriesCommRingOnThm{family.Add(registry.ProofEntry{
	Name: "FormalSeriesCommRingOn",
	Key:  "prop_6f33d147409de5a9",
	Build: family.Theorem(Statement{
		Binders:    "∀R:ring_ops(A). ∀I:set(num).",
		Hypotheses: []string{"comm_ring_on(R)"},
		Conclusion: "comm_ring_on(formal_series_ring(R, I))",
	},
		func(a *Argument, R *Expr[RingOps[A]], I *Expr[Set[Nat]], ring Fact) {
			functions := a.Simplified(
				function_module.FunModuleOn.Read(module.RegularModuleOn.Read(ring)).At(
					a.TermAs[Set[Fun[Nat, Nat]]]("monomials(I)")),
				Fwd(module_record.RegularModuleDef),
				Fwd(function_module.FunctionModuleDef),
				Fwd(function_module.FunModuleDef))
			additive := a.Have(
				"the sum, zero and negation are those of the module of functions "+
					"valued in R and vanishing off the monomials of I, an abelian group",
				"abelian_group_on(additive_group(formal_series_ring(R, I)))",
				Simp(Fwd(FormalSeriesRingDef), Fwd(module_record.AdditiveGroupDef)),
				By(functions, module.AddAbelianGroupOn, module_record.ModuleAdditiveGroupDef))
			coefficients := a.Have(
				"a series of I has every coefficient in the carrier",
				"∀p:((num → num) → A). p ∈ formal_series_ring(R, I).carrier ⇒ ∀m:(num → num). p(m) ∈ R.carrier",
				Simp(Fwd(FormalSeriesRingDef)),
				BySets())
			constant := a.Have(
				"the one polynomial is the constant R.one",
				"polynomial_algebra_one⟨D:num⟩(R) = polynomial_algebra_const(R, R.one)",
				Simp(
					Fwd(polynomial_algebra.PolynomialAlgebraOneDef),
					Fwd(polynomial_algebra.PolynomialAlgebraConstDef)),
				Basic())
			one := a.Have(
				"so it is a polynomial of I, and a series of I",
				"polynomial_algebra_one(R) ∈ formal_series_ring(R, I).carrier",
				By(
					constant,
					FormalSeriesPolynomials,
					polynomial_algebra.PolynomialAlgebraConstIn,
					comm_ring.OneIn.Read(ring)))
			multiplicative := a.Have(
				"the series of I are a commutative monoid under the product, the one polynomial its unit",
				"comm_monoid_on(formal_series_ring(R, I).carrier, "+
					"    polynomial_algebra_mul(R), "+
					"    polynomial_algebra_one(R))",
				Unfold(comm_monoid.CommMonoidOn),
				By(
					ring,
					one,
					coefficients,
					FormalSeriesRingDef,
					FormalSeriesMulIn,
					FormalSeriesMulOne,
					polynomial_algebra.PolynomialAlgebraMulComm,
					polynomial_algebra.PolynomialAlgebraMulAssoc))
			distributes := a.Have(
				"the product distributes over the sum, the sum read coefficient by coefficient",
				Statement{
					Binders: "∀f g h:((num → num) → A).",
					Hypotheses: []string{
						"f ∈ formal_series_ring(R, I).carrier",
						"g ∈ formal_series_ring(R, I).carrier",
						"h ∈ formal_series_ring(R, I).carrier",
					},
					Conclusion: "polynomial_algebra_mul(R, f, fun_add(R.add, g, h)) = " +
						"fun_add(R.add, polynomial_algebra_mul(R, f, g), polynomial_algebra_mul(R, f, h))",
				},
				Simp(Fwd(function_module.FunAddDef)),
				By(ring, coefficients, polynomial_algebra.PolynomialAlgebraMulDistrib))
			difference := a.Have(
				"the difference is the sum of the negation, x - y = x + -y at each coefficient",
				Statement{
					Binders: "∀f g:((num → num) → A).",
					Hypotheses: []string{
						"f ∈ formal_series_ring(R, I).carrier",
						"g ∈ formal_series_ring(R, I).carrier",
					},
					Conclusion: "fun_add(R.sub, f, g) = fun_add(R.add, f, fun_neg(R.neg, g))",
				},
				Simp(Fwd(function_module.FunAddDef), Fwd(function_module.FunNegDef)),
				By(coefficients, comm_ring.SubAddNegOn.Read(ring)))
			a.Show(
				"the two structures, distributivity and the difference are the conditions of a commutative ring",
				By(
					comm_ring.CommRingOnMonoidIff.At(
						a.TermAs[RingOps[Fun[Fun[Nat, Nat], A]]]("formal_series_ring(R, I)")),
					FormalSeriesRingDef,
					additive,
					multiplicative,
					distributes,
					difference))
		}),
})}

// FormalSeriesInclusionHom — a larger set of variables holds the formal
// series of a smaller one, and the inclusion is a ring homomorphism: the
// monomials of I are monomials of J, and the two rings share their
// operations, which do not read the set of variables.
var FormalSeriesInclusionHom = formalSeriesInclusionHomThm{family.Add(registry.ProofEntry{
	Name: "FormalSeriesInclusionHom",
	Key:  "prop_3b95f27a62a776bf",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). ∀I J:set(num).",
		Hypotheses: []string{
			"comm_ring_on(R)",
			"I ⊆ J",
		},
		Conclusion: "ring_homomorphism(formal_series_ring(R, I), " +
			"    formal_series_ring(R, J), " +
			"    λp:((num → num) → A). p)",
	},
		func(a *Argument, R *Expr[RingOps[A]], I, J *Expr[Set[Nat]], ring, smaller Fact) {
			within := a.Have(
				"a series of I is a series of J, the monomials of I being monomials of J",
				"∀p:((num → num) → A). p ∈ formal_series_ring(R, I).carrier ⇒ p ∈ formal_series_ring(R, J).carrier",
				Simp(Fwd(FormalSeriesRingDef)),
				BySets(smaller, polynomial_algebra.MonomialsSubset.At(I, J)))
			a.Show(
				"both rings are commutative and share their operations, "+
					"so the identity keeps sums, products and one",
				By(
					ring,
					within,
					ring_homomorphism.RingHomomorphism.At(
						a.TermAs[RingOps[Fun[Fun[Nat, Nat], A]]]("formal_series_ring(R, I)"),
						a.TermAs[RingOps[Fun[Fun[Nat, Nat], A]]]("formal_series_ring(R, J)"),
						a.TermAs[Fun[Fun[Fun[Nat, Nat], A], Fun[Fun[Nat, Nat], A]]]("λp:((num → num) → A). p")),
					At(FormalSeriesCommRingOn, R, I),
					At(FormalSeriesCommRingOn, R, J),
					FormalSeriesRingDef))
		}),
})}

// FormalSeriesConstHom — the constants are a ring homomorphism from R into
// the formal series in the variables of J: they are polynomials, and the
// operations of the series are those of the polynomials.
var FormalSeriesConstHom = formalSeriesConstHomThm{family.Add(registry.ProofEntry{
	Name: "FormalSeriesConstHom",
	Key:  "prop_8ed426fa60499419",
	Build: family.Theorem(Statement{
		Binders:    "∀R:ring_ops(A). ∀J:set(num).",
		Hypotheses: []string{"comm_ring_on(R)"},
		Conclusion: "ring_homomorphism(R, formal_series_ring(R, J), polynomial_algebra_const(R))",
	},
		func(a *Argument, R *Expr[RingOps[A]], J *Expr[Set[Nat]], ring Fact) {
			hom := a.Conjuncts(
				a.Simplified(
					GroupPremises(ring, polynomial_algebra.PolynomialAlgebraConstHom.At(R, J)),
					Fwd(ring_homomorphism.RingHomomorphism),
					Fwd(polynomial_algebra.PolynomialAlgebraRingDef)),
				"R is a commutative ring",
				"so are the polynomials of J",
				"the constants of the carrier are polynomials of J",
				"the constant of a sum is the sum of the constants",
				"the constant of a product is the product of the constants",
				"the constant R.one is the one polynomial")
			series := a.Simplified(
				GroupPremises(ring, At(FormalSeriesCommRingOn, R, J)),
				Fwd(FormalSeriesRingDef))
			constants := a.Have(
				"the constants of the carrier, polynomials of J, are series of J",
				"∀x:A. x ∈ R.carrier ⇒ polynomial_algebra_const(R, x) ∈ formal_series_ring(R, J).carrier",
				By(hom[2], FormalSeriesPolynomials))
			a.Show(
				"the series of J are a commutative ring under the "+
					"operations of the polynomials, which the constants keep",
				Simp(Fwd(ring_homomorphism.RingHomomorphism), Fwd(FormalSeriesRingDef)),
				By(ring, series, a.Simplified(constants, Fwd(FormalSeriesRingDef)), hom[3], hom[4], hom[5]))
		}),
})}

// FiniteVariableSeries — formal series in finitely many variables over a
// commutative ring form a commutative ring, the series of fewer variables
// sit among those of more, substitution of series with zero constant term
// is a ring homomorphism sending each variable to its series, and the
// truncations are polynomials through which substitution reads every
// coefficient up to their degree.
var FiniteVariableSeries = finiteVariableSeriesThm{family.Add(registry.ProofEntry{
	Name: "FiniteVariableSeries",
	Key:  "prop_2bb70bbd3e4a167b",
	Reading: "Formal series in finitely many variables over a commutative ring admit coefficient " +
		"convolution, variable extension, truncation and substitution by series with zero constant term.",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). ∀I J:set(num). ∀x:(num → (num → num) → A).",
		Hypotheses: []string{
			"comm_ring_on(R)",
			"finite(I)",
			"finite(J)",
			"∀i:num. i ∈ I ⇒ x(i) ∈ formal_series_ring(R, J).carrier ∧ x(i, λk:num. 0) = R.zero",
		},
		Conclusion: "comm_ring_on(formal_series_ring(R, I)) ∧ " +
			"(I ⊆ J ⇒ " +
			"    ring_homomorphism(formal_series_ring(R, I), " +
			"        formal_series_ring(R, J), " +
			"        λp:((num → num) → A). p)) ∧ " +
			"ring_homomorphism(formal_series_ring(R, I), " +
			"    formal_series_ring(R, J), " +
			"    λp:((num → num) → A). formal_compose(R, I, J, p, x)) ∧ " +
			"(∀i:num. i ∈ I ⇒ formal_compose(R, I, J, polynomial_algebra_var(R, i), x) = x(i)) ∧ " +
			"(∀d:num. ∀p:((num → num) → A). " +
			"    p ∈ formal_series_ring(R, I).carrier ⇒ " +
			"    formal_truncation(R, I, d, p) ∈ polynomial_algebra(R, I) ∧ " +
			"    formal_truncation(R, J, d, formal_compose(R, I, J, p, x)) = " +
			"    formal_truncation(R, J, d, formal_compose(R, I, J, formal_truncation(R, I, d, p), x)))",
	},
		func(
			a *Argument,
			R *Expr[RingOps[A]],
			I, J *Expr[Set[Nat]],
			x *Arrow2[Nat, Fun[Nat, Nat], A],
			ring, finiteI, finiteJ, xs Fact,
		) {
			variables := a.Have(
				"substitution sends each variable of I to its series",
				"∀i:num. i ∈ I ⇒ formal_compose(R, I, J, polynomial_algebra_var(R, i), x) = x(i)",
				By(ring, finiteI, finiteJ, xs, FormalComposeVar))
			truncations := a.Have(
				"the truncations of a series are polynomials, through which "+
					"substitution reads every coefficient up to their degree",
				Statement{
					Binders:    "∀d:num. ∀p:((num → num) → A).",
					Hypotheses: []string{"p ∈ formal_series_ring(R, I).carrier"},
					Conclusion: "formal_truncation(R, I, d, p) ∈ polynomial_algebra(R, I) ∧ " +
						"formal_truncation(R, J, d, formal_compose(R, I, J, p, x)) = " +
						"formal_truncation(R, J, d, formal_compose(R, I, J, formal_truncation(R, I, d, p), x))",
				},
				Derive(func(b *Argument) {
					d := b.FixAs[Nat]("d")
					p := b.FixAs[Fun[Fun[Nat, Nat], A]]("p")
					pIn := b.Assume()
					b.Show(
						"by the two laws of truncation at d",
						By(
							GroupPremises(ring, finiteI, pIn, At(FormalTruncationPolynomial, R, I, d, p)),
							At(FormalComposeTruncation, R, I, J, x, d, p)))
				}))
			a.Show(
				"with the ring of series, the inclusion and the substitution homomorphism, these are the five laws",
				By(
					GroupPremises(ring, At(FormalSeriesCommRingOn, R, I)),
					GroupPremises(ring, At(FormalSeriesInclusionHom, R, I, J)),
					GroupPremises(ring, finiteI, finiteJ, xs, At(FormalComposeHom, R, I, J, x)),
					variables,
					truncations))
		}),
})}
