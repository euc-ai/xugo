// truncation.go — the truncation of a formal series at a total degree: the
// terms of degree at most d kept and the rest dropped. Over finitely many
// variables a truncation is a polynomial; truncating twice keeps the lower
// degree; truncation keeps sums and constants, and keeps the product up to
// the degree it truncates at.

package formal_composition

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/free_module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/function_module"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial_algebra"
	"github.com/euc-ai/xugo/library/proofs/iterate/monoidal"
	"github.com/euc-ai/xugo/library/proofs/iterate/nat/nat_sum"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/registry"
)

// monomialDegreeSplit — below a monomial m, exponent by exponent, a
// monomial u and the complement m − u have degrees adding up to that of m
// over any finite set of variables.
var monomialDegreeSplit = monomialDegreeSplitThm{family.Add(registry.ProofEntry{
	Name: "monomialDegreeSplit",
	Key:  "prop_e1dac85772a3129b",
	Build: family.Theorem(Statement{
		Binders: "∀S:set(D). ∀m u:(D → num).",
		Hypotheses: []string{
			"finite(S)",
			"∀x:D. u(x) ≤ m(x)",
		},
		Conclusion: "Σ_{i∈S} u(i) + Σ_{i∈S} (m(i) - u(i)) = Σ_{i∈S} m(i)",
	},
		func(a *Argument, S *Expr[Set[D]], m, u *Arrow[D, Nat], finite, below Fact) {
			exponents := a.Have(
				"exponent by exponent, m is u plus m − u",
				"(λy:D. u(y) + (m(y) - u(y))) = m",
				Funext(),
				ByArith(below))
			a.Show(
				"so the degrees add up",
				By(exponents, finite, nat_sum.Add.At(u, a.TermAs[Fun[D, Nat]]("λx:D. m(x) - u(x)"), S)))
		}),
})}

// FormalTruncationAgrees — up to the degree it truncates at, the
// truncation of a series keeps its coefficients: at a monomial of I they
// are kept, and off the monomials of I the series vanishes as the
// truncation does.
var FormalTruncationAgrees = formalTruncationAgreesThm{family.Add(registry.ProofEntry{
	Name: "FormalTruncationAgrees",
	Key:  "prop_35d07b4c7af96cbc",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). ∀I:set(num). ∀d:num. ∀p:((num → num) → A). ∀m:(num → num).",
		Hypotheses: []string{
			"p ∈ formal_series_ring(R, I).carrier",
			"Σ_{i∈I} m(i) ≤ d",
		},
		Conclusion: "formal_truncation(R, I, d, p, m) = p(m)",
	},
		func(
			a *Argument,
			R *Expr[RingOps[A]],
			I *Expr[Set[Nat]],
			d *Expr[Nat],
			p *Arrow[Fun[Nat, Nat], A],
			m *Arrow[Nat, Nat],
			pIn, low Fact,
		) {
			pParts := a.Conjuncts(
				a.Simplified(pIn, Fwd(FormalSeriesRingDef)),
				"every coefficient of p lies in the carrier",
				"p vanishes off the monomials of I")
			a.Show(
				"at a monomial of I the coefficient is kept, and off them p vanishes",
				Simp(Fwd(FormalTruncationDef)),
				By(low, pParts[1].At(m)))
		}),
})}

// FormalTruncationTwice — truncating at d and then at a lower degree e is
// truncating at e.
var FormalTruncationTwice = formalTruncationTwiceThm{family.Add(registry.ProofEntry{
	Name: "FormalTruncationTwice",
	Key:  "prop_876ba65b7346b164",
	Build: family.Theorem(Statement{
		Binders:    "∀R:ring_ops(A). ∀I:set(num). ∀d e:num. ∀p:((num → num) → A).",
		Hypotheses: []string{"e ≤ d"},
		Conclusion: "formal_truncation(R, I, e, formal_truncation(R, I, d, p)) = " +
			"formal_truncation(R, I, e, p)",
	},
		func(
			a *Argument,
			R *Expr[RingOps[A]],
			I *Expr[Set[Nat]],
			d, e *Expr[Nat],
			p *Arrow[Fun[Nat, Nat], A],
			lower Fact,
		) {
			a.Show(
				"a monomial of degree at most e has degree at most d",
				Simp(Fwd(FormalTruncationDef)),
				Funext(),
				By(lower, nat_order.LessEqTrans))
		}),
})}

// FormalTruncationAdd — truncation keeps sums, coefficient by coefficient.
var FormalTruncationAdd = formalTruncationAddThm{family.Add(registry.ProofEntry{
	Name: "FormalTruncationAdd",
	Key:  "prop_8770daf3c454ba53",
	Build: family.Theorem(Statement{
		Binders:    "∀R:ring_ops(A). ∀I:set(num). ∀d:num. ∀p q:((num → num) → A).",
		Hypotheses: []string{"comm_ring_on(R)"},
		Conclusion: "formal_truncation(R, I, d, fun_add(R.add, p, q)) = " +
			"fun_add(R.add, formal_truncation(R, I, d, p), formal_truncation(R, I, d, q))",
	},
		func(
			a *Argument,
			R *Expr[RingOps[A]],
			I *Expr[Set[Nat]],
			d *Expr[Nat],
			p, q *Arrow[Fun[Nat, Nat], A],
			ring Fact,
		) {
			a.Show(
				"a kept coefficient of the sum is the sum of the kept coefficients, and R.zero + R.zero is R.zero",
				Simp(Fwd(FormalTruncationDef), Fwd(function_module.FunAddDef)),
				Funext(),
				By(comm_ring.ZeroIn.Read(ring), comm_monoid.LeftIdentityOn.Read(comm_ring.AddMonoidOn.Read(ring))))
		}),
})}

// FormalTruncationConst — a constant has degree zero, and every truncation
// keeps it.
var FormalTruncationConst = formalTruncationConstThm{family.Add(registry.ProofEntry{
	Name: "FormalTruncationConst",
	Key:  "prop_c5a690fd11e5fd0a",
	Build: family.Theorem(Statement{
		Binders:    "∀R:ring_ops(A). ∀I:set(num). ∀d:num. ∀c:A.",
		Hypotheses: []string{"finite(I)"},
		Conclusion: "formal_truncation(R, I, d, polynomial_algebra_const(R, c)) = " +
			"polynomial_algebra_const(R, c)",
	},
		func(a *Argument, R *Expr[RingOps[A]], I *Expr[Set[Nat]], d *Expr[Nat], c *Expr[A], finite Fact) {
			constants := a.Have(
				"the monomial of the constants, zero at every variable, is a monomial of I",
				"(λx:num. 0) ∈ monomials(I)",
				Simp(Fwd(polynomial_algebra.MonomialsMember)),
				Unfold(functions.FunSupportDef),
				BySets(finite_set.FiniteRules))
			degree := a.Have(
				"and it has degree zero",
				"Σ_{i∈I} 0 = 0",
				By(finite, nat_sum.EqZero))
			a.Show(
				"the constant is nonzero only at the monomial of the constants, which the truncation keeps",
				Simp(
					Fwd(FormalTruncationDef),
					Fwd(polynomial_algebra.PolynomialAlgebraConstDef),
					Fwd(free_module.DeltaAtDef)),
				Funext(),
				By(constants, degree, nat_order.ZeroLessEq))
		}),
})}

// FormalTruncationPolynomial — over finitely many variables the truncation
// of a series is a polynomial: its coefficients lie in the carrier, and it
// is nonzero only at monomials of degree at most d, whose exponents are at
// most d at the finitely many variables and zero elsewhere, finitely many.
var FormalTruncationPolynomial = formalTruncationPolynomialThm{family.Add(registry.ProofEntry{
	Name: "FormalTruncationPolynomial",
	Key:  "prop_df721df1604a004c",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). ∀I:set(num). ∀d:num. ∀p:((num → num) → A).",
		Hypotheses: []string{
			"comm_ring_on(R)",
			"finite(I)",
			"p ∈ formal_series_ring(R, I).carrier",
		},
		Conclusion: "formal_truncation(R, I, d, p) ∈ polynomial_algebra(R, I)",
		Abbrev: Abbrev{
			{Name: "bounded", Text: "{h:(num → num) | " +
				"    (∀x:num. x ∈ I ⇒ h(x) ∈ {k:num | k ≤ d}) ∧ (∀x:num. x ∉ I ⇒ h(x) = 0)}"},
		},
	},
		func(
			a *Argument,
			R *Expr[RingOps[A]],
			I *Expr[Set[Nat]],
			d *Expr[Nat],
			p *Arrow[Fun[Nat, Nat], A],
			ring, finite, pIn Fact,
		) {
			pParts := a.Conjuncts(
				a.Simplified(pIn, Fwd(FormalSeriesRingDef)),
				"every coefficient of p lies in the carrier",
				"p vanishes off the monomials of I")
			support := a.TermAs[Set[Fun[Nat, Nat]]]("fun_support(R.zero, formal_truncation(R, I, d, p))")
			bounded := a.TermAs[Set[Fun[Nat, Nat]]]("«bounded»")
			exponents := a.Have(
				"a monomial of I of degree at most d has its exponents at most d on I and zero off I",
				Statement{
					Binders: "∀m:(num → num).",
					Hypotheses: []string{
						"m ∈ monomials(I)",
						"Σ_{i∈I} m(i) ≤ d",
					},
					Conclusion: "(∀x:num. x ∈ I ⇒ m(x) ≤ d) ∧ (∀x:num. x ∉ I ⇒ m(x) = 0)",
				},
				Derive(func(b *Argument) {
					m := b.FixAs[Fun[Nat, Nat]]("m")
					parts := b.Conjuncts(
						b.Assume(),
						"m is a monomial of I",
						"of degree at most d")
					bounded := b.Have(
						"each exponent at a variable of I is at most the degree",
						"∀x:num. x ∈ I ⇒ m(x) ≤ d",
						Derive(func(c *Argument) {
							x := c.FixAs[Nat]("x")
							inI := c.Assume()
							c.Show(
								"a term of a finite sum of naturals is at most the sum",
								ByArith(parts[1], GroupPremises(finite, inI, nat_sum.TermLeSum.At(m, I, x))))
						}))
					b.Show(
						"and m vanishes off I",
						By(bounded, parts[0], polynomial_algebra.MonomialSupport.At(I, m)))
				}))
			within := a.Have(
				"the truncation is nonzero only at such monomials",
				"fun_support(R.zero, formal_truncation(R, I, d, p)) ⊆ «bounded» ∧ "+
					"fun_support(R.zero, formal_truncation(R, I, d, p)) ⊆ monomials(I)",
				Simp(Fwd(FormalTruncationDef)),
				BySets(exponents, functions.FunSupportDef))
			few := a.Have(
				"the exponent functions bounded by d on the finite set I and zero off it are finitely many",
				"finite(«bounded»)",
				By(
					finite,
					num_segment.FiniteBelow.At(d),
					cardinality.FiniteFunspace.At(I, a.TermAs[Set[Nat]]("{k:num | k ≤ d}"), a.TermAs[Nat]("0"))))
			values := a.Have(
				"its coefficients are those of p or R.zero, in the carrier",
				"∀m:(num → num). formal_truncation(R, I, d, p, m) ∈ R.carrier",
				Simp(Fwd(FormalTruncationDef)),
				By(pParts[0], comm_ring.ZeroIn.Read(ring)))
			a.Show(
				"finitely supported among the monomials of I, with "+
					"coefficients in the carrier, the truncation is a polynomial",
				Simp(Fwd(polynomial_algebra.PolynomialAlgebraMember)),
				By(within, few, values, finite_set.FiniteSubset.At(support, bounded)))
		}),
})}

// monomialVarDegree — the monomial of a variable of S has degree one over S.
var monomialVarDegree = monomialVarDegreeThm{family.Add(registry.ProofEntry{
	Name: "monomialVarDegree",
	Key:  "prop_962e33aecfa0e1f9",
	Build: family.Theorem(Statement{
		Binders:    "∀S:set(D). ∀i:D.",
		Hypotheses: []string{"i ∈ S"},
		Conclusion: "Σ_{k∈S} monomial_var(i, k) = 1",
	},
		func(a *Argument, S *Expr[Set[D]], i *Expr[D], inS Fact) {
			exponent := a.TermAs[Fun[D, Nat]]("monomial_var(i)")
			single := a.TermAs[Set[D]]("{i}")
			atI := a.Have(
				"over {i} the exponents sum to the exponent at i, one",
				"Σ_{k∈{i}} monomial_var(i, k) = 1",
				Simp(Fwd(nat_sum.NatSumDef), Fwd(polynomial_algebra.MonomialVarDef), Fwd(free_module.DeltaAtDef)),
				By(
					nat_sum.MonoidalNatAdd,
					monoidal.Sing.At(a.TermAs[Op[Nat]]("(+)"), a.TermAs[Fun[D, Nat]]("λy:D. COND(y = i, 1, 0)"), i)))
			offI := a.Have(
				"the exponents vanish off i, which lies in S",
				"{i} ⊆ S ∧ (∀y:D. y ∈ S ∧ y ∉ {i} ⇒ monomial_var(i, y) = 0)",
				BySets(inS, polynomial_algebra.MonomialVarDef, free_module.DeltaAtDef))
			a.Show(
				"so they sum to one over S",
				By(Normalized, offI, atI, nat_sum.Superset.At(single, S, exponent)))
		}),
})}

// polynomialRestriction — a polynomial restricted to the monomials where
// a predicate holds, R.zero elsewhere, is a polynomial: its support lies in
// the polynomial's, and its coefficients are the polynomial's or R.zero.
var polynomialRestriction = polynomialRestrictionThm{family.Add(registry.ProofEntry{
	Name: "polynomialRestriction",
	Key:  "prop_f375ebfd303e64eb",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). ∀I:set(num). ∀f:((num → num) → A). ∀P:((num → num) → bool).",
		Hypotheses: []string{
			"comm_ring_on(R)",
			"f ∈ polynomial_algebra(R, I)",
		},
		Conclusion: "(λm:(num → num). COND(P(m), f(m), R.zero)) ∈ polynomial_algebra(R, I)",
	},
		func(
			a *Argument,
			R *Expr[RingOps[A]],
			I *Expr[Set[Nat]],
			f *Arrow[Fun[Nat, Nat], A],
			P *Arrow[Fun[Nat, Nat], Bool],
			ring, fIn Fact,
		) {
			fParts := a.Conjuncts(
				a.Simplified(fIn, Fwd(polynomial_algebra.PolynomialAlgebraMember)),
				"f is nonzero at finitely many monomials",
				"every monomial where f is nonzero is a monomial of I",
				"every coefficient of f lies in the carrier")
			fSupport := a.TermAs[Set[Fun[Nat, Nat]]]("fun_support(R.zero, f)")
			gSupport := a.TermAs[Set[Fun[Nat, Nat]]](
				"fun_support(R.zero, λm:(num → num). COND(P(m), f(m), R.zero))")
			restricts := a.Have(
				"at each monomial the restriction is the coefficient of f or R.zero",
				"∀m:(num → num). COND(P(m), f(m), R.zero) = f(m) ∨ COND(P(m), f(m), R.zero) = R.zero",
				Derive(func(b *Argument) {
					b.FixAs[Fun[Nat, Nat]]("m")
					b.Cases(b.TermAs[Bool]("P(m)"))
					b.When(
						"where P holds it is the coefficient of f",
						func(c *Argument, holds Fact) {
							c.Show(
								"the condition holds",
								By(holds))
						})
					b.Otherwise(
						"elsewhere it is R.zero",
						func(c *Argument, fails Fact) {
							c.Show(
								"the condition fails",
								By(fails))
						})
				}))
			support := a.Have(
				"the restriction is nonzero only where f is",
				"fun_support(R.zero, λm:(num → num). COND(P(m), f(m), R.zero)) ⊆ fun_support(R.zero, f)",
				BySets())
			values := a.Have(
				"its coefficients are those of f or R.zero, in the carrier",
				"∀m:(num → num). COND(P(m), f(m), R.zero) ∈ R.carrier",
				By(restricts, fParts[2], comm_ring.ZeroIn.Read(ring)))
			a.Show(
				"so it is nonzero at finitely many monomials of I, with coefficients in the carrier",
				Simp(Fwd(polynomial_algebra.PolynomialAlgebraMember)),
				By(
					support,
					values,
					fParts[0],
					fParts[1],
					finite_set.FiniteSubset.At(gSupport, fSupport),
					set_order.SubsetTrans.At(gSupport, fSupport, a.TermAs[Set[Fun[Nat, Nat]]]("monomials(I)"))))
		}),
})}

// FormalTruncationIn — the truncation of a formal series is one.
var FormalTruncationIn = formalTruncationInThm{family.Add(registry.ProofEntry{
	Name: "FormalTruncationIn",
	Key:  "prop_44ff4095adb715e9",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). ∀I:set(num). ∀d:num. ∀p:((num → num) → A).",
		Hypotheses: []string{
			"comm_ring_on(R)",
			"p ∈ formal_series_ring(R, I).carrier",
		},
		Conclusion: "formal_truncation(R, I, d, p) ∈ formal_series_ring(R, I).carrier",
	},
		func(
			a *Argument,
			R *Expr[RingOps[A]],
			I *Expr[Set[Nat]],
			d *Expr[Nat],
			p *Arrow[Fun[Nat, Nat], A],
			ring, pIn Fact,
		) {
			pParts := a.Conjuncts(
				a.Simplified(pIn, Fwd(FormalSeriesRingDef)),
				"every coefficient of p lies in the carrier",
				"p vanishes off the monomials of I")
			a.Show(
				"its coefficients are those of p or R.zero, and vanish off the monomials of I",
				Simp(Fwd(FormalSeriesRingDef)),
				By(pParts[0], pParts[1], comm_ring.ZeroIn.Read(ring), FormalTruncationDef))
		}),
})}

// FormalTruncationVar — a variable of I has degree one, and every
// truncation at a positive degree keeps it.
var FormalTruncationVar = formalTruncationVarThm{family.Add(registry.ProofEntry{
	Name: "FormalTruncationVar",
	Key:  "prop_8f513f969a82e88e",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). ∀I:set(num). ∀d i:num.",
		Hypotheses: []string{
			"i ∈ I",
			"1 ≤ d",
		},
		Conclusion: "formal_truncation(R, I, d, polynomial_algebra_var(R, i)) = " +
			"polynomial_algebra_var(R, i)",
	},
		func(a *Argument, R *Expr[RingOps[A]], I *Expr[Set[Nat]], d, i *Expr[Nat], inI, positive Fact) {
			degree := a.Have(
				"the monomial of i is a monomial of I of degree one, at most d",
				"monomial_var(i) ∈ monomials(I) ∧ Σ_{k∈I} monomial_var(i, k) ≤ d",
				ByArith(
					positive,
					GroupPremises(inI, At(monomialVarDegree, I, i)),
					polynomial_algebra.MonomialVarIn.At(I, i)))
			a.Show(
				"the variable is nonzero only at the monomial of i, which the truncation keeps",
				Simp(
					Fwd(FormalTruncationDef),
					Fwd(polynomial_algebra.PolynomialAlgebraVarDef),
					Fwd(free_module.DeltaAtDef)),
				Funext(),
				By(degree))
		}),
})}

// FormalTruncationMul — up to degree d the product of two series depends
// only on their terms of degree at most d: below a monomial of degree at
// most d every monomial and its complement have degree at most d.
var FormalTruncationMul = formalTruncationMulThm{family.Add(registry.ProofEntry{
	Name: "FormalTruncationMul",
	Key:  "prop_f93201960b02f7bf",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). ∀I:set(num). ∀d:num. ∀p q:((num → num) → A).",
		Hypotheses: []string{
			"comm_ring_on(R)",
			"finite(I)",
			"p ∈ formal_series_ring(R, I).carrier",
			"q ∈ formal_series_ring(R, I).carrier",
		},
		Conclusion: "formal_truncation(R, I, d, polynomial_algebra_mul(R, p, q)) = " +
			"formal_truncation(R, " +
			"    I, " +
			"    d, " +
			"    polynomial_algebra_mul(R, formal_truncation(R, I, d, p), formal_truncation(R, I, d, q)))",
	},
		func(
			a *Argument,
			R *Expr[RingOps[A]],
			I *Expr[Set[Nat]],
			d *Expr[Nat],
			p, q *Arrow[Fun[Nat, Nat], A],
			ring, finite, pIn, qIn Fact,
		) {
			type monomial = Fun[Nat, Nat]
			tp := a.TermAs[Fun[monomial, A]]("formal_truncation(R, I, d, p)")
			tq := a.TermAs[Fun[monomial, A]]("formal_truncation(R, I, d, q)")
			truncatedP := a.Have(
				"the truncation of p is a series of I",
				"formal_truncation(R, I, d, p) ∈ formal_series_ring(R, I).carrier",
				By(ring, pIn, FormalTruncationIn))
			truncatedQ := a.Have(
				"and so is that of q",
				"formal_truncation(R, I, d, q) ∈ formal_series_ring(R, I).carrier",
				By(ring, qIn, FormalTruncationIn))
			product := a.Have(
				"the product of p and q is a series of I",
				"polynomial_algebra_mul(R, p, q) ∈ formal_series_ring(R, I).carrier",
				By(ring, pIn, qIn, FormalSeriesMulIn))
			truncatedProduct := a.Have(
				"and so is the product of the truncations",
				"polynomial_algebra_mul(R, formal_truncation(R, I, d, p), formal_truncation(R, I, d, q)) ∈ "+
					"formal_series_ring(R, I).carrier",
				By(ring, truncatedP, truncatedQ, At(FormalSeriesMulIn, R, I, tp, tq)))
			a.Do(Funext())
			m := a.FixAs[monomial]("m")
			low := a.Assuming(
				a.Term("Σ_{i∈I} m(i) ≤ d"),
				"above degree d both truncations vanish",
				Given(func(b *Argument, high Fact) {
					b.Show(
						"m is past the degree both keep",
						Simp(Fwd(FormalTruncationDef)),
						By(Normalized, high))
				}))
			termwise := a.Have(
				"below m the truncations keep the coefficients of p and q",
				Statement{
					Binders:    "∀u:(num → num).",
					Hypotheses: []string{"∀x:num. u(x) ≤ m(x)"},
					Conclusion: "p(u) * q(λx:num. m(x) - u(x)) = " +
						"formal_truncation(R, I, d, p, u) * formal_truncation(R, I, d, q, λx:num. m(x) - u(x))",
				},
				Derive(func(b *Argument) {
					u := b.FixAs[monomial]("u")
					below := b.Assume()
					rest := b.TermAs[monomial]("λx:num. m(x) - u(x)")
					degrees := b.Have(
						"u and m − u have degree at most that of m, at most d",
						"Σ_{i∈I} u(i) ≤ d ∧ Σ_{i∈I} (m(i) - u(i)) ≤ d",
						ByArith(low, GroupPremises(finite, below, At(monomialDegreeSplit, I, m, u))))
					b.Show(
						"so the truncations keep both coefficients",
						By(
							pIn,
							qIn,
							degrees,
							At(FormalTruncationAgrees, R, I, d, p, u),
							At(FormalTruncationAgrees, R, I, d, q, rest)))
				}))
			products := a.Have(
				"at m the two products agree, sums over the monomials below m term by term",
				"polynomial_algebra_mul(R, p, q, m) = "+
					"polynomial_algebra_mul(R, formal_truncation(R, I, d, p), formal_truncation(R, I, d, q), m)",
				Simp(Fwd(polynomial_algebra.PolynomialAlgebraMulDef)),
				By(
					termwise,
					finite_sum.ModuleSumCongruence.At(
						a.TermAs[Op[A]]("R.add"),
						a.TermAs[A]("R.zero"),
						a.TermAs[Set[monomial]]("{m₁:(num → num) | ∀x:num. m₁(x) ≤ m(x)}"),
						a.TermAs[Fun[monomial, A]]("λm₁:(num → num). p(m₁) * q(λx:num. m(x) - m₁(x))"),
						a.TermAs[Fun[monomial, A]](
							"λm₁:(num → num). "+
								"    formal_truncation(R, I, d, p, m₁) * formal_truncation(R, I, d, q, λx:num. m(x) - m₁(x))"))))
			a.Show(
				"up to degree d both truncations keep the coefficient of their product at m",
				By(
					low,
					products,
					product,
					truncatedProduct,
					At(
						FormalTruncationAgrees, R, I, d, a.TermAs[Fun[monomial, A]]("polynomial_algebra_mul(R, p, q)"), m),
					At(
						FormalTruncationAgrees,
						R,
						I,
						d,
						a.TermAs[Fun[monomial, A]](
							"polynomial_algebra_mul(R, formal_truncation(R, I, d, p), formal_truncation(R, I, d, q))"),
						m)))
		}),
})}

// FormalTruncationShift — multiplying by a variable of I raises degrees by
// one: the terms of degree at most d of the product are the variable times
// the terms of degree below d. At a monomial above the variable's, the
// monomial and the one below it are monomials of I together, their degrees
// one apart.
var FormalTruncationShift = formalTruncationShiftThm{family.Add(registry.ProofEntry{
	Name: "FormalTruncationShift",
	Key:  "prop_a231c4358cb25cbe",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). ∀I:set(num). ∀d i:num. ∀q:((num → num) → A).",
		Hypotheses: []string{
			"comm_ring_on(R)",
			"finite(I)",
			"i ∈ I",
			"q ∈ formal_series_ring(R, I).carrier",
		},
		Conclusion: "formal_truncation(R, " +
			"    I, " +
			"    d, " +
			"    polynomial_algebra_mul(R, polynomial_algebra_var(R, i), q)) = " +
			"polynomial_algebra_mul(R, polynomial_algebra_var(R, i), «lower»)",
		Abbrev: Abbrev{
			{Name: "lower", Text: "λu:(num → num). COND(Σ_{k∈I} u(k) < d, q(u), R.zero)"},
		},
	},
		func(
			a *Argument,
			R *Expr[RingOps[A]],
			I *Expr[Set[Nat]],
			d, i *Expr[Nat],
			q *Arrow[Fun[Nat, Nat], A],
			ring, finite, inI, qIn Fact,
		) {
			type monomial = Fun[Nat, Nat]
			qParts := a.Conjuncts(
				a.Simplified(qIn, Fwd(FormalSeriesRingDef)),
				"every coefficient of q lies in the carrier",
				"q vanishes off the monomials of I")
			lowerValues := a.Have(
				"the terms of q below degree d have their coefficients in the carrier",
				"∀u:(num → num). «lower»(u) ∈ R.carrier",
				By(qParts[0], comm_ring.ZeroIn.Read(ring)))
			degreeOne := a.Have(
				"the monomial of i has degree one over I",
				"Σ_{k∈I} monomial_var(i, k) = 1",
				By(inI, At(monomialVarDegree, I, i)))
			a.Do(
				Simp(
					Fwd(polynomial_algebra.PolynomialAlgebraVarDef),
					Fwd(polynomial_algebra.PolynomialAlgebraTermMul),
					Fwd(FormalTruncationDef),
					Fwd(comm_ring.OneIn.Read(ring)),
					Fwd(qParts[0]),
					Fwd(lowerValues)),
				Funext())
			n := a.FixAs[monomial]("n")
			above := a.Assuming(
				a.Term("finite_support(0, n) ∧ (∀x:num. monomial_var(i, x) ≤ n(x))"),
				"where n does not lie above the monomial of i both sides vanish",
				Given(func(b *Argument, notAbove Fact) {
					b.Show(
						"both are R.zero",
						By(notAbove))
				}))
			aboveParts := a.Conjuncts(
				above,
				"n is finitely supported",
				"n lies above the monomial of i")
			rest := a.TermAs[monomial]("λx:num. n(x) - monomial_var(i, x)")
			split := a.Have(
				"n has degree one more than n lowered at i",
				"Σ_{k∈I} n(k) = Σ_{k∈I} (n(k) - monomial_var(i, k)) + 1",
				ByArith(
					degreeOne,
					GroupPremises(
						finite, aboveParts[1], At(monomialDegreeSplit, I, n, a.TermAs[monomial]("monomial_var(i)")))))
			raise := a.Have(
				"n is n lowered at i, raised at i again",
				"(λx:num. (n(x) - monomial_var(i, x)) + monomial_var(i, x)) = n",
				Funext(),
				ByArith(aboveParts[1]))
			a.Cases(a.TermAs[Bool]("n ∈ monomials(I)"))
			a.When(
				"at a monomial n of I both sides keep q at n lowered at i exactly when n has degree at most d",
				func(b *Argument, monomialN Fact) {
					degrees := b.Have(
						"degree at most d for n is degree below d for n lowered at i",
						"Σ_{k∈I} n(k) ≤ d ⇔ Σ_{k∈I} (n(k) - monomial_var(i, k)) < d",
						ByArith(split))
					b.Show(
						"so both sides keep q at n lowered at i or both vanish, R.one being the unit",
						By(
							monomialN,
							degrees,
							aboveParts[0],
							aboveParts[1],
							qParts[0].At(rest),
							comm_ring.ZeroIn.Read(ring),
							comm_monoid.LeftIdentityOn.Read(comm_ring.MulMonoidOn.Read(ring))))
				})
			a.Otherwise(
				"off the monomials of I neither n nor n lowered at i is one, and both sides vanish",
				func(b *Argument, outside Fact) {
					restOutside := b.Have(
						"n lowered at i is no monomial of I, since raising it at i, a variable of I, gives n",
						"q(λx:num. n(x) - monomial_var(i, x)) = R.zero",
						By(
							outside,
							raise,
							qParts[1].At(rest),
							polynomial_algebra.MonomialVarIn.At(I, i),
							inI,
							polynomial_algebra.MonomialAddIn.At(I, rest, a.TermAs[monomial]("monomial_var(i)"))))
					b.Show(
						"so the right side is R.one times R.zero",
						By(
							outside,
							aboveParts[0],
							aboveParts[1],
							restOutside,
							comm_ring.OneIn.Read(ring),
							comm_ring.MulRightZeroOn.Read(ring)))
				})
		}),
})}
