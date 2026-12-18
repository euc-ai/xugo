// compose.go — substitution of formal series with zero constant term into
// a formal series in finitely many variables. Substituted into a
// polynomial, such series change no coefficient of degree at most d once
// the polynomial's terms past degree d are dropped, because each of them
// raises degrees; so the coefficient of the composite at a monomial m is
// read off the polynomial truncation at the degree of m, and the
// composite keeps sums, products and one, sends each variable to its
// series, and up to degree d depends only on the terms of degree at most d.

package formal_composition

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/function_module"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial_algebra"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial_algebra_evaluation"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/iterate/nat/nat_sum"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// seriesMulLocal — a series f vanishing at the monomials of degree zero
// multiplies two series agreeing below degree d into series agreeing up to
// degree d: below a monomial m of degree at most d, a monomial u where f is
// not zero has positive degree, and m − u then has degree below d.
var seriesMulLocal = seriesMulLocalThm{family.Add(registry.ProofEntry{
	Name: "seriesMulLocal",
	Key:  "prop_e706662b9a3b1870",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). ∀J:set(num). ∀d:num. ∀f F G:((num → num) → A). ∀m:(num → num).",
		Hypotheses: []string{
			"comm_ring_on(R)",
			"finite(J)",
			"∀u:(num → num). F(u) ∈ R.carrier",
			"∀u:(num → num). G(u) ∈ R.carrier",
			"∀u:(num → num). Σ_{j∈J} u(j) = 0 ⇒ f(u) = R.zero",
			"∀u:(num → num). Σ_{j∈J} u(j) < d ⇒ F(u) = G(u)",
			"Σ_{j∈J} m(j) ≤ d",
		},
		Conclusion: "polynomial_algebra_mul(R, f, F, m) = polynomial_algebra_mul(R, f, G, m)",
	},
		func(
			a *Argument,
			R *Expr[RingOps[A]],
			J *Expr[Set[Nat]],
			d *Expr[Nat],
			f, F, G *Arrow[Fun[Nat, Nat], A],
			m *Arrow[Nat, Nat],
			ring, finite, fValues, gValues, constantFree, agree, low Fact,
		) {
			type monomial = Fun[Nat, Nat]
			termwise := a.Have(
				"below m the two terms agree",
				Statement{
					Binders:    "∀u:(num → num).",
					Hypotheses: []string{"∀x:num. u(x) ≤ m(x)"},
					Conclusion: "f(u) * F(λx:num. m(x) - u(x)) = f(u) * G(λx:num. m(x) - u(x))",
				},
				Derive(func(b *Argument) {
					u := b.FixAs[monomial]("u")
					below := b.Assume()
					rest := b.TermAs[monomial]("λx:num. m(x) - u(x)")
					b.Cases(b.TermAs[Bool]("Σ_{j∈J} u(j) = 0"))
					b.When(
						"where u has degree zero f vanishes, and both terms are zero",
						func(c *Argument, zero Fact) {
							c.Show(
								"R.zero times a coefficient is R.zero",
								By(
									GroupPremises(zero, constantFree.At(u)),
									fValues.At(rest),
									gValues.At(rest),
									comm_ring.MulLeftZeroOn.Read(ring)))
						})
					b.Otherwise(
						"elsewhere m − u has degree below d, where F and G agree",
						func(c *Argument, positive Fact) {
							restLow := c.Have(
								"m − u has degree below d",
								"Σ_{j∈J} (m(j) - u(j)) < d",
								ByArith(positive, low, GroupPremises(finite, below, At(monomialDegreeSplit, J, m, u))))
							c.Show(
								"so the two terms agree",
								By(GroupPremises(restLow, agree.At(rest))))
						})
				}))
			a.Show(
				"so do the two sums over the monomials below m",
				Simp(Fwd(polynomial_algebra.PolynomialAlgebraMulDef)),
				By(
					termwise,
					finite_sum.ModuleSumCongruence.At(
						a.TermAs[Op[A]]("R.add"),
						a.TermAs[A]("R.zero"),
						a.TermAs[Set[monomial]]("{m₁:(num → num) | ∀x:num. m₁(x) ≤ m(x)}"),
						a.TermAs[Fun[monomial, A]]("λm₁:(num → num). f(m₁) * F(λx:num. m(x) - m₁(x))"),
						a.TermAs[Fun[monomial, A]]("λm₁:(num → num). f(m₁) * G(λx:num. m(x) - m₁(x))"))))
		}),
})}

// FormalSubstitutionTruncation — substituting series with zero constant
// term into a polynomial of I, the value has the same coefficients up to
// degree d as the value of the polynomial's terms of degree at most d. The
// polynomials with this property for every d hold the constants, which
// every truncation keeps, and sums, which truncation and evaluation keep;
// and the variable i times such a polynomial f is one: truncated at d it
// is the variable times the terms of f below d, and x(i), with no constant
// term, multiplies the values of f and of those terms, which agree below
// degree d, into series agreeing up to degree d.
var FormalSubstitutionTruncation = formalSubstitutionTruncationThm{family.Add(registry.ProofEntry{
	Name: "FormalSubstitutionTruncation",
	Key:  "prop_693a07f5c2a38674",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). " +
			"∀I J:set(num). " +
			"∀x:(num → (num → num) → A). " +
			"∀q:((num → num) → A). " +
			"∀d:num. " +
			"∀m:(num → num).",
		Hypotheses: []string{
			"comm_ring_on(R)",
			"finite(I)",
			"finite(J)",
			"∀i:num. i ∈ I ⇒ x(i) ∈ formal_series_ring(R, J).carrier ∧ x(i, λk:num. 0) = R.zero",
			"q ∈ polynomial_algebra(R, I)",
			"Σ_{j∈J} m(j) ≤ d",
		},
		Conclusion: "«eval»(q, m) = «eval»(formal_truncation(R, I, d, q), m)",
		Abbrev: Abbrev{
			{Name: "eval", Text: "polynomial_algebra_eval(R, " +
				"    formal_series_ring(R, J), " +
				"    polynomial_algebra_const(R), " +
				"    x)"},
			{Name: "agreeing", Text: "{f:((num → num) → A) | " +
				"    f ∈ polynomial_algebra(R, I) ∧ " +
				"    (∀e:num. ∀u:(num → num). " +
				"        Σ_{j∈J} u(j) ≤ e ⇒ «eval»(f, u) = «eval»(formal_truncation(R, I, e, f), u))}"},
		},
	},
		func(
			a *Argument,
			R *Expr[RingOps[A]],
			I, J *Expr[Set[Nat]],
			x *Arrow2[Nat, Fun[Nat, Nat], A],
			ring, finiteI, finiteJ, xs Fact,
		) {
			type monomial = Fun[Nat, Nat]
			type series = Fun[monomial, A]
			values := a.Have(
				"each x(i) is a series of J",
				"∀i:num. i ∈ I ⇒ x(i) ∈ formal_series_ring(R, J).carrier",
				By(xs))
			constantFree := a.Have(
				"each x(i) vanishes at the monomials of degree zero",
				"∀i:num. i ∈ I ⇒ ∀u:(num → num). Σ_{j∈J} u(j) = 0 ⇒ x(i, u) = R.zero",
				Derive(func(b *Argument) {
					i := b.FixAs[Nat]("i")
					inI := b.Assume()
					parts := b.Conjuncts(
						GroupPremises(inI, xs.At(i)),
						"x(i) is a series of J",
						"with no constant term")
					coefficients := b.Conjuncts(
						parts[0],
						"every coefficient of x(i) lies in the carrier",
						"x(i) vanishes off the monomials of J")
					u := b.FixAs[monomial]("u")
					zero := b.Assume()
					b.Cases(b.TermAs[Bool]("u ∈ monomials(J)"))
					b.When(
						"a monomial of J of degree zero is the monomial of the constants",
						func(c *Argument, inJ Fact) {
							constant := c.Have(
								"u is zero at every variable, of J or not",
								"u = (λk:num. 0)",
								Funext(),
								By(
									zero,
									inJ,
									GroupPremises(finiteJ, nat_sum.EqZero.At(J, u)),
									polynomial_algebra.MonomialSupport.At(J, u)))
							c.Show(
								"where x(i) has no constant term",
								By(Normalized, constant, parts[1]))
						})
					b.Otherwise(
						"off the monomials of J, x(i) vanishes",
						func(c *Argument, outJ Fact) {
							c.Show(
								"x(i) is a series of J",
								By(outJ, coefficients[1].At(u)))
						})
				}))
			constHom := a.Have(
				"the constants are a ring homomorphism into the series of J",
				"ring_homomorphism(R, formal_series_ring(R, J), polynomial_algebra_const(R))",
				By(ring, At(FormalSeriesConstHom, R, J)))
			seriesRing := a.TermAs[RingOps[Fun[Fun[Nat, Nat], A]]]("formal_series_ring(R, J)")
			constMap := a.TermAs[Fun[A, Fun[Fun[Nat, Nat], A]]]("polynomial_algebra_const(R)")
			coefficients := a.Have(
				"a polynomial of I evaluates to a series of J, its coefficients in the carrier",
				"∀f:((num → num) → A). f ∈ polynomial_algebra(R, I) ⇒ ∀u:(num → num). «eval»(f, u) ∈ R.carrier",
				Derive(func(b *Argument) {
					b.FixAs[series]("f")
					fIn := b.Assume()
					value := b.Have(
						"the value is a series of J",
						"«eval»(f) ∈ formal_series_ring(R, J).carrier",
						By(constHom, values, fIn, polynomial_algebra_evaluation.PolynomialAlgebraEvalIn))
					b.Show(
						"so its coefficients lie in the carrier",
						By(b.Simplified(value, Fwd(FormalSeriesMember))))
				}))
			evalAdd := a.Have(
				"evaluation keeps sums coefficient by coefficient",
				Statement{
					Binders: "∀f g:((num → num) → A). ∀u:(num → num).",
					Hypotheses: []string{
						"f ∈ polynomial_algebra(R, I)",
						"g ∈ polynomial_algebra(R, I)",
					},
					Conclusion: "«eval»(fun_add(R.add, f, g), u) = «eval»(f, u) + «eval»(g, u)",
				},
				Derive(func(b *Argument) {
					b.FixAs[series]("f")
					b.FixAs[series]("g")
					b.FixAs[monomial]("u")
					both := b.Conjuncts(
						b.Assume(),
						"f is a polynomial of I",
						"so is g")
					sum := b.Have(
						"the value of the sum is the sum of the values",
						"«eval»(fun_add(R.add, f, g)) = fun_add(R.add, «eval»(f), «eval»(g))",
						By(
							constHom,
							values,
							both[0],
							both[1],
							polynomial_algebra_evaluation.PolynomialAlgebraEvalAdd,
							FormalSeriesRingDef))
					b.Show(
						"read at u",
						By(sum, function_module.FunAddDef))
				}))
			evalVarMul := a.Have(
				"evaluation takes the variable i times a polynomial to x(i) times its value",
				Statement{
					Binders: "∀i:num. ∀f:((num → num) → A).",
					Hypotheses: []string{
						"i ∈ I",
						"f ∈ polynomial_algebra(R, I)",
					},
					Conclusion: "«eval»(polynomial_algebra_mul(R, polynomial_algebra_var(R, i), f)) = " +
						"polynomial_algebra_mul(R, x(i), «eval»(f))",
				},
				Derive(func(b *Argument) {
					i := b.FixAs[Nat]("i")
					f := b.FixAs[series]("f")
					parts := b.Conjuncts(
						b.Assume(),
						"i is a variable of I",
						"f is a polynomial of I")
					variable := b.Have(
						"the variable i is a polynomial of I",
						"polynomial_algebra_var(R, i) ∈ polynomial_algebra(R, I)",
						By(ring, parts[0], polynomial_algebra.PolynomialAlgebraVarIn))
					b.Show(
						"evaluation keeps products and sends the variable i to x(i)",
						By(
							constHom,
							values,
							variable,
							parts[1],
							GroupPremises(parts[0], values.At(i)),
							At(
								polynomial_algebra_evaluation.PolynomialAlgebraEvalMul,
								R,
								seriesRing,
								constMap,
								x,
								I,
								b.TermAs[series]("polynomial_algebra_var(R, i)"),
								f),
							At(polynomial_algebra_evaluation.PolynomialAlgebraEvalVar, R, seriesRing, constMap, x, i),
							At(FormalSeriesRingDef, R, J)))
				}))
			truncations := a.Have(
				"a truncation of a polynomial of I is one",
				Statement{
					Binders:    "∀e:num. ∀f:((num → num) → A).",
					Hypotheses: []string{"f ∈ polynomial_algebra(R, I)"},
					Conclusion: "formal_truncation(R, I, e, f) ∈ polynomial_algebra(R, I)",
				},
				By(ring, finiteI, FormalSeriesPolynomials, FormalTruncationPolynomial))
			polynomials := a.Have(
				"the polynomials of I are a ring",
				"comm_ring_on(polynomial_algebra_ring(R, I))",
				By(ring, polynomial_algebra.PolynomialAlgebraCommRingOn))
			constants := a.Have(
				"a constant of the carrier agrees with its truncations, which keep it",
				"∀c:A. c ∈ R.carrier ⇒ polynomial_algebra_const(R, c) ∈ «agreeing»",
				Derive(func(b *Argument) {
					c := b.FixAs[A]("c")
					cIn := b.Assume()
					kept := b.Have(
						"every truncation keeps the constant c",
						"∀e:num. "+
							"    formal_truncation(R, I, e, polynomial_algebra_const(R, c)) = polynomial_algebra_const(R, c)",
						By(finiteI, FormalTruncationConst))
					b.Show(
						"a constant is a polynomial of I, equal to each of its truncations",
						By(GroupPremises(ring, cIn, polynomial_algebra.PolynomialAlgebraConstIn.At(R, I, c)), kept))
				}))
			sums := a.Have(
				"a sum of agreeing polynomials agrees",
				"∀f g:((num → num) → A). f ∈ «agreeing» ∧ g ∈ «agreeing» ⇒ fun_add(R.add, f, g) ∈ «agreeing»",
				Derive(func(b *Argument) {
					f := b.FixAs[series]("f")
					g := b.FixAs[series]("g")
					both := b.Conjuncts(
						b.Assume(),
						"f agrees",
						"g agrees")
					fParts := b.Conjuncts(
						both[0],
						"f is a polynomial of I",
						"f agrees with its truncations")
					gParts := b.Conjuncts(
						both[1],
						"g is a polynomial of I",
						"g agrees with its truncations")
					sum := b.Have(
						"the sum is a polynomial of I",
						"fun_add(R.add, f, g) ∈ polynomial_algebra(R, I)",
						By(fParts[0], gParts[0], comm_ring.AddIn.Read(polynomials)))
					agrees := b.Have(
						"truncation and evaluation keep sums",
						Statement{
							Binders:    "∀e:num. ∀u:(num → num).",
							Hypotheses: []string{"Σ_{j∈J} u(j) ≤ e"},
							Conclusion: "«eval»(fun_add(R.add, f, g), u) = " +
								"«eval»(formal_truncation(R, I, e, fun_add(R.add, f, g)), u)",
						},
						Derive(func(c *Argument) {
							e := c.FixAs[Nat]("e")
							u := c.FixAs[monomial]("u")
							low := c.Assume()
							tf := c.TermAs[series]("formal_truncation(R, I, e, f)")
							tg := c.TermAs[series]("formal_truncation(R, I, e, g)")
							c.Show(
								"each summand agrees with its truncation at u",
								By(
									GroupPremises(low, fParts[1].At(e, u)),
									GroupPremises(low, gParts[1].At(e, u)),
									GroupPremises(fParts[0], gParts[0], evalAdd.At(f, g, u)),
									GroupPremises(
										GroupPremises(fParts[0], truncations.At(e, f)),
										GroupPremises(gParts[0], truncations.At(e, g)),
										evalAdd.At(tf, tg, u)),
									GroupPremises(ring, At(FormalTruncationAdd, R, I, e, f, g))))
						}))
					b.Show(
						"so the sum agrees",
						By(sum, agrees))
				}))
			products := a.Have(
				"the variable i times an agreeing polynomial agrees",
				Statement{
					Binders: "∀i:num. ∀f:((num → num) → A).",
					Hypotheses: []string{
						"i ∈ I",
						"f ∈ «agreeing»",
					},
					Conclusion: "polynomial_algebra_mul(R, polynomial_algebra_var(R, i), f) ∈ «agreeing»",
				},
				Derive(func(b *Argument) {
					i := b.FixAs[Nat]("i")
					f := b.FixAs[series]("f")
					given := b.Conjuncts(
						b.Assume(),
						"i is a variable of I",
						"f agrees")
					fParts := b.Conjuncts(
						given[1],
						"f is a polynomial of I",
						"f agrees with its truncations")
					product := b.Have(
						"the product is a polynomial of I",
						"polynomial_algebra_mul(R, polynomial_algebra_var(R, i), f) ∈ polynomial_algebra(R, I)",
						By(
							ring,
							given[0],
							fParts[0],
							polynomial_algebra.PolynomialAlgebraVarIn,
							polynomial_algebra.PolynomialAlgebraMulIn))
					fSeries := b.Conjuncts(
						b.Simplified(
							b.Have(
								"f is a series of I",
								"f ∈ formal_series_ring(R, I).carrier",
								By(fParts[0], FormalSeriesPolynomials)),
							Fwd(FormalSeriesRingDef)),
						"every coefficient of f lies in the carrier",
						"f vanishes off the monomials of I")
					agrees := b.Have(
						"the product agrees with its truncations",
						Statement{
							Binders:    "∀e:num. ∀u:(num → num).",
							Hypotheses: []string{"Σ_{j∈J} u(j) ≤ e"},
							Conclusion: "«eval»(polynomial_algebra_mul(R, polynomial_algebra_var(R, i), f), u) = " +
								"«eval»(formal_truncation(R, I, e, polynomial_algebra_mul(R, polynomial_algebra_var(R, i), f)), u)",
						},
						Derive(func(c *Argument) {
							e := c.FixAs[Nat]("e")
							u := c.FixAs[monomial]("u")
							low := c.Assume()
							lower := c.TermAs[series]("λv:(num → num). COND(Σ_{k∈I} v(k) < e, f(v), R.zero)")
							lowerPoly := c.Have(
								"so the terms of f below degree e are a polynomial of I",
								"(λv:(num → num). COND(Σ_{k∈I} v(k) < e, f(v), R.zero)) ∈ polynomial_algebra(R, I)",
								By(
									ring,
									fParts[0],
									At(
										polynomialRestriction, R, I, f, c.TermAs[Fun[monomial, Bool]]("λv:(num → num). Σ_{k∈I} v(k) < e"))))
							shift := c.Have(
								"truncating the product at e gives the variable times the terms of f below degree e",
								"formal_truncation(R, I, e, polynomial_algebra_mul(R, polynomial_algebra_var(R, i), f)) = "+
									"polynomial_algebra_mul(R, "+
									"    polynomial_algebra_var(R, i), "+
									"    λv:(num → num). COND(Σ_{k∈I} v(k) < e, f(v), R.zero))",
								By(ring, finiteI, given[0], fSeries[0], fSeries[1], At(FormalTruncationShift, R, I, e, i, f)))
							agreeBelow := c.Have(
								"below degree e the values of f and of its terms below degree e agree",
								Statement{
									Binders:    "∀w:(num → num).",
									Hypotheses: []string{"Σ_{j∈J} w(j) < e"},
									Conclusion: "«eval»(f, w) = «eval»(λv:(num → num). COND(Σ_{k∈I} v(k) < e, f(v), R.zero), w)",
								},
								Derive(func(g *Argument) {
									w := g.FixAs[monomial]("w")
									below := g.Assume()
									previous := g.Have(
										"those terms are f truncated at e − 1",
										"(λv:(num → num). COND(Σ_{k∈I} v(k) < e, f(v), R.zero)) = formal_truncation(R, I, e - 1, f)",
										Simp(Fwd(FormalTruncationDef)),
										Funext(),
										Derive(func(h *Argument) {
											v := h.FixAs[monomial]("v")
											degrees := h.Have(
												"below e is at most e − 1, e being positive",
												"Σ_{k∈I} v(k) < e ⇔ Σ_{k∈I} v(k) ≤ e - 1",
												ByArith(below))
											h.Show(
												"off the monomials of I, f vanishes",
												By(degrees, fSeries[1].At(v)))
										}))
									bound := g.Have(
										"w has degree at most e − 1",
										"Σ_{j∈J} w(j) ≤ e - 1",
										ByArith(below))
									g.Show(
										"f agrees with its truncation at e − 1 up to that degree",
										By(previous, GroupPremises(bound, fParts[1].At(c.TermAs[Nat]("e - 1"), w))))
								}))
							xi := c.TermAs[series]("x(i)")
							valueF := c.TermAs[series]("«eval»(f)")
							valueLower := c.TermAs[series]("«eval»(λv:(num → num). COND(Σ_{k∈I} v(k) < e, f(v), R.zero))")
							local := c.Have(
								"x(i), with no constant term, multiplies them into series agreeing up to degree e",
								"polynomial_algebra_mul(R, x(i), «eval»(f), u) = "+
									"polynomial_algebra_mul(R, x(i), «eval»(λv:(num → num). COND(Σ_{k∈I} v(k) < e, f(v), R.zero)), u)",
								By(
									ring,
									finiteJ,
									GroupPremises(fParts[0], coefficients.At(f)),
									GroupPremises(lowerPoly, coefficients.At(lower)),
									GroupPremises(given[0], constantFree.At(i)),
									agreeBelow,
									low,
									At(seriesMulLocal, R, J, e, xi, valueF, valueLower, u)))
							c.Show(
								"so the value of the product and of its truncation agree at u",
								By(
									local,
									shift,
									GroupPremises(given[0], fParts[0], evalVarMul.At(i, f)),
									GroupPremises(given[0], lowerPoly, evalVarMul.At(i, lower))))
						}))
					b.Show(
						"so the product agrees",
						By(product, agrees))
				}))
			agreeing := a.TermAs[Set[series]]("«agreeing»")
			all := a.Have(
				"so every polynomial of I agrees with its truncations",
				"polynomial_algebra(R, I) ⊆ «agreeing»",
				By(ring, constants, sums, products, polynomial_algebra.PolynomialInduction.At(R, I, agreeing)))
			a.Show(
				"and so does q",
				By(all, set_basic.SubsetDef, nat_order.LessEqRefl))
		}),
})}

// FormalComposeStable — the coefficient of a composite at a monomial m of
// degree at most d is read off the truncation at d as well as off the
// truncation at the degree of m, which is the truncation at d truncated
// again.
var FormalComposeStable = formalComposeStableThm{family.Add(registry.ProofEntry{
	Name: "FormalComposeStable",
	Key:  "prop_aa669f28813a4feb",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). " +
			"∀I J:set(num). " +
			"∀x:(num → (num → num) → A). " +
			"∀p:((num → num) → A). " +
			"∀d:num. " +
			"∀m:(num → num).",
		Hypotheses: []string{
			"comm_ring_on(R)",
			"finite(I)",
			"finite(J)",
			"∀i:num. i ∈ I ⇒ x(i) ∈ formal_series_ring(R, J).carrier ∧ x(i, λk:num. 0) = R.zero",
			"p ∈ formal_series_ring(R, I).carrier",
			"Σ_{j∈J} m(j) ≤ d",
		},
		Conclusion: "formal_compose(R, I, J, p, x, m) = «eval»(formal_truncation(R, I, d, p), m)",
		Abbrev: Abbrev{
			{Name: "eval", Text: "polynomial_algebra_eval(R, " +
				"    formal_series_ring(R, J), " +
				"    polynomial_algebra_const(R), " +
				"    x)"},
		},
	},
		func(
			a *Argument,
			R *Expr[RingOps[A]],
			I, J *Expr[Set[Nat]],
			x *Arrow2[Nat, Fun[Nat, Nat], A],
			p *Arrow[Fun[Nat, Nat], A],
			d *Expr[Nat],
			m *Arrow[Nat, Nat],
			ring, finiteI, finiteJ, xs, pIn, low Fact,
		) {
			type series = Fun[Fun[Nat, Nat], A]
			degree := a.TermAs[Nat]("Σ_{j∈J} m(j)")
			truncated := a.TermAs[series]("formal_truncation(R, I, d, p)")
			polynomial := a.Have(
				"the truncation of p at d is a polynomial of I",
				"formal_truncation(R, I, d, p) ∈ polynomial_algebra(R, I)",
				By(ring, finiteI, pIn, FormalTruncationPolynomial))
			a.Show(
				"the composite reads p truncated at the degree of m, the truncation at d truncated again",
				Simp(Fwd(FormalComposeDef)),
				By(
					GroupPremises(low, At(FormalTruncationTwice, R, I, d, degree, p)),
					GroupPremises(
						ring,
						finiteI,
						finiteJ,
						xs,
						polynomial,
						nat_order.LessEqRefl.At(degree),
						At(FormalSubstitutionTruncation, R, I, J, x, truncated, degree, m))))
		}),
})}

// FormalComposeVar — the variable i of I composes to x(i): at a monomial m
// the composite reads the truncation at one past the degree of m, which
// keeps the variable, and the variable evaluates to x(i).
var FormalComposeVar = formalComposeVarThm{family.Add(registry.ProofEntry{
	Name: "FormalComposeVar",
	Key:  "prop_6d515643a7e89390",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). ∀I J:set(num). ∀x:(num → (num → num) → A). ∀i:num.",
		Hypotheses: []string{
			"comm_ring_on(R)",
			"finite(I)",
			"finite(J)",
			"∀j:num. j ∈ I ⇒ x(j) ∈ formal_series_ring(R, J).carrier ∧ x(j, λk:num. 0) = R.zero",
			"i ∈ I",
		},
		Conclusion: "formal_compose(R, I, J, polynomial_algebra_var(R, i), x) = x(i)",
	},
		func(
			a *Argument,
			R *Expr[RingOps[A]],
			I, J *Expr[Set[Nat]],
			x *Arrow2[Nat, Fun[Nat, Nat], A],
			i *Expr[Nat],
			ring, finiteI, finiteJ, xs, inI Fact,
		) {
			type series = Fun[Fun[Nat, Nat], A]
			variable := a.TermAs[series]("polynomial_algebra_var(R, i)")
			variableSeries := a.Have(
				"the variable i is a polynomial of I, and so a series of I",
				"polynomial_algebra_var(R, i) ∈ formal_series_ring(R, I).carrier",
				By(ring, inI, polynomial_algebra.PolynomialAlgebraVarIn, FormalSeriesPolynomials))
			value := a.Have(
				"x(i) is a series of J",
				"x(i) ∈ formal_series_ring(R, J).carrier",
				By(inI, xs))
			evaluated := a.Have(
				"the variable i evaluates to x(i)",
				"polynomial_algebra_eval(R, "+
					"    formal_series_ring(R, J), "+
					"    polynomial_algebra_const(R), "+
					"    x, "+
					"    polynomial_algebra_var(R, i)) = "+
					"x(i)",
				By(
					ring,
					value,
					At(FormalSeriesConstHom, R, J),
					polynomial_algebra_evaluation.PolynomialAlgebraEvalVar))
			a.Do(Funext())
			m := a.FixAs[Fun[Nat, Nat]]("m")
			past := a.TermAs[Nat]("Σ_{j∈J} m(j) + 1")
			bounds := a.Have(
				"m has degree at most one past its own, a positive degree",
				"Σ_{j∈J} m(j) ≤ Σ_{j∈J} m(j) + 1 ∧ 1 ≤ Σ_{j∈J} m(j) + 1",
				ByArith())
			a.Show(
				"the truncation one past the degree of m keeps the variable, which evaluates to x(i)",
				By(
					GroupPremises(
						ring,
						finiteI,
						finiteJ,
						xs,
						variableSeries,
						bounds,
						At(FormalComposeStable, R, I, J, x, variable, past, m)),
					GroupPremises(inI, bounds, At(FormalTruncationVar, R, I, past, i)),
					evaluated))
		}),
})}

// FormalComposeTruncation — up to degree d the composite depends only on
// the terms of degree at most d: at a monomial of degree at most d both
// composites read p truncated at its degree.
var FormalComposeTruncation = formalComposeTruncationThm{family.Add(registry.ProofEntry{
	Name: "FormalComposeTruncation",
	Key:  "prop_74f5336fbba2cb95",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). " +
			"∀I J:set(num). " +
			"∀x:(num → (num → num) → A). " +
			"∀d:num. " +
			"∀p:((num → num) → A).",
		Conclusion: "formal_truncation(R, J, d, formal_compose(R, I, J, p, x)) = " +
			"formal_truncation(R, J, d, formal_compose(R, I, J, formal_truncation(R, I, d, p), x))",
	},
		func(
			a *Argument,
			R *Expr[RingOps[A]],
			I, J *Expr[Set[Nat]],
			x *Arrow2[Nat, Fun[Nat, Nat], A],
			d *Expr[Nat],
			p *Arrow[Fun[Nat, Nat], A],
		) {
			a.Do(Funext())
			a.FixAs[Fun[Nat, Nat]]("m")
			degree := a.TermAs[Nat]("Σ_{j∈J} m(j)")
			low := a.Assuming(
				a.Term("Σ_{j∈J} m(j) ≤ d"),
				"above degree d both truncations vanish",
				Given(func(b *Argument, high Fact) {
					b.Show(
						"m is past the degree both keep",
						Simp(Fwd(FormalTruncationDef)),
						By(high))
				}))
			kept := a.Have(
				"at m both composites read p truncated at the degree of m, at most d",
				"formal_compose(R, I, J, p, x, m) = formal_compose(R, I, J, formal_truncation(R, I, d, p), x, m)",
				Simp(Fwd(FormalComposeDef)),
				By(GroupPremises(low, At(FormalTruncationTwice, R, I, d, degree, p))))
			a.Show(
				"so the two truncations agree at m",
				By(kept, FormalTruncationDef))
		}),
})}

// FormalComposeHom — composition with series of zero constant term is a
// ring homomorphism from the series of I to the series of J: the composite
// at a monomial m is a coefficient of the value of a polynomial of I, a
// series of J; truncation and evaluation keep sums; and at m the composite
// of a product reads the product of the truncations at the degree of m,
// whose value is the product of the values, while below m the composites
// of the factors read those truncations too.
var FormalComposeHom = formalComposeHomThm{family.Add(registry.ProofEntry{
	Name: "FormalComposeHom",
	Key:  "prop_d90100f3d3d47c66",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). ∀I J:set(num). ∀x:(num → (num → num) → A).",
		Hypotheses: []string{
			"comm_ring_on(R)",
			"finite(I)",
			"finite(J)",
			"∀i:num. i ∈ I ⇒ x(i) ∈ formal_series_ring(R, J).carrier ∧ x(i, λk:num. 0) = R.zero",
		},
		Conclusion: "ring_homomorphism(formal_series_ring(R, I), " +
			"    formal_series_ring(R, J), " +
			"    λp:((num → num) → A). formal_compose(R, I, J, p, x))",
		Abbrev: Abbrev{
			{Name: "eval", Text: "polynomial_algebra_eval(R, " +
				"    formal_series_ring(R, J), " +
				"    polynomial_algebra_const(R), " +
				"    x)"},
		},
	},
		func(
			a *Argument,
			R *Expr[RingOps[A]],
			I, J *Expr[Set[Nat]],
			x *Arrow2[Nat, Fun[Nat, Nat], A],
			ring, finiteI, finiteJ, xs Fact,
		) {
			type monomial = Fun[Nat, Nat]
			type series = Fun[monomial, A]
			values := a.Have(
				"each x(i) is a series of J",
				"∀i:num. i ∈ I ⇒ x(i) ∈ formal_series_ring(R, J).carrier",
				By(xs))
			constHom := a.Have(
				"the constants are a ring homomorphism into the series of J",
				"ring_homomorphism(R, formal_series_ring(R, J), polynomial_algebra_const(R))",
				By(ring, At(FormalSeriesConstHom, R, J)))
			seriesRing := a.TermAs[RingOps[Fun[Fun[Nat, Nat], A]]]("formal_series_ring(R, J)")
			constMap := a.TermAs[Fun[A, Fun[Fun[Nat, Nat], A]]]("polynomial_algebra_const(R)")
			truncations := a.Have(
				"a truncation of a series of I is a polynomial of I",
				Statement{
					Binders:    "∀e:num. ∀p:((num → num) → A).",
					Hypotheses: []string{"p ∈ formal_series_ring(R, I).carrier"},
					Conclusion: "formal_truncation(R, I, e, p) ∈ polynomial_algebra(R, I)",
				},
				By(ring, finiteI, FormalTruncationPolynomial))
			into := a.Have(
				"composition takes series of I to series of J",
				Statement{
					Binders:    "∀p:((num → num) → A).",
					Hypotheses: []string{"p ∈ formal_series_ring(R, I).carrier"},
					Conclusion: "formal_compose(R, I, J, p, x) ∈ formal_series_ring(R, J).carrier",
				},
				Derive(func(b *Argument) {
					p := b.FixAs[series]("p")
					pIn := b.Assume()
					each := b.Have(
						"each truncation of p evaluates to a series of J",
						"∀e:num. "+
							"    (∀u:(num → num). «eval»(formal_truncation(R, I, e, p), u) ∈ R.carrier) ∧ "+
							"    (∀u:(num → num). u ∉ monomials(J) ⇒ «eval»(formal_truncation(R, I, e, p), u) = R.zero)",
						Derive(func(c *Argument) {
							e := c.FixAs[Nat]("e")
							value := c.Have(
								"the value of the truncation at e is a series of J",
								"«eval»(formal_truncation(R, I, e, p)) ∈ formal_series_ring(R, J).carrier",
								By(
									constHom,
									values,
									GroupPremises(pIn, truncations.At(e, p)),
									polynomial_algebra_evaluation.PolynomialAlgebraEvalIn))
							c.Show(
								"its coefficients lie in the carrier and vanish off the monomials of J",
								By(c.Simplified(value, Fwd(FormalSeriesMember))))
						}))
					b.Show(
						"at each monomial the composite is a coefficient of such a value",
						Simp(Fwd(FormalSeriesMember)),
						By(each, FormalComposeDef))
				}))
			adds := a.Have(
				"composition keeps sums",
				Statement{
					Binders: "∀p q:((num → num) → A).",
					Hypotheses: []string{
						"p ∈ formal_series_ring(R, I).carrier",
						"q ∈ formal_series_ring(R, I).carrier",
					},
					Conclusion: "formal_compose(R, I, J, fun_add(R.add, p, q), x) = " +
						"fun_add(R.add, formal_compose(R, I, J, p, x), formal_compose(R, I, J, q, x))",
				},
				Derive(func(b *Argument) {
					p := b.FixAs[series]("p")
					q := b.FixAs[series]("q")
					both := b.Conjuncts(
						b.Assume(),
						"p is a series of I",
						"so is q")
					b.Do(Funext())
					m := b.FixAs[monomial]("m")
					degree := b.TermAs[Nat]("Σ_{j∈J} m(j)")
					tp := b.TermAs[series]("formal_truncation(R, I, Σ_{j∈J} m(j), p)")
					tq := b.TermAs[series]("formal_truncation(R, I, Σ_{j∈J} m(j), q)")
					sum := b.Have(
						"the value of the sum of the truncations at the degree of m is the sum of their values",
						"«eval»(fun_add(R.add, "+
							"        formal_truncation(R, I, Σ_{j∈J} m(j), p), "+
							"        formal_truncation(R, I, Σ_{j∈J} m(j), q))) = "+
							"fun_add(R.add, "+
							"    «eval»(formal_truncation(R, I, Σ_{j∈J} m(j), p)), "+
							"    «eval»(formal_truncation(R, I, Σ_{j∈J} m(j), q)))",
						By(
							constHom,
							values,
							GroupPremises(both[0], truncations.At(degree, p)),
							GroupPremises(both[1], truncations.At(degree, q)),
							At(polynomial_algebra_evaluation.PolynomialAlgebraEvalAdd, R, seriesRing, constMap, x, I, tp, tq),
							At(FormalSeriesRingDef, R, J)))
					left := b.Have(
						"at m the composite of the sum reads the sum truncated at the degree of m",
						"formal_compose(R, I, J, fun_add(R.add, p, q), x, m) = "+
							"«eval»(formal_truncation(R, I, Σ_{j∈J} m(j), fun_add(R.add, p, q)), m)",
						Cite(FormalComposeDef))
					right := b.Have(
						"and the sum of the composites is the sum of their coefficients at m",
						"fun_add(R.add, formal_compose(R, I, J, p, x), formal_compose(R, I, J, q, x), m) = "+
							"«eval»(formal_truncation(R, I, Σ_{j∈J} m(j), p), m) + "+
							"«eval»(formal_truncation(R, I, Σ_{j∈J} m(j), q), m)",
						Simp(Fwd(function_module.FunAddDef), Fwd(FormalComposeDef)),
						Basic())
					b.Show(
						"truncation keeps sums, and so does evaluation",
						By(
							left,
							right,
							sum,
							At(
								function_module.FunAddDef,
								b.TermAs[Op[A]]("R.add"),
								b.TermAs[series]("«eval»(formal_truncation(R, I, Σ_{j∈J} m(j), p))"),
								b.TermAs[series]("«eval»(formal_truncation(R, I, Σ_{j∈J} m(j), q))"),
								m),
							GroupPremises(ring, At(FormalTruncationAdd, R, I, degree, p, q))))
				}))
			muls := a.Have(
				"composition keeps products",
				Statement{
					Binders: "∀p q:((num → num) → A).",
					Hypotheses: []string{
						"p ∈ formal_series_ring(R, I).carrier",
						"q ∈ formal_series_ring(R, I).carrier",
					},
					Conclusion: "formal_compose(R, I, J, polynomial_algebra_mul(R, p, q), x) = " +
						"polynomial_algebra_mul(R, formal_compose(R, I, J, p, x), formal_compose(R, I, J, q, x))",
				},
				Derive(func(b *Argument) {
					p := b.FixAs[series]("p")
					q := b.FixAs[series]("q")
					both := b.Conjuncts(
						b.Assume(),
						"p is a series of I",
						"so is q")
					b.Do(Funext())
					m := b.FixAs[monomial]("m")
					d := b.TermAs[Nat]("Σ_{j∈J} m(j)")
					tp := b.TermAs[series]("formal_truncation(R, I, Σ_{j∈J} m(j), p)")
					tq := b.TermAs[series]("formal_truncation(R, I, Σ_{j∈J} m(j), q)")
					product := b.TermAs[series](
						"polynomial_algebra_mul(R, " +
							"    formal_truncation(R, I, Σ_{j∈J} m(j), p), " +
							"    formal_truncation(R, I, Σ_{j∈J} m(j), q))")
					polynomials := b.Have(
						"the truncations of p and q at the degree of m are polynomials of I",
						"formal_truncation(R, I, Σ_{j∈J} m(j), p) ∈ polynomial_algebra(R, I) ∧ "+
							"formal_truncation(R, I, Σ_{j∈J} m(j), q) ∈ polynomial_algebra(R, I)",
						By(GroupPremises(both[0], truncations.At(d, p)), GroupPremises(both[1], truncations.At(d, q))))
					termwise := b.Have(
						"below m the composites of p and q read their truncations at the degree of m",
						Statement{
							Binders:    "∀u:(num → num).",
							Hypotheses: []string{"∀y:num. u(y) ≤ m(y)"},
							Conclusion: "formal_compose(R, I, J, p, x, u) * " +
								"formal_compose(R, I, J, q, x, λy:num. m(y) - u(y)) = " +
								"«eval»(formal_truncation(R, I, Σ_{j∈J} m(j), p), u) * " +
								"«eval»(formal_truncation(R, I, Σ_{j∈J} m(j), q), λy:num. m(y) - u(y))",
						},
						Derive(func(c *Argument) {
							u := c.FixAs[monomial]("u")
							below := c.Assume()
							rest := c.TermAs[monomial]("λy:num. m(y) - u(y)")
							degrees := c.Have(
								"u and m − u have degree at most that of m",
								"Σ_{j∈J} u(j) ≤ Σ_{j∈J} m(j) ∧ Σ_{j∈J} (m(j) - u(j)) ≤ Σ_{j∈J} m(j)",
								ByArith(GroupPremises(finiteJ, below, At(monomialDegreeSplit, J, m, u))))
							c.Show(
								"both composites are read off the truncations at the degree of m",
								By(
									GroupPremises(
										ring, finiteI, finiteJ, xs, both[0], degrees, At(FormalComposeStable, R, I, J, x, p, d, u)),
									GroupPremises(
										ring, finiteI, finiteJ, xs, both[1], degrees, At(FormalComposeStable, R, I, J, x, q, d, rest))))
						}))
					convolution := b.Have(
						"so the product of the composites at m is the product of those values at m",
						"polynomial_algebra_mul(R, formal_compose(R, I, J, p, x), formal_compose(R, I, J, q, x), m) = "+
							"polynomial_algebra_mul(R, "+
							"    «eval»(formal_truncation(R, I, Σ_{j∈J} m(j), p)), "+
							"    «eval»(formal_truncation(R, I, Σ_{j∈J} m(j), q)), "+
							"    m)",
						Simp(Fwd(polynomial_algebra.PolynomialAlgebraMulDef)),
						By(
							termwise,
							finite_sum.ModuleSumCongruence.At(
								b.TermAs[Op[A]]("R.add"),
								b.TermAs[A]("R.zero"),
								b.TermAs[Set[monomial]]("{m₁:(num → num) | ∀y:num. m₁(y) ≤ m(y)}"),
								b.TermAs[series](
									"λm₁:(num → num). "+
										"    formal_compose(R, I, J, p, x, m₁) * formal_compose(R, I, J, q, x, λy:num. m(y) - m₁(y))"),
								b.TermAs[series](
									"λm₁:(num → num). "+
										"    «eval»(formal_truncation(R, I, Σ_{j∈J} m(j), p), m₁) * "+
										"    «eval»(formal_truncation(R, I, Σ_{j∈J} m(j), q), λy:num. m(y) - m₁(y))"))))
					productPolynomial := b.Have(
						"the product of the truncations is a polynomial of I",
						"polynomial_algebra_mul(R, "+
							"    formal_truncation(R, I, Σ_{j∈J} m(j), p), "+
							"    formal_truncation(R, I, Σ_{j∈J} m(j), q)) ∈ "+
							"polynomial_algebra(R, I)",
						By(ring, polynomials, At(polynomial_algebra.PolynomialAlgebraMulIn, R, I, tp, tq)))
					evalMul := b.Have(
						"evaluation keeps that product",
						"«eval»(polynomial_algebra_mul(R, "+
							"        formal_truncation(R, I, Σ_{j∈J} m(j), p), "+
							"        formal_truncation(R, I, Σ_{j∈J} m(j), q))) = "+
							"polynomial_algebra_mul(R, "+
							"    «eval»(formal_truncation(R, I, Σ_{j∈J} m(j), p)), "+
							"    «eval»(formal_truncation(R, I, Σ_{j∈J} m(j), q)))",
						By(
							constHom,
							values,
							polynomials,
							At(polynomial_algebra_evaluation.PolynomialAlgebraEvalMul, R, seriesRing, constMap, x, I, tp, tq),
							At(FormalSeriesRingDef, R, J)))
					agree := b.Have(
						"up to the degree of m the product of the truncations agrees with its truncation",
						"«eval»(polynomial_algebra_mul(R, "+
							"        formal_truncation(R, I, Σ_{j∈J} m(j), p), "+
							"        formal_truncation(R, I, Σ_{j∈J} m(j), q)), "+
							"    m) = "+
							"«eval»(formal_truncation(R, "+
							"        I, "+
							"        Σ_{j∈J} m(j), "+
							"        polynomial_algebra_mul(R, "+
							"            formal_truncation(R, I, Σ_{j∈J} m(j), p), "+
							"            formal_truncation(R, I, Σ_{j∈J} m(j), q))), "+
							"    m)",
						By(
							GroupPremises(
								ring,
								finiteI,
								finiteJ,
								xs,
								productPolynomial,
								nat_order.LessEqRefl.At(d),
								At(FormalSubstitutionTruncation, R, I, J, x, product, d, m))))
					truncatedProduct := b.Have(
						"which is the truncation of the product of p and q",
						"formal_truncation(R, I, Σ_{j∈J} m(j), polynomial_algebra_mul(R, p, q)) = "+
							"formal_truncation(R, "+
							"    I, "+
							"    Σ_{j∈J} m(j), "+
							"    polynomial_algebra_mul(R, "+
							"        formal_truncation(R, I, Σ_{j∈J} m(j), p), "+
							"        formal_truncation(R, I, Σ_{j∈J} m(j), q)))",
						By(GroupPremises(ring, finiteI, both[0], both[1], At(FormalTruncationMul, R, I, d, p, q))))
					stable := b.Have(
						"at m the composite of the product reads the product truncated at the degree of m",
						"formal_compose(R, I, J, polynomial_algebra_mul(R, p, q), x, m) = "+
							"«eval»(formal_truncation(R, I, Σ_{j∈J} m(j), polynomial_algebra_mul(R, p, q)), m)",
						By(
							GroupPremises(
								ring,
								finiteI,
								finiteJ,
								xs,
								GroupPremises(ring, both[0], both[1], At(FormalSeriesMulIn, R, I, p, q)),
								nat_order.LessEqRefl.At(d),
								At(FormalComposeStable, R, I, J, x, b.TermAs[series]("polynomial_algebra_mul(R, p, q)"), d, m))))
					b.Show(
						"so at m the composite of the product reads the product of the composites",
						By(stable, truncatedProduct, agree, evalMul, convolution))
				}))
			one := a.Have(
				"composition keeps one",
				"formal_compose(R, I, J, polynomial_algebra_one(R), x) = polynomial_algebra_one(R)",
				Derive(func(b *Argument) {
					constant := b.Have(
						"the one polynomial is the constant R.one",
						"polynomial_algebra_one⟨D:num⟩(R) = polynomial_algebra_const(R, R.one)",
						Simp(
							Fwd(polynomial_algebra.PolynomialAlgebraOneDef),
							Fwd(polynomial_algebra.PolynomialAlgebraConstDef)),
						Basic())
					evaluated := b.Have(
						"which evaluates to itself",
						"«eval»(polynomial_algebra_const(R, R.one)) = polynomial_algebra_const(R, R.one)",
						By(constHom, comm_ring.OneIn.Read(ring), polynomial_algebra_evaluation.PolynomialAlgebraEvalConst))
					b.Do(Funext())
					b.FixAs[monomial]("m")
					left := b.Have(
						"at m the composite of one reads one truncated at the degree of m",
						"formal_compose(R, I, J, polynomial_algebra_one(R), x, m) = "+
							"«eval»(formal_truncation(R, I, Σ_{j∈J} m(j), polynomial_algebra_one(R)), m)",
						Cite(FormalComposeDef))
					b.Show(
						"every truncation keeps the constant R.one",
						By(
							left,
							constant,
							evaluated,
							GroupPremises(
								finiteI,
								At(FormalTruncationConst, R, I, b.TermAs[Nat]("Σ_{j∈J} m(j)"), b.TermAs[A]("R.one")))))
				}))
			a.Show(
				"both rings are commutative, and composition takes series to series keeping sums, products and one",
				By(
					ring_homomorphism.RingHomomorphism.At(
						a.TermAs[RingOps[series]]("formal_series_ring(R, I)"),
						a.TermAs[RingOps[series]]("formal_series_ring(R, J)"),
						a.TermAs[Fun[series, series]]("λp:((num → num) → A). formal_compose(R, I, J, p, x)")),
					GroupPremises(ring, At(FormalSeriesCommRingOn, R, I)),
					GroupPremises(ring, At(FormalSeriesCommRingOn, R, J)),
					into,
					adds,
					muls,
					one,
					FormalSeriesRingDef))
		}),
})}
