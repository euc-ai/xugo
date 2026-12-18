// one_variable.go — series in the one variable 0 as real sequences: a
// sequence a is lifted to the series whose coefficient at the monomial
// X₀ʲ is a(j), and the product of two lifts is the lift of the convolution.

package formal_composition

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/free_module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/function_module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial_algebra"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial_algebra_evaluation"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/iterate/nat/nat_sum"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/real/real_ring"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_space"
	"github.com/euc-ai/xugo/library/registry"
)

// monomialOfOneVariable — a monomial in the variable 0 alone is X₀ʲ, j its
// exponent at 0: its support lies in {0}, so it vanishes off 0; and X₀ʲ has
// the finite support {0} or none.
var monomialOfOneVariable = monomialOfOneVariableThm{family.Add(registry.ProofEntry{
	Name: "monomialOfOneVariable",
	Key:  "prop_39abda5ccfa5279e",
	Build: family.Theorem("∀m:(num → num). ∀j:num. "+
		"    m ∈ monomials({0}) ∧ m(0) = j ⇔ m = (λy:num. COND(y = 0, j, 0))",
		func(a *Argument, m *Arrow[Nat, Nat], j *Expr[Nat]) {
			a.Iff()
			a.Forward(
				"a monomial in the variable 0 vanishes off 0",
				func(b *Argument, monomial Fact) {
					b.Show(
						"so it is X₀ʲ",
						By(monomial, polynomial_algebra.MonomialSupport, set_basic.InSing))
				})
			a.Backward(
				"X₀ʲ has its support in {0} and exponent j at 0",
				func(b *Argument, power Fact) {
					support := b.Have(
						"its support lies in {0}",
						"fun_support(0, m) ⊆ {0}",
						BySets(power, functions.FunSupportDef.At(b.TermAs[Nat]("0"), m)))
					finite := b.Have(
						"so it is finite",
						"finite(fun_support(0, m))",
						By(
							support,
							finite_set.FiniteSing.At(b.TermAs[Nat]("0")),
							finite_set.FiniteSubset.At(b.TermAs[Set[Nat]]("fun_support(0, m)"), b.TermAs[Set[Nat]]("{0}"))))
					b.Show(
						"so it is a monomial in the variable 0",
						By(support, finite, power, polynomial_algebra.MonomialsMember.At(b.TermAs[Set[Nat]]("{0}"), m)))
				})
		}),
})}

// liftMul — the product of the lifts of two sequences is the lift of their
// convolution. At X₀ᵏ the monomials below are the X₀ⁱ, i ≤ k, and the
// product's coefficient there is Σ p(i)·q(k − i); at a monomial with a
// second variable each pair of complementary monomials has one factor off
// the variable 0, where its lift vanishes.
var liftMul = liftMulThm{family.Add(registry.ProofEntry{
	Name: "liftMul",
	Key:  "prop_a949d6a93d70af35",
	Build: family.Theorem(
		"∀p q:(num → real). "+
			"    polynomial_algebra_mul(real_ring, rational_series_lift(p), rational_series_lift(q)) = "+
			"    rational_series_lift(polynomial_mul(real_add, &0, real_mul, p, q))",
		func(a *Argument, p, q *Arrow[Nat, Real]) {
			liftP := a.TermAs[Fun[Fun[Nat, Nat], Real]]("rational_series_lift(p)")
			liftQ := a.TermAs[Fun[Fun[Nat, Nat], Real]]("rational_series_lift(q)")
			realRing := a.TermAs[RingOps[Real]]("real_ring")
			onPowers := a.Have(
				"at X₀ᵏ the coefficient is the convolution Σ p(i)·q(k − i)",
				"∀k:num. "+
					"    polynomial_algebra_mul(real_ring, "+
					"        rational_series_lift(p), "+
					"        rational_series_lift(q), "+
					"        λy:num. COND(y = 0, k, 0)) = "+
					"    polynomial_mul(real_add, &0, real_mul, p, q, k)",
				Derive(func(b *Argument) {
					k := b.FixAs[Nat]("k")
					power := b.TermAs[Fun[Nat, Nat]]("λy:num. COND(y = 0, k, 0)")
					powers := b.TermAs[Fun[Nat, Fun[Nat, Nat]]]("λi:num. λy:num. COND(y = 0, i, 0)")
					upToK := b.TermAs[Set[Nat]]("{i:num | i ≤ k}")
					isPower := b.Have(
						"X₀ᵏ is a monomial in the variable 0",
						"(λy:num. COND(y = 0, k, 0)) ∈ monomials({0})",
						By(monomialOfOneVariable.At(power, k)))
					finiteSupport := b.Have(
						"with finite support",
						"finite_support(0, λy:num. COND(y = 0, k, 0))",
						By(
							isPower,
							polynomial_algebra.MonomialSupport.At(b.TermAs[Set[Nat]]("{0}"), power),
							function_module.FiniteSupportDef.At(b.TermAs[Nat]("0"), power)))
					below := b.Have(
						"the monomials below X₀ᵏ are the X₀ⁱ with i ≤ k",
						"{u:num → num | ∀x:num. u(x) ≤ COND(x = 0, k, 0)} = "+
							"image(λi:num. λy:num. COND(y = 0, i, 0), {i:num | i ≤ k})",
						Simp(Fwd(set_basic.Extension)),
						Derive(func(c *Argument) {
							c.FixAs[Fun[Nat, Nat]]("u")
							c.Iff()
							c.Forward(
								"below X₀ᵏ, u vanishes off 0, so it is X₀ⁱ for i = u(0) ≤ k",
								func(d *Argument, isBelow Fact) {
									bounds := d.Have(
										"u is bounded by X₀ᵏ",
										"∀x:num. u(x) ≤ COND(x = 0, k, 0)",
										BySets(isBelow))
									d.Do(Simp(Fwd(set_basic.InImage)))
									d.Take(d.TermAs[Nat]("u(0)"))
									shape := d.Have(
										"u is X₀ to the power u(0)",
										"u = (λy:num. COND(y = 0, u(0), 0))",
										Funext(),
										Derive(func(e *Argument) {
											y := e.FixAs[Nat]("y")
											e.Cases(e.TermAs[Bool]("y = 0"))
											e.When(
												"at 0 it is u(0)",
												func(f *Argument, atZero Fact) {
													f.Show(
														"both sides are u(0)",
														ByArith(atZero))
												})
											e.Otherwise(
												"off 0 the bound is 0",
												func(f *Argument, offZero Fact) {
													f.Show(
														"so u vanishes there",
														ByArith(offZero, bounds.At(y)))
												})
										}))
									d.Show(
										"and u(0) ≤ k",
										ByArith(shape, bounds.At(d.TermAs[Nat]("0"))))
								})
							c.Backward(
								"X₀ⁱ with i ≤ k lies below X₀ᵏ",
								func(d *Argument, inImage Fact) {
									_, image := d.UnpackAs[Nat](d.Simplified(inImage, Fwd(set_basic.InImage)), "i")
									parts := d.Conjuncts(
										image,
										"u is X₀ⁱ",
										"i ≤ k")
									d.Do(parts[0].Rw())
									bounded := d.Have(
										"X₀ⁱ is bounded by X₀ᵏ exponent by exponent",
										"∀x:num. COND(x = 0, i, 0) ≤ COND(x = 0, k, 0)",
										Derive(func(e *Argument) {
											e.FixAs[Nat]("x")
											e.Show(
												"at 0 it is i ≤ k",
												ByArith(parts[1]))
										}))
									d.Show(
										"so it lies below",
										BySets(bounded))
								})
						}))
					distinct := b.Have(
						"distinct exponents give distinct monomials",
						"injective_on({i:num | i ≤ k}, λi:num. λy:num. COND(y = 0, i, 0))",
						By(functions.InjectiveOnDef.At(upToK, powers)))
					terms := b.TermAs[Fun[Fun[Nat, Nat], Real]](
						"λu:num → num. " +
							"    rational_series_lift(p, u) * rational_series_lift(q, λx:num. COND(x = 0, k, 0) - u(x))")
					termwise := b.Have(
						"the pair X₀ⁱ, X₀ᵏ⁻ⁱ contributes p(i)·q(k − i)",
						Statement{
							Binders:    "∀i:num.",
							Hypotheses: []string{"i ∈ {i:num | i ≤ k}"},
							Conclusion: "rational_series_lift(p, λy:num. COND(y = 0, i, 0)) * " +
								"rational_series_lift(q, λx:num. COND(x = 0, k, 0) - COND(x = 0, i, 0)) = " +
								"p(i) * q(k - i)",
						},
						Derive(func(c *Argument) {
							i := c.FixAs[Nat]("i")
							inRange := c.Assume()
							complement := c.Have(
								"the complementary monomial is X₀ᵏ⁻ⁱ",
								"(λx:num. COND(x = 0, k, 0) - COND(x = 0, i, 0)) = (λy:num. COND(y = 0, k - i, 0))",
								Funext(),
								ByArith(inRange))
							c.Show(
								"both are monomials in the variable 0",
								By(
									complement,
									monomialOfOneVariable.At(c.TermAs[Fun[Nat, Nat]]("λy:num. COND(y = 0, i, 0)"), i),
									At(monomialOfOneVariable,
										c.TermAs[Fun[Nat, Nat]]("λy:num. COND(y = 0, k - i, 0)"),
										c.TermAs[Nat]("k - i")),
									RationalSeriesLiftDef.At(p, c.TermAs[Fun[Nat, Nat]]("λy:num. COND(y = 0, i, 0)")),
									RationalSeriesLiftDef.At(q, c.TermAs[Fun[Nat, Nat]]("λy:num. COND(y = 0, k - i, 0)"))))
						}))
					convolution := b.TermAs[Fun[Nat, Real]]("λi:num. p(i) * q(k - i)")
					monomialsBelow := b.TermAs[Set[Fun[Nat, Nat]]](
						"image(λi:num. λy:num. COND(y = 0, i, 0), {i:num | i ≤ k})")
					coefficient := b.Have(
						"the product's coefficient at X₀ᵏ is a sum over the monomials below it",
						"polynomial_algebra_mul(real_ring, "+
							"    rational_series_lift(p), "+
							"    rational_series_lift(q), "+
							"    λy:num. COND(y = 0, k, 0)) = "+
							"real_sum(image(λi:num. λy:num. COND(y = 0, i, 0), {i:num | i ≤ k}), "+
							"    λu:num → num. "+
							"        rational_series_lift(p, u) * rational_series_lift(q, λx:num. COND(x = 0, k, 0) - u(x)))",
						By(
							finiteSupport,
							below,
							num_segment.FiniteBelow.At(k),
							finite_set.FiniteImage.At(powers, upToK),
							polynomial_algebra.PolynomialAlgebraMulDef.At(realRing, liftP, liftQ, power),
							real_sum.RealModuleSum.At(terms, monomialsBelow)))
					reindexed := b.Have(
						"indexed by the exponent i ≤ k",
						"real_sum(image(λi:num. λy:num. COND(y = 0, i, 0), {i:num | i ≤ k}), "+
							"    λu:num → num. "+
							"        rational_series_lift(p, u) * "+
							"        rational_series_lift(q, λx:num. COND(x = 0, k, 0) - u(x))) = "+
							"Σ_{i∈{i:num | i ≤ k}} rational_series_lift(p, λy:num. COND(y = 0, i, 0)) * "+
							"rational_series_lift(q, λx:num. COND(x = 0, k, 0) - COND(x = 0, i, 0))",
						By(distinct, real_sum.Image.At(upToK, powers, terms), functions.ComposeApply.At(terms, powers)))
					b.Show(
						"which is the convolution at k",
						By(
							coefficient,
							reindexed,
							termwise,
							real_sum.Congruence.At(
								upToK,
								b.TermAs[Fun[Nat, Real]](
									"λi:num. "+
										"    rational_series_lift(p, λy:num. COND(y = 0, i, 0)) * "+
										"    rational_series_lift(q, λx:num. COND(x = 0, k, 0) - COND(x = 0, i, 0))"),
								convolution),
							num_segment.FiniteBelow.At(k),
							real_sum.RealModuleSum.At(convolution, upToK),
							polynomial.PolynomialMulDef.At(
								b.TermAs[Fun2[Real, Real, Real]]("real_add"),
								b.TermAs[Real]("&0"),
								b.TermAs[Fun2[Real, Real, Real]]("real_mul"),
								p,
								q,
								k)))
				}))
			offPowers := a.Have(
				"off the monomials in the variable 0 the coefficient is 0",
				Statement{
					Binders:    "∀m:(num → num).",
					Hypotheses: []string{"m ∉ monomials({0})"},
					Conclusion: "polynomial_algebra_mul(real_ring, " +
						"    rational_series_lift(p), " +
						"    rational_series_lift(q), " +
						"    m) = " +
						"&0",
				},
				Derive(func(b *Argument) {
					m := b.FixAs[Fun[Nat, Nat]]("m")
					outside := b.Assume()
					product := b.Have(
						"the product's coefficient at m",
						"polynomial_algebra_mul(real_ring, rational_series_lift(p), rational_series_lift(q), m) = "+
							"COND(finite_support(0, m), "+
							"    module_sum(real_add, "+
							"        &0, "+
							"        {u:num → num | ∀x:num. u(x) ≤ m(x)}, "+
							"        λu:num → num. "+
							"            rational_series_lift(p, u) * rational_series_lift(q, λx:num. m(x) - u(x))), "+
							"    &0)",
						By(polynomial_algebra.PolynomialAlgebraMulDef.At(realRing, liftP, liftQ, m)))
					b.Cases(b.TermAs[Bool]("finite_support(0, m)"))
					b.When(
						"m has a second variable, which every pair of complementary monomials splits",
						func(c *Argument, finiteSupport Fact) {
							_, second := c.ObtainAs[Nat](
								"m has an exponent off the variable 0",
								"∃k:num. m(k) ≠ 0 ∧ k ≠ 0",
								BySets(
									outside,
									finiteSupport,
									polynomial_algebra.MonomialsMember.At(c.TermAs[Set[Nat]]("{0}"), m),
									function_module.FiniteSupportDef.At(c.TermAs[Nat]("0"), m),
									functions.FunSupportDef.At(c.TermAs[Nat]("0"), m)))
							terms := c.TermAs[Fun[Fun[Nat, Nat], Real]](
								"λu:num → num. rational_series_lift(p, u) * rational_series_lift(q, λx:num. m(x) - u(x))")
							boxBelow := c.TermAs[Set[Fun[Nat, Nat]]]("{u:num → num | ∀x:num. u(x) ≤ m(x)}")
							vanish := c.Have(
								"each pair has a factor off the variable 0",
								Statement{
									Binders:    "∀u:(num → num).",
									Hypotheses: []string{"u ∈ {u:num → num | ∀x:num. u(x) ≤ m(x)}"},
									Conclusion: "rational_series_lift(p, u) * rational_series_lift(q, λx:num. m(x) - u(x)) = &0",
								},
								Derive(func(d *Argument) {
									u := d.FixAs[Fun[Nat, Nat]]("u")
									d.Assume()
									d.Cases(d.TermAs[Bool]("u ∈ monomials({0})"))
									d.When(
										"u lives on 0, so its complement keeps the exponent at k",
										func(e *Argument, onZero Fact) {
											offK := e.Have(
												"u vanishes at k, which is not 0",
												"u(k) = 0",
												By(
													onZero,
													second,
													polynomial_algebra.MonomialSupport.At(e.TermAs[Set[Nat]]("{0}"), u),
													set_basic.InSing))
											kept := e.Have(
												"so the complement keeps m's exponent at k",
												"m(k) - u(k) ≠ 0",
												ByArith(offK, second))
											complement := e.Have(
												"the complement is no monomial in the variable 0",
												"(λx:num. m(x) - u(x)) ∉ monomials({0})",
												By(
													kept,
													second,
													polynomial_algebra.MonomialSupport.At(
														e.TermAs[Set[Nat]]("{0}"),
														e.TermAs[Fun[Nat, Nat]]("λx:num. m(x) - u(x)")),
													set_basic.InSing))
											e.Show(
												"where the lift of q vanishes",
												ByArith(complement, RationalSeriesLiftDef.At(q, e.TermAs[Fun[Nat, Nat]]("λx:num. m(x) - u(x)"))))
										})
									d.Otherwise(
										"u is itself off the variable 0",
										func(e *Argument, offZero Fact) {
											e.Show(
												"where the lift of p vanishes",
												ByArith(offZero, RationalSeriesLiftDef.At(p, u)))
										})
								}))
							c.Show(
								"so the coefficient, a finite sum of zeros, is 0",
								By(
									product,
									finiteSupport,
									vanish,
									polynomial_algebra.MonomialsBelowFinite.At(m),
									real_sum.RealModuleSum.At(terms, boxBelow),
									real_sum.EqZero.At(boxBelow, terms)))
						})
					b.Otherwise(
						"m has no finite support",
						func(c *Argument, infinite Fact) {
							c.Show(
								"so the coefficient is 0 by definition",
								By(product, infinite))
						})
				}))
			a.Do(Funext())
			m := a.FixAs[Fun[Nat, Nat]]("m")
			a.Cases(a.TermAs[Bool]("m ∈ monomials({0})"))
			a.When(
				"at X₀ᵏ both sides are the convolution at k",
				func(b *Argument, isPower Fact) {
					b.Show(
						"m is X₀ to the power m(0)",
						By(
							isPower,
							onPowers.At(b.TermAs[Nat]("m(0)")),
							monomialOfOneVariable.At(m, b.TermAs[Nat]("m(0)")),
							RationalSeriesLiftDef.At(
								b.TermAs[Fun[Nat, Real]]("polynomial_mul(real_add, &0, real_mul, p, q)"), m)))
				})
			a.Otherwise(
				"elsewhere both sides are 0",
				func(b *Argument, notPower Fact) {
					b.Show(
						"the lift vanishes off the monomials in 0",
						By(
							notPower,
							offPowers.At(m),
							RationalSeriesLiftDef.At(
								b.TermAs[Fun[Nat, Real]]("polynomial_mul(real_add, &0, real_mul, p, q)"), m)))
				})
		}),
})}

// liftIn — the lift of a sequence valued in a subring S of ℝ is a series over
// S in the variable 0: its coefficients are values of the sequence or 0, and it
// vanishes off the monomials in 0.
var liftIn = liftInThm{family.Add(registry.ProofEntry{
	Name: "liftIn",
	Key:  "prop_84152342da0bd723",
	Build: family.Theorem(Statement{
		Binders:    "∀S:set(real). ∀p:(num → real).",
		Hypotheses: []string{"comm_ring_on(restrict_ring(real_ring, S))", "∀n:num. p(n) ∈ S"},
		Conclusion: "rational_series_lift(p) ∈ " +
			"formal_series_ring(restrict_ring(real_ring, S), {0}).carrier",
	},
		func(a *Argument, S *Expr[Set[Real]], p *Arrow[Nat, Real], ring, values Fact) {
			a.Show(
				"its coefficients are values of p or 0, and it vanishes off the monomials in 0",
				By(
					values,
					comm_ring.ZeroIn.Read(ring),
					FormalSeriesMember.At(
						a.TermAs[RingOps[Real]]("restrict_ring(real_ring, S)"),
						a.TermAs[Set[Nat]]("{0}"),
						a.TermAs[Fun[Fun[Nat, Nat], Real]]("rational_series_lift(p)")),
					RationalSeriesLiftDef,
					module_record.RestrictRingDef,
					real_ring.RealRingDef))
		}),
})}

// liftAdd — the sum of the lifts of two sequences is the lift of their sum,
// coefficient by coefficient.
var liftAdd = liftAddThm{family.Add(registry.ProofEntry{
	Name: "liftAdd",
	Key:  "prop_697b3949c1310a10",
	Build: family.Theorem(
		"∀p q:(num → real). "+
			"    fun_add(real_add, rational_series_lift(p), rational_series_lift(q)) = "+
			"    rational_series_lift(λn:num. p(n) + q(n))",
		func(a *Argument, p, q *Arrow[Nat, Real]) {
			a.Do(Funext())
			m := a.FixAs[Fun[Nat, Nat]]("m")
			a.Show(
				"both sides are p(m(0)) + q(m(0)) at a monomial in 0 and 0 elsewhere",
				ByArith(
					function_module.FunAddDef,
					RationalSeriesLiftDef.At(p, m),
					RationalSeriesLiftDef.At(q, m),
					RationalSeriesLiftDef.At(a.TermAs[Fun[Nat, Real]]("λn:num. p(n) + q(n)"), m)))
		}),
})}

// liftScale — multiplying the lift of a sequence by the constant c multiplies
// each coefficient by c: the constant is the term c·X⁰, which keeps the
// coefficients at the finitely supported monomials and scales them by c.
var liftScale = liftScaleThm{family.Add(registry.ProofEntry{
	Name: "liftScale",
	Key:  "prop_6cdee588242b8f65",
	Build: family.Theorem(
		"∀c:real. ∀p:(num → real). "+
			"    polynomial_algebra_mul(real_ring, "+
			"        polynomial_algebra_const(real_ring, c), "+
			"        rational_series_lift(p)) = "+
			"    rational_series_lift(λn:num. c * p(n))",
		func(a *Argument, c *Expr[Real], p *Arrow[Nat, Real]) {
			realRing := a.TermAs[RingOps[Real]]("real_ring")
			term := a.Have(
				"the constant c is the term c·X⁰, which scales the "+
					"coefficients at the finitely supported monomials",
				"polynomial_algebra_mul(real_ring, "+
					"    polynomial_algebra_const(real_ring, c), "+
					"    rational_series_lift(p)) = "+
					"λm:num → num. "+
					"    COND(finite_support(0, m) ∧ (∀x:num. 0 ≤ m(x)), "+
					"        c * rational_series_lift(p, λx:num. m(x) - 0), "+
					"        &0)",
				By(
					real_ring.CommRingOn,
					real_ring.RealRingDef,
					set_basic.InUniv,
					At(
						polynomial_algebra.PolynomialAlgebraConstDef.Inst(
							TypeBinder.BindA[Real](), TypeBinder.BindD[Nat]()),
						realRing,
						c),
					polynomial_algebra.PolynomialAlgebraTermMul.At(
						realRing,
						c,
						a.TermAs[Fun[Nat, Nat]]("λx:num. 0"),
						a.TermAs[Fun[Fun[Nat, Nat], Real]]("rational_series_lift(p)"))))
			a.Do(term.Rw())
			a.Do(Funext())
			m := a.FixAs[Fun[Nat, Nat]]("m")
			a.Cases(a.TermAs[Bool]("m ∈ monomials({0})"))
			a.When(
				"a monomial in 0 is finitely supported, and both sides are c·p(m(0))",
				func(b *Argument, isMonomial Fact) {
					finite := b.Have(
						"m is finitely supported",
						"finite_support(0, m)",
						By(
							isMonomial,
							polynomial_algebra.MonomialSupport.At(b.TermAs[Set[Nat]]("{0}"), m),
							function_module.FiniteSupportDef.At(b.TermAs[Nat]("0"), m)))
					b.Show(
						"both sides are c·p(m(0))",
						ByArith(isMonomial, finite, RationalSeriesLiftDef))
				})
			a.Otherwise(
				"off the monomials in 0 both lifts vanish",
				func(b *Argument, notMonomial Fact) {
					b.Show(
						"both sides are 0",
						ByArith(notMonomial, RationalSeriesLiftDef))
				})
		}),
})}

// liftVar — the variable X₀ is the lift of the sequence that is 1 at degree 1
// and 0 elsewhere: X₀ is the monomial of the variable 0, a monomial in 0 of
// exponent 1.
var liftVar = liftVarThm{family.Add(registry.ProofEntry{
	Name: "liftVar",
	Key:  "prop_2ae5f5c6b59f3c93",
	Build: family.Theorem(
		"∀S:set(real). "+
			"    rational_series_lift(λn:num. COND(n = 1, real_of_num(1), real_of_num(0))) = "+
			"    polynomial_algebra_var(restrict_ring(real_ring, S), 0)",
		func(a *Argument, S *Expr[Set[Real]]) {
			variable := a.Have(
				"the monomial of the variable 0 is X₀¹",
				"monomial_var(0) = (λy:num. COND(y = 0, 1, 0))",
				Funext(),
				By(polynomial_algebra.MonomialVarDef, free_module.DeltaAtDef))
			a.Do(Funext())
			m := a.FixAs[Fun[Nat, Nat]]("m")
			linear := a.Have(
				"m is X₀¹ exactly when it is a monomial in 0 of exponent 1",
				"m ∈ monomials({0}) ∧ m(0) = 1 ⇔ m = monomial_var(0)",
				By(variable, monomialOfOneVariable.At(m, a.TermAs[Nat]("1"))))
			a.Show(
				"both sides are 1 at X₀¹ and 0 elsewhere",
				By(
					linear,
					polynomial_algebra.PolynomialAlgebraVarDef,
					free_module.DeltaAtDef,
					RationalSeriesLiftDef,
					module_record.RestrictRingDef,
					real_ring.RealRingDef))
		}),
})}

// powerLift — over a subring S of ℝ, substituting the lift of g for the
// variable 0 sends the monomial X₀ʲ to the lift of gʲ. By induction on j: X₀⁰
// has empty support, so its value is the one series, the lift of g⁰ = 1; and
// raising the exponent at 0 multiplies the value by the lift of g, whose
// product with the lift of gʲ is the lift of g·gʲ = gʲ⁺¹.
var powerLift = powerLiftThm{family.Add(registry.ProofEntry{
	Name: "powerLift",
	Key:  "prop_82a20d228fc7f0de",
	Build: family.Theorem(Statement{
		Binders:    "∀S:set(real). ∀g:(num → real). ∀j:num.",
		Hypotheses: []string{"comm_ring_on(restrict_ring(real_ring, S))", "∀n:num. g(n) ∈ S"},
		Conclusion: "monomial_eval(«SR», λi:num. rational_series_lift(g), λy:num. COND(y = 0, j, 0)) = " +
			"rational_series_lift(polynomial_pow(real_add, &0, real_mul, &1, g, j))",
		Abbrev: Abbrev{
			{Name: "SR", Text: "formal_series_ring(restrict_ring(real_ring, S), {0})"},
		},
	},
		func(a *Argument, S *Expr[Set[Real]], g *Arrow[Nat, Real], ring, values Fact) {
			type series = Fun[Fun[Nat, Nat], Real]
			R := a.TermAs[RingOps[Real]]("restrict_ring(real_ring, S)")
			SR := a.TermAs[RingOps[series]]("«SR»")
			realRing := a.TermAs[RingOps[Real]]("real_ring")
			theta := a.TermAs[Fun2[Nat, Fun[Nat, Nat], Real]]("λi:num. rational_series_lift(g)")
			zero := a.TermAs[Set[Nat]]("{0}")
			liftG := a.Have(
				"the lift of g is a series over S",
				"rational_series_lift(g) ∈ «SR».carrier",
				By(ring, values, liftIn.At(S, g)))
			seriesRing := a.Have(
				"the series over S form a commutative ring",
				"comm_ring_on(«SR»)",
				By(ring, FormalSeriesCommRingOn.At(R, zero)))
			a.Induct("j")
			a.Base(
				"X₀⁰ is the constant monomial, whose value is the one series, the lift of g⁰",
				func(b *Argument) {
					constant := b.TermAs[Fun[Nat, Nat]]("λy:num. COND(y = 0, 0, 0)")
					noSupport := b.Have(
						"X₀⁰ is nonzero nowhere",
						"fun_support(0, λy:num. COND(y = 0, 0, 0)) = ∅",
						BySets())
					one := b.Have(
						"so its value is the empty product, the one series",
						"monomial_eval(«SR», λi:num. rational_series_lift(g), λy:num. COND(y = 0, 0, 0)) = "+
							"polynomial_algebra_one(real_ring)",
						By(
							noSupport,
							polynomial_algebra_evaluation.MonomialEvalDef.At(SR, theta, constant),
							finite_sum.ModuleSumEmpty,
							FormalSeriesRingDef.At(R, zero),
							At(
								polynomial_algebra.PolynomialAlgebraOneRestrict.Inst(
									TypeBinder.BindA[Real](), TypeBinder.BindD[Nat]()),
								realRing,
								S)))
					unit := b.Have(
						"the one series is the lift of g⁰, which is 1 at degree 0 and 0 elsewhere",
						"polynomial_algebra_one(real_ring) = "+
							"rational_series_lift(polynomial_pow(real_add, &0, real_mul, &1, g, 0))",
						Funext(),
						Derive(func(c *Argument) {
							m := c.FixAs[Fun[Nat, Nat]]("m")
							isConstant := c.Have(
								"m is X₀⁰ exactly when it is a monomial in 0 of exponent 0",
								"m ∈ monomials({0}) ∧ m(0) = 0 ⇔ m = (λy:num. 0)",
								By(monomialOfOneVariable.At(m, c.TermAs[Nat]("0"))))
							c.Show(
								"both sides are 1 at X₀⁰ and 0 elsewhere",
								By(
									isConstant,
									At(
										polynomial_algebra.PolynomialAlgebraOneDef.Inst(TypeBinder.BindA[Real](), TypeBinder.BindD[Nat]()),
										realRing),
									free_module.DeltaAtDef,
									RationalSeriesLiftDef,
									polynomial.PolynomialPowZero.Read(real_ring.CommRingOn).At(g),
									vec_space.BasisVectorDef,
									real_ring.RealRingDef))
						}))
					b.Show(
						"so X₀⁰ evaluates to the lift of g⁰",
						By(one, unit))
				})
			a.Step(
				"raising the exponent at 0 multiplies the value by the lift of g",
				func(b *Argument, ih Fact) {
					j := b.TermAs[Nat]("j")
					power := b.TermAs[Fun[Nat, Nat]]("λy:num. COND(y = 0, j, 0)")
					powerSeries := b.TermAs[Fun[Nat, Real]]("polynomial_pow(real_add, &0, real_mul, &1, g, j)")
					raised := b.Have(
						"X₀ʲ⁺¹ is X₀ʲ with its exponent at 0 raised by one",
						"(λy:num. COND(y = 0, suc(j), 0)) = (λy:num. COND(y = 0, j, 0) + monomial_var(0, y))",
						Funext(),
						Derive(func(c *Argument) {
							c.FixAs[Nat]("y")
							c.Cases(c.TermAs[Bool]("y = 0"))
							c.When(
								"at 0 the exponent rises by one",
								func(d *Argument, atZero Fact) {
									d.Show(
										"monomial_var(0, 0) = 1",
										ByArith(atZero, polynomial_algebra.MonomialVarValues))
								})
							c.Otherwise(
								"elsewhere both exponents are 0",
								func(d *Argument, offZero Fact) {
									d.Show(
										"monomial_var(0, y) = 0",
										ByArith(offZero, polynomial_algebra.MonomialVarValues))
								})
						}))
					shifted := b.Have(
						"so the value of X₀ʲ⁺¹ is the lift of g times the value of X₀ʲ",
						"monomial_eval(«SR», "+
							"    λi:num. rational_series_lift(g), "+
							"    λy:num. COND(y = 0, j, 0) + monomial_var(0, y)) = "+
							"ring_mul(«SR», "+
							"    rational_series_lift(g), "+
							"    monomial_eval(«SR», λi:num. rational_series_lift(g), λy:num. COND(y = 0, j, 0)))",
						By(
							seriesRing,
							liftG,
							set_basic.InSing,
							monomialOfOneVariable.At(power, j),
							polynomial_algebra_evaluation.MonomialEvalShift.At(SR, zero, theta, power, b.TermAs[Nat]("0"))))
					product := b.Have(
						"the product of the lifts of g and gʲ is the lift of g·gʲ = gʲ⁺¹",
						"ring_mul(«SR», "+
							"    rational_series_lift(g), "+
							"    rational_series_lift(polynomial_pow(real_add, &0, real_mul, &1, g, j))) = "+
							"rational_series_lift(polynomial_pow(real_add, &0, real_mul, &1, g, suc(j)))",
						By(
							FormalSeriesRingDef.At(R, zero),
							polynomial_algebra.PolynomialAlgebraMulRestrict.At(
								realRing,
								S,
								b.TermAs[series]("rational_series_lift(g)"),
								b.TermAs[series]("rational_series_lift(polynomial_pow(real_add, &0, real_mul, &1, g, j))")),
							liftMul.At(g, powerSeries),
							polynomial.PolynomialPowSuc.Read(real_ring.CommRingOn).At(j, g)))
					b.Show(
						"so X₀ʲ⁺¹ evaluates to the lift of gʲ⁺¹",
						By(raised, shifted, ih, product))
				})
		}),
})}

// termEval — over a subring S of ℝ, substituting the lift of g for the
// variable 0 sends the term c·X₀ʲ to the lift of c·gʲ. The term is supported
// on the single monomial X₀ʲ, so its value is the one-term sum c·g(X₀ʲ), the
// constant c times the lift of gʲ, which scales its coefficients by c.
var termEval = termEvalThm{family.Add(registry.ProofEntry{
	Name: "termEval",
	Key:  "prop_3e2a7ed807e90c11",
	Build: family.Theorem(Statement{
		Binders: "∀S:set(real). ∀g:(num → real). ∀c:real. ∀j:num.",
		Hypotheses: []string{
			"comm_ring_on(restrict_ring(real_ring, S))",
			"∀n:num. g(n) ∈ S",
			"c ∈ S",
		},
		Conclusion: "«eval»(delta_at(real_of_num(0), c, λy:num. COND(y = 0, j, 0))) = " +
			"rational_series_lift(λn:num. c * polynomial_pow(real_add, &0, real_mul, &1, g, j, n))",
		Abbrev: Abbrev{
			{Name: "SR", Text: "formal_series_ring(restrict_ring(real_ring, S), {0})"},
			{Name: "eval", Text: "polynomial_algebra_eval(restrict_ring(real_ring, S), " +
				"    «SR», " +
				"    polynomial_algebra_const(restrict_ring(real_ring, S)), " +
				"    λi:num. rational_series_lift(g))"},
		},
	},
		func(
			a *Argument,
			S *Expr[Set[Real]],
			g *Arrow[Nat, Real],
			c *Expr[Real],
			j *Expr[Nat],
			ring, values, inS Fact,
		) {
			type series = Fun[Fun[Nat, Nat], Real]
			R := a.TermAs[RingOps[Real]]("restrict_ring(real_ring, S)")
			SR := a.TermAs[RingOps[series]]("«SR»")
			realRing := a.TermAs[RingOps[Real]]("real_ring")
			theta := a.TermAs[Fun2[Nat, Fun[Nat, Nat], Real]]("λi:num. rational_series_lift(g)")
			zero := a.TermAs[Set[Nat]]("{0}")
			power := a.TermAs[Fun[Nat, Nat]]("λy:num. COND(y = 0, j, 0)")
			single := a.TermAs[Set[Fun[Nat, Nat]]]("{λy:num. COND(y = 0, j, 0)}")
			term := a.TermAs[series]("delta_at(real_of_num(0), c, λy:num. COND(y = 0, j, 0))")
			powerSeries := a.TermAs[Fun[Nat, Real]]("polynomial_pow(real_add, &0, real_mul, &1, g, j)")
			constHom := a.Have(
				"the constants map into the series as a ring homomorphism",
				"ring_homomorphism(restrict_ring(real_ring, S), "+
					"    «SR», "+
					"    polynomial_algebra_const(restrict_ring(real_ring, S)))",
				By(ring, FormalSeriesConstHom.At(R, zero)))
			seriesRing := a.Have(
				"the series over S form a commutative ring",
				"comm_ring_on(«SR»)",
				By(ring, FormalSeriesCommRingOn.At(R, zero)))
			atVariable := a.Have(
				"the value substituted for the variable 0 is a series over S",
				"∀x:num. x ∈ {0} ⇒ rational_series_lift(g) ∈ «SR».carrier",
				By(ring, values, liftIn.At(S, g)))
			isMonomial := a.Have(
				"X₀ʲ is a monomial in 0",
				"(λy:num. COND(y = 0, j, 0)) ∈ monomials({0})",
				By(monomialOfOneVariable.At(power, j)))
			coefficients := a.Have(
				"the coefficients of c·X₀ʲ are c and 0, members of S",
				"∀m:num → num. "+
					"    delta_at(real_of_num(0), c, λy:num. COND(y = 0, j, 0), m) ∈ "+
					"    restrict_ring(real_ring, S).carrier",
				Derive(func(b *Argument) {
					b.FixAs[Fun[Nat, Nat]]("m")
					b.Show(
						"c ∈ S and 0 ∈ S",
						By(
							inS,
							comm_ring.ZeroIn.Read(ring),
							free_module.DeltaAtDef,
							module_record.RestrictRingDef,
							real_ring.RealRingDef))
				}))
			onlyAtPower := a.Have(
				"c·X₀ʲ is nonzero at X₀ʲ alone",
				Statement{
					Binders:    "∀m:(num → num).",
					Hypotheses: []string{"delta_at(real_of_num(0), c, λy:num. COND(y = 0, j, 0), m) ≠ &0"},
					Conclusion: "m = (λy:num. COND(y = 0, j, 0))",
				},
				By(free_module.DeltaAtDef))
			support := a.Have(
				"so its support lies in {X₀ʲ}",
				"fun_support(restrict_ring(real_ring, S).zero, "+
					"    delta_at(real_of_num(0), c, λy:num. COND(y = 0, j, 0))) ⊆ "+
					"{λy:num. COND(y = 0, j, 0)}",
				BySets(onlyAtPower))
			oneTerm := a.Have(
				"so its value is the sum over {X₀ʲ} of its coefficients times the values of the monomials",
				"«eval»(delta_at(real_of_num(0), c, λy:num. COND(y = 0, j, 0))) = "+
					"module_sum(«SR».add, "+
					"    «SR».zero, "+
					"    {λy:num. COND(y = 0, j, 0)}, "+
					"    λm:num → num. "+
					"        ring_mul(«SR», "+
					"            polynomial_algebra_const(restrict_ring(real_ring, S), "+
					"                delta_at(real_of_num(0), c, λy:num. COND(y = 0, j, 0), m)), "+
					"            monomial_eval(«SR», λi:num. rational_series_lift(g), m)))",
				By(
					constHom,
					atVariable,
					coefficients,
					support,
					set_order.SingSubset.At(a.TermAs[Set[Fun[Nat, Nat]]]("monomials({0})"), power),
					isMonomial,
					finite_set.FiniteSing,
					polynomial_algebra_evaluation.PolynomialAlgebraEvalOver.At(
						R,
						SR,
						a.TermAs[Fun2[Real, Fun[Nat, Nat], Real]]("polynomial_algebra_const(restrict_ring(real_ring, S))"),
						theta,
						zero,
						single,
						term)))
			powerValue := a.Have(
				"X₀ʲ evaluates to the lift of gʲ",
				"monomial_eval(«SR», λi:num. rational_series_lift(g), λy:num. COND(y = 0, j, 0)) = "+
					"rational_series_lift(polynomial_pow(real_add, &0, real_mul, &1, g, j))",
				By(ring, values, powerLift.At(S, g, j)))
			powerIn := a.Have(
				"which is a series over S",
				"rational_series_lift(polynomial_pow(real_add, &0, real_mul, &1, g, j)) ∈ «SR».carrier",
				By(
					seriesRing,
					atVariable,
					isMonomial,
					powerValue,
					polynomial_algebra_evaluation.MonomialEvalIn.At(SR, zero, theta, power)))
			constIn := a.Have(
				"the constant c is a series over S",
				"polynomial_algebra_const(restrict_ring(real_ring, S), c) ∈ «SR».carrier",
				By(constHom, inS, ring_homomorphism.MapIn, module_record.RestrictRingDef))
			productIn := a.Have(
				"and so is their product",
				"ring_mul(«SR», "+
					"    polynomial_algebra_const(restrict_ring(real_ring, S), c), "+
					"    rational_series_lift(polynomial_pow(real_add, &0, real_mul, &1, g, j))) ∈ "+
					"«SR».carrier",
				By(constIn, powerIn, comm_ring.MulIn.Read(seriesRing)))
			atPower := a.Have(
				"the coefficient of c·X₀ʲ at X₀ʲ is c",
				"delta_at(real_of_num(0), c, λy:num. COND(y = 0, j, 0), λy:num. COND(y = 0, j, 0)) = c",
				By(free_module.DeltaAtDef))
			summed := a.Have(
				"the one-term sum is c times the value of X₀ʲ",
				"module_sum(«SR».add, "+
					"    «SR».zero, "+
					"    {λy:num. COND(y = 0, j, 0)}, "+
					"    λm:num → num. "+
					"        ring_mul(«SR», "+
					"            polynomial_algebra_const(restrict_ring(real_ring, S), "+
					"                delta_at(real_of_num(0), c, λy:num. COND(y = 0, j, 0), m)), "+
					"            monomial_eval(«SR», λi:num. rational_series_lift(g), m))) = "+
					"ring_mul(«SR», "+
					"    polynomial_algebra_const(restrict_ring(real_ring, S), c), "+
					"    rational_series_lift(polynomial_pow(real_add, &0, real_mul, &1, g, j)))",
				By(
					powerValue,
					productIn,
					atPower,
					set_order.SubsetRefl.At(single),
					set_basic.InSing.At(power, power),
					finite_sum.ModuleSumSingle.Read(comm_ring.AddMonoidOn.Read(seriesRing)).At(
						single,
						power,
						a.TermAs[Fun[Fun[Nat, Nat], series]](
							"λm:num → num. "+
								"    ring_mul(«SR», "+
								"        polynomial_algebra_const(restrict_ring(real_ring, S), "+
								"            delta_at(real_of_num(0), c, λy:num. COND(y = 0, j, 0), m)), "+
								"        monomial_eval(«SR», λi:num. rational_series_lift(g), m))"))))
			scaled := a.Have(
				"c times the lift of gʲ is the lift of c·gʲ",
				"ring_mul(«SR», "+
					"    polynomial_algebra_const(restrict_ring(real_ring, S), c), "+
					"    rational_series_lift(polynomial_pow(real_add, &0, real_mul, &1, g, j))) = "+
					"rational_series_lift(λn:num. c * polynomial_pow(real_add, &0, real_mul, &1, g, j, n))",
				By(
					FormalSeriesRingDef.At(R, zero),
					polynomial_algebra.PolynomialAlgebraMulRestrict.At(
						realRing,
						S,
						a.TermAs[series]("polynomial_algebra_const(restrict_ring(real_ring, S), c)"),
						a.TermAs[series]("rational_series_lift(polynomial_pow(real_add, &0, real_mul, &1, g, j))")),
					At(
						polynomial_algebra.PolynomialAlgebraConstRestrict.Inst(
							TypeBinder.BindA[Real](), TypeBinder.BindD[Nat]()),
						realRing,
						S,
						c),
					liftScale.At(c, powerSeries)))
			a.Show(
				"so c·X₀ʲ evaluates to the lift of c·gʲ",
				By(oneTerm, summed, scaled))
		}),
})}

// truncationEval — over a subring S of ℝ, substituting the lift of g for the
// variable 0 in the lift of f truncated at degree d gives the lift of
// Σ_{j ≤ d} f(j)·gʲ. By induction on d: the truncation at 0 is the term
// f(0)·X₀⁰; the truncation at d + 1 adds the term f(d + 1)·X₀ᵈ⁺¹ to the one at
// d, and substitution keeps the sum of two polynomials.
var truncationEval = truncationEvalThm{family.Add(registry.ProofEntry{
	Name: "truncationEval",
	Key:  "prop_f3caf3cca1638569",
	Build: family.Theorem(Statement{
		Binders: "∀S:set(real). ∀f g:(num → real). ∀d:num.",
		Hypotheses: []string{
			"comm_ring_on(restrict_ring(real_ring, S))",
			"∀n:num. f(n) ∈ S",
			"∀n:num. g(n) ∈ S",
		},
		Conclusion: "«eval»( " +
			"    formal_truncation(restrict_ring(real_ring, S), {0}, d, rational_series_lift(f))) = " +
			"rational_series_lift( " +
			"    λn:num. Σ_{j∈{j:num | j ≤ d}} f(j) * polynomial_pow(real_add, &0, real_mul, &1, g, j, n))",
		Abbrev: Abbrev{
			{Name: "SR", Text: "formal_series_ring(restrict_ring(real_ring, S), {0})"},
			{Name: "eval", Text: "polynomial_algebra_eval(restrict_ring(real_ring, S), " +
				"    «SR», " +
				"    polynomial_algebra_const(restrict_ring(real_ring, S)), " +
				"    λi:num. rational_series_lift(g))"},
		},
	},
		func(a *Argument, S *Expr[Set[Real]], f, g *Arrow[Nat, Real], ring, fValues, gValues Fact) {
			type series = Fun[Fun[Nat, Nat], Real]
			R := a.TermAs[RingOps[Real]]("restrict_ring(real_ring, S)")
			SR := a.TermAs[RingOps[series]]("«SR»")
			realRing := a.TermAs[RingOps[Real]]("real_ring")
			theta := a.TermAs[Fun2[Nat, Fun[Nat, Nat], Real]]("λi:num. rational_series_lift(g)")
			zero := a.TermAs[Set[Nat]]("{0}")
			liftF := a.TermAs[series]("rational_series_lift(f)")
			fIn := a.Have(
				"the lift of f is a series over S",
				"rational_series_lift(f) ∈ «SR».carrier",
				By(ring, fValues, liftIn.At(S, f)))
			constHom := a.Have(
				"the constants map into the series as a ring homomorphism",
				"ring_homomorphism(restrict_ring(real_ring, S), "+
					"    «SR», "+
					"    polynomial_algebra_const(restrict_ring(real_ring, S)))",
				By(ring, FormalSeriesConstHom.At(R, zero)))
			atVariable := a.Have(
				"the value substituted for the variable 0 is a series over S",
				"∀x:num. x ∈ {0} ⇒ rational_series_lift(g) ∈ «SR».carrier",
				By(ring, gValues, liftIn.At(S, g)))
			degree := a.Have(
				"the degree of a monomial in 0 is its exponent at 0",
				"∀m:num → num. Σ_{i∈{0}} m(i) = m(0)",
				Derive(func(b *Argument) {
					b.FixAs[Fun[Nat, Nat]]("m")
					b.Show(
						"a sum over {0} is its one term",
						ByArith(nat_sum.Clauses, finite_set.FiniteRules, set_basic.NotInEmpty.At(b.TermAs[Nat]("0"))))
				}))
			a.Induct("d")
			a.Base(
				"truncated at degree 0 the lift of f is the term f(0)·X₀⁰",
				func(b *Argument) {
					constant := b.Have(
						"the truncation at 0 keeps the coefficient f(0) at X₀⁰ alone",
						"formal_truncation(restrict_ring(real_ring, S), {0}, 0, rational_series_lift(f)) = "+
							"delta_at(real_of_num(0), f(0), λy:num. COND(y = 0, 0, 0))",
						Funext(),
						Derive(func(c *Argument) {
							m := c.FixAs[Fun[Nat, Nat]]("m")
							isConstant := c.Have(
								"m is X₀⁰ exactly when it is a monomial in 0 of exponent 0",
								"m ∈ monomials({0}) ∧ m(0) = 0 ⇔ m = (λy:num. 0)",
								By(monomialOfOneVariable.At(m, c.TermAs[Nat]("0"))))
							c.Show(
								"both sides are f(0) at X₀⁰ and 0 elsewhere",
								By(
									degree.At(m),
									isConstant,
									FormalTruncationDef.At(R, zero, c.TermAs[Nat]("0"), liftF, m),
									RationalSeriesLiftDef.At(f, m),
									free_module.DeltaAtDef.At(
										c.TermAs[Real]("real_of_num(0)"),
										c.TermAs[Real]("f(0)"),
										c.TermAs[Fun[Nat, Nat]]("λy:num. 0"),
										m),
									module_record.RestrictRingDef.At(realRing, S),
									real_ring.RealRingDef,
									nat_order.LessEqZeroClause.At(c.TermAs[Nat]("m(0)"))))
						}))
					value := b.Have(
						"which evaluates to the lift of f(0)·g⁰",
						"«eval»(formal_truncation(restrict_ring(real_ring, S), {0}, 0, rational_series_lift(f))) = "+
							"rational_series_lift(λn:num. f(0) * polynomial_pow(real_add, &0, real_mul, &1, g, 0, n))",
						By(constant, ring, gValues, fValues, termEval.At(S, g, b.TermAs[Real]("f(0)"), b.TermAs[Nat]("0"))))
					oneTerm := b.Have(
						"the sum up to degree 0 is its one term",
						"(λn:num. Σ_{j∈{j:num | j ≤ 0}} f(j) * polynomial_pow(real_add, &0, real_mul, &1, g, j, n)) = "+
							"(λn:num. f(0) * polynomial_pow(real_add, &0, real_mul, &1, g, 0, n))",
						Funext(),
						Derive(func(c *Argument) {
							c.FixAs[Nat]("n")
							c.Show(
								"the sum over 0 .. 0",
								By(
									num_segment.Below.At(c.TermAs[Nat]("0")),
									real_sum.IntervalPoint.At(
										c.TermAs[Nat]("0"),
										c.TermAs[Fun[Nat, Real]]("λj:num. f(j) * polynomial_pow(real_add, &0, real_mul, &1, g, j, n)"))))
						}))
					b.Show(
						"so the truncation at 0 evaluates to the lift of the sum up to 0",
						By(value, oneTerm))
				})
			a.Step(
				"the truncation at d + 1 adds the term f(d + 1)·X₀ᵈ⁺¹ to the one at d",
				func(b *Argument, ih Fact) {
					d := b.TermAs[Nat]("d")
					top := b.TermAs[Fun[Nat, Nat]]("λy:num. COND(y = 0, suc(d), 0)")
					topTerm := b.TermAs[series]("delta_at(real_of_num(0), f(suc(d)), λy:num. COND(y = 0, suc(d), 0))")
					truncated := b.TermAs[series](
						"formal_truncation(restrict_ring(real_ring, S), {0}, d, rational_series_lift(f))")
					split := b.Have(
						"truncated at d + 1 the lift of f is its truncation at d plus the term f(d + 1)·X₀ᵈ⁺¹",
						"formal_truncation(restrict_ring(real_ring, S), {0}, suc(d), rational_series_lift(f)) = "+
							"fun_add(restrict_ring(real_ring, S).add, "+
							"    formal_truncation(restrict_ring(real_ring, S), {0}, d, rational_series_lift(f)), "+
							"    delta_at(real_of_num(0), f(suc(d)), λy:num. COND(y = 0, suc(d), 0)))",
						Funext(),
						Derive(func(c *Argument) {
							m := c.FixAs[Fun[Nat, Nat]]("m")
							atDegree := degree.At(m)
							upper := FormalTruncationDef.At(R, zero, c.TermAs[Nat]("suc(d)"), liftF, m)
							lower := FormalTruncationDef.At(R, zero, d, liftF, m)
							term := free_module.DeltaAtDef.At(
								c.TermAs[Real]("real_of_num(0)"), c.TermAs[Real]("f(suc(d))"), top, m)
							zeroIs := module_record.RestrictRingDef.At(realRing, S)
							lifted := RationalSeriesLiftDef.At(f, m)
							isTop := c.Have(
								"m is X₀ᵈ⁺¹ exactly when it is a monomial in 0 of exponent d + 1",
								"m ∈ monomials({0}) ∧ m(0) = suc(d) ⇔ m = (λy:num. COND(y = 0, suc(d), 0))",
								By(monomialOfOneVariable.At(m, c.TermAs[Nat]("suc(d)"))))
							c.Cases(c.TermAs[Bool]("m = (λy:num. COND(y = 0, suc(d), 0))"))
							c.When(
								"at X₀ᵈ⁺¹ the truncation at d is 0 and the term is f(d + 1)",
								func(e *Argument, atTop Fact) {
									e.Show(
										"both sides are f(d + 1)",
										ByArith(
											isTop,
											atTop,
											atDegree,
											upper,
											lower,
											term,
											lifted,
											function_module.FunAddDef,
											zeroIs,
											real_ring.RealRingDef))
								})
							c.Otherwise(
								"elsewhere the term vanishes and the two truncations agree",
								func(e *Argument, notTop Fact) {
									below := e.Have(
										"m is no monomial in 0 of exponent d + 1",
										"¬(m ∈ monomials({0}) ∧ m(0) = suc(d))",
										By(notTop, isTop))
									e.Cases(e.TermAs[Bool]("m ∈ monomials({0})"))
									e.When(
										"a monomial in 0 of exponent other than d + 1 is kept by both truncations or by neither",
										func(h *Argument, isMonomial Fact) {
											h.Show(
												"m(0) ≤ d + 1 exactly when m(0) ≤ d",
												ByArith(
													notTop,
													below,
													isMonomial,
													atDegree,
													upper,
													lower,
													term,
													lifted,
													function_module.FunAddDef,
													zeroIs,
													real_ring.RealRingDef))
										})
									e.Otherwise(
										"off the monomials in 0 every truncation vanishes",
										func(h *Argument, notMonomial Fact) {
											h.Show(
												"both sides are 0",
												ByArith(
													notTop,
													notMonomial,
													atDegree,
													upper,
													lower,
													term,
													function_module.FunAddDef,
													zeroIs,
													real_ring.RealRingDef))
										})
								})
						}))
					isTopMonomial := b.Have(
						"X₀ᵈ⁺¹ is a monomial in 0",
						"(λy:num. COND(y = 0, suc(d), 0)) ∈ monomials({0})",
						By(monomialOfOneVariable.At(top, b.TermAs[Nat]("suc(d)"))))
					onlyAtTop := b.Have(
						"the term f(d + 1)·X₀ᵈ⁺¹ is nonzero at X₀ᵈ⁺¹ alone",
						Statement{
							Binders:    "∀m:(num → num).",
							Hypotheses: []string{"delta_at(real_of_num(0), f(suc(d)), λy:num. COND(y = 0, suc(d), 0), m) ≠ &0"},
							Conclusion: "m = (λy:num. COND(y = 0, suc(d), 0))",
						},
						By(free_module.DeltaAtDef))
					topSupport := b.Have(
						"so its support lies in {X₀ᵈ⁺¹}",
						"fun_support(restrict_ring(real_ring, S).zero, "+
							"    delta_at(real_of_num(0), f(suc(d)), λy:num. COND(y = 0, suc(d), 0))) ⊆ "+
							"{λy:num. COND(y = 0, suc(d), 0)}",
						BySets(onlyAtTop))
					supportIn := b.TermAs[Set[Fun[Nat, Nat]]](
						"fun_support(restrict_ring(real_ring, S).zero, " +
							"    delta_at(real_of_num(0), f(suc(d)), λy:num. COND(y = 0, suc(d), 0)))")
					topSingle := b.TermAs[Set[Fun[Nat, Nat]]]("{λy:num. COND(y = 0, suc(d), 0)}")
					topIn := b.Have(
						"so it is a polynomial in 0 over S",
						"delta_at(real_of_num(0), f(suc(d)), λy:num. COND(y = 0, suc(d), 0)) ∈ "+
							"polynomial_algebra(restrict_ring(real_ring, S), {0})",
						Derive(func(c *Argument) {
							finite := c.Have(
								"its support is finite",
								"finite(fun_support(restrict_ring(real_ring, S).zero, "+
									"        delta_at(real_of_num(0), f(suc(d)), λy:num. COND(y = 0, suc(d), 0))))",
								By(topSupport, finite_set.FiniteSing.At(top), finite_set.FiniteSubset.At(supportIn, topSingle)))
							monomial := c.Have(
								"and lies among the monomials in 0",
								"fun_support(restrict_ring(real_ring, S).zero, "+
									"    delta_at(real_of_num(0), f(suc(d)), λy:num. COND(y = 0, suc(d), 0))) ⊆ "+
									"monomials({0})",
								By(
									topSupport,
									isTopMonomial,
									set_order.SingSubset.At(c.TermAs[Set[Fun[Nat, Nat]]]("monomials({0})"), top),
									set_order.SubsetTrans.At(supportIn, topSingle, c.TermAs[Set[Fun[Nat, Nat]]]("monomials({0})"))))
							coefficients := c.Have(
								"its coefficients f(d + 1) and 0 lie in S",
								"∀m:num → num. "+
									"    delta_at(real_of_num(0), f(suc(d)), λy:num. COND(y = 0, suc(d), 0), m) ∈ "+
									"    restrict_ring(real_ring, S).carrier",
								Derive(func(e *Argument) {
									e.FixAs[Fun[Nat, Nat]]("m")
									e.Show(
										"f(d + 1) ∈ S and 0 ∈ S",
										By(
											fValues,
											comm_ring.ZeroIn.Read(ring),
											free_module.DeltaAtDef,
											module_record.RestrictRingDef,
											real_ring.RealRingDef))
								}))
							c.Show(
								"a polynomial has finite support among the monomials and coefficients in the carrier",
								By(finite, monomial, coefficients, polynomial_algebra.PolynomialAlgebraMember.At(R, zero, topTerm)))
						}))
					truncatedIn := b.Have(
						"the truncation at d is a polynomial in 0 over S",
						"formal_truncation(restrict_ring(real_ring, S), {0}, d, rational_series_lift(f)) ∈ "+
							"polynomial_algebra(restrict_ring(real_ring, S), {0})",
						By(ring, fIn, finite_set.FiniteSing, FormalTruncationPolynomial.At(R, zero, d, liftF)))
					additive := b.Have(
						"substitution keeps the sum of the two polynomials",
						"«eval»(fun_add(restrict_ring(real_ring, S).add, "+
							"        formal_truncation(restrict_ring(real_ring, S), {0}, d, rational_series_lift(f)), "+
							"        delta_at(real_of_num(0), f(suc(d)), λy:num. COND(y = 0, suc(d), 0)))) = "+
							"ring_add(«SR», "+
							"    «eval»(formal_truncation(restrict_ring(real_ring, S), {0}, d, rational_series_lift(f))), "+
							"    «eval»(delta_at(real_of_num(0), f(suc(d)), λy:num. COND(y = 0, suc(d), 0))))",
						By(
							constHom,
							atVariable,
							truncatedIn,
							topIn,
							polynomial_algebra_evaluation.PolynomialAlgebraEvalAdd.At(
								R,
								SR,
								b.TermAs[Fun2[Real, Fun[Nat, Nat], Real]]("polynomial_algebra_const(restrict_ring(real_ring, S))"),
								theta,
								zero,
								truncated,
								topTerm)))
					topValue := b.Have(
						"the new term evaluates to the lift of f(d + 1)·gᵈ⁺¹",
						"«eval»(delta_at(real_of_num(0), f(suc(d)), λy:num. COND(y = 0, suc(d), 0))) = "+
							"rational_series_lift( "+
							"    λn:num. f(suc(d)) * polynomial_pow(real_add, &0, real_mul, &1, g, suc(d), n))",
						By(ring, gValues, fValues, termEval.At(S, g, b.TermAs[Real]("f(suc(d))"), b.TermAs[Nat]("suc(d)"))))
					lower := b.TermAs[Fun[Nat, Real]](
						"λn:num. Σ_{j∈{j:num | j ≤ d}} f(j) * polynomial_pow(real_add, &0, real_mul, &1, g, j, n)")
					newTerm := b.TermAs[Fun[Nat, Real]](
						"λn:num. f(suc(d)) * polynomial_pow(real_add, &0, real_mul, &1, g, suc(d), n)")
					peeled := b.Have(
						"the sum up to d + 1 is the sum up to d plus its last term",
						"(λn:num. "+
							"    Σ_{j∈{j:num | j ≤ d}} f(j) * polynomial_pow(real_add, &0, real_mul, &1, g, j, n) + "+
							"    f(suc(d)) * polynomial_pow(real_add, &0, real_mul, &1, g, suc(d), n)) = "+
							"(λn:num. Σ_{j∈{j:num | j ≤ suc(d)}} f(j) * polynomial_pow(real_add, &0, real_mul, &1, g, j, n))",
						Funext(),
						Derive(func(c *Argument) {
							c.FixAs[Nat]("n")
							c.Show(
								"the sum over 0 .. d + 1",
								ByArith(
									num_segment.Below.At(d),
									num_segment.Below.At(c.TermAs[Nat]("suc(d)")),
									real_sum.IntervalClauses.At(
										c.TermAs[Nat]("0"),
										d,
										c.TermAs[Fun[Nat, Real]]("λj:num. f(j) * polynomial_pow(real_add, &0, real_mul, &1, g, j, n)"))))
						}))
					b.Show(
						"so the truncation at d + 1 evaluates to the lift of the sum up to d + 1",
						By(
							split,
							additive,
							ih,
							topValue,
							peeled,
							FormalSeriesRingDef.At(R, zero),
							module_record.RestrictRingDef.At(realRing, S),
							real_ring.RealRingDef,
							liftAdd.At(lower, newTerm)))
				})
		}),
})}

// ComposeLiftLagrange — over a subring S of ℝ, composing the lift of f with
// the lift of g, g without constant term, gives the lift of the Lagrange terms
// of f and g. The composite's coefficient at a monomial of degree k is read
// off the truncation of the lift of f at k, which evaluates to the lift of
// Σ_{j ≤ k} f(j)·gʲ, whose coefficient at degree k is the Lagrange term.
var ComposeLiftLagrange = composeLiftLagrangeThm{family.Add(registry.ProofEntry{
	Name: "ComposeLiftLagrange",
	Key:  "prop_3d6e28748392b299",
	Build: family.Theorem(Statement{
		Binders: "∀S:set(real). ∀f g:(num → real).",
		Hypotheses: []string{
			"comm_ring_on(restrict_ring(real_ring, S))",
			"∀n:num. f(n) ∈ S",
			"∀n:num. g(n) ∈ S",
			"g(0) = &0",
		},
		Conclusion: "formal_compose(restrict_ring(real_ring, S), " +
			"    {0}, " +
			"    {0}, " +
			"    rational_series_lift(f), " +
			"    λj:num. rational_series_lift(g)) = " +
			"rational_series_lift(λn:num. formal_lagrange_term(f, g, n))",
	},
		func(
			a *Argument,
			S *Expr[Set[Real]],
			f, g *Arrow[Nat, Real],
			ring, fValues, gValues, noConstant Fact,
		) {
			a.Do(Funext())
			m := a.FixAs[Fun[Nat, Nat]]("m")
			degree := a.Have(
				"the degree of m in the variable 0 is its exponent at 0",
				"Σ_{i∈{0}} m(i) = m(0)",
				ByArith(nat_sum.Clauses, finite_set.FiniteRules, set_basic.NotInEmpty.At(a.TermAs[Nat]("0"))))
			truncated := a.Have(
				"the lift of f truncated at that degree evaluates to the lift of Σ_{j ≤ m(0)} f(j)·gʲ",
				"polynomial_algebra_eval(restrict_ring(real_ring, S), "+
					"    formal_series_ring(restrict_ring(real_ring, S), {0}), "+
					"    polynomial_algebra_const(restrict_ring(real_ring, S)), "+
					"    λi:num. rational_series_lift(g), "+
					"    formal_truncation(restrict_ring(real_ring, S), {0}, m(0), rational_series_lift(f))) = "+
					"rational_series_lift( "+
					"    λn:num. Σ_{j∈{j:num | j ≤ m(0)}} f(j) * polynomial_pow(real_add, &0, real_mul, &1, g, j, n))",
				By(ring, fValues, gValues, truncationEval.At(S, f, g, a.TermAs[Nat]("m(0)"))))
			a.Show(
				"whose coefficient at m is the Lagrange term at m(0)",
				By(
					degree,
					truncated,
					noConstant,
					FormalComposeDef.At(
						a.TermAs[RingOps[Real]]("restrict_ring(real_ring, S)"),
						a.TermAs[Set[Nat]]("{0}"),
						a.TermAs[Set[Nat]]("{0}"),
						a.TermAs[Fun[Fun[Nat, Nat], Real]]("rational_series_lift(f)"),
						a.TermAs[Fun2[Nat, Fun[Nat, Nat], Real]]("λj:num. rational_series_lift(g)"),
						m),
					LagrangeTermPowers.At(f, g, a.TermAs[Nat]("m(0)")),
					RationalSeriesLiftDef))
		}),
})}
