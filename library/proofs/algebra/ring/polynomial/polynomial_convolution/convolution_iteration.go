package polynomial_convolution

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/free_module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/submodule"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/homogeneous_polynomial"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial_algebra"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial_algebra_evaluation"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_ring"
	"github.com/euc-ai/xugo/library/proofs/iterate/nat/nat_sum"
	"github.com/euc-ai/xugo/library/proofs/nat_num/weak_compositions"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// ConvolutionIteratedSpan gives an integral spanning criterion for a bidegree.
// Each extraction lowers the two input degrees by one and raises the output
// degree by one. The threshold is needed only when extracting a factor.
var ConvolutionIteratedSpan = convolutionIteratedSpanThm{family.Add(registry.ProofEntry{
	Name: "ConvolutionIteratedSpan",
	Key:  "prop_d51dc8a87ffe2fcd",
	Build: family.Theorem(Statement{
		Binders: "∀k:num.",
		Conclusion: "∃B:num. ∀a b d:num. ∀N:set((num → num) → int). " +
			"    submodule(int_ring, «convModule», N) ∧ " +
			"    (d = 0 ∨ (B ≤ a ∧ B ≤ b)) ∧ " +
			"    (∀w v:(num → num). " +
			"        w ∈ weak_compositions(2 * k - 1, d) ∧ v ∈ «bigrade»(a, b) ⇒ «convProd»(w, v) ∈ N) ⇒ " +
			"    ∀μ:(num → num). μ ∈ «bigrade»(a + d, b + d) ⇒ «convBasis»(μ) ∈ N",
		Abbrev: Abbrev{
			{Name: "raise", Text: "λw:(num → num). λj i:num. w(i) + monomial_var(j, i)"},
			{Name: "terms", Text: "λG:(num → (num → num) → int). λj:num. «convRing».mul(«convCoeff»(j), G(j))"},
			{Name: "weighted", Text: "λw:(num → num). λG:(num → (num → num) → int). λj:num. " +
				"    «convRing».mul(«convPowers»(w), «terms»(G, j))"},
		},
	},
		func(d *Argument, k *Expr[Nat]) {
			type exponent = Fun[Nat, Nat]
			type polynomial = IntegerPolynomial
			algebra := d.Have(
				"The integer polynomial ring is commutative",
				"comm_ring_on(«convRing»)",
				By(polynomial_algebra.PolynomialAlgebraCommRingOn.Read(int_ring.CommRingOn)))
			coefficients := d.Have(
				"Each diagonal sum belongs to the polynomial ring",
				"∀m:num. «convCoeff»(m) ∈ «convRing».carrier",
				By(ConvolutionPolynomialCoefficients.At(k)))
			R := d.TermAs[RingOps[polynomial]]("«convRing»")
			integers := d.Have(
				"Let the integers act through constant polynomials",
				"module_on(int_ring, «convModule»)",
				By(ConvolutionIntegerModule.At(k)))
			increment := d.Have(
				"Increasing a single exponent adds one to the total degree",
				Statement{
					Binders:    "∀n q j:num. ∀w:(num → num).",
					Hypotheses: []string{"w ∈ weak_compositions(n, q)", "j < n"},
					Conclusion: "«raise»(w, j) ∈ weak_compositions(n, q + 1)",
				},
				Derive(func(e *Argument) {
					n := e.FixAs[Nat]("n")
					e.FixAs[Nat]("q")
					j := e.FixAs[Nat]("j")
					w := e.FixAs[exponent]("w")
					within := e.Assume()
					interval := e.Have(
						"The presence of j makes the interval nonempty",
						"{i:num | i < n} = {i:num | i ≤ n - 1}",
						Simp(Fwd(set_basic.Extension)),
						ByArith(within))
					unit := e.Have(
						"The exponent of a single variable contributes one",
						"sum({i:num | i < n}, monomial_var(j)) = 1",
						interval.Rw(),
						ByArith(within, homogeneous_polynomial.VariableMonomialDegree.At(e.TermAs[Nat]("n - 1"), j)))
					outside := e.Have(
						"The added exponent vanishes beyond the interval",
						"∀i:num. n ≤ i ⇒ monomial_var(j, i) = 0",
						Simp(Fwd(polynomial_algebra.MonomialVarDef), Fwd(free_module.DeltaAtDef)),
						ByArith(within))
					e.Show(
						"Add the two exponent sums over the same interval",
						Simp(Fwd(weak_compositions.WeakCompositionsDef)),
						ByArith(
							outside,
							unit,
							e.Unfolded(within, weak_compositions.WeakCompositionsDef),
							num_segment.FiniteBelowStrict.At(n),
							nat_sum.Add.At(w, e.TermAs[exponent]("monomial_var(j)"), e.TermAs[Set[Nat]]("{i:num | i < n}"))))
				}))
			outputs := d.TermAs[Set[Nat]]("«convOutputs»")
			count := d.TermAs[Nat]("2 * k - 1")
			C := d.TermAs[Fun[Nat, polynomial]]("«convCoeff»")
			powers := d.Have(
				"Every output monomial evaluates to a polynomial",
				Statement{
					Binders:    "∀q:num. ∀w:(num → num).",
					Hypotheses: []string{"w ∈ weak_compositions(2 * k - 1, q)"},
					Conclusion: "«convPowers»(w) ∈ «convRing».carrier",
				},
				Derive(func(e *Argument) {
					q := e.FixAs[Nat]("q")
					w := e.FixAs[exponent]("w")
					composition := e.Assume()
					e.Show(
						"Evaluate the finitely supported product of convolution coefficients",
						By(
							algebra,
							WeakCompositionMonomial.At(count, q, w),
							coefficients,
							composition,
							polynomial_algebra_evaluation.MonomialEvalIn.At(R, outputs, C, w)))
				}))
			shift := d.Have(
				"Absorb one convolution coefficient into the output monomial",
				Statement{
					Binders:    "∀q j:num. ∀w:(num → num). ∀P:((num → num) → int).",
					Hypotheses: []string{"w ∈ weak_compositions(2 * k - 1, q)", "P ∈ «convRing».carrier"},
					Conclusion: "«convRing».mul(«convPowers»(w), «convRing».mul(«convCoeff»(j), P)) = " +
						"«convRing».mul(«convPowers»(«raise»(w, j)), P)",
				},
				Derive(func(e *Argument) {
					q := e.FixAs[Nat]("q")
					j := e.FixAs[Nat]("j")
					w := e.FixAs[exponent]("w")
					P := e.FixAs[polynomial]("P")
					data := e.Assume()
					multiply := e.Have(
						"Raising exponent j multiplies the value by the corresponding coefficient",
						"«convPowers»(«raise»(w, j)) = «convRing».mul(«convCoeff»(j), «convPowers»(w))",
						By(
							algebra,
							WeakCompositionMonomial.At(count, q, w),
							coefficients,
							data,
							polynomial_algebra_evaluation.MonomialEvalShift.At(R, outputs, C, w, j)))
					L := e.TermAs[polynomial]("«convPowers»(w)")
					factor := e.TermAs[polynomial]("«convCoeff»(j)")
					e.Show(
						"Commute the two factors and reassociate the product",
						multiply.Rw(),
						By(
							powers.At(q, w),
							coefficients.At(j),
							data,
							ring.MulAssocOn.Read(comm_ring.RingOn.Read(algebra)).AsFact().At(L, factor, P),
							comm_ring.MulCommOn.Read(algebra).AsFact().At(L, factor)))
				}))

			B, expand := d.UnpackAs[Nat](ConvolutionHomogeneousStep.At(k), "B")
			d.Take(B)
			d.FixAs[Nat]("a")
			d.FixAs[Nat]("b")
			degree := d.FixAs[Nat]("d")
			N := d.FixAs[Set[polynomial]]("N")
			assumptions := d.Conjuncts(
				d.Assume(),
				"N is an integer submodule",
				"A positive output degree requires both residual degrees to reach B",
				"Every product of the prescribed degrees belongs to N")
			sub, threshold, generators := assumptions[0], assumptions[1], assumptions[2]
			iteration := d.Have(
				"With q factors already extracted, the two remaining degrees exceed the residual degrees by p",
				Statement{
					Binders: "∀p q:num. ∀w μ:(num → num).",
					Hypotheses: []string{
						"p + q = d",
						"w ∈ weak_compositions(2 * k - 1, q)",
						"μ ∈ «bigrade»(a + p, b + p)",
					},
					Conclusion: "«convProd»(w, μ) ∈ N",
				},
				Derive(func(e *Argument) {
					e.Induct("p")
					e.Base(
						"With no factors left to extract, the given monomial test applies",
						func(c *Argument) {
							c.FixAs[Nat]("q")
							w := c.FixAs[exponent]("w")
							μ := c.FixAs[exponent]("μ")
							degrees := c.Assume()
							c.Show(
								"The output degree is already d",
								ByArith(degrees, generators.At(w, μ)))
						})
					e.Step(
						"Extract one coefficient and apply induction to each homogeneous multiplier",
						func(c *Argument, previous Fact) {
							q := c.FixAs[Nat]("q")
							w := c.FixAs[exponent]("w")
							μ := c.FixAs[exponent]("μ")
							degrees := c.Assume()
							next := c.Have(
								"One further extraction keeps both degrees above or at the threshold",
								"B ≤ a + p ∧ B ≤ b + p ∧ p + (q + 1) = d",
								ByArith(degrees, threshold))
							u, v := c.TermAs[Nat]("a + p"), c.TermAs[Nat]("b + p")
							_, expansion := c.ObtainAs[Fun[Nat, polynomial]](
								"Expand the input monomial with multipliers of the next bidegree",
								"∃G:(num → (num → num) → int). "+
									"    (∀j:num. j < 2 * k - 1 ⇒ G(j) ∈ «convRing».carrier ∧ «biPart»(a + p, b + p, G(j)) = G(j)) ∧ "+
									"    «convBasis»(μ) = module_sum(«convRing».add, «convRing».zero, «convOutputs», «terms»(G))",
								ByArith(next, degrees, expand.At(μ, u, v)))
							parts := c.Conjuncts(
								expansion,
								"Each multiplier is homogeneous of the required bidegree",
								"Their weighted sum recovers the monomial")
							multipliers, identity := parts[0], parts[1]
							accepted := c.Have(
								"After multiplication by the current output monomial every summand belongs to N",
								"∀j:num. j ∈ «convOutputs» ⇒ «weighted»(w, G, j) ∈ N",
								Derive(func(h *Argument) {
									j := h.FixAs[Nat]("j")
									index := h.Assume()
									raised := h.Have(
										"The new output exponent has degree q + 1",
										"«raise»(w, j) ∈ weak_compositions(2 * k - 1, q + 1)",
										By(index, degrees, increment.At(count, q, j, w)))
									newDegree := h.TermAs[Nat]("q + 1")
									newExponent := h.TermAs[exponent]("«raise»(w, j)")
									test := h.Have(
										"Induction handles every monomial of the multiplier's bidegree",
										"∀ν:(num → num). ν ∈ «bigrade»(a + p, b + p) ⇒ «convProd»(«raise»(w, j), ν) ∈ N",
										Derive(func(f *Argument) {
											ν := f.FixAs[exponent]("ν")
											grade := f.Assume()
											f.Show(
												"Transfer one unit from p to the output degree",
												By(grade, raised, next, previous.At(newDegree, newExponent, ν)))
										}))
									P := h.TermAs[polynomial]("G(j)")
									product := h.Have(
										"The monomial test extends by integer linearity to the whole multiplier",
										"«convRing».mul(«convPowers»(«raise»(w, j)), G(j)) ∈ N",
										By(
											sub,
											raised,
											powers.At(newDegree, newExponent),
											index,
											multipliers.At(j),
											test,
											ConvolutionHomogeneousSpan.At(k, u, v, N, h.TermAs[polynomial]("«convPowers»(«raise»(w, j))"), P)))
									h.Show(
										"The raised exponent accounts for the extracted coefficient",
										By(product, index, multipliers.At(j), degrees, shift.At(q, j, w, P)))
								}))
							finite := c.Have(
								"There are finitely many outputs",
								"finite(«convOutputs»)",
								By(num_segment.FiniteBelowStrict))
							products := c.Have(
								"The summands in the expansion are polynomials",
								"∀j:num. j ∈ «convOutputs» ⇒ «terms»(G, j) ∈ «convRing».carrier",
								BySets(coefficients, multipliers, comm_ring.MulIn.Read(algebra)))
							sum := c.Have(
								"The submodule contains the sum of the weighted terms",
								"module_sum(«convModule».add, «convModule».zero, «convOutputs», «weighted»(w, G)) ∈ N",
								By(
									finite,
									accepted,
									sub,
									submodule.SubmoduleModuleSum.Read(integers).At(
										N, outputs, c.TermAs[Fun[Nat, polynomial]]("«weighted»(w, G)"))))
							distribute := c.Have(
								"Distribute the current output monomial over the expansion",
								"«convProd»(w, μ) = "+
									"module_sum(«convModule».add, «convModule».zero, «convOutputs», «weighted»(w, G))",
								Simp(Fwd(module_record.ScalarRestrictionDef), Fwd(module_record.RegularModuleDef)),
								By(
									finite,
									products,
									identity,
									degrees,
									powers.At(q, w),
									ring.LeftDistribSumOn.Read(comm_ring.RingOn.Read(algebra)).AsFact().At(
										outputs, c.TermAs[polynomial]("«convPowers»(w)"), c.TermAs[Fun[Nat, polynomial]]("«terms»(G)"))))
							c.Show(
								"The weighted sum is the desired product",
								distribute.Rw(),
								By(sum))
						})
				}))

			μ := d.FixAs[exponent]("μ")
			grade := d.Assume()
			zero := d.TermAs[exponent]("λi:num. 0")
			empty := d.Have(
				"Begin with no output factors",
				"(λi:num. 0) ∈ weak_compositions(2 * k - 1, 0)",
				Simp(Fwd(weak_compositions.WeakCompositionsDef)),
				By(num_segment.FiniteBelowStrict.At(count), nat_sum.EqZero.At(outputs, zero)))
			unit := d.Have(
				"The empty output product is the unit polynomial",
				"«convPowers»(λi:num. 0) = «convRing».one",
				Derive(func(c *Argument) {
					support := c.Have(
						"Every exponent is zero",
						"fun_support(0, λi:num. 0) = ∅",
						Simp(Fwd(functions.FunSupportDef)),
						BySets())
					c.Show(
						"Evaluate the empty product",
						Unfold(polynomial_algebra_evaluation.MonomialEvalDef),
						support.Rw(),
						By(finite_sum.ModuleSumEmpty))
				}))
			basis := d.Have(
				"The given exponent indexes a basis polynomial",
				"«convBasis»(μ) ∈ «convRing».carrier",
				Simp(
					Fwd(polynomial_algebra.PolynomialAlgebraRingDef),
					Fwd(polynomial_algebra.PolynomialAlgebraDef)),
				By(grade, free_module.DeltaAtIn.Read(int_ring.CommRingOn)))
			initial := d.Have(
				"Start the induction with all d factors still to extract",
				"«convProd»(λi:num. 0, μ) ∈ N",
				ByArith(grade, empty, iteration.At(degree, d.TermAs[Nat]("0"), zero, μ)))
			d.Show(
				"Remove the unit factor",
				By(
					unit,
					basis,
					initial,
					ring.OneMulOn.Read(comm_ring.RingOn.Read(algebra)).AsFact().At(
						d.TermAs[polynomial]("«convBasis»(μ)"))))
		}),
})}
