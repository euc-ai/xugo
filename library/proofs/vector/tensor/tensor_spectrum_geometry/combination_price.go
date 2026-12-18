package tensor_spectrum_geometry

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/function_module"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/real/real_ring"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/asymptotic_spectrum"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	"github.com/euc-ai/xugo/library/registry"
)

// ScalarMultipleRestricts — on a nonempty set of sites a tensor restricts to its multiple by any scalar
// c: acting at one active site by c times the identity keeps the labels and scales every coefficient
// by c, since each coefficient of the action is a sum over the labels at that site with one nonzero
// term.
var ScalarMultipleRestricts = scalarMultipleRestrictsThm{family.Add(registry.ProofEntry{
	Name: "ScalarMultipleRestricts",
	Key:  "prop_8d8538cfc98077fe",
	Build: family.Theorem(Statement{
		Binders: "∀R:comm_ring_on(A). ∀J:set(B). ∀T:site_tensor(A, B). ∀c:A.",
		Hypotheses: []string{
			"J ≠ ∅",
			"site_tensor_on(R, J, T)",
			"c ∈ R.carrier",
		},
		Conclusion: "∃V:site_tensor(A, B). " +
			"    site_restriction(R, J, V, T) ∧ " +
			"    V.labels = T.labels ∧ " +
			"    (∀w:(B → num → num). (∀s:B. w(s) ∈ T.labels(s)) ⇒ V.coeff(w) = c * T.coeff(w))",
	}, func(
		a *Argument,
		R comm_ring.CommRingFact[on.R],
		J *Expr[Set[B]],
		T *Expr[SiteTensor[A, B]],
		c *Expr[A],
		nonempty, onT, cIn Fact,
	) {
		_, active := a.ObtainAs[B](
			"choose an active site",
			"∃s:B. s ∈ J",
			BySets(nonempty),
			Named("s"))
		finiteLabels := a.Have(
			"the active site has finitely many labels",
			"finite(T.labels(s))",
			By(onT, site_tensor.OnLabelsFinite))
		diagonal := a.Have(
			"the matrix c times the identity has its entries in R",
			"∀v u:(num → num). (λx:(num → num). λy:(num → num). COND(x = y, c, R.zero))(v, u) ∈ R.carrier",
			Derive(func(b *Argument) {
				b.FixAs[Fun[Nat, Nat]]("v")
				b.FixAs[Fun[Nat, Nat]]("u")
				b.Cases(b.TermAs[Bool]("v = u"))
				b.When(
					"on the diagonal the entry is c",
					func(d *Argument, same Fact) {
						d.Show(
							"c lies in R",
							By(Normalized, same, cIn))
					})
				b.Otherwise(
					"off the diagonal the entry is zero",
					func(d *Argument, different Fact) {
						d.Show(
							"zero lies in R",
							By(different, R, comm_ring.ZeroIn))
					})
			}))
		a.Take(a.TermAs[SiteTensor[A, B]](
			"site_map(R, s, T.labels(s), λv:(num → num). λu:(num → num). COND(v = u, c, R.zero), T)"))
		a.Show(
			"acting by c times the identity at the active site scales T by c",
			SplitConjAll(
				Case(
					"an action at one site is a restriction",
					By(finiteLabels, diagonal, active, onT, site_tensor.RestrictionRefl, site_tensor.RestrictionMap)),
				Case(
					"the action keeps the labels",
					Simp(Fwd(site_tensor.SiteMapDef), Fwd(site_tensor.SiteLabelsDef)),
					Funext(),
					Derive(func(b *Argument) {
						b.Fix("t")
						b.Fix("v")
						b.Cases(b.TermAs[Bool]("t = s"))
						b.When(
							"the active site keeps its labels",
							func(d *Argument, atActive Fact) {
								d.Show(
									"its labels are unchanged",
									By(Normalized, atActive))
							})
						b.Otherwise(
							"every other site keeps its labels",
							func(d *Argument, elsewhere Fact) {
								d.Show(
									"the action leaves it alone",
									By(elsewhere))
							})
					})),
				Case(
					"each coefficient is c times the coefficient of T",
					Derive(func(b *Argument) {
						b.FixAs[Fun2[B, Nat, Nat]]("w")
						word := b.Assume()
						replaced := b.Have(
							"replacing the label at the active site gives a coefficient of T in R",
							"∀u:(num → num). T.coeff(λt:B. COND(t = s, u, w(t))) ∈ R.carrier",
							By(R, onT, site_tensor.OnCoeffIn))
						termsIn := b.Have(
							"the terms of the action lie in R",
							"∀u:(num → num). "+
								"    (λu:(num → num). COND(w(s) = u, c, R.zero) * T.coeff(λt:B. COND(t = s, u, w(t))))(u) ∈ "+
								"    R.carrier",
							By(R, diagonal, replaced, comm_ring.MulIn))
						zeroTerms := b.Have(
							"every label other than the one w uses contributes zero",
							Statement{
								Binders:    "∀u:(num → num).",
								Hypotheses: []string{"u ≠ w(s)"},
								Conclusion: "(λu:(num → num). COND(w(s) = u, c, R.zero) * T.coeff(λt:B. COND(t = s, u, w(t))))( " +
									"    u) = " +
									"R.zero",
							},
							By(R, replaced, comm_ring.MulLeftZeroOn))
						terms := b.Have(
							"in particular at the labels of the active site the terms lie in R",
							Statement{
								Binders:    "∀u:(num → num).",
								Hypotheses: []string{"u ∈ T.labels(s)"},
								Conclusion: "(λu:(num → num). COND(w(s) = u, c, R.zero) * T.coeff(λt:B. COND(t = s, u, w(t))))( " +
									"    u) ∈ " +
									"R.carrier",
							},
							By(termsIn))
						offDiagonal := b.Have(
							"and the terms at its other labels vanish",
							Statement{
								Binders: "∀u:(num → num).",
								Hypotheses: []string{
									"u ∈ T.labels(s)",
									"u ≠ w(s)",
								},
								Conclusion: "(λu:(num → num). COND(w(s) = u, c, R.zero) * T.coeff(λt:B. COND(t = s, u, w(t))))( " +
									"    u) = " +
									"R.zero",
							},
							By(zeroTerms))
						label := b.Have(
							"w uses a label of T at the active site",
							"w(s) ∈ T.labels(s)",
							By(word))
						singleTerm := b.Have(
							"so the sum over the labels is its term at the label of w",
							"module_sum(R.add, "+
								"    R.zero, "+
								"    T.labels(s), "+
								"    λu:(num → num). COND(w(s) = u, c, R.zero) * T.coeff(λt:B. COND(t = s, u, w(t)))) = "+
								"(λu:(num → num). COND(w(s) = u, c, R.zero) * T.coeff(λt:B. COND(t = s, u, w(t))))(w(s))",
							By(
								finiteLabels,
								label,
								terms,
								offDiagonal,
								finite_sum.ModuleSumAtOneIndex.Read(comm_ring.AddMonoidOn.Read(R))))
						unchanged := b.Have(
							"putting back the label of w gives w",
							"(λt:B. COND(t = s, w(s), w(t))) = w",
							Funext(),
							Derive(func(d *Argument) {
								d.Fix("t")
								d.Cases(d.TermAs[Bool]("t = s"))
								d.When(
									"at the active site the label put back is the label of w",
									func(e *Argument, atActive Fact) {
										e.Show(
											"it is w(s)",
											By(Normalized, atActive))
									})
								d.Otherwise(
									"elsewhere w is unchanged",
									func(e *Argument, elsewhere Fact) {
										e.Show(
											"it is w(t)",
											By(elsewhere))
									})
							}))
						b.Show(
							"the coefficient of the action at w is c times that of T",
							Simp(Fwd(site_tensor.SiteMapDef), Fwd(site_tensor.SiteCoeffDef)),
							By(word, singleTerm, unchanged, label))
					}))))
	}),
})}

// FiniteSumPriceBound — on a nonempty set of sites, a sum of finitely many tensors X(i), i ∈ E, with
// the labels of V, each priced at most f(U), is a tensor with the labels of V priced at most
// (card(E) + 1)·f(U). By induction on E: the empty sum is the zero tensor, of price zero, and a new
// summand restricts the sum from the direct sum, whose price is the sum of the two prices.
var FiniteSumPriceBound = finiteSumPriceBoundThm{family.Add(registry.ProofEntry{
	Name: "FiniteSumPriceBound",
	Key:  "prop_19ca0d8a4917ce24",
	Build: family.Theorem(Statement{
		Binders: "∀R:comm_ring_on(A). " +
			"∀J:set(B). " +
			"∀V U:site_tensor(A, B). " +
			"∀f:(site_tensor(A, B) → real). " +
			"∀E:set(C). " +
			"∀X:(C → site_tensor(A, B)).",
		Hypotheses: []string{
			"J ≠ ∅",
			"site_tensor_on(R, J, V)",
			"site_tensor_on(R, J, U)",
			"asymptotic_spectrum(R, J, f)",
			"finite(E)",
			"∀i:C. i ∈ E ⇒ site_tensor_on(R, J, X(i)) ∧ X(i).labels = V.labels ∧ f(X(i)) ≤ f(U)",
		},
		Conclusion: "∃W:site_tensor(A, B). " +
			"    site_tensor_on(R, J, W) ∧ " +
			"    W.labels = V.labels ∧ " +
			"    (∀w:(B → num → num). " +
			"        (∀s:B. w(s) ∈ V.labels(s)) ⇒ " +
			"        W.coeff(w) = module_sum(R.add, R.zero, E, λe:C. X(e).coeff(w))) ∧ " +
			"    f(W) ≤ &suc(card(E)) * f(U)",
	}, func(
		a *Argument,
		R comm_ring.CommRingFact[on.R],
		J *Expr[Set[B]],
		V, U *Expr[SiteTensor[A, B]],
		f *Arrow[SiteTensor[A, B], Real],
		E *Expr[Set[C]],
		nonempty, onV, onU, spectrum, finiteE Fact,
	) {
		a.Show(
			"by induction on the finite index set",
			ByInduction(finite_set.FiniteInductStrong.Inst[C](), finiteE,
				Case(
					"the empty sum is the zero tensor, of price zero",
					Derive(func(b *Argument) {
						b.FixAs[Fun[C, SiteTensor[A, B]]]("X")
						b.Assume()
						zero := b.TermAs[SiteTensor[A, B]]("site_tensor_of(V.labels, λw:(B → num → num). R.zero)")
						zeroOn := b.Have(
							"the zero tensor with the labels of V is a tensor on J",
							"site_tensor_on(R, J, site_tensor_of(V.labels, λw:(B → num → num). R.zero))",
							Simp(
								Fwd(site_tensor.SiteTensorOnDef),
								Fwd(site_tensor.SiteLabelsDef),
								Fwd(site_tensor.SiteCoeffDef)),
							By(R, onV, site_tensor.SiteTensorOnDef, comm_ring.ZeroIn))
						zeroCoefficients := b.Have(
							"its coefficients are zero",
							"∀w:(B → num → num). site_tensor_of(V.labels, λw:(B → num → num). R.zero).coeff(w) = R.zero",
							By(site_tensor.SiteCoeffDef))
						zeroPrice := b.Have(
							"so its price is zero",
							"f(site_tensor_of(V.labels, λw:(B → num → num). R.zero)) = &0",
							By(R, spectrum, zeroOn, zeroCoefficients, asymptotic_spectrum.SpectralZero))
						b.Take(zero)
						b.Show(
							"the zero tensor is the empty sum",
							SplitConjAll(
								Case(
									"it is a tensor on J",
									By(zeroOn)),
								Case(
									"it has the labels of V",
									By(site_tensor.SiteLabelsDef)),
								Case(
									"its coefficients are the empty sums",
									By(zeroCoefficients, finite_sum.ModuleSumEmpty)),
								Case(
									"its price zero is at most f(U)",
									Derive(func(c *Argument) {
										nonnegative := c.Have(
											"prices are nonnegative",
											"&0 ≤ f(U)",
											By(spectrum, onU, asymptotic_spectrum.SpectralNonneg))
										c.Show(
											"so zero is below f(U)",
											ByArith(zeroPrice, nonnegative))
									}))))
					})),
				Case(
					"one more summand adds at most f(U) to the price",
					Derive(func(b *Argument) {
						b.FixAs[C]("x")
						b.FixAs[Set[C]]("s")
						induction := b.Conjuncts(
							b.Assume(),
							"s is finite",
							"the sums over s are bounded")
						finiteS, previous := induction[0], induction[1]
						X := b.FixAs[Fun[C, SiteTensor[A, B]]]("X")
						summands := b.Assume()
						earlier := b.Have(
							"the summands over s have the labels of V and price at most f(U)",
							"∀i:C. i ∈ s ⇒ site_tensor_on(R, J, X(i)) ∧ X(i).labels = V.labels ∧ f(X(i)) ≤ f(U)",
							BySets(Normalized, summands, set_basic.InInsert))
						W, sum := b.ObtainAs[SiteTensor[A, B]](
							"take the sum W over s",
							"∃W:site_tensor(A, B). "+
								"    site_tensor_on(R, J, W) ∧ "+
								"    W.labels = V.labels ∧ "+
								"    (∀w:(B → num → num). "+
								"        (∀i:B. w(i) ∈ V.labels(i)) ⇒ "+
								"        W.coeff(w) = module_sum(R.add, R.zero, s, λe:C. X(e).coeff(w))) ∧ "+
								"    f(W) ≤ &suc(card(s)) * f(U)",
							By(earlier, previous.At(X)),
							Named("W"))
						sumFacts := b.Conjuncts(
							sum,
							"W is a tensor on J",
							"W has the labels of V",
							"W has the summed coefficients",
							"W is priced at most card(s) + 1 copies of f(U)")
						b.Cases(b.TermAs[Bool]("x ∈ s"))
						b.When(
							"an index already present leaves the sum unchanged",
							func(c *Argument, present Fact) {
								absorbed := c.Have(
									"inserting x into s changes nothing",
									"insert(x, s) = s",
									BySets(present))
								c.Show(
									"the sum over s serves",
									absorbed.Rw(),
									Witness(W),
									By(sum))
							})
						b.Otherwise(
							"a new index adds the summand X(x) to the sum",
							func(c *Argument, fresh Fact) {
								inserted := c.Have(
									"x is an index of the enlarged set",
									"x ∈ insert(x, s)",
									By(set_basic.InInsert))
								newSummand := c.Conjuncts(
									GroupPremises(inserted, summands.At(c.TermAs[C]("x"))),
									"X(x) is a tensor on J",
									"X(x) has the labels of V",
									"X(x) is priced at most f(U)")
								newOn, newLabels, newPrice := newSummand[0], newSummand[1], newSummand[2]
								belowDirect := c.Have(
									"the sum restricts from the direct sum",
									"site_restriction(R, J, site_sum(R, X(x), W), site_direct_sum(R, J, X(x), W))",
									By(R, nonempty, newOn, sumFacts[0], sumFacts[1], newLabels, site_tensor.SumBelowDirectSum))
								sumPrice := c.Have(
									"so its price is at most that of the direct sum",
									"f(site_sum(R, X(x), W)) ≤ f(site_direct_sum(R, J, X(x), W))",
									By(spectrum, belowDirect, asymptotic_spectrum.SpectralMonotone))
								directPrice := c.Have(
									"which is the sum of the two prices",
									"f(site_direct_sum(R, J, X(x), W)) = f(X(x)) + f(W)",
									By(spectrum, newOn, sumFacts[0], asymptotic_spectrum.SpectralDirectSum))
								count := c.Have(
									"a fresh index adds one to the count",
									"card(insert(x, s)) = suc(card(s))",
									By(finiteS, fresh, cardinality.CardClauses))
								c.Take(c.TermAs[SiteTensor[A, B]]("site_sum(R, X(x), W)"))
								c.Show(
									"the sum of X(x) and W is the sum over the enlarged set",
									SplitConjAll(
										Case(
											"it is a tensor on J",
											By(R, belowDirect, site_tensor.RestrictionOn)),
										Case(
											"it has the labels of V",
											By(newLabels, site_tensor.SiteSumDef, site_tensor.SiteLabelsDef)),
										Case(
											"its coefficients gain the term of X(x)",
											Derive(func(d *Argument) {
												w := d.FixAs[Fun2[B, Nat, Nat]]("w")
												word := d.Assume()
												newCoefficient := d.Have(
													"the new coefficient lies in R",
													"X(x).coeff(w) ∈ R.carrier",
													By(R, newOn, site_tensor.OnCoeffIn))
												oldCoefficients := d.Have(
													"the old coefficients lie in R",
													"∀e:C. e ∈ s ⇒ X(e).coeff(w) ∈ R.carrier",
													By(Normalized, R, earlier, site_tensor.OnCoeffIn))
												gained := d.Have(
													"the sum over the enlarged set gains the new term",
													"module_sum(R.add, R.zero, insert(x, s), λe:C. X(e).coeff(w)) = "+
														"X(x).coeff(w) + module_sum(R.add, R.zero, s, λe:C. X(e).coeff(w))",
													By(
														finiteS,
														fresh,
														newCoefficient,
														oldCoefficients,
														finite_sum.ModuleSumInsert.Read(comm_ring.AddMonoidOn.Read(R))))
												d.Show(
													"the coefficient of a sum of tensors is the sum of coefficients",
													Simp(Fwd(site_tensor.SiteSumDef), Fwd(site_tensor.SiteCoeffDef), Fwd(function_module.FunAddDef)),
													By(word, sumFacts[2].At(w), gained))
											})),
										Case(
											"its price gains at most one copy of f(U)",
											ByArith(sumPrice, directPrice, sumFacts[3], newPrice, count, real_ring.OfNumSuc))))
							})
					}))))
	}),
})}
