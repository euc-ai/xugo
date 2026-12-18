package tensor_spectrum_geometry

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/free_module"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial_algebra"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial_algebra_evaluation"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	"github.com/euc-ai/xugo/library/registry"
)

// PowerLabelsAgree — two tensors with the same labels have n-th powers with the same labels: the
// labels of a product are paired from the labels of its factors, whatever the coefficients.
var PowerLabelsAgree = powerLabelsAgreeThm{family.Add(registry.ProofEntry{
	Name: "PowerLabelsAgree",
	Key:  "prop_2721f8f9d0141bd9",
	Build: family.Theorem(Statement{
		Binders:    "∀R:ring_ops(A). ∀T X:site_tensor(A, B). ∀n:num.",
		Hypotheses: []string{"X.labels = T.labels"},
		Conclusion: "site_power(R, X, n).labels = site_power(R, T, n).labels",
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		T, X *Expr[SiteTensor[A, B]],
		n *Expr[Nat],
		sameLabels Fact,
	) {
		a.Induct(n)
		a.Base(
			"both zeroth powers are the unit",
			By(
				Normalized,
				SitePowerClauses.At(R, X, a.TermAs[Nat]("0")),
				SitePowerClauses.At(R, T, a.TermAs[Nat]("0"))))
		a.Step(
			"the labels of a product are paired from the labels of its factors",
			func(b *Argument, previous Fact) {
				b.Show(
					"X and T, and their n-th powers, have the same labels",
					Simp(Fwd(SitePowerClauses), Fwd(site_tensor.SiteProductDef), Fwd(site_tensor.SiteLabelsDef)),
					BySets(sameLabels, previous))
			})
	}),
})}

// PowerCoefficientsAreMonomials — each coefficient of the n-th power of a tensor T on the sites J is a
// monomial in the coefficients of T, counting each word of T fewer than n + 1 times, and it is the same
// monomial for every tensor X with the labels of T. A word of the next power splits into a word of T and
// a word of the n-th power, and the coefficient there is the product of the two coefficients, so one
// more occurrence of the first word raises the monomial of the second.
var PowerCoefficientsAreMonomials = powerCoefficientsAreMonomialsThm{family.Add(registry.ProofEntry{
	Name: "PowerCoefficientsAreMonomials",
	Key:  "prop_4d6226b0f0eefebb",
	Build: family.Sections(Statement{
		Binders: "∀R:comm_ring_on(A). ∀J:set(B). ∀T:site_tensor(A, B). ∀n:num. ∀z:(B → num → num).",
		Hypotheses: []string{
			"site_tensor_on(R, J, T)",
			"∀s:B. z(s) ∈ site_power(R, T, n).labels(s)",
		},
		Conclusion: "∃m:((B → num → num) → num). " +
			"    m ∈ «Counts»(«Words»(J, T.labels), suc(n)) ∧ " +
			"    (∀X:site_tensor(A, B). " +
			"        X.labels = T.labels ∧ site_tensor_on(R, J, X) ⇒ " +
			"        site_power(R, X, n).coeff(z) = monomial_eval(R, X.coeff, m))",
		Abbrev: Abbrev{
			{Name: "Counts", Text: "λW:set(B → num → num). λN:num. " +
				"    indexed_functions(W, λw:(B → num → num). 0, λw:(B → num → num). {k:num | k < N})"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		// One more occurrence of a variable of W raises a table of counts below N to one below N + 1.
		oneMoreOccurrence := ctx.Lemma(Statement{
			Binders: "∀W:set(C). ∀N:num. ∀m:(C → num). ∀w:C.",
			Hypotheses: []string{
				"w ∈ W",
				"m ∈ indexed_functions(W, λx:C. 0, λx:C. {k:num | k < N})",
			},
			Conclusion: "(λx:C. m(x) + monomial_var(w, x)) ∈ " +
				"indexed_functions(W, λx:C. 0, λx:C. {k:num | k < suc(N)})",
		}, func(
			a *Argument,
			W *Expr[Set[C]],
			N *Expr[Nat],
			m *Arrow[C, Nat],
			w *Expr[C],
			inW, counted Fact,
		) {
			below := a.Have(
				"m stays below N on W",
				"∀x:C. x ∈ W ⇒ m(x) < N",
				BySets(Normalized, counted, indexed_functions.IndexedFunctionsCoordinate))
			once := a.Have(
				"the variable w occurs at most once",
				"∀x:C. monomial_var(w, x) ≤ 1",
				Simp(Fwd(polynomial_algebra.MonomialVarDef), Fwd(free_module.DeltaAtDef)),
				ByArith())
			raised := a.Have(
				"on W one more occurrence stays below N + 1",
				"∀x:C. x ∈ W ⇒ m(x) + monomial_var(w, x) < suc(N)",
				Derive(func(b *Argument) {
					x := b.FixAs[C]("x")
					inside := b.Assume()
					b.Show(
						"add the two bounds",
						ByArith(inside, below.At(x), once.At(x)))
				}))
			padded := a.Have(
				"off W neither m nor the new occurrence counts anything",
				"∀x:C. x ∉ W ⇒ m(x) + monomial_var(w, x) = 0",
				Derive(func(b *Argument) {
					b.FixAs[C]("x")
					outside := b.Assume()
					other := b.Have(
						"x is not the variable w, which lies in W",
						"x ≠ w",
						By(Normalized, inW, outside))
					vanishes := b.Have(
						"m vanishes off W",
						"m(x) = 0",
						By(counted, outside, indexed_functions.IndexedFunctionsInactive))
					absent := b.Have(
						"w does not occur at x",
						"monomial_var(w, x) = 0",
						By(other, polynomial_algebra.MonomialVarValues.At(w)))
					b.Show(
						"so the raised count vanishes at x",
						ByArith(vanishes, absent))
				}))
			a.Show(
				"the raised count is a table of the larger family",
				Simp(Fwd(indexed_functions.IndexedFunctionsDef)),
				BySets(Normalized, padded, raised))
		})

		return ctx.Theorem(headline, func(
			a *Argument,
			R comm_ring.CommRingFact[on.R],
			J *Expr[Set[B]],
			T *Expr[SiteTensor[A, B]],
			n *Expr[Nat],
			onT Fact,
		) {
			ring := a.TermAs[RingOps[A]]("R")
			words := a.TermAs[Set[Fun2[B, Nat, Nat]]]("«Words»(J, T.labels)")
			finiteWords := a.Have(
				"T has finitely many words",
				"finite(«Words»(J, T.labels))",
				By(onT, site_tensor.WordsOfFormat.At(ring, J, T)))
			a.Induct(n)
			a.Base(
				"the zeroth power is the unit, whose coefficients are the empty monomial",
				func(b *Argument) {
					b.FixAs[Fun2[B, Nat, Nat]]("z")
					word := b.Simplified(
						b.Assume(),
						Fwd(SitePowerDef),
						Fwd(comm_monoid.MonoidPowDef),
						Fwd(site_tensor.SiteUnitDef),
						Fwd(site_tensor.SiteLabelsDef))
					zeroWord := b.Have(
						"the unit has the zero label alone, so z is the zero word",
						"z = λs:B. λk:num. 0",
						Funext(),
						By(word, set_basic.InSing))
					b.Take(b.TermAs[Fun[Fun2[B, Nat, Nat], Nat]]("λw:(B → num → num). 0"))
					b.Show(
						"the empty monomial counts nothing and evaluates to one",
						SplitConj(
							Case(
								"the zero table stays below every positive bound",
								BySets(Normalized, indexed_functions.IndexedFunctionsDef, nat_order.ZeroLessThanSuc)),
							Case(
								"the coefficients of the unit are one, the empty product",
								Derive(func(c *Argument) {
									c.FixAs[SiteTensor[A, B]]("X")
									c.Assume()
									empty := c.Have(
										"the empty monomial has empty support",
										"fun_support(0, λw:(B → num → num). 0) = ∅",
										BySets())
									c.Show(
										"the product over the empty support is one",
										Simp(
											Fwd(SitePowerDef),
											Fwd(comm_monoid.MonoidPowDef),
											Fwd(site_tensor.SiteUnitDef),
											Fwd(site_tensor.SiteCoeffDef),
											Fwd(polynomial_algebra_evaluation.MonomialEvalDef)),
										By(zeroWord, empty, finite_sum.ModuleSumEmpty))
								}))))
				})
			a.Step(
				"a word of the next power splits into a word of T and a word of the n-th power",
				func(b *Argument, previous Fact) {
					z := b.FixAs[Fun2[B, Nat, Nat]]("z")
					word := b.Assume()
					first := b.TermAs[Fun2[B, Nat, Nat]]("λs:B. λk:num. z(s, 2 * k)")
					second := b.TermAs[Fun2[B, Nat, Nat]]("λs:B. λk:num. z(s, 2 * k + 1)")
					productWord := b.Have(
						"z is a word of T times its n-th power",
						"∀s:B. z(s) ∈ site_product(R, T, site_power(R, T, n)).labels(s)",
						By(Normalized, word, SitePowerClauses.At(ring, T, n)))
					halves := b.Conjuncts(
						GroupPremises(
							productWord,
							ProductWordComponents.At(ring, T, b.TermAs[SiteTensor[A, B]]("site_power(R, T, n)"), z)),
						"the even half of z is a word of T",
						"the odd half of z is a word of the n-th power",
						"the two halves pair back to z",
						"the coefficient of z is the product of the coefficients of its halves")
					firstWord := b.Have(
						"the even half is a word of the format of T",
						"(λs:B. λk:num. z(s, 2 * k)) ∈ «Words»(J, T.labels)",
						By(onT, halves[0], LabelledWordOnSites.At(ring, J, T, first)))
					_, earlier := b.UnpackAs[Fun[Fun2[B, Nat, Nat], Nat]](
						GroupPremises(halves[1], previous.At(second)), "m")
					counted := b.Conjuncts(
						earlier,
						"m counts each word of T fewer than n + 1 times",
						"m gives the coefficient of the odd half at every tensor with the labels of T")
					b.Take(b.TermAs[Fun[Fun2[B, Nat, Nat], Nat]](
						"λw:(B → num → num). m(w) + monomial_var(λs:B. λk:num. z(s, 2 * k), w)"))
					b.Show(
						"the even half adds one occurrence to the monomial of the odd half",
						SplitConj(
							Case(
								"the raised count stays below the next bound",
								By(firstWord, counted[0], oneMoreOccurrence)),
							Case(
								"at every tensor with the labels of T the coefficient is the raised monomial",
								Derive(func(c *Argument) {
									X := c.FixAs[SiteTensor[A, B]]("X")
									format := c.Assume()
									same := c.Conjuncts(
										format,
										"X has the labels of T",
										"X is a tensor on J")
									powerLabels := c.Have(
										"the n-th power of X has the labels of the n-th power of T",
										"site_power(R, X, n).labels = site_power(R, T, n).labels",
										By(same[0], PowerLabelsAgree))
									evenAtX := c.Have(
										"the even half is a word of X",
										"∀s:B. (λk:num. z(s, 2 * k)) ∈ X.labels(s)",
										By(Normalized, same[0], halves[0]))
									oddAtX := c.Have(
										"the odd half is a word of the n-th power of X",
										"∀s:B. (λk:num. z(s, 2 * k + 1)) ∈ site_power(R, X, n).labels(s)",
										By(Normalized, powerLabels, halves[1]))
									paired := c.Have(
										"the product of X with its n-th power has the product coefficient at the paired halves",
										"site_product(R, X, site_power(R, X, n)).coeff( "+
											"    λs:B. label_pair(λk:num. z(s, 2 * k), λk:num. z(s, 2 * k + 1))) = "+
											"X.coeff(λs:B. λk:num. z(s, 2 * k)) * site_power(R, X, n).coeff(λs:B. λk:num. z(s, 2 * k + 1))",
										By(
											evenAtX,
											oddAtX,
											site_tensor.ProductCoeffPairing.At(
												ring, X, c.TermAs[SiteTensor[A, B]]("site_power(R, X, n)"), first, second)))
									product := c.Have(
										"the coefficient of z in the next power of X is the product of its halves' coefficients",
										"site_power(R, X, suc(n)).coeff(z) = "+
											"X.coeff(λs:B. λk:num. z(s, 2 * k)) * site_power(R, X, n).coeff(λs:B. λk:num. z(s, 2 * k + 1))",
										By(Normalized, SitePowerClauses.At(ring, X, n), halves[2], paired))
									monomial := c.Have(
										"m is a monomial over the words of T",
										"m ∈ monomials(«Words»(J, T.labels))",
										By(finiteWords, counted[0], polynomial_algebra.ExponentTablesAreMonomials, set_basic.SubsetDef))
									values := c.Have(
										"the coefficients of X lie in R",
										"∀w:(B → num → num). X.coeff(w) ∈ R.carrier",
										By(R, same[1], site_tensor.OnCoeffIn))
									shifted := c.Have(
										"one more occurrence of the even half multiplies the monomial by its coefficient",
										"monomial_eval(R, "+
											"    X.coeff, "+
											"    λw:(B → num → num). m(w) + monomial_var(λs:B. λk:num. z(s, 2 * k), w)) = "+
											"X.coeff(λs:B. λk:num. z(s, 2 * k)) * monomial_eval(R, X.coeff, m)",
										By(R, values, monomial, Where(polynomial_algebra_evaluation.MonomialEvalShift, "S", words)))
									c.Show(
										"the odd half's coefficient is the monomial m at X",
										By(product, shifted, format, counted[1].At(X)))
								}))))
				})
		})
	}),
})}
