package tensor_spectrum_geometry

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/free_module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_dimension"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial_algebra"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial_algebra_evaluation"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/real/real_exp_log"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/asymptotic_spectrum"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	"github.com/euc-ai/xugo/library/registry"
)

// Degeneration — on a nonempty set J of sites over a field F, a tensor T in the polynomial closure of
// the restrictions of U with its labels — every polynomial in the coefficients that vanishes at them
// vanishes at T — is priced by every spectral point f at most f(U). The coefficients of the n-th power
// of a tensor are monomials of degree at most n in its coefficients, the same monomials for every tensor
// with its labels; the closure puts the table of these monomials at T in the span of their tables at
// the restrictions, so the n-th power of T is a combination of at most (n + 1)^card(words) n-th powers
// of restrictions of U. Scaled, each restricts from the n-th power of U, and their sum costs at most
// one copy of it more than their number: f(T)ⁿ ≤ k·f(U)ⁿ with k polynomial in n, whence f(T) ≤ f(U).
var Degeneration = degenerationThm{family.Add(registry.ProofEntry{
	Name: "Degeneration",
	Reading: "In a fixed format the spectral upper bound for " +
		"restrictions of a tensor extends to their Zariski closure.",
	Key: "prop_e6a16815d67da503",
	Build: family.Sections(Statement{
		Binders: "∀R:ring_ops(A). " +
			"∀J:set(B). " +
			"∀F:field_ops(A). " +
			"∀f:(site_tensor(A, B) → real). " +
			"∀T U:site_tensor(A, B).",
		Hypotheses: []string{
			"J ≠ ∅",
			"site_tensor_on(R, J, T)",
			"site_tensor_on(R, J, U)",
			"R = field_ring(F)",
			"field_on(F)",
			"asymptotic_spectrum(R, J, f)",
			"∀p:(((B → num → num) → num) → A). " +
				"    finite(fun_support(R.zero, p)) ∧ " +
				"    (∀w:((B → num → num) → num). " +
				"        p(w) ∈ R.carrier ∧ (p(w) ≠ R.zero ⇒ finite(fun_support(0, w)))) ∧ " +
				"    (∀X:site_tensor(A, B). " +
				"        X.labels = T.labels ∧ site_restriction(R, J, X, U) ⇒ " +
				"        polynomial_algebra_eval(R, R, λa:A. a, X.coeff, p) = R.zero) ⇒ " +
				"    polynomial_algebra_eval(R, R, λa:A. a, T.coeff, p) = R.zero",
		},
		Conclusion: "f(T) ≤ f(U)",
		Abbrev: Abbrev{
			{Name: "Counts", Text: "λW:set(B → num → num). λN:num. " +
				"    indexed_functions(W, λw:(B → num → num). 0, λw:(B → num → num). {k:num | k < N})"},
			{Name: "copyDegree", Text: "λJ:set(B). λT:site_tensor(A, B). suc(card(«Words»(J, T.labels)))"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		// The table of monomial values at θ, padded by zero off L, is a vector of R^L, and pairing a
		// coefficient table p of R^L with it evaluates the polynomial p at θ.
		evaluationTable := ctx.Lemma(Statement{
			Binders: "∀R:comm_ring_on(A). ∀S:set(D). ∀L:set(D → num). ∀θ:(D → A).",
			Hypotheses: []string{
				"finite(L)",
				"L ⊆ monomials(S)",
				"∀x:D. x ∈ S ⇒ θ(x) ∈ R.carrier",
			},
			Conclusion: "(λm:(D → num). COND(m ∈ L, monomial_eval(R, θ, m), R.zero)) ∈ " +
				"free_module_record(R, L).carrier ∧ " +
				"(∀p:((D → num) → A). " +
				"    p ∈ free_module_record(R, L).carrier ⇒ " +
				"    finite(fun_support(R.zero, p)) ∧ " +
				"    (∀m:(D → num). p(m) ∈ R.carrier ∧ (p(m) ≠ R.zero ⇒ finite(fun_support(0, m)))) ∧ " +
				"    polynomial_algebra_eval(R, R, λa:A. a, θ, p) = " +
				"    module_sum(R.add, " +
				"        R.zero, " +
				"        L, " +
				"        λm:(D → num). (λm:(D → num). COND(m ∈ L, monomial_eval(R, θ, m), R.zero))(m) * p(m)))",
		}, func(
			a *Argument,
			R comm_ring.CommRingFact[on.R],
			S *Expr[Set[D]],
			L *Expr[Set[Fun[D, Nat]]],
			θ *Arrow[D, A],
			finiteL, monomialsL, values Fact,
		) {
			a.Show(
				"the padded table is a vector, and pairing with it evaluates a polynomial",
				SplitConj(
					Case(
						"the padded table is a vector of R^L",
						Derive(func(b *Argument) {
							monomialValues := b.Have(
								"each monomial of L takes a value in R",
								"∀m:(D → num). m ∈ L ⇒ monomial_eval(R, θ, m) ∈ R.carrier",
								By(
									R,
									values,
									monomialsL,
									Where(polynomial_algebra_evaluation.MonomialEvalIn, "S", S),
									set_basic.SubsetDef))
							tableValues := b.Have(
								"so the padded table is valued in R",
								"∀m:(D → num). (λm:(D → num). COND(m ∈ L, monomial_eval(R, θ, m), R.zero))(m) ∈ R.carrier",
								By(R, monomialValues, comm_ring.ZeroIn))
							padding := b.Have(
								"and vanishes off L",
								"∀m:(D → num). m ∉ L ⇒ (λm:(D → num). COND(m ∈ L, monomial_eval(R, θ, m), R.zero))(m) = R.zero",
								BySets(Normalized))
							b.Show(
								"a table on the finite set L valued in R is a vector of R^L",
								By(finiteL, tableValues, padding, free_module.FiniteFreeModuleMember))
						})),
					Case(
						"pairing a coefficient table with it evaluates the polynomial",
						Derive(func(b *Argument) {
							p := b.FixAs[Fun[Fun[D, Nat], A]]("p")
							pIn := b.Assume()
							evaluation := b.Have(
								"p is a polynomial whose value is the sum over L of the monomial values times p",
								"finite(fun_support(R.zero, p)) ∧ "+
									"(∀m:(D → num). p(m) ∈ R.carrier ∧ (p(m) ≠ R.zero ⇒ finite(fun_support(0, m)))) ∧ "+
									"polynomial_algebra_eval(R, R, λa:A. a, θ, p) = "+
									"module_sum(R.add, R.zero, L, λm:(D → num). monomial_eval(R, θ, m) * p(m))",
								By(
									R,
									finiteL,
									monomialsL,
									pIn,
									values,
									polynomial_algebra_evaluation.FiniteTableEvaluation.At(b.TermAs[RingOps[A]]("R"), S, L, p, θ)))
							padded := b.Have(
								"on L the padding changes no term",
								Statement{
									Binders:    "∀m:(D → num).",
									Hypotheses: []string{"m ∈ L"},
									Conclusion: "monomial_eval(R, θ, m) * p(m) = " +
										"(λm:(D → num). COND(m ∈ L, monomial_eval(R, θ, m), R.zero))(m) * p(m)",
								},
								BySets(Normalized))
							termwise := b.Have(
								"so the two sums over L agree",
								"module_sum(R.add, R.zero, L, λm:(D → num). monomial_eval(R, θ, m) * p(m)) = "+
									"module_sum(R.add, "+
									"    R.zero, "+
									"    L, "+
									"    λm:(D → num). (λm:(D → num). COND(m ∈ L, monomial_eval(R, θ, m), R.zero))(m) * p(m))",
								By(padded, finite_sum.ModuleSumCongruence))
							b.Show(
								"and the pairing evaluates p",
								By(termwise, evaluation))
						}))))
		})

		// The closure hypothesis puts the table of the monomials of T, over the count tables below n + 1,
		// in the span of the tables of the restrictions of U with the labels of T: so each such monomial of
		// T is a combination, with weights c(i), of the same monomial at restrictions Z(i), at most
		// (n + 1)^card(words) of them.
		interpolation := ctx.Lemma(Statement{
			Binders: "∀F:field_on(A). ∀J:set(B). ∀T U:site_tensor(A, B). ∀n:num.",
			Hypotheses: []string{
				"site_tensor_on(field_ring(F), J, T)",
				"∀p:(((B → num → num) → num) → A). " +
					"    finite(fun_support(field_ring(F).zero, p)) ∧ " +
					"    (∀m:((B → num → num) → num). " +
					"        p(m) ∈ field_ring(F).carrier ∧ " +
					"        (p(m) ≠ field_ring(F).zero ⇒ finite(fun_support(0, m)))) ∧ " +
					"    (∀X:site_tensor(A, B). " +
					"        X.labels = T.labels ∧ site_restriction(field_ring(F), J, X, U) ⇒ " +
					"        polynomial_algebra_eval(field_ring(F), field_ring(F), λa:A. a, X.coeff, p) = " +
					"        field_ring(F).zero) ⇒ " +
					"    polynomial_algebra_eval(field_ring(F), field_ring(F), λa:A. a, T.coeff, p) = " +
					"    field_ring(F).zero",
			},
			Conclusion: "∃E:set(((B → num → num) → num) → A). " +
				"∃Z:((((B → num → num) → num) → A) → site_tensor(A, B)). " +
				"∃c:((((B → num → num) → num) → A) → A). " +
				"    finite(E) ∧ " +
				"    card(E) ≤ suc(n) ^ card(«Words»(J, T.labels)) ∧ " +
				"    (∀i:(((B → num → num) → num) → A). " +
				"        i ∈ E ⇒ " +
				"        Z(i).labels = T.labels ∧ " +
				"        site_restriction(field_ring(F), J, Z(i), U) ∧ " +
				"        c(i) ∈ field_ring(F).carrier) ∧ " +
				"    (∀m:((B → num → num) → num). " +
				"        m ∈ «Counts»(«Words»(J, T.labels), suc(n)) ⇒ " +
				"        monomial_eval(field_ring(F), T.coeff, m) = " +
				"        module_sum(F.add, " +
				"            F.zero, " +
				"            E, " +
				"            λi:(((B → num → num) → num) → A). " +
				"                c(i) * monomial_eval(field_ring(F), Z(i).coeff, m)))",
		}, func(
			a *Argument,
			F field.FieldFact[on.F],
			J *Expr[Set[B]],
			T, U *Expr[SiteTensor[A, B]],
			n *Expr[Nat],
			onT, closure Fact,
		) {
			ring := a.TermAs[RingOps[A]]("field_ring(F)")
			scalars := a.Have(
				"the field is a commutative ring",
				"comm_ring_on(field_ring(F))",
				By(F, field.RingOn))
			words, wordsDef := a.LetAs[Set[Fun2[B, Nat, Nat]]]("words", "«Words»(J, T.labels)")
			counts, countsDef := a.LetAs[Set[Fun[Fun2[B, Nat, Nat], Nat]]]("counts", "«Counts»(words, suc(n))")
			_, restrictedDef := a.LetAs[Set[SiteTensor[A, B]]](
				"restricted",
				"{X:site_tensor(A, B) | X.labels = T.labels ∧ site_restriction(field_ring(F), J, X, U)}")
			_, tableDef := a.LetAs[Fun2[SiteTensor[A, B], Fun[Fun2[B, Nat, Nat], Nat], A]](
				"table",
				"λX:site_tensor(A, B). λm:((B → num → num) → num). "+
					"    COND(m ∈ counts, monomial_eval(field_ring(F), X.coeff, m), field_ring(F).zero)")
			finiteWords := a.Have(
				"T has finitely many words",
				"finite(words)",
				By(Normalized, wordsDef, onT, site_tensor.WordsOfFormat.At(ring, J, T)))
			finiteCounts := a.Have(
				"so there are finitely many count tables",
				"finite(counts)",
				By(countsDef, finiteWords, num_segment.FiniteBelowStrict, indexed_functions.IndexedFunctionsFinite))
			countSize := a.Have(
				"(n + 1)^card(words) of them",
				"card(counts) = suc(n) ^ card(words)",
				By(
					countsDef,
					finiteWords,
					indexed_functions.WordCount.At(
						words, a.TermAs[Set[Nat]]("{k:num | k < suc(n)}"), a.TermAs[Nat]("0")),
					num_segment.FiniteBelowStrict.At(a.TermAs[Nat]("suc(n)")),
					num_segment.CardBelowStrict.At(a.TermAs[Nat]("suc(n)"))))
			countsAreMonomials := a.Have(
				"and they are monomials over the words",
				"counts ⊆ monomials(words)",
				By(countsDef, finiteWords, polynomial_algebra.ExponentTablesAreMonomials))
			restrictions := a.Have(
				"a restricted tensor has the labels of T, restricts from U and is a tensor on J",
				Statement{
					Binders:    "∀X:site_tensor(A, B).",
					Hypotheses: []string{"X ∈ restricted"},
					Conclusion: "X.labels = T.labels ∧ " +
						"site_restriction(field_ring(F), J, X, U) ∧ " +
						"site_tensor_on(field_ring(F), J, X)",
				},
				BySets(Normalized, restrictedDef, scalars, site_tensor.RestrictionOn))
			evaluations := a.Have(
				"the table of a tensor X on J is a vector, and pairing with it evaluates polynomials at X",
				Statement{
					Binders:    "∀X:site_tensor(A, B).",
					Hypotheses: []string{"site_tensor_on(field_ring(F), J, X)"},
					Conclusion: "table(X) ∈ free_module_record(field_ring(F), counts).carrier ∧ " +
						"(∀p:(((B → num → num) → num) → A). " +
						"    p ∈ free_module_record(field_ring(F), counts).carrier ⇒ " +
						"    finite(fun_support(field_ring(F).zero, p)) ∧ " +
						"    (∀m:((B → num → num) → num). " +
						"        p(m) ∈ field_ring(F).carrier ∧ " +
						"        (p(m) ≠ field_ring(F).zero ⇒ finite(fun_support(0, m)))) ∧ " +
						"    polynomial_algebra_eval(field_ring(F), field_ring(F), λa:A. a, X.coeff, p) = " +
						"    module_sum(field_ring(F).add, " +
						"        field_ring(F).zero, " +
						"        counts, " +
						"        λm:((B → num → num) → num). table(X, m) * p(m)))",
				},
				Derive(func(b *Argument) {
					b.FixAs[SiteTensor[A, B]]("X")
					onX := b.Assume()
					values := b.Have(
						"the coefficients of X on the words lie in the field",
						"∀w:(B → num → num). w ∈ words ⇒ X.coeff(w) ∈ field_ring(F).carrier",
						By(scalars, onX, site_tensor.OnCoeffIn))
					b.Show(
						"the table of X is the padded table of its monomials",
						tableDef.Rw(),
						By(
							scalars,
							finiteCounts,
							countsAreMonomials,
							values,
							At(
								ctx.AtTypeVars(evaluationTable, TypeBinder.BindA[A](), TypeBinder.BindD[Fun2[B, Nat, Nat]]()),
								ring,
								words,
								counts,
								b.TermAs[Fun[Fun2[B, Nat, Nat], A]]("X.coeff"))))
				}))
			targetTable := a.Have(
				"the table of T is a vector of F^counts",
				"table(T) ∈ free_module_record(field_ring(F), counts).carrier",
				By(onT, evaluations.At(T)))
			restrictedTables := a.Have(
				"so are the tables of the restricted tensors",
				Statement{
					Binders:    "∀X:site_tensor(A, B).",
					Hypotheses: []string{"X ∈ restricted"},
					Conclusion: "table(X) ∈ free_module_record(field_ring(F), counts).carrier",
				},
				By(restrictions, evaluations))
			separated := a.Have(
				"a vector pairing to zero with every restricted table pairs to zero with the table of T",
				Statement{
					Binders: "∀p:(((B → num → num) → num) → A).",
					Hypotheses: []string{
						"p ∈ free_module_record(field_ring(F), counts).carrier",
						"∀X:site_tensor(A, B). " +
							"    X ∈ restricted ⇒ " +
							"    module_sum(F.add, F.zero, counts, λm:((B → num → num) → num). table(X, m) * p(m)) = F.zero",
					},
					Conclusion: "module_sum(F.add, F.zero, counts, λm:((B → num → num) → num). table(T, m) * p(m)) = " +
						"F.zero",
				},
				Derive(func(b *Argument) {
					p := b.FixAs[Fun[Fun[Fun2[B, Nat, Nat], Nat], A]]("p")
					pairing := b.Conjuncts(
						b.Assume(),
						"p is a vector of F^counts",
						"p pairs to zero with every restricted table")
					atT := b.Have(
						"p is a polynomial whose value at T is its pairing with the table of T",
						"finite(fun_support(field_ring(F).zero, p)) ∧ "+
							"(∀m:((B → num → num) → num). "+
							"    p(m) ∈ field_ring(F).carrier ∧ (p(m) ≠ field_ring(F).zero ⇒ finite(fun_support(0, m)))) ∧ "+
							"polynomial_algebra_eval(field_ring(F), field_ring(F), λa:A. a, T.coeff, p) = "+
							"module_sum(field_ring(F).add, "+
							"    field_ring(F).zero, "+
							"    counts, "+
							"    λm:((B → num → num) → num). table(T, m) * p(m))",
						By(onT, pairing[0], evaluations.At(T)))
					vanishing := b.Have(
						"p vanishes at the restrictions of U with the labels of T",
						Statement{
							Binders: "∀X:site_tensor(A, B).",
							Hypotheses: []string{
								"X.labels = T.labels",
								"site_restriction(field_ring(F), J, X, U)",
							},
							Conclusion: "polynomial_algebra_eval(field_ring(F), field_ring(F), λa:A. a, X.coeff, p) = " +
								"field_ring(F).zero",
						},
						Derive(func(c *Argument) {
							X := c.FixAs[SiteTensor[A, B]]("X")
							format := c.Assume()
							inRestricted := c.Have(
								"X is a restricted tensor",
								"X ∈ restricted",
								BySets(Normalized, restrictedDef, format))
							onX := c.Have(
								"X is a tensor on J",
								"site_tensor_on(field_ring(F), J, X)",
								By(scalars, format, site_tensor.RestrictionOn))
							atX := c.Have(
								"the value of p at X is its pairing with the table of X",
								"polynomial_algebra_eval(field_ring(F), field_ring(F), λa:A. a, X.coeff, p) = "+
									"module_sum(field_ring(F).add, "+
									"    field_ring(F).zero, "+
									"    counts, "+
									"    λm:((B → num → num) → num). table(X, m) * p(m))",
								By(onX, pairing[0], evaluations.At(X)))
							c.Show(
								"which vanishes",
								By(inRestricted, pairing[1].At(X), atX, field.FieldRingDef))
						}))
					zeroAtT := b.Have(
						"so by the closure hypothesis p vanishes at T",
						"polynomial_algebra_eval(field_ring(F), field_ring(F), λa:A. a, T.coeff, p) = field_ring(F).zero",
						By(atT, vanishing, closure.At(p)))
					b.Show(
						"hence its pairing with the table of T vanishes",
						By(zeroAtT, atT, field.FieldRingDef))
				}))
			E, Z, c, interpolated := a.Obtain3(
				"so the table of T is a combination of at most card(counts) restricted tables",
				"∃E:set(((B → num → num) → num) → A). "+
					"∃Z:((((B → num → num) → num) → A) → site_tensor(A, B)). "+
					"∃c:((((B → num → num) → num) → A) → A). "+
					"    finite(E) ∧ "+
					"    card(E) ≤ card(counts) ∧ "+
					"    (∀i:(((B → num → num) → num) → A). i ∈ E ⇒ Z(i) ∈ restricted ∧ c(i) ∈ F.carrier) ∧ "+
					"    (∀m:((B → num → num) → num). "+
					"        table(T, m) = "+
					"        module_sum(F.add, F.zero, E, λi:(((B → num → num) → num) → A). c(i) * table(Z(i), m)))",
				By(
					F,
					finiteCounts,
					restrictedTables,
					targetTable,
					separated,
					module_dimension.PairingInterpolation),
				Named("E", "Z", "c"))
			combination := a.Conjuncts(
				interpolated,
				"E is finite",
				"E has at most card(counts) members",
				"each Z(i) is a restricted tensor and each c(i) a scalar",
				"the table of T is the combination of the tables of the Z(i) with weights c(i)")
			a.Take(E)
			a.Take(Z)
			a.Take(c)
			a.Show(
				"on the count tables the tables are the monomials",
				SplitConjAll(
					Case(
						"E is finite",
						By(combination[0])),
					Case(
						"E has at most (n + 1)^card(words) members",
						ByArith(combination[1], countSize)),
					Case(
						"each Z(i) restricts from U with the labels of T, and each c(i) lies in the field",
						By(combination[2], restrictions, field.FieldRingDef)),
					Case(
						"each monomial of T over the count tables is the combination of those of the Z(i)",
						Derive(func(b *Argument) {
							m := b.FixAs[Fun[Fun2[B, Nat, Nat], Nat]]("m")
							inCounts := b.Assume()
							reading := b.Have(
								"at a count table the table of every tensor is its monomial",
								"∀X:site_tensor(A, B). table(X, m) = monomial_eval(field_ring(F), X.coeff, m)",
								By(tableDef, inCounts))
							monomials := b.Simplified(combination[3].At(m), Fwd(reading))
							b.Show(
								"so the combination of the tables is that of the monomials",
								By(monomials))
						}))))
		})

		// The n-th power of T is the combination with the weights c(i) of the n-th powers of the
		// restrictions Z(i). Each weighted power restricts from the n-th power of U, so their sum costs at
		// most card(E) + 1 copies of it, and card(E) + 1 ≤ (n + 1)^«copyDegree»(J, T) since n > 0.
		powerPriceBound := ctx.Lemma(Statement{
			Binders: "∀F:field_on(A). " +
				"∀J:set(B). " +
				"∀T U:site_tensor(A, B). " +
				"∀f:(site_tensor(A, B) → real). " +
				"∀n:num.",
			Hypotheses: []string{
				"J ≠ ∅",
				"site_tensor_on(field_ring(F), J, T)",
				"site_tensor_on(field_ring(F), J, U)",
				"asymptotic_spectrum(field_ring(F), J, f)",
				"0 < n",
				"∀p:(((B → num → num) → num) → A). " +
					"    finite(fun_support(field_ring(F).zero, p)) ∧ " +
					"    (∀m:((B → num → num) → num). " +
					"        p(m) ∈ field_ring(F).carrier ∧ " +
					"        (p(m) ≠ field_ring(F).zero ⇒ finite(fun_support(0, m)))) ∧ " +
					"    (∀X:site_tensor(A, B). " +
					"        X.labels = T.labels ∧ site_restriction(field_ring(F), J, X, U) ⇒ " +
					"        polynomial_algebra_eval(field_ring(F), field_ring(F), λa:A. a, X.coeff, p) = " +
					"        field_ring(F).zero) ⇒ " +
					"    polynomial_algebra_eval(field_ring(F), field_ring(F), λa:A. a, T.coeff, p) = " +
					"    field_ring(F).zero",
			},
			Conclusion: "∃k:num. " +
				"    0 < k ∧ " +
				"    k ≤ suc(n) ^ «copyDegree»(J, T) ∧ " +
				"    f(site_power(field_ring(F), T, n)) ≤ &k * f(site_power(field_ring(F), U, n))",
		}, func(
			a *Argument,
			F field.FieldFact[on.F],
			J *Expr[Set[B]],
			T, U *Expr[SiteTensor[A, B]],
			f *Arrow[SiteTensor[A, B], Real],
			n *Expr[Nat],
			nonempty, onT, onU, spectrum, positive, closure Fact,
		) {
			type countTable = Fun[Fun[Fun2[B, Nat, Nat], Nat], A]
			ring := a.TermAs[RingOps[A]]("field_ring(F)")
			scalars := a.Have(
				"the field is a commutative ring",
				"comm_ring_on(field_ring(F))",
				By(F, field.RingOn))
			E, _, _, interpolated := a.Unpack3As[Set[countTable], Fun[countTable, SiteTensor[A, B]], Fun[countTable, A]](
				GroupPremises(F, onT, closure, At(interpolation, a.TermAs[FieldOps[A]]("F"), J, T, U, n)),
				"E",
				"Z",
				"c")
			terms := a.Conjuncts(
				interpolated,
				"E is finite",
				"E has at most (n + 1)^card(words) members",
				"each Z(i) restricts from U with the labels of T, and c(i) lies in the field",
				"each monomial of T over the count tables is the combination of those of the Z(i)")
			Tn, TnDef := a.LetAs[SiteTensor[A, B]]("Tn", "site_power(field_ring(F), T, n)")
			Un, UnDef := a.LetAs[SiteTensor[A, B]]("Un", "site_power(field_ring(F), U, n)")
			finiteJ := a.Have(
				"J is finite",
				"finite(J)",
				By(onT, site_tensor.OnFinite))
			TnOn := a.Have(
				"Tn is a tensor on J",
				"site_tensor_on(field_ring(F), J, Tn)",
				By(Normalized, scalars, TnDef, onT, SitePowerDef, site_tensor.PowerOn))
			UnOn := a.Have(
				"Un is a tensor on J",
				"site_tensor_on(field_ring(F), J, Un)",
				By(Normalized, scalars, UnDef, onU, SitePowerDef, site_tensor.PowerOn))
			scaled := a.Have(
				"each c(i) times the n-th power of Z(i) is a restriction of Un with the labels of Tn",
				Statement{
					Binders:    "∀i:(((B → num → num) → num) → A).",
					Hypotheses: []string{"i ∈ E"},
					Conclusion: "∃Y:site_tensor(A, B). " +
						"    site_restriction(field_ring(F), J, Y, Un) ∧ " +
						"    Y.labels = Tn.labels ∧ " +
						"    (∀w:(B → num → num). " +
						"        (∀s:B. w(s) ∈ Tn.labels(s)) ⇒ " +
						"        Y.coeff(w) = c(i) * site_power(field_ring(F), Z(i), n).coeff(w))",
				},
				Derive(func(b *Argument) {
					i := b.FixAs[countTable]("i")
					inE := b.Assume()
					summand := b.Conjuncts(
						GroupPremises(inE, terms[2].At(i)),
						"Z(i) has the labels of T",
						"Z(i) restricts from U",
						"c(i) lies in the field")
					power := b.TermAs[SiteTensor[A, B]]("site_power(field_ring(F), Z(i), n)")
					onZ := b.Have(
						"Z(i) is a tensor on J",
						"site_tensor_on(field_ring(F), J, Z(i))",
						By(scalars, summand[1], site_tensor.RestrictionOn))
					labels := b.Have(
						"its n-th power has the labels of Tn",
						"site_power(field_ring(F), Z(i), n).labels = Tn.labels",
						By(summand[0], TnDef, PowerLabelsAgree))
					powerOn := b.Have(
						"its n-th power is a tensor on J",
						"site_tensor_on(field_ring(F), J, site_power(field_ring(F), Z(i), n))",
						By(scalars, onZ, SitePowerDef, site_tensor.PowerOn))
					restricts := b.Have(
						"its n-th power restricts from Un",
						"site_restriction(field_ring(F), J, site_power(field_ring(F), Z(i), n), Un)",
						By(scalars, finiteJ, summand[1], UnDef, PowerPreservesRestriction))
					V, scaling := b.ObtainAs[SiteTensor[A, B]](
						"scaling that power by c(i) is a restriction of it",
						"∃V:site_tensor(A, B). "+
							"    site_restriction(field_ring(F), J, V, site_power(field_ring(F), Z(i), n)) ∧ "+
							"    V.labels = site_power(field_ring(F), Z(i), n).labels ∧ "+
							"    (∀w:(B → num → num). "+
							"        (∀s:B. w(s) ∈ site_power(field_ring(F), Z(i), n).labels(s)) ⇒ "+
							"        V.coeff(w) = c(i) * site_power(field_ring(F), Z(i), n).coeff(w))",
						By(
							scalars,
							nonempty,
							powerOn,
							summand[2],
							ScalarMultipleRestricts.At(ring, J, power, b.TermAs[A]("c(i)"))),
						Named("V"))
					throughPower := b.Have(
						"so V restricts from Un",
						"site_restriction(field_ring(F), J, V, Un)",
						By(scaling, restricts, site_tensor.RestrictionTrans))
					scaledFacts := b.Conjuncts(
						scaling,
						"V restricts from the n-th power of Z(i)",
						"V has the labels of that power",
						"V scales its coefficients by c(i)")
					b.Take(V)
					b.Show(
						"V is the required restriction",
						By(Normalized, throughPower, scaledFacts[1], labels, scaledFacts[2]))
				}))
			weighted, weightedDef := a.LetAs[Fun[countTable, SiteTensor[A, B]]](
				"weighted",
				"λi:(((B → num → num) → num) → A). εY:site_tensor(A, B). "+
					"    site_restriction(field_ring(F), J, Y, Un) ∧ "+
					"    Y.labels = Tn.labels ∧ "+
					"    (∀w:(B → num → num). "+
					"        (∀s:B. w(s) ∈ Tn.labels(s)) ⇒ "+
					"        Y.coeff(w) = c(i) * site_power(field_ring(F), Z(i), n).coeff(w))")
			chosen := a.Have(
				"the choice picks such a restriction at each index",
				Statement{
					Binders:    "∀i:(((B → num → num) → num) → A).",
					Hypotheses: []string{"i ∈ E"},
					Conclusion: "site_restriction(field_ring(F), J, weighted(i), Un) ∧ " +
						"weighted(i).labels = Tn.labels ∧ " +
						"(∀w:(B → num → num). " +
						"    (∀s:B. w(s) ∈ Tn.labels(s)) ⇒ " +
						"    weighted(i).coeff(w) = c(i) * site_power(field_ring(F), Z(i), n).coeff(w))",
				},
				Derive(func(b *Argument) {
					i := b.FixAs[countTable]("i")
					inE := b.Assume()
					exists := b.Have(
						"such a restriction exists at i",
						"∃Y:site_tensor(A, B). "+
							"    site_restriction(field_ring(F), J, Y, Un) ∧ "+
							"    Y.labels = Tn.labels ∧ "+
							"    (∀w:(B → num → num). "+
							"        (∀s:B. w(s) ∈ Tn.labels(s)) ⇒ "+
							"        Y.coeff(w) = c(i) * site_power(field_ring(F), Z(i), n).coeff(w))",
						By(inE, scaled.At(i)))
					b.Show(
						"so the choice picks one",
						weightedDef.Rw(),
						By(exists))
				}))
			priced := a.Have(
				"each chosen restriction is a tensor on J with the labels of Tn, priced at most f(Un)",
				Statement{
					Binders:    "∀i:(((B → num → num) → num) → A).",
					Hypotheses: []string{"i ∈ E"},
					Conclusion: "site_tensor_on(field_ring(F), J, weighted(i)) ∧ " +
						"weighted(i).labels = Tn.labels ∧ " +
						"f(weighted(i)) ≤ f(Un)",
				},
				By(scalars, spectrum, chosen, site_tensor.RestrictionOn, asymptotic_spectrum.SpectralMonotone))
			_, assembled := a.ObtainAs[SiteTensor[A, B]](
				"their sum W is priced at most card(E) + 1 copies of f(Un)",
				"∃W:site_tensor(A, B). "+
					"    site_tensor_on(field_ring(F), J, W) ∧ "+
					"    W.labels = Tn.labels ∧ "+
					"    (∀w:(B → num → num). "+
					"        (∀s:B. w(s) ∈ Tn.labels(s)) ⇒ "+
					"        W.coeff(w) = "+
					"        module_sum(field_ring(F).add, "+
					"            field_ring(F).zero, "+
					"            E, "+
					"            λi:(((B → num → num) → num) → A). weighted(i).coeff(w))) ∧ "+
					"    f(W) ≤ &suc(card(E)) * f(Un)",
				By(
					scalars,
					nonempty,
					TnOn,
					UnOn,
					spectrum,
					terms[0],
					priced,
					FiniteSumPriceBound.At(ring, J, Tn, Un, f, E, weighted)),
				Named("W"))
			sum := a.Conjuncts(
				assembled,
				"W is a tensor on J",
				"W has the labels of Tn",
				"W has the summed coefficients",
				"W is priced at most card(E) + 1 copies of f(Un)")
			agree := a.Have(
				"Tn and W agree on the words of Tn",
				"∀w:(B → num → num). (∀s:B. w(s) ∈ Tn.labels(s)) ⇒ Tn.coeff(w) = W.coeff(w)",
				Derive(func(b *Argument) {
					w := b.FixAs[Fun2[B, Nat, Nat]]("w")
					word := b.Assume()
					m, monomial := b.ObtainAs[Fun[Fun2[B, Nat, Nat], Nat]](
						"the coefficient at w of the n-th power of a tensor with the labels of T is one monomial m",
						"∃m:((B → num → num) → num). "+
							"    m ∈ «Counts»(«Words»(J, T.labels), suc(n)) ∧ "+
							"    (∀X:site_tensor(A, B). "+
							"        X.labels = T.labels ∧ site_tensor_on(field_ring(F), J, X) ⇒ "+
							"        site_power(field_ring(F), X, n).coeff(w) = monomial_eval(field_ring(F), X.coeff, m))",
						By(scalars, onT, word, TnDef, PowerCoefficientsAreMonomials.At(ring, J, T, n, w)),
						Named("m"))
					reads := b.Conjuncts(
						monomial,
						"m is a count table",
						"m gives the coefficient at w of the n-th power of every tensor with the labels of T")
					atT := b.Have(
						"so the coefficient of Tn at w is the monomial m of T",
						"Tn.coeff(w) = monomial_eval(field_ring(F), T.coeff, m)",
						By(Normalized, TnDef, onT, reads[1].At(T)))
					atZ := b.Have(
						"and the coefficient at w of each chosen restriction is c(i) times the monomial m of Z(i)",
						Statement{
							Binders:    "∀i:(((B → num → num) → num) → A).",
							Hypotheses: []string{"i ∈ E"},
							Conclusion: "weighted(i).coeff(w) = c(i) * monomial_eval(field_ring(F), Z(i).coeff, m)",
						},
						Derive(func(d *Argument) {
							i := d.FixAs[countTable]("i")
							inE := d.Assume()
							summand := d.Conjuncts(
								GroupPremises(inE, terms[2].At(i)),
								"Z(i) has the labels of T",
								"Z(i) restricts from U",
								"c(i) lies in the field")
							onZ := d.Have(
								"Z(i) is a tensor on J",
								"site_tensor_on(field_ring(F), J, Z(i))",
								By(scalars, summand[1], site_tensor.RestrictionOn))
							powerAtW := d.Have(
								"the n-th power of Z(i) reads the monomial m of Z(i) at w",
								"site_power(field_ring(F), Z(i), n).coeff(w) = monomial_eval(field_ring(F), Z(i).coeff, m)",
								By(summand[0], onZ, reads[1].At(d.TermAs[SiteTensor[A, B]]("Z(i)"))))
							d.Show(
								"so the chosen restriction reads c(i) times it",
								By(Normalized, inE, word, chosen.At(i), powerAtW))
						}))
					sums := b.Have(
						"so the chosen coefficients at w sum to the combination of the monomials m of the Z(i)",
						"module_sum(field_ring(F).add, "+
							"    field_ring(F).zero, "+
							"    E, "+
							"    λi:(((B → num → num) → num) → A). weighted(i).coeff(w)) = "+
							"module_sum(F.add, "+
							"    F.zero, "+
							"    E, "+
							"    λi:(((B → num → num) → num) → A). c(i) * monomial_eval(field_ring(F), Z(i).coeff, m))",
						By(atZ, finite_sum.ModuleSumCongruence, field.FieldRingDef))
					b.Show(
						"which by the interpolation is the monomial m of T",
						By(atT, sums, word, sum[2].At(w), reads[0], terms[3].At(m)))
				}))
			equal := a.Have(
				"so Tn and W have the same coefficients",
				"Tn.coeff = W.coeff",
				Funext(),
				Derive(func(b *Argument) {
					w := b.FixAs[Fun2[B, Nat, Nat]]("w")
					b.Cases(b.TermAs[Bool]("∀s:B. w(s) ∈ Tn.labels(s)"))
					b.When(
						"on a word of Tn they agree",
						func(d *Argument, word Fact) {
							d.Show(
								"by the agreement on words",
								By(word, agree.At(w)))
						})
					b.Otherwise(
						"off the words of Tn both vanish",
						func(d *Argument, notWord Fact) {
							outsideTn := d.Have(
								"w is not a word of Tn",
								"w ∉ «Words»(J, Tn.labels)",
								By(notWord, TnOn, site_tensor.WordsOfFormat.At(ring, J, Tn)))
							outsideW := d.Have(
								"nor a word of W, which has the same labels",
								"w ∉ «Words»(J, W.labels)",
								By(Normalized, outsideTn, sum[1]))
							zeroTn := d.Have(
								"so the coefficient of Tn there is zero",
								"Tn.coeff(w) = field_ring(F).zero",
								By(scalars, outsideTn, TnOn, site_tensor.OnOffChoiceZero))
							zeroW := d.Have(
								"and so is that of W",
								"W.coeff(w) = field_ring(F).zero",
								By(scalars, outsideW, sum[0], site_tensor.OnOffChoiceZero))
							d.Show(
								"both vanish",
								By(Normalized, zeroW, zeroTn))
						})
				}))
			same := a.Have(
				"so W is Tn",
				"Tn = W",
				By(Normalized, equal, sum[1], site_tensor.SiteTensorData.Ext))
			powerPositive := a.Have(
				"(n + 1)^card(words) is positive",
				"0 < suc(n) ^ card(«Words»(J, T.labels))",
				ByArith(Normalized, nat_arith.PowEqZero))
			reserve := a.Have(
				"card(E) + 1 is at most (n + 1) times (n + 1)^card(words)",
				"suc(card(E)) ≤ suc(n) * suc(n) ^ card(«Words»(J, T.labels))",
				Derive(func(b *Argument) {
					two := b.Have(
						"n is positive, so n + 1 is at least two",
						"2 ≤ suc(n)",
						ByArith(positive))
					doubled := b.Have(
						"so (n + 1) times (n + 1)^card(words) is at least twice (n + 1)^card(words)",
						"2 * suc(n) ^ card(«Words»(J, T.labels)) ≤ suc(n) * suc(n) ^ card(«Words»(J, T.labels))",
						ByArith(
							two,
							nat_order.LessEqMulMono.At(
								b.TermAs[Nat]("suc(n) ^ card(«Words»(J, T.labels))"),
								b.TermAs[Nat]("2"),
								b.TermAs[Nat]("suc(n)"))))
					b.Show(
						"which absorbs the extra copy",
						ByArith(powerPositive, terms[1], doubled))
				}))
			copies := a.Have(
				"so card(E) + 1 is within the polynomial bound",
				"suc(card(E)) ≤ suc(n) ^ «copyDegree»(J, T)",
				By(reserve, nat_arith.NatPow))
			a.Take(a.TermAs[Nat]("suc(card(E))"))
			a.Show(
				"card(E) + 1 copies of Un bound Tn",
				SplitConjAll(
					Case(
						"the count is positive",
						By(nat_order.ZeroLessThanSuc)),
					Case(
						"it is within the polynomial bound",
						By(copies)),
					Case(
						"its copies of Un bound W, which is Tn",
						By(Normalized, same, sum[3]))))
		})

		return ctx.Theorem(headline, func(
			a *Argument,
			R *Expr[RingOps[A]],
			J *Expr[Set[B]],
			F *Expr[FieldOps[A]],
			f *Arrow[SiteTensor[A, B], Real],
			T, U *Expr[SiteTensor[A, B]],
			nonempty, onT, onU, fieldRing, isField, spectrum, closure Fact,
		) {
			a.Do(fieldRing.Rw())
			ring := a.TermAs[RingOps[A]]("field_ring(F)")
			scalars := a.Have(
				"the field is a commutative ring",
				"comm_ring_on(field_ring(F))",
				By(isField, field.RingOn))
			nonnegative := a.Have(
				"the price of U is nonnegative",
				"&0 ≤ f(U)",
				By(spectrum, onU, asymptotic_spectrum.SpectralNonneg))
			bounds := a.Have(
				"for every n > 0 the n-th powers of the prices differ by a factor polynomial in n",
				"∀n:num. 0 < n ⇒ ∃k:num. 0 < k ∧ k ≤ suc(n) ^ «copyDegree»(J, T) ∧ f(T) ^ n ≤ &k * f(U) ^ n",
				Derive(func(b *Argument) {
					n := b.FixAs[Nat]("n")
					positive := b.Assume()
					k, estimated := b.ObtainAs[Nat](
						"choose the number of copies for the n-th powers of the tensors",
						"∃k:num. "+
							"    0 < k ∧ "+
							"    k ≤ suc(n) ^ «copyDegree»(J, T) ∧ "+
							"    f(site_power(field_ring(F), T, n)) ≤ &k * f(site_power(field_ring(F), U, n))",
						By(isField, nonempty, onT, onU, spectrum, positive, closure, At(powerPriceBound, F, J, T, U, f, n)),
						Named("k"))
					priceT := b.Have(
						"the spectral point takes the n-th power of T to the n-th power of its price",
						"f(site_power(field_ring(F), T, n)) = f(T) ^ n",
						By(scalars, onT, spectrum, SpectralPowerValue.At(ring, J, f, T, n)))
					priceU := b.Have(
						"and likewise for U",
						"f(site_power(field_ring(F), U, n)) = f(U) ^ n",
						By(scalars, onU, spectrum, SpectralPowerValue.At(ring, J, f, U, n)))
					b.Take(k)
					b.Show(
						"so the estimate between the tensors is one between the powers of the prices",
						By(Normalized, estimated, priceT, priceU))
				}))
			a.Show(
				"a polynomial factor cannot reverse the order of the prices",
				By(
					nonnegative,
					bounds,
					Where(real_exp_log.PolynomialFactorsKeepOrder, "d", a.TermAs[Nat]("«copyDegree»(J, T)"))))
		})
	}),
})}
