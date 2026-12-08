package ring_formula_combinators

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/ring_formula"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial_formula"
	"github.com/euc-ai/xugo/library/proofs/datatypes/first_order"
	"github.com/euc-ai/xugo/library/registry"
)

// quantifiedCoefficientEquations records a rectangular finite family of
// polynomial coefficient equations, existentially binding one consecutive
// block of values at the designated offset.
var quantifiedCoefficientEquations = quantifiedCoefficientEquationsThm{family.Add(registry.ProofEntry{
	Name: "quantifiedCoefficientEquations", Key: "prop_d52e570c6f5ed977", Build: family.Theorem(
		Statement{
			Abbrev: Abbrev{
				{Name: "environment", Text: "λρ:(num→A). λv:(num→A). fo_update_range(ρ,s,n,v)"},
				{Name: "equation", Text: "λi:num. λj:num. fo_atom(p(i,j))"},
				{Name: "oneRow", Text: "λi:num. fo_conjoin(ring_true_formula,m,«equation»(i))"},
				{Name: "allRows", Text: "fo_conjoin(ring_true_formula,r,«oneRow»)"},
			},
			Binders:    "∀F:field_ops(A). ∀s n r m:num. ∀p:(num→num→(num→num)→int).",
			Hypotheses: []string{"∀i j:num. i<r ∧ j<m ⇒ integer_polynomial(p(i,j))"},
			Conclusion: "∃φ:fo_formula((num→num)→int). " +
				"    polynomial_formula_wf(φ) ∧ " +
				"    (∀ρ:(num→A). " +
				"        ring_formula_eval(F,ρ,φ) ⇔ " +
				"        ∃v:(num→A). " +
				"            (∀a:num. a<n ⇒ v(a)∈F.carrier) ∧ " +
				"            (∀i j:num. " +
				"                i<r ∧ j<m ⇒ " +
				"                integer_polynomial_eval(field_ring(F),«environment»(ρ,v),p(i,j))=F.zero))",
		}, func(
			a *Argument,
			F *Expr[FieldOps[A]],
			s, n, r, m *Expr[Nat],
			p *Arrow2[Nat, Nat, IntegerPolynomial],
			valid Fact,
		) {
			ok := a.TermAs[Set[IntegerPolynomial]]("integer_polynomial")
			domain := a.TermAs[Set[A]]("F.carrier")
			atom := a.TermAs[Fun2[IntegerPolynomial, Fun[Nat, A], Bool]]("ring_formula_atom(F)")
			seed := a.TermAs[first_order.Formula[IntegerPolynomial]]("ring_true_formula")
			rows := a.TermAs[Fun[Nat, first_order.Formula[IntegerPolynomial]]]("«oneRow»")
			all := a.TermAs[first_order.Formula[IntegerPolynomial]]("«allRows»")
			wfSeed := a.Have(
				"the empty conjunction is well formed",
				"fo_wf(integer_polynomial,ring_true_formula)",
				By(RingTrueFormulaSupport, polynomial_formula.FormulaValidDef.At(seed)))
			rowWf := a.Have(
				"each row is a well-formed finite conjunction",
				"∀i:num. i<r ⇒ fo_wf(integer_polynomial,«oneRow»(i))",
				Derive(func(b *Argument) {
					i := b.FixAs[Nat]("i")
					in := b.Assume()
					atoms := b.Have(
						"each coefficient is a valid atom",
						"∀j:num. j<m ⇒ fo_wf(integer_polynomial,«equation»(i,j))",
						b.ForEach(func(j *Expr[Nat]) Action { return By(in, valid.At(i, j), first_order.WellFormedDef) }))
					b.Show(
						"conjoin the coefficient atoms of this row",
						By(
							wfSeed,
							atoms,
							first_order.ConjoinWellFormed.At(
								ok, seed, m, b.TermAs[Fun[Nat, first_order.Formula[IntegerPolynomial]]]("«equation»(i)"))))
				}))
			wf := a.Have(
				"all the rows form a well-formed formula",
				"fo_wf(integer_polynomial,«allRows»)",
				By(wfSeed, rowWf, first_order.ConjoinWellFormed.At(ok, seed, r, rows)))
			truth := a.Have(
				"the seed evaluates to true at any assignment",
				"∀τ:(num→A). fo_eval(F.carrier,ring_formula_atom(F),τ,ring_true_formula)",
				a.ForEach(func(tau *Expr[Fun[Nat, A]]) Action {
					return By(RingTrueFormulaHolds.At(F, tau), ring_formula.RingFormulaEvalDef.At(F, tau, seed))
				}))
			one := a.Have(
				"the evaluated row is vanishing of every coefficient in it",
				"∀τ:(num→A). ∀i:num. "+
					"    fo_eval(F.carrier,ring_formula_atom(F),τ,«oneRow»(i)) ⇔ "+
					"    (∀j:num. j<m ⇒ integer_polynomial_eval(field_ring(F),τ,p(i,j))=F.zero)",
				Derive(func(b *Argument) {
					tau := b.FixAs[Fun[Nat, A]]("τ")
					i := b.FixAs[Nat]("i")
					terms := b.Have(
						"the vanishing atom reads its coefficient polynomial",
						"∀j:num. "+
							"    fo_eval(F.carrier,ring_formula_atom(F),τ,«equation»(i,j)) ⇔ "+
							"    integer_polynomial_eval(field_ring(F),τ,p(i,j))=F.zero",
						b.ForEach(func(j *Expr[Nat]) Action {
							return By(first_order.EvalDef, ring_formula.RingFormulaAtomDef.At(F, p.Apply(i, j), tau))
						}))
					b.Show(
						"conjoining the row tests its coefficients",
						By(
							truth.At(tau),
							terms,
							first_order.ConjoinSemantics.At(
								domain,
								atom,
								tau,
								seed,
								m,
								b.TermAs[Fun[Nat, first_order.Formula[IntegerPolynomial]]]("«equation»(i)"))))
				}))
			allTruth := a.Have(
				"the full conjunction tests every coefficient of every row",
				"∀τ:(num→A). "+
					"    fo_eval(F.carrier,ring_formula_atom(F),τ,«allRows») ⇔ "+
					"    (∀i j:num. i<r ∧ j<m ⇒ integer_polynomial_eval(field_ring(F),τ,p(i,j))=F.zero)",
				a.ForEach(func(tau *Expr[Fun[Nat, A]]) Action {
					return By(
						truth.At(tau),
						one.At(tau),
						first_order.ConjoinSemantics.At(domain, atom, tau, seed, r, rows))
				}))
			formula := a.TermAs[first_order.Formula[IntegerPolynomial]]("fo_exists_range(s,n,«allRows»)")
			quantified := a.Have(
				"the existential coefficient block preserves well-formedness",
				"polynomial_formula_wf(fo_exists_range(s,n,«allRows»))",
				By(
					wf,
					first_order.ExistsRangeWellFormed.At(ok, s, n, all),
					polynomial_formula.FormulaValidDef.At(formula)))
			semantic := a.Have(
				"the block ranges over exactly the tuples satisfying every row test",
				"∀ρ:(num→A). "+
					"    ring_formula_eval(F,ρ,fo_exists_range(s,n,«allRows»)) ⇔ "+
					"    ∃v:(num→A). "+
					"        (∀j:num. j<n ⇒ v(j)∈F.carrier) ∧ "+
					"        (∀i j:num. "+
					"            i<r ∧ j<m ⇒ integer_polynomial_eval(field_ring(F),«environment»(ρ,v),p(i,j))=F.zero)",
				Derive(func(b *Argument) {
					rho := b.FixAs[Fun[Nat, A]]("ρ")
					block := b.Have(
						"the consecutive quantifiers read a tuple in the carrier",
						"ring_formula_eval(F,ρ,fo_exists_range(s,n,«allRows»)) ⇔ "+
							"∃v:(num→A). "+
							"    (∀j:num. j<n ⇒ v(j)∈F.carrier) ∧ "+
							"    fo_eval(F.carrier,ring_formula_atom(F),«environment»(ρ,v),«allRows»)",
						By(
							first_order.ExistsRangeSemantics.At(domain, atom, rho, s, n, all),
							ring_formula.RingFormulaEvalDef.At(F, rho, formula)))
					b.Iff()
					b.Forward(
						"take the tuple bound by the formula",
						func(c *Argument, holds Fact) {
							x, data := c.ObtainAs[Fun[Nat, A]](
								"the block supplies a tuple satisfying the conjunction",
								"∃x:(num→A). "+
									"    (∀j:num. j<n ⇒ x(j)∈F.carrier) ∧ "+
									"    fo_eval(F.carrier,ring_formula_atom(F),«environment»(ρ,x),«allRows»)",
								By(holds, block))
							c.Show(
								"its coefficients satisfy every row test",
								Witness(x),
								By(data, allTruth.At(c.TermAs[Fun[Nat, A]]("«environment»(ρ,x)"))))
						})
					b.Backward(
						"bind a tuple satisfying the equations",
						func(c *Argument, sol Fact) {
							x, data := c.UnpackAs[Fun[Nat, A]](sol, "x")
							bound := c.Have(
								"this tuple satisfies the quantified conjunction",
								"∃v:(num→A). "+
									"    (∀j:num. j<n ⇒ v(j)∈F.carrier) ∧ "+
									"    fo_eval(F.carrier,ring_formula_atom(F),«environment»(ρ,v),«allRows»)",
								Witness(x),
								By(data, allTruth.At(c.TermAs[Fun[Nat, A]]("«environment»(ρ,x)"))))
							c.Show(
								"the existential block holds",
								By(bound, block))
						})
				}))
			a.Show(
				"use the quantified conjunction of all row tests",
				Witness(formula),
				By(quantified, semantic))
		}),
})}
