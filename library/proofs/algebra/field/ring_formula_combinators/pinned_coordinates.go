package ring_formula_combinators

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	rf "github.com/euc-ai/xugo/library/proofs/algebra/field/ring_formula"
	mr "github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	pf "github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial_formula"
	fo "github.com/euc-ai/xugo/library/proofs/datatypes/first_order"
	card "github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	ns "github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/registry"
)

// pinnedCoordinateFormula — append finitely many equalities between named
// coordinates to a field formula. A witness block can thus include copies
// of prescribed free coordinates without changing its consecutive numbering.
var pinnedCoordinateFormula = pinnedCoordinateFormulaThm{family.Add(registry.ProofEntry{
	Name: "pinnedCoordinateFormula",
	Key:  "prop_50c2c6e262261423",
	Build: family.Theorem(Statement{Abbrev: Abbrev{
		{Name: "seg", Text: "{j:num|j<card(E)}"},
		{Name: "varCode", Text: "λj:num. polynomial_algebra_var(int_ring,j)"},
		{Name: "eqCode", Text: "λe:B. ring_equality_formula(«varCode»(x(e)),«varCode»(y(e)))"},
	}, Binders: "∀F:field_on(A). ∀E:set(B). ∀x y:(B→num). ∀φ:fo_formula((num→num)→int).",
		Hypotheses: []string{"finite(E)", "polynomial_formula_wf(φ)"},
		Conclusion: "∃ψ:fo_formula((num→num)→int). " +
			"    polynomial_formula_wf(ψ) ∧ " +
			"    (∀ρ:(num→A). " +
			"        (∀j:num. ρ(j)∈F.carrier) ⇒ " +
			"        (ring_formula_eval(F,ρ,ψ) ⇔ ring_formula_eval(F,ρ,φ) ∧ (∀e:B. e∈E ⇒ ρ(x(e))=ρ(y(e)))))",
	}, func(
		a *Argument,
		F field.FieldFact[on.F],
		E *Expr[Set[B]],
		x, y *Arrow[B, Nat],
		φ *Expr[fo.Formula[IntegerPolynomial]],
		finite, body Fact,
	) {
		type form = fo.Formula[IntegerPolynomial]
		f := a.TermAs[FieldOps[A]]("F")
		R := a.TermAs[mr.RingOps[A]]("field_ring(F)")
		X := a.TermAs[Set[A]]("F.carrier")
		N := a.TermAs[Nat]("card(E)")
		seg := a.TermAs[Set[Nat]]("«seg»")
		size := a.Have(
			"the index set and its initial segment have the same size",
			"finite(«seg») ∧ card(«seg»)=card(E)",
			By(ns.HasSizeBelowStrict.At(N), card.HasSizeDef.At(seg, N)))
		_, _, index := a.Obtain2As[Fun[B, Nat], Fun[Nat, B]](
			"enumerate the equality conditions",
			"∃h:(B→num). ∃g:(num→B). "+
				"    (∀e:B. e∈E ⇒ h(e)∈«seg» ∧ g(h(e))=e) ∧ (∀j:num. j∈«seg» ⇒ g(j)∈E ∧ h(g(j))=j)",
			By(finite, size, card.CardEqMutualInverses.At(E, seg)),
			Named("h", "g"))
		rows := a.TermAs[Fun[Nat, form]]("λj:num. «eqCode»(g(j))")
		seed := a.TermAs[form]("ring_true_formula")
		ok := a.TermAs[Fun[IntegerPolynomial, Bool]]("integer_polynomial")
		joined := a.Let("χ", a.Term("fo_conjoin(ring_true_formula,card(E),λj:num. «eqCode»(g(j)))"))
		chi := a.TermAs[form]("χ")
		psi := a.TermAs[form]("fo_and(φ,χ)")
		raw := a.Have(
			"each coordinate comparison is a well-formed equality of two variables",
			"∀e:B. polynomial_formula_wf(«eqCode»(e))",
			Derive(func(b *Argument) {
				e := b.FixAs[B]("e")
				u := b.TermAs[IntegerPolynomial]("«varCode»(x(e))")
				v := b.TermAs[IntegerPolynomial]("«varCode»(y(e))")
				b.Show(
					"the two variable codes are integer polynomials",
					By(
						pf.PolynomialVariableSupport.At(x.Apply(e)),
						pf.PolynomialVariableSupport.At(y.Apply(e)),
						RingEqualityFormulaSupport.At(u, v)))
			}))
		rowWf := a.Have(
			"every numbered equality is well formed",
			"∀j:num. j<card(E) ⇒ fo_wf(integer_polynomial,«eqCode»(g(j)))",
			Derive(func(b *Argument) {
				b.FixAs[Nat]("j")
				b.Assume()
				b.Show(
					"use its variable equality",
					By(raw.At(b.TermAs[B]("g(j)")), pf.FormulaValidDef.At(b.TermAs[form]("«eqCode»(g(j))"))))
			}))
		conjWf := a.Have(
			"the finite conjunction is well formed",
			"polynomial_formula_wf(χ)",
			By(
				joined,
				RingTrueFormulaSupport,
				pf.FormulaValidDef.At(seed),
				pf.FormulaValidDef.At(chi),
				rowWf,
				fo.ConjoinWellFormed.At(ok, seed, N, rows)))
		valid := a.Have(
			"adjoining the coordinate comparisons preserves well-formedness",
			"polynomial_formula_wf(fo_and(φ,χ))",
			Simp(Fwd(pf.FormulaValidDef), Fwd(fo.WellFormedDef)),
			By(body, conjWf, pf.FormulaValidDef.At(φ), pf.FormulaValidDef.At(chi)))
		numbering := a.Have(
			"active indices and their numbers decode into one another",
			"(∀e:B. e∈E ⇒ h(e)<card(E) ∧ g(h(e))=e) ∧ (∀j:num. j<card(E) ⇒ g(j)∈E)",
			BySets(index))
		semantics := a.Have(
			"the combined formula tests its body and exactly the requested equalities",
			Statement{
				Binders: "∀ρ:(num → A).",
				Hypotheses: []string{
					"∀j:num. ρ(j) ∈ F.carrier",
				},
				Conclusion: "ring_formula_eval(F, ρ, fo_and(φ, χ)) ⇔ " +
					"ring_formula_eval(F, ρ, φ) ∧ (∀e:B. e ∈ E ⇒ ρ(x(e)) = ρ(y(e)))",
			},
			Derive(func(b *Argument) {
				rho := b.FixAs[Fun[Nat, A]]("ρ")
				values := b.Assume()
				atom := b.TermAs[Fun[IntegerPolynomial, Fun[Fun[Nat, A], Bool]]]("ring_formula_atom(F)")
				each := b.Have(
					"a variable equality reads the two addresses in the given environment",
					"∀e:B. fo_eval(F.carrier,ring_formula_atom(F),ρ,«eqCode»(e)) ⇔ ρ(x(e))=ρ(y(e))",
					Derive(func(c *Argument) {
						e := c.FixAs[B]("e")
						u := c.TermAs[IntegerPolynomial]("«varCode»(x(e))")
						v := c.TermAs[IntegerPolynomial]("«varCode»(y(e))")
						eq := c.TermAs[form]("«eqCode»(e)")
						env := c.Have(
							"the environment takes carrier values on all variables of the equation",
							"fo_env_ok( "+
								"    F.carrier,integer_polynomial_vars(«varCode»(x(e))) ∪ integer_polynomial_vars(«varCode»(y(e))),ρ)",
							Simp(Fwd(fo.EnvOKDef)),
							By(values))
						reads := c.Have(
							"both variable polynomials evaluate to their coordinate values",
							"integer_polynomial_eval(field_ring(F),ρ,«varCode»(x(e)))=ρ(x(e)) ∧ "+
								"integer_polynomial_eval(field_ring(F),ρ,«varCode»(y(e)))=ρ(y(e))",
							By(
								F,
								field.RingOn.Read(F),
								field.FieldRingDef.At(f),
								values.At(x.Apply(e)),
								values.At(y.Apply(e)),
								pf.VariableValue.At(R, rho, x.Apply(e)),
								pf.VariableValue.At(R, rho, y.Apply(e))))
						c.Show(
							"the equation states equality of these two values",
							By(
								F,
								env,
								reads,
								pf.PolynomialVariableSupport.At(x.Apply(e)),
								pf.PolynomialVariableSupport.At(y.Apply(e)),
								RingEqualityFormulaEval.At(f, rho, u, v),
								rf.RingFormulaEvalDef.At(f, rho, eq)))
					}))
				numbered := b.Have(
					"the conjunction tests the equations at every active number",
					"ring_formula_eval(F,ρ,χ) ⇔ "+
						"(∀j:num. j<card(E) ⇒ fo_eval(F.carrier,ring_formula_atom(F),ρ,«eqCode»(g(j))))",
					By(
						joined,
						rf.RingFormulaEvalDef.At(f, rho, seed),
						rf.RingFormulaEvalDef.At(f, rho, chi),
						RingTrueFormulaHolds.At(f, rho),
						fo.ConjoinSemantics.At(X, atom, rho, seed, N, rows)))
				tests := b.Have(
					"enumerating the equations is equivalent to testing the original family",
					"ring_formula_eval(F,ρ,χ) ⇔ (∀e:B. e∈E ⇒ ρ(x(e))=ρ(y(e)))",
					Derive(func(c *Argument) {
						c.Iff()
						c.Forward(
							"read the equality at an index's own number",
							func(z *Argument, holds Fact) {
								e := z.FixAs[B]("e")
								mem := z.Assume()
								data := z.Have(
									"the number of this index lies in the segment and decodes to that index",
									"h(e)<card(E) ∧ g(h(e))=e",
									By(mem, numbering))
								eq := z.Have(
									"the enumerated equation is true",
									"fo_eval(F.carrier,ring_formula_atom(F),ρ,«eqCode»(g(h(e))))",
									By(holds, numbered, data))
								z.Show(
									"decode the index and use its comparison",
									By(data, eq, each.At(e)))
							})
						c.Backward(
							"test the index associated to each active number",
							func(z *Argument, holds Fact) {
								active := z.Have(
									"all numbered equations hold",
									"∀j:num. j<card(E) ⇒ fo_eval(F.carrier,ring_formula_atom(F),ρ,«eqCode»(g(j)))",
									Derive(func(r *Argument) {
										r.FixAs[Nat]("j")
										mem := r.Assume()
										e := r.TermAs[B]("g(j)")
										r.Show(
											"the decoded index belongs to the equality family",
											By(mem, numbering, holds.At(e), each.At(e)))
									}))
								z.Show(
									"the finite conjunction therefore holds",
									By(active, numbered))
							})
					}))
				both := b.Have(
					"the combined formula is true exactly when the two conjuncts hold",
					"ring_formula_eval(F,ρ,fo_and(φ,χ)) ⇔ ring_formula_eval(F,ρ,φ) ∧ ring_formula_eval(F,ρ,χ)",
					Simp(Fwd(rf.RingFormulaEvalDef), Fwd(fo.EvalDef)),
					Basic())
				b.Show(
					"combine the original formula with its coordinate equalities",
					By(both, tests))
			}))
		a.Take(psi)
		a.Show(
			"use the formula with all prescribed coordinate identifications",
			By(valid, semantics))
	}),
})}
