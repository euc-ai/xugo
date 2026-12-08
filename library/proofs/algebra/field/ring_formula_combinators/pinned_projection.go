package ring_formula_combinators

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	rf "github.com/euc-ai/xugo/library/proofs/algebra/field/ring_formula"
	pf "github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial_formula"
	fo "github.com/euc-ai/xugo/library/proofs/datatypes/first_order"
	"github.com/euc-ai/xugo/library/registry"
)

// pinnedCoordinateProjection — existentially quantify a consecutive block
// while identifying selected entries of its tuple with prescribed values
// at earlier free coordinates. The remaining entries can vary freely.
var pinnedCoordinateProjection = pinnedCoordinateProjectionThm{family.Add(registry.ProofEntry{
	Name: "pinnedCoordinateProjection",
	Key:  "prop_4d9647c186bece80",
	Build: family.Theorem(Statement{Abbrev: Abbrev{
		{Name: "blockOK", Text: "λv:(num→A). ∀j:num. j<n ⇒ v(j)∈F.carrier"},
		{Name: "pinned", Text: "λρ:(num→A). λv:(num→A). ∀e:B. e∈E ⇒ v(h(e))=ρ(f(e))"},
		{Name: "upd", Text: "λρ:(num→A). λv:(num→A). fo_update_range(ρ,s,n,v)"},
	}, Binders: "∀F:field_on(A). ∀E:set(B). ∀f h:(B→num). ∀s n:num. ∀φ:fo_formula((num→num)→int).",
		Hypotheses: []string{"finite(E)", "∀e:B. e∈E ⇒ f(e)<s ∧ h(e)<n", "polynomial_formula_wf(φ)"},
		Conclusion: "∃ψ:fo_formula((num→num)→int). " +
			"    polynomial_formula_wf(ψ) ∧ " +
			"    (∀ρ:(num→A). " +
			"        fo_env_ok(F.carrier,𝕌,ρ) ⇒ " +
			"        (ring_formula_eval(F,ρ,ψ) ⇔ " +
			"            ∃v:(num→A). «blockOK»(v) ∧ «pinned»(ρ,v) ∧ ring_formula_eval(F,«upd»(ρ,v),φ)))",
	}, func(
		a *Argument,
		F field.FieldFact[on.F],
		E *Expr[Set[B]],
		f, h *Arrow[B, Nat],
		s, n *Expr[Nat],
		φ *Expr[fo.Formula[IntegerPolynomial]],
		finite, slots, body Fact,
	) {
		type form = fo.Formula[IntegerPolynomial]
		type env = Fun[Nat, A]
		fieldOps := a.TermAs[FieldOps[A]]("F")
		X := a.TermAs[Set[A]]("F.carrier")
		which := a.TermAs[Fun[B, Nat]]("λe:B. s+h(e)")
		chi, data := a.ObtainAs[form](
			"adjoin all free-to-witness coordinate comparisons",
			"∃χ:fo_formula((num→num)→int). "+
				"    polynomial_formula_wf(χ) ∧ "+
				"    (∀τ:(num→A). "+
				"        (∀j:num. τ(j)∈F.carrier) ⇒ "+
				"        (ring_formula_eval(F,τ,χ) ⇔ ring_formula_eval(F,τ,φ) ∧ (∀e:B. e∈E ⇒ τ(s+h(e))=τ(f(e)))))",
			By(F, finite, body, At(pinnedCoordinateFormula, fieldOps, E, which, f, φ)),
			Named("χ"))
		props := a.Conjuncts(
			data,
			"the formula with the comparisons is well formed",
			"it tests the original formula and each coordinate equality")
		psi := a.TermAs[form]("fo_exists_range(s,n,χ)")
		good := a.Have(
			"quantifying the block preserves the well-formed formula",
			"polynomial_formula_wf(fo_exists_range(s,n,χ))",
			By(
				props[0],
				pf.FormulaValidDef.At(chi),
				pf.FormulaValidDef.At(psi),
				fo.ExistsRangeWellFormed.At(
					a.TermAs[Fun[IntegerPolynomial, Bool]]("integer_polynomial"), s, n, chi)))
		semantics := a.Have(
			"the quantified block has the required prescribed coordinates",
			Statement{
				Binders: "∀ρ:(num → A).",
				Hypotheses: []string{
					"fo_env_ok(F.carrier, 𝕌, ρ)",
				},
				Conclusion: "ring_formula_eval(F, ρ, fo_exists_range(s, n, χ)) ⇔ " +
					"∃v:(num → A). «blockOK»(v) ∧ «pinned»(ρ, v) ∧ ring_formula_eval(F, «upd»(ρ, v), φ)",
			},
			Derive(func(b *Argument) {
				rho := b.FixAs[env]("ρ")
				all := b.Assume()
				atom := b.TermAs[Fun[IntegerPolynomial, Fun[env, Bool]]]("ring_formula_atom(F)")
				quant := b.Have(
					"a block quantifier introduces a tuple of carrier values",
					"ring_formula_eval(F,ρ,fo_exists_range(s,n,χ)) ⇔ "+
						"∃v:(num→A). «blockOK»(v) ∧ ring_formula_eval(F,«upd»(ρ,v),χ)",
					Simp(Fwd(rf.RingFormulaEvalDef)),
					By(fo.ExistsRangeSemantics.At(X, atom, rho, s, n, chi)))
				loc := b.Have(
					"inside the block the attached comparisons test the specified values",
					Statement{
						Binders: "∀v:(num → A).",
						Hypotheses: []string{
							"«blockOK»(v)",
						},
						Conclusion: "ring_formula_eval(F, «upd»(ρ, v), χ) ⇔ " +
							"«pinned»(ρ, v) ∧ ring_formula_eval(F, «upd»(ρ, v), φ)",
					},
					Derive(func(c *Argument) {
						v := c.FixAs[env]("v")
						valid := c.Assume()
						updated := c.TermAs[env]("«upd»(ρ,v)")
						every := c.Have(
							"updating by a legal block preserves an everywhere carrier-valued environment",
							"∀j:num. «upd»(ρ,v,j)∈F.carrier",
							BySets(all, valid, fo.EnvOKDef, fo.UpdateRangeEnvironment.At(X, rho, s, n, v)))
						at := c.Have(
							"each witness address reads its selected entry and each free address is unchanged",
							"∀e:B. e∈E ⇒ «upd»(ρ,v,s+h(e))=v(h(e)) ∧ «upd»(ρ,v,f(e))=ρ(f(e))",
							Derive(func(d *Argument) {
								e := d.FixAs[B]("e")
								mem := d.Assume()
								bounds := d.Have(
									"the witness address is in the block and its local offset is h",
									"s≤s+h(e) ∧ s+h(e)<s+n ∧ s+h(e)-s=h(e)",
									ByArith(mem, slots.At(e)))
								witness := d.Have(
									"the update reads the selected witness",
									"«upd»(ρ,v,s+h(e))=v(h(e))",
									Simp(Fwd(fo.UpdateRangeDef)),
									By(bounds))
								d.Show(
									"the earlier address retains its old value",
									By(mem, slots.At(e), witness, fo.UpdateRangeOutside.At(rho, s, n, v, f.Apply(e))))
							}))
						agree := c.Have(
							"the equations on absolute addresses mean exactly agreement on the prescribed entries",
							"(∀e:B. e∈E ⇒ «upd»(ρ,v,s+h(e))=«upd»(ρ,v,f(e))) ⇔ «pinned»(ρ,v)",
							Derive(func(d *Argument) {
								d.Iff()
								d.Forward(
									"read the selected values from the equations",
									func(z *Argument, eq Fact) {
										e := z.FixAs[B]("e")
										mem := z.Assume()
										z.Show(
											"read the free and witness addresses",
											By(mem, eq.At(e), at.At(e)))
									})
								d.Backward(
									"place the prescribed values into the equations",
									func(z *Argument, eq Fact) {
										e := z.FixAs[B]("e")
										mem := z.Assume()
										z.Show(
											"use the two address identities",
											By(mem, eq.At(e), at.At(e)))
									})
							}))
						c.Show(
							"use the formula with the prescribed comparisons",
							By(every, agree, props[1].At(updated)))
					}))
				b.Iff()
				b.Forward(
					"extract the tuple bound by the formula",
					func(c *Argument, holds Fact) {
						v, ev := c.ObtainAs[env](
							"choose the tuple witnessing the quantified formula",
							"∃v:(num→A). «blockOK»(v) ∧ ring_formula_eval(F,«upd»(ρ,v),χ)",
							By(holds, quant),
							Named("v"))
						c.Take(v)
						c.Show(
							"this tuple passes the pinned comparison and the original test",
							By(ev, loc.At(v)))
					})
				b.Backward(
					"quantify the tuple meeting the prescribed conditions",
					func(c *Argument, ex Fact) {
						v, ok := c.UnpackAs[env](ex, "v")
						exists := c.Have(
							"this tuple witnesses the combined equation formula",
							"∃w:(num→A). «blockOK»(w) ∧ ring_formula_eval(F,«upd»(ρ,w),χ)",
							Witness(v),
							By(ok, loc.At(v)))
						c.Show(
							"apply the block quantifier",
							By(exists, quant))
					})
			}))
		a.Take(psi)
		a.Show(
			"use the projection of the formula with the coordinate equations",
			By(good, semantics))
	}),
})}
