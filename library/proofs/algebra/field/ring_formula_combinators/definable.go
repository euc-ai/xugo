package ring_formula_combinators

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	rf "github.com/euc-ai/xugo/library/proofs/algebra/field/ring_formula"
	mr "github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	pa "github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial_algebra"
	pe "github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial_encoding"
	pf "github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial_formula"
	fo "github.com/euc-ai/xugo/library/proofs/datatypes/first_order"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/registry"
)

// DefinableCongruence — a predicate that agrees with a definable one on
// every field-valued environment of the class is definable on it: the
// same formula and parameters test it.
var DefinableCongruence = definableCongruenceThm{family.Add(registry.ProofEntry{
	Name: "DefinableCongruence",
	Key:  "prop_85c272951f2904c6",
	Build: family.Theorem(Statement{
		Binders: "∀F:field_ops(A). ∀n:num. ∀V P Q:((num → A) → bool).",
		Hypotheses: []string{
			"ring_definable(F, n, V, P)",
			"∀ρ:(num → A). fo_env_ok(F.carrier, 𝕌, ρ) ∧ V(ρ) ⇒ (P(ρ) ⇔ Q(ρ))",
		},
		Conclusion: "ring_definable(F, n, V, Q)",
	}, func(
		a *Argument,
		F *Expr[FieldOps[A]],
		n *Expr[Nat],
		V, P, Q *Arrow[Fun[Nat, A], Bool],
		defined, agree Fact,
	) {
		a.Do(Unfold(RingDefinableDef))
		a.Show(
			"the formula testing P tests Q",
			By(defined, agree))
	}),
})}

// DefinableGuardedConjunction — when P is definable on V and Q is definable
// on the environments of V where P holds, their conjunction is definable on
// V: the parameters of Q's formula follow those of P's, and the conjunction
// of the two formulas tests Q only where the first has established P.
var DefinableGuardedConjunction = definableGuardedConjunctionThm{family.Add(registry.ProofEntry{
	Name: "DefinableGuardedConjunction",
	Key:  "prop_3483c021d9dbb56e",
	Build: family.Theorem(Statement{
		Binders: "∀F:field_ops(A). ∀n:num. ∀V P Q:((num → A) → bool).",
		Hypotheses: []string{
			"ring_definable(F, n, V, P)",
			"ring_definable(F, n, λρ:(num → A). V(ρ) ∧ P(ρ), Q)",
		},
		Conclusion: "ring_definable(F, n, V, λρ:(num → A). P(ρ) ∧ Q(ρ))",
	}, func(
		a *Argument,
		F *Expr[FieldOps[A]],
		n *Expr[Nat],
		V, P, Q *Arrow[Fun[Nat, A], Bool],
		first, second Fact,
	) {
		type env = Fun[Nat, A]
		type form = fo.Formula[IntegerPolynomial]
		X := a.TermAs[Set[A]]("F.carrier")
		U := a.TermAs[Set[Nat]]("𝕌")
		a.Do(Unfold(RingDefinableDef))
		c := a.FixAs[Nat]("c")
		above := a.Assume()
		m, sigma, phi, left := a.Unpack3As[Nat, env, form](GroupPremises(above, first.At(c)), "m", "σ", "φ")
		l := a.Conjuncts(
			left,
			"the first block starts at c",
			"its parameters are field values",
			"φ is well formed",
			"φ tests P on V")
		later := a.Have(
			"the second block may start where the first ends",
			"n ≤ m",
			ByArith(above, l[0]))
		b, tau, psi, right := a.Unpack3As[Nat, env, form](GroupPremises(later, second.At(m)), "b", "τ", "ψ")
		r := a.Conjuncts(
			right,
			"the second block starts at m",
			"its parameters are field values",
			"ψ is well formed",
			"ψ tests Q where P holds")
		joined := a.TermAs[env]("λi:num. COND(i < m, σ(i), τ(i))")
		bound := a.Have(
			"the two adjacent blocks span the claimed interval",
			"c ≤ b",
			ByArith(l[0], r[0]))
		sigmaValues := a.Have(
			"the first block's parameters are field values",
			"∀i:num. σ(i) ∈ F.carrier",
			BySets(l[1], fo.EnvOKDef.At(X, U, sigma)))
		tauValues := a.Have(
			"the second block's parameters are field values",
			"∀i:num. τ(i) ∈ F.carrier",
			BySets(r[1], fo.EnvOKDef.At(X, U, tau)))
		values := a.Have(
			"the joined parameters are field values",
			"∀i:num. COND(i < m, σ(i), τ(i)) ∈ F.carrier",
			Derive(func(z *Argument) {
				i := z.FixAs[Nat]("i")
				z.Cases(z.Term("i < m"))
				z.When(
					"read the first block",
					func(d *Argument, early Fact) {
						d.Show(
							"its entry is a field value",
							By(early, sigmaValues.At(i)))
					})
				z.Otherwise(
					"read the second block",
					func(d *Argument, late Fact) {
						d.Show(
							"its entry is a field value",
							By(late, tauValues.At(i)))
					})
			}))
		wf := a.Have(
			"the conjunction is well formed",
			"polynomial_formula_wf(fo_and(φ, ψ))",
			Simp(Fwd(pf.FormulaValidDef), Fwd(fo.WellFormedDef)),
			By(l[2], r[2], pf.FormulaValidDef.At(phi), pf.FormulaValidDef.At(psi)))
		value := a.Have(
			"on V the conjunction holds exactly where P and Q do",
			Statement{
				Binders: "∀ρ:(num → A).",
				Hypotheses: []string{
					"fo_env_ok(F.carrier, 𝕌, ρ)",
					"∀i:num. c ≤ i ∧ i < b ⇒ ρ(i) = COND(i < m, σ(i), τ(i))",
					"V(ρ)",
				},
				Conclusion: "ring_formula_eval(F, ρ, fo_and(φ, ψ)) ⇔ P(ρ) ∧ Q(ρ)",
			},
			Derive(func(z *Argument) {
				rho := z.FixAs[env]("ρ")
				given := z.Conjuncts(
					z.Assume(),
					"ρ is field-valued",
					"it carries the joined parameters",
					"it lies in V")
				firstBlock := z.Have(
					"ρ carries the first block's parameters",
					"∀i:num. c ≤ i ∧ i < m ⇒ ρ(i) = σ(i)",
					Derive(func(w *Argument) {
						i := w.FixAs[Nat]("i")
						loc := w.Assume()
						in := w.Have(
							"a slot of the first block lies before the split",
							"c ≤ i ∧ i < b ∧ i < m",
							ByArith(r[0], loc))
						w.Show(
							"read the joined parameter there",
							By(in, given[1].At(i)))
					}))
				secondBlock := z.Have(
					"ρ carries the second block's parameters",
					"∀i:num. m ≤ i ∧ i < b ⇒ ρ(i) = τ(i)",
					Derive(func(w *Argument) {
						i := w.FixAs[Nat]("i")
						loc := w.Assume()
						in := w.Have(
							"a slot of the second block lies past the split",
							"c ≤ i ∧ i < b ∧ ¬(i < m)",
							ByArith(l[0], loc))
						w.Show(
							"read the joined parameter there",
							By(in, given[1].At(i)))
					}))
				one := z.Have(
					"φ holds exactly where P does",
					"ring_formula_eval(F, ρ, φ) ⇔ P(ρ)",
					By(given[0], given[2], firstBlock, l[3].At(rho)))
				two := z.Have(
					"where P holds, ψ holds exactly where Q does",
					"P(ρ) ⇒ (ring_formula_eval(F, ρ, ψ) ⇔ Q(ρ))",
					By(given[0], given[2], secondBlock, r[3].At(rho)))
				and := z.Have(
					"the conjunction holds where both formulas do",
					"ring_formula_eval(F, ρ, fo_and(φ, ψ)) ⇔ ring_formula_eval(F, ρ, φ) ∧ ring_formula_eval(F, ρ, ψ)",
					Simp(Fwd(rf.RingFormulaEvalDef), Fwd(fo.EvalDef)),
					Basic())
				z.Show(
					"the two formulas hold exactly where P and Q do",
					By(one, two, and))
			}))
		a.Take(b)
		a.Take(joined)
		a.Take(a.TermAs[form]("fo_and(φ, ψ)"))
		a.Show(
			"the joined parameters and the conjunction define P and Q together",
			By(bound, values, wf, value, fo.EnvOKDef.At(X, U, joined)))
	}),
})}

// DefinableConjunction — the conjunction of two predicates definable on V
// is definable on V: a definition of the second on V serves on the part of V
// where the first holds, and DefinableGuardedConjunction joins the two.
var DefinableConjunction = definableConjunctionThm{family.Add(registry.ProofEntry{
	Name: "DefinableConjunction",
	Key:  "prop_3a2a96d1532a85e7",
	Build: family.Theorem(Statement{
		Binders: "∀F:field_ops(A). ∀n:num. ∀V P Q:((num → A) → bool).",
		Hypotheses: []string{
			"ring_definable(F, n, V, P)",
			"ring_definable(F, n, V, Q)",
		},
		Conclusion: "ring_definable(F, n, V, λρ:(num → A). P(ρ) ∧ Q(ρ))",
	}, func(
		a *Argument,
		F *Expr[FieldOps[A]],
		n *Expr[Nat],
		V, P, Q *Arrow[Fun[Nat, A], Bool],
		first, second Fact,
	) {
		type env = Fun[Nat, A]
		type form = fo.Formula[IntegerPolynomial]
		defined := a.Unfolded(second, RingDefinableDef)
		narrowed := a.Have(
			"the definition of Q on V serves where P also holds",
			"ring_definable(F, n, λρ:(num → A). V(ρ) ∧ P(ρ), Q)",
			Simp(Fwd(RingDefinableDef)),
			Derive(func(b *Argument) {
				c := b.FixAs[Nat]("c")
				above := b.Assume()
				end, sigma, phi, data := b.Unpack3As[Nat, env, form](
					GroupPremises(above, defined.At(c)), "b", "σ", "φ")
				b.Take(end)
				b.Take(sigma)
				b.Take(phi)
				b.Show(
					"the same formula and parameters",
					By(data))
			}))
		a.Show(
			"join the two definitions",
			By(first, narrowed, DefinableGuardedConjunction.At(F, n, V, P, Q)))
	}),
})}

// DefinableFiniteConjunction — the conjunction of finitely many predicates
// definable on V is definable on V: the true formula defines the empty
// conjunction, and two definitions conjoin.
var DefinableFiniteConjunction = definableFiniteConjunctionThm{family.Add(registry.ProofEntry{
	Name: "DefinableFiniteConjunction",
	Key:  "prop_f22a187bce58bb5f",
	Build: family.Theorem(Statement{
		Binders: "∀F:field_on(A). ∀n:num. ∀V:((num → A) → bool). ∀I:set(B). ∀D:(B → (num → A) → bool).",
		Hypotheses: []string{
			"finite(I)",
			"∀i:B. i ∈ I ⇒ ring_definable(F, n, V, D(i))",
		},
		Conclusion: "ring_definable(F, n, V, λρ:(num → A). ∀i:B. i ∈ I ⇒ D(i, ρ))",
	}, func(
		a *Argument,
		F field.FieldFact[on.F],
		n *Expr[Nat],
		V *Arrow[Fun[Nat, A], Bool],
		I *Expr[Set[B]],
		D *Arrow2[B, Fun[Nat, A], Bool],
		finite, members Fact,
	) {
		type env = Fun[Nat, A]
		type form = fo.Formula[IntegerPolynomial]
		ff := a.TermAs[FieldOps[A]]("F")
		R := a.TermAs[mr.RingOps[A]]("field_ring(F)")
		zero := a.Have(
			"zero is a field value",
			"F.zero ∈ F.carrier",
			By(field.RingOn.Read(F), comm_ring.ZeroIn.At(R), field.FieldRingDef.At(ff)))
		top := a.Have(
			"the true formula, with no parameters, defines the true predicate",
			"ring_definable(F, n, V, λρ:(num → A). ⊤)",
			Simp(Fwd(RingDefinableDef)),
			Derive(func(b *Argument) {
				c := b.FixAs[Nat]("c")
				b.Assume()
				anything := b.TermAs[env]("λi:num. F.zero")
				empty := b.Have(
					"the parameter block is empty",
					"c ≤ c",
					ByArith())
				filled := b.Have(
					"zero at every slot is a field-valued environment",
					"fo_env_ok(F.carrier, 𝕌, λi:num. F.zero)",
					Simp(Fwd(fo.EnvOKDef)),
					By(zero))
				holds := b.Have(
					"the true formula holds at every environment",
					"∀ρ:(num → A). ring_formula_eval(F, ρ, ring_true_formula)",
					By(RingTrueFormulaHolds))
				b.Take(c)
				b.Take(anything)
				b.Take(b.TermAs[form]("ring_true_formula"))
				b.Show(
					"the true formula is well formed and holds everywhere",
					By(empty, filled, RingTrueFormulaSupport, holds))
			}))
		conj := a.Have(
			"predicates definable on V are closed under conjunction",
			Statement{
				Binders: "∀P Q:((num → A) → bool).",
				Hypotheses: []string{
					"ring_definable(F, n, V, P)",
					"ring_definable(F, n, V, Q)",
				},
				Conclusion: "ring_definable(F, n, V, λρ:(num → A). P(ρ) ∧ Q(ρ))",
			},
			Derive(func(b *Argument) {
				P := b.FixAs[Fun[env, Bool]]("P")
				Q := b.FixAs[Fun[env, Bool]]("Q")
				both := b.Conjuncts(
					b.Assume(),
					"P is definable on V",
					"Q is definable on V")
				forQ := b.Unfolded(both[1], RingDefinableDef)
				narrower := b.Have(
					"Q stays definable on the environments of V where P holds",
					"ring_definable(F, n, λρ:(num → A). V(ρ) ∧ P(ρ), Q)",
					Simp(Fwd(RingDefinableDef)),
					By(forQ))
				b.Show(
					"conjoin the two definitions",
					By(both[0], narrower, At(DefinableGuardedConjunction, ff, n, V, P, Q)))
			}))
		a.Show(
			"conjoin the definitions one index at a time",
			By(
				top,
				conj,
				finite,
				members,
				At(
					finite_set.FiniteConjunctionClosed,
					a.TermAs[Set[Set[env]]]("λP:((num → A) → bool). ring_definable(F, n, V, P)"),
					I,
					D)))
	}),
})}

// DefinableZeroSet — where a finite system of polynomials vanishes at the
// coordinate block is definable above that block, on any class: an
// equation is the atom of an integer polynomial whose coefficients are
// parameters, and finitely many definitions conjoin.
var DefinableZeroSet = definableZeroSetThm{family.Add(registry.ProofEntry{
	Name: "DefinableZeroSet",
	Key:  "prop_830658e38676f2b6",
	Build: family.Theorem(Statement{
		Binders: "∀F:field_on(A). ∀n x:num. ∀V:((num → A) → bool). ∀Z:set((num → num) → A).",
		Hypotheses: []string{
			"finite(Z)",
			"Z ⊆ polynomial_algebra(field_ring(F), {i:num | i < n})",
		},
		Conclusion: "ring_definable(F, " +
			"    x + n, " +
			"    V, " +
			"    λρ:(num → A). ∀p:((num → num) → A). " +
			"        p ∈ Z ⇒ " +
			"        polynomial_value(field_ring(F), p, decode_tuple(field_ring(F), n, x, ρ)) = F.zero)",
	}, func(
		a *Argument,
		F field.FieldFact[on.F],
		n, x *Expr[Nat],
		V *Arrow[Fun[Nat, A], Bool],
		Z *Expr[Set[Fun[Fun[Nat, Nat], A]]],
		finite, over Fact,
	) {
		type env = Fun[Nat, A]
		type form = fo.Formula[IntegerPolynomial]
		type poly = Fun[Fun[Nat, Nat], A]
		ff := a.TermAs[FieldOps[A]]("F")
		R := a.TermAs[mr.RingOps[A]]("field_ring(F)")
		X := a.TermAs[Set[A]]("F.carrier")
		U := a.TermAs[Set[Nat]]("𝕌")
		ring := field.RingOn.Read(F)
		inside := a.Have(
			"every equation of the system is a polynomial in the coordinates",
			"∀q:((num → num) → A). q ∈ Z ⇒ q ∈ polynomial_algebra(field_ring(F), {i:num | i < n})",
			BySets(over))
		ringOfF := a.Have(
			"the field's ring has the field's carrier and zero",
			"field_ring(F).carrier = F.carrier ∧ field_ring(F).zero = F.zero",
			By(field.FieldRingDef.At(ff)))
		each := a.Have(
			"each equation of the system is definable",
			Statement{
				Binders: "∀p:((num → num) → A).",
				Hypotheses: []string{
					"p ∈ Z",
				},
				Conclusion: "ring_definable(F, " +
					"    x + n, " +
					"    V, " +
					"    λρ:(num → A). " +
					"        polynomial_value(field_ring(F), p, decode_tuple(field_ring(F), n, x, ρ)) = F.zero)",
			},
			Derive(func(b *Argument) {
				p := b.FixAs[poly]("p")
				inZ := b.Assume()
				b.Do(Simp(Fwd(RingDefinableDef)))
				c := b.FixAs[Nat]("c")
				above := b.Assume()
				end, sigma, _, codes := b.Obtain3As[Nat, env, Fun[poly, IntegerPolynomial]](
					"write the coefficients of the system as parameters in one block at c",
					"∃b:num. ∃σ:(num → A). ∃K:(((num → num) → A) → (num → num) → int). "+
						"    c ≤ b ∧ "+
						"    (∀j:num. σ(j) ∈ field_ring(F).carrier) ∧ "+
						"    (∀q:((num → num) → A). "+
						"        q ∈ Z ⇒ integer_polynomial(K(q)) ∧ integer_polynomial_vars(K(q)) ⊆ {j:num | j < b}) ∧ "+
						"    (∀ρ:(num → A). ∀q:((num → num) → A). "+
						"        (∀j:num. ρ(j) ∈ field_ring(F).carrier) ∧ "+
						"        (∀j:num. c ≤ j ∧ j < b ⇒ ρ(j) = σ(j)) ∧ "+
						"        q ∈ Z ⇒ "+
						"        integer_polynomial_eval(field_ring(F), ρ, K(q)) = "+
						"        polynomial_value(field_ring(F), q, decode_tuple(field_ring(F), n, x, ρ)))",
					By(
						ring,
						finite,
						above,
						inside,
						pe.IndexedParameterExpressions.At(
							R, Z, n, x, c, b.TermAs[Fun[poly, poly]]("λq:((num → num) → A). q"))),
					Named("b", "σ", "K"))
				parts := b.Conjuncts(
					codes,
					"the block starts at c",
					"its parameters are field values",
					"each code is an integer polynomial",
					"a code evaluates to its polynomial at the decoded tuple")
				wf := b.Have(
					"the atom of p's code is well formed",
					"polynomial_formula_wf(fo_atom(K(p)))",
					Simp(Fwd(pf.FormulaValidDef), Fwd(fo.WellFormedDef)),
					By(inZ, parts[2]))
				tests := b.Have(
					"with the parameters in place, the atom tests the equation",
					Statement{
						Binders: "∀ρ:(num → A).",
						Hypotheses: []string{
							"fo_env_ok(F.carrier, 𝕌, ρ)",
							"∀j:num. c ≤ j ∧ j < b ⇒ ρ(j) = σ(j)",
							"V(ρ)",
						},
						Conclusion: "ring_formula_eval(F, ρ, fo_atom(K(p))) ⇔ " +
							"polynomial_value(field_ring(F), p, decode_tuple(field_ring(F), n, x, ρ)) = F.zero",
					},
					Derive(func(z *Argument) {
						rho := z.FixAs[env]("ρ")
						given := z.Assume()
						entries := z.Have(
							"ρ's entries are field values",
							"∀j:num. ρ(j) ∈ F.carrier",
							BySets(given, fo.EnvOKDef.At(X, U, rho)))
						value := z.Have(
							"p's code evaluates to the value of p",
							"integer_polynomial_eval(field_ring(F), ρ, K(p)) = "+
								"polynomial_value(field_ring(F), p, decode_tuple(field_ring(F), n, x, ρ))",
							By(given, inZ, ringOfF, entries, parts[3].At(rho, p)))
						z.Show(
							"the atom says that the code vanishes",
							Simp(Fwd(rf.RingFormulaEvalDef), Fwd(fo.EvalDef), Fwd(rf.RingFormulaAtomDef)),
							By(value, ringOfF))
					}))
				b.Take(end)
				b.Take(sigma)
				b.Take(b.TermAs[form]("fo_atom(K(p))"))
				b.Show(
					"p's code with its parameters defines the equation",
					By(parts[0], parts[1], ringOfF, wf, tests, fo.EnvOKDef.At(X, U, sigma)))
			}))
		a.Show(
			"finitely many equations conjoin",
			By(
				F,
				finite,
				each,
				At(DefinableFiniteConjunction, ff, a.TermAs[Nat]("x + n"), V, Z,
					a.TermAs[Fun[poly, Fun[env, Bool]]]("λp:((num → num) → A). λρ:(num → A). "+
						"    polynomial_value(field_ring(F), p, decode_tuple(field_ring(F), n, x, ρ)) = F.zero"))))
	}),
})}

// DefinableNegation — the negation of a predicate definable on V is
// definable on V: the negated formula, with the same parameters, tests it.
var DefinableNegation = definableNegationThm{family.Add(registry.ProofEntry{
	Name: "DefinableNegation",
	Key:  "prop_c36c66af393e1724",
	Build: family.Theorem(Statement{
		Binders:    "∀F:field_ops(A). ∀n:num. ∀V P:((num → A) → bool).",
		Hypotheses: []string{"ring_definable(F, n, V, P)"},
		Conclusion: "ring_definable(F, n, V, λρ:(num → A). ¬P(ρ))",
	}, func(
		a *Argument,
		F *Expr[FieldOps[A]],
		n *Expr[Nat],
		V, P *Arrow[Fun[Nat, A], Bool],
		defined Fact,
	) {
		type env = Fun[Nat, A]
		type form = fo.Formula[IntegerPolynomial]
		a.Do(Unfold(RingDefinableDef))
		c := a.FixAs[Nat]("c")
		above := a.Assume()
		b, sigma, phi, data := a.Unpack3As[Nat, env, form](
			GroupPremises(above, defined.At(c)), "b", "σ", "φ")
		parts := a.Conjuncts(
			data,
			"the block starts at c",
			"its parameters are field values",
			"φ is well formed",
			"φ tests P on V")
		wf := a.Have(
			"the negation is well formed",
			"polynomial_formula_wf(fo_not(φ))",
			Simp(Fwd(pf.FormulaValidDef), Fwd(fo.WellFormedDef)),
			By(parts[2], pf.FormulaValidDef.At(phi)))
		value := a.Have(
			"on V the negation holds exactly where P fails",
			Statement{
				Binders: "∀ρ:(num → A).",
				Hypotheses: []string{
					"fo_env_ok(F.carrier, 𝕌, ρ)",
					"∀i:num. c ≤ i ∧ i < b ⇒ ρ(i) = σ(i)",
					"V(ρ)",
				},
				Conclusion: "ring_formula_eval(F, ρ, fo_not(φ)) ⇔ ¬P(ρ)",
			},
			Derive(func(z *Argument) {
				rho := z.FixAs[env]("ρ")
				given := z.Assume()
				negated := z.Have(
					"the negation holds where φ fails",
					"ring_formula_eval(F, ρ, fo_not(φ)) ⇔ ¬ring_formula_eval(F, ρ, φ)",
					Simp(Fwd(rf.RingFormulaEvalDef), Fwd(fo.EvalDef)),
					Basic())
				z.Show(
					"φ holds exactly where P does",
					By(given, negated, parts[3].At(rho)))
			}))
		a.Take(b)
		a.Take(sigma)
		a.Take(a.TermAs[form]("fo_not(φ)"))
		a.Show(
			"the same parameters and the negated formula define the negation",
			By(parts[0], parts[1], wf, value))
	}),
})}

// DefinableNonzeroCoordinate — that one of finitely many chosen coordinates
// of the block is nonzero is definable above the block, on any class: it is
// the negation of the zero set of those coordinates, each a variable.
var DefinableNonzeroCoordinate = definableNonzeroCoordinateThm{family.Add(registry.ProofEntry{
	Name: "DefinableNonzeroCoordinate",
	Key:  "prop_7416b6bed1fbfbe4",
	Build: family.Theorem(Statement{
		Binders: "∀F:field_on(A). ∀n x:num. ∀V:((num → A) → bool). ∀E:set(B). ∀j:(B → num).",
		Hypotheses: []string{
			"finite(E)",
			"∀e:B. e ∈ E ⇒ j(e) < n",
		},
		Conclusion: "ring_definable(F, " +
			"    x + n, " +
			"    V, " +
			"    λρ:(num → A). ∃e:B. e ∈ E ∧ decode_tuple(field_ring(F), n, x, ρ, j(e)) ≠ F.zero)",
	}, func(
		a *Argument,
		F field.FieldFact[on.F],
		n, x *Expr[Nat],
		V *Arrow[Fun[Nat, A], Bool],
		E *Expr[Set[B]],
		j *Arrow[B, Nat],
		finite, below Fact,
	) {
		type env = Fun[Nat, A]
		type poly = Fun[Fun[Nat, Nat], A]
		ff := a.TermAs[FieldOps[A]]("F")
		R := a.TermAs[mr.RingOps[A]]("field_ring(F)")
		ring := field.RingOn.Read(F)
		variables := a.TermAs[Set[poly]]("image(λe:B. polynomial_algebra_var(field_ring(F), j(e)), E)")
		system := a.Have(
			"the chosen coordinates are finitely many variables of the block",
			"finite(image(λe:B. polynomial_algebra_var(field_ring(F), j(e)), E)) ∧ "+
				"image(λe:B. polynomial_algebra_var(field_ring(F), j(e)), E) ⊆ "+
				"polynomial_algebra(field_ring(F), {i:num | i < n})",
			Derive(func(b *Argument) {
				inBlock := b.Have(
					"each variable is one of the block",
					Statement{
						Binders: "∀e:B.",
						Hypotheses: []string{
							"e ∈ E",
						},
						Conclusion: "polynomial_algebra_var(field_ring(F), j(e)) ∈ " +
							"polynomial_algebra(field_ring(F), {i:num | i < n})",
					},
					Derive(func(c *Argument) {
						e := c.FixAs[B]("e")
						in := c.Assume()
						c.Show(
							"j(e) lies below n",
							By(
								ring,
								in,
								below,
								pa.PolynomialAlgebraVarIn.At(R, c.TermAs[Set[Nat]]("{i:num | i < n}"), j.Apply(e))))
					}))
				count := b.Have(
					"a finite image of E",
					"finite(image(λe:B. polynomial_algebra_var(field_ring(F), j(e)), E))",
					By(
						finite,
						finite_set.FiniteImage.At(
							b.TermAs[Fun[B, poly]]("λe:B. polynomial_algebra_var(field_ring(F), j(e))"), E)))
				inside := b.Have(
					"inside the polynomials of the block",
					"image(λe:B. polynomial_algebra_var(field_ring(F), j(e)), E) ⊆ "+
						"polynomial_algebra(field_ring(F), {i:num | i < n})",
					BySets(inBlock))
				b.Show(
					"both",
					By(count, inside))
			}))
		zeros := a.Have(
			"that the chosen coordinates all vanish is definable",
			"ring_definable(F, "+
				"    x + n, "+
				"    V, "+
				"    λρ:(num → A). ∀p:((num → num) → A). "+
				"        p ∈ image(λe:B. polynomial_algebra_var(field_ring(F), j(e)), E) ⇒ "+
				"        polynomial_value(field_ring(F), p, decode_tuple(field_ring(F), n, x, ρ)) = F.zero)",
			By(F, system, DefinableZeroSet.At(ff, n, x, V, variables)))
		negated := a.Have(
			"so is that one of them does not",
			"ring_definable(F, "+
				"    x + n, "+
				"    V, "+
				"    λρ:(num → A). ¬∀p:((num → num) → A). "+
				"        p ∈ image(λe:B. polynomial_algebra_var(field_ring(F), j(e)), E) ⇒ "+
				"        polynomial_value(field_ring(F), p, decode_tuple(field_ring(F), n, x, ρ)) = F.zero)",
			By(
				zeros,
				At(DefinableNegation, ff, a.TermAs[Nat]("x + n"), V,
					a.TermAs[Fun[env, Bool]]("λρ:(num → A). ∀p:((num → num) → A). "+
						"    p ∈ image(λe:B. polynomial_algebra_var(field_ring(F), j(e)), E) ⇒ "+
						"    polynomial_value(field_ring(F), p, decode_tuple(field_ring(F), n, x, ρ)) = F.zero"))))
		read := a.Have(
			"a variable takes the value of its coordinate",
			Statement{
				Binders:    "∀ρ:(num → A).",
				Hypotheses: []string{"fo_env_ok(F.carrier, 𝕌, ρ)", "V(ρ)"},
				Conclusion: "(¬∀p:((num → num) → A). " +
					"    p ∈ image(λe:B. polynomial_algebra_var(field_ring(F), j(e)), E) ⇒ " +
					"    polynomial_value(field_ring(F), p, decode_tuple(field_ring(F), n, x, ρ)) = F.zero) ⇔ " +
					"∃e:B. e ∈ E ∧ decode_tuple(field_ring(F), n, x, ρ, j(e)) ≠ F.zero",
			},
			Derive(func(b *Argument) {
				rho := b.FixAs[env]("ρ")
				given := b.Assume()
				point := b.TermAs[env]("decode_tuple(field_ring(F), n, x, ρ)")
				coordinates := b.Have(
					"a chosen coordinate of the decoded tuple is a field value",
					"∀e:B. e ∈ E ⇒ decode_tuple(field_ring(F), n, x, ρ, j(e)) ∈ field_ring(F).carrier",
					Derive(func(c *Argument) {
						e := c.FixAs[B]("e")
						in := c.Assume()
						c.Show(
							"it is the entry of ρ at x + j(e)",
							BySets(
								in,
								below,
								given,
								fo.EnvOKDef.At(c.TermAs[Set[A]]("F.carrier"), c.TermAs[Set[Nat]]("𝕌"), rho),
								field.FieldRingDef.At(ff),
								pe.DecodeTupleDef.At(R, n, x, rho, j.Apply(e))))
					}))
				values := b.Have(
					"the variable of j(e) takes the coordinate j(e)",
					Statement{
						Binders:    "∀e:B.",
						Hypotheses: []string{"e ∈ E"},
						Conclusion: "polynomial_value(field_ring(F), " +
							"    polynomial_algebra_var(field_ring(F), j(e)), " +
							"    decode_tuple(field_ring(F), n, x, ρ)) = " +
							"decode_tuple(field_ring(F), n, x, ρ, j(e))",
					},
					Derive(func(c *Argument) {
						e := c.FixAs[B]("e")
						in := c.Assume()
						c.Show(
							"evaluate the variable",
							By(in, coordinates, ring, pe.PolynomialValueVar.At(R, point, j.Apply(e))))
					}))
				b.Show(
					"a vanishing variable is a vanishing coordinate",
					BySets(values))
			}))
		a.Show(
			"the two predicates agree on every field-valued environment",
			By(
				negated,
				read,
				At(DefinableCongruence, ff, a.TermAs[Nat]("x + n"), V,
					a.TermAs[Fun[env, Bool]]("λρ:(num → A). ¬∀p:((num → num) → A). "+
						"    p ∈ image(λe:B. polynomial_algebra_var(field_ring(F), j(e)), E) ⇒ "+
						"    polynomial_value(field_ring(F), p, decode_tuple(field_ring(F), n, x, ρ)) = F.zero"),
					a.TermAs[Fun[env, Bool]](
						"λρ:(num → A). ∃e:B. e ∈ E ∧ decode_tuple(field_ring(F), n, x, ρ, j(e)) ≠ F.zero"))))
	}),
})}

// DefinablePinnedProjection — projecting the coordinate block out of a
// definable predicate, with some of its coordinates pinned to earlier
// slots, leaves a definable predicate: quantify the block in the formula,
// conjoined with the equations that pin those coordinates.
var DefinablePinnedProjection = definablePinnedProjectionThm{family.Add(registry.ProofEntry{
	Name: "DefinablePinnedProjection",
	Key:  "prop_aeb6d2fd14b3e8a4",
	Build: family.Theorem(Statement{
		Binders: "∀F:field_on(A). ∀x m:num. ∀Q:((num → A) → bool). ∀E:set(B). ∀f h:(B → num).",
		Hypotheses: []string{
			"finite(E)",
			"∀e:B. e ∈ E ⇒ f(e) < x ∧ h(e) < m",
			"∀u v:(num → A). " +
				"    fo_env_ok(F.carrier, 𝕌, u) ∧ fo_env_ok(F.carrier, 𝕌, v) ∧ (∀i:num. i < m ⇒ u(i) = v(i)) ⇒ " +
				"    (Q(u) ⇔ Q(v))",
			"ring_definable(F, x + m, λρ:(num → A). ⊤, λρ:(num → A). Q(decode_tuple(field_ring(F), m, x, ρ)))",
		},
		Conclusion: "ring_definable(F, " +
			"    x + m, " +
			"    λη:(num → A). ⊤, " +
			"    λη:(num → A). ∃u:(num → A). " +
			"        fo_env_ok(F.carrier, 𝕌, u) ∧ (∀e:B. e ∈ E ⇒ u(h(e)) = η(f(e))) ∧ Q(u))",
	}, func(
		a *Argument,
		F field.FieldFact[on.F],
		x, m *Expr[Nat],
		Q *Arrow[Fun[Nat, A], Bool],
		E *Expr[Set[B]],
		f, h *Arrow[B, Nat],
		finite, slots, local, defined Fact,
	) {
		type env = Fun[Nat, A]
		type form = fo.Formula[IntegerPolynomial]
		ff := a.TermAs[FieldOps[A]]("F")
		a.Do(Unfold(RingDefinableDef))
		c := a.FixAs[Nat]("c")
		above := a.Assume()
		b, sigma, phi, data := a.Unpack3As[Nat, env, form](
			GroupPremises(above, defined.At(c)), "b", "σ", "φ")
		parts := a.Conjuncts(
			data,
			"the parameter block starts at c",
			"its parameters are field values",
			"φ is well formed",
			"φ tests Q at the decoded tuple")
		psi, projected := a.ObtainAs[form](
			"quantify the coordinate block, keeping the pinned coordinates",
			"∃ψ:fo_formula((num → num) → int). "+
				"    polynomial_formula_wf(ψ) ∧ "+
				"    (∀ρ:(num → A). "+
				"        fo_env_ok(F.carrier, 𝕌, ρ) ⇒ "+
				"        (ring_formula_eval(F, ρ, ψ) ⇔ "+
				"            ∃v:(num → A). "+
				"                (∀j:num. j < m ⇒ v(j) ∈ F.carrier) ∧ "+
				"                (∀e:B. e ∈ E ⇒ v(h(e)) = ρ(f(e))) ∧ "+
				"                ring_formula_eval(F, fo_update_range(ρ, x, m, v), φ)))",
			By(F, finite, slots, parts[2], At(pinnedCoordinateProjection, ff, E, f, h, x, m, phi)),
			Named("ψ"))
		props := a.Conjuncts(
			projected,
			"ψ is well formed",
			"ψ tests the pinned projection of φ")
		tests := a.Have(
			"with the parameters in place, ψ tests the pinned projection of Q",
			Statement{
				Binders: "∀η:(num → A).",
				Hypotheses: []string{
					"fo_env_ok(F.carrier, 𝕌, η)",
					"∀i:num. c ≤ i ∧ i < b ⇒ η(i) = σ(i)",
				},
				Conclusion: "ring_formula_eval(F, η, ψ) ⇔ " +
					"∃u:(num → A). fo_env_ok(F.carrier, 𝕌, u) ∧ (∀e:B. e ∈ E ⇒ u(h(e)) = η(f(e))) ∧ Q(u)",
			},
			Derive(func(z *Argument) {
				eta := z.FixAs[env]("η")
				given := z.Conjuncts(
					z.Assume(),
					"η is field-valued",
					"η carries the parameters")
				pins := z.Have(
					"the pinned coordinates lie in the block",
					"∀e:B. e ∈ E ⇒ h(e) < m",
					By(slots))
				equiv := z.Have(
					"a field-valued tuple with the pins exists exactly when the block has a witness",
					"(∃u:(num → A). fo_env_ok(F.carrier, 𝕌, u) ∧ (∀e:B. e ∈ E ⇒ u(h(e)) = η(f(e))) ∧ Q(u)) ⇔ "+
						"(∃v:(num → A). "+
						"    (∀i:num. i < m ⇒ v(i) ∈ F.carrier) ∧ "+
						"    (∀e:B. e ∈ E ⇒ v(h(e)) = η(f(e))) ∧ "+
						"    ring_formula_eval(F, fo_update_range(η, x, m, v), φ))",
					By(
						F,
						above,
						given[0],
						given[1],
						pins,
						parts[3],
						local,
						At(
							decodedWitnessProjection,
							ff,
							x,
							m,
							c,
							b,
							sigma,
							eta,
							phi,
							Q,
							E,
							h,
							z.TermAs[Fun[B, A]]("λe:B. η(f(e))"))))
				z.Show(
					"read ψ through that equivalence",
					By(given[0], props[1].At(eta), equiv))
			}))
		a.Take(b)
		a.Take(sigma)
		a.Take(psi)
		a.Show(
			"the block's parameters and ψ define the pinned projection",
			By(parts[0], parts[1], props[0], tests))
	}),
})}

// GuardedPinnedProjection — a finite system cuts out the legal tuples, and a
// condition is definable on the legal tuples above the coordinates. Then the
// legal tuples meeting the condition, projected with some coordinates pinned
// to earlier slots, are definable above the coordinates: the legal tuples are
// a zero set (DefinableZeroSet), the condition conjoins with them
// (DefinableGuardedConjunction), and the pinned projection of the conjunction
// is definable (DefinablePinnedProjection).
var GuardedPinnedProjection = guardedPinnedProjectionThm{family.Add(registry.ProofEntry{
	Name: "GuardedPinnedProjection",
	Key:  "prop_f2270aed988de75",
	Build: family.Theorem(Statement{Abbrev: Abbrev{
		{Name: "coords", Text: "λρ:(num→A). decode_tuple(field_ring(F),m,x,ρ)"},
		{Name: "van", Text: "λu:(num→A). ∀p:((num→num)→A). " +
			"    p∈Z ⇒ polynomial_value(field_ring(F),p,u)=F.zero"},
		{Name: "legal", Text: "λρ:(num→A). W(«coords»(ρ))"},
		{Name: "test", Text: "λρ:(num→A). D(«coords»(ρ))"},
		{Name: "both", Text: "λu:(num→A). W(u) ∧ D(u)"},
		{Name: "pin", Text: "λρ:(num→A). λv:(num→A). ∀e:B. e∈E ⇒ v(h(e))=ρ(f(e))"},
		{Name: "floor", Text: "x+m"},
	}, Binders: "∀F:field_on(A). " +
		"∀n m x:num. " +
		"∀Z:set(((num→num)→A)). " +
		"∀W D:((num→A)→bool). " +
		"∀E:set(B). " +
		"∀f h:(B→num).",
		Hypotheses: []string{
			"n≤m",
			"finite(Z)",
			"Z⊆polynomial_algebra(field_ring(F),{i:num|i<n})",
			"∀u:(num→A). fo_env_ok(F.carrier,𝕌,u) ⇒ (W(u) ⇔ «van»(u))",
			"finite(E)",
			"∀e:B. e∈E ⇒ f(e)<x ∧ h(e)<m",
			"∀u v:(num→A). " +
				"    fo_env_ok(F.carrier,𝕌,u) ∧ fo_env_ok(F.carrier,𝕌,v) ∧ (∀i:num. i<m ⇒ u(i)=v(i)) ⇒ " +
				"    («both»(u) ⇔ «both»(v))",
			"ring_definable(F, «floor», «legal», «test»)",
		},
		Conclusion: "ring_definable(F, " +
			"    «floor», " +
			"    λη:(num → A). ⊤, " +
			"    λη:(num → A). ∃u:(num → A). fo_env_ok(F.carrier, 𝕌, u) ∧ «pin»(η, u) ∧ «both»(u))",
	}, func(
		a *Argument,
		F field.FieldFact[on.F],
		n, m, x *Expr[Nat],
		Z *Expr[Set[Fun[Fun[Nat, Nat], A]]],
		W, D *Arrow[Fun[Nat, A], Bool],
		E *Expr[Set[B]],
		f, h *Arrow[B, Nat],
		nm, finite, polys, legal, finPins, slots, local, guarded Fact,
	) {
		type env = Fun[Nat, A]
		ff := a.TermAs[FieldOps[A]]("F")
		R := a.TermAs[mr.RingOps[A]]("field_ring(F)")
		type form = fo.Formula[IntegerPolynomial]
		everywhere := a.TermAs[Fun[env, Bool]]("λρ:(num→A). ⊤")
		envOK := a.Have(
			"a field-valued environment is field-valued at every slot",
			"∀ρ:(num→A). fo_env_ok(F.carrier, 𝕌, ρ) ⇔ (∀i:num. ρ(i)∈F.carrier)",
			Simp(Fwd(fo.EnvOKDef)),
			BySets())
		floor := a.TermAs[Nat]("«floor»")
		low := a.Have(
			"the system's variables lie among the coordinates",
			"{i:num|i<n}⊆{i:num|i<m}",
			Derive(func(z *Argument) {
				bounds := z.Have(
					"each variable of the system is a coordinate",
					"∀i:num. i<n ⇒ i<m",
					ByArith(nm))
				z.Show(
					"include the smaller segment",
					BySets(bounds))
			}))
		over := a.Have(
			"the system's equations are polynomials in the coordinates",
			"Z⊆polynomial_algebra(field_ring(F),{i:num|i<m})",
			BySets(
				polys,
				low,
				At(
					pa.PolynomialAlgebraSubset,
					R,
					a.TermAs[Set[Nat]]("{i:num|i<n}"),
					a.TermAs[Set[Nat]]("{i:num|i<m}"))))
		zero := a.Have(
			"zero padding is a field value",
			"field_ring(F).zero∈F.carrier",
			By(field.RingOn.Read(F), comm_ring.ZeroIn.At(R), field.FieldRingDef.At(ff)))
		total := a.Have(
			"decoding a field-valued environment gives a field-valued tuple",
			"∀ρ:(num→A). (∀i:num. ρ(i)∈F.carrier) ⇒ (∀i:num. «coords»(ρ,i)∈F.carrier)",
			Derive(func(z *Argument) {
				rho := z.FixAs[env]("ρ")
				vals := z.Assume()
				i := z.FixAs[Nat]("i")
				z.Cases(z.Term("i<m"))
				z.When(
					"read an entry inside the block",
					func(y *Argument, lt Fact) {
						y.Show(
							"take the corresponding field value",
							By(Normalized, lt, vals.At(y.TermAs[Nat]("x+i")), pe.DecodeTupleDef.At(R, m, x, rho, i)))
					})
				z.Otherwise(
					"pad with zero",
					func(y *Argument, out Fact) {
						y.Show(
							"the padded entry lies in the field",
							By(Normalized, out, zero, pe.DecodeTupleDef.At(R, m, x, rho, i)))
					})
			}))
		vanishing := a.TermAs[Fun[env, Bool]]("λρ:(num→A). «van»(«coords»(ρ))")
		legality := a.TermAs[Fun[env, Bool]]("«legal»")
		testing := a.TermAs[Fun[env, Bool]]("«test»")
		zeros := a.Have(
			"where the system vanishes is definable",
			"ring_definable(F, «floor», λρ:(num→A). ⊤, λρ:(num→A). «van»(«coords»(ρ)))",
			By(F, finite, over, At(DefinableZeroSet, ff, m, x, everywhere, Z)))
		agree := a.Have(
			"on field-valued environments the system vanishes exactly at the legal tuples",
			"∀ρ:(num→A). fo_env_ok(F.carrier, 𝕌, ρ) ⇒ («van»(«coords»(ρ)) ⇔ «legal»(ρ))",
			Derive(func(z *Argument) {
				rho := z.FixAs[env]("ρ")
				held := z.Assume()
				coords := z.TermAs[env]("«coords»(ρ)")
				z.Show(
					"legality is the vanishing of the system",
					By(held, envOK.At(rho), total.At(rho), envOK.At(coords), legal.At(coords)))
			}))
		legalDefined := a.Have(
			"legality is definable",
			"ring_definable(F, «floor», λρ:(num→A). ⊤, «legal»)",
			By(zeros, agree, At(DefinableCongruence, ff, floor, everywhere, vanishing, legality)))
		bothDefined := a.Have(
			"the legal tuples meeting the condition are definable",
			"ring_definable(F, «floor», λρ:(num→A). ⊤, λρ:(num→A). «legal»(ρ) ∧ «test»(ρ))",
			By(
				legalDefined,
				guarded,
				At(DefinableGuardedConjunction, ff, floor, everywhere, legality, testing)))
		a.Show(
			"their pinned projection is definable",
			By(
				F,
				finPins,
				slots,
				local,
				bothDefined,
				At(DefinablePinnedProjection, ff, x, m, a.TermAs[Fun[env, Bool]]("«both»"), E, f, h)))
	}),
})}
