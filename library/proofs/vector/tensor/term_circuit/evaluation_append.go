package term_circuit

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/registry"
)

// ProbeLimitEvaluationAppend — consecutive evaluations form a single evaluation
// with the same final contexts. Before the join the readings are unchanged.
// From the join onward, shifting the index back by b recovers both the
// reading and the context in which the second evaluation makes it.
var ProbeLimitEvaluationAppend = probeLimitEvaluationAppendThm{family.Add(registry.ProofEntry{
	Name: "ProbeLimitEvaluationAppend",
	Key:  "prop_9657ca17df016f3b",
	Build: family.Theorem(Statement{
		Binders: "∀U:set(set(D)). " +
			"∀K:(D → field_ops(A)). " +
			"∀ν:(D → A → real). " +
			"∀p:(D → site_tensor(A, num → real) → real). " +
			"∀C:(D → cone_context(A)). " +
			"∀P:(D → num → cone_probe(A)). " +
			"∀g:(D → num → (num → num) → num). " +
			"∀b:num. " +
			"∀Q:(D → num → cone_probe(A)). " +
			"∀w:(D → num → (num → num) → num). " +
			"∀m:num.",
		Hypotheses: []string{
			"probe_limit_evaluation(U, K, ν, p, C, P, g, b)",
			"probe_limit_evaluation(U, K, ν, p, «middle», Q, w, m)",
		},
		Conclusion: "∃F:(D → num → cone_probe(A)). ∃v:(D → num → (num → num) → num). " +
			"    probe_limit_evaluation(U, K, ν, p, C, F, v, b + m) ∧ " +
			"    (∀i:D. " +
			"        probe_chain(K(i), C(i), F(i), v(i), b + m) = " +
			"        probe_chain(K(i), «middle»(i), Q(i), w(i), m))",
		Abbrev: Abbrev{
			{Name: "middle", Text: "λi:D. probe_chain(K(i), C(i), P(i), g(i), b)"},
		},
	},
		func(
			a *Argument,
			U *Expr[Set[Set[D]]],
			K *Arrow[D, FieldOps[A]],
			ν *Arrow2[D, A, Real],
			p *Arrow2[D, SiteTensor[A, Fun[Nat, Real]], Real],
			C *Arrow[D, ConeContext[A]],
			P *Arrow2[D, Nat, ConeProbe[A]],
			g *Expr[Fun3[D, Nat, Fun[Nat, Nat], Nat]],
			b *Expr[Nat],
			Q *Arrow2[D, Nat, ConeProbe[A]],
			w *Expr[Fun3[D, Nat, Fun[Nat, Nat], Nat]],
			m *Expr[Nat],
			evaluations Fact,
		) {
			F, probes := a.LetAs[Fun2[D, Nat, ConeProbe[A]]](
				"F", "λi:D. λj:num. COND(j < b, P(i, j), Q(i, j - b))")
			v, values := a.LetAs[Fun3[D, Nat, Fun[Nat, Nat], Nat]](
				"v", "λi:D. λj:num. COND(j < b, g(i, j), w(i, j - b))")

			prefix := a.Have(
				"The contexts agree up to and including the join",
				Statement{
					Binders:    "∀j:num.",
					Hypotheses: []string{"j ≤ b"},
					Conclusion: "∀i:D. probe_chain(K(i), C(i), F(i), v(i), j) = probe_chain(K(i), C(i), P(i), g(i), j)",
				},
				Derive(func(a *Argument) {
					a.Induct("j")
					a.Base(
						"Both chains start at C",
						Simp(Fwd(ProbeChainDef)),
						Basic())
					a.Step(
						"A step strictly before the join uses P and g",
						func(a *Argument, previous Fact) {
							a.Show(
								"Attach the same reading to equal contexts",
								Simp(Fwd(ProbeChainDef)),
								ByArith(probes, values, previous))
						})
				}))
			suffix := a.Have(
				"After k further steps the second chain has run for k steps",
				"∀k:num. ∀i:D. "+
					"    probe_chain(K(i), C(i), F(i), v(i), b + k) = "+
					"    probe_chain(K(i), probe_chain(K(i), C(i), P(i), g(i), b), Q(i), w(i), k)",
				Derive(func(a *Argument) {
					a.Induct("k")
					a.Base(
						"The second chain starts where the first ends",
						Simp(Fwd(ProbeChainDef)),
						ByArith(prefix.At(b)))
					a.Step(
						"The reading at b + k is the reading at k in the second chain",
						func(a *Argument, previous Fact) {
							next := a.Have(
								"The shift commutes with successor",
								"b + suc(k) = suc(b + k)",
								ByArith())
							a.Show(
								"The shifted attachments agree",
								Simp(Fwd(next), Fwd(ProbeChainDef)),
								ByArith(previous, probes, values))
						})
				}))

			parts := a.Conjuncts(
				a.Simplified(evaluations, Fwd(ProbeLimitEvaluationDef), Fwd(ProbeLimitChainDef)),
				"Each first reading is admissible",
				"Each first reading is supplied",
				"Each second reading is admissible",
				"Each second reading is supplied")
			first, firstSupply, second, secondSupply := parts[0], parts[1], parts[2], parts[3]
			steps := a.Have(
				"Each reading remains admissible and supplied in the combined chain",
				Statement{
					Binders:    "∀j:num.",
					Hypotheses: []string{"j < b + m"},
					Conclusion: "(∃Y:(D → group_ops(num)). ∃J:(D → prod(real, real)). " +
						"    probe_limit_on(U, K, ν, Y, J, λi:D. F(i, j)) ∧ " +
						"    probe_limit_argument(U, " +
						"        λi:D. probe_chain(K(i), C(i), F(i), v(i), j), " +
						"        Y, " +
						"        J, " +
						"        λi:D. v(i, j))) ∧ " +
						"probe_limit_supplied(U, " +
						"    K, " +
						"    ν, " +
						"    p, " +
						"    λi:D. probe_chain(K(i), C(i), F(i), v(i), j), " +
						"    λi:D. F(i, j), " +
						"    λi:D. v(i, j))",
				},
				Derive(func(a *Argument) {
					j := a.FixAs[Nat]("j")
					inRange := a.Assume()
					a.Cases(a.Term("j < b"))
					a.When(
						"Before the join use the first evaluation",
						func(a *Argument, early Fact) {
							same := a.Have(
								"The context, probe and argument are those at j",
								"∀i:D. "+
									"    probe_chain(K(i), C(i), F(i), v(i), j) = probe_chain(K(i), C(i), P(i), g(i), j) ∧ "+
									"    F(i, j) = P(i, j) ∧ "+
									"    v(i, j) = g(i, j)",
								ByArith(early, prefix.At(j), probes, values))
							a.Show(
								"Reuse both facts at j",
								Simp(Fwd(same)),
								By(early, first.At(j), firstSupply.At(j)))
						})
					a.Otherwise(
						"From the join onward use the second evaluation",
						func(a *Argument, late Fact) {
							k := a.TermAs[Nat]("j - b")
							same := a.Have(
								"The context, probe and argument are those at j − b",
								"∀i:D. "+
									"    probe_chain(K(i), C(i), F(i), v(i), j) = "+
									"    probe_chain(K(i), probe_chain(K(i), C(i), P(i), g(i), b), Q(i), w(i), j - b) ∧ "+
									"    F(i, j) = Q(i, j - b) ∧ "+
									"    v(i, j) = w(i, j - b)",
								ByArith(late, suffix.At(k), probes, values))
							a.Show(
								"The shifted index is below m",
								Simp(Fwd(same)),
								ByArith(late, inRange, second.At(k), secondSupply.At(k)))
						})
				}))
			a.Show(
				"The combined readings give the required evaluation and endpoint",
				Witness(F),
				Witness(v),
				SplitConj(
					Case(
						"The two conditions hold at every step",
						Simp(Fwd(ProbeLimitEvaluationDef), Fwd(ProbeLimitChainDef)),
						By(steps)),
					Case(
						"The endpoint follows by taking k equal to m",
						By(suffix.At(m)))))
		}),
})}
