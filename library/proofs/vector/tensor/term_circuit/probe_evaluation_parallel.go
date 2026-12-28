package term_circuit

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/topology/ultrafilter"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_probe"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/probe_limit"
	"github.com/euc-ai/xugo/library/registry"
)

// ProbeEvaluationParallel — parallel contexts of equal arity support the
// same evaluation. Each prefix gives an identity extension on a large set,
// and the common probes preserve equality of arities at every index.
var ProbeEvaluationParallel = probeEvaluationParallelThm{family.Add(registry.ProofEntry{
	Name: "ProbeEvaluationParallel",
	Key:  "prop_4a6645350022f422",
	Build: family.Sections(Statement{
		Binders: "∀U:set(set(D)). " +
			"∀K:(D → field_ops(A)). " +
			"∀ν:(D → A → real). " +
			"∀p:(D → site_tensor(A, num → real) → real). " +
			"∀C E:(D → cone_context(A)). " +
			"∀P:(D → num → cone_probe(A)). " +
			"∀g:(D → num → (num → num) → num). " +
			"∀n:num.",
		Hypotheses: []string{
			"probe_limit_system(U, K, ν, p)",
			"«parallel»(C, E) ∈ U",
			"∀i:D. C(i).arity = E(i).arity",
			"probe_limit_evaluation(U, K, ν, p, C, P, g, n)",
		},
		Conclusion: "probe_limit_evaluation(U, K, ν, p, E, P, g, n) ∧ " +
			"«parallel»(«source»(n), «target»(n)) ∈ U",
		Abbrev: Abbrev{
			{Name: "parallel", Text: "λL R:(D → cone_context(A)). " +
				"    {i:D | " +
				"        R(i).arity = L(i).arity ∧ " +
				"        R(i).legs = L(i).legs ∧ " +
				"        R(i).site = L(i).site ∧ " +
				"        cone_extension(K(i), ν(i), L(i), R(i), λj:num. j) ∧ " +
				"        (∃S:set(num → real). " +
				"            finite(S) ∧ " +
				"            S ⊆ vec_plane ∧ " +
				"            truncation_restriction(K(i), " +
				"                ν(i), " +
				"                S, " +
				"                cone_assignments(L(i)), " +
				"                λx:(num → num). R(i).body(x), " +
				"                R(i).site, " +
				"                λx:(num → num). L(i).body(x), " +
				"                L(i).site)) ∧ " +
				"        (∃T:set(num → real). " +
				"            finite(T) ∧ " +
				"            T ⊆ vec_plane ∧ " +
				"            truncation_restriction(K(i), " +
				"                ν(i), " +
				"                T, " +
				"                cone_assignments(R(i)), " +
				"                λx:(num → num). L(i).body(x), " +
				"                L(i).site, " +
				"                λx:(num → num). R(i).body(x), " +
				"                R(i).site))}"},
			{Name: "source", Text: "λr:num. λi:D. probe_chain(K(i), C(i), P(i), g(i), r)"},
			{Name: "target", Text: "λr:num. λi:D. probe_chain(K(i), E(i), P(i), g(i), r)"},
		},
	},
		func(ctx *Script, headline string) *GoalStackNode {
			chainArity := ctx.Lemma(Statement{
				Binders: "∀K:field_ops(A). " +
					"∀C E:cone_context(A). " +
					"∀P:(num → cone_probe(A)). " +
					"∀g:(num → (num → num) → num). " +
					"∀n:num.",
				Hypotheses: []string{
					"C.arity = E.arity",
				},
				Conclusion: "probe_chain(K, C, P, g, n).arity = probe_chain(K, E, P, g, n).arity",
			},
				func(
					a *Argument,
					K *Expr[FieldOps[A]],
					C, E *Expr[ConeContext[A]],
					P *Arrow[Nat, ConeProbe[A]],
					g *Arrow2[Nat, Fun[Nat, Nat], Nat],
					n *Expr[Nat],
					sameArity Fact,
				) {
					a.Induct(n)
					a.Base(
						"The empty chains retain the given arities",
						func(b *Argument) {
							b.Show(
								"Both chains start at their bases",
								Simp(Fwd(ProbeChainDef)),
								By(sameArity))
						})
					a.Step(
						"Each probe adds the same number of variables",
						func(b *Argument, ih Fact) {
							b.Show(
								"The two sums agree",
								Simp(Fwd(ProbeChainDef), Fwd(cone_probe.ProbeAttachData)),
								By(Normalized, ih))
						})
				})
			return ctx.Theorem(headline,
				func(
					a *Argument,
					U *Expr[Set[Set[D]]],
					K *Arrow[D, FieldOps[A]],
					ν *Arrow2[D, A, Real],
					p *Arrow2[D, SiteTensor[A, Fun[Nat, Real]], Real],
					C, E *Arrow[D, ConeContext[A]],
					P *Arrow2[D, Nat, ConeProbe[A]],
					g *Expr[Fun3[D, Nat, Fun[Nat, Nat], Nat]],
					n *Expr[Nat],
					system, parallel, sameArity, evaluation Fact,
				) {
					source := a.Conjuncts(
						a.Unfolded(evaluation, ProbeLimitEvaluationDef),
						"The source readings form a chain",
						"Each source prefix supplies its next reading")
					supplies := a.Have(
						"Every target prefix supplies the same reading",
						"∀j:num. j < n ⇒ probe_limit_supplied(U, K, ν, p, «target»(j), λi:D. P(i, j), λi:D. g(i, j))",
						Derive(func(b *Argument) {
							j := b.FixAs[Nat]("j")
							beforeEnd := b.Assume()
							prefix := b.Have(
								"The first j source readings form a chain",
								"probe_limit_chain(U, K, ν, C, P, g, j)",
								Derive(func(c *Argument) {
									readings := c.Unfolded(source[0], ProbeLimitChainDef)
									c.Do(Simp(Fwd(ProbeLimitChainDef)))
									k := c.FixAs[Nat]("k")
									c.Show(
										"Every earlier reading belongs to the full chain",
										ByArith(c.Assume(), beforeEnd, readings.At(k)))
								}))
							compared := b.Have(
								"The two prefixes end in parallel contexts on a large set",
								"«parallel»(«source»(j), «target»(j)) ∈ U",
								By(system, parallel, prefix, ProbeChainParallel.At(U, K, ν, p, C, E, P, g, j)))
							inside := b.Have(
								"At each such index the identity extends the source prefix",
								"«parallel»(«source»(j), «target»(j)) ⊆ "+
									"{i:D | cone_extension(K(i), ν(i), «source»(j, i), «target»(j, i), λv:num. v)}",
								BySets())
							extension := b.Have(
								"Upward closure gives the identity extension in the limit",
								"probe_limit_extension(U, K, ν, «source»(j), «target»(j), λi:D. λv:num. v)",
								Simp(Fwd(probe_limit.ProbeLimitExtensionDef)),
								By(
									system,
									compared,
									inside,
									probe_limit.ProbeLimitSystemDef.At(U, K, ν, p),
									ultrafilter.UltraOnDef.At(U)))
							b.Show(
								"The prefixes have equal arities at every index, so supply transfers unchanged",
								By(
									system,
									sameArity,
									extension,
									beforeEnd,
									source[1].At(j),
									chainArity,
									probe_limit.ProbeLimitSameAritySupply.At(U, K, ν, p,
										b.TermAs[Fun[D, ConeContext[A]]]("«source»(j)"),
										b.TermAs[Fun[D, ConeContext[A]]]("«target»(j)"),
										b.TermAs[Fun[D, ConeProbe[A]]]("λi:D. P(i, j)"),
										b.TermAs[Fun2[D, Fun[Nat, Nat], Nat]]("λi:D. g(i, j)"))))
						}))
					a.Show(
						"The full chain gives the target evaluation and parallel endpoints",
						By(
							system,
							parallel,
							source[0],
							supplies,
							ProbeChainParallel.At(U, K, ν, p, C, E, P, g, n),
							ProbeLimitEvaluationDef.At(U, K, ν, p, E, P, g, n)))
				})
		}),
})}
