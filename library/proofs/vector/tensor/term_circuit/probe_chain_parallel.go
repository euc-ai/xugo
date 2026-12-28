package term_circuit

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/topology/ultrafilter"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/probe_lattice"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/probe_limit"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_functional"
	"github.com/euc-ai/xugo/library/registry"
)

// ProbeChainParallel — the same probes and arguments run on parallel contexts.
// Each attachment preserves the identity extension and the two finite
// truncation restrictions on a common large set.
var ProbeChainParallel = probeChainParallelThm{family.Add(registry.ProofEntry{
	Name: "ProbeChainParallel",
	Key:  "prop_67eff4f0f27e6f37",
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
			"probe_limit_chain(U, K, ν, C, P, g, n)",
		},
		Conclusion: "probe_limit_chain(U, K, ν, E, P, g, n) ∧ «parallel»(«source»(n), «target»(n)) ∈ U",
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
			{Name: "attached", Text: "λL:(D → cone_context(A)). λi:D. probe_attach(K(i), L(i), F(i), f(i))"},
			{Name: "joint", Text: "({i:D | tensor_functional(K(i), ν(i), p(i))} ∩ «parallel»(C, E)) ∩ " +
				"({i:D | probe_on(K(i), ν(i), Y(i), J(i), F(i))} ∩ " +
				"    {i:D | probe_argument(C(i), Y(i), J(i), f(i))})"},
		},
	},
		func(ctx *Script, headline string) *GoalStackNode {
			attach := ctx.Lemma(Statement{
				Binders: "∀U:set(set(D)). " +
					"∀K:(D → field_ops(A)). " +
					"∀ν:(D → A → real). " +
					"∀p:(D → site_tensor(A, num → real) → real). " +
					"∀C E:(D → cone_context(A)). " +
					"∀Y:(D → group_ops(num)). " +
					"∀J:(D → prod(real, real)). " +
					"∀F:(D → cone_probe(A)). " +
					"∀f:(D → (num → num) → num).",
				Hypotheses: []string{
					"probe_limit_system(U, K, ν, p)",
					"«parallel»(C, E) ∈ U",
					"probe_limit_on(U, K, ν, Y, J, F)",
					"probe_limit_argument(U, C, Y, J, f)",
				},
				Conclusion: "probe_limit_argument(U, E, Y, J, f) ∧ «parallel»(«attached»(C), «attached»(E)) ∈ U",
			},
				func(
					a *Argument,
					U *Expr[Set[Set[D]]],
					K *Arrow[D, FieldOps[A]],
					ν *Arrow2[D, A, Real],
					p *Arrow2[D, SiteTensor[A, Fun[Nat, Real]], Real],
					C, E *Arrow[D, ConeContext[A]],
					Y *Arrow[D, GroupOps[Nat]],
					J *Arrow[D, Prod[Real, Real]],
					F *Arrow[D, ConeProbe[A]],
					f *Arrow2[D, Fun[Nat, Nat], Nat],
					system, parallel, onProbe, argument Fact,
				) {
					data := a.Conjuncts(
						a.Unfolded(system, probe_limit.ProbeLimitSystemDef),
						"U is an ultrafilter",
						"The index bounds diverge along U",
						"The functionals hold on a large set")
					laws := a.Unfolded(data[0], ultrafilter.UltraOnDef)
					joint := a.Have(
						"Intersect the indices for the functional, the contexts and the reading",
						"«joint» ∈ U",
						By(
							laws,
							data[2],
							parallel,
							onProbe,
							argument,
							probe_limit.ProbeLimitOnDef.At(U, K, ν, Y, J, F),
							probe_limit.ProbeLimitArgumentDef.At(U, C, Y, J, f)))
					transport := a.Have(
						"At each such index the argument transfers and the attachments are parallel",
						Statement{
							Binders:    "∀i:D.",
							Hypotheses: []string{"i ∈ «joint»"},
							Conclusion: "probe_argument(E(i), Y(i), J(i), f(i)) ∧ i ∈ «parallel»(«attached»(C), «attached»(E))",
						},
						Derive(func(b *Argument) {
							i := b.FixAs[D]("i")
							valid := b.Have(
								"The functional supplies the valuation for this reading",
								"ultrametric_log_abs(K(i), ν(i)) ∧ "+
									"i ∈ «parallel»(C, E) ∧ "+
									"probe_on(K(i), ν(i), Y(i), J(i), F(i)) ∧ "+
									"probe_argument(C(i), Y(i), J(i), f(i))",
								BySets(b.Assume(), tensor_functional.TensorFunctionalValuation))
							b.Show(
								"Attach the same probe on both sides",
								By(
									valid,
									probe_lattice.ProbeAttachParallel.At(
										K.Apply(i),
										b.TermAs[Fun[A, Real]]("ν(i)"),
										C.Apply(i),
										E.Apply(i),
										Y.Apply(i),
										J.Apply(i),
										F.Apply(i),
										b.TermAs[Fun[Fun[Nat, Nat], Nat]]("f(i)"))))
						}))
					contains := a.Have(
						"Both sets contain the common intersection",
						"«joint» ⊆ {i:D | probe_argument(E(i), Y(i), J(i), f(i))} ∧ "+
							"«joint» ⊆ «parallel»(«attached»(C), «attached»(E))",
						BySets(transport))
					a.Show(
						"Upward closure gives both conclusions in the limit",
						By(laws, joint, contains, probe_limit.ProbeLimitArgumentDef.At(U, E, Y, J, f)))
				})
			appendReading := ctx.Lemma(Statement{
				Binders: "∀U:set(set(D)). " +
					"∀K:(D → field_ops(A)). " +
					"∀ν:(D → A → real). " +
					"∀C:(D → cone_context(A)). " +
					"∀P:(D → num → cone_probe(A)). " +
					"∀g:(D → num → (num → num) → num). " +
					"∀n:num.",
				Hypotheses: []string{
					"probe_limit_chain(U, K, ν, C, P, g, n)",
					"∃Y:(D → group_ops(num)). ∃J:(D → prod(real, real)). " +
						"    probe_limit_on(U, K, ν, Y, J, λi:D. P(i, n)) ∧ " +
						"    probe_limit_argument(U, «source»(n), Y, J, λi:D. g(i, n))",
				},
				Conclusion: "probe_limit_chain(U, K, ν, C, P, g, suc(n))",
			},
				func(
					a *Argument,
					U *Expr[Set[Set[D]]],
					K *Arrow[D, FieldOps[A]],
					ν *Arrow2[D, A, Real],
					C *Arrow[D, ConeContext[A]],
					P *Arrow2[D, Nat, ConeProbe[A]],
					g *Expr[Fun3[D, Nat, Fun[Nat, Nat], Nat]],
					n *Expr[Nat],
					prefix, last Fact,
				) {
					readings := a.Unfolded(prefix, ProbeLimitChainDef)
					a.Do(Simp(Fwd(ProbeLimitChainDef)))
					j := a.FixAs[Nat]("j")
					inRange := a.Assume()
					a.Cases(a.Term("j = n"))
					a.When(
						"At the last index use the new witnesses",
						func(b *Argument, equal Fact) {
							b.Show(
								"The reading is the final one",
								equal.Rw(),
								By(last))
						})
					a.Otherwise(
						"Every earlier index belongs to the prefix",
						func(b *Argument, earlier Fact) {
							b.Show(
								"Retain the witnesses from the prefix",
								ByArith(earlier, inRange, readings.At(j)))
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
				) {
					a.Induct(n)
					a.Base(
						"The empty chain leaves both contexts unchanged",
						func(b *Argument) {
							data := b.Conjuncts(
								b.Assume(),
								"The probe system",
								"The initial contexts are parallel",
								"The empty source chain")
							b.Show(
								"Start with the original comparison",
								SplitConj(
									Case(
										"No index is below zero",
										Simp(Fwd(ProbeLimitChainDef)),
										ByArith()),
									Case(
										"The initial comparison still holds",
										Simp(Fwd(ProbeChainDef)),
										By(data[1]))))
						})
					a.Step(
						"Run the final probe on the two parallel prefixes",
						func(b *Argument, ih Fact) {
							data := b.Conjuncts(
								b.Assume(),
								"The probe system",
								"The initial contexts are parallel",
								"The longer source chain")
							system, parallel, longer := data[0], data[1], data[2]
							parts := b.Conjuncts(
								GroupPremises(longer, ProbeLimitChainLast.At(U, K, ν, C, P, g, n)),
								"The source prefix is a chain",
								"The last reading is admissible")
							sourcePrefix, lastReading := parts[0], parts[1]
							Y, J, reading := b.Unpack2As[Fun[D, GroupOps[Nat]], Fun[D, Prod[Real, Real]]](lastReading)
							prefix := b.Have(
								"The target prefix runs and ends parallel to the source prefix",
								"probe_limit_chain(U, K, ν, E, P, g, n) ∧ «parallel»(«source»(n), «target»(n)) ∈ U",
								By(system, parallel, sourcePrefix, ih))
							step := b.Have(
								"The last argument transfers and the longer chains end in parallel contexts",
								"probe_limit_argument(U, «target»(n), Y, J, λi:D. g(i, n)) ∧ "+
									"«parallel»(«source»(suc(n)), «target»(suc(n))) ∈ U",
								Simp(Fwd(ProbeChainDef)),
								By(
									system,
									prefix,
									reading,
									At(
										attach,
										U,
										K,
										ν,
										p,
										b.TermAs[Fun[D, ConeContext[A]]]("«source»(n)"),
										b.TermAs[Fun[D, ConeContext[A]]]("«target»(n)"),
										Y,
										J,
										b.TermAs[Fun[D, ConeProbe[A]]]("λi:D. P(i, n)"),
										b.TermAs[Fun2[D, Fun[Nat, Nat], Nat]]("λi:D. g(i, n)"))))
							last := b.Have(
								"Keep the same group and sector for the last reading",
								"∃Y:(D → group_ops(num)). ∃J:(D → prod(real, real)). "+
									"    probe_limit_on(U, K, ν, Y, J, λi:D. P(i, n)) ∧ "+
									"    probe_limit_argument(U, «target»(n), Y, J, λi:D. g(i, n))",
								Witness(Y),
								Witness(J),
								By(reading, step))
							b.Show(
								"Append that reading to the target prefix",
								By(prefix, last, step, At(appendReading, U, K, ν, E, P, g, n)))
						})
				})
		}),
})}
