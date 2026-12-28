package term_circuit

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/topology/ultrafilter"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/probe_limit"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_functional"
	"github.com/euc-ai/xugo/library/registry"
)

// TermBaseChange preserves the cost of a term list over parallel bases of
// equal arity when one depth supplies all its inputs. Run one evaluation
// over both bases and compare the resulting probe lists at their endpoints.
var TermBaseChange = termBaseChangeThm{family.Add(registry.ProofEntry{
	Name: "TermBaseChange",
	Key:  "prop_6e93c6e9e6a287ad",
	Build: family.Theorem(Statement{
		Binders: "∀U:set(set(D)). " +
			"∀K:(D → field_ops(A)). " +
			"∀ν:(D → A → real). " +
			"∀p:(D → site_tensor(A, num → real) → real). " +
			"∀C E:(D → cone_context(A)). " +
			"∀Z:(num → D → group_ops(num)). " +
			"∀J:(num → prod(real, real)). " +
			"∀l:(num → D → (num → num) → num). " +
			"∀N:set(num). " +
			"∀t:(num → gate_term(D)). " +
			"∀F:(D → num → cone_probe(A)). " +
			"∀k:num. " +
			"∀a:real.",
		Hypotheses: []string{
			"probe_limit_system(U, K, ν, p)",
			"«parallel»(C, E) ∈ U",
			"∀i:D. C(i).arity = E(i).arity",
			"term_list_on(U, K, ν, p, C, Z, J, l, N, t, F, k)",
			"∀m:num. m ∈ N ⇒ probe_limit_supplied(U, K, ν, p, C, «tap»(m), l(m))",
		},
		Conclusion: "term_list_on(U, K, ν, p, E, Z, J, «inputs», N, t, F, k) ∧ " +
			"ultra_equal(U, «after», «before»)",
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
			{Name: "identity", Text: "λi:D. λv:num. v"},
			{Name: "tap", Text: "λm:num. λi:D. probe_tap(K(i), Z(m, i), J(m), depth_site(a))"},
			{Name: "inputs", Text: "λm:num. probe_limit_carry(C, «identity», l(m))"},
			{Name: "before", Text: "term_list_cost(U, K, ν, p, C, Z, J, l, t, F, k)"},
			{Name: "after", Text: "term_list_cost(U, K, ν, p, E, Z, J, «inputs», t, F, k)"},
			{Name: "end", Text: "λP:(D → num → cone_probe(A)). " +
				"λg:(D → num → (num → num) → num). " +
				"λn:num. " +
				"λi:D. " +
				"    probe_chain(K(i), C(i), P(i), g(i), n)"},
			{Name: "target", Text: "λi:D. probe_chain(K(i), E(i), P(i), g(i), n)"},
			{Name: "via source", Text: "λm:num. probe_limit_carry(«end»(P, g, n), «identity», «inputs»(m))"},
			{Name: "via E", Text: "λm:num. probe_limit_carry(E, «identity», «inputs»(m))"},
			{Name: "values", Text: "λq:gate_term(D). probe_limit_carry(«end»(P, g, n), «identity», r(q))"},
			{Name: "readings", Text: "λi:D. λj:num. r(t(j), i)"},
			{Name: "source cost", Text: "λi:D. " +
				"    probe_list_cost(K(i), p(i), «end»(P, g, n)(i), F(i), «readings»(i), k)"},
			{Name: "target cost", Text: "λi:D. " +
				"    probe_list_cost(K(i), p(i), «target»(i), F(i), λj:num. «values»(t(j), i), k)"},
		},
	},
		func(
			arg *Argument,
			U *Expr[Set[Set[D]]],
			K *Arrow[D, FieldOps[A]],
			ν *Arrow2[D, A, Real],
			p *Arrow2[D, SiteTensor[A, Fun[Nat, Real]], Real],
			C, E *Arrow[D, ConeContext[A]],
			Z *Arrow2[Nat, D, GroupOps[Nat]],
			J *Arrow[Nat, Prod[Real, Real]],
			l *Expr[Fun3[Nat, D, Fun[Nat, Nat], Nat]],
			N *Expr[Set[Nat]],
			t *Arrow[Nat, GateTerm[D]],
			F *Arrow2[D, Nat, ConeProbe[A]],
			k *Expr[Nat],
			a *Expr[Real],
			system, parallel, sameArity, list, taps Fact,
		) {
			data := arg.Conjuncts(
				arg.Unfolded(system, probe_limit.ProbeLimitSystemDef),
				"The indices carry an ultrafilter",
				"Some scale tends to infinity",
				"The tensor functionals hold on a large set")
			laws := arg.Unfolded(data[0], ultrafilter.UltraOnDef)
			identity := arg.TermAs[Fun2[D, Nat, Nat]]("«identity»")
			inside := arg.Have(
				"The identity extends the base at every index of parallelism",
				"«parallel»(C, E) ⊆ {i:D | cone_extension(K(i), ν(i), C(i), E(i), λv:num. v)}",
				BySets())
			base := arg.Have(
				"The extension holds in the limit",
				"probe_limit_extension(U, K, ν, C, E, «identity»)",
				Simp(Fwd(probe_limit.ProbeLimitExtensionDef)),
				By(laws, parallel, inside))
			contextC := arg.Have(
				"The source is a limit context",
				"probe_limit_context(U, K, ν, C)",
				By(data[0], base, probe_limit.ProbeLimitExtensionSource.At(U, K, ν, C, E, identity)))
			contextE := arg.Have(
				"The target is a limit context",
				"probe_limit_context(U, K, ν, E)",
				By(data[0], base, probe_limit.ProbeLimitExtensionTarget.At(U, K, ν, C, E, identity)))

			requirements := arg.Unfolded(list, TermListOnDef)
			tempered := arg.Have(
				"Every input stays tempered after the change of base",
				"∀m:num. m ∈ N ⇒ probe_limit_tempered(U, K, ν, p, E, Z(m), J(m), «inputs»(m))",
				Derive(func(b *Argument) {
					b.FixAs[Nat]("m")
					inN := b.Assume()
					group := b.TermAs[Fun[D, GroupOps[Nat]]]("Z(m)")
					sector := b.TermAs[Prod[Real, Real]]("J(m)")
					input := b.TermAs[Fun2[D, Fun[Nat, Nat], Nat]]("l(m)")
					b.Show(
						"Pull the input back along the identity extension",
						By(
							system,
							base,
							inN,
							requirements,
							ProbeLimitTemperedCarry.At(U, K, ν, p, C, E, identity, group, sector, input)))
				}))
			carried := arg.Have(
				"The same terms and bounded probes form a list over E",
				"term_list_on(U, K, ν, p, E, Z, J, «inputs», N, t, F, k)",
				Simp(Fwd(TermListOnDef)),
				By(tempered, requirements))

			P, g, n, r, batch := arg.Obtain4As[
				Fun2[D, Nat, ConeProbe[A]],
				Fun3[D, Nat, Fun[Nat, Nat], Nat],
				Nat,
				Fun3[GateTerm[D], D, Fun[Nat, Nat], Nat],
			](
				"Realize all terms together over C",
				"∃P:(D → num → cone_probe(A)). "+
					"∃g:(D → num → (num → num) → num). "+
					"∃n:num. "+
					"∃r:(gate_term(D) → D → (num → num) → num). "+
					"    probe_limit_evaluation(U, K, ν, p, C, P, g, n) ∧ "+
					"    (∀j:num. j < k ⇒ term_realized(U, K, ν, p, «end»(P, g, n), Z, J, «inputs», r, t(j)))",
				By(system, contextC, requirements, TermStandardEvaluation.At(U, K, ν, p, C, Z, J, l, N, t, k)))
			original := arg.Conjuncts(
				batch,
				"The probes give an evaluation over C",
				"The resulting values realize every listed term")
			transfer := arg.Have(
				"Run that evaluation over E and retain parallel endpoints",
				"probe_limit_evaluation(U, K, ν, p, E, P, g, n) ∧ «parallel»(«end»(P, g, n), «target») ∈ U",
				By(system, parallel, sameArity, original[0], ProbeEvaluationParallel.At(U, K, ν, p, C, E, P, g, n)))
			paired := arg.Conjuncts(
				transfer,
				"The same probes give an evaluation over E",
				"The endpoints are parallel on a large set")
			source := arg.TermAs[Fun[D, ConeContext[A]]]("«end»(P, g, n)")
			target := arg.TermAs[Fun[D, ConeContext[A]]]("«target»")
			included := arg.Have(
				"The endpoint comparison includes the identity extension",
				"«parallel»(«end»(P, g, n), «target») ⊆ "+
					"{i:D | cone_extension(K(i), ν(i), «end»(P, g, n)(i), «target»(i), λv:num. v)}",
				BySets())
			across := arg.Have(
				"The identity extends the first endpoint to the second",
				"probe_limit_extension(U, K, ν, «end»(P, g, n), «target», «identity»)",
				Simp(Fwd(probe_limit.ProbeLimitExtensionDef)),
				By(laws, paired[1], included))

			prefix := arg.Have(
				"The source evaluation retains every coordinate of C",
				"∀i:D. C(i).arity ≤ «end»(P, g, n)(i).arity",
				By(ProbeChainPrefix))
			arity := arg.Have(
				"E also retains every original coordinate",
				"∀i:D. C(i).arity ≤ E(i).arity",
				By(Normalized, sameArity, nat_order.LessEqRefl))
			viaSource := arg.Have(
				"Carrying through the source endpoint restricts to the original prefix",
				"«via source» = «inputs»",
				Funext(),
				Derive(func(b *Argument) {
					b.FixAs[Nat]("m")
					b.Show(
						"Restrict this input to C",
						By(
							prefix,
							ProbeLimitCarryPrefix.At(C, source, identity, b.TermAs[Fun2[D, Fun[Nat, Nat], Nat]]("l(m)"))))
				}))
			viaE := arg.Have(
				"Carrying through E gives the same restriction",
				"«via E» = «inputs»",
				Funext(),
				Derive(func(b *Argument) {
					b.FixAs[Nat]("m")
					b.Show(
						"The two bases have the same arity",
						By(arity, ProbeLimitCarryPrefix.At(C, E, identity, b.TermAs[Fun2[D, Fun[Nat, Nat], Nat]]("l(m)"))))
				}))
			inputs := arg.TermAs[Fun3[Nat, D, Fun[Nat, Nat], Nat]]("«inputs»")
			moved := arg.Have(
				"Carry the realizing values along the extension between endpoints",
				"∀j:num. j < k ⇒ term_realized(U, K, ν, p, «target», Z, J, «via source», «values», t(j))",
				Derive(func(b *Argument) {
					j := b.FixAs[Nat]("j")
					inList := b.Assume()
					term := b.TermAs[GateTerm[D]]("t(j)")
					b.Show(
						"Realization persists under the pullback",
						By(
							system,
							across,
							inList,
							original[1].At(j),
							TermRealizationCarry.At(U, K, ν, p, source, target, identity, Z, J, inputs, r, term)))
				}))
			realized := arg.Have(
				"These values realize the terms on the inputs of the evaluation over E",
				"∀j:num. j < k ⇒ term_realized(U, K, ν, p, «target», Z, J, «via E», «values», t(j))",
				By(viaE, viaSource, moved))
			before := arg.Have(
				"The first ordinary list computes the cost over C",
				"ultra_equal(U, «source cost», «before»)",
				By(system, contextC, list, batch, TermAttachmentRule.At(U, K, ν, p, C, Z, J, l, N, t, F, k)))
			attachment := arg.Conjuncts(
				GroupPremises(
					system, contextE, carried, TermAttachmentRule.At(U, K, ν, p, E, Z, J, inputs, N, t, F, k)),
				"The cost over E is nonnegative",
				"Supplied terms have zero cost",
				"Each evaluation computes the cost and supplies the attached terms")
			values := arg.TermAs[Fun3[GateTerm[D], D, Fun[Nat, Nat], Nat]]("«values»")
			after := arg.Have(
				"The carried readings compute the cost over E",
				"ultra_equal(U, «target cost», «after»)",
				By(paired[0], realized, attachment[2].At(P, g, n, values)))

			subset := arg.Have(
				"Tensor functionals carry ultrametric valuations",
				"{i:D | tensor_functional(K(i), ν(i), p(i))} ⊆ {i:D | ultrametric_log_abs(K(i), ν(i))}",
				BySets(tensor_functional.TensorFunctionalValuation))
			valuations := arg.Have(
				"The valuations hold on a large set",
				"{i:D | ultrametric_log_abs(K(i), ν(i))} ∈ U",
				By(laws, data[2], subset))
			along := arg.Have(
				"The original evaluation extends C to the source endpoint",
				"probe_limit_extension(U, K, ν, C, «end»(P, g, n), «identity»)",
				By(
					data[0],
					valuations,
					contextC,
					original[0],
					ProbeLimitEvaluationDef.At(U, K, ν, p, C, P, g, n),
					ProbeLimitChainExtension.At(U, K, ν, C, P, g, n)))
			endpoint := arg.Have(
				"This endpoint is a limit context",
				"probe_limit_context(U, K, ν, «end»(P, g, n))",
				By(data[0], along, probe_limit.ProbeLimitExtensionTarget.At(U, K, ν, C, source, identity)))
			supplied := arg.Have(
				"The input taps at depth a still supply the carried inputs",
				"∀m:num. m ∈ N ⇒ probe_limit_supplied(U, K, ν, p, «end»(P, g, n), «tap»(m), «inputs»(m))",
				Derive(func(b *Argument) {
					m := b.FixAs[Nat]("m")
					inN := b.Assume()
					tap := b.TermAs[Fun[D, ConeProbe[A]]]("«tap»(m)")
					input := b.TermAs[Fun2[D, Fun[Nat, Nat], Nat]]("l(m)")
					b.Show(
						"Extend the supplying tap along the evaluation",
						By(
							system,
							inN,
							taps.At(m),
							along,
							probe_limit.ProbeLimitSupplyExtension.At(U, K, ν, p, C, source, identity, tap, input)))
				}))
			valid := arg.Have(
				"Each bounded probe and its realized argument have the same group and sector",
				Statement{
					Binders:    "∀j:num.",
					Hypotheses: []string{"j < k"},
					Conclusion: "probe_limit_on(U, " +
						"    K, " +
						"    ν, " +
						"    term_group(Z, t(j)), " +
						"    λi:D. term_sector(J, t(j)), " +
						"    λi:D. F(i, j)) ∧ " +
						"probe_limit_argument(U, «end»(P, g, n), term_group(Z, t(j)), λi:D. term_sector(J, t(j)), r(t(j)))",
				},
				Derive(func(b *Argument) {
					j := b.FixAs[Nat]("j")
					inList := b.Assume()
					term := b.TermAs[GateTerm[D]]("t(j)")
					temperedValue := b.Have(
						"The common depth makes the realized term tempered",
						"probe_limit_tempered(U, "+
							"    K, "+
							"    ν, "+
							"    p, "+
							"    «end»(P, g, n), "+
							"    term_group(Z, t(j)), "+
							"    term_sector(J, t(j)), "+
							"    r(t(j)))",
						By(
							system,
							endpoint,
							requirements,
							inList,
							original[1].At(j),
							supplied,
							TermRealizationTapped.At(U, K, ν, p, source, Z, J, inputs, N, term, r, a)))
					group := b.TermAs[Fun[D, GroupOps[Nat]]]("term_group(Z, t(j))")
					sector := b.TermAs[Prod[Real, Real]]("term_sector(J, t(j))")
					probe := b.TermAs[Fun[D, ConeProbe[A]]]("λi:D. F(i, j)")
					value := b.TermAs[Fun2[D, Fun[Nat, Nat], Nat]]("r(t(j))")
					b.Show(
						"Read probe validity from boundedness and argument validity from temperedness",
						By(
							inList,
							requirements,
							temperedValue,
							ProbeLimitBoundedDef.At(U, K, ν, p, group, sector, probe),
							ProbeLimitTemperedDef.At(U, K, ν, p, source, group, sector, value)))
				}))

			groups := arg.TermAs[Fun2[D, Nat, GroupOps[Nat]]]("λi:D. λj:num. term_group(Z, t(j), i)")
			sectors := arg.TermAs[Fun2[D, Nat, Prod[Real, Real]]]("λi:D. λj:num. term_sector(J, t(j))")
			readings := arg.TermAs[Fun3[D, Nat, Fun[Nat, Nat], Nat]]("«readings»")
			compared := arg.Have(
				"The parallel endpoints give the same ordinary list cost",
				"ultra_equal(U, «source cost», «target cost»)",
				By(
					system,
					paired[1],
					valid,
					probe_limit.ProbeLimitListBaseChange.At(
						U, K, ν, p, source, target, groups, sectors, F, readings, k)))
			sourceCost := arg.TermAs[Fun[D, Real]]("«source cost»")
			targetCost := arg.TermAs[Fun[D, Real]]("«target cost»")
			newCost := arg.TermAs[Fun[D, Real]]("«after»")
			common := arg.Have(
				"The source readings therefore also compute the cost over E",
				"ultra_equal(U, «source cost», «after»)",
				By(
					data[0],
					compared,
					after,
					probe_limit.UltraEqualTransitive.At(U, sourceCost, targetCost, newCost)))
			arg.Show(
				"Both term lists have the cost of the same source readings",
				By(
					carried,
					data[0],
					before,
					common,
					probe_limit.UltraEqualSym.At(U, sourceCost, newCost),
					probe_limit.UltraEqualTransitive.At(U, newCost, sourceCost, arg.TermAs[Fun[D, Real]]("«before»"))))
		}),
})}
