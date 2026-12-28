package term_circuit

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/topology/ultrafilter"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/probe_limit"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_functional"
	"github.com/euc-ai/xugo/library/registry"
)

// LiteralShadowTapped — the image of a shadow in a finite quotient
// inherits every common tap of the reduced inputs up to the precision of
// the shadow. Evaluate the term, transfer the tap by congruence and cut
// away the evaluation.
var LiteralShadowTapped = literalShadowTappedThm{family.Add(registry.ProofEntry{
	Name: "LiteralShadowTapped",
	Key:  "prop_ee5e9b567f25188",
	Build: family.Theorem(Statement{
		Binders: "∀U:set(set(D)). " +
			"∀K:(D → field_ops(A)). " +
			"∀ν:(D → A → real). " +
			"∀p:(D → site_tensor(A, num → real) → real). " +
			"∀C:(D → cone_context(A)). " +
			"∀γ:(num → num → num → int). " +
			"∀d:num. " +
			"∀S:(num → prod(real, real)). " +
			"∀v:(num → D → (num → num) → num → int). " +
			"∀t:literal_term(D). " +
			"∀w:(D → (num → num) → num → int). " +
			"∀h:real. " +
			"∀X:(D → group_ops(num)). " +
			"∀φ:(D → (num → int) → num). " +
			"∀μ:(D → num → num → num). " +
			"∀N:set(num). " +
			"∀a:real.",
		Hypotheses: []string{
			"probe_limit_system(U, K, ν, p)",
			"probe_limit_context(U, K, ν, C)",
			"literal_shadow(U, K, ν, p, C, γ, d, S, v, t, w, h)",
			"{i:D | literal_quotient(γ, d, X(i), φ(i), μ(i))} ∈ U",
			"term_formed(U, «Z», S, N, «T»)",
			"term_group(«Z», «T») = X",
			"term_sector(S, «T») = literal_sector(S, t)",
			"∀m:num. " +
				"    m ∈ N ⇒ " +
				"    probe_limit_tempered(U, K, ν, p, C, X, S(m), «l»(m)) ∧ " +
				"    probe_limit_supplied(U, K, ν, p, C, «tap»(S(m)), «l»(m))",
			"probe_limit_argument(U, C, X, «sectors», literal_image(φ, w))",
			"a ≤ h",
		},
		Conclusion: "probe_limit_supplied(U, K, ν, p, C, «tap»(literal_sector(S, t)), literal_image(φ, w))",
		Abbrev: Abbrev{
			{Name: "Z", Text: "λm:num. X"},
			{Name: "T", Text: "literal_reduce(S, X, φ, μ, t)"},
			{Name: "l", Text: "λm:num. literal_image(φ, v(m))"},
			{Name: "tap", Text: "λJ:prod(real, real). λi:D. probe_tap(K(i), X(i), J, depth_site(a))"},
			{Name: "sectors", Text: "λi:D. literal_sector(S, t)"},
			{Name: "u", Text: "λi:D. λj:num. j"},
			{Name: "leaves", Text: "λm:num. probe_limit_carry(C, «u», «l»(m))"},
			{Name: "carried", Text: "probe_limit_carry(C, «u», literal_image(φ, w))"},
			{Name: "E", Text: "λi:D. probe_chain(K(i), C(i), P(i), g(i), n)"},
		},
	}, func(
		arg *Argument,
		U *Expr[Set[Set[D]]],
		K *Arrow[D, FieldOps[A]],
		ν *Arrow2[D, A, Real],
		p *Arrow2[D, SiteTensor[A, Fun[Nat, Real]], Real],
		C *Arrow[D, ConeContext[A]],
		γ *Expr[Fun3[Nat, Nat, Nat, Int]],
		d *Expr[Nat],
		S *Arrow[Nat, Prod[Real, Real]],
		v *Arrow[Nat, Fun3[D, Fun[Nat, Nat], Nat, Int]],
		t *Expr[LiteralTerm[D]],
		w *Expr[Fun3[D, Fun[Nat, Nat], Nat, Int]],
		h *Expr[Real],
		X *Arrow[D, GroupOps[Nat]],
		φ *Arrow2[D, Fun[Nat, Int], Nat],
		μ *Expr[Fun3[D, Nat, Nat, Nat]],
		N *Expr[Set[Nat]],
		a *Expr[Real],
		system, context, shadow, quotient, formed, group, sector, inputs, argument, lower Fact,
	) {
		Z := arg.TermAs[Fun2[Nat, D, GroupOps[Nat]]]("«Z»")
		T := arg.TermAs[GateTerm[D]]("«T»")
		l := arg.TermAs[Fun3[Nat, D, Fun[Nat, Nat], Nat]]("«l»")
		singleton := arg.TermAs[Fun[Nat, GateTerm[D]]]("λj:num. «T»")
		P, g, n, r, evaluated := arg.Obtain4As[
			Fun2[D, Nat, ConeProbe[A]],
			Fun3[D, Nat, Fun[Nat, Nat], Nat],
			Nat,
			Fun3[GateTerm[D], D, Fun[Nat, Nat], Nat],
		](
			"Evaluate the singleton list containing the reduced term",
			"∃P:(D → num → cone_probe(A)). "+
				"∃g:(D → num → (num → num) → num). "+
				"∃n:num. "+
				"∃r:(gate_term(D) → D → (num → num) → num). "+
				"    probe_limit_evaluation(U, K, ν, p, C, P, g, n) ∧ "+
				"    (∀j:num. "+
				"        j < 1 ⇒ "+
				"        term_realized(U, "+
				"            K, "+
				"            ν, "+
				"            p, "+
				"            λi:D. probe_chain(K(i), C(i), P(i), g(i), n), "+
				"            «Z», "+
				"            S, "+
				"            «leaves», "+
				"            r, "+
				"            «T»))",
			By(
				system,
				context,
				inputs,
				formed,
				TermStandardEvaluation.At(U, K, ν, p, C, Z, S, l, N, singleton, arg.TermAs[Nat]("1"))))
		batch := arg.Conjuncts(
			evaluated,
			"Each attachment is supplied",
			"Every term in the list is realized at the end of the chain")
		realized := arg.Have(
			"The term at index zero is realized on the carried inputs",
			"term_realized(U, K, ν, p, «E», «Z», S, «leaves», r, «T»)",
			By(batch[1].At(arg.TermAs[Nat]("0"))))
		filter := arg.Have(
			"The system is indexed by an ultrafilter",
			"ultra_on(U)",
			By(system, probe_limit.ProbeLimitSystemDef.At(U, K, ν, p)))
		E := arg.TermAs[Fun[D, ConeContext[A]]]("«E»")
		u := arg.TermAs[Fun2[D, Nat, Nat]]("«u»")
		laws := arg.Unfolded(filter, ultrafilter.UltraOnDef)
		subset := arg.Have(
			"Each tensor functional comes with an ultrametric valuation",
			"{i:D | tensor_functional(K(i), ν(i), p(i))} ⊆ {i:D | ultrametric_log_abs(K(i), ν(i))}",
			BySets(tensor_functional.TensorFunctionalValuation))
		valuations := arg.Have(
			"The valuations hold on a large set",
			"{i:D | ultrametric_log_abs(K(i), ν(i))} ∈ U",
			By(system, probe_limit.ProbeLimitSystemDef.At(U, K, ν, p), laws, subset))
		extension := arg.Have(
			"The chain extends the original contexts without renumbering their variables",
			"probe_limit_extension(U, K, ν, C, «E», «u»)",
			By(
				filter,
				valuations,
				context,
				arg.Unfolded(batch[0], ProbeLimitEvaluationDef),
				ProbeLimitChainExtension.At(U, K, ν, C, P, g, n)))
		endpoint := arg.Have(
			"The endpoint is a limit context",
			"probe_limit_context(U, K, ν, «E»)",
			By(filter, extension, probe_limit.ProbeLimitExtensionTarget.At(U, K, ν, C, E, u)))

		tappedInputs := arg.Have(
			"Carry each input tap along the extension",
			"∀m:num. m ∈ N ⇒ probe_limit_supplied(U, K, ν, p, «E», «tap»(S(m)), «leaves»(m))",
			Derive(func(b *Argument) {
				m := b.FixAs[Nat]()
				inN := b.Assume()
				tap := b.TermAs[Fun[D, ConeProbe[A]]]("«tap»(S(m))")
				leaf := b.TermAs[Fun2[D, Fun[Nat, Nat], Nat]]("«l»(m)")
				b.Show(
					"Supply persists for the carried input",
					By(
						system,
						inN,
						inputs.At(m),
						extension,
						probe_limit.ProbeLimitSupplyExtension.At(U, K, ν, p, C, E, u, tap, leaf)))
			}))
		leaves := arg.TermAs[Fun3[Nat, D, Fun[Nat, Nat], Nat]]("«leaves»")
		propagated := arg.Have(
			"The realization is tempered and inherits the common input tap",
			"probe_limit_tempered(U, K, ν, p, «E», X, literal_sector(S, t), r(«T»)) ∧ "+
				"probe_limit_supplied(U, K, ν, p, «E», «tap»(literal_sector(S, t)), r(«T»))",
			By(
				system,
				endpoint,
				formed,
				realized,
				tappedInputs,
				group,
				sector,
				TermRealizationTapped.At(U, K, ν, p, E, Z, S, leaves, N, T, r, a)))
		output := arg.Conjuncts(
			propagated,
			"The output is tempered in the prescribed group and sector",
			"The output is tapped at depth a")

		I := arg.TermAs[Prod[Real, Real]]("literal_sector(S, t)")
		sectors := arg.TermAs[Fun[D, Prod[Real, Real]]]("«sectors»")
		f := arg.TermAs[Fun2[D, Fun[Nat, Nat], Nat]]("literal_image(φ, w)")
		admissible := arg.Have(
			"The carried shadow is still an argument on the output sector",
			"probe_limit_argument(U, «E», X, «sectors», «carried»)",
			By(
				filter,
				extension,
				argument,
				probe_limit.ProbeLimitArgumentCarry.At(U, K, ν, C, E, u, X, sectors, f)))
		discrepancy := arg.Have(
			"The shadow agrees with this realization to precision h",
			"probe_limit_congruent(U, K, ν, p, «E», X, literal_sector(S, t), «carried», r(«T»), h)",
			By(quotient, extension, realized, arg.Unfolded(shadow, LiteralShadowDef).At(X, φ, μ, E, u, r)))
		valid := arg.Unfolded(output[0], ProbeLimitTemperedDef)
		carried := arg.TermAs[Fun2[D, Fun[Nat, Nat], Nat]]("«carried»")
		value := arg.TermAs[Fun2[D, Fun[Nat, Nat], Nat]]("r(«T»)")
		supplied := arg.Have(
			"Transfer the tap to the carried shadow at depth a",
			"probe_limit_supplied(U, K, ν, p, «E», «tap»(literal_sector(S, t)), «carried»)",
			By(
				system,
				endpoint,
				valid,
				admissible,
				lower,
				discrepancy,
				output[1],
				ProbeLimitCongruentTapped.At(U, K, ν, p, E, X, I, carried, value, a, h)))
		on := arg.Have(
			"The depth tap is a probe on the output sector",
			"probe_limit_on(U, K, ν, X, «sectors», «tap»(literal_sector(S, t)))",
			By(system, valid, ProbeLimitDepthTapOn.At(U, K, ν, p, X, I, a)))
		tap := arg.TermAs[Fun[D, ConeProbe[A]]]("«tap»(literal_sector(S, t))")
		arg.Show(
			"Cut away the evaluation to supply the tap in the original contexts",
			By(
				system,
				context,
				batch[0],
				on,
				argument,
				supplied,
				ProbeLimitEvaluationCut.At(U, K, ν, p, C, P, g, n, X, sectors, tap, f)))
	}),
})}
