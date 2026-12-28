package term_circuit

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/ultrametric_log_abs"
	"github.com/euc-ai/xugo/library/proofs/topology/ultrafilter"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_probe"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_context"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_tap"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/plane_sector"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/probe_limit"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_functional"
	"github.com/euc-ai/xugo/library/registry"
)

// LiteralShadowReadback — a tap of a label that determines the shadow class
// also supplies an admissible root of the realized reduction up to
// the precision of the shadow.
// Read the class from the label and transfer the tap by congruence.
var LiteralShadowReadback = literalShadowReadbackThm{family.Add(registry.ProofEntry{
	Name: "LiteralShadowReadback",
	Key:  "prop_f1c0796625a3cec4",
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
			"∀f:(D → (num → num) → num). " +
			"∀r:(gate_term(D) → D → (num → num) → num). " +
			"∀a:real.",
		Hypotheses: []string{
			"probe_limit_system(U, K, ν, p)",
			"probe_limit_context(U, K, ν, C)",
			"literal_shadow(U, K, ν, p, C, γ, d, S, v, t, w, h)",
			"«quotients» ∈ U",
			"«labels» ∈ U",
			"term_realized(U, K, ν, p, «E», λm:num. X, S, «leaves», r, «T»)",
			"fst(literal_sector(S, t)) < snd(literal_sector(S, t))",
			"probe_limit_argument(U, «E», X, «sectors», r(«T»))",
			"a ≤ h",
		},
		Conclusion: "probe_limit_supplied(U, K, ν, p, «E», «tap», r(«T»))",
		Abbrev: Abbrev{
			{Name: "T", Text: "literal_reduce(S, X, φ, μ, t)"},
			{Name: "u", Text: "λi:D. λj:num. j"},
			{Name: "E", Text: "λi:D. cone_tap(K(i), C(i), f(i), depth_site(a))"},
			{Name: "tap", Text: "λi:D. probe_tap(K(i), X(i), literal_sector(S, t), depth_site(a))"},
			{Name: "sectors", Text: "λi:D. literal_sector(S, t)"},
			{Name: "leaves", Text: "λm:num. probe_limit_carry(C, «u», literal_image(φ, v(m)))"},
			{Name: "carried", Text: "probe_limit_carry(C, «u», literal_image(φ, w))"},
			{Name: "quotients", Text: "{i:D | literal_quotient(γ, d, X(i), φ(i), μ(i))}"},
			{Name: "labels", Text: "{i:D | " +
				"    cone_type(C(i), literal_sector(S, t), f(i)) ∧ " +
				"    (∀x y:(num → num). " +
				"        x ∈ cone_assignments(C(i)) ∧ y ∈ cone_assignments(C(i)) ∧ f(i, x) = f(i, y) ⇒ " +
				"        φ(i, w(i, x)) = φ(i, w(i, y)))}"},
			{Name: "joint", Text: "«quotients» ∩ «labels»"},
			{Name: "groups", Text: "{i:D | abelian_group_on(X(i)) ∧ finite(X(i).carrier)}"},
			{Name: "base", Text: "{i:D | tensor_functional(K(i), ν(i), p(i))} ∩ " +
				"{i:D | cone_context_on(K(i), ν(i), C(i))}"},
			{Name: "readable", Text: "{i:D | " +
				"    abelian_group_on(X(i)) ∧ " +
				"    finite(X(i).carrier) ∧ " +
				"    cone_type(C(i), literal_sector(S, t), f(i)) ∧ " +
				"    (∀x:(num → num). x ∈ cone_assignments(C(i)) ⇒ «carried»(i, x) ∈ X(i).carrier) ∧ " +
				"    (∀x y:(num → num). " +
				"        x ∈ cone_assignments(C(i)) ∧ y ∈ cone_assignments(C(i)) ∧ f(i, x) = f(i, y) ⇒ " +
				"        «carried»(i, x) = «carried»(i, y))}"},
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
		f *Arrow2[D, Fun[Nat, Nat], Nat],
		r *Expr[Fun3[GateTerm[D], D, Fun[Nat, Nat], Nat]],
		a *Expr[Real],
		system, context, shadow, quotient, determines, realized, sector, rootArgument, lower Fact,
	) {
		properties := arg.Conjuncts(
			arg.Unfolded(system, probe_limit.ProbeLimitSystemDef),
			"U is an ultrafilter",
			"The system admits an unbounded scale",
			"The tensor functionals are valid on a large set")
		laws := arg.Unfolded(properties[0], ultrafilter.UltraOnDef)
		finite := arg.Have(
			"Each quotient has a finite abelian additive group",
			"«quotients» ⊆ «groups»",
			BySets(LiteralQuotientDef, LiteralAdditiveDef))
		groups := arg.Have(
			"The finite group laws hold on a large set",
			"«groups» ∈ U",
			By(laws, quotient, finite))
		joint := arg.Have(
			"Restrict to indices where the quotient and label work together",
			"«joint» ∈ U",
			By(laws, quotient, determines))

		readable := arg.Have(
			"Pullback along the identity fixes assignments, so the label still determines the carried class",
			"«joint» ⊆ «readable»",
			Simp(
				Fwd(probe_limit.ProbeLimitCarryDef),
				Fwd(LiteralImageDef),
				Fwd(LiteralQuotientDef),
				Fwd(LiteralAdditiveDef)),
			BySets(cone_context.ConeAssignmentPullIdentity))
		reading := arg.Have(
			"The label recovers the carried class on a large set",
			"«readable» ∈ U",
			By(laws, joint, readable))
		I := arg.TermAs[Prod[Real, Real]]("literal_sector(S, t)")
		carried := arg.TermAs[Fun2[D, Fun[Nat, Nat], Nat]]("«carried»")
		supplied := arg.Have(
			"Tapping the label supplies the carried shadow class at depth a",
			"probe_limit_supplied(U, K, ν, p, «E», «tap», «carried»)",
			By(
				properties[0],
				properties[2],
				context,
				sector,
				reading,
				probe_limit.ProbeLimitTapDeterminedSupply.At(U, K, ν, p, C, X, I, f, carried, a)))

		typed := arg.Have(
			"The shadow class takes values in the quotient and inherits the sector of the label",
			"«joint» ⊆ {i:D | probe_argument(C(i), X(i), literal_sector(S, t), literal_image(φ, w, i))}",
			Simp(
				Fwd(LiteralImageDef),
				Fwd(LiteralQuotientDef),
				Fwd(LiteralAdditiveDef),
				Fwd(cone_probe.ProbeArgumentDef),
				Fwd(cone_context.ConeTypeDef)),
			BySets())
		argument := arg.Have(
			"The shadow class is an argument in the original contexts",
			"probe_limit_argument(U, C, X, «sectors», literal_image(φ, w))",
			Simp(Fwd(probe_limit.ProbeLimitArgumentDef)),
			By(laws, joint, typed))
		tapped := arg.Have(
			"Attaching the tap preserves the variable indices of each valid context",
			"«base» ⊆ {i:D | cone_extension(K(i), ν(i), C(i), «E»(i), «u»(i))}",
			BySets(
				tensor_functional.TensorFunctionalValuation,
				ultrametric_log_abs.LogAbsField,
				plane_sector.DepthSiteInPlane,
				cone_tap.ConeTapContext))
		extension := arg.Have(
			"The tap extends the original contexts along the identity",
			"probe_limit_extension(U, K, ν, C, «E», «u»)",
			Simp(Fwd(probe_limit.ProbeLimitExtensionDef)),
			By(laws, properties[2], arg.Unfolded(context, probe_limit.ProbeLimitContextDef), tapped))
		E := arg.TermAs[Fun[D, ConeContext[A]]]("«E»")
		u := arg.TermAs[Fun2[D, Nat, Nat]]("«u»")
		endpoint := arg.Have(
			"The tapped contexts form a limit context",
			"probe_limit_context(U, K, ν, «E»)",
			By(properties[0], extension, probe_limit.ProbeLimitExtensionTarget.At(U, K, ν, C, E, u)))
		sectors := arg.TermAs[Fun[D, Prod[Real, Real]]]("«sectors»")
		image := arg.TermAs[Fun2[D, Fun[Nat, Nat], Nat]]("literal_image(φ, w)")
		admissible := arg.Have(
			"The carried class is an argument on the same sector",
			"probe_limit_argument(U, «E», X, «sectors», «carried»)",
			By(
				properties[0],
				extension,
				argument,
				probe_limit.ProbeLimitArgumentCarry.At(U, K, ν, C, E, u, X, sectors, image)))

		discrepancy := arg.Have(
			"The carried shadow and the realized root agree to precision h",
			"probe_limit_congruent(U, K, ν, p, «E», X, literal_sector(S, t), «carried», r(«T»), h)",
			By(quotient, extension, realized, arg.Unfolded(shadow, LiteralShadowDef).At(X, φ, μ, E, u, r)))
		value := arg.TermAs[Fun2[D, Fun[Nat, Nat], Nat]]("r(«T»)")
		arg.Show(
			"At depth a the realized root inherits the tap of the carried class",
			By(
				system,
				endpoint,
				sector,
				groups,
				admissible,
				rootArgument,
				lower,
				discrepancy,
				supplied,
				ProbeLimitCongruentTapEquivalence.At(U, K, ν, p, E, X, I, carried, value, a, h)))
	}),
})}
