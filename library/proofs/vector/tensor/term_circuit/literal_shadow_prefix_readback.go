package term_circuit

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/probe_limit"
	"github.com/euc-ai/xugo/library/registry"
)

// LiteralShadowPrefixReadback — a label determining the padded shadow class supplies
// the carried root of a reduction supported on the common prefix. Transport
// the realization and its admissible root to the tap before reading the label.
var LiteralShadowPrefixReadback = literalShadowPrefixReadbackThm{family.Add(registry.ProofEntry{
	Name: "LiteralShadowPrefixReadback",
	Key:  "prop_4ea373a430eaa056",
	Build: family.Theorem(Statement{
		Binders: "∀U:set(set(D)). " +
			"∀K:(D → field_ops(A)). " +
			"∀ν:(D → A → real). " +
			"∀p:(D → site_tensor(A, num → real) → real). " +
			"∀L C B:(D → cone_context(A)). " +
			"∀γ:(num → num → num → int). " +
			"∀d:num. " +
			"∀S:(num → prod(real, real)). " +
			"∀v:(num → D → num → num → int). " +
			"∀t:literal_term(D). " +
			"∀w:(D → (num → num) → num → int). " +
			"∀h:real. " +
			"∀X:(D → group_ops(num)). " +
			"∀φ:(D → (num → int) → num). " +
			"∀μ:(D → num → num → num). " +
			"∀f:(D → (num → num) → num). " +
			"∀N:set(num). " +
			"∀r:(gate_term(D) → D → (num → num) → num). " +
			"∀a:real.",
		Hypotheses: []string{
			"probe_limit_system(U, K, ν, p)",
			"probe_limit_context(U, K, ν, B)",
			"probe_limit_extension(U, K, ν, C, «E», «u»)",
			"∀i:D. L(i).arity ≤ C(i).arity ∧ C(i).arity ≤ B(i).arity",
			"∀m:num. ∀i:D. m ∈ N ⇒ m < L(i).arity",
			"literal_shadow(U, K, ν, p, B, γ, d, S, «padded», t, w, h)",
			"«quotients» ∈ U",
			"«labels» ∈ U",
			"term_formed(U, λm:num. X, S, N, «T»)",
			"term_realized(U, K, ν, p, C, λm:num. X, S, «inputs», r, «T»)",
			"fst(literal_sector(S, t)) < snd(literal_sector(S, t))",
			"probe_limit_argument(U, C, X, «sectors», r(«T»))",
			"a ≤ h",
		},
		Conclusion: "probe_limit_supplied(U, K, ν, p, «E», «tap», probe_limit_carry(C, «u», r(«T»)))",
		Abbrev: Abbrev{
			{Name: "T", Text: "literal_reduce(S, X, φ, μ, t)"},
			{Name: "u", Text: "λi:D. λj:num. j"},
			{Name: "E", Text: "λi:D. cone_tap(K(i), B(i), f(i), depth_site(a))"},
			{Name: "tap", Text: "λi:D. probe_tap(K(i), X(i), literal_sector(S, t), depth_site(a))"},
			{Name: "sectors", Text: "λi:D. literal_sector(S, t)"},
			{Name: "padded", Text: "λm:num. λi:D. λx:(num → num). v(m, i, COND(m < C(i).arity, x(m), 0))"},
			{Name: "inputs", Text: "λm:num. " +
				"    probe_limit_carry(L, «u», λi:D. λx:(num → num). φ(i, v(m, i, x(m))))"},
			{Name: "leaves", Text: "λm:num. probe_limit_carry(B, «u», literal_image(φ, «padded»(m)))"},
			{Name: "values", Text: "λq:gate_term(D). probe_limit_carry(C, «u», r(q))"},
			{Name: "quotients", Text: "{i:D | literal_quotient(γ, d, X(i), φ(i), μ(i))}"},
			{Name: "labels", Text: "{i:D | " +
				"    cone_type(B(i), literal_sector(S, t), f(i)) ∧ " +
				"    (∀x y:(num → num). " +
				"        x ∈ cone_assignments(B(i)) ∧ y ∈ cone_assignments(B(i)) ∧ f(i, x) = f(i, y) ⇒ " +
				"        φ(i, w(i, x)) = φ(i, w(i, y)))}"},
		},
	},
		func(
			arg *Argument,
			U *Expr[Set[Set[D]]],
			K *Arrow[D, FieldOps[A]],
			ν *Arrow2[D, A, Real],
			p *Arrow2[D, SiteTensor[A, Fun[Nat, Real]], Real],
			L, C, B *Arrow[D, ConeContext[A]],
			γ *Expr[Fun3[Nat, Nat, Nat, Int]],
			d *Expr[Nat],
			S *Arrow[Nat, Prod[Real, Real]],
			v *Arrow[Nat, Fun3[D, Nat, Nat, Int]],
			t *Expr[LiteralTerm[D]],
			w *Expr[Fun3[D, Fun[Nat, Nat], Nat, Int]],
			h *Expr[Real],
			X *Arrow[D, GroupOps[Nat]],
			φ *Arrow2[D, Fun[Nat, Int], Nat],
			μ *Expr[Fun3[D, Nat, Nat, Nat]],
			f *Arrow2[D, Fun[Nat, Nat], Nat],
			N *Expr[Set[Nat]],
			r *Expr[Fun3[GateTerm[D], D, Fun[Nat, Nat], Nat]],
			a *Expr[Real],
			system, context, extension, arities, prefix, shadow, quotients, determines, formed, realized, sector, root, depth Fact,
		) {
			E := arg.TermAs[Fun[D, ConeContext[A]]]("«E»")
			T := arg.TermAs[GateTerm[D]]("«T»")
			groups := arg.TermAs[Fun2[Nat, D, GroupOps[Nat]]]("λm:num. X")
			classes := arg.TermAs[Fun3[Nat, D, Nat, Nat]]("λm:num. λi:D. λj:num. φ(i, v(m, i, j))")
			carried := arg.Have(
				"The quotient classes of the padded inputs realize the reduction in the tap",
				"term_realized(U, K, ν, p, «E», λm:num. X, S, «leaves», «values», «T»)",
				Simp(Fwd(LiteralImageDef)),
				By(
					system,
					extension,
					arities,
					prefix,
					formed,
					realized,
					TermRealizationPrefix.At(U, K, ν, p, L, C, B, E, groups, S, classes, N, r, T)))
			u := arg.TermAs[Fun2[D, Nat, Nat]]("«u»")
			sectors := arg.TermAs[Fun[D, Prod[Real, Real]]]("«sectors»")
			value := arg.TermAs[Fun2[D, Fun[Nat, Nat], Nat]]("r(«T»)")
			admissible := arg.Have(
				"The extension preserves admissibility of the root",
				"probe_limit_argument(U, «E», X, «sectors», «values»(«T»))",
				By(
					system,
					extension,
					root,
					probe_limit.ProbeLimitArgumentCarry.At(U, K, ν, C, E, u, X, sectors, value),
					probe_limit.ProbeLimitSystemDef.At(U, K, ν, p)))
			padded := arg.TermAs[Fun[Nat, Fun3[D, Fun[Nat, Nat], Nat, Int]]]("«padded»")
			values := arg.TermAs[Fun3[GateTerm[D], D, Fun[Nat, Nat], Nat]]("«values»")
			arg.Show(
				"Read the carried root from the label at the requested depth",
				By(
					system,
					context,
					shadow,
					quotients,
					determines,
					carried,
					sector,
					admissible,
					depth,
					LiteralShadowReadback.At(U, K, ν, p, B, γ, d, S, padded, t, w, h, X, φ, μ, f, values, a)))
		}),
})}
