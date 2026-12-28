package marked_system

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/topology/ultrafilter"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/probe_limit"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/term_circuit"
	"github.com/euc-ai/xugo/library/registry"
)

// VectorProjectedCostLower bounds the cost of pulling field taps back
// along all coordinates of a coded vector. The coordinates separate the
// codes, so the list inherits the single tap's bound after its deficit.
var VectorProjectedCostLower = vectorProjectedCostLowerThm{family.Add(registry.ProofEntry{
	Name: "VectorProjectedCostLower",
	Key:  "prop_6cbacbca7fac8706",
	Build: family.Theorem(Statement{
		Binders: "∀U:set(set(D)). " +
			"∀K:(D → field_ops(A)). " +
			"∀ν:(D → A → real). " +
			"∀p:(D → site_tensor(A, num → real) → real). " +
			"∀C:(D → cone_context(A)). " +
			"∀Z:(num → D → group_ops(num)). " +
			"∀S:(num → prod(real, real)). " +
			"∀l:(num → D → (num → num) → num). " +
			"∀N:set(num). " +
			"∀t:gate_term(D). " +
			"∀X:group_ops(num). " +
			"∀F:field_ops(num). " +
			"∀m:num. " +
			"∀ψ:(num → num → num). " +
			"∀I:prod(real, real). " +
			"∀a c h d:real.",
		Hypotheses: []string{
			"probe_limit_system(U, K, ν, p)",
			"probe_limit_context(U, K, ν, C)",
			"c ≤ a",
			"c ≤ h",
			"∀r:num. " +
				"    r ∈ N ⇒ " +
				"    probe_limit_tempered(U, K, ν, p, C, Z(r), S(r), l(r)) ∧ " +
				"    probe_limit_supplied(U, " +
				"        K, " +
				"        ν, " +
				"        p, " +
				"        C, " +
				"        λi:D. probe_tap(K(i), Z(r, i), S(r), depth_site(a)), " +
				"        l(r))",
			"term_formed(U, Z, S, N, t)",
			"term_group(Z, t) = «source»",
			"term_sector(S, t) = I",
			"fst(I) < snd(I)",
			"field_on(F)",
			"finite(F.carrier)",
			"vector_coding(F, m, X, ψ)",
			"ultra_below(U, " +
				"    term_list_deficit(U, K, ν, p, C, Z, S, l, «copies», «tap», λj:num. &0, 1), " +
				"    λi:D. d)",
		},
		Conclusion: "term_list_on(U, K, ν, p, C, Z, S, l, N, «copies», «pull», m) ∧ " +
			"ultra_below(U, «lower», «projected»)",
		Abbrev: Abbrev{
			{Name: "source", Text: "λi:D. X"},
			{Name: "copies", Text: "λj:num. t"},
			{Name: "additive", Text: "additive_group(field_ring(F))"},
			{Name: "tap", Text: "λi:D. λj:num. probe_tap(K(i), X, I, depth_site(h))"},
			{Name: "pull", Text: "λi:D. λj:num. " +
				"    probe_pull(K(i), " +
				"        (λx:num. ψ(x, j)), " +
				"        X, " +
				"        depth_site(c), " +
				"        probe_tap(K(i), «additive», I, depth_site(h)))"},
			{Name: "projected", Text: "term_list_cost(U, K, ν, p, C, Z, S, l, «copies», «pull», m)"},
			{Name: "single", Text: "term_list_cost(U, K, ν, p, C, Z, S, l, «copies», «tap», 1)"},
			{Name: "lower", Text: "λi:D. " +
				"    h * sector_width(I, {depth_site(&1)}) * &m * log(&card(F.carrier)) - d"},
			{Name: "groups", Text: "{i:D | " +
				"    abelian_group_on(X) ∧ " +
				"    finite(X.carrier) ∧ " +
				"    (∀j:num. " +
				"        j < m ⇒ " +
				"        abelian_group_on(«additive») ∧ " +
				"        finite(«additive».carrier) ∧ " +
				"        group_homomorphism(X, «additive», λx:num. ψ(x, j))) ∧ " +
				"    (∀x y:num. x ∈ X.carrier ∧ y ∈ X.carrier ∧ (∀j:num. j < m ⇒ ψ(x, j) = ψ(y, j)) ⇒ x = y)}"},
		},
	},
		func(
			arg *Argument,
			U *Expr[Set[Set[D]]],
			K *Arrow[D, FieldOps[A]],
			ν *Arrow2[D, A, Real],
			p *Arrow2[D, SiteTensor[A, Fun[Nat, Real]], Real],
			C *Arrow[D, ConeContext[A]],
			Z *Arrow2[Nat, D, GroupOps[Nat]],
			S *Arrow[Nat, Prod[Real, Real]],
			l *Expr[Fun3[Nat, D, Fun[Nat, Nat], Nat]],
			N *Expr[Set[Nat]],
			t *Expr[GateTerm[D]],
			X *Expr[GroupOps[Nat]],
			F *Expr[FieldOps[Nat]],
			m *Expr[Nat],
			ψ *Arrow2[Nat, Nat, Nat],
			I *Expr[Prod[Real, Real]],
			a, c, h, d *Expr[Real],
			system, context, belowInput, belowHeight, inputs, formed, group, sector Fact,
			width, fieldOn, finiteF, coding, deficit Fact,
		) {
			inside := arg.Have(
				"The coordinate maps separate codes at every index carrying a tensor functional",
				"{i:D | tensor_functional(K(i), ν(i), p(i))} ⊆ «groups»",
				BySets(fieldOn, finiteF, coding, VectorCodingProjections.At(F, m, X, ψ)))
			data := arg.Conjuncts(
				arg.Unfolded(system, probe_limit.ProbeLimitSystemDef),
				"The indices carry an ultrafilter",
				"A sequence tends to infinity along it",
				"Tensor functionals hold on a large set")
			large := arg.Have(
				"The projections jointly separate codes on a large set",
				"«groups» ∈ U",
				By(arg.Unfolded(data[0], ultrafilter.UltraOnDef), data[2], inside))
			source := arg.TermAs[Fun[D, GroupOps[Nat]]]("«source»")
			targets := arg.TermAs[Fun2[D, Nat, GroupOps[Nat]]]("λi:D. λj:num. «additive»")
			coordinates := arg.TermAs[Fun3[D, Nat, Nat, Nat]]("λi:D. λj x:num. ψ(x, j)")
			taps := arg.Have(
				"The coordinate taps form an admissible list with the same cost as the single vector tap",
				"term_list_on(U, K, ν, p, C, Z, S, l, N, «copies», «pull», m) ∧ "+
					"ultra_equal(U, «projected», «single»)",
				By(
					system,
					context,
					belowInput,
					belowHeight,
					inputs,
					formed,
					group,
					sector,
					large,
					term_circuit.TermProjectedTaps.At(
						U, K, ν, p, C, Z, S, l, N, t, source, targets, coordinates, I, a, c, h, m)))

			inhabited := arg.Have(
				"Zero belongs to the field",
				"F.carrier ≠ ∅",
				BySets(comm_ring.ZeroIn.Read(field.RingOn.Read(fieldOn))))
			code := readVectorCoding(arg, coding)
			copies := arg.TermAs[Fun[Nat, GateTerm[D]]]("«copies»")
			bound := arg.Have(
				"The singleton deficit reduces the full vector cost by at most d",
				"ultra_below(U, «lower», «single»)",
				By(
					system,
					width,
					finiteF,
					inhabited,
					code.group,
					code.values,
					code.onto,
					code.unique,
					deficit,
					VectorTapCostLower.At(U, K, ν, p, C, Z, S, l, copies, X, I, F, m, ψ, h, d)))
			lower := arg.TermAs[Fun[D, Real]]("«lower»")
			single := arg.TermAs[Fun[D, Real]]("«single»")
			projected := arg.TermAs[Fun[D, Real]]("«projected»")
			arg.Show(
				"Transfer the lower bound from the vector tap to its coordinate list",
				By(taps, data[0], bound, probe_limit.UltraBelowRightOfEqual.At(U, lower, single, projected)))
		}),
})}
