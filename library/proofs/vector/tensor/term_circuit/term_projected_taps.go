package term_circuit

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/topology/ultrafilter"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/probe_limit"
	"github.com/euc-ai/xugo/library/registry"
)

// TermProjectedTaps pulls taps back along maps that jointly separate the
// output of t. The resulting list is admissible and costs one tap at the
// same height. Evaluate t once and lower its inherited tap to the common
// floor so that the ordinary projected cost formula applies.
var TermProjectedTaps = termProjectedTapsThm{family.Add(registry.ProofEntry{
	Name: "TermProjectedTaps",
	Key:  "prop_d4f40fafc535b93e",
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
			"∀X:(D → group_ops(num)). " +
			"∀Y:(D → num → group_ops(num)). " +
			"∀ψ:(D → num → num → num). " +
			"∀I:prod(real, real). " +
			"∀a c h:real. " +
			"∀n:num.",
		Hypotheses: []string{
			"probe_limit_system(U, K, ν, p)",
			"probe_limit_context(U, K, ν, C)",
			"c ≤ a",
			"c ≤ h",
			"∀m:num. " +
				"    m ∈ N ⇒ " +
				"    probe_limit_tempered(U, K, ν, p, C, Z(m), S(m), l(m)) ∧ " +
				"    probe_limit_supplied(U, K, ν, p, C, «inputTap»(m), l(m))",
			"term_formed(U, Z, S, N, t)",
			"term_group(Z, t) = X",
			"term_sector(S, t) = I",
			"«groups» ∈ U",
		},
		Conclusion: "term_list_on(U, K, ν, p, C, Z, S, l, N, «copies», «pull», n) ∧ " +
			"ultra_equal(U, «projected», «single»)",
		Abbrev: Abbrev{
			{Name: "inputTap", Text: "λm:num. λi:D. probe_tap(K(i), Z(m, i), S(m), depth_site(a))"},
			{Name: "identity", Text: "λi:D. λj:num. j"},
			{Name: "endpoint", Text: "λP:(D → num → cone_probe(A)). " +
				"λg:(D → num → (num → num) → num). " +
				"λk:num. " +
				"λi:D. " +
				"    probe_chain(K(i), C(i), P(i), g(i), k)"},
			{Name: "copies", Text: "λj:num. t"},
			{Name: "groups", Text: "{i:D | " +
				"    abelian_group_on(X(i)) ∧ " +
				"    finite(X(i).carrier) ∧ " +
				"    (∀j:num. " +
				"        j < n ⇒ " +
				"        abelian_group_on(Y(i, j)) ∧ " +
				"        finite(Y(i, j).carrier) ∧ " +
				"        group_homomorphism(X(i), Y(i, j), ψ(i, j))) ∧ " +
				"    (∀x y:num. " +
				"        x ∈ X(i).carrier ∧ y ∈ X(i).carrier ∧ (∀j:num. j < n ⇒ ψ(i, j, x) = ψ(i, j, y)) ⇒ " +
				"        x = y)}"},
			{Name: "maps", Text: "λj:num. " +
				"    {i:D | " +
				"        abelian_group_on(X(i)) ∧ " +
				"        finite(X(i).carrier) ∧ " +
				"        group_homomorphism(X(i), Y(i, j), ψ(i, j)) ∧ " +
				"        abelian_group_on(Y(i, j)) ∧ " +
				"        finite(Y(i, j).carrier)}"},
			{Name: "pull", Text: "λi:D. λj:num. " +
				"    probe_pull(K(i), ψ(i, j), X(i), depth_site(c), probe_tap(K(i), Y(i, j), I, depth_site(h)))"},
			{Name: "tap", Text: "λi:D. probe_tap(K(i), X(i), I, depth_site(h))"},
			{Name: "taps", Text: "λi:D. λj:num. «tap»(i)"},
			{Name: "projected", Text: "term_list_cost(U, K, ν, p, C, Z, S, l, «copies», «pull», n)"},
			{Name: "list", Text: "λE:(D → cone_context(A)). λf:(D → (num → num) → num). λi:D. " +
				"    probe_list_cost(K(i), p(i), E(i), «pull»(i), λj:num. f(i), n)"},
			{Name: "root", Text: "λE:(D → cone_context(A)). λf:(D → (num → num) → num). λi:D. " +
				"    probe_cost(K(i), p(i), E(i), «tap»(i), f(i))"},
			{Name: "single", Text: "term_list_cost(U, K, ν, p, C, Z, S, l, «copies», «taps», 1)"},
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
			X *Arrow[D, GroupOps[Nat]],
			Y *Arrow2[D, Nat, GroupOps[Nat]],
			ψ *Expr[Fun3[D, Nat, Nat, Nat]],
			I *Expr[Prod[Real, Real]],
			a, c, h *Expr[Real],
			n *Expr[Nat],
			system, context, belowInput, belowHeight, inputs, formed, group, sector, groups Fact,
		) {
			_, _, _, _, evaluated := arg.Unpack4As[
				Fun2[D, Nat, ConeProbe[A]],
				Fun3[D, Nat, Fun[Nat, Nat], Nat],
				Nat,
				Fun3[GateTerm[D], D, Fun[Nat, Nat], Nat],
			](
				arg.Simplified(
					GroupPremises(system, context, inputs, formed,
						TermSingleTapEvaluation.At(U, K, ν, p, C, Z, S, l, N, t, a, h)),
					Fwd(group),
					Fwd(sector)),
				"P", "g", "k", "r")
			batch := arg.Conjuncts(
				evaluated,
				"The chain is an evaluation",
				"The endpoint extends the original context",
				"The evaluation realizes t on the carried inputs",
				"The output is tempered",
				"The output inherits the input tap",
				"The singleton cost agrees with the output tap cost at height h")
			output := arg.Conjuncts(
				arg.Unfolded(batch[3], ProbeLimitTemperedDef),
				"The output sector has positive width",
				"The output groups are finite abelian on a large set",
				"The output is an admissible argument",
				"Some depth supplies the output")
			data := arg.Conjuncts(
				arg.Unfolded(system, probe_limit.ProbeLimitSystemDef),
				"The indices carry an ultrafilter",
				"A sequence tends to infinity along it",
				"Tensor functionals hold on a large set")
			laws := arg.Unfolded(data[0], ultrafilter.UltraOnDef)
			E := arg.TermAs[Fun[D, ConeContext[A]]]("«endpoint»(P, g, k)")
			identity := arg.TermAs[Fun2[D, Nat, Nat]]("«identity»")
			value := arg.TermAs[Fun2[D, Fun[Nat, Nat], Nat]]("r(t)")
			endpoint := arg.Have(
				"The extension gives a limit context at the endpoint",
				"probe_limit_context(U, K, ν, «endpoint»(P, g, k))",
				By(data[0], batch[1], probe_limit.ProbeLimitExtensionTarget.At(U, K, ν, C, E, identity)))
			floor := arg.Have(
				"Lower the inherited tap to c along the identity map",
				"probe_limit_supplied(U, "+
					"    K, "+
					"    ν, "+
					"    p, "+
					"    «endpoint»(P, g, k), "+
					"    λi:D. probe_tap(K(i), X(i), I, depth_site(c)), "+
					"    r(t))",
				By(
					system,
					endpoint,
					output[1],
					output[0],
					belowInput,
					output[2],
					batch[4],
					ProbeLimitTapImage.At(U, K, ν, p, E, X, X, identity, I, value, a, c)))
			projected := arg.Have(
				"Joint separation identifies the ordinary list cost with the output tap cost",
				"ultra_equal(U, «list»(«endpoint»(P, g, k), r(t)), «root»(«endpoint»(P, g, k), r(t)))",
				By(
					system,
					endpoint,
					output[0],
					groups,
					output[2],
					floor,
					ProbeLimitProjectedTapCost.At(U, K, ν, p, E, X, Y, ψ, I, c, h, n, value)))

			bounded := arg.Have(
				"Each pullback is bounded on the output group",
				"∀j:num. j < n ⇒ probe_limit_bounded(U, K, ν, p, X, I, λi:D. «pull»(i, j))",
				Derive(func(b *Argument) {
					b.FixAs[Nat]("j")
					subset := b.Have(
						"The common set supplies the group data for projection j",
						"«groups» ⊆ «maps»(j)",
						BySets(b.Assume()))
					maps := b.Have(
						"The homomorphism and both finite abelian groups occur on a large set",
						"«maps»(j) ∈ U",
						By(laws, groups, subset))
					target := b.TermAs[Fun[D, GroupOps[Nat]]]("λi:D. Y(i, j)")
					projection := b.TermAs[Fun2[D, Nat, Nat]]("λi:D. ψ(i, j)")
					b.Show(
						"Pulling the tap back at the lower floor preserves boundedness",
						By(
							system,
							maps,
							output[0],
							belowHeight,
							ProbeLimitPullTapBounded.At(U, K, ν, p, X, target, projection, I, c, h)))
				}))
			list := arg.Have(
				"All entries use the same formed term and its output sector",
				"term_list_on(U, K, ν, p, C, Z, S, l, N, «copies», «pull», n)",
				Simp(Fwd(TermListOnDef)),
				group.Rw(),
				sector.Rw(),
				By(inputs, formed, bounded))
			copies := arg.TermAs[Fun[Nat, GateTerm[D]]]("«copies»")
			pull := arg.TermAs[Fun2[D, Nat, ConeProbe[A]]]("«pull»")
			attached := arg.Have(
				"Attachment computes the term cost from this one realization of t",
				"ultra_equal(U, «list»(«endpoint»(P, g, k), r(t)), «projected»)",
				By(
					system,
					context,
					list,
					batch[0],
					batch[2],
					TermAttachmentRule.At(U, K, ν, p, C, Z, S, l, N, copies, pull, n)))

			images := arg.TermAs[Fun[D, Real]]("«list»(«endpoint»(P, g, k), r(t))")
			tap := arg.TermAs[Fun[D, Real]]("«root»(«endpoint»(P, g, k), r(t))")
			many := arg.TermAs[Fun[D, Real]]("«projected»")
			one := arg.TermAs[Fun[D, Real]]("«single»")
			same := arg.Have(
				"The projected term list costs as much as the tap of the realized root",
				"ultra_equal(U, «projected», «root»(«endpoint»(P, g, k), r(t)))",
				By(
					data[0],
					attached,
					projected,
					probe_limit.UltraEqualSym.At(U, images, many),
					probe_limit.UltraEqualTransitive.At(U, many, images, tap)))
			arg.Show(
				"The singleton cost is computed by that same root tap",
				By(
					list,
					data[0],
					same,
					batch[5],
					probe_limit.UltraEqualSym.At(U, one, tap),
					probe_limit.UltraEqualTransitive.At(U, many, tap, one)))
		}),
})}
