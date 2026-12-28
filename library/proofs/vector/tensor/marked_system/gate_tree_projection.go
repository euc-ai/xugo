package marked_system

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/abelian_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/topology/ultrafilter"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_probe"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/probe_lattice"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/probe_limit"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/term_circuit"
	"github.com/euc-ai/xugo/library/registry"
)

// GateTreeProjection — project a realized tree through maps commuting with
// its gates. The projected output is tempered and congruent at every depth
// to the output of the second realization. At each leaf compare the two
// readings on a large set. Then transport each fragment and compare it with
// the target fragment by induction on the height of the far subtree.
var GateTreeProjection = gateTreeProjectionThm{family.Add(registry.ProofEntry{
	Name: "GateTreeProjection",
	Key:  "prop_a7ec7b7e412744ff",
	Build: family.Sections(Statement{
		Binders: "∀U:set(set(D)). " +
			"∀K:(D → field_ops(A)). " +
			"∀ν:(D → A → real). " +
			"∀p:(D → site_tensor(A, num → real) → real). " +
			"∀C:(D → cone_context(A)). " +
			"∀η:real. " +
			"∀n:num. " +
			"∀B Y:group_ops(num). " +
			"∀X:(num → group_ops(num)). " +
			"∀γ:(num → num → num). " +
			"∀β:(num → num → num → num). " +
			"∀l:(num → D → (num → num) → num). " +
			"∀r:(gate_term(D) → D → (num → num) → num). " +
			"∀B₁ Y₁:group_ops(num). " +
			"∀V:(num → group_ops(num)). " +
			"∀γ₁:(num → num → num). " +
			"∀β₁:(num → num → num → num). " +
			"∀l₁:(num → D → (num → num) → num). " +
			"∀r₁:(gate_term(D) → D → (num → num) → num). " +
			"∀χ ρ:(num → num). " +
			"∀φ:(num → num → num).",
		Hypotheses: []string{
			"probe_limit_system(U, K, ν, p)",
			"probe_limit_context(U, K, ν, C)",
			"term_realized(U, K, ν, p, C, λk:num. λi:D. COND(k = 0, B, X(n)), leaf_sector(η, n), l, r, «tree»)",
			"term_realized(U, " +
				"    K, " +
				"    ν, " +
				"    p, " +
				"    C, " +
				"    λk:num. λi:D. COND(k = 0, B₁, V(n)), " +
				"    leaf_sector(η, n), " +
				"    l₁, " +
				"    r₁, " +
				"    «tree₁»)",
			"sector_between(«near», root_sector(η), far_sector(η, 0, 0))",
			"«ordered»",
			"gate_biadditive(B₁, V(0), Y₁, γ₁)",
			"«bi»",
			"group_homomorphism(Y, Y₁, ρ)",
			"«hom»",
			"∀x y:num. x ∈ B.carrier ∧ y ∈ X(0).carrier ⇒ γ(x, y) ∈ Y.carrier ∧ ρ(γ(x, y)) = γ₁(χ(x), φ(0, y))",
			"«squares»",
			"«same»(«image»(χ, l(0)), l₁(0)) ∈ U",
			"«inputs»",
		},
		Conclusion: "«tempered»(Y₁, root_sector(η), «projected») ∧ " +
			"«agree»(Y₁, root_sector(η), «projected», «target»)",
		Abbrev: Abbrev{
			{Name: "same", Text: "λg f:(D → (num → num) → num). " +
				"    {i:D | ∀x:(num → num). x ∈ cone_assignments(C(i)) ⇒ g(i, x) = f(i, x)}"},
			{Name: "tempered", Text: "λG:group_ops(num). λJ:prod(real, real). λf:(D → (num → num) → num). " +
				"    probe_limit_tempered(U, K, ν, p, C, λi:D. G, J, f)"},
			{Name: "agree", Text: "λG:group_ops(num). " +
				"λJ:prod(real, real). " +
				"λf g:(D → (num → num) → num). " +
				"∀h:real. " +
				"    probe_limit_congruent(U, K, ν, p, C, λi:D. G, J, f, g, h)"},
			{Name: "image", Text: "λψ:(num → num). λf:(D → (num → num) → num). λi:D. λx:(num → num). " +
				"    ψ(f(i, x))"},
			{Name: "unit", Text: "λi:D. λx:(num → num). Z.one"},
			{Name: "tap", Text: "λi:D. probe_tap(K(i), Z, I, depth_site(h))"},
			{Name: "funcs", Text: "{i:D | tensor_functional(K(i), ν(i), p(i))}"},
			{Name: "comparison", Text: "λG H:group_ops(num). " +
				"λψ:(num → num). " +
				"λJ:prod(real, real). " +
				"λf g:(D → (num → num) → num). " +
				"    «tempered»(G, J, f) ∧ " +
				"    «tempered»(H, J, g) ∧ " +
				"    «tempered»(H, J, «image»(ψ, f)) ∧ " +
				"    «agree»(H, J, «image»(ψ, f), g)"},
			{Name: "fragment", Text: "λG:group_ops(num). " +
				"λI J L:prod(real, real). " +
				"λβ:(num → num → num). " +
				"λu v y:(D → (num → num) → num). " +
				"    probe_limit_fragment(U, " +
				"        K, " +
				"        ν, " +
				"        p, " +
				"        C, " +
				"        λi:D. G, " +
				"        sector_hull(I, J), " +
				"        L, " +
				"        λi:D. λx:(num → num). β(u(i, x), v(i, x)), " +
				"        y)"},
			{Name: "ordered", Text: "∀a j:num. " +
				"    a < n ∧ j < 2 ^ a ⇒ " +
				"    sector_between(far_sector(η, suc(a), 2 * j), " +
				"        far_sector(η, a, j), " +
				"        far_sector(η, suc(a), 2 * j + 1))"},
			{Name: "bi", Text: "∀a:num. a < n ⇒ gate_biadditive(V(suc(a)), V(suc(a)), V(a), β₁(a))"},
			{Name: "hom", Text: "∀a:num. a < n ⇒ group_homomorphism(X(a), V(a), φ(a))"},
			{Name: "squares", Text: "∀a:num. " +
				"    a < n ⇒ " +
				"    (∀x y:num. " +
				"        x ∈ X(suc(a)).carrier ∧ y ∈ X(suc(a)).carrier ⇒ " +
				"        β(a, x, y) ∈ X(a).carrier ∧ φ(a, β(a, x, y)) = β₁(a, φ(suc(a), x), φ(suc(a), y)))"},
			{Name: "inputs", Text: "∀j:num. j < 2 ^ n ⇒ «same»(«image»(φ(n), l(j + 1)), l₁(j + 1)) ∈ U"},
			{Name: "tips", Text: "λG:group_ops(num). " +
				"λt:(num → (D → (num → num) → num)). " +
				"λw:(num → num → (D → (num → num) → num)). " +
				"∀j:num. " +
				"    j < 2 ^ n ⇒ «tempered»(G, far_sector(η, n, j), w(n, j)) ∧ «same»(w(n, j), t(j + 1)) ∈ U"},
			{Name: "nodes", Text: "λW:(num → group_ops(num)). " +
				"λα:(num → num → num → num). " +
				"λw:(num → num → (D → (num → num) → num)). " +
				"∀a j:num. " +
				"    a < n ∧ j < 2 ^ a ⇒ " +
				"    «fragment»(W(a), " +
				"        far_sector(η, suc(a), 2 * j), " +
				"        far_sector(η, suc(a), 2 * j + 1), " +
				"        far_sector(η, a, j), " +
				"        α(a), " +
				"        w(suc(a), 2 * j), " +
				"        w(suc(a), 2 * j + 1), " +
				"        w(a, j))"},
			{Name: "match", Text: "λd j:num. " +
				"    «comparison»(X(d), V(d), φ(d), far_sector(η, d, j), v(d, j), v₁(d, j))"},
			{Name: "tree", Text: "tree_gate(η, n, γ, Y, λa j:num. β(a), λa j:num. X(a))"},
			{Name: "tree₁", Text: "tree_gate(η, n, γ₁, Y₁, λa j:num. β₁(a), λa j:num. V(a))"},
			{Name: "near", Text: "gate_child(η, root_sector(η), 0)"},
			{Name: "source", Text: "r(«tree»)"},
			{Name: "target", Text: "r₁(«tree₁»)"},
			{Name: "projected", Text: "«image»(ρ, «source»)"},
			{Name: "quotient", Text: "probe_limit_quotient(λi:D. Z, f, g)"},
			{Name: "commuting", Text: "{i:D | " +
				"    (∀x w:num. x ∈ B.carrier ∧ w ∈ X.carrier ⇒ γ(x, w) ∈ Y.carrier) ∧ " +
				"    (∀x w:num. x ∈ B.carrier ∧ w ∈ X.carrier ⇒ ψ(γ(x, w)) = δ(χ(x), φ(w)))}"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		equalReadings := ctx.Lemma(Statement{
			Binders: "∀U:set(set(D)). " +
				"∀K:(D → field_ops(A)). " +
				"∀ν:(D → A → real). " +
				"∀p:(D → site_tensor(A, num → real) → real). " +
				"∀C:(D → cone_context(A)). " +
				"∀Z:group_ops(num). " +
				"∀I:prod(real, real). " +
				"∀f g:(D → (num → num) → num).",
			Hypotheses: []string{
				"probe_limit_system(U, K, ν, p)",
				"«tempered»(Z, I, g)",
				"«same»(f, g) ∈ U",
			},
			Conclusion: "«agree»(Z, I, f, g)",
		},
			func(
				a *Argument,
				U *Expr[Set[Set[D]]],
				K *Arrow[D, FieldOps[A]],
				ν *Arrow2[D, A, Real],
				p *Arrow2[D, SiteTensor[A, Fun[Nat, Real]], Real],
				C *Arrow[D, ConeContext[A]],
				Z *Expr[GroupOps[Nat]],
				I *Expr[Prod[Real, Real]],
				f, g *Arrow2[D, Fun[Nat, Nat], Nat],
				system, tempered, same Fact,
			) {

				h := a.FixAs[Real]("h")
				data := a.Conjuncts(
					a.Unfolded(tempered, term_circuit.ProbeLimitTemperedDef),
					"The sector has positive width",
					"The group is finite abelian on a large set",
					"The target is an argument on this sector",
					"The target is supplied at some depth")
				width, groups, argument := data[0], data[1], data[2]
				filter := a.Have(
					"The system is indexed by an ultrafilter",
					"ultra_on(U)",
					By(system, probe_limit.ProbeLimitSystemDef.At(U, K, ν, p)))
				laws := ultrafilter.UltraOnDef.At(U)
				abelian := a.Have(
					"The constant group is abelian",
					"abelian_group_on(Z)",
					BySets(filter, groups, laws))
				groupOn := abelian_group.GroupOn.Read(abelian)
				port := a.TermAs[Fun[D, GroupOps[Nat]]]("λi:D. Z")
				sector := a.TermAs[Fun[D, Prod[Real, Real]]]("λi:D. I")
				unit := a.TermAs[Fun2[D, Fun[Nat, Nat], Nat]]("«unit»")
				tap := a.TermAs[Fun[D, ConeProbe[A]]]("«tap»")
				valid := a.Have(
					"Take the tap at the prescribed depth",
					"probe_limit_on(U, K, ν, λi:D. Z, λi:D. I, «tap»)",
					By(system, width, groups, term_circuit.ProbeLimitDepthTapOn.At(U, K, ν, p, port, I, h)))
				unitArgument := a.Have(
					"The constant identity is an argument in the same sector",
					"probe_limit_argument(U, C, λi:D. Z, λi:D. I, «unit»)",
					By(
						system,
						width,
						groups,
						term_circuit.TemperedIdentity.At(U, K, ν, p, C, port, I),
						term_circuit.ProbeLimitTemperedDef.At(U, K, ν, p, C, port, I, unit)))
				local := a.Have(
					"Where the functional and the tap are valid, the identity is supplied",
					"«funcs» ∩ {i:D | probe_on(K(i), ν(i), Z, I, «tap»(i))} ⊆ "+
						"{i:D | probe_supplied(K(i), ν(i), p(i), C(i), «tap»(i), «unit»(i))}",
					BySets(group.OneIn.Read(groupOn), probe_lattice.ProbeConstantSupplied))
				supplied := a.Have(
					"The identity is supplied at depth h in the limit",
					"probe_limit_supplied(U, K, ν, p, C, «tap», «unit»)",
					By(
						filter,
						local,
						system,
						valid,
						probe_limit.ProbeLimitSystemDef.At(U, K, ν, p),
						laws,
						probe_limit.ProbeLimitOnDef.At(U, K, ν, port, sector, tap),
						probe_limit.ProbeLimitPointwiseSupplied.At(U, K, ν, p, C, tap, unit)))
				cancel := a.Have(
					"On assignments where the readings agree, their quotient is the identity",
					"«same»(f, g) ∩ {i:D | probe_argument(C(i), Z, I, g(i))} ⊆ «same»(«quotient», «unit»)",
					Simp(Fwd(term_circuit.ProbeLimitQuotientDef), Fwd(cone_probe.ProbeArgumentDef)),
					BySets(group.RightInverseOn.Read(groupOn)))
				common := a.Have(
					"Intersect agreement with validity of the target argument",
					"«same»(«quotient», «unit») ∈ U",
					By(
						filter,
						same,
						cancel,
						argument,
						laws,
						probe_limit.ProbeLimitArgumentDef.At(U, C, port, sector, g)))
				a.Show(
					"Transfer supply from the identity to the quotient",
					Simp(Fwd(term_circuit.ProbeLimitCongruentDef)),
					By(
						common,
						system,
						unitArgument,
						valid,
						supplied,
						probe_limit.ProbeLimitSuppliedCongruence.At(
							U, K, ν, p, port, sector, C, tap, unit, a.TermAs[Fun2[D, Fun[Nat, Nat], Nat]]("«quotient»"))))
			})

		projectLeaf := ctx.Lemma(Statement{
			Binders: "∀U:set(set(D)). " +
				"∀K:(D → field_ops(A)). " +
				"∀ν:(D → A → real). " +
				"∀p:(D → site_tensor(A, num → real) → real). " +
				"∀C:(D → cone_context(A)). " +
				"∀X Y:group_ops(num). " +
				"∀ψ:(num → num). " +
				"∀I:prod(real, real). " +
				"∀f g l m:(D → (num → num) → num).",
			Hypotheses: []string{
				"probe_limit_system(U, K, ν, p)",
				"«tempered»(X, I, f)",
				"«same»(f, l) ∈ U",
				"«tempered»(Y, I, g)",
				"«same»(g, m) ∈ U",
				"«same»(«image»(ψ, l), m) ∈ U",
			},
			Conclusion: "«comparison»(X, Y, ψ, I, f, g)",
		},
			func(
				a *Argument,
				U *Expr[Set[Set[D]]],
				K *Arrow[D, FieldOps[A]],
				ν *Arrow2[D, A, Real],
				p *Arrow2[D, SiteTensor[A, Fun[Nat, Real]], Real],
				C *Arrow[D, ConeContext[A]],
				X, Y *Expr[GroupOps[Nat]],
				ψ *Arrow[Nat, Nat],
				I *Expr[Prod[Real, Real]],
				f, g, l, m *Arrow2[D, Fun[Nat, Nat], Nat],
				system, source, first, target, second, inputs Fact,
			) {

				filter := a.Have(
					"The system is indexed by an ultrafilter",
					"ultra_on(U)",
					By(system, probe_limit.ProbeLimitSystemDef.At(U, K, ν, p)))
				local := a.Have(
					"Substitute the two leaf values into the equality of the projected inputs",
					"«same»(f, l) ∩ «same»(g, m) ∩ «same»(«image»(ψ, l), m) ⊆ «same»(«image»(ψ, f), g)",
					BySets())
				common := a.Have(
					"All three agreements hold on a common large set",
					"«same»(«image»(ψ, f), g) ∈ U",
					By(filter, inputs, first, second, local, ultrafilter.UltraOnDef.At(U)))
				projected := a.TermAs[Fun2[D, Fun[Nat, Nat], Nat]]("«image»(ψ, f)")
				a.Show(
					"The projected leaf inherits tempering and agrees with the target at every depth",
					By(
						common,
						system,
						source,
						target,
						term_circuit.ProbeLimitTemperedCongruence.At(
							U, K, ν, p, C, a.TermAs[Fun[D, GroupOps[Nat]]]("λi:D. Y"), I, g, projected),
						At(equalReadings, U, K, ν, p, C, Y, I, projected, g)))
			})
		projectGate := ctx.Lemma(Statement{
			Binders: "∀U:set(set(D)). " +
				"∀K:(D → field_ops(A)). " +
				"∀ν:(D → A → real). " +
				"∀p:(D → site_tensor(A, num → real) → real). " +
				"∀C:(D → cone_context(A)). " +
				"∀B X Y B₁ V Z:group_ops(num). " +
				"∀χ φ ψ:(num → num). " +
				"∀γ δ:(num → num → num). " +
				"∀I J L:prod(real, real). " +
				"∀f g u v y z:(D → (num → num) → num).",
			Hypotheses: []string{
				"probe_limit_system(U, K, ν, p)",
				"probe_limit_context(U, K, ν, C)",
				"sector_between(I, L, J)",
				"gate_biadditive(B₁, V, Z, δ)",
				"group_homomorphism(Y, Z, ψ)",
				"∀x w:num. x ∈ B.carrier ∧ w ∈ X.carrier ⇒ γ(x, w) ∈ Y.carrier ∧ ψ(γ(x, w)) = δ(χ(x), φ(w))",
				"«comparison»(B, B₁, χ, I, f, u)",
				"«comparison»(X, V, φ, J, g, v)",
				"«fragment»(Y, I, J, L, γ, f, g, y)",
				"«fragment»(Z, I, J, L, δ, u, v, z)",
			},
			Conclusion: "«comparison»(Y, Z, ψ, L, y, z)",
		},
			func(
				a *Argument,
				U *Expr[Set[Set[D]]],
				K *Arrow[D, FieldOps[A]],
				ν *Arrow2[D, A, Real],
				p *Arrow2[D, SiteTensor[A, Fun[Nat, Real]], Real],
				C *Arrow[D, ConeContext[A]],
				B, X, Y, B1, V, Z *Expr[GroupOps[Nat]],
				χ, φ, ψ *Arrow[Nat, Nat],
				γ, δ *Arrow2[Nat, Nat, Nat],
				I, J, L *Expr[Prod[Real, Real]],
				f, g, u, v, y, z *Arrow2[D, Fun[Nat, Nat], Nat],
				system, context, ordered, biadditive, hom, square, left, right, source, target Fact,
			) {

				first := a.Conjuncts(
					left,
					"The first source argument is tempered",
					"The first target argument is tempered",
					"The first projected argument is tempered",
					"The first pair agrees at every depth")
				leftTarget, leftProjection, leftAgreement := first[1], first[2], first[3]
				second := a.Conjuncts(
					right,
					"The second source argument is tempered",
					"The second target argument is tempered",
					"The second projected argument is tempered",
					"The second pair agrees at every depth")
				rightTarget, rightProjection, rightAgreement := second[1], second[2], second[3]
				filter := a.Have(
					"The system is indexed by an ultrafilter",
					"ultra_on(U)",
					By(system, probe_limit.ProbeLimitSystemDef.At(U, K, ν, p)))
				laws := ultrafilter.UltraOnDef.At(U)
				sourceData := a.Unfolded(source, term_circuit.ProbeLimitFragmentDef)
				targetData := a.Unfolded(target, term_circuit.ProbeLimitFragmentDef)
				sourcePort := a.Unfolded(sourceData, term_circuit.ProbeLimitTemperedDef)
				targetPort := a.Unfolded(targetData, term_circuit.ProbeLimitTemperedDef)
				ports := a.Have(
					"Both output groups are finite abelian and the projection is a homomorphism",
					"{i:D | "+
						"    abelian_group_on(Y) ∧ "+
						"    finite(Y.carrier) ∧ "+
						"    group_homomorphism(Y, Z, ψ) ∧ "+
						"    abelian_group_on(Z) ∧ "+
						"    finite(Z.carrier)} ∈ "+
						"U",
					BySets(filter, sourcePort, targetPort, hom, laws))
				commutes := a.Have(
					"The source gate stays in its carrier and projection commutes with the two gates",
					"«commuting» ∈ U",
					Derive(func(b *Argument) {
						full := b.Have(
							"The entire index set is large",
							"𝕌 ∈ U",
							BySets(filter, laws))
						everywhere := b.Have(
							"The gate laws are independent of the index",
							"«commuting» = 𝕌",
							BySets(square))
						b.Show(
							"The gate laws hold on a large set",
							By(full, everywhere))
					}))
				targetGate := a.Have(
					"The target gate is biadditive with finite abelian output",
					"{i:D | abelian_group_on(Z) ∧ finite(Z.carrier) ∧ gate_biadditive(B₁, V, Z, δ)} ∈ U",
					BySets(filter, targetPort, biadditive, laws))
				exact := a.Have(
					"Use the actual projections of both arguments and of the output",
					"«same»(«image»(χ, f), «image»(χ, f)) ∈ U ∧ "+
						"«same»(«image»(φ, g), «image»(φ, g)) ∈ U ∧ "+
						"«same»(«image»(ψ, y), «image»(ψ, y)) ∈ U",
					BySets(filter, laws))
				projectedFirst := a.TermAs[Fun2[D, Fun[Nat, Nat], Nat]]("«image»(χ, f)")
				projectedSecond := a.TermAs[Fun2[D, Fun[Nat, Nat], Nat]]("«image»(φ, g)")
				projectedOutput := a.TermAs[Fun2[D, Fun[Nat, Nat], Nat]]("«image»(ψ, y)")
				output := a.TermAs[Fun[D, GroupOps[Nat]]]("λi:D. Z")
				gate := a.TermAs[Fun3[D, Nat, Nat, Nat]]("λi:D. δ")
				transported := a.Have(
					"Project the source fragment to a target fragment on the two projected inputs",
					"«fragment»(Z, I, J, L, δ, «image»(χ, f), «image»(φ, g), «image»(ψ, y))",
					By(
						system,
						context,
						ports,
						commutes,
						a.Unfolded(first[0], term_circuit.ProbeLimitTemperedDef),
						a.Unfolded(second[0], term_circuit.ProbeLimitTemperedDef),
						exact,
						source,
						term_circuit.ProbeLimitGateProjection.At(
							U,
							K,
							ν,
							p,
							C,
							a.TermAs[Fun[D, GroupOps[Nat]]]("λi:D. B"),
							a.TermAs[Fun[D, GroupOps[Nat]]]("λi:D. X"),
							a.TermAs[Fun[D, GroupOps[Nat]]]("λi:D. Y"),
							output,
							a.TermAs[Fun3[D, Nat, Nat, Nat]]("λi:D. γ"),
							gate,
							a.TermAs[Fun2[D, Nat, Nat]]("λi:D. χ"),
							a.TermAs[Fun2[D, Nat, Nat]]("λi:D. φ"),
							a.TermAs[Fun2[D, Nat, Nat]]("λi:D. ψ"),
							I,
							J,
							L,
							f,
							g,
							projectedFirst,
							projectedSecond,
							y,
							projectedOutput)))
				agreement := a.Have(
					"Compare the transported and chosen fragments of the target gate",
					"«agree»(Z, L, «image»(ψ, y), z)",
					Derive(func(b *Argument) {
						h := b.FixAs[Real]("h")
						b.Show(
							"At depth h, apply congruence of fragments to the two pairs of inputs",
							By(
								system,
								context,
								ordered,
								targetGate,
								leftProjection,
								leftTarget,
								leftAgreement,
								rightProjection,
								rightTarget,
								rightAgreement,
								transported,
								target,
								term_circuit.GateFragmentsCongruent.At(
									U,
									K,
									ν,
									p,
									C,
									b.TermAs[Fun[D, GroupOps[Nat]]]("λi:D. B₁"),
									b.TermAs[Fun[D, GroupOps[Nat]]]("λi:D. V"),
									output,
									gate,
									I,
									J,
									L,
									projectedFirst,
									projectedSecond,
									u,
									v,
									projectedOutput,
									z,
									h)))
					}))
				a.Show(
					"The three fragments give tempered readings and the last two agree at every depth",
					By(sourceData, targetData, a.Unfolded(transported, term_circuit.ProbeLimitFragmentDef), agreement))
			})
		far := ctx.Lemma(Statement{
			Binders: "∀U:set(set(D)). " +
				"∀K:(D → field_ops(A)). " +
				"∀ν:(D → A → real). " +
				"∀p:(D → site_tensor(A, num → real) → real). " +
				"∀C:(D → cone_context(A)). " +
				"∀η:real. " +
				"∀n:num. " +
				"∀X V:(num → group_ops(num)). " +
				"∀β β₁:(num → num → num → num). " +
				"∀l l₁:(num → D → (num → num) → num). " +
				"∀φ:(num → num → num). " +
				"∀v v₁:(num → num → D → (num → num) → num).",
			Hypotheses: []string{
				"probe_limit_system(U, K, ν, p)",
				"probe_limit_context(U, K, ν, C)",
				"«ordered»",
				"«bi»",
				"«hom»",
				"«squares»",
				"«inputs»",
				"«tips»(X(n), l, v)",
				"«tips»(V(n), l₁, v₁)",
				"«nodes»(X, β, v)",
				"«nodes»(V, β₁, v₁)",
			},
			Conclusion: "∀h d j:num. d + h = n ∧ j < 2 ^ d ⇒ «match»(d, j)",
		},
			func(
				a *Argument,
				U *Expr[Set[Set[D]]],
				K *Arrow[D, FieldOps[A]],
				ν *Arrow2[D, A, Real],
				p *Arrow2[D, SiteTensor[A, Fun[Nat, Real]], Real],
				C *Arrow[D, ConeContext[A]],
				η *Expr[Real],
				n *Expr[Nat],
				X, V *Arrow[Nat, GroupOps[Nat]],
				β, β1 *Expr[Fun3[Nat, Nat, Nat, Nat]],
				l, l1 *Expr[Fun3[Nat, D, Fun[Nat, Nat], Nat]],
				φ *Arrow[Nat, Fun[Nat, Nat]],
				v, v1 *Arrow2[Nat, Nat, Fun2[D, Fun[Nat, Nat], Nat]],
				system, context, ordered, biadditive, hom, squares, inputs, tips, tips1, gates, gates1 Fact,
			) {
				a.Induct("h")
				a.Base(
					"At height zero the position is a far leaf",
					func(b *Argument) {
						b.FixAs[Nat]("d")
						j := b.FixAs[Nat]("j")
						position := b.Assume()
						tip := b.Have(
							"The leaf is at depth n and its index is in range",
							"d = n ∧ j < 2 ^ n",
							ByArith(position))
						b.Show(
							"Compare the two readings of input j + 1",
							By(
								system,
								tip,
								tips.At(j),
								tips1.At(j),
								inputs.At(j),
								At(
									projectLeaf,
									U,
									K,
									ν,
									p,
									C,
									X.Apply(n),
									V.Apply(n),
									φ.Apply(n),
									b.TermAs[Prod[Real, Real]]("far_sector(η, n, j)"),
									v.Apply(n, j),
									v1.Apply(n, j),
									b.TermAs[Fun2[D, Fun[Nat, Nat], Nat]]("l(j + 1)"),
									b.TermAs[Fun2[D, Fun[Nat, Nat], Nat]]("l₁(j + 1)"))))
					})
				a.Step(
					"Each far gate preserves the comparison of its two children",
					func(b *Argument, children Fact) {
						d, j := b.FixAs[Nat]("d"), b.FixAs[Nat]("j")
						position := b.Assume()
						bounds := b.Have(
							"The children have height h and both indices lie in the next level",
							"d < n ∧ suc(d) + h = n ∧ 2 * j < 2 ^ suc(d) ∧ 2 * j + 1 < 2 ^ suc(d)",
							ByArith(position, nat_arith.PowTwoSuc.At(d)))
						below := b.TermAs[Nat]("suc(d)")
						left, right := b.TermAs[Nat]("2 * j"), b.TermAs[Nat]("2 * j + 1")
						b.Show(
							"Apply the commuting square at depth d to these two comparisons",
							By(
								system,
								context,
								position,
								bounds,
								ordered.At(d, j),
								biadditive.At(d),
								hom.At(d),
								squares.At(d),
								children.At(below, left),
								children.At(below, right),
								gates.At(d, j),
								gates1.At(d, j),
								At(
									projectGate,
									U,
									K,
									ν,
									p,
									C,
									X.Apply(below),
									X.Apply(below),
									X.Apply(d),
									V.Apply(below),
									V.Apply(below),
									V.Apply(d),
									φ.Apply(below),
									φ.Apply(below),
									φ.Apply(d),
									b.TermAs[Fun2[Nat, Nat, Nat]]("β(d)"),
									b.TermAs[Fun2[Nat, Nat, Nat]]("β₁(d)"),
									b.TermAs[Prod[Real, Real]]("far_sector(η, suc(d), 2 * j)"),
									b.TermAs[Prod[Real, Real]]("far_sector(η, suc(d), 2 * j + 1)"),
									b.TermAs[Prod[Real, Real]]("far_sector(η, d, j)"),
									v.Apply(below, left),
									v.Apply(below, right),
									v1.Apply(below, left),
									v1.Apply(below, right),
									v.Apply(d, j),
									v1.Apply(d, j))))
					})
			})
		return ctx.Theorem(headline,
			func(
				a *Argument,
				U *Expr[Set[Set[D]]],
				K *Arrow[D, FieldOps[A]],
				ν *Arrow2[D, A, Real],
				p *Arrow2[D, SiteTensor[A, Fun[Nat, Real]], Real],
				C *Arrow[D, ConeContext[A]],
				η *Expr[Real],
				n *Expr[Nat],
				B, Y *Expr[GroupOps[Nat]],
				X *Arrow[Nat, GroupOps[Nat]],
				γ *Arrow2[Nat, Nat, Nat],
				β *Expr[Fun3[Nat, Nat, Nat, Nat]],
				l *Expr[Fun3[Nat, D, Fun[Nat, Nat], Nat]],
				r *Expr[Fun3[GateTerm[D], D, Fun[Nat, Nat], Nat]],
				B1, Y1 *Expr[GroupOps[Nat]],
				V *Arrow[Nat, GroupOps[Nat]],
				γ1 *Arrow2[Nat, Nat, Nat],
				β1 *Expr[Fun3[Nat, Nat, Nat, Nat]],
				l1 *Expr[Fun3[Nat, D, Fun[Nat, Nat], Nat]],
				r1 *Expr[Fun3[GateTerm[D], D, Fun[Nat, Nat], Nat]],
				χ, ρ *Arrow[Nat, Nat],
				φ *Arrow[Nat, Fun[Nat, Nat]],
				system, context, realized, realized1, between, ordered, rootGate, gates, rootHom, hom, square, squares, first, inputs Fact,
			) {
				u, v, readings := a.Unpack2As[Fun2[D, Fun[Nat, Nat], Nat], Fun2[Nat, Nat, Fun2[D, Fun[Nat, Nat], Nat]]](
					GroupPremises(system, realized, GateTreeReadings.At(U, K, ν, p, C, η, n, B, Y, X, γ, β, l, r)),
					"u",
					"v")
				u1, v1, readings1 := a.Unpack2As[Fun2[D, Fun[Nat, Nat], Nat], Fun2[Nat, Nat, Fun2[D, Fun[Nat, Nat], Nat]]](
					GroupPremises(
						system, realized1, GateTreeReadings.At(U, K, ν, p, C, η, n, B1, Y1, V, γ1, β1, l1, r1)),
					"u₁",
					"v₁")
				source := a.Conjuncts(
					readings,
					"The near source reading is tempered",
					"The near source reads input zero",
					"The far source leaves read the remaining inputs",
					"Each far source gate supplies its fragment",
					"The source root supplies its fragment")
				target := a.Conjuncts(
					readings1,
					"The near target reading is tempered",
					"The near target reads input zero",
					"The far target leaves read the remaining inputs",
					"Each far target gate supplies its fragment",
					"The target root supplies its fragment")
				nearSector := a.TermAs[Prod[Real, Real]]("«near»")
				near := a.Have(
					"Compare the near readings by their shared input at zero",
					"«comparison»(B, B₁, χ, «near», u, u₁)",
					By(
						system,
						source[0],
						source[1],
						target[0],
						target[1],
						first,
						At(projectLeaf, U, K, ν, p, C, B, B1, χ, nearSector, u, u1,
							a.TermAs[Fun2[D, Fun[Nat, Nat], Nat]]("l(0)"), a.TermAs[Fun2[D, Fun[Nat, Nat], Nat]]("l₁(0)"))))
				zero := ctx.Nat(0)
				start := a.Have(
					"The far subtree starts at depth and position zero with height n",
					"0 + n = n ∧ 0 < 2 ^ 0",
					ByArith())
				farRoot := a.Have(
					"Compare the far readings at the root of the subtree",
					"«match»(0, 0)",
					By(
						system,
						context,
						ordered,
						gates,
						hom,
						squares,
						inputs,
						source[2],
						target[2],
						source[3],
						target[3],
						start,
						At(far, U, K, ν, p, C, η, n, X, V, β, β1, l, l1, φ, v, v1, n, zero, zero)))
				a.Show(
					"Apply the root square to the near leaf and the far subtree",
					By(
						system,
						context,
						between,
						rootGate,
						rootHom,
						square,
						near,
						farRoot,
						source[4],
						target[4],
						At(
							projectGate,
							U,
							K,
							ν,
							p,
							C,
							B,
							X.Apply(zero),
							Y,
							B1,
							V.Apply(zero),
							Y1,
							χ,
							φ.Apply(zero),
							ρ,
							γ,
							γ1,
							nearSector,
							a.TermAs[Prod[Real, Real]]("far_sector(η, 0, 0)"),
							a.TermAs[Prod[Real, Real]]("root_sector(η)"),
							u,
							a.TermAs[Fun2[D, Fun[Nat, Nat], Nat]]("v(0, 0)"),
							u1,
							a.TermAs[Fun2[D, Fun[Nat, Nat], Nat]]("v₁(0, 0)"),
							a.TermAs[Fun2[D, Fun[Nat, Nat], Nat]]("«source»"),
							a.TermAs[Fun2[D, Fun[Nat, Nat], Nat]]("«target»"))))
			})
	}),
})}
