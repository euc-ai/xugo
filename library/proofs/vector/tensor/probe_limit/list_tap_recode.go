package probe_limit

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/topology/ultrafilter"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_probe"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_context"

	"github.com/euc-ai/xugo/library/registry"
)

// ProbeLimitListTapRecode — lists of taps at one site with the same
// joint fibres have equal costs in the limit, even when their lengths
// and alphabets differ. After attaching either list, pull assignments
// back to see that the supplied readings determine each new tap.
var ProbeLimitListTapRecode = probeLimitListTapRecodeThm{family.Add(registry.ProofEntry{
	Name: "ProbeLimitListTapRecode",
	Key:  "prop_c384296667d1b76a",
	Build: family.Sections(Statement{
		Binders: "∀U:set(set(D)). " +
			"∀K:(D → field_ops(A)). " +
			"∀ν:(D → A → real). " +
			"∀p:(D → site_tensor(A, num → real) → real). " +
			"∀C:(D → cone_context(A)). " +
			"∀X Y:(D → num → group_ops(num)). " +
			"∀I:(D → prod(real, real)). " +
			"∀d:(D → num → real). " +
			"∀f g:(D → num → (num → num) → num). " +
			"∀k n:num.",
		Hypotheses: []string{
			"probe_limit_system(U, K, ν, p)",
			"probe_limit_context(U, K, ν, C)",
			"{i:D | «good»(i)} ∈ U",
		},
		Conclusion: "ultra_equal(U, «cost»(X, f, k), «cost»(Y, g, n))",
		Abbrev: Abbrev{
			{Name: "identity", Text: "λi:D. λv:num. v"},
			{Name: "taps", Text: "λB:(D → num → group_ops(num)). λi:D. λj:num. " +
				"    probe_tap(K(i), B(i, j), I(i), d(i))"},
			{Name: "list", Text: "λB:(D → num → group_ops(num)). " +
				"λh:(D → num → (num → num) → num). " +
				"λm:num. " +
				"λi:D. " +
				"∀j:num. " +
				"    j < m ⇒ " +
				"    abelian_group_on(B(i, j)) ∧ " +
				"    finite(B(i, j).carrier) ∧ " +
				"    probe_argument(C(i), B(i, j), I(i), h(i, j))"},
			{Name: "agree", Text: "λh:(D → num → (num → num) → num). λm:num. λi:D. λx y:(num → num). ∀j:num. " +
				"    j < m ⇒ h(i, j, x) = h(i, j, y)"},
			{Name: "common", Text: "λB:(D → num → group_ops(num)). " +
				"λh:(D → num → (num → num) → num). " +
				"λm:num. " +
				"λT:(D → num → group_ops(num)). " +
				"λr:(D → num → (num → num) → num). " +
				"λl:num. " +
				"λi:D. " +
				"    fst(I(i)) < snd(I(i)) ∧ " +
				"    d(i) ∈ vec_plane ∧ " +
				"    «list»(B, h, m, i) ∧ " +
				"    «list»(T, r, l, i) ∧ " +
				"    (∀x y:(num → num). " +
				"        x ∈ cone_assignments(C(i)) ∧ y ∈ cone_assignments(C(i)) ⇒ " +
				"        («agree»(h, m, i, x, y) ⇔ «agree»(r, l, i, x, y)))"},
			{Name: "valid", Text: "λB:(D → num → group_ops(num)). " +
				"λh:(D → num → (num → num) → num). " +
				"λm:num. " +
				"λi:D. " +
				"∀j:num. " +
				"    j < m ⇒ " +
				"    probe_on(K(i), ν(i), B(i, j), I(i), «taps»(B, i, j)) ∧ " +
				"    probe_argument(C(i), B(i, j), I(i), h(i, j))"},
			{Name: "after", Text: "λB:(D → num → group_ops(num)). " +
				"λh:(D → num → (num → num) → num). " +
				"λm:num. " +
				"λi:D. " +
				"    probe_list_attach(K(i), C(i), «taps»(B, i), h(i), m)"},
			{Name: "carried", Text: "λh:(D → num → (num → num) → num). λi:D. λj:num. " +
				"    probe_limit_carry(C, «identity», λt:D. h(t, j), i)"},
			{Name: "supplied", Text: "λE:(D → cone_context(A)). " +
				"λB:(D → num → group_ops(num)). " +
				"λh:(D → num → (num → num) → num). " +
				"λm:num. " +
				"∀j:num. " +
				"    j < m ⇒ probe_limit_supplied(U, K, ν, p, E, λi:D. «taps»(B, i, j), λi:D. «carried»(h, i, j))"},
			{Name: "E", Text: "λi:D. «after»(X, f, k, i)"},
			{Name: "extends", Text: "λi:D. cone_extension(K(i), ν(i), C(i), «E»(i), λv:num. v)"},
			{Name: "good", Text: "λi:D. «common»(X, f, k, Y, g, n, i)"},
			{Name: "ready", Text: "λi:D. λl:num. " +
				"    fst(I(i)) < snd(I(i)) ∧ " +
				"    abelian_group_on(Y(i, l)) ∧ " +
				"    finite(Y(i, l).carrier) ∧ " +
				"    d(i) ∈ vec_plane ∧ " +
				"    (∀j:num. " +
				"        j < k ⇒ " +
				"        abelian_group_on(X(i, j)) ∧ " +
				"        finite(X(i, j).carrier) ∧ " +
				"        d(i) ∈ vec_plane ∧ " +
				"        (λv:num. d(i, v) - d(i, v)) ∈ sector_rear_cone(I(i))) ∧ " +
				"    (∀x:(num → num). x ∈ cone_assignments(«E»(i)) ⇒ «carried»(g, i, l, x) ∈ Y(i, l).carrier) ∧ " +
				"    (∀x y:(num → num). " +
				"        x ∈ cone_assignments(«E»(i)) ∧ " +
				"        y ∈ cone_assignments(«E»(i)) ∧ " +
				"        «agree»(«carried»(f), k, i, x, y) ⇒ " +
				"        «carried»(g, i, l, x) = «carried»(g, i, l, y))"},
			{Name: "cost", Text: "λB:(D → num → group_ops(num)). " +
				"λh:(D → num → (num → num) → num). " +
				"λm:num. " +
				"λi:D. " +
				"    probe_list_cost(K(i), p(i), C(i), «taps»(B, i), h(i), m)"},
		},
	},
		func(ctx *Script, headline string) *GoalStackNode {

			sameSite := sameSiteRear(ctx)
			read := ctx.Lemma(Statement{
				Binders: "∀U:set(set(D)). " +
					"∀K:(D → field_ops(A)). " +
					"∀ν:(D → A → real). " +
					"∀p:(D → site_tensor(A, num → real) → real). " +
					"∀C:(D → cone_context(A)). " +
					"∀X Y:(D → num → group_ops(num)). " +
					"∀I:(D → prod(real, real)). " +
					"∀d:(D → num → real). " +
					"∀f g:(D → num → (num → num) → num). " +
					"∀k n:num.",
				Hypotheses: []string{
					"probe_limit_system(U, K, ν, p)",
					"probe_limit_context(U, K, ν, C)",
					"{i:D | «good»(i)} ∈ U",
				},
				Conclusion: "{i:D | «valid»(X, f, k, i)} ∈ U ∧ «supplied»(«E», Y, g, n)",
			}, func(
				a *Argument,
				U *Expr[Set[Set[D]]],
				K *Arrow[D, FieldOps[A]],
				ν *Arrow2[D, A, Real],
				p *Arrow2[D, SiteTensor[A, Fun[Nat, Real]], Real],
				C *Arrow[D, ConeContext[A]],
				X, Y *Arrow2[D, Nat, GroupOps[Nat]],
				I *Arrow[D, Prod[Real, Real]],
				d *Arrow2[D, Nat, Real],
				f, g *Expr[Fun3[D, Nat, Fun[Nat, Nat], Nat]],
				k, n *Expr[Nat],
				system, context, common Fact,
			) {
				filter := a.Have(
					"The system has an ultrafilter",
					"ultra_on(U)",
					By(system, ProbeLimitSystemDef.At(U, K, ν, p)))
				laws := ultrafilter.UltraOnDef.At(U)
				valid := a.Have(
					"The first list consists of valid taps with admissible arguments",
					"{i:D | «valid»(X, f, k, i)} ∈ U",
					Derive(func(b *Argument) {
						indices := b.Have(
							"Work where the functional and both lists meet their hypotheses",
							"{i:D | tensor_functional(K(i), ν(i), p(i))} ∩ {i:D | «good»(i)} ∈ U",
							By(filter, common, system, ProbeLimitSystemDef.At(U, K, ν, p), laws))
						inside := b.Have(
							"The common site and sector admit every tap of the first list",
							"{i:D | tensor_functional(K(i), ν(i), p(i))} ∩ {i:D | «good»(i)} ⊆ {i:D | «valid»(X, f, k, i)}",
							BySets(cone_probe.ProbeTapOn))
						b.Show(
							"Validity holds on a large set",
							By(filter, indices, inside, laws))
					}))
				sectors := a.TermAs[Fun2[D, Nat, Prod[Real, Real]]]("λi:D. λj:num. I(i)")
				attached := a.Have(
					"Attaching the first list extends the context and supplies all its readings",
					"probe_limit_extension(U, K, ν, C, «E», «identity») ∧ «supplied»(«E», X, f, k)",
					By(
						system,
						context,
						valid,
						ProbeLimitListSelfSupply.At(
							U,
							K,
							ν,
							p,
							C,
							a.TermAs[Fun2[D, Nat, ConeProbe[A]]]("«taps»(X)"),
							f,
							X,
							sectors,
							k)))
				parts := a.Conjuncts(
					attached,
					"The extension preserves the old variables",
					"The attached taps are supplied")
				extensions := a.Unfolded(parts[0], ProbeLimitExtensionDef)
				target := a.Have(
					"The extended contexts give a limit context",
					"probe_limit_context(U, K, ν, «E»)",
					By(
						filter,
						parts[0],
						ProbeLimitExtensionTarget.At(U,
							K,
							ν,
							C,
							a.TermAs[Fun[D, ConeContext[A]]]("«E»"),
							a.TermAs[Fun2[D, Nat, Nat]]("λi:D. λv:num. v"))))
				joint := a.Have(
					"Keep the extensions on which the joint fibres coincide",
					"{i:D | «extends»(i)} ∩ {i:D | «good»(i)} ∈ U",
					By(filter, extensions, common, laws))
				arguments := a.Have(
					"Each input remains an argument after pullback",
					"∀j:num. j < k ⇒ probe_limit_argument(U, «E», λi:D. X(i, j), I, λi:D. «carried»(f, i, j))",
					Derive(func(b *Argument) {
						b.FixAs[Nat]("j")
						index := b.Assume()
						inside := b.Have(
							"Carry the argument along each extension",
							"{i:D | «extends»(i)} ∩ {i:D | «good»(i)} ⊆ "+
								"{i:D | probe_argument(«E»(i), X(i, j), I(i), «carried»(f, i, j))}",
							Simp(Fwd(ProbeLimitCarryDef)),
							BySets(index, cone_probe.ProbeArgumentExtension))
						b.Show(
							"The carried argument is valid on a large set",
							Simp(Fwd(ProbeLimitArgumentDef)),
							By(filter, joint, inside, laws))
					}))

				outputs := a.Have(
					"Read each tap of the second list from all the inputs",
					"«supplied»(«E», Y, g, n)",
					Derive(func(b *Argument) {
						b.FixAs[Nat]("j")
						index := b.Assume()
						pointwise := b.Have(
							"At each common index the carried inputs determine this output",
							"∀i:D. «extends»(i) ∧ «good»(i) ⇒ «ready»(i, j)",
							Derive(func(c *Argument) {
								i := c.FixAs[D]("i")
								data := c.Assume()
								c.Show(
									"Check the site, the range and the fibres after restriction",
									Simp(Fwd(ProbeLimitCarryDef)),
									SplitConj(
										Case(
											"The taps coincide in position and the output is group valued on restricted assignments",
											By(
												index,
												data,
												At(sameSite, I.Apply(i), c.TermAs[Fun[Nat, Real]]("d(i)")),
												cone_probe.ProbeArgumentDef.At(
													C.Apply(i),
													c.TermAs[GroupOps[Nat]]("Y(i, j)"),
													I.Apply(i),
													c.TermAs[Fun[Fun[Nat, Nat], Nat]]("g(i, j)")),
												cone_context.ConeExtensionPull)),
										Case(
											"Equal input readings give equal outputs",
											Derive(func(e *Argument) {
												x := e.FixAs[Fun[Nat, Nat]]("x")
												y := e.FixAs[Fun[Nat, Nat]]("y")
												agree := e.Assume()
												valuation := e.TermAs[Fun[A, Real]]("ν(i)")
												extension := e.TermAs[ConeContext[A]]("«E»(i)")
												identity := e.TermAs[Fun[Nat, Nat]]("λv:num. v")
												e.Show(
													"Pull back the two assignments to a common fibre of the original list",
													By(
														index,
														data,
														agree,
														cone_context.ConeExtensionPull.At(K.Apply(i), valuation, C.Apply(i), extension, identity, x),
														cone_context.ConeExtensionPull.At(K.Apply(i), valuation, C.Apply(i), extension, identity, y)))
											}))))
							}))
						inside := b.Have(
							"These indices suffice for the tap function criterion",
							"{i:D | «extends»(i)} ∩ {i:D | «good»(i)} ⊆ {i:D | «ready»(i, j)}",
							BySets(pointwise))
						large := b.Have(
							"The criterion holds on a large set",
							"{i:D | «ready»(i, j)} ∈ U",
							By(filter, joint, inside, laws))
						b.Show(
							"The supplied inputs therefore supply this output tap",
							By(
								system,
								target,
								large,
								arguments,
								parts[1],
								ProbeLimitTapFunctionSupplied.At(
									U,
									K,
									ν,
									p,
									b.TermAs[Fun[D, ConeContext[A]]]("«E»"),
									k,
									X,
									b.TermAs[Fun[D, GroupOps[Nat]]]("λi:D. Y(i, j)"),
									I,
									b.TermAs[Fun3[D, Nat, Nat, Real]]("λi:D. λv:num. d(i)"),
									d,
									b.TermAs[Fun3[D, Nat, Fun[Nat, Nat], Nat]]("«carried»(f)"),
									b.TermAs[Fun2[D, Fun[Nat, Nat], Nat]]("λi:D. «carried»(g, i, j)"))))
					}))
				a.Show(
					"The valid first list supplies the entire second list",
					By(valid, outputs))
			})

			return ctx.Theorem(headline, func(
				a *Argument,
				U *Expr[Set[Set[D]]],
				K *Arrow[D, FieldOps[A]],
				ν *Arrow2[D, A, Real],
				p *Arrow2[D, SiteTensor[A, Fun[Nat, Real]], Real],
				C *Arrow[D, ConeContext[A]],
				X, Y *Arrow2[D, Nat, GroupOps[Nat]],
				I *Arrow[D, Prod[Real, Real]],
				d *Arrow2[D, Nat, Real],
				f, g *Expr[Fun3[D, Nat, Fun[Nat, Nat], Nat]],
				k, n *Expr[Nat],
				system, context, common Fact,
			) {
				forward := a.Have(
					"Attach the first list to supply the second",
					"{i:D | «valid»(X, f, k, i)} ∈ U ∧ «supplied»(«E», Y, g, n)",
					By(system, context, common, At(read, U, K, ν, p, C, X, Y, I, d, f, g, k, n)))
				reverse := a.Have(
					"Equality of joint fibres is symmetric",
					"{i:D | «common»(Y, g, n, X, f, k, i)} ∈ U",
					By(common))
				backward := a.Have(
					"Attach the second list to supply the first",
					"{i:D | «valid»(Y, g, n, i)} ∈ U ∧ «supplied»(«after»(Y, g, n), X, f, k)",
					By(system, context, reverse, At(read, U, K, ν, p, C, Y, X, I, d, g, f, n, k)))
				sectors := a.TermAs[Fun2[D, Nat, Prod[Real, Real]]]("λi:D. λj:num. I(i)")
				a.Show(
					"Mutual supply gives equal costs for the two lists",
					By(
						system,
						context,
						forward,
						backward,
						ProbeLimitListMutualSupplyCost.At(
							U,
							K,
							ν,
							p,
							C,
							a.TermAs[Fun2[D, Nat, ConeProbe[A]]]("«taps»(X)"),
							a.TermAs[Fun2[D, Nat, ConeProbe[A]]]("«taps»(Y)"),
							f,
							g,
							X,
							Y,
							sectors,
							sectors,
							k,
							n)))
			})
		}),
})}
