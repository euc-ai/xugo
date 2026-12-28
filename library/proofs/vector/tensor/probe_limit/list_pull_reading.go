package probe_limit

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/topology/ultrafilter"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/probe_lattice"
	"github.com/euc-ai/xugo/library/registry"
)

// ProbeLimitListPullReading — when each floor tap is supplied, pulling back
// a list of probes costs as much in the limit as composing their arguments
// with the group maps. After attaching either list, read the other one
// position at a time using the same floor taps.
var ProbeLimitListPullReading = probeLimitListPullReadingThm{family.Add(registry.ProofEntry{
	Name: "ProbeLimitListPullReading",
	Key:  "prop_2505b3f4ddecfb4c",
	Build: family.Theorem(Statement{
		Binders: "∀U:set(set(D)). " +
			"∀K:(D → field_ops(A)). " +
			"∀ν:(D → A → real). " +
			"∀p:(D → site_tensor(A, num → real) → real). " +
			"∀C:(D → cone_context(A)). " +
			"∀X Y:(D → num → group_ops(num)). " +
			"∀I:(D → num → prod(real, real)). " +
			"∀α:(D → num → num → num). " +
			"∀a:(D → num → num → real). " +
			"∀F:(D → num → cone_probe(A)). " +
			"∀f:(D → num → (num → num) → num). " +
			"∀n:num.",
		Hypotheses: []string{
			"probe_limit_system(U, K, ν, p)",
			"probe_limit_context(U, K, ν, C)",
			"«data» ∈ U",
			"∀j:num. j < n ⇒ probe_limit_supplied(U, K, ν, p, C, «floor»(j), λi:D. f(i, j))",
		},
		Conclusion: "ultra_equal(U, «cost»(«pull», f), «cost»(F, «composite»))",
		Abbrev: Abbrev{
			{Name: "identity", Text: "λi:D. λv:num. v"},
			{Name: "pull", Text: "λi:D. λj:num. probe_pull(K(i), α(i, j), X(i, j), a(i, j), F(i, j))"},
			{Name: "composite", Text: "λi:D. λj:num. λx:(num → num). α(i, j, f(i, j, x))"},
			{Name: "floor", Text: "λj:num. λi:D. probe_tap(K(i), X(i, j), I(i, j), a(i, j))"},
			{Name: "maps", Text: "λi:D. λj:num. " +
				"    abelian_group_on(X(i, j)) ∧ " +
				"    finite(X(i, j).carrier) ∧ " +
				"    group_homomorphism(X(i, j), Y(i, j), α(i, j)) ∧ " +
				"    a(i, j) ∈ vec_plane"},
			{Name: "data", Text: "{i:D | " +
				"    ∀j:num. " +
				"        j < n ⇒ " +
				"        «maps»(i, j) ∧ " +
				"        probe_on(K(i), ν(i), Y(i, j), I(i, j), F(i, j)) ∧ " +
				"        probe_argument(C(i), X(i, j), I(i, j), f(i, j)) ∧ " +
				"        probe_argument(C(i), Y(i, j), I(i, j), «composite»(i, j))}"},
			{Name: "functional", Text: "{i:D | tensor_functional(K(i), ν(i), p(i))}"},
			{Name: "first", Text: "{i:D | " +
				"    ∀j:num. " +
				"        j < n ⇒ " +
				"        probe_on(K(i), ν(i), X(i, j), I(i, j), «pull»(i, j)) ∧ " +
				"        probe_argument(C(i), X(i, j), I(i, j), f(i, j))}"},
			{Name: "second", Text: "{i:D | " +
				"    ∀j:num. " +
				"        j < n ⇒ " +
				"        probe_on(K(i), ν(i), Y(i, j), I(i, j), F(i, j)) ∧ " +
				"        probe_argument(C(i), Y(i, j), I(i, j), «composite»(i, j))}"},
			{Name: "after", Text: "λG:(D → num → cone_probe(A)). λg:(D → num → (num → num) → num). λi:D. " +
				"    probe_list_attach(K(i), C(i), G(i), g(i), n)"},
			{Name: "carry", Text: "λg:(D → num → (num → num) → num). λj:num. " +
				"    probe_limit_carry(C, «identity», λi:D. g(i, j))"},
			{Name: "supplied", Text: "λE:(D → cone_context(A)). " +
				"λG:(D → num → cone_probe(A)). " +
				"λg:(D → num → (num → num) → num). " +
				"λj:num. " +
				"    probe_limit_supplied(U, K, ν, p, E, λi:D. G(i, j), «carry»(g, j))"},
			{Name: "cost", Text: "λG:(D → num → cone_probe(A)). λg:(D → num → (num → num) → num). λi:D. " +
				"    probe_list_cost(K(i), p(i), C(i), G(i), g(i), n)"},
		},
	},
		func(
			arg *Argument,
			U *Expr[Set[Set[D]]],
			K *Arrow[D, FieldOps[A]],
			ν *Arrow2[D, A, Real],
			p *Arrow2[D, SiteTensor[A, Fun[Nat, Real]], Real],
			C *Arrow[D, ConeContext[A]],
			X, Y *Arrow2[D, Nat, GroupOps[Nat]],
			I *Arrow2[D, Nat, Prod[Real, Real]],
			α *Expr[Fun3[D, Nat, Nat, Nat]],
			a *Expr[Fun3[D, Nat, Nat, Real]],
			F *Arrow2[D, Nat, ConeProbe[A]],
			f *Expr[Fun3[D, Nat, Fun[Nat, Nat], Nat]],
			n *Expr[Nat],
			system, context, data, floors Fact,
		) {
			filter := arg.Have(
				"The ultrafilter sees tensor functionals on a large set",
				"ultra_on(U) ∧ «functional» ∈ U",
				By(system, ProbeLimitSystemDef.At(U, K, ν, p)))
			laws := ultrafilter.UltraOnDef.At(U)
			included := arg.Have(
				"At each functional the group maps pull valid probes back to the source groups",
				"«data» ∩ «functional» ⊆ «first» ∧ «data» ⊆ «second»",
				BySets(probe_lattice.ProbePullOn))
			valid := arg.Have(
				"Both lists are valid on large sets",
				"«first» ∈ U ∧ «second» ∈ U",
				By(filter, data, included, laws))

			read := arg.Have(
				"Corresponding readings supply each other in every extension preserving variable indices",
				Statement{
					Binders:    "∀E:(D → cone_context(A)). ∀j:num.",
					Hypotheses: []string{"probe_limit_extension(U, K, ν, C, E, «identity»)", "j < n"},
					Conclusion: "«supplied»(E, «pull», f, j) ⇔ «supplied»(E, F, «composite», j)",
				},
				Derive(func(b *Argument) {
					E := b.FixAs[Fun[D, ConeContext[A]]]("E")
					j := b.FixAs[Nat]("j")
					given := b.Assume()
					identity := b.TermAs[Fun2[D, Nat, Nat]]("«identity»")
					target := b.Have(
						"The extension is a limit context",
						"probe_limit_context(U, K, ν, E)",
						By(filter, given, ProbeLimitExtensionTarget.At(U, K, ν, C, E, identity)))
					atIndex := b.Have(
						"Restrict the joint data to the chosen map, probe and argument",
						"«data» ⊆ {i:D | «maps»(i, j)} ∧ "+
							"«data» ⊆ {i:D | probe_on(K(i), ν(i), Y(i, j), I(i, j), F(i, j))} ∧ "+
							"«data» ⊆ {i:D | probe_argument(C(i), X(i, j), I(i, j), f(i, j))}",
						BySets(given))
					reading := b.Have(
						"The chosen data hold in the limit",
						"{i:D | «maps»(i, j)} ∈ U ∧ "+
							"probe_limit_on(U, K, ν, λi:D. Y(i, j), λi:D. I(i, j), λi:D. F(i, j)) ∧ "+
							"probe_limit_argument(U, C, λi:D. X(i, j), λi:D. I(i, j), λi:D. f(i, j))",
						Simp(Fwd(ProbeLimitOnDef), Fwd(ProbeLimitArgumentDef)),
						By(filter, data, atIndex, laws))

					source := b.TermAs[Fun[D, GroupOps[Nat]]]("λi:D. X(i, j)")
					sector := b.TermAs[Fun[D, Prod[Real, Real]]]("λi:D. I(i, j)")
					argument := b.TermAs[Fun2[D, Fun[Nat, Nat], Nat]]("λi:D. f(i, j)")
					carried := b.Have(
						"Carry the source argument to the extended context",
						"probe_limit_argument(U, E, λi:D. X(i, j), λi:D. I(i, j), «carry»(f, j))",
						By(
							filter,
							given,
							reading,
							ProbeLimitArgumentCarry.At(U, K, ν, C, E, identity, source, sector, argument)))
					floor := b.Have(
						"The floor tap stays supplied at the carried argument",
						"probe_limit_supplied(U, K, ν, p, E, «floor»(j), «carry»(f, j))",
						By(
							system,
							given,
							floors.At(j),
							ProbeLimitSupplyExtension.At(
								U, K, ν, p, C, E, identity, b.TermAs[Fun[D, ConeProbe[A]]]("«floor»(j)"), argument)))
					commute := b.Have(
						"Carrying an argument commutes with composing it with the group map",
						"«carry»(«composite», j) = λi:D. λx:(num → num). α(i, j, «carry»(f, j, i, x))",
						Simp(Fwd(ProbeLimitCarryDef)),
						Refl())
					b.Show(
						"Apply the single probe comparison to the carried argument",
						By(
							system,
							target,
							reading,
							carried,
							floor,
							commute,
							ProbeLimitPullReading.At(
								U,
								K,
								ν,
								p,
								source,
								b.TermAs[Fun[D, GroupOps[Nat]]]("λi:D. Y(i, j)"),
								sector,
								b.TermAs[Fun2[D, Nat, Nat]]("λi:D. α(i, j)"),
								b.TermAs[Fun2[D, Nat, Real]]("λi:D. a(i, j)"),
								E,
								b.TermAs[Fun[D, ConeProbe[A]]]("λi:D. F(i, j)"),
								b.TermAs[Fun2[D, Fun[Nat, Nat], Nat]]("«carry»(f, j)"))))
				}))

			pull := arg.TermAs[Fun2[D, Nat, ConeProbe[A]]]("«pull»")
			composite := arg.TermAs[Fun3[D, Nat, Fun[Nat, Nat], Nat]]("«composite»")
			fromPull := arg.Have(
				"Attaching the pullbacks supplies the original probes at composed arguments",
				"∀j:num. j < n ⇒ «supplied»(«after»(«pull», f), F, «composite», j)",
				Derive(func(b *Argument) {
					j := b.FixAs[Nat]("j")
					b.Show(
						"Read the original probe from its attached pullback",
						By(
							system,
							context,
							valid,
							b.Assume(),
							read.At(b.TermAs[Fun[D, ConeContext[A]]]("«after»(«pull», f)"), j),
							ProbeLimitListSelfSupply.At(U, K, ν, p, C, pull, f, X, I, n)))
				}))
			fromComposite := arg.Have(
				"Attaching the original probes at composed arguments supplies all pullbacks",
				"∀j:num. j < n ⇒ «supplied»(«after»(F, «composite»), «pull», f, j)",
				Derive(func(b *Argument) {
					j := b.FixAs[Nat]("j")
					b.Show(
						"Read the pullback from the attached original probe",
						By(
							system,
							context,
							valid,
							b.Assume(),
							read.At(b.TermAs[Fun[D, ConeContext[A]]]("«after»(F, «composite»)"), j),
							ProbeLimitListSelfSupply.At(U, K, ν, p, C, F, composite, Y, I, n)))
				}))
			arg.Show(
				"Mutual supply gives equal list costs in the limit",
				By(
					system,
					context,
					valid,
					fromPull,
					fromComposite,
					ProbeLimitListMutualSupplyCost.At(U, K, ν, p, C, pull, F, f, composite, X, Y, I, I, n, n)))
		}),
})}
