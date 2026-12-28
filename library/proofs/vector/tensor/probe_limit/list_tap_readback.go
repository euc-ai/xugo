package probe_limit

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/topology/ultrafilter"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_probe"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_context"

	"github.com/euc-ai/xugo/library/registry"
)

// ProbeLimitExtensionSource — the original contexts are valid on
// every index where the extension holds.
var ProbeLimitExtensionSource = probeLimitExtensionSourceThm{family.Add(registry.ProofEntry{
	Name: "ProbeLimitExtensionSource",
	Key:  "prop_a921a9d1241e7d74",
	Build: family.Theorem(Statement{
		Binders: "∀U:set(set(D)). " +
			"∀K:(D → field_ops(A)). " +
			"∀ν:(D → A → real). " +
			"∀C E:(D → cone_context(A)). " +
			"∀u:(D → num → num).",
		Hypotheses: []string{
			"ultra_on(U)",
			"probe_limit_extension(U, K, ν, C, E, u)",
		},
		Conclusion: "probe_limit_context(U, K, ν, C)",
	}, func(
		a *Argument,
		U *Expr[Set[Set[D]]],
		K *Arrow[D, FieldOps[A]],
		ν *Arrow2[D, A, Real],
		C, E *Arrow[D, ConeContext[A]],
		u *Arrow2[D, Nat, Nat],
		ultra, extension Fact,
	) {
		laws := a.Conjuncts(
			a.Unfolded(ultra, ultrafilter.UltraOnDef),
			"The empty set is not large",
			"Large sets are closed under intersection",
			"Supersets of large sets are large",
			"The filter decides every set")
		extensions := a.Unfolded(extension, ProbeLimitExtensionDef)

		contexts := a.Have(
			"Every extension has a valid source context",
			"{i:D | cone_extension(K(i), ν(i), C(i), E(i), u(i))} ⊆ {i:D | cone_context_on(K(i), ν(i), C(i))}",
			BySets(cone_context.ConeExtensionSource))
		a.Show(
			"The source is a limit context",
			Simp(Fwd(ProbeLimitContextDef)),
			By(laws[2], extensions, contexts))

	}),
})}

// ProbeLimitExtensionTarget — the extended contexts are valid on
// every index where the extension holds.
var ProbeLimitExtensionTarget = probeLimitExtensionTargetThm{family.Add(registry.ProofEntry{
	Name: "ProbeLimitExtensionTarget",
	Key:  "prop_772eb9ac412504ee",
	Build: family.Theorem(Statement{
		Binders: "∀U:set(set(D)). " +
			"∀K:(D → field_ops(A)). " +
			"∀ν:(D → A → real). " +
			"∀C E:(D → cone_context(A)). " +
			"∀u:(D → num → num).",
		Hypotheses: []string{
			"ultra_on(U)",
			"probe_limit_extension(U, K, ν, C, E, u)",
		},
		Conclusion: "probe_limit_context(U, K, ν, E)",
	}, func(
		a *Argument,
		U *Expr[Set[Set[D]]],
		K *Arrow[D, FieldOps[A]],
		ν *Arrow2[D, A, Real],
		C, E *Arrow[D, ConeContext[A]],
		u *Arrow2[D, Nat, Nat],
		ultra, extension Fact,
	) {
		laws := a.Conjuncts(
			a.Unfolded(ultra, ultrafilter.UltraOnDef),
			"The empty set is not large",
			"Large sets are closed under intersection",
			"Supersets of large sets are large",
			"The filter decides every set")
		extensions := a.Unfolded(extension, ProbeLimitExtensionDef)

		contexts := a.Have(
			"Every extension has a valid target context",
			"{i:D | cone_extension(K(i), ν(i), C(i), E(i), u(i))} ⊆ {i:D | cone_context_on(K(i), ν(i), E(i))}",
			BySets(cone_context.ConeExtensionContext))
		a.Show(
			"The target is a limit context",
			Simp(Fwd(ProbeLimitContextDef)),
			By(laws[2], extensions, contexts))

	}),
})}

// ProbeLimitArgumentCarry — pull back assignments along an extension
// on the large set where both the extension and the argument are valid.
var ProbeLimitArgumentCarry = probeLimitArgumentCarryThm{family.Add(registry.ProofEntry{
	Name: "ProbeLimitArgumentCarry",
	Key:  "prop_a0e991a036e0aabd",
	Build: family.Theorem(Statement{
		Binders: "∀U:set(set(D)). " +
			"∀K:(D → field_ops(A)). " +
			"∀ν:(D → A → real). " +
			"∀C E:(D → cone_context(A)). " +
			"∀u:(D → num → num). " +
			"∀X:(D → group_ops(num)). " +
			"∀I:(D → prod(real, real)). " +
			"∀f:(D → (num → num) → num).",
		Hypotheses: []string{
			"ultra_on(U)",
			"probe_limit_extension(U, K, ν, C, E, u)",
			"probe_limit_argument(U, C, X, I, f)",
		},
		Conclusion: "probe_limit_argument(U, E, X, I, probe_limit_carry(C, u, f))",
	},
		func(
			a *Argument,
			U *Expr[Set[Set[D]]],
			K *Arrow[D, FieldOps[A]],
			ν *Arrow2[D, A, Real],
			C, E *Arrow[D, ConeContext[A]],
			u *Arrow2[D, Nat, Nat],
			X *Arrow[D, GroupOps[Nat]],
			I *Arrow[D, Prod[Real, Real]],
			f *Arrow2[D, Fun[Nat, Nat], Nat],
			ultra, extension, given Fact,
		) {
			laws := a.Conjuncts(
				a.Unfolded(ultra, ultrafilter.UltraOnDef),
				"The empty set is not large",
				"Large sets are closed under intersection",
				"Supersets of large sets are large",
				"The filter decides every set")
			included := a.Have(
				"Carry each valid reading along the extension",
				"{i:D | cone_extension(K(i), ν(i), C(i), E(i), u(i))} ∩ "+
					"{i:D | probe_argument(C(i), X(i), I(i), f(i))} ⊆ "+
					"{i:D | probe_argument(E(i), X(i), I(i), probe_limit_carry(C, u, f, i))}",
				Simp(Fwd(ProbeLimitCarryDef)),
				BySets(cone_probe.ProbeArgumentExtension))
			a.Show(
				"The two conditions hold together on a large set",
				Simp(Fwd(ProbeLimitArgumentDef)),
				By(
					laws[2],
					laws[1],
					a.Unfolded(extension, ProbeLimitExtensionDef),
					a.Unfolded(given, ProbeLimitArgumentDef),
					included))
		}),
})}

// ProbeLimitTapReadbackExtension — a supplied correction still permits
// readback after any extension. Pull assignments back in pairs to compare
// the fibres and carry the correction tap along the same extension.
var ProbeLimitTapReadbackExtension = probeLimitTapReadbackExtensionThm{family.Add(registry.ProofEntry{
	Name: "ProbeLimitTapReadbackExtension",
	Key:  "prop_8692e221429781fb",
	Build: family.Theorem(Statement{
		Binders: "∀U:set(set(D)). " +
			"∀K:(D → field_ops(A)). " +
			"∀ν:(D → A → real). " +
			"∀p:(D → site_tensor(A, num → real) → real). " +
			"∀C E:(D → cone_context(A)). " +
			"∀u:(D → num → num). " +
			"∀H X Y:(D → group_ops(num)). " +
			"∀I:(D → prod(real, real)). " +
			"∀d:(D → num → real). " +
			"∀W x c:(D → (num → num) → num).",
		Hypotheses: []string{
			"probe_limit_system(U, K, ν, p)",
			"probe_limit_extension(U, K, ν, C, E, u)",
			"{i:D | «common»(C, W, x, c, i)} ∈ U",
			"probe_limit_argument(U, C, H, I, W)",
			"probe_limit_argument(U, C, X, I, x)",
			"probe_limit_argument(U, C, Y, I, c)",
			"probe_limit_supplied(U, K, ν, p, C, λi:D. probe_tap(K(i), H(i), I(i), d(i)), W)",
		},
		Conclusion: "probe_limit_supplied(U, " +
			"    K, " +
			"    ν, " +
			"    p, " +
			"    E, " +
			"    λi:D. probe_tap(K(i), X(i), I(i), d(i)), " +
			"    probe_limit_carry(C, u, x)) ⇔ " +
			"probe_limit_supplied(U, " +
			"    K, " +
			"    ν, " +
			"    p, " +
			"    E, " +
			"    λi:D. probe_tap(K(i), Y(i), I(i), d(i)), " +
			"    probe_limit_carry(C, u, c))",
		Abbrev: Abbrev{
			{Name: "extends", Text: "λi:D. cone_extension(K(i), ν(i), C(i), E(i), u(i))"},
			{Name: "common", Text: "λB:(D → cone_context(A)). λV y z:(D → (num → num) → num). λi:D. " +
				"    fst(I(i)) < snd(I(i)) ∧ " +
				"    abelian_group_on(H(i)) ∧ " +
				"    finite(H(i).carrier) ∧ " +
				"    abelian_group_on(X(i)) ∧ " +
				"    finite(X(i).carrier) ∧ " +
				"    abelian_group_on(Y(i)) ∧ " +
				"    finite(Y(i).carrier) ∧ " +
				"    d(i) ∈ vec_plane ∧ " +
				"    (∀a b:(num → num). " +
				"        a ∈ cone_assignments(B(i)) ∧ b ∈ cone_assignments(B(i)) ∧ V(i, a) = V(i, b) ⇒ " +
				"        (y(i, a) = y(i, b) ⇔ z(i, a) = z(i, b)))"},
			{Name: "lifted", Text: "λi:D. " +
				"    «common»(E, " +
				"        probe_limit_carry(C, u, W), " +
				"        probe_limit_carry(C, u, x), " +
				"        probe_limit_carry(C, u, c), " +
				"        i)"},
		},
	},
		func(
			a *Argument,
			U *Expr[Set[Set[D]]],
			K *Arrow[D, FieldOps[A]],
			ν *Arrow2[D, A, Real],
			p *Arrow2[D, SiteTensor[A, Fun[Nat, Real]], Real],
			C, E *Arrow[D, ConeContext[A]],
			u *Arrow2[D, Nat, Nat],
			H, X, Y *Arrow[D, GroupOps[Nat]],
			I *Arrow[D, Prod[Real, Real]],
			d *Arrow2[D, Nat, Real],
			W, x, c *Arrow2[D, Fun[Nat, Nat], Nat],
			system, extension, common, argW, argX, argC, tapW Fact,
		) {
			filter := a.Have(
				"The system has an ultrafilter",
				"ultra_on(U)",
				By(system, ProbeLimitSystemDef.At(U, K, ν, p)))
			extensions := a.Unfolded(extension, ProbeLimitExtensionDef)
			laws := ultrafilter.UltraOnDef.At(U)
			context := a.Have(
				"The target is a limit context",
				"probe_limit_context(U, K, ν, E)",
				By(filter, extension, ProbeLimitExtensionTarget.At(U, K, ν, C, E, u)))
			pointwise := a.Have(
				"The fibre criterion pulls back to assignments in the extension",
				"∀i:D. «extends»(i) ∧ «common»(C, W, x, c, i) ⇒ «lifted»(i)",
				Derive(func(b *Argument) {
					i := b.FixAs[D]("i")
					given := b.Assume()
					b.Show(
						"Check the site data and the fibres",
						Simp(Fwd(ProbeLimitCarryDef)),
						SplitConj(
							Case(
								"The sector, groups and site are unchanged",
								By(given)),
							Case(
								"Pull back both assignments to the original context",
								Derive(func(d *Argument) {
									first := d.FixAs[Fun[Nat, Nat]]("a")
									second := d.FixAs[Fun[Nat, Nat]]("b")
									valuation := d.TermAs[Fun[A, Real]]("ν(i)")
									mapAt := d.TermAs[Fun[Nat, Nat]]("u(i)")
									d.Show(
										"On this common fibre of the correction the two equalities are equivalent",
										By(
											given,
											d.Assume(),
											cone_context.ConeExtensionPull.At(K.Apply(i), valuation, C.Apply(i), E.Apply(i), mapAt, first),
											cone_context.ConeExtensionPull.At(K.Apply(i), valuation, C.Apply(i), E.Apply(i), mapAt, second)))
								}))))
				}))
			joint := a.Have(
				"Restrict to indices with both an extension and the original criterion",
				"{i:D | «extends»(i)} ∩ {i:D | «common»(C, W, x, c, i)} ⊆ {i:D | «lifted»(i)}",
				BySets(pointwise))
			lifted := a.Have(
				"The lifted readings satisfy the criterion on a large set",
				"{i:D | «lifted»(i)} ∈ U",
				By(filter, extensions, common, joint, laws))
			correction := a.Have(
				"The correction remains an argument",
				"probe_limit_argument(U, E, H, I, probe_limit_carry(C, u, W))",
				By(filter, extension, argW, ProbeLimitArgumentCarry.At(U, K, ν, C, E, u, H, I, W)))
			first := a.Have(
				"Carry the first reading",
				"probe_limit_argument(U, E, X, I, probe_limit_carry(C, u, x))",
				By(filter, extension, argX, ProbeLimitArgumentCarry.At(U, K, ν, C, E, u, X, I, x)))
			second := a.Have(
				"Carry the second reading",
				"probe_limit_argument(U, E, Y, I, probe_limit_carry(C, u, c))",
				By(filter, extension, argC, ProbeLimitArgumentCarry.At(U, K, ν, C, E, u, Y, I, c)))
			supplied := a.Have(
				"The correction tap stays supplied",
				"probe_limit_supplied(U, "+
					"    K, "+
					"    ν, "+
					"    p, "+
					"    E, "+
					"    λi:D. probe_tap(K(i), H(i), I(i), d(i)), "+
					"    probe_limit_carry(C, u, W))",
				By(
					system,
					tapW,
					extension,
					ProbeLimitSupplyExtension.At(
						U, K, ν, p, C, E, u, a.TermAs[Fun[D, ConeProbe[A]]]("λi:D. probe_tap(K(i), H(i), I(i), d(i))"), W)))
			a.Show(
				"Read either carried tap from the other and the correction",
				By(
					system,
					context,
					lifted,
					correction,
					first,
					second,
					supplied,
					ProbeLimitTapReadback.At(
						U,
						K,
						ν,
						p,
						E,
						H,
						X,
						Y,
						I,
						d,
						a.TermAs[Fun2[D, Fun[Nat, Nat], Nat]]("probe_limit_carry(C, u, W)"),
						a.TermAs[Fun2[D, Fun[Nat, Nat], Nat]]("probe_limit_carry(C, u, x)"),
						a.TermAs[Fun2[D, Fun[Nat, Nat], Nat]]("probe_limit_carry(C, u, c)"))))
		}),
})}

// ProbeLimitListTapReadback — two lists of taps cost the same in the
// limit if at each position their readings have the same fibres once
// a supplied correction is fixed. The corrections may vary by position.
// In the context of either list, read the other one tap at a time.
var ProbeLimitListTapReadback = probeLimitListTapReadbackThm{family.Add(registry.ProofEntry{
	Name: "ProbeLimitListTapReadback",
	Key:  "prop_14aace3f60fe94ed",
	Build: family.Sections(Statement{
		Binders: "∀U:set(set(D)). " +
			"∀K:(D → field_ops(A)). " +
			"∀ν:(D → A → real). " +
			"∀p:(D → site_tensor(A, num → real) → real). " +
			"∀C:(D → cone_context(A)). " +
			"∀H X Y:(D → num → group_ops(num)). " +
			"∀I:(D → num → prod(real, real)). " +
			"∀d:(D → num → num → real). " +
			"∀W x c:(D → num → (num → num) → num). " +
			"∀n:num.",
		Hypotheses: []string{
			"probe_limit_system(U, K, ν, p)",
			"probe_limit_context(U, K, ν, C)",
			"∀j:num. j < n ⇒ «data»(j)",
		},
		Conclusion: "ultra_equal(U, «cost»(X, x), «cost»(Y, c))",
		Abbrev: Abbrev{
			{Name: "identity", Text: "λi:D. λv:num. v"},
			{Name: "common", Text: "λi:D. λj:num. " +
				"    fst(I(i, j)) < snd(I(i, j)) ∧ " +
				"    abelian_group_on(H(i, j)) ∧ " +
				"    finite(H(i, j).carrier) ∧ " +
				"    abelian_group_on(X(i, j)) ∧ " +
				"    finite(X(i, j).carrier) ∧ " +
				"    abelian_group_on(Y(i, j)) ∧ " +
				"    finite(Y(i, j).carrier) ∧ " +
				"    d(i, j) ∈ vec_plane ∧ " +
				"    (∀a b:(num → num). " +
				"        a ∈ cone_assignments(C(i)) ∧ b ∈ cone_assignments(C(i)) ∧ W(i, j, a) = W(i, j, b) ⇒ " +
				"        (x(i, j, a) = x(i, j, b) ⇔ c(i, j, a) = c(i, j, b)))"},
			{Name: "taps", Text: "λB:(D → num → group_ops(num)). λi:D. λj:num. " +
				"    probe_tap(K(i), B(i, j), I(i, j), d(i, j))"},
			{Name: "data", Text: "λj:num. " +
				"    {i:D | «common»(i, j)} ∈ U ∧ " +
				"    probe_limit_argument(U, C, λi:D. H(i, j), λi:D. I(i, j), λi:D. W(i, j)) ∧ " +
				"    probe_limit_argument(U, C, λi:D. X(i, j), λi:D. I(i, j), λi:D. x(i, j)) ∧ " +
				"    probe_limit_argument(U, C, λi:D. Y(i, j), λi:D. I(i, j), λi:D. c(i, j)) ∧ " +
				"    probe_limit_supplied(U, K, ν, p, C, λi:D. «taps»(H, i, j), λi:D. W(i, j))"},
			{Name: "valid", Text: "λB:(D → num → group_ops(num)). " +
				"λf:(D → num → (num → num) → num). " +
				"λi:D. " +
				"λj:num. " +
				"    probe_on(K(i), ν(i), B(i, j), I(i, j), «taps»(B, i, j)) ∧ " +
				"    probe_argument(C(i), B(i, j), I(i, j), f(i, j))"},
			{Name: "indices", Text: "λj:num. " +
				"    {i:D | tensor_functional(K(i), ν(i), p(i))} ∩ " +
				"    {i:D | «common»(i, j)} ∩ " +
				"    {i:D | probe_argument(C(i), X(i, j), I(i, j), x(i, j))} ∩ " +
				"    {i:D | probe_argument(C(i), Y(i, j), I(i, j), c(i, j))}"},
			{Name: "both", Text: "λi:D. λj:num. «valid»(X, x, i, j) ∧ «valid»(Y, c, i, j)"},
			{Name: "joint", Text: "{i:D | ∀j:num. j < n ⇒ «both»(i, j)}"},
			{Name: "first", Text: "{i:D | ∀j:num. j < n ⇒ «valid»(X, x, i, j)}"},
			{Name: "second", Text: "{i:D | ∀j:num. j < n ⇒ «valid»(Y, c, i, j)}"},
			{Name: "after", Text: "λB:(D → num → group_ops(num)). λf:(D → num → (num → num) → num). λi:D. " +
				"    probe_list_attach(K(i), C(i), «taps»(B, i), f(i), n)"},
			{Name: "supplied", Text: "λE:(D → cone_context(A)). " +
				"λB:(D → num → group_ops(num)). " +
				"λf:(D → num → (num → num) → num). " +
				"λj:num. " +
				"    probe_limit_supplied(U, " +
				"        K, " +
				"        ν, " +
				"        p, " +
				"        E, " +
				"        λi:D. «taps»(B, i, j), " +
				"        probe_limit_carry(C, «identity», λi:D. f(i, j)))"},
			{Name: "cost", Text: "λB:(D → num → group_ops(num)). λf:(D → num → (num → num) → num). λi:D. " +
				"    probe_list_cost(K(i), p(i), C(i), «taps»(B, i), f(i), n)"},
		},
	},
		func(ctx *Script, headline string) *GoalStackNode {
			simultaneous := ctx.Lemma(Statement{
				Binders: "∀U:set(set(D)). ∀n:num. ∀P:(D → num → bool).",
				Hypotheses: []string{
					"ultra_on(U)",
					"∀j:num. j < n ⇒ {i:D | P(i, j)} ∈ U",
				},
				Conclusion: "{i:D | ∀j:num. j < n ⇒ P(i, j)} ∈ U",
			},
				func(a *Argument, U *Expr[Set[Set[D]]], n *Expr[Nat], P *Arrow2[D, Nat, Bool], filter, each Fact) {
					a.Show(
						"Intersect the large sets over the finite index segment",
						BySets(
							filter,
							each,
							num_segment.FiniteBelowStrict.At(n),
							ultrafilter.UltraFiniteMeet.At(
								U, a.TermAs[Set[Nat]]("{j:num | j < n}"), a.TermAs[Fun2[Nat, D, Bool]]("λj:num. {i:D | P(i, j)}"))))
				})
			return ctx.Theorem(headline,
				func(
					a *Argument,
					U *Expr[Set[Set[D]]],
					K *Arrow[D, FieldOps[A]],
					ν *Arrow2[D, A, Real],
					p *Arrow2[D, SiteTensor[A, Fun[Nat, Real]], Real],
					C *Arrow[D, ConeContext[A]],
					H, X, Y *Arrow2[D, Nat, GroupOps[Nat]],
					I *Arrow2[D, Nat, Prod[Real, Real]],
					d *Expr[Fun3[D, Nat, Nat, Real]],
					W, x, c *Expr[Fun3[D, Nat, Fun[Nat, Nat], Nat]],
					n *Expr[Nat],
					system, context, data Fact,
				) {
					filter := a.Have(
						"The limit is taken along an ultrafilter",
						"ultra_on(U)",
						By(system, ProbeLimitSystemDef.At(U, K, ν, p)))
					laws := ultrafilter.UltraOnDef.At(U)
					each := a.Have(
						"At each position both taps and their arguments are valid on a large set",
						"∀j:num. j < n ⇒ {i:D | «both»(i, j)} ∈ U",
						Derive(func(b *Argument) {
							j := b.FixAs[Nat]("j")
							given := b.Simplified(GroupPremises(b.Assume(), data.At(j)), Fwd(ProbeLimitArgumentDef))
							large := b.Have(
								"Intersect the conditions on the groups, site, arguments and functional",
								"«indices»(j) ∈ U",
								By(b.Unfolded(system, ProbeLimitSystemDef), given, laws))
							included := b.Have(
								"The common sector and site admit both taps",
								"«indices»(j) ⊆ {i:D | «both»(i, j)}",
								BySets(cone_probe.ProbeTapOn))
							b.Show(
								"Enlarge this intersection",
								By(filter, large, included, laws))
						}))
					joint := a.Have(
						"Use the same indices for the whole list",
						"«joint» ∈ U",
						By(filter, each, At(simultaneous, U, n, a.TermAs[Fun2[D, Nat, Bool]]("«both»"))))
					separate := a.Have(
						"Restrict the simultaneous condition to each list",
						"«joint» ⊆ «first» ∧ «joint» ⊆ «second»",
						BySets())
					valid := a.Have(
						"Both lists are valid",
						"«first» ∈ U ∧ «second» ∈ U",
						By(filter, joint, separate, laws))
					read := a.Have(
						"In every extension preserving the old variable indices, the corresponding taps supply each other",
						Statement{
							Binders:    "∀E:(D → cone_context(A)). ∀j:num.",
							Hypotheses: []string{"probe_limit_extension(U, K, ν, C, E, «identity»)", "j < n"},
							Conclusion: "«supplied»(E, X, x, j) ⇔ «supplied»(E, Y, c, j)",
						},
						Derive(func(b *Argument) {
							E := b.FixAs[Fun[D, ConeContext[A]]]("E")
							j := b.FixAs[Nat]("j")
							b.Show(
								"Carry the correction and the fibre criterion into this extension",
								By(
									system,
									b.Assume(),
									data.At(j),
									At(ProbeLimitTapReadbackExtension, U, K, ν, p, C, E, b.TermAs[Fun2[D, Nat, Nat]]("«identity»"),
										b.TermAs[Fun[D, GroupOps[Nat]]]("λi:D. H(i, j)"),
										b.TermAs[Fun[D, GroupOps[Nat]]]("λi:D. X(i, j)"),
										b.TermAs[Fun[D, GroupOps[Nat]]]("λi:D. Y(i, j)"),
										b.TermAs[Fun[D, Prod[Real, Real]]]("λi:D. I(i, j)"),
										b.TermAs[Fun2[D, Nat, Real]]("λi:D. d(i, j)"),
										b.TermAs[Fun2[D, Fun[Nat, Nat], Nat]]("λi:D. W(i, j)"),
										b.TermAs[Fun2[D, Fun[Nat, Nat], Nat]]("λi:D. x(i, j)"),
										b.TermAs[Fun2[D, Fun[Nat, Nat], Nat]]("λi:D. c(i, j)"))))
						}))
					F := a.TermAs[Fun2[D, Nat, ConeProbe[A]]]("«taps»(X)")
					G := a.TermAs[Fun2[D, Nat, ConeProbe[A]]]("«taps»(Y)")
					fromFirst := a.Have(
						"Attaching the first list supplies every tap of the second",
						"∀j:num. j < n ⇒ «supplied»(«after»(X, x), Y, c, j)",
						Derive(func(b *Argument) {
							j := b.FixAs[Nat]("j")
							index := b.Assume()
							original := b.Have(
								"The attached list supplies its own readings",
								"probe_limit_extension(U, K, ν, C, «after»(X, x), «identity») ∧ "+
									"(∀k:num. k < n ⇒ «supplied»(«after»(X, x), X, x, k))",
								By(system, context, valid, At(ProbeLimitListSelfSupply, U, K, ν, p, C, F, x, X, I, n)))
							b.Show(
								"Read the second tap from the first at this position",
								By(index, original, read.At(b.TermAs[Fun[D, ConeContext[A]]]("«after»(X, x)"), j)))
						}))
					fromSecond := a.Have(
						"Attaching the second list supplies every tap of the first",
						"∀j:num. j < n ⇒ «supplied»(«after»(Y, c), X, x, j)",
						Derive(func(b *Argument) {
							j := b.FixAs[Nat]("j")
							index := b.Assume()
							original := b.Have(
								"All second readings are now supplied",
								"probe_limit_extension(U, K, ν, C, «after»(Y, c), «identity») ∧ "+
									"(∀k:num. k < n ⇒ «supplied»(«after»(Y, c), Y, c, k))",
								By(system, context, valid, At(ProbeLimitListSelfSupply, U, K, ν, p, C, G, c, Y, I, n)))
							b.Show(
								"Read the first tap from the second at this position",
								By(index, original, read.At(b.TermAs[Fun[D, ConeContext[A]]]("«after»(Y, c)"), j)))
						}))
					a.Show(
						"Mutual supply gives equal list costs in the limit",
						By(
							system,
							context,
							valid,
							fromFirst,
							fromSecond,
							ProbeLimitListMutualSupplyCost.At(U, K, ν, p, C, F, G, x, c, X, Y, I, I, n, n)))
				})
		}),
})}
