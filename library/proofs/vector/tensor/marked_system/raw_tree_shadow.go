package marked_system

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/topology/ultrafilter"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/probe_limit"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/term_circuit"
	"github.com/euc-ai/xugo/library/registry"
)

// TreeShadowTapped — a common tap on the literal leaves passes to the
// image of a tree shadow in a finite quotient up to the shadow's precision.
// The leaf taps give positive widths for formation and witness tempering
// at the same depth in the quotient.
var TreeShadowTapped = treeShadowTappedThm{family.Add(registry.ProofEntry{
	Name: "TreeShadowTapped",
	Key:  "prop_9c9d4bf3001d61af",
	Build: family.Theorem(Statement{
		Binders: "∀U:set(set(D)). " +
			"∀K:(D → field_ops(A)). " +
			"∀ν:(D → A → real). " +
			"∀p:(D → site_tensor(A, num → real) → real). " +
			"∀C:(D → cone_context(A)). " +
			"∀γ:(num → num → num → int). " +
			"∀d:num. " +
			"∀η s:real. " +
			"∀n:num. " +
			"∀v:(num → D → (num → num) → num → int). " +
			"∀w:(D → (num → num) → num → int). " +
			"∀h:real. " +
			"∀X:(D → group_ops(num)). " +
			"∀φ:(D → (num → int) → num). " +
			"∀μ:(D → num → num → num). " +
			"∀a:real.",
		Hypotheses: []string{
			"probe_limit_system(U, K, ν, p)",
			"probe_limit_context(U, K, ν, C)",
			"literal_shadow(U, K, ν, p, C, γ, d, leaf_sector(η, n), v, tree_term(η, s, n), w, h)",
			"«quotients» ∈ U",
			"sector_between(gate_child(η, root_sector(η), 0), " +
				"    root_sector(η), " +
				"    gate_child(η, root_sector(η), 1))",
			"∀e q:num. " +
				"    e < n ∧ q < 2 ^ e ⇒ " +
				"    sector_between(far_sector(η, suc(e), 2 * q), " +
				"        far_sector(η, e, q), " +
				"        far_sector(η, suc(e), 2 * q + 1))",
			"∀l:num. l ≤ 2 ^ n ⇒ literal_tapped(U, K, ν, p, C, d, leaf_sector(η, n, l), v(l), a)",
			"probe_limit_argument(U, C, X, λi:D. root_sector(η), literal_image(φ, w))",
			"a ≤ h",
		},
		Conclusion: "probe_limit_supplied(U, K, ν, p, C, «tap»(root_sector(η)), literal_image(φ, w))",
		Abbrev: Abbrev{
			{Name: "quotients", Text: "{i:D | literal_quotient(γ, d, X(i), φ(i), μ(i))}"},
			{Name: "tap", Text: "λJ:prod(real, real). λi:D. probe_tap(K(i), X(i), J, depth_site(a))"},
			{Name: "additive", Text: "{i:D | literal_additive(d, X(i), φ(i))}"},
			{Name: "groups", Text: "{i:D | abelian_group_on(X(i)) ∧ finite(X(i).carrier)}"},
			{Name: "good", Text: "{i:D | " +
				"    abelian_group_on(X(i)) ∧ finite(X(i).carrier) ∧ gate_biadditive(X(i), X(i), X(i), μ(i))}"},
			{Name: "leaves", Text: "{l:num | l ≤ 2 ^ n}"},
			{Name: "image", Text: "λl:num. literal_image(φ, v(l))"},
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
		η, s *Expr[Real],
		n *Expr[Nat],
		v *Arrow[Nat, Fun3[D, Fun[Nat, Nat], Nat, Int]],
		w *Expr[Fun3[D, Fun[Nat, Nat], Nat, Int]],
		h *Expr[Real],
		X *Arrow[D, GroupOps[Nat]],
		φ *Arrow2[D, Fun[Nat, Int], Nat],
		μ *Expr[Fun3[D, Nat, Nat, Nat]],
		a *Expr[Real],
		system, context, shadow, quotient, root, ordered, tapped, argument, lower Fact,
	) {
		ultra := arg.Have(
			"The system is indexed by an ultrafilter",
			"ultra_on(U)",
			By(system, probe_limit.ProbeLimitSystemDef.At(U, K, ν, p)))
		inclusions := arg.Have(
			"Each quotient gives an additive map and a biadditive gate on a finite abelian group",
			"«quotients» ⊆ «additive» ∧ «quotients» ⊆ «good» ∧ «quotients» ⊆ «groups»",
			Simp(Fwd(term_circuit.LiteralQuotientDef), Fwd(term_circuit.LiteralAdditiveDef)),
			BySets())
		large := arg.Have(
			"Each of these properties holds on a large set",
			"«additive» ∈ U ∧ «good» ∈ U ∧ «groups» ∈ U",
			By(ultra, quotient, inclusions, ultrafilter.UltraOnDef.At(U)))
		laws := arg.Conjuncts(
			large,
			"Additive maps",
			"Biadditive gates",
			"Finite abelian groups")

		leaves := arg.Unfolded(tapped, term_circuit.LiteralTappedDef)
		widths := arg.Have(
			"Each tapped leaf has positive width",
			"∀l:num. l ≤ 2 ^ n ⇒ fst(leaf_sector(η, n, l)) < snd(leaf_sector(η, n, l))",
			By(leaves))
		tree := arg.Conjuncts(
			GroupPremises(ultra, laws[1], widths, root, ordered, TreeReductionFormed.At(U, η, s, n, X, φ, μ)),
			"The reduced tree is well formed",
			"Its group is X",
			"The reduced tree has the root sector",
			"The literal tree has the root sector")
		inputs := arg.Have(
			"The reduced leaves are tempered and retain the tap at depth a",
			Statement{
				Binders:    "∀l:num.",
				Hypotheses: []string{"l ∈ «leaves»"},
				Conclusion: "probe_limit_tempered(U, K, ν, p, C, X, leaf_sector(η, n, l), «image»(l)) ∧ " +
					"probe_limit_supplied(U, K, ν, p, C, «tap»(leaf_sector(η, n, l)), «image»(l))",
			},
			Derive(func(b *Argument) {
				l := b.FixAs[Nat]("l")
				inLeaves := b.Assume()
				inRange := b.Have(
					"The index lies in the leaf range",
					"l ≤ 2 ^ n",
					BySets(inLeaves))
				leaf := b.Conjuncts(
					GroupPremises(inRange, leaves.At(l)),
					"Positive width",
					"Tap in every additive image")
				reduced := b.Conjuncts(
					GroupPremises(laws[0], leaf[1].At(X, φ)),
					"The image is an argument",
					"The image receives the tap")
				b.Show(
					"The supplied depth a itself witnesses tempering",
					Simp(Fwd(term_circuit.ProbeLimitTemperedDef)),
					By(leaf[0], laws[2], reduced[0], reduced[1]))
			}))

		sectors := arg.TermAs[Fun[Nat, Prod[Real, Real]]]("leaf_sector(η, n)")
		t := arg.TermAs[term_circuit.LiteralTerm[D]]("tree_term⟨D:D⟩(η, s, n)")
		N := arg.TermAs[Set[Nat]]("«leaves»")
		arg.Show(
			"Transfer the common tap to the shadow at the root sector",
			By(
				system,
				context,
				shadow,
				quotient,
				tree[0],
				tree[1],
				tree[2],
				tree[3],
				inputs,
				argument,
				lower,
				term_circuit.LiteralShadowTapped.At(U, K, ν, p, C, γ, d, sectors, v, t, w, h, X, φ, μ, N, a)))
	}),
})}
