// Integration of forms over smooth simplices. The integral over a smooth
// simplex does not depend on the smooth extension it is read through
// (SimplexIntegralExtension); the integral of an exterior derivative over a
// simplex is the alternating sum of the integrals over its faces
// (SimplexStokes), so integration is a cochain map from the de Rham complex to
// the smooth singular cochains (IntegrationCochain), natural for smooth maps
// (IntegrationNaturality).
//
// On an open submanifold, integrating the restriction of a form to it is
// restricting the form's integration cochain to the smooth simplices inside it
// (IntegrationRestriction), and for open sets U ⊆ V the same holds with the
// open submanifold V's integration cochain in place of the manifold's
// (NestedIntegrationRestriction); integration on an open submanifold is a
// cochain map into the cochains of those simplices
// (OpenSubmanifoldIntegrationCochain); on the open submanifold that is the
// whole space it is the manifold's (WholeOpenSubmanifold); and on a function,
// read as a 0-form, it is the function's value at the vertex of each smooth
// 0-simplex (FunctionFormIntegral).

package smooth_singular

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/chain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/cochain_complex"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/manifold/de_rham"
	"github.com/euc-ai/xugo/library/proofs/manifold/differential_form"
	"github.com/euc-ai/xugo/library/proofs/manifold/smooth_manifold"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/simplicial/simplicial_set"
	"github.com/euc-ai/xugo/library/proofs/simplicial/singular_cohomology"
	"github.com/euc-ai/xugo/library/proofs/simplicial/singular_set"
	"github.com/euc-ai/xugo/library/proofs/topology/continuous"
	"github.com/euc-ai/xugo/library/proofs/topology/topological_space"
	"github.com/euc-ai/xugo/library/proofs/vector/euclidean_simplex"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_integral"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_space"
	"github.com/euc-ai/xugo/library/registry"
)

var SimplexIntegralExtension = simplexIntegralExtensionThm{family.Add(registry.ProofEntry{
	Name: "SimplexIntegralExtension",
	Key:  "prop_8cc8d940a5ab10c4",
	Deps: []registry.EntryLike{simplexIntegralDef},
	Build: family.Card(
		Statement{
			Binders: "∀n:num. " +
				"∀T:set(set(A)). " +
				"∀𝒜:set(prod(set(A), A → num → real)). " +
				"∀k:num. " +
				"∀σ:((num → real) → A). " +
				"∀e:prod(set(num → real), (num → real) → A). " +
				"∀ω:(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real).",
			Hypotheses: []string{
				"smooth_manifold⟨n⟩(T, 𝒜)",
				"σ ∈ smooth_singular_simplices⟨n⟩(T, 𝒜, k)",
				"smooth_simplex_extension⟨n⟩(T, 𝒜, k, σ, e)",
				"manifold_form_on⟨n⟩(T, 𝒜, k, ω)",
			},
			Conclusion: "smooth_simplex_integral⟨n⟩(T, 𝒜, k, ω, σ) = " +
				"vec_integral⟨k⟩(λx:(num → real). " +
				"        COND(vec⟨k⟩(x) ∧ simplex_affine_coordinates(k, x) ∈ euclidean_simplex(k), " +
				"            manifold_form_pullback⟨k + 1, n⟩(subtopology(euclidean_topology(k + 1), fst(e)), " +
				"                euclidean_atlas(fst(e)), " +
				"                T, " +
				"                𝒜, " +
				"                k, " +
				"                snd(e), " +
				"                ω)((fst(e), identity_map), " +
				"                simplex_affine_coordinates(k, x), " +
				"                (λi:num. λj:num. COND(j < k, COND(i = 0, -&1, COND(i = j + 1, &1, &0)), &0))), " +
				"            &0))",
		},
		"Two smooth extensions agree on the affine simplex interior, hence their tangential derivatives "+
			"agree there. Continuity extends the pullback equality to the faces; degree zero is evaluation."),
})}

var SimplexStokes = simplexStokesThm{family.Add(registry.ProofEntry{
	Name: "SimplexStokes",
	Key:  "prop_26377f0abd4af77b",
	Deps: []registry.EntryLike{
		SimplexIntegralExtension,
		differential_form.PullbackExteriorDerivative,
	},
	Reading: "This is Stokes for Euclidean simplices, not the no-boundary manifold Stokes theorem. " +
		"The simplex is closed and has corners, but its extension is smooth on an open neighbourhood.",
	Build: family.Card(
		Statement{
			Binders: "∀n:num. " +
				"∀T:set(set(A)). " +
				"∀𝒜:set(prod(set(A), A → num → real)). " +
				"∀k:num. " +
				"∀σ:((num → real) → A). " +
				"∀ω:(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real).",
			Hypotheses: []string{
				"smooth_manifold⟨n⟩(T, 𝒜)",
				"σ ∈ smooth_singular_simplices⟨n⟩(T, 𝒜, k + 1)",
				"manifold_form_on⟨n⟩(T, 𝒜, k, ω)",
			},
			Conclusion: "smooth_simplex_integral⟨n⟩(T, " +
				"    𝒜, " +
				"    k + 1, " +
				"    manifold_exterior_derivative⟨n⟩(T, 𝒜, k, ω), " +
				"    σ) = " +
				"real_sum({i:num | i ≤ k + 1}, " +
				"    λi:num. " +
				"        (-&1)^i * " +
				"        smooth_simplex_integral⟨n⟩(T, 𝒜, k, ω, smooth_singular_set⟨n⟩(T, 𝒜).d(k + 1, i, σ)))",
		},
		"Pull back to an extension neighbourhood and use coordinate fundamental "+
			"theorems on the reduced affine simplex. The induced boundary orientation "+
			"is the alternating coface sign, including the edge endpoint case."),
})}

var IntegrationCochain = integrationCochainThm{family.Add(registry.ProofEntry{
	Name: "IntegrationCochain",
	Key:  "prop_51cc2e45a2e832fb",
	Deps: []registry.EntryLike{SimplexStokes, singular_cohomology.CochainComplex},
	Build: family.Card(
		Statement{
			Binders:    "∀n:num. ∀T:set(set(A)). ∀𝒜:set(prod(set(A), A → num → real)).",
			Hypotheses: []string{"smooth_manifold⟨n⟩(T, 𝒜)"},
			Conclusion: "cochain_map(real_ring, " +
				"    de_rham_complex⟨n⟩(T, 𝒜), " +
				"    singular_cochain_complex_of(smooth_singular_set⟨n⟩(T, 𝒜)), " +
				"    de_rham_integration_cochain⟨n⟩(T, 𝒜))",
		},
		"Linearity of integration gives degreewise linearity and simplex Stokes is exactly "+
			"the coboundary identity. The cochain is normalized to zero on nonsmooth simplices."),
})}

var IntegrationNaturality = integrationNaturalityThm{family.Add(registry.ProofEntry{
	Name: "IntegrationNaturality",
	Key:  "prop_33259f4702a2fc88",
	Deps: []registry.EntryLike{
		SimplexIntegralExtension,
		SmoothSingularMap,
		differential_form.PullbackCompose,
	},
	Build: family.Card(
		Statement{
			Binders: "∀n:num. " +
				"∀T:set(set(A)). " +
				"∀𝒜:set(prod(set(A), A → num → real)). " +
				"∀m:num. " +
				"∀S:set(set(B)). " +
				"∀ℬ:set(prod(set(B), B → num → real)). " +
				"∀f:(A → B). " +
				"∀k:num. " +
				"∀ω:(prod(set(B), B → num → real) → (num → real) → (num → num → real) → real).",
			Hypotheses: []string{"smooth_manifold_map⟨n, m⟩(T, 𝒜, S, ℬ, f)", "manifold_form_on⟨m⟩(S, ℬ, k, ω)"},
			Conclusion: "de_rham_integration_cochain⟨n⟩(T, " +
				"    𝒜, " +
				"    k, " +
				"    manifold_form_pullback⟨n, m⟩(T, 𝒜, S, ℬ, k, f, ω)) = " +
				"singular_cochain_pullback_of(smooth_singular_set⟨n⟩(T, 𝒜), " +
				"    f, " +
				"    k, " +
				"    de_rham_integration_cochain⟨m⟩(S, ℬ, k, ω))",
		},
		"Use the composed smooth simplex extension and functoriality of differential "+
			"- form pullback. Both sides vanish on simplices outside the source carrier."),
})}

// IntegrationRestriction — integrating the restriction of a k-form to an open
// set U, on the open submanifold U, is restricting its integration cochain to
// the smooth simplices inside U: restriction is pullback along the inclusion
// of U, integration is natural for that smooth map, the smooth simplices of U
// are those of the manifold inside U, and the inclusion moves none of them.
var IntegrationRestriction = integrationRestrictionThm{family.Add(registry.ProofEntry{
	Name: "IntegrationRestriction",
	Key:  "prop_98a6b132911d3286",
	Build: family.Theorem(Statement{
		Binders: "∀n k:num. " +
			"∀T:set(set(A)). " +
			"∀𝒜:set(prod(set(A), A → num → real)). " +
			"∀U:set(A). " +
			"∀ω:(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real).",
		Hypotheses: []string{
			"manifold_form_on⟨n⟩(T, 𝒜, k, ω)",
			"U ∈ T",
		},
		Conclusion: "de_rham_integration_cochain⟨n⟩(subtopology(T, U), " +
			"    open_submanifold_atlas⟨n⟩(T, 𝒜, U), " +
			"    k, " +
			"    manifold_form_restrict⟨n⟩(T, 𝒜, U, ω)) = " +
			"singular_cochain_restriction(singular_restricted_set(smooth_singular_set⟨n⟩(T, 𝒜), U), " +
			"    k, " +
			"    de_rham_integration_cochain⟨n⟩(T, 𝒜, k, ω))",
	}, func(
		a *Argument,
		n, k *Expr[Nat],
		T *Expr[Set[Set[A]]],
		𝒜 *Expr[atlas],
		U *Expr[Set[A]],
		ω *Expr[Fun3[Prod[Set[A], Fun2[A, Nat, Real]], Fun[Nat, Real], Fun2[Nat, Nat, Real], Real]],
		form, uOpen Fact,
	) {
		manifold := a.Have(
			"ω is a form on a smooth manifold",
			"smooth_manifold⟨n⟩(T, 𝒜)",
			By(form, differential_form.FormOnDef))
		inclusion := a.Have(
			"the inclusion of the open submanifold U is smooth",
			"smooth_manifold_map⟨n, n⟩(subtopology(T, U), "+
				"    open_submanifold_atlas⟨n⟩(T, 𝒜, U), "+
				"    T, "+
				"    𝒜, "+
				"    identity_map)",
			By(manifold, uOpen, smooth_manifold.SmoothOpenInclusion))
		subspace := a.TermAs[Set[Set[A]]]("subtopology(T, U)")
		subAtlas := a.TermAs[atlas]("open_submanifold_atlas⟨n⟩(T, 𝒜, U)")
		id := a.TermAs[Fun[A, A]]("identity_map")
		fixed := a.Have(
			"the inclusion moves no smooth simplex",
			Statement{
				Binders: "∀σ:((num → real) → A).",
				Hypotheses: []string{
					"σ ∈ smooth_singular_simplices⟨n⟩(T, 𝒜, k)",
				},
				Conclusion: "singular_map(identity_map, k, σ) = σ",
			},
			Derive(func(b *Argument) {
				σ := b.FixAs[simplexMap]("σ")
				singular := b.Conjuncts(
					b.Simplified(b.Assume(), Fwd(simplicesDef)),
					"σ is a singular simplex",
					"σ extends smoothly")[0]
				b.Show(
					"the identity fixes a singular simplex",
					By(singular, singular_set.SingularMapIdentity.At(T, k, σ)))
			}))
		a.Show(
			"so integrating the restricted form over a smooth simplex inside U integrates ω over it",
			CalcEq(
				Leg(
					a.Term("singular_cochain_pullback_of( "+
						"    smooth_singular_set⟨n⟩(subtopology(T, U), open_submanifold_atlas⟨n⟩(T, 𝒜, U)), "+
						"    identity_map, "+
						"    k, "+
						"    de_rham_integration_cochain⟨n⟩(T, 𝒜, k, ω))"),
					"restriction to U is pullback along the inclusion, and integration is natural for it",
					By(
						form,
						uOpen,
						inclusion,
						differential_form.PullbackOpenInclusion.At(n, k, T, 𝒜, U, ω),
						IntegrationNaturality.At(n, subspace, subAtlas, n, T, 𝒜, id, k, ω))),
				Leg(
					a.Term(
						"singular_cochain_pullback_of(singular_restricted_set(smooth_singular_set⟨n⟩(T, 𝒜), U), "+
							"    identity_map, "+
							"    k, "+
							"    de_rham_integration_cochain⟨n⟩(T, 𝒜, k, ω))"),
					"the smooth simplices of U are those of the manifold inside U",
					By(manifold, uOpen, OpenSubmanifoldSingularSet.At(n, T, 𝒜, U))),
				FinalLeg(
					"on a smooth simplex inside U, which the inclusion does not "+
						"move, the pullback is the value; elsewhere both are zero",
					Funext(),
					Simp(
						Fwd(singular_cohomology.PullbackOfDef),
						Fwd(singular_cohomology.RestrictionDef),
						Fwd(singular_set.RestrictedSetDef),
						Fwd(functions.NormalizeOnDef)),
					By(fixed))))
	}),
})}

// NestedIntegrationRestriction — for open sets U ⊆ V of a smooth manifold and a
// k-form ω on the open submanifold V, integrating the restriction of ω to U, on
// the open submanifold U, is restricting V's integration cochain of ω to the
// smooth simplices inside U: it is IntegrationRestriction on the open
// submanifold V, whose open submanifold U is the manifold's
// (smooth_manifold.NestedOpenSubmanifold), whose restriction of ω to U is the
// manifold's, and whose smooth simplices are the manifold's inside V, of which
// those inside U are the manifold's inside U.
var NestedIntegrationRestriction = nestedIntegrationRestrictionThm{family.Add(registry.ProofEntry{
	Name: "NestedIntegrationRestriction",
	Key:  "prop_1b055719fb1de282",
	Build: family.Theorem(Statement{
		Binders: "∀n k:num. " +
			"∀T:set(set(A)). " +
			"∀𝒜:set(prod(set(A), A → num → real)). " +
			"∀U V:set(A). " +
			"∀ω:(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real).",
		Hypotheses: []string{
			"smooth_manifold⟨n⟩(T, 𝒜)",
			"U ∈ T",
			"V ∈ T",
			"U ⊆ V",
			"manifold_form_on⟨n⟩(subtopology(T, V), open_submanifold_atlas⟨n⟩(T, 𝒜, V), k, ω)",
		},
		Conclusion: "de_rham_integration_cochain⟨n⟩(subtopology(T, U), " +
			"    open_submanifold_atlas⟨n⟩(T, 𝒜, U), " +
			"    k, " +
			"    manifold_form_restrict⟨n⟩(T, 𝒜, U, ω)) = " +
			"singular_cochain_restriction(singular_restricted_set(smooth_singular_set⟨n⟩(T, 𝒜), U), " +
			"    k, " +
			"    de_rham_integration_cochain⟨n⟩(subtopology(T, V), open_submanifold_atlas⟨n⟩(T, 𝒜, V), k, ω))",
	}, func(
		a *Argument,
		n, k *Expr[Nat],
		T *Expr[Set[Set[A]]],
		𝒜 *Expr[atlas],
		U, V *Expr[Set[A]],
		ω *Expr[Fun3[Prod[Set[A], Fun2[A, Nat, Real]], Fun[Nat, Real], Fun2[Nat, Nat, Real], Real]],
		manifold, uOpen, vOpen, inside, form Fact,
	) {
		subOpen := a.Have(
			"U is open in the open submanifold V",
			"U ∈ subtopology(T, V)",
			By(
				manifold,
				smooth_manifold.ManifoldDef,
				vOpen,
				uOpen,
				inside,
				topological_space.OpenInOpenSubtopology.At(T, V, U)))
		nested := a.Conjuncts(
			GroupPremises(manifold, vOpen, inside, smooth_manifold.NestedOpenSubmanifold.At(n, T, 𝒜, U, V)),
			"the subspace U of V is the subspace U",
			"the charts of V inside U are those of the manifold inside U")
		restriction := a.Have(
			"restricting ω to U on the manifold is restricting it on the open submanifold V",
			"manifold_form_restrict⟨n⟩(T, 𝒜, U, ω) = "+
				"manifold_form_restrict⟨n⟩(subtopology(T, V), open_submanifold_atlas⟨n⟩(T, 𝒜, V), U, ω)",
			By(nested[1], differential_form.RestrictDef))
		twice := a.Have(
			"the smooth simplices inside V that lie inside U are those inside U",
			"singular_restricted_set(singular_restricted_set(smooth_singular_set⟨n⟩(T, 𝒜), V), U) = "+
				"singular_restricted_set(smooth_singular_set⟨n⟩(T, 𝒜), U)",
			Simp(Fwd(singular_set.RestrictedSetDef), Fwd(simplicial_set.SimplicialOpsData.Inj)),
			Funext(),
			BySets(inside))
		a.Show(
			"so the integral of ω restricted to U, on the open submanifold U of "+
				"V, is V's integral of ω restricted to its smooth simplices inside U",
			By(
				restriction,
				a.Simplified(
					GroupPremises(
						form,
						subOpen,
						IntegrationRestriction.At(
							n,
							k,
							a.TermAs[Set[Set[A]]]("subtopology(T, V)"),
							a.TermAs[atlas]("open_submanifold_atlas⟨n⟩(T, 𝒜, V)"),
							U,
							ω)),
					Fwd(nested[0]),
					Fwd(nested[1]),
					Fwd(GroupPremises(manifold, vOpen, OpenSubmanifoldSingularSet)),
					Fwd(twice))))
	}),
})}

// OpenSubmanifoldIntegrationCochain — integration on an open submanifold W is
// a cochain map from its de Rham complex into the cochains of the manifold's
// smooth simplices inside W: W is a smooth manifold, on which integration is
// a cochain map into its smooth cochains, and its smooth simplices are those
// of the manifold inside W.
var OpenSubmanifoldIntegrationCochain = openSubmanifoldIntegrationCochainThm{family.Add(registry.ProofEntry{
	Name: "OpenSubmanifoldIntegrationCochain",
	Key:  "prop_b2eccb42dd741c24",
	Build: family.Theorem(Statement{
		Binders:    "∀n:num. ∀T:set(set(A)). ∀𝒜:set(prod(set(A), A → num → real)). ∀W:set(A).",
		Hypotheses: []string{"smooth_manifold⟨n⟩(T, 𝒜)", "W ∈ T"},
		Conclusion: "cochain_map(real_ring, " +
			"    de_rham_complex⟨n⟩(subtopology(T, W), open_submanifold_atlas⟨n⟩(T, 𝒜, W)), " +
			"    singular_cochain_complex_of(singular_restricted_set(smooth_singular_set⟨n⟩(T, 𝒜), W)), " +
			"    λj:num. " +
			"        de_rham_integration_cochain⟨n⟩(subtopology(T, W), open_submanifold_atlas⟨n⟩(T, 𝒜, W), j))",
	}, func(
		a *Argument,
		n *Expr[Nat],
		T *Expr[Set[Set[A]]],
		𝒜 *Expr[atlas],
		W *Expr[Set[A]],
		manifold, open Fact,
	) {
		a.Show(
			"integration on the smooth manifold W is a cochain map into its "+
				"smooth cochains, and its smooth simplices are the manifold's inside W",
			By(
				manifold,
				open,
				smooth_manifold.OpenSubmanifold.At(n, T, 𝒜, W),
				OpenSubmanifoldSingularSet.At(n, T, 𝒜, W),
				IntegrationCochain.At(
					n,
					a.TermAs[Set[Set[A]]]("subtopology(T, W)"),
					a.TermAs[atlas]("open_submanifold_atlas⟨n⟩(T, 𝒜, W)"))))
	}),
})}

// WholeOpenSubmanifold — the open submanifold of a smooth manifold on the
// whole space has the manifold's smooth singular set, and in each degree
// integrates each form of the manifold to the manifold's cochain and each de
// Rham class to the manifold's integration class. Its smooth simplices are the
// manifold's inside ⋃T (OpenSubmanifoldSingularSet), which are all of them,
// every simplex of T lying in ⋃T. Integrating on the open submanifold ⋃T is
// IntegrationRestriction at U = ⋃T: restricting a form to ⋃T keeps it
// (RestrictionWhole), and restricting its integration cochain to the smooth
// simplices keeps the cochain, which vanishes off them. Two integrations that
// agree on the forms induce one map on the cohomology of the de Rham complex.
var WholeOpenSubmanifold = wholeOpenSubmanifoldThm{family.Add(registry.ProofEntry{
	Name: "WholeOpenSubmanifold",
	Key:  "prop_584be37519eac94a",
	Build: family.Theorem(Statement{
		Binders:    "∀n:num. ∀T:set(set(A)). ∀𝒜:set(prod(set(A), A → num → real)).",
		Hypotheses: []string{"smooth_manifold⟨n⟩(T, 𝒜)"},
		Conclusion: "smooth_singular_set⟨n⟩(subtopology(T, ⋃T), «wholeAtlas») = " +
			"smooth_singular_set⟨n⟩(T, 𝒜) ∧ " +
			"(∀k:num. " +
			"    (∀ω:(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real). " +
			"        manifold_form_on⟨n⟩(T, 𝒜, k, ω) ⇒ " +
			"        de_rham_integration_cochain⟨n⟩(subtopology(T, ⋃T), «wholeAtlas», k, ω) = " +
			"        de_rham_integration_cochain⟨n⟩(T, 𝒜, k, ω)) ∧ " +
			"    (∀c:set(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real). " +
			"        c ∈ de_rham_cohomology_module⟨n⟩(T, 𝒜, k).carrier ⇒ " +
			"        de_rham_integration_class⟨n⟩(subtopology(T, ⋃T), «wholeAtlas», k, c) = " +
			"        de_rham_integration_class⟨n⟩(T, 𝒜, k, c)))",
		Abbrev: Abbrev{
			{Name: "wholeAtlas", Text: "open_submanifold_atlas⟨n⟩(T, 𝒜, ⋃T)"},
		},
	}, func(
		a *Argument,
		n *Expr[Nat],
		T *Expr[Set[Set[A]]],
		𝒜 *Expr[atlas],
		manifold Fact,
	) {
		type form = Fun3[Prod[Set[A], Fun2[A, Nat, Real]], Fun[Nat, Real], Fun2[Nat, Nat, Real], Real]
		type cochain = Fun[simplexMap, Real]
		whole := a.TermAs[Set[A]]("⋃T")
		unionOpen := a.Have(
			"the whole space is open",
			"⋃T ∈ T",
			By(manifold, smooth_manifold.ManifoldDef, topological_space.SpaceOpen.At(T)))
		wholeRestricted := a.Have(
			"a smooth simplex is a singular one, so restricting "+
				"the smooth singular set to the whole space keeps it",
			"singular_restricted_set(smooth_singular_set⟨n⟩(T, 𝒜), ⋃T) = smooth_singular_set⟨n⟩(T, 𝒜)",
			By(
				SmoothSimplexSingular,
				singular_cohomology.RestrictedSetWhole.At(
					T,
					a.TermAs[simplicial_set.SimplicialOps[simplexMap]]("smooth_singular_set⟨n⟩(T, 𝒜)"))))
		sameSet := a.Have(
			"and the open submanifold on ⋃T, which restricts the smooth singular set to ⋃T, has the manifold's",
			"smooth_singular_set⟨n⟩(subtopology(T, ⋃T), «wholeAtlas») = smooth_singular_set⟨n⟩(T, 𝒜)",
			By(manifold, unionOpen, wholeRestricted, OpenSubmanifoldSingularSet.At(n, T, 𝒜, whole)))
		cochains := a.Have(
			"the open submanifold integrates each form of the manifold as the manifold does",
			Statement{
				Binders:    "∀k:num. ∀ω:(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real).",
				Hypotheses: []string{"manifold_form_on⟨n⟩(T, 𝒜, k, ω)"},
				Conclusion: "de_rham_integration_cochain⟨n⟩(subtopology(T, ⋃T), «wholeAtlas», k, ω) = " +
					"de_rham_integration_cochain⟨n⟩(T, 𝒜, k, ω)",
			},
			Derive(func(b *Argument) {
				k := b.FixAs[Nat]("k")
				ω := b.FixAs[form]("ω")
				onManifold := b.Assume()
				supported := b.Have(
					"the integration cochain of ω vanishes off the "+
						"smooth simplices, so restricting it to them keeps it",
					"singular_cochain_restriction(smooth_singular_set⟨n⟩(T, 𝒜), "+
						"    k, "+
						"    de_rham_integration_cochain⟨n⟩(T, 𝒜, k, ω)) = "+
						"de_rham_integration_cochain⟨n⟩(T, 𝒜, k, ω)",
					Simp(
						Fwd(singular_cohomology.RestrictionDef),
						Fwd(SingularSetDef),
						Fwd(IntegrationDef),
						Fwd(simplexIntegralDef),
						Fwd(functions.NormalizeOnDef)),
					Basic())
				b.Show(
					"ω restricted to ⋃T is ω, and integrating on ⋃T restricts the integration "+
						"cochain to the smooth simplices inside ⋃T, which are all of them",
					By(
						Normalized,
						onManifold,
						unionOpen,
						differential_form.RestrictionWhole.At(n, k, T, 𝒜, ω),
						wholeRestricted,
						supported,
						IntegrationRestriction.At(n, k, T, 𝒜, whole, ω)))
			}))
		complex := a.Have(
			"the de Rham complex is a cochain complex",
			"cochain_complex(real_ring, de_rham_complex⟨n⟩(T, 𝒜))",
			By(manifold, de_rham.Complex.At(n, T, 𝒜)))
		classes := a.Have(
			"so its integration class of a de Rham class is the manifold's",
			Statement{
				Binders: "∀k:num. " +
					"∀c:set(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real).",
				Hypotheses: []string{"c ∈ de_rham_cohomology_module⟨n⟩(T, 𝒜, k).carrier"},
				Conclusion: "de_rham_integration_class⟨n⟩(subtopology(T, ⋃T), «wholeAtlas», k, c) = " +
					"de_rham_integration_class⟨n⟩(T, 𝒜, k, c)",
			},
			Derive(func(b *Argument) {
				k := b.FixAs[Nat]("k")
				c := b.FixAs[Set[form]]("c")
				inModule := b.Assume()
				isClass := b.Have(
					"c is a class of the de Rham complex",
					"c ∈ cohomology(de_rham_complex⟨n⟩(T, 𝒜), k)",
					By(
						inModule,
						de_rham.CohomologyModuleDef.At(n, T, 𝒜, k),
						cochain_complex.CohomologyClassCarrier.At(
							b.TermAs[chain_complex.ComplexOps[Real, form]]("de_rham_complex⟨n⟩(T, 𝒜)"), k)))
				b.Show(
					"the two integrations agree on the forms, the terms "+
						"of the complex, so induce one map on its cohomology",
					By(
						sameSet,
						cochains,
						de_rham.ComplexDef,
						isClass,
						IntegrationClassDef,
						cochain_complex.CohomologyMapCongruence.Read(complex).At(
							b.TermAs[chain_complex.ComplexOps[Real, cochain]](
								"singular_cochain_complex_of(smooth_singular_set⟨n⟩(T, 𝒜))"),
							b.TermAs[Fun2[Nat, form, cochain]]("de_rham_integration_cochain⟨n⟩(T, 𝒜)"),
							b.TermAs[Fun2[Nat, form, cochain]](
								"de_rham_integration_cochain⟨n⟩(subtopology(T, ⋃T), «wholeAtlas»)"),
							k, c)))
			}))
		a.Show(
			"the smooth singular set, the integration of forms and the integration of classes",
			By(sameSet, cochains, classes))
	}),
})}

// FunctionFormIntegral — integrating a function, read as a 0-form, over the
// smooth 0-simplices is evaluating it at their vertices: the integral over a
// point is the value at its vertex of the form pulled back along the extension
// e of the simplex, the 0-form of s ∘ e
// (differential_form.PullbackFunctionForm), which the identity chart of the
// domain of e reads at the vertex e₀ = basis_vector(0) as s(e(e₀)) = s(σ(e₀))
// (differential_form.FunctionFormInChart). No hypothesis is needed, on T, 𝒜 or
// s: off the smooth 0-simplices both sides are zero; on one, its extension is a
// smooth map into (T, 𝒜), which makes T a manifold whose charts cover it, and a
// 0-form reads s only through inverse charts, whatever s is.
var FunctionFormIntegral = functionFormIntegralThm{family.Add(registry.ProofEntry{
	Name: "FunctionFormIntegral",
	Key:  "prop_73b017e8dca6fb08",
	Build: family.Sections(Statement{
		Binders: "∀n:num. ∀T:set(set(A)). ∀𝒜:set(prod(set(A), A → num → real)). ∀s:(A → real).",
		Conclusion: "de_rham_integration_cochain⟨n⟩(T, 𝒜, 0, manifold_function_form⟨n⟩(T, 𝒜, s)) = " +
			"λσ:((num → real) → A). COND(σ ∈ smooth_singular_simplices⟨n⟩(T, 𝒜, 0), s(σ(basis_vector(0))), &0)",
	},
		func(ctx *Script, headline string) *GoalStackNode {
			vertex := ctx.Lemma(Statement{
				Binders: "∀n:num. " +
					"∀T:set(set(A)). " +
					"∀𝒜:set(prod(set(A), A → num → real)). " +
					"∀s:(A → real). " +
					"∀σ:((num → real) → A).",
				Hypotheses: []string{"σ ∈ smooth_singular_simplices⟨n⟩(T, 𝒜, 0)"},
				Conclusion: "smooth_simplex_integral⟨n⟩(T, 𝒜, 0, manifold_function_form⟨n⟩(T, 𝒜, s), σ) = " +
					"s(σ(basis_vector(0)))",
				Abbrev: Abbrev{
					{Name: "tangents", Text: "λi:num. λj:num. " +
						"    COND(j < 0, COND(i = 0, -&1, COND(i = j + 1, &1, &0)), &0)"},
					{Name: "pulled back", Text: "λe:prod(set(num → real), (num → real) → A). λx:(num → real). " +
						"    manifold_form_pullback⟨0 + 1, n⟩(subtopology(euclidean_topology(0 + 1), fst(e)), " +
						"        euclidean_atlas(fst(e)), " +
						"        T, " +
						"        𝒜, " +
						"        0, " +
						"        snd(e), " +
						"        manifold_function_form⟨n⟩(T, 𝒜, s), " +
						"        (fst(e), identity_map), " +
						"        x, " +
						"        «tangents»)"},
				},
			}, func(
				a *Argument,
				n *Expr[Nat],
				T *Expr[Set[Set[A]]],
				𝒜 *Expr[atlas],
				s *Expr[Fun[A, Real]],
				σ *Expr[simplexMap],
				smooth Fact,
			) {
				// The integral over σ is defined through a smooth extension of σ
				// that it chooses: name it e.
				_, extension := a.LetAs[extensionPair](
					"e",
					"εe:prod(set(num → real), (num → real) → A). smooth_simplex_extension⟨n⟩(T, 𝒜, 0, σ, e)")
				extends := a.Conjuncts(
					a.Unfolded(smooth, simplicesDef),
					"σ is a singular simplex",
					"σ extends smoothly")[1]
				parts := a.Conjuncts(
					a.Simplified(
						a.Have(
							"e is a smooth extension of σ",
							"smooth_simplex_extension⟨n⟩(T, 𝒜, 0, σ, e)",
							By(extension, extends)),
						Fwd(simplexExtensionDef)),
					"the domain of e is open",
					"the domain of e holds the 0-simplex",
					"e is a smooth map",
					"e agrees with σ on the 0-simplex")
				mapParts := a.Conjuncts(
					a.Unfolded(parts[2], smooth_manifold.SmoothMapDef),
					"the domain of e is a smooth manifold",
					"the target is a smooth manifold",
					"e is continuous",
					"e is smooth in charts")

				// The vertex e₀ = basis_vector(0) is the point of the 0-simplex,
				// and the image of the origin of ℝ⁰ under the affine coordinates.
				e0 := a.TermAs[Fun[Nat, Real]]("basis_vector(0)")
				vertexIn := a.Have(
					"the vertex e₀ is the point of the 0-simplex: a "+
						"vector of ℝ¹ whose one coordinate, at index 0, is 1",
					"basis_vector(0) ∈ euclidean_simplex(0)",
					Simp(Fwd(euclidean_simplex.EuclideanSimplexDef), Fwd(vec_space.BasisVectorDef)),
					ByArith(
						vec_space.VecDef,
						real_sum.BelowClauses.At(a.TermAs[Fun[Nat, Real]]("λi:num. COND(i = 0, &1, &0)"))))
				coordinates := a.Have(
					"the affine coordinates of the origin of ℝ⁰ are the vertex e₀",
					"simplex_affine_coordinates(0, vec_zero) = basis_vector(0)",
					Simp(
						Fwd(affineCoordinatesDef),
						Fwd(vec_space.VecZeroDef),
						Fwd(real_sum.BelowClauses),
						Fwd(vec_space.BasisVectorDef)),
					ByArith())

				// The domain of e, an open set of ℝ¹ with its Euclidean atlas, and
				// its identity chart, at which the integral reads the pulled-back
				// form: a compatible chart, which fixes the vertex.
				dimension := a.TermAs[Nat]("0 + 1")
				domain := a.TermAs[Set[Set[Fun[Nat, Real]]]]("subtopology(euclidean_topology(0 + 1), fst(e))")
				domainAtlas := a.TermAs[Set[Prod[Set[Fun[Nat, Real]], Fun2[Fun[Nat, Real], Nat, Real]]]](
					"euclidean_atlas(fst(e))")
				inDomain := a.Have(
					"the vertex lies in the domain of e",
					"basis_vector(0) ∈ fst(e)",
					BySets(vertexIn, parts[1]))
				identityChart := a.Have(
					"the identity on the domain of e is the chart of its Euclidean atlas",
					"(fst(e), identity_map) ∈ euclidean_atlas(fst(e))",
					Simp(Fwd(smooth_manifold.EuclideanAtlasDef)),
					BySets())
				identityCompatible := a.Have(
					"so it is a compatible chart",
					"compatible_chart⟨0 + 1⟩(subtopology(euclidean_topology(0 + 1), fst(e)), "+
						"    euclidean_atlas(fst(e)), "+
						"    (fst(e), identity_map))",
					By(mapParts[0], smooth_manifold.ManifoldDef, identityChart, smooth_manifold.AtlasMemberCompatible))

				a.Show(
					"the integral over the point σ is the value of s at its vertex",
					CalcEq(
						Leg(
							a.Term("vec_integral⟨0⟩(λx:(num → real). "+
								"        COND(vec⟨0⟩(x) ∧ simplex_affine_coordinates(0, x) ∈ euclidean_simplex(0), "+
								"            «pulled back»(e, simplex_affine_coordinates(0, x)), "+
								"            &0))"),
							"on the smooth simplex σ the integral is the integral over ℝ⁰ of the function pulled back along e",
							By(
								smooth,
								extension,
								simplexIntegralDef.At(
									n,
									T,
									𝒜,
									a.TermAs[Nat]("0"),
									a.TermAs[Fun3[Prod[Set[A], Fun2[A, Nat, Real]], Fun[Nat, Real], Fun2[Nat, Nat, Real], Real]](
										"manifold_function_form⟨n⟩(T, 𝒜, s)"),
									σ))),
						Leg(
							a.Term("COND(vec⟨0⟩(vec_zero) ∧ simplex_affine_coordinates(0, vec_zero) ∈ euclidean_simplex(0), "+
								"    «pulled back»(e, simplex_affine_coordinates(0, vec_zero)), "+
								"    &0)"),
							"the integral over ℝ⁰ is evaluation at the origin",
							Simp(Fwd(vec_integral.VecIntegralDef))),
						Leg(
							a.Term("«pulled back»(e, basis_vector(0))"),
							"the origin is a vector of ℝ⁰, and its affine coordinates are e₀, the point of the 0-simplex",
							By(vec_space.VecDef, vec_space.VecZeroDef, coordinates, vertexIn)),
						Leg(
							a.Term("manifold_function_form⟨0 + 1⟩(subtopology(euclidean_topology(0 + 1), fst(e)), "+
								"    euclidean_atlas(fst(e)), "+
								"    s ∘ snd(e), "+
								"    (fst(e), identity_map), "+
								"    basis_vector(0), "+
								"    «tangents»)"),
							"pulled back along e, which carries its domain into the manifold, whose "+
								"charts form a smooth atlas, the 0-form of s is the 0-form of s ∘ e",
							By(
								mapParts[1],
								smooth_manifold.ManifoldDef,
								continuous.MapsInto.Read(mapParts[2]),
								differential_form.PullbackFunctionForm.At(
									dimension,
									n,
									domain,
									domainAtlas,
									T,
									𝒜,
									a.TermAs[simplexMap]("snd(e)"),
									s))),
						FinalLeg(
							"the identity chart is compatible and holds e₀, which it fixes, so it "+
								"reads the 0-form of s ∘ e at e₀ as s(e(e₀)), and e agrees with σ at e₀",
							By(
								identityCompatible,
								inDomain,
								At(functions.IdentityApply, e0),
								differential_form.FunctionFormInChart.At(
									dimension,
									domain,
									domainAtlas,
									a.TermAs[Fun[Fun[Nat, Real], Real]]("s ∘ snd(e)"),
									a.TermAs[Prod[Set[Fun[Nat, Real]], Fun2[Fun[Nat, Real], Nat, Real]]](
										"(fst(e), identity_map)"),
									e0,
									a.TermAs[Fun2[Nat, Nat, Real]]("«tangents»")),
								pairs.Fst,
								pairs.Snd,
								functions.ComposeApply,
								vertexIn,
								parts[3].At(e0)))))
			})
			return ctx.Theorem(headline, func(
				a *Argument,
				n *Expr[Nat],
				T *Expr[Set[Set[A]]],
				𝒜 *Expr[atlas],
				s *Expr[Fun[A, Real]],
			) {
				a.Show(
					"the integration cochain is the simplex integral, "+
						"which we compare with the vertex values at each σ",
					Unfold(IntegrationDef),
					Funext(),
					Derive(func(b *Argument) {
						σ := b.FixAs[simplexMap]("σ")
						b.Cases(b.Term("σ ∈ smooth_singular_simplices⟨n⟩(T, 𝒜, 0)"))
						b.When(
							"on a smooth 0-simplex both sides are the value of s at its vertex",
							func(c *Argument, smooth Fact) {
								c.Show(
									"on σ the integral is s at its vertex",
									By(smooth, At(vertex, n, T, 𝒜, s, σ)))
							})
						b.Otherwise(
							"off the smooth 0-simplices both sides are zero",
							func(c *Argument, other Fact) {
								c.Show(
									"the simplex integral is defined to be zero off the smooth simplices",
									Simp(Fwd(simplexIntegralDef)),
									By(other))
							})
					}))
			})
		}),
})}
