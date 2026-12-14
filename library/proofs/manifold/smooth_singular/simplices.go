// Smooth singular simplices and the smooth singular set. A smooth simplex is a
// singular simplex that extends smoothly to an open neighbourhood of its
// standard simplex, so the smooth simplices of each degree lie among the
// singular ones (SmoothSimplexSingular), and a map normalized off its simplex
// that extends smoothly is one (SmoothExtensionSimplex). A linear map is a
// smooth map of open manifolds of Euclidean spaces
// (smooth_manifold.LinearEuclideanSmooth), so a smooth extension of a
// simplex, read through a linear map carrying one standard simplex into
// another, extends the simplex so read, normalized off the source simplex
// (PrecomposeExtension), and the simplex stays smooth (SmoothPrecompose).
// The faces and degeneracies of the singular set are such readings, through
// the cofaces and the codegeneracies, so the smooth simplices with them are a
// simplicial subset of the singular set (SmoothSingularSet) and a simplicial set
// (SmoothSingularSimplicial); a reading through an affine simplex is another
// (SmoothThroughAffineSimplex). On an open submanifold the smooth singular set
// is the manifold's restricted to it (OpenSubmanifoldSingularSet). A map whose
// singular map carries smooth simplices to smooth simplices induces a
// simplicial map of smooth singular sets (SingularMapSmoothSimplicial). A smooth
// map after a smooth extension of a simplex extends the map after the simplex
// (SmoothExtensionCompose), so a smooth map induces a simplicial map of smooth
// singular sets (SmoothSingularMap). The constant 0-simplex at a point of a
// smooth manifold is smooth (SmoothVertex).

package smooth_singular

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/manifold/smooth_manifold"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/simplicial/affine_subdivision"
	"github.com/euc-ai/xugo/library/proofs/simplicial/simplicial_set"
	"github.com/euc-ai/xugo/library/proofs/simplicial/singular_homology"
	"github.com/euc-ai/xugo/library/proofs/simplicial/singular_set"
	"github.com/euc-ai/xugo/library/proofs/topology/continuous"
	"github.com/euc-ai/xugo/library/proofs/topology/topological_space"
	"github.com/euc-ai/xugo/library/proofs/vector/euclidean_simplex"
	"github.com/euc-ai/xugo/library/proofs/vector/euclidean_topology"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_space"
	"github.com/euc-ai/xugo/library/registry"
)

// A point of ℝᵏ⁺¹, a map of such points, a singular simplex, and an extension
// of one (its open domain and its map).
type (
	point         = Fun[Nat, Real]
	pointMap      = Fun2[point, Nat, Real]
	simplexMap    = Fun[point, A]
	extensionPair = Prod[Set[point], simplexMap]
)

// ---------------------------------------------------------------------------
// A smooth extension read clause by clause: the structure's axioms
// ---------------------------------------------------------------------------

// ExtensionDomainOpen — the domain of a smooth extension of a k-simplex is
// open in ℝᵏ⁺¹.
var ExtensionDomainOpen = extensionDomainOpenThm{family.Add(registry.ProofEntry{
	Name:  "ExtensionDomainOpen",
	Key:   "prop_69faaa3f46ece240",
	Build: simplexExtensionDef.Axiom("fst(e) ∈ euclidean_topology(k + 1)"),
})}

// ExtensionHoldsSimplex — the domain of a smooth extension of a k-simplex
// holds the standard simplex Δᵏ.
var ExtensionHoldsSimplex = extensionHoldsSimplexThm{family.Add(registry.ProofEntry{
	Name:  "ExtensionHoldsSimplex",
	Key:   "prop_3c697901b7ffb499",
	Build: simplexExtensionDef.Axiom("euclidean_simplex(k) ⊆ fst(e)"),
})}

// ExtensionSmooth — the map of a smooth extension is a smooth map of its
// domain, an open manifold of ℝᵏ⁺¹, into the manifold.
var ExtensionSmooth = extensionSmoothThm{family.Add(registry.ProofEntry{
	Name: "ExtensionSmooth",
	Key:  "prop_f0627bd796bf06e0",
	Build: simplexExtensionDef.Axiom(
		"smooth_manifold_map(euclidean_open_manifold(k + 1, fst(e)), M, snd(e))"),
})}

// ExtensionAgrees — the map of a smooth extension of σ agrees with σ on the
// standard simplex.
var ExtensionAgrees = extensionAgreesThm{family.Add(registry.ProofEntry{
	Name: "ExtensionAgrees",
	Key:  "prop_5d9db4127f5d8c70",
	Build: simplexExtensionDef.Axiom(Statement{
		Binders:    "∀y:(num → real).",
		Hypotheses: []string{"y ∈ euclidean_simplex(k)"},
		Conclusion: "snd(e)(y) = σ(y)",
	}),
})}

// SmoothSimplexSingular — a smooth singular simplex is a singular simplex:
// the smooth simplices of each degree are the singular ones that extend
// smoothly.
var SmoothSimplexSingular = smoothSimplexSingularThm{family.Add(registry.ProofEntry{
	Name: "SmoothSimplexSingular",
	Key:  "prop_59b96d5a721394e",
	Build: family.Theorem("∀M:manifold_ops(A). ∀k:num. "+
		"    smooth_singular_set(M).simplices(k) ⊆ singular_simplices(M.topology, k)",
		func(
			a *Argument,
			M *Expr[smooth_manifold.ManifoldOps[A]],
			k *Expr[Nat],
		) {
			a.Show(
				"the smooth simplices of degree k are the singular ones that extend smoothly",
				Simp(Fwd(SingularSetDef), Fwd(simplicesDef)),
				BySets())
		}),
})}

// PrecomposeExtension — a smooth extension (U, ε) of a p-simplex σ, read
// through a linear map g of ℝᵐ⁺¹ to ℝᵖ⁺¹ carrying Δᵐ into Δᵖ, extends σ read
// through g, normalized off Δᵐ: the preimage V of U under g is open and holds
// Δᵐ, g is smooth from V into U, being linear
// (smooth_manifold.LinearEuclideanSmooth), and ε ∘ g is a smooth map on V
// agreeing on Δᵐ with σ read through g.
var PrecomposeExtension = precomposeExtensionThm{family.Add(registry.ProofEntry{
	Name: "PrecomposeExtension",
	Key:  "prop_3769b90153a0ae11",
	Build: family.Theorem(Statement{
		Binders: "∀M:manifold_ops(A). " +
			"∀m p:num. " +
			"∀g:((num → real) → num → real). " +
			"∀σ:((num → real) → A). " +
			"∀e:prod(set(num → real), (num → real) → A).",
		Hypotheses: []string{
			"vec_linear(g)",
			"continuous_map(euclidean_topology(m + 1), euclidean_topology(p + 1), g)",
			"∀t:(num → real). t ∈ euclidean_simplex(m) ⇒ g(t) ∈ euclidean_simplex(p)",
			"smooth_simplex_extension(M, p, σ, e)",
		},
		Conclusion: "smooth_simplex_extension(M, " +
			"    m, " +
			"    normalize_on(euclidean_simplex(m), junk, σ ∘ g), " +
			"    (preimage_on(⋃euclidean_topology(m + 1), g, fst(e)), snd(e) ∘ g))",
	}, func(
		a *Argument,
		M *Expr[smooth_manifold.ManifoldOps[A]],
		m, p *Expr[Nat],
		g *Arrow[point, point],
		σ *Arrow[point, A],
		e *Expr[extensionPair],
		linear, continuity, carries, extends Fact,
	) {
		U := a.TermAs[Set[point]]("fst(e)")
		_, VDef := a.LetAs[Set[point]]("V", "preimage_on(⋃euclidean_topology(m + 1), g, fst(e))")
		open := a.Have(
			"the preimage V of U under g is open in ℝᵐ⁺¹, g being continuous",
			"V ∈ euclidean_topology(m + 1)",
			By(
				Normalized,
				VDef,
				ExtensionDomainOpen.Read(extends),
				continuous.PreimageOpen.Read(continuity).AsFact().At(U)))
		landing := a.Have(
			"g carries ℝᵐ⁺¹ into ℝᵖ⁺¹",
			"∀u:(num → real). vec⟨m + 1⟩(u) ⇒ vec⟨p + 1⟩(g(u))",
			BySets(continuous.MapsInto.Read(continuity), euclidean_topology.EuclideanSpace))
		inside := a.Have(
			"and V into U",
			"image(g, V) ⊆ fst(e)",
			BySets(VDef))
		into := a.Have(
			"so g, linear, is smooth from V into U",
			"smooth_manifold_map(euclidean_open_manifold(m + 1, V), euclidean_open_manifold(p + 1, fst(e)), g)",
			By(
				open,
				ExtensionDomainOpen.Read(extends),
				linear,
				landing,
				inside,
				smooth_manifold.LinearEuclideanSmooth))
		composite := a.Have(
			"and the extension after g is smooth on V",
			"smooth_manifold_map(euclidean_open_manifold(m + 1, V), M, snd(e) ∘ g)",
			By(into, ExtensionSmooth.Read(extends), smooth_manifold.SmoothMapCompose))
		contains := a.Have(
			"V holds Δᵐ, which g carries into Δᵖ ⊆ U",
			"euclidean_simplex(m) ⊆ V",
			BySets(
				VDef,
				carries,
				ExtensionHoldsSimplex.Read(extends),
				euclidean_topology.EuclideanSpace.At(a.TermAs[Nat]("m + 1")),
				euclidean_simplex.EuclideanSimplexDef.At(m)))
		agree := a.Have(
			"on Δᵐ the extension after g agrees with σ read through g",
			Statement{
				Binders:    "∀y:(num → real).",
				Hypotheses: []string{"y ∈ euclidean_simplex(m)"},
				Conclusion: "(snd(e) ∘ g)(y) = normalize_on(euclidean_simplex(m), junk, σ ∘ g, y)",
			},
			By(
				Normalized,
				carries,
				ExtensionAgrees.Read(extends),
				functions.NormalizeOnIn,
				functions.ComposeApply))
		a.Show(
			"so (V, snd(e) ∘ g) extends σ read through g smoothly",
			Simp(Fwd(simplexExtensionDef), Fwd(pairs.Fst), Fwd(pairs.Snd)),
			By(open, contains, composite, agree))
	}),
})}

// SmoothPrecompose — a smooth p-simplex read through a linear map of ℝᵐ⁺¹
// to ℝᵖ⁺¹ that carries Δᵐ into Δᵖ, normalized off Δᵐ, is a smooth
// m-simplex: it is a singular m-simplex by SingularPrecompose, and a smooth
// extension of σ read through the map extends it (PrecomposeExtension).
var SmoothPrecompose = smoothPrecomposeThm{family.Add(registry.ProofEntry{
	Name: "SmoothPrecompose",
	Key:  "prop_8f450ee22bf5a702",
	Build: family.Theorem(Statement{
		Binders: "∀M:manifold_ops(A). ∀m p:num. ∀g:((num → real) → num → real). ∀σ:((num → real) → A).",
		Hypotheses: []string{
			"vec_linear(g)",
			"continuous_map(euclidean_topology(m + 1), euclidean_topology(p + 1), g)",
			"∀t:(num → real). t ∈ euclidean_simplex(m) ⇒ g(t) ∈ euclidean_simplex(p)",
			"σ ∈ smooth_singular_simplices(M, p)",
		},
		Conclusion: "normalize_on(euclidean_simplex(m), junk, σ ∘ g) ∈ smooth_singular_simplices(M, m)",
	}, func(
		a *Argument,
		M *Expr[smooth_manifold.ManifoldOps[A]],
		m, p *Expr[Nat],
		g *Arrow[point, point],
		σ *Arrow[point, A],
		linear, continuity, carries, smooth Fact,
	) {
		given := a.Conjuncts(
			a.Simplified(smooth, Fwd(simplicesDef)),
			"σ is a singular p-simplex",
			"and extends smoothly")
		singular := a.Have(
			"σ read through g, normalized off Δᵐ, is a singular m-simplex",
			"normalize_on(euclidean_simplex(m), junk, σ ∘ g) ∈ singular_simplices(M.topology, m)",
			By(
				continuity,
				carries,
				given[0],
				singular_set.SingularPrecompose.At(a.TermAs[Set[Set[A]]]("M.topology"), m, p, g, σ)))
		e, extends := a.UnpackAs[extensionPair](given[1], "e")
		extended := a.Have(
			"σ read through g is extended by the extension after g, on the preimage of its domain",
			"smooth_simplex_extension(M, "+
				"    m, "+
				"    normalize_on(euclidean_simplex(m), junk, σ ∘ g), "+
				"    (preimage_on(⋃euclidean_topology(m + 1), g, fst(e)), snd(e) ∘ g))",
			By(linear, continuity, carries, extends, PrecomposeExtension.At(M, m, p, g, σ, e)))
		a.Show(
			"a singular m-simplex with a smooth extension is a smooth m-simplex",
			Simp(Fwd(simplicesDef)),
			By(singular, extended))
	}),
})}

// SmoothExtensionSimplex — a map normalized off Δᵏ that extends smoothly is
// a smooth k-simplex: the extension, smooth, is continuous on its open
// domain U, so on Δᵏ ⊆ U, where the map agrees with it; normalized, the map
// is then a singular k-simplex, and the extension makes it smooth.
var SmoothExtensionSimplex = smoothExtensionSimplexThm{family.Add(registry.ProofEntry{
	Name: "SmoothExtensionSimplex",
	Key:  "prop_eb3976e0e7534884",
	Build: family.Theorem(Statement{
		Binders: "∀M:manifold_ops(A). " +
			"∀k:num. " +
			"∀σ:((num → real) → A). " +
			"∀e:prod(set(num → real), (num → real) → A).",
		Hypotheses: []string{
			"smooth_simplex_extension(M, k, σ, e)",
			"normalize_on(euclidean_simplex(k), junk, σ) = σ",
		},
		Conclusion: "σ ∈ smooth_singular_simplices(M, k)",
	}, func(
		a *Argument,
		M *Expr[smooth_manifold.ManifoldOps[A]],
		k *Expr[Nat],
		σ *Arrow[point, A],
		e *Expr[extensionPair],
		extends, normalized Fact,
	) {
		U, UDef := a.LetAs[Set[point]]("U", "fst(e)")
		_, εDef := a.LetAs[simplexMap]("ε", "snd(e)")
		onDomain := a.Have(
			"ε, smooth, is continuous on U",
			"continuous_map(subtopology(euclidean_topology(k + 1), U), M.topology, ε)",
			By(
				UDef,
				εDef,
				ExtensionSmooth.Read(extends),
				smooth_manifold.SmoothMapContinuous,
				smooth_manifold.EuclideanOpenManifoldDef,
				smooth_manifold.ManifoldTopologyDef))
		nested := a.Have(
			"so on Δᵏ as a subspace of U",
			"continuous_map(subtopology(subtopology(euclidean_topology(k + 1), U), euclidean_simplex(k)), "+
				"    M.topology, "+
				"    ε)",
			By(onDomain, continuous.FromSubtopology))
		inside := a.Have(
			"Δᵏ lies inside U",
			"U ∩ euclidean_simplex(k) = euclidean_simplex(k)",
			BySets(UDef, ExtensionHoldsSimplex.Read(extends)))
		onSimplex := a.Have(
			"which is Δᵏ as a subspace of ℝᵏ⁺¹",
			"continuous_map(subtopology(euclidean_topology(k + 1), euclidean_simplex(k)), M.topology, ε)",
			By(
				nested,
				inside,
				topological_space.SubtopologySubtopology.At(
					a.TermAs[Set[Set[point]]]("euclidean_topology(k + 1)"),
					U,
					a.TermAs[Set[point]]("euclidean_simplex(k)"))))
		continuity := a.Have(
			"σ agrees with ε on Δᵏ, so it is continuous there too",
			"continuous_map(subtopology(euclidean_topology(k + 1), euclidean_simplex(k)), M.topology, σ)",
			By(
				onSimplex,
				εDef,
				ExtensionAgrees.Read(extends),
				continuous.Eq,
				euclidean_simplex.SimplexSpace.At(k)))
		singular := a.Have(
			"normalized off Δᵏ, σ is a singular k-simplex",
			"σ ∈ singular_simplices(M.topology, k)",
			By(continuity, normalized, singular_set.SingularSimplicesMember))
		a.Show(
			"a singular k-simplex with a smooth extension is a smooth k-simplex",
			Simp(Fwd(simplicesDef)),
			BySets(singular, extends))
	}),
})}

// SmoothSingularSet — the smooth singular set is a simplicial subset of the
// singular set: the smooth simplices with the faces and degeneracies of the
// singular ones. A smooth simplex is a singular simplex
// (SmoothSimplexSingular). A face and a degeneracy of a simplex are the
// simplex read through the coface and the codegeneracy, linear maps carrying
// one standard simplex Δᵐ continuously into another, and normalized off the
// source simplex Δᵐ, so a smooth simplex stays smooth (SmoothPrecompose); and
// smooth_singular_set takes the singular set's faces and degeneracies, which
// is the restriction to the smooth simplices.
var SmoothSingularSet = smoothSingularSetThm{family.Add(registry.ProofEntry{
	Name: "SmoothSingularSet",
	Key:  "prop_64742c631f11f848",
	Reading: "No manifold hypothesis: where M is no manifold, no map into it is a smooth manifold " +
		"map, so there are no smooth simplices and the smooth singular set is the empty simplicial subset.",
	Build: family.Theorem(
		Statement{
			Binders:    "∀M:manifold_ops(A).",
			Conclusion: "simplicial_subset(singular_set(M.topology), smooth_singular_set(M))",
		},
		func(a *Argument, M *Expr[smooth_manifold.ManifoldOps[A]]) {
			precompose := At(SmoothPrecompose, M)
			sub := a.Have(
				"the smooth simplices are closed under the faces and the degeneracies of the singular set",
				"sub_simplicial_set(singular_set(M.topology), smooth_singular_simplices(M))",
				Simp(Fwd(simplicial_set.SubSimplicialSetDef)),
				SplitConjAll(
					Case(
						"each is a singular simplex",
						By(SmoothSimplexSingular)),
					Case(
						"a face of a smooth (k + 1)-simplex, normalized off Δ⁽ᵏ⁺¹⁾⁻¹ = Δᵏ, is "+
							"smooth: δⁱ is linear and continuous, Δᵏ into Δᵏ⁺¹ ⊆ ℝ⁽ᵏ⁺¹⁾⁺¹ = ℝᵏ⁺²",
						ByArith(
							precompose,
							euclidean_simplex.CofaceLinear,
							euclidean_simplex.CofaceContinuous,
							euclidean_simplex.CofaceSimplex)),
					Case(
						"a degeneracy of a smooth k-simplex is smooth: the i-th codegeneracy, "+
							"i ≤ k, is linear and continuous, Δᵏ⁺¹ ⊆ ℝ⁽ᵏ⁺¹⁾⁺¹ = ℝᵏ⁺² into Δᵏ",
						ByArith(
							precompose,
							euclidean_simplex.CodegeneracyLinear,
							euclidean_simplex.CodegeneracyContinuous,
							euclidean_simplex.CodegeneracySimplex)),
				))
			restricted := a.Have(
				"with the faces and degeneracies of the singular set, the smooth "+
					"singular set is the singular set restricted to the smooth simplices",
				"smooth_singular_set(M) = "+
					"restrict_simplicial_set(singular_set(M.topology), smooth_singular_simplices(M))",
				Simp(Fwd(SingularSetDef), Fwd(simplicial_set.RestrictSimplicialSetDef)),
				Refl())
			a.Show(
				"its simplices are the smooth simplices, closed under the faces "+
					"and degeneracies of the singular set, which it takes as its own",
				Simp(Fwd(simplicial_set.SimplicialSubsetDef)),
				By(sub, restricted, SingularSetDef))
		}),
})}

// SmoothSingularSimplicial — the smooth singular set is a simplicial set: a
// simplicial subset of the singular set, which is one.
var SmoothSingularSimplicial = smoothSingularSimplicialThm{family.Add(registry.ProofEntry{
	Name: "SmoothSingularSimplicial",
	Key:  "prop_664c02627d05bc7b",
	Build: family.Theorem(
		"∀M:manifold_ops(A). simplicial_set(smooth_singular_set(M))",
		func(a *Argument, M *Expr[smooth_manifold.ManifoldOps[A]]) {
			a.Show(
				"a simplicial subset of the singular set, a simplicial set, is one",
				By(
					SmoothSingularSet.At(M),
					singular_set.SingularSimplicialSet.At(a.TermAs[Set[Set[A]]]("M.topology")),
					simplicial_set.SimplicialSubsetSimplicial))
		}),
})}

// SmoothThroughAffineSimplex — a smooth k-simplex read through an affine
// m-simplex of Δᵏ is a smooth m-simplex: the affine map of the vertices is
// linear, continuous from ℝᵐ⁺¹ to ℝᵏ⁺¹ and carries Δᵐ into Δᵏ, so σ after it,
// normalized off Δᵐ, is smooth (SmoothPrecompose).
var SmoothThroughAffineSimplex = smoothThroughAffineSimplexThm{family.Add(registry.ProofEntry{
	Name: "SmoothThroughAffineSimplex",
	Key:  "prop_b4616e3416d5024c",
	Build: family.Theorem(Statement{
		Binders: "∀M:manifold_ops(A). ∀k m:num. ∀σ:((num → real) → A). ∀w:(num → num → real).",
		Hypotheses: []string{
			"σ ∈ smooth_singular_simplices(M, k)",
			"w ∈ affine_simplices(euclidean_simplex(k), m)",
		},
		Conclusion: "singular_affine_simplex(σ, m, w) ∈ smooth_singular_simplices(M, m)",
	}, func(
		a *Argument,
		M *Expr[smooth_manifold.ManifoldOps[A]],
		k, m *Expr[Nat],
		σ *Arrow[point, A],
		w *Arrow[Nat, point],
		smooth, simplex Fact,
	) {
		vertices := a.Have(
			"the vertices of w up to m, points of Δᵏ, are (k + 1)-vectors",
			"∀j:num. j ≤ m ⇒ vec⟨k + 1⟩(w(j))",
			BySets(
				a.Unfolded(simplex, affine_subdivision.AffineSimplicesDef),
				euclidean_simplex.EuclideanSimplexDef))
		a.Show(
			"σ read through w is σ after the affine map of w, "+
				"which is linear, continuous and carries Δᵐ into Δᵏ",
			Simp(Fwd(singular_homology.SingularAffineSimplexDef)),
			By(
				smooth,
				simplex,
				vertices,
				affine_subdivision.AffineMapLinear.At(m, w),
				affine_subdivision.AffineMapContinuous.At(k, m, w),
				At(affine_subdivision.AffineMapSimplex, k, m, w),
				SmoothPrecompose.At(M, m, k, a.TermAs[pointMap]("affine_map(m, w)"), σ)))
	}),
})}

// OpenSubmanifoldSingularSet — on an open submanifold the smooth singular set
// is the manifold's restricted to the open set: the smooth simplices of the
// submanifold are the manifold's smooth simplices with their images in it, and
// both simplicial sets carry the faces and degeneracies of the singular set. A
// smooth simplex of the submanifold is one of the manifold, its extension
// followed by the smooth inclusion of the submanifold. Conversely, the
// extension of a smooth simplex with its image in W is shrunk to the preimage
// of W: an open set, still holding the simplex, on which the extension is a
// smooth map into the submanifold.
var OpenSubmanifoldSingularSet = openSubmanifoldSingularSetThm{family.Add(registry.ProofEntry{
	Name: "OpenSubmanifoldSingularSet",
	Key:  "prop_76762f6c1cb1374e",
	Build: family.Theorem(
		Statement{
			Binders:    "∀M:smooth_manifold_on(A). ∀W:set(A).",
			Hypotheses: []string{"W ∈ M.topology"},
			Conclusion: "smooth_singular_set(open_submanifold(M, W)) = " +
				"singular_restricted_set(smooth_singular_set(M), W)",
		},
		func(a *Argument, manifold Fact, W *Expr[Set[A]], wOpen Fact) {
			M := a.TermAs[smooth_manifold.ManifoldOps[A]]("M")
			T := a.TermAs[Set[Set[A]]]("M.topology")
			topology := a.Have(
				"the open submanifold on W carries the subspace topology on W",
				"open_submanifold(M, W).topology = subtopology(M.topology, W)",
				By(smooth_manifold.OpenSubmanifoldDef.At(M, W), smooth_manifold.ManifoldTopologyDef))
			restricts := a.Have(
				"a smooth simplex of the open submanifold is a smooth simplex of M with its image in W",
				Statement{
					Binders:    "∀k:num. ∀σ:((num → real) → A).",
					Hypotheses: []string{"σ ∈ smooth_singular_simplices(open_submanifold(M, W), k)"},
					Conclusion: "σ ∈ smooth_singular_simplices(M, k) ∧ image(σ, euclidean_simplex(k)) ⊆ W",
				},
				Derive(func(b *Argument) {
					k := b.FixAs[Nat]("k")
					b.FixAs[simplexMap]("σ")
					_, smooth := b.UnpackAs[extensionPair](
						b.Simplified(b.Assume(), Fwd(simplicesDef), Fwd(topology)),
						"e")
					given := b.Conjuncts(
						smooth,
						"σ is a singular simplex of the subspace on W",
						"which e extends smoothly into the open submanifold")
					singular := b.Have(
						"so σ is a singular simplex of M with its image in W",
						"σ ∈ singular_simplices(M.topology, k) ∧ image(σ, euclidean_simplex(k)) ⊆ W",
						BySets(given[0], singular_set.SubspaceSingularSimplices.At(T, W, k)))
					extensionMap := b.TermAs[simplexMap]("snd(e)")
					intoM := b.Have(
						"the extension followed by the smooth inclusion of the open submanifold is smooth into M",
						"smooth_manifold_map(euclidean_open_manifold(k + 1, fst(e)), M, snd(e))",
						By(
							Normalized,
							manifold,
							wOpen,
							ExtensionSmooth.Read(given[1]),
							smooth_manifold.SmoothOpenInclusion.At(M, W),
							At(
								smooth_manifold.SmoothMapCompose,
								b.TermAs[smooth_manifold.ManifoldOps[point]]("euclidean_open_manifold(k + 1, fst(e))"),
								b.TermAs[smooth_manifold.ManifoldOps[A]]("open_submanifold(M, W)"),
								M,
								extensionMap,
								b.TermAs[Fun[A, A]]("identity_map")),
							functions.ComposeIdentity.At(extensionMap)))
					inM := b.Have(
						"so it extends σ smoothly in M",
						"smooth_simplex_extension(M, k, σ, e)",
						By(intoM, given[1], simplexExtensionDef))
					b.Show(
						"a singular simplex of M with a smooth extension is a smooth simplex of M",
						Simp(Fwd(simplicesDef)),
						BySets(singular, inM))
				}))
			extends := a.Have(
				"a smooth simplex of M with its image in W is a smooth simplex of the open submanifold",
				Statement{
					Binders: "∀k:num. ∀σ:((num → real) → A).",
					Hypotheses: []string{
						"σ ∈ smooth_singular_simplices(M, k)",
						"image(σ, euclidean_simplex(k)) ⊆ W",
					},
					Conclusion: "σ ∈ smooth_singular_simplices(open_submanifold(M, W), k)",
				},
				Derive(func(b *Argument) {
					k := b.FixAs[Nat]("k")
					b.FixAs[simplexMap]("σ")
					premises := b.Conjuncts(
						b.Assume(),
						"σ is a smooth simplex of M",
						"with its image in W")
					given := b.Conjuncts(
						b.Simplified(premises[0], Fwd(simplicesDef)),
						"σ is a singular simplex of M",
						"and extends smoothly")
					_, smooth := b.UnpackAs[extensionPair](given[1], "e")
					E := b.TermAs[Set[Set[point]]]("euclidean_topology(k + 1)")
					U := b.TermAs[Set[point]]("fst(e)")
					extensionMap := b.TermAs[simplexMap]("snd(e)")
					V, VDef := b.LetAs[Set[point]]("V", "preimage_on(fst(e), snd(e), W)")
					continuity := b.Have(
						"the extension is continuous on U",
						"continuous_map(subtopology(euclidean_topology(k + 1), fst(e)), M.topology, snd(e))",
						By(
							ExtensionSmooth.Read(smooth),
							smooth_manifold.SmoothMapContinuous,
							smooth_manifold.EuclideanOpenManifoldDef,
							smooth_manifold.ManifoldTopologyDef))
					openInU := b.Have(
						"the preimage V of W under it is open in U",
						"V ∈ subtopology(euclidean_topology(k + 1), fst(e))",
						By(
							VDef,
							wOpen,
							ExtensionDomainOpen.Read(smooth),
							At(continuous.PreimageOpen.Read(continuity), W),
							topological_space.SubtopologySpaceOfOpen.At(E, U)))
					open := b.Have(
						"so V is open in ℝᵏ⁺¹, U being open",
						"V ∈ euclidean_topology(k + 1)",
						By(
							ExtensionDomainOpen.Read(smooth),
							openInU,
							At(topological_space.OpenInOpenSubtopology, E, U, V),
							euclidean_topology.EuclideanTopology.At(b.TermAs[Nat]("k + 1"))))
					contains := b.Have(
						"V holds Δᵏ, where the extension agrees with σ, whose values there lie in W",
						"euclidean_simplex(k) ⊆ V",
						BySets(VDef, ExtensionHoldsSimplex.Read(smooth), ExtensionAgrees.Read(smooth), premises[1]))
					inside := b.Have(
						"V lies in U",
						"V ⊆ fst(e)",
						BySets(VDef))
					onV := b.Have(
						"the extension after the smooth inclusion of V into U is smooth on V",
						"smooth_manifold_map(euclidean_open_manifold(k + 1, V), M, snd(e))",
						By(
							ExtensionSmooth.Read(smooth),
							At(smooth_manifold.SmoothEuclideanInclusion, b.TermAs[Nat]("k + 1"), U, V),
							ExtensionDomainOpen.Read(smooth),
							open,
							inside,
							smooth_manifold.SmoothMapCompose,
							functions.ComposeIdentity.At(extensionMap)))
					intoW := b.Have(
						"its values on V lie in W",
						"image(snd(e), ⋃euclidean_open_manifold(k + 1, V).topology) ⊆ W",
						BySets(
							VDef,
							open,
							smooth_manifold.EuclideanOpenManifoldDef,
							smooth_manifold.ManifoldTopologyDef,
							topological_space.SubtopologySpaceOfOpen.At(E, V)))
					intoSubmanifold := b.Have(
						"so on V the extension is a smooth map into the open submanifold on W",
						"smooth_manifold_map(euclidean_open_manifold(k + 1, V), open_submanifold(M, W), snd(e))",
						By(
							wOpen,
							onV,
							intoW,
							At(
								smooth_manifold.SmoothMapCorestrict,
								b.TermAs[smooth_manifold.ManifoldOps[point]]("euclidean_open_manifold(k + 1, V)"),
								M,
								extensionMap,
								W)))
					extended := b.Have(
						"and (V, snd(e)) extends σ smoothly in the open submanifold",
						"smooth_simplex_extension(open_submanifold(M, W), k, σ, (V, snd(e)))",
						Simp(Fwd(simplexExtensionDef), Fwd(pairs.Fst), Fwd(pairs.Snd)),
						By(open, contains, intoSubmanifold, ExtensionAgrees.Read(smooth)))
					singular := b.Have(
						"σ, with its image in W, is a singular simplex of the subspace on W",
						"σ ∈ singular_simplices(subtopology(M.topology, W), k)",
						BySets(given[0], premises[1], singular_set.SubspaceSingularSimplices.At(T, W, k)))
					b.Show(
						"a singular simplex of the subspace with a smooth "+
							"extension is a smooth simplex of the open submanifold",
						Simp(Fwd(simplicesDef), Fwd(topology)),
						BySets(singular, extended))
				}))
			simplices := a.Have(
				"so the smooth simplices of the open submanifold are those of M with their images in W",
				"smooth_singular_simplices(open_submanifold(M, W)) = "+
					"(λk:num. "+
					"    {σ:((num → real) → A) | "+
					"        σ ∈ smooth_singular_simplices(M, k) ∧ image(σ, euclidean_simplex(k)) ⊆ W})",
				Funext(),
				BySets(restricts, extends))
			a.Show(
				"both records carry these simplices and the faces and "+
					"degeneracies of the singular set, which read no topology",
				Simp(Fwd(SingularSetDef), Fwd(singular_set.RestrictedSetDef)),
				By(simplices))
		}),
})}

// SmoothExtensionCompose — a smooth map f carries a smooth extension e of a
// simplex σ to a smooth extension of f after σ, on the same domain: f after
// the extension is smooth there, and on the simplex it agrees with f after σ,
// normalized off the simplex.
var SmoothExtensionCompose = smoothExtensionComposeThm{family.Add(registry.ProofEntry{
	Name: "SmoothExtensionCompose",
	Key:  "prop_a83642af8d38105b",
	Build: family.Theorem(Statement{
		Binders: "∀M:manifold_ops(A). " +
			"∀N:manifold_ops(B). " +
			"∀f:(A → B). " +
			"∀k:num. " +
			"∀σ:((num → real) → A). " +
			"∀e:prod(set(num → real), (num → real) → A).",
		Hypotheses: []string{
			"smooth_manifold_map(M, N, f)",
			"smooth_simplex_extension(M, k, σ, e)",
		},
		Conclusion: "smooth_simplex_extension(N, k, singular_map(f, k, σ), (fst(e), f ∘ snd(e)))",
	}, func(
		a *Argument,
		M *Expr[smooth_manifold.ManifoldOps[A]],
		N *Expr[smooth_manifold.ManifoldOps[B]],
		f *Arrow[A, B],
		k *Expr[Nat],
		σ *Expr[simplexMap],
		e *Expr[extensionPair],
		smooth, extends Fact,
	) {
		composed := a.Have(
			"f after the extension is smooth on U",
			"smooth_manifold_map(euclidean_open_manifold(k + 1, fst(e)), N, f ∘ snd(e))",
			By(ExtensionSmooth.Read(extends), smooth, smooth_manifold.SmoothMapCompose))
		agree := a.Have(
			"on Δᵏ it agrees with f after σ normalized off Δᵏ",
			"∀y:(num → real). y ∈ euclidean_simplex(k) ⇒ (f ∘ snd(e))(y) = singular_map(f, k, σ, y)",
			Simp(Fwd(singular_set.SingularMapDef), Fwd(functions.ComposeApply)),
			By(ExtensionAgrees.Read(extends), functions.NormalizeOnIn))
		a.Show(
			"so (U, f ∘ snd(e)) extends f after σ smoothly",
			Simp(Fwd(simplexExtensionDef), Fwd(pairs.Fst), Fwd(pairs.Snd)),
			By(ExtensionDomainOpen.Read(extends), ExtensionHoldsSimplex.Read(extends), composed, agree))
	}),
})}

// SingularMapSmoothSimplicial — a map f whose singular map carries the
// smooth simplices of M to smooth simplices of N induces a simplicial map of
// the smooth singular sets, whatever f is: a face or a degeneracy of either
// set reads the simplex through a coface or a codegeneracy, which carries one
// standard simplex into another, so it commutes with following the simplex
// by f.
var SingularMapSmoothSimplicial = singularMapSmoothSimplicialThm{family.Add(registry.ProofEntry{
	Name: "SingularMapSmoothSimplicial",
	Key:  "prop_3fd472718ae0a9e7",
	Build: family.Theorem(Statement{
		Binders: "∀M:manifold_ops(A). ∀N:manifold_ops(B). ∀f:(A → B).",
		Hypotheses: []string{
			"∀n:num. ∀x:((num → real) → A). " +
				"    x ∈ smooth_singular_set(M).simplices(n) ⇒ " +
				"    singular_map(f, n, x) ∈ smooth_singular_set(N).simplices(n)",
		},
		Conclusion: "simplicial_map(smooth_singular_set(M), smooth_singular_set(N), singular_map(f))",
	}, func(
		a *Argument,
		M *Expr[smooth_manifold.ManifoldOps[A]],
		N *Expr[smooth_manifold.ManifoldOps[B]],
		f *Arrow[A, B],
		simplices Fact,
	) {
		faces := a.Have(
			"f commutes with the faces, read through δⁱ, which carries Δⁿ into Δⁿ⁺¹",
			"∀n i:num. ∀x:((num → real) → A). "+
				"    singular_map(f, n, smooth_singular_set(M).d(n + 1, i, x)) = "+
				"    smooth_singular_set(N).d(n + 1, i, singular_map(f, n + 1, x))",
			Derive(func(b *Argument) {
				n := b.FixAs[Nat]("n")
				i := b.FixAs[Nat]("i")
				b.FixAs[simplexMap]("x")
				b.Do(Simp(
					Fwd(SingularSetDef),
					Fwd(simplicial_set.SimplicialFaceDef),
					Fwd(singular_set.SingularFace),
					Fwd(singular_set.SingularMapDef)))
				b.Do(Simp(Fwd(functions.NormalizeOnEqIff)))
				t := b.FixAs[point]("t")
				inSimplex := b.Assume()
				lands := b.Have(
					"δⁱ carries t into Δⁿ⁺¹",
					"euclidean_coface(i, t) ∈ euclidean_simplex(n + 1)",
					By(inSimplex, euclidean_simplex.CofaceSimplex.At(n, i, t)))
				b.Show(
					"both sides are f(x(δⁱ(t)))",
					Simp(Fwd(functions.ComposeApply)),
					Simp(Fwd(functions.NormalizeOnIn), Fwd(lands)),
					Refl())
			}))
		degeneracies := a.Have(
			"and with the degeneracies, read through sⁱ, which carries Δⁿ⁺¹ into Δⁿ for i ≤ n",
			Statement{
				Binders:    "∀n i:num. ∀x:((num → real) → A).",
				Hypotheses: []string{"i ≤ n"},
				Conclusion: "singular_map(f, n + 1, smooth_singular_set(M).s(n, i, x)) = " +
					"smooth_singular_set(N).s(n, i, singular_map(f, n, x))",
			},
			Derive(func(b *Argument) {
				n := b.FixAs[Nat]("n")
				i := b.FixAs[Nat]("i")
				b.FixAs[simplexMap]("x")
				atMost := b.Assume()
				b.Do(Simp(
					Fwd(SingularSetDef),
					Fwd(simplicial_set.SimplicialDegeneracyDef),
					Fwd(singular_set.SingularMapDef)))
				b.Do(Simp(Fwd(functions.NormalizeOnEqIff)))
				t := b.FixAs[point]("t")
				inSimplex := b.Assume()
				lands := b.Have(
					"sⁱ carries t into Δⁿ",
					"euclidean_codegeneracy(i, t) ∈ euclidean_simplex(n)",
					By(atMost, inSimplex, euclidean_simplex.CodegeneracySimplex.At(n, i, t)))
				b.Show(
					"both sides are f(x(sⁱ(t)))",
					Simp(Fwd(functions.ComposeApply)),
					Simp(Fwd(functions.NormalizeOnIn), Fwd(lands)),
					Refl())
			}))
		a.Show(
			"both sets are simplicial sets, and singular_map(f) carries "+
				"simplices to simplices, faces and degeneracies to theirs",
			By(simplices, faces, degeneracies, simplicial_set.SimplicialMap, SmoothSingularSimplicial))
	}),
})}

// SmoothSingularMap — a smooth map of manifolds induces a simplicial map of
// their smooth singular sets. f after a smooth simplex σ, normalized off its
// simplex, is a singular simplex, f being continuous, and it extends smoothly
// (SmoothExtensionCompose). The faces and the degeneracies are the singular
// set's, with which postcomposing with any map commutes (SingularMapFace,
// SingularMapDegeneracy).
var SmoothSingularMap = smoothSingularMapThm{family.Add(registry.ProofEntry{
	Name: "SmoothSingularMap",
	Key:  "prop_f849c8a3c3b9362",
	Build: family.Theorem(
		Statement{
			Binders:    "∀M:manifold_ops(A). ∀N:manifold_ops(B). ∀f:(A → B).",
			Hypotheses: []string{"smooth_manifold_map(M, N, f)"},
			Conclusion: "simplicial_map(smooth_singular_set(M), smooth_singular_set(N), singular_map(f))",
		},
		func(
			a *Argument,
			M *Expr[smooth_manifold.ManifoldOps[A]],
			N *Expr[smooth_manifold.ManifoldOps[B]],
			f *Arrow[A, B],
			smooth Fact,
		) {
			simplices := a.Have(
				"f after a smooth simplex of M, normalized off its simplex, is a smooth simplex of N",
				Statement{
					Binders:    "∀k:num. ∀σ:((num → real) → A).",
					Hypotheses: []string{"σ ∈ smooth_singular_simplices(M, k)"},
					Conclusion: "singular_map(f, k, σ) ∈ smooth_singular_simplices(N, k)",
				},
				Derive(func(b *Argument) {
					k := b.FixAs[Nat]("k")
					σ := b.FixAs[simplexMap]("σ")
					given := b.Conjuncts(
						b.Simplified(b.Assume(), Fwd(simplicesDef)),
						"σ is a singular k-simplex of M",
						"and extends smoothly")
					continuity := b.Have(
						"σ is continuous on Δᵏ",
						"continuous_map(subtopology(euclidean_topology(k + 1), euclidean_simplex(k)), M.topology, σ)",
						BySets(given[0], singular_set.SingularSimplicesDef, continuous.ContinuousHomSetDef))
					composite := b.Have(
						"so is f after σ, f being continuous",
						"continuous_map(subtopology(euclidean_topology(k + 1), euclidean_simplex(k)), N.topology, f ∘ σ)",
						By(smooth, smooth_manifold.SmoothMapContinuous, continuous.Compose.Read(continuity)))
					singular := b.Have(
						"f after σ, normalized off Δᵏ, the points of its subspace, is a singular k-simplex of N",
						"singular_map(f, k, σ) ∈ singular_simplices(N.topology, k)",
						Simp(Fwd(singular_set.SingularMapDef)),
						By(
							composite,
							singular_set.SingularSimplicesDef.At(b.TermAs[Set[Set[B]]]("N.topology"), k),
							euclidean_simplex.SimplexSpace.At(k),
							continuous.NormalizeHomSetIff.At(
								b.TermAs[Set[Set[point]]]("subtopology(euclidean_topology(k + 1), euclidean_simplex(k))"),
								b.TermAs[Set[Set[B]]]("N.topology"),
								b.TermAs[Fun[point, B]]("f ∘ σ"))))
					e, extends := b.UnpackAs[extensionPair](given[1], "e")
					extended := b.Have(
						"f after the extension e extends f after σ smoothly",
						"smooth_simplex_extension(N, k, singular_map(f, k, σ), (fst(e), f ∘ snd(e)))",
						By(smooth, extends, SmoothExtensionCompose.At(M, N, f, k, σ, e)))
					b.Show(
						"a singular simplex of N with a smooth extension is a smooth simplex of N",
						Simp(Fwd(simplicesDef)),
						BySets(singular, extended))
				}))
			faces := a.Have(
				"the faces are the singular set's, which postcomposing with f commutes with",
				"∀k i:num. ∀σ:((num → real) → A). "+
					"    singular_map(f, k, smooth_singular_set(M).d(k + 1, i, σ)) = "+
					"    smooth_singular_set(N).d(k + 1, i, singular_map(f, k + 1, σ))",
				Simp(Fwd(SingularSetDef)),
				By(At(
					singular_set.SingularMapFace,
					a.TermAs[Set[Set[A]]]("M.topology"),
					a.TermAs[Set[Set[B]]]("N.topology"),
					f)))
			degeneracies := a.Have(
				"and so are the degeneracies",
				Statement{
					Binders:    "∀k i:num. ∀σ:((num → real) → A).",
					Hypotheses: []string{"i ≤ k"},
					Conclusion: "singular_map(f, k + 1, smooth_singular_set(M).s(k, i, σ)) = " +
						"smooth_singular_set(N).s(k, i, singular_map(f, k, σ))",
				},
				Simp(Fwd(SingularSetDef)),
				By(At(
					singular_set.SingularMapDegeneracy,
					a.TermAs[Set[Set[A]]]("M.topology"),
					a.TermAs[Set[Set[B]]]("N.topology"),
					f)))
			a.Show(
				"both smooth singular sets are simplicial sets, and singular_map(f) "+
					"keeps smooth simplices and commutes with their faces and degeneracies",
				By(
					simplices,
					faces,
					degeneracies,
					SmoothSingularSimplicial.At(M),
					SmoothSingularSimplicial.At(N),
					SingularSetDef,
					At(
						simplicial_set.SimplicialMap,
						a.Term("smooth_singular_set(M)"),
						a.Term("smooth_singular_set(N)"),
						a.Term("singular_map(f)"))))
		}),
})}

// SmoothVertex — the constant 0-simplex at a point of a smooth manifold is a
// smooth simplex: the constant map at the point on all of ℝ¹, smooth
// (SmoothMapConstant), extends it (SmoothExtensionSimplex).
var SmoothVertex = smoothVertexThm{family.Add(registry.ProofEntry{
	Name: "SmoothVertex",
	Key:  "prop_e325177656fe405e",
	Build: family.Theorem(Statement{
		Binders:    "∀M:smooth_manifold_on(A). ∀x:A.",
		Hypotheses: []string{"x ∈ ⋃M.topology"},
		Conclusion: "normalize_on(euclidean_simplex(0), junk, λt:(num → real). x) ∈ " +
			"smooth_singular_set(M).simplices(0)",
	}, func(a *Argument, manifold Fact, x *Expr[A], inSpace Fact) {
		one := a.TermAs[Nat]("1")
		zero := a.TermAs[Nat]("0")
		lineOpen := a.Have(
			"the line ℝ¹ is open in itself",
			"{u:num → real | vec⟨1⟩(u)} ∈ euclidean_topology(1)",
			By(euclidean_topology.EuclideanSpaceOpen.At(one)))
		constant := a.Have(
			"the constant map at x is smooth on ℝ¹",
			"smooth_manifold_map(euclidean_open_manifold(1, {u:num → real | vec⟨1⟩(u)}), "+
				"    M, "+
				"    λy:(num → real). x)",
			By(
				manifold,
				inSpace,
				a.Have(
					"ℝ¹ is a smooth manifold",
					"smooth_manifold_on(euclidean_open_manifold(1, {u:num → real | vec⟨1⟩(u)}))",
					By(lineOpen, smooth_manifold.EuclideanOpenManifold)),
				smooth_manifold.SmoothMapConstant))
		holds := a.Have(
			"ℝ¹ holds Δ⁰",
			"euclidean_simplex(0) ⊆ {u:num → real | vec⟨1⟩(u)}",
			BySets(
				a.Have(
					"the vertex of Δ⁰ is a point of ℝ¹",
					"vec⟨1⟩(basis_vector(0))",
					By(At(vec_space.VecBasisVector, a.TermAs[Real]("&0"), a.TermAs[Real]("&1"), one, zero))),
				euclidean_simplex.SimplexZeroPoint))
		extension := a.Have(
			"the constant map on ℝ¹ extends the constant 0-simplex at x smoothly",
			"smooth_simplex_extension(M, "+
				"    0, "+
				"    normalize_on(euclidean_simplex(0), junk, λt:(num → real). x), "+
				"    ({u:num → real | vec⟨1⟩(u)}, λy:(num → real). x))",
			Simp(Fwd(simplexExtensionDef), Fwd(pairs.Fst), Fwd(pairs.Snd), Fwd(functions.NormalizeOnDef)),
			By(lineOpen, holds, constant))
		normalized := a.Have(
			"the constant 0-simplex is normalized off Δ⁰",
			"normalize_on(euclidean_simplex(0), "+
				"    junk, "+
				"    normalize_on(euclidean_simplex(0), junk, λt:(num → real). x)) = "+
				"normalize_on(euclidean_simplex(0), junk, λt:(num → real). x)",
			Simp(Fwd(functions.NormalizeOnDef)),
			Funext(),
			Basic())
		a.Show(
			"so it is a smooth 0-simplex",
			By(
				normalized,
				extension,
				SmoothExtensionSimplex,
				SingularSetDef,
				simplicial_set.SimplicialSimplicesDef))
	}),
})}
