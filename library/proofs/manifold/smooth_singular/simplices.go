// Smooth singular simplices and the smooth singular set. A smooth simplex is
// a singular simplex that extends smoothly to an open neighbourhood of its
// standard simplex, so the smooth simplices of each degree lie among the
// singular ones (SmoothSimplexSingular); read through a linear map carrying
// one standard simplex into another, and normalized off the source simplex, a
// smooth simplex stays smooth (SmoothPrecompose). The faces and degeneracies
// of the singular set are such readings, through the cofaces and the
// codegeneracies, so the smooth simplices with them are a simplicial subset of
// the singular set (SmoothSingularSet) and a simplicial set
// (SmoothSingularSimplicial); a reading through an affine simplex is another
// (SmoothThroughAffineSimplex). On an open submanifold the smooth singular set
// is the manifold's restricted to it (OpenSubmanifoldSingularSet), and a
// smooth map induces a simplicial map of smooth singular sets
// (SmoothSingularMap).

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
	"github.com/euc-ai/xugo/library/proofs/vector/euclidean_simplex"
	"github.com/euc-ai/xugo/library/proofs/vector/euclidean_topology"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_smooth"
	"github.com/euc-ai/xugo/library/registry"
)

// A point of ℝᵏ⁺¹, a map of such points, a singular simplex, an extension
// of one (its open domain and its map), and an atlas.
type (
	point         = Fun[Nat, Real]
	pointMap      = Fun2[point, Nat, Real]
	simplexMap    = Fun[point, A]
	extensionPair = Prod[Set[point], simplexMap]
	atlas         = Set[Prod[Set[A], Fun2[A, Nat, Real]]]
)

// SmoothSimplexSingular — a smooth singular simplex is a singular simplex:
// the smooth simplices of each degree are the singular ones that extend
// smoothly.
var SmoothSimplexSingular = smoothSimplexSingularThm{family.Add(registry.ProofEntry{
	Name: "SmoothSimplexSingular",
	Key:  "prop_ece118114af80395",
	Build: family.Theorem("∀n:num. ∀T:set(set(A)). ∀𝒜:set(prod(set(A), A → num → real)). ∀k:num. "+
		"    smooth_singular_set⟨n⟩(T, 𝒜).simplices(k) ⊆ singular_simplices(T, k)",
		func(
			a *Argument,
			n *Expr[Nat],
			T *Expr[Set[Set[A]]],
			𝒜 *Expr[atlas],
			k *Expr[Nat],
		) {
			a.Show(
				"the smooth simplices of degree k are the singular ones that extend smoothly",
				Simp(Fwd(SingularSetDef), Fwd(simplicesDef)),
				BySets())
		}),
})}

// SmoothPrecompose — a smooth p-simplex read through a linear map of ℝᵐ⁺¹
// to ℝᵖ⁺¹ that carries Δᵐ into Δᵖ, normalized off Δᵐ, is a smooth
// m-simplex. It is a singular m-simplex by SingularPrecompose; and where σ
// extends to a smooth map on an open U ⊇ Δᵖ, the preimage V of U under the
// map is open and holds Δᵐ, the map is smooth from V into U, being linear,
// and the extension after it is a smooth map on V agreeing on Δᵐ with σ
// read through the map.
var SmoothPrecompose = smoothPrecomposeThm{family.Add(registry.ProofEntry{
	Name: "SmoothPrecompose",
	Key:  "prop_7ad5b230b3799725",
	Build: family.Theorem(Statement{
		Binders: "∀n:num. " +
			"∀T:set(set(A)). " +
			"∀𝒜:set(prod(set(A), A → num → real)). " +
			"∀m p:num. " +
			"∀g:((num → real) → num → real). " +
			"∀σ:((num → real) → A).",
		Hypotheses: []string{
			"vec_linear(g)",
			"continuous_map(euclidean_topology(m + 1), euclidean_topology(p + 1), g)",
			"∀t:(num → real). t ∈ euclidean_simplex(m) ⇒ g(t) ∈ euclidean_simplex(p)",
			"σ ∈ smooth_singular_simplices⟨n⟩(T, 𝒜, p)",
		},
		Conclusion: "normalize_on(euclidean_simplex(m), junk, σ ∘ g) ∈ " +
			"smooth_singular_simplices⟨n⟩(T, 𝒜, m)",
	}, func(
		a *Argument,
		n *Expr[Nat],
		T *Expr[Set[Set[A]]],
		𝒜 *Expr[atlas],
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
			"normalize_on(euclidean_simplex(m), junk, σ ∘ g) ∈ singular_simplices(T, m)",
			By(continuity, carries, given[0], singular_set.SingularPrecompose.At(T, m, p, g, σ)))
		_, extends := a.UnpackAs[extensionPair](given[1], "e")
		extension := a.Conjuncts(
			a.Unfolded(extends, simplexExtensionDef),
			"the extension's domain U is open in ℝᵖ⁺¹",
			"U holds Δᵖ",
			"the extension is smooth on U",
			"and it agrees with σ on Δᵖ")
		U := a.TermAs[Set[point]]("fst(e)")
		_, VDef := a.LetAs[Set[point]]("V", "preimage_on(⋃euclidean_topology(m + 1), g, fst(e))")
		open := a.Have(
			"the preimage V of U under g is open in ℝᵐ⁺¹, g being continuous",
			"V ∈ euclidean_topology(m + 1)",
			By(Normalized, VDef, extension[0], continuous.PreimageOpen.Read(continuity).AsFact().At(U)))
		landing := a.Have(
			"g carries ℝᵐ⁺¹ into ℝᵖ⁺¹",
			"∀u:(num → real). vec⟨m + 1⟩(u) ⇒ vec⟨p + 1⟩(g(u))",
			BySets(continuous.MapsInto.Read(continuity), euclidean_topology.EuclideanSpace))
		inside := a.Have(
			"and V into U",
			"image(g, V) ⊆ fst(e)",
			BySets(VDef))
		smoothOnV := a.Have(
			"so g, linear, is smooth on V",
			"vec_smooth_map_on⟨m + 1, p + 1⟩(V, g)",
			By(open, linear, landing, euclidean_topology.OpenSubsetSpace, vec_smooth.LinearSmoothMap))
		into := a.Have(
			"and smooth from V into U",
			"smooth_manifold_map⟨m + 1, p + 1⟩(subtopology(euclidean_topology(m + 1), V), "+
				"    euclidean_atlas(V), "+
				"    subtopology(euclidean_topology(p + 1), fst(e)), "+
				"    euclidean_atlas(fst(e)), "+
				"    g)",
			By(open, extension[0], inside, smoothOnV, smooth_manifold.SmoothMapEuclidean))
		composite := a.Have(
			"and the extension after g is smooth on V",
			"smooth_manifold_map⟨m + 1, n⟩(subtopology(euclidean_topology(m + 1), V), "+
				"    euclidean_atlas(V), "+
				"    T, "+
				"    𝒜, "+
				"    snd(e) ∘ g)",
			By(into, extension[2], smooth_manifold.SmoothMapCompose))
		contains := a.Have(
			"V holds Δᵐ, which g carries into Δᵖ ⊆ U",
			"euclidean_simplex(m) ⊆ V",
			BySets(
				VDef,
				carries,
				extension[1],
				euclidean_topology.EuclideanSpace.At(a.TermAs[Nat]("m + 1")),
				euclidean_simplex.EuclideanSimplexDef.At(m)))
		agree := a.Have(
			"on Δᵐ the extension after g agrees with σ read through g",
			Statement{
				Binders:    "∀y:(num → real).",
				Hypotheses: []string{"y ∈ euclidean_simplex(m)"},
				Conclusion: "(snd(e) ∘ g)(y) = normalize_on(euclidean_simplex(m), junk, σ ∘ g, y)",
			},
			By(Normalized, carries, extension[3], functions.NormalizeOnIn, functions.ComposeApply))
		extended := a.Have(
			"so (V, snd(e) ∘ g) extends σ read through g smoothly",
			"smooth_simplex_extension⟨n⟩(T, "+
				"    𝒜, "+
				"    m, "+
				"    normalize_on(euclidean_simplex(m), junk, σ ∘ g), "+
				"    (V, snd(e) ∘ g))",
			Simp(Fwd(simplexExtensionDef), Fwd(pairs.Fst), Fwd(pairs.Snd)),
			By(open, contains, composite, agree))
		a.Show(
			"a singular m-simplex with a smooth extension is a smooth m-simplex",
			Simp(Fwd(simplicesDef)),
			BySets(singular, extended))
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
	Key:  "prop_8f8ed39391313973",
	Reading: "No manifold hypothesis: where (T, 𝒜) is no manifold, no " +
		"map into it is a smooth manifold map, so there are no smooth " +
		"simplices and the smooth singular set is the empty simplicial subset.",
	Build: family.Theorem(
		Statement{
			Binders:    "∀n:num. ∀T:set(set(A)). ∀𝒜:set(prod(set(A), A → num → real)).",
			Conclusion: "simplicial_subset(singular_set(T), smooth_singular_set⟨n⟩(T, 𝒜))",
		},
		func(a *Argument, n *Expr[Nat], T *Expr[Set[Set[A]]], 𝒜 *Expr[atlas]) {
			precompose := At(SmoothPrecompose, n, T, 𝒜)
			sub := a.Have(
				"the smooth simplices are closed under the faces and the degeneracies of the singular set",
				"sub_simplicial_set(singular_set(T), smooth_singular_simplices⟨n⟩(T, 𝒜))",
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
				"smooth_singular_set⟨n⟩(T, 𝒜) = "+
					"restrict_simplicial_set(singular_set(T), smooth_singular_simplices⟨n⟩(T, 𝒜))",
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
	Key:  "prop_e9c30633f069cd65",
	Build: family.Theorem(
		"∀n:num. ∀T:set(set(A)). ∀𝒜:set(prod(set(A), A → num → real)). "+
			"    simplicial_set(smooth_singular_set⟨n⟩(T, 𝒜))",
		func(a *Argument, n *Expr[Nat], T *Expr[Set[Set[A]]], 𝒜 *Expr[atlas]) {
			a.Show(
				"a simplicial subset of the singular set, a simplicial set, is one",
				By(
					SmoothSingularSet.At(n, T, 𝒜),
					singular_set.SingularSimplicialSet.At(T),
					simplicial_set.SimplicialSubsetSimplicial))
		}),
})}

// SmoothThroughAffineSimplex — a smooth k-simplex read through an affine
// m-simplex of Δᵏ is a smooth m-simplex: the affine map of the vertices is
// linear, continuous from ℝᵐ⁺¹ to ℝᵏ⁺¹ and carries Δᵐ into Δᵏ, so σ after it,
// normalized off Δᵐ, is smooth (SmoothPrecompose).
var SmoothThroughAffineSimplex = smoothThroughAffineSimplexThm{family.Add(registry.ProofEntry{
	Name: "SmoothThroughAffineSimplex",
	Key:  "prop_de77ea1159ff7170",
	Build: family.Theorem(Statement{
		Binders: "∀n:num. " +
			"∀T:set(set(A)). " +
			"∀𝒜:set(prod(set(A), A → num → real)). " +
			"∀k m:num. " +
			"∀σ:((num → real) → A). " +
			"∀w:(num → num → real).",
		Hypotheses: []string{
			"σ ∈ smooth_singular_simplices⟨n⟩(T, 𝒜, k)",
			"w ∈ affine_simplices(euclidean_simplex(k), m)",
		},
		Conclusion: "singular_affine_simplex(σ, m, w) ∈ smooth_singular_simplices⟨n⟩(T, 𝒜, m)",
	}, func(
		a *Argument,
		n *Expr[Nat],
		T *Expr[Set[Set[A]]],
		𝒜 *Expr[atlas],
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
				SmoothPrecompose.At(n, T, 𝒜, m, k, a.TermAs[pointMap]("affine_map(m, w)"), σ)))
	}),
})}

var OpenSubmanifoldSingularSet = openSubmanifoldSingularSetThm{family.Add(registry.ProofEntry{
	Name: "OpenSubmanifoldSingularSet",
	Key:  "prop_f11b959c6c97a4c9",
	Deps: []registry.EntryLike{
		SingularSetDef,
		simplicesDef,
		simplexExtensionDef,
		singular_set.RestrictedSetDef,
		singular_set.SubspaceSingularSimplices,
		smooth_manifold.SmoothOpenInclusion,
		smooth_manifold.SmoothMapCompose,
		smooth_manifold.SmoothMapRestrict,
	},
	Build: family.Card(
		Statement{
			Binders:    "∀n:num. ∀T:set(set(A)). ∀𝒜:set(prod(set(A), A → num → real)). ∀W:set(A).",
			Hypotheses: []string{"smooth_manifold⟨n⟩(T, 𝒜)", "W ∈ T"},
			Conclusion: "smooth_singular_set⟨n⟩(subtopology(T, W), open_submanifold_atlas⟨n⟩(T, 𝒜, W)) = " +
				"singular_restricted_set(smooth_singular_set⟨n⟩(T, 𝒜), W)",
		},
		"The face and degeneracy maps do not read the space. A smooth extension into W is one into "+
			"the manifold through the smooth open inclusion. Conversely, shrink an extension's open "+
			"domain to the preimage of W: it is open, still contains the simplex, and maps into W."),
})}

var SmoothSingularMap = smoothSingularMapThm{family.Add(registry.ProofEntry{
	Name: "SmoothSingularMap",
	Key:  "prop_77ffbcd90f800802",
	Deps: []registry.EntryLike{SmoothSingularSet},
	Build: family.Card(
		Statement{
			Binders: "∀n:num. " +
				"∀T:set(set(A)). " +
				"∀𝒜:set(prod(set(A), A → num → real)). " +
				"∀m:num. " +
				"∀S:set(set(B)). " +
				"∀ℬ:set(prod(set(B), B → num → real)). " +
				"∀f:(A → B).",
			Hypotheses: []string{"smooth_manifold_map⟨n, m⟩(T, 𝒜, S, ℬ, f)"},
			Conclusion: "simplicial_map(smooth_singular_set⟨n⟩(T, 𝒜), " +
				"    smooth_singular_set⟨m⟩(S, ℬ), " +
				"    singular_map(f))",
		},
		"Compose a simplex extension with the smooth map. Normalization changes only values "+
			"outside the simplex, and postcomposition commutes with its faces and degeneracies."),
})}
