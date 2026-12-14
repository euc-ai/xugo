// singular_set.go — the singular simplicial set. A face of a singular simplex
// of degree n + 1, or n + 2, reads it through a coface, normalized off the
// standard simplex one dimension down (SingularFace, SingularFacePlusTwo). The
// singular simplices form a simplicial set, and a continuous map induces a
// simplicial map, functorially. The singular simplices of a subspace are the
// space's with image inside it, so its singular set is the space's restricted
// to them. The simplices small for a family of sets, each with its image
// inside a member, form a simplicial set. The vertices are the constant maps
// at the points of the space, and it is a Kan complex, a horn of singular
// simplices being filled through a retraction of the standard simplex onto its
// horn. Its homotopy groups are simplicial/homotopy_group's, and the first is
// the fundamental group.

package singular_set

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/proofs/simplicial/homotopy_group"
	"github.com/euc-ai/xugo/library/proofs/simplicial/kan_complex"
	"github.com/euc-ai/xugo/library/proofs/simplicial/simplicial_set"
	"github.com/euc-ai/xugo/library/proofs/topology/continuous"
	"github.com/euc-ai/xugo/library/proofs/topology/fundamental_group"
	"github.com/euc-ai/xugo/library/proofs/topology/topological_space"
	"github.com/euc-ai/xugo/library/proofs/vector/euclidean_simplex"
	"github.com/euc-ai/xugo/library/proofs/vector/euclidean_topology"
	"github.com/euc-ai/xugo/library/registry"
)

// point is the Go type of a point of the spaces the standard simplices lie
// in, a real sequence: a singular simplex is a map from it.
type point = Fun[Nat, Real]

// SingularSimplicesMember — a singular n-simplex is a map continuous on Δⁿ,
// read as a subspace of ℝⁿ⁺¹, and normalized off it: the hom set holds the
// continuous maps normalized off the points of their source, which are the
// points of Δⁿ.
var SingularSimplicesMember = singularSimplicesMemberThm{family.Add(registry.ProofEntry{
	Name: "SingularSimplicesMember",
	Key:  "prop_ef65c2a0af854250",
	Build: family.Theorem("∀T:set(set(A)). ∀n:num. ∀σ:((num → real) → A). "+
		"    σ ∈ singular_simplices(T, n) ⇔ "+
		"    continuous_map(subtopology(euclidean_topology(n + 1), euclidean_simplex(n)), T, σ) ∧ "+
		"    normalize_on(euclidean_simplex(n), junk, σ) = σ",
		func(a *Argument, T *Expr[Set[Set[A]]], n *Expr[Nat], σ *Arrow[point, A]) {
			a.Show(
				"the hom set holds the continuous maps normalized off the points of their source, Δⁿ",
				Simp(
					Fwd(SingularSimplicesDef),
					Fwd(continuous.ContinuousHomSetDef),
					Fwd(euclidean_simplex.SimplexSpace)),
				SetTac())
		}),
})}

// SingularPrecompose — a singular p-simplex after a continuous map of
// ℝᵐ⁺¹ to ℝᵖ⁺¹ that carries Δᵐ into Δᵖ, normalized off Δᵐ, is a singular
// m-simplex: the map is continuous from the subspace Δᵐ to the subspace Δᵖ,
// so the composite is continuous on Δᵐ, and a continuous map normalized off
// its space lies in the hom set.
var SingularPrecompose = singularPrecomposeThm{family.Add(registry.ProofEntry{
	Name: "SingularPrecompose",
	Key:  "prop_ec7bf5909e296eb8",
	Build: family.Theorem(Statement{
		Binders: "∀T:set(set(A)). ∀m p:num. ∀g:((num → real) → num → real). ∀σ:((num → real) → A).",
		Hypotheses: []string{
			"continuous_map(euclidean_topology(m + 1), euclidean_topology(p + 1), g)",
			"∀t:(num → real). t ∈ euclidean_simplex(m) ⇒ g(t) ∈ euclidean_simplex(p)",
			"σ ∈ singular_simplices(T, p)",
		},
		Conclusion: "normalize_on(euclidean_simplex(m), junk, σ ∘ g) ∈ singular_simplices(T, m)",
		Abbrev: Abbrev{
			{Name: "simplex space", Text: "λk:num. " +
				"    subtopology(euclidean_topology(k + 1), euclidean_simplex(k))"},
		},
	},
		func(
			a *Argument,
			T *Expr[Set[Set[A]]],
			m, p *Expr[Nat],
			g *Arrow2[point, Nat, Real],
			σ *Arrow[point, A],
			continuousG, carries, singular Fact,
		) {
			spaceM := a.TermAs[Set[Set[point]]]("«simplex space»(m)")
			spaceP := a.TermAs[Set[Set[point]]]("«simplex space»(p)")
			between := a.Have(
				"g is continuous from the subspace Δᵐ to the subspace Δᵖ, its values on Δᵐ lying in Δᵖ",
				"continuous_map(«simplex space»(m), «simplex space»(p), g)",
				By(
					carries,
					continuousG,
					continuous.IntoSubtopology.At(
						spaceM,
						a.TermAs[Set[Set[point]]]("euclidean_topology(p + 1)"),
						g,
						a.TermAs[Set[point]]("euclidean_simplex(p)")),
					continuous.FromSubtopology.At(
						a.TermAs[Set[Set[point]]]("euclidean_topology(m + 1)"),
						a.TermAs[Set[Set[point]]]("euclidean_topology(p + 1)"),
						g,
						a.TermAs[Set[point]]("euclidean_simplex(m)")),
					euclidean_simplex.SimplexSpace.At(m)))
			a.Show(
				"σ is continuous on Δᵖ, so σ ∘ g is on Δᵐ, and normalized "+
					"off Δᵐ, the points of its subspace, it lies in the hom set",
				By(
					a.Simplified(singular, Fwd(SingularSimplicesMember)),
					between,
					continuous.Compose.At(spaceM, spaceP, g, T, σ),
					continuous.NormalizeHomSetIff.At(spaceM, T, a.TermAs[Fun[point, A]]("σ ∘ g")),
					SingularSimplicesDef.At(T, m),
					euclidean_simplex.SimplexSpace.At(m)))
		}),
})}

// SingularFace — the i-th face of a singular (n + 1)-simplex is the simplex
// read through the i-th coface, normalized off Δⁿ: the face map of the
// singular set at degree n + 1, its normalizing simplex Δ⁽ⁿ⁺¹⁾⁻¹ being Δⁿ.
var SingularFace = singularFaceThm{family.Add(registry.ProofEntry{
	Name: "SingularFace",
	Key:  "prop_3aad12818e010360",
	Build: family.Theorem(
		"∀T:set(set(A)). ∀n i:num. ∀σ:((num → real) → A). "+
			"    singular_set(T).d(n + 1, i, σ) = "+
			"    normalize_on(euclidean_simplex(n), junk, σ ∘ euclidean_coface(i))",
		func(a *Argument, T *Expr[Set[Set[A]]], n, i *Expr[Nat], σ *Arrow[point, A]) {
			a.Show(
				"the face map reads σ through δⁱ, normalized off Δ⁽ⁿ⁺¹⁾⁻¹ = Δⁿ",
				Simp(Fwd(SingularSetDef), Fwd(simplicial_set.SimplicialFaceDef)),
				ByArith())
		}),
})}

// SingularFacePlusTwo — the same reading of the i-th face of a singular
// (n + 2)-simplex, normalized off Δⁿ⁺¹, at the degree n + 2 a simplicial
// identity spells.
var SingularFacePlusTwo = singularFacePlusTwoThm{family.Add(registry.ProofEntry{
	Name: "SingularFacePlusTwo",
	Key:  "prop_7032605d211df0e4",
	Build: family.Theorem(
		"∀T:set(set(A)). ∀n i:num. ∀σ:((num → real) → A). "+
			"    singular_set(T).d(n + 2, i, σ) = "+
			"    normalize_on(euclidean_simplex(n + 1), junk, σ ∘ euclidean_coface(i))",
		func(a *Argument, T *Expr[Set[Set[A]]], n, i *Expr[Nat], σ *Arrow[point, A]) {
			a.Show(
				"the face map reads σ through δⁱ, normalized off Δ⁽ⁿ⁺²⁾⁻¹ = Δⁿ⁺¹",
				Simp(Fwd(SingularSetDef), Fwd(simplicial_set.SimplicialFaceDef)),
				ByArith())
		}),
})}

// InnerNormalizationUnseen — where g carries Δᵐ into Δᵖ, normalizing σ ∘ f
// off Δᵖ is not seen by its composite with g on Δᵐ: there both maps are
// σ(f(g(t))), the point g(t) lying in Δᵖ.
var InnerNormalizationUnseen = innerNormalizationUnseenThm{family.Add(registry.ProofEntry{
	Name: "InnerNormalizationUnseen",
	Key:  "prop_a2f44425087cdd38",
	Build: family.Theorem(Statement{
		Binders: "∀m p:num. ∀f g:((num → real) → num → real). ∀σ:((num → real) → A).",
		Hypotheses: []string{
			"∀t:(num → real). t ∈ euclidean_simplex(m) ⇒ g(t) ∈ euclidean_simplex(p)",
		},
		Conclusion: "normalize_on(euclidean_simplex(m), " +
			"    junk, " +
			"    normalize_on(euclidean_simplex(p), junk, σ ∘ f) ∘ g) = " +
			"normalize_on(euclidean_simplex(m), junk, σ ∘ f ∘ g)",
	},
		func(
			a *Argument,
			m, p *Expr[Nat],
			f, g *Arrow2[point, Nat, Real],
			σ *Arrow[point, A],
			carries Fact,
		) {
			agree := a.Have(
				"on Δᵐ both maps are σ(f(g(t))), the normalization on Δᵖ keeping σ ∘ f at g(t)",
				Statement{
					Binders: "∀t:(num → real).",
					Hypotheses: []string{
						"t ∈ euclidean_simplex(m)",
					},
					Conclusion: "(normalize_on(euclidean_simplex(p), junk, σ ∘ f) ∘ g)(t) = (σ ∘ f ∘ g)(t)",
				},
				Derive(func(b *Argument) {
					t := b.FixAs[point]("t")
					inM := b.Assume()
					b.Show(
						"g(t) lies in Δᵖ, where the normalized map is σ ∘ f",
						Simp(Fwd(functions.ComposeApply)),
						By(carries.At(t), inM, functions.NormalizeOnIn))
				}))
			a.Show(
				"maps that agree on Δᵐ normalize off it to one map",
				By(agree, functions.NormalizeOnEqIff))
		}),
})}

// equalComposites — where g₁ and g₂ carry Δᵐ into the simplices of
// dimensions p and q and f₁ ∘ g₁ = f₂ ∘ g₂, σ after f₁ normalized off Δᵖ
// and then after g₁, and σ after f₂ normalized off the other simplex and
// then after g₂, normalize off Δᵐ to one map: each is σ after the common
// composite, the inner normalization unseen.
var equalComposites = equalCompositesThm{family.Add(registry.ProofEntry{
	Name: "equalComposites",
	Key:  "prop_98771bc475ea1486",
	Build: family.Theorem(Statement{
		Binders: "∀m p q:num. ∀f₁ g₁ f₂ g₂:((num → real) → num → real). ∀σ:((num → real) → A).",
		Hypotheses: []string{
			"∀t:(num → real). t ∈ euclidean_simplex(m) ⇒ g₁(t) ∈ euclidean_simplex(p)",
			"∀t:(num → real). t ∈ euclidean_simplex(m) ⇒ g₂(t) ∈ euclidean_simplex(q)",
			"f₁ ∘ g₁ = f₂ ∘ g₂",
		},
		Conclusion: "normalize_on(euclidean_simplex(m), " +
			"    junk, " +
			"    normalize_on(euclidean_simplex(p), junk, σ ∘ f₁) ∘ g₁) = " +
			"normalize_on(euclidean_simplex(m), junk, normalize_on(euclidean_simplex(q), junk, σ ∘ f₂) ∘ g₂)",
	},
		func(
			a *Argument,
			m, p, q *Expr[Nat],
			f1, g1, f2, g2 *Arrow2[point, Nat, Real],
			σ *Arrow[point, A],
			carries1, carries2, composites Fact,
		) {
			a.Show(
				"each side is σ after its composite, normalized off Δᵐ, and the composites are one map",
				By(
					carries1,
					carries2,
					composites,
					At(InnerNormalizationUnseen, m, p, f1, g1, σ),
					At(InnerNormalizationUnseen, m, q, f2, g2, σ)))
		}),
})}

// identityComposite — where g carries Δⁿ into Δᵖ and f ∘ g is the
// identity, a map σ normalized off Δⁿ, after f, normalized off Δᵖ, then
// after g and normalized off Δⁿ, is σ again: the inner normalization
// unseen, it is σ normalized off Δⁿ, which σ already is.
var identityComposite = identityCompositeThm{family.Add(registry.ProofEntry{
	Name: "identityComposite",
	Key:  "prop_6f73a1d8ed751c99",
	Build: family.Theorem(Statement{
		Binders: "∀n p:num. ∀f g:((num → real) → num → real). ∀σ:((num → real) → A).",
		Hypotheses: []string{
			"normalize_on(euclidean_simplex(n), junk, σ) = σ",
			"∀t:(num → real). t ∈ euclidean_simplex(n) ⇒ g(t) ∈ euclidean_simplex(p)",
			"f ∘ g = λt:(num → real). t",
		},
		Conclusion: "normalize_on(euclidean_simplex(n), " +
			"    junk, " +
			"    normalize_on(euclidean_simplex(p), junk, σ ∘ f) ∘ g) = " +
			"σ",
	},
		func(
			a *Argument,
			n, p *Expr[Nat],
			f, g *Arrow2[point, Nat, Real],
			σ *Arrow[point, A],
			normalized, carries, identity Fact,
		) {
			a.Show(
				"the left side is σ after the identity, normalized off Δⁿ, which is σ",
				By(
					normalized,
					carries,
					identity,
					At(InnerNormalizationUnseen, n, p, f, g, σ),
					functions.ComposeApply))
		}),
})}

// SingularSimplicialSet — the singular simplices of a space form a
// simplicial set: a face or a degeneracy is the simplex after a continuous
// map of standard simplices carrying one into the other, normalized, so a
// singular simplex, and each simplicial identity is a cosimplicial identity
// precomposed, the normalization inside unseen on the smaller simplex.
var SingularSimplicialSet = singularSimplicialSetThm{family.Add(registry.ProofEntry{
	Name: "SingularSimplicialSet",
	Key:  "prop_4fcaffe8ea0156a7",
	Reading: "Holds for any family T. The coface δⁱ carries Δⁿ into Δⁿ⁺¹ for every i, the " +
		"codegeneracy sⁱ carries Δⁿ⁺¹ into Δⁿ only for i ≤ n: the axioms bound every degeneracy's index " +
		"by its dimension, and the singular set needs that bound. The face of a vertex is never read.",
	Build: family.Theorem("∀T:set(set(A)). simplicial_set(singular_set(T))",
		func(a *Argument, T *Expr[Set[Set[A]]]) {
			normalized := a.Have(
				"a singular simplex is its own normalization off its simplex",
				Statement{
					Binders: "∀n:num. ∀σ:((num → real) → A).",
					Hypotheses: []string{
						"σ ∈ singular_simplices(T, n)",
					},
					Conclusion: "normalize_on(euclidean_simplex(n), junk, σ) = σ",
				},
				By(SingularSimplicesMember))
			dimensions := a.Have(
				"a face of an (n + 1)-simplex is normalized off Δⁿ, and of an (n + 2)-simplex off Δⁿ⁺¹",
				"∀n:num. n + 1 - 1 = n ∧ n + 2 - 1 = n + 1",
				ByArith())
			a.Show(
				"the singular simplices with these faces and degeneracies satisfy the eight axioms",
				Simp(Fwd(simplicial_set.SimplicialSet), Fwd(SingularSetDef), Fwd(dimensions)),
				SplitConjAll(
					Case(
						"a face of a singular (n + 1)-simplex is a singular "+
							"n-simplex, δⁱ carrying Δⁿ continuously into Δⁿ⁺¹",
						ByArith(SingularPrecompose, euclidean_simplex.CofaceContinuous, euclidean_simplex.CofaceSimplex)),
					Case(
						"a degeneracy of a singular n-simplex is a singular (n + 1)-simplex, "+
							"the i-th codegeneracy, i ≤ n, carrying Δⁿ⁺¹ continuously into Δⁿ",
						ByArith(
							SingularPrecompose,
							euclidean_simplex.CodegeneracyContinuous,
							euclidean_simplex.CodegeneracySimplex)),
					Case(
						"d_i d_j = d_{j−1} d_i for i < j, precomposing δʲ ∘ δⁱ = δⁱ ∘ δʲ⁻¹",
						By(equalComposites, euclidean_simplex.CofaceSimplex, euclidean_simplex.CofaceCoface)),
					Case(
						"s_i s_j = s_{j+1} s_i for i ≤ j, precomposing sʲ ∘ sⁱ = sⁱ ∘ sʲ⁺¹",
						ByArith(
							equalComposites,
							euclidean_simplex.CodegeneracySimplex,
							euclidean_simplex.CodegeneracyCodegeneracy)),
					Case(
						"d_i s_j = s_{j−1} d_i for i < j, precomposing sʲ ∘ δⁱ = δⁱ ∘ sʲ⁻¹",
						ByArith(
							equalComposites,
							euclidean_simplex.CofaceSimplex,
							euclidean_simplex.CodegeneracySimplex,
							euclidean_simplex.CodegeneracyCofaceBelow)),
					Case(
						"d_i s_i is the identity, precomposing sⁱ ∘ δⁱ = id",
						By(
							identityComposite,
							normalized,
							euclidean_simplex.CofaceSimplex,
							euclidean_simplex.CodegeneracyCofaceIdentity)),
					Case(
						"d_{i+1} s_i is the identity, precomposing sⁱ ∘ δⁱ⁺¹ = id",
						By(
							identityComposite,
							normalized,
							euclidean_simplex.CofaceSimplex,
							euclidean_simplex.CodegeneracyCofaceIdentity)),
					Case(
						"d_i s_j = s_j d_{i−1} for i > j + 1, precomposing sʲ ∘ δⁱ = δⁱ⁻¹ ∘ sʲ",
						ByArith(
							equalComposites,
							euclidean_simplex.CofaceSimplex,
							euclidean_simplex.CodegeneracySimplex,
							euclidean_simplex.CodegeneracyCofaceAbove)),
				))
		}),
})}

// SingularMapSimplicial — a continuous map induces a simplicial map of the
// singular simplicial sets by postcomposing on each simplex and normalizing.
var SingularMapSimplicial = singularMapSimplicialThm{family.Add(registry.ProofEntry{
	Name: "SingularMapSimplicial",
	Key:  "prop_7f60ddf8ba6747c8",
	Reading: "Continuity of f is read only to make f ∘ σ a singular " +
		"simplex; faces and degeneracies commute with singular_map for any f.",
	Build: family.Theorem(Statement{
		Binders: "∀T:set(set(A)). ∀S:set(set(B)). ∀f:(A → B).",
		Hypotheses: []string{
			"continuous_map(T, S, f)",
		},
		Conclusion: "simplicial_map(singular_set(T), singular_set(S), singular_map(f))",
		Abbrev: Abbrev{
			{Name: "simplex space", Text: "λk:num. " +
				"    subtopology(euclidean_topology(k + 1), euclidean_simplex(k))"},
		},
	},
		func(
			a *Argument,
			T *Expr[Set[Set[A]]],
			S *Expr[Set[Set[B]]],
			f *Arrow[A, B],
			fContinuous continuous.ContinuousMapFact[on.T, on.S],
		) {
			simplices := a.Have(
				"f after a singular simplex of T, normalized off the simplex, is a singular simplex of S",
				Statement{
					Binders:    "∀k:num. ∀σ:((num → real) → A).",
					Hypotheses: []string{"σ ∈ singular_simplices(T, k)"},
					Conclusion: "singular_map(f, k, σ) ∈ singular_simplices(S, k)",
				},
				Derive(func(b *Argument) {
					k := b.FixAs[Nat]("k")
					σ := b.FixAs[Fun[point, A]]("σ")
					singular := b.Assume()
					space := b.TermAs[Set[Set[point]]]("«simplex space»(k)")
					composite := b.Have(
						"f after σ is continuous on the simplex",
						"continuous_map(«simplex space»(k), S, f ∘ σ)",
						By(
							singular,
							fContinuous,
							SingularSimplicesMember.At(T, k, σ),
							continuous.Compose.At(space, T, σ, S, f)))
					b.Show(
						"normalizing the composite off the simplex gives a singular simplex",
						Simp(Fwd(SingularMapDef)),
						By(
							composite,
							SingularSimplicesDef.At(S, k),
							euclidean_simplex.SimplexSpace.At(k),
							continuous.NormalizeHomSetIff.At(space, S, b.TermAs[Fun[point, B]]("f ∘ σ"))))
				}))
			a.Show(
				"the map carries simplices between the two singular "+
					"simplicial sets and commutes with faces and degeneracies",
				By(
					simplices,
					SingularSimplicialSet.At(T),
					SingularSimplicialSet.At(S),
					SingularSetDef,
					At(SingularMapFace, T, S, f),
					At(SingularMapDegeneracy, T, S, f),
					simplicial_set.SimplicialMap.At(
						a.TermAs[simplicial_set.SimplicialOps[Fun[point, A]]]("singular_set(T)"),
						a.TermAs[simplicial_set.SimplicialOps[Fun[point, B]]]("singular_set(S)"),
						a.TermAs[Fun2[Nat, Fun[point, A], Fun[point, B]]]("singular_map(f)"))))
		}),
})}

// SingularMapFace — postcomposing with any map commutes with the faces of
// singular simplices: on Δᵏ both sides are f after σ after the coface, which
// carries Δᵏ into Δᵏ⁺¹, where normalizing off Δᵏ⁺¹ is not seen, and both are
// junk off Δᵏ.
var SingularMapFace = singularMapFaceThm{family.Add(registry.ProofEntry{
	Name: "SingularMapFace",
	Key:  "prop_daa07c554d860880",
	Build: family.Theorem("∀T:set(set(A)). "+
		"∀S:set(set(B)). "+
		"∀f:(A → B). "+
		"∀k i:num. "+
		"∀σ:((num → real) → A). "+
		"    singular_map(f, k, singular_set(T).d(k + 1, i, σ)) = "+
		"    singular_set(S).d(k + 1, i, singular_map(f, k + 1, σ))",
		func(
			a *Argument,
			T *Expr[Set[Set[A]]],
			S *Expr[Set[Set[B]]],
			f *Arrow[A, B],
			k, i *Expr[Nat],
			σ *Arrow[point, A],
		) {
			degree := a.Have(
				"a face of a (k + 1)-simplex is a k-simplex",
				"k + 1 - 1 = k",
				ByArith())
			a.Show(
				"normalizing f after σ off Δᵏ⁺¹ is not seen on Δᵏ through the coface",
				Simp(Fwd(SingularSetDef), Fwd(SingularMapDef), Fwd(degree)),
				Simp(
					Fwd(functions.NormalizeOnComposeInner),
					Fwd(functions.NormalizeOnEqIff),
					Fwd(functions.ComposeApply)),
				By(euclidean_simplex.CofaceSimplex, functions.NormalizeOnIn))
		}),
})}

// SingularMapDegeneracy — postcomposing with any map commutes with the
// degeneracies of singular simplices: on Δᵏ⁺¹ both sides are f after σ after
// the i-th codegeneracy, i ≤ k, which carries Δᵏ⁺¹ into Δᵏ, where normalizing
// off Δᵏ is not seen, and both are junk off Δᵏ⁺¹.
var SingularMapDegeneracy = singularMapDegeneracyThm{family.Add(registry.ProofEntry{
	Name: "SingularMapDegeneracy",
	Key:  "prop_a7a609263287d379",
	Build: family.Theorem(Statement{
		Binders:    "∀T:set(set(A)). ∀S:set(set(B)). ∀f:(A → B). ∀k i:num. ∀σ:((num → real) → A).",
		Hypotheses: []string{"i ≤ k"},
		Conclusion: "singular_map(f, k + 1, singular_set(T).s(k, i, σ)) = " +
			"singular_set(S).s(k, i, singular_map(f, k, σ))",
	},
		func(
			a *Argument,
			T *Expr[Set[Set[A]]],
			S *Expr[Set[Set[B]]],
			f *Arrow[A, B],
			k, i *Expr[Nat],
			σ *Arrow[point, A],
			index Fact,
		) {
			a.Show(
				"normalizing f after σ off Δᵏ is not seen on Δᵏ⁺¹ through the codegeneracy",
				Simp(Fwd(SingularSetDef), Fwd(SingularMapDef)),
				Simp(
					Fwd(functions.NormalizeOnComposeInner),
					Fwd(functions.NormalizeOnEqIff),
					Fwd(functions.ComposeApply)),
				By(index, euclidean_simplex.CodegeneracySimplex, functions.NormalizeOnIn))
		}),
})}

// SingularMapIdentity — the identity map induces the identity on singular
// simplices: a singular simplex is normalized off the standard simplex,
// whose points as a subspace of ℝⁿ⁺¹ are its own, so the identity after
// it, normalized again, is the simplex itself.
var SingularMapIdentity = singularMapIdentityThm{family.Add(registry.ProofEntry{
	Name: "SingularMapIdentity",
	Key:  "prop_3d0e981f70e94a69",
	Reading: "σ a singular simplex is load-bearing: it is already normalized on Δⁿ; " +
		"for an arbitrary σ the left side is σ normalized, which differs from σ off Δⁿ.",
	Build: family.Theorem(Statement{
		Binders: "∀T:set(set(A)). ∀n:num. ∀σ:((num → real) → A).",
		Hypotheses: []string{
			"σ ∈ singular_simplices(T, n)",
		},
		Conclusion: "singular_map(identity_map, n, σ) = σ",
	}, func(
		a *Argument,
		T *Expr[Set[Set[A]]],
		n *Expr[Nat],
		σ *Expr[Fun[Fun[Nat, Real], A]],
		simplex Fact,
	) {
		normal := a.Conjuncts(
			a.Simplified(simplex, Fwd(SingularSimplicesDef), Fwd(continuous.ContinuousHomSetDef)),
			"σ is continuous on the simplex, a subspace of ℝⁿ⁺¹",
			"σ takes the junk value off the points of that subspace")[1]
		a.Show(
			"the identity after σ is σ, and those points being the "+
				"simplex's own, normalizing σ off the simplex leaves it as it is",
			Simp(Fwd(SingularMapDef), Fwd(functions.ComposeIdentity)),
			By(normal, euclidean_simplex.SimplexSpace.At(n)))
	}),
})}

// SingularMapCompose — a composite of maps induces the composite of the
// induced maps.
var SingularMapCompose = singularMapComposeThm{family.Add(registry.ProofEntry{
	Name:    "SingularMapCompose",
	Key:     "prop_a6c6dc5176ca4e0f",
	Reading: "No hypothesis: both sides are g(f(σ(t))) on Δⁿ and junk off it, for every σ.",
	Deps:    []registry.EntryLike{SingularMapDef},
	Build: family.Card(Statement{
		Binders:    "∀f:(A → B). ∀g:(B → C). ∀n:num. ∀σ:((num → real) → A).",
		Conclusion: "singular_map(g ∘ f, n, σ) = singular_map(g, n, singular_map(f, n, σ))",
	},
		"both sides are g(f(σ(t))) on the simplex and junk off it"),
})}

// SubspaceSingularSimplices — the singular simplices of the subspace on a
// subset are the singular simplices of the space whose image lies in the
// subset: the two hom sets, unfolded, ask the same of a map.
var SubspaceSingularSimplices = subspaceSingularSimplicesThm{family.Add(registry.ProofEntry{
	Name: "SubspaceSingularSimplices",
	Key:  "prop_c38121d6a83fb39f",
	Reading: "No hypothesis on u: u may reach outside ⋃T, " +
		"a simplex of the space taking its values in ⋃T already.",
	Build: family.Theorem("∀T:set(set(A)). ∀u:set(A). ∀n:num. "+
		"    singular_simplices(subtopology(T, u), n) = "+
		"    {σ:((num → real) → A) | σ ∈ singular_simplices(T, n) ∧ image(σ, euclidean_simplex(n)) ⊆ u}",
		func(a *Argument, T *Expr[Set[Set[A]]], u *Expr[Set[A]], n *Expr[Nat]) {
			a.Show(
				"a map is continuous into the subspace exactly when continuous "+
					"into T with its values on Δⁿ in u, and both sides normalize off Δⁿ",
				Simp(Fwd(set_basic.Extension), Fwd(SingularSimplicesDef), Fwd(continuous.ContinuousHomSetDef)),
				Simp(
					Fwd(continuous.IntoSubtopology),
					Fwd(euclidean_simplex.SimplexSpace),
					Fwd(set_image.ImageSubsetIff)),
				SetTac())
		}),
})}

// SubspaceSingularSet — the singular set of the subspace on a subset is the
// singular set of the space restricted to the simplices whose image lies in
// the subset: the two records carry the same faces and degeneracies, which
// read no topology, and their n-simplices agree by SubspaceSingularSimplices.
var SubspaceSingularSet = subspaceSingularSetThm{family.Add(registry.ProofEntry{
	Name: "SubspaceSingularSet",
	Key:  "prop_f2d800a2db26cb81",
	Reading: "An equation of records, not only of simplices: the faces and degeneracies of the two " +
		"agree at every map σ, a simplex or not. No hypothesis on U, as for SubspaceSingularSimplices.",
	Build: family.Theorem("∀T:set(set(A)). ∀U:set(A). "+
		"    singular_set(subtopology(T, U)) = singular_restricted_set(singular_set(T), U)",
		func(a *Argument, T *Expr[Set[Set[A]]], U *Expr[Set[A]]) {
			a.Show(
				"the two records unfold to the same faces, degeneracies and simplices",
				Simp(Fwd(SingularSetDef), Fwd(RestrictedSetDef), Fwd(SubspaceSingularSimplices)),
				Refl())
		}),
})}

// SmallSetSimplicial — the singular simplices small for a family of sets,
// each with its image inside a member, form a simplicial set under the
// faces and degeneracies of the singular set. A face or a degeneracy of a
// simplex is the simplex after a continuous map of standard simplices
// carrying the smaller simplex into the larger, normalized off it: a
// singular simplex again, whose image on its simplex lies in the image of
// the first, so inside the same member.
var SmallSetSimplicial = smallSetSimplicialThm{family.Add(registry.ProofEntry{
	Name: "SmallSetSimplicial",
	Key:  "prop_aa78b152f4196a13",
	Build: family.Theorem(Statement{
		Binders:    "∀T 𝒰:set(set(A)).",
		Conclusion: "simplicial_set(«small»)",
		Abbrev: Abbrev{
			{Name: "small", Text: "singular_small_set(singular_set(T), 𝒰)"},
		},
	},
		func(a *Argument, T, 𝒰 *Expr[Set[Set[A]]]) {
			precompose := a.Have(
				"a small simplex after a continuous map of standard "+
					"simplices carrying Δᵐ into Δᵖ, normalized off Δᵐ, is small",
				Statement{
					Binders: "∀m p:num. ∀g:((num → real) → num → real). ∀σ:((num → real) → A).",
					Hypotheses: []string{
						"continuous_map(euclidean_topology(m + 1), euclidean_topology(p + 1), g)",
						"∀t:(num → real). t ∈ euclidean_simplex(m) ⇒ g(t) ∈ euclidean_simplex(p)",
						"σ ∈ «small».simplices(p)",
					},
					Conclusion: "normalize_on(euclidean_simplex(m), junk, σ ∘ g) ∈ «small».simplices(m)",
				},
				Derive(func(b *Argument) {
					m, p := b.FixAs[Nat]("m"), b.FixAs[Nat]("p")
					g := b.FixAs[Fun2[point, Nat, Real]]("g")
					σ := b.FixAs[Fun[point, A]]("σ")
					given := b.Conjuncts(
						b.Assume(),
						"g is continuous",
						"g carries Δᵐ into Δᵖ",
						"σ is small")
					small := b.Conjuncts(
						b.Simplified(given[2], Fwd(SmallSetDef)),
						"σ is a singular p-simplex",
						"some member of 𝒰 holds its image")
					_, member := b.UnpackAs[Set[A]](small[1], "U")
					inU := b.Conjuncts(
						member,
						"U is a member of 𝒰",
						"σ takes Δᵖ into U")
					inside := b.Have(
						"so σ ∘ g, normalized off Δᵐ, takes Δᵐ into U, g taking it into Δᵖ",
						"image(normalize_on(euclidean_simplex(m), junk, σ ∘ g), euclidean_simplex(m)) ⊆ U",
						By(given[1], inU[1], set_image.ImageSubsetIff, functions.NormalizeOnIn, functions.ComposeApply))
					b.Show(
						"it is a singular m-simplex with its image inside the member U",
						Simp(Fwd(SmallSetDef)),
						By(given[0], given[1], small[0], inU[0], inside, SingularPrecompose.At(T, m, p, g, σ)))
				}))
			sub := a.Have(
				"the small simplices are closed under the faces and the degeneracies of the singular set",
				"sub_simplicial_set(singular_set(T), «small».simplices)",
				Simp(Fwd(simplicial_set.SubSimplicialSetDef)),
				SplitConjAll(
					Case(
						"each is a singular simplex",
						BySets()),
					Case(
						"a face of a small (n + 1)-simplex is small, δⁱ carrying Δⁿ continuously into Δⁿ⁺¹",
						ByArith(precompose, euclidean_simplex.CofaceContinuous, euclidean_simplex.CofaceSimplex)),
					Case(
						"a degeneracy of a small n-simplex is small, the i-th "+
							"codegeneracy, i ≤ n, carrying Δⁿ⁺¹ continuously into Δⁿ",
						ByArith(
							precompose,
							euclidean_simplex.CodegeneracyContinuous,
							euclidean_simplex.CodegeneracySimplex)),
				))
			restricted := a.Have(
				"with the faces and degeneracies of the singular set, the "+
					"small simplices are the singular set restricted to them",
				"«small» = restrict_simplicial_set(singular_set(T), «small».simplices)",
				Simp(Fwd(SmallSetDef), Fwd(simplicial_set.RestrictSimplicialSetDef)),
				Refl())
			a.Show(
				"a sub-simplicial set of the singular set, which is a simplicial set, is one",
				By(restricted, sub, SingularSimplicialSet.At(T), simplicial_set.SubSimplicialSet))
		}),
})}

// SingularVertex — the singular 0-simplices are the constant maps at the
// points of the space, each normalized off Δ⁰: Δ⁰ is the one point e₀, so a
// singular 0-simplex is the constant at its value there, which continuity
// puts in the space, and a constant map at a point of the space is
// continuous.
var SingularVertex = singularVertexThm{family.Add(registry.ProofEntry{
	Name: "SingularVertex",
	Key:  "prop_67e1c26147c02f59",
	Reading: "Δ⁰ = {e₀}, whose subspace topology is {∅, {e₀}}, so a map from it is continuous " +
		"exactly when its value is a point of the space. For the empty space both sides are false.",
	Build: family.Theorem(Statement{
		Binders: "∀T:set(set(A)). ∀σ:((num → real) → A).",
		Conclusion: "σ ∈ singular_simplices(T, 0) ⇔ " +
			"∃x:A. x ∈ ⋃T ∧ σ = normalize_on(euclidean_simplex(0), junk, λt:(num → real). x)",
		Abbrev: Abbrev{
			{Name: "simplex space", Text: "λk:num. " +
				"    subtopology(euclidean_topology(k + 1), euclidean_simplex(k))"},
		},
	},
		func(a *Argument, T *Expr[Set[Set[A]]], σ *Arrow[point, A]) {
			zero := a.TermAs[Nat]("0")
			source := a.TermAs[Set[Set[point]]]("«simplex space»(0)")
			e := a.TermAs[point]("basis_vector(0)")
			only := a.Have(
				"Δ⁰ is the one point e₀",
				"∀t:(num → real). t ∈ euclidean_simplex(0) ⇔ t = basis_vector(0)",
				Simp(Fwd(euclidean_simplex.SimplexZeroPoint), Fwd(set_basic.InSing)),
				Basic())
			a.Iff()
			a.Forward(
				"a singular 0-simplex is the constant at its value at e₀, a point of the space",
				func(b *Argument, singular Fact) {
					homSet := b.Conjuncts(
						b.Unfolded(b.Unfolded(singular, SingularSimplicesDef), continuous.ContinuousHomSetDef),
						"σ is continuous on the subspace Δ⁰",
						"σ is normalized off the points of Δ⁰")
					b.Take(σ.Apply(e))
					b.Show(
						"σ(e₀) is a point of the space, and σ is the constant σ(e₀) on Δ⁰",
						SplitConjAll(
							Case(
								"σ carries e₀, a point of its source Δ⁰, into the space",
								By(
									homSet[0],
									only.At(e),
									continuous.ContinuousMap.At(source, T, σ),
									euclidean_simplex.SimplexSpace.At(zero))),
							Case(
								"σ agrees on Δ⁰, the one point e₀, with the constant σ(e₀), and is normalized off it",
								By(
									homSet[1],
									only,
									functions.NormalizeOnEqIff.At(
										b.TermAs[Set[point]]("euclidean_simplex(0)"),
										b.TermAs[A]("junk"),
										σ,
										b.TermAs[Fun[point, A]]("λt:(num → real). σ(basis_vector(0))")),
									euclidean_simplex.SimplexSpace.At(zero)))))
				})
			a.Backward(
				"a constant map at a point of the space is continuous "+
					"on Δ⁰, and normalized off it a singular 0-simplex",
				func(b *Argument, constant Fact) {
					_, given := b.UnpackAs[A](constant, "x")
					parts := b.Conjuncts(
						given,
						"x is a point of the space",
						"σ is the constant at x, normalized off Δ⁰")
					continuity := b.Have(
						"the constant map at x is continuous on the subspace Δ⁰, a subspace of a topology",
						"continuous_map(«simplex space»(0), T, λt:(num → real). x)",
						By(
							parts[0],
							continuous.Constant,
							topological_space.SubtopologyTopology,
							euclidean_topology.EuclideanTopology))
					b.Show(
						"normalized off Δ⁰, the points of its source, it lies in the hom set",
						parts[1].Rw(),
						By(
							continuity,
							SingularSimplicesDef.At(T, zero),
							continuous.NormalizeHomSetIff.At(
								source,
								T,
								b.TermAs[Fun[point, A]]("λt:(num → real). x")),
							euclidean_simplex.SimplexSpace.At(zero)))
				})
		}),
})}

// SingularKan — the singular simplicial set of a space is a Kan complex.
var SingularKan = singularKanThm{family.Add(registry.ProofEntry{
	Name: "SingularKan",
	Key:  "prop_2fbfc7b8366582de",
	Reading: "No axiom on T: the pasting is on the horn of Δⁿ⁺¹. For " +
		"the empty space no horn exists, every horn having at least one face.",
	Deps: []registry.EntryLike{
		SingularSimplicialSet,
		kan_complex.KanComplex,
		euclidean_simplex.HornRetraction,
		euclidean_simplex.CofaceImage,
		euclidean_simplex.CodegeneracyCofaceIdentity,
		euclidean_simplex.CodegeneracyContinuous,
		continuous.FiniteClosedPasting,
		continuous.RetractOfDef,
		euclidean_simplex.SimplexSpace,
	},
	Build: family.Card(Statement{
		Binders:    "∀T:set(set(A)).",
		Conclusion: "kan_complex(singular_set(T))",
	},
		"a horn of singular n-simplices yᵢ, i ≠ k, defines one map on the horn of Δⁿ⁺¹: on "+
			"the face where coordinate i vanishes, the image of the i-th coface (CofaceImage), it "+
			"is yᵢ after deleting coordinate i, the codegeneracy sⁱ for i ≤ n and sⁿ for the last "+
			"face (CodegeneracyCofaceIdentity, CodegeneracyContinuous); the horn condition makes "+
			"the pieces agree where faces meet, and the faces are finitely many closed sets, so "+
			"the map is continuous (FiniteClosedPasting). The filler is that map after the "+
			"retraction of Δⁿ⁺¹ onto the horn (HornRetraction), normalized; its i-th face is yᵢ"),
})}

// FundamentalGroupSingular — the fundamental group of a space at a point is
// isomorphic to the first homotopy group of its singular simplicial set at
// the vertex of the point.
var FundamentalGroupSingular = fundamentalGroupSingularThm{family.Add(registry.ProofEntry{
	Name: "FundamentalGroupSingular",
	Key:  "prop_d9a1422d84415f9a",
	Reading: "x ∈ ⋃T makes «vertex» a 0-simplex and both records groups. The two products agree in " +
		"order: a 2-simplex with faces x at 2 and y at 0 has face 1 homotopic to the join of x and y.",
	Deps: []registry.EntryLike{
		SingularKan,
		SingularVertex,
		homotopy_group.GroupOn,
		homotopy_group.MulClass,
		homotopy_group.ClassEqIff,
		fundamental_group.FundamentalGroupOn,
		fundamental_group.FundamentalGroupMember,
		fundamental_group.PathClassEq,
		fundamental_group.PathClassJoinClass,
	},
	Build: family.Card(Statement{
		Binders: "∀T:set(set(A)). ∀x:A.",
		Hypotheses: []string{
			"x ∈ ⋃T",
		},
		Conclusion: "∃φ:(set(real → A) → set((num → real) → A)). " +
			"    group_isomorphism(fundamental_group(T, x), " +
			"        mk_group(simplicial_homotopy_mul(singular_set(T), «vertex», 1), " +
			"            simplicial_homotopy_unit(singular_set(T), «vertex», 1), " +
			"            simplicial_homotopy_inv(singular_set(T), «vertex», 1), " +
			"            simplicial_homotopy_group(singular_set(T), «vertex», 1)), " +
			"        φ)",
		Abbrev: Abbrev{
			{Name: "vertex", Text: "normalize_on(euclidean_simplex(0), junk, λt:(num → real). x)"},
		},
	},
		"a loop g at x gives the singular 1-simplex t ↦ g(t₁) on Δ¹, an edge from the vertex of x to "+
			"itself, and every such edge is one, so loops and spheres correspond; a homotopy of loops "+
			"with the ends held, cut along the diagonal of the square, gives a 2-simplex witnessing the "+
			"simplicial homotopy, and a 2-simplex gives a homotopy through the triangle; a product filler "+
			"of two edges is a 2-simplex whose third edge is homotopic to their join, so φ, the class of "+
			"the loop to the class of its edge, is a homomorphism (MulClass), and it is one to one and "+
			"onto by the two directions of the correspondence of homotopies (ClassEqIff, PathClassEq)"),
})}
