// subdivision.go — a singular simplex read through an affine simplex of
// its own standard simplex: the vertex list w of an affine m-simplex in Δᵏ
// realized as a map Δᵐ → Δᵏ, then the singular k-simplex σ after it,
// normalized off Δᵐ. It is a singular m-simplex; its faces are σ read
// through the faces of w; read through a face of σ it is σ read through the
// coface of the vertices; the standard vertices give σ back; read through
// a second affine simplex it is σ read through the composite; and its image
// lies in that of σ, which keeps a small simplex small.
//
// Singular barycentric subdivision is built on it: the subdivision of a
// singular k-simplex σ is the barycentric subdivision of Δᵏ, a chain of
// affine simplices, pushed forward along w ↦ σ read through w, and its
// homotopy likewise. Reading through σ commutes with the boundary and turns
// the subdivision of an affine simplex into the subdivision of σ read
// through it, so the affine chain identities of Δᵏ⁺¹ carry over: the
// subdivision is a chain map, the homotopy a chain homotopy between it and
// the identity, and both stay among the simplices of any family closed under
// reading through affine simplices, inside the image of σ.

package singular_homology

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/free_module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_monus"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/simplicial/affine_subdivision"
	"github.com/euc-ai/xugo/library/proofs/simplicial/simplicial_chain"
	"github.com/euc-ai/xugo/library/proofs/simplicial/simplicial_set"
	"github.com/euc-ai/xugo/library/proofs/simplicial/singular_set"
	"github.com/euc-ai/xugo/library/proofs/vector/euclidean_simplex"
	"github.com/euc-ai/xugo/library/registry"
)

// SingularAffineSimplexDef — `singular_affine_simplex(σ, m, w)`: the singular
// simplex σ read through the affine m-simplex with vertices w, normalized off
// Δᵐ.
var SingularAffineSimplexDef = singularAffineSimplexDefThm{family.Define(registry.DefEntry{
	Name:  "SingularAffineSimplexDef",
	Key:   "prop_592a2390b77b5963",
	Const: "singular_affine_simplex",
	Type:  "((num → real) → A) → num → (num → num → real) → (num → real) → A",
	Equations: []string{
		"∀σ:((num → real) → A). ∀m:num. ∀w:(num → num → real). " +
			"    singular_affine_simplex(σ, m, w) = " +
			"    normalize_on(euclidean_simplex(m), junk, σ ∘ affine_map(m, w))",
	},
	Reading: "Defined for every σ and every vertex list, of which only the vertices up to m are " +
		"read. Where w is an m-simplex of Δᵏ and σ a singular k-simplex it is a singular m-simplex; " +
		"elsewhere it is still σ after the linear map the vertices define, normalized off Δᵐ.",
})}

// AffineClosedSingularSet — a singular k-simplex read through an affine
// m-simplex of Δᵏ is a singular m-simplex. The affine map is continuous from
// ℝᵐ⁺¹ to ℝᵏ⁺¹ and carries Δᵐ into Δᵏ, so σ after it, normalized off Δᵐ,
// is a singular m-simplex.
var AffineClosedSingularSet = affineClosedSingularSetThm{family.Add(registry.ProofEntry{
	Name: "AffineClosedSingularSet",
	Key:  "prop_c2c7dc47d8385469",
	Build: family.Theorem(Statement{
		Binders: "∀T:set(set(A)). ∀k m:num. ∀σ:((num → real) → A). ∀w:(num → num → real).",
		Hypotheses: []string{
			"σ ∈ singular_simplices(T, k)",
			"w ∈ affine_simplices(euclidean_simplex(k), m)",
		},
		Conclusion: "singular_affine_simplex(σ, m, w) ∈ singular_simplices(T, m)",
	}, func(
		a *Argument,
		T *Expr[Set[Set[A]]],
		k, m *Expr[Nat],
		σ *Arrow[Fun[Nat, Real], A],
		w *Arrow[Nat, Fun[Nat, Real]],
		singular, simplex Fact,
	) {
		g := a.TermAs[Fun2[Fun[Nat, Real], Nat, Real]]("affine_map(m, w)")
		vertices := a.Have(
			"the vertices of w up to m, points of Δᵏ, are (k + 1)-vectors",
			"∀j:num. j ≤ m ⇒ vec⟨k + 1⟩(w(j))",
			BySets(
				a.Unfolded(simplex, affine_subdivision.AffineSimplicesDef),
				euclidean_simplex.EuclideanSimplexDef))
		a.Show(
			"continuous and carrying Δᵐ into Δᵏ, the affine map "+
				"takes the singular k-simplex σ to a singular m-simplex",
			Simp(Fwd(SingularAffineSimplexDef)),
			By(
				vertices,
				affine_subdivision.AffineMapContinuous.At(k, m, w),
				simplex,
				At(affine_subdivision.AffineMapSimplex, k, m, w),
				singular,
				singular_set.SingularPrecompose.At(T, m, k, g, σ)))
	}),
})}

// SingularSetAffineClosed — the singular set is a family K of the kind the
// small-chains theorems read: its simplices are the singular simplices, and a
// singular simplex read through an affine simplex is a singular simplex.
var SingularSetAffineClosed = singularSetAffineClosedThm{family.Add(registry.ProofEntry{
	Name: "SingularSetAffineClosed",
	Key:  "prop_fe39a9220acd5a2e",
	Build: family.Theorem(Statement{
		Binders:    "∀T:set(set(D)).",
		Conclusion: "«singular and affine-closed»(T, singular_set(T))",
	}, func(a *Argument, T *Expr[Set[Set[D]]]) {
		a.Show(
			"the simplices of the singular set are the singular "+
				"simplices, and one read through an affine simplex is singular",
			Simp(Fwd(singular_set.SingularSetDef)),
			BySets(AffineClosedSingularSet))
	}),
})}

// SingularAffineFace — the i-th face of σ read through an affine
// (m + 1)-simplex is σ read through the face of the vertex list. The face
// precomposes with the coface δⁱ, which carries Δᵐ into Δᵐ⁺¹, where the
// normalization inside is not seen; and for i ≤ m + 1 the affine simplex
// after δⁱ is the affine simplex with the i-th vertex deleted.
var SingularAffineFace = singularAffineFaceThm{family.Add(registry.ProofEntry{
	Name: "SingularAffineFace",
	Key:  "prop_ebf7aba5f88db87b",
	Reading: "Neither σ nor w need be a simplex: both sides are σ after one map " +
		"on Δᵐ. The bound i ≤ m + 1, the faces of an (m + 1)-simplex, is the one " +
		"the face law of affine_map reads; on Δᵐ the two sides also agree past it.",
	Build: family.Theorem(Statement{
		Binders: "∀T:set(set(A)). ∀m i:num. ∀σ:((num → real) → A). ∀w:(num → num → real).",
		Hypotheses: []string{
			"i ≤ m + 1",
		},
		Conclusion: "singular_set(T).d(m + 1, i, singular_affine_simplex(σ, m + 1, w)) = " +
			"singular_affine_simplex(σ, m, tuple_delete(i, w))",
	}, func(
		a *Argument,
		T *Expr[Set[Set[A]]],
		m, i *Expr[Nat],
		σ *Arrow[Fun[Nat, Real], A],
		w *Arrow[Nat, Fun[Nat, Real]],
		bound Fact,
	) {
		a.Show(
			"the face normalizes off Δᵐ, which δⁱ carries into Δᵐ⁺¹, so the inner "+
				"normalization is unseen; the affine map after δⁱ is that of the face",
			Simp(Fwd(singular_set.SingularSetDef), Fwd(SingularAffineSimplexDef), Fwd(nat_monus.AddSubCancel)),
			By(
				bound,
				At(affine_subdivision.AffineMapFace, m, i, w),
				euclidean_simplex.CofaceSimplex,
				singular_set.InnerNormalizationUnseen.At(
					m,
					a.TermAs[Nat]("m + 1"),
					a.TermAs[Fun2[Fun[Nat, Real], Nat, Real]]("affine_map(m + 1, w)"),
					a.TermAs[Fun2[Fun[Nat, Real], Nat, Real]]("euclidean_coface(i)"),
					σ)))
	}),
})}

// SingularAffineCoface — the i-th face of σ read through an affine m-simplex
// of Δᵏ is σ read through the cofaces of its vertices. The coface δⁱ is
// linear, so it carries a combination of the vertices to the same combination
// of their cofaces; the affine map carries Δᵐ into Δᵏ, where the normalization
// of the face is not seen.
var SingularAffineCoface = singularAffineCofaceThm{family.Add(registry.ProofEntry{
	Name: "SingularAffineCoface",
	Key:  "prop_9c5a86b630a3311f",
	Reading: "No bound on i and no hypothesis on σ: past k + 1 the coface still " +
		"carries Δᵏ into Δᵏ⁺¹, and both sides are σ after one map on Δᵐ whatever σ is.",
	Build: family.Theorem(Statement{
		Binders: "∀T:set(set(A)). ∀k m i:num. ∀σ:((num → real) → A). ∀w:(num → num → real).",
		Hypotheses: []string{
			"w ∈ affine_simplices(euclidean_simplex(k), m)",
		},
		Conclusion: "singular_affine_simplex(singular_set(T).d(k + 1, i, σ), m, w) = " +
			"singular_affine_simplex(σ, m, «vertexwise»(euclidean_coface(i), w))",
	}, func(
		a *Argument,
		T *Expr[Set[Set[A]]],
		k, m, i *Expr[Nat],
		σ *Arrow[Fun[Nat, Real], A],
		w *Arrow[Nat, Fun[Nat, Real]],
		simplex Fact,
	) {
		coface := a.TermAs[Fun2[Fun[Nat, Real], Nat, Real]]("euclidean_coface(i)")
		a.Show(
			"the affine map carries Δᵐ into Δᵏ, where the face's inner "+
				"normalization is unseen; δⁱ after it is the affine map of the cofaces",
			Simp(Fwd(singular_set.SingularSetDef), Fwd(SingularAffineSimplexDef), Fwd(nat_monus.AddSubCancel)),
			By(
				simplex,
				At(affine_subdivision.AffineMapSimplex, k, m, w),
				GroupPremises(
					euclidean_simplex.CofaceLinear.At(i), affine_subdivision.AffineMapNatural.At(coface, m, w)),
				singular_set.InnerNormalizationUnseen.At(
					m,
					k,
					coface,
					a.TermAs[Fun2[Fun[Nat, Real], Nat, Real]]("affine_map(m, w)"),
					σ)))
	}),
})}

// SingularAffineIdentity — a map normalized off Δᵏ, a singular k-simplex
// among them, read through the standard vertices of Δᵏ is itself. On Δᵏ the
// standard vertices realize each point as itself, so σ after their affine
// map agrees with σ there, and normalized off Δᵏ it is σ.
var SingularAffineIdentity = singularAffineIdentityThm{family.Add(registry.ProofEntry{
	Name: "SingularAffineIdentity",
	Key:  "prop_32f99d5f17d27105",
	Reading: "The normalization is load-bearing: for an arbitrary σ the left " +
		"side is σ normalized, which differs from σ off Δᵏ. A singular simplex " +
		"is normalized off its simplex (singular_set.SingularSimplicesMember).",
	Build: family.Theorem(Statement{
		Binders: "∀k:num. ∀σ:((num → real) → A).",
		Hypotheses: []string{
			"normalize_on(euclidean_simplex(k), junk, σ) = σ",
		},
		Conclusion: "singular_affine_simplex(σ, k, standard_vertices(k)) = σ",
	}, func(
		a *Argument,
		k *Expr[Nat],
		σ *Arrow[Fun[Nat, Real], A],
		normalized Fact,
	) {
		realize := a.Conjuncts(
			At(affine_subdivision.StandardVerticesRealize, k),
			"the standard vertices are a k-simplex of Δᵏ",
			"and they realize a sequence zero past k as itself")
		agree := a.Have(
			"on Δᵏ, σ after the affine map of the standard vertices is σ",
			"∀t:(num → real). t ∈ euclidean_simplex(k) ⇒ (σ ∘ affine_map(k, standard_vertices(k)))(t) = σ(t)",
			Derive(func(b *Argument) {
				t := b.FixAs[Fun[Nat, Real]]("t")
				inK := b.Assume()
				point := b.Conjuncts(
					b.Unfolded(inK, euclidean_simplex.EuclideanSimplexDef),
					"t has k + 1 coordinates",
					"they are nonnegative",
					"they sum to 1")
				b.Show(
					"a point of Δᵏ is a sequence zero past k, which the standard vertices realize as itself",
					Simp(Fwd(functions.ComposeApply)),
					By(point[0], realize[1].At(t)))
			}))
		a.Show(
			"σ read through the standard vertices is σ normalized off Δᵏ, which is σ",
			Simp(Fwd(SingularAffineSimplexDef)),
			CalcEq(
				Leg(
					a.TermAs[Fun[Fun[Nat, Real], A]]("normalize_on(euclidean_simplex(k), junk, σ)"),
					"the two maps agree on Δᵏ",
					By(agree, functions.NormalizeOnEqIff)),
				FinalLeg(
					"and σ is its own normalization",
					By(normalized)),
			))
	}),
})}

// SingularAffineImage — the image of Δᵐ under σ read through an affine
// m-simplex of Δᵏ lies in the image of Δᵏ under σ: a point of Δᵐ goes to σ at
// its image under the affine map, a point of Δᵏ. It is what keeps a simplex
// small when it is subdivided.
var SingularAffineImage = singularAffineImageThm{family.Add(registry.ProofEntry{
	Name: "SingularAffineImage",
	Reading: "No hypothesis on σ: both images are taken " +
		"on the simplices, where the normalization is not seen.",
	Key: "prop_7a6cf07657470bf0",
	Build: family.Theorem(Statement{
		Binders: "∀k m:num. ∀σ:((num → real) → A). ∀w:(num → num → real).",
		Hypotheses: []string{
			"w ∈ affine_simplices(euclidean_simplex(k), m)",
		},
		Conclusion: "image(singular_affine_simplex(σ, m, w), euclidean_simplex(m)) ⊆ " +
			"image(σ, euclidean_simplex(k))",
	}, func(
		a *Argument,
		k, m *Expr[Nat],
		σ *Arrow[Fun[Nat, Real], A],
		w *Arrow[Nat, Fun[Nat, Real]],
		simplex Fact,
	) {
		a.Show(
			"on Δᵐ the simplex is σ after the affine map, which carries Δᵐ into Δᵏ",
			Simp(Fwd(SingularAffineSimplexDef)),
			BySets(
				simplex,
				At(affine_subdivision.AffineMapSimplex, k, m, w),
				functions.NormalizeOnIn,
				functions.ComposeApply))
	}),
})}

// SingularAffineCompose — σ read through an affine n-simplex v, then through
// an affine m-simplex w of Δⁿ, is σ read through one affine m-simplex: the
// one whose vertices are the points v's affine map takes w's vertices to.
// The affine map of w carries Δᵐ into Δⁿ, where the inner normalization is
// not seen, and the affine map of v, linear, after the affine map of w is the
// affine map of the images of w's vertices.
var SingularAffineCompose = singularAffineComposeThm{family.Add(registry.ProofEntry{
	Name: "SingularAffineCompose",
	Key:  "prop_f963a209cad8e1c4",
	Reading: "No hypothesis on σ or v: both sides are σ after one map on Δᵐ. Where v is an " +
		"n-simplex of Δᵏ the vertices on the right are an m-simplex of Δᵏ, the composite simplex.",
	Build: family.Theorem(Statement{
		Binders: "∀n m:num. ∀σ:((num → real) → A). ∀v w:(num → num → real).",
		Hypotheses: []string{
			"w ∈ affine_simplices(euclidean_simplex(n), m)",
		},
		Conclusion: "singular_affine_simplex(singular_affine_simplex(σ, n, v), m, w) = " +
			"singular_affine_simplex(σ, m, «vertexwise»(affine_map(n, v), w))",
	}, func(
		a *Argument,
		n, m *Expr[Nat],
		σ *Arrow[Fun[Nat, Real], A],
		v, w *Arrow[Nat, Fun[Nat, Real]],
		simplex Fact,
	) {
		outer := a.TermAs[Fun2[Fun[Nat, Real], Nat, Real]]("affine_map(n, v)")
		a.Show(
			"w carries Δᵐ into Δⁿ, where the inner normalization is unseen, and v's "+
				"linear map after w's is the affine map of the images of w's vertices",
			Simp(Fwd(SingularAffineSimplexDef)),
			By(
				simplex,
				At(affine_subdivision.AffineMapSimplex, n, m, w),
				At(affine_subdivision.AffineMapLinear, n, v),
				At(affine_subdivision.AffineMapNatural, outer, m, w),
				singular_set.InnerNormalizationUnseen.At(
					m,
					n,
					outer,
					a.TermAs[Fun2[Fun[Nat, Real], Nat, Real]]("affine_map(m, w)"),
					σ)))
	}),
})}

// SingularSubdivisionDef — `singular_subdivision(R, k, σ)`: the barycentric
// subdivision of a singular k-simplex, the subdivision of the standard
// simplex Δᵏ pushed forward along w ↦ σ read through w.
var SingularSubdivisionDef = singularSubdivisionDefThm{family.Define(registry.DefEntry{
	Name:  "SingularSubdivisionDef",
	Key:   "prop_541f1f18fd0a9704",
	Const: "singular_subdivision",
	Type:  "ring_ops(A) → num → ((num → real) → D) → ((num → real) → D) → A",
	Equations: []string{
		"∀R:ring_ops(A). ∀k:num. ∀σ:((num → real) → D). " +
			"    singular_subdivision(R, k, σ) = " +
			"    free_pushforward(R, «through σ»(k), affine_subdivision(R, k, standard_vertices(k)))",
	},
	Reading: "Defined for every σ: the k-chain of affine simplices of Δᵏ that subdivides " +
		"it, each read through σ. On a singular k-simplex it is a k-chain of singular " +
		"simplices; extended linearly it is the subdivision operator on the singular chains.",
	Deps: []registry.EntryLike{SingularAffineSimplexDef},
})}

// SingularSubdivisionHomotopyDef — `singular_subdivision_homotopy(R, k, σ)`:
// the chain homotopy between the identity and singular subdivision on a
// singular k-simplex, the homotopy of the standard simplex Δᵏ, a
// (k + 1)-chain of affine simplices of Δᵏ, pushed forward along w ↦ σ read
// through w.
var SingularSubdivisionHomotopyDef = singularSubdivisionHomotopyDefThm{family.Define(registry.DefEntry{
	Name:  "SingularSubdivisionHomotopyDef",
	Key:   "prop_68408f74d7d4caf9",
	Const: "singular_subdivision_homotopy",
	Type:  "ring_ops(A) → num → ((num → real) → D) → ((num → real) → D) → A",
	Equations: []string{
		"∀R:ring_ops(A). ∀k:num. ∀σ:((num → real) → D). " +
			"    singular_subdivision_homotopy(R, k, σ) = " +
			"    free_pushforward(R, " +
			"        «through σ»(k + 1), " +
			"        affine_subdivision_homotopy(R, k, standard_vertices(k)))",
	},
	Reading: "It raises the degree by one: the affine simplices " +
		"it pushes forward are (k + 1)-simplices of Δᵏ, read through σ " +
		"as (k + 1)-simplices. Defined for every σ, and zero in degree 0.",
	Deps: []registry.EntryLike{SingularAffineSimplexDef},
})}

// SingularSubdivisionNatural — the subdivision of σ read through an affine
// k-simplex v is the subdivision of v read through σ, and the same for the
// homotopy. σ read through v and then through w is σ read through the image
// of w under the affine map of v, which takes the standard vertices to the
// vertices of v; and the subdivision of Δᵏ and its homotopy commute with that
// linear map applied to the vertices, so the two pushforwards compose to the
// one along w ↦ σ read through the image of w.
var SingularSubdivisionNatural = singularSubdivisionNaturalThm{family.Add(registry.ProofEntry{
	Name: "SingularSubdivisionNatural",
	Key:  "prop_8bf7cd9ba7e21bce",
	Reading: "No hypothesis on σ, and S is any set holding v: only the padding of v " +
		"past k is read. Read at an affine simplex of Δⁿ and a singular n-simplex σ, it " +
		"says that the subdivision of a simplex of the subdivision is σ read through the " +
		"subdivision of the affine simplex, which is what iterating the subdivision reads.",
	Build: family.Theorem(Statement{
		Binders: "∀R:comm_ring_on(A). " +
			"∀S:set(num → real). " +
			"∀k:num. " +
			"∀σ:((num → real) → D). " +
			"∀v:(num → num → real).",
		Hypotheses: []string{
			"v ∈ affine_simplices(S, k)",
		},
		Conclusion: "singular_subdivision(R, k, singular_affine_simplex(σ, k, v)) = " +
			"free_pushforward(R, «through σ»(k), affine_subdivision(R, k, v)) ∧ " +
			"singular_subdivision_homotopy(R, k, singular_affine_simplex(σ, k, v)) = " +
			"free_pushforward(R, «through σ»(k + 1), affine_subdivision_homotopy(R, k, v))",
	}, func(
		a *Argument,
		R comm_ring.CommRingFact[on.R],
		S *Expr[Set[Fun[Nat, Real]]],
		k *Expr[Nat],
		σ *Arrow[Fun[Nat, Real], D],
		v *Arrow[Nat, Fun[Nat, Real]],
		simplex Fact,
	) {
		type vertexList = Fun[Nat, Fun[Nat, Real]]
		standard := a.TermAs[vertexList]("standard_vertices(k)")
		linear := a.TermAs[Fun2[Fun[Nat, Real], Nat, Real]]("affine_map(k, v)")
		inSimplex := a.Have(
			"the standard vertices are a k-simplex of Δᵏ",
			"standard_vertices(k) ∈ affine_simplices(euclidean_simplex(k), k)",
			By(affine_subdivision.StandardVerticesRealize.At(k)))
		inSpace := a.Have(
			"and so a k-simplex of the whole space",
			"standard_vertices(k) ∈ affine_simplices(𝕌, k)",
			Unfold(affine_subdivision.AffineSimplicesDef),
			BySets(inSimplex))
		viaStandard := a.Have(
			"v's affine map takes the standard vertices to those of v, and "+
				"the subdivision and the homotopy commute with that linear map",
			"affine_subdivision(R, k, v) = "+
				"free_pushforward(R, "+
				"    «vertexwise»(affine_map(k, v)), "+
				"    affine_subdivision(R, k, standard_vertices(k))) ∧ "+
				"affine_subdivision_homotopy(R, k, v) = "+
				"free_pushforward(R, "+
				"    «vertexwise»(affine_map(k, v)), "+
				"    affine_subdivision_homotopy(R, k, standard_vertices(k)))",
			By(
				affine_subdivision.AffineMapStandardVertices.At(S, k, v),
				simplex,
				inSpace,
				At(affine_subdivision.AffineMapLinear, k, v),
				affine_subdivision.AffineSubdivisionNatural.Read(R).At(linear, k, standard)))
		chains := a.Have(
			"the subdivision of Δᵏ is a k-chain of its affine simplices, and the homotopy a (k + 1)-chain",
			"affine_subdivision(R, k, standard_vertices(k)) ∈ "+
				"finite_supp(R.zero, R.carrier, affine_simplices(euclidean_simplex(k), k)) ∧ "+
				"affine_subdivision_homotopy(R, k, standard_vertices(k)) ∈ "+
				"finite_supp(R.zero, R.carrier, affine_simplices(euclidean_simplex(k), k + 1))",
			By(
				inSimplex,
				euclidean_simplex.SimplexConvex,
				affine_subdivision.AffineSubdivisionChains.Read(R).At(
					a.TermAs[Set[Fun[Nat, Real]]]("euclidean_simplex(k)"), k, standard)))
		composite := a.Have(
			"σ read through v and then through a simplex w of Δᵏ "+
				"is σ read through the image of w under v's affine map",
			Statement{
				Binders: "∀m:num. ∀w:(num → num → real).",
				Hypotheses: []string{
					"w ∈ affine_simplices(euclidean_simplex(k), m)",
				},
				Conclusion: "singular_affine_simplex(σ, m, «vertexwise»(affine_map(k, v), w)) = " +
					"singular_affine_simplex(singular_affine_simplex(σ, k, v), m, w)",
			},
			By(SingularAffineCompose))
		images := a.TermAs[Fun2[vertexList, Nat, Fun[Nat, Real]]](
			"«vertexwise»(affine_map(k, v))")
		a.Show(
			"so pushing forward along v's affine map and then "+
				"along σ is pushing forward along σ read through v",
			SplitConj(
				Case(
					"the subdivision of σ read through v is the subdivision of v read through σ",
					By(
						composite,
						viaStandard,
						chains,
						SingularSubdivisionDef,
						free_module.FreePushforwardCompose.Read(R).At(
							a.TermAs[Set[vertexList]]("affine_simplices(euclidean_simplex(k), k)"),
							images,
							a.TermAs[Fun2[vertexList, Fun[Nat, Real], D]](
								"«through σ»(k)"),
							a.TermAs[Fun2[vertexList, Fun[Nat, Real], D]](
								"λw:(num → num → real). singular_affine_simplex(singular_affine_simplex(σ, k, v), k, w)"),
							a.TermAs[Fun[vertexList, A]]("affine_subdivision(R, k, standard_vertices(k))"))),
				),
				Case(
					"and so is its homotopy, one degree up",
					By(
						composite,
						viaStandard,
						chains,
						SingularSubdivisionHomotopyDef,
						free_module.FreePushforwardCompose.Read(R).At(
							a.TermAs[Set[vertexList]]("affine_simplices(euclidean_simplex(k), k + 1)"),
							images,
							a.TermAs[Fun2[vertexList, Fun[Nat, Real], D]](
								"«through σ»(k + 1)"),
							a.TermAs[Fun2[vertexList, Fun[Nat, Real], D]](
								"λw:(num → num → real). singular_affine_simplex(singular_affine_simplex(σ, k, v), k + 1, w)"),
							a.TermAs[Fun[vertexList, A]]("affine_subdivision_homotopy(R, k, standard_vertices(k))"))),
				),
			))
	}),
})}

// SingularAffinePushforwardBoundary — reading chains of vertex lists through
// a map σ commutes with the boundary: the boundary of an (m + 1)-chain c
// pushed forward along w ↦ σ read through w is the boundary of c pushed
// forward along w ↦ σ read through w one degree down. Both are linear
// extensions after a pushforward, so it is enough that σ read through a
// vertex list w of length m + 2 has for faces σ read through the faces of
// w, with the same signs.
var SingularAffinePushforwardBoundary = singularAffinePushforwardBoundaryThm{family.Add(registry.ProofEntry{
	Name: "SingularAffinePushforwardBoundary",
	Key:  "prop_7e62abc507cd5b5",
	Build: family.Theorem(Statement{
		Binders: "∀R:comm_ring_on(A). " +
			"∀T:set(set(D)). " +
			"∀m:num. " +
			"∀σ:((num → real) → D). " +
			"∀s:set(num → num → real). " +
			"∀c:((num → num → real) → A).",
		Hypotheses: []string{
			"c ∈ finite_supp(R.zero, R.carrier, s)",
		},
		Conclusion: "«boundary»(m + 1, free_pushforward(R, «through σ»(m + 1), c)) = " +
			"free_pushforward(R, «through σ»(m), «affine boundary»(m + 1, c))",
		Abbrev: Abbrev{
			{Name: "faces", Text: "face_sum(R.add, R.zero, R.one, R.neg, R.mul, singular_set(T).d, m + 1)"},
			{Name: "affine faces", Text: "face_sum(R.add, " +
				"    R.zero, " +
				"    R.one, " +
				"    R.neg, " +
				"    R.mul, " +
				"    λn:num. tuple_delete⟨A:num → real⟩, " +
				"    m + 1)"},
		},
	}, func(
		a *Argument,
		R comm_ring.CommRingFact[on.R],
		T *Expr[Set[Set[D]]],
		m *Expr[Nat],
		σ *Arrow[Fun[Nat, Real], D],
		s *Expr[Set[Fun[Nat, Fun[Nat, Real]]]],
		c *Arrow[Fun[Nat, Fun[Nat, Real]], A],
		cIn Fact,
	) {
		type vertexList = Fun[Nat, Fun[Nat, Real]]
		type simplex = Fun[Fun[Nat, Real], D]
		type chain = Fun[simplex, A]
		lists := a.TermAs[Set[vertexList]]("𝕌")
		maps := a.TermAs[Set[simplex]]("𝕌")
		generators := a.Have(
			"σ read through the faces of an affine (m + 1)-simplex "+
				"w are the faces of σ read through w, with the same signs",
			"∀w:(num → num → real). "+
				"    free_pushforward(R, «through σ»(m), «affine faces»(w)) = "+
				"    «faces»(singular_affine_simplex(σ, m + 1, w))",
			Derive(func(b *Argument) {
				b.FixAs[vertexList]("w")
				through := b.TermAs[Fun[vertexList, simplex]]("«through σ»(m)")
				linear := b.Have(
					"the pushforward along u ↦ σ read through u is linear",
					"module_homomorphism(R, "+
						"    free_module_record(R, 𝕌), "+
						"    free_module_record(R, 𝕌), "+
						"    free_pushforward(R, «through σ»(m)))",
					By(set_basic.InUniv, free_module.FreePushforwardHom.Read(R).At(lists, maps, through)))
				pushed := b.Have(
					"it takes the generator at a vertex list u to the generator at σ read through u",
					"∀u:(num → num → real). "+
						"    free_pushforward(R, «through σ»(m), delta_at(u)) = delta_at(singular_affine_simplex(σ, m, u))",
					By(free_module.FreePushforwardDelta.Read(R)))
				signs := b.Have(
					"each sign is a scalar",
					"∀i:num. i ∈ 0 .. m + 1 ⇒ alternating_sign(i) ∈ R.carrier",
					By(comm_ring.AlternatingSignIn.Read(R)))
				faceGenerators := b.Have(
					"the generators at the faces of w are chains",
					"∀i:num. i ∈ 0 .. m + 1 ⇒ delta_at(tuple_delete(i, w)) ∈ finite_supp(R.zero, R.carrier, 𝕌)",
					By(free_module.DeltaAtIn.Read(R), set_basic.InUniv))
				faces := b.Have(
					"the i-th face of σ read through w is σ read through the i-th face of w",
					Statement{
						Binders: "∀i:num.",
						Hypotheses: []string{
							"i ∈ 0 .. m + 1",
						},
						Conclusion: "singular_set(T).d(m + 1, i, singular_affine_simplex(σ, m + 1, w)) = " +
							"singular_affine_simplex(σ, m, tuple_delete(i, w))",
					},
					By(num_segment.MembershipFromZero, SingularAffineFace))
				terms := b.Have(
					"so the terms of the two face sums agree, sign by sign",
					Statement{
						Binders: "∀i:num.",
						Hypotheses: []string{
							"i ∈ 0 .. m + 1",
						},
						Conclusion: "fun_smul(R.mul, " +
							"    alternating_sign(i), " +
							"    delta_at(singular_set(T).d(m + 1, i, singular_affine_simplex(σ, m + 1, w)))) = " +
							"fun_smul(R.mul, alternating_sign(i), delta_at(singular_affine_simplex(σ, m, tuple_delete(i, w))))",
					},
					By(faces))
				b.Show(
					"both are the sum over the faces of w of the generators at σ read through them, with their signs",
					CalcEq(
						Leg(
							b.TermAs[chain](
								"module_sum(fun_add(R.add), "+
									"    fun_zero(R.zero), "+
									"    0 .. m + 1, "+
									"    λi:num. "+
									"        fun_smul(R.mul, "+
									"            alternating_sign(i), "+
									"            delta_at(singular_affine_simplex(σ, m, tuple_delete(i, w)))))"),
							"a linear map takes a signed face sum to the signed sum of its values, "+
								"and the pushforward takes each generator to the generator at its image",
							Simp(Fwd(simplicial_chain.FaceSumDef)),
							GroupPremises(
								num_segment.Finite.At(b.TermAs[Nat]("0"), b.TermAs[Nat]("m + 1")),
								faceGenerators,
								signs,
								module_homomorphism.HomCombination.Read(linear).At(
									b.TermAs[Set[Nat]]("0 .. m + 1"),
									b.TermAs[Fun[Nat, A]]("λi:num. alternating_sign(i)"),
									b.TermAs[Fun2[Nat, vertexList, A]]("λi:num. delta_at(tuple_delete(i, w))"))).Rw(),
							Simp(Fwd(pushed)),
							Basic()),
						FinalLeg(
							"which is the face sum of σ read through w, term by term",
							Simp(Fwd(simplicial_chain.FaceSumDef)),
							By(
								terms,
								finite_sum.ModuleSumCongruence.At(
									b.TermAs[Fun2[chain, chain, chain]]("fun_add(R.add)"),
									b.TermAs[chain]("fun_zero(R.zero)"),
									b.TermAs[Set[Nat]]("0 .. m + 1"),
									b.TermAs[Fun2[Nat, simplex, A]](
										"λi:num. "+
											"    fun_smul(R.mul, "+
											"        alternating_sign(i), "+
											"        delta_at(singular_set(T).d(m + 1, i, singular_affine_simplex(σ, m + 1, w))))"),
									b.TermAs[Fun2[Nat, simplex, A]](
										"λi:num. "+
											"    fun_smul(R.mul, "+
											"        alternating_sign(i), "+
											"        delta_at(singular_affine_simplex(σ, m, tuple_delete(i, w))))")))),
					))
			}))
		affineFaceSums := a.Have(
			"the face sum of any vertex list is a chain",
			"∀w:(num → num → real). «affine faces»(w) ∈ finite_supp(R.zero, R.carrier, 𝕌)",
			By(simplicial_chain.FaceSumWithin.Read(R), set_basic.InUniv))
		faceSums := a.Have(
			"and so is the face sum of any map of Δᵐ⁺¹",
			"∀x:((num → real) → D). «faces»(x) ∈ finite_supp(R.zero, R.carrier, 𝕌)",
			By(simplicial_chain.FaceSumWithin.Read(R), set_basic.InUniv))
		a.Show(
			"both boundaries extend the face sums linearly, so pushing forward commutes with them",
			Unfold(simplicial_chain.SimplicialBoundaryDef),
			By(
				set_basic.InUniv.Inst[simplex](),
				affineFaceSums,
				faceSums,
				generators,
				cIn,
				free_module.FreePushforwardLift.Read(R).At(
					s,
					lists,
					maps,
					maps,
					a.TermAs[Fun[vertexList, simplex]]("«through σ»(m + 1)"),
					a.TermAs[Fun[vertexList, simplex]]("«through σ»(m)"),
					a.TermAs[Fun2[vertexList, vertexList, A]]("λw:(num → num → real). «affine faces»(w)"),
					a.TermAs[Fun2[simplex, simplex, A]]("λx:((num → real) → D). «faces»(x)"),
					c)))
	}),
})}

// SingularSubdivisionChains — on a simplex σ of a family K closed under
// reading through affine simplices, the subdivision is a k-chain of K and the
// homotopy a (k + 1)-chain of K, and both are chains of simplices whose image
// lies inside the image of σ. Each is a chain of affine simplices of Δᵏ pushed
// forward along w ↦ σ read through w, so it is a chain of any family of
// simplices that holds σ read through every affine simplex of Δᵏ: K does, K
// being closed, and so do the simplices inside the image of σ
// (SingularAffineImage).
var SingularSubdivisionChains = singularSubdivisionChainsThm{family.Add(registry.ProofEntry{
	Name: "SingularSubdivisionChains",
	Key:  "prop_309a4fb26408a246",
	Reading: "K need not be a simplicial set, nor its simplices singular: only its closure " +
		"under reading through affine simplices is read, at σ. Read at K = singular_set(T), " +
		"closed by AffineClosedSingularSet, it places the subdivision of every singular simplex.",
	Build: family.Theorem(Statement{
		Binders: "∀R:comm_ring_on(A). " +
			"∀K:simplicial_ops((num → real) → D). " +
			"∀k:num. " +
			"∀σ:((num → real) → D).",
		Hypotheses: []string{
			"«affine-closed»(K)",
			"σ ∈ K.simplices(k)",
		},
		Conclusion: "singular_subdivision(R, k, σ) ∈ finite_supp(R.zero, R.carrier, K.simplices(k)) ∧ " +
			"singular_subdivision_homotopy(R, k, σ) ∈ finite_supp(R.zero, R.carrier, K.simplices(k + 1)) ∧ " +
			"singular_subdivision(R, k, σ) ∈ finite_supp(R.zero, R.carrier, «inside»(k)) ∧ " +
			"singular_subdivision_homotopy(R, k, σ) ∈ finite_supp(R.zero, R.carrier, «inside»(k + 1))",
		Abbrev: Abbrev{
			{Name: "inside", Text: "λm:num. " +
				"    {τ:((num → real) → D) | image(τ, euclidean_simplex(m)) ⊆ image(σ, euclidean_simplex(k))}"},
		},
	}, func(
		a *Argument,
		R comm_ring.CommRingFact[on.R],
		K *Expr[simplicial_set.SimplicialOps[Fun[Fun[Nat, Real], D]]],
		k *Expr[Nat],
		σ *Arrow[Fun[Nat, Real], D],
		closed, simplex Fact,
	) {
		type vertexList = Fun[Nat, Fun[Nat, Real]]
		type family = Fun[Nat, Set[Fun[Fun[Nat, Real], D]]]
		standard := a.TermAs[vertexList]("standard_vertices(k)")
		affineChains := a.Have(
			"the subdivision of Δᵏ is a k-chain of its affine simplices, and the homotopy a (k + 1)-chain",
			"affine_subdivision(R, k, standard_vertices(k)) ∈ "+
				"finite_supp(R.zero, R.carrier, affine_simplices(euclidean_simplex(k), k)) ∧ "+
				"affine_subdivision_homotopy(R, k, standard_vertices(k)) ∈ "+
				"finite_supp(R.zero, R.carrier, affine_simplices(euclidean_simplex(k), k + 1))",
			By(
				affine_subdivision.StandardVerticesRealize.At(k),
				euclidean_simplex.SimplexConvex,
				affine_subdivision.AffineSubdivisionChains.Read(R).At(
					a.TermAs[Set[Fun[Nat, Real]]]("euclidean_simplex(k)"), k, standard)))
		pushed := a.Have(
			"so the two, pushed forward through σ, are chains of any family "+
				"of simplices holding σ read through every affine simplex of Δᵏ",
			Statement{
				Binders: "∀Q:(num → set((num → real) → D)).",
				Hypotheses: []string{
					"∀m:num. ∀w:(num → num → real). " +
						"    w ∈ affine_simplices(euclidean_simplex(k), m) ⇒ singular_affine_simplex(σ, m, w) ∈ Q(m)",
				},
				Conclusion: "singular_subdivision(R, k, σ) ∈ finite_supp(R.zero, R.carrier, Q(k)) ∧ " +
					"singular_subdivision_homotopy(R, k, σ) ∈ finite_supp(R.zero, R.carrier, Q(k + 1))",
			},
			Derive(func(b *Argument) {
				b.FixAs[family]("Q")
				holds := b.Assume()
				b.Show(
					"the pushforward along a map carrying the affine "+
						"simplices into Q carries their chains into those of Q",
					Simp(Fwd(SingularSubdivisionDef), Fwd(SingularSubdivisionHomotopyDef)),
					By(holds, affineChains, free_module.FreePushforwardIn.Read(R)))
			}))
		a.Show(
			"K holds σ read through every affine simplex of Δᵏ, K "+
				"being closed, and so do the simplices inside the image of σ",
			By(
				pushed.At(a.TermAs[family]("K.simplices")),
				closed,
				simplex,
				pushed.At(a.TermAs[family]("«inside»")),
				SingularAffineImage))
	}),
})}

// pushforwardStandardGenerator — reading the generator at the standard
// vertices of Δᵏ through a map σ normalized off Δᵏ, a singular k-simplex among
// them, gives the generator at σ: the pushforward takes a generator to the
// generator at its image, σ read through the standard vertices, which is σ.
var pushforwardStandardGenerator = pushforwardStandardGeneratorThm{family.Add(registry.ProofEntry{
	Name: "pushforwardStandardGenerator",
	Key:  "prop_c5c02737f818d4ac",
	Build: family.Theorem(Statement{
		Binders: "∀R:comm_ring_on(A). ∀k:num. ∀σ:((num → real) → D).",
		Hypotheses: []string{
			"normalize_on(euclidean_simplex(k), junk, σ) = σ",
		},
		Conclusion: "free_pushforward(R, «through σ»(k), delta_at(standard_vertices(k))) = delta_at(σ)",
	}, func(
		a *Argument,
		R comm_ring.CommRingFact[on.R],
		k *Expr[Nat],
		σ *Arrow[Fun[Nat, Real], D],
		normalized Fact,
	) {
		a.Show(
			"the pushforward takes the generator at the standard "+
				"vertices to the generator at σ read through them, which is σ",
			By(
				normalized,
				SingularAffineIdentity.At(k, σ),
				free_module.FreePushforwardDelta.Read(R).At(
					a.TermAs[Fun[vertexList, simplexMap]]("«through σ»(k)"),
					a.TermAs[vertexList]("standard_vertices(k)"))))
	}),
})}

// SingularBoundaryThroughStandard — the boundary of a map σ of Δᵏ⁺¹
// normalized off it, a singular (k + 1)-simplex among them, is σ read through
// the boundary of the standard simplex Δᵏ⁺¹: the faces of the standard
// vertices, each read through σ. σ read through the standard vertices is σ
// itself, and reading through σ commutes with the boundary.
var SingularBoundaryThroughStandard = singularBoundaryThroughStandardThm{family.Add(registry.ProofEntry{
	Name: "SingularBoundaryThroughStandard",
	Key:  "prop_cf6cec855e56b30c",
	Build: family.Theorem(Statement{
		Binders: "∀R:comm_ring_on(A). ∀T:set(set(D)). ∀k:num. ∀σ:((num → real) → D).",
		Hypotheses: []string{
			"normalize_on(euclidean_simplex(k + 1), junk, σ) = σ",
		},
		Conclusion: "«boundary»(k + 1, delta_at(σ)) = " +
			"free_pushforward(R, «through σ»(k), «affine boundary»(k + 1, delta_at(standard_vertices(k + 1))))",
	}, func(
		a *Argument,
		R comm_ring.CommRingFact[on.R],
		T *Expr[Set[Set[D]]],
		k *Expr[Nat],
		σ *Arrow[Fun[Nat, Real], D],
		normalized Fact,
	) {
		type vertexList = Fun[Nat, Fun[Nat, Real]]
		above := a.TermAs[Nat]("k + 1")
		generator := a.Have(
			"the generator at the standard vertices is a (k + 1)-chain of Δᵏ⁺¹",
			"delta_at(standard_vertices(k + 1)) ∈ "+
				"finite_supp(R.zero, R.carrier, affine_simplices(euclidean_simplex(k + 1), k + 1))",
			By(affine_subdivision.StandardVerticesRealize.At(above), free_module.DeltaAtIn.Read(R)))
		itself := a.Have(
			"σ read through the standard vertices is σ, a singular simplex being normalized off Δᵏ⁺¹",
			"free_pushforward(R, «through σ»(k + 1), delta_at(standard_vertices(k + 1))) = delta_at(σ)",
			By(normalized, pushforwardStandardGenerator.Read(R).At(above, σ)))
		a.Show(
			"so the boundary of σ is σ read through the boundary of the standard simplex",
			By(
				itself,
				generator,
				At(
					Read(SingularAffinePushforwardBoundary, R),
					T,
					k,
					σ,
					a.TermAs[Set[vertexList]]("affine_simplices(euclidean_simplex(k + 1), k + 1)"),
					a.TermAs[Fun[vertexList, A]]("delta_at(standard_vertices(k + 1))"))))
	}),
})}

// standardBoundaryChain — the boundary of the generator at the standard
// vertices of Δᵏ⁺¹ is a k-chain of the affine simplices of Δᵏ⁺¹: they form a
// simplicial set, in which the boundary of a generator is the face sum of its
// simplex, a chain one degree down.
var standardBoundaryChain = standardBoundaryChainThm{family.Add(registry.ProofEntry{
	Name: "standardBoundaryChain",
	Key:  "prop_2aaf3f3af6519447",
	Build: family.Theorem("∀R:comm_ring_on(A). ∀k:num. "+
		"    «affine boundary»(k + 1, delta_at(standard_vertices(k + 1))) ∈ "+
		"    finite_supp(R.zero, R.carrier, affine_simplices(euclidean_simplex(k + 1), k))",
		func(a *Argument, R comm_ring.CommRingFact[on.R], k *Expr[Nat]) {
			type vertexList = Fun[Nat, Fun[Nat, Real]]
			standard := a.TermAs[vertexList]("standard_vertices(k + 1)")
			affineSet := a.TermAs[simplicial_set.SimplicialOps[vertexList]](
				"affine_set(euclidean_simplex(k + 1))")
			a.Show(
				"the standard vertices are a (k + 1)-simplex of the simplicial set of "+
					"affine simplices of Δᵏ⁺¹, whose boundary is its face sum, a k-chain",
				BySets(
					affine_subdivision.StandardVerticesRealize.At(a.TermAs[Nat]("k + 1")),
					affine_subdivision.AffineSetSimplicial.At(
						a.TermAs[Set[Fun[Nat, Real]]]("euclidean_simplex(k + 1)")),
					simplicial_chain.BoundaryDelta.Read(R).At(affineSet, k, standard),
					simplicial_chain.FaceSumIn.Read(R).At(affineSet, k, standard),
					simplicial_chain.SimplicialChainsDef))
		}),
})}

// SingularSubdivisionChainMap — singular subdivision commutes with the
// boundary on a map σ of Δᵏ⁺¹ normalized off it, a singular (k + 1)-simplex
// among them: the boundary of its subdivision is the subdivision, extended
// linearly, of its boundary. The subdivision of σ is σ read through the
// subdivision of Δᵏ⁺¹; reading through σ commutes with the boundary, the
// subdivision of Δᵏ⁺¹ does, and σ read through the subdivision of a face of
// Δᵏ⁺¹ is the subdivision of σ read through that face, while σ read through
// the boundary of Δᵏ⁺¹ is the boundary of σ.
var SingularSubdivisionChainMap = singularSubdivisionChainMapThm{family.Add(registry.ProofEntry{
	Name: "SingularSubdivisionChainMap",
	Key:  "prop_4f443e5bd823c738",
	Build: family.Theorem(Statement{
		Binders: "∀R:comm_ring_on(A). ∀T:set(set(D)). ∀k:num. ∀σ:((num → real) → D).",
		Hypotheses: []string{
			"normalize_on(euclidean_simplex(k + 1), junk, σ) = σ",
		},
		Conclusion: "«boundary»(k + 1, singular_subdivision(R, k + 1, σ)) = " +
			"«lift»(«subdivision»(k), «boundary»(k + 1, delta_at(σ)))",
		Abbrev: Abbrev{
			{Name: "affine subdivision", Text: "λn:num. λv:(num → num → real). affine_subdivision(R, n, v)"},
		},
	}, func(
		a *Argument,
		R comm_ring.CommRingFact[on.R],
		T *Expr[Set[Set[D]]],
		k *Expr[Nat],
		σ *Arrow[Fun[Nat, Real], D],
		normalized Fact,
	) {
		type vertexList = Fun[Nat, Fun[Nat, Real]]
		type simplexMap = Fun[Fun[Nat, Real], D]
		type affineChain = Fun[vertexList, A]
		type chain = Fun[simplexMap, A]
		above := a.TermAs[Nat]("k + 1")
		standard := a.TermAs[vertexList]("standard_vertices(k + 1)")
		simplex := a.TermAs[Set[Fun[Nat, Real]]]("euclidean_simplex(k + 1)")
		inSimplex := a.Have(
			"the standard vertices are a (k + 1)-simplex of Δᵏ⁺¹",
			"standard_vertices(k + 1) ∈ affine_simplices(euclidean_simplex(k + 1), k + 1)",
			By(affine_subdivision.StandardVerticesRealize.At(above)))
		subdivided := a.Have(
			"the subdivision of Δᵏ⁺¹ is a (k + 1)-chain of its affine simplices",
			"affine_subdivision(R, k + 1, standard_vertices(k + 1)) ∈ "+
				"finite_supp(R.zero, R.carrier, affine_simplices(euclidean_simplex(k + 1), k + 1))",
			By(
				inSimplex,
				euclidean_simplex.SimplexConvex,
				affine_subdivision.AffineSubdivisionChains.Read(R).At(simplex, above, standard)))
		faceChains := a.Have(
			"so is the subdivision of an affine k-simplex of Δᵏ⁺¹, one degree down",
			Statement{
				Binders: "∀v:(num → num → real).",
				Hypotheses: []string{
					"v ∈ affine_simplices(euclidean_simplex(k + 1), k)",
				},
				Conclusion: "affine_subdivision(R, k, v) ∈ " +
					"finite_supp(R.zero, R.carrier, affine_simplices(euclidean_simplex(k + 1), k))",
			},
			By(euclidean_simplex.SimplexConvex, affine_subdivision.AffineSubdivisionChains.Read(R)))
		boundaryChain := standardBoundaryChain.Read(R).At(k)
		natural := a.Have(
			"σ read through the subdivision of an affine k-simplex "+
				"v of Δᵏ⁺¹ is the subdivision of σ read through v",
			Statement{
				Binders: "∀v:(num → num → real).",
				Hypotheses: []string{
					"v ∈ affine_simplices(euclidean_simplex(k + 1), k)",
				},
				Conclusion: "free_pushforward(R, «through σ»(k), affine_subdivision(R, k, v)) = " +
					"singular_subdivision(R, k, singular_affine_simplex(σ, k, v))",
			},
			By(Read(SingularSubdivisionNatural, R)))
		throughBelow := a.TermAs[Fun[vertexList, simplexMap]]("«through σ»(k)")
		standardBoundary := a.TermAs[affineChain](
			"«affine boundary»(k + 1, delta_at(standard_vertices(k + 1)))")
		a.Show(
			"each step moves the subdivision across reading through σ",
			CalcEq(
				Leg(
					a.TermAs[chain](
						"free_pushforward(R, "+
							"    «through σ»(k), "+
							"    «affine boundary»(k + 1, affine_subdivision(R, k + 1, standard_vertices(k + 1))))"),
					"the subdivision of σ is σ read through that of Δᵏ⁺¹, "+
						"and reading through σ commutes with the boundary",
					Simp(Fwd(SingularSubdivisionDef)),
					By(
						subdivided,
						At(
							Read(SingularAffinePushforwardBoundary, R),
							T,
							k,
							σ,
							a.TermAs[Set[vertexList]]("affine_simplices(euclidean_simplex(k + 1), k + 1)"),
							a.TermAs[affineChain]("affine_subdivision(R, k + 1, standard_vertices(k + 1))")))),
				Leg(
					a.TermAs[chain](
						"free_pushforward(R, "+
							"    «through σ»(k), "+
							"    «lift»(«affine subdivision»(k), "+
							"        «affine boundary»(k + 1, delta_at(standard_vertices(k + 1)))))"),
					"the subdivision of Δᵏ⁺¹ commutes with the boundary",
					By(
						inSimplex,
						euclidean_simplex.SimplexConvex,
						affine_subdivision.AffineSubdivisionChainMap.Read(R).At(simplex, k, standard))),
				Leg(
					a.TermAs[chain](
						"«lift»(«subdivision»(k), "+
							"    free_pushforward(R, "+
							"        «through σ»(k), "+
							"        «affine boundary»(k + 1, delta_at(standard_vertices(k + 1)))))"),
					"σ read through the subdivision of each face of "+
						"Δᵏ⁺¹ is the subdivision of σ read through that face",
					By(
						set_basic.InUniv.Inst[simplexMap](),
						faceChains,
						allSubdivisionHoms.Read(R).At(k),
						natural,
						boundaryChain,
						free_module.FreePushforwardLift.Read(R).At(
							a.TermAs[Set[vertexList]]("affine_simplices(euclidean_simplex(k + 1), k)"),
							a.TermAs[Set[vertexList]]("affine_simplices(euclidean_simplex(k + 1), k)"),
							a.TermAs[Set[simplexMap]]("𝕌"),
							a.TermAs[Set[simplexMap]]("𝕌"),
							throughBelow,
							throughBelow,
							a.TermAs[Fun2[vertexList, vertexList, A]]("«affine subdivision»(k)"),
							a.TermAs[Fun2[simplexMap, simplexMap, A]]("«subdivision»(k)"),
							standardBoundary))),
				FinalLeg(
					"and σ read through the boundary of Δᵏ⁺¹ is the boundary of σ",
					By(normalized, At(Read(SingularBoundaryThroughStandard, R), T, k, σ))),
			))
	}),
})}

// SingularSubdivisionHomotopy — the singular homotopy is a chain homotopy
// between the identity and singular subdivision on a map σ of Δᵏ⁺¹
// normalized off it, a singular (k + 1)-simplex among them: ∂H(σ) + H(∂σ) =
// σ − S(σ), H acting on ∂σ through its linear extension. Write ι for the
// generator at the standard vertices of Δᵏ⁺¹, and Hᵃ and Sᵃ for the affine
// homotopy and subdivision. Each term is σ read through the matching term of
// the affine identity ∂Hᵃ(ι) + Hᵃ(∂ι) = ι − Sᵃ(ι) on Δᵏ⁺¹: reading through σ
// commutes with the boundary, carries the homotopy of each face of Δᵏ⁺¹ to
// the homotopy of σ read through that face, takes ι to σ, and is linear.
var SingularSubdivisionHomotopy = singularSubdivisionHomotopyThm{family.Add(registry.ProofEntry{
	Name: "SingularSubdivisionHomotopy",
	Key:  "prop_2b0759607bc51076",
	Build: family.Theorem(Statement{
		Binders: "∀R:comm_ring_on(A). ∀T:set(set(D)). ∀k:num. ∀σ:((num → real) → D).",
		Hypotheses: []string{
			"normalize_on(euclidean_simplex(k + 1), junk, σ) = σ",
		},
		Conclusion: "fun_add(«boundary»(k + 2, singular_subdivision_homotopy(R, k + 1, σ)), " +
			"    «lift»(«homotopy»(k), «boundary»(k + 1, delta_at(σ)))) = " +
			"fun_add(delta_at(σ), fun_neg(singular_subdivision(R, k + 1, σ)))",
		Abbrev: Abbrev{
			{Name: "affine homotopy", Text: "λn:num. λv:(num → num → real). " +
				"    affine_subdivision_homotopy(R, n, v)"},
		},
	}, func(
		a *Argument,
		R comm_ring.CommRingFact[on.R],
		T *Expr[Set[Set[D]]],
		k *Expr[Nat],
		σ *Arrow[Fun[Nat, Real], D],
		normalized Fact,
	) {
		type vertexList = Fun[Nat, Fun[Nat, Real]]
		type simplexMap = Fun[Fun[Nat, Real], D]
		type affineChain = Fun[vertexList, A]
		type chain = Fun[simplexMap, A]
		above := a.TermAs[Nat]("k + 1")
		standard := a.TermAs[vertexList]("standard_vertices(k + 1)")
		simplex := a.TermAs[Set[Fun[Nat, Real]]]("euclidean_simplex(k + 1)")
		affineSet := a.TermAs[simplicial_set.SimplicialOps[vertexList]](
			"affine_set(euclidean_simplex(k + 1))")
		inSimplex := a.Have(
			"the standard vertices are a (k + 1)-simplex of Δᵏ⁺¹",
			"standard_vertices(k + 1) ∈ affine_simplices(euclidean_simplex(k + 1), k + 1)",
			By(affine_subdivision.StandardVerticesRealize.At(above)))
		affineChains := a.Have(
			"the subdivision of Δᵏ⁺¹ is a (k + 1)-chain of its "+
				"affine simplices, and its homotopy a (k + 2)-chain",
			"affine_subdivision(R, k + 1, standard_vertices(k + 1)) ∈ "+
				"finite_supp(R.zero, R.carrier, affine_simplices(euclidean_simplex(k + 1), k + 1)) ∧ "+
				"affine_subdivision_homotopy(R, k + 1, standard_vertices(k + 1)) ∈ "+
				"finite_supp(R.zero, R.carrier, affine_simplices(euclidean_simplex(k + 1), k + 1 + 1))",
			By(
				inSimplex,
				euclidean_simplex.SimplexConvex,
				affine_subdivision.AffineSubdivisionChains.Read(R).At(simplex, above, standard)))
		faceChains := a.Have(
			"the homotopy of an affine k-simplex of Δᵏ⁺¹ is a (k + 1)-chain of Δᵏ⁺¹",
			Statement{
				Binders: "∀v:(num → num → real).",
				Hypotheses: []string{
					"v ∈ affine_simplices(euclidean_simplex(k + 1), k)",
				},
				Conclusion: "affine_subdivision_homotopy(R, k, v) ∈ " +
					"finite_supp(R.zero, R.carrier, affine_simplices(euclidean_simplex(k + 1), k + 1))",
			},
			By(euclidean_simplex.SimplexConvex, affine_subdivision.AffineSubdivisionChains.Read(R)))
		boundaryChain := standardBoundaryChain.Read(R).At(k)
		natural := a.Have(
			"σ read through the homotopy of an affine k-simplex v of Δᵏ⁺¹ is the homotopy of σ read through v",
			Statement{
				Binders: "∀v:(num → num → real).",
				Hypotheses: []string{
					"v ∈ affine_simplices(euclidean_simplex(k + 1), k)",
				},
				Conclusion: "free_pushforward(R, «through σ»(k + 1), affine_subdivision_homotopy(R, k, v)) = " +
					"singular_subdivision_homotopy(R, k, singular_affine_simplex(σ, k, v))",
			},
			By(Read(SingularSubdivisionNatural, R)))
		affineIdentity := a.Have(
			"on Δᵏ⁺¹ the affine homotopy is a chain homotopy between the identity and the subdivision",
			"fun_add( "+
				"    «affine boundary»(k + 2, affine_subdivision_homotopy(R, k + 1, standard_vertices(k + 1))), "+
				"    «lift»(«affine homotopy»(k), "+
				"        «affine boundary»(k + 1, delta_at(standard_vertices(k + 1))))) = "+
				"fun_add(delta_at(standard_vertices(k + 1)), "+
				"    fun_neg(affine_subdivision(R, k + 1, standard_vertices(k + 1))))",
			By(
				inSimplex,
				euclidean_simplex.SimplexConvex,
				affine_subdivision.AffineSubdivisionHomotopy.Read(R).At(simplex, k, standard)))
		boundaryOfHomotopy := a.Have(
			"the boundary of the homotopy of σ is σ read through the boundary of the affine homotopy",
			"«boundary»(k + 2, singular_subdivision_homotopy(R, k + 1, σ)) = "+
				"free_pushforward(R, "+
				"    «through σ»(k + 1), "+
				"    «affine boundary»(k + 2, affine_subdivision_homotopy(R, k + 1, standard_vertices(k + 1))))",
			Simp(Fwd(SingularSubdivisionHomotopyDef)),
			ByArith(
				affineChains,
				At(
					Read(SingularAffinePushforwardBoundary, R),
					T,
					above,
					σ,
					a.TermAs[Set[vertexList]]("affine_simplices(euclidean_simplex(k + 1), k + 1 + 1)"),
					a.TermAs[affineChain]("affine_subdivision_homotopy(R, k + 1, standard_vertices(k + 1))"))))
		homotopyOfBoundary := a.Have(
			"and the homotopy of the boundary of σ is σ read "+
				"through the affine homotopy of the boundary of Δᵏ⁺¹",
			"free_pushforward(R, "+
				"    «through σ»(k + 1), "+
				"    «lift»(«affine homotopy»(k), "+
				"        «affine boundary»(k + 1, delta_at(standard_vertices(k + 1))))) = "+
				"«lift»(«homotopy»(k), «boundary»(k + 1, delta_at(σ)))",
			CalcEq(
				Leg(
					a.TermAs[Fun[simplexMap, A]](
						"«lift»(«homotopy»(k), "+
							"    free_pushforward(R, "+
							"        «through σ»(k), "+
							"        «affine boundary»(k + 1, delta_at(standard_vertices(k + 1)))))"),
					"σ read through the homotopy of each face of Δᵏ⁺¹ is the homotopy of σ read through that face",
					By(
						set_basic.InUniv.Inst[simplexMap](),
						faceChains,
						allSubdivisionHoms.Read(R).At(k),
						natural,
						boundaryChain,
						free_module.FreePushforwardLift.Read(R).At(
							a.TermAs[Set[vertexList]]("affine_simplices(euclidean_simplex(k + 1), k)"),
							a.TermAs[Set[vertexList]]("affine_simplices(euclidean_simplex(k + 1), k + 1)"),
							a.TermAs[Set[simplexMap]]("𝕌"),
							a.TermAs[Set[simplexMap]]("𝕌"),
							a.TermAs[Fun[vertexList, simplexMap]]("«through σ»(k)"),
							a.TermAs[Fun[vertexList, simplexMap]]("«through σ»(k + 1)"),
							a.TermAs[Fun2[vertexList, vertexList, A]]("«affine homotopy»(k)"),
							a.TermAs[Fun2[simplexMap, simplexMap, A]]("«homotopy»(k)"),
							a.TermAs[affineChain]("«affine boundary»(k + 1, delta_at(standard_vertices(k + 1)))")))),
				FinalLeg(
					"and σ read through the boundary of Δᵏ⁺¹ is the boundary of σ",
					By(normalized, At(Read(SingularBoundaryThroughStandard, R), T, k, σ))),
			))
		itself := a.Have(
			"σ read through the standard vertices is σ, a singular simplex being normalized off Δᵏ⁺¹",
			"free_pushforward(R, «through σ»(k + 1), delta_at(standard_vertices(k + 1))) = delta_at(σ)",
			By(normalized, pushforwardStandardGenerator.Read(R).At(above, σ)))
		subdivision := a.Have(
			"the subdivision of σ is σ read through the subdivision of Δᵏ⁺¹",
			"singular_subdivision(R, k + 1, σ) = "+
				"free_pushforward(R, «through σ»(k + 1), affine_subdivision(R, k + 1, standard_vertices(k + 1)))",
			By(SingularSubdivisionDef))
		linear := a.Have(
			"reading the (k + 1)-chains of Δᵏ⁺¹ through σ is linear",
			"module_homomorphism(R, "+
				"    free_module_record(R, affine_simplices(euclidean_simplex(k + 1), k + 1)), "+
				"    free_module_record(R, 𝕌), "+
				"    free_pushforward(R, «through σ»(k + 1)))",
			By(
				set_basic.InUniv,
				free_module.FreePushforwardHom.Read(R).At(
					a.TermAs[Set[vertexList]]("affine_simplices(euclidean_simplex(k + 1), k + 1)"),
					a.TermAs[Set[simplexMap]]("𝕌"),
					a.TermAs[Fun[vertexList, simplexMap]]("«through σ»(k + 1)"))))
		affineBoundary := a.Have(
			"the boundary is linear from the (k + 2)-chains of Δᵏ⁺¹ to its (k + 1)-chains",
			"module_homomorphism(R, "+
				"    free_module_record(R, affine_simplices(euclidean_simplex(k + 1), k + 1 + 1)), "+
				"    free_module_record(R, affine_simplices(euclidean_simplex(k + 1), k + 1)), "+
				"    «affine boundary»(k + 1 + 1))",
			Simp(Fwd(free_module.FreeModuleRecordDef)),
			By(
				a.Simplified(
					simplicial_chain.BoundaryHom.Read(R).At(affineSet, above),
					Fwd(simplicial_chain.SimplicialChainsDef)),
				affine_subdivision.AffineSetSimplicial.At(simplex)))
		generator := a.Have(
			"the generator at the standard vertices is a (k + 1)-chain of Δᵏ⁺¹",
			"delta_at(standard_vertices(k + 1)) ∈ "+
				"finite_supp(R.zero, R.carrier, affine_simplices(euclidean_simplex(k + 1), k + 1))",
			By(inSimplex, free_module.DeltaAtIn.Read(R)))
		upper := a.Simplified(free_module.FreeModuleOn.Read(R).At(
			a.TermAs[Set[vertexList]]("affine_simplices(euclidean_simplex(k + 1), k + 1)")))
		a.Show(
			"reading the affine identity through σ, a linear map, gives the identity for σ",
			CalcEq(
				Leg(
					a.TermAs[chain](
						"fun_add(free_pushforward(R, "+
							"        «through σ»(k + 1), "+
							"        «affine boundary»(k + 2, "+
							"            affine_subdivision_homotopy(R, k + 1, standard_vertices(k + 1)))), "+
							"    free_pushforward(R, "+
							"        «through σ»(k + 1), "+
							"        «lift»(«affine homotopy»(k), "+
							"            «affine boundary»(k + 1, delta_at(standard_vertices(k + 1))))))"),
					"each term is σ read through the matching term of the affine identity",
					By(boundaryOfHomotopy, homotopyOfBoundary)),
				Leg(
					a.TermAs[chain](
						"free_pushforward(R, "+
							"    «through σ»(k + 1), "+
							"    fun_add(«affine boundary»(k + 2, "+
							"            affine_subdivision_homotopy(R, k + 1, standard_vertices(k + 1))), "+
							"        «lift»(«affine homotopy»(k), "+
							"            «affine boundary»(k + 1, delta_at(standard_vertices(k + 1))))))"),
					"reading through σ is linear on the (k + 1)-chains of Δᵏ⁺¹, which both terms are",
					ByChase(
						Depth(0),
						linear,
						affineBoundary,
						GroupPremises(
							faceChains,
							free_module.FreeLiftHom.Read(upper).At(
								a.TermAs[Set[vertexList]]("affine_simplices(euclidean_simplex(k + 1), k)"),
								a.TermAs[Fun2[vertexList, vertexList, A]]("«affine homotopy»(k)"))),
						affineChains,
						boundaryChain)),
				Leg(
					a.TermAs[chain](
						"free_pushforward(R, "+
							"    «through σ»(k + 1), "+
							"    fun_add(delta_at(standard_vertices(k + 1)), "+
							"        fun_neg(affine_subdivision(R, k + 1, standard_vertices(k + 1)))))"),
					"the affine homotopy is a chain homotopy between the identity and the subdivision on Δᵏ⁺¹",
					By(affineIdentity)),
				FinalLeg(
					"and reading through σ, linear, takes the generator at the "+
						"standard vertices to σ and the subdivision of Δᵏ⁺¹ to that of σ",
					ByChase(Depth(0), linear, generator, affineChains, itself, subdivision)),
			))
	}),
})}

// SingularSubdivisionVertex — on a map σ of Δ⁰ normalized off it, a singular
// 0-simplex among them, the subdivision is σ itself and the homotopy is
// zero: the subdivision of the vertex Δ⁰ is its generator, which σ reads as
// σ, and its homotopy is the zero chain, which reading through σ, a linear
// map, keeps zero.
var SingularSubdivisionVertex = singularSubdivisionVertexThm{family.Add(registry.ProofEntry{
	Name: "SingularSubdivisionVertex",
	Key:  "prop_e2c5c29ece8907a9",
	Build: family.Theorem(Statement{
		Binders: "∀R:comm_ring_on(A). ∀σ:((num → real) → D).",
		Hypotheses: []string{
			"normalize_on(euclidean_simplex(0), junk, σ) = σ",
		},
		Conclusion: "singular_subdivision(R, 0, σ) = delta_at(σ) ∧ " +
			"singular_subdivision_homotopy(R, 0, σ) = fun_zero(R.zero)",
	}, func(
		a *Argument,
		R comm_ring.CommRingFact[on.R],
		σ *Arrow[Fun[Nat, Real], D],
		normalized Fact,
	) {
		type vertexList = Fun[Nat, Fun[Nat, Real]]
		type simplexMap = Fun[Fun[Nat, Real], D]
		zero := a.TermAs[Nat]("0")
		lists := a.TermAs[Set[vertexList]]("𝕌")
		chains := a.Simplified(free_module.FreeModuleOn.Read(R).At(a.TermAs[Set[simplexMap]]("𝕌")))
		generators := a.Have(
			"every generator at a map of Δ⁰ is a chain",
			"∀y:((num → real) → D). delta_at(y) ∈ finite_supp(R.zero, R.carrier, 𝕌)",
			By(free_module.DeltaAtIn.Read(R), set_basic.InUniv))
		linear := a.Have(
			"reading chains of vertex lists through σ one degree up is linear",
			"module_homomorphism(R, "+
				"    free_module_record(R, 𝕌), "+
				"    free_module_record(R, 𝕌), "+
				"    free_pushforward(R, «through σ»(0 + 1)))",
			Unfold(free_module.FreePushforwardDef),
			By(
				generators,
				free_module.FreeLiftHom.Read(chains).At(
					lists,
					a.TermAs[Fun2[vertexList, simplexMap, A]](
						"λw:(num → num → real). delta_at(singular_affine_simplex(σ, 0 + 1, w))"))))
		a.Show(
			"the subdivision of Δ⁰ is its generator and its homotopy is zero",
			Simp(
				Fwd(SingularSubdivisionDef),
				Fwd(SingularSubdivisionHomotopyDef),
				Fwd(affine_subdivision.AffineSubdivisionDef),
				Fwd(affine_subdivision.AffineSubdivisionHomotopyDef)),
			By(
				normalized,
				pushforwardStandardGenerator.Read(R).At(zero, σ),
				module_homomorphism.HomZero.Read(linear)))
	}),
})}
