// depth.go — when the iterated barycentric subdivision of a singular
// simplex is small for a family of open sets: every simplex of the m-th
// subdivision of the standard simplex, read through σ, lands in one of
// the sets. For an open cover of the space this happens at some m, the
// standard simplex being a compact metric space with a Lebesgue number
// for the preimages of the cover; once small it stays small under further
// subdivision, and the faces of σ are small whenever σ is. The least such
// m is the depth of σ.

package singular_homology

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/proofs/simplicial/affine_subdivision"
	"github.com/euc-ai/xugo/library/proofs/simplicial/singular_set"
	"github.com/euc-ai/xugo/library/proofs/topology/compact"
	"github.com/euc-ai/xugo/library/proofs/topology/complete_metric"
	"github.com/euc-ai/xugo/library/proofs/topology/continuous"
	"github.com/euc-ai/xugo/library/proofs/topology/metric_space"
	"github.com/euc-ai/xugo/library/proofs/vector/euclidean"
	"github.com/euc-ai/xugo/library/proofs/vector/euclidean_simplex"
	"github.com/euc-ai/xugo/library/proofs/vector/euclidean_topology"
	"github.com/euc-ai/xugo/library/registry"
)

// SubdivisionSmallDef — `subdivision_small(𝒰, σ, k, m)`: every simplex of the
// m-th iterated subdivision of the standard k-simplex, read through σ, has
// its image in one member of 𝒰.
var SubdivisionSmallDef = subdivisionSmallDefThm{family.Define(registry.DefEntry{
	Name:  "SubdivisionSmallDef",
	Key:   "prop_9772a10ce5ddcd2d",
	Const: "subdivision_small",
	Type:  "set(set(A)) → ((num → real) → A) → num → num → bool",
	Equations: []string{
		"∀𝒰:set(set(A)). ∀σ:((num → real) → A). ∀k m:num. " +
			"    subdivision_small(𝒰, σ, k, m) ⇔ " +
			"    (∀v:(num → num → real). " +
			"        v ∈ affine_subdivision_iterate_simplices(m, k, standard_vertices(k)) ⇒ " +
			"        ∃u:set(A). u ∈ 𝒰 ∧ image(singular_affine_simplex(σ, k, v), euclidean_simplex(k)) ⊆ u)",
	},
	Reading: "Defined for every σ and every family 𝒰: the images are taken on Δᵏ, where " +
		"the normalization of each simplex is not seen. At m = 0 the one simplex is the " +
		"standard one, so for a singular σ it says that the image of σ lies in a member of 𝒰.",
	Deps: []registry.EntryLike{SingularAffineSimplexDef},
})}

// SubdivisionDepthDef — `subdivision_depth(𝒰, σ, k)`: the least m at which
// the m-th iterated subdivision of σ is small for 𝒰.
var SubdivisionDepthDef = subdivisionDepthDefThm{family.Define(registry.DefEntry{
	Name:  "SubdivisionDepthDef",
	Key:   "prop_a1c6e42b13f1c936",
	Const: "subdivision_depth",
	Type:  "set(set(A)) → ((num → real) → A) → num → num",
	Equations: []string{
		"∀𝒰:set(set(A)). ∀σ:((num → real) → A). ∀k:num. " +
			"    subdivision_depth(𝒰, σ, k) = " +
			"    εm:num. subdivision_small(𝒰, σ, k, m) ∧ (∀n:num. subdivision_small(𝒰, σ, k, n) ⇒ m ≤ n)",
	},
	Reading: "A choice: where no subdivision of σ is small for 𝒰 the depth is some number " +
		"about which nothing is known. Where one is — for a singular σ and an open cover 𝒰, by " +
		"SubdivisionEventuallySmall — the numbers are well ordered and the depth is the least.",
	Deps: []registry.EntryLike{SubdivisionSmallDef},
})}

// SubdivisionEventuallySmall — for a family 𝒰 of open sets covering the
// space, some iterated subdivision of a singular simplex σ is small for 𝒰.
// The preimages under σ of the members of 𝒰 are open in Δᵏ and cover it, and
// Δᵏ, a compact metric space under the Euclidean distance, has a Lebesgue
// number δ for them; some iterated subdivision of Δᵏ realizes each of its
// simplices within δ of the simplex's first vertex, a point of Δᵏ, so inside
// one of the preimages, and σ carries it into the member of 𝒰.
var SubdivisionEventuallySmall = subdivisionEventuallySmallThm{family.Add(registry.ProofEntry{
	Name: "SubdivisionEventuallySmall",
	Key:  "prop_da588615bf80b805",
	Build: family.Theorem(Statement{
		Binders: "∀T 𝒰:set(set(A)). ∀k:num. ∀σ:((num → real) → A).",
		Hypotheses: []string{
			"σ ∈ singular_simplices(T, k)",
			"𝒰 ⊆ T",
			"⋃T ⊆ ⋃𝒰",
		},
		Conclusion: "∃m:num. subdivision_small(𝒰, σ, k, m)",
		Abbrev: Abbrev{
			{Name: "preimages", Text: "{preimage_on(euclidean_simplex(k), σ, u) | u:set(A) | u ∈ 𝒰}"},
		},
	}, func(
		a *Argument,
		T, 𝒰 *Expr[Set[Set[A]]],
		k *Expr[Nat],
		σ *Arrow[Fun[Nat, Real], A],
		singular, open, covers Fact,
	) {
		type point = Fun[Nat, Real]
		size := a.TermAs[Nat]("k + 1")
		simplex := a.TermAs[Set[point]]("euclidean_simplex(k)")
		distance := a.TermAs[Fun2[point, point, Real]]("vec_dist⟨k + 1⟩")
		continuity := a.Have(
			"σ is continuous on Δᵏ, read as a subspace of ℝᵏ⁺¹",
			"continuous_map(subtopology(euclidean_topology(k + 1), euclidean_simplex(k)), T, σ)",
			By(singular, singular_set.SingularSimplicesMember))
		inSpace := a.Have(
			"Δᵏ lies in ℝᵏ⁺¹",
			"euclidean_simplex(k) ⊆ {u:(num → real) | vec⟨k + 1⟩(u)}",
			BySets(euclidean_simplex.EuclideanSimplexDef))
		space := a.TermAs[Set[point]]("{u:(num → real) | vec⟨k + 1⟩(u)}")
		euclideanMetric := euclidean.EuclideanMetric.At(size)
		metric := a.Have(
			"so the Euclidean distance restricts to a metric on Δᵏ",
			"metric_space(euclidean_simplex(k), vec_dist⟨k + 1⟩)",
			By(inSpace, euclideanMetric, metric_space.SubMetricSpace.At(space, distance, simplex)))
		subspace := a.Have(
			"whose topology is that of Δᵏ as a subspace of ℝᵏ⁺¹",
			"metric_topology(euclidean_simplex(k), vec_dist⟨k + 1⟩) = "+
				"subtopology(euclidean_topology(k + 1), euclidean_simplex(k))",
			By(
				inSpace,
				euclideanMetric,
				euclidean_topology.EuclideanTopologyDef.At(size),
				metric_space.MetricTopologySubspace.At(space, distance, simplex)))
		compactness := a.Have(
			"in which Δᵏ is compact, as it is in ℝᵏ⁺¹",
			"compact_in(metric_topology(euclidean_simplex(k), vec_dist⟨k + 1⟩), euclidean_simplex(k))",
			By(
				subspace,
				euclidean_simplex.SimplexCompact.At(k),
				compact.CompactInOwnSubtopology.At(
					a.TermAs[Set[Set[point]]]("euclidean_topology(k + 1)"), simplex)))
		preimageOpen := a.Have(
			"σ being continuous, the preimage of a member of 𝒰 is open in Δᵏ",
			Statement{
				Binders: "∀u:set(A).",
				Hypotheses: []string{
					"u ∈ 𝒰",
				},
				Conclusion: "preimage_on(euclidean_simplex(k), σ, u) ∈ " +
					"metric_topology(euclidean_simplex(k), vec_dist⟨k + 1⟩)",
			},
			Derive(func(b *Argument) {
				u := b.FixAs[Set[A]]("u")
				member := b.Assume()
				b.Show(
					"a member of 𝒰 is open in the space, and the points of the subspace are those of Δᵏ",
					By(
						subspace,
						member,
						open,
						set_basic.SubsetDef,
						euclidean_simplex.SimplexSpace.At(k),
						continuous.PreimageOpen.Read(continuity).AsFact().At(u)))
			}))
		preimagesOpen := a.Have(
			"so the preimages are open sets of Δᵏ",
			"«preimages» ⊆ metric_topology(euclidean_simplex(k), vec_dist⟨k + 1⟩)",
			BySets(preimageOpen))
		covered := a.Have(
			"σ carries Δᵏ into the space, which 𝒰 covers, so the preimages cover Δᵏ",
			"euclidean_simplex(k) ⊆ ⋃«preimages»",
			BySets(continuous.MapsInto.Read(continuity), covers, euclidean_simplex.SimplexSpace.At(k)))
		δ, lebesgue := a.ObtainAs[Real](
			"Δᵏ being a compact metric space, the cover has a Lebesgue number δ",
			"∃δ:real. "+
				"    &0 < δ ∧ "+
				"    (∀x:(num → real). "+
				"        x ∈ euclidean_simplex(k) ⇒ "+
				"        ∃w:set(num → real). "+
				"            w ∈ «preimages» ∧ ball(euclidean_simplex(k), vec_dist⟨k + 1⟩, x, δ) ⊆ w)",
			By(
				metric,
				compactness,
				preimagesOpen,
				covered,
				complete_metric.LebesgueNumber.At(simplex, distance, a.TermAs[Set[Set[point]]]("«preimages»"))))
		number := a.Conjuncts(
			lebesgue,
			"δ is positive",
			"the ball of radius δ about a point of Δᵏ lies in one of the preimages")
		m, fine := a.UnpackAs[Nat](
			GroupPremises(number[0], affine_subdivision.IteratedSubdivisionFine.At(k, δ)),
			"m")
		a.Take(m)
		a.Do(Simp(Fwd(SubdivisionSmallDef)))
		v := a.FixAs[Fun2[Nat, Nat, Real]]("v")
		iterate := a.Assume()
		standard := a.TermAs[Fun2[Nat, Nat, Real]]("standard_vertices(k)")
		simplexOfΔ := a.Have(
			"v, a simplex of an iterated subdivision of Δᵏ, is a k-simplex of Δᵏ",
			"v ∈ affine_simplices(euclidean_simplex(k), k)",
			BySets(
				iterate,
				euclidean_simplex.SimplexConvex.At(k),
				affine_subdivision.StandardVerticesRealize.At(k),
				affine_subdivision.IterateSimplicesIn.At(simplex, k, standard, m)))
		vertices := a.Conjuncts(
			a.Unfolded(simplexOfΔ, affine_subdivision.AffineSimplicesDef),
			"the vertices of v up to k lie in Δᵏ",
			"and past k it is the zero sequence")
		first := a.Have(
			"so its first vertex is a point of Δᵏ",
			"v(0) ∈ euclidean_simplex(k)",
			By(vertices[0].At(a.TermAs[Nat]("0")), nat_order.ZeroLessEq.At(k)))
		centre := a.TermAs[point]("v(0)")
		u, chosen := a.ObtainAs[Set[A]](
			"the ball of radius δ about v(0) lies in the preimage of a member u of 𝒰",
			"∃u:set(A). "+
				"    u ∈ 𝒰 ∧ "+
				"    ball(euclidean_simplex(k), vec_dist⟨k + 1⟩, v(0), δ) ⊆ "+
				"    preimage_on(euclidean_simplex(k), σ, u)",
			By(first, number[1].At(centre)))
		taken := a.Conjuncts(
			chosen,
			"u is a member of 𝒰",
			"the ball about v(0) lies in the preimage of u")
		a.Take(u)
		inBall := a.Have(
			"the realization of v on Δᵏ lies in the ball of radius δ about v(0)",
			Statement{
				Binders: "∀t:(num → real).",
				Hypotheses: []string{
					"t ∈ euclidean_simplex(k)",
				},
				Conclusion: "affine_map(k, v, t) ∈ ball(euclidean_simplex(k), vec_dist⟨k + 1⟩, v(0), δ)",
			},
			Derive(func(b *Argument) {
				t := b.FixAs[point]("t")
				inΔ := b.Assume()
				image := b.VecAt[Real](size, "affine_map(k, v, t)")
				vertex := b.VecAt[Real](size, "v(0)")
				b.Show(
					"it is a point of Δᵏ within δ of v(0), the subdivision being that fine",
					Simp(Fwd(metric_space.BallDef)),
					By(
						simplexOfΔ,
						iterate,
						inΔ,
						fine.At(v, t),
						affine_subdivision.AffineMapSimplex.At(k, k, v, t),
						euclidean.VecDistDef.At(image, vertex),
						euclidean.DistSym.At(vertex, image)))
			}))
		a.Show(
			"so σ carries the realization of v on Δᵏ into the member u of 𝒰",
			Simp(Fwd(SingularAffineSimplexDef)),
			BySets(inBall, taken[0], taken[1], functions.NormalizeOnIn, functions.ComposeApply))
	}),
})}

// SubdivisionSmallMono — once the m-th iterated subdivision of σ is small for
// 𝒰, so is the next. A simplex w of the (m + 1)-th iterate is a simplex of the
// subdivision of a simplex v of the m-th, and the realization of w on Δᵏ lies
// in that of v; so σ carries it into the member of 𝒰 that σ read through v
// lands in.
var SubdivisionSmallMono = subdivisionSmallMonoThm{family.Add(registry.ProofEntry{
	Name: "SubdivisionSmallMono",
	Key:  "prop_734cb6730c8768c2",
	Reading: "No hypothesis on σ or 𝒰: the images compared are taken on " +
		"Δᵏ, where σ read through a vertex list is σ after its realization.",
	Build: family.Theorem(Statement{
		Binders: "∀𝒰:set(set(A)). ∀σ:((num → real) → A). ∀k m:num.",
		Hypotheses: []string{
			"subdivision_small(𝒰, σ, k, m)",
		},
		Conclusion: "subdivision_small(𝒰, σ, k, m + 1)",
	}, func(
		a *Argument,
		𝒰 *Expr[Set[Set[A]]],
		σ *Arrow[Fun[Nat, Real], A],
		k, m *Expr[Nat],
		small Fact,
	) {
		type point = Fun[Nat, Real]
		type vertices = Fun2[Nat, Nat, Real]
		each := a.Simplified(small, Fwd(SubdivisionSmallDef))
		a.Do(Simp(Fwd(SubdivisionSmallDef)))
		w := a.FixAs[vertices]("w")
		v, from := a.UnpackAs[vertices](
			a.Simplified(
				a.Assume(),
				Rev(nat_arith.Add1),
				Fwd(affine_subdivision.AffineSubdivisionIterateSimplicesDef)),
			"v")
		parent := a.Conjuncts(
			from,
			"v is a simplex of the m-th iterate",
			"w is a simplex of the subdivision of v")
		u, lands := a.UnpackAs[Set[A]](GroupPremises(parent[0], each.At(v)), "u")
		landing := a.Conjuncts(
			lands,
			"u is a member of 𝒰",
			"σ read through v lands in u")
		through := a.Simplified(landing[1], Fwd(SingularAffineSimplexDef))
		a.Take(u)
		within := a.Have(
			"σ carries the realization of w on Δᵏ into u",
			"∀t:(num → real). t ∈ euclidean_simplex(k) ⇒ σ(affine_map(k, w, t)) ∈ u",
			Derive(func(b *Argument) {
				t := b.FixAs[point]("t")
				inΔ := b.Assume()
				_, same := b.ObtainAs[point](
					"the realization of w at t is that of v at a point s of Δᵏ",
					"∃s:(num → real). affine_map(k, w, t) = affine_map(k, v, s) ∧ s ∈ euclidean_simplex(k)",
					By(
						parent[1],
						inΔ,
						affine_subdivision.SubdivisionRealizationIn.At(k, v, w, t),
						set_basic.InImage.At(
							b.TermAs[Fun2[point, Nat, Real]]("affine_map(k, v)"),
							b.TermAs[Set[point]]("euclidean_simplex(k)"),
							b.TermAs[point]("affine_map(k, w, t)"))))
				point := b.Conjuncts(
					same,
					"the realizations of w at t and of v at s agree",
					"s is a point of Δᵏ")
				b.Show(
					"which σ read through v carries into u",
					BySets(point[0], point[1], through, functions.NormalizeOnIn, functions.ComposeApply))
			}))
		a.Show(
			"so σ read through w lands in u, a member of 𝒰",
			Simp(Fwd(SingularAffineSimplexDef)),
			BySets(within, landing[0], functions.NormalizeOnIn, functions.ComposeApply))
	}),
})}

// singularAffineFaceImage — σ read through the j-th face of a vertex list u,
// j ≤ k + 1, lands in the image of σ read through u: on Δᵏ the face's affine
// map is u's after the coface δʲ, which carries Δᵏ into Δᵏ⁺¹.
var singularAffineFaceImage = singularAffineFaceImageThm{family.Add(registry.ProofEntry{
	Name: "singularAffineFaceImage",
	Key:  "prop_5d3e6496f85285cd",
	Reading: "No hypothesis on σ or u: the images are taken " +
		"on the simplices, where the normalizations are not seen.",
	Build: family.Theorem(Statement{
		Binders: "∀σ:((num → real) → A). ∀k j:num. ∀u:(num → num → real).",
		Hypotheses: []string{
			"j ≤ k + 1",
		},
		Conclusion: "image(singular_affine_simplex(σ, k, tuple_delete(j, u)), euclidean_simplex(k)) ⊆ " +
			"image(singular_affine_simplex(σ, k + 1, u), euclidean_simplex(k + 1))",
	}, func(
		a *Argument,
		σ *Arrow[Fun[Nat, Real], A],
		k, j *Expr[Nat],
		u *Arrow[Nat, Fun[Nat, Real]],
		below Fact,
	) {
		type point = Fun[Nat, Real]
		a.Do(Simp(Fwd(SingularAffineSimplexDef), Fwd(set_basic.SubsetDef)))
		a.FixAs[A]("y")
		t, at := a.UnpackAs[point](a.Simplified(a.Assume(), Fwd(set_basic.InImage)), "t")
		atT := a.Conjuncts(
			at,
			"y is σ read through the face at t",
			"t is a point of Δᵏ")
		value := a.Simplified(
			atT[0],
			Fwd(functions.NormalizeOnIn),
			Fwd(functions.ComposeApply),
			Rev(affine_subdivision.AffineMapFace))
		coface := a.TermAs[point]("euclidean_coface(j, t)")
		a.Do(Simp(Fwd(set_basic.InImage)))
		a.Take(coface)
		a.Show(
			"y is σ read through u at δʲ(t), a point of Δᵏ⁺¹",
			By(
				value,
				atT[1],
				euclidean_simplex.CofaceSimplex.At(k, j, t),
				functions.NormalizeOnIn.At(
					a.TermAs[Set[point]]("euclidean_simplex(k + 1)"),
					a.TermAs[A]("junk"),
					a.TermAs[Fun[point, A]]("σ ∘ affine_map(k + 1, u)"),
					coface),
				functions.ComposeApply))
	}),
})}

// SubdivisionSmallFace — the faces of σ are small wherever σ is. A simplex v
// of the m-th subdivision of Δᵏ, read through the i-th face of σ, is σ read
// through δⁱ after v; δⁱ carries the m-th subdivision of Δᵏ into that of the
// i-th face of Δᵏ⁺¹, so δⁱ after v is a face of a simplex y of the m-th
// subdivision of Δᵏ⁺¹, and σ read through it lands where σ read through y
// does.
var SubdivisionSmallFace = subdivisionSmallFaceThm{family.Add(registry.ProofEntry{
	Name: "SubdivisionSmallFace",
	Key:  "prop_1160bb0930848420",
	Reading: "No hypothesis on σ: the face is σ read through the coface " +
		"whatever σ is, and the images are taken on the simplices. The bound " +
		"i ≤ k + 1 is the one the faces of the standard vertices of Δᵏ⁺¹ read.",
	Build: family.Theorem(Statement{
		Binders: "∀T 𝒰:set(set(A)). ∀k m i:num. ∀σ:((num → real) → A).",
		Hypotheses: []string{
			"i ≤ k + 1",
			"subdivision_small(𝒰, σ, k + 1, m)",
		},
		Conclusion: "subdivision_small(𝒰, singular_set(T).d(k + 1, i, σ), k, m)",
	}, func(
		a *Argument,
		T, 𝒰 *Expr[Set[Set[A]]],
		k, m, i *Expr[Nat],
		σ *Arrow[Fun[Nat, Real], A],
		bound, small Fact,
	) {
		type point = Fun[Nat, Real]
		type vertices = Fun2[Nat, Nat, Real]
		each := a.Simplified(small, Fwd(SubdivisionSmallDef))
		a.Do(Simp(Fwd(SubdivisionSmallDef)))
		v := a.FixAs[vertices]("v")
		iterate := a.Assume()
		standard := a.TermAs[vertices]("standard_vertices(k)")
		inΔ := a.Have(
			"v, a simplex of an iterated subdivision of Δᵏ, is a k-simplex of Δᵏ",
			"v ∈ affine_simplices(euclidean_simplex(k), k)",
			BySets(
				iterate,
				euclidean_simplex.SimplexConvex.At(k),
				affine_subdivision.StandardVerticesRealize.At(k),
				affine_subdivision.IterateSimplicesIn.At(
					a.TermAs[Set[point]]("euclidean_simplex(k)"), k, standard, m)))
		moved := a.Have(
			"δⁱ, linear, carries v into the m-th subdivision of the i-th face of the standard vertices of Δᵏ⁺¹",
			"«vertexwise»(euclidean_coface(i), v) ∈ "+
				"affine_subdivision_iterate_simplices(m, k, tuple_delete(i, standard_vertices(k + 1)))",
			By(
				Normalized,
				bound,
				iterate,
				euclidean_simplex.CofaceLinear.At(i),
				affine_subdivision.IterateSimplicesNatural.At(
					a.TermAs[Fun2[point, Nat, Real]]("euclidean_coface(i)"), k, standard, m, v),
				affine_subdivision.CofaceStandardVertices.At(k, i)))
		cofaceOfV := a.TermAs[vertices]("«vertexwise»(euclidean_coface(i), v)")
		y, j, faceOf := a.Obtain2As[vertices, Nat](
			"so δⁱ after v is the j-th face of a simplex y of the m-th subdivision of Δᵏ⁺¹",
			"∃y:(num → num → real). ∃j:num. "+
				"    y ∈ affine_subdivision_iterate_simplices(m, k + 1, standard_vertices(k + 1)) ∧ "+
				"    j ≤ k + 1 ∧ "+
				"    «vertexwise»(euclidean_coface(i), v) = tuple_delete(j, y)",
			By(
				bound,
				moved,
				affine_subdivision.IteratedFaceSimplex.At(
					k,
					a.TermAs[vertices]("standard_vertices(k + 1)"),
					i,
					m,
					cofaceOfV)))
		parts := a.Conjuncts(
			faceOf,
			"y is a simplex of the m-th subdivision of Δᵏ⁺¹",
			"j indexes a face of y",
			"δⁱ after v is the j-th face of y")
		u, lands := a.UnpackAs[Set[A]](GroupPremises(parts[0], each.At(y)), "u")
		landing := a.Conjuncts(
			lands,
			"u is a member of 𝒰",
			"σ read through y lands in u")
		a.Take(u)
		a.Show(
			"the face of σ read through v is σ read through the "+
				"j-th face of y, which lands where σ read through y does",
			By(
				landing[0],
				landing[1],
				parts[1],
				parts[2],
				inΔ,
				SingularAffineCoface.At(T, k, k, i, σ, v),
				At(singularAffineFaceImage, σ, k, j, y),
				set_order.SubsetTrans))
	}),
})}

// SubdivisionDepthLeast — once some iterated subdivision of σ is small for 𝒰,
// σ is small at its depth, and the depth is at most every number at which it
// is small: those numbers, having a member, have a least one, which the depth
// chooses.
var SubdivisionDepthLeast = subdivisionDepthLeastThm{family.Add(registry.ProofEntry{
	Name: "SubdivisionDepthLeast",
	Key:  "prop_4df5a6e940c2ca61",
	Reading: "No hypothesis on σ or 𝒰 beyond the one small subdivision, which is what makes the " +
		"choice the least number; a singular σ and an open cover supply it (SubdivisionEventuallySmall).",
	Build: family.Theorem(Statement{
		Binders: "∀𝒰:set(set(A)). ∀σ:((num → real) → A). ∀k m:num.",
		Hypotheses: []string{
			"subdivision_small(𝒰, σ, k, m)",
		},
		Conclusion: "subdivision_small(𝒰, σ, k, subdivision_depth(𝒰, σ, k)) ∧ " +
			"subdivision_depth(𝒰, σ, k) ≤ m",
	}, func(
		a *Argument,
		𝒰 *Expr[Set[Set[A]]],
		σ *Arrow[Fun[Nat, Real], A],
		k, m *Expr[Nat],
		small Fact,
	) {
		least := a.Have(
			"the numbers at which σ is small, having a member, have a least one",
			"∃n:num. subdivision_small(𝒰, σ, k, n) ∧ (∀p:num. subdivision_small(𝒰, σ, k, p) ⇒ n ≤ p)",
			By(
				small,
				nat_order.WellOrdering.At(a.TermAs[Set[Nat]]("λn:num. subdivision_small(𝒰, σ, k, n)")),
				nat_order.NotLessThan))
		chosen := a.Have(
			"the depth chooses that least number",
			"subdivision_small(𝒰, σ, k, subdivision_depth(𝒰, σ, k)) ∧ "+
				"(∀n:num. subdivision_small(𝒰, σ, k, n) ⇒ subdivision_depth(𝒰, σ, k) ≤ n)",
			Simp(Fwd(SubdivisionDepthDef)),
			By(least))
		a.Show(
			"so σ is small at its depth, and the depth is at most m",
			By(chosen, small))
	}),
})}

// SubdivisionSmallAbove — small stays small: an iterated subdivision of σ
// small for 𝒰 at m is small at every n ≥ m. By induction on n, one more
// subdivision at a time.
var SubdivisionSmallAbove = subdivisionSmallAboveThm{family.Add(registry.ProofEntry{
	Name: "SubdivisionSmallAbove",
	Key:  "prop_3ccae2515b422cc3",
	Build: family.Theorem(Statement{
		Binders: "∀𝒰:set(set(A)). ∀σ:((num → real) → A). ∀k m n:num.",
		Hypotheses: []string{
			"subdivision_small(𝒰, σ, k, m)",
			"m ≤ n",
		},
		Conclusion: "subdivision_small(𝒰, σ, k, n)",
	}, func(
		a *Argument,
		𝒰 *Expr[Set[Set[A]]],
		σ *Arrow[Fun[Nat, Real], A],
		k, m *Expr[Nat],
		small Fact,
	) {
		a.Induct("n")
		a.Base(
			"m ≤ 0 makes m zero",
			func(b *Argument) {
				below := b.Assume()
				b.Show(
					"so σ is small at 0, which is m",
					ByArith(below, small))
			})
		a.Step(
			"one more subdivision past n",
			func(b *Argument, ih Fact) {
				below := b.Assume()
				n := b.TermAs[Nat]("n")
				b.Cases(b.TermAs[Bool]("m ≤ n"))
				b.When(
					"m ≤ n, so σ is small at n by induction",
					func(d *Argument, within Fact) {
						d.Show(
							"and one more subdivision keeps it small",
							By(Normalized, within, ih, At(SubdivisionSmallMono, 𝒰, σ, k, n), nat_arith.Add1.At(n)))
					})
				b.Otherwise(
					"m is n + 1",
					func(d *Argument, past Fact) {
						d.Show(
							"where σ is small",
							ByArith(past, below, small))
					})
			})
	}),
})}

// SubdivisionSmallIffDepth — for a singular simplex σ and a family 𝒰 of open
// sets covering the space, an iterated subdivision of σ is small for 𝒰 exactly
// from the depth on: some subdivision is small, so σ is small at its depth and
// small stays small above it; and the depth is at most every number at which
// σ is small.
var SubdivisionSmallIffDepth = subdivisionSmallIffDepthThm{family.Add(registry.ProofEntry{
	Name: "SubdivisionSmallIffDepth",
	Key:  "prop_b35889e5d38b75f2",
	Build: family.Theorem(Statement{
		Binders: "∀T 𝒰:set(set(A)). ∀k m:num. ∀σ:((num → real) → A).",
		Hypotheses: []string{
			"σ ∈ singular_simplices(T, k)",
			"𝒰 ⊆ T",
			"⋃T ⊆ ⋃𝒰",
		},
		Conclusion: "subdivision_small(𝒰, σ, k, m) ⇔ subdivision_depth(𝒰, σ, k) ≤ m",
	}, func(
		a *Argument,
		T, 𝒰 *Expr[Set[Set[A]]],
		k, m *Expr[Nat],
		σ *Arrow[Fun[Nat, Real], A],
		singular, open, covers Fact,
	) {
		n, eventually := a.UnpackAs[Nat](
			GroupPremises(singular, open, covers, At(SubdivisionEventuallySmall, T, 𝒰, k, σ)),
			"n")
		atDepth := a.Have(
			"some subdivision of σ being small, σ is small at its depth",
			"subdivision_small(𝒰, σ, k, subdivision_depth(𝒰, σ, k))",
			By(eventually, At(SubdivisionDepthLeast, 𝒰, σ, k, n)))
		a.Iff()
		a.Forward(
			"small at m, so the depth is at most m",
			func(b *Argument, small Fact) {
				b.Show(
					"the depth being the least such number",
					By(small, At(SubdivisionDepthLeast, 𝒰, σ, k, m)))
			})
		a.Backward(
			"at or past the depth",
			func(b *Argument, above Fact) {
				b.Show(
					"small at the depth stays small",
					By(
						above,
						atDepth,
						At(SubdivisionSmallAbove, 𝒰, σ, k, a.TermAs[Nat]("subdivision_depth(𝒰, σ, k)"), m)))
			})
	}),
})}

// SubdivisionSmallZero — the 0-th subdivision of σ is small for 𝒰 exactly
// when σ lands in a member of 𝒰: the 0-th subdivision of Δᵏ is the standard
// simplex alone, and σ read through it has on Δᵏ the image of σ, the standard
// vertices realizing each point of Δᵏ as itself.
var SubdivisionSmallZero = subdivisionSmallZeroThm{family.Add(registry.ProofEntry{
	Name:    "SubdivisionSmallZero",
	Key:     "prop_a1047e266aae9108",
	Reading: "No hypothesis on σ: the images are taken on Δᵏ, where the normalization is not seen.",
	Build: family.Theorem(Statement{
		Binders:    "∀𝒰:set(set(A)). ∀k:num. ∀σ:((num → real) → A).",
		Conclusion: "subdivision_small(𝒰, σ, k, 0) ⇔ ∃u:set(A). u ∈ 𝒰 ∧ image(σ, euclidean_simplex(k)) ⊆ u",
	}, func(
		a *Argument,
		𝒰 *Expr[Set[Set[A]]],
		k *Expr[Nat],
		σ *Arrow[Fun[Nat, Real], A],
	) {
		realize := a.Conjuncts(
			affine_subdivision.StandardVerticesRealize.At(k),
			"the standard vertices are a k-simplex of Δᵏ",
			"and they realize a sequence zero past k as itself")
		agree := a.Have(
			"so on Δᵏ, σ read through the standard vertices is σ",
			Statement{
				Binders: "∀t:(num → real).",
				Hypotheses: []string{
					"t ∈ euclidean_simplex(k)",
				},
				Conclusion: "singular_affine_simplex(σ, k, standard_vertices(k), t) = σ(t)",
			},
			Derive(func(b *Argument) {
				t := b.FixAs[Fun[Nat, Real]]("t")
				inΔ := b.Assume()
				point := b.Conjuncts(
					b.Unfolded(inΔ, euclidean_simplex.EuclideanSimplexDef),
					"t has k + 1 coordinates",
					"they are nonnegative",
					"they sum to 1")
				b.Show(
					"on Δᵏ the simplex is σ after the affine map, which realizes t as itself",
					Simp(Fwd(SingularAffineSimplexDef)),
					By(inΔ, point[0], realize[1].At(t), functions.NormalizeOnIn, functions.ComposeApply))
			}))
		same := a.Have(
			"and the two have one image there",
			"image(singular_affine_simplex(σ, k, standard_vertices(k)), euclidean_simplex(k)) = "+
				"image(σ, euclidean_simplex(k))",
			By(agree, set_image.ImageCongruence))
		a.Show(
			"the 0-th subdivision of Δᵏ is the standard simplex alone",
			Simp(
				Fwd(SubdivisionSmallDef),
				Fwd(affine_subdivision.AffineSubdivisionIterateSimplicesDef),
				Fwd(set_basic.InSing)),
			By(same))
	}),
})}

// SubdivisionDepthZero — for a singular simplex σ and a family 𝒰 of open sets
// covering the space, the depth of σ is 0 exactly when σ lands in a member of
// 𝒰: depth 0 is smallness at 0.
var SubdivisionDepthZero = subdivisionDepthZeroThm{family.Add(registry.ProofEntry{
	Name: "SubdivisionDepthZero",
	Key:  "prop_895f0428a2c79708",
	Build: family.Theorem(Statement{
		Binders: "∀T 𝒰:set(set(A)). ∀k:num. ∀σ:((num → real) → A).",
		Hypotheses: []string{
			"σ ∈ singular_simplices(T, k)",
			"𝒰 ⊆ T",
			"⋃T ⊆ ⋃𝒰",
		},
		Conclusion: "subdivision_depth(𝒰, σ, k) = 0 ⇔ " +
			"∃u:set(A). u ∈ 𝒰 ∧ image(σ, euclidean_simplex(k)) ⊆ u",
	}, func(
		a *Argument,
		T, 𝒰 *Expr[Set[Set[A]]],
		k *Expr[Nat],
		σ *Arrow[Fun[Nat, Real], A],
		singular, open, covers Fact,
	) {
		a.Show(
			"depth 0 is smallness at 0, which is σ landing in a member of 𝒰",
			By(
				singular,
				open,
				covers,
				At(SubdivisionSmallIffDepth, T, 𝒰, k, a.TermAs[Nat]("0"), σ),
				At(SubdivisionSmallZero, 𝒰, k, σ),
				nat_order.LessEqZeroClause.At(a.TermAs[Nat]("subdivision_depth(𝒰, σ, k)"))))
	}),
})}

// SubdivisionDepthFace — the faces of a singular simplex σ are no deeper than
// σ: σ is small at its depth, so its faces are small there, and a face's depth
// is at most any number at which the face is small.
var SubdivisionDepthFace = subdivisionDepthFaceThm{family.Add(registry.ProofEntry{
	Name: "SubdivisionDepthFace",
	Key:  "prop_516a68c3b3a0c85",
	Build: family.Theorem(Statement{
		Binders: "∀T 𝒰:set(set(A)). ∀k i:num. ∀σ:((num → real) → A).",
		Hypotheses: []string{
			"i ≤ k + 1",
			"σ ∈ singular_simplices(T, k + 1)",
			"𝒰 ⊆ T",
			"⋃T ⊆ ⋃𝒰",
		},
		Conclusion: "subdivision_depth(𝒰, singular_set(T).d(k + 1, i, σ), k) ≤ " +
			"subdivision_depth(𝒰, σ, k + 1)",
	}, func(
		a *Argument,
		T, 𝒰 *Expr[Set[Set[A]]],
		k, i *Expr[Nat],
		σ *Arrow[Fun[Nat, Real], A],
		bound, singular, open, covers Fact,
	) {
		next := a.TermAs[Nat]("k + 1")
		depth := a.TermAs[Nat]("subdivision_depth(𝒰, σ, k + 1)")
		n, eventually := a.UnpackAs[Nat](
			GroupPremises(singular, open, covers, At(SubdivisionEventuallySmall, T, 𝒰, next, σ)),
			"n")
		faceSmall := a.Have(
			"σ being small at its depth, so is its i-th face",
			"subdivision_small(𝒰, singular_set(T).d(k + 1, i, σ), k, subdivision_depth(𝒰, σ, k + 1))",
			By(
				bound,
				eventually,
				At(SubdivisionDepthLeast, 𝒰, σ, next, n),
				At(SubdivisionSmallFace, T, 𝒰, k, depth, i, σ)))
		a.Show(
			"and the face's depth is at most any number at which the face is small",
			By(
				faceSmall,
				At(
					SubdivisionDepthLeast,
					𝒰,
					a.TermAs[Fun[Fun[Nat, Real], A]]("singular_set(T).d(k + 1, i, σ)"),
					k,
					depth)))
	}),
})}
