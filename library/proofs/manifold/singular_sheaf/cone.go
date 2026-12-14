// cone.go — the cone over a singular simplex in a convex set. The cone over a
// continuous simplex in a convex set, with its apex in the set, is continuous
// (euclidean_simplex.ConeContinuous). Its faces are the simplex and the cones
// over the simplex's faces (ConeFirstFace, ConeLaterFaces), and carried back
// into U it is a simplex inside U (ConeSimplexIn). A cone on a simplicial set
// makes its singular cochains acyclic in positive degree
// (SimplicialConeAcyclic), so a set that is a retract of a convex set has the
// cochains of a point (ConvexConeAcyclic).

package singular_sheaf

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/chain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/cochain_complex"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/real/real_pow"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/proofs/simplicial/simplicial_set"
	"github.com/euc-ai/xugo/library/proofs/simplicial/singular_cohomology"
	"github.com/euc-ai/xugo/library/proofs/simplicial/singular_local_cochain"
	"github.com/euc-ai/xugo/library/proofs/simplicial/singular_set"
	"github.com/euc-ai/xugo/library/proofs/topology/continuous"
	"github.com/euc-ai/xugo/library/proofs/topology/topological_space"
	"github.com/euc-ai/xugo/library/proofs/vector/euclidean_simplex"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_space"
	"github.com/euc-ai/xugo/library/registry"
)

// ConeLaterFaces — the face of the cone over σ opposite the vertex i + 1 is
// the cone over the face of σ opposite i. The coface at i + 1 keeps the first
// coordinate of a point t of Δᵏ⁺¹, so at the apex both cones are at a; off it
// the projection of the face of t from e₀ is the face of the projection of t,
// a point of Δᵏ (euclidean_simplex.ConeBaseInSimplex) where the face of σ
// reads σ at the coface.
var ConeLaterFaces = coneLaterFacesThm{family.Add(registry.ProofEntry{
	Name: "ConeLaterFaces",
	Key:  "prop_808d32e5df5d0dfa",
	Build: family.Theorem(Statement{
		Binders: "∀T:set(set(A)). " +
			"∀a:(num → real). " +
			"∀f:(A → num → real). " +
			"∀g:((num → real) → A). " +
			"∀k i:num. " +
			"∀σ:((num → real) → A).",
		Conclusion: "singular_set(T).d(k + 1 + 1, i + 1, «coneOver»(k + 1, σ)) = " +
			"«coneOver»(k, singular_set(T).d(k + 1, i, σ))",
	}, func(
		arg *Argument,
		T *Expr[Set[Set[A]]],
		a *Expr[Fun[Nat, Real]],
		f *Arrow[A, Fun[Nat, Real]],
		g *Arrow[Fun[Nat, Real], A],
		k, i *Expr[Nat],
		σ *Expr[singularSimplex],
	) {
		type point = Fun[Nat, Real]
		arg.Show(
			"both faces normalize maps on Δᵏ⁺¹ that agree there",
			Simp(Fwd(singular_set.SingularFace), Fwd(functions.NormalizeOnEqIff)),
			Derive(func(b *Argument) {
				t := b.FixAs[point]("t")
				inSimplex := b.Assume()
				face := b.Have(
					"the face of t is a point of Δᵏ⁺²",
					"euclidean_coface(i + 1, t) ∈ euclidean_simplex(k + 1 + 1)",
					By(
						inSimplex,
						euclidean_simplex.CofaceSimplex.At(b.TermAs[Nat]("k + 1"), b.TermAs[Nat]("i + 1"), t)))
				height := b.Have(
					"the face keeps the first coordinate",
					"euclidean_coface(i + 1, t)(0) = t(0)",
					ByArith(euclidean_simplex.EuclideanCofaceDef))
				shifted := b.Have(
					"rescaling the later coordinates of the face of t gives the face of the rescaled ones",
					"(λj:num. euclidean_coface(i + 1, t)(j + 1) / (&1 - t(0))) = "+
						"euclidean_coface(i, λj:num. t(j + 1) / (&1 - t(0)))",
					Funext(),
					Simp(Fwd(euclidean_simplex.EuclideanCofaceDef)),
					ByArith())
				b.Cases(b.Term("t(0) = &1"))
				b.When(
					"at the apex both cones are at a",
					func(c *Argument, apex Fact) {
						c.Show(
							"both read g(a)",
							Simp(Fwd(functions.ComposeApply), Fwd(functions.NormalizeOnIn), Fwd(face)),
							height.Rw(),
							By(apex))
					})
				b.Otherwise(
					"off the apex both read σ at the face of the projection of t from e₀",
					func(c *Argument, offApex Fact) {
						c.Show(
							"the projection of t lies in Δᵏ, where the face of σ is σ after the coface",
							Simp(Fwd(functions.ComposeApply), Fwd(functions.NormalizeOnIn), Fwd(face)),
							height.Rw(),
							shifted.Rw(),
							By(
								inSimplex,
								offApex,
								At(euclidean_simplex.ConeBaseInSimplex, k, t),
								functions.NormalizeOnIn.At(
									c.TermAs[Set[point]]("euclidean_simplex(k)"),
									c.TermAs[A]("junk"),
									c.TermAs[singularSimplex]("λx:(num → real). σ(euclidean_coface(i, x))"),
									c.TermAs[point]("λj:num. t(j + 1) / (&1 - t(0))"))))
					})
			}))
	}),
})}

// ConeFirstFace — the face of the cone over σ opposite the apex is σ, when g
// undoes f on a set U holding the image of σ. The coface at 0 puts a point t
// of Δᵏ at height 0, where the cone reads f(σ(t)) and g brings it back to
// σ(t); both maps are normalized off Δᵏ.
var ConeFirstFace = coneFirstFaceThm{family.Add(registry.ProofEntry{
	Name: "ConeFirstFace",
	Key:  "prop_9670bf94c5a19557",
	Build: family.Theorem(Statement{
		Binders: "∀T:set(set(A)). " +
			"∀U:set(A). " +
			"∀a:(num → real). " +
			"∀f:(A → num → real). " +
			"∀g:((num → real) → A). " +
			"∀k:num. " +
			"∀σ:((num → real) → A).",
		Hypotheses: []string{
			"∀y:A. y ∈ U ⇒ g(f(y)) = y",
			"σ ∈ singular_restricted_set(singular_set(T), U).simplices(k)",
		},
		Conclusion: "singular_set(T).d(k + 1, 0, «coneOver»(k, σ)) = σ",
	}, func(
		arg *Argument,
		T *Expr[Set[Set[A]]],
		U *Expr[Set[A]],
		a *Expr[Fun[Nat, Real]],
		f *Arrow[A, Fun[Nat, Real]],
		g *Arrow[Fun[Nat, Real], A],
		k *Expr[Nat],
		σ *Expr[singularSimplex],
		retract, inside Fact,
	) {
		type point = Fun[Nat, Real]
		zero := arg.TermAs[Nat]("0")
		simplex := arg.Conjuncts(
			arg.Simplified(
				inside,
				Fwd(singular_set.RestrictedSetDef),
				Fwd(singular_set.SingularSetDef),
				Fwd(singular_set.SingularSimplicesMember)),
			"σ is continuous on Δᵏ",
			"it is normalized off Δᵏ",
			"its image lies in U")
		coneOver := arg.TermAs[singularSimplex]("«coneOver»(k, σ)")
		arg.Show(
			"the first face of the cone is σ",
			CalcEq(
				Leg(
					arg.TermAs[singularSimplex](
						"normalize_on(euclidean_simplex(k), junk, «coneOver»(k, σ) ∘ euclidean_coface(0))"),
					"the first face is the cone after the coface at 0, normalized off Δᵏ",
					Cite(singular_set.SingularFace, T, k, zero, coneOver)),
				Leg(
					arg.TermAs[singularSimplex]("normalize_on(euclidean_simplex(k), junk, σ)"),
					"on Δᵏ the cone after the coface at 0 is σ",
					Simp(Fwd(functions.NormalizeOnEqIff), Fwd(functions.ComposeApply)),
					Derive(func(b *Argument) {
						t := b.FixAs[point]("t")
						inSimplex := b.Assume()
						face := b.Have(
							"the coface of t at 0 is a point of Δᵏ⁺¹",
							"euclidean_coface(0, t) ∈ euclidean_simplex(k + 1)",
							By(inSimplex, euclidean_simplex.CofaceSimplex.At(k, zero, t)))
						rescaled := b.Have(
							"its later coordinates are those of t, at height 0",
							"(λi:num. euclidean_coface(0, t)(i + 1) / (&1 - euclidean_coface(0, t)(0))) = t",
							Funext(),
							Simp(Fwd(euclidean_simplex.EuclideanCofaceDef)),
							ByArith())
						height := b.Have(
							"its first coordinate is 0",
							"euclidean_coface(0, t)(0) = &0",
							ByArith(euclidean_simplex.EuclideanCofaceDef))
						inU := b.Have(
							"σ(t) lies in U",
							"σ(t) ∈ U",
							BySets(inSimplex, simplex[2]))
						segment := b.Have(
							"at height 0 the segment from a is at its other end",
							"&0 • a + (&1 - &0) • f(σ(t)) = f(σ(t))",
							Funext(),
							Simp(Fwd(vec_space.VecAddDef), Fwd(vec_space.VecScalarMulDef)),
							ByArith())
						b.Show(
							"so the cone at the coface of t is g(f(σ(t))), which is σ(t)",
							Simp(Fwd(functions.NormalizeOnIn), Fwd(face)),
							rescaled.Rw(),
							height.Rw(),
							ByArith(segment, inU, retract.At(b.TermAs[A]("σ(t)"))))
					})),
				FinalLeg(
					"σ is normalized off Δᵏ",
					By(simplex[1]))))
	}),
})}

// ConeLastVertex — the last vertex of the cone over a 0-simplex is the
// constant 0-simplex at g(a), whatever the 0-simplex: Δ⁰ is the one point e₀,
// which the coface at 1 carries to the apex of Δ¹, where the cone is at a.
var ConeLastVertex = coneLastVertexThm{family.Add(registry.ProofEntry{
	Name: "ConeLastVertex",
	Key:  "prop_6e146adf88ee8626",
	Build: family.Theorem(Statement{
		Binders: "∀T:set(set(A)). " +
			"∀a:(num → real). " +
			"∀f:(A → num → real). " +
			"∀g:((num → real) → A). " +
			"∀σ:((num → real) → A).",
		Conclusion: "singular_set(T).d(1, 1, «coneOver»(0, σ)) = " +
			"normalize_on(euclidean_simplex(0), junk, λt:(num → real). g(a))",
	}, func(
		arg *Argument,
		T *Expr[Set[Set[A]]],
		a *Expr[Fun[Nat, Real]],
		f *Arrow[A, Fun[Nat, Real]],
		g *Arrow[Fun[Nat, Real], A],
		σ *Expr[singularSimplex],
	) {
		type point = Fun[Nat, Real]
		zero := arg.TermAs[Nat]("0")
		one := arg.TermAs[Nat]("1")
		arg.Show(
			"the last vertex of the cone over a 0-simplex is the constant at g(a)",
			CalcEq(
				Leg(
					arg.TermAs[singularSimplex](
						"normalize_on(euclidean_simplex(0), junk, «coneOver»(0, σ) ∘ euclidean_coface(1))"),
					"the last face of an edge is the edge after the coface at 1, normalized off Δ⁰",
					By(At(singular_set.SingularFace, T, zero, one, arg.TermAs[singularSimplex]("«coneOver»(0, σ)")))),
				FinalLeg(
					"the coface at 1 carries the one point of Δ⁰ to the apex, where the cone is at a",
					Simp(Fwd(functions.NormalizeOnEqIff), Fwd(functions.ComposeApply)),
					Derive(func(b *Argument) {
						t := b.FixAs[point]("t")
						inSimplex := b.Assume()
						vertex := b.Have(
							"t is the one point e₀ of Δ⁰",
							"t = basis_vector(0)",
							BySets(inSimplex, euclidean_simplex.SimplexZeroPoint))
						face := b.Have(
							"the coface of t at 1 is a point of Δ¹",
							"euclidean_coface(1, t) ∈ euclidean_simplex(0 + 1)",
							By(inSimplex, euclidean_simplex.CofaceSimplex.At(zero, one, t)))
						apex := b.Have(
							"it is the apex of Δ¹",
							"euclidean_coface(1, t)(0) = &1",
							vertex.Rw(),
							Simp(Fwd(euclidean_simplex.EuclideanCofaceDef), Fwd(vec_space.BasisVectorDef)),
							ByArith())
						b.Show(
							"where the cone reads a",
							Simp(Fwd(functions.NormalizeOnIn), Fwd(face), Fwd(apex)),
							Basic())
					}))))
	}),
})}

// ConeSimplexIn — the cone over a singular k-simplex σ inside U, taken in a
// convex set C through maps f of U into C and g of C back into U, is a
// singular (k + 1)-simplex inside U. The cone over f after σ is continuous on
// Δᵏ⁺¹ (euclidean_simplex.ConeContinuous) and takes it into C, so g after it
// is continuous and takes Δᵏ⁺¹ into U; normalized off Δᵏ⁺¹ it is a singular
// simplex.
var ConeSimplexIn = coneSimplexInThm{family.Add(registry.ProofEntry{
	Name: "ConeSimplexIn",
	Key:  "prop_44c07ed9370f6fdd",
	Build: family.Theorem(Statement{
		Binders: "∀T:set(set(A)). " +
			"∀U:set(A). " +
			"∀n:num. " +
			"∀C:set(num → real). " +
			"∀a:(num → real). " +
			"∀f:(A → num → real). " +
			"∀g:((num → real) → A). " +
			"∀k:num. " +
			"∀σ:((num → real) → A).",
		Hypotheses: []string{
			"convex(C)",
			"C ⊆ ⋃euclidean_topology(n)",
			"a ∈ C",
			"continuous_map(subtopology(T, U), subtopology(euclidean_topology(n), C), f)",
			"continuous_map(subtopology(euclidean_topology(n), C), T, g)",
			"∀z:(num → real). z ∈ C ⇒ g(z) ∈ U",
			"σ ∈ singular_restricted_set(singular_set(T), U).simplices(k)",
		},
		Conclusion: "«coneOver»(k, σ) ∈ singular_restricted_set(singular_set(T), U).simplices(k + 1)",
	}, func(
		arg *Argument,
		T *Expr[Set[Set[A]]],
		U *Expr[Set[A]],
		n *Expr[Nat],
		C *Expr[Set[Fun[Nat, Real]]],
		a *Expr[Fun[Nat, Real]],
		f *Arrow[A, Fun[Nat, Real]],
		g *Arrow[Fun[Nat, Real], A],
		k *Expr[Nat],
		σ *Expr[singularSimplex],
		convexity, inSpace, apex, fContinuous, gContinuous, back, inside Fact,
	) {
		type point = Fun[Nat, Real]
		simplex := arg.Conjuncts(
			arg.Simplified(
				inside,
				Fwd(singular_set.RestrictedSetDef),
				Fwd(singular_set.SingularSetDef),
				Fwd(singular_set.SingularSimplicesMember)),
			"σ is continuous on Δᵏ",
			"it is normalized off Δᵏ",
			"its image lies in U")
		base := arg.TermAs[Set[Set[point]]]("subtopology(euclidean_topology(k + 1), euclidean_simplex(k))")
		top := arg.TermAs[Set[Set[point]]](
			"subtopology(euclidean_topology(k + 1 + 1), euclidean_simplex(k + 1))")
		target := arg.TermAs[Set[Set[point]]]("subtopology(euclidean_topology(n), C)")
		insideU := arg.TermAs[Set[Set[A]]]("subtopology(T, U)")
		cone := arg.TermAs[Fun[point, point]]("«cone»(a, f ∘ σ)")
		lift := arg.TermAs[Fun[point, A]]("g ∘ «cone»(a, f ∘ σ)")
		intoU := arg.Have(
			"σ is continuous into U",
			"continuous_map(subtopology(euclidean_topology(k + 1), euclidean_simplex(k)), "+
				"    subtopology(T, U), "+
				"    σ)",
			BySets(
				simplex[0],
				simplex[2],
				continuous.IntoSubtopology.At(base, T, σ, U),
				euclidean_simplex.SimplexSpace.At(k)))
		path := arg.Have(
			"so f after σ is continuous into C",
			"continuous_map(subtopology(euclidean_topology(k + 1), euclidean_simplex(k)), "+
				"    subtopology(euclidean_topology(n), C), "+
				"    f ∘ σ)",
			By(fContinuous, intoU, continuous.Compose.At(base, insideU, σ, target, f)))
		coneContinuous := arg.Have(
			"the cone over f after σ is continuous on Δᵏ⁺¹",
			"continuous_map(subtopology(euclidean_topology(k + 1 + 1), euclidean_simplex(k + 1)), "+
				"    subtopology(euclidean_topology(n), C), "+
				"    «cone»(a, f ∘ σ))",
			By(
				convexity,
				inSpace,
				apex,
				path,
				At(euclidean_simplex.ConeContinuous, n, k, C, a, arg.TermAs[Fun[point, point]]("f ∘ σ"))))
		inC := arg.Have(
			"it takes Δᵏ⁺¹ into C",
			"∀t:(num → real). t ∈ euclidean_simplex(k + 1) ⇒ «cone»(a, f ∘ σ, t) ∈ C",
			BySets(
				continuous.MapsInto.Read(coneContinuous),
				euclidean_simplex.SimplexSpace.At(arg.TermAs[Nat]("k + 1")),
				topological_space.SubtopologySpace.At(arg.TermAs[Set[Set[point]]]("euclidean_topology(n)"), C)))
		lifted := arg.Have(
			"so g after the cone is continuous on Δᵏ⁺¹",
			"continuous_map(subtopology(euclidean_topology(k + 1 + 1), euclidean_simplex(k + 1)), "+
				"    T, "+
				"    g ∘ «cone»(a, f ∘ σ))",
			By(gContinuous, coneContinuous, continuous.Compose.At(top, target, cone, T, g)))
		homSet := arg.Have(
			"normalized off Δᵏ⁺¹ it is a continuous map of the simplex",
			"normalize_on(⋃subtopology(euclidean_topology(k + 1 + 1), euclidean_simplex(k + 1)), "+
				"    junk, "+
				"    g ∘ «cone»(a, f ∘ σ)) ∈ "+
				"continuous_hom_set(subtopology(euclidean_topology(k + 1 + 1), euclidean_simplex(k + 1)), T)",
			By(lifted, continuous.NormalizeHomSetIff.At(top, T, lift)))
		singular := arg.Have(
			"so the cone over σ is a singular (k + 1)-simplex",
			"«coneOver»(k, σ) ∈ singular_simplices(T, k + 1)",
			Simp(Fwd(singular_set.SingularSimplicesDef)),
			By(arg.Simplified(homSet, Fwd(euclidean_simplex.SimplexSpace))))
		insideImage := arg.Have(
			"whose image lies in U, g taking C into U",
			"image(«coneOver»(k, σ), euclidean_simplex(k + 1)) ⊆ U",
			Simp(Fwd(set_image.ImageSubsetIff)),
			Derive(func(b *Argument) {
				t := b.FixAs[point]("t")
				inTop := b.Assume()
				b.Show(
					"on Δᵏ⁺¹ the cone over σ is g after the cone, a point of C",
					Simp(Fwd(functions.NormalizeOnIn), Fwd(inTop), Fwd(functions.ComposeApply)),
					By(inTop, inC.At(t), back.At(b.TermAs[point]("«cone»(a, f ∘ σ, t)")), functions.ComposeApply))
			}))
		arg.Show(
			"the cone over σ is a (k + 1)-simplex of the singular simplices inside U",
			Simp(Fwd(singular_set.RestrictedSetDef), Fwd(singular_set.SingularSetDef)),
			By(singular, insideImage))
	}),
})}

// SimplicialConeAcyclic — the singular cochains of a simplicial set K with a
// cone have no cohomology in positive degree. The cone h takes each k-simplex
// σ to a (k + 1)-simplex whose first face is σ and whose later faces are the
// cones of the faces of σ. A cocycle u of degree j + 1 is then the coboundary
// of the cochain reading u at the cones: the coboundary of u vanishes at the
// cone over a (j + 1)-simplex σ, and the alternating sum over its faces is u(σ)
// less the alternating sum of u at the cones over the faces of σ.
var SimplicialConeAcyclic = simplicialConeAcyclicThm{family.Add(registry.ProofEntry{
	Name: "SimplicialConeAcyclic",
	Key:  "prop_347bbd5801e6f90c",
	Build: family.Theorem(Statement{
		Binders: "∀K:simplicial_set((num → real) → A). " +
			"∀h:(num → ((num → real) → A) → (num → real) → A). " +
			"∀j:num.",
		Hypotheses: []string{
			"∀k:num. ∀σ:((num → real) → A). " +
				"    σ ∈ K.simplices(k) ⇒ h(k, σ) ∈ K.simplices(k + 1) ∧ K.d(k + 1, 0, h(k, σ)) = σ",
			"∀k i:num. ∀σ:((num → real) → A). " +
				"    σ ∈ K.simplices(k + 1) ∧ i ≤ k + 1 ⇒ " +
				"    K.d(k + 1 + 1, i + 1, h(k + 1, σ)) = h(k, K.d(k + 1, i, σ))",
		},
		Conclusion: "cochain_exact_at(singular_cochain_complex_of(K), j + 1)",
	}, func(
		a *Argument,
		K *Expr[SimplicialOps[singularSimplex]],
		h *Arrow2[Nat, singularSimplex, singularSimplex],
		j *Expr[Nat],
		simplicial, cone, faces Fact,
	) {
		Q := a.TermAs[chain_complex.ComplexOps[Real, singularCochain]]("singular_cochain_complex_of(K)")
		next := a.TermAs[Nat]("j + 1")
		complexQ := a.Have(
			"the singular cochains of K are a cochain complex",
			"cochain_complex(real_ring, singular_cochain_complex_of(K))",
			By(simplicial, At(singular_cohomology.CochainComplex, K)))
		primitive := a.Have(
			"a cocycle of degree j + 1 is the coboundary of the cochain reading it at the cones",
			Statement{
				Binders:    "∀u:(((num → real) → A) → real).",
				Hypotheses: []string{"u ∈ cocycles(singular_cochain_complex_of(K), j + 1)"},
				Conclusion: "(λσ:((num → real) → A). COND(σ ∈ K.simplices(j), u(h(j, σ)), &0)) ∈ " +
					"singular_cochain_complex_of(K).terms(j) ∧ " +
					"singular_cochain_complex_of(K).d(j, " +
					"    λσ:((num → real) → A). COND(σ ∈ K.simplices(j), u(h(j, σ)), &0)) = " +
					"u",
			},
			Derive(func(b *Argument) {
				u := b.FixAs[singularCochain]("u")
				inCocycles := b.Assume()
				cocycle := b.Conjuncts(
					b.Have(
						"u is a cochain of degree j + 1 whose coboundary vanishes",
						"u ∈ singular_cochain_complex_of(K).terms(j + 1) ∧ "+
							"singular_cochain_complex_of(K).d(j + 1, u) = singular_cochain_complex_of(K).zero",
						By(
							inCocycles,
							cochain_complex.CocyclesKernel.At(Q, next),
							group_homomorphism.InKernel.At(
								b.TermAs[singularCochain]("singular_cochain_complex_of(K).zero"),
								b.TermAs[Set[singularCochain]]("singular_cochain_complex_of(K).terms(j + 1)"),
								b.TermAs[Fun[singularCochain, singularCochain]]("singular_cochain_complex_of(K).d(j + 1)"),
								u))),
					"u is a cochain of degree j + 1",
					"its coboundary vanishes")
				vanishes := b.Have(
					"u vanishes off the (j + 1)-simplices",
					"∀σ:((num → real) → A). σ ∉ K.simplices(j + 1) ⇒ u(σ) = &0",
					By(b.Simplified(cocycle[0], Fwd(singular_cohomology.ComplexOfDef))))
				closed := b.Have(
					"at a (j + 2)-simplex the alternating sum of u over its faces vanishes",
					Statement{
						Binders:    "∀τ:((num → real) → A).",
						Hypotheses: []string{"τ ∈ K.simplices(j + 1 + 1)"},
						Conclusion: "real_sum({i:num | i ≤ j + 1 + 1}, λi:num. (-&1) ^ i * u(K.d(j + 1 + 1, i, τ))) = &0",
					},
					By(b.Simplified(cocycle[1], Fwd(singular_cohomology.ComplexOfDef))))
				b.Show(
					"the cochain reading u at the cones is a primitive of u",
					SplitConj(
						Case(
							"it vanishes off the j-simplices",
							Simp(Fwd(singular_cohomology.ComplexOfDef)),
							BySets()),
						Case(
							"its coboundary at a (j + 1)-simplex is u there",
							Simp(Fwd(singular_cohomology.ComplexOfDef)),
							Funext(),
							Derive(func(c *Argument) {
								σ := c.FixAs[singularSimplex]("σ")
								c.Cases(c.Term("σ ∈ K.simplices(j + 1)"))
								c.When(
									"at a (j + 1)-simplex the cone over σ peels u(σ) off its faces",
									func(d *Argument, inside Fact) {
										top := d.Conjuncts(
											GroupPremises(inside, cone.At(next, σ)),
											"the cone over σ is a (j + 2)-simplex",
											"whose first face is σ")
										peel := d.Have(
											"the sum over the faces of the cone splits off its first face",
											"real_sum({i:num | i ≤ j + 1 + 1}, λi:num. (-&1) ^ i * u(K.d(j + 1 + 1, i, h(j + 1, σ)))) = "+
												"(-&1) ^ 0 * u(K.d(j + 1 + 1, 0, h(j + 1, σ))) + "+
												"real_sum({i:num | i ≤ j + 1}, λi:num. (-&1) ^ (i + 1) * u(K.d(j + 1 + 1, i + 1, h(j + 1, σ))))",
											By(
												d.Have(
													"the indices up to j + 2 are those below j + 3, and so on",
													"{i:num | i ≤ j + 1 + 1} = {i:num | i < j + 1 + 1 + 1} ∧ "+
														"{i:num | i ≤ j + 1} = {i:num | i < j + 1 + 1}",
													BySets(d.Have(
														"i ≤ n is i < n + 1",
														"∀i n:num. i ≤ n ⇔ i < n + 1",
														ByArith()))),
												At(
													real_sum.SumBelowPeelFirst,
													d.TermAs[Nat]("j + 1 + 1"),
													d.TermAs[Fun[Nat, Real]](
														"λi:num. (-&1) ^ i * u(K.d(j + 1 + 1, i, h(j + 1, σ)))"))))
										eachLater := d.Have(
											"each later face of the cone is the cone over a face of σ, and a j-simplex",
											Statement{
												Binders:    "∀i:num.",
												Hypotheses: []string{"i ∈ {i:num | i ≤ j + 1}"},
												Conclusion: "(-&1) ^ (i + 1) * u(K.d(j + 1 + 1, i + 1, h(j + 1, σ))) = " +
													"-((-&1) ^ i * COND(K.d(j + 1, i, σ) ∈ K.simplices(j), u(h(j, K.d(j + 1, i, σ))), &0))",
											},
											Derive(func(e *Argument) {
												i := e.FixAs[Nat]("i")
												below := e.Have(
													"i is at most j + 1",
													"i ≤ j + 1",
													BySets(e.Assume()))
												sign := e.Have(
													"the sign turns at the next index",
													"(-&1) ^ (i + 1) = -((-&1) ^ i)",
													ByArith(real_pow.PowAddOne.At(e.TermAs[Real]("-&1"), i)))
												e.Show(
													"the face of σ is a j-simplex",
													ByArith(faces.At(j, i, σ), inside, below, simplicial_set.FaceIn.Read(simplicial).At(j, i, σ), sign))
											}))
										later := d.Have(
											"so the later faces sum to minus the alternating sum of u at the cones over the faces of σ",
											"real_sum({i:num | i ≤ j + 1}, "+
												"    λi:num. (-&1) ^ (i + 1) * u(K.d(j + 1 + 1, i + 1, h(j + 1, σ)))) = "+
												"-real_sum({i:num | i ≤ j + 1}, "+
												"    λi:num. (-&1) ^ i * COND(K.d(j + 1, i, σ) ∈ K.simplices(j), u(h(j, K.d(j + 1, i, σ))), &0))",
											By(
												eachLater,
												real_sum.Congruence.At(
													d.TermAs[Set[Nat]]("{i:num | i ≤ j + 1}"),
													d.TermAs[Fun[Nat, Real]]("λi:num. (-&1) ^ (i + 1) * u(K.d(j + 1 + 1, i + 1, h(j + 1, σ)))"),
													d.TermAs[Fun[Nat, Real]](
														"λi:num. -((-&1) ^ i * COND(K.d(j + 1, i, σ) ∈ K.simplices(j), u(h(j, K.d(j + 1, i, σ))), &0))")),
												real_sum.Neg.At(
													d.TermAs[Fun[Nat, Real]](
														"λi:num. (-&1) ^ i * COND(K.d(j + 1, i, σ) ∈ K.simplices(j), u(h(j, K.d(j + 1, i, σ))), &0)"),
													d.TermAs[Set[Nat]]("{i:num | i ≤ j + 1}"))))
										d.Show(
											"so the alternating sum over the faces of σ is u(σ)",
											ByArith(
												inside,
												top[1],
												peel,
												GroupPremises(top[0], closed.At(d.TermAs[singularSimplex]("h(j + 1, σ)"))),
												real_pow.PowExpZeroClause.At(d.TermAs[Real]("-&1")),
												later))
									})
								c.Otherwise(
									"off the (j + 1)-simplices both vanish",
									func(d *Argument, outside Fact) {
										d.Show(
											"u vanishes there",
											By(outside, vanishes.At(σ)))
									})
							}))))
			}))
		contained := a.Have(
			"every cocycle of degree j + 1 is a coboundary",
			"cocycles(singular_cochain_complex_of(K), j + 1) ⊆ "+
				"coboundaries(singular_cochain_complex_of(K), j + 1)",
			Simp(Fwd(set_basic.SubsetDef), Fwd(cochain_complex.CoboundariesSucc.Read(complexQ))),
			Derive(func(b *Argument) {
				u := b.FixAs[singularCochain]("u")
				inCocycles := b.Assume()
				reading := b.Conjuncts(
					GroupPremises(inCocycles, primitive.At(u)),
					"the cochain reading u at the cones has degree j",
					"and u is its coboundary")
				b.Show(
					"so u is the image of that cochain",
					By(
						reading[0],
						reading[1],
						set_image.FunInImage.At(
							b.TermAs[Fun[singularCochain, singularCochain]]("singular_cochain_complex_of(K).d(j)"),
							b.TermAs[Set[singularCochain]]("singular_cochain_complex_of(K).terms(j)"),
							b.TermAs[singularCochain]("λσ:((num → real) → A). COND(σ ∈ K.simplices(j), u(h(j, σ)), &0)"))))
			}))
		a.Show(
			"and every coboundary is a cocycle",
			Unfold(cochain_complex.CochainExactAtDef),
			BySets(contained, cochain_complex.CoboundariesSubsetCocycles.Read(complexQ).At(next)))
	}),
})}

// ConvexConeAcyclic — if a continuous f takes U into a convex set C of
// Euclidean space and a continuous g brings C back into U with g ∘ f the
// identity on U, the singular cochains inside U are those of a point: a
// 0-cocycle takes one value on all points of U, and in positive degree every
// cocycle is a coboundary. The cone from a point a of C, taken in C and
// carried back by g, is a cone on the singular simplices inside U
// (ConeSimplexIn, ConeFirstFace, ConeLaterFaces), so SimplicialConeAcyclic
// gives the positive degrees. In degree 0 the cone over a point σ is an edge
// from σ to the point g(a) (ConeLastVertex), on which the coboundary of a
// 0-cocycle u is u(σ) − u(g(a)) (singular_cohomology.EdgeCoboundary) and vanishes.
var ConvexConeAcyclic = convexConeAcyclicThm{family.Add(registry.ProofEntry{
	Name: "ConvexConeAcyclic",
	Key:  "prop_c0f2ff598752abdd",
	Build: family.Theorem(Statement{
		Binders: "∀T:set(set(A)). " +
			"∀U:set(A). " +
			"∀n:num. " +
			"∀C:set(num → real). " +
			"∀a:(num → real). " +
			"∀f:(A → num → real). " +
			"∀g:((num → real) → A).",
		Hypotheses: []string{
			"convex(C)",
			"C ⊆ ⋃euclidean_topology(n)",
			"a ∈ C",
			"continuous_map(subtopology(T, U), subtopology(euclidean_topology(n), C), f)",
			"continuous_map(subtopology(euclidean_topology(n), C), T, g)",
			"∀z:(num → real). z ∈ C ⇒ g(z) ∈ U",
			"∀y:A. y ∈ U ⇒ g(f(y)) = y",
		},
		Conclusion: "«pointCochains»(«simplices»)",
		Abbrev: Abbrev{
			{Name: "simplices", Text: "singular_restricted_set(singular_set(T), U)"},
			{Name: "cochains", Text: "singular_cochain_complex_of(«simplices»)"},
		},
	}, func(
		arg *Argument,
		T *Expr[Set[Set[A]]],
		U *Expr[Set[A]],
		n *Expr[Nat],
		C *Expr[Set[Fun[Nat, Real]]],
		a *Expr[Fun[Nat, Real]],
		f *Arrow[A, Fun[Nat, Real]],
		g *Arrow[Fun[Nat, Real], A],
		convexity, inSpace, apex, fContinuous, gContinuous, intoU, back Fact,
	) {
		singularT := arg.TermAs[SimplicialOps[singularSimplex]]("singular_set(T)")
		K := arg.TermAs[SimplicialOps[singularSimplex]]("«simplices»")
		zero := arg.TermAs[Nat]("0")
		simplicialK := arg.Have(
			"the singular simplices inside U form a simplicial set",
			"simplicial_set(«simplices»)",
			By(
				At(singular_set.SingularSimplicialSet, T),
				At(singular_set.SingularSetSubSimplicial, T),
				At(singular_local_cochain.RestrictedSetSubset, T, singularT, U),
				At(simplicial_set.SimplicialSubsetSimplicial, singularT, K)))
		cone := arg.Have(
			"the cone over a simplex inside U is a simplex "+
				"inside U one dimension up, its first face the simplex",
			Statement{
				Binders:    "∀k:num. ∀σ:((num → real) → A).",
				Hypotheses: []string{"σ ∈ «simplices».simplices(k)"},
				Conclusion: "«coneOver»(k, σ) ∈ «simplices».simplices(k + 1) ∧ " +
					"«simplices».d(k + 1, 0, «coneOver»(k, σ)) = σ",
			},
			Derive(func(b *Argument) {
				k := b.FixAs[Nat]("k")
				σ := b.FixAs[singularSimplex]("σ")
				inside := b.Assume()
				b.Show(
					"the cone lies in U, and its face opposite the apex is σ",
					By(
						convexity,
						inSpace,
						apex,
						fContinuous,
						gContinuous,
						intoU,
						back,
						inside,
						ConeSimplexIn.At(T, U, n, C, a, f, g, k, σ),
						ConeFirstFace.At(T, U, a, f, g, k, σ),
						At(singular_set.RestrictedSetDef, singularT, U)))
			}))
		faces := arg.Have(
			"the later faces of the cone over a simplex are the cones over its faces",
			Statement{
				Binders:    "∀k i:num. ∀σ:((num → real) → A).",
				Hypotheses: []string{"σ ∈ «simplices».simplices(k + 1)", "i ≤ k + 1"},
				Conclusion: "«simplices».d(k + 1 + 1, i + 1, «coneOver»(k + 1, σ)) = " +
					"«coneOver»(k, «simplices».d(k + 1, i, σ))",
			},
			By(At(ConeLaterFaces, T, a, f, g), At(singular_set.RestrictedSetDef, singularT, U)))
		vertexValue := arg.Have(
			"a 0-cocycle takes at every point of U its value at the point g(a)",
			Statement{
				Binders:    "∀u:(((num → real) → A) → real). ∀σ:((num → real) → A).",
				Hypotheses: []string{"u ∈ cocycles(«cochains», 0)", "σ ∈ «simplices».simplices(0)"},
				Conclusion: "u(σ) = u(normalize_on(euclidean_simplex(0), junk, λt:(num → real). g(a)))",
			},
			Derive(func(b *Argument) {
				u := b.FixAs[singularCochain]("u")
				σ := b.FixAs[singularSimplex]("σ")
				given := b.Conjuncts(
					b.Assume(),
					"u is a 0-cocycle",
					"σ is a point of U")
				closed := b.Have(
					"the coboundary of u vanishes",
					"«cochains».d(0, u) = «cochains».zero",
					By(b.Simplified(given[0], Fwd(cochain_complex.CocyclesDef))))
				edge := b.Have(
					"the cone over σ is an edge inside U",
					"«coneOver»(0, σ) ∈ «simplices».simplices(1)",
					ByArith(given[1], cone.At(zero, σ)))
				ends := b.Have(
					"from σ to g(a), so the coboundary of u there is u(σ) less u at g(a)",
					"«cochains».d(0, u, «coneOver»(0, σ)) = "+
						"u(σ) - u(normalize_on(euclidean_simplex(0), junk, λt:(num → real). g(a)))",
					ByArith(
						edge,
						given[1],
						back,
						ConeFirstFace.At(T, U, a, f, g, zero, σ),
						ConeLastVertex.At(T, a, f, g, σ),
						singular_cohomology.EdgeCoboundary.At(
							b.TermAs[SimplicialOps[singularSimplex]]("«simplices»"),
							u,
							b.TermAs[singularSimplex]("«coneOver»(0, σ)")),
						singular_set.RestrictedSetDef))
				vanishes := b.Have(
					"which vanishes, u being a cocycle",
					"«cochains».d(0, u, «coneOver»(0, σ)) = &0",
					By(closed, At(singular_cohomology.ComplexOfDef, K)))
				b.Show(
					"so u takes the same value at σ and at g(a)",
					ByArith(vanishes, ends))
			}))
		arg.Show(
			"the cochains inside U are those of a point",
			SplitConj(
				Case(
					"a 0-cocycle takes one value on all points of U",
					By(vertexValue)),
				Case(
					"in positive degree the cone makes every cocycle a coboundary",
					By(
						simplicialK,
						cone,
						faces,
						At(
							SimplicialConeAcyclic, K, arg.TermAs[Fun2[Nat, singularSimplex, singularSimplex]]("«coneOver»"))))))
	}),
})}
