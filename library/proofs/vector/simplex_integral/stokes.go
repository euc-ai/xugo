// stokes.go — Stokes's theorem for a k-form on the reduced simplex. Its
// scalar half (SimplexAlternatingDivergence) sums the coordinate divergence
// formula (SimplexDivergence) with alternating signs: for functions f_j
// smooth near the reduced (k + 1)-simplex, the integral of Σ_j (−1)^j ∂_j f_j
// is the integral of Σ_j (−1)^j f_j over the slanted face, read through the
// affine coordinates A_k, plus the alternating sum of the integrals of f_j
// over the faces x_j = 0, read through the cofaces δʲ. The forms half
// (EuclideanSimplexStokes) reduces dα to that: the affine coordinates are
// smooth, their Jacobian the tangent frame
// (euclidean_simplex.AffineCoordinatesSmooth); the first coface after them is
// the affine coordinates one dimension up after them
// (euclidean_simplex.AffineCoordinatesFirstFace), and the later cofaces
// commute with them one place up (euclidean_simplex.AffineCoordinatesFace),
// each smooth with the coordinate frame without e_j for Jacobian
// (euclidean_simplex.CofaceSmooth). Pulled back along the affine
// coordinates, dα on the tangent frame is Σ_j (−1)^j ∂_j f_j, f_j the
// pullback's values on the coordinate frames without e_j, and the faces of α
// are the scalar half's face terms.

package simplex_integral

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/real/real_pow"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/topology/continuous"
	"github.com/euc-ai/xugo/library/proofs/topology/topological_space"
	"github.com/euc-ai/xugo/library/proofs/vector/euclidean_simplex"
	"github.com/euc-ai/xugo/library/proofs/vector/euclidean_topology"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_form"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_smooth"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_space"
	"github.com/euc-ai/xugo/library/registry"
)

// pointMap is the Go type of a map of ℝᵐ into ℝⁿ.
type pointMap = Fun2[point, Nat, Real]

// SimplexAlternatingDivergence — the divergence theorem on the reduced
// simplex, summed with alternating signs: for functions f_0, …, f_k smooth on
// an open V holding the reduced (k + 1)-simplex, the integral over it of
// Σ_j (−1)^j ∂_j f_j is the integral over the reduced k-simplex of
// Σ_j (−1)^j f_j ∘ A_k, the face 0 term, plus the alternating sum of the
// integrals of f_j ∘ δʲ, the face j + 1 terms. Each ∂_j f_j integrates to
// f_j ∘ A_k less f_j ∘ δʲ (SimplexDivergence); the integrands being
// continuous, the integrals of the two sums are the sums of the integrals
// (ReducedSimplexIntegralSum), the signs coming out of them
// (ReducedSimplexIntegralScale).
var SimplexAlternatingDivergence = simplexAlternatingDivergenceThm{family.Add(registry.ProofEntry{
	Name: "SimplexAlternatingDivergence",
	Key:  "prop_36a942584e9d3a6c",
	Build: family.Theorem(Statement{
		Binders: "∀k:num. ∀V:set(num → real). ∀f:(num → (num → real) → real).",
		Hypotheses: []string{
			"V ∈ euclidean_topology(k + 1)",
			"«reduced simplex»(k + 1) ⊆ V",
			"∀j:num. j < k + 1 ⇒ vec_smooth_on⟨k + 1⟩(V, f(j))",
		},
		Conclusion: "«simplex integral»(k + 1, " +
			"    λx:(num → real). Σ_{j<k + 1} (-&1) ^ j * partial_derivative(f(j), j, x)) = " +
			"«simplex integral»(k, " +
			"    λy:(num → real). Σ_{j<k + 1} (-&1) ^ j * f(j, simplex_affine_coordinates(k, y))) + " +
			"Σ_{j<k + 1} (-&1) ^ (j + 1) * " +
			"«simplex integral»(k, λy:(num → real). f(j, euclidean_coface(j, y)))",
		Abbrev: Abbrev{
			{Name: "simplex integral", Text: "λm:num. λh:((num → real) → real). " +
				"    vec_integral⟨m⟩(λx:(num → real). " +
				"            COND(vec⟨m⟩(x) ∧ simplex_affine_coordinates(m, x) ∈ euclidean_simplex(m), h(x), &0))"},
			{Name: "reduced simplex", Text: "λm:num. " +
				"    {x:num → real | vec⟨m⟩(x) ∧ simplex_affine_coordinates(m, x) ∈ euclidean_simplex(m)}"},
		},
	}, func(
		a *Argument,
		k *Expr[Nat],
		V *Expr[Set[point]],
		f *Expr[Fun[Nat, Fun[point, Real]]],
		open, contains, smooth Fact,
	) {
		k1 := a.TermAs[Nat]("k + 1")
		affineK := a.TermAs[pointMap]("simplex_affine_coordinates(k)")
		spaceK := a.TermAs[Set[point]]("{x:num → real | vec⟨k⟩(x)}")
		coordinatesK := a.Conjuncts(
			At(euclidean_simplex.AffineCoordinatesSmooth, k),
			"A_k is smooth on ℝᵏ",
			"its Jacobian is the tangent frame")
		continuityK := a.Have(
			"A_k is continuous from ℝᵏ into ℝᵏ⁺¹",
			"continuous_map(euclidean_topology(k), euclidean_topology(k + 1), simplex_affine_coordinates(k))",
			By(
				coordinatesK[0],
				At(vec_smooth.VecSmoothMapContinuous, k, k1, spaceK, affineK),
				topological_space.SubtopologySelf.At(a.TermAs[Set[Set[point]]]("euclidean_topology(k)")),
				euclidean_topology.EuclideanSpace.At(k)))
		vSub := a.Have(
			"V, open in ℝᵏ⁺¹, lies in it",
			"V ⊆ {x:num → real | vec⟨k + 1⟩(x)}",
			BySets(open, euclidean_topology.EuclideanSpace.At(k1)))
		inV := a.Have(
			"the reduced (k + 1)-simplex lies in V, pointwise",
			Statement{
				Binders: "∀x:(num → real).",
				Hypotheses: []string{
					"vec⟨k + 1⟩(x)",
					"simplex_affine_coordinates(k + 1, x) ∈ euclidean_simplex(k + 1)",
				},
				Conclusion: "x ∈ V",
			},
			BySets(contains))

		// Each ∂_j f_j integrates by the divergence theorem.
		divergence := a.Have(
			"the integral of ∂_j f_j, with its sign, is f_j at the slanted face less f_j at the face x_j = 0",
			Statement{
				Binders: "∀j:num.",
				Hypotheses: []string{
					"j < k + 1",
				},
				Conclusion: "(-&1) ^ j * " +
					"«simplex integral»(k + 1, λx:(num → real). partial_derivative(f(j), j, x)) = " +
					"(-&1) ^ j * " +
					"(«simplex integral»(k, λy:(num → real). f(j, simplex_affine_coordinates(k, y))) - " +
					"    «simplex integral»(k, λy:(num → real). f(j, euclidean_coface(j, y))))",
			},
			Derive(func(b *Argument) {
				j := b.FixAs[Nat]("j")
				early := b.Assume()
				atMost := b.Have(
					"j is at most k",
					"j ≤ k",
					ByArith(early))
				b.Show(
					"by the divergence theorem on the reduced simplex inside V",
					By(
						inV,
						GroupPremises(early, smooth.At(j)),
						atMost,
						At(SimplexDivergence, k, j, V, b.TermAs[Fun[point, Real]]("f(j)"))))
			}))

		// The integrands are continuous on the reduced simplices, so the
		// simplex integral splits their sums.
		continuousDerivatives := a.Have(
			"each (−1)^j ∂_j f_j is continuous on the reduced (k + 1)-simplex",
			Statement{
				Binders: "∀j:num.",
				Hypotheses: []string{
					"j < k + 1",
				},
				Conclusion: "continuous_map(subtopology(euclidean_topology(k + 1), «reduced simplex»(k + 1)), " +
					"    real_topology, " +
					"    λx:(num → real). (-&1) ^ j * partial_derivative(f(j), j, x))",
			},
			Derive(func(b *Argument) {
				j := b.FixAs[Nat]("j")
				early := b.Assume()
				smoothJ := b.Have(
					"f_j is smooth on V",
					"vec_smooth_on⟨k + 1⟩(V, f(j))",
					By(GroupPremises(early, smooth.At(j))))
				partial := b.Conjuncts(
					GroupPremises(
						smoothJ,
						early,
						At(vec_smooth.SmoothPartial, k1, V, b.TermAs[Fun[point, Real]]("f(j)"), j)),
					"∂_j f_j is smooth on V",
					"and is the partial derivative there")
				scaled := b.Have(
					"so is (−1)^j ∂_j f_j",
					"vec_smooth_on⟨k + 1⟩(V, λx:(num → real). (-&1) ^ j * partial_derivative(f(j), j, x))",
					By(open, vSub, partial[0], vec_smooth.SmoothConst, vec_smooth.SmoothMul))
				b.Show(
					"smooth on V, it is continuous on the reduced simplex inside V",
					By(contains, scaled, vec_smooth.SmoothSubset, vec_smooth.SmoothOnContinuous))
			}))
		Y, YDef := a.LetAs[Set[point]](
			"Y", "preimage_on(⋃euclidean_topology(k), simplex_affine_coordinates(k), V)")
		yOpen := a.Have(
			"Y, the points A_k carries into V, is open in ℝᵏ",
			"Y ∈ euclidean_topology(k)",
			By(Normalized, YDef, open, continuous.PreimageOpen.Read(continuityK).AsFact().At(V)))
		ySub := a.Have(
			"Y lies in ℝᵏ",
			"Y ⊆ {x:num → real | vec⟨k⟩(x)}",
			YDef.Rw(),
			Simp(Fwd(euclidean_topology.EuclideanSpace), Fwd(functions.PreimageOnDef)),
			BySets())
		ySmooth := a.Have(
			"A_k is smooth on Y",
			"vec_smooth_map_on⟨k, k + 1⟩(Y, simplex_affine_coordinates(k))",
			By(ySub, coordinatesK[0], At(vec_smooth.VecSmoothMapSubset, k, k1, spaceK, Y, affineK)))
		yInto := a.Have(
			"and carries Y into V",
			"∀x:(num → real). x ∈ Y ⇒ simplex_affine_coordinates(k, x) ∈ V",
			YDef.Rw(),
			Simp(Fwd(functions.PreimageOnDef)),
			BySets())
		carried := a.Have(
			"A_k carries the reduced k-simplex into the reduced (k + 1)-simplex",
			Statement{
				Binders: "∀y:(num → real).",
				Hypotheses: []string{
					"y ∈ «reduced simplex»(k)",
				},
				Conclusion: "simplex_affine_coordinates(k, y) ∈ «reduced simplex»(k + 1)",
			},
			Derive(func(b *Argument) {
				y := b.FixAs[point]("y")
				inside := b.Assume()
				b.Show(
					"read through the reduced simplices of size 1",
					By(
						inside,
						At(euclidean_simplex.SimplexReading, k, y),
						At(euclidean_simplex.SimplexReading, k1, b.TermAs[point]("simplex_affine_coordinates(k, y)")),
						AffineCoordinatesInSimplex.At(k, y)))
			}))
		simplexInY := a.Have(
			"so the reduced k-simplex lies in Y",
			"«reduced simplex»(k) ⊆ Y",
			YDef.Rw(),
			Simp(Fwd(functions.PreimageOnDef), Fwd(euclidean_topology.EuclideanSpace)),
			BySets(carried, contains))
		continuousValues := a.Have(
			"each (−1)^j f_j ∘ A_k is continuous on the reduced k-simplex",
			Statement{
				Binders: "∀j:num.",
				Hypotheses: []string{
					"j < k + 1",
				},
				Conclusion: "continuous_map(subtopology(euclidean_topology(k), «reduced simplex»(k)), " +
					"    real_topology, " +
					"    λy:(num → real). (-&1) ^ j * f(j, simplex_affine_coordinates(k, y)))",
			},
			Derive(func(b *Argument) {
				j := b.FixAs[Nat]("j")
				early := b.Assume()
				composite := b.Have(
					"f_j ∘ A_k is smooth on Y",
					"vec_smooth_on⟨k⟩(Y, λy:(num → real). f(j, simplex_affine_coordinates(k, y)))",
					By(
						yOpen,
						open,
						ySmooth,
						yInto,
						GroupPremises(early, smooth.At(j)),
						At(vec_smooth.SmoothCompose, k, k1, Y, V, affineK, b.TermAs[Fun[point, Real]]("f(j)"))))
				scaled := b.Have(
					"so is (−1)^j f_j ∘ A_k",
					"vec_smooth_on⟨k⟩(Y, λy:(num → real). (-&1) ^ j * f(j, simplex_affine_coordinates(k, y)))",
					By(yOpen, ySub, composite, vec_smooth.SmoothConst, vec_smooth.SmoothMul))
				b.Show(
					"smooth on Y, it is continuous on the reduced simplex inside Y",
					By(simplexInY, scaled, vec_smooth.SmoothSubset, vec_smooth.SmoothOnContinuous))
			}))
		signs := a.Have(
			"a sign comes out of the simplex integral",
			"∀m:num. ∀h:(num → (num → real) → real). ∀j:num. "+
				"    «simplex integral»(m, λx:(num → real). (-&1) ^ j * h(j, x)) = "+
				"    (-&1) ^ j * «simplex integral»(m, h(j))",
			Derive(func(b *Argument) {
				m := b.FixAs[Nat]("m")
				b.FixAs[Fun[Nat, Fun[point, Real]]]("h")
				b.FixAs[Nat]("j")
				b.Show(
					"read through the reduced simplex of size 1, the constant (−1)^j comes out",
					Simp(Rev(euclidean_simplex.SimplexReading)),
					By(At(
						ReducedSimplexIntegralScale,
						m,
						b.TermAs[Real]("&1"),
						b.TermAs[Real]("(-&1) ^ j"),
						b.TermAs[Fun[point, Real]]("h(j)"))))
			}))

		// The left side: Σ_j (−1)^j ∫∂_j f_j, each by the divergence theorem.
		derivatives := a.TermAs[Fun2[Nat, point, Real]](
			"λj:num. λx:(num → real). partial_derivative(f(j), j, x)")
		lhsIntegrands := a.TermAs[Fun2[Nat, point, Real]](
			"λj:num. λx:(num → real). (-&1) ^ j * partial_derivative(f(j), j, x)")
		lhsTerms := a.BigOpAs[Nat, Real](
			"Σ_{j<k + 1} «simplex integral»(k + 1, λx:(num → real). (-&1) ^ j * partial_derivative(f(j), j, x))")
		lhsScaled := a.BigOpAs[Nat, Real]("Σ_{j<k + 1} (-&1) ^ j * " +
			"«simplex integral»(k + 1, λx:(num → real). partial_derivative(f(j), j, x))")
		lhsFaces := a.BigOpAs[Nat, Real]("Σ_{j<k + 1} (-&1) ^ j * " +
			"(«simplex integral»(k, λy:(num → real). f(j, simplex_affine_coordinates(k, y))) - " +
			"    «simplex integral»(k, λy:(num → real). f(j, euclidean_coface(j, y))))")
		left := a.Have(
			"so the left side is Σ_j (−1)^j (∫ f_j ∘ A_k − ∫ f_j ∘ δʲ)",
			"«simplex integral»(k + 1, "+
				"    λx:(num → real). Σ_{j<k + 1} (-&1) ^ j * partial_derivative(f(j), j, x)) = "+
				"Σ_{j<k + 1} (-&1) ^ j * "+
				"(«simplex integral»(k, λy:(num → real). f(j, simplex_affine_coordinates(k, y))) - "+
				"    «simplex integral»(k, λy:(num → real). f(j, euclidean_coface(j, y))))",
			CalcEq(
				Leg(
					lhsTerms,
					"the integral of the sum of continuous integrands is the sum of the integrals",
					By(continuousDerivatives, At(ReducedSimplexIntegralSum, k1, k1, lhsIntegrands))),
				Leg(
					lhsScaled,
					"each sign comes out of its integral",
					By(
						signs.At(k1, derivatives),
						real_sum.CongruenceEverywhere.At(lhsTerms.Range(), lhsTerms.Summand(), lhsScaled.Summand()))),
				FinalLeg(
					"each ∫∂_j f_j by the divergence theorem",
					By(
						divergence,
						real_sum.Congruence.At(lhsScaled.Range(), lhsScaled.Summand(), lhsFaces.Summand())))))

		// Face 0: the integral of Σ_j (−1)^j f_j ∘ A_k is Σ_j (−1)^j ∫ f_j ∘ A_k.
		values := a.TermAs[Fun2[Nat, point, Real]](
			"λj:num. λy:(num → real). f(j, simplex_affine_coordinates(k, y))")
		faceValues := a.TermAs[Fun2[Nat, point, Real]](
			"λj:num. λy:(num → real). (-&1) ^ j * f(j, simplex_affine_coordinates(k, y))")
		faceTerms := a.BigOpAs[Nat, Real](
			"Σ_{j<k + 1} «simplex integral»(k, λy:(num → real). (-&1) ^ j * f(j, simplex_affine_coordinates(k, y)))")
		faceScaled := a.BigOpAs[Nat, Real]("Σ_{j<k + 1} (-&1) ^ j * " +
			"«simplex integral»(k, λy:(num → real). f(j, simplex_affine_coordinates(k, y)))")
		firstFace := a.Have(
			"face 0 integrates as Σ_j (−1)^j ∫ f_j ∘ A_k",
			"«simplex integral»(k, "+
				"    λy:(num → real). Σ_{j<k + 1} (-&1) ^ j * f(j, simplex_affine_coordinates(k, y))) = "+
				"Σ_{j<k + 1} (-&1) ^ j * "+
				"«simplex integral»(k, λy:(num → real). f(j, simplex_affine_coordinates(k, y)))",
			CalcEq(
				Leg(
					faceTerms,
					"the integral of the sum of continuous integrands is the sum of the integrals",
					By(continuousValues, At(ReducedSimplexIntegralSum, k, k1, faceValues))),
				FinalLeg(
					"each sign comes out of its integral",
					By(
						signs.At(k, values),
						real_sum.CongruenceEverywhere.At(faceTerms.Range(), faceTerms.Summand(), faceScaled.Summand())))))

		// Regrouped, the left side is face 0 and the later faces.
		laterValues := a.BigOpAs[Nat, Real]("Σ_{j<k + 1} (-&1) ^ (j + 1) * " +
			"«simplex integral»(k, λy:(num → real). f(j, euclidean_coface(j, y)))")
		combined := a.TermAs[Fun[Nat, Real]]("λj:num. " +
			"    (-&1) ^ j * " +
			"    «simplex integral»(k, λy:(num → real). f(j, simplex_affine_coordinates(k, y))) + " +
			"    (-&1) ^ (j + 1) * «simplex integral»(k, λy:(num → real). f(j, euclidean_coface(j, y)))")
		termwise := a.Have(
			"(−1)^j (a − b) = (−1)^j a + (−1)^(j + 1) b, term by term",
			"∀j:num. "+
				"    (-&1) ^ j * "+
				"    («simplex integral»(k, λy:(num → real). f(j, simplex_affine_coordinates(k, y))) - "+
				"        «simplex integral»(k, λy:(num → real). f(j, euclidean_coface(j, y)))) = "+
				"    (-&1) ^ j * "+
				"    «simplex integral»(k, λy:(num → real). f(j, simplex_affine_coordinates(k, y))) + "+
				"    (-&1) ^ (j + 1) * «simplex integral»(k, λy:(num → real). f(j, euclidean_coface(j, y)))",
			Derive(func(b *Argument) {
				b.FixAs[Nat]("j")
				b.Show(
					"the next power of −1 is minus this one",
					Simp(Fwd(real_pow.PowAddOne)),
					ByArith())
			}))
		regrouped := a.Have(
			"so the left side's sum is face 0's sum and the later faces' sum",
			"Σ_{j<k + 1} (-&1) ^ j * "+
				"(«simplex integral»(k, λy:(num → real). f(j, simplex_affine_coordinates(k, y))) - "+
				"    «simplex integral»(k, λy:(num → real). f(j, euclidean_coface(j, y)))) = "+
				"Σ_{j<k + 1} (-&1) ^ j * "+
				"«simplex integral»(k, λy:(num → real). f(j, simplex_affine_coordinates(k, y))) + "+
				"Σ_{j<k + 1} (-&1) ^ (j + 1) * "+
				"«simplex integral»(k, λy:(num → real). f(j, euclidean_coface(j, y)))",
			By(
				termwise,
				real_sum.CongruenceEverywhere.At(lhsFaces.Range(), lhsFaces.Summand(), combined),
				num_segment.FiniteBelowStrict.At(k1),
				real_sum.Add.At(faceScaled.Summand(), laterValues.Summand(), lhsFaces.Range())))
		a.Show(
			"both sides are Σ_j (−1)^j ∫ f_j ∘ A_k + Σ_j (−1)^(j + 1) ∫ f_j ∘ δʲ",
			ByArith(left, firstFace, regrouped))
	}),
})}

// EuclideanSimplexStokes — Stokes for a k-form α on an open U ⊆ ℝᵏ⁺² holding
// Δᵏ⁺¹: the integral of dα over the reduced (k + 1)-simplex, read through its
// affine coordinates A on the tangent frame, is the alternating sum over the
// faces i ≤ k + 1 of the integral over the reduced k-simplex of α pulled back
// along the coface δⁱ. Pull α back along A to η on the preimage V of U, with
// values f_j = η(·, E_j) on the coordinate frames E_j without e_j: dα at A(x) on the tangent frame is dη at
// x on the identity frame, Σ_j (−1)^j ∂_j f_j(x); face 0, through A ∘ A_k =
// δ⁰ ∘ A_k, is η on the tangent frame at A_k(y), which is Σ_j (−1)^j f_j; face
// j + 1, through A ∘ δʲ = δʲ⁺¹ ∘ A_k, is f_j(δʲ(y)). The alternating sum of
// the divergence theorems for the f_j (SimplexAlternatingDivergence) then
// equates the two sides.
var EuclideanSimplexStokes = euclideanSimplexStokesThm{family.Add(registry.ProofEntry{
	Name: "EuclideanSimplexStokes",
	Key:  "prop_180d475841754d45",
	Build: family.Theorem(Statement{
		Binders: "∀k:num. ∀U:set(num → real). ∀α:((num → real) → (num → num → real) → real).",
		Hypotheses: []string{
			"U ∈ euclidean_topology(k + 1 + 1)",
			"euclidean_simplex(k + 1) ⊆ U",
			"vec_form_on⟨k + 1 + 1⟩(U, k, α)",
		},
		Conclusion: "«simplex integral»(k + 1, " +
			"    λx:(num → real). " +
			"        vec_exterior_derivative⟨k + 1 + 1⟩(U, " +
			"            k, " +
			"            α, " +
			"            simplex_affine_coordinates(k + 1, x), " +
			"            «edge frame»(k + 1))) = " +
			"Σ_{i∈{i:num | i ≤ k + 1}} (-&1) ^ i * " +
			"«simplex integral»(k, " +
			"    λy:(num → real). " +
			"        vec_form_pullback⟨k + 1, k + 1 + 1⟩(«coface domain»(i), " +
			"            k, " +
			"            euclidean_coface(i), " +
			"            α, " +
			"            simplex_affine_coordinates(k, y), " +
			"            «edge frame»(k)))",
		Abbrev: Abbrev{
			{Name: "simplex integral", Text: "λm:num. λh:((num → real) → real). " +
				"    vec_integral⟨m⟩(λx:(num → real). " +
				"            COND(vec⟨m⟩(x) ∧ simplex_affine_coordinates(m, x) ∈ euclidean_simplex(m), h(x), &0))"},
			{Name: "coface domain", Text: "λi:num. " +
				"    preimage_on(⋃euclidean_topology(k + 1), euclidean_coface(i), U)"},
			{Name: "reduced simplex", Text: "λm:num. " +
				"    {x:num → real | vec⟨m⟩(x) ∧ simplex_affine_coordinates(m, x) ∈ euclidean_simplex(m)}"},
			{Name: "frame without", Text: "λj:num. λa:num. λb:num. " +
				"    COND(a < k + 1 ∧ b < k, COND(a = COND(b < j, b, b + 1), &1, &0), &0)"},
		},
	}, func(
		a *Argument,
		k *Expr[Nat],
		U *Expr[Set[point]],
		α *Arrow2[point, Fun2[Nat, Nat, Real], Real],
		open, contains, form Fact,
	) {
		type formValues = Fun2[point, Fun2[Nat, Nat, Real], Real]
		zero := a.TermAs[Nat]("0")
		k1 := a.TermAs[Nat]("k + 1")
		k2 := a.TermAs[Nat]("k + 1 + 1")
		affine := a.TermAs[pointMap]("simplex_affine_coordinates(k + 1)")
		affineK := a.TermAs[pointMap]("simplex_affine_coordinates(k)")
		space := a.TermAs[Set[point]]("{x:num → real | vec⟨k + 1⟩(x)}")
		spaceK := a.TermAs[Set[point]]("{x:num → real | vec⟨k⟩(x)}")

		// The affine coordinates and the cofaces are smooth, with their Jacobians.
		coordinates := a.Conjuncts(
			At(euclidean_simplex.AffineCoordinatesSmooth, k1),
			"A is smooth on ℝᵏ⁺¹",
			"its Jacobian is the tangent frame")
		coordinatesK := a.Conjuncts(
			At(euclidean_simplex.AffineCoordinatesSmooth, k),
			"A_k is smooth on ℝᵏ",
			"its Jacobian is the tangent frame")
		continuity := a.Have(
			"A is continuous from ℝᵏ⁺¹ into ℝᵏ⁺²",
			"continuous_map(euclidean_topology(k + 1), "+
				"    euclidean_topology(k + 1 + 1), "+
				"    simplex_affine_coordinates(k + 1))",
			By(
				coordinates[0],
				At(vec_smooth.VecSmoothMapContinuous, k1, k2, space, affine),
				topological_space.SubtopologySelf.At(a.TermAs[Set[Set[point]]]("euclidean_topology(k + 1)")),
				euclidean_topology.EuclideanSpace.At(k1)))

		// V, the points A carries into U, and η, α pulled back to V along A.
		V, VDef := a.LetAs[Set[point]](
			"V", "preimage_on(⋃euclidean_topology(k + 1), simplex_affine_coordinates(k + 1), U)")
		η, ηDef := a.LetAs[formValues](
			"η", "vec_form_pullback⟨k + 1, k + 1 + 1⟩(V, k, simplex_affine_coordinates(k + 1), α)")
		vOpen := a.Have(
			"V is open in ℝᵏ⁺¹, A being continuous",
			"V ∈ euclidean_topology(k + 1)",
			By(Normalized, VDef, open, continuous.PreimageOpen.Read(continuity).AsFact().At(U)))
		vSub := a.Have(
			"V lies in ℝᵏ⁺¹",
			"V ⊆ {x:num → real | vec⟨k + 1⟩(x)}",
			VDef.Rw(),
			Simp(Fwd(euclidean_topology.EuclideanSpace), Fwd(functions.PreimageOnDef)),
			BySets())
		vSmooth := a.Have(
			"A is smooth on V",
			"vec_smooth_map_on⟨k + 1, k + 1 + 1⟩(V, simplex_affine_coordinates(k + 1))",
			By(vSub, coordinates[0], At(vec_smooth.VecSmoothMapSubset, k1, k2, space, V, affine)))
		vInto := a.Have(
			"and carries V into U",
			"∀x:(num → real). x ∈ V ⇒ simplex_affine_coordinates(k + 1, x) ∈ U",
			VDef.Rw(),
			Simp(Fwd(functions.PreimageOnDef)),
			BySets())
		ηForm := a.Have(
			"so η is a k-form on V",
			"vec_form_on⟨k + 1⟩(V, k, η)",
			ηDef.Rw(),
			By(vOpen, vSmooth, vInto, form, At(vec_form.PullbackForm, k1, k2, k, V, U, affine, α)))
		below := a.Have(
			"k is below k + 1",
			"k < k + 1",
			ByArith())
		vectorsInto := a.Have(
			"A_k carries ℝᵏ into ℝᵏ⁺¹",
			"∀x:(num → real). vec⟨k⟩(x) ⇒ vec⟨k + 1⟩(simplex_affine_coordinates(k, x))",
			Simp(Fwd(vec_space.VecDef)),
			ByArith(euclidean_simplex.AffineCoordinatesDef))
		spaceOpen := euclidean_topology.EuclideanSpaceOpen.At(k1)
		spaceOpenK := euclidean_topology.EuclideanSpaceOpen.At(k)
		inV := a.Have(
			"the reduced (k + 1)-simplex lies in V, A carrying it onto Δᵏ⁺¹ ⊆ U",
			Statement{
				Binders: "∀x:(num → real).",
				Hypotheses: []string{
					"vec⟨k + 1⟩(x)",
					"simplex_affine_coordinates(k + 1, x) ∈ euclidean_simplex(k + 1)",
				},
				Conclusion: "x ∈ V",
			},
			VDef.Rw(),
			Simp(Fwd(functions.PreimageOnDef), Fwd(euclidean_topology.EuclideanSpace)),
			BySets(contains))
		simplexInV := a.Have(
			"as a set",
			"«reduced simplex»(k + 1) ⊆ V",
			BySets(inV))

		// The points of the reduced k-simplex: their affine coordinates and
		// their cofaces δʲ, j ≤ k, lie in V, and the affine coordinates in every
		// face domain.
		vertexFace := a.Have(
			"A ∘ A_k = δ⁰ ∘ A_k, read at each point",
			"∀y:(num → real). "+
				"    simplex_affine_coordinates(k + 1, simplex_affine_coordinates(k, y)) = "+
				"    euclidean_coface(0, simplex_affine_coordinates(k, y))",
			By(At(euclidean_simplex.AffineCoordinatesFirstFace, k), functions.ComposeApply))
		shiftFace := a.Have(
			"A ∘ δʲ = δʲ⁺¹ ∘ A_k for j ≤ k, read at each point",
			Statement{
				Binders: "∀j:num. ∀y:(num → real).",
				Hypotheses: []string{
					"j ≤ k",
				},
				Conclusion: "simplex_affine_coordinates(k + 1, euclidean_coface(j, y)) = " +
					"euclidean_coface(j + 1, simplex_affine_coordinates(k, y))",
			},
			Derive(func(b *Argument) {
				j := b.FixAs[Nat]("j")
				b.FixAs[point]("y")
				early := b.Assume()
				b.Show(
					"the identity of the two maps, read at y",
					By(early, At(euclidean_simplex.AffineCoordinatesFace, k, j), functions.ComposeApply))
			}))
		cofaceVectors := a.Have(
			"each coface δʲ, j ≤ k, carries ℝᵏ into ℝᵏ⁺¹",
			"∀j:num. j ≤ k ⇒ ∀u:(num → real). vec⟨k⟩(u) ⇒ vec⟨k + 1⟩(euclidean_coface(j, u))",
			Derive(func(b *Argument) {
				b.FixAs[Nat]("j")
				early := b.Assume()
				b.Show(
					"past k the coface reads u past k, or the inserted 0",
					Simp(Fwd(vec_space.VecDef), Fwd(euclidean_simplex.EuclideanCofaceDef)),
					ByArith(early))
			}))
		insideU := a.Have(
			"Δᵏ⁺¹ ⊆ U, read pointwise",
			"∀t:(num → real). t ∈ euclidean_simplex(k + 1) ⇒ t ∈ U",
			BySets(contains))
		facePoints := a.Have(
			"A_k carries the reduced k-simplex onto Δᵏ, which δⁱ carries "+
				"into Δᵏ⁺¹ ⊆ U, and A ∘ A_k = δ⁰ ∘ A_k, A ∘ δʲ = δʲ⁺¹ ∘ A_k",
			Statement{
				Binders:    "∀y:(num → real).",
				Hypotheses: []string{"vec⟨k⟩(y) ∧ simplex_affine_coordinates(k, y) ∈ euclidean_simplex(k)"},
				Conclusion: "simplex_affine_coordinates(k, y) ∈ V ∧ " +
					"(∀j:num. j ≤ k ⇒ euclidean_coface(j, y) ∈ V) ∧ " +
					"(∀i:num. simplex_affine_coordinates(k, y) ∈ «coface domain»(i))",
			},
			Derive(func(b *Argument) {
				b.FixAs[point]("y")
				inside := b.Assume()
				image := b.TermAs[point]("simplex_affine_coordinates(k, y)")
				onSimplex := b.Conjuncts(
					inside,
					"y is a k-vector",
					"A_k(y) lies in Δᵏ")
				pointVec := b.Have(
					"A_k(y), a point of Δᵏ, is a (k + 1)-vector",
					"vec⟨k + 1⟩(simplex_affine_coordinates(k, y))",
					BySets(onSimplex[1], euclidean_simplex.EuclideanSimplexDef.At(k)))
				faces := b.Have(
					"every coface of A_k(y) lies in Δᵏ⁺¹",
					"∀i:num. euclidean_coface(i, simplex_affine_coordinates(k, y)) ∈ euclidean_simplex(k + 1)",
					b.ForEach(func(i *Expr[Nat]) Action {
						return By(onSimplex[1], euclidean_simplex.CofaceSimplex.At(k, i, image))
					}))
				b.Show(
					"in V and in every face domain",
					VDef.Rw(),
					Simp(Fwd(functions.PreimageOnDef), Fwd(euclidean_topology.EuclideanSpace)),
					SplitConjAll(
						Case(
							"A(A_k(y)) = δ⁰(A_k(y)) ∈ Δᵏ⁺¹ ⊆ U",
							By(pointVec, vertexFace.At(b.TermAs[point]("y")), faces.At(zero), insideU)),
						Case(
							"A(δʲ(y)) = δʲ⁺¹(A_k(y)) ∈ Δᵏ⁺¹ ⊆ U",
							Derive(func(c *Argument) {
								j := c.FixAs[Nat]("j")
								early := c.Assume()
								c.Show(
									"δʲ(y) is a (k + 1)-vector whose affine coordinates are a face of A_k(y)",
									By(
										onSimplex[0],
										GroupPremises(early, cofaceVectors.At(j)),
										GroupPremises(early, shiftFace.At(j, c.TermAs[point]("y"))),
										faces.At(c.TermAs[Nat]("j + 1")),
										insideU))
							})),
						Case(
							"A_k(y) is a (k + 1)-vector whose cofaces lie in Δᵏ⁺¹ ⊆ U",
							By(pointVec, faces, insideU))))
			}))
		derivative := a.TermAs[formValues]("vec_exterior_derivative⟨k + 1 + 1⟩(U, k, α)")
		lhsPoint := a.Have(
			"dα at A(x) on the tangent frame is dη at x on the "+
				"identity frame, the alternating sum of the ∂_j f_j",
			Statement{
				Binders: "∀x:(num → real).",
				Hypotheses: []string{
					"x ∈ V",
				},
				Conclusion: "vec_exterior_derivative⟨k + 1 + 1⟩(U, " +
					"    k, " +
					"    α, " +
					"    simplex_affine_coordinates(k + 1, x), " +
					"    «edge frame»(k + 1)) = " +
					"Σ_{j<k + 1} (-&1) ^ j * partial_derivative(λz:(num → real). η(z, «frame without»(j)), j, x)",
			},
			Derive(func(b *Argument) {
				x := b.FixAs[point]("x")
				inside := b.Assume()
				b.Show(
					"through the pullback along A",
					CalcEq(
						Leg(
							b.Term("vec_exterior_derivative⟨k + 1 + 1⟩(U, "+
								"    k, "+
								"    α, "+
								"    simplex_affine_coordinates(k + 1, x), "+
								"    vec_jacobian_matrix⟨k + 1, k + 1 + 1⟩(simplex_affine_coordinates(k + 1), x))"),
							"the tangent frame is the Jacobian of A",
							By(coordinates[1].At(x))),
						Leg(
							b.Term("vec_form_pullback⟨k + 1, k + 1 + 1⟩(V, "+
								"    k + 1, "+
								"    simplex_affine_coordinates(k + 1), "+
								"    vec_exterior_derivative⟨k + 1 + 1⟩(U, k, α), "+
								"    x, "+
								"    λi:num. λj:num. COND(i = j, &1, &0))"),
							"which is the pullback of dα along A, read on the identity frame",
							By(inside, At(vec_form.PullbackIdentityFrame, k1, k2, V, affine, derivative, x))),
						Leg(
							b.Term("vec_exterior_derivative⟨k + 1⟩(V, k, η, x, λi:num. λj:num. COND(i = j, &1, &0))"),
							"pulling back commutes with d",
							By(
								ηDef,
								vOpen,
								vSmooth,
								vInto,
								form,
								At(vec_form.PullbackExteriorDerivative, k1, k2, k, V, U, affine, α))),
						FinalLeg(
							"on the identity frame dη is the alternating sum of the ∂_j f_j",
							By(below, inside, At(vec_form.ExteriorDerivativeIdentityFrame, k1, k, V, η, x)))))
			}))
		jacobianInto := a.Have(
			"A_k carries ℝᵏ into ℝᵏ⁺¹, a set",
			Statement{
				Binders: "∀x:(num → real).",
				Hypotheses: []string{
					"x ∈ {x:num → real | vec⟨k⟩(x)}",
				},
				Conclusion: "simplex_affine_coordinates(k, x) ∈ {x:num → real | vec⟨k + 1⟩(x)}",
			},
			BySets(vectorsInto))
		face0 := a.Have(
			"face 0 reads η at A_k(y) on the tangent frame, which is the alternating sum of the f_j there",
			Statement{
				Binders: "∀y:(num → real).",
				Hypotheses: []string{
					"vec⟨k⟩(y)",
					"simplex_affine_coordinates(k, y) ∈ euclidean_simplex(k)",
				},
				Conclusion: "vec_form_pullback⟨k + 1, k + 1 + 1⟩(«coface domain»(0), " +
					"    k, " +
					"    euclidean_coface(0), " +
					"    α, " +
					"    simplex_affine_coordinates(k, y), " +
					"    «edge frame»(k)) = " +
					"Σ_{j<k + 1} (-&1) ^ j * η(simplex_affine_coordinates(k, y), «frame without»(j))",
			},
			Derive(func(b *Argument) {
				y := b.FixAs[point]("y")
				inside := b.Assume()
				places := b.Conjuncts(
					GroupPremises(inside, facePoints.At(y)),
					"A_k(y) lies in V",
					"the cofaces of y lie in V",
					"A_k(y) lies in every face domain")
				onVectors := b.Conjuncts(
					inside,
					"y is a k-vector",
					"A_k(y) lies in Δᵏ")
				coface0 := b.TermAs[pointMap]("euclidean_coface(0)")
				b.Show(
					"through the chain rule along A_k",
					CalcEq(
						Leg(
							b.Term("vec_form_pullback⟨k + 1, k + 1 + 1⟩(«coface domain»(0), "+
								"    k, "+
								"    euclidean_coface(0), "+
								"    α, "+
								"    simplex_affine_coordinates(k, y), "+
								"    vec_jacobian_matrix⟨k, k + 1⟩(simplex_affine_coordinates(k), y))"),
							"the tangent frame is the Jacobian of A_k",
							By(coordinatesK[1].At(y))),
						Leg(
							b.Term("α(euclidean_coface(0, simplex_affine_coordinates(k, y)), "+
								"    vec_jacobian_matrix⟨k, k + 1 + 1⟩(euclidean_coface(0) ∘ simplex_affine_coordinates(k), y))"),
							"by the chain rule the pullback along δ⁰ reads α on the Jacobian of δ⁰ ∘ A_k",
							By(
								spaceOpenK,
								spaceOpen,
								coordinatesK[0],
								jacobianInto,
								At(euclidean_simplex.CofaceSmooth, k1, zero),
								onVectors[0],
								places[2].At(zero),
								At(
									vec_form.PullbackAtJacobian,
									k,
									k1,
									k2,
									spaceK,
									space,
									b.TermAs[Set[point]]("«coface domain»(0)"),
									affineK,
									coface0,
									α,
									y))),
						Leg(
							b.Term("α(simplex_affine_coordinates(k + 1, simplex_affine_coordinates(k, y)), "+
								"    vec_jacobian_matrix⟨k, k + 1 + 1⟩( "+
								"        simplex_affine_coordinates(k + 1) ∘ simplex_affine_coordinates(k), y))"),
							"δ⁰ ∘ A_k = A ∘ A_k",
							By(At(euclidean_simplex.AffineCoordinatesFirstFace, k), vertexFace.At(y))),
						Leg(
							b.Term(
								"η(simplex_affine_coordinates(k, y), "+
									"    vec_jacobian_matrix⟨k, k + 1⟩(simplex_affine_coordinates(k), y))"),
							"which by the chain rule is η, the pullback along A, on the Jacobian of A_k",
							By(
								ηDef,
								spaceOpenK,
								spaceOpen,
								coordinatesK[0],
								jacobianInto,
								coordinates[0],
								onVectors[0],
								places[0],
								At(vec_form.PullbackAtJacobian, k, k1, k2, spaceK, space, V, affineK, affine, α, y))),
						Leg(
							b.Term("η(simplex_affine_coordinates(k, y), «edge frame»(k))"),
							"the Jacobian of A_k is the tangent frame",
							By(coordinatesK[1].At(y))),
						FinalLeg(
							"η, a k-form on ℝᵏ⁺¹, expands on the tangent frame by the edge frames",
							By(
								ηForm,
								vec_form.EdgeFrameExpansion.At(k, V, η, b.TermAs[point]("simplex_affine_coordinates(k, y)"))))))
			}))
		faceNext := a.Have(
			"face j + 1 reads f_j at δʲ(y)",
			Statement{
				Binders: "∀j:num. ∀y:(num → real).",
				Hypotheses: []string{
					"j ≤ k",
					"vec⟨k⟩(y)",
					"simplex_affine_coordinates(k, y) ∈ euclidean_simplex(k)",
				},
				Conclusion: "vec_form_pullback⟨k + 1, k + 1 + 1⟩(«coface domain»(j + 1), " +
					"    k, " +
					"    euclidean_coface(j + 1), " +
					"    α, " +
					"    simplex_affine_coordinates(k, y), " +
					"    «edge frame»(k)) = " +
					"η(euclidean_coface(j, y), «frame without»(j))",
			},
			Derive(func(b *Argument) {
				j := b.FixAs[Nat]("j")
				y := b.FixAs[point]("y")
				given := b.Conjuncts(
					b.Assume(),
					"j ≤ k",
					"y is a k-vector",
					"A_k(y) lies in Δᵏ")
				places := b.Conjuncts(
					GroupPremises(given[1], given[2], facePoints.At(y)),
					"A_k(y) lies in V",
					"the cofaces of y lie in V",
					"A_k(y) lies in every face domain")
				next := b.TermAs[Nat]("j + 1")
				cofaceNext := b.TermAs[pointMap]("euclidean_coface(j + 1)")
				coface := b.TermAs[pointMap]("euclidean_coface(j)")
				cofaceInto := b.Have(
					"δʲ carries ℝᵏ into ℝᵏ⁺¹, as sets",
					Statement{
						Binders: "∀x:(num → real).",
						Hypotheses: []string{
							"x ∈ {x:num → real | vec⟨k⟩(x)}",
						},
						Conclusion: "euclidean_coface(j, x) ∈ {x:num → real | vec⟨k + 1⟩(x)}",
					},
					BySets(GroupPremises(given[0], cofaceVectors.At(j))))
				smoothCoface := b.Conjuncts(
					At(euclidean_simplex.CofaceSmooth, k, j),
					"δʲ is smooth from ℝᵏ into ℝᵏ⁺¹",
					"its Jacobian is the edge frame")
				b.Show(
					"through the chain rule along A_k and along δʲ",
					CalcEq(
						Leg(
							b.Term("vec_form_pullback⟨k + 1, k + 1 + 1⟩(«coface domain»(j + 1), "+
								"    k, "+
								"    euclidean_coface(j + 1), "+
								"    α, "+
								"    simplex_affine_coordinates(k, y), "+
								"    vec_jacobian_matrix⟨k, k + 1⟩(simplex_affine_coordinates(k), y))"),
							"the tangent frame is the Jacobian of A_k",
							By(coordinatesK[1].At(y))),
						Leg(
							b.Term("α(euclidean_coface(j + 1, simplex_affine_coordinates(k, y)), "+
								"    vec_jacobian_matrix⟨k, k + 1 + 1⟩(euclidean_coface(j + 1) ∘ simplex_affine_coordinates(k), "+
								"        y))"),
							"by the chain rule the pullback along δʲ⁺¹ reads α on the Jacobian of δʲ⁺¹ ∘ A_k",
							By(
								spaceOpenK,
								spaceOpen,
								coordinatesK[0],
								jacobianInto,
								At(euclidean_simplex.CofaceSmooth, k1, next),
								given[1],
								places[2].At(next),
								At(
									vec_form.PullbackAtJacobian,
									k,
									k1,
									k2,
									spaceK,
									space,
									b.TermAs[Set[point]]("«coface domain»(j + 1)"),
									affineK,
									cofaceNext,
									α,
									y))),
						Leg(
							b.Term("α(simplex_affine_coordinates(k + 1, euclidean_coface(j, y)), "+
								"    vec_jacobian_matrix⟨k, k + 1 + 1⟩(simplex_affine_coordinates(k + 1) ∘ euclidean_coface(j), "+
								"        y))"),
							"δʲ⁺¹ ∘ A_k = A ∘ δʲ",
							By(
								GroupPremises(given[0], At(euclidean_simplex.AffineCoordinatesFace, k, j)),
								GroupPremises(given[0], shiftFace.At(j, y)))),
						Leg(
							b.Term("η(euclidean_coface(j, y), vec_jacobian_matrix⟨k, k + 1⟩(euclidean_coface(j), y))"),
							"which by the chain rule is η on the Jacobian of δʲ",
							By(
								ηDef,
								spaceOpenK,
								spaceOpen,
								smoothCoface[0],
								cofaceInto,
								coordinates[0],
								given[1],
								GroupPremises(given[0], places[1].At(j)),
								At(vec_form.PullbackAtJacobian, k, k1, k2, spaceK, space, V, coface, affine, α, y))),
						FinalLeg(
							"the Jacobian of δʲ is the edge frame",
							By(given[1], smoothCoface[1].At(y)))))
			}))
		smoothF := a.Have(
			"each f_j is smooth on V",
			"∀j:num. vec_smooth_on⟨k + 1⟩(V, λz:(num → real). η(z, «frame without»(j)))",
			Derive(func(b *Argument) {
				b.FixAs[Nat]("j")
				b.Show(
					"the values of a form on a fixed frame are smooth",
					By(
						ηForm,
						At(vec_form.FormValueSmooth, k1, k, V, η, b.TermAs[Fun2[Nat, Nat, Real]]("«frame without»(j)"))))
			}))
		scalar := a.Have(
			"the divergence theorem summed with alternating signs, for the f_j",
			"«simplex integral»(k + 1, "+
				"    λx:(num → real). "+
				"        Σ_{j<k + 1} (-&1) ^ j * "+
				"        partial_derivative(λz:(num → real). η(z, «frame without»(j)), j, x)) = "+
				"«simplex integral»(k, "+
				"    λy:(num → real). "+
				"        Σ_{j<k + 1} (-&1) ^ j * η(simplex_affine_coordinates(k, y), «frame without»(j))) + "+
				"Σ_{j<k + 1} (-&1) ^ (j + 1) * "+
				"«simplex integral»(k, λy:(num → real). η(euclidean_coface(j, y), «frame without»(j)))",
			By(
				vOpen,
				simplexInV,
				smoothF,
				At(
					SimplexAlternatingDivergence,
					k,
					V,
					a.TermAs[Fun[Nat, Fun[point, Real]]]("λj:num. λz:(num → real). η(z, «frame without»(j))"))))

		// The left side: on the reduced simplex the integrand of dα is
		// Σ_j (−1)^j ∂_j f_j.
		lhsAgree := a.Have(
			"on the reduced (k + 1)-simplex the integrand of dα is Σ_j (−1)^j ∂_j f_j",
			Statement{
				Binders: "∀x:(num → real).",
				Hypotheses: []string{
					"x ∈ «Δ»(k + 1, &1)",
				},
				Conclusion: "vec_exterior_derivative⟨k + 1 + 1⟩(U, " +
					"    k, " +
					"    α, " +
					"    simplex_affine_coordinates(k + 1, x), " +
					"    «edge frame»(k + 1)) = " +
					"Σ_{j<k + 1} (-&1) ^ j * partial_derivative(λz:(num → real). η(z, «frame without»(j)), j, x)",
			},
			Derive(func(b *Argument) {
				x := b.FixAs[point]("x")
				inside := b.Assume()
				b.Show(
					"a point of V, read through its affine coordinates",
					By(inside, At(euclidean_simplex.SimplexReading, k1, x), inV.At(x), lhsPoint.At(x)))
			}))
		left := a.Have(
			"so the integrals agree",
			"«simplex integral»(k + 1, "+
				"    λx:(num → real). "+
				"        vec_exterior_derivative⟨k + 1 + 1⟩(U, "+
				"            k, "+
				"            α, "+
				"            simplex_affine_coordinates(k + 1, x), "+
				"            «edge frame»(k + 1))) = "+
				"«simplex integral»(k + 1, "+
				"    λx:(num → real). "+
				"        Σ_{j<k + 1} (-&1) ^ j * "+
				"        partial_derivative(λz:(num → real). η(z, «frame without»(j)), j, x))",
			Simp(Rev(euclidean_simplex.SimplexReading)),
			By(lhsAgree, ReducedSimplexIntegralCongruence))

		// The right side: face 0 reads Σ_j (−1)^j f_j ∘ A_k, face j + 1 reads
		// f_j ∘ δʲ.
		face0Agree := a.Have(
			"on the reduced k-simplex the integrand of face 0 is Σ_j (−1)^j f_j ∘ A_k",
			Statement{
				Binders: "∀y:(num → real).",
				Hypotheses: []string{
					"y ∈ «Δ»(k, &1)",
				},
				Conclusion: "vec_form_pullback⟨k + 1, k + 1 + 1⟩(«coface domain»(0), " +
					"    k, " +
					"    euclidean_coface(0), " +
					"    α, " +
					"    simplex_affine_coordinates(k, y), " +
					"    «edge frame»(k)) = " +
					"Σ_{j<k + 1} (-&1) ^ j * η(simplex_affine_coordinates(k, y), «frame without»(j))",
			},
			Derive(func(b *Argument) {
				y := b.FixAs[point]("y")
				inside := b.Assume()
				b.Show(
					"read through its affine coordinates",
					By(inside, At(euclidean_simplex.SimplexReading, k, y), face0.At(y)))
			}))
		firstFace := a.Have(
			"so face 0 integrates as Σ_j (−1)^j f_j ∘ A_k",
			"«simplex integral»(k, "+
				"    λy:(num → real). "+
				"        vec_form_pullback⟨k + 1, k + 1 + 1⟩(«coface domain»(0), "+
				"            k, "+
				"            euclidean_coface(0), "+
				"            α, "+
				"            simplex_affine_coordinates(k, y), "+
				"            «edge frame»(k))) = "+
				"«simplex integral»(k, "+
				"    λy:(num → real). "+
				"        Σ_{j<k + 1} (-&1) ^ j * η(simplex_affine_coordinates(k, y), «frame without»(j)))",
			Simp(Rev(euclidean_simplex.SimplexReading)),
			By(face0Agree, ReducedSimplexIntegralCongruence))
		laterFaces := a.Have(
			"and face j + 1 as f_j ∘ δʲ, with its sign",
			Statement{
				Binders: "∀j:num.",
				Hypotheses: []string{
					"j < k + 1",
				},
				Conclusion: "(-&1) ^ (j + 1) * " +
					"«simplex integral»(k, " +
					"    λy:(num → real). " +
					"        vec_form_pullback⟨k + 1, k + 1 + 1⟩(«coface domain»(j + 1), " +
					"            k, " +
					"            euclidean_coface(j + 1), " +
					"            α, " +
					"            simplex_affine_coordinates(k, y), " +
					"            «edge frame»(k))) = " +
					"(-&1) ^ (j + 1) * " +
					"«simplex integral»(k, λy:(num → real). η(euclidean_coface(j, y), «frame without»(j)))",
			},
			Derive(func(b *Argument) {
				j := b.FixAs[Nat]("j")
				atMost := b.Have(
					"j is at most k",
					"j ≤ k",
					ByArith(b.Assume()))
				agree := b.Have(
					"on the reduced k-simplex the integrand of face j + 1 is f_j ∘ δʲ",
					Statement{
						Binders: "∀y:(num → real).",
						Hypotheses: []string{
							"y ∈ «Δ»(k, &1)",
						},
						Conclusion: "vec_form_pullback⟨k + 1, k + 1 + 1⟩(«coface domain»(j + 1), " +
							"    k, " +
							"    euclidean_coface(j + 1), " +
							"    α, " +
							"    simplex_affine_coordinates(k, y), " +
							"    «edge frame»(k)) = " +
							"η(euclidean_coface(j, y), «frame without»(j))",
					},
					Derive(func(c *Argument) {
						y := c.FixAs[point]("y")
						inside := c.Assume()
						c.Show(
							"read through its affine coordinates",
							By(atMost, inside, At(euclidean_simplex.SimplexReading, k, y), faceNext.At(j, y)))
					}))
				pulled := b.TermAs[Fun[point, Real]]("λy:(num → real). " +
					"    vec_form_pullback⟨k + 1, k + 1 + 1⟩(«coface domain»(j + 1), " +
					"        k, " +
					"        euclidean_coface(j + 1), " +
					"        α, " +
					"        simplex_affine_coordinates(k, y), " +
					"        «edge frame»(k))")
				values := b.TermAs[Fun[point, Real]](
					"λy:(num → real). η(euclidean_coface(j, y), «frame without»(j))")
				b.Show(
					"so the integrals agree",
					Simp(Rev(euclidean_simplex.SimplexReading)),
					By(agree, At(ReducedSimplexIntegralCongruence, k, b.TermAs[Real]("&1"), pulled, values)))
			}))
		faces := a.BigOpAs[Nat, Real]("Σ_{i<k + 1 + 1} (-&1) ^ i * " +
			"«simplex integral»(k, " +
			"    λy:(num → real). " +
			"        vec_form_pullback⟨k + 1, k + 1 + 1⟩(«coface domain»(i), " +
			"            k, " +
			"            euclidean_coface(i), " +
			"            α, " +
			"            simplex_affine_coordinates(k, y), " +
			"            «edge frame»(k)))")
		laterTerms := a.BigOpAs[Nat, Real]("Σ_{j<k + 1} (-&1) ^ (j + 1) * " +
			"«simplex integral»(k, " +
			"    λy:(num → real). " +
			"        vec_form_pullback⟨k + 1, k + 1 + 1⟩(«coface domain»(j + 1), " +
			"            k, " +
			"            euclidean_coface(j + 1), " +
			"            α, " +
			"            simplex_affine_coordinates(k, y), " +
			"            «edge frame»(k)))")
		laterValues := a.BigOpAs[Nat, Real]("Σ_{j<k + 1} (-&1) ^ (j + 1) * " +
			"«simplex integral»(k, λy:(num → real). η(euclidean_coface(j, y), «frame without»(j)))")
		indices := a.Have(
			"the faces are indexed by the numbers below k + 2",
			"{i:num | i ≤ k + 1} = {i:num | i < k + 1 + 1}",
			Funext(),
			ByArith())
		right := a.Have(
			"so the right side is face 0's integral and the later faces' sum",
			"Σ_{i∈{i:num | i ≤ k + 1}} (-&1) ^ i * "+
				"«simplex integral»(k, "+
				"    λy:(num → real). "+
				"        vec_form_pullback⟨k + 1, k + 1 + 1⟩(«coface domain»(i), "+
				"            k, "+
				"            euclidean_coface(i), "+
				"            α, "+
				"            simplex_affine_coordinates(k, y), "+
				"            «edge frame»(k))) = "+
				"(-&1) ^ 0 * "+
				"«simplex integral»(k, "+
				"    λy:(num → real). "+
				"        Σ_{j<k + 1} (-&1) ^ j * η(simplex_affine_coordinates(k, y), «frame without»(j))) + "+
				"Σ_{j<k + 1} (-&1) ^ (j + 1) * "+
				"«simplex integral»(k, λy:(num → real). η(euclidean_coface(j, y), «frame without»(j)))",
			CalcEq(
				Leg(
					faces,
					"the faces are indexed by the numbers below k + 2",
					By(indices)),
				Leg(
					a.Term("(-&1) ^ 0 * "+
						"«simplex integral»(k, "+
						"    λy:(num → real). "+
						"        vec_form_pullback⟨k + 1, k + 1 + 1⟩(«coface domain»(0), "+
						"            k, "+
						"            euclidean_coface(0), "+
						"            α, "+
						"            simplex_affine_coordinates(k, y), "+
						"            «edge frame»(k))) + "+
						"Σ_{j<k + 1} (-&1) ^ (j + 1) * "+
						"«simplex integral»(k, "+
						"    λy:(num → real). "+
						"        vec_form_pullback⟨k + 1, k + 1 + 1⟩(«coface domain»(j + 1), "+
						"            k, "+
						"            euclidean_coface(j + 1), "+
						"            α, "+
						"            simplex_affine_coordinates(k, y), "+
						"            «edge frame»(k)))"),
					"face 0 apart from the others",
					By(At(real_sum.SumBelowPeelFirst, k1, faces.Summand()))),
				Leg(
					a.Term("(-&1) ^ 0 * "+
						"«simplex integral»(k, "+
						"    λy:(num → real). "+
						"        Σ_{j<k + 1} (-&1) ^ j * η(simplex_affine_coordinates(k, y), «frame without»(j))) + "+
						"Σ_{j<k + 1} (-&1) ^ (j + 1) * "+
						"«simplex integral»(k, "+
						"    λy:(num → real). "+
						"        vec_form_pullback⟨k + 1, k + 1 + 1⟩(«coface domain»(j + 1), "+
						"            k, "+
						"            euclidean_coface(j + 1), "+
						"            α, "+
						"            simplex_affine_coordinates(k, y), "+
						"            «edge frame»(k)))"),
					"face 0 integrates as Σ_j (−1)^j f_j ∘ A_k",
					By(firstFace)),
				FinalLeg(
					"face j + 1 as f_j ∘ δʲ",
					By(
						laterFaces,
						real_sum.Congruence.At(laterTerms.Range(), laterTerms.Summand(), laterValues.Summand())))))
		a.Show(
			"both sides are the scalar divergence theorem's",
			ByArith(left, scalar, right))
	}),
})}
