// divergence.go — the coordinate divergence formula on the reduced simplex.
// Read with its first coordinate moved to place j, the integral of ∂_j f over
// the reduced (k+1)-simplex integrates along the segments in the direction
// e_j, and is f at the slanted face, moved likewise, minus f at the face
// x_j = 0 (CoordinateDivergence); there the affine coordinates of a k-vector y
// are 1 − Σ y followed by y (euclidean_simplex.AffineCoordinatesPrepend), and
// f read through a continuous map of ℝᵐ, here a smooth one
// (vec_smooth.SmoothMapContinuous) or the move of the first coordinate
// (MoveCoordinateContinuous), stays continuous on the simplex
// (euclidean_topology.ContinuousThroughMap). Moving the first coordinate
// keeps the sum of the coordinates (PutSum), the affine coordinates carry the
// reduced k-simplex into the reduced (k+1)-simplex
// (AffineCoordinatesInSimplex), and moving the first affine coordinate of the
// slanted face to place j does not change the integral of f over it
// (SlantedFaceInvariance). So the integral of ∂_j f over the standard
// (k+1)-simplex is f integrated over the slanted face minus f integrated over
// the face x_j = 0, both read through the standard k-simplex
// (SimplexDivergence).

package simplex_integral

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_monus"
	"github.com/euc-ai/xugo/library/proofs/real/lebesgue_integral"
	"github.com/euc-ai/xugo/library/proofs/real/lebesgue_riemann"
	"github.com/euc-ai/xugo/library/proofs/real/real_continuous"
	"github.com/euc-ai/xugo/library/proofs/real/real_derivative"
	"github.com/euc-ai/xugo/library/proofs/real/real_integral"
	"github.com/euc-ai/xugo/library/proofs/real/real_topology"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/topology/continuous"
	"github.com/euc-ai/xugo/library/proofs/topology/real_valued"
	"github.com/euc-ai/xugo/library/proofs/topology/topological_space"
	"github.com/euc-ai/xugo/library/proofs/vector/euclidean_simplex"
	"github.com/euc-ai/xugo/library/proofs/vector/euclidean_topology"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_derivative"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_integral"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_smooth"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_space"
	"github.com/euc-ai/xugo/library/registry"
)

// MoveCoordinateContinuous — moving the first coordinate to place j < m is a
// continuous map of ℝᵐ: it is linear and keeps m-vectors
// (euclidean_topology.LinearContinuous).
var MoveCoordinateContinuous = moveCoordinateContinuousThm{family.Add(registry.ProofEntry{
	Name: "MoveCoordinateContinuous",
	Key:  "prop_6a00725f44473196",
	Build: family.Theorem(Statement{
		Binders: "∀m j:num.",
		Hypotheses: []string{
			"j < m",
		},
		Conclusion: "continuous_map(euclidean_topology(m), euclidean_topology(m), «put»(j))",
	}, func(a *Argument, m, j *Expr[Nat], below Fact) {
		type point = Fun[Nat, Real]
		linear := a.Have(
			"moving a coordinate commutes with pointwise addition and scalar multiplication",
			"vec_linear(«put»(j))",
			Unfold(vec_space.VecLinearDef),
			Unfold(vec_space.VecAddDef),
			Unfold(vec_space.VecScalarMulDef))
		keeps := a.Have(
			"it keeps m-vectors, place j lying below m",
			"∀x:(num → real). vec⟨m⟩(x) ⇒ vec⟨m⟩(«put»(j, x))",
			Derive(func(b *Argument) {
				b.FixAs[point]("x")
				vanish := b.Unfolded(b.Assume(), vec_space.VecDef)
				b.Do(Unfold(vec_space.VecDef))
				i := b.FixAs[Nat]("i")
				past := b.Assume()
				b.Show(
					"past m the moved point reads x",
					ByArith(below, past, vanish.At(i)))
			}))
		a.Show(
			"a linear map keeping m-vectors is continuous",
			By(
				linear,
				keeps,
				euclidean_topology.LinearContinuous.At(m, m, a.TermAs[Fun[point, point]]("«put»(j)"))))
	}),
})}

// CoordinateDivergence — the integral over the reduced (k + 1)-simplex of
// ∂_j f, read with the first coordinate moved to place j, is f at the slanted
// face minus f at the face x_j = 0, both read through the reduced k-simplex.
// The first coordinate integrated innermost (FirstCoordinateInnermost), the
// integral over it at a k-vector y of the simplex runs along the segment
// δʲ(y) + t·e_j, t ∈ [0, 1 − Σ y], where ∂_j f is the derivative of f
// (alongSegment), and vanishes off the simplex; the two ends are f at the
// slanted face and at the face, both continuous on the simplex, so the outer
// integral splits (ReducedSimplexIntegralAdd).
var CoordinateDivergence = coordinateDivergenceThm{family.Add(registry.ProofEntry{
	Name: "CoordinateDivergence",
	Key:  "prop_27320448d504211",
	Build: family.Sections(Statement{
		Binders: "∀k j:num. ∀U:set(num → real). ∀f:((num → real) → real).",
		Hypotheses: []string{
			"«Δ»(k + 1, &1) ⊆ U",
			"vec_smooth_on⟨k + 1⟩(U, f)",
			"j ≤ k",
		},
		Conclusion: "«∫Δ»(k + 1, &1, λx:(num → real). partial_derivative(f, j, «put»(j, x))) = " +
			"«∫Δ»(k, &1, λy:(num → real). f(«put»(j, simplex_affine_coordinates(k, y)))) - " +
			"«∫Δ»(k, &1, λy:(num → real). f(euclidean_coface(j, y)))",
	}, func(ctx *Script, headline string) *GoalStackNode {
		segment := alongSegment(ctx)
		return ctx.Theorem(headline, func(
			a *Argument,
			k, j *Expr[Nat],
			U *Expr[Set[Fun[Nat, Real]]],
			f *Arrow[Fun[Nat, Real], Real],
			inU, smooth, jLe Fact,
		) {
			type point = Fun[Nat, Real]
			n := a.TermAs[Nat]("k + 1")
			one := a.TermAs[Real]("&1")
			simplex := a.TermAs[Set[point]]("«Δ»(k, &1)")
			below := a.Have(
				"place j lies below k + 1",
				"j < k + 1",
				ByArith(jLe))
			innermost := a.Have(
				"integrate the first coordinate innermost, where each slice is f at the two ends of its segment",
				"«∫Δ»(k + 1, &1, λx:(num → real). partial_derivative(f, j, «put»(j, x))) = "+
					"«∫Δ»(k, "+
					"    &1, "+
					"    λy:(num → real). f(«put»(j, simplex_affine_coordinates(k, y))) - f(euclidean_coface(j, y)))",
				By(
					inU,
					smooth,
					jLe,
					At(segment, k, j, U, f),
					At(
						FirstCoordinateInnermost,
						k,
						a.TermAs[Fun[point, Real]]("λx:(num → real). "+
							"    COND(x ∈ «Δ»(k + 1, &1), partial_derivative(f, j, «put»(j, x)), &0)")),
					vec_integral.IntegralCongruence.At(
						k,
						a.TermAs[Fun[point, Real]]("λy:(num → real). "+
							"    lebesgue_integral(λt:real. "+
							"            COND(«cons»(t, y) ∈ «Δ»(k + 1, &1), "+
							"                partial_derivative(f, j, «put»(j, «cons»(t, y))), "+
							"                &0))"),
						a.TermAs[Fun[point, Real]]("λy:(num → real). "+
							"    COND(y ∈ «Δ»(k, &1), "+
							"        f(«put»(j, simplex_affine_coordinates(k, y))) - f(euclidean_coface(j, y)), "+
							"        &0)"))))
			onPlaneSimplex := a.Have(
				"for y in the simplex, (t, y) lies in the simplex "+
					"in ℝᵏ⁺¹ for t ∈ [0, 1 − Σ y], and so do its moves",
				Statement{
					Binders: "∀y:(num → real). ∀t:real.",
					Hypotheses: []string{
						"y ∈ «Δ»(k, &1)",
						"&0 ≤ t",
						"t ≤ &1 - Σ_{i<k} y(i)",
					},
					Conclusion: "«put»(j, «cons»(t, y)) ∈ U",
				},
				Derive(func(b *Argument) {
					y := b.FixAs[point]("y")
					t := b.FixAs[Real]("t")
					given := b.Assume()
					inSimplex := b.Have(
						"the moved point lies in the simplex in ℝᵏ⁺¹",
						"«put»(j, «cons»(t, y)) ∈ «Δ»(k + 1, &1)",
						By(
							given,
							below,
							At(PrependInSimplex, k, one, y, t),
							At(PutInSimplex, j, n, one, b.TermAs[point]("«cons»(t, y)"))))
					b.Show(
						"which U holds",
						BySets(inSimplex, inU))
				}))
			slanted := a.TermAs[Fun[point, Real]](
				"λy:(num → real). f(«put»(j, simplex_affine_coordinates(k, y)))")
			face := a.TermAs[Fun[point, Real]]("λy:(num → real). f(euclidean_coface(j, y))")
			fContinuous := vec_smooth.SmoothOnContinuous.At(n, U, f)
			slantedContinuous := a.Have(
				"f at the slanted face is continuous on the simplex",
				"continuous_map(subtopology(euclidean_topology(k), «Δ»(k, &1)), "+
					"    real_topology, "+
					"    λy:(num → real). f(«put»(j, simplex_affine_coordinates(k, y))))",
				Derive(func(b *Argument) {
					affine := b.Have(
						"the affine coordinates are continuous",
						"continuous_map(euclidean_topology(k), euclidean_topology(k + 1), simplex_affine_coordinates(k))",
						By(
							At(euclidean_simplex.AffineCoordinatesSmooth, k),
							At(
								vec_smooth.SmoothMapContinuous,
								k,
								n,
								b.TermAs[Fun[point, point]]("simplex_affine_coordinates(k)"))))
					through := b.Have(
						"so is moving their first coordinate to place j",
						"continuous_map(euclidean_topology(k), "+
							"    euclidean_topology(k + 1), "+
							"    λy:(num → real). «put»(j, simplex_affine_coordinates(k, y)))",
						By(
							affine,
							below,
							At(MoveCoordinateContinuous, n, j),
							continuous.Compose.Read(affine).At(
								b.TermAs[Set[Set[point]]]("euclidean_topology(k + 1)"),
								b.TermAs[Fun[point, point]]("«put»(j)")),
							functions.ComposeApply.At(
								b.TermAs[Fun[point, point]]("«put»(j)"),
								b.TermAs[Fun[point, point]]("simplex_affine_coordinates(k)"))))
					into := b.Have(
						"which carries the simplex into U",
						"∀y:(num → real). y ∈ «Δ»(k, &1) ⇒ «put»(j, simplex_affine_coordinates(k, y)) ∈ U",
						Derive(func(c *Argument) {
							y := c.FixAs[point]("y")
							inside := c.Assume()
							top := c.TermAs[Real]("&1 - Σ_{i<k} y(i)")
							prepended := c.Have(
								"its affine coordinates are 1 − Σ y followed by y",
								"simplex_affine_coordinates(k, y) = «cons»(&1 - Σ_{i<k} y(i), y)",
								By(inside, At(euclidean_simplex.AffineCoordinatesPrepend, k, y)))
							c.Show(
								"the end of the segment",
								prepended.Rw(),
								ByArith(inside, onPlaneSimplex.At(y, top)))
						}))
					b.Show(
						"f is continuous on U",
						By(
							smooth,
							through,
							into,
							fContinuous,
							At(
								euclidean_topology.ContinuousThroughMap,
								k,
								n,
								simplex,
								U,
								b.TermAs[Fun[point, point]]("λy:(num → real). «put»(j, simplex_affine_coordinates(k, y))"),
								f)))
				}))
			faceContinuous := a.Have(
				"f at the face x_j = 0 is continuous on the simplex",
				"continuous_map(subtopology(euclidean_topology(k), «Δ»(k, &1)), "+
					"    real_topology, "+
					"    λy:(num → real). f(euclidean_coface(j, y)))",
				Derive(func(b *Argument) {
					coface := b.Have(
						"the coface is continuous",
						"continuous_map(euclidean_topology(k), euclidean_topology(k + 1), euclidean_coface(j))",
						By(
							At(euclidean_simplex.CofaceSmooth, k, j),
							At(vec_smooth.SmoothMapContinuous, k, n, b.TermAs[Fun[point, point]]("euclidean_coface(j)"))))
					into := b.Have(
						"and carries the simplex into U",
						"∀y:(num → real). y ∈ «Δ»(k, &1) ⇒ euclidean_coface(j, y) ∈ U",
						Derive(func(c *Argument) {
							y := c.FixAs[point]("y")
							inside := c.Assume()
							start := c.Have(
								"δʲ(y) is (0, y) with its first coordinate moved to place j",
								"euclidean_coface(j, y) = «put»(j, «cons»(&0, y))",
								Funext(),
								Simp(Fwd(euclidean_simplex.EuclideanCofaceDef)),
								ByArith())
							c.Show(
								"the start of the segment",
								start.Rw(),
								ByArith(inside, onPlaneSimplex.At(y, c.TermAs[Real]("&0"))))
						}))
					b.Show(
						"f is continuous on U",
						By(
							smooth,
							coface,
							into,
							fContinuous,
							At(
								euclidean_topology.ContinuousThroughMap,
								k,
								n,
								simplex,
								U,
								b.TermAs[Fun[point, point]]("euclidean_coface(j)"),
								f)))
				}))
			topology := a.Have(
				"the simplex is a space",
				"is_topology(subtopology(euclidean_topology(k), «Δ»(k, &1)))",
				By(topological_space.SubtopologyTopology, euclidean_topology.EuclideanTopology.At(k)))
			difference := a.TermAs[Fun[point, Real]](
				"λy:(num → real). f(«put»(j, simplex_affine_coordinates(k, y))) - f(euclidean_coface(j, y))")
			differenceContinuous := a.Have(
				"so is their difference",
				"continuous_map(subtopology(euclidean_topology(k), «Δ»(k, &1)), "+
					"    real_topology, "+
					"    λy:(num → real). f(«put»(j, simplex_affine_coordinates(k, y))) - f(euclidean_coface(j, y)))",
				By(
					topology,
					slantedContinuous,
					faceContinuous,
					real_valued.ContinuousRealSub.At(
						a.TermAs[Set[Set[point]]]("subtopology(euclidean_topology(k), «Δ»(k, &1))"), slanted, face)))
			differenceTame := a.Conjuncts(
				GroupPremises(differenceContinuous, At(SimplexContinuousUniform, k, one, difference)),
				"the difference is bounded on the simplex",
				"and uniformly continuous there")
			faceTame := a.Conjuncts(
				GroupPremises(faceContinuous, At(SimplexContinuousUniform, k, one, face)),
				"f at the face is bounded on the simplex",
				"and uniformly continuous there")
			added := a.Have(
				"adding f at the face back to the difference gives f at the slanted face",
				Statement{
					Binders: "∀x:(num → real).",
					Hypotheses: []string{
						"vec⟨k⟩(x)",
					},
					Conclusion: "COND(x ∈ «Δ»(k, &1), " +
						"    f(«put»(j, simplex_affine_coordinates(k, x))) - " +
						"    f(euclidean_coface(j, x)) + " +
						"    f(euclidean_coface(j, x)), " +
						"    &0) = " +
						"COND(x ∈ «Δ»(k, &1), f(«put»(j, simplex_affine_coordinates(k, x))), &0)",
				},
				ByArith())
			sum := a.Have(
				"so the integral of the difference plus that of f "+
					"at the face is the integral of f at the slanted face",
				"«∫Δ»(k, "+
					"    &1, "+
					"    λy:(num → real). "+
					"        f(«put»(j, simplex_affine_coordinates(k, y))) - f(euclidean_coface(j, y))) + "+
					"«∫Δ»(k, &1, λy:(num → real). f(euclidean_coface(j, y))) = "+
					"«∫Δ»(k, &1, λy:(num → real). f(«put»(j, simplex_affine_coordinates(k, y))))",
				By(
					differenceTame[0],
					differenceTame[1],
					faceTame[0],
					faceTame[1],
					added,
					At(ReducedSimplexIntegralAdd, k, one, difference, face),
					vec_integral.IntegralCongruence.At(
						k,
						a.TermAs[Fun[point, Real]]("λx:(num → real). "+
							"    COND(x ∈ «Δ»(k, &1), "+
							"        f(«put»(j, simplex_affine_coordinates(k, x))) - "+
							"        f(euclidean_coface(j, x)) + "+
							"        f(euclidean_coface(j, x)), "+
							"        &0)"),
						a.TermAs[Fun[point, Real]](
							"λx:(num → real). COND(x ∈ «Δ»(k, &1), f(«put»(j, simplex_affine_coordinates(k, x))), &0)"))))
			a.Show(
				"the integral of the difference is the difference of the integrals",
				ByArith(innermost, sum))
		})
	}),
})}

// alongSegment — for a k-vector y the integral over the first coordinate of
// ∂_j f at (t, y) with its first coordinate moved to place j is f at the two
// ends of the segment δʲ(y) + t·e_j, t ∈ [0, 1 − Σ y], when y lies in the
// simplex, and 0 when it does not. On the segment ∂_j f is the derivative of
// t ↦ f(δʲ(y) + t·e_j) (vec_derivative.PartialAlongLine), continuous as ∂_j f
// is differentiable there too, so the fundamental theorem applies; the
// integrand is that derivative on the segment and 0 off it, so its Lebesgue
// integral is the Riemann integral over the segment.
func alongSegment(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀k j:num. ∀U:set(num → real). ∀f:((num → real) → real). ∀y:(num → real).",
		Hypotheses: []string{
			"«Δ»(k + 1, &1) ⊆ U",
			"vec_smooth_on⟨k + 1⟩(U, f)",
			"j ≤ k",
			"vec⟨k⟩(y)",
		},
		Conclusion: "lebesgue_integral(λt:real. " +
			"        COND(«cons»(t, y) ∈ «Δ»(k + 1, &1), " +
			"            partial_derivative(f, j, «put»(j, «cons»(t, y))), " +
			"            &0)) = " +
			"COND(y ∈ «Δ»(k, &1), " +
			"    f(«put»(j, simplex_affine_coordinates(k, y))) - f(euclidean_coface(j, y)), " +
			"    &0)",
	}, func(
		a *Argument,
		k, j *Expr[Nat],
		U *Expr[Set[Fun[Nat, Real]]],
		f *Arrow[Fun[Nat, Real], Real],
		y *Expr[Fun[Nat, Real]],
		inU, smooth, jLe, isVec Fact,
	) {
		type point = Fun[Nat, Real]
		n := a.TermAs[Nat]("k + 1")
		one := a.TermAs[Real]("&1")
		zero := a.TermAs[Real]("&0")
		below := a.Have(
			"place j lies below k + 1",
			"j < k + 1",
			ByArith(jLe))
		a.Cases(a.Term("y ∈ «Δ»(k, &1)"))
		a.When(
			"inside the simplex the first coordinate runs over [0, 1 − Σ y]",
			func(b *Argument, inside Fact) {
				top := b.TermAs[Real]("&1 - Σ_{i<k} y(i)")
				partials := b.Conjuncts(
					GroupPremises(smooth, below, vec_smooth.SmoothPartial.At(n, U, f, j)),
					"∂_j f is smooth on U",
					"and is the partial derivative of f at each point of U")
				second := b.Conjuncts(
					GroupPremises(
						partials[0],
						below,
						vec_smooth.SmoothPartial.At(n, U, b.TermAs[Fun[point, Real]]("partial_derivative(f, j)"), j)),
					"∂_j ∂_j f is smooth on U",
					"and is the partial derivative of ∂_j f at each point of U")
				moved := b.Have(
					"(t, y) with its first coordinate moved to place j is δʲ(y) + t·e_j",
					"∀t:real. «put»(j, «cons»(t, y)) = euclidean_coface(j, y) + t • basis_vector(j)",
					Derive(func(c *Argument) {
						c.FixAs[Real]("t")
						c.Show(
							"coordinatewise",
							Funext(),
							Simp(
								Fwd(vec_space.VecAddDef),
								Fwd(vec_space.VecScalarMulDef),
								Fwd(vec_space.BasisVectorDef),
								Fwd(euclidean_simplex.EuclideanCofaceDef)),
							ByArith())
					}))
				onSegment := b.Have(
					"the segment lies in the simplex in ℝᵏ⁺¹, so in U",
					"∀t:real. &0 ≤ t ∧ t ≤ &1 - Σ_{i<k} y(i) ⇒ euclidean_coface(j, y) + t • basis_vector(j) ∈ U",
					Derive(func(c *Argument) {
						t := c.FixAs[Real]("t")
						within := c.Assume()
						inSimplex := c.Have(
							"the point lies in the simplex",
							"euclidean_coface(j, y) + t • basis_vector(j) ∈ «Δ»(k + 1, &1)",
							moved.At(t).RwRev(),
							By(
								within,
								inside,
								below,
								At(PrependInSimplex, k, one, y, t),
								At(PutInSimplex, j, n, one, c.TermAs[point]("«cons»(t, y)"))))
						c.Show(
							"which U holds",
							BySets(inSimplex, inU))
					}))
				F := b.TermAs[Fun[Real, Real]]("λs:real. f(euclidean_coface(j, y) + s • basis_vector(j))")
				slope := b.TermAs[Fun[Real, Real]](
					"λs:real. partial_derivative(f, j, euclidean_coface(j, y) + s • basis_vector(j))")
				segment := b.TermAs[Set[Real]]("⟦&0, &1 - Σ_{i<k} y(i)⟧")
				slopes := b.Have(
					"along the segment f has derivative ∂_j f",
					Statement{
						Binders: "∀t:real.",
						Hypotheses: []string{
							"&0 ≤ t",
							"t ≤ &1 - Σ_{i<k} y(i)",
						},
						Conclusion: "real_derivative_at(λs:real. f(euclidean_coface(j, y) + s • basis_vector(j)), " +
							"    t, " +
							"    partial_derivative(f, j, euclidean_coface(j, y) + t • basis_vector(j)))",
					},
					Derive(func(c *Argument) {
						t := c.FixAs[Real]("t")
						within := c.Assume()
						c.Show(
							"the partial derivative along e_j",
							By(
								within,
								onSegment.At(t),
								partials[1],
								vec_derivative.PartialAlongLine.At(
									f,
									j,
									c.TermAs[point]("euclidean_coface(j, y)"),
									t,
									c.TermAs[Real]("partial_derivative(f, j, euclidean_coface(j, y) + t • basis_vector(j))"))))
					}))
				slopesOfSlope := b.Have(
					"and ∂_j f has derivative ∂_j ∂_j f",
					Statement{
						Binders: "∀t:real.",
						Hypotheses: []string{
							"&0 ≤ t",
							"t ≤ &1 - Σ_{i<k} y(i)",
						},
						Conclusion: "real_derivative_at( " +
							"    λs:real. partial_derivative(f, j, euclidean_coface(j, y) + s • basis_vector(j)), " +
							"    t, " +
							"    partial_derivative(partial_derivative(f, j), " +
							"        j, " +
							"        euclidean_coface(j, y) + t • basis_vector(j)))",
					},
					Derive(func(c *Argument) {
						t := c.FixAs[Real]("t")
						within := c.Assume()
						c.Show(
							"the partial derivative along e_j",
							By(
								within,
								onSegment.At(t),
								second[1],
								vec_derivative.PartialAlongLine.At(
									c.TermAs[Fun[point, Real]]("partial_derivative(f, j)"),
									j,
									c.TermAs[point]("euclidean_coface(j, y)"),
									t,
									c.TermAs[Real](
										"partial_derivative(partial_derivative(f, j), j, euclidean_coface(j, y) + t • basis_vector(j))"))))
					}))
				continuousF := b.Have(
					"so f is continuous along the segment",
					"real_continuous_on(⟦&0, &1 - Σ_{i<k} y(i)⟧, "+
						"    λs:real. f(euclidean_coface(j, y) + s • basis_vector(j)))",
					By(
						slopes,
						real_derivative.DerivativeContinuousOn.At(F, slope, segment),
						real_topology.ClosedIntervalMembership))
				continuousSlope := b.Have(
					"and so is ∂_j f",
					"real_continuous_on(⟦&0, &1 - Σ_{i<k} y(i)⟧, "+
						"    λs:real. partial_derivative(f, j, euclidean_coface(j, y) + s • basis_vector(j)))",
					By(
						slopesOfSlope,
						real_derivative.DerivativeContinuousOn.At(
							slope,
							b.TermAs[Fun[Real, Real]]("λs:real. "+
								"    partial_derivative(partial_derivative(f, j), "+
								"        j, "+
								"        euclidean_coface(j, y) + s • basis_vector(j))"),
							segment),
						real_topology.ClosedIntervalMembership))
				interior := b.Have(
					"inside the segment f has derivative ∂_j f",
					Statement{
						Binders: "∀x:real.",
						Hypotheses: []string{
							"&0 < x",
							"x < &1 - Σ_{i<k} y(i)",
						},
						Conclusion: "real_derivative_at(λs:real. f(euclidean_coface(j, y) + s • basis_vector(j)), " +
							"    x, " +
							"    partial_derivative(f, j, euclidean_coface(j, y) + x • basis_vector(j)))",
					},
					Derive(func(c *Argument) {
						x := c.FixAs[Real]("x")
						within := c.Assume()
						c.Show(
							"a point inside lies on the segment",
							ByArith(within, slopes.At(x)))
					}))
				nonnegative := b.Have(
					"the segment has nonnegative length",
					"&0 ≤ &1 - Σ_{i<k} y(i)",
					ByArith(inside))
				ends := b.TermAs[Real]("f(euclidean_coface(j, y) + (&1 - Σ_{i<k} y(i)) • basis_vector(j)) - " +
					"f(euclidean_coface(j, y) + &0 • basis_vector(j))")
				fundamental := b.Have(
					"the fundamental theorem of calculus along the segment",
					"real_integral(λs:real. partial_derivative(f, j, euclidean_coface(j, y) + s • basis_vector(j)), "+
						"    &0, "+
						"    &1 - Σ_{i<k} y(i)) = "+
						"f(euclidean_coface(j, y) + (&1 - Σ_{i<k} y(i)) • basis_vector(j)) - "+
						"f(euclidean_coface(j, y) + &0 • basis_vector(j))",
					By(
						nonnegative,
						continuousSlope,
						continuousF,
						interior,
						real_integral.NewtonLeibnizContinuous.At(F, slope, zero, top),
						real_integral.HasIntegralValue.At(slope, zero, top, ends)))
				cut := b.TermAs[Fun[Real, Real]]("λt:real. " +
					"    COND(&0 ≤ t ∧ t ≤ &1 - Σ_{i<k} y(i), " +
					"        partial_derivative(f, j, euclidean_coface(j, y) + t • basis_vector(j)), " +
					"        &0)")
				cutContinuous := b.Have(
					"on the segment the integrand is ∂_j f, so it is continuous there",
					"real_continuous_on(⟦&0, &1 - Σ_{i<k} y(i)⟧, "+
						"    λt:real. "+
						"        COND(&0 ≤ t ∧ t ≤ &1 - Σ_{i<k} y(i), "+
						"            partial_derivative(f, j, euclidean_coface(j, y) + t • basis_vector(j)), "+
						"            &0))",
					By(
						continuousSlope,
						At(real_continuous.ContinuousOnCongruence, segment, slope, cut),
						real_topology.RealClosedIntervalDef))
				outside := b.Have(
					"off the segment it vanishes",
					Statement{
						Binders: "∀t:real.",
						Hypotheses: []string{
							"t ∉ ⟦&0, &1 - Σ_{i<k} y(i)⟧",
						},
						Conclusion: "COND(&0 ≤ t ∧ t ≤ &1 - Σ_{i<k} y(i), " +
							"    partial_derivative(f, j, euclidean_coface(j, y) + t • basis_vector(j)), " +
							"    &0) = " +
							"&0",
					},
					Derive(func(c *Argument) {
						c.FixAs[Real]("t")
						away := c.Assume()
						c.Show(
							"t lies off the segment",
							ByArith(away, real_topology.RealClosedIntervalDef))
					}))
				within := b.Have(
					"on the segment it is ∂_j f",
					Statement{
						Binders: "∀t:real.",
						Hypotheses: []string{
							"min(&0, &1 - Σ_{i<k} y(i)) ≤ t",
							"t ≤ max(&0, &1 - Σ_{i<k} y(i))",
						},
						Conclusion: "COND(&0 ≤ t ∧ t ≤ &1 - Σ_{i<k} y(i), " +
							"    partial_derivative(f, j, euclidean_coface(j, y) + t • basis_vector(j)), " +
							"    &0) = " +
							"partial_derivative(f, j, euclidean_coface(j, y) + t • basis_vector(j))",
					},
					ByArith(nonnegative))
				lebesgue := b.Have(
					"so its Lebesgue integral is the Riemann integral of ∂_j f over the segment",
					"lebesgue_integral(λt:real. "+
						"        COND(&0 ≤ t ∧ t ≤ &1 - Σ_{i<k} y(i), "+
						"            partial_derivative(f, j, euclidean_coface(j, y) + t • basis_vector(j)), "+
						"            &0)) = "+
						"real_integral(λs:real. partial_derivative(f, j, euclidean_coface(j, y) + s • basis_vector(j)), "+
						"    &0, "+
						"    &1 - Σ_{i<k} y(i))",
					By(
						cutContinuous,
						outside,
						within,
						nonnegative,
						lebesgue_riemann.LebesgueIntegralInterval.At(cut, zero, top),
						real_integral.IntegralCongruence.At(cut, slope, zero, top)))
				integrand := b.Have(
					"the integrand at (t, y) is ∂_j f on the segment and 0 off it",
					"(λt:real. "+
						"    COND(«cons»(t, y) ∈ «Δ»(k + 1, &1), "+
						"        partial_derivative(f, j, «put»(j, «cons»(t, y))), "+
						"        &0)) = "+
						"(λt:real. "+
						"    COND(&0 ≤ t ∧ t ≤ &1 - Σ_{i<k} y(i), "+
						"        partial_derivative(f, j, euclidean_coface(j, y) + t • basis_vector(j)), "+
						"        &0))",
					Funext(),
					Derive(func(c *Argument) {
						t := c.FixAs[Real]("t")
						c.Show(
							"(t, y) lies in the simplex exactly for t on the segment",
							By(isVec, inside, At(ConsInSimplex, k, one, y, t), moved.At(t)))
					}))
				prepended := b.Have(
					"the affine coordinates of y are 1 − Σ y followed by y",
					"simplex_affine_coordinates(k, y) = «cons»(&1 - Σ_{i<k} y(i), y)",
					By(isVec, At(euclidean_simplex.AffineCoordinatesPrepend, k, y)))
				far := b.Have(
					"the far end of the segment is the slanted face",
					"f(euclidean_coface(j, y) + (&1 - Σ_{i<k} y(i)) • basis_vector(j)) = "+
						"f(«put»(j, simplex_affine_coordinates(k, y)))",
					prepended.Rw(),
					By(moved.At(top)))
				near := b.Have(
					"the near end is the face",
					"euclidean_coface(j, y) + &0 • basis_vector(j) = euclidean_coface(j, y)",
					Funext(),
					Simp(Fwd(vec_space.VecAddDef), Fwd(vec_space.VecScalarMulDef), Fwd(vec_space.BasisVectorDef)),
					ByArith())
				b.Show(
					"the integral over the segment is f at its ends",
					integrand.Rw(),
					By(inside, lebesgue, fundamental, far, near))
			})
		a.Otherwise(
			"outside the simplex no point (t, y) lies in the simplex in ℝᵏ⁺¹",
			func(b *Argument, outside Fact) {
				vanishes := b.Have(
					"so the integrand vanishes",
					"(λt:real. "+
						"    COND(«cons»(t, y) ∈ «Δ»(k + 1, &1), "+
						"        partial_derivative(f, j, «put»(j, «cons»(t, y))), "+
						"        &0)) = "+
						"(λt:real. &0)",
					Funext(),
					Derive(func(c *Argument) {
						t := c.FixAs[Real]("t")
						c.Show(
							"(t, y) lies outside the simplex",
							By(isVec, outside, At(ConsInSimplex, k, one, y, t)))
					}))
				b.Show(
					"and so does its integral",
					vanishes.Rw(),
					ByArith(
						outside,
						lebesgue_integral.LebesgueIntegralBound.At(
							b.TermAs[Fun[Real, Real]]("λt:real. &0"), zero, zero, zero)))
			})
	})
}

// PutSum — moving the first coordinate to place p < m keeps the sum of the
// coordinates below m: by induction on p, moving it to place 0 leaves every
// coordinate as it is, and moving it one place further is exchanging places p
// and p + 1 after moving it to place p (MoveCoordinateStep), which keeps the
// sum (AdjacentSwapSum).
var PutSum = putSumThm{family.Add(registry.ProofEntry{
	Name: "PutSum",
	Key:  "prop_7762f49ef28aa856",
	Build: family.Theorem(Statement{
		Binders: "∀p m:num. ∀x:(num → real).",
		Hypotheses: []string{
			"p < m",
		},
		Conclusion: "Σ_{r<m} «put»(p, x, r) = Σ_{r<m} x(r)",
	}, func(a *Argument, p *Expr[Nat]) {
		a.Induct(p)
		a.Base(
			"moving the first coordinate to place 0 leaves every coordinate as it is",
			func(b *Argument) {
				b.FixAs[Nat]("m")
				b.FixAs[Fun[Nat, Real]]("x")
				b.Assume()
				unmoved := b.Have(
					"each coordinate is unmoved",
					"∀r:num. «put»(0, x, r) = x(r)",
					ByArith())
				b.Show(
					"so the sums agree",
					Simp(Fwd(unmoved)),
					Basic())
			})
		a.Step(
			"moving it one place further is exchanging places p and p + 1 after moving it to place p",
			func(b *Argument, ih Fact) {
				m := b.FixAs[Nat]("m")
				x := b.FixAs[Fun[Nat, Real]]("x")
				below := b.Assume()
				pair := b.Have(
					"places p and p + 1 lie below m",
					"p + 1 < m ∧ p < m",
					ByArith(below))
				b.Show(
					"the exchange keeps the sum, and so does the move to place p",
					Simp(Fwd(nat_arith.Add1), Fwd(MoveCoordinateStep)),
					By(
						pair,
						ih.At(m, x),
						At(AdjacentSwapSum, m, b.TermAs[Nat]("p"), b.TermAs[Fun[Nat, Real]]("«put»(p, x)"))))
			})
	}),
})}

// AffineCoordinatesInSimplex — the affine coordinates of a point y of the
// reduced simplex of size 1 in ℝᵏ form a point of the one in ℝᵏ⁺¹: they are
// 1 − Σ y followed by the coordinates of y
// (euclidean_simplex.AffineCoordinatesPrepend), and 1 − Σ y lies in
// [0, 1 − Σ y] (PrependInSimplex).
var AffineCoordinatesInSimplex = affineCoordinatesInSimplexThm{family.Add(registry.ProofEntry{
	Name: "AffineCoordinatesInSimplex",
	Key:  "prop_aa27332fe3243b6f",
	Build: family.Theorem(Statement{
		Binders: "∀k:num. ∀y:(num → real).",
		Hypotheses: []string{
			"y ∈ «Δ»(k, &1)",
		},
		Conclusion: "simplex_affine_coordinates(k, y) ∈ «Δ»(k + 1, &1)",
	}, func(a *Argument, k *Expr[Nat], y *Expr[Fun[Nat, Real]], inside Fact) {
		parts := a.Conjuncts(
			inside,
			"y is a k-vector",
			"its coordinates are nonnegative",
			"and sum to at most 1")
		admissible := a.Have(
			"1 − Σ y is nonnegative",
			"&0 ≤ &1 - Σ_{i<k} y(i)",
			ByArith(parts[2]))
		prepended := a.Have(
			"the affine coordinates are 1 − Σ y followed by y",
			"simplex_affine_coordinates(k, y) = «cons»(&1 - Σ_{i<k} y(i), y)",
			By(parts[0], At(euclidean_simplex.AffineCoordinatesPrepend, k, y)))
		a.Show(
			"1 − Σ y prepended to y lies in the simplex in ℝᵏ⁺¹",
			prepended.Rw(),
			ByArith(
				inside,
				admissible,
				At(PrependInSimplex, k, a.TermAs[Real]("&1"), y, a.TermAs[Real]("&1 - Σ_{i<k} y(i)"))))
	}),
})}

// SlantedFaceInvariance — moving the first affine coordinate of the slanted
// face to place j ≤ k does not change the integral over the reduced k-simplex
// of f read there, for f continuous on a set U holding the reduced
// (k + 1)-simplex. At j = 0 nothing moves. At j = p + 1, so k = l + 1, the
// moved point is the affine coordinates of y with its first coordinate y₀
// replaced by 1 − Σ y and then moved to place p (slantedFaceMove); the
// integral is invariant under that replacement (FlipInvariance) and under the
// move (PutInvariance), f read through the affine coordinates and the move
// being continuous on the simplex (slantedFaceStep).
var SlantedFaceInvariance = slantedFaceInvarianceThm{family.Add(registry.ProofEntry{
	Name: "SlantedFaceInvariance",
	Key:  "prop_9d78d20bfebea63b",
	Build: family.Sections(Statement{
		Binders: "∀k j:num. ∀U:set(num → real). ∀f:((num → real) → real).",
		Hypotheses: []string{
			"«Δ»(k + 1, &1) ⊆ U",
			"continuous_map(subtopology(euclidean_topology(k + 1), U), real_topology, f)",
			"j ≤ k",
		},
		Conclusion: "«∫Δ»(k, &1, λy:(num → real). f(«put»(j, simplex_affine_coordinates(k, y)))) = " +
			"«∫Δ»(k, &1, λy:(num → real). f(simplex_affine_coordinates(k, y)))",
	}, func(ctx *Script, headline string) *GoalStackNode {
		step := slantedFaceStep(ctx, slantedFaceMove(ctx))
		return ctx.Theorem(headline, func(
			a *Argument,
			k, j *Expr[Nat],
			U *Expr[Set[Fun[Nat, Real]]],
			f *Arrow[Fun[Nat, Real], Real],
			inU, continuity, jLe Fact,
		) {
			type point = Fun[Nat, Real]
			a.Cases(a.Term("j = 0"))
			a.When(
				"moving the first coordinate to place 0 leaves every point as it is",
				func(b *Argument, zero Fact) {
					unmoved := b.Have(
						"each point is unmoved",
						"∀x:(num → real). «put»(j, x) = x",
						Derive(func(c *Argument) {
							c.FixAs[point]("x")
							c.Show(
								"coordinatewise",
								Funext(),
								ByArith(zero))
						}))
					b.Show(
						"so the integrands agree",
						Simp(Fwd(unmoved)),
						Basic())
				})
			a.Otherwise(
				"otherwise j = p + 1 and k = l + 1 with p ≤ l, the step at l and p",
				func(b *Argument, nonzero Fact) {
					p, l, successors := b.Obtain2(
						"j and k are successors",
						"∃p l:num. j = p + 1 ∧ k = l + 1 ∧ p ≤ l",
						Witness(b.TermAs[Nat]("j - 1")),
						Witness(b.TermAs[Nat]("k - 1")),
						ByArith(nonzero, jLe))
					parts := b.Conjuncts(
						successors,
						"j is p + 1",
						"k is l + 1",
						"p ≤ l")
					n := b.TermAs[Nat]("k + 1")
					affine := b.Have(
						"the affine coordinates are continuous",
						"continuous_map(euclidean_topology(k), euclidean_topology(k + 1), simplex_affine_coordinates(k))",
						By(
							At(euclidean_simplex.AffineCoordinatesSmooth, k),
							At(
								vec_smooth.SmoothMapContinuous,
								k,
								n,
								b.TermAs[Fun[point, point]]("simplex_affine_coordinates(k)"))))
					into := b.Have(
						"and carry the simplex into U",
						"∀y:(num → real). y ∈ «Δ»(k, &1) ⇒ simplex_affine_coordinates(k, y) ∈ U",
						Derive(func(c *Argument) {
							y := c.FixAs[point]("y")
							inside := c.Assume()
							c.Show(
								"they lie in the simplex in ℝᵏ⁺¹",
								BySets(inside, inU, At(AffineCoordinatesInSimplex, k, y)))
						}))
					readThrough := b.Have(
						"so f read through them is continuous on the simplex",
						"continuous_map(subtopology(euclidean_topology(k), «Δ»(k, &1)), "+
							"    real_topology, "+
							"    λy:(num → real). f(simplex_affine_coordinates(k, y)))",
						By(
							into,
							affine,
							continuity,
							At(
								euclidean_topology.ContinuousThroughMap,
								k,
								n,
								b.TermAs[Set[point]]("«Δ»(k, &1)"),
								U,
								b.TermAs[Fun[point, point]]("simplex_affine_coordinates(k)"),
								f)))
					atL := b.Simplified(readThrough, Fwd(parts[1]))
					b.Show(
						"read at j = p + 1 and k = l + 1",
						parts[0].Rw(),
						parts[1].Rw(),
						By(parts[2], atL, At(step, l, p, f)))
				})
		})
	}),
})}

// slantedFaceMove — for p ≤ l, the affine coordinates of y ∈ ℝˡ⁺¹ with their
// first coordinate moved to place p + 1 are the affine coordinates of y with
// y₀ replaced by 1 − Σ y and then moved to place p. Both points read y₀ first:
// the replaced point's coordinates sum to 1 − y₀, and moving its first one
// keeps that sum (PutSum). Past place 0, the two read the same coordinate of
// y, or 1 − Σ y at place p + 1.
func slantedFaceMove(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀l p:num. ∀y:(num → real).",
		Hypotheses: []string{
			"p ≤ l",
		},
		Conclusion: "«put»(p + 1, simplex_affine_coordinates(l + 1, y)) = " +
			"simplex_affine_coordinates(l + 1, «put»(p, «flip»(l + 1, &1, y)))",
	}, func(a *Argument, l, p *Expr[Nat], y *Expr[Fun[Nat, Real]], pLe Fact) {
		flipped := a.Have(
			"the coordinates of y with y₀ replaced by 1 − Σ y sum to 1 − y₀",
			"Σ_{i<l + 1} «flip»(l + 1, &1, y, i) = &1 - y(0)",
			Derive(func(b *Argument) {
				shifted := b.Have(
					"past the first they are those of y",
					"∀i:num. «flip»(l + 1, &1, y, i + 1) = y(i + 1)",
					ByArith())
				b.Show(
					"peel the first coordinate off both sums",
					Simp(Fwd(real_sum.SumBelowPeelFirst), Fwd(shifted)),
					ByArith())
			}))
		moved := a.Have(
			"and so do they with the first moved to place p",
			"Σ_{i<l + 1} «put»(p, «flip»(l + 1, &1, y), i) = &1 - y(0)",
			ByArith(
				pLe,
				flipped,
				At(PutSum, p, a.TermAs[Nat]("l + 1"), a.TermAs[Fun[Nat, Real]]("«flip»(l + 1, &1, y)"))))
		a.Show(
			"coordinatewise, by cases on the place",
			Funext(),
			Derive(func(b *Argument) {
				b.FixAs[Nat]("r")
				b.Do(Simp(Fwd(euclidean_simplex.AffineCoordinatesDef)), moved.Rw())
				b.Cases(b.Term("r = 0"))
				b.When(
					"at place 0 both read y₀",
					func(c *Argument, first Fact) {
						c.Show(
							"1 − (1 − y₀) is y₀",
							ByArith(pLe, first))
					})
				b.Otherwise(
					"past place 0",
					func(c *Argument, later Fact) {
						back := c.Have(
							"r − 1 + 1 is r",
							"r - 1 + 1 = r",
							ByArith(later))
						c.Do(Simp(Fwd(back), Fwd(nat_monus.AddSubCancel)))
						c.Cases(c.Term("r < p + 1"))
						c.When(
							"below place p + 1 both read y_r",
							func(d *Argument, below Fact) {
								d.Show(
									"the coordinate of y at r",
									ByArith(later, below, pLe))
							})
						c.Otherwise(
							"from place p + 1 on",
							func(d *Argument, notBelow Fact) {
								d.Cases(d.Term("r = p + 1"))
								d.When(
									"at place p + 1 both read 1 − Σ y",
									func(e *Argument, at Fact) {
										e.Show(
											"the first affine coordinate of y",
											ByArith(notBelow, later, pLe, at))
									})
								d.Otherwise(
									"past place p + 1 both read y_{r−1}, or 0 past place l + 1",
									func(e *Argument, past Fact) {
										e.Show(
											"the coordinate of y at r − 1",
											ByArith(notBelow, later, past, pLe))
									})
							})
					})
			}))
	})
}

// slantedFaceStep — for p ≤ l and f read through the affine coordinates G
// continuous on the reduced (l + 1)-simplex, moving the first affine
// coordinate to place p + 1 does not change the integral of f there: the
// moved point is G at y with y₀ replaced by 1 − Σ y and then moved to place p
// (slantedFaceMove), the replacement keeps the integral of G after the move
// (FlipInvariance), and the move keeps the integral of G (PutInvariance),
// both functions being bounded and uniformly continuous on the simplex
// (SimplexContinuousUniform).
func slantedFaceStep(ctx *Script, move *GoalStackNode) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀l p:num. ∀f:((num → real) → real).",
		Hypotheses: []string{
			"p ≤ l",
			"continuous_map(subtopology(euclidean_topology(l + 1), «Δ»(l + 1, &1)), " +
				"    real_topology, " +
				"    λy:(num → real). f(simplex_affine_coordinates(l + 1, y)))",
		},
		Conclusion: "«∫Δ»(l + 1, " +
			"    &1, " +
			"    λy:(num → real). f(«put»(p + 1, simplex_affine_coordinates(l + 1, y)))) = " +
			"«∫Δ»(l + 1, &1, λy:(num → real). f(simplex_affine_coordinates(l + 1, y)))",
	}, func(a *Argument, l, p *Expr[Nat], f *Arrow[Fun[Nat, Real], Real], pLe, continuity Fact) {
		type point = Fun[Nat, Real]
		n := a.TermAs[Nat]("l + 1")
		one := a.TermAs[Real]("&1")
		simplex := a.TermAs[Set[point]]("«Δ»(l + 1, &1)")
		G := a.TermAs[Fun[point, Real]]("λy:(num → real). f(simplex_affine_coordinates(l + 1, y))")
		H := a.TermAs[Fun[point, Real]](
			"λz:(num → real). f(simplex_affine_coordinates(l + 1, «put»(p, z)))")
		below := a.Have(
			"place p lies below l + 1",
			"p < l + 1",
			ByArith(pLe))
		stays := a.Have(
			"moving the first coordinate to place p keeps the simplex",
			"∀x:(num → real). x ∈ «Δ»(l + 1, &1) ⇒ «put»(p, x) ∈ «Δ»(l + 1, &1)",
			By(below, At(PutInSimplex, p, n, one)))
		moved := a.Have(
			"so G after the move is continuous on the simplex",
			"continuous_map(subtopology(euclidean_topology(l + 1), «Δ»(l + 1, &1)), "+
				"    real_topology, "+
				"    λz:(num → real). f(simplex_affine_coordinates(l + 1, «put»(p, z))))",
			By(
				stays,
				below,
				continuity,
				At(MoveCoordinateContinuous, n, p),
				At(
					euclidean_topology.ContinuousThroughMap,
					n,
					n,
					simplex,
					simplex,
					a.TermAs[Fun[point, point]]("«put»(p)"),
					G)))
		tameG := a.Conjuncts(
			GroupPremises(continuity, At(SimplexContinuousUniform, n, one, G)),
			"G is bounded on the simplex",
			"and uniformly continuous there")
		tameH := a.Conjuncts(
			GroupPremises(moved, At(SimplexContinuousUniform, n, one, H)),
			"G after the move is bounded on the simplex",
			"and uniformly continuous there")
		flipped := a.Have(
			"the moved point, read through y₀ replaced by 1 − Σ y",
			"∀y:(num → real). "+
				"    «put»(p + 1, simplex_affine_coordinates(l + 1, y)) = "+
				"    simplex_affine_coordinates(l + 1, «put»(p, «flip»(l + 1, &1, y)))",
			By(pLe, At(move, l, p)))
		a.Show(
			"replace y₀ by 1 − Σ y, then move the first coordinate back",
			CalcEq(
				Leg(
					a.TermAs[Real]("«∫Δ»(l + 1, "+
						"    &1, "+
						"    λy:(num → real). f(simplex_affine_coordinates(l + 1, «put»(p, «flip»(l + 1, &1, y)))))"),
					"the moved point read through the replacement",
					Simp(Fwd(flipped)),
					Basic()),
				Leg(
					a.TermAs[Real](
						"«∫Δ»(l + 1, &1, λz:(num → real). f(simplex_affine_coordinates(l + 1, «put»(p, z))))"),
					"the replacement keeps the integral",
					By(tameH[0], tameH[1], At(FlipInvariance, l, one, H))),
				FinalLeg(
					"and so does the move",
					By(below, tameG[0], tameG[1], At(PutInvariance, p, n, one, G)))))
	})
}

// SimplexDivergence — the integral of ∂_j f over the standard (k + 1)-simplex,
// read through its affine coordinates, is f at the slanted face minus f at the
// face x_j = 0, both read through the standard k-simplex, for f smooth on a set
// U holding the simplex and j ≤ k. Read through the reduced simplex
// (euclidean_simplex.SimplexReading), moving the first coordinate to place j
// leaves the integral of ∂_j f unchanged (PutInvariance), the moved integral is
// f at the moved slanted face minus f at the face (CoordinateDivergence), and
// moving the slanted face back leaves its integral unchanged
// (SlantedFaceInvariance).
var SimplexDivergence = simplexDivergenceThm{family.Add(registry.ProofEntry{
	Name: "SimplexDivergence",
	Key:  "prop_d2ccdbd6a45f7f9",
	Build: family.Theorem(Statement{
		Binders: "∀k j:num. ∀U:set(num → real). ∀f:((num → real) → real).",
		Hypotheses: []string{
			"∀x:(num → real). " +
				"    vec⟨k + 1⟩(x) ∧ simplex_affine_coordinates(k + 1, x) ∈ euclidean_simplex(k + 1) ⇒ x ∈ U",
			"vec_smooth_on⟨k + 1⟩(U, f)",
			"j ≤ k",
		},
		Conclusion: "vec_integral⟨k + 1⟩(λx:(num → real). " +
			"        COND(vec⟨k + 1⟩(x) ∧ simplex_affine_coordinates(k + 1, x) ∈ euclidean_simplex(k + 1), " +
			"            partial_derivative(f, j, x), " +
			"            &0)) = " +
			"vec_integral⟨k⟩(λy:(num → real). " +
			"        COND(vec⟨k⟩(y) ∧ simplex_affine_coordinates(k, y) ∈ euclidean_simplex(k), " +
			"            f(simplex_affine_coordinates(k, y)), " +
			"            &0)) - " +
			"vec_integral⟨k⟩(λy:(num → real). " +
			"        COND(vec⟨k⟩(y) ∧ simplex_affine_coordinates(k, y) ∈ euclidean_simplex(k), " +
			"            f(euclidean_coface(j, y)), " +
			"            &0))",
	}, func(
		a *Argument,
		k, j *Expr[Nat],
		U *Expr[Set[Fun[Nat, Real]]],
		f *Arrow[Fun[Nat, Real], Real],
		covers, smooth, jLe Fact,
	) {
		type point = Fun[Nat, Real]
		n := a.TermAs[Nat]("k + 1")
		one := a.TermAs[Real]("&1")
		simplex := a.TermAs[Set[point]]("«Δ»(k + 1, &1)")
		derivative := a.TermAs[Fun[point, Real]]("partial_derivative(f, j)")
		inU := a.Have(
			"U holds the reduced simplex of size 1 in ℝᵏ⁺¹",
			"«Δ»(k + 1, &1) ⊆ U",
			BySets(covers, euclidean_simplex.SimplexReading))
		below := a.Have(
			"place j lies below k + 1",
			"j < k + 1",
			ByArith(jLe))
		onU := a.Have(
			"∂_j f is smooth, so continuous, on U",
			"continuous_map(subtopology(euclidean_topology(k + 1), U), "+
				"    real_topology, "+
				"    partial_derivative(f, j))",
			By(
				smooth,
				below,
				vec_smooth.SmoothPartial.At(n, U, f, j),
				vec_smooth.SmoothOnContinuous.At(n, U, derivative)))
		meet := a.Have(
			"the simplex is its meet with U",
			"U ∩ «Δ»(k + 1, &1) = «Δ»(k + 1, &1)",
			BySets(inU))
		onSimplex := a.Have(
			"so ∂_j f is continuous on the simplex",
			"continuous_map(subtopology(euclidean_topology(k + 1), «Δ»(k + 1, &1)), "+
				"    real_topology, "+
				"    partial_derivative(f, j))",
			By(
				meet,
				continuous.FromSubtopology.Read(onU).At(simplex),
				topological_space.SubtopologySubtopology.At(
					a.TermAs[Set[Set[point]]]("euclidean_topology(k + 1)"), U, simplex)))
		tame := a.Conjuncts(
			GroupPremises(onSimplex, At(SimplexContinuousUniform, n, one, derivative)),
			"∂_j f is bounded on the simplex",
			"and uniformly continuous there")
		moved := a.Have(
			"moving the first coordinate to place j leaves the integral of ∂_j f unchanged",
			"«∫Δ»(k + 1, &1, λx:(num → real). partial_derivative(f, j, «put»(j, x))) = "+
				"«∫Δ»(k + 1, &1, partial_derivative(f, j))",
			By(below, tame[0], tame[1], At(PutInvariance, j, n, one, derivative)))
		divergence := a.Have(
			"the moved integral is f at the moved slanted face minus f at the face x_j = 0",
			"«∫Δ»(k + 1, &1, λx:(num → real). partial_derivative(f, j, «put»(j, x))) = "+
				"«∫Δ»(k, &1, λy:(num → real). f(«put»(j, simplex_affine_coordinates(k, y)))) - "+
				"«∫Δ»(k, &1, λy:(num → real). f(euclidean_coface(j, y)))",
			By(inU, smooth, jLe, At(CoordinateDivergence, k, j, U, f)))
		slanted := a.Have(
			"moving the slanted face back leaves its integral unchanged",
			"«∫Δ»(k, &1, λy:(num → real). f(«put»(j, simplex_affine_coordinates(k, y)))) = "+
				"«∫Δ»(k, &1, λy:(num → real). f(simplex_affine_coordinates(k, y)))",
			By(
				inU,
				jLe,
				smooth,
				vec_smooth.SmoothOnContinuous.At(n, U, f),
				At(SlantedFaceInvariance, k, j, U, f)))
		a.Show(
			"read through the reduced simplex, the three equations combine",
			Simp(Rev(euclidean_simplex.SimplexReading)),
			ByArith(moved, divergence, slanted))
	}),
})}
