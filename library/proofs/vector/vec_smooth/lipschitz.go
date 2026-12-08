// lipschitz.go — a uniform bound on the Jacobian over a compact
// subset and its application to the local Lipschitz estimate.

package vec_smooth

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/real/real_order_ring"
	"github.com/euc-ai/xugo/library/proofs/real/real_ring"
	"github.com/euc-ai/xugo/library/proofs/real/real_sup_inf"
	"github.com/euc-ai/xugo/library/proofs/real/real_topology"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/proofs/sets/set_product"
	"github.com/euc-ai/xugo/library/proofs/topology/compact"
	"github.com/euc-ai/xugo/library/proofs/topology/complete_metric"
	"github.com/euc-ai/xugo/library/proofs/topology/continuous"
	"github.com/euc-ai/xugo/library/proofs/topology/metric_space"
	"github.com/euc-ai/xugo/library/proofs/topology/product_topology"
	"github.com/euc-ai/xugo/library/proofs/topology/topological_space"
	"github.com/euc-ai/xugo/library/proofs/vector/euclidean"
	"github.com/euc-ai/xugo/library/proofs/vector/euclidean_topology"
	"github.com/euc-ai/xugo/library/proofs/vector/matrix_norm"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_derivative"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_space"
	"github.com/euc-ai/xugo/library/registry"
)

// CompactJacobianBound — on a compact subset of a set where a map is of
// class C¹, its Jacobian is uniformly bounded in operator norm. The
// Jacobian acts continuously on the compact set times the closed unit
// ball, so the norms of its values there are bounded. The same bound
// holds for the supremum over the unit ball at each point.
var CompactJacobianBound = compactJacobianBoundThm{family.Add(registry.ProofEntry{
	Name: "CompactJacobianBound",
	Key:  "prop_f557e95f8614aa19",
	Build: family.Theorem(Statement{
		Binders: "∀n m:num. ∀U K:set(num → real). ∀f:((num → real) → num → real).",
		Hypotheses: []string{
			"K ⊆ U",
			"compact_in(euclidean_topology(n), K)",
			"vec_continuously_differentiable_map_on⟨n, m⟩(U, 1, f)",
		},
		Conclusion: "∃B:real. ∀y:(num → real). " +
			"    y ∈ K ⇒ vec_op_norm⟨n, m⟩(matrix_act⟨n⟩(vec_jacobian_matrix⟨n, m⟩(f, y))) ≤ B",
		Abbrev: Abbrev{
			{Name: "partialEntry", Text: "partial_derivative(λw:(num → real). f(w, i), j)"},
			{Name: "Ktop", Text: "subtopology(euclidean_topology(n), K)"},
		},
	}, func(
		a *Argument,
		n, m *Expr[Nat],
		U, K *Expr[Set[Fun[Nat, Real]]],
		f *VecFun[Real, DimN, DimM],
		contained, compactK, classOne Fact,
	) {
		type point = Fun[Nat, Real]
		type pointPair = Prod[point, point]
		T := a.TermAs[Set[Set[point]]]("euclidean_topology(n)")
		Ktop := a.TermAs[Set[Set[point]]]("«Ktop»")
		Ball := a.TermAs[Set[point]]("euclidean_ball(n)")
		G, jacobian := a.LetAs[Fun3[point, Nat, Nat, Real]](
			"G", "λy:(num → real). vec_jacobian_matrix⟨n, m⟩(f, y)")
		entries := a.Have(
			"each Jacobian entry in the m by n block is continuous on K",
			"∀i j:num. i < m ∧ j < n ⇒ continuous_map(«Ktop», real_topology, λy:(num → real). G(y, i, j))",
			Derive(func(b *Argument) {
				b.FixAs[Nat]("i")
				j := b.FixAs[Nat]("j")
				indices := b.Assume()
				entry := b.TermAs[Fun[point, Real]]("«partialEntry»")
				line := b.TermAs[Set[Set[Real]]]("real_topology")
				coordinate := b.TermAs[Fun[point, Real]]("λy:(num → real). f(y, i)")
				coordinateClass := b.Have(
					"coordinate i is of class C¹",
					"vec_continuously_differentiable_on⟨n⟩(U, suc(0), λy:(num → real). f(y, i))",
					By(
						classOne,
						indices,
						At(ContinuouslyDifferentiableMapOnDef, n, m, U, b.TermAs[Nat]("1"), f),
						nat_arith.OneIsSucZero))
				partialClass := b.Have(
					"its jth partial derivative is of class C⁰",
					"vec_continuously_differentiable_on⟨n⟩(U, 0, «partialEntry»)",
					By(
						coordinateClass,
						indices,
						At(ContinuouslyDifferentiablePartial, n, U, b.TermAs[Nat]("0"), coordinate, j)))
				ambient := b.Have(
					"the partial derivative is continuous at every point of U",
					Statement{
						Binders:    "∀y:(num → real).",
						Hypotheses: []string{"y ∈ U"},
						Conclusion: "continuous_map_at(euclidean_topology(n), real_topology, «partialEntry», y)",
					},
					By(partialClass, ContinuouslyDifferentiableOnDef))
				entryEq := b.Have(
					"the Jacobian entry is that partial derivative",
					"(λy:(num → real). G(y, i, j)) = «partialEntry»",
					jacobian.Rw(),
					Simp(Fwd(JacobianMatrixDef)),
					Funext(),
					StripQuant(),
					Refl())
				onK := b.Have(
					"the partial derivative is continuous at every point of the subspace K",
					"∀y:(num → real). y ∈ ⋃«Ktop» ⇒ continuous_map_at(«Ktop», real_topology, «partialEntry», y)",
					Derive(func(c *Argument) {
						y := c.FixAs[point]("y")
						pointK := c.Assume()
						inK := c.Have(
							"each point of the subspace belongs to K",
							"y ∈ K",
							BySets(pointK, topological_space.SubtopologySpace.At(T, K)))
						atY := c.Have(
							"the point lies in U, where the partial derivative is continuous",
							"continuous_map_at(euclidean_topology(n), real_topology, «partialEntry», y)",
							By(inK, contained, ambient.At(y), set_basic.SubsetDef))
						c.Show(
							"continuity at y in ℝⁿ passes to the subspace K",
							By(inK, atY, continuous.FromSubtopologyAt.At(T, line, entry, K, y)))
					}))
				subspace := b.Have(
					"K has its subspace topology",
					"is_topology(«Ktop»)",
					By(euclidean_topology.EuclideanTopology.At(n), topological_space.SubtopologyTopology))
				b.Show(
					"so the Jacobian entry is continuous on K",
					entryEq.Rw(),
					By(subspace, onK, continuous.ContinuousIffAt.At(Ktop, line, entry)))
			}))
		_, product := a.LetAs[Set[Set[pointPair]]]("P", "product_topology(«Ktop», euclidean_topology(n))")
		C, cylinder := a.LetAs[Set[pointPair]]("C", "set_cross(K, euclidean_ball(n))")
		_, action := a.LetAs[Fun[pointPair, point]](
			"F", "λp:prod(num → real, num → real). matrix_act⟨n⟩(G(fst(p)), snd(p))")
		q, length := a.LetAs[Fun[pointPair, Real]]("q", "λp:prod(num → real, num → real). ‖F(p)‖_m")
		topology := a.Have(
			"the Euclidean open sets form a topology",
			"is_topology(euclidean_topology(n))",
			By(euclidean_topology.EuclideanTopology))
		actionContinuous := a.Have(
			"the Jacobian, an m × n matrix whose entries are continuous "+
				"on K, acts continuously on K times Euclidean space",
			"continuous_map(P, euclidean_topology(m), F)",
			By(
				product,
				action,
				jacobian,
				JacobianIsMatrix,
				entries,
				topology,
				matrix_norm.MatrixActContinuous.At(T, K, n, m, G)))
		cylinderCompact := a.Have(
			"K times the closed unit ball is compact",
			"compact_in(P, C)",
			By(
				Normalized,
				product,
				cylinder,
				compactK,
				topology,
				product_topology.CompactProduct.At(Ktop, T, K, Ball),
				compact.CompactInOwnSubtopology.At(T, K),
				euclidean_topology.BallCompact.At(n),
				topological_space.SubtopologyTopology))
		normContinuous := a.Have(
			"the norm of the Jacobian action is continuous",
			"continuous_map(P, real_topology, q)",
			By(
				length,
				At(
					continuous.Compose.Read(actionContinuous),
					a.TermAs[Set[Set[Real]]]("real_topology"),
					a.TermAs[Fun[point, Real]]("λu:(num → real). ‖u‖_m")),
				euclidean_topology.NormContinuous.At(m),
				functions.ComposeApply))
		valuesCompact := a.Have(
			"the norms of the action on that product form a compact set of reals",
			"compact_in(real_topology, image(q, C))",
			By(cylinderCompact, At(continuous.ImageCompact.Read(normContinuous), C)))
		B, bound := a.ObtainAs[Real](
			"those real values have a common bound",
			"∃B:real. ∀w:real. w ∈ image(q, C) ⇒ |w| ≤ B",
			By(valuesCompact, real_topology.CompactBounded.At(a.TermAs[Set[Real]]("image(q, C)"))),
			Named("B"))
		a.Take(B)
		y := a.FixAs[point]("y")
		inK := a.Assume()
		A, normValues := a.LetAs[Set[Real]](
			"A", "{‖matrix_act⟨n⟩(G(y), u)‖_m | u:num → real | vec⟨n⟩(u) ∧ ‖u‖_n ≤ &1}")
		origin := a.Have(
			"the closed unit ball contains the origin",
			"vec⟨n⟩(vec_zero) ∧ ‖vec_zero‖_n ≤ &1",
			ByArith(vec_space.VecZero.At(a.TermAs[Real]("&0"), n), euclidean.NormVecZero.At(n)))
		originValue := a.Have(
			"the norm of the action at zero is one of the values",
			"‖matrix_act⟨n⟩(G(y), vec_zero)‖_m ∈ A",
			BySets(normValues, origin))
		nonempty := a.Have(
			"the set of values is nonempty",
			"A ≠ ∅",
			By(originValue, set_basic.NotInEmpty))
		upper := a.Have(
			"at this point each unit-ball value is within the common bound",
			"∀w:real. w ∈ A ⇒ w ≤ B",
			Derive(func(b *Argument) {
				w := b.FixAs[Real]("w")
				value := b.Assume()
				u, represented := b.ObtainAs[point](
					"the value comes from some vector u in the closed unit ball",
					"∃u:(num → real). vec⟨n⟩(u) ∧ ‖u‖_n ≤ &1 ∧ w = ‖matrix_act⟨n⟩(G(y), u)‖_m",
					BySets(normValues, value),
					Named("u"))
				pair := b.TermAs[pointPair]("(y, u)")
				inCylinder := b.Have(
					"the corresponding pair belongs to the compact product",
					"(y, u) ∈ C",
					BySets(
						cylinder,
						represented,
						inK,
						set_product.InCross.At(K, Ball, y, u),
						euclidean_topology.EuclideanBallDef.At(n)))
				pairValue := b.Have(
					"the norm of the action on the pair is the given value",
					"q((y, u)) = w",
					length.Rw(),
					action.Rw(),
					Simp(Fwd(pairs.Fst), Fwd(pairs.Snd)),
					By(represented))
				inImage := b.Have(
					"its value lies in the compact image",
					"q((y, u)) ∈ image(q, C)",
					By(inCylinder, set_image.FunInImage.At(q, C, pair)))
				absolute := b.Have(
					"the common bound controls the absolute value",
					"|w| ≤ B",
					By(Normalized, inImage, pairValue, bound.At(w)))
				b.Show(
					"hence the value is at most B",
					ByArith(absolute))
			}))
		a.Show(
			"the same bound controls the supremum, the Jacobian operator norm",
			Simp(Fwd(euclidean.VecOpNormDef)),
			By(nonempty, upper, normValues, real_sup_inf.SupLessEqBound.At(A, B)))
	}),
})}

// ContinuouslyDifferentiableLocallyLipschitz — a C¹ map is Lipschitz on
// a sufficiently small open neighborhood of each point of its open domain.
// Bound the Jacobian on a closed ball inside the domain and apply the
// mean value inequality to segments in the corresponding open ball.
var ContinuouslyDifferentiableLocallyLipschitz = continuouslyDifferentiableLocallyLipschitzThm{family.Add(registry.ProofEntry{
	Name: "ContinuouslyDifferentiableLocallyLipschitz",
	Key:  "prop_6121a177aef693f",
	Build: family.Theorem(Statement{
		Binders: "∀n m:num. ∀U:set(num → real). ∀f:((num → real) → (num → real)). ∀x:(num → real).",
		Hypotheses: []string{
			"U ∈ euclidean_topology(n)",
			"∀y:(num → real). y ∈ U ⇒ vec⟨m⟩(f(y))",
			"vec_continuously_differentiable_map_on⟨n, m⟩(U, 1, f)",
			"x ∈ U",
		},
		Conclusion: "∃V:set(num → real). " +
			"    V ∈ euclidean_topology(n) ∧ " +
			"    x ∈ V ∧ " +
			"    V ⊆ U ∧ " +
			"    lipschitz_map(V, vec_dist⟨n⟩, {y:num → real | vec⟨m⟩(y)}, vec_dist⟨m⟩, f)",
	}, func(
		a *Argument,
		n, m *Expr[Nat],
		U *Expr[Set[Fun[Nat, Real]]],
		f *VecFun[Real, DimN, DimM],
		x *Vec[Real, DimN],
		openU, mapsInto, classOne, inU Fact,
	) {
		type point = Fun[Nat, Real]
		_, ball := a.ObtainAs[Real](
			"the open domain contains a ball about x",
			"∃r:real. &0 < r ∧ ∀y:(num → real). vec⟨n⟩(y) ∧ dist⟨n⟩(x, y) < r ⇒ y ∈ U",
			By(openU, inU, euclidean_topology.OpenIff.At(n, U)),
			Named("r"))
		radius := a.Conjuncts(
			ball,
			"r is positive",
			"the ball lies in U")
		centre := a.Have(
			"x belongs to the Euclidean carrier",
			"vec⟨n⟩(x)",
			BySets(openU, inU, euclidean_topology.OpenSubsetSpace.At(n, U)))
		ρ, halfRadius := a.LetAs[Real]("ρ", "r / &2")
		innerRadius := a.Have(
			"the half-radius is positive and smaller than r",
			"&0 < ρ ∧ ρ < r",
			ByArith(halfRadius, radius[0]))
		K, closedBall := a.LetAs[Set[point]]("K", "{y:num → real | vec⟨n⟩(y) ∧ dist⟨n⟩(x, y) ≤ ρ}")
		V, openBall := a.LetAs[Set[point]]("V", "{y:num → real | vec⟨n⟩(y) ∧ dist⟨n⟩(x, y) < ρ}")
		insideClosed := a.Have(
			"the open ball lies in its closed ball",
			"V ⊆ K",
			BySets(closedBall, openBall, real_order_ring.LessEqOfLessThan))
		insideDomain := a.Have(
			"the closed ball lies inside the original ball and hence in U",
			"K ⊆ U",
			Simp(Fwd(set_basic.SubsetDef)),
			Derive(func(b *Argument) {
				y := b.FixAs[point]("y")
				inK := b.Assume()
				near := b.Have(
					"the point is an n-vector within the closed radius",
					"vec⟨n⟩(y) ∧ dist⟨n⟩(x, y) ≤ ρ",
					BySets(closedBall, inK))
				b.Show(
					"so it lies in the original ball",
					ByArith(near, innerRadius, radius[1].At(y)))
			}))
		asMetricBall := a.Have(
			"K is the closed ball in the Euclidean metric",
			"K = closed_ball({u:num → real | vec⟨n⟩(u)}, vec_dist⟨n⟩, x, ρ)",
			BySets(closedBall, metric_space.ClosedBallDef))
		closed := a.Have(
			"the ball K is closed",
			"closed_in(euclidean_topology(n), K)",
			Derive(func(b *Argument) {
				metric := b.Have(
					"Euclidean distance is a metric on the n-vectors",
					"metric_space({u:num → real | vec⟨n⟩(u)}, vec_dist⟨n⟩)",
					By(euclidean.EuclideanMetric))
				centreMember := b.Have(
					"the centre is in the carrier",
					"x ∈ {u:num → real | vec⟨n⟩(u)}",
					BySets(centre))
				b.Show(
					"the metric closed ball is Euclidean closed",
					By(
						asMetricBall,
						centreMember,
						At(metric_space.ClosedBallClosed.Read(metric), x, ρ),
						euclidean_topology.EuclideanTopologyDef.At(n)))
			}))
		bounded := a.Have(
			"K is contained within ‖x‖ plus ρ of the origin",
			"∀y:(num → real). y ∈ K ⇒ ‖y‖_n ≤ ‖x‖_n + ρ",
			Derive(func(b *Argument) {
				y := b.VecFixAs[Real, DimN]("y")
				inK := b.Assume()
				near := b.Have(
					"the distance to the centre is at most ρ",
					"dist⟨n⟩(x, y) ≤ ρ",
					BySets(closedBall, inK))
				b.Show(
					"apply the triangle inequality through the centre",
					ByArith(near, euclidean.NormLeAddDist.At(x, y)))
			}))
		compact := a.Have(
			"the closed and bounded ball is compact",
			"compact_in(euclidean_topology(n), K)",
			By(closed, bounded, euclidean_topology.HeineBorel.At(n, K, a.TermAs[Real]("‖x‖_n + ρ"))))
		B, bound := a.ObtainAs[Real](
			"the Jacobian's operator norm has a common bound on K",
			"∃B:real. ∀y:(num → real). "+
				"    y ∈ K ⇒ vec_op_norm⟨n, m⟩(matrix_act⟨n⟩(vec_jacobian_matrix⟨n, m⟩(f, y))) ≤ B",
			By(insideDomain, compact, classOne, At(CompactJacobianBound, n, m, U, K, f)),
			Named("B"))
		centreInBall := a.Have(
			"the centre belongs to V since the radius is positive",
			"x ∈ V",
			BySets(centre, openBall, innerRadius, At(euclidean.DistEqZero, n, x, x)))
		a.Take(V)
		a.Show(
			"V is an open neighborhood in U on which B is a Lipschitz constant",
			SplitConj(
				Case(
					"the open ball contains x and is contained in U",
					By(
						openBall,
						centre,
						centreInBall,
						insideClosed,
						insideDomain,
						At(euclidean_topology.BallOpen, n, x, ρ),
						set_basic.SubsetDef)),
				Case(
					"f is Lipschitz on the open ball",
					Simp(Fwd(complete_metric.LipschitzMap)),
					SplitConj(
						Case(
							"values on V belong to the target carrier",
							BySets(insideClosed, insideDomain, mapsInto)),
						Case(
							"the Jacobian bound controls the distance between values",
							Derive(func(b *Argument) {
								b.Take(B)
								x1 := b.VecFixAs[Real, DimN]("x₁")
								y1 := b.VecFixAs[Real, DimN]("y₁")
								endpoints := b.Assume()
								inBall := b.Have(
									"membership in V expressed by the norm of the offset",
									"∀z:(num → real). z ∈ V ⇔ vec⟨n⟩(z) ∧ ‖z - x‖_n < ρ",
									BySets(openBall, euclidean.DistSym, euclidean.VecDistDef))
								along := b.Have(
									"every point of the segment has a derivative of operator norm at most B",
									Statement{
										Binders:    "∀t:real.",
										Hypotheses: []string{"&0 ≤ t", "t ≤ &1"},
										Conclusion: "∃L:((num → real) → num → real). " +
											"    vec_derivative_at⟨n, m⟩(f, «segment»(y₁, x₁, t), L) ∧ vec_op_norm⟨n, m⟩(L) ≤ B",
									},
									Derive(func(c *Argument) {
										t := c.FixAs[Real]("t")
										weights := c.Assume()
										z, segmentPoint := c.LetAs[point]("z", "«segment»(y₁, x₁, t)")
										vector := c.Have(
											"the segment lies in the Euclidean carrier",
											"vec⟨n⟩(z)",
											By(
												Normalized,
												segmentPoint,
												endpoints,
												inBall.At(x1),
												inBall.At(y1),
												At(vec_space.VecSub.Read(real_ring.CommRing), n, x1, y1),
												At(vec_space.VecSmul.Read(real_ring.CommRing), n, t, c.TermAs[point]("x₁ - y₁")),
												At(vec_space.VecAdd.Read(real_ring.CommRing), n, y1, c.TermAs[point]("t • (x₁ - y₁)"))))
										inV := c.Have(
											"the segment stays in the open ball by convexity",
											"z ∈ V",
											By(
												Normalized,
												segmentPoint,
												endpoints,
												inBall.At(x1),
												inBall.At(y1),
												inBall.At(z),
												weights,
												vector,
												At(euclidean.SegmentInBall, n, x, y1, x1, ρ, t)))
										inK := c.Have(
											"thus the segment stays in K",
											"z ∈ K",
											BySets(inV, insideClosed))
										inU := c.Have(
											"and lies in U",
											"z ∈ U",
											BySets(inK, insideDomain))
										c.Take(c.VecFunAs[Real, DimN, DimM]("matrix_act⟨n⟩(vec_jacobian_matrix⟨n, m⟩(f, z))"))
										c.Show(
											"the Jacobian acts as the derivative there, with operator norm at most B",
											By(inU, inK, openU, classOne, bound.At(z), At(JacobianDerivative, n, m, U, f, z)))
									}))
								b.Show(
									"the mean value inequality gives the Lipschitz estimate",
									Simp(Fwd(euclidean.VecDistDef)),
									By(
										endpoints,
										inBall.At(x1),
										inBall.At(y1),
										along,
										At(vec_derivative.MeanValueInequality, n, m, f, y1, x1, B)))
							}))))))
	}),
})}
