package vec_critical_point

import (
	. "github.com/euc-ai/xugo/library/authoring"

	"github.com/euc-ai/xugo/library/proofs/real/real_field"
	"github.com/euc-ai/xugo/library/proofs/real/real_ring"
	"github.com/euc-ai/xugo/library/proofs/real/real_topology"

	"github.com/euc-ai/xugo/library/proofs/sets/set_order"

	"github.com/euc-ai/xugo/library/proofs/topology/continuous"
	"github.com/euc-ai/xugo/library/proofs/topology/topological_space"
	"github.com/euc-ai/xugo/library/proofs/vector/determinant"
	"github.com/euc-ai/xugo/library/proofs/vector/euclidean"
	"github.com/euc-ai/xugo/library/proofs/vector/euclidean_topology"
	"github.com/euc-ai/xugo/library/proofs/vector/matrix"

	"github.com/euc-ai/xugo/library/proofs/vector/vec_smooth"
	"github.com/euc-ai/xugo/library/registry"
	"github.com/euc-ai/xugo/prover/proof"
)

// CriticalPointsClosed — the critical points of a smooth map form a closed
// subset of its open domain: each noncritical point has an open
// neighbourhood free of critical points, so the noncritical points form an
// open set.
var CriticalPointsClosed = criticalPointsClosedThm{family.Add(registry.ProofEntry{
	Name: "CriticalPointsClosed",
	Key:  "prop_c6fa9fa6f5899423",
	Build: family.Sections(Statement{
		Binders: "∀n m:num. ∀U:set(num → real). ∀f:((num → real) → num → real).",
		Hypotheses: []string{
			"U ∈ euclidean_topology(n)",
			"vec_smooth_map_on⟨n, m⟩(U, f)",
		},
		Conclusion: "closed_in(subtopology(euclidean_topology(n), U), " +
			"    {x:num → real | x ∈ U ∧ vec_critical_point⟨n, m⟩(f, x)})",
	},
		func(ctx *Script, headline string) *GoalStackNode {
			smoothProductEntry := ctx.Lemma(Statement{
				Binders: "∀n m:num. " +
					"∀U:set(num → real). " +
					"∀f:((num → real) → num → real). " +
					"∀Q:(num → num → real). " +
					"∀i j:num.",
				Hypotheses: []string{
					"U ∈ euclidean_topology(n)",
					"vec_smooth_map_on⟨n, m⟩(U, f)",
					"i < m",
				},
				Conclusion: "vec_smooth_on⟨n⟩(U, " +
					"    λx:(num → real). matrix_mul(n, vec_jacobian_matrix⟨n, m⟩(f, x), Q, i, j))",
			},
				func(
					a *Argument,
					n, m *Expr[Nat],
					U *Expr[Set[Fun[Nat, Real]]],
					f *Arrow2[Fun[Nat, Real], Nat, Real],
					Q *Arrow2[Nat, Nat, Real],
					open, smooth Fact,
					i, j *Expr[Nat],
					row Fact,
				) {
					coordinates := a.Conjuncts(
						a.Unfolded(smooth, vec_smooth.SmoothMapOnDef),
						"f takes U into the m-vectors",
						"each coordinate of f is smooth on U")[1]
					summands := a.Have(
						"each summand is smooth: a partial derivative of f's i-th coordinate times a constant",
						Statement{
							Binders:    "∀k:num.",
							Hypotheses: []string{"k < n"},
							Conclusion: "vec_smooth_on⟨n⟩(U, λx:(num → real). vec_jacobian_matrix⟨n, m⟩(f, x, i, k) * Q(k, j))",
						},
						Derive(func(b *Argument) {
							k := b.FixAs[Nat]("k")
							inside := b.Assume()
							entry := b.Have(
								"the (i, k) entry of the Jacobian is the k-th partial derivative of f's i-th coordinate",
								"vec_smooth_on⟨n⟩(U, λx:(num → real). vec_jacobian_matrix⟨n, m⟩(f, x, i, k))",
								Simp(Fwd(vec_smooth.JacobianMatrixDef)),
								By(
									row,
									inside,
									coordinates.At(i),
									vec_smooth.SmoothPartial.At(
										n, U, b.TermAs[Fun[Fun[Nat, Real], Real]]("λx:(num → real). f(x, i)"), k)))
							constant := b.Have(
								"Q(k, j) does not depend on x",
								"vec_smooth_on⟨n⟩(U, λx:(num → real). Q(k, j))",
								By(
									open,
									euclidean_topology.OpenSubsetSpace.At(n, U),
									vec_smooth.SmoothConst.At(n, U, b.TermAs[Real]("Q(k, j)"))))
							b.Show(
								"a product of smooth functions is smooth",
								By(
									open,
									entry,
									constant,
									vec_smooth.SmoothMul.At(
										n,
										U,
										b.TermAs[Fun[Fun[Nat, Real], Real]]("λx:(num → real). vec_jacobian_matrix⟨n, m⟩(f, x, i, k)"),
										b.TermAs[Fun[Fun[Nat, Real], Real]]("λx:(num → real). Q(k, j)"))))
						}))
					a.Show(
						"the (i, j) entry of J(f, x)·Q is the sum of these summands over k < n",
						Simp(Fwd(euclidean.DotIsSum), Fwd(matrix.MatrixMulDef), Fwd(matrix.TransposeDef)),
						By(
							open,
							summands,
							vec_smooth.SmoothSum.At(
								n,
								U,
								n,
								a.TermAs[Fun2[Nat, Fun[Nat, Real], Real]](
									"λk:num. λx:(num → real). vec_jacobian_matrix⟨n, m⟩(f, x, i, k) * Q(k, j)"))))
				})

			// A noncritical point x has an open neighbourhood free of critical
			// points. The Jacobian P at x is onto, so it has a right inverse Q;
			// g(z) = det(J(z)·Q), J(z) the Jacobian at z, is smooth, hence
			// continuous, with g(x) = det(P·Q) = 1, so g > 0 on an open W ∋ x,
			// and at z in U ∩ W the product J(z)·Q is invertible and J(z) onto.
			noncriticalNeighborhood := ctx.Lemma(Statement{
				Binders: "∀n m:num. ∀U:set(num → real). ∀f:((num → real) → num → real). ∀x:(num → real).",
				Hypotheses: []string{
					"U ∈ euclidean_topology(n)",
					"vec_smooth_map_on⟨n, m⟩(U, f)",
					"x ∈ U",
					"¬vec_critical_point⟨n, m⟩(f, x)",
				},
				Conclusion: "∃V:set(num → real). " +
					"    V ∈ euclidean_topology(n) ∧ " +
					"    V ⊆ U ∧ " +
					"    x ∈ V ∧ " +
					"    (∀z:(num → real). z ∈ V ⇒ ¬vec_critical_point⟨n, m⟩(f, z))",
			},
				func(
					a *Argument,
					n, m *Expr[Nat],
					U *Expr[Set[Fun[Nat, Real]]],
					f *VecFun[Real, DimN, DimM],
					open, smooth Fact,
					x *Vec[Real, DimN],
					inU, regular Fact,
				) {
					P, jacobianAtX := a.LetAs[Fun2[Nat, Nat, Real]]("P", "vec_jacobian_matrix⟨n, m⟩(f, x)")
					vector := a.Have(
						"x is an n-vector, a point of the open U",
						"vec⟨n⟩(x)",
						BySets(open, inU, euclidean_topology.OpenSubsetSpace.At(n, U)))
					onto := a.Have(
						"x is not critical: P is m × n and acts onto the m-vectors",
						"matrix⟨m, n⟩(P) ∧ «onto»(n, m, P)",
						By(
							Normalized,
							jacobianAtX,
							vector,
							regular,
							vec_smooth.JacobianIsMatrix.At(f, x),
							CriticalPointDef.At(f, x)))
					shape := a.Conjuncts(
						onto,
						"P is m × n",
						"P acts onto the m-vectors")[0]
					Q, rightInverse := a.ObtainAs[Fun2[Nat, Nat, Real]](
						"a matrix acting onto has a right inverse Q",
						"∃Q:(num → num → real). matrix⟨n, m⟩(Q) ∧ matrix_mul(n, P, Q) = matrix_identity(real_ring, m)",
						By(
							onto,
							matrix.SurjectiveMatrixRightInverse.Read(real_ring.CommRing).At(
								proof.InhabitMatFrom(P, shape))))
					g, gDef := a.LetAs[Fun[Fun[Nat, Real], Real]](
						"g",
						"λz:(num → real). determinant(real_ring, m, matrix_mul(n, vec_jacobian_matrix⟨n, m⟩(f, z), Q))")
					atX := a.Have(
						"g(x) is the determinant of P·Q, the identity, so it is 1",
						"g(x) = &1",
						By(
							gDef,
							jacobianAtX,
							rightInverse,
							determinant.DeterminantIdentity.Read(real_ring.CommRingOn).At(m),
							real_ring.RealRingDef))
					smoothG := a.Have(
						"g is smooth on U, a determinant of entries smooth in z",
						"vec_smooth_on⟨n⟩(U, g)",
						By(
							gDef,
							open,
							smooth,
							At(smoothProductEntry, n, m, U, f, Q),
							vec_smooth.SmoothDeterminant.At(
								n,
								m,
								U,
								a.TermAs[Fun3[Fun[Nat, Real], Nat, Nat, Real]](
									"λz:(num → real). matrix_mul(n, vec_jacobian_matrix⟨n, m⟩(f, z), Q)"))))
					classZero := a.Have(
						"so g is of class C⁰ on U",
						"vec_continuously_differentiable_on⟨n⟩(U, 0, g)",
						By(smoothG, vec_smooth.SmoothOnDef.At(n, U, g)))
					continuousOnU := a.Simplified(classZero, Fwd(vec_smooth.ContinuouslyDifferentiableOnDef))
					continuousAtX := a.Unfolded(GroupPremises(inU, continuousOnU.At(x)), continuous.ContinuousMapAtDef)
					positiveAtX := a.Have(
						"g(x) = 1 lies in the open ray above 0",
						"g(x) ∈ {r:real | &0 < r}",
						ByArith(Normalized, atX))
					W, neighbourhood := a.ObtainAs[Set[Fun[Nat, Real]]](
						"g, continuous at x, stays in that ray on an open W ∋ x",
						"∃W:set(num → real). W ∈ euclidean_topology(n) ∧ x ∈ W ∧ (∀z:(num → real). z ∈ W ⇒ &0 < g(z))",
						By(continuousAtX, positiveAtX, real_topology.RayAboveOpen.At(a.TermAs[Real]("&0"))))
					stillOnto := a.Have(
						"no point of U ∩ W is critical",
						"∀z:(num → real). z ∈ U ∩ W ⇒ ¬vec_critical_point⟨n, m⟩(f, z)",
						Derive(func(b *Argument) {
							z := b.VecFixAs[Real, DimN]("z")
							inside := b.Assume()
							positiveAtZ := b.Have(
								"g is positive at z, a point of W",
								"&0 < g(z)",
								BySets(inside, neighbourhood))
							nonsingular := b.Have(
								"J(z) is m × n, Q is n × m, and det(J(z)·Q) = g(z) is nonzero",
								"matrix⟨m, n⟩(vec_jacobian_matrix⟨n, m⟩(f, z)) ∧ "+
									"matrix⟨n, m⟩(Q) ∧ "+
									"determinant(real_ring, m, matrix_mul(n, vec_jacobian_matrix⟨n, m⟩(f, z), Q)) ≠ &0",
								ByArith(Normalized, gDef, positiveAtZ, rightInverse, vec_smooth.JacobianIsMatrix.At(f, z)))
							b.Show(
								"J(z)·Q being invertible, J(z) acts onto, so z is not critical",
								By(
									nonsingular,
									determinant.MatrixRightInverseOnto.Read(real_field.FieldOn).AsFact().At(
										n, m, b.TermAs[Fun2[Nat, Nat, Real]]("vec_jacobian_matrix⟨n, m⟩(f, z)"), Q),
									real_field.RealFieldOpsDef,
									real_field.RealFieldRing,
									CriticalPointDef.At(f, z)))
						}))
					openUW := a.Have(
						"U ∩ W is open, an intersection of two open sets",
						"U ∩ W ∈ euclidean_topology(n)",
						By(
							open,
							neighbourhood,
							euclidean_topology.EuclideanTopology.At(n),
							topological_space.InterOpen.At(a.TermAs[Set[Set[Fun[Nat, Real]]]]("euclidean_topology(n)"), U, W)))
					a.Take(a.TermAs[Set[Fun[Nat, Real]]]("U ∩ W"))
					a.Show(
						"U ∩ W is an open neighbourhood of x inside U free of critical points",
						BySets(stillOnto, openUW, inU, neighbourhood))
				})

			return ctx.Theorem(headline,
				func(
					a *Argument,
					n, m *Expr[Nat],
					U *Expr[Set[Fun[Nat, Real]]],
					f *Arrow2[Fun[Nat, Real], Nat, Real],
					open, smooth Fact,
				) {
					type point = Fun[Nat, Real]
					T := a.TermAs[Set[Set[point]]]("euclidean_topology(n)")
					R, rDef := a.LetAs[Set[point]]("R", "{x:num → real | x ∈ U ∧ ¬vec_critical_point⟨n, m⟩(f, x)}")
					neighbourhoods := a.Have(
						"each noncritical point lies in an open set of noncritical points",
						"∀x:(num → real). x ∈ R ⇒ ∃V:set(num → real). V ∈ euclidean_topology(n) ∧ V ⊆ R ∧ x ∈ V",
						Derive(func(b *Argument) {
							x := b.FixAs[point]("x")
							inR := b.Assume()
							regular := b.Have(
								"x, a point of R, lies in U and is not critical",
								"x ∈ U ∧ ¬vec_critical_point⟨n, m⟩(f, x)",
								BySets(rDef, inR))
							V, near := b.UnpackAs[Set[point]](
								GroupPremises(open, smooth, regular, At(noncriticalNeighborhood, n, m, U, f, x)),
								"V")
							b.Take(V)
							b.Show(
								"x has an open neighbourhood V inside U free of critical points, so V lies in R",
								BySets(rDef, near))
						}))
					openR := a.Have(
						"so R is open, each of its points lying in an open set inside it",
						"R ∈ euclidean_topology(n)",
						By(
							neighbourhoods,
							euclidean_topology.EuclideanTopology.At(n),
							topological_space.OpenPointwise.At(T, R)))
					openInU := a.Have(
						"R is open and lies inside the open set U, so it is open in U",
						"R ∈ subtopology(euclidean_topology(n), U)",
						BySets(
							open,
							openR,
							rDef,
							euclidean_topology.EuclideanTopology.At(n),
							topological_space.OpenInOpenSubtopology.At(T, U, R)))
					space := a.Have(
						"the points of the subspace are those of U, which lies in the space",
						"⋃subtopology(euclidean_topology(n), U) = U",
						By(
							open,
							set_order.MemberSubsetUnions.At(T, U),
							topological_space.SubtopologySpaceOfSubset.At(T, U)))
					complement := a.Have(
						"so R is the complement of the critical points in the subspace",
						"R = "+
							"⋃subtopology(euclidean_topology(n), U) ∖ {x:num → real | x ∈ U ∧ vec_critical_point⟨n, m⟩(f, x)}",
						BySets(rDef, space))
					a.Show(
						"the critical points lie in the subspace, and their complement there, R, is open in it",
						Unfold(topological_space.ClosedInDef),
						complement.RwRev(),
						BySets(space, openInU))
				})
		}),
})}
