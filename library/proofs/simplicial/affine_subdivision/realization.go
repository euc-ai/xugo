// realization.go — the geometric realization of a vertex list: the map
// of sequences that weighs the vertices by barycentric coordinates, which
// on the standard simplex is the affine simplex sending eⱼ to the j-th
// vertex. It is linear; it takes a weighting by nonnegative weights
// totalling one into every convex set holding the vertices, so it carries
// Δᵐ into Δᵏ when the vertices lie in Δᵏ; read through a coface it is the
// realization of the face; it commutes with a linear map applied to the
// vertices; and the standard vertices realize the identity. The
// barycentre is the realization at the constant weight, so it lies in
// every convex set holding the vertices and commutes with a linear map.

package affine_subdivision

import (
	. "github.com/euc-ai/xugo/library/authoring"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/module/free_module"
	"github.com/euc-ai/xugo/library/proofs/cartesian/carrier"
	_ "github.com/euc-ai/xugo/library/proofs/datatypes/datatype_universe"
	"github.com/euc-ai/xugo/library/proofs/iterate/monoidal"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/real/real_ring"
	_ "github.com/euc-ai/xugo/library/proofs/real/tower/real_construction"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	_ "github.com/euc-ai/xugo/library/proofs/simplicial/simplicial_chain"
	"github.com/euc-ai/xugo/library/proofs/vector/convex"
	"github.com/euc-ai/xugo/library/proofs/vector/euclidean_simplex"
	"github.com/euc-ai/xugo/library/proofs/vector/euclidean_topology"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_space"
	"github.com/euc-ai/xugo/library/registry"
	"github.com/euc-ai/xugo/prover/proof"
)

// AffineMapLinear — the realization of a vertex list is linear in the
// barycentric coordinates. At each coordinate it is the real sum over 0 .. m
// of the weights times that coordinate of the vertices, and a real sum is
// additive and homogeneous in its summand.
var AffineMapLinear = affineMapLinearThm{family.Add(registry.ProofEntry{
	Name: "AffineMapLinear",
	Key:  "prop_8206418a16a1e185",
	Build: family.Theorem("∀m:num. ∀w:(num → num → real). vec_linear(affine_map(m, w))",
		func(a *Argument, m *Expr[Nat], w *Arrow[Nat, Fun[Nat, Real]]) {
			additive := a.Have(
				"the map carries a sum of weights to the sum of the two combinations",
				"∀u v:(num → real). affine_map(m, w, u + v) = affine_map(m, w, u) + affine_map(m, w, v)",
				Derive(func(b *Argument) {
					b.FixAs[Fun[Nat, Real]]("u")
					b.FixAs[Fun[Nat, Real]]("v")
					b.Show(
						"coordinate by coordinate the three are real sums "+
							"over 0 .. m, and a real sum is additive in its summand",
						Funext(),
						b.ForEach(func(_ *Expr[Nat]) Action {
							return Chain(
								Simp(Fwd(vec_space.VecAddDef)),
								Simp(
									Fwd(AffineMapDef),
									Fwd(vec_space.IterateAt.Read(real_ring.CommRing)),
									Fwd(num_segment.Finite),
									Fwd(vec_space.VecScalarMulDef),
									Rev(real_sum.RealSumDef)),
								ByArith(real_sum.IntervalAdd))
						}))
				}))
			homogeneous := a.Have(
				"and a multiple of the weights to the multiple of the combination",
				"∀c:real. ∀u:(num → real). affine_map(m, w, c • u) = c • affine_map(m, w, u)",
				Derive(func(b *Argument) {
					b.FixAs[Real]("c")
					b.FixAs[Fun[Nat, Real]]("u")
					b.Show(
						"at each coordinate a constant factor of every summand comes out of the real sum",
						Funext(),
						b.ForEach(func(_ *Expr[Nat]) Action {
							return Chain(
								Simp(
									Fwd(AffineMapDef),
									Fwd(vec_space.IterateAt.Read(real_ring.CommRing)),
									Fwd(num_segment.Finite),
									Fwd(vec_space.VecScalarMulDef),
									Rev(real_sum.RealSumDef)),
								ByArith(real_sum.ScalarLeft))
						}))
				}))
			a.Show(
				"which are the two clauses of linearity",
				Unfold(vec_space.VecLinearDef),
				By(additive, homogeneous))
		}),
})}

// AffineMapIn — the realization of a vertex list whose vertices up to m lie
// in a convex set S takes every weighting of them by nonnegative weights
// totalling one into S: it is the combination of those vertices by the
// weights, a convex combination of points of S.
var AffineMapIn = affineMapInThm{family.Add(registry.ProofEntry{
	Name: "AffineMapIn",
	Key:  "prop_de4faec0a48b20cf",
	Reading: "The weights are read only at 0 .. m, as the realization reads them: a point of " +
		"Δᵐ is such a weighting, and so is the constant weight 1/(m + 1) that makes the barycentre.",
	Build: family.Theorem(Statement{
		Binders: "∀S:set(num → real). ∀m:num. ∀w:(num → num → real). ∀t:(num → real).",
		Hypotheses: []string{
			"convex(S)",
			"∀j:num. j ≤ m ⇒ w(j) ∈ S",
			"∀j:num. j ≤ m ⇒ &0 ≤ t(j)",
			"Σ_{j∈0 .. m} t(j) = &1",
		},
		Conclusion: "affine_map(m, w, t) ∈ S",
	}, func(
		a *Argument,
		S *Expr[Set[Fun[Nat, Real]]],
		m *Expr[Nat],
		w *Arrow[Nat, Fun[Nat, Real]],
		t *Arrow[Nat, Real],
		convexS, vertices, nonnegative, total Fact,
	) {
		a.Show(
			"the realization is the combination of the vertices "+
				"by the weights, a convex combination of points of S",
			Simp(Fwd(AffineMapDef)),
			By(
				convexS,
				vertices,
				nonnegative,
				total,
				num_segment.Finite.At(a.TermAs[Nat]("0"), m),
				convex.Combination.At(S, a.TermAs[Set[Nat]]("0 .. m"), t, w)))
	}),
})}

// AffineMapSimplex — an affine simplex whose vertices lie in the standard
// k-simplex carries the standard m-simplex into it: a point of Δᵐ weighs
// the vertices by nonnegative coordinates that total one, and Δᵏ is convex.
var AffineMapSimplex = affineMapSimplexThm{family.Add(registry.ProofEntry{
	Name: "AffineMapSimplex",
	Key:  "prop_c48d49f5f89c02b8",
	Build: family.Theorem(Statement{
		Binders: "∀k m:num. ∀w:(num → num → real). ∀t:(num → real).",
		Hypotheses: []string{
			"w ∈ affine_simplices(euclidean_simplex(k), m)",
			"t ∈ euclidean_simplex(m)",
		},
		Conclusion: "affine_map(m, w, t) ∈ euclidean_simplex(k)",
	}, func(
		a *Argument,
		k, m *Expr[Nat],
		w *Arrow[Nat, Fun[Nat, Real]],
		t *Arrow[Nat, Real],
		simplex, point Fact,
	) {
		vertices := a.Conjuncts(
			a.Unfolded(simplex, AffineSimplicesDef),
			"the vertices of w up to m lie in Δᵏ",
			"and past m it is the zero sequence")
		weights := a.Conjuncts(
			a.Unfolded(point, euclidean_simplex.EuclideanSimplexDef),
			"t has m + 1 coordinates",
			"they are nonnegative",
			"they sum to 1")
		total := a.Have(
			"the coordinates on 0 .. m, which are those below m + 1, total 1",
			"Σ_{j∈0 .. m} t(j) = &1",
			ByArith(weights[2], num_segment.BelowStrict.At(a.TermAs[Nat]("m + 1"))))
		a.Show(
			"so the image is a combination of points of the convex set Δᵏ by nonnegative weights totalling 1",
			By(
				vertices[0],
				weights[1],
				total,
				euclidean_simplex.SimplexConvex.At(k),
				AffineMapIn.At(a.TermAs[Set[Fun[Nat, Real]]]("euclidean_simplex(k)"), m, w, t)))
	}),
})}

// AffineMapContinuous — a vertex list whose vertices up to m are
// (k + 1)-vectors realizes as a continuous map from ℝᵐ⁺¹ to ℝᵏ⁺¹: the
// realization is linear, and its values are combinations of those vertices,
// (k + 1)-vectors.
var AffineMapContinuous = affineMapContinuousThm{family.Add(registry.ProofEntry{
	Name: "AffineMapContinuous",
	Key:  "prop_d713fc41899fe65",
	Build: family.Theorem(Statement{
		Binders: "∀k m:num. ∀w:(num → num → real).",
		Hypotheses: []string{
			"∀j:num. j ≤ m ⇒ vec⟨k + 1⟩(w(j))",
		},
		Conclusion: "continuous_map(euclidean_topology(m + 1), " +
			"    euclidean_topology(k + 1), " +
			"    affine_map(m, w))",
	}, func(
		a *Argument,
		k, m *Expr[Nat],
		w *Arrow[Nat, Fun[Nat, Real]],
		vertices Fact,
	) {
		type point = Fun[Nat, Real]
		landing := a.Have(
			"every combination of the vertices up to m is a (k + 1)-vector",
			"∀x:(num → real). vec⟨k + 1⟩(affine_map(m, w, x))",
			a.ForEach(func(_ *Expr[point]) Action {
				return Chain(
					Simp(Fwd(AffineMapDef)),
					By(
						vertices,
						num_segment.MembershipFromZero,
						vec_space.VecIterate.Read(real_ring.CommRing),
						vec_space.VecSmul.Read(real_ring.CommRing)))
			}))
		a.Show(
			"linear and landing in ℝᵏ⁺¹, the realization is continuous from ℝᵐ⁺¹ to ℝᵏ⁺¹",
			By(
				AffineMapLinear.At(m, w),
				landing,
				euclidean_topology.LinearContinuous.At(
					a.TermAs[Nat]("m + 1"),
					a.TermAs[Nat]("k + 1"),
					a.TermAs[Fun2[point, Nat, Real]]("affine_map(m, w)"))))
	}),
})}

// AffineMapFace — a face of the realization is the realization of the face:
// for i ≤ m + 1, the (m + 1)-simplex with vertices w read through the i-th
// coface is the m-simplex with the i-th vertex deleted, as maps of sequences.
// The coface puts weight 0 on the i-th vertex and moves the weights from i on
// up one place, where the deletion moves the vertices from i on down one
// place; coordinate by coordinate this is an identity of real sums, proved by
// induction on m.
var AffineMapFace = affineMapFaceThm{family.Add(registry.ProofEntry{
	Name: "AffineMapFace",
	Key:  "prop_374850e4e6a72432",
	Reading: "i ≤ m + 1 is load-bearing: past it the coface inserts its zero beyond " +
		"the vertices read, and the left side weighs w(m + 1) by t(m + 1), which the " +
		"right side never reads; on Δᵐ, where t(m + 1) = 0, the two agree at every i.",
	Build: family.Sections(Statement{
		Binders: "∀m i:num. ∀w:(num → num → real).",
		Hypotheses: []string{
			"i ≤ m + 1",
		},
		Conclusion: "affine_map(m + 1, w) ∘ euclidean_coface(i) = affine_map(m, tuple_delete(i, w))",
	}, func(ctx *Script, headline string) *GoalStackNode {
		coordinates := ctx.Lemma(Statement{
			Binders: "∀i:num. ∀t:(num → real). ∀w:(num → num → real). ∀p n:num.",
			Hypotheses: []string{
				"i ≤ n + 1",
			},
			Conclusion: "Σ_{j∈0 .. n + 1} euclidean_coface(i, t, j) * w(j, p) = " +
				"Σ_{j∈0 .. n} t(j) * tuple_delete(i, w, j, p)",
		}, func(a *Argument, i *Expr[Nat], t *Arrow[Nat, Real], w *Arrow2[Nat, Nat, Real], p *Expr[Nat]) {
			zero := a.TermAs[Nat]("0")
			weighted := a.TermAs[Fun[Nat, Real]]("λj:num. euclidean_coface(i, t, j) * w(j, p)")
			deleted := a.TermAs[Fun[Nat, Real]]("λj:num. t(j) * tuple_delete(i, w, j, p)")
			a.Induct("n")
			a.Base(
				"at n = 0 the zero falls at place 0 or 1, and either "+
					"way the one weight left meets the one vertex left",
				Simp(
					Rev(nat_arith.Add1),
					Fwd(real_sum.IntervalClauses),
					Fwd(euclidean_simplex.EuclideanCofaceDef),
					Fwd(carrier.TupleDeleteDef)),
				ByArith())
			a.Step(
				"one more place on top",
				func(b *Argument, ih Fact) {
					inRange := b.Assume()
					leftTop := b.TermAs[Nat]("suc(n) + 1")
					rightTop := b.TermAs[Nat]("suc(n)")
					peeled := real_sum.PeelRight.At(leftTop, zero, weighted)
					b.Cases(b.TermAs[Bool]("i ≤ n + 1"))
					b.When(
						"the zero falls at or below n + 1, where the induction hypothesis holds",
						func(c *Argument, within Fact) {
							topTerms := c.Have(
								"the new top terms agree: the coface reads t(n + 1) at n + 2, the deletion w(n + 2) at n + 1",
								"euclidean_coface(i, t, suc(n) + 1) * w(suc(n) + 1, p) = t(suc(n)) * tuple_delete(i, w, suc(n), p)",
								Simp(Fwd(euclidean_simplex.EuclideanCofaceDef), Fwd(carrier.TupleDeleteDef)),
								ByArith(within))
							c.Show(
								"each sum gains its top term, and the two agree",
								ByArith(within, topTerms, ih, peeled, real_sum.PeelRight.At(rightTop, zero, deleted)))
						})
					b.Otherwise(
						"the zero falls at n + 2, past every place the right side reads",
						func(c *Argument, past Fact) {
							agree := c.Have(
								"up to n + 1 the coface is t and the deletion is w",
								"∀j:num. j ≤ suc(n) ⇒ euclidean_coface(i, t, j) * w(j, p) = t(j) * tuple_delete(i, w, j, p)",
								Simp(Fwd(euclidean_simplex.EuclideanCofaceDef), Fwd(carrier.TupleDeleteDef)),
								ByArith(past))
							atTop := c.Have(
								"the top place holds the zero",
								"euclidean_coface(i, t, suc(n) + 1) = &0",
								Simp(Fwd(euclidean_simplex.EuclideanCofaceDef)),
								ByArith(past, inRange))
							c.Show(
								"so the two sums up to n + 1 agree, and the coface's sum gains only that zero",
								ByArith(agree, atTop, real_sum.IntervalCongruence.At(zero, rightTop, weighted, deleted), peeled))
						})
				})
		})
		return ctx.Theorem(headline, func(
			a *Argument,
			m, i *Expr[Nat],
			w *Arrow[Nat, Fun[Nat, Real]],
			bound Fact,
		) {
			a.Do(Funext())
			t := a.FixAs[Fun[Nat, Real]]("t")
			p := a.FixAs[Nat]("p")
			a.Show(
				"at the point t and the coordinate p the two sides are the two sums of the identity above",
				Simp(
					Fwd(AffineMapDef),
					Fwd(vec_space.IterateAt.Read(real_ring.CommRing)),
					Fwd(num_segment.Finite),
					Fwd(functions.ComposeApply),
					Fwd(vec_space.VecScalarMulDef),
					Rev(real_sum.RealSumDef)),
				By(bound, At(coordinates, i, t, w, p, m)))
		})
	}),
})}

// AffineMapNatural — a linear map applied to each vertex commutes with the
// realization: L carries the combination of the vertices to the combination
// of their images, through the sum term by term and through each weight.
// Deleting a vertex commutes with any map applied to each vertex
// (carrier.EntrywiseDelete).
var AffineMapNatural = affineMapNaturalThm{family.Add(registry.ProofEntry{
	Name: "AffineMapNatural",
	Key:  "prop_b57917603bda8ccf",
	Build: family.Theorem(Statement{
		Binders: "∀L:((num → real) → num → real). ∀m:num. ∀w:(num → num → real).",
		Hypotheses: []string{
			"vec_linear(L)",
		},
		Conclusion: "affine_map(m, λj:num. L(w(j))) = L ∘ affine_map(m, w)",
	}, func(
		a *Argument,
		L *Arrow[Fun[Nat, Real], Fun[Nat, Real]],
		m *Expr[Nat],
		w *Arrow[Nat, Fun[Nat, Real]],
		linear Fact,
	) {
		homogeneous := a.Have(
			"L commutes with scaling",
			"∀c:real. ∀u:(num → real). L(c • u) = c • L(u)",
			By(linear, vec_space.VecLinearDef))
		a.Do(Funext())
		a.FixAs[Fun[Nat, Real]]("t")
		a.FixAs[Nat]("p")
		a.Show(
			"L passes through the sum over 0 .. m term by term, and each weight passes through L",
			Simp(
				Fwd(AffineMapDef),
				Fwd(functions.ComposeApply),
				Fwd(vec_space.LinearIterate.Read(real_ring.CommRing)),
				Fwd(num_segment.Finite),
				Fwd(homogeneous)),
			Refl())
	}),
})}

// StandardVerticesRealize — the standard vertices are a k-simplex of the
// standard k-simplex, and their realization is the identity on the sequences
// zero past k. Each basis sequence eⱼ, j ≤ k, has k + 1 coordinates, all 0
// but one 1, so it is a point of Δᵏ; and a sequence zero past k is the
// combination of e₀, …, e_k by its own coordinates.
var StandardVerticesRealize = standardVerticesRealizeThm{family.Add(registry.ProofEntry{
	Name: "StandardVerticesRealize",
	Key:  "prop_71f5cb329827b3dd",
	Build: family.Theorem("∀k:num. "+
		"    standard_vertices(k) ∈ affine_simplices(euclidean_simplex(k), k) ∧ "+
		"    (∀t:(num → real). vec⟨k + 1⟩(t) ⇒ affine_map(k, standard_vertices(k), t) = t)",
		func(a *Argument, k *Expr[Nat]) {
			size := a.TermAs[Nat]("k + 1")
			vertices := a.Have(
				"each basis sequence up to k is a point of Δᵏ",
				"∀j:num. j ≤ k ⇒ basis_vector(j) ∈ euclidean_simplex(k)",
				Derive(func(b *Argument) {
					j := b.FixAs[Nat]("j")
					below := b.Assume()
					total := b.Have(
						"its coordinates below k + 1 total 1, the one at j being the only one that is not 0",
						"Σ_{i<k + 1} basis_vector(j, i) = &1",
						Simp(Fwd(vec_space.BasisVectorDef), Fwd(real_sum.Delta)),
						ByArith(below))
					b.Show(
						"it has k + 1 coordinates, each 0 or 1, and they total 1",
						Unfold(euclidean_simplex.EuclideanSimplexDef),
						ByArith(
							below,
							total,
							vec_space.VecBasisVector.At(b.TermAs[Real]("&0"), b.TermAs[Real]("&1"), size, j),
							vec_space.BasisVectorDef))
				}))
			simplex := a.Have(
				"so the standard vertices, padded by the zero sequence past k, are a k-simplex of Δᵏ",
				"standard_vertices(k) ∈ affine_simplices(euclidean_simplex(k), k)",
				Simp(Fwd(AffineSimplicesDef), Fwd(StandardVerticesDef)),
				ByArith(vertices))
			indices := a.Have(
				"the numbers up to k are those below k + 1",
				"{i:num | i < k + 1} = 0 .. k",
				ByArith(num_segment.BelowStrict.At(size)))
			identity := a.Have(
				"and they realize a sequence zero past k as itself",
				"∀t:(num → real). vec⟨k + 1⟩(t) ⇒ affine_map(k, standard_vertices(k), t) = t",
				Derive(func(b *Argument) {
					t := b.FixAs[Fun[Nat, Real]]("t")
					vector := b.Assume()
					agree := b.Have(
						"up to k each standard vertex is the basis sequence",
						"∀j:num. 0 ≤ j ∧ j ≤ k ⇒ t(j) • standard_vertices(k, j) = t(j) • basis_vector(j)",
						Simp(Fwd(StandardVerticesDef)),
						ByArith())
					b.Show(
						"the realization weighs the basis sequences by the coordinates of t",
						CalcEq(
							Leg(
								b.TermAs[Fun[Nat, Real]]("Σ_{j∈0 .. k} t(j) • basis_vector(j)"),
								"up to k each vertex weighed is the basis sequence",
								Simp(Fwd(AffineMapDef)),
								By(agree, monoidal.IntervalCongruence.Read(vec_space.MonoidalVecAdd.Read(real_ring.CommRing)))),
							FinalLeg(
								"which, summed over the numbers below k + 1, is the expansion of t in the basis",
								By(indices, vec_space.BasisExpansion.Read(real_ring.CommRing).At(proof.InhabitFrom(t, vector)))),
						))
				}))
			a.Show(
				"the two halves",
				By(simplex, identity))
		}),
})}

// AffineMapStandardVertex — the realization of a vertex list takes the j-th standard
// vertex, j ≤ k, to the j-th vertex: the j-th standard vertex is the basis
// sequence eⱼ, and at each coordinate the realization is the sum over 0 .. k
// of the coordinates of the vertices weighed by those of eⱼ, in which the
// j-th term alone survives.
var AffineMapStandardVertex = affineMapStandardVertexThm{family.Add(registry.ProofEntry{
	Name: "AffineMapStandardVertex",
	Key:  "prop_d0f86472f98c0284",
	Build: family.Theorem(Statement{
		Binders: "∀k:num. ∀v:(num → num → real). ∀j:num.",
		Hypotheses: []string{
			"j ≤ k",
		},
		Conclusion: "affine_map(k, v, standard_vertices(k, j)) = v(j)",
	}, func(a *Argument, k *Expr[Nat], v *Arrow[Nat, Fun[Nat, Real]], j *Expr[Nat], below Fact) {
		a.Do(Funext())
		a.FixAs[Nat]("p")
		a.Do(Simp(
			Fwd(StandardVerticesDef),
			Fwd(AffineMapDef),
			Fwd(vec_space.IterateAt.Read(real_ring.CommRing)),
			Fwd(num_segment.Finite),
			Fwd(vec_space.VecScalarMulDef),
			Rev(real_sum.RealSumDef),
			Fwd(vec_space.BasisVectorDef)))
		weights := a.Have(
			"eⱼ weighs the i-th vertex by 1 at i = j and by 0 elsewhere",
			"∀i:num. COND(i = j, &1, &0) * v(i, p) = COND(i = j, v(j, p), &0)",
			a.ForEach(func(_ *Expr[Nat]) Action {
				return Chain(CondRewrite(), ByArith())
			}))
		a.Show(
			"so the sum over 0 .. k keeps the j-th vertex alone, j being among 0 .. k",
			Simp(Fwd(weights), Fwd(real_sum.Delta)),
			By(below, num_segment.MembershipFromZero))
	}),
})}

// AffineMapStandardVertices — the affine map of a k-simplex v takes the standard
// vertices of Δᵏ to the vertices of v: up to k by AffineMapStandardVertex; past k the
// standard vertex is the zero sequence, which the linear map takes to zero,
// and v is padded by the zero sequence there.
var AffineMapStandardVertices = affineMapStandardVerticesThm{family.Add(registry.ProofEntry{
	Name: "AffineMapStandardVertices",
	Key:  "prop_43f777865dd846be",
	Build: family.Theorem(Statement{
		Binders: "∀S:set(num → real). ∀k:num. ∀v:(num → num → real).",
		Hypotheses: []string{
			"v ∈ affine_simplices(S, k)",
		},
		Conclusion: "(λj:num. affine_map(k, v, standard_vertices(k, j))) = v",
	}, func(
		a *Argument,
		S *Expr[Set[Fun[Nat, Real]]],
		k *Expr[Nat],
		v *Arrow[Nat, Fun[Nat, Real]],
		simplex Fact,
	) {
		clauses := a.Conjuncts(
			a.Unfolded(simplex, AffineSimplicesDef),
			"the vertices of v up to k lie in S",
			"and past k it is the zero sequence")
		a.Do(Funext())
		j := a.FixAs[Nat]("j")
		a.Cases(a.TermAs[Bool]("j ≤ k"))
		a.When(
			"up to k the affine map takes the j-th standard vertex to the j-th vertex",
			func(b *Argument, within Fact) {
				b.Show(
					"it weighs the vertices by the coordinates of eⱼ",
					By(within, AffineMapStandardVertex.At(k, v, j)))
			})
		a.Otherwise(
			"past k the j-th standard vertex is the zero sequence, which the linear map takes to zero",
			func(b *Argument, past Fact) {
				zeroVertex := b.Have(
					"the j-th standard vertex is the zero sequence",
					"standard_vertices(k, j) = vec_zero",
					Unfold(StandardVerticesDef),
					ByArith(past))
				padded := b.Have(
					"and so is the j-th vertex of v",
					"v(j) = vec_zero",
					ByArith(past, clauses[1]))
				b.Show(
					"the affine map of v is linear, so it takes the zero sequence to zero",
					zeroVertex.Rw(),
					By(
						Normalized,
						padded,
						At(AffineMapLinear, k, v),
						vec_space.LinearVecZero.Read(real_ring.CommRing).At(
							b.TermAs[Fun2[Fun[Nat, Real], Nat, Real]]("affine_map(k, v)"))))
			})
	}),
})}

// CofaceStandardVertices — the i-th coface carries the standard vertices of
// Δᵏ to those of Δᵏ⁺¹ with the i-th deleted, for i ≤ k + 1: δⁱ(eⱼ) is eⱼ below
// i and eⱼ₊₁ from i on, and the zero sequence past k goes to itself.
var CofaceStandardVertices = cofaceStandardVerticesThm{family.Add(registry.ProofEntry{
	Name: "CofaceStandardVertices",
	Key:  "prop_1af488ce672bfbef",
	Build: family.Theorem(Statement{
		Binders: "∀k i:num.",
		Hypotheses: []string{
			"i ≤ k + 1",
		},
		Conclusion: "(λj:num. euclidean_coface(i, standard_vertices(k, j))) = " +
			"tuple_delete(i, standard_vertices(k + 1))",
	}, func(a *Argument, k, i *Expr[Nat], bound Fact) {
		a.Do(Funext())
		a.FixAs[Nat]("j")
		a.FixAs[Nat]("p")
		a.Show(
			"coordinate by coordinate both sides are 1 where "+
				"p is j below i or j + 1 from i on, and 0 elsewhere",
			Simp(
				Fwd(euclidean_simplex.EuclideanCofaceDef),
				Fwd(carrier.TupleDeleteDef),
				Fwd(StandardVerticesDef),
				Fwd(vec_space.BasisVectorDef)),
			CondRewrite(),
			Simp(Fwd(vec_space.VecZeroDef)),
			ByArith(bound))
	}),
})}

// barycenterRealized — the barycentre of a vertex list is its realization
// at the constant weight 1/(k + 1): both are the sum over 0 .. k of the
// vertices weighed by 1/(k + 1).
var barycenterRealized = barycenterRealizedThm{family.Add(registry.ProofEntry{
	Name: "barycenterRealized",
	Key:  "prop_23d655631485dd2c",
	Build: family.Theorem("∀k:num. ∀w:(num → num → real). "+
		"    affine_barycenter(k, w) = affine_map(k, w, λj:num. real_inv(&(k + 1)))",
		func(a *Argument, k *Expr[Nat], w *Arrow[Nat, Fun[Nat, Real]]) {
			a.Show(
				"both are the sum over 0 .. k of the vertices weighed by 1/(k + 1)",
				Simp(Fwd(AffineBarycenterDef), Fwd(AffineMapDef)),
				Basic())
		}),
})}

// AffineBarycenterIn — the barycentre of a vertex list whose vertices up to
// k lie in a convex set lies in the set: it is the realization at the
// constant weight 1/(k + 1), which is nonnegative and totals one over the
// k + 1 vertices.
var AffineBarycenterIn = affineBarycenterInThm{family.Add(registry.ProofEntry{
	Name: "AffineBarycenterIn",
	Key:  "prop_82f9231f81681549",
	Build: family.Theorem(Statement{
		Binders: "∀S:set(num → real). ∀k:num. ∀w:(num → num → real).",
		Hypotheses: []string{
			"convex(S)",
			"∀j:num. j ≤ k ⇒ w(j) ∈ S",
		},
		Conclusion: "affine_barycenter(k, w) ∈ S",
	}, func(a *Argument, S *Expr[Set[Fun[Nat, Real]]], k *Expr[Nat], w *Arrow[Nat, Fun[Nat, Real]],
		convexS, vertices Fact) {
		weight := a.TermAs[Real]("real_inv(&(k + 1))")
		weights := a.Have(
			"the weight 1/(k + 1) is nonnegative",
			"∀j:num. j ≤ k ⇒ &0 ≤ real_inv(&(k + 1))",
			ByArith())
		total := a.Have(
			"and the k + 1 weights total one",
			"Σ_{j∈0 .. k} real_inv(&(k + 1)) = &1",
			ByArith(real_sum.IntervalConst.At(weight, k, a.TermAs[Nat]("0"))))
		a.Show(
			"so the barycentre, the realization at those weights, is a convex combination of points of S",
			Simp(Fwd(barycenterRealized)),
			By(
				convexS,
				vertices,
				weights,
				total,
				AffineMapIn.At(S, k, w, a.TermAs[Fun[Nat, Real]]("λj:num. real_inv(&(k + 1))"))))
	}),
})}

// barycenterNatural — a linear map L carries the barycentre of a vertex
// list to the barycentre of the list of the images of its vertices: the
// barycentre is the realization at constant weights, which commutes with L.
var barycenterNatural = barycenterNaturalThm{family.Add(registry.ProofEntry{
	Name: "barycenterNatural",
	Key:  "prop_e09fc8e57c97bf77",
	Build: family.Theorem(Statement{
		Binders: "∀L:((num → real) → num → real). ∀n:num. ∀v:(num → num → real).",
		Hypotheses: []string{
			"vec_linear(L)",
		},
		Conclusion: "affine_barycenter(n, λj:num. L(v(j))) = L(affine_barycenter(n, v))",
	}, func(
		a *Argument,
		L *Arrow[Fun[Nat, Real], Fun[Nat, Real]],
		n *Expr[Nat],
		v *Arrow[Nat, Fun[Nat, Real]],
		linear Fact,
	) {
		natural := GroupPremises(linear, AffineMapNatural.At(L, n, v))
		a.Show(
			"both barycentres are realizations at the constant "+
				"weight 1/(n + 1), and L commutes with the realization",
			Simp(Fwd(barycenterRealized)),
			By(natural, functions.ComposeApply))
	}),
})}
