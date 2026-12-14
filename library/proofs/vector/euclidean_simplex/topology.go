// topology.go — the standard simplex as a space. Read as a subspace of ℝⁿ⁺¹
// its points are the simplex, and it is compact. The coface and the
// codegeneracy are linear and continuous between the Euclidean spaces the
// standard simplices lie in, and a partial sum of the coordinates, written as
// the first coordinate of a point of ℝ¹, is linear. The simplex retracts onto
// each of its horns, the union of the faces but one.

package euclidean_simplex

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/real/real_topology"
	"github.com/euc-ai/xugo/library/proofs/real/tower/real_construction"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/topology/compact"
	"github.com/euc-ai/xugo/library/proofs/topology/continuous"
	"github.com/euc-ai/xugo/library/proofs/topology/real_valued"
	"github.com/euc-ai/xugo/library/proofs/topology/topological_space"
	"github.com/euc-ai/xugo/library/proofs/vector/euclidean_topology"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_space"
	"github.com/euc-ai/xugo/library/registry"
)

// SimplexSpace — the standard n-simplex read as a subspace of ℝⁿ⁺¹ has
// the simplex itself for its points: the points of a subspace are those of
// the space in the subset, and every point of Δⁿ is an (n + 1)-vector.
var SimplexSpace = simplexSpaceThm{family.Add(registry.ProofEntry{
	Name: "SimplexSpace",
	Key:  "prop_20bd692b06cd7562",
	Build: family.Theorem("∀n:num. "+
		"    ⋃subtopology(euclidean_topology(n + 1), euclidean_simplex(n)) = euclidean_simplex(n)",
		func(a *Argument, n *Expr[Nat]) {
			a.Show(
				"the points of ℝⁿ⁺¹ in Δⁿ are the points of Δⁿ, each an (n + 1)-vector",
				Simp(Fwd(topological_space.SubtopologySpace), Fwd(euclidean_topology.EuclideanSpace)),
				BySets(EuclideanSimplexDef))
		}),
})}

// SimplexCompact — the standard simplex is compact: it is the part of the
// unit cube of ℝⁿ⁺¹ on the hyperplane where the coordinates sum to 1, a
// coordinate of a point of the simplex being nonnegative and at most the sum
// 1 (real_sum.TermBound); the cube is compact (BoxCompact), the hyperplane is
// closed as the preimage of ⟦1, 1⟧ under the sum of the coordinates, which
// is continuous (ContinuousRealSum, CoordinateContinuous), and a compact set
// met with a closed one is compact.
var SimplexCompact = simplexCompactThm{family.Add(registry.ProofEntry{
	Name:    "SimplexCompact",
	Key:     "prop_e084c45ba98dcd94",
	Reading: "Δⁿ lies in ℝⁿ⁺¹ through vec⟨n + 1⟩ and every coordinate is in ⟦0, 1⟧. Δ⁰ = {e₀}.",
	Build: family.Theorem(Statement{
		Binders:    "∀n:num.",
		Conclusion: "compact_in(euclidean_topology(n + 1), euclidean_simplex(n))",
		Abbrev: Abbrev{
			{Name: "coordinateSum", Text: "λx:(num → real). Σ_{i<n + 1} x(i)"},
			{Name: "hyperplane", Text: "preimage_on(⋃euclidean_topology(n + 1), «coordinateSum», ⟦&1, &1⟧)"},
		},
	}, func(a *Argument, n *Expr[Nat]) {
		dim := a.TermAs[Nat]("n + 1")
		space := a.TermAs[Set[Set[point]]]("euclidean_topology(n + 1)")
		zero, one := a.TermAs[Real]("&0"), a.TermAs[Real]("&1")
		coordinates := a.Have(
			"a coordinate of a point of the simplex lies in ⟦0, 1⟧",
			"∀x:(num → real). x ∈ euclidean_simplex(n) ⇒ ∀i:num. i < n + 1 ⇒ &0 ≤ x(i) ∧ x(i) ≤ &1",
			Derive(func(b *Argument) {
				x := b.FixAs[point]("x")
				parts := b.Conjuncts(
					b.Unfolded(b.Assume(), EuclideanSimplexDef),
					"x is an (n + 1)-vector",
					"its coordinates up to n are nonnegative",
					"they sum to 1")
				i := b.FixAs[Nat]("i")
				below := b.Assume()
				b.Show(
					"x(i) is nonnegative, and a nonnegative term is at most the sum 1",
					ByArith(
						parts[1],
						below,
						parts[2],
						num_segment.FiniteBelowStrict.At(dim),
						real_sum.TermBound.At(b.TermAs[Set[Nat]]("{j:num | j < n + 1}"), x, one, i)))
			}))
		cut := a.Have(
			"so the simplex is the part of the unit cube on the hyperplane where the coordinates sum to 1",
			"euclidean_simplex(n) = unit_cube(n + 1) ∩ «hyperplane»",
			Simp(Fwd(set_basic.Extension)),
			Derive(func(b *Argument) {
				x := b.FixAs[point]("x")
				b.Iff()
				b.Forward(
					"a point of the simplex is an (n + 1)-vector with coordinates in ⟦0, 1⟧ summing to 1",
					func(c *Argument, inSimplex Fact) {
						c.Show(
							"so it lies in the cube and on the hyperplane, ⟦1, 1⟧ being the point 1",
							BySets(
								coordinates.At(x),
								inSimplex,
								EuclideanSimplexDef.At(n),
								euclidean_topology.UnitCubeDef.At(dim),
								euclidean_topology.EuclideanSpace.At(dim),
								real_construction.LessEqAntisym))
					})
				b.Backward(
					"a point of the cube on the hyperplane lies in the simplex",
					func(c *Argument, inCut Fact) {
						sum := c.Have(
							"its coordinates sum to 1, ⟦1, 1⟧ being the point 1",
							"Σ_{i<n + 1} x(i) = &1",
							BySets(inCut, real_construction.LessEqAntisym))
						inCube := c.Have(
							"it lies in the unit cube",
							"x ∈ unit_cube(n + 1)",
							BySets(inCut))
						bounds := c.Conjuncts(
							c.Unfolded(inCube, euclidean_topology.UnitCubeDef),
							"x is an (n + 1)-vector",
							"its coordinates below n + 1 lie in ⟦0, 1⟧")
						nonnegative := c.Have(
							"its coordinates up to n are nonnegative, i ≤ n being i < n + 1",
							"∀i:num. i ≤ n ⇒ &0 ≤ x(i)",
							c.ForEach(func(i *Expr[Nat]) Action { return ByArith(bounds[1].At(i)) }))
						c.Show(
							"so it is a point of the simplex",
							BySets(bounds[0], nonnegative, sum, EuclideanSimplexDef.At(n)))
					})
			}))
		cube := a.Have(
			"the unit cube is compact",
			"compact_in(euclidean_topology(n + 1), unit_cube(n + 1))",
			By(euclidean_topology.UnitCubeDef.At(dim), euclidean_topology.BoxCompact.At(dim, zero, one)))
		coordinate := a.TermAs[Fun2[Nat, point, Real]]("λj:num. λx:(num → real). x(j)")
		coordinateSum := a.TermAs[Fun[point, Real]]("«coordinateSum»")
		line := a.TermAs[Set[Set[Real]]]("real_topology")
		continuousSum := a.Have(
			"the sum of the coordinates is continuous on ℝⁿ⁺¹, a finite sum of continuous coordinates",
			"continuous_map(euclidean_topology(n + 1), real_topology, «coordinateSum»)",
			By(
				euclidean_topology.EuclideanTopology.At(dim),
				euclidean_topology.CoordinateContinuous,
				real_valued.ContinuousRealSum.At(space, coordinate, dim)))
		plane := a.Have(
			"so the hyperplane, the preimage of the closed ⟦1, 1⟧ under it, is closed",
			"closed_in(euclidean_topology(n + 1), «hyperplane»)",
			By(
				continuousSum,
				continuous.ClosedPreimage.At(space, line, coordinateSum),
				real_topology.ClosedIntervalClosed.At(one, one)))
		a.Show(
			"a compact set met with a closed one is compact",
			cut.Rw(),
			By(cube, plane, compact.CompactInterClosed))
	}),
})}

// CofaceLinear — the coface is linear: each of its coordinates is a
// coordinate of its argument or 0, and either commutes with sums and
// multiples.
var CofaceLinear = cofaceLinearThm{family.Add(registry.ProofEntry{
	Name: "CofaceLinear",
	Key:  "prop_37af99e8b508740c",
	Build: family.Theorem("∀i:num. vec_linear(euclidean_coface(i))", func(a *Argument, i *Expr[Nat]) {
		a.Show(
			"coordinate by coordinate the coface reads a "+
				"coordinate or 0, which commutes with sums and multiples",
			Unfold(vec_space.VecLinearDef),
			Funext(),
			Simp(Fwd(EuclideanCofaceDef), Fwd(vec_space.VecAddDef), Fwd(vec_space.VecScalarMulDef)),
			ByArith())
	}),
})}

// CodegeneracyLinear — the codegeneracy is linear: each of its coordinates
// is a coordinate of its argument or the sum of two, and either commutes
// with sums and multiples.
var CodegeneracyLinear = codegeneracyLinearThm{family.Add(registry.ProofEntry{
	Name: "CodegeneracyLinear",
	Key:  "prop_764e1000ed210b34",
	Build: family.Theorem("∀i:num. vec_linear(euclidean_codegeneracy(i))",
		func(a *Argument, i *Expr[Nat]) {
			a.Show(
				"coordinate by coordinate the codegeneracy reads a coordinate "+
					"or the sum of two, which commutes with sums and multiples",
				Unfold(vec_space.VecLinearDef),
				Funext(),
				Simp(Fwd(EuclideanCodegeneracyDef), Fwd(vec_space.VecAddDef), Fwd(vec_space.VecScalarMulDef)),
				ByArith())
		}),
})}

// PartialSumLinear — the sum of the first p coordinates, written as the
// first coordinate of a point of ℝ¹, is linear: the sum of a sum of points
// is the sum of their sums, and of a multiple the multiple of the sum.
var PartialSumLinear = partialSumLinearThm{family.Add(registry.ProofEntry{
	Name: "PartialSumLinear",
	Key:  "prop_4f00581f3826261c",
	Build: family.Theorem("∀p:num. vec_linear(λu:(num → real). λr:num. COND(r = 0, Σ_{k<p} u(k), &0))",
		func(a *Argument, p *Expr[Nat]) {
			a.Show(
				"coordinate by coordinate a partial sum commutes with sums and multiples",
				Unfold(vec_space.VecLinearDef),
				Funext(),
				Simp(Fwd(vec_space.VecAddDef), Fwd(vec_space.VecScalarMulDef)),
				ByArith(real_sum.Add, real_sum.ScalarLeft, num_segment.FiniteBelowStrict))
		}),
})}

// CofaceContinuous — the coface is continuous from ℝⁿ⁺¹ to ℝⁿ⁺², a linear
// map carrying (n + 1)-vectors to (n + 2)-vectors.
var CofaceContinuous = cofaceContinuousThm{family.Add(registry.ProofEntry{
	Name:    "CofaceContinuous",
	Key:     "prop_c78656c817e5f36e",
	Reading: "No bound on i: past n + 1 the coface is the inclusion of ℝⁿ⁺¹ in ℝⁿ⁺².",
	Build: family.Theorem(Statement{
		Binders: "∀n i:num.",
		Conclusion: "continuous_map(euclidean_topology(n + 1), " +
			"    euclidean_topology(n + 2), " +
			"    euclidean_coface(i))",
	}, func(a *Argument, n, i *Expr[Nat]) {
		a.Show(
			"a linear map carrying (n + 1)-vectors to (n + 2)-vectors is continuous",
			By(
				CofaceLinear.At(i),
				CofaceVec.AsFact().At(n, i),
				euclidean_topology.LinearContinuous.At(
					a.TermAs[Nat]("n + 1"),
					a.TermAs[Nat]("n + 2"),
					a.TermAs[Fun2[point, Nat, Real]]("euclidean_coface(i)"))))
	}),
})}

// CodegeneracyContinuous — the i-th codegeneracy, i ≤ n, is continuous from
// ℝⁿ⁺² to ℝⁿ⁺¹, a linear map carrying (n + 2)-vectors to (n + 1)-vectors.
var CodegeneracyContinuous = codegeneracyContinuousThm{family.Add(registry.ProofEntry{
	Name: "CodegeneracyContinuous",
	Key:  "prop_9068409986cb3739",
	Reading: "i ≤ n is load-bearing: euclidean_codegeneracy(n " +
		"+ 1) keeps e_(n+1) of ℝⁿ⁺², which is outside ℝⁿ⁺¹.",
	Build: family.Theorem(Statement{
		Binders: "∀n i:num.",
		Hypotheses: []string{
			"i ≤ n",
		},
		Conclusion: "continuous_map(euclidean_topology(n + 2), " +
			"    euclidean_topology(n + 1), " +
			"    euclidean_codegeneracy(i))",
	}, func(a *Argument, n, i *Expr[Nat], atMostN Fact) {
		a.Show(
			"a linear map carrying (n + 2)-vectors to (n + 1)-vectors is continuous",
			By(
				atMostN,
				CodegeneracyLinear.At(i),
				CodegeneracyVec.AsFact().At(n, i),
				euclidean_topology.LinearContinuous.At(
					a.TermAs[Nat]("n + 2"),
					a.TermAs[Nat]("n + 1"),
					a.TermAs[Fun2[point, Nat, Real]]("euclidean_codegeneracy(i)"))))
	}),
})}

// HornRetraction — the simplex Δⁿ⁺¹ retracts onto its k-th horn, the
// points where some coordinate other than the k-th vanishes.
var HornRetraction = hornRetractionThm{family.Add(registry.ProofEntry{
	Name: "HornRetraction",
	Key:  "prop_2f0426a4be859caf",
	Reading: "k ≤ n + 1 is load-bearing: past it the set is the whole boundary " +
		"of Δⁿ⁺¹, no retract — at n = 0 two points of the connected Δ¹. At n = 0 " +
		"the horn is the vertex e_k, where the one other coordinate vanishes.",
	Deps: []registry.EntryLike{
		EuclideanSimplexDef,
		continuous.RetractOfDef,
		euclidean_topology.ContinuousIffCoordinates,
		euclidean_topology.CoordinateContinuous,
	},
	Build: family.Card(Statement{
		Binders: "∀n k:num.",
		Hypotheses: []string{
			"k ≤ n + 1",
		},
		Conclusion: "retract_of(subtopology(euclidean_topology(n + 2), euclidean_simplex(n + 1)), " +
			"    {t:(num → real) | t ∈ euclidean_simplex(n + 1) ∧ ∃i:num. i ≤ n + 1 ∧ i ≠ k ∧ t(i) = &0})",
	},
		"with m(t) the least of the n + 1 coordinates tᵢ, i ≤ n + 1 and i ≠ k, the retraction subtracts "+
			"m(t) from each of them and adds (n + 1) · m(t) to t_k: the coordinates stay nonnegative and "+
			"keep their sum, the least of the others becomes 0, a point of the horn has m(t) = 0 and stays "+
			"put, and the map is continuous coordinate by coordinate (ContinuousIffCoordinates), each "+
			"coordinate a coordinate of t plus a multiple of m(t); the one piece no member states is that "+
			"m, a minimum of finitely many coordinates, is continuous, which the proof establishes"),
})}
