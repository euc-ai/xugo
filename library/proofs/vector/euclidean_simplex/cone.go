// cone.go — the cone over a map of the standard simplex. A point of Δᵏ⁺¹ off
// the first vertex, projected from it, is a point of Δᵏ (ConeBaseInSimplex);
// so squashing the top of the cylinder Δᵏ × [0, 1] to the first vertex is a
// quotient map onto Δᵏ⁺¹ (SimplexSquashQuotient), and the cone over a
// continuous map of Δᵏ into a convex set, with its apex in the set, is
// continuous on Δᵏ⁺¹ (ConeContinuous).

package euclidean_simplex

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/real/real_field"
	"github.com/euc-ai/xugo/library/proofs/real/real_topology"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_algebra"
	"github.com/euc-ai/xugo/library/proofs/sets/set_product"
	"github.com/euc-ai/xugo/library/proofs/topology/compact"
	"github.com/euc-ai/xugo/library/proofs/topology/continuous"
	"github.com/euc-ai/xugo/library/proofs/topology/product_topology"
	"github.com/euc-ai/xugo/library/proofs/topology/real_valued"
	"github.com/euc-ai/xugo/library/proofs/topology/topological_space"
	"github.com/euc-ai/xugo/library/proofs/vector/convex"
	"github.com/euc-ai/xugo/library/proofs/vector/euclidean_topology"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_space"
	"github.com/euc-ai/xugo/library/registry"
)

// ConeBaseInSimplex — a point t of Δᵏ⁺¹ off the first vertex e₀, projected
// from e₀, is the point of Δᵏ whose coordinates are the later coordinates of
// t rescaled by 1 − t(0). The later coordinates sum to 1 − t(0), which is
// positive since they are nonnegative and t(0) ≠ 1; so the rescaled ones are
// nonnegative, vanish past k and sum to 1.
var ConeBaseInSimplex = coneBaseInSimplexThm{family.Add(registry.ProofEntry{
	Name: "ConeBaseInSimplex",
	Key:  "prop_74eca4c764200bb8",
	Build: family.Theorem(Statement{
		Binders:    "∀k:num. ∀t:(num → real).",
		Hypotheses: []string{"t ∈ euclidean_simplex(k + 1)", "t(0) ≠ &1"},
		Conclusion: "(λi:num. t(i + 1) / (&1 - t(0))) ∈ euclidean_simplex(k)",
	}, func(a *Argument, k *Expr[Nat], t *Expr[Fun[Nat, Real]], simplex, offApex Fact) {
		point := a.Conjuncts(
			a.Unfolded(simplex, EuclideanSimplexDef),
			"t has k + 2 coordinates",
			"they are nonnegative",
			"they sum to 1")
		padding := a.Unfolded(point[0], vec_space.VecDef)
		rest := a.Have(
			"the later coordinates sum to 1 − t(0)",
			"Σ_{i<k + 1} t(i + 1) = &1 - t(0)",
			ByArith(point[2], real_sum.SumBelowPeelFirst.At(a.TermAs[Nat]("k + 1"), t)))
		laterIndices := a.TermAs[Set[Nat]]("{i:num | i < k + 1}")
		later := a.TermAs[Fun[Nat, Real]]("λi:num. t(i + 1)")
		laterNonneg := a.Have(
			"the later coordinates are nonnegative",
			"∀i:num. i ∈ {i:num | i < k + 1} ⇒ &0 ≤ t(i + 1)",
			ByArith(point[1]))
		positive := a.Have(
			"so 1 − t(0) is positive",
			"&0 < &1 - t(0)",
			ByArith(offApex, rest, laterNonneg, real_sum.Nonneg.At(laterIndices, later)))
		vector := a.Have(
			"past k the rescaled coordinates vanish",
			"vec⟨k + 1⟩(λi:num. t(i + 1) / (&1 - t(0)))",
			Derive(func(b *Argument) {
				b.Do(Unfold(vec_space.VecDef))
				b.FixAs[Nat]("i")
				past := b.Assume()
				b.Show(
					"for t vanishes past k + 1",
					ByArith(past, padding.At(b.TermAs[Nat]("i + 1"))))
			}))
		nonnegative := a.Have(
			"up to k the rescaled coordinates are nonnegative",
			"∀i:num. i ≤ k ⇒ &0 ≤ t(i + 1) / (&1 - t(0))",
			Derive(func(b *Argument) {
				b.FixAs[Nat]("i")
				upTo := b.Assume()
				b.Show(
					"a nonnegative coordinate over a positive number",
					ByArith(upTo, positive, point[1].At(b.TermAs[Nat]("i + 1"))))
			}))
		total := a.Have(
			"and they sum to 1",
			"Σ_{i<k + 1} t(i + 1) / (&1 - t(0)) = &1",
			ByArith(
				rest,
				positive,
				real_field.RealDivDef,
				real_sum.ScalarRight.At(a.TermAs[Real]("real_inv(&1 - t(0))"), later, laterIndices)))
		a.Show(
			"the rescaled point meets the three conditions of Δᵏ",
			Unfold(EuclideanSimplexDef),
			By(vector, nonnegative, total))
	}),
})}

// SimplexSquashQuotient — squashing the top of the cylinder Δᵏ × [0, 1] to a
// point is a quotient map onto Δᵏ⁺¹: a point (s, λ) goes to the average of the
// first vertex e₀, weighted λ, and the point s of the face opposite e₀. The
// squash is continuous coordinate by coordinate and lands in Δᵏ⁺¹ by
// convexity; it reaches every point t of Δᵏ⁺¹, the apex from height 1 and
// any other t from its projection from e₀ at height t(0) (ConeBaseInSimplex);
// and a continuous map of the compact cylinder into a Hausdorff space is
// closed.
var SimplexSquashQuotient = simplexSquashQuotientThm{family.Add(registry.ProofEntry{
	Name: "SimplexSquashQuotient",
	Key:  "prop_ce3ea17e1f3f589",
	Build: family.Theorem(Statement{
		Binders: "∀k:num.",
		Conclusion: "quotient_map(«cylinder», " +
			"    subtopology(euclidean_topology(k + 1 + 1), euclidean_simplex(k + 1)), " +
			"    «squash»)",
		Abbrev: Abbrev{
			{Name: "cylinder", Text: "product_topology( " +
				"    subtopology(euclidean_topology(k + 1), euclidean_simplex(k)), " +
				"    subtopology(real_topology, ⟦&0, &1⟧))"},
			{Name: "squash", Text: "λp:prod(num → real, real). " +
				"    snd(p) • basis_vector(0) + (&1 - snd(p)) • euclidean_coface(0, fst(p))"},
		},
	}, func(a *Argument, k *Expr[Nat]) {
		type point = Fun[Nat, Real]
		type pair = Prod[point, Real]
		zero := a.TermAs[Nat]("0")
		base := a.TermAs[Set[Set[point]]]("subtopology(euclidean_topology(k + 1), euclidean_simplex(k))")
		heights := a.TermAs[Set[Set[Real]]]("subtopology(real_topology, ⟦&0, &1⟧)")
		cylinder := a.TermAs[Set[Set[pair]]]("«cylinder»")
		space := a.TermAs[Set[Set[point]]]("euclidean_topology(k + 1 + 1)")
		simplexSet := a.TermAs[Set[point]]("euclidean_simplex(k + 1)")
		simplex := a.TermAs[Set[Set[point]]](
			"subtopology(euclidean_topology(k + 1 + 1), euclidean_simplex(k + 1))")
		squash := a.TermAs[Fun[pair, point]]("«squash»")
		line := a.TermAs[Set[Set[Real]]]("real_topology")
		unit := a.TermAs[Set[Real]]("⟦&0, &1⟧")
		second := a.TermAs[Fun[pair, Real]]("snd")
		factors := a.Have(
			"the base Δᵏ and the heights [0, 1] are spaces",
			"is_topology(subtopology(euclidean_topology(k + 1), euclidean_simplex(k))) ∧ "+
				"is_topology(subtopology(real_topology, ⟦&0, &1⟧))",
			By(
				topological_space.SubtopologyTopology,
				euclidean_topology.EuclideanTopology,
				real_topology.RealTopology))
		topology := a.Have(
			"so is the cylinder",
			"is_topology(«cylinder»)",
			By(factors, product_topology.ProductTopology.At(base, heights)))
		points := a.Have(
			"the points of the cylinder are the pairs of a point of Δᵏ and a height in [0, 1]",
			"⋃«cylinder» = set_cross(euclidean_simplex(k), ⟦&0, &1⟧)",
			Simp(
				Fwd(product_topology.ProductSpace),
				Fwd(SimplexSpace),
				Fwd(topological_space.SubtopologySpace),
				Fwd(real_topology.RealSpace),
				Fwd(set_algebra.InterUniv)),
			BySets())
		vertex := a.Have(
			"e₀ is a vertex of Δᵏ⁺¹",
			"basis_vector(0) ∈ euclidean_simplex(k + 1)",
			ByArith(VertexInSimplex.At(a.TermAs[Nat]("k + 1"), zero)))
		lands := a.Have(
			"the squash of a point of the cylinder averages e₀ "+
				"with a point of the face opposite it, inside Δᵏ⁺¹",
			Statement{
				Binders:    "∀p:prod(num → real, real).",
				Hypotheses: []string{"p ∈ set_cross(euclidean_simplex(k), ⟦&0, &1⟧)"},
				Conclusion: "«squash»(p) ∈ euclidean_simplex(k + 1)",
			},
			Derive(func(b *Argument) {
				b.FixAs[pair]("p")
				inCylinder := b.Simplified(
					b.Assume(),
					Fwd(set_product.InCrossProjections),
					Fwd(real_topology.ClosedIntervalMembership))
				b.Show(
					"Δᵏ⁺¹ is convex and holds e₀ and the coface of a point of Δᵏ",
					ByArith(
						inCylinder,
						convex.ConvexDef,
						SimplexConvex.At(a.TermAs[Nat]("k + 1")),
						CofaceSimplex.At(k, zero, b.TermAs[point]("fst(p)")),
						vertex))
			}))
		shift := a.Have(
			"k + 2 is k + 1 + 1",
			"k + 2 = k + 1 + 1",
			ByArith())
		coface := a.Have(
			"the coface at 0 is continuous from ℝᵏ⁺¹ to ℝᵏ⁺²",
			"continuous_map(euclidean_topology(k + 1), euclidean_topology(k + 1 + 1), euclidean_coface(0))",
			By(Normalized, shift, CofaceContinuous.At(k, zero)))
		face := a.Have(
			"so is the coface of the base point of a point of the cylinder",
			"continuous_map(«cylinder», "+
				"    euclidean_topology(k + 1 + 1), "+
				"    λp:prod(num → real, real). euclidean_coface(0, fst(p)))",
			By(
				coface,
				product_topology.FstContinuous.At(base, heights),
				At(
					continuous.FromSubtopology,
					a.TermAs[Set[Set[point]]]("euclidean_topology(k + 1)"),
					space,
					a.TermAs[Fun[point, point]]("euclidean_coface(0)"),
					a.TermAs[Set[point]]("euclidean_simplex(k)")),
				continuous.Compose.At(
					cylinder,
					base,
					a.TermAs[Fun[pair, point]]("fst"),
					space,
					a.TermAs[Fun[point, point]]("euclidean_coface(0)")),
				functions.ComposeApply))
		height := a.Have(
			"the height is continuous",
			"continuous_map(«cylinder», real_topology, snd)",
			By(
				product_topology.SndContinuous.At(base, heights),
				continuous.IntoSubtopology.At(cylinder, line, second, unit)))
		apex := a.Have(
			"e₀ is a point of ℝᵏ⁺²",
			"basis_vector(0) ∈ ⋃euclidean_topology(k + 1 + 1)",
			BySets(
				vertex,
				SimplexSpace.At(a.TermAs[Nat]("k + 1")),
				topological_space.SubtopologySpace.At(space, simplexSet)))
		intoSpace := a.Have(
			"the squash is continuous into ℝᵏ⁺², a combination of e₀ and the coface with continuous weights",
			"continuous_map(«cylinder», euclidean_topology(k + 1 + 1), «squash»)",
			By(
				topology,
				apex,
				face,
				height,
				At(
					euclidean_topology.CombinationContinuous,
					a.TermAs[Nat]("k + 1 + 1"),
					cylinder,
					second,
					a.TermAs[Fun[pair, Real]]("λp:prod(num → real, real). &1 - snd(p)"),
					a.TermAs[Fun[pair, point]]("λp:prod(num → real, real). basis_vector(0)"),
					a.TermAs[Fun[pair, point]]("λp:prod(num → real, real). euclidean_coface(0, fst(p))")),
				continuous.Constant.At(cylinder, space, a.TermAs[point]("basis_vector(0)")),
				real_valued.ContinuousRealSub.At(
					cylinder, a.TermAs[Fun[pair, Real]]("λp:prod(num → real, real). &1"), second),
				real_valued.ContinuousRealConstant.At(cylinder, a.TermAs[Real]("&1"))))
		continuity := a.Have(
			"and into Δᵏ⁺¹, where it lands",
			"continuous_map(«cylinder», "+
				"    subtopology(euclidean_topology(k + 1 + 1), euclidean_simplex(k + 1)), "+
				"    «squash»)",
			By(lands, points, intoSpace, continuous.IntoSubtopology.At(cylinder, space, squash, simplexSet)))
		compactCylinder := a.Have(
			"the cylinder is compact, a product of the compact Δᵏ and [0, 1]",
			"compact_in(«cylinder», ⋃«cylinder»)",
			By(
				points,
				factors,
				product_topology.CompactProduct.At(
					base, heights, a.TermAs[Set[point]]("euclidean_simplex(k)"), unit),
				compact.CompactInOwnSubtopology.At(
					a.TermAs[Set[Set[point]]]("euclidean_topology(k + 1)"),
					a.TermAs[Set[point]]("euclidean_simplex(k)")),
				compact.CompactInOwnSubtopology.At(line, unit),
				SimplexCompact.At(k),
				real_topology.ClosedIntervalCompact.At(a.TermAs[Real]("&0"), a.TermAs[Real]("&1"))))
		closed := a.Have(
			"a continuous map of a compact space into a Hausdorff one is closed",
			"closed_map(«cylinder», "+
				"    subtopology(euclidean_topology(k + 1 + 1), euclidean_simplex(k + 1)), "+
				"    «squash»)",
			Simp(Fwd(continuous.ClosedMap)),
			Derive(func(b *Argument) {
				c := b.FixAs[Set[pair]]("c")
				closedSet := b.Assume()
				b.Show(
					"the image of a closed set of the cylinder is closed in Δᵏ⁺¹",
					By(
						closedSet,
						compactCylinder,
						continuity,
						continuous.CompactHausdorffClosedMap.At(cylinder, simplex, squash, c),
						topological_space.HausdorffSubtopology.At(space, simplexSet),
						euclidean_topology.EuclideanHausdorff.At(a.TermAs[Nat]("k + 1 + 1")),
						topological_space.SubtopologyTopology.At(space, simplexSet),
						euclidean_topology.EuclideanTopology.At(a.TermAs[Nat]("k + 1 + 1"))))
			}))
		preimage := a.Have(
			"every point of Δᵏ⁺¹ is the squash of a point of the cylinder",
			Statement{
				Binders:    "∀t:(num → real).",
				Hypotheses: []string{"t ∈ euclidean_simplex(k + 1)"},
				Conclusion: "∃p:prod(num → real, real). " +
					"    p ∈ set_cross(euclidean_simplex(k), ⟦&0, &1⟧) ∧ «squash»(p) = t",
			},
			Derive(func(b *Argument) {
				t := b.FixAs[point]("t")
				inSimplex := b.Assume()
				coordinates := b.Conjuncts(
					b.Unfolded(inSimplex, EuclideanSimplexDef),
					"t has k + 2 coordinates",
					"they are nonnegative",
					"they sum to 1")
				padding := b.Unfolded(coordinates[0], vec_space.VecDef)
				laterIndices := b.TermAs[Set[Nat]]("{i:num | i < k + 1}")
				later := b.TermAs[point]("λi:num. t(i + 1)")
				rest := b.Have(
					"the later coordinates sum to 1 − t(0)",
					"Σ_{i<k + 1} t(i + 1) = &1 - t(0)",
					ByArith(coordinates[2], real_sum.SumBelowPeelFirst.At(b.TermAs[Nat]("k + 1"), t)))
				laterNonneg := b.Have(
					"the later coordinates are nonnegative",
					"∀i:num. i ∈ {i:num | i < k + 1} ⇒ &0 ≤ t(i + 1)",
					ByArith(coordinates[1]))
				atMostOne := b.Have(
					"so t(0) is at most 1",
					"&0 ≤ &1 - t(0)",
					ByArith(rest, laterNonneg, real_sum.Nonneg.At(laterIndices, later)))
				b.Cases(b.Term("t(0) = &1"))
				b.When(
					"at the apex t is e₀, the squash of e₀ at height 1",
					func(c *Argument, atApex Fact) {
						vanish := c.Have(
							"the later coordinates are nonnegative and sum to 0, so they vanish",
							"∀j:num. j ∈ {i:num | i < k + 1} ⇒ t(j + 1) = &0",
							Derive(func(d *Argument) {
								j := d.FixAs[Nat]("j")
								inRange := d.Assume()
								d.Show(
									"a vanishing sum of nonnegative terms",
									ByArith(
										inRange,
										atApex,
										rest,
										laterNonneg,
										real_sum.NonnegEqZero.At(laterIndices, later, j),
										num_segment.FiniteBelowStrict.At(d.TermAs[Nat]("k + 1"))))
							}))
						c.Take(c.TermAs[pair]("(basis_vector(0), &1)"))
						c.Show(
							"e₀ at height 1 lies in the cylinder and squashes to t",
							SplitConj(
								Case(
									"e₀ is a point of Δᵏ and 1 a height",
									ByArith(set_product.InCross, VertexInSimplex.At(k, zero), real_topology.ClosedIntervalMembership)),
								Case(
									"coordinate by coordinate the squash of (e₀, 1) is e₀, and so is t",
									Funext(),
									Derive(func(d *Argument) {
										i := d.FixAs[Nat]("i")
										d.Do(Simp(
											Fwd(vec_space.VecAddDef),
											Fwd(vec_space.VecScalarMulDef),
											Fwd(vec_space.BasisVectorDef),
											Fwd(EuclideanCofaceDef),
											Fwd(pairs.Fst),
											Fwd(pairs.Snd)))
										d.Cases(d.Term("i = 0"))
										d.When(
											"at 0 both are 1",
											func(e *Argument, atZero Fact) {
												e.Show(
													"t(0) is 1",
													ByArith(atZero, atApex))
											})
										d.Otherwise(
											"past 0 both are 0",
											func(e *Argument, nonzero Fact) {
												predecessor := e.Have(
													"i is the successor of i − 1",
													"i - 1 + 1 = i",
													ByArith(nonzero))
												e.Cases(e.Term("i ≤ k + 1"))
												e.When(
													"up to k + 1 the coordinate of t is a later one",
													func(f *Argument, inside Fact) {
														f.Show(
															"which vanishes",
															ByArith(nonzero, inside, predecessor, vanish.At(f.TermAs[Nat]("i - 1"))))
													})
												e.Otherwise(
													"past k + 1 the coordinate of t is 0",
													func(f *Argument, outside Fact) {
														f.Show(
															"t has k + 2 coordinates",
															ByArith(nonzero, outside, padding.At(i)))
													})
											})
									}))))
					})
				b.Otherwise(
					"off the apex t is the squash of its projection from e₀ at height t(0)",
					func(c *Argument, offApex Fact) {
						c.Take(c.TermAs[pair]("(λi:num. t(i + 1) / (&1 - t(0)), t(0))"))
						c.Show(
							"the projection lies in Δᵏ and squashes back to t",
							SplitConj(
								Case(
									"the projection lies in Δᵏ, and t(0) is a height",
									ByArith(
										offApex,
										inSimplex,
										atMostOne,
										coordinates[1],
										set_product.InCross,
										At(ConeBaseInSimplex, k, t),
										real_topology.ClosedIntervalMembership)),
								Case(
									"coordinate by coordinate the squash of the projection is t",
									Funext(),
									Derive(func(d *Argument) {
										d.FixAs[Nat]("i")
										d.Do(Simp(
											Fwd(vec_space.VecAddDef),
											Fwd(vec_space.VecScalarMulDef),
											Fwd(vec_space.BasisVectorDef),
											Fwd(EuclideanCofaceDef),
											Fwd(pairs.Fst),
											Fwd(pairs.Snd)))
										d.Cases(d.Term("i = 0"))
										d.When(
											"at 0 the squash reads the height t(0)",
											func(e *Argument, atZero Fact) {
												e.Show(
													"t(0)·1 + (1 − t(0))·0",
													ByArith(atZero))
											})
										d.Otherwise(
											"past 0 it reads the rescaled coordinate scaled back",
											func(e *Argument, nonzero Fact) {
												predecessor := e.Have(
													"i is the successor of i − 1",
													"i - 1 + 1 = i",
													ByArith(nonzero))
												e.Show(
													"(1 − t(0)) · t(i) / (1 − t(0)) is t(i)",
													ByArith(nonzero, offApex, predecessor))
											})
									}))))
					})
			}))
		onto := a.Have(
			"so the squash is onto Δᵏ⁺¹",
			"image(«squash», ⋃«cylinder») = "+
				"⋃subtopology(euclidean_topology(k + 1 + 1), euclidean_simplex(k + 1))",
			points.Rw(),
			Simp(Fwd(SimplexSpace)),
			BySets(preimage, lands))
		a.Show(
			"a closed continuous map onto its target is a quotient map",
			By(onto, closed, continuity, continuous.ClosedSurjectionQuotient.At(cylinder, simplex, squash)))
	}),
})}

// ConeContinuous — the cone over a continuous map F of Δᵏ into a convex set C
// with apex a ∈ C is continuous on Δᵏ⁺¹: a point t off the first vertex goes
// to the point of the segment from a to F at the projection of t from e₀,
// t(0) of the way towards a, and the first vertex goes to a. After the squash
// of the cylinder Δᵏ × [0, 1] the cone is the join (s, λ) ↦ λ•a + (1 − λ)•F(s),
// continuous as a combination with continuous weights and inside C by
// convexity; the squash being a quotient map (SimplexSquashQuotient), the cone
// is continuous.
var ConeContinuous = coneContinuousThm{family.Add(registry.ProofEntry{
	Name: "ConeContinuous",
	Key:  "prop_ca128e7e00204b9e",
	Build: family.Theorem(Statement{
		Binders: "∀n k:num. ∀C:set(num → real). ∀a:(num → real). ∀F:((num → real) → num → real).",
		Hypotheses: []string{
			"convex(C)",
			"C ⊆ ⋃euclidean_topology(n)",
			"a ∈ C",
			"continuous_map(subtopology(euclidean_topology(k + 1), euclidean_simplex(k)), " +
				"    subtopology(euclidean_topology(n), C), " +
				"    F)",
		},
		Conclusion: "continuous_map( " +
			"    subtopology(euclidean_topology(k + 1 + 1), euclidean_simplex(k + 1)), " +
			"    subtopology(euclidean_topology(n), C), " +
			"    «cone»(a, F))",
		Abbrev: Abbrev{
			{Name: "cone", Text: "λb:(num → real). λG:((num → real) → num → real). λt:(num → real). " +
				"    COND(t(0) = &1, b, t(0) • b + (&1 - t(0)) • G(λr:num. t(r + 1) / (&1 - t(0))))"},
			{Name: "cylinder", Text: "product_topology( " +
				"    subtopology(euclidean_topology(k + 1), euclidean_simplex(k)), " +
				"    subtopology(real_topology, ⟦&0, &1⟧))"},
			{Name: "squash", Text: "λp:prod(num → real, real). " +
				"    snd(p) • basis_vector(0) + (&1 - snd(p)) • euclidean_coface(0, fst(p))"},
		},
	}, func(
		arg *Argument,
		n, k *Expr[Nat],
		C *Expr[Set[Fun[Nat, Real]]],
		a *Expr[Fun[Nat, Real]],
		F *Arrow[Fun[Nat, Real], Fun[Nat, Real]],
		convexity, inSpace, apex, continuity Fact,
	) {
		type point = Fun[Nat, Real]
		type pair = Prod[point, Real]
		base := arg.TermAs[Set[Set[point]]]("subtopology(euclidean_topology(k + 1), euclidean_simplex(k))")
		heights := arg.TermAs[Set[Set[Real]]]("subtopology(real_topology, ⟦&0, &1⟧)")
		cylinder := arg.TermAs[Set[Set[pair]]]("«cylinder»")
		simplex := arg.TermAs[Set[Set[point]]](
			"subtopology(euclidean_topology(k + 1 + 1), euclidean_simplex(k + 1))")
		space := arg.TermAs[Set[Set[point]]]("euclidean_topology(n)")
		target := arg.TermAs[Set[Set[point]]]("subtopology(euclidean_topology(n), C)")
		squash := arg.TermAs[Fun[pair, point]]("«squash»")
		line := arg.TermAs[Set[Set[Real]]]("real_topology")
		unit := arg.TermAs[Set[Real]]("⟦&0, &1⟧")
		second := arg.TermAs[Fun[pair, Real]]("snd")
		join := arg.TermAs[Fun[pair, point]](
			"λp:prod(num → real, real). snd(p) • a + (&1 - snd(p)) • F(fst(p))")
		coordinates := arg.Have(
			"the squash reads the height at 0 and the scaled base point after it",
			"∀p:prod(num → real, real). "+
				"    «squash»(p)(0) = snd(p) ∧ (∀i:num. «squash»(p)(i + 1) = (&1 - snd(p)) * fst(p)(i))",
			Simp(
				Fwd(vec_space.VecAddDef),
				Fwd(vec_space.VecScalarMulDef),
				Fwd(vec_space.BasisVectorDef),
				Fwd(EuclideanCofaceDef)),
			ByArith())
		agree := arg.Have(
			"the cone after the squash is the join of a with F at the base point",
			"∀p:prod(num → real, real). «cone»(a, F, «squash»(p)) = snd(p) • a + (&1 - snd(p)) • F(fst(p))",
			Derive(func(b *Argument) {
				p := b.FixAs[pair]("p")
				b.Cases(b.Term("snd(p) = &1"))
				b.When(
					"at height 1 both are a",
					func(c *Argument, top Fact) {
						c.Show(
							"1 • a + 0 • F(fst(p)) is a",
							Funext(),
							Derive(func(d *Argument) {
								d.FixAs[Nat]("i")
								d.Show(
									"coordinate by coordinate",
									ByArith(top, coordinates.At(p), vec_space.VecAddDef, vec_space.VecScalarMulDef))
							}))
					})
				b.Otherwise(
					"below height 1 the cone rescales the squash back to the base point",
					func(c *Argument, below Fact) {
						rescaled := c.Have(
							"rescaling the later coordinates of the squash gives back the base point",
							"(λi:num. «squash»(p)(i + 1) / (&1 - «squash»(p)(0))) = fst(p)",
							Funext(),
							Derive(func(d *Argument) {
								d.FixAs[Nat]("i")
								d.Show(
									"(1 − λ)·s(i) / (1 − λ) is s(i)",
									ByArith(below, coordinates.At(p)))
							}))
						c.Show(
							"so the cone reads the join",
							By(below, rescaled, coordinates.At(p)))
					})
			}))
		factors := arg.Have(
			"the base Δᵏ and the heights [0, 1] are spaces",
			"is_topology(subtopology(euclidean_topology(k + 1), euclidean_simplex(k))) ∧ "+
				"is_topology(subtopology(real_topology, ⟦&0, &1⟧))",
			By(
				topological_space.SubtopologyTopology,
				euclidean_topology.EuclideanTopology,
				real_topology.RealTopology))
		topology := arg.Have(
			"so is the cylinder",
			"is_topology(«cylinder»)",
			By(factors, product_topology.ProductTopology.At(base, heights)))
		points := arg.Have(
			"the points of the cylinder are the pairs of a point of Δᵏ and a height in [0, 1]",
			"⋃«cylinder» = set_cross(euclidean_simplex(k), ⟦&0, &1⟧)",
			Simp(
				Fwd(product_topology.ProductSpace),
				Fwd(SimplexSpace),
				Fwd(topological_space.SubtopologySpace),
				Fwd(real_topology.RealSpace),
				Fwd(set_algebra.InterUniv)),
			BySets())
		height := arg.Have(
			"the height is continuous",
			"continuous_map(«cylinder», real_topology, snd)",
			By(
				product_topology.SndContinuous.At(base, heights),
				continuous.IntoSubtopology.At(cylinder, line, second, unit)))
		mapF := arg.Have(
			"F is continuous into ℝⁿ",
			"continuous_map(subtopology(euclidean_topology(k + 1), euclidean_simplex(k)), "+
				"    euclidean_topology(n), "+
				"    F)",
			By(continuity, continuous.IntoSubtopology.At(base, space, F, C)))
		landsF := arg.Have(
			"F takes Δᵏ into C",
			"∀s:(num → real). s ∈ euclidean_simplex(k) ⇒ F(s) ∈ C",
			BySets(
				continuous.MapsInto.Read(continuity),
				SimplexSpace.At(k),
				topological_space.SubtopologySpace.At(space, C)))
		afterBase := arg.Have(
			"so F at the base point is continuous on the cylinder",
			"continuous_map(«cylinder», euclidean_topology(n), λp:prod(num → real, real). F(fst(p)))",
			By(
				mapF,
				product_topology.FstContinuous.At(base, heights),
				continuous.Compose.At(cylinder, base, arg.TermAs[Fun[pair, point]]("fst"), space, F),
				functions.ComposeApply))
		apexInSpace := arg.Have(
			"a is a point of ℝⁿ",
			"a ∈ ⋃euclidean_topology(n)",
			BySets(apex, inSpace))
		joinContinuous := arg.Have(
			"the join is continuous into ℝⁿ, a combination with continuous weights",
			"continuous_map(«cylinder», "+
				"    euclidean_topology(n), "+
				"    λp:prod(num → real, real). snd(p) • a + (&1 - snd(p)) • F(fst(p)))",
			By(
				topology,
				apexInSpace,
				afterBase,
				height,
				At(
					euclidean_topology.CombinationContinuous,
					n,
					cylinder,
					second,
					arg.TermAs[Fun[pair, Real]]("λp:prod(num → real, real). &1 - snd(p)"),
					arg.TermAs[Fun[pair, point]]("λp:prod(num → real, real). a"),
					arg.TermAs[Fun[pair, point]]("λp:prod(num → real, real). F(fst(p))")),
				continuous.Constant.At(cylinder, space, a),
				real_valued.ContinuousRealSub.At(
					cylinder, arg.TermAs[Fun[pair, Real]]("λp:prod(num → real, real). &1"), second),
				real_valued.ContinuousRealConstant.At(cylinder, arg.TermAs[Real]("&1"))))
		joinLands := arg.Have(
			"the join of a with a point of F(Δᵏ) lies in the convex set C",
			Statement{
				Binders:    "∀p:prod(num → real, real).",
				Hypotheses: []string{"p ∈ set_cross(euclidean_simplex(k), ⟦&0, &1⟧)"},
				Conclusion: "snd(p) • a + (&1 - snd(p)) • F(fst(p)) ∈ C",
			},
			Derive(func(b *Argument) {
				b.FixAs[pair]("p")
				inCylinder := b.Simplified(
					b.Assume(),
					Fwd(set_product.InCrossProjections),
					Fwd(real_topology.ClosedIntervalMembership))
				b.Show(
					"weights λ and 1 − λ in [0, 1] total 1",
					ByArith(convexity, apex, inCylinder, landsF.At(b.TermAs[point]("fst(p)")), convex.ConvexDef))
			}))
		joinIntoC := arg.Have(
			"so the join is continuous into C",
			"continuous_map(«cylinder», "+
				"    subtopology(euclidean_topology(n), C), "+
				"    λp:prod(num → real, real). snd(p) • a + (&1 - snd(p)) • F(fst(p)))",
			By(joinLands, points, joinContinuous, continuous.IntoSubtopology.At(cylinder, space, join, C)))
		onCylinder := arg.Have(
			"on the cylinder the join is the cone after the squash",
			Statement{
				Binders:    "∀p:prod(num → real, real).",
				Hypotheses: []string{"p ∈ ⋃«cylinder»"},
				Conclusion: "snd(p) • a + (&1 - snd(p)) • F(fst(p)) = («cone»(a, F) ∘ «squash»)(p)",
			},
			By(agree, functions.ComposeApply))
		coneSquash := arg.TermAs[Fun[pair, point]]("«cone»(a, F) ∘ «squash»")
		pulled := arg.Have(
			"so the cone after the squash is continuous",
			"continuous_map(«cylinder», subtopology(euclidean_topology(n), C), «cone»(a, F) ∘ «squash»)",
			By(onCylinder, joinIntoC, continuous.Eq.At(cylinder, target, join, coneSquash)))
		arg.Show(
			"a map out of the target of a quotient map is continuous when it is after the quotient map",
			By(
				pulled,
				At(SimplexSquashQuotient, k),
				continuous.QuotientUniversal.At(
					cylinder,
					simplex,
					squash,
					target,
					arg.TermAs[Fun[point, point]]("«cone»(a, F)"))))
	}),
})}
