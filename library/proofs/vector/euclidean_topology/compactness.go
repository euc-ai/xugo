// compactness.go — the compact sets of ℝⁿ: a box ⟦a, b⟧ⁿ is compact, by
// induction on n, the box of ℝⁿ⁺¹ being the box of ℝⁿ times ⟦a, b⟧ with
// a coordinate appended; so a sequence of the unit cube, the box ⟦0, 1⟧ⁿ,
// has a subsequence converging in the cube, and a closed set within a
// bounded norm is compact (Heine–Borel), a closed ball among them; each
// coordinate, a continuous real function, takes a least and a greatest
// value on a non-empty compact set, and a real function continuous on a
// compact set is uniformly continuous there (Heine–Cantor); the norm is
// continuous, so the closed unit ball and the unit sphere, cut out by the
// norm, are closed, hence compact; and the sphere Sⁿ bounds the ball
// D^(n + 1), what lies inside it being the open unit ball.

package euclidean_topology

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/real/real_archimedean"
	"github.com/euc-ai/xugo/library/proofs/real/real_order_field"
	"github.com/euc-ai/xugo/library/proofs/real/real_order_ring"
	"github.com/euc-ai/xugo/library/proofs/real/real_sgn_abs"
	"github.com/euc-ai/xugo/library/proofs/real/real_topology"
	"github.com/euc-ai/xugo/library/proofs/real/tower/real_construction"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/proofs/sets/set_product"
	"github.com/euc-ai/xugo/library/proofs/topology/compact"
	"github.com/euc-ai/xugo/library/proofs/topology/complete_metric"
	"github.com/euc-ai/xugo/library/proofs/topology/continuous"
	"github.com/euc-ai/xugo/library/proofs/topology/metric_space"
	"github.com/euc-ai/xugo/library/proofs/topology/product_topology"
	"github.com/euc-ai/xugo/library/proofs/topology/real_valued"
	"github.com/euc-ai/xugo/library/proofs/topology/topological_space"
	"github.com/euc-ai/xugo/library/proofs/vector/euclidean"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_space"
	"github.com/euc-ai/xugo/library/registry"
	"github.com/euc-ai/xugo/prover/proof"
)

// BoxAppendCoordinate — the box ⟦a, b⟧ⁿ⁺¹ is the box ⟦a, b⟧ⁿ times ⟦a, b⟧
// with the second factor appended as the coordinate n. Appending t in
// ⟦a, b⟧ to a point x of the n-box gives an (n + 1)-vector whose
// coordinate n is t and whose others are x's. Conversely a point u of the
// (n + 1)-box is appended from u with its coordinate n cleared, a point
// of the n-box, and from u(n).
var BoxAppendCoordinate = boxAppendCoordinateThm{family.Add(registry.ProofEntry{
	Name: "BoxAppendCoordinate",
	Key:  "prop_34d9f070f0d9c1b1",
	Build: family.Theorem(Statement{
		Binders: "∀n:num. ∀a b:real.",
		Conclusion: "«box»(n + 1) = " +
			"image(λp:prod(num → real, real). «append»(fst(p), snd(p)), set_cross(«box»(n), ⟦a, b⟧))",
		Abbrev: Abbrev{
			{Name: "box", Text: "λm:num. {u:(num → real) | vec⟨m⟩(u) ∧ ∀i:num. i < m ⇒ a ≤ u(i) ∧ u(i) ≤ b}"},
		},
	},
		func(arg *Argument, n *Expr[Nat], a, b *Expr[Real]) {
			type point = Fun[Nat, Real]
			type pair = Prod[point, Real]
			appended := arg.Have(
				"appending a coordinate of ⟦a, b⟧ to a point of the n-box gives a point of the (n + 1)-box",
				Statement{
					Binders: "∀x:(num → real). ∀t:real.",
					Hypotheses: []string{
						"vec⟨n⟩(x)",
						"∀i:num. i < n ⇒ a ≤ x(i) ∧ x(i) ≤ b",
						"a ≤ t",
						"t ≤ b",
					},
					Conclusion: "vec⟨n + 1⟩(«append»(x, t)) ∧ " +
						"∀i:num. i < n + 1 ⇒ a ≤ «append»(x, t)(i) ∧ «append»(x, t)(i) ≤ b",
				},
				Derive(func(c *Argument) {
					x := c.VecFixAs[Real, DimN]("x")
					t := c.FixAs[Real]("t")
					parts := c.Conjuncts(
						c.Assume(),
						"x is an n-vector",
						"the coordinates of x lie in ⟦a, b⟧",
						"t is at least a",
						"and at most b")
					coordinates := c.Have(
						"its coordinate n is t and its others are those of x",
						"∀i:num. i < n + 1 ⇒ a ≤ «append»(x, t)(i) ∧ «append»(x, t)(i) ≤ b",
						Derive(func(d *Argument) {
							i := d.FixAs[Nat]("i")
							below := d.Assume()
							d.Cases(d.Term("i = n"))
							d.When(
								"the coordinate n is t",
								func(e *Argument, last Fact) {
									e.Show(
										"which lies in ⟦a, b⟧",
										By(last, parts[2], parts[3]))
								})
							d.Otherwise(
								"a coordinate below n is that of x",
								func(e *Argument, earlier Fact) {
									e.Show(
										"which lies in ⟦a, b⟧",
										ByArith(earlier, below, parts[1].At(i)))
								})
						}))
					c.Show(
						"and an n-vector with a coordinate appended is an (n + 1)-vector",
						By(coordinates, AppendCoordinateVec.At(proof.Inhabit(x, parts[0]), t)))
				}))
			into := arg.Have(
				"so the image lies in the (n + 1)-box",
				"image(λp:prod(num → real, real). «append»(fst(p), snd(p)), set_cross(«box»(n), ⟦a, b⟧)) ⊆ "+
					"«box»(n + 1)",
				Simp(Fwd(set_image.ImageSubsetIff)),
				Derive(func(c *Argument) {
					c.FixAs[pair]("p")
					c.Show(
						"the parts of a point of the product are a point of the n-box and a point of ⟦a, b⟧",
						By(
							appended.At(c.TermAs[point]("fst(p)"), c.TermAs[Real]("snd(p)")),
							set_product.InCrossProjections))
				}))
			onto := arg.Have(
				"every point of the (n + 1)-box is appended from a point of the n-box",
				"«box»(n + 1) ⊆ "+
					"image(λp:prod(num → real, real). «append»(fst(p), snd(p)), set_cross(«box»(n), ⟦a, b⟧))",
				Simp(Fwd(set_basic.SubsetDef)),
				Derive(func(c *Argument) {
					c.FixAs[point]("u")
					parts := c.Conjuncts(
						c.Assume(),
						"u is an (n + 1)-vector",
						"the coordinates of u lie in ⟦a, b⟧")
					bounds := c.Have(
						"clearing the coordinate n of u keeps its coordinates below n in ⟦a, b⟧",
						"∀i:num. i < n ⇒ a ≤ «append»(u, &0)(i) ∧ «append»(u, &0)(i) ≤ b",
						c.ForEach(func(i *Expr[Nat]) Action { return ByArith(parts[1].At(i)) }))
					cleared := c.Have(
						"and leaves an n-vector",
						"vec⟨n⟩(«append»(u, &0))",
						Unfold(vec_space.VecDef),
						Derive(func(d *Argument) {
							i := d.FixAs[Nat]("i")
							past := d.Assume()
							d.Cases(d.Term("i = n"))
							d.When(
								"the coordinate n is cleared",
								func(e *Argument, at Fact) {
									e.Show(
										"so it is zero",
										By(at))
								})
							d.Otherwise(
								"a coordinate past n is that of u",
								func(e *Argument, beyond Fact) {
									e.Show(
										"which is zero, u being an (n + 1)-vector",
										ByArith(beyond, past, parts[0].At(i)))
								})
						}))
					restored := c.Have(
						"appending u(n) to u with its coordinate n cleared gives u back",
						"«append»(«append»(u, &0), u(n)) = u",
						Funext(),
						Derive(func(d *Argument) {
							d.FixAs[Nat]("i")
							d.Cases(d.Term("i = n"))
							d.When(
								"the coordinate n is u(n) again",
								func(e *Argument, at Fact) {
									e.Show(
										"on both sides",
										By(Normalized, at))
								})
							d.Otherwise(
								"the others were never touched",
								func(e *Argument, off Fact) {
									e.Show(
										"on both sides",
										By(off))
								})
						}))
					c.Show(
						"so u is the image of u with its coordinate n cleared and of u(n)",
						Simp(Fwd(set_basic.InImage)),
						Witness(c.TermAs[pair]("(«append»(u, &0), u(n))")),
						Simp(Fwd(pairs.Fst), Fwd(pairs.Snd), Fwd(set_product.InCross)),
						ByArith(bounds, cleared, restored, parts[1].At(n)))
				}))
			arg.Show(
				"so the two sets are equal",
				By(onto, into, set_order.SubsetAntisym))
		}),
})}

// BoxCompact — a box ⟦a, b⟧ⁿ is compact in ℝⁿ, by induction on n. In ℝ⁰
// every point is the zero vector, so the box is finite. The box of ℝⁿ⁺¹
// is the box of ℝⁿ times ⟦a, b⟧ with the coordinate n appended; the
// product of the two is compact, the closed interval being compact on the
// line, and appending is continuous, so its image is compact.
var BoxCompact = boxCompactThm{family.Add(registry.ProofEntry{
	Name: "BoxCompact",
	Key:  "prop_a32b63f4da919b2e",
	Build: family.Theorem(Statement{
		Binders:    "∀n:num. ∀a b:real.",
		Conclusion: "compact_in(euclidean_topology(n), «box»(n))",
		Abbrev: Abbrev{
			{Name: "box", Text: "λm:num. {u:(num → real) | vec⟨m⟩(u) ∧ ∀i:num. i < m ⇒ a ≤ u(i) ∧ u(i) ≤ b}"},
		},
	},
		func(arg *Argument, n *Expr[Nat], a, b *Expr[Real]) {
			arg.Induct(n)
			arg.Base(
				"in ℝ⁰ every point is the zero vector, so the box is finite",
				func(c *Argument) {
					origin := c.Have(
						"a 0-vector is the zero vector",
						"«box»(0) ⊆ {vec_zero}",
						BySets(vec_space.VecDimZero))
					finite := c.Have(
						"so the box is finite",
						"finite(«box»(0))",
						By(origin, finite_set.FiniteSubset, finite_set.FiniteSing))
					inSpace := c.Have(
						"and it lies in ℝ⁰",
						"«box»(0) ⊆ ⋃euclidean_topology(0)",
						BySets(EuclideanSpace.At(c.TermAs[Nat]("0"))))
					c.Show(
						"a finite set of points of the space is compact",
						By(finite, inSpace, compact.FiniteCompact))
				})
			arg.Step(
				"the box of ℝⁿ⁺¹ is the image of the box of ℝⁿ times ⟦a, b⟧ under appending a coordinate",
				func(c *Argument, ih Fact) {
					cross := c.Have(
						"the box of ℝⁿ times ⟦a, b⟧ is compact in ℝⁿ × ℝ",
						"compact_in(product_topology(euclidean_topology(n), real_topology), set_cross(«box»(n), ⟦a, b⟧))",
						By(
							ih,
							product_topology.CompactProduct,
							EuclideanTopology.At(n),
							real_topology.RealTopology,
							real_topology.ClosedIntervalCompact.At(a, b)))
					image := c.Have(
						"and the box of ℝⁿ⁺¹ is its image under appending",
						"«box»(n + 1) = "+
							"image(λp:prod(num → real, real). «append»(fst(p), snd(p)), set_cross(«box»(n), ⟦a, b⟧))",
						Cite(BoxAppendCoordinate, n, a, b))
					c.Show(
						"with suc(n) written n + 1, the box of ℝⁿ⁺¹ is that image, compact as appending is continuous",
						Simp(Fwd(nat_arith.Add1)),
						image.Rw(),
						By(cross, continuous.ImageCompact, AppendCoordinateContinuous))
				})
		}),
})}

// CubeSubsequence — a sequence of the unit cube has a subsequence
// converging to a point of the cube. The cube is the box ⟦0, 1⟧ⁿ, which is
// compact, and the open sets of ℝⁿ are those of the metric space of the
// n-vectors under the distance, in which a compact set is sequentially
// compact.
var CubeSubsequence = cubeSubsequenceThm{family.Add(registry.ProofEntry{
	Name: "CubeSubsequence",
	Key:  "prop_f725bf33b11c89d6",
	Reading: "Only the bounds 0 and 1 on each coordinate are read, no continuity. " +
		"At n = 0 the cube is the zero vector and the identity reindexing serves.",
	Build: family.Theorem(Statement{
		Binders: "∀n:num. ∀x:(num → num → real).",
		Hypotheses: []string{
			"∀k:num. x(k) ∈ unit_cube(n)",
		},
		Conclusion: "∃σ:(num → num). ∃l:(num → real). " +
			"    (∀j:num. σ(j) < σ(j + 1)) ∧ " +
			"    l ∈ unit_cube(n) ∧ " +
			"    metric_converges_to({u:(num → real) | vec⟨n⟩(u)}, vec_dist⟨n⟩, x ∘ σ, l)",
	},
		func(a *Argument, n *Expr[Nat], x *Arrow2[Nat, Nat, Real], inCube Fact) {
			type point = Fun[Nat, Real]
			compact := a.Have(
				"the cube is the box ⟦0, 1⟧ⁿ, compact in ℝⁿ, the metric topology of the n-vectors",
				"compact_in(metric_topology({u:(num → real) | vec⟨n⟩(u)}, vec_dist⟨n⟩), unit_cube(n))",
				Unfold(UnitCubeDef),
				By(BoxCompact.At(n, a.TermAs[Real]("&0"), a.TermAs[Real]("&1")), EuclideanTopologyDef.At(n)))
			a.Show(
				"a compact set of the metric space of the n-vectors is sequentially compact",
				By(
					inCube,
					compact,
					euclidean.EuclideanMetric.At(n),
					complete_metric.CompactImpSequential.At(
						a.TermAs[Set[point]]("{u:(num → real) | vec⟨n⟩(u)}"),
						a.TermAs[Fun2[point, point, Real]]("vec_dist⟨n⟩"),
						a.TermAs[Set[point]]("unit_cube(n)"))))
		}),
})}

// HeineBorel — a closed set of ℝⁿ whose points have norm at most B is
// compact. A coordinate is at most the norm in size, so the set lies in
// the box ⟦−B, B⟧ⁿ, which is compact, and a closed set inside a compact
// set is compact.
var HeineBorel = heineBorelThm{family.Add(registry.ProofEntry{
	Name: "HeineBorel",
	Key:  "prop_18fcfe7499afbe15",
	Build: family.Theorem(Statement{
		Binders: "∀n:num. ∀k:set(num → real). ∀B:real.",
		Hypotheses: []string{
			"closed_in(euclidean_topology(n), k)",
			"∀x:(num → real). x ∈ k ⇒ ‖x‖_n ≤ B",
		},
		Conclusion: "compact_in(euclidean_topology(n), k)",
	},
		func(a *Argument, n *Expr[Nat], k *Expr[Set[Fun[Nat, Real]]], B *Expr[Real], closed, bounded Fact) {
			inBox := a.Have(
				"k lies in the box ⟦−B, B⟧ⁿ",
				"k ⊆ {u:(num → real) | vec⟨n⟩(u) ∧ ∀i:num. i < n ⇒ -B ≤ u(i) ∧ u(i) ≤ B}",
				Simp(Fwd(set_basic.SubsetDef)),
				Derive(func(b *Argument) {
					x := b.VecFixAs[Real, DimN]("x")
					xIn := b.Assume()
					vector := b.Have(
						"x, a point of a closed set of ℝⁿ, is an n-vector",
						"vec⟨n⟩(x)",
						BySets(closed, xIn, topological_space.ClosedInDef, EuclideanSpace.At(n)))
					coordinates := b.Have(
						"each coordinate of x is at most ‖x‖ ≤ B in size",
						"∀i:num. i < n ⇒ -B ≤ x(i) ∧ x(i) ≤ B",
						b.ForEach(func(i *Expr[Nat]) Action {
							return ByArith(xIn, bounded.At(x), euclidean.ComponentLeNorm.At(i, x))
						}))
					b.Show(
						"so x lies in the box",
						By(vector, coordinates))
				}))
			a.Show(
				"a closed set inside the compact box is compact",
				By(closed, inBox, BoxCompact.At(n, a.TermAs[Real]("-B"), B), compact.ClosedSubsetCompact))
		}),
})}

// CompactIffClosedBounded — the compact sets of ℝⁿ are its closed sets
// whose points have bounded norm: Heine–Borel and its converse. A closed
// set whose points have norm at most B is compact (HeineBorel).
// Conversely ℝⁿ is Hausdorff, so a compact set is closed; and the norm is
// continuous, so the norms of the points of a compact set form a compact
// set of reals, which is bounded.
var CompactIffClosedBounded = compactIffClosedBoundedThm{family.Add(registry.ProofEntry{
	Name: "CompactIffClosedBounded",
	Key:  "prop_cc8061bac059e611",
	Build: family.Theorem(
		"∀n:num. ∀k:set(num → real). "+
			"    compact_in(euclidean_topology(n), k) ⇔ "+
			"    closed_in(euclidean_topology(n), k) ∧ ∃B:real. ∀x:(num → real). x ∈ k ⇒ ‖x‖_n ≤ B",
		func(a *Argument, n *Expr[Nat], k *Expr[Set[Fun[Nat, Real]]]) {
			a.Iff()
			a.Forward(
				"a compact set of ℝⁿ is closed and bounded",
				func(b *Argument, isCompact Fact) {
					b.Do(SplitConj(
						Case(
							"k is closed, as a compact set of the Hausdorff space ℝⁿ",
							By(isCompact, compact.CompactClosed, EuclideanHausdorff.At(n), EuclideanTopology.At(n))),
						Case(
							"k is bounded, the norms of its points being a bounded set of reals",
							Derive(func(c *Argument) {
								norms := c.TermAs[Set[Real]]("image(λx:(num → real). ‖x‖_n, k)")
								normsCompact := c.Have(
									"the norm is continuous, so the norms of the points of k form a compact set of reals",
									"compact_in(real_topology, image(λx:(num → real). ‖x‖_n, k))",
									By(isCompact, continuous.ImageCompact, NormContinuous))
								B, bound := c.UnpackAs[Real](
									GroupPremises(normsCompact, real_topology.CompactBounded.At(norms)),
									"B")
								c.Take(B)
								c.Show(
									"the norm of a point of k is one of them, at most its absolute value, at most B",
									ByArith(bound, set_image.FunInImage))
							})),
					))
				})
			a.Backward(
				"a closed set whose points have norm at most some B is compact, by Heine–Borel",
				func(b *Argument, closedBounded Fact) {
					b.Show(
						"k is compact",
						By(closedBounded, HeineBorel))
				})
		}),
})}

// CompactCoordinateExtremes — on a non-empty compact set of ℝⁿ each
// coordinate takes a least and a greatest value: the coordinate is a
// continuous real function, and such a function attains its extremes on a
// non-empty compact set.
var CompactCoordinateExtremes = compactCoordinateExtremesThm{family.Add(registry.ProofEntry{
	Name: "CompactCoordinateExtremes",
	Key:  "prop_1367a5debf615a0a",
	Build: family.Theorem(Statement{
		Binders: "∀n i:num. ∀k:set(num → real).",
		Hypotheses: []string{
			"compact_in(euclidean_topology(n), k)",
			"k ≠ ∅",
		},
		Conclusion: "∃m M:(num → real). " +
			"    m ∈ k ∧ M ∈ k ∧ (∀x:(num → real). x ∈ k ⇒ m(i) ≤ x(i) ∧ x(i) ≤ M(i))",
	}, func(a *Argument, n, i *Expr[Nat], k *Expr[Set[Fun[Nat, Real]]], compact, nonempty Fact) {
		space := a.TermAs[Set[Set[Fun[Nat, Real]]]]("euclidean_topology(n)")
		coordinate := a.TermAs[Fun[Fun[Nat, Real], Real]]("λx:(num → real). x(i)")
		m, least := a.ObtainAs[Fun[Nat, Real]](
			"the i-th coordinate, a continuous real function, takes a least value on k, at some m",
			"∃m:(num → real). m ∈ k ∧ (∀x:(num → real). x ∈ k ⇒ m(i) ≤ x(i))",
			By(
				compact,
				nonempty,
				CoordinateContinuous.At(n, i),
				real_valued.ContinuousCompactMinimum.At(space, coordinate, k)),
			Named("m"))
		M, greatest := a.ObtainAs[Fun[Nat, Real]](
			"and a greatest value, at some M",
			"∃M:(num → real). M ∈ k ∧ (∀x:(num → real). x ∈ k ⇒ x(i) ≤ M(i))",
			By(
				compact,
				nonempty,
				CoordinateContinuous.At(n, i),
				real_valued.ContinuousCompactMaximum.At(space, coordinate, k)),
			Named("M"))
		a.Take(m)
		a.Take(M)
		a.Show(
			"every point of k has its i-th coordinate between those of m and M",
			By(least, greatest))
	}),
})}

// CompactUniformlyContinuous — Heine–Cantor in ℝⁿ: a real function
// continuous at every point of a compact set K is uniformly continuous on
// K. Continuity at each point of K passes to K as a subspace, and a function
// continuous on the compact subspace K is uniformly continuous there
// (CompactSubspaceUniformlyContinuous).
var CompactUniformlyContinuous = compactUniformlyContinuousThm{family.Add(registry.ProofEntry{
	Name: "CompactUniformlyContinuous",
	Key:  "prop_62c1a947121430c0",
	Build: family.Theorem(Statement{
		Binders: "∀n:num. ∀K:set(num → real). ∀f:((num → real) → real). ∀ε:real.",
		Hypotheses: []string{
			"compact_in(euclidean_topology(n), K)",
			"∀x:(num → real). x ∈ K ⇒ continuous_map_at(euclidean_topology(n), real_topology, f, x)",
			"&0 < ε",
		},
		Conclusion: "∃δ:real. " +
			"    &0 < δ ∧ ∀y z:(num → real). y ∈ K ∧ z ∈ K ∧ ‖y - z‖_n < δ ⇒ |f(y) - f(z)| < ε",
	},
		func(
			a *Argument,
			n *Expr[Nat],
			K *Expr[Set[Fun[Nat, Real]]],
			f *Arrow[Fun[Nat, Real], Real],
			ε *Expr[Real],
			compactK, continuousF, positive Fact,
		) {
			type point = Fun[Nat, Real]
			T := a.TermAs[Set[Set[point]]]("euclidean_topology(n)")
			line := a.TermAs[Set[Set[Real]]]("real_topology")
			subK := a.TermAs[Set[Set[point]]]("subtopology(euclidean_topology(n), K)")
			topology := a.Have(
				"K is a space",
				"is_topology(subtopology(euclidean_topology(n), K))",
				By(topological_space.SubtopologyTopology, EuclideanTopology.At(n)))
			pointwise := a.Have(
				"f is continuous at each point of K, read in K",
				Statement{
					Binders: "∀y:(num → real).",
					Hypotheses: []string{
						"y ∈ ⋃subtopology(euclidean_topology(n), K)",
					},
					Conclusion: "continuous_map_at(subtopology(euclidean_topology(n), K), real_topology, f, y)",
				},
				Derive(func(c *Argument) {
					y := c.FixAs[point]("y")
					inSub := c.Assume()
					inK := c.Have(
						"y is a point of K",
						"y ∈ K",
						BySets(inSub, topological_space.SubtopologySpace.At(T, K)))
					c.Show(
						"continuity at y in ℝⁿ passes to K",
						By(continuousF.At(y), inK, continuous.FromSubtopologyAt.At(T, line, f, K, y)))
				}))
			continuity := a.Have(
				"so f is continuous on K as a subspace",
				"continuous_map(subtopology(euclidean_topology(n), K), real_topology, f)",
				By(topology, pointwise, continuous.ContinuousIffAt.At(subK, line, f)))
			a.Show(
				"and so uniformly continuous on the compact K",
				By(compactK, continuity, positive, CompactSubspaceUniformlyContinuous.At(n, K, f, ε)))
		}),
})}

// CompactSubspaceUniformlyContinuous — a real function continuous on a compact
// set K of ℝⁿ, as a subspace, is uniformly continuous on K: K with the
// distance is a compact metric space whose topology is that of K in ℝⁿ, and
// Heine–Cantor applies there.
var CompactSubspaceUniformlyContinuous = compactSubspaceUniformlyContinuousThm{family.Add(registry.ProofEntry{
	Name: "CompactSubspaceUniformlyContinuous",
	Key:  "prop_89ecfbe1d436e7ec",
	Build: family.Theorem(Statement{
		Binders: "∀n:num. ∀K:set(num → real). ∀f:((num → real) → real). ∀ε:real.",
		Hypotheses: []string{
			"compact_in(euclidean_topology(n), K)",
			"continuous_map(subtopology(euclidean_topology(n), K), real_topology, f)",
			"&0 < ε",
		},
		Conclusion: "∃δ:real. " +
			"    &0 < δ ∧ ∀y z:(num → real). y ∈ K ∧ z ∈ K ∧ ‖y - z‖_n < δ ⇒ |f(y) - f(z)| < ε",
	}, func(
		a *Argument,
		n *Expr[Nat],
		K *Expr[Set[Fun[Nat, Real]]],
		f *Arrow[Fun[Nat, Real], Real],
		ε *Expr[Real],
		compactK, continuousF, positive Fact,
	) {
		type point = Fun[Nat, Real]
		T := a.TermAs[Set[Set[point]]]("euclidean_topology(n)")
		space := a.TermAs[Set[point]]("{u:num → real | vec⟨n⟩(u)}")
		distance := a.TermAs[Fun2[point, point, Real]]("vec_dist⟨n⟩")
		euclideanMetric := euclidean.EuclideanMetric.At(n)
		inSpace := a.Have(
			"K lies in ℝⁿ",
			"K ⊆ {u:num → real | vec⟨n⟩(u)}",
			By(compactK, compact.CompactInDef.At(T, K), EuclideanSpace.At(n)))
		metric := a.Have(
			"so the Euclidean distance restricts to a metric on K",
			"metric_space(K, vec_dist⟨n⟩)",
			By(inSpace, euclideanMetric, metric_space.SubMetricSpace.At(space, distance, K)))
		subspace := a.Have(
			"whose topology is that of K as a subspace of ℝⁿ",
			"metric_topology(K, vec_dist⟨n⟩) = subtopology(euclidean_topology(n), K)",
			By(
				inSpace,
				euclideanMetric,
				EuclideanTopologyDef.At(n),
				metric_space.MetricTopologySubspace.At(space, distance, K)))
		compactness := a.Have(
			"in which K is compact, as it is in ℝⁿ",
			"compact_in(metric_topology(K, vec_dist⟨n⟩), K)",
			subspace.Rw(),
			By(compactK, compact.CompactInOwnSubtopology.At(T, K)))
		continuity := a.Have(
			"and f is a continuous map from K to the line",
			"continuous_map(metric_topology(K, vec_dist⟨n⟩), metric_topology(𝕌, real_dist), f)",
			subspace.Rw(),
			Simp(Rev(real_topology.RealTopologyMetric)),
			By(continuousF))
		uniform := a.Have(
			"so f is uniformly continuous on K, by Heine–Cantor",
			"uniformly_continuous_map(K, vec_dist⟨n⟩, 𝕌, real_dist, f)",
			By(
				compactness,
				continuity,
				complete_metric.HeineCantor.Read(metric).At(
					a.TermAs[Set[Real]]("𝕌"),
					a.TermAs[Op[Real]]("real_dist"),
					f),
				real_topology.RealMetric))
		delta := a.Simplified(
			GroupPremises(positive, complete_metric.UniformlyContinuousDelta.Read(uniform).At(ε)),
			Fwd(euclidean.VecDistDef),
			Fwd(real_sgn_abs.RealDistDef))
		a.Show(
			"one δ serves every pair of points of K, the distances "+
				"being the norm and the modulus of the differences",
			By(delta))
	}),
})}

// NormContinuous — the norm is a continuous real function on ℝⁿ: each of
// two norms is at most the other plus the distance between the vectors
// (euclidean.NormLeAddDist), so two norms differ by at most that distance
// and δ = ε serves at every point.
var NormContinuous = normContinuousThm{family.Add(registry.ProofEntry{
	Name: "NormContinuous",
	Key:  "prop_9e7ebdbac8e85b27",
	Build: family.Theorem(
		"∀n:num. continuous_map(euclidean_topology(n), real_topology, λx:(num → real). ‖x‖_n)",
		func(a *Argument, n *Expr[Nat]) {
			gap := a.Have(
				"the norms of two vectors differ by at most their distance",
				"∀x y:(num → real). dist(‖x‖_n, ‖y‖_n) ≤ dist⟨n⟩(x, y)",
				Derive(func(b *Argument) {
					x := b.VecFixAs[Real, DimN]("x")
					y := b.VecFixAs[Real, DimN]("y")
					b.Show(
						"each norm is at most the other plus the distance",
						ByArith(
							euclidean.NormLeAddDist.At(x, y),
							euclidean.NormLeAddDist.At(y, x),
							euclidean.DistSym.At(x, y),
							real_sgn_abs.RealDistDef))
				}))
			near := a.Have(
				"within ε of x in ℝⁿ the norm is within ε of ‖x‖",
				Statement{
					Binders: "∀x:(num → real). ∀ε:real.",
					Hypotheses: []string{
						"vec⟨n⟩(x)",
						"&0 < ε",
					},
					Conclusion: "∃δ:real. " +
						"    &0 < δ ∧ (∀y:(num → real). vec⟨n⟩(y) ∧ dist⟨n⟩(x, y) < δ ⇒ dist(‖x‖_n, ‖y‖_n) < ε)",
				},
				Derive(func(b *Argument) {
					x := b.FixAs[Fun[Nat, Real]]("x")
					eps := b.FixAs[Real]("ε")
					given := b.Assume()
					b.Take(eps)
					b.Show(
						"δ = ε serves",
						ByArith(gap.At(x), given))
				}))
			a.Show(
				"which is continuity between the metric topologies of ℝⁿ and of the line",
				Simp(Fwd(EuclideanTopologyDef), Fwd(real_topology.RealTopologyMetric)),
				By(near, metric_space.ContinuousMapIff, real_topology.RealMetric, set_basic.InUniv))
		}),
})}

// BallCompact — the closed unit ball Dⁿ is compact. It is the set of
// points of ℝⁿ whose norm lies in ⟦0, 1⟧, the preimage of a closed
// interval under the continuous norm, so it is closed; and its points
// have norm at most 1.
var BallCompact = ballCompactThm{family.Add(registry.ProofEntry{
	Name: "BallCompact",
	Key:  "prop_c3be8bf720f3387a",
	Build: family.Theorem(
		"∀n:num. compact_in(euclidean_topology(n), euclidean_ball(n))",
		func(a *Argument, n *Expr[Nat]) {
			preimage := a.Have(
				"the ball is the set of points of ℝⁿ whose norm lies in ⟦0, 1⟧",
				"euclidean_ball(n) = preimage_on(⋃euclidean_topology(n), λx:(num → real). ‖x‖_n, ⟦&0, &1⟧)",
				BySets(EuclideanBallDef.At(n), EuclideanSpace.At(n), euclidean.NormNonneg))
			closed := a.Have(
				"so it is closed, the norm being continuous",
				"closed_in(euclidean_topology(n), euclidean_ball(n))",
				preimage.Rw(),
				By(
					NormContinuous,
					continuous.ClosedPreimage.At(
						a.TermAs[Set[Set[Fun[Nat, Real]]]]("euclidean_topology(n)"),
						a.TermAs[Set[Set[Real]]]("real_topology"),
						a.TermAs[Fun[Fun[Nat, Real], Real]]("λx:(num → real). ‖x‖_n")),
					real_topology.ClosedIntervalClosed.At(a.TermAs[Real]("&0"), a.TermAs[Real]("&1"))))
			a.Show(
				"and its points have norm at most 1",
				BySets(
					closed,
					HeineBorel.At(n, a.TermAs[Set[Fun[Nat, Real]]]("euclidean_ball(n)"), a.TermAs[Real]("&1")),
					EuclideanBallDef.At(n)))
		}),
})}

// ClosedBallCompact — a closed ball of ℝⁿ is compact: it is the closed ball
// of the Euclidean metric, so closed, and its points have norm at most ‖c‖ +
// r, so Heine–Borel applies.
var ClosedBallCompact = closedBallCompactThm{family.Add(registry.ProofEntry{
	Name: "ClosedBallCompact",
	Key:  "prop_fb4830dcb75e9ef",
	Build: family.Theorem(Statement{
		Binders: "∀n:num. ∀c:(num → real). ∀r:real.",
		Hypotheses: []string{
			"vec⟨n⟩(c)",
		},
		Conclusion: "compact_in(euclidean_topology(n), {y:num → real | vec⟨n⟩(y) ∧ ‖y - c‖_n ≤ r})",
	},
		func(a *Argument, n *Expr[Nat], c *Vec[Real, DimN], r *Expr[Real], centre Fact) {
			type point = Fun[Nat, Real]
			ball := a.TermAs[Set[point]]("{y:num → real | vec⟨n⟩(y) ∧ ‖y - c‖_n ≤ r}")
			bounded := a.Have(
				"its points have norm at most ‖c‖ + r",
				"∀x:(num → real). x ∈ {y:num → real | vec⟨n⟩(y) ∧ ‖y - c‖_n ≤ r} ⇒ ‖x‖_n ≤ ‖c‖_n + r",
				Derive(func(b *Argument) {
					x := b.VecFixAs[Real, DimN]("x")
					inBall := b.Assume()
					b.Show(
						"‖x‖ is at most ‖c‖ plus the distance from c to x, which is ‖x − c‖ ≤ r",
						ByArith(
							inBall,
							euclidean.NormLeAddDist.At(c, x),
							euclidean.DistSym.At(c, x),
							euclidean.VecDistDef.At(x, c)))
				}))
			isBall := a.Have(
				"the set is the closed ball of the metric about c",
				"{y:num → real | vec⟨n⟩(y) ∧ ‖y - c‖_n ≤ r} = "+
					"closed_ball({u:num → real | vec⟨n⟩(u)}, vec_dist⟨n⟩, c, r)",
				Unfold(metric_space.ClosedBallDef),
				BySets(euclidean.DistSym, euclidean.VecDistDef))
			closed := a.Have(
				"a closed ball is closed",
				"closed_in(euclidean_topology(n), {y:num → real | vec⟨n⟩(y) ∧ ‖y - c‖_n ≤ r})",
				isBall.Rw(),
				Unfold(EuclideanTopologyDef),
				By(
					centre,
					euclidean.EuclideanMetric.At(n),
					metric_space.ClosedBallClosed.At(
						a.TermAs[Set[point]]("{u:num → real | vec⟨n⟩(u)}"),
						a.TermAs[Fun2[point, point, Real]]("vec_dist⟨n⟩"),
						c,
						r)))
			a.Show(
				"a closed bounded set of ℝⁿ is compact",
				By(bounded, closed, HeineBorel.At(n, ball, a.TermAs[Real]("‖c‖_n + r"))))
		}),
})}

// SphereSubsetBall — the unit sphere Sⁿ lies in the closed unit ball
// D^(n + 1): a vector of norm 1 has norm at most 1.
var SphereSubsetBall = sphereSubsetBallThm{family.Add(registry.ProofEntry{
	Name: "SphereSubsetBall",
	Key:  "prop_a1af5ff4252e3ba2",
	Build: family.Theorem(
		"∀n:num. euclidean_sphere(n) ⊆ euclidean_ball(n + 1)",
		func(a *Argument, n *Expr[Nat]) {
			a.Show(
				"a vector of norm 1 has norm at most 1",
				BySets(
					EuclideanSphereDef.At(n),
					EuclideanBallDef.At(a.TermAs[Nat]("n + 1")),
					real_order_ring.LessEqRefl))
		}),
})}

// BallMinusSphere — what the closed unit ball D^(n + 1) holds besides the
// sphere Sⁿ is the open unit ball: a norm at most 1 and other than 1 is
// below 1.
var BallMinusSphere = ballMinusSphereThm{family.Add(registry.ProofEntry{
	Name: "BallMinusSphere",
	Key:  "prop_aca5225afe012f4a",
	Build: family.Theorem(
		"∀n:num. "+
			"    euclidean_ball(n + 1) ∖ euclidean_sphere(n) = "+
			"    {u:(num → real) | vec⟨n + 1⟩(u) ∧ ‖u‖_(n + 1) < &1}",
		func(a *Argument, n *Expr[Nat]) {
			a.Show(
				"a norm at most 1 and other than 1 is below 1",
				BySets(
					EuclideanBallDef.At(a.TermAs[Nat]("n + 1")),
					EuclideanSphereDef.At(n),
					real_order_ring.LessThanSplit))
		}),
})}

// SphereCompact — the unit sphere Sⁿ is compact. It is the set of points
// of ℝⁿ⁺¹ of norm exactly 1, the preimage of the closed interval ⟦1, 1⟧
// under the continuous norm, so it is closed; and it lies in the compact
// ball D^(n + 1).
var SphereCompact = sphereCompactThm{family.Add(registry.ProofEntry{
	Name: "SphereCompact",
	Key:  "prop_b0ccfd5b12f1308c",
	Build: family.Theorem(
		"∀n:num. compact_in(euclidean_topology(n + 1), euclidean_sphere(n))",
		func(a *Argument, n *Expr[Nat]) {
			preimage := a.Have(
				"the sphere is the set of points of ℝⁿ⁺¹ whose norm lies in ⟦1, 1⟧",
				"euclidean_sphere(n) = "+
					"preimage_on(⋃euclidean_topology(n + 1), λx:(num → real). ‖x‖_(n + 1), ⟦&1, &1⟧)",
				BySets(
					EuclideanSphereDef.At(n),
					EuclideanSpace.At(a.TermAs[Nat]("n + 1")),
					real_construction.LessEqAntisym))
			closed := a.Have(
				"so it is closed, the norm being continuous",
				"closed_in(euclidean_topology(n + 1), euclidean_sphere(n))",
				preimage.Rw(),
				By(
					NormContinuous,
					continuous.ClosedPreimage.At(
						a.TermAs[Set[Set[Fun[Nat, Real]]]]("euclidean_topology(n + 1)"),
						a.TermAs[Set[Set[Real]]]("real_topology"),
						a.TermAs[Fun[Fun[Nat, Real], Real]]("λx:(num → real). ‖x‖_(n + 1)")),
					real_topology.ClosedIntervalClosed.At(a.TermAs[Real]("&1"), a.TermAs[Real]("&1"))))
			a.Show(
				"a closed set inside the compact ball is compact",
				By(
					closed,
					SphereSubsetBall.At(n),
					BallCompact.At(a.TermAs[Nat]("n + 1")),
					compact.ClosedSubsetCompact))
		}),
})}

// CompactExhaustion — an open set of ℝⁿ is the union of an increasing
// sequence of compact sets, each inside the interior of the next. K(j)
// holds the points of norm at most j whose ball of radius 1/(j + 1) lies
// in U. It is closed: a point outside it either has norm above j, and so
// has every point near it, or has a point z off U within 1/(j + 1) of it,
// and so has every point near it. Being bounded too, it is compact. About
// a point of K(j) the ball of radius 1/(j + 1) − 1/(j + 2) lies in
// K(j + 1), by the triangle inequality. And a point of U lies in K(i + k)
// once its norm is at most i and the ball of radius 1/(k + 1) about it
// lies in U.
var CompactExhaustion = compactExhaustionThm{family.Add(registry.ProofEntry{
	Name: "CompactExhaustion",
	Key:  "prop_c71cc4c7051850e2",
	Build: family.Theorem(Statement{
		Binders: "∀n:num. ∀U:set(num → real).",
		Hypotheses: []string{
			"U ∈ euclidean_topology(n)",
		},
		Conclusion: "∃K:(num → set(num → real)). " +
			"    (∀j:num. " +
			"        compact_in(euclidean_topology(n), K(j)) ∧ " +
			"        K(j) ⊆ U ∧ " +
			"        K(j) ⊆ interior(euclidean_topology(n), K(j + 1))) ∧ " +
			"    ∀x:(num → real). x ∈ U ⇒ ∃j:num. x ∈ K(j)",
	},
		func(a *Argument, n *Expr[Nat], U *Expr[Set[Fun[Nat, Real]]], isOpen Fact) {
			K, kDef := a.LetAs[Fun[Nat, Set[Fun[Nat, Real]]]](
				"K",
				"λj:num. "+
					"    {x:num → real | "+
					"        vec⟨n⟩(x) ∧ "+
					"        ‖x‖_n ≤ &j ∧ "+
					"        ∀y:(num → real). vec⟨n⟩(y) ∧ dist⟨n⟩(x, y) < real_inv(&j + &1) ⇒ y ∈ U}")
			inK := a.Have(
				"x lies in K(j) when it is an n-vector of norm at most j whose ball of radius 1/(j + 1) lies in U",
				"∀j:num. ∀x:(num → real). "+
					"    x ∈ K(j) ⇔ "+
					"    vec⟨n⟩(x) ∧ "+
					"    ‖x‖_n ≤ &j ∧ "+
					"    ∀y:(num → real). vec⟨n⟩(y) ∧ dist⟨n⟩(x, y) < real_inv(&j + &1) ⇒ y ∈ U",
				BySets(kDef))
			radii := a.Have(
				"the radii 1/(j + 1) are positive, at most 1, and decrease",
				"∀j:num. "+
					"    &0 < real_inv(&j + &1) ∧ real_inv(&j + &1) ≤ &1 ∧ real_inv(&(j + 1) + &1) < real_inv(&j + &1)",
				Derive(func(b *Argument) {
					b.FixAs[Nat]("j")
					radius := b.TermAs[Real]("&j + &1")
					b.Show(
						"1 ≤ j + 1 < j + 2, and inversion reverses order",
						ByArith(
							real_order_field.InvPos.At(radius),
							real_order_field.InvAntitoneWeak.At(b.TermAs[Real]("&1"), radius),
							real_order_field.InvAntitone.At(radius, b.TermAs[Real]("&(j + 1) + &1"))))
				}))
			cover := a.Have(
				"every point of U lies in some K(j)",
				"∀x:(num → real). x ∈ U ⇒ ∃j:num. x ∈ K(j)",
				Derive(func(b *Argument) {
					b.FixAs[Fun[Nat, Real]]("x")
					inU := b.Assume()
					parts := b.Conjuncts(
						b.Have(
							"x is an n-vector about which a ball lies in U",
							"vec⟨n⟩(x) ∧ ∃r:real. &0 < r ∧ ∀y:(num → real). vec⟨n⟩(y) ∧ dist⟨n⟩(x, y) < r ⇒ y ∈ U",
							By(isOpen, inU, OpenIff.At(n, U))),
						"x is an n-vector",
						"a ball about x lies in U")
					_, ball := b.UnpackAs[Real](parts[1], "r")
					_, bounded := b.ObtainAs[Nat](
						"the norm of x is at most some i",
						"∃i:num. ‖x‖_n ≤ &i",
						By(real_archimedean.ExistsNumAbove))
					_, small := b.ObtainAs[Nat](
						"and 1/(k + 1) is below r for some k",
						"∃k:num. real_inv(&k + &1) < r",
						By(ball, real_archimedean.ExistsReciprocalBelow))
					b.Take(b.TermAs[Nat]("i + k"))
					shrink := b.Have(
						"the radius at i + k is at most the one at k",
						"real_inv(&(i + k) + &1) ≤ real_inv(&k + &1)",
						ByArith(
							real_order_field.InvAntitoneWeak.At(
								b.TermAs[Real]("&k + &1"),
								b.TermAs[Real]("&(i + k) + &1"))))
					within := b.Have(
						"so the ball of that radius about x lies in U",
						"∀y:(num → real). vec⟨n⟩(y) ∧ dist⟨n⟩(x, y) < real_inv(&(i + k) + &1) ⇒ y ∈ U",
						Derive(func(c *Argument) {
							c.FixAs[Fun[Nat, Real]]("y")
							near := c.Assume()
							closer := c.Have(
								"y is within r of x",
								"dist⟨n⟩(x, y) < r",
								ByArith(shrink, small, near))
							c.Show(
								"so y lies in U",
								By(closer, ball, near))
						}))
					normBound := b.Have(
						"and the norm of x is at most i + k",
						"‖x‖_n ≤ &(i + k)",
						ByArith(bounded))
					b.Show(
						"so x lies in K(i + k)",
						By(within, inK, normBound, parts[0]))
				}))
			levels := a.Have(
				"each K(j) is a compact subset of U inside the interior of K(j + 1)",
				"∀j:num. "+
					"    compact_in(euclidean_topology(n), K(j)) ∧ "+
					"    K(j) ⊆ U ∧ "+
					"    K(j) ⊆ interior(euclidean_topology(n), K(j + 1))",
				Derive(func(b *Argument) {
					j := b.FixAs[Nat]("j")
					centre := b.Have(
						"a point is at distance 0 from itself, within the radius 1/(j + 1)",
						"∀x:(num → real). dist⟨n⟩(x, x) < real_inv(&j + &1)",
						Derive(func(c *Argument) {
							x := c.VecFixAs[Real, DimN]("x")
							c.Show(
								"dist(x, x) = ‖x − x‖ = 0",
								ByArith(radii.At(j), euclidean.VecDistDef.At(x, x), euclidean.NormSubRefl.At(n, x)))
						}))
					insideU := b.Have(
						"K(j) lies in U, each of its points lying in its own ball",
						"K(j) ⊆ U",
						BySets(centre, inK))
					escapes := b.Have(
						"a point of ℝⁿ off K(j) has a ball about it off K(j)",
						Statement{
							Binders: "∀x:(num → real).",
							Hypotheses: []string{
								"vec⟨n⟩(x)",
								"x ∉ K(j)",
							},
							Conclusion: "∃r:real. &0 < r ∧ ∀y:(num → real). vec⟨n⟩(y) ∧ dist⟨n⟩(x, y) < r ⇒ y ∉ K(j)",
						},
						Derive(func(c *Argument) {
							x := c.VecFixAs[Real, DimN]("x")
							outside := c.Assume()
							c.Cases(c.Term("‖x‖_n ≤ &j"))
							c.When(
								"x has norm at most j, so some point z off U lies within 1/(j + 1) of x",
								func(d *Argument, small Fact) {
									_, far := d.ObtainAs[Fun[Nat, Real]](
										"some n-vector z within the radius of x lies off U",
										"∃z:(num → real). vec⟨n⟩(z) ∧ dist⟨n⟩(x, z) < real_inv(&j + &1) ∧ z ∉ U",
										By(inK.At(j, x), small, outside))
									z := d.VecAs[Real, DimN]("z")
									d.Take(d.TermAs[Real]("real_inv(&j + &1) - dist⟨n⟩(x, z)"))
									positive := d.Have(
										"the radius 1/(j + 1) − dist(x, z) is positive",
										"&0 < real_inv(&j + &1) - dist⟨n⟩(x, z)",
										ByArith(far))
									away := d.Have(
										"z lies within 1/(j + 1) of every point within that radius of x",
										"∀y:(num → real). vec⟨n⟩(y) ∧ dist⟨n⟩(x, y) < real_inv(&j + &1) - dist⟨n⟩(x, z) ⇒ y ∉ K(j)",
										Derive(func(e *Argument) {
											y := e.VecFixAs[Real, DimN]("y")
											near := e.Assume()
											closer := e.Have(
												"dist(y, z) ≤ dist(y, x) + dist(x, z)",
												"dist⟨n⟩(y, z) < real_inv(&j + &1)",
												ByArith(near, euclidean.DistTriangle.At(y, x, z), euclidean.DistSym.At(x, y)))
											e.Show(
												"so the ball of radius 1/(j + 1) about y leaves U, and y misses K(j)",
												By(inK.At(j, y), closer, far))
										}))
									d.Show(
										"so a ball about x misses K(j)",
										By(positive, away))
								})
							c.Otherwise(
								"x has norm above j, and so has every point within ‖x‖ − j of it",
								func(d *Argument, large Fact) {
									d.Take(d.TermAs[Real]("‖x‖_n - &j"))
									positive := d.Have(
										"the radius ‖x‖ − j is positive",
										"&0 < ‖x‖_n - &j",
										ByArith(large))
									away := d.Have(
										"no point within that radius of x has norm at most j",
										"∀y:(num → real). vec⟨n⟩(y) ∧ dist⟨n⟩(x, y) < ‖x‖_n - &j ⇒ y ∉ K(j)",
										Derive(func(e *Argument) {
											y := e.VecFixAs[Real, DimN]("y")
											near := e.Assume()
											escape := e.Have(
												"‖x‖ ≤ ‖y‖ + dist(y, x)",
												"¬(‖y‖_n ≤ &j)",
												ByArith(euclidean.NormLeAddDist.At(y, x), near, euclidean.DistSym.At(x, y), large))
											e.Show(
												"so y misses K(j)",
												By(escape, inK.At(j, y)))
										}))
									d.Show(
										"so a ball about x misses K(j)",
										By(positive, away))
								})
						}))
					complementOpen := b.Have(
						"so the n-vectors off K(j) form an open set",
						"⋃euclidean_topology(n) ∖ K(j) ∈ euclidean_topology(n)",
						Simp(Fwd(EuclideanSpace), Fwd(OpenIff)),
						BySets(escapes))
					closed := b.Have(
						"and K(j), a set of n-vectors, is closed",
						"closed_in(euclidean_topology(n), K(j))",
						Simp(Fwd(topological_space.ClosedInDef)),
						BySets(inK.At(j), EuclideanSpace.At(n), complementOpen))
					compactLevel := b.Have(
						"K(j) is closed and its points have norm at most j, so it is compact",
						"compact_in(euclidean_topology(n), K(j))",
						By(
							inK.At(j),
							closed,
							HeineBorel.At(n, b.TermAs[Set[Fun[Nat, Real]]]("K(j)"), b.TermAs[Real]("&j"))))
					interiorLevel := b.Have(
						"about each point of K(j) an open ball lies in K(j + 1)",
						"K(j) ⊆ interior(euclidean_topology(n), K(j + 1))",
						Simp(Fwd(set_basic.SubsetDef)),
						Derive(func(c *Argument) {
							x := c.VecFixAs[Real, DimN]("x")
							inKj := c.Assume()
							member := c.Conjuncts(
								c.Have(
									"x is an n-vector of norm at most j whose ball of radius 1/(j + 1) lies in U",
									"vec⟨n⟩(x) ∧ ‖x‖_n ≤ &j ∧ ∀y:(num → real). vec⟨n⟩(y) ∧ dist⟨n⟩(x, y) < real_inv(&j + &1) ⇒ y ∈ U",
									By(inK.At(j, x), inKj)),
								"x is an n-vector",
								"of norm at most j",
								"whose ball of radius 1/(j + 1) lies in U")
							ball := c.Have(
								"the ball of radius 1/(j + 1) − 1/(j + 2) about x lies in K(j + 1)",
								Statement{
									Binders: "∀y:(num → real).",
									Hypotheses: []string{
										"vec⟨n⟩(y)",
										"dist⟨n⟩(x, y) < real_inv(&j + &1) - real_inv(&(j + 1) + &1)",
									},
									Conclusion: "y ∈ K(j + 1)",
								},
								Derive(func(d *Argument) {
									y := d.VecFixAs[Real, DimN]("y")
									near := d.Assume()
									normY := d.Have(
										"‖y‖ ≤ ‖x‖ + dist(x, y) ≤ j + 1",
										"‖y‖_n ≤ &(j + 1)",
										ByArith(euclidean.NormLeAddDist.At(x, y), radii.At(j), member[1], near))
									ballY := d.Have(
										"the ball of radius 1/(j + 2) about y lies in the ball of radius 1/(j + 1) about x",
										"∀z:(num → real). vec⟨n⟩(z) ∧ dist⟨n⟩(y, z) < real_inv(&(j + 1) + &1) ⇒ z ∈ U",
										Derive(func(e *Argument) {
											z := e.VecFixAs[Real, DimN]("z")
											nearZ := e.Assume()
											closer := e.Have(
												"dist(x, z) ≤ dist(x, y) + dist(y, z)",
												"dist⟨n⟩(x, z) < real_inv(&j + &1)",
												ByArith(near, nearZ, euclidean.DistTriangle.At(x, y, z)))
											e.Show(
												"so z lies in U",
												By(member[2], closer, nearZ))
										}))
									d.Show(
										"so y lies in K(j + 1)",
										By(ballY, inK, normY, near))
								}))
							centred := c.Have(
								"x is the centre of that ball",
								"vec⟨n⟩(x) ∧ dist⟨n⟩(x, x) < real_inv(&j + &1) - real_inv(&(j + 1) + &1)",
								ByArith(member[0], radii.At(j), euclidean.VecDistDef.At(x, x), euclidean.NormSubRefl.At(n, x)))
							c.Show(
								"an open ball about x inside K(j + 1) puts x in its interior",
								BySets(
									ball,
									centred,
									BallOpen.At(
										proof.Inhabit(x, member[0]),
										c.TermAs[Real]("real_inv(&j + &1) - real_inv(&(j + 1) + &1)")),
									topological_space.InteriorPointwise.At(
										c.TermAs[Set[Set[Fun[Nat, Real]]]]("euclidean_topology(n)"),
										c.TermAs[Set[Fun[Nat, Real]]]("K(j + 1)"),
										x)))
						}))
					b.Show(
						"K(j) is compact, inside U and inside the interior of K(j + 1)",
						By(compactLevel, insideU, interiorLevel))
				}))
			a.Take(K)
			a.Show(
				"K is an exhaustion of U by compact sets",
				By(levels, cover))
		}),
})}
