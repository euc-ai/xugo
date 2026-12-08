// paths.go — straight segments and path-connected neighbourhoods in ℝⁿ,
// and the path components of an open set of ℝⁿ.

package euclidean_topology

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/real/real_ring"
	"github.com/euc-ai/xugo/library/proofs/real/real_topology"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/topology/connected"
	"github.com/euc-ai/xugo/library/proofs/topology/continuous"
	"github.com/euc-ai/xugo/library/proofs/topology/path_connected"
	"github.com/euc-ai/xugo/library/proofs/topology/real_valued"
	"github.com/euc-ai/xugo/library/proofs/topology/topological_space"
	"github.com/euc-ai/xugo/library/proofs/vector/euclidean"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_space"
	"github.com/euc-ai/xugo/library/registry"
)

// SegmentPath — the straight segment from x to y is a path in ℝⁿ.
var SegmentPath = segmentPathThm{family.Add(registry.ProofEntry{
	Name: "SegmentPath",
	Key:  "prop_290a71b490450a35",
	Build: family.Theorem(Statement{
		Binders: "∀n:num. ∀x y:(num → real).",
		Hypotheses: []string{
			"vec⟨n⟩(x)",
			"vec⟨n⟩(y)",
		},
		Conclusion: "path_in(euclidean_topology(n), «segment»(x, y)) ∧ " +
			"«segment»(x, y, &0) = x ∧ " +
			"«segment»(x, y, &1) = y",
	}, func(a *Argument, n *Expr[Nat], x, y *Expr[Fun[Nat, Real]], vectorX, vectorY Fact) {
		unit := a.TermAs[Set[Set[Real]]]("«I»")
		line := a.TermAs[Set[Set[Real]]]("real_topology")
		time := a.TermAs[Fun[Real, Real]]("λt:real. t")
		direction := a.TermAs[Fun[Nat, Real]]("y - x")
		a.Do(SplitConj(
			Case(
				"the segment is continuous and starts at x",
				SplitConj(
					Case(
						"each coordinate is affine in the time",
						Unfold(path_connected.PathInDef),
						Derive(func(b *Argument) {
							topology := b.Have(
								"the time interval has the subspace topology of the line",
								"is_topology(«I»)",
								By(topological_space.SubtopologyTopology.Read(real_topology.RealTopology)))
							vectors := b.Have(
								"the segment takes values in the vector space",
								"∀t:real. vec⟨n⟩(«segment»(x, y, t))",
								Derive(func(c *Argument) {
									t := c.FixAs[Real]("t")
									c.Show(
										"the difference, its scalar multiple, and the sum are vectors",
										By(
											vectorX,
											vectorY,
											At(vec_space.VecSub.Read(real_ring.CommRing), n, y, x),
											At(vec_space.VecSmul.Read(real_ring.CommRing), n, t, direction),
											At(vec_space.VecAdd.Read(real_ring.CommRing), n, x,
												c.TermAs[Fun[Nat, Real]]("t • (y - x)"))))
								}))
							clock := b.Have(
								"the time coordinate is the restriction of the identity on the line",
								"continuous_map(«I», real_topology, λt:real. t)",
								By(
									continuous.FromSubtopology.At(line, line, time, b.TermAs[Set[Real]]("⟦&0, &1⟧")),
									continuous.Identity.At(line),
									functions.IdentityApply))
							coordinates := b.Have(
								"each coordinate is a constant plus a constant times the time",
								"∀i:num. continuous_map(«I», real_topology, λt:real. «segment»(x, y, t)(i))",
								Derive(func(c *Argument) {
									c.FixAs[Nat]("i")
									c.Show(
										"continuity is preserved by multiplication and addition",
										Simp(Fwd(vec_space.VecAddDef), Fwd(vec_space.VecScalarMulDef)),
										By(
											topology,
											clock,
											real_valued.ContinuousRealAdd.At(unit,
												c.TermAs[Fun[Real, Real]]("λt:real. x(i)"),
												c.TermAs[Fun[Real, Real]]("λt:real. t * (y - x)(i)")),
											real_valued.ContinuousRealMul.At(unit, time,
												c.TermAs[Fun[Real, Real]]("λt:real. (y - x)(i)")),
											continuous.Constant,
											real_topology.RealSpace,
											set_basic.InUniv))
								}))
							b.Show(
								"continuity of the coordinates gives continuity into ℝⁿ",
								By(
									topology,
									coordinates,
									vectors,
									ContinuousIffCoordinates.At(n, unit, b.TermAs[Fun2[Real, Nat, Real]]("«segment»(x, y)"))))
						})),
					Case(
						"at time zero the displacement is zero",
						Simp(Fwd(vec_space.ZeroSmul.Read(real_ring.CommRing))),
						Simp(Fwd(vec_space.VecAddDef), Fwd(vec_space.VecZeroDef)),
						ByArith()),
				)),
			Case(
				"at time one adding the full displacement gives y",
				Simp(
					Fwd(vec_space.SmulOne.Read(real_ring.CommRing)),
					Fwd(vec_space.AddSubCancel.Read(real_ring.CommRing))),
				Refl()),
		))
	}),
})}

// OpenSubspaceLocallyPathConnected — an open subspace of ℝⁿ is locally
// path connected. Its open neighbourhoods contain open balls, and the
// straight segment between points of a ball stays inside it.
var OpenSubspaceLocallyPathConnected = openSubspaceLocallyPathConnectedThm{family.Add(registry.ProofEntry{
	Name: "OpenSubspaceLocallyPathConnected",
	Key:  "prop_21b97dd128aa93f2",
	Build: family.Sections(Statement{
		Binders:    "∀n:num. ∀u:set(num → real).",
		Hypotheses: []string{"u ∈ euclidean_topology(n)"},
		Conclusion: "locally_path_connected_space(«U»)",
		Abbrev: Abbrev{
			{Name: "U", Text: "subtopology(euclidean_topology(n), u)"},
			{Name: "ball", Text: "λc:(num → real). λr:real. {y:num → real | vec⟨n⟩(y) ∧ dist⟨n⟩(c, y) < r}"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		ballPathConnected := ctx.Lemma(Statement{
			Binders:    "∀n:num. ∀s:set(num → real). ∀c:(num → real). ∀r:real.",
			Hypotheses: []string{"«ball»(c, r) ⊆ s"},
			Conclusion: "path_connected_in(subtopology(euclidean_topology(n), s), «ball»(c, r))",
		}, func(
			a *Argument,
			n *Expr[Nat],
			s *Expr[Set[Fun[Nat, Real]]],
			c *Expr[Fun[Nat, Real]],
			r *Expr[Real],
			ballInside Fact,
		) {
			space := a.TermAs[Set[Set[Fun[Nat, Real]]]]("euclidean_topology(n)")
			unit := a.TermAs[Set[Set[Real]]]("«I»")
			a.Do(Unfold(path_connected.PathConnectedInDef), SplitConj(
				Case(
					"the ball lies in both the ambient carrier and the subset",
					BySets(ballInside, topological_space.SubtopologySpace.At(space, s), EuclideanSpace.At(n))),
				Case(
					"any two points of the ball are joined by their straight segment",
					Derive(func(b *Argument) {
						x := b.FixAs[Fun[Nat, Real]]("x")
						y := b.FixAs[Fun[Nat, Real]]("y")
						endpoints := b.Assume()
						path := b.TermAs[Fun2[Real, Nat, Real]]("«segment»(x, y)")
						b.Take(path)
						bounds := b.Have(
							"the endpoints are vectors whose distances from the centre are below the radius",
							"vec⟨n⟩(x) ∧ vec⟨n⟩(y) ∧ dist⟨n⟩(c, x) < r ∧ dist⟨n⟩(c, y) < r",
							BySets(endpoints))
						inside := b.Have(
							"every point of the segment lies in the ball",
							"∀t:real. t ∈ ⋃«I» ⇒ «segment»(x, y, t) ∈ «ball»(c, r)",
							Derive(func(d *Argument) {
								t := d.FixAs[Real]("t")
								inInterval := d.Assume()
								point := d.TermAs[Fun[Nat, Real]]("«segment»(x, y, t)")
								distances := d.Have(
									"write the three distances as norms of displacements from the centre",
									"dist⟨n⟩(c, x) = ‖x - c‖_n ∧ "+
										"dist⟨n⟩(c, y) = ‖y - c‖_n ∧ "+
										"dist⟨n⟩(c, «segment»(x, y, t)) = ‖«segment»(x, y, t) - c‖_n",
									By(
										At(euclidean.DistSym, n, c, x),
										At(euclidean.DistSym, n, c, y),
										At(euclidean.DistSym, n, c, point),
										At(euclidean.VecDistDef, n, x, c),
										At(euclidean.VecDistDef, n, y, c),
										At(euclidean.VecDistDef, n, point, c)))
								near := d.Have(
									"the norm estimate for a segment keeps this vector within the radius",
									"vec⟨n⟩(«segment»(x, y, t)) ∧ dist⟨n⟩(c, «segment»(x, y, t)) < r",
									By(
										inInterval,
										distances,
										bounds,
										At(vec_space.VecAdd.Read(real_ring.CommRing), n, x, d.TermAs[Fun[Nat, Real]]("t • (y - x)")),
										At(vec_space.VecSmul.Read(real_ring.CommRing), n, t, d.TermAs[Fun[Nat, Real]]("y - x")),
										At(vec_space.VecSub.Read(real_ring.CommRing), n, y, x),
										path_connected.UnitIntervalPoints.At(t),
										At(euclidean.SegmentInBall, n, c, x, y, r, t)))
								d.Show(
									"hence it is a point of the ball",
									BySets(near))
							}))
						joins := b.Have(
							"the straight segment is an ambient path with the required endpoints",
							"path_in(euclidean_topology(n), «segment»(x, y)) ∧ "+
								"«segment»(x, y, &0) = x ∧ "+
								"«segment»(x, y, &1) = y",
							By(bounds, At(SegmentPath, n, x, y)))
						values := b.Have(
							"the segment's values lie in the surrounding subset",
							"∀t:real. t ∈ ⋃«I» ⇒ «segment»(x, y, t) ∈ s",
							BySets(inside, ballInside))
						image := b.Have(
							"the path image is contained in the ball",
							"image(«segment»(x, y), ⟦&0, &1⟧) ⊆ «ball»(c, r)",
							BySets(
								inside,
								real_topology.RealSpace,
								topological_space.SubtopologySpace.At(
									b.TermAs[Set[Set[Real]]]("real_topology"), b.TermAs[Set[Real]]("⟦&0, &1⟧"))))
						inSubspace := b.Have(
							"the ambient path is continuous into the subspace containing its values",
							"path_in(subtopology(euclidean_topology(n), s), «segment»(x, y))",
							By(values, joins, path_connected.PathInDef, continuous.IntoSubtopology.At(unit, space, path, s)))
						b.Show(
							"the path in the subspace stays in the ball and joins x to y",
							By(inSubspace, image, joins))
					})),
			))
		})
		return ctx.Theorem(headline, func(
			a *Argument,
			n *Expr[Nat],
			u *Expr[Set[Fun[Nat, Real]]],
			openU Fact,
		) {
			a.Do(Unfold(path_connected.LocallyPathConnectedSpaceDef))
			v := a.FixAs[Set[Fun[Nat, Real]]]("v")
			x := a.FixAs[Fun[Nat, Real]]("x")
			neighbourhood := a.Assume()
			space := a.TermAs[Set[Set[Fun[Nat, Real]]]]("euclidean_topology(n)")
			ambient := a.Have(
				"the neighbourhood is ambient open and lies in the subspace",
				"v ∈ euclidean_topology(n) ∧ v ⊆ u",
				By(
					openU,
					neighbourhood,
					EuclideanTopology.At(n),
					topological_space.OpenInOpenSubtopology.At(space, u, v)))
			around := a.Have(
				"an ambient open neighbourhood of x contains an open ball centred at x",
				"vec⟨n⟩(x) ∧ (∃r:real. &0 < r ∧ (∀y:(num → real). vec⟨n⟩(y) ∧ dist⟨n⟩(x, y) < r ⇒ y ∈ v))",
				By(ambient, neighbourhood, OpenIff.At(n, v)))
			parts := a.Conjuncts(
				around,
				"the centre is an n-vector",
				"a positive radius serves")
			r, radius := a.UnpackAs[Real](parts[1], "r")
			ball := a.TermAs[Set[Fun[Nat, Real]]]("«ball»(x, r)")
			a.Take(ball)
			inside := a.Have(
				"the ball lies in the neighbourhood",
				"«ball»(x, r) ⊆ v",
				BySets(radius))
			inU := a.Have(
				"so it lies in the subspace",
				"«ball»(x, r) ⊆ u",
				BySets(inside, ambient))
			zero := a.Have(
				"the centre has distance zero from itself",
				"dist⟨n⟩(x, x) = &0",
				By(parts[0], At(euclidean.DistEqZero, n, x, x)))
			centre := a.Have(
				"the ball contains its centre",
				"x ∈ «ball»(x, r)",
				BySets(parts[0], radius, zero))
			a.Show(
				"the ball is open and path connected in the subspace and serves as the neighbourhood",
				By(
					openU,
					parts[0],
					centre,
					inside,
					inU,
					At(BallOpen, n, x, r),
					EuclideanTopology.At(n),
					topological_space.OpenInOpenSubtopology.At(space, u, ball),
					At(ballPathConnected, n, u, x, r)))
		})
	}),
})}

// OpenSubspacePathComponent — the path component of a point x of an open
// set u of ℝⁿ, taken in the subspace on u, is open in ℝⁿ, closed in the
// subspace, path-connected, inside u, and holds x. The subspace is locally
// path connected, so its path components are open in it and are its
// connected components, which are closed; an open set of an open subspace
// is open in ℝⁿ, and a part of u path-connected in the subspace is
// path-connected in ℝⁿ.
var OpenSubspacePathComponent = openSubspacePathComponentThm{family.Add(registry.ProofEntry{
	Name: "OpenSubspacePathComponent",
	Key:  "prop_df70bd07cf87bdba",
	Build: family.Theorem(Statement{
		Binders: "∀n:num. ∀u:set(num → real). ∀x:(num → real).",
		Hypotheses: []string{
			"u ∈ euclidean_topology(n)",
			"x ∈ u",
		},
		Conclusion: "«C» ∈ euclidean_topology(n) ∧ " +
			"closed_in(«U», «C») ∧ " +
			"path_connected_in(euclidean_topology(n), «C») ∧ " +
			"«C» ⊆ u ∧ " +
			"x ∈ «C»",
		Abbrev: Abbrev{
			{Name: "U", Text: "subtopology(euclidean_topology(n), u)"},
			{Name: "C", Text: "path_component(«U», x)"},
		},
	}, func(
		a *Argument,
		n *Expr[Nat],
		u *Expr[Set[Fun[Nat, Real]]],
		x *Expr[Fun[Nat, Real]],
		open, xIn Fact,
	) {
		space := a.TermAs[Set[Set[Fun[Nat, Real]]]]("euclidean_topology(n)")
		subspace := a.TermAs[Set[Set[Fun[Nat, Real]]]]("«U»")
		component := a.TermAs[Set[Fun[Nat, Real]]]("«C»")
		subspaceTopology := a.Have(
			"the subspace on u is a topology",
			"is_topology(«U»)",
			By(EuclideanTopology.At(n), topological_space.SubtopologyTopology.At(space, u)))
		locally := a.Have(
			"and it is locally path connected, u being open",
			"locally_path_connected_space(«U»)",
			By(open, OpenSubspaceLocallyPathConnected.At(n, u)))
		openInSpace := a.Have(
			"so the path component is open in the subspace, and an open "+
				"set of the subspace on the open u is open in ℝⁿ and lies in u",
			"«C» ∈ euclidean_topology(n) ∧ «C» ⊆ u",
			By(
				open,
				locally,
				path_connected.LocallyPathConnectedComponentOpen.Read(subspaceTopology).At(x),
				EuclideanTopology.At(n),
				topological_space.OpenInOpenSubtopology.At(space, u, component)))
		closed := a.Have(
			"the path component is the connected component of x in the subspace, which is closed there",
			"closed_in(«U», «C»)",
			By(
				Normalized,
				locally,
				path_connected.LocallyPathConnectedComponentsAgree.Read(subspaceTopology).At(x),
				connected.ComponentClosed.Read(subspaceTopology).At(x)))
		pathConnected := a.Have(
			"the path component is path-connected in the subspace, so in ℝⁿ, lying in u",
			"path_connected_in(euclidean_topology(n), «C»)",
			By(
				path_connected.PathComponentPathConnected.At(subspace, x),
				path_connected.PathConnectedInSubtopology.At(space, u, component),
				openInSpace))
		holds := a.Have(
			"x is a point of ℝⁿ in u, so a point of the subspace, and its path component holds it",
			"x ∈ «C»",
			BySets(
				xIn,
				open,
				OpenSubsetSpace.At(n, u),
				EuclideanSpace.At(n),
				topological_space.SubtopologySpace.At(space, u),
				path_connected.PathComponentSelfIff.At(subspace, x)))
		a.Show(
			"the path component has all five properties",
			By(openInSpace, closed, pathConnected, holds))
	}),
})}
