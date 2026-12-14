// Manifolds are locally compact, and every open set has a compact exhaustion.
// Inside an open set the interior of a subset taken in the subspace is its
// interior in the space, so an exhaustion of the open subspace is one in the
// manifold.

package smooth_manifold

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/proofs/topology/compact"
	"github.com/euc-ai/xugo/library/proofs/topology/continuous"
	"github.com/euc-ai/xugo/library/proofs/topology/countability"
	"github.com/euc-ai/xugo/library/proofs/topology/topological_space"
	"github.com/euc-ai/xugo/library/proofs/vector/euclidean_topology"
	"github.com/euc-ai/xugo/library/registry"
)

// SmoothManifoldLocallyCompact — a smooth manifold is locally compact. A point
// x lies in a compatible chart c. The chart's coordinate image is open in ℝⁿ,
// so the coordinates of x have an open neighbourhood W inside a compact set C
// inside that image (a compact exhaustion of the image supplies both). The
// chart's inverse is a homeomorphism of the image onto the chart domain, so it
// carries C to a compact set of M; that set holds the chart points whose
// coordinates lie in W, an open set of M around x, since the inverse returns
// each chart point from its coordinates.
var SmoothManifoldLocallyCompact = smoothManifoldLocallyCompactThm{family.Add(registry.ProofEntry{
	Name: "SmoothManifoldLocallyCompact",
	Key:  "prop_2d736983fe1f11c0",
	Build: SmoothManifoldOn.Law("locally_compact_space(M.topology)",
		func(a *Argument, manifold Fact) {
			M := a.TermAs[ManifoldOps[A]]("M")
			dim := a.TermAs[Nat]("M.dim")
			T := a.TermAs[Set[Set[A]]]("M.topology")
			euclidean := a.TermAs[Set[Set[Fun[Nat, Real]]]]("euclidean_topology(M.dim)")
			a.Do(Unfold(compact.LocallyCompactSpaceDef))
			x := a.FixAs[A]("x")
			inSpace := a.Assume()
			c, around := a.ObtainAs[Prod[Set[A], Fun2[A, Nat, Real]]](
				"a chart c compatible with M holds x",
				"∃c:prod(set(A), A → num → real). compatible_chart(M, c) ∧ x ∈ fst(c)",
				By(manifold, inSpace, SmoothManifoldAtlas, CompatibleChartAround.At(M, x)),
				Named("c"))
			atX := a.Conjuncts(
				around,
				"c is compatible with M",
				"x lies in its domain")
			domain := a.TermAs[Set[A]]("fst(c)")
			chartImage := a.TermAs[Set[Fun[Nat, Real]]]("«chart image»(c)")
			chart := a.Have(
				"c is a chart of M",
				"manifold_chart⟨M.dim⟩(M.topology, c)",
				By(atX[0], CompatibleChartIsChart))
			properties := a.Conjuncts(
				a.Unfolded(chart, ChartDef),
				"M.topology is a topology",
				"the chart domain is open",
				"the chart image is Euclidean open",
				"the chart is a homeomorphism of its domain onto its image")
			W, C, nearX := a.Obtain2As[Set[Fun[Nat, Real]], Set[Fun[Nat, Real]]](
				"the coordinates of x have an open neighbourhood W inside a compact set C inside the chart image",
				"∃W C:set(num → real). "+
					"    W ∈ euclidean_topology(M.dim) ∧ "+
					"    compact_in(euclidean_topology(M.dim), C) ∧ "+
					"    snd(c, x) ∈ W ∧ "+
					"    W ⊆ C ∧ "+
					"    C ⊆ «chart image»(c)",
				Derive(func(b *Argument) {
					_, exhaustion := b.UnpackAs[Fun[Nat, Set[Fun[Nat, Real]]]](
						GroupPremises(properties[2], euclidean_topology.CompactExhaustion.At(dim, chartImage)),
						"K")
					steps := b.Conjuncts(
						exhaustion,
						"each K(j) is compact, inside the chart image and inside the interior of K(j + 1)",
						"the K(j) cover the chart image")
					j, inStep := b.ObtainAs[Nat](
						"the coordinates of x lie in some K(j)",
						"∃j:num. snd(c, x) ∈ K(j)",
						By(
							steps[1].At(b.TermAs[Fun[Nat, Real]]("snd(c, x)")),
							atX[1],
							set_image.FunInImage.At(b.TermAs[Fun2[A, Nat, Real]]("snd(c)"), domain, x)),
						Named("j"))
					next := b.TermAs[Set[Fun[Nat, Real]]]("K(j + 1)")
					b.Take(b.TermAs[Set[Fun[Nat, Real]]]("interior(euclidean_topology(M.dim), K(j + 1))"))
					b.Take(next)
					b.Show(
						"the interior of K(j + 1) is open and holds K(j); it lies "+
							"in K(j + 1), which is compact and inside the chart image",
						BySets(
							steps[0].At(j),
							steps[0].At(b.TermAs[Nat]("j + 1")),
							inStep,
							topological_space.InteriorOpen.At(euclidean, next),
							euclidean_topology.EuclideanTopology.At(dim),
							topological_space.InteriorSubset.At(euclidean, next)))
				}),
				Named("W", "C"))
			neighbourhood := a.Conjuncts(
				nearX,
				"W is Euclidean open",
				"C is compact",
				"W holds the coordinates of x",
				"W lies in C",
				"C lies in the chart image")
			compactSet := a.TermAs[Set[A]]("image(«chart inverse»(c), C)")
			chartCarrier := a.Have(
				"the chart domain, an open set, is the carrier of its subspace",
				"⋃subtopology(M.topology, fst(c)) = fst(c)",
				By(properties[1], topological_space.SubtopologySpaceOfOpen.At(T, domain)))
			inverse := a.Have(
				"the chart's inverse is a homeomorphism of the chart image onto the chart domain",
				"homeomorphic_map(subtopology(euclidean_topology(M.dim), «chart image»(c)), "+
					"    subtopology(M.topology, fst(c)), "+
					"    «chart inverse»(c))",
				By(continuous.HomeomorphismInverse.Read(properties[3]), chartCarrier))
			compactInDomain := a.Have(
				"it carries C, compact in the chart image, to a compact set of the chart domain",
				"compact_in(subtopology(M.topology, fst(c)), image(«chart inverse»(c), C))",
				By(
					neighbourhood[1],
					neighbourhood[4],
					compact.CompactInSubtopology.At(euclidean, chartImage, C),
					continuous.ImageCompact.Read(continuous.HomeomorphismContinuous.Read(inverse)).At(C)))
			compactInM := a.Have(
				"which is compact in M",
				"compact_in(M.topology, image(«chart inverse»(c), C))",
				By(
					chartCarrier,
					compactInDomain,
					compact.CompactInSubtopology.At(T, domain, compactSet),
					compact.CompactInDef.At(a.TermAs[Set[Set[A]]]("subtopology(M.topology, fst(c))"), compactSet)))
			holds := a.Have(
				"it holds every chart point with coordinates in W, the chart's inverse returning the point",
				"«chartPreimage»(c, snd(c), W) ⊆ image(«chart inverse»(c), C)",
				BySets(neighbourhood[3], chart, ChartInjective.At(dim, T, c), functions.InverseOnLeft))
			a.Take(a.TermAs[Set[A]]("«chartPreimage»(c, snd(c), W)"))
			a.Take(compactSet)
			a.Show(
				"the chart points with coordinates in W form an open set of M holding x, inside the compact set",
				By(
					compactInM,
					holds,
					atX[1],
					neighbourhood[2],
					chart,
					neighbourhood[0],
					ChartPreimageOpen.At(dim, T, c, W)))
		}),
})}

// ManifoldLocallyCompact — each open set of a smooth manifold is the union of
// a sequence of compact sets of the manifold, each inside the interior of the
// next. An open set U is a locally compact subspace, M being Hausdorff and
// locally compact, and a second countable one, so it has such an exhaustion as
// a space of its own; its sets lie in U, are compact in M, and their interiors
// in U are their interiors in M, U being open.
var ManifoldLocallyCompact = manifoldLocallyCompactThm{family.Add(registry.ProofEntry{
	Name: "ManifoldLocallyCompact",
	Key:  "prop_797eddb7d69389ec",
	Reading: "The exhaustion of U is by sets compact in the manifold, inside U, each in the " +
		"interior, taken in the manifold, of the next: for U open that is the interior in U. U = " +
		"⋃M.topology is the manifold's own exhaustion, and the empty U is exhausted by the empty sets.",
	Build: family.Theorem(Statement{
		Binders:    "∀M:smooth_manifold_on(A). ∀U:set(A).",
		Hypotheses: []string{"U ∈ M.topology"},
		Conclusion: "∃K:(num → set(A)). " +
			"    (∀j:num. compact_in(M.topology, K(j)) ∧ K(j) ⊆ U ∧ K(j) ⊆ interior(M.topology, K(j + 1))) ∧ " +
			"    (∀x:A. x ∈ U ⇒ ∃j:num. x ∈ K(j))",
	},
		func(a *Argument, manifold Fact, U *Expr[Set[A]], uOpen Fact) {
			T := a.TermAs[Set[Set[A]]]("M.topology")
			topology := SmoothManifoldTopology.Read(manifold)
			locallyCompact := a.Have(
				"U, open in the Hausdorff, locally compact M, is a locally compact subspace",
				"locally_compact_space(subtopology(M.topology, U))",
				By(
					SmoothManifoldLocallyCompact.Read(manifold),
					uOpen,
					SmoothManifoldHausdorff.Read(manifold),
					compact.LocallyCompactOpenSubtopology.Read(topology).At(a.MemberOf[on.Any](U, uOpen))))
			secondCountable := a.Have(
				"and a second countable one",
				"second_countable_space(subtopology(M.topology, U))",
				By(SmoothManifoldSecondCountable.Read(manifold), countability.SecondCountableSubtopology))
			subspace := a.Have(
				"the subspace on U is a topology",
				"is_topology(subtopology(M.topology, U))",
				By(topological_space.SubtopologyTopology.Read(topology)))
			K, exhaustion := a.UnpackAs[Fun[Nat, Set[A]]](
				GroupPremises(
					locallyCompact,
					secondCountable,
					countability.LocallyCompactExhaustion.Read(subspace)),
				"K")
			steps := a.Conjuncts(
				exhaustion,
				"each K(j) is compact in the subspace and inside its interior there of K(j + 1)",
				"the K(j) cover the subspace")
			points := a.Have(
				"the points of the subspace on the open U are those of U",
				"⋃subtopology(M.topology, U) = U",
				By(uOpen, topological_space.SubtopologySpaceOfOpen.At(T, U)))
			inU := a.Have(
				"each K(j), compact in the subspace, lies in U",
				"∀j:num. K(j) ⊆ U",
				Derive(func(d *Argument) {
					j := d.FixAs[Nat]("j")
					d.Show(
						"K(j) lies in the points of the subspace, which are those of U",
						By(
							Normalized,
							points,
							steps[0].At(j),
							compact.CompactInDef.At(
								d.TermAs[Set[Set[A]]]("subtopology(M.topology, U)"),
								d.TermAs[Set[A]]("K(j)"))))
				}))
			a.Take(K)
			a.Do(SplitConj(
				Case(
					"each K(j) is compact in M, and its interior in U of K(j + 1) is its interior in M",
					Derive(func(d *Argument) {
						j := d.FixAs[Nat]("j")
						d.Show(
							"compactness in the subspace on U is compactness in M, and so is the interior",
							By(
								inU.At(j),
								inU.At(d.TermAs[Nat]("j + 1")),
								steps[0].At(j),
								uOpen,
								compact.CompactInSubtopology.At(T, U, d.TermAs[Set[A]]("K(j)")),
								topological_space.InteriorInOpenSubtopology.Read(topology).At(
									d.MemberOf[on.Any](U, uOpen), d.TermAs[Set[A]]("K(j + 1)"))))
					})),
				Case(
					"the K(j) cover U, the points of the subspace",
					By(Normalized, points, steps[1]))))
		}),
})}
