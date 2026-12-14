// Small chord balls are preserved by the chord minimizer.

package good_cover

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/iterate/monoidal"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/manifold/smooth_manifold"
	"github.com/euc-ai/xugo/library/proofs/real/real_convex"
	"github.com/euc-ai/xugo/library/proofs/real/real_derivative"
	"github.com/euc-ai/xugo/library/proofs/real/real_order_field"
	"github.com/euc-ai/xugo/library/proofs/real/real_order_ring"
	"github.com/euc-ai/xugo/library/proofs/real/real_pow"
	"github.com/euc-ai/xugo/library/proofs/real/real_ring"
	"github.com/euc-ai/xugo/library/proofs/real/real_sgn_abs"
	"github.com/euc-ai/xugo/library/proofs/real/real_topology"
	"github.com/euc-ai/xugo/library/proofs/real/tower/real_construction"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/proofs/sets/set_product"
	"github.com/euc-ai/xugo/library/proofs/topology/continuous"
	"github.com/euc-ai/xugo/library/proofs/topology/product_topology"
	"github.com/euc-ai/xugo/library/proofs/topology/real_valued"
	"github.com/euc-ai/xugo/library/proofs/topology/topological_space"
	"github.com/euc-ai/xugo/library/proofs/vector/convex"
	"github.com/euc-ai/xugo/library/proofs/vector/convex_topology"
	"github.com/euc-ai/xugo/library/proofs/vector/dot"
	"github.com/euc-ai/xugo/library/proofs/vector/euclidean"
	"github.com/euc-ai/xugo/library/proofs/vector/euclidean_topology"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_smooth"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_space"
	"github.com/euc-ai/xugo/library/registry"
)

// ChordBallsConvex gives small open chord balls preserved by their chord minimizers.
var ChordBallsConvex = chordBallsConvexThm{family.Add(registry.ProofEntry{
	Name: "ChordBallsConvex",
	Key:  "prop_cae49685e3b18c2c",
	Build: family.Sections(Statement{
		Binders: "∀M:manifold_ops(A). " +
			"∀ρ:(num → A → real). " +
			"∀c:(num → prod(set(A), A → num → real)). " +
			"∀x:A.",
		Hypotheses: []string{"chart_partition(M, ρ, c)", "x ∈ ⋃M.topology"},
		Conclusion: "∃R:real. ∃W:set(A). ∃e:prod(set(A), A → num → real). " +
			"    &0 < R ∧ " +
			"    «minimizer chart»(M, ρ, c, W, e) ∧ " +
			"    (∀r:real. " +
			"        &0 < r ∧ r < R ⇒ " +
			"        chord_ball(M, ρ, c, x, r) ∈ M.topology ∧ " +
			"        chord_ball(M, ρ, c, x, r) ⊆ W ∧ " +
			"        (∀p q:A. ∀s:real. " +
			"            p ∈ chord_ball(M, ρ, c, x, r) ∧ q ∈ chord_ball(M, ρ, c, x, r) ∧ &0 ≤ s ∧ s ≤ &1 ⇒ " +
			"            chord_minimizer(M, ρ, c, p, q, s) ∈ chord_ball(M, ρ, c, x, r)))",
		Abbrev: Abbrev{
			{Name: "distance", Text: "λp q:A. chord_distance⟨M.dim⟩(ρ, c, p, q)"},
			{Name: "ball", Text: "λr:real. chord_ball(M, ρ, c, x, r)"},
			{Name: "minimum", Text: "λp q:A. λs:real. chord_minimizer(M, ρ, c, p, q, s)"},
			{Name: "descent", Text: "λp q:A. λs:real. " +
				"    «minimum»(p, q, s) ∈ ⋃M.topology ∧ " +
				"    «distance»(x, «minimum»(p, q, s)) ≤ (&1 - s) * «distance»(x, p) + s * «distance»(x, q)"},
			{Name: "chart domain", Text: "fst(c(k))"},
			{Name: "coordinates", Text: "snd(c(k))"},
			{Name: "weight floor", Text: "ρ(k, x) / &2"},
			{Name: "weight superlevel", Text: "{y:A | y ∈ ⋃M.topology ∧ «weight floor» < ρ(k, y)}"},
			{Name: "chart patch", Text: "(O ∩ «chart domain») ∩ «weight superlevel»"},
			{Name: "patch image", Text: "image(«coordinates», «chart patch»)"},
			{Name: "center coordinate", Text: "«coordinates»(x)"},
			{Name: "coordinate space", Text: "{v:(num → real) | vec⟨M.dim⟩(v)}"},
			{Name: "radial bound", Text: "{v:(num → real) | ‖v - «center coordinate»‖_(M.dim) ≤ d / &2}"},
			{Name: "closed coordinate ball", Text: "{v:(num → real) | " +
				"    vec⟨M.dim⟩(v) ∧ ‖v - «center coordinate»‖_(M.dim) ≤ d / &2}"},
			{Name: "open coordinate ball", Text: "{v:(num → real) | " +
				"    vec⟨M.dim⟩(v) ∧ dist⟨M.dim⟩(«center coordinate», v) < d / &2}"},
			{Name: "core", Text: "{y:A | y ∈ «chart domain» ∧ «coordinates»(y) ∈ «open coordinate ball»}"},
			{Name: "chart image", Text: "image(«coordinates», «chart domain»)"},
			{Name: "chart inverse", Text: "λv:(num → real). inverse_on(«chart domain», «coordinates», v)"},
			{Name: "partition feature", Text: "λi j:num. λy:A. " +
				"    COND(j < M.dim, ρ(i, y) * snd(c(i), y, j), ρ(i, y))"},
			{Name: "feature labels", Text: "set_cross({i:num | i < N}, {j:num | j < suc(M.dim)})"},
			{Name: "numbered feature vector", Text: "λh:(num → prod(num, num)). λy:A. λi:num. " +
				"    «partition feature»(fst(h(i)), snd(h(i)), y)"},
			{Name: "feature component", Text: "λi:num. λy:A. «partition feature»(fst(g(i)), snd(g(i)), y)"},
			{Name: "feature vector", Text: "λy:A. λi:num. «feature component»(i, y)"},
			{Name: "chart features", Text: "λv:(num → real). «feature vector»(«chart inverse»(v))"},
			{Name: "feature distance", Text: "λp q:A. ‖«feature vector»(p) - «feature vector»(q)‖_m"},
			{Name: "coordinate bound", Text: "‖«center coordinate»‖_(M.dim) + d / &2"},
			{Name: "coordinate slope", Text: "&(M.dim) * (&1 + «coordinate bound») / «weight floor»"},
			{Name: "chord mean", Text: "λp q:(num → real). λs:real. (&1 - s) • p + s • q"},
			{Name: "chord deficit", Text: "λp q:A. λs:real. s * (&1 - s) * «feature distance»(p, q) ^ 2"},
			{Name: "feature mean", Text: "λp q:A. λs:real. " +
				"    «chord mean»(«feature vector»(p), «feature vector»(q), s)"},
			{Name: "feature average", Text: "λp q y:A. λs:real. " +
				"    (&1 - s) * «feature distance»(p, y) ^ 2 + s * «feature distance»(q, y) ^ 2"},
			{Name: "coordinate interpolant", Text: "«chord mean»(«coordinates»(p), «coordinates»(q), s)"},
			{Name: "chart competitor", Text: "«chart inverse»(«coordinate interpolant»)"},
			{Name: "small neighborhood", Text: "(L ∩ «core») ∩ W ∩ «ball»(h ^ 2)"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		nearbyDescent := ctx.Lemma(Statement{
			Binders: "∀M:manifold_ops(A). " +
				"∀ρ:(num → A → real). " +
				"∀c:(num → prod(set(A), A → num → real)). " +
				"∀x:A. " +
				"∀W:set(A).",
			Hypotheses: []string{"chart_partition(M, ρ, c)", "x ∈ ⋃M.topology", "W ∈ M.topology", "x ∈ W"},
			Conclusion: "∃V:set(A). " +
				"    V ∈ M.topology ∧ " +
				"    x ∈ V ∧ " +
				"    V ⊆ W ∧ " +
				"    (∀p q:A. ∀s:real. p ∈ V ∧ q ∈ V ∧ &0 ≤ s ∧ s ≤ &1 ⇒ «descent»(p, q, s))",
		}, func(
			a *Argument, M *Expr[ManifoldOps[A]], ρ *Arrow2[Nat, A, Real],
			c *Arrow[Nat, Prod[Set[A], Fun2[A, Nat, Real]]], x *Expr[A], W *Expr[Set[A]],
			partition, carrier, openW, centerW Fact,
		) {
			topology := a.TermAs[Set[Set[A]]]("M.topology")
			dimension := a.TermAs[Nat]("M.dim")
			partitionDef := At(ChartPartitionDef.Inst[A](), M, ρ, c)
			top := a.Have(
				"the manifold has a topology",
				"is_topology(M.topology)",
				By(partition, partitionDef, smooth_manifold.SmoothManifoldTopology.At(M)))
			k, active := a.ObtainAs[Nat](
				"choose a partition weight positive at the center",
				"∃k:num. &0 < ρ(k, x) ∧ compatible_chart(M, c(k)) ∧ x ∈ fst(c(k))",
				By(partition, carrier, At(ChartPartitionPositiveWeight, M, ρ, c, x)))
			localFiniteness := a.Have(
				"the partition is locally a finite prefix",
				Statement{
					Binders: "∀u:A.", Hypotheses: []string{"u ∈ ⋃M.topology"},
					Conclusion: "∃O:set(A). ∃N:num. " +
						"    O ∈ M.topology ∧ u ∈ O ∧ (∀y:A. ∀j:num. y ∈ O ∧ N ≤ j ⇒ ρ(j, y) = &0)",
				},
				By(partition, partitionDef))
			O, N, support := a.Obtain2As[Set[A], Nat](
				"fix a prefix on an open neighborhood of the center",
				"∃O:set(A). ∃N:num. O ∈ M.topology ∧ x ∈ O ∧ (∀y:A. ∀j:num. y ∈ O ∧ N ≤ j ⇒ ρ(j, y) = &0)",
				By(carrier, localFiniteness.At(x)))
			chart := a.TermAs[Prod[Set[A], Fun2[A, Nat, Real]]]("c(k)")
			domain := a.TermAs[Set[A]]("«chart domain»")
			coordinates := a.TermAs[Fun[A, Fun[Nat, Real]]]("«coordinates»")
			weight := a.TermAs[Fun[A, Real]]("ρ(k)")
			patch := a.TermAs[Set[A]]("«chart patch»")
			patchImage := a.TermAs[Set[Fun[Nat, Real]]]("«patch image»")
			center := a.TermAs[Fun[Nat, Real]]("«center coordinate»")
			floor := a.TermAs[Real]("«weight floor»")
			chartLaw := a.Have(
				"the active weight supplies a manifold chart",
				"manifold_chart⟨M.dim⟩(M.topology, c(k))",
				By(active, smooth_manifold.CompatibleChartIsChart.At(M, chart)))
			openDomain := a.Have(
				"the domain of the active chart is open",
				"«chart domain» ∈ M.topology",
				By(active, smooth_manifold.CompatibleChartDomainOpen.At(M, chart)))
			smoothWeight := a.Have(
				"the active weight is smooth",
				"smooth_manifold_function(M, ρ(k))",
				By(partition, partitionDef))
			continuousWeight := a.Have(
				"the active weight is continuous",
				"continuous_map(M.topology, real_topology, ρ(k))",
				By(smoothWeight, smooth_manifold.FunctionContinuous.At(M, weight)))
			superlevels := a.Have(
				"the lower and upper weight level sets are open",
				"∀b:real. "+
					"    {y:A | y ∈ ⋃M.topology ∧ ρ(k, y) < b} ∈ M.topology ∧ "+
					"    {y:A | y ∈ ⋃M.topology ∧ b < ρ(k, y)} ∈ M.topology",
				By(Normalized, top, continuousWeight, real_valued.ContinuousIntoRealIff.At(topology, weight)))
			openSuperlevel := a.Have(
				"the weight superlevel is open",
				"«weight superlevel» ∈ M.topology",
				By(superlevels.At(floor)))
			centerSuperlevel := a.Have(
				"the weight exceeds half its central value at the center",
				"x ∈ «weight superlevel»",
				ByArith(carrier, active))
			openChartSupport := a.Have(
				"the chart and the finite-support neighborhood overlap in an open set",
				"O ∩ «chart domain» ∈ M.topology",
				By(support, openDomain, At(topological_space.InterOpen.Read(top), O, domain)))
			openPatch := a.Have(
				"the active chart patch is open",
				"«chart patch» ∈ M.topology",
				By(
					openChartSupport,
					openSuperlevel,
					At(topological_space.InterOpen.Read(top),
						a.TermAs[Set[A]]("O ∩ «chart domain»"), a.TermAs[Set[A]]("«weight superlevel»"))))
			patchFacts := a.Have(
				"the patch contains the center and lies in the chart and finite-support neighborhood",
				"x ∈ «chart patch» ∧ «chart patch» ⊆ «chart domain» ∧ «chart patch» ⊆ O",
				BySets(active, support, centerSuperlevel))
			openImage := a.Have(
				"the coordinate image of the patch is open",
				"«patch image» ∈ euclidean_topology(M.dim)",
				By(
					chartLaw,
					openPatch,
					patchFacts,
					smooth_manifold.ChartOpenImage.At(dimension, topology, chart, patch)))
			centerImage := a.Have(
				"the center coordinate lies in the image of the patch",
				"«center coordinate» ∈ «patch image»",
				BySets(patchFacts))
			centerVector := a.Have(
				"the center coordinate is a vector in the chart dimension",
				"vec⟨M.dim⟩(«center coordinate»)",
				By(
					openImage,
					centerImage,
					euclidean_topology.OpenSubsetSpace.At(dimension, patchImage),
					set_basic.SubsetDef))
			imageNeighborhoods := a.Have(
				"the open chart image contains a ball about each of its points",
				Statement{
					Binders: "∀u:(num → real).", Hypotheses: []string{"u ∈ «patch image»"},
					Conclusion: "∃d:real. " +
						"    &0 < d ∧ (∀v:(num → real). vec⟨M.dim⟩(v) ∧ ‖v - u‖_(M.dim) < d ⇒ v ∈ «patch image»)",
				},
				By(openImage, euclidean_topology.OpenIffNorm.At(dimension, patchImage)))
			_, chartMargin := a.ObtainAs[Real](
				"take a positive coordinate radius contained in the patch image",
				"∃d:real. "+
					"    &0 < d ∧ "+
					"    (∀v:(num → real). vec⟨M.dim⟩(v) ∧ ‖v - «center coordinate»‖_(M.dim) < d ⇒ v ∈ «patch image»)",
				By(centerImage, imageNeighborhoods.At(center)))
			fits := a.Have(
				"read the restriction on points of the coordinate ball",
				"∀v:(num → real). vec⟨M.dim⟩(v) ∧ ‖v - «center coordinate»‖_(M.dim) < d ⇒ v ∈ «patch image»",
				By(chartMargin))
			closedInPatch := a.Have(
				"the closed ball of half the radius lies in the open patch image",
				"«closed coordinate ball» ⊆ «patch image»",
				Simp(Fwd(set_basic.SubsetDef)),
				Derive(func(b *Argument) {
					v := b.FixAs[Fun[Nat, Real]]("v")
					inside := b.Assume()
					near := b.Have(
						"the half-radius bound gives strict distance within the full radius",
						"vec⟨M.dim⟩(v) ∧ ‖v - «center coordinate»‖_(M.dim) < d",
						ByArith(chartMargin, inside))
					b.Show(
						"apply the coordinate neighborhood bound",
						By(near, fits.At(v)))
				}))
			halfRadius := a.TermAs[Real]("d / &2")
			closed := a.TermAs[Set[Fun[Nat, Real]]]("«closed coordinate ball»")
			compact := a.Have(
				"the closed coordinate ball is compact",
				"compact_in(euclidean_topology(M.dim), «closed coordinate ball»)",
				By(centerVector, At(euclidean_topology.ClosedBallCompact, dimension, center, halfRadius)))
			vectorSpace := a.Have(
				"the chart coordinate vector space is convex",
				"convex(«coordinate space»)",
				Simp(Fwd(convex.Segment)),
				Derive(func(b *Argument) {
					u := b.FixAs[Fun[Nat, Real]]("u")
					v := b.FixAs[Fun[Nat, Real]]("v")
					t := b.FixAs[Real]("t")
					inside := b.Assume()
					b.Show(
						"the vector space is closed under the two scalar multiples and their sum",
						BySets(
							inside,
							At(vec_space.VecSmul.Read(real_ring.CommRing), dimension, u, b.TermAs[Real]("&1 - t")),
							At(vec_space.VecSmul.Read(real_ring.CommRing), dimension, v, t),
							At(vec_space.VecAdd.Read(real_ring.CommRing), dimension,
								b.TermAs[Fun[Nat, Real]]("(&1 - t) • u"), b.TermAs[Fun[Nat, Real]]("t • v"))))
				}))
			closedAsInter := a.Have(
				"the closed coordinate ball is the intersection of the vector space and the radial bound",
				"«closed coordinate ball» = «coordinate space» ∩ «radial bound»",
				BySets())
			convexClosed := a.Have(
				"the closed coordinate ball is convex",
				"convex(«closed coordinate ball»)",
				By(
					closedAsInter,
					vectorSpace,
					At(convex_topology.ClosedBallConvex, dimension, center, halfRadius),
					convex.Inter.At(
						a.TermAs[Set[Fun[Nat, Real]]]("«coordinate space»"),
						a.TermAs[Set[Fun[Nat, Real]]]("«radial bound»"))))
			openBall := a.TermAs[Set[Fun[Nat, Real]]]("«open coordinate ball»")
			openCoordinateBall := a.Have(
				"the coordinate ball is open",
				"«open coordinate ball» ∈ euclidean_topology(M.dim)",
				By(centerVector, At(euclidean_topology.BallOpen, dimension, center, halfRadius)))
			centerInBall := a.Have(
				"the center coordinate is in the open ball",
				"«center coordinate» ∈ «open coordinate ball»",
				ByArith(
					centerVector,
					chartMargin,
					At(euclidean.VecDistDef, dimension, center, center),
					euclidean.NormSubRefl.At(dimension, center)))
			openCore := a.Have(
				"the pullback of the open coordinate ball is open",
				"«core» ∈ M.topology",
				By(
					chartLaw,
					openCoordinateBall,
					smooth_manifold.ChartPreimageOpen.At(dimension, topology, chart, openBall)))
			centerCore := a.Have(
				"the pullback contains the center",
				"x ∈ «core»",
				BySets(active, centerInBall))
			openWithinClosed := a.Have(
				"the open coordinate ball lies in the closed ball",
				"«open coordinate ball» ⊆ «closed coordinate ball»",
				Simp(Fwd(set_basic.SubsetDef)),
				Derive(func(b *Argument) {
					v := b.FixAs[Fun[Nat, Real]]("v")
					inside := b.Assume()
					b.Show(
						"convert the strict distance bound into a weak norm bound",
						ByArith(
							inside,
							At(euclidean.VecDistDef, dimension, v, center),
							At(euclidean.DistSym, dimension, center, v)))
				}))
			coreCoordinates := a.Have(
				"the core coordinates lie in the closed ball",
				"∀u:A. u ∈ «core» ⇒ «coordinates»(u) ∈ «closed coordinate ball»",
				BySets(openWithinClosed))

			// Use the same finite feature vector for the endpoints, competitors, and minimizer.
			L, local := a.ObtainAs[Set[A]](
				"localize the minimizer to the chart patch",
				"∃L:set(A). "+
					"    L ∈ M.topology ∧ "+
					"    x ∈ L ∧ "+
					"    L ⊆ «chart patch» ∧ "+
					"    (∀p q:A. ∀s:real. "+
					"        p ∈ L ∧ q ∈ L ∧ -(&1 / &2) < s ∧ s < &3 / &2 ⇒ "+
					"        «minimum»(p, q, s) ∈ «chart patch» ∧ "+
					"        (∀y:A. "+
					"            y ∈ ⋃M.topology ⇒ "+
					"            «weighted distance»(M, ρ, c, p, q, s, «minimum»(p, q, s)) ≤ "+
					"            «weighted distance»(M, ρ, c, p, q, s, y)) ∧ "+
					"        (∀y:A. "+
					"            y ∈ ⋃M.topology ∧ "+
					"            «weighted distance»(M, ρ, c, p, q, s, y) ≤ "+
					"            «weighted distance»(M, ρ, c, p, q, s, q) ⇒ "+
					"            y ∈ «chart patch»))",
				By(partition, openPatch, patchFacts, At(ChordMinimizerLocalized, M, ρ, c, x, patch)))
			tail := a.Have(
				"weights beyond the cutoff vanish on the finite-support neighborhood",
				"∀u:A. ∀i:num. u ∈ O ∧ N ≤ i ⇒ ρ(i, u) = &0",
				By(support))
			activeWithinPrefix := a.Have(
				"the positive central weight belongs to the retained prefix",
				"k < N",
				ByArith(support, active, tail.At(x, k)))
			m, _, encoding := a.Obtain2As[Nat, Fun[Nat, Prod[Nat, Nat]]](
				"number all retained feature slots",
				"∃m:num. ∃g:(num → prod(num, num)). "+
					"    injective_on({i:num | i < m}, g) ∧ "+
					"    image(g, {i:num | i < m}) = «feature labels» ∧ "+
					"    (∀u v:A. "+
					"        (∀i:num. N ≤ i ⇒ ρ(i, u) = &0 ∧ ρ(i, v) = &0) ⇒ "+
					"        «distance»(u, v) = "+
					"        ‖«numbered feature vector»(g, u) - «numbered feature vector»(g, v)‖_m ^ 2)",
				By(At(ChordDistanceFeaturePrefix, M, ρ, c, N)))
			encodingLaw := a.Have(
				"the squared norm represents the distance wherever both tails vanish",
				Statement{
					Binders: "∀u v:A.", Hypotheses: []string{"∀i:num. N ≤ i ⇒ ρ(i, u) = &0 ∧ ρ(i, v) = &0"},
					Conclusion: "«distance»(u, v) = «feature distance»(u, v) ^ 2",
				},
				By(encoding))
			patchTail := a.Have(
				"the retained features suffice throughout the chart patch",
				"∀u:A. ∀i:num. u ∈ «chart patch» ∧ N ≤ i ⇒ ρ(i, u) = &0",
				Derive(func(b *Argument) {
					u := b.FixAs[A]("u")
					i := b.FixAs[Nat]("i")
					inside := b.Assume()
					b.Show(
						"the patch lies in the finite-support neighborhood",
						By(inside, patchFacts, tail.At(u, i), set_basic.SubsetDef))
				}))
			representation := a.Have(
				"the distance between any two patch points is a squared norm",
				"∀u v:A. u ∈ «chart patch» ∧ v ∈ «chart patch» ⇒ «distance»(u, v) = «feature distance»(u, v) ^ 2",
				Derive(func(b *Argument) {
					u := b.FixAs[A]("u")
					v := b.FixAs[A]("v")
					inside := b.Assume()
					tails := b.Have(
						"both feature tails vanish",
						"∀i:num. N ≤ i ⇒ ρ(i, u) = &0 ∧ ρ(i, v) = &0",
						Derive(func(d *Argument) {
							i := d.FixAs[Nat]("i")
							beyond := d.Assume()
							d.Show(
								"apply the patch tail property to both points",
								By(inside, beyond, patchTail.At(u, i), patchTail.At(v, i)))
						}))
					b.Show(
						"apply the finite representation",
						By(tails, encodingLaw.At(u, v)))
				}))
			fullImage := a.TermAs[Set[Fun[Nat, Real]]]("«chart image»")
			chartFeatures := a.TermAs[Fun[Fun[Nat, Real], Fun[Nat, Real]]]("«chart features»")
			fullOpen := a.Have(
				"the full image of the active chart is open",
				"«chart image» ∈ euclidean_topology(M.dim)",
				By(active, smooth_manifold.CompatibleChartImage.At(M, chart)))
			patchSubset := a.Have(
				"the patch image lies in the full chart image",
				"«patch image» ⊆ «chart image»",
				BySets(patchFacts))
			closedSubset := a.Have(
				"the compact ball lies inside the open chart image",
				"«closed coordinate ball» ⊆ «chart image»",
				By(closedInPatch, patchSubset, set_order.SubsetTrans.At(closed, patchImage, fullImage)))
			featureSmooth := a.Have(
				"all retained feature components are smooth in chart coordinates",
				"∀i:num. i < m ⇒ vec_smooth_on⟨M.dim⟩(«chart image», λv:(num → real). «chart features»(v, i))",
				Derive(func(b *Argument) {
					b.FixAs[Nat]("i")
					b.Assume()
					component := b.TermAs[Fun[A, Real]]("«feature component»(i)")
					manifoldSmooth := b.Have(
						"the feature component is smooth on the manifold",
						"smooth_manifold_function(M, «feature component»(i))",
						By(
							partition,
							At(PartitionFeatureSmooth, M, ρ, c, b.TermAs[Nat]("fst(g(i))"), b.TermAs[Nat]("snd(g(i))"))))
					composition := b.Have(
						"compose the smooth feature component with the chart inverse",
						"vec_smooth_on⟨M.dim⟩(«chart image», «feature component»(i) ∘ «chart inverse»)",
						By(active, manifoldSmooth, smooth_manifold.SmoothFunctionInCharts.At(M, component, chart)))
					asCoordinate := b.Have(
						"the component of the chart feature vector is the composition",
						"(λv:(num → real). «chart features»(v, i)) = «feature component»(i) ∘ «chart inverse»",
						Funext(),
						Simp(Fwd(functions.ComposeApply)),
						StripQuant(),
						Refl())
					b.Show(
						"read the smoothness in component form",
						By(asCoordinate, composition))
				}))
			_, interpolation := a.ObtainAs[Real](
				"take a uniform bound for interpolation of all the features",
				"∃C:real. "+
					"    &0 ≤ C ∧ "+
					"    (∀u v:(num → real). ∀s:real. "+
					"        u ∈ «closed coordinate ball» ∧ v ∈ «closed coordinate ball» ∧ &0 ≤ s ∧ s ≤ &1 ⇒ "+
					"        ‖«chart features»(«chord mean»(u, v, s)) - "+
					"        «chord mean»(«chart features»(u), «chart features»(v), s)‖_m ≤ "+
					"        C * (s * (&1 - s) * ‖v - u‖_(M.dim) ^ 2))",
				By(
					fullOpen,
					closedSubset,
					convexClosed,
					compact,
					featureSmooth,
					At(SmoothVectorChordDeviationBound, dimension, m, fullImage, closed, chartFeatures)))
			interpolates := a.Have(
				"read the uniform interpolation estimate at arbitrary endpoints",
				Statement{
					Binders: "∀u v:(num → real). ∀s:real.",
					Hypotheses: []string{
						"u ∈ «closed coordinate ball»",
						"v ∈ «closed coordinate ball»",
						"&0 ≤ s",
						"s ≤ &1",
					},
					Conclusion: "‖«chart features»(«chord mean»(u, v, s)) - " +
						"«chord mean»(«chart features»(u), «chart features»(v), s)‖_m ≤ " +
						"C * (s * (&1 - s) * ‖v - u‖_(M.dim) ^ 2)",
				},
				By(interpolation))

			// Reading the active weight and its weighted coordinates controls coordinate separation.
			slots := a.Have(
				"the enumeration includes all slots of the active chart",
				"∀i:num. i < suc(M.dim) ⇒ ∃j:num. j < m ∧ g(j) = (k, i)",
				Derive(func(b *Argument) {
					i := b.FixAs[Nat]("i")
					within := b.Assume()
					label := b.Have(
						"the active label belongs to the enumerated image",
						"(k, i) ∈ image(g, {j:num | j < m})",
						BySets(
							encoding,
							activeWithinPrefix,
							within,
							set_product.InCross.At(b.TermAs[Set[Nat]]("{i:num | i < N}"),
								b.TermAs[Set[Nat]]("{j:num | j < suc(M.dim)}"), k, i)))
					b.Show(
						"an enumerated label has a preimage",
						BySets(label))
				}))
			activeRead := a.Have(
				"an active feature difference is bounded by the whole feature-vector distance",
				Statement{
					Binders: "∀i:num. ∀u v:A.", Hypotheses: []string{"i < suc(M.dim)"},
					Conclusion: "|«partition feature»(k, i, u) - «partition feature»(k, i, v)| ≤ " +
						"«feature distance»(u, v)",
				},
				Derive(func(b *Argument) {
					i := b.FixAs[Nat]("i")
					b.FixAs[A]("u")
					b.FixAs[A]("v")
					within := b.Assume()
					j, read := b.ObtainAs[Nat](
						"find the index of this active feature",
						"∃j:num. j < m ∧ g(j) = (k, i)",
						By(within, slots.At(i)))
					paired := b.Have(
						"read the active feature difference from this coordinate",
						"(«feature vector»(u) - «feature vector»(v))(j) = "+
							"«partition feature»(k, i, u) - «partition feature»(k, i, v)",
						Simp(Fwd(vec_space.VecSubDef)),
						By(Normalized, read, pairs.Fst.At(k, i), pairs.Snd.At(k, i)))
					b.Show(
						"each coordinate is bounded by the feature norm",
						By(
							paired,
							read,
							At(
								euclidean.ComponentLeNorm,
								m,
								j,
								b.TermAs[Fun[Nat, Real]]("«feature vector»(u) - «feature vector»(v)"))))
				}))
			coreBound := a.Have(
				"core chart coordinates have a uniform norm bound",
				"∀u:A. u ∈ «core» ⇒ ‖«coordinates»(u)‖_(M.dim) ≤ «coordinate bound»",
				Derive(func(b *Argument) {
					u := b.FixAs[A]("u")
					inside := b.Assume()
					v := b.TermAs[Fun[Nat, Real]]("«coordinates»(u)")
					inClosed := b.Have(
						"the coordinate belongs to the compact ball",
						"«coordinates»(u) ∈ «closed coordinate ball»",
						By(inside, coreCoordinates.At(u)))
					withinRadius := b.Have(
						"the closed ball bounds the displacement from the center",
						"‖«coordinates»(u) - «center coordinate»‖_(M.dim) ≤ d / &2",
						BySets(inClosed))
					b.Show(
						"add the norm of the central coordinate to the displacement bound",
						ByArith(
							withinRadius,
							At(euclidean.NormLeAddDist, dimension, center, v),
							At(euclidean.DistSym, dimension, center, v),
							At(euclidean.VecDistDef, dimension, v, center)))
				}))
			boundGuards := a.Have(
				"the weight floor is positive and the coordinate bound is nonnegative",
				"&0 < «weight floor» ∧ &0 ≤ «coordinate bound»",
				ByArith(active, chartMargin, At(euclidean.NormNonneg, dimension, center)))
			numeratorNonnegative := a.Have(
				"the slope numerator bounds zero times the weight floor",
				"&0 * «weight floor» ≤ &(M.dim) * (&1 + «coordinate bound»)",
				ByArith(boundGuards))
			expandedSlopeNonnegative := a.Have(
				"the coordinate slope is nonnegative",
				"&0 ≤ «coordinate slope»",
				By(
					boundGuards,
					numeratorNonnegative,
					real_order_field.LessEqDivMulLeft.At(
						a.TermAs[Real]("&0"), a.TermAs[Real]("&(M.dim) * (&1 + «coordinate bound»)"), floor)))

			J, coordinateSlopeDef := a.ObtainAs[Real](
				"name the coordinate slope",
				"∃J:real. J = «coordinate slope»",
				Derive(func(b *Argument) {
					b.Take(b.TermAs[Real]("«coordinate slope»"))
					b.Show(
						"choose the stated value",
						Refl())
				}))
			slopeNonnegative := a.Have(
				"the named coordinate slope is nonnegative",
				"&0 ≤ J",
				By(Normalized, coordinateSlopeDef, expandedSlopeNonnegative))
			coordinateSlope := a.Have(
				"feature distance controls the displacement in the active chart",
				Statement{
					Binders: "∀u v:A.", Hypotheses: []string{"u ∈ «chart patch»", "v ∈ «core»"},
					Conclusion: "‖«coordinates»(v) - «coordinates»(u)‖_(M.dim) ≤ J * «feature distance»(u, v)",
				},
				Derive(func(b *Argument) {
					u := b.FixAs[A]("u")
					v := b.FixAs[A]("v")
					inside := b.Assume()
					floorStrict := b.Have(
						"the weight exceeds its floor throughout the patch",
						"«weight floor» < ρ(k, u)",
						BySets(inside))
					floorBound := b.Have(
						"the active weight is at least the floor",
						"«weight floor» ≤ ρ(k, u)",
						ByArith(floorStrict))
					lastSlot := b.Have(
						"the unweighted label is the last retained slot",
						"M.dim < suc(M.dim)",
						ByArith())
					lastFeature := b.Have(
						"bound the unweighted slot difference by the vector distance",
						"|«partition feature»(k, M.dim, u) - «partition feature»(k, M.dim, v)| ≤ «feature distance»(u, v)",
						By(lastSlot, activeRead.At(dimension, u, v)))
					weightDifference := b.Have(
						"the last slot is the unweighted weight difference",
						"|ρ(k, u) - ρ(k, v)| ≤ «feature distance»(u, v)",
						ByArith(lastFeature))
					weightedCoordinates := b.Have(
						"bound each coordinate and its weighted difference",
						Statement{
							Binders: "∀i:num.", Hypotheses: []string{"i < M.dim"},
							Conclusion: "|«coordinates»(v, i)| ≤ «coordinate bound» ∧ " +
								"|ρ(k, u) * «coordinates»(u, i) - ρ(k, v) * «coordinates»(v, i)| ≤ «feature distance»(u, v)",
						},
						Derive(func(d *Argument) {
							i := d.FixAs[Nat]("i")
							within := d.Assume()
							slot := d.Have(
								"the coordinate index is among the feature slots",
								"i < suc(M.dim)",
								ByArith(within))
							pairBound := d.Have(
								"the corresponding weighted slot difference is bounded by the feature distance",
								"|«partition feature»(k, i, u) - «partition feature»(k, i, v)| ≤ «feature distance»(u, v)",
								By(slot, activeRead.At(i, u, v)))
							vnorm := d.Have(
								"the second point has bounded coordinate norm",
								"‖«coordinates»(v)‖_(M.dim) ≤ «coordinate bound»",
								By(inside, coreBound.At(v)))
							d.Show(
								"read the coordinate bound and the weighted slot",
								SplitConjAll(
									Case(
										"the coordinate is bounded by its norm",
										ByArith(
											within,
											vnorm,
											At(euclidean.ComponentLeNorm, dimension, i, d.TermAs[Fun[Nat, Real]]("«coordinates»(v)")))),
									Case(
										"this coordinate slot contains the weighted coordinate",
										ByArith(within, pairBound))))
						}))
					b.Show(
						"recover the displacement from the active weight and weighted coordinates",
						By(
							coordinateSlopeDef,
							boundGuards,
							floorBound,
							weightDifference,
							weightedCoordinates,
							At(PositiveWeightCoordinateBound, dimension, m,
								b.TermAs[Fun[Nat, Real]]("«coordinates»(u)"), b.TermAs[Fun[Nat, Real]]("«coordinates»(v)"),
								b.TermAs[Fun[Nat, Real]]("«feature vector»(u)"), b.TermAs[Fun[Nat, Real]]("«feature vector»(v)"),
								b.TermAs[Real]("ρ(k, u)"), b.TermAs[Real]("ρ(k, v)"), floor, b.TermAs[Real]("«coordinate bound»"))))
				}))

			nonnegativeC := a.Have(
				"the interpolation coefficient is nonnegative",
				"&0 ≤ C",
				By(interpolation))
			squareSlope := a.Have(
				"the square of the coordinate slope is nonnegative",
				"&0 ≤ J ^ 2",
				By(slopeNonnegative, real_pow.PowNonneg.At(J, a.TermAs[Nat]("2"))))
			featureSlope, featureSlopeDef := a.ObtainAs[Real](
				"name the uniform feature slope",
				"∃S:real. S = C * J ^ 2",
				Derive(func(b *Argument) {
					b.Take(b.TermAs[Real]("C * J ^ 2"))
					b.Show(
						"choose the stated value",
						Refl())
				}))
			featureSlopeNonnegative := a.Have(
				"the uniform feature slope is nonnegative",
				"&0 ≤ S",
				ByArith(featureSlopeDef, nonnegativeC, squareSlope))
			chartInjective := a.Have(
				"the chart map is injective on its domain",
				"injective_on(«chart domain», «coordinates»)",
				By(chartLaw, smooth_manifold.ChartInjective.At(dimension, topology, chart)))
			segment := a.Have(
				"the closed coordinate ball contains its segments",
				Statement{
					Binders: "∀u v:(num → real). ∀s:real.",
					Hypotheses: []string{
						"u ∈ «closed coordinate ball»",
						"v ∈ «closed coordinate ball»",
						"&0 ≤ s",
						"s ≤ &1",
					},
					Conclusion: "«chord mean»(u, v, s) ∈ «closed coordinate ball»",
				},
				By(convexClosed, convex.Segment.At(closed)))
			competitor := a.Have(
				"the inverse of the coordinate interpolant gives a close manifold competitor",
				Statement{
					Binders: "∀p q:A. ∀s:real.",
					Hypotheses: []string{
						"p ∈ «chart patch»",
						"q ∈ «chart patch»",
						"p ∈ «core»",
						"q ∈ «core»",
						"&0 ≤ s",
						"s ≤ &1",
					},
					Conclusion: "∃y:A. " +
						"    y ∈ «chart patch» ∧ " +
						"    ‖«feature mean»(p, q, s) - «feature vector»(y)‖_m ≤ S * «chord deficit»(p, q, s)",
				},
				Derive(func(b *Argument) {
					p := b.FixAs[A]("p")
					q := b.FixAs[A]("q")
					s := b.FixAs[Real]("s")
					inside := b.Assume()
					u := b.TermAs[Fun[Nat, Real]]("«coordinates»(p)")
					v := b.TermAs[Fun[Nat, Real]]("«coordinates»(q)")
					mid := b.TermAs[Fun[Nat, Real]]("«coordinate interpolant»")
					y := b.TermAs[A]("«chart competitor»")
					ends := b.Have(
						"the endpoint coordinates lie in the closed ball",
						"«coordinates»(p) ∈ «closed coordinate ball» ∧ «coordinates»(q) ∈ «closed coordinate ball»",
						By(inside, coreCoordinates.At(p), coreCoordinates.At(q)))
					midClosed := b.Have(
						"the coordinate interpolant lies in the closed ball",
						"«coordinate interpolant» ∈ «closed coordinate ball»",
						By(inside, ends, segment.At(u, v, s)))
					midImage := b.Have(
						"the coordinate interpolant lies in the patch image",
						"«coordinate interpolant» ∈ «patch image»",
						By(midClosed, closedInPatch, set_basic.SubsetDef))
					yInPatch := b.Have(
						"the chart inverse of the interpolant belongs to the patch",
						"«chart competitor» ∈ «chart patch»",
						By(
							midImage,
							patchFacts,
							chartInjective,
							functions.InverseOnIn.At(patch, coordinates, mid),
							functions.InverseOnSubset.At(domain, patch, coordinates, mid)))
					endsInDomain := b.Have(
						"both endpoints lie in the chart domain",
						"p ∈ «chart domain» ∧ q ∈ «chart domain»",
						By(inside, patchFacts, set_basic.SubsetDef))
					featureEndpoints := b.Have(
						"the chart features agree with the manifold features at both endpoints",
						"«chart features»(«coordinates»(p)) = «feature vector»(p) ∧ "+
							"«chart features»(«coordinates»(q)) = «feature vector»(q)",
						By(
							Normalized,
							endsInDomain,
							chartInjective,
							functions.InverseOnLeft.At(domain, coordinates, p),
							functions.InverseOnLeft.At(domain, coordinates, q)))
					chartError := b.Have(
						"the smooth interpolation estimate bounds the chart competitor error",
						"‖«chart features»(«coordinate interpolant») - "+
							"«chord mean»(«chart features»(«coordinates»(p)), «chart features»(«coordinates»(q)), s)‖_m ≤ "+
							"C * (s * (&1 - s) * ‖«coordinates»(q) - «coordinates»(p)‖_(M.dim) ^ 2)",
						By(inside, ends, interpolates.At(u, v, s)))
					displacement := b.TermAs[Real]("‖«coordinates»(q) - «coordinates»(p)‖_(M.dim)")
					scaledFeatureNorm := b.TermAs[Real]("J * «feature distance»(p, q)")
					displacementBound := b.Have(
						"the coordinate slope bounds the endpoint displacement",
						"‖«coordinates»(q) - «coordinates»(p)‖_(M.dim) ≤ J * «feature distance»(p, q)",
						By(inside, coordinateSlope.At(p, q)))
					normNonnegative := b.Have(
						"both sides of the displacement bound are nonnegative",
						"&0 ≤ ‖«coordinates»(q) - «coordinates»(p)‖_(M.dim) ∧ &0 ≤ J * «feature distance»(p, q)",
						ByArith(
							slopeNonnegative,
							At(
								euclidean.NormNonneg, dimension, b.TermAs[Fun[Nat, Real]]("«coordinates»(q) - «coordinates»(p)")),
							At(euclidean.NormNonneg, m, b.TermAs[Fun[Nat, Real]]("«feature vector»(p) - «feature vector»(q)"))))
					squaredDisplacement := b.Have(
						"square the nonnegative displacement bound",
						"‖«coordinates»(q) - «coordinates»(p)‖_(M.dim) ^ 2 ≤ (J * «feature distance»(p, q)) ^ 2",
						By(
							displacementBound,
							normNonnegative,
							real_pow.AbsLessEqIffPowTwoLessEq.At(displacement, scaledFeatureNorm),
							real_sgn_abs.AbsFixedIffNonneg.At(displacement),
							real_sgn_abs.AbsFixedIffNonneg.At(scaledFeatureNorm)))
					unitProduct := b.Have(
						"the interpolation factor is nonnegative",
						"&0 ≤ s * (&1 - s)",
						ByArith(inside))
					rate := b.Have(
						"the coefficient multiplying the squared displacement is nonnegative",
						"&0 ≤ C * s * (&1 - s)",
						ByArith(nonnegativeC, unitProduct))
					rescaled := b.Have(
						"use the squared feature distance in the interpolation bound",
						"C * s * (&1 - s) * ‖«coordinates»(q) - «coordinates»(p)‖_(M.dim) ^ 2 ≤ "+
							"C * s * (&1 - s) * (J * «feature distance»(p, q)) ^ 2",
						By(
							rate,
							squaredDisplacement,
							real_order_ring.LessEqMulLeft.At(b.TermAs[Real]("C * s * (&1 - s)"),
								b.TermAs[Real]("‖«coordinates»(q) - «coordinates»(p)‖_(M.dim) ^ 2"),
								b.TermAs[Real]("(J * «feature distance»(p, q)) ^ 2"))))
					sameScale := b.Have(
						"collect the constants and the chord deficit",
						"C * s * (&1 - s) * (J * «feature distance»(p, q)) ^ 2 = S * «chord deficit»(p, q, s)",
						ByArith(featureSlopeDef))
					mean := b.TermAs[Fun[Nat, Real]]("«feature mean»(p, q, s)")
					featureY := b.TermAs[Fun[Nat, Real]]("«feature vector»(«chart competitor»)")
					sameError := b.Have(
						"the feature mean and competitor have the chart interpolation error",
						"‖«feature mean»(p, q, s) - «feature vector»(«chart competitor»)‖_m = "+
							"‖«chart features»(«coordinate interpolant») - "+
							"«chord mean»(«chart features»(«coordinates»(p)), «chart features»(«coordinates»(q)), s)‖_m",
						By(
							featureEndpoints,
							At(euclidean.DistSym, m, mean, featureY),
							At(euclidean.VecDistDef, m, mean, featureY),
							At(euclidean.VecDistDef, m, featureY, mean)))
					b.Take(y)
					b.Show(
						"the competitor stays in the patch and has the required quadratic error",
						SplitConjAll(Case(
							"the competitor is in the patch",
							By(yInPatch)),
							Case(
								"apply the converted interpolation estimate",
								ByArith(chartError, rescaled, sameScale, sameError))))
				}))

			// Shrink the neighborhood until the projection error is absorbed by the chord deficit.
			margin, marginDef := a.ObtainAs[Real](
				"choose the shrinking radius",
				"∃h:real. h = &1 / (&4 * (S + &1))",
				Derive(func(b *Argument) {
					b.Take(b.TermAs[Real]("&1 / (&4 * (S + &1))"))
					b.Show(
						"choose the stated value",
						Refl())
				}))
			marginSquare := a.TermAs[Real]("h ^ 2")
			marginBall := a.TermAs[Set[A]]("«ball»(h ^ 2)")
			marginBounds := a.Have(
				"the chosen radius is positive and makes the feature correction small",
				"&0 < h ∧ &4 * S * h ≤ &1 ∧ &0 < h ^ 2",
				SplitConjAll(
					Case(
						"the radius is positive",
						ByArith(marginDef, featureSlopeNonnegative)),
					Case(
						"the scaled radius is at most one",
						ByArith(marginDef, featureSlopeNonnegative)),
					Case(
						"the squared radius is positive",
						ByArith(marginDef, featureSlopeNonnegative))))
			openMarginBall := a.Have(
				"the chord ball of the squared radius is open",
				"«ball»(h ^ 2) ∈ M.topology",
				By(partition, carrier, At(ChordBallOpen, M, ρ, c, x, marginSquare)))
			centerDistance := a.Have(
				"the center has zero chord distance from itself",
				"«distance»(x, x) = &0",
				ByArith(
					patchFacts,
					representation.At(x, x),
					euclidean.NormSubRefl.At(m, a.TermAs[Fun[Nat, Real]]("«feature vector»(x)"))))
			marginBallDef := At(ChordBallDef.Inst[A](), M, ρ, c, x, marginSquare)
			centerMarginBall := a.Have(
				"the center belongs to the chord ball",
				"x ∈ «ball»(h ^ 2)",
				Simp(Fwd(ChordBallDef.Inst[A]())),
				ByArith(carrier, centerDistance, marginBounds))
			openLocalCore := a.Have(
				"the localization and the core intersect in an open set",
				"L ∩ «core» ∈ M.topology",
				By(local, openCore, At(topological_space.InterOpen.Read(top), L, a.TermAs[Set[A]]("«core»"))))
			openInsideW := a.Have(
				"intersect the local core with the minimizer chart neighborhood",
				"(L ∩ «core») ∩ W ∈ M.topology",
				By(
					openLocalCore,
					openW,
					At(topological_space.InterOpen.Read(top), a.TermAs[Set[A]]("L ∩ «core»"), W)))
			openNeighborhood := a.Have(
				"intersect with the small chord ball to obtain the final open neighborhood",
				"«small neighborhood» ∈ M.topology",
				By(
					openInsideW,
					openMarginBall,
					At(topological_space.InterOpen.Read(top), a.TermAs[Set[A]]("(L ∩ «core») ∩ W"), marginBall)))
			localMinimum := a.Have(
				"the localized minimum lies in the patch and beats every carrier competitor",
				Statement{
					Binders:    "∀p q:A. ∀s:real.",
					Hypotheses: []string{"p ∈ L", "q ∈ L", "-(&1 / &2) < s", "s < &3 / &2"},
					Conclusion: "«minimum»(p, q, s) ∈ «chart patch» ∧ " +
						"(∀y:A. " +
						"    y ∈ ⋃M.topology ⇒ " +
						"    «weighted distance»(M, ρ, c, p, q, s, «minimum»(p, q, s)) ≤ " +
						"    «weighted distance»(M, ρ, c, p, q, s, y))",
				},
				By(local))
			a.Take(a.TermAs[Set[A]]("«small neighborhood»"))
			a.Show(
				"the smaller open neighborhood has chord descent",
				SplitConjAll(
					Case(
						"it is open",
						By(openNeighborhood)),
					Case(
						"it contains the center",
						BySets(centerW, local, centerCore, centerMarginBall)),
					Case(
						"it lies in the minimizer chart neighborhood",
						BySets()),
					Case(
						"apply the projection bound to both endpoints in this neighborhood",
						Derive(func(b *Argument) {
							p := b.FixAs[A]("p")
							q := b.FixAs[A]("q")
							s := b.FixAs[Real]("s")
							inside := b.Assume()
							z := b.TermAs[A]("«minimum»(p, q, s)")
							endpoints := b.Have(
								"the endpoints are in the localization, patch, and core",
								"p ∈ L ∧ q ∈ L ∧ p ∈ «chart patch» ∧ q ∈ «chart patch» ∧ p ∈ «core» ∧ q ∈ «core»",
								BySets(inside, local))
							extended := b.Have(
								"the unit parameter lies in the extended minimizer interval",
								"-(&1 / &2) < s ∧ s < &3 / &2",
								ByArith(inside))
							minimum := b.Have(
								"the minimizer belongs to the patch and gives the weighted distance bound",
								"«minimum»(p, q, s) ∈ «chart patch» ∧ "+
									"(∀y:A. "+
									"    y ∈ ⋃M.topology ⇒ "+
									"    «weighted distance»(M, ρ, c, p, q, s, «minimum»(p, q, s)) ≤ "+
									"    «weighted distance»(M, ρ, c, p, q, s, y))",
								By(endpoints, extended, localMinimum.At(p, q, s)))
							y, comparisonPoint := b.ObtainAs[A](
								"select the chart competitor",
								"∃y:A. "+
									"    y ∈ «chart patch» ∧ "+
									"    ‖«feature mean»(p, q, s) - «feature vector»(y)‖_m ≤ S * «chord deficit»(p, q, s)",
								By(inside, endpoints, competitor.At(p, q, s)))
							carriers := b.Have(
								"the minimum and competitor are manifold points",
								"«minimum»(p, q, s) ∈ ⋃M.topology ∧ y ∈ ⋃M.topology",
								BySets(minimum, comparisonPoint))
							weightedRepresentation := b.Have(
								"the weighted chord distance is the feature average on the patch",
								Statement{
									Binders: "∀u:A.", Hypotheses: []string{"u ∈ «chart patch»"},
									Conclusion: "«weighted distance»(M, ρ, c, p, q, s, u) = «feature average»(p, q, u, s)",
								},
								Derive(func(d *Argument) {
									u := d.FixAs[A]("u")
									inPatch := d.Assume()
									d.Show(
										"use the squared feature distances to both endpoints",
										By(endpoints, inPatch, representation.At(p, u), representation.At(q, u)))
								}))
							minimumLaw := b.Have(
								"read the minimizing inequality on the manifold",
								Statement{
									Binders: "∀u:A.", Hypotheses: []string{"u ∈ ⋃M.topology"},
									Conclusion: "«weighted distance»(M, ρ, c, p, q, s, «minimum»(p, q, s)) ≤ " +
										"«weighted distance»(M, ρ, c, p, q, s, u)",
								},
								By(minimum))
							optimum := b.Have(
								"the same minimizing inequality holds for the feature averages",
								"«feature average»(p, q, «minimum»(p, q, s), s) ≤ «feature average»(p, q, y, s)",
								By(
									minimum,
									comparisonPoint,
									carriers,
									weightedRepresentation.At(z),
									weightedRepresentation.At(y),
									minimumLaw.At(y)))
							centerLaw := b.Have(
								"represent the chord distances from the center with the center subtracted",
								"∀u:A. u ∈ «chart patch» ⇒ «distance»(x, u) = «feature distance»(u, x) ^ 2",
								Derive(func(d *Argument) {
									u := d.FixAs[A]("u")
									inPatch := d.Assume()
									featureX := d.TermAs[Fun[Nat, Real]]("«feature vector»(x)")
									featureU := d.TermAs[Fun[Nat, Real]]("«feature vector»(u)")
									d.Show(
										"reverse the order of the feature norm",
										By(
											patchFacts,
											inPatch,
											representation.At(x, u),
											At(euclidean.DistSym, m, featureX, featureU),
											At(euclidean.VecDistDef, m, featureX, featureU),
											At(euclidean.VecDistDef, m, featureU, featureX)))
								}))
							inMarginBall := b.Have(
								"both endpoints are in the small chord ball",
								"«distance»(x, p) < h ^ 2 ∧ «distance»(x, q) < h ^ 2",
								BySets(inside, marginBallDef))
							firstRadius := b.Have(
								"the first endpoint satisfies the feature radius bound",
								"«feature distance»(p, x) ^ 2 ≤ h ^ 2",
								ByArith(endpoints, inMarginBall, centerLaw.At(p)))
							secondRadius := b.Have(
								"the second endpoint satisfies the feature radius bound",
								"«feature distance»(q, x) ^ 2 ≤ h ^ 2",
								ByArith(endpoints, inMarginBall, centerLaw.At(q)))
							projected := b.Have(
								"the minimizer’s squared feature distance is at most the endpoint average",
								"«feature distance»(«minimum»(p, q, s), x) ^ 2 ≤ «feature average»(p, q, x, s)",
								By(
									inside,
									featureSlopeNonnegative,
									marginBounds,
									comparisonPoint,
									optimum,
									firstRadius,
									secondRadius,
									At(ChordProjectionInSmallBall, m, b.TermAs[Fun[Nat, Real]]("«feature vector»(x)"),
										b.TermAs[Fun[Nat, Real]]("«feature vector»(p)"), b.TermAs[Fun[Nat, Real]]("«feature vector»(q)"),
										b.TermAs[Fun[Nat, Real]]("«feature vector»(«minimum»(p, q, s))"),
										b.TermAs[Fun[Nat, Real]]("«feature vector»(y)"), s, featureSlope, margin)))
							b.Show(
								"convert the feature estimate back to the chord distance",
								By(carriers, endpoints, minimum, projected, centerLaw.At(z), centerLaw.At(p), centerLaw.At(q)))
						}))))
		})
		return ctx.Theorem(headline, func(
			a *Argument, M *Expr[ManifoldOps[A]], ρ *Arrow2[Nat, A, Real],
			c *Arrow[Nat, Prod[Set[A], Fun2[A, Nat, Real]]], x *Expr[A], partition, carrier Fact,
		) {
			chartNeighborhood := a.Have(
				"the chord minimizer has a chart neighborhood at every manifold point",
				Statement{
					Binders: "∀u:A.", Hypotheses: []string{"u ∈ ⋃M.topology"},
					Conclusion: "∃W:set(A). ∃e:prod(set(A), A → num → real). u ∈ W ∧ «minimizer chart»(M, ρ, c, W, e)",
				},
				By(partition, At(ChordMinimizerMap.Inst[A](), M, ρ, c)))
			W, e, neighborhood := a.Obtain2As[Set[A], Prod[Set[A], Fun2[A, Nat, Real]]](
				"choose a minimizer chart around the center",
				"∃W:set(A). ∃e:prod(set(A), A → num → real). x ∈ W ∧ «minimizer chart»(M, ρ, c, W, e)",
				By(carrier, chartNeighborhood.At(x)))
			V, descent := a.ObtainAs[Set[A]](
				"on a smaller neighborhood the chord minimizer obeys the distance bound",
				"∃V:set(A). "+
					"    V ∈ M.topology ∧ "+
					"    x ∈ V ∧ "+
					"    V ⊆ W ∧ "+
					"    (∀p q:A. ∀s:real. p ∈ V ∧ q ∈ V ∧ &0 ≤ s ∧ s ≤ &1 ⇒ «descent»(p, q, s))",
				By(partition, carrier, neighborhood, At(nearbyDescent, M, ρ, c, x, W)))
			separation := a.Have(
				"the chord distance is bounded below away from a neighborhood",
				Statement{
					Binders: "∀p:A. ∀V:set(A).", Hypotheses: []string{"V ∈ M.topology", "p ∈ V"},
					Conclusion: "∃O:set(A). ∃δ:real. " +
						"    O ∈ M.topology ∧ " +
						"    p ∈ O ∧ " +
						"    O ⊆ V ∧ " +
						"    &0 < δ ∧ " +
						"    (∀u z:A. u ∈ O ∧ z ∈ ⋃M.topology ∧ z ∉ V ⇒ δ ≤ «distance»(u, z))",
				},
				By(partition, At(PartitionChordDistance.Inst[A](), M, ρ, c)))
			_, δ, gap := a.Obtain2As[Set[A], Real](
				"take a positive distance gap outside the descent neighborhood",
				"∃O:set(A). ∃δ:real. "+
					"    O ∈ M.topology ∧ "+
					"    x ∈ O ∧ "+
					"    O ⊆ V ∧ "+
					"    &0 < δ ∧ "+
					"    (∀u z:A. u ∈ O ∧ z ∈ ⋃M.topology ∧ z ∉ V ⇒ δ ≤ «distance»(u, z))",
				By(descent, separation.At(x, V)))
			outsideGap := a.Have(
				"specialize the lower distance bound at the center",
				"∀z:A. z ∈ ⋃M.topology ∧ z ∉ V ⇒ δ ≤ «distance»(x, z)",
				Derive(func(b *Argument) {
					z := b.FixAs[A]("z")
					outside := b.Assume()
					all := b.Have(
						"read the gap between the inner neighborhood and the complement",
						"∀u z:A. u ∈ O ∧ z ∈ ⋃M.topology ∧ z ∉ V ⇒ δ ≤ «distance»(u, z)",
						By(gap))
					b.Show(
						"the center belongs to the inner neighborhood",
						By(gap, outside, all.At(x, z)))
				}))
			descentLaw := a.Have(
				"read the local descent law at any two points of the neighborhood",
				"∀p q:A. ∀s:real. p ∈ V ∧ q ∈ V ∧ &0 ≤ s ∧ s ≤ &1 ⇒ «descent»(p, q, s)",
				By(descent))
			a.Take(δ)
			a.Take(W)
			a.Take(e)
			a.Show(
				"the gap radius gives open balls contained in the minimizer chart and preserved by the minimizer",
				SplitConjAll(
					Case(
						"the gap radius is positive",
						By(gap)),
					Case(
						"the minimizer neighborhood is open",
						By(neighborhood)),
					Case(
						"the minimizer neighborhood lies inside the chart domain",
						By(neighborhood)),
					Case(
						"the chart is compatible with the manifold",
						By(neighborhood)),
					Case(
						"the chart contains the strict chord minimizer",
						By(neighborhood)),
					Case(
						"the minimizer is smooth in the chart coordinates",
						By(neighborhood)),
					Case(
						"check any smaller positive radius",
						Derive(func(b *Argument) {
							r := b.FixAs[Real]("r")
							smaller := b.Assume()
							ballDef := At(ChordBallDef.Inst[A](), M, ρ, c, x, r)
							inside := b.Have(
								"points in the smaller chord ball belong to the descent neighborhood",
								"∀z:A. z ∈ «ball»(r) ⇒ z ∈ V",
								Derive(func(d *Argument) {
									z := d.FixAs[A]("z")
									inBall := d.Assume()
									data := d.Have(
										"a chord ball point has distance strictly below the radius",
										"z ∈ ⋃M.topology ∧ «distance»(x, z) < r",
										BySets(inBall, ballDef))
									d.Show(
										"an exterior point would have distance at least the gap",
										ByArith(smaller, data, outsideGap.At(z)))
								}))
							b.Show(
								"the smaller ball has the three asserted properties",
								SplitConjAll(
									Case(
										"the chord ball is open",
										By(partition, carrier, At(ChordBallOpen, M, ρ, c, x, r))),
									Case(
										"the ball lies in the chosen minimizer chart neighborhood",
										By(inside, descent, set_basic.SubsetDef)),
									Case(
										"the minimizer belongs to the same chord ball",
										Derive(func(d *Argument) {
											p := d.FixAs[A]("p")
											q := d.FixAs[A]("q")
											s := d.FixAs[Real]("s")
											endpoints := d.Assume()
											local := d.Have(
												"the endpoints lie in the descent neighborhood and the parameter is unit",
												"p ∈ V ∧ q ∈ V ∧ &0 ≤ s ∧ s ≤ &1",
												By(endpoints, inside.At(p), inside.At(q)))
											minimum := d.Have(
												"the local descent estimate applies to the minimizer",
												"«descent»(p, q, s)",
												By(local, descentLaw.At(p, q, s)))
											distances := d.Have(
												"both endpoint distances are strictly below the radius",
												"«distance»(x, p) < r ∧ «distance»(x, q) < r",
												BySets(endpoints, ballDef))
											strict := d.Have(
												"the weighted average stays strictly below the radius",
												"«distance»(x, «minimum»(p, q, s)) < r",
												Derive(func(e *Argument) {
													e.Cases(e.TermAs[Bool]("«distance»(x, p) ≤ «distance»(x, q)"))
													e.When(
														"the second endpoint has the larger distance",
														func(f *Argument, order Fact) {
															f.Show(
																"the average is at most the second distance",
																ByArith(local, minimum, distances, order))
														})
													e.Otherwise(
														"the first endpoint has the larger distance",
														func(f *Argument, order Fact) {
															f.Show(
																"the average is at most the first distance",
																ByArith(local, minimum, distances, order))
														})
												}))
											d.Show(
												"the minimizer is a manifold point at distance less than the radius",
												BySets(minimum, strict, ballDef))
										}))))
						}))))
		})
	}),
	Reading: "The radius bound is load-bearing: on a circle the ball whose radius " +
		"reaches round it is the whole circle, which lies in no chart and is not " +
		"contractible. Convexity is asked for s in [0, 1] only; the minimizer between " +
		"two points of the ball is unique and smooth because the ball lies in W.",
})}

// ScalarChordDeviationBound bounds the error of linear interpolation on the unit interval by the
// second derivative bound times half the product of the interpolation weights.
var ScalarChordDeviationBound = scalarChordDeviationBoundThm{family.Add(registry.ProofEntry{
	Name: "ScalarChordDeviationBound",
	Key:  "prop_a91144bac2f6a00",
	Build: family.Theorem(Statement{
		Binders: "∀f g h:(real → real). ∀B s:real.",
		Hypotheses: []string{
			"&0 ≤ B",
			"∀t:real. " +
				"    &0 ≤ t ∧ t ≤ &1 ⇒ " +
				"    real_derivative_at(f, t, g(t)) ∧ real_derivative_at(g, t, h(t)) ∧ |h(t)| ≤ B",
			"&0 ≤ s",
			"s ≤ &1",
		},
		Conclusion: "|«deviation»| ≤ «bound»",
		Abbrev: Abbrev{
			{Name: "deviation", Text: "f(s) - ((&1 - s) * f(&0) + s * f(&1))"},
			{Name: "bound", Text: "B / &2 * s * (&1 - s)"},
			{Name: "quadratic", Text: "λt:real. B / &2 * (t * t)"},
			{Name: "quadratic slope", Text: "λt:real. B / &2 * (t + t)"},
			{Name: "signed quadratic", Text: "λe t:real. e * f(t) + «quadratic»(t)"},
			{Name: "signed slope", Text: "λe t:real. e * g(t) + «quadratic slope»(t)"},
			{Name: "signed curvature", Text: "λe t:real. e * h(t) + B / &2 * (&1 + &1)"},
			{Name: "interpolation parameter", Text: "s * &1 + (&1 - s) * &0"},
		},
	}, func(
		a *Argument,
		f, g, h *Arrow[Real, Real],
		B, s *Expr[Real],
		_, derivatives, sNonnegative, sAtMostOne Fact,
	) {
		zero := a.TermAs[Real]("&0")
		one := a.TermAs[Real]("&1")
		unit := a.TermAs[Set[Real]]("⟦&0, &1⟧")
		halfBound := a.TermAs[Real]("B / &2")
		identity := a.TermAs[Fun[Real, Real]]("λt:real. t")
		quadratic := a.TermAs[Fun[Real, Real]]("«quadratic»")
		quadraticSlope := a.TermAs[Fun[Real, Real]]("«quadratic slope»")
		interval := a.Have(
			"the unit interval is an interval",
			"real_interval(⟦&0, &1⟧)",
			By(real_topology.ClosedIntervalIsInterval.At(zero, one)))
		sides := a.Have(
			"both signs of the deviation admit the same upper bound",
			"∀e:real. e = &1 ∨ e = -&1 ⇒ e * «deviation» ≤ «bound»",
			Derive(func(b *Argument) {
				e := b.FixAs[Real]("e")
				sign := b.Assume()
				perturbation := b.TermAs[Fun[Real, Real]]("«signed quadratic»(e)")
				slope := b.TermAs[Fun[Real, Real]]("«signed slope»(e)")
				curvature := b.TermAs[Fun[Real, Real]]("«signed curvature»(e)")
				derivativeData := b.Have(
					"the quadratic perturbation has nonnegative second derivative",
					Statement{
						Binders:    "∀t:real.",
						Hypotheses: []string{"t ∈ ⟦&0, &1⟧"},
						Conclusion: "real_derivative_at(«signed quadratic»(e), t, «signed slope»(e, t)) ∧ " +
							"real_derivative_at(«signed slope»(e), t, «signed curvature»(e, t)) ∧ " +
							"&0 ≤ «signed curvature»(e, t)",
					},
					Derive(func(c *Argument) {
						t := c.FixAs[Real]("t")
						inUnit := c.Assume()
						at := c.Have(
							"both derivatives and the curvature bound hold at this point",
							"real_derivative_at(f, t, g(t)) ∧ real_derivative_at(g, t, h(t)) ∧ |h(t)| ≤ B",
							By(derivatives.At(t), inUnit, real_topology.ClosedIntervalMembership.At(t, zero, one)))
						squareDerivative := c.Have(
							"differentiate the added quadratic",
							"real_derivative_at(«quadratic», t, «quadratic slope»(t))",
							ByArith(
								real_derivative.DerivativeId.At(t),
								real_derivative.DerivativeMul.At(identity, identity, t, one, one),
								real_derivative.DerivativeScale.At(c.TermAs[Fun[Real, Real]]("λu:real. u * u"),
									t, c.TermAs[Real]("t + t"), halfBound)))
						linearDerivative := c.Have(
							"differentiate the slope of the added quadratic",
							"real_derivative_at(«quadratic slope», t, B / &2 * (&1 + &1))",
							By(
								real_derivative.DerivativeId.At(t),
								real_derivative.DerivativeAdd.At(identity, identity, t, one, one),
								real_derivative.DerivativeScale.At(c.TermAs[Fun[Real, Real]]("λu:real. u + u"),
									t, c.TermAs[Real]("&1 + &1"), halfBound)))
						first := c.Have(
							"add the first derivatives of the two terms",
							"real_derivative_at(«signed quadratic»(e), t, «signed slope»(e, t))",
							By(
								at,
								squareDerivative,
								real_derivative.DerivativeScale.At(f, t, c.TermAs[Real]("g(t)"), e),
								real_derivative.DerivativeAdd.At(c.TermAs[Fun[Real, Real]]("λu:real. e * f(u)"),
									quadratic, t, c.TermAs[Real]("e * g(t)"), c.TermAs[Real]("«quadratic slope»(t)"))))
						second := c.Have(
							"add the second derivatives of the two terms",
							"real_derivative_at(«signed slope»(e), t, «signed curvature»(e, t))",
							By(
								at,
								linearDerivative,
								real_derivative.DerivativeScale.At(g, t, c.TermAs[Real]("h(t)"), e),
								real_derivative.DerivativeAdd.At(c.TermAs[Fun[Real, Real]]("λu:real. e * g(u)"),
									quadraticSlope, t, c.TermAs[Real]("e * h(t)"), c.TermAs[Real]("B / &2 * (&1 + &1)"))))
						c.Show(
							"the added curvature bounds the signed curvature from below",
							ByArith(first, second, sign, at))
					}))
				convex := b.Have(
					"the signed quadratic perturbation is convex",
					"real_convex_on(⟦&0, &1⟧, «signed quadratic»(e))",
					By(
						interval,
						derivativeData,
						real_convex.SecondDerivativeNonnegConvex.At(perturbation, slope, curvature, unit)))
				secantRule := b.Unfolded(convex, real_convex.RealConvexOnDef)
				secant := b.Have(
					"the convex perturbation lies below its secant",
					"«signed quadratic»(e, «interpolation parameter») ≤ "+
						"s * «signed quadratic»(e, &1) + (&1 - s) * «signed quadratic»(e, &0)",
					ByArith(
						secantRule.At(one, zero, s),
						sNonnegative,
						sAtMostOne,
						real_topology.ClosedIntervalMembership.At(zero, zero, one),
						real_topology.ClosedIntervalMembership.At(one, zero, one)))
				parameter := b.Have(
					"the weighted combination of the endpoints is s",
					"«interpolation parameter» = s",
					ByArith())
				b.Show(
					"subtract the quadratic terms from the secant bound",
					ByArith(secant, parameter))
			}))
		a.Show(
			"taking both signs gives the absolute error bound",
			ByArith(sides.At(one), sides.At(a.TermAs[Real]("-&1"))))
	}),
})}

// ChordBallOpen recognizes the chord ball as an open sublevel set of the distance from its center.
var ChordBallOpen = chordBallOpenThm{family.Add(registry.ProofEntry{
	Name: "ChordBallOpen",
	Key:  "prop_b2501b7716ca2a8b",
	Build: family.Theorem(Statement{
		Binders: "∀M:manifold_ops(A). " +
			"∀ρ:(num → A → real). " +
			"∀c:(num → prod(set(A), A → num → real)). " +
			"∀x:A. " +
			"∀r:real.",
		Hypotheses: []string{"chart_partition(M, ρ, c)", "x ∈ ⋃M.topology"},
		Conclusion: "chord_ball(M, ρ, c, x, r) ∈ M.topology",
		Abbrev: Abbrev{
			{Name: "joint distance", Text: "λv:prod(A, A). chord_distance⟨M.dim⟩(ρ, c, fst(v), snd(v))"},
			{Name: "center slice", Text: "λy:A. (x, y)"},
			{Name: "distance from center", Text: "λy:A. chord_distance⟨M.dim⟩(ρ, c, x, y)"},
		},
	}, func(
		a *Argument, M *Expr[ManifoldOps[A]], ρ *Arrow2[Nat, A, Real],
		c *Arrow[Nat, Prod[Set[A], Fun2[A, Nat, Real]]], x *Expr[A], r *Expr[Real], partition, center Fact,
	) {
		topology := a.TermAs[Set[Set[A]]]("M.topology")
		reals := a.TermAs[Set[Set[Real]]]("real_topology")
		joint := a.TermAs[Fun[Prod[A, A], Real]]("«joint distance»")
		slice := a.TermAs[Fun[A, Prod[A, A]]]("«center slice»")
		distanceFromCenter := a.TermAs[Fun[A, Real]]("«distance from center»")
		manifoldTopology := a.Have(
			"the manifold's opens form a topology",
			"is_topology(M.topology)",
			By(partition, ChartPartitionDef.At(M, ρ, c), smooth_manifold.SmoothManifoldTopology.At(M)))
		inclusion := a.Have(
			"the slice with first coordinate x is continuous",
			"continuous_map(M.topology, product_topology(M.topology, M.topology), «center slice»)",
			By(manifoldTopology, center, product_topology.SliceRightContinuous.At(topology, topology, x)))
		composition := a.Have(
			"compose the joint chord distance with the slice",
			"continuous_map(M.topology, real_topology, «joint distance» ∘ «center slice»)",
			By(
				partition,
				At(ChordDistanceContinuous, M, ρ, c),
				continuous.Compose.Read(inclusion).At(reals, joint)))
		distance := a.Have(
			"the resulting map is the chord distance from x",
			"continuous_map(M.topology, real_topology, «distance from center»)",
			By(composition, functions.ComposeApply.At(joint, slice), pairs.Fst, pairs.Snd))
		levels := a.Have(
			"the strict sublevel and superlevel sets are open",
			"∀a:real. "+
				"    {y:A | y ∈ ⋃M.topology ∧ «distance from center»(y) < a} ∈ M.topology ∧ "+
				"    {y:A | y ∈ ⋃M.topology ∧ a < «distance from center»(y)} ∈ M.topology",
			By(
				Normalized,
				manifoldTopology,
				distance,
				real_valued.ContinuousIntoRealIff.At(topology, distanceFromCenter)))
		a.Show(
			"the chord ball is the strict sublevel set at its radius",
			Simp(Fwd(ChordBallDef)),
			By(levels.At(r)))
	}),
})}

// SquaredNormChordIdentity expresses the weighted mean of two squared norms as
// the squared norm of the weighted mean plus the weighted squared difference.
var SquaredNormChordIdentity = squaredNormChordIdentityThm{family.Add(registry.ProofEntry{
	Name: "SquaredNormChordIdentity",
	Key:  "prop_588a669b210f0a5a",
	Build: family.Theorem("∀n:num. ∀u v:(num → real). ∀s:real. "+
		"    (&1 - s) * ‖u‖_n ^ 2 + s * ‖v‖_n ^ 2 = "+
		"    ‖(&1 - s) • u + s • v‖_n ^ 2 + s * (&1 - s) * ‖u - v‖_n ^ 2",
		func(a *Argument, n *Expr[Nat], u, v *Arrow[Nat, Real], s *Expr[Real]) {
			a.Show(
				"expand the squared norms by bilinearity and collect coefficients",
				Simp(
					Fwd(euclidean.NormPow2),
					Fwd(dot.AddLeft.Read(real_ring.CommRing)),
					Fwd(dot.AddRight.Read(real_ring.CommRing)),
					Fwd(dot.SubLeft.Read(real_ring.CommRing)),
					Fwd(dot.SubRight.Read(real_ring.CommRing)),
					Fwd(dot.SmulLeft.Read(real_ring.CommRing)),
					Fwd(dot.SmulRight.Read(real_ring.CommRing))),
				ByArith())
		}),
})}

// PartitionFeatureSmooth gives the smoothness of a partition feature, either a
// weighted chart coordinate or the weight carried alongside that chart.
var PartitionFeatureSmooth = partitionFeatureSmoothThm{family.Add(registry.ProofEntry{
	Name: "PartitionFeatureSmooth",
	Key:  "prop_5632f70fdac154b3",
	Build: family.Theorem(Statement{
		Binders: "∀M:manifold_ops(A). " +
			"∀ρ:(num → A → real). " +
			"∀c:(num → prod(set(A), A → num → real)). " +
			"∀i j:num.",
		Hypotheses: []string{"chart_partition(M, ρ, c)"},
		Conclusion: "smooth_manifold_function(M, «partition feature»(M.dim, ρ, c, i, j))",
		Abbrev: Abbrev{
			{Name: "partition feature", Text: "λn:num. " +
				"λρ:(num → A → real). " +
				"λc:(num → prod(set(A), A → num → real)). " +
				"λi j:num. " +
				"λx:A. " +
				"    COND(j < n, ρ(i, x) * snd(c(i), x, j), ρ(i, x))"},
		},
	}, func(
		a *Argument, M *Expr[ManifoldOps[A]], ρ *Arrow2[Nat, A, Real],
		c *Arrow[Nat, Prod[Set[A], Fun2[A, Nat, Real]]], i, j *Expr[Nat], partition Fact,
	) {
		a.Cases(a.TermAs[Bool]("j < M.dim"))
		a.When(
			"the index selects a weighted chart coordinate",
			func(b *Argument, coordinate Fact) {
				feature := b.Have(
					"the feature equals the weighted chart coordinate",
					"«partition feature»(M.dim, ρ, c, i, j) = λx:A. ρ(i, x) * snd(c(i), x, j)",
					Funext(),
					ByArith(coordinate))
				b.Show(
					"weighted chart coordinates are smooth",
					feature.Rw(),
					By(partition, At(WeightedChartCoordinateSmooth, M, ρ, c, i, j)))
			})
		a.Otherwise(
			"the index selects the partition weight",
			func(b *Argument, outside Fact) {
				feature := b.Have(
					"the feature equals the partition weight",
					"«partition feature»(M.dim, ρ, c, i, j) = ρ(i)",
					Funext(),
					ByArith(outside))
				b.Show(
					"the partition weights are smooth",
					feature.Rw(),
					By(partition, ChartPartitionDef.At(M, ρ, c)))
			})
	}),
})}

// PositiveWeightCoordinateBound controls coordinate separation by the feature
// separation when the weight at the first point is bounded away from zero.
var PositiveWeightCoordinateBound = positiveWeightCoordinateBoundThm{family.Add(registry.ProofEntry{
	Name: "PositiveWeightCoordinateBound",
	Key:  "prop_cc320e9d21f750af",
	Build: family.Theorem(Statement{
		Binders: "∀n m:num. ∀p q u v:(num → real). ∀a b e H:real.",
		Hypotheses: []string{
			"&0 < e", "e ≤ a", "&0 ≤ H", "|a - b| ≤ «feature separation»",
			"∀i:num. i < n ⇒ |q(i)| ≤ H ∧ |a * p(i) - b * q(i)| ≤ «feature separation»",
		},
		Conclusion: "‖q - p‖_n ≤ (&n * (&1 + H) / e) * «feature separation»",
		Abbrev: Abbrev{
			{Name: "feature separation", Text: "‖u - v‖_m"},
			{Name: "coordinate limit", Text: "(&1 + H) * «feature separation» / e"},
			{Name: "weighted difference", Text: "λi:num. a * p(i) - b * q(i)"},
			{Name: "weight correction", Text: "λi:num. (a - b) * q(i)"},
		},
	}, func(arg *Argument, n, m *Expr[Nat], p, q, u, v *Arrow[Nat, Real],
		a, b, e, H *Expr[Real], positive, floor, _, weights, coordinateBounds Fact,
	) {
		separation := arg.TermAs[Real]("«feature separation»")
		limit := arg.TermAs[Real]("«coordinate limit»")
		coordinates := arg.Have(
			"the difference in each coordinate is bounded by the feature separation",
			"∀i:num. i < n ⇒ |(q - p)(i)| ≤ «coordinate limit»",
			Derive(func(inner *Argument) {
				i := inner.FixAs[Nat]("i")
				within := inner.Assume()
				bounds := GroupPremises(within, coordinateBounds.At(i))
				weightDifference := inner.TermAs[Real]("a - b")
				qCoordinate := q.Apply(i)
				correction := inner.Have(
					"bound the contribution from the change of weight",
					"|«weight correction»(i)| ≤ «feature separation» * H",
					By(
						bounds,
						weights,
						real_sgn_abs.AbsMul.At(weightDifference, qCoordinate),
						real_sgn_abs.AbsNonneg.At(weightDifference),
						real_sgn_abs.AbsNonneg.At(qCoordinate),
						real_order_ring.LessEqMul2.At(inner.TermAs[Real]("|a - b|"), separation,
							inner.TermAs[Real]("|q(i)|"), H)))
				identity := inner.Have(
					"the first weight times the coordinate difference splits into two feature terms",
					"a * (q(i) - p(i)) = «weight correction»(i) - «weighted difference»(i)",
					ByArith())
				factor := inner.Have(
					"the first weight is positive and comes out of the absolute value",
					"a * |q(i) - p(i)| = |«weight correction»(i) - «weighted difference»(i)|",
					ByArith(
						positive,
						floor,
						identity,
						real_sgn_abs.AbsMul.At(a, inner.TermAs[Real]("q(i) - p(i)")),
						real_sgn_abs.AbsFixedIffNonneg.At(a)))
				scaled := inner.Have(
					"bound the difference multiplied by the first weight",
					"a * |q(i) - p(i)| ≤ (&1 + H) * «feature separation»",
					ByArith(
						bounds,
						correction,
						factor,
						real_sgn_abs.AbsTriangleSub.At(inner.TermAs[Real]("«weight correction»(i)"),
							inner.TermAs[Real]("«weighted difference»(i)"))))
				lowerScaled := inner.Have(
					"use the positive lower bound for the first weight",
					"e * |q(i) - p(i)| ≤ (&1 + H) * «feature separation»",
					ByArith(
						floor,
						scaled,
						real_sgn_abs.AbsNonneg.At(inner.TermAs[Real]("q(i) - p(i)")),
						real_order_ring.LessEqMulRight.At(e, a, inner.TermAs[Real]("|q(i) - p(i)|"))))
				upper := inner.Simplified(lowerScaled, Fwd(vec_space.VecSubDef))
				inner.Show(
					"divide by the positive lower bound",
					Simp(Fwd(vec_space.VecSubDef)),
					ByArith(positive, upper),
				)
			}))
		arg.Show(
			"combine the coordinate estimates into the norm bound",
			ByArith(coordinates, euclidean.CoordinateNormBound.At(arg.VecAs[Real, DimN]("q - p"), limit)))
	}),
})}

// ChordProjectionDistanceBound absorbs the error of a competitor near the chord
// into the same squared-distance deficit that the chord creates at the center.
var ChordProjectionDistanceBound = chordProjectionDistanceBoundThm{family.Add(registry.ProofEntry{
	Name: "ChordProjectionDistanceBound",
	Key:  "prop_c04cc7a0bd877c9a",
	Build: family.Theorem(Statement{
		Binders: "∀n:num. ∀a p q z w:(num → real). ∀s C:real.",
		Hypotheses: []string{
			"&0 ≤ s", "s ≤ &1", "&0 ≤ C",
			"«squared distance average»(n, p, q, z, s) ≤ «squared distance average»(n, p, q, w, s)",
			"«competitor residual» ≤ C * «deficit»",
			"C * (&2 * «center separation» + C * «deficit») ≤ &1",
		},
		Conclusion: "‖z - a‖_n ^ 2 ≤ «squared distance average»(n, p, q, a, s)",
		Abbrev: Abbrev{
			{Name: "chord mean", Text: "λp q:(num → real). λs:real. (&1 - s) • p + s • q"},
			{Name: "deficit", Text: "s * (&1 - s) * ‖p - q‖_n ^ 2"},
			{Name: "squared distance average", Text: "λn:num. λp q x:(num → real). λs:real. " +
				"    (&1 - s) * ‖p - x‖_n ^ 2 + s * ‖q - x‖_n ^ 2"},
			{Name: "mean", Text: "«chord mean»(p, q, s)"},
			{Name: "center separation", Text: "‖«mean» - a‖_n"},
			{Name: "competitor residual", Text: "‖«mean» - w‖_n"},
			{Name: "minimizer residual", Text: "‖«mean» - z‖_n"},
			{Name: "corrected radius", Text: "«center separation» + C * «deficit»"},
		},
	}, func(
		arg *Argument, n *Expr[Nat], a, p, q, z, w *Arrow[Nat, Real], s, C *Expr[Real],
		nonnegativeWeight, weightAtMostOne, nonnegativeCoefficient, minimizing, competitor, absorption Fact,
	) {
		variance := arg.Have(
			"the weighted squared distance splits into a squared residual and the same deficit",
			"∀b:(num → real). «squared distance average»(n, p, q, b, s) = ‖«mean» - b‖_n ^ 2 + «deficit»",
			Derive(func(body *Argument) {
				body.FixAs[Fun[Nat, Real]]("b")
				pShift := body.TermAs[Fun[Nat, Real]]("p - b")
				qShift := body.TermAs[Fun[Nat, Real]]("q - b")
				translation := body.Have(
					"translation commutes with the chord mean",
					"«mean» - b = «chord mean»(p - b, q - b, s)",
					Funext(),
					Simp(Fwd(vec_space.VecAddDef), Fwd(vec_space.VecSubDef), Fwd(vec_space.VecScalarMulDef)),
					ByArith())
				separation := body.Have(
					"translation leaves the chord difference unchanged",
					"(p - b) - (q - b) = p - q",
					Funext(),
					Simp(Fwd(vec_space.VecSubDef)),
					ByArith())
				body.Show(
					"apply the squared-norm chord identity at the translated endpoints",
					By(translation, separation, At(SquaredNormChordIdentity, n, pShift, qShift, s)))
			}))
		deficit := arg.TermAs[Real]("«deficit»")
		minLength := arg.TermAs[Real]("«minimizer residual»")
		compLength := arg.TermAs[Real]("«competitor residual»")
		squared := arg.Have(
			"cancel the common deficit from the minimizing inequality",
			"«minimizer residual» ^ 2 ≤ «competitor residual» ^ 2",
			By(
				minimizing,
				variance.At(z),
				variance.At(w),
				real_order_ring.LessEqAddRight.At(arg.TermAs[Real]("«minimizer residual» ^ 2"),
					arg.TermAs[Real]("«competitor residual» ^ 2"), deficit)))
		length := arg.Have(
			"the minimizing residual is at most the competitor’s residual",
			"«minimizer residual» ≤ «competitor residual»",
			By(
				squared,
				euclidean.NormNonneg.At(arg.VecAs[Real, DimN]("«mean» - z")),
				euclidean.NormNonneg.At(arg.VecAs[Real, DimN]("«mean» - w")),
				real_pow.AbsLessEqIffPowTwoLessEq.At(minLength, compLength),
				real_sgn_abs.AbsFixedIffNonneg.At(minLength),
				real_sgn_abs.AbsFixedIffNonneg.At(compLength)))
		centerOffset := arg.VecAs[Real, DimN]("«mean» - a")
		minimumOffset := arg.VecAs[Real, DimN]("z - «mean»")
		mean := arg.VecAs[Real, DimN]("«mean»")
		zVec := arg.VecAs[Real, DimN]("z")
		orientation := arg.Have(
			"reverse the minimizing residual for the triangle inequality",
			"‖z - «mean»‖_n = «minimizer residual»",
			By(
				euclidean.VecDistDef.At(zVec, mean),
				euclidean.VecDistDef.At(mean, zVec),
				euclidean.DistSym.At(zVec, mean)))
		trianglePath := arg.Have(
			"the chord mean joins the center to the minimizer by two displacements",
			"«mean» - a + (z - «mean») = z - a",
			Funext(),
			Simp(Fwd(vec_space.VecAddDef), Fwd(vec_space.VecSubDef)),
			ByArith())
		triangle := arg.Have(
			"the minimizer is within the corrected radius",
			"‖z - a‖_n ≤ «corrected radius»",
			ByArith(
				length,
				competitor,
				orientation,
				trianglePath,
				euclidean.NormTriangle.At(centerOffset, minimumOffset)))
		weights := arg.Have(
			"the product of the interpolation weights is nonnegative",
			"&0 ≤ s * (&1 - s)",
			ByArith(nonnegativeWeight, weightAtMostOne))
		deficitNonnegative := arg.Have(
			"the squared chord deficit is nonnegative",
			"&0 ≤ «deficit»",
			ByArith(
				weights,
				euclidean.NormNonneg.At(arg.VecAs[Real, DimN]("p - q")),
				real_pow.PowNonneg.At(arg.TermAs[Real]("‖p - q‖_n"), arg.TermAs[Nat]("2"))))
		correctedNonnegative := arg.Have(
			"the corrected radius is nonnegative",
			"&0 ≤ «corrected radius»",
			ByArith(nonnegativeCoefficient, deficitNonnegative, euclidean.NormNonneg.At(centerOffset)))
		zLength := arg.TermAs[Real]("‖z - a‖_n")
		corrected := arg.TermAs[Real]("«corrected radius»")
		capped := arg.Have(
			"square the corrected radius bound",
			"‖z - a‖_n ^ 2 ≤ «corrected radius» ^ 2",
			By(
				triangle,
				correctedNonnegative,
				euclidean.NormNonneg.At(arg.VecAs[Real, DimN]("z - a")),
				real_pow.AbsLessEqIffPowTwoLessEq.At(zLength, corrected),
				real_sgn_abs.AbsFixedIffNonneg.At(zLength),
				real_sgn_abs.AbsFixedIffNonneg.At(corrected)))
		coefficient := arg.TermAs[Real]("C * (&2 * «center separation» + C * «deficit»)")
		scaled := arg.Have(
			"the correction consumes at most the squared chord deficit",
			"C * (&2 * «center separation» + C * «deficit») * «deficit» ≤ «deficit»",
			ByArith(
				absorption,
				deficitNonnegative,
				real_order_ring.LessEqMulRight.At(coefficient, arg.TermAs[Real]("&1"), deficit)))
		absorbed := arg.Have(
			"the corrected squared radius is at most the weighted squared distance",
			"«corrected radius» ^ 2 ≤ «center separation» ^ 2 + «deficit»",
			ByArith(scaled))
		arg.Show(
			"combine the squared radius bounds and the translated chord identity",
			By(
				capped,
				absorbed,
				variance.At(a),
				real_construction.LessEqTrans.At(
					arg.TermAs[Real]("‖z - a‖_n ^ 2"),
					arg.TermAs[Real]("«corrected radius» ^ 2"),
					arg.TermAs[Real]("«center separation» ^ 2 + «deficit»"))))
	}),
})}

// ChordDistanceFeaturePrefix gives a finite Euclidean representation of the chord distance when
// both points have no active weights after the cutoff. Each chart contributes its weight and
// its weighted coordinates.
var ChordDistanceFeaturePrefix = chordDistanceFeaturePrefixThm{family.Add(registry.ProofEntry{
	Name: "ChordDistanceFeaturePrefix",
	Key:  "prop_44d5b1fe6a00e83d",
	Build: family.Theorem(Statement{
		Binders: "∀M:manifold_ops(A). " +
			"∀ρ:(num → A → real). " +
			"∀c:(num → prod(set(A), A → num → real)). " +
			"∀N:num.",
		Conclusion: "∃m:num. ∃g:(num → prod(num, num)). " +
			"    injective_on({j:num | j < m}, g) ∧ " +
			"    image(g, {j:num | j < m}) = «feature labels» ∧ " +
			"    (∀x y:A. " +
			"        (∀i:num. N ≤ i ⇒ ρ(i, x) = &0 ∧ ρ(i, y) = &0) ⇒ " +
			"        chord_distance⟨M.dim⟩(ρ, c, x, y) = " +
			"        ‖«feature vector»(g, x) - «feature vector»(g, y)‖_m ^ 2)",
		Abbrev: Abbrev{
			{Name: "chart indices", Text: "{i:num | i < N}"},
			{Name: "chart coordinates", Text: "{j:num | j < M.dim}"},
			{Name: "feature slots", Text: "{j:num | j < suc(M.dim)}"},
			{Name: "feature labels", Text: "set_cross(«chart indices», «feature slots»)"},
			{Name: "feature count", Text: "card(«feature labels»)"},
			{Name: "feature indices", Text: "{i:num | i < «feature count»}"},
			{Name: "partition feature", Text: "λn:num. " +
				"λρ:(num → A → real). " +
				"λc:(num → prod(set(A), A → num → real)). " +
				"λi j:num. " +
				"λx:A. " +
				"    COND(j < n, ρ(i, x) * snd(c(i), x, j), ρ(i, x))"},
			{Name: "feature vector", Text: "λg:(num → prod(num, num)). λx:A. λj:num. " +
				"    «partition feature»(M.dim, ρ, c, fst(g(j)), snd(g(j)), x)"},
			{Name: "squared difference", Text: "λa b:real. (a - b) * (a - b)"},
			{Name: "feature square", Text: "λx y:A. λi j:num. " +
				"    «squared difference»(«partition feature»(M.dim, ρ, c, i, j, x), " +
				"        «partition feature»(M.dim, ρ, c, i, j, y))"},
			{Name: "weight square", Text: "λx y:A. λi:num. «squared difference»(ρ(i, x), ρ(i, y))"},
			{Name: "coordinate square", Text: "λx y:A. λi j:num. " +
				"    «squared difference»(ρ(i, x) * snd(c(i), x, j), ρ(i, y) * snd(c(i), y, j))"},
			{Name: "distance block", Text: "λx y:A. λi:num. " +
				"    «weight square»(x, y, i) + Σ_{j<M.dim} «coordinate square»(x, y, i, j)"},
			{Name: "feature block", Text: "λx y:A. λi:num. Σ_{j<suc(M.dim)} «feature square»(x, y, i, j)"},
			{Name: "label square", Text: "λx y:A. λl:prod(num, num). «feature square»(x, y, fst(l), snd(l))"},
		},
	}, func(
		a *Argument, M *Expr[ManifoldOps[A]], ρ *Arrow2[Nat, A, Real],
		c *Arrow[Nat, Prod[Set[A], Fun2[A, Nat, Real]]], N *Expr[Nat],
	) {
		chartIndices := a.TermAs[Set[Nat]]("«chart indices»")
		coordinates := a.TermAs[Set[Nat]]("«chart coordinates»")
		slots := a.TermAs[Set[Nat]]("«feature slots»")
		labels := a.TermAs[Set[Prod[Nat, Nat]]]("«feature labels»")
		count := a.TermAs[Nat]("«feature count»")
		indices := a.TermAs[Set[Nat]]("«feature indices»")
		dimension := a.TermAs[Nat]("M.dim")
		finiteCharts := a.Have(
			"there are finitely many retained chart weights",
			"finite(«chart indices»)",
			By(num_segment.FiniteBelowStrict.At(N)))
		finiteSlots := a.Have(
			"each chart has one slot for the weight and finitely many coordinates",
			"finite(«feature slots»)",
			By(num_segment.FiniteBelowStrict.At(a.TermAs[Nat]("suc(M.dim)"))))
		finiteLabels := a.Have(
			"the product of the chart and slot sets is finite",
			"finite(«feature labels»)",
			By(finiteCharts, finiteSlots, finite_set.FiniteProduct.At(chartIndices, slots)))
		g, enumeration := a.ObtainAs[Fun[Nat, Prod[Nat, Nat]]](
			"number the feature labels without repetition",
			"∃g:(num → prod(num, num)). "+
				"    (∀i:num. i < «feature count» ⇒ g(i) ∈ «feature labels») ∧ "+
				"    (∀l:prod(num, num). l ∈ «feature labels» ⇒ ∃i:num. i < «feature count» ∧ g(i) = l) ∧ "+
				"    injective_on(«feature indices», g)",
			By(finiteLabels, num_segment.FiniteEnumeration.At(labels)))
		image := a.Have(
			"the enumerated labels exhaust the feature slots",
			"image(g, «feature indices») = «feature labels»",
			BySets(enumeration))
		a.Take(count)
		a.Take(g)
		a.Show(
			"the enumeration gives the feature representation",
			SplitConjAll(
				Case(
					"the numbering is injective",
					By(enumeration)),
				Case(
					"every label is reached",
					By(image)),
				Case(
					"the chord distance is the squared norm in feature coordinates",
					Derive(func(b *Argument) {
						x := b.FixAs[A]("x")
						y := b.FixAs[A]("y")
						tails := b.Assume()
						prefix := b.Have(
							"the vanishing tails reduce the distance to the retained chart blocks",
							"chord_distance⟨M.dim⟩(ρ, c, x, y) = Σ_{i<N} «distance block»(x, y, i)",
							By(tails, At(ChordDistanceFinitePrefix, M, ρ, c, x, y, N)))
						lastSlot := b.Have(
							"the final slot adjoins the weight to the coordinate prefix",
							"«feature slots» = insert(M.dim, «chart coordinates»)",
							BySets(num_segment.BelowStrictClauses))
						blocks := b.Have(
							"each feature block has exactly its distance block’s squared terms",
							"∀i:num. «feature block»(x, y, i) = «distance block»(x, y, i)",
							Derive(func(d *Argument) {
								d.FixAs[Nat]("i")
								last := d.Have(
									"the weight slot is outside the coordinate prefix",
									"M.dim ∉ «chart coordinates»",
									ByArith())
								split := d.Have(
									"separate the weight slot from the sum over chart coordinates",
									"«feature block»(x, y, i) = "+
										"«feature square»(x, y, i, M.dim) + Σ_{j<M.dim} «feature square»(x, y, i, j)",
									lastSlot.Rw(),
									By(last, num_segment.FiniteBelowStrict.At(dimension), real_sum.Clauses))
								weight := d.Have(
									"the final slot squares the difference between the weights",
									"«feature square»(x, y, i, M.dim) = «weight square»(x, y, i)",
									ByArith())
								weighted := d.Have(
									"earlier slots square the differences of the weighted coordinates",
									"∀j:num. j ∈ «chart coordinates» ⇒ «feature square»(x, y, i, j) = «coordinate square»(x, y, i, j)",
									Derive(func(e *Argument) {
										e.FixAs[Nat]("j")
										within := e.Assume()
										e.Show(
											"read the weighted-coordinate branch of the feature",
											ByArith(within))
									}))
								coordinateSum := d.Have(
									"sum the weighted coordinate differences",
									"(Σ_{j<M.dim} «feature square»(x, y, i, j)) = Σ_{j<M.dim} «coordinate square»(x, y, i, j)",
									By(
										weighted,
										real_sum.Congruence.At(coordinates, d.TermAs[Fun[Nat, Real]]("«feature square»(x, y, i)"),
											d.TermAs[Fun[Nat, Real]]("«coordinate square»(x, y, i)"))))
								d.Show(
									"add the weight and coordinate sums",
									ByArith(split, weight, coordinateSum))
							}))
						gathered := b.Have(
							"the retained chart blocks agree with the sums over the feature slots",
							"(Σ_{i<N} «feature block»(x, y, i)) = Σ_{i<N} «distance block»(x, y, i)",
							By(
								blocks,
								real_sum.CongruenceEverywhere.At(
									chartIndices,
									b.TermAs[Fun[Nat, Real]]("«feature block»(x, y)"),
									b.TermAs[Fun[Nat, Real]]("«distance block»(x, y)"))))
						features := b.TermAs[Fun2[Nat, Nat, Real]]("«feature square»(x, y)")
						labelSquares := b.TermAs[Fun[Prod[Nat, Nat], Real]]("«label square»(x, y)")
						flattened := b.Have(
							"gather the double sum over the product of the chart and slot sets",
							"(Σ_{i<N} «feature block»(x, y, i)) = Σ_{l∈«feature labels»} «label square»(x, y, l)",
							Unfold(real_sum.RealSumDef),
							By(
								finiteCharts,
								finiteSlots,
								real_ring.MonoidalAdd,
								monoidal.Fubini.At(b.TermAs[Op[Real]]("real_add"), chartIndices,
									b.TermAs[Fun[Nat, Set[Nat]]]("λi:num. «feature slots»"), features),
								set_product.SetCrossDef.At(chartIndices, slots),
								pairs.PairedLambda.At(features)))
						indexed := b.Have(
							"reindex the feature squares by their numbers",
							"(Σ_{l∈«feature labels»} «label square»(x, y, l)) = "+
								"Σ_{j<«feature count»} «label square»(x, y, g(j))",
							By(
								enumeration,
								image,
								real_sum.Image.At(indices, g, labelSquares),
								functions.ComposeApply.At(labelSquares, g)))
						square := b.Have(
							"the sum of the indexed squares is the Euclidean norm squared",
							"‖«feature vector»(g, x) - «feature vector»(g, y)‖_(«feature count») ^ 2 = "+
								"Σ_{j<«feature count»} «label square»(x, y, g(j))",
							Simp(Fwd(euclidean.NormPow2), Fwd(euclidean.DotIsSum), Fwd(vec_space.VecSubDef)),
							Basic())
						b.Show(
							"combine the distance formula with the labeled feature sum",
							By(prefix, gathered, flattened, indexed, square))
					})),
			))
	}),
})}

// SmoothVectorChordDeviationBound controls the distance between the image of a segment and
// the chord between the images of its endpoints, uniformly on a compact convex subset.
var SmoothVectorChordDeviationBound = smoothVectorChordDeviationBoundThm{family.Add(registry.ProofEntry{
	Name: "SmoothVectorChordDeviationBound",
	Key:  "prop_68ba0f81d9b72957",
	Build: family.Sections(Statement{
		Binders: "∀n m:num. ∀U K:set(num → real). ∀F:((num → real) → num → real).",
		Hypotheses: []string{"U ∈ euclidean_topology(n)", "K ⊆ U", "convex(K)",
			"compact_in(euclidean_topology(n), K)",
			"∀i:num. i < m ⇒ vec_smooth_on⟨n⟩(U, λv:(num → real). F(v, i))"},
		Conclusion: "∃C:real. " +
			"    &0 ≤ C ∧ " +
			"    (∀p q:(num → real). ∀s:real. " +
			"        p ∈ K ∧ q ∈ K ∧ &0 ≤ s ∧ s ≤ &1 ⇒ " +
			"        ‖F(«linear interpolation»(p, q, s)) - «linear interpolation»(F(p), F(q), s)‖_m ≤ " +
			"        C * «interpolation scale»(p, q, s))",
		Abbrev: Abbrev{
			{Name: "linear interpolation", Text: "λp q:(num → real). λs:real. (&1 - s) • p + s • q"},
			{Name: "interpolation scale", Text: "λp q:(num → real). λs:real. s * (&1 - s) * ‖q - p‖_n ^ 2"},
			{Name: "direction", Text: "q - p"},
			{Name: "line", Text: "λt:real. p + t • «direction»"},
			{Name: "line value", Text: "λt:real. f(«line»(t))"},
			{Name: "first partial", Text: "λj:num. λt:real. partial_derivative(f, j, «line»(t))"},
			{Name: "second partial", Text: "λj i:num. λt:real. " +
				"    partial_derivative(partial_derivative(f, j), i, «line»(t))"},
			{Name: "partial slope", Text: "λj:num. λt:real. " +
				"    Σ_{i<n} «second partial»(j, i, t) * «direction»(i)"},
			{Name: "line slope", Text: "λt:real. Σ_{j<n} «first partial»(j, t) * «direction»(j)"},
			{Name: "line curvature", Text: "λt:real. Σ_{j<n} «direction»(j) * «partial slope»(j, t)"},
			{Name: "curvature bound", Text: "&n * &n * B * ‖«direction»‖_n ^ 2"},
			{Name: "hessian entry", Text: "λf:((num → real) → real). λi j:num. λu:(num → real). " +
				"    partial_derivative(partial_derivative(f, i), j, u)"},
			{Name: "scalar deviation", Text: "λf:((num → real) → real). λp q:(num → real). λs:real. " +
				"    f(«linear interpolation»(p, q, s)) - ((&1 - s) * f(p) + s * f(q))"},
			{Name: "feature coordinate", Text: "λi:num. λv:(num → real). F(v, i)"},
			{Name: "scalar interpolation law", Text: "λi:num. λC:real. ∀p q:(num → real). ∀s:real. " +
				"    p ∈ K ∧ q ∈ K ∧ &0 ≤ s ∧ s ≤ &1 ⇒ " +
				"    |«scalar deviation»(«feature coordinate»(i), p, q, s)| ≤ C * «interpolation scale»(p, q, s)"},
			{Name: "feature errors", Text: "F(«linear interpolation»(p, q, s)) - " +
				"«linear interpolation»(F(p), F(q), s)"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		derivativeSum := ctx.Lemma(Statement{
			Binders:    "∀F:(num → real → real). ∀G:(num → real). ∀n:num. ∀x:real.",
			Hypotheses: []string{"∀k:num. k < n ⇒ real_derivative_at(F(k), x, G(k))"},
			Conclusion: "real_derivative_at(λt:real. Σ_{k<n} F(k, t), x, Σ_{k<n} G(k))",
		}, func(
			a *Argument,
			F *Arrow2[Nat, Real, Real],
			G *Arrow[Nat, Real],
			n *Expr[Nat],
			x *Expr[Real],
			termwise Fact,
		) {
			a.Cases(a.TermAs[Bool]("n = 0"))
			a.When(
				"the prefix is empty",
				func(b *Argument, zero Fact) {
					empty := b.Have(
						"the zero-length prefix has no indices",
						"{k:num | k < n} = ∅⟨A:num⟩",
						ByArith(zero, num_segment.BelowStrict.At(n)))
					b.Show(
						"the empty sum is constant with derivative zero",
						empty.Rw(),
						Simp(Fwd(real_sum.Clauses)),
						By(real_derivative.DerivativeConst.At(b.TermAs[Real]("&0"), x)))
				})
			a.Otherwise(
				"the prefix is the interval from zero to its last index",
				func(b *Argument, positive Fact) {
					interval := b.Have(
						"the nonempty prefix is the closed index interval",
						"{k:num | k < n} = 0 .. n - 1",
						ByArith(positive, num_segment.BelowStrict.At(n)))
					derivatives := b.Have(
						"the derivatives are available through the last index",
						"∀k:num. k ≤ n - 1 ⇒ real_derivative_at(F(k), x, G(k))",
						Derive(func(d *Argument) {
							k := d.FixAs[Nat]("k")
							inside := d.Assume()
							d.Show(
								"every index through the last is below n",
								ByArith(positive, inside, termwise.At(k)))
						}))
					b.Show(
						"differentiate the sum over the closed index interval",
						interval.Rw(),
						By(derivatives, real_derivative.DerivativeSum.At(F, G, b.TermAs[Nat]("n - 1"), x)))
				})
		})
		boundedSum := ctx.Lemma(Statement{
			Binders:    "∀n:num. ∀f:(num → real). ∀D:real.",
			Hypotheses: []string{"∀i:num. i < n ⇒ |f(i)| ≤ D"},
			Conclusion: "|Σ_{i<n} f(i)| ≤ &n * D",
		}, func(a *Argument, n *Expr[Nat], f *Arrow[Nat, Real], D *Expr[Real], pointwise Fact) {
			prefix := a.TermAs[Set[Nat]]("{i:num | i < n}")
			count := a.Have(
				"the prefix has n indices",
				"card({i:num | i < n}) = n",
				By(num_segment.HasSizeBelowStrict.At(n), cardinality.HasSizeDef.At(prefix, n)))
			a.Show(
				"sum the uniform bounds on the terms",
				BySets(
					pointwise,
					count,
					num_segment.FiniteBelowStrict.At(n),
					real_sum.TriangleBound.At(prefix, f, D)))
		})
		boundedProduct := ctx.Lemma(Statement{
			Binders:    "∀a b A B:real.",
			Hypotheses: []string{"|a| ≤ A", "|b| ≤ B"},
			Conclusion: "|a * b| ≤ A * B",
		}, func(arg *Argument, a, b, A, B *Expr[Real], left, right Fact) {
			arg.Show(
				"multiply the two nonnegative absolute values",
				By(
					Normalized,
					left,
					right,
					real_sgn_abs.AbsMul.At(a, b),
					real_sgn_abs.AbsNonneg.At(a),
					real_sgn_abs.AbsNonneg.At(b),
					real_order_ring.LessEqMul2.At(arg.TermAs[Real]("|a|"), A, arg.TermAs[Real]("|b|"), B)))
		})
		hessianDeviation := ctx.Lemma(Statement{
			Binders: "∀n:num. " +
				"∀U K:set(num → real). " +
				"∀f:((num → real) → real). " +
				"∀B:real. " +
				"∀p q:(num → real). " +
				"∀s:real.",
			Hypotheses: []string{
				"U ∈ euclidean_topology(n)",
				"K ⊆ U",
				"convex(K)",
				"vec_smooth_on⟨n⟩(U, f)",
				"&0 ≤ B",
				"∀i j:num. i < n ∧ j < n ⇒ ∀u:(num → real). u ∈ K ⇒ |«hessian entry»(f, i, j, u)| ≤ B",
				"p ∈ K",
				"q ∈ K",
				"&0 ≤ s",
				"s ≤ &1",
			},
			Conclusion: "|«scalar deviation»(f, p, q, s)| ≤ &n * &n * B / &2 * «interpolation scale»(p, q, s)",
		}, func(
			a *Argument, n *Expr[Nat], U, K *Expr[Set[Fun[Nat, Real]]], f *Arrow[Fun[Nat, Real], Real],
			B *Expr[Real], p, q *Arrow[Nat, Real], s *Expr[Real], open, contained, convexK, smooth, nonnegative,
			hessian, pInK, qInK, sNonnegative, sAtMostOne Fact,
		) {
			direction := a.TermAs[Fun[Nat, Real]]("«direction»")
			length := a.TermAs[Real]("‖«direction»‖_n")
			curvatureBound := a.TermAs[Real]("«curvature bound»")
			lineValue := a.TermAs[Fun[Real, Real]]("«line value»")
			lineSlope := a.TermAs[Fun[Real, Real]]("«line slope»")
			lineCurvature := a.TermAs[Fun[Real, Real]]("«line curvature»")
			vectors := a.Have(
				"both endpoints are vectors in the input dimension",
				"vec⟨n⟩(p) ∧ vec⟨n⟩(q)",
				By(open, contained, pInK, qInK, euclidean_topology.OpenSubsetSpace.At(n, U), set_basic.SubsetDef))
			directionVector := a.Have(
				"the displacement is a vector in the input dimension",
				"vec⟨n⟩(«direction»)",
				By(vectors, At(vec_space.VecSub.Read(real_ring.CommRing), n, q, p)))
			segment := a.Have(
				"the line at a unit parameter is the affine interpolation",
				"∀t:real. «line»(t) = «linear interpolation»(p, q, t)",
				StripQuant(),
				Funext(),
				Simp(Fwd(vec_space.VecAddDef), Fwd(vec_space.VecSubDef), Fwd(vec_space.VecScalarMulDef)),
				ByArith())
			segmentInK := a.Have(
				"the unit segment stays in the convex set",
				"∀t:real. &0 ≤ t ∧ t ≤ &1 ⇒ «line»(t) ∈ K",
				Derive(func(b *Argument) {
					t := b.FixAs[Real]("t")
					unit := b.Assume()
					law := b.Have(
						"the convex set contains the affine combinations of its points",
						"∀u v:(num → real). ∀t:real. u ∈ K ∧ v ∈ K ∧ &0 ≤ t ∧ t ≤ &1 ⇒ «linear interpolation»(u, v, t) ∈ K",
						By(convexK, convex.Segment.At(K)))
					b.Show(
						"apply convexity to these endpoints",
						By(pInK, qInK, unit, segment.At(t), law.At(p, q, t)))
				}))
			normNonnegative := a.Have(
				"the direction norm is nonnegative",
				"&0 ≤ ‖«direction»‖_n",
				By(euclidean.NormNonneg.At(a.VecAs[Real, DimN]("«direction»"))))
			curvatureNonnegative := a.Have(
				"the curvature bound is nonnegative",
				"&0 ≤ «curvature bound»",
				ByArith(nonnegative, normNonnegative))
			derivatives := a.Have(
				"the line restriction has bounded second derivative on the unit interval",
				Statement{
					Binders: "∀t:real.", Hypotheses: []string{"&0 ≤ t ∧ t ≤ &1"},
					Conclusion: "real_derivative_at(«line value», t, «line slope»(t)) ∧ " +
						"real_derivative_at(«line slope», t, «line curvature»(t)) ∧ " +
						"|«line curvature»(t)| ≤ «curvature bound»",
				},
				Derive(func(b *Argument) {
					t := b.FixAs[Real]("t")
					unit := b.Assume()
					point := b.TermAs[Fun[Nat, Real]]("«line»(t)")
					inK := b.Have(
						"the segment point is in the convex set",
						"«line»(t) ∈ K",
						By(unit, segmentInK.At(t)))
					inU := b.Have(
						"the segment point is in the open domain",
						"«line»(t) ∈ U",
						By(inK, contained, set_basic.SubsetDef))
					first := b.Have(
						"differentiate the function along the segment",
						"real_derivative_at(«line value», t, «line slope»(t))",
						By(
							open,
							smooth,
							vectors,
							directionVector,
							inU,
							vec_smooth.SmoothOnDef.At(n, U, f),
							At(vec_smooth.ScalarDerivativeAlongLine, n, U, f, p, direction, t)))
					termwise := b.Have(
						"differentiate each summand of the directional derivative",
						Statement{
							Binders: "∀j:num.", Hypotheses: []string{"j < n"},
							Conclusion: "real_derivative_at(λv:real. «first partial»(j, v) * «direction»(j), " +
								"    t, " +
								"    «direction»(j) * «partial slope»(j, t))",
						},
						Derive(func(d *Argument) {
							j := d.FixAs[Nat]("j")
							within := d.Assume()
							partial := d.TermAs[Fun[Fun[Nat, Real], Real]]("partial_derivative(f, j)")
							partialSmooth := d.Have(
								"the first partial is smooth in the chart",
								"vec_smooth_on⟨n⟩(U, partial_derivative(f, j))",
								By(smooth, within, vec_smooth.SmoothPartial.At(n, U, f, j)))
							inner := d.Have(
								"differentiate the first partial along the segment",
								"real_derivative_at(«first partial»(j), t, «partial slope»(j, t))",
								By(
									open,
									partialSmooth,
									vectors,
									directionVector,
									inU,
									vec_smooth.SmoothOnDef.At(n, U, partial),
									At(vec_smooth.ScalarDerivativeAlongLine, n, U, partial, p, direction, t)))
							coefficient := d.TermAs[Real]("«direction»(j)")
							d.Show(
								"the coordinate of the direction is constant along the segment",
								ByArith(
									inner,
									real_derivative.DerivativeConst.At(coefficient, t),
									real_derivative.DerivativeMul.At(d.TermAs[Fun[Real, Real]]("«first partial»(j)"),
										d.TermAs[Fun[Real, Real]]("λv:real. «direction»(j)"), t,
										d.TermAs[Real]("«partial slope»(j, t)"), d.TermAs[Real]("&0"))))
						}))
					second := b.Have(
						"sum the derivatives of the coordinate terms",
						"real_derivative_at(«line slope», t, «line curvature»(t))",
						By(
							termwise,
							At(derivativeSum,
								b.TermAs[Fun2[Nat, Real, Real]]("λj:num. λv:real. «first partial»(j, v) * «direction»(j)"),
								b.TermAs[Fun[Nat, Real]]("λj:num. «direction»(j) * «partial slope»(j, t)"), n, t)))
					outerTerms := b.Have(
						"bound each term of the second directional derivative",
						Statement{
							Binders: "∀j:num.", Hypotheses: []string{"j < n"},
							Conclusion: "|«direction»(j) * «partial slope»(j, t)| ≤ " +
								"‖«direction»‖_n * (&n * (B * ‖«direction»‖_n))",
						},
						Derive(func(d *Argument) {
							j := d.FixAs[Nat]("j")
							within := d.Assume()
							innerTerms := d.Have(
								"bound the terms of the differentiated first partial",
								"∀i:num. i < n ⇒ |«second partial»(j, i, t) * «direction»(i)| ≤ B * ‖«direction»‖_n",
								Derive(func(e *Argument) {
									i := e.FixAs[Nat]("i")
									inside := e.Assume()
									e.Show(
										"multiply the Hessian-entry bound and the direction coordinate bound",
										By(
											within,
											inside,
											inK,
											hessian.At(j, i, point),
											euclidean.ComponentLeNorm.At(i, e.VecAs[Real, DimN]("«direction»")),
											At(boundedProduct, e.TermAs[Real]("«second partial»(j, i, t)"),
												e.TermAs[Real]("«direction»(i)"), B, length)))
								}))
							innerBound := d.Have(
								"the inner sum has at most n times the term bound",
								"|«partial slope»(j, t)| ≤ &n * (B * ‖«direction»‖_n)",
								By(
									innerTerms,
									At(boundedSum, n,
										d.TermAs[Fun[Nat, Real]]("λi:num. «second partial»(j, i, t) * «direction»(i)"),
										d.TermAs[Real]("B * ‖«direction»‖_n"))))
							d.Show(
								"multiply by the remaining direction coordinate",
								By(
									within,
									innerBound,
									euclidean.ComponentLeNorm.At(j, d.VecAs[Real, DimN]("«direction»")),
									At(boundedProduct, d.TermAs[Real]("«direction»(j)"), d.TermAs[Real]("«partial slope»(j, t)"),
										length, d.TermAs[Real]("&n * (B * ‖«direction»‖_n)"))))
						}))
					summed := b.Have(
						"sum the second directional derivative bounds",
						"|«line curvature»(t)| ≤ &n * (‖«direction»‖_n * (&n * (B * ‖«direction»‖_n)))",
						By(
							outerTerms,
							At(boundedSum, n,
								b.TermAs[Fun[Nat, Real]]("λj:num. «direction»(j) * «partial slope»(j, t)"),
								b.TermAs[Real]("‖«direction»‖_n * (&n * (B * ‖«direction»‖_n))"))))
					b.Show(
						"collect the directional derivatives and the curvature estimate",
						ByArith(first, second, summed))
				}))
			start := a.Have(
				"the line starts at the first endpoint",
				"«line»(&0) = p",
				Funext(),
				Simp(Fwd(vec_space.VecAddDef), Fwd(vec_space.VecSubDef), Fwd(vec_space.VecScalarMulDef)),
				ByArith())
			finish := a.Have(
				"the line ends at the second endpoint",
				"«line»(&1) = q",
				Funext(),
				Simp(Fwd(vec_space.VecAddDef), Fwd(vec_space.VecSubDef), Fwd(vec_space.VecScalarMulDef)),
				ByArith())
			secant := a.Have(
				"apply the scalar secant estimate on the parameter interval",
				"|«line value»(s) - ((&1 - s) * «line value»(&0) + s * «line value»(&1))| ≤ "+
					"«curvature bound» / &2 * s * (&1 - s)",
				By(
					curvatureNonnegative,
					derivatives,
					sNonnegative,
					sAtMostOne,
					At(ScalarChordDeviationBound, lineValue, lineSlope, lineCurvature, curvatureBound, s)))
			a.Show(
				"read the line at zero, one, and the interpolation parameter",
				ByArith(start, finish, segment.At(s), secant))
		})
		compactScalar := ctx.Lemma(Statement{
			Binders: "∀n:num. ∀U K:set(num → real). ∀f:((num → real) → real).",
			Hypotheses: []string{"U ∈ euclidean_topology(n)", "K ⊆ U", "convex(K)",
				"compact_in(euclidean_topology(n), K)", "vec_smooth_on⟨n⟩(U, f)"},
			Conclusion: "∃C:real. " +
				"    &0 ≤ C ∧ " +
				"    (∀p q:(num → real). ∀s:real. " +
				"        p ∈ K ∧ q ∈ K ∧ &0 ≤ s ∧ s ≤ &1 ⇒ " +
				"        |«scalar deviation»(f, p, q, s)| ≤ C * «interpolation scale»(p, q, s))",
		}, func(
			a *Argument, n *Expr[Nat], U, K *Expr[Set[Fun[Nat, Real]]], f *Arrow[Fun[Nat, Real], Real],
			open, contained, convexK, compact, smooth Fact,
		) {
			tower := vec_smooth.OrderedPartialTower.At(n, U, f)
			prefix := a.Have(
				"second partials depend only on the first two letters",
				Statement{
					Binders:    "∀w v:(num → num).",
					Hypotheses: []string{"∀j:num. j < 2 ⇒ w(j) = v(j)"},
					Conclusion: "ordered_partial_derivative(f, 2, w) = ordered_partial_derivative(f, 2, v)",
				},
				By(tower))
			regular := a.Have(
				"the admitted second partials are continuous on the open set",
				Statement{
					Binders: "∀w:(num → num).", Hypotheses: []string{"∀j:num. j < 2 ⇒ w(j) < n"},
					Conclusion: "vec_continuously_differentiable_on⟨n⟩(U, 0, ordered_partial_derivative(f, 2, w))",
				},
				Derive(func(b *Argument) {
					b.FixAs[Fun[Nat, Nat]]("w")
					admitted := b.Assume()
					partial := b.TermAs[Fun[Fun[Nat, Real], Real]]("ordered_partial_derivative(f, 2, w)")
					smoothPartial := b.Have(
						"the admitted ordered partial is smooth",
						"vec_smooth_on⟨n⟩(U, ordered_partial_derivative(f, 2, w))",
						By(open, smooth, admitted, tower))
					b.Show(
						"use differentiability of order zero",
						By(smoothPartial, vec_smooth.SmoothOnDef.At(n, U, partial)))
				}))
			family := a.TermAs[Fun2[Fun[Nat, Nat], Fun[Nat, Real], Real]](
				"λw:(num → num). ordered_partial_derivative(f, 2, w)")
			B, bound := a.ObtainAs[Real](
				"bound all second partials on the compact set",
				"∃B:real. "+
					"    &0 ≤ B ∧ "+
					"    (∀w:(num → num). ∀u:(num → real). "+
					"        (∀j:num. j < 2 ⇒ w(j) < n) ∧ u ∈ K ⇒ |ordered_partial_derivative(f, 2, w, u)| ≤ B)",
				By(
					open,
					contained,
					compact,
					prefix,
					regular,
					vec_smooth.PrefixFamilyCompactBound.At(n, a.TermAs[Nat]("2"), U, K, family)))
			uniform := a.Have(
				"read the bound for each admitted word",
				Statement{
					Binders:    "∀w:(num → num). ∀u:(num → real).",
					Hypotheses: []string{"∀j:num. j < 2 ⇒ w(j) < n", "u ∈ K"},
					Conclusion: "|ordered_partial_derivative(f, 2, w, u)| ≤ B",
				},
				By(bound))
			hessian := a.Have(
				"every Hessian entry satisfies the uniform bound",
				"∀i j:num. i < n ∧ j < n ⇒ ∀u:(num → real). u ∈ K ⇒ |«hessian entry»(f, i, j, u)| ≤ B",
				Derive(func(b *Argument) {
					b.FixAs[Nat]("i")
					b.FixAs[Nat]("j")
					indices := b.Assume()
					u := b.FixAs[Fun[Nat, Real]]("u")
					inside := b.Assume()
					word := b.TermAs[Fun[Nat, Nat]]("λk:num. COND(k = 0, i, j)")
					admitted := b.Have(
						"the two letters of the word are coordinate indices",
						"∀k:num. k < 2 ⇒ COND(k = 0, i, j) < n",
						StripQuant(),
						StripImp(),
						ByArith(indices))
					ordered := b.Have(
						"bound the ordered partial for this word",
						"|ordered_partial_derivative(f, 2, λk:num. COND(k = 0, i, j), u)| ≤ B",
						By(inside, admitted, uniform.At(word, u)))
					two := b.Have(
						"two is the successor of one",
						"2 = suc(suc(0))",
						ByArith())
					expand := b.Have(
						"the word differentiates first in i and then in j",
						"ordered_partial_derivative(f, suc(suc(0)), λk:num. COND(k = 0, i, j), u) = "+
							"«hessian entry»(f, i, j, u)",
						Simp(Fwd(vec_smooth.OrderedPartialDerivativeDef)),
						ByArith())
					b.Show(
						"read the Hessian entry from the ordered partial",
						By(ordered, two, expand))
				}))
			a.Take(a.TermAs[Real]("&n * &n * B / &2"))
			a.Show(
				"use the scalar interpolation bound for the entire compact set",
				SplitConjAll(
					Case(
						"the chosen constant is nonnegative",
						ByArith(bound)),
					Case(
						"apply the Hessian estimate to arbitrary endpoints and parameter",
						Derive(func(b *Argument) {
							p := b.FixAs[Fun[Nat, Real]]("p")
							q := b.FixAs[Fun[Nat, Real]]("q")
							s := b.FixAs[Real]("s")
							endpoints := b.Assume()
							b.Show(
								"the uniform bounds control the interpolation",
								By(
									open,
									contained,
									convexK,
									smooth,
									bound,
									hessian,
									endpoints,
									At(hessianDeviation, n, U, K, f, B, p, q, s)))
						}))))
		})
		return ctx.Theorem(headline, func(
			a *Argument, n, m *Expr[Nat], U, K *Expr[Set[Fun[Nat, Real]]], F *Arrow2[Fun[Nat, Real], Nat, Real],
			open, contained, convexK, compact, smooth Fact,
		) {
			indices := a.TermAs[Set[Nat]]("{i:num | i < m}")
			perFeature := a.Have(
				"each retained feature has a scalar interpolation bound",
				"∀i:num. i < m ⇒ ∃C:real. &0 ≤ C ∧ «scalar interpolation law»(i, C)",
				Derive(func(b *Argument) {
					i := b.FixAs[Nat]("i")
					within := b.Assume()
					b.Show(
						"apply the compact scalar estimate to this feature",
						By(
							open,
							contained,
							convexK,
							compact,
							within,
							smooth.At(i),
							At(compactScalar, n, U, K, b.TermAs[Fun[Fun[Nat, Real], Real]]("«feature coordinate»(i)"))))
				}))
			c, chosen := a.ObtainAs[Fun[Nat, Real]](
				"choose an interpolation bound for each feature",
				"∃c:(num → real). ∀i:num. i < m ⇒ &0 ≤ c(i) ∧ «scalar interpolation law»(i, c(i))",
				BySets(Normalized, perFeature))
			sum := a.TermAs[Real]("Σ_{i<m} c(i)")
			nonnegative := a.Have(
				"all the summands of the common bound are nonnegative",
				"∀i:num. i < m ⇒ &0 ≤ c(i)",
				By(chosen))
			sumNonnegative := a.Have(
				"the sum of the bounds is nonnegative",
				"&0 ≤ Σ_{i<m} c(i)",
				BySets(Normalized, nonnegative, real_sum.Nonneg.At(indices, c)))
			a.Take(a.TermAs[Real]("&m * (Σ_{i<m} c(i))"))
			a.Show(
				"the sum of scalar bounds controls the vector interpolation",
				SplitConjAll(
					Case(
						"the resulting constant is nonnegative",
						ByArith(sumNonnegative)),
					Case(
						"bound the error vector through its coordinates",
						Derive(func(b *Argument) {
							p := b.FixAs[Fun[Nat, Real]]("p")
							q := b.FixAs[Fun[Nat, Real]]("q")
							s := b.FixAs[Real]("s")
							endpoints := b.Assume()
							scale := b.TermAs[Real]("«interpolation scale»(p, q, s)")
							commonBound := b.TermAs[Real]("(Σ_{i<m} c(i)) * «interpolation scale»(p, q, s)")
							factor := b.Have(
								"the interpolation factor is nonnegative",
								"&0 ≤ s * (&1 - s)",
								ByArith(endpoints))
							scaleNonnegative := b.Have(
								"the squared displacement is multiplied by a nonnegative factor",
								"&0 ≤ «interpolation scale»(p, q, s)",
								ByArith(
									factor,
									euclidean.NormNonneg.At(b.VecAs[Real, DimN]("q - p")),
									real_pow.PowNonneg.At(b.TermAs[Real]("‖q - p‖_n"), b.TermAs[Nat]("2"))))
							coordinateBounds := b.Have(
								"the common bound controls every retained coordinate",
								"∀i:num. i < m ⇒ |«feature errors»(i)| ≤ (Σ_{i<m} c(i)) * «interpolation scale»(p, q, s)",
								Derive(func(d *Argument) {
									i := d.FixAs[Nat]("i")
									within := d.Assume()
									coordinateLaw := d.Have(
										"specialize the chosen estimate to this feature",
										"«scalar interpolation law»(i, c(i))",
										By(within, chosen.At(i)))
									scalarBound := d.Have(
										"bound the scalar error for these endpoints",
										"|«scalar deviation»(«feature coordinate»(i), p, q, s)| ≤ c(i) * «interpolation scale»(p, q, s)",
										ByArith(endpoints, coordinateLaw.At(p, q, s)))
									termBound := d.Have(
										"a retained summand is at most the sum of all the bounds",
										"c(i) ≤ Σ_{i<m} c(i)",
										BySets(
											Normalized,
											within,
											nonnegative,
											num_segment.FiniteBelowStrict.At(m),
											real_order_ring.LessEqRefl.At(sum),
											real_sum.TermBound.At(indices, c, sum, i)))
									scaled := d.Have(
										"multiply the term bound by the common nonnegative interpolation scale",
										"c(i) * «interpolation scale»(p, q, s) ≤ (Σ_{i<m} c(i)) * «interpolation scale»(p, q, s)",
										By(
											termBound,
											scaleNonnegative,
											real_order_ring.LessEqMulRight.At(d.TermAs[Real]("c(i)"), sum, scale)))
									scalar := d.Simplified(
										scalarBound,
										Fwd(vec_space.VecAddDef),
										Fwd(vec_space.VecSubDef),
										Fwd(vec_space.VecScalarMulDef))
									upper := d.Simplified(
										scaled,
										Fwd(vec_space.VecAddDef),
										Fwd(vec_space.VecSubDef),
										Fwd(vec_space.VecScalarMulDef))
									d.Show(
										"the coordinate of the vector error is the scalar error",
										Simp(Fwd(vec_space.VecAddDef), Fwd(vec_space.VecSubDef), Fwd(vec_space.VecScalarMulDef)),
										ByArith(scalar, upper))
								}))
							normBound := b.Have(
								"sum the coordinate bounds to control the norm",
								"‖«feature errors»‖_m ≤ &m * ((Σ_{i<m} c(i)) * «interpolation scale»(p, q, s))",
								By(
									coordinateBounds,
									euclidean.CoordinateNormBound.At(b.VecAs[Real, DimM]("«feature errors»"), commonBound)))
							b.Show(
								"collect the two factors in the uniform bound",
								ByArith(normBound))
						}))))
		})
	}),
})}

// ChordProjectionInSmallBall bounds the squared distance to the center
// by the weighted squared distances of the endpoints in a small ball.
var ChordProjectionInSmallBall = chordProjectionInSmallBallThm{family.Add(registry.ProofEntry{
	Name: "ChordProjectionInSmallBall",
	Key:  "prop_f133d965c84b886f",
	Build: family.Sections(Statement{
		Binders: "∀n:num. ∀a p q z w:(num → real). ∀s C h:real.",
		Hypotheses: []string{"&0 ≤ s", "s ≤ &1", "&0 ≤ C", "&0 < h", "&4 * C * h ≤ &1",
			"‖p - a‖_n ^ 2 ≤ h ^ 2", "‖q - a‖_n ^ 2 ≤ h ^ 2",
			"«squared distance average»(n, p, q, z, s) ≤ «squared distance average»(n, p, q, w, s)",
			"‖«chord mean»(p, q, s) - w‖_n ≤ C * «chord deficit»(n, p, q, s)"},
		Conclusion: "‖z - a‖_n ^ 2 ≤ «squared distance average»(n, p, q, a, s)",
		Abbrev: Abbrev{
			{Name: "chord mean", Text: "λp q:(num → real). λs:real. (&1 - s) • p + s • q"},
			{Name: "chord deficit", Text: "λn:num. λp q:(num → real). λs:real. s * (&1 - s) * ‖p - q‖_n ^ 2"},
			{Name: "squared distance average", Text: "λn:num. λp q z:(num → real). λs:real. " +
				"    (&1 - s) * ‖p - z‖_n ^ 2 + s * ‖q - z‖_n ^ 2"},
			{Name: "center radius", Text: "‖«chord mean»(p, q, s) - a‖_n"},
			{Name: "variance deficit", Text: "«chord deficit»(n, p, q, s)"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		correction := ctx.Lemma(Statement{
			Binders: "∀B E C h:real.",
			Hypotheses: []string{
				"&0 ≤ B",
				"&0 ≤ E",
				"&0 ≤ C",
				"&0 < h",
				"&4 * C * h ≤ &1",
				"B ^ 2 + E ≤ h ^ 2",
			},
			Conclusion: "C * (&2 * B + C * E) ≤ &1",
		}, func(
			a *Argument,
			B, E, C, h *Expr[Real],
			nonnegativeB, nonnegativeE, nonnegativeC, positiveH, scaledH, available Fact,
		) {
			squareB := a.TermAs[Real]("B ^ 2")
			squareH := a.TermAs[Real]("h ^ 2")
			squareWithDeficit := a.Have(
				"add the deficit to the squared radius",
				"B ^ 2 + E ≤ h ^ 2 + E",
				ByArith(available, nonnegativeE))
			squareBound := a.Have(
				"cancel the deficit from the squared bound",
				"B ^ 2 ≤ h ^ 2",
				By(squareWithDeficit, real_order_ring.LessEqAddRight.At(squareB, squareH, E)))
			radiusBound := a.Have(
				"take nonnegative square roots",
				"B ≤ h",
				By(
					nonnegativeB,
					positiveH,
					squareBound,
					real_pow.AbsLessEqIffPowTwoLessEq.At(B, h),
					real_sgn_abs.AbsFixedIffNonneg.At(B),
					real_sgn_abs.AbsFixedIffNonneg.At(h),
					real_order_ring.LessEqOfLessThan.At(a.TermAs[Real]("&0"), h)))
			deficitBound := a.Have(
				"the deficit is at most the squared radius",
				"E ≤ h ^ 2",
				ByArith(available, real_order_ring.SquareNonneg.At(B)))
			scaledDeficit := a.Have(
				"multiply the deficit bound by the nonnegative constant",
				"C * E ≤ C * h ^ 2",
				By(nonnegativeC, deficitBound, real_order_ring.LessEqMulLeft.At(C, E, squareH)))
			stretch := a.Have(
				"the smallness condition also bounds the coefficient times the squared radius",
				"&4 * C * h * h ≤ h",
				ByArith(
					positiveH,
					scaledH,
					real_order_ring.LessEqMulRight.At(a.TermAs[Real]("&4 * C * h"), a.TermAs[Real]("&1"), h)))
			scaledQuarter := a.Have(
				"the scaled deficit is at most a quarter of the radius",
				"C * E ≤ h / &4",
				ByArith(scaledDeficit, stretch))
			size := a.Have(
				"the unscaled correction is at most three times the radius",
				"&2 * B + C * E ≤ &3 * h",
				ByArith(positiveH, radiusBound, scaledQuarter))
			finalScale := a.Have(
				"multiply the correction bound by the nonnegative constant",
				"C * (&2 * B + C * E) ≤ C * (&3 * h)",
				By(
					nonnegativeC,
					size,
					real_order_ring.LessEqMulLeft.At(C, a.TermAs[Real]("&2 * B + C * E"), a.TermAs[Real]("&3 * h"))))
			a.Show(
				"the scaled correction fits within the variance deficit",
				ByArith(nonnegativeC, positiveH, scaledH, finalScale))
		})
		return ctx.Theorem(headline, func(
			arg *Argument, n *Expr[Nat], a, p, q, z, w *Arrow[Nat, Real], s, C, h *Expr[Real],
			sNonnegative, sAtMostOne, nonnegativeC, positiveH, scaledH, firstEndpoint, secondEndpoint, minimum, competitor Fact,
		) {
			squareH := arg.TermAs[Real]("h ^ 2")
			firstWeighted := arg.Have(
				"bound the weighted first endpoint distance",
				"(&1 - s) * ‖p - a‖_n ^ 2 ≤ (&1 - s) * h ^ 2",
				ByArith(
					sAtMostOne,
					firstEndpoint,
					real_order_ring.LessEqMulLeft.At(
						arg.TermAs[Real]("&1 - s"), arg.TermAs[Real]("‖p - a‖_n ^ 2"), squareH)))
			secondWeighted := arg.Have(
				"bound the weighted second endpoint distance",
				"s * ‖q - a‖_n ^ 2 ≤ s * h ^ 2",
				ByArith(
					sNonnegative,
					secondEndpoint,
					real_order_ring.LessEqMulLeft.At(s, arg.TermAs[Real]("‖q - a‖_n ^ 2"), squareH)))
			cap := arg.Have(
				"the average of the squared distances is within the squared radius",
				"«squared distance average»(n, p, q, a, s) ≤ h ^ 2",
				ByArith(firstWeighted, secondWeighted))
			translation := arg.Have(
				"translate both endpoints before taking their affine mean",
				"«chord mean»(p, q, s) - a = «chord mean»(p - a, q - a, s)",
				Funext(),
				Simp(Fwd(vec_space.VecAddDef), Fwd(vec_space.VecSubDef), Fwd(vec_space.VecScalarMulDef)),
				ByArith())
			displacement := arg.Have(
				"translation cancels from the displacement",
				"(p - a) - (q - a) = p - q",
				Funext(),
				Simp(Fwd(vec_space.VecSubDef)),
				ByArith())
			variance := arg.Have(
				"decompose the average into the chord mean and the variance deficit",
				"«squared distance average»(n, p, q, a, s) = «center radius» ^ 2 + «variance deficit»",
				By(
					translation,
					displacement,
					At(
						SquaredNormChordIdentity,
						n,
						arg.TermAs[Fun[Nat, Real]]("p - a"),
						arg.TermAs[Fun[Nat, Real]]("q - a"),
						s)))
			capVariance := arg.Have(
				"the squared chord radius and variance together fit in the squared radius",
				"«center radius» ^ 2 + «variance deficit» ≤ h ^ 2",
				By(variance, cap))
			weights := arg.Have(
				"the product of the two weights is nonnegative",
				"&0 ≤ s * (&1 - s)",
				ByArith(sNonnegative, sAtMostOne))
			deficit := arg.Have(
				"the variance deficit is nonnegative",
				"&0 ≤ «variance deficit»",
				ByArith(
					weights,
					euclidean.NormNonneg.At(arg.VecAs[Real, DimN]("p - q")),
					real_pow.PowNonneg.At(arg.TermAs[Real]("‖p - q‖_n"), arg.TermAs[Nat]("2"))))
			controlled := arg.Have(
				"the small radius bounds the coefficient of the variance deficit",
				"C * (&2 * «center radius» + C * «variance deficit») ≤ &1",
				By(
					nonnegativeC,
					positiveH,
					scaledH,
					deficit,
					capVariance,
					euclidean.NormNonneg.At(arg.VecAs[Real, DimN]("«chord mean»(p, q, s) - a")),
					At(correction, arg.TermAs[Real]("«center radius»"), arg.TermAs[Real]("«variance deficit»"), C, h)))
			arg.Show(
				"apply the projection bound at the center",
				By(
					sNonnegative,
					sAtMostOne,
					nonnegativeC,
					minimum,
					competitor,
					controlled,
					At(ChordProjectionDistanceBound, n, a, p, q, z, w, s, C)))
		})
	}),
})}
