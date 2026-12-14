// Bumps and finite partitions of unity on a smooth manifold. A point of an
// open set has a compactly supported smooth bump, one on a neighbourhood of
// it. Finitely many point bumps, combined through their telescoping product,
// give a finite partition of unity subordinate to an open cover of a compact
// set, summing to one near it; at the one-member cover {U} of a compact
// subset of U its sum is a cutoff, one near the compact set, with compact
// support inside U.

package smooth_manifold

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/real/real_order_ring"
	"github.com/euc-ai/xugo/library/proofs/real/real_ring"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_algebra"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/proofs/topology/compact"
	"github.com/euc-ai/xugo/library/proofs/topology/function_support"
	"github.com/euc-ai/xugo/library/proofs/topology/topological_space"
	"github.com/euc-ai/xugo/library/proofs/vector/euclidean"
	"github.com/euc-ai/xugo/library/proofs/vector/euclidean_topology"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_smooth"
	"github.com/euc-ai/xugo/library/registry"
	"github.com/euc-ai/xugo/prover/proof"
)

// PointBump — a point x of an open set U of a smooth manifold has a bump: a
// smooth function with values in [0, 1], with compact support inside U, one on
// an open neighbourhood of x. A chart c holds x, and, the manifold being
// locally compact and Hausdorff, x has an open neighbourhood v with compact
// closure inside fst(c) ∩ U. The coordinate image of v is open, so it holds the
// coordinate ball of some radius δ about the coordinates of x. A Euclidean
// bump φ, one within δ/2 and zero from δ, read in the chart and as zero off
// it, is smooth on the chart's domain and vanishes off the closure of v, so it
// extends by zero to a smooth function on M.
var PointBump = pointBumpThm{family.Add(registry.ProofEntry{
	Name: "PointBump",
	Key:  "prop_a78dd59b1b7ddee7",
	Build: family.Theorem(Statement{
		Binders: "∀M:smooth_manifold_on(A). ∀U:set(A). ∀x:A.",
		Hypotheses: []string{
			"U ∈ M.topology",
			"x ∈ U",
		},
		Conclusion: "∃f:(A → real). " +
			"    smooth_manifold_function(M, f) ∧ " +
			"    compact_in(M.topology, function_support(M.topology, &0, f)) ∧ " +
			"    function_support(M.topology, &0, f) ⊆ U ∧ " +
			"    (∀z:A. &0 ≤ f(z) ∧ f(z) ≤ &1) ∧ " +
			"    (∃V:set(A). V ∈ M.topology ∧ x ∈ V ∧ (∀z:A. z ∈ V ⇒ f(z) = &1))",
	},
		func(a *Argument, manifold Fact, U *Expr[Set[A]], x *Expr[A], open, inU Fact) {
			M := a.TermAs[ManifoldOps[A]]("M")
			n := a.TermAs[Nat]("M.dim")
			T := a.TermAs[Set[Set[A]]]("M.topology")
			zero := a.TermAs[Real]("&0")
			topology := SmoothManifoldTopology.Read(manifold)
			inSpace := a.Have(
				"x is a point of the space",
				"x ∈ ⋃M.topology",
				BySets(inU, open))
			c, around := a.ObtainAs[Prod[Set[A], Fun2[A, Nat, Real]]](
				"a chart c compatible with M holds x",
				"∃c:prod(set(A), A → num → real). compatible_chart(M, c) ∧ x ∈ fst(c)",
				By(manifold, inSpace, SmoothManifoldAtlas, CompatibleChartAround.At(M, x)),
				Named("c"))
			atX := a.Conjuncts(
				around,
				"c is compatible with M",
				"x lies in its domain")
			compatible, xInDomain := atX[0], atX[1]
			domain := a.TermAs[Set[A]]("fst(c)")
			chartImage := a.TermAs[Set[Fun[Nat, Real]]]("«chart image»(c)")
			chart := a.Have(
				"c is a chart of M",
				"manifold_chart⟨M.dim⟩(M.topology, c)",
				By(compatible, CompatibleChartIsChart.At(M, c)))
			properties := a.Conjuncts(
				a.Unfolded(chart, ChartDef),
				"M.topology is a topology",
				"the chart domain is open",
				"the chart image is Euclidean open",
				"the chart is a homeomorphism of its domain onto its image")
			domainOpen, imageOpen := properties[1], properties[2]
			hausdorffLocallyCompact := a.Have(
				"M is Hausdorff and locally compact",
				"hausdorff(M.topology) ∧ locally_compact_space(M.topology)",
				By(SmoothManifoldHausdorff.Read(manifold), SmoothManifoldLocallyCompact.Read(manifold)))
			domainAndUOpen := topological_space.InterOpen.Read(topology).At(
				proof.MemberOf(domain, domainOpen),
				proof.MemberOf(U, open))
			v, neighbourhood := a.ObtainAs[Set[A]](
				"so x has an open neighbourhood v whose closure is compact and lies in fst(c) ∩ U",
				"∃v:set(A). "+
					"    v ∈ M.topology ∧ "+
					"    x ∈ v ∧ "+
					"    compact_in(M.topology, closure(M.topology, v)) ∧ "+
					"    closure(M.topology, v) ⊆ fst(c) ∩ U",
				By(
					hausdorffLocallyCompact,
					xInDomain,
					inU,
					set_basic.InInter.At(domain, U, x),
					compact.LocallyCompactHausdorffNeighbourhood.Read(topology).At(domainAndUOpen, x)),
				Named("v"))
			near := a.Conjuncts(
				neighbourhood,
				"v is open",
				"x lies in v",
				"the closure of v is compact",
				"the closure of v lies in fst(c) ∩ U")
			vOpen, xInV, closureCompact, closureInside := near[0], near[1], near[2], near[3]
			closure := a.TermAs[Set[A]]("closure(M.topology, v)")
			inside := a.Have(
				"v lies in its closure, so in fst(c)",
				"v ⊆ closure(M.topology, v) ∧ v ⊆ fst(c)",
				BySets(closureInside, topological_space.SubsetClosure.At(T, v)))
			vImage := a.TermAs[Set[Fun[Nat, Real]]]("image(snd(c), v)")
			vImageOpen := a.Have(
				"the coordinate image of v is Euclidean open",
				"image(snd(c), v) ∈ euclidean_topology(M.dim)",
				By(vOpen, inside, chart, ChartOpenImage.At(n, T, c, v)))
			δ, ballInImage := a.ObtainAs[Real](
				"so it holds the coordinate ball of some radius δ about the coordinates of x",
				"∃δ:real. "+
					"    &0 < δ ∧ ∀y:(num → real). vec⟨M.dim⟩(y) ∧ ‖y - snd(c, x)‖_(M.dim) < δ ⇒ y ∈ image(snd(c), v)",
				By(
					xInV,
					vImageOpen,
					euclidean_topology.OpenIffNorm.At(n, vImage),
					set_image.FunInImage.At(a.TermAs[Fun2[A, Nat, Real]]("snd(c)"), v, x)),
				Named("δ"))
			radius := a.Conjuncts(
				ballInImage,
				"δ is positive",
				"the coordinate ball of radius δ lies in the image of v")
			δPositive, ballInVImage := radius[0], radius[1]
			centre := a.TermAs[Fun[Nat, Real]]("snd(c, x)")
			radii := a.Have(
				"δ/2 is a positive radius below δ",
				"&0 < δ / &2 ∧ δ / &2 < δ",
				ByArith(δPositive))
			φ, euclideanBump := a.UnpackAs[Fun[Fun[Nat, Real], Real]](
				GroupPremises(radii, vec_smooth.BumpFunction.At(n, centre, a.TermAs[Real]("δ / &2"), δ)),
				"φ")
			bump := a.Conjuncts(
				euclideanBump,
				"φ is smooth on ℝⁿ",
				"φ takes values in [0, 1]",
				"φ is one within δ/2 of the coordinates of x",
				"φ is zero from δ on")
			φSmooth, φBounds, φOne, φZero := bump[0], bump[1], bump[2], bump[3]
			φOnImage := a.Have(
				"φ is smooth on the chart image",
				"vec_smooth_on⟨M.dim⟩(«chart image»(c), φ)",
				By(
					imageOpen,
					φSmooth,
					vec_smooth.SmoothSubset.At(
						n,
						a.TermAs[Set[Fun[Nat, Real]]]("{u:num → real | vec⟨M.dim⟩(u)}"),
						chartImage,
						φ),
					euclidean_topology.OpenSubsetSpace.At(n, chartImage)))
			b, bDef := a.LetAs[Fun[A, Real]]("b", "normalize_on(fst(c), &0, φ ∘ snd(c))")
			readInChart := a.TermAs[Fun[A, Real]]("φ ∘ snd(c)")
			values := a.Have(
				"on the chart domain b(z) = φ(snd(c, z)), and off it b(z) = 0",
				"∀z:A. (z ∈ fst(c) ⇒ b(z) = φ(snd(c, z))) ∧ (z ∉ fst(c) ⇒ b(z) = &0)",
				a.ForEach(func(z *Expr[A]) Action {
					return By(
						Normalized,
						bDef,
						functions.NormalizeOnIn.At(domain, zero, readInChart, z),
						functions.NormalizeOnOut.At(domain, zero, readInChart, z),
						functions.ComposeApply)
				}))
			onDomain := a.Have(
				"b is φ read in the chart, so smooth on the chart's domain",
				"smooth_manifold_function(open_submanifold(M, fst(c)), b)",
				By(Normalized, manifold, bDef, compatible, φOnImage, CoordinateFunctionSmooth.At(M, c, φ)))
			nearInV := a.Have(
				"a chart point whose coordinates lie within δ of those of x is in v",
				"∀z:A. z ∈ fst(c) ∧ ‖snd(c, z) - snd(c, x)‖_(M.dim) < δ ⇒ z ∈ v",
				Derive(func(d *Argument) {
					z := d.FixAs[A]("z")
					nearby := d.Assume()
					inImage := d.Have(
						"its coordinates lie in the image of v",
						"snd(c, z) ∈ image(snd(c), v)",
						By(ballInVImage, nearby, chart, ChartCoordinateVector.At(n, T, c, z)))
					w, preimage := d.UnpackAs[A](d.Simplified(inImage, Fwd(set_basic.InImage)), "w")
					injective := d.Unfolded(
						d.Have(
							"the chart is injective on its domain",
							"injective_on(fst(c), snd(c))",
							By(compatible, CompatibleChartInjective.At(M, c))),
						functions.InjectiveOnDef)
					d.Show(
						"z and the point w of v have the same coordinates, so z = w",
						BySets(injective.At(z, w), preimage, nearby, inside))
				}))
			vanish := a.Have(
				"b vanishes off the closure of v",
				"∀z:A. z ∉ closure(M.topology, v) ⇒ b(z) = &0",
				Derive(func(d *Argument) {
					z := d.FixAs[A]("z")
					off := d.Assume()
					d.Cases(d.Term("z ∈ fst(c)"))
					d.When(
						"in the chart the coordinates of z are at least δ from those of x, where φ is zero",
						func(e *Argument, inChart Fact) {
							distance := e.TermAs[Real]("‖snd(c, z) - snd(c, x)‖_(M.dim)")
							far := e.Have(
								"z is not in v, so its coordinates are not within δ of those of x",
								"δ ≤ ‖snd(c, z) - snd(c, x)‖_(M.dim)",
								BySets(off, nearInV.At(z), inChart, inside, real_order_ring.NotLessThan.At(distance, δ)))
							e.Show(
								"so b(z) = φ(snd(c, z)) = 0",
								By(
									values.At(z),
									φZero.At(e.TermAs[Fun[Nat, Real]]("snd(c, z)")),
									far,
									inChart,
									chart,
									ChartCoordinateVector.At(n, T, c, z)))
						})
					d.Otherwise(
						"off the chart b is zero",
						func(e *Argument, outside Fact) {
							e.Show(
								"b(z) = 0",
								By(outside, values.At(z)))
						})
				}))
			closureClosed := a.Have(
				"the closure of v is closed",
				"closed_in(M.topology, closure(M.topology, v))",
				By(
					vOpen,
					topological_space.ClosureClosed.Read(topology).At(v),
					set_order.MemberSubsetUnions.At(T, v)))
			supportIn := a.Have(
				"so the support of b lies in the closure of v",
				"function_support(M.topology, &0, b) ⊆ closure(M.topology, v)",
				By(vanish, closureClosed, function_support.SupportClosedBound.At(T, zero, b, closure)))
			subspaceSupport := a.Have(
				"the support of b in its chart domain is its support in M, which lies in fst(c)",
				"function_support(subtopology(M.topology, fst(c)), &0, b) = function_support(M.topology, &0, b)",
				BySets(
					topology,
					domainOpen,
					closureInside,
					supportIn,
					function_support.SupportRestrictOpen.At(T, zero, b, domain)))
			subspaceClosed := a.Have(
				"so it is closed in M",
				"closed_in(M.topology, function_support(subtopology(M.topology, fst(c)), &0, b))",
				By(topology, subspaceSupport, function_support.SupportClosed.At(T, zero, b)))
			smoothB := a.Have(
				"b extends by zero from the chart's domain to a smooth function on M",
				"smooth_manifold_function(M, b)",
				By(manifold, domainOpen, onDomain, subspaceClosed, FunctionExtendZero.At(M, domain, b)))
			compactSupport := a.Have(
				"the support of b is closed in the compact closure of v, so compact",
				"compact_in(M.topology, function_support(M.topology, &0, b))",
				By(
					topology,
					closureCompact,
					supportIn,
					function_support.SupportInsideCompact.At(T, zero, b, closure)))
			supportInU := a.Have(
				"the support of b lies in U",
				"function_support(M.topology, &0, b) ⊆ U",
				BySets(supportIn, closureInside))
			bounds := a.Have(
				"b takes its values in [0, 1], as φ does",
				"∀z:A. &0 ≤ b(z) ∧ b(z) ≤ &1",
				Derive(func(d *Argument) {
					z := d.FixAs[A]("z")
					d.Show(
						"b(z) is a value of φ in the chart and zero off it",
						ByArith(values.At(z), φBounds.At(d.TermAs[Fun[Nat, Real]]("snd(c, z)"))))
				}))
			centreIsVector := a.Have(
				"the coordinates of x form an n-vector",
				"vec⟨M.dim⟩(snd(c, x))",
				By(chart, xInDomain, ChartCoordinateVector.At(n, T, c, x)))
			centreVec := a.VecAt[Real](n, "snd(c, x)")
			ball, ballDef := a.LetAs[Set[Fun[Nat, Real]]](
				"B",
				"{y:num → real | vec⟨M.dim⟩(y) ∧ dist⟨M.dim⟩(snd(c, x), y) < δ / &2}")
			_, plateauDef := a.LetAs[Set[A]]("W", "«chartPreimage»(c, snd(c), B)")
			plateauOpen := a.Have(
				"the chart points W whose coordinates lie in the ball "+
					"B of radius δ/2 about those of x form an open set",
				"W ∈ M.topology",
				plateauDef.Rw(),
				By(
					chart,
					ballDef,
					ChartPreimageOpen.At(n, T, c, ball),
					euclidean_topology.BallOpen.At(proof.Inhabit(centreVec, centreIsVector), a.TermAs[Real]("δ / &2"))))
			xInPlateau := a.Have(
				"x is one of them",
				"x ∈ W",
				plateauDef.Rw(),
				ballDef.Rw(),
				ByArith(
					δPositive,
					xInDomain,
					centreIsVector,
					euclidean.VecDistDef.At(centreVec, centreVec),
					euclidean.NormSubRefl.At(n, centre)))
			onPlateau := a.Have(
				"b is one on W, φ being one within δ/2 of the coordinates of x",
				"∀z:A. z ∈ W ⇒ b(z) = &1",
				plateauDef.Rw(),
				ballDef.Rw(),
				Derive(func(d *Argument) {
					z := d.FixAs[A]("z")
					inPlateau := d.Conjuncts(
						d.Assume(),
						"z lies in fst(c)",
						"its coordinates lie in the ball")
					zInDomain, zInBall := inPlateau[0], inPlateau[1]
					coordinates := d.Conjuncts(
						zInBall,
						"they form an n-vector",
						"within δ/2 of the coordinates of x")
					zVector, zWithin := coordinates[0], coordinates[1]
					zCoordinates := d.VecAt[Real](n, "snd(c, z)")
					d.Show(
						"so b(z) = φ(snd(c, z)) = 1",
						ByArith(
							values.At(z),
							φOne.At(d.TermAs[Fun[Nat, Real]]("snd(c, z)")),
							zInDomain,
							zVector,
							zWithin,
							euclidean.DistSym.At(centreVec, zCoordinates),
							euclidean.VecDistDef.At(zCoordinates, centreVec)))
				}))
			a.Take(b)
			a.Show(
				"so b is the bump, one on that open neighbourhood of x",
				By(smoothB, compactSupport, supportInU, bounds, plateauOpen, xInPlateau, onPlateau))
		}),
})}

// PartitionOfUnity — an open cover C of a compact set K of a manifold has a
// finite smooth partition of unity subordinate to it near K: N weights, each
// nonnegative with compact support inside a member of C, summing to at most
// one on the manifold and to one on an open set around K. About each point x
// of K a bump b(x) inside a member of C holding x is one on an open set g(x)
// about x (PointBump); finitely many g(y(j)), j < N, cover K, K being
// compact. With P(j) the product of the complements 1 − b(y(i)), i < j, the
// weights b(y(j))·P(j) sum to 1 − P(N) (FunctionTelescopingProduct): at most
// one, and one on the union of the g(y(j)), where some b(y(j)) is one.
var PartitionOfUnity = partitionOfUnityThm{family.Add(registry.ProofEntry{
	Name:    "PartitionOfUnity",
	Key:     "prop_11916fc3761dead7",
	Reading: "C may be empty when K is.",
	Build: family.Theorem(Statement{
		Binders:    "∀M:smooth_manifold_on(A). ∀K:set(A). ∀C:set(set(A)).",
		Hypotheses: []string{"compact_in(M.topology, K)", "C ⊆ M.topology", "K ⊆ ⋃C"},
		Conclusion: "∃N:num. ∃ψ:(num → A → real). manifold_partition_of_unity(M, K, C, N, ψ)",
	},
		func(
			a *Argument,
			manifold Fact,
			K *Expr[Set[A]],
			C *Expr[Set[Set[A]]],
			compactK, inTopology, covers Fact,
		) {
			M := a.TermAs[ManifoldOps[A]]("M")
			T := a.TermAs[Set[Set[A]]]("M.topology")
			topology := SmoothManifoldTopology.Read(manifold)
			aboutEach := a.Have(
				"about each point x of K a bump inside a member of C is one on an open set about x",
				Statement{
					Binders:    "∀x:A.",
					Hypotheses: []string{"x ∈ K"},
					Conclusion: "∃f:(A → real). ∃V:set(A). " +
						"    «bump»(f) ∧ V ∈ M.topology ∧ x ∈ V ∧ (∀z:A. z ∈ V ⇒ f(z) = &1)",
				},
				Derive(func(c *Argument) {
					x := c.FixAs[A]("x")
					inK := c.Assume()
					U, around := c.ObtainAs[Set[A]](
						"x lies in a member U of C",
						"∃U:set(A). U ∈ C ∧ x ∈ U",
						BySets(inK, covers))
					open := c.Have(
						"U is open",
						"U ∈ M.topology",
						BySets(around, inTopology))
					c.Show(
						"a bump about x inside U",
						By(manifold, open, around, PointBump.At(M, U, x)))
				}))
			_, g, chosen := a.Obtain2As[Fun2[A, A, Real], Fun[A, Set[A]]](
				"choose such a bump b(x) and open set g(x) for every point x of K",
				"∃b:(A → A → real). ∃g:(A → set(A)). ∀x:A. "+
					"    x ∈ K ⇒ «bump»(b(x)) ∧ g(x) ∈ M.topology ∧ x ∈ g(x) ∧ (∀z:A. z ∈ g(x) ⇒ b(x, z) = &1)",
				By(aboutEach))
			N, _, subcover := a.Obtain2As[Nat, Fun[Nat, A]](
				"finitely many g(y(i)), i < N, cover the compact K",
				"∃N:num. ∃y:(num → A). (∀i:num. i < N ⇒ y(i) ∈ K) ∧ (∀x:A. x ∈ K ⇒ ∃i:num. i < N ∧ x ∈ g(y(i)))",
				By(compactK, chosen, compact.CompactPointwiseSubcover.At(T, K, g)))
			ofSubcover := a.Conjuncts(
				subcover,
				"the y(i), i < N, are points of K",
				"the g(y(i)), i < N, cover K")
			along := a.Have(
				"each b(y(i)), i < N, is a bump inside a member of C, one on the open set g(y(i)) about y(i)",
				Statement{
					Binders:    "∀i:num.",
					Hypotheses: []string{"i < N"},
					Conclusion: "«bump»(b(y(i))) ∧ " +
						"g(y(i)) ∈ M.topology ∧ " +
						"y(i) ∈ g(y(i)) ∧ " +
						"(∀z:A. z ∈ g(y(i)) ⇒ b(y(i), z) = &1)",
				},
				Derive(func(c *Argument) {
					i := c.FixAs[Nat]("i")
					inK := c.Have(
						"y(i) is a point of K",
						"y(i) ∈ K",
						By(c.Assume(), ofSubcover[0].At(i)))
					c.Show(
						"so b(y(i)) and g(y(i)) were chosen at it",
						By(Normalized, inK, chosen.At(c.TermAs[A]("y(i)"))))
				}))
			_, product := a.LetAs[Fun2[Nat, A, Real]]("P", "λj:num. λx:A. Π_{i<j} (&1 - b(y(i), x))")
			smoothBounded := a.Have(
				"the bumps b(y(j)), j < N, are smooth with values in [0, 1]",
				"(∀j:num. j < N ⇒ smooth_manifold_function(M, b(y(j)))) ∧ "+
					"(∀j:num. ∀x:A. j < N ⇒ &0 ≤ b(y(j), x) ∧ b(y(j), x) ≤ &1)",
				By(along))
			telescoping := a.Have(
				"the products P(j) of the complements 1 − b(y(i)), i < j, telescope",
				"(∀j:num. j < N ⇒ smooth_manifold_function(M, λx:A. b(y(j), x) * P(j, x))) ∧ "+
					"(∀j:num. ∀x:A. j ≤ N ⇒ &0 ≤ P(j, x)) ∧ "+
					"(∀x:A. Σ_{j<N} b(y(j), x) * P(j, x) = &1 - P(N, x)) ∧ "+
					"(∀m:num. ∀x:A. m < N ∧ b(y(m), x) = &1 ⇒ P(N, x) = &0)",
				product.Rw(),
				By(
					manifold,
					smoothBounded,
					FunctionTelescopingProduct.At(M, N, a.TermAs[Fun2[Nat, A, Real]]("λi:num. b(y(i))"))))
			ofTelescoping := a.Conjuncts(
				telescoping,
				"each b(y(j))·P(j), j < N, is smooth",
				"each P(j), j ≤ N, is nonnegative",
				"the weights below N sum to 1 − P(N)",
				"P(N) vanishes where some b(y(m)), m < N, is one")
			weights := a.Have(
				"each weight b(y(i))·P(i), i < N, is smooth and "+
					"nonnegative, with compact support inside a member of C",
				Statement{
					Binders:    "∀i:num.",
					Hypotheses: []string{"i < N"},
					Conclusion: "smooth_manifold_function(M, λx:A. b(y(i), x) * P(i, x)) ∧ " +
						"(∀x:A. &0 ≤ b(y(i), x) * P(i, x)) ∧ " +
						"compact_in(M.topology, function_support(M.topology, &0, λx:A. b(y(i), x) * P(i, x))) ∧ " +
						"(∃U:set(A). U ∈ C ∧ function_support(M.topology, &0, λx:A. b(y(i), x) * P(i, x)) ⊆ U)",
				},
				Derive(func(c *Argument) {
					i := c.FixAs[Nat]("i")
					below := c.Assume()
					zero := c.TermAs[Real]("&0")
					bump := GroupPremises(below, along.At(i))
					nonnegative := c.Have(
						"b(y(i))·P(i) is nonnegative, as both factors are",
						"∀x:A. &0 ≤ b(y(i), x) * P(i, x)",
						Derive(func(d *Argument) {
							d.FixAs[A]("x")
							signs := d.Have(
								"b(y(i)) and P(i) are nonnegative at x",
								"&0 ≤ b(y(i), x) ∧ &0 ≤ P(i, x)",
								By(below, along.At(i), ofTelescoping[1].At(i), nat_order.LessEqOfLessThan.At(i, N)))
							d.Show(
								"so is their product",
								ByArith(signs))
						}))
					inside := c.Have(
						"the support of b(y(i))·P(i) lies in that of b(y(i))",
						"function_support(M.topology, &0, λx:A. b(y(i), x) * P(i, x)) ⊆ "+
							"function_support(M.topology, &0, b(y(i)))",
						BySets(
							real_ring.MulRightZero,
							real_ring.MulLeftZero,
							function_support.SupportProduct.At(
								T,
								zero,
								zero,
								zero,
								c.TermAs[Fun[A, Real]]("b(y(i))"),
								c.TermAs[Fun[A, Real]]("P(i)"),
								c.TermAs[Fun2[Real, Real, Real]]("λu:real. λv:real. u * v"))))
					compactWeight := c.Have(
						"a closed set inside the compact support of b(y(i)), the support of b(y(i))·P(i) is compact",
						"compact_in(M.topology, function_support(M.topology, &0, λx:A. b(y(i), x) * P(i, x)))",
						By(
							bump,
							inside,
							topology,
							function_support.SupportInsideCompact.At(
								T,
								zero,
								c.TermAs[Fun[A, Real]]("λx:A. b(y(i), x) * P(i, x)"),
								c.TermAs[Set[A]]("function_support(M.topology, &0, b(y(i)))"))))
					c.Show(
						"b(y(i))·P(i) is smooth, and its support lies in the member of C holding that of b(y(i))",
						BySets(below, ofTelescoping[0], nonnegative, compactWeight, bump, inside))
				}))
			atMostOne := a.Have(
				"the weights sum to 1 − P(N), at most one, P(N) being nonnegative",
				"∀x:A. x ∈ ⋃M.topology ⇒ Σ_{j<N} b(y(j), x) * P(j, x) ≤ &1",
				Derive(func(c *Argument) {
					x := c.FixAs[A]("x")
					c.Assume()
					c.Show(
						"1 − P(N, x) ≤ 1",
						ByArith(ofTelescoping[2].At(x), ofTelescoping[1].At(N, x), nat_order.LessEqRefl.At(N)))
				}))
			oneNear := a.Have(
				"the weights sum to one on the open union of the g(y(i)), i < N, which holds K",
				"∃V:set(A). V ∈ M.topology ∧ K ⊆ V ∧ (∀x:A. x ∈ V ⇒ Σ_{j<N} b(y(j), x) * P(j, x) = &1)",
				Derive(func(c *Argument) {
					V, union := c.LetAs[Set[A]]("V", "⋃image(λi:num. g(y(i)), {i:num | i < N})")
					c.Take(V)
					open := c.Have(
						"V, a union of open sets, is open",
						"V ∈ M.topology",
						union.Rw(),
						By(
							topological_space.UnionsOpen.Read(topology),
							c.Have(
								"the g(y(i)), i < N, are open",
								"image(λi:num. g(y(i)), {i:num | i < N}) ⊆ M.topology",
								BySets(along))))
					holdsK := c.Have(
						"the g(y(i)), i < N, cover K",
						"K ⊆ V",
						BySets(union, ofSubcover[1]))
					sum := c.Have(
						"at a point of g(y(m)), m < N, the factor 1 − b(y(m)) of P(N) is zero",
						"∀x:A. x ∈ V ⇒ Σ_{j<N} b(y(j), x) * P(j, x) = &1",
						Derive(func(d *Argument) {
							x := d.FixAs[A]("x")
							inV := d.Assume()
							m, inG := d.ObtainAs[Nat](
								"x lies in some g(y(m)), m < N",
								"∃m:num. m < N ∧ x ∈ g(y(m))",
								BySets(inV, union))
							d.Show(
								"so P(N, x) = 0 and the sum is one",
								ByArith(ofTelescoping[2].At(x), ofTelescoping[3].At(m, x), GroupPremises(inG, along.At(m))))
						}))
					c.Show(
						"V serves",
						By(open, holdsK, sum))
				}))
			a.Take(N)
			a.Take(a.TermAs[Fun2[Nat, A, Real]]("λj:num. λx:A. b(y(j), x) * P(j, x)"))
			a.Show(
				"the weights b(y(j))·P(j), j < N, are such a partition",
				Unfold(PartitionOfUnityDef),
				By(manifold, compactK, inTopology, covers, weights, atMostOne, oneNear))
		}),
})}

// FunctionBump — a compact subset K of an open set U of a smooth manifold has
// a smooth cutoff with values in [0, 1], compact support inside U, and value
// one on an open neighbourhood of K: the sum f of a partition of unity near K
// subordinate to the one-member cover {U} (PartitionOfUnity). Its weights are
// nonnegative and sum to at most one on the manifold, off which the smooth f
// is zero, and to one on an open set around K; f vanishes off the union of
// their supports, finitely many compact sets inside U, so its support is
// compact and inside U.
var FunctionBump = functionBumpThm{family.Add(registry.ProofEntry{
	Name: "FunctionBump",
	Key:  "prop_9c535240f51a202d",
	Reading: "K may be empty: the zero function and empty neighbourhood work. The support itself " +
		"is compact and contained in U, rather than merely requiring vanishing pointwise outside U.",
	Build: family.Theorem(Statement{
		Binders:    "∀M:smooth_manifold_on(A). ∀K U:set(A).",
		Hypotheses: []string{"compact_in(M.topology, K)", "U ∈ M.topology", "K ⊆ U"},
		Conclusion: "∃f:(A → real). " +
			"    smooth_manifold_function(M, f) ∧ " +
			"    compact_in(M.topology, function_support(M.topology, &0, f)) ∧ " +
			"    function_support(M.topology, &0, f) ⊆ U ∧ " +
			"    (∀x:A. &0 ≤ f(x) ∧ f(x) ≤ &1) ∧ " +
			"    (∃V:set(A). V ∈ M.topology ∧ K ⊆ V ∧ (∀x:A. x ∈ V ⇒ f(x) = &1))",
	},
		func(a *Argument, manifold Fact, K, U *Expr[Set[A]], compactK, open, inside Fact) {
			M := a.TermAs[ManifoldOps[A]]("M")
			T := a.TermAs[Set[Set[A]]]("M.topology")
			zero := a.TermAs[Real]("&0")
			cover := a.Have(
				"the one-member family {U} is an open cover of K",
				"{U} ⊆ M.topology ∧ K ⊆ ⋃{U}",
				By(open, inside, set_order.SingSubset, set_algebra.UnionsSing))
			N, ψ, partition := a.Obtain2As[Nat, Fun2[Nat, A, Real]](
				"K has a partition of unity ψ(0), …, ψ(N − 1) subordinate to {U}",
				"∃N:num. ∃ψ:(num → A → real). manifold_partition_of_unity(M, K, {U}, N, ψ)",
				By(manifold, compactK, cover, PartitionOfUnity.At(M, K, a.TermAs[Set[Set[A]]]("{U}"))),
				Named("N", "ψ"))
			parts := a.Conjuncts(
				a.Unfolded(partition, PartitionOfUnityDef),
				"M is a smooth manifold",
				"K is compact",
				"{U} is open",
				"{U} covers K",
				"each ψ(i), i < N, is smooth and nonnegative, with compact support inside a member of {U}",
				"the ψ(i) sum to at most one on the manifold",
				"and to one on an open set around K")
			weights, atMostOne, oneNear := parts[4], parts[5], parts[6]
			f, fDef := a.LetAs[Fun[A, Real]]("f", "λx:A. Σ_{i<N} ψ(i, x)")
			smoothF := a.Have(
				"f is a finite sum of smooth functions, so smooth",
				"smooth_manifold_function(M, f)",
				By(manifold, fDef, weights, FunctionFiniteSum.At(M, N, ψ)))
			nonnegativeWeights := a.Have(
				"each ψ(i), i < N, is nonnegative",
				"∀i:num. ∀x:A. i < N ⇒ &0 ≤ ψ(i, x)",
				By(weights))
			bounds := a.Have(
				"f takes its values in [0, 1]",
				"∀x:A. &0 ≤ f(x) ∧ f(x) ≤ &1",
				Derive(func(b *Argument) {
					x := b.FixAs[A]("x")
					nonnegative := b.Have(
						"so is their sum",
						"&0 ≤ Σ_{i<N} ψ(i, x)",
						By(
							nonnegativeWeights,
							real_sum.Nonneg.At(
								b.TermAs[Set[Nat]]("{i:num | i < N}"),
								b.TermAs[Fun[Nat, Real]]("λi:num. ψ(i, x)"))))
					b.Show(
						"the sum is at most one on the manifold, and off it the smooth f is zero",
						ByArith(fDef, nonnegative, smoothF, SmoothFunctionVanishesOff.At(M, f, x), atMostOne.At(x)))
				}))
			supports := a.TermAs[Set[Set[A]]]("{function_support(M.topology, &0, ψ(i)) | i:num | i < N}")
			supportOf := a.TermAs[Fun[Nat, Set[A]]]("λi:num. function_support(M.topology, &0, ψ(i))")
			finitely := a.Have(
				"there are finitely many supports of the ψ(i)",
				"finite({function_support(M.topology, &0, ψ(i)) | i:num | i < N})",
				By(
					set_image.SimpleImageGen.At(supportOf, a.TermAs[Set[Nat]]("λi:num. i < N")),
					finite_set.FiniteImage.At(supportOf, a.TermAs[Set[Nat]]("{i:num | i < N}")),
					num_segment.FiniteBelowStrict.At(N)))
			each := a.Have(
				"each is compact and lies in U, the one member of {U}",
				Statement{
					Binders: "∀k:set(A).",
					Hypotheses: []string{
						"k ∈ {function_support(M.topology, &0, ψ(i)) | i:num | i < N}",
					},
					Conclusion: "compact_in(M.topology, k) ∧ k ⊆ U",
				},
				BySets(weights))
			S, unionDef := a.LetAs[Set[A]]("S", "⋃{function_support(M.topology, &0, ψ(i)) | i:num | i < N}")
			compactUnion := a.Have(
				"so their union S is compact",
				"compact_in(M.topology, S)",
				unionDef.Rw(),
				By(finitely, each, compact.CompactUnions.At(T, supports)))
			unionInU := a.Have(
				"and lies in U",
				"S ⊆ U",
				unionDef.Rw(),
				By(each, set_order.UnionsSubset.At(supports, U)))
			unionClosed := a.Have(
				"compact in the Hausdorff manifold, S is closed",
				"closed_in(M.topology, S)",
				By(manifold, compactUnion, SmoothManifoldTopology, SmoothManifoldHausdorff, compact.CompactClosed))
			vanish := a.Have(
				"f vanishes at the points of M off S",
				"∀x:A. x ∈ ⋃M.topology ∧ x ∉ S ⇒ f(x) = &0",
				unionDef.Rw(),
				Derive(func(b *Argument) {
					x := b.FixAs[A]("x")
					off := b.Assume()
					terms := b.Have(
						"there every ψ(i, x) is zero, x lying off the support of ψ(i)",
						"∀i:num. i ∈ {i:num | i < N} ⇒ ψ(i, x) = &0",
						Derive(func(c *Argument) {
							c.FixAs[Nat]("i")
							below := c.Assume()
							outside := c.Have(
								"x lies off the support of ψ(i)",
								"x ∉ function_support(M.topology, &0, ψ(i))",
								BySets(below, off))
							c.Show(
								"so ψ(i, x) = 0",
								ByArith(
									off,
									outside,
									function_support.SupportOutside.At(T, zero, c.TermAs[Fun[A, Real]]("ψ(i)"), x)))
						}))
					b.Show(
						"so their sum f(x) is zero",
						fDef.Rw(),
						By(
							terms,
							real_sum.EqZero.At(
								b.TermAs[Set[Nat]]("{i:num | i < N}"),
								b.TermAs[Fun[Nat, Real]]("λi:num. ψ(i, x)"))))
				}))
			support := a.TermAs[Set[A]]("function_support(M.topology, &0, f)")
			supportIn := a.Have(
				"so the support of f lies in S",
				"function_support(M.topology, &0, f) ⊆ S",
				By(vanish, unionClosed, function_support.SupportClosedBound.At(T, zero, f, S)))
			compactSupport := a.Have(
				"closed inside a compact set, the support of f is compact",
				"compact_in(M.topology, function_support(M.topology, &0, f))",
				By(
					manifold,
					supportIn,
					compactUnion,
					SmoothManifoldTopology,
					function_support.SupportInsideCompact.At(T, zero, f, S)))
			a.Take(f)
			a.Show(
				"so f is the cutoff, one on the open set around K where the ψ(i) sum to one",
				By(
					smoothF,
					compactSupport,
					supportIn,
					unionInU,
					bounds,
					oneNear,
					set_order.SubsetTrans.At(support, S, U)))
		}),
})}
