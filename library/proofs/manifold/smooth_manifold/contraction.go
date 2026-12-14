// ℝⁿ is the Euclidean open manifold on the whole space, the identity of an
// open set is a chart of its subspace, and a convex open set contracts
// smoothly to any of its points along the whole time line.

package smooth_manifold

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_product"
	"github.com/euc-ai/xugo/library/proofs/topology/continuous"
	"github.com/euc-ai/xugo/library/proofs/topology/product_topology"
	"github.com/euc-ai/xugo/library/proofs/topology/topological_space"
	"github.com/euc-ai/xugo/library/proofs/vector/convex"
	"github.com/euc-ai/xugo/library/proofs/vector/euclidean_topology"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_smooth"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_space"
	"github.com/euc-ai/xugo/library/registry"
)

// EuclideanManifoldWhole — ℝⁿ as a manifold is the Euclidean open manifold on
// the whole space. The two records carry the same dimension and the same
// identity chart of the n-vectors, and the subspace on the n-vectors, the
// whole carrier of the Euclidean topology, is that topology.
var EuclideanManifoldWhole = euclideanManifoldWholeThm{family.Add(registry.ProofEntry{
	Name: "EuclideanManifoldWhole",
	Key:  "prop_93d5abee7b06dad2",
	Build: family.Theorem(
		"∀n:num. euclidean_manifold(n) = euclidean_open_manifold(n, {x:num → real | vec⟨n⟩(x)})",
		func(a *Argument, n *Expr[Nat]) {
			a.Show(
				"the subspace on the n-vectors, the whole carrier, is the Euclidean topology itself",
				Simp(
					Fwd(EuclideanManifoldDef),
					Fwd(EuclideanOpenManifoldDef),
					Rev(euclidean_topology.EuclideanSpace),
					Fwd(topological_space.SubtopologySelf)),
				Refl())
		}),
})}

// EuclideanIdentityChart — the identity of an open set U of ℝⁿ is a chart of
// dimension n on the subspace on U: it is the one chart of the Euclidean open
// manifold on U, whose atlas consists of charts.
var EuclideanIdentityChart = euclideanIdentityChartThm{family.Add(registry.ProofEntry{
	Name: "EuclideanIdentityChart",
	Key:  "prop_824b8170581365e4",
	Build: family.Theorem(Statement{
		Binders:    "∀n:num. ∀U:set(num → real).",
		Hypotheses: []string{"U ∈ euclidean_topology(n)"},
		Conclusion: "manifold_chart⟨n⟩(subtopology(euclidean_topology(n), U), (U, identity_map))",
	},
		func(a *Argument, n *Expr[Nat], U *Expr[Set[Fun[Nat, Real]]], open Fact) {
			manifold := a.Have(
				"U with its identity chart is a smooth manifold",
				"smooth_manifold_on(euclidean_open_manifold(n, U))",
				By(open, EuclideanOpenManifold))
			member := a.Have(
				"the identity chart is the one chart of its atlas",
				"(U, identity_map) ∈ euclidean_atlas(U)",
				Simp(Fwd(EuclideanAtlasDef), Fwd(set_basic.InSing)),
				Refl())
			a.Show(
				"a member of a smooth atlas is a chart",
				By(member, SmoothManifoldAtlas.Read(manifold), AtlasDef))
		}),
})}

// WeightedCombinationSmooth — weighted by a smooth function w on an open set
// W of ℝᵐ, the first n coordinates of a point combined with a fixed n-vector a,
// (1 − w(y))·(y₀, …, yₙ₋₁) + w(y)·a, are a smooth map of W into ℝⁿ: its values
// vanish from n on, and each coordinate below n is a sum of products of the
// smooth weights, a coordinate and a constant.
var WeightedCombinationSmooth = weightedCombinationSmoothThm{family.Add(registry.ProofEntry{
	Name: "WeightedCombinationSmooth",
	Key:  "prop_c6462d97dbb32161",
	Build: family.Theorem(Statement{
		Binders: "∀m n:num. ∀W:set(num → real). ∀w:((num → real) → real). ∀a:(num → real).",
		Hypotheses: []string{
			"W ∈ euclidean_topology(m)",
			"vec_smooth_on⟨m⟩(W, w)",
			"vec⟨n⟩(a)",
		},
		Conclusion: "vec_smooth_map_on⟨m, n⟩(W, " +
			"    λy:(num → real). (&1 - w(y)) • (λi:num. COND(i < n, y(i), &0)) + w(y) • a)",
	}, func(
		arg *Argument,
		m, n *Expr[Nat],
		W *Expr[Set[Fun[Nat, Real]]],
		w *Arrow[Fun[Nat, Real], Real],
		a *Expr[Fun[Nat, Real]],
		open, weight, vector Fact,
	) {
		inside := arg.Have(
			"W, open in ℝᵐ, consists of m-vectors",
			"W ⊆ {u:num → real | vec⟨m⟩(u)}",
			By(open, euclidean_topology.OpenSubsetSpace))
		rest := arg.TermAs[Fun[Fun[Nat, Real], Real]]("λx:(num → real). &1 - w(x)")
		remaining := arg.Have(
			"the remaining weight 1 − w is smooth on W",
			"vec_smooth_on⟨m⟩(W, λx:(num → real). &1 - w(x))",
			By(
				open,
				weight,
				inside,
				vec_smooth.SmoothConst.At(m, W, arg.TermAs[Real]("&1")),
				vec_smooth.SmoothSub.At(m, W, arg.TermAs[Fun[Fun[Nat, Real], Real]]("λx:(num → real). &1"), w)))
		vanishes := arg.Unfolded(vector, vec_space.VecDef)
		arg.Show(
			"its values vanish from n on, and its first n coordinates are smooth",
			Simp(Fwd(vec_smooth.SmoothMapOnDef)),
			SplitConj(
				Case(
					"a and the first block vanish from n on, so every value does",
					Unfold(vec_space.VecDef),
					Simp(Fwd(vec_space.VecAddDef), Fwd(vec_space.VecScalarMulDef)),
					ByArith(vanishes)),
				Case(
					"below n each coordinate is a smooth combination",
					Derive(func(b *Argument) {
						i := b.FixAs[Nat]("i")
						below := b.Assume()
						coordinate := b.TermAs[Fun[Fun[Nat, Real], Real]]("λx:(num → real). x(i)")
						constant := b.TermAs[Fun[Fun[Nat, Real], Real]]("λx:(num → real). a(i)")
						b.Show(
							"products and a sum of the weights, the coordinate i and the constant a(i)",
							Simp(Fwd(vec_space.VecAddDef), Fwd(vec_space.VecScalarMulDef), Fwd(below)),
							By(
								open,
								weight,
								remaining,
								inside,
								vec_smooth.SmoothCoordinate.At(m, W, i),
								vec_smooth.SmoothConst.At(m, W, b.TermAs[Real]("a(i)")),
								vec_smooth.SmoothMul.At(m, W, rest, coordinate),
								vec_smooth.SmoothMul.At(m, W, w, constant),
								vec_smooth.SmoothAdd.At(
									m,
									W,
									b.TermAs[Fun[Fun[Nat, Real], Real]]("λx:(num → real). (&1 - w(x)) * x(i)"),
									b.TermAs[Fun[Fun[Nat, Real], Real]]("λx:(num → real). w(x) * a(i)"))))
					}))))
	}),
})}

// ConvexOpenContraction — a convex open set U of ℝⁿ contracts smoothly to any
// of its points a along the whole time line. With ρ a smooth step, 1 up to
// time 0 and 0 from time 1, the homotopy is H(x, t) = (1 − ρ(t₀))·x + ρ(t₀)·a.
// Its clock stays in [0, 1], so convexity keeps H in U at every time. In the
// chart of U × ℝ that joins a point and a time into one vector of ℝⁿ⁺¹, H is
// the map G combining the first block with a, weighted by ρ at the last
// coordinate, which is smooth; so H passes the chart test, and, the chart
// being a homeomorphism onto its open image and G continuous there, H is
// continuous. At time 0 the clock reads 1 and H is a; at time e₀ it reads 0
// and H is the identity; and H fixes a at every time.
var ConvexOpenContraction = convexOpenContractionThm{family.Add(registry.ProofEntry{
	Name: "ConvexOpenContraction",
	Key:  "prop_dfd9669549cd902d",
	Reading: "The straight-line formula with θ(t)=t can leave an open bounded " +
		"convex set for times just beyond [0,1]. The bounded smooth clock gives a " +
		"single open time domain for every x, including points arbitrarily near " +
		"the boundary. The point a ensures U is nonempty; n=0 is allowed.",
	Build: family.Sections(Statement{
		Binders:    "∀n:num. ∀U:set(num → real). ∀a:(num → real).",
		Hypotheses: []string{"U ∈ euclidean_topology(n)", "convex(U)", "a ∈ U"},
		Conclusion: "∃H:(prod(num → real, num → real) → num → real). " +
			"    smooth_manifold_map(product_manifold(euclidean_open_manifold(n, U), euclidean_manifold(1)), " +
			"        euclidean_open_manifold(n, U), " +
			"        H) ∧ " +
			"    (∀x:(num → real). " +
			"        x ∈ U ⇒ H((x, (λj:num. &0))) = a ∧ H((x, (λj:num. COND(j = 0, &1, &0)))) = x) ∧ " +
			"    (∀t:(num → real). vec⟨1⟩(t) ⇒ H((a, t)) = a)",
	},
		func(ctx *Script, headline string) *GoalStackNode {
			type point = Fun[Nat, Real]
			type pair = Prod[point, point]
			type pointChart = Prod[Set[point], Fun2[point, Nat, Real]]
			type pairChart = Prod[Set[pair], Fun2[pair, Nat, Real]]

			// The homotopy toward a with any clock ρ that preserves smoothness and
			// stays in [0, 1] is a smooth map of U × ℝ into U.
			homotopy := ctx.Lemma(Statement{
				Binders: "∀n:num. ∀U:set(num → real). ∀a:(num → real). ∀ρ:(real → real).",
				Hypotheses: []string{
					"U ∈ euclidean_topology(n)",
					"convex(U)",
					"a ∈ U",
					"∀m:num. ∀V:set(num → real). ∀g:((num → real) → real). " +
						"    V ∈ euclidean_topology(m) ∧ vec_smooth_on⟨m⟩(V, g) ⇒ " +
						"    vec_smooth_on⟨m⟩(V, λx:(num → real). ρ(g(x)))",
					"∀t:real. &0 ≤ ρ(t) ∧ ρ(t) ≤ &1",
				},
				Conclusion: "smooth_manifold_map( " +
					"    product_manifold(euclidean_open_manifold(n, U), euclidean_manifold(1)), " +
					"    euclidean_open_manifold(n, U), " +
					"    λp:prod(num → real, num → real). (&1 - ρ(snd(p)(0))) • fst(p) + ρ(snd(p)(0)) • a)",
				Abbrev: Abbrev{
					{Name: "line", Text: "{t:num → real | vec⟨1⟩(t)}"},
					{Name: "join", Text: "λp:prod(num → real, num → real). λi:num. " +
						"    COND(i < n, fst(p)(i), COND(i < n + 1, snd(p)(i - n), &0))"},
					{Name: "cylinder", Text: "product_topology(subtopology(euclidean_topology(n), U), " +
						"    subtopology(euclidean_topology(1), «line»))"},
					{Name: "cylinder chart", Text: "(set_cross(U, «line»), «join»)"},
					{Name: "cylinder image", Text: "image(«join», set_cross(U, «line»))"},
				},
			}, func(
				arg *Argument,
				n *Expr[Nat],
				U *Expr[Set[point]],
				a *Expr[point],
				ρ *Arrow[Real, Real],
				open, convexU, inU, composes, bounds Fact,
			) {
				one := arg.TermAs[Nat]("1")
				next := arg.TermAs[Nat]("n + 1")
				line := arg.TermAs[Set[point]]("«line»")
				domain := arg.TermAs[Set[pair]]("set_cross(U, «line»)")
				join := arg.TermAs[Fun2[pair, Nat, Real]]("«join»")
				chartImage := arg.TermAs[Set[point]]("«cylinder image»")
				En := arg.TermAs[Set[Set[point]]]("euclidean_topology(n)")
				E1 := arg.TermAs[Set[Set[point]]]("euclidean_topology(1)")
				_, hDef := arg.LetAs[Fun2[pair, Nat, Real]](
					"H",
					"λp:prod(num → real, num → real). (&1 - ρ(snd(p)(0))) • fst(p) + ρ(snd(p)(0)) • a")
				_, gDef := arg.LetAs[Fun2[point, Nat, Real]](
					"G",
					"λy:num → real. (&1 - ρ(y(n))) • (λi:num. COND(i < n, y(i), &0)) + ρ(y(n)) • a")
				lineOpen := euclidean_topology.EuclideanSpaceOpen.At(one)
				cylinderManifold := arg.Have(
					"U × ℝ, a product of two Euclidean open manifolds, is a smooth manifold",
					"smooth_manifold_on( "+
						"    product_manifold(euclidean_open_manifold(n, U), euclidean_open_manifold(1, «line»)))",
					By(
						open,
						lineOpen,
						EuclideanOpenManifold.At(n, U),
						EuclideanOpenManifold.At(one, line),
						ProductManifold))
				chart := arg.Have(
					"the identity charts of U and of ℝ make the chart of "+
						"U × ℝ that joins a point and a time into one vector",
					"manifold_chart⟨n + 1⟩(«cylinder», «cylinder chart»)",
					By(
						open,
						lineOpen,
						EuclideanIdentityChart.At(n, U),
						EuclideanIdentityChart.At(one, line),
						ProductChart.At(arg.TermAs[ManifoldOps[point]]("euclidean_open_manifold(n, U)"),
							arg.TermAs[ManifoldOps[point]]("euclidean_open_manifold(1, «line»)"),
							arg.TermAs[pointChart]("(U, identity_map)"),
							arg.TermAs[pointChart]("(«line», identity_map)")),
						pairs.Fst,
						pairs.Snd,
						functions.IdentityApply))
				parts := arg.Conjuncts(
					arg.Simplified(arg.Unfolded(chart, ChartDef), Fwd(pairs.Fst), Fwd(pairs.Snd)),
					"the product topology is a topology",
					"U × ℝ is open in it",
					"the chart image is open in ℝⁿ⁺¹",
					"the join maps U × ℝ homeomorphically onto the chart image")
				carrier := arg.Have(
					"U and the 1-vectors are the carriers of their subspaces, so U × ℝ is the carrier of the product",
					"⋃«cylinder» = set_cross(U, «line»)",
					By(
						open,
						lineOpen,
						product_topology.ProductSpace.At(
							arg.TermAs[Set[Set[point]]]("subtopology(euclidean_topology(n), U)"),
							arg.TermAs[Set[Set[point]]]("subtopology(euclidean_topology(1), «line»)")),
						topological_space.SubtopologySpaceOfOpen.At(En, U),
						topological_space.SubtopologySpaceOfOpen.At(E1, line)))
				segments := arg.Simplified(convexU, Fwd(convex.Segment))
				into := arg.Have(
					"its clock lying in [0, 1], H carries U × ℝ into U by convexity",
					"∀p:prod(num → real, num → real). p ∈ set_cross(U, «line») ⇒ H(p) ∈ U",
					Derive(func(b *Argument) {
						b.FixAs[pair]("p")
						members := b.Conjuncts(
							b.Simplified(b.Assume(), Fwd(set_product.InCrossProjections)),
							"the point of p lies in U",
							"its time is a 1-vector")
						time := b.TermAs[Real]("ρ(snd(p)(0))")
						b.Show(
							"H(p) lies on the segment from the point of p to a",
							hDef.Rw(),
							By(
								members[0],
								inU,
								bounds.At(b.TermAs[Real]("snd(p)(0)")),
								segments.At(b.TermAs[point]("fst(p)"), a, time)))
					}))
				vector := arg.Have(
					"a, a point of U, is an n-vector",
					"vec⟨n⟩(a)",
					BySets(open, inU, euclidean_topology.OpenSubsetSpace.At(n, U)))
				clock := arg.Have(
					"the clock read at the last coordinate is smooth on the chart image",
					"vec_smooth_on⟨n + 1⟩(«cylinder image», λy:num → real. ρ(y(n)))",
					By(
						parts[2],
						composes.At(next, chartImage, arg.TermAs[Fun[point, Real]]("λy:num → real. y(n)")),
						euclidean_topology.OpenSubsetSpace.At(next, chartImage),
						vec_smooth.SmoothCoordinate.At(next, chartImage, n)))
				smoothG := arg.Have(
					"so G, which combines the first block with a weighted by that clock, is smooth on the chart image",
					"vec_smooth_map_on⟨n + 1, n⟩(«cylinder image», G)",
					gDef.Rw(),
					By(parts[2], vector, clock, WeightedCombinationSmooth))
				agree := arg.Have(
					"on U × ℝ, G after the join is H: the join keeps "+
						"the point as its first block and the time at index n",
					"∀p:prod(num → real, num → real). p ∈ set_cross(U, «line») ⇒ G(«join»(p)) = H(p)",
					Derive(func(b *Argument) {
						b.FixAs[pair]("p")
						inside := b.Assume()
						vanishes := b.Unfolded(
							b.Have(
								"the point of p, in U, is an n-vector",
								"vec⟨n⟩(fst(p))",
								BySets(open, inside, euclidean_topology.OpenSubsetSpace.At(n, U), set_product.InCrossProjections)),
							vec_space.VecDef)
						time := b.Have(
							"the join reads the time of p at index n",
							"COND(n < n, fst(p)(n), COND(n < n + 1, snd(p)(n - n), &0)) = snd(p)(0)",
							ByArith())
						b.Show(
							"coordinate by coordinate",
							gDef.Rw(),
							hDef.Rw(),
							time.Rw(),
							Funext(),
							Simp(Fwd(vec_space.VecAddDef), Fwd(vec_space.VecScalarMulDef)),
							Derive(func(c *Argument) {
								i := c.FixAs[Nat]("i")
								c.Cases(c.Term("i < n"))
								c.When(
									"below n the first block reads the point",
									func(d *Argument, below Fact) {
										d.Show(
											"both sides agree there",
											ByArith(below))
									})
								c.Otherwise(
									"from n on the point vanishes, as the block does",
									func(d *Argument, notBelow Fact) {
										zero := d.Have(
											"the point vanishes at i",
											"fst(p)(i) = &0",
											ByArith(notBelow, vanishes.At(i)))
										d.Show(
											"both sides are the a-term alone",
											ByArith(notBelow, zero))
									})
							}))
					}))
				along := arg.Have(
					"G after the join is continuous on U × ℝ: a homeomorphism "+
						"onto the chart image, then a smooth, so continuous, map",
					"continuous_map(subtopology(«cylinder», set_cross(U, «line»)), euclidean_topology(n), G ∘ «join»)",
					By(
						parts[3],
						smoothG,
						continuous.HomeomorphismContinuous,
						vec_smooth.VecSmoothMapContinuous.At(chartImage, arg.VecFunAt[Real](next, n, "G")),
						continuous.Compose))
				whole := arg.Simplified(along, Rev(carrier), Fwd(topological_space.SubtopologySelf))
				onCarrier := arg.Have(
					"H agrees with G after the join on the carrier U × ℝ",
					"∀p:prod(num → real, num → real). p ∈ ⋃«cylinder» ⇒ (G ∘ «join»)(p) = H(p)",
					By(agree, carrier, functions.ComposeApply))
				continuity := arg.Have(
					"so H is continuous, and it carries the carrier into U",
					"continuous_map(«cylinder», subtopology(euclidean_topology(n), U), H)",
					Simp(Fwd(continuous.IntoSubtopology)),
					SplitConj(
						Case(
							"H is continuous into ℝⁿ",
							By(whole, onCarrier, continuous.Eq)),
						Case(
							"H carries the carrier U × ℝ into U",
							carrier.Rw(),
							By(into))))
				preimage := arg.Have(
					"H carries every point of U × ℝ into U",
					"{p:prod(num → real, num → real) | p ∈ set_cross(U, «line») ∧ H(p) ∈ U} = set_cross(U, «line»)",
					BySets(into))
				mapDomain := arg.Have(
					"so the coordinate domain of H, from the chart of U × ℝ to the identity of U, is the chart image",
					"«map domain»(«cylinder chart», (U, identity_map), H) = «cylinder image»",
					Simp(Fwd(pairs.Fst), Fwd(pairs.Snd), Fwd(preimage)),
					Refl())
				injective := arg.Have(
					"the chart is one-to-one on U × ℝ",
					"injective_on(set_cross(U, «line»), «join»)",
					By(chart, ChartInjective, pairs.Fst, pairs.Snd))
				coordinates := arg.Have(
					"on the chart image the coordinate map of H is G",
					Statement{
						Binders:    "∀y:num → real.",
						Hypotheses: []string{"y ∈ «cylinder image»"},
						Conclusion: "«coordinate map»(«cylinder chart», (U, identity_map), H)(y) = G(y)",
					},
					Derive(func(b *Argument) {
						b.FixAs[point]("y")
						inImage := b.Assume()
						p, over := b.ObtainAs[pair](
							"y is the join of a point p of U × ℝ",
							"∃p:prod(num → real, num → real). y = «join»(p) ∧ p ∈ set_cross(U, «line»)",
							By(inImage, set_basic.InImage),
							Named("p"))
						at := b.Conjuncts(
							over,
							"y is the join of p",
							"p lies in U × ℝ")
						back := b.Have(
							"the inverse of the chart takes y back to p",
							"inverse_on(set_cross(U, «line»), «join», y) = p",
							By(at[0], at[1], injective, functions.InverseOnLeft.At(domain, join, p)))
						b.Show(
							"the coordinate map reads H at p, which is G at the join of p",
							Simp(Fwd(pairs.Fst), Fwd(pairs.Snd), Fwd(functions.ComposeApply), Fwd(functions.IdentityApply)),
							By(back, at[0], at[1], agree.At(p)))
					}))
				chartTest := arg.Have(
					"so the coordinate map of H is smooth on its domain, as G is",
					"vec_smooth_map_on⟨n + 1, n⟩(«map domain»(«cylinder chart», (U, identity_map), H), "+
						"    «coordinate map»(«cylinder chart», (U, identity_map), H))",
					mapDomain.Rw(),
					By(parts[2], coordinates, smoothG, vec_smooth.VecSmoothMapCongruence))
				arg.Show(
					"H is a smooth map: both are manifolds, H is continuous, "+
						"and it passes the chart test at the one pair of charts",
					Simp(Fwd(EuclideanManifoldWhole)),
					Simp(Fwd(SmoothMapDef), Fwd(EuclideanAtlasDef), Fwd(set_basic.InSing)),
					SplitConjAll(
						Case(
							"the product is a smooth manifold",
							By(cylinderManifold)),
						Case(
							"so is the open set U",
							By(open, EuclideanOpenManifold)),
						Case(
							"H is continuous",
							By(continuity)),
						Case(
							"the product's one chart is the chart of U × ℝ, and the target's the identity of U",
							Derive(func(b *Argument) {
								b.FixAs[pairChart]("c")
								b.FixAs[pointChart]("d")
								charts := b.Conjuncts(
									b.Assume(),
									"c is the product of the identity charts of U and of ℝ",
									"d is the identity chart of U")
								_, _, factors := b.Unpack2As[pointChart, pointChart](charts[0], "c₁", "d₁")
								pieces := b.Conjuncts(
									factors,
									"c₁ is the identity chart of U",
									"d₁ is the identity chart of ℝ",
									"c is their product")
								product := b.Have(
									"so c is the chart of U × ℝ",
									"c = «cylinder chart»",
									pieces[2].Rw(),
									pieces[0].Rw(),
									pieces[1].Rw(),
									Simp(Fwd(pairs.Fst), Fwd(pairs.Snd), Fwd(functions.IdentityApply)),
									Refl())
								b.Show(
									"there the chart test holds",
									By(charts[1], product, chartTest))
							}))))
			})

			return ctx.Theorem(headline, func(
				arg *Argument,
				n *Expr[Nat],
				U *Expr[Set[point]],
				a *Expr[point],
				open, convexU, inU Fact,
			) {
				zero := arg.TermAs[Real]("&0")
				one := arg.TermAs[Real]("&1")
				_, step := arg.UnpackAs[Fun[Real, Real]](vec_smooth.SmoothStep.At(zero, one), "ρ")
				clock := arg.Conjuncts(
					step,
					"ρ composed with a smooth function is smooth",
					"ρ lies between 0 and 1",
					"ρ is 1 up to time 0",
					"ρ is 0 from time 1")
				arg.Take(arg.TermAs[Fun2[pair, Nat, Real]](
					"λp:prod(num → real, num → real). (&1 - ρ(snd(p)(0))) • fst(p) + ρ(snd(p)(0)) • a"))
				arg.Show(
					"the straight-line homotopy toward a with the clock "+
						"ρ is smooth, runs from a to the identity, and fixes a",
					SplitConjAll(
						Case(
							"with a smooth clock in [0, 1] the homotopy is a smooth map",
							By(open, convexU, inU, clock[0], clock[1], homotopy)),
						Case(
							"at time 0 the clock reads 1 and the homotopy is a; at time e₀ it reads 0 and the homotopy is x",
							Derive(func(b *Argument) {
								b.FixAs[point]("x")
								b.Assume()
								b.Show(
									"coordinate by coordinate",
									Simp(Fwd(pairs.Fst), Fwd(pairs.Snd)),
									SplitConj(
										Case(
											"at time 0 the clock reads 1, so the homotopy is at a",
											Funext(),
											Simp(Fwd(vec_space.VecAddDef), Fwd(vec_space.VecScalarMulDef)),
											ByArith(clock[2].At(zero))),
										Case(
											"at time e₀ the clock reads 0, so the homotopy is at x",
											Funext(),
											Simp(Fwd(vec_space.VecAddDef), Fwd(vec_space.VecScalarMulDef)),
											ByArith(clock[3].At(one)))))
							})),
						Case(
							"at a the homotopy stays at a for every time",
							Derive(func(b *Argument) {
								b.FixAs[point]("t")
								b.Assume()
								b.Show(
									"the two weights sum to 1",
									Simp(Fwd(pairs.Fst)),
									Funext(),
									Simp(Fwd(vec_space.VecAddDef), Fwd(vec_space.VecScalarMulDef)),
									ByArith())
							}))))
			})
		}),
})}

// ConvexOpenSmoothlyContractible — a nonempty convex open set U of ℝⁿ is
// smoothly contractible. With ρ a smooth step, 1 up to time 0 and 0 from time
// 1, the map G(y) = (1 − ρ(yₙ))·(y₀, …, yₙ₋₁) + ρ(yₙ)·a is smooth on the open
// cylinder of ℝⁿ⁺¹ over U, the image of U × ℝ under the chart that appends the
// time to the point. There G is the straight-line homotopy toward a point a of
// U with the clock ρ, which stays in U by convexity; at time 1 it is the
// identity and at time 0 the constant a.
var ConvexOpenSmoothlyContractible = convexOpenSmoothlyContractibleThm{family.Add(registry.ProofEntry{
	Name: "ConvexOpenSmoothlyContractible",
	Key:  "prop_1b6e49f1907a0f74",
	Build: family.Sections(Statement{
		Binders:    "∀n:num. ∀U:set(num → real). ∀a:(num → real).",
		Hypotheses: []string{"U ∈ euclidean_topology(n)", "convex(U)", "a ∈ U"},
		Conclusion: "vec_smoothly_contractible⟨n⟩(U)",
		Abbrev: Abbrev{
			{Name: "line", Text: "{t:num → real | vec⟨1⟩(t)}"},
			{Name: "join", Text: "λp:prod(num → real, num → real). λi:num. " +
				"    COND(i < n, fst(p)(i), COND(i < n + 1, snd(p)(i - n), &0))"},
			{Name: "cylinder", Text: "product_topology(subtopology(euclidean_topology(n), U), " +
				"    subtopology(euclidean_topology(1), «line»))"},
			{Name: "cylinder chart", Text: "(set_cross(U, «line»), «join»)"},
			{Name: "cylinder image", Text: "image(«join», set_cross(U, «line»))"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		type point = Fun[Nat, Real]
		type pair = Prod[point, point]
		type pointChart = Prod[Set[point], Fun2[point, Nat, Real]]

		return ctx.Theorem(headline, func(
			arg *Argument,
			n *Expr[Nat],
			U *Expr[Set[point]],
			a *Expr[point],
			open, convexU, inU Fact,
		) {
			zero := arg.TermAs[Real]("&0")
			one := arg.TermAs[Real]("&1")
			lineDim := arg.TermAs[Nat]("1")
			next := arg.TermAs[Nat]("n + 1")
			line := arg.TermAs[Set[point]]("«line»")
			chartImage := arg.TermAs[Set[point]]("«cylinder image»")
			_, step := arg.UnpackAs[Fun[Real, Real]](vec_smooth.SmoothStep.At(zero, one), "ρ")
			clock := arg.Conjuncts(
				step,
				"ρ composed with a smooth function is smooth",
				"ρ lies between 0 and 1",
				"ρ is 1 up to time 0",
				"ρ is 0 from time 1")
			_, hDef := arg.LetAs[Fun2[pair, Nat, Real]](
				"H",
				"λp:prod(num → real, num → real). (&1 - ρ(snd(p)(0))) • fst(p) + ρ(snd(p)(0)) • a")
			G, gDef := arg.LetAs[Fun2[point, Nat, Real]](
				"G",
				"λy:num → real. (&1 - ρ(y(n))) • (λi:num. COND(i < n, y(i), &0)) + ρ(y(n)) • a")
			lineOpen := euclidean_topology.EuclideanSpaceOpen.At(lineDim)
			chart := arg.Have(
				"the identity charts of U and of ℝ make the chart of U × ℝ that appends the time to the point",
				"manifold_chart⟨n + 1⟩(«cylinder», «cylinder chart»)",
				By(
					open,
					lineOpen,
					EuclideanIdentityChart.At(n, U),
					EuclideanIdentityChart.At(lineDim, line),
					ProductChart.At(
						arg.TermAs[ManifoldOps[point]]("euclidean_open_manifold(n, U)"),
						arg.TermAs[ManifoldOps[point]]("euclidean_open_manifold(1, «line»)"),
						arg.TermAs[pointChart]("(U, identity_map)"),
						arg.TermAs[pointChart]("(«line», identity_map)")),
					pairs.Fst,
					pairs.Snd,
					functions.IdentityApply))
			cylinderOpen := arg.Have(
				"so the cylinder over U, the chart's image, is open in ℝⁿ⁺¹",
				"«cylinder image» ∈ euclidean_topology(n + 1)",
				By(chart, ChartDef, pairs.Fst, pairs.Snd))
			segments := arg.Simplified(convexU, Fwd(convex.Segment))
			into := arg.Have(
				"its clock lying in [0, 1], H carries U × ℝ into U by convexity",
				"∀p:prod(num → real, num → real). p ∈ set_cross(U, «line») ⇒ H(p) ∈ U",
				Derive(func(b *Argument) {
					b.FixAs[pair]("p")
					members := b.Conjuncts(
						b.Simplified(b.Assume(), Fwd(set_product.InCrossProjections)),
						"the point of p lies in U",
						"its time is a 1-vector")
					time := b.TermAs[Real]("ρ(snd(p)(0))")
					b.Show(
						"H(p) lies on the segment from the point of p to a",
						hDef.Rw(),
						By(
							members[0],
							inU,
							clock[1].At(b.TermAs[Real]("snd(p)(0)")),
							segments.At(b.TermAs[point]("fst(p)"), a, time)))
				}))
			vector := arg.Have(
				"a, a point of U, is an n-vector",
				"vec⟨n⟩(a)",
				BySets(open, inU, euclidean_topology.OpenSubsetSpace.At(n, U)))
			ticking := arg.Have(
				"the clock read at the last coordinate is smooth on the cylinder",
				"vec_smooth_on⟨n + 1⟩(«cylinder image», λy:num → real. ρ(y(n)))",
				By(
					cylinderOpen,
					clock[0].At(next, chartImage, arg.TermAs[Fun[point, Real]]("λy:num → real. y(n)")),
					euclidean_topology.OpenSubsetSpace.At(next, chartImage),
					vec_smooth.SmoothCoordinate.At(next, chartImage, n)))
			smoothG := arg.Have(
				"so G, which combines the first block with a weighted by that clock, is smooth on the cylinder",
				"vec_smooth_map_on⟨n + 1, n⟩(«cylinder image», G)",
				gDef.Rw(),
				By(cylinderOpen, vector, ticking, WeightedCombinationSmooth))
			agree := arg.Have(
				"on U × ℝ, G after the join is H: the join keeps "+
					"the point as its first block and the time at index n",
				"∀p:prod(num → real, num → real). p ∈ set_cross(U, «line») ⇒ G(«join»(p)) = H(p)",
				Derive(func(b *Argument) {
					b.FixAs[pair]("p")
					inside := b.Assume()
					vanishes := b.Unfolded(
						b.Have(
							"the point of p, in U, is an n-vector",
							"vec⟨n⟩(fst(p))",
							BySets(open, inside, euclidean_topology.OpenSubsetSpace.At(n, U), set_product.InCrossProjections)),
						vec_space.VecDef)
					time := b.Have(
						"the join reads the time of p at index n",
						"COND(n < n, fst(p)(n), COND(n < n + 1, snd(p)(n - n), &0)) = snd(p)(0)",
						ByArith())
					b.Show(
						"coordinate by coordinate",
						gDef.Rw(),
						hDef.Rw(),
						time.Rw(),
						Funext(),
						Simp(Fwd(vec_space.VecAddDef), Fwd(vec_space.VecScalarMulDef)),
						Derive(func(c *Argument) {
							i := c.FixAs[Nat]("i")
							c.Cases(c.Term("i < n"))
							c.When(
								"below n the first block reads the point",
								func(d *Argument, below Fact) {
									d.Show(
										"both sides agree there",
										ByArith(below))
								})
							c.Otherwise(
								"from n on the point vanishes, as the block does",
								func(d *Argument, notBelow Fact) {
									zero := d.Have(
										"the point vanishes at i",
										"fst(p)(i) = &0",
										ByArith(notBelow, vanishes.At(i)))
									d.Show(
										"both sides are the a-term alone",
										ByArith(notBelow, zero))
								})
						}))
				}))
			stays := arg.Have(
				"G carries the cylinder into U",
				"∀z:(num → real). z ∈ «cylinder image» ⇒ G(z) ∈ U",
				Derive(func(b *Argument) {
					b.FixAs[point]("z")
					inImage := b.Assume()
					p, over := b.ObtainAs[pair](
						"z is the join of a point p of U × ℝ",
						"∃p:prod(num → real, num → real). z = «join»(p) ∧ p ∈ set_cross(U, «line»)",
						By(inImage, set_basic.InImage))
					at := b.Conjuncts(
						over,
						"z is the join of p",
						"p lies in U × ℝ")
					b.Show(
						"G(z) is H(p), which lies in U",
						By(at[0], at[1], agree.At(p), into.At(p)))
				}))
			appended := arg.Have(
				"appending any time to a point of U gives a point of the cylinder",
				"∀x:(num → real). ∀t:real. x ∈ U ⇒ (λi:num. COND(i = n, t, x(i))) ∈ «cylinder image»",
				Derive(func(b *Argument) {
					b.FixAs[point]("x")
					b.FixAs[Real]("t")
					inside := b.Assume()
					vanishes := b.Unfolded(
						b.Have(
							"x, in U, is an n-vector",
							"vec⟨n⟩(x)",
							BySets(open, inside, euclidean_topology.OpenSubsetSpace.At(n, U))),
						vec_space.VecDef)
					timeVector := b.Have(
						"the time is a 1-vector",
						"vec⟨1⟩(λj:num. COND(j = 0, t, &0))",
						Unfold(vec_space.VecDef),
						ByArith())
					joined := b.Have(
						"the point with t appended is the join of x and t",
						"(λi:num. COND(i = n, t, x(i))) = «join»((x, λj:num. COND(j = 0, t, &0)))",
						Simp(Fwd(pairs.Fst), Fwd(pairs.Snd)),
						Funext(),
						Derive(func(c *Argument) {
							i := c.FixAs[Nat]("i")
							c.Show(
								"below n both read x, at n both read t, beyond both are 0",
								ByArith(vanishes.At(i)))
						}))
					member := b.Have(
						"x with the time t is a point of U × ℝ",
						"(x, λj:num. COND(j = 0, t, &0)) ∈ set_cross(U, «line»)",
						By(inside, timeVector, set_product.InCrossProjections, pairs.Fst, pairs.Snd))
					b.Do(Simp(Fwd(set_basic.InImage)))
					b.Take(b.TermAs[pair]("(x, λj:num. COND(j = 0, t, &0))"))
					b.Show(
						"the join of a point of U × ℝ",
						By(joined, member))
				}))
			ends := arg.Have(
				"at time 1 G is the identity of U, and at time 0 it is a",
				Statement{
					Binders:    "∀x:(num → real).",
					Hypotheses: []string{"x ∈ U"},
					Conclusion: "G(λi:num. COND(i = n, &1, x(i))) = x ∧ G(λi:num. COND(i = n, &0, x(i))) = a",
				},
				Derive(func(b *Argument) {
					b.FixAs[point]("x")
					inside := b.Assume()
					vanishes := b.Unfolded(
						b.Have(
							"x, in U, is an n-vector",
							"vec⟨n⟩(x)",
							BySets(open, inside, euclidean_topology.OpenSubsetSpace.At(n, U))),
						vec_space.VecDef)
					b.Do(gDef.Rw())
					b.Do(SplitConj(
						Case(
							"at time 1 the clock reads 0, and the first block of the point is x",
							Funext(),
							Simp(Fwd(vec_space.VecAddDef), Fwd(vec_space.VecScalarMulDef)),
							Derive(func(c *Argument) {
								i := c.FixAs[Nat]("i")
								c.Show(
									"coordinate by coordinate",
									ByArith(clock[3].At(one), vanishes.At(i)))
							})),
						Case(
							"at time 0 the clock reads 1, so the value is a",
							Funext(),
							Simp(Fwd(vec_space.VecAddDef), Fwd(vec_space.VecScalarMulDef)),
							ByArith(clock[2].At(zero)))))
				}))
			arg.Do(Unfold(vec_smooth.SmoothlyContractibleDef))
			arg.Take(chartImage)
			arg.Take(G)
			arg.Take(a)
			arg.Show(
				"the cylinder is open and holds U × [0, 1], and G is smooth into U with the two ends",
				By(cylinderOpen, appended, smoothG, stays, ends))
		})
	}),
})}
