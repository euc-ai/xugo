// The product manifold: a chart of M and a chart of N make a chart of the
// product topology, and the change between two such product charts is
// smooth when the changes between their factors are; so the products of
// atlas charts form a smooth atlas, and the product of two smooth manifolds
// is one. A product of compatible charts is compatible with it, and the two
// projections and the pairing of two smooth maps are smooth.

package smooth_manifold

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/proofs/sets/set_product"
	"github.com/euc-ai/xugo/library/proofs/topology/continuous"
	"github.com/euc-ai/xugo/library/proofs/topology/product_topology"
	"github.com/euc-ai/xugo/library/proofs/topology/topological_space"
	"github.com/euc-ai/xugo/library/proofs/vector/euclidean_topology"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_smooth"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_space"
	"github.com/euc-ai/xugo/library/registry"
	"github.com/euc-ai/xugo/prover/proof"
)

// ProductChart — a chart c of M and a chart d of N make a chart of dimension
// M.dim + N.dim on the product topology; write m, n for M.dim, N.dim. Its
// domain fst(c) × fst(d) is an open rectangle, and its coordinate map is the
// pair of chart maps followed by the join of their values. The pair of chart
// maps is a homeomorphism of the rectangle of domains onto the rectangle of
// images, the subspace on a rectangle being the product of the subspaces; the
// join is a homeomorphism of ℝᵐ × ℝⁿ onto ℝᵐ⁺ⁿ, so of the open rectangle of
// images onto its image, which is open. A homeomorphism maps carrier onto
// carrier, so that image is the image of the product chart.
var ProductChart = productChartThm{family.Add(registry.ProofEntry{
	Name: "ProductChart",
	Key:  "prop_7c79646b7b2620d5",
	Build: family.Theorem(Statement{
		Binders: "∀M:manifold_ops(A). " +
			"∀N:manifold_ops(B). " +
			"∀c:prod(set(A), A → num → real). " +
			"∀d:prod(set(B), B → num → real).",
		Hypotheses: []string{
			"manifold_chart⟨M.dim⟩(M.topology, c)",
			"manifold_chart⟨N.dim⟩(N.topology, d)",
		},
		Conclusion: "manifold_chart⟨M.dim + N.dim⟩(product_topology(M.topology, N.topology), " +
			"    «product chart»(M, N, c, d))",
		Abbrev: Abbrev{
			{Name: "join", Text: "λp:prod(num → real, num → real). λi:num. " +
				"    COND(i < M.dim, fst(p)(i), COND(i < M.dim + N.dim, snd(p)(i - M.dim), &0))"},
			{Name: "domains", Text: "set_cross(fst(c), fst(d))"},
			{Name: "chart maps", Text: "λp:prod(A, B). (snd(c)(fst(p)), snd(d)(snd(p)))"},
			{Name: "images", Text: "set_cross(«chart image»(c), «chart image»(d))"},
		},
	},
		func(
			a *Argument,
			M *Expr[ManifoldOps[A]],
			N *Expr[ManifoldOps[B]],
			c *Expr[Prod[Set[A], Fun2[A, Nat, Real]]],
			d *Expr[Prod[Set[B], Fun2[B, Nat, Real]]],
			chartC, chartD Fact,
		) {
			m := a.TermAs[Nat]("M.dim")
			n := a.TermAs[Nat]("N.dim")
			first := a.Conjuncts(
				a.Unfolded(chartC, ChartDef),
				"M.topology is a topology",
				"the domain of c is open",
				"its image is open in ℝᵐ",
				"c maps its domain homeomorphically onto its image")
			second := a.Conjuncts(
				a.Unfolded(chartD, ChartDef),
				"N.topology is a topology",
				"the domain of d is open",
				"its image is open in ℝⁿ",
				"d maps its domain homeomorphically onto its image")
			domainsOpen := a.Have(
				"the rectangle of domains is open in the product",
				"«domains» ∈ product_topology(M.topology, N.topology)",
				By(first[1], second[1], product_topology.RectangleOpen))
			imagesOpen := a.Have(
				"and the rectangle of images is open in ℝᵐ × ℝⁿ",
				"«images» ∈ product_topology(euclidean_topology(M.dim), euclidean_topology(N.dim))",
				By(first[2], second[2], product_topology.RectangleOpen))
			pairMap := a.Have(
				"the two chart maps make a homeomorphism of the rectangle of domains onto the rectangle of images",
				"homeomorphic_map(subtopology(product_topology(M.topology, N.topology), «domains»), "+
					"    subtopology(product_topology(euclidean_topology(M.dim), euclidean_topology(N.dim)), "+
					"        «images»), "+
					"    «chart maps»)",
				Simp(Fwd(product_topology.SubtopologyRectangle)),
				By(first[3], second[3], product_topology.ProductHomeomorphism))
			joinOnImages := a.Have(
				"the join maps the rectangle of images, inside ℝᵐ × ℝⁿ, homeomorphically onto its image",
				"homeomorphic_map(subtopology( "+
					"        product_topology(euclidean_topology(M.dim), euclidean_topology(N.dim)), «images»), "+
					"    subtopology(euclidean_topology(M.dim + N.dim), image(«join», «images»)), "+
					"    «join»)",
				By(
					imagesOpen,
					set_order.MemberSubsetUnions,
					euclidean_topology.BlockHomeomorphism.At(m, n),
					continuous.HomeomorphismSubtopologies))
			composite := a.Have(
				"the coordinate map of the product chart is the join after the pair of chart maps",
				"«join» ∘ «chart maps» = snd(«product chart»(M, N, c, d))",
				Simp(Fwd(functions.ComposeApply), Fwd(pairs.Fst), Fwd(pairs.Snd)),
				Refl())
			chartMap := a.Have(
				"so it maps the rectangle of domains homeomorphically onto the image of the join",
				"homeomorphic_map(subtopology(product_topology(M.topology, N.topology), «domains»), "+
					"    subtopology(euclidean_topology(M.dim + N.dim), image(«join», «images»)), "+
					"    snd(«product chart»(M, N, c, d)))",
				composite.RwRev(),
				By(pairMap, joinOnImages, continuous.HomeomorphismCompose))
			openMap := a.Have(
				"the join, a homeomorphism, is an open map",
				"open_map(product_topology(euclidean_topology(M.dim), euclidean_topology(N.dim)), "+
					"    euclidean_topology(M.dim + N.dim), "+
					"    «join»)",
				By(euclidean_topology.BlockHomeomorphism.At(m, n), continuous.HomeomorphismIffOpenBijection))
			imageOpen := a.Have(
				"so it maps the open rectangle of images to an open set",
				"image(«join», «images») ∈ euclidean_topology(M.dim + N.dim)",
				By(imagesOpen, openMap, continuous.OpenMap))
			domainsCarrier := a.Have(
				"the open rectangle of domains is the carrier of its subspace",
				"⋃subtopology(product_topology(M.topology, N.topology), «domains») = «domains»",
				By(domainsOpen, topological_space.SubtopologySpaceOfOpen))
			imageCarrier := a.Have(
				"and so is the open image of the join",
				"⋃subtopology(euclidean_topology(M.dim + N.dim), image(«join», «images»)) = "+
					"image(«join», «images»)",
				By(imageOpen, topological_space.SubtopologySpaceOfOpen))
			onto := a.Have(
				"a homeomorphism maps carrier onto carrier, so the "+
					"product chart maps its domain onto the image of the join",
				"image(snd(«product chart»(M, N, c, d)), «domains») = image(«join», «images»)",
				By(chartMap, imageCarrier, domainsCarrier, continuous.HomeomorphismIffOpenBijection))
			a.Show(
				"so the product chart is a chart of dimension M.dim + N.dim on the product topology",
				Simp(Fwd(ChartDef), Fwd(pairs.Fst)),
				SplitConjAll(
					Case(
						"the product of the two topologies is a topology",
						By(first[0], second[0], product_topology.ProductTopology)),
					Case(
						"the image of the product chart is the open image of the join",
						onto.Rw(),
						By(imageOpen)),
					Case(
						"its domain is the open rectangle of domains",
						By(domainsOpen)),
					Case(
						"and it maps its domain homeomorphically onto its image",
						onto.Rw(),
						By(chartMap))))
		}),
})}

// ProductTransition — the change from the product chart c₁ × d₁ to c₂ × d₂
// is smooth when the changes from c₁ to c₂ and from d₁ to d₂ are; write m, n
// for M.dim, N.dim. A point y of the overlap is the coordinates under c₁ × d₁
// of a point p; its first block is the coordinates of p's first member under
// c₁, and its second block those of p's second member under d₁. So the product
// change is the blockwise map, the change from c₁ to c₂ after the first block
// beside the change from d₁ to d₂ after the second. Taking a block is smooth
// and carries the overlap into the factor overlap. Each composite is smooth,
// so joining them gives a smooth map agreeing with the product change.
var ProductTransition = productTransitionThm{family.Add(registry.ProofEntry{
	Name: "ProductTransition",
	Key:  "prop_c9ea7a88f91b52c0",
	Build: family.Theorem(Statement{
		Binders: "∀M:manifold_ops(A). " +
			"∀N:manifold_ops(B). " +
			"∀c₁ c₂:prod(set(A), A → num → real). " +
			"∀d₁ d₂:prod(set(B), B → num → real).",
		Hypotheses: []string{
			"manifold_chart⟨M.dim⟩(M.topology, c₁)",
			"manifold_chart⟨M.dim⟩(M.topology, c₂)",
			"manifold_chart⟨N.dim⟩(N.topology, d₁)",
			"manifold_chart⟨N.dim⟩(N.topology, d₂)",
			"vec_smooth_map_on⟨M.dim, M.dim⟩(«overlap»(c₁, c₂), «transition»(c₁, c₂))",
			"vec_smooth_map_on⟨N.dim, N.dim⟩(«overlap»(d₁, d₂), «transition»(d₁, d₂))",
		},
		Conclusion: "vec_smooth_map_on⟨M.dim + N.dim, M.dim + N.dim⟩(«overlap»(«P₁», «P₂»), " +
			"    «transition»(«P₁», «P₂»))",
		Abbrev: Abbrev{
			{Name: "P₁", Text: "«product chart»(M, N, c₁, d₁)"},
			{Name: "P₂", Text: "«product chart»(M, N, c₂, d₂)"},
			{Name: "first block", Text: "λy:num → real. λi:num. COND(i < M.dim, y(i), &0)"},
			{Name: "second block", Text: "λy:num → real. λi:num. COND(i < N.dim, y(M.dim + i), &0)"},
			{Name: "first change", Text: "«transition»(c₁, c₂) ∘ «first block»"},
			{Name: "second change", Text: "«transition»(d₁, d₂) ∘ «second block»"},
			{Name: "blockwise", Text: "λy:num → real. λi:num. " +
				"    COND(i < M.dim, " +
				"        «first change»(y, i), " +
				"        COND(i < M.dim + N.dim, «second change»(y, i - M.dim), &0))"},
		},
	},
		func(
			a *Argument,
			M *Expr[ManifoldOps[A]],
			N *Expr[ManifoldOps[B]],
			c1, c2 *Expr[Prod[Set[A], Fun2[A, Nat, Real]]],
			d1, d2 *Expr[Prod[Set[B], Fun2[B, Nat, Real]]],
			chartC1, chartC2, chartD1, chartD2, smoothC, smoothD Fact,
		) {
			m := a.TermAs[Nat]("M.dim")
			n := a.TermAs[Nat]("N.dim")
			total := a.TermAs[Nat]("M.dim + N.dim")
			overlap := a.TermAs[Set[Fun[Nat, Real]]]("«overlap»(«P₁», «P₂»)")
			overlapC := a.TermAs[Set[Fun[Nat, Real]]]("«overlap»(c₁, c₂)")
			overlapD := a.TermAs[Set[Fun[Nat, Real]]]("«overlap»(d₁, d₂)")
			chartP1 := a.Have(
				"c₁ × d₁ is a chart of the product",
				"manifold_chart⟨M.dim + N.dim⟩(product_topology(M.topology, N.topology), «P₁»)",
				By(chartC1, chartD1, ProductChart))
			chartP2 := a.Have(
				"and so is c₂ × d₂",
				"manifold_chart⟨M.dim + N.dim⟩(product_topology(M.topology, N.topology), «P₂»)",
				By(chartC2, chartD2, ProductChart))
			overlapOpen := a.Have(
				"so their overlap is open in ℝᵐ⁺ⁿ",
				"«overlap»(«P₁», «P₂») ∈ euclidean_topology(M.dim + N.dim)",
				By(chartP1, chartP2, ChartOverlapOpen))
			overlapCOpen := a.Have(
				"the overlap of c₁ and c₂ is open in ℝᵐ",
				"«overlap»(c₁, c₂) ∈ euclidean_topology(M.dim)",
				By(chartC1, chartC2, ChartOverlapOpen))
			overlapDOpen := a.Have(
				"and that of d₁ and d₂ in ℝⁿ",
				"«overlap»(d₁, d₂) ∈ euclidean_topology(N.dim)",
				By(chartD1, chartD2, ChartOverlapOpen))
			vectors := a.Have(
				"the overlap lies in ℝᵐ⁺ⁿ",
				"«overlap»(«P₁», «P₂») ⊆ {y:num → real | vec⟨M.dim + N.dim⟩(y)}",
				By(overlapOpen, euclidean_topology.OpenSubsetSpace))
			firstBlock := a.Simplified(
				GroupPremises(vectors, vec_smooth.SmoothCoordinateBlock.At(total, a.TermAs[Nat]("0"), m, overlap)),
				Fwd(nat_arith.AddLeftZeroClause))
			secondBlock := a.Have(
				"taking the block starting at M.dim is smooth on the overlap",
				"vec_smooth_map_on⟨M.dim + N.dim, N.dim⟩(«overlap»(«P₁», «P₂»), «second block»)",
				By(vectors, vec_smooth.SmoothCoordinateBlock.At(total, m, n, overlap)))
			type point = Fun[Nat, Real]
			atPoints := a.Have(
				"at a point of the overlap the blocks lie in the factor "+
					"overlaps, and the product change is the blockwise map",
				Statement{
					Binders:    "∀y:num → real.",
					Hypotheses: []string{"y ∈ «overlap»(«P₁», «P₂»)"},
					Conclusion: "«first block»(y) ∈ «overlap»(c₁, c₂) ∧ " +
						"«second block»(y) ∈ «overlap»(d₁, d₂) ∧ " +
						"«transition»(«P₁», «P₂»)(y) = «blockwise»(y)",
				},
				Derive(func(b *Argument) {
					b.FixAs[Fun[Nat, Real]]("y")
					inOverlap := b.Assume()
					_, coordinates := b.ObtainAs[Prod[A, B]](
						"y is the coordinate under c₁ × d₁ of a point p of both product domains",
						"∃p:prod(A, B). y = snd(«P₁»)(p) ∧ p ∈ fst(«P₁») ∩ fst(«P₂»)",
						By(inOverlap, set_basic.InImage),
						Named("p"))
					at := b.Conjuncts(
						coordinates,
						"y is the coordinate of p",
						"p lies in both product domains")
					memberDomains := b.Conjuncts(
						b.Have(
							"so the members of p lie in the domains of the two factor charts",
							"fst(p) ∈ fst(c₁) ∩ fst(c₂) ∧ snd(p) ∈ fst(d₁) ∩ fst(d₂)",
							BySets(at[1], pairs.Fst, set_product.InCrossProjections)),
						"fst(p) lies in the domains of c₁ and c₂",
						"snd(p) lies in the domains of d₁ and d₂")
					inFirst := b.Conjuncts(
						b.Have(
							"in particular fst(p) lies in the domain of c₁ and snd(p) in that of d₁",
							"fst(p) ∈ fst(c₁) ∧ snd(p) ∈ fst(d₁)",
							BySets(memberDomains[0], memberDomains[1])),
						"fst(p) lies in the domain of c₁",
						"snd(p) lies in the domain of d₁")
					vectors := b.Conjuncts(
						b.Have(
							"their coordinates are an m-vector and an n-vector",
							"vec⟨M.dim⟩(snd(c₁)(fst(p))) ∧ vec⟨N.dim⟩(snd(d₁)(snd(p)))",
							By(chartC1, chartD1, inFirst[0], inFirst[1], ChartCoordinateVector)),
						"the coordinates of fst(p) under c₁ vanish from m on",
						"the coordinates of snd(p) under d₁ vanish from n on")
					firstValue := b.Have(
						"the first block of y is the coordinates of fst(p) under c₁",
						"«first block»(y) = snd(c₁)(fst(p))",
						at[0].Rw(),
						Simp(Fwd(pairs.Snd)),
						Funext(),
						ByArith(vectors[0], vec_space.VecDef))
					secondValue := b.Have(
						"and the second block those of snd(p) under d₁",
						"«second block»(y) = snd(d₁)(snd(p))",
						at[0].Rw(),
						Simp(Fwd(pairs.Snd)),
						Funext(),
						ByArith(vectors[1], vec_space.VecDef))
					inBlocks := b.Have(
						"so the blocks lie in the factor overlaps",
						"«first block»(y) ∈ «overlap»(c₁, c₂) ∧ «second block»(y) ∈ «overlap»(d₁, d₂)",
						firstValue.Rw(),
						secondValue.Rw(),
						By(memberDomains[0], memberDomains[1], set_image.FunInImage))
					injectiveP1 := b.Have(
						"c₁ × d₁ is one-to-one on its domain",
						"injective_on(fst(«P₁»), snd(«P₁»))",
						By(chartP1, ChartInjective))
					inP1 := b.Have(
						"which holds p",
						"p ∈ fst(«P₁»)",
						BySets(at[1]))
					productAtP := b.Have(
						"the product change takes the coordinates of p under c₁ × d₁ to those under c₂ × d₂",
						"«transition»(«P₁», «P₂»)(snd(«P₁»)(p)) = snd(«P₂»)(p)",
						By(injectiveP1, inP1, TransitionAtChartPoint))
					injectiveC1 := b.Have(
						"c₁ is one-to-one on its domain",
						"injective_on(fst(c₁), snd(c₁))",
						By(chartC1, ChartInjective))
					injectiveD1 := b.Have(
						"and so is d₁",
						"injective_on(fst(d₁), snd(d₁))",
						By(chartD1, ChartInjective))
					factorsAtP := b.Have(
						"the factor changes take the coordinates of p's members under c₁ and d₁ to those under c₂ and d₂",
						"«transition»(c₁, c₂)(snd(c₁)(fst(p))) = snd(c₂)(fst(p)) ∧ "+
							"«transition»(d₁, d₂)(snd(d₁)(snd(p))) = snd(d₂)(snd(p))",
						By(
							injectiveC1,
							inFirst[0],
							injectiveD1,
							inFirst[1],
							TransitionAtChartPoint.At(c1, c2, b.TermAs[A]("fst(p)")),
							TransitionAtChartPoint.At(d1, d2, b.TermAs[B]("snd(p)"))))
					blockwiseAtY := b.Have(
						"so at y the product change is the blockwise map",
						"«transition»(«P₁», «P₂»)(y) = «blockwise»(y)",
						Simp(Fwd(functions.ComposeApply.Inst(
							TypeBinder.BindB[point](), TypeBinder.BindC[point](), TypeBinder.BindA[point]()))),
						By(at[0], productAtP, firstValue, secondValue, factorsAtP, pairs.Snd))
					b.Show(
						"both hold at y",
						By(inBlocks, blockwiseAtY))
				}))
			firstInOverlap := a.Have(
				"the first block carries the overlap into the overlap of c₁ and c₂",
				"∀y:num → real. y ∈ «overlap»(«P₁», «P₂») ⇒ «first block»(y) ∈ «overlap»(c₁, c₂)",
				By(atPoints))
			secondInOverlap := a.Have(
				"the second block carries it into the overlap of d₁ and d₂",
				"∀y:num → real. y ∈ «overlap»(«P₁», «P₂») ⇒ «second block»(y) ∈ «overlap»(d₁, d₂)",
				By(atPoints))
			firstChange := a.Have(
				"changing coordinates after the first block is smooth",
				"vec_smooth_map_on⟨M.dim + N.dim, M.dim⟩(«overlap»(«P₁», «P₂»), «first change»)",
				By(
					overlapOpen,
					overlapCOpen,
					firstBlock,
					firstInOverlap,
					smoothC,
					vec_smooth.SmoothMapCompose.At(
						overlap,
						overlapC,
						a.VecFunAt[Real](total, m, "«first block»"),
						a.VecFunAt[Real](m, m, "«transition»(c₁, c₂)"))))
			secondChange := a.Have(
				"changing coordinates after the second block is smooth",
				"vec_smooth_map_on⟨M.dim + N.dim, N.dim⟩(«overlap»(«P₁», «P₂»), «second change»)",
				By(
					overlapOpen,
					overlapDOpen,
					secondBlock,
					secondInOverlap,
					smoothD,
					vec_smooth.SmoothMapCompose.At(
						overlap,
						overlapD,
						a.VecFunAt[Real](total, n, "«second block»"),
						a.VecFunAt[Real](n, n, "«transition»(d₁, d₂)"))))
			blockwiseSmooth := a.Have(
				"joining the two changes gives a smooth map on the overlap",
				"vec_smooth_map_on⟨M.dim + N.dim, M.dim + N.dim⟩(«overlap»(«P₁», «P₂»), «blockwise»)",
				By(
					firstChange,
					secondChange,
					vec_smooth.SmoothMapConcat.At(overlap,
						a.VecFunAt[Real](total, m, "«first change»"), a.VecFunAt[Real](total, n, "«second change»"))))
			a.Show(
				"the product change agrees with the blockwise map on the open overlap, so it is smooth",
				By(overlapOpen, atPoints, blockwiseSmooth, vec_smooth.VecSmoothMapCongruence))
		}),
})}

// ProductManifold — the product of two smooth manifolds, with the product
// topology and the products of their atlas charts, is a smooth manifold of
// dimension M.dim + N.dim. The product of two Hausdorff, second countable
// topologies is one. A product of charts is a chart of the product, and the
// change between two such charts is smooth, the changes between their factors
// being smooth; a point of the product lies in the product of an atlas chart of
// M about its first member and one of N about its second, so these charts cover.
var ProductManifold = productManifoldThm{family.Add(registry.ProofEntry{
	Name: "ProductManifold",
	Key:  "prop_83f529d21040f616",
	Reading: "No nonempty hypothesis is needed: the product " +
		"atlas is empty when a factor has an empty carrier.",
	Build: family.Theorem(Statement{
		Binders:    "∀M:smooth_manifold_on(A). ∀N:smooth_manifold_on(B).",
		Conclusion: "smooth_manifold_on(product_manifold(M, N))",
	},
		func(a *Argument, manifoldM, manifoldN Fact) {
			M := a.TermAs[ManifoldOps[A]]("M")
			N := a.TermAs[ManifoldOps[B]]("N")
			space := a.Have(
				"the product of the two topologies is a topology",
				"is_topology(product_topology(M.topology, N.topology))",
				By(
					SmoothManifoldTopology.Read(manifoldM),
					SmoothManifoldTopology.Read(manifoldN),
					product_topology.ProductTopology))
			hausdorff := a.Have(
				"it is Hausdorff",
				"hausdorff(product_topology(M.topology, N.topology))",
				By(
					SmoothManifoldHausdorff.Read(manifoldM),
					SmoothManifoldHausdorff.Read(manifoldN),
					product_topology.HausdorffProduct))
			secondCountable := a.Have(
				"and second countable",
				"second_countable_space(product_topology(M.topology, N.topology))",
				By(
					SmoothManifoldSecondCountable.Read(manifoldM),
					SmoothManifoldSecondCountable.Read(manifoldN),
					product_topology.SecondCountableProduct))
			atlasM := a.Conjuncts(
				a.Unfolded(SmoothManifoldAtlas.Read(manifoldM), AtlasDef),
				"M.topology is a topology",
				"the atlas of M consists of charts",
				"whose domains cover M",
				"with smooth changes of coordinates")
			atlasN := a.Conjuncts(
				a.Unfolded(SmoothManifoldAtlas.Read(manifoldN), AtlasDef),
				"N.topology is a topology",
				"the atlas of N consists of charts",
				"whose domains cover N",
				"with smooth changes of coordinates")
			_, atlasDef := a.LetAs[Set[Prod[Set[Prod[A, B]], Fun2[Prod[A, B], Nat, Real]]]](
				"𝒫",
				"{e:prod(set(prod(A, B)), prod(A, B) → num → real) | "+
					"    ∃c:prod(set(A), A → num → real). ∃d:prod(set(B), B → num → real). "+
					"        c ∈ M.atlas ∧ d ∈ N.atlas ∧ e = «product chart»(M, N, c, d)}")
			charts := a.Have(
				"each member of 𝒫 is a chart of the product",
				Statement{
					Binders:    "∀e:prod(set(prod(A, B)), prod(A, B) → num → real).",
					Hypotheses: []string{"e ∈ 𝒫"},
					Conclusion: "manifold_chart⟨M.dim + N.dim⟩(product_topology(M.topology, N.topology), e)",
				},
				Derive(func(b *Argument) {
					b.FixAs[Prod[Set[Prod[A, B]], Fun2[Prod[A, B], Nat, Real]]]("e")
					c, d, factors := b.Unpack2As[Prod[Set[A], Fun2[A, Nat, Real]], Prod[Set[B], Fun2[B, Nat, Real]]](
						b.Simplified(b.Assume(), Fwd(atlasDef)),
						"c",
						"d")
					parts := b.Conjuncts(
						factors,
						"c lies in M's atlas",
						"d lies in N's atlas",
						"e is their product")
					b.Show(
						"a product of charts is a chart of the product",
						parts[2].Rw(),
						By(parts[0], atlasM[1].At(c), parts[1], atlasN[1].At(d), ProductChart))
				}))
			domainsOpen := a.Have(
				"so the domain of each member of 𝒫 is open in the product",
				Statement{
					Binders:    "∀e:prod(set(prod(A, B)), prod(A, B) → num → real).",
					Hypotheses: []string{"e ∈ 𝒫"},
					Conclusion: "fst(e) ∈ product_topology(M.topology, N.topology)",
				},
				By(charts, ChartDef))
			around := a.Have(
				"each point of the product lies in the domain of a member of 𝒫",
				Statement{
					Binders:    "∀p:prod(A, B).",
					Hypotheses: []string{"p ∈ ⋃product_topology(M.topology, N.topology)"},
					Conclusion: "∃e:prod(set(prod(A, B)), prod(A, B) → num → real). e ∈ 𝒫 ∧ p ∈ fst(e)",
				},
				Derive(func(b *Argument) {
					b.FixAs[Prod[A, B]]("p")
					members := b.Simplified(
						b.Assume(),
						Fwd(product_topology.ProductSpace),
						Fwd(set_product.InCrossProjections))
					_, aroundFirst := b.ObtainAs[Prod[Set[A], Fun2[A, Nat, Real]]](
						"its first member lies in the domain of a chart c of M's atlas",
						"∃c:prod(set(A), A → num → real). c ∈ M.atlas ∧ fst(p) ∈ fst(c)",
						BySets(members, atlasM[2]),
						Named("c"))
					_, aroundSecond := b.ObtainAs[Prod[Set[B], Fun2[B, Nat, Real]]](
						"and its second in that of a chart d of N's atlas",
						"∃d:prod(set(B), B → num → real). d ∈ N.atlas ∧ snd(p) ∈ fst(d)",
						BySets(members, atlasN[2]),
						Named("d"))
					product := b.TermAs[Prod[Set[Prod[A, B]], Fun2[Prod[A, B], Nat, Real]]](
						"«product chart»(M, N, c, d)")
					b.Take(product)
					b.Show(
						"the product of c and d lies in 𝒫, and its domain, the rectangle of theirs, holds p",
						atlasDef.Rw(),
						By(aroundFirst, aroundSecond, pairs.Fst, set_product.InCrossProjections))
				}))
			cover := a.Have(
				"so the domains of the members of 𝒫 cover the product",
				"⋃image(fst, 𝒫) = ⋃product_topology(M.topology, N.topology)",
				BySets(around, domainsOpen))
			transitions := a.Have(
				"the changes of coordinates between members of 𝒫 are smooth",
				Statement{
					Binders:    "∀e f:prod(set(prod(A, B)), prod(A, B) → num → real).",
					Hypotheses: []string{"e ∈ 𝒫", "f ∈ 𝒫"},
					Conclusion: "vec_smooth_map_on⟨M.dim + N.dim, M.dim + N.dim⟩(«overlap»(e, f), «transition»(e, f))",
				},
				Derive(func(b *Argument) {
					b.FixAs[Prod[Set[Prod[A, B]], Fun2[Prod[A, B], Nat, Real]]]("e")
					b.FixAs[Prod[Set[Prod[A, B]], Fun2[Prod[A, B], Nat, Real]]]("f")
					members := b.Conjuncts(
						b.Assume(),
						"e lies in 𝒫",
						"f lies in 𝒫")
					c1, d1, firstFactors := b.Unpack2As[Prod[Set[A], Fun2[A, Nat, Real]], Prod[Set[B], Fun2[B, Nat, Real]]](
						b.Simplified(members[0], Fwd(atlasDef)),
						"c₁",
						"d₁")
					c2, d2, secondFactors := b.Unpack2As[Prod[Set[A], Fun2[A, Nat, Real]], Prod[Set[B], Fun2[B, Nat, Real]]](
						b.Simplified(members[1], Fwd(atlasDef)),
						"c₂",
						"d₂")
					first := b.Conjuncts(
						firstFactors,
						"c₁ lies in M's atlas",
						"d₁ lies in N's atlas",
						"e is their product")
					second := b.Conjuncts(
						secondFactors,
						"c₂ lies in M's atlas",
						"d₂ lies in N's atlas",
						"f is their product")
					b.Show(
						"the change between products of charts is smooth when the changes between the factors are",
						first[2].Rw(),
						second[2].Rw(),
						By(
							first[0],
							second[0],
							atlasM[1].At(c1),
							atlasM[1].At(c2),
							first[1],
							second[1],
							atlasN[1].At(d1),
							atlasN[1].At(d2),
							atlasM[3].At(c1, c2),
							atlasN[3].At(d1, d2),
							ProductTransition))
				}))
			smoothAtlas := a.Have(
				"so 𝒫 is a smooth atlas of dimension M.dim + N.dim on the product",
				"smooth_atlas⟨M.dim + N.dim⟩(product_topology(M.topology, N.topology), 𝒫)",
				By(space, charts, cover, transitions, AtlasDef))
			a.Show(
				"so the product manifold, the product topology with the atlas 𝒫, is a smooth manifold",
				By(
					space,
					hausdorff,
					secondCountable,
					smoothAtlas,
					atlasDef,
					SmoothManifoldOn.At(a.TermAs[ManifoldOps[Prod[A, B]]]("product_manifold(M, N)")),
					ProductManifoldDef.At(M, N)))
		}),
})}

// ProductCompatibleChart — the product of a chart compatible with M and a
// chart compatible with N is compatible with the product manifold. The product
// chart is a chart of the product topology (ProductChart). A chart of the
// product atlas is the product of an atlas chart of M and one of N; these are
// compatible with their atlases, so the changes between them and c, and
// between them and d, are smooth (CompatibleTransitionSmooth), and the changes
// between the two product charts, in both directions, are smooth by
// ProductTransition.
var ProductCompatibleChart = productCompatibleChartThm{family.Add(registry.ProofEntry{
	Name:    "ProductCompatibleChart",
	Key:     "prop_30f3e06b46f13d13",
	Reading: "The factors may be any compatible charts, not only members of the two atlases.",
	Build: family.Theorem(Statement{
		Binders: "∀M:smooth_manifold_on(A). " +
			"∀N:smooth_manifold_on(B). " +
			"∀c:prod(set(A), A → num → real). " +
			"∀d:prod(set(B), B → num → real).",
		Hypotheses: []string{
			"compatible_chart(M, c)",
			"compatible_chart(N, d)",
		},
		Conclusion: "compatible_chart(product_manifold(M, N), «product chart»(M, N, c, d))",
	},
		func(
			a *Argument,
			manifoldM, manifoldN Fact,
			c *Expr[Prod[Set[A], Fun2[A, Nat, Real]]],
			d *Expr[Prod[Set[B], Fun2[B, Nat, Real]]],
			cCompatible, dCompatible Fact,
		) {
			type chart = Prod[Set[Prod[A, B]], Fun2[Prod[A, B], Nat, Real]]
			M := a.TermAs[ManifoldOps[A]]("M")
			N := a.TermAs[ManifoldOps[B]]("N")
			atlasM := SmoothManifoldAtlas.Read(manifoldM)
			atlasN := SmoothManifoldAtlas.Read(manifoldN)
			cChart := a.Have(
				"c is a chart of M",
				"manifold_chart⟨M.dim⟩(M.topology, c)",
				By(cCompatible, CompatibleChartIsChart.At(M, c)))
			dChart := a.Have(
				"d is a chart of N",
				"manifold_chart⟨N.dim⟩(N.topology, d)",
				By(dCompatible, CompatibleChartIsChart.At(N, d)))
			productChart := a.Have(
				"so their product is a chart of the product topology",
				"manifold_chart⟨M.dim + N.dim⟩(product_topology(M.topology, N.topology), "+
					"    «product chart»(M, N, c, d))",
				By(cChart, dChart, ProductChart.At(M, N, c, d)))
			transitions := a.Have(
				"the changes between the product of c and d and the product "+
					"of an atlas chart of M and one of N are smooth both ways",
				Statement{
					Binders: "∀c₂:prod(set(A), A → num → real). ∀d₂:prod(set(B), B → num → real).",
					Hypotheses: []string{
						"c₂ ∈ M.atlas",
						"d₂ ∈ N.atlas",
					},
					Conclusion: "vec_smooth_map_on⟨M.dim + N.dim, M.dim + N.dim⟩( " +
						"    «overlap»(«product chart»(M, N, c, d), «product chart»(M, N, c₂, d₂)), " +
						"    «transition»(«product chart»(M, N, c, d), «product chart»(M, N, c₂, d₂))) ∧ " +
						"vec_smooth_map_on⟨M.dim + N.dim, M.dim + N.dim⟩( " +
						"    «overlap»(«product chart»(M, N, c₂, d₂), «product chart»(M, N, c, d)), " +
						"    «transition»(«product chart»(M, N, c₂, d₂), «product chart»(M, N, c, d)))",
				},
				Derive(func(b *Argument) {
					c2 := b.FixAs[Prod[Set[A], Fun2[A, Nat, Real]]]("c₂")
					d2 := b.FixAs[Prod[Set[B], Fun2[B, Nat, Real]]]("d₂")
					members := b.Conjuncts(
						b.Assume(),
						"c₂ lies in M's atlas",
						"d₂ lies in N's atlas")
					c2Compatible := b.Have(
						"c₂ is compatible with M",
						"compatible_chart(M, c₂)",
						By(atlasM, members[0], AtlasMemberCompatible.At(M, c2)))
					d2Compatible := b.Have(
						"d₂ is compatible with N",
						"compatible_chart(N, d₂)",
						By(atlasN, members[1], AtlasMemberCompatible.At(N, d2)))
					c2Chart := b.Have(
						"c₂ is a chart of M",
						"manifold_chart⟨M.dim⟩(M.topology, c₂)",
						By(c2Compatible, CompatibleChartIsChart.At(M, c2)))
					d2Chart := b.Have(
						"d₂ is a chart of N",
						"manifold_chart⟨N.dim⟩(N.topology, d₂)",
						By(d2Compatible, CompatibleChartIsChart.At(N, d2)))
					toC2 := b.Have(
						"c changes smoothly to c₂",
						"vec_smooth_map_on⟨M.dim, M.dim⟩(«overlap»(c, c₂), «transition»(c, c₂))",
						By(atlasM, cCompatible, c2Compatible, CompatibleTransitionSmooth.At(M, c, c2)))
					fromC2 := b.Have(
						"and c₂ to c",
						"vec_smooth_map_on⟨M.dim, M.dim⟩(«overlap»(c₂, c), «transition»(c₂, c))",
						By(atlasM, c2Compatible, cCompatible, CompatibleTransitionSmooth.At(M, c2, c)))
					toD2 := b.Have(
						"d changes smoothly to d₂",
						"vec_smooth_map_on⟨N.dim, N.dim⟩(«overlap»(d, d₂), «transition»(d, d₂))",
						By(atlasN, dCompatible, d2Compatible, CompatibleTransitionSmooth.At(N, d, d2)))
					fromD2 := b.Have(
						"and d₂ to d",
						"vec_smooth_map_on⟨N.dim, N.dim⟩(«overlap»(d₂, d), «transition»(d₂, d))",
						By(atlasN, d2Compatible, dCompatible, CompatibleTransitionSmooth.At(N, d2, d)))
					b.Show(
						"the changes between the factors are smooth, so are those between the products",
						SplitConj(
							Case(
								"from the product of c and d to that of c₂ and d₂",
								By(cChart, c2Chart, dChart, d2Chart, toC2, toD2, ProductTransition.At(M, N, c, c2, d, d2))),
							Case(
								"and back",
								By(c2Chart, cChart, d2Chart, dChart, fromC2, fromD2, ProductTransition.At(M, N, c2, c, d2, d)))))
				}))
			a.Show(
				"the product chart is a chart of the product, and it "+
					"changes smoothly to and from every product of atlas charts",
				Simp(Fwd(CompatibleChartDef), Fwd(ProductManifoldDef)),
				SplitConjAll(
					Case(
						"the product of c and d is a chart of the product",
						By(productChart)),
					Case(
						"it changes smoothly to every product of atlas charts",
						Derive(func(b *Argument) {
							b.FixAs[chart]("e")
							c2, d2, factors := b.Unpack2As[Prod[Set[A], Fun2[A, Nat, Real]], Prod[Set[B], Fun2[B, Nat, Real]]](
								b.Simplified(b.Assume()),
								"c₂",
								"d₂")
							parts := b.Conjuncts(
								factors,
								"c₂ lies in M's atlas",
								"d₂ lies in N's atlas",
								"the chart is their product")
							b.Show(
								"the change to the product of c₂ and d₂ is smooth",
								parts[2].Rw(),
								By(parts[0], parts[1], transitions.At(c2, d2)))
						})),
					Case(
						"and from every product of atlas charts",
						Derive(func(b *Argument) {
							b.FixAs[chart]("e")
							c2, d2, factors := b.Unpack2As[Prod[Set[A], Fun2[A, Nat, Real]], Prod[Set[B], Fun2[B, Nat, Real]]](
								b.Simplified(b.Assume()),
								"c₂",
								"d₂")
							parts := b.Conjuncts(
								factors,
								"c₂ lies in M's atlas",
								"d₂ lies in N's atlas",
								"the chart is their product")
							b.Show(
								"the change from the product of c₂ and d₂ is smooth",
								parts[2].Rw(),
								By(parts[0], parts[1], transitions.At(c2, d2)))
						}))))
		}),
})}

// SmoothProductProjections — the two projections of the product manifold
// onto its factors are smooth. In a product chart a projection takes one
// padded coordinate block. In an arbitrary target chart it then changes
// factor coordinates on the open part of the product chart that reaches it.
var SmoothProductProjections = smoothProductProjectionsThm{family.Add(registry.ProofEntry{
	Name: "SmoothProductProjections",
	Key:  "prop_4717181563b98a62",
	Build: family.Sections(Statement{
		Binders: "∀M:smooth_manifold_on(A). ∀N:smooth_manifold_on(B).",
		Conclusion: "smooth_manifold_map(product_manifold(M, N), M, fst) ∧ " +
			"smooth_manifold_map(product_manifold(M, N), N, snd)",
		Abbrev: Abbrev{
			{Name: "product atlas", Text: "{q:prod(set(prod(A, B)), prod(A, B) → num → real) | " +
				"    ∃c:prod(set(A), A → num → real). ∃d:prod(set(B), B → num → real). " +
				"        c ∈ M.atlas ∧ d ∈ N.atlas ∧ q = «product chart»(M, N, c, d)}"},
			{Name: "source chart", Text: "λc:prod(set(A), A → num → real). λd:prod(set(B), B → num → real). " +
				"    «product chart»(M, N, c, d)"},
			{Name: "first block", Text: "λy:num → real. λi:num. COND(i < M.dim, y(i), &0)"},
			{Name: "second block", Text: "λy:num → real. λi:num. COND(i < N.dim, y(M.dim + i), &0)"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		type point = Fun[Nat, Real]
		type vectorMap = Fun[point, point]
		type chartA = Prod[Set[A], Fun2[A, Nat, Real]]
		type chartB = Prod[Set[B], Fun2[B, Nat, Real]]
		type pair = Prod[A, B]
		type chartPair = Prod[Set[pair], Fun2[pair, Nat, Real]]

		changeTarget := ctx.Lemma(Statement{
			Binders: "∀n m:num. " +
				"∀R:set(set(A)). " +
				"∀T:set(set(B)). " +
				"∀q:prod(set(A), A → num → real). " +
				"∀c e:prod(set(B), B → num → real). " +
				"∀f:(A → B). " +
				"∀F:((num → real) → num → real).",
			Hypotheses: []string{
				"manifold_chart⟨n⟩(R, q)",
				"manifold_chart⟨m⟩(T, c)",
				"manifold_chart⟨m⟩(T, e)",
				"continuous_map(R, T, f)",
				"vec_smooth_map_on⟨n, m⟩(«chart image»(q), F)",
				"vec_smooth_map_on⟨m, m⟩(«overlap»(c, e), «transition»(c, e))",
				"∀p:A. p ∈ fst(q) ⇒ f(p) ∈ fst(c) ∧ F(snd(q)(p)) = snd(c)(f(p))",
			},
			Conclusion: "vec_smooth_map_on⟨n, m⟩(«map domain»(q, e, f), «coordinate map»(q, e, f))",
			Abbrev: Abbrev{
				{Name: "source slice", Text: "«chartPreimage»(q, f, fst(e))"},
				{Name: "target preimage", Text: "preimage_on(⋃R, f, fst(e))"},
			},
		}, func(
			a *Argument,
			n, m *Expr[Nat],
			R *Expr[Set[Set[A]]],
			T *Expr[Set[Set[B]]],
			q *Expr[chartA],
			c, e *Expr[chartB],
			f *Arrow[A, B],
			F *Arrow[point, point],
			sourceChart, alignedChart, targetChart, continuousF, smoothF, smoothChange, aligned Fact,
		) {
			sourceDomain := a.TermAs[Set[A]]("fst(q)")
			targetDomain := a.TermAs[Set[B]]("fst(e)")
			sourceCoordinates := a.TermAs[Fun2[A, Nat, Real]]("snd(q)")
			slice := a.TermAs[Set[A]]("«source slice»")
			preimage := a.TermAs[Set[A]]("«target preimage»")
			image := a.TermAs[Set[point]]("«chart image»(q)")
			U := a.TermAs[Set[point]]("«map domain»(q, e, f)")
			V := a.TermAs[Set[point]]("«overlap»(c, e)")
			sourceOpen := a.Have(
				"the source chart domain is open",
				"fst(q) ∈ R",
				By(sourceChart, ChartDomainOpen.At(n, R, q)))
			targetOpen := a.Have(
				"the target chart domain is open",
				"fst(e) ∈ T",
				By(targetChart, ChartDomainOpen.At(m, T, e)))
			preimageOpen := a.Have(
				"its preimage is open by continuity",
				"«target preimage» ∈ R",
				By(continuous.PreimageOpen.Read(continuousF).At(proof.MemberOf(targetDomain, targetOpen))))
			sliceIntersection := a.Have(
				"the slice of the source chart reaching e is the intersection with that preimage",
				"«source slice» = fst(q) ∩ «target preimage»",
				BySets(sourceOpen, set_order.MemberSubsetUnions.At(R, sourceDomain)))
			inside := a.Have(
				"the slice lies in the source chart domain",
				"«source slice» ⊆ fst(q)",
				BySets())
			topology := a.Have(
				"the source chart is on a topology",
				"is_topology(R)",
				By(sourceChart, ChartDef.At(n, R, q)))
			sliceOpen := a.Have(
				"the slice is open",
				"«source slice» ∈ R",
				By(
					sliceIntersection,
					sourceOpen,
					preimageOpen,
					topology,
					topological_space.InterOpen.At(R, sourceDomain, preimage)))
			domainOpen := a.Have(
				"the source chart carries the slice to an open coordinate domain",
				"«map domain»(q, e, f) ∈ euclidean_topology(n)",
				By(sourceChart, sliceOpen, inside, ChartOpenImage.At(n, R, q, slice)))
			overlapOpen := a.Have(
				"the overlap of c and e is open in c coordinates",
				"«overlap»(c, e) ∈ euclidean_topology(m)",
				By(alignedChart, targetChart, ChartOverlapOpen.At(m, T, c, e)))
			inImage := a.Have(
				"the coordinate domain sits inside the full source chart image",
				"«map domain»(q, e, f) ⊆ «chart image»(q)",
				By(inside, set_image.ImageSubset.At(sourceCoordinates, slice, sourceDomain)))
			restricted := a.Have(
				"F is smooth on that part of the chart image",
				"vec_smooth_map_on⟨n, m⟩(«map domain»(q, e, f), F)",
				By(inImage, smoothF, Where(vec_smooth.VecSmoothMapSubset, "U", image)))
			injectiveQ := a.Have(
				"q is one-to-one on its domain",
				"injective_on(fst(q), snd(q))",
				By(sourceChart, ChartInjective.At(n, R, q)))
			injectiveC := a.Have(
				"c is one-to-one on its domain",
				"injective_on(fst(c), snd(c))",
				By(alignedChart, ChartInjective.At(m, T, c)))
			change := a.VecFunAt[Real](m, m, "«transition»(c, e)")
			atPoints := a.Have(
				"F enters the overlap, and after the change its values are the e coordinates",
				Statement{
					Binders:    "∀y:num → real.",
					Hypotheses: []string{"y ∈ «map domain»(q, e, f)"},
					Conclusion: "F(y) ∈ «overlap»(c, e) ∧ («transition»(c, e) ∘ F)(y) = «coordinate map»(q, e, f, y)",
				},
				Simp(Fwd(set_image.ForallInImage)),
				Derive(func(b *Argument) {
					p := b.FixAs[A]("p")
					onSlice := b.Conjuncts(
						b.Assume(),
						"p lies in the source chart",
						"f(p) lies in the domain of e")
					alignment := b.Conjuncts(
						b.Have(
							"F gives the c coordinates of f(p)",
							"f(p) ∈ fst(c) ∧ F(snd(q)(p)) = snd(c)(f(p))",
							By(onSlice[0], aligned.At(p))),
						"f(p) lies in the domain of c",
						"F gives the coordinates in c")
					inBoth := b.Have(
						"f(p) lies in both target chart domains",
						"f(p) ∈ fst(c) ∩ fst(e)",
						BySets(alignment[0], onSlice[1]))
					fp := b.TermAs[B]("f(p)")
					b.Show(
						"the two conclusions hold at the source coordinate of p",
						SplitConj(
							Case(
								"the c coordinates lie in the overlap",
								By(
									inBoth,
									alignment[1],
									set_image.FunInImage.At(
										b.TermAs[Fun2[B, Nat, Real]]("snd(c)"),
										b.TermAs[Set[B]]("fst(c) ∩ fst(e)"), fp))),
							Case(
								"both ways to the e coordinates give the e coordinates of f(p)",
								By(
									injectiveQ,
									injectiveC,
									onSlice[0],
									alignment[0],
									alignment[1],
									functions.ComposeApply.At(b.TermAs[vectorMap]("«transition»(c, e)"), F),
									CoordinateMapAtChartPoint.At(q, e, f, p),
									TransitionAtChartPoint.At(c, e, fp)))))
				}))
			entersOverlap := a.Have(
				"F carries the coordinate domain into the overlap",
				"∀y:(num → real). y ∈ «map domain»(q, e, f) ⇒ F(y) ∈ «overlap»(c, e)",
				By(atPoints))
			composition := a.Have(
				"changing from c to e after F is smooth on the coordinate domain",
				"vec_smooth_map_on⟨n, m⟩(«map domain»(q, e, f), «transition»(c, e) ∘ F)",
				By(
					domainOpen,
					overlapOpen,
					restricted,
					entersOverlap,
					smoothChange,
					vec_smooth.SmoothMapCompose.At(U, V, a.VecFunAt[Real](n, m, "F"), change)))
			a.Show(
				"the e coordinate map agrees there with the smooth composition",
				By(
					domainOpen,
					atPoints,
					composition,
					vec_smooth.VecSmoothMapCongruence.At(
						U,
						a.VecFunAt[Real](n, m, "«transition»(c, e) ∘ F"),
						a.VecFunAt[Real](n, m, "«coordinate map»(q, e, f)"))))
		})

		return ctx.Theorem(headline, func(a *Argument, manifoldM, manifoldN Fact) {
			M := a.TermAs[ManifoldOps[A]]("M")
			N := a.TermAs[ManifoldOps[B]]("N")
			P := a.TermAs[ManifoldOps[pair]]("product_manifold(M, N)")
			m := a.TermAs[Nat]("M.dim")
			n := a.TermAs[Nat]("N.dim")
			total := a.TermAs[Nat]("M.dim + N.dim")
			T := a.TermAs[Set[Set[A]]]("M.topology")
			S := a.TermAs[Set[Set[B]]]("N.topology")
			productTopology := a.TermAs[Set[Set[pair]]]("product_manifold(M, N).topology")
			productSpace := a.TermAs[Set[Set[pair]]]("product_topology(M.topology, N.topology)")
			atlasM := a.TermAs[Set[chartA]]("M.atlas")
			atlasN := a.TermAs[Set[chartB]]("N.atlas")
			first := a.TermAs[Fun[pair, A]]("fst")
			second := a.TermAs[Fun[pair, B]]("snd")
			blockM := a.TermAs[vectorMap]("«first block»")
			blockN := a.TermAs[vectorMap]("«second block»")
			manifoldP := a.Have(
				"the product is a smooth manifold",
				"smooth_manifold_on(product_manifold(M, N))",
				By(manifoldM, manifoldN, ProductManifold.At(M, N)))
			productAtlas := a.Have(
				"the product atlas consists of products of factor atlas charts",
				"product_manifold(M, N).atlas = «product atlas»",
				Simp(Fwd(ProductManifoldDef), Fwd(ManifoldAtlasDef.Inst[pair]())),
				Refl())
			productDim := a.Have(
				"its dimension is the sum of the factor dimensions",
				"product_manifold(M, N).dim = M.dim + N.dim",
				Simp(Fwd(ProductManifoldDef), Fwd(ManifoldDimDef.Inst[pair]())),
				Refl())
			productTop := a.Have(
				"its topology is the product topology",
				"product_manifold(M, N).topology = product_topology(M.topology, N.topology)",
				Simp(Fwd(ProductManifoldDef), Fwd(ManifoldTopologyDef.Inst[pair]())),
				Refl())
			smoothAtlasM := a.Have(
				"the first factor has a smooth atlas",
				"smooth_atlas⟨M.dim⟩(M.topology, M.atlas)",
				By(manifoldM, SmoothManifoldAtlas.At(M)))
			smoothAtlasN := a.Have(
				"the second factor has a smooth atlas",
				"smooth_atlas⟨N.dim⟩(N.topology, N.atlas)",
				By(manifoldN, SmoothManifoldAtlas.At(N)))
			continuousM := a.Have(
				"the first projection is continuous",
				"continuous_map(product_manifold(M, N).topology, M.topology, fst)",
				By(productTop, product_topology.FstContinuous.At(T, S)))
			continuousN := a.Have(
				"the second projection is continuous",
				"continuous_map(product_manifold(M, N).topology, N.topology, snd)",
				By(productTop, product_topology.SndContinuous.At(T, S)))
			aligned := a.Have(
				"in a product chart each padded block smoothly reads its factor coordinates",
				Statement{
					Binders:    "∀c:prod(set(A), A → num → real). ∀d:prod(set(B), B → num → real).",
					Hypotheses: []string{"c ∈ M.atlas", "d ∈ N.atlas"},
					Conclusion: "vec_smooth_map_on⟨M.dim + N.dim, M.dim⟩(«chart image»(«source chart»(c, d)), " +
						"    «first block») ∧ " +
						"vec_smooth_map_on⟨M.dim + N.dim, N.dim⟩(«chart image»(«source chart»(c, d)), «second block») ∧ " +
						"(∀p:prod(A, B). " +
						"    p ∈ fst(«source chart»(c, d)) ⇒ " +
						"    fst(p) ∈ fst(c) ∧ «first block»(snd(«source chart»(c, d), p)) = snd(c, fst(p))) ∧ " +
						"(∀p:prod(A, B). " +
						"    p ∈ fst(«source chart»(c, d)) ⇒ " +
						"    snd(p) ∈ fst(d) ∧ «second block»(snd(«source chart»(c, d), p)) = snd(d, snd(p)))",
				},
				Derive(func(b *Argument) {
					c := b.FixAs[chartA]("c")
					d := b.FixAs[chartB]("d")
					inAtlases := b.Conjuncts(
						b.Assume(),
						"c is in the atlas of M",
						"d is in the atlas of N")
					chartC := b.Have(
						"c is a chart of M",
						"manifold_chart⟨M.dim⟩(M.topology, c)",
						By(inAtlases[0], smoothAtlasM, AtlasDef.At(m, T, atlasM)))
					chartD := b.Have(
						"d is a chart of N",
						"manifold_chart⟨N.dim⟩(N.topology, d)",
						By(inAtlases[1], smoothAtlasN, AtlasDef.At(n, S, atlasN)))
					chart := b.Have(
						"the product of c and d is a chart",
						"manifold_chart⟨M.dim + N.dim⟩(product_topology(M.topology, N.topology), «source chart»(c, d))",
						By(chartC, chartD, ProductChart.At(M, N, c, d)))
					imageOpen := b.Have(
						"the product chart image is Euclidean open",
						"«chart image»(«source chart»(c, d)) ∈ euclidean_topology(M.dim + N.dim)",
						By(chart, ChartImageOpen.At(total, productSpace, b.TermAs[chartPair]("«source chart»(c, d)"))))
					image := b.TermAs[Set[point]]("«chart image»(«source chart»(c, d))")
					vectors := b.Have(
						"the product coordinates lie in ℝᵐ⁺ⁿ",
						"«chart image»(«source chart»(c, d)) ⊆ {y:num → real | vec⟨M.dim + N.dim⟩(y)}",
						By(imageOpen, euclidean_topology.OpenSubsetSpace))
					firstBlock := b.Simplified(
						GroupPremises(vectors, vec_smooth.SmoothCoordinateBlock.At(total, b.TermAs[Nat]("0"), m, image)),
						Fwd(nat_arith.AddLeftZeroClause))
					b.Show(
						"taking each block is smooth and reads the corresponding factor chart",
						SplitConjAll(
							Case(
								"the first block starts at zero",
								By(firstBlock)),
							Case(
								"the second block starts at M.dim",
								By(vectors, vec_smooth.SmoothCoordinateBlock.At(total, m, n, image))),
							Case(
								"the first block reads c at the first factor",
								Derive(func(k *Argument) {
									k.FixAs[pair]("p")
									inProduct := k.Assume()
									inC := k.Have(
										"the first factor of p lies in c",
										"fst(p) ∈ fst(c)",
										BySets(inProduct, pairs.Fst, set_product.InCrossProjections))
									vector := k.Have(
										"the c coordinates of the first factor vanish from M.dim on",
										"vec⟨M.dim⟩(snd(c, fst(p)))",
										By(chartC, inC, ChartCoordinateVector.At(m, T, c, k.TermAs[A]("fst(p)"))))
									k.Show(
										"the first factor lies in c and its padded coordinates equal the first block",
										SplitConj(
											Case(
												"the first factor lies in c",
												By(inC)),
											Case(
												"the padded coordinates agree",
												Simp(Fwd(pairs.Snd)),
												Funext(),
												ByArith(vector, vec_space.VecDef))))
								})),
							Case(
								"the second block reads d at the second factor",
								Derive(func(k *Argument) {
									k.FixAs[pair]("p")
									inProduct := k.Assume()
									inD := k.Have(
										"the second factor of p lies in d",
										"snd(p) ∈ fst(d)",
										BySets(inProduct, pairs.Fst, set_product.InCrossProjections))
									vector := k.Have(
										"the d coordinates of the second factor vanish from N.dim on",
										"vec⟨N.dim⟩(snd(d, snd(p)))",
										By(chartD, inD, ChartCoordinateVector.At(n, S, d, k.TermAs[B]("snd(p)"))))
									k.Show(
										"the second factor lies in d and its padded coordinates equal the second block",
										SplitConj(
											Case(
												"the second factor lies in d",
												By(inD)),
											Case(
												"the padded coordinates agree",
												Simp(Fwd(pairs.Snd)),
												Funext(),
												ByArith(vector, vec_space.VecDef))))
								}))))
				}))
			inCharts := a.Have(
				"each projection is smooth in a product atlas chart and any target atlas chart",
				Statement{
					Binders:    "∀q:prod(set(prod(A, B)), prod(A, B) → num → real).",
					Hypotheses: []string{"q ∈ product_manifold(M, N).atlas"},
					Conclusion: "(∀e:prod(set(A), A → num → real). " +
						"    e ∈ M.atlas ⇒ " +
						"    vec_smooth_map_on⟨product_manifold(M, N).dim, M.dim⟩(«map domain»(q, e, fst), " +
						"        «coordinate map»(q, e, fst))) ∧ " +
						"(∀e:prod(set(B), B → num → real). " +
						"    e ∈ N.atlas ⇒ " +
						"    vec_smooth_map_on⟨product_manifold(M, N).dim, N.dim⟩(«map domain»(q, e, snd), " +
						"        «coordinate map»(q, e, snd)))",
				},
				Derive(func(b *Argument) {
					b.FixAs[chartPair]("q")
					inProductAtlas := b.Assume()
					_, _, factors := b.Unpack2(b.Simplified(inProductAtlas, Fwd(productAtlas)), "c", "d")
					fromFactors := b.Conjuncts(
						factors,
						"c belongs to the atlas of M",
						"d belongs to the atlas of N",
						"q is the product of c and d")
					c := b.TermAs[chartA]("c")
					d := b.TermAs[chartB]("d")
					pairedChart := b.TermAs[chartPair]("«source chart»(c, d)")
					chartC := b.Have(
						"c is a chart of M",
						"manifold_chart⟨M.dim⟩(M.topology, c)",
						By(fromFactors[0], smoothAtlasM, AtlasDef.At(m, T, atlasM)))
					chartD := b.Have(
						"d is a chart of N",
						"manifold_chart⟨N.dim⟩(N.topology, d)",
						By(fromFactors[1], smoothAtlasN, AtlasDef.At(n, S, atlasN)))
					chart := b.Have(
						"their product is a chart of the product manifold",
						"manifold_chart⟨M.dim + N.dim⟩(product_manifold(M, N).topology, «source chart»(c, d))",
						By(productTop, chartC, chartD, ProductChart.At(M, N, c, d)))
					blockData := b.Conjuncts(
						GroupPremises(fromFactors[0], fromFactors[1], aligned.At(c, d)),
						"the first block is smooth",
						"the second block is smooth",
						"the first projection has the c coordinates given by the first block",
						"the second projection has the d coordinates given by the second block")
					b.Show(
						"change from the aligned coordinates to those of each target chart",
						Simp(Fwd(fromFactors[2]), Fwd(productDim)),
						SplitConj(
							Case(
								"the first projection changes from c to the target chart",
								Derive(func(k *Argument) {
									e := k.FixAs[chartA]("e")
									inAtlas := k.Assume()
									chartE := k.Have(
										"e is a chart of M",
										"manifold_chart⟨M.dim⟩(M.topology, e)",
										By(inAtlas, smoothAtlasM, AtlasDef.At(m, T, atlasM)))
									transition := k.Have(
										"the change from c to e is smooth on the overlap",
										"vec_smooth_map_on⟨M.dim, M.dim⟩(«overlap»(c, e), «transition»(c, e))",
										By(fromFactors[0], inAtlas, smoothAtlasM, AtlasDef.At(m, T, atlasM)))
									k.Show(
										"the first block followed by this change gives smooth coordinates in e",
										By(
											chart,
											chartC,
											chartE,
											continuousM,
											blockData[0],
											transition,
											blockData[2],
											At(changeTarget, total, m, productTopology, T, pairedChart, c, e, first, blockM)))
								})),
							Case(
								"the second projection changes from d to the target chart",
								Derive(func(k *Argument) {
									e := k.FixAs[chartB]("e")
									inAtlas := k.Assume()
									chartE := k.Have(
										"e is a chart of N",
										"manifold_chart⟨N.dim⟩(N.topology, e)",
										By(inAtlas, smoothAtlasN, AtlasDef.At(n, S, atlasN)))
									transition := k.Have(
										"the change from d to e is smooth on the overlap",
										"vec_smooth_map_on⟨N.dim, N.dim⟩(«overlap»(d, e), «transition»(d, e))",
										By(fromFactors[1], inAtlas, smoothAtlasN, AtlasDef.At(n, S, atlasN)))
									k.Show(
										"the second block followed by this change gives smooth coordinates in e",
										By(
											chart,
											chartD,
											chartE,
											continuousN,
											blockData[1],
											transition,
											blockData[3],
											At(changeTarget, total, n, productTopology, S, pairedChart, d, e, second, blockN)))
								}))))
				}))
			a.Show(
				"both projections are continuous and pass the atlas tests",
				SplitConj(
					Case(
						"the first projection is smooth",
						By(manifoldP, manifoldM, continuousM, inCharts, SmoothMapDef.At(P, M, first))),
					Case(
						"the second projection is smooth",
						By(manifoldP, manifoldN, continuousN, inCharts, SmoothMapDef.At(P, N, second)))))
		})
	}),
})}

// SmoothProductPair — two smooth maps from one manifold into M and N pair
// into a smooth map into their product.
var SmoothProductPair = smoothProductPairThm{family.Add(registry.ProofEntry{
	Name: "SmoothProductPair",
	Key:  "prop_e0244d5f5d30fd9c",
	Reading: "The product-chart preimage is the intersection of the two factor " +
		"preimages. Its coordinate image lies in both factor coordinate domains, so the " +
		"smooth factor coordinates restrict to that common domain and join in two blocks.",
	Build: family.Theorem(Statement{
		Binders: "∀P:manifold_ops(C). ∀M:manifold_ops(A). ∀N:manifold_ops(B). ∀f:(C → A). ∀g:(C → B).",
		Hypotheses: []string{
			"smooth_manifold_map(P, M, f)",
			"smooth_manifold_map(P, N, g)",
		},
		Conclusion: "smooth_manifold_map(P, product_manifold(M, N), λx:C. (f(x), g(x)))",
		Abbrev: Abbrev{
			{Name: "paired map", Text: "λx:C. (f(x), g(x))"},
			{Name: "product atlas", Text: "{q:prod(set(prod(A, B)), prod(A, B) → num → real) | " +
				"    ∃d:prod(set(A), A → num → real). ∃e:prod(set(B), B → num → real). " +
				"        d ∈ M.atlas ∧ e ∈ N.atlas ∧ q = «product chart»(M, N, d, e)}"},
			{Name: "chart product", Text: "«product chart»(M, N, d, e)"},
			{Name: "U", Text: "«map domain»(c, d, f)"},
			{Name: "V", Text: "«map domain»(c, e, g)"},
			{Name: "W", Text: "«map domain»(c, «chart product», «paired map»)"},
			{Name: "F", Text: "«coordinate map»(c, d, f)"},
			{Name: "G", Text: "«coordinate map»(c, e, g)"},
		},
	},
		func(
			a *Argument,
			P *Expr[ManifoldOps[C]],
			M *Expr[ManifoldOps[A]],
			N *Expr[ManifoldOps[B]],
			f *Arrow[C, A],
			g *Arrow[C, B],
			smoothF, smoothG Fact,
		) {
			manifolds := a.Conjuncts(
				a.Have(
					"P, M and N are smooth manifolds",
					"smooth_manifold_on(P) ∧ smooth_manifold_on(M) ∧ smooth_manifold_on(N)",
					By(smoothF, smoothG, SmoothMapManifolds.At(P, M, f), SmoothMapManifolds.At(P, N, g))),
				"P is a smooth manifold",
				"M is a smooth manifold",
				"N is a smooth manifold")
			product := a.TermAs[ManifoldOps[Prod[A, B]]]("product_manifold(M, N)")
			pair := a.TermAs[Fun[C, Prod[A, B]]]("«paired map»")
			productManifold := a.Have(
				"the target product is a smooth manifold",
				"smooth_manifold_on(product_manifold(M, N))",
				By(manifolds[1], manifolds[2], ProductManifold))
			topology := a.Have(
				"P carries a topology",
				"is_topology(P.topology)",
				By(manifolds[0], SmoothManifoldTopology))
			projections := a.Have(
				"the two projections of the pairing are continuous",
				"continuous_map(P.topology, M.topology, λx:C. fst((f(x), g(x)))) ∧ "+
					"continuous_map(P.topology, N.topology, λx:C. snd((f(x), g(x))))",
				Simp(Fwd(pairs.Fst), Fwd(pairs.Snd)),
				By(smoothF, smoothG, SmoothMapContinuous.At(P, M, f), SmoothMapContinuous.At(P, N, g)))
			continuousPair := a.Have(
				"the pairing is continuous for the product topology",
				"continuous_map(P.topology, product_manifold(M, N).topology, «paired map»)",
				Simp(Fwd(ProductManifoldDef), Fwd(ManifoldTopologyDef.Inst[Prod[A, B]]())),
				By(
					topology,
					projections,
					product_topology.PairedContinuousIff.At(
						a.TermAs[Set[Set[C]]]("P.topology"),
						a.TermAs[Set[Set[A]]]("M.topology"),
						a.TermAs[Set[Set[B]]]("N.topology"),
						pair)))
			atlas := a.Have(
				"the target atlas consists of products of factor charts",
				"product_manifold(M, N).atlas = «product atlas»",
				Simp(Fwd(ProductManifoldDef), Fwd(ManifoldAtlasDef.Inst[Prod[A, B]]())),
				Refl())
			coordinates := a.Have(
				"the pairing is smooth in each pair of atlas charts",
				Statement{
					Binders:    "∀c:prod(set(C), C → num → real). ∀q:prod(set(prod(A, B)), prod(A, B) → num → real).",
					Hypotheses: []string{"c ∈ P.atlas", "q ∈ product_manifold(M, N).atlas"},
					Conclusion: "vec_smooth_map_on⟨P.dim, product_manifold(M, N).dim⟩( " +
						"    «map domain»(c, q, «paired map»), «coordinate map»(c, q, «paired map»))",
				},
				Derive(func(b *Argument) {
					b.FixAs[Prod[Set[C], Fun2[C, Nat, Real]]]("c")
					b.FixAs[Prod[Set[Prod[A, B]], Fun2[Prod[A, B], Nat, Real]]]("q")
					charts := b.Conjuncts(
						b.Assume(),
						"c is in the source atlas",
						"q is in the product atlas")
					_, _, factors := b.Unpack2(
						b.Simplified(charts[1], Fwd(atlas)),
						"d",
						"e")
					parts := b.Conjuncts(
						factors,
						"d is in the atlas of M",
						"e is in the atlas of N",
						"q is their product")
					preimage := b.Have(
						"the product-chart preimage is the intersection of the factor preimages in c",
						"«chartPreimage»(c, «paired map», fst(«chart product»)) = "+
							"«chartPreimage»(c, f, fst(d)) ∩ «chartPreimage»(c, g, fst(e))",
						Simp(Fwd(pairs.Fst.Inst(
							TypeBinder.BindA[Set[Prod[A, B]]](),
							TypeBinder.BindB[Fun2[Prod[A, B], Nat, Real]]()))),
						BySets(set_product.InCross))
					domain := b.Have(
						"the pairing's coordinate domain lies in both factor coordinate domains",
						"«W» ⊆ «U» ∩ «V»",
						Simp(Fwd(preimage)),
						By(set_image.ImageInterSubset))
					factorSmooth := b.Conjuncts(
						b.Have(
							"the coordinate maps of f and g are smooth on their own domains",
							"vec_smooth_map_on⟨P.dim, M.dim⟩(«U», «F») ∧ vec_smooth_map_on⟨P.dim, N.dim⟩(«V», «G»)",
							By(
								smoothF,
								smoothG,
								charts[0],
								parts[0],
								parts[1],
								SmoothMapDef.At(P, M, f),
								SmoothMapDef.At(P, N, g))),
						"F is smooth on U",
						"G is smooth on V")
					first := b.Have(
						"F remains smooth on the pairing's domain",
						"vec_smooth_map_on⟨P.dim, M.dim⟩(«W», «F»)",
						Derive(func(c *Argument) {
							within := c.Have(
								"W lies in U",
								"«W» ⊆ «U»",
								BySets(domain))
							c.Show(
								"restrict F to W",
								By(
									within,
									factorSmooth[0],
									Where(vec_smooth.VecSmoothMapSubset, "U",
										c.TermAs[Set[Fun[Nat, Real]]]("«U»"))))
						}))
					second := b.Have(
						"G remains smooth on the pairing's domain",
						"vec_smooth_map_on⟨P.dim, N.dim⟩(«W», «G»)",
						Derive(func(c *Argument) {
							within := c.Have(
								"W lies in V",
								"«W» ⊆ «V»",
								BySets(domain))
							c.Show(
								"restrict G to W",
								By(
									within,
									factorSmooth[1],
									Where(vec_smooth.VecSmoothMapSubset, "U",
										c.TermAs[Set[Fun[Nat, Real]]]("«V»"))))
						}))
					blocks := b.Have(
						"the product coordinates join F and G and are zero beyond both blocks",
						"«coordinate map»(c, «chart product», «paired map») = "+
							"(λy:num → real. λi:num. "+
							"    COND(i < M.dim, "+
							"        «coordinate map»(c, d, f, y, i), "+
							"        COND(i < M.dim + N.dim, «coordinate map»(c, e, g, y, i - M.dim), &0)))",
						Simp(Fwd(functions.ComposeApply), Fwd(pairs.Fst), Fwd(pairs.Snd)),
						Refl())
					k := b.TermAs[Nat]("P.dim")
					m := b.TermAs[Nat]("M.dim")
					n := b.TermAs[Nat]("N.dim")
					b.Show(
						"the joined coordinates are smooth on W",
						Simp(Fwd(parts[2]), Fwd(ProductManifoldDef), Fwd(ManifoldDimDef.Inst[Prod[A, B]]())),
						Simp(Fwd(blocks)),
						By(
							first,
							second,
							vec_smooth.SmoothMapConcat.At(b.TermAs[Set[Fun[Nat, Real]]]("«W»"),
								b.VecFunAt[Real](k, m, "«F»"),
								b.VecFunAt[Real](k, n, "«G»"))))
				}))
			a.Show(
				"the pairing is continuous and smooth in the atlas charts",
				By(manifolds[0], productManifold, continuousPair, coordinates, SmoothMapDef.At(P, product, pair)))
		}),
})}

// SmoothProductSlice — a smooth map H on M × J, J open in ℝ¹, read on the
// slice M × {y} at a point y of J is a smooth map on M: x ↦ (x, y) pairs the
// identity with a constant map, so it is smooth into the product, and H after
// it is smooth.
var SmoothProductSlice = smoothProductSliceThm{family.Add(registry.ProofEntry{
	Name: "SmoothProductSlice",
	Key:  "prop_cf0b30f6b82dbe6d",
	Build: family.Theorem(Statement{
		Binders: "∀M:smooth_manifold_on(A). " +
			"∀N:manifold_ops(B). " +
			"∀J:set(num → real). " +
			"∀H:(prod(A, num → real) → B). " +
			"∀y:(num → real).",
		Hypotheses: []string{
			"J ∈ euclidean_topology(1)",
			"y ∈ J",
			"smooth_manifold_map(product_manifold(M, euclidean_open_manifold(1, J)), N, H)",
		},
		Conclusion: "smooth_manifold_map(M, N, λx:A. H((x, y)))",
	},
		func(
			a *Argument,
			manifold Fact,
			N *Expr[ManifoldOps[B]],
			J *Expr[Set[Fun[Nat, Real]]],
			H *Arrow[Prod[A, Fun[Nat, Real]], B],
			y *Arrow[Nat, Real],
			open, yIn, smoothH Fact,
		) {
			onJ := a.Have(
				"y is a point of the manifold J",
				"y ∈ ⋃euclidean_open_manifold(1, J).topology",
				Simp(Fwd(EuclideanOpenManifoldDef), Fwd(topological_space.SubtopologySpace)),
				BySets(open, yIn))
			inclusion := a.Have(
				"x ↦ (x, y) pairs the identity with a constant map, so it is smooth into the product",
				"smooth_manifold_map(M, product_manifold(M, euclidean_open_manifold(1, J)), λx:A. (x, y))",
				By(
					manifold,
					open,
					EuclideanOpenManifold,
					onJ,
					SmoothMapIdentity,
					SmoothMapConstant,
					SmoothProductPair,
					functions.IdentityApply))
			a.Show(
				"and H after it is smooth",
				By(inclusion, smoothH, SmoothMapCompose, functions.ComposeApply))
		}),
})}
