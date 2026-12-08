// plane_orientation.go — a rectangle with unique left and right contacts for a compact plane set.

package euclidean_topology

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/real/real_topology"
	"github.com/euc-ai/xugo/library/proofs/real/tower/real_construction"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_product"
	"github.com/euc-ai/xugo/library/proofs/topology/compact"
	"github.com/euc-ai/xugo/library/proofs/topology/continuous"
	"github.com/euc-ai/xugo/library/proofs/topology/product_topology"
	"github.com/euc-ai/xugo/library/proofs/topology/real_valued"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_space"
	"github.com/euc-ai/xugo/library/registry"
	"github.com/euc-ai/xugo/prover/proof"
)

// CompactPlaneRectangleOrientation — a compact plane set with two distinct
// points has a farthest pair, and a similarity of the plane places that
// pair at the same height, each point the sole contact of the image with
// its vertical side of a rectangle whose top and bottom lie strictly
// beyond the image. «similarity»(a, b) sends x to (a·x(0) + b·x(1),
// a·x(1) − b·x(0)); for a² + b² > 0 it is a homeomorphism, its inverse the
// similarity at «inverseA»(a, b) = a/(a² + b²) and «inverseB»(a, b) =
// −b/(a² + b²); «D» is the squared distance. At (a, b) = v − u for a
// farthest pair u, v, the similarity puts u and v at one height, u to the
// left; every point of the set is no farther from u or from v than they
// are from each other, so its image lies between theirs across and meets
// the vertical through u or v only there. The image is compact, so its
// heights lie between those of a lowest and a highest point, and one
// below and one above them bound the rectangle.
var CompactPlaneRectangleOrientation = compactPlaneRectangleOrientationThm{family.Add(registry.ProofEntry{
	Name: "CompactPlaneRectangleOrientation",
	Key:  "prop_81c6ee600f99869a",
	Build: family.Sections(Statement{
		Binders: "∀c:set(num → real).",
		Hypotheses: []string{
			"compact_in(euclidean_topology(2), c)",
			"∃u v:(num → real). u ∈ c ∧ v ∈ c ∧ u ≠ v",
		},
		Conclusion: "∃f:((num → real) → num → real). ∃a b:(num → real). ∃l r:real. " +
			"    homeomorphic_map(euclidean_topology(2), euclidean_topology(2), f) ∧ " +
			"    a ∈ image(f, c) ∧ " +
			"    b ∈ image(f, c) ∧ " +
			"    a(0) = l ∧ " +
			"    b(0) = r ∧ " +
			"    l < r ∧ " +
			"    (∀z:(num → real). " +
			"        z ∈ image(f, c) ⇒ l ≤ z(0) ∧ z(0) ≤ r ∧ (z(0) = l ⇒ z = a) ∧ (z(0) = r ⇒ z = b)) ∧ " +
			"    (∃h lo hi:real. " +
			"        a(1) = h ∧ " +
			"        b(1) = h ∧ " +
			"        lo < h ∧ " +
			"        h < hi ∧ " +
			"        (∀z:(num → real). z ∈ image(f, c) ⇒ lo < z(1) ∧ z(1) < hi))",
		Abbrev: Abbrev{
			{Name: "P", Text: "product_topology(euclidean_topology(2), euclidean_topology(2))"},
			{Name: "sq", Text: "λt:real. t * t"},
			{Name: "D", Text: "λx:(num → real). λy:(num → real). «sq»(x(0) - y(0)) + «sq»(x(1) - y(1))"},
			{Name: "similarity", Text: "λa:real. λb:real. λx:(num → real). λi:num. " +
				"    COND(i = 0, a * x(0) + b * x(1), COND(i = 1, a * x(1) - b * x(0), &0))"},
			{Name: "inverseA", Text: "λa:real. λb:real. a * real_inv(«sq»(a) + «sq»(b))"},
			{Name: "inverseB", Text: "λa:real. λb:real. -b * real_inv(«sq»(a) + «sq»(b))"},
			{Name: "aligned", Text: "λu:(num → real). λv:(num → real). «similarity»(v(0) - u(0), v(1) - u(1))"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		type point = Fun[Nat, Real]
		type pair = Prod[point, point]
		pointEquality := ctx.Lemma(Statement{
			Binders:    "∀x y:(num → real).",
			Hypotheses: []string{"vec⟨2⟩(x)", "vec⟨2⟩(y)", "x(0) = y(0)", "x(1) = y(1)"},
			Conclusion: "x = y",
		}, func(a *Argument, x, y *Expr[point], vectorX, vectorY, first, second Fact) {
			agree := a.Have(
				"x and y agree at every index below 2",
				"∀i:num. i < 2 ⇒ x(i) = y(i)",
				Derive(func(b *Argument) {
					b.FixAs[Nat]("i")
					below := b.Assume()
					which := b.Have(
						"the index is zero or one",
						"i = 0 ∨ i = 1",
						ByArith(below))
					b.Show(
						"where they agree by hypothesis",
						By(Normalized, which, first, second))
				}))
			a.Show(
				"and two vectors of the plane agreeing below 2 are equal",
				By(
					agree,
					vec_space.Extensionality.At(
						a.TermAs[Real]("&0"), proof.InhabitFrom(x, vectorX), proof.InhabitFrom(y, vectorY))))
		})
		squaredDistance := ctx.Lemma("∀x y:(num → real). "+
			"    &0 ≤ «D»(x, y) ∧ "+
			"    («D»(x, y) = &0 ⇒ x(0) = y(0) ∧ x(1) = y(1))", func(a *Argument, x, y *Expr[point]) {
			a.Show(
				"the squared distance, unlike the distance a polynomial in the "+
					"coordinates, is a sum of two squares, zero only where both are",
				ByArith())
		})
		similarityVector := ctx.Lemma("∀a b:real. ∀x:(num → real). vec⟨2⟩(«similarity»(a, b, x))",
			func(arg *Argument, a, b *Expr[Real], x *Expr[point]) {
				arg.Do(Unfold(vec_space.VecDef))
				arg.FixAs[Nat]("i")
				tail := arg.Assume()
				arg.Show(
					"the similarity has zero padding from index two onward",
					ByArith(tail))
			})
		similarityContinuous := ctx.Lemma("∀a b:real. "+
			"    continuous_map(euclidean_topology(2), euclidean_topology(2), «similarity»(a, b))",
			func(arg *Argument, a, b *Expr[Real]) {
				plane := arg.TermAs[Set[Set[point]]]("euclidean_topology(2)")
				two := arg.TermAs[Nat]("2")
				zero, one := arg.TermAs[Nat]("0"), arg.TermAs[Nat]("1")
				projection0 := arg.TermAs[Fun[point, Real]]("λx:(num → real). x(0)")
				projection1 := arg.TermAs[Fun[point, Real]]("λx:(num → real). x(1)")
				constantA := arg.TermAs[Fun[point, Real]]("λx:(num → real). a")
				constantB := arg.TermAs[Fun[point, Real]]("λx:(num → real). b")
				values := arg.Have(
					"the similarity takes values in the plane",
					"∀x:(num → real). x ∈ ⋃euclidean_topology(2) ⇒ vec⟨2⟩(«similarity»(a, b, x))",
					By(At(similarityVector, a, b)))
				coords := arg.Have(
					"both coordinates are continuous linear combinations of projections",
					Statement{
						Binders:    "∀i:num.",
						Hypotheses: []string{"i < 2"},
						Conclusion: "continuous_map(euclidean_topology(2), " +
							"    real_topology, " +
							"    λx:(num → real). «similarity»(a, b, x, i))",
					},
					Derive(func(b *Argument) {
						b.FixAs[Nat]("i")
						active := b.Assume()
						b.Cases(b.Term("i = 0"))
						b.When(
							"the first coordinate is a sum",
							func(c *Argument, first Fact) {
								c.Show(
									"a fixed multiple of each projection is continuous and so is their sum",
									By(
										first,
										EuclideanTopology.At(two),
										CoordinateContinuous.At(two, zero),
										CoordinateContinuous.At(two, one),
										continuous.Constant,
										real_topology.RealSpace,
										set_basic.InUniv,
										real_valued.ContinuousRealMul.At(plane, constantA, projection0),
										real_valued.ContinuousRealMul.At(plane, constantB, projection1),
										real_valued.ContinuousRealAdd.At(plane, c.TermAs[Fun[point, Real]]("λx:(num → real). a * x(0)"),
											c.TermAs[Fun[point, Real]]("λx:(num → real). b * x(1)"))))
							})
						b.Otherwise(
							"the second coordinate is a difference",
							func(c *Argument, later Fact) {
								second := c.Have(
									"the active index is one",
									"i = 1",
									ByArith(active, later))
								form := c.Have(
									"the difference of the fixed multiples is continuous",
									"continuous_map(euclidean_topology(2), real_topology, λx:(num → real). a * x(1) - b * x(0))",
									By(
										EuclideanTopology.At(two),
										CoordinateContinuous.At(two, zero),
										CoordinateContinuous.At(two, one),
										continuous.Constant,
										real_topology.RealSpace,
										set_basic.InUniv,
										real_valued.ContinuousRealMul.At(plane, constantA, projection1),
										real_valued.ContinuousRealMul.At(plane, constantB, projection0),
										real_valued.ContinuousRealSub.At(plane, c.TermAs[Fun[point, Real]]("λx:(num → real). a * x(1)"),
											c.TermAs[Fun[point, Real]]("λx:(num → real). b * x(0)"))))
								c.Show(
									"this difference is coordinate one",
									ByArith(second, form))
							})
					}))
				arg.Show(
					"the coordinate criterion gives continuity into the plane",
					By(
						values,
						coords,
						EuclideanTopology.At(two),
						ContinuousIffCoordinates.At(two, plane, arg.TermAs[Fun2[point, Nat, Real]]("«similarity»(a, b)"))))
			})
		composeSimilarities := ctx.Lemma("∀a b c d:real. ∀x:(num → real). "+
			"    «similarity»(a, b, «similarity»(c, d, x)) = «similarity»(a * c - b * d, a * d + b * c, x)",
			func(arg *Argument, a, b, c, d *Expr[Real], x *Expr[point]) {
				arg.Show(
					"composing the linear formulas multiplies their two-by-two matrices",
					Funext(),
					StripQuant(),
					ByArith())
			})
		homeomorphism := ctx.Lemma(Statement{
			Binders:    "∀a b:real.",
			Hypotheses: []string{"&0 < «sq»(a) + «sq»(b)"},
			Conclusion: "homeomorphic_map(euclidean_topology(2), euclidean_topology(2), «similarity»(a, b))",
		}, func(arg *Argument, a, b *Expr[Real], positive Fact) {
			zero, one := arg.TermAs[Real]("&0"), arg.TermAs[Real]("&1")
			two := arg.TermAs[Nat]("2")
			inverseA, inverseB := arg.TermAs[Real]("«inverseA»(a, b)"), arg.TermAs[Real]("«inverseB»(a, b)")
			arg.Do(Unfold(continuous.HomeomorphicMap), SplitConj(
				Case(
					"the similarity is continuous",
					By(At(similarityContinuous, a, b))),
				Case(
					"the transpose divided by the squared scale gives a continuous inverse",
					Derive(func(inv *Argument) {
						inv.Take(inv.TermAs[Fun2[point, Nat, Real]]("«similarity»(«inverseA»(a, b), «inverseB»(a, b))"))
						coefficients := inv.Have(
							"both matrix products have the coefficients of the identity",
							"«inverseA»(a, b) * a - «inverseB»(a, b) * b = &1 ∧ "+
								"«inverseA»(a, b) * b + «inverseB»(a, b) * a = &0 ∧ "+
								"a * «inverseA»(a, b) - b * «inverseB»(a, b) = &1 ∧ "+
								"a * «inverseB»(a, b) + b * «inverseA»(a, b) = &0",
							ByArith(positive, At(real_construction.MulLeftInverse, inv.TermAs[Real]("«sq»(a) + «sq»(b)"))))
						identity := inv.Have(
							"the identity matrix fixes every vector of the plane",
							"∀x:(num → real). x ∈ ⋃euclidean_topology(2) ⇒ «similarity»(&1, &0, x) = x",
							Derive(func(c *Argument) {
								x := c.FixAs[point]("x")
								inPlane := c.Assume()
								vector := c.Have(
									"x is a two-dimensional vector",
									"vec⟨2⟩(x)",
									BySets(inPlane, EuclideanSpace.At(two)))
								c.Show(
									"the active entries agree",
									ByArith(
										vector,
										At(similarityVector, one, zero, x),
										At(pointEquality, c.TermAs[point]("«similarity»(&1, &0, x)"), x)))
							}))
						inverse := inv.Have(
							"both composites fix every point in the plane",
							Statement{
								Binders:    "∀x:(num → real).",
								Hypotheses: []string{"x ∈ ⋃euclidean_topology(2)"},
								Conclusion: "«similarity»(«inverseA»(a, b), «inverseB»(a, b), «similarity»(a, b, x)) = x ∧ " +
									"«similarity»(a, b, «similarity»(«inverseA»(a, b), «inverseB»(a, b), x)) = x",
							},
							Derive(func(c *Argument) {
								x := c.FixAs[point]("x")
								inPlane := c.Assume()
								c.Show(
									"the two products reduce to the identity matrix",
									By(
										inPlane,
										coefficients,
										identity.At(x),
										At(composeSimilarities, inverseA, inverseB, a, b, x),
										At(composeSimilarities, a, b, inverseA, inverseB, x)))
							}))
						inv.Show(
							"the same continuity argument applies to the inverse matrix",
							By(inverse, At(similarityContinuous, inverseA, inverseB)))
					})),
			))
		})
		coordinateDifference := ctx.Lemma("∀i:num. "+
			"    continuous_map(«P», "+
			"        real_topology, "+
			"        λp:prod(num → real, num → real). fst(p)(i) - snd(p)(i))", func(a *Argument, i *Expr[Nat]) {
			plane, line :=
				a.TermAs[Set[Set[point]]]("euclidean_topology(2)"), a.TermAs[Set[Set[Real]]]("real_topology")
			product := a.TermAs[Set[Set[pair]]]("«P»")
			first, second := a.TermAs[Fun[pair, point]]("fst"), a.TermAs[Fun[pair, point]]("snd")
			coordinate := a.TermAs[Fun[point, Real]]("λx:(num → real). x(i)")
			two := a.TermAs[Nat]("2")
			a.Show(
				"the coordinate difference is the difference of the coordinate maps after the projections",
				By(
					EuclideanTopology.At(two),
					product_topology.ProductTopology.At(plane, plane),
					CoordinateContinuous.At(two, i),
					product_topology.FstContinuous.At(plane, plane),
					product_topology.SndContinuous.At(plane, plane),
					continuous.Compose.At(product, plane, first, line, coordinate),
					continuous.Compose.At(product, plane, second, line, coordinate),
					At(functions.ComposeApply, coordinate, first),
					At(functions.ComposeApply, coordinate, second),
					real_valued.ContinuousRealSub.At(
						product,
						a.TermAs[Fun[pair, Real]]("λp:prod(num → real, num → real). fst(p)(i)"),
						a.TermAs[Fun[pair, Real]]("λp:prod(num → real, num → real). snd(p)(i)"))))
		})
		distanceContinuous := ctx.Lemma("continuous_map(«P», "+
			"    real_topology, "+
			"    λp:prod(num → real, num → real). «D»(fst(p), snd(p)))", func(a *Argument) {
			plane := a.TermAs[Set[Set[point]]]("euclidean_topology(2)")
			product := a.TermAs[Set[Set[pair]]]("«P»")
			first := a.TermAs[Fun[pair, Real]]("λp:prod(num → real, num → real). fst(p)(0) - snd(p)(0)")
			second := a.TermAs[Fun[pair, Real]]("λp:prod(num → real, num → real). fst(p)(1) - snd(p)(1)")
			a.Show(
				"the squared distance is the sum of squares of the two coordinate differences",
				By(
					EuclideanTopology.At(a.TermAs[Nat]("2")),
					product_topology.ProductTopology.At(plane, plane),
					At(coordinateDifference, a.TermAs[Nat]("0")),
					At(coordinateDifference, a.TermAs[Nat]("1")),
					real_valued.ContinuousRealMul.At(product, first, first),
					real_valued.ContinuousRealMul.At(product, second, second),
					real_valued.ContinuousRealAdd.At(
						product,
						a.TermAs[Fun[pair, Real]]("λp:prod(num → real, num → real). «sq»(fst(p)(0) - snd(p)(0))"),
						a.TermAs[Fun[pair, Real]]("λp:prod(num → real, num → real). «sq»(fst(p)(1) - snd(p)(1))"))))
		})
		farthestPair := ctx.Lemma(Statement{
			Binders:    "∀c:set(num → real).",
			Hypotheses: []string{"compact_in(euclidean_topology(2), c)", "c ≠ ∅"},
			Conclusion: "∃u v:(num → real). " +
				"    u ∈ c ∧ v ∈ c ∧ (∀x y:(num → real). x ∈ c ∧ y ∈ c ⇒ «D»(x, y) ≤ «D»(u, v))",
		}, func(a *Argument, c *Expr[Set[point]], compactC, nonempty Fact) {
			plane := a.TermAs[Set[Set[point]]]("euclidean_topology(2)")
			product := a.TermAs[Set[Set[pair]]]("«P»")
			pairsInC := a.TermAs[Set[pair]]("set_cross(c, c)")
			distance := a.TermAs[Fun[pair, Real]]("λp:prod(num → real, num → real). «D»(fst(p), snd(p))")
			compactPairs := a.Have(
				"the set of pairs is compact",
				"compact_in(«P», set_cross(c, c))",
				By(
					compactC,
					EuclideanTopology.At(a.TermAs[Nat]("2")),
					product_topology.CompactProduct.At(plane, plane, c, c)))
			p, maximum := a.ObtainAs[pair](
				"squared distance attains a maximum on the compact product",
				"∃p:prod(num → real, num → real). "+
					"    p ∈ set_cross(c, c) ∧ "+
					"    (∀q:prod(num → real, num → real). "+
					"        q ∈ set_cross(c, c) ⇒ «D»(fst(q), snd(q)) ≤ «D»(fst(p), snd(p)))",
				By(
					compactPairs,
					nonempty,
					distanceContinuous,
					set_product.CrossEmptyIff.At(c, c),
					real_valued.ContinuousCompactMaximum.At(product, distance, pairsInC)))
			parts := a.Conjuncts(
				maximum,
				"the maximizing pair lies in the product",
				"every pair has smaller or equal squared distance")
			a.Take(a.TermAs[point]("fst(p)"))
			a.Take(a.TermAs[point]("snd(p)"))
			bounds := a.Have(
				"the maximum bounds the distance between any two points of c",
				"∀x y:(num → real). x ∈ c ∧ y ∈ c ⇒ «D»(x, y) ≤ «D»(fst(p), snd(p))",
				Derive(func(b *Argument) {
					x := b.FixAs[point]("x")
					y := b.FixAs[point]("y")
					inside := b.Assume()
					b.Show(
						"apply maximality to the pair of points",
						By(
							inside,
							parts[1].At(b.TermAs[pair]("(x, y)")),
							set_product.InCross.At(c, c, x, y),
							At(pairs.Fst, x, y),
							At(pairs.Snd, x, y)))
				}))
			a.Show(
				"the maximizing pair consists of two points of c",
				By(parts[0], bounds, set_product.InCrossProjections.At(c, c, p)))
		})
		extremeProjections := ctx.Lemma(Statement{
			Binders: "∀u v x:(num → real).",
			Hypotheses: []string{
				"vec⟨2⟩(u)", "vec⟨2⟩(v)", "vec⟨2⟩(x)", "«D»(x, v) ≤ «D»(u, v)", "«D»(x, u) ≤ «D»(u, v)",
			},
			Conclusion: "«aligned»(u, v, u, 0) ≤ «aligned»(u, v, x, 0) ∧ " +
				"«aligned»(u, v, x, 0) ≤ «aligned»(u, v, v, 0) ∧ " +
				"(«aligned»(u, v, x, 0) = «aligned»(u, v, u, 0) ⇒ x = u) ∧ " +
				"(«aligned»(u, v, x, 0) = «aligned»(u, v, v, 0) ⇒ x = v)",
		}, func(a *Argument, u, v, x *Expr[point], vectorU, vectorV, vectorX, toV, toU Fact) {
			leftDistance, rightDistance := At(squaredDistance, x, u), At(squaredDistance, x, v)
			bounds := a.Have(
				"the squared-distance bounds at u and v bound the projection and force zero distance at equality",
				"«aligned»(u, v, u, 0) ≤ «aligned»(u, v, x, 0) ∧ "+
					"«aligned»(u, v, x, 0) ≤ «aligned»(u, v, v, 0) ∧ "+
					"(«aligned»(u, v, x, 0) = «aligned»(u, v, u, 0) ⇒ «D»(x, u) = &0) ∧ "+
					"(«aligned»(u, v, x, 0) = «aligned»(u, v, v, 0) ⇒ «D»(x, v) = &0)",
				ByArith(toV, toU, leftDistance, rightDistance))
			a.Show(
				"at zero distance the two points coincide",
				By(
					bounds,
					vectorU,
					vectorV,
					vectorX,
					leftDistance,
					rightDistance,
					At(pointEquality, x, u),
					At(pointEquality, x, v)))
		})
		return ctx.Theorem(headline, func(a *Argument, c *Expr[Set[point]], compactC, twoPoints Fact) {
			plane := a.TermAs[Set[Set[point]]]("euclidean_topology(2)")
			two := a.TermAs[Nat]("2")
			one := a.TermAs[Nat]("1")
			x, y, different := a.Unpack2As[point, point](twoPoints, "x", "y")
			nonempty := a.Have(
				"the set contains a point",
				"c ≠ ∅",
				By(Normalized, different, set_basic.MemberNotEmpty.At(c)))
			inPlane := a.Have(
				"the compact set lies in the carrier of the plane",
				"c ⊆ ⋃euclidean_topology(2)",
				By(compactC, compact.CompactInDef.At(plane, c)))
			vectors := a.Have(
				"each point of c is a two-dimensional vector",
				"∀w:(num → real). w ∈ c ⇒ vec⟨2⟩(w)",
				BySets(inPlane, EuclideanSpace.At(two)))
			u, v, maximizes := a.Obtain2As[point, point](
				"take two points achieving the maximum squared distance",
				"∃u v:(num → real). u ∈ c ∧ v ∈ c ∧ (∀w z:(num → real). w ∈ c ∧ z ∈ c ⇒ «D»(w, z) ≤ «D»(u, v))",
				By(nonempty, compactC, At(farthestPair, c)))
			parts := a.Conjuncts(
				maximizes,
				"u lies in c",
				"v lies in c",
				"no pair is farther apart")
			coordinatesDiffer := a.Have(
				"the distinct points differ in at least one active coordinate",
				"¬(x(0) = y(0) ∧ x(1) = y(1))",
				By(Normalized, different, vectors.At(x), vectors.At(y), At(pointEquality, x, y)))
			positive := a.Have(
				"those two points have positive squared distance",
				"&0 < «D»(x, y)",
				ByArith(coordinatesDiffer, At(squaredDistance, x, y)))
			scale := a.Have(
				"the farthest pair has positive squared distance",
				"&0 < «D»(v, u)",
				ByArith(different, positive, parts[2].At(x, y)))
			oriented := a.TermAs[Fun2[point, Nat, Real]]("«aligned»(u, v)")
			left := a.TermAs[point]("«aligned»(u, v, u)")
			right := a.TermAs[point]("«aligned»(u, v, v)")
			turn := a.Have(
				"alignment along the farthest pair gives a homeomorphism",
				"homeomorphic_map(euclidean_topology(2), euclidean_topology(2), «aligned»(u, v))",
				By(scale, At(homeomorphism, a.TermAs[Real]("v(0) - u(0)"), a.TermAs[Real]("v(1) - u(1)"))))
			contacts := a.Have(
				"the two contacts are images of points of c",
				"«aligned»(u, v, u) ∈ image(«aligned»(u, v), c) ∧ «aligned»(u, v, v) ∈ image(«aligned»(u, v), c)",
				By(
					parts[0],
					parts[1],
					set_basic.InImage.At(oriented, c, left),
					set_basic.InImage.At(oriented, c, right)))
			image := a.TermAs[Set[point]]("image(«aligned»(u, v), c)")
			imageCompact := a.Have(
				"the aligned image of c is compact, and not empty, holding the image of u",
				"compact_in(euclidean_topology(2), image(«aligned»(u, v), c)) ∧ image(«aligned»(u, v), c) ≠ ∅",
				By(
					compactC,
					continuous.ImageCompact.Read(continuous.HomeomorphismContinuous.Read(turn)).At(c),
					contacts,
					set_basic.MemberNotEmpty.At(image)))
			_, _, extremes := a.Unpack2As[point, point](
				GroupPremises(imageCompact, CompactCoordinateExtremes.At(two, one, image)), "m", "M")
			bounds := a.Conjuncts(
				extremes,
				"m is a lowest point of the aligned image",
				"M a highest one",
				"every point of the image lies between them in height")
			heights := a.Have(
				"so every point of the aligned image lies strictly "+
					"between one below the height of m and one above that of M",
				"∀z:(num → real). z ∈ image(«aligned»(u, v), c) ⇒ m(1) - &1 < z(1) ∧ z(1) < M(1) + &1",
				Derive(func(b *Argument) {
					z := b.FixAs[point]("z")
					inImage := b.Assume()
					b.Show(
						"its height lies between those of m and M",
						ByArith(inImage, bounds[2].At(z)))
				}))
			a.Take(oriented)
			a.Take(left)
			a.Take(right)
			a.Take(a.TermAs[Real]("«aligned»(u, v, u, 0)"))
			a.Take(a.TermAs[Real]("«aligned»(u, v, v, 0)"))
			endpoints := a.Have(
				"the farthest pair becomes horizontal, with u strictly to the left of v",
				"«aligned»(u, v, u, 0) < «aligned»(u, v, v, 0) ∧ «aligned»(u, v, u, 1) = «aligned»(u, v, v, 1)",
				ByArith(scale))
			projections := a.Have(
				"maximality gives the horizontal bounds and uniqueness of contact",
				Statement{
					Binders:    "∀w:(num → real).",
					Hypotheses: []string{"w ∈ c"},
					Conclusion: "«aligned»(u, v, u, 0) ≤ «aligned»(u, v, w, 0) ∧ " +
						"«aligned»(u, v, w, 0) ≤ «aligned»(u, v, v, 0) ∧ " +
						"(«aligned»(u, v, w, 0) = «aligned»(u, v, u, 0) ⇒ w = u) ∧ " +
						"(«aligned»(u, v, w, 0) = «aligned»(u, v, v, 0) ⇒ w = v)",
				},
				Derive(func(b *Argument) {
					w := b.FixAs[point]("w")
					inside := b.Assume()
					b.Show(
						"the squared distances from w to u and v are both bounded by the squared maximum",
						By(
							inside,
							parts[0],
							parts[1],
							vectors.At(u),
							vectors.At(v),
							vectors.At(w),
							parts[2].At(w, v),
							parts[2].At(w, u),
							At(extremeProjections, u, v, w)))
				}))
			across := a.Have(
				"each point of the aligned image lies between the "+
					"verticals through u and v, meeting each only at its contact",
				Statement{
					Binders:    "∀z:(num → real).",
					Hypotheses: []string{"z ∈ image(«aligned»(u, v), c)"},
					Conclusion: "«aligned»(u, v, u, 0) ≤ z(0) ∧ " +
						"z(0) ≤ «aligned»(u, v, v, 0) ∧ " +
						"(z(0) = «aligned»(u, v, u, 0) ⇒ z = «aligned»(u, v, u)) ∧ " +
						"(z(0) = «aligned»(u, v, v, 0) ⇒ z = «aligned»(u, v, v))",
				},
				Derive(func(b *Argument) {
					z := b.FixAs[point]("z")
					inImage := b.Assume()
					w, preimage := b.ObtainAs[point](
						"choose a point of c mapping to z",
						"∃w:(num → real). w ∈ c ∧ z = «aligned»(u, v, w)",
						By(inImage, set_basic.InImage.At(oriented, c, z)))
					b.Show(
						"as its point of c does",
						By(preimage, projections.At(w)))
				}))
			level := a.Have(
				"the contacts share one height, strictly between one below "+
					"the height of m and one above that of M, as the whole image is",
				"∃h lo hi:real. "+
					"    «aligned»(u, v, u, 1) = h ∧ "+
					"    «aligned»(u, v, v, 1) = h ∧ "+
					"    lo < h ∧ "+
					"    h < hi ∧ "+
					"    (∀z:(num → real). z ∈ image(«aligned»(u, v), c) ⇒ lo < z(1) ∧ z(1) < hi)",
				Witness(a.TermAs[Real]("«aligned»(u, v, u, 1)")),
				Witness(a.TermAs[Real]("m(1) - &1")),
				Witness(a.TermAs[Real]("M(1) + &1")),
				By(endpoints, contacts, heights, heights.At(left)))
			a.Show(
				"the aligned image lies between the two verticals, touching "+
					"each at its contact, and strictly between the two heights",
				By(turn, contacts, endpoints, across, level))
		})
	}),
})}
