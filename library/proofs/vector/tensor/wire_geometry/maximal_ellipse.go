package wire_geometry

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/real/real_order_ring"
	"github.com/euc-ai/xugo/library/proofs/real/real_pow"
	"github.com/euc-ai/xugo/library/proofs/real/real_sqrt"
	"github.com/euc-ai/xugo/library/proofs/real/real_sup_inf"
	"github.com/euc-ai/xugo/library/proofs/real/real_topology"
	"github.com/euc-ai/xugo/library/proofs/real/tower/real_construction"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_product"
	"github.com/euc-ai/xugo/library/proofs/topology/compact"
	"github.com/euc-ai/xugo/library/proofs/topology/continuous"
	"github.com/euc-ai/xugo/library/proofs/topology/product_topology"
	"github.com/euc-ai/xugo/library/proofs/topology/real_valued"
	"github.com/euc-ai/xugo/library/registry"
)

// planeMatrix is a 2 × 2 real matrix stored as its pair of rows.
type planeMatrix = Prod[Prod[Real, Real], Prod[Real, Real]]

// MaximalInscribedEllipse — among the linear images of the unit disk inside the unit ball of a
// norm on the plane, one has the largest determinant, and it is positive: the admissible
// matrices are bounded, since N is at least a positive multiple of the Euclidean length, and
// closed, N being continuous, so the continuous determinant attains its maximum on them, and
// the half identity is admissible.
var MaximalInscribedEllipse = maximalInscribedEllipseThm{family.Add(registry.ProofEntry{
	Name: "MaximalInscribedEllipse",
	Key:  "prop_36161037e047293d",
	Build: family.Sections(Statement{
		Binders: "∀N:(real → real → real).",
		Hypotheses: []string{
			"∀a b:real. &0 ≤ N(a, b)",
			"∀a b x y:real. N(a + x, b + y) ≤ N(a, b) + N(x, y)",
			"∀a b t:real. N(t * a, t * b) = |t| * N(a, b)",
			"N(&1, &0) = &1",
			"N(&0, &1) = &1",
			"∀a b:real. N(a, b) = &0 ⇒ a = &0 ∧ b = &0",
		},
		Conclusion: "∃a b c d:real. " +
			"    &0 < a * d - b * c ∧ " +
			"    (∀x y:real. x ^ 2 + y ^ 2 ≤ &1 ⇒ N(a * x + b * y, c * x + d * y) ≤ &1) ∧ " +
			"    (∀e f g h:real. " +
			"        (∀x y:real. x ^ 2 + y ^ 2 ≤ &1 ⇒ N(e * x + f * y, g * x + h * y) ≤ &1) ⇒ " +
			"        e * h - f * g ≤ a * d - b * c)",
		Abbrev: Abbrev{
			{Name: "disk", Text: "{p:prod(real, real) | fst(p) ^ 2 + snd(p) ^ 2 ≤ &1}"},
			{Name: "matrixTopology", Text: "product_topology(product_topology(real_topology, real_topology), " +
				"    product_topology(real_topology, real_topology))"},
		},
	},
		func(ctx *Script, headline string) *GoalStackNode {
			// The determinant and, at each point (x, y), the evaluation m ↦ N(m·(x, y)) are
			// continuous functions of a matrix m.
			matrixFunctionsContinuous := ctx.Lemma(Statement{
				Binders: "∀N:(real → real → real).",
				Hypotheses: []string{
					"continuous_map(product_topology(real_topology, real_topology), " +
						"    real_topology, " +
						"    λp:prod(real, real). N(fst(p), snd(p)))",
				},
				Conclusion: "continuous_map(«matrixTopology», " +
					"    real_topology, " +
					"    λm:prod(prod(real, real), prod(real, real)). " +
					"        fst(fst(m)) * snd(snd(m)) - snd(fst(m)) * fst(snd(m))) ∧ " +
					"(∀x y:real. " +
					"    continuous_map(«matrixTopology», " +
					"        real_topology, " +
					"        λm:prod(prod(real, real), prod(real, real)). " +
					"            N(fst(fst(m)) * x + snd(fst(m)) * y, fst(snd(m)) * x + snd(snd(m)) * y)))",
			},
				func(a *Argument, N *Arrow2[Real, Real, Real], continuity Fact) {
					line := a.TermAs[Set[Set[Real]]]("real_topology")
					plane := a.TermAs[Set[Set[Prod[Real, Real]]]]("product_topology(real_topology, real_topology)")
					matrices := a.TermAs[Set[Set[planeMatrix]]]("«matrixTopology»")
					first := a.TermAs[Fun[Prod[Real, Real], Real]]("fst")
					second := a.TermAs[Fun[Prod[Real, Real], Real]]("snd")
					entry := func(text string) *Expr[Fun[planeMatrix, Real]] {
						return a.TermAs[Fun[planeMatrix, Real]](text)
					}
					firstCoordinate := a.Have(
						"the first coordinate is continuous on the plane",
						"continuous_map(product_topology(real_topology, real_topology), real_topology, fst)",
						By(product_topology.FstContinuous.At(line, line)),
					)
					secondCoordinate := a.Have(
						"and so is the second",
						"continuous_map(product_topology(real_topology, real_topology), real_topology, snd)",
						By(product_topology.SndContinuous.At(line, line)),
					)
					firstRow := a.Have(
						"the first row of a matrix is continuous in it",
						"continuous_map(«matrixTopology», product_topology(real_topology, real_topology), fst)",
						By(product_topology.FstContinuous.At(plane, plane)),
					)
					secondRow := a.Have(
						"and so is the second row",
						"continuous_map(«matrixTopology», product_topology(real_topology, real_topology), snd)",
						By(product_topology.SndContinuous.At(plane, plane)),
					)
					topLeft := a.Have(
						"each entry is continuous, a coordinate of a row: fst(fst(m))",
						"continuous_map(«matrixTopology», "+
							"    real_topology, "+
							"    λm:prod(prod(real, real), prod(real, real)). fst(fst(m)))",
						By(firstCoordinate, continuous.Compose.Read(firstRow).At(line, first), functions.ComposeApply),
					)
					topRight := a.Have(
						"the entry snd(fst(m)) likewise",
						"continuous_map(«matrixTopology», "+
							"    real_topology, "+
							"    λm:prod(prod(real, real), prod(real, real)). snd(fst(m)))",
						By(secondCoordinate, continuous.Compose.Read(firstRow).At(line, second), functions.ComposeApply),
					)
					bottomLeft := a.Have(
						"the entry fst(snd(m)) likewise",
						"continuous_map(«matrixTopology», "+
							"    real_topology, "+
							"    λm:prod(prod(real, real), prod(real, real)). fst(snd(m)))",
						By(firstCoordinate, continuous.Compose.Read(secondRow).At(line, first), functions.ComposeApply),
					)
					bottomRight := a.Have(
						"and the entry snd(snd(m))",
						"continuous_map(«matrixTopology», "+
							"    real_topology, "+
							"    λm:prod(prod(real, real), prod(real, real)). snd(snd(m)))",
						By(secondCoordinate, continuous.Compose.Read(secondRow).At(line, second), functions.ComposeApply),
					)
					topology := a.Have(
						"the matrices carry a product topology",
						"is_topology(«matrixTopology»)",
						By(
							product_topology.ProductTopology.At(line, line),
							product_topology.ProductTopology.At(plane, plane),
							real_topology.RealTopology),
					)
					diagonal := a.Have(
						"the product of the diagonal entries is continuous",
						"continuous_map(«matrixTopology», "+
							"    real_topology, "+
							"    λm:prod(prod(real, real), prod(real, real)). fst(fst(m)) * snd(snd(m)))",
						By(
							topology,
							topLeft,
							bottomRight,
							real_valued.ContinuousRealMul.At(
								matrices,
								entry("λm:prod(prod(real, real), prod(real, real)). fst(fst(m))"),
								entry("λm:prod(prod(real, real), prod(real, real)). snd(snd(m))"))),
					)
					antidiagonal := a.Have(
						"and so is the product of the other two",
						"continuous_map(«matrixTopology», "+
							"    real_topology, "+
							"    λm:prod(prod(real, real), prod(real, real)). snd(fst(m)) * fst(snd(m)))",
						By(
							topology,
							bottomLeft,
							topRight,
							real_valued.ContinuousRealMul.At(
								matrices,
								entry("λm:prod(prod(real, real), prod(real, real)). snd(fst(m))"),
								entry("λm:prod(prod(real, real), prod(real, real)). fst(snd(m))"))),
					)
					determinant := a.Have(
						"so the determinant, their difference, is continuous",
						"continuous_map(«matrixTopology», "+
							"    real_topology, "+
							"    λm:prod(prod(real, real), prod(real, real)). "+
							"        fst(fst(m)) * snd(snd(m)) - snd(fst(m)) * fst(snd(m)))",
						By(
							topology,
							diagonal,
							antidiagonal,
							real_valued.ContinuousRealSub.At(
								matrices,
								entry("λm:prod(prod(real, real), prod(real, real)). fst(fst(m)) * snd(snd(m))"),
								entry("λm:prod(prod(real, real), prod(real, real)). snd(fst(m)) * fst(snd(m))"))),
					)
					evaluation := a.Have(
						"at each point (x, y) the image m·(x, y) is continuous in m, and N of it too",
						"∀x y:real. "+
							"    continuous_map(«matrixTopology», "+
							"        real_topology, "+
							"        λm:prod(prod(real, real), prod(real, real)). "+
							"            N(fst(fst(m)) * x + snd(fst(m)) * y, fst(snd(m)) * x + snd(snd(m)) * y))",
						Derive(func(b *Argument) {
							x := b.FixAs[Real]("x")
							y := b.FixAs[Real]("y")
							xConstant := b.Have(
								"the constant x is continuous",
								"continuous_map(«matrixTopology», real_topology, λm:prod(prod(real, real), prod(real, real)). x)",
								By(topology, real_valued.ContinuousRealConstant.At(matrices, x)),
							)
							yConstant := b.Have(
								"and so is the constant y",
								"continuous_map(«matrixTopology», real_topology, λm:prod(prod(real, real), prod(real, real)). y)",
								By(topology, real_valued.ContinuousRealConstant.At(matrices, y)),
							)
							topLeftTerm := b.Have(
								"the products of the entries with x and y are continuous: fst(fst(m))·x",
								"continuous_map(«matrixTopology», "+
									"    real_topology, "+
									"    λm:prod(prod(real, real), prod(real, real)). fst(fst(m)) * x)",
								By(
									topology,
									xConstant,
									topLeft,
									real_valued.ContinuousRealMul.At(
										matrices,
										b.TermAs[Fun[planeMatrix, Real]]("λm:prod(prod(real, real), prod(real, real)). fst(fst(m))"),
										b.TermAs[Fun[planeMatrix, Real]]("λm:prod(prod(real, real), prod(real, real)). x"))),
							)
							topRightTerm := b.Have(
								"the term snd(fst(m))·y likewise",
								"continuous_map(«matrixTopology», "+
									"    real_topology, "+
									"    λm:prod(prod(real, real), prod(real, real)). snd(fst(m)) * y)",
								By(
									topology,
									yConstant,
									topRight,
									real_valued.ContinuousRealMul.At(
										matrices,
										b.TermAs[Fun[planeMatrix, Real]]("λm:prod(prod(real, real), prod(real, real)). snd(fst(m))"),
										b.TermAs[Fun[planeMatrix, Real]]("λm:prod(prod(real, real), prod(real, real)). y"))),
							)
							bottomLeftTerm := b.Have(
								"the term fst(snd(m))·x likewise",
								"continuous_map(«matrixTopology», "+
									"    real_topology, "+
									"    λm:prod(prod(real, real), prod(real, real)). fst(snd(m)) * x)",
								By(
									topology,
									xConstant,
									bottomLeft,
									real_valued.ContinuousRealMul.At(
										matrices,
										b.TermAs[Fun[planeMatrix, Real]]("λm:prod(prod(real, real), prod(real, real)). fst(snd(m))"),
										b.TermAs[Fun[planeMatrix, Real]]("λm:prod(prod(real, real), prod(real, real)). x"))),
							)
							bottomRightTerm := b.Have(
								"and the term snd(snd(m))·y",
								"continuous_map(«matrixTopology», "+
									"    real_topology, "+
									"    λm:prod(prod(real, real), prod(real, real)). snd(snd(m)) * y)",
								By(
									topology,
									yConstant,
									bottomRight,
									real_valued.ContinuousRealMul.At(
										matrices,
										b.TermAs[Fun[planeMatrix, Real]]("λm:prod(prod(real, real), prod(real, real)). snd(snd(m))"),
										b.TermAs[Fun[planeMatrix, Real]]("λm:prod(prod(real, real), prod(real, real)). y"))),
							)
							firstImage := b.Have(
								"so the first coordinate of m·(x, y) is continuous",
								"continuous_map(«matrixTopology», "+
									"    real_topology, "+
									"    λm:prod(prod(real, real), prod(real, real)). fst(fst(m)) * x + snd(fst(m)) * y)",
								By(
									topology,
									topLeftTerm,
									topRightTerm,
									real_valued.ContinuousRealAdd.At(
										matrices,
										b.TermAs[Fun[planeMatrix, Real]]("λm:prod(prod(real, real), prod(real, real)). fst(fst(m)) * x"),
										b.TermAs[Fun[planeMatrix, Real]]("λm:prod(prod(real, real), prod(real, real)). snd(fst(m)) * y"))),
							)
							secondImage := b.Have(
								"and so is the second",
								"continuous_map(«matrixTopology», "+
									"    real_topology, "+
									"    λm:prod(prod(real, real), prod(real, real)). fst(snd(m)) * x + snd(snd(m)) * y)",
								By(
									topology,
									bottomLeftTerm,
									bottomRightTerm,
									real_valued.ContinuousRealAdd.At(
										matrices,
										b.TermAs[Fun[planeMatrix, Real]]("λm:prod(prod(real, real), prod(real, real)). fst(snd(m)) * x"),
										b.TermAs[Fun[planeMatrix, Real]]("λm:prod(prod(real, real), prod(real, real)). snd(snd(m)) * y"))),
							)
							image := b.TermAs[Fun[planeMatrix, Prod[Real, Real]]](
								"λm:prod(prod(real, real), prod(real, real)). " +
									"    (fst(fst(m)) * x + snd(fst(m)) * y, fst(snd(m)) * x + snd(snd(m)) * y)")
							imageContinuous := b.Have(
								"so m ↦ m·(x, y) is continuous into the plane",
								"continuous_map(«matrixTopology», "+
									"    product_topology(real_topology, real_topology), "+
									"    λm:prod(prod(real, real), prod(real, real)). "+
									"        (fst(fst(m)) * x + snd(fst(m)) * y, fst(snd(m)) * x + snd(snd(m)) * y))",
								By(
									topology,
									firstImage,
									secondImage,
									product_topology.PairedContinuousIff.At(matrices, line, line, image),
									pairs.Fst,
									pairs.Snd),
							)
							normMap := b.TermAs[Fun[Prod[Real, Real], Real]]("λp:prod(real, real). N(fst(p), snd(p))")
							b.Show(
								"and N, continuous on the plane, composed with it is continuous",
								By(
									continuity,
									continuous.Compose.Read(imageContinuous).At(line, normMap),
									functions.ComposeApply.At(normMap, image),
									pairs.Fst,
									pairs.Snd),
							)
						}),
					)
					a.Show(
						"both functions are continuous",
						By(determinant, evaluation),
					)
				})
			// The determinant attains its maximum over the matrices that map the unit disk into
			// the unit ball of N, once these are bounded and the half identity is one of them.
			determinantMaximum := ctx.Lemma(Statement{
				Binders: "∀N:(real → real → real). ∀B:real.",
				Hypotheses: []string{
					"continuous_map(product_topology(real_topology, real_topology), " +
						"    real_topology, " +
						"    λp:prod(real, real). N(fst(p), snd(p)))",
					"∀a b c d:real. " +
						"    (∀x y:real. x ^ 2 + y ^ 2 ≤ &1 ⇒ N(a * x + b * y, c * x + d * y) ≤ &1) ⇒ " +
						"    -B ≤ a ∧ a ≤ B ∧ -B ≤ b ∧ b ≤ B ∧ -B ≤ c ∧ c ≤ B ∧ -B ≤ d ∧ d ≤ B",
					"∀x y:real. x ^ 2 + y ^ 2 ≤ &1 ⇒ N(x / &2, y / &2) ≤ &1",
				},
				Conclusion: "∃a b c d:real. " +
					"    &0 < a * d - b * c ∧ " +
					"    (∀x y:real. x ^ 2 + y ^ 2 ≤ &1 ⇒ N(a * x + b * y, c * x + d * y) ≤ &1) ∧ " +
					"    (∀e f g h:real. " +
					"        (∀x y:real. x ^ 2 + y ^ 2 ≤ &1 ⇒ N(e * x + f * y, g * x + h * y) ≤ &1) ⇒ " +
					"        e * h - f * g ≤ a * d - b * c)",
			},
				func(
					arg *Argument,
					N *Arrow2[Real, Real, Real],
					B *Expr[Real],
					continuity, bounded, halfIdentity Fact,
				) {
					line := arg.TermAs[Set[Set[Real]]]("real_topology")
					plane := arg.TermAs[Set[Set[Prod[Real, Real]]]]("product_topology(real_topology, real_topology)")
					matrices := arg.TermAs[Set[Set[planeMatrix]]]("«matrixTopology»")
					side := arg.TermAs[Set[Real]]("⟦-B, B⟧")
					square := arg.TermAs[Set[Prod[Real, Real]]]("set_cross(⟦-B, B⟧, ⟦-B, B⟧)")
					half := arg.TermAs[planeMatrix]("((&1 / &2, &0), &0, &1 / &2)")
					topology := arg.Have(
						"the matrices carry a product topology",
						"is_topology(«matrixTopology»)",
						By(
							product_topology.ProductTopology.At(plane, plane),
							product_topology.ProductTopology.At(line, line),
							real_topology.RealTopology),
					)
					allPairs := arg.Have(
						"every pair of reals lies in 𝕌 × 𝕌",
						"set_cross⟨A:real, B:real⟩(𝕌, 𝕌) = 𝕌",
						BySets(set_product.InCrossProjections),
					)
					allMatrices := arg.Have(
						"and every pair of rows in 𝕌 × 𝕌",
						"set_cross⟨A:prod(real, real), B:prod(real, real)⟩(𝕌, 𝕌) = 𝕌",
						BySets(set_product.InCrossProjections),
					)
					planeWhole := arg.Have(
						"so the space of the plane is every pair",
						"⋃product_topology(real_topology, real_topology) = 𝕌",
						By(allMatrices, allPairs, product_topology.ProductSpace.At(line, line), real_topology.RealSpace),
					)
					matricesWhole := arg.Have(
						"and the space of the matrices is every matrix",
						"⋃«matrixTopology» = 𝕌",
						By(allMatrices, planeWhole, allPairs, product_topology.ProductSpace.At(plane, plane)),
					)
					box := arg.Have(
						"the matrices with entries in [−B, B] form a compact box",
						"compact_in(«matrixTopology», set_cross(set_cross(⟦-B, B⟧, ⟦-B, B⟧), set_cross(⟦-B, B⟧, ⟦-B, B⟧)))",
						By(
							product_topology.CompactProduct.At(plane, plane, square, square),
							product_topology.CompactProduct.At(line, line, side, side),
							real_topology.ClosedIntervalCompact.At(arg.TermAs[Real]("-B"), B),
							product_topology.ProductTopology.At(line, line),
							real_topology.RealTopology),
					)
					matrixFunctions := arg.Have(
						"the determinant and the evaluations are continuous in the matrix",
						"continuous_map(«matrixTopology», "+
							"    real_topology, "+
							"    λm:prod(prod(real, real), prod(real, real)). "+
							"        fst(fst(m)) * snd(snd(m)) - snd(fst(m)) * fst(snd(m))) ∧ "+
							"(∀x y:real. "+
							"    continuous_map(«matrixTopology», "+
							"        real_topology, "+
							"        λm:prod(prod(real, real), prod(real, real)). "+
							"            N(fst(fst(m)) * x + snd(fst(m)) * y, fst(snd(m)) * x + snd(snd(m)) * y)))",
						By(continuity, At(matrixFunctionsContinuous, N)),
					)
					constraints := arg.Have(
						"in particular the evaluation at each point p of the disk",
						Statement{
							Binders: "∀p:prod(real, real).",
							Hypotheses: []string{
								"p ∈ «disk»",
							},
							Conclusion: "continuous_map(«matrixTopology», " +
								"    real_topology, " +
								"    λm:prod(prod(real, real), prod(real, real)). " +
								"        N(fst(fst(m)) * fst(p) + snd(fst(m)) * snd(p), " +
								"            fst(snd(m)) * fst(p) + snd(snd(m)) * snd(p)))",
						},
						By(matrixFunctions),
					)
					admissibleForms := arg.Have(
						"a matrix maps the points of the disk into N's unit "+
							"ball exactly when it maps the pairs (x, y) there",
						"∀m:prod(prod(real, real), prod(real, real)). "+
							"    (∀p:prod(real, real). "+
							"        p ∈ «disk» ⇒ "+
							"        N(fst(fst(m)) * fst(p) + snd(fst(m)) * snd(p), "+
							"            fst(snd(m)) * fst(p) + snd(snd(m)) * snd(p)) ≤ "+
							"        &1) ⇔ "+
							"    ∀x y:real. "+
							"        x ^ 2 + y ^ 2 ≤ &1 ⇒ "+
							"        N(fst(fst(m)) * x + snd(fst(m)) * y, fst(snd(m)) * x + snd(snd(m)) * y) ≤ &1",
						Derive(func(b *Argument) {
							b.FixAs[planeMatrix]("m")
							b.Iff()
							b.Forward(
								"a pair (x, y) of the disk is the point (x, y)",
								func(c *Argument, onPoints Fact) {
									x := c.FixAs[Real]("x")
									y := c.FixAs[Real]("y")
									inDisk := c.Assume()
									c.Show(
										"read the bound at the point (x, y)",
										BySets(onPoints, inDisk, pairs.Fst.At(x, y), pairs.Snd.At(x, y)),
									)
								})
							b.Backward(
								"a point p of the disk is the pair of its coordinates",
								func(c *Argument, onPairs Fact) {
									c.FixAs[Prod[Real, Real]]("p")
									inDisk := c.Assume()
									c.Show(
										"read the bound at the pair (fst(p), snd(p))",
										BySets(onPairs, inDisk),
									)
								})
						}),
					)
					insideBox := arg.Have(
						"an admissible matrix lies in the box",
						Statement{
							Binders: "∀m:prod(prod(real, real), prod(real, real)).",
							Hypotheses: []string{
								"∀p:prod(real, real). " +
									"    p ∈ «disk» ⇒ " +
									"    N(fst(fst(m)) * fst(p) + snd(fst(m)) * snd(p), " +
									"        fst(snd(m)) * fst(p) + snd(snd(m)) * snd(p)) ≤ " +
									"    &1",
							},
							Conclusion: "m ∈ set_cross(set_cross(⟦-B, B⟧, ⟦-B, B⟧), set_cross(⟦-B, B⟧, ⟦-B, B⟧))",
						},
						Derive(func(b *Argument) {
							b.FixAs[planeMatrix]("m")
							onPoints := b.Assume()
							onPairs := b.Have(
								"m maps the pairs of the disk into the unit ball",
								Statement{
									Binders: "∀x y:real.",
									Hypotheses: []string{
										"x ^ 2 + y ^ 2 ≤ &1",
									},
									Conclusion: "N(fst(fst(m)) * x + snd(fst(m)) * y, fst(snd(m)) * x + snd(snd(m)) * y) ≤ &1",
								},
								By(admissibleForms, onPoints),
							)
							entries := b.Have(
								"so its entries lie in [−B, B]",
								"-B ≤ fst(fst(m)) ∧ "+
									"fst(fst(m)) ≤ B ∧ "+
									"-B ≤ snd(fst(m)) ∧ "+
									"snd(fst(m)) ≤ B ∧ "+
									"-B ≤ fst(snd(m)) ∧ "+
									"fst(snd(m)) ≤ B ∧ "+
									"-B ≤ snd(snd(m)) ∧ "+
									"snd(snd(m)) ≤ B",
								By(bounded, onPairs),
							)
							b.Show(
								"a matrix with entries in [−B, B] lies in the box",
								BySets(
									entries,
									set_product.InCrossProjections.Inst(TypeBinder.BindA[Real](), TypeBinder.BindB[Real]()),
									set_product.InCrossProjections.Inst(
										TypeBinder.BindA[Prod[Real, Real]](), TypeBinder.BindB[Prod[Real, Real]]()),
								),
							)
						}),
					)
					halfEntries := arg.Have(
						"the half identity has entries 1/2, 0, 0, 1/2",
						"fst(fst(((&1 / &2, &0), &0, &1 / &2))) = &1 / &2 ∧ "+
							"snd(fst(((&1 / &2, &0), &0, &1 / &2))) = &0 ∧ "+
							"fst(snd(((&1 / &2, &0), &0, &1 / &2))) = &0 ∧ "+
							"snd(snd(((&1 / &2, &0), &0, &1 / &2))) = &1 / &2",
						By(
							pairs.Fst.Inst(TypeBinder.BindA[Real](), TypeBinder.BindB[Real]()),
							pairs.Fst.Inst(TypeBinder.BindA[Prod[Real, Real]](), TypeBinder.BindB[Prod[Real, Real]]()),
							pairs.Snd.Inst(TypeBinder.BindA[Real](), TypeBinder.BindB[Real]()),
							pairs.Snd.Inst(TypeBinder.BindA[Prod[Real, Real]](), TypeBinder.BindB[Prod[Real, Real]]()),
						),
					)
					halfAdmissible := arg.Have(
						"the half identity is admissible",
						Statement{
							Binders: "∀p:prod(real, real).",
							Hypotheses: []string{
								"p ∈ «disk»",
							},
							Conclusion: "N(fst(fst(((&1 / &2, &0), &0, &1 / &2))) * fst(p) + " +
								"    snd(fst(((&1 / &2, &0), &0, &1 / &2))) * snd(p), " +
								"    fst(snd(((&1 / &2, &0), &0, &1 / &2))) * fst(p) + " +
								"    snd(snd(((&1 / &2, &0), &0, &1 / &2))) * snd(p)) ≤ " +
								"&1",
						},
						Derive(func(b *Argument) {
							b.FixAs[Prod[Real, Real]]("p")
							inDisk := b.Assume()
							halved := b.Have(
								"N is at most 1 at half of p",
								"N(fst(p) / &2, snd(p) / &2) ≤ &1",
								BySets(halfIdentity, inDisk),
							)
							firstImage := b.Have(
								"the half identity takes p to (fst(p)/2, …)",
								"fst(fst(((&1 / &2, &0), &0, &1 / &2))) * fst(p) + "+
									"snd(fst(((&1 / &2, &0), &0, &1 / &2))) * snd(p) = "+
									"fst(p) / &2",
								ByArith(halfEntries),
							)
							secondImage := b.Have(
								"and to (…, snd(p)/2)",
								"fst(snd(((&1 / &2, &0), &0, &1 / &2))) * fst(p) + "+
									"snd(snd(((&1 / &2, &0), &0, &1 / &2))) * snd(p) = "+
									"snd(p) / &2",
								ByArith(halfEntries),
							)
							b.Show(
								"which is half of p",
								By(firstImage, secondImage, halved),
							)
						}),
					)
					_, best := arg.ObtainAs[planeMatrix](
						"the determinant attains its maximum at some m on the admissible "+
							"matrices, closed in the compact box and holding the half identity",
						"∃m:prod(prod(real, real), prod(real, real)). "+
							"    (∀p:prod(real, real). "+
							"        p ∈ «disk» ⇒ "+
							"        N(fst(fst(m)) * fst(p) + snd(fst(m)) * snd(p), "+
							"            fst(snd(m)) * fst(p) + snd(snd(m)) * snd(p)) ≤ "+
							"        &1) ∧ "+
							"    (∀n:prod(prod(real, real), prod(real, real)). "+
							"        (∀p:prod(real, real). "+
							"            p ∈ «disk» ⇒ "+
							"            N(fst(fst(n)) * fst(p) + snd(fst(n)) * snd(p), "+
							"                fst(snd(n)) * fst(p) + snd(snd(n)) * snd(p)) ≤ "+
							"            &1) ⇒ "+
							"        fst(fst(n)) * snd(snd(n)) - snd(fst(n)) * fst(snd(n)) ≤ "+
							"        fst(fst(m)) * snd(snd(m)) - snd(fst(m)) * fst(snd(m)))",
						By(
							topology,
							insideBox,
							halfAdmissible,
							constraints,
							matricesWhole,
							box,
							matrixFunctions,
							At(
								ctx.AtTypeVars(
									ConstrainedMaximum,
									TypeBinder.BindA[planeMatrix](),
									TypeBinder.BindB[Prod[Real, Real]]()),
								matrices,
								arg.TermAs[Set[Prod[Real, Real]]]("«disk»"),
								arg.TermAs[Fun2[Prod[Real, Real], planeMatrix, Real]](
									"λp:prod(real, real). λm:prod(prod(real, real), prod(real, real)). "+
										"    N(fst(fst(m)) * fst(p) + snd(fst(m)) * snd(p), fst(snd(m)) * fst(p) + snd(snd(m)) * snd(p))"),
								arg.TermAs[Fun[planeMatrix, Real]](
									"λm:prod(prod(real, real), prod(real, real)). "+
										"    fst(fst(m)) * snd(snd(m)) - snd(fst(m)) * fst(snd(m))"),
								arg.TermAs[Set[planeMatrix]](
									"set_cross(set_cross(⟦-B, B⟧, ⟦-B, B⟧), set_cross(⟦-B, B⟧, ⟦-B, B⟧))"),
								half),
						),
					)
					maximum := arg.Conjuncts(
						best,
						"m is admissible",
						"no admissible matrix has a larger determinant")
					halfBelow := arg.Have(
						"the half identity's determinant is at most m's",
						"fst(fst(((&1 / &2, &0), &0, &1 / &2))) * snd(snd(((&1 / &2, &0), &0, &1 / &2))) - "+
							"snd(fst(((&1 / &2, &0), &0, &1 / &2))) * fst(snd(((&1 / &2, &0), &0, &1 / &2))) ≤ "+
							"fst(fst(m)) * snd(snd(m)) - snd(fst(m)) * fst(snd(m))",
						By(maximum[1], halfAdmissible),
					)
					positive := arg.Have(
						"so m's determinant is at least 1/4, and positive",
						"&0 < fst(fst(m)) * snd(snd(m)) - snd(fst(m)) * fst(snd(m))",
						ByArith(halfBelow, halfEntries),
					)
					arg.Take(arg.TermAs[Real]("fst(fst(m))"))
					arg.Take(arg.TermAs[Real]("snd(fst(m))"))
					arg.Take(arg.TermAs[Real]("fst(snd(m))"))
					arg.Take(arg.TermAs[Real]("snd(snd(m))"))
					maximal := arg.Have(
						"and a matrix ((e, f), (g, h)) mapping the disk into the unit ball has determinant at most m's",
						Statement{
							Binders: "∀e f g h:real.",
							Hypotheses: []string{
								"∀x y:real. x ^ 2 + y ^ 2 ≤ &1 ⇒ N(e * x + f * y, g * x + h * y) ≤ &1",
							},
							Conclusion: "e * h - f * g ≤ fst(fst(m)) * snd(snd(m)) - snd(fst(m)) * fst(snd(m))",
						},
						Derive(func(b *Argument) {
							b.FixAs[Real]("e")
							b.FixAs[Real]("f")
							b.FixAs[Real]("g")
							b.FixAs[Real]("h")
							competitor := b.Assume()
							onPoints := b.Have(
								"it maps the points of the disk into the unit ball",
								"∀p:prod(real, real). p ∈ «disk» ⇒ N(e * fst(p) + f * snd(p), g * fst(p) + h * snd(p)) ≤ &1",
								BySets(competitor),
							)
							entries := b.Have(
								"its entries, stored as a pair of rows, are e, f, g, h",
								"fst(fst(((e, f), g, h))) = e ∧ "+
									"snd(fst(((e, f), g, h))) = f ∧ "+
									"fst(snd(((e, f), g, h))) = g ∧ "+
									"snd(snd(((e, f), g, h))) = h",
								By(
									pairs.Fst.Inst(TypeBinder.BindA[Real](), TypeBinder.BindB[Real]()),
									pairs.Fst.Inst(TypeBinder.BindA[Prod[Real, Real]](), TypeBinder.BindB[Prod[Real, Real]]()),
									pairs.Snd.Inst(TypeBinder.BindA[Real](), TypeBinder.BindB[Real]()),
									pairs.Snd.Inst(TypeBinder.BindA[Prod[Real, Real]](), TypeBinder.BindB[Prod[Real, Real]]()),
								),
							)
							below := b.Have(
								"so its determinant is at most m's",
								"fst(fst(((e, f), g, h))) * snd(snd(((e, f), g, h))) - "+
									"snd(fst(((e, f), g, h))) * fst(snd(((e, f), g, h))) ≤ "+
									"fst(fst(m)) * snd(snd(m)) - snd(fst(m)) * fst(snd(m))",
								By(maximum[1], onPoints, entries),
							)
							b.Show(
								"and that determinant is e·h − f·g",
								ByArith(below, entries),
							)
						}),
					)
					arg.Show(
						"m is admissible, with a positive and maximal determinant",
						By(positive, admissibleForms, maximum[0], maximal),
					)
				})
			// An admissible matrix has entries at most 1/m in size when N is at least m times
			// the Euclidean length, and the half identity is admissible when N(x, y) ≤ |x| + |y|.
			coefficientBounds := ctx.Lemma(Statement{
				Binders: "∀N:(real → real → real). ∀m:real.",
				Hypotheses: []string{
					"&0 < m",
					"∀x y:real. m * real_sqrt(x ^ 2 + y ^ 2) ≤ N(x, y)",
					"∀x y:real. N(x, y) ≤ |x| + |y|",
				},
				Conclusion: "(∀a b c d:real. " +
					"    (∀x y:real. x ^ 2 + y ^ 2 ≤ &1 ⇒ N(a * x + b * y, c * x + d * y) ≤ &1) ⇒ " +
					"    -(&1 / m) ≤ a ∧ " +
					"    a ≤ &1 / m ∧ " +
					"    -(&1 / m) ≤ b ∧ " +
					"    b ≤ &1 / m ∧ " +
					"    -(&1 / m) ≤ c ∧ " +
					"    c ≤ &1 / m ∧ " +
					"    -(&1 / m) ≤ d ∧ " +
					"    d ≤ &1 / m) ∧ " +
					"(∀x y:real. x ^ 2 + y ^ 2 ≤ &1 ⇒ N(x / &2, y / &2) ≤ &1)",
			},
				func(arg *Argument, N *Arrow2[Real, Real, Real], m *Expr[Real], positive, lower, upper Fact) {
					zero := arg.TermAs[Real]("&0")
					one := arg.TermAs[Real]("&1")
					arg.Show(
						"bounded entries for the admissible matrices, and the half identity among them",
						SplitConj(
							Case(
								"an admissible matrix sends (1, 0) and (0, 1) into "+
									"the unit ball, so its columns have length at most 1/m",
								Derive(func(adm *Argument) {
									a := adm.FixAs[Real]("a")
									b := adm.FixAs[Real]("b")
									c := adm.FixAs[Real]("c")
									d := adm.FixAs[Real]("d")
									admissible := adm.Assume()
									firstColumn := adm.Have(
										"N(a, c) ≤ 1, at the image of (1, 0)",
										"N(a, c) ≤ &1",
										ByArith(admissible.At(one, zero)),
									)
									secondColumn := adm.Have(
										"N(b, d) ≤ 1, at the image of (0, 1)",
										"N(b, d) ≤ &1",
										ByArith(admissible.At(zero, one)),
									)
									firstLength := adm.Have(
										"so the first column has length at most 1/m",
										"real_sqrt(a ^ 2 + c ^ 2) ≤ &1 / m",
										ByArith(lower.At(a, c), firstColumn, positive),
									)
									secondLength := adm.Have(
										"and so has the second",
										"real_sqrt(b ^ 2 + d ^ 2) ≤ &1 / m",
										ByArith(lower.At(b, d), secondColumn, positive),
									)
									firstEntries := adm.Have(
										"a column's length bounds its entries in size: a and c",
										"-a ≤ real_sqrt(a ^ 2 + c ^ 2) ∧ "+
											"-c ≤ real_sqrt(a ^ 2 + c ^ 2) ∧ "+
											"a ≤ real_sqrt(a ^ 2 + c ^ 2) ∧ "+
											"c ≤ real_sqrt(a ^ 2 + c ^ 2)",
										ByArith(
											real_sqrt.SqrtLowerBound.At(adm.TermAs[Real]("-a"), adm.TermAs[Real]("a ^ 2 + c ^ 2")),
											real_sqrt.SqrtLowerBound.At(adm.TermAs[Real]("-c"), adm.TermAs[Real]("a ^ 2 + c ^ 2")),
											real_sqrt.SqrtLowerBound.At(a, adm.TermAs[Real]("a ^ 2 + c ^ 2")),
											real_sqrt.SqrtLowerBound.At(c, adm.TermAs[Real]("a ^ 2 + c ^ 2"))),
									)
									secondEntries := adm.Have(
										"and the second column bounds b and d",
										"-b ≤ real_sqrt(b ^ 2 + d ^ 2) ∧ "+
											"-d ≤ real_sqrt(b ^ 2 + d ^ 2) ∧ "+
											"b ≤ real_sqrt(b ^ 2 + d ^ 2) ∧ "+
											"d ≤ real_sqrt(b ^ 2 + d ^ 2)",
										ByArith(
											real_sqrt.SqrtLowerBound.At(adm.TermAs[Real]("-b"), adm.TermAs[Real]("b ^ 2 + d ^ 2")),
											real_sqrt.SqrtLowerBound.At(adm.TermAs[Real]("-d"), adm.TermAs[Real]("b ^ 2 + d ^ 2")),
											real_sqrt.SqrtLowerBound.At(b, adm.TermAs[Real]("b ^ 2 + d ^ 2")),
											real_sqrt.SqrtLowerBound.At(d, adm.TermAs[Real]("b ^ 2 + d ^ 2"))),
									)
									adm.Show(
										"so every entry lies in [−1/m, 1/m]",
										ByArith(firstLength, secondLength, positive, firstEntries, secondEntries),
									)
								}),
							),
							Case(
								"the half identity maps the disk into the square of side 1, where N ≤ |x| + |y| ≤ 1",
								Derive(func(h *Argument) {
									h.FixAs[Real]("x")
									h.FixAs[Real]("y")
									inDisk := h.Assume()
									half := h.TermAs[Real]("&1 / &2")
									firstHalf := h.Have(
										"|x/2| ≤ 1/2",
										"|x / &2| ≤ |&1 / &2|",
										ByArith(inDisk, real_pow.AbsLessEqIffPowTwoLessEq.At(h.TermAs[Real]("x / &2"), half)),
									)
									secondHalf := h.Have(
										"|y/2| ≤ 1/2",
										"|y / &2| ≤ |&1 / &2|",
										ByArith(inDisk, real_pow.AbsLessEqIffPowTwoLessEq.At(h.TermAs[Real]("y / &2"), half)),
									)
									h.Show(
										"so N(x/2, y/2) ≤ |x/2| + |y/2| ≤ 1",
										ByArith(upper.At(h.TermAs[Real]("x / &2"), h.TermAs[Real]("y / &2")), firstHalf, secondHalf),
									)
								}),
							),
						),
					)
				})
			return ctx.Theorem(headline,
				func(
					arg *Argument,
					N *Arrow2[Real, Real, Real],
					nonneg, subadditive, homogeneous, firstUnit, secondUnit, definite Fact,
				) {
					zero := arg.TermAs[Real]("&0")
					one := arg.TermAs[Real]("&1")
					m, lower := arg.ObtainAs[Real](
						"N is at least a positive multiple m of the Euclidean length",
						"∃m:real. &0 < m ∧ (∀x y:real. m * real_sqrt(x ^ 2 + y ^ 2) ≤ N(x, y))",
						By(nonneg, subadditive, homogeneous, firstUnit, secondUnit, definite, At(NormLowerBound, N)),
					)
					upper := arg.Have(
						"and at most |x| + |y|, through the axes",
						"∀x y:real. N(x, y) ≤ |x| + |y|",
						Derive(func(b *Argument) {
							x := b.FixAs[Real]("x")
							y := b.FixAs[Real]("y")
							b.Show(
								"N(x, y) ≤ N(x, 0) + N(0, y) = |x| + |y|",
								ByArith(
									subadditive.At(x, zero, zero, y),
									homogeneous.At(one, zero, x),
									homogeneous.At(zero, one, y),
									secondUnit,
									firstUnit),
							)
						}),
					)
					continuity := arg.Have(
						"N is continuous",
						"continuous_map(product_topology(real_topology, real_topology), "+
							"    real_topology, "+
							"    λp:prod(real, real). N(fst(p), snd(p)))",
						By(subadditive, homogeneous, secondUnit, firstUnit, At(SeminormContinuous, N)),
					)
					bounds := arg.Have(
						"so admissible matrices have entries in [−1/m, 1/m], and the half identity is admissible",
						"(∀a b c d:real. "+
							"    (∀x y:real. x ^ 2 + y ^ 2 ≤ &1 ⇒ N(a * x + b * y, c * x + d * y) ≤ &1) ⇒ "+
							"    -(&1 / m) ≤ a ∧ "+
							"    a ≤ &1 / m ∧ "+
							"    -(&1 / m) ≤ b ∧ "+
							"    b ≤ &1 / m ∧ "+
							"    -(&1 / m) ≤ c ∧ "+
							"    c ≤ &1 / m ∧ "+
							"    -(&1 / m) ≤ d ∧ "+
							"    d ≤ &1 / m) ∧ "+
							"(∀x y:real. x ^ 2 + y ^ 2 ≤ &1 ⇒ N(x / &2, y / &2) ≤ &1)",
						By(upper, lower, At(coefficientBounds, N, m)),
					)
					arg.Show(
						"the determinant attains its maximum over the admissible matrices",
						By(bounds, continuity, At(determinantMaximum, N, arg.TermAs[Real]("&1 / m"))),
					)
				})
		}),
})}

// MaximalEllipseCoordinates — read in the coordinates of a maximal inscribed ellipse (a, b, c, d),
// the norm is at most the Euclidean length and every ellipse inside its unit ball has
// determinant at most 1: the first by scaling a vector to the unit circle, the second since an
// ellipse in the new coordinates composes with (a, b, c, d) to one of determinant
// (a·d − b·c)(e·h − f·g).
var MaximalEllipseCoordinates = maximalEllipseCoordinatesThm{family.Add(registry.ProofEntry{
	Name: "MaximalEllipseCoordinates",
	Key:  "prop_1880310923affdf6",
	Build: family.Theorem(Statement{
		Binders: "∀N:(real → real → real). ∀a b c d:real.",
		Hypotheses: []string{
			"∀x y t:real. N(t * x, t * y) = |t| * N(x, y)",
			"&0 < a * d - b * c",
			"∀x y:real. x ^ 2 + y ^ 2 ≤ &1 ⇒ N(a * x + b * y, c * x + d * y) ≤ &1",
			"∀e f g h:real. " +
				"    (∀x y:real. x ^ 2 + y ^ 2 ≤ &1 ⇒ N(e * x + f * y, g * x + h * y) ≤ &1) ⇒ " +
				"    e * h - f * g ≤ a * d - b * c",
		},
		Conclusion: "(∀x y:real. N(a * x + b * y, c * x + d * y) ≤ real_sqrt(x ^ 2 + y ^ 2)) ∧ " +
			"(∀e f g h:real. " +
			"    (∀x y:real. " +
			"        x ^ 2 + y ^ 2 ≤ &1 ⇒ " +
			"        N(a * (e * x + f * y) + b * (g * x + h * y), " +
			"            c * (e * x + f * y) + d * (g * x + h * y)) ≤ " +
			"        &1) ⇒ " +
			"    e * h - f * g ≤ &1)",
	}, func(
		arg *Argument,
		N *Arrow2[Real, Real, Real],
		homogeneous Fact,
		a, b, c, d *Expr[Real],
		positive, admissible, maximal Fact,
	) {
		zero := arg.TermAs[Real]("&0")
		one := arg.TermAs[Real]("&1")
		arg.Show(
			"N lies below the Euclidean length in these coordinates, and their unit disk is maximal",
			SplitConj(
				Case(
					"N(a·x + b·y, c·x + d·y) ≤ √(x² + y²)",
					Derive(func(at *Argument) {
						at.FixAs[Real]("x")
						at.FixAs[Real]("y")
						at.Cases(at.TermAs[Bool]("x ^ 2 + y ^ 2 = &0"))
						at.When(
							"at the origin both sides vanish",
							func(origin *Argument, zeroLength Fact) {
								vanishes := origin.Have(
									"N(0, 0) = 0, N being homogeneous",
									"N(&0, &0) = &0",
									ByArith(homogeneous.At(one, one, zero)),
								)
								coordinates := origin.Have(
									"x and y are 0",
									"x = &0 ∧ y = &0",
									ByArith(zeroLength),
								)
								origin.Show(
									"N(0, 0) = 0 = √0",
									ByArith(vanishes, zeroLength, coordinates, real_sqrt.SqrtZero),
								)
							})
						at.Otherwise(
							"elsewhere (x, y) is its length times a point of the disk",
							func(away *Argument, nonzero Fact) {
								length := away.TermAs[Real]("real_sqrt(x ^ 2 + y ^ 2)")
								nonneg := away.Have(
									"x² + y² is nonnegative",
									"&0 ≤ x ^ 2 + y ^ 2",
									ByArith(),
								)
								squares := away.TermAs[Real]("x ^ 2 + y ^ 2")
								positiveSquares := away.Have(
									"so it is positive",
									"&0 < x ^ 2 + y ^ 2",
									By(
										nonzero,
										nonneg,
										real_order_ring.NotLessEq.At(zero, squares),
										real_construction.LessEqAntisym.At(zero, squares)),
								)
								root := away.Have(
									"and its root, the length, is positive and squares back to it",
									"&0 < real_sqrt(x ^ 2 + y ^ 2) ∧ real_sqrt(x ^ 2 + y ^ 2) ^ 2 = x ^ 2 + y ^ 2",
									ByArith(positiveSquares, real_sqrt.SqrtPos.At(squares), real_sqrt.SqrtPowTwo.At(squares)),
								)
								inDisk := away.Have(
									"(x, y) divided by its length lies in the disk",
									"(x / real_sqrt(x ^ 2 + y ^ 2)) ^ 2 + (y / real_sqrt(x ^ 2 + y ^ 2)) ^ 2 ≤ &1",
									ByArith(root),
								)
								inBall := away.Have(
									"so the ellipse maps it into the unit ball of N",
									"N(a * (x / real_sqrt(x ^ 2 + y ^ 2)) + b * (y / real_sqrt(x ^ 2 + y ^ 2)), "+
										"    c * (x / real_sqrt(x ^ 2 + y ^ 2)) + d * (y / real_sqrt(x ^ 2 + y ^ 2))) ≤ "+
										"&1",
									By(
										admissible.At(
											away.TermAs[Real]("x / real_sqrt(x ^ 2 + y ^ 2)"),
											away.TermAs[Real]("y / real_sqrt(x ^ 2 + y ^ 2)")),
										inDisk),
								)
								away.Show(
									"scaling back by the length",
									ByArith(
										homogeneous.At(
											away.TermAs[Real]("a * (x / real_sqrt(x ^ 2 + y ^ 2)) + b * (y / real_sqrt(x ^ 2 + y ^ 2))"),
											away.TermAs[Real]("c * (x / real_sqrt(x ^ 2 + y ^ 2)) + d * (y / real_sqrt(x ^ 2 + y ^ 2))"),
											length),
										inBall,
										root),
								)
							})
					}),
				),
				Case(
					"an ellipse inside the unit ball in these coordinates composes "+
						"with (a, b, c, d) to one of determinant (a·d − b·c)(e·h − f·g)",
					Derive(func(at *Argument) {
						at.FixAs[Real]("e")
						at.FixAs[Real]("f")
						at.FixAs[Real]("g")
						at.FixAs[Real]("h")
						inside := at.Assume()
						composed := at.Have(
							"the composed matrix maps the disk into the unit ball of N",
							Statement{
								Binders: "∀x y:real.",
								Hypotheses: []string{
									"x ^ 2 + y ^ 2 ≤ &1",
								},
								Conclusion: "N((a * e + b * g) * x + (a * f + b * h) * y, " +
									"    (c * e + d * g) * x + (c * f + d * h) * y) ≤ " +
									"&1",
							},
							Derive(func(pt *Argument) {
								x := pt.FixAs[Real]("x")
								y := pt.FixAs[Real]("y")
								inDisk := pt.Assume()
								pt.Show(
									"it is the ellipse of the hypothesis followed by (a, b, c, d)",
									ByArith(inside.At(x, y), inDisk),
								)
							}),
						)
						below := at.Have(
							"so its determinant, (a·d − b·c)(e·h − f·g), is at most a·d − b·c",
							"(a * e + b * g) * (c * f + d * h) - (a * f + b * h) * (c * e + d * g) ≤ a * d - b * c",
							By(
								maximal.At(
									at.TermAs[Real]("a * e + b * g"),
									at.TermAs[Real]("a * f + b * h"),
									at.TermAs[Real]("c * e + d * g"),
									at.TermAs[Real]("c * f + d * h")),
								composed),
						)
						at.Show(
							"divide by the positive a·d − b·c",
							ByArith(below, positive),
						)
					}),
				),
			),
		)
	}),
})}

// TwoIndependentContacts — when the unit disk is a maximal ellipse inside the unit ball of a norm
// N below the Euclidean length, it touches the unit sphere of N in two independent directions:
// it touches at some (x, y), and were every contact parallel to (x, y), the norm read in
// coordinates rotating (x, y) to (1, 0) would stay below 1 away from the axis, so the disk could
// be deformed to an ellipse of area greater than 1 inside the ball.
var TwoIndependentContacts = twoIndependentContactsThm{family.Add(registry.ProofEntry{
	Name: "TwoIndependentContacts",
	Key:  "prop_2941869f774c4c05",
	Build: family.Sections(Statement{
		Binders: "∀N:(real → real → real).",
		Hypotheses: []string{
			"continuous_map(product_topology(real_topology, real_topology), " +
				"    real_topology, " +
				"    λp:prod(real, real). N(fst(p), snd(p)))",
			"∀x y:real. &0 ≤ N(x, y) ∧ N(x, y) ≤ real_sqrt(x ^ 2 + y ^ 2)",
			"∀x y r:real. N(r * x, r * y) = |r| * N(x, y)",
			"∀a b c d:real. " +
				"    (∀x y:real. x ^ 2 + y ^ 2 ≤ &1 ⇒ N(a * x + b * y, c * x + d * y) ≤ &1) ⇒ a * d - b * c ≤ &1",
			"∀x y a b:real. N(x + a, y + b) ≤ N(x, y) + N(a, b)",
		},
		Conclusion: "∃x y u v:real. " +
			"    x ^ 2 + y ^ 2 = &1 ∧ N(x, y) = &1 ∧ u ^ 2 + v ^ 2 = &1 ∧ N(u, v) = &1 ∧ x * v - y * u ≠ &0",
		Abbrev: Abbrev{
			{Name: "disk", Text: "{p:prod(real, real) | fst(p) ^ 2 + snd(p) ^ 2 ≤ &1}"},
		},
	},
		func(ctx *Script, headline string) *GoalStackNode {
			// Deforming the unit disk by ((1 − e)x, (1 + 2e)y) moves each point by at most 2e, and
			// keeps the points near the contact (x² ≥ 3/4) inside the disk.
			ellipseDeformationNearContact := ctx.Lemma(Statement{
				Binders: "∀x y e:real.",
				Hypotheses: []string{
					"&0 ≤ e",
					"e ≤ &1 / &8",
					"x ^ 2 + y ^ 2 ≤ &1",
				},
				Conclusion: "(-e * x) ^ 2 + (&2 * e * y) ^ 2 ≤ &4 * e ^ 2 ∧ " +
					"(&3 / &4 ≤ x ^ 2 ⇒ ((&1 - e) * x) ^ 2 + ((&1 + &2 * e) * y) ^ 2 ≤ &1)",
			},
				func(a *Argument, x, y, e *Expr[Real], eNonneg, eSmall, inDisk Fact) {
					perturbation := a.Have(
						"the displacement (−e·x, 2e·y) has squared length e²(x² + 4y²) ≤ 4e²",
						"(-e * x) ^ 2 + (&2 * e * y) ^ 2 ≤ &4 * e ^ 2",
						ByArith(
							inDisk,
							real_pow.PowTwoNonneg.At(x),
							real_pow.PowTwoNonneg.At(e),
							real_order_ring.LessEqMulLeft.At(
								a.TermAs[Real]("e ^ 2"),
								a.TermAs[Real]("x ^ 2 + &4 * y ^ 2"),
								a.TermAs[Real]("&4"))),
					)
					nearContact := a.Have(
						"near the contact the deformed point stays in the disk",
						"&3 / &4 ≤ x ^ 2 ⇒ ((&1 - e) * x) ^ 2 + ((&1 + &2 * e) * y) ^ 2 ≤ &1",
						Derive(func(b *Argument) {
							near := b.Assume()
							gap := b.Have(
								"there 2y² − x² ≤ −1/4",
								"&2 * y ^ 2 - x ^ 2 ≤ -(&1 / &4)",
								ByArith(inDisk, near),
							)
							b.Show(
								"the first-order change 2e(2y² − x²) ≤ −e/2 outweighs the second-order 4e² ≤ e/2",
								ByArith(
									inDisk,
									perturbation,
									eNonneg,
									eSmall,
									gap,
									real_order_ring.LessEqMulLeft.At(
										b.TermAs[Real]("&2 * e"),
										b.TermAs[Real]("&2 * y ^ 2 - x ^ 2"),
										b.TermAs[Real]("-(&1 / &4)")),
									real_order_ring.LessEqMulLeft.At(b.TermAs[Real]("&4 * e"), e, b.TermAs[Real]("&1 / &8"))),
							)
						}),
					)
					a.Show(
						"the displacement is small, and the deformation keeps the points near the contact in the disk",
						By(perturbation, nearContact),
					)
				})
			// A sector seminorm below the Euclidean norm that stays at most 1 − δ away from its
			// contact (x² ≤ 3/4) admits a deformation of area greater than 1 that keeps the unit
			// disk inside its unit ball.
			determinantImprovesAwayFromContact := ctx.Lemma(Statement{
				Binders: "∀N:(real → real → real). ∀δ:real.",
				Hypotheses: []string{
					"∀x y a b:real. N(x + a, y + b) ≤ N(x, y) + N(a, b)",
					"∀x y:real. N(x, y) ≤ real_sqrt(x ^ 2 + y ^ 2)",
					"&0 < δ",
					"∀x y:real. x ^ 2 + y ^ 2 ≤ &1 ∧ x ^ 2 ≤ &3 / &4 ⇒ N(x, y) ≤ &1 - δ",
				},
				Conclusion: "∃e:real. " +
					"    &0 < e ∧ " +
					"    e ≤ &1 / &8 ∧ " +
					"    &1 < (&1 - e) * (&1 + &2 * e) ∧ " +
					"    (∀x y:real. x ^ 2 + y ^ 2 ≤ &1 ⇒ N((&1 - e) * x, (&1 + &2 * e) * y) ≤ &1)",
			},
				func(
					a *Argument,
					N *Arrow2[Real, Real, Real],
					δ *Expr[Real],
					subadditive, belowEuclid, positive, awayFromContact Fact,
				) {
					e, eDef := a.LetAs[Real]("e", "min(δ / &2, &1 / &8)")
					size := a.Have(
						"e = min(δ/2, 1/8) is positive, at most 1/8 and at most δ/2",
						"&0 < e ∧ e ≤ &1 / &8 ∧ &2 * e ≤ δ",
						ByArith(
							eDef,
							positive,
							real_sup_inf.RealMinDef.At(a.TermAs[Real]("δ / &2"), a.TermAs[Real]("&1 / &8"))),
					)
					area := a.Have(
						"the deformation has area (1 − e)(1 + 2e) = 1 + e(1 − 2e) > 1",
						"&1 < (&1 - e) * (&1 + &2 * e)",
						ByArith(size, real_order_ring.MulPos.At(e, a.TermAs[Real]("&1 - &2 * e"))),
					)
					inside := a.Have(
						"it keeps the unit disk inside the unit ball of N",
						"∀x y:real. x ^ 2 + y ^ 2 ≤ &1 ⇒ N((&1 - e) * x, (&1 + &2 * e) * y) ≤ &1",
						Derive(func(b *Argument) {
							x := b.FixAs[Real]()
							y := b.FixAs[Real]()
							inDisk := b.Assume()
							deformation := b.Have(
								"the displacement is small, and near the contact the deformed point stays in the disk",
								"(-e * x) ^ 2 + (&2 * e * y) ^ 2 ≤ &4 * e ^ 2 ∧ "+
									"(&3 / &4 ≤ x ^ 2 ⇒ ((&1 - e) * x) ^ 2 + ((&1 + &2 * e) * y) ^ 2 ≤ &1)",
								ByArith(size, inDisk, At(ellipseDeformationNearContact, x, y, e)),
							)
							b.Cases(b.TermAs[Bool]("&3 / &4 ≤ x ^ 2"))
							b.When(
								"near the contact the deformed point is in the disk, where N is at most 1",
								func(c *Argument, near Fact) {
									radicand := c.Term("((&1 - e) * x) ^ 2 + ((&1 + &2 * e) * y) ^ 2")
									squares := c.Have(
										"its squared length is nonnegative",
										"&0 ≤ ((&1 - e) * x) ^ 2 + ((&1 + &2 * e) * y) ^ 2",
										ByArith(
											real_pow.PowTwoNonneg.At(c.TermAs[Real]("(&1 - e) * x")),
											real_pow.PowTwoNonneg.At(c.TermAs[Real]("(&1 + &2 * e) * y"))),
									)
									length := c.Have(
										"and its length is at most 1",
										"real_sqrt(((&1 - e) * x) ^ 2 + ((&1 + &2 * e) * y) ^ 2) ≤ &1",
										ByArith(squares, deformation, near, At(SqrtUpperBound, radicand, c.TermAs[Real]("&1"))),
									)
									c.Show(
										"N is at most the Euclidean length",
										ByArith(
											belowEuclid.At(c.TermAs[Real]("(&1 - e) * x"), c.TermAs[Real]("(&1 + &2 * e) * y")),
											length),
									)
								})
							b.Otherwise(
								"away from the contact N is at most 1 − δ, and the displacement adds at most 2e ≤ δ",
								func(c *Argument, away Fact) {
									radicand := c.Term("(-e * x) ^ 2 + (&2 * e * y) ^ 2")
									squares := c.Have(
										"the displacement's squared length is nonnegative",
										"&0 ≤ (-e * x) ^ 2 + (&2 * e * y) ^ 2",
										ByArith(
											real_pow.PowTwoNonneg.At(c.TermAs[Real]("-e * x")),
											real_pow.PowTwoNonneg.At(c.TermAs[Real]("&2 * e * y"))),
									)
									length := c.Have(
										"its length is at most 2e",
										"real_sqrt((-e * x) ^ 2 + (&2 * e * y) ^ 2) ≤ &2 * e",
										ByArith(squares, deformation, size, At(SqrtUpperBound, radicand, c.TermAs[Real]("&2 * e"))),
									)
									displacement := c.Have(
										"so N of it is at most 2e",
										"N(-e * x, &2 * e * y) ≤ &2 * e",
										ByArith(belowEuclid.At(c.TermAs[Real]("-e * x"), c.TermAs[Real]("&2 * e * y")), length),
									)
									c.Show(
										"N((1 − e)x, (1 + 2e)y) ≤ N(x, y) + N(−e·x, 2e·y) ≤ 1 − δ + 2e ≤ 1",
										ByArith(
											subadditive.At(x, y, c.TermAs[Real]("-e * x"), c.TermAs[Real]("&2 * e * y")),
											awayFromContact.At(x, y),
											away,
											displacement,
											inDisk,
											size),
									)
								})
						}),
					)
					a.Take(e)
					a.Show(
						"e is the deformation sought",
						By(size, area, inside),
					)
				})
			// The unit disk, maximal inside the unit ball of N, touches its boundary: were N
			// below 1 on the whole disk, a larger disk would still fit.
			contactDirection := ctx.Lemma(Statement{
				Binders: "∀N:(real → real → real).",
				Hypotheses: []string{
					"continuous_map(product_topology(real_topology, real_topology), " +
						"    real_topology, " +
						"    λp:prod(real, real). N(fst(p), snd(p)))",
					"∀x y:real. &0 ≤ N(x, y) ∧ N(x, y) ≤ real_sqrt(x ^ 2 + y ^ 2)",
					"∀x y r:real. N(r * x, r * y) = |r| * N(x, y)",
					"∀a b c d:real. " +
						"    (∀x y:real. x ^ 2 + y ^ 2 ≤ &1 ⇒ N(a * x + b * y, c * x + d * y) ≤ &1) ⇒ a * d - b * c ≤ &1",
				},
				Conclusion: "∃x y:real. x ^ 2 + y ^ 2 = &1 ∧ N(x, y) = &1",
			},
				func(arg *Argument, N *Arrow2[Real, Real, Real], continuity, between, homogeneous, maximal Fact) {
					plane := arg.TermAs[Set[Set[Prod[Real, Real]]]]("product_topology(real_topology, real_topology)")
					zero := arg.TermAs[Real]("&0")
					one := arg.TermAs[Real]("&1")
					origin := arg.Have(
						"the origin lies in the disk",
						"fst((&0, &0)) ^ 2 + snd((&0, &0)) ^ 2 ≤ &1",
						ByArith(pairs.Fst.At(zero, zero), pairs.Snd.At(zero, zero)),
					)
					inhabited := arg.Have(
						"so the disk is not empty",
						"«disk» ≠ ∅",
						BySets(origin),
					)
					_, top := arg.ObtainAs[Prod[Real, Real]](
						"N attains its greatest value on the compact disk at some p",
						"∃p:prod(real, real). "+
							"    p ∈ «disk» ∧ (∀q:prod(real, real). q ∈ «disk» ⇒ N(fst(q), snd(q)) ≤ N(fst(p), snd(p)))",
						By(
							inhabited,
							continuity,
							UnitDiskCompact,
							real_valued.ContinuousCompactMaximum.At(
								plane,
								arg.TermAs[Fun[Prod[Real, Real], Real]]("λp:prod(real, real). N(fst(p), snd(p))"),
								arg.TermAs[Set[Prod[Real, Real]]]("«disk»")),
						),
					)
					greatest := arg.Conjuncts(
						top,
						"p lies in the disk",
						"N is greatest at p")
					first := arg.TermAs[Real]("fst(p)")
					second := arg.TermAs[Real]("snd(p)")
					squared := arg.TermAs[Real]("fst(p) ^ 2 + snd(p) ^ 2")
					value := arg.TermAs[Real]("N(fst(p), snd(p))")
					inDisk := arg.Have(
						"p's squared length is at most 1",
						"fst(p) ^ 2 + snd(p) ^ 2 ≤ &1",
						BySets(greatest[0]),
					)
					belowTop := arg.Have(
						"N on the disk is at most N(p)",
						"∀x y:real. x ^ 2 + y ^ 2 ≤ &1 ⇒ N(x, y) ≤ N(fst(p), snd(p))",
						Derive(func(b *Argument) {
							x := b.FixAs[Real]("x")
							y := b.FixAs[Real]("y")
							inside := b.Assume()
							b.Show(
								"read at the point (x, y)",
								BySets(
									greatest[1].At(b.TermAs[Prod[Real, Real]]("(x, y)")),
									inside,
									pairs.Fst.At(x, y),
									pairs.Snd.At(x, y)),
							)
						}),
					)
					short := arg.Have(
						"p has length at most 1",
						"real_sqrt(fst(p) ^ 2 + snd(p) ^ 2) ≤ &1",
						ByArith(inDisk, real_sqrt.SqrtNonneg.At(squared), real_sqrt.SqrtPowTwo.At(squared)),
					)
					bounds := arg.Have(
						"so N(p) lies in [0, 1]",
						"&0 ≤ N(fst(p), snd(p)) ∧ N(fst(p), snd(p)) ≤ &1",
						ByArith(between.At(first, second), short),
					)
					arg.Cases(arg.TermAs[Bool]("N(fst(p), snd(p)) = &1"))
					arg.When(
						"if N(p) = 1, p is a contact: N(p) ≤ |p| ≤ 1 squeezes its length to 1",
						func(c *Argument, contact Fact) {
							c.Take(first)
							c.Take(second)
							c.Show(
								"p is a unit vector with N(p) = 1",
								ByArith(
									between.At(first, second),
									contact,
									inDisk,
									real_sqrt.SqrtPowTwo.At(squared),
									real_sqrt.SqrtNonneg.At(squared)),
							)
						})
					arg.Otherwise(
						"if N(p) < 1, the disk scaled by s = 2/(1 + N(p)) > 1 still fits, against maximality",
						func(c *Argument, notContact Fact) {
							below := c.Have(
								"N(p) < 1",
								"N(fst(p), snd(p)) < &1",
								By(
									notContact,
									bounds,
									real_order_ring.NotLessEq.At(value, one),
									real_construction.LessEqAntisym.At(value, one)),
							)
							scale := c.Have(
								"s = 2/(1 + N(p)) exceeds 1, and s·N(p) ≤ 1",
								"&1 < &2 / (&1 + N(fst(p), snd(p))) ∧ &2 / (&1 + N(fst(p), snd(p))) * N(fst(p), snd(p)) ≤ &1",
								ByArith(below, bounds),
							)
							s := c.TermAs[Real]("&2 / (&1 + N(fst(p), snd(p)))")
							scaled := c.Have(
								"the disk scaled by s lies in the unit ball of N",
								Statement{
									Binders: "∀x y:real.",
									Hypotheses: []string{
										"x ^ 2 + y ^ 2 ≤ &1",
									},
									Conclusion: "N(&2 / (&1 + N(fst(p), snd(p))) * x + &0 * y, " +
										"    &0 * x + &2 / (&1 + N(fst(p), snd(p))) * y) ≤ " +
										"&1",
								},
								Derive(func(d *Argument) {
									x := d.FixAs[Real]("x")
									y := d.FixAs[Real]("y")
									inside := d.Assume()
									d.Show(
										"N(s·x, s·y) = s·N(x, y) ≤ s·N(p) ≤ 1",
										ByArith(homogeneous.At(x, y, s), belowTop.At(x, y), inside, scale),
									)
								}),
							)
							determinant := c.Have(
								"so its determinant s² is at most 1",
								"&2 / (&1 + N(fst(p), snd(p))) * (&2 / (&1 + N(fst(p), snd(p)))) - &0 * &0 ≤ &1",
								By(maximal.At(s, zero, zero, s), scaled),
							)
							c.SupposeNot()
							c.Show(
								"but s > 1",
								ByArith(determinant, scale),
							)
						})
				})
			// When N touches the unit circle only on the axis y = 0, it stays a margin below 1 on
			// the part of the disk away from the axis (x² ≤ 3/4): it attains its maximum there,
			// and that maximum is below 1.
			contactGapOffAxis := ctx.Lemma(Statement{
				Binders: "∀N:(real → real → real).",
				Hypotheses: []string{
					"continuous_map(product_topology(real_topology, real_topology), " +
						"    real_topology, " +
						"    λp:prod(real, real). N(fst(p), snd(p)))",
					"∀x y:real. N(x, y) ≤ real_sqrt(x ^ 2 + y ^ 2)",
					"∀x y:real. x ^ 2 + y ^ 2 = &1 ∧ N(x, y) = &1 ⇒ y = &0",
				},
				Conclusion: "∃g:real. " +
					"    &0 < g ∧ (∀x y:real. x ^ 2 + y ^ 2 ≤ &1 ∧ x ^ 2 ≤ &3 / &4 ⇒ N(x, y) ≤ &1 - g)",
			},
				func(arg *Argument, N *Arrow2[Real, Real, Real], continuity, belowEuclid, onlyOnAxis Fact) {
					line := arg.TermAs[Set[Set[Real]]]("real_topology")
					plane := arg.TermAs[Set[Set[Prod[Real, Real]]]]("product_topology(real_topology, real_topology)")
					first := arg.TermAs[Fun[Prod[Real, Real], Real]]("fst")
					strip := arg.TermAs[Set[Prod[Real, Real]]]("{p:prod(real, real) | fst(p) ^ 2 ≤ &3 / &4}")
					region := arg.TermAs[Set[Prod[Real, Real]]](
						"{p:prod(real, real) | fst(p) ^ 2 + snd(p) ^ 2 ≤ &1 ∧ fst(p) ^ 2 ≤ &3 / &4}")
					zero := arg.TermAs[Real]("&0")
					one := arg.TermAs[Real]("&1")
					topology := arg.Have(
						"the product topology on the plane is a topology",
						"is_topology(product_topology(real_topology, real_topology))",
						By(product_topology.ProductTopology.At(line, line), real_topology.RealTopology),
					)
					allPairs := arg.Have(
						"every pair of reals lies in 𝕌 × 𝕌",
						"set_cross⟨A:real, B:real⟩(𝕌, 𝕌) = 𝕌",
						BySets(set_product.InCrossProjections),
					)
					whole := arg.Have(
						"so the space of the product topology is the whole plane",
						"⋃product_topology(real_topology, real_topology) = 𝕌",
						By(allPairs, product_topology.ProductSpace.At(line, line), real_topology.RealSpace),
					)
					firstSquare := arg.Have(
						"the square of the first coordinate is continuous",
						"continuous_map(product_topology(real_topology, real_topology), "+
							"    real_topology, "+
							"    λp:prod(real, real). fst(p) * fst(p))",
						By(
							topology,
							product_topology.FstContinuous.At(line, line),
							real_valued.ContinuousRealMul.At(plane, first, first)),
					)
					sublevel := arg.Have(
						"so the set where it is at most 3/4 is closed",
						"closed_in(product_topology(real_topology, real_topology), "+
							"    {p:prod(real, real) | "+
							"        p ∈ ⋃product_topology(real_topology, real_topology) ∧ "+
							"        (λp:prod(real, real). fst(p) * fst(p))(p) ≤ (λp:prod(real, real). &3 / &4)(p)})",
						By(
							topology,
							firstSquare,
							real_valued.ContinuousRealConstant.At(plane, arg.TermAs[Real]("&3 / &4")),
							real_valued.ClosedWhereLessEq.At(
								plane,
								arg.TermAs[Fun[Prod[Real, Real], Real]]("λp:prod(real, real). fst(p) * fst(p)"),
								arg.TermAs[Fun[Prod[Real, Real], Real]]("λp:prod(real, real). &3 / &4"))),
					)
					stripForm := arg.Have(
						"that set is the strip x² ≤ 3/4",
						"{p:prod(real, real) | "+
							"    p ∈ ⋃product_topology(real_topology, real_topology) ∧ "+
							"    (λp:prod(real, real). fst(p) * fst(p))(p) ≤ (λp:prod(real, real). &3 / &4)(p)} = "+
							"{p:prod(real, real) | fst(p) ^ 2 ≤ &3 / &4}",
						BySets(whole, real_pow.PowTwo),
					)
					stripClosed := arg.Have(
						"so the strip is closed",
						"closed_in(product_topology(real_topology, real_topology), "+
							"    {p:prod(real, real) | fst(p) ^ 2 ≤ &3 / &4})",
						By(stripForm, sublevel),
					)
					cut := arg.Have(
						"the disk cut by the strip is compact",
						"compact_in(product_topology(real_topology, real_topology), "+
							"    «disk» ∩ {p:prod(real, real) | fst(p) ^ 2 ≤ &3 / &4})",
						By(
							stripClosed,
							UnitDiskCompact,
							compact.CompactInterClosed.At(plane, arg.TermAs[Set[Prod[Real, Real]]]("«disk»"), strip),
						),
					)
					regionForm := arg.Have(
						"it is the region where x² + y² ≤ 1 and x² ≤ 3/4",
						"«disk» ∩ {p:prod(real, real) | fst(p) ^ 2 ≤ &3 / &4} = "+
							"{p:prod(real, real) | fst(p) ^ 2 + snd(p) ^ 2 ≤ &1 ∧ fst(p) ^ 2 ≤ &3 / &4}",
						BySets(),
					)
					compactRegion := arg.Have(
						"so the region is compact",
						"compact_in(product_topology(real_topology, real_topology), "+
							"    {p:prod(real, real) | fst(p) ^ 2 + snd(p) ^ 2 ≤ &1 ∧ fst(p) ^ 2 ≤ &3 / &4})",
						By(regionForm, cut),
					)
					origin := arg.Have(
						"the origin lies in the region",
						"fst((&0, &0)) ^ 2 + snd((&0, &0)) ^ 2 ≤ &1 ∧ fst((&0, &0)) ^ 2 ≤ &3 / &4",
						ByArith(pairs.Fst.At(zero, zero), pairs.Snd.At(zero, zero)),
					)
					inhabited := arg.Have(
						"so the region is not empty",
						"{p:prod(real, real) | fst(p) ^ 2 + snd(p) ^ 2 ≤ &1 ∧ fst(p) ^ 2 ≤ &3 / &4} ≠ ∅",
						BySets(origin),
					)
					_, top := arg.ObtainAs[Prod[Real, Real]](
						"N attains its greatest value on the compact region at some p",
						"∃p:prod(real, real). "+
							"    p ∈ {p:prod(real, real) | fst(p) ^ 2 + snd(p) ^ 2 ≤ &1 ∧ fst(p) ^ 2 ≤ &3 / &4} ∧ "+
							"    (∀q:prod(real, real). "+
							"        q ∈ {p:prod(real, real) | fst(p) ^ 2 + snd(p) ^ 2 ≤ &1 ∧ fst(p) ^ 2 ≤ &3 / &4} ⇒ "+
							"        N(fst(q), snd(q)) ≤ N(fst(p), snd(p)))",
						By(
							inhabited,
							compactRegion,
							continuity,
							real_valued.ContinuousCompactMaximum.At(
								plane,
								arg.TermAs[Fun[Prod[Real, Real], Real]]("λp:prod(real, real). N(fst(p), snd(p))"),
								region),
						),
					)
					greatest := arg.Conjuncts(
						top,
						"p lies in the region",
						"N is greatest at p")
					p1 := arg.TermAs[Real]("fst(p)")
					p2 := arg.TermAs[Real]("snd(p)")
					squared := arg.TermAs[Real]("fst(p) ^ 2 + snd(p) ^ 2")
					value := arg.TermAs[Real]("N(fst(p), snd(p))")
					inRegion := arg.Have(
						"p's squared length is at most 1, and fst(p)² ≤ 3/4",
						"fst(p) ^ 2 + snd(p) ^ 2 ≤ &1 ∧ fst(p) ^ 2 ≤ &3 / &4",
						BySets(greatest[0]),
					)
					short := arg.Have(
						"so p has length at most 1",
						"real_sqrt(fst(p) ^ 2 + snd(p) ^ 2) ≤ &1 ∧ "+
							"real_sqrt(fst(p) ^ 2 + snd(p) ^ 2) ^ 2 = fst(p) ^ 2 + snd(p) ^ 2",
						ByArith(inRegion, real_sqrt.SqrtNonneg.At(squared), real_sqrt.SqrtPowTwo.At(squared)),
					)
					belowOne := arg.Have(
						"N(p) < 1: at N(p) = 1 the point p would be a contact off the axis",
						"N(fst(p), snd(p)) < &1",
						Derive(func(b *Argument) {
							b.Cases(b.TermAs[Bool]("N(fst(p), snd(p)) = &1"))
							b.When(
								"N(p) = 1 makes p a unit vector, and so a contact",
								func(c *Argument, contact Fact) {
									unit := c.Have(
										"p is a unit vector, as 1 = N(p) ≤ |p| ≤ 1",
										"fst(p) ^ 2 + snd(p) ^ 2 = &1",
										ByArith(belowEuclid.At(p1, p2), short, contact),
									)
									onAxis := c.Have(
										"so p lies on the axis",
										"snd(p) = &0",
										By(onlyOnAxis.At(p1, p2), contact, unit),
									)
									c.SupposeNot()
									c.Show(
										"but then fst(p)² = 1 > 3/4",
										ByArith(onAxis, unit, inRegion),
									)
								})
							b.Otherwise(
								"otherwise N(p) < 1, since N(p) ≤ |p| ≤ 1",
								func(c *Argument, notContact Fact) {
									atMost := c.Have(
										"N(p) ≤ 1",
										"N(fst(p), snd(p)) ≤ &1",
										ByArith(belowEuclid.At(p1, p2), short),
									)
									c.Show(
										"and N(p) ≠ 1",
										By(
											notContact,
											atMost,
											real_order_ring.NotLessEq.At(value, one),
											real_construction.LessEqAntisym.At(value, one)),
									)
								})
						}),
					)
					arg.Take(arg.TermAs[Real]("&1 - N(fst(p), snd(p))"))
					arg.Show(
						"g = 1 − N(p) is the margin",
						SplitConj(
							Case(
								"g is positive",
								ByArith(belowOne),
							),
							Case(
								"N is at most N(p) = 1 − g on the region",
								Derive(func(b *Argument) {
									x := b.FixAs[Real]("x")
									y := b.FixAs[Real]("y")
									inside := b.Assume()
									atMost := b.Have(
										"N(x, y) ≤ N(p), read at the point (x, y)",
										"N(x, y) ≤ N(fst(p), snd(p))",
										BySets(
											greatest[1].At(b.TermAs[Prod[Real, Real]]("(x, y)")),
											inside,
											pairs.Fst.At(x, y),
											pairs.Snd.At(x, y)),
									)
									b.Show(
										"which is 1 − g",
										ByArith(atMost),
									)
								}),
							),
						),
					)
				})
			return ctx.Theorem(headline,
				func(
					arg *Argument,
					N *Arrow2[Real, Real, Real],
					continuity, between, homogeneous, maximal, subadditive Fact,
				) {
					x, y, contact := arg.Obtain2As[Real, Real](
						"the disk touches the unit sphere of N at some unit vector (x, y)",
						"∃x y:real. x ^ 2 + y ^ 2 = &1 ∧ N(x, y) = &1",
						By(maximal, homogeneous, between, continuity, At(contactDirection, N)),
					)
					touching := arg.Conjuncts(
						contact,
						"(x, y) is a unit vector",
						"N(x, y) = 1")
					arg.Take(x)
					arg.Take(y)
					arg.Cases(arg.TermAs[Bool]("∃u v:real. u ^ 2 + v ^ 2 = &1 ∧ N(u, v) = &1 ∧ x * v - y * u ≠ &0"))
					arg.When(
						"a second contact independent of (x, y) is the pair sought",
						func(b *Argument, second Fact) {
							b.Show(
								"(x, y) and the second contact",
								By(second, touching[1], touching[0]),
							)
						})
					arg.Otherwise(
						"were every contact parallel to (x, y), the disk could be enlarged in the rotated coordinates",
						func(b *Argument, parallel Fact) {
							rotated := b.TermAs[Op[Real]]("λu:real. λv:real. N(x * u + -y * v, y * u + x * v)")
							minusY := b.TermAs[Real]("-y")
							rotatedContinuous := b.Have(
								"N read in the coordinates rotating (x, y) to (1, 0) is continuous",
								"continuous_map(product_topology(real_topology, real_topology), "+
									"    real_topology, "+
									"    λp:prod(real, real). N(x * fst(p) + -y * snd(p), y * fst(p) + x * snd(p)))",
								By(continuity, At(LinearChangeContinuous, N, x, minusY, y, x)),
							)
							rotatedBelow := b.Have(
								"and below the Euclidean length, the rotation preserving length",
								"∀u v:real. N(x * u + -y * v, y * u + x * v) ≤ real_sqrt(u ^ 2 + v ^ 2)",
								Derive(func(c *Argument) {
									c.FixAs[Real]("u")
									c.FixAs[Real]("v")
									length := c.Have(
										"the rotation preserves the squared length, (x, y) being a unit vector",
										"(x * u + -y * v) ^ 2 + (y * u + x * v) ^ 2 = u ^ 2 + v ^ 2",
										ByArith(Scaled(c.TermAs[Real]("u ^ 2 + v ^ 2"), touching[0])),
									)
									c.Show(
										"N is below the Euclidean length at the rotated point",
										By(between.At(c.TermAs[Real]("x * u + -y * v"), c.TermAs[Real]("y * u + x * v")), length),
									)
								}),
							)
							rotatedSubadditive := b.Have(
								"and subadditive",
								"∀u v c d:real. "+
									"    N(x * (u + c) + -y * (v + d), y * (u + c) + x * (v + d)) ≤ "+
									"    N(x * u + -y * v, y * u + x * v) + N(x * c + -y * d, y * c + x * d)",
								Derive(func(c *Argument) {
									c.FixAs[Real]("u")
									c.FixAs[Real]("v")
									c.FixAs[Real]("c")
									c.FixAs[Real]("d")
									c.Show(
										"the rotation is linear, and N subadditive",
										ByArith(subadditive.At(
											c.TermAs[Real]("x * u + -y * v"),
											c.TermAs[Real]("y * u + x * v"),
											c.TermAs[Real]("x * c + -y * d"),
											c.TermAs[Real]("y * c + x * d"))),
									)
								}),
							)
							onAxis := b.Have(
								"its contacts lie on the axis: a contact (u, v) with "+
									"v ≠ 0 rotates back to a contact independent of (x, y)",
								"∀u v:real. u ^ 2 + v ^ 2 = &1 ∧ N(x * u + -y * v, y * u + x * v) = &1 ⇒ v = &0",
								Derive(func(c *Argument) {
									c.FixAs[Real]("u")
									c.FixAs[Real]("v")
									rotatedContact := c.Assume()
									identities := c.Have(
										"the rotation scales squared lengths and cross products with (x, y) by x² + y²",
										"(x * u + -y * v) ^ 2 + (y * u + x * v) ^ 2 = (x ^ 2 + y ^ 2) * (u ^ 2 + v ^ 2) ∧ "+
											"x * (y * u + x * v) - y * (x * u + -y * v) = (x ^ 2 + y ^ 2) * v",
										ByArith(),
									)
									image := c.Have(
										"so the rotated point is a unit contact whose cross product with (x, y) is v",
										"(x * u + -y * v) ^ 2 + (y * u + x * v) ^ 2 = &1 ∧ x * (y * u + x * v) - y * (x * u + -y * v) = v",
										ByArith(touching[0], rotatedContact, identities),
									)
									c.Show(
										"every contact being parallel to (x, y), v vanishes",
										By(parallel, rotatedContact, image),
									)
								}),
							)
							g, margin := b.ObtainAs[Real](
								"so the rotated norm stays a margin g below 1 away from the axis",
								"∃g:real. "+
									"    &0 < g ∧ "+
									"    (∀u v:real. u ^ 2 + v ^ 2 ≤ &1 ∧ u ^ 2 ≤ &3 / &4 ⇒ N(x * u + -y * v, y * u + x * v) ≤ &1 - g)",
								By(rotatedBelow, onAxis, rotatedContinuous, At(contactGapOffAxis, rotated)),
							)
							_, deformation := b.ObtainAs[Real](
								"and some deformation (1 − e, 1 + 2e) of area greater "+
									"than 1 keeps the disk inside the rotated unit ball",
								"∃e:real. "+
									"    &0 < e ∧ "+
									"    e ≤ &1 / &8 ∧ "+
									"    &1 < (&1 - e) * (&1 + &2 * e) ∧ "+
									"    (∀u v:real. "+
									"        u ^ 2 + v ^ 2 ≤ &1 ⇒ "+
									"        N(x * ((&1 - e) * u) + -y * ((&1 + &2 * e) * v), "+
									"            y * ((&1 - e) * u) + x * ((&1 + &2 * e) * v)) ≤ "+
									"        &1)",
								By(rotatedSubadditive, rotatedBelow, margin, At(determinantImprovesAwayFromContact, rotated, g)),
							)
							deformed := b.Conjuncts(
								deformation,
								"e is positive",
								"e is at most 1/8",
								"the deformation has area greater than 1",
								"the deformed disk lies in the rotated unit ball")
							ellipse := b.Have(
								"composed with the rotation, the deformed disk is an ellipse inside the unit ball of N",
								Statement{
									Binders: "∀u v:real.",
									Hypotheses: []string{
										"u ^ 2 + v ^ 2 ≤ &1",
									},
									Conclusion: "N(x * (&1 - e) * u + -y * (&1 + &2 * e) * v, " +
										"    y * (&1 - e) * u + x * (&1 + &2 * e) * v) ≤ " +
										"&1",
								},
								Derive(func(c *Argument) {
									u := c.FixAs[Real]("u")
									v := c.FixAs[Real]("v")
									inDisk := c.Assume()
									c.Show(
										"the same point, regrouped",
										ByArith(deformed[3].At(u, v), inDisk),
									)
								}),
							)
							determinant := b.Have(
								"so its determinant is at most 1",
								"x * (&1 - e) * (x * (&1 + &2 * e)) - -y * (&1 + &2 * e) * (y * (&1 - e)) ≤ &1",
								By(
									maximal.At(
										b.TermAs[Real]("x * (&1 - e)"),
										b.TermAs[Real]("-y * (&1 + &2 * e)"),
										b.TermAs[Real]("y * (&1 - e)"),
										b.TermAs[Real]("x * (&1 + &2 * e)")),
									ellipse),
							)
							area := b.Have(
								"and that determinant is (x² + y²)(1 − e)(1 + 2e)",
								"x * (&1 - e) * (x * (&1 + &2 * e)) - -y * (&1 + &2 * e) * (y * (&1 - e)) = "+
									"(x ^ 2 + y ^ 2) * ((&1 - e) * (&1 + &2 * e))",
								ByArith(),
							)
							b.SupposeNot()
							b.Show(
								"which is the area (1 − e)(1 + 2e) > 1",
								ByArith(touching[0], area, determinant, deformed[2]),
							)
						})
				})
		}),
})}
