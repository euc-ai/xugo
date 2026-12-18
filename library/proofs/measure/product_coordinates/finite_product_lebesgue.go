package product_coordinates

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_product"
	"github.com/euc-ai/xugo/library/proofs/measure/measure_integral"
	"github.com/euc-ai/xugo/library/proofs/measure/measure_space"
	"github.com/euc-ai/xugo/library/proofs/measure/product_measure"
	"github.com/euc-ai/xugo/library/proofs/real/extended_nonneg_real"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/measurable_space"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/proofs/sets/set_product"
	"github.com/euc-ai/xugo/library/proofs/vector/euclidean_topology"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_space"
	"github.com/euc-ai/xugo/library/registry"
)

// ProductLebesgueBoxVolume — product Lebesgue measure on ℝⁿ is a box-volume
// measure. One exists in every dimension, by induction on n: on ℝ⁰ the unit
// point mass at the origin, which lies in every box of ℝ⁰, a box with no sides
// whose volume is the empty product 1; from ℝⁿ to ℝⁿ⁺¹ the product with
// Lebesgue measure on the line, carried forward by appending a last coordinate
// (AppendPushforward). Product Lebesgue measure is one of them, chosen.
var ProductLebesgueBoxVolume = productLebesgueBoxVolumeThm{family.Add(registry.ProofEntry{
	Name: "ProductLebesgueBoxVolume",
	Key:  "prop_cf762f10f284d13d",
	Build: family.Sections(Statement{
		Binders:    "∀n:num.",
		Conclusion: "box_volume_measure(n, product_lebesgue(n))",
		Abbrev: Abbrev{
			{Name: "space", Text: "λn:num. {x:num → real | vec⟨n⟩(real_of_num(0), x)}"},
			{Name: "borel", Text: "λn:num. borel_sets(euclidean_topology(n))"},
			{Name: "append", Text: "λn:num. λy:(num → real). λt:real. λi:num. COND(i = n, t, y(i))"},
			{Name: "appendMap", Text: "λn:num. λp:prod(num → real, real). «append»(n, fst(p), snd(p))"},
			{Name: "appendPairs", Text: "λn:num. set_cross(«space»(n), 𝕌)"},
			{Name: "appendProduct", Text: "λn:num. λm:(set(num → real) → extended_nonneg_real). " +
				"    product_measure(«space»(n), «borel»(n), m, lebesgue_outer_measure)"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		type vector = Fun[Nat, Real]
		type vectorMeasure = Fun[Set[vector], ExtendedNonnegReal]

		existsMeasure := ctx.Lemma("∀n:num. ∃m:(set(num → real) → extended_nonneg_real). "+
			"    box_volume_measure(n, m)",
			func(a *Argument, n *Expr[Nat]) {
				a.Induct(n)
				a.Base(
					"the unit point mass at the origin of ℝ⁰",
					func(b *Argument) {
						origin := b.TermAs[vector]("λi:num. &0")
						b.Take(b.TermAs[vectorMeasure]("dirac_measure(λi:num. &0)"))
						inSpace := b.Have(
							"the origin is a point of ℝ⁰",
							"(λi:num. &0) ∈ «space»(0)",
							By(vec_space.VecDef))
						b.Show(
							"the point mass is a Borel measure giving each box of ℝ⁰ mass 1",
							Unfold(BoxVolumeMeasureDef),
							SplitConj(
								Case(
									"the point mass at a point of ℝ⁰ is a Borel measure",
									By(
										inSpace,
										BorelSetsSigmaAlgebra.At(b.TermAs[Nat]("0")),
										measure_space.DiracMeasure.At(
											b.TermAs[Set[vector]]("«space»(0)"),
											b.TermAs[Set[Set[vector]]]("«borel»(0)"),
											origin))),
								Case(
									"every box of ℝ⁰ holds the origin, and the empty product of sides is 1",
									Derive(func(c *Argument) {
										c.FixAs[vector]("a")
										c.FixAs[vector]("b")
										c.Assume()
										inBox := c.Have(
											"a box of ℝ⁰ has no sides, so it holds the origin",
											"(λi:num. &0) ∈ euclidean_box⟨0⟩(a, b)",
											Simp(Fwd(euclidean_topology.BoxDef)),
											ByArith(inSpace))
										c.Show(
											"the point mass of a set holding the origin is 1",
											Simp(Fwd(measure_space.DiracMeasureDef), Fwd(inBox), Fwd(real_product.BelowClauses)),
											Refl())
									}))))
					})
				a.Step(
					"append one Lebesgue coordinate",
					func(b *Argument, ih Fact) {
						m, old := b.UnpackAs[vectorMeasure](ih, "m")
						b.Take(b.TermAs[vectorMeasure](
							"pushforward_measure(«appendPairs»(n), «appendProduct»(n, m), «appendMap»(n))"))
						b.Show(
							"appending a Lebesgue coordinate keeps a box-volume measure",
							By(old, AppendPushforward.At(n, m)))
					})
			})

		return ctx.Theorem(headline, func(a *Argument, n *Expr[Nat]) {
			a.Show(
				"the defining choice is one of them",
				Unfold(ProductLebesgueDef),
				By(At(existsMeasure, n)))
		})
	}),
})}

// FiniteProductLebesgue — Fubini's theorem on ℝⁿ⁺ᵏ: the integral of an
// integrable function is its iterated integral over the first n and the last k
// coordinates. Joining the two coordinate blocks carries their product measure
// to a measure with the same box volumes, so to product Lebesgue measure
// (BoxMeasureUnique); integrals transfer along the join, and the binary Fubini
// theorem on ℝⁿ × ℝᵏ does the rest.
var FiniteProductLebesgue = finiteProductLebesgueThm{family.Add(registry.ProofEntry{
	Name: "FiniteProductLebesgue",
	Key:  "prop_54ae6df3f9eca2c8",
	Build: family.Sections(Statement{
		Binders:    "∀n k:num. ∀f:((num → real) → real).",
		Hypotheses: []string{"real_integrable(«space»(n + k), «borel»(n + k), product_lebesgue(n + k), f)"},
		Conclusion: "measure_integral(«space»(n + k), «borel»(n + k), product_lebesgue(n + k), f) = " +
			"measure_integral(«space»(n), " +
			"    «borel»(n), " +
			"    product_lebesgue(n), " +
			"    λy:(num → real). " +
			"        measure_integral(«space»(k), " +
			"            «borel»(k), " +
			"            product_lebesgue(k), " +
			"            λx:(num → real). f(«join»(n, y, x))))",
		Abbrev: Abbrev{
			{Name: "space", Text: "λn:num. {x:num → real | vec⟨n⟩(real_of_num(0), x)}"},
			{Name: "borel", Text: "λn:num. borel_sets(euclidean_topology(n))"},
			{Name: "volume", Text: "λn:num. λa b:(num → real). " +
				"    real_product({i:num | i < n}, λi:num. b(i) - a(i))"},
			{Name: "join", Text: "λn:num. λy z:(num → real). λi:num. COND(i < n, y(i), z(i - n))"},
			{Name: "joinMap", Text: "λn:num. λp:prod(num → real, num → real). «join»(n, fst(p), snd(p))"},
			{Name: "joinPairs", Text: "λn k:num. set_cross(«space»(n), «space»(k))"},
			{Name: "joinEvents", Text: "λn k:num. " +
				"    product_sigma(«space»(n), «borel»(n), «space»(k), «borel»(k))"},
			{Name: "joinProduct", Text: "λn k:num. " +
				"    product_measure(«space»(n), «borel»(n), product_lebesgue(n), product_lebesgue(k))"},
			{Name: "joinPush", Text: "λn k:num. " +
				"    pushforward_measure(«joinPairs»(n, k), «joinProduct»(n, k), «joinMap»(n))"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		type vector = Fun[Nat, Real]
		type vectorMeasure = Fun[Set[vector], ExtendedNonnegReal]
		type vectorPair = Prod[vector, vector]

		joinedVector := ctx.Lemma(Statement{
			Binders:    "∀n k:num. ∀y z:(num → real).",
			Hypotheses: []string{"vec⟨k⟩(real_of_num(0), z)"},
			Conclusion: "vec⟨n + k⟩(real_of_num(0), «join»(n, y, z))",
		}, func(a *Argument, n, k *Expr[Nat], y, z *Expr[vector], vectorTail Fact) {
			tail := a.Unfolded(vectorTail, vec_space.VecDef)
			a.Do(Unfold(vec_space.VecDef))
			a.FixAs[Nat]("i")
			beyond := a.Assume()
			a.Show(
				"the second block vanishes at i − n",
				ByArith(beyond, tail.At(a.TermAs[Nat]("i - n"))))
		})

		joinPreimage := ctx.Lemma("∀n k:num. ∀a b:(num → real). "+
			"    preimage_on(«joinPairs»(n, k), «joinMap»(n), euclidean_box⟨n + k⟩(a, b)) = "+
			"    set_cross(euclidean_box⟨n⟩(a, b), euclidean_box⟨k⟩(λi:num. a(n + i), λi:num. b(n + i)))",
			func(arg *Argument, n, k *Expr[Nat], a, b *Expr[vector]) {
				spaceN := arg.TermAs[Set[vector]]("«space»(n)")
				spaceK := arg.TermAs[Set[vector]]("«space»(k)")
				boxN := arg.TermAs[Set[vector]]("euclidean_box⟨n⟩(a, b)")
				boxK := arg.TermAs[Set[vector]]("euclidean_box⟨k⟩(λi:num. a(n + i), λi:num. b(n + i))")
				arg.Do(Simp(Fwd(functions.PreimageOnDef), Fwd(set_basic.Extension)))
				p := arg.FixAs[vectorPair]("p")
				y, z := arg.TermAs[vector]("fst(p)"), arg.TermAs[vector]("snd(p)")
				pair := set_product.InCrossProjections.At(spaceN, spaceK, p)
				boxPair := set_product.InCrossProjections.At(boxN, boxK, p)
				boxLaw := At(JoinedBox, n, k, a, b, y, z)
				arg.Iff()
				arg.Forward(
					"a joined point in the box gives a point of the rectangle",
					func(c *Argument, inPreimage Fact) {
						split := c.Have(
							"both components are vectors of the corresponding dimensions",
							"vec⟨n⟩(real_of_num(0), fst(p)) ∧ vec⟨k⟩(real_of_num(0), snd(p))",
							BySets(inPreimage, pair))
						joined := c.Have(
							"the join lies in the entire box",
							"«joinMap»(n, p) ∈ euclidean_box⟨n + k⟩(a, b)",
							BySets(inPreimage))
						c.Show(
							"the box bounds hold in each block",
							By(joined, split, boxLaw, boxPair))
					})
				arg.Backward(
					"a point of the rectangle joins to a point of the box",
					func(c *Argument, inRectangle Fact) {
						split := c.Have(
							"membership in each box gives the vector tails",
							"vec⟨n⟩(real_of_num(0), fst(p)) ∧ vec⟨k⟩(real_of_num(0), snd(p))",
							BySets(
								inRectangle,
								boxPair,
								At(euclidean_topology.BoxDef, n, a, b),
								At(euclidean_topology.BoxDef, k, arg.TermAs[vector]("λi:num. a(n + i)"),
									arg.TermAs[vector]("λi:num. b(n + i)"))))
						joined := c.Have(
							"the joined coordinate bounds hold",
							"«joinMap»(n, p) ∈ euclidean_box⟨n + k⟩(a, b)",
							By(inRectangle, split, boxLaw, boxPair))
						c.Show(
							"the pair lies in the stated preimage",
							BySets(joined, split, pair))
					})
			})

		joinMeasurable := ctx.Lemma("∀n k:num. "+
			"    measurable_map(«joinPairs»(n, k), "+
			"        «joinEvents»(n, k), "+
			"        «space»(n + k), "+
			"        «borel»(n + k), "+
			"        «joinMap»(n))",
			func(a *Argument, n, k *Expr[Nat]) {
				nk := a.TermAs[Nat]("n + k")
				spaceN := a.TermAs[Set[vector]]("«space»(n)")
				spaceK := a.TermAs[Set[vector]]("«space»(k)")
				borelN := a.TermAs[Set[Set[vector]]]("«borel»(n)")
				borelK := a.TermAs[Set[Set[vector]]]("«borel»(k)")
				pairs := a.TermAs[Set[vectorPair]]("«joinPairs»(n, k)")
				events := a.TermAs[Set[Set[vectorPair]]]("«joinEvents»(n, k)")
				joinMap := a.TermAs[Fun[vectorPair, vector]]("«joinMap»(n)")
				product := a.Conjuncts(
					GroupPremises(BorelSetsSigmaAlgebra.At(n), BorelSetsSigmaAlgebra.At(k),
						measurable_space.ProductSigmaProjections.At(spaceN, borelN, spaceK, borelK)),
					"the product σ-algebra",
					"the measurable rectangles",
					"the first projection",
					"the second projection")
				lands := a.Have(
					"the join takes values in the combined coordinate space",
					"image(«joinMap»(n), «joinPairs»(n, k)) ⊆ «space»(n + k)",
					Simp(Fwd(set_image.ImageSubsetIff)),
					Derive(func(b *Argument) {
						p := b.FixAs[vectorPair]("p")
						inPairs := b.Assume()
						second := b.Have(
							"the second component is a k-vector",
							"vec⟨k⟩(real_of_num(0), snd(p))",
							BySets(inPairs, set_product.InCrossProjections.At(spaceN, spaceK, p)))
						b.Show(
							"the last block determines the tail of the join",
							BySets(second, At(joinedVector, n, k, b.TermAs[vector]("fst(p)"), b.TermAs[vector]("snd(p)"))))
					}))
				preimages := a.Have(
					"the preimage of each box is a rectangle of Borel boxes",
					"∀a b:(num → real). "+
						"    preimage_on(«joinPairs»(n, k), «joinMap»(n), euclidean_box⟨n + k⟩(a, b)) ∈ «joinEvents»(n, k)",
					Derive(func(b *Argument) {
						lower, upper := b.FixAs[vector]("a"), b.FixAs[vector]("b")
						shiftedLower, shiftedUpper :=
							b.TermAs[vector]("λi:num. a(n + i)"), b.TermAs[vector]("λi:num. b(n + i)")
						preimage := b.Have(
							"the box pulls back block by block",
							"preimage_on(«joinPairs»(n, k), «joinMap»(n), euclidean_box⟨n + k⟩(a, b)) = "+
								"set_cross(euclidean_box⟨n⟩(a, b), euclidean_box⟨k⟩(λi:num. a(n + i), λi:num. b(n + i)))",
							By(At(joinPreimage, n, k, lower, upper)))
						b.Show(
							"both boxes are Borel",
							preimage.Rw(),
							By(
								At(BoxBorel, n, lower, upper),
								At(BoxBorel, k, shiftedLower, shiftedUpper),
								product[1].At(b.TermAs[Set[vector]]("euclidean_box⟨n⟩(a, b)"),
									b.TermAs[Set[vector]]("euclidean_box⟨k⟩(λi:num. a(n + i), λi:num. b(n + i))"))))
					}))
				a.Show(
					"measurability follows on the Borel σ-algebra",
					By(preimages, product[0], lands, BoxMeasurableMap.At(nk, pairs, events, joinMap)))
			})

		joinProductMeasure := ctx.Lemma("∀n k:num. "+
			"    measure_on(«joinPairs»(n, k), «joinEvents»(n, k), «joinProduct»(n, k))",
			func(a *Argument, n, k *Expr[Nat]) {
				a.Show(
					"the second factor is σ-finite",
					By(
						a.Unfolded(ProductLebesgueBoxVolume.At(n), BoxVolumeMeasureDef),
						ProductLebesgueSigmaFinite.At(k),
						product_measure.ProductMeasureOn.At(
							a.TermAs[Set[vector]]("«space»(n)"), a.TermAs[Set[Set[vector]]]("«borel»(n)"),
							a.TermAs[vectorMeasure]("product_lebesgue(n)"), a.TermAs[Set[vector]]("«space»(k)"),
							a.TermAs[Set[Set[vector]]]("«borel»(k)"), a.TermAs[vectorMeasure]("product_lebesgue(k)"))))
			})

		joinPushMeasure := ctx.Lemma("∀n k:num. "+
			"    measure_on(«space»(n + k), «borel»(n + k), «joinPush»(n, k))",
			func(a *Argument, n, k *Expr[Nat]) {
				a.Show(
					"the measurable join carries the product to a Borel measure",
					By(
						At(joinProductMeasure, n, k),
						BorelSetsSigmaAlgebra.At(a.TermAs[Nat]("n + k")),
						At(joinMeasurable, n, k),
						measure_space.PushforwardMeasure.At(a.TermAs[Set[vectorPair]]("«joinPairs»(n, k)"),
							a.TermAs[Set[Set[vectorPair]]]("«joinEvents»(n, k)"),
							a.TermAs[Fun[Set[vectorPair], ExtendedNonnegReal]]("«joinProduct»(n, k)"),
							a.TermAs[Set[vector]]("«space»(n + k)"),
							a.TermAs[Set[Set[vector]]]("«borel»(n + k)"), a.TermAs[Fun[vectorPair, vector]]("«joinMap»(n)"))))
			})

		emptyMass := ctx.Lemma("∀n:num. product_lebesgue(n, ∅) = &0", func(a *Argument, n *Expr[Nat]) {
			a.Show(
				"a measure assigns mass zero to the empty set",
				By(
					a.Unfolded(ProductLebesgueBoxVolume.At(n), BoxVolumeMeasureDef),
					At(measure_space.MeasureOn,
						a.TermAs[Set[vector]]("«space»(n)"), a.TermAs[Set[Set[vector]]]("«borel»(n)"),
						a.TermAs[vectorMeasure]("product_lebesgue(n)"))))
		})

		joinVolume := ctx.Lemma(Statement{
			Binders:    "∀n k:num. ∀a b:(num → real).",
			Hypotheses: []string{"∀i:num. i < n + k ⇒ a(i) ≤ b(i)"},
			Conclusion: "«joinPush»(n, k, euclidean_box⟨n + k⟩(a, b)) = " +
				"extended_of_real(«volume»(n + k, a, b))",
		}, func(arg *Argument, n, k *Expr[Nat], a, b *Expr[vector], ordered Fact) {
			spaceN := arg.TermAs[Set[vector]]("«space»(n)")
			borelN := arg.TermAs[Set[Set[vector]]]("«borel»(n)")
			massN := arg.TermAs[vectorMeasure]("product_lebesgue(n)")
			massK := arg.TermAs[vectorMeasure]("product_lebesgue(k)")
			boxN := arg.TermAs[Set[vector]]("euclidean_box⟨n⟩(a, b)")
			boxK := arg.TermAs[Set[vector]]("euclidean_box⟨k⟩(λi:num. a(n + i), λi:num. b(n + i))")
			shiftedA, shiftedB := arg.TermAs[vector]("λi:num. a(n + i)"), arg.TermAs[vector]("λi:num. b(n + i)")
			left := arg.Conjuncts(
				arg.Unfolded(ProductLebesgueBoxVolume.At(n), BoxVolumeMeasureDef),
				"the first measure",
				"the first box volumes")
			right := arg.Conjuncts(
				arg.Unfolded(ProductLebesgueBoxVolume.At(k), BoxVolumeMeasureDef),
				"the second measure",
				"the second box volumes")
			firstOrdered := arg.Have(
				"the first block has ordered sides",
				"∀i:num. i < n ⇒ a(i) ≤ b(i)",
				Derive(func(c *Argument) {
					i := c.FixAs[Nat]("i")
					below := c.Assume()
					c.Show(
						"i also lies below n + k",
						ByArith(below, ordered.At(i)))
				}))
			secondOrdered := arg.Have(
				"the shifted block has ordered sides",
				"∀i:num. i < k ⇒ a(n + i) ≤ b(n + i)",
				Derive(func(c *Argument) {
					c.FixAs[Nat]("i")
					below := c.Assume()
					c.Show(
						"the shifted index lies below n + k",
						ByArith(below, ordered.At(c.TermAs[Nat]("n + i"))))
				}))
			preimage := arg.Have(
				"the half-open box pulls back to the rectangle of its blocks",
				"preimage_on(«joinPairs»(n, k), «joinMap»(n), euclidean_box⟨n + k⟩(a, b)) = "+
					"set_cross(euclidean_box⟨n⟩(a, b), euclidean_box⟨k⟩(λi:num. a(n + i), λi:num. b(n + i)))",
				By(At(joinPreimage, n, k, a, b)))
			rectangle := arg.Have(
				"the component box volumes multiply",
				"«joinProduct»(n, "+
					"    k, "+
					"    set_cross(euclidean_box⟨n⟩(a, b), euclidean_box⟨k⟩(λi:num. a(n + i), λi:num. b(n + i)))) = "+
					"extended_of_real(«volume»(n, a, b)) * "+
					"extended_of_real(«volume»(k, λi:num. a(n + i), λi:num. b(n + i)))",
				By(
					secondOrdered,
					firstOrdered,
					right[1].At(shiftedA, shiftedB),
					left[1].At(a, b),
					left[0],
					At(emptyMass, k),
					At(BoxBorel, n, a, b),
					product_measure.ProductMeasureRectangle.At(spaceN, borelN, massN, massK, boxN, boxK)))
			arg.Show(
				"the product of the two blocks is the volume of the box",
				Simp(Fwd(measure_space.PushforwardMeasureDef)),
				preimage.Rw(),
				rectangle.Rw(),
				By(
					firstOrdered,
					BoxVolumeNonneg.At(n, a, b),
					extended_nonneg_real.OfRealMul.At(arg.TermAs[Real]("«volume»(n, a, b)"),
						arg.TermAs[Real]("«volume»(k, λi:num. a(n + i), λi:num. b(n + i))")),
					ProductBelowSplit.At(n, arg.TermAs[vector]("λi:num. b(i) - a(i)"), k)))
		})

		joinPreserves := ctx.Lemma("∀n k:num. "+
			"    measure_preserving(«joinPairs»(n, k), "+
			"        «joinEvents»(n, k), "+
			"        «joinProduct»(n, k), "+
			"        «space»(n + k), "+
			"        «borel»(n + k), "+
			"        product_lebesgue(n + k), "+
			"        «joinMap»(n))",
			func(a *Argument, n, k *Expr[Nat]) {
				nk := a.TermAs[Nat]("n + k")
				push := a.TermAs[vectorMeasure]("«joinPush»(n, k)")
				a.Show(
					"the join is measurable and carries the product measure to Lebesgue measure",
					Unfold(measure_space.MeasurePreservingDef),
					SplitConj(
						Case(
							"the join is measurable",
							Cite(joinMeasurable, n, k)),
						Case(
							"each Borel set has the product measure of its preimage",
							Derive(func(b *Argument) {
								E := b.FixAs[Set[vector]]("E")
								inBorel := b.Assume()
								equal := b.Have(
									"the two box-volume measures agree on the Borel sets",
									"product_lebesgue(n + k, E) = «joinPush»(n, k, E)",
									By(
										inBorel,
										ProductLebesgueBoxVolume.At(nk),
										At(joinPushMeasure, n, k),
										At(joinVolume, n, k),
										BoxVolumeMeasureDef,
										BoxMeasureUnique.At(nk, b.TermAs[vectorMeasure]("product_lebesgue(n + k)"), push, E)))
								b.Show(
									"the pushed measure reads the preimage",
									By(
										equal,
										measure_space.PushforwardMeasureDef.At(
											b.TermAs[Set[vectorPair]]("«joinPairs»(n, k)"),
											b.TermAs[Fun[Set[vectorPair], ExtendedNonnegReal]]("«joinProduct»(n, k)"),
											b.TermAs[Fun[vectorPair, vector]]("«joinMap»(n)"), E)))
							}))))
			})

		return ctx.Theorem(headline, func(
			a *Argument,
			n, k *Expr[Nat],
			f *Arrow[vector, Real],
			integrable Fact,
		) {
			nk := a.TermAs[Nat]("n + k")
			pairs := a.TermAs[Set[vectorPair]]("«joinPairs»(n, k)")
			events := a.TermAs[Set[Set[vectorPair]]]("«joinEvents»(n, k)")
			product := a.TermAs[Fun[Set[vectorPair], ExtendedNonnegReal]]("«joinProduct»(n, k)")
			joinMap := a.TermAs[Fun[vectorPair, vector]]("«joinMap»(n)")
			space := a.TermAs[Set[vector]]("«space»(n + k)")
			borel := a.TermAs[Set[Set[vector]]]("«borel»(n + k)")
			mass := a.TermAs[vectorMeasure]("product_lebesgue(n + k)")
			fMeasurable := a.Have(
				"the integrand is measurable",
				"real_measurable(«space»(n + k), «borel»(n + k), f)",
				By(integrable, measure_integral.RealIntegrableDef.At(space, borel, mass, f)))
			pulled := a.Conjuncts(
				GroupPremises(
					At(joinPreserves, n, k),
					a.Unfolded(ProductLebesgueBoxVolume.At(nk), BoxVolumeMeasureDef),
					At(joinProductMeasure, n, k),
					fMeasurable,
					measure_integral.RealIntegralPushforward.At(
						pairs, events, product, space, borel, mass, joinMap, f)),
				"the pulled-back integrand is integrable exactly when the integrand is",
				"its integral equals the integral on the joined space")
			iterated := a.Have(
				"binary Fubini integrates the second block first",
				"measure_integral(«joinPairs»(n, k), "+
					"    «joinEvents»(n, k), "+
					"    «joinProduct»(n, k), "+
					"    λp:prod(num → real, num → real). f(«joinMap»(n, p))) = "+
					"measure_integral(«space»(n), "+
					"    «borel»(n), "+
					"    product_lebesgue(n), "+
					"    λy:(num → real). "+
					"        measure_integral(«space»(k), "+
					"            «borel»(k), "+
					"            product_lebesgue(k), "+
					"            λx:(num → real). f(«join»(n, y, x))))",
				By(
					integrable,
					pulled[0],
					ProductLebesgueSigmaFinite.At(n),
					ProductLebesgueSigmaFinite.At(k),
					product_measure.ProductIntegral.At(
						a.TermAs[Set[vector]]("«space»(n)"), a.TermAs[Set[Set[vector]]]("«borel»(n)"),
						a.TermAs[vectorMeasure]("product_lebesgue(n)"), a.TermAs[Set[vector]]("«space»(k)"),
						a.TermAs[Set[Set[vector]]]("«borel»(k)"), a.TermAs[vectorMeasure]("product_lebesgue(k)"),
						a.TermAs[Fun2[vector, vector, Real]]("λy x:(num → real). f(«join»(n, y, x))"))))
			a.Show(
				"transfer the iterated integral to the full coordinate space",
				By(iterated, pulled[1]))
		})
	}),
})}
