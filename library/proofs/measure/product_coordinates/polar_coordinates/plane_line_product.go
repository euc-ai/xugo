package polar_coordinates

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_product"
	"github.com/euc-ai/xugo/library/proofs/measure/borel_function"
	"github.com/euc-ai/xugo/library/proofs/measure/measure_space"
	"github.com/euc-ai/xugo/library/proofs/measure/product_coordinates/product_coordinates"
	"github.com/euc-ai/xugo/library/proofs/measure/product_measure"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/real/extended_nonneg_real"
	"github.com/euc-ai/xugo/library/proofs/real/lebesgue_measure"
	"github.com/euc-ai/xugo/library/proofs/real/real_topology"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/measurable_space"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/proofs/sets/set_product"
	"github.com/euc-ai/xugo/library/proofs/vector/euclidean_topology"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_space"
	"github.com/euc-ai/xugo/library/registry"
)

// PlanarLineProduct — the embedding (s, t) ↦ (s, t, 0, …) of ℝ × ℝ into the
// plane is measurable from the product of the Borel σ-algebras, and it
// carries the product of two copies of Borel Lebesgue measure to planar
// Lebesgue measure. A box of the plane pulls back to the rectangle of its two
// sides, measured by the product of their lengths, and two measures agreeing
// on the boxes agree on the Borel sets.
var PlanarLineProduct = planarLineProductThm{family.Add(registry.ProofEntry{
	Name: "PlanarLineProduct",
	Key:  "prop_a002a38734ff293",
	Build: family.Sections(Statement{
		Conclusion: "measure_preserving(set_cross(𝕌⟨A:real⟩, 𝕌⟨A:real⟩), " +
			"    «events», " +
			"    «mass», " +
			"    «space»(2), " +
			"    «borel»(2), " +
			"    product_lebesgue(2), " +
			"    «embed»)",
		Abbrev: Abbrev{
			{Name: "events", Text: "product_sigma(𝕌⟨A:real⟩, " +
				"    borel_sets(real_topology), " +
				"    𝕌⟨A:real⟩, " +
				"    borel_sets(real_topology))"},
			{Name: "mass", Text: "product_measure(𝕌⟨A:real⟩, " +
				"    borel_sets(real_topology), " +
				"    lebesgue_outer_measure, " +
				"    lebesgue_outer_measure)"},
			{Name: "embed", Text: "λp:prod(real, real). λi:num. COND(i = 0, fst(p), COND(i = 1, snd(p), &0))"},
			{Name: "space", Text: "λn:num. {x:num → real | vec⟨n⟩(real_of_num(0), x)}"},
			{Name: "borel", Text: "λn:num. borel_sets(euclidean_topology(n))"},
			{Name: "boxes", Text: "λn:num. " +
				"    {s:set(num → real) | ∃a b:(num → real). s = euclidean_box⟨n⟩(a, b)}"},
			{Name: "rectangle", Text: "λa b:(num → real). set_cross(⟦a(0), b(0)⟭, ⟦a(1), b(1)⟭)"},
			{Name: "volume", Text: "λn:num. λa b:(num → real). " +
				"    real_product({i:num | i < n}, λi:num. b(i) - a(i))"},
			{Name: "push", Text: "pushforward_measure(set_cross(𝕌⟨A:real⟩, 𝕌⟨A:real⟩), «mass», «embed»)"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		type vector = Fun[Nat, Real]
		type pair = Prod[Real, Real]
		type vectorMeasure = Fun[Set[vector], ExtendedNonnegReal]
		padded, preimage := planarBoxPreimages(ctx)
		measurable := planarProductMeasurable(ctx, padded, preimage)
		transportedBoxes := planarTransportedBoxes(ctx, preimage)
		return ctx.Theorem(headline, func(a *Argument) {
			a.Show(
				"the coordinate map is measurable and preserves Borel mass",
				Unfold(measure_space.MeasurePreservingDef),
				SplitConj(
					Case(
						"the preimages of boxes give measurability",
						By(measurable)),
					Case(
						"agreement on boxes gives agreement on every Borel set",
						Derive(func(b *Argument) {
							E := b.FixAs[Set[vector]]("E")
							borel := b.Assume()
							two := b.TermAs[Nat]("2")
							line := b.TermAs[Set[Real]]("𝕌")
							lineBorel := b.TermAs[Set[Set[Real]]]("borel_sets(real_topology)")
							length := b.TermAs[Fun[Set[Real], ExtendedNonnegReal]]("lebesgue_outer_measure")
							pairs := b.TermAs[Set[pair]]("set_cross(𝕌⟨A:real⟩, 𝕌⟨A:real⟩)")
							events := b.TermAs[Set[Set[pair]]]("«events»")
							mass := b.TermAs[Fun[Set[pair], ExtendedNonnegReal]]("«mass»")
							plane := b.TermAs[Fun[pair, vector]]("«embed»")
							pushed := b.TermAs[vectorMeasure]("«push»")
							target := b.TermAs[vectorMeasure]("product_lebesgue(2)")
							space := b.TermAs[Set[vector]]("«space»(2)")
							planeBorel := b.TermAs[Set[Set[vector]]]("«borel»(2)")
							product := b.Have(
								"the two Borel line measures give a product measure",
								"measure_on(set_cross(𝕌⟨A:real⟩, 𝕌⟨A:real⟩), «events», «mass»)",
								By(
									product_coordinates.BorelLebesgueMeasure,
									product_coordinates.BorelLebesgueSigmaFinite,
									product_measure.ProductMeasureOn.At(line, lineBorel, length, line, lineBorel, length)))
							transported := b.Have(
								"the transported line product is a Borel measure",
								"measure_on(«space»(2), «borel»(2), «push»)",
								By(
									product,
									product_coordinates.BorelSetsSigmaAlgebra.At(two),
									measurable,
									measure_space.PushforwardMeasure.At(pairs, events, mass, space, planeBorel, plane)))
							agree := b.Have(
								"the transported product assigns the same mass to E",
								"product_lebesgue(2, E) = «push»(E)",
								By(
									product_coordinates.ProductLebesgueBoxVolume.At(two),
									transported,
									transportedBoxes,
									product_coordinates.BoxVolumeMeasureDef,
									borel,
									product_coordinates.BoxMeasureUnique.At(two, target, pushed, E)))
							b.Show(
								"the transported mass is the product mass of the preimage",
								By(agree, measure_space.PushforwardMeasureDef.At(pairs, mass, plane, E)))
						}))))
		})
	}),
})}

func planarBoxPreimages(ctx *Script) (padded, preimage *GoalStackNode) {
	type vector = Fun[Nat, Real]
	type pair = Prod[Real, Real]
	padded = ctx.Lemma("∀p:prod(real, real). vec⟨2⟩(&0, «embed»(p))", func(a *Argument, p *Expr[pair]) {
		a.Do(Unfold(vec_space.VecDef))
		a.FixAs[Nat]("i")
		beyond := a.Assume()
		a.Show(
			"every index beyond the two coordinates has value zero",
			ByArith(beyond))
	})
	bounds := ctx.Lemma("∀a b:(num → real). ∀p:prod(real, real). "+
		"    (∀i:num. i < 2 ⇒ a(i) ≤ «embed»(p, i) ∧ «embed»(p, i) < b(i)) ⇔ "+
		"    (a(0) ≤ fst(p) ∧ fst(p) < b(0)) ∧ (a(1) ≤ snd(p) ∧ snd(p) < b(1))",
		func(arg *Argument, a, b *Expr[vector], p *Expr[pair]) {
			arg.Iff()
			arg.Forward(
				"read the bounds at the two active indices",
				func(c *Argument, all Fact) {
					c.Show(
						"the two components satisfy their interval bounds",
						ByArith(all.At(c.TermAs[Nat]("0")), all.At(c.TermAs[Nat]("1"))))
				})
			arg.Backward(
				"the two interval bounds cover every active index",
				func(c *Argument, sides Fact) {
					c.FixAs[Nat]("i")
					active := c.Assume()
					c.Cases(c.Term("i = 0"))
					c.When(
						"index zero gives the first coordinate",
						func(d *Argument, first Fact) {
							d.Show(
								"the first interval supplies both bounds",
								ByArith(first, sides))
						})
					c.Otherwise(
						"the only other active index is one",
						func(d *Argument, other Fact) {
							d.Show(
								"the second interval supplies both bounds",
								ByArith(other, active, sides))
						})
				})
		})
	preimage = ctx.Lemma("∀a b:(num → real). "+
		"    preimage_on(set_cross(𝕌⟨A:real⟩, 𝕌⟨A:real⟩), «embed», euclidean_box⟨2⟩(a, b)) = "+
		"    «rectangle»(a, b)",
		func(arg *Argument, a, b *Expr[vector]) {
			arg.Do(Simp(Fwd(functions.PreimageOnDef), Fwd(set_basic.Extension)))
			p := arg.FixAs[pair]("p")
			line := arg.TermAs[Set[Real]]("𝕌")
			inPairs := arg.Have(
				"the pair lies in the product of the two lines",
				"p ∈ set_cross(𝕌⟨A:real⟩, 𝕌⟨A:real⟩)",
				BySets(set_product.InCrossProjections.At(line, line, p)))
			mapped := arg.Have(
				"membership in the preimage gives precisely the active coordinate bounds",
				"p ∈ "+
					"{q:prod(real, real) | "+
					"    q ∈ set_cross(𝕌⟨A:real⟩, 𝕌⟨A:real⟩) ∧ «embed»(q) ∈ euclidean_box⟨2⟩(a, b)} ⇔ "+
					"(∀i:num. i < 2 ⇒ a(i) ≤ «embed»(p, i) ∧ «embed»(p, i) < b(i))",
				Derive(func(c *Argument) {
					c.Iff()
					c.Forward(
						"a preimage point satisfies all the box bounds",
						func(d *Argument, inside Fact) {
							d.Show(
								"read the coordinate bounds of the image point",
								BySets(d.Simplified(inside, Fwd(euclidean_topology.BoxDef))))
						})
					c.Backward(
						"the bounds and padding put the image in the box",
						func(d *Argument, all Fact) {
							d.Show(
								"the pair is in the domain and its image is in the box",
								Simp(Fwd(euclidean_topology.BoxDef)),
								BySets(all, inPairs, At(padded, p)))
						})
				}))
			rectangular := arg.Have(
				"membership in the rectangle means membership in both intervals",
				"p ∈ «rectangle»(a, b) ⇔ (a(0) ≤ fst(p) ∧ fst(p) < b(0)) ∧ (a(1) ≤ snd(p) ∧ snd(p) < b(1))",
				Simp(Fwd(set_product.InCrossProjections), Fwd(real_topology.ClosedOpenIntervalMembership)),
				ByArith())
			arg.Show(
				"the active coordinate bounds are exactly the rectangle bounds",
				By(mapped, rectangular, At(bounds, a, b, p)))
		})
	return
}

func planarProductMeasurable(
	ctx *Script,
	padded, preimage *GoalStackNode,
) *GoalStackNode {
	type vector = Fun[Nat, Real]
	type pair = Prod[Real, Real]
	return ctx.Lemma("measurable_map(set_cross(𝕌⟨A:real⟩, 𝕌⟨A:real⟩), "+
		"    «events», "+
		"    «space»(2), "+
		"    «borel»(2), "+
		"    «embed»)", func(a *Argument) {
		line := a.TermAs[Set[Real]]("𝕌")
		lineBorel := a.TermAs[Set[Set[Real]]]("borel_sets(real_topology)")
		pairs := a.TermAs[Set[pair]]("set_cross(𝕌⟨A:real⟩, 𝕌⟨A:real⟩)")
		events := a.TermAs[Set[Set[pair]]]("«events»")
		plane := a.TermAs[Fun[pair, vector]]("«embed»")
		space := a.TermAs[Set[vector]]("«space»(2)")
		boxes := a.TermAs[Set[Set[vector]]]("«boxes»(2)")
		product := measurable_space.ProductSigmaProjections.At(line, lineBorel, line, lineBorel)
		sigma := a.Have(
			"the product events form a σ-algebra",
			"sigma_algebra_on(set_cross(𝕌⟨A:real⟩, 𝕌⟨A:real⟩), «events»)",
			By(borel_function.LineBorelSigmaAlgebra, product))
		inside := a.Have(
			"each generating box is a subset of the padded plane",
			"«boxes»(2) ⊆ {t:set(num → real) | t ⊆ «space»(2)}",
			Simp(Fwd(euclidean_topology.BoxDef)),
			SetTac())
		lands := a.Have(
			"each image point is a padded vector",
			"image(«embed», set_cross(𝕌⟨A:real⟩, 𝕌⟨A:real⟩)) ⊆ «space»(2)",
			Simp(Fwd(set_image.ImageSubsetIff)),
			Derive(func(b *Argument) {
				p := b.FixAs[pair]("p")
				b.Assume()
				b.Show(
					"the image has zero tail",
					BySets(At(padded, p)))
			}))
		rectangles := a.Have(
			"products of Borel intervals are product events",
			Statement{
				Binders: "∀s t:set(real).",
				Hypotheses: []string{
					"s ∈ borel_sets(real_topology)",
					"t ∈ borel_sets(real_topology)",
				},
				Conclusion: "set_cross(s, t) ∈ «events»",
			},
			By(borel_function.LineBorelSigmaAlgebra, product))
		boxPreimages := a.Have(
			"every generating box pulls back to a product event",
			Statement{
				Binders:    "∀t:set(num → real).",
				Hypotheses: []string{"t ∈ «boxes»(2)"},
				Conclusion: "preimage_on(set_cross(𝕌⟨A:real⟩, 𝕌⟨A:real⟩), «embed», t) ∈ «events»",
			},
			Derive(func(b *Argument) {
				b.FixAs[Set[vector]]("t")
				inBoxes := b.Assume()
				lower, upper, box := b.Obtain2As[vector, vector](
					"choose the corners of the generating box",
					"∃l u:(num → real). t = euclidean_box⟨2⟩(l, u)",
					Named("l", "u"),
					By(inBoxes, set_basic.ComprehensionSpecDef))
				first := b.TermAs[Set[Real]]("⟦l(0), u(0)⟭")
				second := b.TermAs[Set[Real]]("⟦l(1), u(1)⟭")
				b.Show(
					"the box pulls back to the rectangle of its two Borel intervals",
					By(
						box,
						At(preimage, lower, upper),
						rectangles.At(first, second),
						product_coordinates.HalfOpenIntervalBorel.At(b.TermAs[Real]("l(0)"), b.TermAs[Real]("u(0)")),
						product_coordinates.HalfOpenIntervalBorel.At(b.TermAs[Real]("l(1)"), b.TermAs[Real]("u(1)"))))
			}))
		generated := a.Have(
			"the map is measurable for the σ-algebra generated by the boxes",
			"measurable_map(set_cross(𝕌⟨A:real⟩, 𝕌⟨A:real⟩), "+
				"    «events», "+
				"    «space»(2), "+
				"    generated_sigma(«space»(2), «boxes»(2)), "+
				"    «embed»)",
			By(
				sigma,
				inside,
				lands,
				boxPreimages,
				measurable_space.MeasurableGenerated.At(pairs, events, space, boxes, plane)))
		a.Show(
			"the generated σ-algebra is the Borel σ-algebra",
			By(generated, product_coordinates.BorelBoxes.At(a.TermAs[Nat]("2"))))
	})
}

func planarTransportedBoxes(
	ctx *Script,
	preimage *GoalStackNode,
) *GoalStackNode {
	type vector = Fun[Nat, Real]
	type pair = Prod[Real, Real]
	volume := ctx.Lemma("∀a b:(num → real). «volume»(2, a, b) = (b(0) - a(0)) * (b(1) - a(1))",
		func(arg *Argument, a, b *Expr[vector]) {
			factors := real_product.BelowClauses.At(arg.TermAs[vector]("λi:num. b(i) - a(i)"))
			first := arg.Have(
				"the first factor is the length in coordinate zero",
				"«volume»(1, a, b) = b(0) - a(0)",
				ByArith(factors, nat_arith.OneIsSucZero))
			arg.Show(
				"multiplying by the second factor gives the two-dimensional volume",
				ByArith(first, factors, nat_arith.Two))
		})
	return ctx.Lemma(Statement{
		Binders:    "∀a b:(num → real).",
		Hypotheses: []string{"∀i:num. i < 2 ⇒ a(i) ≤ b(i)"},
		Conclusion: "«push»(euclidean_box⟨2⟩(a, b)) = extended_of_real(«volume»(2, a, b))",
	}, func(arg *Argument, a, b *Expr[vector], ordered Fact) {
		al, au := arg.TermAs[Real]("a(0)"), arg.TermAs[Real]("b(0)")
		bl, bu := arg.TermAs[Real]("a(1)"), arg.TermAs[Real]("b(1)")
		first := arg.TermAs[Set[Real]]("⟦a(0), b(0)⟭")
		second := arg.TermAs[Set[Real]]("⟦a(1), b(1)⟭")
		firstLength, secondLength := arg.TermAs[Real]("b(0) - a(0)"), arg.TermAs[Real]("b(1) - a(1)")
		line := arg.TermAs[Set[Real]]("𝕌")
		lineBorel := arg.TermAs[Set[Set[Real]]]("borel_sets(real_topology)")
		length := arg.TermAs[Fun[Set[Real], ExtendedNonnegReal]]("lebesgue_outer_measure")
		zeroOrdered := arg.Have(
			"the first side is ordered",
			"a(0) ≤ b(0)",
			ByArith(ordered.At(arg.TermAs[Nat]("0"))))
		oneOrdered := arg.Have(
			"the second side is ordered",
			"a(1) ≤ b(1)",
			ByArith(ordered.At(arg.TermAs[Nat]("1"))))
		rectangle := arg.Have(
			"the rectangle mass multiplies the two interval lengths",
			"«mass»(«rectangle»(a, b)) = extended_of_real(b(0) - a(0)) * extended_of_real(b(1) - a(1))",
			By(
				zeroOrdered,
				oneOrdered,
				product_coordinates.BorelLebesgueMeasure,
				lebesgue_measure.OuterMeasureEmpty,
				product_coordinates.HalfOpenIntervalBorel.At(al, au),
				product_coordinates.HalfOpenIntervalLength.At(al, au),
				product_coordinates.HalfOpenIntervalLength.At(bl, bu),
				product_measure.ProductMeasureRectangle.At(line, lineBorel, length, length, first, second)))
		nonnegative := arg.Have(
			"the first interval length is nonnegative",
			"&0 ≤ b(0) - a(0)",
			ByArith(zeroOrdered))
		transported := arg.Have(
			"the transported box has the mass of its preimage rectangle",
			"«push»(euclidean_box⟨2⟩(a, b)) = «mass»(«rectangle»(a, b))",
			By(
				At(preimage, a, b),
				measure_space.PushforwardMeasureDef.At(
					arg.TermAs[Set[pair]]("set_cross(𝕌⟨A:real⟩, 𝕌⟨A:real⟩)"),
					arg.TermAs[Fun[Set[pair], ExtendedNonnegReal]]("«mass»"),
					arg.TermAs[Fun[pair, vector]]("«embed»"),
					arg.TermAs[Set[vector]]("euclidean_box⟨2⟩(a, b)"))))
		arg.Show(
			"the embedded product is the box volume",
			By(
				rectangle,
				nonnegative,
				transported,
				At(volume, a, b),
				extended_nonneg_real.OfRealMul.At(firstLength, secondLength)))
	})
}
