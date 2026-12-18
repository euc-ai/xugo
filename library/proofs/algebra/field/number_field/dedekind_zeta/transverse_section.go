package dedekind_zeta

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/unit_theorem"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_product"
	"github.com/euc-ai/xugo/library/proofs/measure/measure_space"
	"github.com/euc-ai/xugo/library/proofs/measure/product_coordinates"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_monus"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/real/extended_nonneg_real"
	"github.com/euc-ai/xugo/library/proofs/real/real_sgn_abs"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinal"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/measurable_space"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/proofs/topology/borel_space"
	"github.com/euc-ai/xugo/library/proofs/topology/real_valued"
	"github.com/euc-ai/xugo/library/proofs/vector/euclidean_topology"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_space"
	"github.com/euc-ai/xugo/library/registry"
)

// UnitStripTransverseSection — the transverse section of a unit strip B ⊆ ℝ^{k+1},
// the y ∈ ℝᵏ with (0, y) ∈ B, is a Borel set of finite positive measure, and a
// point x of ℝ^{k+1} lies in B exactly when its transverse coordinates
// x(i + 1) − x(0) lie in the section. B is invariant under adding a constant to
// every coordinate, which gives the membership; it is bounded across, which bounds
// the section; and the transverse projections of the unit logarithm shifts are
// countably many translates covering ℝᵏ, which makes its measure positive.
var UnitStripTransverseSection = unitStripTransverseSectionThm{family.Add(registry.ProofEntry{
	Name: "UnitStripTransverseSection",
	Key:  "prop_928ea14253f49546",
	Build: family.Sections(Statement{
		Binders:    "∀K:field_ops(complex). ∀k:num. ∀u:(num → complex → complex). ∀B:set(num → real).",
		Hypotheses: []string{"nf_host(K)", "nf_unit_strip(K, suc(k), u, nf_units(K), B)"},
		Conclusion: "«transverseSection» ∈ borel_sets(euclidean_topology(k)) ∧ " +
			"product_lebesgue(k, «transverseSection») ≠ extended_infinity ∧ " +
			"&0 < extended_to_real(product_lebesgue(k, «transverseSection»)) ∧ " +
			"(∀x:(num → real). " +
			"    x ∈ {x:num → real | vec⟨suc(k)⟩(&0, x)} ⇒ " +
			"    (x ∈ B ⇔ (λi:num. «transverseProject»(x, i)) ∈ «transverseSection»))",
		Abbrev: Abbrev{
			{Name: "plusShift", Text: "λd x:(num → real). vec_add(real_add, x, d)"},
			{Name: "transverseEmbed", Text: "λy:(num → real). λi:num. COND(i = 0 ∨ suc(k) ≤ i, &0, y(i-1))"},
			{Name: "transverseSection", Text: "preimage_on({x:num → real | vec⟨k⟩(&0,x)}, " +
				"    «transverseEmbed», " +
				"    B)"},
			{Name: "transverseProject", Text: "λx:(num → real). λi:num. COND(i < k, x(suc(i)) - x(0), &0)"},
			{Name: "logShift", Text: "λa:complex. λi:num. COND(i < suc(k), log(|u(i, a)|), &0)"},
			{Name: "unitShifts", Text: "image(«logShift», nf_units(K))"},
			{Name: "projectedShifts", Text: "image(«transverseProject», «unitShifts»)"},
			{Name: "box", Text: "euclidean_box⟨k⟩(λi:num. -(|R| + &1), λi:num. |R| + &1)"},
			{Name: "boxVolume", Text: "Π_{i<k} ((λi:num. |R| + &1)(i) - (λi:num. -(|R| + &1))(i))"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		// A Borel set of ℝ^{k+1} bounded across by R has a Borel transverse section of
		// finite measure: the embedding y ↦ (0, y) is continuous, and the section lies
		// in the box of half-width |R| + 1.
		sectionFinite := ctx.Lemma(Statement{
			Binders: "∀k:num. ∀B:set(num → real). ∀R:real.",
			Hypotheses: []string{
				"B ∈ borel_sets(euclidean_topology(suc(k)))",
				"∀x:(num → real). ∀i j:num. x ∈ B ∧ i < suc(k) ∧ j < suc(k) ⇒ |x(i) - x(j)| ≤ R",
			},
			Conclusion: "«transverseSection» ∈ borel_sets(euclidean_topology(k)) ∧ " +
				"product_lebesgue(k, «transverseSection») ≠ extended_infinity",
		}, func(
			a *Argument,
			k *Expr[Nat],
			B *Expr[Set[Fun[Nat, Real]]],
			R *Expr[Real],
			borelB, spread Fact,
		) {
			type point = Fun[Nat, Real]
			size := a.TermAs[Nat]("suc(k)")
			topology := a.TermAs[Set[Set[point]]]("euclidean_topology(k)")
			sizeTopology := a.TermAs[Set[Set[point]]]("euclidean_topology(suc(k))")
			embed := a.TermAs[Fun2[point, Nat, Real]]("«transverseEmbed»")
			space := a.TermAs[Set[point]]("{x:num → real | vec⟨k⟩(&0, x)}")
			borel := a.TermAs[Set[Set[point]]]("borel_sets(euclidean_topology(k))")
			isTopology := a.Have(
				"the Euclidean topology on ℝᵏ is a topology",
				"is_topology(euclidean_topology(k))",
				By(At(euclidean_topology.EuclideanTopology, k)))
			whole := a.Have(
				"whose points are ℝᵏ",
				"⋃euclidean_topology(k) = {x:num → real | vec⟨k⟩(&0, x)}",
				By(At(euclidean_topology.EuclideanSpace, k)))
			sizeIsTopology := a.Have(
				"and so on ℝ^{k+1}",
				"is_topology(euclidean_topology(suc(k)))",
				By(At(euclidean_topology.EuclideanTopology, size)))
			sizeWhole := a.Have(
				"whose points are ℝ^{k+1}",
				"⋃euclidean_topology(suc(k)) = {x:num → real | vec⟨suc(k)⟩(&0, x)}",
				By(At(euclidean_topology.EuclideanSpace, size)))
			embedded := a.Have(
				"the embedding sends ℝᵏ into ℝ^{k+1}",
				"∀x:(num → real). x ∈ ⋃euclidean_topology(k) ⇒ vec⟨suc(k)⟩(&0, «transverseEmbed»(x))",
				Derive(func(b *Argument) {
					b.FixAs[point]("x")
					b.Assume()
					b.Show(
						"its coordinates vanish from k + 1 on",
						By(vec_space.VecDef))
				}))
			coordinates := a.Have(
				"each coordinate of the embedding is continuous",
				Statement{
					Binders:    "∀i:num.",
					Hypotheses: []string{"i < suc(k)"},
					Conclusion: "continuous_map(euclidean_topology(k), " +
						"    real_topology, " +
						"    λy:(num → real). COND(i = 0 ∨ suc(k) ≤ i, &0, y(i - 1)))",
				},
				Derive(func(b *Argument) {
					b.FixAs[Nat]("i")
					iBelow := b.Assume()
					b.Cases(b.Term("i = 0"))
					b.When(
						"coordinate 0 is the constant 0",
						func(c *Argument, iZero Fact) {
							constant := c.Have(
								"the coordinate is the constant function 0",
								"(λy:(num → real). COND(i = 0 ∨ suc(k) ≤ i, &0, y(i - 1))) = λy:(num → real). &0",
								By(iBelow, iZero, nat_order.NotLessThan))
							c.Show(
								"a constant is continuous",
								By(
									isTopology,
									constant,
									At(real_valued.ContinuousRealConstant.Inst[point](), topology, c.TermAs[Real]("&0"))))
						})
					b.Otherwise(
						"coordinate i > 0 below k + 1 is the coordinate i − 1 of ℝᵏ",
						func(c *Argument, iNonzero Fact) {
							projection := c.Have(
								"the coordinate is the projection to coordinate i − 1",
								"(λy:(num → real). COND(i = 0 ∨ suc(k) ≤ i, &0, y(i - 1))) = λy:(num → real). y(i - 1)",
								By(iNonzero, iBelow, nat_order.NotLessThan))
							c.Show(
								"a coordinate projection is continuous",
								By(isTopology, projection, At(euclidean_topology.CoordinateContinuous, k, c.TermAs[Nat]("i - 1"))))
						})
				}))
			continuous := a.Have(
				"so the embedding is continuous",
				"continuous_map(euclidean_topology(k), euclidean_topology(suc(k)), «transverseEmbed»)",
				By(
					isTopology,
					embedded,
					coordinates,
					At(euclidean_topology.ContinuousIffCoordinates.Inst[point](), size, topology, embed)))
			borelMap := a.Have(
				"and Borel measurable",
				"borel_map(euclidean_topology(k), euclidean_topology(suc(k)), «transverseEmbed»)",
				By(
					isTopology,
					sizeIsTopology,
					continuous,
					At(
						borel_space.ContinuousMapBorel.Inst(TypeBinder.BindA[point](), TypeBinder.BindB[point]()),
						topology,
						sizeTopology,
						embed)))
			sectionBorel := a.Have(
				"so the section, the preimage of B, is Borel",
				"«transverseSection» ∈ borel_sets(euclidean_topology(k))",
				By(
					whole,
					sizeWhole,
					borelB,
					borelMap,
					At(
						borel_space.BorelMapDef.Inst(TypeBinder.BindA[point](), TypeBinder.BindB[point]()),
						topology,
						sizeTopology,
						embed),
					At(
						measurable_space.MeasurableMapDef.Inst(TypeBinder.BindA[point](), TypeBinder.BindB[point]()),
						space,
						borel,
						a.TermAs[Set[point]]("{x:num → real | vec⟨suc(k)⟩(&0, x)}"),
						a.TermAs[Set[Set[point]]]("borel_sets(euclidean_topology(suc(k)))"),
						embed)))
			ordered := a.Have(
				"the box of half-width |R| + 1 has its lower corner below its upper one",
				"∀i:num. i < k ⇒ (λi:num. -(|R| + &1))(i) ≤ (λi:num. |R| + &1)(i)",
				ByArith(Normalized, real_sgn_abs.AbsNonneg))
			box := a.Have(
				"so the box is Borel with measure its volume",
				"«box» ∈ borel_sets(euclidean_topology(k)) ∧ "+
					"product_lebesgue(k, «box») = extended_of_real(«boxVolume»)",
				By(
					ordered,
					At(
						product_coordinates.BoxMeasure,
						k,
						a.TermAs[point]("λi:num. -(|R| + &1)"),
						a.TermAs[point]("λi:num. |R| + &1"))))
			pointsInBox := a.Have(
				"every point of the section lies in the box",
				"∀y:(num → real). y ∈ «transverseSection» ⇒ y ∈ «box»",
				Derive(func(b *Argument) {
					b.FixAs[point]("y")
					inSection := b.Assume()
					membership := b.Have(
						"y is a vector of ℝᵏ whose embedding lies in B",
						"vec⟨k⟩(&0, y) ∧ «transverseEmbed»(y) ∈ B",
						BySets(Normalized, inSection))
					bounds := b.Have(
						"each coordinate y(i) lies within |R| + 1 of 0",
						"∀i:num. i < k ⇒ (λi:num. -(|R| + &1))(i) ≤ y(i) ∧ y(i) < (λi:num. |R| + &1)(i)",
						Derive(func(c *Argument) {
							c.FixAs[Nat]("i")
							iBelow := c.Assume()
							indices := c.Have(
								"coordinates suc(i) and 0 of the embedding lie below k + 1",
								"suc(i) < suc(k) ∧ 0 < suc(k) ∧ suc(i) ≠ 0 ∧ suc(i) - 1 = i",
								ByArith(Normalized, iBelow, nat_monus.SucSubOne))
							spreadAtI := c.Have(
								"so the embedding's coordinates suc(i) and 0 lie within R",
								"|COND(suc(i) = 0 ∨ suc(k) ≤ suc(i), &0, y(suc(i) - 1)) - "+
									"    COND(0 = 0 ∨ suc(k) ≤ 0, &0, y(0 - 1))| ≤ "+
									"R",
								By(spread, indices, membership))
							coordinate := c.Have(
								"they are y(i) and 0, so |y(i)| ≤ R",
								"|y(i)| ≤ R",
								ByArith(Normalized, spreadAtI, indices, nat_order.NotLessThan))
							c.Show(
								"which puts y(i) strictly inside the box",
								ByArith(Normalized, coordinate, real_sgn_abs.AbsBounds, real_sgn_abs.AbsDominates))
						}))
					b.Show(
						"so y lies in the box",
						Simp(Fwd(euclidean_topology.BoxDef)),
						BySets(bounds, membership))
				}))
			sectionInBox := a.Have(
				"so the section lies in the box",
				"«transverseSection» ⊆ «box»",
				BySets(pointsInBox))
			monotone := a.Have(
				"so its measure is at most that of the box",
				"product_lebesgue(k, «transverseSection») ≤ product_lebesgue(k, «box»)",
				By(
					sectionBorel,
					sectionInBox,
					box,
					At(product_coordinates.ProductLebesgueMeasureOn, k),
					At(
						measure_space.MeasureMono.Inst[point](),
						space,
						borel,
						a.Term("product_lebesgue(k)"),
						a.TermAs[Set[point]]("«transverseSection»"),
						a.TermAs[Set[point]]("«box»"))))
			sides := a.Have(
				"the sides of the box are nonnegative",
				"∀i:num. i ∈ {i:num | i < k} ⇒ &0 ≤ (λi:num. (λi:num. |R| + &1)(i) - (λi:num. -(|R| + &1))(i))(i)",
				Derive(func(b *Argument) {
					b.FixAs[Nat]("i")
					b.Assume()
					b.Show(
						"each side is 2(|R| + 1)",
						ByArith(Normalized, real_sgn_abs.AbsNonneg))
				}))
			volume := a.Have(
				"so the volume of the box is nonnegative",
				"&0 ≤ «boxVolume»",
				By(
					sides,
					At(
						real_product.Nonneg.Inst[Nat](),
						a.TermAs[Set[Nat]]("{i:num | i < k}"),
						a.TermAs[Fun[Nat, Real]]("λi:num. (λi:num. |R| + &1)(i) - (λi:num. -(|R| + &1))(i)"))))
			boundedMeasure := a.Have(
				"the measure of the section is at most the volume of the box",
				"product_lebesgue(k, «transverseSection») ≤ extended_of_real(«boxVolume»)",
				By(monotone, box))
			finite := a.Have(
				"so it is finite",
				"product_lebesgue(k, «transverseSection») ≠ extended_infinity",
				By(
					boundedMeasure,
					monotone,
					volume,
					At(
						extended_nonneg_real.LeOfRealFinite,
						a.Term("product_lebesgue(k, «transverseSection»)"),
						a.TermAs[Real]("«boxVolume»"))))
			a.Show(
				"the section is Borel of finite measure",
				By(finite, sectionBorel))
		})

		// The transverse coordinates of x are x(i + 1) − x(0); they are additive, they undo the
		// embedding y ↦ (0, y), and embedding them returns x less x(0) in every coordinate.
		transverseProjection := ctx.Lemma("∀k:num. ∀x y:(num → real). "+
			"    vec⟨k⟩(&0, λi:num. «transverseProject»(x, i)) ∧ "+
			"    (λi:num. «transverseProject»(«plusShift»(y, x), i)) = "+
			"    «plusShift»(λi:num. «transverseProject»(y, i), λi:num. «transverseProject»(x, i)) ∧ "+
			"    (vec⟨k⟩(&0, y) ⇒ "+
			"        (λi:num. COND(i < k, «transverseEmbed»(y, suc(i)) - «transverseEmbed»(y, 0), &0)) = "+
			"        y) ∧ "+
			"    (λi:num. COND(i = 0 ∨ suc(k) ≤ i, &0, «transverseProject»(x, i - 1))) = "+
			"    (λi:num. COND(i < suc(k), x(i) + -x(0), &0)) ∧ "+
			"    (vec⟨suc(k)⟩(&0, x) ⇒ "+
			"        (λi:num. "+
			"            COND(i < suc(k), "+
			"                (λi:num. COND(i = 0 ∨ suc(k) ≤ i, &0, «transverseProject»(x, i - 1)))(i) + "+
			"                x(0), "+
			"                &0)) = "+
			"        x)", func(
			a *Argument,
			k *Expr[Nat],
			x, y *Arrow[Nat, Real],
		) {
			padded := a.Have(
				"the transverse coordinates vanish from k on",
				"vec⟨k⟩(&0, λi:num. «transverseProject»(x, i))",
				By(vec_space.VecDef, nat_order.NotLessThan))
			additive := a.Have(
				"they are additive",
				"(λi:num. «transverseProject»(«plusShift»(y, x), i)) = "+
					"«plusShift»(λi:num. «transverseProject»(y, i), λi:num. «transverseProject»(x, i))",
				Funext(),
				Derive(func(b *Argument) {
					b.FixAs[Nat]("i")
					b.Cases(b.Term("i < k"))
					b.When(
						"below k both sides are differences of sums",
						func(c *Argument, iBelow Fact) {
							c.Show(
								"which agree",
								ByArith(Normalized, iBelow, vec_space.VecAddDef))
						})
					b.Otherwise(
						"from k on both sides are 0",
						func(c *Argument, iBeyond Fact) {
							c.Show(
								"which agree",
								ByArith(Normalized, iBeyond, vec_space.VecAddDef))
						})
				}))
			undoEmbedding := a.Have(
				"they undo the embedding of a vector of ℝᵏ",
				Statement{
					Hypotheses: []string{"vec⟨k⟩(&0, y)"},
					Conclusion: "(λi:num. COND(i < k, «transverseEmbed»(y, suc(i)) - «transverseEmbed»(y, 0), &0)) = y",
				},
				Derive(func(b *Argument) {
					yPadded := b.Assume()
					b.Show(
						"coordinate by coordinate",
						Funext(),
						Derive(func(c *Argument) {
							c.FixAs[Nat]("i")
							c.Cases(c.Term("i < k"))
							c.When(
								"below k the coordinate is y(i) − 0",
								func(d *Argument, iBelow Fact) {
									indices := d.Have(
										"suc(i) is a nonzero index below k + 1, one past i",
										"suc(i) ≠ 0 ∧ suc(i) < suc(k) ∧ ¬(suc(k) ≤ suc(i)) ∧ suc(i) - 1 = i",
										ByArith(Normalized, iBelow, nat_monus.SucSubOne))
									d.Show(
										"so it is y(i)",
										ByArith(Normalized, iBelow, indices))
								})
							c.Otherwise(
								"from k on both sides are 0",
								func(d *Argument, iBeyond Fact) {
									past := d.Have(
										"i is at least k",
										"k ≤ i",
										By(iBeyond, nat_order.NotLessThan))
									vanishing := d.Have(
										"so y(i) is 0",
										"y(i) = &0",
										By(past, yPadded, vec_space.VecDef))
									d.Show(
										"as is the cut coordinate",
										ByArith(Normalized, iBeyond, past, vanishing))
								})
						}))
				}))
			embedded := a.Have(
				"embedding them subtracts x(0) from every coordinate below k + 1",
				"(λi:num. COND(i = 0 ∨ suc(k) ≤ i, &0, «transverseProject»(x, i - 1))) = "+
					"λi:num. COND(i < suc(k), x(i) + -x(0), &0)",
				Funext(),
				Derive(func(b *Argument) {
					b.FixAs[Nat]("i")
					b.Cases(b.Term("i < suc(k)"))
					b.When(
						"below k + 1",
						func(c *Argument, iBelow Fact) {
							c.Cases(c.Term("i = 0"))
							c.When(
								"at 0 both sides are 0",
								func(d *Argument, iZero Fact) {
									d.Show(
										"x(0) less itself",
										ByArith(Normalized, iBelow, iZero))
								})
							c.Otherwise(
								"at i > 0 the embedded coordinate i − 1 is x(i) − x(0)",
								func(d *Argument, iNonzero Fact) {
									indices := d.Have(
										"i is suc(i − 1), with i − 1 below k",
										"suc(i - 1) = i ∧ i - 1 < k ∧ ¬(suc(k) ≤ i)",
										ByArith(Normalized, iNonzero, iBelow, nat_monus.SucOfSubOne))
									d.Show(
										"so both sides are x(i) − x(0)",
										ByArith(Normalized, iNonzero, iBelow, indices))
								})
						})
					b.Otherwise(
						"from k + 1 on both sides are 0",
						func(c *Argument, iBeyond Fact) {
							c.Show(
								"both cuts vanish",
								By(iBeyond, nat_order.NotLessThan))
						})
				}))
			recovered := a.Have(
				"adding x(0) back recovers a vector of ℝ^{k+1}",
				Statement{
					Hypotheses: []string{"vec⟨suc(k)⟩(&0, x)"},
					Conclusion: "(λi:num. " +
						"    COND(i < suc(k), " +
						"        (λi:num. COND(i = 0 ∨ suc(k) ≤ i, &0, «transverseProject»(x, i - 1)))(i) + x(0), " +
						"        &0)) = " +
						"x",
				},
				Derive(func(b *Argument) {
					xPadded := b.Assume()
					b.Show(
						"coordinate by coordinate",
						Funext(),
						Derive(func(c *Argument) {
							c.FixAs[Nat]("i")
							c.Cases(c.Term("i < suc(k)"))
							c.When(
								"below k + 1 the coordinate is x(i) − x(0) + x(0)",
								func(d *Argument, iBelow Fact) {
									difference := d.Have(
										"the embedded transverse coordinate is x(i) − x(0)",
										"COND(i = 0 ∨ suc(k) ≤ i, &0, COND(i - 1 < k, x(suc(i - 1)) - x(0), &0)) = x(i) + -x(0)",
										By(Normalized, iBelow, embedded))
									d.Show(
										"so it is x(i)",
										ByArith(Normalized, iBelow, difference))
								})
							c.Otherwise(
								"from k + 1 on both sides are 0",
								func(d *Argument, iBeyond Fact) {
									vanishing := d.Have(
										"x vanishes there",
										"x(i) = &0",
										By(iBeyond, xPadded, vec_space.VecDef, nat_order.NotLessThan))
									d.Show(
										"as does the cut",
										By(iBeyond, vanishing))
								})
						}))
				}))
			a.Show(
				"the five identities",
				By(additive, embedded, undoEmbedding, recovered, padded))
		})

		return ctx.Theorem(headline, func(
			a *Argument,
			K *Expr[FieldOps[Complex]],
			k *Expr[Nat],
			u *Arrow2[Nat, Complex, Complex],
			B *Expr[Set[Fun[Nat, Real]]],
			host, strip Fact,
		) {
			type point = Fun[Nat, Real]
			size := a.TermAs[Nat]("suc(k)")
			units := a.TermAs[Set[Complex]]("nf_units(K)")
			zero := a.TermAs[point]("λi:num. &0")
			project := a.TermAs[Fun2[point, Nat, Real]]("«transverseProject»")
			shifts := a.TermAs[Set[point]]("«unitShifts»")
			projected := a.TermAs[Set[point]]("«projectedShifts»")
			section := a.TermAs[Set[point]]("«transverseSection»")
			space := a.TermAs[Set[point]]("{x:num → real | vec⟨k⟩(&0, x)}")
			stripFacts := a.Have(
				"u is a chart of the places, B is Borel, and B is invariant under adding a constant below k + 1",
				"nf_arch_chart(K, suc(k), u) ∧ "+
					"B ∈ borel_sets(euclidean_topology(suc(k))) ∧ "+
					"(∀x:(num → real). ∀r:real. x ∈ B ⇒ (λi:num. COND(i < suc(k), x(i) + r, &0)) ∈ B)",
				By(strip, At(unit_theorem.NfUnitStripDef, K, size, u, units, B)))
			R, spread := a.ObtainAs[Real](
				"B is bounded across: its coordinates lie within some R of each other",
				"∃R:real. ∀x:(num → real). ∀i j:num. x ∈ B ∧ i < suc(k) ∧ j < suc(k) ⇒ |x(i) - x(j)| ≤ R",
				By(strip, At(unit_theorem.NfUnitStripDef, K, size, u, units, B)),
				Named("R"))
			finiteSection := a.Have(
				"so the section is Borel of finite measure",
				"«transverseSection» ∈ borel_sets(euclidean_topology(k)) ∧ "+
					"product_lebesgue(k, «transverseSection») ≠ extended_infinity",
				By(spread, stripFacts, At(sectionFinite, k, B, R)))
			unitTranslates := a.Have(
				"every point has a unit translate in B",
				"∀x:(num → real). ∃a:complex. "+
					"    a ∈ nf_units(K) ∧ (λi:num. COND(i < suc(k), x(i) + log(|u(i, a)|), &0)) ∈ B",
				By(strip, At(unit_theorem.NfUnitStripDef, K, size, u, units, B)))
			countableShifts := a.Have(
				"the logarithmic unit shifts are countable",
				"countable(«unitShifts»)",
				By(host, stripFacts, At(UnitLogShiftsCountable, K, size, u)))
			countableProjected := a.Have(
				"and so are their transverse projections",
				"countable(«projectedShifts»)",
				By(
					countableShifts,
					At(
						cardinal.CountableImage.Inst(TypeBinder.BindA[point](), TypeBinder.BindB[point]()),
						project,
						shifts)))
			projectedPadded := a.Have(
				"each projected shift is a vector of ℝᵏ",
				"∀x:(num → real). x ∈ «unitShifts» ⇒ «transverseProject»(x) ∈ {x:num → real | vec⟨k⟩(&0, x)}",
				Derive(func(b *Argument) {
					x := b.FixAs[point]("x")
					b.Assume()
					padded := b.Have(
						"the transverse coordinates of x vanish from k on",
						"vec⟨k⟩(&0, «transverseProject»(x))",
						By(At(transverseProjection, k, x, zero)))
					b.Show(
						"so they form a vector of ℝᵏ",
						BySets(padded))
				}))
			projectedInSpace := a.Have(
				"so the projected shifts lie in ℝᵏ",
				"«projectedShifts» ⊆ {x:num → real | vec⟨k⟩(&0, x)}",
				By(
					projectedPadded,
					At(
						set_image.ImageSubsetIff.Inst(TypeBinder.BindA[point](), TypeBinder.BindB[point]()),
						project,
						shifts,
						space)))
			projectEmbed := a.Have(
				"the transverse coordinates of the embedding of a vector of ℝᵏ are the vector",
				Statement{
					Binders:    "∀x:(num → real).",
					Hypotheses: []string{"x ∈ {x:num → real | vec⟨k⟩(&0, x)}"},
					Conclusion: "«transverseProject»(«transverseEmbed»(x)) = x",
				},
				BySets(Normalized, At(transverseProjection, k, zero)))
			embedProject := a.Have(
				"embedding the transverse coordinates of x subtracts x(0) below k + 1",
				"∀x:(num → real). "+
					"    «transverseEmbed»(«transverseProject»(x)) = λi:num. COND(i < suc(k), x(i) + -x(0), &0)",
				By(Where(transverseProjection, "k", k).Where("y", zero)))
			restore := a.Have(
				"and adding x(0) back recovers a vector of ℝ^{k+1}",
				Statement{
					Binders:    "∀x:(num → real).",
					Hypotheses: []string{"x ∈ {x:num → real | vec⟨suc(k)⟩(&0, x)}"},
					Conclusion: "(λi:num. " +
						"    COND(i < suc(k), «transverseEmbed»(«transverseProject»(x), i) + x(0), &0)) = " +
						"x",
				},
				BySets(Normalized, Where(transverseProjection, "k", k).Where("y", zero)))
			membership := a.Have(
				"a point of ℝ^{k+1} lies in B exactly when its transverse coordinates lie in the section",
				Statement{
					Binders:    "∀x:(num → real).",
					Hypotheses: []string{"x ∈ {x:num → real | vec⟨suc(k)⟩(&0, x)}"},
					Conclusion: "x ∈ B ⇔ «transverseProject»(x) ∈ «transverseSection»",
				},
				Derive(func(b *Argument) {
					x := b.FixAs[point]("x")
					xIn := b.Assume()
					preimage := b.Have(
						"the transverse coordinates lie in the section exactly when their embedding lies in B",
						"«transverseProject»(x) ∈ «transverseSection» ⇔ «transverseEmbed»(«transverseProject»(x)) ∈ B",
						Derive(func(c *Argument) {
							padded := c.Have(
								"the transverse coordinates form a vector of ℝᵏ",
								"«transverseProject»(x) ∈ {x:num → real | vec⟨k⟩(&0, x)}",
								BySets(Normalized, At(transverseProjection, k, x, zero)))
							c.Do(Unfold(functions.PreimageOnDef))
							c.Iff()
							c.Forward(
								"a point of the section has its embedding in B",
								func(d *Argument, inSection Fact) {
									d.Show(
										"by the definition of the preimage",
										BySets(Normalized, inSection))
								})
							c.Backward(
								"a vector of ℝᵏ whose embedding lies in B is in the section",
								func(d *Argument, embeddedIn Fact) {
									d.Show(
										"by the definition of the preimage",
										BySets(Normalized, padded, embeddedIn))
								})
						}))
					forward := b.Have(
						"if x lies in B, so does x less x(0)",
						"x ∈ B ⇒ «transverseEmbed»(«transverseProject»(x)) ∈ B",
						By(Normalized, embedProject, stripFacts))
					backward := b.Have(
						"if x less x(0) lies in B, so does x",
						"«transverseEmbed»(«transverseProject»(x)) ∈ B ⇒ x ∈ B",
						Derive(func(c *Argument) {
							embeddedIn := c.Assume()
							shiftedBack := c.Have(
								"adding x(0) back stays in B",
								"(λi:num. COND(i < suc(k), «transverseEmbed»(«transverseProject»(x), i) + x(0), &0)) ∈ B",
								By(embeddedIn, stripFacts))
							c.Show(
								"and recovers x",
								By(projectEmbed, restore, xIn, shiftedBack, forward))
						}))
					b.Show(
						"both directions",
						By(preimage, forward, backward))
				}))
			covering := a.Have(
				"the projected shifts translate every vector of ℝᵏ into the section",
				Statement{
					Binders:    "∀x:(num → real).",
					Hypotheses: []string{"x ∈ {x:num → real | vec⟨k⟩(&0, x)}"},
					Conclusion: "∃d:(num → real). d ∈ «projectedShifts» ∧ «plusShift»(d, x) ∈ «transverseSection»",
				},
				Derive(func(b *Argument) {
					x := b.FixAs[point]("x")
					xIn := b.Assume()
					_, unitStep := b.Obtain(
						"some unit a translates the embedding of x into B",
						"∃a:complex. "+
							"    a ∈ nf_units(K) ∧ "+
							"    (λi:num. COND(i < suc(k), «transverseEmbed»(x, i) + log(|u(i, a)|), &0)) ∈ B",
						By(unitTranslates),
						Named("a"))
					translatedPadded := b.Have(
						"the translate vanishes from k + 1 on",
						"vec⟨suc(k)⟩(&0, λi:num. COND(i < suc(k), «transverseEmbed»(x, i) + log(|u(i, a)|), &0))",
						By(vec_space.VecDef, nat_order.NotLessThan))
					translatedIn := b.Have(
						"so it is a vector of ℝ^{k+1}",
						"(λi:num. COND(i < suc(k), «transverseEmbed»(x, i) + log(|u(i, a)|), &0)) ∈ "+
							"{x:num → real | vec⟨suc(k)⟩(&0, x)}",
						BySets(translatedPadded))
					projectedIn := b.Have(
						"and its transverse coordinates lie in the section",
						"«transverseProject»(λi:num. COND(i < suc(k), «transverseEmbed»(x, i) + log(|u(i, a)|), &0)) ∈ "+
							"«transverseSection»",
						By(projectEmbed, membership, restore, translatedIn, unitStep))
					translated := b.Have(
						"the translate is the embedding of x plus the logarithmic shift of a",
						"(λi:num. COND(i < suc(k), «transverseEmbed»(x, i) + log(|u(i, a)|), &0)) = "+
							"«plusShift»(«logShift»(a), «transverseEmbed»(x))",
						Funext(),
						Derive(func(c *Argument) {
							c.FixAs[Nat]("i")
							c.Cases(c.Term("i < suc(k)"))
							c.When(
								"below k + 1 both are the coordinate plus log|u(i, a)|",
								func(d *Argument, iBelow Fact) {
									d.Show(
										"by the definition of the sum",
										ByArith(Normalized, iBelow, vec_space.VecAddDef, nat_order.NotLessThan))
								})
							c.Otherwise(
								"from k + 1 on both are 0",
								func(d *Argument, iBeyond Fact) {
									d.Show(
										"by the definition of the sum",
										ByArith(Normalized, iBeyond, vec_space.VecAddDef, nat_order.NotLessThan))
								})
						}))
					shiftProjected := b.Have(
						"the projected shift of a is one of the projected shifts",
						"«transverseProject»(«logShift»(a)) ∈ «projectedShifts»",
						BySets(Normalized, unitStep))
					decomposed := b.Have(
						"the transverse coordinates of the translate are x plus the projected shift",
						"«transverseProject»(λi:num. COND(i < suc(k), «transverseEmbed»(x, i) + log(|u(i, a)|), &0)) = "+
							"«plusShift»(«transverseProject»(«logShift»(a)), x)",
						Derive(func(c *Argument) {
							additive := c.Have(
								"the transverse coordinates are additive",
								"«transverseProject»(«plusShift»(«logShift»(a), «transverseEmbed»(x))) = "+
									"«plusShift»(«transverseProject»(«logShift»(a)), «transverseProject»(«transverseEmbed»(x)))",
								By(
									At(
										transverseProjection,
										k,
										c.TermAs[point]("«transverseEmbed»(x)"),
										c.TermAs[point]("«logShift»(a)"))))
							undone := c.Have(
								"and undo the embedding of x",
								"«transverseProject»(«transverseEmbed»(x)) = x",
								BySets(Normalized, xIn, At(transverseProjection, k, zero, x)))
							c.Show(
								"so they are x plus the projected shift",
								By(Normalized, undone, additive, translated))
						}))
					b.Take(b.TermAs[point]("«transverseProject»(«logShift»(a))"))
					b.Show(
						"the projected shift of a does",
						By(Normalized, decomposed, shiftProjected, projectedIn))
				}))
			origin := a.Have(
				"0 is a vector of ℝᵏ",
				"(λi:num. &0) ∈ {x:num → real | vec⟨k⟩(&0, x)}",
				Derive(func(b *Argument) {
					padded := b.Have(
						"0 vanishes from k on",
						"vec⟨k⟩(&0, λi:num. &0)",
						By(vec_space.VecDef))
					b.Show(
						"so it is a vector of ℝᵏ",
						BySets(padded))
				}))
			someShift := a.Have(
				"so some projected shift translates 0 into the section",
				"∃d:(num → real). d ∈ «projectedShifts» ∧ «plusShift»(d, λi:num. &0) ∈ «transverseSection»",
				By(covering, origin))
			nonempty := a.Have(
				"so there are projected shifts",
				"«projectedShifts» ≠ ∅",
				BySets(Normalized, someShift))
			positive := a.Have(
				"countably many translates of the section cover ℝᵏ, so its measure is positive",
				"&0 < extended_to_real(product_lebesgue(k, «transverseSection»))",
				By(
					countableProjected,
					nonempty,
					projectedInSpace,
					finiteSection,
					covering,
					At(CoveringTranslatesPositiveMeasure, k, projected, section)))
			a.Show(
				"the section is Borel of finite positive measure and detects membership in B",
				By(membership, positive, finiteSection))
		})
	}),
})}
