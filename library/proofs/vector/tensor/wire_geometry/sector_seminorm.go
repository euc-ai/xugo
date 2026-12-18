package wire_geometry

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/nat_num/peano"
	"github.com/euc-ai/xugo/library/proofs/real/real_order_field"
	"github.com/euc-ai/xugo/library/proofs/real/real_order_ring"
	"github.com/euc-ai/xugo/library/proofs/real/real_sgn_abs"
	"github.com/euc-ai/xugo/library/proofs/real/real_sup_inf"
	"github.com/euc-ai/xugo/library/proofs/real/tower/real_construction"
	"github.com/euc-ai/xugo/library/registry"
)

// SectorSeminorm — a distance D on the closed quadrant that is a symmetric pseudometric,
// scales along rays from each point and contracts under dilations, and whose finite
// tables on the open quadrant are admissible for a wire family, is a seminorm N of the
// difference: D(a, b, c, e) = N(c − a, e − b) with N nonnegative, subadditive and absolutely
// homogeneous, and the difference tables of N are admissible. On the open quadrant a
// dilation followed by a radial move translates both points without increasing D, so D
// depends only on the difference; its laws make N a seminorm; reflecting and translating a
// finite table into the open quadrant makes the tables of N admissible; and pushing the
// four coordinates towards 1 extends the identity to the closed quadrant.
var SectorSeminorm = sectorSeminormThm{family.Add(registry.ProofEntry{
	Name: "SectorSeminorm",
	Key:  "prop_43018c8424503173",
	Build: family.Sections(Statement{
		Binders: "∀W:(num → (num → num → real) → bool). ∀D:(real → real → real → real → real).",
		Hypotheses: []string{
			"wire_family(W)",
			"∀n:num. ∀p q:(num → real). " +
				"    (∀i:num. i < n ⇒ &0 < p(i) ∧ &0 < q(i)) ⇒ W(n, λi:num. λj:num. D(p(i), q(i), p(j), q(j)))",
			"∀a b c e:real. " +
				"    &0 ≤ a ∧ &0 ≤ b ∧ &0 ≤ c ∧ &0 ≤ e ⇒ &0 ≤ D(a, b, c, e) ∧ D(a, b, c, e) = D(c, e, a, b)",
			"∀a b c e p q:real. " +
				"    &0 ≤ a ∧ &0 ≤ b ∧ &0 ≤ c ∧ &0 ≤ e ∧ &0 ≤ p ∧ &0 ≤ q ⇒ " +
				"    D(a, b, p, q) ≤ D(a, b, c, e) + D(c, e, p, q)",
			"∀a b c e t:real. " +
				"    &0 ≤ a ∧ &0 ≤ b ∧ &0 ≤ c ∧ &0 ≤ e ∧ &0 ≤ t ∧ t ≤ &1 ⇒ " +
				"    D(a, b, (&1 - t) * a + t * c, (&1 - t) * b + t * e) = t * D(a, b, c, e)",
			"∀a b c e x y t:real. " +
				"    &0 ≤ a ∧ &0 ≤ b ∧ &0 ≤ c ∧ &0 ≤ e ∧ &0 ≤ x ∧ &0 ≤ y ∧ &0 ≤ t ∧ t ≤ &1 ⇒ " +
				"    D((&1 - t) * x + t * a, (&1 - t) * y + t * b, (&1 - t) * x + t * c, (&1 - t) * y + t * e) ≤ " +
				"    t * D(a, b, c, e)",
		},
		Conclusion: "∃N:(real → real → real). " +
			"    (∀a b c e:real. &0 ≤ a ∧ &0 ≤ b ∧ &0 ≤ c ∧ &0 ≤ e ⇒ D(a, b, c, e) = N(c - a, e - b)) ∧ " +
			"    (∀x y:real. &0 ≤ N(x, y)) ∧ " +
			"    (∀x y a b:real. N(x + a, y + b) ≤ N(x, y) + N(a, b)) ∧ " +
			"    (∀x y t:real. N(t * x, t * y) = |t| * N(x, y)) ∧ " +
			"    (∀n:num. ∀p q:(num → real). W(n, λi:num. λj:num. N(p(i) - p(j), q(i) - q(j))))",
	},
		func(ctx *Script, headline string) *GoalStackNode {
			// Two points of the open quadrant are the image of two others under a dilation by a
			// factor t ∈ (0, 1) about a common centre of the open quadrant.
			commonCentre := ctx.Lemma(Statement{
				Binders: "∀a b p q:real.",
				Hypotheses: []string{
					"&0 < a",
					"&0 < b",
					"&0 < p",
					"&0 < q",
				},
				Conclusion: "∃x y t:real. " +
					"    &0 < x ∧ &0 < y ∧ &0 < t ∧ t < &1 ∧ (&1 - t) * x + t * a = p ∧ (&1 - t) * y + t * b = q",
			},
				func(arg *Argument, a, b, p, q *Expr[Real], aPositive, bPositive, pPositive, qPositive Fact) {
					ratios := arg.Have(
						"the ratios p/a and q/b are positive",
						"&0 < p / a ∧ &0 < q / b",
						ByArith(
							pPositive,
							aPositive,
							qPositive,
							bPositive,
							real_order_field.DivPos.At(p, a),
							real_order_field.DivPos.At(q, b)),
					)
					smaller := arg.Have(
						"the smaller ratio is positive and below both",
						"&0 < min(p / a, q / b) ∧ min(p / a, q / b) ≤ p / a ∧ min(p / a, q / b) ≤ q / b",
						ByArith(ratios, real_sup_inf.RealMinDef.At(arg.TermAs[Real]("p / a"), arg.TermAs[Real]("q / b"))),
					)
					capped := arg.Have(
						"capped at 1 it stays positive",
						"&0 < min(&1, min(p / a, q / b)) ∧ "+
							"min(&1, min(p / a, q / b)) ≤ &1 ∧ "+
							"min(&1, min(p / a, q / b)) ≤ min(p / a, q / b)",
						ByArith(
							smaller,
							real_sup_inf.RealMinDef.At(arg.TermAs[Real]("&1"), arg.TermAs[Real]("min(p / a, q / b)"))),
					)
					s, sDef := arg.LetAs[Real]("s", "min(&1, min(p / a, q / b)) / &2")
					weight := arg.Have(
						"half of it, s, lies in (0, 1) and below both ratios",
						"&0 < s ∧ s < &1 ∧ s < p / a ∧ s < q / b",
						ByArith(sDef, capped, smaller),
					)
					remainders := arg.Have(
						"so 1 − s, p − s·a and q − s·b are positive",
						"&0 < &1 - s ∧ &0 < p - s * a ∧ &0 < q - s * b",
						ByArith(
							weight,
							aPositive,
							bPositive,
							real_order_field.LessThanDivMulLeft.At(s, p, a),
							real_order_field.LessThanDivMulLeft.At(s, q, b)),
					)
					x := arg.TermAs[Real]("(p - s * a) / (&1 - s)")
					y := arg.TermAs[Real]("(q - s * b) / (&1 - s)")
					arg.Take(x)
					arg.Take(y)
					arg.Take(s)
					arg.Show(
						"the dilation by s about (x, y) carries (a, b) to (p, q)",
						ByArith(
							remainders,
							weight,
							real_order_field.EqDivMulLeft.At(x, arg.TermAs[Real]("p - s * a"), arg.TermAs[Real]("&1 - s")),
							real_order_field.DivPos.At(arg.TermAs[Real]("p - s * a"), arg.TermAs[Real]("&1 - s")),
							real_order_field.EqDivMulLeft.At(y, arg.TermAs[Real]("q - s * b"), arg.TermAs[Real]("&1 - s")),
							real_order_field.DivPos.At(arg.TermAs[Real]("q - s * b"), arg.TermAs[Real]("&1 - s"))),
					)
				})
			// On the open quadrant, translating both points by one vector does not increase D:
			// the dilation of the common centre followed by a radial move carries one pair onto
			// the other, scaling D by t both times.
			translation := ctx.Lemma(Statement{
				Binders: "∀D:(real → real → real → real → real). ∀a b c e p q r s:real.",
				Hypotheses: []string{
					"∀a b c e x y t:real. " +
						"    &0 < a ∧ &0 < b ∧ &0 < c ∧ &0 < e ∧ &0 < x ∧ &0 < y ∧ &0 ≤ t ∧ t ≤ &1 ⇒ " +
						"    D((&1 - t) * x + t * a, (&1 - t) * y + t * b, (&1 - t) * x + t * c, (&1 - t) * y + t * e) ≤ " +
						"    t * D(a, b, c, e)",
					"∀a b c e t:real. " +
						"    &0 < a ∧ &0 < b ∧ &0 < c ∧ &0 < e ∧ &0 ≤ t ∧ t ≤ &1 ⇒ " +
						"    D(a, b, (&1 - t) * a + t * c, (&1 - t) * b + t * e) = t * D(a, b, c, e)",
					"&0 < a",
					"&0 < b",
					"&0 < c",
					"&0 < e",
					"&0 < p",
					"&0 < q",
					"&0 < r",
					"&0 < s",
					"r - p = c - a",
					"s - q = e - b",
				},
				Conclusion: "D(p, q, r, s) ≤ D(a, b, c, e)",
			},
				func(
					arg *Argument,
					D Term,
					contraction, radial Fact,
					a, b, c, e, p, q, r, s *Expr[Real],
					aPositive, bPositive, cPositive, ePositive, pPositive, qPositive, rPositive, sPositive Fact,
					firstShift, secondShift Fact,
				) {
					x, y, t, dilation := arg.Obtain3As[Real, Real, Real](
						"a dilation by t ∈ (0, 1) about some (x, y) carries (a, b) to (p, q)",
						"∃x y t:real. "+
							"    &0 < x ∧ &0 < y ∧ &0 < t ∧ t < &1 ∧ (&1 - t) * x + t * a = p ∧ (&1 - t) * y + t * b = q",
						By(aPositive, bPositive, pPositive, qPositive, At(commonCentre, a, b, p, q)),
					)
					firstImage := arg.Have(
						"it carries c to the point that moves p towards r by t",
						"(&1 - t) * x + t * c = (&1 - t) * p + t * r",
						ByArith(Scaled(t, firstShift), dilation),
					)
					secondImage := arg.Have(
						"and e to the point that moves q towards s by t",
						"(&1 - t) * y + t * e = (&1 - t) * q + t * s",
						ByArith(Scaled(t, secondShift), dilation),
					)
					weight := arg.Have(
						"t is a weight in [0, 1]",
						"&0 ≤ t ∧ t ≤ &1",
						ByArith(dilation),
					)
					radialMove := arg.Have(
						"moving (r, s) towards (p, q) by t scales D by t",
						"D(p, q, (&1 - t) * p + t * r, (&1 - t) * q + t * s) = t * D(p, q, r, s)",
						By(radial.At(p, q, r, s, t), weight, pPositive, qPositive, rPositive, sPositive),
					)
					contracted := arg.Have(
						"the dilation contracts D by t",
						"t * D(p, q, r, s) ≤ t * D(a, b, c, e)",
						ByArith(
							contraction.At(a, b, c, e, x, y, t),
							weight,
							radialMove,
							dilation,
							firstImage,
							secondImage,
							aPositive,
							bPositive,
							cPositive,
							ePositive),
					)
					arg.Show(
						"t is positive and cancels",
						ByArith(
							contracted,
							dilation,
							real_order_ring.LessEqMulRightEq.At(
								arg.TermAs[Real]("D(p, q, r, s)"),
								arg.TermAs[Real]("D(a, b, c, e)"),
								t)),
					)
				})
			// A distance on the open quadrant that translations do not increase is a function of
			// the difference of its two points.
			differenceOnly := ctx.Lemma(Statement{
				Binders: "∀D:(real → real → real → real → real).",
				Hypotheses: []string{
					"∀a b c e p q r s:real. " +
						"    &0 < a ∧ " +
						"    &0 < b ∧ " +
						"    &0 < c ∧ " +
						"    &0 < e ∧ " +
						"    &0 < p ∧ " +
						"    &0 < q ∧ " +
						"    &0 < r ∧ " +
						"    &0 < s ∧ " +
						"    r - p = c - a ∧ " +
						"    s - q = e - b ⇒ " +
						"    D(p, q, r, s) ≤ D(a, b, c, e)",
				},
				Conclusion: "∃N:(real → real → real). ∀a b c e:real. " +
					"    &0 < a ∧ &0 < b ∧ &0 < c ∧ &0 < e ⇒ D(a, b, c, e) = N(c - a, e - b)",
			},
				func(arg *Argument, D Term, translated Fact) {
					arg.Take(
						arg.TermAs[Op[Real]]("λx:real. λy:real. D(&1 + |x|, &1 + |y|, &1 + |x| + x, &1 + |y| + y)"))
					a := arg.FixAs[Real]()
					b := arg.FixAs[Real]()
					c := arg.FixAs[Real]()
					e := arg.FixAs[Real]()
					positive := arg.Assume()
					base := arg.Have(
						"the base point (1 + |c − a|, 1 + |e − b|) and its "+
							"translate by (c − a, e − b) lie in the open quadrant",
						"&0 < &1 + |c - a| ∧ &0 < &1 + |e - b| ∧ &0 < &1 + |c - a| + (c - a) ∧ &0 < &1 + |e - b| + (e - b)",
						ByArith(
							real_sgn_abs.AbsNonneg.At(arg.TermAs[Real]("c - a")),
							real_sgn_abs.AbsDominates.At(arg.TermAs[Real]("-(c - a)")),
							real_sgn_abs.AbsEven.At(arg.TermAs[Real]("c - a")),
							real_sgn_abs.AbsNonneg.At(arg.TermAs[Real]("e - b")),
							real_sgn_abs.AbsDominates.At(arg.TermAs[Real]("-(e - b)")),
							real_sgn_abs.AbsEven.At(arg.TermAs[Real]("e - b"))),
					)
					u := arg.TermAs[Real]("&1 + |c - a|")
					v := arg.TermAs[Real]("&1 + |e - b|")
					uShifted := arg.TermAs[Real]("&1 + |c - a| + (c - a)")
					vShifted := arg.TermAs[Real]("&1 + |e - b| + (e - b)")
					arg.Show(
						"each pair is a translate of the other, so their distances bound each other",
						ByArith(
							translated.At(a, b, c, e, u, v, uShifted, vShifted),
							translated.At(u, v, uShifted, vShifted, a, b, c, e),
							positive,
							base),
					)
				})
			// The laws of D on the open quadrant make the function N of the difference
			// nonnegative, even, homogeneous under contractions and subadditive.
			seminormLaws := ctx.Lemma(Statement{
				Binders: "∀D:(real → real → real → real → real). ∀N:(real → real → real).",
				Hypotheses: []string{
					"∀a b c e:real. " +
						"    &0 < a ∧ &0 < b ∧ &0 < c ∧ &0 < e ⇒ " +
						"    &0 ≤ D(a, b, c, e) ∧ D(a, b, c, e) = D(c, e, a, b) ∧ D(a, b, c, e) = N(c - a, e - b)",
					"∀a b c e p q:real. " +
						"    &0 < a ∧ &0 < b ∧ &0 < c ∧ &0 < e ∧ &0 < p ∧ &0 < q ⇒ " +
						"    D(a, b, p, q) ≤ D(a, b, c, e) + D(c, e, p, q)",
					"∀a b c e t:real. " +
						"    &0 < a ∧ &0 < b ∧ &0 < c ∧ &0 < e ∧ &0 ≤ t ∧ t ≤ &1 ⇒ " +
						"    D(a, b, (&1 - t) * a + t * c, (&1 - t) * b + t * e) = t * D(a, b, c, e)",
				},
				Conclusion: "(∀x y:real. " +
					"    &0 ≤ N(x, y) ∧ " +
					"    N(-x, -y) = N(x, y) ∧ " +
					"    (∀t:real. &0 ≤ t ∧ t ≤ &1 ⇒ N(t * x, t * y) = t * N(x, y))) ∧ " +
					"(∀x y a b:real. N(x + a, y + b) ≤ N(x, y) + N(a, b))",
			},
				func(arg *Argument, D Term, N *Arrow2[Real, Real, Real], laws, triangle, radial Fact) {
					arg.Show(
						"N reads D at a base point of the open quadrant and its translates",
						SplitConj(
							Case(
								"N is nonnegative, even and homogeneous under contractions",
								Derive(func(b *Argument) {
									x := b.FixAs[Real]()
									y := b.FixAs[Real]()
									base := b.Have(
										"the base point (1 + |x|, 1 + |y|) and its translate by (x, y) lie in the open quadrant",
										"&0 < &1 + |x| ∧ &0 < &1 + |y| ∧ &0 < &1 + |x| + x ∧ &0 < &1 + |y| + y",
										ByArith(
											real_sgn_abs.AbsNonneg.At(x),
											real_sgn_abs.AbsDominates.At(b.TermAs[Real]("-x")),
											real_sgn_abs.AbsEven.At(x),
											real_sgn_abs.AbsNonneg.At(y),
											real_sgn_abs.AbsDominates.At(b.TermAs[Real]("-y")),
											real_sgn_abs.AbsEven.At(y)),
									)
									u := b.TermAs[Real]("&1 + |x|")
									v := b.TermAs[Real]("&1 + |y|")
									uShifted := b.TermAs[Real]("&1 + |x| + x")
									vShifted := b.TermAs[Real]("&1 + |y| + y")
									atBase := b.Have(
										"N(x, y) is the distance from the base point to its translate",
										"D(&1 + |x|, &1 + |y|, &1 + |x| + x, &1 + |y| + y) = N(x, y)",
										ByArith(laws.At(u, v, uShifted, vShifted), base),
									)
									b.Show(
										"the three laws at (x, y)",
										SplitConjAll(
											Case(
												"N(x, y) is a distance, hence nonnegative",
												ByArith(laws.At(u, v, uShifted, vShifted), base, atBase),
											),
											Case(
												"N(−x, −y) is the same distance read backwards",
												ByArith(laws.At(u, v, uShifted, vShifted), laws.At(uShifted, vShifted, u, v), base, atBase),
											),
											Case(
												"moving the translate radially by t scales the distance by t",
												Derive(func(c *Argument) {
													t := c.FixAs[Real]()
													weight := c.Assume()
													inside := c.Have(
														"the moved translate stays in the open quadrant",
														"&0 < (&1 - t) * (&1 + |x|) + t * (&1 + |x| + x) ∧ &0 < (&1 - t) * (&1 + |y|) + t * (&1 + |y| + y)",
														ByArith(
															weight,
															real_sgn_abs.AbsNonneg.At(x),
															real_sgn_abs.AbsDominates.At(c.TermAs[Real]("-x")),
															real_sgn_abs.AbsEven.At(x),
															real_order_ring.LessEqMulLeft.At(t, c.TermAs[Real]("-x"), c.TermAs[Real]("|x|")),
															real_order_ring.LessEqMulRight.At(t, c.TermAs[Real]("&1"), c.TermAs[Real]("|x|")),
															real_sgn_abs.AbsNonneg.At(y),
															real_sgn_abs.AbsDominates.At(c.TermAs[Real]("-y")),
															real_sgn_abs.AbsEven.At(y),
															real_order_ring.LessEqMulLeft.At(t, c.TermAs[Real]("-y"), c.TermAs[Real]("|y|")),
															real_order_ring.LessEqMulRight.At(t, c.TermAs[Real]("&1"), c.TermAs[Real]("|y|"))),
													)
													c.Show(
														"the radial law at the base point",
														ByArith(
															radial.At(u, v, uShifted, vShifted, t),
															laws.At(
																u,
																v,
																c.TermAs[Real]("(&1 - t) * (&1 + |x|) + t * (&1 + |x| + x)"),
																c.TermAs[Real]("(&1 - t) * (&1 + |y|) + t * (&1 + |y| + y)")),
															inside,
															base,
															atBase,
															weight),
													)
												}),
											),
										),
									)
								}),
							),
							Case(
								"N is subadditive: the triangle inequality through a translate of the base point",
								Derive(func(b *Argument) {
									x := b.FixAs[Real]()
									y := b.FixAs[Real]()
									shiftX := b.FixAs[Real]()
									shiftY := b.FixAs[Real]()
									inside := b.Have(
										"the base point (1 + |x| + |a|, 1 + |y| + |b|) and its "+
											"translates by (x, y) and (x + a, y + b) lie in the open quadrant",
										"&0 < &1 + |x| + |a| ∧ "+
											"&0 < &1 + |y| + |b| ∧ "+
											"&0 < &1 + |x| + |a| + x ∧ "+
											"&0 < &1 + |y| + |b| + y ∧ "+
											"&0 < &1 + |x| + |a| + x + a ∧ "+
											"&0 < &1 + |y| + |b| + y + b",
										ByArith(
											real_sgn_abs.AbsNonneg.At(x),
											real_sgn_abs.AbsEven.At(x),
											real_sgn_abs.AbsDominates.At(b.TermAs[Real]("-x")),
											real_sgn_abs.AbsNonneg.At(y),
											real_sgn_abs.AbsEven.At(y),
											real_sgn_abs.AbsDominates.At(b.TermAs[Real]("-y")),
											real_sgn_abs.AbsNonneg.At(shiftX),
											real_sgn_abs.AbsEven.At(shiftX),
											real_sgn_abs.AbsDominates.At(b.TermAs[Real]("-a")),
											real_sgn_abs.AbsNonneg.At(shiftY),
											real_sgn_abs.AbsEven.At(shiftY),
											real_sgn_abs.AbsDominates.At(b.TermAs[Real]("-b"))),
									)
									start1 := b.TermAs[Real]("&1 + |x| + |a|")
									start2 := b.TermAs[Real]("&1 + |y| + |b|")
									middle1 := b.TermAs[Real]("&1 + |x| + |a| + x")
									middle2 := b.TermAs[Real]("&1 + |y| + |b| + y")
									end1 := b.TermAs[Real]("&1 + |x| + |a| + x + a")
									end2 := b.TermAs[Real]("&1 + |y| + |b| + y + b")
									b.Show(
										"the three legs read N at (x + a, y + b), (x, y) and (a, b)",
										ByArith(
											triangle.At(start1, start2, middle1, middle2, end1, end2),
											inside,
											laws.At(start1, start2, middle1, middle2),
											laws.At(middle1, middle2, end1, end2),
											laws.At(start1, start2, end1, end2)),
									)
								}),
							),
						),
					)
				})
			// Finitely many reals have a common translate that makes them all positive.
			positiveTranslate := ctx.Lemma("∀m:num. ∀f:(num → real). ∃a:real. ∀i:num. i < m ⇒ &0 < a + f(i)",
				func(arg *Argument) {
					arg.Do(
						ByInduction(peano.Induction,
							Case(
								"below 0 there is nothing to translate",
								Derive(func(b *Argument) {
									b.FixAs[Fun[Nat, Real]]("f")
									b.Take(b.TermAs[Real]("&0"))
									b.Show(
										"no index lies below 0",
										ByArith(),
									)
								}),
							),
							Case(
								"one more value is covered by the larger of the two translations",
								Derive(func(b *Argument) {
									b.FixAs[Nat]("n")
									earlier := b.Assume()
									f := b.FixAs[Fun[Nat, Real]]("f")
									a, below := b.UnpackAs[Real](earlier.At(f), "a")
									translate := b.TermAs[Real]("max(a, &1 - f(n))")
									b.Take(translate)
									i := b.FixAs[Nat]("i")
									covered := b.Assume()
									b.Cases(b.TermAs[Bool]("i = n"))
									b.When(
										"at the new index n the second translation works",
										func(c *Argument, last Fact) {
											c.Show(
												"max(a, 1 − f(n)) + f(n) ≥ 1",
												ByArith(last, real_sup_inf.RealMaxDef.At(a, c.TermAs[Real]("&1 - f(n)"))),
											)
										})
									b.Otherwise(
										"below n the first translation works",
										func(c *Argument, earlierIndex Fact) {
											old := c.Have(
												"i lies below n",
												"i < n",
												ByArith(earlierIndex, covered),
											)
											c.Show(
												"max(a, 1 − f(n)) + f(i) ≥ a + f(i) > 0",
												ByArith(below.At(i), old, real_sup_inf.RealMaxDef.At(a, c.TermAs[Real]("&1 - f(n)"))),
											)
										})
								}),
							),
						),
					)
				})
			// A finite table of N at differences is admissible: reflected and translated into the
			// open quadrant, it is the table of D at points there.
			differenceTables := ctx.Lemma(Statement{
				Binders: "∀W:(num → (num → num → real) → bool). " +
					"∀D:(real → real → real → real → real). " +
					"∀N:(real → real → real). " +
					"∀n:num. " +
					"∀p q:(num → real).",
				Hypotheses: []string{
					"wire_family(W)",
					"∀n:num. ∀p q:(num → real). " +
						"    (∀i:num. i < n ⇒ &0 < p(i) ∧ &0 < q(i)) ⇒ W(n, λi:num. λj:num. D(p(i), q(i), p(j), q(j)))",
					"∀a b c e:real. &0 < a ∧ &0 < b ∧ &0 < c ∧ &0 < e ⇒ D(a, b, c, e) = N(c - a, e - b)",
				},
				Conclusion: "W(n, λi:num. λj:num. N(p(i) - p(j), q(i) - q(j)))",
			},
				func(
					arg *Argument,
					W *Arrow2[Nat, Fun2[Nat, Nat, Real], Bool],
					D Term,
					N *Arrow2[Real, Real, Real],
					wire, admissible, difference Fact,
					n *Expr[Nat],
					p, q *Arrow[Nat, Real],
				) {
					_, firstLifted := arg.ObtainAs[Real](
						"a translation a puts every a − p(i) above 0",
						"∃a:real. ∀i:num. i < n ⇒ &0 < a - p(i)",
						ByArith(At(positiveTranslate, n, arg.TermAs[Fun[Nat, Real]]("λi:num. -p(i)"))),
					)
					_, secondLifted := arg.ObtainAs[Real](
						"and a translation b every b − q(i)",
						"∃b:real. ∀i:num. i < n ⇒ &0 < b - q(i)",
						ByArith(At(positiveTranslate, n, arg.TermAs[Fun[Nat, Real]]("λi:num. -q(i)"))),
					)
					inside := arg.Have(
						"the points (a − p(i), b − q(i)) lie in the open quadrant",
						"∀i:num. i < n ⇒ &0 < a - p(i) ∧ &0 < b - q(i)",
						By(firstLifted, secondLifted),
					)
					reflected := arg.Have(
						"so their table of distances is admissible",
						"W(n, λi:num. λj:num. D(a - p(i), b - q(i), a - p(j), b - q(j)))",
						By(
							admissible.At(
								n,
								arg.TermAs[Fun[Nat, Real]]("λi:num. a - p(i)"),
								arg.TermAs[Fun[Nat, Real]]("λi:num. b - q(i)")),
							inside),
					)
					entries := arg.Have(
						"below n it agrees with the table of N at the differences",
						"∀i j:num. i < n ∧ j < n ⇒ N(p(i) - p(j), q(i) - q(j)) = D(a - p(i), b - q(i), a - p(j), b - q(j))",
						Derive(func(c *Argument) {
							i := c.FixAs[Nat]()
							j := c.FixAs[Nat]()
							below := c.Assume()
							c.Show(
								"D at the two points is N at their difference",
								ByArith(
									difference.At(
										c.TermAs[Real]("a - p(i)"),
										c.TermAs[Real]("b - q(i)"),
										c.TermAs[Real]("a - p(j)"),
										c.TermAs[Real]("b - q(j)")),
									inside.At(i),
									inside.At(j),
									below),
							)
						}),
					)
					arg.Show(
						"a table agreeing below n with an admissible one is admissible",
						By(
							wire,
							entries,
							reflected,
							At(
								AdmissibleTableAgreement,
								W,
								n,
								arg.TermAs[Fun2[Nat, Nat, Real]]("λi:num. λj:num. D(a - p(i), b - q(i), a - p(j), b - q(j))"),
								arg.TermAs[Fun2[Nat, Nat, Real]]("λi:num. λj:num. N(p(i) - p(j), q(i) - q(j))"))),
					)
				})
			// On the open quadrant D is a seminorm of the difference.
			interiorSeminorm := ctx.Lemma(Statement{
				Binders: "∀W:(num → (num → num → real) → bool). ∀D:(real → real → real → real → real).",
				Hypotheses: []string{
					"wire_family(W)",
					"∀n:num. ∀p q:(num → real). " +
						"    (∀i:num. i < n ⇒ &0 < p(i) ∧ &0 < q(i)) ⇒ W(n, λi:num. λj:num. D(p(i), q(i), p(j), q(j)))",
					"∀a b c e:real. " +
						"    &0 < a ∧ &0 < b ∧ &0 < c ∧ &0 < e ⇒ &0 ≤ D(a, b, c, e) ∧ D(a, b, c, e) = D(c, e, a, b)",
					"∀a b c e p q:real. " +
						"    &0 < a ∧ &0 < b ∧ &0 < c ∧ &0 < e ∧ &0 < p ∧ &0 < q ⇒ " +
						"    D(a, b, p, q) ≤ D(a, b, c, e) + D(c, e, p, q)",
					"∀a b c e t:real. " +
						"    &0 < a ∧ &0 < b ∧ &0 < c ∧ &0 < e ∧ &0 ≤ t ∧ t ≤ &1 ⇒ " +
						"    D(a, b, (&1 - t) * a + t * c, (&1 - t) * b + t * e) = t * D(a, b, c, e)",
					"∀a b c e x y t:real. " +
						"    &0 < a ∧ &0 < b ∧ &0 < c ∧ &0 < e ∧ &0 < x ∧ &0 < y ∧ &0 ≤ t ∧ t ≤ &1 ⇒ " +
						"    D((&1 - t) * x + t * a, (&1 - t) * y + t * b, (&1 - t) * x + t * c, (&1 - t) * y + t * e) ≤ " +
						"    t * D(a, b, c, e)",
				},
				Conclusion: "∃N:(real → real → real). " +
					"    (∀a b c e:real. &0 < a ∧ &0 < b ∧ &0 < c ∧ &0 < e ⇒ D(a, b, c, e) = N(c - a, e - b)) ∧ " +
					"    (∀x y:real. &0 ≤ N(x, y)) ∧ " +
					"    (∀x y a b:real. N(x + a, y + b) ≤ N(x, y) + N(a, b)) ∧ " +
					"    (∀x y t:real. N(t * x, t * y) = |t| * N(x, y)) ∧ " +
					"    (∀n:num. ∀p q:(num → real). W(n, λi:num. λj:num. N(p(i) - p(j), q(i) - q(j))))",
			},
				func(
					a *Argument,
					W *Arrow2[Nat, Fun2[Nat, Nat, Real], Bool],
					D Term,
					wire, admissible, symmetric, triangle, radial, contraction Fact,
				) {
					translated := a.Have(
						"translating both points does not increase D",
						Statement{
							Binders: "∀a b c e p q r s:real.",
							Hypotheses: []string{
								"&0 < a",
								"&0 < b",
								"&0 < c",
								"&0 < e",
								"&0 < p",
								"&0 < q",
								"&0 < r",
								"&0 < s",
								"r - p = c - a",
								"s - q = e - b",
							},
							Conclusion: "D(p, q, r, s) ≤ D(a, b, c, e)",
						},
						By(contraction, radial, At(translation, D)),
					)
					N, difference := a.ObtainAs[Fun2[Real, Real, Real]](
						"so D is a function N of the difference",
						"∃N:(real → real → real). ∀a b c e:real. "+
							"    &0 < a ∧ &0 < b ∧ &0 < c ∧ &0 < e ⇒ D(a, b, c, e) = N(c - a, e - b)",
						By(translated, At(differenceOnly, D)),
					)
					laws := a.Have(
						"D is nonnegative, symmetric and N at the difference",
						Statement{
							Binders: "∀a b c e:real.",
							Hypotheses: []string{
								"&0 < a",
								"&0 < b",
								"&0 < c",
								"&0 < e",
							},
							Conclusion: "&0 ≤ D(a, b, c, e) ∧ D(a, b, c, e) = D(c, e, a, b) ∧ D(a, b, c, e) = N(c - a, e - b)",
						},
						By(difference, symmetric),
					)
					pointwise := a.Have(
						"N is nonnegative, even, homogeneous under contractions and subadditive",
						"(∀x y:real. "+
							"    &0 ≤ N(x, y) ∧ "+
							"    N(-x, -y) = N(x, y) ∧ "+
							"    (∀t:real. &0 ≤ t ∧ t ≤ &1 ⇒ N(t * x, t * y) = t * N(x, y))) ∧ "+
							"(∀x y a b:real. N(x + a, y + b) ≤ N(x, y) + N(a, b))",
						By(laws, triangle, radial, At(seminormLaws, D, N)),
					)
					homogeneous := a.Have(
						"so N is absolutely homogeneous",
						"∀x y t:real. N(t * x, t * y) = |t| * N(x, y)",
						By(pointwise, At(SeminormAbsoluteHomogeneity, N)),
					)
					tables := a.Have(
						"and its difference tables are admissible",
						"∀n:num. ∀p q:(num → real). W(n, λi:num. λj:num. N(p(i) - p(j), q(i) - q(j)))",
						By(wire, admissible, difference, At(differenceTables, W, D, N)),
					)
					a.Take(N)
					a.Show(
						"N is the seminorm of D on the open quadrant",
						By(tables, difference, homogeneous, pointwise),
					)
				})
			// D is N at the difference on the closed quadrant too: pushing the four coordinates
			// towards 1 by t moves D by at most t times a constant.
			closedQuadrant := ctx.Lemma(Statement{
				Binders: "∀D:(real → real → real → real → real). ∀N:(real → real → real). ∀a b c e:real.",
				Hypotheses: []string{
					"∀a b c e:real. &0 ≤ a ∧ &0 ≤ b ∧ &0 ≤ c ∧ &0 ≤ e ⇒ D(a, b, c, e) = D(c, e, a, b)",
					"∀a b c e p q:real. " +
						"    &0 ≤ a ∧ &0 ≤ b ∧ &0 ≤ c ∧ &0 ≤ e ∧ &0 ≤ p ∧ &0 ≤ q ⇒ " +
						"    D(a, b, p, q) ≤ D(a, b, c, e) + D(c, e, p, q)",
					"∀a b c e t:real. " +
						"    &0 ≤ a ∧ &0 ≤ b ∧ &0 ≤ c ∧ &0 ≤ e ∧ &0 ≤ t ∧ t ≤ &1 ⇒ " +
						"    D(a, b, (&1 - t) * a + t * c, (&1 - t) * b + t * e) = t * D(a, b, c, e)",
					"∀a b c e:real. &0 < a ∧ &0 < b ∧ &0 < c ∧ &0 < e ⇒ D(a, b, c, e) = N(c - a, e - b)",
					"∀x y t:real. &0 ≤ t ⇒ &0 ≤ N(x, y) ∧ N(t * x, t * y) = t * N(x, y)",
					"&0 ≤ a",
					"&0 ≤ b",
					"&0 ≤ c",
					"&0 ≤ e",
				},
				Conclusion: "D(a, b, c, e) = N(c - a, e - b)",
			},
				func(
					arg *Argument,
					D Term,
					N *Arrow2[Real, Real, Real],
					symmetric, triangle, radial, difference, scaling Fact,
					a, b, c, e *Expr[Real],
					nonneg Fact,
				) {
					cost := arg.TermAs[Real]("D(a, b, &1, &1) + D(c, e, &1, &1) + N(c - a, e - b)")
					within := arg.Have(
						"pushing the coordinates towards 1 by t changes D by at most "+
							"t·K, K = D(a, b, 1, 1) + D(c, e, 1, 1) + N(c − a, e − b)",
						Statement{
							Binders: "∀t:real.",
							Hypotheses: []string{
								"&0 < t",
								"t ≤ &1",
							},
							Conclusion: "D(a, b, c, e) ≤ " +
								"N(c - a, e - b) + t * (D(a, b, &1, &1) + D(c, e, &1, &1) + N(c - a, e - b)) ∧ " +
								"N(c - a, e - b) ≤ D(a, b, c, e) + t * (D(a, b, &1, &1) + D(c, e, &1, &1) + N(c - a, e - b))",
						},
						Derive(func(f *Argument) {
							t := f.FixAs[Real]()
							weight := f.Assume()
							a1 := f.TermAs[Real]("(&1 - t) * a + t")
							b1 := f.TermAs[Real]("(&1 - t) * b + t")
							c1 := f.TermAs[Real]("(&1 - t) * c + t")
							e1 := f.TermAs[Real]("(&1 - t) * e + t")
							pushed := f.Have(
								"the pushed coordinates are positive",
								"&0 < (&1 - t) * a + t ∧ &0 < (&1 - t) * b + t ∧ &0 < (&1 - t) * c + t ∧ &0 < (&1 - t) * e + t",
								ByArith(
									nonneg,
									weight,
									real_construction.LessEqMul.At(f.TermAs[Real]("&1 - t"), a),
									real_construction.LessEqMul.At(f.TermAs[Real]("&1 - t"), b),
									real_construction.LessEqMul.At(f.TermAs[Real]("&1 - t"), c),
									real_construction.LessEqMul.At(f.TermAs[Real]("&1 - t"), e)),
							)
							across := f.Have(
								"between the pushed points D is (1 − t)·N(c − a, e − b)",
								"D((&1 - t) * a + t, (&1 - t) * b + t, (&1 - t) * c + t, (&1 - t) * e + t) = "+
									"(&1 - t) * N(c - a, e - b)",
								ByArith(
									difference.At(a1, b1, c1, e1),
									scaling.At(f.TermAs[Real]("c - a"), f.TermAs[Real]("e - b"), f.TermAs[Real]("&1 - t")),
									weight,
									pushed),
							)
							one := f.TermAs[Real]("&1")
							firstOut := f.Have(
								"pushing (a, b) costs t·D(a, b, 1, 1)",
								"D(a, b, (&1 - t) * a + t, (&1 - t) * b + t) = t * D(a, b, &1, &1)",
								ByArith(radial.At(a, b, one, one, t), nonneg, weight),
							)
							firstBack := f.Have(
								"and so does pulling it back",
								"D((&1 - t) * a + t, (&1 - t) * b + t, a, b) = t * D(a, b, &1, &1)",
								ByArith(symmetric.At(a, b, a1, b1), nonneg, pushed, firstOut),
							)
							secondOut := f.Have(
								"pushing (c, e) costs t·D(c, e, 1, 1)",
								"D(c, e, (&1 - t) * c + t, (&1 - t) * e + t) = t * D(c, e, &1, &1)",
								ByArith(radial.At(c, e, one, one, t), nonneg, weight),
							)
							secondBack := f.Have(
								"and so does pulling it back",
								"D((&1 - t) * c + t, (&1 - t) * e + t, c, e) = t * D(c, e, &1, &1)",
								ByArith(symmetric.At(c, e, c1, e1), nonneg, pushed, secondOut),
							)
							throughPushed := f.Have(
								"D(a, b, c, e) is at most the cost of pushing out, crossing and pulling back",
								"D(a, b, c, e) ≤ "+
									"D(a, b, (&1 - t) * a + t, (&1 - t) * b + t) + "+
									"D((&1 - t) * a + t, (&1 - t) * b + t, (&1 - t) * c + t, (&1 - t) * e + t) + "+
									"D((&1 - t) * c + t, (&1 - t) * e + t, c, e)",
								ByArith(triangle.At(a, b, a1, b1, c, e), triangle.At(a1, b1, c1, e1, c, e), nonneg, pushed),
							)
							throughOriginal := f.Have(
								"and the pushed distance at most the cost of the reverse route",
								"D((&1 - t) * a + t, (&1 - t) * b + t, (&1 - t) * c + t, (&1 - t) * e + t) ≤ "+
									"D((&1 - t) * a + t, (&1 - t) * b + t, a, b) + "+
									"D(a, b, c, e) + "+
									"D(c, e, (&1 - t) * c + t, (&1 - t) * e + t)",
								ByArith(triangle.At(a1, b1, a, b, c1, e1), triangle.At(a, b, c, e, c1, e1), nonneg, pushed),
							)
							f.Show(
								"both comparisons hold with error t·K, N(c − a, e − b) being nonnegative",
								ByArith(
									throughPushed,
									throughOriginal,
									across,
									firstOut,
									firstBack,
									secondOut,
									secondBack,
									weight,
									scaling.At(f.TermAs[Real]("c - a"), f.TermAs[Real]("e - b"), one)),
							)
						}),
					)
					firstSmall := arg.Have(
						"D(a, b, c, e) − N(c − a, e − b) is at most K·ε for every ε ∈ (0, 1]",
						Statement{
							Binders: "∀ε:real.",
							Hypotheses: []string{
								"&0 < ε",
								"ε ≤ &1",
							},
							Conclusion: "D(a, b, c, e) - N(c - a, e - b) ≤ " +
								"(D(a, b, &1, &1) + D(c, e, &1, &1) + N(c - a, e - b)) * ε",
						},
						Derive(func(f *Argument) {
							ε := f.FixAs[Real]()
							small := f.Assume()
							f.Show(
								"by the comparison at t = ε",
								ByArith(within.At(ε), small),
							)
						}),
					)
					secondSmall := arg.Have(
						"and so is N(c − a, e − b) − D(a, b, c, e)",
						Statement{
							Binders: "∀ε:real.",
							Hypotheses: []string{
								"&0 < ε",
								"ε ≤ &1",
							},
							Conclusion: "N(c - a, e - b) - D(a, b, c, e) ≤ " +
								"(D(a, b, &1, &1) + D(c, e, &1, &1) + N(c - a, e - b)) * ε",
						},
						Derive(func(f *Argument) {
							ε := f.FixAs[Real]()
							small := f.Assume()
							f.Show(
								"by the comparison at t = ε",
								ByArith(within.At(ε), small),
							)
						}),
					)
					one := arg.TermAs[Real]("&1")
					firstNonpos := arg.Have(
						"so D(a, b, c, e) − N(c − a, e − b) ≤ 0",
						"D(a, b, c, e) - N(c - a, e - b) ≤ &0",
						By(
							real_order_field.NonposOfSmallMultiples.At(
								arg.TermAs[Real]("D(a, b, c, e) - N(c - a, e - b)"),
								cost,
								one),
							firstSmall),
					)
					secondNonpos := arg.Have(
						"and N(c − a, e − b) − D(a, b, c, e) ≤ 0",
						"N(c - a, e - b) - D(a, b, c, e) ≤ &0",
						By(
							real_order_field.NonposOfSmallMultiples.At(
								arg.TermAs[Real]("N(c - a, e - b) - D(a, b, c, e)"),
								cost,
								one),
							secondSmall),
					)
					arg.Show(
						"hence D(a, b, c, e) = N(c − a, e − b)",
						ByArith(firstNonpos, secondNonpos),
					)
				})
			return ctx.Theorem(headline,
				func(
					arg *Argument,
					W *Arrow2[Nat, Fun2[Nat, Nat, Real], Bool],
					D Term,
					wire, admissible, symmetric, triangle, radial, contraction Fact,
				) {
					openSymmetric := arg.Have(
						"on the open quadrant D is nonnegative and symmetric",
						Statement{
							Binders: "∀a b c e:real.",
							Hypotheses: []string{
								"&0 < a",
								"&0 < b",
								"&0 < c",
								"&0 < e",
							},
							Conclusion: "&0 ≤ D(a, b, c, e) ∧ D(a, b, c, e) = D(c, e, a, b)",
						},
						ByArith(symmetric),
					)
					openTriangle := arg.Have(
						"it satisfies the triangle inequality there",
						Statement{
							Binders: "∀a b c e p q:real.",
							Hypotheses: []string{
								"&0 < a",
								"&0 < b",
								"&0 < c",
								"&0 < e",
								"&0 < p",
								"&0 < q",
							},
							Conclusion: "D(a, b, p, q) ≤ D(a, b, c, e) + D(c, e, p, q)",
						},
						ByArith(triangle),
					)
					openRadial := arg.Have(
						"it scales along rays there",
						Statement{
							Binders: "∀a b c e t:real.",
							Hypotheses: []string{
								"&0 < a",
								"&0 < b",
								"&0 < c",
								"&0 < e",
								"&0 ≤ t",
								"t ≤ &1",
							},
							Conclusion: "D(a, b, (&1 - t) * a + t * c, (&1 - t) * b + t * e) = t * D(a, b, c, e)",
						},
						ByArith(radial),
					)
					openContraction := arg.Have(
						"and dilations contract it there",
						Statement{
							Binders: "∀a b c e x y t:real.",
							Hypotheses: []string{
								"&0 < a",
								"&0 < b",
								"&0 < c",
								"&0 < e",
								"&0 < x",
								"&0 < y",
								"&0 ≤ t",
								"t ≤ &1",
							},
							Conclusion: "D((&1 - t) * x + t * a, " +
								"    (&1 - t) * y + t * b, " +
								"    (&1 - t) * x + t * c, " +
								"    (&1 - t) * y + t * e) ≤ " +
								"t * D(a, b, c, e)",
						},
						ByArith(contraction),
					)
					N, seminorm := arg.ObtainAs[Fun2[Real, Real, Real]](
						"so on the open quadrant D is a seminorm N of the difference",
						"∃N:(real → real → real). "+
							"    (∀a b c e:real. &0 < a ∧ &0 < b ∧ &0 < c ∧ &0 < e ⇒ D(a, b, c, e) = N(c - a, e - b)) ∧ "+
							"    (∀x y:real. &0 ≤ N(x, y)) ∧ "+
							"    (∀x y a b:real. N(x + a, y + b) ≤ N(x, y) + N(a, b)) ∧ "+
							"    (∀x y t:real. N(t * x, t * y) = |t| * N(x, y)) ∧ "+
							"    (∀n:num. ∀p q:(num → real). W(n, λi:num. λj:num. N(p(i) - p(j), q(i) - q(j))))",
						By(
							wire,
							admissible,
							openContraction,
							openTriangle,
							openRadial,
							openSymmetric,
							At(interiorSeminorm, W, D)),
					)
					laws := arg.Conjuncts(
						seminorm,
						"on the open quadrant D is N at the difference",
						"N is nonnegative",
						"N is subadditive",
						"N is absolutely homogeneous",
						"the difference tables of N are admissible")
					scaling := arg.Have(
						"N is nonnegative and scales with every nonnegative factor",
						"∀x y t:real. &0 ≤ t ⇒ &0 ≤ N(x, y) ∧ N(t * x, t * y) = t * N(x, y)",
						ByArith(laws[3], laws[1], real_sgn_abs.AbsFixedIffNonneg),
					)
					closed := arg.Have(
						"on the closed quadrant D is N at the difference too",
						"∀a b c e:real. &0 ≤ a ∧ &0 ≤ b ∧ &0 ≤ c ∧ &0 ≤ e ⇒ D(a, b, c, e) = N(c - a, e - b)",
						By(triangle, radial, symmetric, laws[0], scaling, At(closedQuadrant, D, N)),
					)
					arg.Take(N)
					arg.Show(
						"N is the seminorm of the sector",
						By(laws[4], laws[2], closed, laws[3], laws[1]),
					)
				})
		}),
})}
