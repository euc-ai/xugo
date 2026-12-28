package disk_crossing

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/disk_compression/polygon_web"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/registry"
)

// CrossingExposure — at a quadrilateral a < b < c < d whose two diagonals carry
// at least k bits each, the polygon value is a sum over the words y of four
// digits below 2^k, weighted by the crossing indicator disk_cross(y): each term
// is the value of the web with k bits taken off both diagonals, its corner
// tables at a, b, c, d reading y(0), y(1), y(2), y(3) above the narrowed wire.
// Widening the wire (a, c) and then the wire (b, d) by k bits gives a double sum
// over the two top digits, the two ends of a diagonal reading one digit; the
// crossing indicator spreads the pair of digits over the four corners.
var CrossingExposure = crossingExposureThm{family.Add(registry.ProofEntry{
	Name: "CrossingExposure",
	Key:  "prop_4e49030c06012e7c",
	Reading: "The four corner digits are independent in the sum, and disk_cross(y) keeps only " +
		"the words whose opposite corners agree; the crossing rule then replaces that indicator " +
		"by a grid of local tables. Corner i reads y(i) at its entry facing the opposite corner.",
	Build: family.Sections(Statement{
		Binders: "∀N s w:num. " +
			"∀u:(prod(num, num) → num). " +
			"∀g:(num → num → (num → num) → real). " +
			"∀a b c d k:num. " +
			"∀x:(num → num).",
		Hypotheses: []string{
			"a < b",
			"b < c",
			"c < d",
			"d < N",
			"k ≤ u((a, c))",
			"u((a, c)) = u((c, a))",
			"k ≤ u((b, d))",
			"u((b, d)) = u((d, b))",
		},
		Conclusion: "polygon_value(N, s, w, u, g, x) = " +
			"Σ_{y∈«words»} polygon_value(N, s, w, «narrowed», «exposed»(y(0), y(1), y(2), y(3)), x) * " +
			"disk_cross(y)",
		Abbrev: Abbrev{
			{Name: "words", Text: "indexed_functions({i:num | i < 4}, λi:num. 0, λi:num. {j:num | j < 2 ^ k})"},
			{Name: "narrowed", Text: "λe:prod(num, num). " +
				"    COND(e = (a, c) ∨ e = (c, a) ∨ e = (b, d) ∨ e = (d, b), u(e) - k, u(e))"},
			{Name: "exposed", Text: "λy₀ y₁ y₂ y₃:num. λi z:num. λv:num → num. " +
				"    g(i, " +
				"        z, " +
				"        λj:num. " +
				"            COND((i, j) = (a, c), " +
				"                v(j) + 2 ^ (u((a, c)) - k) * y₀, " +
				"                COND((i, j) = (b, d), " +
				"                    v(j) + 2 ^ (u((b, d)) - k) * y₁, " +
				"                    COND((i, j) = (c, a), " +
				"                        v(j) + 2 ^ (u((a, c)) - k) * y₂, " +
				"                        COND((i, j) = (d, b), v(j) + 2 ^ (u((b, d)) - k) * y₃, v(j))))))"},
			{Name: "ac narrowed", Text: "λe:prod(num, num). " +
				"    COND(e = (b, d) ∨ e = (d, b), «narrowed»(e) + k, «narrowed»(e))"},
			{Name: "ac placed", Text: "λr:num. λi z:num. λv:num → num. " +
				"    g(i, " +
				"        z, " +
				"        λj:num. " +
				"            COND((i, j) = (a, c) ∨ (i, j) = (c, a), v(j) + 2 ^ «ac narrowed»((a, c)) * r, v(j)))"},
			{Name: "both placed", Text: "λr t:num. λi z:num. λv:num → num. " +
				"    «ac placed»(r, " +
				"        i, " +
				"        z, " +
				"        λj:num. " +
				"            COND((i, j) = (b, d) ∨ (i, j) = (d, b), v(j) + 2 ^ «narrowed»((b, d)) * t, v(j)))"},
		},
	},
		func(ctx *Script, headline string) *GoalStackNode {

			// Summing against the crossing indicator over the words of four digits
			// pairs the opposite digits: only the words (r, t, r, t) count.
			crossingSum := ctx.Lemma(Statement{
				Binders: "∀k:num. ∀F:(num → num → num → num → real).",
				Conclusion: "Σ_{y∈indexed_functions({i:num | i < 4}, λi:num. 0, λi:num. {j:num | j < 2 ^ k})} F(y(0), y(1), y(2), y(3)) * " +
					"disk_cross(y) = " +
					"Σ_{r<2 ^ k} Σ_{t<2 ^ k} F(r, t, r, t)",
			},
				func(a *Argument, k *Expr[Nat], F *Expr[Fun[Nat, Fun3[Nat, Nat, Nat, Real]]]) {
					digitwise := a.Have(
						"the crossing indicator compares opposite digits, and the "+
							"sum over the words is the fourfold sum over the digits",
						"Σ_{y∈«words»} F(y(0), y(1), y(2), y(3)) * disk_cross(y) = "+
							"Σ_{p<2 ^ k} Σ_{q<2 ^ k} Σ_{r<2 ^ k} Σ_{t<2 ^ k} F(p, q, r, t) * COND(p = r ∧ q = t, &1, &0)",
						Simp(Fwd(DiskCrossDef)),
						By(
							num_segment.FiniteBelowStrict,
							real_sum.FourfoldSum.At(
								a.TermAs[Fun[Nat, Set[Nat]]]("λi:num. {j:num | j < 2 ^ k}"),
								a.TermAs[Fun[Nat, Fun3[Nat, Nat, Nat, Real]]](
									"λp q r t:num. F(p, q, r, t) * COND(p = r ∧ q = t, &1, &0)"))))
					perPair := a.Have(
						"leading digits p and q keep only the word (p, q, p, q)",
						Statement{
							Binders:    "∀p q:num.",
							Hypotheses: []string{"p < 2 ^ k", "q < 2 ^ k"},
							Conclusion: "Σ_{r<2 ^ k} Σ_{t<2 ^ k} F(p, q, r, t) * COND(p = r ∧ q = t, &1, &0) = F(p, q, p, q)",
						},
						Derive(func(b *Argument) {
							b.FixAs[Nat]("p")
							b.FixAs[Nat]("q")
							bounds := b.Assume()
							onlyAt := b.Have(
								"the term at (r, t) is F(p, q, p, q) at r = p and t = q, and 0 elsewhere",
								"∀r t:num. "+
									"    F(p, q, r, t) * COND(p = r ∧ q = t, &1, &0) = COND(t = q, COND(r = p, F(p, q, p, q), &0), &0)",
								Derive(func(c *Argument) {
									c.FixAs[Nat]("r")
									c.FixAs[Nat]("t")
									c.Show(
										"compare r with p and t with q",
										ByArith())
								}))
							lastDigit := b.Have(
								"summing over t keeps the term at t = q, a digit",
								"∀r:num. Σ_{t<2 ^ k} F(p, q, r, t) * COND(p = r ∧ q = t, &1, &0) = COND(r = p, F(p, q, p, q), &0)",
								Derive(func(c *Argument) {
									c.FixAs[Nat]("r")
									c.Show(
										"the one term left",
										Simp(Fwd(onlyAt), Fwd(real_sum.Delta)),
										By(bounds))
								}))
							b.Show(
								"summing over r keeps the term at r = p, a digit",
								Simp(Fwd(lastDigit), Fwd(real_sum.Delta)),
								By(bounds))
						}))
					perFirst := a.Have(
						"so a first digit p contributes the sum of F(p, q, p, q) over q",
						Statement{
							Binders:    "∀p:num.",
							Hypotheses: []string{"p < 2 ^ k"},
							Conclusion: "Σ_{q<2 ^ k} Σ_{r<2 ^ k} Σ_{t<2 ^ k} F(p, q, r, t) * COND(p = r ∧ q = t, &1, &0) = " +
								"Σ_{q<2 ^ k} F(p, q, p, q)",
						},
						Derive(func(b *Argument) {
							b.FixAs[Nat]("p")
							below := b.Assume()
							b.Show(
								"add up over q",
								By(
									perPair,
									below,
									At(
										real_sum.Congruence.Inst[Nat](),
										b.TermAs[Set[Nat]]("{q:num | q < 2 ^ k}"),
										b.TermAs[Fun[Nat, Real]](
											"λq:num. Σ_{r<2 ^ k} Σ_{t<2 ^ k} F(p, q, r, t) * COND(p = r ∧ q = t, &1, &0)"),
										b.TermAs[Fun[Nat, Real]]("λq:num. F(p, q, p, q)"))))
						}))
					a.Show(
						"add up over the first digits",
						By(
							digitwise,
							perFirst,
							At(
								real_sum.Congruence.Inst[Nat](),
								a.TermAs[Set[Nat]]("{p:num | p < 2 ^ k}"),
								a.TermAs[Fun[Nat, Real]](
									"λp:num. Σ_{q<2 ^ k} Σ_{r<2 ^ k} Σ_{t<2 ^ k} F(p, q, r, t) * COND(p = r ∧ q = t, &1, &0)"),
								a.TermAs[Fun[Nat, Real]]("λp:num. Σ_{q<2 ^ k} F(p, q, p, q)"))))
				})

			return ctx.Theorem(headline,
				func(
					arg *Argument,
					N, s, w *Expr[Nat],
					u *Arrow[Prod[Nat, Nat], Nat],
					g *Expr[Fun3[Nat, Nat, Fun[Nat, Nat], Real]],
					a, b, c, d, k *Expr[Nat],
					x *Arrow[Nat, Nat],
					ab, bc, cd, dN, kAC, acSymmetric, kBD, bdSymmetric Fact,
				) {
					narrowed := arg.TermAs[Fun[Prod[Nat, Nat], Nat]]("«narrowed»")
					acNarrowed := arg.TermAs[Fun[Prod[Nat, Nat], Nat]]("«ac narrowed»")
					narrowedSymmetric := arg.Have(
						"the narrowed web is symmetric on the diagonal (b, d)",
						"«narrowed»((b, d)) = «narrowed»((d, b))",
						By(Normalized, bdSymmetric))
					acSymmetricNarrowed := arg.Have(
						"the web narrowed on (a, c) alone is symmetric on (a, c)",
						"«ac narrowed»((a, c)) = «ac narrowed»((c, a))",
						ByArith(ab, bc, cd, acSymmetric, pairs.PairEq))
					restored := arg.Have(
						"giving k bits back to the wire (a, c) of the web narrowed there restores u",
						"u = λe:prod(num, num). COND(e = (a, c) ∨ e = (c, a), «ac narrowed»(e) + k, «ac narrowed»(e))",
						Derive(func(p *Argument) {
							p.Do(Funext())
							p.FixAs[Prod[Nat, Nat]]("e")
							p.Cases(p.TermAs[Bool]("e = (a, c) ∨ e = (c, a)"))
							p.When(
								"e is an end of the diagonal (a, c): k bits were taken off and given back",
								func(q *Argument, onAC Fact) {
									q.Do(onAC.SplitDisj(
										LeftHolds(
											"e is (a, c)",
											Given(func(r *Argument, atAC Fact) {
												r.Show(
													"u((a, c)) - k + k is u((a, c))",
													atAC.Rw(),
													ByArith(ab, bc, cd, kAC, pairs.PairEq))
											})),
										RightHolds(
											"e is (c, a)",
											Given(func(r *Argument, atCA Fact) {
												r.Show(
													"u((c, a)) - k + k is u((c, a))",
													atCA.Rw(),
													ByArith(ab, bc, cd, kAC, acSymmetric, pairs.PairEq))
											}))))
								})
							p.Otherwise(
								"e is off the diagonal (a, c)",
								func(q *Argument, offAC Fact) {
									q.Cases(q.TermAs[Bool]("e = (b, d) ∨ e = (d, b)"))
									q.When(
										"e is an end of the diagonal (b, d): k bits were taken off and given back",
										func(r *Argument, onBD Fact) {
											r.Do(onBD.SplitDisj(
												LeftHolds(
													"e is (b, d)",
													Given(func(t *Argument, atBD Fact) {
														t.Show(
															"u((b, d)) - k + k is u((b, d))",
															atBD.Rw(),
															ByArith(ab, bc, cd, kBD, pairs.PairEq))
													})),
												RightHolds(
													"e is (d, b)",
													Given(func(t *Argument, atDB Fact) {
														t.Show(
															"u((d, b)) - k + k is u((d, b))",
															atDB.Rw(),
															ByArith(ab, bc, cd, kBD, bdSymmetric, pairs.PairEq))
													}))))
										})
									q.Otherwise(
										"e is on neither diagonal, where nothing changed",
										func(r *Argument, offBD Fact) {
											r.Show(
												"u(e) is untouched",
												By(offAC, offBD))
										})
								})
						}))
					sites := arg.Have(
						"the corners a, b, c are positions of the polygon",
						"a < N ∧ b < N ∧ c < N",
						ByArith(ab, bc, cd, dN))
					acWire := arg.Have(
						"widen the wire (a, c) of the web narrowed there by k bits: the value splits over its top digit r",
						"polygon_value(N, s, w, u, g, x) = "+
							"Σ_{r<2 ^ k} polygon_value(N, s, w, «ac narrowed», «ac placed»(r), x)",
						By(
							restored,
							acSymmetricNarrowed,
							sites,
							At(polygon_web.PolygonValueWire, N, s, w, acNarrowed, g, a, c, k, x)))
					bdWire := arg.Have(
						"then widen the wire (b, d) of the narrowed web by k bits: each term splits over its top digit t",
						"∀r:num. "+
							"    polygon_value(N, s, w, «ac narrowed», «ac placed»(r), x) = "+
							"    Σ_{t<2 ^ k} polygon_value(N, s, w, «narrowed», «both placed»(r, t), x)",
						Derive(func(p *Argument) {
							p.FixAs[Nat]("r")
							p.Show(
								"the wire (b, d) under the tables with r placed on (a, c)",
								By(
									dN,
									narrowedSymmetric,
									sites,
									At(
										polygon_web.PolygonValueWire,
										N,
										s,
										w,
										narrowed,
										p.TermAs[Fun3[Nat, Nat, Fun[Nat, Nat], Real]]("«ac placed»(r)"),
										b,
										d,
										k,
										x)))
						}))
					corners := arg.Have(
						"the two placements read, at the four corners, the digits r, t, r, t",
						"∀r t i j:num. ∀v:num → num. "+
							"    COND((i, j) = (a, c) ∨ (i, j) = (c, a), "+
							"        COND((i, j) = (b, d) ∨ (i, j) = (d, b), v(j) + 2 ^ «narrowed»((b, d)) * t, v(j)) + "+
							"        2 ^ «ac narrowed»((a, c)) * r, "+
							"        COND((i, j) = (b, d) ∨ (i, j) = (d, b), v(j) + 2 ^ «narrowed»((b, d)) * t, v(j))) = "+
							"    COND((i, j) = (a, c), "+
							"        v(j) + 2 ^ (u((a, c)) - k) * r, "+
							"        COND((i, j) = (b, d), "+
							"            v(j) + 2 ^ (u((b, d)) - k) * t, "+
							"            COND((i, j) = (c, a), "+
							"                v(j) + 2 ^ (u((a, c)) - k) * r, "+
							"                COND((i, j) = (d, b), v(j) + 2 ^ (u((b, d)) - k) * t, v(j)))))",
						Derive(func(p *Argument) {
							p.FixAs[Nat]("r")
							p.FixAs[Nat]("t")
							p.FixAs[Nat]("i")
							p.FixAs[Nat]("j")
							p.FixAs[Fun[Nat, Nat]]("v")
							p.Show(
								"the diagonals are distinct wires: compare (i, j) with the corners",
								Simp(Fwd(pairs.PairEq)),
								ByArith(ab, bc, cd))
						}))
					tables := arg.Have(
						"so the tables with both digits placed are the exposed tables at r, t, r, t",
						"∀r t:num. "+
							"    polygon_value(N, s, w, «narrowed», «both placed»(r, t), x) = "+
							"    polygon_value(N, s, w, «narrowed», «exposed»(r, t, r, t), x)",
						Derive(func(p *Argument) {
							p.FixAs[Nat]("r")
							p.FixAs[Nat]("t")
							p.Show(
								"rewrite every corner reading",
								Simp(Fwd(corners)),
								Refl())
						}))
					perDigit := arg.Have(
						"each top digit r on (a, c) contributes a sum over the top digit t on (b, d)",
						"∀r:num. "+
							"    polygon_value(N, s, w, «ac narrowed», «ac placed»(r), x) = "+
							"    Σ_{t<2 ^ k} polygon_value(N, s, w, «narrowed», «exposed»(r, t, r, t), x)",
						Derive(func(p *Argument) {
							r := p.FixAs[Nat]("r")
							p.Show(
								"the sum over t, term by term",
								By(
									bdWire.At(r),
									tables,
									At(
										real_sum.Congruence.Inst[Nat](),
										p.TermAs[Set[Nat]]("{t:num | t < 2 ^ k}"),
										p.TermAs[Fun[Nat, Real]]("λt:num. polygon_value(N, s, w, «narrowed», «both placed»(r, t), x)"),
										p.TermAs[Fun[Nat, Real]](
											"λt:num. polygon_value(N, s, w, «narrowed», «exposed»(r, t, r, t), x)"))))
						}))
					merged := arg.Have(
						"with both diagonals exposed, the value is a double sum over the two top digits",
						"polygon_value(N, s, w, u, g, x) = "+
							"Σ_{r<2 ^ k} Σ_{t<2 ^ k} polygon_value(N, s, w, «narrowed», «exposed»(r, t, r, t), x)",
						By(
							acWire,
							perDigit,
							At(
								real_sum.Congruence.Inst[Nat](),
								arg.TermAs[Set[Nat]]("{r:num | r < 2 ^ k}"),
								arg.TermAs[Fun[Nat, Real]]("λr:num. polygon_value(N, s, w, «ac narrowed», «ac placed»(r), x)"),
								arg.TermAs[Fun[Nat, Real]](
									"λr:num. Σ_{t<2 ^ k} polygon_value(N, s, w, «narrowed», «exposed»(r, t, r, t), x)"))))
					arg.Show(
						"the crossing indicator spreads the two digits over the four corners",
						By(
							merged,
							At(
								crossingSum,
								k,
								arg.TermAs[Fun[Nat, Fun3[Nat, Nat, Nat, Real]]](
									"λα β γ δ:num. polygon_value(N, s, w, «narrowed», «exposed»(α, β, γ, δ), x)"))))
				})
		}),
})}

// ExposureCornerTables — the exposed tables of CrossingExposure are cornered
// tables: at each corner of the quadrilateral a < b < c < d only the diagonal
// leaving that corner carries a digit, so the exposed table at the word
// (y₀, y₁, y₂, y₃) reads, at the i-th corner, the table exposed at the word
// with every digit y_i, and g away from the corners. The corners are
// distinct, so at each one the placements on the other three ends fall away.
var ExposureCornerTables = exposureCornerTablesThm{family.Add(registry.ProofEntry{
	Name: "ExposureCornerTables",
	Key:  "prop_60ef3c86f24dc188",
	Build: family.Theorem(Statement{
		Binders: "∀u:(prod(num, num) → num). " +
			"∀g:(num → num → (num → num) → real). " +
			"∀a b c d k y₀ y₁ y₂ y₃:num.",
		Hypotheses: []string{
			"a < b",
			"b < c",
			"c < d",
		},
		Conclusion: "«exposed»(y₀, y₁, y₂, y₃) = " +
			"«cornered»(«exposed»(y₀, y₀, y₀, y₀, a), " +
			"    «exposed»(y₁, y₁, y₁, y₁, b), " +
			"    «exposed»(y₂, y₂, y₂, y₂, c), " +
			"    «exposed»(y₃, y₃, y₃, y₃, d))",
		Abbrev: Abbrev{
			{Name: "exposed", Text: "λy₀ y₁ y₂ y₃:num. λi z:num. λv:num → num. " +
				"    g(i, " +
				"        z, " +
				"        λj:num. " +
				"            COND((i, j) = (a, c), " +
				"                v(j) + 2 ^ (u((a, c)) - k) * y₀, " +
				"                COND((i, j) = (b, d), " +
				"                    v(j) + 2 ^ (u((b, d)) - k) * y₁, " +
				"                    COND((i, j) = (c, a), " +
				"                        v(j) + 2 ^ (u((a, c)) - k) * y₂, " +
				"                        COND((i, j) = (d, b), v(j) + 2 ^ (u((b, d)) - k) * y₃, v(j))))))"},
			{Name: "cornered", Text: "λt₀ t₁ t₂ t₃:num → (num → num) → real. λv z:num. λr:num → num. " +
				"    COND(v = a, " +
				"        t₀(z, r), " +
				"        COND(v = b, t₁(z, r), COND(v = c, t₂(z, r), COND(v = d, t₃(z, r), g(v, z, r)))))"},
		},
	},
		func(
			arg *Argument,
			u *Arrow[Prod[Nat, Nat], Nat],
			g *Expr[Fun3[Nat, Nat, Fun[Nat, Nat], Real]],
			a, b, c, d, k, y0, y1, y2, y3 *Expr[Nat],
			ab, bc, cd Fact,
		) {
			distinct := arg.Have(
				"the four corners are distinct",
				"a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d",
				ByArith(ab, bc, cd))
			arg.Do(Funext())
			arg.FixAs[Nat]("i")
			arg.FixAs[Nat]("z")
			arg.FixAs[Fun[Nat, Nat]]("v")
			offA := arg.Unless(
				arg.TermAs[Bool]("i = a"),
				"at the corner a only the end (a, c) carries a digit, y₀",
				Given(func(p *Argument, atA Fact) {
					p.Show(
						"the placements at the other ends fall away",
						Simp(Fwd(atA), Fwd(pairs.PairEq), Fwd(distinct)),
						Refl())
				}))
			offB := arg.Unless(
				arg.TermAs[Bool]("i = b"),
				"at the corner b only the end (b, d) carries a digit, y₁",
				Given(func(p *Argument, atB Fact) {
					p.Show(
						"the placements at the other ends fall away",
						Simp(Fwd(atB), Fwd(pairs.PairEq), Fwd(distinct)),
						Refl())
				}))
			offC := arg.Unless(
				arg.TermAs[Bool]("i = c"),
				"at the corner c only the end (c, a) carries a digit, y₂",
				Given(func(p *Argument, atC Fact) {
					p.Show(
						"the placements at the other ends fall away",
						Simp(Fwd(atC), Fwd(pairs.PairEq), Fwd(distinct)),
						Refl())
				}))
			offD := arg.Unless(
				arg.TermAs[Bool]("i = d"),
				"at the corner d only the end (d, b) carries a digit, y₃",
				Given(func(p *Argument, atD Fact) {
					p.Show(
						"the placements at the other ends fall away",
						Simp(Fwd(atD), Fwd(pairs.PairEq), Fwd(distinct)),
						Refl())
				}))
			arg.Show(
				"away from the corners no end carries a digit, and both tables are g",
				Simp(Fwd(pairs.PairEq)),
				ByArith(offA, offB, offC, offD))
		}),
})}
