// Finite grids in ℝⁿ: a box is covered, to within one spacing in every
// coordinate, by a grid of a prescribed spacing; and a slab of ℝⁿ⁺¹, a
// box times a short height interval, by finitely many cubes whose total
// volume is linear in the slab's thickness.

package euclidean_topology

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/carrier"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/real/real_archimedean"
	"github.com/euc-ai/xugo/library/proofs/real/real_order_field"
	"github.com/euc-ai/xugo/library/proofs/real/real_order_ring"
	"github.com/euc-ai/xugo/library/proofs/real/real_pow"
	"github.com/euc-ai/xugo/library/proofs/real/real_sgn_abs"
	"github.com/euc-ai/xugo/library/proofs/real/tower/real_construction"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_space"
	"github.com/euc-ai/xugo/library/registry"
)

// BoxGridCover — the box of n-vectors with coordinates in [-B, B] is
// covered, to within one grid spacing in every coordinate, by a grid with
// p + 1 possible values per coordinate. Each coordinate is rounded up
// to the first grid value that reaches it.
var BoxGridCover = boxGridCoverThm{family.Add(registry.ProofEntry{
	Name: "BoxGridCover",
	Key:  "prop_66194926dade55d4",
	Build: family.Sections(Statement{
		Binders: "∀n p:num. ∀B:real.",
		Hypotheses: []string{
			"0 < p",
			"&0 < B",
		},
		Conclusion: "∃g:(num → num → real). " +
			"    (∀k:num. k < «gridSize» ⇒ vec⟨n⟩(g(k))) ∧ " +
			"    (∀x:(num → real). " +
			"        vec⟨n⟩(x) ∧ (∀i:num. i < n ⇒ |x(i)| ≤ B) ⇒ " +
			"        ∃k:num. k < «gridSize» ∧ (∀i:num. i < n ⇒ |x(i) - g(k, i)| ≤ «step»))",
		Abbrev: Abbrev{
			{Name: "coordinates", Text: "{i:num | i < n}"},
			{Name: "levels", Text: "{j:num | j < p + 1}"},
			{Name: "grid", Text: "{f:(num → num) | " +
				"    (∀i:num. i ∈ «coordinates» ⇒ f(i) ∈ «levels») ∧ (∀i:num. i ∉ «coordinates» ⇒ f(i) = junk)}"},
			{Name: "gridSize", Text: "(p + 1) ^ n"},
			{Name: "step", Text: "(&2 * B) / &p"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		roundUp := ctx.Lemma(Statement{
			Binders: "∀p:num. ∀a d x:real.",
			Hypotheses: []string{
				"&0 < d",
				"a ≤ x",
				"x ≤ a + d * &p",
			},
			Conclusion: "∃j:num. j < p + 1 ∧ |x - (a + d * &j)| ≤ d",
		}, func(b *Argument, p *Expr[Nat], a, d, x *Expr[Real], interval Fact) {
			j, least := b.ObtainAs[Nat](
				"choose the first grid point at or above x, since the endpoint p reaches x",
				"∃j:num. x ≤ a + d * &j ∧ (∀m:num. m < j ⇒ ¬(x ≤ a + d * &m))",
				By(interval, nat_order.WellOrdering.At(b.TermAs[Set[Nat]]("λm:num. x ≤ a + d * &m"))))
			parts := b.Conjuncts(
				least,
				"the grid point j reaches x",
				"no earlier grid point reaches x")
			reaches, minimal := parts[0], parts[1]
			b.Take(j)
			b.Do(SplitConj(
				Case(
					"j is at most p because the point at p reaches x",
					ByArith(minimal.At(p), interval)),
				Case(
					"the distance from x to the grid point is at most one step",
					Simp(Fwd(real_sgn_abs.AbsBounds)),
					Derive(func(c *Argument) {
						c.Cases(c.Term("j = 0"))
						c.When(
							"at j = 0 the lower endpoint coincides with x",
							func(e *Argument, zero Fact) {
								e.Show(
									"the error is zero",
									ByArith(zero, reaches, interval))
							})
						c.Otherwise(
							"at a positive j the previous grid point is below x",
							func(e *Argument, nonzero Fact) {
								pred := e.TermAs[Nat]("j - 1")
								predecessor := e.Have(
									"j is the successor of its strictly smaller predecessor",
									"j = j - 1 + 1 ∧ j - 1 < j",
									ByArith(nonzero))
								cast := e.Have(
									"the two indices differ by one when read as reals",
									"&j = &(j - 1) + &1",
									By(predecessor, real_construction.OfNumAdd.At(pred, e.TermAs[Nat]("1"))))
								e.Show(
									"the previous value is below x and j reaches it, so the error is at most d",
									ByArith(minimal.At(pred), cast, reaches, predecessor, interval))
							})
					}))))
		})
		return ctx.Theorem(headline, func(a *Argument, n, p *Expr[Nat], B *Expr[Real], positive Fact) {
			coordinates := a.TermAs[Set[Nat]]("«coordinates»")
			levels := a.TermAs[Set[Nat]]("«levels»")
			levelCount := a.TermAs[Nat]("p + 1")
			grid := a.TermAs[Set[Fun[Nat, Nat]]]("«grid»")
			size := a.Have(
				"the grid allows any of p + 1 levels at each of n coordinates and fixes all remaining values",
				"has_size(«grid», «gridSize»)",
				By(
					num_segment.HasSizeBelowStrict.At(n),
					num_segment.HasSizeBelowStrict.At(levelCount),
					cardinality.HasSizeFunspace.At(coordinates, levels, n, levelCount, a.TermAs[Nat]("junk"))))
			gridSize := a.Unfolded(size, cardinality.HasSizeDef)
			_, enumeration := a.ObtainAs[Fun2[Nat, Nat, Nat]](
				"the finite grid has an enumeration e",
				"∃e:(num → num → num). "+
					"    (∀k:num. k < card(«grid») ⇒ e(k) ∈ «grid») ∧ "+
					"    (∀f:(num → num). f ∈ «grid» ⇒ ∃k:num. k < card(«grid») ∧ e(k) = f) ∧ "+
					"    injective_on({k:num | k < card(«grid»)}, e)",
				By(gridSize, num_segment.FiniteEnumeration.At(grid)))
			onto := a.Conjuncts(
				enumeration,
				"the enumerated functions belong to the grid",
				"every grid function has an index",
				"the enumeration has distinct entries")[1]

			realP := a.TermAs[Real]("&p")
			realPositive := a.Have(
				"the number of steps is positive as a real number",
				"&0 < &p",
				By(positive, real_order_ring.OfNumLessThan.At(a.TermAs[Nat]("0"), p)))
			step := a.TermAs[Real]("«step»")
			width := a.TermAs[Real]("&2 * B")
			stepPositive := a.Have(
				"the grid spacing is positive",
				"&0 < «step»",
				ByArith(realPositive, positive, real_order_field.DivPos.At(width, realP)))
			spans := a.Have(
				"p steps span the width of the box",
				"«step» * &p = &2 * B",
				By(realPositive, real_order_field.EqDivMulLeft.At(step, width, realP)))
			origin := a.TermAs[Real]("-B")

			a.Take(a.TermAs[Fun2[Nat, Nat, Real]]("λk:num. λi:num. COND(i < n, -B + «step» * &(e(k, i)), &0)"))
			a.Do(SplitConj(
				Case(
					"each grid point is a vector because its coordinates from n onwards are zero",
					Simp(Fwd(vec_space.VecDef)),
					ByArith()),
				Case(
					"rounding every active coordinate gives one grid point within the required spacing",
					Derive(func(b *Argument) {
						b.FixAs[Fun[Nat, Real]]("x")
						box := b.Conjuncts(
							b.Assume(),
							"x is an n-vector",
							"the active coordinates lie in the box")[1]
						coordinateChoices := b.Have(
							"round each active coordinate to one of the allowed levels",
							"∀i:num. i < n ⇒ ∃j:num. j < p + 1 ∧ |x(i) - (-B + «step» * &j)| ≤ «step»",
							Derive(func(c *Argument) {
								i := c.FixAs[Nat]("i")
								active := c.Assume()
								xi := c.TermAs[Real]("x(i)")
								bounds := c.Have(
									"this coordinate lies between the ends of the box",
									"-B ≤ x(i) ∧ x(i) ≤ B",
									By(box.At(i), active, real_sgn_abs.AbsBounds.At(xi, B)))
								endpoint := c.Have(
									"the last grid point is at the upper end of the box",
									"x(i) ≤ -B + «step» * &p",
									ByArith(spans, bounds))
								c.Show(
									"the first grid point reaching the coordinate supplies its level",
									By(bounds, stepPositive, endpoint, At(roundUp, p, origin, step, xi)))
							}))
						f, chosen := b.ObtainAs[Fun[Nat, Nat]](
							"choose one level f(i) for every active coordinate",
							"∃f:(num → num). ∀i:num. i < n ⇒ f(i) < p + 1 ∧ |x(i) - (-B + «step» * &(f(i)))| ≤ «step»",
							By(coordinateChoices))
						padded := b.TermAs[Fun[Nat, Nat]]("tuple_take(n, f)")
						activeLevels := b.Have(
							"padding leaves the levels at active coordinates unchanged",
							"∀i:num. i < n ⇒ tuple_take(n, f, i) < p + 1",
							Derive(func(c *Argument) {
								i := c.FixAs[Nat]("i")
								active := c.Assume()
								c.Show(
									"the active level is the one chosen for this coordinate",
									By(chosen.At(i), active, carrier.TakeBeta.At(n, i, f)))
							}))
						padding := b.Have(
							"padding fixes every coordinate outside the active range",
							"∀i:num. ¬(i < n) ⇒ tuple_take(n, f, i) = junk",
							By(carrier.TakeClosed.At(n, f), carrier.TupleDef.At(n, padded)))
						paddedInGrid := b.Have(
							"the padded function belongs to the grid",
							"tuple_take(n, f) ∈ «grid»",
							BySets(padding, activeLevels))
						k, indexed := b.ObtainAs[Nat](
							"the enumeration gives the index of this grid point",
							"∃k:num. k < «gridSize» ∧ e(k) = tuple_take(n, f)",
							By(onto.At(padded), paddedInGrid, gridSize))

						b.Take(k)
						b.Do(SplitConj(
							Case(
								"the index lies in the grid enumeration",
								By(indexed)),
							Case(
								"every active coordinate of the indexed point has the chosen level",
								Derive(func(c *Argument) {
									i := c.FixAs[Nat]("i")
									active := c.Assume()
									level := c.Have(
										"the indexed level agrees with the chosen level",
										"e(k, i) = f(i)",
										By(Normalized, active, indexed, carrier.TakeBeta.At(n, i, f)))
									c.Show(
										"this coordinate has the error bound guaranteed by the chosen level",
										ByArith(chosen.At(i), active, level))
								}))))
					}))))
		})
	}),
})}

// TubeGridCover — finitely many open cubes of half-width 4δ, edge 8δ,
// cover a tube of ℝⁿ⁺¹ with a total volume linear in its thickness δ.
// The tube is a slab: the box of half-width r about c in the n
// horizontal coordinates times the height interval of half-height 2δ
// about h. With p the least natural with 2r ≤ pδ, the centres are at
// most (p + 1)ⁿ points of a grid of spacing at most δ across, set at
// height h, and (p + 1)δ ≤ 4r turns their count into the volume bound.
// Each point of the slab lies within δ of a centre across and within 2δ
// in height: the cubes are the size the citers cover with, larger than
// the proof needs.
var TubeGridCover = tubeGridCoverThm{family.Add(registry.ProofEntry{
	Name: "TubeGridCover",
	Key:  "prop_55c9ea0ba35edf42",
	Build: family.Theorem(Statement{
		Binders: "∀n:num. ∀c:(num → real). ∀r δ h:real.",
		Hypotheses: []string{
			"&0 < δ",
			"δ ≤ r",
		},
		Conclusion: "∃C:set(num → real). " +
			"    finite(C) ∧ " +
			"    (∀u:(num → real). u ∈ C ⇒ vec⟨n + 1⟩(u)) ∧ " +
			"    (∀z:(num → real). " +
			"        (∀i:num. i < n ⇒ |z(i) - c(i)| ≤ r) ∧ |z(n) - h| ≤ &2 * δ ⇒ " +
			"        ∃u:(num → real). u ∈ C ∧ (∀i:num. i < n + 1 ⇒ |z(i) - u(i)| < &4 * δ)) ∧ " +
			"    &card(C) * (&8 * δ) ^ (n + 1) ≤ &8 ^ (n + 1) * &2 ^ n * δ * (&2 * r) ^ n",
	}, func(a *Argument, n *Expr[Nat], c *Arrow[Nat, Real], r, δ, h *Expr[Real], thickness Fact) {
		type point = Fun[Nat, Real]
		twoR := a.TermAs[Real]("&2 * r")
		exists := a.Have(
			"some natural multiple of δ reaches the horizontal width",
			"∃q:num. &2 * r ≤ &q * δ",
			Derive(func(b *Argument) {
				q, above := b.ObtainAs[Nat](
					"the Archimedean bound supplies a larger multiple",
					"∃q:num. &2 * r < &q * δ",
					By(thickness, real_archimedean.Archimedean.At(δ, twoR)))
				b.Take(q)
				b.Show(
					"the strict bound implies the weak one",
					ByArith(above))
			}))
		p, least := a.ObtainAs[Nat](
			"choose the first natural multiple that reaches the width",
			"∃p:num. &2 * r ≤ &p * δ ∧ (∀m:num. m < p ⇒ ¬(&2 * r ≤ &m * δ))",
			By(exists, nat_order.WellOrdering.At(a.TermAs[Set[Nat]]("λm:num. &2 * r ≤ &m * δ"))),
			Named("p"))
		minimal := a.Conjuncts(
			least,
			"the p-th multiple reaches the width",
			"earlier multiples fall short")
		pPositive := a.Have(
			"the grid has positive resolution",
			"0 < p",
			ByArith(thickness, minimal[0]))
		rPositive := a.Have(
			"the horizontal width is positive",
			"&0 < r",
			ByArith(thickness))
		pred := a.TermAs[Nat]("p - 1")
		one := a.TermAs[Nat]("1")
		predStep := a.Have(
			"the predecessor is smaller and one step below p",
			"p - 1 < p ∧ p = (p - 1) + 1",
			ByArith(pPositive))
		short := a.Have(
			"the predecessor multiple falls below the width",
			"&(p - 1) * δ < &2 * r",
			ByArith(predStep, minimal[1].At(pred)))
		succCast := a.Have(
			"the real casts of p and its predecessor differ by one",
			"&p = &(p - 1) + &1",
			By(predStep, real_construction.OfNumAdd.At(pred, one)))
		scale := a.Have(
			"the spacing δ times the number of horizontal levels is at most four radii",
			"&(p + 1) * δ ≤ &4 * r",
			ByArith(thickness, succCast, short, real_construction.OfNumAdd.At(p, one)))
		step := a.Have(
			"the horizontal box grid has spacing at most δ",
			"&2 * r / &p ≤ δ",
			ByArith(pPositive, minimal[0]))
		_, grid := a.ObtainAs[Fun2[Nat, Nat, Real]](
			"take a grid for the horizontal box at the origin",
			"∃g:(num → num → real). "+
				"    (∀k:num. k < (p + 1) ^ n ⇒ vec⟨n⟩(g(k))) ∧ "+
				"    (∀x:(num → real). "+
				"        vec⟨n⟩(x) ∧ (∀i:num. i < n ⇒ |x(i)| ≤ r) ⇒ "+
				"        ∃k:num. k < (p + 1) ^ n ∧ (∀i:num. i < n ⇒ |x(i) - g(k, i)| ≤ &2 * r / &p))",
			By(pPositive, rPositive, At(BoxGridCover, n, p, r)),
			Named("g"))
		gridCover := a.Conjuncts(
			grid,
			"the grid centers are n-vectors",
			"the grid approximates every point in the box")[1]
		G, centres := a.LetAs[Fun[Nat, point]](
			"G", "λk:num. λi:num. COND(i < n, g(k, i) + c(i), COND(i = n, h, &0))")
		D, domain := a.LetAs[Set[Nat]]("D", "{k:num | k < (p + 1) ^ n}")
		C, image := a.LetAs[Set[point]]("C", "image(G, D)")
		levels := a.TermAs[Nat]("p + 1")
		count := a.TermAs[Nat]("(p + 1) ^ n")
		indexSet := a.TermAs[Set[Nat]]("{k:num | k < (p + 1) ^ n}")
		finiteD := a.Have(
			"the index set is finite",
			"finite(D)",
			By(domain, num_segment.FiniteBelowStrict.At(count)))
		finite := a.Have(
			"the image of the grid indices is finite",
			"finite(C)",
			By(Normalized, finiteD, image, finite_set.FiniteImage.At(G, D)))
		cardD := a.Have(
			"the index set has the grid size",
			"card(D) = (p + 1) ^ n",
			By(domain, num_segment.HasSizeBelowStrict.At(count), cardinality.HasSizeDef.At(indexSet, count)))
		cardC := a.Have(
			"the image has at most as many points as the grid has indices",
			"card(C) ≤ (p + 1) ^ n",
			By(Normalized, finiteD, image, cardD, cardinality.CardImageLe.At(G, D)))
		padded := a.Have(
			"the centers vanish above the appended height coordinate",
			"∀k:num. vec⟨n + 1⟩(G(k))",
			Derive(func(b *Argument) {
				b.FixAs[Nat]("k")
				b.Do(Simp(Fwd(vec_space.VecDef)))
				b.FixAs[Nat]("i")
				past := b.Assume()
				b.Show(
					"neither the horizontal nor the height branch applies",
					centres.Rw(),
					CondRewrite(),
					ByArith(past))
			}))
		vectors := a.Have(
			"all image centers are vectors in the tube's ambient dimension",
			"∀u:(num → real). u ∈ C ⇒ vec⟨n + 1⟩(u)",
			By(
				image,
				padded,
				set_image.ForallInImage.At(G, D, a.TermAs[Fun[point, Bool]]("λu:(num → real). vec⟨n + 1⟩(u)"))))
		cover := a.Have(
			"every point of the tube is close to a translated grid center",
			Statement{
				Binders: "∀z:(num → real).",
				Hypotheses: []string{
					"∀i:num. i < n ⇒ |z(i) - c(i)| ≤ r",
					"|z(n) - h| ≤ &2 * δ",
				},
				Conclusion: "∃u:(num → real). u ∈ C ∧ (∀i:num. i < n + 1 ⇒ |z(i) - u(i)| < &4 * δ)",
			},
			Derive(func(b *Argument) {
				b.FixAs[point]("z")
				tube := b.Assume()
				Y, shift := b.LetAs[point]("Y", "λi:num. COND(i < n, z(i) - c(i), &0)")
				vector := b.Have(
					"padding the translated horizontal coordinates gives an n-vector",
					"vec⟨n⟩(Y)",
					Derive(func(d *Argument) {
						d.Do(Simp(Fwd(vec_space.VecDef)))
						d.FixAs[Nat]("i")
						past := d.Assume()
						d.Show(
							"the padding vanishes past the horizontal coordinates",
							shift.Rw(),
							CondRewrite(),
							ByArith(past))
					}))
				horizontal := b.Have(
					"the translated vector uses the coordinate difference",
					"∀i:num. i < n ⇒ Y(i) = z(i) - c(i)",
					Derive(func(d *Argument) {
						d.FixAs[Nat]("i")
						active := d.Assume()
						d.Show(
							"the horizontal branch applies",
							shift.Rw(),
							CondRewrite(),
							ByArith(active))
					}))
				bounded := b.Have(
					"the translated vector lies in the box at the origin",
					"∀i:num. i < n ⇒ |Y(i)| ≤ r",
					Derive(func(d *Argument) {
						i := d.FixAs[Nat]("i")
						active := d.Assume()
						d.Show(
							"use the horizontal inequalities of the tube",
							By(Normalized, active, horizontal.At(i), tube))
					}))
				k, hit := b.ObtainAs[Nat](
					"the origin-centered grid supplies an approximating index",
					"∃k:num. k < (p + 1) ^ n ∧ (∀i:num. i < n ⇒ |Y(i) - g(k, i)| ≤ &2 * r / &p)",
					By(vector, bounded, gridCover.At(Y)),
					Named("k"))
				hitParts := b.Conjuncts(
					hit,
					"k is a grid index",
					"every horizontal discrepancy is at most one step")
				index := b.Have(
					"k belongs to the index set",
					"k ∈ D",
					BySets(domain, hitParts[0]))
				u := b.TermAs[point]("G(k)")
				member := b.Have(
					"the translated center belongs to the image",
					"G(k) ∈ C",
					By(Normalized, index, image, set_image.FunInImage.At(G, D, k)))
				b.Take(u)
				b.Show(
					"the center is in C and every coordinate is close",
					SplitConj(
						Case(
							"this is a center from the finite image",
							By(member)),
						Case(
							"bound each coordinate discrepancy",
							Derive(func(d *Argument) {
								i := d.FixAs[Nat]("i")
								active := d.Assume()
								d.Cases(d.Term("i < n"))
								d.When(
									"a horizontal coordinate has grid error at most δ",
									func(e *Argument, below Fact) {
										entry := e.Have(
											"the center shifts the horizontal grid by c",
											"G(k, i) = g(k, i) + c(i)",
											centres.Rw(),
											CondRewrite(),
											ByArith(below))
										difference := e.Have(
											"translating point and center leaves the difference unchanged",
											"z(i) - G(k, i) = Y(i) - g(k, i)",
											ByArith(entry, below, horizontal.At(i)))
										errorBound := e.Have(
											"the difference is at most one grid step in absolute value",
											"|Y(i) - g(k, i)| ≤ &2 * r / &p",
											By(below, hitParts[1].At(i)))
										e.Show(
											"δ is strictly smaller than four δ",
											ByArith(difference, errorBound, step, thickness))
									})
								d.Otherwise(
									"the last coordinate differs from the tube height by at most two δ",
									func(e *Argument, last Fact) {
										isLast := e.Have(
											"i is the appended coordinate",
											"i = n",
											ByArith(last, active))
										entry := e.Have(
											"the center has height h",
											"G(k, i) = h",
											centres.Rw(),
											CondRewrite(),
											ByArith(isLast, last))
										e.Show(
											"the height error is strictly smaller than four δ",
											ByArith(isLast, entry, tube, thickness))
									})
							}))))
			}))
		realLevels := a.TermAs[Real]("&(p + 1)")
		nextDim := a.TermAs[Nat]("n + 1")
		edge := a.TermAs[Real]("&8 * δ")
		width := a.TermAs[Real]("&(p + 1) * δ")
		fourR := a.TermAs[Real]("&4 * r")
		eight := a.TermAs[Real]("&8")
		two := a.TermAs[Real]("&2")
		castCount := a.Have(
			"embed the center count bound into the reals",
			"&card(C) ≤ &(p + 1) ^ n",
			By(
				cardC,
				real_construction.OfNumLessEq.At(a.TermAs[Nat]("card(C)"), count),
				real_pow.OfNumPow.At(levels, n)))
		edgePower := a.Have(
			"the volume per center is nonnegative",
			"&0 ≤ (&8 * δ) ^ (n + 1)",
			ByArith(thickness, real_pow.PowNonneg.At(edge, nextDim)))
		volume := a.Have(
			"the cost of the cover is at most the full grid cost",
			"&card(C) * (&8 * δ) ^ (n + 1) ≤ &(p + 1) ^ n * (&8 * δ) ^ (n + 1)",
			ByArith(castCount, edgePower))
		widthPower := a.Have(
			"each of the n horizontal factors is bounded by four radii",
			"(&(p + 1) * δ) ^ n ≤ (&4 * r) ^ n",
			ByArith(thickness, scale, real_pow.PowMonoBase.At(width, fourR, n)))
		factor := a.Have(
			"the remaining volume factor is nonnegative",
			"&0 ≤ &8 ^ (n + 1) * δ",
			ByArith(thickness, real_pow.PowNonneg.At(eight, nextDim)))
		regroup := a.Have(
			"collect one thickness factor with the grid count per horizontal dimension",
			"&(p + 1) ^ n * (&8 * δ) ^ (n + 1) = (&8 ^ (n + 1) * δ) * (&(p + 1) * δ) ^ n",
			ByArith(
				real_pow.MulPowDistrib.At(eight, δ, nextDim),
				real_pow.PowAddOne.At(δ, n),
				real_pow.MulPowDistrib.At(realLevels, δ, n)))
		double := a.Have(
			"four radii are twice the width",
			"&4 * r = &2 * (&2 * r)",
			ByArith())
		radiusPower := a.Have(
			"separate the factor of two in every horizontal dimension",
			"(&4 * r) ^ n = &2 ^ n * (&2 * r) ^ n",
			By(double, real_pow.MulPowDistrib.At(two, twoR, n)))
		bound := a.Have(
			"the cover volume is bounded by a constant times δ and the horizontal box volume",
			"&card(C) * (&8 * δ) ^ (n + 1) ≤ &8 ^ (n + 1) * &2 ^ n * δ * (&2 * r) ^ n",
			ByArith(volume, regroup, widthPower, factor, radiusPower))
		a.Take(C)
		a.Show(
			"the finite grid image has the required coverage and volume",
			By(finite, vectors, cover, bound))
	}),
})}
