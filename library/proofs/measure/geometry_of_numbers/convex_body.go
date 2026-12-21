package geometry_of_numbers

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_product"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/measure/measure_space"
	"github.com/euc-ai/xugo/library/proofs/measure/product_coordinates/linear_change"
	"github.com/euc-ai/xugo/library/proofs/measure/product_coordinates/product_coordinates"
	"github.com/euc-ai/xugo/library/proofs/real/extended_nonneg_real"
	"github.com/euc-ai/xugo/library/proofs/real/real_archimedean"
	"github.com/euc-ai/xugo/library/proofs/real/real_field"
	"github.com/euc-ai/xugo/library/proofs/real/real_int"
	"github.com/euc-ai/xugo/library/proofs/real/real_order_ring"
	"github.com/euc-ai/xugo/library/proofs/real/real_pow"
	"github.com/euc-ai/xugo/library/proofs/real/real_ring"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/proofs/sets/sigma_algebra"
	"github.com/euc-ai/xugo/library/proofs/vector/convex"
	"github.com/euc-ai/xugo/library/proofs/vector/determinant"
	"github.com/euc-ai/xugo/library/proofs/vector/dot"
	"github.com/euc-ai/xugo/library/proofs/vector/euclidean_topology"
	"github.com/euc-ai/xugo/library/proofs/vector/matrix"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_space"
	"github.com/euc-ai/xugo/library/registry"
)

// Blichfeldt — a Borel set of ℝⁿ inside a cube [−N, N)ⁿ with measure greater
// than 1 holds two distinct points whose difference has integer coordinates.
// Suppose not. The cube is cut into the unit cells with corners v − N, one for
// each v in the finite set K of integer vectors with coordinates below 2N, and
// S into its parts in the cells. Translated by its corner, each part lands in
// [0, 1)ⁿ with its measure unchanged. Two translated parts cannot meet: a
// common point would give two points of S differing by the integer vector of
// the corners. So the measure of S, the sum of the measures of its parts,
// is the measure of the union of the translated parts, at most that of
// [0, 1)ⁿ, which is 1.
var Blichfeldt = blichfeldtThm{family.Add(registry.ProofEntry{
	Name: "Blichfeldt",
	Key:  "prop_99b2de0e4331e451",
	Build: family.Theorem(Statement{
		Binders: "∀n N:num. ∀S:set(num → real).",
		Hypotheses: []string{
			"S ∈ «borel»",
			"S ⊆ «cube»",
			"extended_of_real(&1) < product_lebesgue(n, S)",
		},
		Conclusion: "∃x y:(num → real). x ∈ S ∧ y ∈ S ∧ x ≠ y ∧ (∀i:num. i < n ⇒ integer(x(i) - y(i)))",
		Abbrev: Abbrev{
			{Name: "space", Text: "{x:num → real | vec⟨n⟩(real_of_num(0), x)}"},
			{Name: "borel", Text: "borel_sets(euclidean_topology(n))"},
			{Name: "cube", Text: "euclidean_box⟨n⟩(λi:num. -&N, λi:num. &N)"},
			{Name: "K", Text: "{v:num → num | " +
				"    (∀i:num. i ∈ {i:num | i < n} ⇒ v(i) ∈ {j:num | j < N + N}) ∧ " +
				"    (∀i:num. i ∉ {i:num | i < n} ⇒ v(i) = 0)}"},
			{Name: "corner", Text: "λv:num → num. λi:num. COND(i < n, &v(i) - &N, &0)"},
			{Name: "cell", Text: "λv:num → num. euclidean_box⟨n⟩(λi:num. &v(i) - &N, λi:num. &v(i) - &N + &1)"},
			{Name: "moved", Text: "λv:num → num. " +
				"    {x:num → real | " +
				"        vec⟨n⟩(real_of_num(0), x) ∧ vec_add(real_add, x, «corner»(v)) ∈ S ∩ «cell»(v)}"},
			{Name: "unit", Text: "euclidean_box⟨n⟩(λi:num. &0, λi:num. &1)"},
		},
	}, func(
		arg *Argument,
		n, N *Expr[Nat],
		S *Expr[Set[Fun[Nat, Real]]],
		borelS, bounded, large Fact,
	) {
		space := arg.TermAs[Set[Fun[Nat, Real]]]("«space»")
		borel := arg.TermAs[Set[Set[Fun[Nat, Real]]]]("«borel»")
		lebesgue := arg.Term("product_lebesgue(n)")
		K := arg.TermAs[Set[Fun[Nat, Nat]]]("«K»")
		moved := arg.Term("«moved»")
		unit := arg.TermAs[Set[Fun[Nat, Real]]]("«unit»")
		zero := arg.TermAs[Nat]("0")
		cubeBox := At(
			euclidean_topology.BoxDef,
			n,
			arg.TermAs[Fun[Nat, Real]]("λi:num. -&N"),
			arg.TermAs[Fun[Nat, Real]]("λi:num. &N"))

		noPair := arg.SupposeNot()
		measure := product_coordinates.ProductLebesgueMeasureOn.At(n)
		sigma := At(measure_space.MeasureSigmaAlgebra.Inst[Fun[Nat, Real]](), space, borel, lebesgue)
		finiteK := arg.Have(
			"there are finitely many corners: the coordinates of one are below 2N, and vanish from n on",
			"finite(«K»)",
			By(
				cardinality.FiniteFunspace.At(
					arg.TermAs[Set[Nat]]("{i:num | i < n}"),
					arg.TermAs[Set[Nat]]("{j:num | j < N + N}"),
					zero),
				num_segment.FiniteBelowStrict.At(n),
				num_segment.FiniteBelowStrict.At(arg.TermAs[Nat]("N + N"))))
		cellBorel := arg.Have(
			"every cell is a box, so a Borel set",
			"∀v:num → num. «cell»(v) ∈ «borel»",
			By(At(product_coordinates.BoxBorel, n)))
		pieceBorel := arg.Have(
			"so each part of S in a cell is Borel",
			"∀v:num → num. S ∩ «cell»(v) ∈ «borel»",
			By(
				cellBorel,
				borelS,
				measure,
				sigma,
				At(sigma_algebra.SigmaFiniteOperations.Inst[Fun[Nat, Real]](), space, borel)))
		cornerVector := arg.Have(
			"a corner, read as a translation, is a vector of ℝⁿ",
			"∀v:num → num. vec⟨n⟩(real_of_num(0), «corner»(v))",
			ByArith(vec_space.VecDef))
		movedParts := arg.Have(
			"translated by its corner, each part stays Borel and keeps its measure",
			"∀v:num → num. "+
				"    «moved»(v) ∈ «borel» ∧ product_lebesgue(n, «moved»(v)) = product_lebesgue(n, S ∩ «cell»(v))",
			Derive(func(b *Argument) {
				v := b.FixAs[Fun[Nat, Nat]]("v")
				b.Show(
					"translation invariance",
					By(
						pieceBorel.At(v),
						cornerVector.At(v),
						At(
							linear_change.TranslateVolume,
							n,
							b.TermAs[Fun[Nat, Real]]("«corner»(v)"),
							b.TermAs[Set[Fun[Nat, Real]]]("S ∩ «cell»(v)"))))
			}))
		inUnit := arg.Have(
			"and lands in [0, 1)ⁿ",
			"∀v:num → num. «moved»(v) ⊆ «unit»",
			Derive(func(b *Argument) {
				b.FixAs[Fun[Nat, Nat]]("v")
				b.Do(Simp(Fwd(set_basic.SubsetDef), Fwd(euclidean_topology.BoxDef)))
				b.FixAs[Fun[Nat, Real]]("x")
				member := b.Assume()
				parts := b.Conjuncts(
					member,
					"x is a vector of ℝⁿ",
					"x moved by the corner of v lies in the part of S in the cell of v")
				inCell := b.Have(
					"so each coordinate of x, moved by the corner, lies in the side of the cell",
					Statement{
						Binders:    "∀i:num.",
						Hypotheses: []string{"i < n"},
						Conclusion: "&v(i) - &N ≤ x(i) + COND(i < n, &v(i) - &N, &0) ∧ " +
							"x(i) + COND(i < n, &v(i) - &N, &0) < &v(i) - &N + &1",
					},
					BySets(b.Simplified(parts[1], Fwd(set_basic.InInter), Fwd(vec_space.VecAddDef))))
				b.Show(
					"each coordinate of x lies in [0, 1)",
					BySets(
						parts[0],
						b.Have(
							"the corner cancels",
							"∀i:num. i < n ⇒ &0 ≤ x(i) ∧ x(i) < &1",
							Derive(func(c *Argument) {
								i := c.FixAs[Nat]("i")
								below := c.Assume()
								c.Show(
									"subtract the corner",
									ByArith(inCell.At(i), below))
							}))))
			}))
		integerDifference := arg.Have(
			"a difference of natural numbers is an integer",
			"∀a b:num. integer(&a - &b)",
			By(
				real_int.IntegerClosedUnderAdd,
				real_int.IntegerClosedUnderNeg,
				real_int.IntegerOfNum,
				real_ring.RealSubDef))
		movedDisjoint := arg.Have(
			"two translated parts of distinct corners do not meet",
			"∀v w:num → num. v ∈ «K» ∧ w ∈ «K» ∧ v ≠ w ⇒ disjoint(«moved»(v), «moved»(w))",
			Derive(func(b *Argument) {
				b.FixAs[Fun[Nat, Nat]]("v")
				b.FixAs[Fun[Nat, Nat]]("w")
				corners := b.Conjuncts(
					b.Assume(),
					"v is a corner",
					"w is a corner",
					"v and w differ")
				meet := b.Have(
					"a common point would make the corners equal",
					"∀z:num → real. z ∈ «moved»(v) ∧ z ∈ «moved»(w) ⇒ v = w",
					Derive(func(c *Argument) {
						c.FixAs[Fun[Nat, Real]]("z")
						both := c.Simplified(c.Assume(), Fwd(set_basic.InInter), Fwd(vec_space.VecAddDef))
						inS := c.Have(
							"z moved by either corner lies in S",
							"(λi:num. z(i) + COND(i < n, &v(i) - &N, &0)) ∈ S ∧ "+
								"(λi:num. z(i) + COND(i < n, &w(i) - &N, &0)) ∈ S",
							BySets(both))
						integral := c.Have(
							"and the two points differ by the integer vector v − w",
							Statement{
								Binders:    "∀i:num.",
								Hypotheses: []string{"i < n"},
								Conclusion: "integer((z(i) + COND(i < n, &v(i) - &N, &0)) - (z(i) + COND(i < n, &w(i) - &N, &0)))",
							},
							Derive(func(d *Argument) {
								d.FixAs[Nat]("i")
								below := d.Assume()
								d.Show(
									"the coordinates of z cancel",
									By(
										d.Have(
											"the difference is v(i) − w(i)",
											"(z(i) + COND(i < n, &v(i) - &N, &0)) - (z(i) + COND(i < n, &w(i) - &N, &0)) = &v(i) - &w(i)",
											ByArith(below)),
										integerDifference.At(d.TermAs[Nat]("v(i)"), d.TermAs[Nat]("w(i)"))))
							}))
						c.Show(
							"so they are one point, and the corners agree coordinate by coordinate",
							Funext(),
							Derive(func(d *Argument) {
								d.FixAs[Nat]("i")
								d.Cases(d.Term("i < n"))
								d.When(
									"below n the two points would differ at i",
									func(e *Argument, below Fact) {
										differ := e.SupposeNot()
										e.Show(
											"z moved by the two corners is a pair the supposition excludes",
											By(
												noPair,
												e.Have(
													"such a pair exists",
													"∃x y:(num → real). x ∈ S ∧ y ∈ S ∧ x ≠ y ∧ (∀i:num. i < n ⇒ integer(x(i) - y(i)))",
													Derive(func(f *Argument) {
														f.Take(f.TermAs[Fun[Nat, Real]]("λi:num. z(i) + COND(i < n, &v(i) - &N, &0)"))
														f.Take(f.TermAs[Fun[Nat, Real]]("λi:num. z(i) + COND(i < n, &w(i) - &N, &0)"))
														f.Show(
															"the points differ at i",
															By(
																inS,
																integral,
																f.Have(
																	"their i-th coordinates differ",
																	"z(i) + COND(i < n, &v(i) - &N, &0) ≠ z(i) + COND(i < n, &w(i) - &N, &0)",
																	ByArith(below, differ))))
													}))))
									})
								d.Otherwise(
									"from n on both corners vanish",
									func(e *Argument, beyond Fact) {
										e.Show(
											"v(i) = 0 = w(i)",
											BySets(beyond, corners[0], corners[1]))
									})
							}))
					}))
				b.Show(
					"so the translated parts are disjoint",
					BySets(corners[2], meet, set_basic.DisjointDef))
			}))
		pieceDisjoint := arg.Have(
			"the parts of S in the cells of distinct corners do not meet",
			"∀v w:num → num. v ∈ «K» ∧ w ∈ «K» ∧ v ≠ w ⇒ disjoint(S ∩ «cell»(v), S ∩ «cell»(w))",
			Derive(func(b *Argument) {
				b.FixAs[Fun[Nat, Nat]]("v")
				b.FixAs[Fun[Nat, Nat]]("w")
				corners := b.Conjuncts(
					b.Assume(),
					"v is a corner",
					"w is a corner",
					"v and w differ")
				meet := b.Have(
					"a point of two cells makes their corners equal",
					"∀x:num → real. x ∈ «cell»(v) ∧ x ∈ «cell»(w) ⇒ v = w",
					Derive(func(c *Argument) {
						c.FixAs[Fun[Nat, Real]]("x")
						both := c.Simplified(c.Assume(), Fwd(euclidean_topology.BoxDef))
						c.Show(
							"coordinate by coordinate",
							Funext(),
							Derive(func(d *Argument) {
								d.FixAs[Nat]("i")
								d.Cases(d.Term("i < n"))
								d.When(
									"below n, x(i) lies within 1 of both v(i) − N and w(i) − N",
									func(e *Argument, below Fact) {
										e.Show(
											"two natural numbers within 1 of each other are equal",
											ByArith(
												e.Have(
													"x(i) lies in both sides",
													"&v(i) - &N ≤ x(i) ∧ x(i) < &v(i) - &N + &1 ∧ &w(i) - &N ≤ x(i) ∧ x(i) < &w(i) - &N + &1",
													BySets(below, both)),
												real_order_ring.OfNumLessThan.At(e.TermAs[Nat]("v(i)"), e.TermAs[Nat]("w(i) + 1")),
												real_order_ring.OfNumLessThan.At(e.TermAs[Nat]("w(i)"), e.TermAs[Nat]("v(i) + 1"))))
									})
								d.Otherwise(
									"from n on both corners vanish",
									func(e *Argument, beyond Fact) {
										e.Show(
											"v(i) = 0 = w(i)",
											BySets(beyond, corners[0], corners[1]))
									})
							}))
					}))
				b.Show(
					"so the parts are disjoint",
					BySets(corners[2], meet, set_basic.DisjointDef))
			}))
		cover := arg.Have(
			"every point of S lies in the cell of some corner",
			"∀x:num → real. x ∈ S ⇒ ∃v:num → num. v ∈ «K» ∧ x ∈ «cell»(v)",
			Derive(func(b *Argument) {
				b.FixAs[Fun[Nat, Real]]("x")
				inS := b.Assume()
				inCube := b.Have(
					"x lies in the cube",
					"∀i:num. i < n ⇒ -&N ≤ x(i) ∧ x(i) < &N",
					BySets(inS, bounded, cubeBox))
				floors := b.Have(
					"below n, x(i) + N lies in [0, 2N), so in [k, k + 1) for a natural k below 2N",
					"∀i:num. i < n ⇒ ∃k:num. k < N + N ∧ &k ≤ x(i) + &N ∧ x(i) + &N < &k + &1",
					Derive(func(c *Argument) {
						i := c.FixAs[Nat]("i")
						below := c.Assume()
						c.Show(
							"the natural floor",
							ByArith(
								inCube.At(i),
								below,
								At(real_archimedean.NaturalFloor, c.TermAs[Nat]("N + N"), c.TermAs[Real]("x(i) + &N"))))
					}))
				_, chosen := b.ObtainAs[Fun[Nat, Nat]](
					"choose the floors, and 0 from n on",
					"∃f:num → num. ∀i:num. "+
						"    (i < n ⇒ f(i) < N + N ∧ &f(i) ≤ x(i) + &N ∧ x(i) + &N < &f(i) + &1) ∧ (¬(i < n) ⇒ f(i) = 0)",
					By(b.Have(
						"for each i such a natural number exists",
						"∀i:num. ∃k:num. (i < n ⇒ k < N + N ∧ &k ≤ x(i) + &N ∧ x(i) + &N < &k + &1) ∧ (¬(i < n) ⇒ k = 0)",
						Derive(func(c *Argument) {
							i := c.FixAs[Nat]("i")
							c.Cases(c.Term("i < n"))
							c.When(
								"below n, a floor",
								func(d *Argument, below Fact) {
									d.Show(
										"the floor of x(i) + N",
										By(floors.At(i), below))
								})
							c.Otherwise(
								"from n on, 0",
								func(d *Argument, beyond Fact) {
									d.Take(d.TermAs[Nat]("0"))
									d.Show(
										"0 is 0",
										By(beyond))
								})
						}))))
				b.Take(b.TermAs[Fun[Nat, Nat]]("f"))
				b.Show(
					"f is a corner, and x lies in its cell",
					BySets(
						chosen,
						inS,
						bounded,
						cubeBox,
						At(
							euclidean_topology.BoxDef,
							n,
							b.TermAs[Fun[Nat, Real]]("λi:num. &f(i) - &N"),
							b.TermAs[Fun[Nat, Real]]("λi:num. &f(i) - &N + &1")),
						b.Have(
							"x(i) lies in [f(i) − N, f(i) − N + 1)",
							"∀i:num. i < n ⇒ &f(i) - &N ≤ x(i) ∧ x(i) < &f(i) - &N + &1",
							Derive(func(c *Argument) {
								i := c.FixAs[Nat]("i")
								below := c.Assume()
								c.Show(
									"shift the floor of x(i) + N back by N",
									ByArith(chosen.At(i), below))
							}))))
			}))
		parts := arg.TermAs[Fun[Fun[Nat, Nat], Set[Fun[Nat, Real]]]]("λv:num → num. S ∩ «cell»(v)")
		total := arg.Have(
			"so S is the disjoint union of its parts, and its measure is their sum",
			"product_lebesgue(n, S) = extended_sum(«K», λv:num → num. product_lebesgue(n, S ∩ «cell»(v)))",
			By(
				finiteK,
				pieceDisjoint,
				pieceBorel,
				measure,
				arg.Have(
					"S is the union of its parts in the cells",
					"⋃image(λv:num → num. S ∩ «cell»(v), «K») = S",
					BySets(cover)),
				At(measure_space.MeasureFiniteAdditive, space, borel, lebesgue, parts, K)))
		movedTotal := arg.Have(
			"the translated parts are disjoint too, and the measure of their union is their sum",
			"product_lebesgue(n, ⋃image(«moved», «K»)) = "+
				"extended_sum(«K», λv:num → num. product_lebesgue(n, «moved»(v)))",
			By(
				finiteK,
				movedDisjoint,
				movedParts,
				measure,
				At(measure_space.MeasureFiniteAdditive, space, borel, lebesgue, moved, K)))
		sumBound := arg.Have(
			"translation keeps each measure, so the two sums agree",
			"extended_sum(«K», λv:num → num. product_lebesgue(n, S ∩ «cell»(v))) ≤ "+
				"extended_sum(«K», λv:num → num. product_lebesgue(n, «moved»(v)))",
			By(
				finiteK,
				movedParts,
				At(
					extended_nonneg_real.SumMono,
					arg.Term("λv:num → num. product_lebesgue(n, S ∩ «cell»(v))"),
					arg.Term("λv:num → num. product_lebesgue(n, «moved»(v))"),
					K),
				extended_nonneg_real.LeRefl))
		union := arg.TermAs[Set[Fun[Nat, Real]]]("⋃image(«moved», «K»)")
		unionBorel := arg.Have(
			"a finite union of Borel sets is Borel",
			"⋃image(«moved», «K») ∈ «borel»",
			By(finiteK, movedParts, measure, sigma, At(sigma_algebra.SigmaFiniteUnion, space, borel, moved, K)))
		unionBound := arg.Have(
			"the union of the translated parts lies in [0, 1)ⁿ, so its measure is at most that of [0, 1)ⁿ",
			"product_lebesgue(n, ⋃image(«moved», «K»)) ≤ product_lebesgue(n, «unit»)",
			By(
				unionBorel,
				measure,
				arg.Have(
					"[0, 1)ⁿ is a box",
					"«unit» ∈ «borel»",
					By(At(product_coordinates.BoxBorel, n))),
				arg.Have(
					"the union lies in [0, 1)ⁿ",
					"⋃image(«moved», «K») ⊆ «unit»",
					By(
						arg.Have(
							"each translated part does",
							"∀s:set(num → real). s ∈ image(«moved», «K») ⇒ s ⊆ «unit»",
							By(inUnit, set_basic.InImage)),
						At(set_order.UnionsSubset, arg.TermAs[Set[Set[Fun[Nat, Real]]]]("image(«moved», «K»)"), unit))),
				At(measure_space.MeasureMono.Inst[Fun[Nat, Real]](), space, borel, lebesgue, union, unit)))
		unitVolume := arg.Have(
			"[0, 1)ⁿ has measure 1",
			"product_lebesgue(n, «unit») = extended_of_real(&1)",
			By(
				arg.Have(
					"the rectangle formula",
					"product_lebesgue(n, «unit») = extended_of_real(real_product({i:num | i < n}, λi:num. &1 - &0))",
					ByArith(
						product_coordinates.ProductLebesgueBoxVolume.At(n),
						product_coordinates.BoxVolumeMeasureDef)),
				arg.Have(
					"with unit sides",
					"real_product({i:num | i < n}, λi:num. &1 - &0) = &1",
					ByArith(real_product.EqOne.At(
						arg.TermAs[Set[Nat]]("{i:num | i < n}"),
						arg.TermAs[Fun[Nat, Real]]("λi:num. &1 - &0"))))))
		volumeS := arg.TermAs[extended_nonneg_real.ExtendedNonnegReal]("product_lebesgue(n, S)")
		unionVolume := arg.TermAs[extended_nonneg_real.ExtendedNonnegReal](
			"product_lebesgue(n, ⋃image(«moved», «K»))")
		atMostOne := arg.Have(
			"so the measure of S is at most 1",
			"product_lebesgue(n, S) ≤ extended_of_real(&1)",
			By(
				unionBound,
				unitVolume,
				arg.Have(
					"the measure of S is at most that of the union of the translated parts",
					"product_lebesgue(n, S) ≤ product_lebesgue(n, ⋃image(«moved», «K»))",
					By(total, movedTotal, sumBound)),
				extended_nonneg_real.LeTrans.At(
					volumeS,
					unionVolume,
					arg.TermAs[extended_nonneg_real.ExtendedNonnegReal]("product_lebesgue(n, «unit»)"))))
		arg.Show(
			"which contradicts its exceeding 1",
			By(
				large,
				atMostOne,
				extended_nonneg_real.LtIffNotLe.At(
					arg.TermAs[extended_nonneg_real.ExtendedNonnegReal]("extended_of_real(&1)"),
					volumeS)))
	}),
})}

// MinkowskiConvexBody — Minkowski's convex body theorem: a Borel, convex,
// centrally symmetric set B of ℝⁿ of measure greater than 2ⁿ |det M| holds a
// nonzero point Mk of the lattice M·ℤⁿ. The preimage P of B under x ↦ 2Mx,
// which divides measures by |det 2M| = 2ⁿ |det M|, has measure greater than
// 1, also when B has infinite measure, and so does a part of P in a cube.
// Blichfeldt's lemma gives two of that part's points x ≠ y
// with x − y integral. Then 2Mx and 2My lie in B, so does −2My, and by
// convexity so does their midpoint M(x − y), which is not 0 since M is
// nonsingular.
var MinkowskiConvexBody = minkowskiConvexBodyThm{family.Add(registry.ProofEntry{
	Name: "MinkowskiConvexBody",
	Key:  "prop_e9680c81533476de",
	Build: family.Theorem(Statement{
		Binders: "∀n:num. ∀M:(num → num → real). ∀B:set(num → real).",
		Hypotheses: []string{
			"determinant(real_ring, n, M) ≠ &0",
			"B ∈ borel_sets(euclidean_topology(n))",
			"convex(B)",
			"∀x:(num → real). x ∈ B ⇒ (λj:num. -x(j)) ∈ B",
			"extended_of_real(real_of_num(2) ^ n * |determinant(real_ring, n, M)|) < product_lebesgue(n, B)",
		},
		Conclusion: "∃k:(num → int). ∃x:(num → real). " +
			"    x ∈ B ∧ " +
			"    x ≠ (λj:num. real_of_num(0)) ∧ " +
			"    (∀i:num. i < n ⇒ x(i) = real_sum({j:num | j < n}, λj:num. M(i, j) * real_of_int(k(j))))",
		Abbrev: Abbrev{
			{Name: "space", Text: "{x:num → real | vec⟨n⟩(real_of_num(0), x)}"},
			{Name: "borel", Text: "borel_sets(euclidean_topology(n))"},
			{Name: "block", Text: "λi:num. λj:num. COND(i < n ∧ j < n, M(i, j), &0)"},
			{Name: "M2", Text: "λi:num. λj:num. &2 * COND(i < n ∧ j < n, M(i, j), &0)"},
			{Name: "cube", Text: "λR:num. euclidean_box⟨n⟩(λi:num. -&R, λi:num. &R)"},
			{Name: "image", Text: "λz:num → real. " +
				"    vec_add(real_add, matrix_act⟨n⟩(real_add, real_mul, «M2», z), λi:num. &0)"},
			{Name: "P", Text: "{z:num → real | vec⟨n⟩(real_of_num(0), z) ∧ «image»(z) ∈ B}"},
			{Name: "midpoint", Text: "λz w:num → real. " +
				"    vec_add(real_add, " +
				"        vec_scalar_mul(real_mul, &1 / &2, «image»(z)), " +
				"        vec_scalar_mul(real_mul, &1 / &2, λj:num. -«image»(w, j)))"},
		},
	}, func(
		arg *Argument,
		n *Expr[Nat],
		M *Arrow2[Nat, Nat, Real],
		B *Expr[Set[Fun[Nat, Real]]],
		nonsingular, borelB, convexB, symmetric, large Fact,
	) {
		space := arg.TermAs[Set[Fun[Nat, Real]]]("«space»")
		borel := arg.TermAs[Set[Set[Fun[Nat, Real]]]]("«borel»")
		lebesgue := arg.Term("product_lebesgue(n)")
		two := arg.TermAs[Real]("&2")
		block := arg.TermAs[Fun2[Nat, Nat, Real]]("«block»")
		scaledMatrix := arg.TermAs[Fun2[Nat, Nat, Real]]("«M2»")
		indices := arg.TermAs[Set[Nat]]("{j:num | j < n}")
		threshold := arg.TermAs[extended_nonneg_real.ExtendedNonnegReal](
			"extended_of_real(real_of_num(2) ^ n * |determinant(real_ring, n, M)|)")
		one := arg.TermAs[extended_nonneg_real.ExtendedNonnegReal]("extended_of_real(&1)")

		measure := product_coordinates.ProductLebesgueMeasureOn.At(n)
		sigma := At(measure_space.MeasureSigmaAlgebra.Inst[Fun[Nat, Real]](), space, borel, lebesgue)
		operations := At(sigma_algebra.SigmaFiniteOperations.Inst[Fun[Nat, Real]](), space, borel)
		blockMatrix := arg.Have(
			"M cut to its n × n block is a real matrix",
			"matrix_over(real_ring, n, «block»)",
			By(
				arg.Have(
					"which vanishes off the block",
					"∀i j:num. (n ≤ i ∨ n ≤ j) ⇒ COND(i < n ∧ j < n, M(i, j), &0) = &0",
					ByArith()),
				matrix.MatrixOverEntries.Read(real_ring.CommRingOn),
				set_basic.InUniv))
		doubled := arg.Have(
			"twice the block is a real matrix of determinant 2ⁿ det M",
			"matrix_over(real_ring, n, «M2») ∧ "+
				"determinant(real_ring, n, «M2») = &2 ^ n * determinant(real_ring, n, M)",
			By(
				blockMatrix,
				At(determinant.DeterminantScale.Read(real_ring.CommRingOn), n, two, block),
				At(determinant.DeterminantSquareAgree, arg.Term("real_ring"), n, block, M),
				real_pow.MonoidPow.At(two, n),
				set_basic.InUniv,
				real_ring.RealRingDef))
		powerPositive := real_pow.PowPos.At(two, n)
		doubledNonsingular := arg.Have(
			"it is nonsingular, and the zero vector is a vector",
			"determinant(real_ring, n, «M2») ≠ &0 ∧ vec⟨n⟩(real_of_num(0), λi:num. &0)",
			SplitConj(
				Case(
					"2ⁿ det M is not 0",
					ByArith(nonsingular, doubled, powerPositive)),
				Case(
					"the zero vector vanishes from n on",
					By(vec_space.VecDef))))
		doubledAbs := arg.Have(
			"and |det 2M| = 2ⁿ |det M|",
			"|determinant(real_ring, n, «M2»)| = &2 ^ n * |determinant(real_ring, n, M)|",
			ByArith(doubled, powerPositive))

		pulled := arg.Have(
			"its preimage P under x ↦ 2Mx is Borel, and |det 2M| times the measure of P is the measure of B",
			"«P» ∈ «borel» ∧ "+
				"extended_of_real(|determinant(real_ring, n, «M2»)|) * product_lebesgue(n, «P») = "+
				"product_lebesgue(n, B)",
			By(
				borelB,
				doubledNonsingular,
				doubled,
				At(
					linear_change.AffinePreimageVolume,
					n,
					scaledMatrix,
					arg.TermAs[Fun[Nat, Real]]("λi:num. &0"),
					B)))
		preimage := arg.TermAs[Set[Fun[Nat, Real]]]("«P»")
		volumeP := arg.TermAs[extended_nonneg_real.ExtendedNonnegReal]("product_lebesgue(n, «P»)")
		scale := arg.TermAs[extended_nonneg_real.ExtendedNonnegReal](
			"extended_of_real(|determinant(real_ring, n, «M2»)|)")
		largeP := arg.Have(
			"so the measure of P exceeds 1: were it at most 1, "+
				"B would measure at most |det 2M| · 1 = 2ⁿ |det M|",
			"extended_of_real(&1) < product_lebesgue(n, «P»)",
			By(
				large,
				doubledAbs,
				pulled,
				extended_nonneg_real.MulLeMono.At(volumeP, one, scale),
				extended_nonneg_real.MulOne.At(scale),
				extended_nonneg_real.LtIffNotLe.At(one, volumeP),
				extended_nonneg_real.LtIffNotLe.At(
					threshold,
					arg.TermAs[extended_nonneg_real.ExtendedNonnegReal]("product_lebesgue(n, B)"))))
		N, smallPart := arg.ObtainAs[Nat](
			"a part of P in a cube already exceeds 1",
			"∃N:num. extended_of_real(&1) < product_lebesgue(n, «P» ∩ «cube»(N))",
			By(largeP, pulled, At(product_coordinates.CubeTruncation, n, preimage, one)))
		cubeN := arg.TermAs[Set[Fun[Nat, Real]]]("«cube»(N)")
		_, _, pair := arg.Obtain2As[Fun[Nat, Real], Fun[Nat, Real]](
			"Blichfeldt's lemma gives two points of it with an integral difference",
			"∃x y:(num → real). "+
				"    x ∈ «P» ∩ «cube»(N) ∧ y ∈ «P» ∩ «cube»(N) ∧ x ≠ y ∧ (∀i:num. i < n ⇒ integer(x(i) - y(i)))",
			By(
				smallPart,
				arg.Have(
					"that part is Borel",
					"«P» ∩ «cube»(N) ∈ «borel»",
					By(
						pulled,
						measure,
						sigma,
						operations,
						At(
							product_coordinates.BoxBorel,
							n,
							arg.TermAs[Fun[Nat, Real]]("λi:num. -&N"),
							arg.TermAs[Fun[Nat, Real]]("λi:num. &N")))),
				At(Blichfeldt, n, N, arg.TermAs[Set[Fun[Nat, Real]]]("«P» ∩ «cube»(N)")),
				set_order.InterSubset.At(cubeN, preimage)))
		points := arg.Conjuncts(
			pair,
			"x lies in that part",
			"so does y",
			"x and y differ",
			"by an integer vector")
		images := arg.Have(
			"2Mx and 2My lie in B, and x and y are vectors of ℝⁿ",
			"«image»(x) ∈ B ∧ «image»(y) ∈ B ∧ vec⟨n⟩(real_of_num(0), x) ∧ vec⟨n⟩(real_of_num(0), y)",
			BySets(points[0], points[1]))
		midpoint := arg.Have(
			"−2My lies in B, and so does the midpoint M(x − y) of 2Mx and −2My",
			"«midpoint»(x, y) ∈ B",
			ByArith(
				convexB,
				images,
				arg.Have(
					"B is symmetric",
					"(λj:num. -«image»(y, j)) ∈ B",
					By(symmetric.At(arg.TermAs[Fun[Nat, Real]]("«image»(y)")), images)),
				convex.ConvexDef))
		coordinates := arg.Have(
			"the coordinates of the midpoint are those of M(x − y)",
			"∀i:num. i < n ⇒ «midpoint»(x, y, i) = real_sum({j:num | j < n}, λj:num. M(i, j) * (x(j) - y(j)))",
			Derive(func(b *Argument) {
				b.FixAs[Nat]("i")
				below := b.Assume()
				rowX := b.TermAs[Fun[Nat, Real]]("λj:num. «M2»(i, j) * x(j)")
				rowY := b.TermAs[Fun[Nat, Real]]("λj:num. «M2»(i, j) * y(j)")
				b.Show(
					"a row of 2M against x − y, halved",
					Simp(
						Fwd(vec_space.VecAddDef),
						Fwd(vec_space.VecScalarMulDef),
						Fwd(matrix.MatrixActDef),
						Fwd(dot.DotDef),
						Rev(real_sum.RealSumDef)),
					ByArith(
						real_sum.Sub.At(indices, rowX, rowY),
						num_segment.FiniteBelowStrict.At(n),
						b.Have(
							"the row of 2M against x − y is twice the row of M",
							"real_sum({j:num | j < n}, λj:num. «M2»(i, j) * x(j) - «M2»(i, j) * y(j)) = "+
								"&2 * real_sum({j:num | j < n}, λj:num. M(i, j) * (x(j) - y(j)))",
							By(
								b.Have(
									"entry by entry",
									Statement{
										Binders:    "∀j:num.",
										Hypotheses: []string{"j ∈ {j:num | j < n}"},
										Conclusion: "«M2»(i, j) * x(j) - «M2»(i, j) * y(j) = &2 * (M(i, j) * (x(j) - y(j)))",
									},
									Derive(func(c *Argument) {
										c.FixAs[Nat]("j")
										inside := c.Assume()
										c.Show(
											"inside the block, 2M is twice M",
											ByArith(
												below,
												c.Have(
													"j is below n",
													"j < n",
													BySets(inside))))
									})),
								real_sum.Congruence.At(
									indices,
									b.TermAs[Fun[Nat, Real]]("λj:num. «M2»(i, j) * x(j) - «M2»(i, j) * y(j)"),
									b.TermAs[Fun[Nat, Real]]("λj:num. &2 * (M(i, j) * (x(j) - y(j)))")),
								real_sum.ScalarLeft.At(
									two,
									b.TermAs[Fun[Nat, Real]]("λj:num. M(i, j) * (x(j) - y(j))"),
									indices)))))
			}))
		m, apart := arg.ObtainAs[Nat](
			"x and y differ at some coordinate below n",
			"∃m:num. m < n ∧ x(m) ≠ y(m)",
			Derive(func(b *Argument) {
				agree := b.SupposeNot()
				b.Show(
					"else x = y",
					By(
						points[2],
						b.Have(
							"x and y agree everywhere, vanishing from n on",
							"x = y",
							Funext(),
							Derive(func(c *Argument) {
								c.FixAs[Nat]("i")
								c.Cases(c.Term("i < n"))
								c.When(
									"below n by the supposition",
									func(d *Argument, below Fact) {
										d.Show(
											"they agree at i",
											By(agree, below))
									})
								c.Otherwise(
									"from n on both vanish",
									func(d *Argument, beyond Fact) {
										d.Show(
											"both are 0",
											ByArith(beyond, images, vec_space.VecDef))
									})
							}))))
			}))
		difference := arg.TermAs[Fun[Nat, Real]]("λk:num. x(k) - y(k)")
		r, row := arg.ObtainAs[Nat](
			"2M is nonsingular, so it does not kill the nonzero vector x − y: some row of it is not 0",
			"∃r:num. "+
				"    r < n ∧ module_sum(real_add, &0, {k:num | k < n}, λk:num. «M2»(r, k) * (x(k) - y(k))) ≠ &0",
			Derive(func(b *Argument) {
				killed := b.SupposeNot()
				b.Show(
					"else det 2M = 0",
					By(
						apart,
						doubledNonsingular,
						doubled,
						b.Have(
							"every row of 2M against x − y vanishes",
							Statement{
								Binders:    "∀r:num.",
								Hypotheses: []string{"r < n"},
								Conclusion: "module_sum(real_add, &0, {k:num | k < n}, λk:num. «M2»(r, k) * (x(k) - y(k))) = &0",
							},
							By(killed)),
						b.Have(
							"x − y has real coordinates",
							"∀k:num. k < n ⇒ x(k) - y(k) ∈ 𝕌",
							By(set_basic.InUniv)),
						b.Have(
							"and is not 0 at m",
							"x(m) - y(m) ≠ &0",
							ByArith(apart)),
						At(
							determinant.DeterminantDependentColumns.Read(real_field.RealIntegralDomain),
							n,
							scaledMatrix,
							difference,
							m)))
			}))
		rowValue := arg.Have(
			"that row is twice the r-th coordinate of M(x − y)",
			"module_sum(real_add, &0, {k:num | k < n}, λk:num. «M2»(r, k) * (x(k) - y(k))) = "+
				"&2 * real_sum({j:num | j < n}, λj:num. M(r, j) * (x(j) - y(j)))",
			By(
				arg.Have(
					"entry by entry",
					"∀k:num. k ∈ {k:num | k < n} ⇒ «M2»(r, k) * (x(k) - y(k)) = &2 * (M(r, k) * (x(k) - y(k)))",
					Derive(func(c *Argument) {
						c.FixAs[Nat]("k")
						inside := c.Assume()
						c.Show(
							"inside the block, 2M is twice M",
							ByArith(c.Have(
								"k and r are below n",
								"k < n ∧ r < n",
								BySets(inside, row))))
					})),
				real_sum.RealModuleSum.At(
					arg.TermAs[Fun[Nat, Real]]("λk:num. «M2»(r, k) * (x(k) - y(k))"), indices),
				num_segment.FiniteBelowStrict.At(n),
				real_sum.Congruence.At(
					indices,
					arg.TermAs[Fun[Nat, Real]]("λk:num. «M2»(r, k) * (x(k) - y(k))"),
					arg.TermAs[Fun[Nat, Real]]("λk:num. &2 * (M(r, k) * (x(k) - y(k)))")),
				real_sum.ScalarLeft.At(
					two,
					arg.TermAs[Fun[Nat, Real]]("λj:num. M(r, j) * (x(j) - y(j))"),
					indices)))
		arg.Take(arg.TermAs[Fun[Nat, Int]]("λj:num. int_of_real(x(j) - y(j))"))
		arg.Take(arg.TermAs[Fun[Nat, Real]]("«midpoint»(x, y)"))
		arg.Show(
			"the midpoint is a nonzero lattice point of B",
			By(
				midpoint,
				arg.Have(
					"it is not 0: its r-th coordinate is not",
					"«midpoint»(x, y) ≠ (λj:num. real_of_num(0))",
					ByArith(coordinates.At(r), rowValue, row)),
				arg.Have(
					"its coordinates are those of M times the integer vector x − y",
					Statement{
						Binders:    "∀i:num.",
						Hypotheses: []string{"i < n"},
						Conclusion: "«midpoint»(x, y, i) = " +
							"real_sum({j:num | j < n}, λj:num. M(i, j) * real_of_int(int_of_real(x(j) - y(j))))",
					},
					Derive(func(b *Argument) {
						i := b.FixAs[Nat]("i")
						below := b.Assume()
						b.Show(
							"x(j) − y(j) is an integer",
							By(
								coordinates.At(i),
								below,
								b.Have(
									"entry by entry",
									Statement{
										Binders:    "∀j:num.",
										Hypotheses: []string{"j ∈ {j:num | j < n}"},
										Conclusion: "M(i, j) * real_of_int(int_of_real(x(j) - y(j))) = M(i, j) * (x(j) - y(j))",
									},
									Derive(func(c *Argument) {
										k := c.FixAs[Nat]("j")
										inside := c.Assume()
										c.Show(
											"an integer is the image of its integer",
											By(
												Normalized,
												points[3].At(k),
												inside,
												real_int.IntOfRealMembership.At(c.TermAs[Real]("x(j) - y(j)"))))
									})),
								real_sum.Congruence.At(
									indices,
									b.TermAs[Fun[Nat, Real]]("λj:num. M(i, j) * real_of_int(int_of_real(x(j) - y(j)))"),
									b.TermAs[Fun[Nat, Real]]("λj:num. M(i, j) * (x(j) - y(j))"))))
					}))))
	}),
})}
