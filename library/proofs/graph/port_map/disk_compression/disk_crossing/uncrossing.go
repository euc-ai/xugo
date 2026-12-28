package disk_crossing

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/disk_compression/polygon_web"
	"github.com/euc-ai/xugo/library/proofs/iterate/nat/nat_sum"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_div_mod"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/real/real_dyadic"
	"github.com/euc-ai/xugo/library/proofs/real/real_int"
	"github.com/euc-ai/xugo/library/proofs/real/real_pow"
	"github.com/euc-ai/xugo/library/proofs/real/tower/real_construction"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/registry"
)

// PolygonWebWiden — a web of cost C is a web of every larger cost E: the cost enters only through
// the precision C·w of the tables, and a number dyadic at C·w is dyadic at E·w.
var PolygonWebWiden = polygonWebWidenThm{family.Add(registry.ProofEntry{
	Name: "PolygonWebWiden",
	Key:  "prop_7797930edb6147a8",
	Build: family.Theorem(Statement{
		Binders: "∀N s w:num. ∀u:(prod(num, num) → num). ∀g:(num → num → (num → num) → real). ∀C E:num.",
		Hypotheses: []string{
			"polygon_web(N, s, w, u, g, C)",
			"C ≤ E",
		},
		Conclusion: "polygon_web(N, s, w, u, g, E)",
	},
		func(
			a *Argument,
			N, s, w *Expr[Nat],
			u *Arrow[Prod[Nat, Nat], Nat],
			g *Expr[Fun3[Nat, Nat, Fun[Nat, Nat], Real]],
			C, E *Expr[Nat],
			web, cheaper Fact,
		) {
			precision := a.Have(
				"the precision C·w is at most E·w",
				"C * w ≤ E * w",
				ByArith(cheaper))
			raised := a.Have(
				"a number dyadic at C·w is dyadic at E·w",
				"∀x:real. real_dyadic(C * w, x) ⇒ real_dyadic(E * w, x)",
				Derive(func(b *Argument) {
					x := b.FixAs[Real]("x")
					dyadic := b.Conjuncts(
						b.Unfolded(b.Assume(), real_dyadic.RealDyadicDef),
						"2^(C·w)·x is an integer",
						"x is at most 2^(C·w) in size")
					bounded := b.Have(
						"so x is at most 2^(E·w) in size",
						"|x| ≤ &2 ^ (E * w)",
						ByArith(
							precision,
							dyadic[1],
							real_pow.PowMonoExp.At(b.TermAs[Real]("&2"), b.TermAs[Nat]("C * w"), b.TermAs[Nat]("E * w"))))
					b.Show(
						"an integer at the lower precision is one at the higher",
						By(
							dyadic[0],
							precision,
							bounded,
							real_dyadic.DyadicWiden.At(b.TermAs[Nat]("C * w"), b.TermAs[Nat]("E * w"), x)))
				}))
			sites := a.Unfolded(web, polygon_web.PolygonWebDef)
			a.Show(
				"the loads and wires are unchanged, and the tables are dyadic at the higher precision",
				Simp(Fwd(polygon_web.PolygonWebDef)),
				By(sites, raised))
		}),
})}

// PolygonEnergyBound — the energy of a web on N sites is at most 32·N³·w: each wire's weight
// (j − i)(N − (j − i)) is at most N², and the wires at a site carry at most 32w bits.
var PolygonEnergyBound = polygonEnergyBoundThm{family.Add(registry.ProofEntry{
	Name: "PolygonEnergyBound",
	Key:  "prop_ebf37e029a5e81ec",
	Build: family.Theorem(Statement{
		Binders: "∀N s w:num. ∀u:(prod(num, num) → num). ∀g:(num → num → (num → num) → real). ∀C:num.",
		Hypotheses: []string{
			"polygon_web(N, s, w, u, g, C)",
		},
		Conclusion: "polygon_energy(N, u) ≤ 32 * N ^ 3 * w",
	},
		func(
			a *Argument,
			N, s, w *Expr[Nat],
			u *Arrow[Prod[Nat, Nat], Nat],
			g *Expr[Fun3[Nat, Nat, Fun[Nat, Nat], Real]],
			C *Expr[Nat],
			web Fact,
		) {
			sites := a.Unfolded(web, polygon_web.PolygonWebDef)
			below := a.TermAs[Set[Nat]]("{j:num | j < N}")
			allSites := a.Have(
				"the sum over the sites after i is the sum over all sites: a site at or before i weighs zero",
				"∀i:num. "+
					"    Σ_{j∈{j:num | i < j ∧ j < N}} u((i, j)) * (j - i) * (N - (j - i)) = "+
					"    Σ_{j<N} u((i, j)) * (j - i) * (N - (j - i))",
				Derive(func(b *Argument) {
					b.FixAs[Nat]("i")
					after := b.Have(
						"the sites after i are sites",
						"{j:num | i < j ∧ j < N} ⊆ {j:num | j < N}",
						BySets())
					weightless := b.Have(
						"a site j at or before i has j - i = 0",
						Statement{
							Binders: "∀j:num.",
							Hypotheses: []string{
								"j ∈ {j:num | j < N}",
								"j ∉ {j:num | i < j ∧ j < N}",
							},
							Conclusion: "u((i, j)) * (j - i) * (N - (j - i)) = 0",
						},
						Derive(func(c *Argument) {
							c.FixAs[Nat]("j")
							notAfter := c.Assume()
							gap := c.Have(
								"j is at most i",
								"j - i = 0",
								ByArith(Normalized, notAfter))
							c.Show(
								"so the weight vanishes",
								ByArith(gap))
						}))
					b.Show(
						"add the weightless sites",
						By(
							weightless,
							after,
							nat_sum.Superset.At(
								b.TermAs[Set[Nat]]("{j:num | i < j ∧ j < N}"),
								below,
								b.TermAs[Fun[Nat, Nat]]("λj:num. u((i, j)) * (j - i) * (N - (j - i))"))))
				}))
			perSite := a.Have(
				"the wires at a site weigh at most N² · 32w",
				"∀i:num. i < N ⇒ Σ_{j<N} u((i, j)) * (j - i) * (N - (j - i)) ≤ N * N * (32 * w)",
				Derive(func(b *Argument) {
					i := b.FixAs[Nat]("i")
					site := b.Assume()
					short := b.Have(
						"each wire weighs at most N² times its width",
						"∀j:num. j ∈ {j:num | j < N} ⇒ u((i, j)) * (j - i) * (N - (j - i)) ≤ N * N * u((i, j))",
						Derive(func(c *Argument) {
							c.FixAs[Nat]("j")
							c.Show(
								"j - i and N - (j - i) are at most N",
								ByArith(c.Assume()))
						}))
					load := b.Have(
						"the widths at i add up to the load at i",
						"Σ_{j<N} N * N * u((i, j)) = N * N * polygon_load(N, u, i)",
						By(
							num_segment.FiniteBelowStrict.At(N),
							nat_sum.ScalarLeft.At(b.TermAs[Nat]("N * N"), b.TermAs[Fun[Nat, Nat]]("λj:num. u((i, j))"), below),
							polygon_web.PolygonLoadDef.At(N, u, i)))
					b.Show(
						"and the load is at most 32w",
						ByArith(
							short,
							site,
							load,
							sites,
							num_segment.FiniteBelowStrict.At(N),
							nat_sum.Monotone.At(
								below,
								b.TermAs[Fun[Nat, Nat]]("λj:num. u((i, j)) * (j - i) * (N - (j - i))"),
								b.TermAs[Fun[Nat, Nat]]("λj:num. N * N * u((i, j))"))))
				}))
			energy := a.Have(
				"so the energy sums every pair of sites",
				"polygon_energy(N, u) = Σ_{i<N} Σ_{j<N} u((i, j)) * (j - i) * (N - (j - i))",
				By(allSites, PolygonEnergyDef.At(N, u), nat_sum.Congruence.Inst[Nat]()))
			a.Show(
				"N sites, each weighing at most N² · 32w",
				ByArith(
					perSite,
					energy,
					num_segment.FiniteBelowStrict.At(N),
					nat_sum.Monotone.At(
						below,
						a.TermAs[Fun[Nat, Nat]]("λi:num. Σ_{j<N} u((i, j)) * (j - i) * (N - (j - i))"),
						a.TermAs[Fun[Nat, Nat]]("λi:num. N * N * (32 * w)")),
					nat_sum.SumConst.At(below, a.TermAs[Nat]("N * N * (32 * w)")),
					num_segment.CardBelowStrict.At(N)))
		}),
})}

// PolygonUncrossing — under the crossing rule, past a width M, a web of cost C on N sites is
// near, modulo 2^(A·w) and within 2^-(A·w), the sum of at most 2^w straight webs of a cost E
// fixed by N, C and A. The leaves are indexed by their paths in the tree of crossing steps.
// Each step lowers the energy by k = w / (N² + 1), and the energy is at most 32·N³·w
// (PolygonEnergyBound), so about 64·N³·(N² + 1) levels exhaust it; reading the crossing rule at
// D twice that number of levels keeps the number of leaves below 2^w.
var PolygonUncrossing = polygonUncrossingThm{family.Add(registry.ProofEntry{
	Name: "PolygonUncrossing",
	Key:  "prop_6ea94da6364ab3d2",
	Build: family.Sections(Statement{
		Binders:    "∀N C A:num.",
		Hypotheses: []string{"disk_crossing_rule"},
		Conclusion: "∃M E:num. ∀w s:num. ∀u:(prod(num, num) → num). ∀g:(num → num → (num → num) → real). " +
			"    M ≤ w ∧ polygon_web(N, s, w, u, g, C) ⇒ " +
			"    ∃Y:set(num → num). " +
			"    ∃v:((num → num) → prod(num, num) → num). " +
			"    ∃f:((num → num) → num → num → (num → num) → real). " +
			"        finite(Y) ∧ " +
			"        card(Y) ≤ 2 ^ w ∧ " +
			"        (∀y:(num → num). " +
			"            y ∈ Y ⇒ " +
			"            polygon_web(N, s, w, v(y), f(y), E) ∧ " +
			"            polygon_straight(N, div(w, N ^ 2 + 1), v(y))) ∧ " +
			"        (∀x:(num → num). " +
			"            (∀i:num. i < s ⇒ x(i) < 2 ^ w) ⇒ " +
			"            real_near(A * w, " +
			"                &1 / &2 ^ (A * w), " +
			"                polygon_value(N, s, w, u, g, x), " +
			"                Σ_{y∈Y} polygon_value(N, s, w, v(y), f(y), x)))",
	}, polygonUncrossingSections),
})}

func polygonUncrossingSections(ctx *Script, headline string) *GoalStackNode {
	// By induction on n: a web whose energy is below n·k uncrosses into at most
	// 2^(n·(⌊k/D⌋ + 1)) straight webs. A straight web is its own leaf; otherwise one crossing
	// step, read at accuracy A + 1, trades it for m webs, m^D ≤ 2^k, each lower in energy by k,
	// and each of those uncrosses at accuracy A + 2 by induction. The leaves of the j-th traded
	// web, j prepended to their paths, are the leaves of the whole tree.
	levels := ctx.Lemma(Statement{
		Binders: "∀N D n C A:num.",
		Hypotheses: []string{
			"disk_crossing_rule",
			"0 < D",
		},
		Conclusion: "∃M E:num. " +
			"∀w s k:num. " +
			"∀u:(prod(num, num) → num). " +
			"∀g:(num → num → (num → num) → real). " +
			"    M ≤ w ∧ " +
			"    k = div(w, N ^ 2 + 1) ∧ " +
			"    polygon_web(N, s, w, u, g, C) ∧ " +
			"    polygon_energy(N, u) < n * k ⇒ " +
			"    ∃Y:set(num → num). " +
			"    ∃v:((num → num) → prod(num, num) → num). " +
			"    ∃f:((num → num) → num → num → (num → num) → real). " +
			"        finite(Y) ∧ " +
			"        card(Y) ≤ 2 ^ (n * (div(k, D) + 1)) ∧ " +
			"        (∀y:(num → num). " +
			"            y ∈ Y ⇒ polygon_web(N, s, w, v(y), f(y), E) ∧ polygon_straight(N, k, v(y))) ∧ " +
			"        (∀x:(num → num). " +
			"            (∀i:num. i < s ⇒ x(i) < 2 ^ w) ⇒ " +
			"            real_near(A * w, " +
			"                &1 / &2 ^ (A * w), " +
			"                polygon_value(N, s, w, u, g, x), " +
			"                Σ_{y∈Y} polygon_value(N, s, w, v(y), f(y), x)))",
		Abbrev: Abbrev{
			{Name: "cons", Text: "λj:num. λy:(num → num). λl:num. COND(l = 0, j, y(l - 1))"},
			{Name: "paths", Text: "{«cons»(j, y) | j:num, y:(num → num) | j < m ∧ y ∈ Y(j)}"},
			{Name: "paths from", Text: "λj:num. {z:num → num | z ∈ «paths» ∧ z(0) = j}"},
			{Name: "leaf value", Text: "λz:(num → num). " +
				"    polygon_value(N, s, w, V(z(0), λi:num. z(i + 1)), F(z(0), λi:num. z(i + 1)), x)"},
		},
	},
		func(a *Argument) {
			a.Induct("n")
			a.Base(
				"no web has energy below 0",
				func(b *Argument) {
					b.FixAs[Nat]("N")
					b.FixAs[Nat]("D")
					b.FixAs[Nat]("C")
					b.FixAs[Nat]("A")
					b.Assume()
					b.Take(b.TermAs[Nat]("0"))
					b.Take(b.TermAs[Nat]("0"))
					b.FixAs[Nat]("w")
					b.FixAs[Nat]("s")
					b.FixAs[Nat]("k")
					b.FixAs[Fun[Prod[Nat, Nat], Nat]]("u")
					b.FixAs[Fun3[Nat, Nat, Fun[Nat, Nat], Real]]("g")
					b.Show(
						"the energy would be below 0",
						ByArith(b.Assume()))
				})
			a.Step(
				"a straight web is a leaf, and a crossing one is traded for webs of lower energy",
				func(b *Argument, ih Fact) {
					N := b.FixAs[Nat]("N")
					D := b.FixAs[Nat]("D")
					C := b.FixAs[Nat]("C")
					b.FixAs[Nat]("A")
					assumed := b.Conjuncts(
						b.Assume(),
						"the crossing rule holds",
						"D is positive")
					rule, positiveD := assumed[0], assumed[1]
					finer := b.Have(
						"A + 1 is positive",
						"0 < A + 1",
						ByArith())
					_, _, step := b.Unpack2As[Nat, Nat](
						GroupPremises(rule, finer, positiveD, PolygonCrossingStep.At(N, C, b.TermAs[Nat]("A + 1"), D)),
						"M₁",
						"B")
					_, _, children := b.Unpack2As[Nat, Nat](
						GroupPremises(rule, positiveD, ih.At(N, D, b.TermAs[Nat]("C + 4 * B + 4"), b.TermAs[Nat]("A + 2"))),
						"M₂",
						"E₁")
					b.Take(b.TermAs[Nat]("M₁ + M₂ + 1"))
					b.Take(b.TermAs[Nat]("C + E₁"))
					w := b.FixAs[Nat]("w")
					s := b.FixAs[Nat]("s")
					k := b.FixAs[Nat]("k")
					u := b.FixAs[Fun[Prod[Nat, Nat], Nat]]("u")
					g := b.FixAs[Fun3[Nat, Nat, Fun[Nat, Nat], Real]]("g")
					given := b.Conjuncts(
						b.Assume(),
						"w is at least M₁ + M₂ + 1",
						"k is w divided by N² + 1",
						"u and g form a web of cost C",
						"its energy is below (n + 1)·k")
					wide, quotient, web, energy := given[0], given[1], given[2], given[3]
					b.Cases(b.Term("polygon_straight(N, k, u)"))
					b.When(
						"a straight web is its own leaf",
						func(c *Argument, straight Fact) {
							leaf := c.TermAs[Fun[Nat, Nat]]("λi:num. 0")
							c.Take(c.TermAs[Set[Fun[Nat, Nat]]]("{λi:num. 0}"))
							c.Take(c.TermAs[Fun[Fun[Nat, Nat], Fun[Prod[Nat, Nat], Nat]]]("λy:(num → num). u"))
							c.Take(c.TermAs[Fun[Fun[Nat, Nat], Fun3[Nat, Nat, Fun[Nat, Nat], Real]]]("λy:(num → num). g"))
							cheaper := c.Have(
								"C is at most C + E₁",
								"C ≤ C + E₁",
								ByArith())
							c.Show(
								"the one leaf is u",
								SplitConjAll(
									Case(
										"one leaf is finitely many",
										By(finite_set.FiniteSing.At(leaf))),
									Case(
										"and fewer than 2^((n + 1)(⌊k/D⌋ + 1))",
										ByArith(cardinality.CardSing.At(leaf))),
									Case(
										"u is straight, and a web of cost C + E₁",
										Derive(func(d *Argument) {
											d.FixAs[Fun[Nat, Nat]]("y")
											d.Assume()
											d.Show(
												"a web of cost C is one of cost C + E₁",
												By(cheaper, straight, web, PolygonWebWiden.At(N, s, w, u, g, C, d.TermAs[Nat]("C + E₁"))))
										})),
									Case(
										"and u is near itself",
										Derive(func(d *Argument) {
											d.FixAs[Fun[Nat, Nat]]("x")
											d.Assume()
											d.Do(Simp(Fwd(real_dyadic.RealNearDef)))
											d.Take(d.TermAs[Real]("&0"))
											d.Show(
												"the sum over the one leaf is u's value",
												ByArith(
													real_int.IntegerOfNum.At(d.TermAs[Nat]("0")),
													cardinality.CardSing.At(leaf),
													real_sum.Const.At(
														d.TermAs[Set[Fun[Nat, Nat]]]("{λi:num. 0}"),
														d.TermAs[Real]("polygon_value(N, s, w, u, g, x)")),
													finite_set.FiniteSing.At(leaf),
													real_pow.PowPos.At(d.TermAs[Real]("&2"), d.TermAs[Nat]("A * w"))))
										}))))
						})
					b.Otherwise(
						"a crossing web is traded, and the traded webs are uncrossed by induction",
						func(c *Argument, crossing Fact) {
							bounds := c.Have(
								"w is at least M₁, M₂ and 1",
								"M₁ ≤ w ∧ M₂ ≤ w ∧ 1 ≤ w",
								ByArith(wide))
							m, _, _, traded := c.Unpack3As[Nat, Fun[Nat, Fun[Prod[Nat, Nat], Nat]], Fun[Nat, Fun3[Nat, Nat, Fun[Nat, Nat], Real]]](
								GroupPremises(bounds, quotient, web, crossing, step.At(w, s, k, u, g)),
								"m",
								"v",
								"f")
							trade := c.Conjuncts(
								traded,
								"there are m traded webs, m^D ≤ 2^k",
								"each has cost C + 4B + 4, energy lower by k and no higher load",
								"their values sum to u's value within 2^-((A + 1)·w)")
							uncrossed := c.Have(
								"each traded web uncrosses by induction",
								Statement{
									Binders: "∀j:num.",
									Hypotheses: []string{
										"j < m",
									},
									Conclusion: "∃Y:set(num → num). " +
										"∃V:((num → num) → prod(num, num) → num). " +
										"∃F:((num → num) → num → num → (num → num) → real). " +
										"    finite(Y) ∧ " +
										"    card(Y) ≤ 2 ^ (n * (div(k, D) + 1)) ∧ " +
										"    (∀y:(num → num). " +
										"        y ∈ Y ⇒ polygon_web(N, s, w, V(y), F(y), E₁) ∧ polygon_straight(N, k, V(y))) ∧ " +
										"    (∀x:(num → num). " +
										"        (∀i:num. i < s ⇒ x(i) < 2 ^ w) ⇒ " +
										"        real_near((A + 2) * w, " +
										"            &1 / &2 ^ ((A + 2) * w), " +
										"            polygon_value(N, s, w, v(j), f(j), x), " +
										"            Σ_{y∈Y} polygon_value(N, s, w, V(y), F(y), x)))",
								},
								Derive(func(d *Argument) {
									j := d.FixAs[Nat]("j")
									below := d.Assume()
									lower := d.Conjuncts(
										d.Have(
											"v(j) is a web of cost C + 4B + 4 with energy below n·k",
											"polygon_web(N, s, w, v(j), f(j), C + 4 * B + 4) ∧ polygon_energy(N, v(j)) < n * k",
											ByArith(below, energy, trade[1].At(j))),
										"v(j) is a web of cost C + 4B + 4",
										"its energy is below n·k")
									d.Show(
										"the induction hypothesis at v(j)",
										By(
											bounds,
											quotient,
											lower[0],
											lower[1],
											children.At(
												w,
												s,
												k,
												d.TermAs[Fun[Prod[Nat, Nat], Nat]]("v(j)"),
												d.TermAs[Fun3[Nat, Nat, Fun[Nat, Nat], Real]]("f(j)"))))
								}))
							_, _, _, chosen := c.Obtain3As[Fun[Nat, Set[Fun[Nat, Nat]]], Fun2[Nat, Fun[Nat, Nat], Fun[Prod[Nat, Nat], Nat]], Fun2[Nat, Fun[Nat, Nat], Fun3[Nat, Nat, Fun[Nat, Nat], Real]]](
								"choose the uncrossing of every traded web",
								"∃Y:(num → set(num → num)). "+
									"∃V:(num → (num → num) → prod(num, num) → num). "+
									"∃F:(num → (num → num) → num → num → (num → num) → real). "+
									"∀j:num. "+
									"    j < m ⇒ "+
									"    finite(Y(j)) ∧ "+
									"    card(Y(j)) ≤ 2 ^ (n * (div(k, D) + 1)) ∧ "+
									"    (∀y:(num → num). "+
									"        y ∈ Y(j) ⇒ "+
									"        polygon_web(N, s, w, V(j, y), F(j, y), E₁) ∧ polygon_straight(N, k, V(j, y))) ∧ "+
									"    (∀x:(num → num). "+
									"        (∀i:num. i < s ⇒ x(i) < 2 ^ w) ⇒ "+
									"        real_near((A + 2) * w, "+
									"            &1 / &2 ^ ((A + 2) * w), "+
									"            polygon_value(N, s, w, v(j), f(j), x), "+
									"            Σ_{y∈Y(j)} polygon_value(N, s, w, V(j, y), F(j, y), x)))",
								By(uncrossed),
								Named("Y", "V", "F"))
							headTail := c.Have(
								"a path with j prepended has head j and the path as its tail",
								"∀j:num. ∀y:(num → num). "+
									"    (λi:num. (λl:num. COND(l = 0, j, y(l - 1)))(i + 1)) = y ∧ "+
									"    (λl:num. COND(l = 0, j, y(l - 1)))(0) = j",
								Derive(func(d *Argument) {
									d.FixAs[Nat]("j")
									d.FixAs[Fun[Nat, Nat]]("y")
									d.Show(
										"the tail drops the head again, which is j",
										SplitConj(
											Case(
												"at i, the tail reads the path at i",
												Funext(),
												Derive(func(e *Argument) {
													e.FixAs[Nat]("i")
													e.Show(
														"i + 1 is not 0",
														ByArith())
												})),
											Case(
												"the head is j",
												ByArith())))
								}))
							heads := c.Have(
								"every path starts at a traded web",
								"∀z:(num → num). z ∈ «paths» ⇒ z(0) < m",
								BySets(headTail))
							fibres := c.Have(
								"the paths starting at j are the leaves of the j-th traded web, j prepended",
								"∀j:num. j < m ⇒ «paths from»(j) = image(«cons»(j), Y(j))",
								Derive(func(d *Argument) {
									d.FixAs[Nat]("j")
									d.Show(
										"a path is determined by its head and its tail",
										BySets(headTail, d.Assume()))
								}))
							prepend := c.Have(
								"prepending j is one-to-one",
								"∀j:num. injective_on(Y(j), «cons»(j))",
								Derive(func(d *Argument) {
									j := d.FixAs[Nat]("j")
									d.Do(Simp(Fwd(functions.InjectiveOnDef)))
									y1 := d.FixAs[Fun[Nat, Nat]]("y₁")
									y2 := d.FixAs[Fun[Nat, Nat]]("y₂")
									d.Show(
										"two paths with j prepended that agree have equal tails",
										By(d.Assume(), headTail.At(j, y1), headTail.At(j, y2)))
								}))
							fibreCounts := c.Have(
								"each fibre holds at most 2^(n(⌊k/D⌋ + 1)) paths",
								"∀j:num. j < m ⇒ finite(«paths from»(j)) ∧ card(«paths from»(j)) ≤ 2 ^ (n * (div(k, D) + 1))",
								Derive(func(d *Argument) {
									j := d.FixAs[Nat]("j")
									below := d.Assume()
									d.Do(GroupPremises(below, fibres.At(j)).Rw())
									prefixed := d.TermAs[Fun[Fun[Nat, Nat], Fun[Nat, Nat]]]("«cons»(j)")
									leaves := d.TermAs[Set[Fun[Nat, Nat]]]("Y(j)")
									d.Show(
										"an image is no larger than what it is the image of",
										ByArith(
											GroupPremises(below, chosen.At(j)),
											below,
											finite_set.FiniteImage.At(prefixed, leaves),
											cardinality.CardImageLe.At(prefixed, leaves)))
								}))
							room := c.Have(
								"k is below (⌊k/D⌋ + 1)·D",
								"k < (div(k, D) + 1) * D",
								ByArith(positiveD, nat_div_mod.Division.At(k, D)))
							few := c.Have(
								"fewer than 2^(⌊k/D⌋ + 1) webs are traded",
								"m < 2 ^ (div(k, D) + 1)",
								Derive(func(d *Argument) {
									d.Cases(d.Term("2 ^ (div(k, D) + 1) ≤ m"))
									d.When(
										"2^(⌊k/D⌋ + 1) ≤ m would give 2^((⌊k/D⌋ + 1)·D) ≤ m^D ≤ 2^k",
										func(e *Argument, many Fact) {
											level := e.TermAs[Nat]("div(k, D) + 1")
											e.Show(
												"contradicting k < (⌊k/D⌋ + 1)·D",
												ByArith(
													many,
													trade[0],
													room,
													nat_order.PowBaseMonotone.At(e.TermAs[Nat]("2 ^ (div(k, D) + 1)"), m, D),
													nat_arith.PowPow.At(e.TermAs[Nat]("2"), level, D),
													nat_order.LessThanPow.At(e.TermAs[Nat]("2"), k, e.TermAs[Nat]("(div(k, D) + 1) * D"))))
										})
									d.Otherwise(
										"so m is below it",
										func(e *Argument, notMany Fact) {
											e.Show(
												"m < 2^(⌊k/D⌋ + 1)",
												ByArith(notMany))
										})
								}))
							pathSet := c.TermAs[Set[Fun[Nat, Nat]]]("«paths»")
							tradedWebs := c.TermAs[Set[Nat]]("{j:num | j < m}")
							count := c.Have(
								"the paths are finitely many, at most m·2^(n(⌊k/D⌋ + 1))",
								"finite(«paths») ∧ card(«paths») ≤ card({j:num | j < m}) * 2 ^ (n * (div(k, D) + 1))",
								By(
									heads,
									fibreCounts,
									num_segment.FiniteBelowStrict.At(m),
									nat_sum.CardFibresBound.At(
										pathSet,
										tradedWebs,
										c.TermAs[Fun[Fun[Nat, Nat], Nat]]("λz:(num → num). z(0)"),
										c.TermAs[Nat]("2 ^ (n * (div(k, D) + 1))"))))
							split := c.Have(
								"2^((n + 1)(⌊k/D⌋ + 1)) is 2^(⌊k/D⌋ + 1) · 2^(n(⌊k/D⌋ + 1))",
								"2 ^ (suc(n) * (div(k, D) + 1)) = 2 ^ (div(k, D) + 1) * 2 ^ (n * (div(k, D) + 1))",
								Derive(func(d *Argument) {
									exponent := d.Have(
										"(n + 1)(⌊k/D⌋ + 1) = (⌊k/D⌋ + 1) + n(⌊k/D⌋ + 1)",
										"suc(n) * (div(k, D) + 1) = div(k, D) + 1 + n * (div(k, D) + 1)",
										ByArith())
									d.Do(exponent.Rw())
									d.Show(
										"powers add their exponents",
										Cite(nat_arith.PowAdd))
								}))
							scaled := c.Have(
								"m·2^(n(⌊k/D⌋ + 1)) is at most 2^(⌊k/D⌋ + 1)·2^(n(⌊k/D⌋ + 1))",
								"m * 2 ^ (n * (div(k, D) + 1)) ≤ 2 ^ (div(k, D) + 1) * 2 ^ (n * (div(k, D) + 1))",
								ByArith(few))
							c.Take(pathSet)
							c.Take(
								c.TermAs[Fun[Fun[Nat, Nat], Fun[Prod[Nat, Nat], Nat]]]("λz:(num → num). V(z(0), λi:num. z(i + 1))"))
							c.Take(c.TermAs[Fun[Fun[Nat, Nat], Fun3[Nat, Nat, Fun[Nat, Nat], Real]]](
								"λz:(num → num). F(z(0), λi:num. z(i + 1))"))
							c.Show(
								"the paths of the traded webs' leaves",
								SplitConjAll(
									Case(
										"are finitely many",
										By(count)),
									Case(
										"and number at most 2^((n + 1)(⌊k/D⌋ + 1))",
										ByArith(count, scaled, split, num_segment.CardBelowStrict.At(m))),
									Case(
										"each ends in a straight web of cost E₁, so of cost C + E₁",
										Derive(func(d *Argument) {
											d.FixAs[Fun[Nat, Nat]]("z")
											j, y, onPath := d.Unpack2As[Nat, Fun[Nat, Nat]](d.Assume(), "j", "y")
											path := d.Conjuncts(
												onPath,
												"j < m",
												"y is a leaf of the j-th traded web",
												"z is y with j prepended")
											d.Do(path[2].Rw())
											tail := d.Have(
												"the tail of z is y",
												"(λi:num. COND(i + 1 = 0, j, y(i + 1 - 1))) = y",
												By(headTail.At(j, y)))
											d.Do(tail.Rw())
											leaf := d.Conjuncts(
												d.Have(
													"the leaf at y is a straight web of cost E₁",
													"polygon_web(N, s, w, V(j, y), F(j, y), E₁) ∧ polygon_straight(N, k, V(j, y))",
													By(path[0], path[1], chosen.At(j))),
												"the leaf at y is a web of cost E₁",
												"and it is straight")
											cheaper := d.Have(
												"E₁ is at most C + E₁",
												"E₁ ≤ C + E₁",
												ByArith())
											d.Show(
												"a web of cost E₁ is one of cost C + E₁",
												By(
													cheaper,
													leaf[0],
													leaf[1],
													PolygonWebWiden.At(
														N,
														s,
														w,
														d.TermAs[Fun[Prod[Nat, Nat], Nat]]("V(j, y)"),
														d.TermAs[Fun3[Nat, Nat, Fun[Nat, Nat], Real]]("F(j, y)"),
														d.TermAs[Nat]("E₁"),
														d.TermAs[Nat]("C + E₁"))))
										})),
									Case(
										"and their values sum to u's value within 2^-(A·w)",
										Derive(func(d *Argument) {
											x := d.FixAs[Fun[Nat, Nat]]("x")
											digits := d.Assume()
											value := d.TermAs[Fun[Fun[Nat, Nat], Real]]("«leaf value»")
											perWeb := d.Have(
												"the paths starting at j carry the leaves of the j-th traded web",
												Statement{
													Binders: "∀j:num.",
													Hypotheses: []string{
														"j < m",
													},
													Conclusion: "Σ_{z∈«paths from»(j)} «leaf value»(z) = " +
														"Σ_{y∈Y(j)} polygon_value(N, s, w, V(j, y), F(j, y), x)",
												},
												Derive(func(e *Argument) {
													j := e.FixAs[Nat]("j")
													below := e.Assume()
													e.Do(GroupPremises(below, fibres.At(j)).Rw())
													reindexed := e.Have(
														"sum over Y(j) instead of its image",
														"Σ_{z∈image(«cons»(j), Y(j))} «leaf value»(z) = "+
															"Σ_{y∈Y(j)} polygon_value(N, s, w, V(j, λi:num. COND(i + 1 = 0, j, y(i + 1 - 1))), F(j, λi:num. COND(i + 1 = 0, j, y(i + 1 - 1))), x)",
														By(
															prepend.At(j),
															real_sum.Image.At(
																e.TermAs[Set[Fun[Nat, Nat]]]("Y(j)"),
																e.TermAs[Fun[Fun[Nat, Nat], Fun[Nat, Nat]]]("«cons»(j)"),
																value),
															functions.ComposeApply))
													e.Do(reindexed.Rw())
													e.Show(
														"the tails are the leaves",
														By(headTail, real_sum.CongruenceEverywhere))
												}))
											headsBelow := d.Have(
												"the heads of the paths lie below m",
												"image(λz:(num → num). z(0), «paths») ⊆ {j:num | j < m}",
												BySets(heads))
											grouped := d.Have(
												"group the paths by their heads",
												"Σ_{z∈«paths»} «leaf value»(z) = Σ_{j<m} Σ_{z∈«paths from»(j)} «leaf value»(z)",
												By(
													headsBelow,
													count,
													real_sum.Regroup.At(
														pathSet,
														d.TermAs[Fun[Fun[Nat, Nat], Nat]]("λz:(num → num). z(0)"),
														value,
														tradedWebs)))
											nested := d.Have(
												"each group is the sum over the leaves of one traded web",
												"Σ_{j<m} Σ_{z∈«paths from»(j)} «leaf value»(z) = "+
													"Σ_{j<m} Σ_{y∈Y(j)} polygon_value(N, s, w, V(j, y), F(j, y), x)",
												By(
													perWeb,
													real_sum.Congruence.At(
														tradedWebs,
														d.TermAs[Fun[Nat, Real]](
															"λj:num. Σ_{z∈«paths from»(j)} «leaf value»(z)"),
														d.TermAs[Fun[Nat, Real]]("λj:num. Σ_{y∈Y(j)} polygon_value(N, s, w, V(j, y), F(j, y), x)"))))
											flattened := d.Have(
												"so the sum over the paths is the double sum over the traded webs and their leaves",
												"Σ_{z∈«paths»} «leaf value»(z) = Σ_{j<m} Σ_{y∈Y(j)} polygon_value(N, s, w, V(j, y), F(j, y), x)",
												By(grouped, nested))
											widths := d.Have(
												"there are at most 2^k traded webs, and k ≤ w",
												"m ≤ 2 ^ k ∧ k ≤ w",
												ByArith(
													trade[0],
													positiveD,
													quotient,
													nat_order.LessEqSelfPow.At(m, D),
													nat_div_mod.DivLessEq.At(w, d.TermAs[Nat]("N ^ 2 + 1"))))
											budget := d.Conjuncts(
												d.Have(
													"the precision (A + 2)·w covers A·w + 1 and the 2^k traded webs",
													"A * w + 1 + 0 ≤ (A + 2) * w ∧ A * w + 1 + 0 + k ≤ (A + 2) * w ∧ card({j:num | j < m}) ≤ 2 ^ k",
													ByArith(widths, bounds, num_segment.CardBelowStrict.At(m))),
												"A·w + 1 ≤ (A + 2)·w",
												"A·w + 1 + k ≤ (A + 2)·w",
												"at most 2^k traded webs")
											each := d.Have(
												"each traded web is near its leaves, with unit weight",
												Statement{
													Binders: "∀j:num.",
													Hypotheses: []string{
														"j ∈ {j:num | j < m}",
													},
													Conclusion: "integer(&2 ^ 0 * &1) ∧ " +
														"|&1| ≤ &2 ^ 0 ∧ " +
														"real_near((A + 2) * w, " +
														"    &1 / &2 ^ ((A + 2) * w), " +
														"    polygon_value(N, s, w, v(j), f(j), x), " +
														"    Σ_{y∈Y(j)} polygon_value(N, s, w, V(j, y), F(j, y), x))",
												},
												Derive(func(e *Argument) {
													j := e.FixAs[Nat]("j")
													inRange := e.Assume()
													e.Show(
														"the chosen uncrossing at j",
														ByArith(inRange, digits, chosen.At(j), real_int.IntegerOfNum.At(e.TermAs[Nat]("1"))))
												}))
											weighted := d.Simplified(
												GroupPremises(
													budget[0],
													budget[1],
													budget[2],
													each,
													num_segment.FiniteBelowStrict.At(m),
													real_dyadic.NearWeightedSum.At(
														d.TermAs[Nat]("A * w + 1"),
														d.TermAs[Nat]("(A + 2) * w"),
														d.TermAs[Nat]("0"),
														d.TermAs[Nat]("0"),
														k,
														tradedWebs,
														d.TermAs[Fun[Nat, Real]]("λj:num. &1"),
														d.TermAs[Fun[Nat, Real]]("λj:num. polygon_value(N, s, w, v(j), f(j), x)"),
														d.TermAs[Fun[Nat, Real]]("λj:num. Σ_{y∈Y(j)} polygon_value(N, s, w, V(j, y), F(j, y), x)"))),
												Fwd(real_construction.MulLeftId))
											powers := d.Have(
												"2^((A + 1)·w) is 2^(A·w)·2^w, and 2^(A·w + 1) is 2^(A·w)·2",
												"&2 ^ ((A + 1) * w) = &2 ^ (A * w) * &2 ^ w ∧ "+
													"&2 ^ (A * w + 1) = &2 ^ (A * w) * &2 ^ 1 ∧ "+
													"&2 ^ 1 ≤ &2 ^ w",
												Derive(func(e *Argument) {
													exponent := e.Have(
														"(A + 1)·w = A·w + w",
														"(A + 1) * w = A * w + w",
														ByArith())
													e.Do(exponent.Rw())
													two := e.TermAs[Real]("&2")
													aw := e.TermAs[Nat]("A * w")
													e.Show(
														"powers add their exponents, and w is at least 1",
														ByArith(
															bounds,
															real_pow.PowAdd.At(two, aw, w),
															real_pow.PowAdd.At(two, aw, e.TermAs[Nat]("1")),
															real_pow.PowMonoExp.At(two, e.TermAs[Nat]("1"), w)))
												}))
											errors := d.Have(
												"the two errors add up to at most 2^-(A·w)",
												"&1 / &2 ^ ((A + 1) * w) + &1 / &2 ^ (A * w + 1) ≤ &1 / &2 ^ (A * w) ∧ "+
													"A * w ≤ (A + 1) * w ∧ "+
													"A * w ≤ A * w + 1",
												ByArith(powers, real_pow.PowPos.At(d.TermAs[Real]("&2"), d.TermAs[Nat]("A * w"))))
											d.Do(flattened.Rw())
											d.Show(
												"compose the trade's error with the traded webs' errors",
												By(
													digits,
													trade[2].At(x),
													weighted,
													errors,
													real_dyadic.NearCompose.At(
														d.TermAs[Nat]("A * w"),
														d.TermAs[Nat]("(A + 1) * w"),
														d.TermAs[Nat]("A * w + 1"),
														d.TermAs[Real]("&1 / &2 ^ ((A + 1) * w)"),
														d.TermAs[Real]("&1 / &2 ^ (A * w + 1)"),
														d.TermAs[Real]("&1 / &2 ^ (A * w)"),
														d.TermAs[Real]("polygon_value(N, s, w, u, g, x)"),
														d.TermAs[Real]("Σ_{j<m} polygon_value(N, s, w, v(j), f(j), x)"),
														d.TermAs[Real]("Σ_{j<m} Σ_{y∈Y(j)} polygon_value(N, s, w, V(j, y), F(j, y), x)"))))
										}))))
						})
				})
		})

	return ctx.Theorem(headline, func(a *Argument, N, C, A *Expr[Nat], rule Fact) {
		n, levelsDef := a.LetAs[Nat]("n", "64 * N ^ 3 * (N ^ 2 + 1) + 1")
		twice := a.Have(
			"2n is positive",
			"0 < 2 * n",
			ByArith(levelsDef))
		_, E, deep := a.Unpack2As[Nat, Nat](
			GroupPremises(rule, twice, At(levels, N, a.TermAs[Nat]("2 * n"), n, C, A)),
			"M₀",
			"E")
		a.Take(a.TermAs[Nat]("M₀ + 2 * n * (N ^ 2 + 1) + N ^ 2 + 1"))
		a.Take(E)
		w := a.FixAs[Nat]("w")
		s := a.FixAs[Nat]("s")
		u := a.FixAs[Fun[Prod[Nat, Nat], Nat]]("u")
		g := a.FixAs[Fun3[Nat, Nat, Fun[Nat, Nat], Real]]("g")
		given := a.Conjuncts(
			a.Assume(),
			"w is large",
			"u and g form a web of cost C")
		wide, web := given[0], given[1]
		square := a.TermAs[Nat]("N ^ 2 + 1")
		k, kDef := a.LetAs[Nat]("k", "div(w, N ^ 2 + 1)")
		energy := a.Have(
			"the energy of u is at most 32·N³·w",
			"polygon_energy(N, u) ≤ 32 * N ^ 3 * w",
			By(web, PolygonEnergyBound.At(N, s, w, u, g, C)))
		division := a.Have(
			"w is below (N² + 1)(k + 1), k is positive, and 2n·⌊k/2n⌋ ≤ k ≤ w",
			"w < (N ^ 2 + 1) * (k + 1) ∧ 1 ≤ k ∧ 2 * n * div(k, 2 * n) ≤ k ∧ k ≤ w",
			ByArith(
				wide,
				kDef,
				nat_div_mod.Division.At(w, square),
				nat_div_mod.LessEqRightDivEq.At(square, w, a.TermAs[Nat]("1")),
				nat_div_mod.DivMulLessEq.At(k, a.TermAs[Nat]("2 * n")),
				nat_div_mod.DivLessEq.At(w, square)))
		cubed := a.Have(
			"N³·w is at most N³·(N² + 1)(k + 1), which is at most N³·(N² + 1)·2k",
			"N ^ 3 * w ≤ N ^ 3 * ((N ^ 2 + 1) * (k + 1)) ∧ "+
				"N ^ 3 * ((N ^ 2 + 1) * (k + 1)) ≤ N ^ 3 * ((N ^ 2 + 1) * (2 * k))",
			ByArith(division))
		levelsEnough := a.Have(
			"so the energy is below n·k, and n(⌊k/2n⌋ + 1) is at most w",
			"polygon_energy(N, u) < n * k ∧ n * (div(k, 2 * n) + 1) ≤ w",
			ByArith(energy, cubed, division, levelsDef, wide))
		Y, v, f, uncrossed := a.Unpack3As[Set[Fun[Nat, Nat]], Fun[Fun[Nat, Nat], Fun[Prod[Nat, Nat], Nat]], Fun[Fun[Nat, Nat], Fun3[Nat, Nat, Fun[Nat, Nat], Real]]](
			GroupPremises(
				a.Have(
					"w is at least M₀",
					"M₀ ≤ w",
					ByArith(wide)),
				kDef,
				web,
				levelsEnough,
				deep.At(w, s, k, u, g)),
			"Y",
			"v",
			"f")
		fewer := a.Have(
			"2^(n(⌊k/2n⌋ + 1)) is at most 2^w",
			"2 ^ (n * (div(k, 2 * n) + 1)) ≤ 2 ^ w",
			By(levelsEnough, nat_order.PowTwoMonotone.At(a.TermAs[Nat]("n * (div(k, 2 * n) + 1)"), w)))
		a.Take(Y)
		a.Take(v)
		a.Take(f)
		a.Show(
			"the uncrossing at n levels, with at most 2^w leaves",
			ByArith(uncrossed, fewer))
	})
}
