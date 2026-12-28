package panel_naming

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/certified_separator/port_tree_label"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/port_map"
	"github.com/euc-ai/xugo/library/proofs/graph/simple_graph"
	"github.com/euc-ai/xugo/library/proofs/iterate/nat/nat_sum"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/relations/equivalence"
	"github.com/euc-ai/xugo/library/proofs/relations/well_founded"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/registry"
)

// MarkedNamesExist — on a connected port map with exactly one vertex of mark
// 1, at most M vertices, marks at most n, n marked vertices and port 0 open at
// each of them, every base B above M and n and at least 4 carries a labeling
// below B⁵, vanishing off V, that passes the naming test. The tree is rooted at
// the vertex r of mark 1: the depth is the distance from r (RootedDepth), the
// parent port the first port one level up, and the sizes and the counts of
// marked vertices are subtree totals (SubtreeTotals, TreeSums) read through the
// ports (PortChildrenSum). The names are given top-down by well-founded
// recursion on the depth: r is named 0 and a child its parent's name plus the
// start of its port, one more than the sizes of the children at the earlier
// ports. A name plus its size stays within card V, so every field is a digit,
// and the fields pack into labels (TreeLabelFields).
var MarkedNamesExist = markedNamesExistThm{family.Add(registry.ProofEntry{
	Name: "MarkedNamesExist",
	Key:  "prop_dbf4523c974bf00",
	Build: family.Sections(Statement{
		Binders: "∀M n B:num. ∀V:set(num). ∀σ:(prod(num, num) → prod(num, num)). ∀ρ:(num → num).",
		Hypotheses: []string{
			"port_map_on(V, σ)",
			"graph_connected(V, port_simple(σ))",
			"card({v:num | v ∈ V ∧ ρ(v) = 1}) = 1",
			"card(V) ≤ M",
			"∀v:num. v ∈ V ⇒ ρ(v) ≤ n",
			"card({v:num | v ∈ V ∧ ρ(v) ≠ 0}) = n",
			"∀v:num. v ∈ V ∧ ρ(v) ≠ 0 ⇒ σ((v, 0)) = (v, 0)",
			"M < B",
			"n < B",
			"4 ≤ B",
		},
		Conclusion: "∃y:(num → num). " +
			"    (∀u:num. u ∉ V ⇒ y(u) = 0) ∧ (∀u:num. u ∈ V ⇒ y(u) < B ^ 5) ∧ «named»(y)",
		Abbrev: Abbrev{
			// Over the fields of the tree before they are packed, a depth δ, a
			// parent port π and sizes s: «field below» and «field start» are
			// port_child and «start» read off the fields; the parent of w lies
			// behind its parent port; and the label packs the count c, the name
			// ν, the depth, the parent port and the size in base B.
			{Name: "field below", Text: "λu i:num. " +
				"    δ(«far»(u, i)) = δ(u) + 1 ∧ π(«far»(u, i)) = snd(σ((u, i)))"},
			{Name: "field start", Text: "λu j:num. " +
				"    1 + nat_sum({i:num | i < j}, λi:num. COND(«field below»(u, i), s(«far»(u, i)), 0))"},
			{Name: "parent", Text: "λw:num. «far»(w, π(w))"},
			{Name: "marked label", Text: "λu:num. " +
				"    COND(u ∈ V, c(u) + B * (ν(u) + B * (δ(u) + B * (π(u) + B * s(u)))), 0)"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		// A prefix of a sum and the next term lie within any longer prefix.
		prefix := ctx.Lemma(Statement{
			Binders: "∀f:(num → num). ∀m j:num.",
			Hypotheses: []string{
				"j < m",
			},
			Conclusion: "nat_sum({i:num | i < j}, f) + f(j) ≤ nat_sum({i:num | i < m}, f)",
		}, func(a *Argument, f *Arrow[Nat, Nat]) {
			a.Induct("m")
			a.Base(
				"no index lies below 0",
				func(b *Argument) {
					b.FixAs[Nat]("j")
					b.Show(
						"the case does not arise",
						ByArith(b.Assume()))
				})
			a.Step(
				"one more index adds its term",
				func(b *Argument, ih Fact) {
					j := b.FixAs[Nat]("j")
					below := b.Assume()
					b.Show(
						"j is the new index or lies below the old bound",
						ByArith(below, ih.At(j), nat_sum.BelowClauses.At(f)))
				})
		})
		// The parent port: 0 at the mark 1, elsewhere the first port one level up.
		ports := ctx.Lemma(Statement{
			Binders: "∀V:set(num). ∀σ:(prod(num, num) → prod(num, num)). ∀ρ δ:(num → num).",
			Hypotheses: []string{
				"∀u:num. u ∈ V ∧ ρ(u) ≠ 1 ⇒ ∃i:num. i < 4 ∧ δ(«far»(u, i)) + 1 = δ(u)",
			},
			Conclusion: "∃π:(num → num). ∀u:num. " +
				"    u ∈ V ⇒ " +
				"    (ρ(u) = 1 ⇒ π(u) = 0) ∧ " +
				"    (ρ(u) ≠ 1 ⇒ " +
				"        π(u) < 4 ∧ δ(«far»(u, π(u))) + 1 = δ(u) ∧ (∀i:num. i < π(u) ⇒ δ(«far»(u, i)) + 1 ≠ δ(u)))",
		}, func(
			a *Argument,
			V *Expr[Set[Nat]],
			σ *Arrow[portDart, portDart],
			ρ, δ *Arrow[Nat, Nat],
			upward Fact,
		) {
			first := a.Have(
				"each vertex has a first port one level up, or carries the mark 1",
				Statement{
					Binders: "∀u:num.",
					Hypotheses: []string{
						"u ∈ V",
					},
					Conclusion: "∃j:num. " +
						"    (ρ(u) = 1 ⇒ j = 0) ∧ " +
						"    (ρ(u) ≠ 1 ⇒ j < 4 ∧ δ(«far»(u, j)) + 1 = δ(u) ∧ (∀i:num. i < j ⇒ δ(«far»(u, i)) + 1 ≠ δ(u)))",
				},
				Derive(func(b *Argument) {
					u := b.FixAs[Nat]("u")
					uIn := b.Assume()
					b.Cases(b.Term("ρ(u) = 1"))
					b.When(
						"u carries the mark 1, where the port is 0",
						func(d *Argument, mark Fact) {
							d.Take(d.TermAs[Nat]("0"))
							d.Show(
								"nothing else is asked",
								ByArith(mark))
						})
					b.Otherwise(
						"elsewhere take the first port one level up",
						func(d *Argument, other Fact) {
							j, firstPort := d.UnpackAs[Nat](
								d.Have(
									"some port leads one level up, so there is a first one",
									"∃j:num. "+
										"    (j < 4 ∧ δ(«far»(u, j)) + 1 = δ(u)) ∧ (∀m:num. m < j ⇒ ¬(m < 4 ∧ δ(«far»(u, m)) + 1 = δ(u)))",
									By(
										other,
										uIn,
										upward.At(u),
										nat_order.WellOrdering.At(d.TermAs[Set[Nat]]("λj:num. j < 4 ∧ δ(«far»(u, j)) + 1 = δ(u)")))),
								"j")
							d.Take(j)
							d.Show(
								"every earlier port is below 4",
								By(other, firstPort, nat_order.LessThanTrans))
						})
				}))
			a.Show(
				"choose the port at every vertex",
				By(first))
		})
		// A total that adds a weight to the totals of the children of u adds
		// it to the totals behind the ports of u leading one level down.
		portSums := ctx.Lemma(Statement{
			Binders: "∀V:set(num). ∀σ:(prod(num, num) → prod(num, num)). ∀δ π S e:(num → num). ∀r u:num.",
			Hypotheses: []string{
				"port_map_on(V, σ)",
				"δ(r) = 0",
				"∀x:num. x ∈ V ∧ x ≠ r ⇒ π(x) < 4 ∧ δ(«parent»(x)) + 1 = δ(x)",
				"∀x:num. x ∈ V ⇒ S(x) = e(x) + nat_sum({w:num | w ∈ V ∧ w ≠ r ∧ «parent»(w) = x}, S)",
				"u ∈ V",
			},
			Conclusion: "S(u) = " +
				"e(u) + nat_sum({i:num | i < 4}, λi:num. COND(«field below»(u, i), S(«far»(u, i)), 0))",
		}, func(
			a *Argument,
			V *Expr[Set[Nat]],
			σ *Arrow[portDart, portDart],
			δ, π, S, e *Arrow[Nat, Nat],
			r, u *Expr[Nat],
			mapOn, rootLevel, parents, recursion, uIn Fact,
		) {
			childTest := a.Have(
				"away from r the parent port passes the child test, the depths serving as names",
				"∀x:num. x ∈ V ∧ x ≠ r ⇒ π(x) < 4 ∧ δ(«parent»(x)) ≠ δ(x) ∧ δ(«parent»(x)) + 1 = δ(x)",
				Derive(func(b *Argument) {
					x := b.FixAs[Nat]("x")
					b.Show(
						"a depth one less is another depth",
						ByArith(b.Assume(), parents.At(x)))
				}))
			closed := a.Have(
				"V holds the vertex behind every port of its vertices",
				"V ⊆ V ∧ (∀w i:num. w ∈ V ∧ i < 4 ∧ δ(«far»(w, i)) ≠ δ(w) ⇒ «far»(w, i) ∈ V)",
				By(mapOn, port_map.PortMapDart, set_order.SubsetRefl))
			counted := a.Have(
				"the ports of u passing the child test lead to the children of u",
				"nat_sum({i:num | i < 4}, "+
					"    λi:num. "+
					"        COND(δ(«far»(u, i)) ≠ δ(u) ∧ "+
					"            δ(«far»(u, i)) = δ(u) + 1 ∧ "+
					"            π(«far»(u, i)) = snd(σ((u, i))), "+
					"            S(«far»(u, i)), "+
					"            0)) = "+
					"nat_sum({w:num | w ∈ V ∧ w ≠ r ∧ «parent»(w) = u}, S)",
				By(
					mapOn,
					rootLevel,
					closed,
					childTest,
					uIn,
					port_tree_label.PortChildrenSum.At(V, σ, δ, δ, π, S, V, r, u)))
			pointwise := a.Have(
				"a port passes the child test exactly when it leads one level down",
				Statement{
					Binders: "∀i:num.",
					Hypotheses: []string{
						"i ∈ {i:num | i < 4}",
					},
					Conclusion: "COND( " +
						"    δ(«far»(u, i)) ≠ δ(u) ∧ δ(«far»(u, i)) = δ(u) + 1 ∧ π(«far»(u, i)) = snd(σ((u, i))), " +
						"    S(«far»(u, i)), " +
						"    0) = " +
						"COND(«field below»(u, i), S(«far»(u, i)), 0)",
				},
				Derive(func(b *Argument) {
					b.FixAs[Nat]("i")
					b.Assume()
					b.Show(
						"a depth one more is another depth",
						ByArith())
				}))
			a.Show(
				"so the total of u sums over its ports",
				By(
					uIn,
					recursion.At(u),
					counted,
					pointwise,
					nat_sum.Congruence.At(
						a.TermAs[Set[Nat]]("{i:num | i < 4}"),
						a.TermAs[Fun[Nat, Nat]](
							"λi:num. "+
								"    COND(δ(«far»(u, i)) ≠ δ(u) ∧ δ(«far»(u, i)) = δ(u) + 1 ∧ π(«far»(u, i)) = snd(σ((u, i))), "+
								"        S(«far»(u, i)), "+
								"        0)"),
						a.TermAs[Fun[Nat, Nat]]("λi:num. COND(«field below»(u, i), S(«far»(u, i)), 0)"))))
		})
		// The names, top-down: 0 at the mark 1, and a child its parent's name
		// plus the start of the port that leads to it, by recursion on the depth.
		recursion := ctx.Lemma(Statement{
			Binders: "∀V:set(num). ∀σ:(prod(num, num) → prod(num, num)). ∀ρ δ π s:(num → num).",
			Hypotheses: []string{
				"∀w:num. w ∈ V ∧ ρ(w) ≠ 1 ⇒ δ(«parent»(w)) + 1 = δ(w)",
			},
			Conclusion: "∃ν:(num → num). ∀x:num. " +
				"    ν(x) = " +
				"    COND(x ∈ V ∧ ρ(x) ≠ 1, ν(«parent»(x)) + «field start»(«parent»(x), snd(σ((x, π(x))))), 0)",
		}, func(
			a *Argument,
			V *Expr[Set[Nat]],
			σ *Arrow[portDart, portDart],
			ρ, δ, π, s *Arrow[Nat, Nat],
			up Fact,
		) {
			local := a.Have(
				"the rule at x reads a naming only at the parent of x, one level up",
				Statement{
					Binders: "∀f g:(num → num). ∀x:num.",
					Hypotheses: []string{
						"∀z:num. measure_less(δ, z, x) ⇒ f(z) = g(z)",
					},
					Conclusion: "COND(x ∈ V ∧ ρ(x) ≠ 1, " +
						"    f(«parent»(x)) + «field start»(«parent»(x), snd(σ((x, π(x))))), " +
						"    0) = " +
						"COND(x ∈ V ∧ ρ(x) ≠ 1, g(«parent»(x)) + «field start»(«parent»(x), snd(σ((x, π(x))))), 0)",
				},
				Derive(func(b *Argument) {
					b.FixAs[Fun[Nat, Nat]]("f")
					b.FixAs[Fun[Nat, Nat]]("g")
					x := b.FixAs[Nat]("x")
					agree := b.Assume()
					b.Cases(b.Term("x ∈ V ∧ ρ(x) ≠ 1"))
					b.When(
						"x lies in V away from the mark 1",
						func(d *Argument, inside Fact) {
							parent := d.TermAs[Nat]("«parent»(x)")
							below := d.Have(
								"its parent lies below it in the depth",
								"measure_less(δ, «parent»(x), x)",
								ByArith(inside, up.At(x), well_founded.MeasureLessDef.At(δ, parent, x)))
							d.Show(
								"so both namings agree at the parent",
								By(below, agree.At(parent)))
						})
					b.Otherwise(
						"elsewhere both rules give 0",
						func(d *Argument, outside Fact) {
							d.Show(
								"the rule does not read the naming",
								By(outside))
						})
				}))
			a.Show(
				"by well-founded recursion along the depth",
				By(
					local,
					well_founded.Measure.At(δ),
					well_founded.Recursion.At(
						a.TermAs[Fun2[Fun[Nat, Nat], Nat, Nat]](
							"λf:(num → num). λx:num. "+
								"    COND(x ∈ V ∧ ρ(x) ≠ 1, f(«parent»(x)) + «field start»(«parent»(x), snd(σ((x, π(x))))), 0)"),
						a.TermAs[Fun2[Nat, Nat, Bool]]("measure_less(δ)"))))
		})
		// A name lies at least as high as its depth, and a name plus its size
		// stays within card V: by induction along the parent ports.
		bounds := ctx.Lemma(Statement{
			Binders: "∀V:set(num). ∀σ:(prod(num, num) → prod(num, num)). ∀ρ δ π s ν:(num → num). ∀u:num.",
			Hypotheses: []string{
				"port_map_on(V, σ)",
				"∀w:num. w ∈ V ∧ ρ(w) = 1 ⇒ δ(w) = 0 ∧ ν(w) = 0 ∧ s(w) = card(V)",
				"∀w:num. w ∈ V ∧ ρ(w) ≠ 1 ⇒ π(w) < 4 ∧ «parent»(w) ∈ V ∧ δ(«parent»(w)) + 1 = δ(w)",
				"∀w:num. w ∈ V ⇒ s(w) = «field start»(w, 4)",
				"∀x:num. " +
					"    ν(x) = " +
					"    COND(x ∈ V ∧ ρ(x) ≠ 1, ν(«parent»(x)) + «field start»(«parent»(x), snd(σ((x, π(x))))), 0)",
				"u ∈ V",
			},
			Conclusion: "δ(u) ≤ ν(u) ∧ ν(u) + s(u) ≤ card(V)",
		}, func(
			a *Argument,
			V *Expr[Set[Nat]],
			σ *Arrow[portDart, portDart],
			ρ, δ, π, s, ν *Arrow[Nat, Nat],
			u *Expr[Nat],
			mapOn, atMark, up, sizes, names, uIn Fact,
		) {
			base := a.Have(
				"at the mark 1 the depth and the name are 0 and the size is card V",
				"∀w:num. w ∈ V ∧ ρ(w) = 1 ⇒ δ(w) ≤ ν(w) ∧ ν(w) + s(w) ≤ card(V)",
				Derive(func(b *Argument) {
					w := b.FixAs[Nat]("w")
					b.Show(
						"read the fields at the mark 1",
						ByArith(b.Assume(), atMark.At(w)))
				}))
			step := a.Have(
				"below the mark 1 the bounds pass from the parent to the child",
				Statement{
					Binders: "∀w:num.",
					Hypotheses: []string{
						"w ∈ V",
						"ρ(w) ≠ 1",
						"δ(«parent»(w)) ≤ ν(«parent»(w))",
						"ν(«parent»(w)) + s(«parent»(w)) ≤ card(V)",
					},
					Conclusion: "δ(w) ≤ ν(w) ∧ ν(w) + s(w) ≤ card(V)",
				},
				Derive(func(b *Argument) {
					w := b.FixAs[Nat]("w")
					given := b.Assume()
					parent := b.TermAs[Nat]("«parent»(w)")
					back := b.TermAs[Nat]("snd(σ((w, π(w))))")
					reverse := b.Have(
						"σ pairs the parent port with a port of the parent leading back to w",
						"snd(σ((w, π(w)))) < 4 ∧ "+
							"«far»(«parent»(w), snd(σ((w, π(w))))) = w ∧ "+
							"snd(σ((«parent»(w), snd(σ((w, π(w))))))) = π(w)",
						By(
							given,
							mapOn,
							up.At(w),
							port_map.PortMapDart.At(V, σ, w, π.Apply(w)),
							pairs.PairEta.At(b.TermAs[portDart]("σ((w, π(w)))")),
							pairs.Fst,
							pairs.Snd))
					leads := b.Have(
						"so that port of its parent leads one level below, to w",
						"«field below»(«parent»(w), snd(σ((w, π(w)))))",
						ByArith(reverse, given, up.At(w)))
					b.Show(
						"w is named its parent's name plus the start of its port, which leaves room for its size",
						ByArith(
							leads,
							reverse,
							given,
							up.At(w),
							At(prefix,
								b.TermAs[Fun[Nat, Nat]]("λi:num. COND(«field below»(«parent»(w), i), s(«far»(«parent»(w), i)), 0)"),
								b.TermAs[Nat]("4"),
								back),
							names.At(w),
							sizes.At(parent)))
				}))
			a.Show(
				"by induction along the parent ports",
				By(
					uIn,
					up,
					base,
					step,
					well_founded.ParentInduction.At(
						V,
						a.TermAs[Set[Nat]]("λw:num. ρ(w) = 1"),
						a.TermAs[Fun[Nat, Nat]]("«parent»"),
						δ,
						a.TermAs[Set[Nat]]("λw:num. δ(w) ≤ ν(w) ∧ ν(w) + s(w) ≤ card(V)"),
						u)))
		})
		// Fields below B satisfying the conditions of the test, read through
		// the ports, pack into labels that pass it.
		pack := ctx.Lemma(Statement{
			Binders: "∀M n B:num. " +
				"∀V:set(num). " +
				"∀σ:(prod(num, num) → prod(num, num)). " +
				"∀ρ c ν δ π s:(num → num).",
			Hypotheses: []string{
				"∀w i:num. w ∈ V ∧ i < 4 ⇒ «far»(w, i) ∈ V",
				"∀u:num. u ∈ V ⇒ c(u) < B ∧ ν(u) < B ∧ δ(u) < B ∧ π(u) < B ∧ s(u) < B",
				"∀u:num. u ∈ V ⇒ ρ(u) ≤ n ∧ ν(u) < M",
				"∀u i:num. u ∈ V ∧ i < 4 ⇒ δ(u) ≤ δ(«far»(u, i)) + 1",
				"∀u:num. u ∈ V ∧ ρ(u) = 1 ⇒ δ(u) = 0 ∧ π(u) = 0 ∧ ν(u) = 0 ∧ c(u) = n",
				"∀u:num. " +
					"    u ∈ V ∧ ρ(u) ≠ 1 ⇒ " +
					"    π(u) < 4 ∧ δ(«parent»(u)) + 1 = δ(u) ∧ (∀i:num. i < π(u) ⇒ δ(«far»(u, i)) + 1 ≠ δ(u))",
				"∀u:num. u ∈ V ⇒ s(u) = «field start»(u, 4)",
				"∀u:num. " +
					"    u ∈ V ⇒ " +
					"    c(u) = " +
					"    COND(ρ(u) = 0, 0, 1) + " +
					"    nat_sum({i:num | i < 4}, λi:num. COND(«field below»(u, i), c(«far»(u, i)), 0))",
				"∀u i:num. u ∈ V ∧ i < 4 ∧ «field below»(u, i) ⇒ ν(«far»(u, i)) = ν(u) + «field start»(u, i)",
				"∀u:num. u ∈ V ∧ ρ(u) ≠ 0 ⇒ σ((u, 0)) = (u, 0)",
			},
			Conclusion: "(∀u:num. u ∉ V ⇒ «marked label»(u) = 0) ∧ " +
				"(∀u:num. u ∈ V ⇒ «marked label»(u) < B ^ 5) ∧ " +
				"«named»(«marked label»)",
		}, func(
			a *Argument,
			M, n, B *Expr[Nat],
			V *Expr[Set[Nat]],
			σ *Arrow[portDart, portDart],
			ρ, c, ν, δ, π, s *Arrow[Nat, Nat],
			nbr, digits, markNames, lip, atMark, firstUp, sizes, counts, childNames, open Fact,
		) {
			readBack := a.Have(
				"each label reads back as its five fields",
				Statement{
					Binders: "∀w:num.",
					Hypotheses: []string{
						"w ∈ V",
					},
					Conclusion: "rem(«marked label»(w), B) = c(w) ∧ " +
						"«root»(«marked label»(w)) = ν(w) ∧ " +
						"«depth»(«marked label»(w)) = δ(w) ∧ " +
						"«port»(«marked label»(w)) = π(w) ∧ " +
						"«total»(«marked label»(w)) = s(w)",
				},
				Derive(func(b *Argument) {
					w := b.FixAs[Nat]("w")
					wIn := b.Assume()
					b.Show(
						"the four lower fields are digits",
						By(
							wIn,
							digits.At(w),
							port_tree_label.TreeLabelFields.At(B, c.Apply(w), ν.Apply(w), δ.Apply(w), π.Apply(w), s.Apply(w))))
				}))
			vanish := a.Have(
				"off V the labels vanish",
				"∀u:num. u ∉ V ⇒ «marked label»(u) = 0",
				Derive(func(b *Argument) {
					b.FixAs[Nat]("u")
					b.Show(
						"the label is 0 off V",
						By(b.Assume()))
				}))
			bounded := a.Have(
				"each label is below B⁵",
				"∀u:num. u ∈ V ⇒ «marked label»(u) < B ^ 5",
				Derive(func(b *Argument) {
					u := b.FixAs[Nat]("u")
					uIn := b.Assume()
					b.Show(
						"its five fields are digits",
						By(
							uIn,
							digits.At(u),
							port_tree_label.TreeLabelBound.At(B, c.Apply(u), ν.Apply(u), δ.Apply(u), π.Apply(u), s.Apply(u))))
				}))
			passes := a.Have(
				"each vertex passes the naming test",
				Statement{
					Binders: "∀v:num.",
					Hypotheses: []string{
						"v ∈ V",
					},
					Conclusion: "port_name_test(M, " +
						"    n, " +
						"    B, " +
						"    ρ(v), " +
						"    «marked label»(v), " +
						"    λi:num. snd(σ((v, i))), " +
						"    λi:num. ρ(«far»(v, i)), " +
						"    λi:num. «marked label»(«far»(v, i)))",
				},
				Derive(func(b *Argument) {
					v := b.FixAs[Nat]("v")
					vIn := b.Assume()
					read := b.Have(
						"behind each port the labels read as the fields",
						Statement{
							Binders: "∀j:num.",
							Hypotheses: []string{
								"j < 4",
							},
							Conclusion: "COND(port_child(B, " +
								"        «marked label»(v), " +
								"        λi:num. snd(σ((v, i))), " +
								"        λi:num. «marked label»(«far»(v, i)), " +
								"        j), " +
								"    «total»(«marked label»(«far»(v, j))), " +
								"    0) = " +
								"COND(«field below»(v, j), s(«far»(v, j)), 0) ∧ " +
								"COND(port_child(B, " +
								"        «marked label»(v), " +
								"        λi:num. snd(σ((v, i))), " +
								"        λi:num. «marked label»(«far»(v, i)), " +
								"        j), " +
								"    rem(«marked label»(«far»(v, j)), B), " +
								"    0) = " +
								"COND(«field below»(v, j), c(«far»(v, j)), 0)",
						},
						Derive(func(d *Argument) {
							j := d.FixAs[Nat]("j")
							port := d.Assume()
							d.Show(
								"read the labels at v and behind port j",
								Simp(Fwd(port_tree_label.PortChildDef)),
								By(port, vIn, nbr.At(v, j), readBack.At(v), readBack.At(d.TermAs[Nat]("«far»(v, j)"))))
						}))
					starts := b.Have(
						"the starts of the ports, read off the labels, are those read off the fields",
						Statement{
							Binders: "∀k:num.",
							Hypotheses: []string{
								"k ≤ 4",
							},
							Conclusion: "«start»(«marked label»(v), " +
								"    λi:num. snd(σ((v, i))), " +
								"    λi:num. «marked label»(«far»(v, i)), " +
								"    k) = " +
								"«field start»(v, k)",
						},
						Derive(func(d *Argument) {
							d.FixAs[Nat]("k")
							upTo := d.Assume()
							pointwise := d.Have(
								"each earlier port contributes alike",
								Statement{
									Binders: "∀j:num.",
									Hypotheses: []string{
										"j ∈ {j:num | j < k}",
									},
									Conclusion: "COND(port_child(B, " +
										"        «marked label»(v), " +
										"        λi:num. snd(σ((v, i))), " +
										"        λi:num. «marked label»(«far»(v, i)), " +
										"        j), " +
										"    «total»(«marked label»(«far»(v, j))), " +
										"    0) = " +
										"COND(«field below»(v, j), s(«far»(v, j)), 0)",
								},
								Derive(func(g *Argument) {
									j := g.FixAs[Nat]("j")
									earlier := g.Assume()
									port := g.Have(
										"an earlier port is a port",
										"j < 4",
										ByArith(upTo, earlier))
									g.Show(
										"read the port",
										By(port, read.At(j)))
								}))
							d.Show(
								"so do the sums",
								By(
									pointwise,
									nat_sum.Congruence.At(
										d.TermAs[Set[Nat]]("{j:num | j < k}"),
										d.TermAs[Fun[Nat, Nat]](
											"λj:num. "+
												"    COND(port_child(B, "+
												"            «marked label»(v), "+
												"            λi:num. snd(σ((v, i))), "+
												"            λi:num. «marked label»(«far»(v, i)), "+
												"            j), "+
												"        «total»(«marked label»(«far»(v, j))), "+
												"        0)"),
										d.TermAs[Fun[Nat, Nat]]("λj:num. COND(«field below»(v, j), s(«far»(v, j)), 0)"))))
						}))
					childCounts := b.Have(
						"the counts of the children read alike",
						"nat_sum({i:num | i < 4}, "+
							"    λi:num. "+
							"        COND(port_child(B, "+
							"                «marked label»(v), "+
							"                λi:num. snd(σ((v, i))), "+
							"                λi:num. «marked label»(«far»(v, i)), "+
							"                i), "+
							"            rem(«marked label»(«far»(v, i)), B), "+
							"            0)) = "+
							"nat_sum({i:num | i < 4}, λi:num. COND(«field below»(v, i), c(«far»(v, i)), 0))",
						By(
							read,
							nat_sum.Congruence.At(
								b.TermAs[Set[Nat]]("{i:num | i < 4}"),
								b.TermAs[Fun[Nat, Nat]](
									"λi:num. "+
										"    COND(port_child(B, "+
										"            «marked label»(v), "+
										"            λi:num. snd(σ((v, i))), "+
										"            λi:num. «marked label»(«far»(v, i)), "+
										"            i), "+
										"        rem(«marked label»(«far»(v, i)), B), "+
										"        0)"),
								b.TermAs[Fun[Nat, Nat]]("λi:num. COND(«field below»(v, i), c(«far»(v, i)), 0)"))))
					// The mark 1 sets the depth, the port, the name and the count, read off the fields at v.
					markOne := func() Action {
						return Derive(func(d *Argument) {
							d.Show(
								"read its fields",
								By(d.Assume(), vIn, atMark.At(v), readBack.At(v)))
						})
					}
					b.Show(
						"the test at v is the conditions on the fields",
						Simp(Fwd(PortNameTestDef)),
						SplitConjAll(
							Case(
								"the mark is at most n",
								By(vIn, markNames.At(v))),
							Case(
								"the name is below M",
								By(vIn, readBack.At(v), markNames.At(v))),
							Case(
								"the depth drops by at most one across a port",
								Derive(func(d *Argument) {
									i := d.FixAs[Nat]("i")
									port := d.Assume()
									d.Show(
										"read the depths at v and behind port i",
										By(
											port,
											vIn,
											nbr.At(v, i),
											readBack.At(v),
											readBack.At(d.TermAs[Nat]("«far»(v, i)")),
											lip.At(v, i)))
								})),
							Case(
								"the vertex of mark 1 has depth 0",
								markOne()),
							Case(
								"port 0",
								markOne()),
							Case(
								"name 0",
								markOne()),
							Case(
								"and counts n",
								markOne()),
							Case(
								"elsewhere the parent port is a port",
								Derive(func(d *Argument) {
									d.Show(
										"read the parent port",
										By(d.Assume(), vIn, firstUp.At(v), readBack.At(v)))
								})),
							Case(
								"leading one level up",
								Derive(func(d *Argument) {
									d.Show(
										"read the depths at v and behind its parent port",
										By(
											d.Assume(),
											vIn,
											firstUp.At(v),
											readBack.At(v),
											readBack.At(d.TermAs[Nat]("«parent»(v)")),
											nbr.At(v, π.Apply(v))))
								})),
							Case(
								"and no earlier port does",
								Derive(func(d *Argument) {
									other := d.Assume()
									i := d.FixAs[Nat]("i")
									before := d.Assume()
									port := d.Have(
										"an earlier port is a port",
										"i < 4",
										ByArith(before, other, vIn, firstUp.At(v), readBack.At(v)))
									d.Show(
										"and leads no level up",
										By(
											port,
											before,
											other,
											vIn,
											firstUp.At(v),
											readBack.At(v),
											readBack.At(d.TermAs[Nat]("«far»(v, i)")),
											nbr.At(v, i)))
								})),
							Case(
								"the size adds the children's",
								ByArith(vIn, readBack.At(v), sizes.At(v), starts.At(b.TermAs[Nat]("4")))),
							Case(
								"the count adds the children's",
								By(vIn, readBack.At(v), counts.At(v), childCounts)),
							Case(
								"a child's name follows its parent's",
								Derive(func(d *Argument) {
									i := d.FixAs[Nat]("i")
									given := d.Unfolded(d.Assume(), port_tree_label.PortChildDef)
									d.Show(
										"the child is named by the start of its port",
										ByArith(
											given,
											vIn,
											nbr.At(v, i),
											readBack.At(v),
											readBack.At(d.TermAs[Nat]("«far»(v, i)")),
											childNames.At(v, i),
											starts.At(i)))
								})),
							Case(
								"port 0 of a marked vertex is open, so it leads back to port 0",
								Derive(func(d *Argument) {
									d.Show(
										"σ fixes the dart",
										By(d.Assume(), vIn, open.At(v), pairs.Snd))
								})),
							Case(
								"and behind it the vertex's own name is read",
								Derive(func(d *Argument) {
									d.Show(
										"σ fixes the dart",
										By(d.Assume(), vIn, open.At(v), pairs.Fst))
								}))))
				}))
			a.Show(
				"the labels vanish off V, are below B⁵ and pass the test",
				By(vanish, bounded, passes))
		})
		return ctx.Theorem(headline, func(
			a *Argument,
			M, n, B *Expr[Nat],
			V *Expr[Set[Nat]],
			σ *Arrow[portDart, portDart],
			ρ *Arrow[Nat, Nat],
			mapOn, connected, oneMark, sizeV, marks, count, open, bigM, bigN, base4 Fact,
		) {
			// The vertex r of mark 1, at the root.
			finite := a.Have(
				"V is finite",
				"finite(V)",
				By(mapOn, port_map.PortMapOnDef))
			marked := a.TermAs[Set[Nat]]("{v:num | v ∈ V ∧ ρ(v) = 1}")
			finiteMarked := a.Have(
				"so is its set of vertices of mark 1",
				"finite({v:num | v ∈ V ∧ ρ(v) = 1})",
				By(finite, finite_set.FiniteRestrict.At(V, a.TermAs[Set[Nat]]("λv:num. ρ(v) = 1"))))
			nonempty := a.Have(
				"a set of one element is not empty",
				"{v:num | v ∈ V ∧ ρ(v) = 1} ≠ ∅",
				ByArith(oneMark, finiteMarked, cardinality.CardEqZero.At(marked)))
			r, mark := a.ObtainAs[Nat](
				"let r be a vertex of mark 1",
				"∃r:num. r ∈ V ∧ ρ(r) = 1",
				BySets(nonempty))
			only := a.Have(
				"it is the only one",
				"∀v:num. v ∈ V ∧ ρ(v) = 1 ⇔ v = r",
				BySets(oneMark, finiteMarked, mark, cardinality.CardOneSingleton.At(marked, r)))
			// The depth: the distance from r.
			graph := a.TermAs[Fun2[Nat, Nat, Bool]]("port_simple(σ)")
			symmetric := a.Have(
				"the simple graph of the ports is symmetric",
				"symmetric_on(V, port_simple(σ))",
				By(mapOn, port_map.PortSimpleSymmetric))
			rooted := a.Have(
				"r lies in the component of every vertex, V being connected",
				"∀u:num. u ∈ V ⇒ r ∈ graph_component(V, port_simple(σ), u)",
				By(connected, mark, simple_graph.ConnectedDef, simple_graph.InComponent))
			δ, depths := a.ObtainAs[Fun[Nat, Nat]](
				"measure the depth from r",
				"∃δ:(num → num). "+
					"    (∀u:num. u ∈ V ⇒ (δ(u) = 0 ⇔ r = u)) ∧ "+
					"    (∀u w:num. "+
					"        w ∈ V ∧ u ∈ graph_component(V, port_simple(σ), w) ∧ port_simple(σ, w, u) ⇒ "+
					"        δ(u) ≤ δ(w) + 1) ∧ "+
					"    (∀u:num. "+
					"        u ∈ V ∧ 0 < δ(u) ⇒ "+
					"        ∃w:num. "+
					"            w ∈ graph_component(V, port_simple(σ), u) ∧ port_simple(σ, w, u) ∧ δ(w) + 1 = δ(u))",
				By(symmetric, rooted, simple_graph.RootedDepth.At(V, graph, a.TermAs[Fun[Nat, Nat]]("λu:num. r"))))
			level := a.Conjuncts(
				depths,
				"depth 0 marks r",
				"an edge raises the depth by at most one",
				"below r a neighbour is one level up")
			nbr := a.Have(
				"the vertex behind a port of a vertex of V lies in V",
				"∀w i:num. w ∈ V ∧ i < 4 ⇒ «far»(w, i) ∈ V",
				By(mapOn, port_map.PortMapDart))
			markDepth := a.Have(
				"a vertex carries the mark 1 exactly when it has depth 0",
				"∀u:num. u ∈ V ⇒ (ρ(u) = 1 ⇔ δ(u) = 0)",
				By(Normalized, only, level[0]))
			lip := a.Have(
				"across a port the depth drops by at most one",
				"∀u i:num. u ∈ V ∧ i < 4 ⇒ δ(u) ≤ δ(«far»(u, i)) + 1",
				Derive(func(b *Argument) {
					u := b.FixAs[Nat]("u")
					i := b.FixAs[Nat]("i")
					given := b.Assume()
					b.Cases(b.Term("«far»(u, i) = u"))
					b.When(
						"port i leads back to u",
						func(d *Argument, loop Fact) {
							d.Show(
								"the depth is the same",
								ByArith(loop))
						})
					b.Otherwise(
						"port i leads to a neighbour",
						func(d *Argument, other Fact) {
							w := d.TermAs[Nat]("«far»(u, i)")
							forward := d.Have(
								"the vertex behind port i is a neighbour of u in V",
								"«far»(u, i) ∈ V ∧ port_simple(σ, u, «far»(u, i))",
								By(
									other,
									given,
									mapOn,
									port_map.PortMapDart.At(V, σ, u, i),
									port_map.PortSimpleDef,
									port_map.PortStepDef))
							back := d.Have(
								"and u one of it",
								"port_simple(σ, «far»(u, i), u)",
								By(given, forward, symmetric, equivalence.SymmetricOnDef))
							within := d.Have(
								"u lies in its component, V being connected",
								"u ∈ graph_component(V, port_simple(σ), «far»(u, i))",
								By(
									given,
									mapOn,
									connected,
									port_map.PortMapDart.At(V, σ, u, i),
									simple_graph.ConnectedDef,
									simple_graph.InComponent))
							d.Show(
								"an edge raises the depth by at most one",
								By(given, forward, back, within, level[1].At(u, w)))
						})
				}))
			upward := a.Have(
				"away from the mark 1 some port leads one level up",
				"∀u:num. u ∈ V ∧ ρ(u) ≠ 1 ⇒ ∃i:num. i < 4 ∧ δ(«far»(u, i)) + 1 = δ(u)",
				Derive(func(b *Argument) {
					u := b.FixAs[Nat]("u")
					given := b.Assume()
					_, up := b.UnpackAs[Nat](
						b.Have(
							"u lies below r, so some neighbour lies one level up",
							"∃w:num. w ∈ graph_component(V, port_simple(σ), u) ∧ port_simple(σ, w, u) ∧ δ(w) + 1 = δ(u)",
							ByArith(given, markDepth.At(u), level[2].At(u))),
						"w")
					back := b.Have(
						"the edge from w to u leads back from u to w",
						"w ∈ V ∧ port_simple(σ, u, w)",
						BySets(up, symmetric, equivalence.SymmetricOnDef, simple_graph.InComponent))
					i, port := b.UnpackAs[Nat](
						b.Have(
							"w lies behind a port of u",
							"∃i:num. i < 4 ∧ «far»(u, i) = w",
							By(back, port_map.PortSimpleDef, port_map.PortStepDef)),
						"i")
					b.Take(i)
					b.Show(
						"that port leads one level up",
						By(Normalized, port, up))
				}))
			// The parent port and the parent.
			π, parents := a.ObtainAs[Fun[Nat, Nat]](
				"name as parent port the first port one level up",
				"∃π:(num → num). ∀u:num. "+
					"    u ∈ V ⇒ "+
					"    (ρ(u) = 1 ⇒ π(u) = 0) ∧ "+
					"    (ρ(u) ≠ 1 ⇒ "+
					"        π(u) < 4 ∧ δ(«far»(u, π(u))) + 1 = δ(u) ∧ (∀i:num. i < π(u) ⇒ δ(«far»(u, i)) + 1 ≠ δ(u)))",
				By(upward, At(ports, V, σ, ρ, δ)))
			firstUp := a.Have(
				"away from the mark 1 the parent port is the first port one level up",
				Statement{
					Binders: "∀u:num.",
					Hypotheses: []string{
						"u ∈ V",
						"ρ(u) ≠ 1",
					},
					Conclusion: "π(u) < 4 ∧ δ(«parent»(u)) + 1 = δ(u) ∧ (∀i:num. i < π(u) ⇒ δ(«far»(u, i)) + 1 ≠ δ(u))",
				},
				By(parents))
			up := a.Have(
				"so the parent lies in V one level up",
				"∀w:num. w ∈ V ∧ ρ(w) ≠ 1 ⇒ π(w) < 4 ∧ «parent»(w) ∈ V ∧ δ(«parent»(w)) + 1 = δ(w)",
				Derive(func(b *Argument) {
					w := b.FixAs[Nat]("w")
					b.Show(
						"the parent port is a port",
						By(b.Assume(), parents.At(w), nbr))
				}))
			upR := a.Have(
				"so does the parent of every vertex but r",
				"∀w:num. w ∈ V ∧ w ≠ r ⇒ π(w) < 4 ∧ «parent»(w) ∈ V ∧ δ(«parent»(w)) + 1 = δ(w)",
				By(only, up))
			rootLevel := a.Have(
				"r has depth 0",
				"δ(r) = 0",
				By(mark, level[0].At(r)))
			// The sizes and the counts: subtree totals, read through the ports.
			parentMap := a.TermAs[Fun[Nat, Nat]]("«parent»")
			s, sizeTotals := a.ObtainAs[Fun[Nat, Nat]](
				"take the subtree sizes",
				"∃s:(num → num). "+
					"    (∀u:num. u ∈ V ⇒ s(u) = 1 + nat_sum({w:num | w ∈ V ∧ w ≠ r ∧ «parent»(w) = u}, s)) ∧ "+
					"    s(r) = card(V) ∧ "+
					"    (∀u:num. u ∈ V ⇒ s(u) ≤ card(V))",
				By(finite, mark, upR, simple_graph.SubtreeTotals.At(V, r, parentMap, δ)))
			sizeParts := a.Conjuncts(
				sizeTotals,
				"each size is one more than its children's",
				"the size at r is card V",
				"no size exceeds card V")
			c, countTotals := a.ObtainAs[Fun[Nat, Nat]](
				"take the counts of marked vertices in each subtree",
				"∃c:(num → num). "+
					"    (∀u:num. "+
					"        u ∈ V ⇒ "+
					"        c(u) = COND(ρ(u) = 0, 0, 1) + nat_sum({w:num | w ∈ V ∧ w ≠ r ∧ «parent»(w) = u}, c)) ∧ "+
					"    c(r) = nat_sum(V, λv:num. COND(ρ(v) = 0, 0, 1)) ∧ "+
					"    (∀u:num. u ∈ V ⇒ c(u) ≤ c(r))",
				By(
					finite,
					mark,
					upR,
					port_tree_label.TreeSums.At(
						V, r, parentMap, δ, a.TermAs[Fun[Nat, Nat]]("λv:num. COND(ρ(v) = 0, 0, 1)"))))
			countParts := a.Conjuncts(
				countTotals,
				"each count adds the mark's to its children's",
				"the count at r is the number of marked vertices",
				"no count exceeds the count at r")
			sizes := a.Have(
				"each size is one more than the sizes behind the ports leading one level down",
				"∀u:num. u ∈ V ⇒ s(u) = «field start»(u, 4)",
				Derive(func(b *Argument) {
					u := b.FixAs[Nat]("u")
					uIn := b.Assume()
					b.Show(
						"read the children through the ports",
						By(
							At(portSums, V, σ, δ, π, s, b.TermAs[Fun[Nat, Nat]]("λu:num. 1"), r, u),
							mapOn,
							rootLevel,
							upR,
							sizeParts[0],
							uIn))
				}))
			counts := a.Have(
				"each count adds the mark's to the counts behind the ports leading one level down",
				Statement{
					Binders: "∀u:num.",
					Hypotheses: []string{
						"u ∈ V",
					},
					Conclusion: "c(u) = " +
						"COND(ρ(u) = 0, 0, 1) + " +
						"nat_sum({i:num | i < 4}, λi:num. COND(«field below»(u, i), c(«far»(u, i)), 0))",
				},
				Derive(func(b *Argument) {
					u := b.FixAs[Nat]("u")
					uIn := b.Assume()
					b.Show(
						"read the children through the ports",
						By(
							At(portSums, V, σ, δ, π, c, b.TermAs[Fun[Nat, Nat]]("λu:num. COND(ρ(u) = 0, 0, 1)"), r, u),
							mapOn,
							rootLevel,
							upR,
							countParts[0],
							uIn))
				}))
			indicator := a.Have(
				"a vertex counts 1 exactly when it is marked",
				"nat_sum(V, λv:num. COND(ρ(v) = 0, 0, 1)) = nat_sum(V, λv:num. COND(ρ(v) ≠ 0, 1, 0))",
				ByArith(nat_sum.Congruence.At(
					V,
					a.TermAs[Fun[Nat, Nat]]("λv:num. COND(ρ(v) = 0, 0, 1)"),
					a.TermAs[Fun[Nat, Nat]]("λv:num. COND(ρ(v) ≠ 0, 1, 0)"))))
			rootCount := a.Have(
				"so r counts the n marked vertices",
				"c(r) = n",
				By(
					countParts[1],
					indicator,
					count,
					finite,
					nat_sum.CountByIndicator.At(V, a.TermAs[Set[Nat]]("λv:num. ρ(v) ≠ 0"))))
			// The names, and their bounds.
			ν, names := a.ObtainAs[Fun[Nat, Nat]](
				"name r by 0 and a child by its parent's name plus the start of its port",
				"∃ν:(num → num). ∀x:num. "+
					"    ν(x) = "+
					"    COND(x ∈ V ∧ ρ(x) ≠ 1, ν(«parent»(x)) + «field start»(«parent»(x), snd(σ((x, π(x))))), 0)",
				By(up, At(recursion, V, σ, ρ, δ, π, s)))
			childNames := a.Have(
				"a child's name is its parent's plus the start of its port",
				"∀u i:num. u ∈ V ∧ i < 4 ∧ «field below»(u, i) ⇒ ν(«far»(u, i)) = ν(u) + «field start»(u, i)",
				Derive(func(b *Argument) {
					u := b.FixAs[Nat]("u")
					i := b.FixAs[Nat]("i")
					given := b.Assume()
					reverse := b.Have(
						"the child lies in V away from the mark 1, with u as its parent at the port σ pairs with i",
						"«far»(u, i) ∈ V ∧ "+
							"ρ(«far»(u, i)) ≠ 1 ∧ "+
							"«parent»(«far»(u, i)) = u ∧ "+
							"snd(σ((«far»(u, i), π(«far»(u, i))))) = i",
						ByArith(
							given,
							mapOn,
							nbr,
							markDepth,
							port_map.PortMapDart.At(V, σ, u, i),
							pairs.PairEta.At(b.TermAs[portDart]("σ((u, i))")),
							pairs.Fst,
							pairs.Snd))
					b.Show(
						"the rule at the child",
						By(reverse, names.At(b.TermAs[Nat]("«far»(u, i)"))))
				}))
			atMarkFields := a.Have(
				"at the mark 1 the depth and the name are 0 and the size is card V",
				"∀w:num. w ∈ V ∧ ρ(w) = 1 ⇒ δ(w) = 0 ∧ ν(w) = 0 ∧ s(w) = card(V)",
				Derive(func(b *Argument) {
					w := b.FixAs[Nat]("w")
					b.Show(
						"the vertex is r",
						By(b.Assume(), only.At(w), names.At(w), sizeParts[1], rootLevel))
				}))
			nameBounds := a.Have(
				"a name lies at least as high as its depth, and a name plus its size within card V",
				"∀u:num. u ∈ V ⇒ δ(u) ≤ ν(u) ∧ ν(u) + s(u) ≤ card(V)",
				Derive(func(b *Argument) {
					u := b.FixAs[Nat]("u")
					uIn := b.Assume()
					b.Show(
						"by induction along the parent ports",
						By(At(bounds, V, σ, ρ, δ, π, s, ν, u), mapOn, atMarkFields, up, sizes, names, uIn))
				}))
			digits := a.Have(
				"every field is a digit",
				"∀u:num. u ∈ V ⇒ c(u) < B ∧ ν(u) < B ∧ δ(u) < B ∧ π(u) < B ∧ s(u) < B",
				Derive(func(b *Argument) {
					u := b.FixAs[Nat]("u")
					uIn := b.Assume()
					b.Show(
						"each is at most n, below card V or below 4, and B exceeds M and n and is at least 4",
						ByArith(
							uIn,
							nameBounds.At(u),
							parents.At(u),
							bigM,
							bigN,
							base4,
							sizeV,
							rootCount,
							countParts[2].At(u),
							sizes.At(u)))
				}))
			markNames := a.Have(
				"the marks are at most n and the names below M",
				"∀u:num. u ∈ V ⇒ ρ(u) ≤ n ∧ ν(u) < M",
				Derive(func(b *Argument) {
					u := b.FixAs[Nat]("u")
					uIn := b.Assume()
					b.Show(
						"a size is positive",
						ByArith(uIn, marks.At(u), nameBounds.At(u), sizeV, sizes.At(u)))
				}))
			atMark := a.Have(
				"the vertex of mark 1 has depth, parent port and name 0 and counts n",
				"∀u:num. u ∈ V ∧ ρ(u) = 1 ⇒ δ(u) = 0 ∧ π(u) = 0 ∧ ν(u) = 0 ∧ c(u) = n",
				Derive(func(b *Argument) {
					u := b.FixAs[Nat]("u")
					b.Show(
						"the vertex is r",
						By(b.Assume(), only.At(u), parents.At(u), atMarkFields.At(u), rootCount))
				}))
			labels := a.Have(
				"the fields pack into labels that pass the naming test",
				"(∀u:num. u ∉ V ⇒ «marked label»(u) = 0) ∧ "+
					"(∀u:num. u ∈ V ⇒ «marked label»(u) < B ^ 5) ∧ "+
					"«named»(«marked label»)",
				By(
					At(pack, M, n, B, V, σ, ρ, c, ν, δ, π, s),
					nbr,
					digits,
					markNames,
					lip,
					atMark,
					firstUp,
					sizes,
					counts,
					childNames,
					open))
			a.Take(a.TermAs[Fun[Nat, Nat]]("«marked label»"))
			a.Show(
				"the packed labels serve",
				By(labels))
		})
	}),
})}
