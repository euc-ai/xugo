package panel_naming

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/certified_separator/port_tree_label"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/port_map"
	"github.com/euc-ai/xugo/library/proofs/iterate/nat/nat_sum"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/registry"
)

// MarkedTreeSums — on a port map where every vertex but a root r of depth 0
// names a parent port leading one level up, totals that add to each weight the
// totals behind the ports leading one level down are the subtree totals of
// that tree: the root's is the sum of all the weights, and no total exceeds
// it. The parent ports make V a tree under r, whose subtree totals (TreeSums)
// are read port by port (PortChildrenSum); a port one level down leads to
// another label, so S obeys the recursion those totals obey, and the two
// agree (TreeSumsUnique).
var MarkedTreeSums = markedTreeSumsThm{family.Add(registry.ProofEntry{
	Name: "MarkedTreeSums",
	Key:  "prop_d8ee195b1c82790f",
	Build: family.Theorem(Statement{
		Binders: "∀V:set(num). ∀σ:(prod(num, num) → prod(num, num)). ∀T S c:(num → num). ∀B r:num.",
		Hypotheses: []string{
			"port_map_on(V, σ)",
			"0 < B",
			"r ∈ V",
			"«depth»(T(r)) = 0",
			"∀w:num. w ∈ V ∧ w ≠ r ⇒ «port»(T(w)) < 4 ∧ «depth»(T(«far»(w, «port»(T(w))))) + 1 = «depth»(T(w))",
			"∀u:num. " +
				"    u ∈ V ⇒ " +
				"    S(u) = " +
				"    c(u) + " +
				"    nat_sum({i:num | i < 4}, " +
				"        λi:num. " +
				"            COND(port_child(B, T(u), λi:num. snd(σ((u, i))), λi:num. T(«far»(u, i)), i), " +
				"                S(«far»(u, i)), " +
				"                0))",
		},
		Conclusion: "S(r) = nat_sum(V, c) ∧ (∀u:num. u ∈ V ⇒ S(u) ≤ S(r))",
		Abbrev: Abbrev{
			// port_child read at the vertex u of T, with the label behind the port
			// another label: the child test of TreeSumsUnique and PortChildrenSum,
			// the labels serving as the names.
			{Name: "other below", Text: "λu i:num. " +
				"    T(«far»(u, i)) ≠ T(u) ∧ " +
				"    «depth»(T(«far»(u, i))) = «depth»(T(u)) + 1 ∧ " +
				"    «port»(T(«far»(u, i))) = snd(σ((u, i)))"},
		},
	}, func(
		a *Argument,
		V *Expr[Set[Nat]],
		σ *Arrow[portDart, portDart],
		T, S, c *Arrow[Nat, Nat],
		B, r *Expr[Nat],
		portMap, positive, rIn, rootLevel, parent, sums Fact,
	) {
		depth := a.TermAs[Fun[Nat, Nat]]("λx:num. «depth»(T(x))")
		into := a.Have(
			"every port of a vertex of V leads into V",
			"∀w i:num. w ∈ V ∧ i < 4 ⇒ «far»(w, i) ∈ V",
			Derive(func(b *Argument) {
				w := b.FixAs[Nat]("w")
				i := b.FixAs[Nat]("i")
				b.Show(
					"σ sends a dart of V to a dart of V",
					By(b.Assume(), portMap, port_map.PortMapDart.At(V, σ, w, i)))
			}))
		up := a.Have(
			"every vertex but r has its parent in V, one level up",
			Statement{
				Binders:    "∀w:num.",
				Hypotheses: []string{"w ∈ V", "w ≠ r"},
				Conclusion: "«far»(w, «port»(T(w))) ∈ V ∧ «depth»(T(«far»(w, «port»(T(w))))) + 1 = «depth»(T(w))",
			},
			Derive(func(b *Argument) {
				w := b.FixAs[Nat]("w")
				b.Show(
					"its parent port is one of its four ports",
					By(
						b.Assume(),
						parent.At(w),
						portMap,
						port_map.PortMapDart.At(V, σ, w, b.TermAs[Nat]("«port»(T(w))"))))
			}))
		distinct := a.Have(
			"a label one level deeper is another label",
			"∀x y:num. «depth»(x) = «depth»(y) + 1 ⇒ x ≠ y",
			Derive(func(b *Argument) {
				b.FixAs[Nat]("x")
				b.FixAs[Nat]("y")
				b.Show(
					"equal labels have equal depths",
					ByArith(b.Assume()))
			}))
		apart := a.Have(
			"one level up, the parent carries another label",
			Statement{
				Binders:    "∀w:num.",
				Hypotheses: []string{"w ∈ V", "w ≠ r"},
				Conclusion: "«port»(T(w)) < 4 ∧ " +
					"T(«far»(w, «port»(T(w)))) ≠ T(w) ∧ " +
					"«depth»(T(«far»(w, «port»(T(w))))) + 1 = «depth»(T(w))",
			},
			Derive(func(b *Argument) {
				w := b.FixAs[Nat]("w")
				b.Show(
					"its depth is one less",
					By(
						b.Assume(),
						parent.At(w),
						distinct.At(b.TermAs[Nat]("T(w)"), b.TermAs[Nat]("T(«far»(w, «port»(T(w))))"))))
			}))
		s, tree := a.ObtainAs[Fun[Nat, Nat]](
			"the tree of parent pointers carries the subtree totals of the weights c",
			"∃s:(num → num). "+
				"    (∀u:num. "+
				"        u ∈ V ⇒ "+
				"        s(u) = c(u) + nat_sum({v:num | v ∈ V ∧ v ≠ r ∧ «far»(v, «port»(T(v))) = u}, s)) ∧ "+
				"    s(r) = nat_sum(V, c) ∧ "+
				"    (∀u:num. u ∈ V ⇒ s(u) ≤ s(r))",
			By(
				up,
				portMap,
				rIn,
				port_map.PortMapOnDef.At(V, σ),
				port_tree_label.TreeSums.At(
					V, r, a.TermAs[Fun[Nat, Nat]]("λw:num. «far»(w, «port»(T(w)))"), depth, c)))
		subtree := a.Conjuncts(
			tree,
			"each total adds its weight to the totals of the children",
			"the root's total is the sum of the weights",
			"no total exceeds the root's")
		ports := a.Have(
			"so s adds to each weight the totals behind the ports leading one level down",
			Statement{
				Binders:    "∀u:num.",
				Hypotheses: []string{"u ∈ V"},
				Conclusion: "s(u) = " +
					"c(u) + nat_sum({i:num | i < 4}, λi:num. COND(«other below»(u, i), s(«far»(u, i)), 0))",
			},
			Derive(func(b *Argument) {
				u := b.FixAs[Nat]("u")
				uIn := b.Assume()
				children := b.Have(
					"σ pairs the ports leading down from u with the parent ports of its children",
					"nat_sum({v:num | v ∈ V ∧ v ≠ r ∧ «far»(v, «port»(T(v))) = u}, s) = "+
						"nat_sum({i:num | i < 4}, λi:num. COND(«other below»(u, i), s(«far»(u, i)), 0))",
					By(
						uIn,
						portMap,
						rootLevel,
						into,
						apart,
						set_order.SubsetRefl.At(V),
						port_tree_label.PortChildrenSum.At(
							V,
							σ,
							T,
							depth,
							b.TermAs[Fun[Nat, Nat]]("λx:num. «port»(T(x))"),
							s,
							V,
							r,
							u)))
				b.Show(
					"each total adds its weight to the totals of the children",
					By(uIn, subtree[0].At(u), children))
			}))
		levels := a.Have(
			"a port passes the level test exactly when it leads one level down, so S obeys the same recursion",
			Statement{
				Binders:    "∀u:num.",
				Hypotheses: []string{"u ∈ V"},
				Conclusion: "S(u) = " +
					"c(u) + nat_sum({i:num | i < 4}, λi:num. COND(«other below»(u, i), S(«far»(u, i)), 0))",
			},
			Derive(func(b *Argument) {
				u := b.FixAs[Nat]("u")
				uIn := b.Assume()
				same := b.Have(
					"a port one level down leads to another label",
					"∀i:num. "+
						"    COND(«other below»(u, i), S(«far»(u, i)), 0) = "+
						"    COND(port_child(B, T(u), λi:num. snd(σ((u, i))), λi:num. T(«far»(u, i)), i), "+
						"        S(«far»(u, i)), "+
						"        0)",
					Derive(func(d *Argument) {
						d.FixAs[Nat]("i")
						d.Show(
							"the level test makes the label behind port i another label",
							Simp(Fwd(port_tree_label.PortChildDef)),
							By(distinct.At(d.TermAs[Nat]("T(«far»(u, i))"), d.TermAs[Nat]("T(u)"))))
					}))
				b.Show(
					"the sums agree term by term",
					By(
						uIn,
						sums.At(u),
						same,
						nat_sum.Congruence.At(
							b.TermAs[Set[Nat]]("{i:num | i < 4}"),
							b.TermAs[Fun[Nat, Nat]]("λi:num. COND(«other below»(u, i), S(«far»(u, i)), 0)"),
							b.TermAs[Fun[Nat, Nat]](
								"λi:num. "+
									"    COND(port_child(B, T(u), λi:num. snd(σ((u, i))), λi:num. T(«far»(u, i)), i), "+
									"        S(«far»(u, i)), "+
									"        0)"))))
			}))
		agree := a.Have(
			"S and s agree on V",
			"∀u:num. u ∈ V ⇒ S(u) = s(u)",
			Derive(func(b *Argument) {
				u := b.FixAs[Nat]("u")
				b.Show(
					"two totals obeying one recursion agree",
					By(
						portMap,
						positive,
						b.Assume(),
						levels,
						ports,
						port_tree_label.TreeSumsUnique.At(V, σ, T, T, c, S, s, B, u)))
			}))
		bounded := a.Have(
			"no total of S exceeds the root's",
			"∀u:num. u ∈ V ⇒ S(u) ≤ S(r)",
			Derive(func(b *Argument) {
				u := b.FixAs[Nat]("u")
				b.Show(
					"as no total of s does",
					ByArith(b.Assume(), rIn, agree.At(u), agree.At(r), subtree[2].At(u)))
			}))
		a.Show(
			"S, like s, sums the weights at the root and is largest there",
			By(Normalized, rIn, agree.At(r), subtree[1], bounded))
	}),
})}

// MarkedTreeNumbering — on a port map with a labeling T whose total fields add
// one to the totals behind the ports leading one level down, names that start
// at 0 at a vertex r of total card(V) and give the vertex behind such a port
// the name of this one plus one plus the totals behind the earlier such ports
// are distinct and below card(V). No tree is assumed: the two recursions and
// the total at r suffice. The names in the window of a vertex, from its own
// for as many as its total, are all taken: past the vertex's own, a number
// falls in the window of one of its ports (SumBelowWindow), which is the
// window of the vertex behind it. At r the window is every number below
// card(V); there are no more names than vertices, so the names are exactly
// those numbers, and as many as the vertices.
var MarkedTreeNumbering = markedTreeNumberingThm{family.Add(registry.ProofEntry{
	Name: "MarkedTreeNumbering",
	Key:  "prop_ad3f07602c3c36fa",
	Build: family.Sections(Statement{
		Binders: "∀V:set(num). ∀σ:(prod(num, num) → prod(num, num)). ∀T:(num → num). ∀B r:num.",
		Hypotheses: []string{
			"port_map_on(V, σ)",
			"r ∈ V",
			"∀u:num. u ∈ V ⇒ «total»(T(u)) = «start»(T(u), λi:num. snd(σ((u, i))), λi:num. T(«far»(u, i)), 4)",
			"«total»(T(r)) = card(V)",
			"«root»(T(r)) = 0",
			"∀u i:num. " +
				"    u ∈ V ∧ i < 4 ∧ port_child(B, T(u), λi:num. snd(σ((u, i))), λi:num. T(«far»(u, i)), i) ⇒ " +
				"    «root»(T(«far»(u, i))) = " +
				"    «root»(T(u)) + «start»(T(u), λi:num. snd(σ((u, i))), λi:num. T(«far»(u, i)), i)",
		},
		Conclusion: "injective_on(V, λv:num. «root»(T(v))) ∧ (∀v:num. v ∈ V ⇒ «root»(T(v)) < card(V))",
	}, func(ctx *Script, headline string) *GoalStackNode {
		window := ctx.Lemma(Statement{
			Binders: "∀V:set(num). ∀σ:(prod(num, num) → prod(num, num)). ∀T:(num → num). ∀B x k v:num.",
			Hypotheses: []string{
				"port_map_on(V, σ)",
				"∀u:num. u ∈ V ⇒ «total»(T(u)) = «start»(T(u), λi:num. snd(σ((u, i))), λi:num. T(«far»(u, i)), 4)",
				"∀u i:num. " +
					"    u ∈ V ∧ i < 4 ∧ port_child(B, T(u), λi:num. snd(σ((u, i))), λi:num. T(«far»(u, i)), i) ⇒ " +
					"    «root»(T(«far»(u, i))) = " +
					"    «root»(T(u)) + «start»(T(u), λi:num. snd(σ((u, i))), λi:num. T(«far»(u, i)), i)",
				"v ∈ V",
				"«root»(T(v)) ≤ x",
				"x < «root»(T(v)) + «total»(T(v))",
				"x < «root»(T(v)) + k",
			},
			Conclusion: "∃y:num. y ∈ V ∧ «root»(T(y)) = x",
		}, func(
			a *Argument,
			V *Expr[Set[Nat]],
			σ *Arrow[portDart, portDart],
			T *Arrow[Nat, Nat],
			B *Expr[Nat],
			portMap, totals, prefix Fact,
		) {
			a.Induct("k")
			a.Base(
				"no number lies at least the name of v and below it",
				func(b *Argument) {
					b.FixAs[Nat]("x")
					b.FixAs[Nat]("v")
					b.Show(
						"x would lie below the name of v plus 0",
						ByArith(b.Assume()))
				})
			a.Step(
				"x is the name of v, or lies in the window of a child",
				func(b *Argument, ih Fact) {
					x := b.FixAs[Nat]("x")
					v := b.FixAs[Nat]("v")
					given := b.Conjuncts(
						b.Assume(),
						"v lies in V",
						"x is at least the name of v",
						"x is below the name of v plus the size of its subtree",
						"x is below the name of v plus k + 1")
					b.Cases(b.TermAs[Bool]("«root»(T(v)) = x"))
					b.When(
						"v is named x",
						func(c *Argument, named Fact) {
							c.Take(v)
							c.Show(
								"v itself",
								By(given[0], named))
						})
					b.Otherwise(
						"x lies past the name of v, among the names of its children's subtrees",
						func(c *Argument, past Fact) {
							inside := c.Have(
								"past the name of v, x falls below the sizes of the subtrees at its ports",
								"x - («root»(T(v)) + 1) < "+
									"nat_sum({j:num | j < 4}, "+
									"    λj:num. "+
									"        COND(port_child(B, T(v), λj:num. snd(σ((v, j))), λj:num. T(«far»(v, j)), j), "+
									"            «total»(T(«far»(v, j))), "+
									"            0))",
								ByArith(past, given[1], given[2], given[0], totals.At(v)))
							i, port := c.UnpackAs[Nat](
								GroupPremises(
									inside,
									At(
										nat_sum.SumBelowWindow,
										c.TermAs[Fun[Nat, Nat]](
											"λj:num. "+
												"    COND(port_child(B, T(v), λj:num. snd(σ((v, j))), λj:num. T(«far»(v, j)), j), "+
												"        «total»(T(«far»(v, j))), "+
												"        0)"),
										c.TermAs[Nat]("4"),
										c.TermAs[Nat]("x - («root»(T(v)) + 1)"))),
								"i")
							between := c.Have(
								"so x lies in the window of port i, past the name of v and the subtrees at the earlier ports",
								"i < 4 ∧ "+
									"«root»(T(v)) + «start»(T(v), λj:num. snd(σ((v, j))), λj:num. T(«far»(v, j)), i) ≤ x ∧ "+
									"x < "+
									"«root»(T(v)) + "+
									"«start»(T(v), λj:num. snd(σ((v, j))), λj:num. T(«far»(v, j)), i) + "+
									"COND(port_child(B, T(v), λj:num. snd(σ((v, j))), λj:num. T(«far»(v, j)), i), "+
									"    «total»(T(«far»(v, i))), "+
									"    0)",
								ByArith(past, given[1], port))
							c.Cases(c.TermAs[Bool]("port_child(B, T(v), λj:num. snd(σ((v, j))), λj:num. T(«far»(v, j)), i)"))
							c.Otherwise(
								"a port that leads no level down holds no subtree, so no number lies in its window",
								func(d *Argument, none Fact) {
									d.Show(
										"its window is empty",
										ByArith(none, between))
								})
							c.When(
								"port i leads to a child, whose window holds x",
								func(d *Argument, child Fact) {
									far := d.TermAs[Nat]("«far»(v, i)")
									next := d.Have(
										"the child's name follows the name of v by one more than the subtrees at the earlier ports",
										"«far»(v, i) ∈ V ∧ "+
											"«root»(T(«far»(v, i))) ≤ x ∧ "+
											"x < «root»(T(«far»(v, i))) + «total»(T(«far»(v, i))) ∧ "+
											"x < «root»(T(«far»(v, i))) + k",
										ByArith(
											child,
											between,
											given[0],
											given[3],
											portMap,
											prefix.At(v, i),
											port_map.PortMapDart.At(V, σ, v, i)))
									d.Show(
										"so by the induction hypothesis at the child",
										By(next, ih.At(x, far)))
								})
						})
				})
		})
		return ctx.Theorem(headline, func(
			a *Argument,
			V *Expr[Set[Nat]],
			σ *Arrow[portDart, portDart],
			T *Arrow[Nat, Nat],
			B, r *Expr[Nat],
			portMap, rIn, totals, size, rootName, prefix Fact,
		) {
			name := a.TermAs[Fun[Nat, Nat]]("λv:num. «root»(T(v))")
			count := a.TermAs[Nat]("card(V)")
			numbers := a.TermAs[Set[Nat]]("{x:num | x < card(V)}")
			names := a.TermAs[Set[Nat]]("image(λv:num. «root»(T(v)), V)")
			finite := a.Have(
				"V is finite",
				"finite(V)",
				By(portMap, port_map.PortMapOnDef.At(V, σ)))
			taken := a.Have(
				"every number below card(V) names a vertex: the window of r holds them all",
				"∀x:num. x < card(V) ⇒ ∃y:num. y ∈ V ∧ «root»(T(y)) = x",
				Derive(func(b *Argument) {
					x := b.FixAs[Nat]("x")
					b.Show(
						"r is named 0 and its window is every number below card(V)",
						ByArith(
							b.Assume(),
							size,
							rootName,
							rIn,
							portMap,
							totals,
							prefix,
							At(window, V, σ, T, B, x, count, r)))
				}))
			covered := a.Have(
				"the names cover the numbers below card(V)",
				"{x:num | x < card(V)} ⊆ image(λv:num. «root»(T(v)), V)",
				BySets(taken))
			few := a.Have(
				"there are no more names than vertices",
				"card(image(λv:num. «root»(T(v)), V)) ≤ card({x:num | x < card(V)})",
				ByArith(cardinality.CardImageLe.At(name, V), finite, num_segment.CardBelowStrict.At(count)))
			onto := a.Have(
				"so the names are exactly the numbers below card(V)",
				"{x:num | x < card(V)} = image(λv:num. «root»(T(v)), V)",
				By(
					covered,
					few,
					finite,
					finite_set.FiniteImage.At(name, V),
					cardinality.CardSubsetLe.At(numbers, names)))
			distinct := a.Have(
				"as many names as vertices: distinct vertices have distinct names",
				"injective_on(V, λv:num. «root»(T(v)))",
				By(
					finite,
					onto,
					num_segment.CardBelowStrict.At(count),
					cardinality.ImageImpInjectiveGen.At(V, numbers, name)))
			a.Show(
				"the names are distinct, and each is a number below card(V)",
				BySets(distinct, onto))
		})
	}),
})}
