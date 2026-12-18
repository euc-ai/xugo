package certified_separator

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/iterate/nat/nat_sum"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/relations/equivalence"
	"github.com/euc-ai/xugo/library/proofs/relations/graph/port_map"
	"github.com/euc-ai/xugo/library/proofs/relations/graph/simple_graph"
	"github.com/euc-ai/xugo/library/proofs/relations/well_founded"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// TreeLabelsExist — on a four-port map with distinct names below M there is a
// labeling that passes the radius-one tree checks and records in its lowest
// digit the size of each vertex's component. Each component is rooted at its
// vertex of least name, the depth is the breadth-first distance from the root,
// the parent port is the first port one level up, and the total is the size
// of the subtree. A component has at most M vertices, so size, name, depth and
// total are at most M and the port is below 4: the five fields are digits in
// any base B with M < B and 4 ≤ B, and B = (M + 2)⁴ is the one whose alphabet
// B⁵ = (M + 2)²⁰ is the one LocalNames states. The ports of a vertex that pass the child test correspond
// one-to-one to its children, so the totals satisfy the test's recursion.
var TreeLabelsExist = treeLabelsExistThm{family.Add(registry.ProofEntry{
	Name: "TreeLabelsExist",
	Key:  "prop_333a43003992c4d0",
	Build: family.Sections(Statement{
		Binders: "∀M:num. ∀V:set(num). ∀σ:(prod(num, num) → prod(num, num)). ∀p:(num → num).",
		Hypotheses: []string{
			"0 < M",
			"port_map_on(V, σ)",
			"port_names(V, M, p)",
		},
		Conclusion: "∃z:(num → num). " +
			"    port_checks(V, σ, p, (M + 2) ^ 20, port_tree_test((M + 2) ^ 4), z) ∧ " +
			"    (∀u:num. " +
			"        u ∈ V ⇒ " +
			"        rem(z(u), (M + 2) ^ 4) = " +
			"        card({v:num | v ∈ V ∧ graph_reachable(V, port_simple(σ), u, v)}))",
		Abbrev: Abbrev{
			{Name: "root", Text: "λx:num. rem(div(x, B), B)"},
			{Name: "depth", Text: "λx:num. rem(div(div(x, B), B), B)"},
			{Name: "port", Text: "λx:num. rem(div(div(div(x, B), B), B), B)"},
			{Name: "total", Text: "λx:num. div(div(div(div(x, B), B), B), B)"},
			{Name: "far", Text: "λu i:num. fst(σ((u, i)))"},
			{Name: "comp", Text: "λu:num. {v:num | v ∈ V ∧ graph_reachable(V, port_simple(σ), u, v)}"},
			{
				Name: "good",
				Text: "λu i:num. " +
					"    p(«far»(u, i)) ≠ p(u) ∧ δ(«far»(u, i)) = δ(u) + 1 ∧ π(«far»(u, i)) = snd(σ((u, i)))",
			},
			{Name: "label", Text: "λu:num. " +
				"    COND(u ∈ V, c(u) + B * (ρ(u) + B * (δ(u) + B * (π(u) + B * s(u)))), 0)"},
			{Name: "children", Text: "λu:num. {w:num | w ∈ C ∧ w ≠ r ∧ f(w) = u}"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		// Fields below B satisfying the radius-one conditions pack into labels
		// that pass the checks with alphabet B⁵.
		fields := ctx.Lemma(Statement{
			Binders: "∀V:set(num). " +
				"∀σ:(prod(num, num) → prod(num, num)). " +
				"∀p:(num → num). " +
				"∀B:num. " +
				"∀c ρ δ π s:(num → num).",
			Hypotheses: []string{
				"∀w i:num. w ∈ V ∧ i < 4 ⇒ «far»(w, i) ∈ V",
				"∀u:num. u ∈ V ⇒ c(u) < B ∧ ρ(u) < B ∧ δ(u) < B ∧ π(u) < B ∧ s(u) < B",
				"∀u:num. u ∈ V ⇒ ρ(u) ≤ p(u)",
				"∀u:num. u ∈ V ⇒ (δ(u) = 0 ⇔ p(u) = ρ(u))",
				"∀u i:num. " +
					"    u ∈ V ∧ i < 4 ∧ p(«far»(u, i)) ≠ p(u) ⇒ " +
					"    ρ(«far»(u, i)) = ρ(u) ∧ c(«far»(u, i)) = c(u) ∧ δ(u) ≤ δ(«far»(u, i)) + 1",
				"∀u:num. " +
					"    u ∈ V ⇒ " +
					"    (δ(u) = 0 ⇒ π(u) = 0) ∧ " +
					"    (0 < δ(u) ⇒ " +
					"        π(u) < 4 ∧ " +
					"        p(«far»(u, π(u))) ≠ p(u) ∧ " +
					"        δ(«far»(u, π(u))) + 1 = δ(u) ∧ " +
					"        (∀i:num. i < π(u) ∧ p(«far»(u, i)) ≠ p(u) ⇒ δ(«far»(u, i)) + 1 ≠ δ(u)))",
				"∀u:num. u ∈ V ∧ δ(u) = 0 ⇒ c(u) = s(u)",
				"∀u:num. u ∈ V ⇒ s(u) = 1 + sum({i:num | i < 4}, λi:num. COND(«good»(u, i), s(«far»(u, i)), 0))",
			},
			Conclusion: "port_checks(V, σ, p, B ^ 5, port_tree_test(B), «label») ∧ " +
				"(∀u:num. u ∈ V ⇒ rem(«label»(u), B) = c(u))",
		}, func(
			a *Argument,
			V *Expr[Set[Nat]],
			σ *Arrow[Prod[Nat, Nat], Prod[Nat, Nat]],
			p *Arrow[Nat, Nat],
			B *Expr[Nat],
			c, ρ, δ, π, s *Arrow[Nat, Nat],
			nbr, digits, rootBelow, rootDepth, across, parent, rootTotal, total Fact,
		) {
			readBack := a.Have(
				"each label reads back as its five fields",
				Statement{
					Binders: "∀w:num.",
					Hypotheses: []string{
						"w ∈ V",
					},
					Conclusion: "rem(«label»(w), B) = c(w) ∧ " +
						"«root»(«label»(w)) = ρ(w) ∧ " +
						"«depth»(«label»(w)) = δ(w) ∧ " +
						"«port»(«label»(w)) = π(w) ∧ " +
						"«total»(«label»(w)) = s(w)",
				},
				Derive(func(b *Argument) {
					w := b.FixAs[Nat]("w")
					wIn := b.Assume()
					b.Show(
						"the four lower fields are digits",
						By(
							wIn,
							digits.At(w),
							TreeLabelFields.At(B, c.Apply(w), ρ.Apply(w), δ.Apply(w), π.Apply(w), s.Apply(w))))
				}))
			bounded := a.Have(
				"each label is below B⁵",
				"∀w:num. w ∈ V ⇒ «label»(w) < B ^ 5",
				Derive(func(b *Argument) {
					w := b.FixAs[Nat]("w")
					wIn := b.Assume()
					b.Show(
						"its five fields are digits",
						By(
							wIn,
							digits.At(w),
							TreeLabelBound.At(B, c.Apply(w), ρ.Apply(w), δ.Apply(w), π.Apply(w), s.Apply(w))))
				}))
			passes := a.Have(
				"each vertex passes the tree test",
				Statement{
					Binders: "∀u:num.",
					Hypotheses: []string{
						"u ∈ V",
					},
					Conclusion: "port_tree_test(B, " +
						"    p(u), " +
						"    «label»(u), " +
						"    λi:num. snd(σ((u, i))), " +
						"    λi:num. p(«far»(u, i)), " +
						"    λi:num. «label»(«far»(u, i)))",
				},
				Derive(func(b *Argument) {
					u := b.FixAs[Nat]("u")
					uIn := b.Assume()
					pointwise := b.Have(
						"each port contributes its child's total under the labels as under the fields",
						Statement{
							Binders: "∀i:num.",
							Hypotheses: []string{
								"i < 4",
							},
							Conclusion: "COND(p(«far»(u, i)) ≠ p(u) ∧ " +
								"    «depth»(«label»(«far»(u, i))) = δ(u) + 1 ∧ " +
								"    «port»(«label»(«far»(u, i))) = snd(σ((u, i))), " +
								"    «total»(«label»(«far»(u, i))), " +
								"    0) = " +
								"COND(«good»(u, i), s(«far»(u, i)), 0)",
						},
						Derive(func(c *Argument) {
							i := c.FixAs[Nat]("i")
							below := c.Assume()
							c.Show(
								"the vertex behind port i lies in V",
								By(below, uIn, nbr.At(u, i), readBack.At(c.TermAs[Nat]("«far»(u, i)"))))
						}))
					children := b.Have(
						"so the children's totals agree",
						"sum({i:num | i < 4}, "+
							"    λi:num. "+
							"        COND(p(«far»(u, i)) ≠ p(u) ∧ "+
							"            «depth»(«label»(«far»(u, i))) = δ(u) + 1 ∧ "+
							"            «port»(«label»(«far»(u, i))) = snd(σ((u, i))), "+
							"            «total»(«label»(«far»(u, i))), "+
							"            0)) = "+
							"sum({i:num | i < 4}, λi:num. COND(«good»(u, i), s(«far»(u, i)), 0))",
						By(pointwise, nat_sum.Congruence))
					edges := b.Have(
						"across a real edge the labels agree in root and size, and the depth drops by at most one",
						Statement{
							Binders: "∀i:num.",
							Hypotheses: []string{
								"i < 4",
								"p(«far»(u, i)) ≠ p(u)",
							},
							Conclusion: "«root»(«label»(«far»(u, i))) = ρ(u) ∧ " +
								"rem(«label»(«far»(u, i)), B) = c(u) ∧ " +
								"δ(u) ≤ «depth»(«label»(«far»(u, i))) + 1",
						},
						Derive(func(c *Argument) {
							i := c.FixAs[Nat]("i")
							edge := c.Assume()
							c.Show(
								"read the fields behind port i",
								By(uIn, edge, nbr.At(u, i), readBack.At(c.TermAs[Nat]("«far»(u, i)")), across.At(u, i)))
						}))
					up := b.Have(
						"below the root the parent port is the first port one level up",
						Statement{
							Hypotheses: []string{
								"0 < δ(u)",
							},
							Conclusion: "π(u) < 4 ∧ " +
								"p(«far»(u, π(u))) ≠ p(u) ∧ " +
								"«depth»(«label»(«far»(u, π(u)))) + 1 = δ(u) ∧ " +
								"(∀i:num. i < π(u) ∧ p(«far»(u, i)) ≠ p(u) ⇒ «depth»(«label»(«far»(u, i))) + 1 ≠ δ(u))",
						},
						Derive(func(c *Argument) {
							deep := c.Assume()
							c.Show(
								"read the fields behind the ports",
								By(deep, uIn, parent.At(u), nbr, readBack, nat_order.LessThanTrans))
						}))
					b.Show(
						"the checks at u are the conditions on the fields",
						Simp(Fwd(PortTreeTestDef)),
						By(
							uIn,
							rootBelow.At(u),
							rootDepth.At(u),
							parent.At(u),
							rootTotal.At(u),
							total.At(u),
							digits.At(u),
							TreeLabelFields.At(B, c.Apply(u), ρ.Apply(u), δ.Apply(u), π.Apply(u), s.Apply(u)),
							edges,
							up,
							children))
				}))
			a.Show(
				"the labels pass the checks and record the sizes",
				By(
					bounded,
					passes,
					readBack,
					PortTreeChecks.At(V, σ, p, a.TermAs[Nat]("B ^ 5"), B, a.TermAs[Fun[Nat, Nat]]("«label»"))))
		})
		// The parent port: the first port one level up below the root, 0 at it.
		ports := ctx.Lemma(Statement{
			Binders: "∀V:set(num). ∀σ:(prod(num, num) → prod(num, num)). ∀p δ:(num → num).",
			Hypotheses: []string{
				"∀u:num. u ∈ V ∧ 0 < δ(u) ⇒ ∃i:num. i < 4 ∧ p(«far»(u, i)) ≠ p(u) ∧ δ(«far»(u, i)) + 1 = δ(u)",
			},
			Conclusion: "∃π:(num → num). ∀u:num. " +
				"    u ∈ V ⇒ " +
				"    (δ(u) = 0 ⇒ π(u) = 0) ∧ " +
				"    (0 < δ(u) ⇒ " +
				"        π(u) < 4 ∧ " +
				"        p(«far»(u, π(u))) ≠ p(u) ∧ " +
				"        δ(«far»(u, π(u))) + 1 = δ(u) ∧ " +
				"        (∀i:num. i < π(u) ∧ p(«far»(u, i)) ≠ p(u) ⇒ δ(«far»(u, i)) + 1 ≠ δ(u)))",
		}, func(
			a *Argument,
			V *Expr[Set[Nat]],
			σ *Arrow[Prod[Nat, Nat], Prod[Nat, Nat]],
			p, δ *Arrow[Nat, Nat],
			upward Fact,
		) {
			first := a.Have(
				"each vertex has a first port one level up, or is a root",
				Statement{
					Binders: "∀u:num.",
					Hypotheses: []string{
						"u ∈ V",
					},
					Conclusion: "∃j:num. " +
						"    (δ(u) = 0 ⇒ j = 0) ∧ " +
						"    (0 < δ(u) ⇒ " +
						"        j < 4 ∧ " +
						"        p(«far»(u, j)) ≠ p(u) ∧ " +
						"        δ(«far»(u, j)) + 1 = δ(u) ∧ " +
						"        (∀i:num. i < j ∧ p(«far»(u, i)) ≠ p(u) ⇒ δ(«far»(u, i)) + 1 ≠ δ(u)))",
				},
				Derive(func(b *Argument) {
					u := b.FixAs[Nat]("u")
					uIn := b.Assume()
					b.Cases(b.Term("δ(u) = 0"))
					b.When(
						"u is a root, where the port is 0",
						func(c *Argument, top Fact) {
							c.Take(c.TermAs[Nat]("0"))
							c.Show(
								"nothing else is asked",
								ByArith(top))
						})
					b.Otherwise(
						"u lies below the root",
						func(c *Argument, below Fact) {
							some := c.Have(
								"some port of u leads one level up",
								"∃i:num. i < 4 ∧ p(«far»(u, i)) ≠ p(u) ∧ δ(«far»(u, i)) + 1 = δ(u)",
								ByArith(below, uIn, upward.At(u)))
							j, firstPort := c.Unpack(
								c.Have(
									"take the first such port",
									"∃j:num. "+
										"    (j < 4 ∧ p(«far»(u, j)) ≠ p(u) ∧ δ(«far»(u, j)) + 1 = δ(u)) ∧ "+
										"    (∀m:num. m < j ⇒ ¬(m < 4 ∧ p(«far»(u, m)) ≠ p(u) ∧ δ(«far»(u, m)) + 1 = δ(u)))",
									By(
										some,
										nat_order.WellOrdering.At(
											c.TermAs[Set[Nat]]("λj:num. j < 4 ∧ p(«far»(u, j)) ≠ p(u) ∧ δ(«far»(u, j)) + 1 = δ(u)")))),
								"j")
							c.Take(j)
							c.Show(
								"every earlier port is below 4",
								By(below, firstPort, nat_order.LessThanTrans))
						})
				}))
			a.Show(
				"choose the port at every vertex",
				By(first))
		})
		// A finite tree rooted at depth 0 carries subtree totals, and a vertex's
		// depth plus its total is at most the size of the tree.
		tree := ctx.Lemma(Statement{
			Binders: "∀C:set(num). ∀r:num. ∀f D:(num → num).",
			Hypotheses: []string{
				"finite(C)",
				"r ∈ C",
				"D(r) = 0",
				"∀w:num. w ∈ C ∧ w ≠ r ⇒ f(w) ∈ C ∧ D(f(w)) + 1 = D(w)",
			},
			Conclusion: "∃s:(num → num). " +
				"    (∀u:num. u ∈ C ⇒ s(u) = 1 + sum(«children»(u), s)) ∧ " +
				"    s(r) = card(C) ∧ " +
				"    (∀u:num. u ∈ C ⇒ D(u) + s(u) ≤ card(C))",
		}, func(
			a *Argument,
			C *Expr[Set[Nat]],
			r *Expr[Nat],
			f, D *Arrow[Nat, Nat],
			finite, rIn, rootLevel, parent Fact,
		) {
			s, totals := a.ObtainAs[Fun[Nat, Nat]](
				"take subtree totals",
				"∃s:(num → num). "+
					"    (∀u:num. u ∈ C ⇒ s(u) = 1 + sum(«children»(u), s)) ∧ "+
					"    s(r) = card(C) ∧ "+
					"    (∀u:num. u ∈ C ⇒ s(u) ≤ card(C))",
				By(finite, rIn, parent, simple_graph.SubtreeTotals.At(C, r, f, D)))
			parts := a.Conjuncts(
				totals,
				"each total is one more than its children's",
				"the root's total is the size",
				"no total exceeds the size")
			recursion, rootTotal := parts[0], parts[1]
			belowParent := a.Have(
				"a total is below its parent's",
				"∀w:num. w ∈ C ∧ w ≠ r ⇒ s(w) < s(f(w))",
				Derive(func(b *Argument) {
					w := b.FixAs[Nat]("w")
					nonRoot := b.Assume()
					siblings := b.Have(
						"the children of f(w) form a finite set",
						"finite(«children»(f(w)))",
						By(finite, finite_set.FiniteRestrict.At(C, b.TermAs[Set[Nat]]("λx:num. x ≠ r ∧ f(x) = f(w)"))))
					b.Show(
						"s(w) is a term of the sum in s(f(w))",
						ByArith(
							siblings,
							recursion.At(f.Apply(w)),
							parent.At(w),
							nonRoot,
							nat_sum.TermLeSum.At(s, b.TermAs[Set[Nat]]("«children»(f(w))"), w)))
				}))
			rootsHold := a.Have(
				"at the root, of depth 0, the total is the root's",
				"∀w:num. w ∈ C ∧ w = r ⇒ D(w) + s(w) ≤ s(r)",
				Derive(func(b *Argument) {
					b.FixAs[Nat]("w")
					b.Show(
						"w is r",
						ByArith(b.Assume(), rootLevel))
				}))
			passesDown := a.Have(
				"a child is one level deeper than its parent and at least one less in total",
				"∀w:num. w ∈ C ∧ w ≠ r ∧ D(f(w)) + s(f(w)) ≤ s(r) ⇒ D(w) + s(w) ≤ s(r)",
				Derive(func(b *Argument) {
					w := b.FixAs[Nat]("w")
					child := b.Assume()
					b.Show(
						"add the level and subtract the total",
						ByArith(child, parent.At(w), belowParent.At(w)))
				}))
			byDepth := a.Have(
				"by induction along the parent pointers, depth and total together stay within the root's total",
				"∀w:num. w ∈ C ⇒ D(w) + s(w) ≤ s(r)",
				By(
					parent,
					rootsHold,
					passesDown,
					At(
						well_founded.ParentInduction,
						C,
						a.TermAs[Set[Nat]]("λw:num. w = r"),
						f,
						D,
						a.TermAs[Set[Nat]]("λw:num. D(w) + s(w) ≤ s(r)"))))
			a.Take(s)
			a.Show(
				"the totals satisfy all three",
				By(recursion, rootTotal, byDepth))
		})
		// The ports of u that pass the child test correspond one-to-one to the
		// vertices that name u as their parent.
		children := ctx.Lemma(Statement{
			Binders: "∀V:set(num). " +
				"∀σ:(prod(num, num) → prod(num, num)). " +
				"∀p δ π s:(num → num). " +
				"∀C:set(num). " +
				"∀r u:num.",
			Hypotheses: []string{
				"port_map_on(V, σ)",
				"C ⊆ V",
				"r ∈ C",
				"δ(r) = 0",
				"∀w i:num. w ∈ C ∧ i < 4 ∧ p(«far»(w, i)) ≠ p(w) ⇒ «far»(w, i) ∈ C",
				"∀w:num. w ∈ C ∧ w ≠ r ⇒ π(w) < 4 ∧ p(«far»(w, π(w))) ≠ p(w) ∧ δ(«far»(w, π(w))) + 1 = δ(w)",
				"u ∈ C",
			},
			Conclusion: "sum({i:num | i < 4}, λi:num. COND(«good»(u, i), s(«far»(u, i)), 0)) = " +
				"sum({w:num | w ∈ C ∧ w ≠ r ∧ «far»(w, π(w)) = u}, s)",
		}, func(
			a *Argument,
			V *Expr[Set[Nat]],
			σ *Arrow[Prod[Nat, Nat], Prod[Nat, Nat]],
			p, δ, π, s *Arrow[Nat, Nat],
			C *Expr[Set[Nat]],
			r, u *Expr[Nat],
			mapOn, inside, rIn, rootLevel, closed, parent, uIn Fact,
		) {
			uV := a.Have(
				"u lies in V",
				"u ∈ V",
				BySets(uIn, inside))
			chosen := a.TermAs[Set[Nat]]("{i:num | i < 4 ∧ «good»(u, i)}")
			across := a.TermAs[Fun[Nat, Nat]]("λi:num. «far»(u, i)")
			restricted := a.Have(
				"the sum runs over the ports that pass the child test",
				"sum({i:num | i < 4}, λi:num. COND(«good»(u, i), s(«far»(u, i)), 0)) = "+
					"sum({i:num | i < 4 ∧ «good»(u, i)}, λi:num. s(«far»(u, i)))",
				By(nat_sum.Restrict.At(
					a.TermAs[Set[Nat]]("{i:num | i < 4}"),
					a.TermAs[Set[Nat]]("λi:num. «good»(u, i)"),
					a.TermAs[Fun[Nat, Nat]]("λi:num. s(«far»(u, i))"))))
			distinct := a.Have(
				"distinct such ports lead to distinct vertices",
				"injective_on({i:num | i < 4 ∧ «good»(u, i)}, λi:num. «far»(u, i))",
				Simp(Fwd(functions.InjectiveOnDef)),
				Derive(func(b *Argument) {
					i := b.FixAs[Nat]("i")
					j := b.FixAs[Nat]("j")
					same := b.Assume()
					b.Show(
						"both are the reverse port of the vertex they lead to",
						BySets(
							same,
							mapOn,
							uV,
							port_map.PortMapDart.At(V, σ, u, i),
							port_map.PortMapDart.At(V, σ, u, j),
							pairs.PairEta.At(b.TermAs[Prod[Nat, Nat]]("σ((u, i))")),
							pairs.PairEta.At(b.TermAs[Prod[Nat, Nat]]("σ((u, j))")),
							pairs.PairEq))
				}))
			image := a.Have(
				"the vertices behind those ports are the children of u",
				"image(λi:num. «far»(u, i), {i:num | i < 4 ∧ «good»(u, i)}) = "+
					"{w:num | w ∈ C ∧ w ≠ r ∧ «far»(w, π(w)) = u}",
				Simp(Fwd(set_basic.Extension)),
				Derive(func(b *Argument) {
					x := b.FixAs[Nat]("x")
					b.Iff()
					b.Forward(
						"the vertex behind a passing port names u as its parent",
						func(c *Argument, behind Fact) {
							i, port := c.UnpackAs[Nat](
								c.Have(
									"x lies behind a passing port i",
									"∃i:num. x = «far»(u, i) ∧ i < 4 ∧ «good»(u, i)",
									BySets(behind)),
								"i")
							child := c.Have(
								"x lies in C and is not r",
								"x ∈ C ∧ x ≠ r",
								ByArith(port, rootLevel, uIn, closed.At(u, i)))
							c.Show(
								"and σ sends its parent port back to u",
								BySets(
									port,
									child,
									mapOn,
									uV,
									port_map.PortMapDart.At(V, σ, u, i),
									pairs.PairEta.At(c.TermAs[Prod[Nat, Nat]]("σ((u, i))")),
									pairs.Fst))
						})
					b.Backward(
						"a child of u lies behind the port σ pairs with its parent port",
						func(c *Argument, child Fact) {
							up := c.Have(
								"x lies in V and its parent port leads one level up to u",
								"x ∈ V ∧ π(x) < 4 ∧ p(u) ≠ p(x) ∧ δ(u) + 1 = δ(x) ∧ «far»(x, π(x)) = u",
								BySets(child, inside, parent.At(x)))
							reverse := c.Have(
								"the port σ pairs with it is a passing port of u leading to x",
								"x = «far»(u, snd(σ((x, π(x))))) ∧ snd(σ((x, π(x)))) < 4 ∧ «good»(u, snd(σ((x, π(x)))))",
								By(
									mapOn,
									up,
									port_map.PortMapDart.At(V, σ, x, c.TermAs[Nat]("π(x)")),
									pairs.PairEta.At(c.TermAs[Prod[Nat, Nat]]("σ((x, π(x)))")),
									pairs.Fst,
									pairs.Snd))
							c.Show(
								"so x is in the image",
								BySets(reverse))
						})
				}))
			a.Show(
				"sum over the children instead",
				By(restricted, distinct, image, nat_sum.Image.At(chosen, across, s), functions.ComposeApply))
		})
		return ctx.Theorem(headline, func(
			a *Argument,
			M *Expr[Nat],
			V *Expr[Set[Nat]],
			σ *Arrow[Prod[Nat, Nat], Prod[Nat, Nat]],
			p *Arrow[Nat, Nat],
			positive, mapOn, named Fact,
		) {
			names := a.Conjuncts(
				a.Unfolded(named, PortNamesDef),
				"p is one-to-one on V",
				"every name is below M")
			oneToOne, small := names[0], names[1]
			finiteV := a.Conjuncts(
				a.Unfolded(mapOn, port_map.PortMapOnDef),
				"V is finite",
				"σ fixes what is not a dart",
				"σ is an involution of the darts")[0]
			graph := a.TermAs[Fun2[Nat, Nat, Bool]]("port_simple(σ)")
			symmetric := a.Have(
				"the simple graph of the ports is symmetric",
				"symmetric_on(V, port_simple(σ))",
				By(mapOn, port_map.PortSimpleSymmetric))
			symmetry := a.Unfolded(symmetric, equivalence.SymmetricOnDef)
			components := a.Have(
				"the component of a vertex of V is the set of vertices it reaches",
				"∀u:num. u ∈ V ⇒ graph_component(V, port_simple(σ), u) = «comp»(u)",
				Derive(func(b *Argument) {
					u := b.FixAs[Nat]("u")
					uIn := b.Assume()
					b.Show(
						"a vertex lies in it exactly when u reaches it",
						BySets(uIn, At(simple_graph.InComponent, V, graph, u)))
				}))
			nbr := a.Have(
				"the vertex behind a port of a vertex of V lies in V",
				"∀w i:num. w ∈ V ∧ i < 4 ⇒ «far»(w, i) ∈ V",
				By(mapOn, port_map.PortMapDart))
			edges := a.Have(
				"a port to a differently named vertex is an edge both ways, inside one component",
				Statement{
					Binders: "∀u i:num.",
					Hypotheses: []string{
						"u ∈ V",
						"i < 4",
						"p(«far»(u, i)) ≠ p(u)",
					},
					Conclusion: "port_simple(σ, u, «far»(u, i)) ∧ " +
						"port_simple(σ, «far»(u, i), u) ∧ " +
						"«far»(u, i) ∈ «comp»(u) ∧ " +
						"«comp»(«far»(u, i)) = «comp»(u)",
				},
				Derive(func(b *Argument) {
					u := b.FixAs[Nat]("u")
					i := b.FixAs[Nat]("i")
					edge := b.Assume()
					w := b.TermAs[Nat]("«far»(u, i)")
					forward := b.Have(
						"the vertex behind port i is a neighbour of u",
						"«far»(u, i) ∈ V ∧ port_simple(σ, u, «far»(u, i))",
						By(edge, nbr.At(u, i), port_map.PortSimpleDef, port_map.PortStepDef))
					b.Show(
						"so it lies in u's component and has it",
						BySets(
							edge,
							forward,
							symmetric,
							equivalence.SymmetricOnDef,
							simple_graph.AdjacentReachable.At(V, graph, u, w),
							simple_graph.ReachableComponent.At(V, graph, u, w),
							components.At(u),
							components.At(w)))
				}))
			subset := a.Have(
				"the names lie below M",
				"image(p, V) ⊆ {j:num | j < M}",
				BySets(small))
			sizeV := a.Have(
				"V has at most M vertices, its names being distinct",
				"card(V) ≤ M",
				ByArith(
					finiteV,
					oneToOne,
					subset,
					num_segment.FiniteBelowStrict.At(M),
					num_segment.CardBelowStrict.At(M),
					cardinality.CardImageInj.At(p, V),
					cardinality.CardSubset.At(
						a.TermAs[Set[Nat]]("image(p, V)"), a.TermAs[Set[Nat]]("{j:num | j < M}"))))
			compSize := a.Have(
				"each component is finite with at most M vertices",
				"∀u:num. «comp»(u) ⊆ V ∧ finite(«comp»(u)) ∧ card(«comp»(u)) ≤ M",
				Derive(func(b *Argument) {
					b.FixAs[Nat]("u")
					within := b.Have(
						"a component lies in V",
						"«comp»(u) ⊆ V",
						BySets())
					b.Show(
						"a part of a finite set is no larger",
						ByArith(
							within,
							sizeV,
							finiteV,
							finite_set.FiniteRestrict.At(
								V, b.TermAs[Set[Nat]]("λv:num. graph_reachable(V, port_simple(σ), u, v)")),
							cardinality.CardSubset.At(b.TermAs[Set[Nat]]("«comp»(u)"), V)))
				}))
			r, rooting := a.ObtainAs[Fun[Nat, Nat]](
				"root each component at its vertex of least name",
				"∃r:(num → num). ∀u:num. "+
					"    u ∈ V ⇒ "+
					"    r(u) ∈ graph_component(V, port_simple(σ), u) ∧ "+
					"    (∀x:num. x ∈ graph_component(V, port_simple(σ), u) ⇒ p(r(u)) ≤ p(x)) ∧ "+
					"    (∀w:num. w ∈ graph_component(V, port_simple(σ), u) ⇒ r(w) = r(u))",
				By(symmetric, oneToOne, simple_graph.ComponentLeastRoot.At(V, graph, p)))
			roots := a.Have(
				"so the root of u is the least-named vertex u reaches, and the root of each of them",
				Statement{
					Binders:    "∀u:num.",
					Hypotheses: []string{"u ∈ V"},
					Conclusion: "r(u) ∈ «comp»(u) ∧ " +
						"(∀x:num. x ∈ «comp»(u) ⇒ p(r(u)) ≤ p(x)) ∧ " +
						"(∀w:num. w ∈ «comp»(u) ⇒ r(w) = r(u))",
				},
				Derive(func(b *Argument) {
					u := b.FixAs[Nat]("u")
					uIn := b.Assume()
					b.Show(
						"the component of u is the set of vertices u reaches",
						By(uIn, rooting.At(u), components.At(u)))
				}))
			rooted := a.Have(
				"a vertex shares its root's component, and the root is its own root",
				"∀u:num. u ∈ V ⇒ r(u) ∈ V ∧ u ∈ «comp»(r(u)) ∧ «comp»(r(u)) = «comp»(u) ∧ r(r(u)) = r(u)",
				Derive(func(b *Argument) {
					u := b.FixAs[Nat]("u")
					uIn := b.Assume()
					root := b.TermAs[Nat]("r(u)")
					b.Show(
						"r(u) is reached from u",
						BySets(
							uIn,
							symmetric,
							roots.At(u),
							simple_graph.ReachableComponent.At(V, graph, u, root),
							components.At(u),
							components.At(root)))
				}))
			δ, depths := a.ObtainAs[Fun[Nat, Nat]](
				"measure the depth from the root",
				"∃δ:(num → num). "+
					"    (∀u:num. u ∈ V ⇒ (δ(u) = 0 ⇔ r(u) = u)) ∧ "+
					"    (∀u w:num. "+
					"        w ∈ V ∧ u ∈ graph_component(V, port_simple(σ), w) ∧ port_simple(σ, w, u) ⇒ "+
					"        δ(u) ≤ δ(w) + 1) ∧ "+
					"    (∀u:num. "+
					"        u ∈ V ∧ 0 < δ(u) ⇒ "+
					"        ∃w:num. "+
					"            w ∈ graph_component(V, port_simple(σ), u) ∧ port_simple(σ, w, u) ∧ δ(w) + 1 = δ(u))",
				By(symmetric, rooting, simple_graph.RootedDepth.At(V, graph, r)))
			level := a.Conjuncts(
				depths,
				"depth 0 marks the root",
				"an edge raises the depth by at most one",
				"below the root a neighbour is one level up")
			levelEdge := a.Have(
				"an edge into a vertex of the component raises the depth by at most one",
				"∀u w:num. w ∈ V ∧ u ∈ «comp»(w) ∧ port_simple(σ, w, u) ⇒ δ(u) ≤ δ(w) + 1",
				Derive(func(b *Argument) {
					u := b.FixAs[Nat]("u")
					w := b.FixAs[Nat]("w")
					edge := b.Assume()
					b.Show(
						"the component of w is the set of vertices w reaches",
						By(edge, components.At(w), level[1].At(u, w)))
				}))
			levelUp := a.Have(
				"below the root a neighbour in the component is one level up",
				"∀u:num. u ∈ V ∧ 0 < δ(u) ⇒ ∃w:num. w ∈ «comp»(u) ∧ port_simple(σ, w, u) ∧ δ(w) + 1 = δ(u)",
				Derive(func(b *Argument) {
					u := b.FixAs[Nat]("u")
					deep := b.Assume()
					b.Show(
						"the component of u is the set of vertices u reaches",
						BySets(deep, components.At(u), level[2].At(u)))
				}))
			upward := a.Have(
				"below the root some port leads one level up",
				"∀u:num. u ∈ V ∧ 0 < δ(u) ⇒ ∃i:num. i < 4 ∧ p(«far»(u, i)) ≠ p(u) ∧ δ(«far»(u, i)) + 1 = δ(u)",
				Derive(func(b *Argument) {
					u := b.FixAs[Nat]("u")
					deep := b.Assume()
					w, up := b.Unpack(GroupPremises(deep, levelUp.At(u)), "w")
					back := b.Have(
						"the edge from w to u leads back from u to w",
						"w ∈ V ∧ port_simple(σ, u, w)",
						BySets(deep, up, symmetry.At(w, u)))
					i, port := b.Unpack(
						b.Have(
							"w lies behind a port of u",
							"∃i:num. i < 4 ∧ «far»(u, i) = w ∧ w ≠ u",
							By(Normalized, back, port_map.PortSimpleDef, port_map.PortStepDef)),
						"i")
					b.Take(i)
					b.Show(
						"its name differs from u's, names being one-to-one",
						BySets(deep, up, port, oneToOne, functions.InjectiveOnDef))
				}))
			π, parents := a.ObtainAs[Fun[Nat, Nat]](
				"name as parent the first port one level up",
				"∃π:(num → num). ∀u:num. "+
					"    u ∈ V ⇒ "+
					"    (δ(u) = 0 ⇒ π(u) = 0) ∧ "+
					"    (0 < δ(u) ⇒ "+
					"        π(u) < 4 ∧ "+
					"        p(«far»(u, π(u))) ≠ p(u) ∧ "+
					"        δ(«far»(u, π(u))) + 1 = δ(u) ∧ "+
					"        (∀i:num. i < π(u) ∧ p(«far»(u, i)) ≠ p(u) ⇒ δ(«far»(u, i)) + 1 ≠ δ(u)))",
				By(upward, At(ports, V, σ, p, δ)))
			closed := a.Have(
				"a real edge from a vertex of a component stays in the component",
				"∀x w i:num. w ∈ «comp»(x) ∧ i < 4 ∧ p(«far»(w, i)) ≠ p(w) ⇒ «far»(w, i) ∈ «comp»(x)",
				Derive(func(b *Argument) {
					b.FixAs[Nat]("x")
					w := b.FixAs[Nat]("w")
					i := b.FixAs[Nat]("i")
					edge := b.Assume()
					b.Show(
						"walk on from w",
						BySets(edge, edges.At(w, i), simple_graph.ReachableTransitive))
				}))
			below := a.Have(
				"a vertex of a component other than its root names a parent in it one level up",
				"∀x:num. "+
					"    x ∈ V ∧ r(x) = x ⇒ "+
					"    ∀w:num. "+
					"        w ∈ «comp»(x) ∧ w ≠ x ⇒ "+
					"        π(w) < 4 ∧ "+
					"        p(«far»(w, π(w))) ≠ p(w) ∧ "+
					"        δ(«far»(w, π(w))) + 1 = δ(w) ∧ "+
					"        «far»(w, π(w)) ∈ «comp»(x)",
				Derive(func(b *Argument) {
					x := b.FixAs[Nat]("x")
					root := b.Assume()
					w := b.FixAs[Nat]("w")
					h := b.Assume()
					member := b.Have(
						"w lies in V with root x",
						"w ∈ V ∧ r(w) = x",
						BySets(root, h, roots.At(x)))
					deep := b.Have(
						"w lies below its root",
						"0 < δ(w)",
						ByArith(h, member, level[0].At(w)))
					up := b.Have(
						"so it names its parent port",
						"π(w) < 4 ∧ p(«far»(w, π(w))) ≠ p(w) ∧ δ(«far»(w, π(w))) + 1 = δ(w)",
						By(member, deep, parents.At(w)))
					b.Show(
						"whose vertex shares the component",
						By(h, up, closed.At(x, w, b.TermAs[Nat]("π(w)"))))
				}))
			perRoot := a.Have(
				"each root carries subtree totals on its component",
				Statement{
					Binders: "∀x:num.",
					Hypotheses: []string{
						"x ∈ V",
						"r(x) = x",
					},
					Conclusion: "∃s:(num → num). " +
						"    (∀u:num. " +
						"        u ∈ «comp»(x) ⇒ " +
						"        s(u) = 1 + sum({w:num | w ∈ «comp»(x) ∧ w ≠ x ∧ «far»(w, π(w)) = u}, s)) ∧ " +
						"    s(x) = card(«comp»(x)) ∧ " +
						"    (∀u:num. u ∈ «comp»(x) ⇒ δ(u) + s(u) ≤ card(«comp»(x)))",
				},
				Derive(func(b *Argument) {
					x := b.FixAs[Nat]("x")
					root := b.Assume()
					own := b.Have(
						"the root lies in its component at depth 0",
						"x ∈ «comp»(x) ∧ δ(x) = 0",
						BySets(root, rooted.At(x), level[0].At(x)))
					b.Show(
						"the component is a tree of parent ports",
						By(
							root,
							own,
							compSize.At(x),
							below.At(x),
							At(tree,
								b.TermAs[Set[Nat]]("«comp»(x)"),
								x,
								b.TermAs[Fun[Nat, Nat]]("λw:num. «far»(w, π(w))"),
								δ)))
				}))
			_, totals := a.ObtainAs[Fun2[Nat, Nat, Nat]](
				"choose the totals of each component",
				"∃T:(num → num → num). ∀x:num. "+
					"    x ∈ V ∧ r(x) = x ⇒ "+
					"    (∀u:num. "+
					"        u ∈ «comp»(x) ⇒ "+
					"        T(x, u) = 1 + sum({w:num | w ∈ «comp»(x) ∧ w ≠ x ∧ «far»(w, π(w)) = u}, T(x))) ∧ "+
					"    T(x, x) = card(«comp»(x)) ∧ "+
					"    (∀u:num. u ∈ «comp»(x) ⇒ δ(u) + T(x, u) ≤ card(«comp»(x)))",
				By(perRoot))
			// B = (M + 2)⁴ makes the alphabet B⁵ the (M + 2)²⁰ LocalNames states;
			// the fields need of B only that it exceeds M and is at least 4.
			B, BDef := a.LetAs[Nat]("B", "(M + 2) ^ 4")
			wide := a.Have(
				"B exceeds M and is at least 4",
				"M < B ∧ 4 ≤ B",
				ByArith(BDef))
			digits := a.Have(
				"every field is a digit",
				"∀u:num. u ∈ V ⇒ card(«comp»(u)) < B ∧ p(r(u)) < B ∧ δ(u) < B ∧ π(u) < B ∧ T(r(u), u) < B",
				Derive(func(b *Argument) {
					u := b.FixAs[Nat]("u")
					uIn := b.Assume()
					recursionAt := b.Have(
						"the total of u is one more than the totals of its children",
						"T(r(u), u) = 1 + sum({w:num | w ∈ «comp»(r(u)) ∧ w ≠ r(u) ∧ «far»(w, π(w)) = u}, T(r(u)))",
						BySets(uIn, rooted.At(u), totals.At(b.TermAs[Nat]("r(u)"))))
					b.Show(
						"each is at most M or below 4",
						ByArith(
							uIn,
							wide,
							compSize.At(u),
							small.At(b.TermAs[Nat]("r(u)")),
							rooted.At(u),
							totals.At(b.TermAs[Nat]("r(u)")),
							recursionAt,
							parents.At(u)))
				}))
			rootBelow := a.Have(
				"the root's name is at most u's",
				"∀u:num. u ∈ V ⇒ p(r(u)) ≤ p(u)",
				Derive(func(b *Argument) {
					u := b.FixAs[Nat]("u")
					uIn := b.Assume()
					b.Show(
						"u lies in its own component",
						BySets(uIn, roots.At(u), simple_graph.ReachableReflexive.At(V, graph, u)))
				}))
			rootDepth := a.Have(
				"u has depth 0 exactly when it bears its root's name",
				"∀u:num. u ∈ V ⇒ (δ(u) = 0 ⇔ p(u) = p(r(u)))",
				Derive(func(b *Argument) {
					u := b.FixAs[Nat]("u")
					uIn := b.Assume()
					b.Show(
						"names are one-to-one",
						By(uIn, level[0].At(u), rooted.At(u), oneToOne, functions.InjectiveOnDef))
				}))
			across := a.Have(
				"across a real edge the root and component agree and the depth drops by at most one",
				Statement{
					Binders: "∀u i:num.",
					Hypotheses: []string{
						"u ∈ V",
						"i < 4",
						"p(«far»(u, i)) ≠ p(u)",
					},
					Conclusion: "p(r(«far»(u, i))) = p(r(u)) ∧ " +
						"card(«comp»(«far»(u, i))) = card(«comp»(u)) ∧ " +
						"δ(u) ≤ δ(«far»(u, i)) + 1",
				},
				Derive(func(b *Argument) {
					u := b.FixAs[Nat]("u")
					i := b.FixAs[Nat]("i")
					edge := b.Assume()
					w := b.TermAs[Nat]("«far»(u, i)")
					link := b.Have(
						"the vertex behind the port has u's root and component, and u lies in it",
						"r(«far»(u, i)) = r(u) ∧ «comp»(«far»(u, i)) = «comp»(u) ∧ u ∈ «comp»(«far»(u, i))",
						BySets(edge, edges.At(u, i), roots.At(u), simple_graph.ReachableReflexive.At(V, graph, u)))
					b.Show(
						"the edge stays in the component",
						By(edge, link, edges.At(u, i), nbr.At(u, i), levelEdge.At(u, w)))
				}))
			rootTotal := a.Have(
				"a root's total is its component's size",
				"∀u:num. u ∈ V ∧ δ(u) = 0 ⇒ card(«comp»(u)) = T(r(u), u)",
				Derive(func(b *Argument) {
					u := b.FixAs[Nat]("u")
					h := b.Assume()
					b.Show(
						"u is its own root",
						By(h, level[0].At(u), rooted.At(u), totals.At(u)))
				}))
			total := a.Have(
				"a total is one more than the totals behind the ports that pass the child test",
				Statement{
					Binders: "∀u:num.",
					Hypotheses: []string{
						"u ∈ V",
					},
					Conclusion: "T(r(u), u) = " +
						"1 + sum({i:num | i < 4}, λi:num. COND(«good»(u, i), T(r(«far»(u, i)), «far»(u, i)), 0))",
				},
				Derive(func(b *Argument) {
					u := b.FixAs[Nat]("u")
					uIn := b.Assume()
					uRoot := b.TermAs[Nat]("r(u)")
					pointwise := b.Have(
						"a passing port leads into the component of the root",
						Statement{
							Binders: "∀i:num.",
							Hypotheses: []string{
								"i < 4",
							},
							Conclusion: "COND(«good»(u, i), T(r(«far»(u, i)), «far»(u, i)), 0) = " +
								"COND(«good»(u, i), T(r(u), «far»(u, i)), 0)",
						},
						Derive(func(c *Argument) {
							i := c.FixAs[Nat]("i")
							port := c.Assume()
							c.Show(
								"its vertex has the root of u",
								BySets(port, uIn, edges.At(u, i), roots.At(u)))
						}))
					sameRoot := b.Have(
						"so the root's totals are summed",
						"sum({i:num | i < 4}, λi:num. COND(«good»(u, i), T(r(«far»(u, i)), «far»(u, i)), 0)) = "+
							"sum({i:num | i < 4}, λi:num. COND(«good»(u, i), T(r(u), «far»(u, i)), 0))",
						By(pointwise, nat_sum.Congruence))
					rootOf := b.Have(
						"u's root is a root of V lying in u's component",
						"r(u) ∈ V ∧ r(r(u)) = r(u) ∧ r(u) ∈ «comp»(r(u)) ∧ u ∈ «comp»(r(u))",
						BySets(uIn, rooted.At(u), simple_graph.ReachableReflexive.At(V, graph, uRoot)))
					rootLevel := b.Have(
						"the root is at depth 0",
						"δ(r(u)) = 0",
						By(rootOf, level[0].At(uRoot)))
					counted := b.Have(
						"and they count the children of u",
						"sum({i:num | i < 4}, λi:num. COND(«good»(u, i), T(r(u), «far»(u, i)), 0)) = "+
							"sum({w:num | w ∈ «comp»(r(u)) ∧ w ≠ r(u) ∧ «far»(w, π(w)) = u}, T(r(u)))",
						By(
							mapOn,
							rootOf,
							rootLevel,
							compSize.At(uRoot),
							closed.At(uRoot),
							below.At(uRoot),
							At(children,
								V,
								σ,
								p,
								δ,
								π,
								b.TermAs[Fun[Nat, Nat]]("T(r(u))"),
								b.TermAs[Set[Nat]]("«comp»(r(u))"),
								uRoot,
								u)))
					recursion := b.Conjuncts(
						GroupPremises(rootOf, totals.At(uRoot)),
						"each total of the root's tree is one more than its children's",
						"the root's total is the size of its component",
						"depth and total together stay within the size")[0]
					b.Show(
						"by the recursion at the root's tree",
						By(rootOf, recursion.At(u), sameRoot, counted))
				}))
			// The five fields at each vertex: the size of its component, the name
			// of its root, its depth, its parent port and its subtree total.
			_, cDef := a.LetAs[Fun[Nat, Nat]]("c", "λu:num. card(«comp»(u))")
			_, ρDef := a.LetAs[Fun[Nat, Nat]]("ρ", "λu:num. p(r(u))")
			_, sDef := a.LetAs[Fun[Nat, Nat]]("s", "λu:num. T(r(u), u)")
			labels := a.Have(
				"the fields pack into passing labels",
				"port_checks(V, σ, p, B ^ 5, port_tree_test(B), «label») ∧ "+
					"(∀u:num. u ∈ V ⇒ rem(«label»(u), B) = c(u))",
				cDef.Rw(),
				ρDef.Rw(),
				sDef.Rw(),
				By(
					nbr,
					digits,
					rootBelow,
					rootDepth,
					across,
					parents,
					rootTotal,
					total,
					At(fields,
						V,
						σ,
						p,
						B,
						a.TermAs[Fun[Nat, Nat]]("λu:num. card(«comp»(u))"),
						a.TermAs[Fun[Nat, Nat]]("λu:num. p(r(u))"),
						δ,
						π,
						a.TermAs[Fun[Nat, Nat]]("λu:num. T(r(u), u)"))))
			a.Take(a.TermAs[Fun[Nat, Nat]]("«label»"))
			a.Show(
				"the lowest digit c(u) is the size of the component, and the alphabet is B⁵ = (M + 2)²⁰",
				By(
					labels,
					BDef,
					cDef,
					a.Have(
						"B⁵ is (M + 2)²⁰",
						"B ^ 5 = (M + 2) ^ 20",
						ByArith(BDef))))
		})
	}),
})}
