package port_tree_label

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/port_map"
	"github.com/euc-ai/xugo/library/proofs/graph/simple_graph"
	"github.com/euc-ai/xugo/library/proofs/iterate/monoidal"
	"github.com/euc-ai/xugo/library/proofs/iterate/nat/nat_sum"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_div_mod"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/relations/equivalence"
	"github.com/euc-ai/xugo/library/proofs/relations/well_founded"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// PortChildrenSum — in a port map whose vertices of C below r carry a parent
// port one level up, the totals behind the ports of u that pass the child test
// add up to the totals of the children of u: the sum restricted to the passing
// ports is a sum over their far ends, and σ, an involution of the darts, sends
// the passing ports of u one-to-one onto the vertices whose parent port leads
// back to u.
var PortChildrenSum = portChildrenSumThm{family.Add(registry.ProofEntry{
	Name: "PortChildrenSum",
	Key:  "prop_aa4e1fcd4692e2b4",
	Build: family.Theorem(Statement{
		Binders: "∀V:set(num). " +
			"∀σ:(prod(num, num) → prod(num, num)). " +
			"∀p δ π s:(num → num). " +
			"∀C:set(num). " +
			"∀r u:num.",
		Hypotheses: []string{
			"port_map_on(V, σ)",
			"C ⊆ V",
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
		mapOn, inside, rootLevel, closed, parent, uIn Fact,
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
	}),
})}

// PortNamesCard — a finite set of vertices with distinct names below M has at
// most M vertices: the names are as many as the vertices, and they lie among
// the M numbers below M.
var PortNamesCard = portNamesCardThm{family.Add(registry.ProofEntry{
	Name: "PortNamesCard",
	Key:  "prop_ee67b5f74bdfd4c3",
	Build: family.Theorem(Statement{
		Binders: "∀V:set(num). ∀M:num. ∀p:(num → num).",
		Hypotheses: []string{
			"finite(V)",
			"port_names(V, M, p)",
		},
		Conclusion: "card(V) ≤ M",
	}, func(a *Argument, V *Expr[Set[Nat]], M *Expr[Nat], p *Arrow[Nat, Nat], finite, named Fact) {
		names := a.Conjuncts(
			a.Unfolded(named, PortNamesDef),
			"p is one-to-one on V",
			"every name is below M")
		below := a.Have(
			"the names lie below M",
			"image(p, V) ⊆ {j:num | j < M}",
			BySets(names[1]))
		a.Show(
			"one-to-one, the names are as many as the vertices, and no more than the numbers below M",
			ByArith(
				finite,
				names[0],
				below,
				num_segment.FiniteBelowStrict.At(M),
				num_segment.CardBelowStrict.At(M),
				cardinality.CardImageInj.At(p, V),
				cardinality.CardSubset.At(
					a.TermAs[Set[Nat]]("image(p, V)"), a.TermAs[Set[Nat]]("{j:num | j < M}"))))
	}),
})}

// TreeLabelsExistAt — on a four-port map with distinct names below M, in every
// base B above M and at least 4, there is a labeling that passes the radius-one tree
// checks with alphabet B⁵ and records in its lowest digit the size of each
// vertex's component. Each component is rooted at its vertex of least name, the
// depth is the breadth-first distance from the root, the parent port is the
// first port one level up, and the total is the size of the subtree. A
// component has at most M vertices, so size, name, depth and total are at most
// M and the port is below 4: each field is a digit in base B. The ports of a
// vertex that pass the child test correspond one-to-one to its children, so the
// totals satisfy the test's recursion.
var TreeLabelsExistAt = treeLabelsExistAtThm{family.Add(registry.ProofEntry{
	Name: "TreeLabelsExistAt",
	Key:  "prop_a82f5618942fe7bb",
	Reading: "The spanning-tree labels of a port map with distinct names below M exist in " +
		"every base B > M with B ≥ 4, the lowest field reading the size of each vertex's component.",
	Build: family.Sections(Statement{
		Binders: "∀M B:num. ∀V:set(num). ∀σ:(prod(num, num) → prod(num, num)). ∀p:(num → num).",
		Hypotheses: []string{
			"port_map_on(V, σ)",
			"port_names(V, M, p)",
			"M < B ∧ 4 ≤ B",
		},
		Conclusion: "∃z:(num → num). " +
			"    port_checks(V, σ, p, B ^ 5, port_tree_test(B), z) ∧ " +
			"    (∀u:num. " +
			"        u ∈ V ⇒ rem(z(u), B) = card({v:num | v ∈ V ∧ graph_reachable(V, port_simple(σ), u, v)}))",
		Abbrev: Abbrev{
			{Name: "comp", Text: "λu:num. {v:num | v ∈ V ∧ graph_reachable(V, port_simple(σ), u, v)}"},
			{Name: "tree label", Text: "λu:num. " +
				"    COND(u ∈ V, c(u) + B * (ρ(u) + B * (δ(u) + B * (π(u) + B * s(u)))), 0)"},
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
			Conclusion: "port_checks(V, σ, p, B ^ 5, port_tree_test(B), «tree label») ∧ " +
				"(∀u:num. u ∈ V ⇒ rem(«tree label»(u), B) = c(u))",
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
					Conclusion: "rem(«tree label»(w), B) = c(w) ∧ " +
						"«root»(«tree label»(w)) = ρ(w) ∧ " +
						"«depth»(«tree label»(w)) = δ(w) ∧ " +
						"«port»(«tree label»(w)) = π(w) ∧ " +
						"«total»(«tree label»(w)) = s(w)",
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
				"∀w:num. w ∈ V ⇒ «tree label»(w) < B ^ 5",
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
						"    «tree label»(u), " +
						"    λi:num. snd(σ((u, i))), " +
						"    λi:num. p(«far»(u, i)), " +
						"    λi:num. «tree label»(«far»(u, i)))",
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
								"    «depth»(«tree label»(«far»(u, i))) = δ(u) + 1 ∧ " +
								"    «port»(«tree label»(«far»(u, i))) = snd(σ((u, i))), " +
								"    «total»(«tree label»(«far»(u, i))), " +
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
							"            «depth»(«tree label»(«far»(u, i))) = δ(u) + 1 ∧ "+
							"            «port»(«tree label»(«far»(u, i))) = snd(σ((u, i))), "+
							"            «total»(«tree label»(«far»(u, i))), "+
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
							Conclusion: "«root»(«tree label»(«far»(u, i))) = ρ(u) ∧ " +
								"rem(«tree label»(«far»(u, i)), B) = c(u) ∧ " +
								"δ(u) ≤ «depth»(«tree label»(«far»(u, i))) + 1",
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
								"«depth»(«tree label»(«far»(u, π(u)))) + 1 = δ(u) ∧ " +
								"(∀i:num. i < π(u) ∧ p(«far»(u, i)) ≠ p(u) ⇒ «depth»(«tree label»(«far»(u, i))) + 1 ≠ δ(u))",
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
					PortTreeChecks.At(V, σ, p, a.TermAs[Nat]("B ^ 5"), B, a.TermAs[Fun[Nat, Nat]]("«tree label»"))))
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
		return ctx.Theorem(headline, func(
			a *Argument,
			M, B *Expr[Nat],
			V *Expr[Set[Nat]],
			σ *Arrow[Prod[Nat, Nat], Prod[Nat, Nat]],
			p *Arrow[Nat, Nat],
			mapOn, named, base Fact,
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
			sizeV := a.Have(
				"V has at most M vertices, its names being distinct",
				"card(V) ≤ M",
				By(finiteV, named, PortNamesCard.At(V, M, p)))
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
						"each is at most M or below 4, and B exceeds M and is at least 4",
						ByArith(
							uIn,
							base,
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
							PortChildrenSum.At(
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
				"port_checks(V, σ, p, B ^ 5, port_tree_test(B), «tree label») ∧ "+
					"(∀u:num. u ∈ V ⇒ rem(«tree label»(u), B) = c(u))",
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
			a.Take(a.TermAs[Fun[Nat, Nat]]("«tree label»"))
			a.Show(
				"the lowest digit c(u) is the size of the component",
				By(labels, cDef))
		})
	}),
})}

// TreeLabelsExist — on a four-port map with distinct names below M there is a
// labeling that passes the radius-one tree checks with alphabet (M + 2)²⁰ and
// records in its lowest digit the size of each vertex's component:
// TreeLabelsExistAt in the base B = (M + 2)⁴, which exceeds M and is at least 4,
// and whose alphabet B⁵ is (M + 2)²⁰.
var TreeLabelsExist = treeLabelsExistThm{family.Add(registry.ProofEntry{
	Name: "TreeLabelsExist",
	Key:  "prop_a98bcc65df81bb8c",
	Build: family.Theorem(Statement{
		Binders: "∀M:num. ∀V:set(num). ∀σ:(prod(num, num) → prod(num, num)). ∀p:(num → num).",
		Hypotheses: []string{
			"port_map_on(V, σ)",
			"port_names(V, M, p)",
		},
		Conclusion: "∃z:(num → num). " +
			"    port_checks(V, σ, p, (M + 2) ^ 20, port_tree_test((M + 2) ^ 4), z) ∧ " +
			"    (∀u:num. " +
			"        u ∈ V ⇒ " +
			"        rem(z(u), (M + 2) ^ 4) = " +
			"        card({v:num | v ∈ V ∧ graph_reachable(V, port_simple(σ), u, v)}))",
	}, func(
		a *Argument,
		M *Expr[Nat],
		V *Expr[Set[Nat]],
		σ *Arrow[Prod[Nat, Nat], Prod[Nat, Nat]],
		p *Arrow[Nat, Nat],
		mapOn, named Fact,
	) {
		wide := a.Have(
			"(M + 2)⁴ exceeds M and is at least 4",
			"M < (M + 2) ^ 4 ∧ 4 ≤ (M + 2) ^ 4",
			ByArith())
		alphabet := a.Have(
			"its fifth power is (M + 2)²⁰",
			"((M + 2) ^ 4) ^ 5 = (M + 2) ^ 20",
			ByArith())
		a.Show(
			"TreeLabelsExistAt in the base (M + 2)⁴",
			alphabet.RwRev(),
			By(mapOn, named, wide, TreeLabelsExistAt.At(M, a.TermAs[Nat]("(M + 2) ^ 4"), V, σ, p)))
	}),
})}

// TreeSums — a finite tree given by parent pointers f, each lowering a depth D
// by one, carries the weighted subtree totals of any weight w: s(u) is w(u)
// plus the totals of the children of u. The totals are built level by level
// from the deepest level up; summed over the tree, every total but the root's
// is counted once more at its parent, so the root's total is the sum of the
// weights, and no total exceeds the root's, as a child's total is a term of
// its parent's.
var TreeSums = treeSumsThm{family.Add(registry.ProofEntry{
	Name: "TreeSums",
	Key:  "prop_318c7cf14238e601",
	Build: family.Theorem(Statement{
		Binders: "∀C:set(num). ∀r:num. ∀f D w:(num → num).",
		Hypotheses: []string{
			"finite(C)",
			"r ∈ C",
			"∀x:num. x ∈ C ∧ x ≠ r ⇒ f(x) ∈ C ∧ D(f(x)) + 1 = D(x)",
		},
		Conclusion: "∃s:(num → num). " +
			"    (∀u:num. u ∈ C ⇒ s(u) = w(u) + sum(«children»(u), s)) ∧ " +
			"    s(r) = sum(C, w) ∧ " +
			"    (∀u:num. u ∈ C ⇒ s(u) ≤ s(r))",
	}, func(
		a *Argument,
		C *Expr[Set[Nat]],
		r *Expr[Nat],
		f, D, w *Arrow[Nat, Nat],
		finite, rIn, parent Fact,
	) {
		_, bounded := a.ObtainAs[Nat](
			"the depths of the finitely many vertices are bounded",
			"∃n:num. image(D, C) ⊆ 0 .. n",
			By(
				finite,
				finite_set.FiniteImage.At(D, C),
				num_segment.FiniteIffBounded.At(a.TermAs[Set[Nat]]("image(D, C)"))))
		depthBound := a.Have(
			"every depth is at most n",
			"∀u:num. u ∈ C ⇒ D(u) ≤ n",
			Derive(func(a *Argument) {
				a.FixAs[Nat]("u")
				uIn := a.Assume()
				depth := a.TermAs[Nat]("D(u)")
				a.Show(
					"D(u) lies in the image",
					By(
						uIn,
						bounded,
						set_basic.SubsetDef.At(a.TermAs[Set[Nat]]("image(D, C)"), a.TermAs[Set[Nat]]("0 .. n")),
						set_basic.InImage.At(D, C, depth),
						num_segment.Membership.At(depth, a.TermAs[Nat]("0"), a.TermAs[Nat]("n"))))
			}))
		levels := a.Have(
			"for each m, some totals obey the recursion at every depth from n + 1 − m on",
			"∀m:num. ∃g:(num → num). ∀u:num. u ∈ C ∧ n + 1 ≤ D(u) + m ⇒ g(u) = w(u) + sum(«children»(u), g)",
			Derive(func(a *Argument) {
				a.Induct("m")
				a.Base(
					"no depth reaches n + 1, so any totals will do",
					func(a *Argument) {
						a.Take(a.TermAs[Fun[Nat, Nat]]("λu:num. 0"))
						a.FixAs[Nat]("u")
						a.Show(
							"the condition is never met",
							ByArith(a.Assume(), depthBound.At(a.TermAs[Nat]("u"))))
					})
				a.Step(
					"keep the totals already right and set the next level up by the recursion",
					func(a *Argument, ih Fact) {
						_, deep := a.Unpack(ih, "g")
						next, nextDef := a.LetAs[Fun[Nat, Nat]](
							"h",
							"λu:num. COND(n + 1 ≤ D(u) + m, g(u), w(u) + sum(«children»(u), g))")
						a.Take(next)
						u := a.FixAs[Nat]("u")
						level := a.Assume()
						agree := a.Have(
							"the children of u are one level deeper, where h is g",
							"∀x:num. x ∈ «children»(u) ⇒ h(x) = g(x)",
							Derive(func(a *Argument) {
								x := a.FixAs[Nat]("x")
								child := a.Conjuncts(
									a.Assume(),
									"x lies in C",
									"x is not r",
									"f(x) = u")
								a.Show(
									"its depth is one more than that of u",
									ByArith(parent.At(x), child[0], child[1], child[2], nextDef, level))
							}))
						a.Show(
							"so the children's totals of u are the same under h and g",
							ByArith(
								agree,
								deep.At(u),
								nextDef,
								level,
								nat_sum.Congruence.At(a.TermAs[Set[Nat]]("«children»(u)"), next, a.TermAs[Fun[Nat, Nat]]("g"))))
					})
			}))
		s, recursion := a.ObtainAs[Fun[Nat, Nat]](
			"at m = n + 1 every vertex is covered",
			"∃s:(num → num). ∀u:num. u ∈ C ⇒ s(u) = w(u) + sum(«children»(u), s)",
			Derive(func(a *Argument) {
				g, all := a.UnpackAs[Fun[Nat, Nat]](levels.At(a.TermAs[Nat]("n + 1")), "g")
				a.Take(g)
				u := a.FixAs[Nat]("u")
				a.Show(
					"every depth is at least 0",
					ByArith(a.Assume(), all.At(u)))
			}))
		a.Take(s)
		nonRoot := a.TermAs[Set[Nat]]("{x:num | x ∈ C ∧ x ≠ r}")
		finiteNonRoot := finite_set.FiniteRestrict.At(C, a.TermAs[Set[Nat]]("λx:num. x ≠ r"))
		weights := a.Have(
			"summing the recursion over C counts each weight once",
			"sum(C, s) = sum(C, w) + Σ_{u∈C} sum(«children»(u), s)",
			By(
				finite,
				recursion,
				nat_sum.Congruence.At(C, s, a.TermAs[Fun[Nat, Nat]]("λu:num. w(u) + sum(«children»(u), s)")),
				nat_sum.Add.At(w, a.TermAs[Fun[Nat, Nat]]("λu:num. sum(«children»(u), s)"), C)))
		delta := a.Have(
			"summed over the possible parents, the total of a "+
				"non-root vertex is counted at its own parent alone",
			"∀x:num. x ∈ C ∧ x ≠ r ⇒ Σ_{u∈C} COND(f(x) = u, s(x), 0) = s(x)",
			Derive(func(a *Argument) {
				x := a.FixAs[Nat]("x")
				other := a.Assume()
				a.Show(
					"f(x) lies in C",
					By(
						other,
						parent.At(x),
						monoidal.Delta.Read(nat_sum.MonoidalNatAdd).At(
							C, a.TermAs[Fun[Nat, Nat]]("λy:num. s(x)"), f.Apply(x)),
						nat_sum.NatSumDef,
						nat_sum.NeutralNatAdd))
			}))
		byParent := a.Have(
			"the children's totals of u are the non-root totals whose parent is u",
			"∀u:num. sum(«children»(u), s) = Σ_{x∈{x:num | x ∈ C ∧ x ≠ r}} COND(f(x) = u, s(x), 0)",
			Derive(func(a *Argument) {
				a.FixAs[Nat]("u")
				a.Show(
					"restrict the sum over the non-root vertices",
					By(nat_sum.Restrict.At(nonRoot, a.TermAs[Set[Nat]]("λx:num. f(x) = u"), s)))
			}))
		everyChild := a.Have(
			"each non-root vertex is the child of exactly one vertex, "+
				"so the children's totals add up to the non-root totals",
			"Σ_{u∈C} sum(«children»(u), s) = sum({x:num | x ∈ C ∧ x ≠ r}, s)",
			By(
				finite,
				byParent,
				delta,
				finiteNonRoot,
				nat_sum.Swap.At(
					C, nonRoot, a.TermAs[Fun2[Nat, Nat, Nat]]("λu:num. λx:num. COND(f(x) = u, s(x), 0)")),
				nat_sum.Congruence.At(
					C,
					a.TermAs[Fun[Nat, Nat]]("λu:num. sum(«children»(u), s)"),
					a.TermAs[Fun[Nat, Nat]]("λu:num. Σ_{x∈{x:num | x ∈ C ∧ x ≠ r}} COND(f(x) = u, s(x), 0)")),
				nat_sum.Congruence.At(
					nonRoot,
					a.TermAs[Fun[Nat, Nat]]("λx:num. Σ_{u∈C} COND(f(x) = u, s(x), 0)"),
					s)))
		rootAndRest := a.Have(
			"C is the root and the non-root vertices",
			"sum(C, s) = s(r) + sum({x:num | x ∈ C ∧ x ≠ r}, s)",
			By(
				finite,
				a.Have(
					"C is r inserted into the non-root vertices",
					"insert(r, {x:num | x ∈ C ∧ x ≠ r}) = C",
					BySets(rIn)),
				finiteNonRoot,
				nat_sum.Clauses))
		belowParent := a.Have(
			"a vertex other than r is a child of its parent, whose total is at least its own",
			"∀x:num. x ∈ C ∧ x ≠ r ⇒ s(x) ≤ s(f(x))",
			Derive(func(a *Argument) {
				x := a.FixAs[Nat]("x")
				other := a.Assume()
				siblings := a.Have(
					"the children of f(x) form a finite set",
					"finite(«children»(f(x)))",
					By(finite, finite_set.FiniteRestrict.At(C, a.TermAs[Set[Nat]]("λy:num. y ≠ r ∧ f(y) = f(x)"))))
				a.Show(
					"s(x) is one of the terms of the sum in s(f(x))",
					ByArith(
						siblings,
						recursion.At(f.Apply(x)),
						parent.At(x),
						other,
						nat_sum.TermLeSum.At(s, a.TermAs[Set[Nat]]("«children»(f(x))"), x)))
			}))
		bound := a.Have(
			"by induction along the parent pointers, no total exceeds the root's",
			"∀u:num. u ∈ C ⇒ s(u) ≤ s(r)",
			Derive(func(a *Argument) {
				u := a.FixAs[Nat]("u")
				uIn := a.Assume()
				a.Show(
					"the root's total is its own, and a child's is at most its parent's",
					By(
						uIn,
						parent,
						a.Have(
							"the root's total is its own",
							"∀x:num. x ∈ C ∧ x = r ⇒ s(x) ≤ s(r)",
							Derive(func(a *Argument) {
								a.FixAs[Nat]("x")
								a.Show(
									"x is r",
									ByArith(a.Assume()))
							})),
						a.Have(
							"a total at most the root's bounds the total of each child",
							"∀x:num. x ∈ C ∧ x ≠ r ∧ s(f(x)) ≤ s(r) ⇒ s(x) ≤ s(r)",
							Derive(func(a *Argument) {
								x := a.FixAs[Nat]("x")
								child := a.Assume()
								a.Show(
									"the child's total is at most its parent's",
									ByArith(child, belowParent.At(x)))
							})),
						well_founded.ParentInduction.At(
							C,
							a.TermAs[Set[Nat]]("λx:num. x = r"),
							f,
							D,
							a.TermAs[Set[Nat]]("λv:num. s(v) ≤ s(r)"),
							u)))
			}))
		a.Show(
			"so the root's total is the sum of the weights",
			ByArith(recursion, rootAndRest, weights, everyChild, bound))
	}),
})}

// TreeRootUnique — on a connected graph of ports with distinct names, a
// labeling that passes the tree test at every vertex has at most one vertex of
// depth 0: the root field is kept across every edge, so it is the same at
// every vertex, and a vertex of depth 0 is named by it.
var TreeRootUnique = treeRootUniqueThm{family.Add(registry.ProofEntry{
	Name: "TreeRootUnique",
	Key:  "prop_f2c107c2f093bc86",
	Build: family.Theorem(Statement{
		Binders: "∀V:set(num). ∀σ:(prod(num, num) → prod(num, num)). ∀q T:(num → num). ∀B u v:num.",
		Hypotheses: []string{
			"injective_on(V, q)",
			"graph_connected(V, port_simple(σ))",
			"∀x:num. " +
				"    x ∈ V ⇒ " +
				"    port_tree_test(B, " +
				"        q(x), " +
				"        T(x), " +
				"        λi:num. snd(σ((x, i))), " +
				"        λi:num. q(«far»(x, i)), " +
				"        λi:num. T(«far»(x, i)))",
			"u ∈ V",
			"v ∈ V",
			"«depth»(T(u)) = 0",
			"«depth»(T(v)) = 0",
		},
		Conclusion: "u = v",
	}, func(
		a *Argument,
		V *Expr[Set[Nat]],
		σ *Arrow[portDart, portDart],
		q, T *Arrow[Nat, Nat],
		B, u, v *Expr[Nat],
		distinct, connected, passes, uIn, vIn, uRoot, vRoot Fact,
	) {
		test := a.Have(
			"the tree test at a vertex: depth 0 at the root's name, and the root field kept across edges",
			Statement{
				Binders: "∀x:num.",
				Hypotheses: []string{
					"x ∈ V",
				},
				Conclusion: "(«depth»(T(x)) = 0 ⇔ q(x) = «root»(T(x))) ∧ " +
					"(∀i:num. i < 4 ∧ q(«far»(x, i)) ≠ q(x) ⇒ «root»(T(«far»(x, i))) = «root»(T(x)))",
			},
			Derive(func(a *Argument) {
				x := a.FixAs[Nat]("x")
				inside := a.Assume()
				a.Show(
					"read the test at x",
					By(
						inside,
						passes.At(x),
						PortTreeTestDef.At(
							B,
							q.Apply(x),
							T.Apply(x),
							a.TermAs[Fun[Nat, Nat]]("λi:num. snd(σ((x, i)))"),
							a.TermAs[Fun[Nat, Nat]]("λi:num. q(«far»(x, i))"),
							a.TermAs[Fun[Nat, Nat]]("λi:num. T(«far»(x, i))"))))
			}))
		separates := a.Have(
			"distinct vertices have distinct names",
			"∀x y:num. x ∈ V ∧ y ∈ V ∧ q(x) = q(y) ⇒ x = y",
			By(distinct, functions.InjectiveOnDef.At(V, q)))
		edge := a.Have(
			"an edge keeps the root field",
			Statement{
				Binders: "∀x y:num.",
				Hypotheses: []string{
					"x ∈ V",
					"y ∈ V",
					"port_simple(σ, x, y)",
					"«root»(T(x)) = «root»(T(u))",
				},
				Conclusion: "«root»(T(y)) = «root»(T(u))",
			},
			Derive(func(a *Argument) {
				x, y := a.FixAs[Nat]("x"), a.FixAs[Nat]("y")
				given := a.Conjuncts(
					a.Assume(),
					"x lies in V",
					"y lies in V",
					"x and y are joined",
					"x carries the root field of u")
				_, port := a.ObtainAs[Nat](
					"a port of x leads to y",
					"∃i:num. i < 4 ∧ «far»(x, i) = y ∧ x ≠ y",
					By(given[2], port_map.PortSimpleDef.At(σ, x, y), port_map.PortStepDef.At(σ, x, y)))
				a.Show(
					"distinct vertices have distinct names, and the test keeps the root field across",
					By(given[0], given[1], given[3], port, test.At(x), separates.At(x, y)))
			}))
		same := a.Have(
			"V is connected, so v is reached from u and carries its root field",
			"«root»(T(v)) = «root»(T(u))",
			By(
				uIn,
				vIn,
				edge,
				connected,
				simple_graph.ConnectedDef.At(V, a.TermAs[Fun2[Nat, Nat, Bool]]("port_simple(σ)")),
				simple_graph.ReachablePreserves.At(
					V,
					a.TermAs[Fun2[Nat, Nat, Bool]]("port_simple(σ)"),
					a.TermAs[Set[Nat]]("λx:num. «root»(T(x)) = «root»(T(u))"),
					u,
					v)))
		a.Show(
			"both are named by the common root field, and names are distinct",
			By(uIn, vIn, uRoot, vRoot, same, test.At(u), test.At(v), separates.At(u, v)))
	}),
})}

// TreeSumsUnique — two families of totals that each add, at every vertex, a
// weight to the totals behind the ports leading one level down in a labeling
// agree: by induction on how far below B the depth may fall, since a depth
// is a digit below B and a port leading down reaches a vertex one level
// deeper.
var TreeSumsUnique = treeSumsUniqueThm{family.Add(registry.ProofEntry{
	Name: "TreeSumsUnique",
	Key:  "prop_a2e1350da4652678",
	Build: family.Theorem(Statement{
		Binders: "∀V:set(num). " +
			"∀σ:(prod(num, num) → prod(num, num)). " +
			"∀q T w S₁ S₂:(num → num). " +
			"∀B u:num.",
		Hypotheses: []string{
			"port_map_on(V, σ)",
			"0 < B",
			"«sums»(S₁)",
			"«sums»(S₂)",
			"u ∈ V",
		},
		Conclusion: "S₁(u) = S₂(u)",
		Abbrev: Abbrev{
			{Name: "sums", Text: "λS:(num → num). ∀x:num. " +
				"    x ∈ V ⇒ " +
				"    S(x) = w(x) + sum({i:num | i < 4}, λi:num. COND(«child port»(x, i), S(«far»(x, i)), 0))"},
		},
	}, func(
		a *Argument,
		V *Expr[Set[Nat]],
		σ *Arrow[portDart, portDart],
		q, T, w, S1, S2 *Arrow[Nat, Nat],
		B, u *Expr[Nat],
		portMap, positive, first, second, uIn Fact,
	) {
		byLevel := a.Have(
			"by induction on k, the totals agree at every vertex whose depth is at least B − k",
			"∀k:num. ∀x:num. x ∈ V ∧ B ≤ «depth»(T(x)) + k ⇒ S₁(x) = S₂(x)",
			Derive(func(a *Argument) {
				a.Induct("k")
				a.Base(
					"no depth reaches B",
					func(a *Argument) {
						a.FixAs[Nat]("x")
						a.Show(
							"a depth is a remainder on division by B",
							ByArith(a.Assume(), positive, nat_div_mod.Division.At(a.TermAs[Nat]("div(div(T(x), B), B)"), B)))
					})
				a.Step(
					"the totals at x add the totals of the vertices one level deeper",
					func(a *Argument, ih Fact) {
						x := a.FixAs[Nat]("x")
						level := a.Conjuncts(
							a.Assume(),
							"x lies in V",
							"the depth of x is at least B − k − 1")
						termwise := a.Have(
							"each port contributes the same total under S₁ and S₂",
							Statement{
								Binders:    "∀i:num.",
								Hypotheses: []string{"i ∈ {i:num | i < 4}"},
								Conclusion: "COND(«child port»(x, i), S₁(«far»(x, i)), 0) = " +
									"COND(«child port»(x, i), S₂(«far»(x, i)), 0)",
							},
							Derive(func(a *Argument) {
								i := a.FixAs[Nat]("i")
								port := a.Assume()
								child := a.TermAs[Nat]("«far»(x, i)")
								a.Show(
									"a port leading down reaches a vertex of V deep enough for the induction hypothesis",
									ByArith(
										port,
										level[0],
										level[1],
										GroupPremises(portMap, level[0], port, port_map.PortMapDart.At(V, σ, x, i)),
										ih.At(child)))
							}))
						a.Show(
							"so the totals at x agree",
							ByArith(
								first.At(x),
								second.At(x),
								level[0],
								GroupPremises(
									termwise,
									nat_sum.Congruence.At(
										a.TermAs[Set[Nat]]("{i:num | i < 4}"),
										a.TermAs[Fun[Nat, Nat]]("λi:num. COND(«child port»(x, i), S₁(«far»(x, i)), 0)"),
										a.TermAs[Fun[Nat, Nat]]("λi:num. COND(«child port»(x, i), S₂(«far»(x, i)), 0)")))))
					})
			}))
		a.Show(
			"B levels reach every vertex",
			ByArith(uIn, byLevel.At(B, u)))
	}),
})}

// TreeSumsExist — on a connected port map with distinct names, a labeling
// that passes the tree test at every vertex carries totals that add, at each
// vertex, its weight to the totals behind the ports leading one level down,
// and the vertex of depth 0 carries the sum of all the weights. Descending
// along the parent ports reaches a vertex of depth 0, the only one
// (TreeRootUnique). The parent ports make V a tree under it, whose weighted
// subtree totals are read port by port: the ports leading down from u are the
// ports σ pairs with the parent ports of the children of u.
var TreeSumsExist = treeSumsExistThm{family.Add(registry.ProofEntry{
	Name: "TreeSumsExist",
	Key:  "prop_d52a4524bd4e915a",
	Build: family.Theorem(Statement{
		Binders: "∀V:set(num). ∀σ:(prod(num, num) → prod(num, num)). ∀q T w:(num → num). ∀B:num.",
		Hypotheses: []string{
			"port_map_on(V, σ)",
			"injective_on(V, q)",
			"graph_connected(V, port_simple(σ))",
			"∀u:num. " +
				"    u ∈ V ⇒ " +
				"    port_tree_test(B, " +
				"        q(u), " +
				"        T(u), " +
				"        λi:num. snd(σ((u, i))), " +
				"        λi:num. q(«far»(u, i)), " +
				"        λi:num. T(«far»(u, i)))",
			"V ≠ ∅",
		},
		Conclusion: "∃S:(num → num). ∃r:num. " +
			"    (∀u:num. " +
			"        u ∈ V ⇒ " +
			"        S(u) = " +
			"        w(u) + sum({i:num | i < 4}, λi:num. COND(«child port»(u, i), S(«far»(u, i)), 0))) ∧ " +
			"    r ∈ V ∧ " +
			"    «depth»(T(r)) = 0 ∧ " +
			"    S(r) = sum(V, w) ∧ " +
			"    (∀u:num. u ∈ V ⇒ S(u) ≤ sum(V, w))",
	}, func(
		a *Argument,
		V *Expr[Set[Nat]],
		σ *Arrow[portDart, portDart],
		q, T, w *Arrow[Nat, Nat],
		B *Expr[Nat],
		portMap, distinct, connected, passes, nonempty Fact,
	) {
		finite := a.Conjuncts(
			a.Unfolded(portMap, port_map.PortMapOnDef),
			"V is finite",
			"σ fixes the pairs off the darts",
			"σ pairs the darts among themselves")[0]
		test := a.Have(
			"below the root the tree test names a parent port one level up",
			Statement{
				Binders: "∀u:num.",
				Hypotheses: []string{
					"u ∈ V",
					"0 < «depth»(T(u))",
				},
				Conclusion: "«port»(T(u)) < 4 ∧ " +
					"q(«far»(u, «port»(T(u)))) ≠ q(u) ∧ " +
					"«depth»(T(«far»(u, «port»(T(u))))) + 1 = «depth»(T(u))",
			},
			Derive(func(a *Argument) {
				u := a.FixAs[Nat]("u")
				given := a.Assume()
				a.Show(
					"read the test at u",
					By(
						given,
						passes.At(u),
						PortTreeTestDef.At(
							B,
							q.Apply(u),
							T.Apply(u),
							a.TermAs[Fun[Nat, Nat]]("λi:num. snd(σ((u, i)))"),
							a.TermAs[Fun[Nat, Nat]]("λi:num. q(«far»(u, i))"),
							a.TermAs[Fun[Nat, Nat]]("λi:num. T(«far»(u, i))"))))
			}))
		v, start := a.ObtainAs[Nat](
			"V has a vertex",
			"∃v:num. v ∈ V",
			BySets(nonempty))
		descend := a.Have(
			"descending along the parent ports reaches a vertex of depth 0",
			"∀k:num. ∀u:num. u ∈ V ∧ «depth»(T(u)) = k ⇒ ∃r:num. r ∈ V ∧ «depth»(T(r)) = 0",
			Derive(func(a *Argument) {
				a.Induct("k")
				a.Base(
					"u is one",
					func(a *Argument) {
						u := a.FixAs[Nat]("u")
						given := a.Assume()
						a.Take(u)
						a.Show(
							"u has depth 0",
							By(given))
					})
				a.Step(
					"the parent of u is one level up",
					func(a *Argument, ih Fact) {
						u := a.FixAs[Nat]("u")
						given := a.Conjuncts(
							a.Assume(),
							"u lies in V",
							"u has depth k + 1")
						up := a.TermAs[Nat]("«far»(u, «port»(T(u)))")
						parentUp := a.Have(
							"the parent of u lies in V at depth k",
							"«far»(u, «port»(T(u))) ∈ V ∧ «depth»(T(«far»(u, «port»(T(u))))) = k",
							ByArith(
								given[0],
								given[1],
								test.At(u),
								GroupPremises(
									portMap, given[0], port_map.PortMapDart.At(V, σ, u, a.TermAs[Nat]("«port»(T(u))")))))
						a.Show(
							"descend from the parent",
							By(parentUp, ih.At(up)))
					})
			}))
		r, rootAt := a.ObtainAs[Nat](
			"a vertex of depth 0",
			"∃r:num. r ∈ V ∧ «depth»(T(r)) = 0",
			By(start, descend.At(a.TermAs[Nat]("«depth»(T(v))"), v)))
		root := a.Conjuncts(
			rootAt,
			"r lies in V",
			"r has depth 0")
		only := a.Have(
			"r is the only vertex of depth 0",
			"∀u:num. u ∈ V ∧ u ≠ r ⇒ 0 < «depth»(T(u))",
			Derive(func(a *Argument) {
				u := a.FixAs[Nat]("u")
				given := a.Conjuncts(
					a.Assume(),
					"u lies in V",
					"u is not r")
				named := a.Have(
					"a vertex of depth 0 is r",
					"«depth»(T(u)) = 0 ⇒ u = r",
					By(given[0], root[0], root[1], distinct, connected, passes, TreeRootUnique.At(V, σ, q, T, B, u, r)))
				a.Show(
					"u is not r",
					ByArith(named, given[1]))
			}))
		parent := a.Have(
			"below r, the parent port leads to a vertex of V one level up",
			Statement{
				Binders: "∀x:num.",
				Hypotheses: []string{
					"x ∈ V",
					"x ≠ r",
				},
				Conclusion: "«far»(x, «port»(T(x))) ∈ V ∧ «depth»(T(«far»(x, «port»(T(x))))) + 1 = «depth»(T(x))",
			},
			Derive(func(a *Argument) {
				x := a.FixAs[Nat]("x")
				given := a.Conjuncts(
					a.Assume(),
					"x lies in V",
					"x is not r")
				a.Show(
					"read the test at x",
					ByArith(
						given[0],
						only.At(x),
						given[1],
						test.At(x),
						GroupPremises(
							portMap, given[0], port_map.PortMapDart.At(V, σ, x, a.TermAs[Nat]("«port»(T(x))")))))
			}))
		S, totals := a.ObtainAs[Fun[Nat, Nat]](
			"take the weighted subtree totals of the parent ports",
			"∃S:(num → num). "+
				"    (∀u:num. "+
				"        u ∈ V ⇒ S(u) = w(u) + sum({x:num | x ∈ V ∧ x ≠ r ∧ «far»(x, «port»(T(x))) = u}, S)) ∧ "+
				"    S(r) = sum(V, w) ∧ "+
				"    (∀u:num. u ∈ V ⇒ S(u) ≤ S(r))",
			By(
				finite,
				root[0],
				parent,
				TreeSums.At(
					V,
					r,
					a.TermAs[Fun[Nat, Nat]]("λu:num. «far»(u, «port»(T(u)))"),
					a.TermAs[Fun[Nat, Nat]]("λu:num. «depth»(T(u))"),
					w)))
		parts := a.Conjuncts(
			totals,
			"each total adds the weight to the totals of the children",
			"the root's total is the sum of the weights",
			"no total exceeds the root's")
		δ := a.TermAs[Fun[Nat, Nat]]("λu:num. «depth»(T(u))")
		π := a.TermAs[Fun[Nat, Nat]]("λu:num. «port»(T(u))")
		a.Take(S)
		a.Take(r)
		portwise := a.Have(
			"the totals of the children are the totals behind the ports leading down",
			Statement{
				Binders: "∀u:num.",
				Hypotheses: []string{
					"u ∈ V",
				},
				Conclusion: "S(u) = " +
					"w(u) + sum({i:num | i < 4}, λi:num. COND(«child port»(u, i), S(«far»(u, i)), 0))",
			},
			Derive(func(a *Argument) {
				u := a.FixAs[Nat]("u")
				inside := a.Assume()
				a.Show(
					"read the children port by port",
					By(
						inside,
						parts[0].At(u),
						GroupPremises(
							portMap,
							a.Have(
								"V is the whole of V, the part of it PortChildrenSum sums over",
								"V ⊆ V",
								BySets()),
							root[1],
							a.Have(
								"a port to a vertex of another name stays in V",
								"∀x i:num. x ∈ V ∧ i < 4 ∧ q(«far»(x, i)) ≠ q(x) ⇒ «far»(x, i) ∈ V",
								Derive(func(a *Argument) {
									x, i := a.FixAs[Nat]("x"), a.FixAs[Nat]("i")
									a.Show(
										"by the pairing",
										By(a.Assume(), portMap, port_map.PortMapDart.At(V, σ, x, i)))
								})),
							a.Have(
								"below r the parent port leads to a vertex of another name one level up",
								Statement{
									Binders: "∀x:num.",
									Hypotheses: []string{
										"x ∈ V",
										"x ≠ r",
									},
									Conclusion: "«port»(T(x)) < 4 ∧ " +
										"q(«far»(x, «port»(T(x)))) ≠ q(x) ∧ " +
										"«depth»(T(«far»(x, «port»(T(x))))) + 1 = «depth»(T(x))",
								},
								Derive(func(a *Argument) {
									x := a.FixAs[Nat]("x")
									given := a.Conjuncts(
										a.Assume(),
										"x lies in V",
										"x is not r")
									a.Show(
										"read the test at x",
										ByArith(given[0], given[1], only.At(x), test.At(x)))
								})),
							inside,
							PortChildrenSum.At(V, σ, q, δ, π, S, V, r, u))))
			}))
		a.Show(
			"the totals, the root and its total",
			By(portwise, root[0], root[1], parts[1], parts[2]))
	}),
})}
