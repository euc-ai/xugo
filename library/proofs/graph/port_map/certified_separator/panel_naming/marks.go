package panel_naming

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/certified_separator/panel_certificate"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/port_map"
	"github.com/euc-ai/xugo/library/proofs/iterate/nat/nat_sum"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_div_mod"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// PanelMarks — the marks of a panel: when the terminals b of a patch sit at
// port 0 of vertices of V marked with their indices plus one, and every marked
// vertex holds one, exactly one vertex is marked 1, every mark is at most n, n
// vertices are marked, and port 0 of each marked vertex is open. A marked
// vertex holds a terminal, whose index plus one is its mark; the vertex of the
// first terminal is the one vertex marked 1; the marked vertices are the
// vertices of the n distinct terminals; and a terminal is an open dart.
var PanelMarks = panelMarksThm{family.Add(registry.ProofEntry{
	Name: "PanelMarks",
	Key:  "prop_6a590a4119432389",
	Build: family.Theorem(Statement{
		Binders: "∀n:num. " +
			"∀V:set(num). " +
			"∀σ:(prod(num, num) → prod(num, num)). " +
			"∀ρ:(num → num). " +
			"∀b:(num → prod(num, num)).",
		Hypotheses: []string{
			"port_marked(V, n, ρ, b)",
			"port_patch(V, σ, n, b)",
		},
		Conclusion: "card({v:num | v ∈ V ∧ ρ(v) = 1}) = 1 ∧ " +
			"(∀v:num. v ∈ V ⇒ ρ(v) ≤ n) ∧ " +
			"card({v:num | v ∈ V ∧ ρ(v) ≠ 0}) = n ∧ " +
			"(∀v:num. v ∈ V ∧ ρ(v) ≠ 0 ⇒ σ((v, 0)) = (v, 0))",
	}, func(
		a *Argument,
		n *Expr[Nat],
		V *Expr[Set[Nat]],
		σ *Arrow[portDart, portDart],
		ρ *Arrow[Nat, Nat],
		b *Arrow[Nat, portDart],
		marked, patch Fact,
	) {
		marks := a.Conjuncts(
			a.Unfolded(marked, panel_certificate.PortMarkedDef),
			"each terminal sits at port 0 of a vertex marked with its index plus one",
			"each marked vertex holds a terminal at port 0")
		sits, holds := marks[0], marks[1]
		parts := a.Conjuncts(
			a.Unfolded(patch, port_map.PortPatchDef),
			"σ is a port map on V",
			"V is connected",
			"there is a terminal",
			"the terminals are distinct",
			"the terminals are open darts")
		zero := a.TermAs[Nat]("0")
		read := a.Have(
			"a vertex holding terminal i is a vertex of V marked i + 1",
			"∀v i:num. i < n ∧ b(i) = (v, 0) ⇒ v ∈ V ∧ ρ(v) = i + 1",
			Derive(func(c *Argument) {
				v, i := c.FixAs[Nat]("v"), c.FixAs[Nat]("i")
				given := c.Assume()
				c.Show(
					"v is the vertex of the terminal's dart",
					ByArith(given, sits.At(i), pairs.Fst.At(v, zero)))
			}))
		first := a.TermAs[Nat]("fst(b(0))")
		single := a.Have(
			"the vertex of the first terminal is the one vertex marked 1",
			"{v:num | v ∈ V ∧ ρ(v) = 1} = {fst(b(0))}",
			Simp(Fwd(set_basic.Extension), Fwd(set_basic.InSing)),
			Derive(func(c *Argument) {
				x := c.FixAs[Nat]("x")
				c.Iff()
				c.Forward(
					"a vertex marked 1 holds the terminal of index 0",
					func(d *Argument, marked Fact) {
						i, at := d.ObtainAs[Nat](
							"x holds a terminal",
							"∃i:num. i < n ∧ b(i) = (x, 0)",
							ByArith(marked, holds.At(x)))
						index := d.Have(
							"its index is 0",
							"i = 0",
							ByArith(marked, at, read.At(x, i)))
						d.Show(
							"so x is the vertex of the first terminal",
							ByArith(index, at, pairs.Fst.At(x, zero)))
					})
				c.Backward(
					"the vertex of the first terminal is marked 1",
					func(d *Argument, same Fact) {
						d.Show(
							"the first terminal has index 0",
							ByArith(same, parts[2], sits.At(zero)))
					})
			}))
		one := a.Have(
			"so exactly one vertex is marked 1",
			"card({v:num | v ∈ V ∧ ρ(v) = 1}) = 1",
			By(single, cardinality.CardSing.At(first)))
		bounded := a.Have(
			"every mark is at most n",
			"∀v:num. v ∈ V ⇒ ρ(v) ≤ n",
			Derive(func(c *Argument) {
				v := c.FixAs[Nat]("v")
				inV := c.Assume()
				marked := c.Unless(
					c.TermAs[Bool]("ρ(v) = 0"),
					"an unmarked vertex has mark 0",
					Given(func(d *Argument, unmarked Fact) {
						d.Show(
							"0 is at most n",
							ByArith(unmarked))
					}))
				i, at := c.ObtainAs[Nat](
					"v holds a terminal",
					"∃i:num. i < n ∧ b(i) = (v, 0)",
					By(inV, marked, holds.At(v)))
				c.Show(
					"its mark is its index plus one",
					ByArith(at, read.At(v, i)))
			}))
		terminals := a.TermAs[Fun[Nat, Nat]]("λi:num. fst(b(i))")
		indices := a.TermAs[Set[Nat]]("{i:num | i < n}")
		vertices := a.Have(
			"the marked vertices are the vertices of the terminals",
			"{v:num | v ∈ V ∧ ρ(v) ≠ 0} = image(λi:num. fst(b(i)), {i:num | i < n})",
			Simp(Fwd(set_basic.Extension), Fwd(set_basic.InImage)),
			Derive(func(c *Argument) {
				x := c.FixAs[Nat]("x")
				c.Iff()
				c.Forward(
					"a marked vertex holds a terminal",
					func(d *Argument, marked Fact) {
						i, at := d.ObtainAs[Nat](
							"x holds a terminal",
							"∃i:num. i < n ∧ b(i) = (x, 0)",
							By(marked, holds.At(x)))
						d.Take(i)
						d.Show(
							"x is the vertex of terminal i",
							ByArith(at, pairs.Fst.At(x, zero)))
					})
				c.Backward(
					"the vertex of a terminal is marked",
					func(d *Argument, image Fact) {
						i, at := d.UnpackAs[Nat](image, "i")
						d.Show(
							"its mark is its index plus one",
							ByArith(at, sits.At(i)))
					})
			}))
		apart := a.Have(
			"distinct terminals sit at distinct vertices, marked with their distinct indices plus one",
			"injective_on({i:num | i < n}, λi:num. fst(b(i)))",
			Simp(Fwd(functions.InjectiveOnDef)),
			Derive(func(c *Argument) {
				x, y := c.FixAs[Nat]("x"), c.FixAs[Nat]("y")
				same := c.Assume()
				c.Show(
					"their marks are their indices plus one",
					ByArith(same, sits.At(x), sits.At(y)))
			}))
		count := a.Have(
			"so n vertices are marked",
			"card({v:num | v ∈ V ∧ ρ(v) ≠ 0}) = n",
			vertices.Rw(),
			ByArith(
				GroupPremises(
					apart, num_segment.FiniteBelowStrict.At(n), cardinality.CardImageInj.At(terminals, indices)),
				num_segment.CardBelowStrict.At(n)))
		opens := a.Have(
			"port 0 of a marked vertex is a terminal, an open dart",
			"∀v:num. v ∈ V ∧ ρ(v) ≠ 0 ⇒ σ((v, 0)) = (v, 0)",
			Derive(func(c *Argument) {
				v := c.FixAs[Nat]("v")
				marked := c.Assume()
				_, at := c.ObtainAs[Nat](
					"v holds a terminal",
					"∃i:num. i < n ∧ b(i) = (v, 0)",
					By(marked, holds.At(v)))
				c.Show(
					"the boundary lies among the open darts",
					BySets(at, parts[4], port_map.PortBoundaryDef.At(n, b), port_map.PortOpenDef.At(V, σ)))
			}))
		a.Show(
			"the four facts about the marks",
			By(one, bounded, count, opens))
	}),
})}

// PanelFromMarks — marks that list the terminals of a patch: on a connected
// port map whose marks are at most n, with port 0 of every marked vertex open,
// every index below n the mark of a vertex less one and the marked vertices
// carrying distinct marks, the terminal of index i chosen at port 0 of a vertex
// marked i + 1 lists n terminals that make V, σ, n a patch, every marked vertex
// holding one. The marked vertex holding a mark is the chosen one, the marks
// being distinct; distinct indices choose distinct vertices; and a terminal,
// port 0 of a marked vertex, is an open dart.
var PanelFromMarks = panelFromMarksThm{family.Add(registry.ProofEntry{
	Name: "PanelFromMarks",
	Key:  "prop_925bb99f14a59d84",
	Build: family.Theorem(Statement{
		Binders: "∀n:num. ∀V:set(num). ∀σ:(prod(num, num) → prod(num, num)). ∀ρ:(num → num).",
		Hypotheses: []string{
			"port_map_on(V, σ)",
			"graph_connected(V, port_simple(σ))",
			"0 < n",
			"∀v:num. v ∈ V ⇒ ρ(v) ≤ n",
			"∀v:num. v ∈ V ∧ ρ(v) ≠ 0 ⇒ σ((v, 0)) = (v, 0)",
			"∀i:num. i < n ⇒ ∃v:num. v ∈ V ∧ ρ(v) = i + 1",
			"injective_on({v:num | v ∈ V ∧ ρ(v) ≠ 0}, ρ)",
		},
		Conclusion: "∃b:(num → prod(num, num)). port_marked(V, n, ρ, b) ∧ port_patch(V, σ, n, b)",
	}, func(
		a *Argument,
		n *Expr[Nat],
		V *Expr[Set[Nat]],
		σ *Arrow[portDart, portDart],
		ρ *Arrow[Nat, Nat],
		portMap, connected, positive, bounded, opens, each, distinct Fact,
	) {
		b, chosen := a.LetAs[Fun[Nat, portDart]]("b", "λi:num. (εv:num. v ∈ V ∧ ρ(v) = i + 1, 0)")
		zero := a.TermAs[Nat]("0")
		terminal := a.Have(
			"the terminal of index i sits at port 0 of the chosen vertex marked i + 1",
			"∀i:num. i < n ⇒ fst(b(i)) ∈ V ∧ ρ(fst(b(i))) = i + 1 ∧ snd(b(i)) = 0",
			Derive(func(c *Argument) {
				i := c.FixAs[Nat]("i")
				less := c.Assume()
				vertex, picked := c.ObtainChosen(
					"index i is the mark of a vertex, less one",
					"∃v:num. v ∈ V ∧ ρ(v) = i + 1",
					less,
					each.At(i))
				c.Show(
					"b(i) is the chosen vertex at port 0",
					ByArith(picked, chosen, At(pairs.Fst, vertex, zero), At(pairs.Snd, vertex, zero)))
			}))
		marks := a.TermAs[Set[Nat]]("{v:num | v ∈ V ∧ ρ(v) ≠ 0}")
		holds := a.Have(
			"every marked vertex holds the terminal of its mark less one",
			"∀v:num. v ∈ V ∧ ρ(v) ≠ 0 ⇒ ∃i:num. i < n ∧ b(i) = (v, 0)",
			Derive(func(c *Argument) {
				v := c.FixAs[Nat]("v")
				marked := c.Assume()
				i := c.TermAs[Nat]("ρ(v) - 1")
				index := c.Have(
					"ρ(v) − 1 is an index below n",
					"ρ(v) - 1 < n ∧ ρ(v) - 1 + 1 = ρ(v)",
					ByArith(marked, bounded.At(v)))
				sits := c.Have(
					"the terminal of that index sits at v, the one marked vertex with its mark",
					"fst(b(ρ(v) - 1)) = v",
					ByArith(terminal.At(i), index, marked, distinct, functions.InjectiveOnDef.At(marks, ρ)))
				c.Take(i)
				c.Show(
					"and at port 0",
					By(sits, index, terminal.At(i), pairs.PairEta.At(c.TermAs[portDart]("b(ρ(v) - 1)"))))
			}))
		apart := a.Have(
			"distinct indices choose vertices with distinct marks",
			"injective_on({i:num | i < n}, b)",
			Simp(Fwd(functions.InjectiveOnDef)),
			Derive(func(c *Argument) {
				x, y := c.FixAs[Nat]("x"), c.FixAs[Nat]("y")
				same := c.Assume()
				c.Show(
					"the marks of their vertices are their indices plus one",
					ByArith(same, terminal.At(x), terminal.At(y)))
			}))
		openDarts := a.Have(
			"each terminal is an open dart of V",
			"∀i:num. i < n ⇒ b(i) ∈ port_darts(V) ∧ σ(b(i)) = b(i)",
			Derive(func(c *Argument) {
				i := c.FixAs[Nat]("i")
				less := c.Assume()
				dart := c.TermAs[portDart]("b(i)")
				c.Show(
					"it is port 0 of a marked vertex",
					ByArith(
						less,
						terminal.At(i),
						opens.At(c.TermAs[Nat]("fst(b(i))")),
						pairs.PairEta.At(dart),
						port_map.PortDartMember.At(V, dart)))
			}))
		boundary := a.Have(
			"so the boundary lies among the open darts",
			"port_boundary(n, b) ⊆ port_open(V, σ)",
			BySets(openDarts, port_map.PortBoundaryDef.At(n, b), port_map.PortOpenDef.At(V, σ)))
		a.Take(b)
		a.Show(
			"b lists the terminals of a patch",
			By(
				terminal,
				holds,
				portMap,
				connected,
				positive,
				apart,
				boundary,
				At(panel_certificate.PortMarkedDef, V, n, ρ, b),
				port_map.PortPatchDef.At(V, σ, n, b)))
	}),
})}

// PanelMarkLabel — when the terminals b sit at port 0 of vertices of V whose
// marks ρ are their indices plus one, and every marked vertex holds one, the
// panel label of a vertex of V is its name plus M times its mark: the digit
// of port 0 sums the indices plus one of the terminals there, the one index
// ρ(v) − 1 or none, and the other ports hold no terminal.
var PanelMarkLabel = panelMarkLabelThm{family.Add(registry.ProofEntry{
	Name: "PanelMarkLabel",
	Key:  "prop_b686d49f4b397669",
	Build: family.Theorem(Statement{
		Binders: "∀M n:num. ∀V:set(num). ∀b:(num → prod(num, num)). ∀p ρ:(num → num). ∀v:num.",
		Hypotheses: []string{
			"port_marked(V, n, ρ, b)",
			"v ∈ V",
		},
		Conclusion: "«label»(v) = p(v) + M * ρ(v)",
	}, func(
		a *Argument,
		M, n *Expr[Nat],
		V *Expr[Set[Nat]],
		b *Arrow[Nat, portDart],
		p, ρ *Arrow[Nat, Nat],
		v *Expr[Nat],
		markedF, inV Fact,
	) {
		marks := a.Conjuncts(
			a.Unfolded(markedF, panel_certificate.PortMarkedDef),
			"each terminal sits at port 0 of a vertex marked with its index plus one",
			"each marked vertex holds a terminal at port 0")
		terminals, marked := marks[0], marks[1]
		digits := a.Have(
			"the digit of each port of v is its mark at port 0 and 0 at the others",
			"∀j:num. «at»(v, j) = COND(j = 0, ρ(v), 0)",
			Derive(func(c *Argument) {
				c.FixAs[Nat]("j")
				c.Cases(c.TermAs[Bool]("j = 0 ∧ ρ(v) ≠ 0"))
				c.When(
					"a marked vertex holds a terminal at port 0",
					func(d *Argument, held Fact) {
						m, atM := d.ObtainAs[Nat](
							"v holds the terminal of some index m",
							"∃m:num. m < n ∧ b(m) = (v, 0)",
							By(inV, held, marked.At(v)))
						only := d.Have(
							"every terminal at (v, j) has the index m",
							"∀k:num. k < n ∧ b(k) = (v, j) ⇒ k = m",
							Derive(func(e *Argument) {
								k := e.FixAs[Nat]("k")
								at := e.Assume()
								e.Show(
									"both indices are the mark of v less one",
									ByArith(atM, at, terminals.At(m), terminals.At(k), pairs.Fst))
							}))
						single := d.Have(
							"the terminals at (v, j) are m alone",
							"{i:num | i < n ∧ b(i) = (v, j)} = insert(m, ∅)",
							BySets(only, atM, held))
						mark := d.Have(
							"the mark of v is m + 1",
							"ρ(v) = m + 1",
							ByArith(atM, terminals.At(m), pairs.Fst))
						one := d.Have(
							"a sum over the one index m",
							"nat_sum(insert(m, ∅), λi:num. i + 1) = (m + 1) + nat_sum(∅, λi:num. i + 1) ∧ "+
								"nat_sum(∅, λi:num. i + 1) = 0",
							By(
								nat_sum.Clauses,
								finite_set.FiniteRules,
								d.Have(
									"nothing lies in the empty set",
									"m ∉ ∅",
									BySets())))
						d.Do(single.Rw())
						d.Show(
							"so the digit is m + 1, the mark",
							ByArith(held, mark, one))
					})
				c.Otherwise(
					"no terminal lies at (v, j)",
					func(d *Argument, none Fact) {
						absent := d.Have(
							"no index names (v, j): it would be port 0 of a marked vertex",
							"∀i:num. ¬(i < n ∧ b(i) = (v, j))",
							Derive(func(e *Argument) {
								i := e.FixAs[Nat]("i")
								e.Show(
									"the terminals sit at port 0 of vertices marked with their index plus one",
									ByArith(none, terminals.At(i), pairs.Fst, pairs.Snd))
							}))
						empty := d.Have(
							"the terminals at (v, j) are none",
							"{i:num | i < n ∧ b(i) = (v, j)} = ∅",
							BySets(absent))
						d.Do(empty.Rw())
						d.Show(
							"the empty sum is 0",
							ByArith(none, nat_sum.Clauses))
					})
			}))
		clause := a.Have(
			"one more index adds its term",
			"∀f:(num → num). ∀k:num. nat_sum({j:num | j < suc(k)}, f) = nat_sum({j:num | j < k}, f) + f(k)",
			By(nat_sum.BelowClauses))
		term := a.TermAs[Fun[Nat, Nat]]("λj:num. (n + 1) ^ j * «at»(v, j)")
		sum := a.Have(
			"the four ports contribute the mark at port 0 alone",
			"nat_sum({j:num | j < 4}, λj:num. (n + 1) ^ j * «at»(v, j)) = ρ(v)",
			ByArith(
				clause.At(term, a.TermAs[Nat]("0")),
				clause.At(term, a.TermAs[Nat]("1")),
				clause.At(term, a.TermAs[Nat]("2")),
				clause.At(term, a.TermAs[Nat]("3")),
				digits.At(a.TermAs[Nat]("0")),
				digits.At(a.TermAs[Nat]("1")),
				digits.At(a.TermAs[Nat]("2")),
				digits.At(a.TermAs[Nat]("3")),
				nat_sum.BelowClauses))
		a.Show(
			"the label is the name plus M times the mark",
			By(sum, At(panel_certificate.PanelLabelDef, M, n, b, p, v)))
	}),
})}

// PanelChainNext — on a port map whose labels pass the run and chain tests at
// every port, the run after a terminal ends at a terminal of the next index:
// the dart after a terminal of digit d has kind 1 and tag d mod n; a dart of
// kind 1 off the boundary has a positive height and hands its kind and tag to
// the next dart of its run, one height lower, so the run reaches a dart on the
// boundary, whose digit is its tag plus one.
var PanelChainNext = panelChainNextThm{family.Add(registry.ProofEntry{
	Name: "PanelChainNext",
	Key:  "prop_1e95da23bf342317",
	Build: family.Theorem(Statement{
		Binders: "∀M n L W Γ:num. " +
			"∀V:set(num). " +
			"∀σ:(prod(num, num) → prod(num, num)). " +
			"∀a z:(num → num). " +
			"∀u j:num.",
		Hypotheses: []string{
			"port_map_on(V, σ)",
			"∀v k:num. " +
				"    v ∈ V ∧ k < 4 ⇒ «run»(a(v), z(v), z(«far»(v, k)), k, snd(σ((v, k)))) ∧ «chain»(a(v), z(v), k)",
			"u ∈ V",
			"j < 4",
			"«digit»(a(u), j) ≠ 0",
		},
		Conclusion: "∃w k:num. w ∈ V ∧ k < 4 ∧ «digit»(a(w), k) = rem(«digit»(a(u), j), n) + 1",
	}, func(
		arg *Argument,
		M, n, L, W, Γ *Expr[Nat],
		V *Expr[Set[Nat]],
		σ *Arrow[portDart, portDart],
		a, z *Arrow[Nat, Nat],
		u, j *Expr[Nat],
		portMap, tests, inV, port, terminal Fact,
	) {
		runs := arg.Have(
			"the run test holds at every port",
			"∀v k:num. v ∈ V ∧ k < 4 ⇒ «run»(a(v), z(v), z(«far»(v, k)), k, snd(σ((v, k))))",
			Derive(func(b *Argument) {
				v, k := b.FixAs[Nat]("v"), b.FixAs[Nat]("k")
				at := b.Assume()
				b.Show(
					"read the tests at the port",
					By(at, tests.At(v, k)))
			}))
		walk := arg.Have(
			"a dart of kind 1 keeps its tag along its run until it meets the boundary",
			Statement{
				Binders: "∀h v k:num.",
				Hypotheses: []string{
					"v ∈ V",
					"k < 4",
					"«kind»(z(v), k) = 1",
					"«height»(z(v), k) = h",
				},
				Conclusion: "∃w i:num. w ∈ V ∧ i < 4 ∧ «digit»(a(w), i) ≠ 0 ∧ «tag»(z(w), i) = «tag»(z(v), k)",
			},
			Derive(func(b *Argument) {
				b.Induct("h")
				b.Base(
					"a dart of kind 1 and height 0 lies on the boundary",
					func(c *Argument) {
						v, k := c.FixAs[Nat]("v"), c.FixAs[Nat]("k")
						given := c.Assume()
						c.Take(v)
						c.Take(k)
						c.Show(
							"off the boundary height 0 would force kind 0",
							ByArith(given, runs.At(v, k)))
					})
				b.Step(
					"off the boundary the run hands kind and tag one height down",
					func(c *Argument, ih Fact) {
						v, k := c.FixAs[Nat]("v"), c.FixAs[Nat]("k")
						given := c.Assume()
						c.Cases(c.TermAs[Bool]("«digit»(a(v), k) = 0"))
						c.When(
							"off the boundary the run goes on",
							func(d *Argument, off Fact) {
								next := d.Have(
									"the next dart lies in V with kind 1, height h and the same tag",
									"«far»(v, k) ∈ V ∧ "+
										"rem(snd(σ((v, k))) + 1, 4) < 4 ∧ "+
										"«kind»(z(«far»(v, k)), rem(snd(σ((v, k))) + 1, 4)) = 1 ∧ "+
										"«height»(z(«far»(v, k)), rem(snd(σ((v, k))) + 1, 4)) = h ∧ "+
										"«tag»(z(«far»(v, k)), rem(snd(σ((v, k))) + 1, 4)) = «tag»(z(v), k)",
									ByArith(off, given, portMap, runs.At(v, k), port_map.PortMapDart.At(V, σ, v, k)))
								d.Show(
									"the induction hypothesis at the next dart",
									By(next, ih.At(d.TermAs[Nat]("«far»(v, k)"), d.TermAs[Nat]("rem(snd(σ((v, k))) + 1, 4)"))))
							})
						c.Otherwise(
							"on the boundary the dart itself is the end",
							func(d *Argument, on Fact) {
								d.Take(v)
								d.Take(k)
								d.Show(
									"its digit is not 0",
									By(on, given))
							})
					})
			}))
		after := arg.TermAs[Nat]("rem(j + 1, 4)")
		next := arg.Have(
			"the dart after the terminal has kind 1 and the terminal's digit mod n as its tag",
			"rem(j + 1, 4) < 4 ∧ "+
				"«kind»(z(u), rem(j + 1, 4)) = 1 ∧ "+
				"«tag»(z(u), rem(j + 1, 4)) = rem(«digit»(a(u), j), n)",
			ByArith(terminal, port, inV, tests.At(u, j)))
		w, k, end := arg.Obtain2As[Nat, Nat](
			"its run meets the boundary at a dart with that tag",
			"∃w k:num. w ∈ V ∧ k < 4 ∧ «digit»(a(w), k) ≠ 0 ∧ «tag»(z(w), k) = rem(«digit»(a(u), j), n)",
			By(inV, next, walk.At(arg.TermAs[Nat]("«height»(z(u), rem(j + 1, 4))"), u, after)))
		arg.Take(w)
		arg.Take(k)
		arg.Show(
			"a dart on the boundary has its tag plus one as its digit",
			ByArith(end, runs.At(w, k)))
	}),
})}

// PanelMarksEach — on a port map whose vertices carry names p below M and
// marks ρ at most n, n of them marked and one marked 1, labels that pass
// the run and chain tests over the input p + Mρ give every index below n to
// exactly one vertex. The label p(v) + Mρ(v) has the mark as its digit at
// port 0 and 0 at the other ports, so the run after a terminal of mark k < n
// ends at a terminal of mark k + 1 (PanelChainNext): from the vertex marked 1
// every mark 1, …, n is reached, and the n marked vertices, taking the n
// values, take each once.
var PanelMarksEach = panelMarksEachThm{family.Add(registry.ProofEntry{
	Name: "PanelMarksEach",
	Key:  "prop_19132cf6c34fbff8",
	Build: family.Theorem(Statement{
		Binders: "∀M n L W Γ:num. " +
			"∀V:set(num). " +
			"∀σ:(prod(num, num) → prod(num, num)). " +
			"∀ρ p z:(num → num).",
		Hypotheses: []string{
			"port_map_on(V, σ)",
			"∀v:num. v ∈ V ⇒ p(v) < M",
			"∀v:num. v ∈ V ⇒ ρ(v) ≤ n",
			"card({v:num | v ∈ V ∧ ρ(v) ≠ 0}) = n",
			"∃v:num. v ∈ V ∧ ρ(v) = 1",
			"∀v k:num. " +
				"    v ∈ V ∧ k < 4 ⇒ " +
				"    «run»(p(v) + M * ρ(v), z(v), z(«far»(v, k)), k, snd(σ((v, k)))) ∧ " +
				"    «chain»(p(v) + M * ρ(v), z(v), k)",
		},
		Conclusion: "(∀i:num. i < n ⇒ ∃v:num. v ∈ V ∧ ρ(v) = i + 1) ∧ " +
			"injective_on({v:num | v ∈ V ∧ ρ(v) ≠ 0}, ρ)",
	}, func(
		a *Argument,
		M, n, L, W, Γ *Expr[Nat],
		V *Expr[Set[Nat]],
		σ *Arrow[portDart, portDart],
		ρ, p, z *Arrow[Nat, Nat],
		portMap, below, small, count, root, tests Fact,
	) {
		finiteV := a.Conjuncts(
			a.Unfolded(portMap, port_map.PortMapOnDef),
			"V is finite",
			"σ fixes what is not a dart",
			"σ is an involution of the darts")[0]
		digits := a.Have(
			"the label p(v) + Mρ(v) has the mark as its digit at port 0 and 0 at the other ports",
			"∀v j:num. v ∈ V ⇒ «digit»(p(v) + M * ρ(v), j) = COND(j = 0, ρ(v), 0)",
			Derive(func(b *Argument) {
				v := b.FixAs[Nat]("v")
				b.FixAs[Nat]("j")
				inV := b.Assume()
				bounds := b.Have(
					"the name is below M and the mark at most n",
					"p(v) < M ∧ ρ(v) ≤ n",
					By(inV, below.At(v), small.At(v)))
				mark := b.TermAs[Nat]("ρ(v)")
				quotient := b.Have(
					"the quotient of the label by M is the mark",
					"div(p(v) + M * ρ(v), M) = ρ(v)",
					ByArith(bounds, nat_div_mod.DivUniq.At(b.TermAs[Nat]("p(v) + M * ρ(v)"), M, mark, p.Apply(v))))
				b.Do(quotient.Rw())
				b.Cases(b.TermAs[Bool]("j = 0"))
				b.When(
					"at port 0 the digit is the mark itself, a digit below n + 1",
					func(c *Argument, zero Fact) {
						c.Show(
							"the mark is its own remainder",
							ByArith(
								zero,
								bounds,
								nat_div_mod.DigitZero.At(c.TermAs[Nat]("n + 1"), mark),
								nat_div_mod.ModUniq.At(mark, c.TermAs[Nat]("n + 1"), c.TermAs[Nat]("0"), mark)))
					})
				b.Otherwise(
					"at another port the digit is a digit of the mark's quotient, 0",
					func(c *Argument, other Fact) {
						before := c.TermAs[Nat]("j - 1")
						c.Show(
							"the mark is below the base",
							ByArith(
								other,
								bounds,
								nat_div_mod.DigitShift.At(c.TermAs[Nat]("n + 1"), c.TermAs[Nat]("1"), mark, before),
								nat_div_mod.DivUniq.At(mark, c.TermAs[Nat]("(n + 1) ^ 1"), c.TermAs[Nat]("0"), mark),
								nat_div_mod.ZeroDigit.At(c.TermAs[Nat]("n + 1"), before)))
					})
			}))
		next := a.Have(
			"a terminal of mark below n is followed along the boundary by a terminal of the next mark",
			"∀v:num. v ∈ V ∧ 0 < ρ(v) ∧ ρ(v) < n ⇒ ∃w:num. w ∈ V ∧ ρ(w) = ρ(v) + 1",
			Derive(func(b *Argument) {
				v := b.FixAs[Nat]("v")
				terminal := b.Assume()
				w, k, end := b.Obtain2As[Nat, Nat](
					"the run after port 0 of v ends at a dart whose digit is the next index",
					"∃w k:num. w ∈ V ∧ k < 4 ∧ «digit»(p(w) + M * ρ(w), k) = rem(«digit»(p(v) + M * ρ(v), 0), n) + 1",
					ByArith(
						portMap,
						tests,
						terminal,
						digits.At(v, b.TermAs[Nat]("0")),
						At(
							PanelChainNext,
							M,
							n,
							L,
							W,
							Γ,
							V,
							σ,
							b.TermAs[Fun[Nat, Nat]]("λv:num. p(v) + M * ρ(v)"),
							z,
							v,
							b.TermAs[Nat]("0"))))
				b.Take(w)
				b.Show(
					"a nonzero digit is the mark at port 0",
					ByArith(
						end,
						terminal,
						digits.At(w, k),
						digits.At(v, b.TermAs[Nat]("0")),
						nat_div_mod.ModUniq.At(ρ.Apply(v), n, b.TermAs[Nat]("0"), ρ.Apply(v))))
			}))
		each := a.Have(
			"every index below n is the mark of a vertex, plus one",
			"∀i:num. i < n ⇒ ∃v:num. v ∈ V ∧ ρ(v) = i + 1",
			Derive(func(b *Argument) {
				b.Induct("i")
				b.Base(
					"index 0 is the mark 1 of the root",
					By(root))
				b.Step(
					"the next index follows the vertex of the previous one",
					func(c *Argument, ih Fact) {
						bound := c.Assume()
						v, previous := c.ObtainAs[Nat](
							"the previous index is the mark of a vertex",
							"∃v:num. v ∈ V ∧ ρ(v) = i + 1",
							ByArith(bound, ih))
						guard := c.Have(
							"that vertex is a terminal of mark below n",
							"v ∈ V ∧ 0 < ρ(v) ∧ ρ(v) < n",
							ByArith(previous, bound))
						w, follows := c.UnpackAs[Nat](GroupPremises(guard, next.At(v)), "w")
						c.Take(w)
						c.Show(
							"its mark is one more",
							ByArith(follows, previous))
					})
			}))
		marks := a.Have(
			"the marks of the terminals are exactly 1, …, n",
			"image(ρ, {v:num | v ∈ V ∧ ρ(v) ≠ 0}) = 1 .. n",
			Simp(Fwd(set_basic.Extension)),
			Derive(func(b *Argument) {
				b.FixAs[Nat]("x")
				b.Do(Simp(Fwd(set_basic.InImage), Fwd(num_segment.Membership)))
				b.Iff()
				b.Forward(
					"a terminal's mark lies between 1 and n",
					func(c *Argument, image Fact) {
						t, at := c.UnpackAs[Nat](image, "t")
						c.Show(
							"a nonzero mark is at least 1, and marks are at most n",
							ByArith(at, small.At(t)))
					})
				b.Backward(
					"each of 1, …, n is a terminal's mark",
					func(c *Argument, inRange Fact) {
						index := c.Have(
							"x − 1 is an index below n",
							"x - 1 < n ∧ x - 1 + 1 = x",
							ByArith(inRange))
						t, at := c.UnpackAs[Nat](GroupPremises(index, each.At(c.TermAs[Nat]("x - 1"))), "t")
						c.Take(t)
						c.Show(
							"its mark is x, not 0",
							ByArith(inRange, index, at))
					})
			}))
		terminals := a.TermAs[Set[Nat]]("{v:num | v ∈ V ∧ ρ(v) ≠ 0}")
		a.Show(
			"n terminals taking the n marks 1, …, n take each once",
			By(
				each,
				marks,
				count,
				GroupPremises(finiteV, finite_set.FiniteRestrict.At(V, a.TermAs[Set[Nat]]("λv:num. ρ(v) ≠ 0"))),
				num_segment.CardFromOne.At(n),
				cardinality.ImageImpInjectiveGen.At(terminals, a.TermAs[Set[Nat]]("1 .. n"), ρ)))
	}),
})}
