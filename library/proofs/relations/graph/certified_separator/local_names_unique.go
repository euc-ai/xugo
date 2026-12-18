package certified_separator

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/iterate/nat/nat_sum"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_div_mod"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/relations/graph/port_map"
	"github.com/euc-ai/xugo/library/proofs/relations/well_founded"
	"github.com/euc-ai/xugo/library/registry"
)

// TreeLabelsUnique — two labelings that pass the radius-one tree checks are
// equal. Following one labeling's parent ports from a vertex reaches a vertex
// of depth 0, and root and size do not change along the way under either
// labeling; at that vertex the first labeling's root is the vertex's name and
// the second's is at most it, so the roots agree. Depths agree by induction on
// depth along the parent ports, ports because both name the first port one
// level up, totals by induction downwards from the deepest level, and sizes
// because at a root the size is the total. Off V both labelings vanish.
var TreeLabelsUnique = treeLabelsUniqueThm{family.Add(registry.ProofEntry{
	Name: "TreeLabelsUnique",
	Key:  "prop_1aadd67efe4dca5f",
	Build: family.Sections(Statement{
		Binders: "∀V:set(num). " +
			"∀σ:(prod(num, num) → prod(num, num)). " +
			"∀p:(num → num). " +
			"∀A B:num. " +
			"∀y z:(num → num).",
		Hypotheses: []string{
			"port_map_on(V, σ)",
			"0 < B",
			"port_checks(V, σ, p, A, port_tree_test(B), y)",
			"port_checks(V, σ, p, A, port_tree_test(B), z)",
		},
		Conclusion: "y = z",
		Abbrev: Abbrev{
			{Name: "root", Text: "λx:num. rem(div(x, B), B)"},
			{Name: "depth", Text: "λx:num. rem(div(div(x, B), B), B)"},
			{Name: "port", Text: "λx:num. rem(div(div(div(x, B), B), B), B)"},
			{Name: "total", Text: "λx:num. div(div(div(div(x, B), B), B), B)"},
			{Name: "far", Text: "λu i:num. fst(σ((u, i)))"},
			{Name: "up", Text: "λx:(num → num). λw:num. «far»(w, «port»(x(w)))"},
			{
				Name: "end",
				Text: "λw:num. ∃v:num. " +
					"    v ∈ V ∧ " +
					"    «depth»(y(v)) = 0 ∧ " +
					"    «root»(y(v)) = «root»(y(w)) ∧ " +
					"    «root»(z(v)) = «root»(z(w)) ∧ " +
					"    rem(y(v), B) = rem(y(w), B) ∧ " +
					"    rem(z(v), B) = rem(z(w), B)",
			},
			{
				Name: "passes",
				Text: "λx:(num → num). ∀u:num. " +
					"    u ∈ V ⇒ " +
					"    port_tree_test(B, " +
					"        p(u), " +
					"        x(u), " +
					"        λi:num. snd(σ((u, i))), " +
					"        λi:num. p(«far»(u, i)), " +
					"        λi:num. x(«far»(u, i)))",
			},
			{
				Name: "child",
				Text: "λx:(num → num). λu i:num. " +
					"    COND(p(«far»(u, i)) ≠ p(u) ∧ " +
					"        «depth»(x(«far»(u, i))) = «depth»(x(u)) + 1 ∧ " +
					"        «port»(x(«far»(u, i))) = snd(σ((u, i))), " +
					"        «total»(x(«far»(u, i))), " +
					"        0)",
			},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		// Following y's parent ports from u reaches a vertex of y-depth 0 with
		// the same root and size as u under y and under z.
		walk := ctx.Lemma(Statement{
			Binders: "∀V:set(num). " +
				"∀σ:(prod(num, num) → prod(num, num)). " +
				"∀p:(num → num). " +
				"∀B:num. " +
				"∀y z:(num → num). " +
				"∀u:num.",
			Hypotheses: []string{
				"∀w i:num. w ∈ V ∧ i < 4 ⇒ «far»(w, i) ∈ V",
				"«passes»(y)",
				"«passes»(z)",
				"u ∈ V",
			},
			Conclusion: "∃v:num. " +
				"    v ∈ V ∧ " +
				"    «depth»(y(v)) = 0 ∧ " +
				"    «root»(y(v)) = «root»(y(u)) ∧ " +
				"    «root»(z(v)) = «root»(z(u)) ∧ " +
				"    rem(y(v), B) = rem(y(u), B) ∧ " +
				"    rem(z(v), B) = rem(z(u), B)",
		}, func(
			a *Argument,
			V *Expr[Set[Nat]],
			σ *Arrow[Prod[Nat, Nat], Prod[Nat, Nat]],
			p *Arrow[Nat, Nat],
			B *Expr[Nat],
			y, z *Arrow[Nat, Nat],
			u *Expr[Nat],
			nbr, passY, passZ, uIn Fact,
		) {
			parentOf := a.Have(
				"below y's root, w's parent port leads one level up to "+
					"a vertex with the root and size of w under y and under z",
				Statement{
					Binders: "∀w:num.",
					Hypotheses: []string{
						"w ∈ V",
						"¬(«depth»(y(w)) = 0)",
					},
					Conclusion: "«up»(y, w) ∈ V ∧ " +
						"«depth»(y(«up»(y, w))) + 1 = «depth»(y(w)) ∧ " +
						"«root»(y(«up»(y, w))) = «root»(y(w)) ∧ " +
						"rem(y(«up»(y, w)), B) = rem(y(w), B) ∧ " +
						"«root»(z(«up»(y, w))) = «root»(z(w)) ∧ " +
						"rem(z(«up»(y, w)), B) = rem(z(w), B)",
				},
				Derive(func(b *Argument) {
					w := b.FixAs[Nat]()
					given := b.Assume()
					deep := b.Have(
						"the depth of w is positive",
						"0 < «depth»(y(w))",
						ByArith(given))
					up := b.Have(
						"w names a port one level up",
						"«port»(y(w)) < 4 ∧ "+
							"p(«far»(w, «port»(y(w)))) ≠ p(w) ∧ "+
							"«depth»(y(«far»(w, «port»(y(w))))) + 1 = «depth»(y(w))",
						By(deep, given, passY.At(w), PortTreeTestDef))
					b.Show(
						"the vertex behind it lies in V and carries the root and size of w under y and under z",
						By(given, up, nbr.At(w, b.TermAs[Nat]("«port»(y(w))")), passY.At(w), passZ.At(w), PortTreeTestDef))
				}))
			atRoots := a.Have(
				"a vertex of depth 0 is its own end",
				"∀w:num. w ∈ V ∧ «depth»(y(w)) = 0 ⇒ «end»(w)",
				Derive(func(b *Argument) {
					w := b.FixAs[Nat]()
					top := b.Assume()
					b.Take(w)
					b.Show(
						"nothing changes",
						By(top))
				}))
			passesUp := a.Have(
				"a vertex below the root ends where its parent ends",
				"∀w:num. w ∈ V ∧ ¬(«depth»(y(w)) = 0) ∧ «end»(«up»(y, w)) ⇒ «end»(w)",
				Derive(func(b *Argument) {
					w := b.FixAs[Nat]()
					given := b.Conjuncts(
						b.Assume(),
						"w lies in V",
						"w lies below the root",
						"the parent of w has an end")
					v, end := b.Unpack(given[2], "v")
					b.Take(v)
					b.Show(
						"the end reached from the parent serves w",
						By(given[0], given[1], end, parentOf.At(w)))
				}))
			a.Show(
				"by induction along y's parent pointers",
				By(
					uIn,
					parentOf,
					atRoots,
					passesUp,
					well_founded.ParentInduction.At(
						V,
						a.TermAs[Set[Nat]]("λw:num. «depth»(y(w)) = 0"),
						a.TermAs[Fun[Nat, Nat]]("«up»(y)"),
						a.TermAs[Fun[Nat, Nat]]("λw:num. «depth»(y(w))"),
						a.TermAs[Set[Nat]]("«end»"),
						u)))
		})
		// The root that z records at u is at most the one y records.
		rootsBelow := ctx.Lemma(Statement{
			Binders: "∀V:set(num). " +
				"∀σ:(prod(num, num) → prod(num, num)). " +
				"∀p:(num → num). " +
				"∀B:num. " +
				"∀y z:(num → num). " +
				"∀u:num.",
			Hypotheses: []string{
				"∀w i:num. w ∈ V ∧ i < 4 ⇒ «far»(w, i) ∈ V",
				"«passes»(y)",
				"«passes»(z)",
				"u ∈ V",
			},
			Conclusion: "«root»(z(u)) ≤ «root»(y(u))",
		}, func(
			a *Argument,
			V *Expr[Set[Nat]],
			σ *Arrow[Prod[Nat, Nat], Prod[Nat, Nat]],
			p *Arrow[Nat, Nat],
			B *Expr[Nat],
			y, z *Arrow[Nat, Nat],
			u *Expr[Nat],
			nbr, passY, passZ, uIn Fact,
		) {
			v, end := a.Unpack(GroupPremises(nbr, passY, passZ, uIn, At(walk, V, σ, p, B, y, z, u)), "v")
			a.Show(
				"at the end v, y's root is the name of v and z's is at most it",
				By(end, passY.At(v), passZ.At(v), PortTreeTestDef))
		})
		// With the roots agreeing, the depth that y records at u is at most the
		// one z records: by induction on z's depth along z's parent ports.
		depthsBelow := ctx.Lemma(Statement{
			Binders: "∀V:set(num). " +
				"∀σ:(prod(num, num) → prod(num, num)). " +
				"∀p:(num → num). " +
				"∀B:num. " +
				"∀y z:(num → num). " +
				"∀u:num.",
			Hypotheses: []string{
				"∀w i:num. w ∈ V ∧ i < 4 ⇒ «far»(w, i) ∈ V",
				"«passes»(y)",
				"«passes»(z)",
				"∀w:num. w ∈ V ⇒ «root»(y(w)) = «root»(z(w))",
				"u ∈ V",
			},
			Conclusion: "«depth»(y(u)) ≤ «depth»(z(u))",
		}, func(
			a *Argument,
			V *Expr[Set[Nat]],
			σ *Arrow[Prod[Nat, Nat], Prod[Nat, Nat]],
			p *Arrow[Nat, Nat],
			B *Expr[Nat],
			y, z *Arrow[Nat, Nat],
			u *Expr[Nat],
			nbr, passY, passZ, roots, uIn Fact,
		) {
			top := a.Have(
				"a vertex of z-depth 0 is named by the common root, so has y-depth 0",
				"∀w:num. w ∈ V ∧ «depth»(z(w)) = 0 ⇒ «depth»(y(w)) = 0",
				Derive(func(b *Argument) {
					w := b.FixAs[Nat]()
					zero := b.Assume()
					b.Show(
						"both tests read the root at w",
						By(zero, roots.At(w), passY.At(w), passZ.At(w), PortTreeTestDef))
				}))
			parentOf := a.Have(
				"below z's root, z's parent port of w leads one "+
					"z-level up, and y's depth drops by at most one to w",
				Statement{
					Binders: "∀w:num.",
					Hypotheses: []string{
						"w ∈ V",
						"¬(«depth»(z(w)) = 0)",
					},
					Conclusion: "«up»(z, w) ∈ V ∧ " +
						"«depth»(z(«up»(z, w))) + 1 = «depth»(z(w)) ∧ " +
						"«depth»(y(w)) ≤ «depth»(y(«up»(z, w))) + 1",
				},
				Derive(func(b *Argument) {
					w := b.FixAs[Nat]()
					given := b.Assume()
					deep := b.Have(
						"the z-depth of w is positive",
						"0 < «depth»(z(w))",
						ByArith(given))
					b.Show(
						"read both tests at w",
						By(
							deep,
							given,
							nbr.At(w, b.TermAs[Nat]("«port»(z(w))")),
							passZ.At(w),
							passY.At(w),
							PortTreeTestDef))
				}))
			atRoots := a.Have(
				"at z-depth 0 the depth under y is 0",
				"∀w:num. w ∈ V ∧ «depth»(z(w)) = 0 ⇒ «depth»(y(w)) ≤ «depth»(z(w))",
				Derive(func(b *Argument) {
					w := b.FixAs[Nat]()
					b.Show(
						"by the vertices of z-depth 0",
						ByArith(b.Assume(), top.At(w)))
				}))
			passesUp := a.Have(
				"one level down, y's depth grows by at most one along z's parent port",
				Statement{
					Binders: "∀w:num.",
					Hypotheses: []string{
						"w ∈ V",
						"¬(«depth»(z(w)) = 0)",
						"«depth»(y(«up»(z, w))) ≤ «depth»(z(«up»(z, w)))",
					},
					Conclusion: "«depth»(y(w)) ≤ «depth»(z(w))",
				},
				Derive(func(b *Argument) {
					w := b.FixAs[Nat]()
					b.Show(
						"at the parent the claim holds one level up",
						ByArith(b.Assume(), parentOf.At(w)))
				}))
			a.Show(
				"by induction along z's parent pointers",
				By(
					uIn,
					parentOf,
					atRoots,
					passesUp,
					well_founded.ParentInduction.At(
						V,
						a.TermAs[Set[Nat]]("λw:num. «depth»(z(w)) = 0"),
						a.TermAs[Fun[Nat, Nat]]("«up»(z)"),
						a.TermAs[Fun[Nat, Nat]]("λw:num. «depth»(z(w))"),
						a.TermAs[Set[Nat]]("λw:num. «depth»(y(w)) ≤ «depth»(z(w))"),
						u)))
		})
		// With depths and ports agreeing, so do the totals: by induction
		// downwards from the deepest level, every depth being a digit below B.
		totals := ctx.Lemma(Statement{
			Binders: "∀V:set(num). " +
				"∀σ:(prod(num, num) → prod(num, num)). " +
				"∀p:(num → num). " +
				"∀B:num. " +
				"∀y z:(num → num). " +
				"∀u:num.",
			Hypotheses: []string{
				"0 < B",
				"∀w i:num. w ∈ V ∧ i < 4 ⇒ «far»(w, i) ∈ V",
				"«passes»(y)",
				"«passes»(z)",
				"∀w:num. w ∈ V ⇒ «depth»(y(w)) = «depth»(z(w))",
				"∀w:num. w ∈ V ⇒ «port»(y(w)) = «port»(z(w))",
				"u ∈ V",
			},
			Conclusion: "«total»(y(u)) = «total»(z(u))",
		}, func(
			a *Argument,
			V *Expr[Set[Nat]],
			σ *Arrow[Prod[Nat, Nat], Prod[Nat, Nat]],
			p *Arrow[Nat, Nat],
			B *Expr[Nat],
			y, z *Arrow[Nat, Nat],
			u *Expr[Nat],
			positive, nbr, passY, passZ, depths, ports, uIn Fact,
		) {
			digit := a.Have(
				"a depth is a digit below B",
				"∀x:num. «depth»(x) < B",
				Derive(func(b *Argument) {
					b.FixAs[Nat]("x")
					b.Show(
						"it is a remainder on division by B",
						ByArith(positive, nat_div_mod.Division.At(b.TermAs[Nat]("div(div(x, B), B)"), B)))
				}))
			byLevel := a.Have(
				"by induction on how far below B the depth may fall",
				"∀m w:num. w ∈ V ∧ B ≤ «depth»(y(w)) + m ⇒ «total»(y(w)) = «total»(z(w))",
				Derive(func(b *Argument) {
					b.Induct("m")
					b.Base(
						"no depth reaches B",
						func(c *Argument) {
							w := c.FixAs[Nat]()
							level := c.Assume()
							c.Show(
								"the case does not arise",
								ByArith(level, digit.At(y.Apply(w))))
						})
					b.Step(
						"the totals at w add the totals of children one level deeper",
						func(c *Argument, ih Fact) {
							w := c.FixAs[Nat]()
							level := c.Assume()
							pointwise := c.Have(
								"each port contributes the same child total under y and under z",
								"∀i:num. i < 4 ⇒ «child»(y, w, i) = «child»(z, w, i)",
								Derive(func(d *Argument) {
									i := d.FixAs[Nat]()
									below := d.Assume()
									deeper := d.Have(
										"a child of w is deep enough for the induction hypothesis",
										"«depth»(y(«far»(w, i))) = «depth»(y(w)) + 1 ⇒ B ≤ «depth»(y(«far»(w, i))) + m",
										ByArith(level))
									child := d.TermAs[Nat]("«far»(w, i)")
									d.Show(
										"the child tests agree, and so do the children's totals",
										By(
											below,
											deeper,
											level,
											nbr.At(w, i),
											depths.At(child),
											depths.At(w),
											ports.At(child),
											ih.At(child)))
								}))
							children := c.Have(
								"so the children's totals agree",
								"sum({i:num | i < 4}, «child»(y, w)) = sum({i:num | i < 4}, «child»(z, w))",
								By(pointwise, nat_sum.Congruence))
							recursions := c.Have(
								"each total is one more than its children's",
								"«total»(y(w)) = 1 + sum({i:num | i < 4}, «child»(y, w)) ∧ "+
									"«total»(z(w)) = 1 + sum({i:num | i < 4}, «child»(z, w))",
								By(level, passY.At(w), passZ.At(w), PortTreeTestDef))
							c.Show(
								"the totals at w agree",
								By(children, recursions))
						})
				}))
			a.Show(
				"B levels reach every vertex",
				ByArith(uIn, byLevel.At(B, u)))
		})
		return ctx.Theorem(headline, func(
			a *Argument,
			V *Expr[Set[Nat]],
			σ *Arrow[Prod[Nat, Nat], Prod[Nat, Nat]],
			p *Arrow[Nat, Nat],
			A, B *Expr[Nat],
			y, z *Arrow[Nat, Nat],
			mapOn, positive, checksY, checksZ Fact,
		) {
			nbr := a.Have(
				"the vertex behind a port of a vertex of V lies in V",
				"∀w i:num. w ∈ V ∧ i < 4 ⇒ «far»(w, i) ∈ V",
				By(mapOn, port_map.PortMapDart))
			readY := a.Conjuncts(
				a.Have(
					"y vanishes off V and passes the test at every vertex",
					"(∀u:num. u ∉ V ⇒ y(u) = 0) ∧ «passes»(y)",
					By(checksY, PortTreeChecks.At(V, σ, p, A, B, y))),
				"y vanishes off V",
				"y passes the test at every vertex")
			readZ := a.Conjuncts(
				a.Have(
					"z vanishes off V and passes the test at every vertex",
					"(∀u:num. u ∉ V ⇒ z(u) = 0) ∧ «passes»(z)",
					By(checksZ, PortTreeChecks.At(V, σ, p, A, B, z))),
				"z vanishes off V",
				"z passes the test at every vertex")
			passY, passZ := readY[1], readZ[1]
			roots := a.Have(
				"the roots agree",
				"∀u:num. u ∈ V ⇒ «root»(y(u)) = «root»(z(u))",
				Derive(func(b *Argument) {
					u := b.FixAs[Nat]()
					uIn := b.Assume()
					b.Show(
						"each is at most the other",
						By(
							nbr,
							passY,
							passZ,
							uIn,
							At(rootsBelow, V, σ, p, B, y, z, u),
							At(rootsBelow, V, σ, p, B, z, y, u),
							nat_order.LessEqAntisym))
				}))
			depths := a.Have(
				"the depths agree",
				"∀u:num. u ∈ V ⇒ «depth»(y(u)) = «depth»(z(u))",
				Derive(func(b *Argument) {
					u := b.FixAs[Nat]()
					uIn := b.Assume()
					b.Show(
						"each is at most the other",
						By(
							nbr,
							roots,
							passY,
							passZ,
							uIn,
							At(depthsBelow, V, σ, p, B, y, z, u),
							At(depthsBelow, V, σ, p, B, z, y, u),
							nat_order.LessEqAntisym))
				}))
			ports := a.Have(
				"the parent ports agree",
				"∀u:num. u ∈ V ⇒ «port»(y(u)) = «port»(z(u))",
				Derive(func(b *Argument) {
					u := b.FixAs[Nat]()
					uIn := b.Assume()
					b.Cases(b.Term("«depth»(y(u)) = 0"))
					b.When(
						"u is a root, where both ports are 0",
						func(c *Argument, top Fact) {
							c.Show(
								"by the root checks",
								By(top, uIn, depths.At(u), passY.At(u), passZ.At(u), PortTreeTestDef))
						})
					b.Otherwise(
						"u lies below the root, where both name the first port one level up",
						func(c *Argument, below Fact) {
							deepY := c.Have(
								"u lies below y's root",
								"0 < «depth»(y(u))",
								ByArith(below))
							deepZ := c.Have(
								"u lies below z's root",
								"0 < «depth»(z(u))",
								ByArith(below, uIn, depths.At(u)))
							parentY := c.Have(
								"y's parent port is the first port one level up",
								"«port»(y(u)) < 4 ∧ "+
									"p(«far»(u, «port»(y(u)))) ≠ p(u) ∧ "+
									"«depth»(y(«far»(u, «port»(y(u))))) + 1 = «depth»(y(u)) ∧ "+
									"(∀i:num. i < «port»(y(u)) ∧ p(«far»(u, i)) ≠ p(u) ⇒ «depth»(y(«far»(u, i))) + 1 ≠ «depth»(y(u)))",
								By(deepY, uIn, passY.At(u), PortTreeTestDef))
							parentZ := c.Have(
								"z's parent port is the first port one level up",
								"«port»(z(u)) < 4 ∧ "+
									"p(«far»(u, «port»(z(u)))) ≠ p(u) ∧ "+
									"«depth»(z(«far»(u, «port»(z(u))))) + 1 = «depth»(z(u)) ∧ "+
									"(∀i:num. i < «port»(z(u)) ∧ p(«far»(u, i)) ≠ p(u) ⇒ «depth»(z(«far»(u, i))) + 1 ≠ «depth»(z(u)))",
								By(deepZ, uIn, passZ.At(u), PortTreeTestDef))
							portY := c.TermAs[Nat]("«port»(y(u))")
							portZ := c.TermAs[Nat]("«port»(z(u))")
							notBefore := c.Have(
								"y's parent port does not come before z's",
								"¬(«port»(y(u)) < «port»(z(u)))",
								By(
									parentY,
									parentZ,
									uIn,
									depths.At(u),
									depths.At(c.TermAs[Nat]("«far»(u, «port»(y(u)))")),
									nbr.At(u, portY)))
							notAfter := c.Have(
								"z's parent port does not come before y's",
								"¬(«port»(z(u)) < «port»(y(u)))",
								By(
									parentY,
									parentZ,
									uIn,
									depths.At(u),
									depths.At(c.TermAs[Nat]("«far»(u, «port»(z(u)))")),
									nbr.At(u, portZ)))
							c.Show(
								"so the ports are equal",
								ByArith(notBefore, notAfter))
						})
				}))
			totalsAgree := a.Have(
				"the totals agree",
				"∀u:num. u ∈ V ⇒ «total»(y(u)) = «total»(z(u))",
				Derive(func(b *Argument) {
					u := b.FixAs[Nat]()
					uIn := b.Assume()
					b.Show(
						"by the induction from the deepest level",
						By(positive, nbr, passY, passZ, depths, ports, uIn, At(totals, V, σ, p, B, y, z, u)))
				}))
			sizes := a.Have(
				"the sizes agree",
				"∀u:num. u ∈ V ⇒ rem(y(u), B) = rem(z(u), B)",
				Derive(func(b *Argument) {
					u := b.FixAs[Nat]()
					uIn := b.Assume()
					v, end := b.Unpack(GroupPremises(nbr, passY, passZ, uIn, At(walk, V, σ, p, B, y, z, u)), "v")
					b.Show(
						"at a root the size is the total, and u has the size of its end v",
						By(end, totalsAgree.At(v), depths.At(v), passY.At(v), passZ.At(v), PortTreeTestDef))
				}))
			a.Show(
				"y and z agree at every vertex",
				Funext(),
				Derive(func(b *Argument) {
					u := b.FixAs[Nat]("u")
					b.Cases(b.Term("u ∈ V"))
					b.When(
						"on V the five fields agree",
						func(c *Argument, uIn Fact) {
							c.Show(
								"a label is its five fields",
								By(
									uIn,
									positive,
									totalsAgree.At(u),
									sizes.At(u),
									roots.At(u),
									depths.At(u),
									ports.At(u),
									TreeLabelOfFields.At(B, y.Apply(u)),
									TreeLabelOfFields.At(B, z.Apply(u))))
						})
					b.Otherwise(
						"off V both vanish",
						func(c *Argument, outside Fact) {
							c.Show(
								"both are 0",
								By(Normalized, outside, readY[0].At(u), readZ[0].At(u)))
						})
				}))
		})
	}),
})}
