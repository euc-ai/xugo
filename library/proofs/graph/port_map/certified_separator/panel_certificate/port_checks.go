package panel_certificate

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/certified_separator/port_tree_label"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/port_map"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_div_mod"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/registry"
)

// PortChecksInputs — the checks of a radius-one test read the inputs only at the vertices of the
// map and behind their ports, which a port map keeps among the vertices, so two inputs that agree
// on V pass the same labelings.
var PortChecksInputs = portChecksInputsThm{family.Add(registry.ProofEntry{
	Name: "PortChecksInputs",
	Key:  "prop_6727cd3501c71e07",
	Build: family.Theorem(Statement{
		Binders: "∀V:set(num). " +
			"∀σ:(prod(num, num) → prod(num, num)). " +
			"∀p q:(num → num). " +
			"∀a:num. " +
			"∀t:(num → num → (num → num) → (num → num) → (num → num) → bool). " +
			"∀z:(num → num).",
		Hypotheses: []string{
			"port_map_on(V, σ)",
			"∀v:num. v ∈ V ⇒ p(v) = q(v)",
		},
		Conclusion: "port_checks(V, σ, p, a, t, z) ⇔ port_checks(V, σ, q, a, t, z)",
	},
		func(
			arg *Argument,
			V *Expr[Set[Nat]],
			σ *Arrow[Prod[Nat, Nat], Prod[Nat, Nat]],
			p, q *Arrow[Nat, Nat],
			a *Expr[Nat],
			t Term,
			z *Arrow[Nat, Nat],
			portMap, agree Fact,
		) {
			behind := arg.Have(
				"at a vertex the inputs agree, and so do the inputs behind its ports",
				Statement{
					Binders: "∀u:num.",
					Hypotheses: []string{
						"u ∈ V",
					},
					Conclusion: "p(u) = q(u) ∧ " +
						"(λi:num. COND(i < 4, p(fst(σ((u, i)))), 0)) = (λi:num. COND(i < 4, q(fst(σ((u, i)))), 0))",
				},
				Derive(func(b *Argument) {
					u := b.FixAs[Nat]("u")
					inV := b.Assume()
					b.Show(
						"the inputs agree at u and behind each of its ports",
						SplitConj(
							Case(
								"at u",
								By(agree.At(u), inV)),
							Case(
								"behind its ports",
								Funext(),
								Derive(func(c *Argument) {
									i := c.FixAs[Nat]("i")
									c.Cases(c.TermAs[Bool]("i < 4"))
									c.When(
										"at a port, behind it lies a vertex of V",
										func(d *Argument, port Fact) {
											d.Show(
												"where the inputs agree",
												By(
													agree.At(d.TermAs[Nat]("fst(σ((u, i)))")),
													port_map.PortMapDart.At(V, σ, u, i),
													portMap,
													inV,
													port))
										})
									c.Otherwise(
										"off the ports both readings are 0",
										func(d *Argument, off Fact) {
											d.Show(
												"both sides are 0",
												By(off))
										})
								}))))
				}))
			arg.Do(Simp(Fwd(port_tree_label.PortChecksDef)))
			// A labeling that passes read with one of the two inputs passes read with the other: the
			// hypotheses are symmetric in p and q, so one argument serves both directions.
			transfer := func(b *Argument, checks Fact) {
				b.Show(
					"the labels are as they were, and each vertex reads the other input where it read the one",
					SplitConj(
						Case(
							"the labels are as they were",
							By(checks)),
						Case(
							"each vertex reads the other input where it read the one",
							Derive(func(c *Argument) {
								u := c.FixAs[Nat]("u")
								inV := c.Assume()
								c.Show(
									"the inputs agree at u and behind its ports",
									By(behind.At(u), inV, checks))
							}))))
			}
			arg.Iff()
			arg.Forward(
				"a labeling that passes with p passes with q",
				transfer)
			arg.Backward(
				"and one that passes with q passes with p",
				transfer)
		}),
})}

// PortChecksPlain — a radius-one test that reads the ports only at the four
// ports is passed exactly when the labeling vanishes off V, stays below the
// alphabet bound on V, and the test holds at every vertex of V with the ports
// read as plain functions: the checks hand the test the ports cut off at 4,
// which agree with the plain ones there.
var PortChecksPlain = portChecksPlainThm{family.Add(registry.ProofEntry{
	Name: "PortChecksPlain",
	Key:  "prop_739f7629168689bc",
	Build: family.Theorem(Statement{
		Binders: "∀V:set(num). " +
			"∀σ:(prod(num, num) → prod(num, num)). " +
			"∀q:(num → num). " +
			"∀A:num. " +
			"∀z:(num → num). " +
			"∀t:(num → num → (num → num) → (num → num) → (num → num) → bool).",
		Hypotheses: []string{
			"port_test_local(t)",
		},
		Conclusion: "port_checks(V, σ, q, A, t, z) ⇔ " +
			"(∀u:num. u ∉ V ⇒ z(u) = 0) ∧ " +
			"(∀u:num. u ∈ V ⇒ z(u) < A) ∧ " +
			"(∀u:num. " +
			"    u ∈ V ⇒ " +
			"    t(q(u), z(u), λi:num. snd(σ((u, i))), λi:num. q(«far»(u, i)), λi:num. z(«far»(u, i))))",
	}, func(
		a *Argument,
		V *Expr[Set[Nat]],
		σ *Arrow[portDart, portDart],
		q *Arrow[Nat, Nat],
		A *Expr[Nat],
		z *Arrow[Nat, Nat],
		t Term,
		local Fact,
	) {
		opened := a.Unfolded(local, PortTestLocalDef)
		uncut := a.Have(
			"t reads the cut-off ports as the plain ones",
			"∀a x:num. ∀P Q Z:(num → num). "+
				"    t(a, "+
				"        x, "+
				"        λi:num. COND(i < 4, P(i), 0), "+
				"        λi:num. COND(i < 4, Q(i), 0), "+
				"        λi:num. COND(i < 4, Z(i), 0)) ⇔ "+
				"    t(a, x, P, Q, Z)",
			Derive(func(b *Argument) {
				ownName, x := b.FixAs[Nat]("a"), b.FixAs[Nat]("x")
				P, Q, Z := b.FixAs[Fun[Nat, Nat]]("P"), b.FixAs[Fun[Nat, Nat]]("Q"), b.FixAs[Fun[Nat, Nat]]("Z")
				cutP := b.TermAs[Fun[Nat, Nat]]("λi:num. COND(i < 4, P(i), 0)")
				cutQ := b.TermAs[Fun[Nat, Nat]]("λi:num. COND(i < 4, Q(i), 0)")
				cutZ := b.TermAs[Fun[Nat, Nat]]("λi:num. COND(i < 4, Z(i), 0)")
				b.Show(
					"the cut and the plain ports agree at the four ports",
					By(
						opened.At(ownName, x, cutP, cutQ, cutZ, P, Q, Z),
						opened.At(ownName, x, P, Q, Z, cutP, cutQ, cutZ)))
			}))
		// Unfold the checks: a labeling of V below A, and t at every vertex of V with its ports
		// cut off at 4, which t reads as the plain ones.
		a.Do(Simp(
			Fwd(port_tree_label.PortChecksDef),
			Fwd(indexed_functions.IndexedFunctionsDef),
			Fwd(uncut)))
		a.Iff()
		a.Forward(
			"a labeling that passes vanishes off V, stays below A and passes at the plain ports",
			func(b *Argument, checks Fact) {
				b.Show(
					"read the checks",
					By(checks))
			})
		a.Backward(
			"and such a labeling passes",
			func(b *Argument, plain Fact) {
				b.Show(
					"read them back",
					By(plain))
			})
	}),
})}

// PortChecksRead — a labeling that passes a radius-one test reading the ports
// only at the four ports vanishes off V, stays below the alphabet bound on V,
// and passes the test at every vertex of V with the ports read as plain
// functions: PortChecksPlain read forward, the form a proof takes its three
// parts in.
var PortChecksRead = portChecksReadThm{family.Add(registry.ProofEntry{
	Name: "PortChecksRead",
	Key:  "prop_e93823059ed2c8ce",
	Build: family.Theorem(Statement{
		Binders: "∀V:set(num). " +
			"∀σ:(prod(num, num) → prod(num, num)). " +
			"∀q:(num → num). " +
			"∀A:num. " +
			"∀z:(num → num). " +
			"∀t:(num → num → (num → num) → (num → num) → (num → num) → bool).",
		Hypotheses: []string{
			"port_test_local(t)",
			"port_checks(V, σ, q, A, t, z)",
		},
		Conclusion: "(∀u:num. u ∉ V ⇒ z(u) = 0) ∧ " +
			"(∀u:num. u ∈ V ⇒ z(u) < A) ∧ " +
			"(∀u:num. " +
			"    u ∈ V ⇒ " +
			"    t(q(u), z(u), λi:num. snd(σ((u, i))), λi:num. q(«far»(u, i)), λi:num. z(«far»(u, i))))",
	}, func(
		a *Argument,
		V *Expr[Set[Nat]],
		σ *Arrow[portDart, portDart],
		q *Arrow[Nat, Nat],
		A *Expr[Nat],
		z *Arrow[Nat, Nat],
		t Term,
		local, passes Fact,
	) {
		a.Show(
			"read the checks at the plain ports",
			By(local, passes, At(PortChecksPlain, V, σ, q, A, z, t)))
	}),
})}

// PortChecksStack — two radius-one tests stacked in one label, s read off the
// quotient by C with the input q, and t read off the residue mod C with the
// input f(q, quotient) computed from the input and the quotient at each vertex
// and behind each port, are passed below C·D exactly when the quotients pass
// s below D and the residues pass t below C under the inputs
// f(q(u), div(y(u), C)). The residue and the quotient of a label cut off at
// the four ports are those of the cut-off label, and the input computed
// beyond the ports is f(0, 0), the 0 the checks read there; a label is below
// C·D exactly when its quotient is below D; and a label is 0 exactly when its
// residue and its quotient are. With f(a, d) = a the residues are tested under
// the input q itself.
var PortChecksStack = portChecksStackThm{family.Add(registry.ProofEntry{
	Name: "PortChecksStack",
	Key:  "prop_413e5859c1c21d20",
	Build: family.Theorem(Statement{
		Binders: "∀V:set(num). " +
			"∀σ:(prod(num, num) → prod(num, num)). " +
			"∀q:(num → num). " +
			"∀C D:num. " +
			"∀f:(num → num → num). " +
			"∀t s:(num → num → (num → num) → (num → num) → (num → num) → bool). " +
			"∀y:(num → num).",
		Hypotheses: []string{
			"0 < C",
			"f(0, 0) = 0",
		},
		Conclusion: "port_checks(V, σ, q, C * D, «stacked», y) ⇔ " +
			"port_checks(V, σ, λu:num. f(q(u), div(y(u), C)), C, t, λu:num. rem(y(u), C)) ∧ " +
			"port_checks(V, σ, q, D, s, λu:num. div(y(u), C))",
	}, func(
		a *Argument,
		V *Expr[Set[Nat]],
		σ *Arrow[portDart, portDart],
		q *Arrow[Nat, Nat],
		C, D *Expr[Nat],
		f, t, s Term,
		y *Arrow[Nat, Nat],
		positive, atZero Fact,
	) {
		nonzero := a.Have(
			"C is not 0",
			"C ≠ 0",
			ByArith(positive))
		cutResidue := a.Have(
			"the residue of a label cut off at the four ports is the cut-off residue",
			"∀Z:(num → num). (λi:num. rem(COND(i < 4, Z(i), 0), C)) = (λi:num. COND(i < 4, rem(Z(i), C), 0))",
			Derive(func(b *Argument) {
				b.FixAs[Fun[Nat, Nat]]("Z")
				b.Do(Funext())
				b.FixAs[Nat]("i")
				b.Show(
					"the residue of 0 is 0",
					By(nat_div_mod.ZeroMod.At(C)))
			}))
		cutQuotient := a.Have(
			"and so is the quotient",
			"∀Z:(num → num). (λi:num. div(COND(i < 4, Z(i), 0), C)) = (λi:num. COND(i < 4, div(Z(i), C), 0))",
			Derive(func(b *Argument) {
				b.FixAs[Fun[Nat, Nat]]("Z")
				b.Do(Funext())
				b.FixAs[Nat]("i")
				b.Show(
					"the quotient of 0 is 0",
					By(nat_div_mod.ZeroDiv.At(C)))
			}))
		cutInput := a.Have(
			"the input computed from the cut-off ports is the cut-off input",
			"∀Q Z:(num → num). "+
				"    (λi:num. f(COND(i < 4, Q(i), 0), div(COND(i < 4, Z(i), 0), C))) = "+
				"    (λi:num. COND(i < 4, f(Q(i), div(Z(i), C)), 0))",
			Derive(func(b *Argument) {
				b.FixAs[Fun[Nat, Nat]]("Q")
				b.FixAs[Fun[Nat, Nat]]("Z")
				b.Do(Funext())
				b.FixAs[Nat]("i")
				b.Cases(b.TermAs[Bool]("i < 4"))
				b.When(
					"at a port the cut-offs read the ports",
					func(c *Argument, port Fact) {
						c.Show(
							"both sides read Q(i) and Z(i)",
							By(port))
					})
				b.Otherwise(
					"beyond the ports the input is computed from 0 and the quotient of 0",
					func(c *Argument, beyond Fact) {
						c.Show(
							"which is f(0, 0), that is 0",
							By(Normalized, beyond, atZero, nat_div_mod.ZeroDiv.At(C)))
					})
			}))
		below := a.Have(
			"a label is below C·D exactly when its quotient by C is below D",
			"∀x:num. x < C * D ⇔ div(x, C) < D",
			a.ForEach(func(x *Expr[Nat]) Action {
				return By(Normalized, nonzero, nat_div_mod.LessEqRightDivEq.At(C, x, D), nat_order.NotLessEq)
			}))
		residue := a.Have(
			"a residue is below C",
			"∀x:num. rem(x, C) < C",
			a.ForEach(func(x *Expr[Nat]) Action {
				return By(nonzero, nat_div_mod.Division.At(x, C))
			}))
		zero := a.Have(
			"a label whose residue and quotient vanish is 0",
			"∀x:num. rem(x, C) = 0 ∧ div(x, C) = 0 ⇒ x = 0",
			Derive(func(b *Argument) {
				x := b.FixAs[Nat]("x")
				both := b.Assume()
				b.Show(
					"x is its quotient times C plus its residue",
					ByArith(nonzero, both, nat_div_mod.Division.At(x, C)))
			}))
		// Unfold the three checks: each asks for a labeling of V below its bound and for its test
		// at every vertex with the ports cut off at 4; the cut-offs pass through the residue, the
		// quotient and the computed input.
		a.Do(Simp(
			Fwd(port_tree_label.PortChecksDef),
			Fwd(indexed_functions.IndexedFunctionsDef),
			Fwd(cutResidue),
			Fwd(cutQuotient),
			Fwd(cutInput)))
		a.Iff()
		a.Forward(
			"a stacked labeling that passes splits into its residues and its quotients",
			func(b *Argument, checks Fact) {
				parts := b.Conjuncts(
					checks,
					"y is a labeling of V below C·D",
					"every vertex passes both tests")
				b.Do(SplitConj(
					Case(
						"the residues pass t below C",
						SplitConj(
							Case(
								"they are a labeling of V below C",
								By(residue, parts[0], nat_div_mod.ZeroMod.At(C))),
							Case(
								"and pass t",
								By(parts[1])))),
					Case(
						"the quotients pass s below D",
						SplitConj(
							Case(
								"they are a labeling of V below D",
								By(below, parts[0], nat_div_mod.ZeroDiv.At(C))),
							Case(
								"and pass s",
								By(parts[1]))))))
			})
		a.Backward(
			"residues and quotients that pass stack into a labeling that passes",
			func(b *Argument, both Fact) {
				parts := b.Conjuncts(
					both,
					"the residues are a labeling of V below C",
					"the residues pass t",
					"the quotients are a labeling of V below D",
					"the quotients pass s")
				b.Do(SplitConj(
					Case(
						"y is a labeling of V below C·D",
						By(below, zero, parts[0], parts[2])),
					Case(
						"and passes both tests at every vertex",
						By(parts[1], parts[3]))))
			})
	}),
})}

// PortChecksStackUnique — a stack of two tests is passed by exactly one
// labeling once each layer is: when x is the one labeling passing s below D,
// and w the one labeling passing t below C under the inputs f(q(u), x(u)),
// the one labeling passing the stacked test below C·D is w + C·x. Its residues
// mod C are w, w being below C everywhere, and its quotients are x
// (PortChecksStack); and the quotients of any passing labeling pass s, so they
// are x, its residues then pass t under the inputs x gives, so they are w, and
// a label is its quotient times C plus its residue.
var PortChecksStackUnique = portChecksStackUniqueThm{family.Add(registry.ProofEntry{
	Name: "PortChecksStackUnique",
	Key:  "prop_bf6d00bab7857c8a",
	Build: family.Theorem(Statement{
		Binders: "∀V:set(num). " +
			"∀σ:(prod(num, num) → prod(num, num)). " +
			"∀q:(num → num). " +
			"∀C D:num. " +
			"∀f:(num → num → num). " +
			"∀t s:(num → num → (num → num) → (num → num) → (num → num) → bool). " +
			"∀x w:(num → num).",
		Hypotheses: []string{
			"0 < C",
			"f(0, 0) = 0",
			"port_checks(V, σ, q, D, s, x)",
			"∀x':(num → num). port_checks(V, σ, q, D, s, x') ⇒ x' = x",
			"port_checks(V, σ, λu:num. f(q(u), x(u)), C, t, w)",
			"∀w':(num → num). port_checks(V, σ, λu:num. f(q(u), x(u)), C, t, w') ⇒ w' = w",
		},
		Conclusion: "∃!y:(num → num). port_checks(V, σ, q, C * D, «stacked», y)",
	}, func(
		a *Argument,
		V *Expr[Set[Nat]],
		σ *Arrow[portDart, portDart],
		q *Arrow[Nat, Nat],
		C, D *Expr[Nat],
		f, t, s Term,
		x, w *Arrow[Nat, Nat],
		positive, atZero, upper, upperOnly, lower, lowerOnly Fact,
	) {
		nonzero := a.Have(
			"C is not 0",
			"C ≠ 0",
			ByArith(positive))
		split := a.Have(
			"a stacked labeling passes exactly when its residues pass t "+
				"under the inputs its quotients give, and its quotients pass s",
			"∀y:(num → num). "+
				"    port_checks(V, σ, q, C * D, «stacked», y) ⇔ "+
				"    port_checks(V, σ, λu:num. f(q(u), div(y(u), C)), C, t, λu:num. rem(y(u), C)) ∧ "+
				"    port_checks(V, σ, q, D, s, λu:num. div(y(u), C))",
			a.ForEach(func(y *Expr[Fun[Nat, Nat]]) Action {
				return By(positive, atZero, At(PortChecksStack, V, σ, q, C, D, f, t, s, y))
			}))
		unfolded := a.Conjuncts(
			a.Unfolded(a.Unfolded(lower, port_tree_label.PortChecksDef), indexed_functions.IndexedFunctionsDef),
			"w is a labeling of V below C",
			"every vertex passes t")
		labeling := a.Conjuncts(
			unfolded[0],
			"w is below C on V",
			"w vanishes off V")
		wBelow := a.Have(
			"w is below C everywhere",
			"∀u:num. w(u) < C",
			Derive(func(b *Argument) {
				u := b.FixAs[Nat]("u")
				b.Cases(b.TermAs[Bool]("u ∈ V"))
				b.When(
					"on V",
					func(c *Argument, inV Fact) {
						c.Show(
							"w is below C there",
							BySets(inV, labeling[0]))
					})
				b.Otherwise(
					"off V",
					func(c *Argument, outside Fact) {
						c.Show(
							"w vanishes there and C is positive",
							ByArith(outside, labeling[1].At(u), positive))
					})
			}))
		residues := a.Have(
			"the residues of w + C·x mod C are w",
			"(λu:num. rem(w(u) + C * x(u), C)) = w",
			Derive(func(b *Argument) {
				b.Do(Funext())
				u := b.FixAs[Nat]("u")
				b.Show(
					"w(u) is below C",
					ByArith(
						wBelow.At(u),
						nat_div_mod.ModUniq.At(
							b.TermAs[Nat]("w(u) + C * x(u)"), C, b.TermAs[Nat]("x(u)"), b.TermAs[Nat]("w(u)"))))
			}))
		quotients := a.Have(
			"and the quotients are x",
			"(λu:num. div(w(u) + C * x(u), C)) = x",
			Derive(func(b *Argument) {
				b.Do(Funext())
				u := b.FixAs[Nat]("u")
				b.Show(
					"w(u) is below C",
					ByArith(
						wBelow.At(u),
						nat_div_mod.DivUniq.At(
							b.TermAs[Nat]("w(u) + C * x(u)"), C, b.TermAs[Nat]("x(u)"), b.TermAs[Nat]("w(u)"))))
			}))
		stack := a.TermAs[Fun[Nat, Nat]]("λu:num. w(u) + C * x(u)")
		a.Take(stack)
		a.Do(SplitConj(
			Case(
				"w + C·x passes: its residues are w and its quotients x",
				Derive(func(b *Argument) {
					b.Do(split.At(stack).Rw(), residues.Rw(), quotients.Rw())
					b.Show(
						"w passes t under the inputs x gives, and x passes s",
						By(lower, upper))
				})),
			Case(
				"and a passing labeling is w + C·x",
				Derive(func(b *Argument) {
					y := b.FixAs[Fun[Nat, Nat]]("y")
					passes := b.Assume()
					parts := b.Conjuncts(
						b.Have(
							"its residues pass t under the inputs its quotients give, and its quotients pass s",
							"port_checks(V, σ, λu:num. f(q(u), div(y(u), C)), C, t, λu:num. rem(y(u), C)) ∧ "+
								"port_checks(V, σ, q, D, s, λu:num. div(y(u), C))",
							By(passes, split.At(y))),
						"its residues pass t under the inputs its quotients give",
						"its quotients pass s")
					sameQuotients := b.Have(
						"its quotients are x, the one labeling passing s",
						"(λu:num. div(y(u), C)) = x",
						By(parts[1], upperOnly.At(b.TermAs[Fun[Nat, Nat]]("λu:num. div(y(u), C)"))))
					underX := b.Have(
						"so its residues pass t under the inputs x gives",
						"port_checks(V, σ, λu:num. f(q(u), x(u)), C, t, λu:num. rem(y(u), C))",
						sameQuotients.RwRev(),
						By(parts[0]))
					sameResidues := b.Have(
						"and are w, the one labeling passing t under them",
						"(λu:num. rem(y(u), C)) = w",
						By(underX, lowerOnly.At(b.TermAs[Fun[Nat, Nat]]("λu:num. rem(y(u), C)"))))
					b.Do(Funext())
					b.FixAs[Nat]("u")
					b.Show(
						"y(u) is its quotient times C plus its residue",
						ByArith(nonzero, sameResidues, sameQuotients, nat_div_mod.Division.At(b.TermAs[Nat]("y(u)"), C)))
				}))))
	}),
})}

// PortChecksSplit — a radius-one test that asks for the tree test on the
// lowest field of a label, below L, and for a condition R that reads the
// ports only at the four ports, is passed exactly when the lowest fields pass
// the tree checks, the labeling vanishes off V and stays below the alphabet
// bound on V, and R holds at every vertex with the ports read as plain
// functions. The checks hand the test the ports cut off at 4: R does not see
// the cut, and the lowest field of a cut-off label is the cut-off lowest field.
var PortChecksSplit = portChecksSplitThm{family.Add(registry.ProofEntry{
	Name: "PortChecksSplit",
	Key:  "prop_4eccf845387d49f6",
	Build: family.Theorem(Statement{
		Binders: "∀V:set(num). " +
			"∀σ:(prod(num, num) → prod(num, num)). " +
			"∀q:(num → num). " +
			"∀A B L:num. " +
			"∀z:(num → num). " +
			"∀R:(num → num → (num → num) → (num → num) → (num → num) → bool).",
		Hypotheses: []string{
			"0 < L",
			"port_test_local(R)",
		},
		Conclusion: "port_checks(V, " +
			"    σ, " +
			"    q, " +
			"    A, " +
			"    λa x:num. λP Q Z:(num → num). " +
			"        port_tree_test(B, a, rem(x, L), P, Q, λi:num. rem(Z(i), L)) ∧ R(a, x, P, Q, Z), " +
			"    z) ⇔ " +
			"port_checks(V, σ, q, L, port_tree_test(B), λu:num. rem(z(u), L)) ∧ " +
			"(∀u:num. u ∉ V ⇒ z(u) = 0) ∧ " +
			"(∀u:num. " +
			"    u ∈ V ⇒ " +
			"    z(u) < A ∧ " +
			"    R(q(u), z(u), λi:num. snd(σ((u, i))), λi:num. q(fst(σ((u, i)))), λi:num. z(fst(σ((u, i))))))",
	}, func(
		a *Argument,
		V *Expr[Set[Nat]],
		σ *Arrow[portDart, portDart],
		q *Arrow[Nat, Nat],
		A, B, L *Expr[Nat],
		z *Arrow[Nat, Nat],
		R Term,
		positive, local Fact,
	) {
		opened := a.Unfolded(local, PortTestLocalDef)
		uncut := a.Have(
			"R reads the cut-off ports as the plain ones",
			"∀a x:num. ∀P Q Z:(num → num). "+
				"    R(a, "+
				"        x, "+
				"        λi:num. COND(i < 4, P(i), 0), "+
				"        λi:num. COND(i < 4, Q(i), 0), "+
				"        λi:num. COND(i < 4, Z(i), 0)) ⇔ "+
				"    R(a, x, P, Q, Z)",
			Derive(func(a *Argument) {
				ownName, x := a.FixAs[Nat]("a"), a.FixAs[Nat]("x")
				P, Q, Z := a.FixAs[Fun[Nat, Nat]]("P"), a.FixAs[Fun[Nat, Nat]]("Q"), a.FixAs[Fun[Nat, Nat]]("Z")
				cutP := a.TermAs[Fun[Nat, Nat]]("λi:num. COND(i < 4, P(i), 0)")
				cutQ := a.TermAs[Fun[Nat, Nat]]("λi:num. COND(i < 4, Q(i), 0)")
				cutZ := a.TermAs[Fun[Nat, Nat]]("λi:num. COND(i < 4, Z(i), 0)")
				a.Show(
					"the cut and the plain ports agree at the four ports",
					By(
						opened.At(ownName, x, cutP, cutQ, cutZ, P, Q, Z),
						opened.At(ownName, x, P, Q, Z, cutP, cutQ, cutZ)))
			}))
		cutRem := a.Have(
			"the lowest field of a cut-off label is the cut-off lowest field",
			"∀Z:(num → num). (λi:num. rem(COND(i < 4, Z(i), 0), L)) = (λi:num. COND(i < 4, rem(Z(i), L), 0))",
			Derive(func(a *Argument) {
				a.FixAs[Fun[Nat, Nat]]("Z")
				a.Do(Funext())
				a.FixAs[Nat]("i")
				a.Show(
					"the remainder of 0 is 0",
					By(nat_div_mod.ZeroMod.At(L)))
			}))
		nonzero := a.Have(
			"L is not 0",
			"L ≠ 0",
			ByArith(positive))
		below := a.Have(
			"every lowest field is below L",
			"∀u:num. rem(z(u), L) < L",
			a.ForEach(func(u *Expr[Nat]) Action {
				return By(nonzero, nat_div_mod.Division.At(z.Apply(u), L))
			}))
		a.Do(Simp(
			Fwd(port_tree_label.PortChecksDef),
			Fwd(indexed_functions.IndexedFunctionsDef),
			Fwd(cutRem),
			Fwd(uncut)))
		a.Iff()
		a.Forward(
			"a labeling that passes the checks has lowest fields that pass the tree checks",
			func(a *Argument, checks Fact) {
				parts := a.Conjuncts(
					checks,
					"z is a labeling of V below A",
					"every vertex of V passes the test")
				labeling := a.Conjuncts(
					parts[0],
					"z stays below A on V",
					"z vanishes off V")
				off := a.Have(
					"the lowest field vanishes off V",
					"∀u:num. u ∉ V ⇒ rem(z(u), L) = 0",
					Derive(func(a *Argument) {
						u := a.FixAs[Nat]("u")
						outside := a.Assume()
						a.Show(
							"z(u) is 0, and so is its remainder",
							By(Normalized, outside, labeling[1].At(u), nat_div_mod.ZeroMod.At(L)))
					}))
				a.Show(
					"the tree checks, the bound and R at the plain ports",
					By(parts[1], labeling[0], labeling[1], below, off))
			})
		a.Backward(
			"the split conditions are the checks",
			func(a *Argument, split Fact) {
				a.Show(
					"read them back",
					By(split))
			})
	}),
})}
