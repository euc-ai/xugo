package port_map

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/relations/closure"
	"github.com/euc-ai/xugo/library/proofs/sets/function_iterate"
	"github.com/euc-ai/xugo/library/registry"
)

// PortRunEquivalence — the corner runs are the classes of an equivalence:
// port_run is the reflexive–transitive closure of a symmetric step, so it is
// reflexive and transitive, and a run read backwards is a run.
var PortRunEquivalence = portRunEquivalenceThm{family.Add(registry.ProofEntry{
	Name: "PortRunEquivalence",
	Key:  "prop_b452c03b4e8e83f8",
	Build: family.Theorem(
		Statement{
			Binders: "∀σ:(prod(num, num) → prod(num, num)). ∀C:set(prod(num, num)).",
			Conclusion: "(∀x:prod(num, num). port_run(σ, C, x, x)) ∧ " +
				"(∀x y:prod(num, num). port_run(σ, C, x, y) ⇒ port_run(σ, C, y, x)) ∧ " +
				"(∀x y z:prod(num, num). port_run(σ, C, x, y) ∧ port_run(σ, C, y, z) ⇒ port_run(σ, C, x, z))",
			Abbrev: Abbrev{
				{Name: "step", Text: "λu v:prod(num, num). " +
					"    snd(u) < 4 ∧ u ∉ C ∧ port_rot(σ(u)) = v ∨ (snd(v) < 4 ∧ v ∉ C ∧ port_rot(σ(v)) = u)"},
			},
		},
		func(a *Argument, σ *Arrow[dart, dart], C *Expr[Set[dart]]) {
			reflexive := a.Have(
				"a dart starts an empty run",
				"∀x:prod(num, num). port_run(σ, C, x, x)",
				By(PortRunDef, closure.ReflexiveTransitiveClosureDef))
			transitive := a.Have(
				"two runs meeting at a dart make one",
				"∀x y z:prod(num, num). port_run(σ, C, x, y) ∧ port_run(σ, C, y, z) ⇒ port_run(σ, C, x, z)",
				By(PortRunDef, closure.ReflexiveTransitiveClosureTransitive))
			symmetric := a.Have(
				"a run read backwards is a run",
				"∀x y:prod(num, num). port_run(σ, C, x, y) ⇒ port_run(σ, C, y, x)",
				Derive(func(a *Argument) {
					x, y := a.FixAs[dart](), a.FixAs[dart]()
					run := a.Assume()
					step := a.TermAs[Fun2[dart, dart, Bool]]("«step»")
					back := a.Have(
						"a step read backwards is a step, so a run back to x extends by it",
						"∀u v:prod(num, num). «step»(u, v) ∧ port_run(σ, C, u, x) ⇒ port_run(σ, C, v, x)",
						Derive(func(a *Argument) {
							u, v := a.FixAs[dart](), a.FixAs[dart]()
							premises := a.Conjuncts(
								a.Assume(),
								"u and v are joined by a step",
								"u runs back to x")
							a.Show(
								"v steps to u, then runs back to x",
								By(
									premises[0],
									premises[1],
									PortRunDef.At(σ, C, v, u),
									closure.ReflexiveTransitiveClosureStep.At(step, v, u),
									transitive.At(v, u, x)))
						}))
					a.Show(
						"carry the run back to x along the run from x to y",
						By(
							run,
							back,
							reflexive.At(x),
							PortRunDef.At(σ, C, x, y),
							closure.ReflexiveTransitiveClosurePreserves.At(
								step,
								a.TermAs[Set[dart]]("λw:prod(num, num). port_run(σ, C, w, x)"),
								x,
								y)))
				}))
			a.Show(
				"the three properties",
				By(reflexive, symmetric, transitive))
		}),
})}

// PortNextDart — the next dart of a corner run after a dart, the rotation of
// its mate, is a dart: σ pairs the darts among themselves, and rotation keeps
// the vertex and a port below 4.
var PortNextDart = portNextDartThm{family.Add(registry.ProofEntry{
	Name: "PortNextDart",
	Key:  "prop_6bb0d8243c0e88a4",
	Build: family.Theorem(Statement{
		Binders: "∀V:set(num). ∀σ:(prod(num, num) → prod(num, num)). ∀d:prod(num, num).",
		Hypotheses: []string{
			"port_map_on(V, σ)",
			"d ∈ port_darts(V)",
		},
		Conclusion: "«next»(d) ∈ port_darts(V)",
		Abbrev: Abbrev{
			{Name: "next", Text: "λx:prod(num, num). port_rot(σ(x))"},
		},
	}, func(
		a *Argument,
		V *Expr[Set[Nat]],
		σ *Arrow[dart, dart],
		d *Expr[dart],
		portMap, inDarts Fact,
	) {
		pairing := a.Conjuncts(
			a.Unfolded(portMap, PortMapOnDef),
			"V is finite",
			"σ fixes the pairs off the darts",
			"σ pairs the darts among themselves")
		a.Show(
			"the mate of a dart is a dart, and so is its rotation",
			By(inDarts, pairing[2].At(d), PortRotDart.At(V, a.TermAs[dart]("σ(d)"))))
	}),
})}

// PortStepPeriodic — rotation after pairing returns every dart to itself:
// it maps the finitely many darts to darts and is one-to-one on them, since
// pairing is an involution of the darts and rotation is one-to-one on ports
// below four, so the walk from a dart repeats a dart, and cancelling the
// common start of the repetition returns to the dart itself.
var PortStepPeriodic = portStepPeriodicThm{family.Add(registry.ProofEntry{
	Name: "PortStepPeriodic",
	Key:  "prop_55dbf1f94c2ab5c2",
	Build: family.Theorem(Statement{
		Binders: "∀V:set(num). ∀σ:(prod(num, num) → prod(num, num)). ∀d:prod(num, num).",
		Hypotheses: []string{
			"port_map_on(V, σ)",
			"d ∈ port_darts(V)",
		},
		Conclusion: "∃p:num. 0 < p ∧ function_iterate(«next», p, d) = d",
		Abbrev: Abbrev{
			{Name: "next", Text: "λx:prod(num, num). port_rot(σ(x))"},
		},
	}, func(
		a *Argument,
		V *Expr[Set[Nat]],
		σ *Arrow[dart, dart],
		d *Expr[dart],
		portMap, inDarts Fact,
	) {
		D := a.TermAs[Set[dart]]("port_darts(V)")
		T := a.TermAs[Fun[dart, dart]]("«next»")
		pairing := a.Conjuncts(
			a.Unfolded(portMap, PortMapOnDef),
			"V is finite",
			"σ fixes the pairs off the darts",
			"σ pairs the darts among themselves")
		maps := a.Have(
			"the step maps darts to darts",
			"∀x:prod(num, num). x ∈ port_darts(V) ⇒ «next»(x) ∈ port_darts(V)",
			By(portMap, PortNextDart))
		rotation := a.Have(
			"rotation is one-to-one on pairs with port below 4",
			"∀u v:prod(num, num). snd(u) < 4 ∧ snd(v) < 4 ∧ port_rot(u) = port_rot(v) ⇒ u = v",
			Derive(func(a *Argument) {
				u, v := a.FixAs[dart]("u"), a.FixAs[dart]("v")
				given := a.Assume()
				parts := a.Have(
					"the rotations agree in vertex and in rotated port",
					"fst(u) = fst(v) ∧ rem(snd(u) + 1, 4) = rem(snd(v) + 1, 4)",
					By(
						given,
						PortRotDef.At(u),
						PortRotDef.At(v),
						pairs.PairEq.At(
							a.TermAs[Nat]("fst(u)"),
							a.TermAs[Nat]("rem(snd(u) + 1, 4)"),
							a.TermAs[Nat]("fst(v)"),
							a.TermAs[Nat]("rem(snd(v) + 1, 4)"))))
				port := a.Have(
					"ports below 4 with the same successor modulo 4 agree",
					"snd(u) = snd(v)",
					ByArith(given, parts))
				a.Show(
					"a pair is its vertex and its port",
					By(parts, port, pairs.PairEta.At(u), pairs.PairEta.At(v)))
			}))
		oneToOne := a.Have(
			"the step is one-to-one on the darts",
			"∀x y:prod(num, num). x ∈ port_darts(V) ∧ y ∈ port_darts(V) ∧ «next»(x) = «next»(y) ⇒ x = y",
			Derive(func(a *Argument) {
				x, y := a.FixAs[dart]("x"), a.FixAs[dart]("y")
				given := a.Conjuncts(
					a.Assume(),
					"x is a dart",
					"y is a dart",
					"x and y take one step to the same dart")
				mates := a.Have(
					"the mates of x and y are darts, paired back to x and y",
					"σ(x) ∈ port_darts(V) ∧ σ(σ(x)) = x ∧ σ(y) ∈ port_darts(V) ∧ σ(σ(y)) = y",
					By(given[0], given[1], pairing[2].At(x), pairing[2].At(y)))
				ports := a.Have(
					"their ports are below 4",
					"snd(σ(x)) < 4 ∧ snd(σ(y)) < 4",
					By(
						mates,
						PortDartMember.At(V, a.TermAs[dart]("σ(x)")),
						PortDartMember.At(V, a.TermAs[dart]("σ(y)"))))
				a.Show(
					"rotation is one-to-one, so the mates agree, and so do x and y",
					By(given[2], mates, ports, rotation.At(a.TermAs[dart]("σ(x)"), a.TermAs[dart]("σ(y)"))))
			}))
		cancel := a.Have(
			"a repetition after i steps cancels to one from the start",
			Statement{
				Binders: "∀i:num. ∀x:prod(num, num). ∀k:num.",
				Hypotheses: []string{
					"x ∈ port_darts(V)",
					"function_iterate(«next», i, x) = function_iterate(«next», i + k, x)",
				},
				Conclusion: "function_iterate(«next», k, x) = x",
			},
			Derive(func(a *Argument) {
				a.Induct("i")
				a.Base(
					"no steps to cancel",
					func(a *Argument) {
						x := a.FixAs[dart]("x")
						a.FixAs[Nat]("k")
						given := a.Assume()
						a.Show(
							"the repetition is the return itself",
							By(
								Normalized,
								given,
								nat_arith.FunctionIterateZero.At(T, x),
								a.Have(
									"no steps add nothing",
									"0 + k = k",
									ByArith())))
					})
				a.Step(
					"cancel the last of the common steps",
					func(a *Argument, ih Fact) {
						x := a.FixAs[dart]("x")
						k := a.FixAs[Nat]("k")
						given := a.Conjuncts(
							a.Assume(),
							"x is a dart",
							"the walks of i + 1 and i + 1 + k steps meet")
						i := a.TermAs[Nat]("i")
						ik := a.TermAs[Nat]("i + k")
						earlier := a.Have(
							"one step before, the walks met already",
							"function_iterate(«next», i, x) = function_iterate(«next», i + k, x)",
							By(
								given[1],
								a.Have(
									"the longer walk is one step past i + k",
									"suc(i) + k = suc(i + k)",
									ByArith()),
								nat_arith.FunctionIterateSuc.At(T, i, x),
								nat_arith.FunctionIterateSuc.At(T, ik, x),
								function_iterate.IterateStaysIn.At(D, T, x, i),
								function_iterate.IterateStaysIn.At(D, T, x, ik),
								maps,
								given[0],
								oneToOne.At(
									a.TermAs[dart]("function_iterate(«next», i, x)"),
									a.TermAs[dart]("function_iterate(«next», i + k, x)"))))
						a.Show(
							"so the induction hypothesis cancels the rest",
							By(given[0], earlier, ih.At(x, k)))
					})
			}))
		i, _, repeat := a.Obtain2As[Nat, Nat](
			"the walk from d repeats a dart among the first card(port_darts(V)) + 1 steps",
			"∃i j:num. "+
				"    i < j ∧ "+
				"    j ≤ card(port_darts(V)) ∧ "+
				"    function_iterate(«next», i, d) = function_iterate(«next», j, d)",
			By(
				pairing[0],
				maps,
				inDarts,
				PortDartsFinite.At(V),
				a.Have(
					"the count bounds itself",
					"card(port_darts(V)) ≤ card(port_darts(V))",
					ByArith()),
				function_iterate.IterateRepeats.At(D, T, d, a.TermAs[Nat]("card(port_darts(V))"))))
		a.Take(a.TermAs[Nat]("j - i"))
		a.Show(
			"cancel the first i steps of the repetition",
			ByArith(repeat, cancel.At(i, d, a.TermAs[Nat]("j - i")), inDarts))
	}),
})}
