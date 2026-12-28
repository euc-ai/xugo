package port_map

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/registry"
)

// PortLiftCopy — a copy of a window lifts flows as the window does: π maps W one-to-one onto U,
// carrying the darts of C to those of D, the pairing σ off C to the pairing τ off D and the list c
// to the list b; if U lifts along b cut at D, W lifts along c cut at C. Two flows of U lifting a
// pair of lists along b, read through π, are flows of W (PortFlowPullback) taking at c the values
// the flows of U take at b, and their total over W is the total over U (PortTotalPullback).
var PortLiftCopy = portLiftCopyThm{family.Add(registry.ProofEntry{
	Name: "PortLiftCopy",
	Key:  "prop_8097896a3d77de69",
	Build: family.Theorem(Statement{
		Binders: "∀U W:set(num). " +
			"∀τ σ:(prod(num, num) → prod(num, num)). " +
			"∀π:(num → num). " +
			"∀C D:set(prod(num, num)). " +
			"∀k:num. " +
			"∀b c:(num → prod(num, num)).",
		Hypotheses: []string{
			"bijective_on(W, U, π)",
			"∀d:prod(num, num). d ∈ port_darts(W) ⇒ (d ∈ C ⇔ port_dart_map(π, d) ∈ D)",
			"∀d:prod(num, num). d ∈ port_darts(W) ∧ d ∉ C ⇒ port_dart_map(π, σ(d)) = τ(port_dart_map(π, d))",
			"∀i:num. i < k ⇒ port_dart_map(π, c(i)) = b(i)",
			"port_lifts(U, τ, D, k, b)",
		},
		Conclusion: "port_lifts(W, σ, C, k, c)",
	},
		func(
			a *Argument,
			U, W *Expr[Set[Nat]],
			τ, σ *Arrow[dart, dart],
			π *Arrow[Nat, Nat],
			C, D *Expr[dartSet],
			k *Expr[Nat],
			b, c *Arrow[Nat, dart],
			bijective, cuts, pairings, listed, lifts Fact,
		) {
			into := a.Have(
				"π maps W into U",
				"image(π, W) ⊆ U",
				BySets(bijective, functions.BijectiveOnDef.At(W, U, π)))
			carried := a.Have(
				"π carries each dart of W off C to a dart of U off D, with its σ-mate to the τ-mate",
				Statement{
					Binders: "∀d:prod(num, num).",
					Hypotheses: []string{
						"d ∈ port_darts(W)",
						"d ∉ C",
					},
					Conclusion: "port_dart_map(π, d) ∉ D ∧ port_dart_map(π, σ(d)) = τ(port_dart_map(π, d))",
				},
				By(cuts, pairings))
			liftsU := a.Simplified(lifts, Fwd(PortLiftsDef))
			a.Do(Simp(Fwd(PortLiftsDef)))
			x := a.FixAs[Fun[Nat, Real]]("x")
			y := a.FixAs[Fun[Nat, Real]]("y")
			zero := a.Assume()
			f, g, lifted := a.Obtain2As[Fun[dart, Real], Fun[dart, Real]](
				"U lifts x and y along b to flows f and g",
				"∃f g:(prod(num, num) → real). "+
					"    port_flow(U, τ, D, f) ∧ "+
					"    port_flow(U, τ, D, g) ∧ "+
					"    (∀i:num. i < k ⇒ f(b(i)) = x(i) ∧ g(b(i)) = y(i)) ∧ "+
					"    port_total(U, f, g) = port_area(k, x, y)",
				By(liftsU.At(x, y), zero))
			lift := a.Conjuncts(
				lifted,
				"f is a flow of U cut at D",
				"so is g",
				"they take the values of x and y along b",
				"and their total is the area of x and y")
			flowF, flowG, values, area := lift[0], lift[1], lift[2], lift[3]
			a.Take(a.TermAs[Fun[dart, Real]]("λd:prod(num, num). f(port_dart_map(π, d))"))
			a.Take(a.TermAs[Fun[dart, Real]]("λd:prod(num, num). g(port_dart_map(π, d))"))
			a.Show(
				"f and g read through π lift x and y along c",
				By(
					Normalized,
					into,
					carried,
					flowF,
					flowG,
					listed,
					values,
					area,
					bijective,
					At(PortFlowPullback, U, W, τ, σ, π, C, D, f),
					At(PortFlowPullback, U, W, τ, σ, π, C, D, g),
					At(PortTotalPullback, W, U, π, f, g)))
		}),
})}
