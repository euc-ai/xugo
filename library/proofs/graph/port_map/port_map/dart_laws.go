package port_map

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_div_mod"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_product"
	"github.com/euc-ai/xugo/library/registry"
)

// PortDartMember — a pair is a dart of V exactly when its vertex lies in V and
// its port is one of the four below 4: membership in the product read by
// projections.
var PortDartMember = portDartMemberThm{family.Add(registry.ProofEntry{
	Name: "PortDartMember",
	Key:  "prop_41c1976ddc0aa10e",
	Build: family.Theorem("∀V:set(num). ∀d:prod(num, num). d ∈ port_darts(V) ⇔ fst(d) ∈ V ∧ snd(d) < 4",
		func(a *Argument, V *Expr[Set[Nat]], d *Expr[dart]) {
			a.Show(
				"membership in the product of the vertices and the four ports reads componentwise",
				BySets(
					PortDartsDef.At(V),
					set_product.InCrossProjections.At(V, a.TermAs[Set[Nat]]("{i:num | i < 4}"), d)))
		}),
})}

// PortDartAt — the pair of a vertex and a port index is a dart exactly when the
// vertex lies in V and the index is below 4.
var PortDartAt = portDartAtThm{family.Add(registry.ProofEntry{
	Name: "PortDartAt",
	Key:  "prop_f52b37b41258fa19",
	Build: family.Theorem("∀V:set(num). ∀v i:num. (v, i) ∈ port_darts(V) ⇔ v ∈ V ∧ i < 4",
		func(a *Argument, V *Expr[Set[Nat]], v, i *Expr[Nat]) {
			a.Show(
				"membership of a pair in the product reads componentwise",
				BySets(PortDartsDef.At(V), set_product.InCross.At(V, a.TermAs[Set[Nat]]("{i:num | i < 4}"), v, i)))
		}),
})}

// PortDartsFinite — finitely many vertices carry finitely many darts, four at
// each.
var PortDartsFinite = portDartsFiniteThm{family.Add(registry.ProofEntry{
	Name: "PortDartsFinite",
	Key:  "prop_4d4bb0c5009924dd",
	Build: family.Theorem(Statement{
		Binders:    "∀V:set(num).",
		Hypotheses: []string{"finite(V)"},
		Conclusion: "finite(port_darts(V))",
	}, func(a *Argument, V *Expr[Set[Nat]], finite Fact) {
		a.Show(
			"the product of V with the four port indices is finite",
			By(
				finite,
				PortDartsDef.At(V),
				num_segment.FiniteBelowStrict.At(a.TermAs[Nat]("4")),
				finite_set.FiniteProduct.At(V, a.TermAs[Set[Nat]]("{i:num | i < 4}"))))
	}),
})}

// PortDartsMonotone — the darts over a subset of the vertices are darts over
// the whole set.
var PortDartsMonotone = portDartsMonotoneThm{family.Add(registry.ProofEntry{
	Name: "PortDartsMonotone",
	Key:  "prop_36798d78f8ec6ca3",
	Build: family.Theorem(Statement{
		Binders:    "∀U V:set(num).",
		Hypotheses: []string{"U ⊆ V"},
		Conclusion: "port_darts(U) ⊆ port_darts(V)",
	}, func(a *Argument, U, V *Expr[Set[Nat]], included Fact) {
		a.Show(
			"a dart over U has its vertex in V",
			Simp(Fwd(PortDartsDef)),
			BySets(
				included,
				set_product.InCrossProjections.Inst(TypeBinder.BindA[Nat](), TypeBinder.BindB[Nat]())))
	}),
})}

// PortRotDart — rotating a dart to the next port of its vertex gives a dart.
var PortRotDart = portRotDartThm{family.Add(registry.ProofEntry{
	Name: "PortRotDart",
	Key:  "prop_a707dbb69f8ee66f",
	Build: family.Theorem(Statement{
		Binders:    "∀V:set(num). ∀d:prod(num, num).",
		Hypotheses: []string{"d ∈ port_darts(V)"},
		Conclusion: "port_rot(d) ∈ port_darts(V)",
	}, func(a *Argument, V *Expr[Set[Nat]], d *Expr[dart], isDart Fact) {
		vertex := a.Have(
			"the vertex of d lies in V",
			"fst(d) ∈ V",
			By(isDart, PortDartMember.At(V, d)))
		nextPort := a.Have(
			"the next port in cyclic order is again below 4",
			"rem(snd(d) + 1, 4) < 4",
			By(nat_div_mod.Division.At(a.TermAs[Nat]("snd(d) + 1"), a.TermAs[Nat]("4"))))
		a.Show(
			"rotation keeps the vertex and moves to that port",
			By(
				vertex,
				nextPort,
				PortRotDef.At(d),
				PortDartAt.At(V, a.TermAs[Nat]("fst(d)"), a.TermAs[Nat]("rem(snd(d) + 1, 4)"))))
	}),
})}

// PortInnerMate — σ exchanges an inner dart, one it does not fix, with a
// distinct inner dart and sends that one back.
var PortInnerMate = portInnerMateThm{family.Add(registry.ProofEntry{
	Name: "PortInnerMate",
	Key:  "prop_2120b44bec2b0c53",
	Build: family.Theorem(Statement{
		Binders: "∀V:set(num). ∀σ:(prod(num, num) → prod(num, num)). ∀d:prod(num, num).",
		Hypotheses: []string{
			"port_map_on(V, σ)",
			"d ∈ port_darts(V) ∖ port_open(V, σ)",
		},
		Conclusion: "σ(d) ∈ port_darts(V) ∖ port_open(V, σ) ∧ σ(σ(d)) = d ∧ σ(d) ≠ d",
	}, func(
		a *Argument,
		V *Expr[Set[Nat]],
		σ *Arrow[dart, dart],
		d *Expr[dart],
		mapped, inner Fact,
	) {
		moved := a.Have(
			"an inner dart is a dart that σ moves",
			"d ∈ port_darts(V) ∧ σ(d) ≠ d",
			BySets(inner, PortOpenDef.At(V, σ)))
		mate := a.Have(
			"σ sends a dart to a dart and back",
			"σ(d) ∈ port_darts(V) ∧ σ(σ(d)) = d",
			By(mapped, moved, PortMapOnDef.At(V, σ)))
		a.Show(
			"so σ moves the mate as well",
			BySets(moved, mate, PortOpenDef.At(V, σ)))
	}),
})}

// PortSimpleDart — u is joined to v in the simple graph exactly when some dart
// at u is paired with a dart at v and the two vertices differ.
var PortSimpleDart = portSimpleDartThm{family.Add(registry.ProofEntry{
	Name: "PortSimpleDart",
	Key:  "prop_e626dc9d31bd0e82",
	Build: family.Theorem(Statement{
		Binders:    "∀V:set(num). ∀σ:(prod(num, num) → prod(num, num)). ∀u v:num.",
		Hypotheses: []string{"u ∈ V"},
		Conclusion: "port_simple(σ, u, v) ⇔ " +
			"∃d:prod(num, num). d ∈ port_darts(V) ∧ fst(d) = u ∧ fst(σ(d)) = v ∧ u ≠ v",
	}, func(
		a *Argument,
		V *Expr[Set[Nat]],
		σ *Arrow[dart, dart],
		u, v *Expr[Nat],
		uIn Fact,
	) {
		a.Iff()
		a.Forward(
			"an edge from u to v leaves u through one of its ports",
			func(b *Argument, adjacent Fact) {
				i, port := b.ObtainAs[Nat](
					"the edge leaves u through port i",
					"∃i:num. i < 4 ∧ fst(σ((u, i))) = v",
					By(adjacent, PortSimpleDef.At(σ, u, v), PortStepDef.At(σ, u, v)))
				b.Take(b.TermAs[dart]("(u, i)"))
				b.Show(
					"the dart (u, i) realizes the edge",
					By(port, uIn, adjacent, PortSimpleDef.At(σ, u, v), PortDartAt.At(V, u, i), pairs.Fst.At(u, i)))
			})
		a.Backward(
			"a dart from u to v gives the edge",
			func(b *Argument, realized Fact) {
				d, realizes := b.UnpackAs[dart](realized, "d")
				step := b.Have(
					"the port of d leads from u to v",
					"∃i:num. i < 4 ∧ fst(σ((u, i))) = v",
					By(Normalized, realizes, PortDartMember.At(V, d), pairs.PairEta.At(d)))
				b.Show(
					"a step between distinct vertices is an edge",
					By(step, realizes, PortSimpleDef.At(σ, u, v), PortStepDef.At(σ, u, v)))
			})
	}),
})}

// PortRotCycle — rotation runs through the four ports of a vertex in order and
// returns from the last to the first.
var PortRotCycle = portRotCycleThm{family.Add(registry.ProofEntry{
	Name: "PortRotCycle",
	Key:  "prop_b187dfc62cceb94f",
	Build: family.Theorem("∀v:num. "+
		"    port_rot((v, 0)) = (v, 1) ∧ "+
		"    port_rot((v, 1)) = (v, 2) ∧ "+
		"    port_rot((v, 2)) = (v, 3) ∧ "+
		"    port_rot((v, 3)) = (v, 0)",
		func(a *Argument, v *Expr[Nat]) {
			next := a.Have(
				"rotation keeps the vertex and moves to the next port modulo 4",
				"∀i:num. port_rot((v, i)) = (v, rem(i + 1, 4))",
				Derive(func(b *Argument) {
					i := b.FixAs[Nat]("i")
					b.Show(
						"read the definition at the pair (v, i)",
						By(Normalized, PortRotDef.At(b.TermAs[dart]("(v, i)")), pairs.Fst.At(v, i), pairs.Snd.At(v, i)))
				}))
			a.Show(
				"the remainders of 1, 2 and 3 modulo 4 are themselves, and that of 4 is 0",
				ByArith(
					Normalized,
					Broadcast,
					next.At(a.TermAs[Nat]("0")),
					next.At(a.TermAs[Nat]("1")),
					next.At(a.TermAs[Nat]("2")),
					next.At(a.TermAs[Nat]("3")),
					nat_div_mod.ModLessThan.At(a.TermAs[Nat]("0 + 1"), a.TermAs[Nat]("4")),
					nat_div_mod.ModLessThan.At(a.TermAs[Nat]("1 + 1"), a.TermAs[Nat]("4")),
					nat_div_mod.ModLessThan.At(a.TermAs[Nat]("2 + 1"), a.TermAs[Nat]("4")),
					nat_div_mod.ModRefl.At(a.TermAs[Nat]("4"))))
		}),
})}

// PortDartsUnion — the darts of a union of vertex sets are the darts of the one
// together with those of the other.
var PortDartsUnion = portDartsUnionThm{family.Add(registry.ProofEntry{
	Name: "PortDartsUnion",
	Key:  "prop_ac1e0157a16c71c",
	Build: family.Theorem("∀V W:set(num). port_darts(V ∪ W) = port_darts(V) ∪ port_darts(W)",
		func(a *Argument, V, W *Expr[Set[Nat]]) {
			union := a.TermAs[Set[Nat]]("V ∪ W")
			members := a.Have(
				"a dart of V ∪ W sits at a vertex of V or of W",
				"∀d:prod(num, num). d ∈ port_darts(V ∪ W) ⇔ d ∈ port_darts(V) ∪ port_darts(W)",
				a.ForEach(func(d *Expr[Prod[Nat, Nat]]) Action {
					return BySets(At(PortDartMember, V, d), At(PortDartMember, W, d), At(PortDartMember, union, d))
				}))
			a.Show(
				"sets with the same members are equal",
				By(
					members,
					set_basic.Extension.At(
						a.TermAs[Set[Prod[Nat, Nat]]]("port_darts(V ∪ W)"),
						a.TermAs[Set[Prod[Nat, Nat]]]("port_darts(V) ∪ port_darts(W)"))))
		}),
})}

// PortDartsDisjoint — disjoint vertex sets have disjoint darts, a dart sitting
// at a vertex of its own set.
var PortDartsDisjoint = portDartsDisjointThm{family.Add(registry.ProofEntry{
	Name: "PortDartsDisjoint",
	Key:  "prop_b48d65ad104ed40f",
	Build: family.Theorem(Statement{
		Binders: "∀V W:set(num).",
		Hypotheses: []string{
			"disjoint(V, W)",
		},
		Conclusion: "disjoint(port_darts(V), port_darts(W))",
	},
		func(a *Argument, V, W *Expr[Set[Nat]], disjoint Fact) {
			outside := a.Have(
				"a dart of V is no dart of W",
				"∀d:prod(num, num). d ∈ port_darts(V) ⇒ d ∉ port_darts(W)",
				Derive(func(b *Argument) {
					d := b.FixAs[Prod[Nat, Nat]]("d")
					onV := b.Assume()
					b.Show(
						"its vertex lies in V, which W does not meet",
						BySets(At(PortDartMember, V, d), At(PortDartMember, W, d), disjoint, onV))
				}))
			a.Show(
				"so the darts of V and W are disjoint",
				BySets(outside))
		}),
})}
