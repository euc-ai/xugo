package port_map

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_div_mod"
	"github.com/euc-ai/xugo/library/registry"
)

// PortMateOffOpenings — leaving aside a set C of openings, σ pairs the
// remaining darts among themselves: the mate of a dart off C is a dart off C,
// and its mate is the dart again. An opening is fixed by σ, so a mate in C
// would be the dart itself.
var PortMateOffOpenings = portMateOffOpeningsThm{family.Add(registry.ProofEntry{
	Name: "PortMateOffOpenings",
	Key:  "prop_22c5eb6351886596",
	Build: family.Theorem(Statement{
		Binders: "∀V:set(num). " +
			"∀σ:(prod(num, num) → prod(num, num)). " +
			"∀C:set(prod(num, num)). " +
			"∀d:prod(num, num).",
		Hypotheses: []string{
			"port_map_on(V, σ)",
			"C ⊆ port_open(V, σ)",
			"d ∈ port_darts(V) ∖ C",
		},
		Conclusion: "σ(d) ∈ port_darts(V) ∖ C ∧ σ(σ(d)) = d",
	}, func(
		a *Argument,
		V *Expr[Set[Nat]],
		σ *Arrow[dart, dart],
		C *Expr[Set[dart]],
		d *Expr[dart],
		mapped, openings, outside Fact,
	) {
		mate := a.Have(
			"σ sends the dart d to a dart and back",
			"σ(d) ∈ port_darts(V) ∧ σ(σ(d)) = d",
			BySets(mapped, outside, PortMapOnDef.At(V, σ)))
		a.Show(
			"the openings in C are fixed by σ, so a mate in C would be d itself",
			BySets(openings, outside, mate, PortOpenDef.At(V, σ)))
	}),
})}

// PortRotVertex — rotation keeps the vertex of a pair and lands on one of the
// four ports: it moves the port to the next one modulo 4.
var PortRotVertex = portRotVertexThm{family.Add(registry.ProofEntry{
	Name: "PortRotVertex",
	Key:  "prop_f9c3ef64fd077a88",
	Build: family.Theorem("∀d:prod(num, num). fst(port_rot(d)) = fst(d) ∧ snd(port_rot(d)) < 4",
		func(a *Argument, d *Expr[dart]) {
			vertex := a.TermAs[Nat]("fst(d)")
			next := a.TermAs[Nat]("rem(snd(d) + 1, 4)")
			a.Show(
				"the rotated pair has the vertex of d and the next port modulo 4",
				ByArith(
					PortRotDef.At(d),
					pairs.Fst.At(vertex, next),
					pairs.Snd.At(vertex, next),
					nat_div_mod.Division.At(a.TermAs[Nat]("snd(d) + 1"), a.TermAs[Nat]("4"))))
		}),
})}
