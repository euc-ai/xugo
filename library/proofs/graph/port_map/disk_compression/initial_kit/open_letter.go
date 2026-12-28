package initial_kit

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/port_map"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/port_surgery"
	"github.com/euc-ai/xugo/library/proofs/iterate/monoidal"
	"github.com/euc-ai/xugo/library/proofs/iterate/nat/nat_sum"
	"github.com/euc-ai/xugo/library/registry"
)

// PendantOpenLetter — at an open dart (v, p) of a disk with a pendant hung at each terminal, a
// record over v reads the pendant letter there: x(i) at the new terminal (N + i, 0), and 0 at
// every other open dart. The letter at a dart d is written as a boundary value reads its word, as
// the sum of x over the terminals i with (N + i, 0) = d: one index at a new terminal and none
// elsewhere. A record over a vertex of V vanishes at the open darts of σ off the terminals, and an
// open dart of the hung map at v is one of them, since the hung map agrees with σ off the terminals
// (PortHangInside) and carries each terminal to a pendant (PortHangStub). A record over the
// pendant N + i reads x(i) at port 0 and 0 at ports 2 and 3, and port 1 is not open, the hung map
// joining it to the terminal b(i).
var PendantOpenLetter = pendantOpenLetterThm{family.Add(registry.ProofEntry{
	Name: "PendantOpenLetter",
	Key:  "prop_e1fa3ebfb3949a85",
	Build: family.Theorem(Statement{
		Binders: "∀V:set(num). " +
			"∀σ:(prod(num, num) → prod(num, num)). " +
			"∀s N:num. " +
			"∀b:(num → prod(num, num)). " +
			"∀x:(num → num). " +
			"∀v:num. " +
			"∀φ:(num → num). " +
			"∀p:num.",
		Hypotheses: []string{
			"injective_on({i:num | i < s}, b)",
			"port_boundary(s, b) ⊆ port_open(V, σ)",
			"∀u:num. u ∈ V ⇒ u < N",
			"(v, p) ∈ port_open(V ∪ «pendants», port_hang(σ, s, N, b))",
			"v ∈ V ∧ (∀q:num. q < 4 ∧ (v, q) ∈ port_open(V, σ) ∧ (v, q) ∉ port_boundary(s, b) ⇒ φ(q) = 0) ∨ " +
				"(N ≤ v ∧ v < N + s ∧ φ(0) = φ(1) ∧ φ(2) = 0 ∧ φ(3) = 0)",
			"∀z:num. z < s ∧ v = N + z ⇒ φ(0) = x(z)",
		},
		Conclusion: "φ(p) = sum({i:num | i < s ∧ (N + i, 0) = (v, p)}, x)",
		Abbrev: Abbrev{
			{Name: "pendants", Text: "{u:num | N ≤ u ∧ u < N + s}"},
		},
	},
		func(
			a *Argument,
			V *Expr[Set[Nat]],
			σ *Arrow[Prod[Nat, Nat], Prod[Nat, Nat]],
			s, N *Expr[Nat],
			b *Arrow[Nat, Prod[Nat, Nat]],
			x *Arrow[Nat, Nat],
			v *Expr[Nat],
			φ *Arrow[Nat, Nat],
			p *Expr[Nat],
			distinct, terminals, below, open, record, letter Fact,
		) {
			hung := a.TermAs[Set[Nat]]("V ∪ «pendants»")
			τ := a.TermAs[Fun[Prod[Nat, Nat], Prod[Nat, Nat]]]("port_hang(σ, s, N, b)")
			stubsBelow := a.Have(
				"the terminals lie at vertices of V, below N",
				"∀j:num. j < s ⇒ fst(b(j)) < N",
				Derive(func(c *Argument) {
					j := c.FixAs[Nat]("j")
					inRange := c.Assume()
					c.Show(
						"an open dart of V lies at a vertex of V",
						By(inRange, terminals, below, At(port_map.PortBoundaryOpenStub, V, σ, s, j, b)))
				}))
			crossing := a.Have(
				"the hung map joins each terminal b(i) to port 1 of its pendant",
				Statement{
					Binders: "∀i:num.",
					Hypotheses: []string{
						"i < s",
					},
					Conclusion: "port_hang(σ, s, N, b, b(i)) = (N + i, 1) ∧ port_hang(σ, s, N, b, (N + i, 1)) = b(i)",
				},
				Derive(func(c *Argument) {
					i := c.FixAs[Nat]("i")
					inRange := c.Assume()
					c.Show(
						"as the hung map sews the stubs",
						By(distinct, stubsBelow, inRange, At(port_surgery.PortHangStub, σ, s, N, b, i)))
				}))
			fixed := a.Have(
				"(v, p) is a dart of the hung map that it fixes",
				"p < 4 ∧ port_hang(σ, s, N, b, (v, p)) = (v, p)",
				BySets(open, port_map.PortOpenDef.At(hung, τ), port_map.PortDartAt.At(hung, v, p)))
			a.Show(
				"the record reads the pendant letter at (v, p)",
				record.SplitDisj(
					LeftHolds(
						"over a vertex of V the dart is open in V off the terminals, where both sides are 0",
						Given(func(c *Argument, overV Fact) {
							vanishing := c.Conjuncts(
								overV,
								"v is a vertex of V",
								"where the record vanishes at the open darts off the terminals")
							apart := c.Have(
								"no terminal is (v, p): the hung map carries b(i) to the pendant N + i, beyond v",
								"∀i:num. i < s ⇒ b(i) ≠ (v, p)",
								Derive(func(d *Argument) {
									i := d.FixAs[Nat]("i")
									inRange := d.Assume()
									d.Show(
										"the hung map fixes (v, p) and moves b(i) to (N + i, 1)",
										ByArith(
											crossing.At(i),
											below.At(v),
											vanishing[0],
											fixed,
											inRange,
											pairs.PairEq.At(d.TermAs[Nat]("N + i"), d.TermAs[Nat]("1"), v, p)))
								}))
							notTerminal := c.Have(
								"so (v, p) is no terminal",
								"(v, p) ∉ port_boundary(s, b)",
								BySets(apart, port_map.PortBoundaryDef.At(s, b)))
							openInV := c.Have(
								"the hung map agrees with σ there, so σ fixes (v, p)",
								"(v, p) ∈ port_open(V, σ)",
								BySets(
									At(port_surgery.PortHangInside, σ, s, N, b, c.TermAs[Prod[Nat, Nat]]("(v, p)")),
									below.At(v),
									pairs.Fst.At(v, p),
									vanishing[0],
									fixed,
									notTerminal,
									port_map.PortOpenDef.At(V, σ),
									port_map.PortDartAt.At(V, v, p)))
							beyond := c.Have(
								"every pendant lies beyond v",
								"∀i:num. N + i ≠ v",
								ByArith(below.At(v), vanishing[0]))
							none := c.Have(
								"so no new terminal sits at (v, p)",
								"{i:num | i < s ∧ (N + i, 0) = (v, p)} = ∅",
								BySets(beyond, pairs.PairEq))
							c.Show(
								"the record vanishes there, as the empty sum does",
								By(vanishing[1].At(p), fixed, openInV, notTerminal, none, nat_sum.Clauses))
						})),
					RightHolds(
						"over a pendant N + i, port 1 is not open, port 0 reads x(i) and ports 2 and 3 read 0",
						Given(func(c *Argument, overPendant Fact) {
							pendant := c.Conjuncts(
								overPendant,
								"N ≤ v",
								"v < N + s",
								"ports 0 and 1 read one label",
								"port 2 reads 0",
								"port 3 reads 0")
							i, at := c.ObtainAs[Nat](
								"v is the pendant N + i of a terminal i",
								"∃i:num. i < s ∧ v = N + i",
								Witness(c.TermAs[Nat]("v - N")),
								ByArith(pendant[0], pendant[1]))
							index := c.Conjuncts(
								at,
								"i is a terminal",
								"whose pendant is v")
							terminalVertex := c.Have(
								"the terminal b(i) is an open dart of V",
								"fst(b(i)) ∈ V",
								By(index[0], terminals, At(port_map.PortBoundaryOpenStub, V, σ, s, i, b)))
							apart := c.Have(
								"its vertex lies below N, so it is not v",
								"fst(b(i)) ≠ v",
								ByArith(pendant[0], below.At(c.TermAs[Nat]("fst(b(i))")), terminalVertex))
							crossed := c.Have(
								"so port 1 of the pendant, which the hung map joins to b(i), is not open",
								"p ≠ 1",
								By(crossing.At(i), index[0], index[1], fixed, apart, pairs.Fst.At(v, c.TermAs[Nat]("1"))))
							c.Cases(c.TermAs[Bool]("p = 0"))
							c.When(
								"port 0 is the new terminal (N + i, 0), whose letter the record reads",
								func(d *Argument, zero Fact) {
									only := d.Have(
										"only the terminal i hangs its pendant at (v, p)",
										"∀j:num. (N + j, 0) = (v, p) ⇔ j = i",
										Derive(func(e *Argument) {
											e.FixAs[Nat]("j")
											e.Show(
												"as v = N + i and p = 0",
												ByArith(index[1], zero, pairs.PairEq.At(e.TermAs[Nat]("N + j"), e.TermAs[Nat]("0"), v, p)))
										}))
									single := d.Have(
										"the letters at (v, p) are those of i alone",
										"{j:num | j < s ∧ (N + j, 0) = (v, p)} = {i}",
										BySets(only, index[0]))
									one := d.Have(
										"a sum over one index is its term",
										"sum({i}, x) = x(i)",
										Unfold(nat_sum.NatSumDef),
										By(nat_sum.MonoidalNatAdd, monoidal.Sing.At(d.TermAs[Op[Nat]]("+"), x, i)))
									d.Show(
										"the record reads x(i) at port 0",
										By(single, one, zero, index[1], index[0], letter.At(i)))
								})
							c.Otherwise(
								"the other open ports of the pendant are 2 and 3, where no letter sits",
								func(d *Argument, nonzero Fact) {
									none := d.Have(
										"no new terminal sits at (v, p)",
										"{j:num | j < s ∧ (N + j, 0) = (v, p)} = ∅",
										BySets(nonzero, pairs.PairEq))
									rest := d.Have(
										"the open ports left are 2 and 3",
										"p = 2 ∨ p = 3",
										ByArith(fixed, nonzero, crossed))
									d.Show(
										"where the record reads 0, as the empty sum does",
										By(rest, pendant[3], pendant[4], none, nat_sum.Clauses))
								})
						}))))
		}),
})}
