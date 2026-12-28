package disk_knit

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/registry"
)

// DiskGateAppendPasses — a gate with one more coordinate passes the charges exactly when the gate
// does and the new coordinate's test holds: below the old size the appended gate is the old one.
var DiskGateAppendPasses = diskGateAppendPassesThm{family.Add(registry.ProofEntry{
	Name: "DiskGateAppendPasses",
	Key:  "prop_622bd8b0c97a2e78",
	Build: family.Theorem("∀G:disk_gate. ∀l h b:int. ∀v:(num → int). "+
		"    disk_gate_passes(disk_gate_append(G, l, h), b, v) ⇔ "+
		"    disk_gate_passes(G, b, v) ∧ b * l + v(G.size) ≤ h",
		func(a *Argument, G *Expr[DiskGate], l, h, b *Expr[Int], v *Arrow[Nat, Int]) {
			size := a.TermAs[Nat]("G.size")
			// The appended gate has one coordinate more, the old slope and limit below the old size and
			// l and h at it; both sides then test every coordinate below the new size.
			a.Do(Simp(
				Fwd(DiskGateAppendDef),
				Fwd(DiskGatePassesDef),
				Fwd(DiskCoordinateAppendDef),
				DiskGateData.Parts))
			a.Iff()
			a.Forward(
				"the old tests and the new one give each test of the appended gate",
				func(c *Argument, tests Fact) {
					k := c.FixAs[Nat]("k")
					c.Show(
						"a coordinate below the new size is an old one or the new one",
						ByArith(tests.At(k), tests.At(size)))
				})
			a.Backward(
				"the appended gate's tests give the old ones and the new one",
				func(c *Argument, tests Fact) {
					k := c.FixAs[Nat]("k")
					c.Show(
						"the old coordinates and the new one lie below the new size",
						ByArith(tests.At(k), tests.At(size)))
				})
		}),
})}

// DiskAcceptedTuplesAppend — appending a coordinate of slope l, limit h and charges χ to the gate
// adds one test to the accepted tuples: the summed charges χ times nothing below the old size.
var DiskAcceptedTuplesAppend = diskAcceptedTuplesAppendThm{family.Add(registry.ProofEntry{
	Name: "DiskAcceptedTuplesAppend",
	Key:  "prop_2369034d11aacd33",
	Build: family.Theorem("∀J:set(num). "+
		"∀X:(num → set(set(E))). "+
		"∀e χ:(num → E → int). "+
		"∀c:(num → E → num → int). "+
		"∀G:disk_gate. "+
		"∀l h b:int. "+
		"    disk_accepted_tuples(J, "+
		"        X, "+
		"        e, "+
		"        λi:num. λj:E. disk_coordinate_append(G.size, c(i, j), χ(i, j)), "+
		"        disk_gate_append(G, l, h), "+
		"        b) = "+
		"    {C:num → set(E) | "+
		"        C ∈ disk_accepted_tuples(J, X, e, c, G, b) ∧ b * l + Σ_{i∈J} Σ_{j∈C(i)} χ(i, j) ≤ h}",
		func(
			a *Argument,
			J *Expr[Set[Nat]],
			X *Arrow[Nat, Set[Set[E]]],
			e, χ *Arrow2[Nat, E, Int],
			c *Expr[Fun3[Nat, E, Nat, Int]],
			G *Expr[DiskGate],
			l, h, b *Expr[Int],
		) {
			agree := a.Have(
				"below the old size the appended charges of a tuple are its old ones",
				Statement{
					Binders:    "∀C:(num → set(E)). ∀k:num.",
					Hypotheses: []string{"k < G.size"},
					Conclusion: "Σ_{i∈J} Σ_{j∈C(i)} COND(k < G.size, c(i, j, k), χ(i, j)) = " +
						"Σ_{i∈J} Σ_{j∈C(i)} c(i, j, k)",
				},
				Derive(func(p *Argument) {
					p.FixAs[Fun[Nat, Set[E]]]("C")
					p.FixAs[Nat]("k")
					below := p.Assume()
					p.Show(
						"each appended charge is the old one there",
						By(below))
				}))
			passes := a.Have(
				"so a tuple passes the appended gate exactly when it passes the old one and the new test",
				"∀C:(num → set(E)). "+
					"    disk_gate_passes(disk_gate_append(G, l, h), "+
					"        b, "+
					"        λk:num. Σ_{i∈J} Σ_{j∈C(i)} disk_coordinate_append(G.size, c(i, j), χ(i, j), k)) ⇔ "+
					"    disk_gate_passes(G, b, λk:num. Σ_{i∈J} Σ_{j∈C(i)} c(i, j, k)) ∧ "+
					"    b * l + Σ_{i∈J} Σ_{j∈C(i)} χ(i, j) ≤ h",
				Derive(func(p *Argument) {
					C := p.FixAs[Fun[Nat, Set[E]]]("C")
					p.Show(
						"the appended charge is χ at the old size and the old charge below it",
						Simp(
							Fwd(DiskGateAppendPasses),
							Fwd(DiskGatePassesDef),
							Fwd(DiskCoordinateAppendDef),
							Fwd(nat_order.LessThanIrrefl)),
						By(agree.At(C)))
				}))
			a.Show(
				"so the tuples the appended gate accepts are those the gate accepts that pass the new test",
				BySets(passes))
		}),
})}
