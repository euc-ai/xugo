package port_sparsity

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/port_map"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/registry"
)

// OpenDiskSparse — a disk whose boundary darts are open is sparse with no slack: every selected set
// S of connected clusters of a port map that is a disk on boundary darts b(i), i < n, each its own
// mate, has at most 200·#S directed simple quotient arcs. A flow closed at every dart vanishes at a
// dart that is its own mate, so two such flows have boundary area 0 and, the map being a disk,
// total area 0: the map is limited by no test, and DiskSparse bounds its quotients.
var OpenDiskSparse = openDiskSparseThm{family.Add(registry.ProofEntry{
	Name: "OpenDiskSparse",
	Key:  "prop_bf4d586d7774acae",
	Reading: "The boundary darts b(i), i < n, of the port map (V, σ) are open: each " +
		"is a dart of V that σ fixes. The map is a disk when the total area of two flows " +
		"closed off the boundary is the area of their boundary values, and sparse at 0 " +
		"when every selected set S of connected clusters has at most 200·#S quotient arcs.",
	Build: family.Theorem(Statement{
		Binders: "∀V:set(num). ∀σ:(prod(num, num) → prod(num, num)). ∀n:num. ∀b:(num → prod(num, num)).",
		Hypotheses: []string{
			"port_map_on(V, σ)",
			"port_boundary(n, b) ⊆ port_open(V, σ)",
			"port_disk(V, σ, n, b)",
		},
		Conclusion: "port_sparse(V, σ, 0)",
	},
		func(
			a *Argument,
			V *Expr[Set[Nat]],
			σ *Arrow[dart, dart],
			n *Expr[Nat],
			b *Arrow[Nat, dart],
			portMap, open, disk Fact,
		) {
			none := a.TermAs[dartSet]("∅⟨A:prod(num, num)⟩")
			boundary := a.TermAs[dartSet]("port_boundary(n, b)")
			closed := a.Have(
				"a flow closed at every dart is closed off the boundary and vanishes at the boundary darts",
				Statement{
					Binders:    "∀z:(prod(num, num) → real).",
					Hypotheses: []string{"port_flow(V, σ, ∅, z)"},
					Conclusion: "port_flow(V, σ, port_boundary(n, b), z) ∧ (∀i:num. i < n ⇒ z(b(i)) = &0)",
				},
				Derive(func(c *Argument) {
					z := c.FixAs[dartValues]("z")
					flow := c.Assume()
					off := c.Have(
						"closed at every dart, it is closed at the darts off the boundary",
						"port_flow(V, σ, port_boundary(n, b), z)",
						BySets(flow, port_map.PortFlowDef.At(V, σ, none, z), port_map.PortFlowDef.At(V, σ, boundary, z)))
					vanish := c.Have(
						"it vanishes at each boundary dart",
						"∀i:num. i < n ⇒ z(b(i)) = &0",
						Derive(func(e *Argument) {
							e.FixAs[Nat]("i")
							below := e.Assume()
							fixed := e.Have(
								"a boundary dart is a dart of V that σ fixes",
								"b(i) ∈ port_darts(V) ∧ σ(b(i)) = b(i)",
								BySets(below, open, port_map.PortBoundaryDef.At(n, b), port_map.PortOpenDef.At(V, σ)))
							negated := e.Have(
								"the flow at a dart is minus the flow at its mate, here the dart itself",
								"z(b(i)) = -z(b(i))",
								BySets(fixed, flow, port_map.PortFlowDef.At(V, σ, none, z)))
							e.Show(
								"a real that is its own negative is zero",
								ByArith(negated))
						}))
					c.Show(
						"the two parts together",
						By(off, vanish))
				}))
			limited := a.Have(
				"two flows closed at every dart have total area 0, with no test to pass",
				"port_limited(V, σ, 0)",
				Unfold(port_map.PortLimitedDef),
				Derive(func(c *Argument) {
					c.Take(c.TermAs[Fun2[Nat, dart, Real]]("λi:num. λd:prod(num, num). &0"))
					x := c.FixAs[dartValues]("x")
					y := c.FixAs[dartValues]("y")
					flows := c.Conjuncts(
						c.Assume(),
						"x is closed at every dart",
						"y is closed at every dart",
						"the flows pass the tests, of which there are none")
					xClosed, yClosed := flows[0], flows[1]
					total := c.Have(
						"the disk reads the total area off the boundary values",
						"port_total(V, x, y) = port_area(n, λi:num. x(b(i)), λi:num. y(b(i)))",
						By(closed.At(x), closed.At(y), disk, xClosed, yClosed, port_map.PortDiskDef.At(V, σ, n, b)))
					zeros := c.Have(
						"both flows vanish at the boundary darts",
						"∀j:num. j < n ⇒ x(b(j)) = &0 ∧ y(b(j)) = &0",
						By(closed.At(x), closed.At(y), xClosed, yClosed))
					inner := c.Have(
						"each inner sum of the boundary area vanishes",
						"∀j:num. j < n ⇒ (Σ_{i<j} (x(b(i)) * y(b(j)) - y(b(i)) * x(b(j)))) = &0",
						Derive(func(e *Argument) {
							j := e.FixAs[Nat]("j")
							below := e.Assume()
							terms := e.Have(
								"every term has a factor at the boundary dart b(j), where both flows vanish",
								"∀i:num. x(b(i)) * y(b(j)) - y(b(i)) * x(b(j)) = &0",
								e.ForEach(func(_ *Expr[Nat]) Action {
									return ByArith(zeros.At(j), below)
								}))
							e.Show(
								"a sum of zeros is zero",
								By(
									terms,
									real_sum.EqZero.At(
										e.TermAs[Set[Nat]]("{i:num | i < j}"),
										e.TermAs[Fun[Nat, Real]]("λi:num. x(b(i)) * y(b(j)) - y(b(i)) * x(b(j))"))))
						}))
					c.Show(
						"the boundary area is the sum of the inner sums, so the total area is 0",
						By(
							total,
							inner,
							real_sum.EqZero.At(
								c.TermAs[Set[Nat]]("{j:num | j < n}"),
								c.TermAs[Fun[Nat, Real]]("λj:num. Σ_{i<j} (x(b(i)) * y(b(j)) - y(b(i)) * x(b(j)))")),
							port_map.PortAreaDef.At(
								n,
								c.TermAs[Fun[Nat, Real]]("λi:num. x(b(i))"),
								c.TermAs[Fun[Nat, Real]]("λi:num. y(b(i))"))))
				}))
			a.Show(
				"a map limited by no test is sparse at 0",
				By(portMap, limited, DiskSparse.At(V, σ, a.TermAs[Nat]("0"))))
		}),
})}
