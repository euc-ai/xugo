package port_surgery

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/port_map"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/registry"
)

// PortHangInside — off the stubs and below the pendants the hung map is σ.
var PortHangInside = portHangInsideThm{family.Add(registry.ProofEntry{
	Name: "PortHangInside",
	Key:  "prop_64c5efe7cf257603",
	Build: family.Theorem(Statement{
		Binders: "∀σ:(prod(num, num) → prod(num, num)). " +
			"∀s N:num. " +
			"∀b:(num → prod(num, num)). " +
			"∀d:prod(num, num).",
		Hypotheses: []string{
			"fst(d) < N",
			"d ∉ port_boundary(s, b)",
		},
		Conclusion: "port_hang(σ, s, N, b, d) = σ(d)",
	}, func(
		a *Argument,
		σ *Arrow[portDart, portDart],
		s, N *Expr[Nat],
		b *Arrow[Nat, portDart],
		d *Expr[portDart],
		below, offStubs Fact,
	) {
		a.Show(
			"d is no stub and lies at no pendant",
			ByArith(below, offStubs, At(PortHangDef, σ, s, N, b, d)))
	}),
})}

// PortHangStub — the hung map sews the stub b(i) to port 1 of the pendant N + i, both ways, when
// the stubs are distinct and lie below N: b(i) is stub i alone, and port 1 of N + i is no stub.
var PortHangStub = portHangStubThm{family.Add(registry.ProofEntry{
	Name: "PortHangStub",
	Key:  "prop_1d87abfbcbc8b29c",
	Build: family.Theorem(Statement{
		Binders: "∀σ:(prod(num, num) → prod(num, num)). ∀s N:num. ∀b:(num → prod(num, num)). ∀i:num.",
		Hypotheses: []string{
			"injective_on({j:num | j < s}, b)",
			"∀j:num. j < s ⇒ fst(b(j)) < N",
			"i < s",
		},
		Conclusion: "port_hang(σ, s, N, b, b(i)) = (N + i, 1) ∧ port_hang(σ, s, N, b, (N + i, 1)) = b(i)",
	}, func(
		a *Argument,
		σ *Arrow[portDart, portDart],
		s, N *Expr[Nat],
		b *Arrow[Nat, portDart],
		i *Expr[Nat],
		distinct, stubsBelow, stub Fact,
	) {
		segment := a.TermAs[Set[Nat]]("{j:num | j < s}")
		marked := a.Have(
			"b(i) is stub i, and of no other index",
			"b(i) ∈ port_boundary(s, b) ∧ (εj:num. j < s ∧ b(j) = b(i)) = i",
			By(
				stub,
				distinct,
				functions.InverseOnLeft.At(segment, b, i),
				functions.InverseOnDef.At(segment, b, b.Apply(i)),
				port_map.PortBoundaryMember.At(s, b, b.Apply(i))))
		port := a.TermAs[portDart]("(N + i, 1)")
		apart := a.Have(
			"no stub is port 1 of N + i, the stubs lying below N",
			"∀j:num. j < s ⇒ b(j) ≠ (N + i, 1)",
			Derive(func(c *Argument) {
				j := c.FixAs[Nat]("j")
				below := c.Assume()
				c.Show(
					"the vertex of b(j) lies below N",
					ByArith(below, stubsBelow.At(j), pairs.Fst.At(c.TermAs[Nat]("N + i"), c.TermAs[Nat]("1"))))
			}))
		unmarked := a.Have(
			"so port 1 of N + i is no stub",
			"(N + i, 1) ∉ port_boundary(s, b)",
			By(apart, port_map.PortBoundaryMember.At(s, b, port)))
		a.Show(
			"reading the branches of the hung map at the two darts",
			ByArith(
				marked,
				unmarked,
				stub,
				At(PortHangDef, σ, s, N, b, b.Apply(i)),
				At(PortHangDef, σ, s, N, b, port),
				pairs.Fst.At(a.TermAs[Nat]("N + i"), a.TermAs[Nat]("1")),
				pairs.Snd.At(a.TermAs[Nat]("N + i"), a.TermAs[Nat]("1"))))
	}),
})}

// PortHangPendant — the hung map leaves open every port of a pendant but port 1, the stubs lying
// below N.
var PortHangPendant = portHangPendantThm{family.Add(registry.ProofEntry{
	Name: "PortHangPendant",
	Key:  "prop_ce4d60fc7f07547c",
	Build: family.Theorem(Statement{
		Binders: "∀σ:(prod(num, num) → prod(num, num)). ∀s N:num. ∀b:(num → prod(num, num)). ∀i p:num.",
		Hypotheses: []string{
			"∀j:num. j < s ⇒ fst(b(j)) < N",
			"i < s",
			"p ≠ 1",
		},
		Conclusion: "port_hang(σ, s, N, b, (N + i, p)) = (N + i, p)",
	}, func(
		a *Argument,
		σ *Arrow[portDart, portDart],
		s, N *Expr[Nat],
		b *Arrow[Nat, portDart],
		i, p *Expr[Nat],
		stubsBelow, pendant, other Fact,
	) {
		port := a.TermAs[portDart]("(N + i, p)")
		apart := a.Have(
			"no stub is a port of N + i, the stubs lying below N",
			"∀j:num. j < s ⇒ b(j) ≠ (N + i, p)",
			Derive(func(c *Argument) {
				j := c.FixAs[Nat]("j")
				below := c.Assume()
				c.Show(
					"the vertex of b(j) lies below N",
					ByArith(below, stubsBelow.At(j), pairs.Fst.At(c.TermAs[Nat]("N + i"), p)))
			}))
		unmarked := a.Have(
			"so the port is no stub",
			"(N + i, p) ∉ port_boundary(s, b)",
			By(apart, port_map.PortBoundaryMember.At(s, b, port)))
		a.Show(
			"a port of a pendant other than port 1 is left as it is",
			ByArith(
				unmarked,
				pendant,
				other,
				At(PortHangDef, σ, s, N, b, port),
				pairs.Fst.At(a.TermAs[Nat]("N + i"), p),
				pairs.Snd.At(a.TermAs[Nat]("N + i"), p)))
	}),
})}
