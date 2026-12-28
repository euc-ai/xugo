package port_map

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/iterate/nat/nat_sum"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// PortDartCount — finitely many vertices carry four darts each.
var PortDartCount = portDartCountThm{family.Add(registry.ProofEntry{
	Name: "PortDartCount",
	Key:  "prop_30cc186e72b70224",
	Build: family.Theorem(Statement{
		Binders:    "∀V:set(num).",
		Hypotheses: []string{"finite(V)"},
		Conclusion: "finite(port_darts(V)) ∧ card(port_darts(V)) = 4 * card(V)",
	}, func(a *Argument, V *Expr[Set[Nat]], finite Fact) {
		ports := a.TermAs[Set[Nat]]("{i:num | i < 4}")
		four := a.TermAs[Nat]("4")
		a.Show(
			"the darts are the pairs of a vertex and a port below 4",
			Simp(Fwd(PortDartsDef)),
			ByArith(
				finite,
				num_segment.FiniteBelowStrict.At(four),
				num_segment.CardBelowStrict.At(four),
				finite_set.FiniteProduct.At(V, ports),
				cardinality.CardProduct.At(V, ports)))
	}),
})}

// PortDartTally — counting the darts with a property vertex by vertex: the
// darts of V with the property are the disjoint union, over the vertices, of
// those at each vertex, and the darts at v with the property are the images
// of the ports below 4 where it holds.
var PortDartTally = portDartTallyThm{family.Add(registry.ProofEntry{
	Name: "PortDartTally",
	Key:  "prop_640993594b7337d2",
	Build: family.Theorem(Statement{
		Binders:    "∀V:set(num). ∀P:(prod(num, num) → bool).",
		Hypotheses: []string{"finite(V)"},
		Conclusion: "sum(V, λv:num. sum({j:num | j < 4}, λj:num. COND(P((v, j)), 1, 0))) = " +
			"card({d:prod(num, num) | d ∈ port_darts(V) ∧ P(d)})",
		Abbrev: Abbrev{
			{Name: "darts at", Text: "λv:num. {d:prod(num, num) | d ∈ port_darts(V) ∧ P(d) ∧ fst(d) = v}"},
		},
	}, func(a *Argument, V *Expr[Set[Nat]], P *Expr[Set[dart]], finite Fact) {
		S := a.TermAs[Fun[Nat, Set[dart]]]("«darts at»")
		union := a.Have(
			"the darts with the property are those at some vertex",
			"⋃image(«darts at», V) = {d:prod(num, num) | d ∈ port_darts(V) ∧ P(d)}",
			BySets(PortDartMember))
		apart := a.Have(
			"darts at distinct vertices are distinct",
			"∀v w:num. v ∈ V ∧ w ∈ V ∧ v ≠ w ⇒ disjoint(«darts at»(v), «darts at»(w))",
			Derive(func(a *Argument) {
				a.FixAs[Nat]("v")
				a.FixAs[Nat]("w")
				a.Show(
					"a dart has one vertex",
					BySets(a.Assume()))
			}))
		each := a.Have(
			"at each vertex the darts with the property are finitely many, counted port by port",
			Statement{
				Binders:    "∀v:num.",
				Hypotheses: []string{"v ∈ V"},
				Conclusion: "finite(«darts at»(v)) ∧ " +
					"card(«darts at»(v)) = sum({j:num | j < 4}, λj:num. COND(P((v, j)), 1, 0))",
			},
			Derive(func(a *Argument) {
				v := a.FixAs[Nat]("v")
				inside := a.Assume()
				ports := a.TermAs[Set[Nat]]("{j:num | j < 4 ∧ P((v, j))}")
				image := a.Have(
					"they are the pairs of v with the ports where the property holds",
					"«darts at»(v) = image(λj:num. (v, j), {j:num | j < 4 ∧ P((v, j))})",
					Derive(func(a *Argument) {
						a.Do(Simp(Fwd(set_basic.Extension)))
						d := a.FixAs[dart]("d")
						a.Show(
							"a pair is its vertex and its port",
							By(
								inside,
								set_basic.InImage.At(a.TermAs[Fun[Nat, dart]]("λj:num. (v, j)"), ports, d),
								PortDartMember.At(V, d),
								pairs.PairEta.At(d),
								pairs.Fst,
								pairs.Snd))
					}))
				fewPorts := a.Have(
					"the ports where it holds are finitely many",
					"finite({j:num | j < 4 ∧ P((v, j))})",
					By(
						num_segment.FiniteBelowStrict.At(a.TermAs[Nat]("4")),
						finite_set.FiniteRestrict.At(
							a.TermAs[Set[Nat]]("{j:num | j < 4}"), a.TermAs[Set[Nat]]("λj:num. P((v, j))"))))
				a.Show(
					"pairing with v is one-to-one, so the count is the number of those ports",
					By(
						image,
						fewPorts,
						finite_set.FiniteImage.At(a.TermAs[Fun[Nat, dart]]("λj:num. (v, j)"), ports),
						pairs.PairInjectiveRight.At(v, ports),
						cardinality.CardImageInj.At(a.TermAs[Fun[Nat, dart]]("λj:num. (v, j)"), ports),
						nat_sum.CountByIndicator.At(
							a.TermAs[Set[Nat]]("{j:num | j < 4}"), a.TermAs[Set[Nat]]("λj:num. P((v, j))")),
						num_segment.FiniteBelowStrict.At(a.TermAs[Nat]("4"))))
			}))
		a.Show(
			"add the counts over the vertices",
			By(
				union,
				finite,
				apart,
				each,
				nat_sum.CardOfDisjointFamily.At(S, V),
				nat_sum.Congruence.At(
					V,
					a.TermAs[Fun[Nat, Nat]]("λv:num. card(«darts at»(v))"),
					a.TermAs[Fun[Nat, Nat]]("λv:num. sum({j:num | j < 4}, λj:num. COND(P((v, j)), 1, 0))"))))
	}),
})}

// PortBoundaryCount — a boundary walk that runs one-to-one through open darts has at most
// four positions per vertex: its s positions mark s distinct darts of the map, and a port map
// on V has 4·card(V) darts.
var PortBoundaryCount = portBoundaryCountThm{family.Add(registry.ProofEntry{
	Name: "PortBoundaryCount",
	Key:  "prop_d8dd9474ba260ee1",
	Build: family.Theorem(Statement{
		Binders: "∀V:set(num). ∀σ:(prod(num, num) → prod(num, num)). ∀s:num. ∀b:(num → prod(num, num)).",
		Hypotheses: []string{
			"port_map_on(V, σ)",
			"injective_on({i:num | i < s}, b)",
			"port_boundary(s, b) ⊆ port_open(V, σ)",
		},
		Conclusion: "s ≤ 4 * card(V)",
	},
		func(
			a *Argument,
			V *Expr[Set[Nat]],
			σ *Arrow[Prod[Nat, Nat], Prod[Nat, Nat]],
			s *Expr[Nat],
			b *Arrow[Nat, Prod[Nat, Nat]],
			portMap, injective, open Fact,
		) {
			finite := a.Have(
				"a port map has finitely many vertices",
				"finite(V)",
				By(portMap, PortMapOnDef))
			darts := a.Have(
				"the boundary darts are open, so they are darts of V",
				"port_boundary(s, b) ⊆ port_darts(V)",
				BySets(open, PortOpenDef))
			a.Show(
				"the s distinct boundary darts are among the 4·card(V) darts of V",
				ByArith(
					finite,
					injective,
					darts,
					PortDartCount.At(V),
					cardinality.CardSubset.At(
						a.TermAs[Set[Prod[Nat, Nat]]]("port_boundary(s, b)"),
						a.TermAs[Set[Prod[Nat, Nat]]]("port_darts(V)")),
					PortBoundaryDef.At(s, b),
					cardinality.CardImageInj.At(b, a.TermAs[Set[Nat]]("{i:num | i < s}")),
					num_segment.FiniteBelowStrict.At(s),
					num_segment.CardBelowStrict.At(s)))
		}),
})}

// StubCount — a window has at most four stubs for each of its vertices: stubs listed once each
// among the darts of finitely many vertices U number at most 4·card(U). The s stubs are s distinct
// darts (CardImageInj), and the darts of U are the pairs of a vertex and a port below 4, card(U)·4
// of them (CardProduct).
var StubCount = stubCountThm{family.Add(registry.ProofEntry{
	Name: "StubCount",
	Key:  "prop_2fe1587891f8fb13",
	Build: family.Theorem(Statement{
		Binders: "∀U:set(num). ∀s:num. ∀b:(num → prod(num, num)).",
		Hypotheses: []string{
			"finite(U)",
			"injective_on({i:num | i < s}, b)",
			"port_boundary(s, b) ⊆ port_darts(U)",
		},
		Conclusion: "s ≤ 4 * card(U)",
	}, func(
		a *Argument,
		U *Expr[Set[Nat]],
		s *Expr[Nat],
		b *Arrow[Nat, Prod[Nat, Nat]],
		finite, listed, darts Fact,
	) {
		indices := a.TermAs[Set[Nat]]("{i:num | i < s}")
		ports := a.TermAs[Set[Nat]]("{i:num | i < 4}")
		four := a.TermAs[Nat]("4")
		stubs := a.Have(
			"the stubs, listed once each, number s",
			"card(port_boundary(s, b)) = s",
			By(
				listed,
				PortBoundaryDef.At(s, b),
				cardinality.CardImageInj.At(b, indices),
				num_segment.FiniteBelowStrict.At(s),
				num_segment.CardBelowStrict.At(s)))
		all := a.Have(
			"the darts of U are the pairs of a vertex and a port, card(U)·4 of them",
			"finite(port_darts(U)) ∧ card(port_darts(U)) = card(U) * 4",
			By(
				finite,
				PortDartsDef.At(U),
				finite_set.FiniteProduct.At(U, ports),
				cardinality.CardProduct.At(U, ports),
				num_segment.FiniteBelowStrict.At(four),
				num_segment.CardBelowStrict.At(four)))
		a.Show(
			"and the stubs are among the darts",
			ByArith(
				stubs,
				all,
				darts,
				cardinality.CardSubset.At(
					a.TermAs[Set[Prod[Nat, Nat]]]("port_boundary(s, b)"),
					a.TermAs[Set[Prod[Nat, Nat]]]("port_darts(U)"))))
	}),
})}

// DartCountByVertex — the darts of a finite set U of vertices that have a property are counted
// vertex by vertex: at each vertex, the ports below 4 whose dart has the property. A dart is a
// vertex with a port below 4, so the darts with the property are the pairs of a vertex of U and
// such a port, and pairs are counted over their first halves (CardProductDependent).
var DartCountByVertex = dartCountByVertexThm{family.Add(registry.ProofEntry{
	Name: "DartCountByVertex",
	Key:  "prop_d459ee3a3b8d755b",
	Build: family.Theorem(Statement{
		Binders: "∀U:set(num). ∀Q:(prod(num, num) → bool).",
		Hypotheses: []string{
			"finite(U)",
		},
		Conclusion: "card({d:prod(num, num) | d ∈ port_darts(U) ∧ Q(d)}) = " +
			"Σ_{u∈U} card({p:num | p < 4 ∧ Q((u, p))})",
	},
		func(a *Argument, U *Expr[Set[Nat]], Q *Arrow[Prod[Nat, Nat], Bool], finite Fact) {
			asPairs := a.Have(
				"a dart with the property is a vertex of U with a port below 4 whose dart has it",
				"{d:prod(num, num) | d ∈ port_darts(U) ∧ Q(d)} = "+
					"{(u, p):prod(num, num) | u:num, p:num | u ∈ U ∧ p ∈ {q:num | q < 4 ∧ Q((u, q))}}",
				BySets(PortDartMember, pairs.PairEta, pairs.Fst, pairs.Snd))
			few := a.Have(
				"such ports of a vertex are finitely many",
				"∀u:num. finite({q:num | q < 4 ∧ Q((u, q))})",
				Derive(func(b *Argument) {
					b.FixAs[Nat]("u")
					b.Show(
						"they are numbers below 4",
						BySets(
							num_segment.FiniteBelowStrict.At(b.TermAs[Nat]("4")),
							finite_set.FiniteSubset.At(
								b.TermAs[Set[Nat]]("{q:num | q < 4 ∧ Q((u, q))}"),
								b.TermAs[Set[Nat]]("{x:num | x < 4}"))))
				}))
			a.Show(
				"and the pairs are counted over their vertices",
				By(
					finite,
					few,
					asPairs,
					nat_sum.CardProductDependent.At(
						U,
						a.TermAs[Fun[Nat, Set[Nat]]]("λu:num. {q:num | q < 4 ∧ Q((u, q))}"))))
		}),
})}
