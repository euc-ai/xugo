package port_map

// Joining port maps: two port maps on disjoint vertex sets combine to one
// on the union, pairing two open darts keeps a port map, the two joined at
// an open dart of each give a port map, which acts as each part's map off
// the joined darts, and a flow of a sewn map restricts to flows of its parts.

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/registry"
)

// PortMapDisjointUnion — port maps on disjoint vertex sets combine to a port
// map on their union, each dart paired by the map of its vertex: a dart of the
// union is a dart of exactly one side, and that side's pairing keeps it there.
var PortMapDisjointUnion = portMapDisjointUnionThm{family.Add(registry.ProofEntry{
	Name: "PortMapDisjointUnion",
	Key:  "prop_85d6e5205a8292ca",
	Build: family.Theorem(Statement{
		Binders: "∀V W:set(num). ∀σ τ:(prod(num, num) → prod(num, num)).",
		Hypotheses: []string{
			"port_map_on(V, σ)",
			"port_map_on(W, τ)",
			"V ∩ W = ∅",
		},
		Conclusion: "port_map_on(V ∪ W, λd:prod(num, num). COND(fst(d) ∈ V, σ(d), τ(d)))",
	},
		func(
			a *Argument,
			V, W *Expr[Set[Nat]],
			σ, τ *Arrow[Prod[Nat, Nat], Prod[Nat, Nat]],
			onV, onW, disjoint Fact,
		) {
			finiteSides := a.Have(
				"both vertex sets are finite",
				"finite(V) ∧ finite(W)",
				By(onV, onW, PortMapOnDef))
			finiteUnion := a.Have(
				"so is their union",
				"finite(V ∪ W)",
				By(finiteSides, finite_set.FiniteUnion))
			unionDarts := PortDartsUnion.At(V, W)
			pairingV := a.Have(
				"σ fixes the non-darts of V and pairs its darts",
				"(∀d:prod(num, num). d ∉ port_darts(V) ⇒ σ(d) = d) ∧ "+
					"(∀d:prod(num, num). d ∈ port_darts(V) ⇒ σ(d) ∈ port_darts(V) ∧ σ(σ(d)) = d)",
				By(Normalized, onV, PortMapOnDef))
			pairingW := a.Have(
				"τ fixes the non-darts of W and pairs its darts",
				"(∀d:prod(num, num). d ∉ port_darts(W) ⇒ τ(d) = d) ∧ "+
					"(∀d:prod(num, num). d ∈ port_darts(W) ⇒ τ(d) ∈ port_darts(W) ∧ τ(τ(d)) = d)",
				By(Normalized, onW, PortMapOnDef))
			fixesOutside := a.Have(
				"the combined map fixes every non-dart of the union",
				Statement{
					Binders: "∀d:prod(num, num).",
					Hypotheses: []string{
						"d ∉ port_darts(V ∪ W)",
					},
					Conclusion: "(λd:prod(num, num). COND(fst(d) ∈ V, σ(d), τ(d)))(d) = d",
				},
				Derive(func(b *Argument) {
					b.FixAs[Prod[Nat, Nat]]("d")
					outside := b.Assume()
					neither := b.Have(
						"the point is a dart of neither side",
						"d ∉ port_darts(V) ∧ d ∉ port_darts(W)",
						BySets(outside, unionDarts))
					b.Show(
						"both pairings fix it",
						By(neither, pairingV, pairingW))
				}))
			pairsDarts := a.Have(
				"the combined map pairs the darts of the union",
				Statement{
					Binders: "∀d:prod(num, num).",
					Hypotheses: []string{
						"d ∈ port_darts(V ∪ W)",
					},
					Conclusion: "(λd:prod(num, num). COND(fst(d) ∈ V, σ(d), τ(d)))(d) ∈ port_darts(V ∪ W) ∧ " +
						"(λd:prod(num, num). COND(fst(d) ∈ V, σ(d), τ(d)))( " +
						"    (λd:prod(num, num). COND(fst(d) ∈ V, σ(d), τ(d)))(d)) = " +
						"d",
				},
				Derive(func(b *Argument) {
					d := b.FixAs[Prod[Nat, Nat]]("d")
					inUnion := b.Assume()
					oneSide := b.Have(
						"the dart lies on one of the sides",
						"d ∈ port_darts(V) ∨ d ∈ port_darts(W)",
						BySets(inUnion, unionDarts))
					b.Cases(b.Term("d ∈ port_darts(V)"))
					b.When(
						"a dart of V is paired by σ within V",
						func(c *Argument, onVSide Fact) {
							mate := c.Have(
								"σ pairs it with a dart of V",
								"σ(d) ∈ port_darts(V) ∧ σ(σ(d)) = d",
								By(onVSide, pairingV))
							mateInUnion := c.Have(
								"the mate is a dart of the union",
								"σ(d) ∈ port_darts(V ∪ W)",
								BySets(mate, unionDarts))
							vertices := c.Have(
								"the dart and its mate sit at vertices of V",
								"fst(d) ∈ V ∧ fst(σ(d)) ∈ V",
								By(
									At(PortDartMember, V, d),
									At(PortDartMember, V, c.TermAs[Prod[Nat, Nat]]("σ(d)")),
									onVSide,
									mate))
							c.Show(
								"the combined map acts as σ on both",
								By(vertices, mate, mateInUnion))
						})
					b.Otherwise(
						"a dart of W is paired by τ within W",
						func(c *Argument, offVSide Fact) {
							onWSide := c.Have(
								"the dart is a dart of W",
								"d ∈ port_darts(W)",
								By(offVSide, oneSide))
							mate := c.Have(
								"τ pairs it with a dart of W",
								"τ(d) ∈ port_darts(W) ∧ τ(τ(d)) = d",
								By(onWSide, pairingW))
							mateInUnion := c.Have(
								"the mate is a dart of the union",
								"τ(d) ∈ port_darts(V ∪ W)",
								BySets(mate, unionDarts))
							vertices := c.Have(
								"the dart and its mate sit at vertices of W",
								"fst(d) ∈ W ∧ fst(τ(d)) ∈ W",
								By(
									At(PortDartMember, W, d),
									At(PortDartMember, W, c.TermAs[Prod[Nat, Nat]]("τ(d)")),
									onWSide,
									mate))
							notV := c.Have(
								"vertices of W are not vertices of V",
								"fst(d) ∉ V ∧ fst(τ(d)) ∉ V",
								BySets(vertices, disjoint))
							c.Show(
								"the combined map acts as τ on both",
								By(notV, mate, mateInUnion))
						})
				}))
			a.Show(
				"the combined map is a port map on the union",
				By(
					finiteUnion,
					fixesOutside,
					pairsDarts,
					At(
						PortMapOnDef,
						a.TermAs[Set[Nat]]("V ∪ W"),
						a.TermAs[Fun[Prod[Nat, Nat], Prod[Nat, Nat]]]("λd:prod(num, num). COND(fst(d) ∈ V, σ(d), τ(d))"))))
		}),
})}

// PortMapPairOpen — pairing two open darts of a port map with each other gives
// a port map: the swap of p and q is an involution on the darts, and every
// other dart keeps its mate, which is neither p nor q since those are open.
var PortMapPairOpen = portMapPairOpenThm{family.Add(registry.ProofEntry{
	Name: "PortMapPairOpen",
	Key:  "prop_7a3fd9e348b429ff",
	Build: family.Theorem(Statement{
		Binders: "∀V:set(num). ∀σ:(prod(num, num) → prod(num, num)). ∀p q:prod(num, num).",
		Hypotheses: []string{
			"port_map_on(V, σ)",
			"p ∈ port_open(V, σ)",
			"q ∈ port_open(V, σ)",
		},
		Conclusion: "port_map_on(V, λd:prod(num, num). COND(d = p, q, COND(d = q, p, σ(d))))",
	},
		func(
			a *Argument,
			V *Expr[Set[Nat]],
			σ *Arrow[Prod[Nat, Nat], Prod[Nat, Nat]],
			p, q *Expr[Prod[Nat, Nat]],
			portMap, pOpen, qOpen Fact,
		) {
			open := a.Have(
				"p and q are darts that σ fixes",
				"p ∈ port_darts(V) ∧ σ(p) = p ∧ q ∈ port_darts(V) ∧ σ(q) = q",
				BySets(pOpen, qOpen, At(PortOpenDef, V, σ)))
			pairing := a.Have(
				"σ fixes the non-darts and pairs the darts",
				"finite(V) ∧ "+
					"(∀d:prod(num, num). d ∉ port_darts(V) ⇒ σ(d) = d) ∧ "+
					"(∀d:prod(num, num). d ∈ port_darts(V) ⇒ σ(d) ∈ port_darts(V) ∧ σ(σ(d)) = d)",
				By(portMap, PortMapOnDef))
			fixesOutside := a.Have(
				"the new map fixes every non-dart",
				"∀d:prod(num, num). d ∉ port_darts(V) ⇒ COND(d = p, q, COND(d = q, p, σ(d))) = d",
				Derive(func(b *Argument) {
					b.FixAs[Prod[Nat, Nat]]("d")
					outside := b.Assume()
					b.Show(
						"a non-dart is neither p nor q, and σ fixes it",
						By(Normalized, outside, pairing, open))
				}))
			pairsDarts := a.Have(
				"the new map pairs the darts",
				Statement{
					Binders: "∀d:prod(num, num).",
					Hypotheses: []string{
						"d ∈ port_darts(V)",
					},
					Conclusion: "COND(d = p, q, COND(d = q, p, σ(d))) ∈ port_darts(V) ∧ " +
						"COND(COND(d = p, q, COND(d = q, p, σ(d))) = p, " +
						"    q, " +
						"    COND(COND(d = p, q, COND(d = q, p, σ(d))) = q, " +
						"        p, " +
						"        σ(COND(d = p, q, COND(d = q, p, σ(d)))))) = " +
						"d",
				},
				Derive(func(b *Argument) {
					b.FixAs[Prod[Nat, Nat]]("d")
					dart := b.Assume()
					b.Cases(b.Term("d = p"))
					b.When(
						"p goes to q and back",
						func(c *Argument, atP Fact) {
							c.Show(
								"q is a dart sent back to p",
								By(Normalized, atP, open))
						})
					b.Otherwise(
						"a dart other than p",
						func(c *Argument, notP Fact) {
							c.Cases(c.Term("d = q"))
							c.When(
								"q goes to p and back",
								func(e *Argument, atQ Fact) {
									e.Show(
										"p is a dart sent back to q",
										By(fixesOutside, atQ, open))
								})
							c.Otherwise(
								"any other dart keeps its mate under σ",
								func(e *Argument, notQ Fact) {
									mate := e.Have(
										"σ pairs the dart with a dart",
										"σ(d) ∈ port_darts(V) ∧ σ(σ(d)) = d",
										By(dart, pairing))
									mateNotOpen := e.Have(
										"its mate is neither p nor q, which σ fixes",
										"σ(d) ≠ p ∧ σ(d) ≠ q",
										By(Normalized, notP, notQ, open, mate))
									e.Show(
										"the new map acts as σ on the dart and its mate",
										By(notP, notQ, mateNotOpen, mate))
								})
						})
				}))
			a.Show(
				"the new map is a port map",
				By(
					pairing,
					fixesOutside,
					pairsDarts,
					At(
						PortMapOnDef,
						V,
						a.TermAs[Fun[Prod[Nat, Nat], Prod[Nat, Nat]]](
							"λd:prod(num, num). COND(d = p, q, COND(d = q, p, σ(d)))"))))
		}),
})}

// PortMapJoin — two port maps on disjoint vertex sets, joined by pairing an
// open dart p of the first with an open dart q of the second, give a port map
// on the union: the two maps combine on the disjoint union, where p and q stay
// open, and pairing two open darts keeps a port map.
var PortMapJoin = portMapJoinThm{family.Add(registry.ProofEntry{
	Name: "PortMapJoin",
	Key:  "prop_f19ba59984680d89",
	Build: family.Theorem(Statement{
		Binders: "∀V W:set(num). ∀σ τ:(prod(num, num) → prod(num, num)). ∀p q:prod(num, num).",
		Hypotheses: []string{
			"port_map_on(V, σ)",
			"port_map_on(W, τ)",
			"V ∩ W = ∅",
			"p ∈ port_open(V, σ)",
			"q ∈ port_open(W, τ)",
		},
		Conclusion: "port_map_on(V ∪ W, " +
			"    λd:prod(num, num). COND(d = p, q, COND(d = q, p, COND(fst(d) ∈ V, σ(d), τ(d)))))",
	},
		func(
			a *Argument,
			V, W *Expr[Set[Nat]],
			σ, τ *Arrow[Prod[Nat, Nat], Prod[Nat, Nat]],
			p, q *Expr[Prod[Nat, Nat]],
			onV, onW, disjoint, pOpen, qOpen Fact,
		) {
			combined := a.Have(
				"the two maps combine to a port map on the union",
				"port_map_on(V ∪ W, λd:prod(num, num). COND(fst(d) ∈ V, σ(d), τ(d)))",
				By(onV, onW, disjoint, At(PortMapDisjointUnion, V, W, σ, τ)))
			fixedP := a.Have(
				"p is a dart of V that σ fixes",
				"p ∈ port_darts(V) ∧ σ(p) = p",
				BySets(pOpen, At(PortOpenDef, V, σ)))
			fixedQ := a.Have(
				"q is a dart of W that τ fixes",
				"q ∈ port_darts(W) ∧ τ(q) = q",
				BySets(qOpen, At(PortOpenDef, W, τ)))
			ends := a.Have(
				"p sits at a vertex of V and q at a vertex of W",
				"fst(p) ∈ V ∧ fst(q) ∈ W ∧ snd(p) < 4 ∧ snd(q) < 4",
				By(At(PortDartMember, V, p), At(PortDartMember, W, q), fixedP, fixedQ))
			apart := a.Have(
				"q is not at a vertex of V, so q is not p",
				"fst(q) ∉ V ∧ p ≠ q",
				BySets(ends, disjoint))
			unionDarts := a.Have(
				"p and q are darts of the union",
				"p ∈ port_darts(V ∪ W) ∧ q ∈ port_darts(V ∪ W)",
				BySets(
					ends,
					At(PortDartMember, a.TermAs[Set[Nat]]("V ∪ W"), p),
					At(PortDartMember, a.TermAs[Set[Nat]]("V ∪ W"), q)))
			stillFixed := a.Have(
				"the combined map fixes p and q",
				"COND(fst(p) ∈ V, σ(p), τ(p)) = p ∧ COND(fst(q) ∈ V, σ(q), τ(q)) = q",
				By(ends, apart, fixedP, fixedQ))
			stillOpen := a.Have(
				"so p and q are open in the combined map",
				"p ∈ port_open(V ∪ W, λd:prod(num, num). COND(fst(d) ∈ V, σ(d), τ(d))) ∧ "+
					"q ∈ port_open(V ∪ W, λd:prod(num, num). COND(fst(d) ∈ V, σ(d), τ(d)))",
				BySets(
					unionDarts,
					stillFixed,
					At(
						PortOpenDef,
						a.TermAs[Set[Nat]]("V ∪ W"),
						a.TermAs[Fun[Prod[Nat, Nat], Prod[Nat, Nat]]]("λd:prod(num, num). COND(fst(d) ∈ V, σ(d), τ(d))"))))
			a.Show(
				"pairing the two open darts keeps a port map",
				By(
					combined,
					stillOpen,
					At(
						PortMapPairOpen,
						a.TermAs[Set[Nat]]("V ∪ W"),
						a.TermAs[Fun[Prod[Nat, Nat], Prod[Nat, Nat]]]("λd:prod(num, num). COND(fst(d) ∈ V, σ(d), τ(d))"),
						p,
						q)))
		}),
})}

// PortMapJoinValues — the map that joins two port maps on disjoint vertex sets
// at a dart p of the first and a dart q of the second acts as the first map on
// the other darts of the first set, as the second on the other darts of the
// second, and swaps p and q: a dart sits at a vertex of exactly one side, and
// p, at a vertex of the first, is not q.
var PortMapJoinValues = portMapJoinValuesThm{family.Add(registry.ProofEntry{
	Name: "PortMapJoinValues",
	Key:  "prop_9e48cad7716e53b2",
	Build: family.Theorem(Statement{
		Binders: "∀V W:set(num). ∀σ τ:(prod(num, num) → prod(num, num)). ∀p q:prod(num, num).",
		Hypotheses: []string{
			"V ∩ W = ∅",
			"p ∈ port_darts(V)",
			"q ∈ port_darts(W)",
		},
		Conclusion: "(∀d:prod(num, num). d ∈ port_darts(V) ∧ d ≠ p ⇒ «joined map»(d) = σ(d)) ∧ " +
			"(∀d:prod(num, num). d ∈ port_darts(W) ∧ d ≠ q ⇒ «joined map»(d) = τ(d)) ∧ " +
			"«joined map»(p) = q ∧ " +
			"«joined map»(q) = p",
		Abbrev: Abbrev{
			{Name: "joined map", Text: "λd:prod(num, num). " +
				"    COND(d = p, q, COND(d = q, p, COND(fst(d) ∈ V, σ(d), τ(d))))"},
		},
	},
		func(
			a *Argument,
			V, W *Expr[Set[Nat]],
			σ, τ *Arrow[Prod[Nat, Nat], Prod[Nat, Nat]],
			p, q *Expr[Prod[Nat, Nat]],
			disjoint, pDart, qDart Fact,
		) {
			ends := a.Have(
				"p sits at a vertex of V and q at a vertex of W, so p ≠ q",
				"fst(p) ∈ V ∧ fst(q) ∈ W ∧ p ≠ q",
				BySets(disjoint, pDart, qDart, PortDartMember.At(V, p), PortDartMember.At(W, q)))
			a.Show(
				"the joined map acts on each part as its own map and swaps p and q",
				SplitConjAll(
					Case(
						"on a dart of V other than p the joined map acts as σ",
						Derive(func(sub *Argument) {
							d := sub.FixAs[Prod[Nat, Nat]]("d")
							onV := sub.Assume()
							side := sub.Have(
								"d sits at a vertex of V and is not q",
								"fst(d) ∈ V ∧ d ≠ q",
								BySets(onV, PortDartMember.At(V, d), disjoint, ends))
							sub.Show(
								"so the joined map reads σ at d",
								By(side, onV))
						})),
					Case(
						"on a dart of W other than q the joined map acts as τ",
						Derive(func(sub *Argument) {
							d := sub.FixAs[Prod[Nat, Nat]]("d")
							onW := sub.Assume()
							side := sub.Have(
								"d sits at a vertex of W, not of V, and is not p",
								"fst(d) ∉ V ∧ d ≠ p",
								BySets(onW, PortDartMember.At(W, d), disjoint, ends))
							sub.Show(
								"so the joined map reads τ at d",
								By(side, onW))
						})),
					Case(
						"the joined map sends p to q",
						TrivialNormalized()),
					Case(
						"the joined map sends q to p, which differs from q",
						By(ends))))
		}),
})}

// PortFlowSewnRestrict — a flow of a sewn port map restricts to flows of the
// two parts, with the sewn darts open again: each part lies in the union, so
// the flow restricts to it (PortFlowRestrict), since off its openings a dart
// of one part lies off the sewn openings, where the sewn pairing agrees with
// the part's.
var PortFlowSewnRestrict = portFlowSewnRestrictThm{family.Add(registry.ProofEntry{
	Name: "PortFlowSewnRestrict",
	Key:  "prop_6830546c6b571f75",
	Build: family.Theorem(Statement{
		Binders: "∀V W:set(num). " +
			"∀Γ σ τ:(prod(num, num) → prod(num, num)). " +
			"∀C D:set(prod(num, num)). " +
			"∀p q:prod(num, num). " +
			"∀x:(prod(num, num) → real).",
		Hypotheses: []string{
			"V ∩ W = ∅",
			"C ⊆ port_darts(V)",
			"D ⊆ port_darts(W)",
			"p ∈ C",
			"q ∈ D",
			"∀d:prod(num, num). d ∈ port_darts(V) ∧ d ≠ p ⇒ Γ(d) = σ(d)",
			"∀d:prod(num, num). d ∈ port_darts(W) ∧ d ≠ q ⇒ Γ(d) = τ(d)",
			"port_flow(V ∪ W, Γ, C ∪ D ∖ {p, q}, x)",
		},
		Conclusion: "port_flow(V, σ, C, x) ∧ port_flow(W, τ, D, x)",
	},
		func(
			a *Argument,
			V, W *Expr[Set[Nat]],
			Γ, σ, τ *Arrow[dart, dart],
			C, D *Expr[Set[dart]],
			p, q *Expr[dart],
			x *Arrow[dart, Real],
			disjoint, cInV, dInW, pInC, qInD, agreeV, agreeW, flow Fact,
		) {
			union := a.TermAs[Set[Nat]]("V ∪ W")
			sewnOpen := a.TermAs[Set[dart]]("C ∪ D ∖ {p, q}")
			offV := a.Have(
				"a dart of V off C lies off the sewn openings, paired by σ as by Γ",
				"∀d:prod(num, num). d ∈ port_darts(V) ∧ d ∉ C ⇒ d ∉ C ∪ D ∖ {p, q} ∧ σ(d) = Γ(d)",
				a.ForEach(func(d *Expr[dart]) Action {
					return BySets(PortDartMember.At(V, d), PortDartMember.At(W, d), disjoint, dInW, pInC, agreeV)
				}))
			offW := a.Have(
				"a dart of W off D lies off the sewn openings, paired by τ as by Γ",
				"∀d:prod(num, num). d ∈ port_darts(W) ∧ d ∉ D ⇒ d ∉ C ∪ D ∖ {p, q} ∧ τ(d) = Γ(d)",
				a.ForEach(func(d *Expr[dart]) Action {
					return BySets(PortDartMember.At(V, d), PortDartMember.At(W, d), disjoint, cInV, qInD, agreeW)
				}))
			parts := a.Have(
				"each part lies in the union",
				"V ⊆ V ∪ W ∧ W ⊆ V ∪ W",
				BySets())
			a.Show(
				"so the sewn flow restricts to each part",
				By(
					parts,
					flow,
					offV,
					offW,
					PortFlowRestrict.At(union, V, σ, Γ, sewnOpen, C, x),
					PortFlowRestrict.At(union, W, τ, Γ, sewnOpen, D, x)))
		}),
})}

// PortDiskGlue — two disks whose boundary walks b and c end at the darts of a
// bridge glue into a disk on the union, along a walk k that reads b before n
// and c after, once every flow on the boundary of k restricts to flows of the
// two disks that take opposite values at the bridge darts: the total over the
// union adds the totals of the two disks (PortTotalUnion), each the area along
// its walk, and the two closed boundary lists glue at the bridge into the list
// along k with the sum of their areas (PortAreaGlue).
var PortDiskGlue = portDiskGlueThm{family.Add(registry.ProofEntry{
	Name: "PortDiskGlue",
	Key:  "prop_bec01e7af63a8304",
	Build: family.Theorem(Statement{
		Binders: "∀U W:set(num). " +
			"∀σ τ μ:(prod(num, num) → prod(num, num)). " +
			"∀n m:num. " +
			"∀b c k:(num → prod(num, num)).",
		Hypotheses: []string{
			"disjoint(U, W)",
			"port_map_on(U, σ)",
			"port_map_on(W, τ)",
			"injective_on({i:num | i < suc(n)}, b)",
			"injective_on({i:num | i < suc(m)}, c)",
			"port_boundary(suc(n), b) ⊆ port_open(U, σ)",
			"port_boundary(suc(m), c) ⊆ port_open(W, τ)",
			"port_disk(U, σ, suc(n), b)",
			"port_disk(W, τ, suc(m), c)",
			"∀i:num. i < n ⇒ k(i) = b(i)",
			"∀i:num. i < m ⇒ k(n + i) = c(i)",
			"∀f:(prod(num, num) → real). " +
				"    port_flow(U ∪ W, μ, port_boundary(n + m, k), f) ⇒ " +
				"    port_flow(U, σ, port_boundary(suc(n), b), f) ∧ " +
				"    port_flow(W, τ, port_boundary(suc(m), c), f) ∧ " +
				"    f(b(n)) = -f(c(m))",
		},
		Conclusion: "port_disk(U ∪ W, μ, n + m, k)",
	}, func(
		a *Argument,
		U, W *Expr[Set[Nat]],
		σ, τ, μ *Arrow[dart, dart],
		n, m *Expr[Nat],
		b, c, k *Arrow[Nat, dart],
		disjoint, leftMap, rightMap, leftDistinct, rightDistinct, leftOpen, rightOpen, leftDisk, rightDisk, head, tail,
		restrict Fact,
	) {
		leftLength := a.TermAs[Nat]("suc(n)")
		rightLength := a.TermAs[Nat]("suc(m)")
		finite := a.Have(
			"both sides have finitely many vertices",
			"finite(U) ∧ finite(W)",
			By(leftMap, rightMap, PortMapOnDef.At(U, σ), PortMapOnDef.At(W, τ)))
		a.Show(
			"the area of the glued boundary is the sum of the side areas",
			Simp(Fwd(PortDiskDef)),
			Derive(func(sub *Argument) {
				f := sub.FixAs[Fun[dart, Real]]("f")
				g := sub.FixAs[Fun[dart, Real]]("g")
				whole := sub.Conjuncts(
					sub.Assume(),
					"the first flow on the joined patch",
					"the second flow on the joined patch")
				leftRightF := sub.Have(
					"the first flow restricts to both sides and opposes at the bridge",
					"port_flow(U, σ, port_boundary(suc(n), b), f) ∧ "+
						"port_flow(W, τ, port_boundary(suc(m), c), f) ∧ "+
						"f(b(n)) = -f(c(m))",
					By(whole[0], restrict.At(f)))
				leftRightG := sub.Have(
					"the second flow restricts to both sides and opposes at the bridge",
					"port_flow(U, σ, port_boundary(suc(n), b), g) ∧ "+
						"port_flow(W, τ, port_boundary(suc(m), c), g) ∧ "+
						"g(b(n)) = -g(c(m))",
					By(whole[1], restrict.At(g)))
				leftBalanced := sub.Have(
					"both lists along b are balanced",
					"Σ_{i<suc(n)} f(b(i)) = &0 ∧ Σ_{i<suc(n)} g(b(i)) = &0",
					By(
						leftMap,
						leftDistinct,
						leftOpen,
						leftRightF,
						leftRightG,
						PortFlowTerminalSum.At(U, σ, leftLength, b, f),
						PortFlowTerminalSum.At(U, σ, leftLength, b, g)))
				rightBalanced := sub.Have(
					"both lists along c are balanced",
					"Σ_{i<suc(m)} f(c(i)) = &0 ∧ Σ_{i<suc(m)} g(c(i)) = &0",
					By(
						rightMap,
						rightDistinct,
						rightOpen,
						leftRightF,
						leftRightG,
						PortFlowTerminalSum.At(W, τ, rightLength, c, f),
						PortFlowTerminalSum.At(W, τ, rightLength, c, g)))
				left := sub.Have(
					"the disk along b reads its part of the total as the area along b",
					"port_total(U, f, g) = port_area(suc(n), λi:num. f(b(i)), λi:num. g(b(i)))",
					By(leftDisk, leftRightF, leftRightG, PortDiskDef.At(U, σ, leftLength, b)))
				right := sub.Have(
					"the disk along c reads its part of the total as the area along c",
					"port_total(W, f, g) = port_area(suc(m), λi:num. f(c(i)), λi:num. g(c(i)))",
					By(rightDisk, leftRightF, leftRightG, PortDiskDef.At(W, τ, rightLength, c)))
				alignment := sub.Have(
					"the lists along k read the lists along b and c before their bridge entries",
					"(∀i:num. i < n ⇒ f(k(i)) = f(b(i)) ∧ g(k(i)) = g(b(i))) ∧ "+
						"(∀i:num. i < m ⇒ f(k(n + i)) = f(c(i)) ∧ g(k(n + i)) = g(c(i)))",
					By(Normalized, head, tail))
				fAlongK := sub.TermAs[Fun[Nat, Real]]("λi:num. f(k(i))")
				gAlongK := sub.TermAs[Fun[Nat, Real]]("λi:num. g(k(i))")
				fAlongB := sub.TermAs[Fun[Nat, Real]]("λi:num. f(b(i))")
				gAlongB := sub.TermAs[Fun[Nat, Real]]("λi:num. g(b(i))")
				fAlongC := sub.TermAs[Fun[Nat, Real]]("λi:num. f(c(i))")
				gAlongC := sub.TermAs[Fun[Nat, Real]]("λi:num. g(c(i))")
				sub.Do(By(
					finite,
					disjoint,
					left,
					right,
					alignment,
					leftBalanced,
					rightBalanced,
					leftRightF,
					leftRightG,
					PortTotalUnion.At(U, W, f, g),
					PortAreaGlue.At(n, m, fAlongK, gAlongK, fAlongB, gAlongB, fAlongC, gAlongC)))
			}))
	}),
})}
