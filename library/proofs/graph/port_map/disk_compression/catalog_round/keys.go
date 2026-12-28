package catalog_round

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/datatypes/datatype_universe"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/port_map"
	"github.com/euc-ai/xugo/library/proofs/iterate/nat/nat_sum"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// SocketTagging — finitely many windows, each a port map with distinct open stubs, can be keyed
// dart by dart so that every stub keeps the key it is given, the key at the partner of an internal
// dart is the key at the dart reversed, and no other dart of any window carries the key of an
// internal dart. Take N above the first component of every stub key and number the windows
// one-to-one from N on, c(w) for w; an internal dart d of w gets the pair of the codes of d and of
// its partner τ(w, d), the code of d being num_pair(c(w), num_pair(fst(d), snd(d))). The partner of
// an internal dart is internal, so the keys reverse along τ; the first component of an internal key
// is a code, which lies above N, where no stub key begins, and which determines its window and dart.
var SocketTagging = socketTaggingThm{family.Add(registry.ProofEntry{
	Name: "SocketTagging",
	Key:  "prop_40df553534b65aa8",
	Reading: "W is a finite set of windows: U(w) the vertices of window w, τ(w) its port " +
		"map, b(w, i) for i < s(w) its stubs and e(w, i) the key stub i must keep. A record is " +
		"a window with one of its vertices, a dart a vertex with one of its four ports. The " +
		"last conjunct holds for every record over a window of W and every port; it is stated " +
		"for the records and ports CatalogConfigurations quantifies over, its tags for W.",
	Build: family.Theorem(Statement{
		Binders: "∀W:set(D). " +
			"∀U:(D → set(num)). " +
			"∀τ:(D → prod(num, num) → prod(num, num)). " +
			"∀s:(D → num). " +
			"∀b e:(D → num → prod(num, num)).",
		Hypotheses: []string{
			"finite(W)",
			"∀w:D. w ∈ W ⇒ port_window(U(w), τ(w), s(w), b(w))",
		},
		Conclusion: "∃κ:(prod(D, num) → num → prod(num, num)). " +
			"    (∀w:D. ∀i:num. w ∈ W ∧ i < s(w) ⇒ κ((w, fst(b(w, i))), snd(b(w, i))) = e(w, i)) ∧ " +
			"    (∀w:D. ∀d:prod(num, num). " +
			"        w ∈ W ∧ d ∈ port_darts(U(w)) ∧ d ∉ port_boundary(s(w), b(w)) ⇒ " +
			"        κ((w, fst(τ(w, d))), snd(τ(w, d))) = pair_swap(κ((w, fst(d)), snd(d)))) ∧ " +
			"    (∀w:D. ∀d:prod(num, num). ∀r:prod(D, num). ∀p:num. " +
			"        w ∈ W ∧ " +
			"        d ∈ port_darts(U(w)) ∧ " +
			"        d ∉ port_boundary(s(w), b(w)) ∧ " +
			"        r ∈ «records» ∧ " +
			"        p < 4 ∧ " +
			"        κ(r, p) = κ((w, fst(d)), snd(d)) ⇒ " +
			"        r = (w, fst(d)) ∧ p = snd(d))",
		Abbrev: Abbrev{
			{Name: "records", Text: "{r:prod(D, num) | fst(r) ∈ W ∧ snd(r) ∈ U(fst(r))}"},
		},
	},
		func(
			a *Argument,
			W *Expr[Set[D]],
			U *Arrow[D, Set[Nat]],
			τ *Arrow2[D, Prod[Nat, Nat], Prod[Nat, Nat]],
			s *Arrow[D, Nat],
			b, e *Arrow2[D, Nat, Prod[Nat, Nat]],
			finite, windowed Fact,
		) {
			windows := a.Have(
				"each window is a port map with distinct stubs among its open darts",
				Statement{
					Binders:    "∀w:D.",
					Hypotheses: []string{"w ∈ W"},
					Conclusion: "port_map_on(U(w), τ(w)) ∧ " +
						"injective_on({i:num | i < s(w)}, b(w)) ∧ " +
						"port_boundary(s(w), b(w)) ⊆ port_open(U(w), τ(w))",
				},
				Derive(func(c *Argument) {
					w := c.FixAs[D]("w")
					inW := c.Assume()
					c.Show(
						"its window, unfolded",
						By(
							inW,
							windowed.At(w),
							port_map.PortWindowDef.At(
								U.Apply(w),
								c.TermAs[Fun[Prod[Nat, Nat], Prod[Nat, Nat]]]("τ(w)"),
								s.Apply(w),
								c.TermAs[Fun[Nat, Prod[Nat, Nat]]]("b(w)"))))
				}))
			N, belowN := a.ObtainAs[Nat](
				"some N exceeds the first component of every stub key",
				"∃N:num. ∀w:D. ∀i:num. w ∈ W ∧ i < s(w) ⇒ fst(e(w, i)) < N",
				Derive(func(a *Argument) {
					a.Take(a.TermAs[Nat]("Σ_{w∈W} Σ_{i<s(w)} fst(e(w, i)) + 1"))
					w := a.FixAs[D]("w")
					i := a.FixAs[Nat]("i")
					stub := a.Assume()
					a.Show(
						"the first component is a term of the inner sum at w, which is a term of the outer sum",
						ByArith(
							finite,
							stub,
							nat_sum.TermLeSum.At(
								a.TermAs[Fun[Nat, Nat]]("λi:num. fst(e(w, i))"),
								a.TermAs[Set[Nat]]("{i:num | i < s(w)}"),
								i),
							nat_sum.TermLeSum.At(a.TermAs[Fun[D, Nat]]("λw:D. Σ_{i<s(w)} fst(e(w, i))"), W, w),
							num_segment.FiniteBelowStrict.At(s.Apply(w))))
				}))
			c, numbered := a.UnpackAs[Fun[D, Nat]](
				GroupPremises(finite, num_segment.FiniteNumberingFrom.At(W, N)),
				"c")
			numbering := a.Conjuncts(
				numbered,
				"number the windows one-to-one",
				"from N on")
			oneToOne, fromN := numbering[0], numbering[1]
			_, codeDef := a.LetAs[Fun2[D, Prod[Nat, Nat], Nat]](
				"code",
				"λw:D. λd:prod(num, num). num_pair(c(w), num_pair(fst(d), snd(d)))")
			aboveN := a.Have(
				"the code of a dart of a window lies above N",
				"∀w:D. ∀d:prod(num, num). w ∈ W ⇒ N < code(w, d)",
				Derive(func(a *Argument) {
					w := a.FixAs[D]("w")
					a.FixAs[Prod[Nat, Nat]]("d")
					inW := a.Assume()
					a.Show(
						"N ≤ c(w), and num_pair(c(w), y) exceeds c(w)",
						ByArith(
							codeDef,
							fromN.At(w),
							inW,
							datatype_universe.NumPairBounds.At(
								a.TermAs[Nat]("c(w)"), a.TermAs[Nat]("num_pair(fst(d), snd(d))"))))
				}))
			codesApart := a.Have(
				"a code determines its window and its dart",
				Statement{
					Binders: "∀w₁ w₂:D. ∀d₁ d₂:prod(num, num).",
					Hypotheses: []string{
						"w₁ ∈ W",
						"w₂ ∈ W",
						"code(w₁, d₁) = code(w₂, d₂)",
					},
					Conclusion: "w₁ = w₂ ∧ d₁ = d₂",
				},
				Derive(func(a *Argument) {
					a.FixAs[D]("w₁")
					a.FixAs[D]("w₂")
					d1 := a.FixAs[Prod[Nat, Nat]]("d₁")
					d2 := a.FixAs[Prod[Nat, Nat]]("d₂")
					given := a.Assume()
					parts := a.Have(
						"num_pair is one-to-one, so the window numbers agree and so do the dart components",
						"c(w₁) = c(w₂) ∧ fst(d₁) = fst(d₂) ∧ snd(d₁) = snd(d₂)",
						By(
							codeDef,
							given,
							datatype_universe.NumPairInjective.At(
								a.TermAs[Nat]("c(w₁)"),
								a.TermAs[Nat]("num_pair(fst(d₁), snd(d₁))"),
								a.TermAs[Nat]("c(w₂)"),
								a.TermAs[Nat]("num_pair(fst(d₂), snd(d₂))")),
							datatype_universe.NumPairInjective.At(
								a.TermAs[Nat]("fst(d₁)"),
								a.TermAs[Nat]("snd(d₁)"),
								a.TermAs[Nat]("fst(d₂)"),
								a.TermAs[Nat]("snd(d₂)"))))
					a.Show(
						"c is one-to-one on W, and a pair is its components",
						By(
							parts,
							given,
							oneToOne,
							functions.InjectiveOnDef.At(W, c),
							pairs.PairEta.At(d1),
							pairs.PairEta.At(d2)))
				}))
			partners := a.Have(
				"the partner of an internal dart is an internal dart, whose partner is the dart",
				Statement{
					Binders: "∀w:D. ∀d:prod(num, num).",
					Hypotheses: []string{
						"w ∈ W",
						"d ∈ port_darts(U(w))",
						"d ∉ port_boundary(s(w), b(w))",
					},
					Conclusion: "τ(w, d) ∈ port_darts(U(w)) ∧ τ(w, d) ∉ port_boundary(s(w), b(w)) ∧ τ(w, τ(w, d)) = d",
				},
				Derive(func(a *Argument) {
					w := a.FixAs[D]("w")
					a.FixAs[Prod[Nat, Nat]]("d")
					internal := a.Assume()
					portMap := a.TermAs[Fun[Prod[Nat, Nat], Prod[Nat, Nat]]]("τ(w)")
					involution := a.Have(
						"τ(w) moves the dart d to a dart and back",
						"τ(w, d) ∈ port_darts(U(w)) ∧ τ(w, τ(w, d)) = d",
						By(windows.At(w), internal, port_map.PortMapOnDef.At(U.Apply(w), portMap)))
					a.Show(
						"a stub partner would be open, fixed by τ(w), and so would be the dart d itself",
						BySets(windows.At(w), internal, involution, port_map.PortOpenDef.At(U.Apply(w), portMap)))
				}))
			keyed := a.Have(
				"a dart of a window has a key: the given key at a stub, the codes of it and its partner elsewhere",
				Statement{
					Binders: "∀w:D. ∀d:prod(num, num).",
					Hypotheses: []string{
						"w ∈ W",
					},
					Conclusion: "∃k:prod(num, num). " +
						"    (∀i:num. i < s(w) ∧ b(w, i) = d ⇒ k = e(w, i)) ∧ " +
						"    (d ∉ port_boundary(s(w), b(w)) ⇒ k = (code(w, d), code(w, τ(w, d))))",
				},
				Derive(func(a *Argument) {
					w := a.FixAs[D]("w")
					d := a.FixAs[Prod[Nat, Nat]]("d")
					inW := a.Assume()
					stubs := a.TermAs[Fun[Nat, Prod[Nat, Nat]]]("b(w)")
					indices := a.TermAs[Set[Nat]]("{i:num | i < s(w)}")
					a.Cases(a.TermAs[Bool]("d ∈ port_boundary(s(w), b(w))"))
					a.When(
						"d is a stub",
						func(a *Argument, stub Fact) {
							j, at := a.ObtainAs[Nat](
								"d is the stub b(w, j) of some j < s(w)",
								"∃j:num. j < s(w) ∧ b(w, j) = d",
								By(stub, port_map.PortBoundaryDef.At(s.Apply(w), stubs), set_basic.InImage.At(stubs, indices, d)))
							a.Take(e.Apply(w, j))
							a.Show(
								"the stubs of w are distinct, so j is the one index of d",
								By(windows.At(w), inW, stub, at, functions.InjectiveOnDef.At(indices, stubs)))
						})
					a.Otherwise(
						"d is internal",
						func(a *Argument, internal Fact) {
							a.Take(a.TermAs[Prod[Nat, Nat]]("(code(w, d), code(w, τ(w, d)))"))
							a.Show(
								"an internal dart is the stub of no index",
								By(
									internal,
									port_map.PortBoundaryDef.At(s.Apply(w), stubs),
									set_basic.InImage.At(stubs, indices, d)))
						})
				}))
			_, keys := a.ObtainAs[Fun2[D, Prod[Nat, Nat], Prod[Nat, Nat]]](
				"choose the key K(w, d) of every dart d of every window w",
				"∃K:(D → prod(num, num) → prod(num, num)). ∀w:D. ∀d:prod(num, num). "+
					"    w ∈ W ⇒ "+
					"    (∀i:num. i < s(w) ∧ b(w, i) = d ⇒ K(w, d) = e(w, i)) ∧ "+
					"    (d ∉ port_boundary(s(w), b(w)) ⇒ K(w, d) = (code(w, d), code(w, τ(w, d))))",
				By(keyed))
			reversed := a.Have(
				"the key at the partner of an internal dart is the key at the dart reversed",
				Statement{
					Binders: "∀w:D. ∀d:prod(num, num).",
					Hypotheses: []string{
						"w ∈ W",
						"d ∈ port_darts(U(w))",
						"d ∉ port_boundary(s(w), b(w))",
					},
					Conclusion: "K(w, τ(w, d)) = (snd(K(w, d)), fst(K(w, d)))",
				},
				Derive(func(a *Argument) {
					w := a.FixAs[D]("w")
					d := a.FixAs[Prod[Nat, Nat]]("d")
					internal := a.Assume()
					partner := a.TermAs[Prod[Nat, Nat]]("τ(w, d)")
					a.Show(
						"both darts are internal, keyed by the codes of the pair, and τ(w, τ(w, d)) = d",
						By(
							internal,
							partners.At(w, d),
							keys.At(w, d),
							keys.At(w, partner),
							pairs.Fst.At(a.TermAs[Nat]("code(w, d)"), a.TermAs[Nat]("code(w, τ(w, d))")),
							pairs.Snd.At(a.TermAs[Nat]("code(w, d)"), a.TermAs[Nat]("code(w, τ(w, d))"))))
				}))
			alone := a.Have(
				"no other dart of a window carries the key of an internal dart",
				Statement{
					Binders: "∀w:D. ∀d:prod(num, num). ∀r:prod(D, num). ∀p:num.",
					Hypotheses: []string{
						"w ∈ W",
						"d ∈ port_darts(U(w))",
						"d ∉ port_boundary(s(w), b(w))",
						"r ∈ «records»",
						"p < 4",
						"K(fst(r), (snd(r), p)) = K(w, d)",
					},
					Conclusion: "r = (w, fst(d)) ∧ p = snd(d)",
				},
				Derive(func(a *Argument) {
					w := a.FixAs[D]("w")
					d := a.FixAs[Prod[Nat, Nat]]("d")
					r := a.FixAs[Prod[D, Nat]]("r")
					p := a.FixAs[Nat]("p")
					given := a.Conjuncts(
						a.Assume(),
						"w is a window",
						"d is a dart of w",
						"which is no stub",
						"r is a record",
						"p is one of its ports",
						"and the key at (snd(r), p) in the window of r is the key at d")
					inW, internal, record, sameKey := given[0], given[2], given[3], given[5]
					window := a.TermAs[D]("fst(r)")
					dart := a.TermAs[Prod[Nat, Nat]]("(snd(r), p)")
					over := a.Have(
						"r lies over a window of W",
						"fst(r) ∈ W",
						By(record))
					a.Cases(a.TermAs[Bool]("(snd(r), p) ∈ port_boundary(s(fst(r)), b(fst(r)))"))
					a.When(
						"(snd(r), p) is a stub of the window of r",
						func(a *Argument, stub Fact) {
							stubs := a.TermAs[Fun[Nat, Prod[Nat, Nat]]]("b(fst(r))")
							j, at := a.ObtainAs[Nat](
								"(snd(r), p) is the stub b(fst(r), j) of some j < s(fst(r))",
								"∃j:num. j < s(fst(r)) ∧ b(fst(r), j) = (snd(r), p)",
								By(
									stub,
									port_map.PortBoundaryDef.At(s.Apply(window), stubs),
									set_basic.InImage.At(stubs, a.TermAs[Set[Nat]]("{i:num | i < s(fst(r))}"), dart)))
							a.Show(
								"impossible: that key begins below N, the key at d with the code of d, above N",
								ByArith(
									sameKey,
									at,
									over,
									inW,
									internal,
									keys.At(window, dart),
									belowN.At(window, j),
									keys.At(w, d),
									aboveN.At(w, d),
									pairs.Fst.At(a.TermAs[Nat]("code(w, d)"), a.TermAs[Nat]("code(w, τ(w, d))"))))
						})
					a.Otherwise(
						"(snd(r), p) is internal in the window of r",
						func(a *Argument, internalToo Fact) {
							sameCode := a.Have(
								"the two keys begin with the two codes",
								"code(fst(r), (snd(r), p)) = code(w, d)",
								By(
									sameKey,
									internalToo,
									internal,
									over,
									inW,
									keys.At(window, dart),
									keys.At(w, d),
									pairs.PairEq.At(
										a.TermAs[Nat]("code(fst(r), (snd(r), p))"),
										a.TermAs[Nat]("code(fst(r), τ(fst(r), (snd(r), p)))"),
										a.TermAs[Nat]("code(w, d)"),
										a.TermAs[Nat]("code(w, τ(w, d))"))))
							a.Show(
								"so the window of r is w and (snd(r), p) is d",
								By(
									sameCode,
									over,
									inW,
									codesApart.At(window, w, dart, d),
									pairs.PairEta.At(r),
									pairs.PairEq.At(a.TermAs[Nat]("snd(r)"), p, a.TermAs[Nat]("fst(d)"), a.TermAs[Nat]("snd(d)")),
									pairs.PairEta.At(d)))
						})
				}))
			a.Take(a.TermAs[Fun2[Prod[D, Nat], Nat, Prod[Nat, Nat]]](
				"λr:prod(D, num). λp:num. K(fst(r), (snd(r), p))"))
			a.Show(
				"κ at the record (w, u) and the port p is K at the dart (u, p) of w",
				Simp(Fwd(pairs.Fst), Fwd(pairs.Snd), Fwd(pairs.PairEta)),
				By(keys, reversed, alone, pairs.PairSwapDef))
		}),
})}
