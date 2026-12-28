package initial_kit

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/disk_value"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/port_map"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/port_surgery"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_ring"
	"github.com/euc-ai/xugo/library/proofs/iterate/int/int_product"
	"github.com/euc-ai/xugo/library/proofs/iterate/int/int_sum"
	"github.com/euc-ai/xugo/library/proofs/iterate/monoidal"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// PendantContraction — hanging a pendant at each terminal of a disk leaves its boundary value
// unchanged, when the pendant N + i reads the indicator of the labels (x(i), x(i), 0, 0) at its four
// ports and the tables h agree with f at the labelings of V that vanish at the open darts off the
// terminals. A letter outside the alphabet makes both values vanish, an open dart carrying its
// letter. Otherwise cut every pendant from its terminal, both cut ends labeled x(i): the states of
// the hung map that read x(i) at each terminal are the states of the cut map, and at any other state
// the pendant table at a terminal read wrongly vanishes. The cut map is σ on V beside the identity on
// the pendants, so its contraction is the product of theirs (PortContractDisjointUnion); the pendants
// contract to 1, and on V the cut labels are the terminal letters at the open darts, where h and f
// agree.
var PendantContraction = pendantContractionThm{family.Add(registry.ProofEntry{
	Name: "PendantContraction",
	Key:  "prop_2f3d612c4cf26faa",
	Build: family.Sections(Statement{
		Binders: "∀V:set(num). " +
			"∀σ:(prod(num, num) → prod(num, num)). " +
			"∀s N w:num. " +
			"∀b:(num → prod(num, num)). " +
			"∀f h:(num → (num → num) → int). " +
			"∀x:(num → num).",
		Hypotheses: []string{
			"port_map_on(V, σ)",
			"injective_on({i:num | i < s}, b)",
			"port_boundary(s, b) ⊆ port_open(V, σ)",
			"∀v:num. v ∈ V ⇒ v < N",
			"∀v:num. ∀y:(num → num). " +
				"    v ∈ V ∧ " +
				"    y ∈ «labels» ∧ " +
				"    (∀p:num. p < 4 ∧ (v, p) ∈ port_open(V, σ) ∧ (v, p) ∉ port_boundary(s, b) ⇒ y(p) = 0) ⇒ " +
				"    h(v, y) = f(v, y)",
			"∀i:num. ∀y:(num → num). " +
				"    i < s ∧ y ∈ «labels» ⇒ " +
				"    h(N + i, y) = " +
				"    COND(y(0) = x(i) ∧ y(1) = x(i) ∧ y(2) = 0 ∧ y(3) = 0, int_of_num(1), int_of_num(0))",
		},
		Conclusion: "disk_boundary_value(V ∪ «pendants», " +
			"    port_hang(σ, s, N, b), " +
			"    s, " +
			"    λi:num. (N + i, 0), " +
			"    w, " +
			"    h, " +
			"    x) = " +
			"disk_boundary_value(V, σ, s, b, w, f, x)",
		Abbrev: Abbrev{
			{Name: "pendants", Text: "{u:num | N ≤ u ∧ u < N + s}"},
			{Name: "labels", Text: "indexed_functions({p:num | p < 4}, " +
				"    λp:num. 0, " +
				"    λp:num. {α:num | α < 2 ^ w})"},
			// Read by the proof alone, over the hung map τ = port_hang(σ, s, N, b); the cut states over its
			// cut map μ and its cut labels z.
			{Name: "pendant letters", Text: "λd:prod(num, num). sum({i:num | i < s ∧ (N + i, 0) = d}, x)"},
			{Name: "terminal letters", Text: "λd:prod(num, num). sum({i:num | i < s ∧ b(i) = d}, x)"},
			{Name: "hung states", Text: "{y:prod(num, num) → num | " +
				"    y ∈ port_states(port_darts(V ∪ «pendants»), 2 ^ w) ∧ " +
				"    (∀d:prod(num, num). " +
				"        d ∈ port_darts(V ∪ «pendants») ⇒ " +
				"        y(d) = y(τ(d)) ∧ (τ(d) = d ⇒ y(d) = sum({i:num | i < s ∧ (N + i, 0) = d}, x)))}"},
			{Name: "cut states", Text: "{y:prod(num, num) → num | " +
				"    y ∈ port_states(port_darts(V ∪ «pendants»), 2 ^ w) ∧ " +
				"    (∀d:prod(num, num). " +
				"        d ∈ port_darts(V ∪ «pendants») ⇒ y(d) = y(μ(d)) ∧ (μ(d) = d ⇒ y(d) = z(d)))}"},
		},
	}, pendantContractionSections),
})}

func pendantContractionSections(ctx *Script, headline string) *GoalStackNode {
	// A contraction vanishes once its boundary word reads a letter outside the alphabet at an open
	// dart: a state labels every dart below m, and labels an open dart by the boundary word.
	outsideVanishes := ctx.Lemma(Statement{
		Binders: "∀U:set(num). " +
			"∀μ:(prod(num, num) → prod(num, num)). " +
			"∀m:num. " +
			"∀g:(num → (num → num) → int). " +
			"∀z:(prod(num, num) → num). " +
			"∀d:prod(num, num).",
		Hypotheses: []string{
			"d ∈ port_open(U, μ)",
			"m ≤ z(d)",
		},
		Conclusion: "port_contract(U, μ, m, g, z) = int_of_num(0)",
	},
		func(
			a *Argument,
			U *Expr[Set[Nat]],
			μ *Arrow[Prod[Nat, Nat], Prod[Nat, Nat]],
			m *Expr[Nat],
			g *Arrow2[Nat, Fun[Nat, Nat], Int],
			z *Arrow[Prod[Nat, Nat], Nat],
			d *Expr[Prod[Nat, Nat]],
			open, outside Fact,
		) {
			fixed := a.Have(
				"d is a dart of U that μ fixes",
				"d ∈ port_darts(U) ∧ μ(d) = d",
				BySets(open, port_map.PortOpenDef.At(U, μ)))
			none := a.Have(
				"no state below m reads z at the open dart d, so every term of the sum vanishes",
				Statement{
					Binders: "∀y:(prod(num, num) → num).",
					Hypotheses: []string{
						"y ∈ port_states(port_darts(U), m)",
						"∀e:prod(num, num). e ∈ port_darts(U) ⇒ y(e) = y(μ(e)) ∧ (μ(e) = e ⇒ y(e) = z(e))",
					},
					Conclusion: "Π_{v∈U} g(v, λi:num. COND(i < 4, y((v, i)), 0)) = int_of_num(0)",
				},
				Derive(func(b *Argument) {
					y := b.FixAs[Fun[Prod[Nat, Nat], Nat]]("y")
					state := b.Conjuncts(
						b.Assume(),
						"y is a state below m",
						"compatible with μ and z")
					b.Show(
						"y would read z(d), at least m, at the dart d",
						ByArith(
							fixed,
							outside,
							state[0],
							state[1].At(d),
							disk_value.PortStatesMember.At(b.TermAs[Set[Prod[Nat, Nat]]]("port_darts(U)"), m, y)))
				}))
			a.Show(
				"so the contraction sums no states",
				Unfold(port_map.PortContractDef),
				By(none, int_sum.Vanish))
		})

	return ctx.Theorem(headline, func(
		a *Argument,
		V *Expr[Set[Nat]],
		σ *Arrow[Prod[Nat, Nat], Prod[Nat, Nat]],
		s, N, w *Expr[Nat],
		b *Arrow[Nat, Prod[Nat, Nat]],
		f, h *Arrow2[Nat, Fun[Nat, Nat], Int],
		x *Arrow[Nat, Nat],
		portMap, oneToOne, openTerminals, below, slabTables, pendantTables Fact,
	) {
		τ, hangDef := a.LetAs[Fun[Prod[Nat, Nat], Prod[Nat, Nat]]]("τ", "port_hang(σ, s, N, b)")
		hung := a.TermAs[Set[Nat]]("V ∪ «pendants»")
		pendants := a.TermAs[Set[Nat]]("«pendants»")
		walk := a.TermAs[Fun[Nat, Prod[Nat, Nat]]]("λi:num. (N + i, 0)")
		alphabet := a.TermAs[Nat]("2 ^ w")
		pendantLetters := a.TermAs[Fun[Prod[Nat, Nat], Nat]]("«pendant letters»")
		terminalLetters := a.TermAs[Fun[Prod[Nat, Nat], Nat]]("«terminal letters»")
		pair := func(
			c *Argument,
			text string,
		) *Expr[Prod[Nat, Nat]] {
			return c.TermAs[Prod[Nat, Nat]](text)
		}
		num := func(c *Argument, text string) *Expr[Nat] { return c.TermAs[Nat](text) }
		pendantWalk := a.Have(
			"the pendant terminals are distinct",
			"injective_on({i:num | i < s}, λi:num. (N + i, 0))",
			Derive(func(c *Argument) {
				c.Do(Simp(Fwd(functions.InjectiveOnDef)))
				c.FixAs[Nat]("i")
				c.FixAs[Nat]("j")
				same := c.Assume()
				c.Show(
					"pendants with one terminal have one index",
					ByArith(same, pairs.PairEq.At(num(c, "N + i"), num(c, "0"), num(c, "N + j"), num(c, "0"))))
			}))
		pendantLabels := a.Conjuncts(
			GroupPremises(pendantWalk, disk_value.PortBoundaryLabels.At(s, walk, x)),
			"the pendant terminal (N + i, 0) reads x(i)",
			"and a dart off the pendant terminals reads no letter")
		terminalLabels := a.Conjuncts(
			GroupPremises(oneToOne, disk_value.PortBoundaryLabels.At(s, b, x)),
			"the terminal b(i) reads x(i)",
			"and a dart off the terminals reads no letter")
		darts := a.Have(
			"the darts of the hung map are those of V and the ports of the pendants",
			"∀d:prod(num, num). "+
				"    d ∈ port_darts(V ∪ «pendants») ⇔ "+
				"    d ∈ port_darts(V) ∨ (N ≤ fst(d) ∧ fst(d) < N + s ∧ snd(d) < 4)",
			a.ForEach(func(d *Expr[Prod[Nat, Nat]]) Action {
				return BySets(port_map.PortDartsUnion.At(V, pendants), port_map.PortDartMember.At(pendants, d))
			}))
		terminalDarts := a.Have(
			"a terminal is an open dart of V at a vertex below N",
			"∀i:num. i < s ⇒ b(i) ∈ port_darts(V) ∧ σ(b(i)) = b(i) ∧ fst(b(i)) < N",
			Derive(func(c *Argument) {
				i := c.FixAs[Nat]("i")
				inRange := c.Assume()
				c.Show(
					"an open dart of V is a dart σ fixes, at a vertex of V",
					By(inRange, openTerminals, below, At(port_map.PortBoundaryOpenStub, V, σ, s, i, b)))
			}))
		offTerminals := a.Have(
			"τ agrees with σ off the terminals",
			"∀d:prod(num, num). d ∈ port_darts(V) ∧ d ∉ port_boundary(s, b) ⇒ τ(d) = σ(d)",
			Derive(func(c *Argument) {
				d := c.FixAs[Prod[Nat, Nat]]("d")
				given := c.Assume()
				c.Show(
					"a dart of V lies below N",
					By(
						Normalized,
						hangDef,
						given,
						below,
						port_map.PortDartMember.At(V, d),
						At(port_surgery.PortHangInside, σ, s, N, b, d)))
			}))
		atTerminals := a.Have(
			"τ joins each terminal b(i) to port 1 of the pendant N + i",
			"∀i:num. i < s ⇒ τ(b(i)) = (N + i, 1) ∧ τ((N + i, 1)) = b(i)",
			Derive(func(c *Argument) {
				i := c.FixAs[Nat]("i")
				inRange := c.Assume()
				c.Show(
					"as the hung map sews the stubs",
					By(hangDef, oneToOne, terminalDarts, inRange, At(port_surgery.PortHangStub, σ, s, N, b, i)))
			}))
		otherPorts := a.Have(
			"and fixes the other ports of the pendants",
			"∀i p:num. i < s ∧ p ≠ 1 ⇒ τ((N + i, p)) = (N + i, p)",
			Derive(func(c *Argument) {
				i := c.FixAs[Nat]("i")
				p := c.FixAs[Nat]("p")
				given := c.Assume()
				c.Show(
					"a pendant port off port 1 is no stub",
					By(Normalized, hangDef, terminalDarts, given, At(port_surgery.PortHangPendant, σ, s, N, b, i, p)))
			}))
		a.Do(Unfold(disk_value.DiskBoundaryValueDef))
		a.Cases(a.TermAs[Bool]("∃i:num. i < s ∧ 2 ^ w ≤ x(i)"))
		a.When(
			"a letter lies outside the alphabet: both values vanish",
			func(c *Argument, outside Fact) {
				i, bad := c.UnpackAs[Nat](outside)
				pendantDart := c.Have(
					"(N + i, 0) is a dart of the hung map",
					"(N + i, 0) ∈ port_darts(V ∪ «pendants»)",
					ByArith(
						bad,
						darts.At(pair(c, "(N + i, 0)")),
						pairs.Fst.At(num(c, "N + i"), num(c, "0")),
						pairs.Snd.At(num(c, "N + i"), num(c, "0"))))
				pendantFixed := c.Have(
					"τ fixes the port 0 of a pendant",
					"τ((N + i, 0)) = (N + i, 0)",
					By(bad, otherPorts.At(i, num(c, "0"))))
				pendantOpen := c.Have(
					"the pendant terminal (N + i, 0) is open",
					"(N + i, 0) ∈ port_open(V ∪ «pendants», τ)",
					BySets(pendantDart, pendantFixed, port_map.PortOpenDef.At(hung, τ)))
				terminalOpen := c.Have(
					"so is the terminal b(i)",
					"b(i) ∈ port_open(V, σ)",
					BySets(bad, openTerminals, port_map.PortBoundaryDef.At(s, b)))
				c.Show(
					"each contraction reads the letter x(i) at an open dart",
					By(
						bad,
						pendantOpen,
						terminalOpen,
						pendantLabels[0].At(i),
						terminalLabels[0].At(i),
						At(outsideVanishes, hung, τ, alphabet, h, pendantLetters, pair(c, "(N + i, 0)")),
						At(outsideVanishes, V, σ, alphabet, f, terminalLetters, c.TermAs[Prod[Nat, Nat]]("b(i)"))))
			})
		a.Otherwise(
			"every letter lies in the alphabet: cut the pendants from their terminals",
			func(c *Argument, inside Fact) {
				letters := c.Have(
					"every letter lies below 2^w",
					"∀i:num. i < s ⇒ x(i) < 2 ^ w",
					ByArith(inside))
				_, μDef := c.LetAs[Fun[Prod[Nat, Nat], Prod[Nat, Nat]]](
					"μ",
					"λd:prod(num, num). COND(d ∈ port_darts(V), σ(d), d)")
				z, zDef := c.LetAs[Fun[Prod[Nat, Nat], Nat]](
					"z",
					"λd:prod(num, num). "+
						"    COND(d ∈ port_darts(V), "+
						"        sum({i:num | i < s ∧ b(i) = d}, x), "+
						"        COND(snd(d) < 2, x(fst(d) - N), 0))")
				identity := c.TermAs[Fun[Prod[Nat, Nat], Prod[Nat, Nat]]]("λd:prod(num, num). d")
				apart := c.Have(
					"no pendant is a vertex of V",
					"∀u:num. u ∈ V ⇒ ¬(N ≤ u)",
					ByArith(below))
				pendantMap := c.Conjuncts(
					c.Have(
						"the pendants carry the identity port map, apart from V",
						"port_map_on(«pendants», λd:prod(num, num). d) ∧ disjoint(V, «pendants»)",
						SplitConj(
							Case(
								"the pendants are finitely many",
								BySets(
									port_map.PortMapOnDef.At(pendants, identity),
									num_segment.FiniteBelowStrict.At(c.TermAs[Nat]("N + s")),
									finite_set.FiniteSubset.At(pendants, c.TermAs[Set[Nat]]("{u:num | u < N + s}")))),
							Case(
								"and lie above the vertices of V",
								BySets(apart, set_basic.DisjointDef.At(V, pendants))))),
					"the identity is a port map on the pendants",
					"which do not meet V")
				split := c.Have(
					"the cut map is σ on V beside the identity on the pendants, so its contraction splits",
					"port_contract(V ∪ «pendants», μ, 2 ^ w, h, z) = "+
						"port_contract(V, σ, 2 ^ w, h, z) * port_contract(«pendants», λd:prod(num, num). d, 2 ^ w, h, z)",
					By(
						μDef,
						portMap,
						pendantMap[0],
						pendantMap[1],
						disk_value.PortContractDisjointUnion.At(V, pendants, σ, identity, alphabet, h, z)))
				pendantPorts := c.Have(
					"a port of a pendant is no dart of V, and the cut "+
						"labels it with the pendant's letter at ports 0 and 1",
					"∀u p:num. N ≤ u ∧ u < N + s ⇒ (u, p) ∉ port_darts(V) ∧ z((u, p)) = COND(p < 2, x(u - N), 0)",
					Derive(func(e *Argument) {
						u := e.FixAs[Nat]("u")
						p := e.FixAs[Nat]("p")
						pendant := e.Assume()
						off := e.Have(
							"u is no vertex of V",
							"(u, p) ∉ port_darts(V)",
							ByArith(pendant, below.At(u), port_map.PortDartAt.At(V, u, p)))
						e.Show(
							"so z falls through to the pendant letters",
							By(off, zDef, pairs.Fst.At(u, p), pairs.Snd.At(u, p)))
					}))
				pendantBelow := c.Have(
					"the cut labels at the pendants lie below 2^w",
					"∀u p:num. N ≤ u ∧ u < N + s ⇒ z((u, p)) < 2 ^ w",
					Derive(func(e *Argument) {
						u := e.FixAs[Nat]("u")
						p := e.FixAs[Nat]("p")
						pendant := e.Assume()
						e.Show(
							"a letter lies below 2^w",
							ByArith(pendant, pendantPorts.At(u, p), letters.At(e.TermAs[Nat]("u - N"))))
					}))
				pendantOne := c.Have(
					"each pendant reads 1 at the cut labels (x(i), x(i), 0, 0)",
					"∀v:num. N ≤ v ∧ v < N + s ⇒ h(v, λi:num. COND(i < 4, z((v, i)), 0)) = int_of_num(1)",
					Derive(func(e *Argument) {
						v := e.FixAs[Nat]("v")
						pendant := e.Assume()
						row := e.Have(
							"its row is a label",
							"(λi:num. COND(i < 4, z((v, i)), 0)) ∈ «labels»",
							Simp(Fwd(indexed_functions.IndexedFunctionsDef)),
							BySets(pendantBelow.At(v), pendant))
						e.Show(
							"the pendant's table is the indicator of its own labels",
							ByArith(
								pendant,
								row,
								pendantPorts.At(v, num(e, "0")),
								pendantPorts.At(v, num(e, "1")),
								pendantPorts.At(v, num(e, "2")),
								pendantPorts.At(v, num(e, "3")),
								pendantTables.At(
									e.TermAs[Nat]("v - N"),
									e.TermAs[Fun[Nat, Nat]]("λi:num. COND(i < 4, z((v, i)), 0)"))))
					}))
				pendantsContract := c.Have(
					"the pendants contract to 1",
					"port_contract(«pendants», λd:prod(num, num). d, 2 ^ w, h, z) = int_of_num(1)",
					Derive(func(e *Argument) {
						bounded := e.Have(
							"the cut labels at the darts of the pendants lie below 2^w",
							"∀d:prod(num, num). d ∈ port_darts(«pendants») ⇒ z(d) < 2 ^ w",
							Derive(func(g *Argument) {
								d := g.FixAs[Prod[Nat, Nat]]("d")
								dart := g.Assume()
								g.Show(
									"d is a port of a pendant",
									By(
										dart,
										pendantBelow.At(g.TermAs[Nat]("fst(d)"), g.TermAs[Nat]("snd(d)")),
										port_map.PortDartMember.At(pendants, d),
										pairs.PairEta.At(d)))
							}))
						ones := e.Have(
							"a product of ones is one",
							"Π_{v∈«pendants»} h(v, λi:num. COND(i < 4, z((v, i)), 0)) = int_of_num(1)",
							BySets(
								pendantOne,
								int_product.IntProductSuperset.At(e.TermAs[Set[Nat]]("∅⟨A:num⟩"),
									pendants,
									e.TermAs[Fun[Nat, Int]]("λv:num. h(v, λi:num. COND(i < 4, z((v, i)), 0))")),
								int_product.IntProductClauses))
						e.Show(
							"under the identity the contraction is the product of the tables at the cut labels",
							By(bounded, ones, disk_value.PortContractIdentity.At(pendants, alphabet, h, z)))
					}))
				openLetters := c.Have(
					"at the open darts of V the cut labels are the terminal letters",
					"∀d:prod(num, num). d ∈ port_open(V, σ) ⇒ z(d) = sum({i:num | i < s ∧ b(i) = d}, x)",
					BySets(zDef, port_map.PortOpenDef.At(V, σ)))
				tablesAgree := c.Have(
					"h and f contract alike on V",
					"port_contract(V, σ, 2 ^ w, h, «terminal letters») = "+
						"port_contract(V, σ, 2 ^ w, f, «terminal letters»)",
					Derive(func(e *Argument) {
						vertexwise := e.Have(
							"at a state of V the tables h and f agree",
							Statement{
								Binders: "∀y:prod(num, num) → num. ∀v:num.",
								Hypotheses: []string{
									"y ∈ port_states(port_darts(V), 2 ^ w)",
									"∀d:prod(num, num). " +
										"    d ∈ port_darts(V) ⇒ y(d) = y(σ(d)) ∧ (σ(d) = d ⇒ y(d) = sum({i:num | i < s ∧ b(i) = d}, x))",
									"v ∈ V",
								},
								Conclusion: "h(v, λi:num. COND(i < 4, y((v, i)), 0)) = f(v, λi:num. COND(i < 4, y((v, i)), 0))",
							},
							Derive(func(g *Argument) {
								y := g.FixAs[Fun[Prod[Nat, Nat], Nat]]("y")
								v := g.FixAs[Nat]("v")
								state := g.Conjuncts(
									g.Assume(),
									"y is a state below 2^w",
									"compatible with σ",
									"v is a vertex")
								bounded := g.Have(
									"y lies below 2^w at the ports of v",
									"∀p:num. p < 4 ⇒ y((v, p)) < 2 ^ w",
									Derive(func(k *Argument) {
										p := k.FixAs[Nat]("p")
										port := k.Assume()
										k.Show(
											"(v, p) is a dart of V",
											BySets(
												state[0],
												state[2],
												port,
												disk_value.PortStatesMember.At(k.TermAs[Set[Prod[Nat, Nat]]]("port_darts(V)"),
													alphabet,
													y),
												port_map.PortDartAt.At(V, v, p)))
									}))
								row := g.Have(
									"its row at v is a label",
									"(λi:num. COND(i < 4, y((v, i)), 0)) ∈ «labels»",
									Simp(Fwd(indexed_functions.IndexedFunctionsDef)),
									BySets(bounded))
								silent := g.Have(
									"the row vanishes at the open ports of v off the terminals",
									Statement{
										Binders: "∀p:num.",
										Hypotheses: []string{
											"p < 4",
											"(v, p) ∈ port_open(V, σ)",
											"(v, p) ∉ port_boundary(s, b)",
										},
										Conclusion: "COND(p < 4, y((v, p)), 0) = 0",
									},
									Derive(func(k *Argument) {
										k.FixAs[Nat]("p")
										given := k.Assume()
										open := k.Have(
											"(v, p) is a dart of V that σ fixes",
											"(v, p) ∈ port_darts(V) ∧ σ((v, p)) = (v, p)",
											BySets(given, port_map.PortOpenDef.At(V, σ)))
										k.Show(
											"an open dart off the terminals reads no letter",
											ByArith(given, open, state[1].At(pair(k, "(v, p)")), terminalLabels[1].At(pair(k, "(v, p)"))))
									}))
								g.Show(
									"the slab tables are kept at such labelings",
									By(
										state[2],
										row,
										silent,
										slabTables.At(v, g.TermAs[Fun[Nat, Nat]]("λi:num. COND(i < 4, y((v, i)), 0)"))))
							}))
						productwise := e.Have(
							"so the products agree at every state",
							Statement{
								Binders: "∀y:(prod(num, num) → num).",
								Hypotheses: []string{
									"y ∈ port_states(port_darts(V), 2 ^ w)",
									"∀d:prod(num, num). " +
										"    d ∈ port_darts(V) ⇒ y(d) = y(σ(d)) ∧ (σ(d) = d ⇒ y(d) = sum({i:num | i < s ∧ b(i) = d}, x))",
								},
								Conclusion: "Π_{v∈V} h(v, λi:num. COND(i < 4, y((v, i)), 0)) = " +
									"Π_{v∈V} f(v, λi:num. COND(i < 4, y((v, i)), 0))",
							},
							Derive(func(g *Argument) {
								y := g.FixAs[Fun[Prod[Nat, Nat], Nat]]("y")
								state := g.Assume()
								factors := g.Have(
									"factor by factor",
									"∀v:num. v ∈ V ⇒ h(v, λi:num. COND(i < 4, y((v, i)), 0)) = f(v, λi:num. COND(i < 4, y((v, i)), 0))",
									By(state, vertexwise.At(y)))
								g.Show(
									"products with agreeing factors agree",
									Simp(Fwd(int_product.IntProductDef)),
									By(
										factors,
										monoidal.Congruence.At(g.TermAs[Op[Int]]("int_mul"),
											V,
											g.TermAs[Fun[Nat, Int]]("λv:num. h(v, λi:num. COND(i < 4, y((v, i)), 0))"),
											g.TermAs[Fun[Nat, Int]]("λv:num. f(v, λi:num. COND(i < 4, y((v, i)), 0))")),
										int_ring.MonoidalMul))
							}))
						e.Show(
							"both contractions sum the agreeing products over the same states",
							Unfold(port_map.PortContractDef),
							By(productwise, int_sum.Congruence))
					}))
				cutEnds := c.Have(
					"the cut keeps both ends of a cut pair, each labeled with the terminal's letter",
					Statement{
						Binders: "∀i:num.",
						Hypotheses: []string{
							"i < s",
						},
						Conclusion: "μ(b(i)) = b(i) ∧ " +
							"z(b(i)) = x(i) ∧ " +
							"μ((N + i, 1)) = (N + i, 1) ∧ " +
							"z((N + i, 1)) = x(i) ∧ " +
							"b(i) ≠ (N + i, 1) ∧ " +
							"b(i) ∈ port_darts(V ∪ «pendants») ∧ " +
							"(N + i, 1) ∈ port_darts(V ∪ «pendants»)",
					},
					Derive(func(e *Argument) {
						i := e.FixAs[Nat]("i")
						inRange := e.Assume()
						e.Show(
							"b(i) is a terminal of V, (N + i, 1) a port of a pendant",
							ByArith(
								inRange,
								terminalDarts.At(i),
								terminalLabels[0].At(i),
								pendantPorts.At(e.TermAs[Nat]("N + i"), num(e, "1")),
								darts.At(e.TermAs[Prod[Nat, Nat]]("b(i)")),
								darts.At(pair(e, "(N + i, 1)")),
								μDef,
								zDef,
								pairs.Fst.At(num(e, "N + i"), num(e, "1")),
								pairs.Snd.At(num(e, "N + i"), num(e, "1"))))
					}))
				elsewhere := c.Have(
					"off the cut pairs the cut map is τ and the cut labels are the pendant letters",
					Statement{
						Binders: "∀d:prod(num, num).",
						Hypotheses: []string{
							"d ∈ port_darts(V ∪ «pendants»)",
							"d ∉ port_boundary(s, b)",
							"¬(N ≤ fst(d) ∧ fst(d) < N + s ∧ snd(d) = 1)",
						},
						Conclusion: "μ(d) = τ(d) ∧ z(d) = sum({i:num | i < s ∧ (N + i, 0) = d}, x)",
					},
					Derive(func(e *Argument) {
						d := e.FixAs[Prod[Nat, Nat]]("d")
						given := e.Assume()
						e.Cases(e.TermAs[Bool]("d ∈ port_darts(V)"))
						e.When(
							"d is a dart of V off the terminals",
							func(g *Argument, dart Fact) {
								unlike := g.Have(
									"d lies at a vertex below N, so is no pendant terminal",
									"∀i:num. (N + i, 0) ≠ d",
									Derive(func(k *Argument) {
										k.FixAs[Nat]("i")
										k.Show(
											"first coordinates differ",
											ByArith(
												dart,
												below.At(k.TermAs[Nat]("fst(d)")),
												port_map.PortDartMember.At(V, d),
												pairs.Fst.At(k.TermAs[Nat]("N + i"),
													num(k, "0"))))
									}))
								offPendants := g.Have(
									"d is off the pendant terminals",
									"d ∉ port_boundary(s, λi:num. (N + i, 0))",
									BySets(unlike, port_map.PortBoundaryDef.At(s, walk)))
								g.Show(
									"μ and τ are σ at d, and neither word labels it",
									ByArith(
										dart,
										given,
										offPendants,
										offTerminals.At(d),
										terminalLabels[1].At(d),
										pendantLabels[1].At(d),
										μDef,
										zDef))
							})
						e.Otherwise(
							"d is a port of a pendant other than 1",
							func(g *Argument, pendant Fact) {
								g.Cases(g.TermAs[Bool]("snd(d) = 0"))
								g.When(
									"its port 0, the pendant terminal",
									func(k *Argument, zero Fact) {
										k.Show(
											"both maps fix it, and it reads the pendant's letter",
											ByArith(
												zero,
												pendant,
												given,
												darts.At(d),
												pendantPorts.At(k.TermAs[Nat]("fst(d)"), k.TermAs[Nat]("snd(d)")),
												otherPorts.At(k.TermAs[Nat]("fst(d) - N"), k.TermAs[Nat]("snd(d)")),
												pendantLabels[0].At(k.TermAs[Nat]("fst(d) - N")),
												μDef,
												pairs.PairEta.At(d)))
									})
								g.Otherwise(
									"its port 2 or 3",
									func(k *Argument, other Fact) {
										unlike := k.Have(
											"d is no pendant terminal",
											"∀i:num. (N + i, 0) ≠ d",
											Derive(func(l *Argument) {
												l.FixAs[Nat]("i")
												l.Show(
													"second coordinates differ",
													By(Normalized, other, pairs.Snd.At(l.TermAs[Nat]("N + i"), num(l, "0"))))
											}))
										offPendants := k.Have(
											"so d is off the pendant terminals",
											"d ∉ port_boundary(s, λi:num. (N + i, 0))",
											BySets(unlike, port_map.PortBoundaryDef.At(s, walk)))
										k.Show(
											"both maps fix it, and it reads no letter",
											ByArith(
												other,
												pendant,
												given,
												offPendants,
												darts.At(d),
												pendantPorts.At(k.TermAs[Nat]("fst(d)"), k.TermAs[Nat]("snd(d)")),
												otherPorts.At(k.TermAs[Nat]("fst(d) - N"), k.TermAs[Nat]("snd(d)")),
												pendantLabels[1].At(d),
												μDef,
												pairs.PairEta.At(d)))
									})
							})
					}))
				portOne := c.Have(
					"the port 1 of a pendant is the port (N + i, 1) of a terminal i",
					"∀d:prod(num, num). N ≤ fst(d) ∧ fst(d) < N + s ∧ snd(d) = 1 ⇒ ∃i:num. i < s ∧ d = (N + i, 1)",
					Derive(func(e *Argument) {
						d := e.FixAs[Prod[Nat, Nat]]("d")
						one := e.Assume()
						e.Take(e.TermAs[Nat]("fst(d) - N"))
						e.Show(
							"d is (fst(d), 1), and fst(d) is N + (fst(d) − N)",
							ByArith(
								one,
								pairs.PairEta.At(d),
								pairs.PairEq.At(
									e.TermAs[Nat]("fst(d)"),
									e.TermAs[Nat]("snd(d)"),
									e.TermAs[Nat]("N + (fst(d) - N)"),
									num(e, "1"))))
					}))
				cutToHung := c.Have(
					"a state of the cut map is a state of τ",
					Statement{
						Binders: "∀y:prod(num, num) → num. ∀d:prod(num, num).",
						Hypotheses: []string{
							"∀e:prod(num, num). e ∈ port_darts(V ∪ «pendants») ⇒ y(e) = y(μ(e)) ∧ (μ(e) = e ⇒ y(e) = z(e))",
							"d ∈ port_darts(V ∪ «pendants»)",
						},
						Conclusion: "y(d) = y(τ(d)) ∧ (τ(d) = d ⇒ y(d) = sum({i:num | i < s ∧ (N + i, 0) = d}, x))",
					},
					Derive(func(e *Argument) {
						e.FixAs[Fun[Prod[Nat, Nat], Nat]]("y")
						d := e.FixAs[Prod[Nat, Nat]]("d")
						given := e.Conjuncts(
							e.Assume(),
							"y is a state of the cut map",
							"d is a dart")
						cut := given[0]
						e.Cases(e.TermAs[Bool]("d ∈ port_boundary(s, b)"))
						e.When(
							"d is a terminal b(i)",
							func(g *Argument, terminal Fact) {
								i, at := g.ObtainAs[Nat](
									"its index",
									"∃i:num. i < s ∧ b(i) = d",
									BySets(terminal, port_map.PortBoundaryDef.At(s, b)))
								g.Show(
									"both cut ends read x(i), and τ joins them",
									By(
										at,
										cutEnds.At(i),
										cut.At(g.TermAs[Prod[Nat, Nat]]("b(i)")),
										cut.At(pair(g, "(N + i, 1)")),
										atTerminals.At(i)))
							})
						e.Otherwise(
							"d is no terminal",
							func(g *Argument, notTerminal Fact) {
								g.Cases(g.TermAs[Bool]("N ≤ fst(d) ∧ fst(d) < N + s ∧ snd(d) = 1"))
								g.When(
									"d is the port 1 of a pendant",
									func(k *Argument, one Fact) {
										i, at := k.UnpackAs[Nat](GroupPremises(one, portOne.At(d)), "i")
										k.Show(
											"both cut ends read x(i), and τ joins them",
											By(
												at,
												cutEnds.At(i),
												cut.At(k.TermAs[Prod[Nat, Nat]]("b(i)")),
												cut.At(pair(k, "(N + i, 1)")),
												atTerminals.At(i)))
									})
								g.Otherwise(
									"d is off the cut pairs",
									func(k *Argument, generic Fact) {
										k.Show(
											"there the cut map is τ with the pendant letters",
											By(given[1], notTerminal, generic, elsewhere.At(d), cut.At(d)))
									})
							})
					}))
				hungToCut := c.Have(
					"a state of τ reading x(i) at each terminal b(i) is a state of the cut map",
					Statement{
						Binders: "∀y:prod(num, num) → num. ∀d:prod(num, num).",
						Hypotheses: []string{
							"∀e:prod(num, num). " +
								"    e ∈ port_darts(V ∪ «pendants») ⇒ " +
								"    y(e) = y(τ(e)) ∧ (τ(e) = e ⇒ y(e) = sum({i:num | i < s ∧ (N + i, 0) = e}, x))",
							"∀i:num. i < s ⇒ y(b(i)) = x(i)",
							"d ∈ port_darts(V ∪ «pendants»)",
						},
						Conclusion: "y(d) = y(μ(d)) ∧ (μ(d) = d ⇒ y(d) = z(d))",
					},
					Derive(func(e *Argument) {
						e.FixAs[Fun[Prod[Nat, Nat], Nat]]("y")
						d := e.FixAs[Prod[Nat, Nat]]("d")
						given := e.Conjuncts(
							e.Assume(),
							"y is a state of τ",
							"reading the letters at the terminals",
							"d is a dart")
						e.Cases(e.TermAs[Bool]("d ∈ port_boundary(s, b)"))
						e.When(
							"d is a terminal b(i)",
							func(g *Argument, terminal Fact) {
								i, at := g.ObtainAs[Nat](
									"its index",
									"∃i:num. i < s ∧ b(i) = d",
									BySets(terminal, port_map.PortBoundaryDef.At(s, b)))
								g.Show(
									"the cut fixes it, and y reads x(i) there",
									By(at, cutEnds.At(i), given[1].At(i)))
							})
						e.Otherwise(
							"d is no terminal",
							func(g *Argument, notTerminal Fact) {
								g.Cases(g.TermAs[Bool]("N ≤ fst(d) ∧ fst(d) < N + s ∧ snd(d) = 1"))
								g.When(
									"d is the port 1 of a pendant",
									func(k *Argument, one Fact) {
										i, at := k.UnpackAs[Nat](GroupPremises(one, portOne.At(d)), "i")
										k.Show(
											"the cut fixes it, and y carries x(i) to it from b(i)",
											By(at, cutEnds.At(i), given[0].At(pair(k, "(N + i, 1)")), given[1].At(i), atTerminals.At(i)))
									})
								g.Otherwise(
									"d is off the cut pairs",
									func(k *Argument, generic Fact) {
										k.Show(
											"there the cut map is τ with the pendant letters",
											By(given[2], notTerminal, generic, elsewhere.At(d), given[0].At(d)))
									})
							})
					}))
				misread := c.Have(
					"a state of τ misreading a terminal makes the products vanish",
					Statement{
						Binders: "∀y:prod(num, num) → num.",
						Hypotheses: []string{
							"y ∈ port_states(port_darts(V ∪ «pendants»), 2 ^ w)",
							"∀e:prod(num, num). " +
								"    e ∈ port_darts(V ∪ «pendants») ⇒ " +
								"    y(e) = y(τ(e)) ∧ (τ(e) = e ⇒ y(e) = sum({i:num | i < s ∧ (N + i, 0) = e}, x))",
							"¬(∀i:num. i < s ⇒ y(b(i)) = x(i))",
						},
						Conclusion: "Π_{v∈V ∪ «pendants»} h(v, λi:num. COND(i < 4, y((v, i)), 0)) = int_of_num(0)",
					},
					Derive(func(e *Argument) {
						y := e.FixAs[Fun[Prod[Nat, Nat], Nat]]("y")
						given := e.Conjuncts(
							e.Assume(),
							"y is a state below 2^w",
							"compatible with τ",
							"misreading a terminal")
						i, wrong := e.ObtainAs[Nat](
							"a terminal b(i) misread",
							"∃i:num. i < s ∧ y(b(i)) ≠ x(i)",
							By(given[2]))
						bounded := e.Have(
							"y lies below 2^w at the ports of N + i",
							"∀p:num. p < 4 ⇒ y((N + i, p)) < 2 ^ w",
							Derive(func(g *Argument) {
								p := g.FixAs[Nat]("p")
								port := g.Assume()
								g.Show(
									"(N + i, p) is a dart of the hung map",
									ByArith(
										port,
										wrong,
										given[0],
										darts.At(pair(g, "(N + i, p)")),
										disk_value.PortStatesMember.At(g.TermAs[Set[Prod[Nat, Nat]]]("port_darts(V ∪ «pendants»)"),
											alphabet,
											y),
										pairs.Fst.At(num(g, "N + i"), p),
										pairs.Snd.At(num(g, "N + i"), p)))
							}))
						row := e.Have(
							"the row of N + i is a label",
							"(λp:num. COND(p < 4, y((N + i, p)), 0)) ∈ «labels»",
							Simp(Fwd(indexed_functions.IndexedFunctionsDef)),
							BySets(bounded))
						zero := e.Have(
							"the pendant reads at its port 1 the misread letter of b(i), so its table vanishes",
							"h(N + i, λp:num. COND(p < 4, y((N + i, p)), 0)) = int_of_num(0)",
							ByArith(
								wrong,
								row,
								given[1].At(pair(e, "(N + i, 1)")),
								cutEnds.At(i),
								atTerminals.At(i),
								pendantTables.At(i, e.TermAs[Fun[Nat, Nat]]("λp:num. COND(p < 4, y((N + i, p)), 0)"))))
						finite := e.Have(
							"the hung map has finitely many vertices",
							"finite(V ∪ «pendants»)",
							By(
								portMap,
								pendantMap[0],
								port_map.PortMapOnDef.At(V, σ),
								port_map.PortMapOnDef.At(pendants, identity),
								finite_set.FiniteUnion.At(V, pendants)))
						vertex := e.Have(
							"N + i is a vertex of the hung map",
							"N + i ∈ V ∪ «pendants»",
							ByArith(
								wrong,
								darts.At(pair(e, "(N + i, 0)")),
								port_map.PortDartAt.At(hung, num(e, "N + i"), num(e, "0")),
								pairs.Fst.At(num(e, "N + i"), num(e, "0")),
								pairs.Snd.At(num(e, "N + i"), num(e, "0"))))
						e.Show(
							"a product with a vanishing factor vanishes",
							ByArith(
								finite,
								vertex,
								zero,
								int_product.IntProductDef,
								monoidal.Delete.At(e.TermAs[Op[Int]]("int_mul"),
									hung,
									e.TermAs[Fun[Nat, Int]]("λv:num. h(v, λi:num. COND(i < 4, y((v, i)), 0))"),
									num(e, "N + i")),
								int_ring.MonoidalMul))
					}))
				cutContraction := c.Have(
					"cutting the pendants does not change the contraction",
					"port_contract(V ∪ «pendants», τ, 2 ^ w, h, «pendant letters») = "+
						"port_contract(V ∪ «pendants», μ, 2 ^ w, h, z)",
					Derive(func(e *Argument) {
						e.Do(Unfold(port_map.PortContractDef))
						within := e.Have(
							"the cut states are states of τ",
							"«cut states» ⊆ «hung states»",
							BySets(cutToHung))
						silent := e.Have(
							"the products vanish at the other states of τ",
							Statement{
								Binders: "∀y:(prod(num, num) → num).",
								Hypotheses: []string{
									"y ∈ «hung states»",
									"y ∉ «cut states»",
								},
								Conclusion: "Π_{v∈V ∪ «pendants»} h(v, λi:num. COND(i < 4, y((v, i)), 0)) = int_of_num(0)",
							},
							Derive(func(g *Argument) {
								y := g.FixAs[Fun[Prod[Nat, Nat], Nat]]("y")
								given := g.Conjuncts(
									g.Assume(),
									"y is a state of τ",
									"but not of the cut map")
								state := g.Have(
									"y is a state below 2^w, compatible with τ",
									"y ∈ port_states(port_darts(V ∪ «pendants»), 2 ^ w) ∧ "+
										"(∀e:prod(num, num). "+
										"    e ∈ port_darts(V ∪ «pendants») ⇒ "+
										"    y(e) = y(τ(e)) ∧ (τ(e) = e ⇒ y(e) = sum({i:num | i < s ∧ (N + i, 0) = e}, x)))",
									BySets(given[0]))
								compatible := g.Conjuncts(
									state,
									"y is a state below 2^w",
									"compatible with τ")
								g.Cases(g.TermAs[Bool]("∀i:num. i < s ⇒ y(b(i)) = x(i)"))
								g.When(
									"y reads every terminal right",
									func(k *Argument, right Fact) {
										cutCompatible := k.Have(
											"then y is compatible with the cut map",
											"∀d:prod(num, num). d ∈ port_darts(V ∪ «pendants») ⇒ y(d) = y(μ(d)) ∧ (μ(d) = d ⇒ y(d) = z(d))",
											Derive(func(l *Argument) {
												d := l.FixAs[Prod[Nat, Nat]]("d")
												dart := l.Assume()
												l.Show(
													"dart by dart",
													By(dart, compatible[1], right, hungToCut.At(y, d)))
											}))
										k.Show(
											"which contradicts that y is no state of the cut map",
											BySets(compatible[0], cutCompatible, given[1]))
									})
								g.Otherwise(
									"y misreads a terminal",
									func(k *Argument, wrong Fact) {
										k.Show(
											"so its product vanishes",
											By(compatible[0], compatible[1], wrong, misread.At(y)))
									})
							}))
						e.Show(
							"so the sum over the states of τ is the sum over the cut states",
							By(
								within,
								silent,
								int_sum.Superset.At(e.TermAs[Set[Fun[Prod[Nat, Nat], Nat]]]("«cut states»"),
									e.TermAs[Set[Fun[Prod[Nat, Nat], Nat]]]("«hung states»"),
									e.TermAs[Fun[Fun[Prod[Nat, Nat], Nat], Int]](
										"λy:prod(num, num) → num. Π_{v∈V ∪ «pendants»} h(v, λi:num. COND(i < 4, y((v, i)), 0))"))))
					}))
				c.Show(
					"cut, split, contract the pendants to 1, and read the terminal letters on V",
					ByArith(
						cutContraction,
						split,
						pendantsContract,
						tablesAgree,
						openLetters,
						disk_value.PortContractOpenLabels.At(V, σ, alphabet, h, z, terminalLetters)))
			})
	})
}
