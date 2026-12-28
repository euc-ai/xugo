package port_map

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/graph/simple_graph"
	"github.com/euc-ai/xugo/library/proofs/relations/equivalence"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// PortCovering — a map π from the vertices of a port map into those of a connected one, carrying
// each dart with its mate to a dart of the base with its mate, is an isomorphism onto the base once
// some vertex o of the base has at most one vertex above it. Across a port of u, the mates of the
// vertices above u lie above the neighbour of u, and pairing back returns them, so neighbours have
// equally many vertices above them; by connectedness every vertex has as many as o, at most one,
// and as the cover is not empty, exactly one.
var PortCovering = portCoveringThm{family.Add(registry.ProofEntry{
	Name: "PortCovering",
	Key:  "prop_5e1a4b55d2231f7f",
	Build: family.Theorem(Statement{
		Binders: "∀U V:set(num). ∀τ μ:(prod(num, num) → prod(num, num)). ∀π:(num → num). ∀o:num.",
		Hypotheses: []string{
			"port_map_on(U, τ)",
			"graph_connected(U, port_simple(τ))",
			"port_map_on(V, μ)",
			"V ≠ ∅",
			"image(π, V) ⊆ U",
			"∀d:prod(num, num). d ∈ port_darts(V) ⇒ port_dart_map(π, μ(d)) = τ(port_dart_map(π, d))",
			"o ∈ U",
			"card(«fibre»(o)) ≤ 1",
		},
		Conclusion: "port_isomorphism(V, μ, U, τ, π)",
		Abbrev: Abbrev{
			{Name: "fibre", Text: "λu:num. {z:num | z ∈ V ∧ π(z) = u}"},
		},
	}, func(
		a *Argument,
		U, V *Expr[Set[Nat]],
		τ, μ *Arrow[Prod[Nat, Nat], Prod[Nat, Nat]],
		π *Arrow[Nat, Nat],
		o *Expr[Nat],
		base, connected, cover, nonempty, inside, covering, rooted, once Fact,
	) {
		finite := a.Have(
			"the cover is finite",
			"finite(V)",
			By(cover, PortMapOnDef))
		fewer := a.Have(
			"a port of u carries the vertices above u one-to-one to vertices above its neighbour",
			"∀u p:num. p < 4 ⇒ card(«fibre»(u)) ≤ card(«fibre»(fst(τ((u, p)))))",
			Derive(func(b *Argument) {
				b.FixAs[Nat]("u")
				p := b.FixAs[Nat]("p")
				port := b.Assume()
				across := b.Have(
					"the mate of the port p at a vertex above u lies above "+
						"the neighbour, at the neighbour's port, and pairs back",
					Statement{
						Binders: "∀v:num.",
						Hypotheses: []string{
							"v ∈ V",
							"π(v) = u",
						},
						Conclusion: "fst(μ((v, p))) ∈ V ∧ " +
							"π(fst(μ((v, p)))) = fst(τ((u, p))) ∧ " +
							"snd(μ((v, p))) = snd(τ((u, p))) ∧ " +
							"μ(μ((v, p))) = (v, p)",
					},
					Derive(func(c *Argument) {
						v := c.FixAs[Nat]("v")
						above := c.Assume()
						dart := c.Have(
							"(v, p) is a dart of the cover",
							"(v, p) ∈ port_darts(V)",
							By(port, above, PortDartAt.At(V, v, p)))
						c.Show(
							"the covering at (v, p), read coordinate by coordinate",
							By(
								covering.At(c.TermAs[Prod[Nat, Nat]]("(v, p)")),
								port,
								cover,
								dart,
								above,
								PortMapDart.At(V, μ, v, p),
								PortDartMapDef,
								pairs.Fst.At(π.Apply(c.TermAs[Nat]("fst(μ((v, p)))")), c.TermAs[Nat]("snd(μ((v, p)))")),
								pairs.Snd.At(π.Apply(c.TermAs[Nat]("fst(μ((v, p)))")), c.TermAs[Nat]("snd(μ((v, p)))")),
								pairs.Fst.At(v, p),
								pairs.Snd.At(v, p)))
					}))
				step := b.TermAs[Fun[Nat, Nat]]("λv:num. fst(μ((v, p)))")
				over := b.TermAs[Set[Nat]]("«fibre»(u)")
				next := b.TermAs[Set[Nat]]("«fibre»(fst(τ((u, p))))")
				oneToOne := b.Have(
					"two vertices above u whose mates at p lie at one vertex are one",
					"injective_on(«fibre»(u), λv:num. fst(μ((v, p))))",
					Derive(func(c *Argument) {
						c.Do(Simp(Fwd(functions.InjectiveOnDef)))
						v := c.FixAs[Nat]("v")
						w := c.FixAs[Nat]("w")
						same := c.Assume()
						c.Show(
							"the two mates agree at both coordinates, so the darts they pair back to agree",
							By(
								across.At(v),
								across.At(w),
								same,
								pairs.PairEta.At(c.TermAs[Prod[Nat, Nat]]("μ((v, p))")),
								pairs.PairEta.At(c.TermAs[Prod[Nat, Nat]]("μ((w, p))")),
								pairs.Fst.At(v, p),
								pairs.Fst.At(w, p)))
					}))
				into := b.Have(
					"and the mates lie above the neighbour",
					"image(λv:num. fst(μ((v, p))), «fibre»(u)) ⊆ «fibre»(fst(τ((u, p))))",
					BySets(across))
				b.Show(
					"so u has at most as many vertices above it as its neighbour",
					ByArith(
						finite,
						oneToOne,
						into,
						finite_set.FiniteRestrict.At(V, b.TermAs[Set[Nat]]("λz:num. π(z) = u")),
						finite_set.FiniteRestrict.At(V, b.TermAs[Set[Nat]]("λz:num. π(z) = fst(τ((u, p)))")),
						cardinality.CardImageInj.At(step, over),
						cardinality.CardSubset.At(b.TermAs[Set[Nat]]("image(λv:num. fst(μ((v, p))), «fibre»(u))"), next)))
			}))
		level := a.Have(
			"neighbours have equally many vertices above them",
			"∀x y:num. x ∈ U ∧ y ∈ U ∧ port_simple(τ, x, y) ⇒ card(«fibre»(x)) = card(«fibre»(y))",
			Derive(func(b *Argument) {
				x := b.FixAs[Nat]("x")
				y := b.FixAs[Nat]("y")
				given := b.Conjuncts(
					b.Assume(),
					"x is a vertex",
					"y is a vertex",
					"x and y are neighbours")
				back := b.Have(
					"so are y and x",
					"port_simple(τ, y, x)",
					By(
						base,
						given[0],
						given[1],
						given[2],
						PortSimpleSymmetric.At(U, τ),
						equivalence.SymmetricOnDef.At(U, b.TermAs[Fun2[Nat, Nat, Bool]]("port_simple(τ)"))))
				p, forth := b.ObtainAs[Nat](
					"a port of x leads to y",
					"∃p:num. p < 4 ∧ fst(τ((x, p))) = y",
					By(given[2], PortSimpleDef.At(τ, x, y), PortStepDef.At(τ, x, y)))
				q, backward := b.ObtainAs[Nat](
					"and a port of y leads back to x",
					"∃q:num. q < 4 ∧ fst(τ((y, q))) = x",
					By(back, PortSimpleDef.At(τ, y, x), PortStepDef.At(τ, y, x)))
				b.Show(
					"each count is at most the other",
					ByArith(fewer.At(x, p), fewer.At(y, q), forth, backward))
			}))
		even := a.Have(
			"every vertex has as many vertices above it as o",
			"∀u:num. u ∈ U ⇒ card(«fibre»(u)) = card(«fibre»(o))",
			Derive(func(b *Argument) {
				u := b.FixAs[Nat]("u")
				vertex := b.Assume()
				b.Show(
					"walk from o to u, the count kept along every edge",
					By(
						level,
						connected,
						rooted,
						vertex,
						simple_graph.ReachablePreserves.At(
							U,
							b.TermAs[Fun2[Nat, Nat, Bool]]("port_simple(τ)"),
							b.TermAs[Set[Nat]]("λt:num. card(«fibre»(t)) = card(«fibre»(o))"),
							o,
							u),
						simple_graph.ConnectedDef.At(U, b.TermAs[Fun2[Nat, Nat, Bool]]("port_simple(τ)"))))
			}))
		exactlyOne := a.Have(
			"every vertex has exactly one vertex above it",
			"∀u:num. u ∈ U ⇒ card(«fibre»(u)) = 1",
			Derive(func(b *Argument) {
				u := b.FixAs[Nat]("u")
				vertex := b.Assume()
				w, inV := b.ObtainAs[Nat](
					"a vertex w of the cover",
					"∃w:num. w ∈ V",
					BySets(nonempty))
				occupied := b.Have(
					"π(w) is a vertex with w above it",
					"π(w) ∈ U ∧ card(«fibre»(π(w))) ≠ 0",
					BySets(
						finite,
						inV,
						inside,
						finite_set.FiniteRestrict.At(V, b.TermAs[Set[Nat]]("λz:num. π(z) = π(w)")),
						cardinality.CardEqZero.At(b.TermAs[Set[Nat]]("«fibre»(π(w))"))))
				b.Show(
					"as many as above o: at most one, and not none",
					ByArith(even.At(u), even.At(π.Apply(w)), once, vertex, occupied))
			}))
		bijective := a.Have(
			"π is one-to-one onto U",
			"bijective_on(V, U, π)",
			Simp(Fwd(functions.BijectiveOnDef)),
			SplitConj(
				Case(
					"one-to-one: the fibre of a vertex is a single vertex",
					Derive(func(b *Argument) {
						b.Do(Simp(Fwd(functions.InjectiveOnDef)))
						v := b.FixAs[Nat]("v")
						b.FixAs[Nat]("w")
						same := b.Assume()
						fibre := b.Have(
							"π(v) is a vertex, its fibre finite",
							"π(v) ∈ U ∧ finite(«fibre»(π(v)))",
							BySets(
								same,
								inside,
								finite,
								finite_set.FiniteRestrict.At(V, b.TermAs[Set[Nat]]("λz:num. π(z) = π(v)"))))
						b.Show(
							"so the fibre of π(v) is {v}, and w lies in it",
							BySets(
								exactlyOne.At(π.Apply(v)),
								fibre,
								same,
								cardinality.CardOneSingleton.At(b.TermAs[Set[Nat]]("«fibre»(π(v))"), v)))
					})),
				Case(
					"onto: every vertex has a vertex above it",
					Derive(func(b *Argument) {
						b.Do(Simp(Fwd(set_basic.Extension)))
						u := b.FixAs[Nat]("u")
						b.Iff()
						b.Forward(
							"a value of π is a vertex",
							func(c *Argument, value Fact) {
								c.Show(
									"as π maps V into U",
									BySets(value, inside))
							})
						b.Backward(
							"a vertex is a value of π",
							func(c *Argument, vertex Fact) {
								occupied := c.Have(
									"the fibre of u is not empty",
									"«fibre»(u) ≠ ∅",
									ByArith(
										finite,
										exactlyOne.At(u),
										vertex,
										finite_set.FiniteRestrict.At(V, c.TermAs[Set[Nat]]("λz:num. π(z) = u")),
										cardinality.CardEqZero.At(c.TermAs[Set[Nat]]("«fibre»(u)"))))
								c.Show(
									"so some vertex of V lies above u",
									BySets(occupied))
							})
					}))))
		a.Show(
			"a bijection carrying each dart with its mate to a dart with its mate is an isomorphism",
			By(bijective, covering, At(PortIsomorphismDef, V, U, μ, τ, π)))
	}),
})}
