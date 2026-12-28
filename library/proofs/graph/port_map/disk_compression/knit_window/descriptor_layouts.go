package knit_window

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/port_map"
	"github.com/euc-ai/xugo/library/proofs/graph/simple_graph"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// PartLayouts — the parts of a configuration are laid out by the windows of its assembly: let V list
// the records T one-to-one by f, let σ join every dart of V to one carrying the reversed socket in a
// connected map, let the own half of the socket of a record of T at each port name its part, and let
// the separator have certified the assembly: its names one-to-one, each part of its vertices
// connected, with a leader named by the part and at most K vertices. Then the names are one-to-one
// on T, and the part of each record r of T is laid out by its window, the vertices of V whose record
// lies in the part of r: f lists the part one-to-one on the window, which has at most K vertices and
// a leader whose name is the part of all of them, and the window is a window of the assembly
// (PartWindow), with a stub unless it is all of V. A window short of V is left by an edge of the
// connected map (ConnectedCut), and the dart of that edge leaves the window, so it is a stub.
var PartLayouts = partLayoutsThm{family.Add(registry.ProofEntry{
	Name: "PartLayouts",
	Key:  "prop_2cf6d7129e445e5d",
	Build: family.Theorem(Statement{
		Binders: "∀V:set(num). " +
			"∀σ:(prod(num, num) → prod(num, num)). " +
			"∀f:(num → A). " +
			"∀κ:(A → num → prod(B, B)). " +
			"∀name part:(A → num). " +
			"∀peer:(B → num). " +
			"∀K:num. " +
			"∀T:set(A).",
		Hypotheses: []string{
			"bijective_on(V, T, f)",
			"port_map_on(V, σ)",
			"graph_connected(V, port_simple(σ))",
			"∀d:prod(num, num). d ∈ port_darts(V) ⇒ «socket»(σ(d)) = pair_swap(«socket»(d))",
			"∀a:A. ∀p:num. a ∈ T ∧ p < 4 ⇒ peer(fst(κ(a, p))) = part(a)",
			"injective_on(V, λv:num. name(f(v)))",
			"port_clusters(V, σ, λv:num. part(f(v)))",
			"∀u:num. " +
				"    u ∈ V ⇒ " +
				"    (∃v:num. v ∈ V ∧ name(f(v)) = part(f(u)) ∧ part(f(v)) = part(f(u))) ∧ " +
				"    card({v:num | v ∈ V ∧ part(f(v)) = part(f(u))}) ≤ K",
		},
		Conclusion: "injective_on(T, name) ∧ " +
			"(∀r:A. " +
			"    r ∈ T ⇒ " +
			"    ∃k:num. ∃c:(num → prod(num, num)). " +
			"        bijective_on(«window»(r), {a:A | a ∈ T ∧ part(a) = part(r)}, f) ∧ " +
			"        card(«window»(r)) ≤ K ∧ " +
			"        (∃u:num. u ∈ «window»(r) ∧ (∀v:num. v ∈ «window»(r) ⇒ part(f(v)) = name(f(u)))) ∧ " +
			"        disk_window(«window»(r), port_internal(«window»(r), σ), k, c, f, κ) ∧ " +
			"        port_boundary(k, c) = «leaving»(r) ∧ " +
			"        (∀d:prod(num, num). " +
			"            d ∈ port_darts(«window»(r)) ⇒ " +
			"            (peer(fst(«socket»(d))) ≠ peer(snd(«socket»(d))) ⇔ d ∈ port_boundary(k, c))) ∧ " +
			"        («window»(r) ≠ V ⇒ 0 < k))",
		Abbrev: Abbrev{
			{Name: "socket", Text: "λd:prod(num, num). κ(f(fst(d)), snd(d))"},
			{Name: "window", Text: "λr:A. {v:num | v ∈ V ∧ part(f(v)) = part(r)}"},
			{Name: "leaving", Text: "λr:A. " +
				"    {d:prod(num, num) | d ∈ port_darts(«window»(r)) ∧ σ(d) ∉ port_darts(«window»(r))}"},
		},
	},
		func(
			a *Argument,
			V *Expr[Set[Nat]],
			σ *Arrow[Prod[Nat, Nat], Prod[Nat, Nat]],
			f *Arrow[Nat, A],
			κ *Arrow2[A, Nat, Prod[B, B]],
			name, part *Arrow[A, Nat],
			peer *Arrow[B, Nat],
			K *Expr[Nat],
			T *Expr[Set[A]],
			bijection, mapped, connected, joined, own, named, clusters, certified Fact,
		) {
			listing := a.Conjuncts(
				a.Unfolded(bijection, functions.BijectiveOnDef),
				"f is one-to-one on V",
				"and lists T")
			oneToOne, listed := listing[0], listing[1]
			parted := a.Have(
				"the own half of the socket at a dart of V names the part of its vertex",
				"∀d:prod(num, num). d ∈ port_darts(V) ⇒ peer(fst(«socket»(d))) = part(f(fst(d)))",
				Derive(func(b *Argument) {
					d := b.FixAs[Prod[Nat, Nat]]("d")
					dart := b.Assume()
					b.Show(
						"its record lies in T and its port below 4",
						BySets(own, dart, listed, port_map.PortDartMember.At(V, d)))
				}))
			byPart := a.TermAs[Fun[Nat, Nat]]("λv:num. part(f(v))")
			a.Show(
				"so do the names, and every part of T is laid out by its window",
				SplitConj(
					Case(
						"the names are one-to-one on T, T being listed one-to-one by V",
						Derive(func(b *Argument) {
							b.Do(Simp(Fwd(functions.InjectiveOnDef)))
							b.FixAs[A]("x")
							b.FixAs[A]("y")
							same := b.Assume()
							u, v, at := b.Obtain2As[Nat, Nat](
								"x and y sit at vertices u and v of V",
								"∃u v:num. u ∈ V ∧ v ∈ V ∧ f(u) = x ∧ f(v) = y",
								BySets(listed, same))
							b.Show(
								"one name at u and v makes them one vertex",
								By(b.Unfolded(named, functions.InjectiveOnDef).At(u, v), at, same))
						})),
					Case(
						"every part of T is laid out by its window",
						Derive(func(b *Argument) {
							r := b.FixAs[A]("r")
							inT := b.Assume()
							w, sits := b.ObtainAs[Nat](
								"r sits at a vertex w of V",
								"∃w:num. w ∈ V ∧ f(w) = r",
								BySets(listed, inT))
							vertices := b.TermAs[Set[Nat]]("«window»(r)")
							records := b.Have(
								"f lists the part of r on its window",
								"image(f, «window»(r)) = {a:A | a ∈ T ∧ part(a) = part(r)}",
								BySets(listed))
							once := b.Have(
								"once each, f being one-to-one on V",
								"injective_on(«window»(r), f)",
								BySets(oneToOne, functions.InjectiveOnSubset.At(f, vertices, V)))
							same := b.Have(
								"the window of r is the part of the vertex w",
								"«window»(r) = {v:num | v ∈ V ∧ part(f(v)) = part(f(w))}",
								BySets(sits))
							small := b.Have(
								"the window of r has at most K vertices and a leader named by the part of each of them",
								"card(«window»(r)) ≤ K ∧ "+
									"(∃u:num. u ∈ «window»(r) ∧ (∀v:num. v ∈ «window»(r) ⇒ part(f(v)) = name(f(u))))",
								By(certified.At(w), sits, same))
							connectedPart := b.Have(
								"and it is connected, a part certified by the separator",
								"graph_connected(«window»(r), port_simple(σ))",
								By(
									b.Unfolded(clusters, port_map.PortClustersDef).At(part.Apply(r)),
									sits,
									set_basic.InImage.At(byPart, V, part.Apply(r))))
							k, c, laid := b.Obtain2As[Nat, Fun[Nat, Prod[Nat, Nat]]](
								"so it is a window of the assembly, with stubs listed by c",
								"∃k:num. ∃c:(num → prod(num, num)). "+
									"    disk_window(«window»(r), port_internal(«window»(r), σ), k, c, f, κ) ∧ "+
									"    port_boundary(k, c) = «leaving»(r) ∧ "+
									"    (∀d:prod(num, num). "+
									"        d ∈ port_darts(«window»(r)) ⇒ "+
									"        (peer(fst(«socket»(d))) ≠ peer(snd(«socket»(d))) ⇔ d ∈ port_boundary(k, c)))",
								By(mapped, joined, parted, connectedPart, At(PartWindow, V, σ, f, κ, byPart, peer, part.Apply(r))))
							window := b.Conjuncts(
								laid,
								"the window is a window of the assembly",
								"whose stubs are the darts leaving it",
								"which are the darts whose sockets join two parts")
							stubsLeave := window[1]
							held := b.Have(
								"the window lies in V and holds w",
								"«window»(r) ⊆ V ∧ «window»(r) ≠ ∅",
								BySets(sits))
							stubbed := b.Have(
								"a window short of V has a stub",
								"«window»(r) ≠ V ⇒ 0 < k",
								Derive(func(e *Argument) {
									short := e.Assume()
									_, _, edge := e.Obtain2As[Nat, Nat](
										"an edge of the connected map leaves the window, from x in it to y outside it",
										"∃x y:num. x ∈ «window»(r) ∧ y ∈ V ∧ y ∉ «window»(r) ∧ port_simple(σ, x, y)",
										By(
											connected,
											short,
											held,
											simple_graph.ConnectedCut.At(V, a.TermAs[Fun2[Nat, Nat, Bool]]("port_simple(σ)"), vertices)))
									_, along := e.ObtainAs[Prod[Nat, Nat]](
										"along a dart d at x that σ joins to a dart at y",
										"∃d:prod(num, num). d ∈ port_darts(V) ∧ fst(d) ∈ «window»(r) ∧ fst(σ(d)) ∉ «window»(r)",
										By(edge, port_map.PortSimpleDart))
									stub := e.Have(
										"d leaves the window, so it is a stub",
										"d ∈ port_boundary(k, c)",
										BySets(along, stubsLeave, port_map.PortDartMember))
									_, place := e.ObtainAs[Nat](
										"listed at a place j below k",
										"∃j:num. j < k ∧ c(j) = d",
										BySets(stub, port_map.PortBoundaryDef.At(k, c)))
									e.Show(
										"so there is a stub",
										ByArith(place))
								}))
							b.Take(k)
							b.Take(c)
							laidOnce := b.Have(
								"f lists the part of r one-to-one on its window",
								"bijective_on(«window»(r), {a:A | a ∈ T ∧ part(a) = part(r)}, f)",
								By(records, once, functions.BijectiveOnDef))
							b.Show(
								"the window lays out the part of r",
								By(laidOnce, small, laid, stubbed))
						}))))
		}),
})}
