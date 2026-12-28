package disk_knit

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/port_map"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/registry"
)

// SocketsApart — when the sockets at the darts of V are one-to-one, the vertices carry distinct
// records: two vertices with one record carry one socket at port 0, so they are one dart.
var SocketsApart = socketsApartThm{family.Add(registry.ProofEntry{
	Name: "SocketsApart",
	Key:  "prop_ad4f0aa993564bfc",
	Build: family.Theorem(Statement{
		Binders: "∀κ:(A → num → B). ∀V:set(num). ∀f:(num → A).",
		Hypotheses: []string{
			"injective_on(port_darts(V), λd:prod(num, num). κ(f(fst(d)), snd(d)))",
		},
		Conclusion: "injective_on(V, f)",
	},
		func(a *Argument, κ *Arrow2[A, Nat, B], V *Expr[Set[Nat]], f *Arrow[Nat, A], oneToOne Fact) {
			a.Do(Simp(Fwd(functions.InjectiveOnDef)))
			u := a.FixAs[Nat]("u")
			w := a.FixAs[Nat]("w")
			same := a.Assume()
			zero := a.TermAs[Nat]("0")
			ports := a.Have(
				"(u, 0) and (w, 0) are darts",
				"(u, 0) ∈ port_darts(V) ∧ (w, 0) ∈ port_darts(V)",
				By(same, port_map.PortDartAt.At(V, u, zero), port_map.PortDartAt.At(V, w, zero)))
			oneDart := a.Have(
				"they carry one socket, so they are one dart",
				"(u, 0) = (w, 0)",
				By(
					a.Unfolded(oneToOne, functions.InjectiveOnDef).At(
						a.TermAs[Prod[Nat, Nat]]("(u, 0)"),
						a.TermAs[Prod[Nat, Nat]]("(w, 0)")),
					ports,
					same,
					pairs.Fst,
					pairs.Snd))
			a.Show(
				"so u = w",
				By(oneDart, pairs.PairEq.At(u, zero, w, zero)))
		}),
})}

// LiftBalance — let σ join every dart of V to one carrying the reversed socket κ(f(v), p), the
// sockets being one-to-one on the darts, and let H put at each vertex v a record above f(v) whose
// socket τ at each port pairs the socket of the record below with a label ℓ. Then the sockets of
// the chosen records balance exactly when the labels agree along every wire of σ. Counted record
// by record the chosen sockets are the sockets at the darts, H being one-to-one (RecordDartCount);
// those balance exactly when some port map joins each dart to one carrying the reversed socket
// (SocketPortMap); such a map joins the sockets below as well, so it is σ (SocketMatchUnique); and
// under a port map a paired socket is joined exactly when its socket and its label are.
var LiftBalance = liftBalanceThm{family.Add(registry.ProofEntry{
	Name: "LiftBalance",
	Key:  "prop_e08d9d1f780a7c04",
	Build: family.Theorem(Statement{
		Binders: "∀κ:(A → num → prod(B, B)). " +
			"∀V:set(num). " +
			"∀f:(num → A). " +
			"∀σ:(prod(num, num) → prod(num, num)). " +
			"∀π:(C → A). " +
			"∀ℓ:(C → num → num). " +
			"∀τ:(C → num → prod(prod(B, num), prod(B, num))). " +
			"∀H:(num → C).",
		Hypotheses: []string{
			"port_map_on(V, σ)",
			"sockets_joined(V, σ, f, κ)",
			"injective_on(port_darts(V), «socket»)",
			"∀j:C. ∀p:num. τ(j, p) = socket_label(κ(π(j), p), ℓ(j, p))",
			"∀v:num. v ∈ V ⇒ π(H(v)) = f(v)",
		},
		Conclusion: "disk_balanced(image(H, V), τ, λj:C. 1) ⇔ " +
			"(∀d:prod(num, num). d ∈ port_darts(V) ⇒ ℓ(H(fst(σ(d))), snd(σ(d))) = ℓ(H(fst(d)), snd(d)))",
		Abbrev: Abbrev{
			{Name: "socket", Text: "λd:prod(num, num). κ(f(fst(d)), snd(d))"},
			{Name: "lifted", Text: "λd:prod(num, num). τ(H(fst(d)), snd(d))"},
		},
	},
		func(
			a *Argument,
			κ *Arrow2[A, Nat, Prod[B, B]],
			V *Expr[Set[Nat]],
			f *Arrow[Nat, A],
			σ *Arrow[Prod[Nat, Nat], Prod[Nat, Nat]],
			π *Arrow[C, A],
			ℓ *Arrow2[C, Nat, Nat],
			τ *Arrow2[C, Nat, Prod[Prod[B, Nat], Prod[B, Nat]]],
			H *Arrow[Nat, C],
			portMap, joined, oneToOne, paired, above Fact,
		) {
			socket := a.TermAs[Fun[Prod[Nat, Nat], Prod[B, B]]]("«socket»")
			lifted := a.TermAs[Fun[Prod[Nat, Nat], Prod[Prod[B, Nat], Prod[B, Nat]]]]("«lifted»")
			finiteV := a.Have(
				"V is finite",
				"finite(V)",
				By(portMap, port_map.PortMapOnDef))
			chosenApart := a.Have(
				"H tells the vertices apart, as f does",
				"injective_on(V, H)",
				By(
					above,
					oneToOne,
					At(SocketsApart, κ, V, f),
					functions.InjectiveOnDef.At(V, H),
					functions.InjectiveOnDef.At(V, f)))
			once := a.Have(
				"each chosen record is chosen at one vertex",
				"∀j:C. j ∈ image(H, V) ⇒ card({v:num | v ∈ V ∧ H(v) = j}) = 1",
				Derive(func(b *Argument) {
					b.FixAs[C]("j")
					chosen := b.Assume()
					_, at := b.UnpackAs[Nat](b.Simplified(chosen, Fwd(set_basic.InImage)), "u")
					single := b.Have(
						"H puts j at u alone",
						"{v:num | v ∈ V ∧ H(v) = j} = {u}",
						BySets(at, chosenApart, functions.InjectiveOnDef.At(V, H)))
					b.Show(
						"so one vertex carries it",
						By(single, cardinality.CardSing))
				}))
			chosen := a.TermAs[Set[C]]("image(H, V)")
			counted := a.Have(
				"counted record by record, the sockets of the chosen records are the sockets at the darts",
				"∀k:prod(prod(B, num), prod(B, num)). "+
					"    Σ_{j∈image(H, V)} 1 * card({p:num | p < 4 ∧ τ(j, p) = k}) = "+
					"    card({d:prod(num, num) | d ∈ port_darts(V) ∧ «lifted»(d) = k})",
				Derive(func(b *Argument) {
					b.FixAs[Prod[Prod[B, Nat], Prod[B, Nat]]]("k")
					b.Show(
						"each chosen record has one copy",
						ByArith(
							finiteV,
							once,
							finite_set.FiniteImage.At(H, V),
							set_order.SubsetRefl.At(chosen),
							At(
								RecordDartCount,
								V,
								chosen,
								H,
								b.TermAs[Fun[C, Nat]]("λj:C. 1"),
								b.TermAs[Fun2[C, Nat, Bool]]("λj:C. λp:num. τ(j, p) = k"))))
				}))
			realizable := a.Have(
				"the chosen sockets balance at the darts exactly when some port map joins them",
				"(∃ρ:(prod(num, num) → prod(num, num)). "+
					"    port_map_on(V, ρ) ∧ "+
					"    (∀d:prod(num, num). d ∈ port_darts(V) ⇒ «lifted»(ρ(d)) = pair_swap(«lifted»(d)))) ⇔ "+
					"(∀k:prod(prod(B, num), prod(B, num)). "+
					"    card({d:prod(num, num) | d ∈ port_darts(V) ∧ «lifted»(d) = pair_swap(k)}) = "+
					"    card({d:prod(num, num) | d ∈ port_darts(V) ∧ «lifted»(d) = k}))",
				By(
					finiteV,
					pairs.PairSwapSwap,
					At(
						SocketPortMap,
						V,
						lifted,
						a.TermAs[Fun[Prod[Prod[B, Nat], Prod[B, Nat]], Prod[Prod[B, Nat], Prod[B, Nat]]]](
							"λk:prod(prod(B, num), prod(B, num)). pair_swap(k)"))))
			splits := a.Have(
				"under a port map a paired socket is joined exactly when its socket and its label are",
				Statement{
					Binders: "∀ρ:(prod(num, num) → prod(num, num)). ∀d:prod(num, num).",
					Hypotheses: []string{
						"port_map_on(V, ρ)",
						"d ∈ port_darts(V)",
					},
					Conclusion: "«lifted»(ρ(d)) = pair_swap(«lifted»(d)) ⇔ " +
						"«socket»(ρ(d)) = pair_swap(«socket»(d)) ∧ ℓ(H(fst(ρ(d))), snd(ρ(d))) = ℓ(H(fst(d)), snd(d))",
				},
				Derive(func(b *Argument) {
					ρ := b.FixAs[Fun[Prod[Nat, Nat], Prod[Nat, Nat]]]("ρ")
					d := b.FixAs[Prod[Nat, Nat]]("d")
					given := b.Conjuncts(
						b.Assume(),
						"ρ is a port map on V",
						"d is a dart")
					points := b.Have(
						"both ends of the wire at d carry records above their points",
						"π(H(fst(ρ(d)))) = f(fst(ρ(d))) ∧ π(H(fst(d))) = f(fst(d))",
						By(
							given[0],
							given[1],
							above,
							port_map.PortMapOnDef.At(V, ρ),
							port_map.PortDartMember.At(V, b.TermAs[Prod[Nat, Nat]]("ρ(d)")),
							port_map.PortDartMember.At(V, d)))
					b.Iff()
					b.Forward(
						"a joined paired socket joins its socket and its label",
						func(c *Argument, pair Fact) {
							components := c.Simplified(pair, Fwd(paired), Fwd(points), Fwd(SocketLabelSwap), Fwd(SocketLabelEq))
							c.Show(
								"read off the socket and the label",
								By(components))
						})
					b.Backward(
						"a joined socket and label join the paired socket",
						func(c *Argument, parts Fact) {
							c.Show(
								"label the joined socket",
								Simp(Fwd(paired), Fwd(points), Fwd(SocketLabelSwap), Fwd(SocketLabelEq)),
								By(parts))
						})
				}))
			a.Iff()
			a.Forward(
				"balanced chosen sockets agree in their labels along σ",
				func(b *Argument, balanced Fact) {
					weighed := b.Unfolded(balanced, DiskBalancedDef)
					atDarts := b.Have(
						"so the chosen sockets balance at the darts",
						"∀k:prod(prod(B, num), prod(B, num)). "+
							"    card({d:prod(num, num) | d ∈ port_darts(V) ∧ «lifted»(d) = pair_swap(k)}) = "+
							"    card({d:prod(num, num) | d ∈ port_darts(V) ∧ «lifted»(d) = k})",
						Derive(func(c *Argument) {
							k := c.FixAs[Prod[Prod[B, Nat], Prod[B, Nat]]]("k")
							c.Show(
								"count both sides record by record",
								By(
									weighed.At(k),
									counted.At(k),
									counted.At(c.TermAs[Prod[Prod[B, Nat], Prod[B, Nat]]]("pair_swap(k)"))))
						}))
					ρ, joins := b.ObtainAs[Fun[Prod[Nat, Nat], Prod[Nat, Nat]]](
						"some port map ρ joins the chosen sockets",
						"∃ρ:(prod(num, num) → prod(num, num)). "+
							"    port_map_on(V, ρ) ∧ "+
							"    (∀d:prod(num, num). d ∈ port_darts(V) ⇒ «lifted»(ρ(d)) = pair_swap(«lifted»(d)))",
						By(atDarts, realizable))
					wired := b.Conjuncts(
						joins,
						"ρ is a port map on V",
						"it joins each chosen socket to its reverse")
					both := b.Have(
						"so ρ joins the sockets and the labels",
						Statement{
							Binders: "∀d:prod(num, num).",
							Hypotheses: []string{
								"d ∈ port_darts(V)",
							},
							Conclusion: "«socket»(ρ(d)) = pair_swap(«socket»(d)) ∧ " +
								"ℓ(H(fst(ρ(d))), snd(ρ(d))) = ℓ(H(fst(d)), snd(d))",
						},
						By(splits, wired[1], wired[0]))
					same := b.Have(
						"the sockets being one-to-one on the darts, ρ is σ",
						"ρ = σ",
						By(
							wired[0],
							portMap,
							oneToOne,
							both,
							b.Unfolded(joined, SocketsJoinedDef),
							At(
								SocketMatchUnique,
								V,
								socket,
								b.TermAs[Fun[Prod[B, B], Prod[B, B]]]("λk:prod(B, B). pair_swap(k)"),
								ρ,
								σ)))
					b.Show(
						"so the labels agree along σ",
						By(b.Simplified(both, Fwd(same))))
				})
			a.Backward(
				"labels agreeing along σ balance the chosen sockets",
				func(b *Argument, agree Fact) {
					joinsσ := b.Have(
						"σ joins each chosen socket to its reverse",
						"∀d:prod(num, num). d ∈ port_darts(V) ⇒ «lifted»(σ(d)) = pair_swap(«lifted»(d))",
						By(splits, agree, b.Unfolded(joined, SocketsJoinedDef), portMap))
					b.Show(
						"so the chosen sockets balance",
						Unfold(DiskBalancedDef),
						By(joinsσ, portMap, realizable, counted))
				})
		}),
})}
