package disk_knit

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/port_map"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/registry"
)

// SocketPairing — a finite family labelled in a set with an involution s can be paired off by an
// involution of the family carrying every label to its image exactly when its labels are balanced,
// each label carried by as many members as its image. A pairing maps the members of one label
// one-to-one onto those of the image label. Conversely each fibre of the labelling is listed by the
// numbers below its size, and a member is paired with the entry at its own place in the listing of
// the image label's fibre: the two fibres have one size, so the place exists, and pairing twice
// returns to the same place in the original fibre.
var SocketPairing = socketPairingThm{family.Add(registry.ProofEntry{
	Name: "SocketPairing",
	Key:  "prop_a11e544bb5c761e2",
	Build: family.Theorem(Statement{
		Binders: "∀D:set(A). ∀κ:(A → B). ∀s:(B → B).",
		Hypotheses: []string{
			"finite(D)",
			"∀k:B. s(s(k)) = k",
		},
		Conclusion: "(∃g:(A → A). ∀d:A. d ∈ D ⇒ g(d) ∈ D ∧ g(g(d)) = d ∧ κ(g(d)) = s(κ(d))) ⇔ " +
			"(∀k:B. card({e:A | e ∈ D ∧ κ(e) = s(k)}) = card({e:A | e ∈ D ∧ κ(e) = k}))",
	},
		func(a *Argument, D *Expr[Set[A]], κ *Arrow[A, B], s *Arrow[B, B], finite, involution Fact) {
			a.Iff()
			a.Forward(
				"a pairing matches the members of each label with those of its image",
				func(b *Argument, paired Fact) {
					g, pairing := b.UnpackAs[Fun[A, A]](paired, "g")
					b.FixAs[B]("k")
					fibre := b.TermAs[Set[A]]("{e:A | e ∈ D ∧ κ(e) = k}")
					onto := b.Have(
						"g carries the members of label k onto those of label s(k)",
						"image(g, {e:A | e ∈ D ∧ κ(e) = k}) = {e:A | e ∈ D ∧ κ(e) = s(k)}",
						BySets(pairing, involution))
					oneToOne := b.Have(
						"and repeats none of them, g undoing itself",
						"injective_on({e:A | e ∈ D ∧ κ(e) = k}, g)",
						By(pairing, functions.InjectiveOnDef))
					b.Show(
						"so the two labels are carried equally often",
						By(
							onto,
							oneToOne,
							cardinality.CardImageInj.At(g, fibre),
							finite_set.FiniteRestrict.At(D, b.TermAs[Fun[A, Bool]]("λe:A. κ(e) = k")),
							finite))
				})
			a.Backward(
				"balanced labels are paired place by place in the listings of their fibres",
				func(b *Argument, balanced Fact) {
					listings := b.Have(
						"each fibre of the labelling is listed by the numbers below its size",
						"∀k:B. ∃π:(num → A). "+
							"    (∀i:num. i < card({e:A | e ∈ D ∧ κ(e) = k}) ⇒ π(i) ∈ {e:A | e ∈ D ∧ κ(e) = k}) ∧ "+
							"    (∀x:A. "+
							"        x ∈ {e:A | e ∈ D ∧ κ(e) = k} ⇒ ∃i:num. i < card({e:A | e ∈ D ∧ κ(e) = k}) ∧ π(i) = x) ∧ "+
							"    injective_on({i:num | i < card({e:A | e ∈ D ∧ κ(e) = k})}, π)",
						By(finite, num_segment.FiniteEnumeration, finite_set.FiniteRestrict))
					_, listed := b.ObtainAs[Fun2[B, Nat, A]](
						"choose a listing L(k) of every fibre k",
						"∃L:(B → num → A). ∀k:B. "+
							"    (∀i:num. i < card({e:A | e ∈ D ∧ κ(e) = k}) ⇒ L(k, i) ∈ {e:A | e ∈ D ∧ κ(e) = k}) ∧ "+
							"    (∀x:A. "+
							"        x ∈ {e:A | e ∈ D ∧ κ(e) = k} ⇒ "+
							"        ∃i:num. i < card({e:A | e ∈ D ∧ κ(e) = k}) ∧ L(k, i) = x) ∧ "+
							"    injective_on({i:num | i < card({e:A | e ∈ D ∧ κ(e) = k})}, L(k))",
						By(listings))
					_, placed := b.ObtainAs[Fun2[B, A, Nat]](
						"and let ρ(k, x) be the place of x in the listing of its fibre k",
						"∃ρ:(B → A → num). ∀k:B. ∀x:A. "+
							"    x ∈ D ∧ κ(x) = k ⇒ ρ(k, x) < card({e:A | e ∈ D ∧ κ(e) = k}) ∧ L(k, ρ(k, x)) = x",
						By(listed))
					g, pairing := b.LetAs[Fun[A, A]]("g", "λd:A. L(s(κ(d)), ρ(κ(d), d))")
					b.Take(g)
					d := b.FixAs[A]("d")
					inD := b.Assume()
					label := b.TermAs[B]("κ(d)")
					partnerLabel := b.TermAs[B]("s(κ(d))")
					place := b.Have(
						"d sits at a place of its fibre that the fibre of s(κ(d)) has too",
						"ρ(κ(d), d) < card({e:A | e ∈ D ∧ κ(e) = s(κ(d))}) ∧ L(κ(d), ρ(κ(d), d)) = d",
						By(inD, placed.At(label, d), balanced.At(label)))
					partnerFibre := b.Conjuncts(
						listed.At(partnerLabel),
						"L(s(κ(d))) runs in the fibre of s(κ(d))",
						"it reaches the whole fibre",
						"and repeats no entry")
					partner := b.Have(
						"g(d) is the entry at that place of the fibre of s(κ(d))",
						"g(d) ∈ D ∧ κ(g(d)) = s(κ(d))",
						By(pairing, partnerFibre[0].At(b.TermAs[Nat]("ρ(κ(d), d)")), place))
					partnerPlace := b.Have(
						"g(d) sits at its own place in the fibre of s(κ(d))",
						"ρ(s(κ(d)), g(d)) < card({e:A | e ∈ D ∧ κ(e) = s(κ(d))}) ∧ L(s(κ(d)), ρ(s(κ(d)), g(d))) = g(d)",
						By(partner, placed.At(partnerLabel, b.TermAs[A]("g(d)"))))
					samePlace := b.Have(
						"which is the place of d, the listing repeating no entry",
						"ρ(s(κ(d)), g(d)) = ρ(κ(d), d)",
						By(
							b.Unfolded(partnerFibre[2], functions.InjectiveOnDef).At(
								b.TermAs[Nat]("ρ(s(κ(d)), g(d))"),
								b.TermAs[Nat]("ρ(κ(d), d)")),
							partnerPlace,
							place,
							pairing))
					b.Show(
						"so g(d) lies in D with the image label, and g carries it back to the place of d",
						By(partner, place, pairing, involution.At(label), samePlace))
				})
		}),
})}

// SocketPortMap — sockets on the darts of finitely many vertices, in a set with an involution s,
// are realized by a port map, each dart joined to one carrying the image socket and an open dart
// carrying a socket fixed by s, exactly when they are balanced. A port map is a pairing of the
// darts, and a pairing of the darts (SocketPairing), extended by the identity off them, is a port
// map.
var SocketPortMap = socketPortMapThm{family.Add(registry.ProofEntry{
	Name: "SocketPortMap",
	Key:  "prop_794328c1977a899",
	Build: family.Theorem(Statement{
		Binders: "∀V:set(num). ∀κ:(prod(num, num) → B). ∀s:(B → B).",
		Hypotheses: []string{
			"finite(V)",
			"∀k:B. s(s(k)) = k",
		},
		Conclusion: "(∃σ:(prod(num, num) → prod(num, num)). " +
			"    port_map_on(V, σ) ∧ (∀d:prod(num, num). d ∈ port_darts(V) ⇒ κ(σ(d)) = s(κ(d)))) ⇔ " +
			"(∀k:B. " +
			"    card({d:prod(num, num) | d ∈ port_darts(V) ∧ κ(d) = s(k)}) = " +
			"    card({d:prod(num, num) | d ∈ port_darts(V) ∧ κ(d) = k}))",
	},
		func(
			a *Argument,
			V *Expr[Set[Nat]],
			κ *Arrow[Prod[Nat, Nat], B],
			s *Arrow[B, B],
			finite, involution Fact,
		) {
			darts := a.TermAs[Set[Prod[Nat, Nat]]]("port_darts(V)")
			pairable := a.Have(
				"the darts are paired along s exactly when their sockets are balanced",
				"(∃g:(prod(num, num) → prod(num, num)). ∀d:prod(num, num). "+
					"    d ∈ port_darts(V) ⇒ g(d) ∈ port_darts(V) ∧ g(g(d)) = d ∧ κ(g(d)) = s(κ(d))) ⇔ "+
					"(∀k:B. "+
					"    card({d:prod(num, num) | d ∈ port_darts(V) ∧ κ(d) = s(k)}) = "+
					"    card({d:prod(num, num) | d ∈ port_darts(V) ∧ κ(d) = k}))",
				By(finite, involution, At(SocketPairing, darts, κ, s), port_map.PortDartsFinite))
			a.Iff()
			a.Forward(
				"a port map joining every dart to one with the image socket pairs the darts",
				func(b *Argument, realized Fact) {
					σ, matched := b.UnpackAs[Fun[Prod[Nat, Nat], Prod[Nat, Nat]]](realized, "σ")
					parts := b.Conjuncts(
						matched,
						"σ is a port map on V",
						"it joins each dart to one with the image socket")
					involutive := b.Unfolded(parts[0], port_map.PortMapOnDef)
					paired := b.Have(
						"σ pairs the darts along s",
						"∃g:(prod(num, num) → prod(num, num)). ∀d:prod(num, num). "+
							"    d ∈ port_darts(V) ⇒ g(d) ∈ port_darts(V) ∧ g(g(d)) = d ∧ κ(g(d)) = s(κ(d))",
						Derive(func(c *Argument) {
							c.Take(σ)
							c.Show(
								"σ keeps the darts and undoes itself on them",
								By(involutive, parts[1]))
						}))
					b.Show(
						"so the sockets are balanced",
						By(pairable, paired))
				})
			a.Backward(
				"a pairing of the darts, the identity off them, is a port map",
				func(b *Argument, balanced Fact) {
					_, paired := b.ObtainAs[Fun[Prod[Nat, Nat], Prod[Nat, Nat]]](
						"pair the darts along s",
						"∃g:(prod(num, num) → prod(num, num)). ∀d:prod(num, num). "+
							"    d ∈ port_darts(V) ⇒ g(d) ∈ port_darts(V) ∧ g(g(d)) = d ∧ κ(g(d)) = s(κ(d))",
						By(pairable, balanced))
					σ, extended := b.LetAs[Fun[Prod[Nat, Nat], Prod[Nat, Nat]]](
						"σ",
						"λd:prod(num, num). COND(d ∈ port_darts(V), g(d), d)")
					b.Take(σ)
					b.Show(
						"σ is a port map on V joining each dart to one with the image socket",
						By(finite, paired, extended, port_map.PortMapOnDef))
				})
		}),
})}

// SocketMatchUnique — two port maps on V that join every dart to one carrying the image socket,
// the sockets one-to-one on the darts, are equal: on a dart both partners carry the socket
// s(κ(d)), which one dart alone carries, and off the darts both maps fix the point.
var SocketMatchUnique = socketMatchUniqueThm{family.Add(registry.ProofEntry{
	Name: "SocketMatchUnique",
	Key:  "prop_49da2b15ff85edc5",
	Build: family.Theorem(Statement{
		Binders: "∀V:set(num). " +
			"∀κ:(prod(num, num) → B). " +
			"∀s:(B → B). " +
			"∀σ τ:(prod(num, num) → prod(num, num)).",
		Hypotheses: []string{
			"port_map_on(V, σ)",
			"port_map_on(V, τ)",
			"injective_on(port_darts(V), κ)",
			"∀d:prod(num, num). d ∈ port_darts(V) ⇒ κ(σ(d)) = s(κ(d))",
			"∀d:prod(num, num). d ∈ port_darts(V) ⇒ κ(τ(d)) = s(κ(d))",
		},
		Conclusion: "σ = τ",
	},
		func(
			a *Argument,
			V *Expr[Set[Nat]],
			κ *Arrow[Prod[Nat, Nat], B],
			s *Arrow[B, B],
			σ, τ *Arrow[Prod[Nat, Nat], Prod[Nat, Nat]],
			σMap, τMap, oneToOne, σMatched, τMatched Fact,
		) {
			a.Do(Funext())
			d := a.FixAs[Prod[Nat, Nat]]("d")
			a.Cases(a.TermAs[Bool]("d ∈ port_darts(V)"))
			a.When(
				"on a dart both partners are darts carrying the socket s(κ(d)), which one dart alone carries",
				func(b *Argument, dart Fact) {
					b.Show(
						"so σ(d) = τ(d)",
						By(
							σMatched.At(d),
							τMatched.At(d),
							oneToOne,
							σMap,
							τMap,
							dart,
							port_map.PortMapOnDef,
							functions.InjectiveOnDef))
				})
			a.Otherwise(
				"off the darts both maps fix d",
				func(b *Argument, off Fact) {
					b.Show(
						"so σ(d) = d = τ(d)",
						By(off, σMap, τMap, port_map.PortMapOnDef))
				})
		}),
})}
