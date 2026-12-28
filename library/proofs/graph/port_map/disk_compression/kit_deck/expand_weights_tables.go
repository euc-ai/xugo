package kit_deck

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/disk_compression/disk_knit"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/disk_value"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/port_map"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/registry"
)

// DeckTableWeight — the weight of a structural configuration is the contraction of its records'
// tables, whatever labels the full records carry at the open darts: let the records f(v) at the
// vertices of V be the records of S, joined by the port map σ along reversed sockets κ that are
// one-to-one on the darts, and let a full record j lie above the record ν(j), carry at each port
// the socket below paired with a label ℓ(j, p) below m, and weigh ω(j). If the table g(r) of each
// record of S, read at labels that vanish at the ports whose socket is its own reverse, is the
// total weight of the full records above r with those labels at its other ports, then the sum,
// over the sets of full records lying one above each record of S whose sockets balance, of the
// product of their weights is the contraction on (V, σ) of the tables g(f(v)) with the label 0 at
// every open dart. A dart is open exactly when its socket is its own reverse, so setting the label
// of every full record to 0 at such ports changes neither which choices of full records balance
// (LiftSections, LiftBalance) nor their weights; the relabelled records carry 0 at the open darts,
// so the choices sum to the contraction of their fibre tables (ChoiceContraction), which are g at
// the labels a contraction reads (PortContractOpenCongruence). A choice of full records is a
// function on the vertices of V with a fixed value off V; LiftSections and ChoiceContraction hold
// for any such value, and «choices» takes the chosen full record εj. j ∈ Q, the type of full
// records naming no element.
var DeckTableWeight = deckTableWeightThm{family.Add(registry.ProofEntry{
	Name: "DeckTableWeight",
	Key:  "prop_8d5fee5e3bdcef9a",
	Build: family.Theorem(Statement{
		Binders: "∀κ:(A → num → prod(B, B)). " +
			"∀S:set(A). " +
			"∀V:set(num). " +
			"∀f:(num → A). " +
			"∀σ:(prod(num, num) → prod(num, num)). " +
			"∀Q:set(D). " +
			"∀ν:(D → A). " +
			"∀ℓ:(D → num → num). " +
			"∀ω:(D → int). " +
			"∀m:num. " +
			"∀g:(A → (num → num) → int).",
		Hypotheses: []string{
			"port_map_on(V, σ)",
			"image(f, V) = S",
			"sockets_joined(V, σ, f, κ)",
			"injective_on(port_darts(V), «socket»)",
			"finite(Q)",
			"∀j:D. ∀p:num. j ∈ Q ∧ p < 4 ⇒ ℓ(j, p) < m",
			"∀r:A. ∀y:(num → num). " +
				"    r ∈ S ∧ (∀p:num. p < 4 ∧ «loop»(r, p) ⇒ y(p) = 0) ⇒ " +
				"    g(r, y) = " +
				"    Σ_{j∈{j:D | j ∈ Q ∧ ν(j) = r ∧ (∀p:num. p < 4 ∧ ¬«loop»(r, p) ⇒ ℓ(j, p) = y(p))}} ω(j)",
		},
		Conclusion: "Σ_{T∈«full»} (Π_{j∈T} ω(j)) = " +
			"port_contract(V, σ, m, λv:num. g(f(v)), λd:prod(num, num). 0)",
		Abbrev: Abbrev{
			{Name: "socket", Text: "λd:prod(num, num). κ(f(fst(d)), snd(d))"},
			{Name: "loop", Text: "λr:A. λp:num. κ(r, p) = pair_swap(κ(r, p))"},
			{Name: "labelled", Text: "λj:D. λp:num. socket_label(κ(ν(j), p), ℓ(j, p))"},
			{Name: "full", Text: "disk_lifts(Q, ν, «labelled», S)"},
			// The entries below are read by the proof's claims only.
			{Name: "relabel", Text: "λj:D. λp:num. COND(«loop»(ν(j), p), 0, ℓ(j, p))"},
			{Name: "choices", Text: "indexed_functions(V, " +
				"    λv:num. εj:D. j ∈ Q, " +
				"    λv:num. {j:D | j ∈ Q ∧ ν(j) = f(v)})"},
			{Name: "balancing", Text: "{H:num → D | " +
				"    H ∈ «choices» ∧ disk_balanced(image(H, V), «labelled», λj:D. 1)}"},
			{Name: "agreeing", Text: "{H:num → D | " +
				"    H ∈ «choices» ∧ " +
				"    (∀d:prod(num, num). " +
				"        d ∈ port_darts(V) ⇒ «relabel»(H(fst(σ(d))), snd(σ(d))) = «relabel»(H(fst(d)), snd(d)))}"},
			{Name: "fibre table", Text: "λv:num. λy:(num → num). " +
				"    Σ_{j∈{j:D | j ∈ Q ∧ ν(j) = f(v) ∧ (∀p:num. p < 4 ⇒ «relabel»(j, p) = y(p))}} ω(j)"},
		},
	},
		func(
			a *Argument,
			κ *Arrow2[A, Nat, Prod[B, B]],
			S *Expr[Set[A]],
			V *Expr[Set[Nat]],
			f *Arrow[Nat, A],
			σ *Arrow[Prod[Nat, Nat], Prod[Nat, Nat]],
			Q *Expr[Set[D]],
			ν *Arrow[D, A],
			ℓ *Arrow2[D, Nat, Nat],
			ω *Arrow[D, Int],
			m *Expr[Nat],
			g *Arrow2[A, Fun[Nat, Nat], Int],
			portMap, onto, joined, oneToOne, finiteQ, below, tables Fact,
		) {
			χ := a.TermAs[Fun2[D, Nat, Prod[Prod[B, Nat], Prod[B, Nat]]]]("«labelled»")
			joinedAt := a.Unfolded(joined, disk_knit.SocketsJoinedDef)
			pinned := a.Have(
				"a full record carries at each port the socket below beside its label",
				"∀j:D. ∀p:num. «labelled»(j, p) = socket_label(κ(ν(j), p), ℓ(j, p))",
				Basic())
			somewhere := a.TermAs[Fun[Nat, D]]("λv:num. εj:D. j ∈ Q")
			relabel := a.TermAs[Fun2[D, Nat, Nat]]("«relabel»")
			zero := a.TermAs[Fun[Prod[Nat, Nat], Nat]]("λd:prod(num, num). 0")
			fibreTable := a.TermAs[Fun2[Nat, Fun[Nat, Nat], Int]]("«fibre table»")
			open := a.Have(
				"σ pairs the darts of V, and a dart is its own mate exactly when its socket is its own reverse",
				Statement{
					Binders:    "∀d:prod(num, num).",
					Hypotheses: []string{"d ∈ port_darts(V)"},
					Conclusion: "σ(d) ∈ port_darts(V) ∧ σ(σ(d)) = d ∧ (σ(d) = d ⇔ «loop»(f(fst(d)), snd(d)))",
				},
				Derive(func(b *Argument) {
					d := b.FixAs[Prod[Nat, Nat]]("d")
					dart := b.Assume()
					b.Show(
						"the mate carries the reversed socket, and the sockets are one-to-one",
						By(
							joinedAt.At(d),
							oneToOne,
							portMap,
							dart,
							port_map.PortMapOnDef.At(V, σ),
							functions.InjectiveOnDef.At(
								b.TermAs[Set[Prod[Nat, Nat]]]("port_darts(V)"),
								b.TermAs[Fun[Prod[Nat, Nat], Prod[B, B]]]("«socket»"))))
				}))
			balance := a.Have(
				"the records a choice puts at the vertices balance exactly "+
					"when its labels, set to 0 at the open darts, agree along σ",
				Statement{
					Binders:    "∀H:(num → D).",
					Hypotheses: []string{"H ∈ «choices»"},
					Conclusion: "disk_balanced(image(H, V), «labelled», λj:D. 1) ⇔ " +
						"(∀d:prod(num, num). " +
						"    d ∈ port_darts(V) ⇒ «relabel»(H(fst(σ(d))), snd(σ(d))) = «relabel»(H(fst(d)), snd(d)))",
				},
				Derive(func(b *Argument) {
					H := b.FixAs[Fun[Nat, D]]("H")
					chosen := b.Assume()
					lies := b.Have(
						"H puts each vertex above its record",
						"∀v:num. v ∈ V ⇒ ν(H(v)) = f(v)",
						By(chosen, indexed_functions.IndexedFunctionsCoordinate))
					labels := b.Have(
						"the chosen records balance exactly when their labels agree along σ",
						"disk_balanced(image(H, V), «labelled», λj:D. 1) ⇔ "+
							"(∀d:prod(num, num). d ∈ port_darts(V) ⇒ ℓ(H(fst(σ(d))), snd(σ(d))) = ℓ(H(fst(d)), snd(d)))",
						By(portMap, joined, oneToOne, pinned, lies, disk_knit.LiftBalance.At(κ, V, f, σ, ν, ℓ, χ, H)))
					same := b.Have(
						"along a wire the labels agree exactly when the relabelled ones "+
							"do: an open dart is its own mate, and off them no end is relabelled",
						Statement{
							Binders:    "∀d:prod(num, num).",
							Hypotheses: []string{"d ∈ port_darts(V)"},
							Conclusion: "ℓ(H(fst(σ(d))), snd(σ(d))) = ℓ(H(fst(d)), snd(d)) ⇔ " +
								"«relabel»(H(fst(σ(d))), snd(σ(d))) = «relabel»(H(fst(d)), snd(d))",
						},
						Derive(func(c *Argument) {
							d := c.FixAs[Prod[Nat, Nat]]("d")
							dart := c.Assume()
							mate := c.TermAs[Prod[Nat, Nat]]("σ(d)")
							c.Show(
								"the records at both ends lie above the records of their vertices",
								By(
									lies.At(c.TermAs[Nat]("fst(d)")),
									lies.At(c.TermAs[Nat]("fst(σ(d))")),
									open.At(d),
									open.At(mate),
									dart,
									port_map.PortDartMember.At(V, d),
									port_map.PortDartMember.At(V, mate)))
						}))
					b.Iff()
					b.Forward(
						"balanced records agree along σ, relabelled or not",
						func(c *Argument, balanced Fact) {
							agree := c.Have(
								"their labels agree along σ",
								"∀d:prod(num, num). d ∈ port_darts(V) ⇒ ℓ(H(fst(σ(d))), snd(σ(d))) = ℓ(H(fst(d)), snd(d))",
								By(labels, balanced))
							c.Show(
								"so the relabelled ones do",
								c.ForEach(func(d *Expr[Prod[Nat, Nat]]) Action {
									return By(agree.At(d), same.At(d))
								}))
						})
					b.Backward(
						"records whose relabelled labels agree along σ balance",
						func(c *Argument, relabelled Fact) {
							agree := c.Have(
								"their labels agree along σ",
								"∀d:prod(num, num). d ∈ port_darts(V) ⇒ ℓ(H(fst(σ(d))), snd(σ(d))) = ℓ(H(fst(d)), snd(d))",
								c.ForEach(func(d *Expr[Prod[Nat, Nat]]) Action {
									return By(relabelled.At(d), same.At(d))
								}))
							c.Show(
								"so they balance",
								By(labels, agree))
						})
				}))
			lifts := a.Have(
				"the sets of full records lying one above each record of S whose sockets balance",
				"«full» = "+
					"{T:set(D) | T ⊆ Q ∧ bijective_on(T, image(f, V), ν) ∧ disk_balanced(T, «labelled», λj:D. 1)}",
				onto.Rw(),
				Unfold(disk_knit.DiskLiftsDef))
			balancingAgree := a.Have(
				"the choices whose records balance are those whose relabelled labels agree along σ",
				"«balancing» = «agreeing»",
				BySets(balance))
			bounded := a.Have(
				"the relabelled labels are below m",
				"∀j:D. ∀p:num. j ∈ Q ∧ p < 4 ⇒ «relabel»(j, p) < m",
				Derive(func(b *Argument) {
					j := b.FixAs[D]("j")
					p := b.FixAs[Nat]("p")
					port := b.Assume()
					b.Show(
						"a relabelled label is 0 or the label, and the label is below m",
						ByArith(below.At(j, p), port))
				}))
			vanishing := a.Have(
				"a relabelled record above the vertex of an open dart carries 0 at its port",
				Statement{
					Binders:    "∀d:prod(num, num). ∀j:D.",
					Hypotheses: []string{"d ∈ port_open(V, σ)", "j ∈ Q", "ν(j) = f(fst(d))"},
					Conclusion: "«relabel»(j, snd(d)) = 0",
				},
				Derive(func(b *Argument) {
					d := b.FixAs[Prod[Nat, Nat]]("d")
					b.FixAs[D]("j")
					above := b.Assume()
					self := b.Have(
						"the socket at an open dart is its own reverse",
						"«loop»(ν(j), snd(d))",
						BySets(open.At(d), above, port_map.PortOpenDef.At(V, σ)))
					b.Show(
						"so the label there is set to 0",
						By(self))
				}))
			agreement := a.Have(
				"at labels that vanish at the open darts of a vertex, the fibre "+
					"table of the relabelled records is the table of its record",
				Statement{
					Binders:    "∀v:num. ∀y:(num → num).",
					Hypotheses: []string{"v ∈ V", "∀p:num. p < 4 ∧ (v, p) ∈ port_open(V, σ) ⇒ y(p) = 0"},
					Conclusion: "«fibre table»(v, y) = g(f(v), y)",
				},
				Derive(func(b *Argument) {
					v := b.FixAs[Nat]("v")
					y := b.FixAs[Fun[Nat, Nat]]("y")
					given := b.Assume()
					vanish := b.Have(
						"y vanishes at the ports of v whose socket is its own reverse, which are open darts",
						"∀p:num. p < 4 ∧ «loop»(f(v), p) ⇒ y(p) = 0",
						Derive(func(c *Argument) {
							p := c.FixAs[Nat]("p")
							port := c.Assume()
							c.Show(
								"the dart (v, p) is its own mate",
								BySets(
									open.At(c.TermAs[Prod[Nat, Nat]]("(v, p)")),
									port,
									given,
									port_map.PortOpenDef.At(V, σ),
									port_map.PortDartAt.At(V, v, p),
									pairs.Fst,
									pairs.Snd))
						}))
					fibres := b.Have(
						"the relabelled records above f(v) with labels y are the "+
							"records with those labels off the self-reversed ports",
						"{j:D | j ∈ Q ∧ ν(j) = f(v) ∧ (∀p:num. p < 4 ⇒ «relabel»(j, p) = y(p))} = "+
							"{j:D | j ∈ Q ∧ ν(j) = f(v) ∧ (∀p:num. p < 4 ∧ ¬«loop»(f(v), p) ⇒ ℓ(j, p) = y(p))}",
						BySets(vanish))
					b.Show(
						"whose total weight is the table of f(v), a record of S",
						By(
							tables.At(b.TermAs[A]("f(v)"), y),
							vanish,
							onto,
							fibres,
							given,
							set_image.FunInImage.At(f, V, v)))
				}))
			a.Show(
				"sum over the full records through the choices, relabelled",
				CalcEq(
					Leg(
						a.TermAs[Int]("Σ_{H∈«balancing»} Π_{v∈V} ω(H(v))"),
						"the sets lying one above each record of S are the images of the choices",
						By(
							lifts,
							oneToOne,
							At(disk_knit.SocketsApart, κ, V, f),
							disk_knit.LiftSections.At(
								Q,
								ν,
								V,
								f,
								somewhere,
								a.TermAs[Fun[Set[D], Bool]]("λT:set(D). disk_balanced(T, «labelled», λj:D. 1)"),
								ω))),
					Leg(
						a.TermAs[Int]("Σ_{H∈«agreeing»} Π_{v∈V} ω(H(v))"),
						"the choices that balance are those whose relabelled labels agree along σ",
						By(balancingAgree)),
					Leg(
						a.TermAs[Int]("port_contract(V, σ, m, «fibre table», λd:prod(num, num). 0)"),
						"which sum to the contraction of the fibre tables of the relabelled records",
						By(
							portMap,
							finiteQ,
							bounded,
							vanishing,
							At(disk_knit.ChoiceContraction, V, σ, Q, ν, f, relabel, ω, somewhere, m, zero))),
					FinalLeg(
						"and a contraction reads those tables where they are the records' own",
						By(
							agreement,
							At(
								disk_value.PortContractOpenCongruence,
								V,
								σ,
								m,
								fibreTable,
								a.TermAs[Fun2[Nat, Fun[Nat, Nat], Int]]("λv:num. g(f(v))"),
								zero)))))
		}),
})}
