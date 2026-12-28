package disk_window_connection

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/disk_value"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/port_map"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/registry"
)

// PinchValue — a new vertex c pinched between two consecutive stubs b(k) and b(k + 1) of a window
// (PinchWindow), its table the indicator of the labellings below 2^h that repeat port 0 at port 1
// and port 2 at port 3, keeps the boundary value over any alphabet 2^H with H ≥ h, the tables of V
// vanishing from 2^h on. A letter at the pinch from 2^h on kills both values at its stub
// (BoundaryValueDeadStub). Otherwise the pinch is c hooked onto b(k + 1) and b(k) (ThreadHook): the
// pinched contraction is that of V carrying the letter of port 0 of c onto b(k + 1) and that of port
// 3 onto b(k), which are the old letters there, and at every other open dart of V the two walks put
// the same letter (PortContractOpenLabels).
var PinchValue = pinchValueThm{family.Add(registry.ProofEntry{
	Name: "PinchValue",
	Key:  "prop_ccb288727e7f303c",
	Build: family.Theorem(Statement{
		Binders: "∀V:set(num). " +
			"∀σ:(prod(num, num) → prod(num, num)). " +
			"∀s k c:num. " +
			"∀b:(num → prod(num, num)). " +
			"∀h H:num. " +
			"∀g:(num → (num → num) → int). " +
			"∀y:(num → num).",
		Hypotheses: []string{
			"port_window(V, σ, s, b)",
			"k + 1 < s",
			"c ∉ V",
			"h ≤ H",
			"∀v:num. ∀z:(num → num). ∀p:num. v ∈ V ∧ p < 4 ∧ 2 ^ h ≤ z(p) ⇒ g(v, z) = 0",
		},
		Conclusion: "disk_boundary_value({c} ∪ V, " +
			"    «pinched map», " +
			"    s, " +
			"    «pinched walk», " +
			"    H, " +
			"    «pinched tables», " +
			"    y) = " +
			"disk_boundary_value(V, σ, s, b, H, g, y)",
		Abbrev: Abbrev{
			{Name: "pinched labels", Text: "λd:prod(num, num). " +
				"    sum({i:num | i < s ∧ «pinched walk»(i) = d}, y)"},
			{Name: "labels", Text: "λd:prod(num, num). sum({i:num | i < s ∧ b(i) = d}, y)"},
		},
	}, func(
		a *Argument,
		V *Expr[Set[Nat]],
		σ *Arrow[portDart, portDart],
		s, k, c *Expr[Nat],
		b *Arrow[Nat, portDart],
		h, H *Expr[Nat],
		g *Arrow2[Nat, Fun[Nat, Nat], Int],
		y *Arrow[Nat, Nat],
		window, pair, fresh, wider, dead Fact,
	) {
		num := func(arg *Argument, text string) *Expr[Nat] { return arg.TermAs[Nat](text) }
		pinchedSet := a.TermAs[Set[Nat]]("{c} ∪ V")
		indices := a.TermAs[Set[Nat]]("{i:num | i < s}")
		pinchedMap := a.TermAs[Fun[portDart, portDart]]("«pinched map»")
		pinchedWalk := a.TermAs[Fun[Nat, portDart]]("«pinched walk»")
		tables := a.TermAs[Fun2[Nat, Fun[Nat, Nat], Int]]("«pinched tables»")
		alphabet := a.TermAs[Nat]("2 ^ H")
		parts := a.Conjuncts(
			a.Unfolded(window, port_map.PortWindowDef),
			"σ is a port map on V",
			"its stubs are listed once each",
			"at open darts")
		mapped, listed, opened := parts[0], parts[1], parts[2]
		pinched := a.Conjuncts(
			a.Have(
				"the pinched map is a port map listing its distinct stubs among its open darts",
				"port_map_on({c} ∪ V, «pinched map») ∧ "+
					"injective_on({i:num | i < s}, «pinched walk») ∧ "+
					"port_boundary(s, «pinched walk») ⊆ port_open({c} ∪ V, «pinched map»)",
				By(
					window,
					pair,
					fresh,
					At(PinchWindow, V, σ, s, k, c, b),
					port_map.PortWindowDef.At(pinchedSet, pinchedMap, s, pinchedWalk))),
			"the pinched map is a port map",
			"its stubs are distinct",
			"and open")
		pinchedMapped, pinchedListed, pinchedOpened := pinched[0], pinched[1], pinched[2]
		walk := a.Have(
			"the pinched walk takes ports 3 and 0 of c at k and k + 1",
			"k < s ∧ «pinched walk»(k) = (c, 3) ∧ «pinched walk»(k + 1) = (c, 0)",
			ByArith(pair))
		stubsOpen := a.Have(
			"the stubs b(k) and b(k + 1) are open darts of V",
			"b(k) ∈ port_open(V, σ) ∧ b(k + 1) ∈ port_open(V, σ)",
			BySets(
				opened,
				walk,
				pair,
				set_image.FunInImage.At(b, indices, k),
				set_image.FunInImage.At(b, indices, num(a, "k + 1")),
				port_map.PortBoundaryDef.At(s, b)))
		apartStubs := a.Have(
			"the two stubs are distinct",
			"¬(b(k + 1) = b(k))",
			ByArith(listed, walk, pair, functions.InjectiveOnDef))
		live := a.Assuming(
			a.TermAs[Bool]("y(k) < 2 ^ h ∧ y(k + 1) < 2 ^ h"),
			"a letter at the pinch from 2^h on kills both values at its stub",
			Given(func(side *Argument, deadLetter Fact) {
				finite := side.Have(
					"both vertex sets are finite",
					"finite(V) ∧ finite({c} ∪ V)",
					By(mapped, pinchedMapped, port_map.PortMapOnDef))
				refuses := side.Have(
					"the table at c refuses a label from 2^h on",
					"∀w:(num → num). ∀p:num. p < 4 ∧ 2 ^ h ≤ w(p) ⇒ «pinched tables»(c, w) = 0",
					By(nat_order.NotLessThan))
				killed := side.Have(
					"a letter from 2^h on, at an index where the pinched walk is at a port of c, kills both values",
					Statement{
						Binders: "∀j p:num.",
						Hypotheses: []string{
							"j < s",
							"«pinched walk»(j) = (c, p)",
							"p < 4",
							"2 ^ h ≤ y(j)",
						},
						Conclusion: "disk_boundary_value({c} ∪ V, " +
							"    «pinched map», " +
							"    s, " +
							"    «pinched walk», " +
							"    H, " +
							"    «pinched tables», " +
							"    y) = " +
							"0 ∧ " +
							"disk_boundary_value(V, σ, s, b, H, g, y) = 0",
					},
					Derive(func(sub *Argument) {
						j := sub.FixAs[Nat]("j")
						p := sub.FixAs[Nat]("p")
						given := sub.Conjuncts(
							sub.Assume(),
							"j is a stub index",
							"where the pinched walk is at port p of c",
							"p is a port index",
							"and the letter at j is at least 2^h")
						index, atPort, isPort, large := given[0], given[1], given[2], given[3]
						atC := sub.Have(
							"the table at c refuses a label from 2^h on at port p",
							Statement{
								Binders: "∀z:(num → num).",
								Hypotheses: []string{
									"fst(«pinched walk»(j)) ∈ {c} ∪ V",
									"snd(«pinched walk»(j)) < 4",
									"2 ^ h ≤ z(snd(«pinched walk»(j)))",
								},
								Conclusion: "«pinched tables»(fst(«pinched walk»(j)), z) = 0",
							},
							Derive(func(inner *Argument) {
								z := inner.FixAs[Fun[Nat, Nat]]("z")
								read := inner.Conjuncts(
									inner.Assume(),
									"the walk at j sits at a vertex of the pinched set",
									"at a port below 4",
									"whose label is at least 2^h")[2]
								inner.Show(
									"port p of c reads it",
									ByArith(read, atPort, isPort, refuses.At(z, p), pairs.Fst.At(c, p), pairs.Snd.At(c, p)))
							}))
						sub.Show(
							"so both values vanish",
							By(
								finite,
								pinchedListed,
								pinchedOpened,
								listed,
								opened,
								index,
								large,
								atC,
								dead,
								At(disk_value.BoundaryValueDeadStub, pinchedSet, pinchedMap, s, pinchedWalk, H, h, tables, y, j),
								At(disk_value.BoundaryValueDeadStub, V, σ, s, b, H, h, g, y, j)))
					}))
				ports := side.Have(
					"3 and 0 are port indices",
					"3 < 4 ∧ 0 < 4",
					ByArith())
				side.Cases(side.TermAs[Bool]("2 ^ h ≤ y(k)"))
				side.When(
					"the letter at k is dead, where the pinched walk is at port 3 of c",
					func(sub *Argument, atK Fact) {
						sub.Show(
							"so both values vanish",
							By(atK, walk, ports, killed.At(k, num(sub, "3"))))
					})
				side.Otherwise(
					"so the letter at k + 1 is dead, where the pinched walk is at port 0 of c",
					func(sub *Argument, notK Fact) {
						atNext := sub.Have(
							"the letter at k + 1 is at least 2^h",
							"2 ^ h ≤ y(k + 1)",
							ByArith(notK, deadLetter))
						sub.Show(
							"so both values vanish",
							By(atNext, walk, pair, ports, killed.At(num(sub, "k + 1"), num(sub, "0"))))
					})
			}))
		pinchedLetters, pinchedDef := a.LetAs[Fun[portDart, Nat]]("ℓ'", "«pinched labels»")
		oldLetters, oldDef := a.LetAs[Fun[portDart, Nat]]("ℓ", "«labels»")
		lettersAtC := a.Have(
			"the pinched walk puts y(k) on port 3 of c and y(k + 1) on port 0",
			"ℓ'((c, 3)) = y(k) ∧ ℓ'((c, 0)) = y(k + 1)",
			pinchedDef.Rw(),
			By(pinchedListed, walk, pair, disk_value.PortBoundaryLabels.At(s, pinchedWalk, y)))
		bounds := a.Have(
			"so port 0 of c carries a letter below 2^h and port 3 one below 2^h and 2^H",
			"ℓ'((c, 0)) < 2 ^ h ∧ ℓ'((c, 3)) < 2 ^ H ∧ ℓ'((c, 3)) < 2 ^ h",
			ByArith(lettersAtC, live, wider, nat_order.LessEqPow.At(num(a, "2"), h, H)))
		hooked := a.Have(
			"the pinch is c hooked onto b(k + 1) and b(k): its contraction is "+
				"that of V carrying the letters of ports 0 and 3 of c onto those stubs",
			"port_contract({c} ∪ V, «pinched map», 2 ^ H, «pinched tables», ℓ') = "+
				"port_contract(V, "+
				"    σ, "+
				"    2 ^ H, "+
				"    g, "+
				"    λe:prod(num, num). COND(e = b(k + 1), ℓ'((c, 0)), COND(e = b(k), ℓ'((c, 3)), ℓ'(e))))",
			By(
				mapped,
				fresh,
				stubsOpen,
				apartStubs,
				wider,
				bounds,
				At(
					ThreadHook,
					V,
					σ,
					c,
					a.TermAs[portDart]("b(k + 1)"),
					b.Apply(k),
					h,
					H,
					g,
					pinchedLetters)))
		lettersAtStubs := a.Have(
			"the old walk puts y(k) on b(k) and y(k + 1) on b(k + 1)",
			"ℓ(b(k)) = y(k) ∧ ℓ(b(k + 1)) = y(k + 1)",
			oldDef.Rw(),
			By(listed, walk, pair, disk_value.PortBoundaryLabels.At(s, b, y)))
		agree := a.Have(
			"off the two stubs the two walks put the same letter on a dart of V",
			"∀d:prod(num, num). fst(d) ∈ V ∧ ¬(d = b(k)) ∧ ¬(d = b(k + 1)) ⇒ ℓ'(d) = ℓ(d)",
			Derive(func(e *Argument) {
				e.FixAs[portDart]("d")
				off := e.Assume()
				same := e.Have(
					"the two walks reach d at the same indices",
					"{i:num | i < s ∧ «pinched walk»(i) = d} = {i:num | i < s ∧ b(i) = d}",
					BySets(off, fresh, pairs.Fst.At(c, num(e, "3")), pairs.Fst.At(c, num(e, "0"))))
				e.Show(
					"so they sum the same letters there",
					pinchedDef.Rw(),
					oldDef.Rw(),
					By(same))
			}))
		atV := a.Have(
			"an open dart of V sits at a vertex of V",
			"∀e:prod(num, num). e ∈ port_open(V, σ) ⇒ fst(e) ∈ V",
			BySets(port_map.PortOpenDef.At(V, σ), port_map.PortDartMember))
		openLetters := a.Have(
			"at the open darts of V the hooked labels are the old letters",
			Statement{
				Binders:    "∀e:prod(num, num).",
				Hypotheses: []string{"e ∈ port_open(V, σ)"},
				Conclusion: "COND(e = b(k + 1), ℓ'((c, 0)), COND(e = b(k), ℓ'((c, 3)), ℓ'(e))) = ℓ(e)",
			},
			By(atV, agree, lettersAtC, lettersAtStubs))
		onV := a.Have(
			"so V contracts there as at its own boundary letters",
			"port_contract(V, "+
				"    σ, "+
				"    2 ^ H, "+
				"    g, "+
				"    λe:prod(num, num). COND(e = b(k + 1), ℓ'((c, 0)), COND(e = b(k), ℓ'((c, 3)), ℓ'(e)))) = "+
				"port_contract(V, σ, 2 ^ H, g, ℓ)",
			By(
				openLetters,
				disk_value.PortContractOpenLabels.At(
					V,
					σ,
					alphabet,
					g,
					a.TermAs[Fun[portDart, Nat]](
						"λe:prod(num, num). COND(e = b(k + 1), ℓ'((c, 0)), COND(e = b(k), ℓ'((c, 3)), ℓ'(e)))"),
					oldLetters)))
		a.Show(
			"the pinched value is the hooked one, which reads the old letters on V",
			By(
				hooked,
				onV,
				pinchedDef,
				oldDef,
				disk_value.DiskBoundaryValueDef.At(pinchedSet, pinchedMap, s, pinchedWalk, H, tables, y),
				disk_value.DiskBoundaryValueDef.At(V, σ, s, b, H, g, y)))
	}),
})}
