package disk_window_connection

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/disk_value"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/port_map"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/port_surgery"
	"github.com/euc-ai/xugo/library/proofs/iterate/int/int_sum"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// ThreadValue — a new vertex u threaded onto the first stub of a window and into the pair of a
// dart d that is no stub (ThreadMap) keeps the boundary value over any alphabet 2^H with H ≥ h,
// the table of u the indicator of the labellings below 2^h that repeat port 0 at port 1 and port 2
// at port 3, and the tables of V vanishing from 2^h on. A first letter from 2^h on kills both
// values at stub 0. Otherwise cut the pair of d out of σ (PortMapCutPair): u hooked onto b(0) and
// d in the cut map carries the label of its port 0 onto b(0) and that of its port 3 onto d
// (ThreadHook). Where d is open, the threaded map is that hooked map, port 3 carries the label 0
// and d the letter 0 of no stub. Where d is paired, the threaded map sews port 3 to the mate of d
// in the hooked map, and σ sews d to its mate in the cut map, so both values sum, over the label k
// of the sewn pair (PortContractPairSewing), the cut contraction with k on d and its mate, whose
// terms from 2^h on vanish at d (PortContractOpenVanishing).
var ThreadValue = threadValueThm{family.Add(registry.ProofEntry{
	Name: "ThreadValue",
	Key:  "prop_94915ad39a08ea72",
	Reading: "The dart d threaded into may be any dart of the window that is no stub: the window " +
		"need not be a disk here, and d need not lie in a part that the port map keeps to itself.",
	Build: family.Theorem(Statement{
		Binders: "∀V:set(num). " +
			"∀σ:(prod(num, num) → prod(num, num)). " +
			"∀s u:num. " +
			"∀b:(num → prod(num, num)). " +
			"∀d:prod(num, num). " +
			"∀h H:num. " +
			"∀f:(num → (num → num) → int). " +
			"∀y:(num → num).",
		Hypotheses: []string{
			"port_window(V, σ, s, b)",
			"0 < s",
			"u ∉ V",
			"d ∈ port_darts(V)",
			"d ∉ port_boundary(s, b)",
			"h ≤ H",
			"∀v:num. ∀z:(num → num). ∀p:num. v ∈ V ∧ p < 4 ∧ 2 ^ h ≤ z(p) ⇒ f(v, z) = 0",
		},
		Conclusion: "disk_boundary_value({u} ∪ V, " +
			"    «threaded map», " +
			"    s, " +
			"    «threaded walk», " +
			"    H, " +
			"    «threaded tables», " +
			"    y) = " +
			"disk_boundary_value(V, σ, s, b, H, f, y)",
		Abbrev: Abbrev{
			{Name: "threaded map", Text: "λe:prod(num, num). " +
				"    COND(e = (u, 1), " +
				"        b(0), " +
				"        COND(e = b(0), " +
				"            (u, 1), " +
				"            COND(e = (u, 2), " +
				"                d, " +
				"                COND(e = d, " +
				"                    (u, 2), " +
				"                    COND(e = (u, 3), " +
				"                        COND(σ(d) = d, (u, 3), σ(d)), " +
				"                        COND(e = σ(d) ∧ ¬(σ(d) = d), (u, 3), σ(e)))))))"},
			{Name: "threaded tables", Text: "λv:num. λz:(num → num). " +
				"    COND(v = u, " +
				"        COND((∀p:num. p < 4 ⇒ z(p) < 2 ^ h) ∧ z(0) = z(1) ∧ z(2) = z(3), " +
				"            int_of_num(1), " +
				"            int_of_num(0)), " +
				"        f(v, z))"},
			{Name: "labels", Text: "λe:prod(num, num). sum({i:num | i < s ∧ b(i) = e}, y)"},
			{Name: "threaded labels", Text: "λe:prod(num, num). " +
				"    sum({i:num | i < s ∧ «threaded walk»(i) = e}, y)"},
			{Name: "cut map", Text: "λe:prod(num, num). COND(e = d ∨ e = σ(d), e, σ(e))"},
			{Name: "wired map", Text: "λe:prod(num, num). " +
				"    COND(e = (u, 1), b(0), COND(e = b(0), (u, 1), COND(fst(e) ∈ {u}, e, «cut map»(e))))"},
			{Name: "hooked map", Text: "λe:prod(num, num). " +
				"    COND(e = (u, 2), d, COND(e = d, (u, 2), «wired map»(e)))"},
			{Name: "cut thread", Text: "λe:prod(num, num). COND(e = (u, 3) ∨ e = σ(d), e, «threaded map»(e))"},
		},
	}, func(
		a *Argument,
		V *Expr[Set[Nat]],
		σ *Arrow[portDart, portDart],
		s, u *Expr[Nat],
		b *Arrow[Nat, portDart],
		d *Expr[portDart],
		h, H *Expr[Nat],
		f *Arrow2[Nat, Fun[Nat, Nat], Int],
		y *Arrow[Nat, Nat],
		window, positive, fresh, dart, noStub, wider, dead Fact,
	) {
		num := func(sub *Argument, text string) *Expr[Nat] { return sub.TermAs[Nat](text) }
		zero := num(a, "0")
		three := num(a, "3")
		united := a.TermAs[Set[Nat]]("{u} ∪ V")
		first := a.TermAs[portDart]("b(0)")
		mate := a.TermAs[portDart]("σ(d)")
		port3 := a.TermAs[portDart]("(u, 3)")
		threadedMap := a.TermAs[Fun[portDart, portDart]]("«threaded map»")
		threadedWalk := a.TermAs[Fun[Nat, portDart]]("«threaded walk»")
		tables := a.TermAs[Fun2[Nat, Fun[Nat, Nat], Int]]("«threaded tables»")
		cutMap := a.TermAs[Fun[portDart, portDart]]("«cut map»")
		alphabet := a.TermAs[Nat]("2 ^ H")
		parts := a.Conjuncts(
			a.Unfolded(window, port_map.PortWindowDef),
			"σ is a port map on V",
			"its stubs are listed once each",
			"at open darts")
		mapped, listed, opened := parts[0], parts[1], parts[2]
		// The stubs, the pair of d and the ports of u.
		stubs := a.Have(
			"the stubs are darts of V that σ leaves open, and none is d",
			Statement{
				Binders:    "∀i:num.",
				Hypotheses: []string{"i < s"},
				Conclusion: "fst(b(i)) ∈ V ∧ snd(b(i)) < 4 ∧ σ(b(i)) = b(i) ∧ b(i) ∈ port_open(V, σ) ∧ b(i) ≠ d",
			},
			Derive(func(c *Argument) {
				i := c.FixAs[Nat]("i")
				index := c.Assume()
				c.Show(
					"an open stub is a dart of V that σ fixes, and d is no stub",
					BySets(
						index,
						opened,
						noStub,
						port_map.PortBoundaryOpenStub.At(V, σ, s, i, b),
						port_map.PortBoundaryMember.At(s, b, b.Apply(i)),
						port_map.PortBoundaryMember.At(s, b, d)))
			}))
		firstStub := a.Have(
			"so the first stub is a dart of V other than d that σ leaves open",
			"fst(b(0)) ∈ V ∧ snd(b(0)) < 4 ∧ σ(b(0)) = b(0) ∧ b(0) ∈ port_open(V, σ) ∧ b(0) ≠ d",
			By(positive, stubs.At(zero)))
		laws := a.Have(
			"V is finite, and σ fixes the non-darts of V and pairs its darts",
			"finite(V) ∧ "+
				"(∀e:prod(num, num). e ∉ port_darts(V) ⇒ σ(e) = e) ∧ "+
				"(∀e:prod(num, num). e ∈ port_darts(V) ⇒ σ(e) ∈ port_darts(V) ∧ σ(σ(e)) = e)",
			By(mapped, port_map.PortMapOnDef))
		pair := a.Have(
			"d and its mate are darts of V, and σ pairs them",
			"d ∈ port_darts(V) ∧ σ(d) ∈ port_darts(V) ∧ σ(σ(d)) = d ∧ fst(d) ∈ V ∧ snd(d) < 4",
			By(dart, laws, port_map.PortDartMember.At(V, d)))
		apart := a.Have(
			"the first stub, its own mate, is neither d nor the mate of d, and none of the three sits at u",
			"¬(b(0) = d) ∧ ¬(b(0) = σ(d)) ∧ ¬(fst(b(0)) = u) ∧ ¬(fst(d) = u) ∧ ¬(fst(σ(d)) = u)",
			By(Normalized, fresh, firstStub, pair, port_map.PortDartMember.At(V, mate)))
		portsApart := a.Have(
			"the ports of u are distinct",
			"¬((u, 1) = (u, 2)) ∧ ¬((u, 1) = (u, 3)) ∧ ¬((u, 2) = (u, 3)) ∧ ¬((u, 0) = (u, 3))",
			By(pairs.PairEq))
		// The threaded walk and the letters the two walks put on the darts.
		offU := a.Have(
			"no stub is a port of u, which lies off V",
			"∀i j:num. i < s ⇒ ¬(b(i) = (u, j))",
			By(fresh, stubs, pairs.Fst))
		oneToOne := a.Have(
			"b takes distinct values at distinct stub indices",
			"∀i j:num. i < s ∧ j < s ∧ b(i) = b(j) ⇒ i = j",
			By(listed, functions.InjectiveOnDef))
		separate := a.Have(
			"so does the threaded walk, port 0 of u in the place of b(0)",
			"∀i j:num. i < s ∧ j < s ∧ «threaded walk»(i) = «threaded walk»(j) ⇒ i = j",
			By(offU, oneToOne))
		walkListed := a.Have(
			"so the threaded walk is one-to-one",
			"injective_on({i:num | i < s}, «threaded walk»)",
			By(separate, functions.InjectiveOnDef))
		newLetters, newDef := a.LetAs[Fun[portDart, Nat]]("ℓ'", "«threaded labels»")
		oldLetters, oldDef := a.LetAs[Fun[portDart, Nat]]("ℓ", "«labels»")
		atPort0 := a.Have(
			"the threaded walk puts y(0) on port 0 of u",
			"ℓ'((u, 0)) = y(0)",
			newDef.Rw(),
			By(walkListed, positive, disk_value.PortBoundaryLabels.At(s, threadedWalk, y)))
		atStub := a.Have(
			"the old walk puts it on b(0)",
			"ℓ(b(0)) = y(0)",
			oldDef.Rw(),
			By(listed, positive, disk_value.PortBoundaryLabels.At(s, b, y)))
		agree := a.Have(
			"off b(0) the two walks put the same letter on a dart of V",
			"∀e:prod(num, num). fst(e) ∈ V ∧ ¬(e = b(0)) ⇒ ℓ'(e) = ℓ(e)",
			Derive(func(c *Argument) {
				c.FixAs[portDart]("e")
				off := c.Assume()
				same := c.Have(
					"the two walks reach e at the same indices",
					"{i:num | i < s ∧ «threaded walk»(i) = e} = {i:num | i < s ∧ b(i) = e}",
					BySets(off, fresh, pairs.Fst.At(u, num(c, "0"))))
				c.Show(
					"so they sum the same letters there",
					newDef.Rw(),
					oldDef.Rw(),
					By(same))
			}))
		missed := a.Have(
			"the threaded walk never visits port 3 of u",
			"∀i:num. i < s ⇒ ¬(«threaded walk»(i) = (u, 3))",
			By(offU, portsApart))
		offWalk := a.Have(
			"so port 3 is off its boundary",
			"(u, 3) ∉ port_boundary(s, «threaded walk»)",
			By(missed, port_map.PortBoundaryMember.At(s, threadedWalk, port3)))
		atPort3 := a.Have(
			"and carries the label 0",
			"ℓ'((u, 3)) = 0",
			newDef.Rw(),
			By(offWalk, walkListed, disk_value.PortBoundaryLabels.At(s, threadedWalk, y)))
		// The threaded map, and σ with the pair of d cut out.
		firstOpen := a.Have(
			"the first stub is open",
			"b(0) ∈ port_open(V, σ)",
			By(firstStub))
		firstApart := a.Have(
			"and is not d",
			"b(0) ≠ d",
			By(firstStub))
		threaded := threadMapClauses(a, V, σ, u, d, first, mapped, fresh, dart, firstOpen, firstApart)
		cutPair := a.Have(
			"σ with the pair of d cut out is a port map in which "+
				"d and its mate are open, and sewing them again gives σ",
			"port_map_on(V, «cut map») ∧ "+
				"d ∈ port_open(V, «cut map») ∧ "+
				"σ(d) ∈ port_open(V, «cut map») ∧ "+
				"(λe:prod(num, num). COND(e = d, σ(d), COND(e = σ(d), d, «cut map»(e)))) = σ",
			By(mapped, pair, At(port_surgery.PortMapCutPair, V, σ, d)))
		live := a.Assuming(
			a.TermAs[Bool]("y(0) < 2 ^ h"),
			"a first letter from 2^h on kills both values at stub 0",
			Given(func(side *Argument, deadLetter Fact) {
				atLeast := side.Have(
					"the first letter is at least 2^h",
					"2 ^ h ≤ y(0)",
					ByArith(deadLetter))
				oldDead := side.Have(
					"so the old value vanishes, the table at the vertex of b(0) refusing it",
					"disk_boundary_value(V, σ, s, b, H, f, y) = 0",
					By(
						laws,
						listed,
						opened,
						positive,
						atLeast,
						dead,
						At(disk_value.BoundaryValueDeadStub, V, σ, s, b, H, h, f, y, zero)))
				finite := side.Have(
					"the threaded vertex set is finite",
					"finite({u} ∪ V)",
					By(threaded.mapped, port_map.PortMapOnDef.At(united, threadedMap)))
				port0Dart := side.Have(
					"port 0 of u is a dart of it",
					"(u, 0) ∈ port_darts({u} ∪ V)",
					ByArith(port_map.PortDartAt.At(united, u, num(side, "0")), set_basic.InSing, set_basic.InUnion))
				port0Open := side.Have(
					"which the threaded map leaves open",
					"(u, 0) ∈ port_open({u} ∪ V, «threaded map»)",
					BySets(port0Dart, threaded.port0, port_map.PortOpenDef.At(united, threadedMap)))
				refuses := side.Have(
					"the table at u refuses a label from 2^h on",
					"∀w:(num → num). ∀p:num. p < 4 ∧ 2 ^ h ≤ w(p) ⇒ «threaded tables»(u, w) = 0",
					By(nat_order.NotLessThan))
				portRefuses := side.Have(
					"so it refuses the first letter at port 0",
					"∀w:(num → num). w(snd((u, 0))) = ℓ'((u, 0)) ⇒ «threaded tables»(fst((u, 0)), w) = 0",
					Derive(func(sub *Argument) {
						w := sub.FixAs[Fun[Nat, Nat]]("w")
						read := sub.Assume()
						sub.Show(
							"port 0 of u reads y(0)",
							ByArith(
								read,
								atPort0,
								atLeast,
								refuses.At(w, num(sub, "0")),
								pairs.Fst.At(u, num(sub, "0")),
								pairs.Snd.At(u, num(sub, "0"))))
					}))
				newDead := side.Have(
					"and the threaded contraction vanishes at its open port 0",
					"port_contract({u} ∪ V, «threaded map», 2 ^ H, «threaded tables», ℓ') = 0",
					By(
						finite,
						port0Open,
						portRefuses,
						At(
							disk_value.PortContractOpenVanishing,
							united,
							threadedMap,
							alphabet,
							tables,
							newLetters,
							side.TermAs[portDart]("(u, 0)"))))
				side.Show(
					"so both values vanish",
					By(
						oldDead,
						newDead,
						newDef,
						disk_value.DiskBoundaryValueDef.At(united, threadedMap, s, threadedWalk, H, tables, y)))
			}))
		// u hooked onto b(0) and d in the cut map.
		stubFixed := a.Have(
			"the first stub is a dart of V that the cut map fixes",
			"b(0) ∈ port_darts(V) ∧ «cut map»(b(0)) = b(0)",
			By(apart, firstStub, port_map.PortDartMember.At(V, first)))
		stubOpen := a.Have(
			"so it is open in the cut map",
			"b(0) ∈ port_open(V, «cut map»)",
			BySets(stubFixed, port_map.PortOpenDef.At(V, cutMap)))
		hooked := a.Have(
			"u hooked onto b(0) and d in the cut map carries the "+
				"label of port 0 onto b(0) and that of port 3 onto d",
			Statement{
				Binders: "∀x:(prod(num, num) → num).",
				Hypotheses: []string{
					"x((u, 0)) < 2 ^ h",
					"x((u, 3)) < 2 ^ H",
				},
				Conclusion: "port_contract({u} ∪ V, «hooked map», 2 ^ H, «threaded tables», x) = " +
					"COND(x((u, 3)) < 2 ^ h, " +
					"    port_contract(V, " +
					"        «cut map», " +
					"        2 ^ H, " +
					"        f, " +
					"        λe:prod(num, num). COND(e = b(0), x((u, 0)), COND(e = d, x((u, 3)), x(e)))), " +
					"    0)",
			},
			Derive(func(sub *Argument) {
				x := sub.FixAs[Fun[portDart, Nat]]("x")
				bounds := sub.Assume()
				sub.Show(
					"b(0) and d are distinct open darts of the cut map",
					By(
						bounds,
						cutPair,
						fresh,
						stubOpen,
						apart,
						wider,
						At(ThreadHook, V, cutMap, u, first, d, h, H, f, x)))
			}))
		uFixed := a.Have(
			"σ fixes every dart at u, which lies off V",
			"∀e:prod(num, num). fst(e) ∈ {u} ⇒ σ(e) = e",
			By(fresh, laws, port_map.PortDartMember, set_basic.InSing))
		uPorts := a.Have(
			"the ports of u sit at u and are none of b(0), d and its mate",
			"∀i:num. fst((u, i)) ∈ {u} ∧ ¬((u, i) = b(0)) ∧ ¬((u, i) = d) ∧ ¬((u, i) = σ(d))",
			By(apart, pairs.Fst, set_basic.InSing))
		offVertex := a.Have(
			"while b(0), d and its mate do not sit at u",
			"¬(fst(b(0)) ∈ {u}) ∧ ¬(fst(d) ∈ {u}) ∧ ¬(fst(σ(d)) ∈ {u})",
			BySets(apart))
		hookedAt := a.Have(
			"the hooked map sews port 1 of u to b(0) and port 2 to d, and leaves port 3 open",
			"«hooked map»((u, 1)) = b(0) ∧ "+
				"«hooked map»(b(0)) = (u, 1) ∧ "+
				"«hooked map»((u, 2)) = d ∧ "+
				"«hooked map»(d) = (u, 2) ∧ "+
				"«hooked map»((u, 3)) = (u, 3)",
			By(uPorts.At(num(a, "1")), uPorts.At(num(a, "2")), uPorts.At(three), portsApart, apart))
		hookedElsewhere := a.Have(
			"away from those four it is the identity at u beside the cut map",
			Statement{
				Binders: "∀e:prod(num, num).",
				Hypotheses: []string{
					"¬(e = (u, 1))",
					"¬(e = b(0))",
					"¬(e = (u, 2))",
					"¬(e = d)",
				},
				Conclusion: "«hooked map»(e) = COND(fst(e) ∈ {u}, e, «cut map»(e))",
			},
			Derive(func(sub *Argument) {
				sub.FixAs[portDart]("e")
				away := sub.Assume()
				sub.Show(
					"the four tests of the hooked map fail at e",
					By(away))
			}))
		a.Cases(a.TermAs[Bool]("σ(d) = d"))
		a.When(
			"d is open: port 3 of u stays open with the label 0, and nothing is cut",
			func(c *Argument, isOpen Fact) {
				same := c.Have(
					"the threaded map is the hooked map",
					"«threaded map» = «hooked map»",
					Funext(),
					Derive(func(sub *Argument) {
						e := sub.FixAs[portDart]("e")
						sub.Cases(sub.TermAs[Bool]("e = (u, 1) ∨ e = b(0) ∨ e = (u, 2) ∨ e = d ∨ e = (u, 3)"))
						sub.When(
							"at a sewn dart, or at port 3 of u, both maps read the same dart",
							func(g *Argument, isSewn Fact) {
								g.Show(
									"the values of the two maps there",
									By(
										isSewn,
										isOpen,
										threaded.port1,
										threaded.atOpen,
										threaded.port2,
										threaded.atDart,
										threaded.port3Open,
										hookedAt))
							})
						sub.Otherwise(
							"elsewhere both are σ, which fixes the darts at u",
							func(g *Argument, notSewn Fact) {
								g.Show(
									"the threaded map is σ there, and so is the cut map",
									By(notSewn, isOpen, threaded.elsewhere.At(e), hookedElsewhere.At(e), uFixed.At(e)))
							})
					}))
				uncut := c.Have(
					"and the cut map is σ",
					"«cut map» = σ",
					Funext(),
					By(isOpen))
				atD := c.Have(
					"d is no stub, so the old walk puts 0 on it",
					"ℓ(d) = 0",
					oldDef.Rw(),
					By(noStub, listed, disk_value.PortBoundaryLabels.At(s, b, y)))
				bounds := c.Have(
					"the threaded labels at ports 0 and 3 of u lie below 2^h",
					"ℓ'((u, 0)) < 2 ^ h ∧ ℓ'((u, 3)) < 2 ^ H ∧ ℓ'((u, 3)) < 2 ^ h",
					ByArith(atPort0, atPort3, live))
				hookedValue := c.Have(
					"so the hooked contraction is that of V with those two labels on b(0) and d",
					"port_contract({u} ∪ V, «hooked map», 2 ^ H, «threaded tables», ℓ') = "+
						"port_contract(V, "+
						"    «cut map», "+
						"    2 ^ H, "+
						"    f, "+
						"    λe:prod(num, num). COND(e = b(0), ℓ'((u, 0)), COND(e = d, ℓ'((u, 3)), ℓ'(e))))",
					By(bounds, hooked.At(newLetters)))
				atV := c.Have(
					"an open dart of V sits at a vertex of V",
					"∀e:prod(num, num). e ∈ port_open(V, σ) ⇒ fst(e) ∈ V",
					BySets(port_map.PortOpenDef.At(V, σ), port_map.PortDartMember))
				openLetters := c.Have(
					"at the open darts of V those labels are the old letters",
					Statement{
						Binders:    "∀e:prod(num, num).",
						Hypotheses: []string{"e ∈ port_open(V, σ)"},
						Conclusion: "COND(e = b(0), ℓ'((u, 0)), COND(e = d, ℓ'((u, 3)), ℓ'(e))) = ℓ(e)",
					},
					By(atV, agree, atPort0, atStub, atPort3, atD))
				onV := c.Have(
					"so V contracts there as at its own boundary letters",
					"port_contract(V, "+
						"    σ, "+
						"    2 ^ H, "+
						"    f, "+
						"    λe:prod(num, num). COND(e = b(0), ℓ'((u, 0)), COND(e = d, ℓ'((u, 3)), ℓ'(e)))) = "+
						"port_contract(V, σ, 2 ^ H, f, ℓ)",
					By(
						openLetters,
						disk_value.PortContractOpenLabels.At(
							V,
							σ,
							alphabet,
							f,
							c.TermAs[Fun[portDart, Nat]](
								"λe:prod(num, num). COND(e = b(0), ℓ'((u, 0)), COND(e = d, ℓ'((u, 3)), ℓ'(e)))"),
							oldLetters)))
				c.Show(
					"the threaded value is the hooked one, which reads the old letters on V",
					By(
						same,
						uncut,
						hookedValue,
						onV,
						oldDef,
						newDef,
						disk_value.DiskBoundaryValueDef.At(united, threadedMap, s, threadedWalk, H, tables, y),
						disk_value.DiskBoundaryValueDef.At(V, σ, s, b, H, f, y)))
			})
		a.Otherwise(
			"d is paired: the pair of port 3 is cut out of the threaded map, the pair of d out of σ",
			func(c *Argument, isPaired Fact) {
				cutThread := c.TermAs[Fun[portDart, portDart]]("«cut thread»")
				third := c.Have(
					"the threaded map sends port 3 of u, a dart of the threaded set, to the mate of d",
					"«threaded map»((u, 3)) = σ(d) ∧ (u, 3) ∈ port_darts({u} ∪ V)",
					ByArith(
						threaded.port3Sewn,
						isPaired,
						port_map.PortDartAt.At(united, u, three),
						set_basic.InSing,
						set_basic.InUnion))
				cut := c.Have(
					"cutting that pair out leaves a port map with both "+
						"darts open, and sewing them again gives the threaded map",
					"port_map_on({u} ∪ V, «cut thread») ∧ "+
						"(u, 3) ∈ port_open({u} ∪ V, «cut thread») ∧ "+
						"σ(d) ∈ port_open({u} ∪ V, «cut thread») ∧ "+
						"(λe:prod(num, num). COND(e = (u, 3), σ(d), COND(e = σ(d), (u, 3), «cut thread»(e)))) = "+
						"«threaded map»",
					By(threaded.mapped, third, At(port_surgery.PortMapCutPair, united, threadedMap, port3)))
				thirdApart := c.Have(
					"port 3 of u is not the mate of d",
					"(u, 3) ≠ σ(d)",
					By(uPorts.At(three)))
				sewing := c.Have(
					"so the threaded contraction sums the cut ones over the label k of that pair",
					"port_contract({u} ∪ V, «threaded map», 2 ^ H, «threaded tables», ℓ') = "+
						"Σ_{k<2 ^ H} port_contract({u} ∪ V, «cut thread», 2 ^ H, «threaded tables», λe:prod(num, num). COND(e ∈ {(u, 3), σ(d)}, k, ℓ'(e)))",
					By(
						cut,
						thirdApart,
						At(
							disk_value.PortContractPairSewing, united, cutThread, port3, mate, alphabet, tables, newLetters)))
				mateFixed := c.Have(
					"the hooked map fixes the mate of d, which the cut map does",
					"«hooked map»(σ(d)) = σ(d)",
					By(hookedElsewhere.At(mate), isPaired, uPorts, apart, offVertex))
				cutIsHooked := c.Have(
					"the threaded map with that pair cut is the hooked map",
					"«cut thread» = «hooked map»",
					Funext(),
					Derive(func(sub *Argument) {
						e := sub.FixAs[portDart]("e")
						sub.Cases(
							sub.TermAs[Bool]("e = (u, 1) ∨ e = b(0) ∨ e = (u, 2) ∨ e = d ∨ e = (u, 3) ∨ e = σ(d)"))
						sub.When(
							"at a sewn dart both maps read its mate, and both fix port 3 of u and the mate of d",
							func(g *Argument, isSewn Fact) {
								g.Show(
									"the values of the two maps at the six darts, which are distinct",
									By(
										isSewn,
										isPaired,
										threaded.port1,
										threaded.atOpen,
										threaded.port2,
										threaded.atDart,
										hookedAt,
										mateFixed,
										portsApart,
										uPorts,
										apart))
							})
						sub.Otherwise(
							"elsewhere both are σ, which fixes the darts at u",
							func(g *Argument, notSewn Fact) {
								g.Show(
									"the threaded map is σ there, and so is the cut map",
									By(notSewn, threaded.elsewhere.At(e), hookedElsewhere.At(e), uFixed.At(e)))
							})
					}))
				onPair := c.Have(
					"of ports 0 and 3 of u only port 3 lies on the cut pair",
					"¬((u, 0) ∈ {(u, 3), σ(d)}) ∧ (u, 3) ∈ {(u, 3), σ(d)}",
					BySets(portsApart, uPorts.At(zero)))
				atCutV := c.Have(
					"an open dart of the cut map sits at a vertex of V",
					"∀e:prod(num, num). e ∈ port_open(V, «cut map») ⇒ fst(e) ∈ V",
					BySets(port_map.PortOpenDef.At(V, cutMap), port_map.PortDartMember))
				term := c.Have(
					"each hooked contraction is the cut one of V with "+
						"k on the pair of d where k < 2^h, and 0 elsewhere",
					Statement{
						Binders:    "∀k:num.",
						Hypotheses: []string{"k < 2 ^ H"},
						Conclusion: "port_contract({u} ∪ V, " +
							"    «hooked map», " +
							"    2 ^ H, " +
							"    «threaded tables», " +
							"    λe:prod(num, num). COND(e ∈ {(u, 3), σ(d)}, k, ℓ'(e))) = " +
							"COND(k < 2 ^ h, " +
							"    port_contract(V, «cut map», 2 ^ H, f, λe:prod(num, num). COND(e ∈ {d, σ(d)}, k, ℓ(e))), " +
							"    0)",
					},
					Derive(func(sub *Argument) {
						sub.FixAs[Nat]("k")
						small := sub.Assume()
						atPorts := sub.Have(
							"the pair labels read y(0) at port 0 of u and k at port 3",
							"COND((u, 0) ∈ {(u, 3), σ(d)}, k, ℓ'((u, 0))) = y(0) ∧ "+
								"COND((u, 3) ∈ {(u, 3), σ(d)}, k, ℓ'((u, 3))) = k",
							By(onPair, atPort0))
						bounds := sub.Have(
							"so they meet the bounds of the hook",
							"COND((u, 0) ∈ {(u, 3), σ(d)}, k, ℓ'((u, 0))) < 2 ^ h ∧ "+
								"COND((u, 3) ∈ {(u, 3), σ(d)}, k, ℓ'((u, 3))) < 2 ^ H",
							By(Normalized, atPorts, live, small))
						hookedValue := sub.Have(
							"and the hook carries y(0) onto b(0) and k onto d, where k < 2^h",
							"port_contract({u} ∪ V, "+
								"    «hooked map», "+
								"    2 ^ H, "+
								"    «threaded tables», "+
								"    λe:prod(num, num). COND(e ∈ {(u, 3), σ(d)}, k, ℓ'(e))) = "+
								"COND(k < 2 ^ h, "+
								"    port_contract(V, "+
								"        «cut map», "+
								"        2 ^ H, "+
								"        f, "+
								"        λe:prod(num, num). "+
								"            COND(e = b(0), y(0), COND(e = d, k, COND(e ∈ {(u, 3), σ(d)}, k, ℓ'(e))))), "+
								"    0)",
							By(
								bounds,
								atPorts,
								hooked.At(
									sub.TermAs[Fun[portDart, Nat]]("λe:prod(num, num). COND(e ∈ {(u, 3), σ(d)}, k, ℓ'(e))"))))
						openLetters := sub.Have(
							"at the open darts of the cut map those labels put "+
								"k on the pair of d and the old letters elsewhere",
							Statement{
								Binders:    "∀e:prod(num, num).",
								Hypotheses: []string{"e ∈ port_open(V, «cut map»)"},
								Conclusion: "COND(e = b(0), y(0), COND(e = d, k, COND(e ∈ {(u, 3), σ(d)}, k, ℓ'(e)))) = " +
									"COND(e ∈ {d, σ(d)}, k, ℓ(e))",
							},
							Derive(func(g *Argument) {
								e := g.FixAs[portDart]("e")
								open := g.Assume()
								atV := g.Have(
									"e sits at a vertex of V, so it is not port 3 of u",
									"fst(e) ∈ V ∧ ¬(e = (u, 3))",
									By(open, atCutV.At(e), fresh, pairs.Fst.At(u, num(g, "3"))))
								g.Cases(g.TermAs[Bool]("e = d ∨ e = σ(d)"))
								g.When(
									"on the pair of d both read k",
									func(m *Argument, onCut Fact) {
										m.Show(
											"b(0) is not on that pair",
											BySets(onCut, apart))
									})
								g.Otherwise(
									"off it both read the old letter",
									func(m *Argument, offCut Fact) {
										m.Show(
											"y(0) at b(0), and elsewhere the letter both walks put there",
											BySets(offCut, atV, agree.At(e), atStub))
									})
							}))
						onV := sub.Have(
							"so V contracts there as with k on the pair of d",
							"port_contract(V, "+
								"    «cut map», "+
								"    2 ^ H, "+
								"    f, "+
								"    λe:prod(num, num). "+
								"        COND(e = b(0), y(0), COND(e = d, k, COND(e ∈ {(u, 3), σ(d)}, k, ℓ'(e))))) = "+
								"port_contract(V, «cut map», 2 ^ H, f, λe:prod(num, num). COND(e ∈ {d, σ(d)}, k, ℓ(e)))",
							By(
								openLetters,
								disk_value.PortContractOpenLabels.At(
									V,
									cutMap,
									alphabet,
									f,
									sub.TermAs[Fun[portDart, Nat]](
										"λe:prod(num, num). COND(e = b(0), y(0), COND(e = d, k, COND(e ∈ {(u, 3), σ(d)}, k, ℓ'(e))))"),
									sub.TermAs[Fun[portDart, Nat]]("λe:prod(num, num). COND(e ∈ {d, σ(d)}, k, ℓ(e))"))))
						sub.Show(
							"the hooked contraction, read on V",
							By(hookedValue, onV))
					}))
				pairApart := c.Have(
					"d is not its own mate",
					"d ≠ σ(d)",
					By(isPaired))
				old := c.Have(
					"the old contraction sums the cut ones over the label k of the pair of d",
					"port_contract(V, σ, 2 ^ H, f, ℓ) = "+
						"Σ_{k<2 ^ H} port_contract(V, «cut map», 2 ^ H, f, λe:prod(num, num). COND(e ∈ {d, σ(d)}, k, ℓ(e)))",
					By(
						cutPair,
						pairApart,
						At(disk_value.PortContractPairSewing, V, cutMap, d, mate, alphabet, f, oldLetters)))
				vanish := c.Have(
					"a cut contraction with a label from 2^h on at its open dart d vanishes",
					Statement{
						Binders:    "∀k:num.",
						Hypotheses: []string{"¬(k < 2 ^ h)"},
						Conclusion: "port_contract(V, " +
							"    «cut map», " +
							"    2 ^ H, " +
							"    f, " +
							"    λe:prod(num, num). COND(e ∈ {d, σ(d)}, k, ℓ(e))) = " +
							"0",
					},
					Derive(func(sub *Argument) {
						sub.FixAs[Nat]("k")
						big := sub.Assume()
						onD := sub.Have(
							"d carries the label k",
							"COND(d ∈ {d, σ(d)}, k, ℓ(d)) = k",
							BySets())
						atLeast := sub.Have(
							"which is at least 2^h",
							"2 ^ h ≤ k",
							ByArith(big))
						refuses := sub.Have(
							"so the table at the vertex of d refuses it at its port",
							"∀w:(num → num). w(snd(d)) = COND(d ∈ {d, σ(d)}, k, ℓ(d)) ⇒ f(fst(d), w) = 0",
							Derive(func(g *Argument) {
								w := g.FixAs[Fun[Nat, Nat]]("w")
								read := g.Assume()
								g.Show(
									"f vanishes from 2^h on",
									By(
										Normalized,
										read,
										onD,
										atLeast,
										pair,
										dead.At(g.TermAs[Nat]("fst(d)"), w, g.TermAs[Nat]("snd(d)"))))
							}))
						sub.Show(
							"and the contraction vanishes",
							By(
								laws,
								cutPair,
								refuses,
								At(
									disk_value.PortContractOpenVanishing,
									V,
									cutMap,
									alphabet,
									f,
									sub.TermAs[Fun[portDart, Nat]]("λe:prod(num, num). COND(e ∈ {d, σ(d)}, k, ℓ(e))"),
									d)))
					}))
				pointwise := c.Have(
					"so each term of the threaded sum is the term of the old one",
					Statement{
						Binders:    "∀k:num.",
						Hypotheses: []string{"k < 2 ^ H"},
						Conclusion: "port_contract({u} ∪ V, " +
							"    «cut thread», " +
							"    2 ^ H, " +
							"    «threaded tables», " +
							"    λe:prod(num, num). COND(e ∈ {(u, 3), σ(d)}, k, ℓ'(e))) = " +
							"port_contract(V, «cut map», 2 ^ H, f, λe:prod(num, num). COND(e ∈ {d, σ(d)}, k, ℓ(e)))",
					},
					Derive(func(sub *Argument) {
						k := sub.FixAs[Nat]("k")
						small := sub.Assume()
						sub.Show(
							"below 2^h the hook passes k, and from 2^h on both terms vanish",
							By(small, cutIsHooked, term.At(k), vanish.At(k)))
					}))
				c.Show(
					"and the two values are the same sum",
					By(
						sewing,
						pointwise,
						old,
						oldDef,
						newDef,
						int_sum.Congruence.At(
							c.TermAs[Set[Nat]]("{k:num | k < 2 ^ H}"),
							c.TermAs[Fun[Nat, Int]](
								"λk:num. "+
									"    port_contract({u} ∪ V, "+
									"        «cut thread», "+
									"        2 ^ H, "+
									"        «threaded tables», "+
									"        λe:prod(num, num). COND(e ∈ {(u, 3), σ(d)}, k, ℓ'(e)))"),
							c.TermAs[Fun[Nat, Int]](
								"λk:num. port_contract(V, «cut map», 2 ^ H, f, λe:prod(num, num). COND(e ∈ {d, σ(d)}, k, ℓ(e)))")),
						disk_value.DiskBoundaryValueDef.At(united, threadedMap, s, threadedWalk, H, tables, y),
						disk_value.DiskBoundaryValueDef.At(V, σ, s, b, H, f, y)))
			})
	}),
})}
