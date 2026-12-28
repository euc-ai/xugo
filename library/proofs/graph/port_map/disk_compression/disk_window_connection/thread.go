package disk_window_connection

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/port_map"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/port_surgery"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// ThreadMap — a new vertex u threaded onto an open dart p of a port map on V, and into the pair of
// a dart d of V other than p, leaves a port map: port 1 of u is sewn to p, port 2 to d and port 3
// to the mate of d, port 3 staying open where d is open itself, and port 0 stays open; elsewhere
// the threaded map is σ. The open dart p is not the mate of d either, σ fixing p. With every port
// of u open σ is already a port map on {u} ∪ V; the threaded map trades the mates of the sewn
// darts, and away from them it is σ, whose mate of a dart is no sewn dart either.
var ThreadMap = threadMapThm{family.Add(registry.ProofEntry{
	Name: "ThreadMap",
	Key:  "prop_97d7c054111b10ea",
	Build: family.Theorem(Statement{
		Binders: "∀V:set(num). ∀σ:(prod(num, num) → prod(num, num)). ∀u:num. ∀d p:prod(num, num).",
		Hypotheses: []string{
			"port_map_on(V, σ)",
			"u ∉ V",
			"d ∈ port_darts(V)",
			"p ∈ port_open(V, σ)",
			"p ≠ d",
		},
		Conclusion: "port_map_on({u} ∪ V, «threaded map») ∧ " +
			"«threaded map»((u, 0)) = (u, 0) ∧ " +
			"«threaded map»((u, 1)) = p ∧ " +
			"«threaded map»(p) = (u, 1) ∧ " +
			"«threaded map»((u, 2)) = d ∧ " +
			"«threaded map»(d) = (u, 2) ∧ " +
			"(σ(d) = d ⇒ «threaded map»((u, 3)) = (u, 3)) ∧ " +
			"(¬(σ(d) = d) ⇒ «threaded map»((u, 3)) = σ(d) ∧ «threaded map»(σ(d)) = (u, 3)) ∧ " +
			"(∀e:prod(num, num). " +
			"    ¬(e = (u, 1)) ∧ ¬(e = p) ∧ ¬(e = (u, 2)) ∧ ¬(e = d) ∧ ¬(e = (u, 3)) ∧ ¬(e = σ(d)) ⇒ " +
			"    «threaded map»(e) = σ(e))",
		Abbrev: Abbrev{
			{Name: "threaded map", Text: "λe:prod(num, num). " +
				"    COND(e = (u, 1), " +
				"        p, " +
				"        COND(e = p, " +
				"            (u, 1), " +
				"            COND(e = (u, 2), " +
				"                d, " +
				"                COND(e = d, " +
				"                    (u, 2), " +
				"                    COND(e = (u, 3), " +
				"                        COND(σ(d) = d, (u, 3), σ(d)), " +
				"                        COND(e = σ(d) ∧ ¬(σ(d) = d), (u, 3), σ(e)))))))"},
		},
	}, func(
		a *Argument,
		V *Expr[Set[Nat]],
		σ *Arrow[portDart, portDart],
		u *Expr[Nat],
		d, p *Expr[portDart],
		mapped, fresh, dart, open, distinct Fact,
	) {
		united := a.TermAs[Set[Nat]]("{u} ∪ V")
		mate := a.TermAs[portDart]("σ(d)")
		pFixed := a.Have(
			"p is a dart of V that σ leaves fixed",
			"p ∈ port_darts(V) ∧ σ(p) = p ∧ fst(p) ∈ V ∧ snd(p) < 4",
			By(a.Unfolded(open, port_map.PortOpenDef), port_map.PortDartMember.At(V, p)))
		laws := a.Have(
			"V is finite, and σ fixes the non-darts of V and pairs its darts",
			"finite(V) ∧ "+
				"(∀e:prod(num, num). e ∉ port_darts(V) ⇒ σ(e) = e) ∧ "+
				"(∀e:prod(num, num). e ∈ port_darts(V) ⇒ σ(e) ∈ port_darts(V) ∧ σ(σ(e)) = e)",
			By(mapped, port_map.PortMapOnDef))
		pair := a.Have(
			"d and its mate are darts at vertices of V, and σ pairs them",
			"d ∈ port_darts(V) ∧ σ(d) ∈ port_darts(V) ∧ σ(σ(d)) = d ∧ fst(d) ∈ V ∧ fst(σ(d)) ∈ V",
			By(dart, laws, port_map.PortDartMember.At(V, d), port_map.PortDartMember.At(V, mate)))
		apart := a.Have(
			"p, d and the mate of d sit at vertices of V, which u is "+
				"not, and p, its own mate, is neither d nor the mate of d",
			"¬(fst(p) = u) ∧ ¬(fst(d) = u) ∧ ¬(fst(σ(d)) = u) ∧ ¬(p = d) ∧ ¬(p = σ(d))",
			By(Normalized, fresh, distinct, pFixed, pair))
		uPorts := a.Have(
			"the ports of u are no darts of V: σ leaves them fixed, and none is p, d or its mate",
			"∀k:num. σ((u, k)) = (u, k) ∧ ¬((u, k) = p) ∧ ¬((u, k) = d) ∧ ¬((u, k) = σ(d))",
			a.ForEach(func(k *Expr[Nat]) Action {
				return By(Normalized, fresh, laws, apart, port_map.PortDartAt.At(V, u, k), pairs.Fst.At(u, k))
			}))
		ports := a.Have(
			"the four ports of u are distinct",
			"¬((u, 0) = (u, 1)) ∧ "+
				"¬((u, 0) = (u, 2)) ∧ "+
				"¬((u, 0) = (u, 3)) ∧ "+
				"¬((u, 1) = (u, 2)) ∧ "+
				"¬((u, 1) = (u, 3)) ∧ "+
				"¬((u, 2) = (u, 3))",
			By(pairs.PairEq))
		one := a.TermAs[Nat]("1")
		two := a.TermAs[Nat]("2")
		three := a.TermAs[Nat]("3")
		sewn := a.Have(
			"the threaded map sews port 1 of u to p and port 2 to d, and leaves port 0 open",
			"«threaded map»((u, 0)) = (u, 0) ∧ "+
				"«threaded map»((u, 1)) = p ∧ "+
				"«threaded map»(p) = (u, 1) ∧ "+
				"«threaded map»((u, 2)) = d ∧ "+
				"«threaded map»(d) = (u, 2)",
			By(uPorts.At(a.TermAs[Nat]("0")), uPorts.At(one), uPorts.At(two), uPorts.At(three), apart, ports))
		third := a.Have(
			"port 3 of u stays open where d is, and is sewn to the mate of d otherwise",
			"(σ(d) = d ⇒ «threaded map»((u, 3)) = (u, 3)) ∧ "+
				"(¬(σ(d) = d) ⇒ «threaded map»((u, 3)) = σ(d) ∧ «threaded map»(σ(d)) = (u, 3))",
			By(uPorts.At(one), uPorts.At(two), uPorts.At(three), apart, ports))
		elsewhere := a.Have(
			"away from the sewn darts the threaded map is σ",
			Statement{
				Binders: "∀e:prod(num, num).",
				Hypotheses: []string{
					"¬(e = (u, 1))",
					"¬(e = p)",
					"¬(e = (u, 2))",
					"¬(e = d)",
					"¬(e = (u, 3))",
					"¬(e = σ(d))",
				},
				Conclusion: "«threaded map»(e) = σ(e)",
			},
			Derive(func(b *Argument) {
				b.FixAs[portDart]("e")
				away := b.Assume()
				b.Show(
					"every test of the threaded map fails at e",
					By(Normalized, away))
			}))
		isolated := a.Have(
			"with every port of u open, σ is a port map on {u} ∪ V",
			"port_map_on({u} ∪ V, σ)",
			By(
				fresh,
				laws,
				port_map.PortMapOnDef.At(united, σ),
				port_map.PortDartMember,
				set_basic.InUnion,
				set_basic.InSing,
				finite_set.FiniteUnion,
				finite_set.FiniteSing))
		onUnion := a.Conjuncts(
			a.Unfolded(isolated, port_map.PortMapOnDef),
			"{u} ∪ V is finite",
			"σ fixes the non-darts of {u} ∪ V",
			"and pairs its darts")
		finiteUnion, fixesOff, pairsOn := onUnion[0], onUnion[1], onUnion[2]
		sewnDarts := a.Have(
			"the sewn darts are darts of {u} ∪ V",
			"(u, 1) ∈ port_darts({u} ∪ V) ∧ "+
				"(u, 2) ∈ port_darts({u} ∪ V) ∧ "+
				"(u, 3) ∈ port_darts({u} ∪ V) ∧ "+
				"p ∈ port_darts({u} ∪ V) ∧ "+
				"d ∈ port_darts({u} ∪ V) ∧ "+
				"σ(d) ∈ port_darts({u} ∪ V)",
			ByArith(
				pFixed,
				pair,
				port_map.PortDartAt.At(united, u, one),
				port_map.PortDartAt.At(united, u, two),
				port_map.PortDartAt.At(united, u, three),
				port_map.PortDartMember.At(united, p),
				port_map.PortDartMember.At(united, d),
				port_map.PortDartMember.At(united, mate),
				port_map.PortDartMember.At(V, mate),
				port_map.PortDartMember.At(V, d),
				set_basic.InUnion,
				set_basic.InSing))
		offDarts := a.Have(
			"the threaded map fixes every non-dart of {u} ∪ V",
			"∀e:prod(num, num). e ∉ port_darts({u} ∪ V) ⇒ «threaded map»(e) = e",
			Derive(func(b *Argument) {
				e := b.FixAs[portDart]("e")
				off := b.Assume()
				b.Show(
					"such an e is no sewn dart, and σ fixes it",
					By(off, elsewhere.At(e), fixesOff, sewnDarts))
			}))
		onDarts := a.Have(
			"on the darts of {u} ∪ V the threaded map is a pairing",
			Statement{
				Binders: "∀e:prod(num, num).",
				Hypotheses: []string{
					"e ∈ port_darts({u} ∪ V)",
				},
				Conclusion: "«threaded map»(e) ∈ port_darts({u} ∪ V) ∧ «threaded map»(«threaded map»(e)) = e",
			},
			Derive(func(b *Argument) {
				e := b.FixAs[portDart]("e")
				inUnion := b.Assume()
				b.Cases(b.TermAs[Bool]("e = (u, 1) ∨ e = p ∨ e = (u, 2) ∨ e = d ∨ e = (u, 3) ∨ e = σ(d)"))
				b.When(
					"a sewn dart is traded with its new mate",
					func(c *Argument, isSewn Fact) {
						c.Show(
							"which the threaded map trades back",
							By(isSewn, third, sewn, sewnDarts))
					})
				b.Otherwise(
					"elsewhere the threaded map is σ, and the mate of e is no sewn dart either",
					func(c *Argument, notSewn Fact) {
						c.Show(
							"so the threaded map pairs e as σ does",
							By(
								notSewn,
								inUnion,
								elsewhere.At(e),
								elsewhere.At(c.TermAs[portDart]("σ(e)")),
								pairsOn,
								uPorts.At(one),
								uPorts.At(two),
								uPorts.At(three),
								pFixed,
								pair))
					})
			}))
		threadedMapped := a.Have(
			"so the threaded map is a port map on {u} ∪ V",
			"port_map_on({u} ∪ V, «threaded map»)",
			By(finiteUnion, offDarts, onDarts, port_map.PortMapOnDef))
		a.Show(
			"the threaded map, the darts it sews and σ elsewhere",
			By(threadedMapped, sewn, third, elsewhere))
	}),
})}

// threadedMap names the conclusions of ThreadMap.
type threadedMap struct {
	mapped    Fact // the threaded map is a port map on {u} ∪ V
	port0     Fact // it leaves port 0 of u open
	port1     Fact // it sews port 1 of u to the open dart p
	atOpen    Fact // and p to port 1 of u
	port2     Fact // it sews port 2 of u to d
	atDart    Fact // and d to port 2 of u
	port3Open Fact // port 3 of u stays open where d is open
	port3Sewn Fact // and is sewn to the mate of d, and that mate to port 3, otherwise
	elsewhere Fact // away from the sewn darts the threaded map is σ
}

// threadMapClauses reads ThreadMap at a new vertex u, a dart d and an open dart p; the five facts
// are its hypotheses at them, in the order of its statement.
func threadMapClauses(
	a *Argument,
	V *Expr[Set[Nat]],
	σ *Arrow[portDart, portDart],
	u *Expr[Nat],
	d, p *Expr[portDart],
	mapped, fresh, dart, open, distinct Fact,
) threadedMap {
	clauses := a.Conjuncts(
		GroupPremises(mapped, fresh, dart, open, distinct, At(ThreadMap, V, σ, u, d, p)),
		"the threaded map is a port map on {u} ∪ V",
		"it leaves port 0 of u open",
		"it sews port 1 of u to the open dart",
		"and the open dart to port 1 of u",
		"it sews port 2 of u to d",
		"and d to port 2 of u",
		"port 3 of u stays open where d is open",
		"and is sewn to the mate of d otherwise",
		"away from the sewn darts the threaded map is σ")
	return threadedMap{
		mapped:    clauses[0],
		port0:     clauses[1],
		port1:     clauses[2],
		atOpen:    clauses[3],
		port2:     clauses[4],
		atDart:    clauses[5],
		port3Open: clauses[6],
		port3Sewn: clauses[7],
		elsewhere: clauses[8],
	}
}

// ThreadDisk — a part D of a disk window that σ keeps to itself and that no stub touches is threaded
// onto the first stub through a new vertex u: port 1 of u is sewn to b(0), ports 2 and 3 into the
// pair of a dart d of D (ThreadMap), and port 0 of u takes the place of b(0) on the walk. The
// result is again a disk window. A flow of the threaded map restricted to D is a flow of the map
// cut to D, open exactly at d and its mate (PortFlowRestrict), so its values there cancel
// (PortFlowBoundaryBalance): it reverses across the old pair of d, and so it restricts to a flow of
// the old disk. At u the two pairs of ports each reverse, so the area of u vanishes
// (ClosedFourArea), and port 0 of u carries the values of b(0), so the boundary area is the old.
var ThreadDisk = threadDiskThm{family.Add(registry.ProofEntry{
	Name: "ThreadDisk",
	Key:  "prop_712ac8eefa19bbfa",
	Build: family.Sections(Statement{
		Binders: "∀V:set(num). " +
			"∀σ:(prod(num, num) → prod(num, num)). " +
			"∀s u:num. " +
			"∀b:(num → prod(num, num)). " +
			"∀D:set(num). " +
			"∀d:prod(num, num).",
		Hypotheses: []string{
			"port_window(V, σ, s, b)",
			"port_disk(V, σ, s, b)",
			"0 < s",
			"u ∉ V",
			"D ⊆ V",
			"d ∈ port_darts(D)",
			"∀e:prod(num, num). e ∈ port_darts(D) ⇒ σ(e) ∈ port_darts(D)",
			"∀i:num. i < s ⇒ fst(b(i)) ∉ D",
		},
		Conclusion: "port_window({u} ∪ V, «threaded map», s, «threaded walk») ∧ " +
			"port_disk({u} ∪ V, «threaded map», s, «threaded walk»)",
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
		},
	}, threadDiskSections),
})}

func threadDiskSections(ctx *Script, headline string) *GoalStackNode {
	// The window: threading u onto b(0) and into the pair of a dart d of V that is no stub leaves a
	// port map whose walk lists distinct open darts. Neither the disk nor the part is read.
	windowLemma := ctx.Lemma(Statement{
		Binders: "∀V:set(num). " +
			"∀σ:(prod(num, num) → prod(num, num)). " +
			"∀s u:num. " +
			"∀b:(num → prod(num, num)). " +
			"∀d:prod(num, num).",
		Hypotheses: []string{
			"port_window(V, σ, s, b)",
			"0 < s",
			"u ∉ V",
			"d ∈ port_darts(V)",
			"d ∉ port_boundary(s, b)",
		},
		Conclusion: "port_window({u} ∪ V, «threaded map», s, «threaded walk»)",
	}, func(
		a *Argument,
		V *Expr[Set[Nat]],
		σ *Arrow[portDart, portDart],
		s, u *Expr[Nat],
		b *Arrow[Nat, portDart],
		d *Expr[portDart],
		window, positive, fresh, dart, noStub Fact,
	) {
		parts := a.Conjuncts(
			a.Unfolded(window, port_map.PortWindowDef),
			"σ is a port map on V",
			"its stubs are listed once each",
			"at open darts")
		mapped, listed, opened := parts[0], parts[1], parts[2]
		zero := a.TermAs[Nat]("0")
		one := a.TermAs[Nat]("1")
		two := a.TermAs[Nat]("2")
		three := a.TermAs[Nat]("3")
		united := a.TermAs[Set[Nat]]("{u} ∪ V")
		first := a.TermAs[portDart]("b(0)")
		stubs := a.Have(
			"the stubs are darts of V that σ leaves open",
			"∀i:num. i < s ⇒ fst(b(i)) ∈ V ∧ snd(b(i)) < 4 ∧ σ(b(i)) = b(i) ∧ b(i) ∈ port_open(V, σ)",
			Derive(func(c *Argument) {
				i := c.FixAs[Nat]("i")
				index := c.Assume()
				c.Show(
					"an open stub is a dart of V that σ fixes",
					BySets(
						index,
						opened,
						port_map.PortBoundaryOpenStub.At(V, σ, s, i, b),
						port_map.PortBoundaryMember.At(s, b, b.Apply(i))))
			}))
		offStubs := a.Have(
			"d is none of the stubs",
			"∀i:num. i < s ⇒ ¬(b(i) = d)",
			By(Normalized, noStub, port_map.PortBoundaryMember.At(s, b, d)))
		oneToOne := a.Have(
			"b takes distinct values at distinct stub indices",
			"∀i j:num. i < s ∧ j < s ∧ b(i) = b(j) ⇒ i = j",
			By(listed, functions.InjectiveOnDef))
		firstOpen := a.Have(
			"b(0) is an open stub",
			"b(0) ∈ port_open(V, σ)",
			By(positive, stubs.At(zero)))
		firstApart := a.Have(
			"other than d",
			"b(0) ≠ d",
			By(positive, offStubs.At(zero)))
		threaded := threadMapClauses(a, V, σ, u, d, first, mapped, fresh, dart, firstOpen, firstApart)
		τ, _ := a.LetAs[Fun[portDart, portDart]]("τ", "«threaded map»")
		walkT := a.TermAs[Fun[Nat, portDart]]("«threaded walk»")
		offU := a.Have(
			"no stub is a port of u, which lies off V",
			"∀i p:num. i < s ⇒ ¬(b(i) = (u, p))",
			By(stubs, fresh, pairs.Fst))
		paired := a.Have(
			"σ pairs d with its mate",
			"σ(σ(d)) = d",
			By(dart, mapped, port_map.PortMapOnDef))
		port0Dart := a.Have(
			"port 0 of u is a dart of {u} ∪ V",
			"(u, 0) ∈ port_darts({u} ∪ V)",
			ByArith(port_map.PortDartAt.At(united, u, zero), set_basic.InUnion, set_basic.InSing))
		visits := a.Have(
			"after b(0) every stub is a dart of {u} ∪ V that τ leaves fixed",
			"∀i:num. i < s ∧ ¬(i = 0) ⇒ b(i) ∈ port_darts({u} ∪ V) ∧ τ(b(i)) = b(i)",
			Derive(func(c *Argument) {
				i := c.FixAs[Nat]("i")
				given := c.Conjuncts(
					c.Assume(),
					"i is a stub index",
					"other than 0")
				index, later := given[0], given[1]
				stub := c.TermAs[portDart]("b(i)")
				notSewn := c.Have(
					"b(i) is none of the sewn darts: it is no port of u, not b(0), "+
						"not d, and not the mate of d, which σ would send back to d",
					"¬(b(i) = (u, 1)) ∧ "+
						"¬(b(i) = b(0)) ∧ "+
						"¬(b(i) = (u, 2)) ∧ "+
						"¬(b(i) = d) ∧ "+
						"¬(b(i) = (u, 3)) ∧ "+
						"¬(b(i) = σ(d))",
					By(
						index,
						later,
						positive,
						stubs.At(i),
						offStubs.At(i),
						paired,
						offU.At(i, one),
						offU.At(i, two),
						offU.At(i, three),
						oneToOne.At(i, zero)))
				c.Show(
					"so τ is σ there, which leaves b(i) fixed",
					By(
						notSewn,
						index,
						stubs.At(i),
						threaded.elsewhere.At(stub),
						port_map.PortDartMember.At(united, stub),
						set_basic.InUnion))
			}))
		separate := a.Have(
			"the threaded walk visits distinct darts at distinct indices, port 0 of u in the place of b(0)",
			"∀i j:num. i < s ∧ j < s ∧ «threaded walk»(i) = «threaded walk»(j) ⇒ i = j",
			By(offU, oneToOne))
		injective := a.Have(
			"so the threaded walk is one-to-one",
			"injective_on({i:num | i < s}, «threaded walk»)",
			By(separate, functions.InjectiveOnDef))
		visitsOpen := a.Have(
			"the threaded walk runs through open darts of τ",
			"∀i:num. i < s ⇒ «threaded walk»(i) ∈ port_open({u} ∪ V, τ)",
			Derive(func(c *Argument) {
				i := c.FixAs[Nat]("i")
				index := c.Assume()
				c.Cases(c.TermAs[Bool]("i = 0"))
				c.When(
					"at 0 the walk is port 0 of u, which τ leaves open",
					func(e *Argument, atStart Fact) {
						e.Show(
							"so it is open",
							BySets(atStart, threaded.port0, port0Dart, port_map.PortOpenDef.At(united, τ)))
					})
				c.Otherwise(
					"after 0 it is an old stub, which τ leaves open",
					func(e *Argument, later Fact) {
						e.Show(
							"so it is open",
							BySets(index, later, visits.At(i), port_map.PortOpenDef.At(united, τ)))
					})
			}))
		open := a.Have(
			"so its boundary lies among the open darts",
			"port_boundary(s, «threaded walk») ⊆ port_open({u} ∪ V, τ)",
			Unfold(set_basic.SubsetDef),
			Derive(func(c *Argument) {
				e := c.FixAs[portDart]("e")
				marked := c.Assume()
				i, visit := c.ObtainAs[Nat](
					"e is the threaded walk at an index below s",
					"∃i:num. i < s ∧ «threaded walk»(i) = e",
					By(marked, port_map.PortBoundaryMember.At(s, walkT, e)))
				c.Show(
					"where the walk is open",
					By(Normalized, visit, visitsOpen.At(i)))
			}))
		a.Show(
			"the threaded map, its walk and its open stubs",
			By(threaded.mapped, injective, open, port_map.PortWindowDef.At(united, τ, s, walkT)))
	})

	// The flow: a flow of the threaded map is a flow of the old window that reverses across port 1
	// of u, cancels across its ports 2 and 3 and balances at u. Here the part is read: cut to D, the
	// threaded map is open exactly at d and its mate.
	flow := ctx.Lemma(Statement{
		Binders: "∀V:set(num). " +
			"∀σ:(prod(num, num) → prod(num, num)). " +
			"∀s u:num. " +
			"∀b:(num → prod(num, num)). " +
			"∀D:set(num). " +
			"∀d:prod(num, num). " +
			"∀x:(prod(num, num) → real).",
		Hypotheses: []string{
			"port_map_on(V, σ)",
			"port_boundary(s, b) ⊆ port_open(V, σ)",
			"0 < s",
			"u ∉ V",
			"D ⊆ V",
			"d ∈ port_darts(D)",
			"∀e:prod(num, num). e ∈ port_darts(D) ⇒ σ(e) ∈ port_darts(D)",
			"∀i:num. i < s ⇒ fst(b(i)) ∉ D",
			"port_flow({u} ∪ V, «threaded map», port_boundary(s, «threaded walk»), x)",
		},
		Conclusion: "port_flow(V, σ, port_boundary(s, b), x) ∧ " +
			"x((u, 1)) = -x(b(0)) ∧ " +
			"x((u, 3)) = -x((u, 2)) ∧ " +
			"Σ_{i<4} x((u, i)) = &0",
	}, func(
		a *Argument,
		V *Expr[Set[Nat]],
		σ *Arrow[portDart, portDart],
		s, u *Expr[Nat],
		b *Arrow[Nat, portDart],
		D *Expr[Set[Nat]],
		d *Expr[portDart],
		x *Arrow[portDart, Real],
		mapped, opened, positive, fresh, inside, dart, closed, offD, flows Fact,
	) {
		zero := a.TermAs[Nat]("0")
		one := a.TermAs[Nat]("1")
		two := a.TermAs[Nat]("2")
		three := a.TermAs[Nat]("3")
		united := a.TermAs[Set[Nat]]("{u} ∪ V")
		first := a.TermAs[portDart]("b(0)")
		mate := a.TermAs[portDart]("σ(d)")
		firstStub := a.Have(
			"b(0) is an old stub",
			"b(0) ∈ port_boundary(s, b)",
			By(positive, port_map.PortBoundaryMember.At(s, b, first)))
		firstOpen := a.Have(
			"so it is open",
			"b(0) ∈ port_open(V, σ)",
			BySets(firstStub, opened))
		pairD := a.Have(
			"d and its mate are darts at vertices of D",
			"σ(d) ∈ port_darts(D) ∧ fst(d) ∈ D ∧ fst(σ(d)) ∈ D",
			By(dart, closed.At(d), port_map.PortDartMember.At(D, d), port_map.PortDartMember.At(D, mate)))
		firstApart := a.Have(
			"and b(0), at a vertex off D, is not d",
			"b(0) ≠ d",
			By(Normalized, positive, offD.At(zero), pairD))
		dartV := a.Have(
			"d is a dart of V, which holds D",
			"d ∈ port_darts(V)",
			By(dart, inside, port_map.PortDartsMonotone.At(D, V), set_basic.SubsetDef))
		pairV := a.Have(
			"σ pairs d with its mate",
			"σ(σ(d)) = d",
			By(dartV, mapped, port_map.PortMapOnDef))
		threaded := threadMapClauses(a, V, σ, u, d, first, mapped, fresh, dartV, firstOpen, firstApart)
		τ, _ := a.LetAs[Fun[portDart, portDart]]("τ", "«threaded map»")
		internal := a.TermAs[Fun[portDart, portDart]]("port_internal(D, τ)")
		walkT := a.TermAs[Fun[Nat, portDart]]("«threaded walk»")
		newStubs := a.TermAs[Set[portDart]]("port_boundary(s, «threaded walk»)")
		pairSet := a.TermAs[Set[portDart]]("{d, σ(d)}")
		uOffD := a.Have(
			"u is no vertex of D, which lies inside {u} ∪ V",
			"u ∉ D ∧ D ⊆ {u} ∪ V",
			BySets(fresh, inside))
		uDarts := a.Have(
			"the sewn ports of u are darts of {u} ∪ V",
			"(u, 1) ∈ port_darts({u} ∪ V) ∧ (u, 2) ∈ port_darts({u} ∪ V) ∧ (u, 3) ∈ port_darts({u} ∪ V)",
			ByArith(
				port_map.PortDartAt.At(united, u, one),
				port_map.PortDartAt.At(united, u, two),
				port_map.PortDartAt.At(united, u, three),
				set_basic.InUnion,
				set_basic.InSing))
		ports := a.Have(
			"port 0 of u is none of its other ports",
			"¬((u, 0) = (u, 1)) ∧ ¬((u, 0) = (u, 2)) ∧ ¬((u, 0) = (u, 3))",
			By(pairs.PairEq))
		newBoundary := a.Have(
			"a new stub is port 0 of u or an old stub, off D",
			Statement{
				Binders: "∀e:prod(num, num).",
				Hypotheses: []string{
					"e ∈ port_boundary(s, «threaded walk»)",
				},
				Conclusion: "e = (u, 0) ∨ (fst(e) ∈ V ∧ fst(e) ∉ D ∧ e ∈ port_boundary(s, b))",
			},
			Derive(func(c *Argument) {
				e := c.FixAs[portDart]("e")
				marked := c.Assume()
				i, visit := c.ObtainAs[Nat](
					"e is the threaded walk at an index below s",
					"∃i:num. i < s ∧ «threaded walk»(i) = e",
					By(marked, port_map.PortBoundaryMember.At(s, walkT, e)))
				old := c.Have(
					"after 0 the walk is at the old stub b(i), an open dart of V",
					"¬(i = 0) ⇒ e ∈ port_boundary(s, b) ∧ e ∈ port_open(V, σ)",
					BySets(visit, opened, port_map.PortBoundaryMember.At(s, b, e)))
				c.Show(
					"which sits at a vertex of V off D, and at 0 the walk is at port 0 of u",
					BySets(visit, old, offD.At(i), port_map.PortOpenDef.At(V, σ), port_map.PortDartMember.At(V, e)))
			}))
		uOffNew := a.Have(
			"the sewn ports of u are no new stubs",
			"¬((u, 1) ∈ port_boundary(s, «threaded walk»)) ∧ "+
				"¬((u, 2) ∈ port_boundary(s, «threaded walk»)) ∧ "+
				"¬((u, 3) ∈ port_boundary(s, «threaded walk»))",
			By(
				fresh,
				ports,
				newBoundary.At(a.TermAs[portDart]("(u, 1)")),
				newBoundary.At(a.TermAs[portDart]("(u, 2)")),
				newBoundary.At(a.TermAs[portDart]("(u, 3)")),
				pairs.Fst))
		kept := a.Have(
			"a dart of V off the old stubs and off the pair of d is no new stub, and τ is σ there",
			Statement{
				Binders: "∀e:prod(num, num).",
				Hypotheses: []string{
					"e ∈ port_darts(V)",
					"e ∉ port_boundary(s, b)",
					"¬(e = d)",
					"¬(e = σ(d))",
				},
				Conclusion: "e ∈ port_darts({u} ∪ V) ∧ e ∉ port_boundary(s, «threaded walk») ∧ τ(e) = σ(e)",
			},
			Derive(func(c *Argument) {
				e := c.FixAs[portDart]("e")
				given := c.Conjuncts(
					c.Assume(),
					"e is a dart of V",
					"and no old stub",
					"it is not d",
					"nor the mate of d")
				isDart, noOldStub, notD, notMate := given[0], given[1], given[2], given[3]
				vertexOf := c.Have(
					"e sits at a vertex of V, so it is a dart of {u} ∪ V and no port of u",
					"fst(e) ∈ V ∧ ¬(fst(e) = u) ∧ e ∈ port_darts({u} ∪ V)",
					By(
						isDart,
						fresh,
						port_map.PortDartMember.At(V, e),
						port_map.PortDartMember.At(united, e),
						set_basic.InUnion))
				notSewn := c.Have(
					"so e is none of the sewn darts",
					"¬(e = (u, 1)) ∧ ¬(e = b(0)) ∧ ¬(e = (u, 2)) ∧ ¬(e = d) ∧ ¬(e = (u, 3)) ∧ ¬(e = σ(d))",
					By(vertexOf, noOldStub, notD, notMate, firstStub, pairs.Fst))
				c.Show(
					"so e is no new stub, and τ is σ there",
					By(vertexOf, notSewn, noOldStub, newBoundary.At(e), threaded.elsewhere.At(e), pairs.Fst))
			}))
		agreeD := a.Have(
			"a dart of D off the pair of d is no new stub, and τ cut to D is τ there",
			Statement{
				Binders: "∀z:prod(num, num).",
				Hypotheses: []string{
					"z ∈ port_darts(D)",
					"z ∉ {d, σ(d)}",
				},
				Conclusion: "z ∉ port_boundary(s, «threaded walk») ∧ port_internal(D, τ, z) = τ(z)",
			},
			Derive(func(c *Argument) {
				z := c.FixAs[portDart]("z")
				given := c.Conjuncts(
					c.Assume(),
					"z is a dart of D",
					"other than d and its mate")
				isDart, offPair := given[0], given[1]
				vertexOf := c.Have(
					"z sits at a vertex of D, which neither u nor b(0) does",
					"fst(z) ∈ D ∧ fst(z) ∈ V ∧ ¬(fst(z) = u) ∧ ¬(z = b(0)) ∧ ¬(z = d) ∧ ¬(z = σ(d))",
					By(
						isDart,
						offPair,
						uOffD,
						inside,
						positive,
						offD.At(zero),
						port_map.PortDartMember.At(D, z),
						set_basic.InInsert,
						set_basic.InSing,
						set_basic.SubsetDef))
				c.Show(
					"so z is no new stub, and τ keeps its mate inside D",
					By(
						vertexOf,
						isDart,
						newBoundary.At(z),
						closed.At(z),
						threaded.elsewhere.At(z),
						port_map.PortInternalDef.At(D, τ, z),
						pairs.Fst))
			}))
		internalMap := a.Have(
			"τ cut to D is a port map on D",
			"port_map_on(D, port_internal(D, τ))",
			By(threaded.mapped, uOffD, port_map.PortInternalMap.At(united, D, τ)))
		internalFixed := a.Have(
			"τ cut to D leaves d and its mate fixed, τ sewing both to ports of u",
			"port_internal(D, τ, d) = d ∧ port_internal(D, τ, σ(d)) = σ(d)",
			By(
				Normalized,
				uOffD,
				pairD,
				threaded.atDart,
				threaded.port3Sewn,
				port_map.PortInternalDef.At(D, τ, d),
				port_map.PortInternalDef.At(D, τ, mate),
				port_map.PortDartAt.At(D, u, two),
				port_map.PortDartAt.At(D, u, three)))
		pairOpen := a.Have(
			"so d and its mate are open in τ cut to D",
			"{d, σ(d)} ⊆ port_open(D, port_internal(D, τ))",
			BySets(dart, pairD, internalFixed, port_map.PortOpenDef.At(D, internal)))
		laws := a.Conjuncts(
			a.Unfolded(flows, port_map.PortFlowDef),
			"off the new stubs x reverses across every pair of τ",
			"and balances at every vertex")
		reverses, balances := laws[0], laws[1]
		onD := a.Have(
			"restricted to D, x is a flow of τ cut to D, open at d and its mate",
			"port_flow(D, port_internal(D, τ), {d, σ(d)}, x)",
			By(
				flows,
				uOffD,
				agreeD,
				port_map.PortFlowRestrict.At(united, D, internal, τ, newStubs, pairSet, x)))
		cancel := a.Have(
			"so the values of x at d and its mate sum to zero",
			"sum({d, σ(d)}, x) = &0",
			By(onD, internalMap, pairOpen, port_map.PortFlowBoundaryBalance.At(D, internal, pairSet, x)))
		pairSum := a.Have(
			"the sum over d and its mate",
			"sum({d, σ(d)}, x) = COND(d ∈ {σ(d)}, x(σ(d)), x(d) + x(σ(d)))",
			ByArith(real_sum.Clauses, finite_set.FiniteRules, set_basic.NotInEmpty.At(mate)))
		reverse := a.Have(
			"so x reverses across the old pair of d",
			"x(d) = -x(σ(d)) ∧ x(σ(d)) = -x(d)",
			Derive(func(c *Argument) {
				c.Cases(c.TermAs[Bool]("σ(d) = d"))
				c.When(
					"where d is open the sum is x at d alone, which is zero",
					func(e *Argument, isOpen Fact) {
						e.Show(
							"so x vanishes at d",
							ByArith(isOpen, cancel, pairSum, set_basic.InSing.At(d, mate)))
					})
				c.Otherwise(
					"otherwise the sum is x at d plus x at its mate",
					func(e *Argument, notOpen Fact) {
						e.Show(
							"so the two values cancel",
							ByArith(notOpen, cancel, pairSum, set_basic.InSing.At(d, mate)))
					})
			}))
		reversesOld := a.Have(
			"off the old stubs x reverses across every pair of σ",
			"∀e:prod(num, num). e ∈ port_darts(V) ∧ e ∉ port_boundary(s, b) ⇒ x(e) = -x(σ(e))",
			Derive(func(c *Argument) {
				e := c.FixAs[portDart]("e")
				given := c.Conjuncts(
					c.Assume(),
					"e is a dart of V",
					"and no old stub")
				isDart, noOldStub := given[0], given[1]
				c.Cases(c.TermAs[Bool]("e = d ∨ e = σ(d)"))
				c.When(
					"at d and its mate x reverses by the cancellation",
					func(g *Argument, atPair Fact) {
						g.Show(
							"as σ pairs d with its mate",
							By(Normalized, atPair, reverse, pairV))
					})
				c.Otherwise(
					"elsewhere τ is σ, and e is no new stub",
					func(g *Argument, offPair Fact) {
						g.Show(
							"so x reverses across σ as it does across τ",
							By(Normalized, isDart, noOldStub, offPair, kept.At(e), reverses.At(e)))
					})
			}))
		flowOld := a.Have(
			"so x is a flow of the old window",
			"port_flow(V, σ, port_boundary(s, b), x)",
			By(
				reversesOld,
				balances,
				set_basic.InUnion,
				port_map.PortFlowDef.At(V, σ, a.TermAs[Set[portDart]]("port_boundary(s, b)"), x)))
		atU := a.Conjuncts(
			a.Have(
				"x reverses across the sewn ports of u and balances at u",
				"x((u, 1)) = -x(b(0)) ∧ "+
					"x((u, 2)) = -x(d) ∧ "+
					"(σ(d) = d ⇒ x((u, 3)) = -x((u, 3))) ∧ "+
					"(¬(σ(d) = d) ⇒ x((u, 3)) = -x(σ(d))) ∧ "+
					"Σ_{i<4} x((u, i)) = &0",
				By(
					reverses.At(a.TermAs[portDart]("(u, 1)")),
					reverses.At(a.TermAs[portDart]("(u, 2)")),
					reverses.At(a.TermAs[portDart]("(u, 3)")),
					balances.At(u),
					uDarts,
					uOffNew,
					threaded.port1,
					threaded.port2,
					threaded.port3Open,
					threaded.port3Sewn,
					set_basic.InUnion,
					set_basic.InSing)),
			"x reverses across port 1 of u",
			"and across port 2",
			"where d is open port 3 of u is open",
			"otherwise x reverses across port 3",
			"x balances at u")
		reverse1, reverse2, open3, reverse3, balanceU := atU[0], atU[1], atU[2], atU[3], atU[4]
		third := a.Have(
			"x at port 3 of u is x at d",
			"x((u, 3)) = x(d)",
			Derive(func(c *Argument) {
				c.Cases(c.TermAs[Bool]("σ(d) = d"))
				c.When(
					"where d is open, port 3 of u is open too, and both carry zero",
					func(e *Argument, isOpen Fact) {
						zeroes := e.Have(
							"x at d is x at its mate, and port 3 of u reverses onto itself",
							"x(σ(d)) = x(d) ∧ x((u, 3)) = -x((u, 3))",
							By(Normalized, isOpen, open3))
						e.Show(
							"so both values vanish",
							ByArith(zeroes, reverse))
					})
				c.Otherwise(
					"otherwise port 3 of u is sewn to the mate of d",
					func(e *Argument, notOpen Fact) {
						sewn3 := e.Have(
							"x reverses across it",
							"x((u, 3)) = -x(σ(d))",
							By(notOpen, reverse3))
						e.Show(
							"so port 3 carries x at d",
							ByArith(sewn3, reverse))
					})
			}))
		cancelU := a.Have(
			"so ports 2 and 3 of u cancel",
			"x((u, 3)) = -x((u, 2))",
			ByArith(reverse2, third))
		a.Show(
			"x is a flow of the old window that reverses across port 1 of u and balances at u",
			By(flowOld, reverse1, cancelU, balanceU))
	})

	// The disk: the total of two flows of the threaded map splits into the area of the four ports
	// of u, which vanishes, and the total on V, the old boundary area.
	return ctx.Theorem(headline, func(
		a *Argument,
		V *Expr[Set[Nat]],
		σ *Arrow[portDart, portDart],
		s, u *Expr[Nat],
		b *Arrow[Nat, portDart],
		D *Expr[Set[Nat]],
		d *Expr[portDart],
		window, disk, positive, fresh, inside, dart, closed, offD Fact,
	) {
		parts := a.Conjuncts(
			a.Unfolded(window, port_map.PortWindowDef),
			"σ is a port map on V",
			"its stubs are listed once each",
			"at open darts")
		mapped, opened := parts[0], parts[2]
		dartV := a.Have(
			"d is a dart of V, which holds D",
			"d ∈ port_darts(V)",
			By(dart, inside, port_map.PortDartsMonotone.At(D, V), set_basic.SubsetDef))
		noStub := a.Have(
			"and no stub, the stubs sitting off D",
			"d ∉ port_boundary(s, b)",
			By(dart, offD, port_map.PortDartMember.At(D, d), port_map.PortBoundaryMember.At(s, b, d)))
		walk := a.Have(
			"the threaded walk starts at port 0 of u and then runs through the old stubs",
			"«threaded walk»(0) = (u, 0) ∧ (∀i:num. ¬(i = 0) ⇒ «threaded walk»(i) = b(i))",
			ByArith())
		finiteV := a.Have(
			"V is finite",
			"finite(V)",
			By(mapped, port_map.PortMapFinite.At(V, σ)))
		totals := a.Have(
			"the total of two flows of the threaded map is the area along the threaded walk",
			Statement{
				Binders: "∀x y:(prod(num, num) → real).",
				Hypotheses: []string{
					"port_flow({u} ∪ V, «threaded map», port_boundary(s, «threaded walk»), x)",
					"port_flow({u} ∪ V, «threaded map», port_boundary(s, «threaded walk»), y)",
				},
				Conclusion: "port_total({u} ∪ V, x, y) = " +
					"port_area(s, λi:num. x(«threaded walk»(i)), λi:num. y(«threaded walk»(i)))",
			},
			Derive(func(c *Argument) {
				x := c.FixAs[Fun[portDart, Real]]("x")
				y := c.FixAs[Fun[portDart, Real]]("y")
				given := c.Conjuncts(
					c.Assume(),
					"x is a flow of the threaded map",
					"and so is y")
				flowX, flowY := given[0], given[1]
				onX := c.Conjuncts(
					GroupPremises(
						mapped,
						opened,
						positive,
						fresh,
						inside,
						dart,
						closed,
						offD,
						flowX,
						At(flow, V, σ, s, u, b, D, d, x)),
					"x is a flow of the old disk",
					"x reverses across port 1 of u",
					"ports 2 and 3 of u cancel under x",
					"x balances at u")
				oldX, reverseX, cancelX, balanceX := onX[0], onX[1], onX[2], onX[3]
				onY := c.Conjuncts(
					GroupPremises(
						mapped,
						opened,
						positive,
						fresh,
						inside,
						dart,
						closed,
						offD,
						flowY,
						At(flow, V, σ, s, u, b, D, d, y)),
					"y is a flow of the old disk",
					"y reverses across port 1 of u",
					"ports 2 and 3 of u cancel under y",
					"y balances at u")
				oldY, reverseY, cancelY, balanceY := onY[0], onY[1], onY[2], onY[3]
				old := c.Have(
					"on V the total is the old boundary area",
					"port_total(V, x, y) = port_area(s, λi:num. x(b(i)), λi:num. y(b(i)))",
					By(oldX, oldY, disk, port_map.PortDiskDef))
				atU := c.Have(
					"the new vertex adds the area of its four ports to the total",
					"port_total({u} ∪ V, x, y) = "+
						"port_area(4, λi:num. x((u, i)), λi:num. y((u, i))) + port_total(V, x, y)",
					By(finiteV, fresh, At(port_surgery.PortTotalInsert, V, u, x, y)))
				xAtU := c.TermAs[Fun[Nat, Real]]("λi:num. x((u, i))")
				yAtU := c.TermAs[Fun[Nat, Real]]("λi:num. y((u, i))")
				four := c.Have(
					"so the area at u is the skew product of ports 0 and 1 plus that of ports 2 and 3",
					"port_area(4, λi:num. x((u, i)), λi:num. y((u, i))) = "+
						"x((u, 0)) * y((u, 1)) - y((u, 0)) * x((u, 1)) + (x((u, 2)) * y((u, 3)) - y((u, 2)) * x((u, 3)))",
					By(balanceX, balanceY, At(port_surgery.ClosedFourArea, xAtU, yAtU)))
				start := c.Have(
					"port 0 of u carries the values of b(0)",
					"x((u, 0)) = x(b(0)) ∧ y((u, 0)) = y(b(0))",
					ByArith(
						reverseX,
						cancelX,
						balanceX,
						reverseY,
						cancelY,
						balanceY,
						At(real_sum.SumBelowFour, xAtU),
						At(real_sum.SumBelowFour, yAtU)))
				along := c.Have(
					"so the threaded walk reads the values of the old one",
					"∀i:num. i < s ⇒ x(«threaded walk»(i)) = x(b(i)) ∧ y(«threaded walk»(i)) = y(b(i))",
					By(walk, start))
				same := c.Have(
					"so the threaded walk has the old boundary area",
					"port_area(s, λi:num. x(«threaded walk»(i)), λi:num. y(«threaded walk»(i))) = "+
						"port_area(s, λi:num. x(b(i)), λi:num. y(b(i)))",
					By(
						along,
						port_map.PortAreaCongruence.At(
							s,
							c.TermAs[Fun[Nat, Real]]("λi:num. x(«threaded walk»(i))"),
							c.TermAs[Fun[Nat, Real]]("λi:num. y(«threaded walk»(i))"),
							c.TermAs[Fun[Nat, Real]]("λi:num. x(b(i))"),
							c.TermAs[Fun[Nat, Real]]("λi:num. y(b(i))"))))
				c.Show(
					"the area at u vanishes, each of its two pairs of ports reversing",
					ByArith(atU, old, four, reverseX, cancelX, reverseY, cancelY, start, same))
			}))
		threadedDisk := a.Have(
			"so the threaded map is a disk along the threaded walk",
			"port_disk({u} ∪ V, «threaded map», s, «threaded walk»)",
			By(totals, port_map.PortDiskDef))
		a.Show(
			"the threaded window, and its disk",
			By(window, positive, fresh, dartV, noStub, At(windowLemma, V, σ, s, u, b, d), threadedDisk))
	})
}
