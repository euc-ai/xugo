package disk_window_connection

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/disk_value"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/port_map"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/port_surgery"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// PinchWindow — a new vertex c pinched between two consecutive stubs b(k) and b(k + 1) of a
// window, its port 1 sewn to b(k + 1) and its port 2 to b(k), leaves a window whose walk takes port
// 3 of c at k and port 0 at k + 1. Sewing port 1 to the open stub b(k + 1) joins c to V as a port
// map (PortMapJoin), and sewing port 2 to b(k), still open, keeps one (PortMapPairOpen); ports 3
// and 0 of c stay open, and so do the stubs the pinch does not sew.
var PinchWindow = pinchWindowThm{family.Add(registry.ProofEntry{
	Name: "PinchWindow",
	Key:  "prop_548f40f7e555dd8a",
	Build: family.Theorem(Statement{
		Binders: "∀V:set(num). " +
			"∀σ:(prod(num, num) → prod(num, num)). " +
			"∀s k c:num. " +
			"∀b:(num → prod(num, num)).",
		Hypotheses: []string{
			"port_window(V, σ, s, b)",
			"k + 1 < s",
			"c ∉ V",
		},
		Conclusion: "port_window({c} ∪ V, «pinched map», s, «pinched walk»)",
	}, func(
		a *Argument,
		V *Expr[Set[Nat]],
		σ *Arrow[portDart, portDart],
		s, k, c *Expr[Nat],
		b *Arrow[Nat, portDart],
		window, pair, fresh Fact,
	) {
		zero := a.TermAs[Nat]("0")
		one := a.TermAs[Nat]("1")
		two := a.TermAs[Nat]("2")
		three := a.TermAs[Nat]("3")
		next := a.TermAs[Nat]("k + 1")
		vertex := a.TermAs[Set[Nat]]("{c}")
		pinchedSet := a.TermAs[Set[Nat]]("{c} ∪ V")
		identity := a.TermAs[Fun[portDart, portDart]]("λd:prod(num, num). d")
		joinedMap := a.TermAs[Fun[portDart, portDart]]("«joined map»")
		pinchedMap := a.TermAs[Fun[portDart, portDart]]("«pinched map»")
		pinchedWalk := a.TermAs[Fun[Nat, portDart]]("«pinched walk»")
		parts := a.Conjuncts(
			a.Unfolded(window, port_map.PortWindowDef),
			"σ is a port map on V",
			"its stubs are listed once each",
			"at open darts")
		mapped, listed, opened := parts[0], parts[1], parts[2]
		indices := a.Have(
			"k and k + 1 are stub indices",
			"k < s ∧ k + 1 < s ∧ ¬(k + 1 = k)",
			ByArith(pair))
		stubs := a.Have(
			"the stubs are darts of V that σ leaves open",
			"∀i:num. i < s ⇒ fst(b(i)) ∈ V ∧ snd(b(i)) < 4 ∧ σ(b(i)) = b(i) ∧ b(i) ∈ port_open(V, σ)",
			Derive(func(sub *Argument) {
				i := sub.FixAs[Nat]("i")
				index := sub.Assume()
				sub.Show(
					"an open stub is a dart of V that σ fixes",
					BySets(
						index,
						opened,
						port_map.PortBoundaryOpenStub.At(V, σ, s, i, b),
						port_map.PortBoundaryMember.At(s, b, b.Apply(i))))
			}))
		oneToOne := a.Have(
			"b takes distinct values at distinct stub indices",
			"∀i j:num. i < s ∧ j < s ∧ b(i) = b(j) ⇒ i = j",
			By(listed, functions.InjectiveOnDef))
		offC := a.Have(
			"no stub is a dart of c, which lies off V",
			"∀i p:num. i < s ⇒ ¬(b(i) = (c, p))",
			By(stubs, fresh, pairs.Fst))
		single := a.Have(
			"c alone is a port map under the identity, with every port open",
			"port_map_on({c}, λd:prod(num, num). d) ∧ "+
				"∀p:num. p < 4 ⇒ (c, p) ∈ port_open({c}, λd:prod(num, num). d)",
			By(
				disk_value.OneVertexDisk.At(c, a.TermAs[Nat]("4")),
				port_map.PortBoundaryMember,
				set_basic.SubsetDef))
		apart := a.Have(
			"c is not a vertex of V",
			"{c} ∩ V = ∅ ∧ disjoint({c}, V)",
			BySets(fresh))
		joined := a.Have(
			"sewing port 1 of c to b(k + 1) gives a port map",
			"port_map_on({c} ∪ V, «joined map»)",
			By(
				single,
				mapped,
				apart,
				indices,
				stubs,
				port_map.PortMapJoin.At(
					vertex,
					V,
					identity,
					σ,
					a.TermAs[portDart]("(c, 1)"),
					a.TermAs[portDart]("b(k + 1)"))))
		distinct := a.Have(
			"port 2 of c is neither port 1 nor b(k + 1), and b(k) is neither port 1 of c nor b(k + 1), off c",
			"¬((c, 2) = (c, 1)) ∧ "+
				"¬((c, 2) = b(k + 1)) ∧ "+
				"¬(b(k) = (c, 1)) ∧ "+
				"¬(b(k) = b(k + 1)) ∧ "+
				"¬(fst(b(k)) ∈ {c}) ∧ "+
				"σ(b(k)) = b(k)",
			By(
				indices,
				fresh,
				stubs.At(k),
				offC.At(next, two),
				offC.At(k, one),
				oneToOne.At(k, next),
				pairs.PairEq.At(c, two, c, one),
				set_basic.InSing))
		leftAlone := a.Have(
			"so the joined map leaves port 2 of c and b(k) alone",
			"«joined map»((c, 2)) = (c, 2) ∧ «joined map»(b(k)) = b(k)",
			By(distinct, pairs.Fst, set_basic.InSing))
		pinchDarts := a.Have(
			"port 2 of c and b(k) are darts of the pinched vertex set",
			"(c, 2) ∈ port_darts({c} ∪ V) ∧ b(k) ∈ port_darts({c} ∪ V)",
			ByArith(
				indices,
				stubs.At(k),
				set_basic.InUnion,
				set_basic.InSing,
				port_map.PortDartAt.At(pinchedSet, c, two),
				port_map.PortDartMember.At(pinchedSet, b.Apply(k))))
		stillOpen := a.Have(
			"so port 2 of c and b(k) are still open in the joined map",
			"(c, 2) ∈ port_open({c} ∪ V, «joined map») ∧ b(k) ∈ port_open({c} ∪ V, «joined map»)",
			BySets(leftAlone, pinchDarts, port_map.PortOpenDef.At(pinchedSet, joinedMap)))
		pinched := a.Have(
			"sewing port 2 of c to b(k) as well keeps a port map",
			"port_map_on({c} ∪ V, «pinched map»)",
			By(
				joined,
				stillOpen,
				port_map.PortMapPairOpen.At(
					pinchedSet,
					joinedMap,
					a.TermAs[portDart]("(c, 2)"),
					a.TermAs[portDart]("b(k)"))))
		portsDiffer := a.Have(
			"ports 3 and 0 of c differ",
			"¬((c, 3) = (c, 0))",
			By(pairs.PairEq.At(c, three, c, zero)))
		separate := a.Have(
			"the pinched walk visits distinct darts at distinct indices: "+
				"ports 3 and 0 of c at k and k + 1, the old stubs elsewhere",
			"∀i j:num. i < s ∧ j < s ∧ «pinched walk»(i) = «pinched walk»(j) ⇒ i = j",
			Derive(func(sub *Argument) {
				i := sub.FixAs[Nat]("i")
				j := sub.FixAs[Nat]("j")
				same := sub.Assume()
				sub.Show(
					"a port of c is visited at its own index alone, and b is one-to-one",
					By(
						same,
						portsDiffer,
						offC.At(i, three),
						offC.At(i, zero),
						offC.At(j, three),
						offC.At(j, zero),
						oneToOne.At(i, j)))
			}))
		injective := a.Have(
			"so the pinched walk is one-to-one",
			"injective_on({i:num | i < s}, «pinched walk»)",
			By(separate, functions.InjectiveOnDef))
		cFixed := a.Have(
			"the pinched map leaves ports 3 and 0 of c open, and they are darts of the pinched vertex set",
			"«pinched map»((c, 3)) = (c, 3) ∧ "+
				"«pinched map»((c, 0)) = (c, 0) ∧ "+
				"(c, 3) ∈ port_darts({c} ∪ V) ∧ "+
				"(c, 0) ∈ port_darts({c} ∪ V)",
			ByArith(
				indices,
				offC.At(k, three),
				offC.At(k, zero),
				offC.At(next, three),
				offC.At(next, zero),
				pairs.PairEq.At(c, three, c, one),
				pairs.PairEq.At(c, three, c, two),
				pairs.PairEq.At(c, zero, c, one),
				pairs.PairEq.At(c, zero, c, two),
				pairs.Fst.At(c, three),
				pairs.Fst.At(c, zero),
				set_basic.InSing,
				set_basic.InUnion,
				port_map.PortDartAt.At(pinchedSet, c, three),
				port_map.PortDartAt.At(pinchedSet, c, zero)))
		stubFixed := a.Have(
			"and it leaves every stub other than b(k) and b(k + 1) open",
			"∀i:num. i < s ∧ ¬(i = k) ∧ ¬(i = k + 1) ⇒ «pinched map»(b(i)) = b(i) ∧ b(i) ∈ port_darts({c} ∪ V)",
			Derive(func(sub *Argument) {
				i := sub.FixAs[Nat]("i")
				given := sub.Conjuncts(
					sub.Assume(),
					"i is a stub index",
					"other than k",
					"and other than k + 1")
				index, notK, notNext := given[0], given[1], given[2]
				sub.Show(
					"b(i) is no port of c and none of the two sewn stubs, and σ leaves it fixed",
					By(
						index,
						notK,
						notNext,
						indices,
						fresh,
						stubs.At(i),
						offC.At(i, one),
						offC.At(i, two),
						oneToOne.At(i, k),
						oneToOne.At(i, next),
						set_basic.InSing,
						set_basic.InUnion,
						port_map.PortDartMember.At(pinchedSet, sub.TermAs[portDart]("b(i)"))))
			}))
		pairOpen := a.Have(
			"so ports 3 and 0 of c are open in the pinched map",
			"(c, 3) ∈ port_open({c} ∪ V, «pinched map») ∧ (c, 0) ∈ port_open({c} ∪ V, «pinched map»)",
			BySets(cFixed, port_map.PortOpenDef.At(pinchedSet, pinchedMap)))
		walk := a.Have(
			"the pinched walk takes ports 3 and 0 of c at k and k + 1",
			"«pinched walk»(k) = (c, 3) ∧ «pinched walk»(k + 1) = (c, 0)",
			ByArith())
		visitsOpen := a.Have(
			"the pinched walk runs through open darts of the pinched map",
			"∀i:num. i < s ⇒ «pinched walk»(i) ∈ port_open({c} ∪ V, «pinched map»)",
			Derive(func(sub *Argument) {
				i := sub.FixAs[Nat]("i")
				index := sub.Assume()
				sub.Cases(sub.TermAs[Bool]("i = k ∨ i = k + 1"))
				sub.When(
					"at k and k + 1 the walk is port 3 or port 0 of c",
					func(inner *Argument, atPair Fact) {
						inner.Show(
							"both left open",
							By(atPair, walk, pairOpen))
					})
				sub.Otherwise(
					"elsewhere it is an old stub, left open",
					func(inner *Argument, offPair Fact) {
						inner.Show(
							"so it is open",
							BySets(index, offPair, stubFixed.At(i), port_map.PortOpenDef.At(pinchedSet, pinchedMap)))
					})
			}))
		open := a.Have(
			"so its boundary lies among the open darts",
			"port_boundary(s, «pinched walk») ⊆ port_open({c} ∪ V, «pinched map»)",
			Unfold(set_basic.SubsetDef),
			Derive(func(sub *Argument) {
				e := sub.FixAs[portDart]("e")
				marked := sub.Assume()
				i, visit := sub.ObtainAs[Nat](
					"e is the pinched walk at an index below s",
					"∃i:num. i < s ∧ «pinched walk»(i) = e",
					By(marked, port_map.PortBoundaryMember.At(s, pinchedWalk, e)))
				sub.Show(
					"where the walk is open",
					By(visit, visitsOpen.At(i)))
			}))
		a.Show(
			"the pinched map, its walk and its open stubs",
			By(pinched, injective, open, port_map.PortWindowDef.At(pinchedSet, pinchedMap, s, pinchedWalk)))
	}),
})}

// PinchDisk — a new vertex c pinched between two consecutive stubs b(k) and b(k + 1) of a disk
// window, as in PinchWindow, leaves a disk. A flow of the pinched map restricts to a flow of the old
// disk, and its total gains the area of the four ports of c (PortTotalInsert), closed by the
// balance at c: the skew product of the ports 3 and 0 the walk takes, less that of the old stubs,
// which is the change of the boundary area (AreaPairChange).
var PinchDisk = pinchDiskThm{family.Add(registry.ProofEntry{
	Name: "PinchDisk",
	Key:  "prop_aa44a4a85403cc47",
	Build: family.Sections(Statement{
		Binders: "∀V:set(num). " +
			"∀σ:(prod(num, num) → prod(num, num)). " +
			"∀s k c:num. " +
			"∀b:(num → prod(num, num)).",
		Hypotheses: []string{
			"port_window(V, σ, s, b)",
			"port_disk(V, σ, s, b)",
			"k + 1 < s",
			"c ∉ V",
		},
		Conclusion: "port_disk({c} ∪ V, «pinched map», s, «pinched walk»)",
	}, pinchDiskSections),
})}

func pinchDiskSections(ctx *Script, headline string) *GoalStackNode {
	// The flow: a flow of the pinched map is a flow of the old window that balances at c and
	// reverses across its two sewn ports.
	flow := ctx.Lemma(Statement{
		Binders: "∀V:set(num). " +
			"∀σ:(prod(num, num) → prod(num, num)). " +
			"∀s k c:num. " +
			"∀b:(num → prod(num, num)). " +
			"∀x:(prod(num, num) → real).",
		Hypotheses: []string{
			"port_boundary(s, b) ⊆ port_open(V, σ)",
			"k + 1 < s",
			"c ∉ V",
			"port_flow({c} ∪ V, «pinched map», port_boundary(s, «pinched walk»), x)",
		},
		Conclusion: "port_flow(V, σ, port_boundary(s, b), x) ∧ " +
			"Σ_{i<4} x((c, i)) = &0 ∧ " +
			"x((c, 1)) = -x(b(k + 1)) ∧ " +
			"x((c, 2)) = -x(b(k))",
	}, func(
		a *Argument,
		V *Expr[Set[Nat]],
		σ *Arrow[portDart, portDart],
		s, k, c *Expr[Nat],
		b *Arrow[Nat, portDart],
		x *Arrow[portDart, Real],
		opened, pair, fresh, flows Fact,
	) {
		zero := a.TermAs[Nat]("0")
		one := a.TermAs[Nat]("1")
		two := a.TermAs[Nat]("2")
		three := a.TermAs[Nat]("3")
		next := a.TermAs[Nat]("k + 1")
		pinchedSet := a.TermAs[Set[Nat]]("{c} ∪ V")
		pinchedMap := a.TermAs[Fun[portDart, portDart]]("«pinched map»")
		pinchedWalk := a.TermAs[Fun[Nat, portDart]]("«pinched walk»")
		newBoundary := a.TermAs[Set[portDart]]("port_boundary(s, «pinched walk»)")
		oldBoundary := a.TermAs[Set[portDart]]("port_boundary(s, b)")
		indices := a.Have(
			"k and k + 1 are stub indices",
			"k < s ∧ k + 1 < s ∧ ¬(k + 1 = k)",
			ByArith(pair))
		offC := a.Have(
			"no stub is a dart of c: a stub is an open dart, at a vertex of V, and c lies off V",
			"∀i p:num. i < s ⇒ ¬(b(i) = (c, p))",
			Derive(func(sub *Argument) {
				i := sub.FixAs[Nat]("i")
				p := sub.FixAs[Nat]("p")
				index := sub.Assume()
				sub.Show(
					"b(i) sits at a vertex of V, which c is not",
					By(
						Normalized,
						index,
						opened,
						fresh,
						port_map.PortBoundaryOpenStub.At(V, σ, s, i, b),
						pairs.Fst.At(c, p)))
			}))
		kept := a.Have(
			"off the old stubs a dart of V keeps its mate and is no new stub",
			Statement{
				Binders: "∀e:prod(num, num).",
				Hypotheses: []string{
					"e ∈ port_darts(V)",
					"e ∉ port_boundary(s, b)",
				},
				Conclusion: "e ∉ port_boundary(s, «pinched walk») ∧ σ(e) = «pinched map»(e)",
			},
			Derive(func(sub *Argument) {
				e := sub.FixAs[portDart]("e")
				given := sub.Conjuncts(
					sub.Assume(),
					"e is a dart of V",
					"and no old stub")
				isDart, noOldStub := given[0], given[1]
				vertexOf := sub.Have(
					"e sits at a vertex of V, so it is no dart of c",
					"fst(e) ∈ V ∧ ¬(fst(e) = c)",
					By(Normalized, isDart, fresh, port_map.PortDartMember.At(V, e)))
				notOld := sub.Have(
					"e is none of the stubs",
					"∀i:num. i < s ⇒ ¬(b(i) = e)",
					By(Normalized, noOldStub, port_map.PortBoundaryMember.At(s, b, e)))
				notNew := sub.Have(
					"so the pinched walk never visits e: at k and k + 1 it visits ports of c, elsewhere an old stub",
					"∀i:num. i < s ⇒ ¬(«pinched walk»(i) = e)",
					Derive(func(inner *Argument) {
						i := inner.FixAs[Nat]("i")
						index := inner.Assume()
						inner.Show(
							"e is neither",
							By(index, vertexOf, notOld.At(i), pairs.Fst.At(c, three), pairs.Fst.At(c, zero)))
					}))
				mate := sub.Have(
					"and the pinch leaves the mate of e alone",
					"σ(e) = «pinched map»(e)",
					By(
						vertexOf,
						indices,
						notOld.At(k),
						notOld.At(next),
						pairs.Fst.At(c, one),
						pairs.Fst.At(c, two),
						set_basic.InSing))
				sub.Show(
					"so e is no new stub and keeps its mate",
					By(notNew, mate, port_map.PortBoundaryMember.At(s, pinchedWalk, e)))
			}))
		sewnDarts := a.Have(
			"ports 1 and 2 of c are darts of the pinched vertex set",
			"(c, 1) ∈ port_darts({c} ∪ V) ∧ (c, 2) ∈ port_darts({c} ∪ V)",
			ByArith(
				set_basic.InUnion,
				set_basic.InSing,
				port_map.PortDartAt.At(pinchedSet, c, one),
				port_map.PortDartAt.At(pinchedSet, c, two)))
		portsApart := a.Have(
			"ports 3 and 0 of c are neither port 1 nor port 2",
			"¬((c, 3) = (c, 1)) ∧ ¬((c, 3) = (c, 2)) ∧ ¬((c, 0) = (c, 1)) ∧ ¬((c, 0) = (c, 2))",
			ByArith(
				pairs.PairEq.At(c, three, c, one),
				pairs.PairEq.At(c, three, c, two),
				pairs.PairEq.At(c, zero, c, one),
				pairs.PairEq.At(c, zero, c, two)))
		sewnOff := a.Have(
			"the pinched walk visits neither of them: at k and k + 1 it "+
				"visits ports 3 and 0 of c, elsewhere an old stub, no port of c",
			"∀i:num. i < s ⇒ ¬(«pinched walk»(i) = (c, 1)) ∧ ¬(«pinched walk»(i) = (c, 2))",
			Derive(func(sub *Argument) {
				i := sub.FixAs[Nat]("i")
				index := sub.Assume()
				sub.Show(
					"neither is port 1 or port 2 of c",
					By(index, portsApart, offC.At(i, one), offC.At(i, two)))
			}))
		sewnMates := a.Have(
			"and the pinched map sews them to b(k + 1) and b(k)",
			"«pinched map»((c, 1)) = b(k + 1) ∧ «pinched map»((c, 2)) = b(k)",
			ByArith(indices, offC.At(k, one), pairs.PairEq.At(c, one, c, two)))
		notMarked := a.Have(
			"so no dart on the new boundary is port 1 or port 2 of c",
			"∀e:prod(num, num). e ∈ port_boundary(s, «pinched walk») ⇒ ¬(e = (c, 1)) ∧ ¬(e = (c, 2))",
			Derive(func(sub *Argument) {
				e := sub.FixAs[portDart]("e")
				marked := sub.Assume()
				i, visit := sub.ObtainAs[Nat](
					"e is the pinched walk at an index below s",
					"∃i:num. i < s ∧ «pinched walk»(i) = e",
					By(marked, port_map.PortBoundaryMember.At(s, pinchedWalk, e)))
				sub.Show(
					"which the walk does not visit",
					By(Normalized, visit, sewnOff.At(i)))
			}))
		ports := a.Have(
			"so ports 1 and 2 of c are darts sewn to b(k + 1) and b(k), and are no new stubs",
			"(c, 1) ∈ port_darts({c} ∪ V) ∧ "+
				"(c, 2) ∈ port_darts({c} ∪ V) ∧ "+
				"(c, 1) ∉ port_boundary(s, «pinched walk») ∧ "+
				"(c, 2) ∉ port_boundary(s, «pinched walk») ∧ "+
				"«pinched map»((c, 1)) = b(k + 1) ∧ "+
				"«pinched map»((c, 2)) = b(k)",
			By(sewnDarts, notMarked, sewnMates))
		cIn := a.Have(
			"c is a vertex of the pinched vertex set",
			"c ∈ {c} ∪ V",
			BySets())
		inside := a.Have(
			"V lies inside the pinched vertex set",
			"V ⊆ {c} ∪ V",
			BySets())
		restricted := a.Have(
			"x restricts to a flow of the old window",
			"port_flow(V, σ, port_boundary(s, b), x)",
			By(
				flows,
				inside,
				kept,
				port_map.PortFlowRestrict.At(pinchedSet, V, σ, pinchedMap, newBoundary, oldBoundary, x)))
		laws := a.Conjuncts(
			a.Unfolded(flows, port_map.PortFlowDef),
			"off the new stubs x reverses across every pair",
			"and balances at every vertex")
		reverses, balances := laws[0], laws[1]
		balance := a.Have(
			"x balances at c and reverses across its sewn ports",
			"Σ_{i<4} x((c, i)) = &0 ∧ x((c, 1)) = -x(b(k + 1)) ∧ x((c, 2)) = -x(b(k))",
			By(
				reverses.At(a.TermAs[portDart]("(c, 1)")),
				reverses.At(a.TermAs[portDart]("(c, 2)")),
				balances.At(c),
				ports,
				cIn))
		a.Show(
			"x is a flow of the old window that balances at c and reverses across its sewn ports",
			By(restricted, balance))
	})

	// The disk: the total of two flows of the pinched map gains, over the old boundary area, the
	// area of the four ports of c, which is the change of the boundary area at the pinch.
	return ctx.Theorem(headline, func(
		a *Argument,
		V *Expr[Set[Nat]],
		σ *Arrow[portDart, portDart],
		s, k, c *Expr[Nat],
		b *Arrow[Nat, portDart],
		window, disk, pair, fresh Fact,
	) {
		finiteV := a.Have(
			"V is finite",
			"finite(V)",
			By(window, port_map.PortWindowDef.At(V, σ, s, b), port_map.PortMapFinite.At(V, σ)))
		opened := a.Have(
			"the stubs are open darts",
			"port_boundary(s, b) ⊆ port_open(V, σ)",
			By(window, port_map.PortWindowDef.At(V, σ, s, b)))
		walk := a.Have(
			"the pinched walk takes ports 3 and 0 of c at k and k + 1, and the stubs elsewhere",
			"«pinched walk»(k) = (c, 3) ∧ "+
				"«pinched walk»(k + 1) = (c, 0) ∧ "+
				"(∀i:num. ¬(i = k) ∧ ¬(i = k + 1) ⇒ «pinched walk»(i) = b(i))",
			ByArith())
		totals := a.Have(
			"the total of two flows of the pinched map is the area along the pinched walk",
			Statement{
				Binders: "∀x y:(prod(num, num) → real).",
				Hypotheses: []string{
					"port_flow({c} ∪ V, «pinched map», port_boundary(s, «pinched walk»), x)",
					"port_flow({c} ∪ V, «pinched map», port_boundary(s, «pinched walk»), y)",
				},
				Conclusion: "port_total({c} ∪ V, x, y) = " +
					"port_area(s, λi:num. x(«pinched walk»(i)), λi:num. y(«pinched walk»(i)))",
			},
			Derive(func(sub *Argument) {
				x := sub.FixAs[Fun[portDart, Real]]("x")
				y := sub.FixAs[Fun[portDart, Real]]("y")
				given := sub.Conjuncts(
					sub.Assume(),
					"x is a flow of the pinched map",
					"and so is y")
				flowX, flowY := given[0], given[1]
				onX := sub.Conjuncts(
					GroupPremises(opened, pair, fresh, flowX, At(flow, V, σ, s, k, c, b, x)),
					"x is a flow of the old disk",
					"x balances at c",
					"x reverses across port 1 of c",
					"and across port 2")
				oldX, balanceX, reverse1X, reverse2X := onX[0], onX[1], onX[2], onX[3]
				onY := sub.Conjuncts(
					GroupPremises(opened, pair, fresh, flowY, At(flow, V, σ, s, k, c, b, y)),
					"y is a flow of the old disk",
					"y balances at c",
					"y reverses across port 1 of c",
					"and across port 2")
				oldY, balanceY, reverse1Y, reverse2Y := onY[0], onY[1], onY[2], onY[3]
				old := sub.Have(
					"on V the total is the old boundary area",
					"port_total(V, x, y) = port_area(s, λi:num. x(b(i)), λi:num. y(b(i)))",
					By(oldX, oldY, disk, port_map.PortDiskDef))
				atC := sub.Have(
					"the new vertex adds the area of its four ports to the total",
					"port_total({c} ∪ V, x, y) = "+
						"port_area(4, λi:num. x((c, i)), λi:num. y((c, i))) + port_total(V, x, y)",
					By(finiteV, fresh, At(port_surgery.PortTotalInsert, V, c, x, y)))
				xAtC := sub.TermAs[Fun[Nat, Real]]("λi:num. x((c, i))")
				yAtC := sub.TermAs[Fun[Nat, Real]]("λi:num. y((c, i))")
				sums := sub.Have(
					"the balance at c, port by port",
					"x((c, 0)) = -(x((c, 1)) + x((c, 2)) + x((c, 3))) ∧ "+
						"y((c, 0)) = -(y((c, 1)) + y((c, 2)) + y((c, 3)))",
					ByArith(balanceX, balanceY, At(real_sum.SumBelowFour, xAtC), At(real_sum.SumBelowFour, yAtC)))
				four := sub.Have(
					"so the area at c is the skew product of ports 3 and 0 plus that of its sewn ports",
					"port_area(4, λi:num. x((c, i)), λi:num. y((c, i))) = "+
						"x((c, 3)) * y((c, 0)) - y((c, 3)) * x((c, 0)) + (x((c, 1)) * y((c, 2)) - y((c, 1)) * x((c, 2)))",
					ByArith(sums, balanceX, balanceY, At(port_surgery.ClosedFourArea, xAtC, yAtC)))
				values := sub.Have(
					"the new walk reads ports 3 and 0 of c at k and k + 1, whose values sum as the old stubs'",
					"x(«pinched walk»(k)) = x((c, 3)) ∧ "+
						"x(«pinched walk»(k + 1)) = x((c, 0)) ∧ "+
						"y(«pinched walk»(k)) = y((c, 3)) ∧ "+
						"y(«pinched walk»(k + 1)) = y((c, 0)) ∧ "+
						"x((c, 3)) + x((c, 0)) = x(b(k)) + x(b(k + 1)) ∧ "+
						"y((c, 3)) + y((c, 0)) = y(b(k)) + y(b(k + 1))",
					ByArith(walk, sums, reverse1X, reverse2X, reverse1Y, reverse2Y))
				elsewhere := sub.Have(
					"off k and k + 1 the new walk reads the old stubs",
					Statement{
						Binders: "∀i:num.",
						Hypotheses: []string{
							"i < s",
							"¬(i = k)",
							"¬(i = k + 1)",
						},
						Conclusion: "x(«pinched walk»(i)) = x(b(i)) ∧ y(«pinched walk»(i)) = y(b(i))",
					},
					By(walk))
				change := sub.Have(
					"so the boundary area changes by the change of the pair's skew product",
					"port_area(s, λi:num. x(«pinched walk»(i)), λi:num. y(«pinched walk»(i))) = "+
						"port_area(s, λi:num. x(b(i)), λi:num. y(b(i))) + "+
						"(x((c, 3)) * y((c, 0)) - y((c, 3)) * x((c, 0))) - "+
						"(x(b(k)) * y(b(k + 1)) - y(b(k)) * x(b(k + 1)))",
					By(
						pair,
						elsewhere,
						values,
						At(
							port_surgery.AreaPairChange,
							s,
							k,
							sub.TermAs[Fun[Nat, Real]]("λi:num. x(b(i))"),
							sub.TermAs[Fun[Nat, Real]]("λi:num. y(b(i))"),
							sub.TermAs[Fun[Nat, Real]]("λi:num. x(«pinched walk»(i))"),
							sub.TermAs[Fun[Nat, Real]]("λi:num. y(«pinched walk»(i))"))))
				sub.Show(
					"the area at c is exactly that change",
					ByArith(atC, old, four, reverse1X, reverse2X, reverse1Y, reverse2Y, change))
			}))
		a.Show(
			"so the pinched map is a disk along the pinched walk",
			By(totals, port_map.PortDiskDef))
	})
}
