package kit_deck

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/certified_separator/certified_separator"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/certified_separator/panel_certificate"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/certified_separator/port_tree_label"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/disk_compression/disk_knit"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/disk_compression/knit_reset"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/disk_compression/knit_window"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/port_map"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/port_sparsity"
	"github.com/euc-ai/xugo/library/proofs/iterate/nat/nat_sum"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/registry"
)

// ConfigurationLayouts — a configuration of a deck cut by a separator is named apart, holds at most
// n terminals, crosses little, and every one of its parts has a layout: a window listing the part
// one-to-one, connected, of at most K vertices, with a leader whose name is the part of all its
// records, with stubs that are distinct openings, as many as the ports of its records whose socket
// joins two parts, joined inside itself off the stubs to reversed sockets, carrying the reverse of
// no stub's socket, lifting zero-sum lists along the stubs, and with a stub unless it holds a
// terminal. List the configuration T one-to-one on the numbers below its size: its balanced
// sockets are realized by a port map (ListedPortMap) with the one root of T (ListedCount), so the
// listing is an assembly. The knit makes it a connected disk whose terminal vertices are listed by
// n darts, hence at most n, and sparse with no slack (OpenDiskSparse); the guarantee names it apart
// and cuts it into clusters, crossing at most card(T)/a darts. A dart crosses exactly when its
// socket joins two parts, the own half naming the part of its vertex and the other half, through
// the join, the part across; counted vertex by vertex (DartCountByVertex), the crossing darts are
// the outer ports of the records of T. PartLayouts lays every part out on its window, whose stubs
// are its crossing darts, counted the same way; a window with no terminal misses the root, so it
// is short of the listing and has a stub.
var ConfigurationLayouts = configurationLayoutsThm{family.Add(registry.ProofEntry{
	Name: "ConfigurationLayouts",
	Key:  "prop_5790c4b2c3cd64c7",
	Reading: "R is the set of records of the deck, with terminals t (0 for none) and sockets " +
		"κ(j, p) at the ports p < 4; n is its number of terminals, name and part are the name " +
		"and the part the separator gives a record, and peer reads the part of a record off the " +
		"first half of each of its sockets. disk_cut is the cut guarantee for every assembly of " +
		"records, at the rate a and the cluster bound K. T is a set of records whose sockets " +
		"balance, with one root. «outer»(j) is the number of ports of j whose socket joins two " +
		"parts, and disk_layout(K, t, κ, name, part, peer, D, W, σ, k, c, f) says that the " +
		"window W with port map σ and stubs c(i), i < k, lays out the records D by f.",
	Build: family.Theorem(Statement{
		Binders: "∀R:set(A). " +
			"∀n:num. " +
			"∀t:(A → num). " +
			"∀κ:(A → num → prod(B, B)). " +
			"∀name part:(A → num). " +
			"∀peer:(B → num). " +
			"∀N a K:num. " +
			"∀T:set(A).",
		Hypotheses: []string{
			"finite(R)",
			"disk_knit(R, n, t, κ)",
			"∀j:A. ∀p:num. j ∈ R ∧ p < 4 ⇒ peer(fst(κ(j, p))) = part(j)",
			"disk_cut(R, t, κ, N, a, K, name, part)",
			"T ⊆ R",
			"disk_balanced(T, κ, λj:A. 1)",
			"card({j:A | j ∈ T ∧ t(j) = 1}) = 1",
		},
		Conclusion: "injective_on(T, name) ∧ " +
			"card({j:A | j ∈ T ∧ t(j) ≠ 0}) ≤ n ∧ " +
			"a * Σ_{j∈T} «outer»(j) ≤ card(T) ∧ " +
			"(∀r:A. " +
			"    r ∈ T ⇒ " +
			"    ∃W:set(num). " +
			"    ∃σ:(prod(num, num) → prod(num, num)). " +
			"    ∃k:num. " +
			"    ∃c:(num → prod(num, num)). " +
			"    ∃f:(num → A). " +
			"        disk_layout(K, t, κ, name, part, peer, {j:A | j ∈ T ∧ part(j) = part(r)}, W, σ, k, c, f))",
		Abbrev: Abbrev{
			// The entries are read by the proof's claims only: the listing of T on the numbers below
			// its size, the window of a part on it, and the darts whose socket joins two parts.
			{Name: "vertices", Text: "{i:num | i < card(T)}"},
			{Name: "part window", Text: "λf:(num → A). λr:A. {v:num | v ∈ «vertices» ∧ part(f(v)) = part(r)}"},
			{Name: "crossing", Text: "λf:(num → A). λd:prod(num, num). " +
				"    peer(fst(κ(f(fst(d)), snd(d)))) ≠ peer(snd(κ(f(fst(d)), snd(d))))"},
		},
	}, func(
		arg *Argument,
		R *Expr[Set[A]],
		n *Expr[Nat],
		t *Arrow[A, Nat],
		κ *Arrow2[A, Nat, Prod[B, B]],
		name, part *Arrow[A, Nat],
		peer *Arrow[B, Nat],
		N, a, K *Expr[Nat],
		T *Expr[Set[A]],
		finiteR, knit, own, guarantee, inside, balanced, oneRoot Fact,
	) {
		V := arg.TermAs[Set[Nat]]("«vertices»")
		size := arg.TermAs[Nat]("card(T)")
		outer := arg.TermAs[Fun[A, Nat]]("«outer»")
		finiteT := arg.Have(
			"T is finite",
			"finite(T)",
			By(finiteR, inside, finite_set.FiniteSubset.At(T, R)))
		e, enumeration := arg.ObtainAs[Fun[Nat, A]](
			"list T by the numbers below its size",
			"∃e:(num → A). "+
				"    (∀i:num. i < card(T) ⇒ e(i) ∈ T) ∧ "+
				"    (∀x:A. x ∈ T ⇒ ∃i:num. i < card(T) ∧ e(i) = x) ∧ "+
				"    injective_on(«vertices», e)",
			By(finiteT, num_segment.FiniteEnumeration.At(T)))
		listed := arg.Conjuncts(
			enumeration,
			"e runs in T",
			"it reaches every record of T",
			"and repeats none")
		runsInT, reachesAll := listed[0], listed[1]
		listing := arg.Have(
			"e lists T one-to-one",
			"bijective_on(«vertices», T, e)",
			Simp(Fwd(functions.BijectiveOnDef)),
			BySets(enumeration))
		finiteV := arg.Have(
			"the numbers below the size of T are finitely many",
			"finite(«vertices»)",
			By(num_segment.FiniteBelowStrict.At(size)))
		φ, realized := arg.ObtainAs[Fun[Prod[Nat, Nat], Prod[Nat, Nat]]](
			"the balanced sockets of T are realized on the listing by a port map φ (ListedPortMap)",
			"∃φ:(prod(num, num) → prod(num, num)). "+
				"    port_map_on(«vertices», φ) ∧ sockets_joined(«vertices», φ, e, κ)",
			By(finiteV, listing, balanced, disk_knit.ListedPortMap.At(V, e, κ, T)))
		wired := arg.Conjuncts(
			realized,
			"φ is a port map on the listing",
			"joining every dart to one carrying the reversed socket")
		portMap, joinedSockets := wired[0], wired[1]
		joined := arg.Unfolded(joinedSockets, disk_knit.SocketsJoinedDef)
		rootCount := arg.Have(
			"the listing has the one root of T",
			"card({v:num | v ∈ «vertices» ∧ t(e(v)) = 1}) = 1",
			By(
				finiteV,
				listing,
				oneRoot,
				disk_knit.ListedCount.At(V, e, T, arg.TermAs[Fun[A, Bool]]("λj:A. t(j) = 1"))))
		carried := arg.Have(
			"the listing carries records of R",
			"image(e, «vertices») ⊆ R",
			By(listing, functions.BijectiveOnDef, inside))
		assembly := arg.Have(
			"so the listing is an assembly of the knit, with exactly one root (KnitAssemblyRooted)",
			"knit_assembly(R, t, κ, «vertices», e, φ)",
			By(carried, portMap, joinedSockets, rootCount, disk_knit.KnitAssemblyRooted.At(R, t, κ, V, e, φ)))
		someRoot := arg.Have(
			"a root is listed",
			"{v:num | v ∈ «vertices» ∧ t(e(v)) = 1} ≠ ∅",
			ByArith(
				finiteV,
				rootCount,
				finite_set.FiniteRestrict.At(V, arg.TermAs[Fun[Nat, Bool]]("λv:num. t(e(v)) = 1")),
				cardinality.CardEqZero.At(arg.TermAs[Set[Nat]]("{v:num | v ∈ «vertices» ∧ t(e(v)) = 1}"))))
		_, atRoot := arg.ObtainAs[Nat](
			"at a vertex of the listing",
			"∃root:num. root ∈ «vertices» ∧ t(e(root)) = 1",
			BySets(someRoot))
		panel := arg.Have(
			"the knit makes the assembly a panel marked by its terminal labels",
			"port_panel(«vertices», φ, n, λv:num. t(e(v)))",
			By(
				knit,
				assembly,
				disk_knit.DiskKnitDef.At(R, n, t, κ),
				disk_knit.KnitDiskDef.At(n, t, κ, V, e, φ)))
		b, marks := arg.UnpackAs[Fun[Nat, Prod[Nat, Nat]]](
			arg.Unfolded(panel, panel_certificate.PortPanelDef),
			"b")
		disk := arg.Conjuncts(
			marks,
			"b lists the terminals in their order",
			"the listing is a patch",
			"and a disk")
		marked, isPatch, isDisk := disk[0], disk[1], disk[2]
		terminalsListed := arg.Conjuncts(
			arg.Unfolded(marked, panel_certificate.PortMarkedDef),
			"b lists the terminals in their order",
			"and every terminal vertex is listed by b")[1]
		patch := arg.Conjuncts(
			arg.Unfolded(isPatch, port_map.PortPatchDef),
			"φ is a port map",
			"the listing is connected",
			"there is a terminal",
			"b repeats none",
			"and the terminals are openings")
		connected, terminalsOpen := patch[1], patch[4]
		sparse := arg.Have(
			"a disk whose terminals are openings is sparse with no slack (OpenDiskSparse)",
			"port_sparse(«vertices», φ, 0)",
			By(portMap, terminalsOpen, isDisk, At(port_sparsity.OpenDiskSparse, V, φ, n, b)))
		cutAt := arg.Have(
			"and the listing is named apart below N and cut as the separator promises",
			"port_names(«vertices», N, λv:num. name(e(v))) ∧ "+
				"port_cut(«vertices», φ, a, K, λv:num. name(e(v)), λv:num. part(e(v)))",
			By(assembly, arg.Unfolded(guarantee, knit_reset.DiskCutDef).At(V, e, φ)))
		cut := arg.Conjuncts(
			arg.Simplified(cutAt, Fwd(port_tree_label.PortNamesDef), Fwd(certified_separator.PortCutDef)),
			"the names of the listing are one-to-one",
			"and below N",
			"its parts are clusters",
			"each with a leader",
			"and at most K vertices",
			"and they cross little on a sparse map")
		listingNamedApart, clusters, crossesLittle := cut[0], cut[2], cut[5]
		leaders := arg.Have(
			"each part of the listing has a leader and at most K vertices",
			Statement{
				Binders:    "∀u:num.",
				Hypotheses: []string{"u ∈ «vertices»"},
				Conclusion: "(∃v:num. v ∈ «vertices» ∧ name(e(v)) = part(e(u)) ∧ part(e(v)) = part(e(u))) ∧ " +
					"card({v:num | v ∈ «vertices» ∧ part(e(v)) = part(e(u))}) ≤ K",
			},
			By(cut[3], cut[4]))
		crossBound := arg.Have(
			"so a times the crossing darts of the listing is at most the size of T",
			"a * port_cross(«vertices», φ, λv:num. part(e(v))) ≤ card(T)",
			ByArith(crossesLittle.At(arg.TermAs[Nat]("0")), sparse, num_segment.CardBelowStrict.At(size)))
		terminalHalves := arg.Have(
			"the terminal vertices are the first halves of the n darts of b",
			"{v:num | v ∈ «vertices» ∧ t(e(v)) ≠ 0} ⊆ image(λi:num. fst(b(i)), {i:num | i < n})",
			BySets(terminalsListed, pairs.Fst))
		firstHalf := arg.TermAs[Fun[Nat, Nat]]("λi:num. fst(b(i))")
		belowN := arg.TermAs[Set[Nat]]("{i:num | i < n}")
		fewMarked := arg.Have(
			"so they are at most n",
			"card({v:num | v ∈ «vertices» ∧ t(e(v)) ≠ 0}) ≤ n",
			ByArith(
				terminalHalves,
				num_segment.FiniteBelowStrict.At(n),
				num_segment.CardBelowStrict.At(n),
				finite_set.FiniteImage.At(firstHalf, belowN),
				cardinality.CardImageLe.At(firstHalf, belowN),
				cardinality.CardSubset.At(
					arg.TermAs[Set[Nat]]("{v:num | v ∈ «vertices» ∧ t(e(v)) ≠ 0}"),
					arg.TermAs[Set[Nat]]("image(λi:num. fst(b(i)), {i:num | i < n})"))))
		terminals := arg.Have(
			"and T, listed one-to-one, holds as many terminals",
			"card({j:A | j ∈ T ∧ t(j) ≠ 0}) ≤ n",
			By(
				finiteV,
				listing,
				fewMarked,
				disk_knit.ListedCount.At(V, e, T, arg.TermAs[Fun[A, Bool]]("λj:A. t(j) ≠ 0"))))
		ownT := arg.Have(
			"the own half of a socket of a record of T names its part",
			"∀j:A. ∀p:num. j ∈ T ∧ p < 4 ⇒ peer(fst(κ(j, p))) = part(j)",
			BySets(own, inside))
		laid := arg.Conjuncts(
			GroupPremises(
				listing,
				portMap,
				connected,
				joined,
				ownT,
				listingNamedApart,
				clusters,
				leaders,
				knit_window.PartLayouts.At(V, φ, e, κ, name, part, peer, K, T)),
			"the names are one-to-one on T",
			"and every part of T is laid out by its window (PartLayouts)")
		namedApart, partsLaid := laid[0], laid[1]
		crossIff := arg.Have(
			"a dart of the listing has a socket joining two parts exactly when it crosses to another part",
			Statement{
				Binders:    "∀d:prod(num, num).",
				Hypotheses: []string{"d ∈ port_darts(«vertices»)"},
				Conclusion: "«crossing»(e, d) ⇔ part(e(fst(d))) ≠ part(e(fst(φ(d))))",
			},
			Derive(func(c *Argument) {
				d := c.FixAs[Prod[Nat, Nat]]("d")
				dart := c.Assume()
				ends := c.Have(
					"d and the dart φ joins it to are ports below 4 of vertices of the listing",
					"fst(d) ∈ «vertices» ∧ snd(d) < 4 ∧ fst(φ(d)) ∈ «vertices» ∧ snd(φ(d)) < 4",
					By(dart, portMap, port_map.PortMapOnDef.At(V, φ), port_map.PortDartMember))
				records := c.Have(
					"whose records lie in T",
					"e(fst(d)) ∈ T ∧ e(fst(φ(d))) ∈ T",
					BySets(ends, runsInT))
				c.Show(
					"the own half names the part of the vertex of d and the other "+
						"half, the own half across, the part of the vertex across",
					By(ends, records, ownT, joined.At(d), dart, pairs.PairSwapDef, pairs.Fst, pairs.Snd))
			}))
		crossingSet := arg.Have(
			"so the crossing darts are the darts whose socket joins two parts",
			"{d:prod(num, num) | d ∈ port_darts(«vertices») ∧ part(e(fst(d))) ≠ part(e(fst(φ(d))))} = "+
				"{d:prod(num, num) | d ∈ port_darts(«vertices») ∧ «crossing»(e, d)}",
			BySets(crossIff))
		crossNumber := arg.Have(
			"and the crossing number counts them",
			"port_cross(«vertices», φ, λv:num. part(e(v))) = "+
				"card({d:prod(num, num) | d ∈ port_darts(«vertices») ∧ «crossing»(e, d)})",
			By(crossingSet, port_map.PortCrossDef.At(V, φ, arg.TermAs[Fun[Nat, Nat]]("λv:num. part(e(v))"))))
		crossingOf := arg.TermAs[Fun[Prod[Nat, Nat], Bool]]("λd:prod(num, num). «crossing»(e, d)")
		byVertex := arg.Simplified(
			arg.Have(
				"counted vertex by vertex, they are the outer ports of the listed records (DartCountByVertex)",
				"card({d:prod(num, num) | d ∈ port_darts(«vertices») ∧ «crossing»(e, d)}) = "+
					"Σ_{u∈«vertices»} card({p:num | p < 4 ∧ «crossing»(e, (u, p))})",
				By(finiteV, At(port_map.DartCountByVertex, V, crossingOf))),
			Fwd(pairs.Fst),
			Fwd(pairs.Snd))
		overT := arg.Have(
			"the outer ports of T are those of its listing, T being listed one-to-one",
			"Σ_{j∈T} «outer»(j) = Σ_{u∈«vertices»} «outer»(e(u))",
			By(
				listing,
				functions.BijectiveOnDef,
				nat_sum.Image.At(V, e, outer),
				functions.ComposeApply.At(outer, e)))
		crossing := arg.Have(
			"so a times the outer ports of T is at most its size",
			"a * Σ_{j∈T} «outer»(j) ≤ card(T)",
			ByArith(crossBound, crossNumber, byVertex, overT))
		arg.Show(
			"the configuration is named apart, holds at most n "+
				"terminals, crosses little, and its parts are laid out",
			SplitConjAll(
				Case(
					"the names are one-to-one on T",
					By(namedApart)),
				Case(
					"T holds at most n terminals",
					By(terminals)),
				Case(
					"a times its outer ports is at most its size",
					By(crossing)),
				Case(
					"the part of a record r of T is laid out on its window, cut at its stubs, by the listing",
					Derive(func(c *Argument) {
						r := c.FixAs[A]("r")
						inT := c.Assume()
						W := c.TermAs[Set[Nat]]("«part window»(e, r)")
						inner := c.TermAs[Fun[Prod[Nat, Nat], Prod[Nat, Nat]]]("port_internal(«part window»(e, r), φ)")
						s, ξ, layout := c.Unpack2As[Nat, Fun[Nat, Prod[Nat, Nat]]](
							GroupPremises(inT, partsLaid.At(r)),
							"s",
							"ξ")
						window := c.Conjuncts(
							layout,
							"the window lists the part of r one-to-one",
							"it has at most K vertices",
							"a leader names the part of all of them",
							"cut at the darts leaving it, it is a window of its records",
							"its stubs are the darts leaving it",
							"a dart is a stub exactly when its socket joins two parts",
							"and a window short of the listing has a stub")
						listsPart, windowRecords := window[0], window[3]
						stubIffCrossing, shortHasStub := window[5], window[6]
						windowClauses := c.Conjuncts(
							c.Unfolded(windowRecords, knit_window.DiskWindowDef),
							"it is a window of the port map with the stubs ξ",
							"connected",
							"joined inside itself off the stubs to reversed sockets",
							"carrying the reverse of no stub's socket",
							"and lifting zero-sum lists along the stubs")
						portWindow := c.Conjuncts(
							c.Unfolded(windowClauses[0], port_map.PortWindowDef),
							"cut at the darts leaving it, it is a port map",
							"ξ lists the stubs once each",
							"and they are openings")
						innerMap, stubsApart, stubsOpen := portWindow[0], portWindow[1], portWindow[2]
						held := c.Have(
							"the window holds the vertex listing r",
							"«part window»(e, r) ≠ ∅",
							BySets(reachesAll, inT))
						stubbed := c.Have(
							"a window with no terminal has a stub",
							"(∀u:num. u ∈ «part window»(e, r) ⇒ t(e(u)) = 0) ⇒ 0 < s",
							Derive(func(g *Argument) {
								free := g.Assume()
								outside := g.Have(
									"the root vertex is no vertex of it",
									"root ∉ «part window»(e, r)",
									ByArith(atRoot, free))
								short := g.Have(
									"so it is short of the listing",
									"«part window»(e, r) ≠ «vertices»",
									BySets(atRoot, outside))
								g.Show(
									"and is left by a stub",
									By(shortHasStub, short))
							}))
						finiteW := c.Have(
							"the window is finite",
							"finite(«part window»(e, r))",
							By(innerMap, port_map.PortMapFinite.At(W, inner)))
						stubs := c.Have(
							"the stubs are the darts of the window whose socket joins two parts",
							"port_boundary(s, ξ) = {d:prod(num, num) | d ∈ port_darts(«part window»(e, r)) ∧ «crossing»(e, d)}",
							BySets(stubIffCrossing, stubsOpen, port_map.PortOpenDef.At(W, inner)))
						listedOnce := c.Have(
							"listed once each, they are s",
							"card(port_boundary(s, ξ)) = s",
							By(
								stubsApart,
								port_map.PortBoundaryDef.At(s, ξ),
								num_segment.FiniteBelowStrict.At(s),
								num_segment.CardBelowStrict.At(s),
								cardinality.CardImageInj.At(ξ, c.TermAs[Set[Nat]]("{j:num | j < s}"))))
						counted := c.Simplified(
							c.Have(
								"counted vertex by vertex, such darts are the outer ports of the records of the window",
								"card({d:prod(num, num) | d ∈ port_darts(«part window»(e, r)) ∧ «crossing»(e, d)}) = "+
									"Σ_{u∈«part window»(e, r)} card({p:num | p < 4 ∧ «crossing»(e, (u, p))})",
								By(finiteW, At(port_map.DartCountByVertex, W, crossingOf))),
							Fwd(pairs.Fst),
							Fwd(pairs.Snd))
						stubCount := c.Have(
							"so the stubs are as many as the outer ports of the records of the window",
							"s = Σ_{u∈«part window»(e, r)} «outer»(e(u))",
							By(stubs, listedOnce, counted))
						c.Take(W)
						c.Take(inner)
						c.Take(s)
						c.Take(ξ)
						c.Take(e)
						c.Show(
							"the window, its port map, its stubs and the listing are a layout of the part of r",
							Unfold(knit_window.DiskLayoutDef),
							By(held, windowRecords, listsPart, window[1], window[2], stubbed, stubCount))
					}))))
	}),
})}
