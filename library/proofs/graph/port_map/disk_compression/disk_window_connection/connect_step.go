package disk_window_connection

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/disk_value"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/port_map"
	"github.com/euc-ai/xugo/library/proofs/graph/simple_graph"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// ThreadStep — a part D of a disk window that σ keeps to itself, that no stub touches and whose
// vertex under a dart d is not reached from the first stub's vertex, threaded onto the first stub
// through a new vertex u, is a disk window on one vertex more whose tables stay within 2^h and
// whose boundary value over every alphabet from 2^h on is the old one, and which leaves fewer
// vertices unreached from its first stub: ThreadDisk, IndicatorTableWithin, ThreadReach and
// ThreadValue.
var ThreadStep = threadStepThm{family.Add(registry.ProofEntry{
	Name: "ThreadStep",
	Key:  "prop_3af61827432d0d1e",
	Build: family.Theorem(Statement{
		Binders: "∀V:set(num). " +
			"∀σ:(prod(num, num) → prod(num, num)). " +
			"∀s u:num. " +
			"∀b:(num → prod(num, num)). " +
			"∀h:num. " +
			"∀g:(num → (num → num) → int). " +
			"∀D:set(num). " +
			"∀d:prod(num, num).",
		Hypotheses: []string{
			"port_window(V, σ, s, b)",
			"port_disk(V, σ, s, b)",
			"disk_tables_within(V, h, g)",
			"0 < s",
			"u ∉ V",
			"D ⊆ V",
			"d ∈ port_darts(D)",
			"∀e:prod(num, num). e ∈ port_darts(D) ⇒ σ(e) ∈ port_darts(D)",
			"∀i:num. i < s ⇒ fst(b(i)) ∉ D",
			"¬graph_reachable(V, port_simple(σ), fst(b(0)), fst(d))",
		},
		Conclusion: "∃V':set(num). " +
			"∃σ':(prod(num, num) → prod(num, num)). " +
			"∃b':(num → prod(num, num)). " +
			"∃g':(num → (num → num) → int). " +
			"    port_window(V', σ', s, b') ∧ " +
			"    port_disk(V', σ', s, b') ∧ " +
			"    disk_tables_within(V', h, g') ∧ " +
			"    card(V') ≤ card(V) + 1 ∧ " +
			"    graph_unreached(V', port_simple(σ'), fst(b'(0))) < " +
			"    graph_unreached(V, port_simple(σ), fst(b(0))) ∧ " +
			"    (∀H:num. ∀y:(num → num). " +
			"        h ≤ H ⇒ " +
			"        disk_boundary_value(V', σ', s, b', H, g', y) = disk_boundary_value(V, σ, s, b, H, g, y))",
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
				"        g(v, z))"},
		},
	},
		func(
			a *Argument,
			V *Expr[Set[Nat]],
			σ *Arrow[portDart, portDart],
			s, u *Expr[Nat],
			b *Arrow[Nat, portDart],
			h *Expr[Nat],
			g *Arrow2[Nat, Fun[Nat, Nat], Int],
			D *Expr[Set[Nat]],
			d *Expr[portDart],
			window, disk, within, positive, fresh, inside, dart, closed, offD, missed Fact,
		) {
			zero := a.TermAs[Nat]("0")
			parts := a.Conjuncts(
				a.Unfolded(window, port_map.PortWindowDef),
				"σ is a port map on V",
				"its stubs are listed once each",
				"at open darts")
			mapped, opened := parts[0], parts[2]
			tables := a.Conjuncts(
				a.Unfolded(within, disk_value.DiskTablesWithinDef),
				"the tables are bounded by 2^h",
				"and vanish at labels from 2^h on")
			vanishing := tables[1]
			dartV := a.Have(
				"d is a dart of V, which holds D",
				"d ∈ port_darts(V)",
				By(dart, inside, port_map.PortDartsMonotone.At(D, V), set_basic.SubsetDef))
			noStub := a.Have(
				"and no stub, the stubs sitting at vertices off D",
				"d ∉ port_boundary(s, b)",
				By(dart, offD, port_map.PortDartMember.At(D, d), port_map.PortBoundaryMember.At(s, b, d)))
			a.Take(a.TermAs[Set[Nat]]("{u} ∪ V"))
			a.Take(a.TermAs[Fun[portDart, portDart]]("«threaded map»"))
			a.Take(a.TermAs[Fun[Nat, portDart]]("«threaded walk»"))
			a.Take(a.TermAs[Fun2[Nat, Fun[Nat, Nat], Int]]("«threaded tables»"))
			threaded := a.Have(
				"the threaded map is a disk window along the threaded walk",
				"port_window({u} ∪ V, «threaded map», s, «threaded walk») ∧ "+
					"port_disk({u} ∪ V, «threaded map», s, «threaded walk»)",
				By(window, disk, positive, fresh, inside, dart, closed, offD, ThreadDisk))
			indicated := a.Have(
				"the threaded tables stay within 2^h, u taking the indicator of a condition on its labels",
				"disk_tables_within({u} ∪ V, h, «threaded tables»)",
				By(
					within,
					At(
						disk_value.IndicatorTableWithin,
						V,
						u,
						h,
						g,
						a.TermAs[Fun[Fun[Nat, Nat], Bool]]("λz:(num → num). z(0) = z(1) ∧ z(2) = z(3)"))))
			size := a.Have(
				"the threading adds one vertex",
				"card({u} ∪ V) ≤ card(V) + 1",
				ByArith(
					mapped,
					port_map.PortMapFinite.At(V, σ),
					finite_set.FiniteSing.At(u),
					cardinality.CardSing.At(u),
					cardinality.CardUnionLe.At(a.TermAs[Set[Nat]]("{u}"), V)))
			first := a.Have(
				"the first stub is an open dart",
				"b(0) ∈ port_open(V, σ)",
				BySets(positive, opened, port_map.PortBoundaryMember.At(s, b, b.Apply(zero))))
			fewer := a.Have(
				"the threaded walk starts at u, from which fewer vertices are unreached",
				"graph_unreached({u} ∪ V, port_simple(«threaded map»), fst(«threaded walk»(0))) < "+
					"graph_unreached(V, port_simple(σ), fst(b(0)))",
				By(mapped, fresh, dartV, first, missed, At(ThreadReach, V, σ, u, d, b.Apply(zero)), pairs.Fst))
			value := a.Have(
				"and the boundary value over every alphabet from 2^h on is the old one",
				Statement{
					Binders:    "∀H:num. ∀y:(num → num).",
					Hypotheses: []string{"h ≤ H"},
					Conclusion: "disk_boundary_value({u} ∪ V, " +
						"    «threaded map», " +
						"    s, " +
						"    «threaded walk», " +
						"    H, " +
						"    «threaded tables», " +
						"    y) = " +
						"disk_boundary_value(V, σ, s, b, H, g, y)",
				},
				Derive(func(c *Argument) {
					H := c.FixAs[Nat]("H")
					y := c.FixAs[Fun[Nat, Nat]]("y")
					wide := c.Assume()
					c.Show(
						"the threading keeps the boundary value",
						By(
							window,
							positive,
							fresh,
							dartV,
							noStub,
							wide,
							vanishing,
							At(ThreadValue, V, σ, s, u, b, d, h, H, g, y)))
				}))
			a.Show(
				"so the threaded window is the step",
				By(threaded, indicated, size, fewer, value))
		}),
})}

// ConnectStep — a disk window with a vertex z not reached from the first stub's vertex has a
// window on one vertex more, with the same number of stubs, tables within the same width and the
// same boundary values, that leaves fewer vertices unreached from its first stub. With a new
// vertex off the finite V: where some stub's vertex is unreached, the least such stub index
// follows a stub whose vertex is reached, and the window is pinched between the two (PinchStep);
// where every stub's vertex is reached, the component of z is a part that σ keeps to itself and
// no stub touches, and it is threaded onto the first stub (ThreadStep).
var ConnectStep = connectStepThm{family.Add(registry.ProofEntry{
	Name: "ConnectStep",
	Key:  "prop_31c10a0e10c7b3e3",
	Build: family.Theorem(Statement{
		Binders: "∀V:set(num). " +
			"∀σ:(prod(num, num) → prod(num, num)). " +
			"∀s:num. " +
			"∀b:(num → prod(num, num)). " +
			"∀h:num. " +
			"∀g:(num → (num → num) → int). " +
			"∀z:num.",
		Hypotheses: []string{
			"port_window(V, σ, s, b)",
			"port_disk(V, σ, s, b)",
			"disk_tables_within(V, h, g)",
			"0 < s",
			"z ∈ V",
			"¬graph_reachable(V, port_simple(σ), fst(b(0)), z)",
		},
		Conclusion: "∃V':set(num). " +
			"∃σ':(prod(num, num) → prod(num, num)). " +
			"∃b':(num → prod(num, num)). " +
			"∃g':(num → (num → num) → int). " +
			"    port_window(V', σ', s, b') ∧ " +
			"    port_disk(V', σ', s, b') ∧ " +
			"    disk_tables_within(V', h, g') ∧ " +
			"    card(V') ≤ card(V) + 1 ∧ " +
			"    graph_unreached(V', port_simple(σ'), fst(b'(0))) < " +
			"    graph_unreached(V, port_simple(σ), fst(b(0))) ∧ " +
			"    (∀H:num. ∀y:(num → num). " +
			"        h ≤ H ⇒ " +
			"        disk_boundary_value(V', σ', s, b', H, g', y) = disk_boundary_value(V, σ, s, b, H, g, y))",
		Abbrev: Abbrev{
			{Name: "component", Text: "graph_component(V, port_simple(σ), z)"},
		},
	},
		func(
			a *Argument,
			V *Expr[Set[Nat]],
			σ *Arrow[portDart, portDart],
			s *Expr[Nat],
			b *Arrow[Nat, portDart],
			h *Expr[Nat],
			g *Arrow2[Nat, Fun[Nat, Nat], Int],
			z *Expr[Nat],
			window, disk, within, positive, vertex, missed Fact,
		) {
			graph := a.TermAs[Fun2[Nat, Nat, Bool]]("port_simple(σ)")
			mapped := a.Have(
				"σ is a port map on V",
				"port_map_on(V, σ)",
				By(window, port_map.PortWindowDef.At(V, σ, s, b)))
			c, fresh := a.ObtainAs[Nat](
				"a vertex c off V: a finite set of numbers misses two of them, and so one",
				"∃c:num. c ∉ V",
				By(Normalized, mapped, port_map.PortMapFinite.At(V, σ), num_segment.FiniteMissesTwo.At(V)))
			a.Cases(a.TermAs[Bool]("∃j:num. j < s ∧ ¬graph_reachable(V, port_simple(σ), fst(b(0)), fst(b(j)))"))
			a.When(
				"some stub's vertex is unreached: the window is pinched before the first such stub",
				func(d *Argument, some Fact) {
					_, least := d.ObtainAs[Nat](
						"the least stub index j whose vertex is unreached",
						"∃j:num. "+
							"    j < s ∧ "+
							"    ¬graph_reachable(V, port_simple(σ), fst(b(0)), fst(b(j))) ∧ "+
							"    (∀m:num. m < j ∧ m < s ⇒ graph_reachable(V, port_simple(σ), fst(b(0)), fst(b(m))))",
						By(
							some,
							nat_order.WellOrdering.At(d.TermAs[Set[Nat]](
								"λj:num. j < s ∧ ¬graph_reachable(V, port_simple(σ), fst(b(0)), fst(b(j)))"))))
					later := d.Have(
						"j is not 0, the first stub's vertex reaching itself",
						"¬(j = 0)",
						By(least, simple_graph.ReachableReflexive.At(V, graph, d.TermAs[Nat]("fst(b(0))"))))
					k, before := d.ObtainAs[Nat](
						"the stub index k before j",
						"∃k:num. j = k + 1",
						Witness(d.TermAs[Nat]("j - 1")),
						ByArith(later))
					pair := d.Have(
						"the vertex of b(k) is reached, k lying below j, and the vertex of b(k + 1) is not",
						"k + 1 < s ∧ "+
							"graph_reachable(V, port_simple(σ), fst(b(0)), fst(b(k))) ∧ "+
							"¬graph_reachable(V, port_simple(σ), fst(b(0)), fst(b(k + 1)))",
						ByArith(before, least))
					d.Show(
						"so the window pinched at k through c is the step",
						By(window, disk, within, fresh, pair, At(PinchStep, V, σ, s, k, c, b, h, g)))
				})
			a.Otherwise(
				"every stub's vertex is reached: the component of z is threaded onto the first stub",
				func(d *Argument, reached Fact) {
					part := d.TermAs[Set[Nat]]("«component»")
					inside := d.Have(
						"the component of z lies in V",
						"«component» ⊆ V",
						BySets(simple_graph.InComponent))
					dart := d.Have(
						"port 0 of z is a dart of it, z reaching itself",
						"(z, 0) ∈ port_darts(«component»)",
						By(
							vertex,
							port_map.PortDartAt.At(part, z, d.TermAs[Nat]("0")),
							simple_graph.InComponent.At(V, graph, z, z),
							simple_graph.ReachableReflexive.At(V, graph, z)))
					closed := d.Have(
						"σ keeps the darts of the component",
						"∀e:prod(num, num). e ∈ port_darts(«component») ⇒ σ(e) ∈ port_darts(«component»)",
						By(mapped, port_map.PortComponentClosed))
					offPart := d.Have(
						"no stub's vertex lies in it: z would reach that vertex, and the "+
							"first stub's vertex reaches it, so by symmetry z would be reached",
						"∀i:num. i < s ⇒ fst(b(i)) ∉ «component»",
						By(
							reached,
							mapped,
							vertex,
							missed,
							port_map.PortSimpleSymmetric.At(V, σ),
							simple_graph.InComponent,
							simple_graph.ReachableComponent,
							simple_graph.ReachableTransitive))
					missedDart := d.Have(
						"the vertex of the dart (z, 0) is z, which is unreached",
						"¬graph_reachable(V, port_simple(σ), fst(b(0)), fst((z, 0)))",
						By(missed, pairs.Fst))
					d.Show(
						"so the window threaded through c into the pair of (z, 0) is the step",
						By(
							window,
							disk,
							within,
							positive,
							fresh,
							inside,
							dart,
							closed,
							offPart,
							missedDart,
							At(ThreadStep, V, σ, s, c, b, h, g, part, d.TermAs[portDart]("(z, 0)"))))
				})
		}),
})}
