package disk_window_connection

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/disk_compression/catalog_round"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/disk_compression/disk_gluing"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/disk_value"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/port_map"
	"github.com/euc-ai/xugo/library/proofs/graph/simple_graph"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// ConnectWindow — a disk window with a stub, at most n of whose vertices the first stub's vertex
// does not reach, becomes a connected disk window on at most n vertices more: the same number of
// stubs, tables still within 2^h, and the same boundary value over every alphabet from 2^h on.
// Induction on n, the window general. A window that reaches every vertex is connected as it
// stands, the graph of a port map being symmetric. A window that misses at most n + 1 vertices is
// at most one connectivity step (ConnectStep) from one that misses at most n, on at most one vertex
// more and with the same boundary values, which the induction hypothesis connects.
var ConnectWindow = connectWindowThm{family.Add(registry.ProofEntry{
	Name: "ConnectWindow",
	Key:  "prop_62cedf16595e194b",
	Reading: "V is the vertex set of a window, σ its port map, b the list of its s stubs " +
		"and g its tables; n bounds the number of vertices that no walk of the window's graph " +
		"joins to the vertex of the first stub b(0). The connected window has new vertices, " +
		"map, stubs and tables, and the same number s of stubs. The stub is needed: it names " +
		"the vertex the count is taken from, and it makes the window nonempty.",
	Build: family.Theorem(Statement{
		Binders: "∀n:num. " +
			"∀V:set(num). " +
			"∀σ:(prod(num, num) → prod(num, num)). " +
			"∀s:num. " +
			"∀b:(num → prod(num, num)). " +
			"∀h:num. " +
			"∀g:(num → (num → num) → int).",
		Hypotheses: []string{
			"port_window(V, σ, s, b)",
			"port_disk(V, σ, s, b)",
			"disk_tables_within(V, h, g)",
			"0 < s",
			"graph_unreached(V, port_simple(σ), fst(b(0))) ≤ n",
		},
		Conclusion: "∃V':set(num). " +
			"∃σ':(prod(num, num) → prod(num, num)). " +
			"∃b':(num → prod(num, num)). " +
			"∃g':(num → (num → num) → int). " +
			"    V' ≠ ∅ ∧ " +
			"    graph_connected(V', port_simple(σ')) ∧ " +
			"    card(V') ≤ card(V) + n ∧ " +
			"    port_window(V', σ', s, b') ∧ " +
			"    port_disk(V', σ', s, b') ∧ " +
			"    disk_tables_within(V', h, g') ∧ " +
			"    (∀H:num. ∀y:(num → num). " +
			"        h ≤ H ⇒ " +
			"        disk_boundary_value(V', σ', s, b', H, g', y) = disk_boundary_value(V, σ, s, b, H, g, y))",
	}, func(a *Argument) {
		a.Induct("n")
		a.Base(
			"a window that reaches every vertex is connected as it stands",
			func(b *Argument) {
				V := b.FixAs[Set[Nat]]("V")
				σ := b.FixAs[Fun[portDart, portDart]]("σ")
				s := b.FixAs[Nat]("s")
				stubs := b.FixAs[Fun[Nat, portDart]]("b")
				b.FixAs[Nat]("h")
				g := b.FixAs[Fun2[Nat, Fun[Nat, Nat], Int]]("g")
				given := b.Conjuncts(
					b.Assume(),
					"σ is a window on V",
					"the window is a disk",
					"its tables lie within 2^h",
					"there is a stub",
					"at most 0 vertices are unreached from the first stub's")
				window, disk, within, positive, count := given[0], given[1], given[2], given[3], given[4]
				parts := b.Conjuncts(
					b.Unfolded(window, port_map.PortWindowDef),
					"σ is a port map on V",
					"its stubs are listed once each",
					"at open darts")
				mapped, opened := parts[0], parts[2]
				graph := b.TermAs[Fun2[Nat, Nat, Bool]]("port_simple(σ)")
				root := b.Have(
					"the first stub sits at a vertex of V",
					"fst(b(0)) ∈ V",
					By(positive, opened, port_map.PortBoundaryOpenStub.At(V, σ, s, b.TermAs[Nat]("0"), stubs)))
				none := b.Have(
					"the set of unreached vertices, finite and of size 0, is empty",
					"{v:num | v ∈ V ∧ ¬graph_reachable(V, port_simple(σ), fst(b(0)), v)} = ∅",
					ByArith(
						mapped,
						count,
						port_map.PortMapFinite.At(V, σ),
						simple_graph.GraphUnreachedDef.At(V, graph, b.TermAs[Nat]("fst(b(0))")),
						finite_set.FiniteRestrict,
						cardinality.CardEqZero))
				reached := b.Have(
					"so the first stub's vertex reaches every vertex",
					"∀v:num. v ∈ V ⇒ graph_reachable(V, port_simple(σ), fst(b(0)), v)",
					BySets(none))
				connected := b.Have(
					"and any two vertices are joined through it, the graph of a port map being symmetric",
					"graph_connected(V, port_simple(σ))",
					By(
						mapped,
						root,
						reached,
						port_map.PortSimpleSymmetric.At(V, σ),
						simple_graph.ConnectedDef.At(V, graph),
						simple_graph.ReachableComponent,
						simple_graph.ReachableTransitive))
				nonempty := b.Have(
					"V has a vertex",
					"V ≠ ∅",
					BySets(root))
				b.Take(V)
				b.Take(σ)
				b.Take(stubs)
				b.Take(g)
				b.Show(
					"so the window itself serves, with no vertex added",
					By(nonempty, connected, nat_order.LessEqAdd, window, disk, within))
			})
		a.Step(
			"a window that misses at most n + 1 vertices is at most one step from one that misses at most n",
			func(b *Argument, ih Fact) {
				V := b.FixAs[Set[Nat]]("V")
				σ := b.FixAs[Fun[portDart, portDart]]("σ")
				s := b.FixAs[Nat]("s")
				stubs := b.FixAs[Fun[Nat, portDart]]("b")
				h := b.FixAs[Nat]("h")
				g := b.FixAs[Fun2[Nat, Fun[Nat, Nat], Int]]("g")
				given := b.Conjuncts(
					b.Assume(),
					"σ is a window on V",
					"the window is a disk",
					"its tables lie within 2^h",
					"there is a stub",
					"at most n + 1 vertices are unreached from the first stub's")
				window, disk, within, positive, count := given[0], given[1], given[2], given[3], given[4]
				V1, σ1, b1, g1, stepped := b.Obtain4As[
					Set[Nat],
					Fun[portDart, portDart],
					Fun[Nat, portDart],
					Fun2[Nat, Fun[Nat, Nat], Int]](
					"after at most one connectivity step the window misses at most n vertices",
					"∃V₁:set(num). "+
						"∃σ₁:(prod(num, num) → prod(num, num)). "+
						"∃b₁:(num → prod(num, num)). "+
						"∃g₁:(num → (num → num) → int). "+
						"    port_window(V₁, σ₁, s, b₁) ∧ "+
						"    port_disk(V₁, σ₁, s, b₁) ∧ "+
						"    disk_tables_within(V₁, h, g₁) ∧ "+
						"    card(V₁) ≤ card(V) + 1 ∧ "+
						"    graph_unreached(V₁, port_simple(σ₁), fst(b₁(0))) ≤ n ∧ "+
						"    (∀H:num. ∀y:(num → num). "+
						"        h ≤ H ⇒ "+
						"        disk_boundary_value(V₁, σ₁, s, b₁, H, g₁, y) = disk_boundary_value(V, σ, s, b, H, g, y))",
					Derive(func(c *Argument) {
						c.Cases(c.TermAs[Bool]("∃z:num. z ∈ V ∧ ¬graph_reachable(V, port_simple(σ), fst(b(0)), z)"))
						c.When(
							"an unreached vertex calls for a connectivity step, which leaves fewer unreached",
							func(d *Argument, some Fact) {
								z, unreached := d.UnpackAs[Nat](some, "z")
								W, τ, β, t, step := d.Unpack4As[
									Set[Nat],
									Fun[portDart, portDart],
									Fun[Nat, portDart],
									Fun2[Nat, Fun[Nat, Nat], Int]](
									GroupPremises(window, disk, within, positive, unreached, At(ConnectStep, V, σ, s, stubs, h, g, z)),
									"W",
									"τ",
									"β",
									"t")
								after := d.Conjuncts(
									step,
									"τ is a window on W",
									"the new window is a disk",
									"its tables lie within 2^h",
									"it has at most one vertex more",
									"it leaves fewer vertices unreached",
									"and its boundary value over every alphabet from 2^h on is the old one")
								stepWindow, stepDisk, stepWithin, stepSize, fewer, stepValue :=
									after[0], after[1], after[2], after[3], after[4], after[5]
								few := d.Have(
									"fewer than at most n + 1 is at most n",
									"graph_unreached(W, port_simple(τ), fst(β(0))) ≤ n",
									ByArith(fewer, count))
								d.Take(W)
								d.Take(τ)
								d.Take(β)
								d.Take(t)
								d.Show(
									"so the stepped window serves",
									By(stepWindow, stepDisk, stepWithin, stepSize, few, stepValue))
							})
						c.Otherwise(
							"with no vertex unreached the window serves as it stands",
							func(d *Argument, all Fact) {
								none := d.Have(
									"the set of unreached vertices is empty",
									"{v:num | v ∈ V ∧ ¬graph_reachable(V, port_simple(σ), fst(b(0)), v)} = ∅",
									BySets(all))
								few := d.Have(
									"so its size is 0, at most n",
									"graph_unreached(V, port_simple(σ), fst(b(0))) ≤ n",
									ByArith(
										none,
										cardinality.CardClauses,
										simple_graph.GraphUnreachedDef.At(
											V,
											d.TermAs[Fun2[Nat, Nat, Bool]]("port_simple(σ)"),
											d.TermAs[Nat]("fst(b(0))"))))
								d.Take(V)
								d.Take(σ)
								d.Take(stubs)
								d.Take(g)
								d.Show(
									"with no vertex added and the same boundary values",
									By(window, disk, within, nat_order.LessEqAdd, few))
							})
					}))
				next := b.Conjuncts(
					stepped,
					"σ₁ is a window on V₁",
					"the stepped window is a disk",
					"its tables lie within 2^h",
					"it has at most one vertex more than V",
					"it misses at most n vertices",
					"and its boundary value over every alphabet from 2^h on is the old one")
				nextWindow, nextDisk, nextWithin, nextSize, nextCount, nextValue :=
					next[0], next[1], next[2], next[3], next[4], next[5]
				Vʹ, σʹ, bʹ, gʹ, joined := b.Unpack4As[
					Set[Nat],
					Fun[portDart, portDart],
					Fun[Nat, portDart],
					Fun2[Nat, Fun[Nat, Nat], Int]](
					GroupPremises(nextWindow, nextDisk, nextWithin, positive, nextCount, ih.At(V1, σ1, s, b1, h, g1)),
					"V'",
					"σ'",
					"b'",
					"g'")
				final := b.Conjuncts(
					joined,
					"the connected window has a vertex",
					"it is connected",
					"it has at most n vertices more than V₁",
					"σ' is a window on V'",
					"it is a disk",
					"its tables lie within 2^h",
					"and its boundary value over every alphabet from 2^h on is the stepped window's")
				nonempty, connected, finalSize, finalWindow := final[0], final[1], final[2], final[3]
				finalDisk, finalWithin, finalValue := final[4], final[5], final[6]
				size := b.Have(
					"it has at most n + 1 vertices more than V",
					"card(V') ≤ card(V) + suc(n)",
					ByArith(finalSize, nextSize))
				value := b.Have(
					"and its boundary value is the old one, through the stepped window's",
					Statement{
						Binders:    "∀H:num. ∀y:(num → num).",
						Hypotheses: []string{"h ≤ H"},
						Conclusion: "disk_boundary_value(V', σ', s, b', H, g', y) = " +
							"disk_boundary_value(V, σ, s, b, H, g, y)",
					},
					By(finalValue, nextValue))
				b.Take(Vʹ)
				b.Take(σʹ)
				b.Take(bʹ)
				b.Take(gʹ)
				b.Show(
					"so the connected window of the stepped one serves",
					By(nonempty, connected, size, finalWindow, finalDisk, finalWithin, value))
			})
	}),
})}

// ConnectedAlternatives — under the crossing rule there is a margin M past which every pair of wide
// windows L, H has a width W from which the small windows expand (disk_patch_expands): each part
// with tables within 2^w becomes at most 2^(2w) nonempty connected disk windows on at most 9s
// vertices whose scaled boundary values sum to the part's. Each alternative of PatchAlternatives is
// a disk window on at most 3s vertices whose tables lie within its own width, 1000w in the calm
// window and 1000(K + 1)w elsewhere. ConnectWindow at that width, and at n the number of its
// vertices, gives a connected window on at most 6s vertices, its tables within the same width and
// so within the wide one (DiskTablesWithinWiden), with the same boundary value over the wide
// alphabet; the exponents are kept and the two sums agree term by term.
var ConnectedAlternatives = connectedAlternativesThm{family.Add(registry.ProofEntry{
	Name: "ConnectedAlternatives",
	Key:  "prop_5ae0ad6cffd64410",
	Reading: "K bounds the size of a part, M is the margin of the exponent " +
		"windows and W the width from which the parts expand; the calm window of " +
		"exponents is (−(L − M)w, Hw). The expansion is PatchAlternatives' with every " +
		"alternative nonempty and connected and the vertex bound 3s raised to 9s.",
	Build: family.Theorem(Statement{
		Binders: "∀K:num.",
		Hypotheses: []string{
			"disk_crossing_rule",
			"0 < K",
		},
		Conclusion: "∃M:num. " +
			"    0 < M ∧ (∀L H:num. 2 * M < L ∧ 2 * M < H ⇒ ∃W:num. disk_patch_expands(K, M, L, H, W))",
	}, func(a *Argument, K *Expr[Nat], rule, positive Fact) {
		M, margin := a.UnpackAs[Nat](
			GroupPremises(rule, positive, At(disk_gluing.PatchAlternatives, K)), "M")
		patch := a.Conjuncts(
			margin,
			"M is positive",
			"every pair of windows wider than 2M has a width past which each part expands into alternatives")
		marginPositive, patches := patch[0], patch[1]
		a.Take(M)
		a.Show(
			"the M of the patch alternatives serves",
			SplitConj(
				Case(
					"M is positive",
					By(marginPositive)),
				Case(
					"past the width of a pair of wide windows each part expands into connected alternatives",
					Derive(func(b *Argument) {
						L := b.FixAs[Nat]("L")
						H := b.FixAs[Nat]("H")
						wide := b.Assume()
						W, expand := b.UnpackAs[Nat](GroupPremises(wide, patches.At(L, H)), "W")
						b.Take(W)
						b.Show(
							"from the width W of the patch alternatives the parts expand into connected ones",
							Unfold(catalog_round.DiskPatchExpandsDef),
							Derive(func(pd *Argument) {
								w := pd.FixAs[Nat]("w")
								U := pd.FixAs[Set[Nat]]("U")
								τ := pd.FixAs[Fun[portDart, portDart]]("τ")
								s := pd.FixAs[Nat]("s")
								stubs := pd.FixAs[Fun[Nat, portDart]]("b")
								f := pd.FixAs[Fun2[Nat, Fun[Nat, Nat], Int]]("f")
								part := pd.Assume()
								hasStub := pd.Conjuncts(
									part,
									"w is past W",
									"τ is a window on U",
									"of at most K vertices",
									"the part has a stub",
									"and its tables lie within 2^w")[3]
								m, counted := pd.ObtainAs[Nat](
									"the patch alternatives of the part, their number first",
									"∃m:num. "+
										"    m ≤ 2 ^ (2 * w) ∧ "+
										"    (∃V:(num → set(num)). "+
										"    ∃σ:(num → prod(num, num) → prod(num, num)). "+
										"    ∃c:(num → num → prod(num, num)). "+
										"    ∃g:(num → num → (num → num) → int). "+
										"    ∃e:(num → int). "+
										"        (∀i:num. "+
										"            i < m ⇒ "+
										"            port_window(V(i), σ(i), s, c(i)) ∧ "+
										"            card(V(i)) ≤ 3 * s ∧ "+
										"            port_disk(V(i), σ(i), s, c(i)) ∧ "+
										"            -int_of_num(L * w) ≤ e(i) ∧ "+
										"            e(i) ≤ int_of_num((H + M) * w) ∧ "+
										"            disk_tables_within(V(i), 1000 * (K + 1) * w, g(i)) ∧ "+
										"            (-int_of_num((L - M) * w) < e(i) ∧ e(i) < int_of_num(H * w) ⇒ "+
										"                disk_tables_within(V(i), 1000 * w, g(i)))) ∧ "+
										"        (∀y:(num → num). "+
										"            real_of_int(disk_boundary_value(U, τ, s, b, 1000 * (K + 1) * w, f, y)) = "+
										"            Σ_{i<m} real_zpow(&2, e(i)) * "+
										"            real_of_int(disk_boundary_value(V(i), σ(i), s, c(i), 1000 * (K + 1) * w, g(i), y))))",
									By(part, expand.At(w, U, τ, s, stubs, f)))
								patched := pd.Conjuncts(
									counted,
									"there are at most 2^(2w) alternatives",
									"which are disk windows that expand the part's boundary value")
								count, families := patched[0], patched[1]
								_, _, _, _, e, windowed := pd.Unpack5As[
									Fun[Nat, Set[Nat]],
									Fun2[Nat, portDart, portDart],
									Fun2[Nat, Nat, portDart],
									Fun3[Nat, Nat, Fun[Nat, Nat], Int],
									Fun[Nat, Int]](
									families,
									"V",
									"σ",
									"c",
									"g",
									"e")
								pieces := pd.Conjuncts(
									windowed,
									"each a disk window within its width, its exponent in the window",
									"and they expand the part's boundary value over the wide alphabet")
								windows, expands := pieces[0], pieces[1]
								connect := pd.Have(
									"each alternative has a connected window with the same boundary value over the wide alphabet",
									Statement{
										Binders:    "∀i:num.",
										Hypotheses: []string{"i < m"},
										Conclusion: "∃V':set(num). " +
											"∃σ':(prod(num, num) → prod(num, num)). " +
											"∃b':(num → prod(num, num)). " +
											"∃g':(num → (num → num) → int). " +
											"    V' ≠ ∅ ∧ " +
											"    port_window(V', σ', s, b') ∧ " +
											"    graph_connected(V', port_simple(σ')) ∧ " +
											"    card(V') ≤ 9 * s ∧ " +
											"    port_disk(V', σ', s, b') ∧ " +
											"    disk_tables_within(V', 1000 * (K + 1) * w, g') ∧ " +
											"    (-int_of_num((L - M) * w) < e(i) ∧ e(i) < int_of_num(H * w) ⇒ " +
											"        disk_tables_within(V', 1000 * w, g')) ∧ " +
											"    (∀y:(num → num). " +
											"        disk_boundary_value(V', σ', s, b', 1000 * (K + 1) * w, g', y) = " +
											"        disk_boundary_value(V(i), σ(i), s, c(i), 1000 * (K + 1) * w, g(i), y))",
									},
									Derive(func(c *Argument) {
										i := c.FixAs[Nat]("i")
										index := c.Assume()
										piece := c.Conjuncts(
											GroupPremises(index, windows.At(i)),
											"σ(i) is a window on V(i)",
											"on at most 3s vertices",
											"the alternative is a disk",
											"its exponent is at least −Lw",
											"and at most (H + M)w",
											"its tables lie within the wide width",
											"and within the narrow width in the calm window")
										pieceWindow, pieceSize, pieceDisk := piece[0], piece[1], piece[2]
										wideWithin, calmNarrow := piece[5], piece[6]
										width, widthDef := c.LetAs[Nat](
											"width",
											"COND(-int_of_num((L - M) * w) < e(i) ∧ e(i) < int_of_num(H * w), 1000 * w, 1000 * (K + 1) * w)")
										atWidth := c.Have(
											"the alternative's tables lie within its width, narrow in the calm window and wide elsewhere",
											"disk_tables_within(V(i), width, g(i)) ∧ "+
												"width ≤ 1000 * (K + 1) * w ∧ "+
												"(-int_of_num((L - M) * w) < e(i) ∧ e(i) < int_of_num(H * w) ⇒ width = 1000 * w)",
											Derive(func(d *Argument) {
												d.Cases(d.TermAs[Bool]("-int_of_num((L - M) * w) < e(i) ∧ e(i) < int_of_num(H * w)"))
												d.When(
													"in the calm window the width is the narrow one",
													func(g *Argument, calm Fact) {
														narrow := g.Have(
															"the width is 1000w, below the wide one",
															"width = 1000 * w ∧ 1000 * w ≤ 1000 * (K + 1) * w",
															ByArith(widthDef, calm))
														g.Show(
															"where the tables lie within the narrow width",
															By(calmNarrow, calm, narrow))
													})
												d.Otherwise(
													"outside it the width is the wide one",
													func(g *Argument, outside Fact) {
														wideWidth := g.Have(
															"the width is 1000(K + 1)w",
															"width = 1000 * (K + 1) * w",
															By(outside, widthDef))
														g.Show(
															"where the tables lie within the wide width",
															By(outside, wideWithin, wideWidth, nat_order.LessEqRefl))
													})
											}))
										within := c.Conjuncts(
											atWidth,
											"the tables lie within the width",
											"the width is at most the wide one",
											"and is the narrow one in the calm window")
										widthWithin, widthBelow, widthNarrow := within[0], within[1], within[2]
										Vi := c.TermAs[Set[Nat]]("V(i)")
										σi := c.TermAs[Fun[portDart, portDart]]("σ(i)")
										ci := c.TermAs[Fun[Nat, portDart]]("c(i)")
										finite := c.Have(
											"V(i) is finite",
											"finite(V(i))",
											By(pieceWindow, port_map.PortWindowDef.At(Vi, σi, s, ci), port_map.PortMapFinite.At(Vi, σi)))
										unreached := c.TermAs[Set[Nat]](
											"{v:num | v ∈ V(i) ∧ ¬graph_reachable(V(i), port_simple(σ(i)), fst(c(i, 0)), v)}")
										few := c.Have(
											"at most card(V(i)) of its vertices are unreached, all of them lying in V(i)",
											"graph_unreached(V(i), port_simple(σ(i)), fst(c(i, 0))) ≤ card(V(i))",
											By(
												finite,
												simple_graph.GraphUnreachedDef.At(
													Vi,
													c.TermAs[Fun2[Nat, Nat, Bool]]("port_simple(σ(i))"),
													c.TermAs[Nat]("fst(c(i, 0))")),
												set_basic.SubsetDef,
												cardinality.CardSubset.At(unreached, Vi)))
										Q, ρ, β, t, joined := c.Unpack4As[
											Set[Nat],
											Fun[portDart, portDart],
											Fun[Nat, portDart],
											Fun2[Nat, Fun[Nat, Nat], Int]](
											GroupPremises(
												pieceWindow,
												pieceDisk,
												widthWithin,
												hasStub,
												few,
												At(
													ConnectWindow,
													c.TermAs[Nat]("card(V(i))"),
													Vi,
													σi,
													s,
													ci,
													width,
													c.TermAs[Fun2[Nat, Fun[Nat, Nat], Int]]("g(i)"))),
											"Q",
											"ρ",
											"β",
											"t")
										linked := c.Conjuncts(
											joined,
											"the connected window has a vertex",
											"it is connected",
											"it has at most card(V(i)) vertices more than V(i)",
											"ρ is a window on Q",
											"it is a disk",
											"its tables lie within the width",
											"and its boundary value over every alphabet from 2 to the width on is the alternative's")
										nonempty, connected, linkedSize, linkedWindow := linked[0], linked[1], linked[2], linked[3]
										linkedDisk, linkedWithin, linkedValue := linked[4], linked[5], linked[6]
										size := c.Have(
											"at most 3s vertices and at most as many more are at most 6s, within the 9s stated",
											"card(Q) ≤ 9 * s",
											ByArith(linkedSize, pieceSize))
										wider := c.Have(
											"the connected tables, within the width, lie within the wide width",
											"disk_tables_within(Q, 1000 * (K + 1) * w, t)",
											By(
												linkedWithin,
												widthBelow,
												disk_value.DiskTablesWithinWiden.At(Q, width, c.TermAs[Nat]("1000 * (K + 1) * w"), t)))
										narrowWithin := c.Have(
											"and within the narrow width in the calm window, where it is the width",
											"-int_of_num((L - M) * w) < e(i) ∧ e(i) < int_of_num(H * w) ⇒ disk_tables_within(Q, 1000 * w, t)",
											By(linkedWithin, widthNarrow))
										value := c.Have(
											"the wide alphabet is past the width, so the boundary value over it is the alternative's",
											"∀y:(num → num). "+
												"    disk_boundary_value(Q, ρ, s, β, 1000 * (K + 1) * w, t, y) = "+
												"    disk_boundary_value(V(i), σ(i), s, c(i), 1000 * (K + 1) * w, g(i), y)",
											By(linkedValue, widthBelow))
										c.Take(Q)
										c.Take(ρ)
										c.Take(β)
										c.Take(t)
										c.Show(
											"so the connected window serves",
											By(nonempty, linkedWindow, connected, size, linkedDisk, wider, narrowWithin, value))
									}))
								connectedV, connectedσ, connectedStubs, connectedTables, chosen := pd.Obtain4As[
									Fun[Nat, Set[Nat]],
									Fun2[Nat, portDart, portDart],
									Fun2[Nat, Nat, portDart],
									Fun3[Nat, Nat, Fun[Nat, Nat], Int]](
									"choose such a connected window for every alternative",
									"∃V':(num → set(num)). "+
										"∃σ':(num → prod(num, num) → prod(num, num)). "+
										"∃c':(num → num → prod(num, num)). "+
										"∃g':(num → num → (num → num) → int). "+
										"∀i:num. "+
										"    i < m ⇒ "+
										"    V'(i) ≠ ∅ ∧ "+
										"    port_window(V'(i), σ'(i), s, c'(i)) ∧ "+
										"    graph_connected(V'(i), port_simple(σ'(i))) ∧ "+
										"    card(V'(i)) ≤ 9 * s ∧ "+
										"    port_disk(V'(i), σ'(i), s, c'(i)) ∧ "+
										"    disk_tables_within(V'(i), 1000 * (K + 1) * w, g'(i)) ∧ "+
										"    (-int_of_num((L - M) * w) < e(i) ∧ e(i) < int_of_num(H * w) ⇒ "+
										"        disk_tables_within(V'(i), 1000 * w, g'(i))) ∧ "+
										"    (∀y:(num → num). "+
										"        disk_boundary_value(V'(i), σ'(i), s, c'(i), 1000 * (K + 1) * w, g'(i), y) = "+
										"        disk_boundary_value(V(i), σ(i), s, c(i), 1000 * (K + 1) * w, g(i), y))",
									By(connect))
								pd.Take(m)
								pd.Show(
									"the connected windows, with the exponents of their alternatives, are the alternatives",
									SplitConj(
										Case(
											"there are at most 2^(2w) of them",
											By(count)),
										Case(
											"they are nonempty connected disk windows that expand the part's boundary value",
											Derive(func(c *Argument) {
												c.Take(connectedV)
												c.Take(connectedσ)
												c.Take(connectedStubs)
												c.Take(connectedTables)
												c.Take(e)
												c.Show(
													"each within its width with its exponent in the window, and the sums agree",
													SplitConj(
														Case(
															"each is a nonempty connected disk window within its width, its exponent in the window",
															Derive(func(d *Argument) {
																i := d.FixAs[Nat]("i")
																index := d.Assume()
																d.Show(
																	"the connected window with the exponent of its alternative",
																	By(GroupPremises(index, chosen.At(i)), GroupPremises(index, windows.At(i))))
															})),
														Case(
															"and they expand the part's boundary value at every word of stub labels",
															Derive(func(d *Argument) {
																y := d.FixAs[Fun[Nat, Nat]]("y")
																terms := d.Have(
																	"each term of the expansion is the term of its connected window",
																	Statement{
																		Binders:    "∀i:num.",
																		Hypotheses: []string{"i < m"},
																		Conclusion: "real_zpow(&2, e(i)) * " +
																			"real_of_int(disk_boundary_value(V(i), σ(i), s, c(i), 1000 * (K + 1) * w, g(i), y)) = " +
																			"real_zpow(&2, e(i)) * " +
																			"real_of_int(disk_boundary_value(V'(i), σ'(i), s, c'(i), 1000 * (K + 1) * w, g'(i), y))",
																	},
																	By(chosen))
																sums := d.Have(
																	"so the two sums agree",
																	"Σ_{i<m} real_zpow(&2, e(i)) * "+
																		"real_of_int(disk_boundary_value(V(i), σ(i), s, c(i), 1000 * (K + 1) * w, g(i), y)) = "+
																		"Σ_{i<m} real_zpow(&2, e(i)) * "+
																		"real_of_int(disk_boundary_value(V'(i), σ'(i), s, c'(i), 1000 * (K + 1) * w, g'(i), y))",
																	By(terms, real_sum.Congruence))
																d.Show(
																	"and the part's boundary value expands into the connected windows",
																	By(expands.At(y), sums))
															}))))
											}))))
							}))
					}))))
	}),
})}
