package port_map

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/symmetric_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_dimension"
	"github.com/euc-ai/xugo/library/proofs/relations/graph/simple_graph"
	"github.com/euc-ai/xugo/library/registry"
)

var PortProjection = portProjectionThm{family.Add(registry.ProofEntry{
	Name: "PortProjection",
	Key:  "prop_aa8e86c92b27c4c9",
	Reading: "Projecting a four-port involution to its loopless " +
		"simple graph preserves reachability and connected components.",
	Deps: []registry.EntryLike{
		simple_graph.SimpleGraphOn,
		simple_graph.ReachableDef,
		simple_graph.ComponentsPartition,
		simple_graph.ReachablePreserves,
		simple_graph.AdjacentReachable,
	},
	Build: family.Card(Statement{
		Binders: "∀V:set(num). ∀σ:(prod(num, num) → prod(num, num)).",
		Hypotheses: []string{
			"port_map_on(V, σ)",
		},
		Conclusion: "simple_graph_on(V, port_simple(σ)) ∧ " +
			"graph_components(V, port_step(σ)) = graph_components(V, port_simple(σ)) ∧ " +
			"(∀u v:num. " +
			"    u ∈ V ∧ v ∈ V ⇒ " +
			"    (graph_reachable(V, port_step(σ), u, v) ⇔ graph_reachable(V, port_simple(σ), u, v)))",
	},
		"A52 · §4 · Tensor/Diagonal/Map. Fixed ports are openings. Delete stationary "+
			"steps and project cross-vertex pairs to both arcs. Lift each projected step by "+
			"choosing a witnessing pair. Keep loops, multiplicities and cyclic orders in the "+
			"original table. On an induced subgraph open the cut pairs before projection."),
})}

var PortContraction = portContractionThm{family.Add(registry.ProofEntry{
	Name: "PortContraction",
	Key:  "prop_1343d0c42224f35a",
	Reading: "Cutting a selected set of port pairs and summing the signed contractions " +
		"over equal values on both sides recovers the original ordered contraction.",
	Deps: []registry.EntryLike{
		PortProjection,
		simple_graph.ConnectedCut,
	},
	Build: family.Card(Statement{
		Binders: "∀V:(num → bool). " +
			"∀σ:(prod(num, num) → prod(num, num)). " +
			"∀m:num. " +
			"∀w:(num → (num → num) → int). " +
			"∀x:(prod(num, num) → num). " +
			"∀C:set(prod(num, num)).",
		Hypotheses: []string{
			"port_map_on(V, σ)",
			"C ⊆ port_darts(V) ∖ port_open(V, σ)",
			"image(σ, C) = C",
		},
		Conclusion: "port_contract(V, σ, m, w, x) = " +
			"int_sum({z:prod(num, num) → num | " +
			"        z ∈ port_states(C, m) ∧ (∀d:prod(num, num). d ∈ C ⇒ z(d) = z(σ(d)))}, " +
			"    λz:(prod(num, num) → num). " +
			"        port_contract(V, " +
			"            λd:prod(num, num). COND(d ∈ C, d, σ(d)), " +
			"            m, " +
			"            w, " +
			"            λd:prod(num, num). COND(d ∈ C, z(d), x(d))))",
	},
		"A53 · §4 · Tensor/Diagonal/PatchNetwork. Index assignments by port orbits. Split by "+
			"components and use ConnectedCut when separating a connected piece. Both ends of a loop use "+
			"one variable while parallel edges retain distinct variables. Include the empty boundary."),
})}

var ClusterProjection = clusterProjectionThm{family.Add(registry.ProofEntry{
	Name: "ClusterProjection",
	Key:  "prop_27548b8b891d3e35",
	Reading: "The simple quotient of connected clusters has twice as many " +
		"directed arcs as edges. The crossing port count retains multiplicity " +
		"and bounds the cluster count minus one in a connected graph.",
	Deps: []registry.EntryLike{
		PortProjection,
		simple_graph.ComponentsPartition,
		simple_graph.Handshake,
		simple_graph.DegreeIncidence,
	},
	Build: family.Card(Statement{
		Binders: "∀V:(num → bool). ∀σ:(prod(num, num) → prod(num, num)). ∀p:(num → num). ∀S:set(num).",
		Hypotheses: []string{
			"port_map_on(V, σ)",
			"port_clusters(V, σ, p)",
			"S ⊆ image(p, V)",
		},
		Conclusion: "card(port_arcs(V, σ, p, S)) = " +
			"2 * card(graph_edges(S, λi:num. λj:num. (i, j) ∈ port_arcs(V, σ, p, S))) ∧ " +
			"card(port_arcs(V, σ, p, S)) ≤ port_cross(V, σ, p) ∧ " +
			"(graph_connected(V, port_simple(σ)) ⇒ card(image(p, V)) ≤ port_cross(V, σ, p) + 1)",
	},
		"A54 · §4 · Tensor/Diagonal/SeparatorSpec. Restrict cluster labels to the selected subset "+
			"and form simple adjacency between distinct clusters. Count directed adjacent pairs and "+
			"actual port connections separately. Apply the handshake identity to the simple graph."),
})}

var CornerRuns = cornerRunsThm{family.Add(registry.ProofEntry{
	Name: "CornerRuns",
	Key:  "prop_d0937812706d50cb",
	Reading: "Cutting the orbits of rotation after reversal at boundary marks " +
		"gives each run a root, a distance to the root and a canonical label.",
	Deps: []registry.EntryLike{
		PortProjection,
		symmetric_group.MapBijective,
		symmetric_group.MapTransposition,
	},
	Build: family.Card(Statement{
		Binders: "∀V:(num → bool). " +
			"∀σ:(prod(num, num) → prod(num, num)). " +
			"∀n:num. " +
			"∀b:(num → prod(num, num)).",
		Hypotheses: []string{
			"port_map_on(V, σ)",
			"graph_connected(V, port_simple(σ))",
			"0 < n",
			"injective_on({i:num | i < n}, b)",
			"port_boundary(n, b) ⊆ port_open(V, σ)",
		},
		Conclusion: "∃r:(prod(num, num) → prod(num, num)). ∃h:(prod(num, num) → num). " +
			"    (∀d e:prod(num, num). " +
			"        d ∈ port_darts(V) ∧ e ∈ port_darts(V) ⇒ " +
			"        (r(d) = r(e) ⇔ port_run(σ, port_boundary(n, b), d, e))) ∧ " +
			"    (∀d:prod(num, num). " +
			"        d ∈ port_darts(V) ⇒ " +
			"        r(d) ∈ port_darts(V) ∧ " +
			"        r(r(d)) = r(d) ∧ " +
			"        h(d) < 4 * card(V) ∧ " +
			"        (h(d) = 0 ⇔ r(d) = d) ∧ " +
			"        (r(d) ≠ d ⇒ d ∉ port_boundary(n, b) ∧ h(d) = 1 + h(port_rot(σ(d)))))",
	},
		"A72 · §4 · Tensor/Diagonal/DiskEuler. End a marked run at its next mark and root an "+
			"unmarked orbit at its least key. Swapping successors splits one orbit or joins two. Count "+
			"cuts separately and use finite permutation induction to check termination and labels."),
})}

var PortFlow = portFlowThm{family.Add(registry.ProofEntry{
	Name: "PortFlow",
	Key:  "prop_e1e0b6a41f037b4e",
	Reading: "The oriented double area of balanced port lists obeys " +
		"concatenation and changes sign under reversal with negation. These " +
		"identities govern disk flows, open lifts and limited closed flows.",
	Deps: []registry.EntryLike{
		PortProjection,
		PortContraction,
	},
	Build: family.Card(Statement{
		Binders: "∀n m:num. ∀x y:(num → real).",
		Hypotheses: []string{
			"real_sum({i:num | i < n}, x) = &0",
			"real_sum({i:num | i < n}, y) = &0",
		},
		Conclusion: "port_area(n + m, x, y) = " +
			"port_area(n, x, y) + port_area(m, λi:num. x(n + i), λi:num. y(n + i)) ∧ " +
			"port_area(n, λi:num. -x(n - 1 - i), λi:num. -y(n - 1 - i)) = -port_area(n, x, y)",
	},
		"A71 · §4 · Tensor/Diagonal/Disk. Require zero vector sum at each vertex and "+
			"opposite values on paired interior ports. Sum wedge products over ordered pairs. "+
			"Separate the two lists and their mixed term, then check cyclic invariance for "+
			"zero-sum lists. The k tests for limited flows use only the first coordinate."),
})}

var OpenRouting = openRoutingThm{family.Add(registry.ProofEntry{
	Name: "OpenRouting",
	Key:  "prop_167fc201fdf11566",
	Reading: "For a connected patch with specified openings, some boundary order " +
		"admits a linear area-preserving lift of every zero-sum boundary assignment.",
	Deps: []registry.EntryLike{
		PortProjection,
		PortContraction,
		PortFlow,
		simple_graph.SpanningForest,
		simple_graph.TreeEdgeCount,
		simple_graph.TreeSplitsAtEdge,
	},
	Build: family.Card(Statement{
		Binders: "∀V:(num → bool). " +
			"∀σ:(prod(num, num) → prod(num, num)). " +
			"∀C:set(prod(num, num)). " +
			"∀n:num.",
		Hypotheses: []string{
			"port_map_on(V, σ)",
			"graph_connected(V, port_simple(σ))",
			"C ⊆ port_open(V, σ)",
			"card(C) = n",
		},
		Conclusion: "∃b:(num → prod(num, num)). ∃a:(prod(num, num) → num → real). " +
			"    port_boundary(n, b) = C ∧ " +
			"    (∀x y:(num → real). " +
			"        real_sum({i:num | i < n}, x) = &0 ∧ real_sum({i:num | i < n}, y) = &0 ⇒ " +
			"        port_flow(V, σ, C, port_lift(n, a, x)) ∧ " +
			"        (∀i:num. i < n ⇒ port_lift(n, a, x, b(i)) = x(i)) ∧ " +
			"        port_total(V, port_lift(n, a, x), port_lift(n, a, y)) = port_area(n, x, y))",
	},
		"A28 · §4 · Tensor/Diagonal/DiskRouting. Choose a spanning tree in the "+
			"projection and actual port pairs over its edges. Set other inner flows to "+
			"zero. Cut tree edges recursively, assigning the boundary sum on each side, "+
			"and splice the opening lists in cyclic order. A29 handles a prescribed order."),
})}

var CornerPotential = cornerPotentialThm{family.Add(registry.ProofEntry{
	Name: "CornerPotential",
	Key:  "prop_154a9e5d8d4e92e4",
	Reading: "For a connected patch with b > 0 terminals the cyclic differences " +
		"of run-constant corner potentials are flows. Their kernel consists of " +
		"constants and their image has dimension one less than the run count. Flow " +
		"dimension is the inner pair count plus b minus the vertex count.",
	Deps: []registry.EntryLike{
		PortFlow,
		CornerRuns,
		OpenRouting,
		simple_graph.SpanningForest,
		module_dimension.RankNullity,
		module_dimension.AnnihilatorDimension,
	},
	Build: family.Card(Statement{
		Binders: "∀V:(num → bool). " +
			"∀σ:(prod(num, num) → prod(num, num)). " +
			"∀n:num. " +
			"∀b:(num → prod(num, num)). " +
			"∀f:(prod(num, num) → real).",
		Hypotheses: []string{
			"port_map_on(V, σ)",
			"graph_connected(V, port_simple(σ))",
			"0 < n",
			"injective_on({i:num | i < n}, b)",
			"port_boundary(n, b) ⊆ port_open(V, σ)",
			"∀d e:prod(num, num). " +
				"    d ∈ port_darts(V) ∧ e ∈ port_darts(V) ∧ port_run(σ, port_boundary(n, b), d, e) ⇒ f(d) = f(e)",
		},
		Conclusion: "port_flow(V, σ, port_boundary(n, b), λd:prod(num, num). f(port_rot(d)) - f(d)) ∧ " +
			"((∀d:prod(num, num). d ∈ port_darts(V) ⇒ f(port_rot(d)) = f(d)) ⇔ " +
			"    ∃t:real. ∀d:prod(num, num). d ∈ port_darts(V) ⇒ f(d) = t) ∧ " +
			"port_degrees_of_freedom(V, corner_gradient(V, σ, n, b), card(port_runs(V, σ, n, b)) - 1) ∧ " +
			"port_degrees_of_freedom(V, " +
			"    port_flow(V, σ, port_boundary(n, b)), " +
			"    div(card(port_darts(V) ∖ port_open(V, σ)), 2) + n - card(V))",
	},
		"A81 · §4 · Tensor/Diagonal/DiskEuler. Orient each inner pair and keep independent "+
			"boundary entries. Eliminate tree leaves and use one boundary port to absorb the "+
			"final divergence. Apply rank-nullity, retaining loops and parallel edges. Identify "+
			"the annihilator of balanced flows with the image of transposed divergence."),
})}

var ContractFlow = contractFlowThm{family.Add(registry.ProofEntry{
	Name: "ContractFlow",
	Key:  "prop_a9146c2812c61ebb",
	Reading: "For a closed graph with k area tests, the simple adjacency " +
		"lists of any selected connected clusters inherit at most k tests.",
	Deps: []registry.EntryLike{
		ClusterProjection,
		PortFlow,
		OpenRouting,
	},
	Build: family.Card(Statement{
		Binders: "∀V:(num → bool). " +
			"∀σ:(prod(num, num) → prod(num, num)). " +
			"∀p:(num → num). " +
			"∀S:set(num). " +
			"∀k:num.",
		Hypotheses: []string{
			"port_map_on(V, σ)",
			"port_clusters(V, σ, p)",
			"S ⊆ image(p, V)",
			"port_limited(V, σ, k)",
		},
		Conclusion: "∃r:(num → num → num). port_rows(S, port_arcs(V, σ, p, S), k, r)",
	},
		"A74 · §4 · Tensor/Diagonal/DiskRouting. Choose one actual pair per adjacent cluster pair. "+
			"Cut these pairs and use A28 in each cluster to fix a linear lift and an opening order. Give "+
			"unused ports zero flow. Compose the tests on the first coordinate and add the cluster areas."),
})}

var DiskEuler = diskEulerThm{family.Add(registry.ProofEntry{
	Name: "DiskEuler",
	Key:  "prop_581fb41fb9dc848c",
	Reading: "A connected patch with b > 0 distinct ordered terminals " +
		"is a disk exactly when runs plus vertices equal inner pairs plus " +
		"b + 1 and successive boundary marks follow the prescribed order.",
	Deps: []registry.EntryLike{
		PortFlow,
		CornerRuns,
		CornerPotential,
		OpenRouting,
		simple_graph.SpanningForest,
		module_dimension.RankNullity,
		module_dimension.AnnihilatorDimension,
	},
	Build: family.Card(Statement{
		Binders: "∀V:(num → bool). " +
			"∀σ:(prod(num, num) → prod(num, num)). " +
			"∀n:num. " +
			"∀b:(num → prod(num, num)).",
		Hypotheses: []string{
			"port_map_on(V, σ)",
			"graph_connected(V, port_simple(σ))",
			"0 < n",
			"injective_on({i:num | i < n}, b)",
			"port_boundary(n, b) ⊆ port_open(V, σ)",
		},
		Conclusion: "port_disk(V, σ, n, b) ⇔ " +
			"2 * (card(port_runs(V, σ, n, b)) + card(V)) = " +
			"card(port_darts(V) ∖ port_open(V, σ)) + 2 * (n + 1) ∧ " +
			"(∀i:num. i < n ⇒ port_run(σ, port_boundary(n, b), port_rot(b(i)), b(rem(i + 1, n))))",
	},
		"A73 · §4 · Tensor/Diagonal/DiskEuler. The disk identity makes the discrepancy between local "+
			"primitives and the boundary potential vanish on all balanced flows. Use A81 to correct by "+
			"vertex constants, obtaining run potentials with the required order. Conversely the dimension "+
			"count integrates every flow. Telescope around each vertex to recover the area identity."),
})}

var SlotBound = slotBoundThm{family.Add(registry.ProofEntry{
	Name: "SlotBound",
	Key:  "prop_5afc1adb6db3ac85",
	Reading: "For any three-colouring of S the disjoint consecutive neighbour " +
		"pairs with a red centre and green then blue neighbours number at most 2·#S + k.",
	Deps: []registry.EntryLike{
		ContractFlow,
	},
	Build: family.Card(Statement{
		Binders: "∀V:(num → bool). " +
			"∀σ:(prod(num, num) → prod(num, num)). " +
			"∀p:(num → num). " +
			"∀S:set(num). " +
			"∀k:num. " +
			"∀r:(num → num → num). " +
			"∀c:(num → num).",
		Hypotheses: []string{
			"port_map_on(V, σ)",
			"port_clusters(V, σ, p)",
			"S ⊆ image(p, V)",
			"port_rows(S, port_arcs(V, σ, p, S), k, r)",
		},
		Conclusion: "nat_sum(S, " +
			"    λu:num. " +
			"        card({i:num | " +
			"                2 * i + 1 < card(port_neighbours(port_arcs(V, σ, p, S), u)) ∧ " +
			"                c(u) = 0 ∧ " +
			"                c(r(u, 2 * i)) = 1 ∧ " +
			"                c(r(u, 2 * i + 1)) = 2})) ≤ " +
			"2 * card(S) + k",
	},
		"A75 · §4 · Tensor/Diagonal/DiskRouting. Give each slot one variable t, with vectors "+
			"(t,0) and (0,t) and negatives on the reverse ports. Green and blue rows are "+
			"collinear. Mixed terms between red slots vanish. Zero balances and tests force the "+
			"sum of squares to vanish, yielding a linear injection into 2·#S + k coordinates."),
})}

var DiskSparse = diskSparseThm{family.Add(registry.ProofEntry{
	Name: "DiskSparse",
	Key:  "prop_fca3df00ea0aee94",
	Reading: "Limited(k) implies Sparse(k). Every connected partition and " +
		"subset S of its clusters have at most 200(#S+k) directed simple arcs.",
	Deps: []registry.EntryLike{
		ClusterProjection,
		PortFlow,
		ContractFlow,
		SlotBound,
	},
	Build: family.Card(Statement{
		Binders: "∀V:(num → bool). ∀σ:(prod(num, num) → prod(num, num)). ∀k:num.",
		Hypotheses: []string{
			"port_map_on(V, σ)",
			"port_limited(V, σ, k)",
		},
		Conclusion: "port_sparse(V, σ, k)",
	},
		"A55 · §4 · Tensor/Diagonal/DiskRouting. Average over all three-colourings. "+
			"Each candidate slot occurs with frequency 1/27 and each neighbour list leaves "+
			"at most one unmatched entry. A75 bounds total length by #S + 54(2·#S+k)."),
})}
