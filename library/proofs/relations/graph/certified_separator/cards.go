package certified_separator

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/relations/graph/dag"
	"github.com/euc-ai/xugo/library/proofs/relations/graph/port_map"
	"github.com/euc-ai/xugo/library/proofs/relations/graph/simple_graph"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/diagonal_scale"
	"github.com/euc-ai/xugo/library/registry"
)

var LocalNames = localNamesThm{family.Add(registry.ProofEntry{
	Name: "LocalNames",
	Key:  "prop_bedb11d2644c9d96",
	Reading: "With distinct vertex names and a size bound, radius-one checks " +
		"uniquely certify connected-component data and local subtree totals.",
	Deps: []registry.EntryLike{
		port_map.PortProjection,
		simple_graph.ConnectedDef,
		simple_graph.ConnectedCut,
		simple_graph.TreeEdgeSeparates,
		dag.DagOn,
		dag.DagWellfounded,
	},
	Build: family.Card(Statement{
		Binders: "∀M:num.",
		Hypotheses: []string{
			"0 < M",
		},
		Conclusion: "∃t:(num → num → (num → num) → (num → num) → (num → num) → bool). " +
			"∃r:(num → num). " +
			"∀V:set(num). " +
			"∀σ:(prod(num, num) → prod(num, num)). " +
			"∀p:(num → num). " +
			"    port_map_on(V, σ) ∧ port_names(V, M, p) ⇒ " +
			"    ∃z:(num → num). " +
			"        port_checks(V, σ, p, (M + 2) ^ 20, t, z) ∧ " +
			"        (∀y:(num → num). port_checks(V, σ, p, (M + 2) ^ 20, t, y) ⇒ y = z) ∧ " +
			"        (∀u:num. " +
			"            u ∈ V ⇒ r(z(u)) = card({v:num | v ∈ V ∧ graph_reachable(V, port_simple(σ), u, v)}))",
	},
		"A56 · §4 · Tensor/Diagonal/SeparatorSpec. Break shortest-path ties in port order. "+
			"Store distances, parent ports and subtree sizes. Parent chains descend to the root. "+
			"Compute totals upwards and starting indices downwards to obtain disjoint preorder "+
			"intervals. The root conditions and local equations rule out spurious labels."),
})}

var HeavyStarChoice = heavyStarChoiceThm{family.Add(registry.ProofEntry{
	Name: "HeavyStarChoice",
	Key:  "prop_8ec89705d7f32677",
	Reading: "Descending load with increasing cluster name as tie-breaker " +
		"determines a unique idempotent merge. Each noncentre joins a heavy " +
		"neighbour and links between centres are light at both ends.",
	Deps: []registry.EntryLike{
		port_map.ClusterProjection,
		dag.DagOn,
		dag.DagWellfounded,
	},
	Build: family.Card(Statement{
		Binders: "∀V:(num → bool). ∀σ:(prod(num, num) → prod(num, num)). ∀p:(num → num). ∀Q:num.",
		Hypotheses: []string{
			"port_map_on(V, σ)",
			"port_clusters(V, σ, p)",
			"0 < Q",
		},
		Conclusion: "∃f:(num → num). " +
			"    port_merge(V, σ, p, Q, f) ∧ " +
			"    (∀i:num. f(f(i)) = f(i)) ∧ " +
			"    (∀h:(num → num). port_merge(V, σ, p, Q, h) ⇒ h = f)",
	},
		"A69 · §4 · Tensor/Diagonal/SeparatorDecision. Count neighbouring names with "+
			"directed port multiplicity. Every heavy candidate occurs among 1024 quantiles. "+
			"Process earlier centres first and choose the first eligible candidate, falling "+
			"back to the cluster itself when none qualifies. Check the heavy-edge inequality."),
})}

var SeparatorProgress = separatorProgressThm{family.Add(registry.ProofEntry{
	Name: "SeparatorProgress",
	Key:  "prop_478da698fb9f8ae2",
	Reading: "Under Sparse(k) with loads at most m₀, merging gives loads at most 1025m₀. " +
		"With x and y the old and new Q-scaled crossing counts, x + 4096y ≤ 4096x + #V + m₀k.",
	Deps: []registry.EntryLike{
		port_map.ClusterProjection,
		HeavyStarChoice,
		simple_graph.Handshake,
		simple_graph.ConnectedCut,
	},
	Build: family.Card(Statement{
		Binders: "∀V:(num → bool). " +
			"∀σ:(prod(num, num) → prod(num, num)). " +
			"∀p:(num → num). " +
			"∀Q:num. " +
			"∀f:(num → num). " +
			"∀m k:num.",
		Hypotheses: []string{
			"port_map_on(V, σ)",
			"port_clusters(V, σ, p)",
			"0 < Q",
			"port_merge(V, σ, p, Q, f)",
			"port_sparse(V, σ, k)",
			"∀i:num. i ∈ image(p, V) ⇒ port_load(V, σ, p, Q, i) ≤ m",
		},
		Conclusion: "port_clusters(V, σ, λu:num. f(p(u))) ∧ " +
			"(∀i:num. i ∈ image(λu:num. f(p(u)), V) ⇒ port_load(V, σ, λu:num. f(p(u)), Q, i) ≤ 1025 * m) ∧ " +
			"Q * port_cross(V, σ, p) + 4096 * Q * port_cross(V, σ, λu:num. f(p(u))) ≤ " +
			"4096 * (Q * port_cross(V, σ, p)) + card(V) + m * k",
	},
		"A70 · §4 · Tensor/Diagonal/SeparatorProgress. Apply quotient sparsity to "+
			"centre subsets at each integer load threshold. Pay for noncentre boundaries "+
			"using absorbed heavy edges. Count disappearing ports with multiplicity and "+
			"preserve connectedness and representatives along the merge edges."),
})}

var SeparatorRound = separatorRoundThm{family.Add(registry.ProofEntry{
	Name: "SeparatorRound",
	Key:  "prop_4c2acbddb124506b",
	Reading: "A single merge round has unique radius-one labels recording the " +
		"new key, cluster size, boundary multiplicities and quantile decisions.",
	Deps: []registry.EntryLike{
		port_map.ClusterProjection,
		LocalNames,
		HeavyStarChoice,
	},
	Build: family.Card(Statement{
		Binders: "∀Q M:num.",
		Hypotheses: []string{
			"0 < Q",
		},
		Conclusion: "∃t:(num → num → (num → num) → (num → num) → (num → num) → bool). " +
			"∃r:(num → num). " +
			"∀V:set(num). " +
			"∀σ:(prod(num, num) → prod(num, num)). " +
			"∀p:(num → num). " +
			"    port_map_on(V, σ) ∧ port_names(V, M, p) ⇒ " +
			"    ∃z:(num → num). " +
			"        port_checks(V, σ, p, (M + 2) ^ 4000, t, z) ∧ " +
			"        (∀y:(num → num). port_checks(V, σ, p, (M + 2) ^ 4000, t, y) ⇒ y = z) ∧ " +
			"        (∃f:(num → num). port_merge(V, σ, p, Q, f) ∧ (∀u:num. u ∈ V ⇒ r(z(u)) = f(p(u))))",
	},
		"A57 · §4 · Tensor/Diagonal/SeparatorRound. Check within-cluster totals by A56 and compare "+
			"candidate centres across clusters. Prove equivalence with the decision rule. Track the "+
			"3074 statistics and the alphabet bound for each round. Compose uniqueness across rounds."),
})}

var PanelCertificate = panelCertificateThm{family.Add(registry.ProofEntry{
	Name: "PanelCertificate",
	Key:  "prop_92a6572d2cb2c42b",
	Reading: "For a connected patch with b > 0 marked terminals and at " +
		"most M vertices, disk validity is equivalent to a unique radius-one " +
		"certificate over an alphabet of size at most (M+b+2)^1000.",
	Deps: []registry.EntryLike{
		port_map.PortProjection,
		LocalNames,
		port_map.CornerRuns,
		port_map.DiskEuler,
	},
	Build: family.Card(Statement{
		Binders: "∀M n:num.",
		Hypotheses: []string{
			"0 < n",
		},
		Conclusion: "∃t:(num → num → (num → num) → (num → num) → (num → num) → bool). " +
			"∀V:(num → bool). " +
			"∀σ:(prod(num, num) → prod(num, num)). " +
			"∀b:(num → prod(num, num)). " +
			"∀p:(num → num). " +
			"    port_map_on(V, σ) ∧ " +
			"    graph_connected(V, port_simple(σ)) ∧ " +
			"    port_names(V, M, p) ∧ " +
			"    injective_on({i:num | i < n}, b) ∧ " +
			"    port_boundary(n, b) ⊆ port_open(V, σ) ⇒ " +
			"    (port_disk(V, σ, n, b) ⇔ " +
			"        ∃z:(num → num). " +
			"            port_checks(V, " +
			"                σ, " +
			"                λv:num. " +
			"                    p(v) + " +
			"                    M * " +
			"                    nat_sum({j:num | j < 4}, " +
			"                        λj:num. " +
			"                            (n + 1) ^ j * " +
			"                            nat_sum({i:num | i < n ∧ b(i) = (v, j)}, λi:num. i + 1)), " +
			"                (M + n + 2) ^ 1000, " +
			"                t, " +
			"                z) ∧ " +
			"            (∀y:(num → num). " +
			"                port_checks(V, " +
			"                    σ, " +
			"                    λv:num. " +
			"                        p(v) + " +
			"                        M * " +
			"                        nat_sum({j:num | j < 4}, " +
			"                            λj:num. " +
			"                                (n + 1) ^ j * " +
			"                                nat_sum({i:num | i < n ∧ b(i) = (v, j)}, λi:num. i + 1)), " +
			"                    (M + n + 2) ^ 1000, " +
			"                    t, " +
			"                    y) ⇒ " +
			"                y = z))",
	},
		"A68 · §4 · Tensor/Diagonal/DiskSpec. Root at terminal zero and use A56 for connectivity "+
			"and numbering. Check the ordered openings, face orbits and Euler count in cyclic order. "+
			"Show that the original patch determines every field, preventing repeated counts."),
})}

var CertifiedSeparator = certifiedSeparatorThm{family.Add(registry.ProofEntry{
	Name: "CertifiedSeparator",
	Key:  "prop_b66f0a912686c78c",
	Reading: "For each compression factor a there are fixed K,e giving " +
		"unique radius-one certificates for injectively named vertices. Clusters " +
		"are connected of size at most K and Sparse(k) implies a·cross ≤ #V + Kk.",
	Deps: []registry.EntryLike{
		port_map.ClusterProjection,
		port_map.DiskSparse,
		LocalNames,
		SeparatorRound,
		SeparatorProgress,
		simple_graph.ConnectedInducedSubtree,
		simple_graph.TreeSplitsAtEdge,
	},
	Build: family.Card(
		"∀a:num. "+
			"∃K e:num. "+
			"∀M:num. "+
			"∃t:(num → num → (num → num) → (num → num) → (num → num) → bool). "+
			"∃r:(num → num). "+
			"    port_scheme(a, K, M, (M + 2) ^ e, t, r)",
		"A30 · §4 · Tensor/Diagonal/SeparatorSpec. Maintain totals by connected subtrees and "+
			"edge deletion. Check each round with A57 and iterate A70 for 4096b rounds. Each cluster "+
			"key is a name in the cluster. A name space of size M requires at most (M+2)^e labels."),
})}

var GrowingTables = growingTablesThm{family.Add(registry.ProofEntry{
	Name: "GrowingTables",
	Key:  "prop_2e2ffc68ba7b76e2",
	Reading: "Growing separator tables admit explicit contraction and round " +
		"parameters, representative keys and bounded fields for local tests.",
	Deps: []registry.EntryLike{
		CertifiedSeparator,
		SeparatorRound,
		diagonal_scale.DiagonalScale,
		HeavyStarChoice,
		SeparatorProgress,
	},
	Build: family.Card(Statement{
		Binders: "∀a Q b:num.",
		Hypotheses: []string{
			"0 < Q",
			"2 * a ≤ Q",
			"4 * Q ≤ 2 ^ b",
		},
		Conclusion: "∃e:num. " +
			"∀M:num. " +
			"∃t:(num → num → (num → num) → (num → num) → (num → num) → bool). " +
			"∃r:(num → num). " +
			"    port_scheme(a, 1025 ^ (4096 * b) * (4 * Q + 1), M, (M + 2) ^ e, t, r)",
	},
		"A82 · §4 · Tensor/Diagonal/MesoSpec. Retain the defect Kk in each round. Count the 3074 "+
			"quantile, load and key statistics from A57 and multiply by the number of rounds, table length "+
			"and encoding cost. Check the range of intermediate accumulators before compiling lookups."),
})}

var FastSeparator = fastSeparatorThm{family.Add(registry.ProofEntry{
	Name: "FastSeparator",
	Key:  "prop_92be681840f7ec43",
	Reading: "The second-stage separator, representative key and radius-one check have " +
		"uniform encodings of width at most B(1000) and evaluation cost at most B(10^100).",
	Deps: []registry.EntryLike{
		GrowingTables,
		diagonal_scale.BitwiseArithmeticGates,
		diagonal_scale.DiagonalScale,
		diagonal_scale.RecordArithmetic,
	},
	Build: family.Card(
		"∃N:num. ∀T M:num. "+
			"    N ≤ T ∧ 0 < M ∧ M ≤ 2 ^ diag_budget(T, 1) ⇒ "+
			"    ∃d K:num. ∃t:(num → num → (num → num) → (num → num) → (num → num) → bool). ∃r:(num → num). "+
			"        0 < d ∧ "+
			"        M ≤ 2 ^ d ∧ "+
			"        10 * d + 8 ≤ diag_budget(T, 1000) ∧ "+
			"        K ≤ diag_budget(T, 10 ^ 8) ∧ "+
			"        port_scheme(diag_budget(T, 1), K, M, 2 ^ d, t, r) ∧ "+
			"        diag_program(d, d, diag_budget(T, 10 ^ 100), r) ∧ "+
			"        (∃g:(num → num). "+
			"            diag_program(10 * d + 8, 1, diag_budget(T, 10 ^ 100), g) ∧ "+
			"            (∀p z:num. ∀u v w:(num → num). "+
			"                p < M ∧ "+
			"                z < 2 ^ d ∧ "+
			"                (∀i:num. i < 4 ⇒ u(i) < 4 ∧ v(i) < M ∧ w(i) < 2 ^ d) ∧ "+
			"                (∀i:num. 4 ≤ i ⇒ u(i) = 0 ∧ v(i) = 0 ∧ w(i) = 0) ⇒ "+
			"                g(port_test_input(d, p, z, u, v, w)) = bit_value(t(p, z, u, v, w))))",
		"A58 · §4 · Tensor/Diagonal/MesoSpec. Compile the fields of A82 into key "+
			"extraction, comparisons, accumulation and tests. Multiply A80 costs by "+
			"the operation counts. Include decoding, counting and selection via A90. "+
			"Verify that the local bit table agrees with every integer test."),
})}
