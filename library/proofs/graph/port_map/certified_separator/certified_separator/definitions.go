package certified_separator

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/registry"
)

var PortMultiplicityDef = portMultiplicityDefThm{family.Define(registry.DefEntry{
	Name:  "PortMultiplicityDef",
	Key:   "prop_704a0dff57346a78",
	Deps:  []registry.EntryLike{},
	Const: "port_multiplicity",
	Type:  "(num → bool) → (prod(num, num) → prod(num, num)) → (num → num) → num → num → num",
	Equations: []string{
		"∀V:(num → bool). ∀σ:(prod(num, num) → prod(num, num)). ∀p:(num → num). ∀i:num. ∀j:num. " +
			"    port_multiplicity(V, σ, p, i, j) = " +
			"    card({d:prod(num, num) | d ∈ port_darts(V) ∧ p(fst(d)) = i ∧ p(fst(σ(d))) = j})",
	},
})}

var PortLoadDef = portLoadDefThm{family.Define(registry.DefEntry{
	Name: "PortLoadDef",
	Key:  "prop_1ae99136bee5fb61",
	Deps: []registry.EntryLike{
		PortMultiplicityDef,
	},
	Const: "port_load",
	Type:  "(num → bool) → (prod(num, num) → prod(num, num)) → (num → num) → num → num → num",
	Equations: []string{
		"∀V:set(num). ∀σ:(prod(num, num) → prod(num, num)). ∀p:(num → num). ∀Q:num. ∀i:num. " +
			"    port_load(V, σ, p, Q, i) = " +
			"    card({v:num | v ∈ V ∧ p(v) = i}) + " +
			"    Q * nat_sum(image(p, V) ∖ {i}, port_multiplicity(V, σ, p, i))",
	},
})}

var PortCandidatesDef = portCandidatesDefThm{family.Define(registry.DefEntry{
	Name: "PortCandidatesDef",
	Key:  "prop_f7594297cca6f60",
	Deps: []registry.EntryLike{
		PortLoadDef,
		PortMultiplicityDef,
	},
	Const: "port_candidates",
	Type: "(num → bool) → " +
		"(prod(num, num) → prod(num, num)) → " +
		"(num → num) → " +
		"num → " +
		"(num → num) → " +
		"num → " +
		"(num → bool)",
	Equations: []string{
		"∀V:(num → bool). " +
			"∀σ:(prod(num, num) → prod(num, num)). " +
			"∀p:(num → num). " +
			"∀Q:num. " +
			"∀f:(num → num). " +
			"∀i:num. " +
			"    port_candidates(V, σ, p, Q, f, i) = " +
			"    {j:num | " +
			"        j ∈ image(p, V) ∧ " +
			"        f(j) = j ∧ " +
			"        (port_load(V, σ, p, Q, i) < port_load(V, σ, p, Q, j) ∨ " +
			"            (port_load(V, σ, p, Q, i) = port_load(V, σ, p, Q, j) ∧ j < i)) ∧ " +
			"        port_load(V, σ, p, Q, i) < 1024 * Q * port_multiplicity(V, σ, p, i, j)}",
	},
})}

var PortMergeDef = portMergeDefThm{family.Define(registry.DefEntry{
	Name: "PortMergeDef",
	Key:  "prop_e032ee7079af64",
	Deps: []registry.EntryLike{
		PortCandidatesDef,
	},
	Const: "port_merge",
	Type: "(num → bool) → " +
		"(prod(num, num) → prod(num, num)) → " +
		"(num → num) → " +
		"num → " +
		"(num → num) → " +
		"bool",
	Equations: []string{
		"∀V:(num → bool). ∀σ:(prod(num, num) → prod(num, num)). ∀p:(num → num). ∀Q:num. ∀f:(num → num). " +
			"    port_merge(V, σ, p, Q, f) ⇔ " +
			"    ∀i:num. " +
			"        f(i) = " +
			"        COND(i ∈ image(p, V) ∧ port_candidates(V, σ, p, Q, f, i) ≠ ∅, " +
			"            εj:num. " +
			"                j ∈ port_candidates(V, σ, p, Q, f, i) ∧ " +
			"                (∀h:num. h ∈ port_candidates(V, σ, p, Q, f, i) ⇒ j ≤ h), " +
			"            i)",
	},
})}

// PortCutDef — the parts c cut the port map as a separator promises, for the names p: they are
// clusters of the map, each part holds a vertex whose name is the part's key and has at most K
// vertices, and on a k-sparse map a times the crossing darts is at most #V + K·k.
var PortCutDef = portCutDefThm{family.Define(registry.DefEntry{
	Name:  "PortCutDef",
	Key:   "prop_84f8c8359090ef9f",
	Deps:  []registry.EntryLike{},
	Const: "port_cut",
	Type: "set(num) → " +
		"(prod(num, num) → prod(num, num)) → " +
		"num → " +
		"num → " +
		"(num → num) → " +
		"(num → num) → " +
		"bool",
	Equations: []string{
		"∀V:set(num). ∀σ:(prod(num, num) → prod(num, num)). ∀a K:num. ∀p c:(num → num). " +
			"    port_cut(V, σ, a, K, p, c) ⇔ " +
			"    port_clusters(V, σ, c) ∧ " +
			"    (∀u:num. " +
			"        u ∈ V ⇒ " +
			"        (∃v:num. v ∈ V ∧ p(v) = c(u) ∧ c(v) = c(u)) ∧ " +
			"        card({v:num | v ∈ V ∧ c(v) = c(u)}) ≤ K) ∧ " +
			"    (∀k:num. port_sparse(V, σ, k) ⇒ a * port_cross(V, σ, c) ≤ card(V) + K * k)",
	},
})}

// PortCutClusters — the parts of a cut are clusters of the map.
var PortCutClusters = portCutClustersThm{family.Add(registry.ProofEntry{
	Name:  "PortCutClusters",
	Key:   "prop_42807eac31ae4d73",
	Build: PortCutDef.Entry().Conjunct("port_clusters(V, σ, c)"),
})}

// PortCutLeaders — each part of a cut holds a vertex named by the part's key, and has at most K
// vertices.
var PortCutLeaders = portCutLeadersThm{family.Add(registry.ProofEntry{
	Name: "PortCutLeaders",
	Key:  "prop_d292264c9ca9d91f",
	Build: PortCutDef.Entry().Conjunct(Statement{
		Binders: "∀u:num.",
		Hypotheses: []string{
			"u ∈ V",
		},
		Conclusion: "(∃v:num. v ∈ V ∧ p(v) = c(u) ∧ c(v) = c(u)) ∧ card({v:num | v ∈ V ∧ c(v) = c(u)}) ≤ K",
	}),
})}

// PortCutCross — on a k-sparse map, a times the darts a cut crosses is at most #V + K·k.
var PortCutCross = portCutCrossThm{family.Add(registry.ProofEntry{
	Name: "PortCutCross",
	Key:  "prop_a88b26c129a5b3d",
	Build: PortCutDef.Entry().Conjunct(Statement{
		Binders: "∀k:num.",
		Hypotheses: []string{
			"port_sparse(V, σ, k)",
		},
		Conclusion: "a * port_cross(V, σ, c) ≤ card(V) + K * k",
	}),
})}

// PortCutOnVertices — a cut reads its names and its parts on the vertices alone: on a port map,
// names and parts that agree on V cut it together or not at all. The clusters and the crossing
// darts are the same (PortLabelsOnVertices), and so are the parts and their leaders.
var PortCutOnVertices = portCutOnVerticesThm{family.Add(registry.ProofEntry{
	Name: "PortCutOnVertices",
	Key:  "prop_6db747518974cb3e",
	Build: family.Theorem(Statement{
		Binders: "∀V:set(num). ∀σ:(prod(num, num) → prod(num, num)). ∀a K:num. ∀p q c e:(num → num).",
		Hypotheses: []string{
			"port_map_on(V, σ)",
			"∀u:num. u ∈ V ⇒ p(u) = q(u) ∧ c(u) = e(u)",
		},
		Conclusion: "port_cut(V, σ, a, K, p, c) ⇔ port_cut(V, σ, a, K, q, e)",
	}, func(
		arg *Argument,
		V *Expr[Set[Nat]],
		σ *Arrow[Prod[Nat, Nat], Prod[Nat, Nat]],
		a, K *Expr[Nat],
		p, q, c, e *Arrow[Nat, Nat],
		portMap, agree Fact,
	) {
		parts := arg.Have(
			"the parts agree on V",
			"∀u:num. u ∈ V ⇒ c(u) = e(u)",
			By(agree))
		same := arg.Conjuncts(
			GroupPremises(portMap, parts, PortLabelsOnVertices.At(V, σ, c, e)),
			"the parts take the same keys",
			"they are clusters together",
			"they cross the same darts",
			"and have the same loads")
		fibres := arg.Have(
			"each part has the same vertices",
			"∀u:num. u ∈ V ⇒ {v:num | v ∈ V ∧ c(v) = c(u)} = {v:num | v ∈ V ∧ e(v) = e(u)}",
			BySets(parts))
		names := arg.Have(
			"the names agree on V",
			"∀u:num. u ∈ V ⇒ p(u) = q(u)",
			By(agree))
		arg.Do(Simp(Fwd(PortCutDef)))
		// A cut by one pair of names and parts is a cut by the other: the facts above are equations
		// on V, read either way, so one argument serves both directions.
		transfer := func(b *Argument, cut Fact) {
			clauses := b.Conjuncts(
				cut,
				"the parts cluster the map",
				"each part holds its leader",
				"each part has at most K vertices",
				"the parts cross few darts")
			b.Show(
				"the clusters, the leaders, the sizes and the crossing darts read the names and the parts on V",
				SplitConjAll(
					Case(
						"the other parts cluster the map",
						By(clauses[0], same[1])),
					Case(
						"each of the other parts holds its leader",
						Derive(func(d *Argument) {
							u := d.FixAs[Nat]("u")
							inV := d.Assume()
							d.Show(
								"the leader of the part of u is the same vertex",
								By(clauses[1].At(u), inV, names, parts))
						})),
					Case(
						"each of the other parts has at most K vertices",
						Derive(func(d *Argument) {
							u := d.FixAs[Nat]("u")
							inV := d.Assume()
							d.Show(
								"the part of u has the same vertices",
								By(clauses[2].At(u), inV, fibres.At(u)))
						})),
					Case(
						"the other parts cross few darts",
						By(Normalized, clauses[3], same[2]))))
		}
		arg.Iff()
		arg.Forward(
			"a cut by the names p and the parts c is a cut by q and e",
			transfer)
		arg.Backward(
			"and a cut by q and e is a cut by p and c",
			transfer)
	}),
})}

// PortSchemeDef — a separator scheme of compression factor a with parts of at most K vertices,
// over names below M: on every port map named apart below M, exactly one labeling below A passes
// the checks of the test t, and the keys r read off a passing labeling cut the map (port_cut).
var PortSchemeDef = portSchemeDefThm{family.Define(registry.DefEntry{
	Name: "PortSchemeDef",
	Key:  "prop_eae504a9a419520f",
	Deps: []registry.EntryLike{
		PortCutDef,
	},
	Const: "port_scheme",
	Type: "num → " +
		"num → " +
		"num → " +
		"num → " +
		"(num → num → (num → num) → (num → num) → (num → num) → bool) → " +
		"(num → num) → " +
		"bool",
	Equations: []string{
		"∀a:num. " +
			"∀K:num. " +
			"∀M:num. " +
			"∀A:num. " +
			"∀t:(num → num → (num → num) → (num → num) → (num → num) → bool). " +
			"∀r:(num → num). " +
			"    port_scheme(a, K, M, A, t, r) ⇔ " +
			"    ∀V:set(num). ∀σ:(prod(num, num) → prod(num, num)). ∀p:(num → num). " +
			"        port_map_on(V, σ) ∧ port_names(V, M, p) ⇒ " +
			"        (∃!z:(num → num). port_checks(V, σ, p, A, t, z)) ∧ " +
			"        (∀z:(num → num). " +
			"            port_checks(V, σ, p, A, t, z) ⇒ port_cut(V, σ, a, K, p, λu:num. r(z(u))))",
	},
})}

// port_rounds_invariant(V, σ, p, Q, n, c, r): what n merge rounds leave of a
// port map V, σ named by p. The keys r cluster it, each key is the name of a
// vertex in its own cluster, every cluster's load at weight Q is at most c, and
// on a k-sparse map the crossing darts have shrunk by the factor (4095/4096)^n
// toward 4·Q·card(V), up to card(V) + c·k.
var PortRoundsInvariantDef = portRoundsInvariantDefThm{family.Define(registry.DefEntry{
	Name:  "PortRoundsInvariantDef",
	Key:   "prop_4dee76e8e1aa2fae",
	Deps:  []registry.EntryLike{PortLoadDef},
	Const: "port_rounds_invariant",
	Type: "set(num) → " +
		"(prod(num, num) → prod(num, num)) → " +
		"(num → num) → " +
		"num → " +
		"num → " +
		"num → " +
		"(num → num) → " +
		"bool",
	Equations: []string{
		"∀V:set(num). ∀σ:(prod(num, num) → prod(num, num)). ∀p:(num → num). ∀Q n c:num. ∀r:(num → num). " +
			"    port_rounds_invariant(V, σ, p, Q, n, c, r) ⇔ " +
			"    port_clusters(V, σ, r) ∧ " +
			"    (∀u:num. u ∈ V ⇒ ∃v:num. v ∈ V ∧ p(v) = r(u) ∧ r(v) = r(u)) ∧ " +
			"    (∀i:num. i ∈ image(r, V) ⇒ port_load(V, σ, r, Q, i) ≤ c) ∧ " +
			"    (∀k:num. " +
			"        port_sparse(V, σ, k) ⇒ " +
			"        4096 ^ n * (Q * port_cross(V, σ, r)) + 4095 ^ n * (card(V) + c * k) ≤ " +
			"        4095 ^ n * (4 * Q * card(V)) + 4096 ^ n * (card(V) + c * k))",
	},
})}
