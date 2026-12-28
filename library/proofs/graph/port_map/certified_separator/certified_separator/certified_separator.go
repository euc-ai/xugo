package certified_separator

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/certified_separator/port_tree_label"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/port_map"
	"github.com/euc-ai/xugo/library/proofs/graph/simple_graph"
	"github.com/euc-ai/xugo/library/proofs/iterate/nat/nat_sum"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/proofs/sets/set_product"
	"github.com/euc-ai/xugo/library/registry"
)

// MergedKeysAreNames — if every cluster key is the name of a vertex of its
// cluster, the same holds after a merge. A merged key is the old key or a
// candidate, and a candidate is itself a key the merge map fixes; the vertex
// named by it lies in a cluster the merge sends to it.
var MergedKeysAreNames = mergedKeysAreNamesThm{family.Add(registry.ProofEntry{
	Name: "MergedKeysAreNames",
	Key:  "prop_8e82693bde4fcc6d",
	Build: family.Theorem(Statement{
		Binders: "∀V:set(num). ∀σ:(prod(num, num) → prod(num, num)). ∀p q f:(num → num). ∀Q u:num.",
		Hypotheses: []string{
			"port_merge(V, σ, q, Q, f)",
			"∀w:num. w ∈ V ⇒ ∃v:num. v ∈ V ∧ p(v) = q(w) ∧ q(v) = q(w)",
			"u ∈ V",
		},
		Conclusion: "∃v:num. v ∈ V ∧ p(v) = f(q(u)) ∧ f(q(v)) = f(q(u))",
	}, func(
		a *Argument,
		V *Expr[Set[Nat]],
		σ *Arrow[Prod[Nat, Nat], Prod[Nat, Nat]],
		p, q, f *Arrow[Nat, Nat],
		Q, u *Expr[Nat],
		merge, keys, vertex Fact,
	) {
		label := a.Have(
			"the merged key of u is an old key",
			"f(q(u)) ∈ image(q, V)",
			Derive(func(b *Argument) {
				b.Cases(b.TermAs[Bool]("port_candidates(V, σ, q, Q, f, q(u)) = ∅"))
				b.When(
					"with no candidate the key of u stays",
					func(c *Argument, none Fact) {
						c.Show(
							"q(u) is the key of u",
							By(c.Unfolded(merge, PortMergeDef).At(q.Apply(u)), none, vertex, set_image.FunInImage.At(q, V, u)))
					})
				b.Otherwise(
					"the key of u goes to a candidate",
					func(c *Argument, some Fact) {
						chosen := c.Have(
							"f(q(u)) is a candidate of q(u)",
							"f(q(u)) ∈ port_candidates(V, σ, q, Q, f, q(u))",
							By(
								some,
								vertex,
								merge,
								set_image.FunInImage.At(q, V, u),
								MergeChoosesCandidate.At(V, σ, q, Q, f, q.Apply(u))))
						c.Show(
							"a candidate is an old key",
							By(c.Unfolded(chosen, PortCandidatesDef)))
					})
			}))
		w, carries := a.ObtainAs[Nat](
			"some vertex w has the merged key as its old key",
			"∃w:num. w ∈ V ∧ q(w) = f(q(u))",
			BySets(label))
		v, named := a.UnpackAs[Nat](GroupPremises(carries, keys.At(w)))
		a.Take(v)
		a.Show(
			"v is named by the key of w, and the merge map fixes the keys it takes",
			By(Normalized, named, carries, merge, MergeIdempotent.At(V, σ, q, Q, f, q.Apply(u))))
	}),
})}

// PortLabelsOnVertices — the cluster structure of a labeling reads the labels
// on the vertices alone: two labelings that agree on V have the same set of
// keys, the same clusters, the same crossing darts and the same loads. Both
// ends of a dart are vertices, so every set the definitions count is the same
// set for the two labelings.
var PortLabelsOnVertices = portLabelsOnVerticesThm{family.Add(registry.ProofEntry{
	Name: "PortLabelsOnVertices",
	Key:  "prop_1923b2f24325b66a",
	Build: family.Theorem(Statement{
		Binders:    "∀V:set(num). ∀σ:(prod(num, num) → prod(num, num)). ∀p q:(num → num).",
		Hypotheses: []string{"port_map_on(V, σ)", "∀u:num. u ∈ V ⇒ p(u) = q(u)"},
		Conclusion: "image(p, V) = image(q, V) ∧ " +
			"(port_clusters(V, σ, p) ⇔ port_clusters(V, σ, q)) ∧ " +
			"port_cross(V, σ, p) = port_cross(V, σ, q) ∧ " +
			"(∀Q i:num. port_load(V, σ, p, Q, i) = port_load(V, σ, q, Q, i))",
	}, func(
		a *Argument,
		V *Expr[Set[Nat]],
		σ *Arrow[Prod[Nat, Nat], Prod[Nat, Nat]],
		p, q *Arrow[Nat, Nat],
		portMap, agree Fact,
	) {
		involution := a.Unfolded(portMap, port_map.PortMapOnDef)
		ends := a.Have(
			"the labelings agree at both ends of every dart",
			"∀d:prod(num, num). d ∈ port_darts(V) ⇒ p(fst(d)) = q(fst(d)) ∧ p(fst(σ(d))) = q(fst(σ(d)))",
			Derive(func(b *Argument) {
				d := b.FixAs[Prod[Nat, Nat]]("d")
				dart := b.Assume()
				ports := b.TermAs[Set[Nat]]("{k:num | k < 4}")
				vertices := b.Have(
					"both ends of d are vertices",
					"fst(d) ∈ V ∧ fst(σ(d)) ∈ V",
					By(
						dart,
						involution,
						port_map.PortDartsDef.At(V),
						set_product.InCrossProjections.At(V, ports, d),
						set_product.InCrossProjections.At(V, ports, σ.Apply(d))))
				b.Show(
					"the labelings agree on vertices",
					By(agree.At(b.TermAs[Nat]("fst(d)")), agree.At(b.TermAs[Nat]("fst(σ(d))")), vertices))
			}))
		images := a.Have(
			"the two labelings take the same keys",
			"image(p, V) = image(q, V)",
			By(agree, set_image.ImageCongruence))
		fibres := a.Have(
			"each key has the same cluster",
			"∀j:num. {v:num | v ∈ V ∧ p(v) = j} = {v:num | v ∈ V ∧ q(v) = j}",
			BySets(agree))
		crossing := a.Have(
			"the same darts cross",
			"{d:prod(num, num) | d ∈ port_darts(V) ∧ p(fst(d)) ≠ p(fst(σ(d)))} = "+
				"{d:prod(num, num) | d ∈ port_darts(V) ∧ q(fst(d)) ≠ q(fst(σ(d)))}",
			BySets(ends))
		multiplicity := a.Have(
			"every two clusters meet in the same darts",
			"∀i:num. port_multiplicity(V, σ, p, i) = port_multiplicity(V, σ, q, i)",
			Derive(func(b *Argument) {
				b.FixAs[Nat]("i")
				b.Do(Funext(), Simp(Fwd(PortMultiplicityDef)))
				b.FixAs[Nat]("j")
				darts := b.Have(
					"the darts from i to j are the same",
					"{d:prod(num, num) | d ∈ port_darts(V) ∧ p(fst(d)) = i ∧ p(fst(σ(d))) = j} = "+
						"{d:prod(num, num) | d ∈ port_darts(V) ∧ q(fst(d)) = i ∧ q(fst(σ(d))) = j}",
					BySets(ends))
				b.Show(
					"so are their numbers",
					By(darts))
			}))
		a.Show(
			"the definitions count the same sets",
			Simp(Fwd(port_map.PortClustersDef), Fwd(port_map.PortCrossDef), Fwd(PortLoadDef)),
			images.Rw(),
			By(fibres, multiplicity, crossing))
	}),
})}

// PortCrossBound — a labeling of a port map crosses at most four darts per
// vertex: the crossing darts are darts, and there are four at each vertex
// (port_map.PortDartCount).
var PortCrossBound = portCrossBoundThm{family.Add(registry.ProofEntry{
	Name: "PortCrossBound",
	Key:  "prop_cbc4b88dddbd2dfc",
	Build: family.Theorem(Statement{
		Binders:    "∀V:set(num). ∀σ:(prod(num, num) → prod(num, num)). ∀p:(num → num).",
		Hypotheses: []string{"port_map_on(V, σ)"},
		Conclusion: "port_cross(V, σ, p) ≤ 4 * card(V)",
	}, func(
		a *Argument,
		V *Expr[Set[Nat]],
		σ *Arrow[Prod[Nat, Nat], Prod[Nat, Nat]],
		p *Arrow[Nat, Nat],
		portMap Fact,
	) {
		finite := a.Conjuncts(
			a.Unfolded(portMap, port_map.PortMapOnDef),
			"V is finite",
			"σ fixes what is not a dart",
			"σ is an involution of the darts")[0]
		count := a.Conjuncts(
			GroupPremises(finite, port_map.PortDartCount.At(V)),
			"the darts are finitely many",
			"there are four darts at each vertex")
		crossing := a.TermAs[Set[Prod[Nat, Nat]]](
			"{d:prod(num, num) | d ∈ port_darts(V) ∧ p(fst(d)) ≠ p(fst(σ(d)))}")
		inside := a.Have(
			"the crossing darts are darts",
			"{d:prod(num, num) | d ∈ port_darts(V) ∧ p(fst(d)) ≠ p(fst(σ(d)))} ⊆ port_darts(V)",
			BySets())
		fewer := a.Have(
			"there are no more crossing darts than darts",
			"card({d:prod(num, num) | d ∈ port_darts(V) ∧ p(fst(d)) ≠ p(fst(σ(d)))}) ≤ card(port_darts(V))",
			By(
				inside,
				count[0],
				cardinality.CardSubset.At(crossing, a.TermAs[Set[Prod[Nat, Nat]]]("port_darts(V)"))))
		a.Show(
			"the crossing number counts crossing darts",
			ByArith(fewer, count[1], port_map.PortCrossDef.At(V, σ, p)))
	}),
})}

// PortLoadByDarts — the load of a cluster is its size plus Q times the number
// of darts leaving it: the multiplicities towards the other keys count the
// leaving darts by the key at their far end.
var PortLoadByDarts = portLoadByDartsThm{family.Add(registry.ProofEntry{
	Name: "PortLoadByDarts",
	Key:  "prop_5c62f4517c1c7488",
	Build: family.Theorem(Statement{
		Binders:    "∀V:set(num). ∀σ:(prod(num, num) → prod(num, num)). ∀p:(num → num). ∀Q i:num.",
		Hypotheses: []string{"port_map_on(V, σ)"},
		Conclusion: "port_load(V, σ, p, Q, i) = card({v:num | v ∈ V ∧ p(v) = i}) + Q * card(«boundary»)",
		Abbrev: Abbrev{
			{Name: "boundary", Text: "{d:prod(num, num) | " +
				"    d ∈ port_darts(V) ∧ p(fst(d)) = i ∧ p(fst(σ(d))) ≠ i}"},
		},
	}, func(
		a *Argument,
		V *Expr[Set[Nat]],
		σ *Arrow[Prod[Nat, Nat], Prod[Nat, Nat]],
		p *Arrow[Nat, Nat],
		Q, i *Expr[Nat],
		portMap Fact,
	) {
		parts := a.Conjuncts(
			a.Unfolded(portMap, port_map.PortMapOnDef),
			"V is finite",
			"σ fixes what is not a dart",
			"σ is an involution of the darts")
		boundary := a.TermAs[Set[Prod[Nat, Nat]]]("«boundary»")
		finiteBoundary := a.Have(
			"the boundary is finite",
			"finite(«boundary»)",
			By(
				parts[0],
				port_map.PortDartsFinite.At(V),
				finite_set.FiniteRestrict.At(a.TermAs[Set[Prod[Nat, Nat]]]("port_darts(V)"),
					a.TermAs[Set[Prod[Nat, Nat]]]("λd:prod(num, num). p(fst(d)) = i ∧ p(fst(σ(d))) ≠ i"))))
		destination := a.Have(
			"each leaving dart ends at exactly one other key",
			"∀d:prod(num, num). d ∈ «boundary» ⇒ ∃!j:num. j ∈ image(p, V) ∖ {i} ∧ p(fst(σ(d))) = j",
			Derive(func(b *Argument) {
				d := b.FixAs[Prod[Nat, Nat]]("d")
				leaving := b.Assume()
				far := b.Have(
					"the far end of d is a vertex",
					"fst(σ(d)) ∈ V",
					BySets(leaving, parts[2].At(d), port_map.PortDartMember.At(V, σ.Apply(d))))
				b.Take(b.TermAs[Nat]("p(fst(σ(d)))"))
				b.Show(
					"its key is a key other than i",
					BySets(far, leaving))
			}))
		fibres := a.Have(
			"the leaving darts towards a key j number the multiplicity of j",
			Statement{
				Binders:    "∀j:num.",
				Hypotheses: []string{"j ∈ image(p, V) ∖ {i}"},
				Conclusion: "has_size({d:prod(num, num) | d ∈ «boundary» ∧ p(fst(σ(d))) = j}, " +
					"    port_multiplicity(V, σ, p, i, j))",
			},
			Derive(func(b *Argument) {
				j := b.FixAs[Nat]("j")
				other := b.Assume()
				same := b.Have(
					"they are the darts from i to j",
					"{d:prod(num, num) | d ∈ «boundary» ∧ p(fst(σ(d))) = j} = "+
						"{d:prod(num, num) | d ∈ port_darts(V) ∧ p(fst(d)) = i ∧ p(fst(σ(d))) = j}",
					BySets(other))
				towards := b.TermAs[Set[Prod[Nat, Nat]]]("{d:prod(num, num) | d ∈ «boundary» ∧ p(fst(σ(d))) = j}")
				b.Show(
					"a finite set has its number of elements",
					By(
						same,
						finiteBoundary,
						PortMultiplicityDef.At(V, σ, p, i, j),
						finite_set.FiniteRestrict.At(boundary,
							b.TermAs[Set[Prod[Nat, Nat]]]("λd:prod(num, num). p(fst(σ(d))) = j")),
						cardinality.FiniteHasSize.At(towards)))
			}))
		a.Show(
			"the leaving darts add up over the other keys",
			By(
				finiteBoundary,
				destination,
				fibres,
				PortLoadDef.At(V, σ, p, Q, i),
				nat_sum.CardByFibres.At(boundary,
					a.TermAs[Set[Nat]]("image(p, V) ∖ {i}"),
					a.TermAs[Fun2[Prod[Nat, Nat], Nat, Bool]]("λd:prod(num, num). λj:num. p(fst(σ(d))) = j"),
					a.TermAs[Fun[Nat, Nat]]("port_multiplicity(V, σ, p, i)"))))
	}),
})}

// NameClusters — distinct names cluster a port map into single vertices: each
// cluster is one vertex, hence connected, and its load is at most 1 + 4Q, since
// at most its four darts leave it.
var NameClusters = nameClustersThm{family.Add(registry.ProofEntry{
	Name: "NameClusters",
	Key:  "prop_8b3b8cadd3766ec1",
	Build: family.Theorem(Statement{
		Binders:    "∀V:set(num). ∀σ:(prod(num, num) → prod(num, num)). ∀p:(num → num). ∀Q:num.",
		Hypotheses: []string{"port_map_on(V, σ)", "injective_on(V, p)"},
		Conclusion: "port_clusters(V, σ, p) ∧ " +
			"(∀i:num. i ∈ image(p, V) ⇒ port_load(V, σ, p, Q, i) ≤ 1 + 4 * Q)",
	}, func(
		a *Argument,
		V *Expr[Set[Nat]],
		σ *Arrow[Prod[Nat, Nat], Prod[Nat, Nat]],
		p *Arrow[Nat, Nat],
		Q *Expr[Nat],
		portMap, distinct Fact,
	) {
		names := a.Unfolded(distinct, functions.InjectiveOnDef)
		alone := a.Have(
			"each vertex is alone in its cluster",
			"∀u:num. u ∈ V ⇒ {v:num | v ∈ V ∧ p(v) = p(u)} = {u}",
			Derive(func(b *Argument) {
				b.FixAs[Nat]("u")
				vertex := b.Assume()
				b.Show(
					"a vertex with the name of u is u",
					BySets(names, vertex))
			}))
		few := a.Have(
			"at most four darts leave a vertex",
			Statement{
				Binders:    "∀u:num.",
				Hypotheses: []string{"u ∈ V"},
				Conclusion: "card( " +
					"    {d:prod(num, num) | d ∈ port_darts(V) ∧ p(fst(d)) = p(u) ∧ p(fst(σ(d))) ≠ p(u)}) ≤ " +
					"4",
			},
			Derive(func(b *Argument) {
				u := b.FixAs[Nat]("u")
				vertex := b.Assume()
				ports := b.TermAs[Set[Nat]]("{k:num | k < 4}")
				atU := b.TermAs[Set[Nat]]("{u}")
				four := b.TermAs[Nat]("4")
				inside := b.Have(
					"they are darts at u",
					"{d:prod(num, num) | d ∈ port_darts(V) ∧ p(fst(d)) = p(u) ∧ p(fst(σ(d))) ≠ p(u)} ⊆ "+
						"set_cross({u}, {k:num | k < 4})",
					Derive(func(c *Argument) {
						c.Do(Simp(Fwd(set_basic.SubsetDef)))
						d := c.FixAs[Prod[Nat, Nat]]("d")
						leaving := c.Assume()
						c.Show(
							"a dart named like u starts at u",
							BySets(
								names.At(c.TermAs[Nat]("fst(d)"), u),
								vertex,
								leaving,
								port_map.PortDartMember.At(V, d),
								set_product.InCrossProjections.At(atU, ports, d)))
					}))
				b.Show(
					"there are four darts at u",
					ByArith(
						inside,
						finite_set.FiniteSing.At(u),
						num_segment.FiniteBelowStrict.At(four),
						finite_set.FiniteProduct.At(atU, ports),
						cardinality.CardProduct.At(atU, ports),
						cardinality.CardSing.At(u),
						num_segment.CardBelowStrict.At(four),
						cardinality.CardSubset.At(
							b.TermAs[Set[Prod[Nat, Nat]]]("{d:prod(num, num) | "+
								"    d ∈ port_darts(V) ∧ p(fst(d)) = p(u) ∧ p(fst(σ(d))) ≠ p(u)}"),
							b.TermAs[Set[Prod[Nat, Nat]]]("set_cross({u}, {k:num | k < 4})"))))
			}))
		connected := a.Have(
			"each cluster is connected",
			"port_clusters(V, σ, p)",
			Derive(func(b *Argument) {
				b.Do(Simp(Fwd(port_map.PortClustersDef)))
				b.FixAs[Nat]("i")
				key := b.Assume()
				u, named := b.ObtainAs[Nat](
					"i names a vertex u",
					"∃u:num. u ∈ V ∧ p(u) = i",
					BySets(key))
				parts := b.Conjuncts(
					named,
					"u is a vertex",
					"u is named i")
				b.Do(parts[1].RwRev())
				b.Show(
					"the cluster of u is {u}, and a single vertex is connected",
					GroupPremises(parts[0], alone.At(u)).Rw(),
					BySets(simple_graph.ConnectedDef, simple_graph.ReachableReflexive))
			}))
		light := a.Have(
			"each cluster has load at most 1 + 4Q",
			"∀i:num. i ∈ image(p, V) ⇒ port_load(V, σ, p, Q, i) ≤ 1 + 4 * Q",
			Derive(func(b *Argument) {
				b.FixAs[Nat]("i")
				key := b.Assume()
				u, named := b.ObtainAs[Nat](
					"i names a vertex u",
					"∃u:num. u ∈ V ∧ p(u) = i",
					BySets(key))
				parts := b.Conjuncts(
					named,
					"u is a vertex",
					"u is named i")
				b.Do(parts[1].RwRev())
				b.Show(
					"one vertex, and at most four darts leaving it",
					ByArith(
						parts[0],
						alone.At(u),
						few.At(u),
						cardinality.CardSing.At(u),
						portMap,
						PortLoadByDarts.At(V, σ, p, Q, p.Apply(u))))
			}))
		a.Show(
			"both",
			By(connected, light))
	}),
})}

// CertifiedRounds — n rounds of certified clustering. For every Q and n there
// is an exponent e such that, for every bound M on the names, a radius-one
// test t over the alphabet (M + 2)^e and a key reader r certify a clustering
// of every port map named below M: exactly one labeling passes the test, and
// for a passing labeling the clusters of its keys are connected, every key is
// the name of a vertex of its cluster, every load is at most 1025ⁿ(1 + 4Q), and
// at every k the map is sparse at, Q times the crossing count is at most the
// mean (4095/4096)ⁿ·4Q·#V + (1 − (4095/4096)ⁿ)·(#V + 1025ⁿ(1 + 4Q)·k), its
// denominators cleared. By induction on n: at n = 0 the names are the labels,
// each vertex a cluster of its own; a further round is a ClusterRound over
// the clustering so far, and SeparatorProgress bounds the merged clusters.
var CertifiedRounds = certifiedRoundsThm{family.Add(registry.ProofEntry{
	Name: "CertifiedRounds",
	Key:  "prop_b47c4c78706f411b",
	Build: family.Theorem(Statement{
		Binders: "∀Q n:num.",
		Conclusion: "∃e:num. " +
			"∀M:num. " +
			"∃t:(num → num → (num → num) → (num → num) → (num → num) → bool). " +
			"∃r:(num → num). " +
			"∀V:set(num). " +
			"∀σ:(prod(num, num) → prod(num, num)). " +
			"∀p:(num → num). " +
			"    port_map_on(V, σ) ∧ port_names(V, M, p) ⇒ " +
			"    (∃!z:(num → num). port_checks(V, σ, p, (M + 2) ^ e, t, z)) ∧ " +
			"    (∀z:(num → num). " +
			"        port_checks(V, σ, p, (M + 2) ^ e, t, z) ⇒ " +
			"        port_rounds_invariant(V, σ, p, Q, n, «cap», λu:num. r(z(u))))",
		Abbrev: Abbrev{
			{Name: "cap", Text: "1025 ^ n * (1 + 4 * Q)"},
		},
	}, func(a *Argument, Q, n *Expr[Nat]) {
		a.Induct(n)
		a.Base(
			"at n = 0 the names are the labels, and the test reads its own name",
			func(b *Argument) {
				b.Take(b.TermAs[Nat]("1"))
				b.FixAs[Nat]("M")
				b.Take(b.Term("λa:num. λx:num. λP N Z:(num → num). x = a"))
				b.Take(b.TermAs[Fun[Nat, Nat]]("λx:num. x"))
				V := b.FixAs[Set[Nat]]("V")
				σ := b.FixAs[Fun[Prod[Nat, Nat], Prod[Nat, Nat]]]("σ")
				b.FixAs[Fun[Nat, Nat]]("p")
				given := b.Conjuncts(
					b.Assume(),
					"σ is a port map on V",
					"the names are distinct and below M")
				portMap := given[0]
				names := b.Conjuncts(
					b.Unfolded(given[1], port_tree_label.PortNamesDef),
					"the names are distinct",
					"the names are below M")
				alphabet := b.TermAs[Nat]("(M + 2) ^ 1")
				passes := b.Have(
					"a labeling passes exactly when it is the names on V and 0 off V",
					"∀y:num → num. "+
						"    port_checks(V, σ, p, (M + 2) ^ 1, λa:num. λx:num. λP N Z:(num → num). x = a, y) ⇔ "+
						"    y = (λu:num. COND(u ∈ V, p(u), 0))",
					Derive(func(c *Argument) {
						y := c.FixAs[Fun[Nat, Nat]]("y")
						c.Iff()
						c.Forward(
							"a passing labeling is 0 off V and the name on V",
							func(d *Argument, pass Fact) {
								d.Show(
									"pointwise: 0 off V by the alphabet, the name on V by the test",
									Funext(),
									BySets(d.Unfolded(pass, port_tree_label.PortChecksDef), LabelAlphabet.At(V, alphabet, y)))
							})
						c.Backward(
							"the names on V, 0 off V, pass",
							func(d *Argument, named Fact) {
								below := d.Have(
									"the names lie below (M + 2)^1",
									"∀u:num. u ∈ V ⇒ p(u) < (M + 2) ^ 1",
									ByArith(names[1], nat_arith.PowOne.At(d.TermAs[Nat]("M + 2"))))
								d.Do(named.Rw())
								d.Show(
									"its letters lie in the alphabet, and the test reads each name",
									BySets(
										below,
										port_tree_label.PortChecksDef,
										LabelAlphabet.At(V, alphabet, d.TermAs[Fun[Nat, Nat]]("λu:num. COND(u ∈ V, p(u), 0)"))))
							})
					}))
				b.Show(
					"one labeling passes, and its clusters are the single vertices",
					SplitConj(
						Case(
							"the names on V, 0 off V, are the passing labeling",
							Derive(func(c *Argument) {
								c.Take(c.TermAs[Fun[Nat, Nat]]("λu:num. COND(u ∈ V, p(u), 0)"))
								c.Show(
									"by the characterization",
									By(passes))
							})),
						Case(
							"a passing labeling is the names on V, whose clusters are single vertices",
							Derive(func(c *Argument) {
								z := c.FixAs[Fun[Nat, Nat]]("z")
								pass := c.Assume()
								agree := c.Have(
									"z is the names on V",
									"∀u:num. u ∈ V ⇒ z(u) = p(u)",
									By(passes.At(z), pass))
								distinct := c.Have(
									"the labels of z are distinct on V",
									"injective_on(V, λu:num. z(u))",
									By(agree, names[0], functions.InjectiveOnDef))
								labels := c.TermAs[Fun[Nat, Nat]]("λu:num. z(u)")
								single := c.Conjuncts(
									GroupPremises(portMap, distinct, NameClusters.At(V, σ, labels, Q)),
									"the clusters of z are single vertices, hence connected",
									"each has load at most 1 + 4Q")
								light := c.Have(
									"each load is at most 1025⁰(1 + 4Q)",
									"∀i:num. i ∈ image(λu:num. z(u), V) ⇒ port_load(V, σ, λu:num. z(u), Q, i) ≤ 1025 ^ 0 * (1 + 4 * Q)",
									ByArith(single[1]))
								c.Show(
									"connected, keyed by the names, light, and crossing at most four darts a vertex",
									Unfold(PortRoundsInvariantDef),
									SplitConj(
										Case(
											"each vertex is its own cluster and names it",
											By(single[0], agree, light)),
										Case(
											"Q·cross ≤ 4Q·#V",
											ByArith(portMap, PortCrossBound.At(V, σ, labels)))))
							}))))
			})
		a.Step(
			"one more round: a cluster round over the clustering so far",
			func(b *Argument, ih Fact) {
				capN := b.TermAs[Nat]("«cap»")
				_, round := b.UnpackAs[Nat](ClusterRound.At(Q, capN), "c")
				_, rounds := b.UnpackAs[Nat](ih, "e")
				b.Take(b.TermAs[Nat]("e + c"))
				M := b.FixAs[Nat]("M")
				t, r, scheme := b.Unpack2As[
					Fun[Nat, Fun[Nat, Fun3[Fun[Nat, Nat], Fun[Nat, Nat], Fun[Nat, Nat], Bool]]],
					Fun[Nat, Nat],
				](rounds.At(M), "t", "r")
				old := b.Have(
					"in particular the clusters after n rounds are connected, keyed by names and light",
					Statement{
						Binders:    "∀V:set(num). ∀σ:(prod(num, num) → prod(num, num)). ∀p:(num → num).",
						Hypotheses: []string{"port_map_on(V, σ)", "port_names(V, M, p)"},
						Conclusion: "(∃!z:(num → num). port_checks(V, σ, p, (M + 2) ^ e, t, z)) ∧ " +
							"(∀z:(num → num). " +
							"    port_checks(V, σ, p, (M + 2) ^ e, t, z) ⇒ " +
							"    port_clusters(V, σ, λu:num. r(z(u))) ∧ " +
							"    (∀u:num. u ∈ V ⇒ ∃v:num. v ∈ V ∧ p(v) = r(z(u)) ∧ r(z(v)) = r(z(u))) ∧ " +
							"    (∀i:num. i ∈ image(λu:num. r(z(u)), V) ⇒ port_load(V, σ, λu:num. r(z(u)), Q, i) ≤ «cap»))",
					},
					By(b.Unfolded(scheme, PortRoundsInvariantDef)))
				t1, r1, _, next := b.Unpack3As[
					Fun[Nat, Fun[Nat, Fun3[Fun[Nat, Nat], Fun[Nat, Nat], Fun[Nat, Nat], Bool]]],
					Fun[Nat, Nat],
					Fun[Nat, Nat],
				](GroupPremises(old, round.At(M, b.TermAs[Nat]("(M + 2) ^ e"), t, r)), "t₁", "r₁", "s")
				b.Take(t1)
				b.Take(r1)
				b.Do(Simp(Fwd(nat_arith.PowAdd)))
				V := b.FixAs[Set[Nat]]("V")
				σ := b.FixAs[Fun[Prod[Nat, Nat], Prod[Nat, Nat]]]("σ")
				p := b.FixAs[Fun[Nat, Nat]]("p")
				given := b.Assume()
				portMap := b.Conjuncts(
					given,
					"σ is a port map on V",
					"the names are distinct and below M")[0]
				after := b.Conjuncts(
					GroupPremises(given, next.At(V, σ, p)),
					"exactly one labeling passes the new test",
					"a passing labeling reads an old passing labeling and a merge of its clusters")
				before := b.Conjuncts(
					GroupPremises(given, scheme.At(V, σ, p)),
					"exactly one labeling passes the old test",
					"the clusters of an old passing labeling are connected, keyed by names, light and few-crossing")
				b.Show(
					"one labeling passes, and its keys are the merged keys of the round before",
					SplitConj(
						Case(
							"exactly one labeling passes the new test",
							By(after[0])),
						Case(
							"the keys of a passing labeling are the merge of the clusters of the round before",
							Derive(func(d *Argument) {
								z := d.FixAs[Fun[Nat, Nat]]("z")
								pass := d.Assume()
								reads := d.Conjuncts(
									GroupPremises(pass, after[1].At(z)),
									"s ∘ z passes the old test",
									"the new keys are a merge of the old keys of s ∘ z")
								f, merging := d.UnpackAs[Fun[Nat, Nat]](reads[1], "f")
								merge := d.Conjuncts(
									merging,
									"f is a merge map of the old clusters",
									"on V the new keys are the merged old keys")
								prior := d.Conjuncts(
									d.Unfolded(
										GroupPremises(reads[0], before[1].At(d.TermAs[Fun[Nat, Nat]]("λw:num. s(z(w))"))),
										PortRoundsInvariantDef),
									"the old clusters are connected",
									"every old key names a vertex of its cluster",
									"every old cluster has load at most «cap»",
									"the old crossings obey the bound of round n")
								q := d.TermAs[Fun[Nat, Nat]]("λw:num. r(s(z(w)))")
								merged := d.Conjuncts(
									GroupPremises(portMap, prior[0], merge[0], prior[2], SeparatorProgress.At(V, σ, q, Q, f, capN)),
									"the merged clusters are connected",
									"every merged cluster has load at most 1025·«cap»",
									"at every k the map is sparse at, the crossings shrink towards #V + «cap»·k")
								same := d.Conjuncts(
									GroupPremises(
										portMap,
										merge[1],
										PortLabelsOnVertices.At(
											V,
											σ,
											d.TermAs[Fun[Nat, Nat]]("λw:num. r₁(z(w))"),
											d.TermAs[Fun[Nat, Nat]]("λw:num. f(r(s(z(w))))"))),
									"the new keys are the merged keys",
									"the new clusters are the merged clusters",
									"so are the crossing darts",
									"and the loads")
								connected := d.Have(
									"the new clusters are connected",
									"port_clusters(V, σ, λw:num. r₁(z(w)))",
									By(same[1], merged[0]))
								named := d.Have(
									"every new key names a vertex of its cluster",
									"∀u:num. u ∈ V ⇒ ∃v:num. v ∈ V ∧ p(v) = r₁(z(u)) ∧ r₁(z(v)) = r₁(z(u))",
									Derive(func(g *Argument) {
										u := g.FixAs[Nat]("u")
										vertex := g.Assume()
										v, keyed := g.UnpackAs[Nat](
											GroupPremises(merge[0], prior[1], vertex, MergedKeysAreNames.At(V, σ, p, q, f, Q, u)),
											"v")
										g.Take(v)
										g.Show(
											"on V the new key is the merged key",
											By(Normalized, keyed, merge[1].At(u), merge[1].At(v), vertex))
									}))
								light := d.Have(
									"every new cluster has load at most 1025^(n + 1)(1 + 4Q)",
									Statement{
										Binders:    "∀i:num.",
										Hypotheses: []string{"i ∈ image(λw:num. r₁(z(w)), V)"},
										Conclusion: "port_load(V, σ, λw:num. r₁(z(w)), Q, i) ≤ 1025 ^ suc(n) * (1 + 4 * Q)",
									},
									Derive(func(g *Argument) {
										g.Do(same[0].Rw())
										i := g.FixAs[Nat]("i")
										key := g.Assume()
										g.Show(
											"the merged load is at most 1025·«cap»",
											Simp(Fwd(nat_arith.NatPow)),
											ByArith(GroupPremises(key, merged[1].At(i)), same[3].At(Q, i)))
									}))
								d.Show(
									"connected, keyed by names, light, and fewer crossings",
									Unfold(PortRoundsInvariantDef),
									SplitConj(
										Case(
											"the new clusters are connected, keyed by names and light",
											By(connected, named, light)),
										Case(
											"the crossing bound moves one round on",
											Derive(func(g *Argument) {
												k := g.FixAs[Nat]("k")
												sparse := g.Assume()
												scaled := g.Have(
													"the shrinking scaled by 4096ⁿ",
													"4096 ^ n * "+
														"(Q * port_cross(V, σ, λw:num. r(s(z(w)))) + "+
														"    4096 * Q * port_cross(V, σ, λw:num. f(r(s(z(w)))))) ≤ "+
														"4096 ^ n * (4096 * (Q * port_cross(V, σ, λw:num. r(s(z(w))))) + card(V) + «cap» * k)",
													ByArith(GroupPremises(sparse, merged[2].At(k))))
												wider := g.Have(
													"4095ⁿ ≤ 4096ⁿ",
													"4095 ^ n * (1024 * («cap» * k)) ≤ 4096 ^ n * (1024 * («cap» * k))",
													ByArith(nat_order.PowBaseMonotone.At(g.TermAs[Nat]("4095"), g.TermAs[Nat]("4096"), n)))
												g.Show(
													"the bound of round n, with one more factor of 4096 and 4095",
													Simp(Fwd(nat_arith.NatPow)),
													ByArith(GroupPremises(sparse, prior[3].At(k)), scaled, same[2], wider))
											}))))
							}))))
			})
	}),
})}

// SchemeFromRounds — the invariants that 4096·b merge rounds leave give the
// separator scheme of compression factor a with clusters of at most
// K = 1025^(4096b)(4Q + 1) vertices, for 2a ≤ Q and 4Q ≤ 2^b: a cluster's size
// is part of its load, at most K, and Bernoulli's inequality gives
// 2·4095^4096 ≤ 4096^4096, so 4Q·4095^(4096b) ≤ 4096^(4096b): the crossing
// bound after the rounds then leaves Q·cross ≤ 2#V + K·k, which 2a ≤ Q halves.
var SchemeFromRounds = schemeFromRoundsThm{family.Add(registry.ProofEntry{
	Name: "SchemeFromRounds",
	Key:  "prop_7e622033d585edfd",
	Build: family.Theorem(Statement{
		Binders: "∀a Q b M A:num. " +
			"∀t:(num → num → (num → num) → (num → num) → (num → num) → bool). " +
			"∀r:(num → num).",
		Hypotheses: []string{
			"2 * a ≤ Q",
			"4 * Q ≤ 2 ^ b",
			"∀V:set(num). ∀σ:(prod(num, num) → prod(num, num)). ∀p:(num → num). " +
				"    port_map_on(V, σ) ∧ port_names(V, M, p) ⇒ " +
				"    (∃!z:(num → num). port_checks(V, σ, p, A, t, z)) ∧ " +
				"    (∀z:(num → num). " +
				"        port_checks(V, σ, p, A, t, z) ⇒ " +
				"        port_rounds_invariant(V, σ, p, Q, 4096 * b, «cap», λu:num. r(z(u))))",
		},
		Conclusion: "port_scheme(a, «K», M, A, t, r)",
		Abbrev: Abbrev{
			{Name: "cap", Text: "1025 ^ (4096 * b) * (1 + 4 * Q)"},
		},
	}, func(
		arg *Argument,
		a, Q, b, M, A *Expr[Nat],
		t *Arrow[Nat, Fun[Nat, Fun3[Fun[Nat, Nat], Fun[Nat, Nat], Fun[Nat, Nat], Bool]]],
		r *Arrow[Nat, Nat],
		half, room, rounds Fact,
	) {
		powers := arg.Have(
			"Bernoulli's inequality for c ≥ 4095 steps, (1 + 1/4095)^c ≥ 2, raised to the b-th power",
			"∀c:num. 4095 ≤ c ⇒ 2 ^ b * 4095 ^ (c * b) ≤ 4096 ^ (c * b)",
			Derive(func(d *Argument) {
				c := d.FixAs[Nat]("c")
				steps := d.Assume()
				twice := d.Have(
					"Bernoulli's inequality: (1 + 1/4095)^c ≥ 1 + c/4095 ≥ 2",
					"2 * 4095 ^ c ≤ 4096 ^ c",
					ByArith(steps, nat_order.PowBernoulli.At(d.TermAs[Nat]("4095"), c)))
				d.Show(
					"its b-th power",
					Simp(Fwd(nat_arith.PowPow), Rev(nat_arith.MulPowDistrib)),
					By(twice, nat_order.PowBaseMonotone))
			}))
		arg.Do(Unfold(PortSchemeDef))
		V := arg.FixAs[Set[Nat]]("V")
		σ := arg.FixAs[Fun[Prod[Nat, Nat], Prod[Nat, Nat]]]("σ")
		p := arg.FixAs[Fun[Nat, Nat]]("p")
		given := arg.Assume()
		certified := arg.Conjuncts(
			GroupPremises(given, rounds.At(V, σ, p)),
			"exactly one labeling passes",
			"a passing labeling clusters after 4096·b rounds")
		arg.Show(
			"one labeling passes, and its clusters are small and few-crossing",
			SplitConj(
				Case(
					"exactly one labeling passes",
					By(certified[0])),
				Case(
					"the clusters of a passing labeling are connected, small, named and few-crossing",
					Derive(func(d *Argument) {
						z := d.FixAs[Fun[Nat, Nat]]("z")
						pass := d.Assume()
						d.Do(Simp(Fwd(PortCutDef)))
						after := d.Conjuncts(
							d.Unfolded(GroupPremises(pass, certified[1].At(z)), PortRoundsInvariantDef),
							"the clusters are connected",
							"every key names a vertex of its cluster",
							"every load is at most K",
							"the crossings obey the bound after 4096·b rounds")
						keys := d.TermAs[Fun[Nat, Nat]]("λw:num. r(z(w))")
						small := d.Have(
							"every cluster has at most K vertices",
							"∀u:num. u ∈ V ⇒ card({v:num | v ∈ V ∧ r(z(v)) = r(z(u))}) ≤ «K»",
							Derive(func(g *Argument) {
								u := g.FixAs[Nat]("u")
								vertex := g.Assume()
								key := g.TermAs[Nat]("r(z(u))")
								light := g.Have(
									"the cluster of u has load at most K",
									"port_load(V, σ, λw:num. r(z(w)), Q, r(z(u))) ≤ «K»",
									ByArith(vertex, set_image.FunInImage.At(keys, V, u), after[2].At(key)))
								g.Show(
									"its size is part of its load",
									ByArith(light, PortLoadDef.At(V, σ, keys, Q, key)))
							}))
						d.Show(
							"connected, small and named, and a·cross ≤ #V + K·k",
							SplitConj(
								Case(
									"connected, small and named",
									By(after[0], after[1], small)),
								Case(
									"a·cross ≤ #V + K·k at every k the map is sparse at",
									Derive(func(g *Argument) {
										k := g.FixAs[Nat]("k")
										sparse := g.Assume()
										wide := g.Have(
											"4Q·4095^(4096b) ≤ 2^b·4095^(4096b) ≤ 4096^(4096b), times #V",
											"4 * Q * 4095 ^ (4096 * b) * card(V) ≤ 4096 ^ (4096 * b) * card(V)",
											ByArith(room, powers.At(g.TermAs[Nat]("4096"))))
										scaled := g.Have(
											"the crossing bound after 4096·b rounds, with 4095^(4096b)·4Q·#V ≤ 4096^(4096b)·#V",
											"4096 ^ (4096 * b) * (Q * port_cross(V, σ, λw:num. r(z(w)))) ≤ "+
												"4096 ^ (4096 * b) * (2 * card(V) + «K» * k)",
											ByArith(GroupPremises(sparse, after[3].At(k)), wide))
										g.Show(
											"divide by 4096^(4096b), and 2a ≤ Q",
											ByArith(half, scaled))
									}))))
					}))))
	}),
})}

// ExplicitSeparator — the certified separator with its parameters written out:
// for 2a ≤ Q and 4Q ≤ 2^b, CertifiedRounds at Q run for 4096·b rounds
// certifies clusters whose invariants give the scheme with clusters of at most
// K = 1025^(4096b)(4Q + 1) vertices (SchemeFromRounds).
var ExplicitSeparator = explicitSeparatorThm{family.Add(registry.ProofEntry{
	Name: "ExplicitSeparator",
	Key:  "prop_159b6f8bcccffb8a",
	Reading: "For 2a ≤ Q and 4Q ≤ 2^b, 4096·b certified rounds give unique radius-one " +
		"certificates whose clusters are connected, keyed by names, of size at most K = " +
		"1025^(4096b)(4Q + 1), with a·cross ≤ #V + K·k under port_sparse(V, σ, k).",
	Build: family.Theorem(Statement{
		Binders: "∀a Q b:num.",
		Hypotheses: []string{
			"2 * a ≤ Q",
			"4 * Q ≤ 2 ^ b",
		},
		Conclusion: "∃e:num. " +
			"∀M:num. " +
			"∃t:(num → num → (num → num) → (num → num) → (num → num) → bool). " +
			"∃r:(num → num). " +
			"    port_scheme(a, «K», M, (M + 2) ^ e, t, r)",
	}, func(arg *Argument, a, Q, b *Expr[Nat], half, room Fact) {
		e, rounds := arg.UnpackAs[Nat](CertifiedRounds.At(Q, arg.TermAs[Nat]("4096 * b")), "e")
		arg.Take(e)
		M := arg.FixAs[Nat]("M")
		t, r, scheme := arg.Unpack2As[
			Fun[Nat, Fun[Nat, Fun3[Fun[Nat, Nat], Fun[Nat, Nat], Fun[Nat, Nat], Bool]]],
			Fun[Nat, Nat],
		](rounds.At(M), "t", "r")
		arg.Take(t)
		arg.Take(r)
		arg.Show(
			"the invariants after 4096·b rounds give the scheme",
			By(half, room, scheme, SchemeFromRounds.At(a, Q, b, M, arg.TermAs[Nat]("(M + 2) ^ e"), t, r)))
	}),
})}

// CertifiedSeparator — the certified separator with its parameters left
// existential: ExplicitSeparator at Q = 2a and b = 4Q, with
// K = 1025^(4096b)(4Q + 1).
var CertifiedSeparator = certifiedSeparatorThm{family.Add(registry.ProofEntry{
	Name: "CertifiedSeparator",
	Key:  "prop_b66f0a912686c78c",
	Reading: "For each compression factor a there are fixed K,e giving " +
		"unique radius-one certificates for injectively named vertices. Clusters " +
		"are connected of size at most K and Sparse(k) implies a·cross ≤ #V + Kk.",
	Build: family.Theorem(
		"∀a:num. "+
			"∃K e:num. "+
			"∀M:num. "+
			"∃t:(num → num → (num → num) → (num → num) → (num → num) → bool). "+
			"∃r:(num → num). "+
			"    port_scheme(a, K, M, (M + 2) ^ e, t, r)",
		func(arg *Argument, a *Expr[Nat]) {
			Q, QDef := arg.LetAs[Nat]("Q", "2 * a")
			b, bDef := arg.LetAs[Nat]("b", "4 * Q")
			arg.Take(arg.TermAs[Nat]("1025 ^ (4096 * b) * (4 * Q + 1)"))
			bounds := arg.Have(
				"Q = 2a, and 4Q = b < 2^b",
				"2 * a ≤ Q ∧ 4 * Q ≤ 2 ^ b",
				ByArith(QDef, bDef, nat_order.LessThanPowTwoSelf.At(b)))
			arg.Show(
				"the explicit separator at Q and b",
				By(bounds, ExplicitSeparator.At(a, Q, b)))
		}),
})}

// SchemeClusterPositive — the cluster bound of a separator scheme that admits a name is positive.
// On the one vertex 0 with every dart open and the name 0, the scheme's labelling exists, and the
// cluster of the vertex, which holds the vertex itself, has at most K members.
var SchemeClusterPositive = schemeClusterPositiveThm{family.Add(registry.ProofEntry{
	Name: "SchemeClusterPositive",
	Key:  "prop_fc95b45ca6c27a6f",
	Build: family.Theorem(Statement{
		Binders: "∀a K M A:num. " +
			"∀t:(num → num → (num → num) → (num → num) → (num → num) → bool). " +
			"∀r:(num → num).",
		Hypotheses: []string{
			"0 < M",
			"port_scheme(a, K, M, A, t, r)",
		},
		Conclusion: "0 < K",
	},
		func(
			arg *Argument,
			a, K, M, A *Expr[Nat],
			t *Expr[Fun[Nat, Fun[Nat, Fun3[Fun[Nat, Nat], Fun[Nat, Nat], Fun[Nat, Nat], Bool]]]],
			r *Arrow[Nat, Nat],
			named, scheme Fact,
		) {
			vertex := arg.TermAs[Set[Nat]]("{0}")
			open := arg.TermAs[Fun[Prod[Nat, Nat], Prod[Nat, Nat]]]("λd:prod(num, num). d")
			name := arg.TermAs[Fun[Nat, Nat]]("λu:num. 0")
			zero := arg.TermAs[Nat]("0")
			portMap := arg.Have(
				"the identity is a port map on the vertex 0, every dart open",
				"port_map_on({0}, λd:prod(num, num). d)",
				BySets(port_map.PortMapOnDef.At(vertex, open), finite_set.FiniteSing))
			names := arg.Have(
				"the name 0 names the vertex below M",
				"port_names({0}, M, λu:num. 0)",
				BySets(
					named,
					port_tree_label.PortNamesDef.At(vertex, M, name),
					functions.InjectiveOnDef.At(vertex, name)))
			clauses := arg.Conjuncts(
				arg.Simplified(scheme, Fwd(PortSchemeDef)),
				"a named port map has exactly one checked labelling",
				"whose keys cut the map")
			z, checked := arg.ObtainAs[Fun[Nat, Nat]](
				"the scheme labels the vertex",
				"∃z:(num → num). port_checks({0}, λd:prod(num, num). d, λu:num. 0, A, t, z)",
				By(clauses[0].At(vertex, open, name), portMap, names))
			inside := arg.Have(
				"0 is the vertex",
				"0 ∈ {0}",
				BySets())
			bound := arg.Have(
				"the cluster of the vertex has at most K members",
				"card({v:num | v ∈ {0} ∧ r(z(v)) = r(z(0))}) ≤ K",
				By(
					clauses[1].At(vertex, open, name, z),
					portMap,
					names,
					checked,
					inside,
					PortCutLeaders.At(vertex, open, a, K, name, arg.TermAs[Fun[Nat, Nat]]("λu:num. r(z(u))"), zero)))
			cluster := arg.Have(
				"and it is the vertex alone",
				"{v:num | v ∈ {0} ∧ r(z(v)) = r(z(0))} = {0}",
				BySets())
			arg.Show(
				"so K is at least 1",
				ByArith(cluster, bound, cardinality.CardSing.At(zero)))
		}),
})}
