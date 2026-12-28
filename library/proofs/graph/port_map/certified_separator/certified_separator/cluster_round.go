package certified_separator

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/certified_separator/port_tree_label"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/port_map"
	"github.com/euc-ai/xugo/library/proofs/graph/simple_graph"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_div_mod"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/registry"
)

// ClusterTable — a set of rows that holds the row of every vertex of a
// connected cluster is the cluster's table exactly when its rows carry
// distinct names and are connected through the links they record. A row
// records its vertex's name in field 0, and for each port i the name and the
// key of the far end in fields i + 1 and i + 5; a link joins a row to the row
// named at a port whose far key is the cluster's. Forward: the rows of the
// cluster are closed under the links, since a link from a vertex's row ends at
// the one row named like the far end, so they are the whole table. Backward:
// a part of the cluster's table that holds a row and is closed under the links
// holds the rows along every edge of the cluster, hence all of them.
var ClusterTable = clusterTableThm{family.Add(registry.ProofEntry{
	Name: "ClusterTable",
	Key:  "prop_bbc74aa3a8e25d46",
	Build: family.Theorem(Statement{
		Binders: "∀V:set(num). " +
			"∀σ:(prod(num, num) → prod(num, num)). " +
			"∀p q:(num → num). " +
			"∀ρ:(num → num → num). " +
			"∀T:set(num → num). " +
			"∀u:num.",
		Hypotheses: []string{
			"port_map_on(V, σ)",
			"injective_on(V, p)",
			"u ∈ V",
			"graph_connected(«C», port_simple(σ))",
			"∀v:num. " +
				"    v ∈ «C» ⇒ " +
				"    ρ(v) ∈ T ∧ " +
				"    ρ(v, 0) = p(v) ∧ " +
				"    (∀i:num. i < 4 ⇒ ρ(v, i + 1) = p(fst(σ((v, i)))) ∧ ρ(v, i + 5) = q(fst(σ((v, i)))))",
		},
		Conclusion: "injective_on(T, λr:(num → num). r(0)) ∧ «closed»(T, q(u)) ⇔ T = image(ρ, «C»)",
	}, func(
		a *Argument,
		V *Expr[Set[Nat]],
		σ *Arrow[Prod[Nat, Nat], Prod[Nat, Nat]],
		p, q *Arrow[Nat, Nat],
		ρ *Arrow2[Nat, Nat, Nat],
		T *Expr[Set[Fun[Nat, Nat]]],
		u *Expr[Nat],
		portMap, names, vertex, connected, rows Fact,
	) {
		cluster := a.TermAs[Set[Nat]]("«C»")
		table := a.TermAs[Set[Fun[Nat, Nat]]]("image(ρ, «C»)")
		edges := a.TermAs[Fun2[Nat, Nat, Bool]]("port_simple(σ)")
		a.Iff()
		a.Forward(
			"distinct names and connected links leave only the rows of the cluster",
			func(b *Argument, checked Fact) {
				parts := b.Conjuncts(
					checked,
					"the rows of T carry distinct names",
					"T is connected through its links")
				stays := b.Have(
					"a link from a row of the cluster ends at a row of the cluster",
					Statement{
						Binders: "∀r s:(num → num). ∀i:num.",
						Hypotheses: []string{
							"r ∈ image(ρ, «C»)",
							"i < 4",
							"r(i + 5) = q(u)",
							"s ∈ T",
							"s(0) = r(i + 1)",
						},
						Conclusion: "s ∈ image(ρ, «C»)",
					},
					Derive(func(c *Argument) {
						c.FixAs[Fun[Nat, Nat]]("r")
						c.FixAs[Fun[Nat, Nat]]("s")
						i := c.FixAs[Nat]("i")
						link := c.Conjuncts(
							c.Assume(),
							"r is a row of the cluster",
							"i is a port",
							"the far key at port i is the cluster's",
							"s is a row of T",
							"s is named like the far end of port i")
						v, from := c.ObtainAs[Nat](
							"r is the row of a vertex v of the cluster",
							"∃v:num. v ∈ «C» ∧ r = ρ(v)",
							BySets(link[0]))
						w := c.TermAs[Nat]("fst(σ((v, i)))")
						inside := c.Have(
							"the far end w of port i of v lies in the cluster",
							"fst(σ((v, i))) ∈ «C»",
							By(from, link[1], link[2], rows.At(v), port_map.PortMapDart.At(V, σ, v, i), portMap))
						same := c.Have(
							"s is the row of w, the one row of T named like w",
							"s = ρ(fst(σ((v, i))))",
							By(
								c.Unfolded(parts[0], functions.InjectiveOnDef),
								from,
								inside,
								link[1],
								link[3],
								link[4],
								rows.At(v),
								rows.At(w)))
						c.Show(
							"so s is a row of the cluster",
							BySets(same, inside))
					}))
				seeded := b.Have(
					"the rows of the cluster lie in T, and u has one",
					"image(ρ, «C») ⊆ T ∧ image(ρ, «C») ≠ ∅",
					BySets(rows, vertex))
				b.Show(
					"a nonempty part of T closed under the links is all of T",
					By(stays, seeded, parts[1].At(table)))
			})
		a.Backward(
			"the cluster's own table has distinct names and connected links",
			func(b *Argument, equal Fact) {
				distinct := b.Have(
					"the rows of distinct vertices carry distinct names",
					"injective_on(image(ρ, «C»), λr:(num → num). r(0))",
					Derive(func(c *Argument) {
						c.Do(Simp(Fwd(functions.InjectiveOnDef)))
						c.FixAs[Fun[Nat, Nat]]("x")
						c.FixAs[Fun[Nat, Nat]]("y")
						both := c.Conjuncts(
							c.Assume(),
							"x is a row of the cluster",
							"y is a row of the cluster",
							"x and y carry one name")
						v, w, from := c.Obtain2As[Nat, Nat](
							"x and y are the rows of vertices v and w of the cluster",
							"∃v w:num. v ∈ «C» ∧ x = ρ(v) ∧ w ∈ «C» ∧ y = ρ(w)",
							BySets(both[0], both[1]))
						c.Show(
							"v and w carry one name, so they are one vertex",
							By(from, both[2], rows.At(v), rows.At(w), c.Unfolded(names, functions.InjectiveOnDef).At(v, w)))
					}))
				closed := b.Have(
					"the cluster's table is connected through its links",
					"«closed»(image(ρ, «C»), q(u))",
					Derive(func(c *Argument) {
						c.FixAs[Set[Fun[Nat, Nat]]]("X")
						given := c.Conjuncts(
							c.Assume(),
							"X is part of the table",
							"X is not empty",
							"X is closed under the links")
						step := c.Have(
							"an edge of the cluster carries a row in X to a row in X",
							"∀x y:num. x ∈ «C» ∧ y ∈ «C» ∧ port_simple(σ, x, y) ∧ ρ(x) ∈ X ⇒ ρ(y) ∈ X",
							Derive(func(d *Argument) {
								x := d.FixAs[Nat]("x")
								y := d.FixAs[Nat]("y")
								edge := d.Conjuncts(
									d.Assume(),
									"x lies in the cluster",
									"y lies in the cluster",
									"x and y are adjacent",
									"the row of x lies in X")
								i, port := d.ObtainAs[Nat](
									"the edge leaves x through a port i",
									"∃i:num. i < 4 ∧ fst(σ((x, i))) = y",
									By(edge[2], port_map.PortSimpleDef.At(σ, x, y), port_map.PortStepDef.At(σ, x, y)))
								d.Show(
									"the row of x links through port i to the row of y",
									By(
										Normalized,
										given[2].At(d.TermAs[Fun[Nat, Nat]]("ρ(x)"), d.TermAs[Fun[Nat, Nat]]("ρ(y)"), i),
										port,
										edge[0],
										edge[1],
										edge[3],
										rows.At(x),
										rows.At(y),
										set_image.FunInImage.At(ρ, cluster, y)))
							}))
						v, seed := c.ObtainAs[Nat](
							"some vertex v of the cluster has its row in X",
							"∃v:num. v ∈ «C» ∧ ρ(v) ∈ X",
							BySets(given[0], given[1]))
						all := c.Have(
							"every vertex of the cluster has its row in X",
							"∀w:num. w ∈ «C» ⇒ ρ(w) ∈ X",
							Derive(func(d *Argument) {
								w := d.FixAs[Nat]("w")
								inside := d.Assume()
								path := d.Have(
									"the cluster is connected, so w is reached from v",
									"graph_reachable(«C», port_simple(σ), v, w)",
									By(connected, seed, inside, simple_graph.ConnectedDef.At(cluster, edges)))
								d.Show(
									"membership in X travels along the edges from v to w",
									By(
										step,
										path,
										seed,
										simple_graph.ReachablePreserves.At(
											cluster,
											edges,
											d.TermAs[Set[Nat]]("λx:num. ρ(x) ∈ X"),
											v,
											w)))
							}))
						c.Show(
							"so X is the whole table",
							BySets(all, given[0]))
					}))
				b.Show(
					"T is the cluster's table",
					By(equal, distinct, closed))
			})
	}),
})}

// TableCounts — the table of a cluster counts its load and its
// multiplicities. A row records its vertex's name in field 0 and the key at
// the far end of port i in field i + 5. The pairs of a row of the table and a
// port are the images of the darts of the cluster under d ↦ (row of fst(d),
// snd(d)), one to one since distinct vertices have distinct names; so the
// pairs whose far key is j are as many as the darts from the cluster to j,
// and those whose far key is not the cluster's as many as its leaving darts.
var TableCounts = tableCountsThm{family.Add(registry.ProofEntry{
	Name: "TableCounts",
	Key:  "prop_1309578636d2a6fe",
	Build: family.Theorem(Statement{
		Binders: "∀V:set(num). " +
			"∀σ:(prod(num, num) → prod(num, num)). " +
			"∀p q:(num → num). " +
			"∀ρ:(num → num → num). " +
			"∀Q u:num.",
		Hypotheses: []string{
			"port_map_on(V, σ)",
			"injective_on(V, p)",
			"∀v:num. v ∈ «C» ⇒ ρ(v, 0) = p(v) ∧ (∀i:num. i < 4 ⇒ ρ(v, i + 5) = q(fst(σ((v, i)))))",
		},
		Conclusion: "«table load»(Q, image(ρ, «C»), q(u)) = port_load(V, σ, q, Q, q(u)) ∧ " +
			"(∀j:num. «table mult»(image(ρ, «C»), j) = port_multiplicity(V, σ, q, q(u), j))",
		Abbrev: Abbrev{
			{Name: "pairs", Text: "λB:num → bool. " +
				"    {(r, i) | r:num → num, i:num | r ∈ image(ρ, «C») ∧ i < 4 ∧ B(r(i + 5))}"},
			{Name: "darts", Text: "λB:num → bool. " +
				"    {d:prod(num, num) | d ∈ port_darts(V) ∧ q(fst(d)) = q(u) ∧ B(q(fst(σ(d))))}"},
		},
	}, func(
		a *Argument,
		V *Expr[Set[Nat]],
		σ *Arrow[Prod[Nat, Nat], Prod[Nat, Nat]],
		p, q *Arrow[Nat, Nat],
		ρ *Arrow2[Nat, Nat, Nat],
		Q, u *Expr[Nat],
		portMap, names, rows Fact,
	) {
		cluster := a.TermAs[Set[Nat]]("«C»")
		parts := a.Conjuncts(
			a.Unfolded(portMap, port_map.PortMapOnDef),
			"V is finite",
			"σ fixes what is not a dart",
			"σ is an involution of the darts")
		finiteCluster := a.Have(
			"the cluster is finite",
			"finite(«C»)",
			By(parts[0], finite_set.FiniteRestrict.At(V, a.TermAs[Fun[Nat, Bool]]("λv:num. q(v) = q(u)"))))
		distinct := a.Have(
			"distinct vertices of the cluster have distinct rows",
			"injective_on(«C», ρ)",
			Derive(func(b *Argument) {
				b.Do(Simp(Fwd(functions.InjectiveOnDef)))
				v := b.FixAs[Nat]("x")
				w := b.FixAs[Nat]("y")
				same := b.Assume()
				b.Show(
					"their rows carry their names, and distinct vertices have distinct names",
					By(same, rows.At(v), rows.At(w), b.Unfolded(names, functions.InjectiveOnDef).At(v, w)))
			}))
		counted := a.Have(
			"pairs of a row and a port whose far key satisfies "+
				"B number the darts of the cluster whose far key does",
			"∀B:num → bool. card(«pairs»(B)) = card(«darts»(B))",
			Derive(func(b *Argument) {
				b.FixAs[Fun[Nat, Bool]]("B")
				spread := b.TermAs[Fun[Prod[Nat, Nat], Prod[Fun[Nat, Nat], Nat]]](
					"λd:prod(num, num). (ρ(fst(d)), snd(d))")
				darts := b.TermAs[Set[Prod[Nat, Nat]]]("«darts»(B)")
				images := b.Have(
					"the pairs are the images of the darts under d ↦ (ρ(fst(d)), snd(d))",
					"«pairs»(B) = image(λd:prod(num, num). (ρ(fst(d)), snd(d)), «darts»(B))",
					Simp(Fwd(set_basic.Extension)),
					Derive(func(c *Argument) {
						c.FixAs[Prod[Fun[Nat, Nat], Nat]]("e")
						c.Iff()
						c.Forward(
							"a pair (ρ(v), i) is the image of the dart (v, i)",
							func(d *Argument, pair Fact) {
								v, i, found := d.Obtain2As[Nat, Nat](
									"the pair is (ρ(v), i) for a vertex v of the cluster and a port i",
									"∃v i:num. v ∈ «C» ∧ i < 4 ∧ B(ρ(v, i + 5)) ∧ e = (ρ(v), i)",
									BySets(pair))
								field := d.Have(
									"the row of v records the far key of port i",
									"ρ(v, i + 5) = q(fst(σ((v, i))))",
									By(found, rows.At(v)))
								d.Show(
									"(v, i) is a dart of the cluster whose far key satisfies B",
									BySets(found, field, port_map.PortDartAt.At(V, v, i), pairs.Fst.At(v, i), pairs.Snd.At(v, i)))
							})
						c.Backward(
							"the image of a dart (v, i) of the cluster is the pair (ρ(v), i)",
							func(d *Argument, imaged Fact) {
								δ, from := d.ObtainAs[Prod[Nat, Nat]](
									"the pair is the image of a dart δ",
									"∃δ:prod(num, num). δ ∈ «darts»(B) ∧ e = (ρ(fst(δ)), snd(δ))",
									BySets(imaged))
								facts := d.Have(
									"δ starts in the cluster at a port whose far key satisfies B",
									"fst(δ) ∈ «C» ∧ snd(δ) < 4 ∧ B(q(fst(σ((fst(δ), snd(δ))))))",
									BySets(from, port_map.PortDartMember.At(V, δ), pairs.PairEta.At(δ)))
								field := d.Have(
									"the row of fst(δ) records that far key",
									"ρ(fst(δ), snd(δ) + 5) = q(fst(σ((fst(δ), snd(δ)))))",
									By(facts, rows.At(d.TermAs[Nat]("fst(δ)"))))
								d.Show(
									"so the pair has a row of the cluster and a port whose far key satisfies B",
									BySets(from, facts, field))
							})
					}))
				oneToOne := b.Have(
					"distinct darts have distinct images, as distinct vertices have distinct rows",
					"injective_on(«darts»(B), λd:prod(num, num). (ρ(fst(d)), snd(d)))",
					Derive(func(c *Argument) {
						c.Do(Simp(Fwd(functions.InjectiveOnDef)))
						δ := c.FixAs[Prod[Nat, Nat]]("x")
						ε := c.FixAs[Prod[Nat, Nat]]("y")
						same := c.Assume()
						c.Show(
							"equal images have equal vertices and equal ports",
							By(
								same,
								c.Unfolded(distinct, functions.InjectiveOnDef).At(
									c.TermAs[Nat]("fst(x)"), c.TermAs[Nat]("fst(y)")),
								pairs.PairEq,
								pairs.PairEta.At(δ),
								pairs.PairEta.At(ε),
								port_map.PortDartMember.At(V, δ),
								port_map.PortDartMember.At(V, ε)))
					}))
				finite := b.Have(
					"the darts are finitely many",
					"finite(«darts»(B))",
					By(
						parts[0],
						port_map.PortDartsFinite.At(V),
						finite_set.FiniteRestrict.At(
							b.TermAs[Set[Prod[Nat, Nat]]]("port_darts(V)"),
							b.TermAs[Fun[Prod[Nat, Nat], Bool]]("λd:prod(num, num). q(fst(d)) = q(u) ∧ B(q(fst(σ(d))))"))))
				b.Show(
					"a one-to-one image of a finite set has as many members",
					By(images, oneToOne, finite, cardinality.CardImageInj.At(spread, darts)))
			}))
		sized := a.Have(
			"the table has as many rows as the cluster has vertices",
			"card(image(ρ, «C»)) = card(«C»)",
			By(distinct, finiteCluster, cardinality.CardImageInj.At(ρ, cluster)))
		a.Show(
			"the load counts the vertices and the leaving darts, the multiplicity the darts towards j",
			By(sized, counted, portMap, PortLoadByDarts.At(V, σ, q, Q, q.Apply(u)), PortMultiplicityDef))
	}),
})}

// TableCandidates — the table of a cluster whose rows also record, at each
// port, the load and the merged key of the far cluster reads off the merge
// candidates of the cluster. A far key j recorded with merged key j and with a
// load and multiplicity that pass the tests is a candidate, the table counting
// the load and the multiplicities (TableCounts); and a candidate is met by a
// dart, as its multiplicity is positive, whose row records it.
var TableCandidates = tableCandidatesThm{family.Add(registry.ProofEntry{
	Name: "TableCandidates",
	Key:  "prop_1f7b9b0cc2e9d415",
	Build: family.Theorem(Statement{
		Binders: "∀V:set(num). " +
			"∀σ:(prod(num, num) → prod(num, num)). " +
			"∀p q g:(num → num). " +
			"∀ρ:(num → num → num). " +
			"∀Q u:num.",
		Hypotheses: []string{
			"port_map_on(V, σ)",
			"injective_on(V, p)",
			"∀v:num. " +
				"    v ∈ «C» ⇒ " +
				"    ρ(v, 0) = p(v) ∧ " +
				"    (∀i:num. " +
				"        i < 4 ⇒ " +
				"        ρ(v, i + 5) = q(fst(σ((v, i)))) ∧ " +
				"        ρ(v, i + 9) = port_load(V, σ, q, Q, q(fst(σ((v, i))))) ∧ " +
				"        ρ(v, i + 13) = g(q(fst(σ((v, i))))))",
		},
		Conclusion: "«table cands»(Q, image(ρ, «C»), q(u)) = port_candidates(V, σ, q, Q, g, q(u))",
	}, func(
		a *Argument,
		V *Expr[Set[Nat]],
		σ *Arrow[Prod[Nat, Nat], Prod[Nat, Nat]],
		p, q, g *Arrow[Nat, Nat],
		ρ *Arrow2[Nat, Nat, Nat],
		Q, u *Expr[Nat],
		portMap, names, rows Fact,
	) {
		keyed := a.Have(
			"the rows record the names and the far keys",
			"∀v:num. v ∈ «C» ⇒ ρ(v, 0) = p(v) ∧ (∀i:num. i < 4 ⇒ ρ(v, i + 5) = q(fst(σ((v, i)))))",
			By(rows))
		counts := a.Conjuncts(
			a.Have(
				"the table counts the load and the multiplicities of the cluster",
				"«table load»(Q, image(ρ, «C»), q(u)) = port_load(V, σ, q, Q, q(u)) ∧ "+
					"(∀j:num. «table mult»(image(ρ, «C»), j) = port_multiplicity(V, σ, q, q(u), j))",
				By(portMap, names, keyed, TableCounts.At(V, σ, p, q, ρ, Q, u))),
			"the table counts the load",
			"the table counts the multiplicities")
		a.Do(Simp(Fwd(PortCandidatesDef), Fwd(set_basic.Extension)))
		j := a.FixAs[Nat]("j")
		a.Iff()
		a.Forward(
			"a far key recorded with itself as merged key and passing the tests is a candidate",
			func(b *Argument, recorded Fact) {
				_, i, found := b.Unpack2As[Fun[Nat, Nat], Nat](recorded, "y", "i")
				parts := b.Conjuncts(
					found,
					"y is a row of the table",
					"i is a port",
					"y records j as the far key at port i",
					"y records j as the merged key at port i",
					"the far load at port i is heavier, or as heavy with j named lower",
					"the cluster is light against its darts to j")
				v, from := b.ObtainAs[Nat](
					"y is the row of a vertex v of the cluster",
					"∃v:num. v ∈ «C» ∧ y = ρ(v)",
					BySets(parts[0]))
				far := b.TermAs[Nat]("fst(σ((v, i)))")
				fields := b.Have(
					"the row of v records the far key, its load and its merged key at port i",
					"ρ(v, i + 5) = q(fst(σ((v, i)))) ∧ "+
						"ρ(v, i + 9) = port_load(V, σ, q, Q, q(fst(σ((v, i))))) ∧ "+
						"ρ(v, i + 13) = g(q(fst(σ((v, i)))))",
					By(from, parts[1], rows.At(v)))
				b.Show(
					"j is the key of the far end, fixed by g, heavier and met often enough",
					By(
						from,
						parts[1],
						parts[2],
						parts[3],
						parts[4],
						parts[5],
						fields,
						counts[0],
						counts[1].At(j),
						port_map.PortMapDart.At(V, σ, v, i),
						portMap,
						set_image.FunInImage.At(q, V, far)))
			})
		a.Backward(
			"a candidate meets the cluster along a dart, whose row records it",
			func(b *Argument, candidate Fact) {
				tests := b.Conjuncts(
					candidate,
					"j is a key",
					"g fixes j",
					"j is heavier, or as heavy and named lower",
					"the cluster is light against its darts to j")
				darts := b.TermAs[Set[Prod[Nat, Nat]]](
					"{d:prod(num, num) | d ∈ port_darts(V) ∧ q(fst(d)) = q(u) ∧ q(fst(σ(d))) = j}")
				finite := b.Have(
					"the darts from the cluster to j are finitely many",
					"finite({d:prod(num, num) | d ∈ port_darts(V) ∧ q(fst(d)) = q(u) ∧ q(fst(σ(d))) = j})",
					By(
						portMap,
						port_map.PortMapOnDef.At(V, σ),
						port_map.PortDartsFinite.At(V),
						b.Have(
							"they are darts",
							"{d:prod(num, num) | d ∈ port_darts(V) ∧ q(fst(d)) = q(u) ∧ q(fst(σ(d))) = j} ⊆ port_darts(V)",
							BySets()),
						finite_set.FiniteSubset.At(darts, b.TermAs[Set[Prod[Nat, Nat]]]("port_darts(V)"))))
				some := b.Have(
					"its multiplicity is positive, so the darts from the cluster to j are some",
					"{d:prod(num, num) | d ∈ port_darts(V) ∧ q(fst(d)) = q(u) ∧ q(fst(σ(d))) = j} ≠ ∅",
					ByArith(
						tests[3],
						finite,
						PortMultiplicityDef.At(V, σ, q, q.Apply(u), j),
						cardinality.CardEqZero.At(darts)))
				δ, met := b.ObtainAs[Prod[Nat, Nat]](
					"take a dart δ from the cluster to j",
					"∃δ:prod(num, num). δ ∈ port_darts(V) ∧ q(fst(δ)) = q(u) ∧ q(fst(σ(δ))) = j",
					BySets(some))
				v := b.TermAs[Nat]("fst(δ)")
				start := b.Have(
					"δ is the port snd(δ) of the vertex fst(δ) of the cluster",
					"fst(δ) ∈ «C» ∧ snd(δ) < 4 ∧ (fst(δ), snd(δ)) = δ",
					BySets(met, port_map.PortDartMember.At(V, δ), pairs.PairEta.At(δ)))
				fields := b.Have(
					"the row of fst(δ) records j, its load and its merged key at port snd(δ)",
					"ρ(fst(δ), snd(δ) + 5) = q(fst(σ((fst(δ), snd(δ))))) ∧ "+
						"ρ(fst(δ), snd(δ) + 9) = port_load(V, σ, q, Q, q(fst(σ((fst(δ), snd(δ)))))) ∧ "+
						"ρ(fst(δ), snd(δ) + 13) = g(q(fst(σ((fst(δ), snd(δ))))))",
					By(start, rows.At(v)))
				instance := b.Have(
					"the row of fst(δ) and the port snd(δ) record j as a candidate",
					"ρ(fst(δ)) ∈ image(ρ, «C») ∧ "+
						"snd(δ) < 4 ∧ "+
						"ρ(fst(δ), snd(δ) + 5) = j ∧ "+
						"ρ(fst(δ), snd(δ) + 13) = j ∧ "+
						"(«table load»(Q, image(ρ, «C»), q(u)) < ρ(fst(δ), snd(δ) + 9) ∨ "+
						"    («table load»(Q, image(ρ, «C»), q(u)) = ρ(fst(δ), snd(δ) + 9) ∧ j < q(u))) ∧ "+
						"«table load»(Q, image(ρ, «C»), q(u)) < 1024 * Q * «table mult»(image(ρ, «C»), j)",
					By(
						met,
						start,
						fields,
						tests[1],
						tests[2],
						tests[3],
						counts[0],
						counts[1].At(j),
						set_image.FunInImage.At(ρ, b.TermAs[Set[Nat]]("«C»"), v)))
				b.Show(
					"so j is a candidate the table records",
					By(instance))
			})
	}),
})}

// RowFields — a row built from a name and four port fields reads them back:
// the name in field 0, and at port i the four fields in fields i + 1, i + 5,
// i + 9 and i + 13; from field 17 on the row is zero.
var RowFields = rowFieldsThm{family.Add(registry.ProofEntry{
	Name: "RowFields",
	Key:  "prop_f0b8de665725d111",
	Build: family.Theorem(Statement{
		Binders: "∀a:num. ∀N K L G:(num → num).",
		Conclusion: "«row»(a, N, K, L, G, 0) = a ∧ " +
			"(∀i:num. " +
			"    i < 4 ⇒ " +
			"    «row»(a, N, K, L, G, i + 1) = N(i) ∧ " +
			"    «row»(a, N, K, L, G, i + 5) = K(i) ∧ " +
			"    «row»(a, N, K, L, G, i + 9) = L(i) ∧ " +
			"    «row»(a, N, K, L, G, i + 13) = G(i)) ∧ " +
			"(∀k:num. 17 ≤ k ⇒ «row»(a, N, K, L, G, k) = 0)",
	}, func(arg *Argument, a *Expr[Nat], N, K, L, G *Arrow[Nat, Nat]) {
		arg.Show(
			"each field is read by its branch",
			ByArith())
	}),
})}

// RowCongruence — a row depends on its port fields at the four ports only:
// fields that agree below 4 build the same row.
var RowCongruence = rowCongruenceThm{family.Add(registry.ProofEntry{
	Name: "RowCongruence",
	Key:  "prop_14595d18c18b02a0",
	Build: family.Theorem(Statement{
		Binders: "∀a:num. ∀N K L G N₂ K₂ L₂ G₂:(num → num).",
		Hypotheses: []string{
			"∀i:num. i < 4 ⇒ N(i) = N₂(i) ∧ K(i) = K₂(i) ∧ L(i) = L₂(i) ∧ G(i) = G₂(i)",
		},
		Conclusion: "«row»(a, N, K, L, G) = «row»(a, N₂, K₂, L₂, G₂)",
	}, func(arg *Argument, a *Expr[Nat], N, K, L, G, N2, K2, L2, G2 *Arrow[Nat, Nat], agree Fact) {
		arg.Do(Funext())
		arg.FixAs[Nat]("k")
		arg.Show(
			"field k reads one of the four port fields below 4, or the name, or zero",
			ByArith(
				agree.At(arg.TermAs[Nat]("k - 1")),
				agree.At(arg.TermAs[Nat]("k - 5")),
				agree.At(arg.TermAs[Nat]("k - 9")),
				agree.At(arg.TermAs[Nat]("k - 13"))))
	}),
})}

// RowBound — a row built from a name and port fields below W has its first 17
// fields below W and is zero from field 17 on.
var RowBound = rowBoundThm{family.Add(registry.ProofEntry{
	Name: "RowBound",
	Key:  "prop_a8e606ea6e11bc8b",
	Build: family.Theorem(Statement{
		Binders: "∀a:num. ∀N K L G:(num → num). ∀W:num.",
		Hypotheses: []string{
			"a < W",
			"∀i:num. i < 4 ⇒ N(i) < W ∧ K(i) < W ∧ L(i) < W ∧ G(i) < W",
		},
		Conclusion: "(∀k:num. k < 17 ⇒ «row»(a, N, K, L, G, k) < W) ∧ " +
			"(∀k:num. 17 ≤ k ⇒ «row»(a, N, K, L, G, k) = 0)",
	}, func(arg *Argument, a *Expr[Nat], N, K, L, G *Arrow[Nat, Nat], W *Expr[Nat], name, ports Fact) {
		below := arg.Have(
			"each of the first 17 fields is the name or a port field below 4",
			"∀k:num. k < 17 ⇒ «row»(a, N, K, L, G, k) < W",
			Derive(func(b *Argument) {
				b.FixAs[Nat]("k")
				field := b.Assume()
				b.Show(
					"read the field k by its branch",
					ByArith(
						field,
						name,
						ports.At(b.TermAs[Nat]("k - 1")),
						ports.At(b.TermAs[Nat]("k - 5")),
						ports.At(b.TermAs[Nat]("k - 9")),
						ports.At(b.TermAs[Nat]("k - 13"))))
			}))
		arg.Show(
			"and from field 17 on the row is zero",
			By(below, RowFields))
	}),
})}

// LabelAlphabet — a labeling takes letters below A on V and vanishes off V
// exactly when it lies in the indexed functions over V with alphabet {j < A}
// and default 0.
var LabelAlphabet = labelAlphabetThm{family.Add(registry.ProofEntry{
	Name: "LabelAlphabet",
	Key:  "prop_11650038a6b6f0f5",
	Build: family.Theorem(
		"∀V:set(num). ∀A:num. ∀z:(num → num). "+
			"    z ∈ indexed_functions(V, λu:num. 0, λu:num. {j:num | j < A}) ⇔ "+
			"    (∀u:num. u ∈ V ⇒ z(u) < A) ∧ (∀u:num. u ∉ V ⇒ z(u) = 0)",
		func(a *Argument, V *Expr[Set[Nat]], A *Expr[Nat], z *Arrow[Nat, Nat]) {
			a.Show(
				"an indexed function takes its letters on V and its default off V",
				BySets(
					indexed_functions.IndexedFunctionsDef.At(
						V,
						a.TermAs[Fun[Nat, Nat]]("λu:num. 0"),
						a.TermAs[Fun2[Nat, Nat, Bool]]("λu:num. {j:num | j < A}"))))
		}),
})}

// PortClusterConnected — under a clustering of a port map the cluster of every
// vertex is connected: its key is one of the keys, and the cluster of a key is
// connected.
var PortClusterConnected = portClusterConnectedThm{family.Add(registry.ProofEntry{
	Name: "PortClusterConnected",
	Key:  "prop_b65ec4986b1a9bd3",
	Build: family.Theorem(Statement{
		Binders:    "∀V:set(num). ∀σ:(prod(num, num) → prod(num, num)). ∀q:(num → num). ∀u:num.",
		Hypotheses: []string{"port_clusters(V, σ, q)", "u ∈ V"},
		Conclusion: "graph_connected(«C», port_simple(σ))",
	}, func(
		a *Argument,
		V *Expr[Set[Nat]],
		σ *Arrow[Prod[Nat, Nat], Prod[Nat, Nat]],
		q *Arrow[Nat, Nat],
		u *Expr[Nat],
		clustered, vertex Fact,
	) {
		a.Show(
			"the key of u is a key",
			By(
				vertex,
				set_image.FunInImage.At(q, V, u),
				a.Unfolded(clustered, port_map.PortClustersDef).At(q.Apply(u))))
	}),
})}

// TrueRowFields — the true row of a vertex under a merge map g records its
// name, and at each port the name, the key, the load and the merged key of the
// far end: RowFields at the true fields.
var TrueRowFields = trueRowFieldsThm{family.Add(registry.ProofEntry{
	Name: "TrueRowFields",
	Key:  "prop_b5356fe0b35a05f3",
	Build: family.Theorem(Statement{
		Binders: "∀Q:num. " +
			"∀r:(num → num). " +
			"∀V:set(num). " +
			"∀σ:(prod(num, num) → prod(num, num)). " +
			"∀p y g:(num → num). " +
			"∀v:num.",
		Conclusion: "«true row»(g, v, 0) = p(v) ∧ " +
			"(∀i:num. " +
			"    i < 4 ⇒ " +
			"    «true row»(g, v, i + 1) = p(fst(σ((v, i)))) ∧ " +
			"    «true row»(g, v, i + 5) = r(y(fst(σ((v, i))))) ∧ " +
			"    «true row»(g, v, i + 9) = port_load(V, σ, «q», Q, r(y(fst(σ((v, i)))))) ∧ " +
			"    «true row»(g, v, i + 13) = g(r(y(fst(σ((v, i)))))))",
	}, func(
		a *Argument,
		Q *Expr[Nat],
		r *Arrow[Nat, Nat],
		V *Expr[Set[Nat]],
		σ *Arrow[Prod[Nat, Nat], Prod[Nat, Nat]],
		p, y, g *Arrow[Nat, Nat],
		v *Expr[Nat],
	) {
		a.Show(
			"read the fields of the row",
			By(RowFields.At(
				p.Apply(v),
				a.TermAs[Fun[Nat, Nat]]("λi:num. p(fst(σ((v, i))))"),
				a.TermAs[Fun[Nat, Nat]]("λi:num. r(y(fst(σ((v, i)))))"),
				a.TermAs[Fun[Nat, Nat]]("λi:num. port_load(V, σ, «q», Q, r(y(fst(σ((v, i))))))"),
				a.TermAs[Fun[Nat, Nat]]("λi:num. g(r(y(fst(σ((v, i))))))"))))
	}),
})}

// LabelRowTrue — the label row a vertex builds from the labels behind its
// ports is its true row under g, once every label on V reads the old key of
// its vertex, a table that counts the load of that key, and g at that key.
// Below 4 the label row's port fields are those readings at the far ends,
// which are the true row's (RowCongruence).
var LabelRowTrue = labelRowTrueThm{family.Add(registry.ProofEntry{
	Name: "LabelRowTrue",
	Key:  "prop_365584576002e4b3",
	Build: family.Theorem(Statement{
		Binders: "∀Q m M A:num. " +
			"∀r:(num → num). " +
			"∀code:(set(num → num) → num). " +
			"∀V:set(num). " +
			"∀σ:(prod(num, num) → prod(num, num)). " +
			"∀p y g z:(num → num). " +
			"∀v:num.",
		Hypotheses: []string{
			"port_map_on(V, σ)",
			"v ∈ V",
			"∀w:num. w ∈ V ⇒ «key»(z(w)) = r(y(w))",
			"∀w:num. w ∈ V ⇒ «table load»(Q, «table»(z(w)), r(y(w))) = port_load(V, σ, «q», Q, r(y(w)))",
			"∀w:num. w ∈ V ⇒ g(r(y(w))) = «merged»(Q, «table»(z(w)), r(y(w)))",
		},
		Conclusion: "«label row»(z, v) = «true row»(g, v)",
	}, func(
		a *Argument,
		Q, m, M, A *Expr[Nat],
		r *Arrow[Nat, Nat],
		code *Arrow[Set[Fun[Nat, Nat]], Nat],
		V *Expr[Set[Nat]],
		σ *Arrow[Prod[Nat, Nat], Prod[Nat, Nat]],
		p, y, g, z *Arrow[Nat, Nat],
		v *Expr[Nat],
		portMap, vertex, keys, loads, merged Fact,
	) {
		agree := a.Have(
			"below 4 the label row and the true row read the same port fields",
			Statement{
				Binders:    "∀i:num.",
				Hypotheses: []string{"i < 4"},
				Conclusion: "«port names»(v, i) = p(fst(σ((v, i)))) ∧ " +
					"«key»(«port labels»(z, v, i)) = r(y(fst(σ((v, i))))) ∧ " +
					"«table load»(Q, «table»(«port labels»(z, v, i)), «key»(«port labels»(z, v, i))) = " +
					"port_load(V, σ, «q», Q, r(y(fst(σ((v, i)))))) ∧ " +
					"«merged»(Q, «table»(«port labels»(z, v, i)), «key»(«port labels»(z, v, i))) = " +
					"g(r(y(fst(σ((v, i))))))",
			},
			Derive(func(b *Argument) {
				i := b.FixAs[Nat]("i")
				port := b.Assume()
				far := b.TermAs[Nat]("fst(σ((v, i)))")
				farIn := b.Have(
					"the far end is a vertex",
					"fst(σ((v, i))) ∈ V",
					By(portMap, vertex, port, port_map.PortMapDart.At(V, σ, v, i)))
				padded := b.Have(
					"below 4 the padding is not read",
					"«port labels»(z, v, i) = z(fst(σ((v, i))))",
					ByArith(port))
				named := b.Have(
					"below 4 the name padding is not read",
					"«port names»(v, i) = p(fst(σ((v, i))))",
					ByArith(port))
				key := b.Have(
					"the far label reads the far key",
					"«key»(z(fst(σ((v, i))))) = r(y(fst(σ((v, i)))))",
					By(farIn, keys.At(far)))
				b.Show(
					"the far table counts the far load and reads g at the far key",
					padded.Rw(),
					key.Rw(),
					By(named, farIn, loads.At(far), merged.At(far)))
			}))
		a.Show(
			"rows that agree below 4 are equal",
			By(
				agree,
				RowCongruence.At(
					p.Apply(v),
					a.TermAs[Fun[Nat, Nat]]("«port names»(v)"),
					a.TermAs[Fun[Nat, Nat]]("λi:num. «key»(«port labels»(z, v, i))"),
					a.TermAs[Fun[Nat, Nat]](
						"λi:num. «table load»(Q, «table»(«port labels»(z, v, i)), «key»(«port labels»(z, v, i)))"),
					a.TermAs[Fun[Nat, Nat]](
						"λi:num. «merged»(Q, «table»(«port labels»(z, v, i)), «key»(«port labels»(z, v, i)))"),
					a.TermAs[Fun[Nat, Nat]]("λi:num. p(fst(σ((v, i))))"),
					a.TermAs[Fun[Nat, Nat]]("λi:num. r(y(fst(σ((v, i)))))"),
					a.TermAs[Fun[Nat, Nat]]("λi:num. port_load(V, σ, «q», Q, r(y(fst(σ((v, i))))))"),
					a.TermAs[Fun[Nat, Nat]]("λi:num. g(r(y(fst(σ((v, i))))))"))))
	}),
})}

// RoundLabelsRead — soundness of the cluster-round test of ClusterRound: a
// labeling that passes it leaves the old labeling y mod A, and the tables its
// labels code are the true tables of a merge map. The table a label codes is
// the same across its cluster and is the cluster's table (ClusterTable); the
// merged keys the tables read form the map.
var RoundLabelsRead = roundLabelsReadThm{family.Add(registry.ProofEntry{
	Name: "RoundLabelsRead",
	Key:  "prop_10e8505a1f16b73c",
	Build: family.Theorem(Statement{
		Binders: "∀Q m M A:num. " +
			"∀t:(num → num → (num → num) → (num → num) → (num → num) → bool). " +
			"∀r:(num → num). " +
			"∀code:(set(num → num) → num). " +
			"∀V:set(num). " +
			"∀σ:(prod(num, num) → prod(num, num)). " +
			"∀p y z:(num → num).",
		Hypotheses: []string{
			"port_map_on(V, σ)",
			"injective_on(V, p)",
			"∀w:num → num. port_checks(V, σ, p, A, t, w) ⇔ w = y",
			"port_clusters(V, σ, «q»)",
			"port_checks(V, σ, p, A * (M + 2) ^ ((m + 1) * (17 * m)), «test», z)",
		},
		Conclusion: "(∀u:num. rem(z(u), A) = y(u)) ∧ " +
			"(∀u:num. u ∉ V ⇒ z(u) = 0) ∧ " +
			"(∃g:num → num. " +
			"    port_merge(V, σ, «q», Q, g) ∧ " +
			"    (∀u:num. " +
			"        u ∈ V ⇒ " +
			"        «table»(z(u)) = image(«true row»(g), «cluster»(u)) ∧ " +
			"        code(«table»(z(u))) = div(z(u), A) ∧ " +
			"        «reader»(z(u)) = g(r(y(u)))))",
	}, func(
		a *Argument,
		Q, m, M, A *Expr[Nat],
		t *Expr[Fun[Nat, Fun[Nat, Fun3[Fun[Nat, Nat], Fun[Nat, Nat], Fun[Nat, Nat], Bool]]]],
		r *Arrow[Nat, Nat],
		code *Arrow[Set[Fun[Nat, Nat]], Nat],
		V *Expr[Set[Nat]],
		σ *Arrow[Prod[Nat, Nat], Prod[Nat, Nat]],
		p, y, z *Arrow[Nat, Nat],
		portMap, distinct, oldOnly, clustered, passes Fact,
	) {
		q := a.TermAs[Fun[Nat, Nat]]("«q»")
		edges := a.TermAs[Fun2[Nat, Nat, Bool]]("port_simple(σ)")
		oldParts := a.Conjuncts(
			a.Unfolded(a.Have(
				"y passes the old checks",
				"port_checks(V, σ, p, A, t, y)",
				By(oldOnly.At(y))),
				port_tree_label.PortChecksDef),
			"y takes old letters on V and vanishes off V",
			"every vertex passes the old test")
		yBelow := a.Have(
			"the old labels lie below A on V",
			"∀u:num. u ∈ V ⇒ y(u) < A",
			By(oldParts[0], LabelAlphabet.At(V, A, y)))
		checks := a.Conjuncts(
			a.Unfolded(passes, port_tree_label.PortChecksDef),
			"z takes new letters on V and vanishes off V",
			"every vertex passes the new test")
		zOff := a.Have(
			"z vanishes off V",
			"∀u:num. u ∉ V ⇒ z(u) = 0",
			By(checks[0], LabelAlphabet.At(V, a.TermAs[Nat]("A * (M + 2) ^ ((m + 1) * (17 * m))"), z)))
		reduced := a.Have(
			"the residues of z mod A pass the old checks",
			"port_checks(V, σ, p, A, t, λu:num. rem(z(u), A))",
			Derive(func(b *Argument) {
				below := b.Have(
					"a residue mod A lies below A, as y(u) < A makes A positive",
					"∀u:num. u ∈ V ⇒ rem(z(u), A) < A",
					Derive(func(c *Argument) {
						u := c.FixAs[Nat]("u")
						vertex := c.Assume()
						c.Show(
							"divide z(u) by the positive A",
							ByArith(yBelow.At(u), vertex, nat_div_mod.Division.At(z.Apply(u), A)))
					}))
				tested := b.Have(
					"every vertex passes the old test at the residues",
					Statement{
						Binders: "∀u:num.",
						Hypotheses: []string{
							"u ∈ V",
						},
						Conclusion: "t(p(u), " +
							"    rem(z(u), A), " +
							"    λi:num. COND(i < 4, snd(σ((u, i))), 0), " +
							"    λi:num. COND(i < 4, p(fst(σ((u, i)))), 0), " +
							"    λi:num. COND(i < 4, rem(z(fst(σ((u, i)))), A), 0))",
					},
					Derive(func(c *Argument) {
						u := c.FixAs[Nat]("u")
						vertex := c.Assume()
						residues := c.Have(
							"the residues behind the ports keep the padding at 0",
							"(λi:num. rem(COND(i < 4, z(fst(σ((u, i)))), 0), A)) = "+
								"(λi:num. COND(i < 4, rem(z(fst(σ((u, i)))), A), 0))",
							Derive(func(d *Argument) {
								d.Do(Funext())
								d.FixAs[Nat]("i")
								d.Show(
									"the residue of 0 is 0",
									ByArith(nat_div_mod.ZeroMod.At(A)))
							}))
						c.Show(
							"the first part of the new test is the old test at the residues",
							residues.RwRev(),
							By(GroupPremises(vertex, checks[1].At(u))))
					}))
				b.Show(
					"so the residues pass the old checks",
					Simp(Fwd(port_tree_label.PortChecksDef)),
					By(
						below,
						tested,
						zOff,
						nat_div_mod.ZeroMod.At(A),
						LabelAlphabet.At(V, A, b.TermAs[Fun[Nat, Nat]]("λu:num. rem(z(u), A)"))))
			}))
		same := a.Have(
			"the old labeling is unique, so the residues are y",
			"(λu:num. rem(z(u), A)) = y",
			By(reduced, oldOnly.At(a.TermAs[Fun[Nat, Nat]]("λu:num. rem(z(u), A)"))))
		residue := a.Have(
			"z(u) is y(u) mod A",
			"∀u:num. rem(z(u), A) = y(u)",
			Derive(func(b *Argument) {
				b.FixAs[Nat]("u")
				b.Show(
					"read the equation at u",
					same.RwRev(),
					Basic())
			}))
		keyOf := a.Have(
			"the key a label reads is the old key",
			"∀w:num. «key»(z(w)) = r(y(w))",
			Derive(func(b *Argument) {
				w := b.FixAs[Nat]("w")
				b.Show(
					"the key reads the residue",
					By(Normalized, residue.At(w)))
			}))
		testAt := func(b *Argument, u *Expr[Nat], vertex Fact) []Fact {
			return b.Conjuncts(
				GroupPremises(vertex, checks[1].At(u)),
				"u passes the old test at the residues",
				"the label of u codes a small table",
				"the table holds the row of u",
				"the table agrees with the tables behind the ports to the cluster",
				"the rows of the table carry distinct names",
				"the table is connected through its links")
		}
		coded := a.Have(
			"the label at a vertex codes a small table",
			"∀u:num. u ∈ V ⇒ «table»(z(u)) ∈ «tables» ∧ code(«table»(z(u))) = div(z(u), A)",
			Derive(func(b *Argument) {
				u := b.FixAs[Nat]("u")
				test := testAt(b, u, b.Assume())
				b.Show(
					"the chosen table is one the label codes",
					By(test[1]))
			}))
		own := a.Have(
			"the table at a vertex holds its label row, has distinct names and is connected through its links",
			Statement{
				Binders:    "∀u:num.",
				Hypotheses: []string{"u ∈ V"},
				Conclusion: "«label row»(z, u) ∈ «table»(z(u)) ∧ " +
					"injective_on(«table»(z(u)), λw:num → num. w(0)) ∧ " +
					"«closed»(«table»(z(u)), r(y(u)))",
			},
			Derive(func(b *Argument) {
				u := b.FixAs[Nat]("u")
				test := testAt(b, u, b.Assume())
				b.Show(
					"the key of u is read as its old key",
					residue.At(u).RwRev(),
					By(test[2], test[4], test[5]))
			}))
		neighbours := a.Have(
			"a port into the cluster leads to the same table",
			Statement{
				Binders: "∀u i:num.",
				Hypotheses: []string{
					"u ∈ V",
					"i < 4",
					"r(y(fst(σ((u, i))))) = r(y(u))",
				},
				Conclusion: "«table»(z(fst(σ((u, i))))) = «table»(z(u))",
			},
			Derive(func(b *Argument) {
				u := b.FixAs[Nat]("u")
				i := b.FixAs[Nat]("i")
				link := b.Conjuncts(
					b.Assume(),
					"u is a vertex",
					"i is a port",
					"the far end has the key of u")
				test := testAt(b, u, link[0])
				padded := b.Have(
					"below 4 the padding is not read",
					"COND(i < 4, z(fst(σ((u, i)))), 0) = z(fst(σ((u, i))))",
					ByArith(link[1]))
				agrees := b.Simplified(test[3].At(i), Fwd(padded))
				b.Show(
					"the far end carries the key of u, so its table is the table of u",
					By(agrees, link[1], link[2], keyOf.At(b.TermAs[Nat]("fst(σ((u, i)))")), keyOf.At(u)))
			}))
		steady := a.Have(
			"the table is the same at all vertices of a cluster",
			"∀v w:num. v ∈ V ∧ w ∈ «cluster»(v) ⇒ «table»(z(w)) = «table»(z(v))",
			Derive(func(b *Argument) {
				v := b.FixAs[Nat]("v")
				w := b.FixAs[Nat]("w")
				both := b.Conjuncts(
					b.Assume(),
					"v is a vertex",
					"w lies in the cluster of v")
				cluster := b.TermAs[Set[Nat]]("«cluster»(v)")
				step := b.Have(
					"an edge of the cluster keeps the table",
					Statement{
						Binders: "∀x x':num.",
						Hypotheses: []string{
							"x ∈ «cluster»(v)",
							"x' ∈ «cluster»(v)",
							"port_simple(σ, x, x')",
							"«table»(z(x)) = «table»(z(v))",
						},
						Conclusion: "«table»(z(x')) = «table»(z(v))",
					},
					Derive(func(c *Argument) {
						x := c.FixAs[Nat]("x")
						x2 := c.FixAs[Nat]("x'")
						edge := c.Conjuncts(
							c.Assume(),
							"x lies in the cluster",
							"x' lies in the cluster",
							"x and x' are adjacent",
							"x has the table of v")
						i, port := c.ObtainAs[Nat](
							"the edge leaves x through a port i",
							"∃i:num. i < 4 ∧ fst(σ((x, i))) = x'",
							By(edge[2], port_map.PortSimpleDef.At(σ, x, x2), port_map.PortStepDef.At(σ, x, x2)))
						from := c.Conjuncts(
							edge[0],
							"x is a vertex",
							"x has the key of v")
						to := c.Conjuncts(
							edge[1],
							"x' is a vertex",
							"x' has the key of v")
						keyFar := c.Have(
							"the far end of port i has the key of x",
							"r(y(fst(σ((x, i))))) = r(y(x))",
							By(Normalized, port, from[1], to[1]))
						tableFar := c.Have(
							"so it has the table of x",
							"«table»(z(fst(σ((x, i))))) = «table»(z(x))",
							By(neighbours.At(x, i), from[0], port, keyFar))
						c.Show(
							"the port leads into the cluster, so to the same table",
							By(tableFar, port, edge[3]))
					}))
				path := b.Have(
					"the cluster is connected, so w is reached from v",
					"graph_reachable(«cluster»(v), port_simple(σ), v, w)",
					By(
						clustered,
						both[0],
						both[1],
						PortClusterConnected.At(V, σ, q, v),
						simple_graph.ConnectedDef.At(cluster, edges)))
				b.Show(
					"the table travels along the edges from v to w",
					By(
						step,
						path,
						simple_graph.ReachablePreserves.At(
							cluster,
							edges,
							b.TermAs[Set[Nat]]("λx:num. «table»(z(x)) = «table»(z(v))"),
							v,
							w)))
			}))
		fields := a.Have(
			"the label row of a vertex records its name, and at each port the far name and the far key",
			"∀v:num. "+
				"    «label row»(z, v, 0) = p(v) ∧ "+
				"    (∀i:num. "+
				"        i < 4 ⇒ "+
				"        «label row»(z, v, i + 1) = p(fst(σ((v, i)))) ∧ "+
				"        «label row»(z, v, i + 5) = r(y(fst(σ((v, i))))))",
			Derive(func(b *Argument) {
				v := b.FixAs[Nat]("v")
				read := b.Conjuncts(
					RowFields.At(
						p.Apply(v),
						b.TermAs[Fun[Nat, Nat]]("«port names»(v)"),
						b.TermAs[Fun[Nat, Nat]]("λi:num. «key»(«port labels»(z, v, i))"),
						b.TermAs[Fun[Nat, Nat]](
							"λi:num. «table load»(Q, «table»(«port labels»(z, v, i)), «key»(«port labels»(z, v, i)))"),
						b.TermAs[Fun[Nat, Nat]](
							"λi:num. «merged»(Q, «table»(«port labels»(z, v, i)), «key»(«port labels»(z, v, i)))")),
					"field 0 is the name",
					"each port's fields are read back",
					"the row is zero from field 17 on")
				ports := b.Have(
					"at a port below 4 the padding is not read",
					Statement{
						Binders: "∀i:num.",
						Hypotheses: []string{
							"i < 4",
						},
						Conclusion: "«label row»(z, v, i + 1) = p(fst(σ((v, i)))) ∧ " +
							"«label row»(z, v, i + 5) = r(y(fst(σ((v, i)))))",
					},
					Derive(func(c *Argument) {
						i := c.FixAs[Nat]("i")
						port := c.Assume()
						padded := c.Have(
							"below 4 the padding is not read",
							"«port names»(v, i) = p(fst(σ((v, i)))) ∧ «port labels»(z, v, i) = z(fst(σ((v, i))))",
							ByArith(port))
						c.Show(
							"read the fields, the key behind the port being the old key",
							By(read[1].At(i), port, padded, keyOf.At(c.TermAs[Nat]("fst(σ((v, i)))"))))
					}))
				b.Show(
					"the name and the port fields",
					By(read[0], ports))
			}))
		tables := a.Have(
			"the table at a vertex is the table of its cluster",
			"∀u:num. u ∈ V ⇒ «table»(z(u)) = image(«label row»(z), «cluster»(u))",
			Derive(func(b *Argument) {
				u := b.FixAs[Nat]("u")
				vertex := b.Assume()
				rows := b.Have(
					"every vertex of the cluster has its row in the table of u, with its name and far keys",
					Statement{
						Binders: "∀v:num.",
						Hypotheses: []string{
							"v ∈ «cluster»(u)",
						},
						Conclusion: "«label row»(z, v) ∈ «table»(z(u)) ∧ " +
							"«label row»(z, v, 0) = p(v) ∧ " +
							"(∀i:num. " +
							"    i < 4 ⇒ " +
							"    «label row»(z, v, i + 1) = p(fst(σ((v, i)))) ∧ " +
							"    «label row»(z, v, i + 5) = r(y(fst(σ((v, i))))))",
					},
					Derive(func(c *Argument) {
						v := c.FixAs[Nat]("v")
						inside := c.Assume()
						c.Show(
							"its own test puts its row in its table, which is the table of u",
							By(inside, vertex, own.At(v), steady.At(u, v), fields.At(v)))
					}))
				b.Show(
					"a table holding the rows of the cluster, with distinct names and connected links, is its table",
					By(
						own.At(u),
						rows,
						portMap,
						distinct,
						vertex,
						clustered,
						PortClusterConnected.At(V, σ, q, u),
						ClusterTable.At(
							V,
							σ,
							p,
							q,
							b.TermAs[Fun2[Nat, Nat, Nat]]("«label row»(z)"),
							b.TermAs[Set[Fun[Nat, Nat]]]("«table»(z(u))"),
							u)))
			}))
		loads := a.Have(
			"the table at a vertex counts the load of its cluster",
			"∀u:num. u ∈ V ⇒ «table load»(Q, «table»(z(u)), r(y(u))) = port_load(V, σ, «q», Q, r(y(u)))",
			Derive(func(b *Argument) {
				u := b.FixAs[Nat]("u")
				vertex := b.Assume()
				here := b.Have(
					"the table of u is the table of its cluster",
					"«table»(z(u)) = image(«label row»(z), «cluster»(u))",
					By(tables.At(u), vertex))
				b.Show(
					"the table of the cluster counts its load",
					here.Rw(),
					By(
						fields,
						portMap,
						distinct,
						TableCounts.At(V, σ, p, q, b.TermAs[Fun2[Nat, Nat, Nat]]("«label row»(z)"), Q, u)))
			}))
		g, read := a.ObtainAs[Fun[Nat, Nat]](
			"read a map g off the tables: a key goes to the merged key the table of its cluster reads",
			"∃g:num → num. "+
				"    (∀u:num. u ∈ V ⇒ g(r(y(u))) = «merged»(Q, «table»(z(u)), r(y(u)))) ∧ "+
				"    (∀i:num. i ∉ image(«q», V) ⇒ g(i) = i)",
			Derive(func(b *Argument) {
				b.Take(b.TermAs[Fun[Nat, Nat]](
					"λi:num. COND(i ∈ image(«q», V), «merged»(Q, «table»(z(εv:num. v ∈ V ∧ r(y(v)) = i)), i), i)"))
				reads := b.Have(
					"at a key the map reads the merged key of the table of its cluster",
					Statement{
						Binders: "∀u:num.",
						Hypotheses: []string{
							"u ∈ V",
						},
						Conclusion: "COND(r(y(u)) ∈ image(«q», V), " +
							"    «merged»(Q, «table»(z(εv:num. v ∈ V ∧ r(y(v)) = r(y(u)))), r(y(u))), " +
							"    r(y(u))) = " +
							"«merged»(Q, «table»(z(u)), r(y(u)))",
					},
					Derive(func(c *Argument) {
						u := c.FixAs[Nat]("u")
						vertex := c.Assume()
						chosen, picked := c.ObtainChosen(
							"choose a vertex with the key of u, as u itself is one",
							"∃v:num. v ∈ V ∧ r(y(v)) = r(y(u))",
							vertex)
						same := c.Have(
							"the chosen vertex has the table of u",
							"«table»(z(εv:num. v ∈ V ∧ r(y(v)) = r(y(u)))) = «table»(z(u))",
							By(vertex, picked, steady.At(u, chosen)))
						c.Show(
							"the key of u is a key",
							same.Rw(),
							By(vertex, set_image.FunInImage.At(q, V, u)))
					}))
				b.Show(
					"and elsewhere it is the identity",
					By(reads))
			}))
		parts := a.Conjuncts(
			read,
			"g reads the merged key of the table at each key",
			"g fixes what is not a key")
		trueRows := a.Have(
			"the label rows are the true rows of g",
			"∀v:num. v ∈ V ⇒ «label row»(z, v) = «true row»(g, v)",
			Derive(func(b *Argument) {
				v := b.FixAs[Nat]("v")
				vertex := b.Assume()
				b.Show(
					"every label reads the old key of its vertex, a table counting that key's load, and g at that key",
					By(
						portMap,
						vertex,
						keyOf,
						loads,
						parts[0],
						LabelRowTrue.At(Q, m, M, A, r, code, V, σ, p, y, g, z, v)))
			}))
		trueTables := a.Have(
			"so the table at a vertex is the table of true rows of its cluster",
			"∀u:num. u ∈ V ⇒ «table»(z(u)) = image(«true row»(g), «cluster»(u))",
			Derive(func(b *Argument) {
				u := b.FixAs[Nat]("u")
				vertex := b.Assume()
				agree := b.Have(
					"on the cluster the label rows are the true rows",
					"∀v:num. v ∈ «cluster»(u) ⇒ «label row»(z, v) = «true row»(g, v)",
					Derive(func(c *Argument) {
						v := c.FixAs[Nat]("v")
						inside := c.Conjuncts(
							c.Assume(),
							"v is a vertex",
							"v has the key of u")
						c.Show(
							"a vertex of the cluster is a vertex",
							By(inside[0], trueRows.At(v)))
					}))
				b.Show(
					"equal rows give equal tables",
					By(
						tables.At(u),
						vertex,
						agree,
						set_image.ImageCongruence.At(
							b.TermAs[Fun2[Nat, Nat, Nat]]("«label row»(z)"),
							b.TermAs[Fun2[Nat, Nat, Nat]]("«true row»(g)"),
							b.TermAs[Set[Nat]]("«cluster»(u)"))))
			}))
		trueFields := a.Have(
			"a true row of g records the name, and at each port the "+
				"far name, the far key, its load and its image under g",
			"∀v:num. "+
				"    «true row»(g, v, 0) = p(v) ∧ "+
				"    (∀i:num. "+
				"        i < 4 ⇒ "+
				"        «true row»(g, v, i + 1) = p(fst(σ((v, i)))) ∧ "+
				"        «true row»(g, v, i + 5) = r(y(fst(σ((v, i))))) ∧ "+
				"        «true row»(g, v, i + 9) = port_load(V, σ, «q», Q, r(y(fst(σ((v, i)))))) ∧ "+
				"        «true row»(g, v, i + 13) = g(r(y(fst(σ((v, i)))))))",
			Derive(func(b *Argument) {
				v := b.FixAs[Nat]("v")
				b.Show(
					"read the fields of the true row",
					By(TrueRowFields.At(Q, r, V, σ, p, y, g, v)))
			}))
		merges := a.Have(
			"g is a merge map",
			"port_merge(V, σ, «q», Q, g)",
			Derive(func(b *Argument) {
				b.Do(Simp(Fwd(PortMergeDef)))
				i := b.FixAs[Nat]("i")
				b.Cases(b.TermAs[Bool]("i ∈ image(«q», V)"))
				b.When(
					"at a key, g reads the least candidate the table of its cluster counts",
					func(c *Argument, key Fact) {
						u, named := c.ObtainAs[Nat](
							"i is the key of a vertex u",
							"∃u:num. u ∈ V ∧ r(y(u)) = i",
							BySets(key))
						vertex := c.Conjuncts(
							named,
							"u is a vertex",
							"u has the key i")
						cands := c.Have(
							"the table of the cluster of u counts the candidates of g",
							"«table cands»(Q, image(«true row»(g), «cluster»(u)), r(y(u))) = "+
								"port_candidates(V, σ, «q», Q, g, r(y(u)))",
							By(
								portMap,
								distinct,
								trueFields,
								TableCandidates.At(V, σ, p, q, g, c.TermAs[Fun2[Nat, Nat, Nat]]("«true row»(g)"), Q, u)))
						here := c.Have(
							"the table of u is its cluster's table of true rows",
							"«table»(z(u)) = image(«true row»(g), «cluster»(u))",
							By(trueTables.At(u), vertex[0]))
						c.Show(
							"so g at i is the merge rule's choice",
							vertex[1].RwRev(),
							cands.RwRev(),
							here.RwRev(),
							By(vertex[0], set_image.FunInImage.At(q, V, u), parts[0].At(u)))
					})
				b.Otherwise(
					"off the keys g is the identity",
					func(c *Argument, none Fact) {
						c.Show(
							"g fixes i",
							By(none, parts[1].At(i)))
					})
			}))
		reading := a.Have(
			"at each vertex the table is the true table of its "+
				"cluster, decodes its label and reads g at the key",
			Statement{
				Binders: "∀u:num.",
				Hypotheses: []string{
					"u ∈ V",
				},
				Conclusion: "«table»(z(u)) = image(«true row»(g), «cluster»(u)) ∧ " +
					"code(«table»(z(u))) = div(z(u), A) ∧ " +
					"«reader»(z(u)) = g(r(y(u)))",
			},
			Derive(func(b *Argument) {
				u := b.FixAs[Nat]("u")
				vertex := b.Assume()
				reads := b.Have(
					"the reader reads the merged key at the old key",
					"«reader»(z(u)) = g(r(y(u)))",
					residue.At(u).Rw(),
					By(vertex, parts[0].At(u)))
				b.Show(
					"collect the three",
					By(vertex, trueTables.At(u), coded.At(u), reads))
			}))
		readsMerge := a.Have(
			"g is a merge map the tables read",
			"∃h:num → num. "+
				"    port_merge(V, σ, «q», Q, h) ∧ "+
				"    (∀u:num. "+
				"        u ∈ V ⇒ "+
				"        «table»(z(u)) = image(«true row»(h), «cluster»(u)) ∧ "+
				"        code(«table»(z(u))) = div(z(u), A) ∧ "+
				"        «reader»(z(u)) = h(r(y(u))))",
			Derive(func(b *Argument) {
				b.Take(g)
				b.Show(
					"g merges, and the tables read it",
					By(merges, reading))
			}))
		a.Show(
			"the residues are y, z vanishes off V, and g is the merge map the tables read",
			By(residue, zOff, readsMerge))
	}),
})}

// RoundLabelsPass — completeness of the cluster-round test of ClusterRound:
// the labels of a merge map pass it. A label decodes to its old label and to
// the table of true rows of its cluster, which lies within the «tables» bound
// as the cluster has at most m vertices and every field is a name or a load;
// the label row a vertex builds from its ports is then its true row.
var RoundLabelsPass = roundLabelsPassThm{family.Add(registry.ProofEntry{
	Name: "RoundLabelsPass",
	Key:  "prop_54a26a031e2195f0",
	Build: family.Theorem(Statement{
		Binders: "∀Q m M A:num. " +
			"∀t:(num → num → (num → num) → (num → num) → (num → num) → bool). " +
			"∀r:(num → num). " +
			"∀code:(set(num → num) → num). " +
			"∀V:set(num). " +
			"∀σ:(prod(num, num) → prod(num, num)). " +
			"∀p y f:(num → num).",
		Hypotheses: []string{
			"port_map_on(V, σ)",
			"port_names(V, M, p)",
			"port_checks(V, σ, p, A, t, y)",
			"∀u:num. u ∈ V ⇒ ∃v:num. v ∈ V ∧ p(v) = r(y(u)) ∧ r(y(v)) = r(y(u))",
			"port_clusters(V, σ, «q»)",
			"∀i:num. i ∈ image(«q», V) ⇒ port_load(V, σ, «q», Q, i) ≤ m",
			"∀T U:set(num → num). " +
				"    T ∈ «tables» ∧ U ∈ «tables» ⇒ " +
				"    code(T) < (M + 2) ^ ((m + 1) * (17 * m)) ∧ (code(T) = code(U) ⇒ T = U)",
			"port_merge(V, σ, «q», Q, f)",
		},
		Conclusion: "port_checks(V, σ, p, A * (M + 2) ^ ((m + 1) * (17 * m)), «test», «labels»(f))",
	}, func(
		a *Argument,
		Q, m, M, A *Expr[Nat],
		t *Expr[Fun[Nat, Fun[Nat, Fun3[Fun[Nat, Nat], Fun[Nat, Nat], Fun[Nat, Nat], Bool]]]],
		r *Arrow[Nat, Nat],
		code *Arrow[Set[Fun[Nat, Nat]], Nat],
		V *Expr[Set[Nat]],
		σ *Arrow[Prod[Nat, Nat], Prod[Nat, Nat]],
		p, y, f *Arrow[Nat, Nat],
		portMap, named, oldPass, keys, clustered, light, coding, merge Fact,
	) {
		q := a.TermAs[Fun[Nat, Nat]]("«q»")
		width := a.TermAs[Nat]("(M + 2) ^ (m + 1)")
		rows := a.TermAs[Fun2[Nat, Nat, Nat]]("«true row»(f)")
		names := a.Conjuncts(
			a.Unfolded(named, port_tree_label.PortNamesDef),
			"the names are distinct",
			"the names lie below M")
		oldParts := a.Conjuncts(
			a.Unfolded(oldPass, port_tree_label.PortChecksDef),
			"y takes old letters on V and vanishes off V",
			"every vertex passes the old test")
		alphabet := a.Conjuncts(
			a.Have(
				"the old labels lie below A on V and vanish off V",
				"(∀u:num. u ∈ V ⇒ y(u) < A) ∧ (∀u:num. u ∉ V ⇒ y(u) = 0)",
				By(oldParts[0], LabelAlphabet.At(V, A, y))),
			"the old labels lie below A on V",
			"the old labels vanish off V")
		widths := a.Conjuncts(
			a.Have(
				"names and loads lie below the field width (M + 2)^(m + 1)",
				"M < (M + 2) ^ (m + 1) ∧ m < (M + 2) ^ (m + 1)",
				ByArith(
					nat_order.LessEqSelfPow.At(a.TermAs[Nat]("M + 2"), a.TermAs[Nat]("m + 1")),
					nat_order.LessThanPowSelf.At(a.TermAs[Nat]("M + 2"), a.TermAs[Nat]("m + 1")))),
			"M lies below the field width",
			"m lies below the field width")
		bounds := a.Have(
			"at a vertex the key, the merged key and the load of its cluster lie below the field width",
			Statement{
				Binders: "∀u:num.",
				Hypotheses: []string{
					"u ∈ V",
				},
				Conclusion: "r(y(u)) < (M + 2) ^ (m + 1) ∧ " +
					"f(r(y(u))) < (M + 2) ^ (m + 1) ∧ " +
					"port_load(V, σ, «q», Q, r(y(u))) < (M + 2) ^ (m + 1) ∧ " +
					"card(«cluster»(u)) ≤ m",
			},
			Derive(func(b *Argument) {
				u := b.FixAs[Nat]("u")
				vertex := b.Assume()
				named, keyName := b.ObtainAs[Nat](
					"the key of u names a vertex v",
					"∃v:num. v ∈ V ∧ p(v) = r(y(u)) ∧ r(y(v)) = r(y(u))",
					By(vertex, keys.At(u)))
				merged, mergedName := b.ObtainAs[Nat](
					"so does its merged key",
					"∃w:num. w ∈ V ∧ p(w) = f(r(y(u))) ∧ f(r(y(w))) = f(r(y(u)))",
					By(vertex, merge, keys, MergedKeysAreNames.At(V, σ, p, q, f, Q, u)))
				size := b.Have(
					"the load of the cluster counts its vertices",
					"card(«cluster»(u)) ≤ port_load(V, σ, «q», Q, r(y(u)))",
					ByArith(PortLoadDef.At(V, σ, q, Q, b.TermAs[Nat]("r(y(u))"))))
				b.Show(
					"names lie below M, and loads are at most m",
					ByArith(
						keyName,
						mergedName,
						names[1].At(named),
						names[1].At(merged),
						size,
						widths[0],
						widths[1],
						light.At(b.TermAs[Nat]("r(y(u))")),
						set_image.FunInImage.At(q, V, u),
						vertex))
			}))
		finiteCluster := a.Have(
			"a cluster is finite",
			"∀u:num. finite(«cluster»(u))",
			Derive(func(b *Argument) {
				b.FixAs[Nat]("u")
				b.Show(
					"it is part of the finite V",
					By(
						portMap,
						port_map.PortMapOnDef.At(V, σ),
						finite_set.FiniteRestrict.At(V, b.TermAs[Fun[Nat, Bool]]("λv:num. r(y(v)) = r(y(u))"))))
			}))
		trueFields := a.Have(
			"a true row of f records the name, and at each port "+
				"the far name, the far key, its load and its merged key",
			"∀v:num. "+
				"    «true row»(f, v, 0) = p(v) ∧ "+
				"    (∀i:num. "+
				"        i < 4 ⇒ "+
				"        «true row»(f, v, i + 1) = p(fst(σ((v, i)))) ∧ "+
				"        «true row»(f, v, i + 5) = r(y(fst(σ((v, i))))) ∧ "+
				"        «true row»(f, v, i + 9) = port_load(V, σ, «q», Q, r(y(fst(σ((v, i)))))) ∧ "+
				"        «true row»(f, v, i + 13) = f(r(y(fst(σ((v, i)))))))",
			Derive(func(b *Argument) {
				v := b.FixAs[Nat]("v")
				b.Show(
					"read the fields of the true row",
					By(TrueRowFields.At(Q, r, V, σ, p, y, f, v)))
			}))
		small := a.Have(
			"the table of true rows of a cluster is small",
			"∀u:num. u ∈ V ⇒ image(«true row»(f), «cluster»(u)) ∈ «tables»",
			Derive(func(b *Argument) {
				u := b.FixAs[Nat]("u")
				vertex := b.Assume()
				cluster := b.TermAs[Set[Nat]]("«cluster»(u)")
				bounded := b.Have(
					"every true row of the cluster has its first 17 fields below the width and is zero beyond",
					Statement{
						Binders: "∀v:num.",
						Hypotheses: []string{
							"v ∈ «cluster»(u)",
						},
						Conclusion: "(∀k:num. k < 17 ⇒ «true row»(f, v, k) < (M + 2) ^ (m + 1)) ∧ " +
							"(∀k:num. 17 ≤ k ⇒ «true row»(f, v, k) = 0)",
					},
					Derive(func(c *Argument) {
						v := c.FixAs[Nat]("v")
						inside := c.Conjuncts(
							c.Assume(),
							"v is a vertex",
							"v has the key of u")
						name := c.Have(
							"the name of v lies below the width",
							"p(v) < (M + 2) ^ (m + 1)",
							ByArith(inside[0], names[1].At(v), widths[0]))
						ports := c.Have(
							"at each port the far name, key, load and merged key lie below the width",
							Statement{
								Binders: "∀i:num.",
								Hypotheses: []string{
									"i < 4",
								},
								Conclusion: "p(fst(σ((v, i)))) < (M + 2) ^ (m + 1) ∧ " +
									"r(y(fst(σ((v, i))))) < (M + 2) ^ (m + 1) ∧ " +
									"port_load(V, σ, «q», Q, r(y(fst(σ((v, i)))))) < (M + 2) ^ (m + 1) ∧ " +
									"f(r(y(fst(σ((v, i)))))) < (M + 2) ^ (m + 1)",
							},
							Derive(func(d *Argument) {
								i := d.FixAs[Nat]("i")
								port := d.Assume()
								far := d.TermAs[Nat]("fst(σ((v, i)))")
								farIn := d.Have(
									"the far end is a vertex",
									"fst(σ((v, i))) ∈ V",
									By(portMap, inside[0], port, port_map.PortMapDart.At(V, σ, v, i)))
								d.Show(
									"names lie below M, which lies below the width",
									ByArith(farIn, names[1].At(far), widths[0], bounds.At(far)))
							}))
						c.Show(
							"so the row is bounded",
							By(
								name,
								ports,
								RowBound.At(
									p.Apply(v),
									c.TermAs[Fun[Nat, Nat]]("λi:num. p(fst(σ((v, i))))"),
									c.TermAs[Fun[Nat, Nat]]("λi:num. r(y(fst(σ((v, i)))))"),
									c.TermAs[Fun[Nat, Nat]]("λi:num. port_load(V, σ, «q», Q, r(y(fst(σ((v, i))))))"),
									c.TermAs[Fun[Nat, Nat]]("λi:num. f(r(y(fst(σ((v, i))))))"),
									width)))
					}))
				rowsIn := b.Have(
					"every row of the table is bounded",
					Statement{
						Binders: "∀x:num → num.",
						Hypotheses: []string{
							"x ∈ image(«true row»(f), «cluster»(u))",
						},
						Conclusion: "(∀k:num. k < 17 ⇒ x(k) < (M + 2) ^ (m + 1)) ∧ (∀k:num. 17 ≤ k ⇒ x(k) = 0)",
					},
					Derive(func(c *Argument) {
						x := c.FixAs[Fun[Nat, Nat]]("x")
						row := c.Assume()
						v, from := c.ObtainAs[Nat](
							"x is the true row of a vertex v of the cluster",
							"∃v:num. v ∈ «cluster»(u) ∧ x = «true row»(f, v)",
							By(row, set_basic.InImage.At(rows, cluster, x)))
						parts := c.Conjuncts(
							from,
							"v lies in the cluster",
							"x is the row of v")
						c.Show(
							"the row of v is bounded",
							parts[1].Rw(),
							By(parts[0], bounded.At(v)))
					}))
				home := b.Have(
					"u lies in its cluster",
					"u ∈ «cluster»(u)",
					BySets(vertex))
				some := b.Have(
					"the table holds the row of u",
					"image(«true row»(f), «cluster»(u)) ≠ ∅",
					By(
						home,
						set_image.FunInImage.At(rows, cluster, u),
						set_basic.MemberNotEmpty.At(b.TermAs[Set[Fun[Nat, Nat]]]("image(«true row»(f), «cluster»(u))"))))
				few := b.Have(
					"the table has finitely many rows, at most m",
					"finite(image(«true row»(f), «cluster»(u))) ∧ card(image(«true row»(f), «cluster»(u))) ≤ m",
					ByArith(
						finiteCluster.At(u),
						finite_set.FiniteImage.At(rows, cluster),
						cardinality.CardImageLe.At(rows, cluster),
						bounds.At(u),
						vertex))
				b.Show(
					"so it is a small table",
					By(some, few, rowsIn))
			}))
		value := a.Have(
			"the label of a vertex is its old label plus A times the code of its table",
			"∀u:num. u ∈ V ⇒ «labels»(f, u) = code(image(«true row»(f), «cluster»(u))) * A + y(u)",
			Derive(func(b *Argument) {
				b.FixAs[Nat]("u")
				vertex := b.Assume()
				b.Show(
					"read the label at a vertex",
					ByArith(vertex))
			}))
		decoded := a.Have(
			"a label decodes to its old label and the code of its table",
			Statement{
				Binders: "∀u:num.",
				Hypotheses: []string{
					"u ∈ V",
				},
				Conclusion: "div(«labels»(f, u), A) = code(image(«true row»(f), «cluster»(u))) ∧ " +
					"rem(«labels»(f, u), A) = y(u)",
			},
			Derive(func(b *Argument) {
				u := b.FixAs[Nat]("u")
				vertex := b.Assume()
				b.Show(
					"the old label lies below A",
					By(
						vertex,
						value.At(u),
						alphabet[0].At(u),
						nat_div_mod.DivModUniq.At(
							b.TermAs[Nat]("«labels»(f, u)"),
							A,
							b.TermAs[Nat]("code(image(«true row»(f), «cluster»(u)))"),
							y.Apply(u))))
			}))
		tableAt := a.Have(
			"a label decodes to the table of its cluster",
			"∀u:num. u ∈ V ⇒ «table»(«labels»(f, u)) = image(«true row»(f), «cluster»(u))",
			Derive(func(b *Argument) {
				u := b.FixAs[Nat]("u")
				vertex := b.Assume()
				divided := b.Have(
					"the label divides to the code of the table",
					"div(«labels»(f, u), A) = code(image(«true row»(f), «cluster»(u)))",
					By(vertex, decoded.At(u)))
				table := b.TermAs[Set[Fun[Nat, Nat]]]("image(«true row»(f), «cluster»(u))")
				exists := b.Have(
					"the table itself is a small table with that code",
					"∃T:set(num → num). T ∈ «tables» ∧ code(T) = code(image(«true row»(f), «cluster»(u)))",
					Derive(func(c *Argument) {
						c.Take(table)
						c.Show(
							"it is small",
							By(vertex, small.At(u)))
					}))
				chosen, picked := b.ObtainChosen(
					"choose a small table with the code of the label",
					"∃T:set(num → num). T ∈ «tables» ∧ code(T) = code(image(«true row»(f), «cluster»(u)))",
					exists)
				b.Show(
					"the code is one to one on small tables",
					divided.Rw(),
					By(picked, vertex, small.At(u), coding.At(chosen, table)))
			}))
		keyAt := a.Have(
			"the key a label reads is the old key",
			"∀u:num. u ∈ V ⇒ «key»(«labels»(f, u)) = r(y(u))",
			Derive(func(b *Argument) {
				u := b.FixAs[Nat]("u")
				vertex := b.Assume()
				b.Show(
					"the key reads the old label",
					By(vertex, decoded.At(u)))
			}))
		loadAt := a.Have(
			"the table a label decodes to counts the load of its cluster",
			Statement{
				Binders:    "∀u:num.",
				Hypotheses: []string{"u ∈ V"},
				Conclusion: "«table load»(Q, «table»(«labels»(f, u)), r(y(u))) = port_load(V, σ, «q», Q, r(y(u)))",
			},
			Derive(func(b *Argument) {
				u := b.FixAs[Nat]("u")
				vertex := b.Assume()
				table := b.Have(
					"the label of u decodes to the table of true rows of its cluster",
					"«table»(«labels»(f, u)) = image(«true row»(f), «cluster»(u))",
					By(vertex, tableAt.At(u)))
				b.Show(
					"by the fields of the true rows",
					table.Rw(),
					By(portMap, names[0], trueFields, TableCounts.At(V, σ, p, q, rows, Q, u)))
			}))
		mergedAt := a.Have(
			"the table a label decodes to reads f at its key",
			"∀u:num. u ∈ V ⇒ f(r(y(u))) = «merged»(Q, «table»(«labels»(f, u)), r(y(u)))",
			Derive(func(b *Argument) {
				u := b.FixAs[Nat]("u")
				vertex := b.Assume()
				table := b.Have(
					"the label of u decodes to the table of true rows of its cluster",
					"«table»(«labels»(f, u)) = image(«true row»(f), «cluster»(u))",
					By(vertex, tableAt.At(u)))
				cands := b.Have(
					"the table counts the candidates of f",
					"«table cands»(Q, image(«true row»(f), «cluster»(u)), r(y(u))) = "+
						"port_candidates(V, σ, «q», Q, f, r(y(u)))",
					By(portMap, names[0], trueFields, TableCandidates.At(V, σ, p, q, f, rows, Q, u)))
				b.Show(
					"so it reads the merge rule's choice",
					table.Rw(),
					cands.Rw(),
					By(
						vertex,
						set_image.FunInImage.At(q, V, u),
						b.Unfolded(merge, PortMergeDef).At(b.TermAs[Nat]("r(y(u))"))))
			}))
		ownRow := a.Have(
			"the label row a vertex builds from its ports is its true row",
			"∀u:num. u ∈ V ⇒ «label row»(«labels»(f), u) = «true row»(f, u)",
			Derive(func(b *Argument) {
				u := b.FixAs[Nat]("u")
				vertex := b.Assume()
				b.Show(
					"every label reads the old key of its vertex, a table counting that key's load, and f at that key",
					By(
						portMap,
						vertex,
						keyAt,
						loadAt,
						mergedAt,
						LabelRowTrue.At(Q, m, M, A, r, code, V, σ, p, y, f, b.TermAs[Fun[Nat, Nat]]("«labels»(f)"), u)))
			}))
		sameCluster := a.Have(
			"vertices with one key have one cluster",
			"∀u w:num. r(y(w)) = r(y(u)) ⇒ «cluster»(w) = «cluster»(u)",
			Derive(func(b *Argument) {
				b.FixAs[Nat]("u")
				b.FixAs[Nat]("w")
				same := b.Assume()
				b.Show(
					"the clusters are the vertices with that key",
					BySets(same))
			}))
		tested := a.Have(
			"every vertex passes the new test",
			Statement{
				Binders: "∀u:num.",
				Hypotheses: []string{
					"u ∈ V",
				},
				Conclusion: "«test»(p(u), " +
					"    «labels»(f, u), " +
					"    λi:num. COND(i < 4, snd(σ((u, i))), 0), " +
					"    «port names»(u), " +
					"    «port labels»(«labels»(f), u))",
			},
			Derive(func(b *Argument) {
				u := b.FixAs[Nat]("u")
				vertex := b.Assume()
				ups := b.Conjuncts(
					GroupPremises(vertex, decoded.At(u)),
					"the label divides to the code",
					"the label leaves y(u)")
				residues := b.Have(
					"the residues behind the ports are the old labels there, the padding kept at 0",
					"(λi:num. rem(«port labels»(«labels»(f), u, i), A)) = (λi:num. COND(i < 4, y(fst(σ((u, i)))), 0))",
					Derive(func(c *Argument) {
						c.Do(Funext())
						i := c.FixAs[Nat]("i")
						c.Cases(c.TermAs[Bool]("i < 4"))
						c.When(
							"at a port the far label leaves the far old label",
							func(d *Argument, port Fact) {
								farIn := d.Have(
									"the far end is a vertex",
									"fst(σ((u, i))) ∈ V",
									By(portMap, vertex, port, port_map.PortMapDart.At(V, σ, u, i)))
								d.Show(
									"read the far label",
									By(port, farIn, decoded.At(d.TermAs[Nat]("fst(σ((u, i)))"))))
							})
						c.Otherwise(
							"beyond the ports both are 0",
							func(d *Argument, beyond Fact) {
								d.Show(
									"the residue of 0 is 0",
									By(beyond, nat_div_mod.ZeroMod.At(A)))
							})
					}))
				home := b.Have(
					"u lies in its cluster",
					"u ∈ «cluster»(u)",
					BySets(vertex))
				own := b.Have(
					"the table of the cluster holds the true row of u",
					"«label row»(«labels»(f), u) ∈ image(«true row»(f), «cluster»(u))",
					By(
						vertex,
						home,
						ownRow.At(u),
						set_image.FunInImage.At(rows, b.TermAs[Set[Nat]]("«cluster»(u)"), u)))
				ports := b.Have(
					"a port into the cluster leads to the same table",
					Statement{
						Binders: "∀i:num.",
						Hypotheses: []string{
							"i < 4",
							"«key»(«port labels»(«labels»(f), u, i)) = r(y(u))",
						},
						Conclusion: "«table»(«port labels»(«labels»(f), u, i)) = image(«true row»(f), «cluster»(u))",
					},
					Derive(func(c *Argument) {
						i := c.FixAs[Nat]("i")
						link := c.Conjuncts(
							c.Assume(),
							"i is a port",
							"the far key is the key of u")
						far := c.TermAs[Nat]("fst(σ((u, i)))")
						farIn := c.Have(
							"the far end is a vertex",
							"fst(σ((u, i))) ∈ V",
							By(portMap, vertex, link[0], port_map.PortMapDart.At(V, σ, u, i)))
						padded := c.Have(
							"below 4 the padding is not read",
							"«port labels»(«labels»(f), u, i) = «labels»(f, fst(σ((u, i))))",
							ByArith(link[0]))
						keys := c.Have(
							"the far end has the key of u",
							"r(y(fst(σ((u, i))))) = r(y(u))",
							By(link[1], padded, farIn, keyAt.At(far)))
						c.Show(
							"so it has the table of the same cluster",
							padded.Rw(),
							By(farIn, tableAt.At(far), sameCluster.At(u, far), keys))
					}))
				inTable := b.Have(
					"the true rows of the cluster lie in its table",
					"∀v:num. v ∈ «cluster»(u) ⇒ «true row»(f, v) ∈ image(«true row»(f), «cluster»(u))",
					Derive(func(c *Argument) {
						v := c.FixAs[Nat]("v")
						inside := c.Assume()
						c.Show(
							"a row of a vertex of the cluster",
							By(inside, set_image.FunInImage.At(rows, c.TermAs[Set[Nat]]("«cluster»(u)"), v)))
					}))
				checked := b.Have(
					"the table of the cluster has distinct names and is connected through its links",
					"injective_on(image(«true row»(f), «cluster»(u)), λw:num → num. w(0)) ∧ "+
						"«closed»(image(«true row»(f), «cluster»(u)), r(y(u)))",
					By(
						vertex,
						portMap,
						names[0],
						clustered,
						PortClusterConnected.At(V, σ, q, u),
						trueFields,
						inTable,
						ClusterTable.At(
							V,
							σ,
							p,
							q,
							rows,
							b.TermAs[Set[Fun[Nat, Nat]]]("image(«true row»(f), «cluster»(u))"),
							u)))
				table := b.Have(
					"the label of u decodes to its cluster's table",
					"«table»(«labels»(f, u)) = image(«true row»(f), «cluster»(u))",
					By(vertex, tableAt.At(u)))
				key := b.Have(
					"and to its key",
					"«key»(«labels»(f, u)) = r(y(u))",
					By(vertex, keyAt.At(u)))
				coded := b.Have(
					"the label codes a small table, its cluster's",
					"∃T:set(num → num). T ∈ «tables» ∧ code(T) = div(«labels»(f, u), A)",
					Derive(func(c *Argument) {
						c.Take(c.TermAs[Set[Fun[Nat, Nat]]]("image(«true row»(f), «cluster»(u))"))
						c.Show(
							"it is small, and the label divides to its code",
							By(ups[0], small.At(u), vertex))
					}))
				b.Show(
					"the label passes the old test at its residues, codes "+
						"its table, holds its row, agrees along the cluster",
					residues.Rw(),
					key.Rw(),
					table.Rw(),
					By(ups[1], oldParts[1].At(u), vertex, coded, own, ports, checked))
			}))
		below := a.Have(
			"the labels lie below A·(M + 2)^c on V and vanish off V",
			"(∀u:num. u ∈ V ⇒ «labels»(f, u) < A * (M + 2) ^ ((m + 1) * (17 * m))) ∧ "+
				"(∀u:num. u ∉ V ⇒ «labels»(f, u) = 0)",
			Derive(func(b *Argument) {
				on := b.Have(
					"on V: an old letter plus A times a code below (M + 2)^c",
					"∀u:num. u ∈ V ⇒ «labels»(f, u) < A * (M + 2) ^ ((m + 1) * (17 * m))",
					Derive(func(c *Argument) {
						u := c.FixAs[Nat]("u")
						vertex := c.Assume()
						table := c.TermAs[Set[Fun[Nat, Nat]]]("image(«true row»(f), «cluster»(u))")
						codeBelow := c.Have(
							"the code of the table lies below (M + 2)^c",
							"code(image(«true row»(f), «cluster»(u))) < (M + 2) ^ ((m + 1) * (17 * m))",
							By(vertex, small.At(u), coding.At(table, table)))
						c.Show(
							"y(u) < A and the code lies below (M + 2)^c",
							ByArith(
								vertex,
								value.At(u),
								alphabet[0].At(u),
								codeBelow,
								nat_order.LessEqMulMono.At(
									A,
									c.TermAs[Nat]("code(image(«true row»(f), «cluster»(u))) + 1"),
									c.TermAs[Nat]("(M + 2) ^ ((m + 1) * (17 * m))"))))
					}))
				b.Show(
					"off V the label is 0",
					By(on))
			}))
		a.Show(
			"the labels lie in the alphabet and pass the test at every vertex",
			Simp(Fwd(port_tree_label.PortChecksDef)),
			By(
				tested,
				below,
				LabelAlphabet.At(
					V,
					a.TermAs[Nat]("A * (M + 2) ^ ((m + 1) * (17 * m))"),
					a.TermAs[Fun[Nat, Nat]]("«labels»(f)"))))
	}),
})}

// ClusterRound — a radius-one certified clustering whose keys name vertices of
// their clusters and whose loads are at most m extends, over an alphabet
// larger by the factor (M + 2)^c with c = 17m(m + 1), to a radius-one
// certificate of its merge round. A new label is the old label plus A times
// the code (num_segment.DigitRowSetCode) of the table of its cluster: a row per vertex, holding
// its name and, at each port, the name, key, load and merged key of the far
// end. A vertex checks the old test at the residues mod A, that its label
// codes a small table holding its own row, that the table agrees with the
// tables behind its ports into the cluster, and that it has distinct names and
// is connected through its links. Such a table is the cluster's
// (ClusterTable), and it counts the load and the candidates of the cluster
// (TableCounts, TableCandidates), so the merged keys it reads satisfy the
// merge rule. A passing labeling reads a merge map (RoundLabelsRead,
// soundness), and the labels of the merge map pass (RoundLabelsPass,
// completeness); the merge map is unique (HeavyStarChoice), so a passing
// labeling carries the old labels and the tables of that map, which make it
// the merge map's labels.
var ClusterRound = clusterRoundThm{family.Add(registry.ProofEntry{
	Name: "ClusterRound",
	Key:  "prop_35e3a1f3c593d58f",
	Reading: "A radius-one certified clustering whose keys are member names " +
		"and whose loads are at most m extends, over an alphabet larger by (M + " +
		"2)^c with c depending only on m, to a certificate of its merge round.",
	Build: family.Theorem(Statement{
		Binders: "∀Q m:num.",
		Conclusion: "∃c:num. " +
			"∀M A:num. " +
			"∀t:(num → num → (num → num) → (num → num) → (num → num) → bool). " +
			"∀r:(num → num). " +
			"    (∀V:set(num). ∀σ:(prod(num, num) → prod(num, num)). ∀p:(num → num). " +
			"        port_map_on(V, σ) ∧ port_names(V, M, p) ⇒ " +
			"        (∃!z:(num → num). port_checks(V, σ, p, A, t, z)) ∧ " +
			"        (∀z:(num → num). " +
			"            port_checks(V, σ, p, A, t, z) ⇒ " +
			"            port_clusters(V, σ, λu:num. r(z(u))) ∧ " +
			"            (∀u:num. u ∈ V ⇒ ∃v:num. v ∈ V ∧ p(v) = r(z(u)) ∧ r(z(v)) = r(z(u))) ∧ " +
			"            (∀i:num. " +
			"                i ∈ image(λu:num. r(z(u)), V) ⇒ port_load(V, σ, λu:num. r(z(u)), Q, i) ≤ m))) ⇒ " +
			"    ∃t₁:(num → num → (num → num) → (num → num) → (num → num) → bool). " +
			"    ∃r₁ s:(num → num). " +
			"    ∀V:set(num). " +
			"    ∀σ:(prod(num, num) → prod(num, num)). " +
			"    ∀p:(num → num). " +
			"        port_map_on(V, σ) ∧ port_names(V, M, p) ⇒ " +
			"        (∃!z:(num → num). port_checks(V, σ, p, A * (M + 2) ^ c, t₁, z)) ∧ " +
			"        (∀z:(num → num). " +
			"            port_checks(V, σ, p, A * (M + 2) ^ c, t₁, z) ⇒ " +
			"            port_checks(V, σ, p, A, t, λu:num. s(z(u))) ∧ " +
			"            (∃f:(num → num). " +
			"                port_merge(V, σ, λu:num. r(s(z(u))), Q, f) ∧ " +
			"                (∀u:num. u ∈ V ⇒ r₁(z(u)) = f(r(s(z(u)))))))",
	}, func(a *Argument, Q, m *Expr[Nat]) {
		a.Take(a.TermAs[Nat]("(m + 1) * (17 * m)"))
		M := a.FixAs[Nat]("M")
		A := a.FixAs[Nat]("A")
		t := a.FixAs[Fun[Nat, Fun[Nat, Fun3[Fun[Nat, Nat], Fun[Nat, Nat], Fun[Nat, Nat], Bool]]]]("t")
		r := a.FixAs[Fun[Nat, Nat]]("r")
		scheme := a.Assume()
		code, numbered := a.ObtainAs[Fun[Set[Fun[Nat, Nat]], Nat]](
			"number the small tables one to one below ((M + 2)^(m + 1))^(17m)",
			"∃code:set(num → num) → num. ∀T U:set(num → num). "+
				"    T ∈ «tables» ∧ U ∈ «tables» ⇒ "+
				"    code(T) < ((M + 2) ^ (m + 1)) ^ (17 * m) ∧ (code(T) = code(U) ⇒ T = U)",
			By(num_segment.DigitRowSetCode.At(a.TermAs[Nat]("17"), a.TermAs[Nat]("(M + 2) ^ (m + 1)"), m)))
		coding := a.Simplified(numbered, Rev(nat_arith.PowPow))
		a.Take(a.Term("«test»"))
		a.Take(a.TermAs[Fun[Nat, Nat]]("«reader»"))
		a.Take(a.TermAs[Fun[Nat, Nat]]("λx:num. rem(x, A)"))
		V := a.FixAs[Set[Nat]]("V")
		σ := a.FixAs[Fun[Prod[Nat, Nat], Prod[Nat, Nat]]]("σ")
		p := a.FixAs[Fun[Nat, Nat]]("p")
		given := a.Conjuncts(
			a.Assume(),
			"σ is a port map on V",
			"the names are distinct and below M")
		portMap, named := given[0], given[1]
		distinct := a.Conjuncts(
			a.Unfolded(named, port_tree_label.PortNamesDef),
			"the names are distinct",
			"the names lie below M")[0]
		old := a.Conjuncts(
			GroupPremises(portMap, named, scheme.At(V, σ, p)),
			"exactly one labeling passes the old checks",
			"a passing labeling clusters into light connected clusters keyed by names")
		y, only := a.UnpackAs[Fun[Nat, Nat]](old[0], "y")
		oldOnly := a.Have(
			"a labeling passes the old checks exactly when it is y",
			"∀w:num → num. port_checks(V, σ, p, A, t, w) ⇔ w = y",
			By(only))
		oldPass := a.Have(
			"y passes the old checks",
			"port_checks(V, σ, p, A, t, y)",
			By(oldOnly.At(y)))
		yBelow := a.Have(
			"the old labels lie below A on V",
			"∀u:num. u ∈ V ⇒ y(u) < A",
			By(a.Unfolded(oldPass, port_tree_label.PortChecksDef), LabelAlphabet.At(V, A, y)))
		clusters := a.Conjuncts(
			GroupPremises(oldPass, old[1].At(y)),
			"the clusters of y are connected",
			"every key of y names a vertex of its cluster",
			"every cluster of y is light")
		q := a.TermAs[Fun[Nat, Nat]]("«q»")
		f, merging := a.UnpackAs[Fun[Nat, Nat]](
			GroupPremises(portMap, HeavyStarChoice.At(V, σ, q, Q)), "f")
		fMerge := a.Have(
			"f is the merge map of the clusters of y",
			"port_merge(V, σ, «q», Q, f)",
			By(merging))
		reads := a.Have(
			"a passing labeling reads the old labeling and the merge round",
			Statement{
				Binders:    "∀z:num → num.",
				Hypotheses: []string{"port_checks(V, σ, p, A * (M + 2) ^ ((m + 1) * (17 * m)), «test», z)"},
				Conclusion: "(∀u:num. rem(z(u), A) = y(u)) ∧ " +
					"(∀u:num. u ∉ V ⇒ z(u) = 0) ∧ " +
					"(∃g:num → num. " +
					"    port_merge(V, σ, «q», Q, g) ∧ " +
					"    (∀u:num. " +
					"        u ∈ V ⇒ " +
					"        «table»(z(u)) = image(«true row»(g), «cluster»(u)) ∧ " +
					"        code(«table»(z(u))) = div(z(u), A) ∧ " +
					"        «reader»(z(u)) = g(r(y(u)))))",
			},
			Derive(func(b *Argument) {
				z := b.FixAs[Fun[Nat, Nat]]("z")
				passes := b.Assume()
				b.Show(
					"by the reading of passing labels",
					By(
						portMap,
						distinct,
						oldOnly,
						clusters[0],
						passes,
						RoundLabelsRead.At(Q, m, M, A, t, r, code, V, σ, p, y, z)))
			}))
		labels := a.TermAs[Fun[Nat, Nat]]("«labels»(f)")
		passing := a.Have(
			"the labels of the merge map pass",
			"port_checks(V, σ, p, A * (M + 2) ^ ((m + 1) * (17 * m)), «test», «labels»(f))",
			By(
				portMap,
				named,
				oldPass,
				clusters[1],
				clusters[0],
				clusters[2],
				coding,
				fMerge,
				RoundLabelsPass.At(Q, m, M, A, t, r, code, V, σ, p, y, f)))
		unique := a.Have(
			"every passing labeling is the labels of the merge map",
			Statement{
				Binders: "∀z:num → num.",
				Hypotheses: []string{
					"port_checks(V, σ, p, A * (M + 2) ^ ((m + 1) * (17 * m)), «test», z)",
				},
				Conclusion: "z = «labels»(f)",
			},
			Derive(func(b *Argument) {
				z := b.FixAs[Fun[Nat, Nat]]("z")
				passes := b.Assume()
				known := b.Conjuncts(
					GroupPremises(passes, reads.At(z)),
					"z leaves y mod A",
					"z vanishes off V",
					"z reads a merge map g")
				_, readG := b.UnpackAs[Fun[Nat, Nat]](known[2], "g")
				gParts := b.Conjuncts(
					readG,
					"g is a merge map",
					"the tables of z are the true tables of g")
				sameMap := b.Have(
					"the merge map is unique, so g is f",
					"g = f",
					By(gParts[0], fMerge, merging))
				fTables := b.Simplified(gParts[1], Fwd(sameMap))
				b.Do(Funext())
				u := b.FixAs[Nat]("u")
				b.Cases(b.TermAs[Bool]("u ∈ V"))
				b.When(
					"at a vertex both are y(u) plus A times the code of the true table of the cluster",
					func(c *Argument, vertex Fact) {
						positive := c.Have(
							"A is positive, as y(u) < A",
							"A ≠ 0",
							ByArith(vertex, yBelow.At(u)))
						quotient := c.Have(
							"z(u) divides by A to the code of the true table of the cluster of u",
							"div(z(u), A) = code(image(«true row»(f), «cluster»(u)))",
							By(vertex, fTables.At(u)))
						c.Show(
							"a number is its quotient times A plus its residue",
							ByArith(
								positive,
								quotient,
								vertex,
								known[0].At(u),
								nat_div_mod.Division.At(c.TermAs[Nat]("z(u)"), A)))
					})
				b.Otherwise(
					"off V both vanish",
					func(c *Argument, off Fact) {
						c.Show(
							"both are 0",
							By(off, known[1].At(u)))
					})
			}))
		a.Do(SplitConj(
			Case(
				"the labels of the merge map are the one passing labeling",
				Witness(labels),
				By(passing, unique)),
			Case(
				"a passing labeling leaves the old labeling and reads the merge round",
				Derive(func(b *Argument) {
					z := b.FixAs[Fun[Nat, Nat]]("z")
					passes := b.Assume()
					known := b.Conjuncts(
						GroupPremises(passes, reads.At(z)),
						"z leaves y mod A",
						"z vanishes off V",
						"z reads a merge map")
					residues := b.Have(
						"the residues of z are y",
						"(λu:num. rem(z(u), A)) = y",
						Derive(func(c *Argument) {
							c.Do(Funext())
							u := c.FixAs[Nat]("u")
							c.Show(
								"pointwise",
								By(known[0].At(u)))
						}))
					reduced := b.Have(
						"so the residues pass the old checks",
						"port_checks(V, σ, p, A, t, λu:num. rem(z(u), A))",
						residues.Rw(),
						By(oldPass))
					merged := b.Simplified(known[2], Fwd(known[0]))
					round := b.Have(
						"the merge map of the residues' keys is read off z",
						"∃g:num → num. "+
							"    port_merge(V, σ, λu:num. r(rem(z(u), A)), Q, g) ∧ "+
							"    (∀u:num. u ∈ V ⇒ «reader»(z(u)) = g(r(rem(z(u), A))))",
						Simp(Fwd(known[0])),
						Derive(func(c *Argument) {
							g, read := c.UnpackAs[Fun[Nat, Nat]](merged, "g")
							gParts := c.Conjuncts(
								read,
								"g is a merge map",
								"the tables of z read g")
							reader := c.Have(
								"the reader reads g at the old keys",
								"∀u:num. u ∈ V ⇒ «merged»(Q, «table»(z(u)), r(y(u))) = g(r(y(u)))",
								Derive(func(d *Argument) {
									u := d.FixAs[Nat]("u")
									vertex := d.Assume()
									d.Show(
										"the third reading at u",
										By(GroupPremises(vertex, gParts[1].At(u))))
								}))
							c.Take(g)
							c.Show(
								"g merges the keys of y",
								By(gParts[0], reader))
						}))
					b.Show(
						"the residues pass the old checks, and the merge map reads the keys",
						By(reduced, round))
				}))))
	}),
})}
