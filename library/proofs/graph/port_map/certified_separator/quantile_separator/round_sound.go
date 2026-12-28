package quantile_separator

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/certified_separator/certified_separator"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_div_mod"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/registry"
)

// RoundRecordSound — what a passing round of quantile records says: on a
// clustering whose clusters are connected, by keys q and names p, records y
// that pass port_round_test at every vertex carry each cluster's load and the
// merged key of a merge map, and two labelings that pass the round with
// records below 2^(7177w) are equal. The records read a merge map: the map
// that sends each key to the merged key its cluster's records hold is well read,
// as field 8 is the same across a cluster (RecordConstants), and at a key the
// round test makes field 8 the least key of a candidate slot, else the key
// itself, the keys of candidate slots being the candidates of the map
// (SlotsAreCandidates). Two passing labelings read the same map, as there is
// only one (HeavyStarChoice), so they agree on every field (RecordsAgree), and
// numbers below 2^(7177w) with equal fields are equal (nat_div_mod.DigitsDetermine).
var RoundRecordSound = roundRecordSoundThm{family.Add(registry.ProofEntry{
	Name: "RoundRecordSound",
	Key:  "prop_98a0335057357058",
	Reading: "Records that pass one quantile round on a clustering carry " +
		"each cluster's load and its key under the merge map, and are unique.",
	Build: family.Sections(Statement{
		Binders: "∀V:set(num). ∀σ:(prod(num, num) → prod(num, num)). ∀p q y:(num → num). ∀Q w:num.",
		Hypotheses: []string{
			"port_map_on(V, σ)",
			"injective_on(V, p)",
			"port_clusters(V, σ, q)",
			"∀u:num. u ∈ V ⇒ «round check»(q, y, u)",
		},
		Conclusion: "(∃f:(num → num). " +
			"    port_merge(V, σ, q, Q, f) ∧ " +
			"    (∀u:num. " +
			"        u ∈ V ⇒ «entry»(y(u), 8) = f(q(u)) ∧ «entry»(y(u), 7) = port_load(V, σ, q, Q, q(u)))) ∧ " +
			"(∀y₁ y₂:(num → num). " +
			"    (∀u:num. " +
			"        u ∈ V ⇒ " +
			"        «round check»(q, y₁, u) ∧ " +
			"        «round check»(q, y₂, u) ∧ " +
			"        y₁(u) < 2 ^ (7177 * w) ∧ " +
			"        y₂(u) < 2 ^ (7177 * w)) ⇒ " +
			"    (∀u:num. u ∈ V ⇒ y₁(u) = y₂(u)))",
		Abbrev: Abbrev{
			{Name: "cand", Text: "λs:num. " +
				"    0 < «entry»(y(u), 6) ∧ " +
				"    «entry»(y(u), 15 + 7 * s) = «entry»(y(u), 9 + 7 * s) ∧ " +
				"    («entry»(y(u), 7) < «entry»(y(u), 14 + 7 * s) ∨ " +
				"        («entry»(y(u), 7) = «entry»(y(u), 14 + 7 * s) ∧ «entry»(y(u), 9 + 7 * s) < q(u))) ∧ " +
				"    «entry»(y(u), 7) < 1024 * Q * «entry»(y(u), 13 + 7 * s)"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		// Records that pass the round test at every vertex read a merge map, and
		// hold their clusters' loads.
		mergeMap := ctx.Lemma(Statement{
			Binders: "∀V:set(num). ∀σ:(prod(num, num) → prod(num, num)). ∀p q y:(num → num). ∀Q w:num.",
			Hypotheses: []string{
				"port_map_on(V, σ)",
				"injective_on(V, p)",
				"port_clusters(V, σ, q)",
				"∀u:num. u ∈ V ⇒ «round check»(q, y, u)",
			},
			Conclusion: "∃f:(num → num). " +
				"    port_merge(V, σ, q, Q, f) ∧ " +
				"    (∀u:num. u ∈ V ⇒ «entry»(y(u), 8) = f(q(u)) ∧ «entry»(y(u), 7) = port_load(V, σ, q, Q, q(u)))",
		}, func(
			a *Argument,
			V *Expr[Set[Nat]],
			σ *Arrow[Prod[Nat, Nat], Prod[Nat, Nat]],
			p, q, y *Arrow[Nat, Nat],
			Q, w *Expr[Nat],
			portMap, distinct, clustered, passes Fact,
		) {
			onClusters := a.Have(
				"the records pass on every cluster",
				"∀v x:num. x ∈ {x:num | x ∈ V ∧ q(x) = q(v)} ⇒ «round check»(q, y, x)",
				By(passes))
			sameKey := a.Have(
				"two vertices of one cluster hold the same merged key",
				"∀u v:num. u ∈ V ∧ v ∈ V ∧ q(v) = q(u) ⇒ «entry»(y(v), 8) = «entry»(y(u), 8)",
				Derive(func(b *Argument) {
					u := b.FixAs[Nat]("u")
					b.FixAs[Nat]("v")
					given := b.Assume()
					b.Show(
						"field 8 is constant on the cluster of u",
						By(given, distinct, clustered, onClusters, RecordConstants.At(V, σ, p, q, y, Q, w, u)))
				}))
			g, read := a.ObtainAs[Fun[Nat, Nat]](
				"read a map g off the records: a key goes to the merged key its cluster's records hold",
				"∃g:num → num. (∀u:num. u ∈ V ⇒ g(q(u)) = «entry»(y(u), 8)) ∧ (∀i:num. i ∉ image(q, V) ⇒ g(i) = i)",
				Derive(func(b *Argument) {
					b.Take(b.TermAs[Fun[Nat, Nat]](
						"λi:num. COND(i ∈ image(q, V), «entry»(y(εv:num. v ∈ V ∧ q(v) = i), 8), i)"))
					reads := b.Have(
						"at a key the map reads the merged key of the cluster",
						Statement{
							Binders: "∀u:num.",
							Hypotheses: []string{
								"u ∈ V",
							},
							Conclusion: "COND(q(u) ∈ image(q, V), «entry»(y(εv:num. v ∈ V ∧ q(v) = q(u)), 8), q(u)) = " +
								"«entry»(y(u), 8)",
						},
						Derive(func(c *Argument) {
							u := c.FixAs[Nat]("u")
							vertex := c.Assume()
							chosen, picked := c.ObtainChosen(
								"choose a vertex with the key of u, as u itself is one",
								"∃v:num. v ∈ V ∧ q(v) = q(u)",
								vertex)
							c.Show(
								"the chosen vertex lies in the cluster of u",
								By(vertex, picked, sameKey.At(u, chosen), set_image.FunInImage.At(q, V, u)))
						}))
					b.Show(
						"and elsewhere it is the identity",
						By(reads))
				}))
			parts := a.Conjuncts(
				read,
				"g reads the merged key at each key",
				"g fixes what is not a key")
			merges := a.Have(
				"g is a merge map",
				"port_merge(V, σ, q, Q, g)",
				Derive(func(b *Argument) {
					b.Do(Simp(Fwd(certified_separator.PortMergeDef)))
					i := b.FixAs[Nat]("i")
					b.Cases(b.TermAs[Bool]("i ∈ image(q, V)"))
					b.When(
						"at a key, g reads the merged key of the cluster, the least candidate if there is one",
						func(c *Argument, key Fact) {
							u, named := c.ObtainAs[Nat](
								"i is the key of a vertex u",
								"∃u:num. u ∈ V ∧ q(u) = i",
								BySets(key))
							vertex := c.Conjuncts(
								named,
								"u is a vertex",
								"u has the key i")
							cands := c.Have(
								"the candidates of g at the key of u are the keys of the candidate slots of u",
								"∀j:num. "+
									"    j ∈ port_candidates(V, σ, q, Q, g, q(u)) ⇔ (∃s:num. s < 1024 ∧ «cand»(s) ∧ «slot key»(s) = j)",
								Derive(func(d *Argument) {
									j := d.FixAs[Nat]("j")
									d.Show(
										"g reads field 8 at every key",
										By(
											portMap,
											distinct,
											clustered,
											passes,
											parts[0],
											vertex[0],
											SlotsAreCandidates.At(V, σ, p, q, y, g, Q, w, u, j)))
								}))
							round := roundParts(c, passes, u, vertex[0])
							c.Cases(c.TermAs[Bool]("∃s:num. s < 1024 ∧ «cand»(s)"))
							c.When(
								"with a candidate slot, field 8 is the least candidate",
								func(d *Argument, some Fact) {
									least := d.Have(
										"field 8 is a candidate below every candidate",
										"«entry»(y(u), 8) ∈ port_candidates(V, σ, q, Q, g, q(u)) ∧ "+
											"(∀h:num. h ∈ port_candidates(V, σ, q, Q, g, q(u)) ⇒ «entry»(y(u), 8) ≤ h)",
										By(some, round[8], cands))
									same := d.Have(
										"so it is the merge rule's choice",
										"«entry»(y(u), 8) = "+
											"εj:num. "+
											"    j ∈ port_candidates(V, σ, q, Q, g, q(u)) ∧ "+
											"    (∀h:num. h ∈ port_candidates(V, σ, q, Q, g, q(u)) ⇒ j ≤ h)",
										By(
											least,
											nat_order.LeastChoice.At(
												d.TermAs[Fun[Nat, Bool]]("λh:num. h ∈ port_candidates(V, σ, q, Q, g, q(u))"),
												d.TermAs[Nat]("«entry»(y(u), 8)"))))
									nonEmpty := d.Have(
										"so the key has a candidate",
										"port_candidates(V, σ, q, Q, g, q(u)) ≠ ∅",
										By(least, set_basic.MemberNotEmpty.At(d.TermAs[Set[Nat]]("port_candidates(V, σ, q, Q, g, q(u))"))))
									d.Show(
										"g at i is the least candidate",
										vertex[1].RwRev(),
										By(vertex[0], same, nonEmpty, parts[0].At(u), set_image.FunInImage.At(q, V, u)))
								})
							c.Otherwise(
								"with no candidate slot, field 8 is the key itself and the key has no candidate",
								func(d *Argument, none Fact) {
									empty := d.Have(
										"g has no candidate at the key of u",
										"port_candidates(V, σ, q, Q, g, q(u)) = ∅",
										By(
											none,
											cands,
											set_basic.MemberNotEmpty.At(d.TermAs[Set[Nat]]("port_candidates(V, σ, q, Q, g, q(u))"))))
									d.Show(
										"g fixes i",
										vertex[1].RwRev(),
										By(none, round[9], empty, vertex[0], parts[0].At(u)))
								})
						})
					b.Otherwise(
						"off the keys g is the identity",
						func(c *Argument, none Fact) {
							c.Show(
								"g fixes i",
								By(none, parts[1].At(i)))
						})
				}))
			loads := a.Have(
				"each record holds its cluster's load",
				"∀u:num. u ∈ V ⇒ «entry»(y(u), 7) = port_load(V, σ, q, Q, q(u))",
				Derive(func(b *Argument) {
					u := b.FixAs[Nat]("u")
					vertex := b.Assume()
					b.Show(
						"field 7 is the load",
						By(portMap, distinct, clustered, vertex, onClusters, RecordLoad.At(V, σ, p, q, y, Q, w, u)))
				}))
			a.Take(g)
			a.Show(
				"g merges, and every record holds g at its key and its cluster's load",
				By(merges, parts[0], loads))
		})
		return ctx.Theorem(headline, func(
			a *Argument,
			V *Expr[Set[Nat]],
			σ *Arrow[Prod[Nat, Nat], Prod[Nat, Nat]],
			p, q, y *Arrow[Nat, Nat],
			Q, w *Expr[Nat],
			portMap, distinct, clustered, passes Fact,
		) {
			existence := a.Have(
				"the records read a merge map and hold their clusters' loads",
				"∃f:(num → num). "+
					"    port_merge(V, σ, q, Q, f) ∧ "+
					"    (∀u:num. u ∈ V ⇒ «entry»(y(u), 8) = f(q(u)) ∧ «entry»(y(u), 7) = port_load(V, σ, q, Q, q(u)))",
				By(portMap, distinct, clustered, passes, At(mergeMap, V, σ, p, q, y, Q, w)))
			unique := a.Have(
				"two labelings that pass the round with records below 2^(7177w) are equal",
				"∀y₁ y₂:(num → num). "+
					"    (∀u:num. "+
					"        u ∈ V ⇒ "+
					"        «round check»(q, y₁, u) ∧ "+
					"        «round check»(q, y₂, u) ∧ "+
					"        y₁(u) < 2 ^ (7177 * w) ∧ "+
					"        y₂(u) < 2 ^ (7177 * w)) ⇒ "+
					"    (∀u:num. u ∈ V ⇒ y₁(u) = y₂(u))",
				Derive(func(b *Argument) {
					y1 := b.FixAs[Fun[Nat, Nat]]("y₁")
					y2 := b.FixAs[Fun[Nat, Nat]]("y₂")
					given := b.Assume()
					passes1 := b.Have(
						"y₁ passes the round test everywhere",
						"∀u:num. u ∈ V ⇒ «round check»(q, y₁, u)",
						By(given))
					passes2 := b.Have(
						"and so does y₂",
						"∀u:num. u ∈ V ⇒ «round check»(q, y₂, u)",
						By(given))
					f, read1 := b.ObtainAs[Fun[Nat, Nat]](
						"y₁ reads a merge map f",
						"∃f:(num → num). "+
							"    port_merge(V, σ, q, Q, f) ∧ "+
							"    (∀u:num. "+
							"        u ∈ V ⇒ «entry»(y₁(u), 8) = f(q(u)) ∧ «entry»(y₁(u), 7) = port_load(V, σ, q, Q, q(u)))",
						By(portMap, distinct, clustered, passes1, At(mergeMap, V, σ, p, q, y1, Q, w)))
					reads := b.Conjuncts(
						read1,
						"f is a merge map",
						"each record of y₁ holds f at its key and its cluster's load")
					_, read2 := b.ObtainAs[Fun[Nat, Nat]](
						"y₂ reads a merge map f₂",
						"∃f₂:(num → num). "+
							"    port_merge(V, σ, q, Q, f₂) ∧ "+
							"    (∀u:num. "+
							"        u ∈ V ⇒ «entry»(y₂(u), 8) = f₂(q(u)) ∧ «entry»(y₂(u), 7) = port_load(V, σ, q, Q, q(u)))",
						By(portMap, distinct, clustered, passes2, At(mergeMap, V, σ, p, q, y2, Q, w)))
					same := b.Have(
						"the merge map is unique",
						"f₂ = f",
						By(portMap, reads[0], read2, certified_separator.HeavyStarChoice.At(V, σ, q, Q)))
					keys1 := b.Have(
						"y₁ holds f at every key",
						"∀u:num. u ∈ V ⇒ «entry»(y₁(u), 8) = f(q(u))",
						By(reads[1]))
					keys2 := b.Have(
						"and so does y₂",
						"∀u:num. u ∈ V ⇒ «entry»(y₂(u), 8) = f(q(u))",
						By(read2, same))
					b.Show(
						"records below 2^(7177w) with equal fields are equal",
						b.ForEach(func(u *Expr[Nat]) Action {
							return Derive(func(c *Argument) {
								vertex := c.Assume()
								fields := c.Have(
									"y₁(u) and y₂(u) agree on every field",
									"∀j:num. j < 7177 ⇒ «entry»(y₁(u), j) = «entry»(y₂(u), j)",
									Derive(func(d *Argument) {
										j := d.FixAs[Nat]("j")
										field := d.Assume()
										d.Show(
											"both records pass, and both hold f at every key",
											By(
												portMap,
												distinct,
												clustered,
												passes1,
												passes2,
												keys1,
												keys2,
												vertex,
												field,
												RecordsAgree.At(V, σ, p, q, y2, y1, f, Q, w, u, j)))
									}))
								small := c.Have(
									"both lie below 2^(w·7177)",
									"y₁(u) < 2 ^ (w * 7177) ∧ y₂(u) < 2 ^ (w * 7177)",
									By(GroupPremises(vertex, given.At(u)), nat_arith.MulSym.At(c.TermAs[Nat]("7177"), w)))
								c.Show(
									"so they are equal",
									By(
										small,
										fields,
										nat_arith.PowPow.At(c.TermAs[Nat]("2"), w, c.TermAs[Nat]("7177")),
										nat_div_mod.DigitsDetermine.At(
											c.TermAs[Nat]("2 ^ w"), c.TermAs[Nat]("7177"), c.TermAs[Nat]("y₁(u)"), c.TermAs[Nat]("y₂(u)"))))
							})
						}))
				}))
			a.Show(
				"the merge map read off the records, and their uniqueness",
				By(existence, unique))
		})
	}),
})}
