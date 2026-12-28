package quantile_separator

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/certified_separator/port_tree_label"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_div_mod"
	"github.com/euc-ai/xugo/library/registry"
)

// ClusterLabelsAgree — two families of records that pass the round test on a
// cluster carry the same tree label, their lowest five fields: both pass the
// tree checks of the cluster read as a port map of its own
// (ClusterTreeChecks), whose labeling is unique (TreeLabelsUnique).
var ClusterLabelsAgree = clusterLabelsAgreeThm{family.Add(registry.ProofEntry{
	Name: "ClusterLabelsAgree",
	Key:  "prop_ff6af4c4ee238ac9",
	Build: family.Theorem(Statement{
		Binders: "∀V:set(num). " +
			"∀σ:(prod(num, num) → prod(num, num)). " +
			"∀p q y z:(num → num). " +
			"∀Q w u x:num.",
		Hypotheses: []string{
			"port_map_on(V, σ)",
			"injective_on(V, p)",
			"port_clusters(V, σ, q)",
			"u ∈ V",
			"∀v:num. v ∈ «C» ⇒ «round check»(q, y, v)",
			"∀v:num. v ∈ «C» ⇒ «round check»(q, z, v)",
			"x ∈ «C»",
		},
		Conclusion: "rem(z(x), 2 ^ (5 * w)) = rem(y(x), 2 ^ (5 * w))",
	}, func(
		a *Argument,
		V *Expr[Set[Nat]],
		σ *Arrow[Prod[Nat, Nat], Prod[Nat, Nat]],
		p, q, y, z *Arrow[Nat, Nat],
		Q, w, u, x *Expr[Nat],
		portMap, distinct, clustered, inV, passesY, passesZ, inside Fact,
	) {
		frame := a.Conjuncts(
			GroupPremises(portMap, distinct, clustered, inV, ClusterPortMap.At(V, σ, p, q, u)),
			"the cluster with its leaving darts fixed is a port map",
			"its names are distinct",
			"it is connected")
		positive := a.Have(
			"2^w is positive",
			"0 < 2 ^ w",
			ByArith(nat_arith.PowTwoNonzero.At(w)))
		same := a.Have(
			"both records carry the cluster's one tree labeling",
			"«cluster labels»(z) = «cluster labels»(y)",
			By(
				frame[0],
				positive,
				GroupPremises(portMap, passesY, ClusterTreeChecks.At(V, σ, p, q, y, Q, w, u)),
				GroupPremises(portMap, passesZ, ClusterTreeChecks.At(V, σ, p, q, z, Q, w, u)),
				port_tree_label.TreeLabelsUnique.At(
					a.TermAs[Set[Nat]]("«C»"),
					a.TermAs[Fun[Prod[Nat, Nat], Prod[Nat, Nat]]]("port_internal(«C», σ)"),
					p,
					a.TermAs[Nat]("2 ^ (5 * w)"),
					a.TermAs[Nat]("2 ^ w"),
					a.TermAs[Fun[Nat, Nat]]("«cluster labels»(z)"),
					a.TermAs[Fun[Nat, Nat]]("«cluster labels»(y)"))))
		a.Show(
			"read the labelings at x, a vertex of the cluster",
			By(inside, same))
	}),
})}

// ClusterSumsAgree — two families of records that pass the round test on a
// cluster agree on a field that each sums along the cluster's tree with the
// same weights. Both carry the cluster's one tree labeling (ClusterLabelsAgree)
// on the cluster map, a connected port map with distinct names
// (ClusterPortMap); both fields are sums along that tree (ClusterSumsRead), and
// such sums are unique (TreeSumsUnique).
var ClusterSumsAgree = clusterSumsAgreeThm{family.Add(registry.ProofEntry{
	Name: "ClusterSumsAgree",
	Key:  "prop_81c52cb28926c76f",
	Build: family.Theorem(Statement{
		Binders: "∀V:set(num). " +
			"∀σ:(prod(num, num) → prod(num, num)). " +
			"∀p q y z c:(num → num). " +
			"∀Q w u j x:num.",
		Hypotheses: []string{
			"port_map_on(V, σ)",
			"injective_on(V, p)",
			"port_clusters(V, σ, q)",
			"u ∈ V",
			"∀v:num. v ∈ «C» ⇒ «round check»(q, y, v)",
			"∀v:num. v ∈ «C» ⇒ «round check»(q, z, v)",
			"∀v:num. v ∈ «C» ⇒ «tree sum»(y, v)",
			"∀v:num. v ∈ «C» ⇒ «tree sum»(z, v)",
			"x ∈ «C»",
		},
		Conclusion: "«entry»(z(x), j) = «entry»(y(x), j)",
		Abbrev: Abbrev{
			{Name: "tree sum", Text: "λy:(num → num). λv:num. " +
				"    «entry»(y(v), j) = " +
				"    c(v) + " +
				"    sum({i:num | i < 4}, " +
				"        λi:num. COND(«round child»(y, v, i), «entry»(«port labels»(y, v, i), j), 0))"},
			{Name: "cluster child", Text: "λy:(num → num). λv i:num. " +
				"    p(fst(«cluster map»((v, i)))) ≠ p(v) ∧ " +
				"    rem(div(div(«cluster labels»(y, fst(«cluster map»((v, i)))), 2 ^ w), 2 ^ w), 2 ^ w) = " +
				"    rem(div(div(«cluster labels»(y, v), 2 ^ w), 2 ^ w), 2 ^ w) + 1 ∧ " +
				"    rem(div(div(div(«cluster labels»(y, fst(«cluster map»((v, i)))), 2 ^ w), 2 ^ w), 2 ^ w), " +
				"        2 ^ w) = " +
				"    snd(«cluster map»((v, i)))"},
		},
	}, func(
		a *Argument,
		V *Expr[Set[Nat]],
		σ *Arrow[Prod[Nat, Nat], Prod[Nat, Nat]],
		p, q, y, z, c *Arrow[Nat, Nat],
		Q, w, u, j, x *Expr[Nat],
		portMap, distinct, clustered, inV, passesY, passesZ, sumsY, sumsZ, inside Fact,
	) {
		cluster := a.TermAs[Set[Nat]]("«C»")
		clusterMap := a.TermAs[Fun[Prod[Nat, Nat], Prod[Nat, Nat]]]("«cluster map»")
		labelsY := a.TermAs[Fun[Nat, Nat]]("«cluster labels»(y)")
		base := a.TermAs[Nat]("2 ^ w")
		frame := a.Conjuncts(
			GroupPremises(portMap, distinct, clustered, inV, ClusterPortMap.At(V, σ, p, q, u)),
			"the cluster with its leaving darts fixed is a port map",
			"its names are distinct",
			"it is connected")
		positive := a.Have(
			"2^w is positive",
			"0 < 2 ^ w",
			ByArith(nat_arith.PowTwoNonzero.At(w)))
		pointwise := a.Have(
			"both records carry the cluster's one tree labeling",
			"∀v:num. «cluster labels»(z, v) = «cluster labels»(y, v)",
			Derive(func(b *Argument) {
				v := b.FixAs[Nat]("v")
				b.Cases(b.TermAs[Bool]("v ∈ «C»"))
				b.When(
					"on the cluster the tree labels agree",
					func(c *Argument, member Fact) {
						c.Show(
							"both records pass there",
							By(
								portMap,
								distinct,
								clustered,
								inV,
								passesY,
								passesZ,
								member,
								ClusterLabelsAgree.At(V, σ, p, q, y, z, Q, w, u, v)))
					})
				b.Otherwise(
					"off the cluster both labelings vanish",
					func(c *Argument, outside Fact) {
						c.Show(
							"both are 0",
							By(outside))
					})
			}))
		along := a.Have(
			"field j of records whose field j sums along the round's tree sums along the cluster's own tree",
			Statement{
				Binders:    "∀t:(num → num).",
				Hypotheses: []string{"∀v:num. v ∈ «C» ⇒ «tree sum»(t, v)"},
				Conclusion: "∀v:num. " +
					"    v ∈ «C» ⇒ " +
					"    «entry»(t(v), j) = " +
					"    c(v) + " +
					"    sum({i:num | i < 4}, " +
					"        λi:num. COND(«cluster child»(t, v, i), «entry»(t(fst(«cluster map»((v, i)))), j), 0))",
			},
			Derive(func(b *Argument) {
				t := b.FixAs[Fun[Nat, Nat]]("t")
				sums := b.Assume()
				b.Show(
					"read on the cluster's own ports",
					By(portMap, sums, At(ClusterSumsRead, V, σ, p, q, t, c, w, u, j)))
			}))
		alongZOnY := a.Simplified(GroupPremises(sumsZ, along.At(z)), Fwd(pointwise))
		a.Show(
			"sums along one tree with one weight are unique",
			By(
				frame[0],
				positive,
				sumsY,
				along.At(y),
				alongZOnY,
				inside,
				port_tree_label.TreeSumsUnique.At(
					cluster,
					clusterMap,
					p,
					labelsY,
					c,
					a.TermAs[Fun[Nat, Nat]]("λv:num. «entry»(z(v), j)"),
					a.TermAs[Fun[Nat, Nat]]("λv:num. «entry»(y(v), j)"),
					base,
					x)))
	}),
})}

// RecordsAgree — two families of records that pass the round test everywhere
// and hold the merged keys of one map agree on every field at every vertex.
// The tree label is the cluster's one labeling (ClusterLabelsAgree), field 5 a
// sum along its tree (ClusterSumsAgree), fields 6 and 7 the leaving darts and
// the load (ClusterLeavingCounts, RecordLoad), field 8 the map at the key, and
// the slots agree field by field (SlotsAgree).
var RecordsAgree = recordsAgreeThm{family.Add(registry.ProofEntry{
	Name: "RecordsAgree",
	Key:  "prop_9f2369f80610159d",
	Build: family.Theorem(Statement{
		Binders: "∀V:set(num). " +
			"∀σ:(prod(num, num) → prod(num, num)). " +
			"∀p q y z f:(num → num). " +
			"∀Q w u j:num.",
		Hypotheses: []string{
			"port_map_on(V, σ)",
			"injective_on(V, p)",
			"port_clusters(V, σ, q)",
			"∀v:num. v ∈ V ⇒ «round check»(q, y, v)",
			"∀v:num. v ∈ V ⇒ «round check»(q, z, v)",
			"∀v:num. v ∈ V ⇒ «entry»(y(v), 8) = f(q(v))",
			"∀v:num. v ∈ V ⇒ «entry»(z(v), 8) = f(q(v))",
			"u ∈ V",
			"j < 7177",
		},
		Conclusion: "«entry»(z(u), j) = «entry»(y(u), j)",
	}, func(
		a *Argument,
		V *Expr[Set[Nat]],
		σ *Arrow[Prod[Nat, Nat], Prod[Nat, Nat]],
		p, q, y, z, f *Arrow[Nat, Nat],
		Q, w, u, j *Expr[Nat],
		portMap, distinct, clustered, passesY, passesZ, mergedY, mergedZ, inV, bounded Fact,
	) {
		inC := a.Have(
			"u lies in its own cluster",
			"u ∈ «C»",
			By(inV))
		clusterY := a.Have(
			"y passes on the cluster of u",
			"∀v:num. v ∈ «C» ⇒ «round check»(q, y, v)",
			By(passesY))
		clusterZ := a.Have(
			"z passes on the cluster of u",
			"∀v:num. v ∈ «C» ⇒ «round check»(q, z, v)",
			By(passesZ))
		label := a.Have(
			"both carry the cluster's one tree label",
			"rem(z(u), 2 ^ (5 * w)) = rem(y(u), 2 ^ (5 * w))",
			By(
				portMap,
				distinct,
				clustered,
				inV,
				clusterY,
				clusterZ,
				inC,
				ClusterLabelsAgree.At(V, σ, p, q, y, z, Q, w, u, u)))
		residue := a.Have(
			"the tree label is the residue below 2^(5w)",
			"rem(z(u), 2 ^ (w * 5)) = rem(y(u), 2 ^ (w * 5))",
			ByArith(label))
		low := a.Have(
			"so the lowest five fields agree",
			"∀k:num. k < 5 ⇒ «entry»(z(u), k) = «entry»(y(u), k)",
			Derive(func(b *Argument) {
				k := b.FixAs[Nat]("k")
				small := b.Assume()
				b.Show(
					"a field below 5 is a field of the residue",
					By(
						small,
						residue,
						nat_arith.PowPow.At(b.TermAs[Nat]("2"), w, b.TermAs[Nat]("5")),
						nat_div_mod.DigitMod.At(b.TermAs[Nat]("2 ^ w"), b.TermAs[Nat]("5"), z.Apply(u), k),
						nat_div_mod.DigitMod.At(b.TermAs[Nat]("2 ^ w"), b.TermAs[Nat]("5"), y.Apply(u), k)))
			}))
		sums := a.Have(
			"field 5 of records that pass on the cluster adds the leaving ports along the tree",
			Statement{
				Binders:    "∀t:(num → num).",
				Hypotheses: []string{"∀v:num. v ∈ «C» ⇒ «round check»(q, t, v)"},
				Conclusion: "∀v:num. " +
					"    v ∈ «C» ⇒ " +
					"    «entry»(t(v), 5) = " +
					"    sum({i:num | i < 4}, λi:num. COND(«port labels»(q, v, i) ≠ q(v), 1, 0)) + " +
					"    sum({i:num | i < 4}, " +
					"        λi:num. COND(«round child»(t, v, i), «entry»(«port labels»(t, v, i), 5), 0))",
			},
			Derive(func(b *Argument) {
				b.FixAs[Fun[Nat, Nat]]("t")
				passes := b.Assume()
				v := b.FixAs[Nat]("v")
				inside := b.Assume()
				b.Show(
					"read the round test at v",
					By(b.Unfolded(GroupPremises(inside, passes.At(v)), PortRoundTestDef)))
			}))
		five := a.Have(
			"field 5 agrees, a sum along the one tree with one weight",
			"«entry»(z(u), 5) = «entry»(y(u), 5)",
			By(
				portMap,
				distinct,
				clustered,
				inV,
				clusterY,
				clusterZ,
				sums.At(y),
				sums.At(z),
				inC,
				ClusterSumsAgree.At(
					V,
					σ,
					p,
					q,
					y,
					z,
					a.TermAs[Fun[Nat, Nat]](
						"λv:num. sum({i:num | i < 4}, λi:num. COND(«port labels»(q, v, i) ≠ q(v), 1, 0))"),
					Q,
					w,
					u,
					a.TermAs[Nat]("5"),
					u)))
		leaving := a.Have(
			"field 6 counts the leaving darts in both",
			"«entry»(y(u), 6) = card(«leaving»(q(u))) ∧ «entry»(z(u), 6) = card(«leaving»(q(u)))",
			By(
				portMap,
				distinct,
				clustered,
				inV,
				clusterY,
				clusterZ,
				inC,
				ClusterLeavingCounts.At(V, σ, p, q, y, Q, w, u),
				ClusterLeavingCounts.At(V, σ, p, q, z, Q, w, u)))
		load := a.Have(
			"field 7 is the load in both",
			"«entry»(y(u), 7) = port_load(V, σ, q, Q, q(u)) ∧ «entry»(z(u), 7) = port_load(V, σ, q, Q, q(u))",
			By(
				portMap,
				distinct,
				clustered,
				inV,
				clusterY,
				clusterZ,
				RecordLoad.At(V, σ, p, q, y, Q, w, u),
				RecordLoad.At(V, σ, p, q, z, Q, w, u)))
		slots := a.Have(
			"every slot agrees",
			Statement{
				Binders:    "∀s:num.",
				Hypotheses: []string{"s < 1024"},
				Conclusion: "«entry»(z(u), 9 + 7 * s) = «entry»(y(u), 9 + 7 * s) ∧ " +
					"«entry»(z(u), 10 + 7 * s) = «entry»(y(u), 10 + 7 * s) ∧ " +
					"«entry»(z(u), 11 + 7 * s) = «entry»(y(u), 11 + 7 * s) ∧ " +
					"«entry»(z(u), 12 + 7 * s) = «entry»(y(u), 12 + 7 * s) ∧ " +
					"«entry»(z(u), 13 + 7 * s) = «entry»(y(u), 13 + 7 * s) ∧ " +
					"«entry»(z(u), 14 + 7 * s) = «entry»(y(u), 14 + 7 * s) ∧ " +
					"«entry»(z(u), 15 + 7 * s) = «entry»(y(u), 15 + 7 * s)",
			},
			Derive(func(b *Argument) {
				s := b.FixAs[Nat]("s")
				slot := b.Assume()
				b.Show(
					"slot s agrees field by field",
					By(
						portMap,
						distinct,
						clustered,
						passesY,
						passesZ,
						mergedY,
						mergedZ,
						inV,
						slot,
						SlotsAgree.At(V, σ, p, q, y, z, f, Q, w, u, s)))
			}))
		a.Cases(a.TermAs[Bool]("j < 9"))
		a.When(
			"a head field",
			func(c *Argument, head Fact) {
				which := c.Have(
					"it is a tree field or one of fields 5 to 8",
					"j < 5 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8",
					ByArith(head))
				c.Show(
					"each agrees",
					By(which, low, inC, five, leaving, load, mergedY.At(u), mergedZ.At(u), inV))
			})
		a.Otherwise(
			"a slot field",
			func(c *Argument, tail Fact) {
				division := c.Have(
					"divide j − 9 by 7",
					"j - 9 = div(j - 9, 7) * 7 + rem(j - 9, 7) ∧ rem(j - 9, 7) < 7",
					By(nat_div_mod.Division.At(c.TermAs[Nat]("j - 9"), c.TermAs[Nat]("7"))))
				s, field := c.ObtainAs[Nat](
					"j is a field of slot s",
					"∃s:num. "+
						"    s < 1024 ∧ "+
						"    (j = 9 + 7 * s ∨ "+
						"        j = 10 + 7 * s ∨ "+
						"        j = 11 + 7 * s ∨ "+
						"        j = 12 + 7 * s ∨ "+
						"        j = 13 + 7 * s ∨ "+
						"        j = 14 + 7 * s ∨ "+
						"        j = 15 + 7 * s)",
					Derive(func(d *Argument) {
						d.Take(d.TermAs[Nat]("div(j - 9, 7)"))
						d.Show(
							"the quotient is below 1024 and the remainder picks the field",
							ByArith(bounded, tail, division))
					}))
				c.Show(
					"the slot agrees field by field",
					By(field, slots.At(s)))
			})
	}),
})}
