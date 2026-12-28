package quantile_separator

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/port_map"
	"github.com/euc-ai/xugo/library/proofs/iterate/nat/nat_sum"
	"github.com/euc-ai/xugo/library/registry"
)

// RoundSumsHold — records whose depth and parent-port fields are those of the
// cluster's tree labels, and whose field j holds subtree totals of a weight W,
// pass the round's sum check of field j at u: the ports that lead one level
// down inside the cluster are the ports the round test reads as children,
// port by port, so the totals behind them are the fields it reads.
var RoundSumsHold = roundSumsHoldThm{family.Add(registry.ProofEntry{
	Name: "RoundSumsHold",
	Key:  "prop_7bb2fddcae9826c6",
	Build: family.Theorem(Statement{
		Binders: "∀V:set(num). " +
			"∀σ:(prod(num, num) → prod(num, num)). " +
			"∀p q y z S W:(num → num). " +
			"∀B w u j:num.",
		Hypotheses: []string{
			"port_map_on(V, σ)",
			"u ∈ V",
			"∀v:num. " +
				"    v ∈ «C» ⇒ " +
				"    «entry»(y(v), 2) = «depth»(z(v)) ∧ «entry»(y(v), 3) = «port»(z(v)) ∧ «entry»(y(v), j) = S(v)",
			"∀v:num. " +
				"    v ∈ «C» ⇒ " +
				"    S(v) = W(v) + sum({i:num | i < 4}, λi:num. COND(«home child»(v, i), S(«far»(v, i)), 0))",
		},
		Conclusion: "«entry»(y(u), j) = " +
			"W(u) + " +
			"sum({i:num | i < 4}, λi:num. COND(«round child»(y, u, i), «entry»(«port labels»(y, u, i), j), 0))",
		Abbrev: Abbrev{
			{Name: "home child", Text: "λv i:num. " +
				"    q(«far»(v, i)) = q(u) ∧ " +
				"    p(«far»(v, i)) ≠ p(v) ∧ " +
				"    «depth»(z(«far»(v, i))) = «depth»(z(v)) + 1 ∧ " +
				"    «port»(z(«far»(v, i))) = snd(σ((v, i)))"},
		},
	}, func(
		a *Argument,
		V *Expr[Set[Nat]],
		σ *Arrow[Prod[Nat, Nat], Prod[Nat, Nat]],
		p, q, y, z, S, W *Arrow[Nat, Nat],
		B, w, u, j *Expr[Nat],
		portMap, vertex, fields, totals Fact,
	) {
		portwise := a.Have(
			"port by port, the round's children are the cluster's",
			Statement{
				Binders:    "∀i:num.",
				Hypotheses: []string{"i ∈ {i:num | i < 4}"},
				Conclusion: "COND(«round child»(y, u, i), «entry»(«port labels»(y, u, i), j), 0) = " +
					"COND(«home child»(u, i), S(«far»(u, i)), 0)",
			},
			Derive(func(b *Argument) {
				i := b.FixAs[Nat]("i")
				port := b.Assume()
				far := b.Have(
					"the far end is a vertex",
					"«far»(u, i) ∈ V",
					BySets(portMap, port, vertex, port_map.PortMapDart.At(V, σ, u, i)))
				b.Cases(b.TermAs[Bool]("q(«far»(u, i)) = q(u)"))
				b.When(
					"a port inside the cluster reads the far vertex's fields",
					func(c *Argument, inside Fact) {
						c.Show(
							"its depth, parent port and field j are its label's and its total",
							By(fields.At(c.TermAs[Nat]("«far»(u, i)")), fields.At(u), inside, port, vertex, far))
					})
				b.Otherwise(
					"a port leaving the cluster is no child",
					func(c *Argument, leaving Fact) {
						c.Show(
							"both terms vanish",
							By(leaving, port))
					})
			}))
		a.Show(
			"field j at u is the total of u",
			By(
				portwise,
				totals.At(u),
				fields.At(u),
				vertex,
				nat_sum.Congruence.At(
					a.TermAs[Set[Nat]]("{i:num | i < 4}"),
					a.TermAs[Fun[Nat, Nat]](
						"λi:num. COND(«round child»(y, u, i), «entry»(«port labels»(y, u, i), j), 0)"),
					a.TermAs[Fun[Nat, Nat]]("λi:num. COND(«home child»(u, i), S(«far»(u, i)), 0)"))))
	}),
})}
