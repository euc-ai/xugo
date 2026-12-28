package quantile_separator

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/certified_separator/certified_separator"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_div_mod"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/registry"
)

// QuantileSlots — every merge candidate j of the cluster of key κ sits at a
// quantile slot: its darts are more than D/1024 of the D darts leaving the
// cluster, so the block of ranks they take in the order by key holds a rank
// ⌊s·D/1024⌋. Write B for the leaving darts ending below j and m for those
// ending at j, the multiplicity from κ to j (LeavingCounts). The load is the
// size plus Q·D (PortLoadByDarts), so D < 1024m; and B + m ≤ D. With r the
// quotient of 1024B by D, s = r + 1 has 1024B < sD ≤ 1024B + D < 1024(B + m),
// and rD ≤ 1024(D − m) < 1023D keeps r below 1023.
var QuantileSlots = quantileSlotsThm{family.Add(registry.ProofEntry{
	Name: "QuantileSlots",
	Key:  "prop_4246c9a9381e8171",
	Reading: "A heavy neighbour j of a cluster κ takes more than a 1024th of the darts leaving " +
		"κ, so the ranks of its darts in the order by key contain a quantile ⌊s·D/1024⌋ with s < 1024.",
	Build: family.Theorem(Statement{
		Binders: "∀V:set(num). ∀σ:(prod(num, num) → prod(num, num)). ∀q:(num → num). ∀Q κ j:num.",
		Hypotheses: []string{
			"port_map_on(V, σ)",
			"j ≠ κ",
			"port_load(V, σ, q, Q, κ) < 1024 * Q * port_multiplicity(V, σ, q, κ, j)",
		},
		Conclusion: "∃s:num. " +
			"    s < 1024 ∧ " +
			"    1024 * card(«ending below»(κ, j)) ≤ s * card(«leaving»(κ)) ∧ " +
			"    s * card(«leaving»(κ)) < 1024 * (card(«ending below»(κ, j)) + card(«ending at»(κ, j)))",
	}, func(
		a *Argument,
		V *Expr[Set[Nat]],
		σ *Arrow[Prod[Nat, Nat], Prod[Nat, Nat]],
		q *Arrow[Nat, Nat],
		Q, κ, j *Expr[Nat],
		portMap, other, heavy Fact,
	) {
		counts := a.Conjuncts(
			GroupPremises(portMap, LeavingCounts.At(V, σ, q, κ)),
			"none end below 0",
			"ending below k + 1 adds ending at k",
			"no more than all leaving darts",
			"those ending at j ≠ κ are the multiplicity from κ to j",
			"those ending below j, summed key by key",
			"all of them, summed key by key")
		leaving := a.TermAs[Nat]("card(«leaving»(κ))")
		fewer := a.Have(
			"the load is at least Q times the leaving darts, "+
				"so they are fewer than 1024 times those ending at j",
			"card(«leaving»(κ)) < 1024 * card(«ending at»(κ, j))",
			ByArith(
				heavy,
				counts[3].At(j),
				other,
				GroupPremises(portMap, certified_separator.PortLoadByDarts.At(V, σ, q, Q, κ)),
				nat_order.LessThanMulCancel.At(Q, leaving, a.TermAs[Nat]("1024 * card(«ending at»(κ, j))"))))
		apart := a.Have(
			"the darts ending below j and those ending at j are among the leaving darts",
			"card(«ending below»(κ, j)) + card(«ending at»(κ, j)) ≤ card(«leaving»(κ))",
			ByArith(counts[1].At(j), counts[2].At(a.TermAs[Nat]("j + 1"))))
		r, quotient := a.LetAs[Nat]("r", "div(1024 * card(«ending below»(κ, j)), card(«leaving»(κ)))")
		a.Take(a.TermAs[Nat]("r + 1"))
		a.Show(
			"sD exceeds 1024B by at most D < 1024m, and rD ≤ 1024(D − m) < 1023D puts r below 1023",
			ByArith(
				fewer,
				apart,
				quotient,
				nat_div_mod.Division.At(a.TermAs[Nat]("1024 * card(«ending below»(κ, j))"), leaving),
				nat_order.LessThanMulCancel.At(leaving, r, a.TermAs[Nat]("1023"))))
	}),
})}
