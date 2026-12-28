package port_surgery

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/port_map"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// PortTotalInsert — adding a vertex u to a finite set V of vertices adds the area of the four ports
// of u to the total: the total splits over {u} and V (PortTotalUnion), and over {u} it is the area
// at u.
var PortTotalInsert = portTotalInsertThm{family.Add(registry.ProofEntry{
	Name: "PortTotalInsert",
	Key:  "prop_26eb5511c3c58616",
	Build: family.Theorem(Statement{
		Binders: "∀V:set(num). ∀u:num. ∀x y:(prod(num, num) → real).",
		Hypotheses: []string{
			"finite(V)",
			"u ∉ V",
		},
		Conclusion: "port_total({u} ∪ V, x, y) = " +
			"port_area(4, λi:num. x((u, i)), λi:num. y((u, i))) + port_total(V, x, y)",
	}, func(
		a *Argument,
		V *Expr[Set[Nat]],
		u *Expr[Nat],
		x, y *Arrow[portDart, Real],
		finite, fresh Fact,
	) {
		vertex := a.TermAs[Set[Nat]]("{u}")
		apart := a.Have(
			"u is apart from V",
			"disjoint({u}, V)",
			BySets(fresh))
		split := a.Have(
			"the total splits into its part at u and its part on V",
			"port_total({u} ∪ V, x, y) = port_total({u}, x, y) + port_total(V, x, y)",
			By(finite, apart, finite_set.FiniteSing.At(u), port_map.PortTotalUnion.At(vertex, V, x, y)))
		a.Show(
			"at u the total is the area of its four ports",
			ByArith(
				split,
				port_map.PortTotalDef.At(vertex, x, y),
				finite_set.FiniteRules,
				set_basic.NotInEmpty.At(u),
				real_sum.Clauses))
	}),
})}
