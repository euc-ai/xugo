package port_surgery

import (
	"github.com/euc-ai/xugo/library/registry"
)

// PortHangDef — the port map σ with a pendant vertex N + i hung at each stub b(i): the stub and
// port 1 of its pendant are sewn to each other, the other ports of the pendants are open, and σ
// stands elsewhere.
var PortHangDef = portHangDefThm{family.Define(registry.DefEntry{
	Name:  "PortHangDef",
	Key:   "prop_a3a8c7d8d9451d9f",
	Deps:  []registry.EntryLike{},
	Const: "port_hang",
	Type: "(prod(num, num) → prod(num, num)) → " +
		"num → " +
		"num → " +
		"(num → prod(num, num)) → " +
		"prod(num, num) → " +
		"prod(num, num)",
	Equations: []string{
		"∀σ:(prod(num, num) → prod(num, num)). ∀s N:num. ∀b:(num → prod(num, num)). ∀d:prod(num, num). " +
			"    port_hang(σ, s, N, b, d) = " +
			"    COND(d ∈ port_boundary(s, b), " +
			"        (N + (εi:num. i < s ∧ b(i) = d), 1), " +
			"        COND(N ≤ fst(d) ∧ fst(d) < N + s ∧ snd(d) = 1, " +
			"            b(fst(d) - N), " +
			"            COND(N ≤ fst(d) ∧ fst(d) < N + s, d, σ(d))))",
	},
})}
