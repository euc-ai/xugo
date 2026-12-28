package quantile_separator

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/registry"
)

// PortRoundTestDef — the radius-one test of one quantile round. A vertex named a
// in the cluster of key κ reads its record x and, behind its four ports, the
// reverse ports P, the names N, the keys K and the records X. A record is 7177
// fields of w bits (field j is «entry»(x, j)): a tree label of the cluster
// (fields 0–4, the cluster's ports read as closed, port_tree_test in base 2^w);
// the number of darts leaving the subtree and the cluster (5, 6); the cluster's
// load and its merged key (7, 8); and 1024 slots, slot s at 9 + 7s holding the
// key k_s behind the dart of rank ⌊s·D/1024⌋ among the D leaving darts ordered
// by key, the darts below k_s and at k_s in the subtree and in the cluster, and
// the load and merged key of the cluster k_s. Sums are checked along the tree,
// totals at the root, cluster constants across the cluster's edges, the slot's
// load and merged key on every dart to it; the merged key is the least slot key
// whose slot is a candidate («cand»: some dart leaves, the slot key is its own
// merged key, its load exceeds κ's or equals it with a smaller key, and κ's load
// is below 1024·Q times the darts to it), else κ.
var PortRoundTestDef = portRoundTestDefThm{family.Define(registry.DefEntry{
	Name:  "PortRoundTestDef",
	Key:   "prop_7e19c466776a71cb",
	Deps:  []registry.EntryLike{},
	Const: "port_round_test",
	Type: "num → " +
		"num → " +
		"num → " +
		"num → " +
		"num → " +
		"(num → num) → " +
		"(num → num) → " +
		"(num → num) → " +
		"(num → num) → " +
		"bool",
	Equations: []string{
		"∀Q w a κ x:num. ∀P N K X:(num → num). " +
			"    port_round_test(Q, w, a, κ, x, P, N, K, X) ⇔ " +
			"    port_tree_test(2 ^ w, " +
			"        a, " +
			"        rem(x, 2 ^ (5 * w)), " +
			"        P, " +
			"        λi:num. COND(K(i) = κ, N(i), a), " +
			"        λi:num. rem(X(i), 2 ^ (5 * w))) ∧ " +
			"    «sums»(5, «count»(λi:num. K(i) ≠ κ)) ∧ " +
			"    «const»(6) ∧ " +
			"    «at root»(5, 6) ∧ " +
			"    «const»(7) ∧ " +
			"    «entry»(x, 7) = «entry»(x, 0) + Q * «entry»(x, 6) ∧ " +
			"    «const»(8) ∧ " +
			"    (∀s:num. s < 1024 ⇒ «slot»(s)) ∧ " +
			"    ((∃s:num. s < 1024 ∧ «cand»(s)) ⇒ " +
			"        (∃s:num. s < 1024 ∧ «cand»(s) ∧ «entry»(x, 8) = «entry»(x, 9 + 7 * s)) ∧ " +
			"        (∀s:num. s < 1024 ∧ «cand»(s) ⇒ «entry»(x, 8) ≤ «entry»(x, 9 + 7 * s))) ∧ " +
			"    (¬(∃s:num. s < 1024 ∧ «cand»(s)) ⇒ «entry»(x, 8) = κ)",
	},
	Abbrev: Abbrev{
		{Name: "edge", Text: "λi:num. K(i) = κ ∧ N(i) ≠ a"},
		{Name: "count", Text: "λc:(num → bool). sum({i:num | i < 4}, λi:num. COND(c(i), 1, 0))"},
		{Name: "sums", Text: "λj c:num. " +
			"    «entry»(x, j) = " +
			"    c + " +
			"    sum({i:num | i < 4}, " +
			"        λi:num. " +
			"            COND(«edge»(i) ∧ «entry»(X(i), 2) = «entry»(x, 2) + 1 ∧ «entry»(X(i), 3) = P(i), " +
			"                «entry»(X(i), j), " +
			"                0))"},
		{Name: "const", Text: "λj:num. ∀i:num. i < 4 ∧ «edge»(i) ⇒ «entry»(X(i), j) = «entry»(x, j)"},
		{Name: "at root", Text: "λj l:num. «entry»(x, 2) = 0 ⇒ «entry»(x, l) = «entry»(x, j)"},
		{Name: "D", Text: "«entry»(x, 6)"},
		{Name: "slot", Text: "λs:num. " +
			"    «const»(9 + 7 * s) ∧ " +
			"    «const»(11 + 7 * s) ∧ " +
			"    «const»(13 + 7 * s) ∧ " +
			"    «const»(14 + 7 * s) ∧ " +
			"    «const»(15 + 7 * s) ∧ " +
			"    «sums»(10 + 7 * s, «count»(λi:num. K(i) ≠ κ ∧ K(i) < «entry»(x, 9 + 7 * s))) ∧ " +
			"    «at root»(10 + 7 * s, 11 + 7 * s) ∧ " +
			"    «sums»(12 + 7 * s, «count»(λi:num. K(i) ≠ κ ∧ K(i) = «entry»(x, 9 + 7 * s))) ∧ " +
			"    «at root»(12 + 7 * s, 13 + 7 * s) ∧ " +
			"    (0 < «D» ⇒ " +
			"        1024 * «entry»(x, 11 + 7 * s) ≤ s * «D» ∧ " +
			"        s * «D» < 1024 * («entry»(x, 11 + 7 * s) + «entry»(x, 13 + 7 * s))) ∧ " +
			"    («D» = 0 ⇒ " +
			"        «entry»(x, 9 + 7 * s) = 0 ∧ «entry»(x, 14 + 7 * s) = 0 ∧ «entry»(x, 15 + 7 * s) = 0) ∧ " +
			"    (∀i:num. " +
			"        i < 4 ∧ K(i) ≠ κ ∧ K(i) = «entry»(x, 9 + 7 * s) ⇒ " +
			"        «entry»(X(i), 7) = «entry»(x, 14 + 7 * s) ∧ «entry»(X(i), 8) = «entry»(x, 15 + 7 * s))"},
		{Name: "cand", Text: "λs:num. " +
			"    0 < «D» ∧ " +
			"    «entry»(x, 15 + 7 * s) = «entry»(x, 9 + 7 * s) ∧ " +
			"    («entry»(x, 7) < «entry»(x, 14 + 7 * s) ∨ " +
			"        («entry»(x, 7) = «entry»(x, 14 + 7 * s) ∧ «entry»(x, 9 + 7 * s) < κ)) ∧ " +
			"    «entry»(x, 7) < 1024 * Q * «entry»(x, 13 + 7 * s)"},
	},
	Reading: "One merge round of quantile records: a record of 7177 fields of w bits per " +
		"vertex certifies its cluster's tree, its leaving darts, its load, 1024 quantile slots " +
		"of the keys behind those darts and the merged key the least candidate among them gives.",
})}

// PortRoundsTestDef — n quantile rounds side by side. A label holds n records of
// 7177·w bits, record k from bit 7177·w·k; record k is checked by
// port_round_test at the key record k − 1 gives as merged (the vertex's name
// for k = 0), and so is every vertex behind a port, by its own label and name.
var PortRoundsTestDef = portRoundsTestDefThm{family.Define(registry.DefEntry{
	Name:  "PortRoundsTestDef",
	Key:   "prop_148ab7c346c9567e",
	Deps:  []registry.EntryLike{PortRoundTestDef},
	Const: "port_rounds_test",
	Type:  "num → num → num → num → num → (num → num) → (num → num) → (num → num) → bool",
	Equations: []string{
		"∀Q w n a x:num. ∀P N Z:(num → num). " +
			"    port_rounds_test(Q, w, n, a, x, P, N, Z) ⇔ " +
			"    ∀k:num. " +
			"        k < n ⇒ " +
			"        port_round_test(Q, " +
			"            w, " +
			"            a, " +
			"            «old»(a, x, k), " +
			"            «record»(x, k), " +
			"            P, " +
			"            N, " +
			"            λi:num. «old»(N(i), Z(i), k), " +
			"            λi:num. «record»(Z(i), k))",
	},
	Reading: "n quantile rounds: each record is checked as a round at " +
		"the key the record before it merged to, starting from the vertex names.",
})}

// PortRoundsKeyDef — the key a label of n quantile rounds gives: the merged key,
// field 8, of its last record.
var PortRoundsKeyDef = portRoundsKeyDefThm{family.Define(registry.DefEntry{
	Name:  "PortRoundsKeyDef",
	Key:   "prop_e70035bedc8ec0e1",
	Deps:  []registry.EntryLike{},
	Const: "port_rounds_key",
	Type:  "num → num → num → num",
	Equations: []string{
		"∀w n x:num. port_rounds_key(w, n, x) = «entry»(«record»(x, n - 1), 8)",
	},
})}
