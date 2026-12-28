package quantile_separator

import (
	_ "embed"

	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/certified_separator/certified_separator"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/certified_separator/port_tree_label"
	"github.com/euc-ai/xugo/library/registry"
)

//go:embed quantile_separator.cnf.pb
var familyCNF []byte

// family is the chapter's handle. It reads the fields of a tree label under port_tree_label's
// table and the cluster of a key under certified_separator's, and names the terms of a quantile
// round, each written over the binders the chapter's statements bind.
var family = registry.NewFamily(
	"graph/port_map/certified_separator/quantile_separator", familyCNF).WithOuterAbbrev(
	port_tree_label.ChapterAbbrev, certified_separator.ChapterAbbrev).WithAbbrev(Abbrev{
	// A label of quantile rounds is read in base 2^w: «entry» j is its j-th digit. Its records of
	// 7177 entries stand side by side, «record» k the k-th digit in base 2^(7177w), and round k is
	// checked at the key «old» that record k − 1 merged to, its entry 8, or at the name b in round 0.
	{Name: "entry", Text: "λy j:num. nat_digit(2 ^ w, y, j)"},
	{Name: "record", Text: "λy k:num. nat_digit(2 ^ (7177 * w), y, k)"},
	{Name: "old", Text: "λb y k:num. COND(k = 0, b, «entry»(«record»(y, k - 1), 8))"},
	// A quantile round under keys q: «round check»(q, y, u) is the round test of records y at
	// u; the cluster of u has the internal map «cluster map» and the labels «cluster labels»(y)
	// below 2^(5w); a «round edge» joins two vertices of one cluster with distinct names, and a
	// «round child»(y) is one down the tree the records y carry. Of the cluster «members»(κ)
	// of key κ, «leaving»(κ) are the darts that leave it, «ending at»(κ, k) those of them that
	// end at key k and «ending below»(κ, k) those that end below it; «load» is the load of a
	// cluster, and «slot key»(s) the key held at slot s of the record of u.
	{Name: "round check", Text: "λq y:(num → num). λu:num. " +
		"    port_round_test(Q, " +
		"        w, " +
		"        p(u), " +
		"        q(u), " +
		"        y(u), " +
		"        λi:num. COND(i < 4, snd(σ((u, i))), 0), " +
		"        λi:num. COND(i < 4, p(fst(σ((u, i)))), 0), " +
		"        λi:num. COND(i < 4, q(fst(σ((u, i)))), 0), " +
		"        λi:num. COND(i < 4, y(fst(σ((u, i)))), 0))"},
	{Name: "cluster map", Text: "port_internal(«C», σ)"},
	{Name: "cluster labels", Text: "λy:(num → num). λv:num. COND(v ∈ «C», rem(y(v), 2 ^ (5 * w)), 0)"},
	{Name: "round edge", Text: "λv i:num. " +
		"    «port labels»(q, v, i) = q(v) ∧ «port labels»(p, v, i) ≠ p(v)"},
	{Name: "round child", Text: "λy:(num → num). λv i:num. " +
		"    «round edge»(v, i) ∧ " +
		"    «entry»(«port labels»(y, v, i), 2) = «entry»(y(v), 2) + 1 ∧ " +
		"    «entry»(«port labels»(y, v, i), 3) = COND(i < 4, snd(σ((v, i))), 0)"},
	{Name: "members", Text: "λκ:num. {v:num | v ∈ V ∧ q(v) = κ}"},
	{Name: "leaving", Text: "λκ:num. " +
		"    {d:prod(num, num) | d ∈ port_darts(V) ∧ q(fst(d)) = κ ∧ q(fst(σ(d))) ≠ κ}"},
	{Name: "ending at", Text: "λκ k:num. " +
		"    {d:prod(num, num) | d ∈ port_darts(V) ∧ q(fst(d)) = κ ∧ q(fst(σ(d))) ≠ κ ∧ q(fst(σ(d))) = k}"},
	{Name: "ending below", Text: "λκ k:num. " +
		"    {d:prod(num, num) | d ∈ port_darts(V) ∧ q(fst(d)) = κ ∧ q(fst(σ(d))) ≠ κ ∧ q(fst(σ(d))) < k}"},
	{Name: "load", Text: "port_load(V, σ, q, Q)"},
	{Name: "slot key", Text: "λs:num. «entry»(y(u), 9 + 7 * s)"},
})

// ChapterAbbrev is the chapter's table for the chapters that read under it.
var ChapterAbbrev = family.ChapterAbbrev()
