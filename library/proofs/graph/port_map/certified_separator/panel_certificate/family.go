package panel_certificate

import (
	_ "embed"

	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/certified_separator/port_tree_label"
	"github.com/euc-ai/xugo/library/registry"
)

//go:embed panel_certificate.cnf.pb
var familyCNF []byte

// portDart is a port of the map: a vertex paired with one of its port indices.
type portDart = Prod[Nat, Nat]

// family is the chapter's handle. It reads the fields of a tree label under port_tree_label's
// table and names the terms of the panel check, of the first terminal and of a stack of two tests,
// each written over the binders the chapter's statements bind.
var family = registry.NewFamily(
	"graph/port_map/certified_separator/panel_certificate", familyCNF).WithOuterAbbrev(
	port_tree_label.ChapterAbbrev).WithAbbrev(Abbrev{
	// A vertex is named by its panel label («label»), whose digit at port j sums the indices plus
	// one of the terminals at that dart («at»). The panel check: a label x packs the tree label below L, four dart fields below W and
	// the panel total above them; a dart field packs a kind bit, a tag below Γ and a height.
	// A vertex named a passes the run test at port j when its dart fields follow the corner run
	// to the dart behind it, the chain test when the dart after a terminal names the next
	// terminal, the sum test when its total adds its weight to the totals of the vertices one
	// level down, and the root test when the root's total is the Euler count. Labels K, G, H on the
	// darts meet the run conditions of the boundary digits β and the dart codes c at one dart
	// («meets») or at every dart («run labels»).
	{Name: "at", Text: "λv j:num. nat_sum({i:num | i < n ∧ b(i) = (v, j)}, λi:num. i + 1)"},
	{Name: "label", Text: "panel_label(M, n, b, p)"},
	{Name: "digit", Text: "λa j:num. nat_digit(n + 1, div(a, M), j)"},
	{Name: "field", Text: "λx j:num. nat_digit(W, div(x, L), j)"},
	{Name: "kind", Text: "λx j:num. rem(«field»(x, j), 2)"},
	{Name: "tag", Text: "λx j:num. rem(div(«field»(x, j), 2), Γ)"},
	{Name: "height", Text: "λx j:num. div(div(«field»(x, j), 2), Γ)"},
	{Name: "panel total", Text: "λx:num. div(div(x, L), W ^ 4)"},
	{Name: "run", Text: "λa x y j k:num. " +
		"    («digit»(a, j) = 0 ⇒ " +
		"        «kind»(x, j) = «kind»(y, rem(k + 1, 4)) ∧ " +
		"        «tag»(x, j) = «tag»(y, rem(k + 1, 4)) ∧ " +
		"        («height»(x, j) = 0 ⇒ «kind»(x, j) = 0 ∧ «tag»(x, j) = 4 * a + j) ∧ " +
		"        («height»(x, j) ≠ 0 ⇒ «height»(x, j) = «height»(y, rem(k + 1, 4)) + 1) ∧ " +
		"        («kind»(x, j) = 0 ⇒ «tag»(x, j) ≤ 4 * a + j)) ∧ " +
		"    («digit»(a, j) ≠ 0 ⇒ " +
		"        «kind»(x, j) = 1 ∧ «tag»(x, j) + 1 = «digit»(a, j) ∧ «height»(x, j) = 0)"},
	{Name: "chain", Text: "λa x j:num. " +
		"    «digit»(a, j) ≠ 0 ⇒ " +
		"    «kind»(x, rem(j + 1, 4)) = 1 ∧ «tag»(x, rem(j + 1, 4)) = rem(«digit»(a, j), n)"},
	{Name: "mark", Text: "λa x:num. λP Q:(num → num). λj:num. " +
		"    2 * COND(«height»(x, j) = 0, 1, 0) + COND(Q(j) = a ∧ P(j) = j, 1, 0)"},
	{Name: "weight", Text: "λa x:num. λP Q:(num → num). " +
		"    2 + nat_sum({j:num | j < 4}, «mark»(a, x, P, Q))"},
	{Name: "down", Text: "λa x:num. λP Q Z:(num → num). λi:num. " +
		"    Q(i) ≠ a ∧ «depth»(rem(Z(i), L)) = «depth»(rem(x, L)) + 1 ∧ «port»(rem(Z(i), L)) = P(i)"},
	{Name: "child", Text: "λa x:num. λP Q Z:(num → num). λi:num. " +
		"    COND(«down»(a, x, P, Q, Z, i), «panel total»(Z(i)), 0)"},
	{Name: "rest", Text: "λa x:num. λP Q Z:(num → num). " +
		"    (∀j:num. j < 4 ⇒ «run»(a, x, Z(j), j, P(j)) ∧ «chain»(a, x, j)) ∧ " +
		"    «panel total»(x) = " +
		"    «weight»(a, x, P, Q) + nat_sum({i:num | i < 4}, «child»(a, x, P, Q, Z)) ∧ " +
		"    («depth»(rem(x, L)) = 0 ⇒ «panel total»(x) = 4 * rem(rem(x, L), B) + 2 * (n + 1))"},
	{Name: "check", Text: "λa x:num. λP Q Z:(num → num). " +
		"    port_tree_test(B, a, rem(x, L), P, Q, λi:num. rem(Z(i), L)) ∧ «rest»(a, x, P, Q, Z)"},
	{Name: "code", Text: "λd:prod(num, num). 4 * «label»(fst(d)) + snd(d)"},
	{Name: "terminal", Text: "λd:prod(num, num). «digit»(«label»(fst(d)), snd(d))"},
	{Name: "kinds", Text: "λd:prod(num, num). «kind»(z(fst(d)), snd(d))"},
	{Name: "tags", Text: "λd:prod(num, num). «tag»(z(fst(d)), snd(d))"},
	{Name: "heights", Text: "λd:prod(num, num). «height»(z(fst(d)), snd(d))"},
	{Name: "meets", Text: "λβ c K G H:(prod(num, num) → num). λd:prod(num, num). " +
		"    (d ∉ port_boundary(n, b) ⇒ " +
		"        K(d) = K(port_rot(σ(d))) ∧ " +
		"        G(d) = G(port_rot(σ(d))) ∧ " +
		"        (H(d) = 0 ⇒ K(d) = 0 ∧ G(d) = c(d)) ∧ " +
		"        (H(d) ≠ 0 ⇒ H(d) = H(port_rot(σ(d))) + 1) ∧ " +
		"        (K(d) = 0 ⇒ G(d) ≤ c(d))) ∧ " +
		"    (d ∈ port_boundary(n, b) ⇒ K(d) = 1 ∧ G(d) + 1 = β(d) ∧ H(d) = 0)"},
	{Name: "run labels", Text: "λβ c K G H:(prod(num, num) → num). ∀x:prod(num, num). " +
		"    x ∈ port_darts(V) ⇒ «meets»(β, c, K, G, H, x)"},
	{Name: "next", Text: "λx:prod(num, num). port_rot(σ(x))"},
	// The end of the walk from d by «next»: the first terminal it meets, or, on a walk that meets
	// none, its dart of least code.
	{Name: "walk end", Text: "λd e:prod(num, num). " +
		"    (∃k:num. " +
		"        function_iterate(«next», k, d) = e ∧ " +
		"        e ∈ port_boundary(n, b) ∧ " +
		"        (∀m:num. m < k ⇒ function_iterate(«next», m, d) ∉ port_boundary(n, b))) ∨ " +
		"    ((∀m:num. function_iterate(«next», m, d) ∉ port_boundary(n, b)) ∧ " +
		"        (∃k:num. function_iterate(«next», k, d) = e) ∧ " +
		"        (∀m:num. c(e) ≤ c(function_iterate(«next», m, d))))"},
	// A vertex holds the first terminal when one of its four digits is 1, the test the rooted test
	// (port_rooted_test) asks of a vertex of depth 0.
	{Name: "first", Text: "λa:num. " +
		"    1 = «digit»(a, 0) ∨ 1 = «digit»(a, 1) ∨ 1 = «digit»(a, 2) ∨ 1 = «digit»(a, 3)"},
	// Two tests stacked in one label: s reads the quotient by C, and t the residue mod C under
	// the input f computes from the input and the quotient, at the vertex and behind its ports.
	{Name: "stacked", Text: "λa x:num. λP Q Z:(num → num). " +
		"    t(f(a, div(x, C)), rem(x, C), P, λi:num. f(Q(i), div(Z(i), C)), λi:num. rem(Z(i), C)) ∧ " +
		"    s(a, div(x, C), P, Q, λi:num. div(Z(i), C))"},
})

// ChapterAbbrev is the chapter's table for the chapters that read under it.
var ChapterAbbrev = family.ChapterAbbrev()
