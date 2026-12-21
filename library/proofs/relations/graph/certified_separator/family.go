package certified_separator

import (
	_ "embed"

	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/registry"
)

//go:embed certified_separator.cnf.pb
var familyCNF []byte

// family is the chapter's handle. Its table names the terms the chapter's
// statements share, each written over the binders those statements bind.
var family = registry.NewFamily("relations/graph/certified_separator", familyCNF).WithAbbrev(Abbrev{
	// A tree label packs five fields in base B («packed»): the size below B, then the root, the
	// depth and the port, and the subtree total above them. «far»(u, i) is the vertex behind port
	// i of u; a port leads to a child when the vertex behind it has another name, depth one more,
	// and the matching port as its parent port, read from fields δ, π («good») or from a
	// labeling T («child port»).
	{Name: "root", Text: "λx:num. rem(div(x, B), B)"},
	{Name: "depth", Text: "λx:num. rem(div(div(x, B), B), B)"},
	{Name: "port", Text: "λx:num. rem(div(div(div(x, B), B), B), B)"},
	{Name: "total", Text: "λx:num. div(div(div(div(x, B), B), B), B)"},
	{Name: "packed", Text: "c + B * (ρ + B * (δ + B * (π + B * s)))"},
	{Name: "far", Text: "λu i:num. fst(σ((u, i)))"},
	{
		Name: "good",
		Text: "λu i:num. " +
			"    p(«far»(u, i)) ≠ p(u) ∧ δ(«far»(u, i)) = δ(u) + 1 ∧ π(«far»(u, i)) = snd(σ((u, i)))",
	},
	{Name: "child port", Text: "λu i:num. " +
		"    q(«far»(u, i)) ≠ q(u) ∧ " +
		"    «depth»(T(«far»(u, i))) = «depth»(T(u)) + 1 ∧ " +
		"    «port»(T(«far»(u, i))) = snd(σ((u, i)))"},
	{Name: "children", Text: "λu:num. {v:num | v ∈ C ∧ v ≠ r ∧ f(v) = u}"},
	// The cluster round: the cluster «C» of u under a key q; the small tables of rows, their
	// loads, multiplicities and candidates, read off a label by its code; and the rows,
	// tests and labels of the clusters of an old labeling y under the merge map.
	{Name: "C", Text: "{v:num | v ∈ V ∧ q(v) = q(u)}"},
	{Name: "tables", Text: "{T:set(num → num) | " +
		"    T ≠ ∅ ∧ " +
		"    finite(T) ∧ " +
		"    card(T) ≤ m ∧ " +
		"    (∀x:num → num. " +
		"        x ∈ T ⇒ (∀i:num. i < 17 ⇒ x(i) < (M + 2) ^ (m + 1)) ∧ (∀i:num. 17 ≤ i ⇒ x(i) = 0))}"},
	{Name: "key", Text: "λx:num. r(rem(x, A))"},
	{Name: "table", Text: "λx:num. εT:set(num → num). T ∈ «tables» ∧ code(T) = div(x, A)"},
	{Name: "table load", Text: "λQ:num. λT:set(num → num). λκ:num. " +
		"    card(T) + Q * card({(ξ, i) | ξ:num → num, i:num | ξ ∈ T ∧ i < 4 ∧ ξ(i + 5) ≠ κ})"},
	{Name: "table mult", Text: "λT:set(num → num). λj:num. " +
		"    card({(ξ, i) | ξ:num → num, i:num | ξ ∈ T ∧ i < 4 ∧ ξ(i + 5) = j})"},
	{Name: "table cands", Text: "λQ:num. λT:set(num → num). λκ:num. " +
		"    {j:num | " +
		"        ∃ξ:num → num. ∃i:num. " +
		"            ξ ∈ T ∧ " +
		"            i < 4 ∧ " +
		"            ξ(i + 5) = j ∧ " +
		"            ξ(i + 13) = j ∧ " +
		"            («table load»(Q, T, κ) < ξ(i + 9) ∨ («table load»(Q, T, κ) = ξ(i + 9) ∧ j < κ)) ∧ " +
		"            «table load»(Q, T, κ) < 1024 * Q * «table mult»(T, j)}"},
	{Name: "merged", Text: "λQ:num. λT:set(num → num). λκ:num. " +
		"    COND(«table cands»(Q, T, κ) ≠ ∅, " +
		"        εj:num. j ∈ «table cands»(Q, T, κ) ∧ (∀h:num. h ∈ «table cands»(Q, T, κ) ⇒ j ≤ h), " +
		"        κ)"},
	{Name: "row", Text: "λa:num. λN K L G:(num → num). λk:num. " +
		"    COND(k = 0, " +
		"        a, " +
		"        COND(k < 5, " +
		"            N(k - 1), " +
		"            COND(k < 9, K(k - 5), COND(k < 13, L(k - 9), COND(k < 17, G(k - 13), 0)))))"},
	{Name: "own row", Text: "λa:num. λN Z:(num → num). " +
		"    «row»(a, " +
		"        N, " +
		"        λi:num. «key»(Z(i)), " +
		"        λi:num. «table load»(Q, «table»(Z(i)), «key»(Z(i))), " +
		"        λi:num. «merged»(Q, «table»(Z(i)), «key»(Z(i))))"},
	{Name: "closed", Text: "λT:set(num → num). λκ:num. ∀X:set(num → num). " +
		"    X ⊆ T ∧ " +
		"    X ≠ ∅ ∧ " +
		"    (∀ξ ξ₂:num → num. ∀i:num. " +
		"        ξ ∈ X ∧ i < 4 ∧ ξ(i + 5) = κ ∧ ξ₂ ∈ T ∧ ξ₂(0) = ξ(i + 1) ⇒ ξ₂ ∈ X) ⇒ " +
		"    X = T"},
	{Name: "test", Text: "λa x:num. λP N Z:(num → num). " +
		"    t(a, rem(x, A), P, N, λi:num. rem(Z(i), A)) ∧ " +
		"    (∃T:set(num → num). T ∈ «tables» ∧ code(T) = div(x, A)) ∧ " +
		"    «own row»(a, N, Z) ∈ «table»(x) ∧ " +
		"    (∀i:num. i < 4 ∧ «key»(Z(i)) = «key»(x) ⇒ «table»(Z(i)) = «table»(x)) ∧ " +
		"    injective_on(«table»(x), λw:num → num. w(0)) ∧ " +
		"    «closed»(«table»(x), «key»(x))"},
	{Name: "reader", Text: "λx:num. «merged»(Q, «table»(x), «key»(x))"},
	{Name: "q", Text: "λw:num. r(y(w))"},
	{Name: "cluster", Text: "λu:num. {v:num | v ∈ V ∧ r(y(v)) = r(y(u))}"},
	{Name: "true row", Text: "λg:num → num. λv:num. " +
		"    «row»(p(v), " +
		"        λi:num. p(fst(σ((v, i)))), " +
		"        λi:num. r(y(fst(σ((v, i))))), " +
		"        λi:num. port_load(V, σ, «q», Q, r(y(fst(σ((v, i)))))), " +
		"        λi:num. g(r(y(fst(σ((v, i)))))))"},
	{Name: "port names", Text: "λv i:num. COND(i < 4, p(fst(σ((v, i)))), 0)"},
	{Name: "port labels", Text: "λz:num → num. λv i:num. COND(i < 4, z(fst(σ((v, i)))), 0)"},
	{Name: "label row", Text: "λz:num → num. λv:num. " +
		"    «own row»(p(v), " +
		"        λi:num. COND(i < 4, p(fst(σ((v, i)))), 0), " +
		"        λi:num. COND(i < 4, z(fst(σ((v, i)))), 0))"},
	{Name: "labels", Text: "λg:num → num. λu:num. " +
		"    COND(u ∈ V, y(u) + A * code(image(«true row»(g), «cluster»(u))), 0)"},
	{Name: "candidates", Text: "port_candidates(V, σ, p, Q, f, i)"},
	// The panel check: a label x packs the tree label below L, four dart fields below W and
	// the panel total above them; a dart field packs a kind bit, a tag below Γ and a height.
	// A vertex named a passes the run test at port j when its dart fields follow the corner run
	// to the dart behind it, the chain test when the dart after a terminal names the next
	// terminal, the sum test when its total adds its weight to the totals of the vertices one
	// level down, and the root test when the root's total is the Euler count. Labels K, G, H on the
	// darts meet the run conditions of the boundary digits β and the dart codes c at one dart
	// («meets») or at every dart («run labels»).
	{Name: "at", Text: "λv j:num. nat_sum({i:num | i < n ∧ b(i) = (v, j)}, λi:num. i + 1)"},
	{Name: "label", Text: "λv:num. " +
		"    p(v) + M * nat_sum({j:num | j < 4}, λj:num. (n + 1) ^ j * «at»(v, j))"},
	{Name: "digit", Text: "λa j:num. rem(div(div(a, M), (n + 1) ^ j), n + 1)"},
	{Name: "field", Text: "λx j:num. rem(div(div(x, L), W ^ j), W)"},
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
})
