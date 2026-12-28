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
var family = registry.NewFamily(
	"graph/port_map/certified_separator/certified_separator", familyCNF).WithAbbrev(Abbrev{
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
	// The separator after 4096·b rounds bounds its clusters by «K» vertices.
	{Name: "K", Text: "1025 ^ (4096 * b) * (4 * Q + 1)"},
})

// ChapterAbbrev is the chapter's table for the chapters that read under it.
var ChapterAbbrev = family.ChapterAbbrev()
