package vec_form

import (
	_ "embed"

	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/real/real_ring"
	"github.com/euc-ai/xugo/library/proofs/vector/euclidean_topology"
	"github.com/euc-ai/xugo/library/registry"
)

//go:embed vec_form.cnf.pb
var familyCNF []byte

// family is the family handle. Its table is written over the binders the
// chapter's statements share: n the rows a frame is read on, k its
// columns, p and q the degrees of a wedge, U the open set. It names the
// zero and unit forms, the empty frame and the zero matrix of forms; the
// frame Q with column j replaced by w, «with column»(Q, j, w); Q cut to
// its n×m block, «cut»(Q, m), and Q with column c deleted, then so cut,
// «omit»(Q, m, c); the edge frame of the reduced m-simplex, its columns
// e₁ − e₀, …, e_m − e₀, «edge frame»(m); the frame X with c times column s
// added to each column before m, «shear»(X, c, s, m); the three properties of an alternating function of an
// n×k frame, «reads the block», «column linear» and «adjacent
// alternating»; the determinant of the k×k minor of P at the rows a,
// «minor determinant»(a, P); and the (p, q)-shuffles, their «sign» and
// the two blocks of a frame a shuffle reads, «first block»(P, s) and
// «second block»(P, s).
var family = registry.NewFamily("vector/vec_form", familyCNF).
	WithTypeAlias("vec_form", "(num → real) → (num → num → real) → real").
	WithInstance(comm_ring.CommRing, real_ring.CommRing).
	WithCoerceDomain(RealDomain).
	WithOuterAbbrev(euclidean_topology.ChapterAbbrev).
	WithAbbrev(Abbrev{
		{Name: "zero", Text: "λx:(num → real). λP:(num → num → real). &0"},
		{Name: "unit", Text: "λx:(num → real). λP:(num → num → real). COND(x ∈ U, &1, &0)"},
		{Name: "empty frame", Text: "λi:num. λj:num. &0"},
		{Name: "zero matrix", Text: "λi:num. λj:num. λx:(num → real). λP:(num → num → real). &0"},
		{Name: "with column", Text: "λQ:(num → num → real). λj:num. λw:(num → real). λi:num. λl:num. " +
			"    COND(l = j, w(i), Q(i, l))"},
		{Name: "omit", Text: "λF:(num → num → real). λm:num. λc:num. λu:num. λv:num. " +
			"    COND(u < n ∧ v < m, F(u, COND(v < c, v, v + 1)), &0)"},
		{Name: "edge frame", Text: "λm:num. λi:num. λj:num. " +
			"    COND(j < m, COND(i = 0, -&1, COND(i = j + 1, &1, &0)), &0)"},
		{Name: "shear", Text: "λX:(num → num → real). λc:real. λs:num. λm:num. λi:num. λb:num. " +
			"    COND(b < m, X(i, b) + c * X(i, s), X(i, b))"},
		{Name: "cut", Text: "λQ:(num → num → real). λm:num. λi:num. λj:num. " +
			"    COND(i < n ∧ j < m, Q(i, j), &0)"},
		{Name: "reads the block", Text: "λF:((num → num → real) → real). ∀X Y:(num → num → real). " +
			"    (∀r s:num. r < n ∧ s < k ⇒ X(r, s) = Y(r, s)) ⇒ F(X) = F(Y)"},
		{Name: "column linear", Text: "λF:((num → num → real) → real). " +
			"∀X:(num → num → real). " +
			"∀s:num. " +
			"∀u v:(num → real). " +
			"∀c:real. " +
			"    s < k ⇒ " +
			"    F(«with column»(X, s, λi:num. c * u(i) + v(i))) = " +
			"    c * F(«with column»(X, s, u)) + F(«with column»(X, s, v))"},
		{Name: "adjacent alternating", Text: "λF:((num → num → real) → real). " +
			"∀X:(num → num → real). " +
			"∀s:num. " +
			"    s + 1 < k ∧ (∀r:num. X(r, s) = X(r, s + 1)) ⇒ F(X) = &0"},
		{Name: "minor determinant", Text: "λa:(num → num). λP:(num → num → real). " +
			"    determinant(real_ring, k, λi:num. λj:num. COND(i < k ∧ j < k, P(a(i), j), &0))"},
		{Name: "shuffles", Text: "{ρ:permutation(num) | " +
			"    ρ ∈ symmetric_group({j:num | j < p + q}) ∧ " +
			"    (∀i j:num. i < j ∧ j < p ⇒ permutation_map(ρ, i) < permutation_map(ρ, j)) ∧ " +
			"    (∀i j:num. p ≤ i ∧ i < j ∧ j < p + q ⇒ permutation_map(ρ, i) < permutation_map(ρ, j))}"},
		{Name: "sign", Text: "λs:permutation(num). COND(permutation_even(p + q, s), &1, -&1)"},
		{Name: "first block", Text: "λP:(num → num → real). λs:permutation(num). λi:num. λm:num. " +
			"    COND(i < n ∧ m < p, P(i, permutation_map(s, m)), &0)"},
		{Name: "second block", Text: "λP:(num → num → real). λs:permutation(num). λi:num. λm:num. " +
			"    COND(i < n ∧ m < q, P(i, permutation_map(s, p + m)), &0)"},
	})

// ChapterAbbrev supplies the Euclidean form normalization notation to
// chapters that construct compatible families of these forms.
var ChapterAbbrev = family.ChapterAbbrev()
