// family.go — the simplex_integral family manifest: the registry handle
// every member registers into, and the family's ONE shared recorded CNF
// cache. Proof files carry entry vars; they never call
// InstallCNFCache — the replay harness installs familyCNF env-side
// before every member's Build.
//
// pb maintenance (recipes in gates/record_family_test.go's header):
//
//	XUGO_RECORD_FAMILY=simplex_integral.<Member> go test -count=1 -v -run '^TestRecordFamily$' ./library/integrity/gates/
//	XUGO_FAMILY_GC=vector/simplex_integral go test -count=1 -v -run '^TestRecordFamily$' ./library/integrity/gates/
//
// The two envs take DIFFERENT forms: XUGO_RECORD_FAMILY takes the registered
// member name, which carries the family's BASE name; XUGO_FAMILY_GC takes the
// family's FULL domain path.

package simplex_integral

import (
	_ "embed"

	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/real/real_ring"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_form"
	"github.com/euc-ai/xugo/library/registry"
)

//go:embed simplex_integral.cnf.pb
var familyCNF []byte

// family is the family handle, bound to the real ring as the euclidean
// chapters are, so that its statements spell `vec⟨n⟩(u)` with the ring
// left implicit; an unanchored numeral `&k` is a real one. Its table
// names the reduced simplex «Δ»(k, S), the integral over it «∫Δ»(k, S, h),
// the two regularity conditions on it, «bounded» and «uniform», and the
// moves of coordinates the chapter integrates through. It reads vec_form's
// table, whose «edge frame»(m) is the tangent frame of the reduced m-simplex.
var family = registry.NewFamily("vector/simplex_integral", familyCNF).
	WithInstance(comm_ring.CommRing, real_ring.CommRing).
	WithCoerceDomain(RealDomain).
	WithOuterAbbrev(vec_form.ChapterAbbrev).
	WithAbbrev(Abbrev{
		{Name: "Δ", Text: "λk:num. λS:real. " +
			"    {y:vec⟨k⟩(real) | (∀i:num. i < k ⇒ &0 ≤ y(i)) ∧ Σ_{i<k} y(i) ≤ S}"},
		{Name: "∫Δ", Text: "λk:num. λS:real. λh:((num → real) → real). " +
			"    vec_integral⟨k⟩(λx:(num → real). COND(x ∈ «Δ»(k, S), h(x), &0))"},
		{Name: "bounded", Text: "λk:num. λS:real. λH:((num → real) → real). ∃B:real. ∀y:(num → real). " +
			"    y ∈ «Δ»(k, S) ⇒ |H(y)| ≤ B"},
		{Name: "uniform", Text: "λk:num. λS:real. λH:((num → real) → real). ∀ε:real. " +
			"    &0 < ε ⇒ " +
			"    ∃δ:real. " +
			"        &0 < δ ∧ " +
			"        (∀y z:(num → real). " +
			"            y ∈ «Δ»(k, S) ∧ z ∈ «Δ»(k, S) ∧ (∀j:num. j < k ⇒ |y(j) - z(j)| < δ) ⇒ " +
			"            |H(y) - H(z)| < ε)"},
		{Name: "append at", Text: "λk:num. λy:(num → real). λs:real. λi:num. COND(i = k, s, y(i))"},
		{Name: "cons", Text: "λs:real. λy:(num → real). λi:num. COND(i = 0, s, y(i - 1))"},
		{Name: "join", Text: "λk:num. λy z:(num → real). λi:num. COND(i < k, y(i), z(i - k))"},
		{Name: "put", Text: "λj:num. λx:(num → real). λr:num. " +
			"    COND(r < j, x(r + 1), COND(r = j, x(0), x(r)))"},
		{Name: "swap", Text: "λp:num. λx:(num → real). λr:num. " +
			"    COND(r = p, x(p + 1), COND(r = p + 1, x(p), x(r)))"},
		{Name: "flip", Text: "λm:num. λS:real. λx:(num → real). λr:num. " +
			"    COND(r = 0, S - Σ_{i<m} x(i), x(r))"},
	})
