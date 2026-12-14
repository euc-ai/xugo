// family.go — the good_cover family manifest: the registry handle every
// member registers into, and the family's ONE shared recorded CNF cache.
//
//	XUGO_RECORD_FAMILY_CNF=good_cover.<Name> go test -run TestRecordFamilyCNF ./library/integrity/gates/
//	XUGO_FAMILY_CNF_GC=manifold/good_cover go test -run TestRecordFamilyCNF ./library/integrity/gates/

package good_cover

import (
	_ "embed"

	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/real/real_ring"
	"github.com/euc-ai/xugo/library/registry"
)

//go:embed good_cover.cnf.pb
var familyCNF []byte

// family is the family handle. The table names the two coordinate blocks of a
// vector of length 2*M.dim (a pair of chart points), the weighted chord distance
// that the chord minimizer minimizes, and the region about a point where that
// minimizer is unique and smooth in one chart.
var family = registry.NewFamily("manifold/good_cover", familyCNF).
	WithInstance(comm_ring.CommRing, real_ring.CommRing).
	WithCoerceDomain(RealDomain).
	WithAbbrev(Abbrev{
		{Name: "first block", Text: "λn:num. λw:(num → real). λi:num. COND(i < n, w(i), &0)"},
		{Name: "second block", Text: "λn:num. λw:(num → real). λi:num. COND(i < n, w(n + i), &0)"},
		{Name: "weighted distance", Text: "λM:manifold_ops(A). " +
			"λρ:(num → A → real). " +
			"λc:(num → prod(set(A), A → num → real)). " +
			"λp:A. " +
			"λq:A. " +
			"λs:real. " +
			"λz:A. " +
			"    (&1 - s) * chord_distance⟨M.dim⟩(ρ, c, p, z) + s * chord_distance⟨M.dim⟩(ρ, c, q, z)"},
		{Name: "minimizer chart", Text: "λM:manifold_ops(A). " +
			"λρ:(num → A → real). " +
			"λc:(num → prod(set(A), A → num → real)). " +
			"λW:set(A). " +
			"λe:prod(set(A), A → num → real). " +
			"    W ∈ M.topology ∧ " +
			"    W ⊆ fst(e) ∧ " +
			"    compatible_chart(M, e) ∧ " +
			"    (∀p q:A. ∀s:real. " +
			"        p ∈ W ∧ q ∈ W ∧ -(&1 / &2) < s ∧ s < &3 / &2 ⇒ " +
			"        chord_minimizer(M, ρ, c, p, q, s) ∈ fst(e) ∧ " +
			"        (∀z:A. " +
			"            z ∈ ⋃M.topology ∧ z ≠ chord_minimizer(M, ρ, c, p, q, s) ⇒ " +
			"            «weighted distance»(M, ρ, c, p, q, s, chord_minimizer(M, ρ, c, p, q, s)) < " +
			"            «weighted distance»(M, ρ, c, p, q, s, z))) ∧ " +
			"    vec_smooth_map_on⟨2 * M.dim + 1, M.dim⟩({w:num → real | " +
			"            vec⟨2 * M.dim + 1⟩(w) ∧ " +
			"            «first block»(M.dim, w) ∈ image(snd(e), W) ∧ " +
			"            «second block»(M.dim, w) ∈ image(snd(e), W) ∧ " +
			"            -(&1 / &2) < w(2 * M.dim) ∧ " +
			"            w(2 * M.dim) < &3 / &2}, " +
			"        λw:(num → real). " +
			"            snd(e, " +
			"                chord_minimizer(M, " +
			"                    ρ, " +
			"                    c, " +
			"                    inverse_on(fst(e), snd(e), «first block»(M.dim, w)), " +
			"                    inverse_on(fst(e), snd(e), «second block»(M.dim, w)), " +
			"                    w(2 * M.dim))))"},
	})
