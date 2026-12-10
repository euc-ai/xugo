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
// vector of length 2n (a pair of chart points), the weighted chord distance
// that the chord minimizer minimizes, and the region about a point where that
// minimizer is unique and smooth in one chart.
var family = registry.NewFamily("manifold/good_cover", familyCNF).
	WithInstance(comm_ring.CommRing, real_ring.CommRing).
	WithCoerceDomain(RealDomain).
	WithAbbrev(Abbrev{
		{Name: "first block", Text: "λw:(num → real). λi:num. COND(i < n, w(i), &0)"},
		{Name: "second block", Text: "λw:(num → real). λi:num. COND(i < n, w(n + i), &0)"},
		{Name: "weighted distance", Text: "λp:A. λq:A. λs:real. λz:A. " +
			"    (&1 - s) * chord_distance⟨n⟩(ρ, c, p, z) + s * chord_distance⟨n⟩(ρ, c, q, z)"},
		{Name: "minimizer chart", Text: "λW:set(A). λe:prod(set(A), A → num → real). " +
			"    W ∈ T ∧ " +
			"    W ⊆ fst(e) ∧ " +
			"    compatible_chart⟨n⟩(T, 𝒜, e) ∧ " +
			"    (∀p q:A. ∀s:real. " +
			"        p ∈ W ∧ q ∈ W ∧ -(&1 / &2) < s ∧ s < &3 / &2 ⇒ " +
			"        chord_minimizer⟨n⟩(T, ρ, c, p, q, s) ∈ fst(e) ∧ " +
			"        (∀z:A. " +
			"            z ∈ ⋃T ∧ z ≠ chord_minimizer⟨n⟩(T, ρ, c, p, q, s) ⇒ " +
			"            «weighted distance»(p, q, s, chord_minimizer⟨n⟩(T, ρ, c, p, q, s)) < " +
			"            «weighted distance»(p, q, s, z))) ∧ " +
			"    vec_smooth_map_on⟨2 * n + 1, n⟩({w:num → real | " +
			"            vec⟨2 * n + 1⟩(w) ∧ " +
			"            «first block»(w) ∈ image(snd(e), W) ∧ " +
			"            «second block»(w) ∈ image(snd(e), W) ∧ " +
			"            -(&1 / &2) < w(2 * n) ∧ " +
			"            w(2 * n) < &3 / &2}, " +
			"        λw:(num → real). " +
			"            snd(e, " +
			"                chord_minimizer⟨n⟩(T, " +
			"                    ρ, " +
			"                    c, " +
			"                    inverse_on(fst(e), snd(e), «first block»(w)), " +
			"                    inverse_on(fst(e), snd(e), «second block»(w)), " +
			"                    w(2 * n))))"},
	})
