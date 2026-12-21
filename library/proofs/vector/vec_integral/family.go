// family.go — the vec_integral family manifest: the registry handle every
// member registers into, and the family's ONE shared recorded CNF cache.
// Proof files carry entry vars; they never call InstallCNFCache — the
// replay harness installs familyCNF env-side before every member's Build.
//
// pb maintenance (recipes in gates/record_family_test.go's header):
//
//	XUGO_RECORD_FAMILY=vec_integral.<Member> go test -count=1 -v -run '^TestRecordFamily$' ./library/integrity/gates/
//	XUGO_FAMILY_GC=vector/vec_integral go test -count=1 -v -run '^TestRecordFamily$' ./library/integrity/gates/
//
// The two envs take DIFFERENT forms: XUGO_RECORD_FAMILY takes the registered
// member name, which carries the family's BASE name; XUGO_FAMILY_GC takes the
// family's FULL domain path.

package vec_integral

import (
	_ "embed"

	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/real/real_ring"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_smooth"
	"github.com/euc-ai/xugo/library/registry"
)

//go:embed vec_integral.cnf.pb
var familyCNF []byte

// family is the family handle, bound to the real ring as the euclidean
// chapters are; an unanchored numeral `&k` is a real one. It reads
// vec_smooth's table, which carries euclidean_topology's `«append»(x, t)`,
// x with t put at coordinate n, and adds spellings of its own. An entry
// that spells n reads it from the statement it stands in, whose binder n
// is the dimension being integrated over, or the first block's:
//
//   - `«rapid»(k, g)`: g is continuous on ℝᵏ and decreases rapidly, every
//     power of 1 + ⟪x, x⟫ times |g| being bounded — the functions the
//     calculus of the integral is stated for;
//   - `«Cc»(k, g)`: g is continuous on ℝᵏ with compact support, the
//     functions the change of variables on open sets is stated for;
//   - `«join»(x, y)`: the vector of ℝⁿ⁺ᵐ whose first n coordinates are
//     those of x and whose next ones are those of y, n the size of the first
//     block;
//   - `«polar»(r, θ)`: the point of the plane at distance r and angle θ;
//   - `«weight»(x)`: Π_{i<n} (1 + x(i)²), the weight whose inverse
//     integrates to πⁿ over ℝⁿ;
//   - `«sliceIntegral»(h, t)`: the integral over ℝⁿ of the slice of h at t,
//     x ↦ h(«append»(x, t));
//   - `«lebesgueSets»`: the Lebesgue measurable sets of the line.
var family = registry.NewFamily("vector/vec_integral", familyCNF).
	WithInstance(comm_ring.CommRing, real_ring.CommRing).
	WithCoerceDomain(RealDomain).
	WithOuterAbbrev(vec_smooth.ChapterAbbrev).
	WithAbbrev(Abbrev{
		{Name: "rapid", Text: "λk:num. λg:((num → real) → real). " +
			"    continuous_map(euclidean_topology(k), real_topology, g) ∧ " +
			"    (∀p:num. ∃C:real. ∀x:vec⟨k⟩(real). real_pow(&1 + ⟪x, x⟫_k, p) * |g(x)| ≤ C)"},
		{Name: "Cc", Text: "λk:num. λg:((num → real) → real). " +
			"    continuous_map(euclidean_topology(k), real_topology, g) ∧ " +
			"    vec_compactly_supported_in⟨k⟩({u:num → real | vec⟨k⟩(u)}, g)"},
		{Name: "join", Text: "λx:(num → real). λy:(num → real). λi:num. COND(i < n, x(i), y(i - n))"},
		{Name: "polar", Text: "λr:real. λθ:real. λi:num. " +
			"    COND(i = 0, r * cos(θ), COND(i = 1, r * sin(θ), &0))"},
		{Name: "weight", Text: "λx:(num → real). Π_{i<n} (&1 + x(i) ^ 2)"},
		{Name: "sliceIntegral", Text: "λh:((num → real) → real). λt:real. " +
			"    vec_integral⟨n⟩(λx:(num → real). h(«append»(x, t)))"},
		{Name: "lebesgueSets", Text: "{s:set(real) | lebesgue_measurable(s)}"},
	})

// ChapterAbbrev is the chapter's table as the chapters that read under
// it name it (registry.Family.WithOuterAbbrev).
var ChapterAbbrev = family.ChapterAbbrev()
