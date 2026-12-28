package disk_knit

import (
	_ "embed"

	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/registry"
)

//go:embed disk_knit.cnf.pb
var familyCNF []byte

// family is the family handle, with the table of the disk compression's chapters: the families cut
// from it read it under their own (ChapterAbbrev). Every entry but «copies» is a λ-form read at its
// arguments. The schedule: at the weight a (α in the round) and the vertex bound K, the base «q» of
// the volume, the damage of a round and its density; the wide factor of a table's width and the
// factor of a count; the low and high exponent windows at the margin M; the buffer and depth of the
// gate at the width w; the label and overhead of a reset deck; and at the round m of T, the quota,
// width, area and cap of the stage. The kit's configurations, accepted tuples and bundle at the
// gate G and the kits Φ, and the output of a round from (G, Φ) to (G', Φ'). The copy of N windows
// W(j) on the vertices u·N + j, the copied dart and the window j of the copy; and the copies of a
// record a under the windows Y₀ taken c(y) times.
var family = registry.NewFamily(
	"graph/port_map/disk_compression/disk_knit", familyCNF).WithCoerceDomain(
	RealDomain).WithAbbrev(Abbrev{
	{Name: "q", Text: "λα K:num. 4 * α * (K + 1)"},
	{Name: "damage", Text: "λα K:num. 144 * α * K * «q»(α, K) ^ K"},
	{Name: "density", Text: "λα K:num. 2 * «damage»(α, K)"},
	{Name: "wide", Text: "λK:num. 1000 * (K + 1)"},
	{Name: "factor", Text: "λK:num. «wide»(K) * (180 * K) + 2 * «wide»(K) + 4"},
	{Name: "low", Text: "λα K M:num. max(8 * «density»(α, K) * («factor»(K) + 2), 2 * M + 1)"},
	{Name: "high", Text: "λα K M:num. 2 * «density»(α, K) * «low»(α, K, M)"},
	{Name: "buffer", Text: "λα K M w:num. " +
		"    K * «q»(α, K) ^ K + «density»(α, K) + («high»(α, K, M) + M) * (2 * w)"},
	{Name: "depth", Text: "λα K M w r:num. 2 * «low»(α, K, M) * (2 * w) * r"},
	{Name: "label", Text: "λK E x Z d:num. " +
		"    (x + 1) * (2 * ((K + 1) * (2 * Z + 1) ^ d)) * ((x + x + 2) ^ 1000 * (x + 2) ^ E)"},
	{Name: "overhead", Text: "λK E x Z d:num. " +
		"    («label»(K, E, x, Z, d) * («label»(K, E, x, Z, d) * 4) ^ 4 + 2) ^ K"},
	{Name: "quota", Text: "λα T N z m:num. α ^ (T - m) * (N * diag_budget(T, z) * diag_budget(T, 1))"},
	{Name: "width", Text: "λT t m:num. 16384 ^ m * diag_budget(T, t + 1)"},
	{Name: "area", Text: "λT p m:num. 36 ^ m * diag_budget(T, p + 1)"},
	{Name: "cap", Text: "λK T t m:num. (K + 2) ^ m * diag_budget(T, t + 50)"},
	{Name: "kit configurations", Text: "λn:num. λX:disk_slab_kit. λy:(num → num). " +
		"    disk_configurations({j:num | j < X.size}, n, X.terminal, X.bit, X.socket, y)"},
	{Name: "kit accepted", Text: "λs:(num → num). " +
		"λG:disk_gate. " +
		"λΦ:(num → disk_slab_kit). " +
		"λJ:set(num). " +
		"λa:(num → num). " +
		"λx:(num → num → num). " +
		"λb:int. " +
		"    disk_accepted_tuples(J, " +
		"        λi:num. «kit configurations»(s(a(i)), Φ(a(i)), x(i)), " +
		"        λi j:num. Φ(a(i)).exponent(j), " +
		"        λi j k:num. Φ(a(i)).charge(j, k), " +
		"        G, " +
		"        b)"},
	{Name: "kit bundle", Text: "λs:(num → num). " +
		"λG:disk_gate. " +
		"λΦ:(num → disk_slab_kit). " +
		"λJ:set(num). " +
		"λa:(num → num). " +
		"λx:(num → num → num). " +
		"λb:int. " +
		"    disk_bundle_sum(J, " +
		"        λi:num. «kit configurations»(s(a(i)), Φ(a(i)), x(i)), " +
		"        λi j:num. Φ(a(i)).exponent(j), " +
		"        λi:num. λS:set(num). Π_{j∈S} Φ(a(i)).weight(j), " +
		"        λi j k:num. Φ(a(i)).charge(j, k), " +
		"        G, " +
		"        b)"},
	{Name: "round output", Text: "λα K w Z A Q D H:num. " +
		"λI:set(num). " +
		"λs:(num → num). " +
		"λG:disk_gate. " +
		"λΦ:(num → disk_slab_kit). " +
		"λG':disk_gate. " +
		"λΦ':(num → disk_slab_kit). " +
		"    G'.size = G.size + 4 ∧ " +
		"    disk_gate_bounded(D, G') ∧ " +
		"    (∀q:num. q ∈ I ⇒ disk_slab_kit_well(K, s(q), 16384 * w, (K + 2) * Z, 36 * A, Φ'(q))) ∧ " +
		"    (∀J:set(num). ∀a:(num → num). ∀x:(num → num → num). ∀b:int. " +
		"        finite(J) ∧ " +
		"        image(a, J) ⊆ I ∧ " +
		"        Σ_{i∈J} s(a(i)) ≤ H ∧ " +
		"        (∀i k:num. i ∈ J ∧ k < s(a(i)) ⇒ x(i, k) < 2) ∧ " +
		"        b ≤ &0 ∧ " +
		"        (∀C:(num → set(num)). " +
		"            C ∈ «kit accepted»(s, G, Φ, J, a, x, b) ⇒ " +
		"            Σ_{i∈J} Σ_{j∈C(i)} «q»(α, K) ^ Φ(a(i)).heat(j) ≤ Q) ⇒ " +
		"        real_near(1, " +
		"            real_of_num(1) / &2 ^ (2 * Q), " +
		"            «kit bundle»(s, G, Φ, J, a, x, b), " +
		"            «kit bundle»(s, G', Φ', J, a, x, b)) ∧ " +
		"        (∀C:(num → set(num)). " +
		"            C ∈ «kit accepted»(s, G', Φ', J, a, x, b) ⇒ " +
		"            α * (Σ_{i∈J} Σ_{j∈C(i)} «q»(α, K) ^ Φ'(a(i)).heat(j)) ≤ Q ∧ " +
		"            -&D ≤ b + Σ_{i∈J} Σ_{j∈C(i)} Φ'(a(i)).exponent(j)))"},
	{Name: "copy", Text: "λN:num. λW:(num → set(num)). {u * N + j | j:num, u:num | j < N ∧ u ∈ W(j)}"},
	{Name: "copied", Text: "λN j:num. λd:prod(num, num). (fst(d) * N + j, snd(d))"},
	{Name: "window", Text: "λN:num. λW:(num → set(num)). λj:num. " +
		"    {v:num | v ∈ «copy»(N, W) ∧ rem(v, N) = j}"},
	{Name: "copies", Text: "λa:A. Σ_{y∈Y₀} c(y) * card({u:num | u ∈ U(y) ∧ ρ(y, u) = a})"},
})

// ChapterAbbrev is the chapter's table as the chapters that read under it name it
// (registry.Family.WithOuterAbbrev).
var ChapterAbbrev = family.ChapterAbbrev()
