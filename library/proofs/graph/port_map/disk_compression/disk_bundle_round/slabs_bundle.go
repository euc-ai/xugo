package disk_bundle_round

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/disk_compression/disk_knit"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/registry"
)

// KitSlabsBundle — the round on a bundle whose slabs have had their round: when at every slab q of
// I and every bit input the old and the new kit of q lie over structural configurations as
// KitSlabRound concludes («slab»), then on every bundle within the terminal budget H whose tuples
// the gate G accepts have volume at most Q, the bundle sum of the old kits at G and that of the
// new kits at the gate clipped at the quota Q agree within 2^(-2Q) modulo 2, and every tuple the
// clipped gate accepts has α times its volume at most Q and an exponent at least −D. At each
// occurrence the slab and its input give the structural data of «slab», chosen into functions of
// the occurrence a few at a time, and KitStructuredBundle is the round on a bundle whose
// occurrences carry them.
var KitSlabsBundle = kitSlabsBundleThm{family.Add(registry.ProofEntry{
	Name: "KitSlabsBundle",
	Key:  "prop_11ac2b2c07046972",
	Reading: "The slabs of I have s terminals and the old and the new kits Φ and Φ', the " +
		"bundle (J, a, x, b) is KitRound's, and «slab» is KitSlabRound's, read here at any four " +
		"types of structural records, new records, descriptors and labellings. A slab has at " +
		"least one terminal; Q is at least 4αK·H and the depth at width w and quota Q at most D.",
	Build: family.Theorem(Statement{
		Binders: "∀K M α w Q D H:num. " +
			"∀I:set(num). " +
			"∀s:(num → num). " +
			"∀G:disk_gate. " +
			"∀Φ Φ':(num → disk_slab_kit). " +
			"∀J:set(num). " +
			"∀a:(num → num). " +
			"∀x:(num → num → num). " +
			"∀b:int.",
		Hypotheses: []string{
			"0 < K",
			"2 ≤ α",
			"36 * K ≤ w",
			"4 * α * K * H ≤ Q",
			"«depth»(α, K, M, w, Q) ≤ D",
			"∀q:num. q ∈ I ⇒ 0 < s(q)",
			"∀q:num. ∀y:(num → num). " +
				"    q ∈ I ∧ (∀k:num. k < s(q) ⇒ y(k) < 2) ⇒ «slab»(α, K, M, w, G.size, s(q), Φ(q), Φ'(q), y)",
			"finite(J)",
			"image(a, J) ⊆ I",
			"Σ_{i∈J} s(a(i)) ≤ H",
			"∀i k:num. i ∈ J ∧ k < s(a(i)) ⇒ x(i, k) < 2",
			"∀C:(num → set(num)). " +
				"    C ∈ «kit accepted»(s, G, Φ, J, a, x, b) ⇒ Σ_{i∈J} Σ_{j∈C(i)} «q»(α, K) ^ Φ(a(i)).heat(j) ≤ Q",
		},
		Conclusion: "real_near(1, " +
			"    real_of_num(1) / &2 ^ (2 * Q), " +
			"    «kit bundle»(s, G, Φ, J, a, x, b), " +
			"    «kit bundle»(s, disk_clip_gate(G, Q, «low»(α, K, M) * (2 * w) * Q), Φ', J, a, x, b)) ∧ " +
			"(∀C:(num → set(num)). " +
			"    C ∈ «kit accepted»(s, disk_clip_gate(G, Q, «low»(α, K, M) * (2 * w) * Q), Φ', J, a, x, b) ⇒ " +
			"    α * Σ_{i∈J} Σ_{j∈C(i)} «q»(α, K) ^ Φ'(a(i)).heat(j) ≤ Q ∧ " +
			"    -&D ≤ b + Σ_{i∈J} Σ_{j∈C(i)} Φ'(a(i)).exponent(j))",
		Abbrev: Abbrev{
			{Name: "slab data", Text: "λα K M w d n:num. " +
				"λX X':disk_slab_kit. " +
				"λy:(num → num). " +
				"λO:set(set(A)). " +
				"λN:set(set(B)). " +
				"λR:set(A). " +
				"λX₀:set(C). " +
				"λΛ:(set(A) → set(E)). " +
				"λπ:(set(B) → set(A)). " +
				"λP:(set(A) → set(C)). " +
				"λξ:(set(A) → (C → num) → set(B)). " +
				"λω:(set(A) → int). " +
				"λω':(set(B) → int). " +
				"λφ:(set(A) → E → C → int). " +
				"λψ:(set(A) → E → C → num → int). " +
				"λμ:(A → num). " +
				"λμ':(B → num). " +
				"λf:(A → int). " +
				"λf':(B → int). " +
				"λχ:(A → num → int). " +
				"λχ':(B → num → int). " +
				"λv m t σ:(C → num). " +
				"λm':(C → num → num). " +
				"λη:(C → int). " +
				"λε γ:(C → num → int). " +
				"λρ:(set(num) → set(A)). " +
				"λρ':(set(num) → set(B)). " +
				"    (finite(R) ∧ card(R) < 2 ^ w) ∧ " +
				"    (∀q:A. q ∈ R ⇒ 0 < μ(q)) ∧ " +
				"    finite(N) ∧ " +
				"    (∀S:set(B). S ∈ N ⇒ π(S) ∈ O) ∧ " +
				"    (∀T:set(A). T ∈ O ⇒ T ⊆ R ∧ finite(P(T)) ∧ P(T) ⊆ X₀) ∧ " +
				"    (∀T:set(A). " +
				"        T ∈ O ⇒ " +
				"        bijective_on(indexed_functions(P(T), λp:C. 0, λp:C. {j:num | j < v(p)}), " +
				"            {S:set(B) | S ∈ N ∧ π(S) = T}, " +
				"            ξ(T))) ∧ " +
				"    (∀T:set(A). T ∈ O ⇒ Σ_{q∈T} μ(q) = Σ_{p∈P(T)} m(p)) ∧ " +
				"    (∀T:set(A). T ∈ O ⇒ Σ_{q∈T} f(q) = Σ_{p∈P(T)} η(p)) ∧ " +
				"    (∀k:num. ∀T:set(A). T ∈ O ∧ k < d ⇒ Σ_{q∈T} χ(q, k) = Σ_{p∈P(T)} γ(p, k)) ∧ " +
				"    (∀T:set(A). T ∈ O ⇒ Σ_{p∈P(T)} t(p) ≤ n) ∧ " +
				"    (∀T:set(A). T ∈ O ⇒ 36 * α * Σ_{p∈P(T)} σ(p) ≤ Σ_{q∈T} μ(q)) ∧ " +
				"    (∀T:set(A). ∀z:(C → num). " +
				"        T ∈ O ∧ z ∈ indexed_functions(P(T), λp:C. 0, λp:C. {j:num | j < v(p)}) ⇒ " +
				"        Σ_{q∈ξ(T, z)} μ'(q) = Σ_{p∈P(T)} m'(p, z(p))) ∧ " +
				"    (∀T:set(A). ∀z:(C → num). " +
				"        T ∈ O ∧ z ∈ indexed_functions(P(T), λp:C. 0, λp:C. {j:num | j < v(p)}) ⇒ " +
				"        Σ_{q∈ξ(T, z)} f'(q) = Σ_{p∈P(T)} (η(p) + ε(p, z(p)))) ∧ " +
				"    (∀k:num. ∀T:set(A). ∀z:(C → num). " +
				"        T ∈ O ∧ z ∈ indexed_functions(P(T), λp:C. 0, λp:C. {j:num | j < v(p)}) ∧ k < d + 4 ⇒ " +
				"        Σ_{q∈ξ(T, z)} χ'(q, k) = " +
				"        Σ_{p∈P(T)} disk_clip_tariff(d, γ(p), η(p), &m(p), &(«density»(α, K) * disk_low_shift(«low»(α, K, M) * (2 * w), ε(p, z(p)))), k)) ∧ " +
				"    (∀T:set(A). " +
				"        T ∈ O ⇒ finite(Λ(T)) ∧ card(Λ(T)) ≤ 2 ^ («wide»(K) * (2 * w) * Σ_{p∈P(T)} σ(p))) ∧ " +
				"    (∀T:set(A). T ∈ O ⇒ ω(T) = Σ_{ζ∈Λ(T)} Π_{p∈P(T)} φ(T, ζ, p)) ∧ " +
				"    (∀T:set(A). ∀z:(C → num). " +
				"        T ∈ O ∧ z ∈ indexed_functions(P(T), λp:C. 0, λp:C. {j:num | j < v(p)}) ⇒ " +
				"        ω'(ξ(T, z)) = Σ_{ζ∈Λ(T)} Π_{p∈P(T)} ψ(T, ζ, p, z(p))) ∧ " +
				"    (∀T:set(A). ∀ζ:E. ∀p:C. " +
				"        T ∈ O ∧ ζ ∈ Λ(T) ∧ p ∈ P(T) ⇒ " +
				"        |φ(T, ζ, p)| ≤ 2 ^ («factor»(K) * (2 * w)) ∧ " +
				"        real_of_int(φ(T, ζ, p)) = " +
				"        Σ_{j<v(p)} real_zpow(&2, ε(p, j)) * real_of_int(ψ(T, ζ, p, j))) ∧ " +
				"    (∀T:set(A). ∀ζ:E. ∀p:C. ∀j:num. " +
				"        T ∈ O ∧ ζ ∈ Λ(T) ∧ p ∈ P(T) ∧ j < v(p) ⇒ " +
				"        |ψ(T, ζ, p, j)| ≤ 2 ^ («factor»(K) * (2 * w))) ∧ " +
				"    (∀p:C. p ∈ X₀ ⇒ 0 < m(p) ∧ v(p) ≤ 2 ^ («factor»(K) * (2 * w))) ∧ " +
				"    (∀p:C. ∀j:num. p ∈ X₀ ∧ j < v(p) ⇒ -&(«low»(α, K, M) * (2 * w)) ≤ ε(p, j)) ∧ " +
				"    (∀p:C. ∀j:num. " +
				"        p ∈ X₀ ∧ j < v(p) ⇒ " +
				"        4 * α * m'(p, j) ≤ " +
				"        m(p) + " +
				"        4 * α * K * t(p) + " +
				"        36 * α * σ(p) + " +
				"        «damage»(α, K) * " +
				"        (disk_low_shift(«low»(α, K, M) * (2 * w), ε(p, j)) + " +
				"            disk_high_shift(«high»(α, K, M) * (2 * w), ε(p, j)))) ∧ " +
				"    disk_lies_over(d, " +
				"        O, " +
				"        f, " +
				"        χ, " +
				"        ω, " +
				"        ρ, " +
				"        «kit configurations»(n, X, y), " +
				"        X.exponent, " +
				"        X.charge, " +
				"        X.weight) ∧ " +
				"    (∀S:set(num). " +
				"        S ∈ «kit configurations»(n, X, y) ⇒ Σ_{q∈ρ(S)} μ(q) ≤ Σ_{j∈S} «q»(α, K) ^ X.heat(j)) ∧ " +
				"    disk_lies_over(d + 4, " +
				"        N, " +
				"        f', " +
				"        χ', " +
				"        ω', " +
				"        ρ', " +
				"        «kit configurations»(n, X', y), " +
				"        X'.exponent, " +
				"        X'.charge, " +
				"        X'.weight) ∧ " +
				"    (∀S:set(num). " +
				"        S ∈ «kit configurations»(n, X', y) ⇒ Σ_{j∈S} «q»(α, K) ^ X'.heat(j) ≤ Σ_{q∈ρ'(S)} μ'(q))"},
			{Name: "slab", Text: "λα K M w d n:num. " +
				"λX X':disk_slab_kit. " +
				"λy:(num → num). " +
				"∃O:set(set(A)). " +
				"∃N:set(set(B)). " +
				"∃R:set(A). " +
				"∃X₀:set(C). " +
				"∃Λ:(set(A) → set(E)). " +
				"∃π:(set(B) → set(A)). " +
				"∃P:(set(A) → set(C)). " +
				"∃ξ:(set(A) → (C → num) → set(B)). " +
				"∃ω:(set(A) → int). " +
				"∃ω':(set(B) → int). " +
				"∃φ:(set(A) → E → C → int). " +
				"∃ψ:(set(A) → E → C → num → int). " +
				"∃μ:(A → num). " +
				"∃μ':(B → num). " +
				"∃f:(A → int). " +
				"∃f':(B → int). " +
				"∃χ:(A → num → int). " +
				"∃χ':(B → num → int). " +
				"∃v:(C → num). " +
				"∃m:(C → num). " +
				"∃t:(C → num). " +
				"∃σ:(C → num). " +
				"∃m':(C → num → num). " +
				"∃η:(C → int). " +
				"∃ε:(C → num → int). " +
				"∃γ:(C → num → int). " +
				"∃ρ:(set(num) → set(A)). " +
				"∃ρ':(set(num) → set(B)). " +
				"    «slab data»(α, " +
				"        K, " +
				"        M, " +
				"        w, " +
				"        d, " +
				"        n, " +
				"        X, " +
				"        X', " +
				"        y, " +
				"        O, " +
				"        N, " +
				"        R, " +
				"        X₀, " +
				"        Λ, " +
				"        π, " +
				"        P, " +
				"        ξ, " +
				"        ω, " +
				"        ω', " +
				"        φ, " +
				"        ψ, " +
				"        μ, " +
				"        μ', " +
				"        f, " +
				"        f', " +
				"        χ, " +
				"        χ', " +
				"        v, " +
				"        m, " +
				"        t, " +
				"        σ, " +
				"        m', " +
				"        η, " +
				"        ε, " +
				"        γ, " +
				"        ρ, " +
				"        ρ')"},
			{Name: "slab 1", Text: "λα K M w d n:num. " +
				"λX X':disk_slab_kit. " +
				"λy:(num → num). " +
				"λO:set(set(A)). " +
				"λN:set(set(B)). " +
				"λR:set(A). " +
				"λX₀:set(C). " +
				"λΛ:(set(A) → set(E)). " +
				"∃π:(set(B) → set(A)). " +
				"∃P:(set(A) → set(C)). " +
				"∃ξ:(set(A) → (C → num) → set(B)). " +
				"∃ω:(set(A) → int). " +
				"∃ω':(set(B) → int). " +
				"∃φ:(set(A) → E → C → int). " +
				"∃ψ:(set(A) → E → C → num → int). " +
				"∃μ:(A → num). " +
				"∃μ':(B → num). " +
				"∃f:(A → int). " +
				"∃f':(B → int). " +
				"∃χ:(A → num → int). " +
				"∃χ':(B → num → int). " +
				"∃v:(C → num). " +
				"∃m:(C → num). " +
				"∃t:(C → num). " +
				"∃σ:(C → num). " +
				"∃m':(C → num → num). " +
				"∃η:(C → int). " +
				"∃ε:(C → num → int). " +
				"∃γ:(C → num → int). " +
				"∃ρ:(set(num) → set(A)). " +
				"∃ρ':(set(num) → set(B)). " +
				"    «slab data»(α, " +
				"        K, " +
				"        M, " +
				"        w, " +
				"        d, " +
				"        n, " +
				"        X, " +
				"        X', " +
				"        y, " +
				"        O, " +
				"        N, " +
				"        R, " +
				"        X₀, " +
				"        Λ, " +
				"        π, " +
				"        P, " +
				"        ξ, " +
				"        ω, " +
				"        ω', " +
				"        φ, " +
				"        ψ, " +
				"        μ, " +
				"        μ', " +
				"        f, " +
				"        f', " +
				"        χ, " +
				"        χ', " +
				"        v, " +
				"        m, " +
				"        t, " +
				"        σ, " +
				"        m', " +
				"        η, " +
				"        ε, " +
				"        γ, " +
				"        ρ, " +
				"        ρ')"},
			{Name: "slab 2", Text: "λα K M w d n:num. " +
				"λX X':disk_slab_kit. " +
				"λy:(num → num). " +
				"λO:set(set(A)). " +
				"λN:set(set(B)). " +
				"λR:set(A). " +
				"λX₀:set(C). " +
				"λΛ:(set(A) → set(E)). " +
				"λπ:(set(B) → set(A)). " +
				"λP:(set(A) → set(C)). " +
				"λξ:(set(A) → (C → num) → set(B)). " +
				"λω:(set(A) → int). " +
				"λω':(set(B) → int). " +
				"∃φ:(set(A) → E → C → int). " +
				"∃ψ:(set(A) → E → C → num → int). " +
				"∃μ:(A → num). " +
				"∃μ':(B → num). " +
				"∃f:(A → int). " +
				"∃f':(B → int). " +
				"∃χ:(A → num → int). " +
				"∃χ':(B → num → int). " +
				"∃v:(C → num). " +
				"∃m:(C → num). " +
				"∃t:(C → num). " +
				"∃σ:(C → num). " +
				"∃m':(C → num → num). " +
				"∃η:(C → int). " +
				"∃ε:(C → num → int). " +
				"∃γ:(C → num → int). " +
				"∃ρ:(set(num) → set(A)). " +
				"∃ρ':(set(num) → set(B)). " +
				"    «slab data»(α, " +
				"        K, " +
				"        M, " +
				"        w, " +
				"        d, " +
				"        n, " +
				"        X, " +
				"        X', " +
				"        y, " +
				"        O, " +
				"        N, " +
				"        R, " +
				"        X₀, " +
				"        Λ, " +
				"        π, " +
				"        P, " +
				"        ξ, " +
				"        ω, " +
				"        ω', " +
				"        φ, " +
				"        ψ, " +
				"        μ, " +
				"        μ', " +
				"        f, " +
				"        f', " +
				"        χ, " +
				"        χ', " +
				"        v, " +
				"        m, " +
				"        t, " +
				"        σ, " +
				"        m', " +
				"        η, " +
				"        ε, " +
				"        γ, " +
				"        ρ, " +
				"        ρ')"},
			{Name: "slab 3", Text: "λα K M w d n:num. " +
				"λX X':disk_slab_kit. " +
				"λy:(num → num). " +
				"λO:set(set(A)). " +
				"λN:set(set(B)). " +
				"λR:set(A). " +
				"λX₀:set(C). " +
				"λΛ:(set(A) → set(E)). " +
				"λπ:(set(B) → set(A)). " +
				"λP:(set(A) → set(C)). " +
				"λξ:(set(A) → (C → num) → set(B)). " +
				"λω:(set(A) → int). " +
				"λω':(set(B) → int). " +
				"λφ:(set(A) → E → C → int). " +
				"λψ:(set(A) → E → C → num → int). " +
				"λμ:(A → num). " +
				"λμ':(B → num). " +
				"λf:(A → int). " +
				"∃f':(B → int). " +
				"∃χ:(A → num → int). " +
				"∃χ':(B → num → int). " +
				"∃v:(C → num). " +
				"∃m:(C → num). " +
				"∃t:(C → num). " +
				"∃σ:(C → num). " +
				"∃m':(C → num → num). " +
				"∃η:(C → int). " +
				"∃ε:(C → num → int). " +
				"∃γ:(C → num → int). " +
				"∃ρ:(set(num) → set(A)). " +
				"∃ρ':(set(num) → set(B)). " +
				"    «slab data»(α, " +
				"        K, " +
				"        M, " +
				"        w, " +
				"        d, " +
				"        n, " +
				"        X, " +
				"        X', " +
				"        y, " +
				"        O, " +
				"        N, " +
				"        R, " +
				"        X₀, " +
				"        Λ, " +
				"        π, " +
				"        P, " +
				"        ξ, " +
				"        ω, " +
				"        ω', " +
				"        φ, " +
				"        ψ, " +
				"        μ, " +
				"        μ', " +
				"        f, " +
				"        f', " +
				"        χ, " +
				"        χ', " +
				"        v, " +
				"        m, " +
				"        t, " +
				"        σ, " +
				"        m', " +
				"        η, " +
				"        ε, " +
				"        γ, " +
				"        ρ, " +
				"        ρ')"},
			{Name: "slab 4", Text: "λα K M w d n:num. " +
				"λX X':disk_slab_kit. " +
				"λy:(num → num). " +
				"λO:set(set(A)). " +
				"λN:set(set(B)). " +
				"λR:set(A). " +
				"λX₀:set(C). " +
				"λΛ:(set(A) → set(E)). " +
				"λπ:(set(B) → set(A)). " +
				"λP:(set(A) → set(C)). " +
				"λξ:(set(A) → (C → num) → set(B)). " +
				"λω:(set(A) → int). " +
				"λω':(set(B) → int). " +
				"λφ:(set(A) → E → C → int). " +
				"λψ:(set(A) → E → C → num → int). " +
				"λμ:(A → num). " +
				"λμ':(B → num). " +
				"λf:(A → int). " +
				"λf':(B → int). " +
				"λχ:(A → num → int). " +
				"λχ':(B → num → int). " +
				"λv:(C → num). " +
				"λm:(C → num). " +
				"∃t:(C → num). " +
				"∃σ:(C → num). " +
				"∃m':(C → num → num). " +
				"∃η:(C → int). " +
				"∃ε:(C → num → int). " +
				"∃γ:(C → num → int). " +
				"∃ρ:(set(num) → set(A)). " +
				"∃ρ':(set(num) → set(B)). " +
				"    «slab data»(α, " +
				"        K, " +
				"        M, " +
				"        w, " +
				"        d, " +
				"        n, " +
				"        X, " +
				"        X', " +
				"        y, " +
				"        O, " +
				"        N, " +
				"        R, " +
				"        X₀, " +
				"        Λ, " +
				"        π, " +
				"        P, " +
				"        ξ, " +
				"        ω, " +
				"        ω', " +
				"        φ, " +
				"        ψ, " +
				"        μ, " +
				"        μ', " +
				"        f, " +
				"        f', " +
				"        χ, " +
				"        χ', " +
				"        v, " +
				"        m, " +
				"        t, " +
				"        σ, " +
				"        m', " +
				"        η, " +
				"        ε, " +
				"        γ, " +
				"        ρ, " +
				"        ρ')"},
			{Name: "slab 5", Text: "λα K M w d n:num. " +
				"λX X':disk_slab_kit. " +
				"λy:(num → num). " +
				"λO:set(set(A)). " +
				"λN:set(set(B)). " +
				"λR:set(A). " +
				"λX₀:set(C). " +
				"λΛ:(set(A) → set(E)). " +
				"λπ:(set(B) → set(A)). " +
				"λP:(set(A) → set(C)). " +
				"λξ:(set(A) → (C → num) → set(B)). " +
				"λω:(set(A) → int). " +
				"λω':(set(B) → int). " +
				"λφ:(set(A) → E → C → int). " +
				"λψ:(set(A) → E → C → num → int). " +
				"λμ:(A → num). " +
				"λμ':(B → num). " +
				"λf:(A → int). " +
				"λf':(B → int). " +
				"λχ:(A → num → int). " +
				"λχ':(B → num → int). " +
				"λv:(C → num). " +
				"λm:(C → num). " +
				"λt:(C → num). " +
				"λσ:(C → num). " +
				"λm':(C → num → num). " +
				"λη:(C → int). " +
				"λε:(C → num → int). " +
				"∃γ:(C → num → int). " +
				"∃ρ:(set(num) → set(A)). " +
				"∃ρ':(set(num) → set(B)). " +
				"    «slab data»(α, " +
				"        K, " +
				"        M, " +
				"        w, " +
				"        d, " +
				"        n, " +
				"        X, " +
				"        X', " +
				"        y, " +
				"        O, " +
				"        N, " +
				"        R, " +
				"        X₀, " +
				"        Λ, " +
				"        π, " +
				"        P, " +
				"        ξ, " +
				"        ω, " +
				"        ω', " +
				"        φ, " +
				"        ψ, " +
				"        μ, " +
				"        μ', " +
				"        f, " +
				"        f', " +
				"        χ, " +
				"        χ', " +
				"        v, " +
				"        m, " +
				"        t, " +
				"        σ, " +
				"        m', " +
				"        η, " +
				"        ε, " +
				"        γ, " +
				"        ρ, " +
				"        ρ')"},
		},
	}, func(
		arg *Argument,
		K, M, α, w, Q, D, H *Expr[Nat],
		positive, shrink, wide, quota, deep Fact,
		I *Expr[Set[Nat]],
		s *Arrow[Nat, Nat],
		terminal Fact,
		G *Expr[disk_knit.DiskGate],
		Φ, Φʹ *Arrow[Nat, disk_knit.DiskSlabKit],
		slabRounds Fact,
		J *Expr[Set[Nat]],
		finite Fact,
		a *Arrow[Nat, Nat],
		image, terminals Fact,
		x *Expr[Fun2[Nat, Nat, Nat]],
		bits Fact,
		b *Expr[Int],
		budget Fact,
	) {
		inside := arg.Have(
			"a slab that occurs in the bundle is a slab of I",
			"∀i:num. i ∈ J ⇒ a(i) ∈ I",
			BySets(image))
		occupied := arg.Have(
			"so it has at least one terminal",
			"∀i:num. i ∈ J ⇒ 0 < s(a(i))",
			By(inside, terminal))
		slabs := arg.Have(
			"and at the bit input of the occurrence its two kits lie over structural configurations",
			"∀i:num. i ∈ J ⇒ «slab»(α, K, M, w, G.size, s(a(i)), Φ(a(i)), Φ'(a(i)), x(i))",
			By(slabRounds, inside, bits))
		O, N, R, X, Λ, first := arg.Unpack5As[Fun[Nat, Set[Set[A]]], Fun[Nat, Set[Set[B]]], Fun[Nat, Set[A]], Fun[Nat, Set[C]], Fun2[Nat, Set[A], Set[E]]](
			GroupPremises(
				slabs,
				At(
					functions.ChooseFiveOn,
					arg.TermAs[Fun3[Nat, Set[Set[A]], Set[Set[B]], Fun3[Set[A], Set[C], Fun[Set[A], Set[E]], Bool]]](
						"λi:num. λO:set(set(A)). λN:set(set(B)). λR:set(A). λX₀:set(C). λΛ:(set(A) → set(E)). "+
							"    «slab 1»(α, K, M, w, G.size, s(a(i)), Φ(a(i)), Φ'(a(i)), x(i), O, N, R, X₀, Λ)"),
					J)),
			"O", "N", "R", "X", "Λ")
		π, P, ξ, ω, ωʹ, second := arg.Unpack5As[Fun2[Nat, Set[B], Set[A]], Fun2[Nat, Set[A], Set[C]], Fun3[Nat, Set[A], Fun[C, Nat], Set[B]], Fun2[Nat, Set[A], Int], Fun2[Nat, Set[B], Int]](
			GroupPremises(
				first,
				At(
					functions.ChooseFiveOn,
					arg.TermAs[Fun3[Nat, Fun[Set[B], Set[A]], Fun[Set[A], Set[C]], Fun3[Fun2[Set[A], Fun[C, Nat], Set[B]], Fun[Set[A], Int], Fun[Set[B], Int], Bool]]](
						"λi:num. "+
							"λπ:(set(B) → set(A)). "+
							"λP:(set(A) → set(C)). "+
							"λξ:(set(A) → (C → num) → set(B)). "+
							"λω:(set(A) → int). "+
							"λω':(set(B) → int). "+
							"    «slab 2»(α, "+
							"        K, "+
							"        M, "+
							"        w, "+
							"        G.size, "+
							"        s(a(i)), "+
							"        Φ(a(i)), "+
							"        Φ'(a(i)), "+
							"        x(i), "+
							"        O(i), "+
							"        N(i), "+
							"        R(i), "+
							"        X(i), "+
							"        Λ(i), "+
							"        π, "+
							"        P, "+
							"        ξ, "+
							"        ω, "+
							"        ω')"),
					J)),
			"π", "P", "ξ", "ω", "ω'")
		φ, ψ, μ, μʹ, f, third := arg.Unpack5As[Fun[Nat, Fun3[Set[A], E, C, Int]], Fun2[Nat, Set[A], Fun3[E, C, Nat, Int]], Fun2[Nat, A, Nat], Fun2[Nat, B, Nat], Fun2[Nat, A, Int]](
			GroupPremises(
				second,
				At(
					functions.ChooseFiveOn,
					arg.TermAs[Fun3[Nat, Fun3[Set[A], E, C, Int], Fun[Set[A], Fun3[E, C, Nat, Int]], Fun3[Fun[A, Nat], Fun[B, Nat], Fun[A, Int], Bool]]](
						"λi:num. "+
							"λφ:(set(A) → E → C → int). "+
							"λψ:(set(A) → E → C → num → int). "+
							"λμ:(A → num). "+
							"λμ':(B → num). "+
							"λf:(A → int). "+
							"    «slab 3»(α, "+
							"        K, "+
							"        M, "+
							"        w, "+
							"        G.size, "+
							"        s(a(i)), "+
							"        Φ(a(i)), "+
							"        Φ'(a(i)), "+
							"        x(i), "+
							"        O(i), "+
							"        N(i), "+
							"        R(i), "+
							"        X(i), "+
							"        Λ(i), "+
							"        π(i), "+
							"        P(i), "+
							"        ξ(i), "+
							"        ω(i), "+
							"        ω'(i), "+
							"        φ, "+
							"        ψ, "+
							"        μ, "+
							"        μ', "+
							"        f)"),
					J)),
			"φ", "ψ", "μ", "μ'", "f")
		fʹ, χ, χʹ, v, m, fourth := arg.Unpack5As[Fun2[Nat, B, Int], Fun3[Nat, A, Nat, Int], Fun3[Nat, B, Nat, Int], Fun2[Nat, C, Nat], Fun2[Nat, C, Nat]](
			GroupPremises(
				third,
				At(
					functions.ChooseFiveOn,
					arg.TermAs[Fun3[Nat, Fun[B, Int], Fun2[A, Nat, Int], Fun3[Fun2[B, Nat, Int], Fun[C, Nat], Fun[C, Nat], Bool]]](
						"λi:num. λf':(B → int). λχ:(A → num → int). λχ':(B → num → int). λv:(C → num). λm:(C → num). "+
							"    «slab 4»(α, "+
							"        K, "+
							"        M, "+
							"        w, "+
							"        G.size, "+
							"        s(a(i)), "+
							"        Φ(a(i)), "+
							"        Φ'(a(i)), "+
							"        x(i), "+
							"        O(i), "+
							"        N(i), "+
							"        R(i), "+
							"        X(i), "+
							"        Λ(i), "+
							"        π(i), "+
							"        P(i), "+
							"        ξ(i), "+
							"        ω(i), "+
							"        ω'(i), "+
							"        φ(i), "+
							"        ψ(i), "+
							"        μ(i), "+
							"        μ'(i), "+
							"        f(i), "+
							"        f', "+
							"        χ, "+
							"        χ', "+
							"        v, "+
							"        m)"),
					J)),
			"f'", "χ", "χ'", "v", "m")
		t, σ, mʹ, η, ε, fifth := arg.Unpack5As[Fun2[Nat, C, Nat], Fun2[Nat, C, Nat], Fun3[Nat, C, Nat, Nat], Fun2[Nat, C, Int], Fun3[Nat, C, Nat, Int]](
			GroupPremises(
				fourth,
				At(
					functions.ChooseFiveOn,
					arg.TermAs[Fun3[Nat, Fun[C, Nat], Fun[C, Nat], Fun3[Fun2[C, Nat, Nat], Fun[C, Int], Fun2[C, Nat, Int], Bool]]](
						"λi:num. λt:(C → num). λσ:(C → num). λm':(C → num → num). λη:(C → int). λε:(C → num → int). "+
							"    «slab 5»(α, "+
							"        K, "+
							"        M, "+
							"        w, "+
							"        G.size, "+
							"        s(a(i)), "+
							"        Φ(a(i)), "+
							"        Φ'(a(i)), "+
							"        x(i), "+
							"        O(i), "+
							"        N(i), "+
							"        R(i), "+
							"        X(i), "+
							"        Λ(i), "+
							"        π(i), "+
							"        P(i), "+
							"        ξ(i), "+
							"        ω(i), "+
							"        ω'(i), "+
							"        φ(i), "+
							"        ψ(i), "+
							"        μ(i), "+
							"        μ'(i), "+
							"        f(i), "+
							"        f'(i), "+
							"        χ(i), "+
							"        χ'(i), "+
							"        v(i), "+
							"        m(i), "+
							"        t, "+
							"        σ, "+
							"        m', "+
							"        η, "+
							"        ε)"),
					J)),
			"t", "σ", "m'", "η", "ε")
		γ, ρ, ρʹ, sixth := arg.Unpack3As[Fun3[Nat, C, Nat, Int], Fun2[Nat, Set[Nat], Set[A]], Fun2[Nat, Set[Nat], Set[B]]](
			GroupPremises(
				fifth,
				At(
					functions.ChooseThreeOn,
					arg.TermAs[Fun3[Nat, Fun2[C, Nat, Int], Fun[Set[Nat], Set[A]], Fun[Fun[Set[Nat], Set[B]], Bool]]](
						"λi:num. λγ:(C → num → int). λρ:(set(num) → set(A)). λρ':(set(num) → set(B)). "+
							"    «slab data»(α, "+
							"        K, "+
							"        M, "+
							"        w, "+
							"        G.size, "+
							"        s(a(i)), "+
							"        Φ(a(i)), "+
							"        Φ'(a(i)), "+
							"        x(i), "+
							"        O(i), "+
							"        N(i), "+
							"        R(i), "+
							"        X(i), "+
							"        Λ(i), "+
							"        π(i), "+
							"        P(i), "+
							"        ξ(i), "+
							"        ω(i), "+
							"        ω'(i), "+
							"        φ(i), "+
							"        ψ(i), "+
							"        μ(i), "+
							"        μ'(i), "+
							"        f(i), "+
							"        f'(i), "+
							"        χ(i), "+
							"        χ'(i), "+
							"        v(i), "+
							"        m(i), "+
							"        t(i), "+
							"        σ(i), "+
							"        m'(i), "+
							"        η(i), "+
							"        ε(i), "+
							"        γ, "+
							"        ρ, "+
							"        ρ')"),
					J)),
			"γ", "ρ", "ρ'")
		arg.Show(
			"the round on a bundle whose occurrences carry these structural data",
			By(
				positive,
				shrink,
				wide,
				quota,
				deep,
				finite,
				occupied,
				terminals,
				sixth,
				budget,
				At(
					KitStructuredBundle,
					K,
					M,
					α,
					w,
					Q,
					D,
					H,
					s,
					G,
					Φ,
					Φʹ,
					J,
					a,
					x,
					b,
					O,
					N,
					R,
					X,
					Λ,
					π,
					P,
					ξ,
					ω,
					ωʹ,
					φ,
					ψ,
					μ,
					μʹ,
					f,
					fʹ,
					χ,
					χʹ,
					v,
					m,
					t,
					σ,
					mʹ,
					η,
					ε,
					γ,
					ρ,
					ρʹ)))
	}),
})}
