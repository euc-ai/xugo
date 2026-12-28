package disk_compression

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/disk_compression/catalog_round"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/disk_compression/disk_bundle_round"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/disk_compression/disk_knit"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/disk_compression/slab_round"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/registry"
)

// KitPatchRound — the round on a family of kits past a patch width: when every part of at most K
// vertices expands, from the width W on, into connected alternatives with exponents in the
// windows of the schedule, kits that are well at a width w with W at most 2w, a cap Z and an area
// A are replaced by kits that are well at 16384w, (K + 2)Z and 36A under four more gate
// coordinates, the bundle sums agreeing within 2^(-2Q) modulo 2 and the new tuples keeping the
// budget. KitSlabRound gives each slab of I a kit that renews it, one choice over the slabs makes
// the new kits a function of the slab (functions.ChooseOn), the gate is the old one followed by
// the clip's four coordinates, which ClipGateBounds bounds by the depth, and on a bundle
// KitSlabsBundle compares the two sums.
var KitPatchRound = kitPatchRoundThm{family.Add(registry.ProofEntry{
	Name: "KitPatchRound",
	Key:  "prop_92d0b65179a6efe3",
	Reading: "KitRound with its window constant M and patch width W as binders: the " +
		"patch expansion at the windows «low» and «high» of the schedule at α, K and M " +
		"is what ConnectedAlternatives concludes past its width, and the crossing rule " +
		"enters through it alone. The other hypotheses and the conclusion are KitRound's.",
	Build: family.Theorem(Statement{
		Binders: "∀K M α W E w Z A Q D H:num. " +
			"∀I:set(num). " +
			"∀s:(num → num). " +
			"∀G:disk_gate. " +
			"∀Φ:(num → disk_slab_kit).",
		Hypotheses: []string{
			"0 < K",
			"2 ≤ α",
			"disk_patch_expands(K, M, «low»(α, K, M), «high»(α, K, M), W)",
			"∃f:(num → num → (num → num) → (num → num) → (num → num) → bool). ∃ρ:(num → num). " +
				"    port_scheme(36 * α, K, A, (A + 2) ^ E, f, ρ)",
			"4 * α * K * H ≤ Q",
			"36 * K ≤ w",
			"«buffer»(α, K, M, w) ≤ Z",
			"«depth»(α, K, M, w, Q) ≤ D",
			"«overhead»(K, E, A, Z, G.size + 1) ≤ 2 ^ w",
			"W ≤ 2 * w",
			"disk_gate_bounded(D, G)",
			"∀q:num. q ∈ I ⇒ disk_slab_kit_well(K, s(q), w, Z, A, Φ(q))",
		},
		Conclusion: "∃G':disk_gate. ∃Φ':(num → disk_slab_kit). " +
			"    «round output»(α, K, w, Z, A, Q, D, H, I, s, G, Φ, G', Φ')",
		Abbrev: Abbrev{
			{Name: "slab", Text: "λα K M w d n:num. " +
				"λX X':disk_slab_kit. " +
				"λy:(num → num). " +
				"∃O:set(set(A)). " +
				"∃Q:set(set(B)). " +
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
				"∃v m t s:(C → num). " +
				"∃m':(C → num → num). " +
				"∃η:(C → int). " +
				"∃ε γ:(C → num → int). " +
				"∃Φ:(set(num) → set(A)). " +
				"∃Φ':(set(num) → set(B)). " +
				"    (finite(R) ∧ card(R) < 2 ^ w) ∧ " +
				"    (∀q:A. q ∈ R ⇒ 0 < μ(q)) ∧ " +
				"    finite(Q) ∧ " +
				"    (∀S:set(B). S ∈ Q ⇒ π(S) ∈ O) ∧ " +
				"    (∀T:set(A). T ∈ O ⇒ T ⊆ R ∧ finite(P(T)) ∧ P(T) ⊆ X₀) ∧ " +
				"    (∀T:set(A). " +
				"        T ∈ O ⇒ " +
				"        bijective_on(indexed_functions(P(T), λx:C. 0, λx:C. {j:num | j < v(x)}), " +
				"            {S:set(B) | S ∈ Q ∧ π(S) = T}, " +
				"            ξ(T))) ∧ " +
				"    (∀T:set(A). T ∈ O ⇒ Σ_{q∈T} μ(q) = Σ_{x∈P(T)} m(x)) ∧ " +
				"    (∀T:set(A). T ∈ O ⇒ Σ_{q∈T} f(q) = Σ_{x∈P(T)} η(x)) ∧ " +
				"    (∀k:num. ∀T:set(A). T ∈ O ∧ k < d ⇒ Σ_{q∈T} χ(q, k) = Σ_{x∈P(T)} γ(x, k)) ∧ " +
				"    (∀T:set(A). T ∈ O ⇒ Σ_{x∈P(T)} t(x) ≤ n) ∧ " +
				"    (∀T:set(A). T ∈ O ⇒ 36 * α * Σ_{x∈P(T)} s(x) ≤ Σ_{q∈T} μ(q)) ∧ " +
				"    (∀T:set(A). ∀z:(C → num). " +
				"        T ∈ O ∧ z ∈ indexed_functions(P(T), λx:C. 0, λx:C. {j:num | j < v(x)}) ⇒ " +
				"        Σ_{q∈ξ(T, z)} μ'(q) = Σ_{x∈P(T)} m'(x, z(x))) ∧ " +
				"    (∀T:set(A). ∀z:(C → num). " +
				"        T ∈ O ∧ z ∈ indexed_functions(P(T), λx:C. 0, λx:C. {j:num | j < v(x)}) ⇒ " +
				"        Σ_{q∈ξ(T, z)} f'(q) = Σ_{x∈P(T)} (η(x) + ε(x, z(x)))) ∧ " +
				"    (∀k:num. ∀T:set(A). ∀z:(C → num). " +
				"        T ∈ O ∧ z ∈ indexed_functions(P(T), λx:C. 0, λx:C. {j:num | j < v(x)}) ∧ k < d + 4 ⇒ " +
				"        Σ_{q∈ξ(T, z)} χ'(q, k) = " +
				"        Σ_{x∈P(T)} disk_clip_tariff(d, γ(x), η(x), &m(x), &(«density»(α, K) * disk_low_shift(«low»(α, K, M) * (2 * w), ε(x, z(x)))), k)) ∧ " +
				"    (∀T:set(A). " +
				"        T ∈ O ⇒ finite(Λ(T)) ∧ card(Λ(T)) ≤ 2 ^ («wide»(K) * (2 * w) * Σ_{x∈P(T)} s(x))) ∧ " +
				"    (∀T:set(A). T ∈ O ⇒ ω(T) = Σ_{ζ∈Λ(T)} Π_{x∈P(T)} φ(T, ζ, x)) ∧ " +
				"    (∀T:set(A). ∀z:(C → num). " +
				"        T ∈ O ∧ z ∈ indexed_functions(P(T), λx:C. 0, λx:C. {j:num | j < v(x)}) ⇒ " +
				"        ω'(ξ(T, z)) = Σ_{ζ∈Λ(T)} Π_{x∈P(T)} ψ(T, ζ, x, z(x))) ∧ " +
				"    (∀T:set(A). ∀ζ:E. ∀x:C. " +
				"        T ∈ O ∧ ζ ∈ Λ(T) ∧ x ∈ P(T) ⇒ " +
				"        |φ(T, ζ, x)| ≤ 2 ^ («factor»(K) * (2 * w)) ∧ " +
				"        real_of_int(φ(T, ζ, x)) = " +
				"        Σ_{j<v(x)} real_zpow(&2, ε(x, j)) * real_of_int(ψ(T, ζ, x, j))) ∧ " +
				"    (∀T:set(A). ∀ζ:E. ∀x:C. ∀j:num. " +
				"        T ∈ O ∧ ζ ∈ Λ(T) ∧ x ∈ P(T) ∧ j < v(x) ⇒ " +
				"        |ψ(T, ζ, x, j)| ≤ 2 ^ («factor»(K) * (2 * w))) ∧ " +
				"    (∀x:C. x ∈ X₀ ⇒ 0 < m(x) ∧ v(x) ≤ 2 ^ («factor»(K) * (2 * w))) ∧ " +
				"    (∀x:C. ∀j:num. x ∈ X₀ ∧ j < v(x) ⇒ -&(«low»(α, K, M) * (2 * w)) ≤ ε(x, j)) ∧ " +
				"    (∀x:C. ∀j:num. " +
				"        x ∈ X₀ ∧ j < v(x) ⇒ " +
				"        4 * α * m'(x, j) ≤ " +
				"        m(x) + " +
				"        4 * α * K * t(x) + " +
				"        36 * α * s(x) + " +
				"        «damage»(α, K) * " +
				"        (disk_low_shift(«low»(α, K, M) * (2 * w), ε(x, j)) + " +
				"            disk_high_shift(«high»(α, K, M) * (2 * w), ε(x, j)))) ∧ " +
				"    disk_lies_over(d, " +
				"        O, " +
				"        f, " +
				"        χ, " +
				"        ω, " +
				"        Φ, " +
				"        «kit configurations»(n, X, y), " +
				"        X.exponent, " +
				"        X.charge, " +
				"        X.weight) ∧ " +
				"    (∀S:set(num). " +
				"        S ∈ «kit configurations»(n, X, y) ⇒ Σ_{q∈Φ(S)} μ(q) ≤ Σ_{j∈S} «q»(α, K) ^ X.heat(j)) ∧ " +
				"    disk_lies_over(d + 4, " +
				"        Q, " +
				"        f', " +
				"        χ', " +
				"        ω', " +
				"        Φ', " +
				"        «kit configurations»(n, X', y), " +
				"        X'.exponent, " +
				"        X'.charge, " +
				"        X'.weight) ∧ " +
				"    (∀S:set(num). " +
				"        S ∈ «kit configurations»(n, X', y) ⇒ Σ_{j∈S} «q»(α, K) ^ X'.heat(j) ≤ Σ_{q∈Φ'(S)} μ'(q))"},
			{Name: "slab rounds", Text: "λα K M w d n:num. λX X':disk_slab_kit. λy:(num → num). " +
				"    «slab»⟨ " +
				"        A:port_environment(tile_label(prod(num, prod(num, prod(num, prod(int, num → int)))))), " +
				"        B:prod(prod(set(port_environment( " +
				"                        tile_label(prod(num, prod(num, prod(num, prod(int, num → int))))))), " +
				"                num), " +
				"            num), " +
				"        C:set(port_environment( " +
				"                tile_label(prod(num, prod(num, prod(num, prod(int, num → int))))))), " +
				"        E:prod(set(port_environment( " +
				"                    tile_label(prod(num, prod(num, prod(num, prod(int, num → int))))))), " +
				"            num) → " +
				"        num⟩(α, K, M, w, d, n, X, X', y)"},
			{Name: "renews", Text: "λq:num. λX':disk_slab_kit. " +
				"    disk_slab_kit_well(K, s(q), 16384 * w, (K + 2) * Z, 36 * A, X') ∧ " +
				"    (∀y:(num → num). " +
				"        (∀k:num. k < s(q) ⇒ y(k) < 2) ⇒ «slab rounds»(α, K, M, w, G.size, s(q), Φ(q), X', y))"},
		},
	}, func(
		arg *Argument,
		K, M, α, W, E, w, Z, A, Q, D, H *Expr[Nat],
		I *Expr[Set[Nat]],
		s *Arrow[Nat, Nat],
		G *Expr[disk_knit.DiskGate],
		Φ *Arrow[Nat, disk_knit.DiskSlabKit],
		positive, shrink, patch, scheme, quota, wide, buffer, depth, overhead, width, bounded, wells Fact,
	) {
		slabs := arg.Have(
			"every slab of I has a kit that renews it",
			"∀q:num. q ∈ I ⇒ ∃X':disk_slab_kit. «renews»(q, X')",
			Derive(func(b *Argument) {
				q := b.FixAs[Nat]("q")
				inI := b.Assume()
				b.Show(
					"the round on one slab gives the kit (KitSlabRound)",
					By(
						positive,
						shrink,
						patch,
						scheme,
						wide,
						buffer,
						overhead,
						width,
						GroupPremises(inI, wells.At(q)),
						At(
							slab_round.KitSlabRound,
							K,
							M,
							α,
							W,
							E,
							w,
							Z,
							A,
							b.TermAs[Nat]("G.size"),
							s.Apply(q),
							Φ.Apply(q))))
			}))
		Φʹ, kits := arg.Unpack(
			GroupPremises(
				slabs, At(functions.ChooseOn, arg.Term("λq:num. λX':disk_slab_kit. «renews»(q, X')"), I)),
			"Φ'")
		Gʹ := arg.Term("disk_clip_gate(G, Q, «low»(α, K, M) * (2 * w) * Q)")
		lowPositive := arg.Have(
			"the low window is positive",
			"0 < «low»(α, K, M)",
			ByArith())
		widthPositive := arg.Have(
			"and so is the doubled width",
			"0 < 2 * w",
			ByArith(positive, wide))
		terminals := arg.Have(
			"every slab has a terminal",
			"∀q:num. q ∈ I ⇒ 0 < s(q)",
			arg.ForEach(func(q *Expr[Nat]) Action {
				return By(wells.At(q), At(disk_knit.DiskSlabKitWellTerminals, K, s.Apply(q), w, Z, A, Φ.Apply(q)))
			}))
		arg.Take(Gʹ)
		arg.Take(Φʹ)
		arg.Show(
			"the clipped gate and the chosen kits serve",
			SplitConjAll(
				Case(
					"the clip appends four coordinates",
					Simp(
						Fwd(catalog_round.DiskClipGateDef),
						Fwd(disk_knit.DiskGateAppendDef),
						disk_knit.DiskGateData.Parts),
					ByArith()),
				Case(
					"the clipped gate stays bounded by the depth",
					By(
						bounded,
						lowPositive,
						widthPositive,
						depth,
						At(
							catalog_round.ClipGateBounds,
							G,
							D,
							arg.TermAs[Nat]("«low»(α, K, M)"),
							arg.TermAs[Nat]("2 * w"),
							Q))),
				Case(
					"the chosen kits are well",
					By(kits)),
				Case(
					"on a bundle the two sums agree and the new tuples keep the budget",
					Derive(func(p *Argument) {
						J := p.FixAs[Set[Nat]]("J")
						a := p.FixAs[Fun[Nat, Nat]]("a")
						x := p.FixAs[Fun2[Nat, Nat, Nat]]("x")
						b := p.FixAs[Int]("b")
						bundle := p.Assume()
						p.Show(
							"by the round on a bundle whose slabs have had theirs (KitSlabsBundle)",
							By(
								positive,
								shrink,
								wide,
								quota,
								depth,
								terminals,
								kits,
								bundle,
								At(
									disk_bundle_round.KitSlabsBundle,
									K,
									M,
									α,
									w,
									Q,
									D,
									H,
									I,
									s,
									G,
									Φ,
									Φʹ,
									J,
									a,
									x,
									b)))
					}))))
	}),
})}
