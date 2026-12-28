package disk_bundle_round

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/disk_compression/catalog_round"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/disk_compression/disk_knit"
	"github.com/euc-ai/xugo/library/proofs/iterate/nat/nat_sum"
	"github.com/euc-ai/xugo/library/registry"
)

// KitStructuredBundle — the round on a bundle whose occurrences carry their structural data: when
// at every occurrence i of J the old and the new kit of the slab a(i) lie, at the input x(i), over
// the structural configurations O(i) and N(i) with the data «slab data» lists, then on a bundle
// within the terminal budget H whose tuples the gate G accepts have volume at most Q, the bundle
// sum of the old kits at G and that of the new kits at the gate clipped at the quota Q agree
// within 2^(-2Q) modulo 2, and every tuple the clipped gate accepts has α times its volume at
// most Q and an exponent at least −D. BundleRound at the quota Q, the patch width 2w, the record
// width w, the label width «wide»·2w, the damage, the floor «low» and the factor «factor» is the
// round on the structural configurations once its budget holds, and KitBundleRound reads it on
// the kits; its hypotheses that name an occurrence are the clauses of «slab data» with the
// occurrence in front, a bundle has at most as many occurrences as terminals, at most H ≤ Q, and
// the rest is arithmetic on the constants of the schedule.
var KitStructuredBundle = kitStructuredBundleThm{family.Add(registry.ProofEntry{
	Name: "KitStructuredBundle",
	Key:  "prop_a30833f0e4de8c6e",
	Reading: "The slabs have s terminals and the old and the new kits Φ and Φ', the bundle (J, a, " +
		"x, b) is KitRound's, and every slab that occurs has at least one terminal. At the occurrence " +
		"i, O(i) and N(i) are the old and the new structural configurations, sets of records of R(i) " +
		"and of new records, and the other families are the data of BundleRound there: the " +
		"descriptors X(i) with the parts P(i) and the expansions ξ(i), the labels Λ(i), the weights " +
		"ω(i) and ω'(i) with their factors φ(i) and ψ(i), the volumes, exponents and gate charges of " +
		"the records and of the descriptors, and the maps ρ(i) and ρ'(i) from the configurations of " +
		"the two kits. «slab data» is the body of KitSlabRound's «slab» at given structural data.",
	Build: family.Theorem(Statement{
		Binders: "∀K M α w Q D H:num. " +
			"∀s:(num → num). " +
			"∀G:disk_gate. " +
			"∀Φ Φ':(num → disk_slab_kit). " +
			"∀J:set(num). " +
			"∀a:(num → num). " +
			"∀x:(num → num → num). " +
			"∀b:int. " +
			"∀O:(num → set(set(A))). " +
			"∀N:(num → set(set(B))). " +
			"∀R:(num → set(A)). " +
			"∀X:(num → set(C)). " +
			"∀Λ:(num → set(A) → set(E)). " +
			"∀π:(num → set(B) → set(A)). " +
			"∀P:(num → set(A) → set(C)). " +
			"∀ξ:(num → set(A) → (C → num) → set(B)). " +
			"∀ω:(num → set(A) → int). " +
			"∀ω':(num → set(B) → int). " +
			"∀φ:(num → set(A) → E → C → int). " +
			"∀ψ:(num → set(A) → E → C → num → int). " +
			"∀μ:(num → A → num). " +
			"∀μ':(num → B → num). " +
			"∀f:(num → A → int). " +
			"∀f':(num → B → int). " +
			"∀χ:(num → A → num → int). " +
			"∀χ':(num → B → num → int). " +
			"∀v m t σ:(num → C → num). " +
			"∀m':(num → C → num → num). " +
			"∀η:(num → C → int). " +
			"∀ε γ:(num → C → num → int). " +
			"∀ρ:(num → set(num) → set(A)). " +
			"∀ρ':(num → set(num) → set(B)).",
		Hypotheses: []string{
			"0 < K",
			"2 ≤ α",
			"36 * K ≤ w",
			"4 * α * K * H ≤ Q",
			"«depth»(α, K, M, w, Q) ≤ D",
			"finite(J)",
			"∀i:num. i ∈ J ⇒ 0 < s(a(i))",
			"Σ_{i∈J} s(a(i)) ≤ H",
			"∀i:num. " +
				"    i ∈ J ⇒ " +
				"    «slab data»(α, " +
				"        K, " +
				"        M, " +
				"        w, " +
				"        G.size, " +
				"        s(a(i)), " +
				"        Φ(a(i)), " +
				"        Φ'(a(i)), " +
				"        x(i), " +
				"        O(i), " +
				"        N(i), " +
				"        R(i), " +
				"        X(i), " +
				"        Λ(i), " +
				"        π(i), " +
				"        P(i), " +
				"        ξ(i), " +
				"        ω(i), " +
				"        ω'(i), " +
				"        φ(i), " +
				"        ψ(i), " +
				"        μ(i), " +
				"        μ'(i), " +
				"        f(i), " +
				"        f'(i), " +
				"        χ(i), " +
				"        χ'(i), " +
				"        v(i), " +
				"        m(i), " +
				"        t(i), " +
				"        σ(i), " +
				"        m'(i), " +
				"        η(i), " +
				"        ε(i), " +
				"        γ(i), " +
				"        ρ(i), " +
				"        ρ'(i))",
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
		},
	}, func(
		arg *Argument,
		K, M, α, w, Q, D, H *Expr[Nat],
		positive, shrink, wide, quota, deep Fact,
		s *Arrow[Nat, Nat],
		G *Expr[disk_knit.DiskGate],
		Φ, Φʹ *Arrow[Nat, disk_knit.DiskSlabKit],
		J *Expr[Set[Nat]],
		finite Fact,
		a *Arrow[Nat, Nat],
		occupied, terminals Fact,
		x *Expr[Fun2[Nat, Nat, Nat]],
		b *Expr[Int],
		budget Fact,
		O *Arrow[Nat, Set[Set[A]]],
		N *Arrow[Nat, Set[Set[B]]],
		R *Arrow[Nat, Set[A]],
		X *Arrow[Nat, Set[C]],
		Λ *Arrow2[Nat, Set[A], Set[E]],
		π *Arrow2[Nat, Set[B], Set[A]],
		P *Arrow2[Nat, Set[A], Set[C]],
		ξ Term,
		ω *Arrow2[Nat, Set[A], Int],
		ωʹ *Arrow2[Nat, Set[B], Int],
		φ, ψ Term,
		μ *Arrow2[Nat, A, Nat],
		μʹ *Arrow2[Nat, B, Nat],
		f *Arrow2[Nat, A, Int],
		fʹ *Arrow2[Nat, B, Int],
		χ *Expr[Fun3[Nat, A, Nat, Int]],
		χʹ *Expr[Fun3[Nat, B, Nat, Int]],
		v, m, t, σ *Arrow2[Nat, C, Nat],
		mʹ *Expr[Fun3[Nat, C, Nat, Nat]],
		η *Arrow2[Nat, C, Int],
		ε, γ *Expr[Fun3[Nat, C, Nat, Int]],
		ρ, ρʹ Term,
		slabs Fact,
	) {
		above := arg.Have(
			"the terminal budget is below its multiple by 4αK",
			"H ≤ 4 * α * K * H",
			ByArith(positive, shrink))
		occurrences := arg.Have(
			"a slab that occurs has a terminal, so a bundle has "+
				"at most H occurrences, and H is within the quota",
			"card(J) ≤ Q",
			ByArith(
				finite,
				occupied,
				terminals,
				above,
				quota,
				nat_sum.CardLeSumOfPositive.At(J, arg.TermAs[Fun[Nat, Nat]]("λi:num. s(a(i))"))))
		shrinks := arg.Have(
			"the shrink is positive",
			"0 < α",
			ByArith(shrink))
		damage := arg.Have(
			"the damage is positive",
			"0 < «damage»(α, K)",
			ByArith(positive, shrink))
		record := arg.Have(
			"the record width is positive",
			"0 < w",
			ByArith(positive, wide))
		patch := arg.Have(
			"and so is the patch width",
			"0 < 2 * w",
			ByArith(record))
		floor := arg.Have(
			"the floor «low» is at least eight densities times the factor plus 2",
			"8 * (2 * «damage»(α, K)) * («factor»(K) + 2) ≤ «low»(α, K, M)",
			ByArith())
		factor := arg.Have(
			"the label width, two record widths and 2 fit under the factor times the patch width",
			"«wide»(K) * (2 * w) + 2 * w + 2 ≤ «factor»(K) * (2 * w)",
			ByArith(record))
		within := arg.Have(
			"4αK times the terminals of the bundle is within the quota",
			"4 * α * K * Σ_{i∈J} s(a(i)) ≤ Q",
			ByArith(terminals, quota))
		records := arg.Have(
			"the records of an occurrence: a deck of fewer than 2^w records of "+
				"positive volume, finitely many new configurations, each over an old one",
			"(∀i:num. i ∈ J ⇒ finite(R(i)) ∧ card(R(i)) < 2 ^ w) ∧ "+
				"(∀i:num. ∀q:A. i ∈ J ∧ q ∈ R(i) ⇒ 0 < μ(i, q)) ∧ "+
				"(∀i:num. i ∈ J ⇒ finite(N(i))) ∧ "+
				"(∀i:num. ∀S:set(B). i ∈ J ∧ S ∈ N(i) ⇒ π(i, S) ∈ O(i))",
			By(slabs))
		parts := arg.Have(
			"a structural configuration lies in the deck, with finitely many descriptors, all of them in X",
			"∀i:num. ∀T:set(A). i ∈ J ∧ T ∈ O(i) ⇒ T ⊆ R(i) ∧ finite(P(i, T)) ∧ P(i, T) ⊆ X(i)",
			Derive(func(here *Argument) {
				i := here.FixAs[Nat]("i")
				T := here.FixAs[Set[A]]("T")
				given := here.Assume()
				slab := here.Simplified(GroupPremises(given, slabs.At(i)))
				clause := here.Have(
					"the clause of the slab at the occurrence i",
					"∀U:set(A). U ∈ O(i) ⇒ U ⊆ R(i) ∧ finite(P(i, U)) ∧ P(i, U) ⊆ X(i)",
					By(slab))
				here.Show(
					"read where its guard holds",
					By(given, clause.At(T)))
			}))
		fibres := arg.Have(
			"the new configurations over an old one are its expansions, one for each choice of alternatives",
			Statement{
				Binders: "∀i:num. ∀T:set(A).",
				Hypotheses: []string{
					"i ∈ J",
					"T ∈ O(i)",
				},
				Conclusion: "bijective_on(indexed_functions(P(i, T), λp:C. 0, λp:C. {j:num | j < v(i, p)}), " +
					"    {S:set(B) | S ∈ N(i) ∧ π(i, S) = T}, " +
					"    ξ(i, T))",
			},
			Derive(func(here *Argument) {
				i := here.FixAs[Nat]("i")
				T := here.FixAs[Set[A]]("T")
				given := here.Assume()
				slab := here.Simplified(GroupPremises(given, slabs.At(i)))
				clause := here.Have(
					"the clause of the slab at the occurrence i",
					Statement{
						Binders: "∀U:set(A).",
						Hypotheses: []string{
							"U ∈ O(i)",
						},
						Conclusion: "bijective_on(indexed_functions(P(i, U), λp:C. 0, λp:C. {j:num | j < v(i, p)}), " +
							"    {S:set(B) | S ∈ N(i) ∧ π(i, S) = U}, " +
							"    ξ(i, U))",
					},
					By(slab))
				here.Show(
					"read where its guard holds",
					By(given, clause.At(T)))
			}))
		sums := arg.Have(
			"the volume, the exponent and the gate charges of a configuration "+
				"are sums over its descriptors; its terminals and stubs are bounded",
			"(∀i:num. ∀T:set(A). i ∈ J ∧ T ∈ O(i) ⇒ Σ_{q∈T} μ(i, q) = Σ_{p∈P(i, T)} m(i, p)) ∧ "+
				"(∀i:num. ∀T:set(A). i ∈ J ∧ T ∈ O(i) ⇒ Σ_{q∈T} f(i, q) = Σ_{p∈P(i, T)} η(i, p)) ∧ "+
				"(∀i k:num. ∀T:set(A). "+
				"    i ∈ J ∧ T ∈ O(i) ∧ k < G.size ⇒ Σ_{q∈T} χ(i, q, k) = Σ_{p∈P(i, T)} γ(i, p, k)) ∧ "+
				"(∀i:num. ∀T:set(A). i ∈ J ∧ T ∈ O(i) ⇒ Σ_{p∈P(i, T)} t(i, p) ≤ s(a(i))) ∧ "+
				"(∀i:num. ∀T:set(A). i ∈ J ∧ T ∈ O(i) ⇒ 36 * α * Σ_{p∈P(i, T)} σ(i, p) ≤ Σ_{q∈T} μ(i, q))",
			By(slabs))
		expansions := arg.Have(
			"the volume, the exponent and the gate charges of an expansion "+
				"are the sums over the descriptors at the alternatives chosen",
			"(∀i:num. ∀T:set(A). ∀z:(C → num). "+
				"    i ∈ J ∧ T ∈ O(i) ∧ z ∈ indexed_functions(P(i, T), λp:C. 0, λp:C. {j:num | j < v(i, p)}) ⇒ "+
				"    Σ_{q∈ξ(i, T, z)} μ'(i, q) = Σ_{p∈P(i, T)} m'(i, p, z(p))) ∧ "+
				"(∀i:num. ∀T:set(A). ∀z:(C → num). "+
				"    i ∈ J ∧ T ∈ O(i) ∧ z ∈ indexed_functions(P(i, T), λp:C. 0, λp:C. {j:num | j < v(i, p)}) ⇒ "+
				"    Σ_{q∈ξ(i, T, z)} f'(i, q) = Σ_{p∈P(i, T)} (η(i, p) + ε(i, p, z(p)))) ∧ "+
				"(∀i k:num. ∀T:set(A). ∀z:(C → num). "+
				"    i ∈ J ∧ "+
				"    T ∈ O(i) ∧ "+
				"    z ∈ indexed_functions(P(i, T), λp:C. 0, λp:C. {j:num | j < v(i, p)}) ∧ "+
				"    k < G.size + 4 ⇒ "+
				"    Σ_{q∈ξ(i, T, z)} χ'(i, q, k) = "+
				"    Σ_{p∈P(i, T)} disk_clip_tariff(G.size, γ(i, p), η(i, p), &m(i, p), &(2 * «damage»(α, K) * disk_low_shift(«low»(α, K, M) * (2 * w), ε(i, p, z(p)))), k))",
			By(slabs))
		labels := arg.Have(
			"a configuration has finitely many labels, at most 2 to the label width times its stubs",
			Statement{
				Binders: "∀i:num. ∀T:set(A).",
				Hypotheses: []string{
					"i ∈ J",
					"T ∈ O(i)",
				},
				Conclusion: "finite(Λ(i, T)) ∧ card(Λ(i, T)) ≤ 2 ^ («wide»(K) * (2 * w) * Σ_{p∈P(i, T)} σ(i, p))",
			},
			Derive(func(here *Argument) {
				i := here.FixAs[Nat]("i")
				T := here.FixAs[Set[A]]("T")
				given := here.Assume()
				slab := here.Simplified(GroupPremises(given, slabs.At(i)))
				clause := here.Have(
					"the clause of the slab at the occurrence i",
					Statement{
						Binders: "∀U:set(A).",
						Hypotheses: []string{
							"U ∈ O(i)",
						},
						Conclusion: "finite(Λ(i, U)) ∧ card(Λ(i, U)) ≤ 2 ^ («wide»(K) * (2 * w) * Σ_{p∈P(i, U)} σ(i, p))",
					},
					By(slab))
				here.Show(
					"read where its guard holds",
					By(given, clause.At(T)))
			}))
		weightSums := arg.Have(
			"the two weights are sums over the labels of products "+
				"of factors, and every alternative of a factor is bounded",
			"(∀i:num. ∀T:set(A). i ∈ J ∧ T ∈ O(i) ⇒ ω(i, T) = Σ_{ζ∈Λ(i, T)} Π_{p∈P(i, T)} φ(i, T, ζ, p)) ∧ "+
				"(∀i:num. ∀T:set(A). ∀z:(C → num). "+
				"    i ∈ J ∧ T ∈ O(i) ∧ z ∈ indexed_functions(P(i, T), λp:C. 0, λp:C. {j:num | j < v(i, p)}) ⇒ "+
				"    ω'(i, ξ(i, T, z)) = Σ_{ζ∈Λ(i, T)} Π_{p∈P(i, T)} ψ(i, T, ζ, p, z(p))) ∧ "+
				"(∀i:num. ∀T:set(A). ∀ζ:E. ∀p:C. ∀j:num. "+
				"    i ∈ J ∧ T ∈ O(i) ∧ ζ ∈ Λ(i, T) ∧ p ∈ P(i, T) ∧ j < v(i, p) ⇒ "+
				"    |ψ(i, T, ζ, p, j)| ≤ 2 ^ («factor»(K) * (2 * w)))",
			By(slabs))
		values := arg.Have(
			"a factor is bounded and is the sum of its alternatives at their exponents",
			Statement{
				Binders: "∀i:num. ∀T:set(A). ∀ζ:E. ∀p:C.",
				Hypotheses: []string{
					"i ∈ J",
					"T ∈ O(i)",
					"ζ ∈ Λ(i, T)",
					"p ∈ P(i, T)",
				},
				Conclusion: "|φ(i, T, ζ, p)| ≤ 2 ^ («factor»(K) * (2 * w)) ∧ " +
					"real_of_int(φ(i, T, ζ, p)) = " +
					"Σ_{j<v(i, p)} real_zpow(&2, ε(i, p, j)) * real_of_int(ψ(i, T, ζ, p, j))",
			},
			Derive(func(here *Argument) {
				i := here.FixAs[Nat]("i")
				T := here.FixAs[Set[A]]("T")
				ζ := here.FixAs[E]("ζ")
				p := here.FixAs[C]("p")
				given := here.Assume()
				slab := here.Simplified(GroupPremises(given, slabs.At(i)))
				clause := here.Have(
					"the clause of the slab at the occurrence i",
					Statement{
						Binders: "∀U:set(A). ∀z:E. ∀y:C.",
						Hypotheses: []string{
							"U ∈ O(i)",
							"z ∈ Λ(i, U)",
							"y ∈ P(i, U)",
						},
						Conclusion: "|φ(i, U, z, y)| ≤ 2 ^ («factor»(K) * (2 * w)) ∧ " +
							"real_of_int(φ(i, U, z, y)) = " +
							"Σ_{j<v(i, y)} real_zpow(&2, ε(i, y, j)) * real_of_int(ψ(i, U, z, y, j))",
					},
					By(slab))
				here.Show(
					"read where its guard holds",
					By(given, clause.At(T, ζ, p)))
			}))
		counts := arg.Have(
			"a descriptor has positive volume and at most 2^(«factor»·2w) alternatives",
			"∀i:num. ∀p:C. i ∈ J ∧ p ∈ X(i) ⇒ 0 < m(i, p) ∧ v(i, p) ≤ 2 ^ («factor»(K) * (2 * w))",
			Derive(func(here *Argument) {
				i := here.FixAs[Nat]("i")
				p := here.FixAs[C]("p")
				given := here.Assume()
				slab := here.Simplified(GroupPremises(given, slabs.At(i)))
				clause := here.Have(
					"the clause of the slab at the occurrence i",
					"∀y:C. y ∈ X(i) ⇒ 0 < m(i, y) ∧ v(i, y) ≤ 2 ^ («factor»(K) * (2 * w))",
					By(slab))
				here.Show(
					"read where its guard holds",
					By(given, clause.At(p)))
			}))
		descriptors := arg.Have(
			"an alternative's exponent is above the floor; its volume is "+
				"the descriptor's shrunk, up to terminals, stubs and damage",
			"(∀i:num. ∀p:C. ∀j:num. "+
				"    i ∈ J ∧ p ∈ X(i) ∧ j < v(i, p) ⇒ -&(«low»(α, K, M) * (2 * w)) ≤ ε(i, p, j)) ∧ "+
				"(∀i:num. ∀p:C. ∀j:num. "+
				"    i ∈ J ∧ p ∈ X(i) ∧ j < v(i, p) ⇒ "+
				"    4 * α * m'(i, p, j) ≤ "+
				"    m(i, p) + "+
				"    4 * α * K * t(i, p) + "+
				"    36 * α * σ(i, p) + "+
				"    «damage»(α, K) * "+
				"    (disk_low_shift(«low»(α, K, M) * (2 * w), ε(i, p, j)) + "+
				"        disk_high_shift(2 * (2 * «damage»(α, K)) * «low»(α, K, M) * (2 * w), ε(i, p, j))))",
			By(slabs))
		kits := arg.Have(
			"the kits' configurations lie over the structural ones, the "+
				"old map not raising the volume and the new one not lowering it",
			"(∀i:num. "+
				"    i ∈ J ⇒ "+
				"    disk_lies_over(G.size, "+
				"        O(i), "+
				"        f(i), "+
				"        χ(i), "+
				"        ω(i), "+
				"        ρ(i), "+
				"        «kit configurations»(s(a(i)), Φ(a(i)), x(i)), "+
				"        Φ(a(i)).exponent, "+
				"        Φ(a(i)).charge, "+
				"        Φ(a(i)).weight)) ∧ "+
				"(∀i:num. ∀S:set(num). "+
				"    i ∈ J ∧ S ∈ «kit configurations»(s(a(i)), Φ(a(i)), x(i)) ⇒ "+
				"    Σ_{q∈ρ(i, S)} μ(i, q) ≤ Σ_{j∈S} «q»(α, K) ^ Φ(a(i)).heat(j)) ∧ "+
				"(∀i:num. "+
				"    i ∈ J ⇒ "+
				"    disk_lies_over(G.size + 4, "+
				"        N(i), "+
				"        f'(i), "+
				"        χ'(i), "+
				"        ω'(i), "+
				"        ρ'(i), "+
				"        «kit configurations»(s(a(i)), Φ'(a(i)), x(i)), "+
				"        Φ'(a(i)).exponent, "+
				"        Φ'(a(i)).charge, "+
				"        Φ'(a(i)).weight)) ∧ "+
				"(∀i:num. ∀S:set(num). "+
				"    i ∈ J ∧ S ∈ «kit configurations»(s(a(i)), Φ'(a(i)), x(i)) ⇒ "+
				"    Σ_{j∈S} «q»(α, K) ^ Φ'(a(i)).heat(j) ≤ Σ_{q∈ρ'(i, S)} μ'(i, q))",
			By(slabs))
		lying := arg.Conjuncts(
			kits,
			"the old kit lies over the old structural configurations",
			"its map does not raise the volume",
			"the new kit lies over the new ones",
			"and its map does not lower the volume")
		liesOld, massOld, liesNewAt, massNew := lying[0], lying[1], lying[2], lying[3]
		clipWidth := arg.TermAs[Nat]("«low»(α, K, M) * (2 * w) * Q")
		clip := arg.Term("disk_clip_gate(G, Q, «low»(α, K, M) * (2 * w) * Q)")
		size := arg.Have(
			"the clipped gate has four coordinates more than G",
			"disk_clip_gate(G, Q, «low»(α, K, M) * (2 * w) * Q).size = G.size + 4",
			By(At(catalog_round.ClipGateCoordinates, G, Q, clipWidth)))
		liesNew := arg.Have(
			"so the new kit lies over the new structural configurations at the coordinates of the clipped gate",
			Statement{
				Binders: "∀i:num.",
				Hypotheses: []string{
					"i ∈ J",
				},
				Conclusion: "disk_lies_over(disk_clip_gate(G, Q, «low»(α, K, M) * (2 * w) * Q).size, " +
					"    N(i), " +
					"    f'(i), " +
					"    χ'(i), " +
					"    ω'(i), " +
					"    ρ'(i), " +
					"    «kit configurations»(s(a(i)), Φ'(a(i)), x(i)), " +
					"    Φ'(a(i)).exponent, " +
					"    Φ'(a(i)).charge, " +
					"    Φ'(a(i)).weight)",
			},
			By(size, liesNewAt))
		round := arg.Have(
			"BundleRound on the structural configurations, once its budget holds",
			Statement{
				Hypotheses: []string{
					"∀Y:(num → set(A)). " +
						"    Y ∈ disk_accepted_tuples(J, O, f, χ, G, b) ∧ Π_{i∈J} ω(i, Y(i)) ≠ &0 ⇒ " +
						"    Σ_{i∈J} Σ_{q∈Y(i)} μ(i, q) ≤ Q",
				},
				Conclusion: "real_near(1, " +
					"    &1 / &2 ^ (2 * Q), " +
					"    disk_bundle_sum(J, O, f, ω, χ, G, b), " +
					"    disk_bundle_sum(J, N, f', ω', χ', disk_clip_gate(G, Q, «low»(α, K, M) * (2 * w) * Q), b)) ∧ " +
					"(∀Y:(num → set(B)). " +
					"    Y ∈ " +
					"    disk_accepted_tuples(J, N, f', χ', disk_clip_gate(G, Q, «low»(α, K, M) * (2 * w) * Q), b) ⇒ " +
					"    α * Σ_{i∈J} Σ_{q∈Y(i)} μ'(i, q) ≤ Q ∧ -&D ≤ b + Σ_{i∈J} Σ_{q∈Y(i)} f'(i, q))",
			},
			Derive(func(here *Argument) {
				structuralBudget := here.Assume()
				here.Show(
					"the round at the quota Q, the damage, the floor «low», the factor and the patch width 2w",
					By(
						finite,
						occurrences,
						shrinks,
						damage,
						patch,
						record,
						floor,
						factor,
						deep,
						within,
						records,
						parts,
						fibres,
						sums,
						expansions,
						labels,
						weightSums,
						values,
						structuralBudget,
						counts,
						descriptors,
						At(
							BundleRound,
							J,
							O,
							N,
							R,
							π,
							X,
							P,
							ξ,
							Λ,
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
							G,
							here.TermAs[Fun[Nat, Nat]]("λi:num. s(a(i))"),
							α,
							K,
							here.TermAs[Nat]("«damage»(α, K)"),
							here.TermAs[Nat]("«factor»(K)"),
							here.TermAs[Nat]("«low»(α, K, M)"),
							here.TermAs[Nat]("2 * w"),
							w,
							here.TermAs[Nat]("«wide»(K) * (2 * w)"),
							Q,
							D,
							b)))
			}))
		arg.Show(
			"KitBundleRound reads the round on the kits of the slabs",
			By(
				finite,
				round,
				liesOld,
				massOld,
				liesNew,
				massNew,
				budget,
				At(
					KitBundleRound,
					J,
					O,
					N,
					μ,
					μʹ,
					f,
					fʹ,
					χ,
					χʹ,
					ω,
					ωʹ,
					G,
					clip,
					α,
					Q,
					D,
					b,
					arg.TermAs[Fun[Nat, Set[Set[Nat]]]]("λi:num. «kit configurations»(s(a(i)), Φ(a(i)), x(i))"),
					arg.TermAs[Fun[Nat, Set[Set[Nat]]]]("λi:num. «kit configurations»(s(a(i)), Φ'(a(i)), x(i))"),
					ρ,
					ρʹ,
					arg.TermAs[Fun2[Nat, Nat, Int]]("λi:num. Φ(a(i)).exponent"),
					arg.TermAs[Fun2[Nat, Nat, Int]]("λi:num. Φ(a(i)).weight"),
					arg.TermAs[Fun3[Nat, Nat, Nat, Int]]("λi:num. Φ(a(i)).charge"),
					arg.TermAs[Fun2[Nat, Nat, Nat]]("λi:num. λj:num. «q»(α, K) ^ Φ(a(i)).heat(j)"),
					arg.TermAs[Fun2[Nat, Nat, Int]]("λi:num. Φ'(a(i)).exponent"),
					arg.TermAs[Fun2[Nat, Nat, Int]]("λi:num. Φ'(a(i)).weight"),
					arg.TermAs[Fun3[Nat, Nat, Nat, Int]]("λi:num. Φ'(a(i)).charge"),
					arg.TermAs[Fun2[Nat, Nat, Nat]]("λi:num. λj:num. «q»(α, K) ^ Φ'(a(i)).heat(j)"))))
	}),
})}
