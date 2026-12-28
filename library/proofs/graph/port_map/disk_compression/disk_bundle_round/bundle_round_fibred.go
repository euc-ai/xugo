package disk_bundle_round

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/disk_compression/catalog_round"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/disk_compression/disk_knit"
	"github.com/euc-ai/xugo/library/proofs/iterate/int/int_sum"
	"github.com/euc-ai/xugo/library/proofs/iterate/nat/nat_sum"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/real/real_dyadic"
	"github.com/euc-ai/xugo/library/proofs/real/real_int"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// FibredRound — one round over fibres: let every new term S of Q lie over the old term π(S) of O,
// the new terms over an old term T being the expansions ξ(T, z) of the choices z of one
// alternative for each part of T, one for each choice. When the exponent, the charges, the volume
// and the weight of an old term and of an expansion are the sums over the parts of T and over
// their chosen alternatives, under ClipGate's tariff, and the weights are sums over labellings of
// products of part values that expand in the alternatives' values, the sum over the new terms
// that the clipped gate accepts is within 2^(-2N) modulo 2 of the sum over the old terms that the
// gate G accepts, and every accepted new term has a times its volume at most N and its exponent
// at least −D. An accepted new term is an accepted expansion, which ClipBudget puts over an
// accepted old term of volume at most N and whose budget it keeps; ClipFibre puts each such old
// term within 2^(-(v + 2N)) of the sum over its accepted expansions, which are its fibre; and
// NearFibres adds up the at most 2^v fibres.
var FibredRound = fibredRoundThm{family.Add(registry.ProofEntry{
	Name: "FibredRound",
	Key:  "prop_e85118d5f6d9f8b5",
	Reading: "O and Q are the old and the new terms, with volumes μ and μ', exponents e and " +
		"e', gate charges c and c' and weights ω and ω'; b is the exterior exponent. An old term T " +
		"has the parts P(T); its part x has r(T, x) alternatives, mass m, exponent η, charges γ, t " +
		"terminals and s stubs, and the alternative j of x has mass m' and exponent shift ε, and " +
		"is charged ClipGate's tariff at density 2δ, window L and width w. Λ(T) are the labellings " +
		"the weight of T sums over, at most 2^(H·s) of them for s stubs, and φ and ψ the values of " +
		"a part and of its alternatives at a labelling, bounded by 2^(F·w). At most 2^v accepted " +
		"old terms have volume at most N, the round's quota; a is the shrink factor and D the depth.",
	Build: family.Sections(Statement{
		Binders: "∀O:set(A). " +
			"∀Q:set(B). " +
			"∀π:(B → A). " +
			"∀P:(A → set(C)). " +
			"∀ξ:(A → (C → num) → B). " +
			"∀Λ:(A → set(E)). " +
			"∀μ:(A → num). " +
			"∀μ':(B → num). " +
			"∀e ω:(A → int). " +
			"∀e' ω':(B → int). " +
			"∀c:(A → num → int). " +
			"∀c':(B → num → int). " +
			"∀φ:(A → E → C → int). " +
			"∀ψ:(A → E → C → num → int). " +
			"∀r m t s:(A → C → num). " +
			"∀m':(A → C → num → num). " +
			"∀η:(A → C → int). " +
			"∀ε γ:(A → C → num → int). " +
			"∀G:disk_gate. " +
			"∀a K δ F L w v H N D:num. " +
			"∀b:int.",
		Hypotheses: []string{
			"finite(O)",
			"finite(Q)",
			"0 < a",
			"0 < δ",
			"0 < w",
			"8 * (2 * δ) * (F + 2) ≤ L",
			"H * N + v + 2 * N ≤ F * w * N",
			"2 * L * w * N ≤ D",
			"card(«within quota») ≤ 2 ^ v",
			"∀T:A. T ∈ «old accepted» ∧ ω(T) ≠ &0 ⇒ μ(T) ≤ N",
			"∀S:B. S ∈ Q ⇒ π(S) ∈ O",
			"∀T:A. T ∈ O ⇒ finite(P(T))",
			"∀T:A. T ∈ O ⇒ bijective_on(«choices»(T), {S:B | S ∈ Q ∧ π(S) = T}, ξ(T))",
			"∀T:A. T ∈ O ⇒ μ(T) = Σ_{x∈P(T)} m(T, x)",
			"∀T:A. T ∈ O ⇒ e(T) = Σ_{x∈P(T)} η(T, x)",
			"∀T:A. ∀k:num. T ∈ O ∧ k < G.size ⇒ c(T, k) = Σ_{x∈P(T)} γ(T, x, k)",
			"∀T:A. T ∈ O ⇒ ω(T) = Σ_{ζ∈Λ(T)} Π_{x∈P(T)} φ(T, ζ, x)",
			"∀T:A. T ∈ O ⇒ 4 * a * K * Σ_{x∈P(T)} t(T, x) ≤ N",
			"∀T:A. T ∈ O ⇒ 36 * a * Σ_{x∈P(T)} s(T, x) ≤ μ(T)",
			"∀T:A. ∀z:(C → num). T ∈ O ∧ z ∈ «choices»(T) ⇒ μ'(ξ(T, z)) = Σ_{x∈P(T)} m'(T, x, z(x))",
			"∀T:A. ∀z:(C → num). T ∈ O ∧ z ∈ «choices»(T) ⇒ e'(ξ(T, z)) = Σ_{x∈P(T)} (η(T, x) + ε(T, x, z(x)))",
			"∀T:A. ∀z:(C → num). ∀k:num. " +
				"    T ∈ O ∧ z ∈ «choices»(T) ∧ k < G.size + 4 ⇒ c'(ξ(T, z), k) = «tariff»(T, z, k)",
			"∀T:A. ∀z:(C → num). " +
				"    T ∈ O ∧ z ∈ «choices»(T) ⇒ ω'(ξ(T, z)) = Σ_{ζ∈Λ(T)} Π_{x∈P(T)} ψ(T, ζ, x, z(x))",
			"∀T:A. T ∈ O ⇒ finite(Λ(T)) ∧ card(Λ(T)) ≤ 2 ^ (H * Σ_{x∈P(T)} s(T, x))",
			"∀T:A. ∀ζ:E. ∀x:C. " +
				"    T ∈ O ∧ ζ ∈ Λ(T) ∧ x ∈ P(T) ⇒ " +
				"    |φ(T, ζ, x)| ≤ 2 ^ (F * w) ∧ " +
				"    real_of_int(φ(T, ζ, x)) = " +
				"    Σ_{j<r(T, x)} real_zpow(&2, ε(T, x, j)) * real_of_int(ψ(T, ζ, x, j))",
			"∀T:A. ∀ζ:E. ∀x:C. ∀j:num. " +
				"    T ∈ O ∧ ζ ∈ Λ(T) ∧ x ∈ P(T) ∧ j < r(T, x) ⇒ |ψ(T, ζ, x, j)| ≤ 2 ^ (F * w)",
			"∀T:A. ∀x:C. T ∈ O ∧ x ∈ P(T) ⇒ 0 < m(T, x) ∧ r(T, x) ≤ 2 ^ (F * w)",
			"∀T:A. ∀x:C. ∀j:num. T ∈ O ∧ x ∈ P(T) ∧ j < r(T, x) ⇒ -&(L * w) ≤ ε(T, x, j)",
			"∀T:A. ∀x:C. ∀j:num. " +
				"    T ∈ O ∧ x ∈ P(T) ∧ j < r(T, x) ⇒ " +
				"    4 * a * m'(T, x, j) ≤ " +
				"    m(T, x) + " +
				"    4 * a * K * t(T, x) + " +
				"    36 * a * s(T, x) + " +
				"    δ * (disk_low_shift(L * w, ε(T, x, j)) + disk_high_shift(2 * (2 * δ) * L * w, ε(T, x, j)))",
		},
		Conclusion: "real_near(1, " +
			"    &1 / &2 ^ (2 * N), " +
			"    Σ_{T∈«old accepted»} real_zpow(&2, b + e(T)) * real_of_int(ω(T)), " +
			"    Σ_{S∈«new accepted»} real_zpow(&2, b + e'(S)) * real_of_int(ω'(S))) ∧ " +
			"(∀S:B. S ∈ «new accepted» ⇒ a * μ'(S) ≤ N ∧ -&D ≤ b + e'(S))",
		Abbrev: Abbrev{
			{Name: "choices", Text: "λT:A. indexed_functions(P(T), λx:C. 0, λx:C. {j:num | j < r(T, x)})"},
			{Name: "tariff", Text: "λT:A. λz:(C → num). λk:num. " +
				"    Σ_{x∈P(T)} disk_clip_tariff(G.size, γ(T, x), η(T, x), &m(T, x), &(2 * δ * disk_low_shift(L * w, ε(T, x, z(x)))), k)"},
			{Name: "old accepted", Text: "{T:A | T ∈ O ∧ disk_gate_passes(G, b, c(T)) ∧ b + e(T) ≤ &0}"},
			{Name: "new accepted", Text: "{S:B | " +
				"    S ∈ Q ∧ disk_gate_passes(disk_clip_gate(G, N, L * w * N), b, c'(S)) ∧ b + e'(S) ≤ &0}"},
			{Name: "within quota", Text: "{T:A | T ∈ «old accepted» ∧ μ(T) ≤ N}"},
			{Name: "accepted choices", Text: "λT:A. {z:C → num | z ∈ «choices»(T) ∧ ξ(T, z) ∈ «new accepted»}"},
			{Name: "old value", Text: "λT:A. real_zpow(&2, b + e(T)) * real_of_int(ω(T))"},
			{Name: "new value", Text: "λS:B. real_zpow(&2, b + e'(S)) * real_of_int(ω'(S))"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		// The clipped gate extends G by four coordinates, so on it two charge vectors that agree
		// below the size of G plus 4 pass together.
		clipped := ctx.Lemma(Statement{
			Binders: "∀G:disk_gate. ∀N X:num. ∀b:int. ∀u v:(num → int).",
			Hypotheses: []string{
				"∀k:num. k < G.size + 4 ⇒ u(k) = v(k)",
			},
			Conclusion: "disk_gate_passes(disk_clip_gate(G, N, X), b, u) ⇔ " +
				"disk_gate_passes(disk_clip_gate(G, N, X), b, v)",
		}, func(
			arg *Argument,
			G *Expr[disk_knit.DiskGate],
			N, X *Expr[Nat],
			b *Expr[Int],
			u, v *Arrow[Nat, Int],
			agree Fact,
		) {
			same := arg.Have(
				"the clipped gate has four coordinates more than G, so the two charges agree on its coordinates",
				"∀k:num. k < disk_clip_gate(G, N, X).size ⇒ u(k) = v(k)",
				By(agree, At(catalog_round.ClipGateCoordinates, G, N, X)))
			arg.Do(Unfold(disk_knit.DiskGatePassesDef))
			arg.Iff()
			arg.Forward(
				"the clipped gate passes v where it passes u",
				func(f *Argument, passes Fact) {
					k := f.FixAs[Nat]("k")
					below := f.Assume()
					f.Show(
						"at the coordinate k the two charges agree",
						By(below, passes.At(k), same.At(k)))
				})
			arg.Backward(
				"and u where it passes v",
				func(f *Argument, passes Fact) {
					k := f.FixAs[Nat]("k")
					below := f.Assume()
					f.Show(
						"at the coordinate k the two charges agree",
						By(below, passes.At(k), same.At(k)))
				})
		})

		// An accepted expansion keeps the budget: when the clipped gate accepts the expansion ξ(U, y)
		// of a choice y of alternatives for the parts of an old term U, with a nonpositive new
		// exponent, the gate G accepts U with a nonpositive old exponent, the volume of U is at most
		// N, and the expansion has a times its volume at most N and its exponent at least −D.
		budget := ctx.Lemma(Statement{
			Binders: "∀O:set(A). " +
				"∀Q:set(B). " +
				"∀P:(A → set(C)). " +
				"∀ξ:(A → (C → num) → B). " +
				"∀μ:(A → num). " +
				"∀μ':(B → num). " +
				"∀e:(A → int). " +
				"∀e':(B → int). " +
				"∀c:(A → num → int). " +
				"∀c':(B → num → int). " +
				"∀r m t s:(A → C → num). " +
				"∀m':(A → C → num → num). " +
				"∀η:(A → C → int). " +
				"∀ε γ:(A → C → num → int). " +
				"∀G:disk_gate. " +
				"∀a K δ L w N D:num. " +
				"∀b:int. " +
				"∀U:A. " +
				"∀y:(C → num).",
			Hypotheses: []string{
				"0 < L",
				"0 < w",
				"2 * L * w * N ≤ D",
				"∀T:A. T ∈ O ⇒ finite(P(T))",
				"∀T:A. T ∈ O ⇒ μ(T) = Σ_{x∈P(T)} m(T, x)",
				"∀T:A. T ∈ O ⇒ e(T) = Σ_{x∈P(T)} η(T, x)",
				"∀T:A. ∀k:num. T ∈ O ∧ k < G.size ⇒ c(T, k) = Σ_{x∈P(T)} γ(T, x, k)",
				"∀T:A. T ∈ O ⇒ 4 * a * K * Σ_{x∈P(T)} t(T, x) ≤ N",
				"∀T:A. T ∈ O ⇒ 36 * a * Σ_{x∈P(T)} s(T, x) ≤ μ(T)",
				"∀T:A. ∀z:(C → num). T ∈ O ∧ z ∈ «choices»(T) ⇒ μ'(ξ(T, z)) = Σ_{x∈P(T)} m'(T, x, z(x))",
				"∀T:A. ∀z:(C → num). T ∈ O ∧ z ∈ «choices»(T) ⇒ e'(ξ(T, z)) = Σ_{x∈P(T)} (η(T, x) + ε(T, x, z(x)))",
				"∀T:A. ∀z:(C → num). ∀k:num. " +
					"    T ∈ O ∧ z ∈ «choices»(T) ∧ k < G.size + 4 ⇒ c'(ξ(T, z), k) = «tariff»(T, z, k)",
				"∀T:A. ∀x:C. T ∈ O ∧ x ∈ P(T) ⇒ 0 < m(T, x)",
				"∀T:A. ∀x:C. ∀j:num. T ∈ O ∧ x ∈ P(T) ∧ j < r(T, x) ⇒ -&(L * w) ≤ ε(T, x, j)",
				"∀T:A. ∀x:C. ∀j:num. " +
					"    T ∈ O ∧ x ∈ P(T) ∧ j < r(T, x) ⇒ " +
					"    4 * a * m'(T, x, j) ≤ " +
					"    m(T, x) + " +
					"    4 * a * K * t(T, x) + " +
					"    36 * a * s(T, x) + " +
					"    δ * (disk_low_shift(L * w, ε(T, x, j)) + disk_high_shift(2 * (2 * δ) * L * w, ε(T, x, j)))",
				"U ∈ O",
				"y ∈ «choices»(U)",
				"ξ(U, y) ∈ «new accepted»",
			},
			Conclusion: "U ∈ «old accepted» ∧ μ(U) ≤ N ∧ a * μ'(ξ(U, y)) ≤ N ∧ -&D ≤ b + e'(ξ(U, y))",
		}, func(
			arg *Argument,
			O *Expr[Set[A]],
			Q *Expr[Set[B]],
			P *Arrow[A, Set[C]],
			ξ *Arrow2[A, Fun[C, Nat], B],
			μ *Arrow[A, Nat],
			μPrime *Arrow[B, Nat],
			e *Arrow[A, Int],
			ePrime *Arrow[B, Int],
			c *Arrow2[A, Nat, Int],
			cPrime *Arrow2[B, Nat, Int],
			r, m, t, s *Arrow2[A, C, Nat],
			mPrime *Expr[Fun3[A, C, Nat, Nat]],
			η *Arrow2[A, C, Int],
			ε, γ *Expr[Fun3[A, C, Nat, Int]],
			G *Expr[disk_knit.DiskGate],
			a, K, δ, L, w, N, D *Expr[Nat],
			b *Expr[Int],
			U *Expr[A],
			y *Arrow[C, Nat],
			positiveL, positiveW, depth, finiteParts, volumes, exponents, charges, terminals, stubs,
			newVolumes, newExponents, newCharges, positiveMass, lower, allowance, old, choice, accepted Fact,
		) {
			partsOfU := P.Apply(U)
			oldExponents := arg.TermAs[Fun[C, Int]]("η(U)")
			gate := arg.Conjuncts(
				accepted,
				"the expansion is a new term",
				"which the clipped gate passes",
				"with a nonpositive new exponent")
			newGatePasses, newExponentPasses := gate[1], gate[2]
			finite := arg.Have(
				"the old term has finitely many parts",
				"finite(P(U))",
				By(old, finiteParts))
			newGate := arg.Have(
				"the clipped gate passes the tariff of the chosen "+
					"alternatives, which is the charge of the expansion",
				"disk_gate_passes(disk_clip_gate(G, N, L * w * N), b, «tariff»(U, y))",
				By(
					newGatePasses,
					old,
					choice,
					newCharges.At(U, y),
					At(
						clipped,
						G,
						N,
						arg.TermAs[Nat]("L * w * N"),
						b,
						arg.TermAs[Fun[Nat, Int]]("c'(ξ(U, y))"),
						arg.TermAs[Fun[Nat, Int]]("«tariff»(U, y)"))))
			split := arg.Have(
				"the exponent of the expansion is the sum of the old exponents plus the sum of the shifts",
				"e'(ξ(U, y)) = Σ_{x∈P(U)} η(U, x) + Σ_{x∈P(U)} ε(U, x, y(x))",
				By(
					old,
					choice,
					finite,
					newExponents.At(U, y),
					int_sum.Add.At(partsOfU, oldExponents, arg.TermAs[Fun[C, Int]]("λx:C. ε(U, x, y(x))"))))
			newExponent := arg.Have(
				"so the two sums pass the exponent test",
				"b + Σ_{x∈P(U)} η(U, x) + Σ_{x∈P(U)} ε(U, x, y(x)) ≤ &0",
				ByArith(newExponentPasses, split))
			fits := arg.Have(
				"the stubs of U fit its volume, the sum of the masses of its parts",
				"36 * a * Σ_{x∈P(U)} s(U, x) ≤ Σ_{x∈P(U)} m(U, x)",
				ByArith(old, stubs.At(U), volumes.At(U)))
			kept := arg.Conjuncts(
				arg.Have(
					"ClipBudget at the parts of U: the chosen alternatives keep "+
						"the budget, and the old gate passes the sums of the parts",
					"a * Σ_{x∈P(U)} m'(U, x, y(x)) ≤ N ∧ "+
						"-&D ≤ b + Σ_{x∈P(U)} η(U, x) + Σ_{x∈P(U)} ε(U, x, y(x)) ∧ "+
						"disk_gate_passes(G, b, λk:num. Σ_{x∈P(U)} γ(U, x, k)) ∧ "+
						"b + Σ_{x∈P(U)} η(U, x) ≤ &0 ∧ "+
						"Σ_{x∈P(U)} m(U, x) ≤ N",
					By(
						finite,
						positiveL,
						positiveW,
						old,
						positiveMass.At(U),
						terminals.At(U),
						fits,
						depth,
						lower.At(U),
						allowance.At(U),
						choice,
						newGate,
						newExponent,
						At(
							ClipBudget,
							partsOfU,
							arg.TermAs[Fun[C, Nat]]("r(U)"),
							arg.TermAs[Fun[C, Nat]]("m(U)"),
							arg.TermAs[Fun[C, Nat]]("t(U)"),
							arg.TermAs[Fun[C, Nat]]("s(U)"),
							arg.TermAs[Fun2[C, Nat, Nat]]("m'(U)"),
							oldExponents,
							arg.TermAs[Fun2[C, Nat, Int]]("ε(U)"),
							arg.TermAs[Fun2[C, Nat, Int]]("γ(U)"),
							G,
							y,
							a,
							K,
							δ,
							L,
							w,
							N,
							D,
							b))),
				"a times the new volume is at most N",
				"the new exponent is at least −D",
				"the gate G passes the sums of the old charges",
				"the old exponents sum to a nonpositive exponent",
				"and the masses sum to at most N")
			shrunk, deep, chargeSumsPass, exponentSumPasses, massSum :=
				kept[0], kept[1], kept[2], kept[3], kept[4]
			oldGate := arg.Have(
				"those sums are the charges of U, so G passes U",
				"disk_gate_passes(G, b, c(U))",
				Unfold(disk_knit.DiskGatePassesDef),
				By(old, chargeSumsPass, charges.At(U)))
			oldTotals := arg.Have(
				"and the other two sums are the exponent and the volume of U",
				"b + e(U) ≤ &0 ∧ μ(U) ≤ N",
				ByArith(old, exponentSumPasses, massSum, exponents.At(U), volumes.At(U)))
			oldAccepted := arg.Have(
				"so U is an accepted old term of volume at most N",
				"U ∈ «old accepted» ∧ μ(U) ≤ N",
				BySets(old, oldGate, oldTotals))
			arg.Show(
				"and those sums are the volume and the exponent of the expansion",
				ByArith(oldAccepted, shrunk, deep, split, old, choice, newVolumes.At(U, y)))
		})

		// An accepted old term is close to its accepted expansions: an old term U that G accepts with
		// a nonpositive old exponent and whose volume is at most N is within 2^(-(v + 2N)) modulo 2
		// of the sum over the choices whose expansion the clipped gate accepts with a nonpositive new
		// exponent.
		near := ctx.Lemma(Statement{
			Binders: "∀O:set(A). " +
				"∀Q:set(B). " +
				"∀P:(A → set(C)). " +
				"∀ξ:(A → (C → num) → B). " +
				"∀Λ:(A → set(E)). " +
				"∀μ:(A → num). " +
				"∀e ω:(A → int). " +
				"∀e' ω':(B → int). " +
				"∀c:(A → num → int). " +
				"∀c':(B → num → int). " +
				"∀φ:(A → E → C → int). " +
				"∀ψ:(A → E → C → num → int). " +
				"∀r m s:(A → C → num). " +
				"∀η:(A → C → int). " +
				"∀ε γ:(A → C → num → int). " +
				"∀G:disk_gate. " +
				"∀a δ F L w v H N:num. " +
				"∀b:int. " +
				"∀U:A.",
			Hypotheses: []string{
				"0 < a",
				"0 < δ",
				"0 < w",
				"8 * (2 * δ) * (F + 2) ≤ L",
				"H * N + v + 2 * N ≤ F * w * N",
				"∀T:A. T ∈ O ⇒ finite(P(T))",
				"∀T:A. ∀z:(C → num). T ∈ O ∧ z ∈ «choices»(T) ⇒ ξ(T, z) ∈ Q",
				"∀T:A. T ∈ O ⇒ μ(T) = Σ_{x∈P(T)} m(T, x)",
				"∀T:A. T ∈ O ⇒ e(T) = Σ_{x∈P(T)} η(T, x)",
				"∀T:A. ∀k:num. T ∈ O ∧ k < G.size ⇒ c(T, k) = Σ_{x∈P(T)} γ(T, x, k)",
				"∀T:A. T ∈ O ⇒ ω(T) = Σ_{ζ∈Λ(T)} Π_{x∈P(T)} φ(T, ζ, x)",
				"∀T:A. T ∈ O ⇒ 36 * a * Σ_{x∈P(T)} s(T, x) ≤ μ(T)",
				"∀T:A. ∀z:(C → num). T ∈ O ∧ z ∈ «choices»(T) ⇒ e'(ξ(T, z)) = Σ_{x∈P(T)} (η(T, x) + ε(T, x, z(x)))",
				"∀T:A. ∀z:(C → num). ∀k:num. " +
					"    T ∈ O ∧ z ∈ «choices»(T) ∧ k < G.size + 4 ⇒ c'(ξ(T, z), k) = «tariff»(T, z, k)",
				"∀T:A. ∀z:(C → num). " +
					"    T ∈ O ∧ z ∈ «choices»(T) ⇒ ω'(ξ(T, z)) = Σ_{ζ∈Λ(T)} Π_{x∈P(T)} ψ(T, ζ, x, z(x))",
				"∀T:A. T ∈ O ⇒ finite(Λ(T)) ∧ card(Λ(T)) ≤ 2 ^ (H * Σ_{x∈P(T)} s(T, x))",
				"∀T:A. ∀ζ:E. ∀x:C. " +
					"    T ∈ O ∧ ζ ∈ Λ(T) ∧ x ∈ P(T) ⇒ " +
					"    |φ(T, ζ, x)| ≤ 2 ^ (F * w) ∧ " +
					"    real_of_int(φ(T, ζ, x)) = " +
					"    Σ_{j<r(T, x)} real_zpow(&2, ε(T, x, j)) * real_of_int(ψ(T, ζ, x, j))",
				"∀T:A. ∀ζ:E. ∀x:C. ∀j:num. " +
					"    T ∈ O ∧ ζ ∈ Λ(T) ∧ x ∈ P(T) ∧ j < r(T, x) ⇒ |ψ(T, ζ, x, j)| ≤ 2 ^ (F * w)",
				"∀T:A. ∀x:C. T ∈ O ∧ x ∈ P(T) ⇒ 0 < m(T, x) ∧ r(T, x) ≤ 2 ^ (F * w)",
				"U ∈ «old accepted»",
				"μ(U) ≤ N",
			},
			Conclusion: "real_near(1, " +
				"    &1 / &2 ^ (v + 2 * N), " +
				"    «old value»(U), " +
				"    Σ_{z∈«accepted choices»(U)} «new value»(ξ(U, z)))",
			Abbrev: Abbrev{
				{Name: "gated", Text: "{z:C → num | " +
					"    z ∈ «choices»(U) ∧ " +
					"    disk_gate_passes(disk_clip_gate(G, N, L * w * N), b, «tariff»(U, z)) ∧ " +
					"    b + Σ_{x∈P(U)} η(U, x) + Σ_{x∈P(U)} ε(U, x, z(x)) ≤ &0}"},
				{Name: "summed value", Text: "λz:(C → num). " +
					"    real_zpow(&2, b + Σ_{x∈P(U)} η(U, x) + Σ_{x∈P(U)} ε(U, x, z(x))) * " +
					"    real_of_int(Σ_{ζ∈Λ(U)} Π_{x∈P(U)} ψ(U, ζ, x, z(x)))"},
			},
		}, func(
			arg *Argument,
			O *Expr[Set[A]],
			Q *Expr[Set[B]],
			P *Arrow[A, Set[C]],
			ξ *Arrow2[A, Fun[C, Nat], B],
			Λ *Arrow[A, Set[E]],
			μ *Arrow[A, Nat],
			e, ω *Arrow[A, Int],
			ePrime, ωPrime *Arrow[B, Int],
			c *Arrow2[A, Nat, Int],
			cPrime *Arrow2[B, Nat, Int],
			φ *Expr[Fun3[A, E, C, Int]],
			ψ Term,
			r, m, s *Arrow2[A, C, Nat],
			η *Arrow2[A, C, Int],
			ε, γ *Expr[Fun3[A, C, Nat, Int]],
			G *Expr[disk_knit.DiskGate],
			a, δ, F, L, w, v, H, N *Expr[Nat],
			b *Expr[Int],
			U *Expr[A],
			positiveA, positiveδ, positiveW, wide, room, finiteParts, expansionsAreNew, volumes, exponents, charges,
			weights, stubs, newExponents, newCharges, newWeights, labellings, partValues, alternativeValues,
			sized, accepted, smallVolume Fact,
		) {
			partsOfU := P.Apply(U)
			oldExponents := arg.TermAs[Fun[C, Int]]("η(U)")
			masses := arg.TermAs[Fun[C, Nat]]("m(U)")
			gate := arg.Conjuncts(
				accepted,
				"U is an old term",
				"which G passes",
				"with a nonpositive old exponent")
			old, oldGatePasses, oldExponentPasses := gate[0], gate[1], gate[2]
			finite := arg.Have(
				"U has finitely many parts",
				"finite(P(U))",
				By(old, finiteParts))
			oldGate := arg.Have(
				"G passes the sums of the old charges, which are the charges of U",
				"disk_gate_passes(G, b, λk:num. Σ_{x∈P(U)} γ(U, x, k))",
				Unfold(disk_knit.DiskGatePassesDef),
				By(old, oldGatePasses, charges.At(U)))
			totals := arg.Have(
				"the old exponents sum to the nonpositive exponent of U and the masses to its volume, at most N",
				"b + Σ_{x∈P(U)} η(U, x) ≤ &0 ∧ Σ_{x∈P(U)} m(U, x) ≤ N",
				ByArith(old, oldExponentPasses, smallVolume, exponents.At(U), volumes.At(U)))
			positiveParts := arg.Have(
				"each part of U has positive mass",
				"∀x:C. x ∈ P(U) ⇒ 0 < m(U, x)",
				By(old, sized.At(U)))
			few := arg.Have(
				"so there are at most N parts, no more than the masses they sum",
				"card(P(U)) ≤ N",
				ByArith(totals, finite, positiveParts, nat_sum.CardLeSumOfPositive.At(partsOfU, masses)))
			shrunk := arg.Have(
				"the stubs are at most a times as many, a being positive",
				"Σ_{x∈P(U)} s(U, x) ≤ a * Σ_{x∈P(U)} s(U, x)",
				ByArith(positiveA))
			stubRoom := arg.Have(
				"36a times the stubs fit the volume, at most N, so H times the stubs is at most H·N",
				"H * Σ_{x∈P(U)} s(U, x) ≤ H * N",
				ByArith(old, smallVolume, shrunk, stubs.At(U)))
			labelled := arg.Have(
				"so U has at most 2^(H·N) labellings",
				"finite(Λ(U)) ∧ card(Λ(U)) ≤ 2 ^ (H * N)",
				ByArith(
					old,
					stubRoom,
					labellings.At(U),
					nat_order.PowTwoMonotone.At(
						arg.TermAs[Nat]("H * Σ_{x∈P(U)} s(U, x)"),
						arg.TermAs[Nat]("H * N"))))
			roomy := arg.Have(
				"the density 2δ is positive, and the width F·w·N has room for the labellings and the precision",
				"0 < 2 * δ ∧ H * N + (v + 2 * N) ≤ F * w * N",
				ByArith(positiveδ, room))
			clippedValue := arg.Have(
				"ClipFibre at the parts of U: the old term in sums is close to the sum over the gated choices",
				"real_near(1, "+
					"    &1 / &2 ^ (v + 2 * N), "+
					"    real_zpow(&2, b + Σ_{x∈P(U)} η(U, x)) * real_of_int(Σ_{ζ∈Λ(U)} Π_{x∈P(U)} φ(U, ζ, x)), "+
					"    Σ_{z∈«gated»} «summed value»(z))",
				By(
					finite,
					labelled,
					roomy,
					positiveW,
					wide,
					few,
					old,
					sized.At(U),
					partValues.At(U),
					alternativeValues.At(U),
					oldGate,
					totals,
					At(
						ClipFibre,
						partsOfU,
						Λ.Apply(U),
						arg.TermAs[Fun[C, Nat]]("r(U)"),
						masses,
						oldExponents,
						arg.TermAs[Fun2[C, Nat, Int]]("ε(U)"),
						arg.TermAs[Fun2[C, Nat, Int]]("γ(U)"),
						G,
						arg.TermAs[Fun2[E, C, Int]]("φ(U)"),
						arg.TermAs[Fun3[E, C, Nat, Int]]("ψ(U)"),
						arg.TermAs[Nat]("2 * δ"),
						F,
						L,
						w,
						N,
						arg.TermAs[Nat]("H * N"),
						arg.TermAs[Nat]("v + 2 * N"),
						b)))
			split := arg.Have(
				"the exponent of an expansion is the sum of the old exponents plus the sum of the shifts",
				Statement{
					Binders: "∀z:(C → num).",
					Hypotheses: []string{
						"z ∈ «choices»(U)",
					},
					Conclusion: "b + e'(ξ(U, z)) = b + Σ_{x∈P(U)} η(U, x) + Σ_{x∈P(U)} ε(U, x, z(x))",
				},
				Derive(func(f *Argument) {
					z := f.FixAs[Fun[C, Nat]]("z")
					choice := f.Assume()
					f.Show(
						"the sum of the theorem, split in two",
						ByArith(
							old,
							choice,
							finite,
							newExponents.At(U, z),
							int_sum.Add.At(partsOfU, oldExponents, f.TermAs[Fun[C, Int]]("λx:C. ε(U, x, z(x))"))))
				}))
			sameGate := arg.Have(
				"so an expansion is accepted exactly when its choice is gated",
				"∀z:(C → num). z ∈ «choices»(U) ⇒ (ξ(U, z) ∈ «new accepted» ⇔ z ∈ «gated»)",
				Derive(func(f *Argument) {
					z := f.FixAs[Fun[C, Nat]]("z")
					choice := f.Assume()
					coordinates := f.Have(
						"the clipped gate reads the charge of the expansion as the tariff of the choice",
						"disk_gate_passes(disk_clip_gate(G, N, L * w * N), b, c'(ξ(U, z))) ⇔ "+
							"disk_gate_passes(disk_clip_gate(G, N, L * w * N), b, «tariff»(U, z))",
						By(
							old,
							choice,
							newCharges.At(U, z),
							At(
								clipped,
								G,
								N,
								f.TermAs[Nat]("L * w * N"),
								b,
								f.TermAs[Fun[Nat, Int]]("c'(ξ(U, z))"),
								f.TermAs[Fun[Nat, Int]]("«tariff»(U, z)"))))
					exponent := f.Have(
						"and the exponent test reads the two sums",
						"b + e'(ξ(U, z)) ≤ &0 ⇔ b + Σ_{x∈P(U)} η(U, x) + Σ_{x∈P(U)} ε(U, x, z(x)) ≤ &0",
						ByArith(choice, split.At(z)))
					f.Show(
						"the expansion being a new term, the two gates and the two exponent tests agree",
						BySets(old, choice, expansionsAreNew.At(U, z), coordinates, exponent))
				}))
			sameChoices := arg.Have(
				"the accepted choices are the gated ones",
				"«accepted choices»(U) = «gated»",
				BySets(sameGate))
			sameValue := arg.Have(
				"and at a gated choice the value of the expansion is the value in sums",
				"∀z:(C → num). z ∈ «gated» ⇒ «new value»(ξ(U, z)) = «summed value»(z)",
				Derive(func(f *Argument) {
					z := f.FixAs[Fun[C, Nat]]("z")
					gated := f.Assume()
					choice := f.Have(
						"a gated choice is a choice",
						"z ∈ «choices»(U)",
						BySets(gated))
					f.Show(
						"its exponent and its weight are the sums",
						By(old, choice, split.At(z), newWeights.At(U, z)))
				}))
			sameSum := arg.Have(
				"so the sum over the accepted expansions is the sum over the gated choices",
				"Σ_{z∈«accepted choices»(U)} «new value»(ξ(U, z)) = Σ_{z∈«gated»} «summed value»(z)",
				By(
					sameChoices,
					sameValue,
					real_sum.Congruence.At(
						arg.TermAs[Set[Fun[C, Nat]]]("«gated»"),
						arg.TermAs[Fun[Fun[C, Nat], Real]]("λz:(C → num). «new value»(ξ(U, z))"),
						arg.TermAs[Fun[Fun[C, Nat], Real]]("«summed value»"))))
			arg.Show(
				"and the old term in sums is the value of U",
				By(clippedValue, sameSum, old, exponents.At(U), weights.At(U)))
		})

		// The sum over a fibre: when the terms of Q over an old term U are the one-to-one image of
		// the choices of U under its expansion, the terms of a part W of Q over U are the image of
		// the choices whose expansion lies in W, and a sum over them is the sum over those choices.
		fibreSum := ctx.Lemma(Statement{
			Binders: "∀Q W:set(B). " +
				"∀π:(B → A). " +
				"∀P:(A → set(C)). " +
				"∀ξ:(A → (C → num) → B). " +
				"∀r:(A → C → num). " +
				"∀g:(B → real). " +
				"∀U:A.",
			Hypotheses: []string{
				"W ⊆ Q",
				"bijective_on(«choices»(U), {S:B | S ∈ Q ∧ π(S) = U}, ξ(U))",
			},
			Conclusion: "Σ_{S∈{S:B | S ∈ W ∧ π(S) = U}} g(S) = " +
				"Σ_{z∈{z:C → num | z ∈ «choices»(U) ∧ ξ(U, z) ∈ W}} g(ξ(U, z))",
		}, func(
			arg *Argument,
			Q, W *Expr[Set[B]],
			π *Arrow[B, A],
			P *Arrow[A, Set[C]],
			ξ *Arrow2[A, Fun[C, Nat], B],
			r *Arrow2[A, C, Nat],
			g *Arrow[B, Real],
			U *Expr[A],
			inside, bijective Fact,
		) {
			expansion := arg.TermAs[Fun[Fun[C, Nat], B]]("ξ(U)")
			landing := arg.TermAs[Set[Fun[C, Nat]]]("{z:C → num | z ∈ «choices»(U) ∧ ξ(U, z) ∈ W}")
			onto := arg.Conjuncts(
				arg.Unfolded(bijective, functions.BijectiveOnDef),
				"the expansion is one to one on the choices of U",
				"and carries them onto the terms of Q over U")
			injective, asImage := onto[0], onto[1]
			fibre := arg.Have(
				"the terms of W over U are the image of the choices landing in W",
				"{S:B | S ∈ W ∧ π(S) = U} = image(ξ(U), {z:C → num | z ∈ «choices»(U) ∧ ξ(U, z) ∈ W})",
				Derive(func(f *Argument) {
					f.Do(Simp(Fwd(set_basic.Extension)))
					f.FixAs[B]("S")
					f.Iff()
					f.Forward(
						"a term of W over U is the expansion of a choice, which lands in W with it",
						func(p *Argument, inFibre Fact) {
							_, expands := p.ObtainAs[Fun[C, Nat]](
								"a term of Q over U is the expansion of a choice",
								"∃z:(C → num). z ∈ «choices»(U) ∧ S = ξ(U, z)",
								BySets(inFibre, inside, asImage))
							p.Show(
								"and that choice lands in W, its expansion being S",
								BySets(inFibre, expands))
						})
					f.Backward(
						"the expansion of a choice landing in W is a term of W over U",
						func(p *Argument, inImage Fact) {
							_, expands := p.ObtainAs[Fun[C, Nat]](
								"a member of the image is the expansion of a choice landing in W",
								"∃z:(C → num). z ∈ {z:C → num | z ∈ «choices»(U) ∧ ξ(U, z) ∈ W} ∧ S = ξ(U, z)",
								BySets(inImage))
							p.Show(
								"which lies in W, and over U as every expansion of a choice does",
								BySets(expands, asImage))
						})
				}))
			subset := arg.Have(
				"the choices landing in W are choices",
				"{z:C → num | z ∈ «choices»(U) ∧ ξ(U, z) ∈ W} ⊆ «choices»(U)",
				BySets())
			restricted := arg.Have(
				"on which the expansion stays one to one",
				"injective_on({z:C → num | z ∈ «choices»(U) ∧ ξ(U, z) ∈ W}, ξ(U))",
				By(
					injective,
					subset,
					functions.InjectiveOnSubset.At(expansion, landing, arg.TermAs[Set[Fun[C, Nat]]]("«choices»(U)"))))
			reindexed := arg.Have(
				"so a sum over the image is the sum over the choices landing in W",
				"Σ_{S∈image(ξ(U), {z:C → num | z ∈ «choices»(U) ∧ ξ(U, z) ∈ W})} g(S) = "+
					"Σ_{z∈{z:C → num | z ∈ «choices»(U) ∧ ξ(U, z) ∈ W}} g(ξ(U, z))",
				By(restricted, real_sum.Image.At(landing, expansion, g), functions.ComposeApply.At(g, expansion)))
			arg.Show(
				"and the image is the fibre",
				By(fibre, reindexed))
		})

		return ctx.Theorem(headline, func(
			arg *Argument,
			O *Expr[Set[A]],
			Q *Expr[Set[B]],
			π *Arrow[B, A],
			P *Arrow[A, Set[C]],
			ξ *Arrow2[A, Fun[C, Nat], B],
			Λ *Arrow[A, Set[E]],
			μ *Arrow[A, Nat],
			μPrime *Arrow[B, Nat],
			e, ω *Arrow[A, Int],
			ePrime, ωPrime *Arrow[B, Int],
			c *Arrow2[A, Nat, Int],
			cPrime *Arrow2[B, Nat, Int],
			φ *Expr[Fun3[A, E, C, Int]],
			ψ Term,
			r, m, t, s *Arrow2[A, C, Nat],
			mPrime *Expr[Fun3[A, C, Nat, Nat]],
			η *Arrow2[A, C, Int],
			ε, γ *Expr[Fun3[A, C, Nat, Int]],
			G *Expr[disk_knit.DiskGate],
			a, K, δ, F, L, w, v, H, N, D *Expr[Nat],
			b *Expr[Int],
			finiteO, finiteQ, positiveA, positiveδ, positiveW, wide, room, depth, fewWithinQuota,
			nonzeroWithinQuota, over, finiteParts, fibres, volumes, exponents, charges, weights, terminals,
			stubs, newVolumes, newExponents, newCharges, newWeights, labellings, partValues,
			alternativeValues, sized, lower, allowance Fact,
		) {
			oldAccepted := arg.TermAs[Set[A]]("«old accepted»")
			newAccepted := arg.TermAs[Set[B]]("«new accepted»")
			oldValue := arg.TermAs[Fun[A, Real]]("«old value»")
			newValue := arg.TermAs[Fun[B, Real]]("«new value»")
			positiveL := arg.Have(
				"the window is positive",
				"0 < L",
				ByArith(wide, positiveδ))
			positiveMass := arg.Have(
				"every part has positive mass",
				"∀T:A. ∀x:C. T ∈ O ∧ x ∈ P(T) ⇒ 0 < m(T, x)",
				By(sized))
			fibresOver := arg.Have(
				"the new terms over an old term are the one-to-one image of its choices",
				Statement{
					Binders: "∀T:A.",
					Hypotheses: []string{
						"T ∈ O",
					},
					Conclusion: "{S:B | S ∈ Q ∧ π(S) = T} = image(ξ(T), «choices»(T)) ∧ " +
						"injective_on(«choices»(T), ξ(T))",
				},
				Unfold(functions.BijectiveOnDef),
				By(fibres))
			expansionsAreNew := arg.Have(
				"the expansions of an old term are new terms",
				"∀T:A. ∀z:(C → num). T ∈ O ∧ z ∈ «choices»(T) ⇒ ξ(T, z) ∈ Q",
				Derive(func(f *Argument) {
					T := f.FixAs[A]("T")
					f.FixAs[Fun[C, Nat]]("z")
					choice := f.Assume()
					f.Show(
						"they make up the fibre over it",
						BySets(choice, fibresOver.At(T)))
				}))
			kept := arg.Have(
				"an accepted new term lies over an accepted old term of volume at most N, and keeps the budget",
				"∀S:B. S ∈ «new accepted» ⇒ π(S) ∈ «old accepted» ∧ μ(π(S)) ≤ N ∧ a * μ'(S) ≤ N ∧ -&D ≤ b + e'(S)",
				Derive(func(f *Argument) {
					S := f.FixAs[B]("S")
					accepted := f.Assume()
					under := π.Apply(S)
					isNew := f.Have(
						"it is a new term",
						"S ∈ Q",
						BySets(accepted))
					old := f.Have(
						"over an old term",
						"π(S) ∈ O",
						By(isNew, over))
					z, expands := f.ObtainAs[Fun[C, Nat]](
						"and the expansion of a choice z of alternatives for the parts of that old term",
						"∃z:(C → num). z ∈ «choices»(π(S)) ∧ S = ξ(π(S), z)",
						BySets(isNew, old, fibresOver.At(under)))
					expansionAccepted := f.Have(
						"so that expansion is accepted",
						"ξ(π(S), z) ∈ «new accepted»",
						By(accepted, expands))
					bounds := f.Have(
						"an accepted expansion lies over an accepted old term of volume at most N and keeps the budget",
						"π(S) ∈ «old accepted» ∧ μ(π(S)) ≤ N ∧ a * μ'(ξ(π(S), z)) ≤ N ∧ -&D ≤ b + e'(ξ(π(S), z))",
						By(
							positiveL,
							positiveW,
							depth,
							finiteParts,
							volumes,
							exponents,
							charges,
							terminals,
							stubs,
							newVolumes,
							newExponents,
							newCharges,
							positiveMass,
							lower,
							allowance,
							old,
							expands,
							expansionAccepted,
							At(
								budget,
								O,
								Q,
								P,
								ξ,
								μ,
								μPrime,
								e,
								ePrime,
								c,
								cPrime,
								r,
								m,
								t,
								s,
								mPrime,
								η,
								ε,
								γ,
								G,
								a,
								K,
								δ,
								L,
								w,
								N,
								D,
								b,
								under,
								z)))
					f.Show(
						"and that expansion is S",
						By(Normalized, bounds, expands))
				}))
			fibreNear := arg.Have(
				"each accepted old term within quota is close to the sum over its fibre of accepted new terms",
				Statement{
					Binders: "∀T:A.",
					Hypotheses: []string{
						"T ∈ «within quota»",
					},
					Conclusion: "real_near(1, " +
						"    &1 / &2 ^ (v + 2 * N), " +
						"    «old value»(T), " +
						"    Σ_{S∈{S:B | S ∈ «new accepted» ∧ π(S) = T}} «new value»(S))",
				},
				Derive(func(f *Argument) {
					T := f.FixAs[A]("T")
					inQuota := f.Assume()
					which := f.Conjuncts(
						inQuota,
						"T is an accepted old term",
						"of volume at most N")
					acceptedOld, smallVolume := which[0], which[1]
					old := f.Have(
						"T is an old term",
						"T ∈ O",
						BySets(acceptedOld))
					nearExpansions := f.Have(
						"it is close to the sum over its accepted expansions",
						"real_near(1, "+
							"    &1 / &2 ^ (v + 2 * N), "+
							"    «old value»(T), "+
							"    Σ_{z∈«accepted choices»(T)} «new value»(ξ(T, z)))",
						By(
							positiveA,
							positiveδ,
							positiveW,
							wide,
							room,
							finiteParts,
							expansionsAreNew,
							volumes,
							exponents,
							charges,
							weights,
							stubs,
							newExponents,
							newCharges,
							newWeights,
							labellings,
							partValues,
							alternativeValues,
							sized,
							acceptedOld,
							smallVolume,
							At(
								near,
								O,
								Q,
								P,
								ξ,
								Λ,
								μ,
								e,
								ω,
								ePrime,
								ωPrime,
								c,
								cPrime,
								φ,
								ψ,
								r,
								m,
								s,
								η,
								ε,
								γ,
								G,
								a,
								δ,
								F,
								L,
								w,
								v,
								H,
								N,
								b,
								T)))
					newInside := f.Have(
						"the accepted new terms are new terms",
						"«new accepted» ⊆ Q",
						BySets())
					f.Show(
						"which is the sum over its fibre, the one-to-one image of its accepted choices",
						By(
							nearExpansions,
							old,
							fibres.At(T),
							newInside,
							At(fibreSum, Q, newAccepted, π, P, ξ, r, newValue, T)))
				}))
			inside := arg.Have(
				"the accepted terms are among the terms",
				"«old accepted» ⊆ O ∧ «new accepted» ⊆ Q",
				BySets())
			finite := arg.Have(
				"so they are finitely many",
				"finite(«old accepted») ∧ finite(«new accepted»)",
				By(
					finiteO,
					finiteQ,
					inside,
					finite_set.FiniteSubset.At(oldAccepted, O),
					finite_set.FiniteSubset.At(newAccepted, Q)))
			quotaInside := arg.Have(
				"the accepted old terms within quota are accepted old terms",
				"«within quota» ⊆ «old accepted»",
				BySets())
			lands := arg.Have(
				"the accepted new terms lie over accepted old terms",
				"image(π, «new accepted») ⊆ «old accepted»",
				BySets(kept))
			newVanish := arg.Have(
				"no accepted new term lies over an old term outside the quota",
				"∀S:B. S ∈ «new accepted» ∧ π(S) ∉ «within quota» ⇒ «new value»(S) = &0",
				BySets(kept))
			oldVanish := arg.Have(
				"an accepted old term outside the quota has value 0",
				"∀T:A. T ∈ «old accepted» ∧ T ∉ «within quota» ⇒ «old value»(T) = &0",
				Derive(func(f *Argument) {
					T := f.FixAs[A]("T")
					outside := f.Assume()
					weightless := f.Have(
						"its weight is 0, a nonzero weight putting it within quota",
						"ω(T) = &0",
						BySets(outside, nonzeroWithinQuota.At(T)))
					f.Show(
						"and its value is a multiple of its weight",
						ByArith(weightless, real_int.OfNumBridge.At(f.TermAs[Nat]("0"))))
				}))
			summed := arg.Have(
				"NearFibres: over the at most 2^v accepted old terms within quota the errors add up to 2^(-2N)",
				"real_near(1, "+
					"    &1 / &2 ^ (2 * N), "+
					"    Σ_{T∈«old accepted»} «old value»(T), "+
					"    Σ_{S∈«new accepted»} «new value»(S))",
				By(
					finite,
					quotaInside,
					fewWithinQuota,
					nat_order.LessEqRefl,
					lands,
					oldVanish,
					newVanish,
					fibreNear,
					At(
						real_dyadic.NearFibres,
						arg.TermAs[Nat]("1"),
						v,
						arg.TermAs[Nat]("2 * N"),
						arg.TermAs[Nat]("v + 2 * N"),
						oldAccepted,
						arg.TermAs[Set[A]]("«within quota»"),
						newAccepted,
						π,
						oldValue,
						newValue)))
			arg.Show(
				"the sums are close, and every accepted new term keeps the budget",
				By(summed, kept))
		})
	}),
})}
