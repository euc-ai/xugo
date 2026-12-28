package catalog_round

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/iterate/int/int_bounds"
	"github.com/euc-ai/xugo/library/proofs/iterate/nat/nat_sum"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/registry"
)

// TariffBound — the charges a descriptor pays in a round are at most (K + 2)·Z in size: on at most
// K records of heat at most K and charges at most Z in size, with an exponent shift ε between
// −L·2w and (H + M)·2w, its volume Σ q^θ is at most K·q^K, each of its charges sums to at most K·Z
// in size, and once the buffer is at most Z each new charge — the volume, the density times the
// indicator of a low shift, and a charge moved by ε — is at most (K + 2)·Z in size. A record
// weighs at most q^K, q being positive; a charge is a sum of at most K integers at most Z in size
// (IntSumAbsBound); the low window lies inside the high one, the density being positive, so |ε| ≤
// (H + M)·2w; and K·q^K, the density and (H + M)·2w are summands of the buffer.
var TariffBound = tariffBoundThm{family.Add(registry.ProofEntry{
	Name: "TariffBound",
	Key:  "prop_d3d02c7c077b69b",
	Reading: "V is the set of rows of a descriptor, θ and c the heats and charges of the " +
		"old records and ε the exponent of an alternative; «q», the density B and the windows " +
		"L and H are the schedule's at a, K and M, with the patch width 2w. The new charges " +
		"are ClipGate's at B, L and 2w; a coordinate k is an old one or the old exponent's.",
	Build: family.Theorem(Statement{
		Binders: "∀V:set(A). ∀θ:(A → num). ∀c:(A → num → int). ∀ε:int. ∀a K M w Z:num.",
		Hypotheses: []string{
			"finite(V)",
			"card(V) ≤ K",
			"0 < a",
			"0 < K",
			"∀v:A. v ∈ V ⇒ θ(v) ≤ K",
			"∀v:A. ∀k:num. v ∈ V ⇒ |c(v, k)| ≤ int_of_num(Z)",
			"-int_of_num(«low»(a, K, M) * (2 * w)) ≤ ε",
			"ε ≤ int_of_num((«high»(a, K, M) + M) * (2 * w))",
			"«buffer»(a, K, M, w) ≤ Z",
		},
		Conclusion: "Σ_{v∈V} «q»(a, K) ^ θ(v) ≤ K * «q»(a, K) ^ K ∧ " +
			"Σ_{v∈V} «q»(a, K) ^ θ(v) ≤ (K + 2) * Z ∧ " +
			"«density»(a, K) * disk_low_shift(«low»(a, K, M) * (2 * w), ε) ≤ (K + 2) * Z ∧ " +
			"(∀k:num. |Σ_{v∈V} c(v, k)| ≤ int_of_num(K * Z) ∧ |Σ_{v∈V} c(v, k) + ε| ≤ int_of_num((K + 2) * Z))",
	},
		func(
			arg *Argument,
			V *Expr[Set[A]],
			θ *Arrow[A, Nat],
			c *Arrow2[A, Nat, Int],
			ε *Expr[Int],
			a, K, M, w, Z *Expr[Nat],
			finite, few, positiveA, positiveK, hot, charged, lower, upper, buffered Fact,
		) {
			q := arg.TermAs[Nat]("«q»(a, K)")
			powers := arg.Have(
				"a record of heat at most K weighs at most q^K, q being positive",
				"∀v:A. v ∈ V ⇒ «q»(a, K) ^ θ(v) ≤ «q»(a, K) ^ K",
				Derive(func(b *Argument) {
					v := b.FixAs[A]("v")
					inV := b.Assume()
					b.Show(
						"a power of a positive base grows with its exponent",
						ByArith(hot.At(v), inV, positiveA, nat_order.LessEqPow.At(q, θ.Apply(v), K)))
				}))
			volume := arg.Have(
				"so the volume of the at most K records is at most K·q^K",
				"Σ_{v∈V} «q»(a, K) ^ θ(v) ≤ K * «q»(a, K) ^ K",
				ByArith(
					finite,
					powers,
					few,
					nat_sum.Monotone.At(
						V,
						arg.TermAs[Fun[A, Nat]]("λv:A. «q»(a, K) ^ θ(v)"),
						arg.TermAs[Fun[A, Nat]]("λv:A. «q»(a, K) ^ K")),
					nat_sum.SumConst.At(V, arg.TermAs[Nat]("«q»(a, K) ^ K"))))
			costs := arg.Have(
				"each charge of the descriptor sums at most K charges at most Z in size",
				"∀k:num. |Σ_{v∈V} c(v, k)| ≤ int_of_num(K * Z)",
				Derive(func(b *Argument) {
					b.FixAs[Nat]("k")
					b.Show(
						"so it is at most card(V)·Z ≤ K·Z in size",
						ByArith(
							finite,
							few,
							charged,
							int_bounds.IntSumAbsBound.At(
								V,
								b.TermAs[Fun[A, Int]]("λv:A. c(v, k)"),
								b.TermAs[Int]("int_of_num(Z)")),
							nat_order.LessEqMulMono.At(Z, b.TermAs[Nat]("card(V)"), K)))
				}))
			nested := arg.Have(
				"the low window lies inside the high one, the density being positive",
				"«low»(a, K, M) ≤ «high»(a, K, M)",
				ByArith(positiveA, positiveK))
			windows := arg.Have(
				"both windows fit in the buffer",
				"«low»(a, K, M) * (2 * w) ≤ Z ∧ («high»(a, K, M) + M) * (2 * w) ≤ Z",
				ByArith(nested, buffered))
			shift := arg.Have(
				"so the shift is at most Z in size",
				"|ε| ≤ int_of_num(Z)",
				ByArith(lower, upper, windows))
			arg.Show(
				"the volume is at most K·q^K, and each new charge at most (K + 2)·Z in size",
				SplitConjAll(
					Case(
						"the volume is at most K·q^K",
						By(volume)),
					Case(
						"K·q^K is a summand of the buffer",
						ByArith(volume, buffered)),
					Case(
						"the density times an indicator is at most the density, a summand of the buffer",
						ByArith(buffered, At(DiskLowShiftDef, arg.TermAs[Nat]("«low»(a, K, M) * (2 * w)"), ε))),
					Case(
						"a charge is at most K·Z in size, and moved by the shift at most (K + 1)·Z",
						Derive(func(b *Argument) {
							k := b.FixAs[Nat]("k")
							b.Show(
								"by the bounds on the charge and on the shift",
								ByArith(costs.At(k), shift))
						}))))
		}),
})}
