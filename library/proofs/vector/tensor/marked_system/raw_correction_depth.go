package marked_system

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/real/tower/real_construction"
	"github.com/euc-ai/xugo/library/registry"
)

// RawCorrectionDepth bounds the depth of every correction to the lift at j.
// Earlier lifts have a full step of spacing and the remainder at j has its own gain.
var RawCorrectionDepth = rawCorrectionDepthThm{family.Add(registry.ProofEntry{
	Name: "RawCorrectionDepth",
	Key:  "prop_a486860a72562df1",
	Build: family.Theorem(Statement{
		Binders: "∀L j:num. ∀q K h z e:real. ∀H:(prod(num, num) → real). ∀v:prod(num, num).",
		Hypotheses: []string{
			"0 < L",
			"&L ≤ q * K",
			"&0 ≤ z",
			"&2 * (q * K) * h ≤ z",
			"&2 * e * (q * K) ≤ &1",
			"∀i:num. i < L ⇒ (-(&i / &L) - e) * z ≤ H((i, 0))",
			"∀i:num. i ≤ L ⇒ (&1 / (q * K) - &i / &L - e) * z ≤ H((i, 1))",
			"v ∈ delete({w:prod(num, num) | w ∈ slot_positions(L) ∧ fst(w) ≤ j}, (j, 0))",
		},
		Conclusion: "h - &j / &L * z ≤ H(v)",
	},
		func(
			a *Argument,
			L, j *Expr[Nat],
			q, K, h, z, e *Expr[Real],
			H *Arrow[Prod[Nat, Nat], Real],
			v *Expr[Prod[Nat, Nat]],
			length, bound, nonnegative, gradient, errorBound, lifts, remainders, correction Fact,
		) {
			i := a.TermAs[Nat]("fst(v)")
			positions := a.Unfolded(correction, SlotPositionsDef)
			tags := a.Have(
				"Removing the lift at j leaves earlier lifts and remainders through j",
				"(v = (fst(v), 0) ∧ fst(v) < L ∧ fst(v) < j) ∨ (v = (fst(v), 1) ∧ fst(v) ≤ L ∧ fst(v) ≤ j)",
				BySets(positions, pairs.Fst, nat_order.LessEqSplit.At(i, j)))
			size := a.Have(
				"The denominator qK dominates this prime's digit count",
				"&0 < &L ∧ &L ≤ q * K ∧ &0 < q * K",
				ByArith(length, bound))
			room := a.Have(
				"The error takes at most half a step and the tap fits in the other half",
				"&0 ≤ z ∧ &2 * e ≤ &1 / (q * K) ∧ &2 * h ≤ &1 / (q * K) * z",
				ByArith(size, nonnegative, gradient, errorBound))
			gap := a.Have(
				"Distinct indices have at least the common spacing",
				"(fst(v) < j ⇒ &fst(v) / &L + &1 / (q * K) ≤ &j / &L) ∧ (fst(v) ≤ j ⇒ &fst(v) / &L ≤ &j / &L)",
				ByArith(size))
			cover := a.Have(
				"After the loss, the gain still covers the tap height",
				"h ≤ (&1 / (q * K) - e) * z",
				ByArith(room))
			threshold := a.Have(
				"Use either the index gap or the remainder gain",
				"(&fst(v) / &L + &1 / (q * K) ≤ &j / &L ⇒ h - &j / &L * z ≤ (-(&fst(v) / &L) - e) * z) ∧ "+
					"(&fst(v) / &L ≤ &j / &L ⇒ h - &j / &L * z ≤ (&1 / (q * K) - &fst(v) / &L - e) * z)",
				ByArith(room, cover))
			depth := a.Have(
				"Use the spacing for lower lifts and the gain for every remainder",
				"(fst(v) < j ⇒ h - &j / &L * z ≤ (-(&fst(v) / &L) - e) * z) ∧ "+
					"(fst(v) ≤ j ⇒ h - &j / &L * z ≤ (&1 / (q * K) - &fst(v) / &L - e) * z)",
				By(gap, room, threshold))
			a.Show(
				"The digit estimate for either tag reaches the requested depth",
				By(tags, lifts.At(i), remainders.At(i), depth, real_construction.LessEqTrans))
		}),
})}
