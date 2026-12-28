package marked_system

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/probe_limit"
	"github.com/euc-ai/xugo/library/registry"
)

// RawCorrectionTap supplies the correction at depth h − jz/L. Removing
// the degree-j lift leaves a finite set of slots whose readings all reach
// this depth, and the homomorphism makes their sum admissible in Y.
var RawCorrectionTap = rawCorrectionTapThm{family.Add(registry.ProofEntry{
	Name: "RawCorrectionTap",
	Key:  "prop_9a73f58a92601b3b",
	Build: family.Theorem(Statement{
		Binders: "∀U:set(set(D)). " +
			"∀K:(D → field_ops(A)). " +
			"∀ν:(D → A → real). " +
			"∀p:(D → site_tensor(A, num → real) → real). " +
			"∀C:(D → cone_context(A)). " +
			"∀L j:num. " +
			"∀q M h z e:real. " +
			"∀Q Y:group_ops(num). " +
			"∀I:prod(real, real). " +
			"∀H:(prod(num, num) → real). " +
			"∀f:(prod(num, num) → D → (num → num) → num). " +
			"∀τ:(num → num).",
		Hypotheses: []string{
			"probe_limit_system(U, K, ν, p)",
			"probe_limit_context(U, K, ν, C)",
			"abelian_group_on(Q)",
			"finite(Q.carrier)",
			"abelian_group_on(Y)",
			"finite(Y.carrier)",
			"fst(I) < snd(I)",
			"group_homomorphism(Q, Y, τ)",
			"0 < L",
			"&L ≤ q * M",
			"&0 ≤ z",
			"&2 * (q * M) * h ≤ z",
			"&2 * e * (q * M) ≤ &1",
			"∀i:num. i < L ⇒ (-(&i / &L) - e) * z ≤ H((i, 0))",
			"∀i:num. i ≤ L ⇒ (&1 / (q * M) - &i / &L - e) * z ≤ H((i, 1))",
			"∀v:prod(num, num). v ∈ slot_positions(L) ⇒ «reading»(v)",
		},
		Conclusion: "probe_limit_argument(U, C, λi:D. Y, λi:D. I, «correction») ∧ " +
			"probe_limit_supplied(U, " +
			"    K, " +
			"    ν, " +
			"    p, " +
			"    C, " +
			"    λi:D. probe_tap(K(i), Y, I, depth_site(«depth»)), " +
			"    «correction»)",
		Abbrev: Abbrev{
			{Name: "rest", Text: "delete({w:prod(num, num) | w ∈ slot_positions(L) ∧ fst(w) ≤ j}, (j, 0))"},
			{Name: "depth", Text: "h - &j / &L * z"},
			{Name: "reading", Text: "λw:prod(num, num). " +
				"    probe_limit_argument(U, C, λi:D. Q, λi:D. I, f(w)) ∧ " +
				"    probe_limit_supplied(U, K, ν, p, C, λi:D. probe_tap(K(i), Q, I, depth_site(H(w))), f(w))"},
			{Name: "correction", Text: "λi:D. λx:(num → num). " +
				"    module_sum(Y.mul, Y.one, «rest», λv:prod(num, num). τ(f(v, i, x)))"},
		},
	},
		func(
			a *Argument,
			U *Expr[Set[Set[D]]],
			K *Arrow[D, FieldOps[A]],
			ν *Arrow2[D, A, Real],
			p *Arrow2[D, SiteTensor[A, Fun[Nat, Real]], Real],
			C *Arrow[D, ConeContext[A]],
			L, j *Expr[Nat],
			q, M, h, z, e *Expr[Real],
			Q, Y *Expr[GroupOps[Nat]],
			I *Expr[Prod[Real, Real]],
			H *Arrow[Prod[Nat, Nat], Real],
			f *Expr[Fun3[Prod[Nat, Nat], D, Fun[Nat, Nat], Nat]],
			τ *Arrow[Nat, Nat],
			system, context, groupQ, finiteQ, groupY, finiteY, width, hom Fact,
			positive, scale, nonnegative, height, errorBound, lifts, remainders, readings Fact,
		) {
			type slot = Prod[Nat, Nat]
			rest := a.TermAs[Set[slot]]("«rest»")
			inside := a.Have(
				"Deleting the lift from the prefix only removes slots",
				"«rest» ⊆ slot_positions(L)",
				BySets())
			finite := a.Have(
				"The remaining slots form a finite set",
				"finite(«rest»)",
				By(
					inside,
					RawSlotRouting.At(L),
					finite_set.FiniteSubset.At(rest, a.TermAs[Set[slot]]("slot_positions(L)"))))
			inputs := a.Have(
				"Every remaining reading is supplied at or above the correction depth",
				"∀v:prod(num, num). v ∈ «rest» ⇒ «depth» ≤ H(v) ∧ «reading»(v)",
				Derive(func(b *Argument) {
					v := b.FixAs[slot]("v")
					retained := b.Assume()
					original := b.Have(
						"The retained slot has its original reading",
						"v ∈ slot_positions(L)",
						BySets(retained))
					b.Show(
						"The two tag bounds give the required depth after excluding the lift",
						By(
							lifts,
							remainders,
							readings.At(v),
							positive,
							scale,
							nonnegative,
							errorBound,
							height,
							retained,
							original,
							RawCorrectionDepth.At(L, j, q, M, h, z, e, H, v)))
				}))
			admissible := a.Have(
				"Mapping the readings into Y and summing preserves admissibility",
				"probe_limit_argument(U, C, λi:D. Y, λi:D. I, «correction»)",
				By(
					groupY,
					finite,
					inputs,
					hom,
					system,
					probe_limit.ProbeLimitSystemDef.At(U, K, ν, p),
					RawCorrectionArgument.At(U, C, rest, Q, Y, I, f, τ)))
			a.Show(
				"Supply the admissible sum at the common lower depth",
				By(
					groupQ,
					groupY,
					finiteQ,
					finiteY,
					finite,
					inputs,
					width,
					context,
					system,
					admissible,
					RawCorrectionSupply.At(U, K, ν, p, C, rest, Q, Y, I, f, H, a.TermAs[Real]("«depth»"), τ)))
		}),
})}
