package disk_bundle_round

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/disk_compression/catalog_round"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/disk_compression/disk_knit"
	"github.com/euc-ai/xugo/library/proofs/iterate/nat/nat_sum"
	"github.com/euc-ai/xugo/library/registry"
)

// ClipFibre — the fibre of an accepted old term: take parts P of an old configuration with charges
// c, exponents e and masses m, accepted by the old gate G with a nonpositive exponent and total
// mass at most N, and give part i the alternatives j < r(i) with exponent shifts ε(i, j), each
// charged ClipGate's tariff. If each data assignment y expands the old part values x(y, i) in the
// alternative values v(y, i, ·) with the bounds of ClipJointValue, then the old term, 2^(b + Σ e)
// times the summed product of the part values, is within 2^-n modulo 2 of the sum over the
// choices of alternatives that the clipped gate accepts with a nonpositive new exponent. At an
// accepted old term ClipGate turns the clipped gate into the clip of ClipJointValue, choice by
// choice, the alternatives of low shift being counted by their indicators.
var ClipFibre = clipFibreThm{family.Add(registry.ProofEntry{
	Name: "ClipFibre",
	Key:  "prop_4ed88b65ce3d191b",
	Build: family.Theorem(Statement{
		Binders: "∀P:set(A). " +
			"∀Y:set(E). " +
			"∀r m:(A → num). " +
			"∀e:(A → int). " +
			"∀ε c:(A → num → int). " +
			"∀G:disk_gate. " +
			"∀x:(E → A → int). " +
			"∀v:(E → A → num → int). " +
			"∀B C L w N u n:num. " +
			"∀b:int.",
		Hypotheses: []string{
			"finite(P)",
			"finite(Y)",
			"0 < B",
			"0 < w",
			"8 * B * (C + 2) ≤ L",
			"card(P) ≤ N",
			"card(Y) ≤ 2 ^ u",
			"u + n ≤ C * w * N",
			"∀i:A. i ∈ P ⇒ r(i) ≤ 2 ^ (C * w)",
			"∀y:E. ∀i:A. y ∈ Y ∧ i ∈ P ⇒ |x(y, i)| ≤ 2 ^ (C * w)",
			"∀y:E. ∀i:A. ∀j:num. y ∈ Y ∧ i ∈ P ∧ j < r(i) ⇒ |v(y, i, j)| ≤ 2 ^ (C * w)",
			"∀y:E. ∀i:A. " +
				"    y ∈ Y ∧ i ∈ P ⇒ " +
				"    real_of_int(x(y, i)) = Σ_{j<r(i)} real_zpow(&2, ε(i, j)) * real_of_int(v(y, i, j))",
			"disk_gate_passes(G, b, λk:num. Σ_{i∈P} c(i, k))",
			"b + Σ_{i∈P} e(i) ≤ &0",
			"Σ_{i∈P} m(i) ≤ N",
		},
		Conclusion: "real_near(1, " +
			"    &1 / &2 ^ n, " +
			"    real_zpow(&2, b + Σ_{i∈P} e(i)) * real_of_int(Σ_{y∈Y} Π_{i∈P} x(y, i)), " +
			"    Σ_{z∈«accepted»} real_zpow(&2, b + Σ_{i∈P} e(i) + Σ_{i∈P} ε(i, z(i))) * " +
			"    real_of_int(Σ_{y∈Y} Π_{i∈P} v(y, i, z(i))))",
		Abbrev: Abbrev{
			{Name: "choices", Text: "indexed_functions(P, λi:A. 0, λi:A. {j:num | j < r(i)})"},
			{Name: "new charges", Text: "λz:(A → num). λk:num. " +
				"    Σ_{i∈P} disk_clip_tariff(G.size, c(i), e(i), &m(i), &(B * disk_low_shift(L * w, ε(i, z(i)))), k)"},
			{Name: "accepted", Text: "{z:A → num | " +
				"    z ∈ «choices» ∧ " +
				"    disk_gate_passes(disk_clip_gate(G, N, L * w * N), b, «new charges»(z)) ∧ " +
				"    b + Σ_{i∈P} e(i) + Σ_{i∈P} ε(i, z(i)) ≤ &0}"},
		},
	},
		func(
			a *Argument,
			P *Expr[Set[A]],
			Y *Expr[Set[E]],
			r, m *Arrow[A, Nat],
			e *Arrow[A, Int],
			ε, c *Arrow2[A, Nat, Int],
			G *Expr[disk_knit.DiskGate],
			x *Arrow2[E, A, Int],
			v *Expr[Fun3[E, A, Nat, Int]],
			B, C, L, w, N, u, n *Expr[Nat],
			b *Expr[Int],
			finiteP, finiteY, positiveB, positiveW, wide, few, assignments, room, short, boundedX, boundedV,
			expansions, oldAccepted, nonpositive, volume Fact,
		) {
			gate := a.Have(
				"at each choice the clipped gate with a nonpositive new exponent is the clip of ClipJointValue",
				Statement{
					Binders: "∀z:(A → num).",
					Hypotheses: []string{
						"z ∈ «choices»",
					},
					Conclusion: "disk_gate_passes(disk_clip_gate(G, N, L * w * N), b, «new charges»(z)) ∧ " +
						"b + Σ_{i∈P} e(i) + Σ_{i∈P} ε(i, z(i)) ≤ &0 ⇔ " +
						"-&(L * w * N) ≤ b + Σ_{i∈P} e(i) ∧ " +
						"B * card({i:A | i ∈ P ∧ 2 * ε(i, z(i)) ≤ -&(L * w)}) ≤ N ∧ " +
						"b + Σ_{i∈P} e(i) + Σ_{i∈P} ε(i, z(i)) ≤ &0",
				},
				Derive(func(f *Argument) {
					f.FixAs[Fun[A, Nat]]("z")
					f.Assume()
					counted := f.Have(
						"the alternatives of low shift are counted by their indicators",
						"card({i:A | i ∈ P ∧ 2 * ε(i, z(i)) ≤ -&(L * w)}) = Σ_{i∈P} disk_low_shift(L * w, ε(i, z(i)))",
						Simp(Fwd(catalog_round.DiskLowShiftDef)),
						By(
							finiteP,
							nat_sum.CountByIndicator.At(
								P,
								f.TermAs[Fun[A, Bool]]("λi:A. 2 * ε(i, z(i)) ≤ -&(L * w)"))))
					f.Show(
						"ClipGate at the chosen alternatives, the old gate passing",
						By(
							finiteP,
							oldAccepted,
							nonpositive,
							volume,
							counted,
							At(
								catalog_round.ClipGate,
								P,
								c,
								e,
								f.TermAs[Fun[A, Int]]("λi:A. ε(i, z(i))"),
								m,
								G,
								B,
								L,
								w,
								N,
								b)))
				}))
			clipped := a.Have(
				"so the accepted choices are the clipped ones",
				"«accepted» = "+
					"{z:A → num | "+
					"    z ∈ «choices» ∧ "+
					"    -&(L * w * N) ≤ b + Σ_{i∈P} e(i) ∧ "+
					"    B * card({i:A | i ∈ P ∧ 2 * ε(i, z(i)) ≤ -&(L * w)}) ≤ N ∧ "+
					"    b + Σ_{i∈P} e(i) + Σ_{i∈P} ε(i, z(i)) ≤ &0}",
				BySets(gate))
			a.Show(
				"ClipJointValue at the old exponent b + Σ e",
				By(
					finiteP,
					finiteY,
					positiveB,
					positiveW,
					wide,
					nonpositive,
					few,
					assignments,
					room,
					short,
					boundedX,
					boundedV,
					expansions,
					clipped,
					At(
						ClipJointValue,
						P,
						Y,
						r,
						ε,
						x,
						v,
						B,
						C,
						L,
						w,
						N,
						u,
						n,
						a.TermAs[Int]("b + Σ_{i∈P} e(i)"))))
		}),
})}
