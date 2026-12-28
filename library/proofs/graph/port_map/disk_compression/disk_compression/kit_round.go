package disk_compression

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/disk_compression/disk_window_connection"
	"github.com/euc-ai/xugo/library/registry"
)

// KitRound — one round on a family of kits, at any constants that fit: under the crossing rule
// there is a window constant M and, for every shrink α at least 2, a patch width W such that kits
// that are well at a width w, a charge cap Z and an area A under a gate bounded by D are replaced
// by kits that are well at the width 16384w, the cap (K + 2)Z and the area 36A under a gate of
// four more coordinates, bounded by D too, so that on every bundle within the terminal budget
// whose accepted tuples have volume at most the quota Q the two bundle sums agree within 2^(-2Q)
// modulo 2, and every tuple the new gate accepts has α times its volume at most Q and an exponent
// at least -D. M is the margin of ConnectedAlternatives and W its width at the windows «low» and
// «high» of the schedule, both above 2M; past that width the round is KitPatchRound.
var KitRound = kitRoundThm{family.Add(registry.ProofEntry{
	Name: "KitRound",
	Key:  "prop_8b3b6df93633b7ca",
	Reading: "s(q) is the number of terminals of the slab q of I, Φ(q) its kit and G the gate. K " +
		"is the cluster bound of a separator scheme at rate 36α on assemblies of at most A vertices " +
		"over (A + 2)^E labels, H the terminal budget of a bundle and Q the quota, at least 4αK·H; w " +
		"is at least 36K, the buffer at width w is at most Z, the depth at width w and quota Q at " +
		"most D, the label overhead at area A, cap Z and dimension G.size + 1 at most 2^w, and W at " +
		"most 2w. The volume of a tuple is the sum of (4α(K + 1))^θ over its records of heat θ.",
	Build: family.Theorem(Statement{
		Binders: "∀K:num.",
		Hypotheses: []string{
			"disk_crossing_rule",
			"0 < K",
		},
		Conclusion: "∃M:num. " +
			"    0 < M ∧ " +
			"    (∀α:num. " +
			"        2 ≤ α ⇒ " +
			"        ∃W:num. " +
			"        ∀E w Z A Q D H:num. " +
			"        ∀I:set(num). " +
			"        ∀s:(num → num). " +
			"        ∀G:disk_gate. " +
			"        ∀Φ:(num → disk_slab_kit). " +
			"            (∃f:(num → num → (num → num) → (num → num) → (num → num) → bool). ∃ρ:(num → num). " +
			"                port_scheme(36 * α, K, A, (A + 2) ^ E, f, ρ)) ∧ " +
			"            4 * α * K * H ≤ Q ∧ " +
			"            36 * K ≤ w ∧ " +
			"            «buffer»(α, K, M, w) ≤ Z ∧ " +
			"            «depth»(α, K, M, w, Q) ≤ D ∧ " +
			"            «overhead»(K, E, A, Z, G.size + 1) ≤ 2 ^ w ∧ " +
			"            W ≤ 2 * w ∧ " +
			"            disk_gate_bounded(D, G) ∧ " +
			"            (∀q:num. q ∈ I ⇒ disk_slab_kit_well(K, s(q), w, Z, A, Φ(q))) ⇒ " +
			"            ∃G':disk_gate. ∃Φ':(num → disk_slab_kit). " +
			"                «round output»(α, K, w, Z, A, Q, D, H, I, s, G, Φ, G', Φ'))",
	}, func(arg *Argument, K *Expr[Nat], rule, positive Fact) {
		M, margin := arg.UnpackAs[Nat](
			GroupPremises(rule, positive, At(disk_window_connection.ConnectedAlternatives, K)), "M")
		window := arg.Conjuncts(
			margin,
			"M is positive",
			"at windows above 2M every part expands past a patch width")
		marginPositive, expanding := window[0], window[1]
		arg.Take(M)
		arg.Show(
			"the margin of the connected alternatives serves as the window constant",
			SplitConj(
				Case(
					"M is positive",
					By(marginPositive)),
				Case(
					"at every shrink the patch width at the windows of the schedule serves",
					Derive(func(step *Argument) {
						α := step.FixAs[Nat]("α")
						shrink := step.Assume()
						lowAbove := step.Have(
							"the low window is at least 2M + 1",
							"2 * M + 1 ≤ «low»(α, K, M)",
							ByArith())
						dense := step.Have(
							"the density is positive",
							"0 < «density»(α, K)",
							ByArith(positive, shrink))
						ordered := step.Have(
							"the high window is at least the low one",
							"«low»(α, K, M) ≤ «high»(α, K, M)",
							ByArith(dense))
						windows := step.Have(
							"both windows are above 2M",
							"2 * M < «low»(α, K, M) ∧ 2 * M < «high»(α, K, M)",
							ByArith(lowAbove, ordered))
						W, patch := step.ObtainAs[Nat](
							"a width past which every part expands at the two windows",
							"∃W:num. disk_patch_expands(K, M, «low»(α, K, M), «high»(α, K, M), W)",
							By(expanding.At(step.TermAs[Nat]("«low»(α, K, M)"), step.TermAs[Nat]("«high»(α, K, M)")), windows),
							Named("W"))
						step.Take(W)
						E := step.FixAs[Nat]("E")
						w := step.FixAs[Nat]("w")
						Z := step.FixAs[Nat]("Z")
						A := step.FixAs[Nat]("A")
						Q := step.FixAs[Nat]("Q")
						D := step.FixAs[Nat]("D")
						H := step.FixAs[Nat]("H")
						I := step.FixAs[Set[Nat]]("I")
						s := step.FixAs[Fun[Nat, Nat]]("s")
						G := step.Fix("G")
						Φ := step.Fix("Φ")
						given := step.Assume()
						step.Show(
							"the round on kits past the patch width W",
							By(positive, shrink, patch, given, At(KitPatchRound, K, M, α, W, E, w, Z, A, Q, D, H, I, s, G, Φ)))
					}))))
	}),
})}
