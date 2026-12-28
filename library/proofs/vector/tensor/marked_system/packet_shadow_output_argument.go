package marked_system

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_probe"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_context"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/window_product_formula"
	"github.com/euc-ai/xugo/library/registry"
)

// PacketShadowOutputArgument shows that extra taps preserve the frame's
// assignments and that the encoded output is a probe argument at the root sector.
// The distinguished leg determines the output on the original assignments.
var PacketShadowOutputArgument = packetShadowOutputArgumentThm{family.Add(registry.ProofEntry{
	Name: "PacketShadowOutputArgument",
	Key:  "prop_c77fbc1c5307c9e3",
	Build: family.Theorem(Statement{
		Binders: "∀E:field_ops(complex). " +
			"∀x:real. " +
			"∀G:num. " +
			"∀F:window_test. " +
			"∀w:((num → num) → num → complex). " +
			"∀K:field_ops(A). " +
			"∀n:num. " +
			"∀f:(num → (num → num) → num). " +
			"∀t:(num → real). " +
			"∀X:group_ops(num). " +
			"∀φ:((num → int) → num).",
		Hypotheses: []string{
			"cone_type(window_test_body(E, F), «root», «leg»)",
			"∀y z:(num → num). y ∈ «assignments» ∧ z ∈ «assignments» ∧ «leg»(y) = «leg»(z) ⇒ w(y) = w(z)",
			"∀u:(num → int). φ(u) ∈ X.carrier",
		},
		Conclusion: "cone_assignments(«D») = «assignments» ∧ " +
			"probe_argument(«D», X, «root», λy:(num → num). φ(batch_coordinates(E, w(y))))",
		Abbrev: Abbrev{
			{Name: "D", Text: "window_test_body(K, window_test_taps(F, n, f, t))"},
			{Name: "assignments", Text: "cone_assignments(window_test_body(E, F))"},
			{Name: "root", Text: "root_sector(calibration_pitch(G))"},
			{Name: "leg", Text: "F.tapped(window_far_leaves(x) + 1)"},
		},
	},
		func(
			a *Argument,
			E *Expr[FieldOps[Complex]],
			x *Expr[Real],
			G *Expr[Nat],
			F *Expr[WindowTest],
			w *Arrow2[Fun[Nat, Nat], Nat, Complex],
			K *Expr[FieldOps[A]],
			n *Expr[Nat],
			f *Arrow2[Nat, Fun[Nat, Nat], Nat],
			t *Arrow[Nat, Real],
			X *Expr[GroupOps[Nat]],
			φ *Arrow[Fun[Nat, Int], Nat],
			typed, determines, rangeIn Fact,
		) {
			onFrame := a.Simplified(
				typed,
				Fwd(cone_context.ConeTypeDef),
				Fwd(cone_context.ConeAssignmentsDef),
				Fwd(window_product_formula.WindowTestBodyDef))
			recover := a.Simplified(
				determines,
				Fwd(cone_context.ConeAssignmentsDef),
				Fwd(window_product_formula.WindowTestBodyDef))
			a.Show(
				"Read both tests on the same alphabets and sectors",
				Simp(
					Fwd(cone_probe.ProbeArgumentDef),
					Fwd(cone_context.ConeTypeDef),
					Fwd(cone_context.ConeAssignmentsDef),
					Fwd(window_product_formula.WindowTestBodyDef),
					Fwd(WindowTestTapsDef)),
				SplitConjAll(
					Case(
						"Neither changing the field nor adding taps changes the assignments",
						Refl()),
					Case(
						"The root coordinates determine the encoded output",
						Derive(func(b *Argument) {
							y, z := b.FixAs[Fun[Nat, Nat]](), b.FixAs[Fun[Nat, Nat]]()
							agree := b.Assume()
							b.Show(
								"Equal outputs give equal readings of their batch coordinates",
								By(agree, onFrame.At(y, z), recover.At(y, z)))
						})),
					Case(
						"Every encoded coordinate vector belongs to the group",
						By(rangeIn))))
		}),
})}
