package marked_system

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_context"
	"github.com/euc-ai/xugo/library/registry"
)

// RawPacketAdjoinLabel reads the packet output on the adjoined context.
// Its label depends only on the root sector and determines the label of
// the integral coordinates of the output.
var RawPacketAdjoinLabel = rawPacketAdjoinLabelThm{family.Add(registry.ProofEntry{
	Name: "RawPacketAdjoinLabel",
	Key:  "prop_6df707f3fc8831c5",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀C:cone_context(A). " +
			"∀E:field_ops(complex). " +
			"∀Θ:set(real). " +
			"∀x:real. " +
			"∀G:num. " +
			"∀δ:complex. " +
			"∀μ:(num → num → num → complex). " +
			"∀B:tree_packet. " +
			"∀T:window_test. " +
			"∀w:((num → num) → num → complex). " +
			"∀m:num. " +
			"∀f:((num → complex) → num). " +
			"∀φ:((num → int) → num).",
		Hypotheses: []string{
			"packet_shadow(E, Θ, x, G, δ, μ, B, T, w)",
			"m = window_far_leaves(x) + 1",
			"m ≤ C.arity",
			"∀j:num. j < m ⇒ C.alphabet(j) = T.alphabet(j) ∧ C.sector(j) = T.sector(j)",
			"∀u v:(num → complex). " +
				"    u ∈ batch_vectors(E, calibration_batch(G)) ∧ " +
				"    v ∈ batch_vectors(E, calibration_batch(G)) ∧ " +
				"    f(u) = f(v) ⇒ " +
				"    φ(batch_coordinates(E, u)) = φ(batch_coordinates(E, v))",
		},
		Conclusion: "cone_type(«adjoined», «root», «label») ∧ " +
			"(∀u v:(num → num). " +
			"    u ∈ cone_assignments(«adjoined») ∧ " +
			"    v ∈ cone_assignments(«adjoined») ∧ " +
			"    «label»(u) = «label»(v) ⇒ " +
			"    φ(batch_coordinates(E, «output»(u))) = φ(batch_coordinates(E, «output»(v))))",
		Abbrev: Abbrev{
			{Name: "adjoined", Text: "cone_adjoin(K, C, T, m, λl:num. λy:(num → num). y(l))"},
			{Name: "window", Text: "λu:(num → num). λj:num. COND(j < m, u(j), u(C.arity + j - m))"},
			{Name: "output", Text: "λu:(num → num). w(«window»(u))"},
			{Name: "label", Text: "λu:(num → num). f(«output»(u))"},
			{Name: "root", Text: "root_sector(calibration_pitch(G))"},
		},
	},
		func(
			a *Argument,
			K *Expr[FieldOps[A]],
			C *Expr[ConeContext[A]],
			E *Expr[FieldOps[Complex]],
			Θ *Expr[Set[Real]],
			x *Expr[Real],
			G *Expr[Nat],
			δ *Expr[Complex],
			μ *Expr[Fun3[Nat, Nat, Nat, Complex]],
			B *Expr[TreePacket],
			T *Expr[WindowTest],
			w *Arrow2[Fun[Nat, Nat], Nat, Complex],
			m *Expr[Nat],
			f *Arrow[Fun[Nat, Complex], Nat],
			φ *Arrow[Fun[Nat, Int], Nat],
			shadow, leaves, inside, match, determines Fact,
		) {
			frame := a.Conjuncts(
				a.Unfolded(shadow, PacketShadowDef),
				"The frame has no masks",
				"The frame has no windows",
				"The frame is an admissible test",
				"The variables include all leaves",
				"The legs include the output",
				"The leaf taps read their own coordinates at the origin",
				"The output leg starts at the origin",
				"The output tap has root type",
				"The output tap distinguishes the values of w",
				"The outputs are integral batch vectors",
				"The output satisfies the height bound",
				"Adjoining the frame realizes the shadow",
				"The adjoining cost is uniformly bounded")
			fits, typed, distinguishes, integral := frame[3], frame[7], frame[8], frame[9]
			pullback := a.Have(
				"Adjoining the frame preserves admissibility and the sector of the output tap",
				"(∀u:(num → num). "+
					"    u ∈ cone_assignments(«adjoined») ⇒ "+
					"    «window»(u) ∈ cone_assignments(window_test_body(E, T))) ∧ "+
					"cone_type(«adjoined», «root», λu:(num → num). T.tapped(m, «window»(u)))",
				By(
					leaves,
					fits,
					inside,
					match,
					typed,
					ConeAdjoinWindowType.At(K, E, C, T, m,
						a.TermAs[Prod[Real, Real]]("«root»"),
						a.TermAs[Fun[Fun[Nat, Nat], Nat]]("T.tapped(m)"))))
			parts := a.Conjuncts(
				pullback,
				"Each recovered input is an assignment of the frame",
				"The recovered tap has root type")
			valid, rootTap := parts[0], parts[1]
			outputs := a.Have(
				"Every recovered output is an integral batch",
				Statement{
					Binders:    "∀u:(num → num).",
					Hypotheses: []string{"u ∈ cone_assignments(«adjoined»)"},
					Conclusion: "«output»(u) ∈ batch_vectors(E, calibration_batch(G))",
				},
				By(valid, integral))
			local := Derive(func(b *Argument) {
				u, v := b.FixAs[Fun[Nat, Nat]]("u"), b.FixAs[Fun[Nat, Nat]]("v")
				same := b.Assume()
				depends := b.Simplified(rootTap, Fwd(cone_context.ConeTypeDef))
				b.Show(
					"Agreement in the root sector fixes the tap and hence the output",
					By(
						same,
						leaves,
						depends.At(u, v),
						valid.At(u),
						valid.At(v),
						distinguishes.At(b.TermAs[Fun[Nat, Nat]]("«window»(u)"), b.TermAs[Fun[Nat, Nat]]("«window»(v)"))))
			})
			a.Show(
				"Read the label on the adjoined context",
				SplitConj(
					Case(
						"The label has root type",
						Simp(Fwd(cone_context.ConeTypeDef)),
						local),
					Case(
						"Equal labels give equal coordinate labels",
						By(outputs, determines))))
		}),
})}
