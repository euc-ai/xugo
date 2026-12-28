package marked_system

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/double_window"
	"github.com/euc-ai/xugo/library/proofs/topology/ultrafilter"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/plane_sector"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/probe_limit"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/term_circuit"
	"github.com/euc-ai/xugo/library/registry"
)

// PacketRaisedOutputFree bounds the cost of tapping any reading of the packet
// output after raising the leaf coordinates. Their common depth reaches the
// root through the tree shadow, and the quotient separates the outputs.
var PacketRaisedOutputFree = packetRaisedOutputFreeThm{family.Add(registry.ProofEntry{
	Name: "PacketRaisedOutputFree",
	Key:  "prop_ed8bbfcbcbad2640",
	Build: family.Theorem(Statement{
		Binders: "∀E:field_ops(complex). " +
			"∀x:real. " +
			"∀G:num. " +
			"∀δ:complex. " +
			"∀μ:(num → num → num → complex). " +
			"∀P:tree_packet. " +
			"∀F:window_test. " +
			"∀w:((num → num) → num → complex). " +
			"∀U:set(set(D)). " +
			"∀K:(D → field_ops(A)). " +
			"∀ν:(D → A → real). " +
			"∀p:(D → site_tensor(A, num → real) → real). " +
			"∀h:real. " +
			"∀X:group_ops(num). " +
			"∀φ:((num → int) → num). " +
			"∀β:(num → num → num). " +
			"∀r:((num → complex) → num).",
		Hypotheses: []string{
			"«m» ≤ F.arity",
			"∀l:num. l ≤ window_far_leaves(x) ⇒ F.sector(l) = «sectors»(l)",
			"cone_type(window_test_body(E, F), «root», F.tapped(«m»))",
			"∀y z:(num → num). " +
				"    y ∈ «assignments» ∧ z ∈ «assignments» ∧ F.tapped(«m», y) = F.tapped(«m», z) ⇒ w(y) = w(z)",
			"probe_limit_system(U, K, ν, p)",
			"probe_limit_context(U, K, ν, «context»)",
			"literal_shadow(U, " +
				"    K, " +
				"    ν, " +
				"    p, " +
				"    «context», " +
				"    «γ», " +
				"    «d», " +
				"    «sectors», " +
				"    «v», " +
				"    tree_term(calibration_pitch(G), log(&G) ^ 5, window_tree_depth(x)), " +
				"    «out», " +
				"    calibration_marker_top(G))",
			"«quotient»",
			"∀y z:(num → num). y ∈ «assignments» ∧ z ∈ «assignments» ∧ «code»(y) = «code»(z) ⇒ w(y) = w(z)",
			"sector_between(gate_child(calibration_pitch(G), «root», 0), " +
				"    «root», " +
				"    gate_child(calibration_pitch(G), «root», 1))",
			"∀e q:num. " +
				"    e < window_tree_depth(x) ∧ q < 2 ^ e ⇒ " +
				"    sector_between(far_sector(calibration_pitch(G), suc(e), 2 * q), " +
				"        far_sector(calibration_pitch(G), e, q), " +
				"        far_sector(calibration_pitch(G), suc(e), 2 * q + 1))",
			"h ≤ calibration_marker_top(G)",
		},
		Conclusion: "ultra_below(U, " +
			"    λz:D. " +
			"        cone_value(K(z), p(z), cone_tap(K(z), «context»(z), «read», depth_site(h))) - " +
			"        cone_value(K(z), p(z), «context»(z)), " +
			"    λz:D. &0)",
		Abbrev: Abbrev{
			{Name: "m", Text: "window_far_leaves(x) + 1"},
			{Name: "coordinates", Text: "λl:num. λy:(num → num). y(l)"},
			{Name: "heights", Text: "λj:num. h"},
			{Name: "raised", Text: "window_test_taps(F, «m», «coordinates», «heights»)"},
			{Name: "context", Text: "λz:D. window_test_body(K(z), «raised»)"},
			{Name: "γ", Text: "batch_structure(E, calibration_batch(G), δ)"},
			{Name: "d", Text: "calibration_batch(G) * nf_degree(E)"},
			{Name: "sectors", Text: "leaf_sector(calibration_pitch(G), window_tree_depth(x))"},
			{Name: "root", Text: "root_sector(calibration_pitch(G))"},
			{Name: "leaf", Text: "λl:num. λa:num. " +
				"    batch_coordinates(E, batch_apply(calibration_batch(G), μ(l), P.decode(l, a)))"},
			{Name: "v", Text: "λl:num. λz:D. λy:(num → num). «leaf»(l, COND(l < «m», y(l), 0))"},
			{Name: "out", Text: "λz:D. λy:(num → num). batch_coordinates(E, w(y))"},
			{Name: "assignments", Text: "cone_assignments(window_test_body(E, F))"},
			{Name: "code", Text: "λy:(num → num). φ(batch_coordinates(E, w(y)))"},
			{Name: "read", Text: "λy:(num → num). r(w(y))"},
			{Name: "quotient", Text: "literal_quotient(«γ», «d», X, φ, β)"},
			{Name: "image", Text: "literal_image(λz:D. φ, «out»)"},
			{Name: "tap", Text: "λz:D. probe_tap(K(z), X, «root», depth_site(h))"},
			{Name: "data", Text: "abelian_group_on(X) ∧ " +
				"finite(X.carrier) ∧ " +
				"fst(«root») < snd(«root») ∧ " +
				"depth_site(h) ∈ vec_plane"},
			{Name: "determines", Text: "λz:D. ∀u v:(num → num). " +
				"    u ∈ cone_assignments(«context»(z)) ∧ " +
				"    v ∈ cone_assignments(«context»(z)) ∧ " +
				"    «image»(z, u) = «image»(z, v) ⇒ " +
				"    «read»(u) = «read»(v)"},
			{Name: "base", Text: "{z:D | tensor_functional(K(z), ν(z), p(z))}"},
		},
	}, func(
		a *Argument,
		E *Expr[FieldOps[Complex]],
		x *Expr[Real],
		G *Expr[Nat],
		δ *Expr[Complex],
		μ *Expr[Fun3[Nat, Nat, Nat, Complex]],
		P *Expr[TreePacket],
		F *Expr[WindowTest],
		w *Arrow2[Fun[Nat, Nat], Nat, Complex],
		U *Expr[Set[Set[D]]],
		K *Arrow[D, FieldOps[A]],
		ν *Arrow2[D, A, Real],
		p *Arrow2[D, SiteTensor[A, Fun[Nat, Real]], Real],
		h *Expr[Real],
		X *Expr[GroupOps[Nat]],
		φ *Arrow[Fun[Nat, Int], Nat],
		β *Arrow2[Nat, Nat, Nat],
		r *Arrow[Fun[Nat, Complex], Nat],
		within, sectors, typed, determines, system, context, shadow, quotient, separates, root, ordered, lower Fact,
	) {
		m := a.TermAs[Nat]("«m»")
		d := a.TermAs[Nat]("«d»")
		leaves := a.Have(
			"All leaf values are tapped at the common depth",
			Statement{
				Binders:    "∀l:num.",
				Hypotheses: []string{"l ≤ 2 ^ window_tree_depth(x)"},
				Conclusion: "literal_tapped(U, K, ν, p, «context», «d», «sectors»(l), «v»(l), h)",
			},
			Simp(Rev(double_window.WindowFarLeavesDef)),
			Derive(func(b *Argument) {
				l := b.FixAs[Nat]("l")
				inRange := b.Assume()
				active := b.Have(
					"The leaf is among both the appended readings and the original variables",
					"l < «m» ∧ l < F.arity",
					ByArith(inRange, within))
				value := b.TermAs[Fun2[Nat, Nat, Int]]("λa:num. «leaf»(l, COND(l < «m», a, 0))")
				b.Show(
					"Read the decoded and weighted letter from the appended coordinate",
					By(
						system,
						context,
						active,
						inRange,
						sectors.At(l),
						WindowRaisedLiteralReading.At(F, U, K, ν, p, m, d, l, h, value)))
			}))
		additive := a.Have(
			"The quotient encodes coordinates additively",
			"literal_additive(«d», X, φ)",
			By(quotient, term_circuit.LiteralQuotientDef))
		coordinates := a.TermAs[Fun2[Nat, Fun[Nat, Nat], Nat]]("«coordinates»")
		heights := a.TermAs[Fun[Nat, Real]]("«heights»")
		rangeIn := a.Have(
			"The quotient maps each coordinate vector into the group",
			"∀u:(num → int). φ(u) ∈ X.carrier",
			By(additive, term_circuit.LiteralAdditiveDef.At(d, X, φ)))
		pointwise := a.Have(
			"The assignments are unchanged, so the root argument still determines every reading of the output",
			"∀z:D. probe_argument(«context»(z), X, «root», «image»(z)) ∧ «determines»(z)",
			Simp(Fwd(term_circuit.LiteralImageDef)),
			a.ForEach(func(z *Expr[D]) Action {
				return By(
					typed,
					determines,
					rangeIn,
					separates,
					PacketShadowOutputArgument.At(E, x, G, F, w, K.Apply(z), m, coordinates, heights, X, φ))
			}))
		data := a.Have(
			"The root tap uses a finite abelian group, a positive width and a site in the plane",
			"«data»",
			By(
				root,
				term_circuit.SectorBetweenDef,
				additive,
				term_circuit.LiteralAdditiveDef.At(d, X, φ),
				plane_sector.DepthSiteInPlane.At(h)))
		contains := a.Have(
			"The quotient and all conditions on the root reading hold wherever the functional is valid",
			"«base» ⊆ {z:D | «quotient»} ∧ "+
				"«base» ⊆ {z:D | probe_argument(«context»(z), X, «root», «image»(z))} ∧ "+
				"«base» ⊆ {z:D | «data»} ∧ "+
				"«base» ⊆ {z:D | «determines»(z)}",
			BySets(pointwise, data, quotient))
		large := a.Have(
			"Upward closure gives all four properties in the limit",
			"{z:D | «quotient»} ∈ U ∧ "+
				"probe_limit_argument(U, «context», λz:D. X, λz:D. «root», «image») ∧ "+
				"{z:D | «data»} ∈ U ∧ "+
				"{z:D | «determines»(z)} ∈ U",
			Simp(Fwd(probe_limit.ProbeLimitArgumentDef)),
			By(contains, system, probe_limit.ProbeLimitSystemDef.At(U, K, ν, p), ultrafilter.UltraOnDef.At(U)))
		supplied := a.Have(
			"The constant quotient carries the common depth through the tree shadow to its root",
			"probe_limit_supplied(U, K, ν, p, «context», «tap», «image»)",
			By(
				system,
				context,
				shadow,
				large,
				root,
				ordered,
				leaves,
				lower,
				Where(TreeShadowTapped, "μ", a.TermAs[Fun3[D, Nat, Nat, Nat]]("λz:D. β"))))
		a.Show(
			"A reading determined by the supplied root argument adds at most zero in the limit",
			By(
				system,
				context,
				large,
				supplied,
				probe_limit.ProbeLimitTapDeterminedCost.At(
					U, K, ν, p, a.TermAs[Fun[D, ConeContext[A]]]("«context»"),
					a.TermAs[Fun[D, GroupOps[Nat]]]("λz:D. X"),
					a.TermAs[Fun[D, Prod[Real, Real]]]("λz:D. «root»"),
					a.TermAs[Fun2[D, Fun[Nat, Nat], Nat]]("«image»"),
					a.TermAs[Fun2[D, Fun[Nat, Nat], Nat]]("λz:D. «read»"),
					a.TermAs[Fun2[D, Nat, Real]]("λz:D. depth_site(h)"))))
	}),
})}
