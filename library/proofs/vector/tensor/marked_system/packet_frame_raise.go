package marked_system

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/ultrametric_log_abs"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/plane_sector"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_functional"
	"github.com/euc-ai/xugo/library/registry"
)

// PacketFrameRaise bounds the cost of raising all leaf readings of a packet
// frame to one height. The first legs already read the leaves at the origin,
// so the list estimate applies even in the presence of an extra tap.
var PacketFrameRaise = packetFrameRaiseThm{family.Add(registry.ProofEntry{
	Name: "PacketFrameRaise",
	Key:  "prop_b04b0f2fb2b05083",
	Build: family.Theorem(Statement{
		Binders: "∀E:field_ops(complex). " +
			"∀Θ:set(real). " +
			"∀x:real. " +
			"∀G:num. " +
			"∀P:tree_packet. " +
			"∀F:window_test. " +
			"∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀h:real.",
		Hypotheses: []string{
			"window_test_on(E, Θ, F)",
			"«m» ≤ F.arity",
			"«m» ≤ F.legs",
			"∀l:num. " +
				"    l ≤ window_far_leaves(x) ⇒ " +
				"    F.alphabet(l) = P.letters(l) ∧ " +
				"    F.sector(l) = «I»(l) ∧ " +
				"    F.tapped(l) = (λy:(num → num). y(l)) ∧ " +
				"    F.site(l) = (λk:num. &0)",
			"tensor_functional(K, ν, p)",
			"&0 ≤ h",
		},
		Conclusion: "cone_context_on(K, ν, window_test_body(K, «D»)) ∧ " +
			"«val»(«D») ≤ «val»(F) + (Σ_{l<«m»} «cost»(l)) ∧ " +
			"(∀g:((num → num) → num). " +
			"    «val»(window_test_taps(F, 1, λj:num. g, λj:num. h)) ≤ " +
			"    cone_value(K, p, cone_tap(K, window_test_body(K, «D»), g, depth_site(h))))",
		Abbrev: Abbrev{
			{Name: "m", Text: "window_far_leaves(x) + 1"},
			{Name: "I", Text: "leaf_sector(calibration_pitch(G), window_tree_depth(x))"},
			{Name: "read", Text: "λj:num. λy:(num → num). y(j)"},
			{Name: "D", Text: "window_test_taps(F, «m», «read», λj:num. h)"},
			{Name: "val", Text: "λT:window_test. cone_value(K, p, window_test_body(K, T))"},
			{Name: "cost", Text: "λl:num. " +
				"    h * sector_width(«I»(l), {depth_site(&1)}) * log(&card(P.letters(l)))"},
		},
	},
		func(
			a *Argument,
			E *Expr[FieldOps[Complex]],
			Θ *Expr[Set[Real]],
			x *Expr[Real],
			G *Expr[Nat],
			P *Expr[TreePacket],
			F *Expr[WindowTest],
			K *Expr[FieldOps[A]],
			ν *Arrow[A, Real],
			p *Arrow[SiteTensor[A, Fun[Nat, Real]], Real],
			h *Expr[Real],
			test, arity, legs, leaves, functional, nonnegative Fact,
		) {
			variables := testConditions(a, test)[0]
			scalar := ultrametric_log_abs.LogAbsField.Read(
				tensor_functional.TensorFunctionalValuation.Read(functional))
			initial := a.Have(
				"The frame gives a context over the chosen field",
				"cone_context_on(K, ν, window_test_body(K, F))",
				By(scalar, test, WindowTestBodyOn.At(K, ν, E, Θ, F)))
			origin := a.Have(
				"Depth zero is the origin",
				"depth_site(&0) = λk:num. &0",
				Simp(Fwd(plane_sector.DepthSiteDef)),
				Basic())
			ready := a.Have(
				"Every leaf is a finite reading of its sector with an explicit tap at depth zero",
				Statement{
					Binders:    "∀l:num.",
					Hypotheses: []string{"l < «m»"},
					Conclusion: "fst(«I»(l)) < snd(«I»(l)) ∧ " +
						"cone_type(window_test_body(K, F), «I»(l), «read»(l)) ∧ " +
						"finite(P.letters(l)) ∧ " +
						"(∀y:(num → num). y ∈ cone_assignments(window_test_body(K, F)) ⇒ y(l) ∈ P.letters(l)) ∧ " +
						"cone_explicit_tap(K, window_test_body(K, F), «read»(l), depth_site(&0))",
				},
				Derive(func(b *Argument) {
					l := b.FixAs[Nat]("l")
					active := b.Assume()
					indices := b.Have(
						"The leaf index selects both a variable and a leg",
						"l ≤ window_far_leaves(x) ∧ l < F.arity ∧ l < F.legs",
						ByArith(active, legs, arity))
					leaf := b.Conjuncts(
						GroupPremises(indices, leaves.At(l)),
						"The alphabet is the packet alphabet",
						"The sector is the leaf sector",
						"The leg reads the coordinate",
						"The site is the origin")
					b.Show(
						"Read the variable and its matching leg",
						SplitConj(
							Case(
								"The variable has the required sector and ranges over the finite alphabet",
								Simp(Rev(leaf[0]), Rev(leaf[1])),
								By(indices, variables.At(l), WindowTestVariable.At(K, F, l))),
							Case(
								"The leg supplies the zero-depth tap",
								Simp(Fwd(origin), Rev(leaf[3])),
								By(Normalized, indices, leaf[2], WindowTestLegExplicit.At(K, F, l)))))
				}))
			nonempty := a.Have(
				"The near leaf gives at least one reading",
				"COND(«m» = 0, F, «D») = «D»",
				ByArith())
			estimate := a.Simplified(
				GroupPremises(
					functional, initial, nonnegative, ready,
					WindowTestTapsBound.At(
						K, ν, p, F,
						a.TermAs[Fun2[Nat, Fun[Nat, Nat], Nat]]("«read»"),
						a.TermAs[Fun[Nat, Prod[Real, Real]]]("«I»"),
						a.TermAs[Fun[Nat, Set[Nat]]]("P.letters"),
						h, a.TermAs[Nat]("«m»"))),
				Fwd(nonempty))
			raised := a.Conjuncts(
				estimate,
				"The raised frame gives a context",
				"The total cost is bounded by the sum over leaves",
				"Raising the leaves preserves the comparison after any extra tap")
			site := a.TermAs[Fun[Nat, Real]]("depth_site(h)")
			a.Show(
				"Use the estimate on the full list and specialize the extra tap to height h",
				SplitConj(
					Case(
						"The raised context and its cost",
						By(raised[0], raised[1])),
					Case(
						"The one-tap test adds exactly the extra tap",
						a.ForEach(func(g *Expr[Fun[Fun[Nat, Nat], Nat]]) Action {
							return By(
								field.RingOn.Read(scalar),
								raised[2].At(g, site),
								WindowTestTapBody.At(K, F, g, h),
								plane_sector.DepthSiteInPlane.At(h))
						}))))
		}),
})}
