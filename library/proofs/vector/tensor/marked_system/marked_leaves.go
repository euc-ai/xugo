package marked_system

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/real/real_ring"
	"github.com/euc-ai/xugo/library/proofs/real/real_sup_inf"
	"github.com/euc-ai/xugo/library/proofs/vector/euclidean"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/plane_sector"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_window"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/term_circuit"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_space"
	"github.com/euc-ai/xugo/library/registry"
)

// PacketShadowChoice — whenever a packet admits a shadow, its chosen frame
// admits an output and the chosen output realizes that shadow.
var PacketShadowChoice = packetShadowChoiceThm{family.Add(registry.ProofEntry{
	Name: "PacketShadowChoice",
	Key:  "prop_fcd6cab22658389a",
	Build: family.Theorem(Statement{
		Binders: "∀E:field_ops(complex). " +
			"∀Θ:set(real). " +
			"∀x:real. " +
			"∀G:num. " +
			"∀δ:complex. " +
			"∀μ:(num → num → num → complex). " +
			"∀P:tree_packet.",
		Hypotheses: []string{
			"∃F:window_test. ∃w:((num → num) → num → complex). packet_shadow(E, Θ, x, G, δ, μ, P, F, w)",
		},
		Conclusion: "packet_shadow(E, Θ, x, G, δ, μ, P, «frame», «output»)",
		Abbrev: Abbrev{
			{Name: "frame", Text: "packet_frame(E, Θ, x, G, δ, μ, P)"},
			{Name: "output", Text: "packet_output(E, Θ, x, G, δ, μ, P)"},
		},
	},
		func(
			a *Argument,
			E *Expr[FieldOps[Complex]],
			Θ *Expr[Set[Real]],
			x *Expr[Real],
			G *Expr[Nat],
			δ *Expr[Complex],
			μ *Expr[Fun3[Nat, Nat, Nat, Complex]],
			P *Expr[TreePacket],
			_ Fact,
		) {
			a.Have(
				"the frame is chosen among those admitting an output",
				"∃w:((num → num) → num → complex). packet_shadow(E, Θ, x, G, δ, μ, P, «frame», w)",
				Unfold(PacketFrameDef))
			a.Show(
				"the output is chosen for this frame",
				Unfold(PacketOutputDef))
		}),
})}

// PacketShadowAdjoin — if every decoded leaf is tapped at the origin,
// adjoining the dilated frame makes the output a literal shadow of the
// tree on the transformed leaves, up to the dilated marker height.
var PacketShadowAdjoin = packetShadowAdjoinThm{family.Add(registry.ProofEntry{
	Name: "PacketShadowAdjoin",
	Key:  "prop_50b04e7497ce208f",
	Build: family.Theorem(Statement{
		Binders: "∀E:field_ops(complex). " +
			"∀Θ:set(real). " +
			"∀x:real. " +
			"∀G:num. " +
			"∀δ:complex. " +
			"∀μ:(num → num → num → complex). " +
			"∀P:tree_packet. " +
			"∀F:window_test. " +
			"∀w:((num → num) → num → complex). " +
			"∀H:(site_tensor(complex, num → real) → real). " +
			"∀p:num. " +
			"∀t:(num → real). " +
			"∀V:set(set(num)). " +
			"∀Z:(num → window_system(num)). " +
			"∀C:(prod(num, num) → cone_context(set(prod((num → num) → complex, (num → num) → complex)))). " +
			"∀f:(prod(num, num) → num → (num → num) → num). " +
			"∀s:real.",
		Hypotheses: []string{
			"packet_shadow(E, Θ, x, G, δ, μ, P, F, w)",
			"rescaled_limit_system(H, p, t, V, Z)",
			"window_context(rescaled_system(V, Z), C)",
			"&0 < s",
			"∀l:num. " +
				"    l ≤ window_far_leaves(x) ⇒ " +
				"    {z:prod(num, num) | " +
				"        ∀y:(num → num). y ∈ cone_assignments(C(z)) ⇒ f(z, l, y) ∈ P.letters(l)} ∈ " +
				"    rescaled_system(V, Z).filter ∧ " +
				"    literal_tapped(rescaled_system(V, Z).filter, " +
				"        window_field(rescaled_system(V, Z)), " +
				"        window_valuation(rescaled_system(V, Z)), " +
				"        window_price(rescaled_system(V, Z)), " +
				"        C, " +
				"        «d», " +
				"        «leaf»(l), " +
				"        λz:prod(num, num). λy:(num → num). batch_coordinates(E, P.decode(l, f(z, l, y))), " +
				"        &0)",
		},
		Conclusion: "literal_shadow(rescaled_system(V, Z).filter, " +
			"    window_field(rescaled_system(V, Z)), " +
			"    window_valuation(rescaled_system(V, Z)), " +
			"    window_price(rescaled_system(V, Z)), " +
			"    λz:prod(num, num). " +
			"        cone_adjoin(window_field(rescaled_system(V, Z), z), " +
			"            C(z), " +
			"            window_test_scale(s, F), " +
			"            window_far_leaves(x) + 1, " +
			"            f(z)), " +
			"    batch_structure(E, calibration_batch(G), δ), " +
			"    «d», " +
			"    «leaf», " +
			"    λl:num. λz:prod(num, num). λy:(num → num). " +
			"        batch_coordinates(E, " +
			"            batch_apply(calibration_batch(G), μ(l), P.decode(l, f(z, l, «input»(z, y))))), " +
			"    tree_term(calibration_pitch(G), log(&G) ^ 5, window_tree_depth(x)), " +
			"    λz:prod(num, num). λy:(num → num). " +
			"        batch_coordinates(E, " +
			"            w(λi:num. " +
			"                    COND(i ≤ window_far_leaves(x), " +
			"                        f(z, i, «input»(z, y)), " +
			"                        y(C(z).arity + i - (window_far_leaves(x) + 1))))), " +
			"    s * calibration_marker_top(G))",
		Abbrev: Abbrev{
			{Name: "leaf", Text: "leaf_sector(calibration_pitch(G), window_tree_depth(x))"},
			{Name: "d", Text: "calibration_batch(G) * nf_degree(E)"},
			{Name: "input", Text: "λz:prod(num, num). λy:(num → num). λk:num. COND(k < C(z).arity, y(k), 0)"},
		},
	},
		func(
			a *Argument,
			E *Expr[FieldOps[Complex]],
			Θ *Expr[Set[Real]],
			x *Expr[Real],
			G *Expr[Nat],
			δ *Expr[Complex],
			μ *Expr[Fun3[Nat, Nat, Nat, Complex]],
			P *Expr[TreePacket],
			F *Expr[WindowTest],
			w *Arrow2[Fun[Nat, Nat], Nat, Complex],
			H *Arrow[SiteTensor[Complex, Fun[Nat, Real]], Real],
			p *Expr[Nat],
			t *Arrow[Nat, Real],
			V *Expr[Set[Set[Nat]]],
			Z *Arrow[Nat, WindowSystem[Nat]],
			C *Arrow[Prod[Nat, Nat], ConeContext[Set[Prod[Fun[Fun[Nat, Nat], Complex], Fun[Fun[Nat, Nat], Complex]]]]],
			f *Expr[Fun3[Prod[Nat, Nat], Nat, Fun[Nat, Nat], Nat]],
			s *Expr[Real],
			shadow, system, context, positive, tapped Fact,
		) {
			a.Show(
				"apply the shadow law at this scale to the given readings of the leaves",
				By(shadow, system, context, positive, tapped, PacketShadowDef),
			)
		}),
})}

// GateJetBand — if each least share falls short of half by at most a
// sixth, both child frequencies lie in the enlarged half band and each
// carries enough height for a third of the common top at the parent.
var GateJetBand = gateJetBandThm{family.Add(registry.ProofEntry{
	Name: "GateJetBand",
	Key:  "prop_5da1166a09d2585c",
	Build: family.Sections(Statement{
		Binders: "∀I₁ I₂ J:prod(real, real). ∀s₁ s₂ s l₁ l₂ ε r τ a b:real.",
		Hypotheses: []string{
			"gate_equilibrium(I₁, I₂, J, s₁, s₂, s, l₁, l₂)",
			"«low» ≤ gate_share(I₁, I₂, J)",
			"«low» ≤ gate_share(I₂, I₁, J)",
			"ε ≤ &1 / &6",
			"&0 ≤ τ",
			"&0 ≤ a",
			"a ≤ r",
			"r ≤ b",
		},
		Conclusion: "«low» * a ≤ l₁ * r ∧ " +
			"l₁ * r ≤ «high» * b ∧ " +
			"«low» * a ≤ l₂ * r ∧ " +
			"l₂ * r ≤ «high» * b ∧ " +
			"r * (τ / &3) ≤ l₁ * r * τ ∧ " +
			"r * (τ / &3) ≤ l₂ * r * τ",
		Abbrev: Abbrev{
			{Name: "shares", Text: "{t:real | " +
				"    ∃u v a b c:real. t = u ∧ gate_equilibrium(I₁, I₂, J, a, b, c, u, v)}"},
			{Name: "low", Text: "&1 / &2 - ε"},
			{Name: "high", Text: "&1 / &2 + ε"},
		},
	},
		func(ctx *Script, headline string) *GoalStackNode {
			leastShare := ctx.Lemma(Statement{
				Binders: "∀I₁ I₂ J:prod(real, real). ∀s₁ s₂ s l₁ l₂:real.",
				Hypotheses: []string{
					"gate_equilibrium(I₁, I₂, J, s₁, s₂, s, l₁, l₂)",
				},
				Conclusion: "gate_share(I₁, I₂, J) ≤ l₁",
			},
				func(a *Argument, I1, I2, J *Expr[Prod[Real, Real]], s1, s2, s, l1, l2 *Expr[Real], balance Fact) {
					a.Do(Simp(
						Fwd(term_circuit.GateShareDef),
						Fwd(term_circuit.GateEquilibriumDepthDef),
						Fwd(real_ring.MulRightId),
						Fwd(real_ring.MulRightZero),
						Fwd(real_ring.AddRightId)))
					nonnegative := a.Have(
						"every admissible share is nonnegative",
						"∀x:real. x ∈ «shares» ⇒ &0 ≤ x",
						BySets(term_circuit.GateEquilibriumDef))
					attained := a.Have(
						"this equilibrium realizes the first share",
						"l₁ ∈ «shares»",
						BySets(balance))
					a.Show(
						"the infimum is at most this realized share",
						ByArith(
							nonnegative,
							attained,
							real_sup_inf.InfLessEqThroughMember.At(
								a.TermAs[Set[Real]]("«shares»"), l1, a.TermAs[Real]("&0"), l1)))
				})
			return ctx.Theorem(headline,
				func(
					arg *Argument,
					I1, I2, J *Expr[Prod[Real, Real]],
					s1, s2, s, l1, l2, ε, r, τ, a, b *Expr[Real],
					balance, first, second, small, top, nonnegative, lower, upper Fact,
				) {
					equilibrium := term_circuit.GateEquilibriumDef.At(I1, I2, J, s1, s2, s, l1, l2)
					reversed := arg.Have(
						"exchanging the children preserves the equilibrium",
						"gate_equilibrium(I₂, I₁, J, s₂, s₁, s, l₂, l₁)",
						Simp(Fwd(term_circuit.GateEquilibriumDef)),
						ByArith(balance, equilibrium))
					bounds := arg.Have(
						"the shares sum to one, so each lower bound also bounds the other share from above",
						"&1 / &3 ≤ «low» ∧ «low» ≤ l₁ ∧ «low» ≤ l₂ ∧ l₁ ≤ «high» ∧ l₂ ≤ «high»",
						ByArith(
							small,
							first,
							second,
							balance,
							reversed,
							equilibrium,
							At(leastShare, I1, I2, J, s1, s2, s, l1, l2),
							At(leastShare, I2, I1, J, s2, s1, s, l2, l1)))
					third := arg.Have(
						"each child receives at least a third of the parent frequency",
						"r / &3 ≤ l₁ * r ∧ r / &3 ≤ l₂ * r",
						ByArith(lower, nonnegative, bounds))
					arg.Show(
						"scale the band by the extreme shares and the third by the common top",
						ByArith(lower, upper, nonnegative, top, third, bounds))
				})
		}),
})}

// GateJetRectangle — on each equilibrium ray the two enlarged input
// rectangles cover the output rectangle at a third of their common height,
// with each height weighted by its own vertical frequency.
var GateJetRectangle = gateJetRectangleThm{family.Add(registry.ProofEntry{
	Name: "GateJetRectangle",
	Key:  "prop_4532363726c6c396",
	Build: family.Sections(Statement{
		Binders: "∀I₁ I₂ J:prod(real, real). ∀s₁ s₂ u l₁ l₂ ε r τ a b:real.",
		Hypotheses: []string{
			"gate_equilibrium(I₁, I₂, J, s₁, s₂, u, l₁, l₂)",
			"«low» ≤ gate_share(I₁, I₂, J)",
			"«low» ≤ gate_share(I₂, I₁, J)",
			"ε ≤ &1 / &6",
			"&0 ≤ τ",
			"&0 ≤ a",
			"&0 < r",
		},
		Conclusion: "r * «parent» ≤ l₁ * r * «child»(I₁, s₁, l₁) ∧ " +
			"r * «parent» ≤ l₂ * r * «child»(I₂, s₂, l₂)",
		Abbrev: Abbrev{
			{Name: "low", Text: "&1 / &2 - ε"},
			{Name: "high", Text: "&1 / &2 + ε"},
			{Name: "ray", Text: "λk:num. r * slope_direction(u, k)"},
			{Name: "parent", Text: "window_rectangle(&0, " +
				"    τ / &3, " +
				"    {ξ:num → real | ξ ∈ momentum_cone(J) ∧ a ≤ ξ(1) ∧ ξ(1) ≤ b}, " +
				"    «ray»)"},
			{Name: "child", Text: "λI:prod(real, real). λt l:real. " +
				"    window_rectangle(&0, " +
				"        τ, " +
				"        {ξ:num → real | ξ ∈ momentum_cone(I) ∧ «low» * a ≤ ξ(1) ∧ ξ(1) ≤ «high» * b}, " +
				"        λk:num. l * r * slope_direction(t, k))"},
		},
	},
		func(ctx *Script, headline string) *GoalStackNode {
			onRay := ctx.Lemma(Statement{
				Binders: "∀I:prod(real, real). ∀u r a b τ:real.",
				Hypotheses: []string{
					"fst(I) ≤ u",
					"u ≤ snd(I)",
					"&0 ≤ r",
				},
				Conclusion: "window_rectangle(&0, " +
					"    τ, " +
					"    {ξ:num → real | ξ ∈ momentum_cone(I) ∧ a ≤ ξ(1) ∧ ξ(1) ≤ b}, " +
					"    «ray») = " +
					"COND(a ≤ r ∧ r ≤ b, τ, &0)",
			},
				func(
					arg *Argument,
					I *Expr[Prod[Real, Real]],
					u, r, a, b, τ *Expr[Real],
					left, right, nonnegative Fact,
				) {

					plane := arg.Have(
						"the ray has no coordinates beyond the plane",
						"vec⟨2⟩(&0, «ray»)",
						Simp(Fwd(plane_sector.SlopeDirectionDef), Fwd(vec_space.VecDef)),
						ByArith())
					coordinates := arg.Have(
						"the horizontal component is the radius times the slope",
						"«ray»(1) = r ∧ «ray»(0) = r * u",
						Simp(Fwd(plane_sector.SlopeDirectionDef)),
						ByArith())
					within := arg.Have(
						"the ray stays between the two bounding directions",
						"fst(I) * «ray»(1) ≤ «ray»(0) ∧ «ray»(0) ≤ snd(I) * «ray»(1)",
						ByArith(left, right, nonnegative, coordinates))
					arg.Show(
						"only the radial interval remains to test",
						Simp(
							Fwd(tensor_window.WindowRectangleDef),
							Fwd(tensor_window.MomentumConeDef),
							Fwd(euclidean.VecPlaneDef)),
						BySets(nonnegative, coordinates, within, plane))
				})
			return ctx.Theorem(headline,
				func(
					arg *Argument,
					I1, I2, J *Expr[Prod[Real, Real]],
					s1, s2, u, l1, l2, ε, r, τ, a, b *Expr[Real],
					balance, first, second, small, top, nonnegative, positive Fact,
				) {
					equilibrium := term_circuit.GateEquilibriumDef.At(I1, I2, J, s1, s2, u, l1, l2)
					lower, upper := arg.TermAs[Real]("«low» * a"), arg.TermAs[Real]("«high» * b")
					heights := arg.Have(
						"evaluate the three rectangles along the equilibrium rays",
						"«parent» = COND(a ≤ r ∧ r ≤ b, τ / &3, &0) ∧ "+
							"«child»(I₁, s₁, l₁) = COND(«low» * a ≤ l₁ * r ∧ l₁ * r ≤ «high» * b, τ, &0) ∧ "+
							"«child»(I₂, s₂, l₂) = COND(«low» * a ≤ l₂ * r ∧ l₂ * r ≤ «high» * b, τ, &0)",
						ByArith(
							positive,
							balance,
							equilibrium,
							At(onRay, J, u, r, a, b, arg.TermAs[Real]("τ / &3")),
							At(onRay, I1, s1, arg.TermAs[Real]("l₁ * r"), lower, upper, τ),
							At(onRay, I2, s2, arg.TermAs[Real]("l₂ * r"), lower, upper, τ)))
					arg.Show(
						"inside the output band both children reach the required height and outside it the output vanishes",
						ByArith(
							small,
							nonnegative,
							top,
							first,
							second,
							positive,
							heights,
							balance,
							equilibrium,
							GateJetBand.At(I1, I2, J, s1, s2, u, l1, l2, ε, r, τ, a, b)))
				})
		}),
})}
