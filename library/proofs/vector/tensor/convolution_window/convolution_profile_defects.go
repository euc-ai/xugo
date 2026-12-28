package convolution_window

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/analysis/bose_measure"
	"github.com/euc-ai/xugo/library/proofs/measure/density_measure"
	"github.com/euc-ai/xugo/library/proofs/measure/measurable_function"
	"github.com/euc-ai/xugo/library/proofs/measure/measure_integral"
	"github.com/euc-ai/xugo/library/proofs/measure/measure_space"
	"github.com/euc-ai/xugo/library/proofs/real/real_topology"
	"github.com/euc-ai/xugo/library/proofs/topology/borel_space"
	"github.com/euc-ai/xugo/library/proofs/topology/continuous"
	"github.com/euc-ai/xugo/library/proofs/topology/topological_space"
	"github.com/euc-ai/xugo/library/proofs/topology/ultrafilter"
	"github.com/euc-ai/xugo/library/proofs/vector/euclidean"
	"github.com/euc-ai/xugo/library/proofs/vector/euclidean_topology"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/momentum_profile"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/probe_lattice"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/probe_limit"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_window"
	"github.com/euc-ai/xugo/library/registry"
)

// OutputDefects — the defect of the probe of a slot of the ray at
// the parameter t against the entry of the reduced list is, in the limit,
// zero on an input slot, where the two probes agree, and the capacity of the
// rectangle on an output slot, where the ramp carries the rectangle plus t
// times the residual against t times the residual alone: the defect of two
// profile probes is the capacity integral of the positive part of their
// difference (the profile family of the window), and that difference is the
// rectangle.
var OutputDefects = outputDefectsThm{family.Add(registry.ProofEntry{
	Name: "OutputDefects",
	Key:  "prop_28805e3fd1a638fa",
	Reading: "S is an ultra window system and the local limit system at the " +
		"scale κ / b; O is the probes of the ramp G of the profile data on the slot " +
		"sectors I, Jv the reduced list at the ray parameter t ≥ 1, whose output " +
		"slots carry the probe of pv = t · P on the hull, and j a slot of the ray.",
	Build: family.Theorem(Statement{
		Binders: "∀k:num. " +
			"∀S:window_system(D). " +
			"∀O:(real → D → num → cone_probe(rational_function(complex))). " +
			"∀t:real. " +
			"∀Jv:(D → num → cone_probe(rational_function(complex))). " +
			"∀I₁ I₂:prod(real, real). " +
			"∀V pv:((num → real) → real). " +
			"∀s:num. " +
			"∀g:real. " +
			"∀Dp:((num → real) → real). " +
			"∀b:num. " +
			"∀P Q:((num → real) → real). " +
			"∀σ:(num → real). " +
			"∀h:real. " +
			"∀m:num. " +
			"∀ρ:real. " +
			"∀J:prod(real, real). " +
			"∀l u:real. " +
			"∀B:(num → (num → real) → real). " +
			"∀η:real. " +
			"∀I:(num → prod(real, real)). " +
			"∀G:(real → num → (num → real) → real). " +
			"∀H:(site_tensor(complex, num → real) → real). " +
			"∀p:num. " +
			"∀κ:real. " +
			"∀j:num.",
		Hypotheses: []string{
			"ultra_window(S)",
			"local_limit_system(H, p, κ / &b, S)",
			"Jv = λz:D. λi:num. COND(i < 2 * k, O(t, z, i), profile_probe(S, conv_hull(I₁, I₂), &0, pv, z))",
			"pv = λξ:(num → real). t * P(ξ)",
			"Dp = conv_density_profile(b, conv_envelope(g, s, σ))",
			"P = conv_residual(Q, V)",
			"Q = conv_output_envelope(b, g, s, m, ρ, h, σ)",
			"V = conv_rectangle(b, h, J, l, u)",
			"B = conv_strip(k, I₁, I₂, b, h, l, u, η)",
			"I = conv_slot_sector(k, I₁, I₂)",
			"σ = conv_scores(g, ρ, m)",
			"O = conv_profile_probe(S, I, G)",
			"G = conv_ramp(k, Dp, B, V, P)",
			"&1 ≤ t",
			"0 < b",
			"conv_grid(h, g, ρ, m, s)",
			"two_sectors(I₁, I₂)",
			"sector_within(J, conv_hull(I₁, I₂))",
			"&0 < h",
			"&0 < l",
			"momentum_profile(conv_hull(I₁, I₂), &0, pv)",
			"j < 2 * k + (2 * k - 1)",
		},
		Conclusion: "ultra_below(S.filter, " +
			"    λz:D. probe_defect(window_field(S, z), window_price(S, z), O(t, z, j), Jv(z, j)), " +
			"    λz:D. COND(j < 2 * k, &0, capacity_integral(conv_hull(I₁, I₂), V)))",
	}, func(
		arg *Argument,
		k *Expr[Nat],
		S *Expr[WindowSystem[D]],
		O *Arrow[Real, Fun[D, Fun[Nat, ConeProbe[blockScalar]]]],
		t *Expr[Real],
		Jv *Arrow[D, Fun[Nat, ConeProbe[blockScalar]]],
		I1, I2 *Expr[Prod[Real, Real]],
		V, pv *Arrow[Fun[Nat, Real], Real],
		s *Expr[Nat],
		g *Expr[Real],
		Dp *Arrow[Fun[Nat, Real], Real],
		b *Expr[Nat],
		P, Q *Arrow[Fun[Nat, Real], Real],
		σ *Arrow[Nat, Real],
		h *Expr[Real],
		m *Expr[Nat],
		ρ *Expr[Real],
		J *Expr[Prod[Real, Real]],
		l, u *Expr[Real],
		B *Arrow[Nat, Fun[Fun[Nat, Real], Real]],
		η *Expr[Real],
		I *Arrow[Nat, Prod[Real, Real]],
		G *Arrow[Real, Fun[Nat, Fun[Fun[Nat, Real], Real]]],
		H *Arrow[SiteTensor[Complex, Fun[Nat, Real]], Real],
		p *Expr[Nat],
		κ *Expr[Real],
		j *Expr[Nat],
		window, local, reduced, residual, density, excess, outputDef, rect, stripDef, slotSectors, scores, probesDef, ramp, ray, scale, grid, sectorsOf, hullWithin, height, start, suppliedProfile, slot Fact,
	) {
		ultraParts := arg.Conjuncts(
			arg.Unfolded(window, UltraWindowDef),
			"The filter is an ultrafilter",
			"The window system is a probe limit system")
		ultra, system := ultraParts[0], ultraParts[1]
		rectangle := arg.Unfolded(rect, ConvRectangleDef)
		sectors := arg.Unfolded(slotSectors, ConvSlotSectorDef)
		probes := arg.Unfolded(probesDef, ConvProfileProbeDef)
		familyAt := arg.Unfolded(ramp, ConvRampDef)
		family := arg.Have(
			"Every slot of the ray carries an admissible nonnegative profile",
			Statement{
				Binders:    "∀j:num.",
				Hypotheses: []string{"j < 2 * k + (2 * k - 1)"},
				Conclusion: "fst(I(j)) < snd(I(j)) ∧ " +
					"(∀α:real. &0 ≤ α ⇒ momentum_profile(I(j), &0, G(α, j)) ∧ (∀ξ:(num → real). &0 ≤ G(α, j, ξ)))",
			},
			By(
				density,
				excess,
				outputDef,
				rect,
				stripDef,
				slotSectors,
				scores,
				ramp,
				scale,
				grid,
				sectorsOf,
				hullWithin,
				height,
				start,
				At(RayProfiles, k, I, G, I1, I2, V, s, g, Dp, b, P, Q, σ, h, m, ρ, J, l, u, B, η)))
		defect := arg.Have(
			"Identify the limiting defect separately on each block",
			"ultra_equal(S.filter, "+
				"    λz:D. probe_defect(window_field(S, z), window_price(S, z), O(t, z, j), Jv(z, j)), "+
				"    λz:D. COND(j < 2 * k, &0, capacity_integral(conv_hull(I₁, I₂), V)))",
			Derive(func(arg *Argument) {
				arg.Cases(arg.Term("j < 2 * k"))
				arg.When(
					"Input entries agree",
					func(arg *Argument, holds Fact) {
						prices := arg.Have(
							"The local price is a tensor functional on a large set",
							"{z:D | tensor_functional(window_field(S, z), window_valuation(S, z), window_price(S, z))} ∈ "+
								"S.filter",
							By(
								system,
								At(
									probe_limit.ProbeLimitSystemDef,
									arg.Term("S.filter"),
									arg.Term("window_field(S)"),
									arg.Term("window_valuation(S)"),
									arg.Term("window_price(S)"))))
						legal := arg.Have(
							"The current probe of the slot is legal on a large set",
							"{z:D | "+
								"    probe_on(window_field(S, z), "+
								"        window_valuation(S, z), "+
								"        window_group(S, z), "+
								"        I(j), "+
								"        O(t, z, j))} ∈ "+
								"S.filter",
							Derive(func(arg *Argument) {
								parameter := arg.Have(
									"The chosen parameter is nonnegative",
									"&0 ≤ t",
									ByArith(ray))
								valid := arg.Have(
									"The current profile is admissible on the sector of the slot",
									"fst(I(j)) < snd(I(j)) ∧ momentum_profile(I(j), &0, G(t, j))",
									By(At(family, arg.Term("j")), slot, parameter))
								probe := arg.Have(
									"Its probe is a window probe",
									"window_probe_on(S, I(j), profile_probe(S, I(j), &0, G(t, j)))",
									By(
										local,
										valid,
										At(
											momentum_profile.ProfileProbeOn,
											H,
											p,
											arg.Term("κ / &b"),
											S,
											arg.Term("I(j)"),
											arg.Term("&0"),
											arg.Term("G(t, j)"))))
								identify := arg.Have(
									"It is the entry of the ray at this slot",
									"window_probe_on(S, I(j), λz:D. O(t, z, j))",
									ByArith(probe, probes))
								arg.Do(By(
									identify,
									At(tensor_window.WindowProbeOnDef, S, arg.Term("I(j)"), arg.Term("λz:D. O(t, z, j)")),
									At(
										probe_limit.ProbeLimitOnDef,
										arg.Term("S.filter"),
										arg.Term("window_field(S)"),
										arg.Term("window_valuation(S)"),
										arg.Term("window_group(S)"),
										arg.Term("λz:D. I(j)"),
										arg.Term("λz:D. O(t, z, j)"))))
							}))
						reflexive := arg.Have(
							"Each legal probe supplies itself",
							Statement{
								Binders: "∀z:D.",
								Hypotheses: []string{
									"tensor_functional(window_field(S, z), window_valuation(S, z), window_price(S, z))",
									"probe_on(window_field(S, z), window_valuation(S, z), window_group(S, z), I(j), O(t, z, j))",
								},
								Conclusion: "probe_below(window_field(S, z), window_price(S, z), O(t, z, j), O(t, z, j))",
							},
							Derive(func(arg *Argument) {
								arg.Fix("z")
								valid := arg.Assume()
								arg.Do(By(
									valid,
									At(
										probe_lattice.ProbeOrderSupply,
										arg.Term("window_field(S, z)"),
										arg.Term("window_valuation(S, z)"),
										arg.Term("window_price(S, z)"),
										arg.Term("window_group(S, z)"),
										arg.Term("I(j)"),
										arg.Term("O(t, z, j)"),
										arg.Term("O(t, z, j)"))))
							}))
						supplied := arg.Have(
							"The comparison holds on a large set",
							"{z:D | probe_below(window_field(S, z), window_price(S, z), O(t, z, j), O(t, z, j))} ∈ S.filter",
							By(
								ultra,
								prices,
								legal,
								reflexive,
								ultrafilter.UltraLargeOfTwo.At(
									arg.TermAs[Set[Set[D]]]("S.filter"),
									arg.TermAs[Set[D]](
										"{z:D | tensor_functional(window_field(S, z), window_valuation(S, z), window_price(S, z))}"),
									arg.TermAs[Set[D]](
										"{z:D | "+
											"    probe_on(window_field(S, z), window_valuation(S, z), window_group(S, z), I(j), O(t, z, j))}"),
									arg.TermAs[Set[D]](
										"{z:D | probe_below(window_field(S, z), window_price(S, z), O(t, z, j), O(t, z, j))}"))))
						vanishes := arg.Have(
							"The self defect is zero in the limit",
							"ultra_equal(S.filter, "+
								"    λz:D. probe_defect(window_field(S, z), window_price(S, z), O(t, z, j), O(t, z, j)), "+
								"    λz:D. &0)",
							By(
								ultra,
								supplied,
								At(
									probe_limit.ProbeLimitBelowPointwise,
									arg.Term("S.filter"),
									arg.Term("window_field(S)"),
									arg.Term("window_price(S)"),
									arg.Term("λz:D. O(t, z, j)"),
									arg.Term("λz:D. O(t, z, j)")),
								At(
									probe_limit.ProbeLimitBelowDef,
									arg.Term("S.filter"),
									arg.Term("window_field(S)"),
									arg.Term("window_price(S)"),
									arg.Term("λz:D. O(t, z, j)"),
									arg.Term("λz:D. O(t, z, j)"))))
						arg.Do(ByArith(vanishes, reduced, holds))
					})
				arg.Otherwise(
					"The difference on an output entry is the rectangle",
					func(arg *Argument, fails Fact) {
						sector := arg.Have(
							"This output slot uses the hull",
							"I(j) = conv_hull(I₁, I₂)",
							By(sectors, fails))
						parameter := arg.Have(
							"The chosen parameter is nonnegative",
							"&0 ≤ t",
							ByArith(ray))
						valid := arg.Have(
							"The current output is a profile on the hull",
							"fst(conv_hull(I₁, I₂)) < snd(conv_hull(I₁, I₂)) ∧ "+
								"momentum_profile(conv_hull(I₁, I₂), &0, G(t, j))",
							By(At(family, arg.Term("j")), slot, sector, parameter))
						probesOn := arg.Have(
							"The window represents the profile family",
							"profile_family(S, profile_probe(S))",
							By(local, At(momentum_profile.ProfileTheorem, H, p, arg.Term("κ / &b"), S)))
						comparison := arg.Have(
							"Compute the defect by integrating the positive difference",
							"ultra_equal(S.filter, "+
								"    window_defect(S, "+
								"        profile_probe(S, conv_hull(I₁, I₂), &0, G(t, j)), "+
								"        profile_probe(S, conv_hull(I₁, I₂), &0, pv)), "+
								"    λz:D. capacity_integral(conv_hull(I₁, I₂), λξ:(num → real). max(G(t, j, ξ) - pv(ξ), &0)))",
							By(
								probesOn,
								valid,
								suppliedProfile,
								At(tensor_window.ProfileFamilyDef, S, arg.Term("profile_probe(S)"))))
						sign := arg.Have(
							"The rectangle has nonnegative height",
							"∀ξ:(num → real). &0 ≤ V(ξ)",
							ByArith(height, rectangle, tensor_window.WindowRectangleDef))
						difference := arg.Have(
							"Subtracting the scaled residual leaves the rectangle",
							"(λξ:(num → real). max(G(t, j, ξ) - pv(ξ), &0)) = V",
							Derive(func(arg *Argument) {
								arg.Do(Funext())
								arg.Do(ByArith(sign, familyAt, residual, fails))
							}))
						entries := arg.Have(
							"Identify both profile probes in their lists",
							"(λz:D. O(t, z, j)) = profile_probe(S, conv_hull(I₁, I₂), &0, G(t, j)) ∧ "+
								"(λz:D. Jv(z, j)) = profile_probe(S, conv_hull(I₁, I₂), &0, pv)",
							ByArith(probes, reduced, fails, sector))
						arg.Do(ByArith(
							comparison,
							entries,
							fails,
							difference,
							At(
								tensor_window.WindowDefectDef,
								S,
								arg.Term("profile_probe(S, conv_hull(I₁, I₂), &0, G(t, j))"),
								arg.Term("profile_probe(S, conv_hull(I₁, I₂), &0, pv)"))))
					})
			}))
		estimate := arg.Have(
			"Convert limiting equality to the desired upper comparison",
			Statement{
				Binders:    "∀e:real.",
				Hypotheses: []string{"&0 < e"},
				Conclusion: "{z:D | " +
					"    probe_defect(window_field(S, z), window_price(S, z), O(t, z, j), Jv(z, j)) < " +
					"    COND(j < 2 * k, &0, capacity_integral(conv_hull(I₁, I₂), V)) + e} ∈ " +
					"S.filter",
			},
			Derive(func(arg *Argument) {
				equality := arg.Unfolded(defect, probe_limit.UltraEqualDef)
				arg.Fix("e")
				tolerance := arg.Assume()
				pointwise := arg.Have(
					"An absolute error controls the one-sided error",
					Statement{
						Binders: "∀z:D.",
						Hypotheses: []string{
							"|probe_defect(window_field(S, z), window_price(S, z), O(t, z, j), Jv(z, j)) - " +
								"    COND(j < 2 * k, &0, capacity_integral(conv_hull(I₁, I₂), V))| < " +
								"e",
						},
						Conclusion: "probe_defect(window_field(S, z), window_price(S, z), O(t, z, j), Jv(z, j)) < " +
							"COND(j < 2 * k, &0, capacity_integral(conv_hull(I₁, I₂), V)) + e",
					},
					ByArith())
				arg.Show(
					"Retain the indices satisfying that one-sided bound",
					By(
						ultra,
						At(equality, arg.Term("e")),
						tolerance,
						pointwise,
						ultrafilter.UltraSuperset.At(
							arg.TermAs[Set[Set[D]]]("S.filter"),
							arg.TermAs[Set[D]](
								"{z:D | "+
									"    |probe_defect(window_field(S, z), window_price(S, z), O(t, z, j), Jv(z, j)) - "+
									"        COND(j < 2 * k, &0, capacity_integral(conv_hull(I₁, I₂), V))| < "+
									"    e}"),
							arg.TermAs[Set[D]](
								"{z:D | "+
									"    probe_defect(window_field(S, z), window_price(S, z), O(t, z, j), Jv(z, j)) < "+
									"    COND(j < 2 * k, &0, capacity_integral(conv_hull(I₁, I₂), V)) + e}"))))
			}))
		arg.Show(
			"The omitted window pays for the output defect in the limit",
			By(
				estimate,
				At(
					probe_limit.UltraBelowDef,
					arg.Term("S.filter"),
					arg.Term("λz:D. probe_defect(window_field(S, z), window_price(S, z), O(t, z, j), Jv(z, j))"),
					arg.Term("λz:D. COND(j < 2 * k, &0, capacity_integral(conv_hull(I₁, I₂), V))"))))
	}),
})}

// InputDefects — the defect of the probe of an input slot of the
// ray at the parameter t against its probe at the parameter 0 is, in the
// limit, at most t times the capacity of the density profile plus t times
// the capacity of the strip of the input: the probe of t times the density
// profile is inserted between the two, the defect is at most the sum of the
// two successive defects, and each of these is the capacity integral of the
// positive part of a difference of profiles (the profile family of the
// window), which the ramp makes t times the density profile and t times the
// strip.
var InputDefects = inputDefectsThm{family.Add(registry.ProofEntry{
	Name: "InputDefects",
	Key:  "prop_21732389d22e3d23",
	Reading: "S is an ultra window system and the local limit system at the scale κ / b; O is " +
		"the probes of the ramp G of the profile data on the slot sectors I at the ray parameters " +
		"0 and t ≥ 1, and j one of the 2k input slots, whose sector is conv_sector(k, I₁, I₂, j).",
	Build: family.Theorem(Statement{
		Binders: "∀k:num. " +
			"∀S:window_system(D). " +
			"∀O:(real → D → num → cone_probe(rational_function(complex))). " +
			"∀t:real. " +
			"∀I₁ I₂:prod(real, real). " +
			"∀Dp:((num → real) → real). " +
			"∀B:(num → (num → real) → real). " +
			"∀V:((num → real) → real). " +
			"∀s:num. " +
			"∀g:real. " +
			"∀b:num. " +
			"∀P Q:((num → real) → real). " +
			"∀σ:(num → real). " +
			"∀h:real. " +
			"∀m:num. " +
			"∀ρ:real. " +
			"∀J:prod(real, real). " +
			"∀l u η:real. " +
			"∀I:(num → prod(real, real)). " +
			"∀G:(real → num → (num → real) → real). " +
			"∀H:(site_tensor(complex, num → real) → real). " +
			"∀p:num. " +
			"∀κ:real. " +
			"∀j:num.",
		Hypotheses: []string{
			"ultra_window(S)",
			"local_limit_system(H, p, κ / &b, S)",
			"Dp = conv_density_profile(b, conv_envelope(g, s, σ))",
			"P = conv_residual(Q, V)",
			"Q = conv_output_envelope(b, g, s, m, ρ, h, σ)",
			"V = conv_rectangle(b, h, J, l, u)",
			"B = conv_strip(k, I₁, I₂, b, h, l, u, η)",
			"I = conv_slot_sector(k, I₁, I₂)",
			"σ = conv_scores(g, ρ, m)",
			"O = conv_profile_probe(S, I, G)",
			"G = conv_ramp(k, Dp, B, V, P)",
			"&1 ≤ t",
			"0 < b",
			"conv_grid(h, g, ρ, m, s)",
			"two_sectors(I₁, I₂)",
			"sector_within(J, conv_hull(I₁, I₂))",
			"&0 < h",
			"&0 < l",
			"j < 2 * k",
		},
		Conclusion: "ultra_below(S.filter, " +
			"    λz:D. probe_defect(window_field(S, z), window_price(S, z), O(t, z, j), O(&0, z, j)), " +
			"    λz:D. " +
			"        t * " +
			"        (capacity_integral(conv_sector(k, I₁, I₂, j), Dp) + " +
			"            capacity_integral(conv_sector(k, I₁, I₂, j), B(j))))",
	}, func(
		arg *Argument,
		k *Expr[Nat],
		S *Expr[WindowSystem[D]],
		O *Arrow[Real, Fun[D, Fun[Nat, ConeProbe[blockScalar]]]],
		t *Expr[Real],
		I1, I2 *Expr[Prod[Real, Real]],
		Dp *Arrow[Fun[Nat, Real], Real],
		B *Arrow[Nat, Fun[Fun[Nat, Real], Real]],
		V *Arrow[Fun[Nat, Real], Real],
		s *Expr[Nat],
		g *Expr[Real],
		b *Expr[Nat],
		P, Q *Arrow[Fun[Nat, Real], Real],
		σ *Arrow[Nat, Real],
		h *Expr[Real],
		m *Expr[Nat],
		ρ *Expr[Real],
		J *Expr[Prod[Real, Real]],
		l, u, η *Expr[Real],
		I *Arrow[Nat, Prod[Real, Real]],
		G *Arrow[Real, Fun[Nat, Fun[Fun[Nat, Real], Real]]],
		H *Arrow[SiteTensor[Complex, Fun[Nat, Real]], Real],
		p *Expr[Nat],
		κ *Expr[Real],
		j *Expr[Nat],
		window, local, density, excess, outputDef, rect, stripDef, slotSectors, scores, probesDef, ramp, ray, scale, grid, sectorsOf, hullWithin, height, start, slot Fact,
	) {
		ultraParts := arg.Conjuncts(
			arg.Unfolded(window, UltraWindowDef),
			"The filter is an ultrafilter",
			"The window system is a probe limit system")
		ultra, system := ultraParts[0], ultraParts[1]
		strip := arg.Unfolded(stripDef, ConvStripDef)
		sectors := arg.Unfolded(slotSectors, ConvSlotSectorDef)
		probes := arg.Unfolded(probesDef, ConvProfileProbeDef)
		familyAt := arg.Unfolded(ramp, ConvRampDef)
		family := arg.Have(
			"Every slot of the ray carries an admissible nonnegative profile",
			Statement{
				Binders:    "∀j:num.",
				Hypotheses: []string{"j < 2 * k + (2 * k - 1)"},
				Conclusion: "fst(I(j)) < snd(I(j)) ∧ " +
					"(∀α:real. &0 ≤ α ⇒ momentum_profile(I(j), &0, G(α, j)) ∧ (∀ξ:(num → real). &0 ≤ G(α, j, ξ)))",
			},
			By(
				density,
				excess,
				outputDef,
				rect,
				stripDef,
				slotSectors,
				scores,
				ramp,
				scale,
				grid,
				sectorsOf,
				hullWithin,
				height,
				start,
				At(RayProfiles, k, I, G, I1, I2, V, s, g, Dp, b, P, Q, σ, h, m, ρ, J, l, u, B, η)))
		radialProfiles := arg.Have(
			"The density profile and its nonnegative multiples are admissible on the input sector",
			"fst(conv_sector(k, I₁, I₂, j)) < snd(conv_sector(k, I₁, I₂, j)) ∧ "+
				"momentum_profile(conv_sector(k, I₁, I₂, j), &0, Dp) ∧ "+
				"(∀α:real. "+
				"    &0 ≤ α ⇒ momentum_profile(conv_sector(k, I₁, I₂, j), &0, λξ:(num → real). α * Dp(ξ))) ∧ "+
				"(∀ξ:(num → real). &0 ≤ Dp(ξ))",
			By(
				density,
				scores,
				scale,
				grid,
				height,
				sectorsOf,
				slot,
				At(DepthProfiles, k, I1, I2, Dp, s, g, b, σ, h, m, ρ, j)))
		measure := arg.Have(
			"Use the capacity measure on the punctured plane",
			"measure_on(vec_plane ∖ {λi:num. &0}, "+
				"    borel_sets(subtopology(euclidean_topology(2), vec_plane ∖ {λi:num. &0})), "+
				"    capacity_measure)",
			Derive(func(arg *Argument) {
				bose := arg.Have(
					"Read the underlying measure there",
					"measure_on(vec_plane ∖ {λi:num. &0}, "+
						"    borel_sets(subtopology(euclidean_topology(2), vec_plane ∖ {λi:num. &0})), "+
						"    bose_mass)",
					By(bose_measure.BoseMeasure, At(bose_measure.BoseHingesDef, arg.Term("bose_mass"))))
				sigma := arg.Have(
					"The punctured plane carries a Borel sigma algebra",
					"sigma_algebra_on(vec_plane ∖ {λi:num. &0}, "+
						"    borel_sets(subtopology(euclidean_topology(2), vec_plane ∖ {λi:num. &0})))",
					By(
						bose,
						At(
							measure_space.MeasureSigmaAlgebra,
							arg.Term("vec_plane ∖ {λi:num. &0}"),
							arg.Term("borel_sets(subtopology(euclidean_topology(2), vec_plane ∖ {λi:num. &0}))"),
							arg.Term("bose_mass"))))
				plane := arg.Have(
					"The Euclidean topology has the plane as carrier",
					"⋃euclidean_topology(2) = vec_plane",
					By(euclidean.VecPlaneDef, At(euclidean_topology.EuclideanSpace, arg.Term("2"))))
				punctured := arg.Have(
					"The subspace topology removes just the origin",
					"⋃subtopology(euclidean_topology(2), vec_plane ∖ {λi:num. &0}) = vec_plane ∖ {λi:num. &0}",
					BySets(
						plane,
						At(
							topological_space.SubtopologySpace,
							arg.Term("euclidean_topology(2)"),
							arg.Term("vec_plane ∖ {λi:num. &0}"))))
				topology := arg.Have(
					"The punctured plane has its induced topology",
					"is_topology(subtopology(euclidean_topology(2), vec_plane ∖ {λi:num. &0}))",
					By(
						At(euclidean_topology.EuclideanTopology, arg.Term("2")),
						At(
							topological_space.SubtopologyTopology,
							arg.Term("euclidean_topology(2)"),
							arg.Term("vec_plane ∖ {λi:num. &0}"))))
				restricted := arg.Have(
					"Restrict the radial coordinate to this subspace",
					"continuous_map(subtopology(euclidean_topology(2), vec_plane ∖ {λi:num. &0}), "+
						"    real_topology, "+
						"    λξ:(num → real). ξ(1))",
					By(
						At(euclidean_topology.CoordinateContinuous, arg.Term("2"), arg.Term("1")),
						At(
							continuous.FromSubtopology,
							arg.Term("euclidean_topology(2)"),
							arg.Term("real_topology"),
							arg.Term("λξ:(num → real). ξ(1)"),
							arg.Term("vec_plane ∖ {λi:num. &0}"))))
				radialMap := arg.Have(
					"A continuous radial coordinate is Borel",
					"borel_map(subtopology(euclidean_topology(2), vec_plane ∖ {λi:num. &0}), "+
						"    real_topology, "+
						"    λξ:(num → real). ξ(1))",
					By(
						topology,
						restricted,
						real_topology.RealTopology,
						At(
							borel_space.ContinuousMapBorel,
							arg.Term("subtopology(euclidean_topology(2), vec_plane ∖ {λi:num. &0})"),
							arg.Term("real_topology"),
							arg.Term("λξ:(num → real). ξ(1)"))))
				coordinate := arg.Have(
					"The radial coordinate is real measurable",
					"real_measurable(vec_plane ∖ {λi:num. &0}, "+
						"    borel_sets(subtopology(euclidean_topology(2), vec_plane ∖ {λi:num. &0})), "+
						"    λξ:(num → real). ξ(1))",
					By(
						radialMap,
						punctured,
						real_topology.RealSpace,
						At(
							borel_space.BorelMapDef,
							arg.Term("subtopology(euclidean_topology(2), vec_plane ∖ {λi:num. &0})"),
							arg.Term("real_topology"),
							arg.Term("λξ:(num → real). ξ(1)")),
						At(
							measurable_function.RealMeasurableDef,
							arg.Term("vec_plane ∖ {λi:num. &0}"),
							arg.Term("borel_sets(subtopology(euclidean_topology(2), vec_plane ∖ {λi:num. &0}))"),
							arg.Term("λξ:(num → real). ξ(1)"))))
				extended := arg.Have(
					"The radial weight is extended measurable",
					"extended_measurable(vec_plane ∖ {λi:num. &0}, "+
						"    borel_sets(subtopology(euclidean_topology(2), vec_plane ∖ {λi:num. &0})), "+
						"    λξ:(num → real). extended_of_real(ξ(1)))",
					By(
						coordinate,
						sigma,
						At(
							measurable_function.ExtendedMeasurableOfReal,
							arg.Term("vec_plane ∖ {λi:num. &0}"),
							arg.Term("borel_sets(subtopology(euclidean_topology(2), vec_plane ∖ {λi:num. &0}))"),
							arg.Term("λξ:(num → real). ξ(1)"))))
				arg.Do(By(
					bose,
					extended,
					tensor_window.CapacityMeasureDef,
					At(
						density_measure.DensityMeasure,
						arg.Term("vec_plane ∖ {λi:num. &0}"),
						arg.Term("borel_sets(subtopology(euclidean_topology(2), vec_plane ∖ {λi:num. &0}))"),
						arg.Term("bose_mass"),
						arg.Term("λξ:(num → real). extended_of_real(ξ(1))"))))
			}))
		parameters := arg.Have(
			"Keep this slot in the full list at both nonnegative parameters",
			"j < 2 * k + (2 * k - 1) ∧ &0 ≤ t ∧ &0 ≤ &0",
			ByArith(slot, ray))
		sector := arg.Have(
			"Read the input sector according to its block",
			"I(j) = conv_sector(k, I₁, I₂, j)",
			By(slot, sectors))
		depth := arg.Have(
			"Select the original depth profile and its scaled versions",
			"fst(conv_sector(k, I₁, I₂, j)) < snd(conv_sector(k, I₁, I₂, j)) ∧ "+
				"momentum_profile(conv_sector(k, I₁, I₂, j), &0, λξ:(num → real). t * Dp(ξ)) ∧ "+
				"(∀ξ:(num → real). &0 ≤ Dp(ξ))",
			By(radialProfiles, parameters))
		profilesOn := arg.Have(
			"Read the initial and current input profiles",
			"momentum_profile(conv_sector(k, I₁, I₂, j), &0, G(&0, j)) ∧ "+
				"momentum_profile(conv_sector(k, I₁, I₂, j), &0, G(t, j))",
			By(At(family, arg.Term("j")), parameters, sector))
		familyOn := arg.Have(
			"The local system realizes the profile family",
			"profile_family(S, profile_probe(S))",
			By(local, At(momentum_profile.ProfileTheorem, H, p, arg.Term("κ / &b"), S)))
		linear := arg.Have(
			"Pull the common parameter through the capacity integral",
			"∀F:((num → real) → real). "+
				"    capacity_integral(conv_sector(k, I₁, I₂, j), λξ:(num → real). t * F(ξ)) = "+
				"    t * capacity_integral(conv_sector(k, I₁, I₂, j), F)",
			Derive(func(arg *Argument) {
				arg.Fix("F")
				restriction := arg.Have(
					"Restricting to the cone commutes with multiplication by the parameter",
					"(λξ:(num → real). COND(ξ ∈ momentum_cone(conv_sector(k, I₁, I₂, j)), t * F(ξ), &0)) = "+
						"λξ:(num → real). t * COND(ξ ∈ momentum_cone(conv_sector(k, I₁, I₂, j)), F(ξ), &0)",
					Derive(func(arg *Argument) {
						arg.Do(Funext())
						arg.Do(ByArith())
					}))
				arg.Do(By(
					measure,
					restriction,
					At(
						tensor_window.CapacityIntegralDef,
						arg.Term("conv_sector(k, I₁, I₂, j)"),
						arg.Term("λξ:(num → real). t * F(ξ)")),
					At(tensor_window.CapacityIntegralDef, arg.Term("conv_sector(k, I₁, I₂, j)"), arg.Term("F")),
					At(
						measure_integral.IntegralScale,
						arg.Term("vec_plane ∖ {λi:num. &0}"),
						arg.Term("borel_sets(subtopology(euclidean_topology(2), vec_plane ∖ {λi:num. &0}))"),
						arg.Term("capacity_measure"),
						arg.Term("λξ:(num → real). COND(ξ ∈ momentum_cone(conv_sector(k, I₁, I₂, j)), F(ξ), &0)"),
						t)))
			}))
		entries := arg.Have(
			"Identify the initial and current probes",
			"(λz:D. O(t, z, j)) = profile_probe(S, conv_sector(k, I₁, I₂, j), &0, G(t, j)) ∧ "+
				"(λz:D. O(&0, z, j)) = profile_probe(S, conv_sector(k, I₁, I₂, j), &0, G(&0, j))",
			ByArith(probes, sector))
		nonnegative := arg.Have(
			"The boundary correction is nonnegative",
			"∀ξ:(num → real). &0 ≤ B(j, ξ)",
			ByArith(strip, height))
		initialDifference := arg.Have(
			"The radial profile is the full difference from the zero input",
			"(λξ:(num → real). max(t * Dp(ξ) - G(&0, j, ξ), &0)) = λξ:(num → real). t * Dp(ξ)",
			Derive(func(arg *Argument) {
				arg.Do(Funext())
				arg.Fix("ξ")
				arg.Do(ByArith(familyAt, slot, parameters, depth, nonnegative))
			}))
		radialLimit := arg.Have(
			"Compute the defect of the radial profile over the zero input",
			"ultra_equal(S.filter, "+
				"    window_defect(S, "+
				"        profile_probe(S, conv_sector(k, I₁, I₂, j), &0, λξ:(num → real). t * Dp(ξ)), "+
				"        profile_probe(S, conv_sector(k, I₁, I₂, j), &0, G(&0, j))), "+
				"    λz:D. "+
				"        capacity_integral(conv_sector(k, I₁, I₂, j), "+
				"            λξ:(num → real). max(t * Dp(ξ) - G(&0, j, ξ), &0)))",
			By(
				familyOn,
				depth,
				profilesOn,
				At(tensor_window.ProfileFamilyDef, S, arg.Term("profile_probe(S)"))))
		radialDefect := arg.Have(
			"Express that defect as the scaled radial capacity",
			"ultra_equal(S.filter, "+
				"    λz:D. "+
				"        probe_defect(window_field(S, z), "+
				"            window_price(S, z), "+
				"            profile_probe(S, conv_sector(k, I₁, I₂, j), &0, λξ:(num → real). t * Dp(ξ), z), "+
				"            O(&0, z, j)), "+
				"    λz:D. t * capacity_integral(conv_sector(k, I₁, I₂, j), Dp))",
			By(
				At(linear, Dp),
				entries,
				initialDifference,
				radialLimit,
				At(
					tensor_window.WindowDefectDef,
					S,
					arg.Term("profile_probe(S, conv_sector(k, I₁, I₂, j), &0, λξ:(num → real). t * Dp(ξ))"),
					arg.Term("profile_probe(S, conv_sector(k, I₁, I₂, j), &0, G(&0, j))"))))
		stripDifference := arg.Have(
			"The remaining difference is the scaled boundary term",
			"(λξ:(num → real). max(G(t, j, ξ) - t * Dp(ξ), &0)) = λξ:(num → real). t * B(j, ξ)",
			Derive(func(arg *Argument) {
				arg.Do(Funext())
				arg.Fix("ξ")
				arg.Do(ByArith(familyAt, slot, parameters, depth, nonnegative))
			}))
		stripLimit := arg.Have(
			"Compute the defect relative to the radial profile",
			"ultra_equal(S.filter, "+
				"    window_defect(S, "+
				"        profile_probe(S, conv_sector(k, I₁, I₂, j), &0, G(t, j)), "+
				"        profile_probe(S, conv_sector(k, I₁, I₂, j), &0, λξ:(num → real). t * Dp(ξ))), "+
				"    λz:D. "+
				"        capacity_integral(conv_sector(k, I₁, I₂, j), "+
				"            λξ:(num → real). max(G(t, j, ξ) - t * Dp(ξ), &0)))",
			By(
				familyOn,
				depth,
				profilesOn,
				At(tensor_window.ProfileFamilyDef, S, arg.Term("profile_probe(S)"))))
		stripDefect := arg.Have(
			"Express this defect as the scaled boundary capacity",
			"ultra_equal(S.filter, "+
				"    λz:D. "+
				"        probe_defect(window_field(S, z), "+
				"            window_price(S, z), "+
				"            O(t, z, j), "+
				"            profile_probe(S, conv_sector(k, I₁, I₂, j), &0, λξ:(num → real). t * Dp(ξ), z)), "+
				"    λz:D. t * capacity_integral(conv_sector(k, I₁, I₂, j), B(j)))",
			By(
				At(linear, arg.Term("B(j)")),
				entries,
				initialDifference,
				stripDifference,
				stripLimit,
				radialLimit,
				At(
					tensor_window.WindowDefectDef,
					S,
					arg.Term("profile_probe(S, conv_sector(k, I₁, I₂, j), &0, G(t, j))"),
					arg.Term("profile_probe(S, conv_sector(k, I₁, I₂, j), &0, λξ:(num → real). t * Dp(ξ))"))))
		prices := arg.Have(
			"Work on the large set carrying the tensor price",
			"{z:D | tensor_functional(window_field(S, z), window_valuation(S, z), window_price(S, z))} ∈ "+
				"S.filter",
			By(
				system,
				At(
					probe_limit.ProbeLimitSystemDef,
					arg.Term("S.filter"),
					arg.Term("window_field(S)"),
					arg.Term("window_valuation(S)"),
					arg.Term("window_price(S)"))))
		current := arg.Have(
			"The current input probe is legal on a large set",
			"{z:D | "+
				"    probe_on(window_field(S, z), "+
				"        window_valuation(S, z), "+
				"        window_group(S, z), "+
				"        conv_sector(k, I₁, I₂, j), "+
				"        O(t, z, j))} ∈ "+
				"S.filter",
			Derive(func(arg *Argument) {
				probe := arg.Have(
					"The current profile defines a window probe",
					"window_probe_on(S, "+
						"    conv_sector(k, I₁, I₂, j), "+
						"    profile_probe(S, conv_sector(k, I₁, I₂, j), &0, G(t, j)))",
					By(
						familyOn,
						depth,
						profilesOn,
						At(tensor_window.ProfileFamilyDef, S, arg.Term("profile_probe(S)"))))
				legal := arg.Have(
					"It is a limit probe on this sector",
					"probe_limit_on(S.filter, "+
						"    window_field(S), "+
						"    window_valuation(S), "+
						"    window_group(S), "+
						"    λz:D. conv_sector(k, I₁, I₂, j), "+
						"    λz:D. O(t, z, j))",
					By(
						probe,
						entries,
						At(
							tensor_window.WindowProbeOnDef,
							S,
							arg.Term("conv_sector(k, I₁, I₂, j)"),
							arg.Term("profile_probe(S, conv_sector(k, I₁, I₂, j), &0, G(t, j))"))))
				arg.Do(By(
					legal,
					At(
						probe_limit.ProbeLimitOnDef,
						arg.Term("S.filter"),
						arg.Term("window_field(S)"),
						arg.Term("window_valuation(S)"),
						arg.Term("window_group(S)"),
						arg.Term("λz:D. conv_sector(k, I₁, I₂, j)"),
						arg.Term("λz:D. O(t, z, j)"))))
			}))
		radialProbe := arg.Have(
			"The intermediate radial probe is legal on a large set",
			"{z:D | "+
				"    probe_on(window_field(S, z), "+
				"        window_valuation(S, z), "+
				"        window_group(S, z), "+
				"        conv_sector(k, I₁, I₂, j), "+
				"        profile_probe(S, conv_sector(k, I₁, I₂, j), &0, λξ:(num → real). t * Dp(ξ), z))} ∈ "+
				"S.filter",
			Derive(func(arg *Argument) {
				probe := arg.Have(
					"Use the scaled radial profile",
					"window_probe_on(S, "+
						"    conv_sector(k, I₁, I₂, j), "+
						"    profile_probe(S, conv_sector(k, I₁, I₂, j), &0, λξ:(num → real). t * Dp(ξ)))",
					By(
						familyOn,
						depth,
						profilesOn,
						At(tensor_window.ProfileFamilyDef, S, arg.Term("profile_probe(S)"))))
				legal := arg.Have(
					"Read it as a limit probe",
					"probe_limit_on(S.filter, "+
						"    window_field(S), "+
						"    window_valuation(S), "+
						"    window_group(S), "+
						"    λz:D. conv_sector(k, I₁, I₂, j), "+
						"    λz:D. profile_probe(S, conv_sector(k, I₁, I₂, j), &0, λξ:(num → real). t * Dp(ξ), z))",
					By(
						probe,
						entries,
						At(
							tensor_window.WindowProbeOnDef,
							S,
							arg.Term("conv_sector(k, I₁, I₂, j)"),
							arg.Term("profile_probe(S, conv_sector(k, I₁, I₂, j), &0, λξ:(num → real). t * Dp(ξ))"))))
				arg.Do(By(
					legal,
					At(
						probe_limit.ProbeLimitOnDef,
						arg.Term("S.filter"),
						arg.Term("window_field(S)"),
						arg.Term("window_valuation(S)"),
						arg.Term("window_group(S)"),
						arg.Term("λz:D. conv_sector(k, I₁, I₂, j)"),
						arg.Term("λz:D. profile_probe(S, conv_sector(k, I₁, I₂, j), &0, λξ:(num → real). t * Dp(ξ), z)"))))
			}))
		initial := arg.Have(
			"The initial input probe is legal on a large set",
			"{z:D | "+
				"    probe_on(window_field(S, z), "+
				"        window_valuation(S, z), "+
				"        window_group(S, z), "+
				"        conv_sector(k, I₁, I₂, j), "+
				"        O(&0, z, j))} ∈ "+
				"S.filter",
			Derive(func(arg *Argument) {
				probe := arg.Have(
					"Use the input profile at zero",
					"window_probe_on(S, "+
						"    conv_sector(k, I₁, I₂, j), "+
						"    profile_probe(S, conv_sector(k, I₁, I₂, j), &0, G(&0, j)))",
					By(
						familyOn,
						depth,
						profilesOn,
						At(tensor_window.ProfileFamilyDef, S, arg.Term("profile_probe(S)"))))
				legal := arg.Have(
					"Read the initial profile in the limit",
					"probe_limit_on(S.filter, "+
						"    window_field(S), "+
						"    window_valuation(S), "+
						"    window_group(S), "+
						"    λz:D. conv_sector(k, I₁, I₂, j), "+
						"    λz:D. O(&0, z, j))",
					By(
						probe,
						entries,
						At(
							tensor_window.WindowProbeOnDef,
							S,
							arg.Term("conv_sector(k, I₁, I₂, j)"),
							arg.Term("profile_probe(S, conv_sector(k, I₁, I₂, j), &0, G(&0, j))"))))
				arg.Do(By(
					legal,
					At(
						probe_limit.ProbeLimitOnDef,
						arg.Term("S.filter"),
						arg.Term("window_field(S)"),
						arg.Term("window_valuation(S)"),
						arg.Term("window_group(S)"),
						arg.Term("λz:D. conv_sector(k, I₁, I₂, j)"),
						arg.Term("λz:D. O(&0, z, j)"))))
			}))
		pointwise := arg.Have(
			"Bound the change by the two successive defects",
			Statement{
				Binders: "∀z:D.",
				Hypotheses: []string{
					"tensor_functional(window_field(S, z), window_valuation(S, z), window_price(S, z))",
					"probe_on(window_field(S, z), " +
						"    window_valuation(S, z), " +
						"    window_group(S, z), " +
						"    conv_sector(k, I₁, I₂, j), " +
						"    O(t, z, j))",
					"probe_on(window_field(S, z), " +
						"    window_valuation(S, z), " +
						"    window_group(S, z), " +
						"    conv_sector(k, I₁, I₂, j), " +
						"    profile_probe(S, conv_sector(k, I₁, I₂, j), &0, λξ:(num → real). t * Dp(ξ), z))",
					"probe_on(window_field(S, z), " +
						"    window_valuation(S, z), " +
						"    window_group(S, z), " +
						"    conv_sector(k, I₁, I₂, j), " +
						"    O(&0, z, j))",
				},
				Conclusion: "probe_defect(window_field(S, z), window_price(S, z), O(t, z, j), O(&0, z, j)) ≤ " +
					"probe_defect(window_field(S, z), " +
					"    window_price(S, z), " +
					"    profile_probe(S, conv_sector(k, I₁, I₂, j), &0, λξ:(num → real). t * Dp(ξ), z), " +
					"    O(&0, z, j)) + " +
					"probe_defect(window_field(S, z), " +
					"    window_price(S, z), " +
					"    O(t, z, j), " +
					"    profile_probe(S, conv_sector(k, I₁, I₂, j), &0, λξ:(num → real). t * Dp(ξ), z))",
			},
			Derive(func(arg *Argument) {
				arg.Fix("z")
				valid := arg.Assume()
				arg.Do(By(
					valid,
					At(
						probe_lattice.ProbeDefectTriangle,
						arg.Term("window_field(S, z)"),
						arg.Term("window_valuation(S, z)"),
						arg.Term("window_price(S, z)"),
						arg.Term("window_group(S, z)"),
						arg.Term("conv_sector(k, I₁, I₂, j)"),
						arg.Term("O(&0, z, j)"),
						arg.Term("profile_probe(S, conv_sector(k, I₁, I₂, j), &0, λξ:(num → real). t * Dp(ξ), z)"),
						arg.Term("O(t, z, j)"))))
			}))
		filter := arg.TermAs[Set[Set[D]]]("S.filter")
		legalProbes := arg.Have(
			"The current, radial and initial probes are legal together on a large set",
			"{z:D | "+
				"    probe_on(window_field(S, z), "+
				"        window_valuation(S, z), "+
				"        window_group(S, z), "+
				"        conv_sector(k, I₁, I₂, j), "+
				"        O(t, z, j)) ∧ "+
				"    probe_on(window_field(S, z), "+
				"        window_valuation(S, z), "+
				"        window_group(S, z), "+
				"        conv_sector(k, I₁, I₂, j), "+
				"        profile_probe(S, conv_sector(k, I₁, I₂, j), &0, λξ:(num → real). t * Dp(ξ), z)) ∧ "+
				"    probe_on(window_field(S, z), "+
				"        window_valuation(S, z), "+
				"        window_group(S, z), "+
				"        conv_sector(k, I₁, I₂, j), "+
				"        O(&0, z, j))} ∈ "+
				"S.filter",
			By(
				ultra,
				current,
				radialProbe,
				initial,
				ultrafilter.UltraLargeOfThree.At(
					filter,
					arg.TermAs[Set[D]](
						"{z:D | "+
							"    probe_on(window_field(S, z), "+
							"        window_valuation(S, z), "+
							"        window_group(S, z), "+
							"        conv_sector(k, I₁, I₂, j), "+
							"        O(t, z, j))}"),
					arg.TermAs[Set[D]](
						"{z:D | "+
							"    probe_on(window_field(S, z), "+
							"        window_valuation(S, z), "+
							"        window_group(S, z), "+
							"        conv_sector(k, I₁, I₂, j), "+
							"        profile_probe(S, conv_sector(k, I₁, I₂, j), &0, λξ:(num → real). t * Dp(ξ), z))}"),
					arg.TermAs[Set[D]](
						"{z:D | "+
							"    probe_on(window_field(S, z), "+
							"        window_valuation(S, z), "+
							"        window_group(S, z), "+
							"        conv_sector(k, I₁, I₂, j), "+
							"        O(&0, z, j))}"),
					arg.TermAs[Set[D]](
						"{z:D | "+
							"    probe_on(window_field(S, z), "+
							"        window_valuation(S, z), "+
							"        window_group(S, z), "+
							"        conv_sector(k, I₁, I₂, j), "+
							"        O(t, z, j)) ∧ "+
							"    probe_on(window_field(S, z), "+
							"        window_valuation(S, z), "+
							"        window_group(S, z), "+
							"        conv_sector(k, I₁, I₂, j), "+
							"        profile_probe(S, conv_sector(k, I₁, I₂, j), &0, λξ:(num → real). t * Dp(ξ), z)) ∧ "+
							"    probe_on(window_field(S, z), "+
							"        window_valuation(S, z), "+
							"        window_group(S, z), "+
							"        conv_sector(k, I₁, I₂, j), "+
							"        O(&0, z, j))}"))))
		triangle := arg.Have(
			"The triangle bound holds on a large set",
			"{z:D | "+
				"    probe_defect(window_field(S, z), window_price(S, z), O(t, z, j), O(&0, z, j)) ≤ "+
				"    probe_defect(window_field(S, z), "+
				"        window_price(S, z), "+
				"        profile_probe(S, conv_sector(k, I₁, I₂, j), &0, λξ:(num → real). t * Dp(ξ), z), "+
				"        O(&0, z, j)) + "+
				"    probe_defect(window_field(S, z), "+
				"        window_price(S, z), "+
				"        O(t, z, j), "+
				"        profile_probe(S, conv_sector(k, I₁, I₂, j), &0, λξ:(num → real). t * Dp(ξ), z))} ∈ "+
				"S.filter",
			By(
				ultra,
				prices,
				legalProbes,
				pointwise,
				ultrafilter.UltraLargeOfTwo.At(
					filter,
					arg.TermAs[Set[D]](
						"{z:D | tensor_functional(window_field(S, z), window_valuation(S, z), window_price(S, z))}"),
					arg.TermAs[Set[D]](
						"{z:D | "+
							"    probe_on(window_field(S, z), "+
							"        window_valuation(S, z), "+
							"        window_group(S, z), "+
							"        conv_sector(k, I₁, I₂, j), "+
							"        O(t, z, j)) ∧ "+
							"    probe_on(window_field(S, z), "+
							"        window_valuation(S, z), "+
							"        window_group(S, z), "+
							"        conv_sector(k, I₁, I₂, j), "+
							"        profile_probe(S, conv_sector(k, I₁, I₂, j), &0, λξ:(num → real). t * Dp(ξ), z)) ∧ "+
							"    probe_on(window_field(S, z), "+
							"        window_valuation(S, z), "+
							"        window_group(S, z), "+
							"        conv_sector(k, I₁, I₂, j), "+
							"        O(&0, z, j))}"),
					arg.TermAs[Set[D]](
						"{z:D | "+
							"    probe_defect(window_field(S, z), window_price(S, z), O(t, z, j), O(&0, z, j)) ≤ "+
							"    probe_defect(window_field(S, z), "+
							"        window_price(S, z), "+
							"        profile_probe(S, conv_sector(k, I₁, I₂, j), &0, λξ:(num → real). t * Dp(ξ), z), "+
							"        O(&0, z, j)) + "+
							"    probe_defect(window_field(S, z), "+
							"        window_price(S, z), "+
							"        O(t, z, j), "+
							"        profile_probe(S, conv_sector(k, I₁, I₂, j), &0, λξ:(num → real). t * Dp(ξ), z))}"))))
		estimate := arg.Have(
			"Allocate the tolerance equally between the two limiting defects",
			Statement{
				Binders:    "∀e:real.",
				Hypotheses: []string{"&0 < e"},
				Conclusion: "{z:D | " +
					"    probe_defect(window_field(S, z), window_price(S, z), O(t, z, j), O(&0, z, j)) < " +
					"    t * " +
					"    (capacity_integral(conv_sector(k, I₁, I₂, j), Dp) + " +
					"        capacity_integral(conv_sector(k, I₁, I₂, j), B(j))) + " +
					"    e} ∈ " +
					"S.filter",
			},
			Derive(func(arg *Argument) {
				arg.Fix("e")
				error := arg.Assume()
				radialBound := arg.Have(
					"Use half the tolerance for the radial part",
					"{z:D | "+
						"    |probe_defect(window_field(S, z), "+
						"            window_price(S, z), "+
						"            profile_probe(S, conv_sector(k, I₁, I₂, j), &0, λξ:(num → real). t * Dp(ξ), z), "+
						"            O(&0, z, j)) - "+
						"        t * capacity_integral(conv_sector(k, I₁, I₂, j), Dp)| < "+
						"    e / &2} ∈ "+
						"S.filter",
					ByArith(
						stripDefect,
						radialDefect,
						error,
						At(
							probe_limit.UltraEqualDef,
							arg.Term("S.filter"),
							arg.Term(
								"λz:D. "+
									"    probe_defect(window_field(S, z), "+
									"        window_price(S, z), "+
									"        profile_probe(S, conv_sector(k, I₁, I₂, j), &0, λξ:(num → real). t * Dp(ξ), z), "+
									"        O(&0, z, j))"),
							arg.Term("λz:D. t * capacity_integral(conv_sector(k, I₁, I₂, j), Dp)"))))
				stripBound := arg.Have(
					"Use the other half for the boundary term",
					"{z:D | "+
						"    |probe_defect(window_field(S, z), "+
						"            window_price(S, z), "+
						"            O(t, z, j), "+
						"            profile_probe(S, conv_sector(k, I₁, I₂, j), &0, λξ:(num → real). t * Dp(ξ), z)) - "+
						"        t * capacity_integral(conv_sector(k, I₁, I₂, j), B(j))| < "+
						"    e / &2} ∈ "+
						"S.filter",
					ByArith(
						stripDefect,
						radialDefect,
						error,
						At(
							probe_limit.UltraEqualDef,
							arg.Term("S.filter"),
							arg.Term(
								"λz:D. "+
									"    probe_defect(window_field(S, z), "+
									"        window_price(S, z), "+
									"        O(t, z, j), "+
									"        profile_probe(S, conv_sector(k, I₁, I₂, j), &0, λξ:(num → real). t * Dp(ξ), z))"),
							arg.Term("λz:D. t * capacity_integral(conv_sector(k, I₁, I₂, j), B(j))"))))
				add := arg.Have(
					"Combine the triangle bound with both errors",
					Statement{
						Binders: "∀z:D.",
						Hypotheses: []string{
							"probe_defect(window_field(S, z), window_price(S, z), O(t, z, j), O(&0, z, j)) ≤ " +
								"probe_defect(window_field(S, z), " +
								"    window_price(S, z), " +
								"    profile_probe(S, conv_sector(k, I₁, I₂, j), &0, λξ:(num → real). t * Dp(ξ), z), " +
								"    O(&0, z, j)) + " +
								"probe_defect(window_field(S, z), " +
								"    window_price(S, z), " +
								"    O(t, z, j), " +
								"    profile_probe(S, conv_sector(k, I₁, I₂, j), &0, λξ:(num → real). t * Dp(ξ), z))",
							"|probe_defect(window_field(S, z), " +
								"        window_price(S, z), " +
								"        profile_probe(S, conv_sector(k, I₁, I₂, j), &0, λξ:(num → real). t * Dp(ξ), z), " +
								"        O(&0, z, j)) - " +
								"    t * capacity_integral(conv_sector(k, I₁, I₂, j), Dp)| < " +
								"e / &2",
							"|probe_defect(window_field(S, z), " +
								"        window_price(S, z), " +
								"        O(t, z, j), " +
								"        profile_probe(S, conv_sector(k, I₁, I₂, j), &0, λξ:(num → real). t * Dp(ξ), z)) - " +
								"    t * capacity_integral(conv_sector(k, I₁, I₂, j), B(j))| < " +
								"e / &2",
						},
						Conclusion: "probe_defect(window_field(S, z), window_price(S, z), O(t, z, j), O(&0, z, j)) < " +
							"t * " +
							"(capacity_integral(conv_sector(k, I₁, I₂, j), Dp) + " +
							"    capacity_integral(conv_sector(k, I₁, I₂, j), B(j))) + " +
							"e",
					},
					ByArith())
				arg.Do(By(
					ultra,
					triangle,
					radialBound,
					stripBound,
					add,
					ultrafilter.UltraLargeOfThree.At(
						filter,
						arg.TermAs[Set[D]](
							"{z:D | "+
								"    probe_defect(window_field(S, z), window_price(S, z), O(t, z, j), O(&0, z, j)) ≤ "+
								"    probe_defect(window_field(S, z), "+
								"        window_price(S, z), "+
								"        profile_probe(S, conv_sector(k, I₁, I₂, j), &0, λξ:(num → real). t * Dp(ξ), z), "+
								"        O(&0, z, j)) + "+
								"    probe_defect(window_field(S, z), "+
								"        window_price(S, z), "+
								"        O(t, z, j), "+
								"        profile_probe(S, conv_sector(k, I₁, I₂, j), &0, λξ:(num → real). t * Dp(ξ), z))}"),
						arg.TermAs[Set[D]](
							"{z:D | "+
								"    |probe_defect(window_field(S, z), "+
								"            window_price(S, z), "+
								"            profile_probe(S, conv_sector(k, I₁, I₂, j), &0, λξ:(num → real). t * Dp(ξ), z), "+
								"            O(&0, z, j)) - "+
								"        t * capacity_integral(conv_sector(k, I₁, I₂, j), Dp)| < "+
								"    e / &2}"),
						arg.TermAs[Set[D]](
							"{z:D | "+
								"    |probe_defect(window_field(S, z), "+
								"            window_price(S, z), "+
								"            O(t, z, j), "+
								"            profile_probe(S, conv_sector(k, I₁, I₂, j), &0, λξ:(num → real). t * Dp(ξ), z)) - "+
								"        t * capacity_integral(conv_sector(k, I₁, I₂, j), B(j))| < "+
								"    e / &2}"),
						arg.TermAs[Set[D]](
							"{z:D | "+
								"    probe_defect(window_field(S, z), window_price(S, z), O(t, z, j), O(&0, z, j)) < "+
								"    t * "+
								"    (capacity_integral(conv_sector(k, I₁, I₂, j), Dp) + "+
								"        capacity_integral(conv_sector(k, I₁, I₂, j), B(j))) + "+
								"    e}"))))
			}))
		arg.Show(
			"Charge the input defect to the scaled input capacity",
			By(
				estimate,
				At(
					probe_limit.UltraBelowDef,
					arg.Term("S.filter"),
					arg.Term("λz:D. probe_defect(window_field(S, z), window_price(S, z), O(t, z, j), O(&0, z, j))"),
					arg.Term(
						"λz:D. "+
							"    t * "+
							"    (capacity_integral(conv_sector(k, I₁, I₂, j), Dp) + "+
							"        capacity_integral(conv_sector(k, I₁, I₂, j), B(j)))"))))
	}),
})}
