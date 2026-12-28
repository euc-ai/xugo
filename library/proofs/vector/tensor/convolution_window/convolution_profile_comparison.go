package convolution_window

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_div_mod"
	"github.com/euc-ai/xugo/library/proofs/real/real_order_field"
	"github.com/euc-ai/xugo/library/proofs/real/real_sup_inf"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/topology/ultrafilter"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/momentum_profile"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/plane_sector"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/probe_lattice"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/probe_limit"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_window"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/window_supply"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_space"
	"github.com/euc-ai/xugo/library/registry"
)

// ProfileComparison — the output queries of a convolution window
// cost no more in the limit than the rectangle readings on the hull plus any
// prescribed error, once the grid is fine enough and the scale index large
// enough. The input charge is subtracted along the ray of profiles, where the
// cross products supply the residual outputs and bound the excess uniformly;
// the sampled ramps give the chord inequality at one, so the excess cannot
// rise above its initial value; the grid queries pay for the radial input
// charge, and the two boundary strips cost at most the allowed error.
var ProfileComparison = profileComparisonThm{family.Add(registry.ProofEntry{
	Name: "ProfileComparison",
	Key:  "prop_31d93feda36d1871",
	Reading: "The two sectors are nondegenerate, separated and of one width, and J is a " +
		"hull sector between them; the height h and the inner radius l are positive, the " +
		"outer radius u exceeds l, each block has an input, and e is the allowed error. The " +
		"tolerance δ bounds the step of a grid; a grid whose lines run through the range " +
		"from l to u then fixes a threshold B, and at every scale index b from B on, with S " +
		"the local limit system at the scale κ / b and U, W the multipliers of its levels at " +
		"the scores of the grid, the output queries on the input list cost at most the 2k − " +
		"1 rectangle readings on the fresh context plus e, in the limit along the filter of S.",
	Build: family.Sections(Statement{
		Binders: "∀H:(site_tensor(complex, num → real) → real). " +
			"∀p:num. " +
			"∀κ:real. " +
			"∀I₁ I₂ J:prod(real, real). " +
			"∀h l u:real. " +
			"∀k:num. " +
			"∀e:real.",
		Hypotheses: []string{
			"two_sectors(I₁, I₂)",
			"hull_sector(I₁, I₂, J)",
			"&0 < h",
			"&0 < l",
			"l < u",
			"0 < k",
			"&0 < e",
		},
		Conclusion: "∃δ:real. " +
			"    &0 < δ ∧ " +
			"    (∀g ρ:real. ∀m s:num. " +
			"        conv_grid(h, g, ρ, m, s) ∧ conv_range(l, u, δ, m, s, ρ, h, g) ⇒ " +
			"        ∃B:num. ∀b:num. ∀S:window_system(D). ∀U W:(num → D → rational_function(complex)). " +
			"            0 < b ∧ " +
			"            B ≤ b ∧ " +
			"            local_limit_system(H, p, κ / &b, S) ∧ " +
			"            window_levels(S, U, W, conv_scores(g, ρ, m), b, h, m, ρ, s) ⇒ " +
			"            ultra_below(S.filter, " +
			"                λz:D. " +
			"                    probe_list_cost(window_field(S, z), " +
			"                        window_price(S, z), " +
			"                        conv_inputs(S, z, U, I₁, I₂, k, s, g), " +
			"                        λr:num. conv_query(S, z, W, I₁, I₂, s, g, r), " +
			"                        λr:num. λy:(num → num). conv_coeff(S.ring(z), k, div(r, s), y), " +
			"                        conv_output_count(k, s)), " +
			"                λz:D. " +
			"                    probe_list_cost(window_field(S, z), " +
			"                        window_price(S, z), " +
			"                        conv_fresh(S, z, k, I₁, I₂), " +
			"                        λr:num. " +
			"                            profile_probe(S, " +
			"                                conv_hull(I₁, I₂), " +
			"                                &0, " +
			"                                conv_rectangle(b, h, J, l, u), " +
			"                                z), " +
			"                        λr:num. λy:(num → num). conv_coeff(S.ring(z), k, r, y), " +
			"                        2 * k - 1) + " +
			"                    e))",
	}, func(ctx *Script, headline string) *GoalStackNode {
		pairEnergy := ctx.Lemma(Statement{
			Binders: "∀I₁ I₂ J:prod(real, real). " +
				"∀h l u η d g ρ:real. " +
				"∀m s k b:num. " +
				"∀σ:(num → real). " +
				"∀Dp Q V P:((num → real) → real). " +
				"∀B:(num → (num → real) → real). " +
				"∀G:(real → num → (num → real) → real). " +
				"∀pv:((num → real) → real). " +
				"∀t:real. " +
				"∀i j:num. " +
				"∀ξ:(num → num → real).",
			Hypotheses: []string{
				"0 < b",
				"two_sectors(I₁, I₂)",
				"hull_sector(I₁, I₂, J)",
				"&0 < h",
				"&4 * d ≤ l",
				"d * (fst(I₂) - fst(I₁)) ≤ η * l",
				"conv_grid(h, g, ρ, m, s)",
				"conv_range(l, u, d, m, s, ρ, h, g)",
				"σ = conv_scores(g, ρ, m)",
				"Dp = conv_density_profile(b, conv_envelope(g, s, σ))",
				"Q = conv_output_envelope(b, g, s, m, ρ, h, σ)",
				"V = conv_rectangle(b, h, J, l, u)",
				"P = conv_residual(Q, V)",
				"B = conv_strip(k, I₁, I₂, b, h, l, u, η)",
				"G = conv_ramp(k, Dp, B, V, P)",
				"pv = λξ:(num → real). t * P(ξ)",
				"&1 ≤ t",
				"i < k",
				"j < k",
				"∀r:num. r < 2 ⇒ ξ(r) ∈ momentum_cone(COND(r = 0, I₁, I₂))",
			},
			Conclusion: "profile_energy(pv, λn:num. Σ_{r<2} ξ(r, n)) ≤ " +
				"Σ_{r<2} profile_energy(G(t, COND(r = 0, i, k + j)), ξ(r))",
		}, func(
			arg *Argument,
			I1, I2, J *Expr[Prod[Real, Real]],
			h, l, u, η, d, g, ρ *Expr[Real],
			m, s, k, b *Expr[Nat],
			σ *Arrow[Nat, Real],
			Dp, Q, V, P *Arrow[Fun[Nat, Real], Real],
			B *Arrow[Nat, Fun[Fun[Nat, Real], Real]],
			G *Arrow[Real, Fun[Nat, Fun[Fun[Nat, Real], Real]]],
			pv *Arrow[Fun[Nat, Real], Real],
			t *Expr[Real],
			i, j *Expr[Nat],
			ξ *Arrow[Nat, Fun[Nat, Real]],
			scale, sectorsOf, hull, height, trim, offsetBound, grid, rng, scores, density, output, rect, excess, stripDef, ramp, scaled, large, first, second, inCones Fact,
		) {
			arg.Do(Simp(Fwd(real_sum.SumBelowTwo)))
			sectorParts := arg.Conjuncts(
				arg.Unfolded(sectorsOf, TwoSectorsDef),
				"The first sector has positive width",
				"The second sector lies above the first",
				"The two sectors have the same width")
			leftWidth, separation, equalWidths := sectorParts[0], sectorParts[1], sectorParts[2]
			sums := arg.Conjuncts(
				arg.Unfolded(hull, HullSectorDef),
				"The hull sector lies within the hull of the two sectors",
				"A momentum of each input cone adds to a momentum of the cone of J")[1]
			gridParts := arg.Conjuncts(
				arg.Unfolded(grid, ConvGridDef),
				"The spacing exceeds twice the height",
				"The step is positive",
				"There is a first index",
				"There is an active line")
			jump, spacing, lines := gridParts[0], gridParts[1], gridParts[3]
			rangeParts := arg.Conjuncts(
				arg.Unfolded(rng, ConvRangeDef),
				"The step is below the mesh",
				"The first line clears the inner radius",
				"The last line clears the outer radius",
				"The jumps of the lines absorb the radial error")
			mesh, inner, outer, radial := rangeParts[0], rangeParts[1], rangeParts[2], rangeParts[3]
			intercept := arg.Unfolded(scores, ConvScoresDef)
			envelope := arg.Let("E", arg.Term("conv_envelope(g, s, σ)"))
			envelopeLaw := arg.Unfolded(envelope, ConvEnvelopeDef)
			depth := arg.Unfolded(density, ConvDensityProfileDef)
			outputDepth := arg.Unfolded(output, ConvOutputEnvelopeDef)
			window := arg.Unfolded(rect, ConvRectangleDef)
			residual := arg.Unfolded(excess, ConvResidualDef)
			strip := arg.Unfolded(arg.Unfolded(stripDef, ConvStripDef), ConvSectorDef)
			profilesAt := arg.Unfolded(ramp, ConvRampDef)
			left := arg.Let("v", arg.Term("λn:num. &b * ξ(0, n)"))
			right := arg.Let("w", arg.Term("λn:num. &b * ξ(1, n)"))
			cones := arg.Have(
				"Rescale both momenta without changing their sectors",
				"v ∈ momentum_cone(I₁) ∧ w ∈ momentum_cone(I₂)",
				Derive(func(arg *Argument) {
					original := arg.Have(
						"Recover the two cone conditions",
						"ξ(0) ∈ momentum_cone(I₁) ∧ ξ(1) ∈ momentum_cone(I₂)",
						ByArith(At(inCones, arg.Term("0")), At(inCones, arg.Term("1"))))
					bounds := arg.Have(
						"Read the plane and slope inequalities",
						"ξ(0) ∈ vec_plane ∧ "+
							"ξ(1) ∈ vec_plane ∧ "+
							"&0 ≤ ξ(0, 1) ∧ "+
							"fst(I₁) * ξ(0, 1) ≤ ξ(0, 0) ∧ "+
							"ξ(0, 0) ≤ snd(I₁) * ξ(0, 1) ∧ "+
							"&0 ≤ ξ(1, 1) ∧ "+
							"fst(I₂) * ξ(1, 1) ≤ ξ(1, 0) ∧ "+
							"ξ(1, 0) ≤ snd(I₂) * ξ(1, 1)",
						BySets(original, tensor_window.MomentumConeDef))
					vanish := arg.Have(
						"Rescaling preserves the zero coordinates above the plane",
						"∀n:num. 2 ≤ n ⇒ v(n) = &0 ∧ w(n) = &0",
						Derive(func(arg *Argument) {
							arg.Fix("n")
							beyond := arg.Assume()
							zero := arg.Have(
								"Both original coordinates vanish",
								"ξ(0, n) = &0 ∧ ξ(1, n) = &0",
								BySets(bounds, beyond, At(vec_space.VecDef, arg.Term("&0"), arg.Term("2"), arg.Term("ξ(1)"))))
							arg.Show(
								"Multiply the two zeros by the scale",
								ByArith(zero, left, right))
						}))
					slopes := arg.Have(
						"Multiply each slope inequality by the positive scale",
						"&0 ≤ v(1) ∧ "+
							"fst(I₁) * v(1) ≤ v(0) ∧ "+
							"v(0) ≤ snd(I₁) * v(1) ∧ "+
							"&0 ≤ w(1) ∧ "+
							"fst(I₂) * w(1) ≤ w(0) ∧ "+
							"w(0) ≤ snd(I₂) * w(1)",
						Derive(func(arg *Argument) {
							positiveScale := arg.Have(
								"The scale index is positive",
								"&0 < &b",
								ByArith(scale))
							arg.Show(
								"Preserve the order on both sides of each interval",
								ByArith(bounds, left, right, positiveScale))
						}))
					plane := arg.Have(
						"The rescaled vectors still lie in the plane",
						"v ∈ vec_plane ∧ w ∈ vec_plane",
						BySets(
							vanish,
							At(vec_space.VecDef, arg.Term("&0"), arg.Term("2"), arg.Term("v")),
							At(vec_space.VecDef, arg.Term("&0"), arg.Term("2"), arg.Term("w"))))
					arg.Show(
						"Combine the plane conditions and the slope bounds",
						BySets(plane, slopes, tensor_window.MomentumConeDef))
				}))
			finite := arg.Have(
				"The input envelope is taken over a finite nonempty set",
				"finite({r:num | r < s + 1}) ∧ {r:num | r < s + 1} ≠ ∅",
				Derive(func(arg *Argument) {
					count := arg.Have(
						"Include the guard line",
						"0 < s + 1",
						ByArith())
					arg.Show(
						"Take the initial segment up to the guard",
						BySets(count, At(num_segment.FiniteBelowStrict, arg.Term("s + 1"))))
				}))
			majorant := arg.Have(
				"The nonnegative envelope dominates each affine line",
				"∀x:real. &0 ≤ x ⇒ &0 ≤ E(x) ∧ (∀r:num. r < s + 1 ⇒ &(r + 1) * g * x - σ(r) ≤ E(x))",
				Derive(func(arg *Argument) {
					arg.Fix("r₁")
					arg.Assume()
					supremum := arg.Have(
						"Bound a line by the maximum of the finite family",
						Statement{
							Binders:    "∀r:num.",
							Hypotheses: []string{"r < s + 1"},
							Conclusion: "&(r + 1) * g * r₁ - σ(r) ≤ " +
								"sup(image(λr:num. &(r + 1) * g * r₁ - σ(r), {r:num | r < s + 1}))",
						},
						BySets(
							finite,
							At(
								real_sup_inf.FiniteImageExtrema,
								arg.Term("{r:num | r < s + 1}"),
								arg.Term("λr:num. &(r + 1) * g * r₁ - σ(r)"))))
					arg.Show(
						"Taking the maximum with zero preserves the bound",
						ByArith(
							supremum,
							envelopeLaw,
							At(
								real_sup_inf.MaxUpperBound,
								arg.Term("&0"),
								arg.Term("sup(image(λr:num. &(r + 1) * g * r₁ - σ(r), {r:num | r < s + 1}))"))))
				}))
			line := arg.Have(
				"Control each active output line inside and outside the rectangle",
				Statement{
					Binders:    "∀q:num.",
					Hypotheses: []string{"q < s"},
					Conclusion: "&(q + 1) * g * (v(1) + w(1)) - σ(q) + h * (&(m + q) * ρ) ≤ " +
						"E(v(1) + w(1)) + h * (v(1) + w(1)) ∧ " +
						"(¬((λn:num. v(n) + w(n)) ∈ momentum_cone(J) ∧ l < v(1) + w(1) ∧ v(1) + w(1) < u) ⇒ " +
						"    &(q + 1) * g * (v(1) + w(1)) - σ(q) + h * (&(m + q) * ρ) ≤ " +
						"    E(&2 * v(1)) / &2 + " +
						"    COND(l < &4 * v(1) ∧ v(1) < u ∧ v ∉ momentum_cone((fst(I₁) + η, snd(I₁) - η)), " +
						"        &4 * h * v(1), " +
						"        &0) + " +
						"    E(&2 * w(1)) / &2 + " +
						"    COND(l < &4 * w(1) ∧ w(1) < u ∧ w ∉ momentum_cone((fst(I₂) + η, snd(I₂) - η)), " +
						"        &4 * h * w(1), " +
						"        &0))",
				},
				Derive(func(arg *Argument) {
					arg.Fix("q")
					active := arg.Assume()
					ordered := arg.Have(
						"The first lower endpoint precedes both upper ranges",
						"fst(I₁) ≤ snd(I₁) ∧ fst(I₁) ≤ fst(I₂)",
						ByArith(leftWidth, separation, equalWidths))
					margin := arg.Have(
						"The active breakpoints stay away from both radial endpoints",
						"&4 * ρ ≤ l ∧ "+
							"ρ * (fst(I₂) - fst(I₁)) ≤ η * l ∧ "+
							"l + ρ ≤ &(m + q) * ρ ∧ "+
							"&(m + q) * ρ ≤ &(m + (q + 1)) * ρ ∧ "+
							"&(m + (q + 1)) * ρ ≤ &(m + q) * ρ + ρ ∧ "+
							"&(m + (q + 1)) * ρ + ρ ≤ u",
						ByArith(leftWidth, separation, trim, offsetBound, mesh, inner, outer, spacing, active))
					neighbors := arg.Have(
						"The envelope also dominates the two adjacent slopes",
						Statement{
							Binders:    "∀x:real.",
							Hypotheses: []string{"&0 ≤ x"},
							Conclusion: "&(q + 1) * g * x - σ(q) ≤ E(x) ∧ " +
								"&(q + 1) * g * x - σ(q) + g * (&(m + q) * ρ - x) ≤ E(x) ∧ " +
								"&(q + 1) * g * x - σ(q) + g * (x - &(m + (q + 1)) * ρ) ≤ E(x)",
						},
						Derive(func(arg *Argument) {
							arg.Fix("r₁")
							positive := arg.Assume()
							steps := arg.Have(
								"Both increments are positive",
								"&0 < g ∧ &0 < ρ",
								ByArith(jump, spacing, height))
							arg.Show(
								"Use the neighboring lines and the guard",
								By(
									steps,
									active,
									positive,
									intercept,
									At(majorant, arg.Term("r₁")),
									At(
										real_order_field.AffineFanActiveLine,
										arg.Term("m"),
										arg.Term("s"),
										arg.Term("q"),
										arg.Term("g"),
										arg.Term("ρ"),
										arg.Term("r₁"))))
						}))
					arg.Show(
						"Apply the line energy estimate with the angular margin",
						By(
							equalWidths,
							sums,
							height,
							spacing,
							radial,
							ordered,
							cones,
							margin,
							neighbors,
							At(
								tensor_window.MomentumConeLineEnergy,
								I1,
								I2,
								J,
								arg.Term("η"),
								arg.Term("ρ"),
								h,
								l,
								u,
								arg.Term("&(m + q) * ρ"),
								arg.Term("&(m + (q + 1)) * ρ"),
								arg.Term("&(q + 1) * g"),
								arg.Term("σ(q)"),
								arg.Term("g"),
								arg.Term("E"),
								arg.Term("v"),
								arg.Term("w"))))
				}))
			sum := arg.Let("dv", arg.Term("λn:num. ξ(0, n) + ξ(1, n)"))
			budget := arg.Let(
				"Hc",
				arg.Term(
					"E(&2 * v(1)) / &2 + "+
						"COND(l < &4 * v(1) ∧ v(1) < u ∧ v ∉ momentum_cone((fst(I₁) + η, snd(I₁) - η)), "+
						"    &4 * h * v(1), "+
						"    &0) + "+
						"E(&2 * w(1)) / &2 + "+
						"COND(l < &4 * w(1) ∧ w(1) < u ∧ w ∉ momentum_cone((fst(I₂) + η, snd(I₂) - η)), "+
						"    &4 * h * w(1), "+
						"    &0)"))
			radii := arg.Have(
				"Both radii are nonnegative",
				"&0 ≤ v(1) ∧ &0 ≤ w(1)",
				BySets(cones, tensor_window.MomentumConeDef))
			parameters := arg.Have(
				"The height and all scaling parameters are positive",
				"&0 < h ∧ &0 < g ∧ &0 < ρ ∧ 0 < s ∧ &0 < &b",
				ByArith(jump, spacing, lines, height, scale))
			attained := arg.Have(
				"A single line attains the positive envelope",
				"∀z:real. ∃r:num. r < s + 1 ∧ E(z) = max(&0, &(r + 1) * g * z - σ(r))",
				Derive(func(arg *Argument) {
					arg.Fix("z")
					_, best := arg.Obtain(
						"Choose a maximizing line from the finite family",
						"∃r:num. "+
							"    r < s + 1 ∧ "+
							"    &(r + 1) * g * z - σ(r) = sup(image(λr:num. &(r + 1) * g * z - σ(r), {r:num | r < s + 1}))",
						BySets(
							finite,
							At(
								real_sup_inf.FiniteImageExtrema,
								arg.Term("{r:num | r < s + 1}"),
								arg.Term("λr:num. &(r + 1) * g * z - σ(r)"))))
					arg.Take(arg.Term("r"))
					arg.Show(
						"Take its maximum with zero",
						ByArith(best, envelopeLaw))
				}))
			origin := arg.Have(
				"The envelope vanishes at zero",
				"E(&0) = &0",
				Derive(func(arg *Argument) {
					_, best := arg.Obtain(
						"Choose a maximizing line at zero",
						"∃r:num. r < s + 1 ∧ E(&0) = max(&0, &(r + 1) * g * &0 - σ(r))",
						By(At(attained, arg.Term("&0"))))
					interceptSign := arg.Have(
						"Its intercept cost is nonnegative",
						"&0 ≤ σ(r)",
						ByArith(intercept, parameters))
					arg.Show(
						"No line contributes a positive value at zero",
						ByArith(best, interceptSign))
				}))
			inputEnergy := arg.Have(
				"Express the sum of the input energies in scaled coordinates",
				"&b * "+
					"(profile_energy(G(t, COND(0 = 0, i, k + j)), ξ(0)) + "+
					"    profile_energy(G(t, COND(1 = 0, i, k + j)), ξ(1))) = "+
					"t * Hc",
				Derive(func(arg *Argument) {
					slots := arg.Have(
						"The selected coordinates belong to opposite input blocks",
						"i < 2 * k ∧ k + j < 2 * k ∧ ¬(k + j < k)",
						ByArith(first, second))
					radial := arg.Have(
						"Undo the radial normalization on both factors",
						"v(1) * Dp(ξ(0)) = E(&2 * v(1)) / &2 ∧ w(1) * Dp(ξ(1)) = E(&2 * w(1)) / &2",
						Derive(func(arg *Argument) {
							cancel := arg.Have(
								"The envelope identity extends to zero radius",
								"∀r:real. &0 ≤ r ⇒ r * (E(&2 * r) / (&2 * r)) = E(&2 * r) / &2",
								Derive(func(arg *Argument) {
									arg.Fix("r")
									nonnegative := arg.Assume()
									arg.Cases(arg.Term("r = &0"))
									arg.When(
										"Use the vanishing at zero",
										func(arg *Argument, zero Fact) { arg.Do(ByArith(zero, origin)) })
									arg.Otherwise(
										"Cancel the positive radius",
										func(arg *Argument, nonzero Fact) { arg.Do(ByArith(nonnegative, nonzero)) })
								}))
							arg.Show(
								"Apply the normalization identity to both radii",
								ByArith(left, right, depth, radii, At(cancel, arg.Term("v(1)")), At(cancel, arg.Term("w(1)"))))
						}))
					boundary := arg.Have(
						"Identify both angular boundary payments",
						"v(1) * B(i, ξ(0)) = "+
							"COND(l < &4 * v(1) ∧ v(1) < u ∧ v ∉ momentum_cone((fst(I₁) + η, snd(I₁) - η)), "+
							"    &4 * h * v(1), "+
							"    &0) ∧ "+
							"w(1) * B(k + j, ξ(1)) = "+
							"COND(l < &4 * w(1) ∧ w(1) < u ∧ w ∉ momentum_cone((fst(I₂) + η, snd(I₂) - η)), &4 * h * w(1), &0)",
						ByArith(strip, left, right, first, second, slots))
					inputValues := arg.Have(
						"Read the two input branches of the profile family",
						"G(t, COND(0 = 0, i, k + j), ξ(0)) = t * (Dp(ξ(0)) + B(i, ξ(0))) ∧ "+
							"G(t, COND(1 = 0, i, k + j), ξ(1)) = t * (Dp(ξ(1)) + B(k + j, ξ(1)))",
						ByArith(profilesAt, slots))
					arg.Show(
						"Multiply the two profiles by their radii",
						ByArith(budget, left, right, inputValues, radial, boundary, tensor_window.ProfileEnergyDef))
				}))
			outputEnergy := arg.Have(
				"The summed momentum has radius equal to the sum of the radii",
				"&b * profile_energy(pv, dv) = t * (v(1) + w(1)) * P(dv)",
				ByArith(sum, scaled, left, right, tensor_window.ProfileEnergyDef))
			estimate := arg.Have(
				"Subtracting the window leaves at most the input budget",
				"(v(1) + w(1)) * P(dv) ≤ Hc",
				Derive(func(arg *Argument) {
					nonnegative := arg.Have(
						"The boundary payments are nonnegative",
						"&0 ≤ "+
							"COND(l < &4 * v(1) ∧ v(1) < u ∧ v ∉ momentum_cone((fst(I₁) + η, snd(I₁) - η)), "+
							"    &4 * h * v(1), "+
							"    &0) ∧ "+
							"&0 ≤ "+
							"COND(l < &4 * w(1) ∧ w(1) < u ∧ w ∉ momentum_cone((fst(I₂) + η, snd(I₂) - η)), &4 * h * w(1), &0)",
						ByArith(radii, parameters))
					baseline := arg.Have(
						"Dropping them gives a lower bound for the budget",
						"&0 ≤ E(&2 * v(1)) / &2 + E(&2 * w(1)) / &2 ∧ E(&2 * v(1)) / &2 + E(&2 * w(1)) / &2 ≤ Hc",
						ByArith(
							radii,
							nonnegative,
							budget,
							At(majorant, arg.Term("&2 * v(1)")),
							At(majorant, arg.Term("&2 * w(1)"))))
					midpoint := arg.Have(
						"A maximizing affine line at the midpoint proves the convexity bound",
						"E(v(1) + w(1)) ≤ E(&2 * v(1)) / &2 + E(&2 * w(1)) / &2",
						Derive(func(arg *Argument) {
							_, best := arg.Obtain(
								"Take an active line at the sum of the radii",
								"∃r:num. r < s + 1 ∧ E(v(1) + w(1)) = max(&0, &(r + 1) * g * (v(1) + w(1)) - σ(r))",
								By(At(attained, arg.Term("v(1) + w(1)"))))
							ends := arg.Have(
								"Bound that line at twice each radius",
								"&(r + 1) * g * (&2 * v(1)) - σ(r) ≤ E(&2 * v(1)) ∧ "+
									"&(r + 1) * g * (&2 * w(1)) - σ(r) ≤ E(&2 * w(1))",
								ByArith(At(majorant, arg.Term("&2 * v(1)")), At(majorant, arg.Term("&2 * w(1)")), radii, best))
							arg.Show(
								"Average the endpoint bounds and use nonnegativity",
								ByArith(best, ends, baseline))
						}))
					addition := arg.Have(
						"Scaling commutes with adding the momenta",
						"(λn:num. &b * dv(n)) = λn:num. v(n) + w(n)",
						ByArith(sum, left, right))
					radius := arg.Have(
						"Read this identity in the radial coordinate",
						"&b * dv(1) = v(1) + w(1)",
						ByArith(sum, left, right))
					reading := arg.Have(
						"Read the rectangle on the rescaled sum",
						"V(dv) = COND((λn:num. v(n) + w(n)) ∈ momentum_cone(J) ∧ l < v(1) + w(1) ∧ v(1) + w(1) < u, h, &0)",
						window.Rw(),
						addition.Rw(),
						Simp(Fwd(tensor_window.WindowRectangleDef)),
						BySets())
					covered := arg.Have(
						"Each active line is covered by the input budget and the rectangle",
						Statement{
							Binders:    "∀q:num.",
							Hypotheses: []string{"q < s"},
							Conclusion: "&(q + 1) * g * (v(1) + w(1)) - σ(q) + h * (&(m + q) * ρ) ≤ Hc + (v(1) + w(1)) * V(dv)",
						},
						Derive(func(arg *Argument) {
							arg.Fix("q")
							active := arg.Assume()
							arg.Cases(arg.Term("(λn:num. v(n) + w(n)) ∈ momentum_cone(J) ∧ l < v(1) + w(1) ∧ v(1) + w(1) < u"))
							arg.When(
								"Inside the rectangle its height pays for the line increment",
								func(arg *Argument, inside Fact) {
									arg.Do(ByArith(At(line, arg.Term("q")), active, midpoint, reading, inside, baseline))
								})
							arg.Otherwise(
								"Outside the rectangle use the angular boundary payment",
								func(arg *Argument, outside Fact) {
									windowSign := arg.Have(
										"The height read from the rectangle is nonnegative",
										"&0 ≤ V(dv)",
										ByArith(reading, parameters))
									arg.Show(
										"Retain this nonnegative term in the bound",
										ByArith(outside, At(line, arg.Term("q")), active, windowSign, radii))
								})
						}))
					_, best := arg.Obtain(
						"Choose a maximizing line for the output depth",
						"∃q:num. "+
							"    q < s ∧ "+
							"    Q(dv) = max(&0, &(q + 1) * g * (v(1) + w(1)) - σ(q) + h * (&(m + q) * ρ)) / (v(1) + w(1))",
						Derive(func(arg *Argument) {
							outputLines := arg.Have(
								"There is at least one active output line",
								"finite({r:num | r < s}) ∧ {r:num | r < s} ≠ ∅",
								BySets(parameters, At(num_segment.FiniteBelowStrict, arg.Term("s"))))
							_, maximum := arg.Obtain(
								"Maximize over these finitely many lines",
								"∃q:num. "+
									"    q < s ∧ "+
									"    &(q + 1) * g * (v(1) + w(1)) - σ(q) + h * (&(m + q) * ρ) = "+
									"    sup(image(λq:num. &(q + 1) * g * (v(1) + w(1)) - σ(q) + h * (&(m + q) * ρ), {r:num | r < s}))",
								BySets(
									outputLines,
									At(
										real_sup_inf.FiniteImageExtrema,
										arg.Term("{r:num | r < s}"),
										arg.Term("λq:num. &(q + 1) * g * (v(1) + w(1)) - σ(q) + h * (&(m + q) * ρ)"))))
							arg.Take(arg.Term("q"))
							arg.Show(
								"Include the nonnegative part and divide by the radius",
								ByArith(maximum, outputDepth, radius))
						}))
					multiplied := arg.Have(
						"Bound the output energy at every positive radius",
						"&0 < v(1) + w(1) ⇒ (v(1) + w(1)) * Q(dv) ≤ Hc + (v(1) + w(1)) * V(dv)",
						ByArith(best, At(covered, arg.Term("q")), reading, radii, parameters, baseline))
					arg.Show(
						"Take the positive part after subtracting the window",
						ByArith(residual, radii, baseline, multiplied))
				}))
			arg.Show(
				"Cancel the common scale in the energy comparison",
				ByArith(parameters, large, outputEnergy, inputEnergy, estimate))
		})
		defectBound := ctx.Lemma(Statement{
			Binders: "∀M:(real → D → real). " +
				"∀t:real. " +
				"∀Jc:(D → real). " +
				"∀k:num. " +
				"∀S:window_system(D). " +
				"∀O:(real → D → num → cone_probe(rational_function(complex))). " +
				"∀Jv:(D → num → cone_probe(rational_function(complex))). " +
				"∀K:(D → cone_context(rational_function(complex))). " +
				"∀f:(D → num → (num → num) → num). " +
				"∀I:(num → prod(real, real)).",
			Hypotheses: []string{
				"ultra_window(S)",
				"Jc = " +
					"λz:D. " +
					"    probe_list_cost(window_field(S, z), " +
					"        window_price(S, z), " +
					"        K(z), " +
					"        Jv(z), " +
					"        f(z), " +
					"        2 * k + (2 * k - 1))",
				"M = " +
					"λt:real. λz:D. " +
					"    probe_list_cost(window_field(S, z), " +
					"        window_price(S, z), " +
					"        K(z), " +
					"        O(t, z), " +
					"        f(z), " +
					"        2 * k + (2 * k - 1))",
				"probe_limit_context(S.filter, window_field(S), window_valuation(S), K) ∧ " +
					"{z:D | " +
					"    ∀j:num. " +
					"        j < 2 * k + (2 * k - 1) ⇒ " +
					"        probe_on(window_field(S, z), " +
					"            window_valuation(S, z), " +
					"            window_group(S, z), " +
					"            I(j), " +
					"            O(&0, z, j)) ∧ " +
					"        probe_argument(K(z), window_group(S, z), I(j), f(z, j))} ∈ " +
					"S.filter ∧ " +
					"{z:D | " +
					"    ∀j:num. " +
					"        j < 2 * k ⇒ " +
					"        probe_on(window_field(S, z), " +
					"            window_valuation(S, z), " +
					"            window_group(S, z), " +
					"            I(j), " +
					"            O(&0, z, j)) ∧ " +
					"        probe_argument(K(z), window_group(S, z), I(j), f(z, j))} ∈ " +
					"S.filter ∧ " +
					"{z:D | " +
					"    ∀j:num. " +
					"        j < 2 * k + (2 * k - 1) ⇒ " +
					"        probe_on(window_field(S, z), " +
					"            window_valuation(S, z), " +
					"            window_group(S, z), " +
					"            I(j), " +
					"            O(t, z, j)) ∧ " +
					"        probe_argument(K(z), window_group(S, z), I(j), f(z, j))} ∈ " +
					"S.filter ∧ " +
					"{z:D | " +
					"    ∀j:num. " +
					"        j < 2 * k ⇒ " +
					"        probe_on(window_field(S, z), " +
					"            window_valuation(S, z), " +
					"            window_group(S, z), " +
					"            I(j), " +
					"            O(t, z, j)) ∧ " +
					"        probe_argument(K(z), window_group(S, z), I(j), f(z, j))} ∈ " +
					"S.filter ∧ " +
					"{z:D | " +
					"    ∀j:num. " +
					"        j < 2 * k + (2 * k - 1) ⇒ " +
					"        probe_on(window_field(S, z), " +
					"            window_valuation(S, z), " +
					"            window_group(S, z), " +
					"            I(j), " +
					"            Jv(z, j)) ∧ " +
					"        probe_argument(K(z), window_group(S, z), I(j), f(z, j))} ∈ " +
					"S.filter",
			},
			Conclusion: "{z:D | " +
				"    M(t, z) ≤ " +
				"    Jc(z) + " +
				"    Σ_{j<2 * k + (2 * k - 1)} probe_defect(window_field(S, z), window_price(S, z), O(t, z, j), Jv(z, j))} ∈ " +
				"S.filter",
		}, func(
			arg *Argument,
			M *Arrow[Real, Fun[D, Real]],
			t *Expr[Real],
			Jc *Arrow[D, Real],
			k *Expr[Nat],
			S *Expr[WindowSystem[D]],
			O *Arrow[Real, Fun[D, Fun[Nat, ConeProbe[blockScalar]]]],
			Jv *Arrow[D, Fun[Nat, ConeProbe[blockScalar]]],
			K *Arrow[D, ConeContext[blockScalar]],
			f *Arrow[D, Fun[Nat, Fun[Fun[Nat, Nat], Nat]]],
			I *Arrow[Nat, Prod[Real, Real]],
			window, reducedPrice, fullPrice, lists Fact,
		) {
			ultraParts := arg.Conjuncts(
				arg.Unfolded(window, UltraWindowDef),
				"The filter is an ultrafilter",
				"The window system is a probe limit system")
			ultra, system := ultraParts[0], ultraParts[1]
			listsParts := arg.Conjuncts(
				lists,
				"The fresh context is admissible",
				"The initial list can be read",
				"The current inputs can be read",
				"The current list can be read",
				"The initial inputs can be read",
				"The reduced list can be read")
			valid := arg.Have(
				"Read the functional and context on a common large set",
				"{z:D | tensor_functional(window_field(S, z), window_valuation(S, z), window_price(S, z))} ∈ "+
					"S.filter ∧ "+
					"{z:D | cone_context_on(window_field(S, z), window_valuation(S, z), K(z))} ∈ S.filter",
				By(
					system,
					listsParts[0],
					At(
						probe_limit.ProbeLimitSystemDef,
						arg.Term("S.filter"),
						arg.Term("window_field(S)"),
						arg.Term("window_valuation(S)"),
						arg.Term("window_price(S)")),
					At(
						probe_limit.ProbeLimitContextDef,
						arg.Term("S.filter"),
						arg.Term("window_field(S)"),
						arg.Term("window_valuation(S)"),
						K)))
			replacement := arg.Have(
				"Replace the residual list by the full list at a fixed index",
				Statement{
					Binders: "∀z:D.",
					Hypotheses: []string{
						"tensor_functional(window_field(S, z), window_valuation(S, z), window_price(S, z))",
						"cone_context_on(window_field(S, z), window_valuation(S, z), K(z))",
						"∀j:num. " +
							"    j < 2 * k + (2 * k - 1) ⇒ " +
							"    probe_on(window_field(S, z), window_valuation(S, z), window_group(S, z), I(j), Jv(z, j)) ∧ " +
							"    probe_argument(K(z), window_group(S, z), I(j), f(z, j))",
						"∀j:num. " +
							"    j < 2 * k + (2 * k - 1) ⇒ " +
							"    probe_on(window_field(S, z), " +
							"        window_valuation(S, z), " +
							"        window_group(S, z), " +
							"        I(j), " +
							"        O(t, z, j)) ∧ " +
							"    probe_argument(K(z), window_group(S, z), I(j), f(z, j))",
					},
					Conclusion: "M(t, z) ≤ " +
						"Jc(z) + " +
						"Σ_{j<2 * k + (2 * k - 1)} probe_defect(window_field(S, z), window_price(S, z), O(t, z, j), Jv(z, j))",
				},
				Derive(func(arg *Argument) {
					arg.Fix("z")
					systems := arg.Assume()
					arg.Do(By(
						systems,
						reducedPrice,
						fullPrice,
						At(
							probe_lattice.ProbeListReplaceBound,
							arg.Term("window_field(S, z)"),
							arg.Term("window_valuation(S, z)"),
							arg.Term("window_price(S, z)"),
							arg.Term("K(z)"),
							arg.Term("Jv(z)"),
							arg.Term("O(t, z)"),
							arg.Term("f(z)"),
							arg.Term("λj:num. window_group(S, z)"),
							I,
							arg.Term("2 * k + (2 * k - 1)"))))
				}))
			readable := arg.Have(
				"The price is a functional and the context a cone context on one large set",
				"{z:D | "+
					"    tensor_functional(window_field(S, z), window_valuation(S, z), window_price(S, z)) ∧ "+
					"    cone_context_on(window_field(S, z), window_valuation(S, z), K(z))} ∈ "+
					"S.filter",
				By(
					ultra,
					valid,
					ultrafilter.UltraLargeOfTwo.At(
						arg.TermAs[Set[Set[D]]]("S.filter"),
						arg.TermAs[Set[D]](
							"{z:D | tensor_functional(window_field(S, z), window_valuation(S, z), window_price(S, z))}"),
						arg.TermAs[Set[D]]("{z:D | cone_context_on(window_field(S, z), window_valuation(S, z), K(z))}"),
						arg.TermAs[Set[D]](
							"{z:D | "+
								"    tensor_functional(window_field(S, z), window_valuation(S, z), window_price(S, z)) ∧ "+
								"    cone_context_on(window_field(S, z), window_valuation(S, z), K(z))}"))))
			arg.Show(
				"The reduced cost plus the sum of defects bounds the full cost on a large set",
				By(
					ultra,
					readable,
					listsParts[5],
					listsParts[3],
					replacement,
					ultrafilter.UltraLargeOfThree.At(
						arg.TermAs[Set[Set[D]]]("S.filter"),
						arg.TermAs[Set[D]](
							"{z:D | "+
								"    tensor_functional(window_field(S, z), window_valuation(S, z), window_price(S, z)) ∧ "+
								"    cone_context_on(window_field(S, z), window_valuation(S, z), K(z))}"),
						arg.TermAs[Set[D]](
							"{z:D | "+
								"    ∀j:num. "+
								"        j < 2 * k + (2 * k - 1) ⇒ "+
								"        probe_on(window_field(S, z), "+
								"            window_valuation(S, z), "+
								"            window_group(S, z), "+
								"            I(j), "+
								"            Jv(z, j)) ∧ "+
								"        probe_argument(K(z), window_group(S, z), I(j), f(z, j))}"),
						arg.TermAs[Set[D]](
							"{z:D | "+
								"    ∀j:num. "+
								"        j < 2 * k + (2 * k - 1) ⇒ "+
								"        probe_on(window_field(S, z), "+
								"            window_valuation(S, z), "+
								"            window_group(S, z), "+
								"            I(j), "+
								"            O(t, z, j)) ∧ "+
								"        probe_argument(K(z), window_group(S, z), I(j), f(z, j))}"),
						arg.TermAs[Set[D]](
							"{z:D | "+
								"    M(t, z) ≤ "+
								"    Jc(z) + "+
								"    Σ_{j<2 * k + (2 * k - 1)} probe_defect(window_field(S, z), window_price(S, z), O(t, z, j), Jv(z, j))}"))))
		})
		inputDefectBound := ctx.Lemma(Statement{
			Binders: "∀Mi:(real → D → real). " +
				"∀t:real. " +
				"∀k:num. " +
				"∀S:window_system(D). " +
				"∀O:(real → D → num → cone_probe(rational_function(complex))). " +
				"∀K:(D → cone_context(rational_function(complex))). " +
				"∀f:(D → num → (num → num) → num). " +
				"∀Jv:(D → num → cone_probe(rational_function(complex))). " +
				"∀I:(num → prod(real, real)).",
			Hypotheses: []string{
				"ultra_window(S)",
				"Mi = " +
					"λα:real. λz:D. " +
					"    probe_list_cost(window_field(S, z), window_price(S, z), K(z), O(α, z), f(z), 2 * k)",
				"probe_limit_context(S.filter, window_field(S), window_valuation(S), K) ∧ " +
					"{z:D | " +
					"    ∀j:num. " +
					"        j < 2 * k + (2 * k - 1) ⇒ " +
					"        probe_on(window_field(S, z), " +
					"            window_valuation(S, z), " +
					"            window_group(S, z), " +
					"            I(j), " +
					"            O(&0, z, j)) ∧ " +
					"        probe_argument(K(z), window_group(S, z), I(j), f(z, j))} ∈ " +
					"S.filter ∧ " +
					"{z:D | " +
					"    ∀j:num. " +
					"        j < 2 * k ⇒ " +
					"        probe_on(window_field(S, z), " +
					"            window_valuation(S, z), " +
					"            window_group(S, z), " +
					"            I(j), " +
					"            O(&0, z, j)) ∧ " +
					"        probe_argument(K(z), window_group(S, z), I(j), f(z, j))} ∈ " +
					"S.filter ∧ " +
					"{z:D | " +
					"    ∀j:num. " +
					"        j < 2 * k + (2 * k - 1) ⇒ " +
					"        probe_on(window_field(S, z), " +
					"            window_valuation(S, z), " +
					"            window_group(S, z), " +
					"            I(j), " +
					"            O(t, z, j)) ∧ " +
					"        probe_argument(K(z), window_group(S, z), I(j), f(z, j))} ∈ " +
					"S.filter ∧ " +
					"{z:D | " +
					"    ∀j:num. " +
					"        j < 2 * k ⇒ " +
					"        probe_on(window_field(S, z), " +
					"            window_valuation(S, z), " +
					"            window_group(S, z), " +
					"            I(j), " +
					"            O(t, z, j)) ∧ " +
					"        probe_argument(K(z), window_group(S, z), I(j), f(z, j))} ∈ " +
					"S.filter ∧ " +
					"{z:D | " +
					"    ∀j:num. " +
					"        j < 2 * k + (2 * k - 1) ⇒ " +
					"        probe_on(window_field(S, z), " +
					"            window_valuation(S, z), " +
					"            window_group(S, z), " +
					"            I(j), " +
					"            Jv(z, j)) ∧ " +
					"        probe_argument(K(z), window_group(S, z), I(j), f(z, j))} ∈ " +
					"S.filter",
			},
			Conclusion: "{z:D | " +
				"    Mi(t, z) ≤ " +
				"    Mi(&0, z) + " +
				"    Σ_{j<2 * k} probe_defect(window_field(S, z), window_price(S, z), O(t, z, j), O(&0, z, j))} ∈ " +
				"S.filter",
		}, func(
			arg *Argument,
			Mi *Arrow[Real, Fun[D, Real]],
			t *Expr[Real],
			k *Expr[Nat],
			S *Expr[WindowSystem[D]],
			O *Arrow[Real, Fun[D, Fun[Nat, ConeProbe[blockScalar]]]],
			K *Arrow[D, ConeContext[blockScalar]],
			f *Arrow[D, Fun[Nat, Fun[Fun[Nat, Nat], Nat]]],
			Jv *Arrow[D, Fun[Nat, ConeProbe[blockScalar]]],
			I *Arrow[Nat, Prod[Real, Real]],
			window, inputPrice, lists Fact,
		) {
			ultraParts := arg.Conjuncts(
				arg.Unfolded(window, UltraWindowDef),
				"The filter is an ultrafilter",
				"The window system is a probe limit system")
			ultra, system := ultraParts[0], ultraParts[1]
			listsParts := arg.Conjuncts(
				lists,
				"The fresh context is admissible",
				"The initial list can be read",
				"The current inputs can be read",
				"The current list can be read",
				"The initial inputs can be read",
				"The reduced list can be read")
			valid := arg.Have(
				"Use one set of local functionals and fresh contexts",
				"{z:D | tensor_functional(window_field(S, z), window_valuation(S, z), window_price(S, z))} ∈ "+
					"S.filter ∧ "+
					"{z:D | cone_context_on(window_field(S, z), window_valuation(S, z), K(z))} ∈ S.filter",
				By(
					system,
					listsParts[0],
					At(
						probe_limit.ProbeLimitSystemDef,
						arg.Term("S.filter"),
						arg.Term("window_field(S)"),
						arg.Term("window_valuation(S)"),
						arg.Term("window_price(S)")),
					At(
						probe_limit.ProbeLimitContextDef,
						arg.Term("S.filter"),
						arg.Term("window_field(S)"),
						arg.Term("window_valuation(S)"),
						K)))
			replacement := arg.Have(
				"Change only the input readings and add their defects",
				Statement{
					Binders: "∀z:D.",
					Hypotheses: []string{
						"tensor_functional(window_field(S, z), window_valuation(S, z), window_price(S, z))",
						"cone_context_on(window_field(S, z), window_valuation(S, z), K(z))",
						"∀j:num. " +
							"    j < 2 * k ⇒ " +
							"    probe_on(window_field(S, z), " +
							"        window_valuation(S, z), " +
							"        window_group(S, z), " +
							"        I(j), " +
							"        O(&0, z, j)) ∧ " +
							"    probe_argument(K(z), window_group(S, z), I(j), f(z, j))",
						"∀j:num. " +
							"    j < 2 * k ⇒ " +
							"    probe_on(window_field(S, z), " +
							"        window_valuation(S, z), " +
							"        window_group(S, z), " +
							"        I(j), " +
							"        O(t, z, j)) ∧ " +
							"    probe_argument(K(z), window_group(S, z), I(j), f(z, j))",
					},
					Conclusion: "Mi(t, z) ≤ " +
						"Mi(&0, z) + " +
						"Σ_{j<2 * k} probe_defect(window_field(S, z), window_price(S, z), O(t, z, j), O(&0, z, j))",
				},
				Derive(func(arg *Argument) {
					arg.Fix("z")
					systems := arg.Assume()
					arg.Do(By(
						systems,
						inputPrice,
						At(
							probe_lattice.ProbeListReplaceBound,
							arg.Term("window_field(S, z)"),
							arg.Term("window_valuation(S, z)"),
							arg.Term("window_price(S, z)"),
							arg.Term("K(z)"),
							arg.Term("O(&0, z)"),
							arg.Term("O(t, z)"),
							arg.Term("f(z)"),
							arg.Term("λj:num. window_group(S, z)"),
							I,
							arg.Term("2 * k"))))
				}))
			readable := arg.Have(
				"The price is a functional and the context a cone context on one large set",
				"{z:D | "+
					"    tensor_functional(window_field(S, z), window_valuation(S, z), window_price(S, z)) ∧ "+
					"    cone_context_on(window_field(S, z), window_valuation(S, z), K(z))} ∈ "+
					"S.filter",
				By(
					ultra,
					valid,
					ultrafilter.UltraLargeOfTwo.At(
						arg.TermAs[Set[Set[D]]]("S.filter"),
						arg.TermAs[Set[D]](
							"{z:D | tensor_functional(window_field(S, z), window_valuation(S, z), window_price(S, z))}"),
						arg.TermAs[Set[D]]("{z:D | cone_context_on(window_field(S, z), window_valuation(S, z), K(z))}"),
						arg.TermAs[Set[D]](
							"{z:D | "+
								"    tensor_functional(window_field(S, z), window_valuation(S, z), window_price(S, z)) ∧ "+
								"    cone_context_on(window_field(S, z), window_valuation(S, z), K(z))}"))))
			arg.Show(
				"The initial input cost and the defects bound the current input cost on a large set",
				By(
					ultra,
					readable,
					listsParts[4],
					listsParts[2],
					replacement,
					ultrafilter.UltraLargeOfThree.At(
						arg.TermAs[Set[Set[D]]]("S.filter"),
						arg.TermAs[Set[D]](
							"{z:D | "+
								"    tensor_functional(window_field(S, z), window_valuation(S, z), window_price(S, z)) ∧ "+
								"    cone_context_on(window_field(S, z), window_valuation(S, z), K(z))}"),
						arg.TermAs[Set[D]](
							"{z:D | "+
								"    ∀j:num. "+
								"        j < 2 * k ⇒ "+
								"        probe_on(window_field(S, z), "+
								"            window_valuation(S, z), "+
								"            window_group(S, z), "+
								"            I(j), "+
								"            O(&0, z, j)) ∧ "+
								"        probe_argument(K(z), window_group(S, z), I(j), f(z, j))}"),
						arg.TermAs[Set[D]](
							"{z:D | "+
								"    ∀j:num. "+
								"        j < 2 * k ⇒ "+
								"        probe_on(window_field(S, z), "+
								"            window_valuation(S, z), "+
								"            window_group(S, z), "+
								"            I(j), "+
								"            O(t, z, j)) ∧ "+
								"        probe_argument(K(z), window_group(S, z), I(j), f(z, j))}"),
						arg.TermAs[Set[D]](
							"{z:D | "+
								"    Mi(t, z) ≤ "+
								"    Mi(&0, z) + "+
								"    Σ_{j<2 * k} probe_defect(window_field(S, z), window_price(S, z), O(t, z, j), O(&0, z, j))}"))))
		})
		return ctx.Theorem(headline, func(
			arg *Argument,
			H *Arrow[SiteTensor[Complex, Fun[Nat, Real]], Real],
			p *Expr[Nat],
			κ *Expr[Real],
			I1, I2, J *Expr[Prod[Real, Real]],
			h, l, u *Expr[Real],
			k *Expr[Nat],
			e *Expr[Real],
			sectorsOf, hull, height, start, radii, count, tolerance Fact,
		) {
			sectorParts := arg.Conjuncts(
				arg.Unfolded(sectorsOf, TwoSectorsDef),
				"The first sector has positive width",
				"The second sector lies above the first",
				"The two sectors have the same width")
			leftWidth, separation, equalWidths := sectorParts[0], sectorParts[1], sectorParts[2]
			within := arg.Conjuncts(
				arg.Unfolded(hull, HullSectorDef),
				"The hull sector lies within the hull of the two sectors",
				"A momentum of each input cone adds to a momentum of the cone of J")[0]
			_, _, _, control := arg.Obtain3(
				"Make both boundary strips cheap before choosing the grid",
				"∃η d:real. ∃N:num. "+
					"    &0 < η ∧ "+
					"    &2 * η < snd(I₁) - fst(I₁) ∧ "+
					"    &0 < d ∧ "+
					"    &4 * d ≤ l ∧ "+
					"    d * (fst(I₂) - fst(I₁)) ≤ η * l ∧ "+
					"    (∀r:num. "+
					"        0 < r ∧ N ≤ r ⇒ "+
					"        Σ_{i<2 * k} capacity_integral(conv_sector(k, I₁, I₂, i), conv_strip(k, I₁, I₂, r, h, l, u, η, i)) ≤ "+
					"        e)",
				By(sectorsOf, height, start, radii, tolerance, count, At(StripCapacity, I1, I2, h, l, u, e, k)))
			controlParts := arg.Conjuncts(
				control,
				"The strip width is positive",
				"Two strips fit inside the first sector",
				"The spacing tolerance is positive",
				"Four tolerances fit below the inner radius",
				"The tolerance keeps the angular displacement within the strip",
				"Beyond the threshold the strips cost at most the allowed error")
			positiveTolerance, trim, offsetBound, strips :=
				controlParts[2], controlParts[3], controlParts[4], controlParts[5]
			arg.Take(arg.Term("d"))
			arg.Do(SplitConj(
				Case(
					"Use a positive spacing tolerance",
					By(positiveTolerance)),
				Case(
					"Fix a grid and compare costs at all sufficiently large scales",
					Derive(func(arg *Argument) {
						arg.Fix("g")
						arg.Fix("ρ")
						arg.Fix("m")
						arg.Fix("s")
						gridData := arg.Conjuncts(
							arg.Assume(),
							"The grid is admissible",
							"The lines of the grid run through the range")
						grid, rng := gridData[0], gridData[1]
						arg.Take(arg.Term("N"))
						arg.Fix("b")
						arg.Fix("S")
						arg.Fix("U")
						arg.Fix("W")
						localData := arg.Conjuncts(
							arg.Assume(),
							"The scale index is positive",
							"It lies beyond the threshold",
							"S is the local limit system at this scale",
							"U and W are the multipliers of the levels")
						scale, threshold, local, levels := localData[0], localData[1], localData[2], localData[3]
						ultra := arg.Have(
							"Read local costs along the window ultrafilter",
							"ultra_on(S.filter)",
							By(
								local,
								At(tensor_window.LocalLimitSystemDef, H, p, arg.Term("κ / &b"), arg.Term("S")),
								At(tensor_window.WindowSystemOnDef, H, p, arg.Term("S"))))
						system := arg.Have(
							"Use the limit system of probes underlying the window",
							"probe_limit_system(S.filter, window_field(S), window_valuation(S), window_price(S))",
							By(
								local,
								At(tensor_window.LocalLimitSystemDef, H, p, arg.Term("κ / &b"), arg.Term("S")),
								At(tensor_window.WindowSystemLimit, H, p, arg.Term("S"))))
						ultraWindow := arg.Have(
							"The window system is an ultra window system",
							"ultra_window(S)",
							By(ultra, system, At(UltraWindowDef, arg.Term("S"))))
						joint := arg.Let(
							"X",
							arg.Term(
								"λz:D. "+
									"    probe_list_cost(window_field(S, z), "+
									"        window_price(S, z), "+
									"        conv_fresh(S, z, k, I₁, I₂), "+
									"        λr:num. "+
									"            COND(r < conv_query_count(k, s), "+
									"                window_query(S, "+
									"                    conv_sector(k, I₁, I₂, div(r, s + 1)), "+
									"                    U(rem(r, s + 1)), "+
									"                    depth_site(&0), "+
									"                    conv_depth(g, rem(r, s + 1)), "+
									"                    z), "+
									"                conv_query(S, z, W, I₁, I₂, s, g, r - conv_query_count(k, s))), "+
									"        λr:num. "+
									"            COND(r < conv_query_count(k, s), "+
									"                λy:(num → num). y(div(r, s + 1)), "+
									"                λy:(num → num). "+
									"                    conv_coeff(S.ring(z), k, div(r - conv_query_count(k, s), s), y)), "+
									"        conv_query_count(k, s) + conv_output_count(k, s))"))
						inputs := arg.Let(
							"T",
							arg.Term(
								"λz:D. "+
									"    probe_list_cost(window_field(S, z), "+
									"        window_price(S, z), "+
									"        conv_fresh(S, z, k, I₁, I₂), "+
									"        λr:num. "+
									"            window_query(S, "+
									"                conv_sector(k, I₁, I₂, div(r, s + 1)), "+
									"                U(rem(r, s + 1)), "+
									"                depth_site(&0), "+
									"                conv_depth(g, rem(r, s + 1)), "+
									"                z), "+
									"        λr:num. λy:(num → num). y(div(r, s + 1)), "+
									"        conv_query_count(k, s))"))
						remaining := arg.Let(
							"Y",
							arg.Term(
								"λz:D. "+
									"    probe_list_cost(window_field(S, z), "+
									"        window_price(S, z), "+
									"        conv_inputs(S, z, U, I₁, I₂, k, s, g), "+
									"        λr:num. conv_query(S, z, W, I₁, I₂, s, g, r), "+
									"        λr:num. λy:(num → num). conv_coeff(S.ring(z), k, div(r, s), y), "+
									"        conv_output_count(k, s))"))
						rectangle := arg.Let(
							"R",
							arg.Term(
								"λz:D. "+
									"    probe_list_cost(window_field(S, z), "+
									"        window_price(S, z), "+
									"        conv_fresh(S, z, k, I₁, I₂), "+
									"        λr:num. profile_probe(S, conv_hull(I₁, I₂), &0, conv_rectangle(b, h, J, l, u), z), "+
									"        λr:num. λy:(num → num). conv_coeff(S.ring(z), k, r, y), "+
									"        2 * k - 1)"))
						chain := arg.Have(
							"Split the joint query cost into the input cost and the remaining cost",
							"∀z:D. X(z) = T(z) + Y(z)",
							Derive(func(arg *Argument) {
								arg.Fix("z")
								arg.Show(
									"The queries on the convolution coefficients follow the input queries",
									By(
										joint,
										inputs,
										remaining,
										At(ConvFreshDef, arg.Term("S"), arg.Term("z"), k, I1, I2),
										At(
											JointQueryCost,
											arg.Term("S"),
											arg.Term("z"),
											arg.Term("U"),
											arg.Term("W"),
											I1,
											I2,
											k,
											arg.Term("s"),
											arg.Term("g"))))
							}))
						intercept := arg.Let("σ", arg.Term("conv_scores(g, ρ, m)"))
						depth := arg.Let("Dp", arg.Term("conv_density_profile(b, conv_envelope(g, s, σ))"))
						outputDepth := arg.Let("Q", arg.Term("conv_output_envelope(b, g, s, m, ρ, h, σ)"))
						window := arg.Let("V", arg.Term("conv_rectangle(b, h, J, l, u)"))
						residual := arg.Let("P", arg.Term("conv_residual(Q, V)"))
						mass := arg.Let("A", arg.Term("Σ_{i<2 * k} capacity_integral(conv_sector(k, I₁, I₂, i), Dp)"))
						strip := arg.Let("B", arg.Term("conv_strip(k, I₁, I₂, b, h, l, u, η)"))
						loss := arg.Let("L", arg.Term("Σ_{i<2 * k} capacity_integral(conv_sector(k, I₁, I₂, i), B(i))"))
						allowance := arg.Let("C", arg.Term("&(2 * k - 1) * capacity_integral(conv_hull(I₁, I₂), V)"))
						fresh := arg.Let("K", arg.Term("λz:D. conv_fresh(S, z, k, I₁, I₂)"))
						convolution := arg.Let(
							"c", arg.Term("λz:D. λr:num. λy:(num → num). conv_coeff(S.ring(z), k, r, y)"))
						sectors := arg.Let("I", arg.Term("conv_slot_sector(k, I₁, I₂)"))
						arguments := arg.Let("f", arg.Term("λz:D. conv_readings(S, z, k)"))
						profilesAt := arg.Let("G", arg.Term("conv_ramp(k, Dp, B, V, P)"))
						probes := arg.Let("O", arg.Term("conv_profile_probe(S, I, G)"))
						price := arg.Let(
							"M",
							arg.Term(
								"λt:real. λz:D. "+
									"    probe_list_cost(window_field(S, z), "+
									"        window_price(S, z), "+
									"        K(z), "+
									"        O(t, z), "+
									"        f(z), "+
									"        2 * k + (2 * k - 1))"))
						excess := arg.Let("F", arg.Term("λt:real. λz:D. M(t, z) - t * (A + L)"))
						slotLaw := arg.Unfolded(arg.Unfolded(sectors, ConvSlotSectorDef), ConvSectorDef)
						readingsLaw := arg.Unfolded(arguments, ConvReadingsDef)
						probesLaw := arg.Unfolded(probes, ConvProfileProbeDef)
						thin := arg.Have(
							"The total boundary contribution stays within the allowed error",
							"L ≤ e",
							By(scale, threshold, strips, strip, loss))
						slotArguments := arg.Have(
							"The letters and the convolution coefficients are the legal arguments of the slots",
							"probe_limit_context(S.filter, window_field(S), window_valuation(S), K) ∧ "+
								"(∀j:num. "+
								"    j < 2 * k + (2 * k - 1) ⇒ "+
								"    probe_limit_argument(S.filter, K, window_group(S), λz:D. I(j), λz:D. f(z, j)))",
							By(
								ultraWindow,
								local,
								fresh,
								arguments,
								sectors,
								sectorsOf,
								At(
									JointArguments,
									arg.Term("S"),
									arg.Term("K"),
									k,
									arg.Term("I"),
									arg.Term("f"),
									I1,
									I2,
									arg.Term("b"),
									H,
									p,
									κ)))
						slotParts := arg.Conjuncts(
							slotArguments,
							"The fresh context is a limit context",
							"Each slot reads a limit argument")
						limitContext, slotArgs := slotParts[0], slotParts[1]
						familyOn := arg.Have(
							"Every slot of the ray carries an admissible nonnegative profile",
							Statement{
								Binders:    "∀j:num.",
								Hypotheses: []string{"j < 2 * k + (2 * k - 1)"},
								Conclusion: "fst(I(j)) < snd(I(j)) ∧ " +
									"(∀α:real. &0 ≤ α ⇒ momentum_profile(I(j), &0, G(α, j)) ∧ (∀ξ:(num → real). &0 ≤ G(α, j, ξ)))",
							},
							By(
								depth,
								residual,
								outputDepth,
								window,
								strip,
								sectors,
								intercept,
								profilesAt,
								scale,
								grid,
								sectorsOf,
								within,
								height,
								start,
								At(
									RayProfiles,
									k,
									arg.Term("I"),
									arg.Term("G"),
									I1,
									I2,
									arg.Term("V"),
									arg.Term("s"),
									arg.Term("g"),
									arg.Term("Dp"),
									arg.Term("b"),
									arg.Term("P"),
									arg.Term("Q"),
									arg.Term("σ"),
									h,
									arg.Term("m"),
									arg.Term("ρ"),
									J,
									l,
									u,
									arg.Term("B"),
									arg.Term("η"))))

						bounded := arg.Have(
							"After subtracting input capacity the excess cost is bounded on the whole ray",
							"∀t:real. &1 ≤ t ⇒ ultra_below(S.filter, F(t), λz:D. F(&0, z) + C)",
							Derive(func(arg *Argument) {
								arg.Fix("t")
								large := arg.Assume()
								attached := arg.Let(
									"Z", arg.Term("λz:D. probe_list_attach(window_field(S, z), K(z), O(t, z), f(z), 2 * k)"))
								coordinates := arg.Let(
									"x", arg.Term("λi:num. probe_limit_carry(K, λz:D. λj:num. j, λz:D. f(z, i))"))
								scaled := arg.Let("pv", arg.Term("λξ:(num → real). t * P(ξ)"))
								readings := arg.Have(
									"All inputs can be read simultaneously in the fresh context",
									"probe_limit_context(S.filter, window_field(S), window_valuation(S), K) ∧ "+
										"{z:D | "+
										"    ∀j:num. "+
										"        j < 2 * k ⇒ "+
										"        probe_on(window_field(S, z), "+
										"            window_valuation(S, z), "+
										"            window_group(S, z), "+
										"            I(j), "+
										"            O(t, z, j)) ∧ "+
										"        probe_argument(K(z), window_group(S, z), I(j), f(z, j))} ∈ "+
										"S.filter ∧ "+
										"(∀j:num. j < 2 * k ⇒ momentum_profile(I(j), &0, G(t, j)))",
									Derive(func(arg *Argument) {
										context := arg.Have(
											"The input coordinates are legal arguments",
											"probe_limit_context(S.filter, window_field(S), window_valuation(S), K) ∧ "+
												"(∀j:num. "+
												"    j < 2 * k ⇒ probe_limit_argument(S.filter, K, window_group(S), λz:D. I(j), λz:D. f(z, j)))",
											ByArith(slotArguments))
										valid := arg.Have(
											"The input profiles at the chosen point of the ray are admissible",
											"∀j:num. j < 2 * k ⇒ momentum_profile(I(j), &0, G(t, j))",
											ByArith(familyOn, large))
										legal := arg.Have(
											"Match each input profile to its coordinate",
											Statement{
												Binders:    "∀j:num.",
												Hypotheses: []string{"j < 2 * k"},
												Conclusion: "probe_limit_on(S.filter, " +
													"    window_field(S), " +
													"    window_valuation(S), " +
													"    window_group(S), " +
													"    λz:D. I(j), " +
													"    λz:D. O(t, z, j)) ∧ " +
													"probe_limit_argument(S.filter, K, window_group(S), λz:D. I(j), λz:D. f(z, j))",
											},
											Derive(func(arg *Argument) {
												arg.Fix("j")
												index := arg.Assume()
												ordered := arg.Have(
													"The chosen sector has positive width",
													"fst(I(j)) < snd(I(j))",
													ByArith(familyOn, index))
												probe := arg.Have(
													"A profile on this sector gives a window probe",
													"window_probe_on(S, I(j), profile_probe(S, I(j), &0, G(t, j)))",
													By(
														ordered,
														valid,
														index,
														local,
														At(
															momentum_profile.ProfileProbeOn,
															H,
															p,
															arg.Term("κ / &b"),
															arg.Term("S"),
															arg.Term("I(j)"),
															arg.Term("&0"),
															arg.Term("G(t, j)"))))
												evaluation := arg.Have(
													"Read the corresponding entry of the list",
													"window_probe_on(S, I(j), λz:D. O(t, z, j))",
													ByArith(probesLaw, probe))
												arg.Show(
													"Pair the probe with its argument",
													By(context, index, evaluation, tensor_window.WindowProbeOnDef))
											}))
										together := arg.Have(
											"Impose the finitely many input readings on one large set",
											"{z:D | "+
												"    tensor_functional(window_field(S, z), window_valuation(S, z), window_price(S, z)) ∧ "+
												"    cone_context_on(window_field(S, z), window_valuation(S, z), K(z)) ∧ "+
												"    (∀j:num. "+
												"        j < 2 * k ⇒ "+
												"        probe_on(window_field(S, z), "+
												"            window_valuation(S, z), "+
												"            window_group(S, z), "+
												"            I(j), "+
												"            O(t, z, j)) ∧ "+
												"        probe_argument(K(z), window_group(S, z), I(j), f(z, j)))} ∈ "+
												"S.filter",
											By(
												context,
												system,
												legal,
												At(
													probe_limit.ProbeLimitReadingsTogether,
													arg.Term("S.filter"),
													arg.Term("window_field(S)"),
													arg.Term("window_valuation(S)"),
													arg.Term("window_price(S)"),
													arg.Term("K"),
													arg.Term("O(t)"),
													arg.Term("f"),
													arg.Term("λz:D. λj:num. window_group(S, z)"),
													arg.Term("λz:D. λj:num. I(j)"),
													arg.Term("2 * k"))))
										arg.Show(
											"Use upward closure and keep the input profiles",
											By(
												ultra,
												context,
												valid,
												together,
												ultrafilter.UltraSuperset.At(
													arg.TermAs[Set[Set[D]]]("S.filter"),
													arg.TermAs[Set[D]](
														"{z:D | "+
															"    tensor_functional(window_field(S, z), window_valuation(S, z), window_price(S, z)) ∧ "+
															"    cone_context_on(window_field(S, z), window_valuation(S, z), K(z)) ∧ "+
															"    (∀j:num. "+
															"        j < 2 * k ⇒ "+
															"        probe_on(window_field(S, z), "+
															"            window_valuation(S, z), "+
															"            window_group(S, z), "+
															"            I(j), "+
															"            O(t, z, j)) ∧ "+
															"        probe_argument(K(z), window_group(S, z), I(j), f(z, j)))}"),
													arg.TermAs[Set[D]](
														"{z:D | "+
															"    ∀j:num. "+
															"        j < 2 * k ⇒ "+
															"        probe_on(window_field(S, z), "+
															"            window_valuation(S, z), "+
															"            window_group(S, z), "+
															"            I(j), "+
															"            O(t, z, j)) ∧ "+
															"        probe_argument(K(z), window_group(S, z), I(j), f(z, j))}"))))
									}))
								extension := arg.Have(
									"Attaching the input list supplies each of its entries",
									"probe_limit_extension(S.filter, window_field(S), window_valuation(S), K, Z, λz:D. λv:num. v) ∧ "+
										"(∀j:num. "+
										"    j < 2 * k ⇒ "+
										"    probe_limit_supplied(S.filter, "+
										"        window_field(S), "+
										"        window_valuation(S), "+
										"        window_price(S), "+
										"        λz:D. probe_list_attach(window_field(S, z), K(z), O(t, z), f(z), 2 * k), "+
										"        λz:D. O(t, z, j), "+
										"        probe_limit_carry(K, λz:D. λv:num. v, λz:D. f(z, j))))",
									By(
										system,
										readings,
										attached,
										At(
											probe_limit.ProbeLimitListSelfSupply,
											arg.Term("S.filter"),
											arg.Term("window_field(S)"),
											arg.Term("window_valuation(S)"),
											arg.Term("window_price(S)"),
											arg.Term("K"),
											arg.Term("O(t)"),
											arg.Term("f"),
											arg.Term("λz:D. λj:num. window_group(S, z)"),
											arg.Term("λz:D. λj:num. I(j)"),
											arg.Term("2 * k"))))
								contextOn := arg.Have(
									"The extended context is a window context",
									"window_context(S, Z)",
									By(
										ultra,
										extension,
										At(
											probe_limit.ProbeLimitExtensionTarget,
											arg.Term("S.filter"),
											arg.Term("window_field(S)"),
											arg.Term("window_valuation(S)"),
											arg.Term("K"),
											arg.Term("Z"),
											arg.Term("λz:D. λv:num. v")),
										At(tensor_window.WindowContextDef, arg.Term("S"), arg.Term("Z"))))
								outputProfile := arg.Have(
									"The scaled positive excess over the rectangle is a profile on the hull",
									"momentum_profile(conv_hull(I₁, I₂), &0, pv)",
									By(
										Normalized,
										residual,
										outputDepth,
										window,
										intercept,
										scaled,
										large,
										scale,
										grid,
										height,
										At(
											ResidualProfile,
											I1,
											I2,
											J,
											arg.Term("P"),
											arg.Term("Q"),
											arg.Term("V"),
											arg.Term("t"),
											arg.Term("b"),
											arg.Term("g"),
											arg.Term("s"),
											arg.Term("m"),
											arg.Term("ρ"),
											h,
											arg.Term("σ"),
											l,
											u)))
								products := arg.Have(
									"Each cross product supplies the residual probe",
									Statement{
										Binders:    "∀i j:num.",
										Hypotheses: []string{"i < k", "j < k"},
										Conclusion: "window_supplied(S, " +
											"    Z, " +
											"    profile_probe(S, conv_hull(I₁, I₂), &0, pv), " +
											"    λz:D. λy:(num → num). " +
											"        module_sum(S.ring(z).mul, " +
											"            S.ring(z).one, " +
											"            {r:num | r < 2}, " +
											"            λr:num. x(COND(r = 0, i, k + j), z, y)))",
									},
									Derive(func(arg *Argument) {
										arg.Fix("i")
										arg.Fix("j")
										indices := arg.Assume()
										selection := arg.Have(
											"Locate each of the two factors",
											Statement{
												Binders:    "∀r:num.",
												Hypotheses: []string{"r < 2"},
												Conclusion: "COND(r = 0, i, k + j) < 2 * k ∧ " +
													"I(COND(r = 0, i, k + j)) = COND(r = 0, I₁, I₂) ∧ " +
													"fst(COND(r = 0, I₁, I₂)) < snd(COND(r = 0, I₁, I₂)) ∧ " +
													"sector_within(COND(r = 0, I₁, I₂), conv_hull(I₁, I₂))",
											},
											Derive(func(arg *Argument) {
												arg.Fix("r")
												factor := arg.Assume()
												endpoints := arg.Have(
													"Both intervals are nonempty and ordered",
													"fst(I₁) < snd(I₁) ∧ snd(I₁) < fst(I₂) ∧ fst(I₂) < snd(I₂)",
													ByArith(leftWidth, separation, equalWidths))
												arg.Cases(arg.Term("r = 0"))
												arg.When(
													"Take the first block",
													func(arg *Argument, first Fact) {
														arg.Do(ByArith(
															indices,
															slotLaw,
															factor,
															endpoints,
															first,
															At(plane_sector.SectorWithinDef, arg.Term("COND(r = 0, I₁, I₂)"), arg.Term("conv_hull(I₁, I₂)")),
															At(ConvHullDef, I1, I2),
															At(pairs.Fst, arg.Term("fst(I₁)"), arg.Term("snd(I₂)")),
															At(pairs.Snd, arg.Term("fst(I₁)"), arg.Term("snd(I₂)"))))
													})
												arg.Otherwise(
													"Take the second block",
													func(arg *Argument, second Fact) {
														arg.Do(ByArith(
															indices,
															slotLaw,
															factor,
															endpoints,
															second,
															At(plane_sector.SectorWithinDef, arg.Term("COND(r = 0, I₁, I₂)"), arg.Term("conv_hull(I₁, I₂)")),
															At(ConvHullDef, I1, I2),
															At(pairs.Fst, arg.Term("fst(I₁)"), arg.Term("snd(I₂)")),
															At(pairs.Snd, arg.Term("fst(I₁)"), arg.Term("snd(I₂)"))))
													})
											}))
										factors := arg.Have(
											"Both factors are supplied in the extended context",
											Statement{
												Binders:    "∀r:num.",
												Hypotheses: []string{"r < 2"},
												Conclusion: "fst(COND(r = 0, I₁, I₂)) < snd(COND(r = 0, I₁, I₂)) ∧ " +
													"sector_within(COND(r = 0, I₁, I₂), conv_hull(I₁, I₂)) ∧ " +
													"window_value(S, Z, COND(r = 0, I₁, I₂), x(COND(r = 0, i, k + j))) ∧ " +
													"momentum_profile(COND(r = 0, I₁, I₂), &0, G(t, COND(r = 0, i, k + j))) ∧ " +
													"window_supplied(S, " +
													"    Z, " +
													"    profile_probe(S, COND(r = 0, I₁, I₂), &0, G(t, COND(r = 0, i, k + j))), " +
													"    x(COND(r = 0, i, k + j)))",
											},
											Derive(func(arg *Argument) {
												arg.Fix("r")
												factor := arg.Assume()
												located := arg.Have(
													"Identify the sector and slot of the selected factor",
													"COND(r = 0, i, k + j) < 2 * k ∧ "+
														"I(COND(r = 0, i, k + j)) = COND(r = 0, I₁, I₂) ∧ "+
														"fst(COND(r = 0, I₁, I₂)) < snd(COND(r = 0, I₁, I₂)) ∧ "+
														"sector_within(COND(r = 0, I₁, I₂), conv_hull(I₁, I₂))",
													By(factor, At(selection, arg.Term("r"))))
												argument := arg.Have(
													"Restrict the input argument condition to the selected coordinate",
													"probe_limit_argument(S.filter, "+
														"    K, "+
														"    window_group(S), "+
														"    λz:D. COND(r = 0, I₁, I₂), "+
														"    λz:D. f(z, COND(r = 0, i, k + j)))",
													Derive(func(arg *Argument) {
														arg.Show(
															"The coordinate is a limit argument",
															By(
																ultra,
																readings,
																located,
																ultrafilter.UltraSuperset.At(
																	arg.TermAs[Set[Set[D]]]("S.filter"),
																	arg.TermAs[Set[D]](
																		"{z:D | "+
																			"    ∀j:num. "+
																			"        j < 2 * k ⇒ "+
																			"        probe_on(window_field(S, z), "+
																			"            window_valuation(S, z), "+
																			"            window_group(S, z), "+
																			"            I(j), "+
																			"            O(t, z, j)) ∧ "+
																			"        probe_argument(K(z), window_group(S, z), I(j), f(z, j))}"),
																	arg.TermAs[Set[D]](
																		"{z:D | "+
																			"    probe_argument(K(z), window_group(S, z), COND(r = 0, I₁, I₂), f(z, COND(r = 0, i, k + j)))}")),
																At(
																	probe_limit.ProbeLimitArgumentDef,
																	arg.Term("S.filter"),
																	arg.Term("K"),
																	arg.Term("window_group(S)"),
																	arg.Term("λz:D. COND(r = 0, I₁, I₂)"),
																	arg.Term("λz:D. f(z, COND(r = 0, i, k + j))"))))
													}))
												value := arg.Have(
													"Carry the selected coordinate to the extension",
													"window_value(S, Z, COND(r = 0, I₁, I₂), x(COND(r = 0, i, k + j)))",
													Derive(func(arg *Argument) {
														arg.Show(
															"Carry the argument along the identity extension",
															By(
																ultra,
																extension,
																argument,
																coordinates,
																At(
																	tensor_window.WindowValueDef,
																	arg.Term("S"),
																	arg.Term("Z"),
																	arg.Term("COND(r = 0, I₁, I₂)"),
																	arg.Term("x(COND(r = 0, i, k + j))")),
																At(
																	probe_limit.ProbeLimitArgumentCarry,
																	arg.Term("S.filter"),
																	arg.Term("window_field(S)"),
																	arg.Term("window_valuation(S)"),
																	arg.Term("K"),
																	arg.Term("Z"),
																	arg.Term("λz:D. λv:num. v"),
																	arg.Term("window_group(S)"),
																	arg.Term("λz:D. COND(r = 0, I₁, I₂)"),
																	arg.Term("λz:D. f(z, COND(r = 0, i, k + j))"))))
													}))
												supplied := arg.Have(
													"Read the selected profile in the extension",
													"window_supplied(S, "+
														"    Z, "+
														"    profile_probe(S, COND(r = 0, I₁, I₂), &0, G(t, COND(r = 0, i, k + j))), "+
														"    x(COND(r = 0, i, k + j)))",
													Derive(func(arg *Argument) {
														supplied := arg.Have(
															"The extension supplies the input list",
															Statement{
																Binders:    "∀j:num.",
																Hypotheses: []string{"j < 2 * k"},
																Conclusion: "probe_limit_supplied(S.filter, " +
																	"    window_field(S), " +
																	"    window_valuation(S), " +
																	"    window_price(S), " +
																	"    λz:D. probe_list_attach(window_field(S, z), K(z), O(t, z), f(z), 2 * k), " +
																	"    λz:D. O(t, z, j), " +
																	"    probe_limit_carry(K, λz:D. λv:num. v, λz:D. f(z, j)))",
															},
															By(extension))
														arg.Show(
															"Identify the selected list entry",
															By(
																At(supplied, arg.Term("COND(r = 0, i, k + j)")),
																located,
																probesLaw,
																coordinates,
																attached,
																At(
																	tensor_window.WindowSuppliedDef,
																	arg.Term("S"),
																	arg.Term("Z"),
																	arg.Term("profile_probe(S, COND(r = 0, I₁, I₂), &0, G(t, COND(r = 0, i, k + j)))"),
																	arg.Term("x(COND(r = 0, i, k + j))"))))
													}))
												valid := arg.Have(
													"Extract admissibility from the simultaneous readings",
													"∀j:num. j < 2 * k ⇒ momentum_profile(I(j), &0, G(t, j))",
													By(readings))
												arg.Show(
													"Put the value and the supplied probe on the same sector",
													By(At(valid, arg.Term("COND(r = 0, i, k + j)")), located, value, supplied))
											}))
										energy := arg.Have(
											"The two input energies pay for the residual energy at the sum",
											Statement{
												Binders:    "∀ξ:(num → num → real).",
												Hypotheses: []string{"∀r:num. r < 2 ⇒ ξ(r) ∈ momentum_cone(COND(r = 0, I₁, I₂))"},
												Conclusion: "profile_energy(pv, λn:num. Σ_{r<2} ξ(r, n)) ≤ " +
													"Σ_{r<2} profile_energy(G(t, COND(r = 0, i, k + j)), ξ(r))",
											},
											Derive(func(arg *Argument) {
												arg.Fix("ξ")
												inCones := arg.Assume()
												arg.Show(
													"Apply the energy inequality to these two momenta",
													By(
														scale,
														sectorsOf,
														hull,
														height,
														trim,
														offsetBound,
														grid,
														rng,
														intercept,
														depth,
														outputDepth,
														window,
														residual,
														strip,
														profilesAt,
														scaled,
														large,
														indices,
														inCones,
														At(
															pairEnergy,
															I1,
															I2,
															J,
															h,
															l,
															u,
															arg.Term("η"),
															arg.Term("d"),
															arg.Term("g"),
															arg.Term("ρ"),
															arg.Term("m"),
															arg.Term("s"),
															k,
															arg.Term("b"),
															arg.Term("σ"),
															arg.Term("Dp"),
															arg.Term("Q"),
															arg.Term("V"),
															arg.Term("P"),
															arg.Term("B"),
															arg.Term("G"),
															arg.Term("pv"),
															arg.Term("t"),
															arg.Term("i"),
															arg.Term("j"),
															arg.Term("ξ"))))
											}))
										arg.Show(
											"Supply the product probe using the two factors and their energy bound",
											By(
												local,
												contextOn,
												outputProfile,
												factors,
												energy,
												At(
													window_supply.ProductProfileSupply,
													H,
													p,
													arg.Term("κ / &b"),
													arg.Term("S"),
													arg.Term("Z"),
													arg.Term("conv_hull(I₁, I₂)"),
													arg.Term("&0"),
													arg.Term("2"),
													arg.Term("λr:num. COND(r = 0, I₁, I₂)"),
													arg.Term("λr:num. G(t, COND(r = 0, i, k + j))"),
													arg.Term("pv"),
													arg.Term("λr:num. x(COND(r = 0, i, k + j))"))))
									}))
								coefficients := arg.Have(
									"Sum the supplied products along each convolution diagonal",
									"∀r:num. "+
										"    window_supplied(S, "+
										"        Z, "+
										"        profile_probe(S, conv_hull(I₁, I₂), &0, pv), "+
										"        probe_limit_carry(K, λz:D. λj:num. j, λz:D. c(z, r)))",
									By(
										ultra,
										products,
										fresh,
										attached,
										arguments,
										coordinates,
										convolution,
										local,
										sectorsOf,
										outputProfile,
										At(
											CoefficientSupply,
											k,
											arg.Term("S"),
											arg.Term("Z"),
											I1,
											I2,
											arg.Term("pv"),
											arg.Term("K"),
											arg.Term("x"),
											arg.Term("O"),
											arg.Term("t"),
											arg.Term("f"),
											arg.Term("b"),
											H,
											p,
											κ)))
								reduced := arg.Let(
									"Jv",
									arg.Term(
										"λz:D. λi:num. COND(i < 2 * k, O(t, z, i), profile_probe(S, conv_hull(I₁, I₂), &0, pv, z))"))
								reducedPrice := arg.Let(
									"Jc",
									arg.Term(
										"λz:D. "+
											"    probe_list_cost(window_field(S, z), "+
											"        window_price(S, z), "+
											"        K(z), "+
											"        Jv(z), "+
											"        f(z), "+
											"        2 * k + (2 * k - 1))"))
								inputPriceAt := arg.Let(
									"Mi",
									arg.Term(
										"λα:real. λz:D. "+
											"    probe_list_cost(window_field(S, z), window_price(S, z), K(z), O(α, z), f(z), 2 * k)"))
								lists := arg.Simplified(GroupPremises(
									ultraWindow,
									local,
									fresh,
									arguments,
									reduced,
									depth,
									residual,
									outputDepth,
									window,
									strip,
									sectors,
									intercept,
									probes,
									profilesAt,
									large,
									scale,
									grid,
									sectorsOf,
									within,
									height,
									start,
									outputProfile,
									ReducedReadings.Inst[D]().At(
										arg.Term("S"),
										arg.Term("K"),
										k,
										arg.Term("I"),
										arg.Term("O"),
										arg.Term("f"),
										arg.Term("t"),
										arg.Term("Jv"),
										I1,
										I2,
										arg.Term("pv"),
										arg.Term("V"),
										arg.Term("s"),
										arg.Term("g"),
										arg.Term("Dp"),
										arg.Term("b"),
										arg.Term("P"),
										arg.Term("Q"),
										arg.Term("σ"),
										h,
										arg.Term("m"),
										arg.Term("ρ"),
										J,
										l,
										u,
										arg.Term("B"),
										arg.Term("η"),
										arg.Term("G"),
										H,
										p,
										κ)))
								initialList := arg.Have(
									"At zero the attached full list supplies all initial probes",
									Statement{
										Binders:    "∀j:num.",
										Hypotheses: []string{"j < 2 * k + (2 * k - 1)"},
										Conclusion: "probe_limit_supplied(S.filter, " +
											"    window_field(S), " +
											"    window_valuation(S), " +
											"    window_price(S), " +
											"    λz:D. probe_list_attach(window_field(S, z), K(z), O(&0, z), f(z), 2 * k + (2 * k - 1)), " +
											"    λz:D. O(&0, z, j), " +
											"    probe_limit_carry(K, λz:D. λv:num. v, λz:D. f(z, j)))",
									},
									By(
										system,
										lists,
										At(
											probe_limit.ProbeLimitListSelfSupply,
											arg.Term("S.filter"),
											arg.Term("window_field(S)"),
											arg.Term("window_valuation(S)"),
											arg.Term("window_price(S)"),
											arg.Term("K"),
											arg.Term("O(&0)"),
											arg.Term("f"),
											arg.Term("λz:D. λj:num. window_group(S, z)"),
											arg.Term("λz:D. λj:num. I(j)"),
											arg.Term("2 * k + (2 * k - 1)"))))
								initialInputs := arg.Have(
									"Restrict this supply to the inputs",
									Statement{
										Binders:    "∀j:num.",
										Hypotheses: []string{"j < 2 * k"},
										Conclusion: "probe_limit_supplied(S.filter, " +
											"    window_field(S), " +
											"    window_valuation(S), " +
											"    window_price(S), " +
											"    λz:D. probe_list_attach(window_field(S, z), K(z), O(&0, z), f(z), 2 * k + (2 * k - 1)), " +
											"    λz:D. O(&0, z, j), " +
											"    probe_limit_carry(K, λz:D. λv:num. v, λz:D. f(z, j)))",
									},
									ByArith(initialList))
								initial := arg.Have(
									"Dropping the outputs can only decrease the initial cost",
									"ultra_below(S.filter, Mi(&0), M(&0))",
									By(
										system,
										lists,
										inputPriceAt,
										price,
										initialInputs,
										At(
											probe_limit.ProbeLimitListSupplyBound,
											arg.Term("S.filter"),
											arg.Term("window_field(S)"),
											arg.Term("window_valuation(S)"),
											arg.Term("window_price(S)"),
											arg.Term("K"),
											arg.Term("O(&0)"),
											arg.Term("O(&0)"),
											arg.Term("f"),
											arg.Term("f"),
											arg.Term("λz:D. λj:num. window_group(S, z)"),
											arg.Term("λz:D. λj:num. window_group(S, z)"),
											arg.Term("λz:D. λj:num. I(j)"),
											arg.Term("λz:D. λj:num. I(j)"),
											arg.Term("2 * k + (2 * k - 1)"),
											arg.Term("2 * k"))))
								supplied := arg.Have(
									"The input list supplies its own entries",
									Statement{
										Binders:    "∀j:num.",
										Hypotheses: []string{"j < 2 * k"},
										Conclusion: "probe_limit_supplied(S.filter, " +
											"    window_field(S), " +
											"    window_valuation(S), " +
											"    window_price(S), " +
											"    λz:D. probe_list_attach(window_field(S, z), K(z), O(t, z), f(z), 2 * k), " +
											"    λz:D. O(t, z, j), " +
											"    probe_limit_carry(K, λz:D. λv:num. v, λz:D. f(z, j)))",
									},
									By(
										system,
										lists,
										At(
											probe_limit.ProbeLimitListSelfSupply,
											arg.Term("S.filter"),
											arg.Term("window_field(S)"),
											arg.Term("window_valuation(S)"),
											arg.Term("window_price(S)"),
											arg.Term("K"),
											arg.Term("O(t)"),
											arg.Term("f"),
											arg.Term("λz:D. λj:num. window_group(S, z)"),
											arg.Term("λz:D. λj:num. I(j)"),
											arg.Term("2 * k"))))
								all := arg.Have(
									"Supply every entry of the reduced list from the inputs",
									Statement{
										Binders:    "∀j:num.",
										Hypotheses: []string{"j < 2 * k + (2 * k - 1)"},
										Conclusion: "probe_limit_supplied(S.filter, " +
											"    window_field(S), " +
											"    window_valuation(S), " +
											"    window_price(S), " +
											"    λz:D. probe_list_attach(window_field(S, z), K(z), O(t, z), f(z), 2 * k), " +
											"    λz:D. Jv(z, j), " +
											"    probe_limit_carry(K, λz:D. λv:num. v, λz:D. f(z, j)))",
									},
									Derive(func(arg *Argument) {
										arg.Fix("j")
										arg.Assume()
										arg.Cases(arg.Term("j < 2 * k"))
										arg.When(
											"Use the attached input itself",
											func(arg *Argument, index Fact) { arg.Do(By(At(supplied, arg.Term("j")), reduced, index)) })
										arg.Otherwise(
											"Use the residual probe of the appropriate coefficient",
											func(arg *Argument, output Fact) {
												carried := arg.Have(
													"Read that coefficient in the extended input context",
													"probe_limit_supplied(S.filter, "+
														"    window_field(S), "+
														"    window_valuation(S), "+
														"    window_price(S), "+
														"    Z, "+
														"    profile_probe(S, conv_hull(I₁, I₂), &0, pv), "+
														"    probe_limit_carry(K, λz:D. λv:num. v, λz:D. c(z, j - 2 * k)))",
													By(
														At(coefficients, arg.Term("j - 2 * k")),
														At(
															tensor_window.WindowSuppliedDef,
															arg.Term("S"),
															arg.Term("Z"),
															arg.Term("profile_probe(S, conv_hull(I₁, I₂), &0, pv)"),
															arg.Term("probe_limit_carry(K, λz:D. λv:num. v, λz:D. c(z, j - 2 * k))"))))
												arg.Show(
													"Identify the selected residual entry",
													ByArith(carried, reduced, readingsLaw, convolution, attached, output))
											})
									}))
								residualBound := arg.Have(
									"The reduced list costs at most the input list",
									"ultra_below(S.filter, Jc, Mi(t))",
									By(
										system,
										lists,
										inputPriceAt,
										reducedPrice,
										all,
										At(
											probe_limit.ProbeLimitListSupplyBound,
											arg.Term("S.filter"),
											arg.Term("window_field(S)"),
											arg.Term("window_valuation(S)"),
											arg.Term("window_price(S)"),
											arg.Term("K"),
											arg.Term("O(t)"),
											arg.Term("Jv"),
											arg.Term("f"),
											arg.Term("f"),
											arg.Term("λz:D. λj:num. window_group(S, z)"),
											arg.Term("λz:D. λj:num. window_group(S, z)"),
											arg.Term("λz:D. λj:num. I(j)"),
											arg.Term("λz:D. λj:num. I(j)"),
											arg.Term("2 * k"),
											arg.Term("2 * k + (2 * k - 1)"))))

								inputBound := arg.Have(
									"Input growth is bounded by the scaled input capacity",
									"ultra_below(S.filter, Mi(t), λz:D. Mi(&0, z) + t * (A + L))",
									Derive(func(arg *Argument) {
										change := arg.Have(
											"Bound the increase of the input cost by the sum of the input defects",
											"{z:D | "+
												"    Mi(t, z) ≤ "+
												"    Mi(&0, z) + "+
												"    Σ_{j<2 * k} probe_defect(window_field(S, z), window_price(S, z), O(t, z, j), O(&0, z, j))} ∈ "+
												"S.filter",
											By(
												ultraWindow,
												inputPriceAt,
												lists,
												At(
													inputDefectBound,
													arg.Term("Mi"),
													arg.Term("t"),
													k,
													arg.Term("S"),
													arg.Term("O"),
													arg.Term("K"),
													arg.Term("f"),
													arg.Term("Jv"),
													arg.Term("I"))))
										inputPrice := arg.Have(
											"Sum the individual defect bounds",
											"ultra_below(S.filter, "+
												"    λz:D. "+
												"        Σ_{j<2 * k} probe_defect(window_field(S, z), window_price(S, z), O(t, z, j), O(&0, z, j)), "+
												"    λz:D. t * (A + L))",
											Derive(func(arg *Argument) {
												finite := arg.Have(
													"The input index set is finite",
													"finite({j:num | j < 2 * k})",
													By(At(num_segment.FiniteBelowStrict, arg.Term("2 * k"))))
												sum := arg.Have(
													"Separate the radial capacity from the boundary losses",
													"Σ_{j<2 * k} t * "+
														"(capacity_integral(conv_sector(k, I₁, I₂, j), Dp) + "+
														"    capacity_integral(conv_sector(k, I₁, I₂, j), B(j))) = "+
														"t * (A + L)",
													ByArith(
														finite,
														mass,
														loss,
														At(
															real_sum.Add,
															arg.Term("λj:num. capacity_integral(conv_sector(k, I₁, I₂, j), Dp)"),
															arg.Term("λj:num. capacity_integral(conv_sector(k, I₁, I₂, j), B(j))"),
															arg.Term("{j:num | j < 2 * k}")),
														At(
															real_sum.ScalarLeft,
															arg.Term("t"),
															arg.Term(
																"λj:num. "+
																	"    capacity_integral(conv_sector(k, I₁, I₂, j), Dp) + "+
																	"    capacity_integral(conv_sector(k, I₁, I₂, j), B(j))"),
															arg.Term("{j:num | j < 2 * k}"))))
												individual := arg.Have(
													"Price each input defect by the capacity of its profile",
													Statement{
														Binders:    "∀j:num.",
														Hypotheses: []string{"j ∈ {j:num | j < 2 * k}"},
														Conclusion: "ultra_below(S.filter, " +
															"    λz:D. probe_defect(window_field(S, z), window_price(S, z), O(t, z, j), O(&0, z, j)), " +
															"    λz:D. " +
															"        t * " +
															"        (capacity_integral(conv_sector(k, I₁, I₂, j), Dp) + " +
															"            capacity_integral(conv_sector(k, I₁, I₂, j), B(j))))",
													},
													By(
														ultraWindow,
														local,
														depth,
														residual,
														outputDepth,
														window,
														strip,
														sectors,
														intercept,
														probes,
														profilesAt,
														large,
														scale,
														grid,
														sectorsOf,
														within,
														height,
														start,
														At(
															InputDefects,
															k,
															arg.Term("S"),
															arg.Term("O"),
															arg.Term("t"),
															I1,
															I2,
															arg.Term("Dp"),
															arg.Term("B"),
															arg.Term("V"),
															arg.Term("s"),
															arg.Term("g"),
															arg.Term("b"),
															arg.Term("P"),
															arg.Term("Q"),
															arg.Term("σ"),
															h,
															arg.Term("m"),
															arg.Term("ρ"),
															J,
															l,
															u,
															arg.Term("η"),
															arg.Term("I"),
															arg.Term("G"),
															H,
															p,
															κ)))
												arg.Show(
													"Sum along the common ultrafilter",
													By(
														ultra,
														finite,
														individual,
														sum,
														At(
															probe_limit.UltraBelowFiniteSum,
															arg.Term("S.filter"),
															arg.Term("{j:num | j < 2 * k}"),
															arg.Term(
																"λj:num. λz:D. probe_defect(window_field(S, z), window_price(S, z), O(t, z, j), O(&0, z, j))"),
															arg.Term(
																"λj:num. λz:D. "+
																	"    t * "+
																	"    (capacity_integral(conv_sector(k, I₁, I₂, j), Dp) + "+
																	"        capacity_integral(conv_sector(k, I₁, I₂, j), B(j)))"))))
											}))
										readInputprice := arg.Unfolded(inputPrice, probe_limit.UltraBelowDef)
										arg.Do(Simp(Fwd(probe_limit.UltraBelowDef)))
										arg.Fix("ε")
										tolerance := arg.Assume()
										estimate := arg.Have(
											"Take the large set for the defect estimate",
											"{z:D | "+
												"    Σ_{j<2 * k} probe_defect(window_field(S, z), window_price(S, z), O(t, z, j), O(&0, z, j)) < "+
												"    t * (A + L) + ε} ∈ "+
												"S.filter",
											ByArith(At(readInputprice, arg.Term("ε")), tolerance))
										pointwise := arg.Have(
											"Add the initial input cost on that set",
											Statement{
												Binders: "∀z:D.",
												Hypotheses: []string{
													"Mi(t, z) ≤ " +
														"Mi(&0, z) + " +
														"Σ_{j<2 * k} probe_defect(window_field(S, z), window_price(S, z), O(t, z, j), O(&0, z, j))",
													"Σ_{j<2 * k} probe_defect(window_field(S, z), window_price(S, z), O(t, z, j), O(&0, z, j)) < " +
														"t * (A + L) + ε",
												},
												Conclusion: "Mi(t, z) < Mi(&0, z) + t * (A + L) + ε",
											},
											ByArith())
										arg.Show(
											"Enlarge the meet of the cost comparison and the defect estimate to the desired event",
											By(
												ultra,
												change,
												estimate,
												pointwise,
												ultrafilter.UltraLargeOfTwo.At(
													arg.TermAs[Set[Set[D]]]("S.filter"),
													arg.TermAs[Set[D]](
														"{z:D | "+
															"    Mi(t, z) ≤ "+
															"    Mi(&0, z) + "+
															"    Σ_{j<2 * k} probe_defect(window_field(S, z), window_price(S, z), O(t, z, j), O(&0, z, j))}"),
													arg.TermAs[Set[D]](
														"{z:D | "+
															"    Σ_{j<2 * k} probe_defect(window_field(S, z), window_price(S, z), O(t, z, j), O(&0, z, j)) < "+
															"    t * (A + L) + ε}"),
													arg.TermAs[Set[D]]("{z:D | Mi(t, z) < Mi(&0, z) + t * (A + L) + ε}"))))
									}))
								cost := arg.Have(
									"Restoring the rectangle costs at most a fixed allowance",
									"ultra_below(S.filter, M(t), λz:D. Jc(z) + C)",
									Derive(func(arg *Argument) {
										change := arg.Have(
											"Compare the full list with the reduced list by their defects",
											"{z:D | "+
												"    M(t, z) ≤ "+
												"    Jc(z) + "+
												"    Σ_{j<2 * k + (2 * k - 1)} probe_defect(window_field(S, z), window_price(S, z), O(t, z, j), Jv(z, j))} ∈ "+
												"S.filter",
											By(
												ultraWindow,
												reducedPrice,
												price,
												lists,
												At(
													defectBound,
													arg.Term("M"),
													arg.Term("t"),
													arg.Term("Jc"),
													k,
													arg.Term("S"),
													arg.Term("O"),
													arg.Term("Jv"),
													arg.Term("K"),
													arg.Term("f"),
													arg.Term("I"))))
										outputPrice := arg.Have(
											"Charge only the output slots for the rectangle",
											"ultra_below(S.filter, "+
												"    λz:D. "+
												"        Σ_{j<2 * k + (2 * k - 1)} probe_defect(window_field(S, z), window_price(S, z), O(t, z, j), Jv(z, j)), "+
												"    λz:D. C)",
											Derive(func(arg *Argument) {
												finite := arg.Have(
													"There are finitely many input and output slots",
													"finite({j:num | j < 2 * k + (2 * k - 1)})",
													By(At(num_segment.FiniteBelowStrict, arg.Term("2 * k + (2 * k - 1)"))))
												sum := arg.Have(
													"Each output contributes one rectangle capacity",
													"Σ_{j<2 * k + (2 * k - 1)} COND(j < 2 * k, &0, capacity_integral(conv_hull(I₁, I₂), V)) = C",
													Derive(func(arg *Argument) {
														vanish := arg.Have(
															"The input block contributes zero",
															"Σ_{j<2 * k} COND(j < 2 * k, &0, capacity_integral(conv_hull(I₁, I₂), V)) = Σ_{j<2 * k} &0",
															ByArith(At(
																real_sum.Congruence,
																arg.Term("{j:num | j < 2 * k}"),
																arg.Term("λj:num. COND(j < 2 * k, &0, capacity_integral(conv_hull(I₁, I₂), V))"),
																arg.Term("λj:num. &0"))))
														constant := arg.Have(
															"The output block has a constant charge",
															"Σ_{j<2 * k - 1} COND(2 * k + j < 2 * k, &0, capacity_integral(conv_hull(I₁, I₂), V)) = "+
																"Σ_{j<2 * k - 1} capacity_integral(conv_hull(I₁, I₂), V)",
															ByArith(At(
																real_sum.CongruenceEverywhere,
																arg.Term("{j:num | j < 2 * k - 1}"),
																arg.Term("λj:num. COND(2 * k + j < 2 * k, &0, capacity_integral(conv_hull(I₁, I₂), V))"),
																arg.Term("λj:num. capacity_integral(conv_hull(I₁, I₂), V)"))))
														arg.Show(
															"Split the sum at the end of the input block",
															ByArith(
																allowance,
																vanish,
																constant,
																At(
																	real_sum.BelowSplit,
																	arg.Term("2 * k"),
																	arg.Term("2 * k - 1"),
																	arg.Term("λj:num. COND(j < 2 * k, &0, capacity_integral(conv_hull(I₁, I₂), V))")),
																At(real_sum.ConstBelow, arg.Term("2 * k"), arg.Term("&0")),
																At(
																	real_sum.ConstBelow, arg.Term("2 * k - 1"), arg.Term("capacity_integral(conv_hull(I₁, I₂), V)"))))
													}))
												individual := arg.Have(
													"Price each defect by its designated charge",
													Statement{
														Binders:    "∀j:num.",
														Hypotheses: []string{"j ∈ {j:num | j < 2 * k + (2 * k - 1)}"},
														Conclusion: "ultra_below(S.filter, " +
															"    λz:D. probe_defect(window_field(S, z), window_price(S, z), O(t, z, j), Jv(z, j)), " +
															"    λz:D. COND(j < 2 * k, &0, capacity_integral(conv_hull(I₁, I₂), V)))",
													},
													By(
														ultraWindow,
														local,
														reduced,
														scaled,
														depth,
														residual,
														outputDepth,
														window,
														strip,
														sectors,
														intercept,
														probes,
														profilesAt,
														large,
														scale,
														grid,
														sectorsOf,
														within,
														height,
														start,
														outputProfile,
														At(
															OutputDefects,
															k,
															arg.Term("S"),
															arg.Term("O"),
															arg.Term("t"),
															arg.Term("Jv"),
															I1,
															I2,
															arg.Term("V"),
															arg.Term("pv"),
															arg.Term("s"),
															arg.Term("g"),
															arg.Term("Dp"),
															arg.Term("b"),
															arg.Term("P"),
															arg.Term("Q"),
															arg.Term("σ"),
															h,
															arg.Term("m"),
															arg.Term("ρ"),
															J,
															l,
															u,
															arg.Term("B"),
															arg.Term("η"),
															arg.Term("I"),
															arg.Term("G"),
															H,
															p,
															κ)))
												arg.Show(
													"Sum the charges on the filter",
													By(
														ultra,
														finite,
														individual,
														sum,
														At(
															probe_limit.UltraBelowFiniteSum,
															arg.Term("S.filter"),
															arg.Term("{j:num | j < 2 * k + (2 * k - 1)}"),
															arg.Term(
																"λj:num. λz:D. probe_defect(window_field(S, z), window_price(S, z), O(t, z, j), Jv(z, j))"),
															arg.Term("λj:num. λz:D. COND(j < 2 * k, &0, capacity_integral(conv_hull(I₁, I₂), V))"))))
											}))
										readOutputprice := arg.Unfolded(outputPrice, probe_limit.UltraBelowDef)
										arg.Do(Simp(Fwd(probe_limit.UltraBelowDef)))
										arg.Fix("ε")
										tolerance := arg.Assume()
										estimate := arg.Have(
											"Allow this tolerance in the sum of output charges",
											"{z:D | "+
												"    Σ_{j<2 * k + (2 * k - 1)} probe_defect(window_field(S, z), window_price(S, z), O(t, z, j), Jv(z, j)) < "+
												"    C + ε} ∈ "+
												"S.filter",
											ByArith(At(readOutputprice, arg.Term("ε")), tolerance))
										pointwise := arg.Have(
											"Add the cost of the reduced list",
											Statement{
												Binders: "∀z:D.",
												Hypotheses: []string{
													"M(t, z) ≤ " +
														"Jc(z) + " +
														"Σ_{j<2 * k + (2 * k - 1)} probe_defect(window_field(S, z), window_price(S, z), O(t, z, j), Jv(z, j))",
													"Σ_{j<2 * k + (2 * k - 1)} probe_defect(window_field(S, z), window_price(S, z), O(t, z, j), Jv(z, j)) < " +
														"C + ε",
												},
												Conclusion: "M(t, z) < Jc(z) + C + ε",
											},
											ByArith())
										arg.Show(
											"Enlarge the meet of the comparison and the estimate to the desired event",
											By(
												ultra,
												change,
												estimate,
												pointwise,
												ultrafilter.UltraLargeOfTwo.At(
													arg.TermAs[Set[Set[D]]]("S.filter"),
													arg.TermAs[Set[D]](
														"{z:D | "+
															"    M(t, z) ≤ "+
															"    Jc(z) + "+
															"    Σ_{j<2 * k + (2 * k - 1)} probe_defect(window_field(S, z), window_price(S, z), O(t, z, j), Jv(z, j))}"),
													arg.TermAs[Set[D]](
														"{z:D | "+
															"    Σ_{j<2 * k + (2 * k - 1)} probe_defect(window_field(S, z), window_price(S, z), O(t, z, j), Jv(z, j)) < "+
															"    C + ε}"),
													arg.TermAs[Set[D]]("{z:D | M(t, z) < Jc(z) + C + ε}"))))
									}))
								readCost := arg.Unfolded(cost, probe_limit.UltraBelowDef)
								readInputbound := arg.Unfolded(inputBound, probe_limit.UltraBelowDef)
								readResidualbound := arg.Unfolded(residualBound, probe_limit.UltraBelowDef)
								readInitial := arg.Unfolded(initial, probe_limit.UltraBelowDef)
								arg.Do(Simp(Fwd(probe_limit.UltraBelowDef)))
								arg.Fix("ε")
								tolerance := arg.Assume()
								comparisons := arg.Have(
									"Allocate a quarter of the tolerance to each comparison",
									"{i:D | Jc(i) < Mi(t, i) + ε / &4} ∈ S.filter ∧ "+
										"{i:D | M(t, i) < Jc(i) + C + ε / &4} ∈ S.filter ∧ "+
										"{i:D | Mi(t, i) < Mi(&0, i) + t * (A + L) + ε / &4} ∈ S.filter ∧ "+
										"{i:D | Mi(&0, i) < M(&0, i) + ε / &4} ∈ S.filter",
									ByArith(
										tolerance,
										At(readResidualbound, arg.Term("ε / &4")),
										At(readCost, arg.Term("ε / &4")),
										At(readInputbound, arg.Term("ε / &4")),
										At(readInitial, arg.Term("ε / &4"))))
								pointwise := arg.Have(
									"Telescope the costs and cancel the scaled input capacity",
									Statement{
										Binders: "∀i:D.",
										Hypotheses: []string{
											"Jc(i) < Mi(t, i) + ε / &4",
											"M(t, i) < Jc(i) + C + ε / &4",
											"Mi(t, i) < Mi(&0, i) + t * (A + L) + ε / &4",
											"Mi(&0, i) < M(&0, i) + ε / &4",
										},
										Conclusion: "F(t, i) < F(&0, i) + C + ε",
									},
									ByArith(excess))
								pair := arg.Have(
									"The residual and reduced-list estimates hold together on a large set",
									"{i:D | Jc(i) < Mi(t, i) + ε / &4 ∧ M(t, i) < Jc(i) + C + ε / &4} ∈ S.filter",
									By(
										ultra,
										comparisons,
										ultrafilter.UltraLargeOfTwo.At(
											arg.TermAs[Set[Set[D]]]("S.filter"),
											arg.TermAs[Set[D]]("{i:D | Jc(i) < Mi(t, i) + ε / &4}"),
											arg.TermAs[Set[D]]("{i:D | M(t, i) < Jc(i) + C + ε / &4}"),
											arg.TermAs[Set[D]](
												"{i:D | Jc(i) < Mi(t, i) + ε / &4 ∧ M(t, i) < Jc(i) + C + ε / &4}"))))
								arg.Show(
									"Use the common large set of these four estimates",
									By(
										ultra,
										pair,
										comparisons,
										pointwise,
										ultrafilter.UltraLargeOfThree.At(
											arg.TermAs[Set[Set[D]]]("S.filter"),
											arg.TermAs[Set[D]](
												"{i:D | Jc(i) < Mi(t, i) + ε / &4 ∧ M(t, i) < Jc(i) + C + ε / &4}"),
											arg.TermAs[Set[D]]("{i:D | Mi(t, i) < Mi(&0, i) + t * (A + L) + ε / &4}"),
											arg.TermAs[Set[D]]("{i:D | Mi(&0, i) < M(&0, i) + ε / &4}"),
											arg.TermAs[Set[D]]("{i:D | F(t, i) < F(&0, i) + C + ε}"))))
							}))

						convex := arg.Have(
							"The excess at one lies below each chord joining zero to a point of the ray",
							Statement{
								Binders:    "∀a:real.",
								Hypotheses: []string{"&0 < a", "a ≤ &1"},
								Conclusion: "ultra_below(S.filter, F(&1), λz:D. (&1 - a) * F(&0, z) + a * F(&1 / a, z))",
							},
							Derive(func(arg *Argument) {
								arg.Fix("a")
								fraction := arg.Assume()
								eventual := arg.Have(
									"Approximate a chord to arbitrary accuracy",
									"∀ε:real. &0 < ε ⇒ {z:D | F(&1, z) < (&1 - a) * F(&0, z) + a * F(&1 / a, z) + ε} ∈ S.filter",
									Derive(func(arg *Argument) {
										arg.Fix("ε")
										small := arg.Assume()
										approximation := arg.Let(
											"Gd",
											arg.Term(
												"λτ:real. λn:num. λz:D. λi:num. "+
													"    profile_probe(S, I(i), &0, conv_adjusted_envelope(a, G, τ, n, i), z)"))
										fractionParts := arg.Conjuncts(
											fraction,
											"The chord parameter is positive",
											"It is at most one")
										positive, atMostOne := fractionParts[0], fractionParts[1]
										_, _, division := arg.Obtain2(
											"Choose a finite subdivision with defect below half the tolerance",
											"∃τ:real. ∃n:num. "+
												"    &0 < τ ∧ "+
												"    0 < n ∧ "+
												"    {z:D | "+
												"        Σ_{i<2 * k + (2 * k - 1)} probe_defect(window_field(S, z), window_price(S, z), O(&1, z, i), Gd(τ, n, z, i)) < "+
												"        ε / &2} ∈ "+
												"    S.filter",
											By(
												ultra,
												depth,
												residual,
												outputDepth,
												window,
												strip,
												sectors,
												intercept,
												probes,
												approximation,
												profilesAt,
												small,
												positive,
												atMostOne,
												scale,
												local,
												grid,
												sectorsOf,
												within,
												height,
												start,
												At(
													RampApproximation,
													k,
													arg.Term("S"),
													arg.Term("O"),
													arg.Term("Gd"),
													arg.Term("ε"),
													I1,
													I2,
													arg.Term("V"),
													arg.Term("s"),
													arg.Term("g"),
													arg.Term("Dp"),
													arg.Term("b"),
													arg.Term("P"),
													arg.Term("Q"),
													arg.Term("σ"),
													h,
													arg.Term("m"),
													arg.Term("ρ"),
													J,
													l,
													u,
													arg.Term("B"),
													arg.Term("η"),
													arg.Term("I"),
													arg.Term("G"),
													arg.Term("a"),
													H,
													p,
													κ)))
										divisionParts := arg.Conjuncts(
											division,
											"The step is positive",
											"There is a sample",
											"The defect of the subdivision is small on a large set")
										stepPositive, samplesExist, smallDefect := divisionParts[0], divisionParts[1], divisionParts[2]
										ramp := arg.Let("Rp", arg.Term("conv_sample_ramp(a, G, τ)"))
										rampLaw := arg.Unfolded(ramp, ConvSampleRampDef)
										samples := arg.Let(
											"Pa", arg.Term("λz:D. λj:num. profile_probe(S, I(div(j, n)), &0, Rp(div(j, n), rem(j, n)), z)"))
										repeat := arg.Let("fa", arg.Term("λz:D. λj:num. f(z, div(j, n))"))
										average := arg.Let("Ga", arg.Term("Gd(τ, n)"))
										defect := arg.Let(
											"Df",
											arg.Term(
												"λz:D. "+
													"    Σ_{i<2 * k + (2 * k - 1)} probe_defect(window_field(S, z), window_price(S, z), O(&1, z, i), Ga(z, i))"))
										weights := arg.Have(
											"Both interpolation weights are nonnegative",
											"&0 ≤ a ∧ a ≤ &1",
											ByArith(fraction))
										data := arg.Simplified(GroupPremises(
											ultraWindow,
											average,
											samples,
											repeat,
											depth,
											residual,
											outputDepth,
											window,
											strip,
											ramp,
											sectors,
											intercept,
											probes,
											approximation,
											profilesAt,
											positive,
											atMostOne,
											stepPositive,
											samplesExist,
											scale,
											local,
											grid,
											sectorsOf,
											within,
											height,
											start,
											limitContext,
											slotArgs,
											At(
												InterpolationReadings,
												arg.Term("S"),
												arg.Term("K"),
												k,
												arg.Term("I"),
												arg.Term("O"),
												arg.Term("f"),
												arg.Term("a"),
												arg.Term("Ga"),
												arg.Term("n"),
												arg.Term("Pa"),
												arg.Term("fa"),
												I1,
												I2,
												arg.Term("Gd"),
												arg.Term("τ"),
												arg.Term("Rp"),
												arg.Term("V"),
												arg.Term("s"),
												arg.Term("g"),
												arg.Term("Dp"),
												arg.Term("b"),
												arg.Term("P"),
												arg.Term("Q"),
												arg.Term("σ"),
												h,
												arg.Term("m"),
												arg.Term("ρ"),
												J,
												l,
												u,
												arg.Term("B"),
												arg.Term("η"),
												arg.Term("G"),
												H,
												p,
												κ)))
										translatedJoin := arg.Have(
											"At either endpoint the translated ramp lies below the profile",
											Statement{
												Binders: "∀j:num. ∀α β:real.",
												Hypotheses: []string{
													"j < (2 * k + (2 * k - 1)) * n",
													"α = &0 ∧ β = -(&rem(j, n) * τ) ∨ (α = &1 / a ∧ β = &0)",
													"∀ξ:(num → real). &0 ≤ G(α, div(j, n), ξ)",
												},
												Conclusion: "(λξ:(num → real). " +
													"    max(G(α, div(j, n), ξ), max(Rp(div(j, n), rem(j, n), ξ) + β, &0))) = " +
													"G(α, div(j, n))",
											},
											Derive(func(arg *Argument) {
												arg.Fix("j")
												arg.Fix("α")
												arg.Fix("β")
												endpoint := arg.Assume()
												arg.Do(Funext())
												arg.Fix("ξ")
												arg.Cases(arg.Term("α = &0"))
												arg.When(
													"At zero subtract the entire sampled increment",
													func(arg *Argument, zero Fact) { arg.Do(ByArith(endpoint, rampLaw, zero, fraction)) })
												arg.Otherwise(
													"At the far endpoint the ramp is capped by the profile",
													func(arg *Argument, other Fact) { arg.Do(ByArith(endpoint, rampLaw, other)) })
											}))
										endpoints := arg.Have(
											"Treat both endpoints with the same translated join",
											Statement{
												Binders: "∀j:num. ∀α β:real.",
												Hypotheses: []string{
													"j < (2 * k + (2 * k - 1)) * n",
													"α = &0 ∧ β = -(&rem(j, n) * τ) ∨ (α = &1 / a ∧ β = &0)",
												},
												Conclusion: "probe_limit_supplied(S.filter, " +
													"    window_field(S), " +
													"    window_valuation(S), " +
													"    window_price(S), " +
													"    λz:D. probe_list_attach(window_field(S, z), K(z), O(α, z), f(z), 2 * k + (2 * k - 1)), " +
													"    λz:D. probe_translate(Pa(z, j), depth_site(β)), " +
													"    probe_limit_carry(K, λz:D. λv:num. v, λz:D. fa(z, j)))",
											},
											Derive(func(arg *Argument) {
												arg.Fix("j")
												arg.Fix("α")
												arg.Fix("β")
												endpoint := arg.Assume()
												values := arg.Have(
													"Each sample has a valid sector and a value in the endpoint context",
													"fst(I(div(j, n))) < snd(I(div(j, n))) ∧ "+
														"window_context(S, "+
														"    λz:D. probe_list_attach(window_field(S, z), K(z), O(α, z), f(z), 2 * k + (2 * k - 1))) ∧ "+
														"window_value(S, "+
														"    λz:D. probe_list_attach(window_field(S, z), K(z), O(α, z), f(z), 2 * k + (2 * k - 1)), "+
														"    I(div(j, n)), "+
														"    probe_limit_carry(K, λz:D. λv:num. v, λz:D. fa(z, j))) ∧ "+
														"momentum_profile(I(div(j, n)), &0, Rp(div(j, n), rem(j, n))) ∧ "+
														"momentum_profile(I(div(j, n)), &0, G(α, div(j, n))) ∧ "+
														"momentum_profile(I(div(j, n)), β, λξ:(num → real). Rp(div(j, n), rem(j, n), ξ) + β) ∧ "+
														"momentum_profile(I(div(j, n)), &0, λξ:(num → real). max(Rp(div(j, n), rem(j, n), ξ) + β, &0)) ∧ "+
														"(∀ξ:(num → real). &0 ≤ G(α, div(j, n), ξ))",
													By(
														ultraWindow,
														repeat,
														depth,
														residual,
														outputDepth,
														window,
														strip,
														ramp,
														sectors,
														intercept,
														profilesAt,
														endpoint,
														positive,
														stepPositive,
														samplesExist,
														scale,
														grid,
														sectorsOf,
														within,
														height,
														start,
														limitContext,
														data,
														At(
															RampReadings,
															arg.Term("I"),
															arg.Term("j"),
															arg.Term("n"),
															arg.Term("S"),
															arg.Term("K"),
															arg.Term("O"),
															arg.Term("α"),
															arg.Term("f"),
															k,
															arg.Term("fa"),
															arg.Term("Rp"),
															arg.Term("G"),
															arg.Term("β"),
															I1,
															I2,
															arg.Term("τ"),
															arg.Term("Pa"),
															arg.Term("V"),
															arg.Term("s"),
															arg.Term("g"),
															arg.Term("Dp"),
															arg.Term("b"),
															arg.Term("P"),
															arg.Term("Q"),
															arg.Term("σ"),
															h,
															arg.Term("m"),
															arg.Term("ρ"),
															J,
															l,
															u,
															arg.Term("B"),
															arg.Term("η"),
															arg.Term("a"))))
												supplied := arg.Have(
													"The endpoint supplies its own profile for this slot",
													"window_supplied(S, "+
														"    λz:D. probe_list_attach(window_field(S, z), K(z), O(α, z), f(z), 2 * k + (2 * k - 1)), "+
														"    profile_probe(S, I(div(j, n)), &0, G(α, div(j, n))), "+
														"    probe_limit_carry(K, λz:D. λv:num. v, λz:D. fa(z, j)))",
													Derive(func(arg *Argument) {
														slot := arg.Have(
															"Divide the sample index by the subdivision count",
															"div(j, n) < 2 * k + (2 * k - 1)",
															ByArith(
																endpoint,
																division,
																At(nat_div_mod.LessEqRightDivEq, arg.Term("n"), arg.Term("j"), arg.Term("2 * k + (2 * k - 1)"))))
														readings := arg.Have(
															"Select the readings at this endpoint",
															"{z:D | "+
																"    ∀j:num. "+
																"        j < 2 * k + (2 * k - 1) ⇒ "+
																"        probe_on(window_field(S, z), "+
																"            window_valuation(S, z), "+
																"            window_group(S, z), "+
																"            I(j), "+
																"            O(α, z, j)) ∧ "+
																"        probe_argument(K(z), window_group(S, z), I(j), f(z, j))} ∈ "+
																"S.filter",
															By(endpoint, data))
														self := arg.Have(
															"Attaching this list supplies all its probes",
															Statement{
																Binders:    "∀j:num.",
																Hypotheses: []string{"j < 2 * k + (2 * k - 1)"},
																Conclusion: "probe_limit_supplied(S.filter, " +
																	"    window_field(S), " +
																	"    window_valuation(S), " +
																	"    window_price(S), " +
																	"    λz:D. probe_list_attach(window_field(S, z), K(z), O(α, z), f(z), 2 * k + (2 * k - 1)), " +
																	"    λz:D. O(α, z, j), " +
																	"    probe_limit_carry(K, λz:D. λv:num. v, λz:D. f(z, j)))",
															},
															By(
																data,
																system,
																readings,
																At(
																	probe_limit.ProbeLimitListSelfSupply,
																	arg.Term("S.filter"),
																	arg.Term("window_field(S)"),
																	arg.Term("window_valuation(S)"),
																	arg.Term("window_price(S)"),
																	arg.Term("K"),
																	arg.Term("O(α)"),
																	arg.Term("f"),
																	arg.Term("λz:D. λj:num. window_group(S, z)"),
																	arg.Term("λz:D. λj:num. I(j)"),
																	arg.Term("2 * k + (2 * k - 1)"))))
														arg.Show(
															"Read the slot corresponding to the sample",
															By(
																At(self, arg.Term("div(j, n)")),
																slot,
																probesLaw,
																repeat,
																At(
																	tensor_window.WindowSuppliedDef,
																	arg.Term("S"),
																	arg.Term("λz:D. probe_list_attach(window_field(S, z), K(z), O(α, z), f(z), 2 * k + (2 * k - 1))"),
																	arg.Term("profile_probe(S, I(div(j, n)), &0, G(α, div(j, n)))"),
																	arg.Term("probe_limit_carry(K, λz:D. λv:num. v, λz:D. fa(z, j))"))))
													}))
												sign := arg.Have(
													"The required translation is nonpositive",
													"β ≤ &0",
													ByArith(endpoint, stepPositive))
												join := arg.Have(
													"Joining the translated sample to the endpoint leaves its profile unchanged",
													"(λξ:(num → real). max(G(α, div(j, n), ξ), max(Rp(div(j, n), rem(j, n), ξ) + β, &0))) = "+
														"G(α, div(j, n))",
													By(endpoint, values, At(translatedJoin, arg.Term("j"), arg.Term("α"), arg.Term("β"))))
												admissibleJoin := arg.Have(
													"The unchanged endpoint gives an admissible join",
													"momentum_profile(I(div(j, n)), "+
														"    &0, "+
														"    λξ:(num → real). max(G(α, div(j, n), ξ), max(Rp(div(j, n), rem(j, n), ξ) + β, &0)))",
													By(values, join))
												jointSupply := arg.Have(
													"The endpoint therefore supplies the joined profile",
													"window_supplied(S, "+
														"    λz:D. probe_list_attach(window_field(S, z), K(z), O(α, z), f(z), 2 * k + (2 * k - 1)), "+
														"    profile_probe(S, "+
														"        I(div(j, n)), "+
														"        &0, "+
														"        λξ:(num → real). max(G(α, div(j, n), ξ), max(Rp(div(j, n), rem(j, n), ξ) + β, &0))), "+
														"    probe_limit_carry(K, λz:D. λv:num. v, λz:D. fa(z, j)))",
													By(supplied, join))
												translated := arg.Have(
													"Separate the translated ramp from this joined supply",
													"window_supplied(S, "+
														"    λz:D. probe_list_attach(window_field(S, z), K(z), O(α, z), f(z), 2 * k + (2 * k - 1)), "+
														"    λz:D. "+
														"        probe_translate(profile_probe(S, I(div(j, n)), &0, Rp(div(j, n), rem(j, n)), z), "+
														"            depth_site(β)), "+
														"    probe_limit_carry(K, λz:D. λv:num. v, λz:D. fa(z, j)))",
													By(
														local,
														values,
														sign,
														admissibleJoin,
														jointSupply,
														At(
															momentum_profile.ProfileTranslatedJoin,
															H,
															p,
															arg.Term("κ / &b"),
															arg.Term("S"),
															arg.Term("I(div(j, n))"),
															arg.Term("λz:D. probe_list_attach(window_field(S, z), K(z), O(α, z), f(z), 2 * k + (2 * k - 1))"),
															arg.Term("probe_limit_carry(K, λz:D. λv:num. v, λz:D. fa(z, j))"),
															arg.Term("Rp(div(j, n), rem(j, n))"),
															arg.Term("G(α, div(j, n))"),
															arg.Term("β"))))
												arg.Show(
													"Read this translated probe in the sample list",
													By(
														translated,
														samples,
														At(
															tensor_window.WindowSuppliedDef,
															arg.Term("S"),
															arg.Term("λz:D. probe_list_attach(window_field(S, z), K(z), O(α, z), f(z), 2 * k + (2 * k - 1))"),
															arg.Term(
																"λz:D. "+
																	"    probe_translate(profile_probe(S, I(div(j, n)), &0, Rp(div(j, n), rem(j, n)), z), "+
																	"        depth_site(β))"),
															arg.Term("probe_limit_carry(K, λz:D. λv:num. v, λz:D. fa(z, j))"))))
											}))
										valid := arg.Have(
											"Each ramp is a momentum profile on its sector",
											Statement{
												Binders:    "∀j:num.",
												Hypotheses: []string{"j < 2 * k + (2 * k - 1)"},
												Conclusion: "fst(I(j)) < snd(I(j)) ∧ (∀r:num. r < n ⇒ momentum_profile(I(j), &0, Rp(j, r)))",
											},
											By(
												familyOn,
												ramp,
												positive,
												stepPositive,
												At(
													SampleProfiles,
													k,
													arg.Term("I"),
													arg.Term("n"),
													arg.Term("Rp"),
													arg.Term("a"),
													arg.Term("G"),
													arg.Term("τ"))))
										supplies := arg.Have(
											"Supply the samples from each endpoint and their average from the samples",
											"(∀j:num. "+
												"    j < (2 * k + (2 * k - 1)) * n ⇒ "+
												"    probe_limit_supplied(S.filter, "+
												"        window_field(S), "+
												"        window_valuation(S), "+
												"        window_price(S), "+
												"        λz:D. probe_list_attach(window_field(S, z), K(z), O(&0, z), f(z), 2 * k + (2 * k - 1)), "+
												"        λz:D. probe_translate(Pa(z, j), depth_site(-(&rem(j, n) * τ))), "+
												"        probe_limit_carry(K, λz:D. λv:num. v, λz:D. fa(z, j)))) ∧ "+
												"(∀j:num. "+
												"    j < (2 * k + (2 * k - 1)) * n ⇒ "+
												"    probe_limit_supplied(S.filter, "+
												"        window_field(S), "+
												"        window_valuation(S), "+
												"        window_price(S), "+
												"        λz:D. "+
												"            probe_list_attach(window_field(S, z), "+
												"                K(z), "+
												"                O(&1 / a, z), "+
												"                f(z), "+
												"                2 * k + (2 * k - 1)), "+
												"        λz:D. probe_translate(Pa(z, j), depth_site(&0)), "+
												"        probe_limit_carry(K, λz:D. λv:num. v, λz:D. fa(z, j)))) ∧ "+
												"(∀j:num. "+
												"    j < 2 * k + (2 * k - 1) ⇒ "+
												"    probe_limit_supplied(S.filter, "+
												"        window_field(S), "+
												"        window_valuation(S), "+
												"        window_price(S), "+
												"        λz:D. "+
												"            probe_list_attach(window_field(S, z), "+
												"                K(z), "+
												"                λj:num. "+
												"                    probe_translate(Pa(z, j), "+
												"                        depth_site((&1 - a) * -(&rem(j, n) * τ) + a * &0)), "+
												"                fa(z), "+
												"                (2 * k + (2 * k - 1)) * n), "+
												"        λz:D. Ga(z, j), "+
												"        probe_limit_carry(K, λz:D. λv:num. v, λz:D. f(z, j))))",
											Derive(func(arg *Argument) {
												arg.Do(SplitConj(
													Case(
														"Specialize the two endpoint supplies",
														By(endpoints)),
													Case(
														"Supply the averaged profile from its sampled ramps",
														Derive(func(arg *Argument) {
															arg.Show(
																"Combine the ramps over each original slot",
																By(
																	ultraWindow,
																	valid,
																	average,
																	samples,
																	repeat,
																	ramp,
																	approximation,
																	atMostOne,
																	stepPositive,
																	samplesExist,
																	local,
																	limitContext,
																	slotArgs,
																	data,
																	At(
																		RampSupply,
																		k,
																		arg.Term("S"),
																		arg.Term("K"),
																		arg.Term("Pa"),
																		arg.Term("a"),
																		arg.Term("n"),
																		arg.Term("fa"),
																		arg.Term("Ga"),
																		arg.Term("f"),
																		arg.Term("I"),
																		arg.Term("Rp"),
																		arg.Term("Gd"),
																		arg.Term("τ"),
																		arg.Term("b"),
																		arg.Term("G"),
																		H,
																		p,
																		κ)))
														}))))
											}))
										chord := arg.Have(
											"Translate the sampled probes between the two endpoints",
											"ultra_below(S.filter, M(&1), λz:D. (&1 - a) * M(&0, z) + a * M(&1 / a, z) + Df(z))",
											Derive(func(arg *Argument) {
												arg.Show(
													"Bound the unit cost by the chord plus the approximation defect",
													By(
														system,
														data,
														weights,
														supplies,
														price,
														defect,
														At(
															probe_limit.ProbeLimitListTranslateBound,
															arg.Term("S.filter"),
															arg.Term("window_field(S)"),
															arg.Term("window_valuation(S)"),
															arg.Term("window_price(S)"),
															arg.Term("K"),
															arg.Term("O(&0)"),
															arg.Term("O(&1)"),
															arg.Term("O(&1 / a)"),
															arg.Term("Ga"),
															arg.Term("Pa"),
															arg.Term("f"),
															arg.Term("fa"),
															arg.Term("λz:D. λj:num. window_group(S, z)"),
															arg.Term("λz:D. λj:num. window_group(S, z)"),
															arg.Term("λz:D. λj:num. I(j)"),
															arg.Term("λz:D. λj:num. I(div(j, n))"),
															arg.Term("2 * k + (2 * k - 1)"),
															arg.Term("(2 * k + (2 * k - 1)) * n"),
															arg.Term("λj:num. -(&rem(j, n) * τ)"),
															arg.Term("λj:num. &0"),
															arg.Term("a"))))
											}))
										expanded := arg.Unfolded(chord, probe_limit.UltraBelowDef)
										priceBound := arg.Have(
											"Use the remaining half in the chord estimate",
											"{z:D | M(&1, z) < (&1 - a) * M(&0, z) + a * M(&1 / a, z) + Df(z) + ε / &2} ∈ S.filter",
											ByArith(At(expanded, arg.Term("ε / &2")), small))
										pointwise := arg.Have(
											"Subtracting the linear input charge preserves the chord inequality",
											Statement{
												Binders: "∀z:D.",
												Hypotheses: []string{
													"M(&1, z) < (&1 - a) * M(&0, z) + a * M(&1 / a, z) + Df(z) + ε / &2",
													"Df(z) < ε / &2",
												},
												Conclusion: "F(&1, z) < (&1 - a) * F(&0, z) + a * F(&1 / a, z) + ε",
											},
											ByArith(excess, positive))
										arg.Show(
											"The desired estimate holds on a large set",
											By(
												ultra,
												priceBound,
												smallDefect,
												pointwise,
												ultrafilter.UltraLargeOfTwo.At(
													arg.TermAs[Set[Set[D]]]("S.filter"),
													arg.TermAs[Set[D]](
														"{z:D | M(&1, z) < (&1 - a) * M(&0, z) + a * M(&1 / a, z) + Df(z) + ε / &2}"),
													arg.TermAs[Set[D]]("{z:D | Df(z) < ε / &2}"),
													arg.TermAs[Set[D]](
														"{z:D | F(&1, z) < (&1 - a) * F(&0, z) + a * F(&1 / a, z) + ε}"))))
									}))
								arg.Show(
									"Read the chord inequality as an ultrafilter comparison",
									By(
										eventual,
										At(
											probe_limit.UltraBelowDef,
											arg.Term("S.filter"),
											arg.Term("F(&1)"),
											arg.Term("λz:D. (&1 - a) * F(&0, z) + a * F(&1 / a, z)"))))
							}))
						noRise := arg.Have(
							"Bounded convex growth prevents any increase at one",
							"ultra_below(S.filter, F(&1), F(&0))",
							By(
								ultra,
								bounded,
								convex,
								At(ConvexIncrementNoRise, arg.Term("S.filter"), arg.Term("F"), arg.Term("C"))))
						origin := arg.Have(
							"The initial list costs at most the rectangle readings",
							"ultra_below(S.filter, F(&0), R)",
							Derive(func(arg *Argument) {
								supplied := arg.Simplified(GroupPremises(
									ultraWindow,
									local,
									fresh,
									arguments,
									depth,
									residual,
									outputDepth,
									window,
									strip,
									sectors,
									intercept,
									probes,
									profilesAt,
									scale,
									grid,
									sectorsOf,
									within,
									height,
									start,
									At(
										RectangleSupply,
										arg.Term("S"),
										arg.Term("K"),
										k,
										arg.Term("I"),
										arg.Term("O"),
										arg.Term("f"),
										I1,
										I2,
										h,
										J,
										l,
										u,
										arg.Term("b"),
										arg.Term("V"),
										arg.Term("s"),
										arg.Term("g"),
										arg.Term("Dp"),
										arg.Term("P"),
										arg.Term("Q"),
										arg.Term("σ"),
										arg.Term("m"),
										arg.Term("ρ"),
										arg.Term("B"),
										arg.Term("η"),
										arg.Term("G"),
										H,
										p,
										κ)))
								identity := arg.Have(
									"The input charge vanishes at zero",
									"F(&0) = M(&0)",
									Funext(),
									ByArith(excess))
								arg.Show(
									"Compare the initial profile list with the rectangle list",
									By(
										system,
										supplied,
										price,
										rectangle,
										convolution,
										identity,
										At(
											probe_limit.ProbeLimitListSupplyBound,
											arg.Term("S.filter"),
											arg.Term("window_field(S)"),
											arg.Term("window_valuation(S)"),
											arg.Term("window_price(S)"),
											arg.Term("K"),
											arg.Term("λz:D. λr:num. profile_probe(S, conv_hull(I₁, I₂), &0, V, z)"),
											arg.Term("O(&0)"),
											arg.Term("λz:D. λr:num. λy:(num → num). conv_coeff(S.ring(z), k, r, y)"),
											arg.Term("f"),
											arg.Term("λz:D. λj:num. window_group(S, z)"),
											arg.Term("λz:D. λj:num. window_group(S, z)"),
											arg.Term("λz:D. λj:num. conv_hull(I₁, I₂)"),
											arg.Term("λz:D. λj:num. I(j)"),
											arg.Term("2 * k - 1"),
											arg.Term("2 * k + (2 * k - 1)"))))
							}))
						unit := arg.Have(
							"Transfer the rectangle bound to the unit excess",
							"ultra_below(S.filter, F(&1), R)",
							By(
								ultra,
								origin,
								noRise,
								At(
									probe_limit.UltraBelowTransitive,
									arg.Term("S.filter"),
									arg.Term("F(&1)"),
									arg.Term("F(&0)"),
									arg.Term("R"))))
						floor := arg.Have(
							"The input queries pay for the full radial capacity",
							"ultra_below(S.filter, λz:D. A, T)",
							Derive(func(arg *Argument) {
								supplied := arg.Simplified(GroupPremises(
									ultra,
									fresh,
									arguments,
									depth,
									intercept,
									scale,
									local,
									levels,
									grid,
									sectorsOf,
									height,
									At(
										GridSupply,
										arg.Term("S"),
										arg.Term("K"),
										k,
										arg.Term("s"),
										I1,
										I2,
										arg.Term("U"),
										arg.Term("g"),
										arg.Term("Dp"),
										arg.Term("f"),
										arg.Term("W"),
										arg.Term("b"),
										arg.Term("σ"),
										h,
										arg.Term("m"),
										arg.Term("ρ"),
										H,
										p,
										κ)))
								comparison := arg.Have(
									"Bound the cost of these profiles by the grid cost",
									"ultra_below(S.filter, "+
										"    λz:D. "+
										"        probe_list_cost(window_field(S, z), "+
										"            window_price(S, z), "+
										"            K(z), "+
										"            λj:num. profile_probe(S, conv_sector(k, I₁, I₂, j), &0, Dp, z), "+
										"            f(z), "+
										"            2 * k), "+
										"    T)",
									By(
										system,
										supplied,
										inputs,
										At(
											probe_limit.ProbeLimitListSupplyBound,
											arg.Term("S.filter"),
											arg.Term("window_field(S)"),
											arg.Term("window_valuation(S)"),
											arg.Term("window_price(S)"),
											arg.Term("K"),
											arg.Term(
												"λz:D. λr:num. "+
													"    window_query(S, "+
													"        conv_sector(k, I₁, I₂, div(r, s + 1)), "+
													"        U(rem(r, s + 1)), "+
													"        depth_site(&0), "+
													"        conv_depth(g, rem(r, s + 1)), "+
													"        z)"),
											arg.Term("λz:D. λj:num. profile_probe(S, conv_sector(k, I₁, I₂, j), &0, Dp, z)"),
											arg.Term("λz:D. λr:num. λy:(num → num). y(div(r, s + 1))"),
											arg.Term("f"),
											arg.Term("λz:D. λj:num. window_group(S, z)"),
											arg.Term("λz:D. λj:num. window_group(S, z)"),
											arg.Term("λz:D. λj:num. conv_sector(k, I₁, I₂, div(j, s + 1))"),
											arg.Term("λz:D. λj:num. conv_sector(k, I₁, I₂, j)"),
											arg.Term("conv_query_count(k, s)"),
											arg.Term("2 * k"))))
								lower := arg.Have(
									"Evaluate the independent fresh inputs",
									"ultra_below(S.filter, "+
										"    λz:D. A, "+
										"    λz:D. "+
										"        probe_list_cost(window_field(S, z), "+
										"            window_price(S, z), "+
										"            K(z), "+
										"            λj:num. profile_probe(S, conv_sector(k, I₁, I₂, j), &0, Dp, z), "+
										"            f(z), "+
										"            2 * k))",
									Derive(func(arg *Argument) {
										valid := arg.Have(
											"The input depth and its multiples are momentum profiles",
											Statement{
												Binders:    "∀j:num.",
												Hypotheses: []string{"j < 2 * k"},
												Conclusion: "fst(conv_sector(k, I₁, I₂, j)) < snd(conv_sector(k, I₁, I₂, j)) ∧ " +
													"momentum_profile(conv_sector(k, I₁, I₂, j), &0, Dp) ∧ " +
													"(∀α:real. " +
													"    &0 ≤ α ⇒ momentum_profile(conv_sector(k, I₁, I₂, j), &0, λξ:(num → real). α * Dp(ξ))) ∧ " +
													"(∀ξ:(num → real). &0 ≤ Dp(ξ))",
											},
											By(
												depth,
												intercept,
												scale,
												grid,
												height,
												sectorsOf,
												At(
													DepthProfiles,
													k,
													I1,
													I2,
													arg.Term("Dp"),
													arg.Term("s"),
													arg.Term("g"),
													arg.Term("b"),
													arg.Term("σ"),
													h,
													arg.Term("m"),
													arg.Term("ρ"))))
										arg.Show(
											"Accumulate their capacities in the fresh context",
											By(
												ultra,
												valid,
												fresh,
												arguments,
												mass,
												local,
												At(
													FreshCapacity,
													arg.Term("S"),
													arg.Term("A"),
													arg.Term("K"),
													k,
													I1,
													I2,
													arg.Term("Dp"),
													arg.Term("f"),
													arg.Term("b"),
													H,
													p,
													κ)))
									}))
								arg.Show(
									"Pass the capacity bound through the grid comparison",
									By(
										ultra,
										lower,
										comparison,
										At(
											probe_limit.UltraBelowTransitive,
											arg.Term("S.filter"),
											arg.Term("λz:D. A"),
											arg.Term(
												"λz:D. "+
													"    probe_list_cost(window_field(S, z), "+
													"        window_price(S, z), "+
													"        K(z), "+
													"        λj:num. profile_probe(S, conv_sector(k, I₁, I₂, j), &0, Dp, z), "+
													"        f(z), "+
													"        2 * k)"),
											arg.Term("T"))))
							}))
						ceiling := arg.Have(
							"The unit profile list pays for the joint queries",
							"ultra_below(S.filter, X, M(&1))",
							Derive(func(arg *Argument) {
								supplied := arg.Simplified(GroupPremises(
									ultra,
									fresh,
									arguments,
									depth,
									residual,
									outputDepth,
									window,
									strip,
									sectors,
									intercept,
									probes,
									profilesAt,
									scale,
									local,
									levels,
									grid,
									sectorsOf,
									within,
									height,
									start,
									At(
										UnitSupply,
										arg.Term("S"),
										arg.Term("K"),
										k,
										arg.Term("I"),
										arg.Term("O"),
										arg.Term("f"),
										arg.Term("s"),
										I1,
										I2,
										arg.Term("U"),
										arg.Term("g"),
										arg.Term("W"),
										arg.Term("V"),
										arg.Term("Dp"),
										arg.Term("b"),
										arg.Term("P"),
										arg.Term("Q"),
										arg.Term("σ"),
										h,
										arg.Term("m"),
										arg.Term("ρ"),
										J,
										l,
										u,
										arg.Term("B"),
										arg.Term("η"),
										arg.Term("G"),
										H,
										p,
										κ)))
								arg.Show(
									"Compare the costs under this supply",
									By(
										system,
										supplied,
										joint,
										convolution,
										price,
										At(
											probe_limit.ProbeLimitListSupplyBound,
											arg.Term("S.filter"),
											arg.Term("window_field(S)"),
											arg.Term("window_valuation(S)"),
											arg.Term("window_price(S)"),
											arg.Term("K"),
											arg.Term("O(&1)"),
											arg.Term(
												"λz:D. λr:num. "+
													"    COND(r < conv_query_count(k, s), "+
													"        window_query(S, "+
													"            conv_sector(k, I₁, I₂, div(r, s + 1)), "+
													"            U(rem(r, s + 1)), "+
													"            depth_site(&0), "+
													"            conv_depth(g, rem(r, s + 1)), "+
													"            z), "+
													"        conv_query(S, z, W, I₁, I₂, s, g, r - conv_query_count(k, s)))"),
											arg.Term("f"),
											arg.Term(
												"λz:D. λr:num. "+
													"    COND(r < conv_query_count(k, s), "+
													"        λy:(num → num). y(div(r, s + 1)), "+
													"        λy:(num → num). conv_coeff(S.ring(z), k, div(r - conv_query_count(k, s), s), y))"),
											arg.Term("λz:D. λj:num. window_group(S, z)"),
											arg.Term("λz:D. λj:num. window_group(S, z)"),
											arg.Term("λz:D. λj:num. I(j)"),
											arg.Term(
												"λz:D. λj:num. "+
													"    COND(j < conv_query_count(k, s), conv_sector(k, I₁, I₂, div(j, s + 1)), conv_hull(I₁, I₂))"),
											arg.Term("2 * k + (2 * k - 1)"),
											arg.Term("conv_query_count(k, s) + conv_output_count(k, s)"))))
							}))
						readFloor := arg.Unfolded(floor, probe_limit.UltraBelowDef)
						readCeiling := arg.Unfolded(ceiling, probe_limit.UltraBelowDef)
						readUnit := arg.Unfolded(unit, probe_limit.UltraBelowDef)
						arg.Do(Simp(Fwd(probe_limit.UltraBelowDef)))
						arg.Fix("ε")
						extra := arg.Assume()
						pointwise := arg.Have(
							"Cancel the input cost and absorb the strip loss",
							Statement{
								Binders:    "∀i:D.",
								Hypotheses: []string{"A < T(i) + ε / &3", "X(i) < M(&1, i) + ε / &3", "F(&1, i) < R(i) + ε / &3"},
								Conclusion: "Y(i) < R(i) + e + ε",
							},
							ByArith(chain, excess, thin))
						third := arg.Have(
							"A third of the extra tolerance is positive",
							"&0 < ε / &3",
							ByArith(extra))
						arg.Show(
							"The remaining query cost is bounded by the rectangle cost plus the requested error",
							By(
								ultra,
								At(readFloor, arg.Term("ε / &3")),
								At(readCeiling, arg.Term("ε / &3")),
								At(readUnit, arg.Term("ε / &3")),
								third,
								pointwise,
								ultrafilter.UltraLargeOfThree.At(
									arg.TermAs[Set[Set[D]]]("S.filter"),
									arg.TermAs[Set[D]]("{i:D | A < T(i) + ε / &3}"),
									arg.TermAs[Set[D]]("{i:D | X(i) < M(&1, i) + ε / &3}"),
									arg.TermAs[Set[D]]("{i:D | F(&1, i) < R(i) + ε / &3}"),
									arg.TermAs[Set[D]]("{i:D | Y(i) < R(i) + e + ε}"))))
					}))))
		})
	}),
})}
