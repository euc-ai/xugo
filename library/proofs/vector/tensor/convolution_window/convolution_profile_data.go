// convolution_profile_data.go — the profile data of the convolution window:
// the envelope of the input lines and the density profile it normalizes,
// the output envelope of the active lines, the rectangle over the hull
// sector, the residual of the output envelope over the rectangle, the strip
// along the boundary of an input sector, the ramp of profiles the window
// compares along a ray, the sector of each slot of the ray, the probes of
// the ramp, the sampled ramps between two points of the ray and the
// adjusted envelope their finite maxima form; and the data of the
// supplies: the fresh context of a block and the readings of its slots.

package convolution_window

import (
	"github.com/euc-ai/xugo/library/registry"
)

// ConvEnvelopeDef — the envelope of the s + 1 input lines at the spacing g
// with the scores σ: at the scaled radius x, the positive part of the
// largest value (j + 1) · g · x − σ(j) over the lines j ≤ s.
var ConvEnvelopeDef = convEnvelopeDefThm{family.Define(registry.DefEntry{
	Name:  "ConvEnvelopeDef",
	Key:   "prop_69a12a6dab04164f",
	Const: "conv_envelope",
	Type:  "real → num → (num → real) → real → real",
	Equations: []string{
		"∀g:real. ∀s:num. ∀σ:(num → real). " +
			"    conv_envelope(g, s, σ) = " +
			"    λx:real. max(&0, sup(image(λj:num. &(j + 1) * g * x - σ(j), {j:num | j < s + 1})))",
	},
	Reading: "The input queries of a block sent on the line j read the depth (j + 1) · " +
		"g against the score σ(j) of the line, and the envelope is the depth the best line " +
		"reads at a radius; the scores are conv_scores(g, ρ, m) wherever the window is stated.",
})}

// ConvDensityProfileDef — the density profile of the envelope E at the
// scale index b: the envelope at twice the scaled radius 2bξ(1), divided
// by that radius.
var ConvDensityProfileDef = convDensityProfileDefThm{family.Define(registry.DefEntry{
	Name:  "ConvDensityProfileDef",
	Key:   "prop_9ff1fa5245cbc3ac",
	Const: "conv_density_profile",
	Type:  "num → (real → real) → (num → real) → real",
	Equations: []string{
		"∀b:num. ∀E:(real → real). " +
			"    conv_density_profile(b, E) = λξ:(num → real). E(&2 * (&b * ξ(1))) / (&2 * (&b * ξ(1)))",
	},
	Reading: "It is the radial profile the 2k inputs of a block share: a momentum " +
		"profile on each input sector, bounded by the largest slope (s + 1) · g and zero below " +
		"the radius ρ / (4b), whose capacity the input queries of the block supply in the limit.",
})}

// ConvOutputEnvelopeDef — the output envelope of the s active lines at the
// scale index b, the spacing g, the first index m, the step ρ, the height h
// and the scores σ: the positive part of the largest value
// (j + 1) · g · bξ(1) − σ(j) + h · (m + j) · ρ over the active lines, divided
// by the scaled radius bξ(1).
var ConvOutputEnvelopeDef = convOutputEnvelopeDefThm{family.Define(registry.DefEntry{
	Name:  "ConvOutputEnvelopeDef",
	Key:   "prop_66be115a6ea76ef",
	Const: "conv_output_envelope",
	Type:  "num → real → num → num → real → real → (num → real) → (num → real) → real",
	Equations: []string{
		"∀b:num. ∀g:real. ∀s m:num. ∀ρ h:real. ∀σ:(num → real). " +
			"    conv_output_envelope(b, g, s, m, ρ, h, σ) = " +
			"    λξ:(num → real). " +
			"        max(&0, " +
			"            sup(image(λj:num. &(j + 1) * g * (&b * ξ(1)) - σ(j) + h * (&(m + j) * ρ), " +
			"                    {j:num | j < s}))) / " +
			"        (&b * ξ(1))",
	},
	Reading: "The output queries of a block read on the line j the depth (j + 1) · g against " +
		"the output score σ(j) − h · (m + j) · ρ, and the output envelope is the depth the best " +
		"active line reads at a momentum; it is bounded by s · g and zero below the radius ρ / (2b).",
})}

// ConvRectangleDef — the rectangle of height h over the sector J between
// the radii l and u, read at the scale index b: the window rectangle at the
// momenta of the cone of J whose radius lies strictly between l and u,
// evaluated at b times the momentum.
var ConvRectangleDef = convRectangleDefThm{family.Define(registry.DefEntry{
	Name:  "ConvRectangleDef",
	Key:   "prop_6437d5f47262628c",
	Const: "conv_rectangle",
	Type:  "num → real → prod(real, real) → real → real → (num → real) → real",
	Equations: []string{
		"∀b:num. ∀h:real. ∀J:prod(real, real). ∀l u:real. " +
			"    conv_rectangle(b, h, J, l, u) = " +
			"    λw:(num → real). " +
			"        window_rectangle(&0, " +
			"            h, " +
			"            {ξ:num → real | ξ ∈ momentum_cone(J) ∧ l < ξ(1) ∧ ξ(1) < u}, " +
			"            λj:num. &b * w(j))",
	},
	Reading: "It is the profile the output queries of the window are paid for: a " +
		"momentum profile on the hull of the two input sectors, of height h on the scaled " +
		"band and zero off it, which the output envelope exceeds only by the residual.",
})}

// ConvResidualDef — the residual of the profile Q over the profile V: the
// positive part of Q − V at each momentum.
var ConvResidualDef = convResidualDefThm{family.Define(registry.DefEntry{
	Name:  "ConvResidualDef",
	Key:   "prop_2095f6c098cca751",
	Const: "conv_residual",
	Type:  "((num → real) → real) → ((num → real) → real) → (num → real) → real",
	Equations: []string{
		"∀Q V:((num → real) → real). conv_residual(Q, V) = λξ:(num → real). max(Q(ξ) - V(ξ), &0)",
	},
	Reading: "The output depth that remains after paying for the rectangle: at " +
		"the output envelope and the rectangle of the window it is a momentum profile " +
		"on the hull, and the ray of profiles adds its multiples to the rectangle.",
})}

// ConvStripDef — the strip of the input i among 2k inputs on the sectors I₁
// and I₂ at the scale index b, the height h, the radii l and u and the
// width η: the momenta whose scaled radius bξ(1) lies above l / 4 and below
// u and whose scaled momentum leaves the sector of the input narrowed by η
// at both ends carry the charge 4h, the others nothing.
var ConvStripDef = convStripDefThm{family.Define(registry.DefEntry{
	Name:  "ConvStripDef",
	Key:   "prop_82469c2bd5586e59",
	Const: "conv_strip",
	Type: "num → " +
		"prod(real, real) → " +
		"prod(real, real) → " +
		"num → " +
		"real → " +
		"real → " +
		"real → " +
		"real → " +
		"num → " +
		"(num → real) → " +
		"real",
	Deps: []registry.EntryLike{ConvSectorDef},
	Equations: []string{
		"∀k:num. ∀I₁ I₂:prod(real, real). ∀b:num. ∀h l u η:real. " +
			"    conv_strip(k, I₁, I₂, b, h, l, u, η) = " +
			"    λi:num. λξ:(num → real). " +
			"        COND(l < &4 * (&b * ξ(1)) ∧ " +
			"            &b * ξ(1) < u ∧ " +
			"            (λj:num. &b * ξ(j)) ∉ " +
			"            momentum_cone( " +
			"                (fst(conv_sector(k, I₁, I₂, i)) + η, snd(conv_sector(k, I₁, I₂, i)) - η)), " +
			"            &4 * h, " +
			"            &0)",
	},
	Reading: "It is the boundary charge of an input profile: the angular boundary of a sector is " +
		"where the input queries miss their sector, and the charge pays for it; its capacity over the 2k " +
		"inputs is as small as required once the width is small and the scale index large (StripCapacity).",
})}

// ConvRampDef — the ramp of profiles of 2k inputs with the density profile
// Dp, the strips B, the rectangle V and the residual P: at the ray
// parameter t, the input slots i < 2k carry t times the density profile plus
// the strip of the input, and the output slots the rectangle plus t times
// the residual.
var ConvRampDef = convRampDefThm{family.Define(registry.DefEntry{
	Name:  "ConvRampDef",
	Key:   "prop_deaaa935731b57a1",
	Const: "conv_ramp",
	Type: "num → " +
		"((num → real) → real) → " +
		"(num → (num → real) → real) → " +
		"((num → real) → real) → " +
		"((num → real) → real) → " +
		"real → " +
		"num → " +
		"(num → real) → " +
		"real",
	Equations: []string{
		"∀k:num. ∀Dp:((num → real) → real). ∀B:(num → (num → real) → real). ∀V P:((num → real) → real). " +
			"    conv_ramp(k, Dp, B, V, P) = " +
			"    λt:real. λi:num. λξ:(num → real). COND(i < 2 * k, t * (Dp(ξ) + B(i, ξ)), V(ξ) + t * P(ξ))",
	},
	Reading: "The window compares the profiles along this ray: at t = 1 the " +
		"inputs carry their density profile with the boundary charge and the outputs " +
		"the rectangle with the residual, and the profile of every slot is affine in " +
		"t, so the cost at t = 1 is read off the chord between t = 0 and t = 1 / a.",
})}

// ConvSlotSectorDef — the sector of the slot i of the ray of 2k inputs on
// the sectors I₁ and I₂: the sector of the input for the 2k input slots, and
// the hull of the two sectors for the output slots from 2k on.
var ConvSlotSectorDef = convSlotSectorDefThm{family.Define(registry.DefEntry{
	Name:  "ConvSlotSectorDef",
	Key:   "prop_25a5b417b9fec0fc",
	Const: "conv_slot_sector",
	Type:  "num → prod(real, real) → prod(real, real) → num → prod(real, real)",
	Deps:  []registry.EntryLike{ConvSectorDef, ConvHullDef},
	Equations: []string{
		"∀k:num. ∀I₁ I₂:prod(real, real). " +
			"    conv_slot_sector(k, I₁, I₂) = " +
			"    λi:num. COND(i < 2 * k, conv_sector(k, I₁, I₂, i), conv_hull(I₁, I₂))",
	},
	Reading: "The ray has 2k + (2k − 1) slots, one per input and one per output query, " +
		"and the profile of a slot is a momentum profile on its sector; a probe list indexed " +
		"by the slots sends the probe of the slot i on conv_slot_sector(k, I₁, I₂, i).",
})}

// ConvProfileProbeDef — the probes of the ramp G on the sectors I of the
// window system S: at the ray parameter t and the index z, the profile
// probe of the profile G(t, i) on the sector I(i) at the slot i.
var ConvProfileProbeDef = convProfileProbeDefThm{family.Define(registry.DefEntry{
	Name:  "ConvProfileProbeDef",
	Key:   "prop_26a7a6f56efd4929",
	Const: "conv_profile_probe",
	Type: "window_system(D) → " +
		"(num → prod(real, real)) → " +
		"(real → num → (num → real) → real) → " +
		"real → " +
		"D → " +
		"num → " +
		"cone_probe(rational_function(complex))",
	Equations: []string{
		"∀S:window_system(D). ∀I:(num → prod(real, real)). ∀G:(real → num → (num → real) → real). " +
			"    conv_profile_probe(S, I, G) = λt:real. λz:D. λi:num. profile_probe(S, I(i), &0, G(t, i), z)",
	},
	Reading: "The profile probes of the ray are attached to the fresh context of a " +
		"block in one list, the slot i at the position i; their defects against the input " +
		"queries and the output queries of the block are what the window estimate bounds.",
})}

// ConvSampleRampDef — the sampled ramps of the ray G at the chord parameter
// a with the step τ: at the slot i, the sample r is the profile at the ray
// parameter 0 raised by r · τ and truncated at the profile at the far
// parameter 1 / a.
var ConvSampleRampDef = convSampleRampDefThm{family.Define(registry.DefEntry{
	Name:  "ConvSampleRampDef",
	Key:   "prop_8514fb3eb3e539ef",
	Const: "conv_sample_ramp",
	Type:  "real → (real → num → (num → real) → real) → real → num → num → (num → real) → real",
	Equations: []string{
		"∀a:real. ∀G:(real → num → (num → real) → real). ∀τ:real. " +
			"    conv_sample_ramp(a, G, τ) = " +
			"    λi:num. λr:num. λξ:(num → real). min(G(&1 / a, i, ξ), G(&0, i, ξ) + &r * τ)",
	},
	Reading: "A profile at the ray parameter 1 lies between the two endpoint " +
		"profiles, and the samples cut the increment between them into steps of τ: " +
		"each sample is a momentum profile on the sector of its slot, and translating " +
		"the sample r down by (1 − a) · r · τ reads the chord at the parameter 1.",
})}

// ConvAdjustedEnvelopeDef — the adjusted envelope of the ray G at the chord
// parameter a: at the step τ with n samples, at the slot i, the positive
// part of the largest sampled ramp r < n lowered by (1 − a) · r · τ.
var ConvAdjustedEnvelopeDef = convAdjustedEnvelopeDefThm{family.Define(registry.DefEntry{
	Name:  "ConvAdjustedEnvelopeDef",
	Key:   "prop_70dd9a4e4192343f",
	Const: "conv_adjusted_envelope",
	Type:  "real → (real → num → (num → real) → real) → real → num → num → (num → real) → real",
	Deps:  []registry.EntryLike{ConvSampleRampDef},
	Equations: []string{
		"∀a:real. ∀G:(real → num → (num → real) → real). ∀τ:real. ∀n i:num. " +
			"    conv_adjusted_envelope(a, G, τ, n, i) = " +
			"    λξ:(num → real). " +
			"        max(&0, " +
			"            sup(image(λr:num. conv_sample_ramp(a, G, τ, i, r, ξ) - (&1 - a) * (&r * τ), " +
			"                    {r:num | r < n})))",
	},
	Reading: "It is the profile the finite maxima of the translated samples supply: a " +
		"momentum profile on the sector of the slot, below the profile at the parameter 1 " +
		"by at most one step τ, so its defect against that profile is as small as required " +
		"once the step is small and the samples cover the increment (RampApproximation).",
})}

// ConvFreshDef — the fresh context of the block z of the window system S
// with k inputs on each of the sectors I₁ and I₂: the 2k fresh variables
// over the field of the block, each with the residue ring of the block as
// its alphabet and the sector of its input as its sector, tapped at the
// origin and nowhere else.
var ConvFreshDef = convFreshDefThm{family.Define(registry.DefEntry{
	Name:  "ConvFreshDef",
	Key:   "prop_86f2c5b61643b17a",
	Const: "conv_fresh",
	Type: "window_system(D) → " +
		"D → " +
		"num → " +
		"prod(real, real) → " +
		"prod(real, real) → " +
		"cone_context(rational_function(complex))",
	Deps: []registry.EntryLike{FreshContextDef, ConvSectorDef},
	Equations: []string{
		"∀S:window_system(D). ∀z:D. ∀k:num. ∀I₁ I₂:prod(real, real). " +
			"    conv_fresh(S, z, k, I₁, I₂) = " +
			"    fresh_context(window_field(S, z), 2 * k, λa:num. S.ring(z).carrier, conv_sector(k, I₁, I₂))",
	},
	Reading: "It is the context the profile probes of the ray and the query lists of the " +
		"window are attached to: its assignments are the words of 2k letters of the ring of the " +
		"block, the input i reads the letter i (conv_readings), and the supplies of the window are " +
		"read in the limit along the filter of S with λz. conv_fresh(S, z, k, I₁, I₂) as the context.",
})}

// ConvReadingsDef — the readings of the slots of the block z of the window
// system S with k inputs on each sector: the input slot i below 2k reads
// the letter i of a word, and the output slot 2k + m reads the convolution
// coefficient m of the word over the ring of the block.
var ConvReadingsDef = convReadingsDefThm{family.Define(registry.DefEntry{
	Name:  "ConvReadingsDef",
	Key:   "prop_cd3e9d950a27774d",
	Const: "conv_readings",
	Type:  "window_system(D) → D → num → num → (num → num) → num",
	Deps:  []registry.EntryLike{ConvCoeffDef},
	Equations: []string{
		"∀S:window_system(D). ∀z:D. ∀k:num. " +
			"    conv_readings(S, z, k) = " +
			"    λi:num. " +
			"        COND(i < 2 * k, " +
			"            λy:(num → num). y(i), " +
			"            λy:(num → num). conv_coeff(S.ring(z), k, i - 2 * k, y))",
	},
	Reading: "The 2k + (2k − 1) slots of the ray of profiles read a word of the fresh " +
		"context through these: a profile probe attached at the slot i with the reading " +
		"conv_readings(S, z, k, i) is paid for by the input letter or the convolution coefficient " +
		"it reads, and the output queries of a block read the same coefficients (conv_attached).",
})}
