package tensor_window

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_space"
	"github.com/euc-ai/xugo/library/registry"
)

// MomentumConeInteriorSeparation — a sum from the trimmed sectors can miss
// the output cone only if the difference in radii overcomes the trim.
// Unit rays locate the two endpoint averages in the output sector.
var MomentumConeInteriorSeparation = momentumConeInteriorSeparationThm{family.Add(registry.ProofEntry{
	Name: "MomentumConeInteriorSeparation",
	Key:  "prop_b240032c0a9781e8",
	Build: family.Theorem(Statement{
		Binders: "∀I₁ I₂ J:prod(real, real). ∀δ:real. ∀ξ ζ:(num → real).",
		Hypotheses: []string{
			"fst(I₁) ≤ snd(I₁)",
			"fst(I₁) ≤ fst(I₂)",
			"snd(I₁) - fst(I₁) = snd(I₂) - fst(I₂)",
			"∀x y:(num → real). " +
				"    x ∈ momentum_cone(I₁) ∧ y ∈ momentum_cone(I₂) ∧ x(1) = y(1) ⇒ " +
				"    (λi:num. x(i) + y(i)) ∈ momentum_cone(J)",
			"ξ ∈ momentum_cone((fst(I₁) + δ, snd(I₁) - δ))",
			"ζ ∈ momentum_cone((fst(I₂) + δ, snd(I₂) - δ))",
			"(λi:num. ξ(i) + ζ(i)) ∉ momentum_cone(J)",
		},
		Conclusion: "&2 * δ * «radius» < «offset» * |ξ(1) - ζ(1)|",
		Abbrev: Abbrev{
			{Name: "ray", Text: "λs:real. λi:num. COND(i = 0, s, COND(i = 1, &1, &0))"},
			{Name: "radius", Text: "ξ(1) + ζ(1)"},
			{Name: "offset", Text: "fst(I₂) - fst(I₁)"},
		},
	},
		func(
			a *Argument,
			I1, I2, J *Expr[Prod[Real, Real]],
			δ *Expr[Real],
			ξ, ζ *Arrow[Nat, Real],
			width, leftOrder, equalWidths, equalRadii, first, second, missed Fact,
		) {
			averages := a.Have(
				"the mean of any two input slopes belongs to the output sector",
				Statement{
					Binders:    "∀s t:real.",
					Hypotheses: []string{"fst(I₁) ≤ s", "s ≤ snd(I₁)", "fst(I₂) ≤ t", "t ≤ snd(I₂)"},
					Conclusion: "&2 * fst(J) ≤ s + t ∧ s + t ≤ &2 * snd(J)",
				},
				Derive(func(b *Argument) {
					b.FixAs[Real]("s")
					b.FixAs[Real]("t")
					slopes := b.Assume()
					planar := b.Have(
						"every unit-radius ray lies in the plane",
						"∀u:real. «ray»(u) ∈ vec_plane",
						Derive(func(c *Argument) {
							c.FixAs[Real]("u")
							tail := c.Have(
								"the coordinates after the first two are zero",
								"∀i:num. 2 ≤ i ⇒ «ray»(u, i) = &0",
								Derive(func(d *Argument) {
									d.FixAs[Nat]()
									off := d.Assume()
									d.Show(
										"neither coordinate is selected",
										ByArith(off))
								}))
							c.Show(
								"the ray has dimension two",
								BySets(tail, vec_space.VecDef))
						}))
					rays := b.Have(
						"the unit rays at the chosen slopes lie in their respective cones",
						"«ray»(s) ∈ momentum_cone(I₁) ∧ «ray»(t) ∈ momentum_cone(I₂)",
						Simp(Fwd(MomentumConeDef)),
						ByArith(planar, slopes))
					sum := b.Have(
						"the radii agree, so the sum lies in the output cone",
						"(λi:num. «ray»(s, i) + «ray»(t, i)) ∈ momentum_cone(J)",
						ByArith(
							rays,
							equalRadii.At(b.TermAs[Fun[Nat, Real]]("«ray»(s)"), b.TermAs[Fun[Nat, Real]]("«ray»(t)"))))
					b.Show(
						"the sum has radius two",
						ByArith(b.Simplified(sum, Fwd(MomentumConeDef))))
				}))
			endpoints := a.Have(
				"pair the left endpoints and then the right endpoints",
				"&2 * fst(J) ≤ fst(I₁) + fst(I₂) ∧ snd(I₁) + snd(I₂) ≤ &2 * snd(J)",
				ByArith(
					equalWidths,
					width,
					averages.At(a.TermAs[Real]("fst(I₁)"), a.TermAs[Real]("fst(I₂)")),
					averages.At(a.TermAs[Real]("snd(I₁)"), a.TermAs[Real]("snd(I₂)"))))
			secondBounds := a.Simplified(second, Fwd(MomentumConeDef))
			firstBounds := a.Simplified(first, Fwd(MomentumConeDef))
			vectors := a.Have(
				"both momenta have only two coordinates",
				"vec⟨2⟩(&0, ξ) ∧ vec⟨2⟩(&0, ζ)",
				BySets(secondBounds, firstBounds))
			tail := a.Have(
				"the sum vanishes beyond the plane",
				"∀i:num. 2 ≤ i ⇒ ξ(i) + ζ(i) = &0",
				Derive(func(b *Argument) {
					b.FixAs[Nat]()
					off := b.Assume()
					b.Show(
						"both summands vanish",
						ByArith(off, vectors, vec_space.VecDef))
				}))
			close := a.SupposeNot()
			shift := a.Have(
				"the trim absorbs the slope shift in either direction",
				"«offset» * (ξ(1) - ζ(1)) ≤ &2 * δ * «radius» ∧ «offset» * (ζ(1) - ξ(1)) ≤ &2 * δ * «radius»",
				ByArith(close, leftOrder))
			bounds := a.Have(
				"the two endpoint bounds at the total radius enclose the horizontal sum",
				"&0 ≤ «radius» ∧ fst(J) * «radius» ≤ ξ(0) + ζ(0) ∧ ξ(0) + ζ(0) ≤ snd(J) * «radius»",
				ByArith(equalWidths, secondBounds, firstBounds, endpoints, shift, pairs.Fst, pairs.Snd))
			plane := a.Have(
				"the sum belongs to the plane",
				"(λi:num. ξ(i) + ζ(i)) ∈ vec_plane",
				BySets(tail, vec_space.VecDef))
			a.Show(
				"the sum would belong to the output cone",
				BySets(missed, plane, bounds, MomentumConeDef))
		}),
})}

// MomentumConeLineEnergy — a line raised by its left endpoint allowance
// lies below the tilted envelope. Outside the output window the averaged
// input energies suffice with the edge strips. A deficit forces both
// doubled radii close to the active interval, where one strip suffices.
var MomentumConeLineEnergy = momentumConeLineEnergyThm{family.Add(registry.ProofEntry{
	Name: "MomentumConeLineEnergy",
	Key:  "prop_8a3ec9a80052b569",
	Build: family.Theorem(Statement{
		Binders: "∀I₁ I₂ J:prod(real, real). " +
			"∀δ ρ h l u a b t s g:real. " +
			"∀E:(real → real). " +
			"∀ξ ζ:(num → real).",
		Hypotheses: []string{
			"fst(I₁) ≤ snd(I₁)",
			"fst(I₁) ≤ fst(I₂)",
			"snd(I₁) - fst(I₁) = snd(I₂) - fst(I₂)",
			"∀x y:(num → real). " +
				"    x ∈ momentum_cone(I₁) ∧ y ∈ momentum_cone(I₂) ∧ x(1) = y(1) ⇒ " +
				"    (λi:num. x(i) + y(i)) ∈ momentum_cone(J)",
			"ξ ∈ momentum_cone(I₁)",
			"ζ ∈ momentum_cone(I₂)",
			"&0 < h",
			"&0 < ρ",
			"&4 * ρ ≤ l",
			"ρ * «offset» ≤ δ * l",
			"l + ρ ≤ a",
			"a ≤ b",
			"b ≤ a + ρ",
			"b + ρ ≤ u",
			"&2 * h * u ≤ g * ρ",
			"∀x:real. &0 ≤ x ⇒ «L»(x) ≤ E(x) ∧ «L»(x) + g * (a - x) ≤ E(x) ∧ «L»(x) + g * (x - b) ≤ E(x)",
		},
		Conclusion: "«P» ≤ E(«R») + h * «R» ∧ " +
			"(¬((λi:num. ξ(i) + ζ(i)) ∈ momentum_cone(J) ∧ l < «R» ∧ «R» < u) ⇒ " +
			"    «P» ≤ E(«X») / &2 + «strip»(I₁, ξ) + E(«Y») / &2 + «strip»(I₂, ζ))",
		Abbrev: Abbrev{
			{Name: "L", Text: "λx:real. t * x - s"},
			{Name: "R", Text: "ξ(1) + ζ(1)"},
			{Name: "strip", Text: "λI:prod(real, real). λw:(num → real). " +
				"    COND(l < &4 * w(1) ∧ w(1) < u ∧ w ∉ momentum_cone((fst(I) + δ, snd(I) - δ)), " +
				"        &4 * h * w(1), " +
				"        &0)"},
			{Name: "offset", Text: "fst(I₂) - fst(I₁)"},
			{Name: "X", Text: "&2 * ξ(1)"},
			{Name: "Y", Text: "&2 * ζ(1)"},
			{Name: "T", Text: "E(«X») / &2 + E(«Y») / &2"},
			{Name: "P", Text: "«L»(«R») + h * a"},
		},
	},
		func(
			arg *Argument,
			I1, I2, J *Expr[Prod[Real, Real]],
			δ, ρ, h, l, u, a, b, t, s, g *Expr[Real],
			E *Arrow[Real, Real],
			ξ, ζ *Arrow[Nat, Real],
			width, leftOrder, equalWidths, equalRadii, first, second Fact,
			positive, mesh, scale, trim, left, ordered, narrow, right, jump, envelope Fact,
		) {
			radii := arg.Have(
				"both input radii are nonnegative",
				"&0 ≤ ξ(1) ∧ &0 ≤ ζ(1)",
				BySets(second, first, MomentumConeDef))
			span := arg.Have(
				"the upper radius is at least six mesh widths",
				"&6 * ρ ≤ u",
				ByArith(scale, left, ordered, right))
			slope := arg.Have(
				"the jump dominates the tilt",
				"h ≤ g",
				ByArith(jump, span, mesh, positive))
			tilt := arg.Have(
				"the line of slope t − h lies between the line and its left neighbor",
				"∀x:real. &0 ≤ x ⇒ «L»(x) + h * a ≤ E(x) + h * x",
				Derive(func(c *Argument) {
					x := c.FixAs[Real]("x")
					nonneg := c.Assume()
					c.Show(
						"the slope change is at most the jump",
						ByArith(envelope.At(x), slope, nonneg, positive))
				}))
			arg.Show(
				"compare the output and input energies",
				SplitConj(
					Case(
						"evaluate the tilted bound at the total radius",
						ByArith(tilt.At(arg.TermAs[Real]("«R»")), radii)),
					Case(
						"outside the output window the strips cover any deficit",
						Derive(func(c *Argument) {
							inactive := c.Assume()
							x := c.TermAs[Real]("«X»")
							y := c.TermAs[Real]("«Y»")
							deficit := c.Unless(
								c.TermAs[Bool]("«P» ≤ «T»"),
								"the mean energy alone suffices",
								Given(func(d *Argument, enough Fact) {
									strips := d.Have(
										"the strips only add energy",
										"&0 ≤ «strip»(I₁, ξ) ∧ &0 ≤ «strip»(I₂, ζ)",
										ByArith(positive, radii))
									d.Show(
										"add both strips",
										ByArith(enough, strips))
								}))
							near := c.Have(
								"one doubled radius a mesh width beyond either endpoint would already cover the deficit",
								"a - ρ < «X» ∧ «X» < b + ρ ∧ a - ρ < «Y» ∧ «Y» < b + ρ",
								ByArith(
									deficit,
									radii,
									envelope.At(x),
									envelope.At(y),
									ordered,
									slope,
									right,
									jump,
									positive,
									mesh))
							band := c.Have(
								"the mean lies inside the band and the input radii are close",
								"l < «R» ∧ «R» < u ∧ |ξ(1) - ζ(1)| < &2 * ρ",
								ByArith(near, narrow, right, left, mesh))
							edge := c.Unless(
								c.TermAs[Bool](
									"ξ ∈ momentum_cone((fst(I₁) + δ, snd(I₁) - δ)) ∧ ζ ∈ momentum_cone((fst(I₂) + δ, snd(I₂) - δ))"),
								"two interior momenta would force a larger gap",
								Given(func(d *Argument, interior Fact) {
									missed := d.Have(
										"the sum misses the output cone",
										"(λi:num. ξ(i) + ζ(i)) ∉ momentum_cone(J)",
										By(inactive, band))
									gap := d.Have(
										"interior separation gives a lower bound on the radial gap",
										"&2 * δ * «R» < «offset» * |ξ(1) - ζ(1)|",
										By(
											width,
											leftOrder,
											equalWidths,
											equalRadii,
											interior,
											missed,
											MomentumConeInteriorSeparation.At(I1, I2, J, δ, ξ, ζ)))
									signs := d.Have(
										"the sector offset and trim are nonnegative",
										"&0 ≤ «offset» ∧ &0 ≤ δ",
										ByArith(trim, scale, mesh, leftOrder))
									d.Show(
										"the trim absorbs every gap of this size",
										ByArith(gap, signs, band, trim))
								}))
							cover := c.Have(
								"either active strip supplies the entire tilt",
								"h * «R» ≤ «strip»(I₁, ξ) + «strip»(I₂, ζ)",
								ByArith(edge, scale, positive, radii, band))
							c.Show(
								"average the tilted bounds at the doubled radii",
								ByArith(cover, radii, tilt.At(x), tilt.At(y)))
						}))))
		}),
})}
