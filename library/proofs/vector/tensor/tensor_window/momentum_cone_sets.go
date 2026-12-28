// momentum_cone_sets.go — two facts about the cone of a sector: the
// cone of a sector within another lies in the cone of the latter, and the
// band of a cone between two radii is a Borel set of the plane.

package tensor_window

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/measure/measurable_function"
	"github.com/euc-ai/xugo/library/proofs/measure/product_coordinates/product_coordinates"
	"github.com/euc-ai/xugo/library/proofs/real/real_order_ring"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/sigma_algebra"
	"github.com/euc-ai/xugo/library/proofs/vector/euclidean"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/plane_sector"
	"github.com/euc-ai/xugo/library/registry"
)

// MomentumConeWithin — the cone of a sector within another sector lies in the
// cone of the latter: a momentum of the inner cone has a nonnegative radius,
// and scaling the two slope bounds by the radius widens them to the outer
// sector's.
var MomentumConeWithin = momentumConeWithinThm{family.Add(registry.ProofEntry{
	Name: "MomentumConeWithin",
	Key:  "prop_f5a50b2f93185a3d",
	Build: family.Theorem(Statement{
		Binders: "∀J I:prod(real, real).",
		Hypotheses: []string{
			"sector_within(J, I)",
		},
		Conclusion: "momentum_cone(J) ⊆ momentum_cone(I)",
	}, func(arg *Argument, J, I *Expr[Prod[Real, Real]], within Fact) {
		slopes := arg.Conjuncts(
			arg.Unfolded(within, plane_sector.SectorWithinDef),
			"the lower slope of I is at most that of J",
			"the upper slope of J is at most that of I")
		arg.Show(
			"a momentum of the cone of J lies in the cone of I, its radius scaling both slope bounds",
			Unfold(MomentumConeDef),
			Unfold(set_basic.SubsetDef),
			Derive(func(b *Argument) {
				b.FixAs[Fun[Nat, Real]]("ξ")
				inJ := b.Assume()
				radius := b.TermAs[Real]("ξ(1)")
				b.Show(
					"the slope bounds of J at the radius imply those of I",
					ByArith(
						inJ,
						slopes[0],
						slopes[1],
						real_order_ring.LessEqMulRight.At(b.TermAs[Real]("fst(I)"), b.TermAs[Real]("fst(J)"), radius),
						real_order_ring.LessEqMulRight.At(b.TermAs[Real]("snd(J)"), b.TermAs[Real]("snd(I)"), radius)))
			}))
	}),
})}

// MomentumConeBandBorel — the band of the cone of a sector between two radii
// is a Borel set of the plane: it is the meet of five half-planes, where the
// radius is nonnegative, at least the lower radius, at most the upper one, and
// where each slope bound of the sector holds, and each is the set where a
// measurable linear functional of the coordinates is at least or at most a
// constant, in the σ-algebra of the Borel sets of the plane.
var MomentumConeBandBorel = momentumConeBandBorelThm{family.Add(registry.ProofEntry{
	Name: "MomentumConeBandBorel",
	Key:  "prop_4c103cebab3bb8e0",
	Build: family.Theorem(
		Statement{
			Binders: "∀I:prod(real, real). ∀l u:real.",
			Conclusion: "{ξ:num → real | ξ ∈ momentum_cone(I) ∧ l ≤ ξ(1) ∧ ξ(1) ≤ u} ∈ " +
				"borel_sets(euclidean_topology(2))",
			Abbrev: Abbrev{
				{Name: "radius nonnegative", Text: "{ξ:num → real | ξ ∈ vec_plane ∧ &0 ≤ ξ(1)}"},
				{Name: "radius above", Text: "{ξ:num → real | ξ ∈ vec_plane ∧ l ≤ ξ(1)}"},
				{Name: "radius below", Text: "{ξ:num → real | ξ ∈ vec_plane ∧ ξ(1) ≤ u}"},
				{Name: "right of lower", Text: "{ξ:num → real | ξ ∈ vec_plane ∧ &0 ≤ ξ(0) + -fst(I) * ξ(1)}"},
				{Name: "left of upper", Text: "{ξ:num → real | ξ ∈ vec_plane ∧ &0 ≤ snd(I) * ξ(1) + -ξ(0)}"},
			},
		},
		func(arg *Argument, I *Expr[Prod[Real, Real]], l, u *Expr[Real]) {
			type momentum = Fun[Nat, Real]
			plane := arg.TermAs[Set[momentum]]("vec_plane")
			borel := arg.TermAs[Set[Set[momentum]]]("borel_sets(euclidean_topology(2))")
			two := arg.TermAs[Nat]("2")
			abscissa := arg.TermAs[Fun[momentum, Real]]("λξ:(num → real). ξ(0)")
			radius := arg.TermAs[Fun[momentum, Real]]("λξ:(num → real). ξ(1)")
			lowerSide := arg.TermAs[Fun[momentum, Real]]("λξ:(num → real). ξ(0) + -fst(I) * ξ(1)")
			upperSide := arg.TermAs[Fun[momentum, Real]]("λξ:(num → real). snd(I) * ξ(1) + -ξ(0)")
			sigma := arg.Have(
				"the Borel sets of the plane form a σ-algebra on it",
				"sigma_algebra_on(vec_plane, borel_sets(euclidean_topology(2)))",
				By(product_coordinates.BorelSetsSigmaAlgebra.At(two), euclidean.VecPlaneDef))
			coordinates := arg.Have(
				"the two coordinates are measurable on the plane",
				"real_measurable(vec_plane, borel_sets(euclidean_topology(2)), λξ:(num → real). ξ(0)) ∧ "+
					"real_measurable(vec_plane, borel_sets(euclidean_topology(2)), λξ:(num → real). ξ(1))",
				By(
					product_coordinates.CoordinateMeasurable.At(two, arg.TermAs[Nat]("0")),
					product_coordinates.CoordinateMeasurable.At(two, arg.TermAs[Nat]("1")),
					euclidean.VecPlaneDef))
			sides := arg.Have(
				"so are the two linear functionals that measure a momentum against the sides of the cone",
				"real_measurable(vec_plane, "+
					"    borel_sets(euclidean_topology(2)), "+
					"    λξ:(num → real). ξ(0) + -fst(I) * ξ(1)) ∧ "+
					"real_measurable(vec_plane, "+
					"    borel_sets(euclidean_topology(2)), "+
					"    λξ:(num → real). snd(I) * ξ(1) + -ξ(0))",
				By(
					sigma,
					coordinates,
					measurable_function.RealMeasurableScale.At(plane, borel, radius, arg.TermAs[Real]("-fst(I)")),
					measurable_function.RealMeasurableAdd.At(
						plane,
						borel,
						abscissa,
						arg.TermAs[Fun[momentum, Real]]("λξ:(num → real). -fst(I) * ξ(1)")),
					measurable_function.RealMeasurableScale.At(plane, borel, radius, arg.TermAs[Real]("snd(I)")),
					measurable_function.RealMeasurableNeg.At(plane, borel, abscissa),
					measurable_function.RealMeasurableAdd.At(
						plane,
						borel,
						arg.TermAs[Fun[momentum, Real]]("λξ:(num → real). snd(I) * ξ(1)"),
						arg.TermAs[Fun[momentum, Real]]("λξ:(num → real). -ξ(0)"))))
			halfPlanes := arg.Have(
				"the five half-planes cutting out the band are Borel, each "+
					"where a measurable function is at least or at most a constant",
				"«radius nonnegative» ∈ borel_sets(euclidean_topology(2)) ∧ "+
					"«radius above» ∈ borel_sets(euclidean_topology(2)) ∧ "+
					"«radius below» ∈ borel_sets(euclidean_topology(2)) ∧ "+
					"«right of lower» ∈ borel_sets(euclidean_topology(2)) ∧ "+
					"«left of upper» ∈ borel_sets(euclidean_topology(2))",
				By(
					sigma,
					coordinates,
					sides,
					measurable_function.RealMeasurableAtLeast.At(plane, borel, radius, arg.TermAs[Real]("&0")),
					measurable_function.RealMeasurableAtLeast.At(plane, borel, radius, l),
					measurable_function.RealMeasurableAtMost.At(plane, borel, radius, u),
					measurable_function.RealMeasurableAtLeast.At(plane, borel, lowerSide, arg.TermAs[Real]("&0")),
					measurable_function.RealMeasurableAtLeast.At(plane, borel, upperSide, arg.TermAs[Real]("&0"))))
			meet := arg.Have(
				"so is their meet",
				"«radius nonnegative» ∩ «radius above» ∩ «radius below» ∩ «right of lower» ∩ «left of upper» ∈ "+
					"borel_sets(euclidean_topology(2))",
				By(sigma, halfPlanes, sigma_algebra.SigmaFiniteOperations.At(plane, borel)))
			band := arg.Have(
				"the band is that meet: a momentum of the cone has "+
					"a nonnegative radius and lies between the two sides",
				"{ξ:num → real | ξ ∈ momentum_cone(I) ∧ l ≤ ξ(1) ∧ ξ(1) ≤ u} = "+
					"«radius nonnegative» ∩ «radius above» ∩ «radius below» ∩ «right of lower» ∩ «left of upper»",
				Unfold(MomentumConeDef),
				Simp(Fwd(set_basic.Extension), Fwd(set_basic.InInter)),
				Derive(func(b *Argument) {
					b.FixAs[momentum]("ξ")
					b.Iff()
					b.Forward(
						"a momentum of the band lies in each half-plane",
						func(c *Argument, inBand Fact) {
							c.Show(
								"its radius and its two sides are as the half-planes ask",
								ByArith(inBand))
						})
					b.Backward(
						"a momentum of every half-plane lies in the band",
						func(c *Argument, inMeet Fact) {
							c.Show(
								"it lies in the cone, with its radius between the two radii",
								ByArith(inMeet))
						})
				}))
			arg.Show(
				"so the band is a Borel set of the plane",
				By(band, meet))
		}),
})}
