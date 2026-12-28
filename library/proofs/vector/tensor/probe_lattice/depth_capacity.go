package probe_lattice

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_probe"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/plane_sector"
	"github.com/euc-ai/xugo/library/registry"
)

// ProbeDepthCapacity computes the capacity of a tap over an arbitrary depth
// floor. Both depths can be negative, and no ordering is required.
var ProbeDepthCapacity = probeDepthCapacityThm{family.Add(registry.ProofEntry{
	Name: "ProbeDepthCapacity",
	Key:  "prop_2bc53fe0a1d0ac15",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀X:group_ops(num). " +
			"∀I:prod(real, real). " +
			"∀a b:real.",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"abelian_group_on(X)",
			"finite(X.carrier)",
			"fst(I) < snd(I)",
		},
		Conclusion: "probe_capacity(K, p, probe_tap(K, X, I, depth_site(b)), depth_site(a)) = " +
			"(b - a) * sector_width(I, {depth_site(&1)}) * log(&card(X.carrier))",
	},
		func(
			arg *Argument,
			K *Expr[FieldOps[A]],
			ν *Arrow[A, Real],
			p *Arrow[SiteTensor[A, Fun[Nat, Real]], Real],
			X *Expr[GroupOps[Nat]],
			I *Expr[Prod[Real, Real]],
			a, b *Expr[Real],
			functional, abelian, finiteGroup, sector Fact,
		) {
			unit := arg.TermAs[Fun[Nat, Real]]("depth_site(&1)")
			length := arg.Have(
				"A depth tap has length proportional to its signed depth",
				"∀t:real. "+
					"    probe_length(K, p, probe_tap(K, X, I, depth_site(t))) = "+
					"    t * sector_width(I, {depth_site(&1)}) * log(&card(X.carrier))",
				Derive(func(c *Argument) {
					t := c.FixAs[Real]("t")
					vertical := c.Have(
						"Each site scales from unit depth",
						"(λi:num. t * depth_site(&1, i)) = depth_site(t)",
						Funext(),
						Unfold(plane_sector.DepthSiteDef),
						ByArith())
					width := c.Have(
						"Singleton width scales by the same signed factor",
						"sector_width(I, {depth_site(t)}) = t * sector_width(I, {depth_site(&1)})",
						ByArith(sector, vertical, plane_sector.SectorWidthPointScale.At(I, t, unit)))
					c.Show(
						"Use the length formula at that site",
						ByArith(
							functional,
							abelian,
							finiteGroup,
							sector,
							width,
							plane_sector.DepthSiteInPlane.At(t),
							cone_probe.ProbeTapOn.At(K, ν, p, X, I, c.TermAs[Fun[Nat, Real]]("depth_site(t)"))))
				}))
			site := arg.TermAs[Fun[Nat, Real]]("depth_site(b)")
			tap := arg.TermAs[ConeProbe[A]]("probe_tap(K, X, I, depth_site(b))")
			port := arg.Have(
				"The floor uses the same group and sector",
				"probe_tap(K, X, I, depth_site(b)).group(0) = X ∧ "+
					"probe_tap(K, X, I, depth_site(b)).context.sector(0) = I",
				By(
					functional,
					abelian,
					finiteGroup,
					sector,
					plane_sector.DepthSiteInPlane.At(b),
					cone_probe.ProbeTapOn.At(K, ν, p, X, I, site),
					cone_probe.ProbeOn.At(K, ν, X, I, tap)))
			arg.Show(
				"Subtract the length at the floor from the requested length",
				ByArith(
					port,
					length.At(a),
					length.At(b),
					ProbeCapacityDef.At(K, p, tap, arg.TermAs[Fun[Nat, Real]]("depth_site(a)"))))
		}),
})}
