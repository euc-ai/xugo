package wire_geometry

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/real/real_order_field"
	"github.com/euc-ai/xugo/library/proofs/real/real_order_ring"
	"github.com/euc-ai/xugo/library/proofs/real/real_pow"
	"github.com/euc-ai/xugo/library/proofs/real/real_ring"
	"github.com/euc-ai/xugo/library/proofs/real/real_sgn_abs"
	"github.com/euc-ai/xugo/library/proofs/real/real_sqrt"
	"github.com/euc-ai/xugo/library/proofs/real/real_sup_inf"
	"github.com/euc-ai/xugo/library/proofs/real/real_topology"
	"github.com/euc-ai/xugo/library/proofs/topology/complete_metric"
	"github.com/euc-ai/xugo/library/proofs/topology/metric_space"
	"github.com/euc-ai/xugo/library/proofs/topology/real_valued"
	"github.com/euc-ai/xugo/library/registry"
)

// SeminormAbsoluteHomogeneity — an even function on the plane that scales with every
// factor t ∈ [0, 1] scales with every real factor by |t|: a factor r > 1 is undone by the
// contraction 1/r, and a negative factor is its absolute value after the sign is flipped.
var SeminormAbsoluteHomogeneity = seminormAbsoluteHomogeneityThm{family.Add(registry.ProofEntry{
	Name: "SeminormAbsoluteHomogeneity",
	Key:  "prop_a13ebc526337e31a",
	Build: family.Theorem(Statement{
		Binders: "∀N:(real → real → real). ∀x y t:real.",
		Hypotheses: []string{
			"∀a b:real. N(-a, -b) = N(a, b)",
			"∀a b s:real. &0 ≤ s ∧ s ≤ &1 ⇒ N(s * a, s * b) = s * N(a, b)",
		},
		Conclusion: "N(t * x, t * y) = |t| * N(x, y)",
	}, func(a *Argument, N *Arrow2[Real, Real, Real], even, contracting Fact, x, y, t *Expr[Real]) {
		scaling := a.Have(
			"N scales with every nonnegative factor",
			"∀a b r:real. &0 ≤ r ⇒ N(r * a, r * b) = r * N(a, b)",
			Derive(func(b *Argument) {
				first := b.FixAs[Real]()
				second := b.FixAs[Real]()
				r := b.FixAs[Real]()
				nonneg := b.Assume()
				b.Cases(b.TermAs[Bool]("r ≤ &1"))
				b.When(
					"a factor r ≤ 1 is a contraction",
					func(c *Argument, small Fact) {
						c.Show(
							"N scales with a contraction",
							By(contracting.At(first, second, r), small, nonneg),
						)
					})
				b.Otherwise(
					"a factor r > 1 is undone by the contraction 1/r",
					func(c *Argument, large Fact) {
						positive := c.Have(
							"r is positive",
							"&0 < r",
							ByArith(large),
						)
						inverse := c.Have(
							"1/r lies in [0, 1]",
							"&0 ≤ &1 / r ∧ &1 / r ≤ &1",
							ByArith(
								positive,
								large,
								real_order_field.DivPos.At(c.TermAs[Real]("&1"), r),
								real_order_field.LessEqDivMulRight.At(c.TermAs[Real]("&1"), c.TermAs[Real]("&1"), r)),
						)
						cancel := c.Have(
							"(1/r)·r = 1",
							"&1 / r * r = &1",
							ByArith(
								positive,
								real_order_field.EqDivMulLeft.At(c.TermAs[Real]("&1 / r"), c.TermAs[Real]("&1"), r)),
						)
						undone := c.Have(
							"contracting (r·a, r·b) by 1/r gives back (a, b)",
							"N(a, b) = &1 / r * N(r * a, r * b)",
							ByArith(
								contracting.At(c.TermAs[Real]("r * a"), c.TermAs[Real]("r * b"), c.TermAs[Real]("&1 / r")),
								inverse,
								cancel),
						)
						c.Show(
							"multiplying back by r",
							ByArith(Scaled(r, undone), Scaled(c.TermAs[Real]("N(r * a, r * b)"), cancel)),
						)
					})
			}),
		)
		a.Cases(a.TermAs[Bool]("&0 ≤ t"))
		a.When(
			"for t ≥ 0 the factor is |t| = t",
			func(b *Argument, nonneg Fact) {
				b.Show(
					"N scales with t",
					ByArith(scaling.At(x, y, t), nonneg, real_sgn_abs.AbsFixedIffNonneg.At(t)),
				)
			})
		a.Otherwise(
			"for t < 0 the factor is |t| = −t, N being even",
			func(b *Argument, negative Fact) {
				b.Show(
					"N scales with −t at (−t·x, −t·y), which N does not tell from (t·x, t·y)",
					ByArith(
						scaling.At(x, y, b.TermAs[Real]("-t")),
						negative,
						even.At(b.TermAs[Real]("t * x"), b.TermAs[Real]("t * y")),
						real_sgn_abs.AbsNegatedIffNonpos.At(t)),
				)
			})
	}),
})}

// ContactSupport — a seminorm on the plane below the Euclidean norm that touches it at a unit
// vector (u, v) is bounded below by the linear form u·p + v·q: were N(p, q) smaller, the
// point R·(u, v) far along the ray would be closer to (p, q) than N allows.
var ContactSupport = contactSupportThm{family.Add(registry.ProofEntry{
	Name: "ContactSupport",
	Key:  "prop_7cf8e7a13eadfadf",
	Build: family.Theorem(Statement{
		Binders: "∀N:(real → real → real). ∀u v p q:real.",
		Hypotheses: []string{
			"∀a b x y:real. N(a + x, b + y) ≤ N(a, b) + N(x, y)",
			"∀a b t:real. N(t * a, t * b) = |t| * N(a, b)",
			"∀a b:real. N(a, b) ≤ real_sqrt(a ^ 2 + b ^ 2)",
			"u ^ 2 + v ^ 2 = &1",
			"N(u, v) = &1",
		},
		Conclusion: "u * p + v * q ≤ N(p, q)",
	}, func(
		a *Argument,
		N *Arrow2[Real, Real, Real],
		subadditive, homogeneous, belowEuclid Fact,
		u, v, p, q *Expr[Real],
		unit, contact Fact,
	) {
		gap := a.SupposeNot()
		half := a.Have(
			"half the gap, e = (u·p + v·q − N(p, q))/2, is positive",
			"&0 < (u * p + v * q - N(p, q)) / &2",
			ByArith(gap),
		)
		M, far := a.ObtainAs[Real](
			"far along the ray of (u, v) the distance to (p, q) is within e of R − (u·p + v·q)",
			"∃M:real. ∀R:real. "+
				"    M ≤ R ⇒ "+
				"    real_sqrt((R * u - p) ^ 2 + (R * v - q) ^ 2) ≤ "+
				"    R - (u * p + v * q) + (u * p + v * q - N(p, q)) / &2",
			By(unit, half, At(FarPointDistance, u, v, p, q, a.TermAs[Real]("(u * p + v * q - N(p, q)) / &2"))),
		)
		R := a.TermAs[Real]("max(M, &1)")
		radius := a.Have(
			"R = max(M, 1) is nonnegative and past M",
			"&0 ≤ max(M, &1) ∧ M ≤ max(M, &1)",
			ByArith(real_sup_inf.RealMaxDef.At(M, a.TermAs[Real]("&1"))),
		)
		onRay := a.Have(
			"N(R·u, R·v) = R, since N(u, v) = 1",
			"N(max(M, &1) * u, max(M, &1) * v) = max(M, &1)",
			ByArith(homogeneous.At(u, v, R), radius, contact, real_sgn_abs.AbsFixedIffNonneg.At(R)),
		)
		triangle := a.Have(
			"by the triangle inequality, R ≤ N(R·u − p, R·v − q) + N(p, q)",
			"max(M, &1) ≤ N(max(M, &1) * u - p, max(M, &1) * v - q) + N(p, q)",
			ByArith(
				subadditive.At(a.TermAs[Real]("max(M, &1) * u - p"), a.TermAs[Real]("max(M, &1) * v - q"), p, q),
				onRay),
		)
		a.Show(
			"but N is at most the Euclidean distance, which falls short of that by e",
			ByArith(
				belowEuclid.At(a.TermAs[Real]("max(M, &1) * u - p"), a.TermAs[Real]("max(M, &1) * v - q")),
				far.At(R),
				triangle,
				half,
				radius),
		)
	}),
})}

// RankOneKernel — a seminorm on the plane, 1 at both coordinate vectors, that vanishes at
// some nonzero vector vanishes at (1, −c) for c = 1 or c = −1: the triangle inequality
// through the axes gives |a| = |b| for the null vector (a, b), so it lies on a diagonal.
var RankOneKernel = rankOneKernelThm{family.Add(registry.ProofEntry{
	Name: "RankOneKernel",
	Key:  "prop_b34e9ba30cafe581",
	Build: family.Theorem(Statement{
		Binders: "∀N:(real → real → real).",
		Hypotheses: []string{
			"∀a b x y:real. N(a + x, b + y) ≤ N(a, b) + N(x, y)",
			"∀a b t:real. N(t * a, t * b) = |t| * N(a, b)",
			"N(&1, &0) = &1",
			"N(&0, &1) = &1",
			"∃a b:real. (a ≠ &0 ∨ b ≠ &0) ∧ N(a, b) = &0",
		},
		Conclusion: "∃c:real. (c = -&1 ∨ c = &1) ∧ N(&1, -c) = &0",
	}, func(
		arg *Argument,
		N *Arrow2[Real, Real, Real],
		subadditive, homogeneous, firstUnit, secondUnit, degenerate Fact,
	) {
		a, b, kernel := arg.Unpack2As[Real, Real](degenerate, "a", "b")
		null := arg.Conjuncts(
			kernel,
			"the vector (a, b) is not zero",
			"N vanishes at it")
		zero := arg.TermAs[Real]("&0")
		one := arg.TermAs[Real]("&1")
		firstAxis := arg.Have(
			"N(a, 0) = |a|",
			"N(a, &0) = |a|",
			ByArith(homogeneous.At(one, zero, a), firstUnit),
		)
		firstAxisBack := arg.Have(
			"N(−a, 0) = |a|",
			"N(-a, &0) = |a|",
			ByArith(homogeneous.At(one, zero, arg.TermAs[Real]("-a")), firstUnit, real_sgn_abs.AbsEven.At(a)),
		)
		secondAxis := arg.Have(
			"N(0, b) = |b|",
			"N(&0, b) = |b|",
			ByArith(homogeneous.At(zero, one, b), secondUnit),
		)
		secondAxisBack := arg.Have(
			"N(0, −b) = |b|",
			"N(&0, -b) = |b|",
			ByArith(homogeneous.At(zero, one, arg.TermAs[Real]("-b")), secondUnit, real_sgn_abs.AbsEven.At(b)),
		)
		firstBelow := arg.Have(
			"|a| ≤ |b|: (a, 0) is (a, b) plus (0, −b)",
			"|a| ≤ |b|",
			ByArith(subadditive.At(a, b, zero, arg.TermAs[Real]("-b")), null[1], firstAxis, secondAxisBack),
		)
		secondBelow := arg.Have(
			"|b| ≤ |a|: (0, b) is (a, b) plus (−a, 0)",
			"|b| ≤ |a|",
			ByArith(subadditive.At(a, b, arg.TermAs[Real]("-a"), zero), null[1], secondAxis, firstAxisBack),
		)
		equal := arg.Have(
			"so |a| = |b|",
			"|a| = |b|",
			ByArith(firstBelow, secondBelow),
		)
		nonzero := arg.Have(
			"and a ≠ 0, since (a, b) is not zero",
			"a ≠ &0",
			ByArith(equal, null[0], real_sgn_abs.AbsVanishes.At(a), real_sgn_abs.AbsVanishes.At(b)),
		)
		diagonal := arg.Have(
			"the null vector lies on a diagonal",
			"b = a ∨ b = -a",
			ByArith(equal, real_sgn_abs.RealAbsDef.At(a), real_sgn_abs.RealAbsDef.At(b)),
		)
		arg.Show(
			"either diagonal gives the sign c",
			diagonal.SplitDisj(
				LeftHolds(
					"on the diagonal b = a, N vanishes at (1, 1), and c = −1",
					Given(func(c *Argument, same Fact) {
						scaled := c.Have(
							"|a|·N(1, 1) = N(a, b) = 0",
							"|a| * N(&1, &1) = &0",
							ByArith(homogeneous.At(one, one, a), same, null[1]),
						)
						c.Take(c.TermAs[Real]("-&1"))
						c.Show(
							"a is not zero, so N(1, 1) = 0",
							ByArith(
								scaled,
								nonzero,
								real_sgn_abs.AbsVanishes.At(a),
								real_ring.MulEqZero.At(c.TermAs[Real]("|a|"), c.TermAs[Real]("N(&1, &1)"))),
						)
					}),
				),
				RightHolds(
					"on the diagonal b = −a, N vanishes at (1, −1), and c = 1",
					Given(func(c *Argument, opposite Fact) {
						scaled := c.Have(
							"|a|·N(1, −1) = N(a, b) = 0",
							"|a| * N(&1, -&1) = &0",
							ByArith(homogeneous.At(one, c.TermAs[Real]("-&1"), a), opposite, null[1]),
						)
						c.Take(one)
						c.Show(
							"a is not zero, so N(1, −1) = 0",
							ByArith(
								scaled,
								nonzero,
								real_sgn_abs.AbsVanishes.At(a),
								real_ring.MulEqZero.At(c.TermAs[Real]("|a|"), c.TermAs[Real]("N(&1, -&1)"))),
						)
					}),
				),
			),
		)
	}),
})}

// RankOneSeminormSquare — a seminorm on the plane, 1 at (1, 0), that vanishes at (1, −c)
// for c = ±1 is N(x, −y) = |x − c·y|, whose square is x² + y² − 2xyc: the null vector
// moves (x, −y) to (x − c·y, 0) at no cost in either direction.
var RankOneSeminormSquare = rankOneSeminormSquareThm{family.Add(registry.ProofEntry{
	Name: "RankOneSeminormSquare",
	Key:  "prop_90a94d72dc96c366",
	Build: family.Theorem(Statement{
		Binders: "∀N:(real → real → real). ∀c x y:real.",
		Hypotheses: []string{
			"∀a b u v:real. N(a + u, b + v) ≤ N(a, b) + N(u, v)",
			"∀a b t:real. N(t * a, t * b) = |t| * N(a, b)",
			"N(&1, &0) = &1",
			"c = -&1 ∨ c = &1",
			"N(&1, -c) = &0",
		},
		Conclusion: "N(x, -y) ^ 2 = x ^ 2 + y ^ 2 - &2 * x * y * c",
	}, func(
		a *Argument,
		N *Arrow2[Real, Real, Real],
		subadditive, homogeneous, firstUnit Fact,
		c *Expr[Real],
		sign, null Fact,
		x, y *Expr[Real],
	) {
		square := a.Have(
			"c² = 1",
			"c * c = &1",
			ByArith(sign),
		)
		along := a.Have(
			"(c·y)·(−c) = −y",
			"c * y * -c = -y",
			ByArith(square),
		)
		nullForward := a.Have(
			"N vanishes at (c·y, −y), a multiple of (1, −c)",
			"N(c * y, -y) = &0",
			ByArith(
				homogeneous.At(a.TermAs[Real]("&1"), a.TermAs[Real]("-c"), a.TermAs[Real]("c * y")),
				along,
				null),
		)
		against := a.Have(
			"(−c·y)·(−c) = y",
			"-(c * y) * -c = y",
			ByArith(square),
		)
		nullBackward := a.Have(
			"and at (−c·y, y)",
			"N(-(c * y), y) = &0",
			ByArith(
				homogeneous.At(a.TermAs[Real]("&1"), a.TermAs[Real]("-c"), a.TermAs[Real]("-(c * y)")),
				against,
				null),
		)
		upper := a.Have(
			"N(x, −y) ≤ N(x − c·y, 0) + N(c·y, −y)",
			"N(x, -y) ≤ N(x - c * y, &0)",
			ByArith(
				subadditive.At(
					a.TermAs[Real]("x - c * y"),
					a.TermAs[Real]("&0"),
					a.TermAs[Real]("c * y"),
					a.TermAs[Real]("-y")),
				nullForward),
		)
		lower := a.Have(
			"N(x − c·y, 0) ≤ N(x, −y) + N(−c·y, y)",
			"N(x - c * y, &0) ≤ N(x, -y)",
			ByArith(subadditive.At(x, a.TermAs[Real]("-y"), a.TermAs[Real]("-(c * y)"), y), nullBackward),
		)
		axis := a.Have(
			"N(x − c·y, 0) = |x − c·y|",
			"N(x - c * y, &0) = |x - c * y|",
			ByArith(
				homogeneous.At(a.TermAs[Real]("&1"), a.TermAs[Real]("&0"), a.TermAs[Real]("x - c * y")),
				firstUnit),
		)
		value := a.Have(
			"so N(x, −y) = |x − c·y|",
			"N(x, -y) = |x - c * y|",
			ByArith(upper, lower, axis),
		)
		a.Show(
			"and its square is x² − 2xyc + c²y² with c² = 1",
			ByArith(
				Scaled(a.TermAs[Real]("y ^ 2"), square),
				value,
				real_pow.SquareOfAbs.At(a.TermAs[Real]("x - c * y"))),
		)
	}),
})}

// SeminormLipschitz — a seminorm on the plane, 1 at both coordinate vectors, moves by at most
// the sum of the coordinate distances: N(a, b) − N(c, e) ≤ N(a − c, b − e) by the triangle
// inequality, and the difference vector is the sum of its two axis parts.
var SeminormLipschitz = seminormLipschitzThm{family.Add(registry.ProofEntry{
	Name: "SeminormLipschitz",
	Key:  "prop_9bda787681ba35a1",
	Build: family.Theorem(Statement{
		Binders: "∀N:(real → real → real). ∀a b c e:real.",
		Hypotheses: []string{
			"∀p q x y:real. N(p + x, q + y) ≤ N(p, q) + N(x, y)",
			"∀p q t:real. N(t * p, t * q) = |t| * N(p, q)",
			"N(&1, &0) = &1",
			"N(&0, &1) = &1",
		},
		Conclusion: "|N(a, b) - N(c, e)| ≤ |a - c| + |b - e|",
	}, func(
		arg *Argument,
		N *Arrow2[Real, Real, Real],
		subadditive, homogeneous, firstUnit, secondUnit Fact,
		a, b, c, e *Expr[Real],
	) {
		zero := arg.TermAs[Real]("&0")
		one := arg.TermAs[Real]("&1")
		axes := arg.Have(
			"N measures the axis parts (a − c, 0) and (0, b − e) by their absolute values",
			"N(a - c, &0) = |a - c| ∧ N(&0, b - e) = |b - e|",
			ByArith(
				homogeneous.At(one, zero, arg.TermAs[Real]("a - c")),
				homogeneous.At(zero, one, arg.TermAs[Real]("b - e")),
				firstUnit,
				secondUnit),
		)
		difference := arg.Have(
			"so N(a − c, b − e) is at most |a − c| + |b − e|",
			"N(a - c, b - e) ≤ |a - c| + |b - e|",
			ByArith(subadditive.At(arg.TermAs[Real]("a - c"), zero, zero, arg.TermAs[Real]("b - e")), axes),
		)
		forward := arg.Have(
			"N(a, b) − N(c, e) ≤ N(a − c, b − e), by the triangle inequality",
			"N(a, b) - N(c, e) ≤ |a - c| + |b - e|",
			ByArith(subadditive.At(arg.TermAs[Real]("a - c"), arg.TermAs[Real]("b - e"), c, e), difference),
		)
		axesBack := arg.Have(
			"likewise N measures (c − a, 0) and (0, e − b) by their absolute values",
			"N(c - a, &0) = |c - a| ∧ N(&0, e - b) = |e - b|",
			ByArith(
				homogeneous.At(one, zero, arg.TermAs[Real]("c - a")),
				homogeneous.At(zero, one, arg.TermAs[Real]("e - b")),
				firstUnit,
				secondUnit),
		)
		differenceBack := arg.Have(
			"so N(c − a, e − b) is at most |a − c| + |b − e|",
			"N(c - a, e - b) ≤ |a - c| + |b - e|",
			ByArith(
				subadditive.At(arg.TermAs[Real]("c - a"), zero, zero, arg.TermAs[Real]("e - b")),
				axesBack,
				real_sgn_abs.AbsSubComm.At(a, c),
				real_sgn_abs.AbsSubComm.At(b, e)),
		)
		backward := arg.Have(
			"N(c, e) − N(a, b) ≤ N(c − a, e − b), by the triangle inequality",
			"N(c, e) - N(a, b) ≤ |a - c| + |b - e|",
			ByArith(subadditive.At(arg.TermAs[Real]("c - a"), arg.TermAs[Real]("e - b"), a, b), differenceBack),
		)
		arg.Show(
			"both differences are bounded, so their absolute value is",
			ByArith(
				forward,
				backward,
				real_sgn_abs.AbsBounds.At(
					arg.TermAs[Real]("N(a, b) - N(c, e)"), arg.TermAs[Real]("|a - c| + |b - e|"))),
		)
	}),
})}

// SeminormContinuous — a seminorm on the plane, 1 at both coordinate vectors, is continuous on
// ℝ × ℝ: by SeminormLipschitz it is 2-Lipschitz for the maximum of the coordinate distances,
// whose metric topology is the product topology.
var SeminormContinuous = seminormContinuousThm{family.Add(registry.ProofEntry{
	Name: "SeminormContinuous",
	Key:  "prop_fb390b66659d0c3b",
	Build: family.Theorem(Statement{
		Binders: "∀N:(real → real → real).",
		Hypotheses: []string{
			"∀a b x y:real. N(a + x, b + y) ≤ N(a, b) + N(x, y)",
			"∀a b t:real. N(t * a, t * b) = |t| * N(a, b)",
			"N(&1, &0) = &1",
			"N(&0, &1) = &1",
		},
		Conclusion: "continuous_map(product_topology(real_topology, real_topology), " +
			"    real_topology, " +
			"    λp:prod(real, real). N(fst(p), snd(p)))",
	}, func(
		a *Argument,
		N *Arrow2[Real, Real, Real],
		subadditive, homogeneous, firstUnit, secondUnit Fact,
	) {
		line := a.TermAs[Set[Real]]("𝕌")
		dist := a.TermAs[Fun2[Real, Real, Real]]("real_dist")
		lipschitz := a.Have(
			"N is Lipschitz with constant 2 for the product of the distances on the line",
			"lipschitz_map(set_cross(𝕌, 𝕌), "+
				"    product_metric(dist, dist), "+
				"    𝕌, "+
				"    dist, "+
				"    λp:prod(real, real). N(fst(p), snd(p)))",
			Unfold(complete_metric.LipschitzMap),
			SplitConj(
				Case(
					"N takes the plane into the line",
					BySets(),
				),
				Case(
					"|N(p) − N(q)| is at most the sum of the coordinate distances, at most twice their maximum",
					Witness(a.TermAs[Real]("&2")),
					Derive(func(b *Argument) {
						p := b.FixAs[Prod[Real, Real]]("p")
						q := b.FixAs[Prod[Real, Real]]("q")
						b.Assume()
						p1 := b.TermAs[Real]("fst(p)")
						p2 := b.TermAs[Real]("snd(p)")
						q1 := b.TermAs[Real]("fst(q)")
						q2 := b.TermAs[Real]("snd(q)")
						b.Show(
							"the product metric is the larger coordinate distance",
							ByArith(
								subadditive,
								homogeneous,
								secondUnit,
								firstUnit,
								At(SeminormLipschitz, N, p1, p2, q1, q2),
								metric_space.ProductMetricDef.At(dist, dist, p, q),
								real_sgn_abs.RealDistDef.At(p1, q1),
								real_sgn_abs.RealDistDef.At(p2, q2),
								real_sgn_abs.RealDistDef.At(
									b.TermAs[Real]("N(fst(p), snd(p))"), b.TermAs[Real]("N(fst(q), snd(q))")),
								real_sup_inf.RealMaxDef.At(
									b.TermAs[Real]("|fst(p) - fst(q)|"), b.TermAs[Real]("|snd(p) - snd(q)|"))),
						)
					}),
				),
			),
		)
		planeMetric := a.Have(
			"the product of the distances is a metric on the plane",
			"metric_space(set_cross(𝕌, 𝕌), product_metric(real_dist, real_dist))",
			By(metric_space.ProductMetric.At(line, dist, line, dist), real_topology.RealMetric),
		)
		uniform := a.Have(
			"so N is uniformly continuous",
			"uniformly_continuous_map(set_cross(𝕌, 𝕌), "+
				"    product_metric(dist, dist), "+
				"    𝕌, "+
				"    dist, "+
				"    λp:prod(real, real). N(fst(p), snd(p)))",
			By(complete_metric.LipschitzImpUniformlyContinuous.Read(lipschitz), planeMetric),
		)
		continuous := a.Have(
			"and continuous for the two metric topologies",
			"continuous_map(metric_topology(set_cross(𝕌, 𝕌), product_metric(real_dist, real_dist)), "+
				"    metric_topology(𝕌, real_dist), "+
				"    λp:prod(real, real).N(fst(p), snd(p)))",
			By(complete_metric.UniformlyContinuousImpContinuous.Read(uniform), real_topology.RealMetric),
		)
		a.Show(
			"the metric topology of the product of the distances is the product topology",
			By(
				continuous,
				metric_space.ProductMetricTopology.At(line, dist, line, dist),
				real_topology.RealMetric,
				real_topology.RealTopologyMetric,
			),
		)
	}),
})}

// NormLowerBound — a norm on the plane, 1 at both coordinate vectors, is at least a positive
// multiple of the Euclidean length: N is continuous and the unit circle compact, so N has a
// least value m on the circle, positive as N vanishes only at 0, and every vector is its
// length times a point of the circle.
var NormLowerBound = normLowerBoundThm{family.Add(registry.ProofEntry{
	Name: "NormLowerBound",
	Key:  "prop_a10ff4530649215d",
	Build: family.Theorem(Statement{
		Binders: "∀N:(real → real → real).",
		Hypotheses: []string{
			"∀a b:real. &0 ≤ N(a, b)",
			"∀a b x y:real. N(a + x, b + y) ≤ N(a, b) + N(x, y)",
			"∀a b t:real. N(t * a, t * b) = |t| * N(a, b)",
			"N(&1, &0) = &1",
			"N(&0, &1) = &1",
			"∀a b:real. N(a, b) = &0 ⇒ a = &0 ∧ b = &0",
		},
		Conclusion: "∃m:real. &0 < m ∧ (∀a b:real. m * real_sqrt(a ^ 2 + b ^ 2) ≤ N(a, b))",
		Abbrev: Abbrev{
			{Name: "circle", Text: "{p:prod(real, real) | fst(p) ^ 2 + snd(p) ^ 2 = &1}"},
		},
	}, func(
		arg *Argument,
		N *Arrow2[Real, Real, Real],
		nonneg, subadditive, homogeneous, firstUnit, secondUnit, definite Fact,
	) {
		plane := arg.TermAs[Set[Set[Prod[Real, Real]]]]("product_topology(real_topology, real_topology)")
		circle := arg.TermAs[Set[Prod[Real, Real]]]("«circle»")
		zero := arg.TermAs[Real]("&0")
		one := arg.TermAs[Real]("&1")
		continuity := arg.Have(
			"N is continuous on the plane",
			"continuous_map(product_topology(real_topology, real_topology), "+
				"    real_topology, "+
				"    λp:prod(real, real). N(fst(p), snd(p)))",
			By(subadditive, homogeneous, secondUnit, firstUnit, At(SeminormContinuous, N)),
		)
		compact := arg.Have(
			"the unit circle is compact",
			"compact_in(product_topology(real_topology, real_topology), «circle»)",
			By(UnitDiskCompact),
		)
		onCircle := arg.Have(
			"(1, 0) lies on the unit circle",
			"(&1, &0) ∈ «circle»",
			ByArith(pairs.Fst.At(one, zero), pairs.Snd.At(one, zero)),
		)
		inhabited := arg.Have(
			"so the circle is not empty",
			"«circle» ≠ ∅",
			BySets(onCircle),
		)
		_, minimum := arg.ObtainAs[Prod[Real, Real]](
			"N attains its least value on the compact circle at some u",
			"∃u:prod(real, real). "+
				"    u ∈ «circle» ∧ (∀v:prod(real, real). v ∈ «circle» ⇒ N(fst(u), snd(u)) ≤ N(fst(v), snd(v)))",
			By(
				inhabited,
				compact,
				continuity,
				real_valued.ContinuousCompactMinimum.At(
					plane,
					arg.TermAs[Fun[Prod[Real, Real], Real]]("λp:prod(real, real). N(fst(p), snd(p))"),
					circle)),
		)
		least := arg.Conjuncts(
			minimum,
			"u lies on the circle",
			"N is least at u")
		first := arg.TermAs[Real]("fst(u)")
		second := arg.TermAs[Real]("snd(u)")
		unit := arg.Have(
			"u is a unit vector",
			"fst(u) ^ 2 + snd(u) ^ 2 = &1",
			BySets(least[0]),
		)
		positive := arg.Have(
			"N(u) is positive, since N vanishes only at the origin",
			"&0 < N(fst(u), snd(u))",
			ByArith(nonneg.At(first, second), definite.At(first, second), unit),
		)
		bound := arg.Have(
			"every vector is its length times a point of the circle, so N is at least N(u) times the length",
			"∀a b:real. N(fst(u), snd(u)) * real_sqrt(a ^ 2 + b ^ 2) ≤ N(a, b)",
			Derive(func(c *Argument) {
				a := c.FixAs[Real]("a")
				b := c.FixAs[Real]("b")
				radicand := c.TermAs[Real]("a ^ 2 + b ^ 2")
				length := c.TermAs[Real]("real_sqrt(a ^ 2 + b ^ 2)")
				squares := c.Have(
					"a² + b² is nonnegative",
					"&0 ≤ a ^ 2 + b ^ 2",
					ByArith(real_pow.PowTwoNonneg.At(a), real_pow.PowTwoNonneg.At(b)),
				)
				root := c.Have(
					"so its root is nonnegative and squares back to it",
					"&0 ≤ real_sqrt(a ^ 2 + b ^ 2) ∧ real_sqrt(a ^ 2 + b ^ 2) ^ 2 = a ^ 2 + b ^ 2",
					ByArith(squares, real_sqrt.SqrtNonneg.At(radicand), real_sqrt.SqrtPowTwo.At(radicand)),
				)
				c.Cases(c.TermAs[Bool]("real_sqrt(a ^ 2 + b ^ 2) = &0"))
				c.When(
					"at length 0 the bound is N(a, b) ≥ 0",
					func(d *Argument, origin Fact) {
						d.Show(
							"N is nonnegative",
							ByArith(origin, nonneg.At(a, b)),
						)
					})
				c.Otherwise(
					"at positive length, (a, b) divided by its length lies on the circle",
					func(d *Argument, away Fact) {
						longer := d.Have(
							"the length is positive",
							"&0 < real_sqrt(a ^ 2 + b ^ 2)",
							ByArith(root, away),
						)
						firstBack := d.Have(
							"a divided by the length scales back to a",
							"a / real_sqrt(a ^ 2 + b ^ 2) * real_sqrt(a ^ 2 + b ^ 2) = a",
							ByArith(
								longer,
								real_order_field.EqDivMulLeft.At(d.TermAs[Real]("a / real_sqrt(a ^ 2 + b ^ 2)"), a, length)),
						)
						secondBack := d.Have(
							"and b divided by it to b",
							"b / real_sqrt(a ^ 2 + b ^ 2) * real_sqrt(a ^ 2 + b ^ 2) = b",
							ByArith(
								longer,
								real_order_field.EqDivMulLeft.At(d.TermAs[Real]("b / real_sqrt(a ^ 2 + b ^ 2)"), b, length)),
						)
						scaledUnit := d.Have(
							"the divided vector is a unit vector, its squared length a² + b² over the squared length",
							"(a / real_sqrt(a ^ 2 + b ^ 2)) ^ 2 + (b / real_sqrt(a ^ 2 + b ^ 2)) ^ 2 = &1",
							ByArith(longer, root),
						)
						x := d.TermAs[Real]("a / real_sqrt(a ^ 2 + b ^ 2)")
						y := d.TermAs[Real]("b / real_sqrt(a ^ 2 + b ^ 2)")
						onUnitCircle := d.Have(
							"so it lies on the circle",
							"(a / real_sqrt(a ^ 2 + b ^ 2), b / real_sqrt(a ^ 2 + b ^ 2)) ∈ «circle»",
							ByArith(scaledUnit, pairs.Fst.At(x, y), pairs.Snd.At(x, y)),
						)
						atLeast := d.Have(
							"where N is at least N(u)",
							"N(fst(u), snd(u)) ≤ N(a / real_sqrt(a ^ 2 + b ^ 2), b / real_sqrt(a ^ 2 + b ^ 2))",
							By(
								least[1].At(d.TermAs[Prod[Real, Real]](
									"(a / real_sqrt(a ^ 2 + b ^ 2), b / real_sqrt(a ^ 2 + b ^ 2))")),
								onUnitCircle,
								pairs.Fst.At(x, y),
								pairs.Snd.At(x, y)),
						)
						d.Show(
							"scaling back by the length, N(a, b) is the length times N of the divided vector",
							ByArith(
								homogeneous.At(x, y, length),
								atLeast,
								longer,
								firstBack,
								secondBack,
								real_sgn_abs.AbsFixedIffNonneg.At(length),
								real_order_ring.LessEqMulRight.At(
									d.TermAs[Real]("N(fst(u), snd(u))"),
									d.TermAs[Real]("N(a / real_sqrt(a ^ 2 + b ^ 2), b / real_sqrt(a ^ 2 + b ^ 2))"),
									length)),
						)
					})
			}),
		)
		arg.Take(arg.TermAs[Real]("N(fst(u), snd(u))"))
		arg.Show(
			"N(u) is the constant sought",
			By(positive, bound),
		)
	}),
})}
