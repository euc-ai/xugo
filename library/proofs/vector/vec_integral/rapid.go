// rapid.go — the functions of rapid decay, «rapid»(n, g), the class the
// calculus of the integral runs on. Appending a coordinate or joining a
// block adds the squared norms (AppendDot, JoinDot), the weight is at most
// a power of 1 + ⟪x, x⟫ (WeightPowerBound), and a continuous map that does
// not shrink the norm keeps rapid decay (RapidCompose), joining a fixed
// block being continuous (JoinContinuous). So a slice of a function of
// rapid decay is of rapid decay (RapidJoinSlice), and integrating out the
// last coordinate, or the first n of ℝⁿ⁺ᵐ, leaves a function of rapid
// decay; the slice integral is moreover continuous and Lebesgue integrable
// in the last coordinate (RapidSliceIntegral, RapidInnerIntegral,
// RapidLastIntegral), IntegralWeighted bounding it.

package vec_integral

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_product"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/measure/measure_integral"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/real/extended_nonneg_real"
	"github.com/euc-ai/xugo/library/proofs/real/lebesgue_integral"
	"github.com/euc-ai/xugo/library/proofs/real/lebesgue_riemann"
	"github.com/euc-ai/xugo/library/proofs/real/real_order_ring"
	"github.com/euc-ai/xugo/library/proofs/real/real_pow"
	"github.com/euc-ai/xugo/library/proofs/real/real_topology"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/topology/complete_metric"
	"github.com/euc-ai/xugo/library/proofs/topology/continuous"
	"github.com/euc-ai/xugo/library/proofs/vector/euclidean"
	"github.com/euc-ai/xugo/library/proofs/vector/euclidean_topology"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_space"
	"github.com/euc-ai/xugo/library/registry"
	"github.com/euc-ai/xugo/prover/proof"
)

// AppendDot — appending t at coordinate n adds t² to the squared norm over
// the first n coordinates: the form over ℝⁿ⁺¹ is the sum of n + 1 squares,
// the last of them t², the others those of x.
var AppendDot = appendDotThm{family.Add(registry.ProofEntry{
	Name: "AppendDot",
	Key:  "prop_daff6000eb006cf6",
	Build: family.Theorem(
		"∀n:num. ∀x:(num → real). ∀t:real. ⟪«append»(x, t), «append»(x, t)⟫_(n + 1) = ⟪x, x⟫_n + t ^ 2",
		func(a *Argument, n *Expr[Nat], x *Vec[Real, DimN], t *Expr[Real]) {
			below := a.Have(
				"below n the appended vector is x",
				"∀i:num. i ∈ {k:num | k < n} ⇒ «append»(x, t, i) * «append»(x, t, i) = x(i) * x(i)",
				ByArith())
			a.Show(
				"the form over ℝⁿ⁺¹ is the sum over ℝⁿ and the last square, t², and the two sums over ℝⁿ agree",
				Simp(Fwd(euclidean.DotIsSum), Rev(nat_arith.Add1), Fwd(real_sum.BelowClauses)),
				ByArith(
					below,
					real_sum.Congruence.At(
						a.TermAs[Set[Nat]]("{k:num | k < n}"),
						a.TermAs[Fun[Nat, Real]]("λi:num. «append»(x, t, i) * «append»(x, t, i)"),
						a.TermAs[Fun[Nat, Real]]("λi:num. x(i) * x(i)"))))
		}),
})}

// JoinDot — the squared norm over ℝⁿ⁺ᵐ of x joined to y is the squared norm
// of x over ℝⁿ and that of y over ℝᵐ. By induction on m: over ℝⁿ⁺⁰ the
// joined vector agrees with x below n, and the form over ℝ⁰ is 0; one more
// coordinate adds y(m)², the coordinate n + m of the joined vector, to both
// sides.
var JoinDot = joinDotThm{family.Add(registry.ProofEntry{
	Name: "JoinDot",
	Key:  "prop_a1861a330fb841c9",
	Build: family.Theorem(
		"∀n m:num. ∀x y:(num → real). ⟪«join»(x, y), «join»(x, y)⟫_(n + m) = ⟪x, x⟫_n + ⟪y, y⟫_m",
		func(a *Argument, n, m *Expr[Nat], x *Vec[Real, DimN], y *Vec[Real, DimM]) {
			a.Induct(m)
			a.Base(
				"over ℝⁿ⁺⁰ the joined vector agrees with x, and the form over ℝ⁰ is 0",
				func(b *Argument) {
					below := b.Have(
						"below n the joined vector is x",
						"∀i:num. i ∈ {k:num | k < n} ⇒ «join»(x, y, i) * «join»(x, y, i) = x(i) * x(i)",
						ByArith())
					b.Show(
						"both forms over ℝⁿ are sums of the same squares",
						Simp(Fwd(nat_arith.AddZero), Fwd(euclidean.DotIsSum), Fwd(real_sum.BelowClauses)),
						ByArith(
							below,
							real_sum.Congruence.At(
								b.TermAs[Set[Nat]]("{k:num | k < n}"),
								b.TermAs[Fun[Nat, Real]]("λi:num. «join»(x, y, i) * «join»(x, y, i)"),
								b.TermAs[Fun[Nat, Real]]("λi:num. x(i) * x(i)"))))
				})
			a.Step(
				"one more coordinate adds y(m)², coordinate n + m of the joined vector, to both sides",
				func(b *Argument, ih Fact) {
					joined := b.VecAt[Real](b.TermAs[Nat]("n + m"), "«join»(x, y)")
					b.Show(
						"each form over one more coordinate is the form before it and the new square",
						Simp(Fwd(nat_arith.AddSuc), Fwd(euclidean.DotIsSum), Fwd(real_sum.BelowClauses)),
						ByArith(
							ih,
							euclidean.DotIsSum.At(joined, joined),
							euclidean.DotIsSum.At(x, x),
							euclidean.DotIsSum.At(y, y)))
				})
		}),
})}

// WeightPowerBound — the weight Πᵢ (1 + x(i)²) is at most the n-th power of
// 1 + ⟪x, x⟫, each of its n factors being at most 1 + ⟪x, x⟫. By induction on
// n: one more coordinate multiplies the weight by 1 + x(n)² and adds x(n)² to
// ⟪x, x⟫, so the power at n, read at the larger base, times the new factor is
// at most the power at n + 1.
var WeightPowerBound = weightPowerBoundThm{family.Add(registry.ProofEntry{
	Name: "WeightPowerBound",
	Key:  "prop_66c6a88e721136c7",
	Build: family.Theorem(
		"∀n:num. ∀x:(num → real). «weight»(x) ≤ (&1 + ⟪x, x⟫_n) ^ n",
		func(a *Argument, n *Expr[Nat], x *Vec[Real, DimN]) {
			factors := a.TermAs[Fun[Nat, Real]]("λi:num. &1 + x(i) ^ 2")
			a.Induct(n)
			a.Base(
				"over no coordinate the weight is the empty product 1, and so is the power 0",
				ByArith(real_product.BelowClauses.At(factors)))
			a.Step(
				"one more coordinate multiplies the weight by 1 + x(n)², at most 1 + ⟪x, x⟫ at n + 1",
				func(b *Argument, ih Fact) {
					following := b.TermAs[Nat]("suc(n)")
					longer := b.VecAt[Real](following, "x")
					lastFactor := b.Have(
						"the product below suc(n) splits off its factor at n",
						"Π_{i<suc(n)} (&1 + x(i) ^ 2) = «weight»(x) * (&1 + x(n) ^ 2)",
						Simp(Fwd(real_product.BelowClauses)),
						Basic())
					lastSquare := b.Have(
						"and ⟪x, x⟫ gains the square of x(n)",
						"⟪x, x⟫_(suc(n)) = ⟪x, x⟫_n + x(n) ^ 2",
						ByArith(
							euclidean.DotIsSum.At(longer, longer),
							euclidean.DotIsSum.At(x, x),
							real_sum.BelowClauses.At(b.TermAs[Fun[Nat, Real]]("λi:num. x(i) * x(i)"))))
					base := b.TermAs[Real]("&1 + ⟪x, x⟫_(suc(n))")
					b.Show(
						"the power at n grows with its base to 1 + ⟪x, x⟫ "+
							"at n + 1, and the new factor is at most that base",
						ByArith(
							lastFactor,
							lastSquare,
							ih,
							euclidean.DotPosLe.At(x),
							real_pow.PowMonoBase.At(b.TermAs[Real]("&1 + ⟪x, x⟫_n"), base, n),
							real_product.Nonneg.At(b.TermAs[Set[Nat]]("{i:num | i < n}"), factors),
							real_order_ring.LessEqMul2.At(
								b.TermAs[Real]("«weight»(x)"),
								b.TermAs[Real]("(&1 + ⟪x, x⟫_(suc(n))) ^ n"),
								b.TermAs[Real]("&1 + x(n) ^ 2"),
								base),
							real_pow.PowExpSucClause.At(base, n)))
				})
		}),
})}

// RapidCompose — a function of rapid decay on ℝⁿ read through a continuous
// map σ of ℝᵐ into ℝⁿ that does not shrink the squared norm is of rapid
// decay on ℝᵐ: the composite is continuous, and at an m-vector x the weight
// (1 + ⟪x, x⟫)ᵖ is at most the weight at σ(x), so every bound for g serves.
// Fixing some coordinates of the argument only adds to the norm, and
// moving them keeps it.
var RapidCompose = rapidComposeThm{family.Add(registry.ProofEntry{
	Name: "RapidCompose",
	Key:  "prop_bfff9fca66482ade",
	Build: family.Theorem(Statement{
		Binders: "∀m n:num. ∀g:((num → real) → real). ∀σ:((num → real) → num → real).",
		Hypotheses: []string{
			"continuous_map(euclidean_topology(m), euclidean_topology(n), σ)",
			"«rapid»(n, g)",
			"∀x:(num → real). vec⟨m⟩(x) ⇒ ⟪x, x⟫_m ≤ ⟪σ(x), σ(x)⟫_n",
		},
		Conclusion: "«rapid»(m, λx:(num → real). g(σ(x)))",
	}, func(
		a *Argument,
		m, n *Expr[Nat],
		g *Arrow[Fun[Nat, Real], Real],
		σ *Arrow[Fun[Nat, Real], Fun[Nat, Real]],
		continuity, rapid, grows Fact,
	) {
		parts := a.Conjuncts(
			rapid,
			"g is continuous on ℝⁿ",
			"every power of 1 + ⟪y, y⟫ times |g| is bounded on ℝⁿ")
		composite := a.Have(
			"g after σ is continuous on ℝᵐ, a composite of continuous maps",
			"continuous_map(euclidean_topology(m), real_topology, λx:(num → real). g(σ(x)))",
			By(
				parts[0],
				continuous.Compose.Read(continuity).At(a.TermAs[Set[Set[Real]]]("real_topology"), g),
				functions.ComposeApply))
		decay := a.Have(
			"and it decreases rapidly, its weight at x being at most the weight at σ(x)",
			"∀p:num. ∃C:real. ∀x:(num → real). vec⟨m⟩(x) ⇒ real_pow(&1 + ⟪x, x⟫_m, p) * |g(σ(x))| ≤ C",
			Derive(func(b *Argument) {
				p := b.FixAs[Nat]("p")
				C, bound := b.UnpackAs[Real](parts[1].At(p), "C")
				b.Take(C)
				x := b.VecFixAs[Real, DimM]("x")
				isVec := b.Assume()
				image := b.Have(
					"σ(x) is an n-vector, σ carrying ℝᵐ into ℝⁿ",
					"vec⟨n⟩(σ(x))",
					BySets(
						isVec,
						continuous.MapsInto.Read(continuity).At(x),
						euclidean_topology.EuclideanSpace.At(m),
						euclidean_topology.EuclideanSpace.At(n)))
				b.Show(
					"the weight at x is at most the weight at σ(x), a power being monotone on the nonnegative",
					ByArith(
						isVec,
						image,
						grows.At(x),
						bound.At(b.VecAs[Real, DimN]("σ(x)")),
						euclidean.DotPosLe.At(x),
						real_pow.PowMonoBase.At(
							b.TermAs[Real]("&1 + ⟪x, x⟫_m"),
							b.TermAs[Real]("&1 + ⟪σ(x), σ(x)⟫_n"),
							p)))
			}))
		a.Show(
			"so g after σ is of rapid decay on ℝᵐ",
			By(composite, decay))
	}),
})}

// JoinVec — x joined to an m-vector y is an (n + m)-vector, whatever x
// is beyond n, the join reading x only below n: from n + m on it reads y
// from m on, where y vanishes.
var JoinVec = joinVecThm{family.Add(registry.ProofEntry{
	Name: "JoinVec",
	Key:  "prop_c62b628d4def64d6",
	Build: family.Theorem(Statement{
		Binders: "∀n m:num. ∀x y:(num → real).",
		Hypotheses: []string{
			"vec⟨m⟩(y)",
		},
		Conclusion: "vec⟨n + m⟩(«join»(x, y))",
	}, func(a *Argument, n, m *Expr[Nat], x *Expr[Fun[Nat, Real]], y *Vec[Real, DimM], yVec Fact) {
		vanishes := a.Unfolded(yVec, vec_space.VecDef)
		a.Show(
			"from n + m on the join reads y from m on, where y vanishes",
			Unfold(vec_space.VecDef),
			Derive(func(b *Argument) {
				b.FixAs[Nat]("i")
				beyond := b.Assume()
				b.Show(
					"i is not below n, and i − n is at least m",
					ByArith(beyond, vanishes.At(b.TermAs[Nat]("i - n"))))
			}))
	}),
})}

// JoinContinuous — the two maps «join» makes are continuous: x ↦ «join»(x, y)
// from ℝⁿ into ℝⁿ⁺ᵐ for an m-vector y, and y ↦ «join»(x, y) from ℝᵐ into
// ℝⁿ⁺ᵐ for every x. Each coordinate of either is a coordinate of its argument
// or a constant, so the map is continuous by coordinates
// (euclidean_topology.ContinuousIffCoordinates), its values being
// (n + m)-vectors (JoinVec).
var JoinContinuous = joinContinuousThm{family.Add(registry.ProofEntry{
	Name: "JoinContinuous",
	Key:  "prop_b9c342bd3403928f",
	Build: family.Theorem(Statement{
		Binders: "∀n m:num.",
		Conclusion: "(∀y:(num → real). " +
			"    vec⟨m⟩(y) ⇒ " +
			"    continuous_map(euclidean_topology(n), " +
			"        euclidean_topology(n + m), " +
			"        λx:(num → real). «join»(x, y))) ∧ " +
			"(∀x:(num → real). " +
			"    continuous_map(euclidean_topology(m), " +
			"        euclidean_topology(n + m), " +
			"        λy:(num → real). «join»(x, y)))",
	}, func(a *Argument, n, m *Expr[Nat]) {
		first := a.TermAs[Set[Set[Fun[Nat, Real]]]]("euclidean_topology(n)")
		second := a.TermAs[Set[Set[Fun[Nat, Real]]]]("euclidean_topology(m)")
		total := a.TermAs[Nat]("n + m")
		a.Do(SplitConj(
			Case(
				"x ↦ «join»(x, y) reads the coordinates of x below n and constants from n on",
				Derive(func(b *Argument) {
					b.VecFixAs[Real, DimM]("y")
					isVec := b.Assume()
					coordinates := b.Have(
						"each coordinate of x ↦ «join»(x, y) is a coordinate of x or a constant",
						Statement{
							Binders:    "∀i:num.",
							Hypotheses: []string{"i < n + m"},
							Conclusion: "continuous_map(euclidean_topology(n), " +
								"    real_topology, " +
								"    λx:(num → real). «join»(x, y, i))",
						},
						Derive(func(c *Argument) {
							i := c.FixAs[Nat]("i")
							c.Assume()
							c.Cases(c.Term("i < n"))
							c.When(
								"below n it is the coordinate x(i)",
								func(d *Argument, below Fact) {
									d.Show(
										"a coordinate is continuous on ℝⁿ",
										By(below, euclidean_topology.CoordinateContinuous.At(n, i)))
								})
							c.Otherwise(
								"from n on it is the constant y(i − n)",
								func(d *Argument, past Fact) {
									d.Show(
										"a constant real is continuous",
										By(past, euclidean_topology.ConstantContinuous.At(n, d.TermAs[Real]("y(i - n)"))))
								})
						}))
					b.Show(
						"so x ↦ «join»(x, y) is continuous into ℝⁿ⁺ᵐ, coordinate by coordinate",
						By(
							JoinVec,
							isVec,
							coordinates,
							euclidean_topology.ContinuousIffCoordinates.At(
								total,
								first,
								b.TermAs[Fun2[Fun[Nat, Real], Nat, Real]]("λx:(num → real). «join»(x, y)")),
							euclidean_topology.EuclideanTopology.At(n)))
				})),
			Case(
				"y ↦ «join»(x, y) reads constants below n and the coordinates of y from n on",
				Derive(func(b *Argument) {
					b.FixAs[Fun[Nat, Real]]("x")
					coordinates := b.Have(
						"each coordinate of y ↦ «join»(x, y) is a constant or a coordinate of y",
						Statement{
							Binders:    "∀i:num.",
							Hypotheses: []string{"i < n + m"},
							Conclusion: "continuous_map(euclidean_topology(m), " +
								"    real_topology, " +
								"    λy:(num → real). «join»(x, y, i))",
						},
						Derive(func(c *Argument) {
							c.FixAs[Nat]("i")
							c.Assume()
							c.Cases(c.Term("i < n"))
							c.When(
								"below n it is the constant x(i)",
								func(d *Argument, below Fact) {
									d.Show(
										"a constant real is continuous",
										By(below, euclidean_topology.ConstantContinuous.At(m, d.TermAs[Real]("x(i)"))))
								})
							c.Otherwise(
								"from n on it is the coordinate y(i − n)",
								func(d *Argument, past Fact) {
									d.Show(
										"a coordinate is continuous on ℝᵐ",
										By(past, euclidean_topology.CoordinateContinuous.At(m, d.TermAs[Nat]("i - n"))))
								})
						}))
					points := b.Have(
						"joined after x, a point of ℝᵐ gives an (n + m)-vector",
						"∀y:(num → real). y ∈ ⋃euclidean_topology(m) ⇒ vec⟨n + m⟩(«join»(x, y))",
						BySets(JoinVec, euclidean_topology.EuclideanSpace.At(m)))
					b.Show(
						"so y ↦ «join»(x, y) is continuous into ℝⁿ⁺ᵐ, coordinate by coordinate",
						By(
							points,
							coordinates,
							euclidean_topology.EuclideanTopology.At(m),
							euclidean_topology.ContinuousIffCoordinates.At(
								total,
								second,
								b.TermAs[Fun2[Fun[Nat, Real], Nat, Real]]("λy:(num → real). «join»(x, y)"))))
				}))))
	}),
})}

// JoinSlicesContinuous — the slices of a continuous function on ℝⁿ⁺ᵐ along
// «join» are continuous: x ↦ g(«join»(x, y)) on ℝⁿ at each m-vector y, and
// y ↦ g(«join»(x, y)) on ℝᵐ at each x. Each is g after one of the two maps
// «join» makes, both continuous into ℝⁿ⁺ᵐ (JoinContinuous).
var JoinSlicesContinuous = joinSlicesContinuousThm{family.Add(registry.ProofEntry{
	Name: "JoinSlicesContinuous",
	Key:  "prop_e833357b2b4b09fa",
	Build: family.Theorem(Statement{
		Binders: "∀n m:num. ∀g:((num → real) → real).",
		Hypotheses: []string{
			"continuous_map(euclidean_topology(n + m), real_topology, g)",
		},
		Conclusion: "(∀y:(num → real). " +
			"    vec⟨m⟩(y) ⇒ " +
			"    continuous_map(euclidean_topology(n), real_topology, λx:(num → real). g(«join»(x, y)))) ∧ " +
			"(∀x:(num → real). " +
			"    continuous_map(euclidean_topology(m), real_topology, λy:(num → real). g(«join»(x, y))))",
	}, func(a *Argument, n, m *Expr[Nat], g *Arrow[Fun[Nat, Real], Real], continuity Fact) {
		first := a.TermAs[Set[Set[Fun[Nat, Real]]]]("euclidean_topology(n)")
		second := a.TermAs[Set[Set[Fun[Nat, Real]]]]("euclidean_topology(m)")
		whole := a.TermAs[Set[Set[Fun[Nat, Real]]]]("euclidean_topology(n + m)")
		line := a.TermAs[Set[Set[Real]]]("real_topology")
		joins := a.Conjuncts(
			JoinContinuous.At(n, m),
			"x ↦ «join»(x, y) is continuous into ℝⁿ⁺ᵐ at each m-vector y",
			"and y ↦ «join»(x, y) at each x")
		a.Do(SplitConj(
			Case(
				"x ↦ g(«join»(x, y)) is g after x ↦ «join»(x, y)",
				Derive(func(b *Argument) {
					y := b.VecFixAs[Real, DimM]("y")
					isVec := b.Assume()
					b.Show(
						"a composite of continuous maps",
						By(
							isVec,
							joins[0].At(y),
							continuity,
							continuous.Compose.At(
								first,
								whole,
								b.TermAs[Fun[Fun[Nat, Real], Fun[Nat, Real]]]("λx:(num → real). «join»(x, y)"),
								line,
								g),
							functions.ComposeApply))
				})),
			Case(
				"y ↦ g(«join»(x, y)) is g after y ↦ «join»(x, y)",
				Derive(func(b *Argument) {
					x := b.FixAs[Fun[Nat, Real]]("x")
					b.Show(
						"a composite of continuous maps",
						By(
							joins[1].At(x),
							continuity,
							continuous.Compose.At(
								second,
								whole,
								b.TermAs[Fun[Fun[Nat, Real], Fun[Nat, Real]]]("λy:(num → real). «join»(x, y)"),
								line,
								g),
							functions.ComposeApply))
				}))))
	}),
})}

// RapidJoinSlice — a slice of a function of rapid decay on ℝⁿ⁺ᵐ at a fixed
// first block w, y ↦ g(«join»(w, y)), is of rapid decay on ℝᵐ: joining w is
// continuous from ℝᵐ into ℝⁿ⁺ᵐ (JoinContinuous) and adds ⟪w, w⟫ to the
// squared norm (JoinDot), so it does not shrink it (RapidCompose).
var RapidJoinSlice = rapidJoinSliceThm{family.Add(registry.ProofEntry{
	Name: "RapidJoinSlice",
	Key:  "prop_7af0d4ca869252b4",
	Build: family.Theorem(Statement{
		Binders:    "∀n m:num. ∀g:((num → real) → real). ∀w:(num → real).",
		Hypotheses: []string{"«rapid»(n + m, g)"},
		Conclusion: "«rapid»(m, λy:(num → real). g(«join»(w, y)))",
	}, func(
		a *Argument,
		n, m *Expr[Nat],
		g *Arrow[Fun[Nat, Real], Real],
		w *Expr[Fun[Nat, Real]],
		rapid Fact,
	) {
		norm := a.Have(
			"joining w adds ⟪w, w⟫ to the squared norm",
			"∀y:(num → real). vec⟨m⟩(y) ⇒ ⟪y, y⟫_m ≤ ⟪«join»(w, y), «join»(w, y)⟫_(n + m)",
			Derive(func(b *Argument) {
				y := b.VecFixAs[Real, DimM]("y")
				wv := b.VecAs[Real, DimN]("w")
				b.Show(
					"the joined form is ⟪w, w⟫ + ⟪y, y⟫, and ⟪w, w⟫ is not negative",
					ByArith(JoinDot.At(wv, y), euclidean.DotPosLe.At(wv)))
			}))
		a.Show(
			"so g read after joining w, continuous and not shrinking the norm, is of rapid decay on ℝᵐ",
			By(
				norm,
				rapid,
				JoinContinuous.At(n, m),
				RapidCompose.At(
					m,
					a.TermAs[Nat]("n + m"),
					g,
					a.TermAs[Fun2[Fun[Nat, Real], Nat, Real]]("λy:(num → real). «join»(w, y)"))))
	}),
})}

// RapidSliceIntegral — each slice of a continuous function of rapid decay on
// ℝⁿ⁺¹ is one on ℝⁿ, and the slice integral is continuous, of rapid decay
// and Lebesgue integrable in the last coordinate. A slice is g after
// x ↦ «append»(x, t), which is continuous (euclidean_topology.AppendContinuous) and adds t² to
// the squared norm (AppendDot), so it is of rapid decay (RapidCompose). At
// z = «append»(x, t) both 1 + ⟪x, x⟫ and 1 + t² are at most 1 + ⟪z, z⟫, and
// the weight Πᵢ (1 + x(i)²) is at most the n-th power of the first
// (WeightPowerBound): g's bound at the power n + p bounds (1 + t²)ᵖ times a
// slice under the weight, and IntegralWeighted then bounds (1 + t²)ᵖ times
// the slice integral. At the power 1 the slice-integral estimate makes the
// slice integral continuous, so measurable, and at most a multiple of
// 1/(1 + t²), so integrable (ArctanIntegralScale).
var RapidSliceIntegral = rapidSliceIntegralThm{family.Add(registry.ProofEntry{
	Name: "RapidSliceIntegral",
	Key:  "prop_f902d889172fffcf",
	Reading: "The Cc case is IntegralSliceContinuous; here the slice integral need not vanish " +
		"for large t, and its integrability is part of the claim. ⟪«append»(x, t), «append»(x, t)⟫ " +
		"= ⟪x, x⟫ + t² is what makes every slice «rapid». At n = 0 the slice integral is t ↦ g(t·e₀).",
	Build: family.Sections(Statement{
		Binders:    "∀n:num. ∀g:((num → real) → real).",
		Hypotheses: []string{"«rapid»(n + 1, g)"},
		Conclusion: "(∀t:real. «rapid»(n, λx:(num → real). g(«append»(x, t)))) ∧ " +
			"real_continuous_on(𝕌, λt:real. vec_integral⟨n⟩(λx:(num → real). g(«append»(x, t)))) ∧ " +
			"(∀p:num. ∃C:real. ∀t:real. " +
			"    real_pow(&1 + real_pow(t, 2), p) * |vec_integral⟨n⟩(λx:(num → real). g(«append»(x, t)))| ≤ " +
			"    C) ∧ " +
			"lebesgue_integrable(λt:real. vec_integral⟨n⟩(λx:(num → real). g(«append»(x, t))))",
	}, func(ctx *Script, headline string) *GoalStackNode {
		slice := sliceIntegralEstimate(ctx)
		return ctx.Theorem(headline, func(
			a *Argument,
			n *Expr[Nat],
			g *Arrow[Fun[Nat, Real], Real],
			continuity, decay Fact,
		) {
			reals := a.TermAs[Set[Real]]("𝕌")
			lebesgue := a.TermAs[Set[Set[Real]]]("«lebesgueSets»")
			μ := a.TermAs[Fun[Set[Real], extended_nonneg_real.ExtendedNonnegReal]]("lebesgue_outer_measure")
			J := a.TermAs[Fun[Real, Real]]("«sliceIntegral»(g)")
			appends := a.Conjuncts(
				euclidean_topology.AppendContinuous.At(n),
				"x ↦ «append»(x, t) is continuous into ℝⁿ⁺¹ at each t",
				"and t ↦ «append»(x, t) at each n-vector x")
			halves := a.Conjuncts(
				IntegralWeighted.At(n),
				"the weighted bound over ℝⁿ",
				"the limit over ℝⁿ")
			bounded, limits := halves[0], halves[1]
			weighted := a.Have(
				"at z = «append»(x, t) the weight and (1 + t²)ᵖ are at most powers n "+
					"and p of 1 + ⟪z, z⟫, so g's bound at n + p bounds a slice times both",
				"∀p:num. ∃C:real. ∀t:real. ∀x:(num → real). "+
					"    vec⟨n⟩(x) ⇒ (&1 + t ^ 2) ^ p * |g(«append»(x, t))| * «weight»(x) ≤ C",
				Derive(func(b *Argument) {
					p := b.FixAs[Nat]("p")
					C, atPower := b.UnpackAs[Real](decay.At(b.TermAs[Nat]("n + p")), "C")
					b.Take(C)
					t := b.FixAs[Real]("t")
					x := b.VecFixAs[Real, DimN]("x")
					isVec := b.Assume()
					base := b.TermAs[Real]("&1 + ⟪«append»(x, t), «append»(x, t)⟫_(n + 1)")
					growth := b.TermAs[Real]("&1 + t ^ 2")
					powers := b.Have(
						"the weight times (1 + t²)ᵖ is at most (1 + ⟪z, z⟫)ⁿ⁺ᵖ",
						"«weight»(x) * (&1 + t ^ 2) ^ p ≤ (&1 + ⟪«append»(x, t), «append»(x, t)⟫_(n + 1)) ^ (n + p)",
						ByArith(
							AppendDot.At(x, t),
							WeightPowerBound.At(x),
							euclidean.DotPosLe.At(x),
							real_pow.PowMonoBase.At(b.TermAs[Real]("&1 + ⟪x, x⟫_n"), base, n),
							real_pow.PowMonoBase.At(growth, base, p),
							real_product.Nonneg.At(
								b.TermAs[Set[Nat]]("{i:num | i < n}"),
								b.TermAs[Fun[Nat, Real]]("λi:num. &1 + x(i) ^ 2")),
							real_pow.PowNonneg.At(growth, p),
							real_order_ring.LessEqMul2.At(
								b.TermAs[Real]("«weight»(x)"),
								b.TermAs[Real]("(&1 + ⟪«append»(x, t), «append»(x, t)⟫_(n + 1)) ^ n"),
								b.TermAs[Real]("(&1 + t ^ 2) ^ p"),
								b.TermAs[Real]("(&1 + ⟪«append»(x, t), «append»(x, t)⟫_(n + 1)) ^ p")),
							real_pow.PowAdd.At(base, n, p)))
					b.Show(
						"so g's bound at the power n + p, at the (n + 1)-vector z, bounds the product",
						ByArith(
							powers,
							euclidean_topology.AppendCoordinateVec.At(proof.Inhabit(x, isVec), t),
							atPower.At(b.TermAs[Fun[Nat, Real]]("«append»(x, t)")),
							real_order_ring.LessEqMulRight.At(
								b.TermAs[Real]("«weight»(x) * (&1 + t ^ 2) ^ p"),
								b.TermAs[Real]("(&1 + ⟪«append»(x, t), «append»(x, t)⟫_(n + 1)) ^ (n + p)"),
								b.TermAs[Real]("|g(«append»(x, t))|"))))
				}))
			sliceRapid := a.Have(
				"each slice is of rapid decay on ℝⁿ: x ↦ «append»(x, t) is "+
					"continuous into ℝⁿ⁺¹ and does not shrink the squared norm",
				"∀t:real. «rapid»(n, λx:(num → real). g(«append»(x, t)))",
				Derive(func(b *Argument) {
					t := b.FixAs[Real]("t")
					norm := b.Have(
						"appending t adds t² to the squared norm (AppendDot)",
						"∀x:(num → real). vec⟨n⟩(x) ⇒ ⟪x, x⟫_n ≤ ⟪«append»(x, t), «append»(x, t)⟫_(n + 1)",
						Derive(func(c *Argument) {
							x := c.VecFixAs[Real, DimN]("x")
							c.Show(
								"t² is not negative",
								ByArith(AppendDot.At(x, t)))
						}))
					b.Show(
						"so g after it is of rapid decay on ℝⁿ",
						By(
							norm,
							continuity,
							decay,
							appends[0].At(t),
							RapidCompose.At(
								n,
								b.TermAs[Nat]("n + 1"),
								g,
								b.TermAs[Fun2[Fun[Nat, Real], Nat, Real]]("λx:(num → real). «append»(x, t)"))))
				}))
			decayI := a.Have(
				"by the weighted bound over ℝⁿ at C/(1 + t²)ᵖ, (1 + t²)ᵖ times the slice integral is at most Cπⁿ",
				"∀p:num. ∃C:real. ∀t:real. (&1 + t ^ 2) ^ p * |«sliceIntegral»(g, t)| ≤ C",
				Derive(func(b *Argument) {
					p := b.FixAs[Nat]("p")
					_, atPower := b.UnpackAs[Real](weighted.At(p), "C")
					b.Take(b.TermAs[Real]("C * π ^ n"))
					t := b.FixAs[Real]("t")
					growth := b.TermAs[Real]("&1 + t ^ 2")
					dominated := b.Have(
						"the slice at t obeys the weight with C/(1 + t²)ᵖ",
						"∀x:(num → real). vec⟨n⟩(x) ⇒ |g(«append»(x, t))| * «weight»(x) ≤ C / (&1 + t ^ 2) ^ p",
						Derive(func(c *Argument) {
							x := c.VecFixAs[Real, DimN]("x")
							isVec := c.Assume()
							c.Show(
								"the bound at p divided by the positive (1 + t²)ᵖ",
								ByArith(isVec, atPower.At(t, x), real_pow.PowPos.At(growth, p)))
						}))
					b.Show(
						"the weighted bound on the slice, times (1 + t²)ᵖ",
						ByArith(
							dominated,
							sliceRapid.At(t),
							bounded.At(
								b.TermAs[Fun[Fun[Nat, Real], Real]]("λx:(num → real). g(«append»(x, t))"),
								b.TermAs[Real]("C / (&1 + t ^ 2) ^ p")),
							real_pow.PowPos.At(growth, p),
							real_order_ring.LessEqMulLeft.At(
								b.TermAs[Real]("(&1 + t ^ 2) ^ p"),
								b.TermAs[Real]("|«sliceIntegral»(g, t)|"),
								b.TermAs[Real]("C / (&1 + t ^ 2) ^ p * π ^ n"))))
				}))
			D, sliceBound := a.ObtainAs[Real](
				"the slices obey the weight over ℝⁿ times 1 + t² with one bound D, the estimate at the power 1",
				"∃D:real. ∀t:real. ∀x:(num → real). "+
					"    vec⟨n⟩(x) ⇒ (&1 + t ^ 2) * |g(«append»(x, t))| * «weight»(x) ≤ D",
				ByArith(weighted.At(a.TermAs[Nat]("1"))),
				Named("D"))
			estimate := a.Conjuncts(
				GroupPremises(bounded, limits, continuity, sliceBound, At(slice, n, g, D)),
				"so the slice integral is continuous",
				"and at most Dπⁿ/(1 + t²)")
			integrable := a.Have(
				"the slice integral is Lebesgue integrable: continuous, so "+
					"measurable, and at most a multiple of 1/(1 + t²), whose integral is π",
				"lebesgue_integrable(«sliceIntegral»(g))",
				By(
					estimate[0],
					estimate[1],
					lebesgue_riemann.ArctanIntegralScale.At(a.TermAs[Real]("D * π ^ n")),
					lebesgue_integral.LebesgueIntegrableIff.At(J),
					lebesgue_integral.ContinuousLebesgueMeasurable.At(J),
					measure_integral.IntegrableDominated.At(
						reals,
						lebesgue,
						μ,
						J,
						a.TermAs[Fun[Real, Real]]("λt:real. D * π ^ n * (&1 / (&1 + t ^ 2))"))))
			a.Show(
				"each slice is «rapid», and the slice integral is continuous, decreases rapidly and is integrable",
				By(sliceRapid, estimate[0], decayI, integrable))
		})
	}),
})}

// RapidInnerIntegral — integrating a continuous function of rapid decay on
// ℝⁿ⁺ᵐ over its first n coordinates leaves one on ℝᵐ. At z = «join»(x, y)
// the square length is ⟪x, x⟫ + ⟪y, y⟫ (JoinDot), so both 1 + ⟪y, y⟫ and,
// through WeightPowerBound, the weight Πᵢ (1 + x(i)²) are bounded by powers of
// 1 + ⟪z, z⟫: g's bound at the power n + p bounds (1 + ⟪y, y⟫)ᵖ times a
// slice under the weight, and IntegralWeighted bounds (1 + ⟪y, y⟫)ᵖ times the
// inner integral. Its limit carries a sequence y_k → y of ℝᵐ to the inner
// integrals under the bound at the power 0, the slices converging at every
// x by continuity of g (JoinSlicesContinuous); a map between metric spaces
// that keeps the limits of sequences is continuous
// (complete_metric.ContinuousIffSequential).
var RapidInnerIntegral = rapidInnerIntegralThm{family.Add(registry.ProofEntry{
	Name: "RapidInnerIntegral",
	Key:  "prop_bdedf678c83766fe",
	Reading: "At n = 0 the function is g itself, «join»(vec_zero, y) " +
		"being y; at m = 0 it is the one value vec_integral⟨n⟩(g), always " +
		"«rapid»(0). Values at sequences that are not m-vectors are not read.",
	Build: family.Theorem(Statement{
		Binders:    "∀n m:num. ∀g:((num → real) → real).",
		Hypotheses: []string{"«rapid»(n + m, g)"},
		Conclusion: "«rapid»(m, λy:(num → real). vec_integral⟨n⟩(λx:(num → real). g(«join»(x, y))))",
		Abbrev: Abbrev{
			{Name: "inner", Text: "λy:(num → real). vec_integral⟨n⟩(λx:(num → real). g(«join»(x, y)))"},
		},
	}, func(a *Argument, n, m *Expr[Nat], g *Arrow[Fun[Nat, Real], Real], continuity, decay Fact) {
		inner := a.TermAs[Fun[Fun[Nat, Real], Real]]("«inner»")
		slices := a.Conjuncts(
			GroupPremises(continuity, JoinSlicesContinuous.At(n, m, g)),
			"x ↦ g(«join»(x, y)) is continuous on ℝⁿ at each m-vector y",
			"and y ↦ g(«join»(x, y)) on ℝᵐ at each x")
		xSlices, ySlices := slices[0], slices[1]
		halves := a.Conjuncts(
			IntegralWeighted.At(n),
			"the weighted bound over ℝⁿ",
			"the limit over ℝⁿ")
		bounded, limits := halves[0], halves[1]
		weighted := a.Have(
			"at z = «join»(x, y) the weight and (1 + ⟪y, y⟫)ᵖ are at most powers "+
				"n and p of 1 + ⟪z, z⟫, so g's bound at n + p bounds a slice times both",
			"∀p:num. ∃C:real. ∀y x:(num → real). "+
				"    vec⟨m⟩(y) ⇒ (&1 + ⟪y, y⟫_m) ^ p * |g(«join»(x, y))| * «weight»(x) ≤ C",
			Derive(func(b *Argument) {
				p := b.FixAs[Nat]("p")
				C, atPower := b.UnpackAs[Real](decay.At(b.TermAs[Nat]("n + p")), "C")
				b.Take(C)
				y := b.VecFixAs[Real, DimM]("y")
				x := b.VecFixAs[Real, DimN]("x")
				isVec := b.Assume()
				base := b.TermAs[Real]("&1 + ⟪«join»(x, y), «join»(x, y)⟫_(n + m)")
				growth := b.TermAs[Real]("&1 + ⟪y, y⟫_m")
				powers := b.Have(
					"the weight times (1 + ⟪y, y⟫)ᵖ is at most (1 + ⟪z, z⟫)ⁿ⁺ᵖ",
					"«weight»(x) * (&1 + ⟪y, y⟫_m) ^ p ≤ (&1 + ⟪«join»(x, y), «join»(x, y)⟫_(n + m)) ^ (n + p)",
					ByArith(
						JoinDot.At(x, y),
						WeightPowerBound.At(x),
						euclidean.DotPosLe.At(x),
						euclidean.DotPosLe.At(y),
						real_pow.PowMonoBase.At(b.TermAs[Real]("&1 + ⟪x, x⟫_n"), base, n),
						real_pow.PowMonoBase.At(growth, base, p),
						real_product.Nonneg.At(
							b.TermAs[Set[Nat]]("{i:num | i < n}"),
							b.TermAs[Fun[Nat, Real]]("λi:num. &1 + x(i) ^ 2")),
						real_pow.PowNonneg.At(growth, p),
						real_order_ring.LessEqMul2.At(
							b.TermAs[Real]("«weight»(x)"),
							b.TermAs[Real]("(&1 + ⟪«join»(x, y), «join»(x, y)⟫_(n + m)) ^ n"),
							b.TermAs[Real]("(&1 + ⟪y, y⟫_m) ^ p"),
							b.TermAs[Real]("(&1 + ⟪«join»(x, y), «join»(x, y)⟫_(n + m)) ^ p")),
						real_pow.PowAdd.At(base, n, p)))
				b.Show(
					"so g's bound at the power n + p, at the (n + m)-vector z, bounds the product",
					ByArith(
						powers,
						JoinVec.At(n, x, proof.Inhabit(y, isVec)),
						atPower.At(b.TermAs[Fun[Nat, Real]]("«join»(x, y)")),
						real_order_ring.LessEqMulRight.At(
							b.TermAs[Real]("«weight»(x) * (&1 + ⟪y, y⟫_m) ^ p"),
							b.TermAs[Real]("(&1 + ⟪«join»(x, y), «join»(x, y)⟫_(n + m)) ^ (n + p)"),
							b.TermAs[Real]("|g(«join»(x, y))|"))))
			}))
		innerDecay := a.Have(
			"by the weighted bound over ℝⁿ at C/(1 + ⟪y, y⟫)ᵖ, "+
				"(1 + ⟪y, y⟫)ᵖ times the inner integral is at most Cπⁿ",
			"∀p:num. ∃C:real. ∀y:(num → real). vec⟨m⟩(y) ⇒ (&1 + ⟪y, y⟫_m) ^ p * |«inner»(y)| ≤ C",
			Derive(func(b *Argument) {
				p := b.FixAs[Nat]("p")
				_, atPower := b.UnpackAs[Real](weighted.At(p), "C")
				b.Take(b.TermAs[Real]("C * π ^ n"))
				y := b.VecFixAs[Real, DimM]("y")
				isVec := b.Assume()
				growth := b.TermAs[Real]("&1 + ⟪y, y⟫_m")
				dominated := b.Have(
					"the slice at y obeys the weight with C/(1 + ⟪y, y⟫)ᵖ",
					"∀x:(num → real). vec⟨n⟩(x) ⇒ |g(«join»(x, y))| * «weight»(x) ≤ C / (&1 + ⟪y, y⟫_m) ^ p",
					Derive(func(c *Argument) {
						x := c.VecFixAs[Real, DimN]("x")
						c.Assume()
						c.Show(
							"the bound at p divided by the positive (1 + ⟪y, y⟫)ᵖ",
							ByArith(isVec, atPower.At(y, x), real_pow.PowPos.At(growth, p), euclidean.DotPosLe.At(y)))
					}))
				b.Show(
					"the weighted bound on the slice, times (1 + ⟪y, y⟫)ᵖ",
					ByArith(
						dominated,
						isVec,
						xSlices.At(y),
						bounded.At(
							b.TermAs[Fun[Fun[Nat, Real], Real]]("λx:(num → real). g(«join»(x, y))"),
							b.TermAs[Real]("C / (&1 + ⟪y, y⟫_m) ^ p")),
						real_pow.PowPos.At(growth, p),
						euclidean.DotPosLe.At(y),
						real_order_ring.LessEqMulLeft.At(
							b.TermAs[Real]("(&1 + ⟪y, y⟫_m) ^ p"),
							b.TermAs[Real]("|«inner»(y)|"),
							b.TermAs[Real]("C / (&1 + ⟪y, y⟫_m) ^ p * π ^ n"))))
			}))
		continuous := a.Have(
			"the inner integral is continuous on ℝᵐ: along y_k → y the slices "+
				"converge under one weight bound, and the limit over ℝⁿ carries that across",
			"continuous_map(euclidean_topology(m), real_topology, «inner»)",
			Derive(func(b *Argument) {
				space := b.TermAs[Set[Fun[Nat, Real]]]("{u:(num → real) | vec⟨m⟩(u)}")
				distance := b.TermAs[Fun2[Fun[Nat, Real], Fun[Nat, Real], Real]]("vec_dist⟨m⟩")
				reals := b.TermAs[Set[Real]]("𝕌")
				lineDistance := b.TermAs[Fun2[Real, Real, Real]]("real_dist")
				M, uniform := b.ObtainAs[Real](
					"the slices obey one weight bound M at every m-vector, the estimate at the power 0",
					"∃M:real. ∀y x:(num → real). vec⟨m⟩(y) ⇒ |g(«join»(x, y))| * «weight»(x) ≤ M",
					ByArith(weighted.At(b.TermAs[Nat]("0"))))
				sequential := b.Have(
					"along a sequence s → l of ℝᵐ the inner integrals converge to the one at l",
					Statement{
						Binders: "∀s:(num → num → real). ∀l:(num → real).",
						Hypotheses: []string{
							"metric_converges_to({u:(num → real) | vec⟨m⟩(u)}, vec_dist⟨m⟩, s, l)",
						},
						Conclusion: "metric_converges_to(𝕌, real_dist, «inner» ∘ s, «inner»(l))",
					},
					Derive(func(c *Argument) {
						c.FixAs[Fun2[Nat, Nat, Real]]("s")
						c.FixAs[Fun[Nat, Real]]("l")
						approach := c.Assume()
						near := c.Conjuncts(
							c.Unfolded(approach, complete_metric.MetricConvergesToDef),
							"l is an m-vector",
							"so is every term of s",
							"every positive distance about l holds a tail of s")
						pointwise := c.Have(
							"at each x the slices along s converge, y ↦ g(«join»(x, y)) being continuous on ℝᵐ",
							"∀x:(num → real). (λk:num. g(«join»(x, s(k)))) ⟶ g(«join»(x, l))",
							Derive(func(d *Argument) {
								x := d.FixAs[Fun[Nat, Real]]("x")
								image := d.Have(
									"y ↦ g(«join»(x, y)) is continuous on ℝᵐ, so it "+
										"carries s → l to a limit for the distance of the line",
									"metric_converges_to(𝕌, real_dist, (λy:(num → real). g(«join»(x, y))) ∘ s, g(«join»(x, l)))",
									By(
										approach,
										ySlices.At(x),
										euclidean_topology.EuclideanTopologyDef.At(m),
										real_topology.RealTopologyMetric,
										euclidean.EuclideanMetric.At(m),
										real_topology.RealMetric,
										complete_metric.ContinuousIffSequential.At(
											space,
											distance,
											reals,
											lineDistance,
											d.TermAs[Fun[Fun[Nat, Real], Real]]("λy:(num → real). g(«join»(x, y))"))))
								values := d.Simplified(image, Fwd(functions.ComposeApply))
								d.Show(
									"which is the convergence of the reals g(«join»(x, s(k)))",
									By(values, real_topology.ConvergesIffMetric))
							}))
						integrals := c.Have(
							"the limit over ℝⁿ carries the slices' convergence to their integrals, under the one bound M",
							"(λk:num. «inner»(s(k))) ⟶ «inner»(l)",
							By(
								near[1],
								xSlices,
								uniform,
								pointwise,
								limits.At(
									c.TermAs[Fun[Nat, Fun[Fun[Nat, Real], Real]]](
										"λk:num. λx:(num → real). g(«join»(x, s(k)))"),
									c.TermAs[Fun[Fun[Nat, Real], Real]]("λx:(num → real). g(«join»(x, l))"),
									M)))
						c.Show(
							"which is the convergence for the distance of the line",
							Simp(Fwd(functions.ComposeApply)),
							By(integrals, real_topology.ConvergesIffMetric))
					}))
				b.Show(
					"a map between metric spaces that keeps the limits of sequences is continuous",
					Simp(Fwd(euclidean_topology.EuclideanTopologyDef), Fwd(real_topology.RealTopologyMetric)),
					By(
						sequential,
						euclidean.EuclideanMetric.At(m),
						real_topology.RealMetric,
						set_basic.InUniv,
						complete_metric.ContinuousIffSequential.At(space, distance, reals, lineDistance, inner)))
			}))
		a.Show(
			"the inner integral is continuous on ℝᵐ and decreases rapidly",
			By(continuous, innerDecay))
	}),
})}

// RapidLastIntegral — integrating a function of rapid decay on ℝⁿ⁺¹ over its
// last coordinate leaves one of rapid decay on ℝⁿ. Moving the first
// coordinate of ℝ¹⁺ⁿ last is continuous and keeps the squared norm, so g
// read after the move is of rapid decay on ℝ¹⁺ⁿ (RapidCompose); its
// integral over the first coordinate is of rapid decay on ℝⁿ
// (RapidInnerIntegral at 1), and at y it is the line integral of g along the
// last coordinate.
var RapidLastIntegral = rapidLastIntegralThm{family.Add(registry.ProofEntry{
	Name: "RapidLastIntegral",
	Key:  "prop_4bf938e53e718db4",
	Build: family.Theorem(Statement{
		Binders:    "∀n:num. ∀g:((num → real) → real).",
		Hypotheses: []string{"«rapid»(n + 1, g)"},
		Conclusion: "«rapid»(n, λx:(num → real). lebesgue_integral(λt:real. g(«append»(x, t))))",
		Abbrev: Abbrev{
			{Name: "rotate", Text: "λw:(num → real). λi:num. COND(i = n, w(0), w(i + 1))"},
		},
	}, func(a *Argument, n *Expr[Nat], g *Arrow[Fun[Nat, Real], Real], rapid Fact) {
		source := a.TermAs[Nat]("1 + n")
		rotate := a.TermAs[Fun2[Fun[Nat, Real], Nat, Real]]("«rotate»")
		coordinates := a.Have(
			"each coordinate of the moved vector is a coordinate of w",
			Statement{
				Binders:    "∀i:num.",
				Hypotheses: []string{"i < n + 1"},
				Conclusion: "continuous_map(euclidean_topology(1 + n), " +
					"    real_topology, " +
					"    λw:(num → real). «rotate»(w, i))",
			},
			Derive(func(b *Argument) {
				b.FixAs[Nat]("i")
				b.Assume()
				b.Cases(b.Term("i = n"))
				b.When(
					"coordinate n is w(0)",
					func(c *Argument, last Fact) {
						c.Show(
							"which is continuous",
							By(last, euclidean_topology.CoordinateContinuous.At(source, c.TermAs[Nat]("0"))))
					})
				b.Otherwise(
					"a coordinate i below n is w(i + 1)",
					func(c *Argument, earlier Fact) {
						c.Show(
							"which is continuous",
							By(earlier, euclidean_topology.CoordinateContinuous.At(source, c.TermAs[Nat]("i + 1"))))
					})
			}))
		vectors := a.Have(
			"the move carries ℝ¹⁺ⁿ into ℝⁿ⁺¹: past n both vectors vanish",
			"∀w:(num → real). w ∈ ⋃euclidean_topology(1 + n) ⇒ vec⟨n + 1⟩(«rotate»(w))",
			Derive(func(b *Argument) {
				b.FixAs[Fun[Nat, Real]]("w")
				inSpace := b.Assume()
				short := b.Unfolded(
					b.Have(
						"w is a (1 + n)-vector",
						"vec⟨1 + n⟩(w)",
						BySets(inSpace, euclidean_topology.EuclideanSpace.At(source))),
					vec_space.VecDef)
				b.Show(
					"coordinate i of the moved vector, past n, is w(i + 1), which vanishes",
					Unfold(vec_space.VecDef),
					Derive(func(c *Argument) {
						c.FixAs[Nat]("i")
						c.Show(
							"i + 1 lies past n",
							ByArith(short.At(c.TermAs[Nat]("i + 1"))))
					}))
			}))
		continuity := a.Have(
			"so the move is continuous from ℝ¹⁺ⁿ to ℝⁿ⁺¹, coordinate by coordinate",
			"continuous_map(euclidean_topology(1 + n), euclidean_topology(n + 1), «rotate»)",
			By(
				vectors,
				coordinates,
				euclidean_topology.EuclideanTopology.At(source),
				euclidean_topology.ContinuousIffCoordinates.At(
					a.TermAs[Nat]("n + 1"),
					a.TermAs[Set[Set[Fun[Nat, Real]]]]("euclidean_topology(1 + n)"),
					rotate)))
		norm := a.Have(
			"the move keeps the squared norm, both being w(0)² and the squares of w(1), …, w(n)",
			"∀w:(num → real). vec⟨1 + n⟩(w) ⇒ ⟪w, w⟫_(1 + n) ≤ ⟪«rotate»(w), «rotate»(w)⟫_(n + 1)",
			Derive(func(b *Argument) {
				b.FixAs[Fun[Nat, Real]]("w")
				rest := b.VecAs[Real, DimN]("λi:num. w(i + 1)")
				regroup := b.Have(
					"w is w(0) joined to its other coordinates",
					"∀i:num. COND(i < 1, w(i), w(i - 1 + 1)) = w(i)",
					Derive(func(c *Argument) {
						c.FixAs[Nat]("i")
						c.Cases(c.Term("i < 1"))
						c.When(
							"coordinate 0 is read from w directly",
							func(d *Argument, first Fact) {
								d.Show(
									"both are w(i)",
									By(first))
							})
						c.Otherwise(
							"past coordinate 0 the join reads w at i − 1 + 1",
							func(d *Argument, past Fact) {
								back := d.Have(
									"which is i",
									"i - 1 + 1 = i",
									ByArith(past))
								d.Show(
									"both are w(i)",
									By(Normalized, past, back))
							})
					}))
				split := b.Simplified(JoinDot.At(b.VecAt[Real](b.TermAs[Nat]("1"), "w"), rest), Fwd(regroup))
				first := b.Have(
					"the form over ℝ¹ is the square of w(0)",
					"⟪w, w⟫_1 = w(0) * w(0)",
					Simp(Fwd(euclidean.DotIsSum), Fwd(nat_arith.OneIsSucZero), Fwd(real_sum.BelowClauses)),
					ByArith())
				b.Show(
					"both forms are w(0)² and the form over ℝⁿ of w's other coordinates",
					ByArith(split, first, AppendDot.At(rest, b.TermAs[Real]("w(0)"))))
			}))
		rotated := a.Have(
			"so g read after the move is of rapid decay on ℝ¹⁺ⁿ",
			"«rapid»(1 + n, λw:(num → real). g(«rotate»(w)))",
			By(norm, rapid, continuity, RapidCompose.At(source, a.TermAs[Nat]("n + 1"), g, rotate)))
		line := a.Have(
			"over ℝ¹ the integral of g after the move, at y, is the line integral of g along coordinate n at y",
			"∀y:(num → real). "+
				"    vec_integral⟨1⟩(λx:(num → real). g(«rotate»(λi:num. COND(i < 1, x(i), y(i - 1))))) = "+
				"    lebesgue_integral(λt:real. g(«append»(y, t)))",
			Derive(func(b *Argument) {
				b.FixAs[Fun[Nat, Real]]("y")
				b.Show(
					"the integral over ℝ¹ is the line integral of the values at t put at coordinate 0",
					Simp(Fwd(nat_arith.OneIsSucZero), Fwd(VecIntegralDef)),
					ByArith())
			}))
		a.Show(
			"so integrating out the last coordinate is integrating "+
				"the moved g over its first, which is of rapid decay",
			Simp(Rev(line)),
			By(
				rotated,
				RapidInnerIntegral.At(
					a.TermAs[Nat]("1"),
					n,
					a.TermAs[Fun[Fun[Nat, Real], Real]]("λw:(num → real). g(«rotate»(w))"))))
	}),
})}
