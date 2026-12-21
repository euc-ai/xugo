// real_valued.go — continuous real functions on a space, combined.
// Continuity at a point reads in ε form: some open set about the point is
// carried within ε of the value there. It combines first: a function of
// two reals continuous at the pair of values carries two real functions
// continuous at x to one continuous at x, so their sum and their product
// are. A constant real function is continuous. Continuity being continuity
// at every point, the same laws hold for continuous functions, and by
// induction for a finite sum; the negative of one is its product with −1.
// The distance from a fixed point of a metric space is continuous. What
// composing with a continuous function of the line gives is
// continuous.Compose after real_continuous's laws. On a nonempty compact
// set such a function attains a least value and a greatest one, and so a
// greatest one on an inhabited set cut out by continuous constraints
// inside a compact set.

package real_valued

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/real/real_order_ring"
	"github.com/euc-ai/xugo/library/proofs/real/real_ring"
	"github.com/euc-ai/xugo/library/proofs/real/real_sgn_abs"
	"github.com/euc-ai/xugo/library/proofs/real/real_topology"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/topology/compact"
	"github.com/euc-ai/xugo/library/proofs/topology/continuous"
	"github.com/euc-ai/xugo/library/proofs/topology/metric_space"
	"github.com/euc-ai/xugo/library/proofs/topology/topological_space"
	"github.com/euc-ai/xugo/library/registry"
)

// ---------------------------------------------------------------------------
// Continuity at a point
// ---------------------------------------------------------------------------

// ContinuousAtRealIff — a real function is continuous at x exactly when x
// is a point of the space and, for every ε > 0, some open set about x is
// carried within ε of f(x). Forward, the interval of radius ε about f(x)
// is an open set about it. Backward, an open set about f(x) holds the
// interval of some radius ε about it, and the open set about x that ε
// gives is carried into that interval.
var ContinuousAtRealIff = continuousAtRealIffThm{family.Add(registry.ProofEntry{
	Name: "ContinuousAtRealIff",
	Key:  "prop_5628654015b685d7",
	Build: family.Theorem("∀T:set(set(A)). ∀f:(A → real). ∀x:A. "+
		"    continuous_map_at(T, real_topology, f, x) ⇔ "+
		"    x ∈ ⋃T ∧ ∀ε:real. &0 < ε ⇒ ∃u:set(A). u ∈ T ∧ x ∈ u ∧ ∀y:A. y ∈ u ⇒ |f(y) - f(x)| < ε",
		func(a *Argument, T *Expr[Set[Set[A]]], f *Arrow[A, Real], x *Expr[A]) {
			a.Iff()
			a.Forward(
				"the interval of radius ε about f(x) is an open set about f(x)",
				func(b *Argument, continuity Fact) {
					atX := b.Conjuncts(
						b.Unfolded(continuity, continuous.ContinuousMapAtDef),
						"x is a point of the space",
						"f(x) is a point of the line",
						"every open set about f(x) receives an open set about x")
					within := b.Have(
						"for every ε > 0 some open set about x is carried within ε of f(x)",
						"∀ε:real. &0 < ε ⇒ ∃u:set(A). u ∈ T ∧ x ∈ u ∧ ∀y:A. y ∈ u ⇒ |f(y) - f(x)| < ε",
						Derive(func(c *Argument) {
							ε := c.FixAs[Real]("ε")
							positive := c.Assume()
							c.Show(
								"the interval of radius ε about f(x) is open and holds f(x), as |f(x) − f(x)| = 0 < ε",
								ByArith(
									atX[2].At(c.TermAs[Set[Real]]("{t:real | |t - f(x)| < ε}")),
									positive,
									real_topology.BallOpen.At(f.Apply(x), ε)))
						}))
					b.Show(
						"and x is a point of the space",
						By(atX[0], within))
				})
			a.Backward(
				"an open set about f(x) holds an interval about it, into which an open set about x is carried",
				func(b *Argument, epsilon Fact) {
					parts := b.Conjuncts(
						epsilon,
						"x is a point of the space",
						"for every ε > 0 some open set about x is carried within ε of f(x)")
					receives := b.Have(
						"every open set v about f(x) receives an open set about x",
						"∀v:set(real). v ∈ real_topology ∧ f(x) ∈ v ⇒ ∃u:set(A). u ∈ T ∧ x ∈ u ∧ ∀y:A. y ∈ u ⇒ f(y) ∈ v",
						Derive(func(c *Argument) {
							v := c.FixAs[Set[Real]]("v")
							around := c.Assume()
							ε, interval := c.ObtainAs[Real](
								"v holds the interval of some radius ε about f(x)",
								"∃ε:real. &0 < ε ∧ ∀t:real. |t - f(x)| < ε ⇒ t ∈ v",
								By(around, real_topology.OpenIff.At(v)))
							radius := c.Conjuncts(
								interval,
								"ε is positive",
								"the interval of radius ε lies in v")
							u, near := c.ObtainAs[Set[A]](
								"some open u about x is carried within ε of f(x)",
								"∃u:set(A). u ∈ T ∧ x ∈ u ∧ ∀y:A. y ∈ u ⇒ |f(y) - f(x)| < ε",
								By(parts[1].At(ε), radius[0]))
							c.Take(u)
							c.Show(
								"so into the interval, inside v",
								By(near, radius[1]))
						}))
					b.Show(
						"so f, whose value at x is a real, is continuous at x",
						Simp(Fwd(continuous.ContinuousMapAtDef)),
						By(parts[0], receives, real_topology.RealSpace, set_basic.InUniv))
				})
		}),
})}

// ContinuousAtRealJoint — a function F of two reals, continuous at (f(x),
// g(x)), carries two real functions continuous at x to one continuous at
// x. An open v about the value at x holds an interval of radius ε about
// it, the continuity of F gives a radius δ for ε, and the open sets about
// x that f and g carry within δ of f(x) and g(x) (ContinuousAtRealIff)
// meet in an open set about x that the composite carries into v.
var ContinuousAtRealJoint = continuousAtRealJointThm{family.Add(registry.ProofEntry{
	Name: "ContinuousAtRealJoint",
	Key:  "prop_6ff91b9c8a7b9d26",
	Build: family.Theorem(Statement{
		Binders: "∀T:set(set(A)). ∀f g:(A → real). ∀F:(real → real → real). ∀x:A.",
		Hypotheses: []string{
			"is_topology(T)",
			"continuous_map_at(T, real_topology, f, x)",
			"continuous_map_at(T, real_topology, g, x)",
			"∀ε:real. " +
				"    &0 < ε ⇒ " +
				"    ∃δ:real. &0 < δ ∧ ∀c d:real. |c - f(x)| < δ ∧ |d - g(x)| < δ ⇒ |F(c, d) - F(f(x), g(x))| < ε",
		},
		Conclusion: "continuous_map_at(T, real_topology, λy:A. F(f(y), g(y)), x)",
	}, func(
		a *Argument,
		T *Expr[Set[Set[A]]],
		f, g *Arrow[A, Real],
		F *Arrow2[Real, Real, Real],
		x *Expr[A],
		topology, fContinuous, gContinuous, joint Fact,
	) {
		atF := a.Conjuncts(
			a.Simplified(fContinuous, Fwd(ContinuousAtRealIff)),
			"x is a point of the space",
			"for every ε > 0 some open set about x is carried within ε of f(x)")
		atG := a.Conjuncts(
			a.Simplified(gContinuous, Fwd(ContinuousAtRealIff)),
			"x is a point of the space",
			"for every ε > 0 some open set about x is carried within ε of g(x)")
		receives := a.Have(
			"every open set v about F(f(x), g(x)) receives an open set about x",
			Statement{
				Binders:    "∀v:set(real).",
				Hypotheses: []string{"v ∈ real_topology", "F(f(x), g(x)) ∈ v"},
				Conclusion: "∃u:set(A). u ∈ T ∧ x ∈ u ∧ ∀y:A. y ∈ u ⇒ F(f(y), g(y)) ∈ v",
			},
			Derive(func(b *Argument) {
				v := b.FixAs[Set[Real]]("v")
				around := b.Assume()
				ε, interval := b.ObtainAs[Real](
					"v holds the interval of some radius ε about F(f(x), g(x))",
					"∃ε:real. &0 < ε ∧ ∀t:real. |t - F(f(x), g(x))| < ε ⇒ t ∈ v",
					By(around, real_topology.OpenIff.At(v)))
				radius := b.Conjuncts(
					interval,
					"ε is positive",
					"the interval of radius ε lies in v")
				δ, keeps := b.ObtainAs[Real](
					"the continuity of F at (f(x), g(x)) gives a radius δ for ε",
					"∃δ:real. &0 < δ ∧ ∀c d:real. |c - f(x)| < δ ∧ |d - g(x)| < δ ⇒ |F(c, d) - F(f(x), g(x))| < ε",
					By(joint.At(ε), radius[0]))
				clauses := b.Conjuncts(
					keeps,
					"δ is positive",
					"arguments within δ of f(x) and g(x) keep F within ε of its value")
				u1, nearF := b.ObtainAs[Set[A]](
					"f carries some open u₁ about x within δ of f(x)",
					"∃u₁:set(A). u₁ ∈ T ∧ x ∈ u₁ ∧ ∀y:A. y ∈ u₁ ⇒ |f(y) - f(x)| < δ",
					By(atF[1].At(δ), clauses[0]))
				u2, nearG := b.ObtainAs[Set[A]](
					"and g some open u₂ about x within δ of g(x)",
					"∃u₂:set(A). u₂ ∈ T ∧ x ∈ u₂ ∧ ∀y:A. y ∈ u₂ ⇒ |g(y) - g(x)| < δ",
					By(atG[1].At(δ), clauses[0]))
				closeF := b.Conjuncts(
					nearF,
					"u₁ is open",
					"x lies in u₁",
					"f moves by less than δ on u₁")
				closeG := b.Conjuncts(
					nearG,
					"u₂ is open",
					"x lies in u₂",
					"g moves by less than δ on u₂")
				within := b.Have(
					"on u₁ and u₂ together F(f(y), g(y)) lies within ε of F(f(x), g(x)), so in v",
					"∀y:A. y ∈ u₁ ∧ y ∈ u₂ ⇒ F(f(y), g(y)) ∈ v",
					Derive(func(c *Argument) {
						y := c.FixAs[A]("y")
						inBoth := c.Conjuncts(
							c.Assume(),
							"y lies in u₁",
							"y lies in u₂")
						c.Show(
							"f(y) and g(y) lie within δ of f(x) and g(x), so F(f(y), g(y)) lies within ε of its value at x",
							By(
								GroupPremises(inBoth[0], closeF[2].At(y)),
								GroupPremises(inBoth[1], closeG[2].At(y)),
								clauses[1].At(f.Apply(y), g.Apply(y)),
								radius[1].At(F.Apply(f.Apply(y), g.Apply(y)))))
					}))
				b.Take(b.TermAs[Set[A]]("u₁ ∩ u₂"))
				b.Show(
					"u₁ ∩ u₂ is open and holds x, and the composite carries it into v",
					By(
						topology,
						closeF[0],
						closeF[1],
						closeG[0],
						closeG[1],
						within,
						topological_space.InterOpen.At(T, u1, u2),
						set_basic.InInter))
			}))
		a.Show(
			"so the composite, whose value at x is a real, is continuous at x",
			Simp(Fwd(continuous.ContinuousMapAtDef)),
			By(atF[0], receives, real_topology.RealSpace, set_basic.InUniv))
	}),
})}

// ContinuousAtRealAdd — the sum of two real functions continuous at x is
// continuous at x: addition is continuous at (f(x), g(x)), since moving
// each term by less than ε/2 moves the sum by less than ε.
var ContinuousAtRealAdd = continuousAtRealAddThm{family.Add(registry.ProofEntry{
	Name: "ContinuousAtRealAdd",
	Key:  "prop_5a8d95a9165d3475",
	Build: family.Theorem(Statement{
		Binders: "∀T:set(set(A)). ∀f g:(A → real). ∀x:A.",
		Hypotheses: []string{
			"is_topology(T)",
			"continuous_map_at(T, real_topology, f, x)",
			"continuous_map_at(T, real_topology, g, x)",
		},
		Conclusion: "continuous_map_at(T, real_topology, λy:A. f(y) + g(y), x)",
	}, func(a *Argument, T *Expr[Set[Set[A]]], f, g *Arrow[A, Real], x *Expr[A], h Fact) {
		estimate := a.Have(
			"moving each term by less than ε/2 moves the sum by less than ε",
			Statement{
				Binders: "∀a b ε:real.",
				Hypotheses: []string{
					"&0 < ε",
				},
				Conclusion: "∃δ:real. &0 < δ ∧ (∀c d:real. |c - a| < δ ∧ |d - b| < δ ⇒ |c + d - (a + b)| < ε)",
			},
			Derive(func(arg *Argument) {
				arg.FixAs[Real]("a")
				arg.FixAs[Real]("b")
				arg.FixAs[Real]("ε")
				positive := arg.Assume()
				arg.Take(arg.TermAs[Real]("ε / &2"))
				arg.Show(
					"half of ε serves, by the triangle inequality",
					ByArith(positive))
			}))
		a.Show(
			"the sum is addition carried along f and g",
			By(h, estimate.At(f.Apply(x), g.Apply(x)), ContinuousAtRealJoint))
	}),
})}

// ContinuousAtRealMul — the product of two real functions continuous at x
// is continuous at x: multiplication is continuous at (f(x), g(x)). About
// a and b, with M = |a| + |b| + 1, the radius δ = ε / (ε + M) is at most 1
// and has δ·M < ε, and for c within δ of a and d within δ of b the
// difference of the products splits as (c − a)·d + a·(d − b), of size at
// most δ·(|b| + 1) + |a|·δ = δ·M.
var ContinuousAtRealMul = continuousAtRealMulThm{family.Add(registry.ProofEntry{
	Name: "ContinuousAtRealMul",
	Key:  "prop_134cee134764be7b",
	Build: family.Theorem(Statement{
		Binders: "∀T:set(set(A)). ∀f g:(A → real). ∀x:A.",
		Hypotheses: []string{
			"is_topology(T)",
			"continuous_map_at(T, real_topology, f, x)",
			"continuous_map_at(T, real_topology, g, x)",
		},
		Conclusion: "continuous_map_at(T, real_topology, λy:A. f(y) * g(y), x)",
	}, func(a *Argument, T *Expr[Set[Set[A]]], f, g *Arrow[A, Real], x *Expr[A], h Fact) {
		estimate := a.Have(
			"moving each factor by less than a radius read off "+
				"the two factors moves the product by less than ε",
			Statement{
				Binders: "∀a b ε:real.",
				Hypotheses: []string{
					"&0 < ε",
				},
				Conclusion: "∃δ:real. &0 < δ ∧ (∀c d:real. |c - a| < δ ∧ |d - b| < δ ⇒ |c * d - a * b| < ε)",
			},
			Derive(func(arg *Argument) {
				arg.FixAs[Real]("a")
				arg.FixAs[Real]("b")
				arg.FixAs[Real]("ε")
				positive := arg.Assume()
				_, MEq := arg.LetAs[Real]("M", "|a| + |b| + &1")
				large := arg.Have(
					"M is at least 1",
					"&1 ≤ M",
					ByArith(MEq))
				δ, δEq := arg.LetAs[Real]("δ", "ε / (ε + M)")
				radius := arg.Have(
					"δ is positive and at most 1, and δ·M < δ·(ε + M) = ε",
					"&0 < δ ∧ δ ≤ &1 ∧ δ * M < ε",
					ByArith(δEq, large, positive))
				arg.Take(δ)
				arg.Do(SplitConj(
					Case(
						"the radius δ is positive",
						By(radius)),
					Case(
						"and within it the products differ by at most δ·M",
						Derive(func(inner *Argument) {
							inner.FixAs[Real]("c")
							inner.FixAs[Real]("d")
							near := inner.Assume()
							bounded := inner.Have(
								"d stays within 1 of b, δ being at most 1",
								"|d| ≤ |b| + &1",
								ByArith(near, radius))
							firstTerm := inner.Have(
								"the first term: |c − a| is below δ and |d| at most |b| + 1",
								"|c - a| * |d| ≤ δ * (|b| + &1)",
								ByArith(
									near,
									bounded,
									radius,
									real_sgn_abs.AbsNonneg.At(inner.TermAs[Real]("c - a")),
									real_sgn_abs.AbsNonneg.At(inner.TermAs[Real]("d"))))
							secondTerm := inner.Have(
								"the second term: |d − b| is below δ",
								"|a| * |d - b| ≤ |a| * δ",
								ByArith(near, real_sgn_abs.AbsNonneg.At(inner.TermAs[Real]("a"))))
							chain := inner.CalcLeibniz(
								real_order_ring.OrderCalc(inner.Ctx()),
								inner.TermAs[Real]("|c * d - a * b|"),
								LeLeg(
									inner.TermAs[Real]("|(c - a) * d| + |a * (d - b)|"),
									"c·d − a·b = (c − a)·d + a·(d − b), and the triangle inequality",
									ByArith()),
								EqLeg(
									inner.TermAs[Real]("|c - a| * |d| + |a| * |d - b|"),
									"the absolute value of a product is the product of the absolute values",
									ByArith()),
								LeLeg(
									inner.TermAs[Real]("δ * (|b| + &1) + |a| * δ"),
									"the two bounds add",
									ByArith(firstTerm, secondTerm)),
								EqLeg(
									inner.TermAs[Real]("δ * M"),
									"and δ·(|b| + 1) + |a|·δ is δ·M",
									ByArith(Scaled(δ, MEq))))
							inner.Show(
								"which is below ε",
								ByArith(chain, radius))
						}))))
			}))
		a.Show(
			"the product is multiplication carried along f and g",
			By(h, estimate.At(f.Apply(x), g.Apply(x)), ContinuousAtRealJoint))
	}),
})}

// ---------------------------------------------------------------------------
// Combining continuous real functions
// ---------------------------------------------------------------------------

// ContinuousRealJoint — a function F of two reals, continuous at the pair
// of values (f(x), g(x)) at every point x of the space, carries two
// continuous real functions f and g to a continuous one. Continuity is
// continuity at every point (continuous.ContinuousIffAt), and at a point x
// the composite is continuous by ContinuousAtRealJoint.
var ContinuousRealJoint = continuousRealJointThm{family.Add(registry.ProofEntry{
	Name: "ContinuousRealJoint",
	Key:  "prop_45367a0f6407cb8f",
	Build: family.Theorem(Statement{
		Binders: "∀T:set(set(A)). ∀f g:(A → real). ∀F:(real → real → real).",
		Hypotheses: []string{
			"is_topology(T)",
			"continuous_map(T, real_topology, f)",
			"continuous_map(T, real_topology, g)",
			"∀x:A. " +
				"    x ∈ ⋃T ⇒ " +
				"    ∀ε:real. " +
				"        &0 < ε ⇒ " +
				"        ∃δ:real. " +
				"            &0 < δ ∧ ∀c d:real. |c - f(x)| < δ ∧ |d - g(x)| < δ ⇒ |F(c, d) - F(f(x), g(x))| < ε",
		},
		Conclusion: "continuous_map(T, real_topology, λx:A. F(f(x), g(x)))",
	}, func(
		a *Argument,
		T *Expr[Set[Set[A]]],
		f, g *Arrow[A, Real],
		F *Arrow2[Real, Real, Real],
		topology, fContinuous, gContinuous, joint Fact,
	) {
		line := a.TermAs[Set[Set[Real]]]("real_topology")
		fAt := a.Have(
			"f is continuous at every point of the space",
			"∀x:A. x ∈ ⋃T ⇒ continuous_map_at(T, real_topology, f, x)",
			By(topology, fContinuous, continuous.ContinuousIffAt.At(T, line, f)))
		gAt := a.Have(
			"and so is g",
			"∀x:A. x ∈ ⋃T ⇒ continuous_map_at(T, real_topology, g, x)",
			By(topology, gContinuous, continuous.ContinuousIffAt.At(T, line, g)))
		pointwise := a.Have(
			"so the composite is continuous at every point, F being continuous at the pair of values there",
			"∀x:A. x ∈ ⋃T ⇒ continuous_map_at(T, real_topology, λy:A. F(f(y), g(y)), x)",
			Derive(func(b *Argument) {
				x := b.FixAs[A]("x")
				inSpace := b.Assume()
				b.Show(
					"at x the composite is continuous, f and g being so and F at (f(x), g(x))",
					By(topology, inSpace, fAt.At(x), gAt.At(x), joint.At(x), ContinuousAtRealJoint.At(T, f, g, F, x)))
			}))
		a.Show(
			"and a map continuous at every point is continuous",
			By(
				topology,
				pointwise,
				continuous.ContinuousIffAt.At(T, line, a.TermAs[Fun[A, Real]]("λx:A. F(f(x), g(x))"))))
	}),
})}

// ContinuousRealConstant — a constant real function on a space is
// continuous: its value is a point of the line, and a constant map is
// continuous.
var ContinuousRealConstant = continuousRealConstantThm{family.Add(registry.ProofEntry{
	Name: "ContinuousRealConstant",
	Key:  "prop_2db4d2dc22821531",
	Build: family.Theorem(Statement{
		Binders:    "∀T:set(set(A)). ∀c:real.",
		Hypotheses: []string{"is_topology(T)"},
		Conclusion: "continuous_map(T, real_topology, λx:A. c)",
	}, func(
		a *Argument,
		T *Expr[Set[Set[A]]],
		c *Expr[Real],
		topology topological_space.IsTopologyFact[on.T],
	) {
		a.Show(
			"c is a point of the line, and a map constant at a point of the line is continuous",
			By(
				Normalized,
				real_topology.RealSpace,
				set_basic.InUniv,
				continuous.Constant.Read(topology).At(a.TermAs[Set[Set[Real]]]("real_topology"), c)))
	}),
})}

// ContinuousRealAdd — the sum of two continuous real functions is
// continuous: at every point it is ContinuousAtRealAdd.
var ContinuousRealAdd = continuousRealAddThm{family.Add(registry.ProofEntry{
	Name: "ContinuousRealAdd",
	Key:  "prop_48f21bf73b873814",
	Build: family.Theorem(Statement{
		Binders: "∀T:set(set(A)). ∀f g:(A → real).",
		Hypotheses: []string{
			"is_topology(T)",
			"continuous_map(T, real_topology, f)",
			"continuous_map(T, real_topology, g)",
		},
		Conclusion: "continuous_map(T, real_topology, λx:A. f(x) + g(x))",
	}, func(
		a *Argument,
		T *Expr[Set[Set[A]]],
		f, g *Arrow[A, Real],
		topology, fContinuous, gContinuous Fact,
	) {
		line := a.TermAs[Set[Set[Real]]]("real_topology")
		fAt := a.Have(
			"f is continuous at every point of the space",
			"∀x:A. x ∈ ⋃T ⇒ continuous_map_at(T, real_topology, f, x)",
			By(topology, fContinuous, continuous.ContinuousIffAt.At(T, line, f)))
		gAt := a.Have(
			"and so is g",
			"∀x:A. x ∈ ⋃T ⇒ continuous_map_at(T, real_topology, g, x)",
			By(topology, gContinuous, continuous.ContinuousIffAt.At(T, line, g)))
		pointwise := a.Have(
			"so the sum is continuous at every point",
			"∀x:A. x ∈ ⋃T ⇒ continuous_map_at(T, real_topology, λy:A. f(y) + g(y), x)",
			Derive(func(b *Argument) {
				x := b.FixAs[A]("x")
				inSpace := b.Assume()
				b.Show(
					"at x the sum is continuous, f and g being so",
					By(topology, inSpace, fAt.At(x), gAt.At(x), ContinuousAtRealAdd.At(T, f, g, x)))
			}))
		a.Show(
			"and a map continuous at every point is continuous",
			By(
				topology,
				pointwise,
				continuous.ContinuousIffAt.At(T, line, a.TermAs[Fun[A, Real]]("λx:A. f(x) + g(x)"))))
	}),
})}

// ContinuousRealMul — the product of two continuous real functions is
// continuous: at every point it is ContinuousAtRealMul.
var ContinuousRealMul = continuousRealMulThm{family.Add(registry.ProofEntry{
	Name: "ContinuousRealMul",
	Key:  "prop_1f0af980a9562425",
	Build: family.Theorem(Statement{
		Binders: "∀T:set(set(A)). ∀f g:(A → real).",
		Hypotheses: []string{
			"is_topology(T)",
			"continuous_map(T, real_topology, f)",
			"continuous_map(T, real_topology, g)",
		},
		Conclusion: "continuous_map(T, real_topology, λx:A. f(x) * g(x))",
	}, func(
		a *Argument,
		T *Expr[Set[Set[A]]],
		f, g *Arrow[A, Real],
		topology, fContinuous, gContinuous Fact,
	) {
		line := a.TermAs[Set[Set[Real]]]("real_topology")
		fAt := a.Have(
			"f is continuous at every point of the space",
			"∀x:A. x ∈ ⋃T ⇒ continuous_map_at(T, real_topology, f, x)",
			By(topology, fContinuous, continuous.ContinuousIffAt.At(T, line, f)))
		gAt := a.Have(
			"and so is g",
			"∀x:A. x ∈ ⋃T ⇒ continuous_map_at(T, real_topology, g, x)",
			By(topology, gContinuous, continuous.ContinuousIffAt.At(T, line, g)))
		pointwise := a.Have(
			"so the product is continuous at every point",
			"∀x:A. x ∈ ⋃T ⇒ continuous_map_at(T, real_topology, λy:A. f(y) * g(y), x)",
			Derive(func(b *Argument) {
				x := b.FixAs[A]("x")
				inSpace := b.Assume()
				b.Show(
					"at x the product is continuous, f and g being so",
					By(topology, inSpace, fAt.At(x), gAt.At(x), ContinuousAtRealMul.At(T, f, g, x)))
			}))
		a.Show(
			"and a map continuous at every point is continuous",
			By(
				topology,
				pointwise,
				continuous.ContinuousIffAt.At(T, line, a.TermAs[Fun[A, Real]]("λx:A. f(x) * g(x)"))))
	}),
})}

// ContinuousRealSum — a finite sum of continuous real functions on a
// space is continuous. By induction on the number of terms: the sum of
// none is the constant 0, and the sum of one more term is a continuous
// partial sum plus a continuous summand.
var ContinuousRealSum = continuousRealSumThm{family.Add(registry.ProofEntry{
	Name: "ContinuousRealSum",
	Key:  "prop_7b4264dc2750b413",
	Build: family.Theorem(Statement{
		Binders: "∀T:set(set(A)). ∀F:(num → A → real). ∀k:num.",
		Hypotheses: []string{
			"is_topology(T)",
			"∀j:num. j < k ⇒ continuous_map(T, real_topology, F(j))",
		},
		Conclusion: "continuous_map(T, real_topology, λx:A. Σ_{j<k} F(j, x))",
	}, func(a *Argument, T *Expr[Set[Set[A]]], F *Arrow2[Nat, A, Real], topology Fact) {
		a.Induct("k")
		a.Base(
			"the sum of no terms is the constant 0",
			Simp(Fwd(real_sum.BelowClauses)),
			By(
				topology,
				continuous.Constant.At(T, a.TermAs[Set[Set[Real]]]("real_topology"), a.TermAs[Real]("&0")),
				real_topology.RealSpace,
				set_basic.InUniv))
		a.Step(
			"one more term adds a continuous summand to the continuous partial sum",
			func(b *Argument, partial Fact) {
				terms := b.Assume()
				b.Show(
					"the sum below suc(k) is the sum below k plus the k-th term",
					Simp(Fwd(real_sum.BelowClauses)),
					By(
						partial,
						terms,
						topology,
						nat_order.LessThanSucClause,
						ContinuousRealAdd.At(
							T,
							b.TermAs[Fun[A, Real]]("λx:A. Σ_{j<k} F(j, x)"),
							b.TermAs[Fun[A, Real]]("F(k)"))))
			})
	}),
})}

// ContinuousRealNeg — the negative of a continuous real function is
// continuous: it is the function's product with the constant −1.
var ContinuousRealNeg = continuousRealNegThm{family.Add(registry.ProofEntry{
	Name: "ContinuousRealNeg",
	Key:  "prop_877bce1b624a8561",
	Build: family.Theorem(Statement{
		Binders:    "∀T:set(set(A)). ∀f:(A → real).",
		Hypotheses: []string{"is_topology(T)", "continuous_map(T, real_topology, f)"},
		Conclusion: "continuous_map(T, real_topology, λx:A. -f(x))",
	}, func(a *Argument, T *Expr[Set[Set[A]]], f *Arrow[A, Real], h Fact) {
		constant := a.Have(
			"minus one is a constant continuous map",
			"continuous_map(T, real_topology, λx:A. -&1)",
			By(h, continuous.Constant, real_topology.RealSpace, set_basic.InUniv))
		negative := a.Have(
			"multiplication by minus one preserves continuity",
			"continuous_map(T, real_topology, λx:A. -&1 * f(x))",
			By(h, constant, ContinuousRealMul))
		a.Do(negative.Simp(Fwd(real_ring.NegMinusOne)))
		a.Show(
			"multiplication by minus one is negation",
			By(negative))
	}),
})}

// MetricDistanceContinuous — the distance from a fixed point a of a metric
// space is continuous. The line's topology is the topology of its own
// distance, so continuity is the ε-δ property between two metric spaces,
// and δ = ε serves: by the triangle inequality both ways, the distances
// from a to x and to y differ by at most d(x, y). It lives here because
// the metric chapter sits below the line's topology.
var MetricDistanceContinuous = metricDistanceContinuousThm{family.Add(registry.ProofEntry{
	Name: "MetricDistanceContinuous",
	Key:  "prop_e8e4077b8d8683b9",
	Build: family.Theorem(Statement{
		Binders: "∀M:set(A). ∀d:(A → A → real). ∀a:A.",
		Hypotheses: []string{
			"metric_space(M, d)",
			"a ∈ M",
		},
		Conclusion: "continuous_map(metric_topology(M, d), real_topology, λx:A. d(a, x))",
	}, func(
		arg *Argument,
		M *Expr[Set[A]],
		d *Arrow2[A, A, Real],
		a *Expr[A],
		metric metric_space.MetricSpaceFact[on.M],
		aIn Fact,
	) {
		aM := arg.MemberOf[on.M](a, aIn)
		// The line's topology read as the topology of its distance, and
		// continuity between two metric spaces read as ε-δ.
		arg.Do(
			Simp(Fwd(real_topology.RealTopologyMetric)),
			Simp(Fwd(real_topology.RealMetric), Fwd(metric_space.ContinuousMapIff)))
		arg.Do(SplitConj(
			Case(
				"every distance is a real",
				By(set_basic.InUniv)),
			Case(
				"at every point x of M, δ = ε serves",
				Derive(func(b *Argument) {
					x := b.FixAs[A]("x")
					ε := b.FixAs[Real]("ε")
					given := b.Conjuncts(
						b.Assume(),
						"x is a point of M",
						"and ε is positive")
					xM := b.MemberOf[on.M](x, given[0])
					b.Take(ε)
					b.Do(SplitConj(
						Case(
							"ε is positive",
							By(given[1])),
						Case(
							"a point y of M within ε of x has its distance from a within ε of x's",
							Derive(func(c *Argument) {
								y := c.FixAs[A]("y")
								near := c.Conjuncts(
									c.Assume(),
									"y is a point of M",
									"within ε of x")
								yM := c.MemberOf[on.M](y, near[0])
								c.Do(Unfold(real_sgn_abs.RealDistDef))
								c.Show(
									"by the triangle inequality both ways, the two distances from a differ by at most d(x, y)",
									ByArith(
										metric_space.DistTriangle.Read(metric).At(aM, xM, yM),
										metric_space.DistTriangle.Read(metric).At(aM, yM, xM),
										metric_space.DistSym.Read(metric).At(xM, yM),
										near[1]))
							}))))
				}))))
	}),
})}

// ---------------------------------------------------------------------------
// The extreme value argument
// ---------------------------------------------------------------------------

// ContinuousCompactMinimum — a continuous real function attains a least
// value on a nonempty compact set: its values there form a compact,
// nonempty set of reals, which holds its infimum.
var ContinuousCompactMinimum = continuousCompactMinimumThm{family.Add(registry.ProofEntry{
	Name: "ContinuousCompactMinimum",
	Key:  "prop_61ae0361e09c3b2c",
	Build: family.Theorem(Statement{
		Binders: "∀T:set(set(A)). ∀f:(A → real). ∀K:set(A).",
		Hypotheses: []string{
			"continuous_map(T, real_topology, f)",
			"compact_in(T, K)",
			"K ≠ ∅",
		},
		Conclusion: "∃u:A. u ∈ K ∧ (∀v:A. v ∈ K ⇒ f(u) ≤ f(v))",
	}, func(a *Argument, T *Expr[Set[Set[A]]], f *Arrow[A, Real], K *Expr[Set[A]], h Fact) {
		compactRange := a.Have(
			"the values of f on K form a compact real set",
			"compact_in(real_topology, image(f, K))",
			By(h, continuous.ImageCompact.At(T, a.TermAs[Set[Set[Real]]]("real_topology"), f, K)))
		nonempty := a.Have(
			"K holding a point, the value range is nonempty",
			"image(f, K) ≠ ∅",
			BySets(h))
		least := a.Have(
			"the infimum belongs to the value range and bounds it below",
			"inf(image(f, K)) ∈ image(f, K) ∧ (∀q:real. q ∈ image(f, K) ⇒ inf(image(f, K)) ≤ q)",
			By(nonempty, compactRange, real_topology.InfCompactAttained.At(a.TermAs[Set[Real]]("image(f, K)"))))
		u, attained := a.ObtainAs[A](
			"choose a point attaining that infimum",
			"∃u:A. u ∈ K ∧ f(u) = inf(image(f, K))",
			By(least, set_basic.InImage.At(f, K, a.TermAs[Real]("inf(image(f, K))"))),
			Named("u"))
		a.Take(u)
		a.Show(
			"the attaining point is a least point of K",
			SplitConj(
				Case(
					"it lies in K",
					By(attained)),
				Case(
					"every other point of K has at least the infimum as its value",
					Derive(func(b *Argument) {
						b.FixAs[A]("v")
						inK := b.Assume()
						inRange := b.Have(
							"the value at the other point belongs to the range",
							"f(v) ∈ image(f, K)",
							BySets(inK))
						b.Show(
							"the attaining value is the range infimum",
							By(inRange, attained, least))
					}))))
	}),
})}

// ContinuousCompactMaximum — a continuous real function attains a
// greatest value on a nonempty compact set: its values there form a
// compact, nonempty set of reals, which holds its supremum.
var ContinuousCompactMaximum = continuousCompactMaximumThm{family.Add(registry.ProofEntry{
	Name: "ContinuousCompactMaximum",
	Key:  "prop_902ad49f4557efe1",
	Build: family.Theorem(Statement{
		Binders: "∀T:set(set(A)). ∀f:(A → real). ∀K:set(A).",
		Hypotheses: []string{
			"continuous_map(T, real_topology, f)",
			"compact_in(T, K)",
			"K ≠ ∅",
		},
		Conclusion: "∃u:A. u ∈ K ∧ (∀v:A. v ∈ K ⇒ f(v) ≤ f(u))",
	}, func(a *Argument, T *Expr[Set[Set[A]]], f *Arrow[A, Real], K *Expr[Set[A]], h Fact) {
		compactRange := a.Have(
			"the values of f on K form a compact real set",
			"compact_in(real_topology, image(f, K))",
			By(h, continuous.ImageCompact.At(T, a.TermAs[Set[Set[Real]]]("real_topology"), f, K)))
		nonempty := a.Have(
			"K holding a point, the value range is nonempty",
			"image(f, K) ≠ ∅",
			BySets(h))
		greatest := a.Have(
			"the supremum belongs to the value range and bounds it above",
			"sup(image(f, K)) ∈ image(f, K) ∧ (∀q:real. q ∈ image(f, K) ⇒ q ≤ sup(image(f, K)))",
			By(nonempty, compactRange, real_topology.SupCompactAttained.At(a.TermAs[Set[Real]]("image(f, K)"))))
		u, attained := a.ObtainAs[A](
			"choose a point attaining that supremum",
			"∃u:A. u ∈ K ∧ f(u) = sup(image(f, K))",
			By(greatest, set_basic.InImage.At(f, K, a.TermAs[Real]("sup(image(f, K))"))),
			Named("u"))
		a.Take(u)
		a.Show(
			"the attaining point is a greatest point of K",
			SplitConj(
				Case(
					"it lies in K",
					By(attained)),
				Case(
					"every other point of K has at most the supremum as its value",
					Derive(func(b *Argument) {
						b.FixAs[A]("v")
						inK := b.Assume()
						inRange := b.Have(
							"the value at the other point belongs to the range",
							"f(v) ∈ image(f, K)",
							BySets(inK))
						b.Show(
							"the attaining value is the range supremum",
							By(inRange, attained, greatest))
					}))))
	}),
})}

// ConstrainedMaximum — a continuous real function on a space attains its maximum on the set cut
// out by continuous constraints F(j) ≤ 1, j ∈ J, once that set is inhabited and lies in a
// compact set: each constraint cuts out a closed set, so their intersection is a closed subset
// of a compact set, compact, and the extreme value theorem applies.
var ConstrainedMaximum = constrainedMaximumThm{family.Add(registry.ProofEntry{
	Name: "ConstrainedMaximum",
	Key:  "prop_44ede8eb2c70de57",
	Build: family.Theorem(Statement{
		Binders: "∀T:set(set(A)). ∀J:set(B). ∀F:(B → A → real). ∀f:(A → real). ∀K:set(A). ∀p:A.",
		Hypotheses: []string{
			"is_topology(T)",
			"⋃T = 𝕌",
			"∀j:B. j ∈ J ⇒ continuous_map(T, real_topology, F(j))",
			"continuous_map(T, real_topology, f)",
			"compact_in(K)",
			"∀x:A. (∀j:B. j ∈ J ⇒ F(j, x) ≤ &1) ⇒ x ∈ K",
			"∀j:B. j ∈ J ⇒ F(j, p) ≤ &1",
		},
		Conclusion: "∃u:A. " +
			"    (∀j:B. j ∈ J ⇒ F(j, u) ≤ &1) ∧ (∀v:A. (∀j:B. j ∈ J ⇒ F(j, v) ≤ &1) ⇒ f(v) ≤ f(u))",
	}, func(
		a *Argument,
		T *Expr[Set[Set[A]]],
		J *Expr[Set[B]],
		F *Arrow2[B, A, Real],
		f *Arrow[A, Real],
		K *Expr[Set[A]],
		p *Expr[A],
		topology, whole, constraintsContinuous, objectiveContinuous, compactK, insideK, feasible Fact,
	) {
		line := a.TermAs[Set[Set[Real]]]("real_topology")
		feasibleSet := a.TermAs[Set[A]]("{x:A | ∀j:B. j ∈ J ⇒ F(j, x) ≤ &1}")
		eachClosed := a.Have(
			"each constraint F(j) ≤ 1 cuts out a closed set",
			"∀j:B. j ∈ J ⇒ closed_in(T, (λj:B. {x:A | x ∈ ⋃T ∧ F(j, x) ≤ &1})(j))",
			Derive(func(b *Argument) {
				b.FixAs[B]("j")
				inJ := b.Assume()
				one := b.Have(
					"the constant 1 is continuous on T",
					"continuous_map(T, real_topology, λx:A. &1)",
					By(
						topology,
						continuous.Constant.At(T, line, b.TermAs[Real]("&1")),
						real_topology.RealSpace,
						set_basic.InUniv),
				)
				b.Show(
					"a sublevel set of a continuous function is closed",
					By(
						topology,
						constraintsContinuous,
						inJ,
						one,
						ClosedWhereLessEq.At(
							T, b.TermAs[Fun[A, Real]]("F(j)"), b.TermAs[Fun[A, Real]]("λx:A. &1"))),
				)
			}),
		)
		allClosed := a.Have(
			"so is the set where all of them hold, an intersection of closed sets",
			"closed_in(T, {x:A | ∀j:B. j ∈ J ⇒ x ∈ (λj:B. {x:A | x ∈ ⋃T ∧ F(j, x) ≤ &1})(j)})",
			By(
				topology,
				eachClosed,
				whole,
				topological_space.IndexedIntersClosedWhole.At(
					T,
					J,
					a.TermAs[Fun2[B, A, Bool]]("λj:B. {x:A | x ∈ ⋃T ∧ F(j, x) ≤ &1}"))),
		)
		sameSet := a.Have(
			"every point lies in the space, so that set is the feasible set",
			"{x:A | ∀j:B. j ∈ J ⇒ x ∈ (λj:B. {x:A | x ∈ ⋃T ∧ F(j, x) ≤ &1})(j)} = "+
				"{x:A | ∀j:B. j ∈ J ⇒ F(j, x) ≤ &1}",
			BySets(whole),
		)
		closed := a.Have(
			"the feasible set is closed",
			"closed_in(T, {x:A | ∀j:B. j ∈ J ⇒ F(j, x) ≤ &1})",
			By(sameSet, allClosed),
		)
		inside := a.Have(
			"and lies in K",
			"{x:A | ∀j:B. j ∈ J ⇒ F(j, x) ≤ &1} ⊆ K",
			BySets(insideK),
		)
		compactSet := a.Have(
			"so it is compact, a closed subset of the compact K",
			"compact_in(T, {x:A | ∀j:B. j ∈ J ⇒ F(j, x) ≤ &1})",
			By(closed, compactK, inside, compact.ClosedSubsetCompact.At(T, K, feasibleSet)),
		)
		inhabited := a.Have(
			"it holds p, so it is not empty",
			"{x:A | ∀j:B. j ∈ J ⇒ F(j, x) ≤ &1} ≠ ∅",
			BySets(feasible),
		)
		attained := a.Have(
			"f attains its maximum on the compact feasible set",
			"∃u:A. "+
				"    u ∈ {x:A | ∀j:B. j ∈ J ⇒ F(j, x) ≤ &1} ∧ "+
				"    (∀v:A. v ∈ {x:A | ∀j:B. j ∈ J ⇒ F(j, x) ≤ &1} ⇒ f(v) ≤ f(u))",
			By(inhabited, compactSet, objectiveContinuous, ContinuousCompactMaximum.At(T, f, feasibleSet)),
		)
		a.Show(
			"membership in the feasible set is the constraints",
			BySets(attained),
		)
	}),
})}
