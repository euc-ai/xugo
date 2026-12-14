// integral.go — the integral over the reduced simplex: the points x of ℝᵐ
// with x_i ≥ 0 and Σ x_i ≤ R, written «Δ»(m, R); at R = 1 these are the
// points whose affine coordinates lie in the standard simplex Δᵐ
// (euclidean_simplex.SimplexReading). An integrand there is extended by zero
// outside it, «∫Δ»(m, R, g). The integral over the simplex in ℝᵐ⁺¹ is the
// Riemann integral over the last coordinate t ∈ [0, R] of the integral over
// the simplex of size R − t (NestedIntegral), once that is continuous in t.
// Integrating out the first m coordinates keeps a function uniformly
// continuous and bounded on the simplex (FirstCoordinateIntegral for one
// coordinate, IntegrateOutStep and IntegrateOut by induction on m, the
// remaining coordinates read as parameters), and a function continuous on the
// compact simplex (ReducedSimplexCompact) is such a function
// (SimplexContinuousUniform, through
// euclidean_topology.CompactSubspaceUniformlyContinuous). So the integral over
// the simplex adds (ReducedSimplexIntegralAdd), a constant factor comes out
// of it (ReducedSimplexIntegralScale), integrands agreeing on the simplex
// have one integral (ReducedSimplexIntegralCongruence), and the integral over the
// reduced simplex of size 1 of a finite sum of integrands continuous there is
// the sum of their integrals (ReducedSimplexIntegralSum).
// Three small facts serve these: a sum below k + 1 peels off its first term
// (real_sum.SumBelowPeelFirst), the coordinates of t prepended to q sum to
// t + Σ q (PrependSum) and lie in the simplex for t ∈ [0, R − Σ q]
// (PrependInSimplex), and continuity on a set of the line sees only the
// values there (real_continuous.ContinuousOnCongruence).

package simplex_integral

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/real/lebesgue_riemann"
	"github.com/euc-ai/xugo/library/proofs/real/real_continuous"
	"github.com/euc-ai/xugo/library/proofs/real/real_integral"
	"github.com/euc-ai/xugo/library/proofs/real/real_ring"
	"github.com/euc-ai/xugo/library/proofs/real/real_topology"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_algebra"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/proofs/topology/compact"
	"github.com/euc-ai/xugo/library/proofs/topology/continuous"
	"github.com/euc-ai/xugo/library/proofs/topology/real_valued"
	"github.com/euc-ai/xugo/library/proofs/topology/topological_space"
	"github.com/euc-ai/xugo/library/proofs/vector/euclidean"
	"github.com/euc-ai/xugo/library/proofs/vector/euclidean_simplex"
	"github.com/euc-ai/xugo/library/proofs/vector/euclidean_topology"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_integral"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_space"
	"github.com/euc-ai/xugo/library/registry"
	"github.com/euc-ai/xugo/prover/proof"
)

// point is the Go type of a point of ℝᵐ: a real sequence.
type point = Fun[Nat, Real]

// NestedIntegral — the integral over the reduced simplex of size R in ℝᵐ⁺¹ is
// the Riemann integral over t ∈ [0, R] of the integral over the simplex of
// size R − t of the slice at t, once that slice integral is continuous in t.
// The definition integrates the last coordinate outermost; a point x with t
// appended lies in the simplex of size R exactly when t ≥ 0 and x lies in the
// one of size R − t (appendedPoint), so the slice of the integrand at t ≥ 0 is
// the integrand of the slice integral and at t < 0 it vanishes; the slice
// integral vanishes for t > R, the simplex of negative size being empty. A
// function continuous on [0, R] and zero off it has its Riemann integral for
// Lebesgue integral.
var NestedIntegral = nestedIntegralThm{family.Add(registry.ProofEntry{
	Name: "NestedIntegral",
	Key:  "prop_ae91d43ea7923352",
	Build: family.Sections(Statement{
		Binders: "∀m:num. ∀R:real. ∀g:((num → real) → real).",
		Hypotheses: []string{
			"&0 ≤ R",
			"real_continuous_on(⟦&0, R⟧, «slice»)",
		},
		Conclusion: "«∫Δ»(m + 1, R, g) = real_integral(«slice», &0, R)",
		Abbrev: Abbrev{
			{Name: "slice", Text: "λt:real. «∫Δ»(m, R - t, λx:(num → real). g(«append at»(m, x, t)))"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		appended := appendedPoint(ctx)
		return ctx.Theorem(headline, func(
			a *Argument,
			m *Expr[Nat],
			R *Expr[Real],
			g *Arrow[Fun[Nat, Real], Real],
			nonnegative, continuity Fact,
		) {
			unfolded := a.Have(
				"the definition integrates the last coordinate outermost",
				"«∫Δ»(m + 1, R, g) = "+
					"lebesgue_integral(λt:real. "+
					"        vec_integral⟨m⟩(λx:(num → real). "+
					"                COND(«append at»(m, x, t) ∈ «Δ»(m + 1, R), g(«append at»(m, x, t)), &0)))",
				By(vec_integral.VecIntegralDef, nat_arith.Add1.At(m)))
			slices := a.Have(
				"at t ≥ 0 the slice of the integrand is the integrand "+
					"of the slice integral, and at t < 0 it vanishes",
				"∀t:real. "+
					"    vec_integral⟨m⟩(λx:(num → real). "+
					"            COND(«append at»(m, x, t) ∈ «Δ»(m + 1, R), g(«append at»(m, x, t)), &0)) = "+
					"    COND(&0 ≤ t, «slice»(t), &0)",
				Derive(func(b *Argument) {
					t := b.FixAs[Real]("t")
					b.Cases(b.Term("&0 ≤ t"))
					b.When(
						"at t ≥ 0 the appended point lies in the simplex of size R when x lies in the one of size R − t",
						func(c *Argument, after Fact) {
							agree := c.Have(
								"the two integrands agree at every m-vector",
								Statement{
									Binders: "∀x:(num → real).",
									Hypotheses: []string{
										"vec⟨m⟩(x)",
									},
									Conclusion: "COND(«append at»(m, x, t) ∈ «Δ»(m + 1, R), g(«append at»(m, x, t)), &0) = " +
										"COND(x ∈ «Δ»(m, R - t), g(«append at»(m, x, t)), &0)",
								},
								Derive(func(d *Argument) {
									x := d.FixAs[Fun[Nat, Real]]("x")
									isVec := d.Assume()
									d.Show(
										"by the membership of the appended point",
										By(after, isVec, At(appended, m, x, t, R)))
								}))
							c.Show(
								"so the two integrals agree",
								By(
									after,
									agree,
									vec_integral.IntegralCongruence.At(
										m,
										c.TermAs[Fun[Fun[Nat, Real], Real]]("λx:(num → real). "+
											"    COND(«append at»(m, x, t) ∈ «Δ»(m + 1, R), g(«append at»(m, x, t)), &0)"),
										c.TermAs[Fun[Fun[Nat, Real], Real]]("λx:(num → real). "+
											"    COND(x ∈ «Δ»(m, R - t), g(«append at»(m, x, t)), &0)"))))
						})
					b.Otherwise(
						"at t < 0 no appended point lies in the simplex",
						func(c *Argument, before Fact) {
							vanishes := c.Have(
								"the integrand vanishes at every m-vector",
								Statement{
									Binders: "∀x:(num → real).",
									Hypotheses: []string{
										"vec⟨m⟩(x)",
									},
									Conclusion: "COND(«append at»(m, x, t) ∈ «Δ»(m + 1, R), g(«append at»(m, x, t)), &0) = &0",
								},
								Derive(func(d *Argument) {
									x := d.FixAs[Fun[Nat, Real]]("x")
									isVec := d.Assume()
									d.Show(
										"its last coordinate t is negative",
										By(before, isVec, At(appended, m, x, t, R)))
								}))
							c.Show(
								"so its integral is 0",
								By(before, vanishes, vec_integral.IntegralZero))
						})
				}))
			beyond := a.Have(
				"past R the slice integral vanishes, the simplex of negative size being empty",
				"∀t:real. R < t ⇒ «slice»(t) = &0",
				Derive(func(b *Argument) {
					b.FixAs[Real]("t")
					past := b.Assume()
					empty := b.Have(
						"the simplex of size R − t is empty, the coordinates of its points summing to at least 0",
						"∀x:(num → real). x ∉ «Δ»(m, R - t)",
						Derive(func(c *Argument) {
							c.FixAs[Fun[Nat, Real]]("x")
							c.Show(
								"a sum of nonnegative coordinates is nonnegative",
								ByArith(
									past,
									real_sum.Nonneg.At(
										c.TermAs[Set[Nat]]("{i:num | i < m}"),
										c.TermAs[Fun[Nat, Real]]("λi:num. x(i)"))))
						}))
					vanishes := b.Have(
						"so the integrand of the slice integral vanishes",
						"∀x:(num → real). vec⟨m⟩(x) ⇒ COND(x ∈ «Δ»(m, R - t), g(«append at»(m, x, t)), &0) = &0",
						By(empty))
					b.Show(
						"so its integral is 0",
						By(vanishes, vec_integral.IntegralZero))
				}))
			interval := a.TermAs[Set[Real]]("⟦&0, R⟧")
			slice := a.TermAs[Fun[Real, Real]]("«slice»")
			cut := a.TermAs[Fun[Real, Real]]("λt:real. COND(&0 ≤ t, «slice»(t), &0)")
			zero := a.TermAs[Real]("&0")
			lebesgue := a.Have(
				"so the integral is the Lebesgue integral of the slice integral cut off below 0",
				"«∫Δ»(m + 1, R, g) = lebesgue_integral(λt:real. COND(&0 ≤ t, «slice»(t), &0))",
				By(unfolded, slices))
			cutContinuous := a.Have(
				"on [0, R] the cut-off slice integral is the slice integral, so it is continuous there",
				"real_continuous_on(⟦&0, R⟧, λt:real. COND(&0 ≤ t, «slice»(t), &0))",
				By(
					continuity,
					At(real_continuous.ContinuousOnCongruence, interval, slice, cut),
					real_topology.RealClosedIntervalDef))
			outside := a.Have(
				"off [0, R] it vanishes",
				"∀t:real. t ∉ ⟦&0, R⟧ ⇒ COND(&0 ≤ t, «slice»(t), &0) = &0",
				Derive(func(b *Argument) {
					t := b.FixAs[Real]("t")
					away := b.Assume()
					b.Show(
						"below 0 it is cut off, and past R the slice integral vanishes",
						ByArith(away, beyond.At(t), real_topology.RealClosedIntervalDef))
				}))
			inside := a.Have(
				"between 0 and R it is the slice integral",
				"∀t:real. min(&0, R) ≤ t ∧ t ≤ max(&0, R) ⇒ COND(&0 ≤ t, «slice»(t), &0) = «slice»(t)",
				ByArith(nonnegative))
			a.Show(
				"a function continuous on [0, R] and zero off it has its Riemann integral for Lebesgue integral",
				By(
					lebesgue,
					cutContinuous,
					outside,
					inside,
					nonnegative,
					lebesgue_riemann.LebesgueIntegralInterval.At(cut, zero, R),
					real_integral.IntegralCongruence.At(cut, slice, zero, R)))
		})
	}),
})}

// appendedPoint — x with s appended at coordinate k lies in the simplex of
// size S in ℝᵏ⁺¹ exactly when s ≥ 0 and the k-vector x lies in the simplex of
// size S − s: the appended coordinates are those of x and s, and they sum to
// Σ x + s.
func appendedPoint(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀k:num. ∀y:(num → real). ∀s S:real.",
		Hypotheses: []string{
			"vec⟨k⟩(y)",
		},
		Conclusion: "«append at»(k, y, s) ∈ «Δ»(k + 1, S) ⇔ &0 ≤ s ∧ y ∈ «Δ»(k, S - s)",
	}, func(a *Argument, k *Expr[Nat], y *Vec[Real, DimK], s, S *Expr[Real], isVec Fact) {
		sum := a.Have(
			"the coordinates of the appended point sum to Σ y + s",
			"Σ_{i<k + 1} «append at»(k, y, s, i) = Σ_{i<k} y(i) + s",
			Derive(func(b *Argument) {
				below := b.Have(
					"below k the appended point reads y",
					"∀i:num. i ∈ {j:num | j < k} ⇒ «append at»(k, y, s, i) = y(i)",
					ByArith())
				b.Show(
					"the last coordinate is s",
					Simp(Rev(nat_arith.Add1), Fwd(real_sum.BelowClauses)),
					ByArith(
						below,
						real_sum.Congruence.At(
							b.TermAs[Set[Nat]]("{i:num | i < k}"),
							b.TermAs[Fun[Nat, Real]]("λi:num. «append at»(k, y, s, i)"),
							b.TermAs[Fun[Nat, Real]]("λi:num. y(i)"))))
			}))
		a.Iff()
		a.Forward(
			"a point of the simplex of size S has s ≥ 0 and y in the simplex of size S − s",
			func(b *Argument, inside Fact) {
				parts := b.Conjuncts(
					inside,
					"the appended point is a (k + 1)-vector",
					"its coordinates are nonnegative",
					"they sum to at most S")
				nonnegative := b.Have(
					"the coordinates of y are nonnegative",
					"∀i:num. i < k ⇒ &0 ≤ y(i)",
					Derive(func(c *Argument) {
						i := c.FixAs[Nat]("i")
						below := c.Assume()
						c.Show(
							"y(i) is the appended point's coordinate i",
							ByArith(below, parts[1].At(i)))
					}))
				b.Show(
					"s is the last coordinate, and Σ y ≤ S − s",
					ByArith(isVec, nonnegative, parts[1].At(k), parts[2], sum))
			})
		a.Backward(
			"for s ≥ 0 and y in the simplex of size S − s the appended point lies in the one of size S",
			func(b *Argument, given Fact) {
				parts := b.Conjuncts(
					given,
					"s is nonnegative",
					"y lies in the simplex of size S − s")
				yParts := b.Conjuncts(
					parts[1],
					"y is a k-vector",
					"its coordinates are nonnegative",
					"they sum to at most S − s")
				nonnegative := b.Have(
					"so are the appended point's coordinates",
					"∀i:num. i < k + 1 ⇒ &0 ≤ «append at»(k, y, s, i)",
					Derive(func(c *Argument) {
						i := c.FixAs[Nat]("i")
						below := c.Assume()
						c.Cases(c.Term("i = k"))
						c.When(
							"the last coordinate is s",
							func(d *Argument, last Fact) {
								d.Show(
									"s is nonnegative",
									ByArith(last, parts[0]))
							})
						c.Otherwise(
							"the others are coordinates of y",
							func(d *Argument, earlier Fact) {
								d.Show(
									"y(i) is nonnegative",
									ByArith(earlier, below, yParts[1].At(i)))
							})
					}))
				b.Show(
					"the appended point is a (k + 1)-vector summing to at most S",
					ByArith(
						nonnegative,
						sum,
						yParts[2],
						euclidean_topology.AppendCoordinateVec.At(proof.Inhabit(y, isVec), s)))
			})
	})
}

// PrependSum — the coordinates of t prepended to q sum to t plus the sum of
// q's: the first is t, and after it come those of q
// (real_sum.SumBelowPeelFirst).
var PrependSum = prependSumThm{family.Add(registry.ProofEntry{
	Name: "PrependSum",
	Key:  "prop_1a2a060b76fd5f52",
	Build: family.Theorem(Statement{
		Binders:    "∀k:num. ∀t:real. ∀q:(num → real).",
		Conclusion: "Σ_{j<k + 1} «cons»(t, q, j) = t + Σ_{j<k} q(j)",
	}, func(a *Argument, k *Expr[Nat], t *Expr[Real], q *Expr[Fun[Nat, Real]]) {
		shifted := a.Have(
			"after the first coordinate come those of q",
			"∀j:num. «cons»(t, q, j + 1) = q(j)",
			ByArith())
		a.Show(
			"peel the first coordinate",
			Simp(Fwd(real_sum.SumBelowPeelFirst), Fwd(shifted)),
			ByArith())
	}),
})}

// PrependInSimplex — prepending t ∈ [0, R − Σ q] to a point q of the reduced
// simplex of size R in ℝᵏ gives a point of the one of size R in ℝᵏ⁺¹: the
// prepended point is a (k + 1)-vector, its coordinates are t and those of q,
// and they sum to t + Σ q ≤ R.
var PrependInSimplex = prependInSimplexThm{family.Add(registry.ProofEntry{
	Name: "PrependInSimplex",
	Key:  "prop_e6c89bce69915114",
	Build: family.Theorem(Statement{
		Binders: "∀k:num. ∀R:real. ∀q:(num → real). ∀t:real.",
		Hypotheses: []string{
			"q ∈ «Δ»(k, R)",
			"&0 ≤ t",
			"t ≤ R - Σ_{j<k} q(j)",
		},
		Conclusion: "«cons»(t, q) ∈ «Δ»(k + 1, R)",
	}, func(
		a *Argument,
		k *Expr[Nat],
		R *Expr[Real],
		q *Expr[Fun[Nat, Real]],
		t *Expr[Real],
		inside, nonnegativeT, short Fact,
	) {
		qParts := a.Conjuncts(
			inside,
			"q is a k-vector",
			"its coordinates are nonnegative",
			"they sum to at most R")
		vanish := a.Unfolded(qParts[0], vec_space.VecDef)
		padded := a.Have(
			"the coordinates of (t, q) vanish from k + 1 on",
			"vec⟨k + 1⟩(«cons»(t, q))",
			Simp(Fwd(vec_space.VecDef)),
			Derive(func(c *Argument) {
				c.FixAs[Nat]("i")
				past := c.Assume()
				c.Show(
					"there they are coordinates of q from k on",
					ByArith(past, vanish.At(c.TermAs[Nat]("i - 1"))))
			}))
		nonnegative := a.Have(
			"they are nonnegative",
			"∀i:num. i < k + 1 ⇒ &0 ≤ «cons»(t, q, i)",
			Derive(func(c *Argument) {
				c.FixAs[Nat]("i")
				below := c.Assume()
				c.Cases(c.Term("i = 0"))
				c.When(
					"the first is t",
					func(d *Argument, first Fact) {
						d.Show(
							"t is nonnegative",
							ByArith(first, nonnegativeT))
					})
				c.Otherwise(
					"the others are coordinates of q",
					func(d *Argument, later Fact) {
						d.Show(
							"q(i − 1) is nonnegative",
							ByArith(later, below, qParts[1].At(d.TermAs[Nat]("i - 1"))))
					})
			}))
		a.Show(
			"and they sum to t + Σ q ≤ R",
			ByArith(At(PrependSum, k, t, q), nonnegative, short, padded))
	}),
})}

// FirstCoordinateIntegral — integrating out the first coordinate keeps a
// function uniformly continuous and bounded on the reduced simplex. For Φ so
// on the simplex of size R in ℝᵏ⁺¹ and q in the one of size R in ℝᵏ, t ↦
// Φ(t, q) is continuous on [0, R − Σ q], and F(q), its integral there, is
// uniformly continuous and bounded on the simplex in ℝᵏ: |F| ≤ |B|·R for |Φ| ≤
// B, and for q, z close, with R − Σ q ≤ R − Σ z, F(z) is the integral of
// Φ(t, z) up to R − Σ q, within e·R of F(q) by the uniform continuity of Φ,
// plus the integral over the short strip from R − Σ q to R − Σ z, at most B
// times its length, which is at most k times the distance of q and z.
var FirstCoordinateIntegral = firstCoordinateIntegralThm{family.Add(registry.ProofEntry{
	Name: "FirstCoordinateIntegral",
	Key:  "prop_3ce728e00799a57e",
	Build: family.Theorem(Statement{
		Binders: "∀k:num. ∀R:real. ∀Φ:((num → real) → real).",
		Hypotheses: []string{
			"«bounded»(k + 1, R, Φ)",
			"«uniform»(k + 1, R, Φ)",
		},
		Conclusion: "(∀q:(num → real). " +
			"    q ∈ «Δ»(k, R) ⇒ real_continuous_on(⟦&0, R - Σ_{j<k} q(j)⟧, λt:real. Φ(«cons»(t, q)))) ∧ " +
			"«bounded»(k, R, «F») ∧ " +
			"«uniform»(k, R, «F»)",
		Abbrev: Abbrev{
			{Name: "F", Text: "λq:(num → real). real_integral(λt:real. Φ(«cons»(t, q)), &0, R - Σ_{j<k} q(j))"},
		},
	}, func(
		a *Argument,
		k *Expr[Nat],
		R *Expr[Real],
		Φ *Arrow[Fun[Nat, Real], Real],
		bounded, uniformly Fact,
	) {
		B, bound := a.UnpackAs[Real](bounded, "B")
		zero := a.TermAs[Real]("&0")
		lengths := a.Have(
			"for q in the simplex of size R, R − Σ q lies in [0, R]",
			"∀q:(num → real). q ∈ «Δ»(k, R) ⇒ &0 ≤ R - Σ_{j<k} q(j) ∧ R - Σ_{j<k} q(j) ≤ R",
			Derive(func(b *Argument) {
				b.FixAs[Fun[Nat, Real]]("q")
				inside := b.Assume()
				b.Show(
					"Σ q is nonnegative and at most R",
					ByArith(
						inside,
						real_sum.Nonneg.At(
							b.TermAs[Set[Nat]]("{j:num | j < k}"),
							b.TermAs[Fun[Nat, Real]]("λj:num. q(j)"))))
			}))
		consClose := a.Have(
			"(t, q) and (s, z) are within d coordinatewise when t, s and q, z are",
			Statement{
				Binders: "∀q z:(num → real). ∀t s d:real.",
				Hypotheses: []string{
					"|t - s| < d",
					"∀j:num. j < k ⇒ |q(j) - z(j)| < d",
				},
				Conclusion: "∀j:num. j < k + 1 ⇒ |«cons»(t, q, j) - «cons»(s, z, j)| < d",
			},
			Derive(func(b *Argument) {
				b.FixAs[Fun[Nat, Real]]("q")
				b.FixAs[Fun[Nat, Real]]("z")
				b.FixAs[Real]("t")
				b.FixAs[Real]("s")
				b.FixAs[Real]("d")
				given := b.Conjuncts(
					b.Assume(),
					"t and s are within d",
					"so are q and z")
				b.FixAs[Nat]("j")
				below := b.Assume()
				b.Cases(b.Term("j = 0"))
				b.When(
					"the first coordinates are t and s",
					func(c *Argument, first Fact) {
						c.Show(
							"they are within d",
							ByArith(first, given[0]))
					})
				b.Otherwise(
					"the others are coordinates of q and z",
					func(c *Argument, later Fact) {
						c.Show(
							"they are within d",
							ByArith(later, below, given[1].At(c.TermAs[Nat]("j - 1"))))
					})
			}))
		sumClose := a.Have(
			"coordinatewise within d, the sums below k differ by at most k·d",
			Statement{
				Binders: "∀y z:(num → real). ∀d:real.",
				Hypotheses: []string{
					"∀j:num. j < k ⇒ |y(j) - z(j)| < d",
				},
				Conclusion: "Σ_{j<k} y(j) - (Σ_{j<k} z(j)) ≤ &k * d",
			},
			Derive(func(b *Argument) {
				y := b.FixAs[Fun[Nat, Real]]("y")
				z := b.FixAs[Fun[Nat, Real]]("z")
				d := b.FixAs[Real]("d")
				near := b.Assume()
				termwise := b.Have(
					"termwise the difference is at most d",
					"∀j:num. j ∈ {i:num | i < k} ⇒ y(j) - z(j) ≤ d",
					ByArith(near))
				below := b.TermAs[Set[Nat]]("{j:num | j < k}")
				b.Show(
					"sum the termwise bound",
					ByArith(
						num_segment.FiniteBelowStrict.At(k),
						termwise,
						real_sum.Sub.At(below, y, z),
						real_sum.Monotone.At(
							below, b.TermAs[Fun[Nat, Real]]("λj:num. y(j) - z(j)"), b.TermAs[Fun[Nat, Real]]("λj:num. d")),
						real_sum.ConstBelow.At(k, d)))
			}))
		continuity := a.Have(
			"for q in the simplex, t ↦ Φ(t, q) is continuous on every [a, b] inside [0, R − Σ q]",
			Statement{
				Binders: "∀q:(num → real). ∀a b:real.",
				Hypotheses: []string{
					"q ∈ «Δ»(k, R)",
					"&0 ≤ a",
					"b ≤ R - Σ_{j<k} q(j)",
				},
				Conclusion: "real_continuous_on(⟦a, b⟧, λt:real. Φ(«cons»(t, q)))",
			},
			Derive(func(b *Argument) {
				q := b.FixAs[Fun[Nat, Real]]("q")
				b.FixAs[Real]("a")
				b.FixAs[Real]("b")
				given := b.Conjuncts(
					b.Assume(),
					"q lies in the simplex of size R",
					"a is nonnegative",
					"b is at most R − Σ q")
				pointwise := b.Have(
					"at each c of [a, b], a δ from the uniform continuity of Φ",
					"∀c:real. "+
						"    c ∈ ⟦a, b⟧ ⇒ "+
						"    ∀ε:real. "+
						"        &0 < ε ⇒ "+
						"        ∃δ:real. "+
						"            &0 < δ ∧ "+
						"            (∀x:real. x ∈ ⟦a, b⟧ ∧ |x - c| < δ ⇒ |Φ(«cons»(x, q)) - Φ(«cons»(c, q))| < ε)",
					Derive(func(c *Argument) {
						centre := c.FixAs[Real]("c")
						cIn := c.Assume()
						ε := c.FixAs[Real]("ε")
						positive := c.Assume()
						d, near := c.UnpackAs[Real](GroupPremises(positive, uniformly.At(ε)), "d")
						nearParts := c.Conjuncts(
							near,
							"d is positive",
							"points of the simplex in ℝᵏ⁺¹ within d move Φ by less than ε")
						still := c.Have(
							"q is within d of itself",
							"∀j:num. j < k ⇒ |q(j) - q(j)| < d",
							ByArith(nearParts[0]))
						cRange := c.Have(
							"c lies in [0, R − Σ q]",
							"&0 ≤ c ∧ c ≤ R - Σ_{j<k} q(j)",
							ByArith(cIn, given[1], given[2], real_topology.RealClosedIntervalDef))
						within := c.Have(
							"within d of c the values of Φ move by less than ε",
							"∀x:real. x ∈ ⟦a, b⟧ ∧ |x - c| < d ⇒ |Φ(«cons»(x, q)) - Φ(«cons»(c, q))| < ε",
							Derive(func(e *Argument) {
								x := e.FixAs[Real]("x")
								xGiven := e.Conjuncts(
									e.Assume(),
									"x lies in [a, b]",
									"x is within d of c")
								xRange := e.Have(
									"x lies in [0, R − Σ q]",
									"&0 ≤ x ∧ x ≤ R - Σ_{j<k} q(j)",
									ByArith(xGiven[0], given[1], given[2], real_topology.RealClosedIntervalDef))
								e.Show(
									"(x, q) and (c, q) are points of the simplex within d",
									By(
										nearParts[1].At(e.TermAs[Fun[Nat, Real]]("«cons»(x, q)"), e.TermAs[Fun[Nat, Real]]("«cons»(c, q)")),
										At(PrependInSimplex, k, R, q, x),
										At(PrependInSimplex, k, R, q, centre),
										consClose.At(q, q, x, centre, d),
										still,
										given[0],
										xRange,
										cRange,
										xGiven[1]))
							}))
						c.Show(
							"so d serves at c",
							By(nearParts[0], within))
					}))
				b.Show(
					"which is continuity on [a, b]",
					By(pointwise, real_continuous.RealContinuousOnDef))
			}))
		integrable := a.Have(
			"so it has its integral over every such [a, b]",
			Statement{
				Binders: "∀q:(num → real). ∀a b:real.",
				Hypotheses: []string{
					"q ∈ «Δ»(k, R)",
					"&0 ≤ a",
					"a ≤ b",
					"b ≤ R - Σ_{j<k} q(j)",
				},
				Conclusion: "real_has_integral(λt:real. Φ(«cons»(t, q)), " +
					"    a, " +
					"    b, " +
					"    real_integral(λt:real. Φ(«cons»(t, q)), a, b))",
			},
			Derive(func(b *Argument) {
				q := b.FixAs[Fun[Nat, Real]]("q")
				l := b.FixAs[Real]("a")
				u := b.FixAs[Real]("b")
				given := b.Assume()
				b.Show(
					"a continuous function has its integral",
					ByArith(
						given,
						continuity.At(q, l, u),
						real_integral.ContinuousHasIntegral.At(
							b.TermAs[Fun[Real, Real]]("λt:real. Φ(«cons»(t, q))"), l, u)))
			}))
		pointBound := a.Have(
			"on [0, R − Σ q] the integrand is at most B in size",
			"∀q:(num → real). ∀t:real. q ∈ «Δ»(k, R) ∧ &0 ≤ t ∧ t ≤ R - (Σ_{j<k} q(j)) ⇒ |Φ(«cons»(t, q))| ≤ B",
			Derive(func(b *Argument) {
				q := b.FixAs[Fun[Nat, Real]]("q")
				t := b.FixAs[Real]("t")
				given := b.Assume()
				b.Show(
					"(t, q) is a point of the simplex in ℝᵏ⁺¹",
					By(given, At(PrependInSimplex, k, R, q, t), bound.At(b.TermAs[Fun[Nat, Real]]("«cons»(t, q)"))))
			}))
		boundedF := a.Have(
			"F is bounded by |B|·R",
			"«bounded»(k, R, «F»)",
			Derive(func(b *Argument) {
				b.Take(b.TermAs[Real]("|B| * R"))
				q := b.FixAs[Fun[Nat, Real]]("q")
				inside := b.Assume()
				span := lengths.At(q)
				top := b.TermAs[Real]("R - Σ_{j<k} q(j)")
				sized := b.Have(
					"the integral is at most B times the length of [0, R − Σ q]",
					"|«F»(q)| ≤ B * (R - Σ_{j<k} q(j) - &0)",
					ByArith(
						inside,
						span,
						pointBound.At(q),
						integrable.At(q, zero, top),
						real_integral.HasIntegralBound.At(
							b.TermAs[Fun[Real, Real]]("λt:real. Φ(«cons»(t, q))"),
							zero,
							top,
							b.TermAs[Real]("«F»(q)"),
							B)))
				b.Show(
					"and that length is at most R",
					ByArith(sized, inside, span))
			}))
		uniformF := a.Have(
			"F is uniformly continuous",
			"«uniform»(k, R, «F»)",
			Derive(func(b *Argument) {
				b.FixAs[Real]("ε")
				positive := b.Assume()
				e, eDef := b.LetAs[Real]("e", "ε / (&2 * (|R| + &1))")
				ePositive := b.Have(
					"e is positive",
					"&0 < e",
					ByArith(positive, eDef))
				d, near := b.UnpackAs[Real](GroupPremises(ePositive, uniformly.At(e)), "d")
				nearParts := b.Conjuncts(
					near,
					"d is positive",
					"points of the simplex in ℝᵏ⁺¹ within d move Φ by less than e")
				_, cDef := b.LetAs[Real]("C", "(|B| + &1) * (&k + &1)")
				cFacts := b.Have(
					"C is positive and at least |B|·k",
					"&0 < C ∧ |B| * &k ≤ C",
					ByArith(cDef))
				θ, θDef := b.LetAs[Real]("θ", "min(d, ε / (&2 * C))")
				θFacts := b.Have(
					"θ is positive, at most d, and C·θ ≤ ε/2",
					"&0 < θ ∧ θ ≤ d ∧ C * θ ≤ ε / &2",
					ByArith(positive, nearParts[0], cFacts, θDef))
				oneSided := b.Have(
					"for q, z within θ with R − Σ q ≤ R − Σ z, F(q) and F(z) differ by less than ε",
					Statement{
						Binders: "∀q z:(num → real).",
						Hypotheses: []string{
							"q ∈ «Δ»(k, R)",
							"z ∈ «Δ»(k, R)",
							"∀j:num. j < k ⇒ |q(j) - z(j)| < θ",
							"R - Σ_{j<k} q(j) ≤ R - Σ_{j<k} z(j)",
						},
						Conclusion: "|«F»(q) - «F»(z)| < ε",
					},
					Derive(func(c *Argument) {
						q := c.FixAs[Fun[Nat, Real]]("q")
						z := c.FixAs[Fun[Nat, Real]]("z")
						given := c.Conjuncts(
							c.Assume(),
							"q lies in the simplex",
							"so does z",
							"they are within θ",
							"R − Σ q ≤ R − Σ z")
						lq := c.TermAs[Real]("R - Σ_{j<k} q(j)")
						lz := c.TermAs[Real]("R - Σ_{j<k} z(j)")
						φq := c.TermAs[Fun[Real, Real]]("λt:real. Φ(«cons»(t, q))")
						φz := c.TermAs[Fun[Real, Real]]("λt:real. Φ(«cons»(t, z))")
						qSpan := c.Have(
							"R − Σ q lies in [0, R]",
							"&0 ≤ R - Σ_{j<k} q(j) ∧ R - Σ_{j<k} q(j) ≤ R",
							By(given[0], lengths.At(q)))
						zSpan := c.Have(
							"so does R − Σ z",
							"&0 ≤ R - Σ_{j<k} z(j) ∧ R - Σ_{j<k} z(j) ≤ R",
							By(given[1], lengths.At(z)))
						split := c.Have(
							"F(z) splits at R − Σ q",
							"«F»(z) = "+
								"real_integral(λt:real. Φ(«cons»(t, z)), &0, R - Σ_{j<k} q(j)) + "+
								"real_integral(λt:real. Φ(«cons»(t, z)), R - Σ_{j<k} q(j), R - Σ_{j<k} z(j))",
							ByArith(
								given[0],
								given[1],
								given[3],
								qSpan,
								zSpan,
								continuity.At(z, zero, lz),
								real_integral.IntegralAdditive.At(φz, zero, lz, zero, lq, lz)))
						nearer := c.Have(
							"q and z are within d",
							"∀j:num. j < k ⇒ |q(j) - z(j)| < d",
							ByArith(given[2], θFacts))
						nearby := c.Have(
							"on [0, R − Σ q] the two integrands differ by at most e",
							"∀t:real. &0 ≤ t ∧ t ≤ R - Σ_{j<k} q(j) ⇒ |Φ(«cons»(t, q)) - Φ(«cons»(t, z))| ≤ e",
							Derive(func(d2 *Argument) {
								t := d2.FixAs[Real]("t")
								tRange := d2.Assume()
								zRange := d2.Have(
									"t lies in [0, R − Σ z] too",
									"&0 ≤ t ∧ t ≤ R - Σ_{j<k} z(j)",
									ByArith(tRange, given[3]))
								d2.Show(
									"(t, q) and (t, z) are points of the simplex within d",
									ByArith(
										zRange,
										nearParts[1].At(
											d2.TermAs[Fun[Nat, Real]]("«cons»(t, q)"), d2.TermAs[Fun[Nat, Real]]("«cons»(t, z)")),
										At(PrependInSimplex, k, R, q, t),
										At(PrependInSimplex, k, R, z, t),
										consClose.At(q, z, t, t, d),
										nearer,
										nearParts[0],
										given[0],
										given[1],
										given[3],
										tRange))
							}))
						difference := c.Have(
							"so F(q) and the integral of Φ(t, z) up to R − Σ q differ by at most e·(R − Σ q)",
							"|«F»(q) - real_integral(λt:real. Φ(«cons»(t, z)), &0, R - Σ_{j<k} q(j))| ≤ "+
								"e * (R - Σ_{j<k} q(j) - &0)",
							ByArith(
								nearby,
								given[0],
								given[1],
								given[3],
								qSpan,
								integrable.At(q, zero, lq),
								integrable.At(z, zero, lq),
								real_integral.HasIntegralSub.At(
									φq,
									φz,
									zero,
									lq,
									c.TermAs[Real]("«F»(q)"),
									c.TermAs[Real]("real_integral(λt:real. Φ(«cons»(t, z)), &0, R - Σ_{j<k} q(j))")),
								real_integral.HasIntegralBound.At(
									c.TermAs[Fun[Real, Real]]("λt:real. Φ(«cons»(t, q)) - Φ(«cons»(t, z))"),
									zero,
									lq,
									c.TermAs[Real]("«F»(q) - real_integral(λt:real. Φ(«cons»(t, z)), &0, R - Σ_{j<k} q(j))"),
									e)))
						tailIntegral := c.Have(
							"Φ(t, z) has its integral over the strip from R − Σ q to R − Σ z",
							"real_has_integral(λt:real. Φ(«cons»(t, z)), "+
								"    R - Σ_{j<k} q(j), "+
								"    R - Σ_{j<k} z(j), "+
								"    real_integral(λt:real. Φ(«cons»(t, z)), R - Σ_{j<k} q(j), R - Σ_{j<k} z(j)))",
							ByArith(given[1], given[3], qSpan, integrable.At(z, lq, lz)))
						tailPoints := c.Have(
							"on the strip Φ(t, z) is at most B in size",
							"∀t:real. R - Σ_{j<k} q(j) ≤ t ∧ t ≤ R - Σ_{j<k} z(j) ⇒ |Φ(«cons»(t, z))| ≤ B",
							Derive(func(d2 *Argument) {
								t := d2.FixAs[Real]("t")
								tRange := d2.Assume()
								d2.Show(
									"t lies in [0, R − Σ z]",
									ByArith(tRange, given[1], qSpan, pointBound.At(z, t)))
							}))
						tail := c.Have(
							"so the integral over the strip is at most B times its length",
							"|real_integral(λt:real. Φ(«cons»(t, z)), R - Σ_{j<k} q(j), R - Σ_{j<k} z(j))| ≤ "+
								"B * (R - Σ_{j<k} z(j) - (R - Σ_{j<k} q(j)))",
							By(
								tailPoints,
								tailIntegral,
								real_integral.HasIntegralBound.At(
									φz,
									lq,
									lz,
									c.TermAs[Real]("real_integral(λt:real. Φ(«cons»(t, z)), R - Σ_{j<k} q(j), R - Σ_{j<k} z(j))"),
									B)))
						gap := sumClose.At(q, z, θ)
						firstHalf := c.Have(
							"e·(R − Σ q) is less than ε/2, R − Σ q lying in [0, R]",
							"e * (R - Σ_{j<k} q(j) - &0) < ε / &2",
							ByArith(positive, eDef, given[0], qSpan))
						secondHalf := c.Have(
							"B times the strip's length is at most ε/2, the length being at most k·θ",
							"B * (R - Σ_{j<k} z(j) - (R - Σ_{j<k} q(j))) ≤ ε / &2",
							ByArith(given[2], given[3], gap, cFacts, θFacts))
						c.Show(
							"the two halves",
							ByArith(split, difference, tail, firstHalf, secondHalf))
					}))
				b.Take(θ)
				both := b.Have(
					"either way round, points within θ have values of F within ε",
					Statement{
						Binders: "∀q z:(num → real).",
						Hypotheses: []string{
							"q ∈ «Δ»(k, R)",
							"z ∈ «Δ»(k, R)",
							"∀j:num. j < k ⇒ |q(j) - z(j)| < θ",
						},
						Conclusion: "|«F»(q) - «F»(z)| < ε",
					},
					Derive(func(c *Argument) {
						q := c.FixAs[Fun[Nat, Real]]("q")
						z := c.FixAs[Fun[Nat, Real]]("z")
						given := c.Conjuncts(
							c.Assume(),
							"q lies in the simplex",
							"so does z",
							"they are within θ")
						c.Cases(c.Term("R - Σ_{j<k} q(j) ≤ R - Σ_{j<k} z(j)"))
						c.When(
							"R − Σ q is the shorter length",
							func(d2 *Argument, shorter Fact) {
								d2.Show(
									"the one-sided estimate",
									By(given[0], given[1], given[2], shorter, oneSided.At(q, z)))
							})
						c.Otherwise(
							"R − Σ z is the shorter length",
							func(d2 *Argument, longer Fact) {
								swapped := d2.Have(
									"z and q are within θ",
									"∀j:num. j < k ⇒ |z(j) - q(j)| < θ",
									Derive(func(e2 *Argument) {
										j := e2.FixAs[Nat]("j")
										below := e2.Assume()
										e2.Show(
											"the distance is symmetric",
											ByArith(below, given[2].At(j)))
									}))
								shorter := d2.Have(
									"R − Σ z ≤ R − Σ q",
									"R - Σ_{j<k} z(j) ≤ R - Σ_{j<k} q(j)",
									ByArith(longer))
								d2.Show(
									"the one-sided estimate with q and z exchanged",
									ByArith(given[0], given[1], swapped, shorter, oneSided.At(z, q)))
							})
					}))
				b.Show(
					"θ serves",
					By(θFacts, both))
			}))
		continuous := a.Have(
			"in particular t ↦ Φ(t, q) is continuous on [0, R − Σ q]",
			Statement{
				Binders: "∀q:(num → real).",
				Hypotheses: []string{
					"q ∈ «Δ»(k, R)",
				},
				Conclusion: "real_continuous_on(⟦&0, R - Σ_{j<k} q(j)⟧, λt:real. Φ(«cons»(t, q)))",
			},
			Derive(func(b *Argument) {
				q := b.FixAs[Fun[Nat, Real]]("q")
				inside := b.Assume()
				b.Show(
					"[0, R − Σ q] lies inside itself",
					ByArith(inside, lengths.At(q), continuity.At(q, zero, b.TermAs[Real]("R - Σ_{j<k} q(j)"))))
			}))
		a.Show(
			"continuity on [0, R − Σ q], the bound and the uniform continuity",
			By(continuous, boundedF, uniformF))
	}),
})}

// IntegrateOutStep — integrating out the first m + 1 coordinates of G at the
// parameters q is integrating, over t ∈ [0, R − Σ q], the function that
// integrates out the first m coordinates at the parameters (t, q), once that
// function is continuous in t. Appending t at coordinate m and joining q
// after it is joining (t, q) after the first m coordinates, and the size
// R − Σ q − t of the inner simplex is R less the sum of (t, q), so this is
// the nested integral (NestedIntegral) at the size R − Σ q.
var IntegrateOutStep = integrateOutStepThm{family.Add(registry.ProofEntry{
	Name: "IntegrateOutStep",
	Key:  "prop_4d3886376a081872",
	Build: family.Theorem(Statement{
		Binders: "∀m k:num. ∀R:real. ∀G:((num → real) → real). ∀q:(num → real).",
		Hypotheses: []string{
			"q ∈ «Δ»(k, R)",
			"real_continuous_on(⟦&0, R - Σ_{j<k} q(j)⟧, λt:real. «Ψ»(G, m, k + 1, «cons»(t, q)))",
		},
		Conclusion: "«Ψ»(G, m + 1, k, q) = " +
			"real_integral(λt:real. «Ψ»(G, m, k + 1, «cons»(t, q)), &0, R - Σ_{j<k} q(j))",
		Abbrev: Abbrev{
			{Name: "Ψ", Text: "λg:((num → real) → real). λn l:num. λp:(num → real). " +
				"    «∫Δ»(n, R - Σ_{j<l} p(j), λx:(num → real). g(«join»(n, x, p)))"},
		},
	}, func(
		a *Argument,
		m, k *Expr[Nat],
		R *Expr[Real],
		G *Arrow[Fun[Nat, Real], Real],
		q *Expr[Fun[Nat, Real]],
		inside, continuity Fact,
	) {
		appendJoin := a.Have(
			"appending t at coordinate m and joining q after it is joining (t, q) after the first m",
			"∀x:(num → real). ∀t:real. «join»(m + 1, «append at»(m, x, t), q) = «join»(m, x, «cons»(t, q))",
			Derive(func(b *Argument) {
				b.FixAs[Fun[Nat, Real]]("x")
				b.FixAs[Real]("t")
				b.Show(
					"coordinatewise, by cases on the index",
					Funext(),
					ByArith())
			}))
		size := a.Have(
			"the size of the inner simplex is R less the sum of (t, q)",
			"∀t:real. R - Σ_{j<k + 1} «cons»(t, q, j) = R - Σ_{j<k} q(j) - t",
			Derive(func(b *Argument) {
				t := b.FixAs[Real]("t")
				b.Show(
					"the coordinates of (t, q) sum to t + Σ q",
					ByArith(At(PrependSum, k, t, q)))
			}))
		top := a.TermAs[Real]("R - Σ_{j<k} q(j)")
		nonnegative := a.Have(
			"R − Σ q is nonnegative, q lying in the simplex of size R",
			"&0 ≤ R - Σ_{j<k} q(j)",
			ByArith(
				inside,
				real_sum.Nonneg.At(
					a.TermAs[Set[Nat]]("{j:num | j < k}"),
					a.TermAs[Fun[Nat, Real]]("λj:num. q(j)"))))
		nested := a.Simplified(
			At(
				NestedIntegral,
				m,
				top,
				a.TermAs[Fun[Fun[Nat, Real], Real]]("λy:(num → real). G(«join»(m + 1, y, q))")),
			Fwd(appendJoin),
			Rev(size))
		a.Show(
			"the nested integral at the size R − Σ q",
			By(nonnegative, continuity, nested))
	}),
})}

// IntegrateOut — integrating out the first m coordinates of a function
// uniformly continuous and bounded on the reduced simplex of size R in
// ℝᵐ⁺ᵏ leaves a function of the remaining k coordinates, uniformly continuous
// and bounded on the reduced simplex of size R in ℝᵏ. By induction on m, for
// every k at once: with no coordinate integrated out the function is G
// itself on the simplex; integrating out m + 1 coordinates at q is
// integrating over t ∈ [0, R − Σ q] the function that integrates out m at
// (t, q) (IntegrateOutStep), which the hypothesis at k + 1 makes uniformly
// continuous and bounded, and FirstCoordinateIntegral carries that through
// the integral over t.
var IntegrateOut = integrateOutThm{family.Add(registry.ProofEntry{
	Name: "IntegrateOut",
	Key:  "prop_2a64ba0ed68a806d",
	Build: family.Sections(Statement{
		Binders: "∀m k:num. ∀R:real. ∀G:((num → real) → real).",
		Hypotheses: []string{
			"«bounded»(m + k, R, G)",
			"«uniform»(m + k, R, G)",
		},
		Conclusion: "«bounded»(k, R, «Ψ»(G, m, k)) ∧ «uniform»(k, R, «Ψ»(G, m, k))",
		Abbrev: Abbrev{
			{Name: "Ψ", Text: "λg:((num → real) → real). λn l:num. λp:(num → real). " +
				"    «∫Δ»(n, R - Σ_{j<l} p(j), λx:(num → real). g(«join»(n, x, p)))"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		agreeing := agreeingOnSimplex(ctx)
		return ctx.Theorem(headline, func(a *Argument, m *Expr[Nat]) {
			a.Induct(m)
			a.Base(
				"with no coordinate integrated out the function is G on the simplex",
				func(b *Argument) {
					k := b.FixAs[Nat]("k")
					R := b.FixAs[Real]("R")
					G := b.FixAs[Fun[Fun[Nat, Real], Real]]("G")
					given := b.Simplified(b.Assume(), Fwd(nat_arith.AddLeftZeroClause))
					parts := b.Conjuncts(
						given,
						"G is bounded on the simplex in ℝᵏ",
						"and uniformly continuous there")
					agree := b.Have(
						"over ℝ⁰ the integral is the value at the zero vector, which joined to q is q",
						"∀q:(num → real). q ∈ «Δ»(k, R) ⇒ G(q) = «Ψ»(G, 0, k, q)",
						Derive(func(c *Argument) {
							c.FixAs[Fun[Nat, Real]]("q")
							inside := c.Assume()
							joined := c.Have(
								"joined after no coordinate, q is itself",
								"«join»(0, vec_zero, q) = q",
								Funext(),
								ByArith())
							origin := c.Have(
								"the zero vector lies in the simplex of size R − Σ q in ℝ⁰",
								"vec_zero ∈ «Δ»(0, R - Σ_{j<k} q(j))",
								ByArith(
									inside,
									real_sum.Nonneg.At(
										c.TermAs[Set[Nat]]("{j:num | j < k}"),
										c.TermAs[Fun[Nat, Real]]("λj:num. q(j)")),
									real_sum.BelowClauses.At(c.TermAs[Fun[Nat, Real]]("λi:num. vec_zero(i)")),
									vec_space.VecZero.At(c.TermAs[Real]("&0"), c.TermAs[Nat]("0"))))
							c.Show(
								"the value at the zero vector",
								Simp(Fwd(vec_integral.VecIntegralDef)),
								By(origin, joined))
						}))
					b.Show(
						"so it is G's bound and uniform continuity",
						By(
							parts[0],
							parts[1],
							agree,
							At(agreeing, k, R, G, b.TermAs[Fun[Fun[Nat, Real], Real]]("«Ψ»(G, 0, k)"))))
				})
			a.Step(
				"integrating out m + 1 coordinates at q integrates over t the function integrating out m at (t, q)",
				func(b *Argument, ih Fact) {
					k := b.FixAs[Nat]("k")
					R := b.FixAs[Real]("R")
					G := b.FixAs[Fun[Fun[Nat, Real], Real]]("G")
					regroup := b.Have(
						"m + 1 + k is m + (k + 1)",
						"suc(m) + k = m + (k + 1)",
						ByArith())
					given := b.Simplified(b.Assume(), Fwd(regroup))
					parts := b.Conjuncts(
						given,
						"G is bounded on the simplex in ℝᵐ⁺ᵏ⁺¹",
						"and uniformly continuous there")
					next := b.TermAs[Nat]("k + 1")
					inner := b.Conjuncts(
						GroupPremises(parts[0], parts[1], ih.At(next, R, G)),
						"integrating out m coordinates at (t, q) is bounded",
						"and uniformly continuous")
					outer := b.Conjuncts(
						GroupPremises(
							inner[0],
							inner[1],
							At(FirstCoordinateIntegral, k, R, b.TermAs[Fun[Fun[Nat, Real], Real]]("«Ψ»(G, m, k + 1)"))),
						"it is continuous in t",
						"its integral over t is bounded",
						"and uniformly continuous")
					agree := b.Have(
						"which is integrating out m + 1 coordinates at q",
						Statement{
							Binders: "∀q:(num → real).",
							Hypotheses: []string{
								"q ∈ «Δ»(k, R)",
							},
							Conclusion: "real_integral(λt:real. «Ψ»(G, m, k + 1, «cons»(t, q)), &0, R - Σ_{j<k} q(j)) = " +
								"«Ψ»(G, m + 1, k, q)",
						},
						Derive(func(c *Argument) {
							q := c.FixAs[Fun[Nat, Real]]("q")
							inside := c.Assume()
							c.Show(
								"the step of integrating out",
								By(inside, outer[0].At(q), At(IntegrateOutStep, m, k, R, G, q)))
						}))
					b.Show(
						"so it is bounded and uniformly continuous",
						Simp(Fwd(nat_arith.Add1)),
						By(
							outer[1],
							outer[2],
							agree,
							At(
								agreeing,
								k,
								R,
								b.TermAs[Fun[Fun[Nat, Real], Real]]("λq:(num → real). "+
									"    real_integral(λt:real. «Ψ»(G, m, k + 1, «cons»(t, q)), &0, R - Σ_{j<k} q(j))"),
								b.TermAs[Fun[Fun[Nat, Real], Real]]("«Ψ»(G, m + 1, k)"))))
				})
		})
	}),
})}

// agreeingOnSimplex — boundedness and uniform continuity on the reduced
// simplex see only the values there: a function agreeing there with a
// bounded uniformly continuous one is bounded and uniformly continuous, by
// the same bound and the same δ.
func agreeingOnSimplex(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀k:num. ∀R:real. ∀F H:((num → real) → real).",
		Hypotheses: []string{
			"∀q:(num → real). q ∈ «Δ»(k, R) ⇒ F(q) = H(q)",
			"«bounded»(k, R, F)",
			"«uniform»(k, R, F)",
		},
		Conclusion: "«bounded»(k, R, H) ∧ «uniform»(k, R, H)",
	}, func(
		a *Argument,
		k *Expr[Nat],
		R *Expr[Real],
		F, H *Arrow[Fun[Nat, Real], Real],
		agree, bounded, uniformly Fact,
	) {
		boundedH := a.Have(
			"H is bounded by F's bound",
			"«bounded»(k, R, H)",
			Derive(func(b *Argument) {
				B, bound := b.UnpackAs[Real](bounded, "B")
				b.Take(B)
				y := b.FixAs[Fun[Nat, Real]]("y")
				inside := b.Assume()
				b.Show(
					"H(y) is F(y)",
					By(inside, bound.At(y), agree.At(y)))
			}))
		uniformH := a.Have(
			"and uniformly continuous with F's δ",
			"«uniform»(k, R, H)",
			Derive(func(b *Argument) {
				ε := b.FixAs[Real]("ε")
				positive := b.Assume()
				d, near := b.UnpackAs[Real](GroupPremises(positive, uniformly.At(ε)), "δ")
				parts := b.Conjuncts(
					near,
					"δ is positive",
					"within δ, F moves by less than ε")
				b.Take(d)
				within := b.Have(
					"within δ, H moves by less than ε",
					Statement{
						Binders: "∀y z:(num → real).",
						Hypotheses: []string{
							"y ∈ «Δ»(k, R)",
							"z ∈ «Δ»(k, R)",
							"∀j:num. j < k ⇒ |y(j) - z(j)| < δ",
						},
						Conclusion: "|H(y) - H(z)| < ε",
					},
					Derive(func(c *Argument) {
						y := c.FixAs[Fun[Nat, Real]]("y")
						z := c.FixAs[Fun[Nat, Real]]("z")
						given := c.Conjuncts(
							c.Assume(),
							"y lies in the simplex",
							"so does z",
							"they are within δ")
						c.Show(
							"H agrees with F at y and z",
							By(given[0], given[1], given[2], parts[1].At(y, z), agree.At(y), agree.At(z)))
					}))
				b.Show(
					"δ serves",
					By(parts[0], within))
			}))
		a.Show(
			"both",
			By(boundedH, uniformH))
	})
}

// ReducedSimplexIntegralAdd — the integral over the reduced simplex of size R ≥ 0 is
// additive on functions uniformly continuous and bounded there. Integrating
// out the first m coordinates is additive for every number k of remaining
// coordinates at once (additiveOnSimplex), and with none remaining, at the
// zero vector, it is the integral itself.
var ReducedSimplexIntegralAdd = reducedSimplexIntegralAddThm{family.Add(registry.ProofEntry{
	Name: "ReducedSimplexIntegralAdd",
	Key:  "prop_720e2e1d29cb2146",
	Build: family.Sections(Statement{
		Binders: "∀m:num. ∀R:real. ∀G H:((num → real) → real).",
		Hypotheses: []string{
			"&0 ≤ R",
			"«bounded»(m, R, G)",
			"«uniform»(m, R, G)",
			"«bounded»(m, R, H)",
			"«uniform»(m, R, H)",
		},
		Conclusion: "«∫Δ»(m, R, λx:(num → real). G(x) + H(x)) = «∫Δ»(m, R, G) + «∫Δ»(m, R, H)",
		Abbrev: Abbrev{
			{Name: "Ψ", Text: "λg:((num → real) → real). λn l:num. λp:(num → real). " +
				"    «∫Δ»(n, R - Σ_{j<l} p(j), λx:(num → real). g(«join»(n, x, p)))"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		additive := additiveOnSimplex(ctx)
		return ctx.Theorem(headline, func(
			a *Argument,
			m *Expr[Nat],
			R *Expr[Real],
			G, H *Arrow[Fun[Nat, Real], Real],
			nonnegative, boundedG, uniformG, boundedH, uniformH Fact,
		) {
			parametric := a.Simplified(At(additive, m, a.TermAs[Nat]("0"), R, G, H), Fwd(nat_arith.AddZero))
			originIn := a.Have(
				"the zero vector is the one point of the simplex of size R ≥ 0 in ℝ⁰",
				"vec_zero ∈ «Δ»(0, R)",
				ByArith(
					nonnegative,
					real_sum.BelowClauses.At(a.TermAs[Fun[Nat, Real]]("λi:num. vec_zero(i)")),
					vec_space.VecZero.At(a.TermAs[Real]("&0"), a.TermAs[Nat]("0"))))
			joined := a.Have(
				"joined to the zero vector, an m-vector is itself",
				"∀x:(num → real). vec⟨m⟩(x) ⇒ «join»(m, x, vec_zero) = x",
				Derive(func(b *Argument) {
					b.FixAs[Fun[Nat, Real]]("x")
					vanishes := b.Unfolded(b.Assume(), vec_space.VecDef)
					b.Show(
						"below m the join reads x, and from m on both vanish",
						Funext(),
						Derive(func(c *Argument) {
							i := c.FixAs[Nat]("i")
							c.Show(
								"coordinatewise",
								ByArith(vanishes.At(i), vec_space.VecZeroDef))
						}))
				}))
			sums := a.Have(
				"so integrating out every coordinate is the integral over the simplex",
				"∀g:((num → real) → real). «Ψ»(g, m, 0, vec_zero) = «∫Δ»(m, R, g)",
				Derive(func(b *Argument) {
					b.FixAs[Fun[Fun[Nat, Real], Real]]("g")
					agree := b.Have(
						"the two integrands agree at every m-vector",
						Statement{
							Binders: "∀x:(num → real).",
							Hypotheses: []string{
								"vec⟨m⟩(x)",
							},
							Conclusion: "COND(x ∈ «Δ»(m, R - Σ_{j<0} vec_zero(j)), g(«join»(m, x, vec_zero)), &0) = " +
								"COND(x ∈ «Δ»(m, R), g(x), &0)",
						},
						Derive(func(c *Argument) {
							x := c.FixAs[Fun[Nat, Real]]("x")
							isVec := c.Assume()
							c.Show(
								"the join is x, and the empty sum is 0",
								GroupPremises(isVec, joined.At(x)).Rw(),
								Simp(Fwd(real_sum.BelowClauses), Fwd(real_ring.SubRightZero)),
								Refl())
						}))
					b.Show(
						"the integrals agree",
						By(agree, vec_integral.IntegralCongruence))
				}))
			a.Show(
				"additivity with no coordinate left, at the zero vector",
				By(boundedG, uniformG, boundedH, uniformH, originIn, parametric, sums))
		})
	}),
})}

// ReducedSimplexIntegralScale — a constant factor comes out of the integral
// over the reduced simplex: it comes out of the integrand extended by zero,
// and then out of the integral (vec_integral.IntegralScale).
var ReducedSimplexIntegralScale = reducedSimplexIntegralScaleThm{family.Add(registry.ProofEntry{
	Name: "ReducedSimplexIntegralScale",
	Key:  "prop_c4f1309ce9e39b16",
	Build: family.Theorem(
		"∀m:num. ∀R c:real. ∀h:((num → real) → real). "+
			"    «∫Δ»(m, R, λx:(num → real). c * h(x)) = c * «∫Δ»(m, R, h)",
		func(a *Argument, m *Expr[Nat], R, c *Expr[Real], h *Arrow[Fun[Nat, Real], Real]) {
			inside := a.Have(
				"the factor comes out of the integrand, extended by zero",
				"(λx:(num → real). COND(x ∈ «Δ»(m, R), c * h(x), &0)) = "+
					"(λx:(num → real). c * COND(x ∈ «Δ»(m, R), h(x), &0))",
				Funext(),
				ByArith())
			integrand := a.TermAs[Fun[Fun[Nat, Real], Real]]("λx:(num → real). COND(x ∈ «Δ»(m, R), h(x), &0)")
			a.Show(
				"and out of the integral",
				By(inside, At(vec_integral.IntegralScale, m, integrand, c)))
		}),
})}

// ReducedSimplexIntegralCongruence — two integrands that agree on the reduced
// simplex have the same integral over it: extended by zero they agree
// everywhere.
var ReducedSimplexIntegralCongruence = reducedSimplexIntegralCongruenceThm{family.Add(registry.ProofEntry{
	Name: "ReducedSimplexIntegralCongruence",
	Key:  "prop_50502c2533423304",
	Build: family.Theorem(Statement{
		Binders: "∀m:num. ∀R:real. ∀g h:((num → real) → real).",
		Hypotheses: []string{
			"∀x:(num → real). x ∈ «Δ»(m, R) ⇒ g(x) = h(x)",
		},
		Conclusion: "«∫Δ»(m, R, g) = «∫Δ»(m, R, h)",
	}, func(a *Argument, m *Expr[Nat], R *Expr[Real], g, h *Arrow[Fun[Nat, Real], Real], agree Fact) {
		extendedG := a.TermAs[Fun[Fun[Nat, Real], Real]]("λx:(num → real). COND(x ∈ «Δ»(m, R), g(x), &0)")
		extendedH := a.TermAs[Fun[Fun[Nat, Real], Real]]("λx:(num → real). COND(x ∈ «Δ»(m, R), h(x), &0)")
		a.Show(
			"extended by zero, the integrands agree everywhere",
			By(agree, At(vec_integral.IntegralCongruence, m, extendedG, extendedH)))
	}),
})}

// additiveOnSimplex — integrating out the first m coordinates is additive, at
// every point of the reduced simplex of the remaining k, for functions
// uniformly continuous and bounded on the simplex in ℝᵐ⁺ᵏ. By induction on m,
// for every k at once: with none integrated out the integrand is a value
// and the sum splits; integrating out m + 1 at q integrates over t ∈
// [0, R − Σ q] the functions integrating out m at (t, q) (IntegrateOutStep),
// continuous in t (IntegrateOut, FirstCoordinateIntegral), where the
// hypothesis at k + 1 splits the integrand of the sum, and the Riemann
// integral of a sum of continuous functions is the sum of their integrals.
func additiveOnSimplex(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀m k:num. ∀R:real. ∀G H:((num → real) → real).",
		Hypotheses: []string{
			"«bounded»(m + k, R, G)",
			"«uniform»(m + k, R, G)",
			"«bounded»(m + k, R, H)",
			"«uniform»(m + k, R, H)",
		},
		Conclusion: "∀q:(num → real). " +
			"    q ∈ «Δ»(k, R) ⇒ " +
			"    «Ψ»(λx:(num → real). G(x) + H(x), m, k, q) = «Ψ»(G, m, k, q) + «Ψ»(H, m, k, q)",
	}, func(a *Argument, m *Expr[Nat]) {
		a.Induct(m)
		a.Base(
			"with no coordinate integrated out the integrands are values, and the sum splits",
			func(b *Argument) {
				b.FixAs[Nat]("k")
				b.FixAs[Real]("R")
				b.FixAs[Fun[Fun[Nat, Real], Real]]("G")
				b.FixAs[Fun[Fun[Nat, Real], Real]]("H")
				b.Assume()
				b.FixAs[Fun[Nat, Real]]("q")
				b.Assume()
				b.Show(
					"the integral over ℝ⁰ is the value at the zero vector",
					Simp(Fwd(vec_integral.VecIntegralDef)),
					ByArith())
			})
		a.Step(
			"integrating out m + 1 coordinates integrates over t the functions integrating out m at (t, q)",
			func(b *Argument, ih Fact) {
				k := b.FixAs[Nat]("k")
				R := b.FixAs[Real]("R")
				G := b.FixAs[Fun[Fun[Nat, Real], Real]]("G")
				H := b.FixAs[Fun[Fun[Nat, Real], Real]]("H")
				regroup := b.Have(
					"m + 1 + k is m + (k + 1)",
					"suc(m) + k = m + (k + 1)",
					ByArith())
				parts := b.Conjuncts(
					b.Simplified(b.Assume(), Fwd(regroup)),
					"G is bounded",
					"and uniformly continuous",
					"so is H",
					"and uniformly continuous")
				q := b.FixAs[Fun[Nat, Real]]("q")
				inside := b.Assume()
				next := b.TermAs[Nat]("k + 1")
				zero := b.TermAs[Real]("&0")
				top := b.TermAs[Real]("R - Σ_{j<k} q(j)")
				interval := b.TermAs[Set[Real]]("⟦&0, R - Σ_{j<k} q(j)⟧")
				fG := b.TermAs[Fun[Real, Real]]("λt:real. «Ψ»(G, m, k + 1, «cons»(t, q))")
				fH := b.TermAs[Fun[Real, Real]]("λt:real. «Ψ»(H, m, k + 1, «cons»(t, q))")
				fSum := b.TermAs[Fun[Real, Real]](
					"λt:real. «Ψ»(G, m, k + 1, «cons»(t, q)) + «Ψ»(H, m, k + 1, «cons»(t, q))")
				fGH := b.TermAs[Fun[Real, Real]](
					"λt:real. «Ψ»(λx:(num → real). G(x) + H(x), m, k + 1, «cons»(t, q))")
				continuousG := b.Have(
					"integrating out m coordinates of G at (t, q) is continuous in t",
					"real_continuous_on(⟦&0, R - Σ_{j<k} q(j)⟧, λt:real. «Ψ»(G, m, k + 1, «cons»(t, q)))",
					By(
						inside,
						parts[0],
						parts[1],
						At(IntegrateOut, m, next, R, G),
						At(FirstCoordinateIntegral, k, R, b.TermAs[Fun[Fun[Nat, Real], Real]]("«Ψ»(G, m, k + 1)"))))
				continuousH := b.Have(
					"and so is that of H",
					"real_continuous_on(⟦&0, R - Σ_{j<k} q(j)⟧, λt:real. «Ψ»(H, m, k + 1, «cons»(t, q)))",
					By(
						inside,
						parts[2],
						parts[3],
						At(IntegrateOut, m, next, R, H),
						At(FirstCoordinateIntegral, k, R, b.TermAs[Fun[Fun[Nat, Real], Real]]("«Ψ»(H, m, k + 1)"))))
				split := b.Have(
					"on [0, R − Σ q] the hypothesis at k + 1 splits the integrand of the sum",
					Statement{
						Binders: "∀t:real.",
						Hypotheses: []string{
							"&0 ≤ t",
							"t ≤ R - Σ_{j<k} q(j)",
						},
						Conclusion: "«Ψ»(G, m, k + 1, «cons»(t, q)) + «Ψ»(H, m, k + 1, «cons»(t, q)) = " +
							"«Ψ»(λx:(num → real). G(x) + H(x), m, k + 1, «cons»(t, q))",
					},
					Derive(func(c *Argument) {
						t := c.FixAs[Real]("t")
						tRange := c.Assume()
						c.Show(
							"(t, q) lies in the simplex in ℝᵏ⁺¹",
							By(
								parts[0],
								parts[1],
								parts[2],
								parts[3],
								inside,
								tRange,
								At(PrependInSimplex, k, R, q, t),
								ih.At(next, R, G, H)))
					}))
				onInterval := b.Have(
					"so on [0, R − Σ q] the two agree",
					Statement{
						Binders: "∀t:real.",
						Hypotheses: []string{
							"t ∈ ⟦&0, R - Σ_{j<k} q(j)⟧",
						},
						Conclusion: "«Ψ»(G, m, k + 1, «cons»(t, q)) + «Ψ»(H, m, k + 1, «cons»(t, q)) = " +
							"«Ψ»(λx:(num → real). G(x) + H(x), m, k + 1, «cons»(t, q))",
					},
					Derive(func(c *Argument) {
						t := c.FixAs[Real]("t")
						tIn := c.Assume()
						c.Show(
							"t lies between 0 and R − Σ q",
							ByArith(tIn, split.At(t), real_topology.RealClosedIntervalDef))
					}))
				continuousSum := b.Have(
					"and the integrand of the sum is continuous in t",
					"real_continuous_on(⟦&0, R - Σ_{j<k} q(j)⟧, "+
						"    λt:real. «Ψ»(λx:(num → real). G(x) + H(x), m, k + 1, «cons»(t, q)))",
					By(
						continuousG,
						continuousH,
						onInterval,
						real_continuous.ContinuousOnAdd.At(fG, fH, interval),
						At(real_continuous.ContinuousOnCongruence, interval, fSum, fGH)))
				nonnegative := b.Have(
					"R − Σ q is nonnegative",
					"&0 ≤ R - Σ_{j<k} q(j)",
					ByArith(
						inside,
						real_sum.Nonneg.At(
							b.TermAs[Set[Nat]]("{j:num | j < k}"), b.TermAs[Fun[Nat, Real]]("λj:num. q(j)"))))
				betweenEnds := b.Have(
					"between min(0, R − Σ q) and max(0, R − Σ q) the two agree",
					Statement{
						Binders: "∀t:real.",
						Hypotheses: []string{
							"min(&0, R - Σ_{j<k} q(j)) ≤ t",
							"t ≤ max(&0, R - Σ_{j<k} q(j))",
						},
						Conclusion: "«Ψ»(λx:(num → real). G(x) + H(x), m, k + 1, «cons»(t, q)) = " +
							"«Ψ»(G, m, k + 1, «cons»(t, q)) + «Ψ»(H, m, k + 1, «cons»(t, q))",
					},
					Derive(func(c *Argument) {
						t := c.FixAs[Real]("t")
						tRange := c.Assume()
						c.Show(
							"t lies between 0 and R − Σ q",
							ByArith(tRange, nonnegative, split.At(t)))
					}))
				integralG := b.TermAs[Real](
					"real_integral(λt:real. «Ψ»(G, m, k + 1, «cons»(t, q)), &0, R - Σ_{j<k} q(j))")
				integralH := b.TermAs[Real](
					"real_integral(λt:real. «Ψ»(H, m, k + 1, «cons»(t, q)), &0, R - Σ_{j<k} q(j))")
				sumIntegral := b.Have(
					"the integral of the sum of two continuous functions is the sum of their integrals",
					"real_integral(λt:real. «Ψ»(λx:(num → real). G(x) + H(x), m, k + 1, «cons»(t, q)), "+
						"    &0, "+
						"    R - Σ_{j<k} q(j)) = "+
						"real_integral(λt:real. «Ψ»(G, m, k + 1, «cons»(t, q)), &0, R - Σ_{j<k} q(j)) + "+
						"real_integral(λt:real. «Ψ»(H, m, k + 1, «cons»(t, q)), &0, R - Σ_{j<k} q(j))",
					By(
						nonnegative,
						continuousG,
						continuousH,
						betweenEnds,
						real_integral.ContinuousHasIntegral.At(fG, zero, top),
						real_integral.ContinuousHasIntegral.At(fH, zero, top),
						real_integral.HasIntegralAdd.At(fG, fH, zero, top, integralG, integralH),
						real_integral.HasIntegralValue.At(fSum, zero, top, b.TermAs[Real](
							"real_integral(λt:real. «Ψ»(G, m, k + 1, «cons»(t, q)), &0, R - Σ_{j<k} q(j)) + "+
								"real_integral(λt:real. «Ψ»(H, m, k + 1, «cons»(t, q)), &0, R - Σ_{j<k} q(j))")),
						real_integral.IntegralCongruence.At(fGH, fSum, zero, top)))
				b.Show(
					"integrating out m + 1 coordinates, for G + H, G and H",
					Simp(Fwd(nat_arith.Add1)),
					By(
						inside,
						continuousG,
						continuousH,
						continuousSum,
						sumIntegral,
						At(IntegrateOutStep, m, k, R, G, q),
						At(IntegrateOutStep, m, k, R, H, q),
						At(
							IntegrateOutStep, m, k, R, b.TermAs[Fun[Fun[Nat, Real], Real]]("λx:(num → real). G(x) + H(x)"), q)))
			})
	})
}

// ReducedSimplexCompact — the reduced simplex of size R is compact in ℝᵐ. It
// is closed, ℝᵐ met with the slabs where a coordinate lies in [0, R] and the
// slab where the sum of the coordinates does, each the preimage of [0, R]
// under a continuous function; and bounded, each coordinate of its points
// lying in [0, R], so that their norms are at most m·R (Heine–Borel).
var ReducedSimplexCompact = reducedSimplexCompactThm{family.Add(registry.ProofEntry{
	Name: "ReducedSimplexCompact",
	Key:  "prop_7ef4571693706000",
	Build: family.Theorem(Statement{
		Binders:    "∀m:num. ∀R:real.",
		Conclusion: "compact_in(euclidean_topology(m), «Δ»(m, R))",
	}, func(a *Argument, m *Expr[Nat], R *Expr[Real]) {
		type point = Fun[Nat, Real]
		space := a.TermAs[Set[Set[point]]]("euclidean_topology(m)")
		line := a.TermAs[Set[Set[Real]]]("real_topology")
		zero := a.TermAs[Real]("&0")
		below := a.TermAs[Set[Nat]]("{j:num | j < m}")
		inRange := a.Have(
			"on the simplex each coordinate lies in [0, R], a term of a sum of nonnegative terms at most R",
			"∀x:(num → real). x ∈ «Δ»(m, R) ⇒ ∀i:num. i < m ⇒ &0 ≤ x(i) ∧ x(i) ≤ R",
			Derive(func(b *Argument) {
				b.FixAs[point]("x")
				parts := b.Conjuncts(
					b.Assume(),
					"x is an m-vector",
					"its coordinates are nonnegative",
					"they sum to at most R")
				i := b.FixAs[Nat]("i")
				lt := b.Assume()
				b.Show(
					"x(i) is at most the sum",
					ByArith(
						lt,
						parts[1],
						parts[2],
						num_segment.FiniteBelowStrict.At(m),
						real_sum.TermBound.At(below, b.TermAs[Fun[Nat, Real]]("λj:num. x(j)"), R, i)))
			}))
		sumRange := a.Have(
			"and so does the sum of the coordinates",
			"∀x:(num → real). x ∈ «Δ»(m, R) ⇒ &0 ≤ Σ_{j<m} x(j) ∧ Σ_{j<m} x(j) ≤ R",
			Derive(func(b *Argument) {
				b.FixAs[point]("x")
				parts := b.Conjuncts(
					b.Assume(),
					"x is an m-vector",
					"its coordinates are nonnegative",
					"they sum to at most R")
				b.Show(
					"a sum of nonnegative terms is nonnegative",
					ByArith(parts[1], parts[2], real_sum.Nonneg.At(below, b.TermAs[Fun[Nat, Real]]("λj:num. x(j)"))))
			}))
		slabs := a.Have(
			"a point lies in the simplex exactly when it lies "+
				"in ℝᵐ and its sum and its coordinates lie in [0, R]",
			"∀x:(num → real). "+
				"    x ∈ «Δ»(m, R) ⇔ "+
				"    x ∈ ⋃euclidean_topology(m) ∧ "+
				"    x ∈ preimage_on(⋃euclidean_topology(m), λx:(num → real). Σ_{j<m} x(j), ⟦&0, R⟧) ∧ "+
				"    (∀i:num. i < m ⇒ x ∈ preimage_on(⋃euclidean_topology(m), λx:(num → real). x(i), ⟦&0, R⟧))",
			Derive(func(b *Argument) {
				x := b.FixAs[point]("x")
				b.Iff()
				b.Forward(
					"a point of the simplex lies in every slab",
					func(c *Argument, inside Fact) {
						parts := c.Conjuncts(
							inside,
							"x is an m-vector",
							"its coordinates are nonnegative",
							"they sum to at most R")
						inSpace := c.Have(
							"x lies in ℝᵐ",
							"x ∈ ⋃euclidean_topology(m)",
							BySets(parts[0], euclidean_topology.EuclideanSpace.At(m)))
						sum := c.Have(
							"its sum lies in [0, R]",
							"x ∈ preimage_on(⋃euclidean_topology(m), λx:(num → real). Σ_{j<m} x(j), ⟦&0, R⟧)",
							By(
								inSpace,
								inside,
								sumRange.At(x),
								real_topology.ClosedIntervalMembership.At(c.TermAs[Real]("Σ_{j<m} x(j)"), zero, R)))
						coordinates := c.Have(
							"and so do its coordinates",
							"∀i:num. i < m ⇒ x ∈ preimage_on(⋃euclidean_topology(m), λx:(num → real). x(i), ⟦&0, R⟧)",
							Derive(func(d *Argument) {
								d.FixAs[Nat]("i")
								lt := d.Assume()
								d.Show(
									"x(i) lies in [0, R]",
									By(
										inSpace,
										inside,
										lt,
										inRange.At(x),
										real_topology.ClosedIntervalMembership.At(d.TermAs[Real]("x(i)"), zero, R)))
							}))
						c.Show(
							"all three",
							By(inSpace, sum, coordinates))
					})
				b.Backward(
					"a point of ℝᵐ in every slab lies in the simplex",
					func(c *Argument, given Fact) {
						parts := c.Conjuncts(
							given,
							"x lies in ℝᵐ",
							"its sum lies in [0, R]",
							"so do its coordinates")
						isVec := c.Have(
							"x is an m-vector",
							"vec⟨m⟩(x)",
							BySets(parts[0], euclidean_topology.EuclideanSpace.At(m)))
						nonnegative := c.Have(
							"its coordinates are nonnegative",
							"∀i:num. i < m ⇒ &0 ≤ x(i)",
							Derive(func(d *Argument) {
								i := d.FixAs[Nat]("i")
								lt := d.Assume()
								d.Show(
									"x(i) lies in [0, R]",
									ByArith(
										lt,
										parts[2].At(i),
										real_topology.ClosedIntervalMembership.At(d.TermAs[Real]("x(i)"), zero, R)))
							}))
						c.Show(
							"and they sum to at most R",
							ByArith(
								isVec,
								nonnegative,
								parts[1],
								real_topology.ClosedIntervalMembership.At(c.TermAs[Real]("Σ_{j<m} x(j)"), zero, R)))
					})
			}))
		coordinates := a.Have(
			"the points of ℝᵐ whose coordinate i lies in [0, R] form a closed set",
			"∀i:num. "+
				"    closed_in(euclidean_topology(m), "+
				"        preimage_on(⋃euclidean_topology(m), λx:(num → real). x(i), ⟦&0, R⟧))",
			Derive(func(b *Argument) {
				b.FixAs[Nat]("i")
				b.Show(
					"a coordinate is continuous, and [0, R] is closed",
					By(
						euclidean_topology.CoordinateContinuous,
						continuous.ClosedPreimage.At(space, line, b.TermAs[Fun[point, Real]]("λx:(num → real). x(i)")),
						real_topology.ClosedIntervalClosed.At(zero, R)))
			}))
		sumMap := a.TermAs[Fun[point, Real]]("λx:(num → real). Σ_{j<m} x(j)")
		sumClosed := a.Have(
			"so do those whose coordinates sum to a number in [0, R], the sum being continuous",
			"closed_in(euclidean_topology(m), "+
				"    preimage_on(⋃euclidean_topology(m), λx:(num → real). Σ_{j<m} x(j), ⟦&0, R⟧))",
			By(
				euclidean_topology.EuclideanTopology.At(m),
				euclidean_topology.CoordinateContinuous,
				real_valued.ContinuousRealSum.At(
					space, a.TermAs[Fun[Nat, Fun[point, Real]]]("λj:num. λx:(num → real). x(j)"), m),
				continuous.ClosedPreimage.At(space, line, sumMap),
				real_topology.ClosedIntervalClosed.At(zero, R)))
		closedSets := a.Have(
			"ℝᵐ and these slabs are closed",
			Statement{
				Binders: "∀c:set(num → real).",
				Hypotheses: []string{
					"c ∈ " +
						"insert(⋃euclidean_topology(m), " +
						"    insert(preimage_on(⋃euclidean_topology(m), λx:(num → real). Σ_{j<m} x(j), ⟦&0, R⟧), " +
						"        image(λi:num. preimage_on(⋃euclidean_topology(m), λx:(num → real). x(i), ⟦&0, R⟧), " +
						"            {i:num | i < m})))",
				},
				Conclusion: "closed_in(euclidean_topology(m), c)",
			},
			Simp(Fwd(set_basic.ForallInInsert), Fwd(set_image.ForallInImage)),
			By(
				coordinates,
				sumClosed,
				topological_space.SpaceClosed,
				euclidean_topology.EuclideanTopology.At(m)))
		meet := a.Have(
			"the simplex is their intersection",
			"«Δ»(m, R) = "+
				"⋂insert(⋃euclidean_topology(m), "+
				"    insert(preimage_on(⋃euclidean_topology(m), λx:(num → real). Σ_{j<m} x(j), ⟦&0, R⟧), "+
				"        image(λi:num. preimage_on(⋃euclidean_topology(m), λx:(num → real). x(i), ⟦&0, R⟧), "+
				"            {i:num | i < m})))",
			Simp(Fwd(set_basic.Extension), Fwd(set_algebra.IntersInsert), Fwd(set_image.IntersImage)),
			BySets(slabs))
		closed := a.Have(
			"so the simplex is closed in ℝᵐ",
			"closed_in(euclidean_topology(m), «Δ»(m, R))",
			meet.Rw(),
			By(
				closedSets,
				set_algebra.InsertNotEmpty,
				topological_space.IntersClosed,
				euclidean_topology.EuclideanTopology.At(m)))
		normBound := a.Have(
			"and its points have norm at most m·R",
			"∀x:(num → real). x ∈ «Δ»(m, R) ⇒ ‖x‖_m ≤ &m * R",
			Derive(func(b *Argument) {
				x := b.FixAs[point]("x")
				inside := b.Assume()
				sized := b.Have(
					"each coordinate is at most R in size",
					"∀i:num. i < m ⇒ |x(i)| ≤ R",
					Derive(func(c *Argument) {
						c.FixAs[Nat]("i")
						lt := c.Assume()
						c.Show(
							"x(i) lies in [0, R]",
							ByArith(lt, inside, inRange.At(x)))
					}))
				b.Show(
					"m coordinates each at most R",
					By(sized, At(euclidean.CoordinateNormBound, m, x, R)))
			}))
		a.Show(
			"closed and bounded, so compact",
			By(
				closed,
				normBound,
				euclidean_topology.HeineBorel.At(m, a.TermAs[Set[point]]("«Δ»(m, R)"), a.TermAs[Real]("&m * R"))))
	}),
})}

// SimplexContinuousUniform — a function continuous on the reduced simplex is
// bounded and uniformly continuous there: the simplex is compact
// (ReducedSimplexCompact), so the function's values form a compact, hence
// bounded, set, and points within δ/(m + 1) coordinatewise are within δ in
// norm, where δ serves the uniform continuity on a compact set
// (euclidean_topology.CompactSubspaceUniformlyContinuous).
var SimplexContinuousUniform = simplexContinuousUniformThm{family.Add(registry.ProofEntry{
	Name: "SimplexContinuousUniform",
	Key:  "prop_61da40416c257fe2",
	Build: family.Theorem(Statement{
		Binders: "∀m:num. ∀R:real. ∀G:((num → real) → real).",
		Hypotheses: []string{
			"continuous_map(subtopology(euclidean_topology(m), «Δ»(m, R)), real_topology, G)",
		},
		Conclusion: "«bounded»(m, R, G) ∧ «uniform»(m, R, G)",
	}, func(a *Argument, m *Expr[Nat], R *Expr[Real], G *Arrow[Fun[Nat, Real], Real], continuity Fact) {
		type point = Fun[Nat, Real]
		space := a.TermAs[Set[Set[point]]]("euclidean_topology(m)")
		simplex := a.TermAs[Set[point]]("«Δ»(m, R)")
		compactness := At(ReducedSimplexCompact, m, R)
		boundedG := a.Have(
			"G is bounded on the simplex",
			"«bounded»(m, R, G)",
			Derive(func(b *Argument) {
				values := b.Have(
					"its values there form a compact set of reals",
					"compact_in(real_topology, image(G, «Δ»(m, R)))",
					By(
						continuity,
						compactness,
						compact.CompactInOwnSubtopology.At(space, simplex),
						continuous.ImageCompact))
				B, bound := b.UnpackAs[Real](
					GroupPremises(values, real_topology.CompactBounded.At(b.TermAs[Set[Real]]("image(G, «Δ»(m, R))"))),
					"B")
				b.Take(B)
				y := b.FixAs[point]("y")
				inside := b.Assume()
				b.Show(
					"G(y) is one of them",
					By(inside, bound.At(G.Apply(y)), set_image.FunInImage.At(G, simplex, y)))
			}))
		uniformG := a.Have(
			"and uniformly continuous there",
			"«uniform»(m, R, G)",
			Derive(func(b *Argument) {
				ε := b.FixAs[Real]("ε")
				positive := b.Assume()
				d, near := b.UnpackAs[Real](
					GroupPremises(
						compactness,
						continuity,
						positive,
						At(euclidean_topology.CompactSubspaceUniformlyContinuous, m, simplex, G, ε)),
					"d")
				parts := b.Conjuncts(
					near,
					"d is positive",
					"points of the simplex within d in norm move G by less than ε")
				b.Take(b.TermAs[Real]("d / (&m + &1)"))
				within := b.Have(
					"points within d/(m + 1) coordinatewise are within d in norm",
					Statement{
						Binders: "∀y z:(num → real).",
						Hypotheses: []string{
							"y ∈ «Δ»(m, R)",
							"z ∈ «Δ»(m, R)",
							"∀j:num. j < m ⇒ |y(j) - z(j)| < d / (&m + &1)",
						},
						Conclusion: "|G(y) - G(z)| < ε",
					},
					Derive(func(c *Argument) {
						y := c.FixAs[point]("y")
						z := c.FixAs[point]("z")
						given := c.Conjuncts(
							c.Assume(),
							"y lies in the simplex",
							"so does z",
							"they are within d/(m + 1) coordinatewise")
						swapped := c.Have(
							"z and y are within d/(m + 1) coordinatewise",
							"∀i:num. i < m ⇒ |z(i) - y(i)| < d / (&m + &1)",
							Derive(func(e *Argument) {
								i := e.FixAs[Nat]("i")
								lt := e.Assume()
								e.Show(
									"the distance is symmetric",
									ByArith(lt, given[2].At(i)))
							}))
						close := c.Have(
							"so y and z are within d in norm",
							"‖y - z‖_m < d",
							By(
								parts[0],
								swapped,
								At(euclidean.CoordinateDistBound, m, y, z, d),
								At(euclidean.VecDistDef, m, y, z)))
						c.Show(
							"the uniform continuity on the compact simplex",
							By(given[0], given[1], close, parts[1].At(y, z)))
					}))
				b.Show(
					"d/(m + 1) is positive and serves",
					ByArith(parts[0], within))
			}))
		a.Show(
			"both",
			By(boundedG, uniformG))
	}),
})}

// ReducedSimplexIntegralSum — over the reduced simplex of size 1, read as
// the points whose affine coordinates lie in the standard simplex and
// extended by zero outside it, the integral of a finite sum of integrands
// continuous there is the sum of their integrals: the two readings of the
// simplex agree (euclidean_simplex.SimplexReading), and on the reduced
// simplex the integral adds, term by term (ReducedSimplexIntegralAdd).
var ReducedSimplexIntegralSum = reducedSimplexIntegralSumThm{family.Add(registry.ProofEntry{
	Name: "ReducedSimplexIntegralSum",
	Key:  "prop_6d3c499dbe559956",
	Build: family.Sections(Statement{
		Binders: "∀m N:num. ∀h:(num → (num → real) → real).",
		Hypotheses: []string{
			"∀i:num. " +
				"    i < N ⇒ " +
				"    continuous_map(subtopology(euclidean_topology(m), " +
				"            {x:num → real | " +
				"                vec⟨m⟩(x) ∧ simplex_affine_coordinates(m, x) ∈ euclidean_simplex(m)}), " +
				"        real_topology, " +
				"        h(i))",
		},
		Conclusion: "vec_integral⟨m⟩(λx:(num → real). " +
			"        COND(vec⟨m⟩(x) ∧ simplex_affine_coordinates(m, x) ∈ euclidean_simplex(m), " +
			"            Σ_{i<N} h(i, x), " +
			"            &0)) = " +
			"Σ_{i<N} vec_integral⟨m⟩(λx:(num → real). COND(vec⟨m⟩(x) ∧ simplex_affine_coordinates(m, x) ∈ euclidean_simplex(m), h(i, x), &0))",
	}, func(ctx *Script, headline string) *GoalStackNode {
		sums := sumOnSimplex(ctx)
		return ctx.Theorem(headline, func(
			a *Argument,
			m, N *Expr[Nat],
			h *Expr[Fun[Nat, Fun[Fun[Nat, Real], Real]]],
			continuity Fact,
		) {
			simplex := a.Have(
				"the points whose affine coordinates lie in the "+
					"standard simplex form the reduced simplex of size 1",
				"{x:num → real | vec⟨m⟩(x) ∧ simplex_affine_coordinates(m, x) ∈ euclidean_simplex(m)} = "+
					"{x:num → real | vec⟨m⟩(x) ∧ (∀i:num. i < m ⇒ &0 ≤ x(i)) ∧ Σ_{i<m} x(i) ≤ &1}",
				BySets(euclidean_simplex.SimplexReading))
			a.Show(
				"read through the reduced simplex, this is the sum over it",
				Simp(Rev(euclidean_simplex.SimplexReading)),
				By(a.Simplified(continuity, Fwd(simplex)), At(sums, m, N, h)))
		})
	}),
})}

// sumOnSimplex — the integral over the reduced simplex of size 1 of a finite
// sum of functions continuous there is the sum of their integrals: by
// induction on the number of terms, each function and each partial sum being
// bounded and uniformly continuous on the compact simplex
// (SimplexContinuousUniform), so that the integral adds (ReducedSimplexIntegralAdd).
func sumOnSimplex(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀m N:num. ∀h:(num → (num → real) → real).",
		Hypotheses: []string{
			"∀i:num. " +
				"    i < N ⇒ continuous_map(subtopology(euclidean_topology(m), «Δ»(m, &1)), real_topology, h(i))",
		},
		Conclusion: "«∫Δ»(m, &1, λx:(num → real). Σ_{i<N} h(i, x)) = Σ_{i<N} «∫Δ»(m, &1, h(i))",
	}, func(a *Argument, m *Expr[Nat]) {
		a.Induct("N")
		a.Base(
			"the empty sum integrates to 0",
			func(b *Argument) {
				b.FixAs[Fun[Nat, Fun[Fun[Nat, Real], Real]]]("h")
				b.Assume()
				b.Show(
					"the integrand vanishes",
					Simp(Fwd(real_sum.BelowClauses)),
					By(vec_integral.IntegralZero))
			})
		a.Step(
			"one more term: the integral adds over the partial sum and the new function",
			func(b *Argument, ih Fact) {
				h := b.FixAs[Fun[Nat, Fun[Fun[Nat, Real], Real]]]("h")
				given := b.Assume()
				type point = Fun[Nat, Real]
				one := b.TermAs[Real]("&1")
				space := b.TermAs[Set[Set[point]]]("subtopology(euclidean_topology(m), «Δ»(m, &1))")
				N := b.TermAs[Nat]("N")
				earlier := b.Have(
					"the first N functions are continuous on the simplex",
					Statement{
						Binders: "∀i:num.",
						Hypotheses: []string{
							"i < N",
						},
						Conclusion: "continuous_map(subtopology(euclidean_topology(m), «Δ»(m, &1)), real_topology, h(i))",
					},
					Derive(func(c *Argument) {
						i := c.FixAs[Nat]("i")
						lt := c.Assume()
						c.Show(
							"i < N + 1",
							ByArith(lt, given.At(i)))
					}))
				last := b.Have(
					"and so is the new one",
					"continuous_map(subtopology(euclidean_topology(m), «Δ»(m, &1)), real_topology, h(N))",
					ByArith(given.At(N)))
				topology := b.Have(
					"the simplex is a space",
					"is_topology(subtopology(euclidean_topology(m), «Δ»(m, &1)))",
					By(topological_space.SubtopologyTopology, euclidean_topology.EuclideanTopology.At(m)))
				partialSum := b.TermAs[Fun[point, Real]]("λx:(num → real). Σ_{i<N} h(i, x)")
				newTerm := b.TermAs[Fun[point, Real]]("h(N)")
				partial := b.Have(
					"so is their partial sum",
					"continuous_map(subtopology(euclidean_topology(m), «Δ»(m, &1)), "+
						"    real_topology, "+
						"    λx:(num → real). Σ_{i<N} h(i, x))",
					By(topology, earlier, real_valued.ContinuousRealSum.At(space, h, N)))
				b.Show(
					"the integral of the partial sum plus the new function",
					Simp(Fwd(real_sum.BelowClauses)),
					By(
						earlier,
						partial,
						last,
						At(SimplexContinuousUniform, m, one, partialSum),
						At(SimplexContinuousUniform, m, one, newTerm),
						At(ReducedSimplexIntegralAdd, m, one, partialSum, newTerm),
						ih.At(h)))
			})
	})
}
