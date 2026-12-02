// compact_support.go — the continuous functions with compact support,
// «Cc»(n, g), which are of rapid decay (CcRapid), and the corollaries of the
// rapid-decay route for them. Such a function is zero off a box ⟦−R, R⟧ⁿ
// (CompactSupportBound); a function bounded by B and zero off the box has
// integral at most B times the box's volume (IntegralBound); and the slice
// integrals and inner integrals of a continuous function with compact
// support are again continuous with compact support
// (IntegralSliceContinuous, InnerIntegralContinuous).

package vec_integral

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/real/lebesgue_integral"
	"github.com/euc-ai/xugo/library/proofs/real/real_pow"
	"github.com/euc-ai/xugo/library/proofs/real/real_topology"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/proofs/topology/continuous"
	"github.com/euc-ai/xugo/library/proofs/vector/euclidean"
	"github.com/euc-ai/xugo/library/proofs/vector/euclidean_topology"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_smooth"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_space"
	"github.com/euc-ai/xugo/library/registry"
	"github.com/euc-ai/xugo/prover/proof"
)

// CompactSupportBound — a function with compact support on ℝⁿ vanishes at
// every n-vector with a coordinate beyond some R: the support K is
// compact, so its points have norm at most some R, and a coordinate being
// at most the norm, such a vector lies off K.
var CompactSupportBound = compactSupportBoundThm{family.Add(registry.ProofEntry{
	Name: "CompactSupportBound",
	Key:  "prop_c7a949d95b5d4f1b",
	Build: family.Theorem(Statement{
		Binders: "∀n:num. ∀U:set(num → real). ∀g:((num → real) → real).",
		Hypotheses: []string{
			"vec_compactly_supported_in⟨n⟩(U, g)",
		},
		Conclusion: "∃R:real. ∀x:(num → real). ∀i:num. vec⟨n⟩(x) ∧ i < n ∧ R < |x(i)| ⇒ g(x) = &0",
	}, func(
		a *Argument,
		n *Expr[Nat],
		U *Expr[Set[Fun[Nat, Real]]],
		g *Arrow[Fun[Nat, Real], Real],
		support Fact,
	) {
		K, supported := a.UnpackAs[Set[Fun[Nat, Real]]](
			a.Unfolded(support, vec_smooth.CompactlySupportedInDef), "K")
		onK := a.Conjuncts(
			supported,
			"K is compact",
			"K lies in U",
			"g vanishes at the n-vectors off K")
		compactK, vanishes := onK[0], onK[2]
		R, radius := a.ObtainAs[Real](
			"K is bounded, a compact set of ℝⁿ: its points have norm at most some R",
			"∃R:real. ∀x:(num → real). x ∈ K ⇒ ‖x‖_n ≤ R",
			By(euclidean_topology.CompactIffClosedBounded.At(n, K), compactK),
			Named("R"))
		a.Take(R)
		x := a.VecFixAs[Real, DimN]("x")
		i := a.FixAs[Nat]("i")
		given := a.Assume()
		a.Show(
			"a coordinate of x beyond R puts its norm beyond R, and x off K",
			ByArith(given, radius.At(x), vanishes.At(x), euclidean.ComponentLeNorm.At(i, x)))
	}),
})}

// CcRapid — a continuous function with compact support decreases rapidly:
// the support K is compact, so its points have norm at most some B and g,
// whose values on K form a compact set of reals, is at most some M in
// absolute value there; on K the weight (1 + ⟪x, x⟫)ᵖ is then at most
// (1 + B²)ᵖ, and off K g vanishes.
var CcRapid = ccRapidThm{family.Add(registry.ProofEntry{
	Name: "CcRapid",
	Key:  "prop_927edaac09441f55",
	Build: family.Theorem(Statement{
		Binders:    "∀n:num. ∀g:((num → real) → real).",
		Hypotheses: []string{"«Cc»(n, g)"},
		Conclusion: "«rapid»(n, g)",
	}, func(a *Argument, n *Expr[Nat], g *Arrow[Fun[Nat, Real], Real], continuity, support Fact) {
		K, supported := a.UnpackAs[Set[Fun[Nat, Real]]](
			a.Unfolded(support, vec_smooth.CompactlySupportedInDef), "K")
		onK := a.Conjuncts(
			supported,
			"K is compact",
			"K lies in ℝⁿ",
			"g vanishes at the n-vectors off K")
		compactK, vanishes := onK[0], onK[2]
		_, radius := a.ObtainAs[Real](
			"K is bounded, a compact set of ℝⁿ: its points have norm at most some B",
			"∃B:real. ∀x:(num → real). x ∈ K ⇒ ‖x‖_n ≤ B",
			By(euclidean_topology.CompactIffClosedBounded.At(n, K), compactK),
			Named("B"))
		_, height := a.ObtainAs[Real](
			"g is at most some M in absolute value on K, its values there a "+
				"compact set of reals, the image of the compact K under a continuous map",
			"∃M:real. ∀x:(num → real). x ∈ K ⇒ |g(x)| ≤ M",
			By(
				compactK,
				real_topology.CompactBounded.At(a.TermAs[Set[Real]]("image(g, K)")),
				continuous.ImageCompact.Read(continuity).At(K),
				At(set_image.FunInImage, g, K)),
			Named("M"))
		decay := a.Have(
			"every power of 1 + ⟪x, x⟫ times |g| is at most (1 + B²)ᵖ·|M|",
			"∀p:num. ∃C:real. ∀x:(num → real). vec⟨n⟩(x) ⇒ real_pow(&1 + ⟪x, x⟫_n, p) * |g(x)| ≤ C",
			Derive(func(b *Argument) {
				p := b.FixAs[Nat]("p")
				b.Take(b.Term("real_pow(&1 + B ^ 2, p) * |M|"))
				x := b.VecFixAs[Real, DimN]("x")
				isVec := b.Assume()
				base := b.TermAs[Real]("&1 + B ^ 2")
				b.Cases(b.Term("x ∈ K"))
				b.When(
					"on K both factors are bounded",
					func(c *Argument, xInK Fact) {
						weight := c.Have(
							"the weight at x is at most (1 + B²)ᵖ, ⟪x, x⟫ being ‖x‖² and ‖x‖ at most B",
							"real_pow(&1 + ⟪x, x⟫_n, p) ≤ real_pow(&1 + B ^ 2, p)",
							ByArith(
								radius.At(x),
								xInK,
								euclidean.NormPow2.At(x),
								euclidean.NormNonneg.At(x),
								real_pow.PowMonoBase.At(c.TermAs[Real]("&1 + ⟪x, x⟫_n"), base, p)))
						c.Show(
							"so the product is at most (1 + B²)ᵖ·|M|, the bound being nonnegative",
							ByArith(height.At(x), xInK, weight, real_pow.PowNonneg.At(base, p)))
					})
				b.Otherwise(
					"off K g vanishes",
					func(c *Argument, xOffK Fact) {
						c.Show(
							"so the product is 0, below the nonnegative (1 + B²)ᵖ·|M|",
							ByArith(vanishes.At(x), isVec, xOffK, real_pow.PowNonneg.At(base, p)))
					})
			}))
		a.Show(
			"g is continuous and decreases rapidly",
			By(continuity, decay))
	}),
})}

// IntegralBound — the integral of a function bounded by B and zero off the
// box ⟦−R, R⟧ⁿ is at most B times the box's volume. By induction on n, for
// every function and bound at once: over ℝ⁰ the integral is the value at the
// zero vector. Over ℝⁿ⁺¹ each slice x ↦ g(x, t) is bounded by B and zero off
// the box ⟦−R, R⟧ⁿ, so by the hypothesis at n its integral is at most
// B·(2R)ⁿ; for t off ⟦−R, R⟧ the slice is zero at every n-vector, its
// coordinate n being t, and the hypothesis at n with the bound 0 makes its
// integral 0. On the line a function so bounded and zero off ⟦−R, R⟧
// integrates to at most B·(2R)ⁿ·2R.
var IntegralBound = integralBoundThm{family.Add(registry.ProofEntry{
	Name: "IntegralBound",
	Key:  "prop_31a18b70f51c8042",
	Reading: "No continuity is asked: the Lebesgue integral of each part is a supremum " +
		"over simple functions below it, monotone without measurability. &0 ≤ R is " +
		"load-bearing: for R < 0 and n ≥ 1 every n-vector is off the box, so the integral is " +
		"0, while B·(2R)ⁿ is negative for B > 0 and n odd. At n = 0 the bound is |g(0)| ≤ B.",
	Build: family.Theorem(Statement{
		Binders: "∀n:num. ∀g:((num → real) → real). ∀B R:real.",
		Hypotheses: []string{
			"&0 ≤ R",
			"∀x:(num → real). vec⟨n⟩(x) ⇒ |g(x)| ≤ B",
			"∀x:(num → real). ∀i:num. vec⟨n⟩(x) ∧ i < n ∧ R < |x(i)| ⇒ g(x) = &0",
		},
		Conclusion: "|vec_integral⟨n⟩(g)| ≤ B * (&2 * R) ^ n",
	}, func(a *Argument, n *Expr[Nat]) {
		// g, B and R stay inside the property: the step reads the hypothesis
		// at the slices of g, and at the bound 0 as well as at B.
		a.Induct(n)
		a.Base(
			"over ℝ⁰ the integral is the value at the zero vector, a 0-vector, and (2R)⁰ is 1",
			func(b *Argument) {
				b.Fix("g")
				b.Fix("B")
				b.Fix("R")
				parts := b.Conjuncts(
					b.Assume(),
					"R is nonnegative",
					"|g| is at most B at the 0-vectors",
					"g is zero at the 0-vectors off the box")
				b.Show(
					"|g| is at most B at the zero vector",
					Simp(Fwd(VecIntegralDef)),
					ByArith(
						parts[1].At(b.TermAs[Fun[Nat, Real]]("vec_zero")),
						vec_space.VecZero.At(b.TermAs[Real]("&0"), b.TermAs[Nat]("0"))))
			})
		a.Step(
			"over ℝⁿ⁺¹ the integral integrates over t the slice integrals, bounded by the hypothesis at n",
			func(b *Argument, ih Fact) {
				b.Fix("g")
				B := b.FixAs[Real]("B")
				R := b.FixAs[Real]("R")
				parts := b.Conjuncts(
					b.Assume(),
					"R is nonnegative",
					"|g| is at most B at the (n + 1)-vectors",
					"g is zero at the (n + 1)-vectors off the box")
				nonneg, bound, box := parts[0], parts[1], parts[2]
				bounded := b.Have(
					"every slice is at most B in absolute value at the n-vectors",
					"∀t:real. ∀x:(num → real). vec⟨n⟩(x) ⇒ |g(«append»(x, t))| ≤ B",
					Derive(func(c *Argument) {
						t := c.FixAs[Real]("t")
						x := c.VecFixAs[Real, DimN]("x")
						isVec := c.Assume()
						c.Show(
							"«append»(x, t) is an (n + 1)-vector, and n + 1 is suc(n)",
							By(
								bound.At(c.TermAs[Fun[Nat, Real]]("«append»(x, t)")),
								euclidean_topology.AppendCoordinateVec.At(proof.Inhabit(x, isVec), t),
								nat_arith.Add1.At(n)))
					}))
				boxed := b.Have(
					"every slice is zero off the box ⟦−R, R⟧ⁿ",
					"∀t:real. ∀x:(num → real). ∀i:num. vec⟨n⟩(x) ∧ i < n ∧ R < |x(i)| ⇒ g(«append»(x, t)) = &0",
					Derive(func(c *Argument) {
						t := c.FixAs[Real]("t")
						x := c.VecFixAs[Real, DimN]("x")
						i := c.FixAs[Nat]("i")
						offBox := c.Conjuncts(
							c.Assume(),
							"x is an n-vector",
							"i lies below n",
							"x(i) lies beyond R")
						c.Show(
							"coordinate i of «append»(x, t) is x(i), so the (n + 1)-vector «append»(x, t) is off the box",
							ByArith(
								offBox[1],
								offBox[2],
								box.At(c.TermAs[Fun[Nat, Real]]("«append»(x, t)"), i),
								euclidean_topology.AppendCoordinateVec.At(proof.Inhabit(x, offBox[0]), t),
								nat_arith.Add1.At(n)))
					}))
				sliceBound := b.Have(
					"so, by the hypothesis at n, every slice integral is at most B·(2R)ⁿ in absolute value",
					"∀t:real. |«sliceIntegral»(g, t)| ≤ B * (&2 * R) ^ n",
					Derive(func(c *Argument) {
						t := c.FixAs[Real]("t")
						c.Show(
							"the slice at t satisfies the hypotheses at n with the bound B",
							By(
								ih.At(c.TermAs[Fun[Fun[Nat, Real], Real]]("λx:(num → real). g(«append»(x, t))"), B, R),
								nonneg,
								bounded.At(t),
								boxed.At(t)))
					}))
				sliceZero := b.Have(
					"and for t off ⟦−R, R⟧ the slice integral is 0",
					"∀t:real. t ∉ ⟦-R, R⟧ ⇒ «sliceIntegral»(g, t) = &0",
					Derive(func(c *Argument) {
						t := c.FixAs[Real]("t")
						outside := c.Assume()
						vanishing := c.Have(
							"the slice at t is at most 0 in absolute value at the n-vectors",
							"∀x:(num → real). vec⟨n⟩(x) ⇒ |g(«append»(x, t))| ≤ &0",
							Derive(func(d *Argument) {
								x := d.VecFixAs[Real, DimN]("x")
								isVec := d.Assume()
								d.Show(
									"coordinate n of «append»(x, t) is t, beyond R, so "+
										"the (n + 1)-vector «append»(x, t) is off the box",
									ByArith(
										outside,
										box.At(d.TermAs[Fun[Nat, Real]]("«append»(x, t)"), n),
										euclidean_topology.AppendCoordinateVec.At(proof.Inhabit(x, isVec), t),
										nat_arith.Add1.At(n)))
							}))
						c.Show(
							"the hypothesis at n with the bound 0 bounds its integral by 0",
							ByArith(
								ih.At(
									c.TermAs[Fun[Fun[Nat, Real], Real]]("λx:(num → real). g(«append»(x, t))"),
									c.TermAs[Real]("&0"),
									R),
								nonneg,
								vanishing,
								boxed.At(t)))
					}))
				line := b.Have(
					"on the line the slice integral, bounded by B·(2R)ⁿ "+
						"and zero off ⟦−R, R⟧, integrates to at most B·(2R)ⁿ·2R",
					"|lebesgue_integral(«sliceIntegral»(g))| ≤ B * (&2 * R) ^ n * (R - -R)",
					ByArith(
						nonneg,
						sliceBound,
						sliceZero,
						lebesgue_integral.LebesgueIntegralBound.At(
							b.TermAs[Fun[Real, Real]]("«sliceIntegral»(g)"),
							b.TermAs[Real]("-R"),
							R,
							b.TermAs[Real]("B * (&2 * R) ^ n"))))
				b.Show(
					"and B·(2R)ⁿ·2R is B·(2R)ⁿ⁺¹",
					Simp(Fwd(VecIntegralDef), Fwd(real_pow.PowExpSucClause)),
					ByArith(line))
			})
	}),
})}

// IntegralSliceContinuous — each slice of a continuous function with
// compact support on ℝⁿ⁺¹ is one on ℝⁿ, and the slice integral is
// continuous in the last coordinate and zero for it large. g decreases
// rapidly (CcRapid), so its slice integral is continuous
// (RapidSliceIntegral). Having compact support, g vanishes at every
// (n + 1)-vector with a coordinate beyond some R (CompactSupportBound), and
// «append»(x, t) keeps the coordinates of x below n and puts t at n: a
// slice is zero at the n-vectors off the box ⟦−R, R⟧ⁿ, which is compact,
// and for |t| > R at every n-vector, where its integral is 0.
var IntegralSliceContinuous = integralSliceContinuousThm{family.Add(registry.ProofEntry{
	Name: "IntegralSliceContinuous",
	Key:  "prop_4e5a07464dc577d",
	Build: family.Theorem(Statement{
		Binders: "∀n:num. ∀g:((num → real) → real).",
		Hypotheses: []string{
			"«Cc»(n + 1, g)",
		},
		Conclusion: "(∀t:real. «Cc»(n, λx:(num → real). g(«append»(x, t)))) ∧ " +
			"real_continuous_on(𝕌, λt:real. vec_integral⟨n⟩(λx:(num → real). g(«append»(x, t)))) ∧ " +
			"∃R:real. ∀t:real. R < |t| ⇒ vec_integral⟨n⟩(λx:(num → real). g(«append»(x, t))) = &0",
	}, func(a *Argument, n *Expr[Nat], g *Arrow[Fun[Nat, Real], Real], continuity, support Fact) {
		next := a.TermAs[Nat]("n + 1")
		R, beyond := a.UnpackAs[Real](
			GroupPremises(
				support,
				CompactSupportBound.At(next, a.TermAs[Set[Fun[Nat, Real]]]("{u:(num → real) | vec⟨n + 1⟩(u)}"), g)),
			"R")
		offBox := a.Have(
			"so every slice is zero at the n-vectors off the box "+
				"⟦−R, R⟧ⁿ, «append»(x, t) keeping the coordinates of x",
			Statement{
				Binders: "∀t:real. ∀x:(num → real).",
				Hypotheses: []string{
					"vec⟨n⟩(x)",
					"x ∉ {u:(num → real) | vec⟨n⟩(u) ∧ ∀i:num. i < n ⇒ -R ≤ u(i) ∧ u(i) ≤ R}",
				},
				Conclusion: "g(«append»(x, t)) = &0",
			},
			Derive(func(b *Argument) {
				t := b.FixAs[Real]("t")
				x := b.VecFixAs[Real, DimN]("x")
				given := b.Conjuncts(
					b.Assume(),
					"x is an n-vector",
					"x lies off the box")
				isVec, off := given[0], given[1]
				i, outside := b.ObtainAs[Nat](
					"some coordinate of x lies outside ⟦−R, R⟧",
					"∃i:num. i < n ∧ ¬(-R ≤ x(i) ∧ x(i) ≤ R)",
					By(isVec, off),
					Named("i"))
				b.Show(
					"«append»(x, t) is an (n + 1)-vector whose coordinate i is x(i)",
					ByArith(
						outside,
						beyond.At(b.TermAs[Fun[Nat, Real]]("«append»(x, t)"), i),
						euclidean_topology.AppendCoordinateVec.At(proof.Inhabit(x, isVec), t)))
			}))
		a.Do(SplitConjAll(
			Case(
				"each slice is continuous, and is zero off the box ⟦−R, R⟧ⁿ, which is compact",
				Derive(func(b *Argument) {
					t := b.FixAs[Real]("t")
					compactSupport := b.Have(
						"the slice at t has compact support, the box",
						"vec_compactly_supported_in⟨n⟩({u:(num → real) | vec⟨n⟩(u)}, λx:(num → real). g(«append»(x, t)))",
						Unfold(vec_smooth.CompactlySupportedInDef),
						Witness(b.TermAs[Set[Fun[Nat, Real]]](
							"{u:(num → real) | vec⟨n⟩(u) ∧ ∀i:num. i < n ⇒ -R ≤ u(i) ∧ u(i) ≤ R}")),
						BySets(offBox.At(t), euclidean_topology.BoxCompact.At(n, b.TermAs[Real]("-R"), R)))
					b.Show(
						"and it is continuous, a slice of the continuous g",
						By(compactSupport, continuity, SlicesContinuous.At(n, g)))
				})),
			Case(
				"the slice integral is continuous, g decreasing rapidly",
				By(continuity, support, CcRapid.At(next, g), RapidSliceIntegral.At(n, g))),
			Case(
				"for |t| > R the slice vanishes at every n-vector, and its integral is 0",
				Derive(func(b *Argument) {
					b.Take(R)
					t := b.FixAs[Real]("t")
					large := b.Assume()
					vanishing := b.Have(
						"the slice at t vanishes at every n-vector, «append»(x, t) having the coordinate t at n",
						"∀x:(num → real). vec⟨n⟩(x) ⇒ g(«append»(x, t)) = &0",
						Derive(func(c *Argument) {
							x := c.VecFixAs[Real, DimN]("x")
							isVec := c.Assume()
							c.Show(
								"the coordinate n of «append»(x, t) is t, beyond R",
								ByArith(
									large,
									beyond.At(c.TermAs[Fun[Nat, Real]]("«append»(x, t)"), n),
									euclidean_topology.AppendCoordinateVec.At(proof.Inhabit(x, isVec), t)))
						}))
					b.Show(
						"so its integral is 0",
						By(
							vanishing,
							IntegralZero.At(n, b.TermAs[Fun[Fun[Nat, Real], Real]]("λx:(num → real). g(«append»(x, t))"))))
				}))))
	}),
})}

// InnerIntegralContinuous — integrating a continuous function with compact
// support on ℝⁿ⁺ᵐ over its first n coordinates leaves one on ℝᵐ. g
// decreases rapidly (CcRapid), so the inner integral is continuous
// (RapidInnerIntegral). Having compact support, g vanishes at every
// (n + m)-vector with a coordinate beyond some R (CompactSupportBound). An
// m-vector y off the box ⟦−R, R⟧ᵐ has a coordinate y(i) beyond R, the
// coordinate n + i of «join»(x, y) for every x, an (n + m)-vector
// (JoinVec): there the integrand vanishes, and so does the inner integral.
// Its support lies in the box, which is compact.
var InnerIntegralContinuous = innerIntegralContinuousThm{family.Add(registry.ProofEntry{
	Name: "InnerIntegralContinuous",
	Key:  "prop_32e20e5eab5f6712",
	Reading: "At m = 0 the result is a function on ℝ⁰ = {0}, continuous with compact " +
		"support for any g. Values at sequences that are not m-vectors are not read.",
	Build: family.Theorem(Statement{
		Binders: "∀n m:num. ∀g:((num → real) → real).",
		Hypotheses: []string{
			"«Cc»(n + m, g)",
		},
		Conclusion: "«Cc»(m, λy:(num → real). vec_integral⟨n⟩(λx:(num → real). g(«join»(x, y))))",
	}, func(a *Argument, n, m *Expr[Nat], g *Arrow[Fun[Nat, Real], Real], continuity, support Fact) {
		total := a.TermAs[Nat]("n + m")
		R, beyond := a.UnpackAs[Real](
			GroupPremises(
				support,
				CompactSupportBound.At(
					total, a.TermAs[Set[Fun[Nat, Real]]]("{u:(num → real) | vec⟨n + m⟩(u)}"), g)),
			"R")
		offBox := a.Have(
			"so the inner integral is zero at the m-vectors off the box ⟦−R, R⟧ᵐ",
			Statement{
				Binders: "∀y:(num → real).",
				Hypotheses: []string{
					"vec⟨m⟩(y)",
					"y ∉ {u:(num → real) | vec⟨m⟩(u) ∧ ∀i:num. i < m ⇒ -R ≤ u(i) ∧ u(i) ≤ R}",
				},
				Conclusion: "vec_integral⟨n⟩(λx:(num → real). g(«join»(x, y))) = &0",
			},
			Derive(func(b *Argument) {
				y := b.VecFixAs[Real, DimM]("y")
				given := b.Conjuncts(
					b.Assume(),
					"y is an m-vector",
					"y lies off the box")
				isVec, off := given[0], given[1]
				_, outside := b.ObtainAs[Nat](
					"some coordinate of y lies outside ⟦−R, R⟧",
					"∃i:num. i < m ∧ ¬(-R ≤ y(i) ∧ y(i) ≤ R)",
					By(isVec, off),
					Named("i"))
				integrand := b.Have(
					"the integrand vanishes at every x, y(i) being the coordinate n + i of «join»(x, y)",
					"∀x:(num → real). g(«join»(x, y)) = &0",
					Derive(func(c *Argument) {
						x := c.FixAs[Fun[Nat, Real]]("x")
						c.Show(
							"«join»(x, y) is an (n + m)-vector whose coordinate n + i is y(i), beyond R",
							ByArith(
								outside,
								beyond.At(c.TermAs[Fun[Nat, Real]]("«join»(x, y)"), c.TermAs[Nat]("n + i")),
								JoinVec.At(n, x, proof.Inhabit(y, isVec))))
					}))
				b.Show(
					"so the inner integral is 0",
					By(
						integrand,
						IntegralZero.At(n, b.TermAs[Fun[Fun[Nat, Real], Real]]("λx:(num → real). g(«join»(x, y))"))))
			}))
		a.Do(SplitConj(
			Case(
				"the inner integral is continuous, g decreasing rapidly",
				By(continuity, support, CcRapid.At(total, g), RapidInnerIntegral.At(n, m, g))),
			Case(
				"it is zero off the box ⟦−R, R⟧ᵐ, which is compact",
				Unfold(vec_smooth.CompactlySupportedInDef),
				Witness(a.TermAs[Set[Fun[Nat, Real]]](
					"{u:(num → real) | vec⟨m⟩(u) ∧ ∀i:num. i < m ⇒ -R ≤ u(i) ∧ u(i) ≤ R}")),
				BySets(offBox, euclidean_topology.BoxCompact.At(m, a.TermAs[Real]("-R"), R)))))
	}),
})}
