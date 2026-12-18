// parameter_integral.go — integrals over ⟦0, 1⟧ of a function of a point
// and a parameter: a slice t ↦ G(«append»(y, t)) has its integral, the
// integrals are continuous where the integrand is, and their partial
// derivatives are the integrals of the integrand's, so they are as smooth
// as the integrand. Hadamard's lemma — a smooth function on a convex open
// set is its value at a point plus a combination of the coordinate
// increments with smooth coefficients, the coefficients at the point being
// the partial derivatives there — is stated here as a card, its proof open.
// Last, along the time line t ↦ «append»(x, t) a function of class 1 has
// the derivative ∂ₙ, and changes by the integral of ∂ₙ.

package vec_smooth

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/real/real_derivative"
	"github.com/euc-ai/xugo/library/proofs/real/real_integral"
	"github.com/euc-ai/xugo/library/proofs/real/real_ring"
	"github.com/euc-ai/xugo/library/proofs/vector/convex"
	"github.com/euc-ai/xugo/library/proofs/vector/euclidean"
	"github.com/euc-ai/xugo/library/proofs/vector/euclidean_topology"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_derivative"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_space"
	"github.com/euc-ai/xugo/library/registry"
	"github.com/euc-ai/xugo/prover/proof"
)

// SliceHasIntegral — where W holds every «append»(z, t) with z ∈ U and
// t ∈ ⟦0, 1⟧ and G is continuous at the points of W, the slice
// t ↦ G(«append»(y, t)) at a point y of the open set U has its integral over
// ⟦0, 1⟧: it is continuous there
// (euclidean_topology.AppendSliceContinuous).
var SliceHasIntegral = sliceHasIntegralThm{family.Add(registry.ProofEntry{
	Name: "SliceHasIntegral",
	Key:  "prop_41ca49904c012b4d",
	Build: family.Theorem(Statement{
		Binders: "∀n:num. ∀U W:set(num → real). ∀G:((num → real) → real). ∀y:(num → real).",
		Hypotheses: []string{
			"U ∈ euclidean_topology(n)",
			"∀z:(num → real). ∀t:real. z ∈ U ∧ &0 ≤ t ∧ t ≤ &1 ⇒ «append»(z, t) ∈ W",
			"∀z:(num → real). z ∈ W ⇒ continuous_map_at(euclidean_topology(n + 1), real_topology, G, z)",
			"y ∈ U",
		},
		Conclusion: "real_has_integral(λt:real. G(«append»(y, t)), " +
			"    &0, " +
			"    &1, " +
			"    real_integral(λt:real. G(«append»(y, t)), &0, &1))",
	},
		func(
			a *Argument,
			n *Expr[Nat],
			U, W *Expr[Set[Fun[Nat, Real]]],
			G *Arrow[Fun[Nat, Real], Real],
			y *Vec[Real, DimN],
			openU, slicesInW, continuousG, inU Fact,
		) {
			zero := a.TermAs[Real]("&0")
			one := a.TermAs[Real]("&1")
			yVec := a.Have(
				"y is an n-vector, as every point of the open set U",
				"vec⟨n⟩(y)",
				BySets(openU, inU, euclidean_topology.OpenSubsetSpace.At(n, U)))
			a.Show(
				"the slice is continuous on ⟦0, 1⟧, W holding it and G being continuous on W",
				By(
					slicesInW,
					continuousG,
					inU,
					euclidean_topology.AppendSliceContinuous.At(W, G, proof.Inhabit(y, yVec), zero, one),
					real_integral.ContinuousHasIntegral.At(
						a.TermAs[Fun[Real, Real]]("λt:real. G(«append»(y, t))"), zero, one)))
		}),
})}

// PartialDerivativeUnderIntegral — differentiation under the integral
// sign along a coordinate, for an integrand of class C¹: about x a closed
// ball of radius ρ lies in U, and a compact set T inside W holds the
// cylinder over it (euclidean_topology.CompactCylinderAbout), so ∂ⱼH is
// uniformly continuous on T. For each t the mean value inequality along
// e_j through «append»(x, t) bounds H(«append»(x + s·e_j, t)) −
// H(«append»(x, t)) − s·∂ⱼH(«append»(x, t)) by ε/2·|s| once
// |s| < min(δ, ρ), and integrating over ⟦0, 1⟧ bounds the increment of the
// integral the same way.
var PartialDerivativeUnderIntegral = partialDerivativeUnderIntegralThm{family.Add(registry.ProofEntry{
	Name: "PartialDerivativeUnderIntegral",
	Key:  "prop_6ce3bfbbc201f0b9",
	Reading: "W holds every point «append»(y, t) with y ∈ U and t ∈ ⟦0, 1⟧, the parameter t sitting " +
		"at coordinate n; j < n differentiates along a coordinate of the point, not of the parameter.",
	Build: family.Theorem(Statement{
		Binders: "∀n:num. ∀U W:set(num → real). ∀H:((num → real) → real). ∀j:num. ∀x:(num → real).",
		Hypotheses: []string{
			"U ∈ euclidean_topology(n)",
			"∀y:(num → real). ∀t:real. y ∈ U ∧ &0 ≤ t ∧ t ≤ &1 ⇒ «append»(y, t) ∈ W",
			"vec_continuously_differentiable_on⟨n + 1⟩(W, 1, H)",
			"j < n",
			"x ∈ U",
		},
		Conclusion: "partial_derivative_at( " +
			"    λy:(num → real). real_integral(λt:real. H(«append»(y, t)), &0, &1), " +
			"    j, " +
			"    x, " +
			"    real_integral(λt:real. partial_derivative(H, j, «append»(x, t)), &0, &1))",
		Abbrev: Abbrev{
			{Name: "F", Text: "λy:(num → real). real_integral(λt:real. H(«append»(y, t)), &0, &1)"},
			{Name: "D", Text: "real_integral(λt:real. partial_derivative(H, j, «append»(x, t)), &0, &1)"},
		},
	},
		func(
			a *Argument,
			n *Expr[Nat],
			U, W *Expr[Set[Fun[Nat, Real]]],
			H *Arrow[Fun[Nat, Real], Real],
			j *Expr[Nat],
			x *Vec[Real, DimN],
			openU, slicesInW, classOne, below, inU Fact,
		) {
			type point = Fun[Nat, Real]
			zero := a.TermAs[Real]("&0")
			one := a.TermAs[Real]("&1")
			next := a.TermAs[Nat]("n + 1")
			partial := a.TermAs[Fun[point, Real]]("partial_derivative(H, j)")
			direction := a.VecAs[Real, DimN]("basis_vector(j)")
			xVec := a.Have(
				"x is an n-vector, as every point of the open set U",
				"vec⟨n⟩(x)",
				BySets(openU, inU, euclidean_topology.OpenSubsetSpace.At(n, U)))
			xM := proof.Inhabit(x, xVec)
			_, T, cylinder := a.Unpack2As[Real, Set[point]](
				GroupPremises(openU, slicesInW, inU, At(euclidean_topology.CompactCylinderAbout, n, U, W, x)),
				"ρ",
				"T")
			about := a.Conjuncts(
				cylinder,
				"about x the radius ρ is positive",
				"the closed ball of radius ρ lies in U",
				"T holds the cylinder over that ball",
				"T is compact",
				"and T lies in W")

			// The coordinate line through «append»(x, t) along e_j: e_j vanishes
			// at n, so moving x along it and appending t commute, and for |σ| ≤ ρ
			// the line stays in T.
			eVec := a.Have(
				"e_j is an n-vector, j being below n",
				"vec⟨n⟩(basis_vector(j))",
				By(below, vec_space.VecBasisVector.At(zero, one, n, j)))
			longer := a.Have(
				"j is below n + 1 as well",
				"j < n + 1",
				ByArith(below))
			lineX := a.Conjuncts(
				euclidean.LineThroughPoint.At(xM, proof.Inhabit(direction, eVec)),
				"the line through x along e_j starts at x",
				"and its point at σ is an n-vector at distance |σ|·‖e_j‖ from x")
			shifted := a.Have(
				"moving x along e_j and appending t commute, e_j vanishing at n",
				"∀σ t:real. «append»(x + σ • basis_vector(j), t) = «append»(x, t) + σ • basis_vector(j)",
				Derive(func(b *Argument) {
					b.FixAs[Real]("σ")
					b.FixAs[Real]("t")
					b.Do(Funext(), Unfold(vec_space.VecAddDef), Unfold(vec_space.VecScalarMulDef))
					i := b.FixAs[Nat]("i")
					b.Cases(b.Term("i = n"))
					b.When(
						"at n both sides are t, e_j being 0 there",
						func(c *Argument, atN Fact) {
							c.Show(
								"e_j(n) = 0, j being below n",
								ByArith(below, atN, vec_space.BasisVectorDef.At(zero, one, j, i)))
						})
					b.Otherwise(
						"off n both sides are x(i) + σ·e_j(i)",
						func(c *Argument, offN Fact) {
							c.Show(
								"both sides agree",
								ByArith(offN))
						})
				}))
			onCylinder := a.Have(
				"for |σ| ≤ ρ and t ∈ ⟦0, 1⟧ the point «append»(x, t) + σ·e_j lies in T",
				"∀σ t:real. |σ| ≤ ρ ∧ &0 ≤ t ∧ t ≤ &1 ⇒ «append»(x, t) + σ • basis_vector(j) ∈ T",
				Derive(func(b *Argument) {
					σ := b.FixAs[Real]("σ")
					t := b.FixAs[Real]("t")
					bounds := b.Assume()
					moved := b.TermAs[point]("x + σ • basis_vector(j)")
					near := b.Have(
						"x + σ·e_j is an n-vector at distance |σ| ≤ ρ from x",
						"vec⟨n⟩(x + σ • basis_vector(j)) ∧ ‖x + σ • basis_vector(j) - x‖_n ≤ ρ",
						ByArith(lineX[1].At(σ), below, bounds, euclidean.NormBasisVector.At(n, j)))
					b.Show(
						"so T holds «append»(x + σ·e_j, t), which is «append»(x, t) + σ·e_j",
						By(shifted.At(σ, t), about[2].At(moved, t), near, bounds))
				}))
			eVecNext := a.Have(
				"so e_j is an (n + 1)-vector",
				"vec⟨n + 1⟩(basis_vector(j))",
				By(longer, vec_space.VecBasisVector.At(zero, one, next, j)))
			directionNext := a.VecAt[Real](next, "basis_vector(j)")
			lineAt := a.Have(
				"through each «append»(x, t) the line along e_j starts there and is at distance |σ| at σ",
				"∀t σ:real. "+
					"    «append»(x, t) + &0 • basis_vector(j) = «append»(x, t) ∧ "+
					"    ‖«append»(x, t) + σ • basis_vector(j) - «append»(x, t)‖_(n + 1) = |σ|",
				Derive(func(b *Argument) {
					t := b.FixAs[Real]("t")
					σ := b.FixAs[Real]("σ")
					appended := b.VecAt[Real](next, "«append»(x, t)")
					appendedVec := b.Have(
						"«append»(x, t) is an (n + 1)-vector",
						"vec⟨n + 1⟩(«append»(x, t))",
						By(euclidean_topology.AppendCoordinateVec.At(xM, t)))
					line := b.Conjuncts(
						euclidean.LineThroughPoint.At(
							proof.Inhabit(appended, appendedVec), proof.Inhabit(directionNext, eVecNext)),
						"the line through «append»(x, t) along e_j starts there",
						"and its point at σ is at distance |σ|·‖e_j‖")
					b.Show(
						"e_j is a unit vector of ℝⁿ⁺¹",
						ByArith(line[0], line[1].At(σ), longer, euclidean.NormBasisVector.At(next, j)))
				}))

			// The integrands: ∂ⱼH is H's partial derivative on W and continuous
			// there; H is continuous there too, so the slices t ↦ H(«append»(y, t))
			// for y ∈ U and t ↦ ∂ⱼH(«append»(x, t)) have their integrals.
			continuousH := a.Simplified(
				a.Have(
					"H is of class C⁰ on W, a fortiori",
					"vec_continuously_differentiable_on⟨n + 1⟩(W, 0, H)",
					By(
						classOne,
						ContinuouslyDifferentiableMono.At(next, W, a.TermAs[Nat]("0"), a.TermAs[Nat]("1"), H))),
				Fwd(ContinuouslyDifferentiableOnDef))
			upOne := a.Have(
				"class 1 is class 0 + 1",
				"vec_continuously_differentiable_on⟨n + 1⟩(W, suc(0), H)",
				By(classOne))
			partials := a.Conjuncts(
				a.Simplified(
					GroupPremises(
						upOne, longer, ContinuouslyDifferentiablePartial.At(next, W, a.TermAs[Nat]("0"), H, j)),
					Fwd(ContinuouslyDifferentiableOnDef)),
				"∂ⱼH is continuous at every point of W",
				"and is H's partial derivative along j there")
			integrable := a.Have(
				"for y ∈ U the slice t ↦ H(«append»(y, t)) has its integral «F»(y)",
				"∀y:(num → real). y ∈ U ⇒ real_has_integral(λt:real. H(«append»(y, t)), &0, &1, «F»(y))",
				Derive(func(b *Argument) {
					y := b.FixAs[point]("y")
					yInU := b.Assume()
					b.Show(
						"H being continuous on W, which holds the slice over ⟦0, 1⟧",
						By(openU, slicesInW, continuousH, yInU, At(SliceHasIntegral, n, U, W, H, y)))
				}))
			integrableD := a.Have(
				"and t ↦ ∂ⱼH(«append»(x, t)) has its integral «D», ∂ⱼH being continuous on W",
				"real_has_integral(λt:real. partial_derivative(H, j, «append»(x, t)), &0, &1, «D»)",
				By(openU, slicesInW, partials[0], inU, At(SliceHasIntegral, n, U, W, partial, x)))

			// The increment estimate. Given ε, uniform continuity of ∂ⱼH on T
			// gives δ; for 0 < |s| < min(δ, ρ) the mean value inequality bounds
			// each slice's increment, and integrating bounds the increment of «F».
			increment := a.Have(
				"given ε, every small enough step s moves «F» from x along e_j by «D»·s up to ε·|s|",
				Statement{
					Binders: "∀ε:real.",
					Hypotheses: []string{
						"&0 < ε",
					},
					Conclusion: "∃δ:real. " +
						"    &0 < δ ∧ " +
						"    ∀s:real. &0 < |s| ∧ |s| < δ ⇒ |«F»(x + s • basis_vector(j)) - «F»(x) - «D» * s| < ε * |s|",
				},
				Derive(func(b *Argument) {
					b.FixAs[Real]("ε")
					positive := b.Assume()
					_, uniform := b.ObtainAs[Real](
						"∂ⱼH is continuous at the points of the compact T, so uniformly continuous there",
						"∃δ:real. "+
							"    &0 < δ ∧ "+
							"    ∀y z:(num → real). "+
							"        y ∈ T ∧ z ∈ T ∧ ‖y - z‖_(n + 1) < δ ⇒ "+
							"        |partial_derivative(H, j, y) - partial_derivative(H, j, z)| < ε / &2",
						ByArith(
							about[4],
							partials[0],
							about[3],
							positive,
							euclidean_topology.CompactUniformlyContinuous.At(next, T, partial, b.TermAs[Real]("ε / &2"))),
						Named("δ"))
					within := b.Conjuncts(
						uniform,
						"δ is positive",
						"and within δ on T, ∂ⱼH varies by less than ε/2")
					onLine := b.Have(
						"within min(δ, ρ) of each «append»(x, t) along e_j the "+
							"line stays in T ⊆ W, where ∂ⱼH is H's partial derivative",
						Statement{
							Binders: "∀t:real.",
							Hypotheses: []string{
								"&0 ≤ t",
								"t ≤ &1",
							},
							Conclusion: "∀σ:real. " +
								"    |σ| < min(δ, ρ) ⇒ " +
								"    partial_derivative_at(H, " +
								"        j, " +
								"        «append»(x, t) + σ • basis_vector(j), " +
								"        partial_derivative(H, j, «append»(x, t) + σ • basis_vector(j)))",
						},
						Derive(func(c *Argument) {
							t := c.FixAs[Real]("t")
							inside := c.Assume()
							σ := c.FixAs[Real]("σ")
							near := c.Assume()
							z := c.TermAs[point]("«append»(x, t) + σ • basis_vector(j)")
							c.Show(
								"the point lies in T, |σ| being at most ρ",
								ByArith(about[4].At(z), partials[1].At(z), onCylinder.At(σ, t), near, inside))
						}))
					slopes := b.Have(
						"and ∂ⱼH there lies within ε/2 of ∂ⱼH(«append»(x, t)), both points in T at distance |σ| < δ",
						Statement{
							Binders: "∀t:real.",
							Hypotheses: []string{
								"&0 ≤ t",
								"t ≤ &1",
							},
							Conclusion: "∀σ:real. " +
								"    |σ| < min(δ, ρ) ⇒ " +
								"    |partial_derivative(H, j, «append»(x, t) + σ • basis_vector(j)) - " +
								"        partial_derivative(H, j, «append»(x, t))| ≤ " +
								"    ε / &2",
						},
						Derive(func(c *Argument) {
							t := c.FixAs[Real]("t")
							inside := c.Assume()
							σ := c.FixAs[Real]("σ")
							near := c.Assume()
							z := c.TermAs[point]("«append»(x, t) + σ • basis_vector(j)")
							c.Show(
								"uniform continuity on T at the two points",
								ByArith(
									within[1].At(z, c.TermAs[point]("«append»(x, t)")),
									onCylinder.At(σ, t),
									onCylinder.At(zero, t),
									lineAt.At(t, σ),
									about[0],
									near,
									inside))
						}))
					step := b.TermAs[Real]("min(δ, ρ)")
					b.Take(step)
					b.Show(
						"min(δ, ρ) serves",
						SplitConj(
							Case(
								"it is positive",
								ByArith(within[0], about[0])),
							Case(
								"and every step s with 0 < |s| < min(δ, ρ) moves «F» by «D»·s up to ε·|s|",
								Derive(func(c *Argument) {
									s := c.FixAs[Real]("s")
									stepped := c.Assume()
									pointwise := c.Have(
										"for each t ∈ ⟦0, 1⟧ the mean value inequality along "+
											"e_j through «append»(x, t) bounds the slice's increment",
										Statement{
											Binders: "∀t:real.",
											Hypotheses: []string{
												"&0 ≤ t",
												"t ≤ &1",
											},
											Conclusion: "|H(«append»(x + s • basis_vector(j), t)) - " +
												"    H(«append»(x, t)) - " +
												"    s * partial_derivative(H, j, «append»(x, t))| ≤ " +
												"ε / &2 * |s|",
										},
										Derive(func(d *Argument) {
											t := d.FixAs[Real]("t")
											inside := d.Assume()
											d.Show(
												"along e_j from «append»(x, t), «append»(x, t) + s·e_j being «append»(x + s·e_j, t)",
												ByArith(
													shifted.At(s, t),
													onLine.At(t),
													slopes.At(t),
													inside,
													stepped,
													vec_derivative.PartialMeanValueNearSlope.At(
														H,
														j,
														d.TermAs[point]("«append»(x, t)"),
														d.TermAs[Fun[Real, Real]](
															"λσ:real. partial_derivative(H, j, «append»(x, t) + σ • basis_vector(j))"),
														d.TermAs[Real]("partial_derivative(H, j, «append»(x, t))"),
														step,
														d.TermAs[Real]("ε / &2"),
														s)))
										}))
									movedPoint := c.VecAs[Real, DimN]("x + s • basis_vector(j)")
									moved := c.Have(
										"x + s·e_j lies in U, within |s| ≤ ρ of x",
										"x + s • basis_vector(j) ∈ U",
										ByArith(
											about[1].At(movedPoint),
											lineX[1].At(s),
											below,
											stepped,
											euclidean.NormBasisVector.At(n, j)))
									combined := c.Have(
										"the slices' combination has the combination of their integrals",
										"real_has_integral(λt:real. "+
											"        H(«append»(x + s • basis_vector(j), t)) - "+
											"        H(«append»(x, t)) - "+
											"        s * partial_derivative(H, j, «append»(x, t)), "+
											"    &0, "+
											"    &1, "+
											"    «F»(x + s • basis_vector(j)) - «F»(x) - s * «D»)",
										By(
											integrable.At(movedPoint),
											integrable.At(x),
											inU,
											moved,
											integrableD,
											real_integral.HasIntegralSub.At(
												c.TermAs[Fun[Real, Real]]("λt:real. H(«append»(x + s • basis_vector(j), t))"),
												c.TermAs[Fun[Real, Real]]("λt:real. H(«append»(x, t))"),
												zero,
												one,
												c.TermAs[Real]("«F»(x + s • basis_vector(j))"),
												c.TermAs[Real]("«F»(x)")),
											real_integral.HasIntegralScale.At(
												c.TermAs[Fun[Real, Real]]("λt:real. partial_derivative(H, j, «append»(x, t))"),
												zero,
												one,
												c.TermAs[Real]("«D»"),
												s),
											real_integral.HasIntegralSub))
									estimate := c.Have(
										"so the integral of the bounded combination is at most ε/2·|s|",
										"|«F»(x + s • basis_vector(j)) - «F»(x) - s * «D»| ≤ ε / &2 * |s|",
										ByArith(
											pointwise,
											combined,
											real_integral.HasIntegralBound.At(
												c.TermAs[Fun[Real, Real]](
													"λt:real. "+
														"    H(«append»(x + s • basis_vector(j), t)) - "+
														"    H(«append»(x, t)) - "+
														"    s * partial_derivative(H, j, «append»(x, t))"),
												zero,
												one,
												c.TermAs[Real]("«F»(x + s • basis_vector(j)) - «F»(x) - s * «D»"),
												c.TermAs[Real]("ε / &2 * |s|"))))
									c.Show(
										"which is below ε·|s|, s being nonzero",
										ByArith(estimate, positive, stepped))
								}))))
				}))
			a.Show(
				"which is the derivative of s ↦ «F»(x + s·e_j) at 0, the partial derivative of «F» along j",
				Simp(
					Fwd(vec_derivative.PartialDerivativeAtDef),
					Fwd(real_derivative.DerivativeIncrement),
					Fwd(real_ring.SubRightZero)),
				lineX[0].Rw(),
				By(increment))
		}),
})}

// ParameterIntegralContinuous — the integral over ⟦0, 1⟧ of a function
// continuous on W is continuous on U, W holding every «append»(y, t) with
// y ∈ U and t ∈ ⟦0, 1⟧. About a point x of U a closed ball of radius ρ lies
// in U, and a compact set T inside W holds the cylinder over it
// (euclidean_topology.CompactCylinderAbout), so H is uniformly continuous
// on T; appending t to y and to x keeps them ‖y − x‖ apart
// (euclidean_topology.AppendDistance), so once y is close to x the slices
// differ by at most ε/2 at every t, and integrating over ⟦0, 1⟧ bounds the
// difference of the integrals.
var ParameterIntegralContinuous = parameterIntegralContinuousThm{family.Add(registry.ProofEntry{
	Name: "ParameterIntegralContinuous",
	Key:  "prop_4513d70b135e1a79",
	Build: family.Theorem(Statement{
		Binders: "∀n:num. ∀U W:set(num → real). ∀H:((num → real) → real).",
		Hypotheses: []string{
			"U ∈ euclidean_topology(n)",
			"∀y:(num → real). ∀t:real. y ∈ U ∧ &0 ≤ t ∧ t ≤ &1 ⇒ «append»(y, t) ∈ W",
			"vec_continuously_differentiable_on⟨n + 1⟩(W, 0, H)",
		},
		Conclusion: "vec_continuously_differentiable_on⟨n⟩(U, " +
			"    0, " +
			"    λy:(num → real). real_integral(λt:real. H(«append»(y, t)), &0, &1))",
		Abbrev: Abbrev{
			{Name: "F", Text: "λy:(num → real). real_integral(λt:real. H(«append»(y, t)), &0, &1)"},
		},
	},
		func(
			a *Argument,
			n *Expr[Nat],
			U, W *Expr[Set[Fun[Nat, Real]]],
			H *Arrow[Fun[Nat, Real], Real],
			openU, slicesInW, classZero Fact,
		) {
			type point = Fun[Nat, Real]
			zero := a.TermAs[Real]("&0")
			one := a.TermAs[Real]("&1")
			next := a.TermAs[Nat]("n + 1")
			continuousH := a.Simplified(classZero, Fwd(ContinuouslyDifferentiableOnDef))
			a.Do(Simp(Fwd(ContinuouslyDifferentiableOnDef)))
			x := a.VecFixAs[Real, DimN]("x")
			inU := a.Assume()
			xVec := a.Have(
				"x is an n-vector, as every point of the open set U",
				"vec⟨n⟩(x)",
				BySets(openU, inU, euclidean_topology.OpenSubsetSpace.At(n, U)))
			_, T, cylinder := a.Unpack2As[Real, Set[point]](
				GroupPremises(openU, slicesInW, inU, At(euclidean_topology.CompactCylinderAbout, n, U, W, x)),
				"ρ",
				"T")
			about := a.Conjuncts(
				cylinder,
				"about x the radius ρ is positive",
				"the closed ball of radius ρ lies in U",
				"T holds the cylinder over that ball",
				"T is compact",
				"and T lies in W")
			centre := a.Have(
				"x is the centre of the closed ball",
				"vec⟨n⟩(x) ∧ ‖x - x‖_n ≤ ρ",
				ByArith(xVec, about[0], euclidean.NormSubRefl.At(n, x)))
			integrable := a.Have(
				"for y ∈ U the slice t ↦ H(«append»(y, t)) has its integral «F»(y)",
				"∀y:(num → real). y ∈ U ⇒ real_has_integral(λt:real. H(«append»(y, t)), &0, &1, «F»(y))",
				Derive(func(b *Argument) {
					y := b.FixAs[point]("y")
					yInU := b.Assume()
					b.Show(
						"H being continuous on W, which holds the slice over ⟦0, 1⟧",
						By(openU, slicesInW, continuousH, yInU, At(SliceHasIntegral, n, U, W, H, y)))
				}))

			closeness := a.Have(
				"given ε, H's uniform continuity on T gives a δ for «F» at x",
				Statement{
					Binders: "∀ε:real.",
					Hypotheses: []string{
						"&0 < ε",
					},
					Conclusion: "∃δ:real. &0 < δ ∧ ∀y:(num → real). vec⟨n⟩(y) ∧ ‖y - x‖_n < δ ⇒ |«F»(y) - «F»(x)| < ε",
				},
				Derive(func(b *Argument) {
					b.FixAs[Real]("ε")
					positive := b.Assume()
					_, uniform := b.ObtainAs[Real](
						"H is continuous at the points of the compact T, so uniformly continuous there",
						"∃δ:real. &0 < δ ∧ ∀y z:(num → real). y ∈ T ∧ z ∈ T ∧ ‖y - z‖_(n + 1) < δ ⇒ |H(y) - H(z)| < ε / &2",
						ByArith(
							about[4],
							continuousH,
							about[3],
							positive,
							euclidean_topology.CompactUniformlyContinuous.At(next, T, H, b.TermAs[Real]("ε / &2"))),
						Named("δ"))
					within := b.Conjuncts(
						uniform,
						"δ is positive",
						"and within δ on T, H varies by less than ε/2")
					b.Take(b.TermAs[Real]("min(δ, ρ)"))
					b.Show(
						"min(δ, ρ) serves",
						SplitConj(
							Case(
								"it is positive",
								ByArith(within[0], about[0])),
							Case(
								"and every n-vector y that close to x has «F»(y) within ε of «F»(x)",
								Derive(func(c *Argument) {
									y := c.VecFixAs[Real, DimN]("y")
									near := c.Assume()
									inBall := c.Have(
										"y lies in the closed ball",
										"vec⟨n⟩(y) ∧ ‖y - x‖_n ≤ ρ",
										ByArith(near))
									pointwise := c.Have(
										"at every t the slices at y and at x differ by at "+
											"most ε/2, the appended points lying in T within δ",
										"∀t:real. &0 ≤ t ∧ t ≤ &1 ⇒ |H(«append»(y, t)) - H(«append»(x, t))| ≤ ε / &2",
										Derive(func(d *Argument) {
											t := d.FixAs[Real]("t")
											inside := d.Assume()
											d.Show(
												"uniform continuity on T at the two points",
												ByArith(
													within[1].At(
														d.TermAs[point]("«append»(y, t)"), d.TermAs[point]("«append»(x, t)")),
													At(euclidean_topology.AppendDistance, n, x, y, t),
													about[2].At(y, t),
													about[2].At(x, t),
													centre,
													inBall,
													inside,
													near))
										}))
									difference := c.Have(
										"the difference of the slices has the difference of the integrals, y lying in U",
										"real_has_integral(λt:real. H(«append»(y, t)) - H(«append»(x, t)), &0, &1, «F»(y) - «F»(x))",
										By(
											about[1].At(y),
											inBall,
											integrable.At(y),
											integrable.At(x),
											inU,
											real_integral.HasIntegralSub.At(
												c.TermAs[Fun[Real, Real]]("λt:real. H(«append»(y, t))"),
												c.TermAs[Fun[Real, Real]]("λt:real. H(«append»(x, t))"),
												zero,
												one,
												c.TermAs[Real]("«F»(y)"),
												c.TermAs[Real]("«F»(x)"))))
									estimate := c.Have(
										"so the integral of the difference is at most ε/2",
										"|«F»(y) - «F»(x)| ≤ ε / &2",
										ByArith(
											pointwise,
											difference,
											real_integral.HasIntegralBound.At(
												c.TermAs[Fun[Real, Real]]("λt:real. H(«append»(y, t)) - H(«append»(x, t))"),
												zero,
												one,
												c.TermAs[Real]("«F»(y) - «F»(x)"),
												c.TermAs[Real]("ε / &2"))))
									c.Show(
										"which is below ε",
										ByArith(estimate, positive))
								}))))
				}))
			a.Show(
				"which is the continuity of «F» at x",
				By(
					closeness,
					euclidean_topology.ContinuousAtEpsilonDelta.At(
						a.TermAs[Fun[point, Real]]("«F»"), proof.Inhabit(x, xVec))))
		}),
})}

// SmoothParameterIntegral — the integral over ⟦0, 1⟧ of a smooth function
// of a point and a parameter is smooth in the point: for every k, by
// induction on k with the integrand general, the integral of a function
// smooth on W is of class k on U. Class 0 is ParameterIntegralContinuous;
// at class k + 1 the partial derivative of the integral along j < n is the
// integral of ∂ⱼG (PartialDerivativeUnderIntegral), ∂ⱼG is smooth on W
// (SmoothPartial), so that integral is of class k by the induction
// hypothesis, and ContinuouslyDifferentiableFromPartials concludes.
var SmoothParameterIntegral = smoothParameterIntegralThm{family.Add(registry.ProofEntry{
	Name: "SmoothParameterIntegral",
	Key:  "prop_6d3684cee33812f1",
	Build: family.Theorem(Statement{
		Binders: "∀n:num. ∀U W:set(num → real). ∀H:((num → real) → real).",
		Hypotheses: []string{
			"U ∈ euclidean_topology(n)",
			"∀y:(num → real). ∀t:real. y ∈ U ∧ &0 ≤ t ∧ t ≤ &1 ⇒ «append»(y, t) ∈ W",
			"vec_smooth_on⟨n + 1⟩(W, H)",
		},
		Conclusion: "vec_smooth_on⟨n⟩(U, " +
			"    λy:(num → real). real_integral(λt:real. H(«append»(y, t)), &0, &1))",
		Abbrev: Abbrev{
			{
				Name: "integral",
				Text: "λG:((num → real) → real). λy:(num → real). " +
					"    real_integral(λt:real. G(«append»(y, t)), &0, &1)",
			},
		},
	},
		func(
			a *Argument,
			n *Expr[Nat],
			U, W *Expr[Set[Fun[Nat, Real]]],
			H *Arrow[Fun[Nat, Real], Real],
			openU, slicesInW, smoothH Fact,
		) {
			type point = Fun[Nat, Real]
			next := a.TermAs[Nat]("n + 1")
			classZero := a.Have(
				"the integral of every function smooth on W is continuous on U",
				Statement{
					Binders: "∀G:((num → real) → real).",
					Hypotheses: []string{
						"vec_smooth_on⟨n + 1⟩(W, G)",
					},
					Conclusion: "vec_continuously_differentiable_on⟨n⟩(U, 0, «integral»(G))",
				},
				Derive(func(b *Argument) {
					G := b.FixAs[Fun[point, Real]]("G")
					smooth := b.Assume()
					b.Show(
						"G is of class 0 on W, so its integral is continuous on U",
						By(
							slicesInW,
							openU,
							smooth,
							SmoothOnDef.At(next, W, G),
							ParameterIntegralContinuous.At(n, U, W, G)))
				}))
			classes := a.Have(
				"for every k, the integral of every function smooth on W is of class k on U",
				Statement{
					Binders: "∀k:num. ∀G:((num → real) → real).",
					Hypotheses: []string{
						"vec_smooth_on⟨n + 1⟩(W, G)",
					},
					Conclusion: "vec_continuously_differentiable_on⟨n⟩(U, k, «integral»(G))",
				},
				Derive(func(b *Argument) {
					b.Induct("k")
					b.Base(
						"class 0 is continuity on U",
						By(classZero))
					b.Step(
						"at class k + 1 the partial derivatives are integrals of class k",
						func(c *Argument, classK Fact) {
							G := c.FixAs[Fun[point, Real]]("G")
							smooth := c.Assume()
							continuity := c.Simplified(
								GroupPremises(smooth, classZero.At(G)),
								Fwd(ContinuouslyDifferentiableOnDef))
							partials := c.Have(
								"at each x ∈ U its partial derivative along j < n is the integral of ∂ⱼG",
								"∀j:num. "+
									"    j < n ⇒ "+
									"    ∀x:(num → real). "+
									"        x ∈ U ⇒ "+
									"        partial_derivative_at(«integral»(G), j, x, «integral»(partial_derivative(G, j))(x))",
								Derive(func(d *Argument) {
									j := d.FixAs[Nat]("j")
									below := d.Assume()
									x := d.FixAs[point]("x")
									inU := d.Assume()
									d.Show(
										"G is of class 1 on W, and PartialDerivativeUnderIntegral differentiates under the integral",
										By(
											slicesInW,
											below,
											openU,
											inU,
											smooth,
											SmoothOnDef.At(next, W, G),
											PartialDerivativeUnderIntegral.At(n, U, W, G, j, x)))
								}))
							derivatives := c.Have(
								"each of those integrals is of class k, ∂ⱼG being smooth on W",
								"∀j:num. j < n ⇒ vec_continuously_differentiable_on⟨n⟩(U, k, «integral»(partial_derivative(G, j)))",
								Derive(func(d *Argument) {
									j := d.FixAs[Nat]("j")
									below := d.Assume()
									d.Show(
										"the induction hypothesis at ∂ⱼG",
										ByArith(
											classK.At(d.TermAs[Fun[point, Real]]("partial_derivative(G, j)")),
											below,
											smooth,
											SmoothPartial.At(next, W, G, j)))
								}))
							c.Show(
								"so «integral»(G) is of class k + 1 on U",
								By(
									continuity,
									partials,
									derivatives,
									openU,
									ContinuouslyDifferentiableFromPartials.At(
										n,
										U,
										c.TermAs[Nat]("k"),
										c.TermAs[Fun[point, Real]]("«integral»(G)"),
										c.TermAs[Fun2[Nat, point, Real]]("λj:num. «integral»(partial_derivative(G, j))"))))
						})
				}))
			a.Show(
				"smoothness on U is every class",
				By(classes, smoothH, SmoothOnDef))
		}),
})}

// Hadamard — Hadamard's lemma: on a convex open set a smooth function is
// g(a) + Σⱼ (xⱼ − aⱼ)·hⱼ(x) with each hⱼ smooth and hⱼ(a) = ∂ⱼg(a).
var Hadamard = hadamardThm{family.Add(registry.ProofEntry{
	Name: "Hadamard",
	Key:  "prop_d800ac3be30e5f3",
	Reading: "Convexity is what puts the segment from a to x inside U; a star-shaped " +
		"U about a would do as well, and this is the form the corpus has a constant for.",
	Deps: []registry.EntryLike{
		SmoothParameterIntegral,
		PartialDerivativeChain,
		real_integral.NewtonLeibnizContinuous,
		convex.ConvexDef,
		SmoothPartial,
		SmoothCompose,
		SmoothConst,
		SmoothCoordinate,
		SmoothAdd,
		SmoothSub,
		SmoothMul,
	},
	Build: family.Card(Statement{
		Binders: "∀n:num. ∀U:set(num → real). ∀g:((num → real) → real). ∀a:(num → real).",
		Hypotheses: []string{
			"U ∈ euclidean_topology(n)",
			"convex(U)",
			"a ∈ U",
			"vec_smooth_on⟨n⟩(U, g)",
		},
		Conclusion: "∃h:(num → (num → real) → real). " +
			"    (∀j:num. j < n ⇒ vec_smooth_on⟨n⟩(U, h(j)) ∧ h(j)(a) = partial_derivative(g, j, a)) ∧ " +
			"    ∀x:(num → real). x ∈ U ⇒ g(x) = g(a) + Σ_{j<n} (x(j) - a(j)) * h(j)(x)",
	},
		"h(j)(x) = ∫₀¹ ∂ⱼg(a + t·(x − a)) dt. The map M(w) = λi. COND(i < n, a(i) + w(n)·(w(i) − a(i)), "+
			"&0) of ℝⁿ⁺¹ into ℝⁿ, M(«append»(x, t)) = a + t·(x − a), is polynomial in the coordinates and "+
			"so a smooth map on ℝⁿ⁺¹ (SmoothConst, SmoothCoordinate, SmoothSub, SmoothMul, SmoothAdd); W, "+
			"the (n + 1)-vectors M carries into U, is open, M being continuous, and holds U × ⟦0, 1⟧ by "+
			"convexity; ∂ⱼg ∘ M is smooth on W (SmoothPartial, SmoothCompose), so h(j) is smooth "+
			"(SmoothParameterIntegral) and h(j)(a) = ∂ⱼg(a). The identity is the fundamental theorem of "+
			"calculus for t ↦ g(a + t·(x − a)) on ⟦0, 1⟧ (real_integral.NewtonLeibnizContinuous), whose "+
			"derivative is Σⱼ ∂ⱼg(a + t·(x − a))·(x(j) − a(j)) (PartialDerivativeChain)"),
})}

// TimeLineDerivative — at a point (x, t) of W, a function of class 1 on W
// has along the time line the derivative ∂ₙ at (x, t): the time line is the
// line through (x, 0) along e_n, and a partial derivative is the derivative
// along such a line (PartialAlongLine).
var TimeLineDerivative = timeLineDerivativeThm{family.Add(registry.ProofEntry{
	Name: "TimeLineDerivative",
	Key:  "prop_aabee565f4ce2ee9",
	Build: family.Theorem(Statement{
		Binders: "∀n:num. ∀W:set(num → real). ∀G:((num → real) → real). ∀x:(num → real). ∀t:real.",
		Hypotheses: []string{
			"vec_continuously_differentiable_on⟨n + 1⟩(W, 1, G)",
			"«append»(x, t) ∈ W",
		},
		Conclusion: "real_derivative_at(λs:real. G(«append»(x, s)), " +
			"    t, " +
			"    partial_derivative(G, n, «append»(x, t)))",
	}, func(a *Argument, n *Expr[Nat], W *Expr[Set[Fun[Nat, Real]]], G *Arrow[Fun[Nat, Real], Real],
		x *Arrow[Nat, Real], t *Expr[Real], classOne, onLine Fact) {
		shift := a.Have(
			"a step s along e_n from (x, 0) reaches (x, s)",
			"∀s:real. «append»(x, &0) + s • basis_vector(n) = «append»(x, s)",
			Derive(func(b *Argument) {
				b.FixAs[Real]("s")
				b.Show(
					"the two agree at every coordinate",
					Funext(),
					Simp(Fwd(vec_space.VecAddDef), Fwd(vec_space.VecScalarMulDef), Fwd(vec_space.BasisVectorDef)),
					ByArith())
			}))
		below := a.Have(
			"n lies below n + 1",
			"n < n + 1",
			ByArith())
		rate := a.Have(
			"G has the partial derivative ∂ₙG(x, t) along e_n at (x, t), a point of W",
			"partial_derivative_at(G, n, «append»(x, t), partial_derivative(G, n, «append»(x, t)))",
			By(
				classOne,
				below,
				onLine,
				ContinuouslyDifferentiablePartial.At(
					a.TermAs[Nat]("n + 1"), W, a.TermAs[Nat]("0"), G, n)))
		a.Show(
			"so the line through (x, 0) along e_n, which is the time line, has the derivative ∂ₙG(x, t) at t",
			By(
				rate,
				a.Simplified(
					vec_derivative.PartialAlongLine.At(G, n,
						a.TermAs[Fun[Nat, Real]]("«append»(x, &0)"),
						t,
						a.TermAs[Real]("partial_derivative(G, n, «append»(x, t))")),
					Fwd(shift))))
	}),
})}

// TimeLineNewtonLeibniz — a function of class 1 on a set W holding the
// segment {x} × [0, 1] changes along it by the integral of its time
// derivative ∂ₙ: along the time line it and ∂ₙ are continuous, being
// continuous at the points of W, with the derivative ∂ₙ inside (0, 1).
var TimeLineNewtonLeibniz = timeLineNewtonLeibnizThm{family.Add(registry.ProofEntry{
	Name: "TimeLineNewtonLeibniz",
	Key:  "prop_10171a391b4588b2",
	Build: family.Theorem(Statement{
		Binders: "∀n:num. ∀W:set(num → real). ∀G:((num → real) → real). ∀x:(num → real).",
		Hypotheses: []string{
			"vec_continuously_differentiable_on⟨n + 1⟩(W, 1, G)",
			"vec⟨n⟩(x)",
			"∀t:real. &0 ≤ t ∧ t ≤ &1 ⇒ «append»(x, t) ∈ W",
		},
		Conclusion: "real_has_integral(λt:real. partial_derivative(G, n, «append»(x, t)), " +
			"    &0, " +
			"    &1, " +
			"    G(«append»(x, &1)) - G(«append»(x, &0)))",
	}, func(a *Argument, n *Expr[Nat], W *Expr[Set[Fun[Nat, Real]]], G *Arrow[Fun[Nat, Real], Real],
		x *Vec[Real, DimN], classOne, xVec, segment Fact) {
		zero, one := a.TermAs[Real]("&0"), a.TermAs[Real]("&1")
		nPlus, classZero := a.TermAs[Nat]("n + 1"), a.TermAs[Nat]("0")
		xM := proof.Inhabit(x, xVec)
		rate := a.TermAs[Fun[Fun[Nat, Real], Real]]("partial_derivative(G, n)")
		below := a.Have(
			"n lies below n + 1",
			"n < n + 1",
			ByArith())
		continuous := a.Simplified(
			a.Have(
				"G is of class 0, continuous at every point of W, a fortiori",
				"vec_continuously_differentiable_on⟨n + 1⟩(W, 0, G)",
				By(classOne, ContinuouslyDifferentiableMono.At(nPlus, W, classZero, a.TermAs[Nat]("1"), G))),
			Fwd(ContinuouslyDifferentiableOnDef))
		rateContinuous := a.Simplified(
			a.Have(
				"∂ₙG is of class 0, continuous at every point of W, G being of class 1",
				"vec_continuously_differentiable_on⟨n + 1⟩(W, 0, partial_derivative(G, n))",
				By(classOne, below, ContinuouslyDifferentiablePartial.At(nPlus, W, classZero, G, n))),
			Fwd(ContinuouslyDifferentiableOnDef))
		values := a.Have(
			"t ↦ G((x, t)) is continuous on [0, 1]",
			"real_continuous_on(⟦&0, &1⟧, λt:real. G(«append»(x, t)))",
			By(continuous, segment, euclidean_topology.AppendSliceContinuous.At(W, G, xM, zero, one)))
		rates := a.Have(
			"and so is its time derivative",
			"real_continuous_on(⟦&0, &1⟧, λt:real. partial_derivative(G, n, «append»(x, t)))",
			By(rateContinuous, segment, euclidean_topology.AppendSliceContinuous.At(W, rate, xM, zero, one)))
		slope := a.Have(
			"inside (0, 1) the time derivative is the derivative along the time line",
			Statement{
				Binders:    "∀t:real.",
				Hypotheses: []string{"&0 < t", "t < &1"},
				Conclusion: "real_derivative_at(λs:real. G(«append»(x, s)), " +
					"    t, " +
					"    partial_derivative(G, n, «append»(x, t)))",
			},
			Derive(func(b *Argument) {
				t := b.FixAs[Real]("t")
				inside := b.Assume()
				during := b.Have(
					"t lies in [0, 1]",
					"&0 ≤ t ∧ t ≤ &1",
					ByArith(inside))
				b.Show(
					"so the time line has the derivative ∂ₙG((x, t)) at t",
					By(classOne, during, segment.At(t), At(TimeLineDerivative, n, W, G, x, t)))
			}))
		a.Show(
			"Newton–Leibniz along the time line",
			By(
				rates,
				values,
				slope,
				real_integral.NewtonLeibnizContinuous.At(
					a.TermAs[Fun[Real, Real]]("λt:real. G(«append»(x, t))"),
					a.TermAs[Fun[Real, Real]]("λt:real. partial_derivative(G, n, «append»(x, t))"),
					zero,
					one)))
	}),
})}
