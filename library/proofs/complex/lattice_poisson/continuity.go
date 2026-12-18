package lattice_poisson

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_abs"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_field"
	"github.com/euc-ai/xugo/library/proofs/complex/unordered_sum"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_product"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/real/real_continuous"
	"github.com/euc-ai/xugo/library/proofs/real/real_order_ring"
	"github.com/euc-ai/xugo/library/proofs/real/real_sgn_abs"
	"github.com/euc-ai/xugo/library/proofs/real/real_sup_inf"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// ContinuousOperations — the sum, the difference and the product of two
// functions on ℝⁿ continuous in the coordinates are continuous in the
// coordinates. Within the smaller of the two radii both increments are
// small; the product's increment is (f(x) − f(y))·g(x) + f(y)·(g(x) − g(y)),
// with |f(y)| at most |f(x)| + η, and η = ε/(|f(x)| + |g(x)| + 1 + ε) makes
// the sum below ε.
var ContinuousOperations = continuousOperationsThm{family.Add(registry.ProofEntry{
	Name: "ContinuousOperations",
	Key:  "prop_c7c2fcd1ba9524d7",
	Build: family.Theorem(Statement{
		Binders: "∀n:num. ∀f g:((num → real) → complex).",
		Hypotheses: []string{
			"«continuous»(f)",
			"«continuous»(g)",
		},
		Conclusion: "«continuous»(λx:(num → real). f(x) + g(x)) ∧ " +
			"«continuous»(λx:(num → real). f(x) - g(x)) ∧ " +
			"«continuous»(λx:(num → real). f(x) * g(x))",
		Abbrev: Abbrev{
			{Name: "continuous", Text: "λf:((num → real) → complex). ∀x:(num → real). ∀ε:real. " +
				"    &0 < ε ⇒ " +
				"    ∃r:real. &0 < r ∧ (∀y:(num → real). (∀i:num. i < n ⇒ |x(i) - y(i)| < r) ⇒ |f(x) - f(y)| < ε)"},
		},
	}, func(
		a *Argument,
		n *Expr[Nat],
		f, g *Arrow[Fun[Nat, Real], Complex],
		continuousF, continuousG Fact,
	) {
		common := a.Have(
			"f and g share a radius for every ε",
			Statement{
				Binders:    "∀x:(num → real). ∀ε:real.",
				Hypotheses: []string{"&0 < ε"},
				Conclusion: "∃r:real. " +
					"    &0 < r ∧ " +
					"    (∀y:(num → real). " +
					"        (∀i:num. i < n ⇒ |x(i) - y(i)| < r) ⇒ |f(x) - f(y)| < ε ∧ |g(x) - g(y)| < ε)",
			},
			Derive(func(b *Argument) {
				x := b.FixAs[Fun[Nat, Real]]("x")
				eps := b.FixAs[Real]("ε")
				positive := b.Assume()
				r0, radiusF := b.UnpackAs[Real](GroupPremises(positive, continuousF.At(x, eps)), "r₀")
				nearF := b.Conjuncts(
					radiusF,
					"r₀ is positive",
					"within r₀ f moves by less than ε")
				r1, radiusG := b.UnpackAs[Real](GroupPremises(positive, continuousG.At(x, eps)), "r₁")
				nearG := b.Conjuncts(
					radiusG,
					"r₁ is positive",
					"within r₁ g moves by less than ε")
				within := b.Have(
					"within min(r₀, r₁) both move by less than ε",
					Statement{
						Binders:    "∀y:(num → real).",
						Hypotheses: []string{"∀i:num. i < n ⇒ |x(i) - y(i)| < min(r₀, r₁)"},
						Conclusion: "|f(x) - f(y)| < ε ∧ |g(x) - g(y)| < ε",
					},
					Derive(func(c *Argument) {
						y := c.FixAs[Fun[Nat, Real]]("y")
						close := c.Assume()
						coordinates := c.Have(
							"each coordinate is within both radii",
							"∀i:num. i < n ⇒ |x(i) - y(i)| < r₀ ∧ |x(i) - y(i)| < r₁",
							Derive(func(d *Argument) {
								i := d.FixAs[Nat]("i")
								below := d.Assume()
								d.Show(
									"below the minimum is below both",
									By(close.At(i), below, real_sup_inf.LessThanMin.At(r0, r1, d.TermAs[Real]("|x(i) - y(i)|"))))
							}))
						c.Show(
							"each within its radius",
							By(nearF[1].At(y), nearG[1].At(y), coordinates))
					}))
				b.Take(b.TermAs[Real]("min(r₀, r₁)"))
				b.Show(
					"the smaller radius",
					By(nearF[0], nearG[0], real_sup_inf.LessThanMin.At(r0, r1, b.TermAs[Real]("&0")), within))
			}))
		sum := a.Have(
			"the sum is continuous",
			"«continuous»(λx:(num → real). f(x) + g(x))",
			Derive(func(b *Argument) {
				x := b.FixAs[Fun[Nat, Real]]("x")
				b.FixAs[Real]("ε")
				positive := b.Assume()
				half := b.Have(
					"ε/2 is positive",
					"&0 < ε / &2",
					ByArith(positive))
				r, radius := b.UnpackAs[Real](GroupPremises(half, common.At(x, b.TermAs[Real]("ε / &2"))), "r")
				near := b.Conjuncts(
					radius,
					"r is positive",
					"within r both move by less than ε/2")
				within := b.Have(
					"within r the sum moves by less than ε",
					"∀y:(num → real). (∀i:num. i < n ⇒ |x(i) - y(i)| < r) ⇒ |f(x) + g(x) - (f(y) + g(y))| < ε",
					Derive(func(c *Argument) {
						y := c.FixAs[Fun[Nat, Real]]("y")
						close := c.Assume()
						c.Show(
							"the triangle inequality",
							ByArith(
								GroupPremises(close, near[1].At(y)),
								complex_abs.AbsTriangle.At(c.TermAs[Complex]("f(x) - f(y)"), c.TermAs[Complex]("g(x) - g(y)"))))
					}))
				b.Take(r)
				b.Show(
					"the radius r",
					By(near[0], within))
			}))
		difference := a.Have(
			"the difference is continuous",
			"«continuous»(λx:(num → real). f(x) - g(x))",
			Derive(func(b *Argument) {
				x := b.FixAs[Fun[Nat, Real]]("x")
				b.FixAs[Real]("ε")
				positive := b.Assume()
				half := b.Have(
					"ε/2 is positive",
					"&0 < ε / &2",
					ByArith(positive))
				r, radius := b.UnpackAs[Real](GroupPremises(half, common.At(x, b.TermAs[Real]("ε / &2"))), "r")
				near := b.Conjuncts(
					radius,
					"r is positive",
					"within r both move by less than ε/2")
				within := b.Have(
					"within r the difference moves by less than ε",
					"∀y:(num → real). (∀i:num. i < n ⇒ |x(i) - y(i)| < r) ⇒ |f(x) - g(x) - (f(y) - g(y))| < ε",
					Derive(func(c *Argument) {
						y := c.FixAs[Fun[Nat, Real]]("y")
						close := c.Assume()
						c.Show(
							"the triangle inequality",
							ByArith(
								GroupPremises(close, near[1].At(y)),
								complex_abs.AbsTriangle.At(c.TermAs[Complex]("f(x) - f(y)"), c.TermAs[Complex]("g(y) - g(x)")),
								complex_abs.AbsSubComm.At(c.TermAs[Complex]("g(y)"), c.TermAs[Complex]("g(x)"))))
					}))
				b.Take(r)
				b.Show(
					"the radius r",
					By(near[0], within))
			}))
		product := a.Have(
			"the product is continuous",
			"«continuous»(λx:(num → real). f(x) * g(x))",
			Derive(func(b *Argument) {
				x := b.FixAs[Fun[Nat, Real]]("x")
				b.FixAs[Real]("ε")
				positive := b.Assume()
				η, ηDef := b.LetAs[Real]("η", "ε / (|f(x)| + |g(x)| + &1 + ε)")
				small := b.Have(
					"η is positive",
					"&0 < η",
					ByArith(ηDef, positive))
				r, radius := b.UnpackAs[Real](GroupPremises(small, common.At(x, η)), "r")
				near := b.Conjuncts(
					radius,
					"r is positive",
					"within r both move by less than η")
				within := b.Have(
					"within r the product moves by less than ε",
					"∀y:(num → real). (∀i:num. i < n ⇒ |x(i) - y(i)| < r) ⇒ |f(x) * g(x) - f(y) * g(y)| < ε",
					Derive(func(c *Argument) {
						y := c.FixAs[Fun[Nat, Real]]("y")
						close := c.Assume()
						moves := c.Conjuncts(
							GroupPremises(close, near[1].At(y)),
							"f moves by less than η",
							"g moves by less than η")
						split := c.Have(
							"the increment of the product splits in two",
							"|f(x) * g(x) - f(y) * g(y)| ≤ |f(x) - f(y)| * |g(x)| + |f(y)| * |g(x) - g(y)|",
							ByArith(complex_abs.AbsTriangle.At(
								c.TermAs[Complex]("(f(x) - f(y)) * g(x)"), c.TermAs[Complex]("f(y) * (g(x) - g(y))"))))
						nearValue := c.Have(
							"f(y) is within |f(x) − f(y)| of f(x)",
							"|f(y)| ≤ |f(x)| + |f(x) - f(y)|",
							ByArith(
								complex_abs.AbsTriangle.At(c.TermAs[Complex]("f(x)"), c.TermAs[Complex]("f(y) - f(x)")),
								complex_abs.AbsSubComm.At(c.TermAs[Complex]("f(y)"), c.TermAs[Complex]("f(x)"))))
						both := c.Have(
							"the two increments multiply to less than η²",
							"|f(x) - f(y)| * |g(x) - g(y)| < η * η",
							ByArith(
								moves[0],
								moves[1],
								real_order_ring.LessThanMul2.At(
									c.TermAs[Real]("|f(x) - f(y)|"), η, c.TermAs[Real]("|g(x) - g(y)|"), η)))
						c.Show(
							"so the increment is below η(|f(x)| + |g(x)| + η) < ε",
							ByArith(split, nearValue, both, moves[0], moves[1], ηDef, positive))
					}))
				b.Take(r)
				b.Show(
					"the radius r",
					By(near[0], within))
			}))
		a.Show(
			"all three",
			By(sum, difference, product))
	}),
})}

// ContinuousComposite — a function of the line with continuous real and
// imaginary parts, composed with a real function on ℝⁿ continuous in the
// coordinates, is continuous in the coordinates: each part moves by less
// than ε/2 within some δ of θ(x), θ stays within the smaller δ near x, and a
// complex number is at most the sum of the moduli of its parts.
var ContinuousComposite = continuousCompositeThm{family.Add(registry.ProofEntry{
	Name: "ContinuousComposite",
	Key:  "prop_96ec6878632a1f9d",
	Build: family.Theorem(Statement{
		Binders: "∀n:num. ∀θ:((num → real) → real). ∀φ:(real → complex).",
		Hypotheses: []string{
			"«realContinuous»(θ)",
			"real_continuous_on(𝕌, λs:real. re(φ(s)))",
			"real_continuous_on(𝕌, λs:real. im(φ(s)))",
		},
		Conclusion: "«continuous»(λx:(num → real). φ(θ(x)))",
		Abbrev: Abbrev{
			{Name: "continuous", Text: "λf:((num → real) → complex). ∀x:(num → real). ∀ε:real. " +
				"    &0 < ε ⇒ " +
				"    ∃r:real. &0 < r ∧ (∀y:(num → real). (∀i:num. i < n ⇒ |x(i) - y(i)| < r) ⇒ |f(x) - f(y)| < ε)"},
			{Name: "realContinuous", Text: "λθ:((num → real) → real). ∀x:(num → real). ∀ε:real. " +
				"    &0 < ε ⇒ " +
				"    ∃r:real. &0 < r ∧ (∀y:(num → real). (∀i:num. i < n ⇒ |x(i) - y(i)| < r) ⇒ |θ(x) - θ(y)| < ε)"},
		},
	}, func(
		a *Argument,
		n *Expr[Nat],
		θ *Arrow[Fun[Nat, Real], Real],
		φ *Arrow[Real, Complex],
		continuousθ, realPart, imaginaryPart Fact,
	) {
		x := a.FixAs[Fun[Nat, Real]]("x")
		a.FixAs[Real]("ε")
		positive := a.Assume()
		half := a.Have(
			"ε/2 is positive",
			"&0 < ε / &2",
			ByArith(positive))
		value := a.TermAs[Real]("θ(x)")
		halfEps := a.TermAs[Real]("ε / &2")
		realNear := a.Unfolded(realPart, real_continuous.RealContinuousOnDef)
		imaginaryNear := a.Unfolded(imaginaryPart, real_continuous.RealContinuousOnDef)
		δ0, realRadius := a.UnpackAs[Real](
			a.Have(
				"the real part moves by less than ε/2 near θ(x)",
				"∃δ:real. &0 < δ ∧ (∀s:real. s ∈ 𝕌 ∧ |s - θ(x)| < δ ⇒ |re(φ(s)) - re(φ(θ(x)))| < ε / &2)",
				By(realNear.At(value, halfEps), half, set_basic.InUniv)),
			"δ₀")
		realWithin := a.Conjuncts(
			realRadius,
			"δ₀ is positive",
			"within δ₀ of θ(x) the real part moves by less than ε/2")
		δ1, imaginaryRadius := a.UnpackAs[Real](
			a.Have(
				"and so does the imaginary part",
				"∃δ:real. &0 < δ ∧ (∀s:real. s ∈ 𝕌 ∧ |s - θ(x)| < δ ⇒ |im(φ(s)) - im(φ(θ(x)))| < ε / &2)",
				By(imaginaryNear.At(value, halfEps), half, set_basic.InUniv)),
			"δ₁")
		imaginaryWithin := a.Conjuncts(
			imaginaryRadius,
			"δ₁ is positive",
			"within δ₁ of θ(x) the imaginary part moves by less than ε/2")
		r, radius := a.UnpackAs[Real](
			GroupPremises(
				a.Have(
					"the smaller radius is positive",
					"&0 < min(δ₀, δ₁)",
					By(realWithin[0], imaginaryWithin[0], real_sup_inf.LessThanMin.At(δ0, δ1, a.TermAs[Real]("&0")))),
				continuousθ.At(x, a.TermAs[Real]("min(δ₀, δ₁)"))),
			"r")
		near := a.Conjuncts(
			radius,
			"r is positive",
			"within r of x, θ stays within min(δ₀, δ₁) of θ(x)")
		within := a.Have(
			"within r of x, φ ∘ θ moves by less than ε",
			"∀y:(num → real). (∀i:num. i < n ⇒ |x(i) - y(i)| < r) ⇒ |φ(θ(x)) - φ(θ(y))| < ε",
			Derive(func(b *Argument) {
				y := b.FixAs[Fun[Nat, Real]]("y")
				close := b.Assume()
				moved := b.TermAs[Real]("θ(y)")
				both := b.Have(
					"θ(y) is within both radii of θ(x)",
					"|θ(y) - θ(x)| < δ₀ ∧ |θ(y) - θ(x)| < δ₁",
					ByArith(
						b.Have(
							"θ(y) is within the smaller radius",
							"|θ(x) - θ(y)| < min(δ₀, δ₁)",
							By(near[1].At(y), close)),
						real_sup_inf.LessThanMin.At(δ0, δ1, b.TermAs[Real]("|θ(x) - θ(y)|"))))
				b.Show(
					"a complex number is at most the sum of its parts",
					ByArith(
						b.Have(
							"the real part moves by less than ε/2",
							"|re(φ(θ(y))) - re(φ(θ(x)))| < ε / &2",
							By(realWithin[1].At(moved), both, set_basic.InUniv)),
						b.Have(
							"and so does the imaginary part",
							"|im(φ(θ(y))) - im(φ(θ(x)))| < ε / &2",
							By(imaginaryWithin[1].At(moved), both, set_basic.InUniv)),
						complex_abs.AbsLeParts.At(b.TermAs[Complex]("φ(θ(x)) - φ(θ(y))")),
						complex_field.PartsSub.At(b.TermAs[Complex]("φ(θ(x))"), b.TermAs[Complex]("φ(θ(y))"))))
			}))
		a.Take(r)
		a.Show(
			"the radius r",
			By(near[0], within))
	}),
})}

// DotContinuous — a linear form ⟨c, x⟩ is continuous in the coordinates of
// x, read in either order: within r = ε/(Σ_{j<n} |c(j)| + 1) of x the form
// moves by at most r·Σ_{j<n} |c(j)| < ε, termwise by the triangle inequality.
var DotContinuous = dotContinuousThm{family.Add(registry.ProofEntry{
	Name: "DotContinuous",
	Key:  "prop_83e5171eb78a216c",
	Build: family.Theorem(Statement{
		Binders: "∀n:num. ∀c:(num → real).",
		Conclusion: "«realContinuous»(λx:(num → real). poisson_dot(n, c, x)) ∧ " +
			"«realContinuous»(λx:(num → real). poisson_dot(n, x, c))",
		Abbrev: Abbrev{
			{Name: "realContinuous", Text: "λθ:((num → real) → real). ∀x:(num → real). ∀ε:real. " +
				"    &0 < ε ⇒ " +
				"    ∃r:real. &0 < r ∧ (∀y:(num → real). (∀i:num. i < n ⇒ |x(i) - y(i)| < r) ⇒ |θ(x) - θ(y)| < ε)"},
		},
	}, func(a *Argument, n *Expr[Nat], c *Expr[Fun[Nat, Real]]) {
		below := a.TermAs[Set[Nat]]("{j:num | j < n}")
		forward := a.Have(
			"⟨c, x⟩ is continuous in x",
			"«realContinuous»(λx:(num → real). poisson_dot(n, c, x))",
			Derive(func(b *Argument) {
				x := b.FixAs[Fun[Nat, Real]]("x")
				b.FixAs[Real]("ε")
				positive := b.Assume()
				r, rDef := b.LetAs[Real]("r", "ε / (Σ_{j<n} |c(j)| + &1)")
				size := b.Have(
					"Σ_{j<n} |c(j)| is not negative",
					"&0 ≤ Σ_{j<n} |c(j)|",
					By(real_sum.Nonneg.At(below, b.TermAs[Fun[Nat, Real]]("λj:num. |c(j)|")), real_sgn_abs.AbsNonneg))
				radius := b.Have(
					"r is positive",
					"&0 < r",
					ByArith(rDef, positive, size))
				within := b.Have(
					"within r of x the form moves by less than ε",
					Statement{
						Binders:    "∀y:(num → real).",
						Hypotheses: []string{"∀i:num. i < n ⇒ |x(i) - y(i)| < r"},
						Conclusion: "|poisson_dot(n, c, x) - poisson_dot(n, c, y)| < ε",
					},
					Derive(func(d *Argument) {
						y := d.FixAs[Fun[Nat, Real]]("y")
						close := d.Assume()
						increments := d.TermAs[Fun[Nat, Real]]("λj:num. c(j) * x(j) - c(j) * y(j)")
						difference := d.Have(
							"the difference of the forms is the sum of the increments",
							"poisson_dot(n, c, x) - poisson_dot(n, c, y) = Σ_{j<n} (c(j) * x(j) - c(j) * y(j))",
							ByArith(
								PoissonDotDef.At(n, c, x),
								PoissonDotDef.At(n, c, y),
								real_sum.Sub.At(
									below,
									d.TermAs[Fun[Nat, Real]]("λj:num. c(j) * x(j)"),
									d.TermAs[Fun[Nat, Real]]("λj:num. c(j) * y(j)")),
								num_segment.FiniteBelowStrict.At(n)))
						termwise := d.Have(
							"each increment is at most |c(j)|·r",
							"∀j:num. j ∈ {j:num | j < n} ⇒ |c(j) * x(j) - c(j) * y(j)| ≤ |c(j)| * r",
							Derive(func(e *Argument) {
								j := e.FixAs[Nat]("j")
								inRange := e.Assume()
								e.Show(
									"|x(j) − y(j)| < r",
									ByArith(close.At(j), inRange))
							}))
						d.Show(
							"the triangle inequality, termwise",
							ByArith(
								difference,
								termwise,
								rDef,
								size,
								positive,
								radius,
								num_segment.FiniteBelowStrict.At(n),
								real_sum.Triangle.At(below, increments),
								real_sum.Monotone.At(
									below,
									d.TermAs[Fun[Nat, Real]]("λj:num. |c(j) * x(j) - c(j) * y(j)|"),
									d.TermAs[Fun[Nat, Real]]("λj:num. |c(j)| * r")),
								real_sum.ScalarRight.At(r, d.TermAs[Fun[Nat, Real]]("λj:num. |c(j)|"), below)))
					}))
				b.Take(r)
				b.Show(
					"the radius r",
					By(radius, within))
			}))
		swap := a.Have(
			"the form is symmetric",
			"∀u:(num → real). poisson_dot(n, u, c) = poisson_dot(n, c, u)",
			Derive(func(b *Argument) {
				u := b.FixAs[Fun[Nat, Real]]("u")
				b.Show(
					"the products commute termwise",
					ByArith(
						PoissonDotDef.At(n, u, c),
						PoissonDotDef.At(n, c, u),
						real_sum.CongruenceEverywhere.At(
							below,
							b.TermAs[Fun[Nat, Real]]("λj:num. u(j) * c(j)"),
							b.TermAs[Fun[Nat, Real]]("λj:num. c(j) * u(j)"))))
			}))
		backward := a.Have(
			"so ⟨x, c⟩ is continuous in x too",
			"«realContinuous»(λx:(num → real). poisson_dot(n, x, c))",
			Derive(func(b *Argument) {
				x := b.FixAs[Fun[Nat, Real]]("x")
				eps := b.FixAs[Real]("ε")
				positive := b.Assume()
				r, radius := b.UnpackAs[Real](GroupPremises(positive, forward.At(x, eps)), "r")
				near := b.Conjuncts(
					radius,
					"r is positive",
					"within r of x the form moves by less than ε")
				within := b.Have(
					"read in the other order",
					Statement{
						Binders:    "∀y:(num → real).",
						Hypotheses: []string{"∀i:num. i < n ⇒ |x(i) - y(i)| < r"},
						Conclusion: "|poisson_dot(n, x, c) - poisson_dot(n, y, c)| < ε",
					},
					Derive(func(d *Argument) {
						y := d.FixAs[Fun[Nat, Real]]("y")
						close := d.Assume()
						d.Show(
							"the same difference",
							swap.At(x).Rw(),
							swap.At(y).Rw(),
							By(near[1].At(y), close))
					}))
				b.Take(r)
				b.Show(
					"the radius r",
					By(near[0], within))
			}))
		a.Show(
			"both orders",
			By(forward, backward))
	}),
})}

// WaveContinuous — the modulated Gaussian of m coordinates, read at a point
// w(x) whose coordinates are continuous in x, is continuous in x. By
// induction on m: with no coordinate it is the constant 1; one more
// coordinate multiplies the wave of the first m coordinates by the
// one-dimensional factor at coordinate m (PoissonIntegrandStep), continuous
// in x by GaussianWaveContinuous and ContinuousComposite, and a product of
// continuous functions is continuous (ContinuousOperations).
var WaveContinuous = waveContinuousThm{family.Add(registry.ProofEntry{
	Name: "WaveContinuous",
	Key:  "prop_32553030cf1cc65b",
	Build: family.Theorem(Statement{
		Binders:    "∀n:num. ∀a u:(num → real). ∀J:set(num). ∀m:num. ∀w:((num → real) → num → real).",
		Hypotheses: []string{"∀j:num. «realContinuous»(λx:(num → real). w(x, j))"},
		Conclusion: "«continuous»(λx:(num → real). «wave»(m, w(x)))",
		Abbrev: Abbrev{
			{Name: "continuous", Text: "λf:((num → real) → complex). ∀x:(num → real). ∀ε:real. " +
				"    &0 < ε ⇒ " +
				"    ∃r:real. &0 < r ∧ (∀y:(num → real). (∀i:num. i < n ⇒ |x(i) - y(i)| < r) ⇒ |f(x) - f(y)| < ε)"},
			{Name: "realContinuous", Text: "λθ:((num → real) → real). ∀p:(num → real). ∀δ:real. " +
				"    &0 < δ ⇒ " +
				"    ∃s:real. &0 < s ∧ (∀q:(num → real). (∀i:num. i < n ⇒ |p(i) - q(i)| < s) ⇒ |θ(p) - θ(q)| < δ)"},
			{Name: "wave", Text: "λk:num. λy:(num → real). " +
				"    poisson_gaussian(k, a, J, y) * poisson_phase(k, y, λj:num. -u(j))"},
			{Name: "factor", Text: "λt:real. " +
				"    complex_of_real(COND(m ∈ J, a(m) * t, &1) * exp(-π * (a(m) * t) ^ 2)) * " +
				"    exp(-complex_i * complex_of_real(&2 * π * u(m) * t))"},
		},
	}, func(arg *Argument, n *Expr[Nat], a, u *Expr[Fun[Nat, Real]], J *Expr[Set[Nat]]) {
		m := arg.FixAs[Nat]("m")
		arg.Induct(m)
		arg.Base(
			"with no coordinate the wave is the constant 1",
			func(b *Argument) {
				b.FixAs[Fun[Fun[Nat, Real], Fun[Nat, Real]]]("w")
				b.Assume()
				b.FixAs[Fun[Nat, Real]]("x")
				b.FixAs[Real]("ε")
				positive := b.Assume()
				constant := b.Have(
					"an empty product and an empty sum: the wave takes one value",
					"∀y:(num → real). |«wave»(0, w(x)) - «wave»(0, w(y))| < ε",
					Derive(func(c *Argument) {
						c.FixAs[Fun[Nat, Real]]("y")
						c.Show(
							"both values are 1 · e⁰",
							Simp(
								Fwd(PoissonGaussianDef),
								Fwd(PoissonPhaseDef),
								Fwd(PoissonDotDef),
								Fwd(real_product.BelowClauses),
								Fwd(real_sum.BelowClauses)),
							ByArith(positive))
					}))
				b.Take(b.TermAs[Real]("&1"))
				b.Show(
					"any radius",
					By(
						b.Have(
							"1 is positive",
							"&0 < &1",
							ByArith()),
						constant))
			})
		arg.Step(
			"one more coordinate multiplies the wave by its factor",
			func(b *Argument, ih Fact) {
				b.FixAs[Fun[Fun[Nat, Real], Fun[Nat, Real]]]("w")
				coordinates := b.Assume()
				truncated := b.Have(
					"the coordinates of w cut to the first m are continuous",
					"∀j:num. «realContinuous»(λx:(num → real). COND(j < m, w(x, j), &0))",
					Derive(func(c *Argument) {
						j := c.FixAs[Nat]("j")
						x := c.FixAs[Fun[Nat, Real]]("x")
						eps := c.FixAs[Real]("ε")
						positive := c.Assume()
						c.Cases(c.TermAs[Bool]("j < m"))
						c.When(
							"below m it is the coordinate of w",
							func(d *Argument, below Fact) {
								d.Show(
									"w(·, j) is continuous",
									By(coordinates.At(j, x, eps), below, positive))
							})
						c.Otherwise(
							"past m it is the constant 0",
							func(d *Argument, past Fact) {
								d.Take(d.TermAs[Real]("&1"))
								d.Show(
									"0 does not move",
									ByArith(past, positive))
							})
					}))
				lower := b.Have(
					"so the wave of the first m coordinates is continuous",
					"«continuous»(λx:(num → real). «wave»(m, λi:num. COND(i < m, w(x, i), &0)))",
					By(
						ih.At(
							b.TermAs[Fun[Fun[Nat, Real], Fun[Nat, Real]]]("λx:(num → real). λi:num. COND(i < m, w(x, i), &0)")),
						truncated))
				factor := b.Have(
					"and so is the factor of coordinate m",
					"«continuous»(λx:(num → real). «factor»(w(x, m)))",
					By(
						coordinates.At(m),
						At(ContinuousComposite,
							n,
							b.TermAs[Fun[Fun[Nat, Real], Real]]("λx:(num → real). w(x, m)"),
							b.TermAs[Fun[Real, Complex]]("«factor»")),
						GaussianWaveContinuous.At(b.TermAs[Real]("a(m)"), b.TermAs[Real]("u(m)"), b.TermAs[Bool]("m ∈ J"))))
				b.Show(
					"the wave of m + 1 coordinates is their product",
					Simp(Fwd(nat_arith.Add1), Fwd(PoissonIntegrandStep)),
					By(
						lower,
						factor,
						ContinuousOperations.At(
							n,
							b.TermAs[Fun[Fun[Nat, Real], Complex]](
								"λx:(num → real). «wave»(m, λi:num. COND(i < m, w(x, i), &0))"),
							b.TermAs[Fun[Fun[Nat, Real], Complex]]("λx:(num → real). «factor»(w(x, m))"))))
			})
	}),
})}

// FiniteSumContinuous — a finite sum of functions continuous in the
// coordinates is continuous in the coordinates: by induction on the finite
// index set, the empty sum is the constant 0, and adjoining an index adds a
// continuous function (ContinuousOperations).
var FiniteSumContinuous = finiteSumContinuousThm{family.Add(registry.ProofEntry{
	Name: "FiniteSumContinuous",
	Key:  "prop_62c1808b7316622",
	Build: family.Theorem(Statement{
		Binders: "∀n:num. ∀F:set(A). ∀g:(A → (num → real) → complex).",
		Hypotheses: []string{
			"finite(F)",
			"∀a:A. a ∈ F ⇒ «continuous»(g(a))",
		},
		Conclusion: "«continuous»(λx:(num → real). module_sum(complex_add, &0, F, λa:A. g(a, x)))",
		Abbrev: Abbrev{
			{Name: "continuous", Text: "λf:((num → real) → complex). ∀x:(num → real). ∀ε:real. " +
				"    &0 < ε ⇒ " +
				"    ∃r:real. &0 < r ∧ (∀y:(num → real). (∀i:num. i < n ⇒ |x(i) - y(i)| < r) ⇒ |f(x) - f(y)| < ε)"},
		},
	}, func(
		arg *Argument,
		n *Expr[Nat],
		F *Expr[Set[A]],
		g *Arrow2[A, Fun[Nat, Real], Complex],
		finite, continuous Fact,
	) {
		additive := comm_ring.AddMonoidOn.Read(complex_field.CommRingOn)
		general := arg.Have(
			"every finite index set on which g is continuous",
			"∀T:set(A). "+
				"    finite(T) ⇒ "+
				"    (∀a:A. a ∈ T ⇒ «continuous»(g(a))) ⇒ "+
				"    «continuous»(λx:(num → real). module_sum(complex_add, &0, T, λa:A. g(a, x)))",
			Derive(func(b *Argument) {
				b.FixAs[Set[A]]("T")
				finiteT := b.Assume()
				b.Show(
					"by induction on T",
					ByInduction(finite_set.FiniteInductFresh.Inst[A](), finiteT,
						Case(
							"the empty sum is the constant 0",
							Derive(func(c *Argument) {
								c.Assume()
								c.Show(
									"a constant does not move",
									Simp(Fwd(finite_sum.ModuleSumEmpty)),
									Derive(func(d *Argument) {
										d.FixAs[Fun[Nat, Real]]("x")
										d.FixAs[Real]("ε")
										positive := d.Assume()
										d.Take(d.TermAs[Real]("&1"))
										d.Show(
											"any radius",
											ByArith(positive))
									}))
							})),
						Case(
							"adjoining an index adds its term",
							Derive(func(c *Argument) {
								t := c.FixAs[A]("t")
								s := c.FixAs[Set[A]]("s")
								induction := c.Conjuncts(
									c.Assume(),
									"the sum over s is continuous where g is",
									"t is not in s",
									"s is finite")
								members := c.Assume()
								split := c.Have(
									"the sum over insert(t, s) splits off the term at t",
									"∀x:(num → real). "+
										"    module_sum(complex_add, &0, insert(t, s), λa:A. g(a, x)) = "+
										"    g(t, x) + module_sum(complex_add, &0, s, λa:A. g(a, x))",
									Derive(func(d *Argument) {
										d.FixAs[Fun[Nat, Real]]("x")
										d.Show(
											"t is new",
											By(
												induction[2],
												induction[1],
												finite_sum.ModuleSumInsert.Read(additive).At(
													s, t, d.TermAs[Fun[A, Complex]]("λa:A. g(a, x)")),
												set_basic.InUniv.Inst[Complex]()))
									}))
								onS := c.Have(
									"g is continuous at the indices of s",
									"∀a:A. a ∈ s ⇒ «continuous»(g(a))",
									Derive(func(d *Argument) {
										p := d.FixAs[A]("a")
										inS := d.Assume()
										d.Show(
											"they lie in insert(t, s)",
											By(
												members.At(p),
												d.Have(
													"a lies in insert(t, s)",
													"a ∈ insert(t, s)",
													By(inS, set_basic.InInsert.At(s, t, p)))))
									}))
								atT := c.Have(
									"and at t",
									"«continuous»(g(t))",
									By(
										members.At(t),
										c.Have(
											"t lies in insert(t, s)",
											"t ∈ insert(t, s)",
											By(set_basic.InInsert.At(s, t, t)))))
								c.Show(
									"a continuous term plus a continuous sum",
									Simp(Fwd(split)),
									By(
										onS,
										atT,
										induction[0],
										ContinuousOperations.At(
											n,
											c.TermAs[Fun[Fun[Nat, Real], Complex]]("g(t)"),
											c.TermAs[Fun[Fun[Nat, Real], Complex]](
												"λx:(num → real). module_sum(complex_add, &0, s, λa:A. g(a, x))"))))
							}))))
			}))
		arg.Show(
			"F is finite",
			By(general.At(F), finite, continuous))
	}),
})}

// SumContinuous — a sum over S of functions continuous in the coordinates,
// whose tails are uniformly small on every box, converges at every point
// and is continuous in the coordinates: on a box the sum stays within ε/3 of
// one finite sum (unordered_sum.TailApproximation), which is continuous
// (FiniteSumContinuous), so near a point the sum moves by less than
// ε/3 + ε/3 + ε/3.
var SumContinuous = sumContinuousThm{family.Add(registry.ProofEntry{
	Name: "SumContinuous",
	Key:  "prop_7f392bce42e946a6",
	Build: family.Theorem(Statement{
		Binders: "∀n:num. ∀S:set(A). ∀g:(A → (num → real) → complex).",
		Hypotheses: []string{
			"∀a:A. a ∈ S ⇒ «continuous»(g(a))",
			"∀R ε:real. " +
				"    &0 < ε ⇒ " +
				"    ∃F:set(A). " +
				"        finite(F) ∧ " +
				"        (∀T:set(A). ∀x:(num → real). " +
				"            finite(T) ∧ T ⊆ S ∖ F ∧ (∀i:num. i < n ⇒ |x(i)| ≤ R) ⇒ Σ_{a∈T} |g(a, x)| < ε)",
		},
		Conclusion: "(∀x:(num → real). unordered_complex_sums(S, λa:A. g(a, x), «sum»(x))) ∧ " +
			"«continuous»(«sum»)",
		Abbrev: Abbrev{
			{Name: "continuous", Text: "λf:((num → real) → complex). ∀x:(num → real). ∀ε:real. " +
				"    &0 < ε ⇒ " +
				"    ∃r:real. &0 < r ∧ (∀y:(num → real). (∀i:num. i < n ⇒ |x(i) - y(i)| < r) ⇒ |f(x) - f(y)| < ε)"},
			{Name: "sum", Text: "λx:(num → real). unordered_complex_sum(S, λa:A. g(a, x))"},
		},
	}, func(
		arg *Argument,
		n *Expr[Nat],
		S *Expr[Set[A]],
		g *Arrow2[A, Fun[Nat, Real], Complex],
		continuous, tails Fact,
	) {
		approximate := arg.Have(
			"on every box the sum is uniformly close to a finite sum",
			Statement{
				Binders:    "∀R η:real.",
				Hypotheses: []string{"&0 < η"},
				Conclusion: "∃F:set(A). " +
					"    finite(F) ∧ " +
					"    F ⊆ S ∧ " +
					"    (∀x:(num → real). " +
					"        (∀i:num. i < n ⇒ |x(i)| ≤ R) ⇒ " +
					"        unordered_complex_sums(S, λa:A. g(a, x), «sum»(x)) ∧ " +
					"        |«sum»(x) - module_sum(complex_add, &0, F, λa:A. g(a, x))| ≤ η)",
			},
			Derive(func(b *Argument) {
				R := b.FixAs[Real]("R")
				η := b.FixAs[Real]("η")
				small := b.Assume()
				F, outside := b.UnpackAs[Set[A]](GroupPremises(small, tails.At(R, η)), "F")
				far := b.Conjuncts(
					outside,
					"F is finite",
					"on the box, finite sums outside F stay below η")
				within := b.Have(
					"on the box the sum is within η of the finite sum over F ∩ S",
					Statement{
						Binders:    "∀x:(num → real).",
						Hypotheses: []string{"∀i:num. i < n ⇒ |x(i)| ≤ R"},
						Conclusion: "unordered_complex_sums(S, λa:A. g(a, x), «sum»(x)) ∧ " +
							"|«sum»(x) - module_sum(complex_add, &0, F ∩ S, λa:A. g(a, x))| ≤ η",
					},
					Derive(func(c *Argument) {
						x := c.FixAs[Fun[Nat, Real]]("x")
						box := c.Assume()
						c.Show(
							"the tail at x",
							By(
								far[0],
								c.Have(
									"at x the finite sums outside F stay below η",
									"∀T:set(A). finite(T) ∧ T ⊆ S ∖ F ⇒ Σ_{a∈T} |g(a, x)| ≤ η",
									Derive(func(d *Argument) {
										T := d.FixAs[Set[A]]("T")
										given := d.Assume()
										d.Show(
											"a strict bound",
											ByArith(GroupPremises(given, box, far[1].At(T, x))))
									})),
								unordered_sum.TailApproximation.At(S, F, c.TermAs[Fun[A, Complex]]("λa:A. g(a, x)"), η)))
					}))
				b.Take(b.TermAs[Set[A]]("F ∩ S"))
				b.Show(
					"F ∩ S",
					By(
						b.Have(
							"F ∩ S is a finite part of S",
							"finite(F ∩ S) ∧ F ∩ S ⊆ S",
							BySets(far[0], finite_set.FiniteInter.At(F, S))),
						within))
			}))
		bound := arg.Have(
			"each coordinate is at most the sum of the moduli of the coordinates",
			"∀x:(num → real). ∀i:num. i < n ⇒ |x(i)| ≤ Σ_{j<n} |x(j)|",
			Derive(func(b *Argument) {
				b.FixAs[Fun[Nat, Real]]("x")
				i := b.FixAs[Nat]("i")
				below := b.Assume()
				total := b.TermAs[Real]("Σ_{j<n} |x(j)|")
				b.Show(
					"a nonnegative term is at most the sum",
					By(
						below,
						num_segment.FiniteBelowStrict.At(n),
						real_sum.TermBound.At(
							b.TermAs[Set[Nat]]("{j:num | j < n}"), b.TermAs[Fun[Nat, Real]]("λj:num. |x(j)|"), total, i),
						real_sgn_abs.AbsNonneg,
						real_order_ring.LessEqRefl.At(total)))

			}))
		summable := arg.Have(
			"the sum converges at every point",
			"∀x:(num → real). unordered_complex_sums(S, λa:A. g(a, x), «sum»(x))",
			Derive(func(b *Argument) {
				x := b.FixAs[Fun[Nat, Real]]("x")
				_, close := b.UnpackAs[Set[A]](
					GroupPremises(
						b.Have(
							"1 is positive",
							"&0 < &1",
							ByArith()),
						approximate.At(b.TermAs[Real]("Σ_{j<n} |x(j)|"), b.TermAs[Real]("&1"))),
					"F")
				near := b.Conjuncts(
					close,
					"F is finite",
					"F lies in S",
					"the box around 0 through x")
				b.Show(
					"x lies in the box",
					By(near[2].At(x), bound.At(x)))
			}))
		continuity := arg.Have(
			"the sum is continuous",
			"«continuous»(«sum»)",
			Derive(func(b *Argument) {
				x := b.FixAs[Fun[Nat, Real]]("x")
				b.FixAs[Real]("ε")
				positive := b.Assume()
				thirdEps := b.TermAs[Real]("ε / &3")
				third := b.Have(
					"ε/3 is positive",
					"&0 < ε / &3",
					ByArith(positive))
				F, close := b.UnpackAs[Set[A]](
					GroupPremises(third, approximate.At(b.TermAs[Real]("Σ_{j<n} |x(j)| + &1"), thirdEps)), "F")
				near := b.Conjuncts(
					close,
					"F is finite",
					"F lies in S",
					"on the box of radius Σ|x(j)| + 1 the sum is within ε/3 of the finite sum over F")
				finiteContinuous := b.Have(
					"the finite sum over F is continuous",
					"«continuous»(λx:(num → real). module_sum(complex_add, &0, F, λa:A. g(a, x)))",
					By(
						near[0],
						b.Have(
							"g is continuous at the indices of F",
							"∀a:A. a ∈ F ⇒ «continuous»(g(a))",
							Derive(func(c *Argument) {
								p := c.FixAs[A]("a")
								inF := c.Assume()
								c.Show(
									"they lie in S",
									By(
										continuous.At(p),
										c.Have(
											"a lies in S",
											"a ∈ S",
											BySets(near[1], inF))))
							})),
						At(FiniteSumContinuous, n, F, g)))
				r, radius := b.UnpackAs[Real](GroupPremises(third, finiteContinuous.At(x, thirdEps)), "r")
				nearFinite := b.Conjuncts(
					radius,
					"r is positive",
					"within r of x the finite sum moves by less than ε/3")
				within := b.Have(
					"within min(1, r) of x the sum moves by less than ε",
					"∀y:(num → real). (∀i:num. i < n ⇒ |x(i) - y(i)| < min(&1, r)) ⇒ |«sum»(x) - «sum»(y)| < ε",
					Derive(func(c *Argument) {
						y := c.FixAs[Fun[Nat, Real]]("y")
						closeBy := c.Assume()
						coordinates := c.Have(
							"each coordinate of y is within 1 and within r of x",
							"∀i:num. i < n ⇒ |x(i) - y(i)| < &1 ∧ |x(i) - y(i)| < r",
							Derive(func(d *Argument) {
								i := d.FixAs[Nat]("i")
								below := d.Assume()
								d.Show(
									"below the minimum is below both",
									By(
										closeBy.At(i),
										below,
										real_sup_inf.LessThanMin.At(
											d.TermAs[Real]("&1"), r, d.TermAs[Real]("|x(i) - y(i)|"))))
							}))
						inBoxX := c.Have(
							"x lies in the box",
							"∀i:num. i < n ⇒ |x(i)| ≤ Σ_{j<n} |x(j)| + &1",
							Derive(func(d *Argument) {
								i := d.FixAs[Nat]("i")
								below := d.Assume()
								d.Show(
									"one more than its bound",
									ByArith(GroupPremises(below, bound.At(x, i))))
							}))
						inBoxY := c.Have(
							"and so does y",
							"∀i:num. i < n ⇒ |y(i)| ≤ Σ_{j<n} |x(j)| + &1",
							Derive(func(d *Argument) {
								i := d.FixAs[Nat]("i")
								below := d.Assume()
								d.Show(
									"within 1 of x",
									ByArith(GroupPremises(below, bound.At(x, i)), GroupPremises(below, coordinates.At(i))))
							}))
						tailX := c.Conjuncts(
							GroupPremises(inBoxX, near[2].At(x)),
							"the sum converges at x",
							"within ε/3 of the finite sum at x")
						tailY := c.Conjuncts(
							GroupPremises(inBoxY, near[2].At(y)),
							"the sum converges at y",
							"within ε/3 of the finite sum at y")
						move := c.Have(
							"the finite sum moves by less than ε/3",
							"|module_sum(complex_add, &0, F, λa:A. g(a, x)) - "+
								"    module_sum(complex_add, &0, F, λa:A. g(a, y))| < "+
								"ε / &3",
							By(nearFinite[1].At(y), coordinates))
						sumX := c.TermAs[Complex]("«sum»(x)")
						sumY := c.TermAs[Complex]("«sum»(y)")
						finiteX := c.TermAs[Complex]("module_sum(complex_add, &0, F, λa:A. g(a, x))")
						finiteY := c.TermAs[Complex]("module_sum(complex_add, &0, F, λa:A. g(a, y))")
						c.Show(
							"the triangle inequality, twice",
							ByArith(
								tailX[1],
								tailY[1],
								move,
								complex_abs.AbsSubTriangle.At(sumX, finiteX, sumY),
								complex_abs.AbsSubTriangle.At(finiteX, finiteY, sumY),
								complex_abs.AbsSubComm.At(finiteY, sumY)))
					}))
				b.Take(b.TermAs[Real]("min(&1, r)"))
				b.Show(
					"the radius min(1, r)",
					By(
						b.Have(
							"min(1, r) is positive",
							"&0 < min(&1, r)",
							ByArith(nearFinite[0], real_sup_inf.LessThanMin.At(b.TermAs[Real]("&1"), r, b.TermAs[Real]("&0")))),
						within))
			}))
		arg.Show(
			"both",
			By(summable, continuity))
	}),
})}
