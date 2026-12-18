// lattice_theta.go — Gaussian series over the lattice of a real matrix: Poisson
// summation against the dual lattice, their decay under scaling, and the
// lattice a set of coordinate vectors fills when a dual matrix reads it
// integrally.

package lattice_poisson

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_abs"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_exp"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_field"
	"github.com/euc-ai/xugo/library/proofs/complex/unordered_sum"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_product"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/real/real_exp_log"
	"github.com/euc-ai/xugo/library/proofs/real/real_int"
	"github.com/euc-ai/xugo/library/proofs/real/real_order_ring"
	"github.com/euc-ai/xugo/library/proofs/real/real_ring"
	"github.com/euc-ai/xugo/library/proofs/real/real_sgn_abs"
	"github.com/euc-ai/xugo/library/proofs/real/real_trigonometry"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/vector/determinant"
	"github.com/euc-ai/xugo/library/proofs/vector/matrix"
	"github.com/euc-ai/xugo/library/registry"
)

// PoissonDotSelfNonneg — the form of a vector with itself is nonnegative,
// being a sum of squares.
var PoissonDotSelfNonneg = poissonDotSelfNonnegThm{family.Add(registry.ProofEntry{
	Name: "PoissonDotSelfNonneg",
	Key:  "prop_fd36311916a10a4b",
	Build: family.Theorem("∀n:num. ∀x:(num → real). &0 ≤ poisson_dot(n, x, x)",
		func(a *Argument, n *Expr[Nat], x *Expr[Fun[Nat, Real]]) {
			a.Show(
				"a sum of squares",
				Simp(Fwd(PoissonDotDef)),
				ByArith(real_sum.Nonneg.At(
					a.TermAs[Set[Nat]]("{j:num | j < n}"), a.TermAs[Fun[Nat, Real]]("λj:num. x(j) * x(j)"))))
		}),
})}

// PoissonDotComm — the form is symmetric: its sums agree term by term.
var PoissonDotComm = poissonDotCommThm{family.Add(registry.ProofEntry{
	Name: "PoissonDotComm",
	Key:  "prop_62b04e719ec9995b",
	Build: family.Theorem("∀n:num. ∀x y:(num → real). poisson_dot(n, x, y) = poisson_dot(n, y, x)",
		func(a *Argument, n *Expr[Nat], x, y *Expr[Fun[Nat, Real]]) {
			a.Show(
				"each product commutes",
				Simp(Fwd(PoissonDotDef)),
				By(
					real_sum.CongruenceEverywhere.At(
						a.TermAs[Set[Nat]]("{j:num | j < n}"),
						a.TermAs[Fun[Nat, Real]]("λj:num. x(j) * y(j)"),
						a.TermAs[Fun[Nat, Real]]("λj:num. y(j) * x(j)")),
					a.Have(
						"x_j y_j = y_j x_j",
						"∀j:num. x(j) * y(j) = y(j) * x(j)",
						a.ForEach(func(j *Expr[Nat]) Action { return ByArith() }))))
		}),
})}

// PoissonLinearZero — a matrix sends the origin to the origin: below n each
// coordinate is a form with the zero vector, and from n on the coordinates
// are 0 by definition.
var PoissonLinearZero = poissonLinearZeroThm{family.Add(registry.ProofEntry{
	Name: "PoissonLinearZero",
	Key:  "prop_a82054cc6174492f",
	Build: family.Theorem("∀n:num. ∀M:(num → num → real). "+
		"    poisson_linear(n, M, λj:num. &0) = (λj:num. &0)",
		func(a *Argument, n *Expr[Nat], M *Expr[Fun2[Nat, Nat, Real]]) {
			a.Show(
				"coordinate by coordinate",
				Funext(),
				a.ForEach(func(j *Expr[Nat]) Action {
					return Chain(
						Simp(Fwd(PoissonLinearDef), Fwd(PoissonDotDef), Fwd(real_ring.MulRightZero), Fwd(real_sum.Zero)),
						CondRewrite(),
						Basic())
				}))
		}),
})}

// PoissonGaussianPlain — the Gaussian of widths t with no linear factor is
// the exponential of −π Σ (t_j y_j)²: each factor is an exponential, and a
// product of exponentials is the exponential of the sum.
var PoissonGaussianPlain = poissonGaussianPlainThm{family.Add(registry.ProofEntry{
	Name: "PoissonGaussianPlain",
	Key:  "prop_bd565d4762fd1284",
	Build: family.Theorem("∀n:num. ∀t y:(num → real). "+
		"    poisson_gaussian(n, t, ∅, y) = complex_of_real(exp(-π * Σ_{j<n} (t(j) * y(j)) ^ 2))",
		func(a *Argument, n *Expr[Nat], t, y *Expr[Fun[Nat, Real]]) {
			squares := a.TermAs[Fun[Nat, Real]]("λj:num. -π * (t(j) * y(j)) ^ 2")
			below := a.TermAs[Set[Nat]]("{j:num | j < n}")
			ones := a.Have(
				"each factor of the Gaussian is an exponential",
				"∀j:num. j ∈ {j:num | j < n} ⇒ &1 * exp(-π * (t(j) * y(j)) ^ 2) = exp(-π * (t(j) * y(j)) ^ 2)",
				a.ForEach(func(j *Expr[Nat]) Action { return ByArith() }))
			exponentials := a.Have(
				"a product of exponentials is the exponential of the sum",
				"Π_{j<n} &1 * exp(-π * (t(j) * y(j)) ^ 2) = exp(-π * Σ_{j<n} (t(j) * y(j)) ^ 2)",
				By(
					ones,
					real_product.Congruence.At(
						below,
						a.TermAs[Fun[Nat, Real]]("λj:num. &1 * exp(-π * (t(j) * y(j)) ^ 2)"),
						a.TermAs[Fun[Nat, Real]]("λj:num. exp(-π * (t(j) * y(j)) ^ 2)")),
					num_segment.FiniteBelowStrict.At(n),
					real_exp_log.ProductExp.At(below, squares),
					real_sum.ScalarLeft.At(
						a.TermAs[Real]("-π"),
						a.TermAs[Fun[Nat, Real]]("λj:num. (t(j) * y(j)) ^ 2"),
						below)))
			a.Show(
				"no coordinate carries a linear factor, so the Gaussian is that product",
				Simp(Fwd(PoissonGaussianDef), Fwd(set_basic.NotInEmpty)),
				Simp(Fwd(exponentials)),
				Basic())
		}),
})}

// PoissonDualPlain — the dual Gaussian of widths t with no linear factor,
// times Π t_j, is the exponential of −π Σ (y_j/t_j)²: by induction on the
// number of coordinates, each new width cancelling against its factor.
var PoissonDualPlain = poissonDualPlainThm{family.Add(registry.ProofEntry{
	Name: "PoissonDualPlain",
	Key:  "prop_457e4f411020c07d",
	Build: family.Theorem(Statement{
		Binders:    "∀m:num. ∀t y:(num → real).",
		Hypotheses: []string{"∀j:num. j < m ⇒ &0 < t(j)"},
		Conclusion: "complex_of_real(Π_{j<m} t(j)) * poisson_dual(m, t, ∅, y) = " +
			"complex_of_real(exp(-π * Σ_{j<m} (y(j) / t(j)) ^ 2))",
	}, func(a *Argument, m *Expr[Nat], t, y *Expr[Fun[Nat, Real]]) {
		empty := a.TermAs[Set[Nat]]("∅")
		// The &1 is poisson_dual's COND factor at a coordinate outside ∅.
		regroup := a.Have(
			"four factors regroup",
			"∀p q r s u v:complex. p * q = u ∧ r * s = v ⇒ (p * r) * (q * (&1 * s)) = u * v",
			Derive(func(c *Argument) {
				c.FixAs[Complex]("p")
				c.FixAs[Complex]("q")
				c.FixAs[Complex]("r")
				c.FixAs[Complex]("s")
				u := c.FixAs[Complex]("u")
				c.FixAs[Complex]("v")
				parts := c.Conjuncts(
					c.Assume(),
					"pq = u",
					"rs = v")
				c.Show(
					"(pr)(qs) = (pq)(rs) = uv",
					ByArith(Scaled(c.TermAs[Complex]("r * s"), parts[0]), Scaled(u, parts[1])))
			}))
		a.Induct(m)
		a.Base(
			"no coordinates: both sides are 1",
			func(d *Argument) {
				d.Assume()
				d.Show(
					"the empty product is 1 and the empty sum 0",
					Simp(
						Fwd(PoissonDualDef),
						Fwd(complex_field.ComplexProductBelowClauses),
						Fwd(real_product.BelowClauses),
						Fwd(real_sum.BelowClauses),
						Fwd(real_ring.MulRightZero),
						Fwd(real_exp_log.ExpZero)),
					ByArith())
			})
		a.Step(
			"one more coordinate multiplies both sides by its factor",
			func(d *Argument, ih Fact) {
				positiveUp := d.Assume()
				below := d.Have(
					"the first m widths are positive",
					"∀j:num. j < m ⇒ &0 < t(j)",
					Derive(func(e *Argument) {
						j := e.FixAs[Nat]("j")
						jBelow := e.Assume()
						up := e.Have(
							"j < suc(m)",
							"j < suc(m)",
							ByArith(jBelow))
						e.Show(
							"a width below suc(m)",
							By(up, positiveUp.At(j)))
					}))
				previous := d.Have(
					"the identity below m",
					"complex_of_real(Π_{j<m} t(j)) * poisson_dual(m, t, ∅, y) = "+
						"complex_of_real(exp(-π * Σ_{j<m} (y(j) / t(j)) ^ 2))",
					By(below, ih))
				top := d.Have(
					"m < suc(m)",
					"m < suc(m)",
					ByArith())
				last := d.Have(
					"the new width is positive",
					"&0 < t(m)",
					By(top, positiveUp.At(m)))
				shed := d.Have(
					"the dual Gaussian below suc(m) sheds its last factor",
					"poisson_dual(suc(m), t, ∅, y) = "+
						"poisson_dual(m, t, ∅, y) * "+
						"(COND(m ∈ ∅, -complex_i * complex_of_real(y(m) / t(m)), &1) * "+
						"    complex_of_real(exp(-π * (y(m) / t(m)) ^ 2) / t(m)))",
					By(PoissonDualStep.At(m, t, y, empty), nat_arith.Add1))
				factor := d.Have(
					"the new width cancels against its factor",
					"t(m) * (exp(-π * (y(m) / t(m)) ^ 2) / t(m)) = exp(-π * (y(m) / t(m)) ^ 2)",
					ByArith(last))
				cancel := d.Have(
					"and so it does in ℂ",
					"complex_of_real(t(m)) * complex_of_real(exp(-π * (y(m) / t(m)) ^ 2) / t(m)) = "+
						"complex_of_real(exp(-π * (y(m) / t(m)) ^ 2))",
					Simp(Rev(complex_field.OfRealMul)),
					By(factor))
				exponent := d.Have(
					"the exponential of the longer sum splits",
					"exp(-π * (Σ_{j<m} (y(j) / t(j)) ^ 2 + (y(m) / t(m)) ^ 2)) = "+
						"exp(-π * Σ_{j<m} (y(j) / t(j)) ^ 2) * exp(-π * (y(m) / t(m)) ^ 2)",
					Simp(Rev(real_exp_log.ExpAdd)),
					ByArith())
				d.Show(
					"multiply the identity below m by the new factor",
					Simp(
						Fwd(shed),
						Fwd(set_basic.NotInEmpty),
						Fwd(real_product.BelowClauses),
						Fwd(real_sum.BelowClauses),
						Fwd(exponent),
						Fwd(complex_field.OfRealMul)),
					By(
						previous,
						cancel,
						regroup.At(
							d.TermAs[Complex]("complex_of_real(Π_{j<m} t(j))"),
							d.TermAs[Complex]("poisson_dual(m, t, ∅, y)"),
							d.TermAs[Complex]("complex_of_real(t(m))"),
							d.TermAs[Complex]("complex_of_real(exp(-π * (y(m) / t(m)) ^ 2) / t(m))"),
							d.TermAs[Complex]("complex_of_real(exp(-π * Σ_{j<m} (y(j) / t(j)) ^ 2))"),
							d.TermAs[Complex]("complex_of_real(exp(-π * (y(m) / t(m)) ^ 2))"))))
			})
	}),
})}

// LatticeThetaCongruence — the lattice theta series reads its widths only
// below n: widths that agree there give the same series, term by term.
var LatticeThetaCongruence = latticeThetaCongruenceThm{family.Add(registry.ProofEntry{
	Name: "LatticeThetaCongruence",
	Key:  "prop_72dd47aaffd299a8",
	Build: family.Theorem(Statement{
		Binders:    "∀n:num. ∀M:(num → num → real). ∀s t:(num → real).",
		Hypotheses: []string{"∀j:num. j < n ⇒ s(j) = t(j)"},
		Conclusion: "lattice_theta(n, M, s) = lattice_theta(n, M, t)",
	}, func(
		a *Argument,
		n *Expr[Nat],
		M *Expr[Fun2[Nat, Nat, Real]],
		s, t *Expr[Fun[Nat, Real]],
		agree Fact,
	) {
		terms := a.Have(
			"the terms of the two series agree",
			"(λy:(num → real). complex_of_real(exp(-π * Σ_{j<n} (s(j) * y(j)) ^ 2))) = "+
				"(λy:(num → real). complex_of_real(exp(-π * Σ_{j<n} (t(j) * y(j)) ^ 2)))",
			Funext(),
			Derive(func(c *Argument) {
				c.FixAs[Fun[Nat, Real]]("y")
				squares := c.Have(
					"below n the squares agree",
					"∀j:num. j ∈ {j:num | j < n} ⇒ (s(j) * y(j)) ^ 2 = (t(j) * y(j)) ^ 2",
					Derive(func(d *Argument) {
						j := d.FixAs[Nat]("j")
						jIn := d.Assume()
						d.Show(
							"the widths agree at j",
							ByArith(GroupPremises(jIn, agree.At(j))))
					}))
				c.Show(
					"so do the sums",
					By(
						squares,
						real_sum.Congruence.At(
							c.TermAs[Set[Nat]]("{j:num | j < n}"),
							c.TermAs[Fun[Nat, Real]]("λj:num. (s(j) * y(j)) ^ 2"),
							c.TermAs[Fun[Nat, Real]]("λj:num. (t(j) * y(j)) ^ 2"))))
			}))
		a.Show(
			"the two series have the same terms",
			Unfold(LatticeThetaDef),
			By(terms))
	}),
})}

// GaussianLatticePoisson — Poisson summation for a Gaussian of widths t
// over the lattice of M and its dual lattice, the lattice of N: the theta
// series of N at the inverse widths 1/t_j is |det M|·Π t_j times the theta
// series of M at the widths t_j. It is Gaussian Poisson summation unshifted
// and at the origin, where the phase is 1, the Gaussian is
// exp(−π Σ (t_j y_j)²) (PoissonGaussianPlain), and the dual Gaussian times
// Π t_j is exp(−π Σ (y_j/t_j)²) (PoissonDualPlain).
var GaussianLatticePoisson = gaussianLatticePoissonThm{family.Add(registry.ProofEntry{
	Name: "GaussianLatticePoisson",
	Key:  "prop_a26d368db6af115a",
	Build: family.Theorem(Statement{
		Binders: "∀n:num. ∀M N:(num → num → real). ∀t:(num → real).",
		Hypotheses: []string{
			"determinant(real_ring, n, M) ≠ &0",
			"∀i j:num. i < n ∧ j < n ⇒ poisson_dot(n, M(i), N(j)) = COND(i = j, &1, &0)",
			"∀j:num. j < n ⇒ &0 < t(j)",
		},
		Conclusion: "lattice_theta(n, N, λj:num. &1 / t(j)) = " +
			"complex_of_real(|determinant(real_ring, n, M)| * Π_{j<n} t(j)) * lattice_theta(n, M, t)",
	}, func(
		a *Argument,
		n *Expr[Nat],
		M, N *Expr[Fun2[Nat, Nat, Real]],
		t *Expr[Fun[Nat, Real]],
		nonsingular, dual, positive Fact,
	) {
		origin := a.TermAs[Fun[Nat, Real]]("λj:num. &0")
		empty := a.TermAs[Set[Nat]]("∅")
		summed := a.Have(
			"Poisson summation for the Gaussian of widths t, unshifted and at the origin",
			"unordered_complex_sums(poisson_lattice(n, N), "+
				"    λy:(num → real). "+
				"        poisson_dual(n, t, ∅, λj:num. y(j) - &0) * poisson_phase(n, λj:num. &0, y), "+
				"    complex_of_real(|determinant(real_ring, n, M)|) * "+
				"    poisson_period(n, M, t, ∅, λj:num. &0, λj:num. &0))",
			By(nonsingular, dual, positive, GaussianPoisson.At(n, M, N, t, origin, empty, origin)))

		phase := a.Have(
			"the phase at the origin is 1",
			"∀y:(num → real). poisson_phase(n, λj:num. &0, y) = complex_of_real(&1)",
			Derive(func(c *Argument) {
				c.FixAs[Fun[Nat, Real]]("y")
				flat := c.Have(
					"the origin is orthogonal to y",
					"poisson_dot(n, λj:num. &0, y) = &0",
					Simp(Fwd(PoissonDotDef), Fwd(real_ring.MulLeftZero)),
					By(real_sum.Zero))
				rotation := c.Have(
					"so the phase's exponent is 0",
					"complex_i * complex_of_real(&2 * π * &0) = complex_of_real(&0)",
					ByArith())
				c.Show(
					"and exp(0) = 1",
					Simp(Fwd(PoissonPhaseDef), Fwd(flat), Fwd(rotation)),
					By(complex_exp.ExpZero))
			}))

		latticeN := a.TermAs[Set[Fun[Nat, Real]]]("poisson_lattice(n, N)")
		product := a.TermAs[Complex]("complex_of_real(Π_{j<n} t(j))")
		poissonTerm := a.TermAs[Fun[Fun[Nat, Real], Complex]](
			"λy:(num → real). poisson_dual(n, t, ∅, λj:num. y(j) - &0) * poisson_phase(n, λj:num. &0, y)")
		poissonValue := a.TermAs[Complex](
			"complex_of_real(|determinant(real_ring, n, M)|) * " +
				"poisson_period(n, M, t, ∅, λj:num. &0, λj:num. &0)")
		scaled := a.Have(
			"scale Poisson summation by Π t_j",
			"unordered_complex_sums(poisson_lattice(n, N), "+
				"    λy:(num → real). "+
				"        complex_of_real(Π_{j<n} t(j)) * "+
				"        (poisson_dual(n, t, ∅, λj:num. y(j) - &0) * poisson_phase(n, λj:num. &0, y)), "+
				"    complex_of_real(Π_{j<n} t(j)) * "+
				"    (complex_of_real(|determinant(real_ring, n, M)|) * "+
				"        poisson_period(n, M, t, ∅, λj:num. &0, λj:num. &0)))",
			By(
				summed,
				unordered_sum.SumLinear.At(
					latticeN, poissonTerm, poissonTerm, product, poissonValue, poissonValue)))
		terms := a.Have(
			"the scaled terms are the terms of the dual series",
			Statement{
				Binders:    "∀y:(num → real).",
				Hypotheses: []string{"y ∈ poisson_lattice(n, N)"},
				Conclusion: "complex_of_real(Π_{j<n} t(j)) * " +
					"(poisson_dual(n, t, ∅, λj:num. y(j) - &0) * poisson_phase(n, λj:num. &0, y)) = " +
					"complex_of_real(exp(-π * Σ_{j<n} (&1 / t(j) * y(j)) ^ 2))",
			},
			Derive(func(c *Argument) {
				c.FixAs[Fun[Nat, Real]]("y")
				c.Assume()
				shifted := c.TermAs[Fun[Nat, Real]]("λj:num. y(j) - &0")
				coordinatewise := c.Simplified(
					GroupPremises(positive, PoissonDualPlain.At(n, t, shifted)),
					Fwd(real_ring.SubRightZero))
				inverse := c.Have(
					"y_j/t_j is y_j scaled by 1/t_j",
					"Σ_{j<n} (y(j) / t(j)) ^ 2 = Σ_{j<n} (&1 / t(j) * y(j)) ^ 2",
					By(
						c.Have(
							"term by term",
							"∀j:num. (y(j) / t(j)) ^ 2 = (&1 / t(j) * y(j)) ^ 2",
							c.ForEach(func(j *Expr[Nat]) Action { return ByArith() })),
						real_sum.CongruenceEverywhere.At(
							c.TermAs[Set[Nat]]("{j:num | j < n}"),
							c.TermAs[Fun[Nat, Real]]("λj:num. (y(j) / t(j)) ^ 2"),
							c.TermAs[Fun[Nat, Real]]("λj:num. (&1 / t(j) * y(j)) ^ 2"))))
				c.Show(
					"Π t_j times the dual Gaussian is the term, and the phase is 1",
					Simp(Fwd(real_ring.SubRightZero), Fwd(phase)),
					ByArith(coordinatewise, inverse))
			}))
		dualSeries := a.TermAs[Fun[Fun[Nat, Real], Complex]](
			"λy:(num → real). complex_of_real(exp(-π * Σ_{j<n} (&1 / t(j) * y(j)) ^ 2))")
		scaledTerm := a.TermAs[Fun[Fun[Nat, Real], Complex]](
			"λy:(num → real). " +
				"    complex_of_real(Π_{j<n} t(j)) * " +
				"    (poisson_dual(n, t, ∅, λj:num. y(j) - &0) * poisson_phase(n, λj:num. &0, y))")
		scaledValue := a.TermAs[Complex](
			"complex_of_real(Π_{j<n} t(j)) * " +
				"(complex_of_real(|determinant(real_ring, n, M)|) * " +
				"    poisson_period(n, M, t, ∅, λj:num. &0, λj:num. &0))")
		dualSum := a.Have(
			"so the dual series sums to Π t_j·|det M| times the periodization at the origin",
			"unordered_complex_sums(poisson_lattice(n, N), "+
				"    λy:(num → real). complex_of_real(exp(-π * Σ_{j<n} (&1 / t(j) * y(j)) ^ 2)), "+
				"    complex_of_real(Π_{j<n} t(j)) * "+
				"    (complex_of_real(|determinant(real_ring, n, M)|) * "+
				"        poisson_period(n, M, t, ∅, λj:num. &0, λj:num. &0)))",
			By(scaled, terms, unordered_sum.SumsEqOn.At(latticeN, scaledTerm, dualSeries, scaledValue)))
		period := a.Have(
			"the periodization at the origin is the Gaussian series over the lattice of M",
			"poisson_period(n, M, t, ∅, λj:num. &0, λj:num. &0) = "+
				"unordered_complex_sum(poisson_lattice(n, M), "+
				"    λy:(num → real). complex_of_real(exp(-π * Σ_{j<n} (t(j) * y(j)) ^ 2)))",
			Simp(
				Fwd(PoissonPeriodDef),
				Fwd(real_ring.AddRightId),
				Fwd(phase),
				Fwd(PoissonGaussianPlain),
				Rev(complex_field.OfRealMul),
				Fwd(real_ring.MulRightId)),
			Refl())
		a.Show(
			"the dual series is its sum",
			Simp(Fwd(LatticeThetaDef), Fwd(complex_field.OfRealMul)),
			ByArith(unordered_sum.SumIsLimit.At(latticeN, dualSeries, scaledValue), dualSum, period))
	}),
})}

// LatticeThetaDecay — the Gaussian series of the lattice of M, every width at
// least δ and the widths scaled by a ≥ 1, exceeds its term 1 at the origin by
// at most C·exp(−d a²), with C and d depending only on the lattice and δ. A
// nonzero lattice point y = Mm has 1 ≤ |m|² ≤ S|y|², S the squared size of
// the columns of the dual matrix N, so its term is at most
// exp(−(πδ²/2)|y|²)·exp(−d a²) with d = πδ²/(2(1 + S)), and the first factors
// sum to at most C over every finite set of lattice points.
var LatticeThetaDecay = latticeThetaDecayThm{family.Add(registry.ProofEntry{
	Name: "LatticeThetaDecay",
	Key:  "prop_ac1cb3911cb50d56",
	Build: family.Theorem(Statement{
		Binders: "∀n:num. ∀M N:(num → num → real). ∀δ:real.",
		Hypotheses: []string{
			"determinant(real_ring, n, M) ≠ &0",
			"∀i j:num. i < n ∧ j < n ⇒ poisson_dot(n, M(i), N(j)) = COND(i = j, &1, &0)",
			"&0 < δ",
		},
		Conclusion: "∃C d:real. " +
			"    &0 < d ∧ " +
			"    (∀a:real. ∀τ:(num → real). " +
			"        &1 ≤ a ∧ (∀j:num. j < n ⇒ δ ≤ τ(j)) ⇒ " +
			"        |lattice_theta(n, M, λj:num. a * τ(j)) - &1| ≤ C * exp(-d * a ^ 2))",
		Abbrev: Abbrev{
			{Name: "spread", Text: "Σ_{i<n} poisson_dot(n, transpose(N, i), transpose(N, i))"},
			{Name: "rate", Text: "π * δ ^ 2 / &2"},
			{Name: "decay", Text: "π * δ ^ 2 / (&2 * (&1 + «spread»))"},
			{Name: "bound", Text: "(&2 / (&1 - exp(-«decay»))) ^ n"},
			{Name: "term", Text: "λy:(num → real). " +
				"    exp(-π * Σ_{j<n} (a * τ(j) * y(j)) ^ 2) - COND(y = (λj:num. &0), &1, &0)"},
			{Name: "excess", Text: "λy:(num → real). complex_of_real(«term»(y))"},
		},
	}, func(
		arg *Argument,
		n *Expr[Nat],
		M, N *Expr[Fun2[Nat, Nat, Real]],
		δ *Expr[Real],
		nonsingular, dual, positive Fact,
	) {
		coordinates := arg.TermAs[Set[Nat]]("{j:num | j < n}")
		lattice := arg.TermAs[Set[Fun[Nat, Real]]]("poisson_lattice(n, M)")
		origin := arg.TermAs[Fun[Nat, Real]]("λj:num. &0")
		dualRows := arg.Simplified(dual, Fwd(PoissonDotDef))
		columns := arg.Have(
			"the columns of M and of N are dual as well",
			"∀k l:num. k < n ∧ l < n ⇒ poisson_dot(n, transpose(M, k), transpose(N, l)) = COND(k = l, &1, &0)",
			Derive(func(b *Argument) {
				k := b.FixAs[Nat]("k")
				l := b.FixAs[Nat]("l")
				below := b.Assume()
				b.Show(
					"an invertible matrix is a two-sided inverse",
					Simp(Fwd(PoissonDotDef), Fwd(matrix.TransposeDef)),
					By(nonsingular, dualRows, below, determinant.DualColumns.At(n, M, N, k, l)))
			}))
		spread := arg.Have(
			"so the sum S of the squared columns of N is nonnegative",
			"&0 ≤ «spread»",
			By(
				PoissonDotSelfNonneg,
				real_sum.Nonneg.At(
					arg.TermAs[Set[Nat]]("{i:num | i < n}"),
					arg.TermAs[Fun[Nat, Real]]("λi:num. poisson_dot(n, transpose(N, i), transpose(N, i))"))))
		far := arg.Have(
			"a nonzero lattice point y has (1 + S)|y|² ≥ 1",
			Statement{
				Binders: "∀y:(num → real).",
				Hypotheses: []string{
					"y ∈ poisson_lattice(n, M)",
					"y ≠ (λj:num. &0)",
				},
				Conclusion: "&1 ≤ (&1 + «spread») * poisson_dot(n, y, y)",
			},
			Derive(func(b *Argument) {
				b.FixAs[Fun[Nat, Real]]("y")
				parts := b.Conjuncts(
					b.Assume(),
					"y is a lattice point",
					"y is not the origin")
				_, lParts := b.UnpackAs[Fun[Nat, Int]](
					b.Simplified(parts[0], Fwd(PoissonLatticeDef), Fwd(set_basic.InImage)),
					"l")
				coords := b.Conjuncts(
					lParts,
					"y = Ml",
					"l is an index vector")
				m := b.TermAs[Fun[Nat, Real]]("λj:num. real_of_int(l(j))")
				vanish := b.Have(
					"l vanishes from n on, and so does its reading",
					"∀j:num. n ≤ j ⇒ real_of_int(l(j)) = &0",
					BySets(coords[1], PoissonIndicesZeroTail.At(n), real_int.OfNumBridge.At(b.TermAs[Nat]("0"))))
				someCoordinate := b.Have(
					"since y is not the origin, neither is l below n",
					"∃i:num. i < n ∧ real_of_int(l(i)) ≠ &0",
					Derive(func(c *Argument) {
						none := c.SupposeNot()
						zero := c.Have(
							"else the reading of l is the origin",
							"(λj:num. real_of_int(l(j))) = (λj:num. &0)",
							Funext(),
							Derive(func(d *Argument) {
								j := d.FixAs[Nat]("j")
								d.Cases(d.Term("j < n"))
								d.When(
									"below n by the supposition",
									func(e *Argument, below Fact) {
										e.Show(
											"real_of_int(l(j)) = 0",
											By(below, none))
									})
								d.Otherwise(
									"from n on l vanishes",
									func(e *Argument, above Fact) {
										e.Show(
											"real_of_int(l(j)) = 0",
											By(above, nat_order.NotLessThan, vanish.At(j)))
									})
							}))
						c.Show(
							"and then y = M0 is the origin",
							By(Normalized, parts[1], coords[0], zero, PoissonLinearZero.At(n, M)))
					}))
				i, iParts := b.UnpackAs[Nat](someCoordinate, "i")
				iBits := b.Conjuncts(
					iParts,
					"i < n",
					"l(i) ≠ 0")
				mi := b.TermAs[Real]("real_of_int(l(i))")
				one := b.Have(
					"the nonzero integer l(i) has square at least 1",
					"&1 ≤ real_of_int(l(i)) * real_of_int(l(i))",
					By(
						iBits[1],
						real_int.RepresentativeIsInteger.At(b.TermAs[Int]("l(i)")),
						real_int.IntegerSquareAtLeastOne.At(mi)))
				squaresOfM := b.TermAs[Fun[Nat, Real]]("λj:num. real_of_int(l(j)) * real_of_int(l(j))")
				length := b.TermAs[Real]("poisson_dot(n, λj:num. real_of_int(l(j)), λj:num. real_of_int(l(j)))")
				term := b.Have(
					"l(i)² is one of the squares summing to |l|²",
					"real_of_int(l(i)) * real_of_int(l(i)) ≤ "+
						"poisson_dot(n, λj:num. real_of_int(l(j)), λj:num. real_of_int(l(j)))",
					By(
						iBits[0],
						b.Have(
							"the squares are nonnegative",
							"∀j:num. j ∈ {j:num | j < n} ⇒ &0 ≤ real_of_int(l(j)) * real_of_int(l(j))",
							b.ForEach(func(j *Expr[Nat]) Action { return ByArith() })),
						num_segment.FiniteBelowStrict.At(n),
						PoissonDotDef.At(n, m, m),
						real_order_ring.LessEqRefl.At(length),
						real_sum.TermBound.At(coordinates, squaresOfM, length, i)))
				image := b.TermAs[Fun[Nat, Real]]("poisson_linear(n, M, λj:num. real_of_int(l(j)))")
				b.Show(
					"1 ≤ |l|² ≤ S|Ml|², and |Ml|² ≥ 0",
					coords[0].Rw(),
					ByArith(
						one,
						term,
						PoissonDotSelfNonneg.At(n, image),
						GroupPremises(columns, LatticeStretch.At(n, M, N, m))))
			}))
		originIn := arg.Have(
			"the origin is a lattice point, M0 = 0",
			"(λj:num. &0) ∈ poisson_lattice(n, M)",
			Simp(Fwd(PoissonLatticeDef), Fwd(set_basic.InImage)),
			Derive(func(b *Argument) {
				b.Take(b.Term("λj:num. int_of_num(0)"))
				b.Show(
					"0 is an index vector, read as the origin",
					BySets(
						PoissonLinearZero.At(n, M),
						PoissonIndicesZeroTail.At(n),
						real_int.OfNumBridge.At(b.TermAs[Nat]("0"))))
			}))
		one := arg.TermAs[Real]("&1")
		pi := arg.TermAs[Real]("π")
		rate := arg.TermAs[Real]("«rate»")
		decay := arg.TermAs[Real]("«decay»")
		bound := arg.TermAs[Real]("«bound»")
		arg.Take(bound)
		arg.Take(decay)
		piPositive := arg.Conjuncts(
			real_trigonometry.PiBounds,
			"π is positive",
			"π is below 4")[0]
		decayPositive := arg.Have(
			"d = πδ²/(2(1 + S)) is positive",
			"&0 < «decay»",
			ByArith(positive, spread, piPositive))
		ratePositive := arg.Have(
			"and so is πδ²/2",
			"&0 < «rate»",
			ByArith(positive, piPositive))
		rateOver := arg.Have(
			"πδ²/2 over 1 + S is d",
			"«rate» / (&1 + «spread») = «decay»",
			ByArith(spread))
		estimate := arg.Have(
			"the estimate, for a ≥ 1 and widths at least δ",
			Statement{
				Binders: "∀a:real. ∀τ:(num → real).",
				Hypotheses: []string{
					"&1 ≤ a",
					"∀j:num. j < n ⇒ δ ≤ τ(j)",
				},
				Conclusion: "|lattice_theta(n, M, λj:num. a * τ(j)) - &1| ≤ «bound» * exp(-«decay» * a ^ 2)",
			},
			Derive(func(b *Argument) {
				scale := b.FixAs[Real]("a")
				b.FixAs[Fun[Nat, Real]]("τ")
				parts := b.Conjuncts(
					b.Assume(),
					"a ≥ 1",
					"every width is at least δ")
				scaleSquare := b.TermAs[Real]("a ^ 2")
				aNonneg := b.Have(
					"a ≥ 0",
					"&0 ≤ a",
					ByArith(parts[0]))
				aSquare := b.Have(
					"a² ≥ 1",
					"&1 ≤ a ^ 2",
					ByArith(parts[0], aNonneg, real_order_ring.LessEqMulRight.At(one, scale, scale)))
				ageing := b.TermAs[Real]("-«decay» * a ^ 2")
				pointwise := b.Have(
					"each term less its value at the origin is at most exp(−(πδ²/2)|y|²)·exp(−d a²)",
					Statement{
						Binders:    "∀y:(num → real).",
						Hypotheses: []string{"y ∈ poisson_lattice(n, M)"},
						Conclusion: "|«term»(y)| ≤ exp(-«rate» * poisson_dot(n, y, y)) * exp(-«decay» * a ^ 2)",
					},
					Derive(func(c *Argument) {
						y := c.FixAs[Fun[Nat, Real]]("y")
						yIn := c.Assume()
						sizes := c.TermAs[Real]("-«rate» * poisson_dot(n, y, y)")
						factors := c.Have(
							"both factors are positive",
							"&0 < exp(-«rate» * poisson_dot(n, y, y)) ∧ &0 < exp(-«decay» * a ^ 2)",
							By(real_exp_log.ExpPositive.At(sizes), real_exp_log.ExpPositive.At(ageing)))
						c.Cases(c.Term("y = (λj:num. &0)"))
						c.When(
							"at the origin the term is 1 and the difference 0",
							func(d *Argument, atOrigin Fact) {
								flat := d.Have(
									"the squares vanish at the origin",
									"Σ_{j<n} (a * τ(j) * &0) ^ 2 = &0",
									By(
										d.Have(
											"each square is 0",
											"∀j:num. j ∈ {j:num | j < n} ⇒ (a * τ(j) * &0) ^ 2 = &0",
											d.ForEach(func(j *Expr[Nat]) Action { return ByArith() })),
										real_sum.EqZero.At(coordinates, d.TermAs[Fun[Nat, Real]]("λj:num. (a * τ(j) * &0) ^ 2"))))
								d.Show(
									"|1 − 1| = 0",
									atOrigin.Rw(),
									Simp(Fwd(flat), Fwd(real_ring.MulRightZero), Fwd(real_exp_log.ExpZero)),
									ByArith(factors, real_sgn_abs.AbsVanishes.At(d.TermAs[Real]("&1 - &1"))))
							})
						c.Otherwise(
							"away from the origin the term is at most the bound",
							func(d *Argument, away Fact) {
								spike := d.Have(
									"the correction vanishes",
									"COND(y = (λj:num. &0), &1, &0) = &0",
									CondRewrite(),
									By(away))
								termwise := d.Have(
									"each square is at least a²δ²y_j²",
									"∀j:num. j ∈ {j:num | j < n} ⇒ a ^ 2 * δ ^ 2 * (y(j) * y(j)) ≤ (a * τ(j) * y(j)) ^ 2",
									Derive(func(e *Argument) {
										j := e.FixAs[Nat]("j")
										jIn := e.Assume()
										wide := e.Have(
											"δ ≤ τ_j",
											"δ ≤ τ(j)",
											By(jIn, parts[1].At(j)))
										signs := e.Have(
											"δ, τ_j and a²y_j² are nonnegative",
											"&0 ≤ δ ∧ &0 ≤ τ(j) ∧ &0 ≤ a ^ 2 * (y(j) * y(j))",
											ByArith(positive, wide))
										tj := e.TermAs[Real]("τ(j)")
										e.Show(
											"δ² ≤ τ_j², scaled by a²y_j²",
											ByArith(
												wide,
												GroupPremises(signs, real_order_ring.LessEqMulRight.At(δ, tj, δ)),
												GroupPremises(signs, real_order_ring.LessEqMulLeft.At(tj, δ, tj)),
												GroupPremises(
													signs,
													real_order_ring.LessEqMulLeft.At(
														e.TermAs[Real]("a ^ 2 * (y(j) * y(j))"),
														e.TermAs[Real]("δ * δ"),
														e.TermAs[Real]("τ(j) * τ(j)")))))
									}))
								weighted := d.TermAs[Real]("Σ_{j<n} (a * τ(j) * y(j)) ^ 2")
								length := d.TermAs[Real]("poisson_dot(n, y, y)")
								lower := d.Have(
									"so a²δ²|y|² ≤ Σ (a τ_j y_j)²",
									"a ^ 2 * δ ^ 2 * poisson_dot(n, y, y) ≤ Σ_{j<n} (a * τ(j) * y(j)) ^ 2",
									ByArith(
										GroupPremises(
											termwise,
											num_segment.FiniteBelowStrict.At(n),
											real_sum.Monotone.At(
												coordinates,
												d.TermAs[Fun[Nat, Real]]("λj:num. a ^ 2 * δ ^ 2 * (y(j) * y(j))"),
												d.TermAs[Fun[Nat, Real]]("λj:num. (a * τ(j) * y(j)) ^ 2"))),
										real_sum.ScalarLeft.At(
											d.TermAs[Real]("a ^ 2 * δ ^ 2"),
											d.TermAs[Fun[Nat, Real]]("λj:num. y(j) * y(j)"),
											coordinates),
										PoissonDotDef.At(n, y, y)))
								farY := d.Have(
									"y is not the origin, so (1 + S)|y|² ≥ 1",
									"&1 ≤ (&1 + «spread») * poisson_dot(n, y, y)",
									By(yIn, away, far.At(y)))
								nonneg := d.Have(
									"π, πδ²/2, a² and |y|² are nonnegative",
									"&0 ≤ π ∧ &0 ≤ «rate» ∧ &0 ≤ a ^ 2 ∧ &0 ≤ poisson_dot(n, y, y)",
									ByArith(piPositive, ratePositive, aSquare, PoissonDotSelfNonneg.At(n, y)))
								scaledSize := d.TermAs[Real]("a ^ 2 * poisson_dot(n, y, y)")
								weightedBound := d.Have(
									"π a²δ²|y|² ≤ π Σ (a τ_j y_j)²",
									"π * (a ^ 2 * δ ^ 2 * poisson_dot(n, y, y)) ≤ π * Σ_{j<n} (a * τ(j) * y(j)) ^ 2",
									By(
										lower,
										GroupPremises(
											nonneg,
											real_order_ring.LessEqMulLeft.At(
												pi,
												d.TermAs[Real]("a ^ 2 * δ ^ 2 * poisson_dot(n, y, y)"),
												weighted))))
								growing := d.Have(
									"(πδ²/2)|y|² ≤ (πδ²/2) a²|y|², a² being at least 1",
									"«rate» * poisson_dot(n, y, y) ≤ «rate» * (a ^ 2 * poisson_dot(n, y, y))",
									By(
										nonneg,
										d.Have(
											"|y|² ≤ a²|y|²",
											"poisson_dot(n, y, y) ≤ a ^ 2 * poisson_dot(n, y, y)",
											ByArith(
												aSquare,
												GroupPremises(nonneg, real_order_ring.LessEqMulRight.At(one, scaleSquare, length)))),
										real_order_ring.LessEqMulLeft.At(rate, length, scaledSize)))
								shrinking := d.TermAs[Real]("a ^ 2 / (&1 + «spread»)")
								separated := d.Have(
									"(πδ²/2) a²/(1 + S) ≤ (πδ²/2) a²|y|², y being far from the origin",
									"«rate» * (a ^ 2 / (&1 + «spread»)) ≤ «rate» * (a ^ 2 * poisson_dot(n, y, y))",
									By(
										nonneg,
										d.Have(
											"a²/(1 + S) ≤ a²|y|²",
											"a ^ 2 / (&1 + «spread») ≤ a ^ 2 * poisson_dot(n, y, y)",
											ByArith(
												spread,
												GroupPremises(
													nonneg,
													real_order_ring.LessEqMulLeft.At(
														scaleSquare,
														one,
														d.TermAs[Real]("(&1 + «spread») * poisson_dot(n, y, y)"))),
												farY)),
										real_order_ring.LessEqMulLeft.At(rate, shrinking, scaledSize)))
								exponent := d.Have(
									"so the exponent is at most −(πδ²/2)|y|² − d a²",
									"-π * Σ_{j<n} (a * τ(j) * y(j)) ^ 2 ≤ -«rate» * poisson_dot(n, y, y) + -«decay» * a ^ 2",
									ByArith(weightedBound, growing, separated, spread))
								decayed := d.Have(
									"and the exponential is increasing",
									"exp(-π * Σ_{j<n} (a * τ(j) * y(j)) ^ 2) ≤ "+
										"exp(-«rate» * poisson_dot(n, y, y)) * exp(-«decay» * a ^ 2)",
									ByArith(
										exponent,
										real_exp_log.ExpAdd.At(sizes, ageing),
										real_exp_log.ExpLessIff.At(
											d.TermAs[Real]("-«rate» * poisson_dot(n, y, y) + -«decay» * a ^ 2"),
											d.TermAs[Real]("-π * Σ_{j<n} (a * τ(j) * y(j)) ^ 2"))))
								d.Show(
									"the term is positive, so it is its own size",
									spike.Rw(),
									ByArith(
										decayed,
										real_exp_log.ExpPositive.At(d.TermAs[Real]("-π * Σ_{j<n} (a * τ(j) * y(j)) ^ 2")),
										real_sgn_abs.AbsFixedIffNonneg.At(d.TermAs[Real]("exp(-π * Σ_{j<n} (a * τ(j) * y(j)) ^ 2) - &0"))))
							})
					}))
				smallness := b.TermAs[Real]("«bound» * exp(-«decay» * a ^ 2)")
				excess := b.TermAs[Fun[Fun[Nat, Real], Complex]](
					"«excess»")
				spikeAt := b.TermAs[Fun[Fun[Nat, Real], Complex]](
					"λy:(num → real). complex_of_real(COND(y = (λj:num. &0), &1, &0))")
				series := b.TermAs[Fun[Fun[Nat, Real], Complex]](
					"λy:(num → real). complex_of_real(exp(-π * Σ_{j<n} (a * τ(j) * y(j)) ^ 2))")
				finiteBound := b.Have(
					"every finite part of the lattice carries at most C·exp(−d a²) of the excess",
					Statement{
						Binders: "∀F:set(num → real).",
						Hypotheses: []string{
							"finite(F)",
							"F ⊆ poisson_lattice(n, M)",
						},
						Conclusion: "Σ_{y∈F} |«excess»(y)| ≤ «bound» * exp(-«decay» * a ^ 2)",
					},
					Derive(func(c *Argument) {
						part := c.FixAs[Set[Fun[Nat, Real]]]("F")
						fParts := c.Conjuncts(
							c.Assume(),
							"F is finite",
							"F lies in the lattice")
						termBound := c.Have(
							"term by term",
							Statement{
								Binders:    "∀y:(num → real).",
								Hypotheses: []string{"y ∈ F"},
								Conclusion: "|«excess»(y)| ≤ exp(-«rate» * poisson_dot(n, y, y)) * exp(-«decay» * a ^ 2)",
							},
							Derive(func(d *Argument) {
								y := d.FixAs[Fun[Nat, Real]]("y")
								yF := d.Assume()
								inLattice := d.Have(
									"y is a lattice point",
									"y ∈ poisson_lattice(n, M)",
									BySets(yF, fParts[1]))
								d.Show(
									"the size of a real number seen in ℂ is its absolute value",
									By(inLattice, pointwise.At(y), complex_abs.AbsOfReal.At(d.TermAs[Real]("«term»(y)"))))
							}))
						envelope := c.TermAs[Fun[Fun[Nat, Real], Real]](
							"λy:(num → real). exp(-«rate» * poisson_dot(n, y, y))")
						c.Show(
							"sum the bounds and factor out exp(−d a²)",
							ByArith(
								GroupPremises(
									fParts[0],
									termBound,
									real_sum.Monotone.At(
										part,
										c.TermAs[Fun[Fun[Nat, Real], Real]](
											"λy:(num → real). |«excess»(y)|"),
										c.TermAs[Fun[Fun[Nat, Real], Real]](
											"λy:(num → real). exp(-«rate» * poisson_dot(n, y, y)) * exp(-«decay» * a ^ 2)"))),
								real_sum.ScalarRight.At(c.TermAs[Real]("exp(-«decay» * a ^ 2)"), envelope, part),
								c.Have(
									"the Gaussian terms exp(−(πδ²/2)|y|²) over F sum to at most C",
									"Σ_{y∈F} exp(-«rate» * poisson_dot(n, y, y)) ≤ «bound»",
									By(
										rateOver,
										GroupPremises(
											columns,
											ratePositive,
											fParts[0],
											fParts[1],
											LatticeGaussianSum.At(n, M, N, rate, part)))),
								real_exp_log.ExpPositive.At(ageing),
								real_order_ring.LessEqMulRight.At(
									c.TermAs[Real]("Σ_{y∈F} exp(-«rate» * poisson_dot(n, y, y))"),
									bound,
									c.TermAs[Real]("exp(-«decay» * a ^ 2)"))))
					}))
				absolute := b.Conjuncts(
					GroupPremises(finiteBound, unordered_sum.SumAbsolute.At(lattice, excess, smallness)),
					"the excess is summable",
					"and its sum has size at most C·exp(−d a²)")
				spikeValue := b.TermAs[Complex]("complex_of_real(COND((λj:num. &0) = (λj:num. &0), &1, &0))")
				excessSum := b.TermAs[Complex](
					"unordered_complex_sum(poisson_lattice(n, M), «excess»)")
				single := b.Have(
					"the correction sums to its value at the origin",
					"unordered_complex_sums(poisson_lattice(n, M), "+
						"    λy:(num → real). complex_of_real(COND(y = (λj:num. &0), &1, &0)), "+
						"    complex_of_real(COND((λj:num. &0) = (λj:num. &0), &1, &0)))",
					By(
						originIn,
						b.Have(
							"it vanishes off the origin",
							Statement{
								Binders: "∀k:(num → real).",
								Hypotheses: []string{
									"k ∈ poisson_lattice(n, M)",
									"k ≠ (λj:num. &0)",
								},
								Conclusion: "complex_of_real(COND(k = (λj:num. &0), &1, &0)) = complex_of_real(&0)",
							},
							Derive(func(c *Argument) {
								c.FixAs[Fun[Nat, Real]]("k")
								kParts := c.Conjuncts(
									c.Assume(),
									"k is a lattice point",
									"k is not the origin")
								c.Show(
									"the condition fails",
									CondRewrite(),
									By(kParts[1]))
							})),
						unordered_sum.SumsSingle.At(lattice, spikeAt, origin)))
				together := b.Have(
					"so the excess and the correction together sum to the excess's sum plus that value",
					"unordered_complex_sums(poisson_lattice(n, M), "+
						"    λy:(num → real). «excess»(y) + complex_of_real(COND(y = (λj:num. &0), &1, &0)), "+
						"    unordered_complex_sum(poisson_lattice(n, M), «excess») + "+
						"    complex_of_real(COND((λj:num. &0) = (λj:num. &0), &1, &0)))",
					By(
						absolute[0],
						single,
						unordered_sum.SumLinear.At(
							lattice, excess, spikeAt, b.TermAs[Complex]("&1"), excessSum, spikeValue)))
				restored := b.TermAs[Fun[Fun[Nat, Real], Complex]](
					"λy:(num → real). «excess»(y) + complex_of_real(COND(y = (λj:num. &0), &1, &0))")
				total := b.TermAs[Complex](
					"unordered_complex_sum(poisson_lattice(n, M), «excess») + " +
						"complex_of_real(COND((λj:num. &0) = (λj:num. &0), &1, &0))")
				seriesSums := b.Have(
					"the excess plus the correction is the Gaussian term",
					"unordered_complex_sums(poisson_lattice(n, M), "+
						"    λy:(num → real). complex_of_real(exp(-π * Σ_{j<n} (a * τ(j) * y(j)) ^ 2)), "+
						"    unordered_complex_sum(poisson_lattice(n, M), «excess») + "+
						"    complex_of_real(COND((λj:num. &0) = (λj:num. &0), &1, &0)))",
					By(
						together,
						b.Have(
							"term by term",
							Statement{
								Binders:    "∀y:(num → real).",
								Hypotheses: []string{"y ∈ poisson_lattice(n, M)"},
								Conclusion: "«excess»(y) + complex_of_real(COND(y = (λj:num. &0), &1, &0)) = " +
									"complex_of_real(exp(-π * Σ_{j<n} (a * τ(j) * y(j)) ^ 2))",
							},
							Derive(func(c *Argument) {
								c.FixAs[Fun[Nat, Real]]("y")
								c.Assume()
								c.Show(
									"subtract and add back",
									Simp(Fwd(complex_field.OfRealSub)),
									ByArith())
							})),
						unordered_sum.SumsEqOn.At(lattice, restored, series, total)))
				originOne := b.Have(
					"the correction is 1 at the origin",
					"complex_of_real(COND((λj:num. &0) = (λj:num. &0), &1, &0)) = &1",
					CondRewrite(),
					Basic())
				difference := b.Have(
					"so the Gaussian series less 1 is the excess's sum",
					"lattice_theta(n, M, λj:num. a * τ(j)) - &1 = "+
						"unordered_complex_sum(poisson_lattice(n, M), «excess»)",
					Simp(Fwd(LatticeThetaDef)),
					ByArith(unordered_sum.SumIsLimit.At(lattice, series, total), seriesSums, originOne))
				b.Show(
					"whose size is at most C·exp(−d a²)",
					difference.Rw(),
					By(absolute[1]))
			}))
		arg.Show(
			"d is positive and the estimate holds",
			By(decayPositive, estimate))
	}),
})}

// IntegralCoordinatesLattice — for square matrices M and T with MT = 1, a set
// Λ read by coordinates χ that vanish beyond n, whose readings are carried by
// T to integer vectors and which attains every integer combination of the
// columns of M, is carried onto the lattice of M. A reading χ(x) is M(Tχ(x)),
// an integer combination of the columns of M, and every such combination is
// attained.
var IntegralCoordinatesLattice = integralCoordinatesLatticeThm{family.Add(registry.ProofEntry{
	Name: "IntegralCoordinatesLattice",
	Key:  "prop_d2e910166b377028",
	Build: family.Theorem(Statement{
		Binders: "∀n:num. ∀M T:(num → num → real). ∀Λ:set(A). ∀χ:(A → num → real).",
		Hypotheses: []string{
			"∀i l:num. i < n ∧ l < n ⇒ poisson_dot(n, M(i), λj:num. T(j, l)) = COND(i = l, &1, &0)",
			"∀x:A. ∀j:num. x ∈ Λ ∧ j < n ⇒ ∃z:int. poisson_dot(n, T(j), χ(x)) = real_of_int(z)",
			"∀k:(num → int). ∃x:A. " +
				"    x ∈ Λ ∧ (∀i:num. i < n ⇒ χ(x, i) = poisson_dot(n, M(i), λj:num. real_of_int(k(j))))",
			"∀x:A. ∀j:num. x ∈ Λ ∧ n ≤ j ⇒ χ(x, j) = &0",
		},
		Conclusion: "image(χ, Λ) = poisson_lattice(n, M)",
	}, func(
		a *Argument,
		n *Expr[Nat],
		M, T *Expr[Fun2[Nat, Nat, Real]],
		Λ *Expr[Set[A]],
		χ *Expr[Fun2[A, Nat, Real]],
		inverseDot, integralDot, attainedDot, vanish Fact,
	) {
		inverse := a.Simplified(inverseDot, Fwd(PoissonDotDef))
		integral := a.Simplified(integralDot, Fwd(PoissonDotDef))
		attained := a.Simplified(attainedDot, Fwd(PoissonDotDef))
		below := a.TermAs[Set[Nat]]("{j:num | j < n}")
		combination := a.Have(
			"a reading that is Mk below n is Mk, χ vanishing beyond n",
			Statement{
				Binders: "∀x:A. ∀k:(num → int).",
				Hypotheses: []string{
					"x ∈ Λ",
					"∀i:num. i < n ⇒ χ(x, i) = Σ_{j<n} M(i, j) * real_of_int(k(j))",
				},
				Conclusion: "χ(x) = poisson_linear(n, M, λj:num. real_of_int(k(j)))",
			},
			Derive(func(c *Argument) {
				x := c.FixAs[A]("x")
				c.FixAs[Fun[Nat, Int]]("k")
				parts := c.Conjuncts(
					c.Assume(),
					"x lies in Λ",
					"χ(x) is Mk below n")
				c.Show(
					"coordinate by coordinate",
					Simp(Fwd(PoissonLinearDef)),
					Funext(),
					Derive(func(e *Argument) {
						i := e.FixAs[Nat]("i")
						e.Cases(e.Term("i < n"))
						e.When(
							"below n, the combination",
							func(f *Argument, inside Fact) {
								f.Show(
									"the dot product is the sum",
									ByArith(
										inside,
										parts[1].At(i),
										PoissonDotDef.At(
											n,
											f.TermAs[Fun[Nat, Real]]("M(i)"),
											f.TermAs[Fun[Nat, Real]]("λj:num. real_of_int(k(j))"))))
							})
						e.Otherwise(
							"beyond n, χ vanishes",
							func(f *Argument, beyond Fact) {
								f.Show(
									"both are 0",
									ByArith(beyond, GroupPremises(parts[0], vanish.At(x, i))))
							})
					}))
			}))
		a.Show(
			"a point of the image is a lattice point and conversely",
			Simp(Fwd(set_basic.Extension), Fwd(PoissonLatticeDef), Fwd(set_basic.InImage)),
			Derive(func(c *Argument) {
				c.FixAs[Fun[Nat, Real]]("y")
				c.Iff()
				c.Forward(
					"χ(x) for x in Λ is M applied to the integer vector Tχ(x)",
					func(d *Argument, reading Fact) {
						x, xParts := d.UnpackAs[A](reading, "x")
						parts := d.Conjuncts(
							xParts,
							"y = χ(x)",
							"x lies in Λ")
						perPoint := d.Have(
							"Tχ(x) has an integer at each index below n, and we take 0 beyond",
							"∀j:num. ∃z:int. (j < n ⇒ Σ_{l<n} T(j, l) * χ(x, l) = real_of_int(z)) ∧ (n ≤ j ⇒ z = &0)",
							Derive(func(e *Argument) {
								j := e.FixAs[Nat]("j")
								e.Cases(e.Term("j < n"))
								e.When(
									"below n, the integer given",
									func(f *Argument, inside Fact) {
										z, value := f.UnpackAs[Int](GroupPremises(parts[1], inside, integral.At(x, j)), "z")
										f.Take(z)
										f.Show(
											"it is the reading of Tχ(x)",
											ByArith(inside, value))
									})
								e.Otherwise(
									"beyond n, 0",
									func(f *Argument, beyond Fact) {
										f.Take(f.TermAs[Int]("&0"))
										f.Show(
											"j is not below n",
											ByArith(beyond))
									})
							}))
						k, kParts := d.ObtainAs[Fun[Nat, Int]](
							"so Tχ(x) is an integer vector k vanishing beyond n",
							"∃k:(num → int). ∀j:num. "+
								"    (j < n ⇒ Σ_{l<n} T(j, l) * χ(x, l) = real_of_int(k(j))) ∧ (n ≤ j ⇒ k(j) = &0)",
							By(perPoint))
						expansion := d.Have(
							"below n, χ(x) = M(Tχ(x)) = (MT)χ(x)",
							"∀i:num. i < n ⇒ χ(x, i) = Σ_{j<n} M(i, j) * real_of_int(k(j))",
							Derive(func(e *Argument) {
								i := e.FixAs[Nat]("i")
								inside := e.Assume()
								expand := e.Have(
									"each k(j) is the j-th reading of Tχ(x)",
									"∀j:num. j ∈ {j:num | j < n} ⇒ M(i, j) * real_of_int(k(j)) = Σ_{l<n} M(i, j) * T(j, l) * χ(x, l)",
									Derive(func(f *Argument) {
										j := f.FixAs[Nat]("j")
										jIn := f.Assume()
										f.Show(
											"draw M(i, j) into the sum",
											ByArith(
												jIn,
												kParts.At(j),
												real_sum.ScalarLeft.At(
													f.TermAs[Real]("M(i, j)"),
													f.TermAs[Fun[Nat, Real]]("λl:num. T(j, l) * χ(x, l)"),
													below),
												real_sum.CongruenceEverywhere.At(
													below,
													f.TermAs[Fun[Nat, Real]]("λl:num. M(i, j) * (T(j, l) * χ(x, l))"),
													f.TermAs[Fun[Nat, Real]]("λl:num. M(i, j) * T(j, l) * χ(x, l)")),
												f.Have(
													"regroup each term",
													"∀l:num. M(i, j) * (T(j, l) * χ(x, l)) = M(i, j) * T(j, l) * χ(x, l)",
													f.ForEach(func(l *Expr[Nat]) Action { return ByArith() }))))
									}))
								collapse := e.Have(
									"MT = 1, so the l-th term is χ(x, i) at l = i and 0 elsewhere",
									"∀l:num. l ∈ {j:num | j < n} ⇒ Σ_{j<n} M(i, j) * T(j, l) * χ(x, l) = COND(l = i, χ(x, i), &0)",
									Derive(func(f *Argument) {
										l := f.FixAs[Nat]("l")
										lIn := f.Assume()
										f.Show(
											"draw χ(x, l) out of the sum",
											ByArith(
												lIn,
												inside,
												inverse.At(i, l),
												real_sum.ScalarRight.At(
													f.TermAs[Real]("χ(x, l)"),
													f.TermAs[Fun[Nat, Real]]("λj:num. M(i, j) * T(j, l)"),
													below)))
									}))
								swapped := e.Have(
									"swap the two sums",
									"Σ_{j<n} Σ_{l<n} M(i, j) * T(j, l) * χ(x, l) = Σ_{l<n} Σ_{j<n} M(i, j) * T(j, l) * χ(x, l)",
									By(
										num_segment.FiniteBelowStrict,
										real_sum.Swap.At(
											below,
											below,
											e.TermAs[Fun2[Nat, Nat, Real]]("λj l:num. M(i, j) * T(j, l) * χ(x, l)"))))
								e.Show(
									"only the term l = i survives",
									ByArith(
										inside,
										swapped,
										expand,
										collapse,
										real_sum.Congruence.At(
											below,
											e.TermAs[Fun[Nat, Real]]("λj:num. M(i, j) * real_of_int(k(j))"),
											e.TermAs[Fun[Nat, Real]]("λj:num. Σ_{l<n} M(i, j) * T(j, l) * χ(x, l)")),
										real_sum.Congruence.At(
											below,
											e.TermAs[Fun[Nat, Real]]("λl:num. Σ_{j<n} M(i, j) * T(j, l) * χ(x, l)"),
											e.TermAs[Fun[Nat, Real]]("λl:num. COND(l = i, χ(x, i), &0)")),
										real_sum.Delta.At(e.TermAs[Real]("χ(x, i)"), below, i)))
							}))
						d.Take(k)
						d.Show(
							"k is an index and y = Mk",
							Simp(Fwd(PoissonIndicesZeroTail)),
							By(parts[0], kParts, parts[1], expansion, combination.At(x, k)))
					})
				c.Backward(
					"an integer combination of the columns of M is attained in Λ",
					func(d *Argument, point Fact) {
						k, kParts := d.UnpackAs[Fun[Nat, Int]](point, "k")
						parts := d.Conjuncts(
							kParts,
							"y = Mk",
							"k vanishes beyond n")
						x, attainedAt := d.UnpackAs[A](attained.At(k), "x")
						d.Take(x)
						d.Show(
							"y = χ(x)",
							By(parts[0], attainedAt, combination.At(x, k)))
					})
			}))
	}),
})}
