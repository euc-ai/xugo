package lattice_poisson

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_abs"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_exp"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_field"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_power_series"
	"github.com/euc-ai/xugo/library/proofs/complex/unordered_sum"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_product"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/measure/complex_measure_integral"
	"github.com/euc-ai/xugo/library/proofs/measure/measure_integral"
	"github.com/euc-ai/xugo/library/proofs/measure/product_coordinates/linear_change"
	"github.com/euc-ai/xugo/library/proofs/measure/product_coordinates/product_coordinates"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/real/extended_nonneg_real"
	"github.com/euc-ai/xugo/library/proofs/real/real_exp_log"
	"github.com/euc-ai/xugo/library/proofs/real/real_int"
	"github.com/euc-ai/xugo/library/proofs/real/real_order_ring"
	"github.com/euc-ai/xugo/library/proofs/real/real_pow"
	"github.com/euc-ai/xugo/library/proofs/real/real_ring"
	"github.com/euc-ai/xugo/library/proofs/real/real_series"
	"github.com/euc-ai/xugo/library/proofs/real/real_sgn_abs"
	"github.com/euc-ai/xugo/library/proofs/real/real_trigonometry"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/proofs/topology/borel_space"
	"github.com/euc-ai/xugo/library/proofs/vector/determinant"
	"github.com/euc-ai/xugo/library/proofs/vector/euclidean"
	"github.com/euc-ai/xugo/library/proofs/vector/euclidean_topology"
	"github.com/euc-ai/xugo/library/proofs/vector/matrix"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_space"
	"github.com/euc-ai/xugo/library/registry"
)

// IndexProductSumBound — over a finite set of integer vectors of dimension
// n, the products h(k(0))⋯h(k(n − 1)) of a nonnegative h whose finite sums
// stay at most H add up to at most Hⁿ. The coordinates below n of the
// vectors in T form a finite set U, so T lies among the vectors whose
// coordinates below n lie in U and whose others are 0; over all of those the
// products add up to the product of n sums of h over U, each at most H.
var IndexProductSumBound = indexProductSumBoundThm{family.Add(registry.ProofEntry{
	Name: "IndexProductSumBound",
	Key:  "prop_eebe75ef0a4b9efc",
	Build: family.Theorem(Statement{
		Binders: "∀h:(int → real). ∀H:real. ∀n:num. ∀T:set(num → int).",
		Hypotheses: []string{
			"∀m:int. &0 ≤ h(m)",
			"∀U:set(int). finite(U) ⇒ Σ_{m∈U} h(m) ≤ H",
			"finite(T)",
			"T ⊆ poisson_indices(n)",
		},
		Conclusion: "Σ_{k∈T} Π_{j<n} h(k(j)) ≤ H ^ n",
	}, func(
		a *Argument, h *Arrow[Int, Real], H *Expr[Real], nonneg, bounded Fact,
		n *Expr[Nat], T *Expr[Set[Fun[Nat, Int]]], finiteT, indices Fact,
	) {
		coordinateSets := a.TermAs[Fun[Fun[Nat, Int], Set[Int]]]("λk:num → int. image(k, {j:num | j < n})")
		U, UDef := a.LetAs[Set[Int]]("U", "⋃(image(λk:num → int. image(k, {j:num | j < n}), T))")
		finiteU := a.Have(
			"finitely many vectors, each with finitely many coordinates below n: U is finite",
			"finite(U)",
			By(
				finiteT,
				UDef,
				finite_set.FiniteUnions.At(
					a.TermAs[Set[Set[Int]]]("image(λk:num → int. image(k, {j:num | j < n}), T)")),
				finite_set.FiniteImage.At(coordinateSets, T),
				finite_set.FiniteImage.Inst(TypeBinder.BindA[Nat](), TypeBinder.BindB[Int]()),
				num_segment.FiniteBelowStrict.At(n),
				At(set_basic.InImage, coordinateSets, T)))
		coordinates := a.Have(
			"every coordinate below n of a vector in T lies in U",
			"∀k:num → int. ∀j:num. k ∈ T ∧ j < n ⇒ k(j) ∈ U",
			BySets(UDef, set_basic.InUnions.Inst[Int](), set_basic.InImage))
		below := a.TermAs[Set[Nat]]("{j:num | j < n}")
		origin := a.TermAs[Fun[Nat, Int]]("λj:num. int_of_num(0)")
		factors := a.TermAs[Fun[Nat, Set[Int]]]("λj:num. U")
		vectors := a.TermAs[Set[Fun[Nat, Int]]](
			"indexed_functions({j:num | j < n}, λj:num. int_of_num(0), λj:num. U)")
		covered := a.Have(
			"the vectors in T vanish from n on, so they lie among those with coordinates below n in U",
			"T ⊆ indexed_functions({j:num | j < n}, λj:num. int_of_num(0), λj:num. U)",
			BySets(
				coordinates,
				indices,
				At(indexed_functions.IndexedFunctionsDef, below, origin, factors),
				PoissonIndicesZeroTail.At(n),
				nat_order.NotLessThan))
		weight := a.TermAs[Real]("Σ_{m∈U} h(m)")
		a.Show(
			"the products over T are at most those over all of the vectors, whose sum is (Σ_{m∈U} h(m))ⁿ",
			real_order_ring.OrderCalc(a.Ctx()).CalcLeibniz(a.TermAs[Real]("Σ_{k∈T} Π_{j<n} h(k(j))"),
				LeLeg(
					a.TermAs[Real](
						"Σ_{k∈indexed_functions({j:num | j < n}, λj:num. int_of_num(0), λj:num. U)} Π_{j<n} h(k(j))"),
					"the products are nonnegative, so the sum grows from T to all of those vectors",
					By(
						finiteU,
						nonneg,
						covered,
						num_segment.FiniteBelowStrict.At(n),
						indexed_functions.IndexedFunctionsFinite.At(below, origin, factors),
						real_product.Nonneg,
						real_sum.Subset.At(
							T, vectors, a.TermAs[Fun[Fun[Nat, Int], Real]]("λk:num → int. Π_{j<n} h(k(j))")))),
				EqLeg(
					a.TermAs[Real]("Π_{j<n} Σ_{m∈U} h(m)"),
					"over all of them the products add up to the product of the coordinate sums",
					By(
						finiteU,
						num_segment.FiniteBelowStrict.At(n),
						real_product.IndexedProductsSum.At(below, factors, origin,
							a.TermAs[Fun[Nat, Fun[Int, Real]]]("λj:num. λm:int. h(m)")))),
				EqLeg(
					a.TermAs[Real]("(Σ_{m∈U} h(m)) ^ n"),
					"n equal factors",
					By(
						num_segment.FiniteBelowStrict.At(n),
						num_segment.CardBelowStrict.At(n),
						real_product.ProductConst.At(below, weight))),
				LeLeg(
					a.TermAs[Real]("H ^ n"),
					"each at most H",
					By(
						finiteU,
						nonneg,
						bounded.At(U),
						real_sum.Nonneg.At(U, h),
						real_pow.PowMonoBase.At(weight, H, n)))))
	}),
})}

// GaussianEnvelope — on n coordinates, a Gaussian whose widths u(j) lie in
// [a, R], read at y shifted by an x with every |x(j)| ≤ R, is at most a
// Gaussian in y alone; so is the dual Gaussian at y shifted by −x. Each
// one-dimensional factor carries at most a linear weight, and
// (1 + |w|)e^{−πw²} ≤ e^{1/(2π) − (π/2)w²} absorbs it; the widths turn the
// exponent into a multiple of (y + x)² or ((y − x)/u)², and y² ≤ 2(y ± x)² +
// 2x² trades it for one of y². The products over the coordinates are then
// bounded factor by factor, by induction on n.
var GaussianEnvelope = gaussianEnvelopeThm{family.Add(registry.ProofEntry{
	Name: "GaussianEnvelope",
	Key:  "prop_488c921b4a4bf2f9",
	Build: family.Sections(Statement{
		Binders: "∀n:num. ∀a R:real. ∀u x y:(num → real). ∀J:set(num).",
		Hypotheses: []string{
			"&0 < a",
			"∀j:num. j < n ⇒ a ≤ u(j) ∧ u(j) ≤ R ∧ |x(j)| ≤ R",
		},
		Conclusion: "|poisson_gaussian(n, u, J, λj:num. y(j) + x(j))| ≤ " +
			"«gaussianRate» ^ n * exp(-(π * a ^ 2 / &4) * poisson_dot(n, y, y)) ∧ " +
			"|poisson_dual(n, u, J, λj:num. y(j) - x(j))| ≤ " +
			"«dualRate» ^ n * exp(-(π / (&4 * R ^ 2)) * poisson_dot(n, y, y))",
		Abbrev: Abbrev{
			{Name: "gaussianRate", Text: "exp(&1 / (&2 * π) + π * a ^ 2 * R ^ 2 / &2)"},
			{Name: "dualRate", Text: "exp(&1 / (&2 * π) + π / &2) / a"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		weighted := ctx.Lemma(
			"∀w:real. (&1 + |w|) * exp(-π * w ^ 2) ≤ exp(&1 / (&2 * π) - π / &2 * w ^ 2)",
			func(a *Argument, w *Expr[Real]) {
				square := a.Have(
					"the square of π|w| − 1 is nonnegative",
					"&0 ≤ (π * |w| - &1) ^ 2",
					ByArith())
				exponent := a.Have(
					"so |w| − πw² ≤ 1/(2π) − (π/2)w²",
					"|w| + -π * w ^ 2 ≤ &1 / (&2 * π) - π / &2 * w ^ 2",
					ByArith(square, real_trigonometry.PiBounds))
				size, decay := a.TermAs[Real]("|w|"), a.TermAs[Real]("-π * w ^ 2")
				a.Show(
					"1 + |w| ≤ e^{|w|}, and the exponential is increasing",
					ByArith(
						exponent,
						real_exp_log.ExpLowerBound.At(size),
						real_sgn_abs.AbsNonneg.At(w),
						real_exp_log.ExpAdd.At(size, decay),
						real_exp_log.ExpLessIff.At(
							a.TermAs[Real]("&1 / (&2 * π) - π / &2 * w ^ 2"),
							a.TermAs[Real]("|w| + -π * w ^ 2")),
						real_exp_log.ExpPositive.At(decay)))
			})
		gaussianFactor := ctx.Lemma(Statement{
			Binders:    "∀a R u x y:real. ∀P:bool.",
			Hypotheses: []string{"&0 < a", "a ≤ u", "u ≤ R", "|x| ≤ R"},
			Conclusion: "|COND(P, u * (y + x), &1) * exp(-π * (u * (y + x)) ^ 2)| ≤ " +
				"exp(&1 / (&2 * π) + π * a ^ 2 * R ^ 2 / &2) * exp(-(π * a ^ 2 / &4) * y ^ 2)",
		}, func(
			arg *Argument,
			a, R, u, x, y *Expr[Real],
			P *Expr[Bool],
			positive, lower, upper, shift Fact,
		) {
			w := arg.TermAs[Real]("u * (y + x)")
			decay := arg.TermAs[Real]("-π * (u * (y + x)) ^ 2")
			weight := arg.Have(
				"the linear weight is at most 1 + |w|, w = u(y + x)",
				"|COND(P, u * (y + x), &1)| ≤ &1 + |u * (y + x)|",
				ByArith())
			factor := arg.Have(
				"so the factor is at most (1 + |w|)e^{−πw²}",
				"|COND(P, u * (y + x), &1) * exp(-π * (u * (y + x)) ^ 2)| ≤ "+
					"(&1 + |u * (y + x)|) * exp(-π * (u * (y + x)) ^ 2)",
				ByArith(
					weight,
					real_exp_log.ExpPositive.At(decay),
					real_sgn_abs.AbsMul.At(
						arg.TermAs[Real]("COND(P, u * (y + x), &1)"), arg.TermAs[Real]("exp(-π * (u * (y + x)) ^ 2)"))))
			squares := arg.Have(
				"a² ≤ u², x² ≤ R², and two squares are nonnegative",
				"a ^ 2 ≤ u ^ 2 ∧ x ^ 2 ≤ R ^ 2 ∧ &0 ≤ (y + &2 * x) ^ 2 ∧ &0 ≤ (y + x) ^ 2 ∧ &0 ≤ a ^ 2",
				ByArith(positive, lower, shift))
			aSquared := arg.TermAs[Real]("a ^ 2")
			spread := arg.Have(
				"a²y² ≤ 2w² + 2a²R², since y² ≤ 2(y + x)² + 2x² and a²(y + x)² ≤ w²",
				"a ^ 2 * y ^ 2 ≤ &2 * (u * (y + x)) ^ 2 + &2 * a ^ 2 * R ^ 2",
				ByArith(
					squares,
					real_order_ring.LessEqMulRight.At(
						aSquared, arg.TermAs[Real]("u ^ 2"), arg.TermAs[Real]("(y + x) ^ 2")),
					real_order_ring.LessEqMulLeft.At(aSquared, arg.TermAs[Real]("x ^ 2"), arg.TermAs[Real]("R ^ 2")),
					real_order_ring.LessEqMulLeft.At(
						aSquared,
						arg.TermAs[Real]("y ^ 2"),
						arg.TermAs[Real]("&2 * (y + x) ^ 2 + &2 * x ^ 2"))))
			exponent := arg.Have(
				"so the exponent 1/(2π) − (π/2)w² is at most the stated one",
				"&1 / (&2 * π) - π / &2 * (u * (y + x)) ^ 2 ≤ "+
					"&1 / (&2 * π) + π * a ^ 2 * R ^ 2 / &2 + -(π * a ^ 2 / &4) * y ^ 2",
				ByArith(spread, real_trigonometry.PiBounds))
			scale := arg.TermAs[Real]("&1 / (&2 * π) + π * a ^ 2 * R ^ 2 / &2")
			rate := arg.TermAs[Real]("-(π * a ^ 2 / &4) * y ^ 2")
			arg.Show(
				"the weighted Gaussian bound at w, and the exponential is increasing",
				ByArith(
					factor,
					exponent,
					At(weighted, w),
					real_exp_log.ExpLessIff.At(
						arg.TermAs[Real]("&1 / (&2 * π) + π * a ^ 2 * R ^ 2 / &2 + -(π * a ^ 2 / &4) * y ^ 2"),
						arg.TermAs[Real]("&1 / (&2 * π) - π / &2 * (u * (y + x)) ^ 2")),
					real_exp_log.ExpAdd.At(scale, rate)))
		})
		dualExponent := ctx.Lemma(Statement{
			Binders:    "∀w y R:real.",
			Hypotheses: []string{"&0 < R", "y ^ 2 ≤ &2 * R ^ 2 * w ^ 2 + &2 * R ^ 2"},
			Conclusion: "&1 / (&2 * π) - π / &2 * w ^ 2 ≤ &1 / (&2 * π) + π / &2 + -(π / (&4 * R ^ 2)) * y ^ 2",
		}, func(arg *Argument, w, y, R *Expr[Real], positive, spread Fact) {
			cancel := arg.Have(
				"π/(4R²) times 2R²w² + 2R² is (π/2)w² + π/2",
				"π / (&4 * R ^ 2) * (&2 * R ^ 2 * w ^ 2 + &2 * R ^ 2) = π / &2 * w ^ 2 + π / &2",
				ByArith(positive))
			arg.Show(
				"scale the spread by π/(4R²)",
				ByArith(
					cancel,
					spread,
					positive,
					real_trigonometry.PiBounds,
					real_order_ring.LessEqMulLeft.At(
						arg.TermAs[Real]("π / (&4 * R ^ 2)"),
						arg.TermAs[Real]("y ^ 2"),
						arg.TermAs[Real]("&2 * R ^ 2 * w ^ 2 + &2 * R ^ 2"))))
		})
		dualFactor := ctx.Lemma(Statement{
			Binders:    "∀a R u x y:real. ∀P:bool.",
			Hypotheses: []string{"&0 < a", "a ≤ u", "u ≤ R", "|x| ≤ R"},
			Conclusion: "|COND(P, -complex_i * complex_of_real((y - x) / u), &1) * " +
				"    complex_of_real(exp(-π * ((y - x) / u) ^ 2) / u)| ≤ " +
				"exp(&1 / (&2 * π) + π / &2) / a * exp(-(π / (&4 * R ^ 2)) * y ^ 2)",
		}, func(
			arg *Argument,
			a, R, u, x, y *Expr[Real],
			P *Expr[Bool],
			positive, lower, upper, shift Fact,
		) {
			w := arg.TermAs[Real]("(y - x) / u")
			decay := arg.TermAs[Real]("-π * ((y - x) / u) ^ 2")
			core := arg.TermAs[Real]("&1 / (&2 * π) - π / &2 * ((y - x) / u) ^ 2")
			weight := arg.Have(
				"the linear weight is at most 1 + |w|, w = (y − x)/u",
				"|COND(P, -complex_i * complex_of_real((y - x) / u), &1)| ≤ &1 + |(y - x) / u|",
				Derive(func(b *Argument) {
					b.Cases(b.Term("P"))
					b.When(
						"where it is −iw, of modulus |w|",
						func(c *Argument, holds Fact) {
							c.Show(
								"|−i| = 1",
								ByArith(
									holds,
									complex_abs.AbsMul.At(
										c.TermAs[Complex]("-complex_i"), c.TermAs[Complex]("complex_of_real((y - x) / u)")),
									complex_abs.AbsNeg.At(c.TermAs[Complex]("complex_i")),
									complex_abs.AbsI,
									complex_abs.AbsOfReal.At(w)))
						})
					b.Otherwise(
						"where it is 1",
						func(c *Argument, fails Fact) {
							c.Show(
								"1 ≤ 1 + |w|",
								ByArith(fails, complex_abs.AbsOfReal.At(c.TermAs[Real]("&1")), real_sgn_abs.AbsNonneg.At(w)))
						})
				}))
			square := arg.Have(
				"the square of y − 2x is nonnegative",
				"&0 ≤ (y - &2 * x) ^ 2",
				ByArith())
			spread := arg.Have(
				"y² ≤ 2R²w² + 2R², since y² ≤ 2(y − x)² + 2x² and (y − x)² = u²w² ≤ R²w²",
				"y ^ 2 ≤ &2 * R ^ 2 * ((y - x) / u) ^ 2 + &2 * R ^ 2",
				ByArith(
					lower,
					upper,
					shift,
					square,
					positive,
					real_order_ring.LessEqMulRight.At(
						arg.TermAs[Real]("u ^ 2"), arg.TermAs[Real]("R ^ 2"), arg.TermAs[Real]("((y - x) / u) ^ 2"))))
			exponent := arg.Have(
				"so the exponent 1/(2π) − (π/2)w² is at most the stated one",
				"&1 / (&2 * π) - π / &2 * ((y - x) / u) ^ 2 ≤ &1 / (&2 * π) + π / &2 + -(π / (&4 * R ^ 2)) * y ^ 2",
				By(
					spread,
					arg.Have(
						"R is positive",
						"&0 < R",
						ByArith(positive, lower, upper)),
					At(dualExponent, w, y, R)))
			factor := arg.Have(
				"the factor is at most (1 + |w|)e^{−πw²}/u",
				"|COND(P, -complex_i * complex_of_real((y - x) / u), &1) * "+
					"    complex_of_real(exp(-π * ((y - x) / u) ^ 2) / u)| ≤ "+
					"(&1 + |(y - x) / u|) * exp(-π * ((y - x) / u) ^ 2) / u",
				ByArith(
					lower,
					weight,
					positive,
					complex_abs.AbsMul.At(
						arg.TermAs[Complex]("COND(P, -complex_i * complex_of_real((y - x) / u), &1)"),
						arg.TermAs[Complex]("complex_of_real(exp(-π * ((y - x) / u) ^ 2) / u)")),
					complex_abs.AbsOfReal.At(arg.TermAs[Real]("exp(-π * ((y - x) / u) ^ 2) / u")),
					real_exp_log.ExpPositive.At(decay)))
			absorbed := arg.Have(
				"which the weighted Gaussian bound at w and u ≥ a bound by e^{1/(2π) − (π/2)w²}/a",
				"(&1 + |(y - x) / u|) * exp(-π * ((y - x) / u) ^ 2) / u ≤ "+
					"exp(&1 / (&2 * π) - π / &2 * ((y - x) / u) ^ 2) / a",
				ByArith(lower, positive, At(weighted, w), real_exp_log.ExpPositive.At(core)))
			scale := arg.TermAs[Real]("&1 / (&2 * π) + π / &2")
			rate := arg.TermAs[Real]("-(π / (&4 * R ^ 2)) * y ^ 2")
			arg.Show(
				"and the exponential is increasing",
				ByArith(
					factor,
					absorbed,
					exponent,
					positive,
					real_exp_log.ExpLessIff.At(
						arg.TermAs[Real]("&1 / (&2 * π) + π / &2 + -(π / (&4 * R ^ 2)) * y ^ 2"), core),
					real_exp_log.ExpAdd.At(scale, rate)))
		})
		return ctx.Theorem(headline, func(arg *Argument) {
			arg.Induct("n")
			arg.Base(
				"on no coordinates both products are empty, 1, and so is e⁰",
				func(b *Argument) {
					b.FixAs[Real]("a")
					b.FixAs[Real]("R")
					b.FixAs[Fun[Nat, Real]]("u")
					b.FixAs[Fun[Nat, Real]]("x")
					b.FixAs[Fun[Nat, Real]]("y")
					b.FixAs[Set[Nat]]("J")
					b.Assume()
					b.Show(
						"|1| ≤ 1 · e⁰",
						Simp(
							Fwd(PoissonGaussianDef),
							Fwd(PoissonDualDef),
							Fwd(PoissonDotDef),
							Fwd(real_product.BelowClauses),
							Fwd(real_sum.BelowClauses),
							Fwd(complex_field.ComplexProductBelowClauses)),
						ByArith(complex_abs.AbsOfReal.At(b.TermAs[Real]("&1")), real_exp_log.ExpZero))
				})
			arg.Step(
				"one more coordinate multiplies in one more factor",
				func(b *Argument, ih Fact) {
					a := b.FixAs[Real]("a")
					R := b.FixAs[Real]("R")
					u := b.FixAs[Fun[Nat, Real]]("u")
					x := b.FixAs[Fun[Nat, Real]]("x")
					y := b.FixAs[Fun[Nat, Real]]("y")
					J := b.FixAs[Set[Nat]]("J")
					n := b.TermAs[Nat]("n")
					given := b.Conjuncts(
						b.Assume(),
						"a is positive",
						"below n + 1 the widths lie in [a, R] and the shifts within R")
					below := b.Have(
						"so they do below n",
						"∀j:num. j < n ⇒ a ≤ u(j) ∧ u(j) ≤ R ∧ |x(j)| ≤ R",
						Derive(func(c *Argument) {
							j := c.FixAs[Nat]("j")
							inRange := c.Assume()
							c.Show(
								"below n + 1 too",
								ByArith(inRange, given[1].At(j)))
						}))
					inductive := b.Conjuncts(
						b.Have(
							"by the hypothesis of the induction",
							"|poisson_gaussian(n, u, J, λj:num. y(j) + x(j))| ≤ "+
								"«gaussianRate» ^ n * exp(-(π * a ^ 2 / &4) * poisson_dot(n, y, y)) ∧ "+
								"|poisson_dual(n, u, J, λj:num. y(j) - x(j))| ≤ "+
								"«dualRate» ^ n * exp(-(π / (&4 * R ^ 2)) * poisson_dot(n, y, y))",
							By(given[0], below, ih.At(a, R, u, x, y, J))),
						"the Gaussian on n coordinates is bounded",
						"so is the dual one")
					atLast := b.Have(
						"the last coordinate obeys the same bounds",
						"a ≤ u(n) ∧ u(n) ≤ R ∧ |x(n)| ≤ R",
						ByArith(given[1].At(n)))
					last := b.Conjuncts(
						atLast,
						"a ≤ u(n)",
						"u(n) ≤ R",
						"|x(n)| ≤ R")
					widthN, shiftN, pointN := b.TermAs[Real]("u(n)"), b.TermAs[Real]("x(n)"), b.TermAs[Real]("y(n)")
					inJ := b.TermAs[Bool]("n ∈ J")
					dotStep := b.Have(
						"the squared length gains the term y(n)²",
						"poisson_dot(suc(n), y, y) = poisson_dot(n, y, y) + y(n) * y(n)",
						Simp(Fwd(PoissonDotDef), Fwd(real_sum.BelowClauses)),
						Basic())
					// The Gaussian.
					gaussianStep := b.Have(
						"the Gaussian on n + 1 coordinates is the one on n coordinates times the factor at n",
						"poisson_gaussian(suc(n), u, J, λj:num. y(j) + x(j)) = "+
							"poisson_gaussian(n, u, J, λj:num. y(j) + x(j)) * "+
							"complex_of_real(COND(n ∈ J, u(n) * (y(n) + x(n)), &1) * exp(-π * (u(n) * (y(n) + x(n))) ^ 2))",
						Simp(Fwd(PoissonGaussianDef), Fwd(real_product.BelowClauses), Fwd(complex_field.OfRealMul)),
						Basic())
					gaussianN := b.TermAs[Complex]("poisson_gaussian(n, u, J, λj:num. y(j) + x(j))")
					gaussianLast := b.TermAs[Real](
						"COND(n ∈ J, u(n) * (y(n) + x(n)), &1) * exp(-π * (u(n) * (y(n) + x(n))) ^ 2)")
					gaussianModulus := b.Have(
						"so its modulus is the product of the moduli",
						"|poisson_gaussian(suc(n), u, J, λj:num. y(j) + x(j))| = "+
							"|poisson_gaussian(n, u, J, λj:num. y(j) + x(j))| * "+
							"|COND(n ∈ J, u(n) * (y(n) + x(n)), &1) * exp(-π * (u(n) * (y(n) + x(n))) ^ 2)|",
						By(
							gaussianStep,
							complex_abs.AbsMul.At(
								gaussianN,
								b.TermAs[Complex](
									"complex_of_real(COND(n ∈ J, u(n) * (y(n) + x(n)), &1) * exp(-π * (u(n) * (y(n) + x(n))) ^ 2))")),
							complex_abs.AbsOfReal.At(gaussianLast)))
					gaussianProduct := b.Have(
						"each modulus is at most its bound",
						"|poisson_gaussian(n, u, J, λj:num. y(j) + x(j))| * "+
							"|COND(n ∈ J, u(n) * (y(n) + x(n)), &1) * exp(-π * (u(n) * (y(n) + x(n))) ^ 2)| ≤ "+
							"«gaussianRate» ^ n * "+
							"exp(-(π * a ^ 2 / &4) * poisson_dot(n, y, y)) * "+
							"(«gaussianRate» * exp(-(π * a ^ 2 / &4) * y(n) ^ 2))",
						By(
							inductive[0],
							given[0],
							last[0],
							last[1],
							last[2],
							At(gaussianFactor, a, R, widthN, shiftN, pointN, inJ),
							complex_abs.AbsNonneg.At(gaussianN),
							real_sgn_abs.AbsNonneg.At(gaussianLast),
							real_order_ring.LessEqMul2.At(
								b.TermAs[Real]("|poisson_gaussian(n, u, J, λj:num. y(j) + x(j))|"),
								b.TermAs[Real]("«gaussianRate» ^ n * exp(-(π * a ^ 2 / &4) * poisson_dot(n, y, y))"),
								b.TermAs[Real]("|COND(n ∈ J, u(n) * (y(n) + x(n)), &1) * exp(-π * (u(n) * (y(n) + x(n))) ^ 2)|"),
								b.TermAs[Real]("«gaussianRate» * exp(-(π * a ^ 2 / &4) * y(n) ^ 2)"))))
					gaussianExp := b.Have(
						"the Gaussian in y on n + 1 coordinates splits off its last factor",
						"exp(-(π * a ^ 2 / &4) * poisson_dot(suc(n), y, y)) = "+
							"exp(-(π * a ^ 2 / &4) * poisson_dot(n, y, y)) * exp(-(π * a ^ 2 / &4) * y(n) ^ 2)",
						dotStep.Rw(),
						ByArith(real_exp_log.ExpAdd.At(
							b.TermAs[Real]("-(π * a ^ 2 / &4) * poisson_dot(n, y, y)"),
							b.TermAs[Real]("-(π * a ^ 2 / &4) * y(n) ^ 2"))))
					gaussianBound := b.Have(
						"the Gaussian bound on n + 1 coordinates",
						"|poisson_gaussian(suc(n), u, J, λj:num. y(j) + x(j))| ≤ "+
							"«gaussianRate» ^ suc(n) * exp(-(π * a ^ 2 / &4) * poisson_dot(suc(n), y, y))",
						gaussianExp.Rw(),
						Simp(Fwd(real_pow.PowExpSucClause)),
						ByArith(gaussianModulus, gaussianProduct))
					// The dual Gaussian.
					dualN := b.TermAs[Complex]("poisson_dual(n, u, J, λj:num. y(j) - x(j))")
					dualLast := b.TermAs[Complex](
						"COND(n ∈ J, -complex_i * complex_of_real((y(n) - x(n)) / u(n)), &1) * " +
							"complex_of_real(exp(-π * ((y(n) - x(n)) / u(n)) ^ 2) / u(n))")
					dualModulus := b.Have(
						"the dual Gaussian sheds its factor at n, and its modulus the factor's",
						"|poisson_dual(suc(n), u, J, λj:num. y(j) - x(j))| = "+
							"|poisson_dual(n, u, J, λj:num. y(j) - x(j))| * "+
							"|COND(n ∈ J, -complex_i * complex_of_real((y(n) - x(n)) / u(n)), &1) * "+
							"    complex_of_real(exp(-π * ((y(n) - x(n)) / u(n)) ^ 2) / u(n))|",
						By(
							PoissonDualStep.At(n, u, b.TermAs[Fun[Nat, Real]]("λj:num. y(j) - x(j)"), J),
							nat_arith.Add1,
							complex_abs.AbsMul.At(dualN, dualLast)))
					dualProduct := b.Have(
						"each modulus is at most its bound",
						"|poisson_dual(n, u, J, λj:num. y(j) - x(j))| * "+
							"|COND(n ∈ J, -complex_i * complex_of_real((y(n) - x(n)) / u(n)), &1) * "+
							"    complex_of_real(exp(-π * ((y(n) - x(n)) / u(n)) ^ 2) / u(n))| ≤ "+
							"«dualRate» ^ n * "+
							"exp(-(π / (&4 * R ^ 2)) * poisson_dot(n, y, y)) * "+
							"(«dualRate» * exp(-(π / (&4 * R ^ 2)) * y(n) ^ 2))",
						By(
							inductive[1],
							given[0],
							last[0],
							last[1],
							last[2],
							At(dualFactor, a, R, widthN, shiftN, pointN, inJ),
							complex_abs.AbsNonneg.At(dualN),
							complex_abs.AbsNonneg.At(dualLast),
							real_order_ring.LessEqMul2.At(
								b.TermAs[Real]("|poisson_dual(n, u, J, λj:num. y(j) - x(j))|"),
								b.TermAs[Real]("«dualRate» ^ n * exp(-(π / (&4 * R ^ 2)) * poisson_dot(n, y, y))"),
								b.TermAs[Real](
									"|COND(n ∈ J, -complex_i * complex_of_real((y(n) - x(n)) / u(n)), &1) * "+
										"    complex_of_real(exp(-π * ((y(n) - x(n)) / u(n)) ^ 2) / u(n))|"),
								b.TermAs[Real]("«dualRate» * exp(-(π / (&4 * R ^ 2)) * y(n) ^ 2)"))))
					dualExp := b.Have(
						"the Gaussian in y on n + 1 coordinates splits off its last factor",
						"exp(-(π / (&4 * R ^ 2)) * poisson_dot(suc(n), y, y)) = "+
							"exp(-(π / (&4 * R ^ 2)) * poisson_dot(n, y, y)) * exp(-(π / (&4 * R ^ 2)) * y(n) ^ 2)",
						dotStep.Rw(),
						ByArith(real_exp_log.ExpAdd.At(
							b.TermAs[Real]("-(π / (&4 * R ^ 2)) * poisson_dot(n, y, y)"),
							b.TermAs[Real]("-(π / (&4 * R ^ 2)) * y(n) ^ 2"))))
					dualBound := b.Have(
						"the dual bound on n + 1 coordinates",
						"|poisson_dual(suc(n), u, J, λj:num. y(j) - x(j))| ≤ "+
							"«dualRate» ^ suc(n) * exp(-(π / (&4 * R ^ 2)) * poisson_dot(suc(n), y, y))",
						dualExp.Rw(),
						Simp(Fwd(real_pow.PowExpSucClause)),
						ByArith(dualModulus, dualProduct))
					b.Show(
						"both bounds hold on n + 1 coordinates",
						By(gaussianBound, dualBound))
				})
		})
	}),
})}

// IntegerGaussianSum — the values e^{−δm²} of a Gaussian at finitely many
// integers m add up to at most 2/(1 − e^{−δ}). Over natural numbers
// e^{−δk²} ≤ (e^{−δ})^k, and a finite set of them lies in some 0 .. N, so
// the geometric series bounds the sum by 1/(1 − e^{−δ}). An integer m is ±k
// for a natural k = ν(m) with the same square, and ν is one-to-one on the
// integers of either sign, so each half of the sum is such a sum over
// natural numbers.
var IntegerGaussianSum = integerGaussianSumThm{family.Add(registry.ProofEntry{
	Name: "IntegerGaussianSum",
	Key:  "prop_399125d4ec280c2f",
	Build: family.Sections(Statement{
		Binders:    "∀δ:real. ∀U:set(int).",
		Hypotheses: []string{"&0 < δ", "finite(U)"},
		Conclusion: "Σ_{m∈U} exp(-δ * real_of_int(m) ^ 2) ≤ &2 / (&1 - exp(-δ))",
	}, func(ctx *Script, headline string) *GoalStackNode {
		naturalSum := ctx.Lemma(Statement{
			Binders:    "∀δ:real. ∀V:set(num).",
			Hypotheses: []string{"&0 < δ", "finite(V)"},
			Conclusion: "Σ_{k∈V} exp(-δ * &k ^ 2) ≤ &1 / (&1 - exp(-δ))",
		}, func(a *Argument, δ *Expr[Real], V *Expr[Set[Nat]], positive, finite Fact) {
			N, bounded := a.UnpackAs[Nat](
				a.Have(
					"V lies in some segment 0 .. N",
					"∃N:num. V ⊆ 0 .. N",
					By(finite, num_segment.FiniteIffBounded)),
				"N")
			gaussian := a.TermAs[Fun[Nat, Real]]("λk:num. exp(-δ * &k ^ 2)")
			segment := a.TermAs[Set[Nat]]("0 .. N")
			outside := a.Have(
				"off V the terms are positive",
				"∀k:num. k ∈ (0 .. N) ∖ V ⇒ &0 ≤ exp(-δ * &k ^ 2)",
				Derive(func(b *Argument) {
					b.FixAs[Nat]("k")
					b.Assume()
					b.Show(
						"an exponential is positive",
						ByArith(real_exp_log.ExpPositive.At(b.TermAs[Real]("-δ * &k ^ 2"))))
				}))
			enlarged := a.Have(
				"so the sum over V is at most the sum over 0 .. N",
				"Σ_{k∈V} exp(-δ * &k ^ 2) ≤ Σ_{k∈0 .. N} exp(-δ * &k ^ 2)",
				By(
					bounded,
					outside,
					num_segment.Finite.At(a.TermAs[Nat]("0"), N),
					real_sum.Subset.At(V, segment, gaussian)))
			dominated := a.Have(
				"each term is at most (e^{−δ})^k, since k ≤ k²",
				"∀k:num. exp(-δ * &k ^ 2) ≤ exp(-δ) ^ k",
				Derive(func(b *Argument) {
					k := b.FixAs[Nat]("k")
					square := b.Have(
						"k ≤ k²",
						"&k ≤ &k ^ 2",
						Derive(func(c *Argument) {
							c.Cases(c.Term("k = 0"))
							c.When(
								"at 0 both sides vanish",
								func(d *Argument, zero Fact) {
									d.Show(
										"0 ≤ 0",
										ByArith(zero))
								})
							c.Otherwise(
								"from 1 on, k = 1·k ≤ k·k",
								func(d *Argument, nonzero Fact) {
									d.Show(
										"multiply 1 ≤ k by k",
										ByArith(
											d.Have(
												"1 ≤ k",
												"&1 ≤ &k ∧ &0 ≤ &k",
												ByArith(d.Have(
													"1 ≤ k in ℕ",
													"1 ≤ k",
													ByArith(nonzero)))),
											real_order_ring.LessEqMulRight.At(
												d.TermAs[Real]("&1"), d.TermAs[Real]("&k"), d.TermAs[Real]("&k"))))
								})
						}))
					b.Show(
						"(e^{−δ})^k = e^{−δk} and the exponential is increasing",
						ByArith(
							DenotedAs("c", b.TermAs[Real]("&k")),
							square,
							positive,
							real_exp_log.ExpNatMul.At(k, b.TermAs[Real]("-δ")),
							real_exp_log.ExpLessIff.At(b.TermAs[Real]("&k * -δ"), b.TermAs[Real]("-δ * &k ^ 2"))))
				}))
			geometric := a.Have(
				"so the sum over 0 .. N is at most the geometric sum",
				"Σ_{k∈0 .. N} exp(-δ * &k ^ 2) ≤ Σ_{k∈0 .. N} exp(-δ) ^ k",
				By(
					dominated,
					real_sum.IntervalMonotone.At(
						a.TermAs[Nat]("0"), N, gaussian, a.TermAs[Fun[Nat, Real]]("λk:num. exp(-δ) ^ k"))))
			ratio := a.TermAs[Real]("exp(-δ)")
			a.Show(
				"(1 − q)Σ_{k≤N} q^k = 1 − q^{N+1} ≤ 1 with 0 < q = e^{−δ} < 1",
				ByArith(
					enlarged,
					geometric,
					positive,
					real_series.GeometricPartialSum.At(ratio, N),
					real_pow.PowNonneg.At(ratio, a.TermAs[Nat]("N + 1")),
					real_exp_log.ExpPositive.At(a.TermAs[Real]("-δ")),
					real_exp_log.ExpLessIff.At(a.TermAs[Real]("-δ"), a.TermAs[Real]("&0")),
					real_exp_log.ExpZero))
		})
		half := ctx.Lemma(Statement{
			Binders: "∀δ:real. ∀S:set(int). ∀ν:(int → num).",
			Hypotheses: []string{
				"&0 < δ",
				"finite(S)",
				"injective_on(S, ν)",
				"∀m:int. m ∈ S ⇒ real_of_int(m) ^ 2 = &ν(m) ^ 2",
			},
			Conclusion: "Σ_{m∈S} exp(-δ * real_of_int(m) ^ 2) ≤ &1 / (&1 - exp(-δ))",
		}, func(
			a *Argument,
			δ *Expr[Real],
			S *Expr[Set[Int]],
			ν *Arrow[Int, Nat],
			positive, finite, oneToOne, squares Fact,
		) {
			reindexed := a.Have(
				"ν carries the sum over S to a sum over natural numbers",
				"Σ_{m∈S} exp(-δ * real_of_int(m) ^ 2) = Σ_{k∈image(ν, S)} exp(-δ * &k ^ 2)",
				By(
					squares,
					oneToOne,
					real_sum.Congruence.At(
						S,
						a.TermAs[Fun[Int, Real]]("λm:int. exp(-δ * real_of_int(m) ^ 2)"),
						a.TermAs[Fun[Int, Real]]("λm:int. exp(-δ * &ν(m) ^ 2)")),
					real_sum.Image.At(S, ν, a.TermAs[Fun[Nat, Real]]("λk:num. exp(-δ * &k ^ 2)")),
					functions.ComposeApply))
			a.Show(
				"a finite set of natural numbers",
				By(
					reindexed,
					positive,
					finite,
					finite_set.FiniteImage.At(ν, S),
					At(naturalSum, δ, a.TermAs[Set[Nat]]("image(ν, S)"))))
		})
		return ctx.Theorem(headline, func(
			a *Argument,
			δ *Expr[Real],
			U *Expr[Set[Int]],
			positive, finite Fact,
		) {
			ν, sign := a.UnpackAs[Fun[Int, Nat]](
				a.Have(
					"every integer is ±ν(m) for a natural number ν(m)",
					"∃ν:int → num. ∀i:int. real_of_int(i) = &ν(i) ∨ real_of_int(i) = -&ν(i)",
					By(real_int.RepresentativeIsPlusMinusNat)),
				"ν")
			squares := a.Have(
				"so m and ν(m) have the same square",
				"∀m:int. real_of_int(m) ^ 2 = &ν(m) ^ 2",
				Derive(func(b *Argument) {
					m := b.FixAs[Int]("m")
					b.Cases(b.Term("real_of_int(m) = &ν(m)"))
					b.When(
						"m = ν(m)",
						func(c *Argument, plus Fact) {
							c.Show(
								"squares of equals",
								ByArith(plus))
						})
					b.Otherwise(
						"m = −ν(m)",
						func(c *Argument, minus Fact) {
							c.Show(
								"a negative squares to the same",
								ByArith(minus, sign.At(m)))
						})
				}))
			nonnegative := a.TermAs[Set[Int]]("{m:int | m ∈ U ∧ &0 ≤ real_of_int(m)}")
			negative := a.TermAs[Set[Int]]("{m:int | m ∈ U ∧ ¬(&0 ≤ real_of_int(m))}")
			upper := a.Have(
				"ν is one-to-one on the nonnegative integers of U",
				"injective_on({m:int | m ∈ U ∧ &0 ≤ real_of_int(m)}, ν)",
				Derive(func(b *Argument) {
					b.Do(Unfold(functions.InjectiveOnDef))
					x := b.FixAs[Int]("x")
					y := b.FixAs[Int]("y")
					b.Show(
						"there x = ν(x) and y = ν(y) as reals",
						ByArith(b.Assume(), sign.At(x), sign.At(y), real_int.RepresentativeInjective.At(x, y)))
				}))
			lower := a.Have(
				"and on the negative ones",
				"injective_on({m:int | m ∈ U ∧ ¬(&0 ≤ real_of_int(m))}, ν)",
				Derive(func(b *Argument) {
					b.Do(Unfold(functions.InjectiveOnDef))
					x := b.FixAs[Int]("x")
					y := b.FixAs[Int]("y")
					b.Show(
						"there x = −ν(x) and y = −ν(y) as reals",
						ByArith(b.Assume(), sign.At(x), sign.At(y), real_int.RepresentativeInjective.At(x, y)))
				}))
			parts := a.Conjuncts(
				a.Have(
					"the two signs split U",
					"{m:int | m ∈ U ∧ &0 ≤ real_of_int(m)} ⊆ U ∧ "+
						"{m:int | m ∈ U ∧ ¬(&0 ≤ real_of_int(m))} ⊆ U ∧ "+
						"disjoint({m:int | m ∈ U ∧ &0 ≤ real_of_int(m)}, {m:int | m ∈ U ∧ ¬(&0 ≤ real_of_int(m))}) ∧ "+
						"{m:int | m ∈ U ∧ &0 ≤ real_of_int(m)} ∪ {m:int | m ∈ U ∧ ¬(&0 ≤ real_of_int(m))} = U",
					BySets()),
				"the nonnegative part lies in U",
				"so does the negative part",
				"they are disjoint",
				"and make up U")
			finiteUpper := a.Have(
				"the nonnegative part is finite",
				"finite({m:int | m ∈ U ∧ &0 ≤ real_of_int(m)})",
				By(finite, parts[0], finite_set.FiniteSubset.At(nonnegative, U)))
			finiteLower := a.Have(
				"so is the negative part",
				"finite({m:int | m ∈ U ∧ ¬(&0 ≤ real_of_int(m))})",
				By(finite, parts[1], finite_set.FiniteSubset.At(negative, U)))
			split := a.Have(
				"the sum over U is the sum over the two parts",
				"Σ_{m∈U} exp(-δ * real_of_int(m) ^ 2) = "+
					"Σ_{m∈{m:int | m ∈ U ∧ &0 ≤ real_of_int(m)}} exp(-δ * real_of_int(m) ^ 2) + "+
					"Σ_{m∈{m:int | m ∈ U ∧ ¬(&0 ≤ real_of_int(m))}} exp(-δ * real_of_int(m) ^ 2)",
				By(
					finiteUpper,
					finiteLower,
					parts[2],
					parts[3],
					real_sum.Union.At(
						nonnegative, negative, a.TermAs[Fun[Int, Real]]("λm:int. exp(-δ * real_of_int(m) ^ 2)"))))
			a.Show(
				"each part is at most 1/(1 − e^{−δ})",
				ByArith(
					split,
					a.Have(
						"by the bound over natural numbers",
						"Σ_{m∈{m:int | m ∈ U ∧ &0 ≤ real_of_int(m)}} exp(-δ * real_of_int(m) ^ 2) ≤ "+
							"&1 / (&1 - exp(-δ)) ∧ "+
							"Σ_{m∈{m:int | m ∈ U ∧ ¬(&0 ≤ real_of_int(m))}} exp(-δ * real_of_int(m) ^ 2) ≤ &1 / (&1 - exp(-δ))",
						By(
							positive,
							finiteUpper,
							finiteLower,
							upper,
							lower,
							squares,
							At(half, δ, nonnegative, ν),
							At(half, δ, negative, ν)))))
		})
	}),
})}

// LatticeStretch — when the columns of P and Q are dual,
// ⟨column l of P, column i of Q⟩ = δ_{li}, the map v ↦ Pv loses at most a
// fixed factor of length: |v|² ≤ (Σ_i |column i of Q|²)|Pv|². The duality
// says QᵀP = I, so each coordinate v(i) is the form of column i of Q
// against Pv; Cauchy–Schwarz bounds its square, and the bounds add up.
var LatticeStretch = latticeStretchThm{family.Add(registry.ProofEntry{
	Name: "LatticeStretch",
	Key:  "prop_4290b86aa4cb1b5b",
	Build: family.Sections(Statement{
		Binders: "∀n:num. ∀P Q:(num → num → real). ∀v:(num → real).",
		Hypotheses: []string{
			"∀i j:num. i < n ∧ j < n ⇒ poisson_dot(n, transpose(P, i), transpose(Q, j)) = COND(i = j, &1, &0)",
		},
		Conclusion: "poisson_dot(n, v, v) ≤ " +
			"(Σ_{i<n} poisson_dot(n, transpose(Q, i), transpose(Q, i))) * " +
			"poisson_dot(n, poisson_linear(n, P, v), poisson_linear(n, P, v))",
	}, func(ctx *Script, headline string) *GoalStackNode {
		recovered := ctx.Lemma(Statement{
			Binders: "∀n:num. ∀P Q:(num → num → real). ∀v:(num → real). ∀i:num.",
			Hypotheses: []string{
				"∀i j:num. i < n ∧ j < n ⇒ poisson_dot(n, transpose(P, i), transpose(Q, j)) = COND(i = j, &1, &0)",
				"i < n",
			},
			Conclusion: "poisson_dot(n, transpose(Q, i), poisson_linear(n, P, v)) = v(i)",
		}, func(
			a *Argument,
			n *Expr[Nat],
			P, Q *Expr[Fun2[Nat, Nat, Real]],
			v *Expr[Fun[Nat, Real]],
			i *Expr[Nat],
			dual, below Fact,
		) {
			rows := a.TermAs[Set[Nat]]("{j:num | j < n}")
			inner := a.Have(
				"Q(j, i) times the jth coordinate of Pv is the sum of the Q(j, i)P(j, l)v(l)",
				Statement{
					Binders: "∀j:num.",
					Hypotheses: []string{
						"j ∈ {j:num | j < n}",
					},
					Conclusion: "Q(j, i) * COND(j < n, Σ_{l<n} P(j, l) * v(l), &0) = " +
						"Σ_{l<n} Q(j, i) * (P(j, l) * v(l))",
				},
				Derive(func(b *Argument) {
					b.FixAs[Nat]("j")
					inRange := b.Assume()
					b.Show(
						"below n the coordinate is the row of P against v",
						By(
							inRange,
							real_sum.ScalarLeft.At(
								b.TermAs[Real]("Q(j, i)"),
								b.TermAs[Fun[Nat, Real]]("λl:num. P(j, l) * v(l)"),
								rows)))
				}))
			distributed := a.Have(
				"the form against Pv is the double sum of the Q(j, i)P(j, l)v(l)",
				"poisson_dot(n, transpose(Q, i), poisson_linear(n, P, v)) = "+
					"Σ_{j<n} Σ_{l<n} Q(j, i) * (P(j, l) * v(l))",
				Simp(Fwd(PoissonDotDef), Fwd(PoissonLinearDef), Fwd(matrix.TransposeDef)),
				By(
					inner,
					real_sum.Congruence.At(
						rows,
						a.TermAs[Fun[Nat, Real]]("λj:num. Q(j, i) * COND(j < n, Σ_{l<n} P(j, l) * v(l), &0)"),
						a.TermAs[Fun[Nat, Real]]("λj:num. Σ_{l<n} Q(j, i) * (P(j, l) * v(l))"))))
			swapped := a.Have(
				"exchange the two sums",
				"Σ_{j<n} Σ_{l<n} Q(j, i) * (P(j, l) * v(l)) = Σ_{l<n} Σ_{j<n} Q(j, i) * (P(j, l) * v(l))",
				By(
					num_segment.FiniteBelowStrict.At(n),
					real_sum.Swap.At(
						rows, rows, a.TermAs[Fun2[Nat, Nat, Real]]("λj:num. λl:num. Q(j, i) * (P(j, l) * v(l))"))))
			columns := a.Have(
				"for each l the inner sum is ⟨column l of P, column i of Q⟩ v(l) = δ_{li} v(l)",
				"∀l:num. l ∈ {l:num | l < n} ⇒ Σ_{j<n} Q(j, i) * (P(j, l) * v(l)) = COND(l = i, v(i), &0)",
				Derive(func(b *Argument) {
					l := b.FixAs[Nat]("l")
					inRange := b.Assume()
					lBelow := b.Have(
						"l < n",
						"l < n",
						By(inRange))
					form := b.Have(
						"the inner sum is the form of the two columns times v(l)",
						"Σ_{j<n} Q(j, i) * (P(j, l) * v(l)) = poisson_dot(n, transpose(P, l), transpose(Q, i)) * v(l)",
						Simp(Fwd(PoissonDotDef), Fwd(matrix.TransposeDef)),
						ByArith(real_sum.ScalarRight.At(
							b.TermAs[Real]("v(l)"),
							b.TermAs[Fun[Nat, Real]]("λj:num. P(j, l) * Q(j, i)"),
							rows)))
					b.Show(
						"the columns are dual",
						ByArith(below, lBelow, form, dual.At(l, i)))
				}))
			a.Show(
				"only l = i survives",
				By(
					columns,
					below,
					swapped,
					distributed,
					real_sum.Congruence.At(
						rows,
						a.TermAs[Fun[Nat, Real]]("λl:num. Σ_{j<n} Q(j, i) * (P(j, l) * v(l))"),
						a.TermAs[Fun[Nat, Real]]("λl:num. COND(l = i, v(i), &0)")),
					real_sum.Delta.At(a.TermAs[Real]("v(i)"), rows, i)))
		})
		return ctx.Theorem(headline, func(
			a *Argument,
			n *Expr[Nat],
			P, Q *Expr[Fun2[Nat, Nat, Real]],
			v *Expr[Fun[Nat, Real]],
			dual Fact,
		) {
			image := a.TermAs[Fun[Nat, Real]]("poisson_linear(n, P, v)")
			coordinates := a.TermAs[Set[Nat]]("{i:num | i < n}")
			each := a.Have(
				"each v(i)² is at most |column i of Q|² |Pv|²",
				Statement{
					Binders: "∀i:num.",
					Hypotheses: []string{
						"i ∈ {i:num | i < n}",
					},
					Conclusion: "v(i) * v(i) ≤ " +
						"poisson_dot(n, transpose(Q, i), transpose(Q, i)) * " +
						"poisson_dot(n, poisson_linear(n, P, v), poisson_linear(n, P, v))",
				},
				Derive(func(b *Argument) {
					i := b.FixAs[Nat]("i")
					inRange := b.Assume()
					column := b.TermAs[Fun[Nat, Real]]("transpose(Q, i)")
					b.Show(
						"v(i) is the form of column i of Q against Pv, and Cauchy–Schwarz",
						ByArith(
							At(recovered, n, P, Q, v, i),
							dual,
							b.Have(
								"i < n",
								"i < n",
								By(inRange)),
							At(euclidean.CauchySchwarzSquared, n, column, image),
							At(euclidean.DotIsSum, n, column, image),
							At(euclidean.DotIsSum, n, column, column),
							At(euclidean.DotIsSum, n, image, image),
							PoissonDotDef.At(n, column, image),
							PoissonDotDef.At(n, column, column),
							PoissonDotDef.At(n, image, image)))
				}))
			a.Show(
				"add up over the coordinates",
				ByArith(
					PoissonDotDef.At(n, v, v),
					num_segment.FiniteBelowStrict.At(n),
					each,
					real_sum.Monotone.At(
						coordinates,
						a.TermAs[Fun[Nat, Real]]("λi:num. v(i) * v(i)"),
						a.TermAs[Fun[Nat, Real]]("λi:num. "+
							"    poisson_dot(n, transpose(Q, i), transpose(Q, i)) * "+
							"    poisson_dot(n, poisson_linear(n, P, v), poisson_linear(n, P, v))")),
					real_sum.ScalarRight.At(
						a.TermAs[Real]("poisson_dot(n, poisson_linear(n, P, v), poisson_linear(n, P, v))"),
						a.TermAs[Fun[Nat, Real]]("λi:num. poisson_dot(n, transpose(Q, i), transpose(Q, i))"),
						coordinates)))
		})
	}),
})}

// LatticeGaussianSum — a Gaussian e^{−δ|y|²} summed over finitely many
// points y of the lattice of P stays below a bound that depends only on δ
// and the dual matrix Q. Writing y = Pk for an integer vector k, the stretch
// bound |k|² ≤ B|Pk|², B = Σ_i |column i of Q|², gives e^{−δ|Pk|²} ≤
// Π_j e^{−c k(j)²} with c = δ/(1 + B); a finite part of the lattice is the
// image of a finite set of index vectors on which k ↦ Pk is one-to-one, and
// over those the products add up to at most (2/(1 − e^{−c}))ⁿ
// (IndexProductSumBound, IntegerGaussianSum).
var LatticeGaussianSum = latticeGaussianSumThm{family.Add(registry.ProofEntry{
	Name: "LatticeGaussianSum",
	Key:  "prop_4215ae70bfa572ca",
	Build: family.Theorem(Statement{
		Binders: "∀n:num. ∀P Q:(num → num → real). ∀δ:real. ∀S:set(num → real).",
		Hypotheses: []string{
			"∀i j:num. i < n ∧ j < n ⇒ poisson_dot(n, transpose(P, i), transpose(Q, j)) = COND(i = j, &1, &0)",
			"&0 < δ",
			"finite(S)",
			"S ⊆ poisson_lattice(n, P)",
		},
		Conclusion: "Σ_{y∈S} exp(-δ * poisson_dot(n, y, y)) ≤ (&2 / (&1 - exp(-«rate»))) ^ n",
		Abbrev: Abbrev{
			{Name: "rate", Text: "δ / (&1 + Σ_{i<n} poisson_dot(n, transpose(Q, i), transpose(Q, i)))"},
		},
	}, func(
		a *Argument,
		n *Expr[Nat],
		P, Q *Expr[Fun2[Nat, Nat, Real]],
		δ *Expr[Real],
		S *Expr[Set[Fun[Nat, Real]]],
		dual, positive, finite, inLattice Fact,
	) {
		rows := a.TermAs[Set[Nat]]("{j:num | j < n}")
		spread := a.Have(
			"the sum B of the squared columns of Q is nonnegative",
			"&0 ≤ Σ_{i<n} poisson_dot(n, transpose(Q, i), transpose(Q, i))",
			By(
				PoissonDotSelfNonneg,
				real_sum.Nonneg.At(
					a.TermAs[Set[Nat]]("{i:num | i < n}"),
					a.TermAs[Fun[Nat, Real]]("λi:num. poisson_dot(n, transpose(Q, i), transpose(Q, i))"))))
		c, cDef := a.LetAs[Real]("c", "«rate»")
		cPositive := a.Have(
			"c = δ/(1 + B) is positive",
			"&0 < c",
			ByArith(cDef, spread, positive))
		lattice := a.TermAs[Fun[Fun[Nat, Int], Fun[Nat, Real]]](
			"λk:num → int. poisson_linear(n, P, λj:num. real_of_int(k(j)))")
		point := a.Have(
			"at a lattice point Pk the Gaussian is at most the product of the e^{−c k(j)²}",
			"∀k:num → int. "+
				"    exp(-δ * "+
				"        poisson_dot(n, "+
				"            poisson_linear(n, P, λj:num. real_of_int(k(j))), "+
				"            poisson_linear(n, P, λj:num. real_of_int(k(j))))) ≤ "+
				"    Π_{j<n} exp(-c * real_of_int(k(j)) ^ 2)",
			Derive(func(b *Argument) {
				b.FixAs[Fun[Nat, Int]]("k")
				coords := b.TermAs[Fun[Nat, Real]]("λj:num. real_of_int(k(j))")
				image := b.TermAs[Fun[Nat, Real]]("poisson_linear(n, P, λj:num. real_of_int(k(j)))")
				length := b.TermAs[Real]("poisson_dot(n, λj:num. real_of_int(k(j)), λj:num. real_of_int(k(j)))")
				product := b.Have(
					"the product of the e^{−c k(j)²} is e^{−c|k|²}",
					"Π_{j<n} exp(-c * real_of_int(k(j)) ^ 2) = "+
						"exp(-c * poisson_dot(n, λj:num. real_of_int(k(j)), λj:num. real_of_int(k(j))))",
					ByArith(
						num_segment.FiniteBelowStrict.At(n),
						real_exp_log.ProductExp.At(rows, b.TermAs[Fun[Nat, Real]]("λj:num. -c * real_of_int(k(j)) ^ 2")),
						PoissonDotDef.At(n, coords, coords),
						real_sum.ScalarLeft.At(
							b.TermAs[Real]("-c"),
							b.TermAs[Fun[Nat, Real]]("λj:num. real_of_int(k(j)) * real_of_int(k(j))"),
							rows)))
				stretch := b.Have(
					"|k|² ≤ B|Pk|²",
					"poisson_dot(n, λj:num. real_of_int(k(j)), λj:num. real_of_int(k(j))) ≤ "+
						"(Σ_{i<n} poisson_dot(n, transpose(Q, i), transpose(Q, i))) * "+
						"poisson_dot(n, "+
						"    poisson_linear(n, P, λj:num. real_of_int(k(j))), "+
						"    poisson_linear(n, P, λj:num. real_of_int(k(j))))",
					By(dual, LatticeStretch.At(n, P, Q, coords)))
				stretched := b.Have(
					"so c|k|² ≤ c(1 + B)|Pk|² = δ|Pk|²",
					"c * poisson_dot(n, λj:num. real_of_int(k(j)), λj:num. real_of_int(k(j))) ≤ "+
						"δ * "+
						"poisson_dot(n, "+
						"    poisson_linear(n, P, λj:num. real_of_int(k(j))), "+
						"    poisson_linear(n, P, λj:num. real_of_int(k(j))))",
					ByArith(
						PoissonDotSelfNonneg.At(n, image),
						stretch,
						cDef,
						cPositive,
						spread,
						real_order_ring.LessEqMulLeft.At(
							c,
							length,
							b.TermAs[Real]("(Σ_{i<n} poisson_dot(n, transpose(Q, i), transpose(Q, i))) * "+
								"poisson_dot(n, "+
								"    poisson_linear(n, P, λj:num. real_of_int(k(j))), "+
								"    poisson_linear(n, P, λj:num. real_of_int(k(j))))"))))
				b.Show(
					"the exponential is increasing",
					ByArith(
						product,
						stretched,
						real_exp_log.ExpLessIff.At(
							b.TermAs[Real]("-c * poisson_dot(n, λj:num. real_of_int(k(j)), λj:num. real_of_int(k(j)))"),
							b.TermAs[Real]("-δ * "+
								"poisson_dot(n, "+
								"    poisson_linear(n, P, λj:num. real_of_int(k(j))), "+
								"    poisson_linear(n, P, λj:num. real_of_int(k(j))))"))))
			}))
		bound := a.TermAs[Real]("&2 / (&1 - exp(-c))")
		indexed := a.Have(
			"over a finite set of index vectors on which k ↦ Pk is one-to-one the sum is at most the bound",
			Statement{
				Binders: "∀u:set(num → int).",
				Hypotheses: []string{
					"finite(u)",
					"u ⊆ poisson_indices(n)",
					"injective_on(u, λk:num → int. poisson_linear(n, P, λj:num. real_of_int(k(j))))",
				},
				Conclusion: "Σ_{y∈image(λk:num → int. poisson_linear(n, P, λj:num. real_of_int(k(j))), u)} exp(-δ * poisson_dot(n, y, y)) ≤ " +
					"(&2 / (&1 - exp(-c))) ^ n",
			},
			Derive(func(b *Argument) {
				u := b.FixAs[Set[Fun[Nat, Int]]]("u")
				given := b.Conjuncts(
					b.Assume(),
					"u is finite",
					"u consists of index vectors",
					"k ↦ Pk is one-to-one on u")
				onLattice := b.TermAs[Fun[Fun[Nat, Int], Real]](
					"λk:num → int. " +
						"    exp(-δ * " +
						"        poisson_dot(n, " +
						"            poisson_linear(n, P, λj:num. real_of_int(k(j))), " +
						"            poisson_linear(n, P, λj:num. real_of_int(k(j)))))")
				products := b.TermAs[Fun[Fun[Nat, Int], Real]](
					"λk:num → int. Π_{j<n} exp(-c * real_of_int(k(j)) ^ 2)")
				reindexed := b.Have(
					"the sum over the image is the sum over u",
					"Σ_{y∈image(λk:num → int. poisson_linear(n, P, λj:num. real_of_int(k(j))), u)} exp(-δ * poisson_dot(n, y, y)) = "+
						"Σ_{k∈u} exp(-δ * poisson_dot(n, poisson_linear(n, P, λj:num. real_of_int(k(j))), poisson_linear(n, P, λj:num. real_of_int(k(j)))))",
					By(
						given[2],
						real_sum.Image.At(
							u, lattice, b.TermAs[Fun[Fun[Nat, Real], Real]]("λy:num → real. exp(-δ * poisson_dot(n, y, y))")),
						functions.ComposeApply))
				dominated := b.Have(
					"term by term it is at most the sum of the products",
					"Σ_{k∈u} exp(-δ * poisson_dot(n, poisson_linear(n, P, λj:num. real_of_int(k(j))), poisson_linear(n, P, λj:num. real_of_int(k(j))))) ≤ "+
						"Σ_{k∈u} Π_{j<n} exp(-c * real_of_int(k(j)) ^ 2)",
					By(given[0], point, real_sum.Monotone.At(u, onLattice, products)))
				oneDimensional := b.Have(
					"the values e^{−cm²} are positive and their finite sums at most 2/(1 − e^{−c})",
					"(∀m:int. &0 ≤ exp(-c * real_of_int(m) ^ 2)) ∧ "+
						"(∀U:set(int). finite(U) ⇒ Σ_{m∈U} exp(-c * real_of_int(m) ^ 2) ≤ &2 / (&1 - exp(-c)))",
					ByArith(cPositive, real_exp_log.ExpPositive, At(IntegerGaussianSum, c)))
				summed := b.Have(
					"so the products add up to at most (2/(1 − e^{−c}))ⁿ",
					"Σ_{k∈u} Π_{j<n} exp(-c * real_of_int(k(j)) ^ 2) ≤ (&2 / (&1 - exp(-c))) ^ n",
					By(
						given[0],
						given[1],
						oneDimensional,
						IndexProductSumBound.At(
							b.TermAs[Fun[Int, Real]]("λm:int. exp(-c * real_of_int(m) ^ 2)"), bound, n, u)))
				b.Show(
					"chain the three",
					ByArith(reindexed, dominated, summed))
			}))
		a.Show(
			"a finite part of the lattice is such an image",
			By(
				finite,
				indexed,
				a.Have(
					"S lies in the image of the index vectors",
					"S ⊆ image(λk:num → int. poisson_linear(n, P, λj:num. real_of_int(k(j))), poisson_indices(n))",
					By(inLattice, PoissonLatticeDef.At(n, P))),
				finite_set.ForallFiniteSubsetImageInj.At(
					a.TermAs[Fun[Set[Fun[Nat, Real]], Bool]](
						"λt:set(num → real). Σ_{y∈t} exp(-δ * poisson_dot(n, y, y)) ≤ (&2 / (&1 - exp(-c))) ^ n"),
					lattice,
					a.TermAs[Set[Fun[Nat, Int]]]("poisson_indices(n)"))))
	}),
})}

// LatticeTails — the periodized Gaussians and the dual sums converge
// absolutely and uniformly in the widths u(j) ∈ [a, R] and the shifts
// |x(j)| ≤ R: outside one finite set F of points of either lattice, every
// finite set S of further lattice points carries less than ε of the sum of
// the moduli. GaussianEnvelope bounds each term by a fixed multiple of a
// Gaussian e^{−c|y|²} in the lattice point y; the columns of M and N are
// dual (DualColumns), so LatticeGaussianSum bounds the finite sums of those
// Gaussians over either lattice, and PartialSumTail turns the bound into a
// finite set beyond which they are below ε divided by the multiple.
var LatticeTails = latticeTailsThm{family.Add(registry.ProofEntry{
	Name: "LatticeTails",
	Key:  "prop_4e514abe8cca034c",
	Build: family.Theorem(Statement{
		Binders: "∀n:num. ∀M N:(num → num → real). ∀J:set(num). ∀a R ε:real.",
		Hypotheses: []string{
			"determinant(real_ring, n, M) ≠ &0",
			"∀i j:num. i < n ∧ j < n ⇒ poisson_dot(n, M(i), N(j)) = COND(i = j, &1, &0)",
			"&0 < a",
			"&0 < R",
			"&0 < ε",
		},
		Conclusion: "∃F:set(num → real). " +
			"    finite(F) ∧ " +
			"    (∀S:set(num → real). ∀u x:(num → real). " +
			"        finite(S) ∧ " +
			"        S ⊆ poisson_lattice(n, M) ∖ F ∧ " +
			"        (∀j:num. j < n ⇒ a ≤ u(j) ∧ u(j) ≤ R ∧ |x(j)| ≤ R) ⇒ " +
			"        real_sum(S, λy:(num → real). |poisson_gaussian(n, u, J, λj:num. y(j) + x(j))|) < ε) ∧ " +
			"    (∀S:set(num → real). ∀u x:(num → real). " +
			"        finite(S) ∧ " +
			"        S ⊆ poisson_lattice(n, N) ∖ F ∧ " +
			"        (∀j:num. j < n ⇒ a ≤ u(j) ∧ u(j) ≤ R ∧ |x(j)| ≤ R) ⇒ " +
			"        real_sum(S, λy:(num → real). |poisson_dual(n, u, J, λj:num. y(j) - x(j))|) < ε)",
		Abbrev: Abbrev{
			{Name: "gaussianScale", Text: "exp(&1 / (&2 * π) + π * a ^ 2 * R ^ 2 / &2) ^ n"},
			{Name: "dualScale", Text: "(exp(&1 / (&2 * π) + π / &2) / a) ^ n"},
		},
	}, func(
		arg *Argument,
		n *Expr[Nat],
		M, N *Expr[Fun2[Nat, Nat, Real]],
		J *Expr[Set[Nat]],
		a, R, ε *Expr[Real],
		nonsingular, dual, aPositive, RPositive, εPositive Fact,
	) {
		dualRows := arg.Simplified(dual, Fwd(PoissonDotDef))
		columns := arg.Have(
			"the columns of M and N are dual too",
			"∀i j:num. i < n ∧ j < n ⇒ poisson_dot(n, transpose(M, i), transpose(N, j)) = COND(i = j, &1, &0)",
			Derive(func(b *Argument) {
				i := b.FixAs[Nat]("i")
				j := b.FixAs[Nat]("j")
				within := b.Assume()
				b.Show(
					"the columns of M and N are dual as sums",
					Simp(Fwd(PoissonDotDef), Fwd(matrix.TransposeDef)),
					By(nonsingular, within, dualRows, determinant.DualColumns.At(n, M, N, i, j)))
			}))
		exchanged := arg.Have(
			"and so are those of N and M",
			"∀i j:num. i < n ∧ j < n ⇒ poisson_dot(n, transpose(N, i), transpose(M, j)) = COND(i = j, &1, &0)",
			Derive(func(b *Argument) {
				i := b.FixAs[Nat]("i")
				j := b.FixAs[Nat]("j")
				below := b.Assume()
				columnN, columnM :=
					b.TermAs[Fun[Nat, Real]]("transpose(N, i)"), b.TermAs[Fun[Nat, Real]]("transpose(M, j)")
				b.Show(
					"the form is symmetric",
					ByArith(
						below,
						columns.At(j, i),
						PoissonDotDef.At(n, columnN, columnM),
						PoissonDotDef.At(n, columnM, columnN)))
			}))
		gaussianExponent := arg.TermAs[Real]("&1 / (&2 * π) + π * a ^ 2 * R ^ 2 / &2")
		dualBase := arg.Have(
			"e^{1/(2π) + π/2}/a is positive",
			"&0 < exp(&1 / (&2 * π) + π / &2) / a",
			ByArith(aPositive, real_exp_log.ExpPositive.At(arg.TermAs[Real]("&1 / (&2 * π) + π / &2"))))
		rates := arg.Conjuncts(
			arg.Have(
				"the two Gaussian rates and the two scales are positive",
				"&0 < π * a ^ 2 / &4 ∧ &0 < π / (&4 * R ^ 2) ∧ &0 < «gaussianScale» ∧ &0 < «dualScale»",
				ByArith(
					aPositive,
					RPositive,
					dualBase,
					real_trigonometry.PiBounds,
					real_exp_log.ExpPositive.At(gaussianExponent),
					real_pow.PowPos.At(arg.TermAs[Real]("exp(&1 / (&2 * π) + π * a ^ 2 * R ^ 2 / &2)"), n),
					real_pow.PowPos.At(arg.TermAs[Real]("exp(&1 / (&2 * π) + π / &2) / a"), n))),
			"the rate πa²/4 is positive",
			"so is π/(4R²)",
			"the Gaussian scale is positive",
			"so is the dual scale")
		gaussianRate, dualRate := arg.TermAs[Real]("π * a ^ 2 / &4"), arg.TermAs[Real]("π / (&4 * R ^ 2)")
		gaussianSums := arg.Have(
			"finite parts of the lattice of M carry Gaussian sums at most C_M",
			Statement{
				Binders: "∀F:set(num → real).",
				Hypotheses: []string{
					"finite(F)",
					"F ⊆ poisson_lattice(n, M)",
				},
				Conclusion: "Σ_{y∈F} exp(-(π * a ^ 2 / &4) * poisson_dot(n, y, y)) ≤ " +
					"(&2 / " +
					"    (&1 - " +
					"        exp(-(π * " +
					"                a ^ 2 / " +
					"                &4 / " +
					"                (&1 + Σ_{i<n} poisson_dot(n, transpose(N, i), transpose(N, i))))))) ^ " +
					"n",
			},
			By(columns, rates[0], At(LatticeGaussianSum, n, M, N, gaussianRate)))
		dualSums := arg.Have(
			"finite parts of the lattice of N carry Gaussian sums at most C_N",
			Statement{
				Binders: "∀F:set(num → real).",
				Hypotheses: []string{
					"finite(F)",
					"F ⊆ poisson_lattice(n, N)",
				},
				Conclusion: "Σ_{y∈F} exp(-(π / (&4 * R ^ 2)) * poisson_dot(n, y, y)) ≤ " +
					"(&2 / " +
					"    (&1 - " +
					"        exp(-(π / " +
					"                (&4 * R ^ 2) / " +
					"                (&1 + Σ_{i<n} poisson_dot(n, transpose(M, i), transpose(M, i))))))) ^ " +
					"n",
			},
			By(exchanged, rates[1], At(LatticeGaussianSum, n, N, M, dualRate)))
		gaussianGap := arg.Have(
			"ε over the Gaussian scale is positive",
			"&0 < ε / «gaussianScale»",
			ByArith(εPositive, rates[2]))
		dualGap := arg.Have(
			"ε over the dual scale is positive",
			"&0 < ε / «dualScale»",
			ByArith(εPositive, rates[3]))
		latticeM := arg.TermAs[Set[Fun[Nat, Real]]]("poisson_lattice(n, M)")
		latticeN := arg.TermAs[Set[Fun[Nat, Real]]]("poisson_lattice(n, N)")
		F0, gaussianTail := arg.ObtainAs[Set[Fun[Nat, Real]]](
			"beyond a finite F₀ in the lattice of M the Gaussian sums are below ε over the Gaussian scale",
			"∃F:set(num → real). "+
				"    finite(F) ∧ "+
				"    F ⊆ poisson_lattice(n, M) ∧ "+
				"    (∀S:set(num → real). "+
				"        finite(S) ∧ S ⊆ poisson_lattice(n, M) ∖ F ⇒ "+
				"        Σ_{y∈S} exp(-(π * a ^ 2 / &4) * poisson_dot(n, y, y)) < ε / «gaussianScale»)",
			By(
				gaussianSums,
				gaussianGap,
				real_series.PartialSumTail.At(
					latticeM,
					arg.TermAs[Fun[Fun[Nat, Real], Real]](
						"λy:num → real. exp(-(π * a ^ 2 / &4) * poisson_dot(n, y, y))"),
					arg.TermAs[Real](
						"(&2 / "+
							"    (&1 - "+
							"        exp(-(π * "+
							"                a ^ 2 / "+
							"                &4 / "+
							"                (&1 + Σ_{i<n} poisson_dot(n, transpose(N, i), transpose(N, i))))))) ^ "+
							"n"),
					arg.TermAs[Real]("ε / «gaussianScale»"))),
			Named("F₀"))
		F1, dualTail := arg.ObtainAs[Set[Fun[Nat, Real]]](
			"beyond a finite F₁ in the lattice of N the Gaussian sums are below ε over the dual scale",
			"∃F:set(num → real). "+
				"    finite(F) ∧ "+
				"    F ⊆ poisson_lattice(n, N) ∧ "+
				"    (∀S:set(num → real). "+
				"        finite(S) ∧ S ⊆ poisson_lattice(n, N) ∖ F ⇒ "+
				"        Σ_{y∈S} exp(-(π / (&4 * R ^ 2)) * poisson_dot(n, y, y)) < ε / «dualScale»)",
			By(
				dualSums,
				dualGap,
				real_series.PartialSumTail.At(
					latticeN,
					arg.TermAs[Fun[Fun[Nat, Real], Real]](
						"λy:num → real. exp(-(π / (&4 * R ^ 2)) * poisson_dot(n, y, y))"),
					arg.TermAs[Real](
						"(&2 / "+
							"    (&1 - "+
							"        exp(-(π / "+
							"                (&4 * R ^ 2) / "+
							"                (&1 + Σ_{i<n} poisson_dot(n, transpose(M, i), transpose(M, i))))))) ^ "+
							"n"),
					arg.TermAs[Real]("ε / «dualScale»"))),
			Named("F₁"))
		inM := arg.Conjuncts(
			gaussianTail,
			"F₀ is finite",
			"F₀ lies in the lattice of M",
			"beyond F₀ the sums are small")
		inN := arg.Conjuncts(
			dualTail,
			"F₁ is finite",
			"F₁ lies in the lattice of N",
			"beyond F₁ the sums are small")
		arg.Take(arg.Term("F₀ ∪ F₁"))
		finiteUnion := arg.Have(
			"F₀ ∪ F₁ is finite",
			"finite(F₀ ∪ F₁)",
			By(inM[0], inN[0], finite_set.FiniteUnionImp.At(F0, F1)))
		gaussianBound := arg.Have(
			"off F₀ ∪ F₁ the periodized Gaussians are below ε",
			Statement{
				Binders: "∀S:set(num → real). ∀u x:(num → real).",
				Hypotheses: []string{
					"finite(S)",
					"S ⊆ poisson_lattice(n, M) ∖ (F₀ ∪ F₁)",
					"∀j:num. j < n ⇒ a ≤ u(j) ∧ u(j) ≤ R ∧ |x(j)| ≤ R",
				},
				Conclusion: "real_sum(S, λy:(num → real). |poisson_gaussian(n, u, J, λj:num. y(j) + x(j))|) < ε",
			},
			Derive(func(b *Argument) {
				S := b.FixAs[Set[Fun[Nat, Real]]]("S")
				u := b.FixAs[Fun[Nat, Real]]("u")
				x := b.FixAs[Fun[Nat, Real]]("x")
				given := b.Conjuncts(
					b.Assume(),
					"S is finite",
					"S lies in the lattice of M off F₀ ∪ F₁",
					"the widths lie in [a, R] and the shifts within R")
				small := b.Have(
					"S lies off F₀, so its Gaussian sum is below ε over the Gaussian scale",
					"Σ_{y∈S} exp(-(π * a ^ 2 / &4) * poisson_dot(n, y, y)) < ε / «gaussianScale»",
					By(
						given[0],
						b.Have(
							"S ⊆ lattice(M) ∖ F₀",
							"S ⊆ poisson_lattice(n, M) ∖ F₀",
							BySets(given[1])),
						inM[2].At(S)))
				each := b.Have(
					"each term is at most the Gaussian scale times e^{−(πa²/4)|y|²}",
					Statement{
						Binders: "∀y:(num → real).",
						Hypotheses: []string{
							"y ∈ S",
						},
						Conclusion: "|poisson_gaussian(n, u, J, λj:num. y(j) + x(j))| ≤ " +
							"«gaussianScale» * exp(-(π * a ^ 2 / &4) * poisson_dot(n, y, y))",
					},
					Derive(func(c *Argument) {
						y := c.FixAs[Fun[Nat, Real]]("y")
						c.Assume()
						c.Show(
							"by the Gaussian envelope",
							By(given[2], aPositive, GaussianEnvelope.At(n, a, R, u, x, y, J)))
					}))
				b.Show(
					"summing, the sum of the moduli is below the scale times ε over the scale",
					ByArith(
						given[0],
						each,
						small,
						rates[2],
						real_sum.Monotone.At(
							S,
							b.TermAs[Fun[Fun[Nat, Real], Real]](
								"λy:num → real. |poisson_gaussian(n, u, J, λj:num. y(j) + x(j))|"),
							b.TermAs[Fun[Fun[Nat, Real], Real]](
								"λy:num → real. «gaussianScale» * exp(-(π * a ^ 2 / &4) * poisson_dot(n, y, y))")),
						real_sum.ScalarLeft.At(
							b.TermAs[Real]("«gaussianScale»"),
							b.TermAs[Fun[Fun[Nat, Real], Real]]("λy:num → real. exp(-(π * a ^ 2 / &4) * poisson_dot(n, y, y))"),
							S)))
			}))
		dualBound := arg.Have(
			"off F₀ ∪ F₁ the dual sums are below ε",
			Statement{
				Binders: "∀S:set(num → real). ∀u x:(num → real).",
				Hypotheses: []string{
					"finite(S)",
					"S ⊆ poisson_lattice(n, N) ∖ (F₀ ∪ F₁)",
					"∀j:num. j < n ⇒ a ≤ u(j) ∧ u(j) ≤ R ∧ |x(j)| ≤ R",
				},
				Conclusion: "real_sum(S, λy:(num → real). |poisson_dual(n, u, J, λj:num. y(j) - x(j))|) < ε",
			},
			Derive(func(b *Argument) {
				S := b.FixAs[Set[Fun[Nat, Real]]]("S")
				u := b.FixAs[Fun[Nat, Real]]("u")
				x := b.FixAs[Fun[Nat, Real]]("x")
				given := b.Conjuncts(
					b.Assume(),
					"S is finite",
					"S lies in the lattice of N off F₀ ∪ F₁",
					"the widths lie in [a, R] and the shifts within R")
				small := b.Have(
					"S lies off F₁, so its Gaussian sum is below ε over the dual scale",
					"Σ_{y∈S} exp(-(π / (&4 * R ^ 2)) * poisson_dot(n, y, y)) < ε / «dualScale»",
					By(
						given[0],
						b.Have(
							"S ⊆ lattice(N) ∖ F₁",
							"S ⊆ poisson_lattice(n, N) ∖ F₁",
							BySets(given[1])),
						inN[2].At(S)))
				each := b.Have(
					"each term is at most the dual scale times e^{−(π/(4R²))|y|²}",
					Statement{
						Binders: "∀y:(num → real).",
						Hypotheses: []string{
							"y ∈ S",
						},
						Conclusion: "|poisson_dual(n, u, J, λj:num. y(j) - x(j))| ≤ " +
							"«dualScale» * exp(-(π / (&4 * R ^ 2)) * poisson_dot(n, y, y))",
					},
					Derive(func(c *Argument) {
						y := c.FixAs[Fun[Nat, Real]]("y")
						c.Assume()
						c.Show(
							"by the Gaussian envelope",
							By(given[2], aPositive, GaussianEnvelope.At(n, a, R, u, x, y, J)))
					}))
				b.Show(
					"summing, the sum of the moduli is below the scale times ε over the scale",
					ByArith(
						given[0],
						each,
						small,
						rates[3],
						real_sum.Monotone.At(
							S,
							b.TermAs[Fun[Fun[Nat, Real], Real]]("λy:num → real. |poisson_dual(n, u, J, λj:num. y(j) - x(j))|"),
							b.TermAs[Fun[Fun[Nat, Real], Real]](
								"λy:num → real. «dualScale» * exp(-(π / (&4 * R ^ 2)) * poisson_dot(n, y, y))")),
						real_sum.ScalarLeft.At(
							b.TermAs[Real]("«dualScale»"),
							b.TermAs[Fun[Fun[Nat, Real], Real]](
								"λy:num → real. exp(-(π / (&4 * R ^ 2)) * poisson_dot(n, y, y))"),
							S)))
			}))
		arg.Show(
			"F₀ ∪ F₁ serves both lattices",
			By(finiteUnion, gaussianBound, dualBound))
	}),
})}

// ColumnForm — when the columns of P and Q are dual, column i of Q recovers
// the coordinate v(i) from Pv: ⟨column i of Q, Pv⟩ = Σ_j Σ_l Q(j, i)P(j, l)v(l);
// exchanging the sums, the inner sum over j is the form of column l of P
// against column i of Q, which is δ_{li}, and only l = i survives.
var ColumnForm = columnFormThm{family.Add(registry.ProofEntry{
	Name: "ColumnForm",
	Key:  "prop_bb984de03401736f",
	Build: family.Theorem(Statement{
		Binders: "∀n:num. ∀P Q:(num → num → real). ∀v:(num → real). ∀i:num.",
		Hypotheses: []string{
			"∀k l:num. k < n ∧ l < n ⇒ poisson_dot(n, transpose(P, k), transpose(Q, l)) = COND(k = l, &1, &0)",
			"i < n",
		},
		Conclusion: "poisson_dot(n, transpose(Q, i), poisson_linear(n, P, v)) = v(i)",
	}, func(
		a *Argument,
		n *Expr[Nat],
		P, Q *Expr[Fun2[Nat, Nat, Real]],
		v *Expr[Fun[Nat, Real]],
		i *Expr[Nat],
		dual, below Fact,
	) {
		rows := a.TermAs[Set[Nat]]("{j:num | j < n}")
		inner := a.Have(
			"Q(j, i) times the jth coordinate of Pv is the sum of the Q(j, i)P(j, l)v(l)",
			Statement{
				Binders: "∀j:num.",
				Hypotheses: []string{
					"j ∈ {j:num | j < n}",
				},
				Conclusion: "Q(j, i) * COND(j < n, Σ_{l<n} P(j, l) * v(l), &0) = " +
					"Σ_{l<n} Q(j, i) * (P(j, l) * v(l))",
			},
			Derive(func(b *Argument) {
				b.FixAs[Nat]("j")
				inRange := b.Assume()
				b.Show(
					"below n the coordinate is the row of P against v",
					By(
						inRange,
						real_sum.ScalarLeft.At(
							b.TermAs[Real]("Q(j, i)"),
							b.TermAs[Fun[Nat, Real]]("λl:num. P(j, l) * v(l)"),
							rows)))
			}))
		distributed := a.Have(
			"the form against Pv is the double sum of the Q(j, i)P(j, l)v(l)",
			"poisson_dot(n, transpose(Q, i), poisson_linear(n, P, v)) = "+
				"Σ_{j<n} Σ_{l<n} Q(j, i) * (P(j, l) * v(l))",
			Simp(Fwd(PoissonDotDef), Fwd(PoissonLinearDef), Fwd(matrix.TransposeDef)),
			By(
				inner,
				real_sum.Congruence.At(
					rows,
					a.TermAs[Fun[Nat, Real]]("λj:num. Q(j, i) * COND(j < n, Σ_{l<n} P(j, l) * v(l), &0)"),
					a.TermAs[Fun[Nat, Real]]("λj:num. Σ_{l<n} Q(j, i) * (P(j, l) * v(l))"))))
		swapped := a.Have(
			"exchange the two sums",
			"Σ_{j<n} Σ_{l<n} Q(j, i) * (P(j, l) * v(l)) = Σ_{l<n} Σ_{j<n} Q(j, i) * (P(j, l) * v(l))",
			By(
				num_segment.FiniteBelowStrict.At(n),
				real_sum.Swap.At(
					rows, rows, a.TermAs[Fun2[Nat, Nat, Real]]("λj:num. λl:num. Q(j, i) * (P(j, l) * v(l))"))))
		columns := a.Have(
			"for each l the inner sum is ⟨column l of P, column i of Q⟩ v(l) = δ_{li} v(l)",
			"∀l:num. l ∈ {l:num | l < n} ⇒ Σ_{j<n} Q(j, i) * (P(j, l) * v(l)) = COND(l = i, v(i), &0)",
			Derive(func(b *Argument) {
				l := b.FixAs[Nat]("l")
				inRange := b.Assume()
				lBelow := b.Have(
					"l < n",
					"l < n",
					By(inRange))
				form := b.Have(
					"the inner sum is the form of the two columns times v(l)",
					"Σ_{j<n} Q(j, i) * (P(j, l) * v(l)) = poisson_dot(n, transpose(P, l), transpose(Q, i)) * v(l)",
					Simp(Fwd(PoissonDotDef), Fwd(matrix.TransposeDef)),
					ByArith(real_sum.ScalarRight.At(
						b.TermAs[Real]("v(l)"),
						b.TermAs[Fun[Nat, Real]]("λj:num. P(j, l) * Q(j, i)"),
						rows)))
				b.Show(
					"the columns are dual",
					ByArith(below, lBelow, form, dual.At(l, i)))
			}))
		a.Show(
			"only l = i survives",
			By(
				columns,
				below,
				swapped,
				distributed,
				real_sum.Congruence.At(
					rows,
					a.TermAs[Fun[Nat, Real]]("λl:num. Σ_{j<n} Q(j, i) * (P(j, l) * v(l))"),
					a.TermAs[Fun[Nat, Real]]("λl:num. COND(l = i, v(i), &0)")),
				real_sum.Delta.At(a.TermAs[Real]("v(i)"), rows, i)))
	}),
})}

// DualForms — when the columns of P and Q are dual, v ↦ Pv and w ↦ Qw
// preserve the form: ⟨Pv, Qw⟩ = ⟨v, w⟩. Writing the coordinates of Qw out,
// ⟨Pv, Qw⟩ = Σ_j Σ_l Q(j, l)(Pv)(j)w(l); exchanging the sums, the inner sum
// over j is ⟨column l of Q, Pv⟩ w(l) = v(l)w(l) (ColumnForm).
var DualForms = dualFormsThm{family.Add(registry.ProofEntry{
	Name: "DualForms",
	Key:  "prop_3af7d4aaad2cde04",
	Build: family.Theorem(Statement{
		Binders: "∀n:num. ∀P Q:(num → num → real). ∀v w:(num → real).",
		Hypotheses: []string{
			"∀i j:num. i < n ∧ j < n ⇒ poisson_dot(n, transpose(P, i), transpose(Q, j)) = COND(i = j, &1, &0)",
		},
		Conclusion: "poisson_dot(n, poisson_linear(n, P, v), poisson_linear(n, Q, w)) = " +
			"poisson_dot(n, v, w)",
	}, func(
		a *Argument,
		n *Expr[Nat],
		P, Q *Expr[Fun2[Nat, Nat, Real]],
		v, w *Expr[Fun[Nat, Real]],
		dual Fact,
	) {
		rows := a.TermAs[Set[Nat]]("{j:num | j < n}")
		image := a.TermAs[Fun[Nat, Real]]("poisson_linear(n, P, v)")
		inner := a.Have(
			"below n the jth coordinates multiply to the sum of the Q(j, l)(Pv)(j)w(l)",
			Statement{
				Binders: "∀j:num.",
				Hypotheses: []string{
					"j ∈ {j:num | j < n}",
				},
				Conclusion: "poisson_linear(n, P, v, j) * poisson_linear(n, Q, w, j) = " +
					"Σ_{l<n} Q(j, l) * poisson_linear(n, P, v, j) * w(l)",
			},
			Derive(func(b *Argument) {
				b.FixAs[Nat]("j")
				inRange := b.Assume()
				coordinate := b.Have(
					"the jth coordinate of Qw is the row of Q against w",
					"poisson_linear(n, Q, w, j) = poisson_dot(n, Q(j), w)",
					By(inRange, PoissonLinearDef.At(n, Q, w)))
				b.Show(
					"distribute (Pv)(j) over that sum",
					ByArith(
						coordinate,
						PoissonDotDef.At(n, b.TermAs[Fun[Nat, Real]]("Q(j)"), w),
						real_sum.ScalarLeft.At(
							b.TermAs[Real]("poisson_linear(n, P, v, j)"),
							b.TermAs[Fun[Nat, Real]]("λl:num. Q(j, l) * w(l)"),
							rows)))
			}))
		distributed := a.Have(
			"so the form is the double sum of the Q(j, l)(Pv)(j)w(l)",
			"poisson_dot(n, poisson_linear(n, P, v), poisson_linear(n, Q, w)) = "+
				"Σ_{j<n} Σ_{l<n} Q(j, l) * poisson_linear(n, P, v, j) * w(l)",
			By(
				inner,
				PoissonDotDef.At(n, image, a.TermAs[Fun[Nat, Real]]("poisson_linear(n, Q, w)")),
				real_sum.Congruence.At(
					rows,
					a.TermAs[Fun[Nat, Real]]("λj:num. poisson_linear(n, P, v, j) * poisson_linear(n, Q, w, j)"),
					a.TermAs[Fun[Nat, Real]]("λj:num. Σ_{l<n} Q(j, l) * poisson_linear(n, P, v, j) * w(l)"))))
		swapped := a.Have(
			"exchange the two sums",
			"Σ_{j<n} Σ_{l<n} Q(j, l) * poisson_linear(n, P, v, j) * w(l) = "+
				"Σ_{l<n} Σ_{j<n} Q(j, l) * poisson_linear(n, P, v, j) * w(l)",
			By(
				num_segment.FiniteBelowStrict.At(n),
				real_sum.Swap.At(
					rows,
					rows,
					a.TermAs[Fun2[Nat, Nat, Real]]("λj:num. λl:num. Q(j, l) * poisson_linear(n, P, v, j) * w(l)"))))
		columns := a.Have(
			"for each l the inner sum is ⟨column l of Q, Pv⟩ w(l) = v(l)w(l)",
			"∀l:num. l ∈ {l:num | l < n} ⇒ Σ_{j<n} Q(j, l) * poisson_linear(n, P, v, j) * w(l) = v(l) * w(l)",
			Derive(func(b *Argument) {
				l := b.FixAs[Nat]("l")
				inRange := b.Assume()
				recovered := b.Simplified(
					GroupPremises(
						dual,
						b.Have(
							"l < n",
							"l < n",
							By(inRange)),
						ColumnForm.At(n, P, Q, v, l)),
					Fwd(PoissonDotDef),
					Fwd(matrix.TransposeDef))
				b.Show(
					"column l of Q recovers v(l)",
					ByArith(
						recovered,
						real_sum.ScalarRight.At(
							b.TermAs[Real]("w(l)"),
							b.TermAs[Fun[Nat, Real]]("λj:num. Q(j, l) * poisson_linear(n, P, v, j)"),
							rows)))
			}))
		a.Show(
			"the sum of the v(l)w(l) is ⟨v, w⟩",
			By(
				columns,
				swapped,
				distributed,
				PoissonDotDef.At(n, v, w),
				real_sum.Congruence.At(
					rows,
					a.TermAs[Fun[Nat, Real]]("λl:num. Σ_{j<n} Q(j, l) * poisson_linear(n, P, v, j) * w(l)"),
					a.TermAs[Fun[Nat, Real]]("λl:num. v(l) * w(l)"))))
	}),
})}

// LatticeIndexing — when the columns of P and Q are dual, the integer index
// vectors of dimension n index the lattice of P one to one: m ↦ Pm is
// one-to-one on them, since column j of Q recovers m(j) from Pm below n
// (ColumnForm), and from n on every index vector is 0.
var LatticeIndexing = latticeIndexingThm{family.Add(registry.ProofEntry{
	Name: "LatticeIndexing",
	Key:  "prop_ec852051bd02a3c7",
	Build: family.Theorem(Statement{
		Binders: "∀n:num. ∀P Q:(num → num → real).",
		Hypotheses: []string{
			"∀i j:num. i < n ∧ j < n ⇒ poisson_dot(n, transpose(P, i), transpose(Q, j)) = COND(i = j, &1, &0)",
		},
		Conclusion: "injective_on(poisson_indices(n), " +
			"    λm:(num → int). poisson_linear(n, P, λj:num. real_of_int(m(j))))",
	}, func(
		a *Argument,
		n *Expr[Nat],
		P, Q *Expr[Fun2[Nat, Nat, Real]],
		dual Fact,
	) {
		a.Do(Unfold(functions.InjectiveOnDef))
		a.FixAs[Fun[Nat, Int]]("u")
		a.FixAs[Fun[Nat, Int]]("v")
		given := a.Conjuncts(
			a.Assume(),
			"u is an index vector",
			"so is v",
			"Pu = Pv")
		a.Do(Funext())
		j := a.FixAs[Nat]("j")
		a.Cases(a.Term("j < n"))
		a.When(
			"below n, column j of Q recovers u(j) and v(j) from Pu = Pv",
			func(c *Argument, below Fact) {
				c.Show(
					"u(j) = v(j), the reading being one-to-one",
					By(
						dual,
						below,
						given[2],
						ColumnForm.At(n, P, Q, c.TermAs[Fun[Nat, Real]]("λi:num. real_of_int(u(i))"), j),
						ColumnForm.At(n, P, Q, c.TermAs[Fun[Nat, Real]]("λi:num. real_of_int(v(i))"), j),
						real_int.RepresentativeInjective.At(c.TermAs[Int]("u(j)"), c.TermAs[Int]("v(j)"))))
			})
		a.Otherwise(
			"from n on both are 0",
			func(c *Argument, beyond Fact) {
				c.Show(
					"u(j) = 0 = v(j)",
					BySets(beyond, given[0], given[1], PoissonIndicesZeroTail.At(n), nat_order.NotLessThan))
			})
	}),
})}

// ShiftedGaussianSums — when the columns of M and N are dual, the moduli of
// the Gaussians with widths u(j) ∈ [a, R], shifted by an x with every
// |x(j)| ≤ R, add up over any finite part of the lattice of M to at most one
// bound, the Gaussian scale times the bound of LatticeGaussianSum at the rate
// πa²/4: GaussianEnvelope bounds each term by the scale times e^{−(πa²/4)|y|²}.
var ShiftedGaussianSums = shiftedGaussianSumsThm{family.Add(registry.ProofEntry{
	Name: "ShiftedGaussianSums",
	Key:  "prop_bf749b1c8d38adff",
	Build: family.Theorem(Statement{
		Binders: "∀n:num. " +
			"∀M N:(num → num → real). " +
			"∀J:set(num). " +
			"∀a R:real. " +
			"∀S:set(num → real). " +
			"∀u x:(num → real).",
		Hypotheses: []string{
			"∀i j:num. i < n ∧ j < n ⇒ poisson_dot(n, transpose(M, i), transpose(N, j)) = COND(i = j, &1, &0)",
			"&0 < a",
			"finite(S)",
			"S ⊆ poisson_lattice(n, M)",
			"∀j:num. j < n ⇒ a ≤ u(j) ∧ u(j) ≤ R ∧ |x(j)| ≤ R",
		},
		Conclusion: "Σ_{y∈S} |poisson_gaussian(n, u, J, λj:num. y(j) + x(j))| ≤ " +
			"«gaussianScale» * «latticeBound»",
		Abbrev: Abbrev{
			{Name: "gaussianScale", Text: "exp(&1 / (&2 * π) + π * a ^ 2 * R ^ 2 / &2) ^ n"},
			{Name: "latticeBound", Text: "(&2 / " +
				"    (&1 - " +
				"        exp(-(π * " +
				"                a ^ 2 / " +
				"                &4 / " +
				"                (&1 + Σ_{i<n} poisson_dot(n, transpose(N, i), transpose(N, i))))))) ^ " +
				"n"},
		},
	}, func(
		arg *Argument,
		n *Expr[Nat],
		M, N *Expr[Fun2[Nat, Nat, Real]],
		J *Expr[Set[Nat]],
		a, R *Expr[Real],
		S *Expr[Set[Fun[Nat, Real]]],
		u, x *Expr[Fun[Nat, Real]],
		columns, aPositive, finite, inLattice, ranges Fact,
	) {
		gaussianRate := arg.TermAs[Real]("π * a ^ 2 / &4")
		scale := arg.Have(
			"the Gaussian scale is positive",
			"&0 < «gaussianScale»",
			ByArith(
				real_pow.PowPos.At(arg.TermAs[Real]("exp(&1 / (&2 * π) + π * a ^ 2 * R ^ 2 / &2)"), n),
				real_exp_log.ExpPositive.At(arg.TermAs[Real]("&1 / (&2 * π) + π * a ^ 2 * R ^ 2 / &2"))))
		each := arg.Have(
			"each term is at most the Gaussian scale times e^{−(πa²/4)|y|²}",
			Statement{
				Binders: "∀y:(num → real).",
				Hypotheses: []string{
					"y ∈ S",
				},
				Conclusion: "|poisson_gaussian(n, u, J, λj:num. y(j) + x(j))| ≤ " +
					"«gaussianScale» * exp(-(π * a ^ 2 / &4) * poisson_dot(n, y, y))",
			},
			Derive(func(b *Argument) {
				y := b.FixAs[Fun[Nat, Real]]("y")
				b.Assume()
				b.Show(
					"by the Gaussian envelope",
					By(ranges, aPositive, GaussianEnvelope.At(n, a, R, u, x, y, J)))
			}))
		sums := arg.Have(
			"the Gaussian sum over S is at most the lattice bound",
			"Σ_{y∈S} exp(-(π * a ^ 2 / &4) * poisson_dot(n, y, y)) ≤ «latticeBound»",
			By(
				columns,
				arg.Have(
					"the rate πa²/4 is positive",
					"&0 < π * a ^ 2 / &4",
					ByArith(aPositive, real_trigonometry.PiBounds)),
				finite,
				inLattice,
				LatticeGaussianSum.At(n, M, N, gaussianRate, S)))
		arg.Show(
			"summing the bounds of the terms",
			ByArith(
				finite,
				each,
				scale,
				sums,
				real_sum.Monotone.At(
					S,
					arg.TermAs[Fun[Fun[Nat, Real], Real]](
						"λy:num → real. |poisson_gaussian(n, u, J, λj:num. y(j) + x(j))|"),
					arg.TermAs[Fun[Fun[Nat, Real], Real]](
						"λy:num → real. «gaussianScale» * exp(-(π * a ^ 2 / &4) * poisson_dot(n, y, y))")),
				real_sum.ScalarLeft.At(
					arg.TermAs[Real]("«gaussianScale»"),
					arg.TermAs[Fun[Fun[Nat, Real], Real]](
						"λy:num → real. exp(-(π * a ^ 2 / &4) * poisson_dot(n, y, y))"),
					S)))
	}),
})}

// IntegerSumBelow — a sum of n integers is an integer: by induction on n, the
// empty sum is 0 and one more term adds an integer.
var IntegerSumBelow = integerSumBelowThm{family.Add(registry.ProofEntry{
	Name: "IntegerSumBelow",
	Key:  "prop_96d8ef9a38570b70",
	Build: family.Theorem(Statement{
		Binders: "∀n:num. ∀f:(num → real).",
		Hypotheses: []string{
			"∀j:num. j < n ⇒ integer(f(j))",
		},
		Conclusion: "integer(Σ_{j<n} f(j))",
	}, func(a *Argument) {
		a.Induct("n")
		a.Base(
			"the empty sum is 0",
			By(real_sum.BelowClauses, real_int.IntegerOfNum.At(a.TermAs[Nat]("0"))))
		a.Step(
			"one more term adds an integer",
			func(b *Argument, ih Fact) {
				b.FixAs[Fun[Nat, Real]]("f")
				integers := b.Assume()
				b.Show(
					"the sum below suc(n) is the sum below n plus f(n)",
					By(
						ih,
						integers,
						real_sum.BelowClauses,
						real_int.IntegerClosedUnderAdd,
						nat_order.LessThanSucClause))
			})
	}),
})}

// CutMatrixAct — M cut to its n × n block acts on a vector as the linear map
// of M: the ith coordinate of the action is the sum of the M(i, j)x(j) below
// n inside the block, and a sum of zeros outside it.
var CutMatrixAct = cutMatrixActThm{family.Add(registry.ProofEntry{
	Name: "CutMatrixAct",
	Key:  "prop_b4a82bafe6907d3d",
	Build: family.Theorem(Statement{
		Binders:    "∀n:num. ∀M:(num → num → real). ∀x:(num → real).",
		Conclusion: "matrix_act⟨n⟩(real_add, real_mul, «cut», x) = poisson_linear(n, M, x)",
		Abbrev: Abbrev{
			{Name: "cut", Text: "λi:num. λj:num. COND(i < n ∧ j < n, M(i, j), &0)"},
		},
	}, func(a *Argument, n *Expr[Nat], M *Expr[Fun2[Nat, Nat, Real]], x *Expr[Fun[Nat, Real]]) {
		rows := a.TermAs[Set[Nat]]("{j:num | j < n}")
		a.Do(Funext())
		a.FixAs[Nat]("i")
		a.Do(Simp(
			Fwd(matrix.MatrixActDef),
			Fwd(euclidean.DotIsSum),
			Fwd(PoissonLinearDef),
			Fwd(PoissonDotDef)))
		summand := a.TermAs[Fun[Nat, Real]]("λj:num. COND(i < n ∧ j < n, M(i, j), &0) * x(j)")
		a.Cases(a.Term("i < n"))
		a.When(
			"inside the block the terms are the M(i, j)x(j)",
			func(b *Argument, inside Fact) {
				pointwise := b.Have(
					"below n each term is M(i, j)x(j)",
					"∀j:num. j ∈ {j:num | j < n} ⇒ COND(i < n ∧ j < n, M(i, j), &0) * x(j) = M(i, j) * x(j)",
					ByArith(inside))
				b.Show(
					"so the sums agree",
					ByArith(
						inside,
						pointwise,
						real_sum.Congruence.At(rows, summand, b.TermAs[Fun[Nat, Real]]("λj:num. M(i, j) * x(j)"))))
			})
		a.Otherwise(
			"outside the block every term is 0",
			func(b *Argument, outside Fact) {
				zero := b.Have(
					"each term vanishes",
					"∀j:num. j ∈ {j:num | j < n} ⇒ COND(i < n ∧ j < n, M(i, j), &0) * x(j) = &0",
					ByArith(outside))
				b.Show(
					"a sum of zeros",
					ByArith(outside, zero, real_sum.EqZero.At(rows, summand)))
			})
	}),
})}

// LinearAdd — the linear map of M is additive: below n each coordinate of
// M(x + y) is a sum of the M(j, l)(x(l) + y(l)), which splits in two.
var LinearAdd = linearAddThm{family.Add(registry.ProofEntry{
	Name: "LinearAdd",
	Key:  "prop_ce35d315e0efe2fc",
	Build: family.Theorem(Statement{
		Binders: "∀n:num. ∀M:(num → num → real). ∀x y:(num → real).",
		Conclusion: "poisson_linear(n, M, λj:num. x(j) + y(j)) = " +
			"λj:num. poisson_linear(n, M, x, j) + poisson_linear(n, M, y, j)",
	}, func(a *Argument, n *Expr[Nat], M *Expr[Fun2[Nat, Nat, Real]], x, y *Expr[Fun[Nat, Real]]) {
		rows := a.TermAs[Set[Nat]]("{l:num | l < n}")
		a.Do(Funext())
		a.FixAs[Nat]("j")
		a.Do(Simp(Fwd(PoissonLinearDef), Fwd(PoissonDotDef)))
		a.Show(
			"the sum of the M(j, l)(x(l) + y(l)) splits in two",
			ByArith(
				num_segment.FiniteBelowStrict.At(n),
				real_sum.Add.At(
					a.TermAs[Fun[Nat, Real]]("λl:num. M(j, l) * x(l)"),
					a.TermAs[Fun[Nat, Real]]("λl:num. M(j, l) * y(l)"),
					rows)))
	}),
})}

// DualPhase — at a point M(x + l) translated by an integer vector l, the dual
// phase e^{−2πi⟨M(x + l), Nk − b⟩} is the phase e^{2πi⟨b, M(x + l)⟩} times
// the character e^{−2πi⟨x, k⟩}: the columns of M and N are dual, so
// ⟨M(x + l), Nk⟩ = ⟨x, k⟩ + ⟨l, k⟩ (DualForms), and ⟨l, k⟩ is an integer,
// whose phase is 1 (complex_exp.IntegerPhase).
var DualPhase = dualPhaseThm{family.Add(registry.ProofEntry{
	Name: "DualPhase",
	Key:  "prop_fb2773afe3f7cff0",
	Build: family.Theorem(Statement{
		Binders: "∀n:num. ∀M N:(num → num → real). ∀b x:(num → real). ∀l k:(num → int).",
		Hypotheses: []string{
			"∀i j:num. i < n ∧ j < n ⇒ poisson_dot(n, transpose(M, i), transpose(N, j)) = COND(i = j, &1, &0)",
		},
		Conclusion: "poisson_phase(n, " +
			"    «point», " +
			"    λj:num. -(poisson_linear(n, N, λi:num. real_of_int(k(i)), j) - b(j))) = " +
			"exp(-complex_i * complex_of_real(&2 * π * poisson_dot(n, x, λj:num. real_of_int(k(j))))) * " +
			"poisson_phase(n, b, «point»)",
		Abbrev: Abbrev{
			{Name: "point", Text: "poisson_linear(n, M, λj:num. x(j) + real_of_int(l(j)))"},
		},
	}, func(
		a *Argument,
		n *Expr[Nat],
		M, N *Expr[Fun2[Nat, Nat, Real]],
		b, x *Expr[Fun[Nat, Real]],
		l, k *Expr[Fun[Nat, Int]],
		columns Fact,
	) {
		m := a.TermAs[Fun[Nat, Real]]("λj:num. real_of_int(l(j))")
		rows := a.TermAs[Set[Nat]]("{j:num | j < n}")
		shifted := a.TermAs[Fun[Nat, Real]]("λj:num. x(j) + real_of_int(l(j))")
		point := a.TermAs[Fun[Nat, Real]]("«point»")
		frequency := a.TermAs[Fun[Nat, Real]]("λj:num. real_of_int(k(j))")
		image := a.TermAs[Fun[Nat, Real]]("poisson_linear(n, N, λi:num. real_of_int(k(i)))")
		dual := a.TermAs[Fun[Nat, Real]](
			"λj:num. -(poisson_linear(n, N, λi:num. real_of_int(k(i)), j) - b(j))")
		forms := a.Have(
			"⟨M(x + l), Nk⟩ = ⟨x + l, k⟩ = ⟨x, k⟩ + ⟨l, k⟩",
			"poisson_dot(n, «point», poisson_linear(n, N, λi:num. real_of_int(k(i)))) = "+
				"poisson_dot(n, x, λj:num. real_of_int(k(j))) + "+
				"poisson_dot(n, λj:num. real_of_int(l(j)), λj:num. real_of_int(k(j)))",
			ByArith(
				columns,
				DualForms.At(n, M, N, shifted, frequency),
				PoissonDotDef.At(n, shifted, frequency),
				PoissonDotDef.At(n, x, frequency),
				PoissonDotDef.At(n, m, frequency),
				real_sum.Add.At(
					a.TermAs[Fun[Nat, Real]]("λj:num. x(j) * real_of_int(k(j))"),
					a.TermAs[Fun[Nat, Real]]("λj:num. real_of_int(l(j)) * real_of_int(k(j))"),
					rows),
				num_segment.FiniteBelowStrict.At(n)))
		split := a.Have(
			"⟨M(x + l), −(Nk − b)⟩ = ⟨b, M(x + l)⟩ − ⟨M(x + l), Nk⟩",
			"poisson_dot(n, «point», λj:num. -(poisson_linear(n, N, λi:num. real_of_int(k(i)), j) - b(j))) = "+
				"poisson_dot(n, b, «point») - "+
				"poisson_dot(n, «point», poisson_linear(n, N, λi:num. real_of_int(k(i))))",
			ByArith(
				PoissonDotDef.At(n, point, dual),
				PoissonDotDef.At(n, b, point),
				PoissonDotDef.At(n, point, image),
				real_sum.Sub.At(
					rows,
					a.TermAs[Fun[Nat, Real]]("λj:num. b(j) * «point»(j)"),
					a.TermAs[Fun[Nat, Real]](
						"λj:num. «point»(j) * poisson_linear(n, N, λi:num. real_of_int(k(i)), j)")),
				num_segment.FiniteBelowStrict.At(n)))
		whole := a.Have(
			"⟨l, k⟩ is a sum of products of integers",
			"integer(poisson_dot(n, λj:num. real_of_int(l(j)), λj:num. real_of_int(k(j))))",
			By(
				IntegerSumBelow.At(n, a.TermAs[Fun[Nat, Real]]("λj:num. real_of_int(l(j)) * real_of_int(k(j))")),
				PoissonDotDef.At(n, m, frequency),
				real_int.IntegerClosedUnderMul,
				real_int.RepresentativeIsInteger))
		phase := a.TermAs[Real]("&2 * π * poisson_dot(n, b, «point»)")
		character := a.TermAs[Real]("&2 * π * poisson_dot(n, x, λj:num. real_of_int(k(j)))")
		period := a.TermAs[Real](
			"&2 * π * poisson_dot(n, λj:num. real_of_int(l(j)), λj:num. real_of_int(k(j)))")
		cast := a.Have(
			"the real exponent splits under the cast",
			"complex_of_real(&2 * "+
				"    π * "+
				"    (poisson_dot(n, b, «point») - "+
				"        (poisson_dot(n, x, λj:num. real_of_int(k(j))) + "+
				"            poisson_dot(n, λj:num. real_of_int(l(j)), λj:num. real_of_int(k(j)))))) = "+
				"complex_of_real(&2 * π * poisson_dot(n, b, «point»)) - "+
				"complex_of_real(&2 * π * poisson_dot(n, x, λj:num. real_of_int(k(j)))) + "+
				"complex_of_real(&2 * π * -poisson_dot(n, λj:num. real_of_int(l(j)), λj:num. real_of_int(k(j))))",
			ByArith(
				complex_field.OfRealSub.At(phase, a.TermAs[Real](
					"&2 * π * poisson_dot(n, x, λj:num. real_of_int(k(j))) + "+
						"&2 * π * poisson_dot(n, λj:num. real_of_int(l(j)), λj:num. real_of_int(k(j)))")),
				complex_field.OfRealAdd.At(character, period),
				complex_field.OfRealNeg.At(period)))
		exponent := a.Have(
			"so the exponent is a sum of three",
			"complex_i * "+
				"complex_of_real(&2 * "+
				"    π * "+
				"    (poisson_dot(n, b, «point») - "+
				"        (poisson_dot(n, x, λj:num. real_of_int(k(j))) + "+
				"            poisson_dot(n, λj:num. real_of_int(l(j)), λj:num. real_of_int(k(j)))))) = "+
				"-complex_i * complex_of_real(&2 * π * poisson_dot(n, x, λj:num. real_of_int(k(j)))) + "+
				"(complex_i * complex_of_real(&2 * π * poisson_dot(n, b, «point»)) + "+
				"    complex_i * "+
				"    complex_of_real( "+
				"        &2 * π * -poisson_dot(n, λj:num. real_of_int(l(j)), λj:num. real_of_int(k(j)))))",
			ByArith(Scaled(a.TermAs[Complex]("complex_i"), cast)))
		a.Show(
			"e^{a+b+c} = e^a e^b e^c, and e^c = 1",
			Simp(Fwd(PoissonPhaseDef)),
			split.Rw(),
			forms.Rw(),
			exponent.Rw(),
			Simp(Fwd(complex_power_series.ExpAdd)),
			ByArith(
				a.Have(
					"−⟨l, k⟩ is an integer too",
					"integer(-poisson_dot(n, λj:num. real_of_int(l(j)), λj:num. real_of_int(k(j))))",
					By(whole, real_int.IntegerClosedUnderNeg)),
				complex_exp.IntegerPhase.At(
					a.TermAs[Real]("-poisson_dot(n, λj:num. real_of_int(l(j)), λj:num. real_of_int(k(j)))"))))
	}),
})}

// LatticePeriodization — the Fourier coefficient at k of the periodized
// Gaussian, read on the coordinates of the lattice of M, is the dual Gaussian
// at Nk − b over |det M|; and the periodized Gaussians and the dual sums
// converge absolutely and locally uniformly (LatticeTails). On the cube the
// periodization is the sum over the integer index vectors l of the pull-back h of
// the modulated Gaussian by x ↦ Mx, translated by l and multiplied by the
// character e^{−2πi⟨x, k⟩} (LatticeIndexing, DualPhase); the terms are
// dominated by one bound (ShiftedGaussianSums), so the integral of the sum is
// the sum of the integrals over the translated cubes, which tile the integral
// of h (CubeTranslatesTile); the change of variables (ComplexLinearChange)
// and the transform of the Gaussian (GaussianProductTransform) evaluate it.
var LatticePeriodization = latticePeriodizationThm{family.Add(registry.ProofEntry{
	Name: "LatticePeriodization",
	Key:  "prop_807b32e39bd2182f",
	Reading: "Periodized shifted and modulated Gaussians and the corresponding " +
		"dual sums converge absolutely and locally uniformly. Their Fourier " +
		"coefficients carry the dual frequencies and inverse determinant factor.",
	Build: family.Theorem(Statement{
		Binders: "∀n:num. ∀M N:(num → num → real). ∀t b:(num → real). ∀J:set(num). ∀k:(num → int).",
		Hypotheses: []string{
			"determinant(real_ring, n, M) ≠ &0",
			"∀i j:num. i < n ∧ j < n ⇒ poisson_dot(n, M(i), N(j)) = COND(i = j, &1, &0)",
			"∀j:num. j < n ⇒ &0 < t(j)",
		},
		Conclusion: "complex_of_real(|determinant(real_ring, n, M)|) * " +
			"poisson_coef(n, λx:(num → real). poisson_period(n, M, t, J, b, poisson_linear(n, M, x)), k) = " +
			"poisson_dual(n, t, J, λj:num. poisson_linear(n, N, λi:num. real_of_int(k(i)), j) - b(j)) ∧ " +
			"(∀a R ε:real. " +
			"    &0 < a ∧ &0 < R ∧ &0 < ε ⇒ " +
			"    ∃F:set(num → real). " +
			"        finite(F) ∧ " +
			"        (∀S:set(num → real). ∀u x:(num → real). " +
			"            finite(S) ∧ " +
			"            S ⊆ poisson_lattice(n, M) ∖ F ∧ " +
			"            (∀j:num. j < n ⇒ a ≤ u(j) ∧ u(j) ≤ R ∧ |x(j)| ≤ R) ⇒ " +
			"            real_sum(S, λy:(num → real). |poisson_gaussian(n, u, J, λj:num. y(j) + x(j))|) < " +
			"            ε) ∧ " +
			"        (∀S:set(num → real). ∀u x:(num → real). " +
			"            finite(S) ∧ " +
			"            S ⊆ poisson_lattice(n, N) ∖ F ∧ " +
			"            (∀j:num. j < n ⇒ a ≤ u(j) ∧ u(j) ≤ R ∧ |x(j)| ≤ R) ⇒ " +
			"            real_sum(S, λy:(num → real). |poisson_dual(n, u, J, λj:num. y(j) - x(j))|) < ε))",
		Abbrev: Abbrev{
			{Name: "space", Text: "{x:num → real | vec⟨n⟩(real_of_num(0), x)}"},
			{Name: "borel", Text: "borel_sets(euclidean_topology(n))"},
			{Name: "reading", Text: "λl:(num → int). λj:num. real_of_int(l(j))"},
			{Name: "cube", Text: "{u:num → real | vec⟨n⟩(&0, u) ∧ (∀i:num. i < n ⇒ &0 ≤ u(i) ∧ u(i) ≤ &1)}"},
			{Name: "cut", Text: "λi:num. λj:num. COND(i < n ∧ j < n, M(i, j), &0)"},
			{Name: "modulated", Text: "λw:(num → real). " +
				"    poisson_gaussian(n, t, J, w) * " +
				"    poisson_phase(n, w, λj:num. -(poisson_linear(n, N, λi:num. real_of_int(k(i)), j) - b(j)))"},
			{Name: "pullback", Text: "λz:(num → real). " +
				"    «modulated»(vec_add(real_add, matrix_act⟨n⟩(real_add, real_mul, «cut», z), λj:num. &0))"},
			{Name: "piece", Text: "λl:(num → int). λx:(num → real). " +
				"    COND((∀j:num. j < n ⇒ &0 ≤ x(j) ∧ x(j) ≤ &1), " +
				"        «pullback»(vec_add(real_add, x, «reading»(l))), " +
				"        &0)"},
			{Name: "character", Text: "λx:(num → real). " +
				"    exp(-complex_i * complex_of_real(&2 * π * poisson_dot(n, x, λj:num. real_of_int(k(j)))))"},
			{Name: "term", Text: "λx:(num → real). λy:(num → real). " +
				"    poisson_gaussian(n, t, J, λj:num. y(j) + poisson_linear(n, M, x, j)) * " +
				"    poisson_phase(n, b, λj:num. y(j) + poisson_linear(n, M, x, j))"},
			{Name: "coefficient", Text: "λx:(num → real). " +
				"    COND((∀j:num. j < n ⇒ &0 ≤ x(j) ∧ x(j) ≤ &1), " +
				"        poisson_period(n, M, t, J, b, poisson_linear(n, M, x)) * «character»(x), " +
				"        &0)"},
		},
	}, func(
		arg *Argument,
		n *Expr[Nat],
		M, N *Expr[Fun2[Nat, Nat, Real]],
		t, b *Expr[Fun[Nat, Real]],
		J *Expr[Set[Nat]],
		k *Expr[Fun[Nat, Int]],
		nonsingular, dual, positive Fact,
	) {
		space := arg.TermAs[Set[Fun[Nat, Real]]]("«space»")
		borelSets := arg.TermAs[Set[Set[Fun[Nat, Real]]]]("«borel»")
		lebesgueMeasure := arg.TermAs[Fun[Set[Fun[Nat, Real]], extended_nonneg_real.ExtendedNonnegReal]](
			"product_lebesgue(n)")
		indices := arg.TermAs[Set[Fun[Nat, Int]]]("poisson_indices(n)")
		lattice := arg.TermAs[Set[Fun[Nat, Real]]]("poisson_lattice(n, M)")
		cut := arg.TermAs[Fun2[Nat, Nat, Real]]("«cut»")
		origin := arg.TermAs[Fun[Nat, Real]]("λj:num. &0")
		modulated := arg.TermAs[Fun[Fun[Nat, Real], Complex]]("«modulated»")
		pullback := arg.TermAs[Fun[Fun[Nat, Real], Complex]]("«pullback»")
		piece := arg.TermAs[Fun2[Fun[Nat, Int], Fun[Nat, Real], Complex]]("«piece»")
		indexing := arg.TermAs[Fun[Fun[Nat, Int], Fun[Nat, Real]]](
			"λl:(num → int). poisson_linear(n, M, «reading»(l))")
		dualRows := arg.Have(
			"the rows of M and N are dual, written as sums",
			"∀i j:num. i < n ∧ j < n ⇒ Σ_{m<n} M(i, m) * N(j, m) = COND(i = j, &1, &0)",
			Derive(func(b *Argument) {
				i := b.FixAs[Nat]("i")
				j := b.FixAs[Nat]("j")
				within := b.Assume()
				b.Show(
					"the form of two rows is their sum of products",
					By(
						within,
						dual.At(i, j),
						PoissonDotDef.At(n, b.TermAs[Fun[Nat, Real]]("M(i)"), b.TermAs[Fun[Nat, Real]]("N(j)"))))
			}))
		columns := arg.Have(
			"the columns of M and N are dual",
			"∀i j:num. i < n ∧ j < n ⇒ poisson_dot(n, transpose(M, i), transpose(N, j)) = COND(i = j, &1, &0)",
			Derive(func(b *Argument) {
				i := b.FixAs[Nat]("i")
				j := b.FixAs[Nat]("j")
				within := b.Assume()
				b.Show(
					"the columns of M and N are dual as sums",
					Simp(Fwd(PoissonDotDef), Fwd(matrix.TransposeDef)),
					By(nonsingular, within, dualRows, determinant.DualColumns.At(n, M, N, i, j)))
			}))
		oneToOne := GroupPremises(columns, LatticeIndexing.At(n, M, N))
		onto := PoissonLatticeDef.At(n, M)

		// The modulated Gaussian, pulled back by the cut of M, and its integral.
		transform := arg.Conjuncts(
			GroupPremises(
				positive,
				GaussianProductTransform.At(
					t,
					arg.TermAs[Fun[Nat, Real]]("λj:num. poisson_linear(n, N, λi:num. real_of_int(k(i)), j) - b(j)"),
					J,
					n)),
			"the Gaussian modulated by e^{−2πi⟨w, Nk − b⟩} is integrable",
			"with integral the dual Gaussian at Nk − b")
		square := arg.Have(
			"M cut to n × n is a real matrix",
			"matrix_over(real_ring, n, «cut»)",
			Simp(Fwd(matrix.MatrixOverEntries.Read(real_ring.CommRingOn)), Fwd(real_ring.RealRingDef)),
			By(set_basic.InUniv, nat_order.NotLessThan))
		sameDeterminant := arg.Have(
			"it agrees with M on the block, so it has the determinant of M",
			"determinant(real_ring, n, «cut») = determinant(real_ring, n, M)",
			By(determinant.DeterminantSquareAgree.At(
				arg.TermAs[module_record.RingOps[Real]]("real_ring"), n, cut, M)))
		change := arg.Conjuncts(
			GroupPremises(
				square,
				arg.Have(
					"which is not 0",
					"determinant(real_ring, n, «cut») ≠ &0",
					By(nonsingular, sameDeterminant)),
				arg.Have(
					"0 lies in ℝⁿ",
					"vec⟨n⟩(real_of_num(0), λj:num. &0)",
					By(At(vec_space.VecDef, arg.TermAs[Real]("&0"), n, origin))),
				transform[0],
				At(linear_change.ComplexLinearChange, n, cut, origin, modulated)),
			"the pull-back h is integrable",
			"|det M| times its integral is the integral of the modulated Gaussian")
		tiles := arg.Have(
			"the integrals of h over the translated cubes sum to the integral of h",
			"unordered_complex_sums(poisson_indices(n), "+
				"    λl:(num → int). "+
				"        complex_measure_integral(«space», «borel», product_lebesgue(n), «piece»(l)), "+
				"    complex_measure_integral(«space», «borel», product_lebesgue(n), «pullback»))",
			By(change[0], PoissonIndicesDef.At(n), linear_change.CubeTranslatesTile.At(n, pullback)))

		// A translate of h by an index vector is the period's term times the character.
		moved := arg.Have(
			"the cut of M moves x + m to Mm + Mx",
			"∀x m:(num → real). "+
				"    vec_add(real_add, "+
				"        matrix_act⟨n⟩(real_add, real_mul, «cut», vec_add(real_add, x, m)), "+
				"        λj:num. &0) = "+
				"    λj:num. poisson_linear(n, M, m, j) + poisson_linear(n, M, x, j)",
			Derive(func(c *Argument) {
				c.FixAs[Fun[Nat, Real]]("x")
				c.FixAs[Fun[Nat, Real]]("m")
				c.Do(Simp(Fwd(CutMatrixAct)), Funext())
				c.FixAs[Nat]("j")
				c.Show(
					"coordinatewise, by the linearity of M",
					Simp(Fwd(vec_space.VecAddDef)),
					Simp(Fwd(LinearAdd)),
					ByArith())
			}))
		translate := arg.Have(
			"a translate of h by an index vector is the character times the period's term",
			"∀x:(num → real). ∀l:(num → int). "+
				"    «pullback»(vec_add(real_add, x, «reading»(l))) = "+
				"    «character»(x) * «term»(x, poisson_linear(n, M, «reading»(l)))",
			Derive(func(c *Argument) {
				x := c.FixAs[Fun[Nat, Real]]("x")
				l := c.FixAs[Fun[Nat, Int]]("l")
				m := c.TermAs[Fun[Nat, Real]]("«reading»(l)")
				split := c.Simplified(GroupPremises(columns, DualPhase.At(n, M, N, b, x, l, k)), Fwd(LinearAdd))
				c.Show(
					"the dual phase at Mm + Mx splits off the character",
					moved.At(x, m).Rw(),
					ByArith(Scaled(
						c.TermAs[Complex](
							"poisson_gaussian(n, "+
								"    t, "+
								"    J, "+
								"    λj:num. poisson_linear(n, M, «reading»(l), j) + poisson_linear(n, M, x, j))"),
						split)))
			}))
		size := arg.Have(
			"so a translate of h has the modulus of the Gaussian at Mm + Mx",
			"∀x m:(num → real). "+
				"    |«pullback»(vec_add(real_add, x, m))| = "+
				"    |poisson_gaussian(n, t, J, λj:num. poisson_linear(n, M, m, j) + poisson_linear(n, M, x, j))|",
			Derive(func(c *Argument) {
				x := c.FixAs[Fun[Nat, Real]]("x")
				m := c.FixAs[Fun[Nat, Real]]("m")
				point := c.TermAs[Fun[Nat, Real]]("λj:num. poisson_linear(n, M, m, j) + poisson_linear(n, M, x, j)")
				c.Show(
					"the phase has modulus 1",
					moved.At(x, m).Rw(),
					ByArith(
						PoissonPhaseUnit.At(n,
							point,
							c.TermAs[Fun[Nat, Real]]("λj:num. -(poisson_linear(n, N, λi:num. real_of_int(k(i)), j) - b(j))")),
						complex_abs.AbsMul.At(
							c.TermAs[Complex](
								"poisson_gaussian(n, t, J, λj:num. poisson_linear(n, M, m, j) + poisson_linear(n, M, x, j))"),
							c.TermAs[Complex](
								"poisson_phase(n, "+
									"    λj:num. poisson_linear(n, M, m, j) + poisson_linear(n, M, x, j), "+
									"    λj:num. -(poisson_linear(n, N, λi:num. real_of_int(k(i)), j) - b(j)))"))))
			}))

		// One bound for the moduli over the lattice, uniform in the points of the cube.
		below := arg.TermAs[Set[Nat]]("{j:num | j < n}")
		rowSize := arg.Have(
			"the sums of the |M(j, i)| along the rows are nonnegative",
			"∀j:num. &0 ≤ Σ_{i<n} |M(j, i)|",
			Derive(func(c *Argument) {
				c.FixAs[Nat]("j")
				c.Show(
					"a sum of moduli",
					By(
						real_sgn_abs.AbsNonneg,
						real_sum.Nonneg.At(below, c.TermAs[Fun[Nat, Real]]("λi:num. |M(j, i)|"))))
			}))
		α, ρ, bounds := arg.Obtain2As[Real, Real](
			"the widths t(j) and the row sums of |M| lie in one interval [α, ρ]",
			"∃α ρ:real. &0 < α ∧ &1 ≤ ρ ∧ (∀j:num. j < n ⇒ α ≤ t(j) ∧ t(j) ≤ ρ ∧ Σ_{i<n} |M(j, i)| ≤ ρ)",
			By(
				positive,
				rowSize,
				PoissonWidthBounds.At(n, t, arg.TermAs[Fun[Nat, Real]]("λj:num. Σ_{i<n} |M(j, i)|"))))
		bound := arg.Conjuncts(
			bounds,
			"α is positive",
			"ρ is at least 1",
			"the widths t(j) lie in [α, ρ], and so do the row sums of |M|")
		αPositive, widths := bound[0], bound[2]
		shifts := arg.Have(
			"on the cube the coordinates of Mx are at most the row sums of |M|",
			Statement{
				Binders: "∀x:(num → real). ∀j:num.",
				Hypotheses: []string{
					"∀i:num. i < n ⇒ &0 ≤ x(i) ∧ x(i) ≤ &1",
					"j < n",
				},
				Conclusion: "|poisson_linear(n, M, x, j)| ≤ Σ_{i<n} |M(j, i)|",
			},
			Derive(func(c *Argument) {
				c.FixAs[Fun[Nat, Real]]("x")
				c.FixAs[Nat]("j")
				given := c.Conjuncts(
					c.Assume(),
					"x lies in the cube",
					"j lies below n")
				inCube, jBelow := given[0], given[1]
				products := c.TermAs[Fun[Nat, Real]]("λi:num. M(j, i) * x(i)")
				coordinate := c.Have(
					"the jth coordinate of Mx is the row of M against x",
					"poisson_linear(n, M, x, j) = Σ_{i<n} M(j, i) * x(i)",
					Simp(Fwd(PoissonLinearDef), Fwd(PoissonDotDef)),
					By(jBelow))
				termwise := c.Have(
					"|M(j, i)x(i)| ≤ |M(j, i)| on the cube",
					"∀i:num. i ∈ {j:num | j < n} ⇒ |M(j, i) * x(i)| ≤ |M(j, i)|",
					Derive(func(d *Argument) {
						i := d.FixAs[Nat]("i")
						iBelow := d.Assume()
						d.Show(
							"|x(i)| ≤ 1",
							ByArith(
								GroupPremises(iBelow, inCube.At(i)),
								real_sgn_abs.AbsMul.At(d.TermAs[Real]("M(j, i)"), d.TermAs[Real]("x(i)")),
								real_sgn_abs.AbsNonneg.At(d.TermAs[Real]("M(j, i)"))))
					}))
				c.Show(
					"the triangle inequality",
					ByArith(
						coordinate,
						num_segment.FiniteBelowStrict.At(n),
						real_sum.Triangle.At(below, products),
						c.Have(
							"so the sum of the |M(j, i)x(i)| is at most the row sum",
							"Σ_{i<n} |M(j, i) * x(i)| ≤ Σ_{i<n} |M(j, i)|",
							By(
								num_segment.FiniteBelowStrict.At(n),
								termwise,
								real_sum.Monotone.At(
									below,
									c.TermAs[Fun[Nat, Real]]("λi:num. |M(j, i) * x(i)|"),
									c.TermAs[Fun[Nat, Real]]("λi:num. |M(j, i)|"))))))
			}))
		K, KDef := arg.LetAs[Real]("K", "exp(&1 / (&2 * π) + π * α ^ 2 * ρ ^ 2 / &2) ^ n * "+
			"(&2 / "+
			"    (&1 - "+
			"        exp(-(π * "+
			"                α ^ 2 / "+
			"                &4 / "+
			"                (&1 + Σ_{i<n} poisson_dot(n, transpose(N, i), transpose(N, i))))))) ^ "+
			"n")
		bounded := arg.Have(
			"over finite parts of the lattice of M the Gaussians "+
				"shifted by Mx, x in the cube, add up to at most K",
			Statement{
				Binders: "∀S:set(num → real). ∀x:(num → real).",
				Hypotheses: []string{
					"finite(S)",
					"S ⊆ poisson_lattice(n, M)",
					"∀i:num. i < n ⇒ &0 ≤ x(i) ∧ x(i) ≤ &1",
				},
				Conclusion: "Σ_{y∈S} |poisson_gaussian(n, t, J, λj:num. y(j) + poisson_linear(n, M, x, j))| ≤ K",
			},
			Derive(func(c *Argument) {
				S := c.FixAs[Set[Fun[Nat, Real]]]("S")
				x := c.FixAs[Fun[Nat, Real]]("x")
				given := c.Conjuncts(
					c.Assume(),
					"S is finite",
					"S lies in the lattice of M",
					"x lies in the cube")
				finite, inLattice, inCube := given[0], given[1], given[2]
				ranges := c.Have(
					"the widths lie in [α, ρ] and the shifts within ρ",
					"∀j:num. j < n ⇒ α ≤ t(j) ∧ t(j) ≤ ρ ∧ |poisson_linear(n, M, x, j)| ≤ ρ",
					Derive(func(d *Argument) {
						j := d.FixAs[Nat]("j")
						jBelow := d.Assume()
						d.Show(
							"by the two bounds",
							ByArith(GroupPremises(jBelow, widths.At(j)), GroupPremises(inCube, jBelow, shifts.At(x, j))))
					}))
				c.Show(
					"by the shifted Gaussian sums",
					By(
						KDef,
						columns,
						αPositive,
						finite,
						inLattice,
						ranges,
						ShiftedGaussianSums.At(
							n, M, N, J, α, ρ, S, t, c.TermAs[Fun[Nat, Real]]("poisson_linear(n, M, x)"))))
			}))
		boundNonneg := arg.Have(
			"K is not negative: it bounds the empty sum",
			"&0 ≤ K",
			ByArith(
				arg.Have(
					"the empty sum is 0",
					"Σ_{y∈∅⟨A:num → real⟩} |poisson_gaussian(n, t, J, λj:num. y(j) + poisson_linear(n, M, λi:num. &0, j))| = "+
						"&0",
					By(real_sum.Clauses)),
				GroupPremises(
					finite_set.FiniteRules.Inst[Fun[Nat, Real]](),
					set_order.EmptySubset.At(lattice),
					arg.Have(
						"0 lies in the cube",
						"∀i:num. i < n ⇒ &0 ≤ &0 ∧ &0 ≤ &1",
						ByArith()),
					bounded.At(arg.TermAs[Set[Fun[Nat, Real]]]("∅"), origin))))

		// At each point of the cube the periodization is the sum over the index vectors.
		summable := arg.Have(
			"at a point of the cube the lattice sum of the period converges",
			Statement{
				Binders: "∀x:(num → real).",
				Hypotheses: []string{
					"∀i:num. i < n ⇒ &0 ≤ x(i) ∧ x(i) ≤ &1",
				},
				Conclusion: "unordered_complex_sums(poisson_lattice(n, M), " +
					"    «term»(x), " +
					"    poisson_period(n, M, t, J, b, poisson_linear(n, M, x)))",
			},
			Derive(func(c *Argument) {
				x := c.FixAs[Fun[Nat, Real]]("x")
				inCube := c.Assume()
				shift := c.TermAs[Fun[Nat, Real]]("poisson_linear(n, M, x)")
				moduli := c.Have(
					"its finite partial sums of moduli stay below K",
					"∀F:set(num → real). finite(F) ∧ F ⊆ poisson_lattice(n, M) ⇒ Σ_{y∈F} |«term»(x, y)| ≤ K",
					Derive(func(d *Argument) {
						F := d.FixAs[Set[Fun[Nat, Real]]]("F")
						given := d.Conjuncts(
							d.Assume(),
							"F is finite",
							"F lies in the lattice of M")
						pointwise := d.Have(
							"each term has the modulus of its Gaussian",
							Statement{
								Binders: "∀y:(num → real).",
								Hypotheses: []string{
									"y ∈ F",
								},
								Conclusion: "|«term»(x, y)| = " +
									"|poisson_gaussian(n, t, J, λj:num. y(j) + poisson_linear(n, M, x, j))|",
							},
							Derive(func(e *Argument) {
								y := e.FixAs[Fun[Nat, Real]]("y")
								e.Assume()
								point := e.TermAs[Fun[Nat, Real]]("λj:num. y(j) + poisson_linear(n, M, x, j)")
								e.Show(
									"the phase has modulus 1",
									ByArith(
										PoissonPhaseUnit.At(n, b, point),
										complex_abs.AbsMul.At(
											e.TermAs[Complex]("poisson_gaussian(n, t, J, λj:num. y(j) + poisson_linear(n, M, x, j))"),
											e.TermAs[Complex]("poisson_phase(n, b, λj:num. y(j) + poisson_linear(n, M, x, j))"))))
								_ = y
							}))
						d.Show(
							"so the sum is the Gaussian sum",
							ByArith(
								GroupPremises(given[0], given[1], inCube, bounded.At(F, x)),
								GroupPremises(
									pointwise,
									real_sum.Congruence.At(
										F,
										d.TermAs[Fun[Fun[Nat, Real], Real]]("λy:(num → real). |«term»(x, y)|"),
										d.TermAs[Fun[Fun[Nat, Real], Real]](
											"λy:(num → real). |poisson_gaussian(n, t, J, λj:num. y(j) + poisson_linear(n, M, x, j))|")))))
					}))
				c.Show(
					"absolutely summable families sum to their sum",
					By(
						moduli,
						PoissonPeriodDef.At(n, M, t, J, b, shift),
						unordered_sum.SumAbsolute.At(lattice, c.TermAs[Fun[Fun[Nat, Real], Complex]]("«term»(x)"), K)))
			}))
		pointwise := arg.Have(
			"at every point the pieces sum to the coefficient's integrand",
			Statement{
				Binders: "∀x:(num → real).",
				Hypotheses: []string{
					"x ∈ «space»",
				},
				Conclusion: "unordered_complex_sums(poisson_indices(n), " +
					"    λl:(num → int). «piece»(l, x), " +
					"    «coefficient»(x))",
			},
			Derive(func(c *Argument) {
				x := c.FixAs[Fun[Nat, Real]]("x")
				c.Assume()
				pieces := c.TermAs[Fun[Fun[Nat, Int], Complex]]("λl:(num → int). «piece»(l, x)")
				c.Cases(c.Term("∀j:num. j < n ⇒ &0 ≤ x(j) ∧ x(j) ≤ &1"))
				c.When(
					"in the cube the pieces are the character times the period's terms, reindexed",
					func(d *Argument, inCube Fact) {
						period := d.TermAs[Complex]("poisson_period(n, M, t, J, b, poisson_linear(n, M, x))")
						terms := d.TermAs[Fun[Fun[Nat, Int], Complex]](
							"λl:(num → int). «term»(x, poisson_linear(n, M, «reading»(l)))")
						character := d.TermAs[Complex]("«character»(x)")
						reindexed := d.Have(
							"the period's sum, reindexed by the index vectors",
							"unordered_complex_sums(poisson_indices(n), "+
								"    λl:(num → int). «term»(x, poisson_linear(n, M, «reading»(l))), "+
								"    poisson_period(n, M, t, J, b, poisson_linear(n, M, x)))",
							By(
								oneToOne,
								onto,
								GroupPremises(inCube, summable.At(x)),
								unordered_sum.SumReindex.At(
									indices, lattice, indexing, d.TermAs[Fun[Fun[Nat, Real], Complex]]("«term»(x)"), period),
								functions.ComposeApply))
						scaled := d.Conjuncts(
							GroupPremises(
								reindexed, unordered_sum.SumLinear.At(indices, terms, terms, character, period, period)),
							"the terms and the period sum together",
							"times the character too",
							"and conjugated")
						agree := d.Have(
							"each piece is the character times its term",
							Statement{
								Binders: "∀l:(num → int).",
								Hypotheses: []string{
									"l ∈ poisson_indices(n)",
								},
								Conclusion: "«character»(x) * «term»(x, poisson_linear(n, M, «reading»(l))) = «piece»(l, x)",
							},
							Derive(func(e *Argument) {
								l := e.FixAs[Fun[Nat, Int]]("l")
								e.Assume()
								e.Show(
									"in the cube the piece is the translate of h",
									By(inCube, translate.At(x, l)))
							}))
						d.Show(
							"so the pieces sum to the character times the period, the integrand at x",
							By(
								GroupPremises(
									agree,
									scaled[1],
									unordered_sum.SumsEqOn.At(
										indices,
										d.TermAs[Fun[Fun[Nat, Int], Complex]](
											"λl:(num → int). «character»(x) * «term»(x, poisson_linear(n, M, «reading»(l)))"),
										pieces,
										d.TermAs[Complex]("«character»(x) * poisson_period(n, M, t, J, b, poisson_linear(n, M, x))"))),
								d.Have(
									"in the cube the integrand is the period times the character",
									"«coefficient»(x) = «character»(x) * poisson_period(n, M, t, J, b, poisson_linear(n, M, x))",
									ByArith(inCube))))
					})
				c.Otherwise(
					"off the cube every piece and the integrand are 0",
					func(d *Argument, outside Fact) {
						d.Show(
							"the zero family sums to 0",
							By(
								outside,
								d.Have(
									"0 is an index vector",
									"(λj:num. int_of_num(0)) ∈ poisson_indices(n)",
									BySets(PoissonIndicesZeroTail.At(n))),
								unordered_sum.SumsSingle.At(indices, pieces, d.TermAs[Fun[Nat, Int]]("λj:num. int_of_num(0)"))))
					})
			}))

		// The pieces are integrable and dominated on ℝⁿ, so the sum and the integral exchange.
		lebesgue := product_coordinates.ProductLebesgueMeasureOn.At(n)
		sigma := arg.Have(
			"the Borel sets form a σ-algebra on ℝⁿ",
			"sigma_algebra_on(«space», «borel»)",
			By(
				euclidean_topology.EuclideanSpace.At(n),
				borel_space.BorelSigmaAlgebra.At(arg.TermAs[Set[Set[Fun[Nat, Real]]]]("euclidean_topology(n)"))))
		integrablePieces := arg.Have(
			"each piece is integrable: a translate of h, cut down to the cube",
			Statement{
				Binders: "∀l:(num → int).",
				Hypotheses: []string{
					"l ∈ poisson_indices(n)",
				},
				Conclusion: "complex_integrable(«space», «borel», product_lebesgue(n), «piece»(l))",
			},
			Derive(func(c *Argument) {
				l := c.FixAs[Fun[Nat, Int]]("l")
				index := c.Assume()
				m := c.TermAs[Fun[Nat, Real]]("«reading»(l)")
				translated := c.Conjuncts(
					GroupPremises(
						c.Have(
							"l read as a real vector lies in ℝⁿ",
							"vec⟨n⟩(real_of_num(0), «reading»(l))",
							By(index, PoissonIndicesDef.At(n), linear_change.LatticePointVector.At(n, l))),
						change[0],
						At(linear_change.ComplexTranslate, n, m, pullback)),
					"h translated by l is integrable",
					"with the integral of h")
				shifted := c.TermAs[Fun[Fun[Nat, Real], Complex]](
					"λx:(num → real). «pullback»(vec_add(real_add, x, «reading»(l)))")
				onCube := c.TermAs[Fun[Fun[Nat, Real], Complex]](
					"λx:(num → real). " +
						"    COND(x ∈ «cube», «pullback»(vec_add(real_add, x, «reading»(l))), complex_of_real(&0))")
				c.Show(
					"cut down to the Borel cube, it is the piece at l",
					By(
						lebesgue,
						GroupPremises(sigma, linear_change.ClosedCubeBorel.At(n),
							euclidean_topology.UnitCubeDef.At(n), translated[0],
							complex_measure_integral.ComplexIntegrableOnEvent.At(
								space, borelSets, lebesgueMeasure, c.TermAs[Set[Fun[Nat, Real]]]("«cube»"), shifted)),
						c.Have(
							"on ℝⁿ the cut-off is the piece",
							Statement{
								Binders: "∀x:(num → real).",
								Hypotheses: []string{
									"x ∈ «space»",
								},
								Conclusion: "COND(x ∈ «cube», " +
									"    «pullback»(vec_add(real_add, x, «reading»(l))), " +
									"    complex_of_real(&0)) = " +
									"«piece»(l, x)",
							},
							Derive(func(d *Argument) {
								d.FixAs[Fun[Nat, Real]]("x")
								inSpace := d.Assume()
								d.Cases(d.TermAs[Bool]("∀j:num. j < n ⇒ &0 ≤ x(j) ∧ x(j) ≤ &1"))
								d.When(
									"in the cube both are the translate of h",
									func(e *Argument, inside Fact) {
										e.Show(
											"both are h(x + l)",
											By(inside, inSpace))
									})
								d.Otherwise(
									"off the cube both vanish",
									func(e *Argument, outside Fact) {
										e.Show(
											"both are 0",
											By(outside))
									})
							})),
						complex_measure_integral.ComplexIntegrableEqOn.At(
							space, borelSets, lebesgueMeasure, onCube, c.TermAs[Fun[Fun[Nat, Real], Complex]]("«piece»(l)"))))
			}))
		cube := arg.Have(
			"the unit cube is Borel, of measure 1",
			"«cube» ∈ «borel» ∧ product_lebesgue(n, «cube») ≠ extended_infinity",
			By(
				euclidean_topology.UnitCubeDef.At(n),
				linear_change.ClosedCubeBorel.At(n),
				linear_change.ClosedUnitCubeMeasure.At(n),
				extended_nonneg_real.OfRealNotInfinity))
		envelope := arg.TermAs[Fun[Fun[Nat, Real], Real]]("λx:(num → real). COND(x ∈ «cube», K, &0)")
		integrableEnvelope := arg.Have(
			"K on the cube is integrable",
			"real_integrable(«space», «borel», product_lebesgue(n), λx:(num → real). COND(x ∈ «cube», K, &0))",
			By(
				lebesgue,
				cube,
				measure_integral.IntegrableIndicator.At(
					space, borelSets, lebesgueMeasure, arg.TermAs[Set[Fun[Nat, Real]]]("«cube»"), K)))
		dominated := arg.Have(
			"the finite sums of the moduli of the pieces stay below K on the cube",
			Statement{
				Binders: "∀F:set(num → int). ∀x:(num → real).",
				Hypotheses: []string{
					"finite(F)",
					"F ⊆ poisson_indices(n)",
					"x ∈ «space»",
				},
				Conclusion: "Σ_{l∈F} |«piece»(l, x)| ≤ COND(x ∈ «cube», K, &0)",
			},
			Derive(func(c *Argument) {
				F := c.FixAs[Set[Fun[Nat, Int]]]("F")
				x := c.FixAs[Fun[Nat, Real]]("x")
				given := c.Conjuncts(
					c.Assume(),
					"F is finite",
					"F consists of index vectors",
					"x lies in ℝⁿ")
				moduli := c.TermAs[Fun[Fun[Nat, Int], Real]]("λl:(num → int). |«piece»(l, x)|")
				c.Cases(c.Term("∀j:num. j < n ⇒ &0 ≤ x(j) ∧ x(j) ≤ &1"))
				c.When(
					"in the cube the pieces have the moduli of the Gaussians at the lattice points of F",
					func(d *Argument, inCube Fact) {
						gaussians := d.TermAs[Fun[Fun[Nat, Real], Real]](
							"λy:(num → real). |poisson_gaussian(n, t, J, λj:num. y(j) + poisson_linear(n, M, x, j))|")
						pieceSize := d.Have(
							"each piece has the modulus of the Gaussian at Ml + Mx",
							Statement{
								Binders: "∀l:(num → int).",
								Hypotheses: []string{
									"l ∈ F",
								},
								Conclusion: "|«piece»(l, x)| = " +
									"|poisson_gaussian(n, " +
									"        t, " +
									"        J, " +
									"        λj:num. poisson_linear(n, M, «reading»(l), j) + poisson_linear(n, M, x, j))|",
							},
							Derive(func(e *Argument) {
								e.FixAs[Fun[Nat, Int]]("l")
								e.Assume()
								e.Show(
									"by the size of a translate of h",
									By(inCube, size.At(x, e.TermAs[Fun[Nat, Real]]("«reading»(l)"))))
							}))
						image := d.TermAs[Set[Fun[Nat, Real]]](
							"image(λl:(num → int). poisson_linear(n, M, «reading»(l)), F)")
						reindexed := d.Have(
							"the sum over F is the sum over its image in the lattice",
							"Σ_{l∈F} |«piece»(l, x)| = "+
								"Σ_{y∈image(λl:(num → int). poisson_linear(n, M, «reading»(l)), F)} |poisson_gaussian(n, t, J, λj:num. y(j) + poisson_linear(n, M, x, j))|",
							By(
								GroupPremises(given[0], pieceSize, real_sum.Congruence.At(
									F,
									moduli,
									d.TermAs[Fun[Fun[Nat, Int], Real]]("λl:(num → int). "+
										"    |poisson_gaussian(n, "+
										"            t, "+
										"            J, "+
										"            λj:num. poisson_linear(n, M, «reading»(l), j) + poisson_linear(n, M, x, j))|"))),
								GroupPremises(
									oneToOne,
									given[1],
									functions.InjectiveOnSubset.At(indexing, F, indices)),
								real_sum.Image.At(F, indexing, gaussians),
								functions.ComposeApply))
						d.Show(
							"the image is a finite part of the lattice, and x lies in the cube",
							ByArith(
								reindexed,
								GroupPremises(
									GroupPremises(given[0], finite_set.FiniteImage.At(indexing, F)),
									d.Have(
										"the image of F lies in the lattice",
										"image(λl:(num → int). poisson_linear(n, M, «reading»(l)), F) ⊆ poisson_lattice(n, M)",
										By(given[1], onto, set_image.ImageSubset.At(indexing, F, indices))),
									inCube,
									bounded.At(image, x)),
								d.Have(
									"x lies in the cube",
									"x ∈ «cube»",
									By(given[2], inCube))))
					})
				c.Otherwise(
					"off the cube every piece is 0",
					func(d *Argument, outside Fact) {
						d.Show(
							"a sum of zeros is at most K or 0",
							ByArith(
								boundNonneg,
								d.Have(
									"the moduli of the pieces vanish",
									"∀l:(num → int). l ∈ F ⇒ |«piece»(l, x)| = &0",
									Derive(func(e *Argument) {
										e.FixAs[Fun[Nat, Int]]("l")
										e.Assume()
										e.Show(
											"the piece is 0",
											By(outside, complex_abs.AbsOfReal.At(e.TermAs[Real]("&0")), real_sgn_abs.AbsOfNum))
									})),
								real_sum.EqZero.At(F, moduli)))
					})
			}))
		total := arg.TermAs[Fun[Fun[Nat, Real], Complex]](
			"λx:(num → real). unordered_complex_sum(poisson_indices(n), λl:(num → int). «piece»(l, x))")
		exchange := arg.Conjuncts(
			GroupPremises(
				lebesgue,
				IndicesCountable.At(n),
				integrablePieces,
				integrableEnvelope,
				dominated,
				complex_measure_integral.UnorderedSumIntegral.At(
					space, borelSets, lebesgueMeasure, indices, piece, envelope)),
			"the sum of the pieces is integrable",
			"and its integral is the sum of their integrals")
		integralOfH := arg.TermAs[Complex](
			"complex_measure_integral(«space», «borel», product_lebesgue(n), «pullback»)")
		integralOfSum := arg.TermAs[Complex](
			"complex_measure_integral(«space», " +
				"    «borel», " +
				"    product_lebesgue(n), " +
				"    λx:(num → real). unordered_complex_sum(poisson_indices(n), λl:(num → int). «piece»(l, x)))")
		integrals := arg.TermAs[Fun[Fun[Nat, Int], Complex]](
			"λl:(num → int). complex_measure_integral(«space», «borel», product_lebesgue(n), «piece»(l))")
		sameSum := arg.Have(
			"the integral of the sum of the pieces is the integral of h",
			"complex_measure_integral(«space», "+
				"    «borel», "+
				"    product_lebesgue(n), "+
				"    λx:(num → real). "+
				"        unordered_complex_sum(poisson_indices(n), λl:(num → int). «piece»(l, x))) = "+
				"complex_measure_integral(«space», «borel», product_lebesgue(n), «pullback»)",
			By(
				GroupPremises(exchange[1], unordered_sum.SumIsLimit.At(indices, integrals, integralOfSum)),
				GroupPremises(tiles, unordered_sum.SumIsLimit.At(indices, integrals, integralOfH))))
		values := arg.Have(
			"on ℝⁿ the sum of the pieces is the coefficient's integrand",
			Statement{
				Binders: "∀x:(num → real).",
				Hypotheses: []string{
					"x ∈ «space»",
				},
				Conclusion: "unordered_complex_sum(poisson_indices(n), λl:(num → int). «piece»(l, x)) = " +
					"«coefficient»(x)",
			},
			Derive(func(c *Argument) {
				x := c.FixAs[Fun[Nat, Real]]("x")
				inSpace := c.Assume()
				c.Show(
					"the sum is the limit",
					By(GroupPremises(
						inSpace,
						pointwise.At(x),
						unordered_sum.SumIsLimit.At(
							indices,
							c.TermAs[Fun[Fun[Nat, Int], Complex]]("λl:(num → int). «piece»(l, x)"),
							c.TermAs[Complex]("«coefficient»(x)")))))
			}))
		transferred := arg.Conjuncts(
			GroupPremises(
				lebesgue,
				exchange[0],
				values,
				complex_measure_integral.ComplexIntegrableEqOn.At(
					space,
					borelSets,
					lebesgueMeasure,
					total,
					arg.TermAs[Fun[Fun[Nat, Real], Complex]]("«coefficient»"))),
			"the integrand of the coefficient is integrable",
			"with the integral of the sum of the pieces")
		coefficient := arg.Have(
			"|det M| times the coefficient is the dual Gaussian at Nk − b",
			"complex_of_real(|determinant(real_ring, n, M)|) * "+
				"poisson_coef(n, λx:(num → real). poisson_period(n, M, t, J, b, poisson_linear(n, M, x)), k) = "+
				"poisson_dual(n, t, J, λj:num. poisson_linear(n, N, λi:num. real_of_int(k(i)), j) - b(j))",
			ByArith(
				PoissonCoefDef.At(
					n,
					arg.TermAs[Fun[Fun[Nat, Real], Complex]](
						"λx:(num → real). poisson_period(n, M, t, J, b, poisson_linear(n, M, x))"),
					k),
				transferred[1],
				sameSum,
				change[1],
				transform[1],
				sameDeterminant))
		arg.Show(
			"and the lattice sums converge absolutely and locally uniformly",
			By(coefficient, nonsingular, dual, LatticeTails))
	}),
})}
