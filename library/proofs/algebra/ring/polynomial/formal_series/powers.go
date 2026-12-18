// powers.go — the convolution powers of a series over a commutative ring:
// when the series has no constant term its j-th power has no terms below
// degree j, the Euler derivative of a power follows the power rule, and the
// alternating sum of the powers inverts one plus the series.

package formal_series

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_space"
	"github.com/euc-ai/xugo/library/registry"
)

// PowerLowTermsVanish — when g has no constant term, the j-th convolution
// power of g has no terms below degree j: in the m-th coefficient of g·gʲ
// each term g(i)·gʲ(m − i) has i = 0, where g vanishes, or m − i below j,
// where gʲ does by induction.
var PowerLowTermsVanish = powerLowTermsVanishThm{family.Add(registry.ProofEntry{
	Name: "PowerLowTermsVanish",
	Key:  "prop_b1e01fcd535cd805",
	Build: family.Theorem(Statement{
		Binders:    "∀R:comm_ring_on(A). ∀g:(num → A). ∀j m:num.",
		Hypotheses: []string{"∀i:num. g(i) ∈ R.carrier", "g(0) = R.zero", "m < j"},
		Conclusion: "polynomial_pow(g, j, m) = R.zero",
	}, func(
		a *Argument,
		commutative comm_ring.CommRingFact[on.R],
		g *Arrow[Nat, A],
		coefficients, noConstant Fact,
	) {
		powers := a.Have(
			"every power of g is a sequence over R",
			"∀k n:num. polynomial_pow(g, k, n) ∈ R.carrier",
			By(coefficients, At(Read(polynomial.SeriesPowIn, commutative), g)))
		a.Induct("j")
		a.Base(
			"no degree lies below 0",
			func(b *Argument) {
				b.FixAs[Nat]("m")
				b.Show(
					"m < 0 is false",
					ByArith(b.Assume()))
			})
		a.Step(
			"one factor g more raises the lowest degree by one",
			func(b *Argument, ih Fact) {
				j := b.TermAs[Nat]("j")
				m := b.FixAs[Nat]("m")
				low := b.Assume()
				everyTerm := b.Have(
					"every term of the convolution vanishes",
					"∀i:num. i ∈ {i:num | i ≤ m} ⇒ g(i) * polynomial_pow(g, j, m - i) = R.zero",
					Derive(func(c *Argument) {
						i := c.FixAs[Nat]("i")
						inRange := c.Assume()
						c.Cases(c.TermAs[Bool]("i = 0"))
						c.When(
							"the factor g(0) vanishes",
							func(d *Argument, atZero Fact) {
								d.Show(
									"zero times a member of R",
									atZero.Rw(),
									noConstant.Rw(),
									ByArith(commutative, powers.At(j, d.TermAs[Nat]("m - 0"))))
							})
						c.Otherwise(
							"the factor gʲ vanishes below j",
							func(d *Argument, positive Fact) {
								below := d.Have(
									"m − i lies below j",
									"m - i < j",
									ByArith(positive, inRange, low))
								d.Show(
									"a member of R times zero",
									ByArith(commutative, coefficients.At(i), below, ih.At(d.TermAs[Nat]("m - i"))))
							})
					}))
				b.Show(
					"so the coefficient, their sum, vanishes",
					Simp(Fwd(polynomial.PolynomialPowSuc.Read(commutative)), Fwd(polynomial.PolynomialMulDef)),
					By(
						everyTerm,
						num_segment.FiniteBelow.At(m),
						finite_sum.ModuleSumIdentity.Read(comm_ring.AddMonoidOn.Read(commutative)).At(
							b.TermAs[Set[Nat]]("{i:num | i ≤ m}"),
							b.TermAs[Fun[Nat, A]]("λi:num. g(i) * polynomial_pow(g, j, m - i)"))))
			})
	}),
})}

// PowerEulerDerivative — the power rule for the Euler derivative: the Euler
// derivative of gʲ⁺¹ is the numeral j + 1 times E(g)·gʲ. By induction on j
// from the Euler derivative of a product: E(g·gʲ⁺¹) is E(g)·gʲ⁺¹ plus g times
// E(gʲ⁺¹), which by induction is j + 1 times g·E(g)·gʲ = E(g)·gʲ⁺¹.
var PowerEulerDerivative = powerEulerDerivativeThm{family.Add(registry.ProofEntry{
	Name: "PowerEulerDerivative",
	Key:  "prop_a220c9e9ed00024c",
	Build: family.Theorem(Statement{
		Binders:    "∀R:comm_ring_on(A). ∀g:(num → A). ∀j:num.",
		Hypotheses: []string{"∀i:num. g(i) ∈ R.carrier"},
		Conclusion: "«euler»(polynomial_pow(g, suc(j))) = " +
			"«numeral»(suc(j)) • polynomial_mul(«euler»(g), polynomial_pow(g, j))",
	}, func(
		a *Argument,
		commutative comm_ring.CommRingFact[on.R],
		g *Arrow[Nat, A],
		coefficients Fact,
	) {
		R := a.TermAs[RingOps[A]]("R")
		weighted := a.TermAs[Fun[Nat, A]]("«euler»(g)")
		numerals := a.Have(
			"every numeral lies in the ring",
			"∀k:num. «numeral»(k) ∈ R.carrier",
			By(
				comm_ring.OneIn.Read(commutative),
				comm_monoid.PowIn.Read(comm_ring.AddMonoidOn.Read(commutative))))
		powers := a.Have(
			"every power of g is a sequence over R",
			"∀k n:num. polynomial_pow(g, k, n) ∈ R.carrier",
			By(coefficients, At(Read(polynomial.SeriesPowIn, commutative), g)))
		weightedIn := a.Have(
			"and so is E(g)",
			"∀i:num. «euler»(g, i) ∈ R.carrier",
			By(numerals, coefficients, comm_ring.MulIn.Read(commutative)))
		products := a.Have(
			"and so is each E(g)·gᵏ",
			"∀k n:num. polynomial_mul(«euler»(g), polynomial_pow(g, k), n) ∈ R.carrier",
			By(weightedIn, powers, polynomial.SeriesMulIn.Read(commutative)))
		a.Induct("j")
		a.Base(
			"g¹ is g, and its product with g⁰ = 1 is itself",
			func(b *Argument) {
				b.Do(Funext())
				n := b.FixAs[Nat]("n")
				unit := b.Have(
					"the numeral 1 is one",
					"«numeral»(suc(0)) = R.one",
					Simp(Fwd(comm_monoid.MonoidPowDef)),
					ByArith(commutative, comm_ring.OneIn.Read(commutative)))
				gTimesOne := b.Have(
					"g times the one polynomial is g",
					"polynomial_mul(g, basis_vector(0), n) = g(n)",
					ByArith(
						coefficients,
						polynomial.PolynomialMulBasisVector.Read(commutative).At(g, b.TermAs[Nat]("0"), n)))
				weightedTimesOne := b.Have(
					"and E(g) times it is E(g)",
					"polynomial_mul(«euler»(g), basis_vector(0), n) = «euler»(g, n)",
					ByArith(
						weightedIn,
						polynomial.PolynomialMulBasisVector.Read(commutative).At(weighted, b.TermAs[Nat]("0"), n)))
				b.Show(
					"both sides are n·g(n)",
					Simp(
						Fwd(polynomial.PolynomialPowSuc.Read(commutative)),
						Fwd(polynomial.PolynomialPowZero.Read(commutative)),
						Fwd(vec_space.VecScalarMulDef)),
					ByArith(commutative, unit, gTimesOne, weightedTimesOne, numerals.At(n), coefficients.At(n)))
			})
		a.Step(
			"one factor g more: the Euler derivative of a product, then induction",
			func(b *Argument, ih Fact) {
				j := b.TermAs[Nat]("j")
				power := b.TermAs[Fun[Nat, A]]("polynomial_pow(g, suc(j))")
				last := b.TermAs[Fun[Nat, A]]("polynomial_pow(g, j)")
				weight := b.TermAs[A]("«numeral»(suc(j))")
				nextWeight := b.Have(
					"the numeral j + 2 is one more than j + 1",
					"«numeral»(suc(suc(j))) = R.one + «numeral»(suc(j))",
					By(comm_monoid.MonoidPowDef))
				nextProducts := b.Have(
					"each coefficient of E(g)·(g·gʲ) lies in R",
					"∀n:num. polynomial_mul(«euler»(g), polynomial_mul(g, polynomial_pow(g, j)), n) ∈ R.carrier",
					By(products, polynomial.PolynomialPowSuc.Read(commutative).At(j, g)))
				numeralsAdd := b.Have(
					"E(g)·gʲ⁺¹ and j + 1 times it add to j + 2 times it",
					"polynomial_mul(«euler»(g), polynomial_pow(g, suc(j))) + "+
						"«numeral»(suc(j)) • polynomial_mul(«euler»(g), polynomial_mul(g, polynomial_pow(g, j))) = "+
						"«numeral»(suc(suc(j))) • polynomial_mul(«euler»(g), polynomial_pow(g, suc(j)))",
					Derive(func(c *Argument) {
						c.Do(polynomial.PolynomialPowSuc.Read(commutative).At(j, g).Rw(), Funext())
						n := c.FixAs[Nat]("n")
						c.Show(
							"coefficientwise, x + (j + 1)·x = (j + 2)·x",
							Simp(Fwd(vec_space.VecAddDef), Fwd(vec_space.VecScalarMulDef)),
							ByArith(
								commutative,
								Scaled(
									c.TermAs[A]("polynomial_mul(«euler»(g), polynomial_mul(g, polynomial_pow(g, j)), n)"),
									nextWeight),
								numerals.At(b.TermAs[Nat]("suc(j)")),
								numerals.At(b.TermAs[Nat]("suc(suc(j))")),
								comm_ring.OneIn.Read(commutative),
								nextProducts.At(n)))
					}))
				b.Show(
					"the two parts add to j + 2 times E(g)·gʲ⁺¹",
					CalcEq(
						Leg(
							b.TermAs[Fun[Nat, A]]("«euler»(polynomial_mul(g, polynomial_pow(g, suc(j))))"),
							"gʲ⁺² is g·gʲ⁺¹",
							By(polynomial.PolynomialPowSuc.Read(commutative).At(b.TermAs[Nat]("suc(j)"), g))),
						Leg(
							b.TermAs[Fun[Nat, A]](
								"polynomial_mul(«euler»(g), polynomial_pow(g, suc(j))) + "+
									"polynomial_mul(g, «euler»(polynomial_pow(g, suc(j))))"),
							"the Euler derivative of a product",
							By(commutative, coefficients, powers, EulerDerivativeProduct.At(R, g, power))),
						Leg(
							b.TermAs[Fun[Nat, A]](
								"polynomial_mul(«euler»(g), polynomial_pow(g, suc(j))) + "+
									"polynomial_mul(g, «numeral»(suc(j)) • polynomial_mul(«euler»(g), polynomial_pow(g, j)))"),
							"by induction",
							By(ih)),
						Leg(
							b.TermAs[Fun[Nat, A]](
								"polynomial_mul(«euler»(g), polynomial_pow(g, suc(j))) + "+
									"«numeral»(suc(j)) • polynomial_mul(g, polynomial_mul(«euler»(g), polynomial_pow(g, j)))"),
							"the numeral passes out of the product",
							By(
								commutative,
								numerals,
								coefficients,
								products,
								polynomial.PolynomialMulScalar.At(
									R, weight, g, b.TermAs[Fun[Nat, A]]("polynomial_mul(«euler»(g), polynomial_pow(g, j))")))),
						Leg(
							b.TermAs[Fun[Nat, A]](
								"polynomial_mul(«euler»(g), polynomial_pow(g, suc(j))) + "+
									"«numeral»(suc(j)) • polynomial_mul(«euler»(g), polynomial_mul(g, polynomial_pow(g, j)))"),
							"g and E(g) change places",
							By(
								commutative,
								coefficients,
								weightedIn,
								powers,
								polynomial.PolynomialMulLeftComm.Read(commutative).At(g, weighted, last))),
						FinalLeg(
							"g·gʲ is gʲ⁺¹, and the numerals add",
							By(numeralsAdd))))
			})
	}),
})}

// AlternatingPowersInverse — when g has no constant term, the alternating sum
// B = Σ (−1)ʲ·gʲ of its powers inverts 1 + g; at degree m the sum runs over
// j ≤ m, gʲ having no term below degree j. The m-th coefficient of g·B, each
// inner sum run up to m for the same reason and the two sums exchanged, is
// Σ (−1)ʲ·gʲ⁺¹ at m; added to B(m) it telescopes to the coefficient of g⁰,
// which is 1 at m = 0 and 0 elsewhere, plus (−1)ᵐ times that of gᵐ⁺¹,
// which vanishes at degree m.
var AlternatingPowersInverse = alternatingPowersInverseThm{family.Add(registry.ProofEntry{
	Name: "AlternatingPowersInverse",
	Key:  "prop_8fceb2fa01ef9c71",
	Build: family.Theorem(Statement{
		Binders:    "∀R:comm_ring_on(A). ∀g:(num → A).",
		Hypotheses: []string{"∀i:num. g(i) ∈ R.carrier", "g(0) = R.zero"},
		Conclusion: "polynomial_mul(basis_vector(0) + g, «alternating»(g)) = basis_vector(0)",
		Abbrev: Abbrev{
			{Name: "alternating", Text: "λg:(num → A). λm:num. " +
				"    module_sum(R.add, " +
				"        R.zero, " +
				"        {j:num | j ≤ m}, " +
				"        λj:num. alternating_sign(j) * polynomial_pow(g, j, m))"},
		},
	}, func(
		a *Argument,
		commutative comm_ring.CommRingFact[on.R],
		g *Arrow[Nat, A],
		coefficients, noConstant Fact,
	) {
		R := a.TermAs[RingOps[A]]("R")
		sums := comm_ring.AddMonoidOn.Read(commutative)
		alternating := a.TermAs[Fun[Nat, A]]("«alternating»(g)")
		unitSeries := a.TermAs[Fun[Nat, A]]("basis_vector(0)")
		signs := comm_ring.AlternatingSignIn.Read(commutative)
		powers := a.Have(
			"every power of g is a sequence over R",
			"∀k n:num. polynomial_pow(g, k, n) ∈ R.carrier",
			By(coefficients, At(Read(polynomial.SeriesPowIn, commutative), g)))
		low := a.Have(
			"gᵏ has no term below degree k",
			"∀k n:num. n < k ⇒ polynomial_pow(g, k, n) = R.zero",
			By(coefficients, noConstant, At(Read(PowerLowTermsVanish, commutative), g)))
		terms := a.Have(
			"every signed coefficient of a power lies in R",
			"∀j n:num. alternating_sign(j) * polynomial_pow(g, j, n) ∈ R.carrier",
			By(signs, powers, comm_ring.MulIn.Read(commutative)))
		alternatingIn := a.Have(
			"so B is a sequence over R",
			"∀m:num. «alternating»(g, m) ∈ R.carrier",
			Derive(func(b *Argument) {
				m := b.FixAs[Nat]("m")
				b.Show(
					"a finite sum of members of R",
					By(terms, num_segment.FiniteBelow.At(m), finite_sum.ModuleSumIn.Read(sums)))
			}))
		unitIn := a.Have(
			"and so is the one polynomial",
			"∀i:num. basis_vector(0, i) ∈ R.carrier",
			By(comm_ring.OneIn.Read(commutative), comm_ring.ZeroIn.Read(commutative), vec_space.BasisVectorDef))
		split := a.Have(
			"(1 + g)·B is B + g·B",
			"polynomial_mul(basis_vector(0) + g, «alternating»(g)) = "+
				"«alternating»(g) + polynomial_mul(g, «alternating»(g))",
			By(
				commutative,
				unitIn,
				coefficients,
				alternatingIn,
				polynomial.PolynomialMulDistribLeft.At(R, unitSeries, g, alternating),
				polynomial.PolynomialOneMul.At(R, alternating)))
		a.Do(split.Rw(), Funext())
		m := a.FixAs[Nat]("m")
		upToM := a.TermAs[Set[Nat]]("{j:num | j ≤ m}")
		convolution := a.Have(
			"the m-th coefficient of g·B is a convolution sum",
			"polynomial_mul(g, «alternating»(g), m) = "+
				"module_sum(R.add, R.zero, {i:num | i ≤ m}, λi:num. g(i) * «alternating»(g, m - i))",
			Simp(Fwd(polynomial.PolynomialMulDef)),
			Refl())
		extended := a.Have(
			"each B(m − i) may run its sum up to m, gʲ having no term below degree j",
			Statement{
				Binders:    "∀i:num.",
				Hypotheses: []string{"i ≤ m"},
				Conclusion: "«alternating»(g, m - i) = " +
					"module_sum(R.add, " +
					"    R.zero, " +
					"    {j:num | j ≤ m}, " +
					"    λj:num. alternating_sign(j) * polynomial_pow(g, j, m - i))",
			},
			Derive(func(b *Argument) {
				b.FixAs[Nat]("i")
				b.Assume()
				rest := b.TermAs[Nat]("m - i")
				inside := b.Have(
					"the indices up to m − i are among those up to m",
					"{j:num | j ≤ m - i} ⊆ {j:num | j ≤ m}",
					ByArith(set_basic.SubsetDef))
				vanish := b.Have(
					"past m − i the power gʲ has no term of degree m − i",
					Statement{
						Binders:    "∀j:num.",
						Hypotheses: []string{"j ∈ {j:num | j ≤ m}", "j ∉ {j:num | j ≤ m - i}"},
						Conclusion: "alternating_sign(j) * polynomial_pow(g, j, m - i) = R.zero",
					},
					Derive(func(c *Argument) {
						j := c.FixAs[Nat]("j")
						outside := c.Assume()
						c.Show(
							"gʲ vanishes below degree j",
							ByArith(commutative, outside, signs.At(j), low.At(j, rest)))
					}))
				b.Show(
					"so the longer sum adds only zeros",
					By(
						inside,
						vanish,
						terms,
						num_segment.FiniteBelow.At(m),
						finite_sum.ModuleSumSupport.Read(sums).At(
							upToM,
							b.TermAs[Set[Nat]]("{j:num | j ≤ m - i}"),
							b.TermAs[Fun[Nat, A]]("λj:num. alternating_sign(j) * polynomial_pow(g, j, m - i)"))))
			}))
		swapped := a.Have(
			"so the coefficient is a double sum, over j outside",
			"module_sum(R.add, R.zero, {i:num | i ≤ m}, λi:num. g(i) * «alternating»(g, m - i)) = "+
				"module_sum(R.add, "+
				"    R.zero, "+
				"    {j:num | j ≤ m}, "+
				"    λj:num. "+
				"        module_sum(R.add, "+
				"            R.zero, "+
				"            {i:num | i ≤ m}, "+
				"            λi:num. g(i) * (alternating_sign(j) * polynomial_pow(g, j, m - i))))",
			Derive(func(b *Argument) {
				perIndex := b.Have(
					"term by term",
					Statement{
						Binders:    "∀i:num.",
						Hypotheses: []string{"i ∈ {i:num | i ≤ m}"},
						Conclusion: "g(i) * «alternating»(g, m - i) = " +
							"module_sum(R.add, " +
							"    R.zero, " +
							"    {j:num | j ≤ m}, " +
							"    λj:num. g(i) * (alternating_sign(j) * polynomial_pow(g, j, m - i)))",
					},
					Derive(func(c *Argument) {
						i := c.FixAs[Nat]("i")
						inRange := c.Assume()
						below := c.Have(
							"i ≤ m",
							"i ≤ m",
							BySets(inRange))
						c.Show(
							"extend the inner sum and factor in g(i)",
							By(
								below,
								extended.At(i),
								coefficients,
								terms,
								num_segment.FiniteBelow.At(m),
								ring.LeftDistribSumOn.Read(comm_ring.RingOn.Read(commutative)).At(
									upToM,
									c.MemberOf[on.R](c.TermAs[A]("g(i)"), coefficients.At(i)),
									c.TermAs[Fun[Nat, A]]("λj:num. alternating_sign(j) * polynomial_pow(g, j, m - i)"))))
					}))
				b.Show(
					"exchange the two finite sums",
					By(
						perIndex,
						coefficients,
						terms,
						comm_ring.MulIn.Read(commutative),
						num_segment.FiniteBelow.At(m),
						finite_sum.ModuleSumCongruence.At(
							b.TermAs[Op[A]]("R.add"),
							b.TermAs[A]("R.zero"),
							b.TermAs[Set[Nat]]("{i:num | i ≤ m}"),
							b.TermAs[Fun[Nat, A]]("λi:num. g(i) * «alternating»(g, m - i)"),
							b.TermAs[Fun[Nat, A]](
								"λi:num. "+
									"    module_sum(R.add, "+
									"        R.zero, "+
									"        {j:num | j ≤ m}, "+
									"        λj:num. g(i) * (alternating_sign(j) * polynomial_pow(g, j, m - i)))")),
						finite_sum.ModuleSumSwap.Read(sums).At(
							b.TermAs[Set[Nat]]("{i:num | i ≤ m}"),
							upToM,
							b.TermAs[Fun2[Nat, Nat, A]](
								"λi j:num. g(i) * (alternating_sign(j) * polynomial_pow(g, j, m - i))"))))
			}))
		nextPowers := a.Have(
			"the inner sum over i is (−1)ʲ times the m-th coefficient of g·gʲ = gʲ⁺¹",
			"∀j:num. "+
				"    module_sum(R.add, "+
				"        R.zero, "+
				"        {i:num | i ≤ m}, "+
				"        λi:num. g(i) * (alternating_sign(j) * polynomial_pow(g, j, m - i))) = "+
				"    alternating_sign(j) * polynomial_pow(g, suc(j), m)",
			Derive(func(b *Argument) {
				j := b.FixAs[Nat]("j")
				products := b.TermAs[Fun[Nat, A]]("λi:num. g(i) * polynomial_pow(g, j, m - i)")
				next := b.Have(
					"the m-th coefficient of gʲ⁺¹ is a convolution sum",
					"polynomial_pow(g, suc(j), m) = "+
						"module_sum(R.add, R.zero, {i:num | i ≤ m}, λi:num. g(i) * polynomial_pow(g, j, m - i))",
					Simp(Fwd(polynomial.PolynomialPowSuc.Read(commutative)), Fwd(polynomial.PolynomialMulDef)),
					Refl())
				regroup := b.Have(
					"move the sign out of each term",
					"∀i:num. "+
						"    g(i) * (alternating_sign(j) * polynomial_pow(g, j, m - i)) = "+
						"    alternating_sign(j) * (g(i) * polynomial_pow(g, j, m - i))",
					Derive(func(c *Argument) {
						i := c.FixAs[Nat]("i")
						c.Show(
							"the ring's product commutes",
							ByArith(commutative, coefficients.At(i), signs.At(j), powers.At(j, c.TermAs[Nat]("m - i"))))
					}))
				b.Show(
					"factor out the sign",
					next.Rw(),
					By(
						regroup,
						coefficients,
						powers,
						signs.At(j),
						comm_ring.MulIn.Read(commutative),
						num_segment.FiniteBelow.At(m),
						finite_sum.ModuleSumCongruence.At(
							b.TermAs[Op[A]]("R.add"),
							b.TermAs[A]("R.zero"),
							b.TermAs[Set[Nat]]("{i:num | i ≤ m}"),
							b.TermAs[Fun[Nat, A]]("λi:num. g(i) * (alternating_sign(j) * polynomial_pow(g, j, m - i))"),
							b.TermAs[Fun[Nat, A]]("λi:num. alternating_sign(j) * (g(i) * polynomial_pow(g, j, m - i))")),
						ring.LeftDistribSumOn.Read(comm_ring.RingOn.Read(commutative)).At(
							b.TermAs[Set[Nat]]("{i:num | i ≤ m}"),
							b.MemberOf[on.R](b.TermAs[A]("alternating_sign(j)"), signs.At(j)),
							products)))
			}))
		pairs := a.TermAs[Fun[Nat, A]](
			"λj:num. " +
				"    alternating_sign(j) * polynomial_pow(g, j, m) + " +
				"    alternating_sign(j) * polynomial_pow(g, suc(j), m)")
		shiftedTerms := a.Have(
			"each sign times the next power's coefficient lies in R",
			"∀j:num. alternating_sign(j) * polynomial_pow(g, suc(j), m) ∈ R.carrier",
			Derive(func(b *Argument) {
				j := b.FixAs[Nat]("j")
				b.Show(
					"a product of members of R",
					By(signs.At(j), powers.At(b.TermAs[Nat]("suc(j)"), m), comm_ring.MulIn.Read(commutative)))
			}))
		pairsIn := a.Have(
			"so each pair of signed coefficients lies in R",
			"∀j:num. "+
				"    alternating_sign(j) * polynomial_pow(g, j, m) + "+
				"    alternating_sign(j) * polynomial_pow(g, suc(j), m) ∈ "+
				"    R.carrier",
			By(terms, shiftedTerms, comm_ring.AddIn.Read(commutative)))
		telescoped := a.Have(
			"the sum of the pairs telescopes",
			"∀N:num. "+
				"    module_sum(R.add, "+
				"        R.zero, "+
				"        {j:num | j ≤ N}, "+
				"        λj:num. "+
				"            alternating_sign(j) * polynomial_pow(g, j, m) + "+
				"            alternating_sign(j) * polynomial_pow(g, suc(j), m)) = "+
				"    polynomial_pow(g, 0, m) + alternating_sign(N) * polynomial_pow(g, suc(N), m)",
			Derive(func(b *Argument) {
				b.Induct("N")
				b.Base(
					"the sum up to 0 is its one pair, with sign one",
					func(c *Argument) {
						zeroIndex := c.TermAs[Nat]("0")
						single := c.Have(
							"the sum up to 0 is the pair at 0",
							"module_sum(R.add, "+
								"    R.zero, "+
								"    {j:num | j ≤ 0}, "+
								"    λj:num. "+
								"        alternating_sign(j) * polynomial_pow(g, j, m) + "+
								"        alternating_sign(j) * polynomial_pow(g, suc(j), m)) = "+
								"alternating_sign(0) * polynomial_pow(g, 0, m) + "+
								"alternating_sign(0) * polynomial_pow(g, suc(0), m)",
							Simp(Fwd(num_segment.BelowClauses)),
							BySets(
								pairsIn,
								finite_sum.ModuleSumSingle.Read(sums).At(c.TermAs[Set[Nat]]("{0}"), zeroIndex, pairs)))
						c.Show(
							"the sign at 0 is one",
							ByArith(
								commutative,
								single,
								group.AlternatingSignDef,
								comm_ring.OneIn.Read(commutative),
								powers.At(zeroIndex, m),
								powers.At(c.TermAs[Nat]("suc(0)"), m)))
					})
				b.Step(
					"the next pair cancels the last remainder and leaves the next",
					func(c *Argument, ih Fact) {
						n := c.TermAs[Nat]("N")
						next := c.TermAs[Nat]("suc(N)")
						fresh := c.Have(
							"N + 1 is not at most N",
							"¬(suc(N) ≤ N)",
							ByArith())
						inserted := c.Have(
							"the sum up to N + 1 adds the pair at N + 1",
							"module_sum(R.add, "+
								"    R.zero, "+
								"    {j:num | j ≤ suc(N)}, "+
								"    λj:num. "+
								"        alternating_sign(j) * polynomial_pow(g, j, m) + "+
								"        alternating_sign(j) * polynomial_pow(g, suc(j), m)) = "+
								"alternating_sign(suc(N)) * polynomial_pow(g, suc(N), m) + "+
								"alternating_sign(suc(N)) * polynomial_pow(g, suc(suc(N)), m) + "+
								"module_sum(R.add, "+
								"    R.zero, "+
								"    {j:num | j ≤ N}, "+
								"    λj:num. "+
								"        alternating_sign(j) * polynomial_pow(g, j, m) + "+
								"        alternating_sign(j) * polynomial_pow(g, suc(j), m))",
							Simp(Fwd(num_segment.BelowClauses)),
							BySets(
								fresh,
								pairsIn,
								num_segment.FiniteBelow.At(n),
								finite_sum.ModuleSumInsert.Read(sums).At(c.TermAs[Set[Nat]]("{j:num | j ≤ N}"), next, pairs)))
						flip := c.Have(
							"one sign more is the negative",
							"alternating_sign(suc(N)) = -alternating_sign(N)",
							By(group.AlternatingSignDef))
						c.Show(
							"the remainder (−1)ᴺ·gᴺ⁺¹ cancels against the new pair's first term",
							inserted.Rw(),
							ih.Rw(),
							ByArith(
								commutative,
								Scaled(c.TermAs[A]("polynomial_pow(g, suc(N), m)"), flip),
								signs.At(n),
								signs.At(next),
								powers.At(c.TermAs[Nat]("0"), m),
								powers.At(next, m),
								powers.At(c.TermAs[Nat]("suc(suc(N))"), m)))
					})
			}))
		secondSum := a.Have(
			"so the m-th coefficient of g·B is Σ (−1)ʲ·gʲ⁺¹ at m",
			"polynomial_mul(g, «alternating»(g), m) = "+
				"module_sum(R.add, "+
				"    R.zero, "+
				"    {j:num | j ≤ m}, "+
				"    λj:num. alternating_sign(j) * polynomial_pow(g, suc(j), m))",
			By(
				convolution,
				swapped,
				nextPowers,
				finite_sum.ModuleSumCongruence.At(
					a.TermAs[Op[A]]("R.add"),
					a.TermAs[A]("R.zero"),
					upToM,
					a.TermAs[Fun[Nat, A]](
						"λj:num. "+
							"    module_sum(R.add, "+
							"        R.zero, "+
							"        {i:num | i ≤ m}, "+
							"        λi:num. g(i) * (alternating_sign(j) * polynomial_pow(g, j, m - i)))"),
					a.TermAs[Fun[Nat, A]]("λj:num. alternating_sign(j) * polynomial_pow(g, suc(j), m)"))))
		together := a.Have(
			"and with B(m) it is the sum of the pairs",
			"«alternating»(g, m) + polynomial_mul(g, «alternating»(g), m) = "+
				"module_sum(R.add, "+
				"    R.zero, "+
				"    {j:num | j ≤ m}, "+
				"    λj:num. "+
				"        alternating_sign(j) * polynomial_pow(g, j, m) + "+
				"        alternating_sign(j) * polynomial_pow(g, suc(j), m))",
			By(
				secondSum,
				terms,
				shiftedTerms,
				num_segment.FiniteBelow.At(m),
				finite_sum.ModuleSumAdd.Read(sums).At(
					upToM,
					a.TermAs[Fun[Nat, A]]("λj:num. alternating_sign(j) * polynomial_pow(g, j, m)"),
					a.TermAs[Fun[Nat, A]]("λj:num. alternating_sign(j) * polynomial_pow(g, suc(j), m)"))))
		unit := a.Have(
			"g⁰ is the one polynomial",
			"polynomial_pow(g, 0, m) = basis_vector(0, m)",
			By(polynomial.PolynomialPowZero.Read(commutative).At(g)))
		a.Show(
			"which leaves the coefficient of g⁰, gᵐ⁺¹ having no term of degree m",
			Simp(Fwd(vec_space.VecAddDef)),
			ByArith(
				commutative,
				together,
				telescoped.At(m),
				unit,
				low.At(a.TermAs[Nat]("suc(m)"), m),
				signs.At(m),
				unitIn.At(m),
				powers.At(a.TermAs[Nat]("suc(m)"), m)))
	}),
})}
