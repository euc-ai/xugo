// series_powers.go — the convolution powers of a real series with no
// constant term: the j-th power starts at degree j.

package formal_composition

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/formal_series"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/real/real_pow"
	"github.com/euc-ai/xugo/library/proofs/real/real_ring"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_space"
	"github.com/euc-ai/xugo/library/registry"
)

// PowerEulerDerivative — the Euler derivative of a power, coefficient by
// coefficient over ℝ: n times the n-th coefficient of gʲ⁺¹ is j + 1 times the
// n-th coefficient of (i·g(i))·gʲ. It is the power rule for the Euler
// derivative read in ℝ's ring, where the numeral n is &n.
var PowerEulerDerivative = powerEulerDerivativeThm{family.Add(registry.ProofEntry{
	Name: "PowerEulerDerivative",
	Key:  "prop_c7201f901cdf2dc9",
	Build: family.Theorem("∀g:(num → real). ∀j n:num. "+
		"    &n * polynomial_pow(real_add, &0, real_mul, &1, g, suc(j), n) = "+
		"    &(suc(j)) * "+
		"    polynomial_mul(real_add, "+
		"        &0, "+
		"        real_mul, "+
		"        λi:num. &i * g(i), "+
		"        polynomial_pow(real_add, &0, real_mul, &1, g, j), "+
		"        n)",
		func(a *Argument, g *Arrow[Nat, Real], j, n *Expr[Nat]) {
			ringRule := a.Have(
				"the power rule for the Euler derivative, read in ℝ's ring",
				"(λk:num. "+
					"    monoid_pow(real_add, &0, &1, k) * "+
					"    polynomial_pow(real_add, &0, real_mul, &1, g, suc(j), k)) = "+
					"vec_scalar_mul(real_mul, "+
					"    monoid_pow(real_add, &0, &1, suc(j)), "+
					"    polynomial_mul(real_add, "+
					"        &0, "+
					"        real_mul, "+
					"        λk:num. monoid_pow(real_add, &0, &1, k) * g(k), "+
					"        polynomial_pow(real_add, &0, real_mul, &1, g, j)))",
				By(set_basic.InUniv, formal_series.PowerEulerDerivative.Read(real_ring.CommRingOn).At(g, j)))
			numerals := a.Simplified(ringRule, Fwd(real_ring.AddPowOne))
			a.Show(
				"read at n",
				By(numerals, vec_space.VecScalarMulDef))
		}),
})}

// SubstitutionEulerDerivative — the chain rule for substitution into a series
// with no constant term, in Euler form: n times the n-th coefficient of
// Σ c(j)·gʲ is the n-th coefficient of (i·g(i))·Σ (j + 1)·c(j + 1)·gʲ. The
// term j = 0 is n times the n-th coefficient of 1, which is 0; each later
// term is the Euler derivative of a power; summing over j first and then
// over i, the inner sum at i ≥ 1 stops at n − i, past which gʲ has no term
// of degree n − i.
var SubstitutionEulerDerivative = substitutionEulerDerivativeThm{family.Add(registry.ProofEntry{
	Name: "SubstitutionEulerDerivative",
	Key:  "prop_92a4d15e7d4b2e3c",
	Build: family.Theorem(Statement{
		Binders:    "∀c g:(num → real). ∀n:num.",
		Hypotheses: []string{"g(0) = &0"},
		Conclusion: "&n * " +
			"(Σ_{j∈{j:num | j ≤ n}} c(j) * polynomial_pow(real_add, &0, real_mul, &1, g, j, n)) = " +
			"Σ_{i∈{i:num | i ≤ n}} (&i * g(i)) * " +
			"Σ_{j∈{j:num | j ≤ n - i}} (&(suc(j)) * c(suc(j))) * " +
			"polynomial_pow(real_add, &0, real_mul, &1, g, j, n - i)",
	},
		func(a *Argument, c, g *Arrow[Nat, Real], n *Expr[Nat], noConstant Fact) {
			upToN := a.TermAs[Set[Nat]]("{i:num | i ≤ n}")
			belowN := a.TermAs[Set[Nat]]("{j:num | j < n}")
			lowTerms := a.Have(
				"gʲ has no term below degree j",
				"∀j k:num. k < j ⇒ polynomial_pow(real_add, &0, real_mul, &1, g, j, k) = &0",
				By(
					noConstant,
					set_basic.InUniv,
					At(Read(formal_series.PowerLowTermsVanish, real_ring.CommRingOn), g)))
			sameRange := a.Have(
				"the indices up to n are those below n + 1",
				"{j:num | j ≤ n} = {j:num | j < n + 1}",
				ByArith(set_basic.Extension))
			peeled := a.Have(
				"peel off the term j = 0",
				"Σ_{j∈{j:num | j ≤ n}} c(j) * polynomial_pow(real_add, &0, real_mul, &1, g, j, n) = "+
					"c(0) * polynomial_pow(real_add, &0, real_mul, &1, g, 0, n) + "+
					"Σ_{j∈{j:num | j < n}} c(suc(j)) * polynomial_pow(real_add, &0, real_mul, &1, g, suc(j), n)",
				By(
					sameRange,
					real_sum.SumBelowPeelFirst.At(
						n,
						a.TermAs[Fun[Nat, Real]]("λj:num. c(j) * polynomial_pow(real_add, &0, real_mul, &1, g, j, n)")),
					nat_arith.Add1))
			unit := a.Have(
				"g⁰ is the unit series",
				"polynomial_pow(real_add, &0, real_mul, &1, g, 0, n) = COND(n = 0, &1, &0)",
				By(
					polynomial.PolynomialPowZero.Read(real_ring.CommRingOn).At(g),
					vec_space.BasisVectorDef.At(a.TermAs[Real]("&0"), a.TermAs[Real]("&1"), a.TermAs[Nat]("0"), n)))
			firstTerm := a.Have(
				"so the term j = 0 vanishes against the factor n",
				"&n * (c(0) * polynomial_pow(real_add, &0, real_mul, &1, g, 0, n)) = &0",
				ByArith(unit))
			laterTerms := a.Have(
				"each later term is the Euler derivative of a power",
				"∀j:num. "+
					"    &n * (c(suc(j)) * polynomial_pow(real_add, &0, real_mul, &1, g, suc(j), n)) = "+
					"    Σ_{i∈{i:num | i ≤ n}} (&i * g(i)) * "+
					"    ((&(suc(j)) * c(suc(j))) * polynomial_pow(real_add, &0, real_mul, &1, g, j, n - i))",
				Derive(func(b *Argument) {
					j := b.FixAs[Nat]("j")
					weight := b.TermAs[Real]("&(suc(j)) * c(suc(j))")
					convolution := b.Have(
						"the n-th coefficient of (i·g(i))·gʲ is a convolution sum",
						"polynomial_mul(real_add, "+
							"    &0, "+
							"    real_mul, "+
							"    λi:num. &i * g(i), "+
							"    polynomial_pow(real_add, &0, real_mul, &1, g, j), "+
							"    n) = "+
							"Σ_{i∈{i:num | i ≤ n}} (&i * g(i)) * polynomial_pow(real_add, &0, real_mul, &1, g, j, n - i)",
						By(
							num_segment.FiniteBelow.At(n),
							real_sum.RealModuleSum.At(
								b.TermAs[Fun[Nat, Real]](
									"λi:num. (&i * g(i)) * polynomial_pow(real_add, &0, real_mul, &1, g, j, n - i)"),
								upToN),
							polynomial.PolynomialMulDef.At(
								b.TermAs[Fun2[Real, Real, Real]]("real_add"),
								b.TermAs[Real]("&0"),
								b.TermAs[Fun2[Real, Real, Real]]("real_mul"),
								b.TermAs[Fun[Nat, Real]]("λi:num. &i * g(i)"),
								b.TermAs[Fun[Nat, Real]]("polynomial_pow(real_add, &0, real_mul, &1, g, j)"),
								n)))
					regroup := b.Have(
						"move the weight (j + 1)·c(j + 1) inside each term",
						"∀i:num. "+
							"    (&(suc(j)) * c(suc(j))) * "+
							"    ((&i * g(i)) * polynomial_pow(real_add, &0, real_mul, &1, g, j, n - i)) = "+
							"    (&i * g(i)) * "+
							"    ((&(suc(j)) * c(suc(j))) * polynomial_pow(real_add, &0, real_mul, &1, g, j, n - i))",
						b.ForEach(func(i *Expr[Nat]) Action { return ByArith() }))
					b.Show(
						"multiply the Euler derivative of gʲ⁺¹ by c(j + 1)",
						ByArith(
							convolution,
							regroup,
							Scaled(b.TermAs[Real]("c(suc(j))"), PowerEulerDerivative.At(g, j, n)),
							real_sum.ScalarLeft.At(
								weight,
								b.TermAs[Fun[Nat, Real]](
									"λi:num. (&i * g(i)) * polynomial_pow(real_add, &0, real_mul, &1, g, j, n - i)"),
								upToN),
							real_sum.CongruenceEverywhere.At(
								upToN,
								b.TermAs[Fun[Nat, Real]](
									"λi:num. "+
										"    (&(suc(j)) * c(suc(j))) * "+
										"    ((&i * g(i)) * polynomial_pow(real_add, &0, real_mul, &1, g, j, n - i))"),
								b.TermAs[Fun[Nat, Real]](
									"λi:num. "+
										"    (&i * g(i)) * "+
										"    ((&(suc(j)) * c(suc(j))) * polynomial_pow(real_add, &0, real_mul, &1, g, j, n - i))"))))
				}))
			doubleSum := a.Have(
				"so n times the sum is a double sum over j < n and i ≤ n",
				"&n * (Σ_{j∈{j:num | j ≤ n}} c(j) * polynomial_pow(real_add, &0, real_mul, &1, g, j, n)) = "+
					"Σ_{j∈{j:num | j < n}} Σ_{i∈{i:num | i ≤ n}} (&i * g(i)) * "+
					"((&(suc(j)) * c(suc(j))) * polynomial_pow(real_add, &0, real_mul, &1, g, j, n - i))",
				ByArith(
					Scaled(a.TermAs[Real]("&n"), peeled),
					firstTerm,
					laterTerms,
					real_sum.ScalarLeft.At(
						a.TermAs[Real]("&n"),
						a.TermAs[Fun[Nat, Real]](
							"λj:num. c(suc(j)) * polynomial_pow(real_add, &0, real_mul, &1, g, suc(j), n)"),
						belowN),
					real_sum.CongruenceEverywhere.At(
						belowN,
						a.TermAs[Fun[Nat, Real]](
							"λj:num. &n * (c(suc(j)) * polynomial_pow(real_add, &0, real_mul, &1, g, suc(j), n))"),
						a.TermAs[Fun[Nat, Real]]("λj:num. "+
							"    Σ_{i∈{i:num | i ≤ n}} (&i * g(i)) * "+
							"    ((&(suc(j)) * c(suc(j))) * polynomial_pow(real_add, &0, real_mul, &1, g, j, n - i))"))))
			innerSums := a.Have(
				"at i ≥ 1 the inner sum stops at n − i, where gʲ has no term below degree j",
				Statement{
					Binders:    "∀i:num.",
					Hypotheses: []string{"i ≤ n"},
					Conclusion: "Σ_{j∈{j:num | j < n}} (&i * g(i)) * " +
						"((&(suc(j)) * c(suc(j))) * polynomial_pow(real_add, &0, real_mul, &1, g, j, n - i)) = " +
						"(&i * g(i)) * " +
						"Σ_{j∈{j:num | j ≤ n - i}} (&(suc(j)) * c(suc(j))) * " +
						"polynomial_pow(real_add, &0, real_mul, &1, g, j, n - i)",
				},
				Derive(func(b *Argument) {
					b.FixAs[Nat]("i")
					inRange := b.Assume()
					terms := b.TermAs[Fun[Nat, Real]](
						"λj:num. (&(suc(j)) * c(suc(j))) * polynomial_pow(real_add, &0, real_mul, &1, g, j, n - i)")
					factorOut := b.Have(
						"factor out i·g(i)",
						"(&i * g(i)) * "+
							"Σ_{j∈{j:num | j < n}} (&(suc(j)) * c(suc(j))) * "+
							"polynomial_pow(real_add, &0, real_mul, &1, g, j, n - i) = "+
							"Σ_{j∈{j:num | j < n}} (&i * g(i)) * "+
							"((&(suc(j)) * c(suc(j))) * polynomial_pow(real_add, &0, real_mul, &1, g, j, n - i))",
						By(real_sum.ScalarLeft.At(b.TermAs[Real]("&i * g(i)"), terms, belowN)))
					b.Cases(b.TermAs[Bool]("i = 0"))
					b.When(
						"at i = 0 both sides carry the factor 0",
						func(d *Argument, atZero Fact) {
							d.Show(
								"both sides are 0",
								ByArith(atZero, factorOut))
						})
					b.Otherwise(
						"at i ≥ 1 the terms past n − i vanish",
						func(d *Argument, positive Fact) {
							inside := d.Have(
								"the indices up to n − i lie below n",
								"{j:num | j ≤ n - i} ⊆ {j:num | j < n}",
								ByArith(positive, inRange, set_basic.SubsetDef))
							vanish := d.Have(
								"past n − i the power gʲ has no term of degree n − i",
								Statement{
									Binders:    "∀j:num.",
									Hypotheses: []string{"j ∈ {j:num | j < n}", "j ∉ {j:num | j ≤ n - i}"},
									Conclusion: "(&(suc(j)) * c(suc(j))) * polynomial_pow(real_add, &0, real_mul, &1, g, j, n - i) = " +
										"&0",
								},
								Derive(func(e *Argument) {
									j := e.FixAs[Nat]("j")
									outside := e.Assume()
									e.Show(
										"gʲ vanishes below degree j",
										ByArith(outside, lowTerms.At(j, e.TermAs[Nat]("n - i"))))
								}))
							d.Show(
								"so the shorter sum is the whole one",
								ByArith(
									factorOut,
									inside,
									vanish,
									Scaled(
										d.TermAs[Real]("&i * g(i)"),
										real_sum.Superset.At(d.TermAs[Set[Nat]]("{j:num | j ≤ n - i}"), belowN, terms))))
						})
				}))
			a.Show(
				"sum over i first",
				By(
					doubleSum,
					innerSums,
					num_segment.FiniteBelow.At(n),
					num_segment.FiniteBelowStrict.At(n),
					real_sum.Swap.At(
						belowN,
						upToN,
						a.TermAs[Fun2[Nat, Nat, Real]]("λj i:num. "+
							"    (&i * g(i)) * "+
							"    ((&(suc(j)) * c(suc(j))) * polynomial_pow(real_add, &0, real_mul, &1, g, j, n - i))")),
					real_sum.Congruence.At(
						upToN,
						a.TermAs[Fun[Nat, Real]]("λi:num. "+
							"    Σ_{j∈{j:num | j < n}} (&i * g(i)) * "+
							"    ((&(suc(j)) * c(suc(j))) * polynomial_pow(real_add, &0, real_mul, &1, g, j, n - i))"),
						a.TermAs[Fun[Nat, Real]]("λi:num. "+
							"    (&i * g(i)) * "+
							"    Σ_{j∈{j:num | j ≤ n - i}} (&(suc(j)) * c(suc(j))) * "+
							"    polynomial_pow(real_add, &0, real_mul, &1, g, j, n - i)"))))
		}),
})}

// AlternatingPowersInverse — when g has no constant term, Σ (−1)ʲ·gʲ is the
// inverse of 1 + g under convolution, coefficient by coefficient over ℝ: at
// degree m its coefficient plus that of g times it is 1 at m = 0 and 0
// elsewhere. It is the inverse read in ℝ's ring, where the alternating signs
// are the powers of −1 and a finite sum is Σ.
var AlternatingPowersInverse = alternatingPowersInverseThm{family.Add(registry.ProofEntry{
	Name: "AlternatingPowersInverse",
	Key:  "prop_c3b90f5a98ca3dde",
	Build: family.Theorem(Statement{
		Binders:    "∀g:(num → real). ∀m:num.",
		Hypotheses: []string{"g(0) = &0"},
		Conclusion: "(Σ_{j∈{j:num | j ≤ m}} (-&1) ^ j * " +
			"    polynomial_pow(real_add, &0, real_mul, &1, g, j, m)) + " +
			"(Σ_{i∈{i:num | i ≤ m}} g(i) * " +
			"    Σ_{j∈{j:num | j ≤ m - i}} (-&1) ^ j * " +
			"    polynomial_pow(real_add, &0, real_mul, &1, g, j, m - i)) = " +
			"COND(m = 0, &1, &0)",
		Abbrev: Abbrev{
			{Name: "alternating", Text: "λg:(num → real). λk:num. " +
				"    module_sum(real_add, " +
				"        real_of_num(0), " +
				"        {j:num | j ≤ k}, " +
				"        λj:num. " +
				"            alternating_sign(real_of_num(1), real_neg, j) * " +
				"            polynomial_pow(real_add, real_of_num(0), real_mul, real_of_num(1), g, j, k))"},
		},
	}, func(a *Argument, g *Arrow[Nat, Real], m *Expr[Nat], noConstant Fact) {
		alternating := a.TermAs[Fun[Nat, Real]]("«alternating»(g)")
		unitSeries := a.TermAs[Fun[Nat, Real]]("basis_vector(real_of_num(0), real_of_num(1), 0)")
		inverse := a.Have(
			"Σ (−1)ʲ·gʲ inverts 1 + g, read in ℝ's ring",
			"polynomial_mul(real_add, "+
				"    &0, "+
				"    real_mul, "+
				"    vec_add(real_add, basis_vector(real_of_num(0), real_of_num(1), 0), g), "+
				"    «alternating»(g)) = "+
				"basis_vector(real_of_num(0), real_of_num(1), 0)",
			By(
				noConstant,
				set_basic.InUniv,
				formal_series.AlternatingPowersInverse.Read(real_ring.CommRingOn).At(g)))
		real := a.Have(
			"the unit series, g and the alternating sum are real sequences",
			"∀i:num. "+
				"    basis_vector(real_of_num(0), real_of_num(1), 0, i) ∈ 𝕌 ∧ g(i) ∈ 𝕌 ∧ «alternating»(g, i) ∈ 𝕌",
			By(set_basic.InUniv))
		inverseAtM := a.Have(
			"at degree m",
			"polynomial_mul(real_add, "+
				"    &0, "+
				"    real_mul, "+
				"    vec_add(real_add, basis_vector(real_of_num(0), real_of_num(1), 0), g), "+
				"    «alternating»(g), "+
				"    m) = "+
				"COND(m = 0, &1, &0)",
			By(inverse, vec_space.BasisVectorDef))
		distributed := a.Have(
			"the product distributes over 1 + g",
			"polynomial_mul(real_add, "+
				"    &0, "+
				"    real_mul, "+
				"    vec_add(real_add, basis_vector(real_of_num(0), real_of_num(1), 0), g), "+
				"    «alternating»(g), "+
				"    m) = "+
				"polynomial_mul(real_add, "+
				"    &0, "+
				"    real_mul, "+
				"    basis_vector(real_of_num(0), real_of_num(1), 0), "+
				"    «alternating»(g), "+
				"    m) + "+
				"polynomial_mul(real_add, &0, real_mul, g, «alternating»(g), m)",
			By(
				real,
				vec_space.VecAddDef,
				polynomial.PolynomialMulDistribLeft.Read(real_ring.CommRingOn).At(unitSeries, g, alternating)))
		unit := a.Have(
			"and the unit series times the sum is the sum",
			"polynomial_mul(real_add, "+
				"    &0, "+
				"    real_mul, "+
				"    basis_vector(real_of_num(0), real_of_num(1), 0), "+
				"    «alternating»(g)) = "+
				"«alternating»(g)",
			By(real, polynomial.PolynomialOneMul.Read(real_ring.CommRingOn).At(alternating)))
		atM := a.Have(
			"so at degree m the sum plus g times it is the unit series",
			"«alternating»(g, m) + polynomial_mul(real_add, &0, real_mul, g, «alternating»(g), m) = "+
				"COND(m = 0, &1, &0)",
			By(inverseAtM, a.Simplified(distributed, Fwd(unit))))
		sums := a.Have(
			"each coefficient of the alternating sum is Σ (−1)ʲ·gʲ",
			"∀k:num. "+
				"    «alternating»(g, k) = "+
				"    Σ_{j∈{j:num | j ≤ k}} (-&1) ^ j * polynomial_pow(real_add, &0, real_mul, &1, g, j, k)",
			Derive(func(b *Argument) {
				k := b.FixAs[Nat]("k")
				b.Show(
					"the powers of −1 are ℝ's alternating signs, and a finite sum is Σ",
					Simp(Fwd(real_pow.NegOnePowAlternatingSign)),
					By(
						num_segment.FiniteBelow.At(k),
						real_sum.RealModuleSum.At(
							b.TermAs[Fun[Nat, Real]](
								"λj:num. alternating_sign(&1, real_neg, j) * polynomial_pow(real_add, &0, real_mul, &1, g, j, k)"),
							b.TermAs[Set[Nat]]("{j:num | j ≤ k}"))))
			}))
		convolution := a.Have(
			"the m-th coefficient of g times the sum is a convolution sum",
			"polynomial_mul(real_add, &0, real_mul, g, «alternating»(g), m) = "+
				"Σ_{i∈{i:num | i ≤ m}} g(i) * "+
				"Σ_{j∈{j:num | j ≤ m - i}} (-&1) ^ j * "+
				"polynomial_pow(real_add, &0, real_mul, &1, g, j, m - i)",
			Simp(Fwd(polynomial.PolynomialMulDef), Fwd(sums)),
			By(
				num_segment.FiniteBelow.At(m),
				real_sum.RealModuleSum.At(
					a.TermAs[Fun[Nat, Real]]("λi:num. "+
						"    g(i) * "+
						"    Σ_{j∈{j:num | j ≤ m - i}} (-&1) ^ j * "+
						"    polynomial_pow(real_add, &0, real_mul, &1, g, j, m - i)"),
					a.TermAs[Set[Nat]]("{i:num | i ≤ m}"))))
		a.Show(
			"so the two sums add to the coefficient of the unit series",
			By(atM, sums.At(m), convolution))
	}),
})}
