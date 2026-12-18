// series_powers.go — the convolution powers of a sequence over a ring: their
// terms stay in the ring, a ring homomorphism carries them to the powers of
// the image sequence, and twisting the sequence by the powers of a point
// twists its convolutions and its powers.

package polynomial

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_space"
	"github.com/euc-ai/xugo/library/registry"
)

// SeriesPowIn — every convolution power of a sequence with its terms in the
// ring's carrier has its terms there: the zeroth power is the one
// polynomial, and each further power is a convolution of two such sequences.
var SeriesPowIn = seriesPowInThm{family.Add(registry.ProofEntry{
	Name: "SeriesPowIn",
	Key:  "prop_e452ea005afc802",
	Build: family.Theorem(Statement{
		Binders:    "∀R:comm_ring_on(A). ∀p:(num → A). ∀k n:num.",
		Hypotheses: []string{"∀i:num. p(i) ∈ R.carrier"},
		Conclusion: "polynomial_pow(p, k, n) ∈ R.carrier",
	}, func(arg *Argument, ring comm_ring.CommRingFact[on.R], p *Arrow[Nat, A], coefficients Fact) {
		arg.Induct("k")
		arg.Base(
			"the zeroth power is the one polynomial",
			func(b *Argument) {
				n := b.FixAs[Nat]("n")
				b.Show(
					"its terms are one and zero",
					Simp(Fwd(PolynomialPowZero.Read(ring))),
					By(
						comm_ring.OneIn.Read(ring),
						comm_ring.ZeroIn.Read(ring),
						vec_space.BasisVectorDef.At(b.TermAs[A]("R.zero"), b.TermAs[A]("R.one"), b.TermAs[Nat]("0"), n)))
			})
		arg.Step(
			"the next power is the convolution of p with the last one",
			func(b *Argument, previous Fact) {
				k := b.TermAs[Nat]("k")
				n := b.FixAs[Nat]("n")
				b.Show(
					"a convolution of two sequences over R",
					PolynomialPowSuc.Read(ring).At(k, p).Rw(),
					By(
						ring,
						coefficients,
						previous,
						SeriesMulIn.At(
							b.TermAs[module_record.RingOps[A]]("R"), p, b.TermAs[Fun[Nat, A]]("polynomial_pow(p, k)"), n)))
			})
	}),
})}

// ConvolutionPowerRingMap — a ring homomorphism carries every convolution
// power of a sequence with its terms in its source's carrier to the same power
// of the image sequence. By induction on the power: it keeps the one and the
// zero, the terms of the one polynomial, and at the next power it passes
// through the convolution of the sequence with the last power.
var ConvolutionPowerRingMap = convolutionPowerRingMapThm{family.Add(registry.ProofEntry{
	Name: "ConvolutionPowerRingMap",
	Key:  "prop_2467db6f067bee41",
	Build: family.Theorem(Statement{
		Binders:    "∀R:comm_ring_on(A). ∀S:comm_ring_on(B). ∀ι:(A → B). ∀p:(num → A). ∀k:num.",
		Hypotheses: []string{"ring_homomorphism(R, S, ι)", "∀n:num. p(n) ∈ R.carrier"},
		Conclusion: "(λn:num. ι(polynomial_pow(p, k, n))) = polynomial_pow(λi:num. ι(p(i)), k)",
	}, func(
		a *Argument,
		R comm_ring.CommRingFact[on.R],
		S comm_ring.CommRingFact[on.S],
		ι *Arrow[A, B],
		p *Arrow[Nat, A],
		hom, coefficients Fact,
	) {
		source := a.TermAs[module_record.RingOps[A]]("R")
		target := a.TermAs[module_record.RingOps[B]]("S")
		a.Induct("k")
		a.Base(
			"the homomorphism keeps one and zero, the terms of the one polynomial",
			func(b *Argument) {
				b.Do(
					Simp(Fwd(PolynomialPowZero.Read(R)), Fwd(PolynomialPowZero.Read(S))),
					Funext())
				n := b.FixAs[Nat]("n")
				b.Show(
					"term by term",
					By(
						ring_homomorphism.MapOne.Read(hom),
						ring_homomorphism.MapZero.Read(hom),
						vec_space.BasisVectorDef.At(b.TermAs[A]("R.zero"), b.TermAs[A]("R.one"), b.TermAs[Nat]("0"), n),
						vec_space.BasisVectorDef.At(b.TermAs[B]("S.zero"), b.TermAs[B]("S.one"), b.TermAs[Nat]("0"), n)))
			})
		a.Step(
			"the homomorphism passes through the convolution of p with the last power",
			func(b *Argument, previous Fact) {
				k := b.TermAs[Nat]("k")
				power := b.TermAs[Fun[Nat, A]]("polynomial_pow(p, k)")
				powerIn := b.Have(
					"the last power is a sequence over R",
					"∀n:num. polynomial_pow(p, k, n) ∈ R.carrier",
					By(coefficients, At(Read(SeriesPowIn, R), p, k)))
				mapped := b.Have(
					"the homomorphism carries the convolution of p with the last power",
					"(λn:num. ι(polynomial_mul(p, polynomial_pow(p, k), n))) = "+
						"polynomial_mul(λi:num. ι(p(i)), λi:num. ι(polynomial_pow(p, k, i)))",
					By(R, S, hom, coefficients, powerIn, ConvolutionRingMap.At(source, target, ι, p, power)))
				b.Show(
					"to the image sequence times the image of the last power",
					Simp(Fwd(PolynomialPowSuc.Read(R)), Fwd(PolynomialPowSuc.Read(S))),
					mapped.Rw(),
					previous.Rw(),
					Basic())
			})
	}),
})}

// ConvolutionTwist — twisting two sequences by the powers of a point x of
// the ring twists their convolution: the convolution of p(i)·xⁱ and q(i)·xⁱ
// is, at m, the convolution of p and q at m times xᵐ. Each product
// p(i)xⁱ · q(m − i)xᵐ⁻ⁱ is p(i)q(m − i) · xᵐ, and xᵐ comes out of the sum.
var ConvolutionTwist = convolutionTwistThm{family.Add(registry.ProofEntry{
	Name: "ConvolutionTwist",
	Key:  "prop_11f9baea0f416bc7",
	Build: comm_ring.CommRingOn.Law(Statement{
		Binders: "∀p q:(num → A). ∀x:A. ∀m:num.",
		Hypotheses: []string{
			"∀i:num. p(i) ∈ R.carrier ∧ q(i) ∈ R.carrier",
			"x ∈ R.carrier",
		},
		Conclusion: "polynomial_mul(λi:num. p(i) * monoid_pow(R.mul, R.one, x, i), " +
			"    λi:num. q(i) * monoid_pow(R.mul, R.one, x, i), " +
			"    m) = " +
			"polynomial_mul(p, q, m) * monoid_pow(R.mul, R.one, x, m)",
	},
		func(
			a *Argument,
			R comm_ring.CommRingFact[on.R],
			p, q *Arrow[Nat, A],
			x *Member[A, on.R],
			m *Expr[Nat],
			terms Fact,
		) {
			powers := ring.PowIn.Read(comm_ring.RingOn.Read(R))
			below := a.TermAs[Set[Nat]]("{i:num | i ≤ m}")
			termwise := a.Have(
				"each product p(i)xⁱ · q(m − i)xᵐ⁻ⁱ is p(i)q(m − i) · xᵐ",
				Statement{
					Binders:    "∀i:num.",
					Hypotheses: []string{"i ≤ m"},
					Conclusion: "p(i) * " +
						"monoid_pow(R.mul, R.one, x, i) * " +
						"(q(m - i) * monoid_pow(R.mul, R.one, x, m - i)) = " +
						"p(i) * q(m - i) * monoid_pow(R.mul, R.one, x, m)",
				},
				Derive(func(b *Argument) {
					i := b.FixAs[Nat]("i")
					bound := b.Assume()
					rest := b.TermAs[Nat]("m - i")
					exponents := b.Have(
						"xᵐ is xⁱ·xᵐ⁻ⁱ, as i ≤ m",
						"monoid_pow(R.mul, R.one, x, m) = "+
							"monoid_pow(R.mul, R.one, x, i) * monoid_pow(R.mul, R.one, x, m - i)",
						Derive(func(c *Argument) {
							whole := c.Have(
								"i + (m − i) is m",
								"i + (m - i) = m",
								ByArith(bound))
							c.Show(
								"powers of x add their exponents",
								By(whole, x, comm_monoid.PowAddOn.Read(comm_ring.MulMonoidOn.Read(R)).AsFact().At(x, i, rest)))
						}))
					b.Show(
						"so the factors rearrange",
						exponents.Rw(),
						ByArith(R, terms.At(i), terms.At(rest), powers.At(x, i), powers.At(x, rest)))
				}))
			summed := a.Have(
				"so the sum of the products is the sum of the p(i)q(m − i) · xᵐ",
				"module_sum(R.add, "+
					"    R.zero, "+
					"    {i:num | i ≤ m}, "+
					"    λi:num. "+
					"        p(i) * "+
					"        monoid_pow(R.mul, R.one, x, i) * "+
					"        (q(m - i) * monoid_pow(R.mul, R.one, x, m - i))) = "+
					"module_sum(R.add, "+
					"    R.zero, "+
					"    {i:num | i ≤ m}, "+
					"    λi:num. p(i) * q(m - i) * monoid_pow(R.mul, R.one, x, m))",
				By(
					termwise,
					At(
						finite_sum.ModuleSumCongruence,
						a.TermAs[Op[A]]("R.add"),
						a.TermAs[A]("R.zero"),
						below,
						a.TermAs[Fun[Nat, A]](
							"λi:num. p(i) * monoid_pow(R.mul, R.one, x, i) * (q(m - i) * monoid_pow(R.mul, R.one, x, m - i))"),
						a.TermAs[Fun[Nat, A]]("λi:num. p(i) * q(m - i) * monoid_pow(R.mul, R.one, x, m)"))))
			a.Show(
				"and xᵐ comes out of the sum",
				Simp(Fwd(PolynomialMulDef)),
				By(
					summed,
					terms,
					comm_ring.MulIn.Read(R),
					num_segment.FiniteBelow.At(m),
					powers.At(x, m),
					ring.RightDistribSumOn.Read(comm_ring.RingOn.Read(R)).AsFact().At(
						below,
						a.TermAs[A]("monoid_pow(R.mul, R.one, x, m)"),
						a.TermAs[Fun[Nat, A]]("λi:num. p(i) * q(m - i)"))))
		}),
})}

// ConvolutionPowerTwist — twisting a sequence by the powers of a point x of
// the ring twists each of its convolution powers: the k-th power of
// p(i)·xⁱ is, at m, the k-th power of p at m times xᵐ. By induction on k:
// the zeroth powers are the one polynomial, which x⁰ = 1 keeps, and the
// next power is the convolution of two twisted sequences, which
// ConvolutionTwist untwists.
var ConvolutionPowerTwist = convolutionPowerTwistThm{family.Add(registry.ProofEntry{
	Name: "ConvolutionPowerTwist",
	Key:  "prop_df08b70d3603eca",
	Build: comm_ring.CommRingOn.Law(Statement{
		Binders: "∀p:(num → A). ∀x:A. ∀k m:num.",
		Hypotheses: []string{
			"∀i:num. p(i) ∈ R.carrier",
			"x ∈ R.carrier",
		},
		Conclusion: "polynomial_pow(λi:num. p(i) * monoid_pow(R.mul, R.one, x, i), k, m) = " +
			"polynomial_pow(p, k, m) * monoid_pow(R.mul, R.one, x, m)",
	},
		func(
			a *Argument,
			R comm_ring.CommRingFact[on.R],
			p *Arrow[Nat, A],
			x *Member[A, on.R],
			terms Fact,
		) {
			a.Induct("k")
			a.Base(
				"the zeroth powers are the one polynomial",
				func(b *Argument) {
					m := b.FixAs[Nat]("m")
					b.Do(Simp(Fwd(PolynomialPowZero.Read(R))))
					b.Cases(b.TermAs[Bool]("m = 0"))
					b.When(
						"at degree 0 the one polynomial is 1, and x⁰ is 1",
						func(c *Argument, zero Fact) {
							c.Show(
								"1 is 1 · 1",
								ByArith(
									R,
									zero,
									comm_monoid.MonoidPowDef,
									comm_ring.OneIn.Read(R),
									vec_space.BasisVectorDef.At(c.TermAs[A]("R.zero"), c.TermAs[A]("R.one"), c.TermAs[Nat]("0"), m)))
						})
					b.Otherwise(
						"elsewhere it is 0",
						func(c *Argument, nonzero Fact) {
							c.Show(
								"0 is 0 · xᵐ",
								ByArith(
									R,
									nonzero,
									ring.PowIn.Read(comm_ring.RingOn.Read(R)).At(x, m),
									vec_space.BasisVectorDef.At(c.TermAs[A]("R.zero"), c.TermAs[A]("R.one"), c.TermAs[Nat]("0"), m)))
						})
				})
			a.Step(
				"the next power convolves the twisted sequence with the last twisted power",
				func(b *Argument, previous Fact) {
					k := b.TermAs[Nat]("k")
					power := b.TermAs[Fun[Nat, A]]("polynomial_pow(p, k)")
					twisted := b.Have(
						"the last power of the twisted sequence is the twist of the last power",
						"polynomial_pow(λi:num. p(i) * monoid_pow(R.mul, R.one, x, i), k) = "+
							"λi:num. polynomial_pow(p, k, i) * monoid_pow(R.mul, R.one, x, i)",
						By(previous))
					powerIn := b.Have(
						"the last power is a sequence over R",
						"∀i:num. polynomial_pow(p, k, i) ∈ R.carrier",
						By(terms, At(Read(SeriesPowIn, R), p, k)))
					m := b.FixAs[Nat]("m")
					b.Show(
						"the convolution of two twisted sequences is the twisted convolution",
						Simp(Fwd(PolynomialPowSuc.Read(R))),
						twisted.Rw(),
						By(terms, powerIn, ConvolutionTwist.Read(R).At(p, power, x, m)))
				})
		}),
})}
