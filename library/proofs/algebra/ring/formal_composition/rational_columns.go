// rational_columns.go — the coefficients of exp(X) − 1 and log(1 + X) are
// rational, and the powers and the columns of a Lagrange composition of
// rational series read in a field of characteristic zero through the
// rational map.

package formal_composition

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/rational_image"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/formal_series"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/real/rational"
	"github.com/euc-ai/xugo/library/proofs/real/real_int"
	"github.com/euc-ai/xugo/library/proofs/real/real_pow"
	"github.com/euc-ai/xugo/library/proofs/real/real_ring"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// SeriesTailsRational — the coefficients 1/i! of exp(X) − 1 and
// (−1)ⁱ⁺¹/i of log(1 + X) are rational: quotients of a sign or 1 by a
// natural number, and 0 at i = 0.
var SeriesTailsRational = seriesTailsRationalThm{family.Add(registry.ProofEntry{
	Name: "SeriesTailsRational",
	Key:  "prop_4c6f1376bf0c9b33",
	Build: family.Theorem("∀i:num. rational(series_exp_tail(i)) ∧ rational(series_log_tail(i))",
		func(a *Argument, i *Expr[Nat]) {
			sign := a.TermAs[Real]("(-&1) ^ suc(i)")
			expRational := a.Have(
				"1/i! is a quotient of naturals",
				"rational(series_exp_tail(i))",
				By(
					SeriesExpTailDef.At(i),
					rational.OfNumRational,
					rational.RationalDiv.At(a.TermAs[Real]("&1"), a.TermAs[Real]("&factorial(i)"))))
			unit := a.Have(
				"the sign (−1)ⁱ⁺¹ has absolute value 1",
				"|(-&1) ^ suc(i)| = &1",
				ByArith(
					real_pow.AbsPow.At(a.TermAs[Real]("-&1"), a.TermAs[Nat]("suc(i)")),
					real_pow.OnePow.At(a.TermAs[Nat]("suc(i)"))))
			signRational := a.Have(
				"so it is an integer, and rational",
				"rational((-&1) ^ suc(i))",
				By(unit, rational.IntegerRational.At(sign), real_int.IntegerDef.At(sign)))
			a.Show(
				"and (−1)ⁱ⁺¹/i is a sign over a natural",
				By(
					expRational,
					signRational,
					SeriesLogTailDef.At(i),
					rational.OfNumRational,
					rational.RationalDiv.At(sign, a.TermAs[Real]("&i"))))
		}),
})}

// RationalPowerLowTerms — in a field of characteristic zero, when the
// rational sequence g has no constant term, the k-th convolution power of
// the sequence g(i)·xⁱ vanishes below degree k: its coefficient of degree m
// is the image of the real one times xᵐ, and that vanishes for m < k.
var RationalPowerLowTerms = rationalPowerLowTermsThm{family.Add(registry.ProofEntry{
	Name: "RationalPowerLowTerms",
	Key:  "prop_877094373e8c5cd2",
	Build: family.Theorem(Statement{
		Binders: "∀L:field_on(A). ∀g:(num → real). ∀x:A. ∀k m:num.",
		Hypotheses: []string{
			"characteristic_zero(field_ring(L))",
			"∀i:num. rational(g(i))",
			"g(0) = &0",
			"x ∈ L.carrier",
			"m < k",
		},
		Conclusion: "«image»(k, m) = L.zero",
		Abbrev: Abbrev{
			{Name: "image", Text: "λk:num. λm:num. " +
				"    polynomial_pow(L.add, " +
				"        L.zero, " +
				"        L.mul, " +
				"        L.one, " +
				"        λi:num. L.mul(rational_map(L, g(i)), monoid_pow(L.mul, L.one, x, i)), " +
				"        k, " +
				"        m)"},
		},
	}, func(
		a *Argument,
		L field.FieldFact[on.L],
		g *Arrow[Nat, Real],
		x *Expr[A],
		k, m *Expr[Nat],
		charZero, rationals, noConstant, xIn, low Fact,
	) {
		fieldRing := field.RingOn.Read(L)
		realLow := a.Have(
			"the real coefficient vanishes below degree k",
			"polynomial_pow(real_add, &0, real_mul, &1, g, k, m) = &0",
			By(
				noConstant,
				low,
				set_basic.InUniv,
				formal_series.PowerLowTermsVanish.Read(real_ring.CommRingOn).At(g, k, m)))
		a.Show(
			"it is the image of the real coefficient, which vanishes below degree k",
			ByArith(
				L,
				charZero,
				rationals,
				realLow,
				rational_image.RationalPowerTransport.Read(L).At(g, a.MemberOf[on.L](x, xIn), k, m),
				rational_image.RationalMapZeroOne.Read(L),
				ring.PowIn.Read(comm_ring.RingOn.Read(fieldRing)).AsFact().At(x, m)))
	}),
})}

// RationalLagrangeColumn — in a field of characteristic zero, for rational
// sequences f and g with g(0) = 0, the sum over k ≤ m of the image of f(k)
// times the k-th convolution power of g(i)·xⁱ at degree m is the image of
// the Lagrange term of f and g at m, times xᵐ. Each summand is the image of
// f(k) times the real power at m, times xᵐ; the images add up to the image
// of the real sum, which is the Lagrange term.
var RationalLagrangeColumn = rationalLagrangeColumnThm{family.Add(registry.ProofEntry{
	Name: "RationalLagrangeColumn",
	Key:  "prop_f59494b32482ea04",
	Build: family.Theorem(Statement{
		Binders: "∀L:field_on(A). ∀f g:(num → real). ∀x:A. ∀m:num.",
		Hypotheses: []string{
			"characteristic_zero(field_ring(L))",
			"∀i:num. rational(f(i))",
			"∀i:num. rational(g(i))",
			"g(0) = &0",
			"x ∈ L.carrier",
		},
		Conclusion: "module_sum(L.add, " +
			"    L.zero, " +
			"    {k:num | k ≤ m}, " +
			"    λk:num. L.mul(rational_map(L, f(k)), «image»(k, m))) = " +
			"L.mul(rational_map(L, formal_lagrange_term(f, g, m)), monoid_pow(L.mul, L.one, x, m))",
		Abbrev: Abbrev{
			{Name: "image", Text: "λk:num. λm:num. " +
				"    polynomial_pow(L.add, " +
				"        L.zero, " +
				"        L.mul, " +
				"        L.one, " +
				"        λi:num. L.mul(rational_map(L, g(i)), monoid_pow(L.mul, L.one, x, i)), " +
				"        k, " +
				"        m)"},
			{Name: "real", Text: "λk:num. λm:num. polynomial_pow(real_add, &0, real_mul, &1, g, k, m)"},
		},
	}, func(
		arg *Argument,
		L field.FieldFact[on.L],
		f, g *Arrow[Nat, Real],
		x *Expr[A],
		m *Expr[Nat],
		charZero, fRational, gRational, noConstant, xIn Fact,
	) {
		fieldRing := field.RingOn.Read(L)
		xm := arg.MemberOf[on.L](x, xIn)
		power := ring.PowIn.Read(comm_ring.RingOn.Read(fieldRing)).AsFact().At(x, m)
		below := arg.TermAs[Set[Nat]]("{k:num | k ≤ m}")
		products := arg.TermAs[Fun[Nat, Real]]("λk:num. f(k) * «real»(k, m)")
		lagrange := arg.Have(
			"the Lagrange term is the coefficient of degree m of Σ f(k)·gᵏ",
			"formal_lagrange_term(f, g, m) = "+
				"module_sum(real_add, &0, {k:num | k ≤ m}, λk:num. f(k) * «real»(k, m))",
			By(
				noConstant,
				LagrangeTermPowers.At(f, g, m),
				real_sum.RealModuleSum.At(products, below),
				num_segment.FiniteBelow.At(m)))
		termwise := arg.Have(
			"f(k) times the k-th power's image is the image of f(k) times the real power, times xᵐ",
			"∀k:num. "+
				"    L.mul(rational_map(L, f(k)), «image»(k, m)) = "+
				"    L.mul(rational_map(L, f(k) * «real»(k, m)), monoid_pow(L.mul, L.one, x, m))",
			Derive(func(b *Argument) {
				k := b.FixAs[Nat]("k")
				real := b.TermAs[Real]("«real»(k, m)")
				transport := b.Conjuncts(
					GroupPremises(charZero, gRational, rational_image.RationalPowerTransport.Read(L).At(g, xm, k, m)),
					"the real power is rational",
					"and its image times xᵐ is the power's coefficient")
				product := b.Have(
					"the rational map is multiplicative on rationals",
					"rational_map(L, f(k) * «real»(k, m)) = "+
						"L.mul(rational_map(L, f(k)), rational_map(L, «real»(k, m)))",
					By(charZero, transport[0], fRational.At(k), rational_image.RationalEmbedding.Read(L)))
				b.Show(
					"regrouping the product",
					transport[1].Rw(),
					product.Rw(),
					ByArith(
						L,
						charZero,
						transport[0],
						fRational.At(k),
						xIn,
						rational_image.RationalMapIn.Read(L).At(f.Apply(k)),
						rational_image.RationalMapIn.Read(L).At(real),
						power))
			}))
		rationals := arg.Have(
			"each f(k) times the real power is rational",
			"∀k:num. rational(f(k) * «real»(k, m))",
			Derive(func(b *Argument) {
				k := b.FixAs[Nat]("k")
				b.Show(
					"a product of rationals",
					By(
						charZero,
						gRational,
						fRational.At(k),
						rational_image.RationalPowerTransport.Read(L).At(g, xm, k, m),
						rational.RationalMul.At(f.Apply(k), b.TermAs[Real]("«real»(k, m)"))))
			}))
		images := arg.Have(
			"and its image lies in L",
			"∀k:num. rational_map(L, f(k) * «real»(k, m)) ∈ L.carrier",
			Derive(func(b *Argument) {
				k := b.FixAs[Nat]("k")
				b.Show(
					"the image of a rational",
					By(
						charZero,
						rationals.At(k),
						rational_image.RationalMapIn.Read(L).At(b.TermAs[Real]("f(k) * «real»(k, m)"))))
			}))
		arg.Show(
			"so the column is the image of the real sum, times xᵐ",
			lagrange.Rw(),
			Simp(Fwd(termwise)),
			By(
				charZero,
				xIn,
				rationals,
				images,
				rational_image.RationalSumTransport.Read(L).At(products, m),
				ring.RightDistribSumOn.Read(comm_ring.RingOn.Read(fieldRing)).AsFact().At(
					below,
					arg.TermAs[A]("monoid_pow(L.mul, L.one, x, m)"),
					arg.TermAs[Fun[Nat, A]]("λk:num. rational_map(L, f(k) * «real»(k, m))")),
				num_segment.FiniteBelow.At(m),
				power))
	}),
})}
