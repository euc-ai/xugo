// power_transport.go — the rational map carries finite sums of rationals to
// finite sums in the field, and convolution powers of a rational sequence to
// those of its image.

package rational_image

import (
	"github.com/euc-ai/xugo/ext"
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/real/rational"
	"github.com/euc-ai/xugo/library/proofs/real/real_ring"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/registry"
)

// RationalSumTransport — in a field of characteristic zero a finite sum of
// rationals is rational, and the rational map carries it to the sum of the
// images. The sums are rational as finite sums of rationals; the transport
// is an induction on the length: one more term on each side, the rational
// map being additive on rationals.
var RationalSumTransport = rationalSumTransportThm{family.Add(registry.ProofEntry{
	Name: "RationalSumTransport",
	Key:  "prop_31945620b635e08e",
	Build: family.Theorem(Statement{
		Binders: "∀L:field_on(A). ∀f:(num → real). ∀m:num.",
		Hypotheses: []string{
			"characteristic_zero(field_ring(L))",
			"∀i:num. rational(f(i))",
		},
		Conclusion: "rational(«sum»(m)) ∧ " +
			"rational_map(L, «sum»(m)) = " +
			"module_sum(L.add, L.zero, {i:num | i ≤ m}, λi:num. rational_map(L, f(i)))",
		Abbrev: Abbrev{
			{Name: "sum", Text: "λk:num. module_sum(real_add, &0, {i:num | i ≤ k}, f)"},
		},
	}, func(a *Argument, L field.FieldFact[on.L], f *Arrow[Nat, Real], charZero, rationals Fact) {
		fieldSums := comm_ring.AddMonoidOn.Read(field.RingOn.Read(L))
		realSums := comm_ring.AddMonoidOn.Read(real_ring.CommRingOn)
		images := a.TermAs[Fun[Nat, A]]("λi:num. rational_map(L, f(i))")
		imagesIn := a.Have(
			"every image lies in L",
			"∀i:num. rational_map(L, f(i)) ∈ L.carrier",
			a.ForEach(func(i *Expr[Nat]) Action {
				return By(L, charZero, rationals.At(i), At(Read(RationalMapIn, L), f.Apply(i)))
			}))
		sumsRational := a.Have(
			"every partial sum is a finite sum of rationals, so rational",
			"∀k:num. rational(«sum»(k))",
			Derive(func(b *Argument) {
				k := b.FixAs[Nat]("k")
				below := b.TermAs[Set[Nat]]("{i:num | i ≤ k}")
				b.Show(
					"Σ of rationals over the finite set {i | i ≤ k}",
					By(
						rationals,
						num_segment.FiniteBelow.At(k),
						real_sum.RealModuleSum.At(f, below),
						rational.RationalSum.At(below, f)))
			}))
		additive := rationalEmbeddingParts(a, L, charZero)[3]
		transport := a.Have(
			"the rational map carries each partial sum to the sum of the images",
			"∀k:num. "+
				"    rational_map(L, «sum»(k)) = "+
				"    module_sum(L.add, L.zero, {i:num | i ≤ k}, λi:num. rational_map(L, f(i)))",
			Derive(func(b *Argument) {
				k := ext.As[Nat](b.Binder("k"))
				b.Induct(k)
				b.Base(
					"the sums up to 0 are the terms at 0",
					Simp(Fwd(num_segment.BelowClauses)),
					BySets(
						L,
						imagesIn,
						At(finite_sum.ModuleSumSingle.Read(realSums), b.TermAs[Set[Nat]]("{0}"), b.TermAs[Nat]("0"), f),
						At(
							finite_sum.ModuleSumSingle.Read(fieldSums), b.TermAs[Set[Nat]]("{0}"), b.TermAs[Nat]("0"), images)))
				b.Step(
					"one more term on each side, and the rational map is additive on rationals",
					func(c *Argument, ih Fact) {
						below := c.TermAs[Set[Nat]]("{i:num | i ≤ k}")
						next := c.TermAs[Nat]("suc(k)")
						fresh := c.Have(
							"k + 1 is not at most k",
							"¬(suc(k) ≤ k)",
							ByArith())
						realStep := c.Have(
							"the real sum up to k + 1 adds the term f(k + 1)",
							"«sum»(suc(k)) = f(suc(k)) + «sum»(k)",
							Simp(Fwd(num_segment.BelowClauses)),
							BySets(
								fresh,
								num_segment.FiniteBelow.At(k),
								At(finite_sum.ModuleSumInsert.Read(realSums), below, next, f)))
						fieldStep := c.Have(
							"and so does the sum of the images",
							"module_sum(L.add, L.zero, {i:num | i ≤ suc(k)}, λi:num. rational_map(L, f(i))) = "+
								"L.add(rational_map(L, f(suc(k))), "+
								"    module_sum(L.add, L.zero, {i:num | i ≤ k}, λi:num. rational_map(L, f(i))))",
							Simp(Fwd(num_segment.BelowClauses)),
							By(
								L,
								imagesIn,
								fresh,
								num_segment.FiniteBelow.At(k),
								At(finite_sum.ModuleSumInsert.Read(fieldSums), below, next, images)))
						c.Show(
							"the rational map carries the sum of two rationals to the sum of their images",
							By(
								realStep,
								fieldStep,
								ih,
								rationals.At(next),
								sumsRational.At(k),
								additive.At(f.Apply(next), c.TermAs[Real]("«sum»(k)"))))
					})
			}))
		m := a.FixAs[Nat]("m")
		a.Show(
			"both parts, at m",
			By(sumsRational.At(m), transport.At(m)))
	}),
})}

// rationalEmbeddingParts reads RationalEmbedding at a field L of
// characteristic zero, one fact per conjunct of its statement.
func rationalEmbeddingParts(a *Argument, L field.FieldFact[on.L], charZero Fact) []Fact {
	return a.Conjuncts(
		GroupPremises(charZero, RationalEmbedding.Read(L)),
		"the rational image is a subfield",
		"the rational map is one-to-one on rationals",
		"it extends the integer map",
		"it is additive and multiplicative on rationals",
		"rational_value inverts it",
		"and it inverts rational_value")
}

// RationalPowerTransport — in a field of characteristic zero, let c be a
// sequence of rationals and x a point of the field. The k-th convolution power
// of the sequence c(i)·xⁱ has, at degree m, the image of the k-th convolution
// power of c at m times xᵐ, and that real coefficient is rational. The
// rationals are a ring and the rational map a ring homomorphism from it into
// the field, so the power of c is rational and the map carries it to the
// power of the images of c; twisting the images by the powers of x twists
// that power by xᵐ.
var RationalPowerTransport = rationalPowerTransportThm{family.Add(registry.ProofEntry{
	Name: "RationalPowerTransport",
	Key:  "prop_a9870542e3c73592",
	Build: family.Theorem(Statement{
		Binders: "∀L:field_on(A). ∀c:(num → real). ∀x:A. ∀k m:num.",
		Hypotheses: []string{
			"characteristic_zero(field_ring(L))",
			"∀i:num. rational(c(i))",
			"x ∈ L.carrier",
		},
		Conclusion: "rational(«real»(k, m)) ∧ " +
			"«image»(k, m) = L.mul(rational_map(L, «real»(k, m)), monoid_pow(L.mul, L.one, x, m))",
		Abbrev: Abbrev{
			{Name: "real", Text: "λk:num. λm:num. polynomial_pow(real_add, &0, real_mul, &1, c, k, m)"},
			{Name: "image", Text: "λk:num. λm:num. " +
				"    polynomial_pow(L.add, " +
				"        L.zero, " +
				"        L.mul, " +
				"        L.one, " +
				"        λi:num. L.mul(rational_map(L, c(i)), monoid_pow(L.mul, L.one, x, i)), " +
				"        k, " +
				"        m)"},
		},
	}, func(
		a *Argument,
		L field.FieldFact[on.L],
		c *Arrow[Nat, Real],
		x *Member[A, on.L],
		charZero, rationals Fact,
	) {
		rationalRing := a.TermAs[comm_ring.RingOps[Real]](
			"restrict_ring(real_ring, {r:real | rational(r)})")
		fieldRing := a.TermAs[comm_ring.RingOps[A]]("field_ring(L)")
		images := a.TermAs[Fun[Nat, A]]("λi:num. rational_map(L, c(i))")
		k, m := a.FixAs[Nat]("k"), a.FixAs[Nat]("m")
		transported := a.Have(
			"the rational map, a ring homomorphism from the rationals into "+
				"L, carries the k-th power of c to the k-th power of the images",
			"(λn:num. rational_map(L, «real»(k, n))) = "+
				"polynomial_pow(L.add, L.zero, L.mul, L.one, λi:num. rational_map(L, c(i)), k)",
			BySets(
				charZero,
				rationals,
				RationalMapRingHomomorphism.Read(L),
				rational.RationalRingOn,
				field.RingOn.Read(L),
				polynomial.ConvolutionPowerRingMap.At(
					rationalRing, fieldRing, a.TermAs[Fun[Real, A]]("rational_map(L)"), c, k)))
		a.Show(
			"the power of c is rational, and twisting the images by the powers of x twists their power by xᵐ",
			BySets(
				charZero,
				rationals,
				transported,
				rational.RationalRingOn,
				polynomial.SeriesPowIn.At(rationalRing, c, k, m),
				polynomial.ConvolutionPowerTwist.Read(field.RingOn.Read(L)).At(images, x, k, m),
				Read(RationalMapIn, L)))
	}),
})}
