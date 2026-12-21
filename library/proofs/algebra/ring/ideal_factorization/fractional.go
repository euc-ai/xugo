package ideal_factorization

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/algebraic_element"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/abelian_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/submodule"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/fractional_ideal"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ideal_class_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/integral_element"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/invertible_fractional_ideal"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_ideal"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/subring_localization"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_embed"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/registry"
)

// FractionalIdealInvertibleIffBounded — when every nonzero integral ideal
// of S is invertible, the invertible fractional ideals are the bounded
// ones: an invertible ideal holds a nonzero principal ideal and has a
// common denominator, and a denominator scales a bounded ideal to a
// nonzero integral one, from which the nonzero scalar comes back off.
var FractionalIdealInvertibleIffBounded = fractionalIdealInvertibleIffBoundedThm{family.Add(registry.ProofEntry{
	Name: "FractionalIdealInvertibleIffBounded",
	Key:  "prop_9822432d9599ac5a",
	Build: family.Theorem(Statement{
		Binders: "∀L:field_on(A). ∀S I:set(A).",
		Hypotheses: []string{
			"subring(field_ring(L), S)",
			"fraction_field_carrier(field_ring(L), S)",
			"∀H:set(A). " +
				"    ring_ideal(restrict_ring(field_ring(L), S), H) ∧ H ≠ {L.zero} ⇒ " +
				"    invertible_fractional(field_ring(L), S, H)",
		},
		Conclusion: "invertible_fractional(field_ring(L), S, I) ⇔ bounded_fractional(field_ring(L), S, I)",
	}, func(
		a *Argument,
		L field.FieldFact[on.L],
		S, I *Expr[Set[A]],
		subring, fractions, idealsInvertible Fact,
	) {
		fieldRing := a.TermAs[RingOps[A]]("field_ring(L)")
		inField := a.Have(
			"S lies in the field",
			"S ⊆ L.carrier",
			By(comm_ring.SubringSubset.Read(subring)))
		a.Iff()
		a.Forward(
			"an invertible ideal is nonzero and has a common denominator",
			func(b *Argument, invertible Fact) {
				fractional := b.Conjuncts(
					b.Unfolded(invertible, fractional_ideal.InvertibleFractionalDef),
					"I is an S-submodule of L",
					"whose product with its inverse is S")[0]
				c, principal := b.ObtainAs[A](
					"I holds a nonzero principal ideal c · S",
					"∃c:A. c ∈ S ∧ c ≠ L.zero ∧ image(L.mul(c), S) ⊆ I",
					By(
						invertible_fractional_ideal.InvertibleContainsPrincipal.Read(L).At(S, I),
						subring,
						fractions,
						invertible))
				nonzero := b.Have(
					"1 lies in S, so I holds the nonzero c = c * 1",
					"I ≠ {L.zero}",
					BySets(
						principal,
						inField,
						comm_ring.SubringOne.Read(subring),
						comm_monoid.RightIdentityOn.Read(comm_ring.MulMonoidOn.Read(field.RingOn.Read(L))).AsFact().At(c)))
				b.Show(
					"I is a nonzero fractional ideal with a common denominator",
					By(
						fractional,
						nonzero,
						invertible_fractional_ideal.InvertibleCommonDenominator.Read(L).At(S, I),
						subring,
						fractions,
						invertible,
						integral_element.BoundedFractionalDef.At(fieldRing, S, I)))
			})
		a.Backward(
			"clear a denominator to a nonzero integral ideal and undo the scalar",
			func(b *Argument, bounded Fact) {
				parts := b.Conjuncts(
					b.Unfolded(bounded, integral_element.BoundedFractionalDef),
					"I is an S-submodule of L",
					"I is not zero",
					"some nonzero d of S carries I into S")
				fractional, nonzero := parts[0], parts[1]
				d, denominator := b.UnpackAs[A](parts[2])
				dInField := b.Have(
					"the denominator lies in the field",
					"d ∈ L.carrier",
					BySets(denominator, inField))
				iInField := b.Have(
					"I lies in the field",
					"I ⊆ L.carrier",
					By(submodule.SubmoduleSubset.Read(fractional)))
				scaled := b.TermAs[Set[A]]("image(L.mul(d), I)")
				scaledFractional := b.Have(
					"scaling keeps a fractional ideal",
					"submodule(restrict_ring(field_ring(L), S), regular_module(field_ring(L)), image(L.mul(d), I))",
					By(subring, dInField, fractional, fractional_ideal.ScaleSubmodule.Read(L).AsFact().At(S, I, d)))
				ideal := b.Have(
					"the scaled fractional ideal lies in S, so it is an integral ideal",
					"ring_ideal(restrict_ring(field_ring(L), S), image(L.mul(d), I))",
					By(
						subring,
						denominator,
						scaledFractional,
						fractional_ideal.IntegralIdealFractional.Read(L).At(S, scaled)))
				e, eData := b.ObtainAs[A](
					"a submodule other than zero holds a nonzero element",
					"∃e:A. e ∈ I ∧ e ≠ L.zero",
					BySets(nonzero, submodule.SubmoduleZero.Read(fractional)))
				scaledNonzero := b.Have(
					"the field has no zero divisors, so the scaled ideal holds the nonzero d * e",
					"image(L.mul(d), I) ≠ {L.zero}",
					BySets(dInField, iInField, denominator, eData, field.MulEqZeroOn.Read(L).AsFact().At(d, e)))
				invertibleScaled := b.Have(
					"the hypothesis makes this nonzero integral ideal invertible",
					"invertible_fractional(field_ring(L), S, image(L.mul(d), I))",
					By(ideal, scaledNonzero, idealsInvertible.At(scaled)))
				b.Show(
					"nonzero scaling preserves invertibility",
					By(
						subring,
						dInField,
						denominator,
						iInField,
						invertibleScaled,
						fractional_ideal.InvertibleScale.Read(L).AsFact().At(S, I, d)))
			})
	}),
})}

// InvertibleIdealsIntegrallyClosed — a subring of L whose field of fractions
// is L and whose nonzero ideals are all invertible is integrally closed in L.
// For z integral over S, finitely many powers of z span S[z], so one nonzero
// denominator clears S[z] into S: S[z] is a bounded fractional ideal, hence
// invertible, and z, multiplying S[z] into itself, lies in the ring of
// multipliers of an invertible ideal, which is S.
var InvertibleIdealsIntegrallyClosed = invertibleIdealsIntegrallyClosedThm{family.Add(registry.ProofEntry{
	Name: "InvertibleIdealsIntegrallyClosed",
	Key:  "prop_1173d3fb25c11306",
	Build: family.Theorem(Statement{
		Binders: "∀L:field_on(A). ∀S:set(A).",
		Hypotheses: []string{
			"subring(field_ring(L), S)",
			"fraction_field_carrier(field_ring(L), S)",
			"∀I:set(A). ring_ideal(«R», I) ∧ I ≠ {L.zero} ⇒ invertible_fractional(field_ring(L), S, I)",
		},
		Conclusion: "integrally_closed_in(«R», L.carrier)",
		Abbrev: Abbrev{
			// The powers of z below the degree of p: z and its monic polynomial p
			// are bound by the proof, the integral element and its equation.
			{Name: "powers", Text: "{monoid_pow(L.mul, L.one, z, i) | i:num | i < polynomial_degree(p)}"},
		},
	}, func(
		a *Argument,
		L field.FieldFact[on.L],
		S *Expr[Set[A]],
		subring, fractions, idealsInvertible Fact,
	) {
		a.Show(
			"an element of L integral over S lies in S",
			Unfold(integral_element.IntegrallyClosedDef),
			Derive(func(b *Argument) {
				z := b.FixAs[A]("z")
				given := b.Conjuncts(
					b.Assume(),
					"z lies in L",
					"z is integral over S")
				zIn, integral := given[0], given[1]
				zm := b.MemberOf[on.L](z, zIn)
				p, relation := b.UnpackAs[Fun[Nat, A]](b.Unfolded(integral, integral_element.IntegralOverDef), "p")
				adjoined := b.TermAs[Set[A]]("polynomial_image(field_ring(L), S, z)")
				powers := b.TermAs[Set[A]]("«powers»")
				spanned := b.Have(
					"the powers of z below the degree of p span S[z]",
					"polynomial_image(field_ring(L), S, z) ⊆ module_span(«R», regular_module(field_ring(L)), «powers»)",
					BySets(subring, relation, integral_element.IntegralPowerSpan.Read(L).At(S, zm, p)))
				finitePowers := b.Have(
					"there are finitely many such powers",
					"finite(«powers»)",
					Derive(func(c *Argument) {
						segmentImage := c.Have(
							"they are the image of an initial segment of the exponents",
							"«powers» = image(λi:num. monoid_pow(L.mul, L.one, z, i), {i:num | i < polynomial_degree(p)})",
							BySets())
						c.Show(
							"a finite image is finite",
							segmentImage.Rw(),
							By(num_segment.FiniteBelowStrict, finite_set.FiniteImage))
					}))
				powersIn := b.Have(
					"the powers of z lie in L",
					"«powers» ⊆ L.carrier",
					BySets(comm_monoid.PowIn.Read(comm_ring.MulMonoidOn.Read(field.RingOn.Read(L))), zIn))
				cleared := b.Have(
					"one nonzero denominator in S clears all of S[z] into S",
					"∃d:A. d ∈ S ∧ d ≠ L.zero ∧ image(L.mul(d), polynomial_image(field_ring(L), S, z)) ⊆ S",
					By(
						subring,
						fractions,
						finitePowers,
						powersIn,
						spanned,
						fractional_ideal.SubringSubmodule.Read(L).At(S, S),
						set_order.SubsetRefl.At(S),
						integral_element.FiniteSpanCommonDenominator.Read(L).At(S, S, powers, adjoined)))
				adjoinedRing := b.Conjuncts(
					GroupPremises(subring, algebraic_element.PolynomialImageSubring.Read(L).At(S, zm)),
					"S[z] is a subring of L",
					"S lies in S[z]",
					"z lies in S[z]")
				nonzero := b.Have(
					"S[z] holds one, so it is not {zero}",
					"polynomial_image(field_ring(L), S, z) ≠ {L.zero}",
					BySets(comm_ring.SubringOne.Read(adjoinedRing[0]), field.OneNotZeroOn.Read(L)))
				bounded := b.Have(
					"S[z] is a bounded fractional ideal of S",
					"bounded_fractional(field_ring(L), S, polynomial_image(field_ring(L), S, z))",
					By(
						nonzero,
						cleared,
						subring,
						integral_element.BoundedFractionalDef,
						integral_element.PolynomialImageSubmodule.Read(L).At(S, zm)))
				invertible := b.Have(
					"so S[z] is invertible",
					"invertible_fractional(field_ring(L), S, polynomial_image(field_ring(L), S, z))",
					By(
						subring,
						fractions,
						idealsInvertible,
						bounded,
						FractionalIdealInvertibleIffBounded.Read(L).At(S, adjoined)))
				b.Show(
					"z multiplies the invertible S[z] into itself, so z lies in its ring of multipliers, which is S",
					BySets(
						comm_ring.SubringMul.Read(adjoinedRing[0]),
						subring,
						invertible,
						zIn,
						adjoinedRing[2],
						invertible_fractional_ideal.InvertibleSelfColon.Read(L).At(S, adjoined)))
			}))
	}),
})}

// FractionalExponentArithmetic — over a Dedekind subring of L, the
// fractional product of an integer exponent vector is a bounded fractional
// ideal; exponents add under multiplication and change sign under
// inversion, and the product is an integral ideal exactly when every
// exponent is nonnegative. The product at −v is inverse to the product at v,
// so both are invertible, and an invertible ideal is bounded; an integral
// product is the product of its nonnegative factorization, whose exponents
// are v's since the product is injective.
var FractionalExponentArithmetic = fractionalExponentArithmeticThm{family.Add(registry.ProofEntry{
	Name: "FractionalExponentArithmetic",
	Key:  "prop_973d7c5f0c3df7dd",
	Build: family.Theorem(Statement{
		Binders: "∀L:field_on(A). ∀S:set(A). ∀v w:(set(A) → int).",
		Hypotheses: []string{
			"dedekind_subring(L, S)",
			"v ∈ maximal_exponent_vectors(restrict_ring(field_ring(L), S))",
			"w ∈ maximal_exponent_vectors(restrict_ring(field_ring(L), S))",
		},
		Conclusion: "bounded_fractional(field_ring(L), " +
			"    S, " +
			"    fractional_exponent_product(field_ring(L), S, v)) ∧ " +
			"fractional_mul(field_ring(L), " +
			"    S, " +
			"    fractional_exponent_product(field_ring(L), S, v), " +
			"    fractional_exponent_product(field_ring(L), S, w)) = " +
			"fractional_exponent_product(field_ring(L), S, λm:set(A). v(m) + w(m)) ∧ " +
			"fractional_inverse(field_ring(L), S, fractional_exponent_product(field_ring(L), S, v)) = " +
			"fractional_exponent_product(field_ring(L), S, λm:set(A). -v(m)) ∧ " +
			"(ring_ideal(restrict_ring(field_ring(L), S), " +
			"        fractional_exponent_product(field_ring(L), S, v)) ⇔ " +
			"    ∀m:set(A). 0 ≤ v(m))",
	}, func(
		a *Argument,
		L field.FieldFact[on.L],
		S *Expr[Set[A]],
		v, w *Arrow[Set[A], Int],
		given Fact,
	) {
		p := a.Conjuncts(
			given,
			"S is a Dedekind subring of L",
			"v is a maximal exponent vector",
			"w is a maximal exponent vector")
		d := a.Conjuncts(
			a.Unfolded(p[0], DedekindSubringDef),
			"S is a subring of L",
			"L holds the fractions of S",
			"nonzero ideals have finite height",
			"nonzero maximal ideals are invertible")
		opposite := a.TermAs[Fun[Set[A], Int]]("λm:set(A). -v(m)")
		product := a.TermAs[Set[A]]("fractional_exponent_product(field_ring(L), S, v)")
		oppositeProduct := a.TermAs[Set[A]](
			"fractional_exponent_product(field_ring(L), S, λm:set(A). -v(m))")
		sum := a.Have(
			"exponents add under products",
			"fractional_exponent_product(field_ring(L), S, λm:set(A). v(m) + w(m)) = "+
				"fractional_mul(field_ring(L), "+
				"    S, "+
				"    fractional_exponent_product(field_ring(L), S, v), "+
				"    fractional_exponent_product(field_ring(L), S, w))",
			By(d[0], d[3], p[1], p[2], FractionalExponentProductMul.Read(L).At(S, v, w)))
		cancel := a.Have(
			"−v is a maximal exponent vector whose product times the product at v is S",
			"(λm:set(A). -v(m)) ∈ maximal_exponent_vectors(«R») ∧ "+
				"fractional_mul(field_ring(L), "+
				"    S, "+
				"    fractional_exponent_product(field_ring(L), S, v), "+
				"    fractional_exponent_product(field_ring(L), S, λm:set(A). -v(m))) = "+
				"S",
			By(d[0], d[3], p[1], FractionalExponentProductOpposite.Read(L).At(S, v)))
		fractionals := a.Have(
			"the products at v and at −v are fractional ideals",
			"submodule(«R», "+
				"    regular_module(field_ring(L)), "+
				"    fractional_exponent_product(field_ring(L), S, v)) ∧ "+
				"submodule(«R», "+
				"    regular_module(field_ring(L)), "+
				"    fractional_exponent_product(field_ring(L), S, λm:set(A). -v(m)))",
			By(
				d[0],
				d[3],
				p[1],
				cancel,
				FractionalExponentProductSubmodule.Read(L).At(S, v),
				FractionalExponentProductSubmodule.Read(L).At(S, opposite)))
		inverse := a.Have(
			"so the product at v is invertible, with inverse the product at −v",
			"invertible_fractional(field_ring(L), S, fractional_exponent_product(field_ring(L), S, v)) ∧ "+
				"fractional_inverse(field_ring(L), S, fractional_exponent_product(field_ring(L), S, v)) = "+
				"fractional_exponent_product(field_ring(L), S, λm:set(A). -v(m))",
			By(
				d[0],
				cancel,
				fractionals,
				fractional_ideal.FractionalInverseUnique.Read(L).At(S, product, oppositeProduct)))
		idealsInvertible := a.Have(
			"every nonzero ideal of S is invertible",
			"∀H:set(A). ring_ideal(«R», H) ∧ H ≠ {L.zero} ⇒ invertible_fractional(field_ring(L), S, H)",
			Derive(func(b *Argument) {
				H := b.FixAs[Set[A]]("H")
				nonzero := b.Assume()
				b.Show(
					"finite height and invertible maximal ideals make it invertible",
					By(d[0], d[2], d[3], nonzero, NonzeroIdealInvertible.Read(L).At(S, H)))
			}))
		bounded := a.Have(
			"an invertible fractional ideal is bounded",
			"bounded_fractional(field_ring(L), S, fractional_exponent_product(field_ring(L), S, v))",
			By(
				d[0],
				d[1],
				idealsInvertible,
				inverse,
				FractionalIdealInvertibleIffBounded.Read(L).At(S, product)))
		integral := a.Have(
			"the product at v is an ideal of S exactly when v is nonnegative",
			"ring_ideal(«R», fractional_exponent_product(field_ring(L), S, v)) ⇔ ∀m:set(A). 0 ≤ v(m)",
			By(d[0], d[2], d[3], p[1], FractionalExponentProductIntegral.Read(L).At(S, v)))
		a.Show(
			"the product at v is bounded, multiplies by adding exponents, inverts "+
				"by negating them, and is integral exactly at nonnegative exponents",
			By(bounded, sum, inverse, integral))
	}),
})}

// FractionalExponentsUnique — over a subring of L whose nonzero ideals have
// finite height and whose nonzero maximal ideals are invertible, the
// exponents of a bounded fractional ideal form an exponent vector whose
// fractional product is the ideal, and they are the only exponent vector
// with that product. A nonzero d of S carries I into S, so d · I and d · S are nonzero ideals of S,
// the products at k and n; cancelling the invertible d · S from
// (d · S) · I = d · I = (d · S) · (product at k − n) leaves I as the product
// at k − n.
var FractionalExponentsUnique = fractionalExponentsUniqueThm{family.Add(registry.ProofEntry{
	Name: "FractionalExponentsUnique",
	Key:  "prop_ee26fcf98b804598",
	Build: family.Theorem(Statement{
		Binders: "∀L:field_on(A). ∀S I:set(A).",
		Hypotheses: []string{
			"subring(field_ring(L), S)",
			"∀H:set(A). " +
				"    ring_ideal(restrict_ring(field_ring(L), S), H) ∧ H ≠ {L.zero} ⇒ " +
				"    finite_ideal_height(restrict_ring(field_ring(L), S), H)",
			"∀m:set(A). " +
				"    maximal_ideal(restrict_ring(field_ring(L), S), m) ∧ m ≠ {L.zero} ⇒ " +
				"    invertible_fractional(field_ring(L), S, m)",
			"bounded_fractional(field_ring(L), S, I)",
		},
		Conclusion: "fractional_exponents(field_ring(L), S, I) ∈ " +
			"maximal_exponent_vectors(restrict_ring(field_ring(L), S)) ∧ " +
			"fractional_exponent_product(field_ring(L), S, fractional_exponents(field_ring(L), S, I)) = I ∧ " +
			"(∀v:(set(A) → int). " +
			"    v ∈ maximal_exponent_vectors(restrict_ring(field_ring(L), S)) ∧ " +
			"    fractional_exponent_product(field_ring(L), S, v) = I ⇒ " +
			"    v = fractional_exponents(field_ring(L), S, I))",
	}, func(a *Argument, L field.FieldFact[on.L], S, I *Expr[Set[A]], given Fact) {
		p := a.Conjuncts(
			given,
			"S is a subring of L",
			"nonzero ideals have finite height",
			"nonzero maximal ideals are invertible",
			"I is a bounded fractional ideal")
		parts := a.Conjuncts(
			a.Unfolded(p[3], integral_element.BoundedFractionalDef),
			"I is a fractional ideal of S",
			"I is not zero",
			"some nonzero d of S carries I into S")
		fractional, nonzero := parts[0], parts[1]
		d, denominator := a.UnpackAs[A](parts[2])
		inField := a.Have(
			"S lies in the field",
			"S ⊆ L.carrier",
			By(comm_ring.SubringSubset.Read(p[0])))
		dInField := a.Have(
			"the denominator lies in the field",
			"d ∈ L.carrier",
			BySets(denominator, inField))
		iInField := a.Have(
			"I lies in the field",
			"I ⊆ L.carrier",
			By(submodule.SubmoduleSubset.Read(fractional)))
		scaled := a.TermAs[Set[A]]("image(L.mul(d), I)")
		principal := a.TermAs[Set[A]]("image(L.mul(d), S)")
		scaledIdeal := a.Have(
			"d · I is a fractional ideal inside S, so an ideal of S",
			"ring_ideal(«R», image(L.mul(d), I))",
			By(
				p[0],
				denominator,
				dInField,
				fractional,
				fractional_ideal.ScaleSubmodule.Read(L).AsFact().At(S, I, d),
				fractional_ideal.IntegralIdealFractional.Read(L).At(S, scaled)))
		e, eData := a.ObtainAs[A](
			"I holds a nonzero element e",
			"∃e:A. e ∈ I ∧ e ≠ L.zero",
			BySets(nonzero, submodule.SubmoduleZero.Read(fractional)))
		scaledNonzero := a.Have(
			"the field has no zero divisors, so d · I holds the nonzero d * e",
			"image(L.mul(d), I) ≠ {L.zero}",
			BySets(dInField, iInField, denominator, eData, field.MulEqZeroOn.Read(L).AsFact().At(d, e)))
		unit := a.Have(
			"S is a fractional ideal of itself",
			"submodule(«R», regular_module(field_ring(L)), S)",
			By(p[0], fractional_ideal.SubringSubmodule.Read(L).At(S, S), set_order.SubsetRefl.At(S)))
		principalInS := a.Have(
			"d · S lies in S",
			"image(L.mul(d), S) ⊆ S",
			BySets(denominator, comm_ring.SubringMul.Read(p[0])))
		principalIdeal := a.Have(
			"d · S is a fractional ideal inside S, so an ideal of S",
			"ring_ideal(«R», image(L.mul(d), S))",
			By(
				p[0],
				dInField,
				unit,
				principalInS,
				fractional_ideal.ScaleSubmodule.Read(L).AsFact().At(S, S, d),
				fractional_ideal.IntegralIdealFractional.Read(L).At(S, principal)))
		principalNonzero := a.Have(
			"1 lies in S, so d · S holds the nonzero d = d * 1",
			"image(L.mul(d), S) ≠ {L.zero}",
			BySets(
				denominator,
				inField,
				comm_ring.SubringOne.Read(p[0]),
				comm_monoid.RightIdentityOn.Read(comm_ring.MulMonoidOn.Read(field.RingOn.Read(L))).AsFact().At(d)))
		k, kData := a.ObtainAs[Fun[Set[A], Int]](
			"d · I is the product at a maximal exponent vector k",
			"∃k:(set(A) → int). "+
				"    k ∈ maximal_exponent_vectors(«R») ∧ "+
				"    (∀m:set(A). 0 ≤ k(m)) ∧ "+
				"    fractional_exponent_product(field_ring(L), S, k) = image(L.mul(d), I)",
			By(p[0], p[1], p[2], scaledIdeal, scaledNonzero, IntegralIdealExponents.Read(L).At(S, scaled)),
			Named("k"))
		n, nData := a.ObtainAs[Fun[Set[A], Int]](
			"d · S is the product at a maximal exponent vector n",
			"∃n:(set(A) → int). "+
				"    n ∈ maximal_exponent_vectors(«R») ∧ "+
				"    (∀m:set(A). 0 ≤ n(m)) ∧ "+
				"    fractional_exponent_product(field_ring(L), S, n) = image(L.mul(d), S)",
			By(
				p[0],
				p[1],
				p[2],
				principalIdeal,
				principalNonzero,
				IntegralIdealExponents.Read(L).At(S, principal)),
			Named("n"))
		principalInvertible := a.Have(
			"d · S is a nonzero ideal, so invertible",
			"invertible_fractional(field_ring(L), S, image(L.mul(d), S))",
			By(
				p[0],
				p[1],
				p[2],
				principalIdeal,
				principalNonzero,
				NonzeroIdealInvertible.Read(L).At(S, principal)))
		scaledProduct := a.Have(
			"(d · S) · I = d · (S · I) = d · I",
			"fractional_mul(field_ring(L), S, image(L.mul(d), S), I) = image(L.mul(d), I)",
			By(
				p[0],
				dInField,
				inField,
				iInField,
				fractional,
				fractional_ideal.FractionalMulScale.Read(L).AsFact().At(S, S, I, d),
				fractional_ideal.FractionalMulOne.Read(L).At(S, I)))
		oppositeN := a.TermAs[Fun[Set[A], Int]]("λm:set(A). -n(m)")
		difference := a.TermAs[Fun[Set[A], Int]]("λm:set(A). k(m) + -n(m)")
		quotient := a.TermAs[Set[A]](
			"fractional_exponent_product(field_ring(L), S, λm:set(A). k(m) + -n(m))")
		oppositeAdmissible := a.Have(
			"−n is a maximal exponent vector",
			"(λm:set(A). -n(m)) ∈ maximal_exponent_vectors(«R»)",
			By(p[0], p[2], nData, FractionalExponentProductOpposite.Read(L).At(S, n)))
		differenceAdmissible := a.Have(
			"so is k − n",
			"(λm:set(A). k(m) + -n(m)) ∈ maximal_exponent_vectors(«R»)",
			By(p[0], p[2], kData, oppositeAdmissible, FractionalExponentProductMul.Read(L).At(S, k, oppositeN)))
		restore := a.Have(
			"n + (k − n) = k",
			"(λm:set(A). n(m) + (k(m) + -n(m))) = k",
			Funext(),
			a.ForEach(func(m *Expr[Set[A]]) Action { return ByArith() }))
		sumLaw := a.Have(
			"the product at n + (k − n) is the product at n times the product at k − n",
			"fractional_exponent_product(field_ring(L), S, λm:set(A). n(m) + (k(m) + -n(m))) = "+
				"fractional_mul(field_ring(L), "+
				"    S, "+
				"    fractional_exponent_product(field_ring(L), S, n), "+
				"    fractional_exponent_product(field_ring(L), S, λm:set(A). k(m) + -n(m)))",
			By(
				p[0],
				p[2],
				nData,
				differenceAdmissible,
				FractionalExponentProductMul.Read(L).At(S, n, difference)))
		timesQuotient := a.Have(
			"d · S times the product at k − n is d · I",
			"fractional_mul(field_ring(L), "+
				"    S, "+
				"    image(L.mul(d), S), "+
				"    fractional_exponent_product(field_ring(L), S, λm:set(A). k(m) + -n(m))) = "+
				"image(L.mul(d), I)",
			By(sumLaw, restore, kData, nData))
		quotientFractional := a.Have(
			"the product at k − n is a fractional ideal",
			"submodule(«R», "+
				"    regular_module(field_ring(L)), "+
				"    fractional_exponent_product(field_ring(L), S, λm:set(A). k(m) + -n(m)))",
			By(p[0], p[2], differenceAdmissible, FractionalExponentProductSubmodule.Read(L).At(S, difference)))
		cancelled := a.Have(
			"cancelling the invertible d · S, the product at k − n is I",
			"fractional_exponent_product(field_ring(L), S, λm:set(A). k(m) + -n(m)) = I",
			By(
				p[0],
				principalInvertible,
				quotientFractional,
				fractional,
				timesQuotient,
				scaledProduct,
				InvertibleMulCancel.Read(L).At(S, principal, quotient, I)))
		realized := a.Have(
			"I is the product at a maximal exponent vector",
			"∃v:(set(A) → int). "+
				"    v ∈ maximal_exponent_vectors(«R») ∧ fractional_exponent_product(field_ring(L), S, v) = I",
			Witness(difference),
			By(differenceAdmissible, cancelled))
		a.Show(
			"so its exponents are that vector, and the only one",
			By(p[0], p[2], realized, FractionalExponentsRead.Read(L).At(S, I)))
	}),
})}

// IntegralProductExponents — over a Dedekind subring of L, a finite product of nonzero maximal ideals
// has the exponents it was built with: read as integers they form a maximal
// exponent vector whose fractional product is the ideal product, and the
// exponents of a bounded fractional ideal are the only such vector.
var IntegralProductExponents = integralProductExponentsThm{family.Add(registry.ProofEntry{
	Name: "IntegralProductExponents",
	Key:  "prop_51ff6d7d8eb2ae92",
	Build: family.Theorem(Statement{
		Binders: "∀L:field_on(A). ∀S:set(A). ∀v:(set(A) → num).",
		Hypotheses: []string{
			"dedekind_subring(L, S)",
			"finite(fun_support(0, v))",
			"∀m:set(A). v(m) ≠ 0 ⇒ maximal_ideal(«R», m) ∧ m ≠ {L.zero}",
		},
		Conclusion: "fractional_exponents(field_ring(L), S, ideal_exponent_product(«R», v)) = " +
			"(λm:set(A). int_of_num(v(m)))",
	}, func(
		a *Argument,
		L field.FieldFact[on.L],
		S *Expr[Set[A]],
		dedekind Fact,
		v *Arrow[Set[A], Nat],
		hv Fact,
	) {
		p := a.Conjuncts(
			a.Unfolded(dedekind, DedekindSubringDef),
			"S is a subring of L",
			"L holds the fractions of S",
			"nonzero ideals have finite height",
			"nonzero maximal ideals are invertible")
		q := a.Conjuncts(
			hv,
			"v has finite support",
			"v is supported on nonzero maximal ideals")
		w := a.TermAs[Fun[Set[A], Int]]("λm:set(A). int_of_num(v(m))")
		product := a.TermAs[Set[A]]("ideal_exponent_product(«R», v)")
		support := a.Have(
			"v and its integer reading vanish at the same ideals",
			"fun_support(int_of_num(0), λm:set(A). int_of_num(v(m))) = fun_support(0, v)",
			BySets(int_embed.OfNumEq))
		finiteSupport := a.Have(
			"so the integer reading has finite support",
			"finite(fun_support(int_of_num(0), λm:set(A). int_of_num(v(m))))",
			By(Normalized, q[0], support))
		supported := a.Have(
			"and the integer reading is supported where v is",
			"∀m:set(A). int_of_num(v(m)) ≠ int_of_num(0) ⇒ maximal_ideal(«R», m) ∧ m ≠ {L.zero}",
			By(Normalized, q[1], int_embed.OfNumEq))
		vector := a.Have(
			"so v read as integers is a maximal exponent vector",
			"(λm:set(A). int_of_num(v(m))) ∈ maximal_exponent_vectors(«R»)",
			Simp(Fwd(MaximalExponentVectorsDef)),
			By(finiteSupport, supported))
		fractional := a.Have(
			"the ideal product is the fractional product of the integer vector",
			"ideal_exponent_product(«R», v) = "+
				"fractional_exponent_product(field_ring(L), S, λm:set(A). int_of_num(v(m)))",
			By(
				p[0],
				q[0],
				q[1],
				IdealExponentProductAsFractional.Read(L).At(S, v),
				ring_ideal.MaximalIdealIdeal))
		bounded := a.Have(
			"so it is a bounded fractional ideal",
			"bounded_fractional(field_ring(L), S, ideal_exponent_product(«R», v))",
			By(dedekind, vector, fractional, FractionalExponentArithmetic.Read(L).At(S, w, w)))
		unique := a.Have(
			"its exponents are the only maximal exponent vector with that product",
			Statement{
				Binders: "∀u:(set(A) → int).",
				Hypotheses: []string{
					"u ∈ maximal_exponent_vectors(«R»)",
					"fractional_exponent_product(field_ring(L), S, u) = ideal_exponent_product(«R», v)",
				},
				Conclusion: "u = fractional_exponents(field_ring(L), S, ideal_exponent_product(«R», v))",
			},
			By(p[0], p[1], p[2], p[3], bounded, FractionalExponentsUnique.Read(L).At(S, product)))
		a.Show(
			"the integer reading of v is that vector",
			By(unique.At(w), fractional, vector))
	}),
})}

// FractionalIdealsFreeAbelian — over a Dedekind subring of L, taking
// exponents is an isomorphism from the group of invertible fractional ideals
// onto the group of integer exponent vectors on the nonzero maximal ideals
// under addition: the invertible fractional ideals form the free abelian group
// on the nonzero maximal ideals. An invertible ideal is bounded, so it is the
// product at its exponents; an exponent vector multiplies out to an invertible
// ideal whose exponents it is. So the exponents determine the ideal and reach
// every vector, and the product and inverse laws of the exponent products make
// them add under products and change sign under inversion.
var FractionalIdealsFreeAbelian = fractionalIdealsFreeAbelianThm{family.Add(registry.ProofEntry{
	Name: "FractionalIdealsFreeAbelian",
	Key:  "prop_3048a25d9d355535",
	Build: family.Theorem(Statement{
		Binders:    "∀L:field_on(A). ∀S:set(A).",
		Hypotheses: []string{"dedekind_subring(L, S)"},
		Conclusion: "group_isomorphism(«IdealGroup», " +
			"    «VectorGroup», " +
			"    fractional_exponents(field_ring(L), S))",
		Abbrev: Abbrev{
			{
				Name: "IdealGroup",
				Text: "mk_group(fractional_mul(field_ring(L), S), " +
					"    S, " +
					"    fractional_inverse(field_ring(L), S), " +
					"    invertible_ideals(field_ring(L), S))",
			},
			{
				Name: "VectorGroup",
				Text: "mk_group(λv:(set(A) → int). λw:(set(A) → int). λm:set(A). v(m) + w(m), " +
					"    λm:set(A). int_of_num(0), " +
					"    λv:(set(A) → int). λm:set(A). -v(m), " +
					"    maximal_exponent_vectors(«R»))",
			},
		},
	}, func(a *Argument, L field.FieldFact[on.L], S *Expr[Set[A]], dedekind Fact) {
		d := a.Conjuncts(
			a.Unfolded(dedekind, DedekindSubringDef),
			"S is a subring of L",
			"L holds the fractions of S",
			"nonzero ideals have finite height",
			"nonzero maximal ideals are invertible")
		idealsInvertible := a.Have(
			"every nonzero ideal of S is invertible",
			"∀H:set(A). ring_ideal(«R», H) ∧ H ≠ {L.zero} ⇒ invertible_fractional(field_ring(L), S, H)",
			By(d[0], d[2], d[3], NonzeroIdealInvertible.Read(L)))
		realized := a.Have(
			"an invertible ideal is the product at its exponents, an exponent vector",
			Statement{
				Binders:    "∀I:set(A).",
				Hypotheses: []string{"I ∈ invertible_ideals(field_ring(L), S)"},
				Conclusion: "fractional_exponents(field_ring(L), S, I) ∈ maximal_exponent_vectors(«R») ∧ " +
					"fractional_exponent_product(field_ring(L), S, fractional_exponents(field_ring(L), S, I)) = I",
			},
			Derive(func(b *Argument) {
				I := b.FixAs[Set[A]]("I")
				member := b.Assume()
				invertible := b.Have(
					"I is an invertible fractional ideal",
					"invertible_fractional(field_ring(L), S, I)",
					BySets(member, ideal_class_group.InvertibleIdealsDef))
				b.Show(
					"an invertible ideal is bounded, and a bounded ideal is the product at its exponents",
					By(
						d[0],
						d[1],
						d[2],
						d[3],
						idealsInvertible,
						invertible,
						FractionalIdealInvertibleIffBounded.Read(L).At(S, I),
						FractionalExponentsUnique.Read(L).At(S, I)))
			}))
		readBack := a.Have(
			"an exponent vector multiplies out to an invertible ideal whose exponents it is",
			Statement{
				Binders:    "∀v:(set(A) → int).",
				Hypotheses: []string{"v ∈ maximal_exponent_vectors(«R»)"},
				Conclusion: "fractional_exponent_product(field_ring(L), S, v) ∈ " +
					"invertible_ideals(field_ring(L), S) ∧ " +
					"fractional_exponents(field_ring(L), S, fractional_exponent_product(field_ring(L), S, v)) = v",
			},
			Derive(func(b *Argument) {
				v := b.FixAs[Fun[Set[A], Int]]("v")
				vector := b.Assume()
				product := b.TermAs[Set[A]]("fractional_exponent_product(field_ring(L), S, v)")
				bounded := b.Have(
					"the product at v is bounded",
					"bounded_fractional(field_ring(L), S, fractional_exponent_product(field_ring(L), S, v))",
					By(dedekind, vector, FractionalExponentArithmetic.Read(L).At(S, v, v)))
				invertible := b.Have(
					"so it is invertible",
					"invertible_fractional(field_ring(L), S, fractional_exponent_product(field_ring(L), S, v))",
					By(
						d[0],
						d[1],
						idealsInvertible,
						bounded,
						FractionalIdealInvertibleIffBounded.Read(L).At(S, product)))
				member := b.Have(
					"and lies in the group of invertible ideals",
					"fractional_exponent_product(field_ring(L), S, v) ∈ invertible_ideals(field_ring(L), S)",
					BySets(invertible, ideal_class_group.InvertibleIdealsDef))
				b.Show(
					"v is the only exponent vector with that product, so it is the product's exponents",
					By(d[0], d[2], d[3], vector, bounded, member, FractionalExponentsUnique.Read(L).At(S, product)))
			}))
		injective := a.Have(
			"an invertible ideal is the product at its exponents, so its exponents determine it",
			"injective_on(invertible_ideals(field_ring(L), S), fractional_exponents(field_ring(L), S))",
			Unfold(functions.InjectiveOnDef),
			Derive(func(b *Argument) {
				x, y := b.FixAs[Set[A]]("x"), b.FixAs[Set[A]]("y")
				same := b.Assume()
				b.Show(
					"x and y are the products at the same exponents",
					By(same, realized.At(x), realized.At(y)))
			}))
		onto := a.Have(
			"every exponent vector is the exponents of the invertible ideal it multiplies out to",
			"image(fractional_exponents(field_ring(L), S), invertible_ideals(field_ring(L), S)) = "+
				"maximal_exponent_vectors(«R»)",
			BySets(realized, readBack))
		additive := a.Have(
			"exponents add under products",
			Statement{
				Binders: "∀I J:set(A).",
				Hypotheses: []string{
					"I ∈ invertible_ideals(field_ring(L), S)",
					"J ∈ invertible_ideals(field_ring(L), S)",
				},
				Conclusion: "fractional_exponents(field_ring(L), S, fractional_mul(field_ring(L), S, I, J)) = " +
					"(λm:set(A). " +
					"    fractional_exponents(field_ring(L), S, I, m) + fractional_exponents(field_ring(L), S, J, m))",
			},
			Derive(func(b *Argument) {
				I, J := b.FixAs[Set[A]]("I"), b.FixAs[Set[A]]("J")
				members := b.Assume()
				v := b.TermAs[Fun[Set[A], Int]]("fractional_exponents(field_ring(L), S, I)")
				w := b.TermAs[Fun[Set[A], Int]]("fractional_exponents(field_ring(L), S, J)")
				sum := b.TermAs[Fun[Set[A], Int]](
					"λm:set(A). " +
						"    fractional_exponents(field_ring(L), S, I, m) + fractional_exponents(field_ring(L), S, J, m)")
				b.Show(
					"I times J is the product at the sum of their exponents, which reads back as that sum",
					By(
						members,
						d[0],
						d[3],
						realized.At(I),
						realized.At(J),
						FractionalExponentProductMul.Read(L).At(S, v, w),
						readBack.At(sum)))
			}))
		zero := a.TermAs[Fun[Set[A], Int]]("λm:set(A). int_of_num(0)")
		unit := a.Have(
			"S is the product at the zero vector, so its exponents are zero",
			"fractional_exponents(field_ring(L), S, S) = (λm:set(A). int_of_num(0))",
			By(d[0], d[3], FractionalExponentProductZero.Read(L).At(S), readBack.At(zero)))
		negated := a.Have(
			"exponents change sign under inversion",
			Statement{
				Binders:    "∀I:set(A).",
				Hypotheses: []string{"I ∈ invertible_ideals(field_ring(L), S)"},
				Conclusion: "fractional_exponents(field_ring(L), S, fractional_inverse(field_ring(L), S, I)) = " +
					"(λm:set(A). -fractional_exponents(field_ring(L), S, I, m))",
			},
			Derive(func(b *Argument) {
				I := b.FixAs[Set[A]]("I")
				member := b.Assume()
				v := b.TermAs[Fun[Set[A], Int]]("fractional_exponents(field_ring(L), S, I)")
				opposite := b.TermAs[Fun[Set[A], Int]]("λm:set(A). -fractional_exponents(field_ring(L), S, I, m)")
				inverse := b.Have(
					"the negated exponents form a vector whose product is the inverse of I",
					"(λm:set(A). -fractional_exponents(field_ring(L), S, I, m)) ∈ maximal_exponent_vectors(«R») ∧ "+
						"fractional_inverse(field_ring(L), S, I) = "+
						"fractional_exponent_product(field_ring(L), "+
						"    S, "+
						"    λm:set(A). -fractional_exponents(field_ring(L), S, I, m))",
					By(
						member,
						dedekind,
						d[0],
						d[3],
						realized.At(I),
						FractionalExponentArithmetic.Read(L).At(S, v, v),
						FractionalExponentProductOpposite.Read(L).At(S, v)))
				b.Show(
					"which reads back as the negated exponents",
					By(inverse, readBack.At(opposite)))
			}))
		ideals := abelian_group.GroupOn.Read(a.Have(
			"the invertible ideals form an abelian group",
			"abelian_group_on(«IdealGroup»)",
			By(d[0], ideal_class_group.InvertibleIdealsAbelianGroup.Read(L).At(S))))
		vectorGroup := a.TermAs[group.GroupOps[Fun[Set[A], Int]]]("«VectorGroup»")
		exponents := a.TermAs[Fun[Set[A], Fun[Set[A], Int]]]("fractional_exponents(field_ring(L), S)")
		a.Show(
			"the exponent vectors are the image group, and "+
				"taking exponents is a one-to-one homomorphism onto it",
			Unfold(group_homomorphism.GroupIsomorphismDef),
			By(
				ideals,
				group_homomorphism.ImageGroupOn.Read(ideals).At(vectorGroup, exponents),
				group_homomorphism.GroupHomomorphism,
				additive,
				negated,
				realized,
				unit,
				onto,
				injective))
	}),
})}

// InvertibleIdealsIntegrallyClosedInFractions — a subring S of a field L all
// of whose nonzero ideals are invertible is integrally closed in its field of
// fractions inside L, the fractions of S with nonzero denominators. That field
// K is a field of its own with S's ideals still invertible in it
// (fractional_ideal.InvertibleFieldRestriction), and S has K for its field of
// fractions, where InvertibleIdealsIntegrallyClosed applies.
var InvertibleIdealsIntegrallyClosedInFractions = invertibleIdealsIntegrallyClosedInFractionsThm{family.Add(registry.ProofEntry{
	Name: "InvertibleIdealsIntegrallyClosedInFractions",
	Key:  "prop_3e06ac428cc34c30",
	Build: family.Theorem(Statement{
		Binders: "∀L:field_on(A). ∀S:set(A).",
		Hypotheses: []string{
			"subring(field_ring(L), S)",
			"∀I:set(A). ring_ideal(«R», I) ∧ I ≠ {L.zero} ⇒ invertible_fractional(field_ring(L), S, I)",
		},
		Conclusion: "integrally_closed_in(«R», subring_localization(field_ring(L), S, {L.zero}))",
		Abbrev: Abbrev{
			// L restricted to the field S generates inside it.
			{Name: "LK", Text: "restrict_field(L, field_adjoin(L, S, ∅))"},
		},
	}, func(a *Argument, L field.FieldFact[on.L], S *Expr[Set[A]], subring, invertible Fact) {
		lops := a.TermAs[FieldOps[A]]("L")
		fieldRing := a.TermAs[RingOps[A]]("field_ring(L)")
		K := a.TermAs[Set[A]]("field_adjoin(L, S, ∅)")
		generated := a.Conjuncts(
			GroupPremises(subring, integral_element.SubringFractionField.Read(L).At(S)),
			"the field S generates is a subfield of L",
			"it holds S",
			"it is the field of fractions of S")
		subfieldK, sInK, fractions := generated[0], generated[1], generated[2]
		fieldK := a.Have(
			"L restricted to the generated field is a field, with S a subring of it",
			"field_on(«LK») ∧ subring(field_ring(«LK»), S)",
			By(
				Normalized,
				L,
				subfieldK,
				subring,
				sInK,
				field.SubfieldFieldOn.At(lops, K),
				comm_ring.SubringRestrict.At(fieldRing, S, K),
				field.RestrictFieldRing.At(lops, K)))
		restricted := a.Conjuncts(
			fieldK,
			"the restriction is a field",
			"S is a subring of it")
		sameRing := a.Have(
			"S has the same ring structure in the restriction",
			"restrict_ring(field_ring(«LK»), S) = «R»",
			By(
				Normalized,
				field.RestrictFieldRing.At(lops, K),
				module_record.RestrictRingTwice.At(fieldRing, K, S)))
		idealsInK := a.Have(
			"the nonzero ideals of S stay invertible in the generated field",
			Statement{
				Binders:    "∀I:set(A).",
				Hypotheses: []string{"ring_ideal(restrict_ring(field_ring(«LK»), S), I)", "I ≠ {L.zero}"},
				Conclusion: "invertible_fractional(field_ring(«LK»), S, I)",
			},
			Derive(func(b *Argument) {
				I := b.FixAs[Set[A]]("I")
				given := b.Conjuncts(
					b.Simplified(b.Assume(), Fwd(sameRing)),
					"I is an ideal of S",
					"I is not zero")
				inS := b.Have(
					"I lies in S, and so in the generated field",
					"I ⊆ field_adjoin(L, S, ∅)",
					BySets(given[0], sInK, ring_ideal.IdealSubset))
				b.Show(
					"I is invertible in L, and restricts",
					By(
						subfieldK,
						subring,
						sInK,
						inS,
						given[0],
						given[1],
						invertible.At(I),
						At(Read(fractional_ideal.InvertibleFieldRestriction, L), K, S, I)))
			}))
		fractionsK := a.Simplified(fractions, Fwd(field.RestrictFieldRing))
		closed := a.Have(
			"S is integrally closed in its field of fractions, the generated field",
			"integrally_closed_in(restrict_ring(field_ring(«LK»), S), «LK».carrier)",
			By(
				restricted[1],
				fractionsK,
				idealsInK,
				InvertibleIdealsIntegrallyClosed.Read(restricted[0]).At(S)))
		a.Show(
			"the generated field is the fractions of S at zero",
			By(closed, sameRing, subring, At(Read(subring_localization.SubringLocalizationAtZero, L), S)))
	}),
})}

// PrincipalFractionalBounded — inside the field of fractions of a subring S, the
// principal fractional ideal x · S of a nonzero x is bounded: x = c / d with c
// and d in S, so the denominator d carries x · S onto c · S, inside S.
var PrincipalFractionalBounded = principalFractionalBoundedThm{family.Add(registry.ProofEntry{
	Name: "PrincipalFractionalBounded",
	Key:  "prop_10e4ec0b247f3faa",
	Build: family.Theorem(Statement{
		Binders: "∀L:field_on(A). ∀S:set(A). ∀x:A.",
		Hypotheses: []string{
			"subring(field_ring(L), S)",
			"fraction_field_carrier(field_ring(L), S)",
			"x ∈ L.carrier",
			"x ≠ L.zero",
		},
		Conclusion: "bounded_fractional(field_ring(L), S, image(L.mul(x), S))",
	}, func(a *Argument, L field.FieldFact[on.L], S *Expr[Set[A]], x *Expr[A], given Fact) {
		p := a.Conjuncts(
			given,
			"S is a subring of L",
			"L holds the fractions of S",
			"x lies in L",
			"x is not zero")
		fieldRing := a.TermAs[RingOps[A]]("field_ring(L)")
		principal := a.TermAs[Set[A]]("image(L.mul(x), S)")
		inField := a.Have(
			"S lies in the field",
			"S ⊆ L.carrier",
			By(comm_ring.SubringSubset.Read(p[0])))
		_, d, fraction := a.Obtain2As[A, A](
			"x · d = c for c and d in S with d ≠ 0",
			"∃c d:A. c ∈ S ∧ d ∈ S ∧ d ≠ L.zero ∧ x * d = c",
			By(p[1], p[2], field.FractionFieldCarrierDef.At(fieldRing, S)),
			Named("c", "d"))
		dInField := a.Have(
			"the denominator lies in the field",
			"d ∈ L.carrier",
			BySets(fraction, inField))
		unit := a.Have(
			"S is a fractional ideal of itself",
			"submodule(«R», regular_module(field_ring(L)), S)",
			By(p[0], fractional_ideal.SubringSubmodule.Read(L).At(S, S), set_order.SubsetRefl.At(S)))
		fractional := a.Have(
			"so is x · S",
			"submodule(«R», regular_module(field_ring(L)), image(L.mul(x), S))",
			By(p[0], p[2], unit, fractional_ideal.ScaleSubmodule.Read(L).AsFact().At(S, S, x)))
		nonzero := a.Have(
			"1 lies in S, so x · S holds the nonzero x = x * 1",
			"image(L.mul(x), S) ≠ {L.zero}",
			BySets(
				p[2],
				p[3],
				comm_ring.SubringOne.Read(p[0]),
				comm_monoid.RightIdentityOn.Read(comm_ring.MulMonoidOn.Read(field.RingOn.Read(L))).AsFact().At(x)))
		rescaled := a.Have(
			"d · (x · S) = (d * x) · S",
			"image(L.mul(d), image(L.mul(x), S)) = image(L.mul(d * x), S)",
			By(p[2], dInField, inField, fractional_ideal.ScaleScale.Read(L).AsFact().At(S, x, d)))
		numerator := a.Have(
			"d * x = c",
			"d * x = c",
			ByArith(field.RingOn.Read(L), fraction, p[2], dInField))
		cleared := a.Have(
			"so d carries x · S onto c · S, inside S",
			"image(L.mul(d), image(L.mul(x), S)) ⊆ S",
			BySets(rescaled, numerator, fraction, comm_ring.SubringMul.Read(p[0])))
		a.Show(
			"x · S is a nonzero fractional ideal with the denominator d",
			By(
				fractional,
				nonzero,
				fraction,
				cleared,
				integral_element.BoundedFractionalDef.At(fieldRing, S, principal)))
	}),
})}
