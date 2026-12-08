// separable_generator.go — a separable element over the fraction field of a
// subring gives a standard étale extension of the subring with one
// denominator inverted, whose fractions are the field the element generates.

package etale_algebra

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/algebraic_element"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/galois_correspondence"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/integral_element"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/separable_polynomial"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_away"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_ideal"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/subring_localization"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/registry"
)

// SeparableGeneratorStandardEtale — Let R be a subring of a field whose
// fractions form the subfield K, and θ separable over K with minimal
// polynomial p. Some nonzero d of R clears the denominators of p, and then
// R_d[θ] with p′(θ) inverted is a standard étale extension of R_d whose
// fractions form K(θ). The coefficients of p lie in R_d, so θ is a root of
// a monic polynomial over R_d; p′(θ) is not zero, θ being a simple root of
// the separable p, and it is a unit once inverted. The fractions of the
// extension lie in K(θ), a subfield holding it, and they hold θ and K, whose
// members are fractions of R, so they are K(θ).
var SeparableGeneratorStandardEtale = separableGeneratorStandardEtaleThm{family.Add(registry.ProofEntry{
	Name: "SeparableGeneratorStandardEtale",
	Key:  "prop_3ade4a75419ef628",
	Build: family.Theorem(Statement{
		Binders: "∀F:field_on(A). ∀K R:set(A). ∀θ:A.",
		Hypotheses: []string{
			"subfield(F, K)",
			"subring(field_ring(F), R)",
			"fraction_field_carrier(restrict_ring(field_ring(F), K), R)",
			"θ ∈ F.carrier",
			"separable_over(F, K, θ)",
		},
		Conclusion: "∃d:A. " +
			"    d ∈ R ∧ " +
			"    d ≠ F.zero ∧ " +
			"    standard_etale_extension(F, «away»(d), «extension»(d)) ∧ " +
			"    field_adjoin(F, «extension»(d), ∅) = field_adjoin(F, K, {θ})",
		Abbrev: Abbrev{
			{Name: "away", Text: "λd:A. ring_away(field_ring(F), R, d)"},
			{Name: "extension", Text: "λd:A. " +
				"    ring_away(field_ring(F), " +
				"        polynomial_image(field_ring(F), «away»(d), θ), " +
				"        polynomial_eval(polynomial_derivative(minimal_polynomial(F, K, θ)), θ))"},
		},
	}, func(
		a *Argument,
		F field.FieldFact[on.F],
		K, R *Expr[Set[A]],
		θ *Expr[A],
		subfield, subring, fractions, θIn, separable Fact,
	) {
		θm := a.MemberOf[on.F](θ, θIn)
		fieldOps := a.TermAs[FieldOps[A]]("F")
		fieldRing := a.TermAs[RingOps[A]]("field_ring(F)")
		zero := a.TermAs[A]("F.zero")
		ring := field.RingOn.Read(F)
		p, minimalDef := a.LetAs[Fun[Nat, A]]("p", "minimal_polynomial(F, K, θ)")
		minimal := a.Have(
			"p is a monic polynomial over K with root θ, separable over K",
			"polynomial_over(K, p) ∧ "+
				"polynomial_monic(p) ∧ "+
				"polynomial_eval(p, θ) = F.zero ∧ "+
				"polynomial_separable(restrict_ring(field_ring(F), K), p)",
			By(
				minimalDef,
				θIn,
				subfield,
				separable,
				galois_correspondence.SeparableOverDef.At(fieldOps, K, θ),
				algebraic_element.MinimalPolynomialSpec.Read(F).At(K, θm)))
		d, clearing := a.ObtainAs[A](
			"a nonzero d of R clears the denominators of p",
			"∃d:A. d ∈ R ∧ d ≠ F.zero ∧ (∀i:num. d * p(i) ∈ R)",
			By(
				fractions,
				subfield,
				subring,
				minimal,
				integral_element.PolynomialCommonDenominator.Read(F).At(K, R, p)))
		cleared := a.Conjuncts(
			clearing,
			"d lies in R",
			"d is nonzero",
			"d clears every coefficient of p")
		a.Take(d)
		C, awayDef := a.LetAs[Set[A]]("C", "ring_away(field_ring(F), R, d)")
		D, adjoinedDef := a.LetAs[Set[A]]("D", "polynomial_image(field_ring(F), C, θ)")
		b, derivativeDef := a.LetAs[A]("b", "polynomial_eval(polynomial_derivative(p), θ)")
		B, extensionDef := a.LetAs[Set[A]]("B", "ring_away(field_ring(F), D, b)")
		Kθ := a.TermAs[Set[A]]("field_adjoin(F, K, {θ})")
		fractionsOfB := a.TermAs[Set[A]]("field_adjoin(F, B, ∅)")

		// R_d: a subring between R and K, holding the coefficients of p.
		inK := a.Have(
			"R lies in K, whose fractions it gives",
			"R ⊆ K",
			By(
				fractions,
				field.FractionFieldCarrierDef.At(a.TermAs[RingOps[A]]("restrict_ring(field_ring(F), K)"), R)))
		away := a.Have(
			"C = R_d is a subring of the field between R and K",
			"subring(field_ring(F), C) ∧ R ⊆ C ∧ C ⊆ K",
			By(
				Normalized,
				awayDef,
				cleared[1],
				cleared[0],
				subfield,
				subring,
				inK,
				ring_away.RingAwayInSubfield.Read(F).At(R, K, d)))
		dm := a.MemberOf[on.F](d, a.Have(
			"d lies in the field",
			"d ∈ F.carrier",
			BySets(cleared[0], subring, comm_ring.SubringSubset.At(fieldRing, R))))
		inField := a.Have(
			"the coefficients of p lie in K, inside the field",
			"∀i:num. p(i) ∈ F.carrier",
			BySets(
				subfield,
				minimal,
				field.SubfieldSubset.At(fieldOps, K),
				polynomial.PolynomialOverDef.At(zero, K, p)))
		coefficients := a.Have(
			"d times a coefficient of p lies in R, so the coefficient lies in C",
			"∀i:num. p(i) ∈ C",
			Derive(func(c *Argument) {
				i := c.FixAs[Nat]("i")
				c.Show(
					"the first power of d carries p(i) into R",
					By(
						awayDef,
						comm_monoid.PowOneOn.Read(comm_ring.MulMonoidOn.Read(ring)).At(dm),
						inField.At(i),
						cleared[2].At(i),
						ring_away.RingAwayMember.At(fieldRing, R, d, c.TermAs[A]("p(i)"))))
			}))
		overC := a.Have(
			"so p is a polynomial over C",
			"polynomial_over(C, p)",
			By(
				coefficients,
				minimal,
				polynomial.PolynomialOverDef.At(zero, K, p),
				polynomial.PolynomialOverDef.At(zero, C, p)))

		// D = C[θ] holds b = p′(θ), which is not zero: θ is a simple root of p.
		adjoined := a.Have(
			"D = C[θ] is a subring holding C and θ",
			"subring(field_ring(F), D) ∧ C ⊆ D ∧ θ ∈ D",
			By(Normalized, adjoinedDef, away, θIn, algebraic_element.PolynomialImageSubring.Read(F).At(C, θm)))
		derivativeIn := a.Have(
			"p′ has coefficients in C, so its value b at θ lies in D",
			"b ∈ D",
			BySets(
				derivativeDef,
				adjoinedDef,
				away,
				overC,
				polynomial.DerivativeOver.Read(ring).At(C, p),
				algebraic_element.PolynomialImageDef.At(fieldRing, C, θ)))
		simpleRoot := a.Have(
			"θ is a simple root of the separable p, so p′(θ) is not zero",
			"b ≠ F.zero",
			By(
				Normalized,
				field.OneNotZeroOn.Read(F),
				derivativeDef,
				minimal,
				θIn,
				subfield,
				field.SubfieldSubset.At(fieldOps, K),
				polynomial.PolynomialOverMono.At(zero, K, a.TermAs[Set[A]]("F.carrier"), p),
				separable_polynomial.SeparableMono.At(fieldRing, K, p),
				separable_polynomial.SeparableRootSimple.Read(ring).At(p, θm)))
		bm := a.MemberOf[on.F](b, a.Have(
			"b lies in the field",
			"b ∈ F.carrier",
			BySets(adjoined, derivativeIn, comm_ring.SubringSubset.At(fieldRing, D))))
		inverse := a.Have(
			"b is a nonzero member of the field, so it has an inverse there",
			"b * F.inv(b) = F.one ∧ F.inv(b) ∈ F.carrier",
			By(simpleRoot, field.MulRightInverseOn.Read(F).At(bm), field.InvIn.Read(F).At(bm)))

		// B = D_b: a standard étale extension of C.
		extension := a.Have(
			"B = D_b is a subring holding D and the inverse of b",
			"subring(field_ring(F), B) ∧ D ⊆ B ∧ F.inv(b) ∈ B",
			By(
				ring,
				extensionDef,
				adjoined,
				derivativeIn,
				bm,
				inverse,
				ring_away.RingAwaySubring.At(fieldRing, D, b)))
		unit := a.Have(
			"b is a unit of B",
			"ring_unit(restrict_ring(field_ring(F), B), b)",
			BySets(
				extension,
				derivativeIn,
				inverse,
				ring_ideal.RingUnitDef.At(a.TermAs[RingOps[A]]("restrict_ring(field_ring(F), B)"), b)))
		standard := a.Have(
			"B is C[θ] with p′(θ) inverted, a unit there, θ a root of the monic p over C",
			"standard_etale_extension(F, C, B)",
			Simp(Fwd(StandardEtaleExtensionDef)),
			SplitConj(
				Case(
					"the base C is a subring of the field",
					By(away)),
				Case(
					"θ, p and b present B over C",
					Witness(θ),
					Witness(p),
					Witness(b),
					By(
						Normalized,
						θIn,
						overC,
						minimal,
						derivativeIn,
						simpleRoot,
						extensionDef,
						adjoinedDef,
						derivativeDef,
						unit)),
			))

		// The fractions of B are K(θ).
		simple := a.Have(
			"K(θ) is a subfield holding K and θ",
			"subfield(F, field_adjoin(F, K, {θ})) ∧ K ⊆ field_adjoin(F, K, {θ}) ∧ θ ∈ field_adjoin(F, K, {θ})",
			By(subfield, algebraic_element.AdjoinElementSubfield.Read(F).At(K, θm)))
		adjoinedInSimple := a.Have(
			"C ⊆ K and θ lie in K(θ), so D = C[θ] does",
			"D ⊆ field_adjoin(F, K, {θ})",
			BySets(
				adjoinedDef,
				simple,
				away,
				field.SubfieldCommRing.Read(F).At(Kθ),
				algebraic_element.PolynomialImageLeast.Read(F).At(C, Kθ, θ)))
		inverseInSimple := a.Have(
			"b lies in D ⊆ K(θ), a subfield, and so does its inverse",
			"F.inv(b) ∈ field_adjoin(F, K, {θ})",
			BySets(adjoinedInSimple, simple, derivativeIn, field.SubfieldInv.At(fieldOps, Kθ, b)))
		extensionInSimple := a.Have(
			"so B = D_b lies in K(θ)",
			"B ⊆ field_adjoin(F, K, {θ})",
			By(
				Normalized,
				extensionDef,
				adjoinedInSimple,
				simple,
				inverseInSimple,
				simpleRoot,
				field.SubfieldSubring.Read(F).At(Kθ),
				ring_away.RingAwayLeast.Read(F).At(D, Kθ, bm)))
		inB := a.Have(
			"R lies in B, and K in the field",
			"R ⊆ B ∧ K ⊆ F.carrier",
			BySets(subfield, extension, away, adjoined, field.SubfieldSubset.At(fieldOps, K)))
		fractionsOfK := a.Have(
			"every member of K is a fraction of R",
			"∀z:A. z ∈ K ⇒ ∃u v:A. u ∈ R ∧ v ∈ R ∧ v ≠ F.zero ∧ z * v = u",
			By(
				fractions,
				field.FractionFieldCarrierDef.At(a.TermAs[RingOps[A]]("restrict_ring(field_ring(F), K)"), R)))
		pointwise := a.Have(
			"a fraction of R is a fraction of B",
			"∀z:A. z ∈ K ⇒ z ∈ subring_localization(field_ring(F), B, {F.zero})",
			Derive(func(c *Argument) {
				z := c.FixAs[A]("z")
				zIn := c.Assume()
				_, _, fraction := c.Unpack2As[A, A](GroupPremises(zIn, fractionsOfK.At(z)), "u", "v")
				c.Show(
					"z = u/v with u and v in R ⊆ B",
					BySets(
						fraction,
						inB,
						zIn,
						subring_localization.SubringLocalizationDef.At(fieldRing, B, a.TermAs[Set[A]]("{F.zero}"))))
			}))
		baseInFractions := a.Have(
			"so K lies in the fractions of B",
			"K ⊆ field_adjoin(F, B, ∅)",
			BySets(pointwise, extension, subring_localization.SubringLocalizationAtZero.Read(F).At(B)))
		down := a.Have(
			"K(θ) is a subfield holding B, so it holds its fractions",
			"field_adjoin(F, B, ∅) ⊆ field_adjoin(F, K, {θ})",
			BySets(
				simple,
				extensionInSimple,
				algebraic_element.AdjoinLeast.Read(F).At(B, a.TermAs[Set[A]]("∅"), Kθ)))
		up := a.Have(
			"the fractions of B form a subfield holding K and θ, so they hold K(θ)",
			"field_adjoin(F, K, {θ}) ⊆ field_adjoin(F, B, ∅)",
			BySets(
				baseInFractions,
				extension,
				adjoined,
				integral_element.SubringFractionField.Read(F).At(B),
				algebraic_element.AdjoinLeast.Read(F).At(K, a.TermAs[Set[A]]("{θ}"), fractionsOfB)))
		a.Show(
			"d is a nonzero member of R, B is standard étale over C, and its fractions are K(θ)",
			By(cleared[0], cleared[1], standard, down, up, set_order.SubsetAntisym.At(fractionsOfB, Kθ)))
	}),
})}
