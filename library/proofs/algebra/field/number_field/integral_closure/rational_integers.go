// rational_integers.go — the algebraic integers among the rationals of a
// field of characteristic zero are the rational integers.

package integral_closure

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/rational_image"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/int_lattice"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/principal_ideal_domain"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/integral_element"
	"github.com/euc-ai/xugo/library/registry"
)

// RationalAlgebraicIntegers — in a field of characteristic zero, an algebraic integer that lies in
// the rationals is a rational integer: the rational integers form a principal ideal domain whose
// field of fractions is the rationals, and such a domain is integrally closed in its field of
// fractions.
var RationalAlgebraicIntegers = rationalAlgebraicIntegersThm{family.Add(registry.ProofEntry{
	Name: "RationalAlgebraicIntegers",
	Key:  "prop_10a10c647e95d468",
	Build: family.Theorem(Statement{
		Binders: "∀L:field_on(A).",
		Hypotheses: []string{
			"characteristic_zero(field_ring(L))",
		},
		Conclusion: "ring_of_integers(field_ring(L)) ∩ rational_image(L) ⊆ integer_image(field_ring(L))",
	}, func(a *Argument, L field.FieldFact[on.L], characteristic Fact) {
		closed := a.Have(
			"ℤ, a principal ideal domain whose field of fractions is ℚ, is integrally closed in ℚ",
			"integrally_closed_in(restrict_ring(field_ring(L), integer_image(field_ring(L))), "+
				"    rational_image(L))",
			By(
				characteristic,
				int_lattice.IntegerRationalImagesStructure.Read(L),
				rational_image.RationalEmbedding.Read(L),
				principal_ideal_domain.PrincipalIdealDomainIntegrallyClosed.Read(L).At(
					a.TermAs[Set[A]]("integer_image(field_ring(L))"),
					a.TermAs[Set[A]]("rational_image(L)"))))
		a.Show(
			"an algebraic integer is integral over ℤ, so lies in ℤ when it is rational",
			BySets(closed, integral_element.IntegrallyClosedDef, RingOfIntegersDef))
	}),
})}
