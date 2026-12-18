// restrict_field.go — a subfield of a field of characteristic zero has the
// field's rationals.

package rational_image

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/characteristic_zero"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring"
	"github.com/euc-ai/xugo/library/proofs/real/rational"
	"github.com/euc-ai/xugo/library/registry"
)

// RationalImageRestrict — a subfield of a field of characteristic zero,
// read with the field's operations, has the field's rationals: both send a
// fraction m/d to m·d⁻¹, computed in the same operations.
var RationalImageRestrict = rationalImageRestrictThm{family.Add(registry.ProofEntry{
	Name: "RationalImageRestrict",
	Key:  "prop_1a8c84f0ef33a781",
	Build: family.Theorem(Statement{
		Binders: "∀M:field_on(A). ∀U:set(A).",
		Hypotheses: []string{
			"characteristic_zero(field_ring(M))",
			"subfield(M, U)",
		},
		Conclusion: "rational_image(restrict_field(M, U)) = rational_image(M)",
	}, func(a *Argument, M field.FieldFact[on.M], U *Expr[Set[A]], characteristic, subfieldU Fact) {
		restricted := a.Conjuncts(
			a.Have(
				"U with the operations of M is a field of characteristic zero",
				"field_on(restrict_field(M, U)) ∧ characteristic_zero(field_ring(restrict_field(M, U)))",
				By(
					subfieldU,
					characteristic,
					field.SubfieldFieldOn.Read(M),
					ring.CharacteristicZeroDef,
					field.FieldRingDef,
					field.RestrictFieldDef)),
			"U is a field",
			"of characteristic zero")
		agree := a.Have(
			"the two fields send each rational to the same element",
			"∀r:real. rational(r) ⇒ rational_map(restrict_field(M, U), r) = rational_map(M, r)",
			Derive(func(b *Argument) {
				b.FixAs[Real]("r")
				isRational := b.Assume()
				m, d, fraction := b.Obtain2(
					"write r as a fraction m/d",
					"∃m:int. ∃d:num. 0 < d ∧ r = real_of_int(m) / real_of_num(d)",
					By(isRational, rational.RationalIntegerFraction))
				b.Show(
					"both send m/d to m·d⁻¹, computed in the same operations",
					By(
						fraction,
						characteristic,
						restricted[1],
						At(RationalMapFraction.Read(M), m, d),
						At(RationalMapFraction.Read(restricted[0]), m, d),
						characteristic_zero.IntegerMapDef,
						field.FieldRingDef,
						field.RestrictFieldDef))
			}))
		a.Show(
			"so the two images of the rationals agree",
			BySets(agree, RationalImageDef))
	}),
})}
