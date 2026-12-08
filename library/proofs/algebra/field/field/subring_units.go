// subring_units.go — the units of the ring a subset of a field carries under
// the field's operations: its nonzero members whose inverse it holds.

package field

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_ideal"
	"github.com/euc-ai/xugo/library/registry"
)

// SubringUnitIffInverse — a nonzero member x of a field F is a unit of the
// ring a subset S of F carries exactly when x and its inverse both lie in S:
// a partner y of x in S has x·y = 1, which makes y the inverse of x, and the
// inverse is a partner where S holds it. At S = F.carrier this is
// UnitIffNonzeroOn.
var SubringUnitIffInverse = subringUnitIffInverseThm{family.Add(registry.ProofEntry{
	Name: "SubringUnitIffInverse",
	Key:  "prop_58c2a5db71a59131",
	Build: FieldOn.Law(Statement{
		Binders: "∀S:set(A). ∀x:A.",
		Hypotheses: []string{
			"S ⊆ F.carrier",
			"x ≠ F.zero",
		},
		Conclusion: "ring_unit(restrict_ring(field_ring(F), S), x) ⇔ x ∈ S ∧ F.inv(x) ∈ S",
	},
		func(a *Argument, field FieldFact[on.F], S *Expr[Set[A]], x *Expr[A], inside, nonzero Fact) {
			a.Iff()
			a.Forward(
				"the partner of x in S is its inverse",
				func(b *Argument, isUnit Fact) {
					parts := b.Conjuncts(
						b.Unfolded(isUnit, ring_ideal.RingUnitDef),
						"x lies in S",
						"x has a partner in S")
					y, partner := b.UnpackAs[A](parts[1], "y")
					inField := b.Have(
						"x and y lie in F",
						"x ∈ F.carrier ∧ y ∈ F.carrier",
						BySets(inside, parts[0], partner))
					b.Show(
						"x⁻¹ is the partner y, which lies in S",
						By(Normalized, parts[0], partner, inField, InvRightUniqueOn.Read(field).AsFact().At(x, y)))
				})
			a.Backward(
				"x⁻¹ is a partner of x in S",
				func(b *Argument, both Fact) {
					inField := b.Have(
						"x lies in F",
						"x ∈ F.carrier",
						BySets(inside, both))
					partner := b.Have(
						"x⁻¹ lies in S, and x times x⁻¹ is one",
						"∃y:A. y ∈ S ∧ x * y = F.one",
						Witness(b.TermAs[A]("F.inv(x)")),
						By(both, inField, nonzero, MulRightInverseOn.Read(field).AsFact().At(x)))
					b.Show(
						"so x is a unit of the ring on S",
						By(
							both,
							partner,
							ring_ideal.RingUnitDef.At(b.TermAs[RingOps[A]]("restrict_ring(field_ring(F), S)"), x)))
				})
		}),
})}
