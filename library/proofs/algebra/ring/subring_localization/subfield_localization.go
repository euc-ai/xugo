// subfield_localization.go — the localization of a subring at a prime, taken
// inside a subfield that holds the subring, is the localization taken in the
// whole field, and it lies in the subfield.

package subring_localization

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/registry"
)

// SubfieldLocalization — Inside a subfield holding a subring, the localization of the subring at a prime is the same whether its fractions are taken in the subfield or in the whole field, and it lies in the subfield: a fraction a/b of the subring is a times the inverse of b, which the subfield holds.
var SubfieldLocalization = subfieldLocalizationThm{family.Add(registry.ProofEntry{
	Name: "SubfieldLocalization",
	Key:  "prop_1264d97a0bc4d561",
	Build: family.Theorem(Statement{
		Binders: "∀L:field_on(A). ∀K S m:set(A).",
		Hypotheses: []string{
			"subfield(L, K)",
			"subring(field_ring(L), S)",
			"prime_ideal(restrict_ring(field_ring(L), S), m)",
			"S ⊆ K",
		},
		Conclusion: "subring_localization(restrict_ring(field_ring(L), K), S, m) = " +
			"subring_localization(field_ring(L), S, m) ∧ " +
			"subring_localization(field_ring(L), S, m) ⊆ K",
	},
		func(
			a *Argument,
			L field.FieldFact[on.L],
			K, S, m *Expr[Set[A]],
			subfield, subring, prime, inside Fact,
		) {
			ambient := a.TermAs[FieldOps[A]]("L")
			invertible := a.Have(
				"a member of the subring off the prime has an inverse",
				"∀u:A. u ∈ S ∧ u ∉ m ⇒ u * L.inv(u) = L.one",
				By(subring, prime, LocalRingSubring.Read(L).At(S, m)))
			inField := a.Have(
				"the subfield lies in the field",
				"K ⊆ L.carrier",
				By(subfield, At(field.SubfieldDef.Inst[A](), ambient, K)))
			small := a.Have(
				"a fraction in the subfield is a member of K times "+
					"a member of S off the prime giving a member of S",
				"∀f:A. "+
					"    f ∈ subring_localization(restrict_ring(field_ring(L), K), S, m) ⇔ "+
					"    f ∈ K ∧ (∃a b:A. a ∈ S ∧ b ∈ S ∧ b ∉ m ∧ f * b = a)",
				BySets(At(
					SubringLocalizationDef.Inst[A](),
					a.TermAs[RingOps[A]]("restrict_ring(field_ring(L), K)"),
					S,
					m)))
			large := a.Have(
				"and a fraction in the field is such a member of the field",
				"∀f:A. "+
					"    f ∈ subring_localization(field_ring(L), S, m) ⇔ "+
					"    f ∈ L.carrier ∧ (∃a b:A. a ∈ S ∧ b ∈ S ∧ b ∉ m ∧ f * b = a)",
				BySets(At(SubringLocalizationDef.Inst[A](), a.TermAs[RingOps[A]]("field_ring(L)"), S, m)))
			quotients := a.Have(
				"every fraction in the field lies in the subfield",
				"∀f:A. f ∈ subring_localization(field_ring(L), S, m) ⇒ f ∈ K",
				Derive(func(b *Argument) {
					f := b.FixAs[A]("f")
					fraction := b.Assume()
					opened := b.Have(
						"f is a member of the field",
						"f ∈ L.carrier ∧ (∃a b:A. a ∈ S ∧ b ∈ S ∧ b ∉ m ∧ f * b = a)",
						By(fraction, large))
					_, _, ratio := b.Obtain2As[A, A](
						"f times a member b of S off the prime is a member a of S",
						"∃a b:A. a ∈ S ∧ b ∈ S ∧ b ∉ m ∧ f * b = a",
						By(opened))
					members := b.Have(
						"a and b lie in the subfield and in the field",
						"a ∈ K ∧ b ∈ K ∧ a ∈ L.carrier ∧ b ∈ L.carrier",
						BySets(ratio, inside, inField))
					inverse := b.Have(
						"b has an inverse",
						"b * L.inv(b) = L.one",
						By(invertible, ratio))
					quotient := b.Have(
						"so f is a times the inverse of b",
						"f = a * L.inv(b)",
						ByArith(L, opened, members, ratio, Scaled(f, inverse)))
					b.Show(
						"which the subfield holds",
						By(quotient, members, subfield, At(field.SubfieldDef.Inst[A](), ambient, K)))
				}))
			a.Show(
				"the two localizations have the same members, all in the subfield",
				BySets(quotients, large, small, inField))
		}),
})}
