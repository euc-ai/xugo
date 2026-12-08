// overlap_in_function_field.go — the overlap ring of a triple of rings, a
// subring of the field, lies in the function field of the triple: each
// of its members is itself over one.

package curve_etale_objects

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/subring_localization"
	"github.com/euc-ai/xugo/library/registry"
)

// OverlapInFunctionField — The overlap ring of a triple, a subring of the field, lies in the function field of the triple: each of its members is itself over one.
var OverlapInFunctionField = overlapInFunctionFieldThm{family.Add(registry.ProofEntry{
	Name: "OverlapInFunctionField",
	Key:  "prop_b3f990c5a1de6b2c",
	Build: family.Theorem(Statement{
		Binders: "∀F:field_on(A). ∀U:prod(set(A), prod(set(A), set(A))).",
		Hypotheses: []string{
			"subring(field_ring(F), snd(snd(U)))",
		},
		Conclusion: "snd(snd(U)) ⊆ etale_chart_field(F, U)",
	},
		func(a *Argument, F field.FieldFact[on.F], U *Expr[etaleChart], subring Fact) {
			both := a.Have(
				"a subring lies in the field and holds the unit",
				"snd(snd(U)) ⊆ F.carrier ∧ F.one ∈ snd(snd(U))",
				By(
					subring,
					At(
						comm_ring.SubringDef.Inst[A](),
						a.TermAs[RingOps[A]]("field_ring(F)"),
						a.TermAs[Set[A]]("snd(snd(U))"))))
			parts := a.Conjuncts(
				both,
				"the overlap ring lies in the field",
				"the overlap ring holds the unit")
			inField, unitIn := parts[0], parts[1]
			nonzero := a.Have(
				"in a field the unit is not zero",
				"F.one ≠ F.zero",
				By(field.OneNotZeroOn.Read(F)))
			pointwise := a.Have(
				"each member of the overlap ring is a fraction of the overlap ring",
				"∀x:A. x ∈ snd(snd(U)) ⇒ x ∈ etale_chart_field(F, U)",
				Derive(func(b *Argument) {
					b.FixAs[A]("x")
					member := b.Assume()
					inF := b.Have(
						"the member lies in the field",
						"x ∈ F.carrier",
						BySets(member, inField))
					overOne := b.Have(
						"the member times one is the member",
						"x * F.one = x",
						ByArith(F, inF))
					b.Show(
						"so it is itself over one, a nonzero member of the overlap ring",
						Unfold(EtaleChartFieldDef),
						Unfold(subring_localization.SubringLocalizationDef),
						BySets(nonzero, overOne, inF, member, unitIn))
				}))
			a.Show(
				"an inclusion of sets is read point by point",
				BySets(pointwise))
		}),
})}
