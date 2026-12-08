// generated_subrings.go — the subring two sets generate is the least subring
// holding both: a subring holds it exactly when it holds the two sets.

package algebraic_element

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// GeneratedSubringSelf — The subring generated over a subring S by a subring E that holds S is E: it lies in every subring that holds S and E, E among them, and holds E.
var GeneratedSubringSelf = generatedSubringSelfThm{family.Add(registry.ProofEntry{
	Name: "GeneratedSubringSelf",
	Key:  "prop_6ab9391a3a697b5",
	Build: family.Theorem(Statement{
		Binders: "∀L:field_on(A). ∀S E:set(A).",
		Hypotheses: []string{
			"subring(field_ring(L), S)",
			"subring(field_ring(L), E)",
			"S ⊆ E",
		},
		Conclusion: "generated_subring(field_ring(L), S, E) = E",
	},
		func(a *Argument, L field.FieldFact[on.L], S, E *Expr[Set[A]], base, ring, inside Fact) {
			inField := a.Have(
				"E lies in the field",
				"E ⊆ L.carrier",
				By(ring, comm_ring.SubringSubset.At(a.TermAs[RingOps[A]]("field_ring(L)"), E)))
			structure := a.Conjuncts(
				GroupPremises(base, inField, GeneratedSubringStructure.Read(L).At(S, E)),
				"the generated ring is a subring",
				"it holds S and E",
				"it lies in every subring that holds S and E")
			holds := a.Have(
				"E holds S and itself",
				"S ∪ E ⊆ E",
				BySets(inside))
			within := a.Have(
				"so the generated ring lies in E",
				"generated_subring(field_ring(L), S, E) ⊆ E",
				By(ring, holds, structure[2]))
			a.Show(
				"and it holds E",
				BySets(within, structure[1]))
		}),
})}

// GeneratedSubringLeast — a subring holds the ring that S and E generate
// exactly when it holds S and E: the generated ring holds them, and it is the
// meet of the subrings that do.
var GeneratedSubringLeast = generatedSubringLeastThm{family.Add(registry.ProofEntry{
	Name: "GeneratedSubringLeast",
	Key:  "prop_7166f6a7cd9f63c5",
	Build: family.Theorem(Statement{
		Binders:    "∀R:ring_ops(A). ∀S E B:set(A).",
		Hypotheses: []string{"subring(R, B)"},
		Conclusion: "generated_subring(R, S, E) ⊆ B ⇔ S ∪ E ⊆ B",
	}, func(a *Argument, R *Expr[RingOps[A]], S, E, B *Expr[Set[A]], ring Fact) {
		a.Iff()
		a.Forward(
			"S and E lie in the subring they generate",
			func(b *Argument, inside Fact) {
				b.Show(
					"so in B",
					BySets(inside, At(GeneratedSubringDef, R, S, E)))
			})
		a.Backward(
			"B is one of the subrings whose meet the generated ring is",
			func(b *Argument, holds Fact) {
				b.Show(
					"so it holds the generated ring",
					BySets(ring, holds, GeneratedSubringDef, set_basic.InInters))
			})
	}),
})}
