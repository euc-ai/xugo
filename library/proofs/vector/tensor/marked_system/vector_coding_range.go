package marked_system

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/registry"
)

// VectorCodingRange shows that each coordinate below m takes every field
// value. Encode the constant vector with that value and a zero tail.
var VectorCodingRange = vectorCodingRangeThm{family.Add(registry.ProofEntry{
	Name: "VectorCodingRange",
	Key:  "prop_6f3e6e2f09614492",
	Build: family.Theorem(Statement{
		Binders:    "∀F:field_ops(num). ∀m:num. ∀X:group_ops(num). ∀ψ:(num → num → num). ∀j:num.",
		Hypotheses: []string{"vector_coding(F, m, X, ψ)", "j < m"},
		Conclusion: "image(λa:num. ψ(a, j), X.carrier) = F.carrier",
	}, func(
		a *Argument,
		F *Expr[FieldOps[Nat]],
		m *Expr[Nat],
		X *Expr[GroupOps[Nat]],
		ψ *Arrow2[Nat, Nat, Nat],
		j *Expr[Nat],
		coding, active Fact,
	) {
		code := readVectorCoding(a, coding)
		covers := a.Have(
			"Each field element occurs at j",
			"∀c:num. c ∈ F.carrier ⇒ ∃a:num. a ∈ X.carrier ∧ ψ(a, j) = c",
			Derive(func(b *Argument) {
				b.FixAs[Nat]("c")
				value := b.Assume()
				padded := b.TermAs[Fun[Nat, Nat]]("λi:num. COND(i < m, c, F.zero)")
				_, encoded := b.ObtainAs[Nat](
					"Choose a code for the padded constant vector",
					"∃a:num. a ∈ X.carrier ∧ ψ(a) = λi:num. COND(i < m, c, F.zero)",
					By(value, code.onto.At(padded), nat_order.NotLessThan))
				b.Show(
					"Coordinate j precedes the zero tail",
					By(active, encoded))
			}))
		a.Show(
			"The decoded entries lie in the field and exhaust it",
			BySets(covers, code.values, active))
	}),
})}
