package marked_system

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/finite_field"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/abelian_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/registry"
)

// VectorCodingProjections recovers the coordinates of a vector coding as
// homomorphisms of finite abelian groups. They separate codes because the
// remaining entries of every decoded vector are zero.
var VectorCodingProjections = vectorCodingProjectionsThm{family.Add(registry.ProofEntry{
	Name: "VectorCodingProjections",
	Key:  "prop_5e24162a9188e387",
	Build: family.Theorem(Statement{
		Binders: "∀F:field_on(num). ∀m:num. ∀X:group_ops(num). ∀ψ:(num → num → num).",
		Hypotheses: []string{
			"finite(F.carrier)",
			"vector_coding(F, m, X, ψ)",
		},
		Conclusion: "abelian_group_on(X) ∧ " +
			"finite(X.carrier) ∧ " +
			"abelian_group_on(«additive») ∧ " +
			"finite(«additive».carrier) ∧ " +
			"(∀j:num. j < m ⇒ group_homomorphism(X, «additive», λa:num. ψ(a, j))) ∧ " +
			"(∀a b:num. a ∈ X.carrier ∧ b ∈ X.carrier ∧ (∀j:num. j < m ⇒ ψ(a, j) = ψ(b, j)) ⇒ a = b)",
		Abbrev: Abbrev{{Name: "additive", Text: "additive_group(field_ring(F))"}},
	}, func(
		arg *Argument,
		F field.FieldFact[on.F],
		m *Expr[Nat],
		X *Expr[GroupOps[Nat]],
		ψ *Arrow2[Nat, Nat, Nat],
		finiteF, coding Fact,
	) {
		code := readVectorCoding(arg, coding)
		additive := comm_ring.AddGroupOn.Read(field.RingOn.Read(F))
		fieldOps := arg.TermAs[FieldOps[Nat]]("F")
		arg.Show(
			"The first m coordinates separate the code group by maps into the additive group of the field",
			SplitConjAll(
				Case(
					"The coding gives an abelian group",
					By(code.group)),
				Case(
					"The finite set of padded vectors counts the codes",
					By(
						finiteF,
						code.values,
						code.onto,
						code.unique,
						finite_field.CodedGroupSize.At(fieldOps, m, X, ψ))),
				Case(
					"Addition in the field is abelian",
					By(additive)),
				Case(
					"The additive group has the same carrier as the field",
					By(finiteF)),
				Case(
					"Each coordinate below m is a homomorphism",
					Derive(func(p *Argument) {
						p.FixAs[Nat]("j")
						inside := p.Assume()
						p.Show(
							"Evaluate vector addition at j",
							Unfold(group_homomorphism.GroupHomomorphism),
							SplitConjAll(
								Case(
									"The codes form a group",
									By(abelian_group.GroupOn.Read(code.group))),
								Case(
									"The values form a group under addition",
									By(abelian_group.GroupOn.Read(additive))),
								Case(
									"The jth entry belongs to the field",
									By(code.values, inside)),
								Case(
									"Products of codes give sums of coefficients",
									Derive(func(q *Argument) {
										x, y := q.FixAs[Nat](), q.FixAs[Nat]()
										inputs := q.Assume()
										q.Show(
											"Read the jth coordinate of the sum",
											By(Normalized, inputs, code.addition.At(x, y)))
									}))))
					})),
				Case(
					"The projections distinguish any two codes",
					Derive(func(p *Argument) {
						a, b := p.FixAs[Nat]("a"), p.FixAs[Nat]("b")
						agree := p.Assume()
						equal := p.Have(
							"The decoded vectors agree everywhere",
							"ψ(a) = ψ(b)",
							Funext(),
							Derive(func(q *Argument) {
								j := q.FixAs[Nat]()
								q.Show(
									"Below m the coordinates agree by hypothesis and from m onward both vanish",
									By(agree, code.values.At(a), code.values.At(b), nat_order.NotLessThan.At(j, m)))
							}))
						p.Show(
							"A vector has only one code",
							By(agree, equal, code.unique.At(a, b)))
					}))))
	}),
})}
