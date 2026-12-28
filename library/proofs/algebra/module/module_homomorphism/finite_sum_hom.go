// finite_sum_hom.go — a finite pointwise sum of homomorphisms into an
// abelian group is a homomorphism.

package module_homomorphism

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/abelian_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group_homomorphism"
	"github.com/euc-ai/xugo/library/registry"
)

// FiniteSumHom — a finite pointwise sum of group homomorphisms into an
// abelian group is a group homomorphism: the counterpart of HomFiniteSum
// for groups on sets, with no scalars. Commutativity lets us collect the
// factors from the two arguments separately.
var FiniteSumHom = finiteSumHomThm{family.Add(registry.ProofEntry{
	Name: "FiniteSumHom",
	Key:  "prop_23fdbb50001345a5",
	Build: family.Theorem(Statement{
		Binders: "∀X:group_ops(A). ∀Y:group_ops(B). ∀J:set(I). ∀d:(I → A → B).",
		Hypotheses: []string{
			"group_on(X)",
			"abelian_group_on(Y)",
			"finite(J)",
			"∀i:I. i ∈ J ⇒ group_homomorphism(X, Y, d(i))",
		},
		Conclusion: "group_homomorphism(X, Y, λx:A. module_sum(Y.mul, Y.one, J, λi:I. d(i, x)))",
	},
		func(
			a *Argument,
			X *Expr[group.GroupOps[A]],
			Y *Expr[group.GroupOps[B]],
			J *Expr[Set[I]],
			d *Arrow2[I, A, B],
			source, target, finiteJ, homs Fact,
		) {
			monoid := abelian_group.MonoidOn.Read(target)
			a.Do(group_homomorphism.GroupHomomorphism.Intro(
				Case(
					"X is a group",
					By(source)),
				Case(
					"Y is a group",
					By(abelian_group.GroupOn.Read(target))),
				Case(
					"the sum takes values in Y",
					Derive(func(b *Argument) {
						b.FixAs[A]("x")
						xIn := b.Assume()
						b.Show(
							"Y contains the sum of the images of x",
							ByModuleSum(monoid, finiteJ, homs, xIn, group_homomorphism.MapIn))
					})),
				Case(
					"the sum preserves products",
					Derive(func(b *Argument) {
						b.FixAs[A]("x")
						b.FixAs[A]("y")
						xy := b.Assume()
						b.Show(
							"sum the identities dᵢ(xy) = dᵢ(x)dᵢ(y) and separate the two factors",
							ByModuleSum(monoid, finiteJ, homs, xy, group_homomorphism.MapIn, group_homomorphism.MapMul))
					}))))
		}),
})}
