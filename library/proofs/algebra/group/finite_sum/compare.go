// compare.go — comparing two finite sums in a commutative monoid term by
// term, for a relation that holds at zero and is kept by the operation.

package finite_sum

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/registry"
)

// ModuleSumCompare — in a commutative monoid whose relation r holds at
// zero and is kept by the operation, finite sums compare termwise: F(i) r
// G(i) on S gives Σ_S F r Σ_S G, by induction on the finite set S.
var ModuleSumCompare = moduleSumCompareThm{family.Add(registry.ProofEntry{
	Name: "ModuleSumCompare",
	Key:  "prop_a48eba1b5e637bdc",
	Build: family.Theorem(Statement{
		Binders: "∀M:set(A). ∀a:(A → A → A). ∀z:A. ∀r:(A → A → bool). ∀S:set(I). ∀F G:(I → A).",
		Hypotheses: []string{
			"comm_monoid_on(M, a, z)",
			"r(z, z)",
			"∀x₁ y₁ x₂ y₂:A. " +
				"    x₁ ∈ M ∧ y₁ ∈ M ∧ x₂ ∈ M ∧ y₂ ∈ M ∧ r(x₁, y₁) ∧ r(x₂, y₂) ⇒ r(a(x₁, x₂), a(y₁, y₂))",
			"finite(S)",
			"∀i:I. i ∈ S ⇒ F(i) ∈ M ∧ G(i) ∈ M ∧ r(F(i), G(i))",
		},
		Conclusion: "r(module_sum(a, z, S, F), module_sum(a, z, S, G))",
	}, func(
		arg *Argument,
		M *Expr[Set[A]],
		a *Arrow2[A, A, A],
		z *Expr[A],
		r *Arrow2[A, A, Bool],
		S *Expr[Set[I]],
		F, G *Arrow[I, A],
		monoid, reflexiveZero, additive, finite, termwise Fact,
	) {
		arg.Show(
			"by induction on the finite set S",
			ByInduction(
				finite_set.FiniteInductFreshOn.Inst[I](),
				finite,
				termwise,
				Case(
					"over ∅ both sums are zero",
					By(Normalized, reflexiveZero, ModuleSumEmpty.At(a, z, F), ModuleSumEmpty.At(a, z, G))),
				Case(
					"a fresh index adds one more comparison",
					Derive(func(b *Argument) {
						x := b.FixAs[I]("x")
						T := b.FixAs[Set[I]]("T")
						parts := b.Conjuncts(
							b.Assume(),
							"Σ_T F ≤ Σ_T G",
							"x is not in T",
							"T is finite",
							"F(x) lies in M",
							"G(x) lies in M",
							"F(x) ≤ G(x)",
							"F and G lie in M on T and compare there")
						onT := b.Have(
							"F and G lie in M on T",
							"(∀j:I. j ∈ T ⇒ F(j) ∈ M) ∧ (∀j:I. j ∈ T ⇒ G(j) ∈ M)",
							By(parts[6]))
						sumF := b.TermAs[A]("module_sum(a, z, T, F)")
						sumG := b.TermAs[A]("module_sum(a, z, T, G)")
						sumsIn := b.Have(
							"Σ_T F and Σ_T G lie in M",
							"module_sum(a, z, T, F) ∈ M ∧ module_sum(a, z, T, G) ∈ M",
							By(parts[2], onT, At(ModuleSumIn.Read(monoid), T, F), At(ModuleSumIn.Read(monoid), T, G)))
						inserted := b.Have(
							"adding x adds F(x) and G(x) to the sums",
							"module_sum(a, z, insert(x, T), F) = a(F(x), module_sum(a, z, T, F)) ∧ "+
								"module_sum(a, z, insert(x, T), G) = a(G(x), module_sum(a, z, T, G))",
							By(
								parts[2],
								parts[1],
								parts[3],
								parts[4],
								onT,
								At(ModuleSumInsert.Read(monoid), T, x, F),
								At(ModuleSumInsert.Read(monoid), T, x, G)))
						b.Show(
							"add F(x) ≤ G(x) to Σ_T F ≤ Σ_T G",
							By(
								inserted,
								parts[3],
								parts[4],
								sumsIn,
								parts[5],
								parts[0],
								additive.At(F.Apply(x), G.Apply(x), sumF, sumG)))
					}))))
	}),
})}
