// root_of_unity.go — a nonzero element algebraic over a finite field is a root
// of unity.

package finite_field

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/registry"
)

// AlgebraicOverFiniteRootOfUnity — a nonzero element algebraic over a finite
// field k is a root of unity. It lies in the field of the q^s-th roots of
// itself for some positive s, q the size of k, and Fermat's law there raises
// it to 1 at the exponent q^s − 1.
var AlgebraicOverFiniteRootOfUnity = algebraicOverFiniteRootOfUnityThm{family.Add(registry.ProofEntry{
	Name: "AlgebraicOverFiniteRootOfUnity",
	Key:  "prop_f6301aad2c0d2592",
	Build: family.Theorem(Statement{
		Binders: "∀M:field_on(A). ∀k:set(A). ∀c:A.",
		Hypotheses: []string{
			"subfield(M, k)",
			"finite(k)",
			"c ∈ algebraic_elements(M, k)",
			"c ≠ M.zero",
		},
		Conclusion: "∃h:num. 0 < h ∧ monoid_pow(M.mul, M.one, c, h) = M.one",
	}, func(
		a *Argument,
		M field.FieldFact[on.M],
		k *Expr[Set[A]],
		c *Expr[A],
		subK, finiteK, algebraic, nonzero Fact,
	) {
		q := a.TermAs[Nat]("card(k)")
		s, level := a.ObtainAs[Nat](
			"c lies in the field of the q^s-th roots of itself for some positive s",
			"∃s:num. 0 < s ∧ c ∈ finite_constants(field_ring(M), card(k), s)",
			BySets(algebraic, FiniteConstantsUnion.Read(M).At(k), subK, finiteK))
		levelSize := a.Have(
			"that field has more than one element",
			"1 < card(k) ^ s",
			ByArith(
				level,
				FiniteSubfieldAtLeastTwo.Read(M).At(k),
				subK,
				finiteK,
				nat_order.LessEqSelfPow.At(q, s)))
		positive := a.Have(
			"so q^s − 1 is positive",
			"0 < card(k) ^ s - 1",
			ByArith(levelSize))
		a.Take(a.TermAs[Nat]("card(k) ^ s - 1"))
		a.Show(
			"Fermat's law in that field",
			By(
				positive,
				nonzero,
				level,
				levelSize,
				nat_arith.MulOne,
				FiniteConstantsFermat.Read(M).At(q, s, a.TermAs[Nat]("1"), c)))
	}),
})}
