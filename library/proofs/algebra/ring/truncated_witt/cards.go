package truncated_witt

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/algebraic_closure"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/finite_field"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial_algebra"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial_algebra_evaluation"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_multiplicity"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_prime"
	"github.com/euc-ai/xugo/library/registry"
)

var TruncatedWittAddition = truncatedWittAdditionThm{family.Add(registry.ProofEntry{
	Name: "TruncatedWittAddition",
	Key:  "prop_896542ccb1507b94",
	Reading: "Truncated Witt addition of length e exists on the algebraic closure " +
		"and restricts to each finite subfield. Multiplication by q shifts the " +
		"Frobenius powers by one coordinate, and weighted scalar dilations are additive.",
	Deps: []registry.EntryLike{
		finite_field.FrobeniusRingHomomorphism,
		nat_prime.PrimeDividesBinomial,
		comm_ring.BinomialTheoremRing,
		nat_multiplicity.DividesIff,
		polynomial_algebra.PolynomialAlgebraCommRingOn,
		polynomial_algebra.PolynomialAlgebraVarIn,
		polynomial_algebra_evaluation.PolynomialAlgebraEvalHom,
		polynomial_algebra_evaluation.PolynomialAlgebraEvalSubstitution,
	},
	Build: family.Card(Statement{
		Binders: "∀F:field_ops(A). ∀q e:num.",
		Hypotheses: []string{
			"algebraically_closed_field_on(F)",
			"field_characteristic(F, q)",
			"nat_prime(q)",
			"0 < e",
		},
		Conclusion: "∃G:group_ops(num → A). " +
			"    witt_addition(F, q, e, G) ∧ " +
			"    (∀K:set(A). " +
			"        subfield(F, K) ∧ finite(K) ⇒ " +
			"        ∃H:group_ops(num → A). " +
			"            witt_addition(restrict_field(F, K), q, e, H) ∧ H.mul = G.mul ∧ H.inv = G.inv)",
	},
		"R19 · §6 · Marginal/WittPacking. Recurse on ghost components over a torsion-free "+
			"polynomial ring to prove integrality and the group laws. Raising congruent terms "+
			"to the qth power gains one power of q in the modulus by the binomial theorem. Use "+
			"this for divisibility by qⁱ in the recurrence and for the shift identity before "+
			"reduction. Weight variable i by qⁱ to obtain homogeneity and additive dilations."),
})}

var WittPacking = wittPackingThm{family.Add(registry.ProofEntry{
	Name: "WittPacking",
	Key:  "prop_9434ca7ede160976",
	Reading: "For every n≥1 there is a field of qⁿ elements in the fixed algebraic " +
		"closure and an additive isomorphism from (ℤ/qᵉ)ⁿ to its length-e Witt group.",
	Deps: []registry.EntryLike{
		TruncatedWittAddition,
		finite_field.FiniteExtensionSize,
		finite_field.FiniteFieldFixedByFrobenius,
		algebraic_closure.AlgebraicClosureInHost,
	},
	Build: family.Card(Statement{
		Binders: "∀F:field_ops(A). ∀q e n:num.",
		Hypotheses: []string{
			"algebraically_closed_field_on(F)",
			"field_characteristic(F, q)",
			"nat_prime(q)",
			"0 < e",
			"0 < n",
		},
		Conclusion: "∃K:set(A). ∃G:group_ops(num → A). ∃i:((num → num) → num → A). " +
			"    subfield(F, K) ∧ " +
			"    finite(K) ∧ " +
			"    card(K) = q ^ n ∧ " +
			"    witt_addition(restrict_field(F, K), q, e, G) ∧ " +
			"    group_isomorphism(cyclic_power_group(q ^ e, n), G, i)",
	},
		"R20 · §6 · Marginal/WittInterpolation. Use the distinct roots of X^(qⁿ)−X and "+
			"verify closure. Lift a basis modulo q, generate each successive layer and count "+
			"elements. Use one packing map across coordinates so integer linear forms commute "+
			"with it. Track interpolation degrees with a copy overhead independent of n. The "+
			"two finite grids share an algebraic closure and need no nesting assumption."),
})}
