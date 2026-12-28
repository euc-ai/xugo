// literal_vector.go — the literal encoding of the vectors of
// integers of a number field tells vectors apart, so the vector a letter
// stands for is the vector encoded: a literal tap of a batch vector decodes
// to the vector itself.

package marked_system

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_places/number_field_places"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinal"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/registry"
)

// LiteralCodeInjective — the chosen literal encoding of the vectors of n
// integers of a number field gives different vectors different letters. The
// encoding is chosen among the injections of the batch vectors into the
// natural numbers, and one exists: the integers of a number field inside ℂ
// are algebraic numbers, a countable set, and the batch vectors are among the
// sequences that differ from the zero sequence at finitely many places, by
// integers of the field, a countable set.
var LiteralCodeInjective = literalCodeInjectiveThm{family.Add(registry.ProofEntry{
	Name: "LiteralCodeInjective",
	Key:  "prop_cb887d6a5193194c",
	Reading: "The specification of literal_code is an injection of batch_vectors(E, n) into the " +
		"naturals, and the Hilbert choice satisfies it exactly when some injection exists, which is " +
		"the countability of the batch vectors. nf_host(E) carries it: the integers of a number field " +
		"inside ℂ are countable, while field operations with the zero multiplication make every " +
		"complex number an integer and the claim false for n ≥ 1. Nothing is claimed off the batch " +
		"vectors, and at n = 0 the zero sequence is the only one. Without the card a literal tap would " +
		"not determine the vector it taps, and the windows read on literal taps would read nothing.",
	Deps: []registry.EntryLike{
		number_field_places.HostRingOperations,
		number_field_places.HostElementsAlgebraic,
		number_field_places.AlgebraicNumbersCountable,
		cardinal.NumCountable,
		cardinal.CountableFiniteModifications,
		cardinal.CountableSubset,
	},
	Build: family.Card(Statement{
		Binders: "∀E:field_ops(complex). ∀n:num. ∀v w:(num → complex).",
		Hypotheses: []string{
			"nf_host(E)",
			"v ∈ batch_vectors(E, n)",
			"w ∈ batch_vectors(E, n)",
			"literal_code(E, n, v) = literal_code(E, n, w)",
		},
		Conclusion: "v = w",
	},
		"The integers of E lie in E (HostRingOperations) and E in the algebraic numbers "+
			"(HostElementsAlgebraic), which are countable (AlgebraicNumbersCountable), so the "+
			"integers of E are countable (CountableSubset). A batch vector of length n is an integer "+
			"of E at each place below n and zero from n on (BatchVectorsDef), so it differs from the "+
			"zero sequence at finitely many places, and there by integers of E: the batch vectors lie "+
			"in the set of CountableFiniteModifications at the zero sequence, with all the naturals "+
			"for index set (NumCountable) and the integers of E at every place, a countable set, and "+
			"so are countable (CountableSubset). A countable set has an injection into the naturals "+
			"(CountableDef, CardLeDef). That injection satisfies the specification of literal_code "+
			"(LiteralCodeDef), so the chosen encoding satisfies it too, which is the claim."),
})}

// LiteralVectorOfCode — the vector the letter of a batch vector stands for
// is the vector itself: the vector of a letter is the chosen batch vector
// with that letter, and the encoding is injective on the batch vectors.
var LiteralVectorOfCode = literalVectorOfCodeThm{family.Add(registry.ProofEntry{
	Name: "LiteralVectorOfCode",
	Key:  "prop_3bc35f2a2cc27daa",
	Build: family.Theorem(Statement{
		Binders: "∀E:field_ops(complex). ∀n:num. ∀v:(num → complex).",
		Hypotheses: []string{
			"nf_host(E)",
			"v ∈ batch_vectors(E, n)",
		},
		Conclusion: "literal_vector(E, n, literal_code(E, n, v)) = v",
	}, func(
		a *Argument,
		E *Expr[FieldOps[Complex]],
		n *Expr[Nat],
		v *Arrow[Nat, Complex],
		host, vector Fact,
	) {
		injective := a.Have(
			"the encoding is injective on the batch vectors",
			"injective_on(batch_vectors(E, n), literal_code(E, n))",
			By(host, LiteralCodeInjective, functions.InjectiveOnDef))
		a.Show(
			"so the chosen batch vector with the letter of v is v",
			Unfold(LiteralVectorDef),
			By(
				injective,
				vector,
				functions.InverseOnLeft.At(
					a.TermAs[Set[Fun[Nat, Complex]]]("batch_vectors(E, n)"),
					a.TermAs[Fun[Fun[Nat, Complex], Nat]]("literal_code(E, n)"),
					v),
				functions.InverseOnDef))
	}),
})}
