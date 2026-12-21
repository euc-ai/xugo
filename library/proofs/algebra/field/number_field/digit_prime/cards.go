package digit_prime

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/class_number"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/hecke_analysis"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/idele_class"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_lattice"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_places/number_field_places"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_places/relative_primes"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/unit_theorem"
	"github.com/euc-ai/xugo/library/proofs/complex/group_character"
	"github.com/euc-ai/xugo/library/registry"
)

var BalancedGenerators = balancedGeneratorsThm{family.Add(registry.ProofEntry{
	Name: "BalancedGenerators",
	Key:  "prop_4d98050327b90030",
	Reading: "For a principal prime of norm q one can choose generators βⱼ of all " +
		"powers, with β₀ = 1 and each logarithmic modulus within a fixed radius of j log(q)/d.",
	Deps: []registry.EntryLike{
		relative_primes.ProductFormula,
		unit_theorem.UnitLattice,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(complex). ∀p:num. ∀P:set(complex). ∀R:real.",
		Hypotheses: []string{
			"nf_host(K)",
			"nat_prime(p)",
			"P ∈ nf_above(K, p)",
			"nf_f(K, P) = 1",
			"∃x:complex. x ∈ nf_integers(K).carrier ∧ image(K.mul(x), nf_integers(K).carrier) = P",
			"nf_cover(K, R)",
		},
		Conclusion: "∃b:(num → complex). " +
			"    b(0) = &1 ∧ " +
			"    (∀j:num. " +
			"        b(j) ∈ nf_integers(K).carrier ∧ " +
			"        image(K.mul(b(j)), nf_integers(K).carrier) = ideal_pow(nf_integers(K), P, j) ∧ " +
			"        (∀u:(complex → complex). " +
			"            u ∈ nf_embeddings(K) ⇒ " +
			"            |log(|u(b(j))|) - real_of_num(j) * log(&p) / &nf_degree(K)| ≤ R))",
	},
		"Start with powers of any generator. The product formula puts the deviations in the weighted "+
			"zero-sum hyperplane. Choose a unit from the covering lattice to correct each power."),
})}

var PrincipalPrimes = principalPrimesThm{family.Add(registry.ProofEntry{
	Name: "PrincipalPrimes",
	Key:  "prop_74e69d83d938cc41",
	Reading: "Above an arbitrarily large rational prime q avoiding " +
		"the discriminant there is a principal prime ideal with e = f = 1.",
	Deps: []registry.EntryLike{
		number_field_places.Places,
		number_field_lattice.MinkowskiLattice,
		idele_class.FiniteHecke,
		hecke_analysis.PrimeSeries,
		number_field_lattice.DiscriminantRamification,
		group_character.CharacterSecondOrthogonality,
		class_number.ClassNumberFinite,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(complex). ∀M:num.",
		Hypotheses: []string{
			"nf_host(K)",
		},
		Conclusion: "∃p:num. ∃P:set(complex). ∃x:complex. " +
			"    M < p ∧ " +
			"    nat_prime(p) ∧ " +
			"    ¬(int_of_num(p) ∣ integer_field_discriminant(K)) ∧ " +
			"    P ∈ nf_above(K, p) ∧ " +
			"    nf_e(K, P) = 1 ∧ " +
			"    nf_f(K, P) = 1 ∧ " +
			"    x ∈ nf_integers(K).carrier ∧ " +
			"    image(K.mul(x), nf_integers(K).carrier) = P",
	},
		"Average the characters of the finite ideal class group. The positive residue "+
			"at one forces infinitely many degree-one primes in the principal class. "+
			"Remove the discriminant divisors and all q at most the prescribed bound."),
})}
