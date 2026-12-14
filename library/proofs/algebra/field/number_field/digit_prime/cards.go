package digit_prime

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/class_number"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/hecke_analysis"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/idele_class"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_lattice"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_places"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/ring_of_integers"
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
		number_field_places.ProductFormula,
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
		"N09 · §3.6 · Primes/Digit/Balance. Start with powers of any generator. "+
			"The product formula puts the deviations in the weighted zero-sum "+
			"hyperplane. Choose a unit from the covering lattice to correct each power."),
})}

var DigitCoordinates = digitCoordinatesThm{family.Add(registry.ProofEntry{
	Name: "DigitCoordinates",
	Key:  "prop_9eee99f485f4fa42",
	Reading: "When e = f = 1, the quotients 𝒪_K/𝔭ʲ have integer coordinates " +
		"modulo qʲ and simultaneous sections of log width at most j log(q)/d + C_Q.",
	Deps: []registry.EntryLike{
		number_field_places.Places,
		BalancedGenerators,
		number_field_places.LocalizedIntegerModule,
		number_field_places.RelativePrimeSplitting,
		ring_of_integers.IntegralBasisExists,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(complex). ∀p:num. ∀P:set(complex).",
		Hypotheses: []string{
			"nf_host(K)",
			"nat_prime(p)",
			"P ∈ nf_above(K, p)",
			"nf_f(K, P) = 1",
			"∃x:complex. x ∈ nf_integers(K).carrier ∧ image(K.mul(x), nf_integers(K).carrier) = P",
			"nf_e(K, P) = 1",
		},
		Conclusion: "∃C:real. ∃r:(num → complex → num). ∃b:(num → num → complex). " +
			"    &1 ≤ C ∧ " +
			"    (∀j:num. " +
			"        (∀x:complex. " +
			"            x ∈ nf_integers(K).carrier ⇒ " +
			"            r(j, x) < p ^ j ∧ " +
			"            x - complex_of_real(&r(j, x)) ∈ ideal_pow(nf_integers(K), P, j)) ∧ " +
			"        (∀n:num. " +
			"            n < p ^ j ⇒ " +
			"            r(j, b(j, n)) = n ∧ " +
			"            b(j, n) ∈ nf_box(K, exp(real_of_num(j) * log(&p) / &nf_degree(K) + C))))",
	},
		"N10 · §3.6 · Primes/Digit/Residue. The restriction of the order "+
			"gives kernel qʲℤ and the quotient has qʲ elements. Round in the "+
			"integral basis scaled by βⱼ. One can take C_Q = max(1,R_K + log C₊)."),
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
		"N08 · §3.2 · Zeta/Principal. Average the characters of the finite ideal class group. "+
			"The positive residue at one forces infinitely many degree-one primes in the principal "+
			"class. Remove the discriminant divisors and all q at most the prescribed bound."),
})}

var HasDigitPrimes = hasDigitPrimesThm{family.Add(registry.ProofEntry{
	Name: "HasDigitPrimes",
	Key:  "prop_4fb27ab6f34ba556",
	Reading: "Every number field has digit data above an arbitrarily large prime, with one place " +
		"of e = f = 1, generators, reduction maps, sections and a common width bound for all powers.",
	Deps: []registry.EntryLike{
		PrincipalPrimes,
		BalancedGenerators,
		DigitCoordinates,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(complex). ∀M:num.",
		Hypotheses: []string{
			"nf_host(K)",
		},
		Conclusion: "∃q:num. " +
			"∃P:set(complex). " +
			"∃β:(num → complex). " +
			"∃red:(num → complex → num). " +
			"∃rep:(num → num → complex). " +
			"∃w:real. " +
			"    M < q ∧ digit_data(K, q, P, β, red, rep, w)",
	},
		"N11 · §3.6 · Primes/Digit/Exists. Choose a degree-one principal "+
			"prime outside the discriminant and use that same prime for all "+
			"balanced generators, digit coordinates and representative bounds."),
})}
