package cyclic_zero_lift

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/cyclic_reciprocity"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/dedekind_zeta"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/hecke_analysis"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_places"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_group/finite_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/characteristic_polynomial"
	"github.com/euc-ai/xugo/library/registry"
)

var CyclicMarks = cyclicMarksThm{family.Add(registry.ProofEntry{
	Name: "CyclicMarks",
	Key:  "prop_f86a0bdc8e2af56a",
	Reading: "A positive integer multiple of the permutation character " +
		"on G/H is an integral combination of permutation characters for " +
		"cyclic subgroups, written with nonnegative coefficients on each side.",
	Deps: []registry.EntryLike{
		finite_group.Lagrange,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(complex). ∀H:set(permutation(complex)).",
		Hypotheses: []string{
			"nf_galois(K)",
			"subgroup(nf_group(K), H)",
		},
		Conclusion: "∃n:num. ∃a b:(permutation(complex) → num). " +
			"    0 < n ∧ " +
			"    (∀g:permutation(complex). " +
			"        g ∈ nf_group(K).carrier ⇒ " +
			"        n * nf_marks(K, H, g) + " +
			"        nat_sum(nf_group(K).carrier, " +
			"            λh:permutation(complex). b(h) * nf_marks(K, cyclic_subgroup(nf_group(K), h), g)) = " +
			"        nat_sum(nf_group(K).carrier, " +
			"            λh:permutation(complex). a(h) * nf_marks(K, cyclic_subgroup(nf_group(K), h), g)))",
	},
		"N18 · Proposition 3.4 · Primes/FrobRestrict. Fixed-point counts depend only on the generated "+
			"cyclic subgroup. Order conjugacy classes by containment to obtain a triangular mark matrix with "+
			"positive diagonal. Solve over the rationals, clear denominators and move negative terms across."),
})}

var CyclicZeroLift = cyclicZeroLiftThm{family.Add(registry.ProofEntry{
	Name:    "CyclicZeroLift",
	Key:     "prop_e508d3f3ca1e0ea0",
	Reading: "A zero of ζ_k with 1/2 < Re ρ < 1 lifts to a zero of ζ_K in a Galois overfield.",
	Deps: []registry.EntryLike{
		CyclicMarks,
		number_field_places.FrobeniusWeight,
		dedekind_zeta.DedekindContinuation,
		cyclic_reciprocity.CyclicCharacters,
		hecke_analysis.HeckeContinue,
		characteristic_polynomial.ReciprocalDeterminedByTraces,
	},
	Build: family.Card(Statement{
		Binders: "∀K F:field_ops(complex). ∀z:complex.",
		Hypotheses: []string{
			"nf_galois(K)",
			"nf_extension(F, K)",
			"real_of_num(1) / &2 < re(z)",
			"re(z) < &1",
			"dedekind_zeta(F, z) = &0",
		},
		Conclusion: "dedekind_zeta(K, z) = &0",
	},
		"N19 · Proposition 3.4 · LFunction/EulerFactors. Compare traces of all unramified Frobenius "+
			"powers using cyclic marks. Newton identities recover the local polynomials. In the "+
			"resulting zeta product identity the finite corrections never vanish. A cyclic fixed-field "+
			"factor therefore vanishes, and cyclic character factorization transfers the zero upstairs."),
})}
