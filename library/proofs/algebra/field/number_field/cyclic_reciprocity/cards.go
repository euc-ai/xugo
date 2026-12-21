package cyclic_reciprocity

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/cyclotomic"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/idele_class"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/local_field_extension/completion_product"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/local_field_extension/local_decomposition_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/local_field_extension/local_field_extension"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/norm_index_bounds"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_lattice"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_places/galois_primes"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_places/number_field_places"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_places/relative_primes"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/roots_of_unity"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/separable_trace_norm"
	"github.com/euc-ai/xugo/library/proofs/complex/group_character"
	"github.com/euc-ai/xugo/library/registry"
)

var FreshPrimeInertia = freshPrimeInertiaThm{family.Add(registry.ProofEntry{
	Name: "FreshPrimeInertia",
	Key:  "prop_2be56edcc31f2c28",
	Reading: "There are arbitrarily large unramified primes p ≡ 1 mod n " +
		"for the chosen field. After adjoining a primitive pth root, inertia " +
		"realizes every nonzero residue exponent while fixing that field.",
	Deps: []registry.EntryLike{
		number_field_places.Places,
		number_field_places.FieldHost,
		norm_index_bounds.FiniteGaloisLevels,
		separable_trace_norm.TraceNormEmbeddings,
		relative_primes.RelativePrimeSplitting,
		galois_primes.GaloisPrimeAction,
		number_field_lattice.DiscriminantRamification,
		cyclotomic.CyclotomicIrreducible,
		roots_of_unity.PrimitiveRootsArePowers,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(complex). ∀n M:num.",
		Hypotheses: []string{
			"nf_host(K)",
			"0 < n",
		},
		Conclusion: "∃p:num. ∃E:field_ops(complex). ∃z:complex. " +
			"    M < p ∧ " +
			"    nat_prime(p) ∧ " +
			"    n ∣ p - 1 ∧ " +
			"    nf_unramified(K, p) ∧ " +
			"    nf_extension(K, E) ∧ " +
			"    galois_over(E, K.carrier, E.carrier) ∧ " +
			"    z ∈ E.carrier ∧ " +
			"    group_element_order(field_units(E), z) = p ∧ " +
			"    (∀W:set(complex). ∀a:num. " +
			"        W ∈ nf_above(E, p) ∧ 0 < a ∧ a < p ⇒ " +
			"        ∃g:permutation(complex). " +
			"            g ∈ nf_inertia(K, E, W) ∧ " +
			"            permutation_map(g, z) = monoid_pow(complex_mul, complex_of_real(&1), z, a))",
	},
		"For n > 1 take a prime divisor of Φ_n(t) with t divisible by n and all excluded "+
			"primes. Separability gives order n. Treat n = 1 separately and avoid the discriminant. "+
			"The norm of 1−ζ_p equals p, forcing the required ramification in the compositum."),
})}

var CyclotomicLaw = cyclotomicLawThm{family.Add(registry.ProofEntry{
	Name: "CyclotomicLaw",
	Key:  "prop_30ac45fb2946162",
	Reading: "Over any base field a finite cyclotomic character modulo M " +
		"has a matching Hecke character unramified with the prescribed " +
		"arithmetic Frobenius values at all places of characteristic prime to M.",
	Deps: []registry.EntryLike{
		idele_class.RayClass,
		idele_class.FiniteHecke,
		galois_primes.FrobeniusWeight,
		galois_primes.GaloisPrimeAction,
		cyclotomic.CyclotomicIrreducible,
		roots_of_unity.PrimitiveRootsArePowers,
	},
	Build: family.Card(Statement{
		Binders: "∀F:field_ops(complex). ∀ρ:(permutation(complex) → complex). ∀m:num.",
		Hypotheses: []string{
			"nf_host(F)",
			"nf_character(F, ρ)",
			"nf_cyclotomic(F, ρ, m)",
		},
		Conclusion: "∃ψ:(prod(set(complex) → complex, (complex → complex) → complex) → complex). " +
			"    nf_match(F, ρ, ψ) ∧ " +
			"    (∀P:set(complex). " +
			"        nf_prime(F, P) ∧ ¬(nf_below(F, P) ∣ m) ⇒ " +
			"        nf_good_character(F, ρ, P) ∧ " +
			"        hecke_unramified(F, ψ, P) ∧ " +
			"        hecke_value(F, ψ, P) = nf_character_value(F, ρ, P))",
	},
		"Pull the rational cyclotomic character back by ideal norm. Check "+
			"principal ray elements and real signs. At a good place with residue "+
			"cardinality Q, Frobenius acts on roots of unity by the Qth power."),
})}

var SinglePlaceTest = singlePlaceTestThm{family.Add(registry.ProofEntry{
	Name: "SinglePlaceTest",
	Key:  "prop_4d5c4694b7c36f72",
	Reading: "For a character of order n and a place v of residue size Q, there " +
		"is a test extension on which the character is cyclotomic and some w above v " +
		"has residue degree one. If v is unramified for the character, e is also one.",
	Deps: []registry.EntryLike{
		CyclotomicLaw,
		norm_index_bounds.MatchBaseChange,
		number_field_places.FieldHost,
		number_field_places.Places,
		completion_product.LocalNormOrder,
		norm_index_bounds.FiniteGaloisLevels,
		local_decomposition_group.DecompositionAction,
		group_character.CharacterExtends,
		group_character.CyclicCharacter,
	},
	Build: family.Card(Statement{
		Binders: "∀F:field_ops(complex). ∀ρ:(permutation(complex) → complex). ∀P:set(complex).",
		Hypotheses: []string{
			"nf_host(F)",
			"nf_character(F, ρ)",
			"nf_prime(F, P)",
		},
		Conclusion: "∃L:field_ops(complex). ∃W:set(complex). ∃m:num. " +
			"    nf_extension(F, L) ∧ " +
			"    W ∈ nf_fibre(F, L, P) ∧ " +
			"    nf_rel_f(F, L, P, W) = 1 ∧ " +
			"    (nf_good_character(F, ρ, P) ⇒ nf_rel_e(F, L, P, W) = 1) ∧ " +
			"    nf_cyclotomic(L, nf_restrict_char(L, ρ), m) ∧ " +
			"    ¬(nf_below(F, P) ∣ m)",
	},
		"For n = 1 use the base field. Otherwise Q has order n modulo Qⁿ−1, a modulus prime "+
			"to the residue characteristic. Extend the map sending Q to the character value on "+
			"a Frobenius lift. Take the fixed field of the kernel of the quotient character."),
})}

var FreshInertiaTwist = freshInertiaTwistThm{family.Add(registry.ProofEntry{
	Name: "FreshInertiaTwist",
	Key:  "prop_4eae5f1c051fa523",
	Reading: "Given a finite extension B/F, a single matchable test field N permits every " +
		"g in G_F to be corrected by δ in G_B so that gδ belongs to G_N and χ(gδ) = χ(g).",
	Deps: []registry.EntryLike{
		FreshPrimeInertia,
		CyclotomicLaw,
		norm_index_bounds.MatchBaseChange,
		norm_index_bounds.FiniteGaloisLevels,
		local_decomposition_group.DecompositionAction,
		group_character.CyclicCharacter,
	},
	Build: family.Card(Statement{
		Binders: "∀F:field_ops(complex). ∀ρ:(permutation(complex) → complex). ∀B:field_ops(complex).",
		Hypotheses: []string{
			"nf_host(F)",
			"nf_character(F, ρ)",
			"nf_extension(F, B)",
		},
		Conclusion: "∃E:field_ops(complex). " +
			"    nf_extension(F, E) ∧ " +
			"    nf_matchable(E, nf_restrict_char(E, ρ)) ∧ " +
			"    (∀g:permutation(complex). " +
			"        g ∈ nf_absolute(F).carrier ⇒ " +
			"        ∃d:permutation(complex). " +
			"            d ∈ nf_absolute(B).carrier ∧ " +
			"            permutation_compose(g, d) ∈ nf_absolute(E).carrier ∧ " +
			"            ρ(permutation_compose(g, d)) = ρ(g))",
	},
		"Choose a fresh prime for B and the kernel field. Take a cyclotomic character "+
			"whose image contains μ_n. Surjectivity from inertia corrects its value to "+
			"χ(g) while fixing both fields. Take the kernel field of the ratio for N."),
})}

var AnnihilatorPowerDescent = annihilatorPowerDescentThm{family.Add(registry.ProofEntry{
	Name: "AnnihilatorPowerDescent",
	Key:  "prop_5e9113731c96a7b0",
	Reading: "For ψ in the norm annihilator of χ, one exponent k works over every finite " +
		"extension L where χ restricted to L is matchable. Its kth power matches ψ pulled back by norm.",
	Deps: []registry.EntryLike{
		norm_index_bounds.MatchBaseChange,
		norm_index_bounds.MatchUniqueness,
		norm_index_bounds.NormAnnihilator,
		FreshInertiaTwist,
	},
	Build: family.Card(Statement{
		Binders: "∀F:field_ops(complex). " +
			"∀ρ:(permutation(complex) → complex). " +
			"∀ψ:(prod(set(complex) → complex, (complex → complex) → complex) → complex).",
		Hypotheses: []string{
			"nf_host(F)",
			"nf_character(F, ρ)",
			"ψ ∈ nf_ann(F, ρ)",
		},
		Conclusion: "∃n:num. ∀E:field_ops(complex). " +
			"    nf_extension(F, E) ∧ nf_matchable(E, nf_restrict_char(E, ρ)) ⇒ " +
			"    nf_match(E, nf_restrict_char(E, nf_char_power(F, ρ, n)), nf_hecke_pull(F, E, ψ))",
	},
		"First get an exponent separately over each field. Choose a reference test field L by "+
			"an inertia twist. For each comparison field M repeat the twist while fixing LM. Two "+
			"inertia corrections and uniqueness force the exponent chosen over L to work over M."),
})}

var FrobeniusDescent = frobeniusDescentThm{family.Add(registry.ProofEntry{
	Name: "FrobeniusDescent",
	Key:  "prop_a6bb1ca286b53803",
	Reading: "If one exponent k yields matching over every extension " +
		"where χ is matchable, then χᵏ matches ψ over the original field.",
	Deps: []registry.EntryLike{
		AnnihilatorPowerDescent,
		SinglePlaceTest,
		CyclotomicLaw,
		norm_index_bounds.MatchBaseChange,
		norm_index_bounds.MatchUniqueness,
		norm_index_bounds.FiniteGaloisLevels,
		completion_product.LocalNormOrder,
		local_decomposition_group.DecompositionAction,
	},
	Build: family.Card(Statement{
		Binders: "∀F:field_ops(complex). " +
			"∀ρ:(permutation(complex) → complex). " +
			"∀ψ:(prod(set(complex) → complex, (complex → complex) → complex) → complex). " +
			"∀n:num.",
		Hypotheses: []string{
			"nf_host(F)",
			"nf_character(F, ρ)",
			"finite_hecke(F, ψ)",
			"∀E:field_ops(complex). " +
				"    nf_extension(F, E) ∧ nf_matchable(E, nf_restrict_char(E, ρ)) ⇒ " +
				"    nf_match(E, nf_restrict_char(E, nf_char_power(F, ρ, n)), nf_hecke_pull(F, E, ψ))",
		},
		Conclusion: "nf_match(F, nf_char_power(F, ρ, n), ψ)",
	},
		"Use the single-place cyclotomic test at each common good place. Uniqueness "+
			"identifies the two matches over the test field. Evaluate the cyclotomic "+
			"match there and use residue degree one to descend the uniformizer value."),
})}

var FaithfulMatch = faithfulMatchThm{family.Add(registry.ProofEntry{
	Name:    "FaithfulMatch",
	Key:     "prop_adb568b45fc27bd0",
	Reading: "A unique finite Hecke character matches χ and generates its norm annihilator.",
	Deps: []registry.EntryLike{
		norm_index_bounds.NormAnnihilator,
		FrobeniusDescent,
		norm_index_bounds.MatchUniqueness,
	},
	Build: family.Card(Statement{
		Binders: "∀F:field_ops(complex). ∀ρ:(permutation(complex) → complex).",
		Hypotheses: []string{
			"nf_host(F)",
			"nf_character(F, ρ)",
		},
		Conclusion: "∃ψ:(prod(set(complex) → complex, (complex → complex) → complex) → complex). " +
			"    nf_match(F, ρ, ψ) ∧ " +
			"    (∀η:(prod(set(complex) → complex, (complex → complex) → complex) → complex). " +
			"        nf_match(F, ρ, η) ⇒ η = ψ) ∧ " +
			"    nf_ann(F, ρ) = " +
			"    {η:prod(set(complex) → complex, (complex → complex) → complex) → complex | " +
			"        ∃n:num. " +
			"            η = " +
			"            λx:prod(set(complex) → complex, (complex → complex) → complex). " +
			"                COND(x ∈ idele_carrier(F), " +
			"                    monoid_pow(complex_mul, complex_of_real(&1), ψ(x), n), " +
			"                    &0)}",
	},
		"Send each annihilator element to its matching power of χ by uniform "+
			"exponent descent. Uniqueness gives injectivity and equal orders give "+
			"surjectivity. The preimage of χ has an open kernel over the original field."),
})}

var UnramifiedMatch = unramifiedMatchThm{family.Add(registry.ProofEntry{
	Name: "UnramifiedMatch",
	Key:  "prop_1bae5c1a28d43946",
	Reading: "At every finite place where χ is trivial on inertia, its matching ψ is " +
		"unramified and its value on every uniformizer equals the Frobenius value of χ.",
	Deps: []registry.EntryLike{
		FaithfulMatch,
		SinglePlaceTest,
		CyclotomicLaw,
		norm_index_bounds.MatchBaseChange,
		norm_index_bounds.MatchUniqueness,
		completion_product.LocalNormOrder,
		norm_index_bounds.FiniteGaloisLevels,
		local_field_extension.CompletionDegree,
		local_decomposition_group.DecompositionAction,
	},
	Build: family.Card(Statement{
		Binders: "∀F:field_ops(complex). " +
			"∀ρ:(permutation(complex) → complex). " +
			"∀ψ:(prod(set(complex) → complex, (complex → complex) → complex) → complex). " +
			"∀P:set(complex).",
		Hypotheses: []string{
			"nf_host(F)",
			"nf_match(F, ρ, ψ)",
			"nf_good_character(F, ρ, P)",
		},
		Conclusion: "hecke_unramified(F, ψ, P) ∧ " +
			"(∀a:complex. " +
			"    a ∈ field_units(adic_field(F, P)).carrier ∧ adic_order(F, P, a) = int_of_num(1) ⇒ " +
			"    ψ(idele_place(F, P, a)) = nf_character_value(F, ρ, P))",
	},
		"In the single-place test the characters agree on inertia and a Frobenius lift, giving "+
			"local degree one. Uniqueness identifies the pullback with the cyclotomic match. "+
			"Descend unit triviality and the uniformizer value through the local norm isomorphism."),
})}

var CyclicReciprocity = cyclicReciprocityThm{family.Add(registry.ProofEntry{
	Name: "CyclicReciprocity",
	Key:  "prop_2aa9c773cfadea9a",
	Reading: "Cyclic reciprocity gives a surjection from the idèle class " +
		"group to Gal(E/F) with class norm kernel. It factors through one ray " +
		"quotient and sends unramified uniformizers to arithmetic Frobenius.",
	Deps: []registry.EntryLike{
		idele_class.RayClass,
		idele_class.FiniteHecke,
		norm_index_bounds.NormAnnihilator,
		FaithfulMatch,
		UnramifiedMatch,
		group_character.CyclicCharacter,
	},
	Build: family.Card(Statement{
		Binders: "∀F E:field_ops(complex).",
		Hypotheses: []string{
			"nf_cyclic(F, E)",
		},
		Conclusion: "∃u:(prod(set(complex) → complex, (complex → complex) → complex) → " +
			"        permutation(complex)). " +
			"∃T:(set(complex) → num). " +
			"    cyclic_artin(F, E, u) ∧ " +
			"    finite(fun_support(0, T)) ∧ " +
			"    idele_ray(F, T) ⊆ group_kernel(nf_relative_group(F, E).one, idele_carrier(F), u)",
	},
		"Choose a faithful χ and its matching ψ. Both have image μ_n, so compose ψ with the "+
			"inverse of χ on that image. The norm annihilator identifies the kernel and the unramified "+
			"comparison gives every good local value. The open kernel supplies a fixed modulus."),
})}

var CyclicCharacters = cyclicCharactersThm{family.Add(registry.ProofEntry{
	Name: "CyclicCharacters",
	Key:  "prop_bce30cabd21be9b5",
	Reading: "Every character of a cyclic Galois group pulls back to a finite Hecke " +
		"character with matching unramified Euler values and the same triviality status.",
	Deps: []registry.EntryLike{
		CyclicReciprocity,
		idele_class.FiniteHecke,
		UnramifiedMatch,
	},
	Build: family.Card(Statement{
		Binders: "∀F E:field_ops(complex). " +
			"∀u:(prod(set(complex) → complex, (complex → complex) → complex) → permutation(complex)). " +
			"∀ρ:(permutation(complex) → complex).",
		Hypotheses: []string{
			"nf_cyclic(F, E)",
			"cyclic_artin(F, E, u)",
			"group_character(nf_relative_group(F, E), ρ)",
		},
		Conclusion: "∃ψ:(prod(set(complex) → complex, (complex → complex) → complex) → complex). " +
			"    finite_hecke(F, ψ) ∧ " +
			"    (∀x:prod(set(complex) → complex, (complex → complex) → complex). " +
			"        x ∈ idele_carrier(F) ⇒ ψ(x) = ρ(u(x))) ∧ " +
			"    (hecke_trivial(F, ψ) ⇔ " +
			"        ∀g:permutation(complex). g ∈ nf_relative_group(F, E).carrier ⇒ ρ(g) = &1) ∧ " +
			"    (∀P W:set(complex). ∀g:permutation(complex). " +
			"        nf_prime(F, P) ∧ " +
			"        W ∈ nf_fibre(F, E, P) ∧ " +
			"        nf_rel_e(F, E, P, W) = 1 ∧ " +
			"        nf_frobenius(F, E, P, W, g) ⇒ " +
			"        hecke_value(F, ψ, P) = ρ(g))",
	},
		"Compose with cyclic reciprocity. Surjectivity detects triviality "+
			"and the uniformizer formula gives the values. For a nonfaithful "+
			"character one may first pass to the fixed field of its kernel."),
})}
