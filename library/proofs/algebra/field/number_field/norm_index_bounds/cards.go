package norm_index_bounds

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/dedekind_zeta"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/hecke_analysis"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/idele_class"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/local_fields"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/local_norm_index"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_places"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/s_unit_lattice"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/separable_closure"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/separable_trace_norm"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/herbrand_quotient"
	"github.com/euc-ai/xugo/library/proofs/complex/group_character"
	"github.com/euc-ai/xugo/library/registry"
)

var FiniteGaloisLevels = finiteGaloisLevelsThm{family.Add(registry.ProofEntry{
	Name: "FiniteGaloisLevels",
	Key:  "prop_3bf52047ccfb77eb",
	Reading: "Absolute Galois restriction surjects onto every finite Galois level. Finitely " +
		"many fields and finite characters admit a common finite normal level in the fixed host.",
	Deps: []registry.EntryLike{
		number_field_places.FieldHost,
		separable_closure.FiniteLevelQuotient,
		separable_closure.FiniteLevelsDirected,
		separable_closure.AbsoluteGaloisRestriction,
		separable_closure.SeparableClosureIntermediate,
		separable_closure.SeparableClosureUnion,
	},
	Build: family.Card(Statement{
		Binders: "∀F E:field_ops(complex). ∀T:set(field_ops(complex)).",
		Hypotheses: []string{
			"nf_extension(F, E)",
			"galois_over(E, F.carrier, E.carrier)",
			"finite(T)",
			"∀L:field_ops(complex). L ∈ T ⇒ nf_host(L)",
		},
		Conclusion: "image(permutation_restrict(E.carrier), nf_absolute(F).carrier) = " +
			"nf_relative_group(F, E).carrier ∧ " +
			"(∃K:field_ops(complex). " +
			"    nf_galois(K) ∧ " +
			"    E.carrier ⊆ K.carrier ∧ " +
			"    (∀L:field_ops(complex). L ∈ T ⇒ L.carrier ⊆ K.carrier)) ∧ " +
			"(∀X:set(permutation(complex) → complex). " +
			"    finite(X) ∧ (∀ρ:(permutation(complex) → complex). ρ ∈ X ⇒ nf_character(F, ρ)) ⇒ " +
			"    ∃M:field_ops(complex). " +
			"        nf_galois(M) ∧ " +
			"        E.carrier ⊆ M.carrier ∧ " +
			"        (∀L:field_ops(complex). L ∈ T ⇒ L.carrier ⊆ M.carrier) ∧ " +
			"        (∀ρ:(permutation(complex) → complex). " +
			"            ρ ∈ X ⇒ " +
			"            ∃χ:(permutation(complex) → complex). " +
			"                group_character(nf_relative_group(F, M), χ) ∧ " +
			"                (∀g:permutation(complex). " +
			"                    g ∈ nf_absolute(F).carrier ⇒ ρ(g) = χ(permutation_restrict(M.carrier, g)))))",
	},
		"H47 · §3 · Arith/CFT/BaseChange. Finite base extensions in characteristic "+
			"zero share the same separable closure. Take a joint normal closure and "+
			"express the restrictions through its finite quotients. Check decomposition "+
			"and inertia at the selected places before passing to a common level."),
})}

var NormLower = normLowerThm{family.Add(registry.ProofEntry{
	Name: "NormLower",
	Key:  "prop_9c171ccac5033763",
	Reading: "For every finite cyclic extension, including the trivial extension, the " +
		"idèle class norm subgroup is open and its index is at least the extension degree.",
	Deps: []registry.EntryLike{
		idele_class.IdeleNormQuotient,
		idele_class.RayClass,
		local_norm_index.LocalNorm,
		s_unit_lattice.HerbrandSUnits,
		herbrand_quotient.HerbrandQuotient,
	},
	Build: family.Card(Statement{
		Binders: "∀F E:field_ops(complex).",
		Hypotheses: []string{
			"nf_cyclic(F, E)",
		},
		Conclusion: "(∃T:(set(complex) → num). " +
			"    finite(fun_support(0, T)) ∧ idele_ray(F, T) ⊆ idele_norm_group(F, E)) ∧ " +
			"extension_degree(E, F.carrier, E.carrier) ≤ " +
			"card(left_cosets(idele_group(F).mul, idele_carrier(F), idele_norm_group(F, E)))",
	},
		"H14 · §3 · Arith/CFT/Lower. Start with the ramified and infinite places and "+
			"enlarge the set to kill the ideal classes. Compare local norm quotients with "+
			"S-units in an exact sequence and keep the residual factor for the lower "+
			"bound. Combine local openness with unit surjectivity almost everywhere."),
})}

var MatchBaseChange = matchBaseChangeThm{family.Add(registry.ProofEntry{
	Name: "MatchBaseChange",
	Key:  "prop_9d0e597b2091ee36",
	Reading: "Matching at almost all unramified places is preserved " +
		"by powers, products, quotients and finite base change.",
	Deps: []registry.EntryLike{
		idele_class.IdeleNormQuotient,
		idele_class.FiniteHecke,
		number_field_places.FrobeniusWeight,
		number_field_places.FieldHost,
		FiniteGaloisLevels,
		local_fields.LocalGlobalDecomposition,
		local_fields.DecompositionAction,
		separable_trace_norm.TraceNormTransport,
	},
	Build: family.Card(Statement{
		Binders: "∀F:field_ops(complex). " +
			"∀ρ:(permutation(complex) → complex). " +
			"∀ψ:(prod(set(complex) → complex, (complex → complex) → complex) → complex). " +
			"∀E:field_ops(complex). " +
			"∀n:num.",
		Hypotheses: []string{
			"nf_host(F)",
			"nf_match(F, ρ, ψ)",
			"nf_extension(F, E)",
		},
		Conclusion: "nf_match(E, nf_restrict_char(E, ρ), nf_hecke_pull(F, E, ψ)) ∧ " +
			"nf_match(F, " +
			"    nf_char_power(F, ρ, n), " +
			"    λx:prod(set(complex) → complex, (complex → complex) → complex). " +
			"        COND(x ∈ idele_carrier(F), " +
			"            monoid_pow(complex_mul, complex_of_real(&1), ψ(x), n), " +
			"            &0)) ∧ " +
			"(∀σ:(permutation(complex) → complex). " +
			"∀η:(prod(set(complex) → complex, (complex → complex) → complex) → complex). " +
			"    nf_match(F, σ, η) ⇒ " +
			"    nf_match(F, " +
			"        λg:permutation(complex). ρ(g) * σ(g), " +
			"        λx:prod(set(complex) → complex, (complex → complex) → complex). ψ(x) * η(x)) ∧ " +
			"    nf_match(F, " +
			"        λg:permutation(complex). ρ(g) / σ(g), " +
			"        λx:prod(set(complex) → complex, (complex → complex) → complex). ψ(x) / η(x)))",
	},
		"H22 · §3 · Arith/CFT/BaseChange. At common good places compare Frobenius "+
			"powers with norms of uniformizers using relative residue degree. Restrict "+
			"the Galois character and pull the Hecke character back by idèle norm. "+
			"Compose along towers and keep the arithmetic Frobenius convention throughout."),
})}

var MatchUniqueness = matchUniquenessThm{family.Add(registry.ProofEntry{
	Name: "MatchUniqueness",
	Key:  "prop_9abdf9c9e995c54e",
	Reading: "Either member of a matching pair uniquely determines " +
		"the other, and the two character images have the same order.",
	Deps: []registry.EntryLike{
		idele_class.RayClass,
		NormLower,
		MatchBaseChange,
	},
	Build: family.Card(Statement{
		Binders: "∀F:field_ops(complex). " +
			"∀ρ:(permutation(complex) → complex). " +
			"∀ψ:(prod(set(complex) → complex, (complex → complex) → complex) → complex).",
		Hypotheses: []string{
			"nf_host(F)",
			"nf_match(F, ρ, ψ)",
		},
		Conclusion: "(∀η:(prod(set(complex) → complex, (complex → complex) → complex) → complex). " +
			"    nf_match(F, ρ, η) ⇒ η = ψ) ∧ " +
			"(∀σ:(permutation(complex) → complex). nf_match(F, σ, ψ) ⇒ σ = ρ) ∧ " +
			"card(image(ρ, nf_absolute(F).carrier)) = card(image(ψ, idele_carrier(F)))",
	},
		"H33 · §3 · Arith/CFT/NormCharacter. Divide to reduce to triviality. Use the open-kernel "+
			"criterion on the Hecke side. On the Galois side almost-everywhere splitting puts almost all "+
			"uniformizers in the norm image. The ray criterion and the lower index bound force degree one."),
})}

var NormUpper = normUpperThm{family.Add(registry.ProofEntry{
	Name: "NormUpper",
	Key:  "prop_3524dd0a86942c64",
	Reading: "For a finite cyclic extension the idèle class norm " +
		"quotient is finite of order at most the extension degree.",
	Deps: []registry.EntryLike{
		local_norm_index.LocalNorm,
		hecke_analysis.BoundaryNonzero,
		idele_class.RayClass,
		idele_class.FiniteHecke,
		dedekind_zeta.DedekindContinuation,
		local_fields.CompletionDegree,
		hecke_analysis.PrimeSeries,
		hecke_analysis.HeckeEuler,
		hecke_analysis.HeckeContinue,
		group_character.CharacterSecondOrthogonality,
	},
	Build: family.Card(Statement{
		Binders: "∀F E:field_ops(complex).",
		Hypotheses: []string{
			"nf_cyclic(F, E)",
		},
		Conclusion: "finite(left_cosets(idele_group(F).mul, idele_carrier(F), idele_norm_group(F, E))) ∧ " +
			"card(left_cosets(idele_group(F).mul, idele_carrier(F), idele_norm_group(F, E))) ≤ " +
			"extension_degree(E, F.carrier, E.carrier)",
	},
		"H15 · §3 · Arith/CFT/SpecUpper. Pass to a finite ray quotient of order h. "+
			"Character orthogonality gives residue 1/h for its identity class. At "+
			"completely split places every uniformizer is a norm and degree-one primes "+
			"upstairs occur d times. Higher degrees and bad places contribute no residue. "+
			"Multiply by s−1 and approach one from the right to obtain 1/d ≤ 1/h."),
})}

var NormAnnihilator = normAnnihilatorThm{family.Add(registry.ProofEntry{
	Name: "NormAnnihilator",
	Key:  "prop_dac71df552bc15b4",
	Reading: "The norm annihilator of χ has order ord χ. Norm pullback preserves annihilation under " +
		"base change, and where the restricted character has a match, the match generates its annihilator.",
	Deps: []registry.EntryLike{
		idele_class.IdeleNormQuotient,
		idele_class.FiniteHecke,
		local_norm_index.LocalNorm,
		NormLower,
		NormUpper,
		MatchBaseChange,
		MatchUniqueness,
		group_character.CharacterCount,
	},
	Build: family.Card(Statement{
		Binders: "∀F:field_ops(complex). ∀ρ:(permutation(complex) → complex).",
		Hypotheses: []string{
			"nf_host(F)",
			"nf_character(F, ρ)",
		},
		Conclusion: "nf_cyclic(F, nf_kernel_field(F, ρ)) ∧ " +
			"finite(nf_ann(F, ρ)) ∧ " +
			"card(nf_ann(F, ρ)) = card(image(ρ, nf_absolute(F).carrier)) ∧ " +
			"(∀ψ:(prod(set(complex) → complex, (complex → complex) → complex) → complex). " +
			"∀E:field_ops(complex). " +
			"    ψ ∈ nf_ann(F, ρ) ∧ nf_extension(F, E) ⇒ " +
			"    nf_hecke_pull(F, E, ψ) ∈ nf_ann(E, nf_restrict_char(E, ρ)) ∧ " +
			"    (nf_matchable(E, nf_restrict_char(E, ρ)) ⇒ " +
			"        ∃n:num. " +
			"            nf_match(E, nf_restrict_char(E, nf_char_power(F, ρ, n)), nf_hecke_pull(F, E, ψ))))",
	},
		"H34 · §3 · Arith/CFT/NormCharacter. The kernel field becomes its compositum with the new "+
			"base. Tower norms preserve annihilation. A matching character pulled back to the kernel field "+
			"is trivial by uniqueness. Compare orders using both norm index bounds, including order one."),
})}
