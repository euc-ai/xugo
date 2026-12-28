package witt_evaluation

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_places/galois_primes"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/valuation_tilt"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/witt_vectors"
	"github.com/euc-ai/xugo/library/registry"
)

var WittEvaluationLifts = wittEvaluationLiftsThm{family.Add(registry.ProofEntry{
	Name: "WittEvaluationLifts",
	Key:  "prop_299689b1ee343c3e",
	Reading: "The evaluation of precision L at shift s is computed from any lifts: if u(i) " +
		"lifts to the valuation ring the p^s-th power of coordinate L−1 of the i-th Witt coordinate " +
		"of a, for i < L, the value is the residue modulo p^L of the ghost component of index L−1 " +
		"of u. The Witt coordinates of a, not the digits of an expansion in powers of p, are read.",
	Deps: []registry.EntryLike{
		witt_vectors.WittGhostCongruent,
		valuation_tilt.AlgebraicValuationPowers,
	},
	Build: family.Card(Statement{
		Binders: "∀p:num. ∀O:set(complex). ∀s L:num. ∀a:(num → num → set(complex)). ∀u:(num → complex).",
		Hypotheses: []string{
			"algebraic_valuation_ring(p, O)",
			"0 < L",
			"a ∈ tilt_witt_ring(p, O).carrier",
			"∀i:num. " +
				"    i < L ⇒ " +
				"    u(i) ∈ O ∧ " +
				"    place_residue(p, O, 1, u(i)) = " +
				"    monoid_pow(place_quotient(p, O, 1).mul, place_quotient(p, O, 1).one, a(i, L - 1), p ^ s)",
		},
		Conclusion: "witt_evaluation(p, O, s, L, a) = " +
			"place_residue(p, O, L, witt_ghost(restrict_ring(complex_ring, O), p, L - 1, u))",
	},
		"The lifts chosen in the definition exist because the residue map is onto, and "+
			"they agree with the u(i) modulo p for i < L. By witt_vectors.WittGhostCongruent "+
			"in the valuation ring the two ghost components of index L − 1 agree modulo p^L."),
})}

var WittEvaluationTeichmuller = wittEvaluationTeichmullerThm{family.Add(registry.ProofEntry{
	Name: "WittEvaluationTeichmuller",
	Key:  "prop_e66ff8019a651911",
	Reading: "On the Teichmüller representative of an element z of the tilt the evaluation of " +
		"precision L at shift s is the residue modulo p^L of the p^(L−1)-th power of any lift of the " +
		"p^s-th power of coordinate L−1 of z: the multiplicative representative of z at that precision.",
	Deps: []registry.EntryLike{
		WittEvaluationLifts,
		valuation_tilt.AlgebraicValuationPowers,
	},
	Build: family.Card(Statement{
		Binders: "∀p:num. ∀O:set(complex). ∀s L:num. ∀z:(num → set(complex)). ∀u:complex.",
		Hypotheses: []string{
			"algebraic_valuation_ring(p, O)",
			"0 < L",
			"z ∈ tilt_ring(p, O).carrier",
			"u ∈ O",
			"place_residue(p, O, 1, u) = " +
				"monoid_pow(place_quotient(p, O, 1).mul, place_quotient(p, O, 1).one, z(L - 1), p ^ s)",
		},
		Conclusion: "witt_evaluation(p, O, s, L, witt_teichmuller(tilt_ring(p, O), z)) = " +
			"place_residue(p, O, L, monoid_pow(complex_mul, &1, u, p ^ (L - 1)))",
	},
		"Apply WittEvaluationLifts with the lift u at index zero and the lift zero at the other "+
			"indices. The ghost component of a vector supported at index zero is the power of its entry."),
})}

var WittEvaluationHomomorphism = wittEvaluationHomomorphismThm{family.Add(registry.ProofEntry{
	Name: "WittEvaluationHomomorphism",
	Key:  "prop_672bb85cf2744408",
	Reading: "At every precision L ≥ 1 and shift s the evaluation is a ring homomorphism " +
		"from the Witt vectors of the tilt to the residues modulo p^L. It reads only the first " +
		"L Witt coordinates, so it is also a ring homomorphism on the vectors of length L.",
	Deps: []registry.EntryLike{
		WittEvaluationLifts,
		witt_vectors.WittGhostHomomorphism,
		witt_vectors.WittFunctorial,
		witt_vectors.WittTruncation,
		valuation_tilt.TiltRingPerfect,
		valuation_tilt.AlgebraicValuationPowers,
	},
	Build: family.Card(Statement{
		Binders: "∀p:num. ∀O:set(complex). ∀s L:num.",
		Hypotheses: []string{
			"algebraic_valuation_ring(p, O)",
			"0 < L",
		},
		Conclusion: "ring_homomorphism(tilt_witt_ring(p, O), " +
			"    place_quotient(p, O, L), " +
			"    witt_evaluation(p, O, s, L)) ∧ " +
			"ring_homomorphism(tilt_witt_level(p, O, L), " +
			"    place_quotient(p, O, L), " +
			"    witt_evaluation(p, O, s, L)) ∧ " +
			"(∀a:(num → num → set(complex)). " +
			"    a ∈ tilt_witt_ring(p, O).carrier ⇒ " +
			"    witt_evaluation(p, O, s, L, witt_truncate(tilt_ring(p, O), L, a)) = " +
			"    witt_evaluation(p, O, s, L, a))",
	},
		"Lift the coordinates of two vectors and apply the universal sum and product polynomials "+
			"to the lifts in the valuation ring, where the ghost component of index L − 1 is additive "+
			"and multiplicative. The results lift the coordinates of the sum and the product modulo "+
			"p, because the p^s-th power map and the projection to coordinate L − 1 are ring "+
			"homomorphisms of the tilt, so WittEvaluationLifts identifies the two sides. Additivity "+
			"comes from the ghost component, never from the multiplicativity of the single terms."),
})}

var WittEvaluationReduction = wittEvaluationReductionThm{family.Add(registry.ProofEntry{
	Name: "WittEvaluationReduction",
	Key:  "prop_17de00056df2b00c",
	Reading: "The evaluations are compatible with reduction of precision: " +
		"the residue class modulo p^(L+1) that the evaluation of precision " +
		"L+1 gives is contained in the class modulo p^L of precision L.",
	Deps: []registry.EntryLike{
		WittEvaluationLifts,
		valuation_tilt.AlgebraicValuationPowers,
	},
	Build: family.Card(Statement{
		Binders: "∀p:num. ∀O:set(complex). ∀s L:num. ∀a:(num → num → set(complex)).",
		Hypotheses: []string{
			"algebraic_valuation_ring(p, O)",
			"a ∈ tilt_witt_ring(p, O).carrier",
		},
		Conclusion: "witt_evaluation(p, O, s, L + 1, a) ⊆ witt_evaluation(p, O, s, L, a)",
	},
		"Lifts of the coordinates of index L raised to the p-th power are lifts of "+
			"the coordinates of index L − 1. With them the ghost component of index L "+
			"exceeds the one of index L − 1 by p^L times a lift, so the two classes "+
			"are nested. At L = 0 the larger class is the whole valuation ring."),
})}

var WittEvaluationOnto = wittEvaluationOntoThm{family.Add(registry.ProofEntry{
	Name: "WittEvaluationOnto",
	Key:  "prop_d38e873c63177cea",
	Reading: "At every precision and shift the evaluation maps " +
		"the Witt vectors of the tilt onto the residues modulo p^L.",
	Deps: []registry.EntryLike{
		WittEvaluationTeichmuller,
		valuation_tilt.AlgebraicValuationRoots,
		valuation_tilt.TiltRingPerfect,
		valuation_tilt.AlgebraicValuationPowers,
	},
	Build: family.Card(Statement{
		Binders: "∀p:num. ∀O:set(complex). ∀s L:num.",
		Hypotheses: []string{
			"algebraic_valuation_ring(p, O)",
			"0 < L",
		},
		Conclusion: "image(witt_evaluation(p, O, s, L), tilt_witt_ring(p, O).carrier) = " +
			"place_quotient(p, O, L).carrier",
	},
		"For an element of the valuation ring take a compatible sequence of p-power "+
			"roots, the element of the tilt formed by their residues, and that element "+
			"with its first s coordinates dropped. By WittEvaluationTeichmuller its "+
			"Teichmüller representative evaluates to the residue of the element."),
})}

var WittXiResidue = wittXiResidueThm{family.Add(registry.ProofEntry{
	Name: "WittXiResidue",
	Key:  "prop_e51f805e3f5acbfb",
	Reading: "The element ξ_s = [ϖ_s] − p of the Witt vectors of the tilt, where ϖ is " +
		"a compatible system of p-power roots of p and ϖ_s drops its first s coordinates, " +
		"has Witt coordinate zero equal to ϖ_s, an element of the tilt of value log p / p^s.",
	Deps: []registry.EntryLike{
		valuation_tilt.AlgebraicValuationRoots,
		valuation_tilt.TiltValueStable,
		valuation_tilt.TiltRingPerfect,
		witt_vectors.WittGhostHomomorphism,
	},
	Build: family.Card(Statement{
		Binders: "∀p:num. ∀O:set(complex). ∀s:num.",
		Hypotheses: []string{
			"algebraic_valuation_ring(p, O)",
		},
		Conclusion: "witt_xi(p, O, s) ∈ tilt_witt_ring(p, O).carrier ∧ " +
			"(λn:num. tilt_prime_root(p, O, n + s)) ∈ tilt_ring(p, O).carrier ∧ " +
			"witt_xi(p, O, s, 0) = (λn:num. tilt_prime_root(p, O, n + s)) ∧ " +
			"tilt_value(p, O, λn:num. tilt_prime_root(p, O, n + s)) = log(&p) / &p ^ s",
	},
		"A compatible sequence of p-power roots of p exists in the valuation ring, so the "+
			"choice that defines the root system is met. Coordinate zero is a ring homomorphism "+
			"to the tilt, which has characteristic p, so it kills p and keeps the Teichmüller "+
			"entry. The term of index n + s of the roots has value log p / p^(n+s), below log p "+
			"once n + s is positive, and valuation_tilt.TiltValueStable reads the value."),
})}

var WittEvaluationKernel = wittEvaluationKernelThm{family.Add(registry.ProofEntry{
	Name: "WittEvaluationKernel",
	Key:  "prop_7c8b7d5c4a469b3",
	Reading: "The kernel of the evaluation of precision L at shift s is generated " +
		"by ξ_s and p^L: on the vectors of length L it is the principal ideal of ξ_s.",
	Deps: []registry.EntryLike{
		WittEvaluationHomomorphism,
		WittEvaluationReduction,
		WittEvaluationTeichmuller,
		WittXiResidue,
		valuation_tilt.TiltCoordinateZero,
		valuation_tilt.TiltDivides,
		witt_vectors.WittPerfectPowers,
	},
	Build: family.Card(Statement{
		Binders: "∀p:num. ∀O:set(complex). ∀s L:num. ∀a:(num → num → set(complex)).",
		Hypotheses: []string{
			"algebraic_valuation_ring(p, O)",
			"0 < L",
			"a ∈ tilt_witt_ring(p, O).carrier",
		},
		Conclusion: "witt_evaluation(p, O, s, L, a) = place_quotient(p, O, L).zero ⇔ " +
			"(∃b c:(num → num → set(complex)). " +
			"    b ∈ tilt_witt_ring(p, O).carrier ∧ " +
			"    c ∈ tilt_witt_ring(p, O).carrier ∧ " +
			"    a = " +
			"    tilt_witt_ring(p, O).add(tilt_witt_ring(p, O).mul(witt_xi(p, O, s), b), " +
			"        tilt_witt_ring(p, O).mul(integer_map(tilt_witt_ring(p, O), int_of_num(p ^ L)), c)))",
	},
		"The evaluation kills ξ_s, the Teichmüller term evaluating to p. Conversely induct "+
			"on L. At precision one the evaluation vanishes exactly when Witt coordinate zero "+
			"of a is zero or has value at least log p / p^s, that is when it is a multiple of "+
			"coordinate zero of ξ_s, so a is ξ_s b + p d. Then p times the evaluation of d "+
			"vanishes at precision L, so the evaluation of d vanishes at precision L − 1 by "+
			"WittEvaluationReduction, and the induction hypothesis applies to d."),
})}

var WittXiRegular = wittXiRegularThm{family.Add(registry.ProofEntry{
	Name: "WittXiRegular",
	Key:  "prop_3eb2583a0df129c",
	Reading: "Multiplication by ξ_s is injective on the Witt vectors of the " +
		"tilt modulo p^L, for every L: if ξ_s a is divisible by p^L then so is a.",
	Deps: []registry.EntryLike{
		WittXiResidue,
		valuation_tilt.TiltIntegralDomain,
		valuation_tilt.TiltRingPerfect,
		witt_vectors.WittPerfectPowers,
		witt_vectors.WittGhostHomomorphism,
	},
	Build: family.Card(Statement{
		Binders: "∀p:num. ∀O:set(complex). ∀s L:num. ∀a b:(num → num → set(complex)).",
		Hypotheses: []string{
			"algebraic_valuation_ring(p, O)",
			"a ∈ tilt_witt_ring(p, O).carrier",
			"b ∈ tilt_witt_ring(p, O).carrier",
			"tilt_witt_ring(p, O).mul(witt_xi(p, O, s), a) = " +
				"tilt_witt_ring(p, O).mul(integer_map(tilt_witt_ring(p, O), int_of_num(p ^ L)), b)",
		},
		Conclusion: "∃c:(num → num → set(complex)). " +
			"    c ∈ tilt_witt_ring(p, O).carrier ∧ " +
			"    a = tilt_witt_ring(p, O).mul(integer_map(tilt_witt_ring(p, O), int_of_num(p ^ L)), c)",
	},
		"Induct on L. Coordinate zero of the product is the product of the coordinates zero, and that "+
			"of ξ_s is nonzero in the integral domain, so coordinate zero of a vanishes and a is p times "+
			"a vector by witt_vectors.WittPerfectPowers. Cancel p, which is injective, and continue."),
})}

var CompletionValueStable = completionValueStableThm{family.Add(registry.ProofEntry{
	Name: "CompletionValueStable",
	Key:  "prop_73b5d62d4c1e6c67",
	Reading: "For a compatible sequence of residues, a lift u of a nonzero term of " +
		"index L has value below L log p, the next term is nonzero too, and the value of " +
		"the lift is the same for every such L and lift: it is the value of the sequence.",
	Deps: []registry.EntryLike{
		valuation_tilt.AlgebraicValuationLaws,
		valuation_tilt.AlgebraicValuationPowers,
	},
	Build: family.Card(Statement{
		Binders: "∀p:num. ∀O:set(complex). ∀c:(num → set(complex)). ∀L:num. ∀u:complex.",
		Hypotheses: []string{
			"algebraic_valuation_ring(p, O)",
			"c ∈ place_completion(p, O).carrier",
			"u ∈ O",
			"c(L) = place_residue(p, O, L, u)",
			"c(L) ≠ place_quotient(p, O, L).zero",
		},
		Conclusion: "c(L + 1) ≠ place_quotient(p, O, L + 1).zero ∧ " +
			"place_value(p, O, u) < &L * log(&p) ∧ " +
			"completion_value(p, O, c) = place_value(p, O, u)",
	},
		"A lift of a nonzero residue modulo p^L has value below L log p, and a lift of a deeper "+
			"term differs from it by a multiple of p^L, hence has the same value and is not a multiple "+
			"of a higher power. All the candidates in the choice that defines the value agree."),
})}

var CompletionEmbedding = completionEmbeddingThm{family.Add(registry.ProofEntry{
	Name: "CompletionEmbedding",
	Key:  "prop_788e33070623f728",
	Reading: "The residues of an element of the valuation ring at all precisions form a " +
		"compatible sequence, the map so defined is a ring homomorphism into the ring of compatible " +
		"sequences, and on a nonzero element the sequence is nonzero with the value of the element.",
	Deps: []registry.EntryLike{
		CompletionValueStable,
		valuation_tilt.AlgebraicValuationPowers,
		valuation_tilt.AlgebraicValuationLaws,
	},
	Build: family.Card(Statement{
		Binders: "∀p:num. ∀O:set(complex). ∀x:complex.",
		Hypotheses: []string{
			"algebraic_valuation_ring(p, O)",
			"x ∈ O",
		},
		Conclusion: "ring_homomorphism(restrict_ring(complex_ring, O), " +
			"    place_completion(p, O), " +
			"    λy:complex. λL:num. place_residue(p, O, L, y)) ∧ " +
			"(x ≠ &0 ⇒ " +
			"    (λL:num. place_residue(p, O, L, x)) ≠ place_completion(p, O).zero ∧ " +
			"    completion_value(p, O, λL:num. place_residue(p, O, L, x)) = place_value(p, O, x))",
	},
		"The class modulo p^(L+1) of an element is contained in its class modulo p^L, and the "+
			"residue maps are ring homomorphisms at every precision. A nonzero element is not a multiple "+
			"of p^L once L log p exceeds its value, and CompletionValueStable reads the value there."),
})}

var CompletionValuation = completionValuationThm{family.Add(registry.ProofEntry{
	Name: "CompletionValuation",
	Key:  "prop_88d83705fb62ca14",
	Reading: "The value on the ring of compatible sequences of residues is a valuation: " +
		"on nonzero sequences it is nonnegative, additive on products, which are nonzero, " +
		"and at least the minimum on a nonzero sum. It vanishes exactly on the units.",
	Deps: []registry.EntryLike{
		CompletionValueStable,
		valuation_tilt.AlgebraicValuationLaws,
		valuation_tilt.AlgebraicValuationPowers,
	},
	Build: family.Card(Statement{
		Binders: "∀p:num. ∀O:set(complex). ∀c d:(num → set(complex)).",
		Hypotheses: []string{
			"algebraic_valuation_ring(p, O)",
			"c ∈ place_completion(p, O).carrier",
			"d ∈ place_completion(p, O).carrier",
			"c ≠ place_completion(p, O).zero",
			"d ≠ place_completion(p, O).zero",
		},
		Conclusion: "place_completion(p, O).mul(c, d) ≠ place_completion(p, O).zero ∧ " +
			"completion_value(p, O, place_completion(p, O).mul(c, d)) = " +
			"completion_value(p, O, c) + completion_value(p, O, d) ∧ " +
			"(place_completion(p, O).add(c, d) ≠ place_completion(p, O).zero ⇒ " +
			"    min(completion_value(p, O, c), completion_value(p, O, d)) ≤ " +
			"    completion_value(p, O, place_completion(p, O).add(c, d))) ∧ " +
			"&0 ≤ completion_value(p, O, c) ∧ " +
			"(completion_value(p, O, c) = &0 ⇔ ring_unit(place_completion(p, O), c))",
	},
		"Read both values at one precision L with L log p above the sum of the two values. The "+
			"product of the lifts lifts the term of the product and is not a multiple of p^L, and the sum "+
			"of the lifts lifts the term of the sum. Apply valuation_tilt.AlgebraicValuationLaws to the "+
			"lifts. A sequence of value zero has unit lifts, whose inverses give the inverse term by term."),
})}

var PlaceCompletionDomain = placeCompletionDomainThm{family.Add(registry.ProofEntry{
	Name: "PlaceCompletionDomain",
	Key:  "prop_40681cc7c661cd47",
	Reading: "The ring of compatible sequences of residues modulo the powers of " +
		"p of a valuation ring of the algebraic numbers above p is an integral domain.",
	Deps: []registry.EntryLike{
		CompletionValuation,
		CompletionEmbedding,
		valuation_tilt.AlgebraicValuationPowers,
	},
	Build: family.Card(Statement{
		Binders: "∀p:num. ∀O:set(complex).",
		Hypotheses: []string{
			"algebraic_valuation_ring(p, O)",
		},
		Conclusion: "integral_domain_on(place_completion(p, O))",
	},
		"The ring axioms hold term by term in the residue rings, and the compatible sequences are closed "+
			"under the operations because reduction of precision is a ring homomorphism. The product of two "+
			"nonzero sequences is nonzero by CompletionValuation, and one is not zero at precision one."),
})}

var CompletionDivides = completionDividesThm{family.Add(registry.ProofEntry{
	Name: "CompletionDivides",
	Key:  "prop_b1929cca40bb0f37",
	Reading: "In the ring of compatible sequences a nonzero c divides d exactly when d is zero or " +
		"the value of c is at most the value of d, and the term of index L of c vanishes exactly when " +
		"the value of c is at least L log p. So the quotient by p^L is the ring of residues modulo p^L.",
	Deps: []registry.EntryLike{
		CompletionValueStable,
		CompletionValuation,
		valuation_tilt.AlgebraicValuationLaws,
		valuation_tilt.AlgebraicValuationPowers,
	},
	Build: family.Card(Statement{
		Binders: "∀p:num. ∀O:set(complex). ∀c d:(num → set(complex)). ∀L:num.",
		Hypotheses: []string{
			"algebraic_valuation_ring(p, O)",
			"c ∈ place_completion(p, O).carrier",
			"d ∈ place_completion(p, O).carrier",
			"c ≠ place_completion(p, O).zero",
		},
		Conclusion: "((∃q:(num → set(complex)). " +
			"        q ∈ place_completion(p, O).carrier ∧ d = place_completion(p, O).mul(c, q)) ⇔ " +
			"    d = place_completion(p, O).zero ∨ completion_value(p, O, c) ≤ completion_value(p, O, d)) ∧ " +
			"(c(L) = place_quotient(p, O, L).zero ⇔ &L * log(&p) ≤ completion_value(p, O, c))",
	},
		"For the term of index r of the quotient take lifts of the terms of index K of "+
			"c and d, with K log p at least the value of c plus r log p, and divide them in "+
			"the valuation ring. Another choice of lifts or of K changes the quotient by a "+
			"multiple of p^r, so the residues are well defined and compatible. The second "+
			"assertion compares the value of a lift of a deeper nonzero term with L log p."),
})}

var WittThetaComplete = wittThetaCompleteThm{family.Add(registry.ProofEntry{
	Name: "WittThetaComplete",
	Key:  "prop_cf2d3ef5087ee30c",
	Reading: "The evaluations of all precisions at shift s assemble into a " +
		"surjective ring homomorphism from the Witt vectors of the tilt onto the " +
		"ring of compatible sequences of residues, and its kernel is the principal " +
		"ideal of ξ_s. The target is that ring, not the valuation ring itself.",
	Deps: []registry.EntryLike{
		WittEvaluationHomomorphism,
		WittEvaluationReduction,
		WittEvaluationOnto,
		WittEvaluationKernel,
		WittXiRegular,
		witt_vectors.WittPerfectPowers,
		PlaceCompletionDomain,
	},
	Build: family.Card(Statement{
		Binders: "∀p:num. ∀O:set(complex). ∀s:num.",
		Hypotheses: []string{
			"algebraic_valuation_ring(p, O)",
		},
		Conclusion: "ring_homomorphism(tilt_witt_ring(p, O), " +
			"    place_completion(p, O), " +
			"    witt_theta(p, O, s)) ∧ " +
			"image(witt_theta(p, O, s), tilt_witt_ring(p, O).carrier) = place_completion(p, O).carrier ∧ " +
			"(∀a:(num → num → set(complex)). " +
			"    a ∈ tilt_witt_ring(p, O).carrier ⇒ " +
			"    (witt_theta(p, O, s, a) = place_completion(p, O).zero ⇔ " +
			"        ∃b:(num → num → set(complex)). " +
			"            b ∈ tilt_witt_ring(p, O).carrier ∧ " +
			"            a = tilt_witt_ring(p, O).mul(witt_xi(p, O, s), b)))",
	},
		"The homomorphism laws hold at each precision and the terms are nested by "+
			"WittEvaluationReduction. For surjectivity lift a compatible sequence one "+
			"precision at a time: the error of a preimage of precision L at precision L + "+
			"1 is p^L times a residue, which WittEvaluationOnto corrects by p^L times a "+
			"vector, and the corrected vectors converge coordinatewise. An element of the "+
			"kernel is ξ_s b plus a multiple of p^L for every L by WittEvaluationKernel. "+
			"WittXiRegular makes the vectors b agree modulo p^L, so they converge to one b."),
})}

var WittCoefficientEmbeddings = wittCoefficientEmbeddingsThm{family.Add(registry.ProofEntry{
	Name: "WittCoefficientEmbeddings",
	Key:  "prop_d9cd8ed711c3c21d",
	Reading: "For a number field E Galois over the rationals and unramified at p, each " +
		"element g of the Galois group gives exactly one ring homomorphism from the integers of " +
		"E to the Witt vectors of the tilt whose evaluation at shift zero is t ↦ g(t). The " +
		"evaluation at shift s reads it as Fr^s g, with Fr the element acting as the p-th power " +
		"modulo the prime under the valuation ring, and for distinct g the homomorphisms differ " +
		"by a unit at some integer. So a slot with embedding h at shift s reads the component " +
		"Fr^(−s) h, and two slots on different components impose independent conditions.",
	Deps: []registry.EntryLike{
		WittThetaComplete,
		WittEvaluationHomomorphism,
		galois_primes.UnramifiedEmbeddingComponents,
		galois_primes.UnramifiedCongruentEqual,
		valuation_tilt.PlaceFrobeniusCongruence,
		valuation_tilt.UnramifiedPowerQuotient,
		valuation_tilt.UnramifiedPlaceQuotient,
		valuation_tilt.AlgebraicValuationRestriction,
		valuation_tilt.AlgebraicValuationResidueField,
		valuation_tilt.TiltRingPerfect,
		witt_vectors.WittFunctorial,
		witt_vectors.WittFrobeniusCharacteristic,
	},
	Build: family.Card(Statement{
		Binders: "∀p:num. ∀O:set(complex). ∀E:field_ops(complex).",
		Hypotheses: []string{
			"algebraic_valuation_ring(p, O)",
			"nf_galois(E)",
			"nf_unramified(E, p)",
		},
		Conclusion: "(∀g:permutation(complex). " +
			"    g ∈ nf_group(E).carrier ⇒ " +
			"    ring_homomorphism(nf_integers(E), tilt_witt_ring(p, O), witt_coefficient(p, O, E, g)) ∧ " +
			"    (∀f:(complex → num → num → set(complex)). " +
			"        ring_homomorphism(nf_integers(E), tilt_witt_ring(p, O), f) ∧ " +
			"        (∀t:complex. ∀L:num. " +
			"            t ∈ nf_integers(E).carrier ⇒ " +
			"            witt_evaluation(p, O, 0, L, f(t)) = " +
			"            place_residue(p, O, L, permutation_map(g, t))) ⇒ " +
			"        ∀t:complex. t ∈ nf_integers(E).carrier ⇒ f(t) = witt_coefficient(p, O, E, g, t))) ∧ " +
			"(∀g:permutation(complex). ∀t:complex. ∀s:num. " +
			"    g ∈ nf_group(E).carrier ∧ t ∈ nf_integers(E).carrier ⇒ " +
			"    witt_theta(p, O, s, witt_coefficient(p, O, E, g, t)) = " +
			"    (λL:num. " +
			"        place_residue(p, " +
			"            O, " +
			"            L, " +
			"            permutation_map(nf_group(E).mul( " +
			"                    monoid_pow(nf_group(E).mul, nf_group(E).one, place_frobenius(p, O, E), s), " +
			"                    g), " +
			"                t)))) ∧ " +
			"(∀g h:permutation(complex). " +
			"    g ∈ nf_group(E).carrier ∧ h ∈ nf_group(E).carrier ∧ g ≠ h ⇒ " +
			"    ∃t:complex. " +
			"        t ∈ nf_integers(E).carrier ∧ " +
			"        ring_unit(tilt_witt_ring(p, O), " +
			"            tilt_witt_ring(p, O).sub(witt_coefficient(p, O, E, g, t), " +
			"                witt_coefficient(p, O, E, h, t))))",
	},
		"Modulo p the map t ↦ g(t) factors through the residue field of E at one prime above p, a "+
			"finite field, which embeds in the residues modulo p of the valuation ring and, taking p-power "+
			"roots, in the tilt. Since p is unramified the integers of E modulo p^L are the product of the "+
			"Witt vectors of length L of the residue fields, and functoriality of the Witt vectors gives "+
			"the homomorphism at every length, compatibly. It is determined by its reduction to the tilt. "+
			"The Frobenius of the Witt vectors composed with it reduces as Fr g does, since Fr(x) − x^p "+
			"lies in the prime, which consists of multiples of p in the valuation ring. Distinct g differ "+
			"modulo the prime at some integer, p being unramified (UnramifiedCongruentEqual), and a vector "+
			"whose evaluation at precision one is a unit is a unit."),
})}

var SlotValueBracket = slotValueBracketThm{family.Add(registry.ProofEntry{
	Name: "SlotValueBracket",
	Key:  "prop_559088ec8dbdc841",
	Reading: "At every shift the normalized value of the Teichmüller representative " +
		"of a nonzero element of the tilt is the value of the element: the evaluation " +
		"at shift s multiplies the value by p^s and the normalization divides it by p^s.",
	Deps: []registry.EntryLike{
		WittEvaluationTeichmuller,
		CompletionValueStable,
		valuation_tilt.TiltValueStable,
		valuation_tilt.AlgebraicValuationLaws,
	},
	Build: family.Card(Statement{
		Binders: "∀p:num. ∀O:set(complex). ∀s:num. ∀z:(num → set(complex)).",
		Hypotheses: []string{
			"algebraic_valuation_ring(p, O)",
			"z ∈ tilt_ring(p, O).carrier",
			"z ≠ tilt_ring(p, O).zero",
		},
		Conclusion: "witt_theta(p, O, s, witt_teichmuller(tilt_ring(p, O), z)) ≠ " +
			"place_completion(p, O).zero ∧ " +
			"slot_value(p, O, s, witt_teichmuller(tilt_ring(p, O), z)) = tilt_value(p, O, z)",
	},
		"At a precision L with coordinate L − 1 of z nonzero, a lift of that coordinate has "+
			"value the value of z over p^(L−1). The evaluation is the residue of its p^(s+L−1)-th "+
			"power, of value p^s times the value of z, which is below L log p for large L."),
})}

var SlotContact = slotContactThm{family.Add(registry.ProofEntry{
	Name: "SlotContact",
	Key:  "prop_3fb8703f5b29adc5",
	Reading: "The contact of two different shifts on one component: the normalized " +
		"value at shift s of the kernel generator ξ_t of another shift t is log p over " +
		"p to the larger of s and t. It is symmetric in the two shifts. The valuation " +
		"is normalized by value log p at p and the Frobenius is the p-th power map.",
	Deps: []registry.EntryLike{
		WittEvaluationTeichmuller,
		WittEvaluationHomomorphism,
		CompletionValueStable,
		CompletionEmbedding,
		valuation_tilt.AlgebraicValuationLaws,
	},
	Build: family.Card(Statement{
		Binders: "∀p:num. ∀O:set(complex). ∀s t:num.",
		Hypotheses: []string{
			"algebraic_valuation_ring(p, O)",
			"s ≠ t",
		},
		Conclusion: "witt_theta(p, O, s, witt_xi(p, O, t)) ≠ place_completion(p, O).zero ∧ " +
			"slot_value(p, O, s, witt_xi(p, O, t)) = log(&p) / &p ^ max(s, t)",
	},
		"The evaluation at shift s of ξ_t is the sequence of residues of r − p, where "+
			"r is the p^(s−t)-th power of p when t < s and the term of index t − s of the "+
			"root system of p when s < t. Its value is log p in the first case and log p / "+
			"p^(t−s) in the second, the two terms having different values. Divide by p^s."),
})}

var WittBracketCancel = wittBracketCancelThm{family.Add(registry.ProofEntry{
	Name: "WittBracketCancel",
	Key:  "prop_d59cc26968a594f2",
	Reading: "In the Witt vectors of the tilt p is regular modulo the Teichmüller representative " +
		"of a nonzero element: if p a = [z] b then b is p times a vector c, and a = [z] c.",
	Deps: []registry.EntryLike{
		valuation_tilt.TiltIntegralDomain,
		valuation_tilt.TiltRingPerfect,
		witt_vectors.WittPerfectPowers,
		witt_vectors.WittTeichmuller,
		witt_vectors.WittFrobeniusCharacteristic,
	},
	Build: family.Card(Statement{
		Binders: "∀p:num. ∀O:set(complex). ∀z:(num → set(complex)). ∀a b:(num → num → set(complex)).",
		Hypotheses: []string{
			"algebraic_valuation_ring(p, O)",
			"z ∈ tilt_ring(p, O).carrier",
			"z ≠ tilt_ring(p, O).zero",
			"a ∈ tilt_witt_ring(p, O).carrier",
			"b ∈ tilt_witt_ring(p, O).carrier",
			"tilt_witt_ring(p, O).mul(integer_map(tilt_witt_ring(p, O), int_of_num(p)), a) = " +
				"tilt_witt_ring(p, O).mul(witt_teichmuller(tilt_ring(p, O), z), b)",
		},
		Conclusion: "∃c:(num → num → set(complex)). " +
			"    c ∈ tilt_witt_ring(p, O).carrier ∧ " +
			"    b = tilt_witt_ring(p, O).mul(integer_map(tilt_witt_ring(p, O), int_of_num(p)), c) ∧ " +
			"    a = tilt_witt_ring(p, O).mul(witt_teichmuller(tilt_ring(p, O), z), c)",
	},
		"Coordinate zero of the left side is zero and that of the right side is z times "+
			"coordinate zero of b, so the latter vanishes in the integral domain and b is p "+
			"times a vector c by witt_vectors.WittPerfectPowers. Cancel p, which is injective."),
})}

var WittEnergyTruncation = wittEnergyTruncationThm{family.Add(registry.ProofEntry{
	Name: "WittEnergyTruncation",
	Key:  "prop_f91535d59b4eb473",
	Reading: "Fix a shift s, an order j ≥ 1, an element x of the tilt whose value times p^s is at " +
		"most n log p, and L ≥ j + n − 1. There is one multiplier η with p^L ≡ η ξ_s^j modulo [x], " +
		"and for every nonzero z of value at most that of x the kernel of multiplication by η modulo " +
		"p^L and [z] is the ideal of ξ_s^j. In particular p^L kills the quotient by ξ_s^j and [z].",
	Deps: []registry.EntryLike{
		WittBracketCancel,
		WittXiResidue,
		valuation_tilt.TiltDivides,
		valuation_tilt.TiltValuation,
		witt_vectors.WittTeichmuller,
	},
	Build: family.Card(Statement{
		Binders: "∀p:num. ∀O:set(complex). ∀s j n L:num. ∀x:(num → set(complex)).",
		Hypotheses: []string{
			"algebraic_valuation_ring(p, O)",
			"0 < j",
			"0 < n",
			"j + n ≤ L + 1",
			"x ∈ tilt_ring(p, O).carrier",
			"x ≠ tilt_ring(p, O).zero",
			"&p ^ s * tilt_value(p, O, x) ≤ &n * log(&p)",
		},
		Conclusion: "∃η:(num → num → set(complex)). " +
			"    η ∈ tilt_witt_ring(p, O).carrier ∧ " +
			"    (∃d:(num → num → set(complex)). " +
			"        d ∈ tilt_witt_ring(p, O).carrier ∧ " +
			"        «pL» = " +
			"        tilt_witt_ring(p, O).add(tilt_witt_ring(p, O).mul(η, «ξj»), " +
			"            tilt_witt_ring(p, O).mul(witt_teichmuller(tilt_ring(p, O), x), d))) ∧ " +
			"    (∀z:(num → set(complex)). ∀y:(num → num → set(complex)). " +
			"        z ∈ tilt_ring(p, O).carrier ∧ " +
			"        z ≠ tilt_ring(p, O).zero ∧ " +
			"        tilt_value(p, O, z) ≤ tilt_value(p, O, x) ∧ " +
			"        y ∈ tilt_witt_ring(p, O).carrier ⇒ " +
			"        ((∃b c:(num → num → set(complex)). " +
			"                b ∈ tilt_witt_ring(p, O).carrier ∧ " +
			"                c ∈ tilt_witt_ring(p, O).carrier ∧ " +
			"                tilt_witt_ring(p, O).mul(η, y) = " +
			"                tilt_witt_ring(p, O).add(tilt_witt_ring(p, O).mul(«pL», b), " +
			"                    tilt_witt_ring(p, O).mul(witt_teichmuller(tilt_ring(p, O), z), c))) ⇔ " +
			"            (∃b c:(num → num → set(complex)). " +
			"                b ∈ tilt_witt_ring(p, O).carrier ∧ " +
			"                c ∈ tilt_witt_ring(p, O).carrier ∧ " +
			"                y = " +
			"                tilt_witt_ring(p, O).add(tilt_witt_ring(p, O).mul(«ξj», b), " +
			"                    tilt_witt_ring(p, O).mul(witt_teichmuller(tilt_ring(p, O), z), c)))))",
		Abbrev: Abbrev{
			{Name: "pL", Text: "integer_map(tilt_witt_ring(p, O), int_of_num(p ^ L))"},
			{Name: "ξj", Text: "monoid_pow(tilt_witt_ring(p, O).mul, " +
				"    tilt_witt_ring(p, O).one, " +
				"    witt_xi(p, O, s), " +
				"    j)"},
		},
	},
		"Write p = P − ξ_s with P the Teichmüller term of ξ_s, whose n-th power is a multiple "+
			"of [x] because its value is n log p / p^s. In the expansion of the L-th power every "+
			"term with fewer than j factors ξ_s has at least n factors P, and the remaining terms "+
			"are η ξ_s^j. Modulo [z] the congruence persists, [z] dividing [x], and p^L is regular "+
			"there by WittBracketCancel, so η is regular too and η y ≡ p^L b forces y ≡ ξ_s^j b."),
})}

var WittLayerPrecision = wittLayerPrecisionThm{family.Add(registry.ProofEntry{
	Name: "WittLayerPrecision",
	Key:  "prop_d38b5de158de315a",
	Reading: "If the evaluation at shift s of a is nonzero of value at most " +
		"d log p, then p^(k d) lies in the ideal generated by a and ξ_s^k: the " +
		"power p^(k d) kills the quotient of the k layers of ξ_s by a. The value " +
		"used is the one before normalization, p^s times the normalized value.",
	Deps: []registry.EntryLike{
		WittThetaComplete,
		CompletionDivides,
		CompletionValuation,
		CompletionEmbedding,
	},
	Build: family.Card(Statement{
		Binders: "∀p:num. ∀O:set(complex). ∀s k d:num. ∀a:(num → num → set(complex)).",
		Hypotheses: []string{
			"algebraic_valuation_ring(p, O)",
			"a ∈ tilt_witt_ring(p, O).carrier",
			"witt_theta(p, O, s, a) ≠ place_completion(p, O).zero",
			"completion_value(p, O, witt_theta(p, O, s, a)) ≤ &d * log(&p)",
		},
		Conclusion: "∃b c:(num → num → set(complex)). " +
			"    b ∈ tilt_witt_ring(p, O).carrier ∧ " +
			"    c ∈ tilt_witt_ring(p, O).carrier ∧ " +
			"    integer_map(tilt_witt_ring(p, O), int_of_num(p ^ (k * d))) = " +
			"    tilt_witt_ring(p, O).add(tilt_witt_ring(p, O).mul(a, b), " +
			"        tilt_witt_ring(p, O).mul(monoid_pow(tilt_witt_ring(p, O).mul, " +
			"                tilt_witt_ring(p, O).one, " +
			"                witt_xi(p, O, s), " +
			"                k), " +
			"            c))",
	},
		"The evaluation of p^d has value d log p, so the evaluation of a divides it by "+
			"CompletionDivides. Lift the quotient by surjectivity and use the kernel: p^d = a q + ξ_s "+
			"r. In the k-th power of the right side every term except (ξ_s r)^k is a multiple of a."),
})}

var WittTruncationSubmodule = wittTruncationSubmoduleThm{family.Add(registry.ProofEntry{
	Name: "WittTruncationSubmodule",
	Key:  "prop_eccbfd73fcd7d981",
	Reading: "A submodule of a free module of finite rank over the Witt vectors " +
		"of the tilt that contains all multiples of p^L is the preimage of its " +
		"image under cutting every coordinate to length L. So a cokernel killed by " +
		"p^L is the same computed at precision L or at any higher precision.",
	Deps: []registry.EntryLike{
		witt_vectors.WittPerfectPowers,
		witt_vectors.WittTruncation,
		valuation_tilt.TiltRingPerfect,
	},
	Build: family.Card(Statement{
		Binders: "∀p:num. " +
			"∀O:set(complex). " +
			"∀n L:num. " +
			"∀K:set(num → num → num → set(complex)). " +
			"∀x:(num → num → num → set(complex)).",
		Hypotheses: []string{
			"algebraic_valuation_ring(p, O)",
			"submodule(tilt_witt_ring(p, O), «free», K)",
			"∀y:(num → num → num → set(complex)). " +
				"    y ∈ «free».carrier ⇒ «free».smul(integer_map(tilt_witt_ring(p, O), int_of_num(p ^ L)), y) ∈ K",
			"x ∈ «free».carrier",
		},
		Conclusion: "x ∈ K ⇔ " +
			"(∃y:(num → num → num → set(complex)). " +
			"    y ∈ K ∧ " +
			"    (∀i:num. " +
			"        i < n ⇒ " +
			"        witt_truncate(tilt_ring(p, O), L, y(i)) = witt_truncate(tilt_ring(p, O), L, x(i))))",
		Abbrev: Abbrev{
			{Name: "free", Text: "free_module_record(tilt_witt_ring(p, O), {i:num | i < n})"},
		},
	},
		"If the truncations agree, every coordinate of x − y has its first L "+
			"Witt coordinates zero, because truncation is a ring homomorphism, "+
			"and is p^L times a vector by witt_vectors.WittPerfectPowers. So x − "+
			"y is p^L times an element of the free module and lies in K."),
})}

var TiltChainExists = tiltChainExistsThm{family.Add(registry.ProofEntry{
	Name: "TiltChainExists",
	Key:  "prop_9ff62a19ecd5cda1",
	Reading: "A finitely presented module over the Witt vectors of the tilt that is killed " +
		"by a power of p and by the Teichmüller representative of a nonzero element has a " +
		"finite chain of submodules, each generated over the previous by one element whose " +
		"annihilator modulo the previous is the ideal of p and one Teichmüller representative.",
	Deps: []registry.EntryLike{
		WittBracketCancel,
		valuation_tilt.TiltDivides,
		valuation_tilt.TiltValuation,
		valuation_tilt.TiltRingPerfect,
		witt_vectors.WittPerfectPowers,
	},
	Build: family.Card(Statement{
		Binders: "∀p:num. " +
			"∀O:set(complex). " +
			"∀M:module_ops(num → num → set(complex), B). " +
			"∀L:num. " +
			"∀z:(num → set(complex)).",
		Hypotheses: []string{
			"algebraic_valuation_ring(p, O)",
			"module_finitely_presented(tilt_witt_ring(p, O), M)",
			"∀v:B. v ∈ M.carrier ⇒ M.smul(integer_map(tilt_witt_ring(p, O), int_of_num(p ^ L)), v) = M.zero",
			"z ∈ tilt_ring(p, O).carrier",
			"z ≠ tilt_ring(p, O).zero",
			"∀v:B. v ∈ M.carrier ⇒ M.smul(witt_teichmuller(tilt_ring(p, O), z), v) = M.zero",
		},
		Conclusion: "tilt_finite_length(p, O, M)",
	},
		"The quotient of the Witt vectors by p^L and [z] is a coherent ring: the tilt is a valuation "+
			"ring, so its finitely generated ideals are principal, and the quotient is a finite extension "+
			"of copies of the tilt modulo z, p being regular modulo [z]. The factors of the filtration of "+
			"M by the powers of p are therefore finitely presented modules over the tilt killed by z. In "+
			"a presentation of such a module an entry of least value divides the others, and successive "+
			"elimination makes it a direct sum of cyclic modules. Lift their generators in order."),
})}

var TiltLengthOfChain = tiltLengthOfChainThm{family.Add(registry.ProofEntry{
	Name: "TiltLengthOfChain",
	Key:  "prop_69a65efb0b898c55",
	Reading: "The length of a module over the Witt vectors of the tilt is the sum of the values " +
		"attached to the steps of any of its chains: two chains of one module give the same sum.",
	Deps: []registry.EntryLike{
		TiltChainExists,
		valuation_tilt.TiltDivides,
		valuation_tilt.TiltValuation,
	},
	Build: family.Card(Statement{
		Binders: "∀p:num. " +
			"∀O:set(complex). " +
			"∀M:module_ops(num → num → set(complex), B). " +
			"∀n:num. " +
			"∀m:(num → B). " +
			"∀w:(num → num → set(complex)).",
		Hypotheses: []string{
			"algebraic_valuation_ring(p, O)",
			"module_on(tilt_witt_ring(p, O), M)",
			"tilt_chain(p, O, M, n, m, w)",
		},
		Conclusion: "tilt_length(p, O, M) = sum({i:num | i < n}, λi:num. tilt_value(p, O, w(i)))",
	},
		"For a finitely presented torsion module over the tilt the sum of the values of the "+
			"diagonal entries of a diagonalized presentation is the value of a generator of its "+
			"zeroth Fitting ideal, hence intrinsic, and it is additive in short exact sequences. "+
			"Given two chains, refine each by the other. The two refinements have the same "+
			"factors up to order, modules over the tilt killed by p, so the two sums agree."),
})}

var TiltLengthAdditive = tiltLengthAdditiveThm{family.Add(registry.ProofEntry{
	Name: "TiltLengthAdditive",
	Key:  "prop_7bd39bd495409817",
	Reading: "The length is additive: in a short exact sequence of modules " +
		"over the Witt vectors of the tilt whose outer terms have chains, the " +
		"middle term has a chain and its length is the sum of the two outer lengths.",
	Deps: []registry.EntryLike{
		TiltLengthOfChain,
	},
	Build: family.Card(Statement{
		Binders: "∀p:num. " +
			"∀O:set(complex). " +
			"∀M₁:module_ops(num → num → set(complex), B). " +
			"∀M₂:module_ops(num → num → set(complex), C). " +
			"∀M₃:module_ops(num → num → set(complex), D). " +
			"∀i:(B → C). " +
			"∀q:(C → D).",
		Hypotheses: []string{
			"algebraic_valuation_ring(p, O)",
			"short_exact_modules(tilt_witt_ring(p, O), M₁, M₂, M₃, i, q)",
			"tilt_finite_length(p, O, M₁)",
			"tilt_finite_length(p, O, M₃)",
		},
		Conclusion: "tilt_finite_length(p, O, M₂) ∧ " +
			"tilt_length(p, O, M₂) = tilt_length(p, O, M₁) + tilt_length(p, O, M₃)",
	},
		"Follow the image of a chain of the first module by lifts of the generators of a chain of "+
			"the third. The annihilator conditions transport along the injection and the surjection, "+
			"so this is a chain of the middle module, and TiltLengthOfChain reads the three lengths."),
})}

var TiltLengthBounds = tiltLengthBoundsThm{family.Add(registry.ProofEntry{
	Name: "TiltLengthBounds",
	Key:  "prop_97192bbbc0f8c41a",
	Reading: "The length of a module with a chain is nonnegative, it is zero " +
		"exactly for the zero module, and the Teichmüller representative of an " +
		"element of the tilt whose value is at least the length kills the module.",
	Deps: []registry.EntryLike{
		TiltLengthOfChain,
		valuation_tilt.TiltValuation,
		valuation_tilt.TiltDivides,
		witt_vectors.WittTeichmuller,
	},
	Build: family.Card(Statement{
		Binders: "∀p:num. " +
			"∀O:set(complex). " +
			"∀M:module_ops(num → num → set(complex), B). " +
			"∀w:(num → set(complex)).",
		Hypotheses: []string{
			"algebraic_valuation_ring(p, O)",
			"tilt_finite_length(p, O, M)",
		},
		Conclusion: "&0 ≤ tilt_length(p, O, M) ∧ " +
			"(tilt_length(p, O, M) = &0 ⇔ M.carrier = {M.zero}) ∧ " +
			"(w ∈ tilt_ring(p, O).carrier ∧ " +
			"    w ≠ tilt_ring(p, O).zero ∧ " +
			"    tilt_length(p, O, M) ≤ tilt_value(p, O, w) ⇒ " +
			"    ∀v:B. v ∈ M.carrier ⇒ M.smul(witt_teichmuller(tilt_ring(p, O), w), v) = M.zero)",
	},
		"The values are nonnegative, and a step of value zero has a unit for its element, so "+
			"its factor is zero. The Teichmüller representative of the element of a step sends the "+
			"step into the previous one, so the representative of the product of the elements kills "+
			"the module. Its value is the length, and it divides every element of larger value."),
})}

var TiltLengthRegular = tiltLengthRegularThm{family.Add(registry.ProofEntry{
	Name: "TiltLengthRegular",
	Key:  "prop_a78750636ca347d3",
	Reading: "The quotient of the Witt vectors of the tilt by p^L and the Teichmüller " +
		"representative of a nonzero element z has length L times the value of z.",
	Deps: []registry.EntryLike{
		WittBracketCancel,
		TiltLengthOfChain,
		TiltLengthAdditive,
	},
	Build: family.Card(Statement{
		Binders: "∀p:num. ∀O:set(complex). ∀L:num. ∀z:(num → set(complex)).",
		Hypotheses: []string{
			"algebraic_valuation_ring(p, O)",
			"z ∈ tilt_ring(p, O).carrier",
			"z ≠ tilt_ring(p, O).zero",
		},
		Conclusion: "tilt_finite_length(p, O, «D») ∧ tilt_length(p, O, «D») = &L * tilt_value(p, O, z)",
		Abbrev: Abbrev{
			{Name: "D", Text: "quotient_module(regular_module(tilt_witt_ring(p, O)), " +
				"    ideal_span(tilt_witt_ring(p, O), " +
				"        {integer_map(tilt_witt_ring(p, O), int_of_num(p ^ L)), " +
				"            witt_teichmuller(tilt_ring(p, O), z)}))"},
		},
	},
		"The classes of p^(L−1), …, p, 1 are the generators of a chain. Each step is the tilt modulo "+
			"z because p is regular modulo [z] by WittBracketCancel, and each contributes the value of z."),
})}

var TiltLengthLayers = tiltLengthLayersThm{family.Add(registry.ProofEntry{
	Name: "TiltLengthLayers",
	Key:  "prop_54f862213fcb7484",
	Reading: "If the evaluation at shift s of a is nonzero, the quotient of the " +
		"Witt vectors of the tilt by ξ_s^k and a has length k times the normalized " +
		"value of a at shift s. Each of the k layers contributes the same length, " +
		"and a layer at shift s weighs p^(−s) times the value of its evaluation.",
	Deps: []registry.EntryLike{
		WittThetaComplete,
		WittLayerPrecision,
		CompletionDivides,
		CompletionValuation,
		TiltLengthOfChain,
		TiltLengthAdditive,
		SlotValueBracket,
	},
	Build: family.Card(Statement{
		Binders: "∀p:num. ∀O:set(complex). ∀s k:num. ∀a:(num → num → set(complex)).",
		Hypotheses: []string{
			"algebraic_valuation_ring(p, O)",
			"a ∈ tilt_witt_ring(p, O).carrier",
			"witt_theta(p, O, s, a) ≠ place_completion(p, O).zero",
		},
		Conclusion: "tilt_finite_length(p, O, «N») ∧ tilt_length(p, O, «N») = &k * slot_value(p, O, s, a)",
		Abbrev: Abbrev{
			{Name: "N", Text: "quotient_module(regular_module(tilt_witt_ring(p, O)), " +
				"    ideal_span(tilt_witt_ring(p, O), " +
				"        {monoid_pow(tilt_witt_ring(p, O).mul, tilt_witt_ring(p, O).one, witt_xi(p, O, s), k), " +
				"            a}))"},
		},
	},
		"Multiplication by a is injective modulo each power of ξ_s, the ring of compatible sequences "+
			"being an integral domain, so multiplication by ξ_s^i identifies the quotient by ξ_s and a "+
			"with the i-th layer and the length is k times that of one layer. One layer is the ring of "+
			"compatible sequences modulo the evaluation of a. In its filtration by powers of p each step "+
			"is cyclic over the tilt, an element z acting through the evaluation of [z], whose value is "+
			"p^s times that of z. So a step of value y for the valuation ring has length y / p^s."),
})}

var TiltEnergyLengthLipschitz = tiltEnergyLengthLipschitzThm{family.Add(registry.ProofEntry{
	Name: "TiltEnergyLengthLipschitz",
	Key:  "prop_3b6a87e9f63cef2e",
	Reading: "For a finitely presented module M killed by p^L with g generators, the length of M " +
		"modulo the Teichmüller representative of z depends on the value of z only, is nondecreasing in " +
		"it and grows at most g L times as fast. Its extension to all real energies x ≥ 0 by suprema " +
		"keeps both properties, so it is continuous and determined by its values on the value group.",
	Deps: []registry.EntryLike{
		TiltChainExists,
		TiltLengthAdditive,
		TiltLengthBounds,
		TiltLengthRegular,
		valuation_tilt.TiltDivides,
		valuation_tilt.TiltValueGroup,
	},
	Build: family.Card(Statement{
		Binders: "∀p:num. " +
			"∀O:set(complex). " +
			"∀M:module_ops(num → num → set(complex), B). " +
			"∀L g:num. " +
			"∀e:(num → B).",
		Hypotheses: []string{
			"algebraic_valuation_ring(p, O)",
			"module_finitely_presented(tilt_witt_ring(p, O), M)",
			"∀v:B. v ∈ M.carrier ⇒ M.smul(integer_map(tilt_witt_ring(p, O), int_of_num(p ^ L)), v) = M.zero",
			"∀i:num. i < g ⇒ e(i) ∈ M.carrier",
			"module_span(tilt_witt_ring(p, O), M, {e(i) | i:num | i < g}) = M.carrier",
		},
		Conclusion: "(∀z:(num → set(complex)). " +
			"    z ∈ tilt_ring(p, O).carrier ∧ z ≠ tilt_ring(p, O).zero ⇒ " +
			"    tilt_finite_length(p, O, «cut»(z)) ∧ " +
			"    tilt_energy_length(p, O, M, tilt_value(p, O, z)) = tilt_length(p, O, «cut»(z))) ∧ " +
			"(∀x y:real. " +
			"    &0 ≤ x ∧ x ≤ y ⇒ " +
			"    tilt_energy_length(p, O, M, x) ≤ tilt_energy_length(p, O, M, y) ∧ " +
			"    tilt_energy_length(p, O, M, y) ≤ tilt_energy_length(p, O, M, x) + &g * &L * (y - x))",
		Abbrev: Abbrev{
			{Name: "cut", Text: "λz:(num → set(complex)). " +
				"    quotient_module(M, {M.smul(witt_teichmuller(tilt_ring(p, O), z), v) | v:B | v ∈ M.carrier})"},
		},
	},
		"The quotient is finitely presented and killed by p^L and [z], so TiltChainExists applies. If z "+
			"divides w the quotient by [z] is a quotient of the one by [w], and the kernel is the image "+
			"under multiplication by [z] of M modulo the Teichmüller representative of w / z, itself a "+
			"quotient of g copies of the Witt vectors modulo p^L and that representative. TiltLengthAdditive "+
			"and TiltLengthRegular bound the increase by g L times the difference of the values. The value "+
			"group is dense in the nonnegative reals, which passes both bounds to the suprema."),
})}
