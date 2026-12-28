package number_field_places

import (
	"github.com/euc-ai/xugo/library/registry"
)

var NfHostDef = nfHostDefThm{family.Define(registry.DefEntry{
	Name:  "NfHostDef",
	Key:   "prop_c91cb89936fe9761",
	Deps:  []registry.EntryLike{},
	Const: "nf_host",
	Type:  "field_ops(complex) → bool",
	Equations: []string{
		"∀K:field_ops(complex). " +
			"    nf_host(K) ⇔ number_field(K) ∧ K = restrict_field(complex_field_ops, K.carrier)",
	},
})}

var AlgebraicNumbersDef = algebraicNumbersDefThm{family.Define(registry.DefEntry{
	Name:  "AlgebraicNumbersDef",
	Key:   "prop_513775326e4f042f",
	Deps:  []registry.EntryLike{},
	Const: "algebraic_numbers",
	Type:  "set(complex)",
	Equations: []string{
		"algebraic_numbers = algebraic_elements(complex_field_ops, rational_image(complex_field_ops))",
	},
})}

var NfDegreeDef = nfDegreeDefThm{family.Define(registry.DefEntry{
	Name:  "NfDegreeDef",
	Key:   "prop_11cc18cecd3660c3",
	Deps:  []registry.EntryLike{},
	Const: "nf_degree",
	Type:  "field_ops(A) → num",
	Equations: []string{
		"∀F:field_ops(A). nf_degree(F) = extension_degree(F, rational_image(F), F.carrier)",
	},
})}

var NfIntegersDef = nfIntegersDefThm{family.Define(registry.DefEntry{
	Name:  "NfIntegersDef",
	Key:   "prop_47ea69f70e40d9f7",
	Deps:  []registry.EntryLike{},
	Const: "nf_integers",
	Type:  "field_ops(A) → ring_ops(A)",
	Equations: []string{
		"∀F:field_ops(A). nf_integers(F) = restrict_ring(field_ring(F), ring_of_integers(field_ring(F)))",
	},
})}

var NfIdealsDef = nfIdealsDefThm{family.Define(registry.DefEntry{
	Name: "NfIdealsDef",
	Key:  "prop_a6ecc83d965a89a0",
	Deps: []registry.EntryLike{
		NfIntegersDef,
	},
	Const: "nf_ideals",
	Type:  "field_ops(A) → num → set(set(A))",
	Equations: []string{
		"∀F:field_ops(A). ∀n:num. " +
			"    nf_ideals(F, n) = " +
			"    {I:set(A) | " +
			"        ring_ideal(nf_integers(F), I) ∧ I ≠ {F.zero} ∧ number_ideal_norm(field_ring(F), I) = n}",
	},
})}

var NfPrincipalInDef = nfPrincipalInDefThm{family.Define(registry.DefEntry{
	Name: "NfPrincipalInDef",
	Key:  "prop_293ce7edf5129343",
	Deps: []registry.EntryLike{
		NfIntegersDef,
	},
	Const: "nf_principal_in",
	Type:  "field_ops(A) → set(A) → bool",
	Equations: []string{
		"∀E:field_ops(A). ∀I:set(A). " +
			"    nf_principal_in(E, I) ⇔ " +
			"    ∃a:A. " +
			"        a ∈ nf_integers(E).carrier ∧ " +
			"        ideal_span(nf_integers(E), I) = image(E.mul(a), nf_integers(E).carrier)",
	},
	Reading: "The set I generates a principal ideal of the integers of E: the ideal " +
		"of the integers of E spanned by I is the set of the multiples of one integer a of " +
		"E. For an ideal I of the integers of a subfield of E it says that I becomes " +
		"principal in E, and for an ideal of the integers of E that it is principal. The " +
		"empty set and the zero ideal qualify, with a = 0. A set that does not lie in the " +
		"integers of E lies in no ideal of them: its span is then the intersection of the " +
		"empty family, the whole type, which the predicate compares with the multiples of a.",
})}

var NfEmbeddingsDef = nfEmbeddingsDefThm{family.Define(registry.DefEntry{
	Name:  "NfEmbeddingsDef",
	Key:   "prop_3a87a3a24a546ca0",
	Deps:  []registry.EntryLike{},
	Const: "nf_embeddings",
	Type:  "field_ops(A) → set(A → complex)",
	Equations: []string{
		"∀F:field_ops(A). " +
			"    nf_embeddings(F) = " +
			"    {u:A → complex | " +
			"        ring_homomorphism(field_ring(F), complex_ring, u) ∧ " +
			"        (∀x:A. x ∉ F.carrier ⇒ u(x) = complex_of_real(&0))}",
	},
})}

var NfGaloisDef = nfGaloisDefThm{family.Define(registry.DefEntry{
	Name: "NfGaloisDef",
	Key:  "prop_e7e12cbe190b1998",
	Deps: []registry.EntryLike{
		NfHostDef,
	},
	Const: "nf_galois",
	Type:  "field_ops(complex) → bool",
	Equations: []string{
		"∀K:field_ops(complex). nf_galois(K) ⇔ nf_host(K) ∧ galois_over(K, rational_image(K), K.carrier)",
	},
})}

var NfGroupDef = nfGroupDefThm{family.Define(registry.DefEntry{
	Name:  "NfGroupDef",
	Key:   "prop_38e2df517dcace52",
	Deps:  []registry.EntryLike{},
	Const: "nf_group",
	Type:  "field_ops(complex) → group_ops(permutation(complex))",
	Equations: []string{
		"∀K:field_ops(complex). nf_group(K) = galois_group(K, rational_image(K), K.carrier)",
	},
})}

var NfExtensionDef = nfExtensionDefThm{family.Define(registry.DefEntry{
	Name: "NfExtensionDef",
	Key:  "prop_4adf1c2dd8371ce4",
	Deps: []registry.EntryLike{
		NfHostDef,
	},
	Const: "nf_extension",
	Type:  "field_ops(complex) → field_ops(complex) → bool",
	Equations: []string{
		"∀F:field_ops(complex). ∀E:field_ops(complex). " +
			"    nf_extension(F, E) ⇔ nf_host(F) ∧ nf_host(E) ∧ F.carrier ⊆ E.carrier",
	},
})}

var NfRelativeGroupDef = nfRelativeGroupDefThm{family.Define(registry.DefEntry{
	Name:  "NfRelativeGroupDef",
	Key:   "prop_c1fa24ff22b1d840",
	Deps:  []registry.EntryLike{},
	Const: "nf_relative_group",
	Type:  "field_ops(complex) → field_ops(complex) → group_ops(permutation(complex))",
	Equations: []string{
		"∀F:field_ops(complex). ∀E:field_ops(complex). " +
			"    nf_relative_group(F, E) = galois_group(E, F.carrier, E.carrier)",
	},
})}

var NfRestrictionFibreDef = nfRestrictionFibreDefThm{family.Define(registry.DefEntry{
	Name: "NfRestrictionFibreDef",
	Key:  "prop_102ace638a740fdd",
	Deps: []registry.EntryLike{
		NfGroupDef,
	},
	Const: "nf_restriction_fibre",
	Type: "field_ops(complex) → " +
		"field_ops(complex) → " +
		"permutation(complex) → " +
		"set(permutation(complex))",
	Equations: []string{
		"∀K E:field_ops(complex). ∀a:permutation(complex). " +
			"    nf_restriction_fibre(K, E, a) = " +
			"    {g:permutation(complex) | g ∈ nf_group(E).carrier ∧ permutation_restrict(K.carrier, g) = a}",
	},
	// The closers read g ∈ nf_restriction_fibre(K, E, a) as its two conditions.
	MembershipRead: true,
	Reading: "The fibre of the restriction to K over a: the elements of the group of " +
		"E whose restriction to the carrier of K is a. Nothing is asked of K, E or a; for " +
		"Galois fields K inside E and a in the group of K it is a coset of the group of E over K.",
})}

var NfGaloisTowerDef = nfGaloisTowerDefThm{family.Define(registry.DefEntry{
	Name: "NfGaloisTowerDef",
	Key:  "prop_b2035c8e527e91cf",
	Deps: []registry.EntryLike{
		NfGaloisDef,
	},
	Const: "nf_galois_tower",
	Type:  "field_ops(complex) → field_ops(complex) → bool",
	Equations: []string{
		"∀K E:field_ops(complex). " +
			"    nf_galois_tower(K, E) ⇔ nf_galois(K) ∧ nf_galois(E) ∧ K.carrier ⊆ E.carrier",
	},
	Reading: "A tower of Galois number fields: K and " +
		"E are Galois number fields inside ℂ and K lies in E.",
})}

var NfCyclicDef = nfCyclicDefThm{family.Define(registry.DefEntry{
	Name: "NfCyclicDef",
	Key:  "prop_46e3973f5bc7e1be",
	Deps: []registry.EntryLike{
		NfExtensionDef,
		NfRelativeGroupDef,
	},
	Const: "nf_cyclic",
	Type:  "field_ops(complex) → field_ops(complex) → bool",
	Equations: []string{
		"∀F:field_ops(complex). ∀E:field_ops(complex). " +
			"    nf_cyclic(F, E) ⇔ " +
			"    nf_extension(F, E) ∧ " +
			"    galois_over(E, F.carrier, E.carrier) ∧ " +
			"    cyclic_group(nf_relative_group(F, E))",
	},
})}

var NfPrimeDef = nfPrimeDefThm{family.Define(registry.DefEntry{
	Name: "NfPrimeDef",
	Key:  "prop_f46f465951dfc6ef",
	Deps: []registry.EntryLike{
		NfIntegersDef,
	},
	Const: "nf_prime",
	Type:  "field_ops(complex) → set(complex) → bool",
	Equations: []string{
		"∀K:field_ops(complex). ∀P:set(complex). " +
			"    nf_prime(K, P) ⇔ prime_ideal(nf_integers(K), P) ∧ P ≠ {complex_of_real(&0)}",
	},
})}

var NfAboveDef = nfAboveDefThm{family.Define(registry.DefEntry{
	Name: "NfAboveDef",
	Key:  "prop_45f462ded0463eb6",
	Deps: []registry.EntryLike{
		NfPrimeDef,
	},
	Const: "nf_above",
	Type:  "field_ops(complex) → num → set(set(complex))",
	Equations: []string{
		"∀K:field_ops(complex). ∀p:num. " +
			"    nf_above(K, p) = {P:set(complex) | nf_prime(K, P) ∧ complex_of_real(&p) ∈ P}",
	},
})}

var NfBelowDef = nfBelowDefThm{family.Define(registry.DefEntry{
	Name: "NfBelowDef",
	Key:  "prop_a6613609784c072",
	Deps: []registry.EntryLike{
		NfAboveDef,
	},
	Const: "nf_below",
	Type:  "field_ops(complex) → set(complex) → num",
	Equations: []string{
		"∀K:field_ops(complex). ∀P:set(complex). " +
			"    nf_below(K, P) = εp:num. nat_prime(p) ∧ P ∈ nf_above(K, p)",
	},
})}

var NfOrderDef = nfOrderDefThm{family.Define(registry.DefEntry{
	Name: "NfOrderDef",
	Key:  "prop_ad90bb296d60c2bf",
	Deps: []registry.EntryLike{
		NfIntegersDef,
	},
	Const: "nf_order",
	Type:  "field_ops(complex) → set(complex) → complex → int",
	Equations: []string{
		"∀K:field_ops(complex). ∀P:set(complex). ∀x:complex. " +
			"    nf_order(K, P, x) = " +
			"    fractional_exponents(field_ring(K), " +
			"        nf_integers(K).carrier, " +
			"        image(K.mul(x), nf_integers(K).carrier), " +
			"        P)",
	},
})}

var NfSupportDef = nfSupportDefThm{family.Define(registry.DefEntry{
	Name: "NfSupportDef",
	Key:  "prop_3d5cc4e6ac632246",
	Deps: []registry.EntryLike{
		NfPrimeDef,
		NfOrderDef,
	},
	Const: "nf_support",
	Type:  "field_ops(complex) → complex → set(set(complex))",
	Equations: []string{
		"∀K:field_ops(complex). ∀x:complex. " +
			"    nf_support(K, x) = {P:set(complex) | nf_prime(K, P) ∧ nf_order(K, P, x) ≠ int_of_num(0)}",
	},
	Reading: "The primes of K at which x has nonzero order, those " +
		"occurring in the fractional ideal x𝒪. For a nonzero x in K the " +
		"set is finite (ProductFormula); the definition does not ask it.",
})}

var NfEDef = nfEDefThm{family.Define(registry.DefEntry{
	Name: "NfEDef",
	Key:  "prop_c1a4460006e31ef3",
	Deps: []registry.EntryLike{
		NfBelowDef,
		NfOrderDef,
	},
	Const: "nf_e",
	Type:  "field_ops(complex) → set(complex) → num",
	Equations: []string{
		"∀K:field_ops(complex). ∀P:set(complex). " +
			"    nf_e(K, P) = num_of_int(nf_order(K, P, complex_of_real(&nf_below(K, P))))",
	},
})}

var NfFDef = nfFDefThm{family.Define(registry.DefEntry{
	Name: "NfFDef",
	Key:  "prop_ae4c6a86c7a9c358",
	Deps: []registry.EntryLike{
		NfBelowDef,
	},
	Const: "nf_f",
	Type:  "field_ops(complex) → set(complex) → num",
	Equations: []string{
		"∀K:field_ops(complex). ∀P:set(complex). " +
			"    nf_f(K, P) = εm:num. number_ideal_norm(field_ring(K), P) = nf_below(K, P) ^ m",
	},
})}

var NfWeightDef = nfWeightDefThm{family.Define(registry.DefEntry{
	Name: "NfWeightDef",
	Key:  "prop_ac6bc354b0b58800",
	Deps: []registry.EntryLike{
		NfDegreeDef,
		NfEDef,
		NfFDef,
	},
	Const: "nf_weight",
	Type:  "field_ops(complex) → set(complex) → real",
	Equations: []string{
		"∀K:field_ops(complex). ∀P:set(complex). " +
			"    nf_weight(K, P) = real_of_num(nf_e(K, P) * nf_f(K, P)) / &nf_degree(K)",
	},
})}

var NfLogAbsDef = nfLogAbsDefThm{family.Define(registry.DefEntry{
	Name: "NfLogAbsDef",
	Key:  "prop_ca2292f9893ca3a2",
	Deps: []registry.EntryLike{
		NfBelowDef,
		NfEDef,
		NfOrderDef,
	},
	Const: "nf_log_abs",
	Type:  "field_ops(complex) → set(complex) → complex → real",
	Equations: []string{
		"∀K:field_ops(complex). ∀P:set(complex). ∀x:complex. " +
			"    nf_log_abs(K, P, x) = -real_of_int(nf_order(K, P, x)) * log(&nf_below(K, P)) / &nf_e(K, P)",
	},
})}

var NfUnramifiedDef = nfUnramifiedDefThm{family.Define(registry.DefEntry{
	Name: "NfUnramifiedDef",
	Key:  "prop_25bee48caf9b7d50",
	Deps: []registry.EntryLike{
		NfAboveDef,
		NfEDef,
	},
	Const: "nf_unramified",
	Type:  "field_ops(complex) → num → bool",
	Equations: []string{
		"∀K:field_ops(complex). ∀p:num. " +
			"    nf_unramified(K, p) ⇔ nat_prime(p) ∧ (∀P:set(complex). P ∈ nf_above(K, p) ⇒ nf_e(K, P) = 1)",
	},
})}

var NfSplitDef = nfSplitDefThm{family.Define(registry.DefEntry{
	Name: "NfSplitDef",
	Key:  "prop_b1531950eb480382",
	Deps: []registry.EntryLike{
		NfAboveDef,
		NfFDef,
		NfUnramifiedDef,
	},
	Const: "nf_split",
	Type:  "field_ops(complex) → num → bool",
	Equations: []string{
		"∀K:field_ops(complex). ∀p:num. " +
			"    nf_split(K, p) ⇔ nf_unramified(K, p) ∧ (∀P:set(complex). P ∈ nf_above(K, p) ⇒ nf_f(K, P) = 1)",
	},
})}

var NfFibreDef = nfFibreDefThm{family.Define(registry.DefEntry{
	Name: "NfFibreDef",
	Key:  "prop_f9ecfe9e3ce8691c",
	Deps: []registry.EntryLike{
		NfPrimeDef,
	},
	Const: "nf_fibre",
	Type:  "field_ops(complex) → field_ops(complex) → set(complex) → set(set(complex))",
	Equations: []string{
		"∀F:field_ops(complex). ∀E:field_ops(complex). ∀P:set(complex). " +
			"    nf_fibre(F, E, P) = {W:set(complex) | nf_prime(E, W) ∧ P ⊆ W}",
	},
})}

var NfRelEDef = nfRelEDefThm{family.Define(registry.DefEntry{
	Name: "NfRelEDef",
	Key:  "prop_e67dcb5e2641f596",
	Deps: []registry.EntryLike{
		NfEDef,
	},
	Const: "nf_rel_e",
	Type:  "field_ops(complex) → field_ops(complex) → set(complex) → set(complex) → num",
	Equations: []string{
		"∀F:field_ops(complex). ∀E:field_ops(complex). ∀P:set(complex). ∀W:set(complex). " +
			"    nf_rel_e(F, E, P, W) = div(nf_e(E, W), nf_e(F, P))",
	},
})}

var NfRelFDef = nfRelFDefThm{family.Define(registry.DefEntry{
	Name: "NfRelFDef",
	Key:  "prop_a30fac28eeb45444",
	Deps: []registry.EntryLike{
		NfFDef,
	},
	Const: "nf_rel_f",
	Type:  "field_ops(complex) → field_ops(complex) → set(complex) → set(complex) → num",
	Equations: []string{
		"∀F:field_ops(complex). ∀E:field_ops(complex). ∀P:set(complex). ∀W:set(complex). " +
			"    nf_rel_f(F, E, P, W) = div(nf_f(E, W), nf_f(F, P))",
	},
})}

var NfStabilizerDef = nfStabilizerDefThm{family.Define(registry.DefEntry{
	Name: "NfStabilizerDef",
	Key:  "prop_8984ac6a80f6b20d",
	Deps: []registry.EntryLike{
		NfRelativeGroupDef,
	},
	Const: "nf_stabilizer",
	Type:  "field_ops(complex) → field_ops(complex) → set(complex) → set(permutation(complex))",
	Equations: []string{
		"∀F:field_ops(complex). ∀E:field_ops(complex). ∀W:set(complex). " +
			"    nf_stabilizer(F, E, W) = " +
			"    {g:permutation(complex) | " +
			"        g ∈ nf_relative_group(F, E).carrier ∧ image(permutation_map(g), W) = W}",
	},
})}

var NfInertiaDef = nfInertiaDefThm{family.Define(registry.DefEntry{
	Name: "NfInertiaDef",
	Key:  "prop_17dbc595c41055b6",
	Deps: []registry.EntryLike{
		NfIntegersDef,
		NfStabilizerDef,
	},
	Const: "nf_inertia",
	Type:  "field_ops(complex) → field_ops(complex) → set(complex) → set(permutation(complex))",
	Equations: []string{
		"∀F:field_ops(complex). ∀E:field_ops(complex). ∀W:set(complex). " +
			"    nf_inertia(F, E, W) = " +
			"    {g:permutation(complex) | " +
			"        g ∈ nf_stabilizer(F, E, W) ∧ " +
			"        (∀x:complex. x ∈ nf_integers(E).carrier ⇒ permutation_map(g, x) - x ∈ W)}",
	},
})}

var NfFrobeniusDef = nfFrobeniusDefThm{family.Define(registry.DefEntry{
	Name: "NfFrobeniusDef",
	Key:  "prop_a09a22c29f336e1b",
	Deps: []registry.EntryLike{
		NfIntegersDef,
		NfStabilizerDef,
	},
	Const: "nf_frobenius",
	Type: "field_ops(complex) → " +
		"field_ops(complex) → " +
		"set(complex) → " +
		"set(complex) → " +
		"permutation(complex) → " +
		"bool",
	Equations: []string{
		"∀F:field_ops(complex). " +
			"∀E:field_ops(complex). " +
			"∀P:set(complex). " +
			"∀W:set(complex). " +
			"∀g:permutation(complex). " +
			"    nf_frobenius(F, E, P, W, g) ⇔ " +
			"    g ∈ nf_stabilizer(F, E, W) ∧ " +
			"    (∀x:complex. " +
			"        x ∈ nf_integers(E).carrier ⇒ " +
			"        permutation_map(g, x) - " +
			"        monoid_pow(complex_mul, complex_of_real(&1), x, number_ideal_norm(field_ring(F), P)) ∈ " +
			"        W)",
	},
})}

var NfFrobWeightDef = nfFrobWeightDefThm{family.Define(registry.DefEntry{
	Name: "NfFrobWeightDef",
	Key:  "prop_8958163a2fc7380a",
	Deps: []registry.EntryLike{
		NfAboveDef,
		NfIntegersDef,
		NfUnramifiedDef,
		NfWeightDef,
	},
	Const: "nf_frob_weight",
	Type:  "field_ops(complex) → permutation(complex) → num → real",
	Equations: []string{
		"∀K:field_ops(complex). ∀g:permutation(complex). ∀p:num. " +
			"    nf_frob_weight(K, g, p) = " +
			"    COND(nf_unramified(K, p), " +
			"        real_sum({P:set(complex) | " +
			"                P ∈ nf_above(K, p) ∧ " +
			"                (∀x:complex. " +
			"                    x ∈ nf_integers(K).carrier ⇒ " +
			"                    permutation_map(g, x) - " +
			"                    monoid_pow(complex_mul, complex_of_real(&1), x, p) ∈ " +
			"                    P)}, " +
			"            nf_weight(K)), " +
			"        &0)",
	},
})}

var NfBoxDef = nfBoxDefThm{family.Define(registry.DefEntry{
	Name: "NfBoxDef",
	Key:  "prop_27256c89b61a126b",
	Deps: []registry.EntryLike{
		NfEmbeddingsDef,
		NfIntegersDef,
	},
	Const: "nf_box",
	Type:  "field_ops(complex) → real → set(complex)",
	Equations: []string{
		"∀K:field_ops(complex). ∀r:real. " +
			"    nf_box(K, r) = " +
			"    {x:complex | " +
			"        x ∈ nf_integers(K).carrier ∧ (∀u:(complex → complex). u ∈ nf_embeddings(K) ⇒ |u(x)| ≤ r)}",
	},
})}

var NfCoordinatesDef = nfCoordinatesDefThm{family.Define(registry.DefEntry{
	Name: "NfCoordinatesDef",
	Key:  "prop_87c2d5d86409f06",
	Deps: []registry.EntryLike{
		NfDegreeDef,
	},
	Const: "nf_coordinates",
	Type:  "field_ops(complex) → (num → complex) → complex → (num → int)",
	Equations: []string{
		"∀K:field_ops(complex). ∀b:(num → complex). ∀x:complex. " +
			"    nf_coordinates(K, b, x) = " +
			"    εc:(num → int). " +
			"        x = " +
			"        module_sum(complex_add, " +
			"            complex_of_real(&0), " +
			"            {j:num | j < nf_degree(K)}, " +
			"            λj:num. complex_of_real(real_of_int(c(j))) * b(j)) ∧ " +
			"        (∀j:num. nf_degree(K) ≤ j ⇒ c(j) = int_of_num(0))",
	},
})}

// NfCombinationDef — the combination of the first n of the complex numbers
// b with the integer coefficients c.
var NfCombinationDef = nfCombinationDefThm{family.Define(registry.DefEntry{
	Name:  "NfCombinationDef",
	Key:   "prop_87eaafb4cefb7ffb",
	Const: "nf_combination",
	Type:  "(num → complex) → num → (num → int) → complex",
	Equations: []string{
		"∀b:(num → complex). ∀n:num. ∀c:(num → int). " +
			"    nf_combination(b, n, c) = " +
			"    module_sum(complex_add, &0, {j:num | j < n}, λj:num. &real_of_int(c(j)) * b(j))",
	},
	Reading: "With b an integral basis of a number field K and n its degree these are the " +
		"algebraic integers of K, each exactly once (CoordinateExpansion, IntegerCombinationIntegral, " +
		"IntegerCombinationUnique), and nf_coordinates(K, b, x) are the coefficients of x.",
})}

var NfLocalizedDef = nfLocalizedDefThm{family.Define(registry.DefEntry{
	Name: "NfLocalizedDef",
	Key:  "prop_bcfbb204aef16c60",
	Deps: []registry.EntryLike{
		NfIntegersDef,
	},
	Const: "nf_localized",
	Type:  "field_ops(complex) → field_ops(complex) → set(complex) → set(complex)",
	Equations: []string{
		"∀F:field_ops(complex). ∀E:field_ops(complex). ∀P:set(complex). " +
			"    nf_localized(F, E, P) = " +
			"    {x:complex | " +
			"        x ∈ E.carrier ∧ " +
			"        (∃a:complex. a ∈ nf_integers(F).carrier ∖ P ∧ x * a ∈ nf_integers(E).carrier)}",
	},
})}

var NfConjugatesDef = nfConjugatesDefThm{family.Define(registry.DefEntry{
	Name: "NfConjugatesDef",
	Key:  "prop_ceb8b30bd05a4079",
	Deps: []registry.EntryLike{
		NfGroupDef,
	},
	Const: "nf_conjugates",
	Type:  "field_ops(complex) → permutation(complex) → set(permutation(complex))",
	Equations: []string{
		"∀K:field_ops(complex). ∀g:permutation(complex). " +
			"    nf_conjugates(K, g) = " +
			"    image(λh:permutation(complex). nf_group(K).mul(nf_group(K).mul(h, g), nf_group(K).inv(h)), " +
			"        nf_group(K).carrier)",
	},
})}
