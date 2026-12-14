package number_field_places

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/algebraic_closure"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field_extension"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field_trace"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/finite_field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/galois_correspondence"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/ideal_norm"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_ideals"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/ring_of_integers"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/rational_image"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/roots_of_unity"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/separable_trace_norm"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/trace_dual"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group_action"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/principal_ideal_domain"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ideal_colength"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ideal_factorization"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial_roots"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_transport"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/subring_localization"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_polynomial"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	"github.com/euc-ai/xugo/library/registry"
)

var FieldHost = fieldHostThm{family.Add(registry.ProofEntry{
	Name: "FieldHost",
	Key:  "prop_db3f2da434c81e46",
	Reading: "Any number field embeds in ℂ inside a finite normal closure. The isomorphism " +
		"onto its image transports integers, embeddings, ideal norms and counts at each norm.",
	Deps: []registry.EntryLike{
		number_field.NumberFieldDef,
		rational_image.RationalEmbedding,
		complex_polynomial.AlgebraicallyClosed,
		algebraic_closure.FiniteExtensionEmbedding,
		ring_transport.TransportFieldOn,
		ring_transport.TransportFieldHomomorphism,
		galois_correspondence.SeparableRootFieldGalois,
	},
	Build: family.Card(Statement{
		Binders: "∀F:field_ops(A).",
		Hypotheses: []string{
			"number_field(F)",
		},
		Conclusion: "(∃K L:field_ops(complex). ∃u:(A → complex). " +
			"    nf_host(K) ∧ " +
			"    nf_galois(L) ∧ " +
			"    K.carrier ⊆ L.carrier ∧ " +
			"    ring_isomorphism(field_ring(F), field_ring(K), u) ∧ " +
			"    image(u, nf_integers(F).carrier) = nf_integers(K).carrier ∧ " +
			"    (∀n:num. " +
			"        image(λI:set(A). image(u, I), nf_ideals(F, n)) = nf_ideals(K, n) ∧ " +
			"        card(nf_ideals(F, n)) = card(nf_ideals(K, n))) ∧ " +
			"    (∀v:(A → complex). " +
			"        v ∈ nf_embeddings(F) ⇒ " +
			"        ∃w:(complex → complex). " +
			"            w ∈ nf_embeddings(K) ∧ (∀x:A. x ∈ F.carrier ⇒ w(u(x)) = v(x)))) ∧ " +
			"(∀u:(A → complex). " +
			"    u ∈ nf_embeddings(F) ⇒ " +
			"    ∀I:set(A). " +
			"        ring_ideal(nf_integers(F), I) ∧ I ≠ {F.zero} ⇒ " +
			"        number_ideal_norm(field_ring(F), I) = " +
			"        number_ideal_norm(restrict_ring(complex_ring, image(u, F.carrier)), image(u, I)))",
	},
		"Z01 · §3 · Primes/Theorem. Embed the rational prime field and extend the embedding by algebraic "+
			"closedness. Transport integrality and norm through the image isomorphism. Adjoin all roots of "+
			"the minimal polynomials of finitely many generators to obtain a finite normal separable field."),
})}

var Places = placesThm{family.Add(registry.ProofEntry{
	Name: "Places",
	Key:  "prop_73dc03bc2482955",
	Reading: "A degree-d number field has d embeddings and Σ ef = d above each prime. " +
		"Finite places have norm p^f and discrete order. An integral basis gives two-sided " +
		"coordinate bounds and at most (2n+1)^d elements in the embedding box when Cr < n+1.",
	Deps: []registry.EntryLike{
		FieldHost,
		separable_trace_norm.TraceNormEmbeddings,
		number_ideals.NumberRingFactorization,
		ideal_norm.IdealNormMultiplicative,
		ring_of_integers.IntegralBasisExists,
		trace_dual.TraceDualFreeLattice,
		field_trace.CharZeroTraceNondegenerate,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(complex). ∀b:(num → complex).",
		Hypotheses: []string{
			"nf_host(K)",
			"integral_basis(field_ring(K), nf_degree(K), b)",
		},
		Conclusion: "finite(nf_embeddings(K)) ∧ " +
			"card(nf_embeddings(K)) = nf_degree(K) ∧ " +
			"(∀p:num. " +
			"    nat_prime(p) ⇒ " +
			"    finite(nf_above(K, p)) ∧ " +
			"    nat_sum(nf_above(K, p), λP:set(complex). nf_e(K, P) * nf_f(K, P)) = nf_degree(K)) ∧ " +
			"(∃C:real. " +
			"    &1 ≤ C ∧ " +
			"    (∀r:real. " +
			"        &0 ≤ r ⇒ " +
			"        finite(nf_box(K, r)) ∧ " +
			"        (∀n:num. C * r < &suc(n) ⇒ card(nf_box(K, r)) ≤ (2 * n + 1) ^ nf_degree(K)) ∧ " +
			"        (∀x:complex. " +
			"            x ∈ nf_box(K, r) ⇒ ∀i:num. |real_of_int(nf_coordinates(K, b, x, i))| ≤ C * r) ∧ " +
			"        (∀x:complex. " +
			"            x ∈ nf_integers(K).carrier ∧ " +
			"            (∀i:num. |real_of_int(nf_coordinates(K, b, x, i))| ≤ r) ⇒ " +
			"            x ∈ nf_box(K, C * r)))) ∧ " +
			"(∀P:set(complex). " +
			"    nf_prime(K, P) ⇒ " +
			"    nat_prime(nf_below(K, P)) ∧ " +
			"    P ∈ nf_above(K, nf_below(K, P)) ∧ " +
			"    0 < nf_e(K, P) ∧ " +
			"    0 < nf_f(K, P) ∧ " +
			"    number_ideal_norm(field_ring(K), P) = nf_below(K, P) ^ nf_f(K, P) ∧ " +
			"    valuation_order(field_ring(K), nf_order(K, P)))",
	},
		"N01 · §3.1 · LFunction/FinitePlace. Take the trace-dual basis in characteristic "+
			"zero. The identity cᵢ = Tr(xeᵢ*) bounds the integral coordinates, and the "+
			"original basis bounds each embedding. Use prime ideal factorization and finite "+
			"residue fields for e and f, then the relative degree sum."),
})}

var IntegralLabelCode = integralLabelCodeThm{family.Add(registry.ProofEntry{
	Name: "IntegralLabelCode",
	Key:  "prop_5cbbe72c9397d693",
	Reading: "A fixed integral basis gives an injection of 𝒪_K into " +
		"natural-number sequences preserving finite alphabet sizes. The same " +
		"labels work in characteristic zero and after coefficient reduction.",
	Deps: []registry.EntryLike{
		Places,
		site_tensor.SiteLabelsDef,
		site_tensor.LabelPairInjective,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(complex). ∀b:(num → complex).",
		Hypotheses: []string{
			"nf_host(K)",
			"integral_basis(field_ring(K), nf_degree(K), b)",
		},
		Conclusion: "∃f:(complex → num → num). ∃e:(int → num). " +
			"    injective_on(𝕌, e) ∧ " +
			"    (∀x:complex. ∀i:num. " +
			"        x ∈ nf_integers(K).carrier ⇒ f(x, i) = e(nf_coordinates(K, b, x, i))) ∧ " +
			"    injective_on(nf_integers(K).carrier, f) ∧ " +
			"    (∀T:set(complex). finite(T) ∧ T ⊆ nf_integers(K).carrier ⇒ card(image(f, T)) = card(T))",
	},
		"N20 · §5 · Primes/Digit/Coord. Encode each signed integral coordinate injectively "+
			"and pad the tail by zeros. Invert using uniqueness in the basis. Pair labels using "+
			"the pairing injection, keeping this encoding separate from residue operations."),
})}

var LocalizedIntegerModule = localizedIntegerModuleThm{family.Add(registry.ProofEntry{
	Name: "LocalizedIntegerModule",
	Key:  "prop_cc2c8c1dd58d7e38",
	Reading: "At a nonzero finite prime v, the localized base ring is a discrete " +
		"valuation ring. The localized upper integers form a free module of rank " +
		"[E:F] over it. Localization preserves the residue rings at all powers.",
	Deps: []registry.EntryLike{
		Places,
		subring_localization.LocalRingSubring,
		subring_localization.LocalPowerContraction,
		number_ideals.NumberRingFactorization,
		principal_ideal_domain.FiniteTorsionFreeFree,
		ring_of_integers.IntegralBasisExists,
	},
	Build: family.Card(Statement{
		Binders: "∀F E:field_ops(complex). ∀P:set(complex).",
		Hypotheses: []string{
			"nf_extension(F, E)",
			"nf_prime(F, P)",
		},
		Conclusion: "(∃t:complex. " +
			"    t ∈ P ∧ " +
			"    nf_order(F, P, t) = int_of_num(1) ∧ " +
			"    (∀x:complex. " +
			"        x ∈ F.carrier ⇒ " +
			"        (x ∈ nf_localized(F, F, P) ⇔ x = &0 ∨ int_of_num(0) ≤ nf_order(F, P, x)))) ∧ " +
			"(∃b:(num → complex). " +
			"    indexed_module_basis(restrict_ring(complex_ring, nf_localized(F, F, P)), " +
			"        restrict_module(regular_module(complex_ring), nf_localized(F, E, P)), " +
			"        extension_degree(E, F.carrier, E.carrier), " +
			"        b)) ∧ " +
			"(∀r:num. ∀x:complex. " +
			"    x ∈ nf_localized(F, E, P) ⇒ " +
			"    ∃a:complex. " +
			"        a ∈ nf_integers(E).carrier ∧ " +
			"        (∀W:set(complex). " +
			"            W ∈ nf_fibre(F, E, P) ⇒ x = a ∨ int_of_num(r) ≤ nf_order(E, W, x - a))) ∧ " +
			"(∀r:num. ∀x:complex. " +
			"    x ∈ nf_integers(E).carrier ⇒ " +
			"    (x ∈ ideal_pow(nf_integers(E), ideal_span(nf_integers(E), P), r) ⇔ " +
			"        ∀W:set(complex). " +
			"            W ∈ nf_fibre(F, E, P) ⇒ " +
			"            x = &0 ∨ int_of_num(r * nf_rel_e(F, E, P, W)) ≤ nf_order(E, W, x))) ∧ " +
			"(local_ring_on(restrict_ring(complex_ring, nf_localized(F, F, P))) ∧ " +
			"    principal_ideal_domain(restrict_ring(complex_ring, nf_localized(F, F, P))) ∧ " +
			"    ¬field_on(restrict_field(complex_field_ops, nf_localized(F, F, P))))",
	},
		"N21 · §3 · Place/LocalGlobal. Choose a uniformizer in v outside v². Minimum order "+
			"generates each nonzero ideal and denominators are invertible modulo vʳ. An "+
			"integral basis gives finite generation and the field embedding gives torsion "+
			"freeness. Take a free basis over the principal ideal domain and clear denominators."),
})}

var RelativePrimeSplitting = relativePrimeSplittingThm{family.Add(registry.ProofEntry{
	Name: "RelativePrimeSplitting",
	Key:  "prop_8aaefc9f375cc641",
	Reading: "For a finite extension, Σ_{w∣v} e(w/v)f(w/v) = [E:F]. Ramification " +
		"indices and residue degrees multiply along towers and orders restrict with factor e.",
	Deps: []registry.EntryLike{
		LocalizedIntegerModule,
		Places,
		ideal_factorization.ComaximalDecomposition,
		ideal_factorization.ComaximalIntersectionIsProduct,
		field_extension.TowerLaw,
		finite_field.FiniteExtensionSize,
		ideal_colength.InvertibleIdealResidueLine,
		ideal_colength.InvertibleQuotientCardinality,
	},
	Build: family.Card(Statement{
		Binders: "∀F E:field_ops(complex). ∀P W:set(complex).",
		Hypotheses: []string{
			"nf_extension(F, E)",
			"nf_prime(F, P)",
			"W ∈ nf_fibre(F, E, P)",
		},
		Conclusion: "finite(nf_fibre(F, E, P)) ∧ " +
			"nat_sum(nf_fibre(F, E, P), λV:set(complex). nf_rel_e(F, E, P, V) * nf_rel_f(F, E, P, V)) = " +
			"extension_degree(E, F.carrier, E.carrier) ∧ " +
			"nf_e(E, W) = nf_e(F, P) * nf_rel_e(F, E, P, W) ∧ " +
			"nf_f(E, W) = nf_f(F, P) * nf_rel_f(F, E, P, W) ∧ " +
			"(∀x:complex. " +
			"    x ∈ F.carrier ∧ x ≠ &0 ⇒ " +
			"    nf_order(E, W, x) = int_of_num(nf_rel_e(F, E, P, W)) * nf_order(F, P, x)) ∧ " +
			"(∀L:field_ops(complex). ∀U:set(complex). " +
			"    nf_extension(E, L) ∧ U ∈ nf_fibre(E, L, W) ⇒ " +
			"    nf_rel_e(F, L, P, U) = nf_rel_e(F, E, P, W) * nf_rel_e(E, L, W, U) ∧ " +
			"    nf_rel_f(F, L, P, U) = nf_rel_f(F, E, P, W) * nf_rel_f(E, L, W, U))",
	},
		"N22 · §3 · Place/LocalGlobal. Reduce the localized free module modulo v. Split by the "+
			"Chinese remainder theorem into components modulo wᵉ. Each adjacent quotient has dimension "+
			"one over k_w, contributing f over k_v. Use invertible ideal multiplication to compare "+
			"successive indices, then compare ideal extension and residue degrees in the tower."),
})}

var ProductFormula = productFormulaThm{family.Add(registry.ProofEntry{
	Name: "ProductFormula",
	Key:  "prop_51e651246624b9eb",
	Reading: "The weighted sum of logarithmic absolute values of a nonzero " +
		"scalar is zero. Normalized local weights sum compatibly under extension.",
	Deps: []registry.EntryLike{
		Places,
		separable_trace_norm.EmbeddingFibres,
		separable_trace_norm.TraceNormEmbeddings,
		separable_trace_norm.TraceNormTower,
		RelativePrimeSplitting,
		ideal_norm.PrincipalIdealIndexAbsNorm,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(complex). ∀x:complex.",
		Hypotheses: []string{
			"nf_host(K)",
			"x ∈ K.carrier",
			"x ≠ &0",
		},
		Conclusion: "finite({P:set(complex) | nf_prime(K, P) ∧ nf_order(K, P, x) ≠ int_of_num(0)}) ∧ " +
			"real_sum(nf_embeddings(K), λu:(complex → complex). log(|u(x)|)) / &nf_degree(K) + " +
			"real_sum({P:set(complex) | nf_prime(K, P) ∧ nf_order(K, P, x) ≠ int_of_num(0)}, " +
			"    λP:set(complex). nf_weight(K, P) * nf_log_abs(K, P, x)) = " +
			"&0 ∧ " +
			"(∀E:field_ops(complex). ∀P:set(complex). " +
			"    nf_extension(K, E) ∧ nf_prime(K, P) ⇒ " +
			"    real_sum(nf_fibre(K, E, P), nf_weight(E)) = nf_weight(K, P)) ∧ " +
			"(∀E:field_ops(complex). ∀P W:set(complex). " +
			"    nf_extension(K, E) ∧ nf_prime(K, P) ∧ W ∈ nf_fibre(K, E, P) ⇒ " +
			"    nf_log_abs(E, W, x) = nf_log_abs(K, P, x))",
	},
		"N02 · §4.3 · Price/Arch. Compare the principal ideal norm with the product over embeddings, "+
			"then take quotients for fractional elements. Count a complex place with its local degree."),
})}

var GaloisPrimeAction = galoisPrimeActionThm{family.Add(registry.ProofEntry{
	Name: "GaloisPrimeAction",
	Key:  "prop_b59b32f7c32ef85",
	Reading: "Primes above v in a finite Galois extension form one orbit. The " +
		"decomposition group has order ef and maps onto the residue Galois group " +
		"with inertia kernel of order e. Unramified arithmetic Frobenius is unique.",
	Deps: []registry.EntryLike{
		LocalizedIntegerModule,
		RelativePrimeSplitting,
		separable_trace_norm.TraceNormEmbeddings,
		galois_correspondence.GaloisIffCard,
		galois_correspondence.GaloisNormProduct,
		group_action.OrbitStabilizer,
		finite_field.FrobeniusRingHomomorphism,
		finite_field.FiniteFieldPerfect,
		polynomial_roots.RootBound,
		roots_of_unity.FiniteFieldUnitsCyclic,
	},
	Build: family.Card(Statement{
		Binders: "∀F E:field_ops(complex). ∀P W:set(complex).",
		Hypotheses: []string{
			"nf_extension(F, E)",
			"nf_prime(F, P)",
			"W ∈ nf_fibre(F, E, P)",
			"galois_over(E, F.carrier, E.carrier)",
		},
		Conclusion: "image(λg:permutation(complex). image(permutation_map(g), W), " +
			"    nf_relative_group(F, E).carrier) = " +
			"nf_fibre(F, E, P) ∧ " +
			"card(nf_stabilizer(F, E, W)) = nf_rel_e(F, E, P, W) * nf_rel_f(F, E, P, W) ∧ " +
			"card(nf_inertia(F, E, W)) = nf_rel_e(F, E, P, W) ∧ " +
			"(∃g:permutation(complex). " +
			"    nf_frobenius(F, E, P, W, g) ∧ " +
			"    (nf_rel_e(F, E, P, W) = 1 ⇒ " +
			"        ∀h:permutation(complex). nf_frobenius(F, E, P, W, h) ⇒ h = g)) ∧ " +
			"(∀u:(set(complex) → set(complex)). " +
			"    ring_isomorphism(ideal_quotient_ring(nf_integers(E), W), " +
			"        ideal_quotient_ring(nf_integers(E), W), " +
			"        u) ∧ " +
			"    (∀x:complex. " +
			"        x ∈ nf_integers(F).carrier ⇒ " +
			"        u(ideal_quotient_projection(nf_integers(E), W, x)) = " +
			"        ideal_quotient_projection(nf_integers(E), W, x)) ⇒ " +
			"    ∃g:permutation(complex). " +
			"        g ∈ nf_stabilizer(F, E, W) ∧ " +
			"        (∀y:complex. " +
			"            y ∈ nf_integers(E).carrier ⇒ " +
			"            u(ideal_quotient_projection(nf_integers(E), W, y)) = " +
			"            ideal_quotient_projection(nf_integers(E), W, permutation_map(g, y))))",
	},
		"N23 · §3 · Arith/CFT/FieldLocal. Rule out separate orbits by the Chinese remainder theorem "+
			"and conjugate norms. Lift a nonzero residue generator with other components zero and reduce "+
			"its conjugate polynomial at w. Nonzero Frobenius conjugates must come from the stabilizer."),
})}

var FrobeniusWeight = frobeniusWeightThm{family.Add(registry.ProofEntry{
	Name: "FrobeniusWeight",
	Key:  "prop_34f8e3b3bdd17753",
	Reading: "At an unramified prime the local weight assigned to g is the " +
		"indicator of its Frobenius conjugacy class divided by the class size.",
	Deps: []registry.EntryLike{
		Places,
		GaloisPrimeAction,
		finite_field.FrobeniusRingHomomorphism,
		group_action.OrbitStabilizer,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(complex). ∀g:permutation(complex). ∀p:num. ∀P:set(complex).",
		Hypotheses: []string{
			"nf_host(K)",
			"nf_galois(K)",
			"g ∈ nf_group(K).carrier",
			"nf_unramified(K, p)",
			"P ∈ nf_above(K, p)",
		},
		Conclusion: "nf_frob_weight(K, g, p) = " +
			"COND(∃h:permutation(complex). " +
			"        h ∈ nf_conjugates(K, g) ∧ " +
			"        (∀x:complex. " +
			"            x ∈ nf_integers(K).carrier ⇒ " +
			"            permutation_map(h, x) - monoid_pow(complex_mul, complex_of_real(&1), x, p) ∈ P), " +
			"    &1 / &card(nf_conjugates(K, g)), " +
			"    &0)",
	},
		"N03 · §3.1 · Primes/FrobAPI. Count embeddings by orbit and stabilizer. For g = h⁻¹ the "+
			"arithmetic Frobenius congruence gives h(x)ᵖ ≡ x modulo the chosen place for integral x."),
})}
