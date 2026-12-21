package local_norm_index

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field_automorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field_norm"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/galois_correspondence"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/local_field_extension/completion_product"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/local_field_extension/local_decomposition_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/local_field_extension/local_field_extension"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/local_fields"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/separable_trace_norm"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/herbrand_quotient"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/formal_composition"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_multiplicity"
	"github.com/euc-ai/xugo/library/registry"
)

var DeepPrincipalUnits = deepPrincipalUnitsThm{family.Add(registry.ProofEntry{
	Name: "DeepPrincipalUnits",
	Key:  "prop_e9f3b1c1583d718",
	Reading: "With v(p) = e and n > e/(p−1), exponential and logarithm are inverse " +
		"equivariant group isomorphisms between 𝔭ⁿ and 1 + 𝔭ⁿ in the completion.",
	Deps: []registry.EntryLike{
		local_field_extension.CompletionDegree,
		local_fields.AdicCompletion,
		formal_composition.FormalExpLog,
		UltrametricSubstitution,
		nat_multiplicity.Legendre,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(complex). ∀P:set(complex). ∀n:num.",
		Hypotheses: []string{
			"nf_host(K)",
			"adic_deep(K, P, n)",
		},
		Conclusion: "(∃e l:(complex → complex). " +
			"    group_isomorphism( " +
			"        restrict_group(additive_group(field_ring(adic_field(K, P))), adic_ideal(K, P, n)), " +
			"        restrict_group(field_units(adic_field(K, P)), adic_principal(K, P, n)), " +
			"        e) ∧ " +
			"    (∀x:complex. " +
			"        x ∈ adic_ideal(K, P, n) ⇒ " +
			"        adic_series(adic_field(K, P), " +
			"            adic_order(K, P), " +
			"            adic_exponential(adic_field(K, P), x), " +
			"            e(x)) ∧ " +
			"        l(e(x)) = x) ∧ " +
			"    (∀a:complex. " +
			"        a ∈ adic_principal(K, P, n) ⇒ " +
			"        adic_series(adic_field(K, P), " +
			"            adic_order(K, P), " +
			"            adic_logarithm(adic_field(K, P), a), " +
			"            l(a)) ∧ " +
			"        e(l(a)) = a)) ∧ " +
			"(∀g:permutation(complex). ∀x a:complex. " +
			"    g ∈ " +
			"    field_automorphisms(adic_field(K, P), " +
			"        rational_image(adic_field(K, P)), " +
			"        adic_field(K, P).carrier) ∧ " +
			"    (∀y:complex. " +
			"        y ∈ field_units(adic_field(K, P)).carrier ⇒ " +
			"        adic_order(K, P, permutation_map(g, y)) = adic_order(K, P, y)) ∧ " +
			"    x ∈ adic_ideal(K, P, n) ∧ " +
			"    adic_series(adic_field(K, P), adic_order(K, P), adic_exponential(adic_field(K, P), x), a) ⇒ " +
			"    adic_series(adic_field(K, P), " +
			"        adic_order(K, P), " +
			"        adic_exponential(adic_field(K, P), permutation_map(g, x)), " +
			"        permutation_map(g, a)))",
	},
		"Apply ultrametric substitution and the leading-term valuation bounds. Continuous automorphisms "+
			"preserve the rational coefficients term by term. Keep the strict depth condition also at p = 2."),
})}

var LocalHerbrand = localHerbrandThm{family.Add(registry.ProofEntry{
	Name: "LocalHerbrand",
	Key:  "prop_511b1f310e4ad359",
	Reading: "For a finite cyclic local extension the Herbrand quotient is one on units and " +
		"the extension degree on the multiplicative group. The norm kernel is the image of σ−1.",
	Deps: []registry.EntryLike{
		DeepPrincipalUnits,
		herbrand_quotient.HerbrandQuotient,
		local_decomposition_group.DecompositionAction,
		galois_correspondence.CyclicNormalBasis,
		separable_trace_norm.TraceNormTransport,
		field_automorphism.Hilbert90ForGenerator,
	},
	Build: family.Card(Statement{
		Binders: "∀F E:field_ops(complex). ∀P W:set(complex). ∀s:permutation(complex).",
		Hypotheses: []string{
			"nf_cyclic(F, E)",
			"nf_prime(F, P)",
			"W ∈ nf_fibre(F, E, P)",
			"s ∈ adic_group(F, E, P, W).carrier",
			"cyclic_subgroup(adic_group(F, E, P, W), s) = adic_group(F, E, P, W).carrier",
		},
		Conclusion: "herbrand_quotient(adic_group(F, E, P, W), " +
			"    s, " +
			"    restrict_group(field_units(adic_field(E, W)), adic_units(E, W)), " +
			"    permutation_map, " +
			"    &1) ∧ " +
			"herbrand_quotient(adic_group(F, E, P, W), " +
			"    s, " +
			"    field_units(adic_field(E, W)), " +
			"    permutation_map, " +
			"    &card(adic_group(F, E, P, W).carrier)) ∧ " +
			"group_kernel(adic_field(F, P).one, " +
			"    field_units(adic_field(E, W)).carrier, " +
			"    adic_norm(F, E, P, W)) = " +
			"image(λx:complex. adic_field(E, W).div(permutation_map(s, x), x), " +
			"    field_units(adic_field(E, W)).carrier)",
	},
		"Identify the local action by decomposition groups. Logarithms turn deep units into a lattice "+
			"containing a scaled normal basis lattice of finite index. The induced lattice has zero Tate "+
			"groups and finite quotients have no effect. Use the valuation sequence and Hilbert 90."),
})}

var LocalNorm = localNormThm{family.Add(registry.ProofEntry{
	Name: "LocalNorm",
	Key:  "prop_9ee8a196058a895c",
	Reading: "In a cyclic local extension the norm image is open, has index " +
		"ef and contains all base units as unit norms in the unramified case.",
	Deps: []registry.EntryLike{
		completion_product.LocalNormOrder,
		herbrand_quotient.HerbrandQuotient,
		DeepPrincipalUnits,
		LocalHerbrand,
		local_field_extension.CompletionDegree,
		completion_product.LocalGlobalDecomposition,
		local_decomposition_group.DecompositionAction,
		separable_trace_norm.RelativeTraceNormValues,
		field_norm.FieldNormScalar,
	},
	Build: family.Card(Statement{
		Binders: "∀F E:field_ops(complex). ∀P W:set(complex).",
		Hypotheses: []string{
			"nf_cyclic(F, E)",
			"nf_prime(F, P)",
			"W ∈ nf_fibre(F, E, P)",
		},
		Conclusion: "(∃n:num. " +
			"    0 < n ∧ " +
			"    adic_principal(F, P, n) ⊆ " +
			"    image(adic_norm(F, E, P, W), field_units(adic_field(E, W)).carrier)) ∧ " +
			"card(left_cosets(adic_field(F, P).mul, " +
			"        field_units(adic_field(F, P)).carrier, " +
			"        image(adic_norm(F, E, P, W), field_units(adic_field(E, W)).carrier))) = " +
			"nf_rel_e(F, E, P, W) * nf_rel_f(F, E, P, W) ∧ " +
			"(nf_rel_e(F, E, P, W) = 1 ⇒ image(adic_norm(F, E, P, W), adic_units(E, W)) = adic_units(F, P))",
	},
		"For n = ef and m > v_F(p)/(p−1), write a in n𝔭ᵐ as nx. The norm of the embedded "+
			"exp(x) is exp(a), giving an open subgroup. The local Herbrand quotient gives "+
			"the index. When e = 1 the valuation quotient accounts for it all."),
})}
