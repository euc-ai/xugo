package local_fields

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field_norm"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field_trace"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_places"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/separable_trace_norm"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/valuation_order"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/adic_integers"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ideal_colength"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ideal_factorization"
	"github.com/euc-ai/xugo/library/proofs/sets/representative_host"
	"github.com/euc-ai/xugo/library/proofs/topology/complete_metric"
	"github.com/euc-ai/xugo/library/proofs/vector/determinant"
	"github.com/euc-ai/xugo/library/registry"
)

var AdicCompletion = adicCompletionThm{family.Add(registry.ProofEntry{
	Name: "AdicCompletion",
	Key:  "prop_a16b084bf6fd0ea3",
	Reading: "At each finite place the completion admits a dense field " +
		"embedding, a complete discrete valuation and a uniformizer of order one.",
	Deps: []registry.EntryLike{
		number_field_places.Places,
		number_field_places.LocalizedIntegerModule,
		number_field_places.RelativePrimeSplitting,
		representative_host.RepresentativeHost,
		valuation_order.ValuationOrderDef,
		valuation_order.InverseOrder,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(complex). ∀P:set(complex).",
		Hypotheses: []string{
			"nf_host(K)",
			"nf_prime(K, P)",
		},
		Conclusion: "adic_model(K, P, adic_field(K, P), adic_order(K, P), adic_map(K, P)) ∧ " +
			"(∃t:complex. t ∈ field_units(adic_field(K, P)).carrier ∧ adic_order(K, P, t) = int_of_num(1))",
	},
		"H39 · §3 · Arith/Local/Adic. Encode Cauchy sequences in the fixed host, choose "+
			"representatives of zero-distance classes and use eventual valuation stability "+
			"to invert nonzero classes. Normalize the discrete order separately from the "+
			"absolute value. Equality on the dense field determines continuous lifts."),
})}

var LocalResidueTower = localResidueTowerThm{family.Add(registry.ProofEntry{
	Name: "LocalResidueTower",
	Key:  "prop_27541bbd994a4c17",
	Reading: "Reduction from the global integers gives compatible isomorphisms 𝒪_F/𝔭ʳ ≅ 𝒪ᵥ/𝔭ᵥʳ. The " +
		"finite quotients yield the principal-unit filtration and compactness of the closed unit ball.",
	Deps: []registry.EntryLike{
		AdicCompletion,
		number_field_places.LocalizedIntegerModule,
		ideal_factorization.ComaximalIntersectionIsProduct,
		complete_metric.CompactCompleteTotallyBounded,
		adic_integers.AdicLimitModuleDef,
		adic_integers.AdicLimitLevelwiseIsomorphism,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(complex). ∀P:set(complex). ∀r:num.",
		Hypotheses: []string{
			"nf_host(K)",
			"nf_prime(K, P)",
			"0 < r",
		},
		Conclusion: "(∀x:complex. " +
			"    x ∈ nf_integers(K).carrier ⇒ " +
			"    (adic_map(K, P, x) ∈ adic_ideal(K, P, r) ⇔ x ∈ ideal_pow(nf_integers(K), P, r))) ∧ " +
			"(∀y:complex. " +
			"    y ∈ adic_ideal(K, P, 0) ⇒ " +
			"    ∃x:complex. " +
			"        x ∈ nf_integers(K).carrier ∧ " +
			"        adic_field(K, P).sub(y, adic_map(K, P, x)) ∈ adic_ideal(K, P, r)) ∧ " +
			"card(left_cosets(adic_field(K, P).add, adic_ideal(K, P, 0), adic_ideal(K, P, r))) = " +
			"number_ideal_norm(field_ring(K), P) ^ r ∧ " +
			"(∀a:(num → complex). " +
			"    (∀i:num. a(i) ∈ adic_ideal(K, P, 0)) ⇒ " +
			"    ∃y:complex. ∃k:(num → num). " +
			"        y ∈ adic_ideal(K, P, 0) ∧ " +
			"        (∀j:num. k(j) < k(suc(j))) ∧ " +
			"        (∀n:num. ∃m:num. ∀i:num. m ≤ i ⇒ adic_field(K, P).sub(a(k(i)), y) ∈ adic_ideal(K, P, n)))",
	},
		"H40 · §3 · Arith/Place/Residue. Invert denominators modulo 𝔭ʳ and use density to lift each "+
			"class. Read the kernel from the valuation. Check reduction between levels, including level "+
			"zero. Finite residue covers give total boundedness and completeness lifts compatible sequences."),
})}

var CompletionDegree = completionDegreeThm{family.Add(registry.ProofEntry{
	Name: "CompletionDegree",
	Key:  "prop_bc09441b741b189c",
	Reading: "For w above v, the completion embedding gives degree ef and multiplies " +
		"orders by e. The absolute value extends uniquely to the specified completed extension.",
	Deps: []registry.EntryLike{
		AdicCompletion,
		LocalResidueTower,
		number_field_places.Places,
		number_field_places.RelativePrimeSplitting,
		separable_trace_norm.TraceNormTransport,
	},
	Build: family.Card(Statement{
		Binders: "∀F E:field_ops(complex). ∀P W:set(complex).",
		Hypotheses: []string{
			"nf_extension(F, E)",
			"nf_prime(F, P)",
			"W ∈ nf_fibre(F, E, P)",
		},
		Conclusion: "trace_base_map(adic_field(F, P), adic_field(E, W), adic_lift(F, E, P, W)) ∧ " +
			"extension_degree(adic_field(E, W), adic_base(F, E, P, W), adic_field(E, W).carrier) = " +
			"nf_rel_e(F, E, P, W) * nf_rel_f(F, E, P, W) ∧ " +
			"(∀x:complex. x ∈ F.carrier ⇒ adic_lift(F, E, P, W, adic_map(F, P, x)) = adic_map(E, W, x)) ∧ " +
			"(∀x:complex. " +
			"    x ∈ field_units(adic_field(F, P)).carrier ⇒ " +
			"    adic_order(E, W, adic_lift(F, E, P, W, x)) = " +
			"    int_of_num(nf_rel_e(F, E, P, W)) * adic_order(F, P, x)) ∧ " +
			"(∀v:(complex → int). " +
			"    valuation_order(field_ring(adic_field(E, W)), v) ∧ " +
			"    (∀x:complex. " +
			"        x ∈ field_units(adic_field(F, P)).carrier ⇒ " +
			"        v(adic_lift(F, E, P, W, x)) = int_of_num(nf_rel_e(F, E, P, W)) * adic_order(F, P, x)) ⇒ " +
			"    ∀y:complex. y ∈ field_units(adic_field(E, W)).carrier ⇒ v(y) = adic_order(E, W, y))",
	},
		"H41 · §3 · Arith/Place/RelativeLemmas. Lift a residue basis uᵢ and take "+
			"uᵢπ_wʲ for 0 ≤ j < e. Separate minimal orders by j and exclude cancellation "+
			"modulo w. Successive approximation and completeness give spanning. Compare "+
			"norms on the compact unit sphere, then take powers and roots."),
})}

var LocalGlobalDecomposition = localGlobalDecompositionThm{family.Add(registry.ProofEntry{
	Name: "LocalGlobalDecomposition",
	Key:  "prop_c511d292071f22f8",
	Reading: "Scalar extension to Fᵥ decomposes the upper field into the finite product of " +
		"completions above v. The global norm becomes the product of local norms and the trace their sum.",
	Deps: []registry.EntryLike{
		CompletionDegree,
		number_field_places.Places,
		separable_trace_norm.TraceNormEmbeddings,
		separable_trace_norm.TraceNormTower,
		number_field_places.RelativePrimeSplitting,
		separable_trace_norm.TraceNormTransport,
		field_norm.FieldNormFromBasis,
		field_trace.FieldTraceFromBasis,
		determinant.DeterminantMultiplicative,
	},
	Build: family.Card(Statement{
		Binders: "∀F E:field_ops(complex). ∀P:set(complex). ∀x:complex.",
		Hypotheses: []string{
			"nf_extension(F, E)",
			"nf_prime(F, P)",
			"x ∈ E.carrier",
		},
		Conclusion: "adic_map(F, P, field_norm(field_ring(E), F.carrier, x)) = " +
			"module_sum(adic_field(F, P).mul, " +
			"    adic_field(F, P).one, " +
			"    nf_fibre(F, E, P), " +
			"    λW:set(complex). adic_norm(F, E, P, W, adic_map(E, W, x))) ∧ " +
			"adic_map(F, P, field_trace(E, F.carrier, x)) = " +
			"module_sum(adic_field(F, P).add, " +
			"    adic_field(F, P).zero, " +
			"    nf_fibre(F, E, P), " +
			"    λW:set(complex). adic_trace(F, E, P, W, adic_map(E, W, x))) ∧ " +
			"(∀b:(num → complex). ∀y:(set(complex) → complex). " +
			"    indexed_module_basis(restrict_ring(field_ring(E), F.carrier), " +
			"        regular_module(field_ring(E)), " +
			"        extension_degree(E, F.carrier, E.carrier), " +
			"        b) ∧ " +
			"    (∀W:set(complex). W ∈ nf_fibre(F, E, P) ⇒ y(W) ∈ adic_field(E, W).carrier) ⇒ " +
			"    ∃c:(num → complex). " +
			"        (∀i:num. " +
			"            i < extension_degree(E, F.carrier, E.carrier) ⇒ c(i) ∈ adic_field(F, P).carrier) ∧ " +
			"        (∀W:set(complex). " +
			"            W ∈ nf_fibre(F, E, P) ⇒ " +
			"            y(W) = " +
			"            module_sum(adic_field(E, W).add, " +
			"                adic_field(E, W).zero, " +
			"                {i:num | i < extension_degree(E, F.carrier, E.carrier)}, " +
			"                λi:num. " +
			"                    adic_field(E, W).mul(adic_lift(F, E, P, W, c(i)), adic_map(E, W, b(i))))))",
	},
		"H42 · §3 · Arith/Place/LocalGlobal. Use structure constants in an F-basis. Weak "+
			"approximation gives dense image and finite dimension gives closedness. The degree "+
			"sum gives injectivity. Take the determinant and trace of the block multiplication "+
			"matrix. Check archimedean factors and tower compatibility separately."),
})}

var DecompositionAction = decompositionActionThm{family.Add(registry.ProofEntry{
	Name: "DecompositionAction",
	Key:  "prop_bb4537cd793025fb",
	Reading: "The decomposition group of a finite Galois extension identifies with " +
		"the local Galois group, compatibly with residue action, inertia and Frobenius.",
	Deps: []registry.EntryLike{
		CompletionDegree,
		LocalGlobalDecomposition,
		LocalResidueTower,
		number_field_places.GaloisPrimeAction,
		separable_trace_norm.TraceNormTransport,
	},
	Build: family.Card(Statement{
		Binders: "∀F E:field_ops(complex). ∀P W:set(complex).",
		Hypotheses: []string{
			"nf_extension(F, E)",
			"nf_prime(F, P)",
			"W ∈ nf_fibre(F, E, P)",
			"galois_over(E, F.carrier, E.carrier)",
		},
		Conclusion: "(∃f:(permutation(complex) → permutation(complex)). " +
			"    group_isomorphism(restrict_group(nf_relative_group(F, E), nf_stabilizer(F, E, W)), " +
			"        adic_group(F, E, P, W), " +
			"        f) ∧ " +
			"    (∀g:permutation(complex). ∀x:complex. " +
			"        g ∈ nf_stabilizer(F, E, W) ∧ x ∈ E.carrier ⇒ " +
			"        permutation_map(f(g), adic_map(E, W, x)) = adic_map(E, W, permutation_map(g, x)))) ∧ " +
			"(∀g h:permutation(complex). " +
			"    g ∈ nf_stabilizer(F, E, W) ∧ " +
			"    h ∈ adic_group(F, E, P, W).carrier ∧ " +
			"    (∀x:complex. " +
			"        x ∈ E.carrier ⇒ " +
			"        permutation_map(h, adic_map(E, W, x)) = adic_map(E, W, permutation_map(g, x))) ⇒ " +
			"    (g ∈ nf_inertia(F, E, W) ⇔ " +
			"        ∀y:complex. " +
			"            y ∈ adic_ideal(E, W, 0) ⇒ " +
			"            adic_field(E, W).sub(permutation_map(h, y), y) ∈ adic_ideal(E, W, 1)) ∧ " +
			"    (nf_frobenius(F, E, P, W, g) ⇔ " +
			"        ∀y:complex. " +
			"            y ∈ adic_ideal(E, W, 0) ⇒ " +
			"            adic_field(E, W).sub(permutation_map(h, y), " +
			"                monoid_pow(adic_field(E, W).mul, " +
			"                    adic_field(E, W).one, " +
			"                    y, " +
			"                    number_ideal_norm(field_ring(F), P))) ∈ " +
			"            adic_ideal(E, W, 1)))",
	},
		"H43 · §3 · Arith/CFT/FieldLocal. Extend stabilizing automorphisms by continuity. The "+
			"dense field gives injectivity and the local degree ef equals the stabilizer order. "+
			"Compare first-level reductions and intersect stabilizers for intermediate fields."),
})}

var LocalNormOrder = localNormOrderThm{family.Add(registry.ProofEntry{
	Name: "LocalNormOrder",
	Key:  "prop_21731b35b2f1fb14",
	Reading: "With each uniformizer of order one, the local norm of x " +
		"≠ 0 has order f(w/v) times the order of x. It sends units to units.",
	Deps: []registry.EntryLike{
		AdicCompletion,
		LocalResidueTower,
		CompletionDegree,
		LocalGlobalDecomposition,
		separable_trace_norm.TraceNormTransport,
		ideal_colength.InvertibleIdealResidueLine,
		ideal_colength.InvertibleQuotientCardinality,
	},
	Build: family.Card(Statement{
		Binders: "∀F E:field_ops(complex). ∀P W:set(complex). ∀x:complex.",
		Hypotheses: []string{
			"nf_extension(F, E)",
			"nf_prime(F, P)",
			"W ∈ nf_fibre(F, E, P)",
			"x ∈ field_units(adic_field(E, W)).carrier",
		},
		Conclusion: "adic_order(F, P, adic_norm(F, E, P, W, x)) = " +
			"int_of_num(nf_rel_f(F, E, P, W)) * adic_order(E, W, x) ∧ " +
			"(x ∈ adic_units(E, W) ⇒ adic_norm(F, E, P, W, x) ∈ adic_units(F, P))",
	},
		"H01 · §3 · Arith/Place/Relative. Use the multiplication determinant on a local integral basis. "+
			"A unit acts invertibly. The cokernel for multiplication by π_w has (N𝔭)^f elements. Diagonalize "+
			"over the discrete valuation ring to read off the order, then take inverses for negative powers."),
})}
