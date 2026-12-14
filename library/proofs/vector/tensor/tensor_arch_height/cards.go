package tensor_arch_height

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/cyclotomic"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field_extension"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_lattice"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_places"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/ring_of_integers"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/unit_theorem"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/roots_of_unity"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/separable_trace_norm"
	"github.com/euc-ai/xugo/library/proofs/probability/finite_probability"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/chunk_boundary"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_blocked_spectrum"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_cube"
	"github.com/euc-ai/xugo/library/registry"
)

var LargeExtension = largeExtensionThm{family.Add(registry.ProofEntry{
	Name: "LargeExtension",
	Key:  "prop_b12abe8232d93a05",
	Reading: "For a number field E containing i and positive B′,δ there is a finite extension L " +
		"in the same host with ([L:E]−1)δ > B′ and a designated extension at every archimedean place.",
	Deps: []registry.EntryLike{
		number_field_places.FieldHost,
		number_field_places.Places,
		cyclotomic.CyclotomicIrreducible,
		roots_of_unity.PrimitiveRootsArePowers,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(complex). ∀B d:real.",
		Hypotheses: []string{
			"nf_host(K)",
			"complex_i ∈ K.carrier",
			"&0 < B",
			"&0 < d",
		},
		Conclusion: "∃L:field_ops(complex). ∃f:((complex → complex) → complex → complex). " +
			"    nf_extension(K, L) ∧ " +
			"    B < (&extension_degree(L, K.carrier, L.carrier) - &1) * d ∧ " +
			"    tensor_arch_lifts(K, L, f)",
	},
		"A44 · §4 · Arith/Geometry/Transference. Adjoin a primitive root of unity "+
			"of large prime order p. Choose p using [L:E] ≥ (p−1)/[E:ℚ]. Choose one "+
			"representative per conjugate pair and enumerate its extensions."),
})}

var UnitBalancedLifts = unitBalancedLiftsThm{family.Add(registry.ProofEntry{
	Name: "UnitBalancedLifts",
	Key:  "prop_47b6a67dd7469855",
	Reading: "For large lengths l, entries bounded by exp(Cl) have finitely supported " +
		"random integral lifts. At the selected embeddings the error is at most exp(−B′l). " +
		"Elsewhere the mean is zero and the modulus at most exp(δl). Scalars use l = n.",
	Deps: []registry.EntryLike{
		LargeExtension,
		unit_theorem.UnitLattice,
		number_field_places.Places,
		number_field_lattice.MinkowskiLattice,
		finite_probability.FiniteProductL2,
		ring_of_integers.IntegralBasisExists,
	},
	Build: family.Card(Statement{
		Binders: "∀K L:field_ops(complex). ∀B d C:real. ∀f:((complex → complex) → complex → complex).",
		Hypotheses: []string{
			"nf_host(K)",
			"complex_i ∈ K.carrier",
			"nf_extension(K, L)",
			"tensor_arch_lifts(K, L, f)",
			"&0 < B",
			"&0 < d",
			"B < (&extension_degree(L, K.carrier, L.carrier) - &1) * d",
		},
		Conclusion: "∃N:num. ∀l:num. " +
			"    N ≤ l ⇒ " +
			"    ∀x:complex. " +
			"        x ∈ K.carrier ∧ (∀u:(complex → complex). u ∈ nf_arch(K) ⇒ |u(x)| ≤ exp(C * &l)) ⇒ " +
			"        ∃A:set(complex). ∃p:(complex → real). " +
			"            finite(A) ∧ " +
			"            A ⊆ ring_of_integers(field_ring(L)) ∧ " +
			"            real_sum(A, p) = &1 ∧ " +
			"            (∀y:complex. y ∈ A ⇒ &0 ≤ p(y)) ∧ " +
			"            (∀u v:(complex → complex). " +
			"                u ∈ nf_arch(K) ∧ " +
			"                v ∈ nf_embeddings(L) ∧ " +
			"                (∀z:complex. z ∈ K.carrier ⇒ v(z) = u(z)) ⇒ " +
			"                (v = f(u) ⇒ ∀y:complex. y ∈ A ⇒ |v(y) - u(x)| ≤ exp(-(B * &l))) ∧ " +
			"                (v ≠ f(u) ⇒ " +
			"                    (∀y:complex. y ∈ A ⇒ |v(y)| ≤ exp(d * &l)) ∧ " +
			"                    module_sum(complex_add, " +
			"                        complex_of_real(&0), " +
			"                        A, " +
			"                        λy:complex. complex_of_real(p(y)) * v(y)) = " +
			"                    complex_of_real(&0)))",
	},
		"A17 · §4 · Schanuel/TensorHeight/Amplification. Fix L from A44 and apply Z05. Subtract "+
			"the positive weighted mean from the logarithmic tolerances and scale the entire "+
			"integral basis by one unit. Expand the distinguished targets and remaining zeros in "+
			"this real basis. Round each coefficient independently and without bias to neighbouring "+
			"integers. Finite ranges of lengths yield finite tables with product weights."),
})}

var TileTail = tileTailThm{family.Add(registry.ProofEntry{
	Name: "TileTail",
	Key:  "prop_5fcf5dd47a1a63d6",
	Reading: "The nth power splits over the base field by the total number " +
		"of cheap tile factors. The negative part has Euclidean norm at most " +
		"exp(−10an) at every embedding, independent of the subsequent chunking.",
	Deps: []registry.EntryLike{
		chunk_boundary.DyadicTile,
		tensor_cube.ModularCubeLower,
		chunk_boundary.BoundaryComparison,
		tensor_cube.CubeScaffold,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(complex). " +
			"∀S:set(num → real). " +
			"∀T X Z Y:site_tensor(complex, num → real). " +
			"∀W:set(num → real). " +
			"∀N J:num. " +
			"∀U:set(num → real). " +
			"∀F:site_tensor(complex, num → real). " +
			"∀f:(num → (num → real) → num → real). " +
			"∀C m n a:num. " +
			"∀α M:real.",
		Hypotheses: []string{
			"nf_host(K)",
			"complex_i ∈ K.carrier",
			"tensor_split(K, S, T, X, Z)",
			"cube_scaffold(S, W, C, N, J, U, F, f)",
			"site_tensor_on(field_ring(K), W, Y)",
			"0 < m",
			"0 < n",
			"a = m * N * J",
			"&0 < α",
			"α < &1",
			"∀t:real. " +
				"    &0 ≤ t ∧ t ≤ α ∧ site_nonzero(complex_ring, X) ∧ (&0 < t ⇒ site_nonzero(complex_ring, Z)) ⇒ " +
				"    ∀v:(complex → complex). " +
				"        v ∈ nf_embeddings(K) ⇒ " +
				"        (&1 - t) * log(tensor_arch_norm(S, X, v)) + t * log(tensor_arch_norm(S, Z, v)) ≤ " +
				"        -real_of_num(100)",
			"∀v:(complex → complex). v ∈ nf_embeddings(K) ⇒ tensor_arch_norm(W, Y, v) ≤ exp(M)",
			"&(m * C) * log(real_of_num(2)) / &2 + M ≤ &80 * &(m * N)",
		},
		Conclusion: "∃P Q:site_tensor(complex, num → real). " +
			"    tensor_split(K, " +
			"        U, " +
			"        modular_power(site_product(complex_ring, " +
			"                modular_power(cube_grid_product(S, T, N, J, U, F, f), m), " +
			"                modular_power(Y, J)), " +
			"            n), " +
			"        P, " +
			"        Q) ∧ " +
			"    P.coeff = arch_part(S, X, Z, Y, N, J, U, F, f, m, n, α, ⊤) ∧ " +
			"    Q.coeff = arch_part(S, X, Z, Y, N, J, U, F, f, m, n, α, ⊥) ∧ " +
			"    (∀v:(complex → complex). " +
			"        v ∈ nf_embeddings(K) ⇒ tensor_arch_norm(U, Q, v) ≤ exp(-real_of_num(10) * &(a * n)))",
	},
		"A67 · §4 · Schanuel/TensorHeight/Weights. Expand the an labelled occurrences in their "+
			"original product order. Sum one subset family for each side of the threshold, omitting "+
			"zero products. Each negative choice pays at most exp(−100an) before the scaffold and "+
			"boundary. Bound the binary scaffold by the square root of its support and the boundary "+
			"by exp(MJn). Absorb both costs and the at most 2^(an) choices into the common margin."),
})}

var LiftExpansion = liftExpansionThm{family.Add(registry.ProofEntry{
	Name: "LiftExpansion",
	Key:  "prop_de164155dcc34427",
	Reading: "Coarsen seeds into blocks of length d to 3d. The truncated difference " +
		"expansion takes at most 3^⌊n/d⌋ signed products. A fixed extension basis " +
		"produces a single base-field table and at most [L:K]^(s⌊n/d⌋) terms per product.",
	Deps: []registry.EntryLike{
		chunk_boundary.BoundaryComparison,
		LargeExtension,
		TileTail,
		UnitBalancedLifts,
		field_extension.TowerLaw,
	},
	Build: family.Card(Statement{
		Binders: "∀K L:field_ops(complex). " +
			"∀S:set(num → real). " +
			"∀A:set((num → real) → (num → num) → (num → num) → complex). " +
			"∀β:(num → complex). " +
			"∀d:num. " +
			"∀θ:real.",
		Hypotheses: []string{
			"nf_extension(K, L)",
			"finite(S)",
			"arch_table_over(L, S, A)",
			"indexed_module_basis(field_ring(K), " +
				"    regular_module(field_ring(L)), " +
				"    extension_degree(L, K.carrier, L.carrier), " +
				"    β)",
			"0 < d",
			"&0 ≤ θ",
			"θ ≤ &1",
		},
		Conclusion: "∃B:set((num → real) → (num → num) → (num → num) → complex). " +
			"    arch_table_over(K, S, B) ∧ " +
			"    (∀n:num. ∀s:(num → num). " +
			"        d ≤ n ∧ modular_seed(n, d, s) ⇒ " +
			"        ∃p:(num → num). " +
			"            arch_packing(n, d, s, p) ∧ " +
			"            (∀H:((num → real) → (num → num) → (num → num) → complex). " +
			"                arch_factor(S, n, d, p, A, H) ⇒ " +
			"                ∃m:num. " +
			"                ∃a:(num → complex). " +
			"                ∃G:(num → (num → real) → (num → num) → (num → num) → complex). " +
			"                    m ≤ extension_degree(L, K.carrier, L.carrier) ^ (card(S) * div(n, d)) ∧ " +
			"                    (∀j:num. " +
			"                        j < m ⇒ " +
			"                        arch_factor(S, n, d, p, B, G(j)) ∧ " +
			"                        (∃b:(num → num). ∃t:num. " +
			"                            t ≤ card(S) * div(n, d) ∧ " +
			"                            (∀i:num. " +
			"                                i < t ⇒ b(i) < extension_degree(L, K.carrier, L.carrier)) ∧ " +
			"                            a(j) = " +
			"                            module_sum(complex_mul, " +
			"                                complex_of_real(&1), " +
			"                                {i:num | i < t}, " +
			"                                λi:num. β(b(i))))) ∧ " +
			"                    (∀x y:((num → real) → num → num). " +
			"                        module_sum(complex_mul, " +
			"                            complex_of_real(&1), " +
			"                            S, " +
			"                            λu:(num → real). H(u, x(u), y(u))) = " +
			"                        module_sum(complex_add, " +
			"                            complex_of_real(&0), " +
			"                            {j:num | j < m}, " +
			"                            λj:num. " +
			"                                a(j) * " +
			"                                module_sum(complex_mul, " +
			"                                    complex_of_real(&1), " +
			"                                    S, " +
			"                                    λu:(num → real). G(j)(u, x(u), y(u)))))) ∧ " +
			"            (∀f g:(num → (num → real) → (num → num) → (num → num) → complex). " +
			"                (∀j:num. j ∈ image(p, {j:num | j < n}) ⇒ f(j) ∈ A ∧ g(j) ∈ A) ⇒ " +
			"                ∃k:num. " +
			"                ∃c:(num → complex). " +
			"                ∃F:(num → (num → real) → (num → num) → (num → num) → complex). " +
			"                    k ≤ 3 ^ div(n, d) ∧ " +
			"                    (∀j:num. " +
			"                        j < k ⇒ " +
			"                        (c(j) = complex_of_real(&1) ∨ c(j) = -complex_of_real(&1)) ∧ " +
			"                        arch_factor(S, n, d, p, A, F(j))) ∧ " +
			"                    (∀x y:((num → real) → num → num). " +
			"                        arch_truncate(S, n, p, θ, f, g, x, y) = " +
			"                        module_sum(complex_add, " +
			"                            complex_of_real(&0), " +
			"                            {j:num | j < k}, " +
			"                            λj:num. " +
			"                                c(j) * " +
			"                                module_sum(complex_mul, " +
			"                                    complex_of_real(&1), " +
			"                                    S, " +
			"                                    λu:(num → real). F(j)(u, x(u), y(u)))))))",
	},
		"A91 · §4 · Schanuel/TensorHeight/Weights. Pack whole seed classes greedily and merge a final "+
			"short class. For each eligible subset of erroneous blocks expand each difference into its two "+
			"signed products. The three choices per block give the first bound. For a fixed realization "+
			"expand each point matrix on each block once in the chosen basis. Multiply the basis elements "+
			"into a scalar and collect the finitely many coordinate maps over the base field."),
})}

var LiftedErrors = liftedErrorsThm{family.Add(registry.ProofEntry{
	Name: "LiftedErrors",
	Key:  "prop_cff3d7a6dddd9aca",
	Reading: "One extension, chosen before the packing length, allows simultaneous integral " +
		"lifts of scalars and block maps. The selected lifts recover the original output within " +
		"2^(−2hn). At every other lift the negative part contributes at most exp(−3an) per entry.",
	Deps: []registry.EntryLike{
		UnitBalancedLifts,
		chunk_boundary.BoundaryComparison,
		chunk_boundary.DyadicTile,
		TileTail,
		LiftExpansion,
		finite_probability.FiniteProductL2,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(complex). " +
			"∀S:set(num → real). " +
			"∀D R:site_tensor(complex, num → real). " +
			"∀A:set((num → real) → (num → num) → (num → num) → complex). " +
			"∀b a h:num. " +
			"∀ε C:real.",
		Hypotheses: []string{
			"nf_host(K)",
			"complex_i ∈ K.carrier",
			"0 < h",
			"100 * h ≤ a",
			"&0 < ε",
			"ε < real_of_num(1) / &100",
			"real_of_num(100) * log(&card(modular_indices(S, D))) ≤ &a",
			"site_tensor_on(field_ring(K), S, D)",
			"site_tensor_on(field_ring(K), S, R)",
			"site_nonzero(complex_ring, D)",
			"site_nonzero(complex_ring, R)",
			"chunk_table(K, S, A, C)",
			"0 < b",
			"&0 < C",
		},
		Conclusion: "∃L:field_ops(complex). ∃f:((complex → complex) → complex → complex). " +
			"    nf_extension(K, L) ∧ " +
			"    tensor_arch_lifts(K, L, f) ∧ " +
			"    (∀m:num. ∃d M:num. ∃B:set((num → real) → (num → num) → (num → num) → complex). ∃H:real. " +
			"        m ≤ d ∧ " +
			"        b ≤ d ∧ " +
			"        chunk_table(L, S, B, H) ∧ " +
			"        &(3 * extension_degree(L, K.carrier, L.carrier) ^ card(S)) ≤ exp(ε * &d) ∧ " +
			"        (∀n:num. " +
			"        ∀s:(num → num). " +
			"        ∀X Z:site_tensor(complex, num → real). " +
			"        ∀P:(site_tensor(complex, num → real) → ((num → real) → num → num) → complex). " +
			"            M ≤ n ∧ " +
			"            modular_seed(n, b, s) ∧ " +
			"            tensor_split(K, S, modular_power(R, n), X, Z) ∧ " +
			"            (∀u:(complex → complex). " +
			"                u ∈ nf_embeddings(K) ⇒ " +
			"                tensor_arch_norm(S, Z, u) ≤ exp(-real_of_num(10) * &(a * n))) ∧ " +
			"            arch_original_action(K, S, n, b, s, A, C, ε, P) ⇒ " +
			"            ∃Q:(site_tensor(complex, num → real) → ((num → real) → num → num) → complex). " +
			"                arch_integral_action(L, S, n, d, s, B, H, ε, Q) ∧ " +
			"                (∀x:((num → real) → num → num). ∀u:(complex → complex). " +
			"                    x ∈ modular_indices(S, modular_power(D, n)) ∧ u ∈ nf_arch(K) ⇒ " +
			"                    |f(u, Q(modular_power(R, n), x)) - u(P(modular_power(R, n), x))| ≤ " +
			"                    real_of_num(1) / &2 ^ (2 * h * n) ∧ " +
			"                    (∀v:(complex → complex). " +
			"                        v ∈ nf_embeddings(L) ∧ " +
			"                        (∀z:complex. z ∈ K.carrier ⇒ v(z) = u(z)) ∧ " +
			"                        v ≠ f(u) ⇒ " +
			"                        |v(Q(modular_power(R, n), x)) - v(Q(X, x))| ≤ " +
			"                        exp(-real_of_num(3) * &(a * n))))))",
	},
		"A47 · §4 · Schanuel/TensorHeight/Weights. Choose θ and δ so the unlifted fraction and the other "+
			"embeddings cost less than a per copy. Fix the designated precision, the field and then d. Round "+
			"each matrix occurrence independently and round the scalar at length n. Keep the short error "+
			"subsets from the signed expansion. At the selected lifts the omitted blocks supply exponential "+
			"decay. At other lifts cancel cross terms only within one product, then use the L² triangle "+
			"inequality and a union bound over entries and embeddings. Fix one outcome for both estimates."),
})}

var IntegralTrace = integralTraceThm{family.Add(registry.ProofEntry{
	Name: "IntegralTrace",
	Key:  "prop_53d46891b9778fc4",
	Reading: "With arbitrarily large divisibility per boundary copy, modular supply and strict " +
		"ordinary comparisons for all nonnegative closures imply D ≼ Y. The unnormalized trace " +
		"gives the high error and one rounded coefficient per common column gives the low error.",
	Deps: []registry.EntryLike{
		tensor_blocked_spectrum.BlockedComparison,
		tensor_cube.ModularCubeLower,
		chunk_boundary.BoundaryComparison,
		chunk_boundary.DyadicTile,
		chunk_boundary.FiniteChunkMaps,
		LiftedErrors,
		number_field_places.Places,
		number_field_lattice.MinkowskiLattice,
		LargeExtension,
		separable_trace_norm.TraceNormEmbeddings,
		LiftExpansion,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(complex). ∀B:set(num → real). ∀D Y:site_tensor(complex, num → real).",
		Hypotheses: []string{
			"nf_host(K)",
			"complex_i ∈ K.carrier",
			"2 ≤ card(B)",
			"cube_bond(K, B, D)",
			"cube_bond(K, B, Y)",
			"∀m:num. " +
				"∃S:set(num → real). " +
				"∃J a:num. " +
				"∃R:site_tensor(complex, num → real). " +
				"∃W:(num → site_tensor(complex, num → real)). " +
				"    arch_supply(K, B, D, Y, S, J, a, R, W) ∧ m * J ≤ a",
		},
		Conclusion: "blocked_preorder(K, B, D, Y) ∧ " +
			"(∀c:num. ∀ε:real. " +
			"    0 < c ∧ &0 < ε ∧ ε < &1 ⇒ " +
			"    ∃S:set(num → real). " +
			"    ∃J a:num. " +
			"    ∃R:site_tensor(complex, num → real). " +
			"    ∃W:(num → site_tensor(complex, num → real)). " +
			"        arch_supply(K, B, D, Y, S, J, a, R, W) ∧ " +
			"        100 * ((c + 4) * J) ≤ a ∧ " +
			"        (∀r:num. " +
			"            0 < r ⇒ " +
			"            ∃L:field_ops(complex). " +
			"            ∃f:((complex → complex) → complex → complex). " +
			"            ∃M b l d H:num. " +
			"            ∃C:real. " +
			"            ∃E G A:set((num → real) → (num → num) → (num → num) → complex). " +
			"                nf_extension(K, L) ∧ " +
			"                tensor_arch_lifts(K, L, f) ∧ " +
			"                chunk_table(K, S, E, C) ∧ " +
			"                chunk_table(L, S, G, C) ∧ " +
			"                chunk_table(K, S, A, C) ∧ " +
			"                (∀n:num. ∀s:(num → num). " +
			"                    M ≤ n ∧ modular_seed(n, r, s) ⇒ " +
			"                    ∃P Q:(site_tensor(complex, num → real) → " +
			"                            ((num → real) → num → num) → " +
			"                            complex). " +
			"                        arch_original_action(K, S, n, b, s, E, C, ε / &100, P) ∧ " +
			"                        (∀x:((num → real) → num → num). " +
			"                            x ∈ modular_indices(S, modular_power(modular_power(D, J), n)) ⇒ " +
			"                            modular_error(K, " +
			"                                2 * ((c + 4) * J) * n, " +
			"                                modular_power(modular_power(D, J), n).coeff(x) - " +
			"                                P(modular_power(R, n), x))) ∧ " +
			"                        arch_integral_action(L, S, n, l, s, G, C, ε / &100, Q) ∧ " +
			"                        arch_trace_columns(K, " +
			"                            L, " +
			"                            f, " +
			"                            D, " +
			"                            Y, " +
			"                            S, " +
			"                            J, " +
			"                            a, " +
			"                            R, " +
			"                            W, " +
			"                            n, " +
			"                            c, " +
			"                            d, " +
			"                            H, " +
			"                            ε, " +
			"                            s, " +
			"                            A, " +
			"                            P, " +
			"                            Q))))",
	},
		"A24 · §4 · Schanuel/TensorHeight/Amplification. Fix c and the rate, then choose a grid "+
			"with a dominating (c+4)J and the log dimension. Take the original test at twice that "+
			"precision and one hundredth of the rate. Lift the coefficients and all block maps "+
			"together. Separate the distinguished extension from the remaining trace, substitute the "+
			"common nonnegative tensor there and expand in a fixed basis. Apply the finite chunk "+
			"comparison before rounding the negatives of the scalar tuples simultaneously. The trace "+
			"stays divisible without division by the extension degree. Sum the low errors, absorb "+
			"the column count and batch back to the requested power without splitting seeds."),
})}

var ArchProfile = archProfileThm{family.Add(registry.ProofEntry{
	Name: "ArchProfile",
	Key:  "prop_17497f2c28c910bd",
	Reading: "An archimedean counterexample would give both H(Y) " +
		"< H(D) and the blocked comparison D ≼ Y for the same price.",
	Deps: []registry.EntryLike{
		tensor_blocked_spectrum.MinimalModularPlane,
		chunk_boundary.DyadicTile,
		tensor_cube.ModularCubeLower,
		chunk_boundary.BoundaryComparison,
		IntegralTrace,
		tensor_cube.OrdinaryCubeUpper,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(complex). " +
			"∀S:set(num → real). " +
			"∀T:site_tensor(complex, num → real). " +
			"∀H:(site_tensor(complex, num → real) → real).",
		Hypotheses: []string{
			"nf_host(K)",
			"S ⊆ {x:num → real | vec⟨2⟩(real_of_num(0), x)}",
			"S ≠ ∅",
			"site_tensor_on(field_ring(K), S, T)",
			"site_nonzero(field_ring(K), T)",
			"complex_i ∈ K.carrier",
			"site_tensor_on(nf_integers(K), S, T)",
			"blocked_minimal(K, H)",
			"tensor_arch_counterexample(K, S, T, H)",
		},
		Conclusion: "∃D Y:site_tensor(complex, num → real). " +
			"    site_tensor_on(nf_integers(K), S, D) ∧ " +
			"    site_nonzero(complex_ring, D) ∧ " +
			"    site_tensor_on(nf_integers(K), S, Y) ∧ " +
			"    site_nonzero(complex_ring, Y) ∧ " +
			"    H(Y) < H(D) ∧ " +
			"    blocked_preorder(K, S, D, Y)",
	},
		"A08 · §4 · Price/TensorHeight. Rescale the tile by A45. Use the shared coarse grid "+
			"of A84–86, A83 and A22 to fix the boundary tensors by A23. Apply A24 at every "+
			"precision, rate and seed bound. Modular monotonicity then gives a contradiction."),
})}

var ArchOnly = archOnlyThm{family.Add(registry.ProofEntry{
	Name: "ArchOnly",
	Key:  "prop_e4673ad0fa71637f",
	Reading: "Over a number field containing i one geometric price satisfies the algebraic cost " +
		"bound and rules out splitting every power of a nonzero integral T into a common error of norm " +
		"at most exp(−n) at all infinite places and a remainder of price at most n(H(T)−1) or zero.",
	Deps: []registry.EntryLike{
		ArchProfile,
		tensor_blocked_spectrum.MinimalModularPlane,
		tensor_blocked_spectrum.AlgebraicTPUpper,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(complex).",
		Hypotheses: []string{
			"nf_host(K)",
			"complex_i ∈ K.carrier",
		},
		Conclusion: "∃H:(site_tensor(complex, num → real) → real). " +
			"    blocked_minimal(K, H) ∧ " +
			"    arch_only(K, H) ∧ " +
			"    (∀S:set(num → real). ∀T:site_tensor(complex, num → real). ∀b:real. " +
			"        S ⊆ {x:num → real | vec⟨2⟩(real_of_num(0), x)} ∧ " +
			"        S ≠ ∅ ∧ " +
			"        site_tensor_on(field_ring(K), S, T) ∧ " +
			"        site_nonzero(field_ring(K), T) ∧ " +
			"        algebraic_tensor_quote(S, T, b) ⇒ " +
			"        H(T) ≤ b * log(real_of_num(2)))",
	},
		"A09 · §4 · Price/Height/ArchOnly. Use A08 for the obstruction and A51 for the same "+
			"price, converting bits by log 2. Require integrality only of T. Both components "+
			"may have field coefficients. An integral error smaller than one at every embedding "+
			"would vanish by the norm formula, which would omit the splits needed for A11."),
})}
