package chunk_boundary

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_places"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/balanced_monoid"
	"github.com/euc-ai/xugo/library/proofs/topology/real_valued"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/finite_spectral_geometry"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/spectral_separation"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_blocked_spectrum"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_cube"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_mean_width"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_spectrum_geometry"
	"github.com/euc-ai/xugo/library/registry"
)

var DyadicTile = dyadicTileThm{family.Add(registry.ProofEntry{
	Name: "DyadicTile",
	Key:  "prop_8ee4e0ba544915ba",
	Reading: "One split over E works at all infinite places. With r = ⌊m/3⌋ the tile " +
		"2ʳT₀^⊗m is divisible by 2ʳ. For fixed rational α > 0 and large m, cheap frequency t " +
		"≤ α gives mean log norm at most −100 and t ≥ α gives mean price at most H(T)−100W★.",
	Deps: []registry.EntryLike{
		tensor_blocked_spectrum.MinimalModularPlane,
		tensor_spectrum_geometry.JointMotion,
		number_field_places.Places,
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
		Conclusion: "∃a:real. " +
			"    rational(a) ∧ " +
			"    &0 < a ∧ " +
			"    a < &1 ∧ " +
			"    (∀W:real. " +
			"        &1 ≤ W ⇒ " +
			"        ∃N:num. ∀m:num. " +
			"            N ≤ m ⇒ " +
			"            ∃X Z:site_tensor(complex, num → real). " +
			"                tensor_split(K, " +
			"                    S, " +
			"                    modular_scale(complex_of_real(&2 ^ div(m, 3)), modular_power(T, m)), " +
			"                    X, " +
			"                    Z) ∧ " +
			"                (∀t:real. " +
			"                    &0 ≤ t ∧ " +
			"                    t ≤ &1 ∧ " +
			"                    (t < &1 ⇒ site_nonzero(complex_ring, X)) ∧ " +
			"                    (&0 < t ⇒ site_nonzero(complex_ring, Z)) ⇒ " +
			"                    (t ≤ a ⇒ " +
			"                        ∀u:(complex → complex). " +
			"                            u ∈ nf_embeddings(K) ⇒ " +
			"                            (&1 - t) * log(tensor_arch_norm(S, X, u)) + " +
			"                            t * log(tensor_arch_norm(S, Z, u)) ≤ " +
			"                            -real_of_num(100)) ∧ " +
			"                    (a ≤ t ⇒ (&1 - t) * H(X) + t * H(Z) ≤ &m * H(T) - &100 * W)))",
	},
		"A45 · §4 · Schanuel/TensorHeight/Amplification. Preserve the real placement. "+
			"Scaling keeps price and leaves error norm at most exp(−(1−log(2)/3)m). "+
			"Choose α from the exponential bound on the other component. Then let the "+
			"linear saving dominate the fixed tree cost. Count only nonzero factors that "+
			"occur. The tile is integral while the two parts may have field coefficients."),
})}

var ChunkPriceBudget = chunkPriceBudgetThm{family.Add(registry.ProofEntry{
	Name: "ChunkPriceBudget",
	Key:  "prop_1d7e9b06ee4344aa",
	Reading: "For each normalized ordinary boundary price and refinement, one extension " +
		"bounds every nonzero closure of length l > 0 and nonnegative total weight by " +
		"Jl(p(C)+m₀(κ−10)) nearby and Jl(p(C)+m₀M) outside, where κ = β+H(T) and M is uniform.",
	Deps: []registry.EntryLike{
		DyadicTile,
		tensor_cube.OrdinaryCubeUpper,
		tensor_cube.CubeScaffold,
		tensor_mean_width.FlatLaw,
		finite_spectral_geometry.SoftDirectSum,
		tensor_spectrum_geometry.SpectralComparison,
	},
	Build: family.Card(Statement{
		Binders: "∀A:set(num). ∀H β M C J l W m p:real. ∀u v e:(num → real). ∀α:real.",
		Hypotheses: []string{
			"finite(A)",
			"&1 ≤ W",
			"&0 ≤ m",
			"&0 < J",
			"&0 < l",
			"&0 ≤ α",
			"α ≤ &1",
			"∀i:num. i ∈ A ⇒ &0 ≤ u(i) ∧ u(i) ≤ &1 ∧ &0 ≤ e(i)",
			"α * &card(A) ≤ real_sum(A, u)",
			"real_sum(A, e) ≤ &card(A)",
			"A ≠ ∅",
			"∀t:real. α ≤ t ∧ t ≤ &1 ⇒ (&1 - t) * H + t * M ≤ C - &100 * W",
			"∀i:num. i ∈ A ⇒ v(i) ≤ (&1 - u(i)) * H + u(i) * M + W + &2 * e(i)",
			"p ≤ J * l * (m * (β + &1 + real_sum(A, v) / &card(A)))",
		},
		Conclusion: "p ≤ J * l * (m * (β + C - &10))",
	},
		"A87 · §4 · Schanuel/TensorHeight/Boundary. Pay for binomial types by the "+
			"binary diagonal on the original support. Use the same cell error for each "+
			"tile. Sum the frequencies over all chunks before applying the weight "+
			"condition. For an arbitrary exterior price use the collapsing extension of A85."),
})}

var BoundaryComparison = boundaryComparisonThm{family.Add(registry.ProofEntry{
	Name: "BoundaryComparison",
	Key:  "prop_35f176e68ad8f19e",
	Reading: "With the coarse scale fixed there are common integral boundary tensors " +
		"C,D,Y and m₀ ≥ 1 with H(Y) < H(D) and Dᴶ ≼ G_N^m₀ Cᴶ for every allowed refinement. " +
		"Matching powers of Y strictly dominate nonzero closures of nonnegative total weight.",
	Deps: []registry.EntryLike{
		tensor_cube.ModularCubeLower,
		tensor_cube.OrdinaryCubeUpper,
		tensor_cube.CubeScaffold,
		ChunkPriceBudget,
		tensor_blocked_spectrum.BlockedComparison,
		tensor_spectrum_geometry.SpectralComparison,
		tensor_mean_width.FlatLaw,
		tensor_blocked_spectrum.ExtendModularPoint,
		spectral_separation.LogLatticeSeparation,
		real_valued.Urysohn,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(complex). " +
			"∀B:set(num → real). " +
			"∀H:(site_tensor(complex, num → real) → real). " +
			"∀A:set(site_tensor(complex, num → real)). " +
			"∀e:real. " +
			"∀S:set(num → real). " +
			"∀T:site_tensor(complex, num → real). " +
			"∀L:set(site_tensor(complex, num → real)). " +
			"∀β:real. " +
			"∀C:num. " +
			"∀M:real.",
		Hypotheses: []string{
			"nf_host(K)",
			"S ⊆ {x:num → real | vec⟨2⟩(real_of_num(0), x)}",
			"S ≠ ∅",
			"site_tensor_on(field_ring(K), S, T)",
			"site_nonzero(field_ring(K), T)",
			"complex_i ∈ K.carrier",
			"blocked_minimal(K, H)",
			"finite(L)",
			"T ∈ L",
			"∀X:site_tensor(complex, num → real). " +
				"    X ∈ L ⇒ site_tensor_on(field_ring(K), S, X) ∧ site_nonzero(complex_ring, X)",
			"cube_boundary(K, B, H, A, e)",
			"&2 < β",
			"β + H(T) < M",
			"&C * plane_width(B) * log(real_of_num(2)) < M",
		},
		Conclusion: "∃m:num. ∃Z D Y:site_tensor(complex, num → real). " +
			"    cube_prices_separated(K, B, H, A, e, β + H(T), M, m, Z, D, Y) ∧ " +
			"    (∀N J:num. " +
			"    ∀U:set(num → real). " +
			"    ∀F:site_tensor(complex, num → real). " +
			"    ∀f:(num → (num → real) → num → real). " +
			"        cube_lower(K, B, H, A, e, S, T, L, β, C, N, J, U, F, f) ⇒ " +
			"        blocked_preorder(K, " +
			"            U, " +
			"            modular_power(D, J), " +
			"            site_product(complex_ring, " +
			"                modular_power(cube_grid_product(S, T, N, J, U, F, f), m), " +
			"                modular_power(Z, J))))",
	},
		"A23 · §4 · Schanuel/TensorHeight/Boundary. Approximate the two price "+
			"differences on the normalized boundary spectrum by continuous cutoffs. Use A22 "+
			"and modular comparison to supply D. Use A83 and A87 for the ordinary price "+
			"bound supplying Y. Treat exterior prices and collapsed boundaries separately."),
})}

var FiniteChunkMaps = finiteChunkMapsThm{family.Add(registry.ProofEntry{
	Name: "FiniteChunkMaps",
	Key:  "prop_e9471331ead85b2c",
	Reading: "Every nonnegative-weight product from a finite table of bounded chunks " +
		"admits at most C exp(εn) terms from a matching power of Y. A single finite integral " +
		"map table works for all orders, preserving each chunk and its preassigned seeds.",
	Deps: []registry.EntryLike{
		BoundaryComparison,
		balanced_monoid.BalancedMonoid,
		tensor_spectrum_geometry.SpectralComparison,
		DyadicTile,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(complex). " +
			"∀S:set(num → real). " +
			"∀D Y:site_tensor(complex, num → real). " +
			"∀I:set(num). " +
			"∀X:(num → site_tensor(complex, num → real)). " +
			"∀l:(num → num). " +
			"∀w:(num → int). " +
			"∀d:num. " +
			"∀ε:real.",
		Hypotheses: []string{
			"nf_host(K)",
			"complex_i ∈ K.carrier",
			"finite(S)",
			"2 ≤ card(S)",
			"site_tensor_on(field_ring(K), S, D)",
			"site_tensor_on(field_ring(K), S, Y)",
			"site_nonzero(complex_ring, Y)",
			"finite(I)",
			"∀i:num. " +
				"    i ∈ I ⇒ " +
				"    0 < l(i) ∧ " +
				"    l(i) ≤ d ∧ " +
				"    site_tensor_on(field_ring(K), S, X(i)) ∧ " +
				"    X(i).labels = modular_power(D, l(i)).labels",
			"chunk_comparison(K, S, Y, I, X, l, w)",
			"&0 < ε",
		},
		Conclusion: "∃A:set((num → real) → (num → num) → (num → num) → complex). ∃b:num. ∃h C:real. " +
			"    &0 < h ∧ " +
			"    &0 < C ∧ " +
			"    chunk_table(K, S, A, h) ∧ " +
			"    (∀n:num. ∀s p f:(num → num). " +
			"        0 < n ∧ " +
			"        modular_seed(n, d, s) ∧ " +
			"        chunk_plan(n, d, s, p) ∧ " +
			"        (∀j:num. " +
			"            j ∈ image(p, {j:num | j < n}) ⇒ " +
			"            f(j) ∈ I ∧ l(f(j)) = card({i:num | i < n ∧ p(i) = j})) ∧ " +
			"        int_of_num(0) ≤ int_sum(image(p, {j:num | j < n}), λj:num. w(f(j))) ⇒ " +
			"        chunk_maps(K, " +
			"            S, " +
			"            D, " +
			"            Y, " +
			"            n, " +
			"            b, " +
			"            p, " +
			"            A, " +
			"            h, " +
			"            C * exp(ε * &n), " +
			"            λx:((num → real) → num → num). " +
			"                module_sum(complex_mul, " +
			"                    complex_of_real(&1), " +
			"                    image(p, {j:num | j < n}), " +
			"                    λj:num. X(f(j)).coeff(λi:(num → real). chunk_label(n, p, j, x(i))))))",
	},
		"A46 · §4 · Schanuel/TensorHeight/FiniteGeneration. Apply finite generation to the integer "+
			"weight inequality. Compare the nonzero generator products strictly at every ordinary "+
			"spectral point and fix a common batch size. Use exact restrictions on batches and a finite "+
			"list of entry expansions for remainders. Regroup by permutations without splitting chunks. "+
			"Clear all component and matrix denominators into the external field scalar and bound its "+
			"conjugates exponentially. The table is chosen before the order and the embedding."),
})}
