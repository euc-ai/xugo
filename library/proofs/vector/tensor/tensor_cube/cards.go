package tensor_cube

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/topology/cat_comparison"
	"github.com/euc-ai/xugo/library/proofs/topology/compact"
	"github.com/euc-ai/xugo/library/proofs/topology/product_topology"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/finite_spectral_geometry"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_blocked_spectrum"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_mean_width"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_spectrum_geometry"
	"github.com/euc-ai/xugo/library/registry"
)

var FinitePriceTest = finitePriceTestThm{family.Add(registry.ProofEntry{
	Name: "FinitePriceTest",
	Key:  "prop_588d743b4b875bd8",
	Reading: "For a nonzero tile T and a finite test list, enlarge the sites and " +
		"tests and choose 0 < η ≤ 1/4. Any blocked modular price with wire errors at " +
		"most η and test prices within η above reference satisfies p(T) ≥ H(T)−1/8.",
	Deps: []registry.EntryLike{
		tensor_blocked_spectrum.BlockedComparison,
		tensor_blocked_spectrum.MinimalModularPlane,
		tensor_spectrum_geometry.JointMotion,
		tensor_mean_width.CopyWidth,
		tensor_mean_width.FlatLaw,
		finite_spectral_geometry.SoftDirectSum,
		finite_spectral_geometry.ZeroDistanceQuotient,
		compact.CompactFip,
		product_topology.Tychonoff,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(complex). " +
			"∀S:set(num → real). " +
			"∀T:site_tensor(complex, num → real). " +
			"∀H:(site_tensor(complex, num → real) → real). " +
			"∀A:set(site_tensor(complex, num → real)).",
		Hypotheses: []string{
			"nf_host(K)",
			"S ⊆ {x:num → real | vec⟨2⟩(real_of_num(0), x)}",
			"S ≠ ∅",
			"site_tensor_on(field_ring(K), S, T)",
			"site_nonzero(field_ring(K), T)",
			"complex_i ∈ K.carrier",
			"blocked_minimal(K, H)",
			"finite(A)",
			"∀X:site_tensor(complex, num → real). " +
				"    X ∈ A ⇒ site_tensor_on(field_ring(K), S, X) ∧ site_nonzero(complex_ring, X)",
		},
		Conclusion: "∃I:set(num → real). ∃L:set(site_tensor(complex, num → real)). ∃e:real. " +
			"    S ⊆ I ∧ " +
			"    finite(I) ∧ " +
			"    2 ≤ card(I) ∧ " +
			"    I ⊆ {x:num → real | vec⟨2⟩(real_of_num(0), x)} ∧ " +
			"    A ⊆ L ∧ " +
			"    finite(L) ∧ " +
			"    (∀X:site_tensor(complex, num → real). " +
			"        X ∈ L ⇒ site_tensor_on(field_ring(K), I, X) ∧ site_nonzero(complex_ring, X)) ∧ " +
			"    &0 < e ∧ " +
			"    &4 * e ≤ &1 ∧ " +
			"    (∀p:(site_tensor(complex, num → real) → real). ∀c:real. " +
			"        &0 < c ∧ " +
			"        blocked_point(K, I, p) ∧ " +
			"        (∀x y:(num → real). " +
			"            x ∈ I ∧ y ∈ I ⇒ " +
			"            |c * " +
			"            log(p(site_diagonal(complex_ring, {x, y}, number_labels(2)))) / " +
			"            log(real_of_num(2)) - " +
			"            ‖λi:num. x(i) - y(i)‖_2| ≤ e) ∧ " +
			"        (∀X:site_tensor(complex, num → real). X ∈ L ⇒ c * log(p(X)) ≤ H(X) + e) ⇒ " +
			"        H(T) ≤ c * log(p(T)) + real_of_num(1) / &8)",
	},
		"A84 · §4 · Schanuel/Cube/Plane. Impose the distance constraints, upper tests and the contrary "+
			"bound p(T) ≤ H(T)−1/8 as closed conditions. Extract a finite witness by compactness. Relabel "+
			"using the image of the original placement. Include the nonzero split parts and the binary "+
			"diagonal on the original support. Apply the lower test only to modular prices."),
})}

var CubeScaffold = cubeScaffoldThm{family.Add(registry.ProofEntry{
	Name: "CubeScaffold",
	Key:  "prop_1334b92aa70873b5",
	Reading: "One coarse boundary and neighbourhood serve every refinement. The mesh carries " +
		"NJ translated tiles and a binary scaffold with bounded support, a lower baseline, " +
		"pointwise anchor control for cheap modular extensions and a collapsing ordinary extension.",
	Deps: []registry.EntryLike{
		FinitePriceTest,
		tensor_blocked_spectrum.MinimalModularPlane,
		tensor_spectrum_geometry.JointMotion,
		tensor_mean_width.CopyWidth,
		tensor_mean_width.FlatLaw,
		finite_spectral_geometry.SoftDirectSum,
		finite_spectral_geometry.ZeroDistanceQuotient,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(complex). " +
			"∀S:set(num → real). " +
			"∀T:site_tensor(complex, num → real). " +
			"∀H:(site_tensor(complex, num → real) → real). " +
			"∀L:set(site_tensor(complex, num → real)). " +
			"∀k:num. " +
			"∀v:(num → num → real). " +
			"∀R:num. " +
			"∀η:real.",
		Hypotheses: []string{
			"nf_host(K)",
			"complex_i ∈ K.carrier",
			"S ⊆ {x:num → real | vec⟨2⟩(real_of_num(0), x)}",
			"blocked_minimal(K, H)",
			"finite(L)",
			"T ∈ L",
			"∀X:site_tensor(complex, num → real). " +
				"    X ∈ L ⇒ site_tensor_on(field_ring(K), S, X) ∧ site_nonzero(complex_ring, X)",
			"image(v, {i:num | i < k}) = S ∧ injective_on({i:num | i < k}, v)",
			"(λi:num. real_of_num(0)) ∈ S",
			"∃x:(num → real). x ∈ S ∧ ‖x‖_2 = &1",
			"2 ≤ R",
			"&0 < η",
		},
		Conclusion: "∃B:set(num → real). ∃A:set(site_tensor(complex, num → real)). ∃e β:real. ∃C:num. " +
			"    B = " +
			"    image(cube_position(k, v, R ^ 2), tensor_cube_points(k, R ^ 2 + 2)) ∪ " +
			"    image(cube_beacon(R), S) ∧ " +
			"    cube_boundary(K, B, H, A, e) ∧ " +
			"    β = cube_baseline(k, v, R, H) ∧ " +
			"    &2 < β ∧ " +
			"    (∀p:(site_tensor(complex, num → real) → real). " +
			"        cube_price(K, B, p, ⊥) ∧ cube_normalized(B, p) ∧ cube_boundary_near(K, B, H, A, e, p) ⇒ " +
			"        |cube_baseline(k, v, R, p) - β| ≤ real_of_num(1) / &8 ∧ " +
			"        (∀x y:(num → real). " +
			"            x ∈ B ∧ y ∈ B ⇒ " +
			"            |cube_distance(p, x, y) - ‖λq:num. x(q) - y(q)‖_2| ≤ real_of_num(1) / &R ^ 3) ∧ " +
			"        (∀X:site_tensor(complex, num → real). " +
			"            X ∈ L ⇒ p(cube_relabel(S, cube_beacon(R), X)) ≤ &R * (H(X) + η))) ∧ " +
			"    (∀b:num. " +
			"        0 < b ⇒ " +
			"        ∃N J:num. " +
			"        ∃U:set(num → real). " +
			"        ∃F:site_tensor(complex, num → real). " +
			"        ∃f:(num → (num → real) → num → real). " +
			"        ∃z:((num → num) → num → real). " +
			"            cube_mesh(S, B, k, v, R, b, C, N, J, U, F, f, z) ∧ " +
			"            (∀p:(site_tensor(complex, num → real) → real). " +
			"                cube_price(K, U, p, ⊤) ∧ " +
			"                cube_normalized(B, p) ∧ " +
			"                cube_boundary_near(K, B, H, A, e, p) ⇒ " +
			"                &J * cube_baseline(k, v, R, p) ≤ p(F) ∧ " +
			"                (p(F) ≤ &J * (cube_baseline(k, v, R, p) + H(T)) ⇒ " +
			"                    ∀x:(num → num). " +
			"                        x ∈ tensor_cube_points(k, N + 1) ⇒ " +
			"                        &R ^ 2 * " +
			"                        cube_distance(p, z(x), cube_position(k, v, R ^ 2, cube_cell(b, x))) ≤ " +
			"                        &(2 ^ k) * (cube_extent(k, v) + &1) + H(T) / log(real_of_num(2)))) ∧ " +
			"            (∀p:(site_tensor(complex, num → real) → real). " +
			"                cube_price(K, B, p, ⊥) ∧ cube_normalized(B, p) ⇒ " +
			"                ∃q:(site_tensor(complex, num → real) → real). " +
			"                    cube_price(K, U, q, ⊥) ∧ " +
			"                    cube_extends(K, B, p, q) ∧ " +
			"                    q(F) ≤ &(C * J) * plane_width(B) * log(real_of_num(2)) ∧ " +
			"                    (∀x:(num → num). " +
			"                        x ∈ tensor_cube_points(k, N + 1) ⇒ " +
			"                        cube_distance(q, z(x), λi:num. real_of_num(0)) = &0) ∧ " +
			"                    (∀j:num. ∀X:site_tensor(complex, num → real). " +
			"                        j < N * J ∧ X ∈ L ⇒ q(cube_relabel(S, f(j), X)) = &0)))",
	},
		"A85 · §4 · Schanuel/Cube/Scaffold. Place anchors through the extra terminal layer "+
			"and include the scaled beacons. In each coarse cell repeat the shared bit on its "+
			"corners and hidden points R²J times. Normalize with the boundary bit. Continuity "+
			"on the finite boundary test set controls the baseline, distances and beacon "+
			"prices. Bound each cell increment by the total excess and compare its corners to "+
			"a star. Collapsing all hidden points onto the origin gives the ordinary estimate."),
})}

var DyadicSmoothing = dyadicSmoothingThm{family.Add(registry.ProofEntry{
	Name: "DyadicSmoothing",
	Key:  "prop_a473bc2538272e06",
	Reading: "Halving each axis to unit step gives an explicit tree of translated " +
		"midpoints. All intermediate maps retain the padded domain and the scaled " +
		"step bounds. The final map satisfies the step, beacon and far-distance tests.",
	Deps: []registry.EntryLike{
		cat_comparison.CATComparison,
		tensor_spectrum_geometry.JointMotion,
		CubeScaffold,
	},
	Build: family.Card(Statement{
		Binders: "∀M:set(A). " +
			"∀d:(A → A → real). " +
			"∀k:num. " +
			"∀v:(num → num → real). " +
			"∀N m R:num. " +
			"∀t:real. " +
			"∀F:(num → A). " +
			"∀b l h:num. " +
			"∀C:real. " +
			"∀u:((num → num) → A).",
		Hypotheses: []string{
			"cat_space(M, d)",
			"0 < k",
			"0 < b",
			"2 ≤ R",
			"N = R ^ 2 * b",
			"l = 2 ^ h",
			"l = R * b ∧ m = N - l ∨ (l = b ∧ m = N)",
			"&0 ≤ C",
			"t = (&2 * C + &2 + &4 * cube_extent(k, v)) / &R",
			"∀i:num. i < k ⇒ F(i) ∈ M ∧ vec⟨2⟩(real_of_num(0), v(i))",
			"∀i j:num. i < k ∧ j < k ⇒ d(F(i), F(j)) ≤ &R * (‖λq:num. v(i, q) - v(j, q)‖_2 + t)",
			"∀x:(num → num). " +
				"    x ∈ cube_padding(k, m, λi:num. l) ⇒ " +
				"    u(x) ∈ M ∧ " +
				"    (∀i:num. " +
				"        i < k ⇒ " +
				"        |d(u(x), F(i)) - " +
				"        ‖λq:num. cube_position(k, v, R ^ 2, cube_cell(b, x), q) - &R * v(i, q)‖_2| ≤ &l * C / (&N * &R) + real_of_num(1) / &R ^ 3) ∧ " +
				"    (∀i:num. " +
				"        i < k ∧ x(i) < m ⇒ " +
				"        d(u(x), u(cube_shift(x, i, l))) ≤ &l * (‖v(i)‖_2 + (&2 * C + &1) / &R) / &N)",
			"∀x y:(num → num). " +
				"    x ∈ cube_padding(k, m, λi:num. l) ∧ " +
				"    y ∈ cube_padding(k, m, λi:num. l) ∧ " +
				"    (∀i:num. i < k ⇒ x(i) ≤ y(i) ∧ y(i) ≤ x(i) + l) ⇒ " +
				"    d(u(x), u(y)) ≤ &2 * &l * C / (&N * &R) + cube_extent(k, v) / &R + real_of_num(1) / &R ^ 3",
		},
		Conclusion: "∃g:((num → num) → A). " +
			"∃s:(num → num → num). " +
			"∃a:(num → num). " +
			"∃f:(num → (num → num) → A). " +
			"    f(0) = u ∧ " +
			"    cube_smoothing(M, d, k, m, l, h, g, s, a, f) ∧ " +
			"    cube_regular(M, d, k, v, N, m, R, t, F, g) ∧ " +
			"    (∀j:num. " +
			"        j ≤ k * h ⇒ " +
			"        ∀x:(num → num). " +
			"            x ∈ cube_padding(k, m, s(j)) ⇒ " +
			"            f(j, x) ∈ M ∧ " +
			"            (∀i:num. " +
			"                i < k ∧ x(i) < m ⇒ " +
			"                &N * d(f(j, x), f(j, cube_shift(x, i, s(j, i)))) ≤ &s(j, i) * (‖v(i)‖_2 + t)))",
	},
		"A42 · §4 · Schanuel/Cube/Displacement. Start with step Rb on the inner cube or b on the full "+
			"cube. Halve one axis per round. On that axis the adjacent midpoints have a common endpoint. "+
			"On the other axes use convexity of the distance between two midpoints. Record the whole "+
			"history in the original metric space. The accumulated shifts stay below one initial step on "+
			"each axis, so the triangle inequality transfers the reference estimates to the final grid."),
})}

var BeaconDisplacement = beaconDisplacementThm{family.Add(registry.ProofEntry{
	Name: "BeaconDisplacement",
	Key:  "prop_7582af73a91233a7",
	Reading: "One family of beacon chords controls the mean step " +
		"displacement and the mean squared error of every pairwise distance. " +
		"Their explicit total bound tends to zero independently of the fine mesh.",
	Deps: []registry.EntryLike{
		DyadicSmoothing,
		cat_comparison.CATComparison,
		finite_sum.ModuleSumSwap,
	},
	Build: family.Card(Statement{
		Binders: "∀M:set(A). " +
			"∀d:(A → A → real). " +
			"∀k:num. " +
			"∀v:(num → num → real). " +
			"∀N m R:num. " +
			"∀t:real. " +
			"∀F:(num → A). " +
			"∀g:((num → num) → A).",
		Hypotheses: []string{
			"cube_regular(M, d, k, v, N, m, R, t, F, g)",
		},
		Conclusion: "cube_average_bound(k, v, real_of_num(0)) = &0 ∧ " +
			"(∀ε:real. " +
			"    &0 < ε ⇒ ∃δ:real. &0 < δ ∧ (∀s:real. &0 ≤ s ∧ s ≤ δ ⇒ cube_average_bound(k, v, s) < ε)) ∧ " +
			"(∃y:((num → num) → num → A). " +
			"    (∀x:(num → num). ∀i:num. " +
			"        x ∈ tensor_cube_points(k, m) ∧ i < k ⇒ " +
			"        metric_interpolant(M, d, g(x), F(i), real_of_num(1) / &(R * N), y(x, i))) ∧ " +
			"    (∀i:num. " +
			"        i < k ⇒ " +
			"        real_sum(tensor_cube_points(k, m), " +
			"            λx:(num → num). &N * d(g(cube_shift(x, i, 1)), y(x, i))) / " +
			"        &m ^ k ≤ " +
			"        cube_chord_loss(k, v, t, i) ∧ " +
			"        (∀j:num. " +
			"            j < k ⇒ " +
			"            real_sum(tensor_cube_points(k, m), " +
			"                λx:(num → num). " +
			"                    (&N * d(y(x, i), y(x, j)) - ‖λq:num. v(i, q) - v(j, q)‖_2) ^ 2) / " +
			"            &m ^ k ≤ " +
			"            (‖λq:num. v(i, q) - v(j, q)‖_2 + t) ^ 2 - " +
			"            ‖λq:num. v(i, q) - v(j, q)‖_2 ^ 2 + &2 * (‖λq:num. v(i, q) - v(j, q)‖_2 + t) * (t + cube_chord_loss(k, v, t, i) + cube_chord_loss(k, v, t, j)) + &8 * (cube_potential_error(k, v, t, i) + cube_potential_error(k, v, t, j)))) ∧ " +
			"    real_sum(tensor_cube_points(k, m), λx:(num → num). cube_bill(d, k, v, N, g, y, x)) / " +
			"    &m ^ k ≤ " +
			"    cube_average_bound(k, v, t))",
	},
		"A43 · §4 · Schanuel/Cube/Displacement. Subtract the affine trend from each squared beacon "+
			"distance divided by R. Sum forward differences on each axis and bound the two surviving "+
			"faces. Use the squared chord estimate for displacement. For pairs, combine the four-point "+
			"difference inequality with common-origin convexity. Apply the finite mean-square inequality "+
			"and sum the resulting bounds. Only the fixed placement and t enter the continuous majorant."),
})}

var StencilPrices = stencilPricesThm{family.Add(registry.ProofEntry{
	Name: "StencilPrices",
	Key:  "prop_28ff41faad8f84ef",
	Reading: "On the same smoothed configuration nonnegative cell errors " +
		"of mean at most 1/2 control the ordinary upper estimates for the " +
		"entire test list and the modular lower estimate for the target.",
	Deps: []registry.EntryLike{
		FinitePriceTest,
		CubeScaffold,
		DyadicSmoothing,
		BeaconDisplacement,
		tensor_spectrum_geometry.JointMotion,
	},
	Build: family.Card(Statement{
		Binders: "∀X:set(A). " +
			"∀L:set(B). " +
			"∀T:B. " +
			"∀w z:(A → B → real). " +
			"∀H:(B → real). " +
			"∀b:(A → real). " +
			"∀a e:real.",
		Hypotheses: []string{
			"finite(X)",
			"&0 ≤ a",
			"&0 < e",
			"&4 * e ≤ &1",
			"T ∈ L",
			"H(T) ≤ e ^ 2 * a",
			"∀x:A. " +
				"    x ∈ X ⇒ " +
				"    &0 ≤ b(x) ∧ " +
				"    &0 ≤ z(x, T) ∧ " +
				"    (b(x) ≤ e ^ 2 ⇒ H(T) ≤ w(x, T) + real_of_num(1) / &8) ∧ " +
				"    (∀W:B. W ∈ L ⇒ w(x, W) ≤ H(W) + e ∧ |w(x, W) - z(x, W)| ≤ a * b(x))",
			"&4 * a * real_sum(X, b) ≤ &card(X)",
		},
		Conclusion: "∃r:(A → real). " +
			"    &2 * real_sum(X, r) ≤ &card(X) ∧ " +
			"    (∀x:A. x ∈ X ⇒ &0 ≤ r(x) ∧ H(T) ≤ z(x, T) + r(x) ∧ (∀W:B. W ∈ L ⇒ z(x, W) ≤ H(W) + r(x)))",
	},
		"A86 · §4 · Schanuel/Cube/Amplification. Send the legs along dyadic chords from one origin "+
			"toward their beacons. Use joint convexity and the distant upper bounds. Apply A84 on cells "+
			"with bill at most η² and pay full price by nonnegativity elsewhere. Move back to the actual "+
			"unit offsets by G05. Choose the coarse scale to cover the loss of core volume as well."),
})}

var OrdinaryCubeUpper = ordinaryCubeUpperThm{family.Add(registry.ProofEntry{
	Name: "OrdinaryCubeUpper",
	Key:  "prop_155aef4b883bc7d7",
	Reading: "Every ordinary boundary price in the neighbourhood has a full " +
		"extension of scaffold cost at most J(β+1). All tests simultaneously " +
		"satisfy Np(Wₓ) ≤ H(W)+eₓ with nonnegative errors totalling at most NJ.",
	Deps: []registry.EntryLike{
		FinitePriceTest,
		CubeScaffold,
		DyadicSmoothing,
		StencilPrices,
		tensor_spectrum_geometry.JointMotion,
		finite_spectral_geometry.FiniteMidpointExtension,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(complex). " +
			"∀S:set(num → real). " +
			"∀T:site_tensor(complex, num → real). " +
			"∀H:(site_tensor(complex, num → real) → real). " +
			"∀L:set(site_tensor(complex, num → real)).",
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
		},
		Conclusion: "∃B:set(num → real). " +
			"∃A:set(site_tensor(complex, num → real)). " +
			"∃e β:real. " +
			"∃C k r:num. " +
			"    cube_boundary(K, B, H, A, e) ∧ " +
			"    &2 < β ∧ " +
			"    2 ≤ k ∧ " +
			"    0 < r ∧ " +
			"    (∀b:num. " +
			"    ∃N J:num. " +
			"    ∃U:set(num → real). " +
			"    ∃F:site_tensor(complex, num → real). " +
			"    ∃f:(num → (num → real) → num → real). " +
			"        N = 2 ^ (2 * r + b) ∧ " +
			"        J = N ^ (k - 1) ∧ " +
			"        cube_upper(K, B, H, A, e, S, T, L, β, C, N, J, U, F, f))",
	},
		"A83 · §4 · Schanuel/Cube/Amplification. Insert the required midpoints by G30. "+
			"Translate the coarse anchor map by at most one cell so each value stays among "+
			"that cell’s corners. Apply G05 to the whole scaffold along the midpoint tree, "+
			"then A86 on the full grid. Preserve relabelled or enlarged boundaries."),
})}

var ModularCubeLower = modularCubeLowerThm{family.Add(registry.ProofEntry{
	Name: "ModularCubeLower",
	Key:  "prop_1df162614bce3a88",
	Reading: "For the common reference boundary and every refinement, all nearby blocked modular " +
		"extensions satisfy p(G_N) ≥ J(β+H(T)−1), where G_N multiplies the scaffold and NJ target tiles.",
	Deps: []registry.EntryLike{
		tensor_blocked_spectrum.ModularMidpoints,
		FinitePriceTest,
		CubeScaffold,
		DyadicSmoothing,
		StencilPrices,
		tensor_spectrum_geometry.JointMotion,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(complex). " +
			"∀S:set(num → real). " +
			"∀T:site_tensor(complex, num → real). " +
			"∀H:(site_tensor(complex, num → real) → real). " +
			"∀L:set(site_tensor(complex, num → real)).",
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
		},
		Conclusion: "∃B:set(num → real). " +
			"∃A:set(site_tensor(complex, num → real)). " +
			"∃e β:real. " +
			"∃C k r:num. " +
			"    cube_boundary(K, B, H, A, e) ∧ " +
			"    &2 < β ∧ " +
			"    2 ≤ k ∧ " +
			"    0 < r ∧ " +
			"    (∀b:num. " +
			"    ∃N J:num. " +
			"    ∃U:set(num → real). " +
			"    ∃F:site_tensor(complex, num → real). " +
			"    ∃f:(num → (num → real) → num → real). " +
			"        N = 2 ^ (2 * r + b) ∧ " +
			"        J = N ^ (k - 1) ∧ " +
			"        cube_lower(K, B, H, A, e, S, T, L, β, C, N, J, U, F, f))",
	},
		"A22 · §4 · Schanuel/Cube/Amplification. An expensive scaffold gives the bound immediately. "+
			"Otherwise A85 anchors the hidden points. Insert finitely many midpoints by A41. Apply A86 on "+
			"the core. Each translation is injective, and joint midpoint convexity bounds the smoothed "+
			"core sum by the original full sum. Account for the core fraction and the baseline error."),
})}
