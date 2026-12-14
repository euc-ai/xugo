package pulse_circuit

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_places"
	"github.com/euc-ai/xugo/library/proofs/relations/graph/dag"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/integer_split"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_mean_width"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_read"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_reflection"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_reveal"
	"github.com/euc-ai/xugo/library/registry"
)

var PulseParameters = pulseParametersThm{family.Add(registry.ProofEntry{
	Name: "PulseParameters",
	Key:  "prop_270832bbd84430cc",
	Reading: "Choose one exponent giving admissible pulse " +
		"parameters for every position on all sufficiently large scales",
	Deps: []registry.EntryLike{
		number_field_places.Places,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(complex). " +
			"∀q:num. " +
			"∀P:set(complex). " +
			"∀β:(num → complex). " +
			"∀red:(num → complex → num). " +
			"∀rep:(num → num → complex). " +
			"∀w:real. " +
			"∀j:num. " +
			"∀c:real.",
		Hypotheses: []string{
			"digit_data(K, q, P, β, red, rep, w)",
			"1000000 ≤ q",
			"100000 ≤ j",
			"&0 < c",
		},
		Conclusion: "∃C:num. " +
			"    1 ≤ C ∧ " +
			"    eventually_scale(q, " +
			"        j, " +
			"        c, " +
			"        λb:num. " +
			"        λm:num. " +
			"        λL:set(prod(real, real)). " +
			"        λI:set(prod(real, real)). " +
			"        λW:set(prod(real, real)). " +
			"        ∀d k:num. " +
			"        ∀B:real. " +
			"            m ≤ d ∧ " +
			"            d < m * b ^ 2 ∧ " +
			"            k = COND(2 * d < m * b ^ 2, m, q) ∧ " +
			"            B = digit_precision(m, b, d) ^ C ⇒ " +
			"            pulse_ready(K, B) ∧ " +
			"            pulse_parameters(q, k, B) ∧ " +
			"            &k ≤ digit_precision(m, b, d) ∧ " +
			"            digit_precision(m, b, d) ≤ B ∧ " +
			"            (2 * d < m * b ^ 2 ⇒ " +
			"                &m ^ 100 ≤ B ∧ " +
			"                (∀x:real. x ∈ band_points(L) ⇒ x ≤ B) ∧ " +
			"                (∀x y:real. x ∈ band_points(I) ∧ |x - y| ≤ &1 / B ⇒ y ∈ band_points(L))) ∧ " +
			"            (∀i h:num. " +
			"                i < q ∧ h < q ⇒ " +
			"                integral_width(K, rep(1, i), log(B)) ∧ " +
			"                integral_width(K, rep(1, h) + β(1) * rep(1, i), log(B))))",
	},
		"D18 · §17 · Resonance/Params. Use the regularity margin for the low half and the "+
			"uniform divergence of both precisions for the lattice threshold. Interpolate the "+
			"quadratic on a mesh of step at most B⁻⁵⁰. Compare the tilt with the depth gap "+
			"and reserve ten width units and three splitting charges at each degree."),
})}

var PulseCircuit = pulseCircuitThm{family.Add(registry.ProofEntry{
	Name: "PulseCircuit",
	Key:  "prop_85fd6177e2c75107",
	Reading: "Construct both integral components of the " +
		"filtered power on a common extension of the centered labels",
	Deps: []registry.EntryLike{
		PulseParameters,
		integer_split.ExactSplit,
		integer_split.FanSplit,
		dag.DagWellfounded,
		dag.DagSubrelation,
		dag.AncestorsClosed,
		dag.DagOn,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(complex). " +
			"∀q k:num. " +
			"∀B:real. " +
			"∀n:num. " +
			"∀E:set(num). " +
			"∀V:((num → real) → num → num → num). " +
			"∀p:(num → num → num). " +
			"∀Y F:(num → num → complex).",
		Hypotheses: []string{
			"pulse_parameters(q, k, B)",
			"pulse_ready(K, B)",
			"0 < n",
			"centered_labels(E, V)",
			"held_polygon(E, V, p, pulse_control(B))",
			"∀e:num. e ∈ E ⇒ lane_permutation(n, p(e))",
			"∀i:num. " +
				"    i < n ⇒ " +
				"    held_polygon(E, V, Y(i), pulse_input(B)) ∧ " +
				"    (∀e:num. e ∈ E ⇒ integral_width(K, Y(i, e), log(B)))",
			"∀i:num. " +
				"    i < n ⇒ " +
				"    held_polygon(E, V, F(i), pulse_input(B)) ∧ " +
				"    (∀e:num. e ∈ E ⇒ integral_width(K, F(i, e), log(B)))",
		},
		Conclusion: "∃L:set(num). " +
			"∃W:((num → real) → num → num → num). " +
			"∃g:(num → num). " +
			"∃v a f h:(num → num → num → complex). " +
			"    split_projection(E, V, L, W, g) ∧ " +
			"    pulse_walk(K, n, k, B, L, W, λe:num. p(g(e)), λi:num. λe:num. Y(i, g(e)), v, a) ∧ " +
			"    pulse_walk(K, n, k, B, L, W, λe:num. p(g(e)), λi:num. λe:num. F(i, g(e)), f, h)",
	},
		"D19 · §17 · Resonance/Circuit. Order the gates by degree and then by split, product, "+
			"packet selection and summation. Start at the up packet of the permuted input. Split the "+
			"input against the inverse-permuted predecessor in the first branch and the down packet "+
			"against the predecessor in the second. Permute back, subtract and split again except at "+
			"the last degree. Use independent labels for the two components on this fixed grid."),
})}

var PulseSeedBounds = pulseSeedBoundsThm{family.Add(registry.ProofEntry{
	Name: "PulseSeedBounds",
	Key:  "prop_3515a538f00cfcf0",
	Reading: "Realize the paired circuit within n/B¹²⁰ of its nominal " +
		"price, with degree-wise widths and the final packet geometry",
	Deps: []registry.EntryLike{
		PulseCircuit,
		number_field_places.Places,
		PulseParameters,
		integer_split.FanSplit,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(complex). " +
			"∀q k:num. " +
			"∀B:real. " +
			"∀n:num. " +
			"∀E:set(num). " +
			"∀V:((num → real) → num → num → num). " +
			"∀p:(num → num → num). " +
			"∀Y F:(num → num → complex).",
		Hypotheses: []string{
			"pulse_parameters(q, k, B)",
			"pulse_ready(K, B)",
			"0 < n",
			"centered_labels(E, V)",
			"held_polygon(E, V, p, pulse_control(B))",
			"∀e:num. e ∈ E ⇒ lane_permutation(n, p(e))",
			"∀i:num. " +
				"    i < n ⇒ " +
				"    held_polygon(E, V, Y(i), pulse_input(B)) ∧ " +
				"    (∀e:num. e ∈ E ⇒ integral_width(K, Y(i, e), log(B)))",
			"∀i:num. " +
				"    i < n ⇒ " +
				"    held_polygon(E, V, F(i), pulse_input(B)) ∧ " +
				"    (∀e:num. e ∈ E ⇒ integral_width(K, F(i, e), log(B)))",
		},
		Conclusion: "∃L:set(num). " +
			"∃W:((num → real) → num → num → num). " +
			"∃g:(num → num). " +
			"∃z:real. " +
			"∃v a f h:(num → num → num → complex). " +
			"    split_birth(E, V, L, W, g, z, &n / B ^ 120) ∧ " +
			"    pulse_walk(K, n, k, B, L, W, λe:num. p(g(e)), λi:num. λe:num. Y(i, g(e)), v, a) ∧ " +
			"    pulse_walk(K, n, k, B, L, W, λe:num. p(g(e)), λi:num. λe:num. F(i, g(e)), f, h) ∧ " +
			"    (∀i l e:num. " +
			"        1 ≤ i ∧ i ≤ k ∧ l < n ∧ e ∈ L ⇒ " +
			"        integral_width(K, v(i, l, e), &i * log(B) ^ 4) ∧ " +
			"        integral_width(K, a(i, l, e), &i * log(B) ^ 4) ∧ " +
			"        integral_width(K, f(i, l, e), &i * log(B) ^ 4) ∧ " +
			"        integral_width(K, h(i, l, e), &i * log(B) ^ 4)) ∧ " +
			"    (k = q ⇒ " +
			"        ∃X T:set(num). " +
			"        ∃idx:(num → num). " +
			"        ∃sgn:(num → bool). " +
			"        ∃perm:(num → num → num → num). " +
			"        ∃x y u:(num → num → num → complex). " +
			"        ∃Ix Iy Iu:(num → prod(real, real)). " +
			"            seed_geometry(K, " +
			"                q, " +
			"                n, " +
			"                L, " +
			"                W, " +
			"                v(k), " +
			"                B ^ 210, " +
			"                X, " +
			"                T, " +
			"                idx, " +
			"                sgn, " +
			"                perm, " +
			"                x, " +
			"                y, " +
			"                u, " +
			"                Ix, " +
			"                Iy, " +
			"                Iu) ∧ " +
			"            seed_height(K, " +
			"                q, " +
			"                n, " +
			"                L, " +
			"                W, " +
			"                v(k), " +
			"                B ^ 210, " +
			"                X, " +
			"                T, " +
			"                idx, " +
			"                sgn, " +
			"                perm, " +
			"                x, " +
			"                y, " +
			"                u, " +
			"                Ix, " +
			"                Iy, " +
			"                Iu, " +
			"                &k * log(B) ^ 4) ∧ " +
			"            card(X) ≤ 2 * pulse_bins(B) ∧ " +
			"            card(T) ≤ 2 * pulse_bins(B) ^ 3)",
	},
		"D20 · §17 · Resonance/Seed/Bank. Charge each fan per lane and both components. Two branches "+
			"and the gap cost at most six times n/B¹⁶⁰ per degree. Bound each degree by ten new width "+
			"units including the sums and the difference. At the last product use the mesh-to-gap ratio to "+
			"extend the filter test to every triple of slopes. The unused packets witness the difference "+
			"from the product. The first factors come from two fans with disjoint interiors in each."),
})}

var MirrorRealization = mirrorRealizationThm{family.Add(registry.ProofEntry{
	Name: "MirrorRealization",
	Key:  "prop_2f2c2baa78f0711e",
	Reading: "On all sufficiently large lane counts the same " +
		"pulse realizes the initial price bound and the mirror gain",
	Deps: []registry.EntryLike{
		PulseSeedBounds,
		tensor_reflection.MirrorBound,
		PulseParameters,
		tensor_reveal.CenteredCopies,
		tensor_read.FreshRead,
		tensor_mean_width.FlatLaw,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(complex). " +
			"∀q:num. " +
			"∀P:set(complex). " +
			"∀β:(num → complex). " +
			"∀red:(num → complex → num). " +
			"∀rep:(num → num → complex). " +
			"∀w:real. " +
			"∀k:num. " +
			"∀B:real. " +
			"∀H:(site_tensor(complex, num → real) → real). " +
			"∀J:(site_tensor(num, num → real) → real). " +
			"∀low:bool.",
		Hypotheses: []string{
			"digit_data(K, q, P, β, red, rep, w)",
			"pulse_parameters(q, k, B)",
			"pulse_ready(K, B)",
			"geom_price_pair(K, q, H, J)",
			"∀i j:num. " +
				"    i < q ∧ j < q ⇒ " +
				"    integral_width(K, rep(1, i), log(B)) ∧ " +
				"    integral_width(K, rep(1, j) + β(1) * rep(1, i), log(B))",
			"¬low ⇒ k = q",
		},
		Conclusion: "∃N:num. " +
			"    0 < N ∧ " +
			"    (∀n:num. " +
			"        N ≤ n ⇒ " +
			"        ∃E:set(num). " +
			"        ∃V Z:((num → real) → num → num → num). " +
			"        ∃p Y A:(num → num → num). " +
			"        ∃v a f h:(num → num → num → complex). " +
			"            pulse_batch(K, q, P, β, red, rep, w, k, B, n, low, E, V, p, Y, A, v, a, f, h) ∧ " +
			"            pulse_low_view(k, low, E, V, A, Z) ∧ " +
			"            pulse_mirror(q, n, B, J, E, Z, p, Y) ∧ " +
			"            signal_price(field_ring(K), H, E, V) + " +
			"            COND(low, " +
			"                &n * " +
			"                log(&q) * " +
			"                (plane_width(pulse_input(B) ∪ {digit_axis(&10 * &k)}) - " +
			"                    plane_width(pulse_input(B))), " +
			"                &0) ≤ " +
			"            signal_price(digit_ring(q), J, E, Z) + &n / B ^ 120 ∧ " +
			"            (∀i l e:num. " +
			"                1 ≤ i ∧ i ≤ k ∧ l < n ∧ e ∈ E ⇒ " +
			"                integral_width(K, v(i, l, e), &i * log(B) ^ 4) ∧ " +
			"                integral_width(K, a(i, l, e), &i * log(B) ^ 4) ∧ " +
			"                integral_width(K, f(i, l, e), &i * log(B) ^ 4) ∧ " +
			"                integral_width(K, h(i, l, e), &i * log(B) ^ 4)) ∧ " +
			"            (k = q ⇒ " +
			"                ∃X T:set(num). " +
			"                ∃idx:(num → num). " +
			"                ∃sgn:(num → bool). " +
			"                ∃perm:(num → num → num → num). " +
			"                ∃x y u:(num → num → num → complex). " +
			"                ∃Ix Iy Iu:(num → prod(real, real)). " +
			"                    seed_geometry(K, " +
			"                        q, " +
			"                        n, " +
			"                        E, " +
			"                        V, " +
			"                        v(k), " +
			"                        B ^ 210, " +
			"                        X, " +
			"                        T, " +
			"                        idx, " +
			"                        sgn, " +
			"                        perm, " +
			"                        x, " +
			"                        y, " +
			"                        u, " +
			"                        Ix, " +
			"                        Iy, " +
			"                        Iu) ∧ " +
			"                    seed_height(K, " +
			"                        q, " +
			"                        n, " +
			"                        E, " +
			"                        V, " +
			"                        v(k), " +
			"                        B ^ 210, " +
			"                        X, " +
			"                        T, " +
			"                        idx, " +
			"                        sgn, " +
			"                        perm, " +
			"                        x, " +
			"                        y, " +
			"                        u, " +
			"                        Ix, " +
			"                        Iy, " +
			"                        Iu, " +
			"                        &k * log(B) ^ 4) ∧ " +
			"                    card(X) ≤ 2 * pulse_bins(B) ∧ " +
			"                    card(T) ≤ 2 * pulse_bins(B) ^ 3))",
	},
		"D30 · §17 · Resonance/Integration/Realization. Choose the mirror cutoff and holding "+
			"sets before the lane count. Use independent input and controller diagonals and a "+
			"second independent input in the low case. Pull its residue copy and the permuted "+
			"reveal back before splitting. Apply the common nominal estimate in both contexts. The "+
			"mirror tail, finite-lane approximation and splitting loss fit within B⁻¹¹⁰ per lane."),
})}
