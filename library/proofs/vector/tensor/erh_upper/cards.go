package erh_upper

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_places"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/bose_pressure"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/sensor_boost"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_activation"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_adelic"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_masks"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_mean_width"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_reveal"
	"github.com/euc-ai/xugo/library/registry"
)

var CatalystLower = catalystLowerThm{family.Add(registry.ProofEntry{
	Name: "CatalystLower",
	Key:  "prop_bfeb1fff533513a2",
	Reading: "Reduction at the growing split prime separates independent " +
		"integral labels of log width at most Rm. Their capped catalyst has net " +
		"pressure at least log(#Z)/100 up to an error tending to zero at fixed m.",
	Deps: []registry.EntryLike{
		sensor_boost.Boost,
		number_field_places.Places,
		number_field_places.ProductFormula,
		tensor_adelic.ResiduePrice,
		tensor_masks.MaskBound,
		tensor_masks.FrobeniusRead,
		number_field_places.IntegralLabelCode,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(complex). ∀H:(site_tensor(complex, num → real) → real). ∀M R:real.",
		Hypotheses: []string{
			"nf_host(K)",
			"adelic_comparison(H)",
			"&0 < M",
			"&0 < R",
		},
		Conclusion: "∃m₀:num. " +
			"∀m l:num. " +
			"∀P:set(complex). " +
			"∀πq:(complex → num). " +
			"∀S:prod(set(num), prod(num → num, prod(num → num → complex, num → real))). " +
			"∀z:(num → real). " +
			"∀a:(num → complex). " +
			"∀Z:set(num). " +
			"∀w:(num → complex). " +
			"∀W:((num → real) → num → num → num). " +
			"    m₀ ≤ m ∧ " +
			"    sensor_data(K, ∅, S, z) ∧ " +
			"    sensor_period(S, z, a, l, M) ∧ " +
			"    sensor_prime(K, m, l, P, πq) ∧ " +
			"    sensor_independent(Z, w, W) ∧ " +
			"    (∀i:num. i ∈ Z ⇒ integral_width(K, w(i), R * &m)) ⇒ " +
			"    (∀i j:num. i ∈ Z ∧ j ∈ Z ∧ πq(w(i)) = πq(w(j)) ⇒ i = j) ∧ " +
			"    (∃C ε:(num → real). " +
			"        sensor_catalyst(H, S, z, a, Z, w, W, M, C) ∧ " +
			"        ε ⟶ real_of_num(0) ∧ " +
			"        (∀t:num. 0 < t ⇒ log(&card(Z)) / &100 - ε(t) ≤ C(t)))",
	},
		"U20 · §12.3 · Activation/Extraction/Cap. A collision would make ℓ divide a "+
			"nonzero difference norm below ℓ. Obtain a residue price for this place and "+
			"the same geometric price. Apply the prime-field copying bound on the "+
			"covered band, then delete the masks and compute the independent wire price."),
})}

var SharedInterpolation = sharedInterpolationThm{family.Add(registry.ProofEntry{
	Name: "SharedInterpolation",
	Key:  "prop_bf44bea3412846e9",
	Reading: "For B = m³ copies a single interpolation index decodes an exact output. " +
		"At every scale the amplified pressure plus the catalyst costs at most the enlarged " +
		"wire price and O(m) extra. The resulting pressure increment is uniformly O(m⁻²).",
	Deps: []registry.EntryLike{
		CatalystLower,
		number_field_places.Places,
		tensor_reveal.CenteredCopies,
		bose_pressure.TapRules,
		tensor_masks.MaskBound,
		tensor_mean_width.FlatLaw,
		number_field_places.IntegralLabelCode,
		tensor_activation.PressureLimsup,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(complex). ∀H:(site_tensor(complex, num → real) → real). ∀M R:real.",
		Hypotheses: []string{
			"nf_host(K)",
			"adelic_comparison(H)",
			"&0 < M",
			"&0 < R",
		},
		Conclusion: "∃D:real. ∃m₀:num. " +
			"    &0 < D ∧ " +
			"    (∀m B l:num. " +
			"    ∀P:set(complex). " +
			"    ∀πq:(complex → num). " +
			"    ∀E:set(num). " +
			"    ∀V:((num → real) → num → num → num). " +
			"    ∀S:prod(set(num), prod(num → num, prod(num → num → complex, num → real))). " +
			"    ∀z:(num → real). " +
			"    ∀a:(num → complex). " +
			"    ∀Y:((num → real) → num → num → num). " +
			"        m₀ ≤ m ∧ " +
			"        B = m ^ 3 ∧ " +
			"        sensor_period(S, z, a, l, M) ∧ " +
			"        sensor_prime(K, m, l, P, πq) ∧ " +
			"        sensor_data(K, E, S, z) ∧ " +
			"        centered_labels(E, V) ∧ " +
			"        sensor_exact(E, V, a, Y) ∧ " +
			"        (∀i:num. i ∈ E ⇒ integral_width(K, a(i), R * &m)) ⇒ " +
			"        sensor_decoder(image(a, E), B) ∧ " +
			"        (∃Z:set(num). " +
			"        ∃w:(num → complex). " +
			"        ∃W:((num → real) → num → num → num). " +
			"        ∃Z₁:set(complex). " +
			"        ∃C ε:(num → real). " +
			"            sensor_independent(Z, w, W) ∧ " +
			"            finite(Z₁) ∧ " +
			"            Z₁ ⊆ nf_integers(K).carrier ∧ " +
			"            log(&card(Z₁) / &card(Z)) ≤ D / &m ^ 2 ∧ " +
			"            (∀e i c:num. " +
			"                e ∈ E ∧ i ∈ Z ∧ 1 ≤ c ∧ c ≤ B * card(image(a, E)) + 1 ⇒ " +
			"                w(i) + complex_of_real(&c) * a(e) ∈ Z₁) ∧ " +
			"            sensor_catalyst(H, S, z, a, Z, w, W, M, C) ∧ " +
			"            ε ⟶ real_of_num(0) ∧ " +
			"            (∀t:num. " +
			"                0 < t ⇒ " +
			"                log(&card(Z)) / &100 - ε(t) ≤ C(t) ∧ " +
			"                &B * (sensor_net(H, E, Y, S, z, t) + C(t)) ≤ " +
			"                &B * (sensor_net(H, E, V, S, z, t) + log(&card(Z₁)) / &100) + D * &m) ∧ " +
			"            sensor_bar(H, E, Y, S, z) ≤ " +
			"            sensor_bar(H, E, V, S, z) + log(&card(Z₁) / &card(Z)) / &100 + D * &m / &B))",
	},
		"U21 · §12.3 · Activation/Extraction/Interpolate. Choose nested boxes containing every "+
			"translate z + cw for 1 ≤ c ≤ BM + 1, where M counts output values. Pay for the diagonal index "+
			"once across the bounded segment. Restrict at the origin and interpolate twice at the output, "+
			"preserving the degree legs. Cancel the catalyst at each scale before taking upper limits."),
})}

var ExactCopies = exactCopiesThm{family.Add(registry.ProofEntry{
	Name: "ExactCopies",
	Key:  "prop_ff9372f6f542ae3",
	Reading: "For every positive ε, sufficiently large excess scales give an output price " +
		"at most the initial price plus the low charge and (4+ε)n for every admissible family.",
	Deps: []registry.EntryLike{
		sensor_boost.Boost,
		CatalystLower,
		SharedInterpolation,
		number_field_places.Places,
		number_field_places.ProductFormula,
		tensor_adelic.ResiduePrice,
		tensor_masks.FrobeniusRead,
		tensor_masks.MaskBound,
		number_field_places.IntegralLabelCode,
		tensor_activation.PressureLimsup,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(complex). " +
			"∀q:num. " +
			"∀P:set(complex). " +
			"∀β:(num → complex). " +
			"∀red:(num → complex → num). " +
			"∀rep:(num → num → complex). " +
			"∀w:real.",
		Hypotheses: []string{
			"nf_galois(K)",
			"prime_density(K)",
			"digit_data(K, q, P, β, red, rep, w)",
		},
		Conclusion: "∃H:(site_tensor(complex, num → real) → real). " +
			"∃J:(site_tensor(num, num → real) → real). " +
			"    adelic_comparison(H) ∧ " +
			"    geom_price_pair(K, q, H, J) ∧ " +
			"    (∀j:num. ∀c:real. ∀g:permutation(complex). ∀C:num. ∀ε:real. " +
			"        &0 < ε ⇒ " +
			"        eventually_scale(q, " +
			"            j, " +
			"            c, " +
			"            λb:num. " +
			"            λm:num. " +
			"            λL:set(prod(real, real)). " +
			"            λI:set(prod(real, real)). " +
			"            λW:set(prod(real, real)). " +
			"                prime_excess_at(K, q, b, m, I, W, g) ⇒ " +
			"                ∀n:num. " +
			"                ∀E:set(num). " +
			"                ∀V:((num → real) → num → num → num). " +
			"                ∀D:set(num). " +
			"                ∀x:(num → num → complex). " +
			"                ∀h:(num → real). " +
			"                ∀t:(num → real). " +
			"                ∀v:(num → real). " +
			"                ∀U:(num → set(num → real)). " +
			"                ∀B:(num → set(prod(real, real))). " +
			"                ∀y:(num → num → complex). " +
			"                ∀Z:((num → real) → num → num → num). " +
			"                    admissible(K, q, b, m, I, C, n, E, V, D, x, h, t, v, U, B, y) ∧ " +
			"                    output_labels(E, V, D, x, v, n, y, red(1), Z) ⇒ " +
			"                    J(label_tensor(digit_ring(q), E, Z)) ≤ " +
			"                    H(label_tensor(field_ring(K), E, V)) + " +
			"                    low_charge(q, D, v, U) + " +
			"                    (&4 + ε) * &n))",
	},
		"U14 · §12.3 · Activation/Extraction/Final. Recover all exact outputs lane by lane with "+
			"U21, uniformly bounding the enlarged boxes and shared interpolation overhead. Once "+
			"represented by basis vectors, reduce the coefficients at q and apply A07, R16 and R15 "+
			"to recover low copies. The final extraction costs at most nε beyond the sensor budget."),
})}

var ArithmeticBound = arithmeticBoundThm{family.Add(registry.ProofEntry{
	Name: "ArithmeticBound",
	Key:  "prop_ec4b1f2fbdcb6398",
	Reading: "A Galois field with prime density and fixed digit data admits a " +
		"single geometric price pair for which all admissible gains are at most " +
		"five on sufficiently large excess scales for each choice of parameters.",
	Deps: []registry.EntryLike{
		sensor_boost.LowExpense,
		sensor_boost.Boost,
		ExactCopies,
		tensor_adelic.AdelicComparison,
		tensor_adelic.ResiduePrice,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(complex). " +
			"∀q:num. " +
			"∀P:set(complex). " +
			"∀β:(num → complex). " +
			"∀red:(num → complex → num). " +
			"∀rep:(num → num → complex). " +
			"∀w:real.",
		Hypotheses: []string{
			"nf_galois(K)",
			"prime_density(K)",
			"digit_data(K, q, P, β, red, rep, w)",
		},
		Conclusion: "∃H:(site_tensor(complex, num → real) → real). " +
			"∃J:(site_tensor(num, num → real) → real). " +
			"    geom_price_pair(K, q, H, J) ∧ " +
			"    (∀j:num. ∀c:real. ∀g:permutation(complex). ∀C:num. " +
			"        eventually_scale(q, " +
			"            j, " +
			"            c, " +
			"            λb:num. " +
			"            λm:num. " +
			"            λL:set(prod(real, real)). " +
			"            λI:set(prod(real, real)). " +
			"            λW:set(prod(real, real)). " +
			"                prime_excess_at(K, q, b, m, I, W, g) ⇒ " +
			"                ∀a:real. admissible_gain(K, q, red, b, m, I, C, H, J, a) ⇒ a ≤ &5))",
	},
		"U15 · Theorem 5.5 · Activation/Theorem. Fix H from A06 and the digit price "+
			"from A07 before the scale parameters. The successive allowances in U10, U13 "+
			"and U14 are n, 3n and n. Set ε=1 and divide by the positive lane count. The "+
			"auxiliary prime price chosen at each scale is used only for extraction."),
})}

var DeepBudget = deepBudgetThm{family.Add(registry.ProofEntry{
	Name: "DeepBudget",
	Key:  "prop_79fe101fedc5f557",
	Reading: "Under a weighted angular budget MnX^(1−ω) at coefficient τ, the same prices give " +
		"the per-lane upper bound 5 at every depth in (0, 3τ/4], with unchanged low legs and tag test.",
	Deps: []registry.EntryLike{
		ExactCopies,
		tensor_reveal.Reveal,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(complex). " +
			"∀q:num. " +
			"∀P:set(complex). " +
			"∀β:(num → complex). " +
			"∀red:(num → complex → num). " +
			"∀rep:(num → num → complex). " +
			"∀w:real.",
		Hypotheses: []string{
			"nf_galois(K)",
			"prime_density(K)",
			"digit_data(K, q, P, β, red, rep, w)",
		},
		Conclusion: "∃H:(site_tensor(complex, num → real) → real). " +
			"∃J:(site_tensor(num, num → real) → real). " +
			"    adelic_comparison(H) ∧ " +
			"    geom_price_pair(K, q, H, J) ∧ " +
			"    (∀j:num. ∀c:real. ∀C:num. ∀g:permutation(complex). ∀τ ω M:real. " +
			"        &0 < τ ∧ τ ≤ &1 ∧ &0 < ω ∧ ω < &1 ∧ &0 < M ⇒ " +
			"        eventually_scale(q, " +
			"            j, " +
			"            c, " +
			"            λb:num. " +
			"            λm:num. " +
			"            λL:set(prod(real, real)). " +
			"            λI:set(prod(real, real)). " +
			"            λW:set(prod(real, real)). " +
			"            ∀n:num. " +
			"            ∀E:set(num). " +
			"            ∀V:((num → real) → num → num → num). " +
			"            ∀D:set(num). " +
			"            ∀x:(num → num → complex). " +
			"            ∀h t v:(num → real). " +
			"            ∀U:(num → set(num → real)). " +
			"            ∀B:(num → set(prod(real, real))). " +
			"            ∀y:(num → num → complex). " +
			"            ∀Z:((num → real) → num → num → num). " +
			"            ∀d:real. " +
			"                angular_admissible(K, " +
			"                    q, " +
			"                    b, " +
			"                    m, " +
			"                    I, " +
			"                    C, " +
			"                    n, " +
			"                    E, " +
			"                    V, " +
			"                    D, " +
			"                    x, " +
			"                    h, " +
			"                    t, " +
			"                    v, " +
			"                    U, " +
			"                    B, " +
			"                    y, " +
			"                    τ, " +
			"                    ω, " +
			"                    M) ∧ " +
			"                prime_excess_at(K, q, b, m, I, W, g) ∧ " +
			"                &0 < d ∧ " +
			"                d ≤ &3 * τ / &4 ∧ " +
			"                centered_labels(E, Z) ∧ " +
			"                (∀u:(num → real). ∀e f:num. " +
			"                    e ∈ E ∧ f ∈ E ⇒ " +
			"                    (Z(u, e) = Z(u, f) ⇔ " +
			"                        V(u, e) = V(u, f) ∧ " +
			"                        (∀i:num. " +
			"                            i ∈ D ∧ u = digit_axis(v(i)) ⇒ red(1, x(i, e)) = red(1, x(i, f))) ∧ " +
			"                        (u = digit_axis(d) ⇒ ∀i:num. i < n ⇒ y(i, e) = y(i, f)))) ⇒ " +
			"                excess_per_lane(K, q, n, H, J, E, V, Z, D, v, U) ≤ &5))",
	},
		"U16 · Corollary 12.3 · strengthened paper statement. Approach the endpoint in "+
			"finitely many passes with gaps m^(−2j/J). Use the preceding exact legs as free reads "+
			"and charge only the uncovered angular excess. Choose J large relative to ω, move the "+
			"last O(m⁻²) distance by the alphabet bound and interpolate back to shallower depths."),
})}
