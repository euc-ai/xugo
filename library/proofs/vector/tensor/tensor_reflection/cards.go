package tensor_reflection

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/real/real_convex"
	"github.com/euc-ai/xugo/library/proofs/topology/cat_comparison"
	"github.com/euc-ai/xugo/library/proofs/topology/metric_ultralimit"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/finite_spectral_geometry"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/spectral_extension"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/spectral_prices"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_mean_width"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_reveal"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_spectrum_geometry"
	"github.com/euc-ai/xugo/library/registry"
)

var PermutationLimit = permutationLimitThm{family.Add(registry.ProofEntry{
	Name: "PermutationLimit",
	Key:  "prop_98a742f669757dc2",
	Reading: "Twisting tensor powers by a shared permutation gives a finite " +
		"limiting price, monotone under restriction and subadditive under products",
	Deps: []registry.EntryLike{
		tensor_spectrum_geometry.JointMotion,
		tensor_reveal.Reveal,
		spectral_prices.PriceProduct,
	},
	Build: family.Card(Statement{
		Binders: "∀R:ring_ops(A). " +
			"∀G:(site_tensor(A, num → real) → real). " +
			"∀I B C:set(num). " +
			"∀z:(num → num → real). " +
			"∀T:site_tensor(A, num).",
		Hypotheses: []string{
			"geom_price(R, G)",
			"mirror_pages(I, B, C, z)",
			"site_tensor_on(R, I, T)",
			"site_nonzero(R, T)",
		},
		Conclusion: "(λn:num. mirror_expense(R, G, I, B, C, z, T, n) / &n) ⟶ " +
			"permuted_price(R, G, I, B, C, z, T) ∧ " +
			"real_has_sup({mirror_expense(R, G, I, B, C, z, T, n) / &n:real | n:num | 0 < n}, " +
			"    permuted_price(R, G, I, B, C, z, T)) ∧ " +
			"((∀i:num. i ∈ B ⇒ T.labels(i) = {λk:num. 0}) ∨ " +
			"    (∀i:num. i ∈ I ∖ B ⇒ T.labels(i) = {λk:num. 0}) ⇒ " +
			"    permuted_price(R, G, I, B, C, z, T) = G(site_group(R, T, z))) ∧ " +
			"(∀U:site_tensor(A, num). " +
			"    site_tensor_on(R, I, U) ∧ site_nonzero(R, U) ⇒ " +
			"    (site_restriction(R, I, T, U) ⇒ " +
			"        permuted_price(R, G, I, B, C, z, T) ≤ permuted_price(R, G, I, B, C, z, U)) ∧ " +
			"    permuted_price(R, G, I, B, C, z, site_product(R, T, U)) ≤ " +
			"    permuted_price(R, G, I, B, C, z, T) + permuted_price(R, G, I, B, C, z, U) ∧ " +
			"    ((∀i:num. i ∈ B ⇒ T.labels(i) = {λk:num. 0}) ∨ " +
			"        (∀i:num. i ∈ I ∖ B ⇒ T.labels(i) = {λk:num. 0}) ⇒ " +
			"        permuted_price(R, G, I, B, C, z, site_product(R, T, U)) = " +
			"        permuted_price(R, G, I, B, C, z, T) + permuted_price(R, G, I, B, C, z, U)))",
	},
		"D04 · Lemma 16.6 · Reflection/Mirror/TwistLimit. Subtract the diagonal cost "+
			"of the controller. Concatenating permutations gives superadditivity and a "+
			"transmission bound gives a finite supremum. Commute local tensor powers "+
			"through the twists. Compare two controllers with one shared controller for "+
			"products. A factor on one page separates by permuting its shared legs locally."),
})}

var ControlledVectors = controlledVectorsThm{family.Add(registry.ProofEntry{
	Name:    "ControlledVectors",
	Key:     "prop_1043da1e4b1b52b7",
	Reading: "The normalized price of vectors controlled from a lower half-plane has supremum one",
	Deps: []registry.EntryLike{
		spectral_extension.SpectralExtension,
		spectral_extension.SimultaneousBounds,
		tensor_mean_width.FlatLaw,
		tensor_reveal.Reveal,
		metric_ultralimit.PointedUltralimit,
		cat_comparison.CATComparison,
		cat_comparison.FirstVariation,
		metric_ultralimit.FlatTangent,
		spectral_extension.ProportionalPoint,
		spectral_extension.FamilySpectralLimit,
		tensor_spectrum_geometry.JointMotion,
		finite_spectral_geometry.ZeroDistanceQuotient,
		real_convex.ConvexChordSlopes,
	},
	Build: family.Card(Statement{
		Binders: "∀R:ring_ops(A). ∀G:(site_tensor(A, num → real) → real). ∀S:set(num → real).",
		Hypotheses: []string{
			"geom_price(R, G)",
			"finite(S)",
			"digit_axis(&0) ∈ S",
			"2 ≤ card(S)",
			"∀u:(num → real). u ∈ S ⇒ digit_plane(u) ∧ u(1) ≤ &0",
		},
		Conclusion: "real_has_sup({a:real | " +
			"        ∃m d:num. ∃v:(num → num → A). " +
			"            1 ≤ m ∧ " +
			"            2 ≤ d ∧ " +
			"            (∀i j:num. i < m ∧ j < d ⇒ v(i, j) ∈ R.carrier) ∧ " +
			"            site_nonzero(R, mirror_vector(R, S, m, d, v)) ∧ " +
			"            a = (G(mirror_vector(R, S, m, d, v)) - plane_width(S) * log(&m)) / log(&d)}, " +
			"    &1)",
	},
		"D03 · Lemma 16.4 · Reflection/Mirror/CapacityMain. Transmission from the origin gives "+
			"the upper bound. Fit the price constraints on finite prefixes, select zero extra width "+
			"and small distance, quotient zero distances and complete the ultralimit. If distance "+
			"decreases vertically, take a horizontal direction with nonnegative derivative. First "+
			"variation in the tangent cone and the width law rule out the resulting strict angle gap."),
})}

var WireWitness = wireWitnessThm{family.Add(registry.ProofEntry{
	Name:    "WireWitness",
	Key:     "prop_2569e77313e72363",
	Reading: "A wire between the two vertical unit points has limiting price 2 log d",
	Deps: []registry.EntryLike{
		ControlledVectors,
		PermutationLimit,
	},
	Build: family.Card(Statement{
		Binders: "∀R:ring_ops(A). " +
			"∀G:(site_tensor(A, num → real) → real). " +
			"∀I B C:set(num). " +
			"∀z:(num → num → real). " +
			"∀d:num.",
		Hypotheses: []string{
			"geom_price(R, G)",
			"mirror_pages(I, B, C, z)",
			"1 ≤ d",
			"card(I) = 2",
			"card(B) = 1",
			"∀i:num. i ∈ I ⇒ z(i) = λi:num. COND(i = 0, &0, COND(i = 1, &1, &0))",
		},
		Conclusion: "permuted_price(R, G, I, B, C, z, site_diagonal(R, I, number_labels(d))) = " +
			"&2 * log(&d)",
	},
		"D05 · Lemma 16.7 · Reflection/Mirror/TwistWire. Route the label through the "+
			"common origin for the upper bound. For the reverse bound take nearly extremal "+
			"controlled vectors and tensor powers. Test both ends of the wire with these "+
			"vectors, then divide by the power and let the approximation loss vanish."),
})}

var UnfoldPages = unfoldPagesThm{family.Add(registry.ProofEntry{
	Name: "UnfoldPages",
	Key:  "prop_f2e10312603e9a2d",
	Reading: "Realize both spectral planes with common controls and wire " +
		"distance two, bounding the specified tensor by its twisted price",
	Deps: []registry.EntryLike{
		PermutationLimit,
		WireWitness,
		spectral_extension.SpectralExtension,
		spectral_extension.SimultaneousBounds,
		metric_ultralimit.PointedUltralimit,
		spectral_extension.ProportionalPoint,
		spectral_extension.FamilySpectralLimit,
		tensor_spectrum_geometry.JointMotion,
		tensor_mean_width.FlatLaw,
		finite_spectral_geometry.ZeroDistanceQuotient,
	},
	Build: family.Card(Statement{
		Binders: "∀R:ring_ops(A). " +
			"∀G:(site_tensor(A, num → real) → real). " +
			"∀I B C:set(num). " +
			"∀z:(num → num → real). " +
			"∀T:site_tensor(A, num).",
		Hypotheses: []string{
			"geom_price(R, G)",
			"mirror_pages(I, B, C, z)",
			"site_tensor_on(R, I, T)",
			"site_nonzero(R, T)",
		},
		Conclusion: "∃Y:set(num → real). " +
			"∃Gx:(site_tensor(A, num → real) → real). " +
			"∃f g:((num → real) → num → real). " +
			"    spectral_prices(R, Y, Gx) ∧ " +
			"    cat_space(Y, price_distance(R, Gx)) ∧ " +
			"    metric_complete(Y, price_distance(R, Gx)) ∧ " +
			"    price_distance(R, " +
			"        Gx, " +
			"        f(λi:num. COND(i = 0, &0, COND(i = 1, &1, &0))), " +
			"        g(λi:num. COND(i = 0, &0, COND(i = 1, &1, &0)))) = " +
			"    &2 ∧ " +
			"    (∀i:num. i ∈ C ⇒ f(z(i)) = g(z(i))) ∧ " +
			"    (∀h:((num → real) → num → real). " +
			"        h = f ∨ h = g ⇒ " +
			"        (∀u:(num → real). digit_plane(u) ⇒ h(u) ∈ Y) ∧ " +
			"        (∀L:set(num). ∀U:site_tensor(A, num). ∀w:(num → num → real). " +
			"            site_tensor_on(R, L, U) ∧ " +
			"            site_nonzero(R, U) ∧ " +
			"            (∀i:num. i ∈ L ⇒ digit_plane(w(i))) ⇒ " +
			"            log(&2) * Gx(site_group(R, U, λi:num. h(w(i)))) = G(site_group(R, U, w)))) ∧ " +
			"    log(&2) * Gx(site_group(R, T, λi:num. COND(i ∈ B, g(z(i)), f(z(i))))) ≤ " +
			"    permuted_price(R, G, I, B, C, z, T)",
	},
		"D06 · Lemma 16.8 · Reflection/Mirror/FitUnfoldProof. Include the target support "+
			"and controls in each finite prefix. Positive control width identifies the two "+
			"scaling factors. The wire bound forces equality in the path through the origin "+
			"before selecting a point for the target. Rescale, identify zero distances and "+
			"take the pointed ultralimit. Continuity extends both maps and every finite price."),
})}

var ReflectedDiagonal = reflectedDiagonalThm{family.Add(registry.ProofEntry{
	Name:    "ReflectedDiagonal",
	Key:     "prop_6c2225f7213da2d0",
	Reading: "The limiting diagonal price in the common strip is the reflected width times log d",
	Deps: []registry.EntryLike{
		UnfoldPages,
		tensor_mean_width.FlatLaw,
		tensor_reveal.Reveal,
	},
	Build: family.Card(Statement{
		Binders: "∀R:ring_ops(A). " +
			"∀G:(site_tensor(A, num → real) → real). " +
			"∀I B C:set(num). " +
			"∀z:(num → num → real). " +
			"∀d:num.",
		Hypotheses: []string{
			"geom_price(R, G)",
			"mirror_pages(I, B, C, z)",
			"1 ≤ d",
			"B ≠ ∅",
			"I ∖ B ≠ ∅",
			"∀i:num. i ∈ I ⇒ &0 ≤ z(i, 1) ∧ digit_axis(z(i, 0)) ∈ plane_hull(image(z, C))",
		},
		Conclusion: "permuted_price(R, G, I, B, C, z, site_diagonal(R, I, number_labels(d))) = " +
			"plane_width(image(z, I ∖ B) ∪ " +
			"    image(λi:num. λj:num. COND(j = 0, z(i, 0), COND(j = 1, -z(i, 1), &0)), B)) * " +
			"log(&d)",
	},
		"D07 · Corollary 16.9 · Reflection/Mirror/WidthLaw. Unfold the pages and use the "+
			"CAT(0) inequality on joined vertical lines to realize the reflected strip "+
			"isometrically. For the upper bound route labels through the endpoints of the "+
			"horizontal slice of the hull. Subtract its width once to remove double counting. "+
			"For the lower bound enlarge the control set by the two horizontal unit points if "+
			"necessary. The reveal inequality ensures the normalized twist cannot increase."),
})}

var MirrorBound = mirrorBoundThm{family.Add(registry.ProofEntry{
	Name: "MirrorBound",
	Key:  "prop_8fcaea231b844058",
	Reading: "The normalized mirror increment converges and " +
		"loses at most 1/(2t) from the infinite-arc lower bound",
	Deps: []registry.EntryLike{
		ReflectedDiagonal,
		tensor_mean_width.CopyWidth,
	},
	Build: family.Card(Statement{
		Binders: "∀R:ring_ops(A). " +
			"∀G:(site_tensor(A, num → real) → real). " +
			"∀I B C:set(num). " +
			"∀z:(num → num → real). " +
			"∀d:num. " +
			"∀A₀:set(num → real). " +
			"∀t:real.",
		Hypotheses: []string{
			"geom_price(R, G)",
			"mirror_pages(I, B, C, z)",
			"2 ≤ d",
			"&1 ≤ t",
			"image(z, B) = {λi:num. COND(i = 0, -&1, COND(i = 1, &1, &0))}",
			"finite(A₀)",
			"digit_axis(&0) ∈ A₀",
			"A₀ ⊆ image(z, I ∖ B)",
			"∀u:(num → real). u ∈ A₀ ⇒ &0 ≤ u(1) ∧ digit_axis(u(0)) ∈ plane_hull(image(z, C))",
			"digit_axis(t) ∈ plane_hull(image(z, C))",
			"digit_axis(-t) ∈ plane_hull(image(z, C))",
			"∀P:(num → real). " +
				"    digit_plane(P) ∧ &0 < P(0) ⇒ " +
				"    (P(1) ≤ -P(0) ⇒ plane_support(A₀, P) = &0) ∧ " +
				"    (-(t * P(0)) ≤ P(1) ⇒ plane_support(A₀, P) = plane_support(image(z, I ∖ B), P))",
		},
		Conclusion: "(λn:num. " +
			"    (mirror_expense(R, G, I, B, C, z, site_diagonal(R, I, number_labels(d)), n) - " +
			"        plane_width(image(z, I ∖ B)) * &n * log(&d)) / " +
			"    (&n * log(&d))) ⟶ " +
			"permuted_price(R, G, I, B, C, z, site_diagonal(R, I, number_labels(d))) / log(&d) - " +
			"plane_width(image(z, I ∖ B)) ∧ " +
			"(real_sqrt(real_of_num(2)) - (t + &1) / real_sqrt(t ^ 2 + &1)) / &2 ≤ " +
			"permuted_price(R, G, I, B, C, z, site_diagonal(R, I, number_labels(d))) / log(&d) - " +
			"plane_width(image(z, I ∖ B)) ∧ " +
			"&0 ≤ " +
			"(real_sqrt(real_of_num(2)) - &1) / &2 - " +
			"(real_sqrt(real_of_num(2)) - (t + &1) / real_sqrt(t ^ 2 + &1)) / &2 ∧ " +
			"(real_sqrt(real_of_num(2)) - &1) / &2 - " +
			"(real_sqrt(real_of_num(2)) - (t + &1) / real_sqrt(t ^ 2 + &1)) / &2 ≤ " +
			"&1 / (&2 * t)",
	},
		"D08 · Theorem 16.1 · Reflection/Mirror/Main. Compare the savings on a further copy at the "+
			"shared point (t−1,0). Drop the extra holding points only in the subtracted term. Compute "+
			"both increments by width, reflect the strip and integrate the positive difference over "+
			"slopes from one to t. Bound the discarded tail by integrating the inverse square."),
})}
