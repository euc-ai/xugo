package spectral_extension

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/measure/measure_integral"
	"github.com/euc-ai/xugo/library/proofs/measure/nonneg_integral"
	"github.com/euc-ai/xugo/library/proofs/measure/radon_representation"
	"github.com/euc-ai/xugo/library/proofs/real/real_convex"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/sets/representative_host"
	"github.com/euc-ai/xugo/library/proofs/topology/cat_comparison"
	"github.com/euc-ai/xugo/library/proofs/topology/compact"
	"github.com/euc-ai/xugo/library/proofs/topology/metric_space"
	"github.com/euc-ai/xugo/library/proofs/topology/metric_ultralimit"
	"github.com/euc-ai/xugo/library/proofs/topology/product_topology"
	"github.com/euc-ai/xugo/library/proofs/topology/ultrafilter"
	"github.com/euc-ai/xugo/library/proofs/vector/convex_topology"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/finite_spectral_geometry"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/placed_networks"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/placement_convexity"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/price_distance_crossing"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_mean_width"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_spectrum/spectral_comparison"
	"github.com/euc-ai/xugo/library/proofs/vector/wire_geometry"
	"github.com/euc-ai/xugo/library/registry"
)

var StandardSpectrum = standardSpectrumThm{family.Add(registry.ProofEntry{
	Name: "StandardSpectrum",
	Key:  "prop_50c62c3ef49ed5e3",
	Reading: "Over a finite field on fixed finite sites a countable family " +
		"of tensors separates the compact spectrum, whose topology is metrizable.",
	Deps: []registry.EntryLike{
		spectral_comparison.SpectralComparison,
		product_topology.Tychonoff,
		metric_space.CountableProductMetric,
		metric_space.CountableProductMetricTopology,
		product_topology.IndexedProductSeparable,
		metric_space.MetricSeparableIffSecondCountable,
		indexed_functions.IndexedFunctionsDef,
		site_tensor.LabelNumbering,
		site_tensor.OnOffChoiceZero,
	},
	Build: family.Card(Statement{
		Binders: "∀R:ring_ops(A). ∀J:set(B).",
		Hypotheses: []string{
			"∃F:field_ops(A). field_on(F) ∧ R = field_ring(F)",
			"finite(J)",
			"2 ≤ card(J)",
			"finite(R.carrier)",
		},
		Conclusion: "metrizable_space(spectrum_topology(R, J)) ∧ " +
			"(∃c:(num → site_tensor(A, B)). " +
			"    (∀i:num. site_tensor_on(R, J, c(i))) ∧ " +
			"    (∀f g:(site_tensor(A, B) → real). " +
			"        f ∈ compact_spectrum(R, J) ∧ g ∈ compact_spectrum(R, J) ∧ (∀i:num. f(c(i)) = g(c(i))) ⇒ " +
			"        f = g))",
	},
		"Renumber each leg in standard coordinates. Restrictions in both directions preserve price "+
			"and the resulting finite coefficient tables are countable. Their values separate spectral "+
			"restrictions and the zero convention determines the remaining coordinates. A continuous "+
			"injection from a compact space into a Hausdorff countable product is an embedding."),
})}

var SimultaneousBounds = simultaneousBoundsThm{family.Add(registry.ProofEntry{
	Name: "SimultaneousBounds",
	Key:  "prop_79a17cb4c44871c1",
	Reading: "On finitely many sites over a finite field, compatible upper " +
		"and lower log-price bounds with a strictly positive finite controlling " +
		"sum admit a simultaneous fit by a finite nonnegative measure.",
	Deps: []registry.EntryLike{
		spectral_comparison.SpectralComparison,
		StandardSpectrum,
		radon_representation.RadonRepresentation,
		compact.CompactFip,
		product_topology.Tychonoff,
		convex_topology.NearestPointExists,
		convex_topology.NearestPointVariational,
	},
	Build: family.Card(Statement{
		Binders: "∀R:ring_ops(A). ∀J:set(B). ∀U V:set(I). ∀X:(I → site_tensor(A, B)). ∀b:(I → real).",
		Hypotheses: []string{
			"∃F:field_ops(A). field_on(F) ∧ R = field_ring(F)",
			"finite(J)",
			"2 ≤ card(J)",
			"finite(R.carrier)",
			"finite(U)",
			"finite(V)",
			"U ∩ V = ∅",
			"∀i:I. i ∈ U ∪ V ⇒ site_tensor_on(R, J, X(i)) ∧ site_nonzero(R, X(i))",
			"∀F:(site_tensor(A, B) → real). F ∈ compact_spectrum(R, J) ⇒ &0 < Σ_{i∈U} log(F(X(i)))",
			"∀n:(I → num). " +
				"    (∀F:(site_tensor(A, B) → real). " +
				"        F ∈ compact_spectrum(R, J) ⇒ " +
				"        Σ_{i∈V} &n(i) * log(F(X(i))) ≤ Σ_{i∈U} &n(i) * log(F(X(i)))) ⇒ " +
				"    Σ_{i∈V} &n(i) * b(i) ≤ Σ_{i∈U} &n(i) * b(i)",
		},
		Conclusion: "∃m:(set(site_tensor(A, B) → real) → extended_nonneg_real). " +
			"    measure_on(compact_spectrum(R, J), borel_sets(spectrum_topology(R, J)), m) ∧ " +
			"    m(compact_spectrum(R, J)) ≠ extended_infinity ∧ " +
			"    (∀i:I. " +
			"        i ∈ U ⇒ " +
			"        measure_integral(compact_spectrum(R, J), " +
			"            borel_sets(spectrum_topology(R, J)), " +
			"            m, " +
			"            λF:(site_tensor(A, B) → real). log(F(X(i)))) ≤ " +
			"        b(i)) ∧ " +
			"    (∀i:I. " +
			"        i ∈ V ⇒ " +
			"        b(i) ≤ " +
			"        measure_integral(compact_spectrum(R, J), " +
			"            borel_sets(spectrum_topology(R, J)), " +
			"            m, " +
			"            λF:(site_tensor(A, B) → real). log(F(X(i)))))",
	},
		"The positive minimum of the controlling sum bounds total mass. Regard integration as a "+
			"positive functional on continuous functions and use product compactness and "+
			"RadonRepresentation. The mass bound also closes the finite-coordinate image plus the positive "+
			"orthant. Separate, add a small multiple of the controlling sum, rationalize and clear "+
			"denominators. SpectralComparison then contradicts compatibility with power restrictions."),
})}

var ProportionalPoint = proportionalPointThm{family.Add(registry.ProofEntry{
	Name: "ProportionalPoint",
	Key:  "prop_72b9bcdc3246355c",
	Reading: "An exact spectral fit on a positive-width subset is almost everywhere " +
		"proportional on all its nonzero tensors. The width ratio λ integrates to one. For " +
		"one nonnegative cost of integral at most M, a point satisfies λ>0 and cost at most λM.",
	Deps: []registry.EntryLike{
		SimultaneousBounds,
		finite_spectral_geometry.SoftDirectSum,
		StandardSpectrum,
		real_convex.Jensen,
		nonneg_integral.IntegralZeroIffAE,
		measure_integral.IntegralMono,
	},
	Build: family.Card(Statement{
		Binders: "∀R:ring_ops(A). " +
			"∀J B:set(B). " +
			"∀m:(set(site_tensor(A, B) → real) → extended_nonneg_real). " +
			"∀h:(site_tensor(A, B) → real). " +
			"∀Y l:((site_tensor(A, B) → real) → real). " +
			"∀w M:real.",
		Hypotheses: []string{
			"∃F:field_ops(A). field_on(F) ∧ R = field_ring(F)",
			"finite(J)",
			"2 ≤ card(J)",
			"finite(R.carrier)",
			"B ⊆ J",
			"2 ≤ card(B)",
			"measure_on(compact_spectrum(R, J), borel_sets(spectrum_topology(R, J)), m)",
			"m(compact_spectrum(R, J)) ≠ extended_infinity",
			"&0 < w",
			"h(site_diagonal(R, B, number_labels(2))) = w * log(real_of_num(2))",
			"∀T:site_tensor(A, B). " +
				"    site_tensor_on(R, B, T) ∧ site_nonzero(R, T) ⇒ " +
				"    measure_integral(compact_spectrum(R, J), " +
				"        borel_sets(spectrum_topology(R, J)), " +
				"        m, " +
				"        λF:(site_tensor(A, B) → real). log(F(T))) = " +
				"    h(T)",
			"∀T U:site_tensor(A, B). " +
				"    site_tensor_on(R, B, T) ∧ " +
				"    site_nonzero(R, T) ∧ " +
				"    site_tensor_on(R, B, U) ∧ " +
				"    site_nonzero(R, U) ⇒ " +
				"    h(site_direct_sum(R, B, T, U)) = w * log(exp(h(T) / w) + exp(h(U) / w))",
			"∀F:(site_tensor(A, B) → real). " +
				"    F ∈ compact_spectrum(R, J) ⇒ " +
				"    &0 ≤ Y(F) ∧ l(F) = log(F(site_diagonal(R, B, number_labels(2)))) / log(real_of_num(2)) / w",
			"real_integrable(compact_spectrum(R, J), borel_sets(spectrum_topology(R, J)), m, Y)",
			"measure_integral(compact_spectrum(R, J), borel_sets(spectrum_topology(R, J)), m, Y) ≤ M",
		},
		Conclusion: "measure_integral(compact_spectrum(R, J), " +
			"    borel_sets(spectrum_topology(R, J)), " +
			"    m, " +
			"    l) = " +
			"&1 ∧ " +
			"(∃N:set(site_tensor(A, B) → real). " +
			"    N ∈ borel_sets(spectrum_topology(R, J)) ∧ " +
			"    m(N) = extended_of_real(&0) ∧ " +
			"    (∀F:(site_tensor(A, B) → real). ∀T:site_tensor(A, B). " +
			"        F ∈ compact_spectrum(R, J) ∖ N ∧ site_tensor_on(R, B, T) ∧ site_nonzero(R, T) ⇒ " +
			"        log(F(T)) = l(F) * h(T)) ∧ " +
			"    (∃F:(site_tensor(A, B) → real). " +
			"        F ∈ compact_spectrum(R, J) ∖ N ∧ &0 < l(F) ∧ Y(F) ≤ l(F) * M))",
	},
		"Normalize with the binary diagonal and weight by λ. Apply SoftDirectSum to X and its "+
			"direct sum with the unit. The tangent gap of a strictly convex function has integral zero, "+
			"hence vanishes at almost every point of positive weight. Handle zero width by the rank "+
			"bound. Intersect the countable full-measure sets before selecting a point by integration."),
})}

var FamilySpectralLimit = familySpectralLimitThm{family.Add(registry.ProofEntry{
	Name: "FamilySpectralLimit",
	Key:  "prop_8ee49e898b6b9505",
	Reading: "A countable family of pointed complete CAT(0) spectral spaces " +
		"over one field admits a complete geodesic spectral ultralimit at arbitrary " +
		"positive scales, preserving finite tensor prices on bounded sections.",
	Deps: []registry.EntryLike{
		metric_ultralimit.PointedUltralimit,
		cat_comparison.CATComparison,
		representative_host.RepresentativeHost,
		placement_convexity.JointMotion,
		tensor_mean_width.FlatLaw,
		finite_spectral_geometry.SoftDirectSum,
		ultrafilter.FilterExtension,
		placed_networks.PlacedIndexMove,
	},
	Build: family.Card(Statement{
		Binders: "∀R:ring_ops(A). " +
			"∀U:set(set(num)). " +
			"∀M:(num → set(num → real)). " +
			"∀d:(num → (num → real) → (num → real) → real). " +
			"∀o:(num → num → real). " +
			"∀a:(num → real). " +
			"∀H:(num → site_tensor(A, num → real) → real).",
		Hypotheses: []string{
			"∃F:field_ops(A). field_on(F) ∧ R = field_ring(F)",
			"ultra_on(U)",
			"∀N:num. {i:num | N ≤ i} ∈ U",
			"∀i:num. cat_space(M(i), d(i)) ∧ o(i) ∈ M(i) ∧ &0 < a(i)",
			"∀i:num. " +
				"    spectral_prices(R, M(i), H(i)) ∧ " +
				"    d(i) = price_distance(R, H(i)) ∧ " +
				"    metric_complete(M(i), d(i)) ∧ " +
				"    (∃x y:(num → real). x ∈ M(i) ∧ y ∈ M(i) ∧ x ≠ y)",
		},
		Conclusion: "∃X:set(num → real). " +
			"∃D:((num → real) → (num → real) → real). " +
			"∃r:((num → num → real) → num → real). " +
			"    pointed_limit(U, M, d, o, a, X, D, r) ∧ " +
			"    (∃K:(site_tensor(A, num → real) → real). " +
			"        spectral_prices(R, X, K) ∧ " +
			"        D = price_distance(R, K) ∧ " +
			"        (∀I:set(num). ∀T:site_tensor(A, num). ∀x:(num → num → num → real). " +
			"            site_tensor_on(R, I, T) ∧ " +
			"            site_nonzero(R, T) ∧ " +
			"            (∀j:num. j ∈ I ⇒ bounded_section(M, d, o, a, x(j))) ⇒ " +
			"            ultra_limit(U, " +
			"                real_topology, " +
			"                λi:num. a(i) * H(i, site_group(R, T, λj:num. x(j, i))), " +
			"                K(site_group(R, T, λj:num. r(x(j)))))))",
	},
		"Rescale distances, widths and log prices together along one free ultrafilter. Rank and "+
			"diameter bound the limits. Motion bounds make them independent of representatives. "+
			"Group coincident legs and transfer products, restrictions and direct sums. At vanishing "+
			"width use the maximum with an error of width times log 2. PointedUltralimit gives "+
			"completeness and geodesics. Extend dense embeddings and their prices by continuity."),
})}

var SpectralExtension = spectralExtensionThm{family.Add(registry.ProofEntry{
	Name: "SpectralExtension",
	Key:  "prop_308e4b6d5bbda8c9",
	Reading: "A metric spectral configuration embeds in a complete geodesic " +
		"CAT(0) spectral space on the fixed host, preserving all finite tensor prices.",
	Deps: []registry.EntryLike{
		spectral_comparison.SpectralComparison,
		placement_convexity.JointMotion,
		metric_ultralimit.PointedUltralimit,
		cat_comparison.CATComparison,
		finite_spectral_geometry.SoftDirectSum,
		price_distance_crossing.PriceDistanceCrossing,
		wire_geometry.TightSector,
		representative_host.RepresentativeHost,
		FamilySpectralLimit,
		finite_spectral_geometry.FiniteMidpointExtension,
		product_topology.Tychonoff,
	},
	Build: family.Card(Statement{
		Binders: "∀R:ring_ops(A). ∀M:set(num → real). ∀H:(site_tensor(A, num → real) → real).",
		Hypotheses: []string{
			"∃F:field_ops(A). field_on(F) ∧ R = field_ring(F)",
			"spectral_prices(R, M, H)",
			"∃a b:(num → real). a ∈ M ∧ b ∈ M ∧ a ≠ b",
		},
		Conclusion: "∃Y:set(num → real). " +
			"∃K:(site_tensor(A, num → real) → real). " +
			"∃j:((num → real) → num → real). " +
			"    spectral_prices(R, Y, K) ∧ " +
			"    (∀x:(num → real). x ∈ M ⇒ j(x) ∈ Y) ∧ " +
			"    (∀I:set(num). ∀T:site_tensor(A, num). ∀x:(num → num → real). " +
			"        site_tensor_on(R, I, T) ∧ site_nonzero(R, T) ∧ (∀i:num. i ∈ I ⇒ x(i) ∈ M) ⇒ " +
			"        K(site_group(R, T, λi:num. j(x(i)))) = H(site_group(R, T, x))) ∧ " +
			"    cat_space(Y, price_distance(R, K)) ∧ " +
			"    metric_complete(Y, price_distance(R, K))",
	},
		"Realize finite batches of midpoints by FiniteMidpointExtension. Compactness "+
			"makes the choices compatible and CATComparison supplies the completion. For "+
			"rescaled limits extend each finite configuration separately and use "+
			"FamilySpectralLimit with basepoints. Tangent cones are the fixed-space case."),
})}
