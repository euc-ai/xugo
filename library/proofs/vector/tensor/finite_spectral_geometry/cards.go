package finite_spectral_geometry

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/sets/representative_host"
	"github.com/euc-ai/xugo/library/proofs/topology/cat_comparison"
	"github.com/euc-ai/xugo/library/proofs/topology/compact"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/asymptotic_spectrum"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/index_placement"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/spectral_prices"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_spectrum_geometry"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/wire_geometry"
	"github.com/euc-ai/xugo/library/registry"
)

var SoftDirectSum = softDirectSumThm{family.Add(registry.ProofEntry{
	Name: "SoftDirectSum",
	Key:  "prop_7e43c5e39a074657",
	Reading: "For log price J on a nonempty subset B of sites with bit width w>0, a direct sum " +
		"has price w log(exp(J(X)/w)+exp(J(Y)/w)). At zero width all nonzero B tensors have price zero.",
	Deps: []registry.EntryLike{
		tensor_spectrum_geometry.SpectralComparison,
		asymptotic_spectrum.AsymptoticSpectrumDef,
		asymptotic_spectrum.SpectralDiagonalPower,
		asymptotic_spectrum.SpectralProduct,
		asymptotic_spectrum.SpectralSum,
		asymptotic_spectrum.SpectralMonotone,
		site_tensor.SiteDirectSumDef,
		site_tensor.RestrictionByLabelMap,
	},
	Build: family.Card(Statement{
		Binders: "∀R:ring_ops(A). " +
			"∀J:set(B). " +
			"∀F:(site_tensor(A, B) → real). " +
			"∀B:set(B). " +
			"∀T U:site_tensor(A, B). " +
			"∀w:real.",
		Hypotheses: []string{
			"∃δ:field_ops(A). field_on(δ) ∧ R = field_ring(δ)",
			"finite(J)",
			"2 ≤ card(J)",
			"asymptotic_spectrum(R, J, F)",
			"B ⊆ J",
			"B ≠ ∅",
			"site_tensor_on(R, B, T)",
			"site_tensor_on(R, B, U)",
			"site_nonzero(R, T)",
			"site_nonzero(R, U)",
			"w = log(F(site_diagonal(R, B, number_labels(2)))) / log(real_of_num(2))",
		},
		Conclusion: "(&0 < w ⇒ " +
			"    log(F(site_direct_sum(R, B, T, U))) = w * log(exp(log(F(T)) / w) + exp(log(F(U)) / w))) ∧ " +
			"(w = &0 ⇒ F(T) = &1 ∧ F(U) = &1)",
	},
		"G12 · §16 · TensorRate/DirectSum. Group equal multiplicities in the nth power "+
			"and evaluate the diagonal factors. The largest block gives a lower bound. Pad "+
			"by zero for the ordinary sum upper bound and take nth roots. At zero width "+
			"compare with the unit and a full diagonal. The argument allows zero distances."),
})}

var ZeroDistanceQuotient = zeroDistanceQuotientThm{family.Add(registry.ProofEntry{
	Name: "ZeroDistanceQuotient",
	Key:  "prop_2a4dc6724f75dacb",
	Reading: "Identifying sites at zero wire distance and rescaling by a " +
		"positive factor produces a metric spectral configuration. Placement " +
		"prices in natural units equal log F divided by that factor.",
	Deps: []registry.EntryLike{
		SoftDirectSum,
		representative_host.RepresentativeHost,
		index_placement.SiteGroupDef,
		index_placement.GroupRestriction,
		index_placement.GroupProduct,
		index_placement.GroupDiagonal,
		site_tensor.RestrictionByLabelMap,
		asymptotic_spectrum.SpectralProduct,
		asymptotic_spectrum.SpectralMonotone,
		spectral_prices.SpectralPricesDef,
		spectral_prices.PriceDistanceDef,
	},
	Build: family.Card(Statement{
		Binders: "∀R:ring_ops(A). ∀J:set(B). ∀F:(site_tensor(A, B) → real). ∀a:real.",
		Hypotheses: []string{
			"∃F:field_ops(A). field_on(F) ∧ R = field_ring(F)",
			"finite(J)",
			"2 ≤ card(J)",
			"asymptotic_spectrum(R, J, F)",
			"&0 < a",
		},
		Conclusion: "∃Y:set(num → real). ∃K:(site_tensor(A, num → real) → real). ∃j:(B → num → real). " +
			"    spectral_prices(R, Y, K) ∧ " +
			"    Y = image(j, J) ∧ " +
			"    (∀x y:B. " +
			"        x ∈ J ∧ y ∈ J ⇒ " +
			"        price_distance(R, K, j(x), j(y)) = " +
			"        log(F(site_diagonal(R, {x, y}, number_labels(2)))) / (a * log(real_of_num(2)))) ∧ " +
			"    (∀I:set(num). ∀T:site_tensor(A, num). ∀x:(num → B). " +
			"        site_tensor_on(R, I, T) ∧ site_nonzero(R, T) ∧ (∀i:num. i ∈ I ⇒ x(i) ∈ J) ⇒ " +
			"        K(site_group(R, T, λi:num. j(x(i)))) * log(real_of_num(2)) = " +
			"        log(F(site_group(R, T, x))) / a)",
	},
		"G29 · Equation 16.2 · Reflection/Mirror/FitTheorem. Concatenate binary wires "+
			"for the triangle inequality. Transport a leg in both directions by a wire of "+
			"its dimension to prove invariance at zero distance. Choose representatives "+
			"by P20, enumerate and group the legs, then pull tensors back by adjoining "+
			"unit legs. Normalize by G12 and convert between bits and natural units."),
})}

var FiniteMidpointExtension = finiteMidpointExtensionThm{family.Add(registry.ProofEntry{
	Name: "FiniteMidpointExtension",
	Key:  "prop_f167df68706c75a5",
	Reading: "A finite ordered list of midpoint requests can be realized in one spectral " +
		"extension preserving the original prices and satisfying squared midpoint comparison.",
	Deps: []registry.EntryLike{
		tensor_spectrum_geometry.SpectralComparison,
		tensor_spectrum_geometry.JointMotion,
		SoftDirectSum,
		wire_geometry.WireMetricLaws,
		ZeroDistanceQuotient,
		cat_comparison.CATComparison,
		representative_host.RepresentativeHost,
		compact.CompactFip,
	},
	Build: family.Card(Statement{
		Binders: "∀R:ring_ops(A). " +
			"∀M:set(num → real). " +
			"∀H:(site_tensor(A, num → real) → real). " +
			"∀n:num. " +
			"∀a b:(num → num). " +
			"∀x:(num → num → real). " +
			"∀k:num.",
		Hypotheses: []string{
			"∃F:field_ops(A). field_on(F) ∧ R = field_ring(F)",
			"spectral_prices(R, M, H)",
			"∃δ η:(num → real). δ ∈ M ∧ η ∈ M ∧ δ ≠ η",
			"finite(M)",
			"∀i:num. i < k ⇒ x(i) ∈ M",
			"∀i:num. i < n ⇒ a(i) < k + i ∧ b(i) < k + i",
		},
		Conclusion: "∃Y:set(num → real). " +
			"∃K:(site_tensor(A, num → real) → real). " +
			"∃j:((num → real) → num → real). " +
			"    spectral_prices(R, Y, K) ∧ " +
			"    (∀u:(num → real). u ∈ M ⇒ j(u) ∈ Y) ∧ " +
			"    (∀I:set(num). ∀T:site_tensor(A, num). ∀u:(num → num → real). " +
			"        site_tensor_on(R, I, T) ∧ site_nonzero(R, T) ∧ (∀i:num. i ∈ I ⇒ u(i) ∈ M) ⇒ " +
			"        K(site_group(R, T, λi:num. j(u(i)))) = H(site_group(R, T, u))) ∧ " +
			"    finite(Y) ∧ " +
			"    (∃z:(num → num → real). " +
			"        (∀i:num. i < k ⇒ z(i) = j(x(i))) ∧ " +
			"        (∀i:num. " +
			"            i < n ⇒ " +
			"            metric_interpolant(Y, " +
			"                price_distance(R, K), " +
			"                z(a(i)), " +
			"                z(b(i)), " +
			"                real_of_num(1) / real_of_num(2), " +
			"                z(k + i)) ∧ " +
			"            (∀w:(num → real). " +
			"                w ∈ Y ⇒ " +
			"                &4 * price_distance(R, K, w, z(k + i)) ^ 2 ≤ " +
			"                &2 * " +
			"                (price_distance(R, K, w, z(a(i))) ^ 2 + price_distance(R, K, w, z(b(i))) ^ 2) - " +
			"                price_distance(R, K, z(a(i)), z(b(i))) ^ 2)))",
	},
		"G30 · §4 · Schanuel/Cube/Geodesic. Identify zero-distance sites by G29. Use spectral "+
			"separation and elimination of new sites from restrictions to insert successive midpoints. "+
			"Check squared comparison by G16 and use P05 and G05 for the geometric and convexity estimates "+
			"on dyadic segments. Modular comparisons require the separate elimination argument in A41."),
})}
