package finite_spectral_geometry

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/sets/representative_host"
	"github.com/euc-ai/xugo/library/proofs/topology/cat_comparison"
	"github.com/euc-ai/xugo/library/proofs/topology/compact"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/placement_convexity"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/price_distance_crossing"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_spectrum/spectral_comparison"
	"github.com/euc-ai/xugo/library/proofs/vector/wire_geometry"
	"github.com/euc-ai/xugo/library/registry"
)

var FiniteMidpointExtension = finiteMidpointExtensionThm{family.Add(registry.ProofEntry{
	Name: "FiniteMidpointExtension",
	Key:  "prop_f167df68706c75a5",
	Reading: "A finite ordered list of midpoint requests can be realized in one spectral " +
		"extension preserving the original prices and satisfying squared midpoint comparison.",
	Deps: []registry.EntryLike{
		spectral_comparison.SpectralComparison,
		placement_convexity.JointMotion,
		SoftDirectSum,
		price_distance_crossing.PriceDistanceCrossing,
		wire_geometry.TightSector,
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
			"∃D:field_on(A). R = field_ring(D)",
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
		"Identify zero-distance sites by ZeroDistanceQuotient. Use spectral separation "+
			"and elimination of new sites from restrictions to insert successive midpoints. "+
			"Check squared comparison by TightSector and use CATComparison and JointMotion "+
			"for the geometric and convexity estimates on dyadic segments. Modular "+
			"comparisons require the separate elimination argument in ModularMidpoints."),
})}
