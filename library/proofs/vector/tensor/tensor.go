// Package tensor is the aggregator for the chapters on tensors placed
// at sites.
//
// A tensor here is a coefficient array with one finite-dimensional
// local space at each site, and the domain is about what a tensor costs
// where its indices stand: the order of restriction by local linear
// maps, the functions on tensors that respect it, and the geometry those
// functions give the sites.
//
// - site_tensor — the definitional substrate: tensors with labels at
// each site, the one-site linear maps and the restriction order they
// generate, tensor products and powers, direct sums, the unit,
// diagonals, scalars and basis tensors.
// - tensor_family — sums with unions of labels, juxtaposition and
// truncation of numbered legs.
// - simultaneous_restriction — integral site maps shared by a tensor
// family; truncation_restriction — comparisons of families through
// truncations of their legs.
// - index_placement — the indices of a tensor placed at sites: grouping
// the indices sent to one site into one local space.
// - asymptotic_spectrum — Strassen's spectral points: the functions on
// tensors that respect restriction, products and direct sums.
// - tensor_spectrum/ — the spectrum of a tensor format, in four chapters:
// tensor_restriction, the laws of restriction under products, direct sums
// and powers, with the labels and words they rest on; cut_rank, the ranks
// of a tensor across a cut of its sites and the order of the diagonals;
// spectral_comparison, the compact normalized spectrum and Strassen's
// comparison of large powers at its points; tensor_scalar_extension, the
// extension of a spectral point along a field embedding and its bound
// through the Zariski closure of the restrictions of a tensor.
// - spectral_prices — prices of tensors placed in a metric space: one
// spectral point on each finite set of sites, read at the scale of its
// diversity, the wire prices being the metric.
// - placed_networks — the price of a tensor whose indices are placed at
// sites: products, powers and renumbering at a fixed price, a wire
// adjoined between two sites, moving an index along a wire, the degree of
// the exterior algebra a wire is given, and the exterior split of an
// index into two terms, of which a term acting at one end of the wire, or
// through middle values, is a restriction of the tensor with one wire, or
// two, adjoined.
// - index_convexity — the price is convex as one index moves along a
// geodesic.
// - placement_convexity — the price is bounded by the mean of the endpoint
// prices as several indices move along geodesics, independently or under
// any joint law of the endpoints with the given marginals, and the distance
// between geodesics is convex; moving the legs of a tensor changes its price
// by at most their displacements weighted by the logs of their dimensions.
// - tensor_coordinates — a tensor's coefficient array as the coordinates
// of an element of a tensor product of free modules: cutting the sites in
// two, the arrays on the whole are the tensor product of the arrays on the
// parts, and a one-site map acts on the juxtaposition of two arrays
// through the array its site belongs to.
// - price_distance_crossing — the price distances of a spectral price
// system obey the wire crossing law of vector/wire_geometry, through the
// fermion channels of vector/price_crossing.
//
// - tensor_functional, plane_sector — tensor functionals of a valued
// field, and sectors of slopes with their widths and rear points.
// - cone_value/ — the cone value of a context of variables with sectors,
// in nine chapters: cone_context, the contexts; cone_value, the value;
// cone_restriction, cone_product, cone_reindex and cone_translation, its
// rules under restriction, products, triangular changes of variables,
// the sites and translation; cone_tap, one more tap of a context;
// cone_copies, N copies of a context; cone_tap_bound, the entropy bound
// for one more tap and the taps that cost nothing.
// - tensor_tap, numbered_words — taps of a tensor and the tap bound for a
// tensor, and the tensor of numbered words the entropy bound reads.
// - cone_probe, probe_lattice — probes on a finite abelian group, the
// cost and supply of a reading in a context, and the lattice of probes.
// - convolution_window — the convolution window of the double window:
// fresh inputs with their queries on several lines, the blocks of a
// multidegree, and the price of reading the convolution of two coded
// vectors across a gate.
//
// The cards toward the Riemann hypothesis stand on the adelic comparison
// of tensor_adelic, which samples local prices of tensor_local_price at
// the finite places of a number field. erh_comparison_defs holds the
// prime bands with their Frobenius density and the momentum of a profile.
package tensor

import (
	_ "github.com/euc-ai/xugo/library/proofs/vector/tensor/arithmetic_jet"
	_ "github.com/euc-ai/xugo/library/proofs/vector/tensor/asymptotic_spectrum"
	_ "github.com/euc-ai/xugo/library/proofs/vector/tensor/bose_pressure"
	_ "github.com/euc-ai/xugo/library/proofs/vector/tensor/chunk_boundary"
	_ "github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_probe"
	_ "github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_context"
	_ "github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_copies"
	_ "github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_product"
	_ "github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_reindex"
	_ "github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_restriction"
	_ "github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_tap"
	_ "github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_tap_bound"
	_ "github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_translation"
	_ "github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_value"
	_ "github.com/euc-ai/xugo/library/proofs/vector/tensor/convolution_window"
	_ "github.com/euc-ai/xugo/library/proofs/vector/tensor/diagonal_host"
	_ "github.com/euc-ai/xugo/library/proofs/vector/tensor/difference_comparison"
	_ "github.com/euc-ai/xugo/library/proofs/vector/tensor/erh_comparison_defs"
	_ "github.com/euc-ai/xugo/library/proofs/vector/tensor/finite_spectral_geometry"
	_ "github.com/euc-ai/xugo/library/proofs/vector/tensor/gauss_extension"
	_ "github.com/euc-ai/xugo/library/proofs/vector/tensor/index_convexity"
	_ "github.com/euc-ai/xugo/library/proofs/vector/tensor/index_placement"
	_ "github.com/euc-ai/xugo/library/proofs/vector/tensor/marked_system"
	_ "github.com/euc-ai/xugo/library/proofs/vector/tensor/modular_base"
	_ "github.com/euc-ai/xugo/library/proofs/vector/tensor/momentum_compact"
	_ "github.com/euc-ai/xugo/library/proofs/vector/tensor/momentum_profile"
	_ "github.com/euc-ai/xugo/library/proofs/vector/tensor/numbered_words"
	_ "github.com/euc-ai/xugo/library/proofs/vector/tensor/placed_networks"
	_ "github.com/euc-ai/xugo/library/proofs/vector/tensor/placement_convexity"
	_ "github.com/euc-ai/xugo/library/proofs/vector/tensor/plane_sector"
	_ "github.com/euc-ai/xugo/library/proofs/vector/tensor/power_query"
	_ "github.com/euc-ai/xugo/library/proofs/vector/tensor/price_average"
	_ "github.com/euc-ai/xugo/library/proofs/vector/tensor/price_distance_crossing"
	_ "github.com/euc-ai/xugo/library/proofs/vector/tensor/probe_lattice"
	_ "github.com/euc-ai/xugo/library/proofs/vector/tensor/probe_limit"
	_ "github.com/euc-ai/xugo/library/proofs/vector/tensor/simultaneous_restriction"
	_ "github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	_ "github.com/euc-ai/xugo/library/proofs/vector/tensor/spectral_extension"
	_ "github.com/euc-ai/xugo/library/proofs/vector/tensor/spectral_prices"
	_ "github.com/euc-ai/xugo/library/proofs/vector/tensor/strassen_preorder"
	_ "github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_adelic"
	_ "github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_arch_height"
	_ "github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_array"
	_ "github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_blocked_spectrum"
	_ "github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_coordinates"
	_ "github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_cube"
	_ "github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_diagonal"
	_ "github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_envelope"
	_ "github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_family"
	_ "github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_functional"
	_ "github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_height"
	_ "github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_local_price"
	_ "github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_mean_width"
	_ "github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_modular_plane"
	_ "github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_rational_modular"
	_ "github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_read"
	_ "github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_reveal"
	_ "github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_spectrum/cut_rank"
	_ "github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_spectrum/spectral_comparison"
	_ "github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_spectrum/tensor_restriction"
	_ "github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_spectrum/tensor_scalar_extension"
	_ "github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_tag"
	_ "github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_tap"
	_ "github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_window"
	_ "github.com/euc-ai/xugo/library/proofs/vector/tensor/term_circuit"
	_ "github.com/euc-ai/xugo/library/proofs/vector/tensor/truncation_restriction"
	_ "github.com/euc-ai/xugo/library/proofs/vector/tensor/two_slot_probe"
	_ "github.com/euc-ai/xugo/library/proofs/vector/tensor/window_penalty"
	_ "github.com/euc-ai/xugo/library/proofs/vector/tensor/window_product_formula"
	_ "github.com/euc-ai/xugo/library/proofs/vector/tensor/window_sensor"
	_ "github.com/euc-ai/xugo/library/proofs/vector/tensor/window_supply"
)
