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
// generate, the tensor product, the direct sum, the unit and the
// diagonals.
// - index_placement — the indices of a tensor placed at sites: grouping
// the indices sent to one site into one local space.
// - asymptotic_spectrum — Strassen's spectral points: the functions on
// tensors that respect restriction, products and direct sums.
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
// between geodesics is convex.
// - tensor_coordinates — a tensor's coefficient array as the coordinates
// of an element of a tensor product of free modules: cutting the sites in
// two, the arrays on the whole are the tensor product of the arrays on the
// parts, and a one-site map acts on the juxtaposition of two arrays
// through the array its site belongs to.
package tensor

import (
	_ "github.com/euc-ai/xugo/library/proofs/vector/tensor/asymptotic_spectrum"
	_ "github.com/euc-ai/xugo/library/proofs/vector/tensor/index_convexity"
	_ "github.com/euc-ai/xugo/library/proofs/vector/tensor/index_placement"
	_ "github.com/euc-ai/xugo/library/proofs/vector/tensor/placed_networks"
	_ "github.com/euc-ai/xugo/library/proofs/vector/tensor/placement_convexity"
	_ "github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	_ "github.com/euc-ai/xugo/library/proofs/vector/tensor/spectral_prices"
	_ "github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_coordinates"
)
