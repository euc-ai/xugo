package residue

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/complex/cauchy_integral"
	"github.com/euc-ai/xugo/library/proofs/complex/path_integral"
	"github.com/euc-ai/xugo/library/registry"
)

var RectangleIndex = rectangleIndexThm{family.Add(registry.ProofEntry{
	Name: "RectangleIndex",
	Key:  "prop_c8a625599faf0a13",
	Reading: "The four oriented sides of a positively oriented nondegenerate " +
		"rectangle form a closed path of winding number one at every interior point.",
	Deps: []registry.EntryLike{
		WindingCircleInside,
		WindingIntegral,
		cauchy_integral.CauchyConvex,
		path_integral.SegmentPiecewiseSmooth,
		path_integral.CircleArcPiecewiseSmooth,
		path_integral.ComplexHasIntegralSplit,
	},
	Build: family.Card(Statement{
		Binders: "∀a b c d z:complex.",
		Hypotheses: []string{
			"im(a) = im(b)",
			"re(b) = re(c)",
			"im(c) = im(d)",
			"re(d) = re(a)",
			"re(a) < re(z)",
			"re(z) < re(c)",
			"im(a) < im(z)",
			"im(z) < im(c)",
		},
		Conclusion: "winding_index(segment_path(a, b), λt:real. b - a, &0, &1, z) + " +
			"winding_index(segment_path(b, c), λt:real. c - b, &0, &1, z) + " +
			"winding_index(segment_path(c, d), λt:real. d - c, &0, &1, z) + " +
			"winding_index(segment_path(d, a), λt:real. a - d, &0, &1, z) = " +
			"complex_of_real(&1)",
	},
		"P31 · §3.2 · Primes/Gaussian/Contour. Split radially at the interior point and apply "+
			"CauchyConvex in an open half-plane along each edge. Check reversal and concatenation. "+
			"The short arcs cover the circle once and the radial segments cancel in pairs."),
})}
