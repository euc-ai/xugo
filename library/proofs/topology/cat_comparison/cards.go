package cat_comparison

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/real/real_convex"
	"github.com/euc-ai/xugo/library/registry"
)

var CATComparison = cATComparisonThm{family.Add(registry.ProofEntry{
	Name: "CATComparison",
	Key:  "prop_69e339d89c28fa3e",
	Reading: "The squared midpoint inequality yields strong convexity at " +
		"all parameters, unique geodesics, convex distances and the four-point " +
		"difference estimate. These properties pass to the completion.",
	Deps: []registry.EntryLike{
		real_convex.ConvexChordSlopes,
	},
	Build: family.Card(Statement{
		Binders: "∀M:set(A). ∀d:(A → A → real).",
		Hypotheses: []string{
			"metric_space(M, d)",
			"∀x y:A. ∀t:real. x ∈ M ∧ y ∈ M ∧ &0 ≤ t ∧ t ≤ &1 ⇒ ∃z:A. metric_interpolant(M, d, x, y, t, z)",
			"∀x y z w:A. " +
				"    x ∈ M ∧ " +
				"    y ∈ M ∧ " +
				"    w ∈ M ∧ " +
				"    metric_interpolant(M, d, x, y, real_of_num(1) / real_of_num(2), z) ⇒ " +
				"    &4 * d(w, z) ^ 2 ≤ &2 * (d(w, x) ^ 2 + d(w, y) ^ 2) - d(x, y) ^ 2",
		},
		Conclusion: "cat_space(M, d) ∧ " +
			"(∀a b x y z w:A. ∀t:real. " +
			"    a ∈ M ∧ " +
			"    b ∈ M ∧ " +
			"    x ∈ M ∧ " +
			"    y ∈ M ∧ " +
			"    &0 ≤ t ∧ " +
			"    t ≤ &1 ∧ " +
			"    metric_interpolant(M, d, a, b, t, w) ∧ " +
			"    metric_interpolant(M, d, x, y, t, z) ⇒ " +
			"    d(w, z) ≤ (&1 - t) * d(a, x) + t * d(b, y)) ∧ " +
			"(∀a b x y:A. " +
			"    a ∈ M ∧ b ∈ M ∧ x ∈ M ∧ y ∈ M ⇒ " +
			"    |d(a, x) ^ 2 + d(b, y) ^ 2 - d(a, y) ^ 2 - d(b, x) ^ 2| ≤ &2 * d(a, b) * d(x, y))",
	},
		"P05 · §16 · Schanuel/CAT/Basic. Subdivide dyadically and take limits. First "+
			"bound the four-point difference by a sum of squares. Subdivide both segments, "+
			"telescope and optimize the ratio of subdivision counts. G30 and A41 supply "+
			"finite insertions, and G08 supplies a complete extension for reflection."),
})}

var FirstVariation = firstVariationThm{family.Add(registry.ProofEntry{
	Name: "FirstVariation",
	Key:  "prop_b6f39aabeb0941ec",
	Reading: "Comparison angles of two nonconstant geodesic rays converge to the " +
		"Alexandrov angle at their common origin. The right derivative of distance " +
		"to an exterior point along a unit geodesic is minus the cosine of this angle.",
	Deps: []registry.EntryLike{
		CATComparison,
	},
	Build: family.Card(Statement{
		Binders: "∀M:set(A). ∀d:(A → A → real). ∀u v:(real → A).",
		Hypotheses: []string{
			"cat_space(M, d)",
			"cat_ray(M, d, u)",
			"cat_ray(M, d, v)",
			"u(&0) = v(&0)",
		},
		Conclusion: "∃c:real. " +
			"    |c| ≤ &1 ∧ " +
			"    (∀e:real. " +
			"        &0 < e ⇒ " +
			"        ∃r:real. " +
			"            &0 < r ∧ " +
			"            r ≤ &1 ∧ " +
			"            (∀s t:real. " +
			"                &0 < s ∧ s ≤ r ∧ &0 < t ∧ t ≤ r ⇒ " +
			"                |(s ^ 2 + t ^ 2 - d(u(s), v(t)) ^ 2) / (&2 * s * t) - c| < e)) ∧ " +
			"    (∀b e:real. " +
			"        &0 < b ∧ b ≤ &1 ∧ &0 < e ⇒ " +
			"        ∃r:real. &0 < r ∧ (∀s:real. &0 < s ∧ s < r ⇒ |(d(u(s), v(b)) - b) / s + c| < e))",
	},
		"P06 · Lemma 16.4 · Schanuel/CAT/Rays. Squeeze the comparison cosines "+
			"by CAT comparison, then rewrite the distance difference quotient. "+
			"Handle the case when the exterior point is the origin separately."),
})}
