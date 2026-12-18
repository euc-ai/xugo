package cat_comparison

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/registry"
)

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
		"Squeeze the comparison cosines by CAT comparison, then rewrite the distance "+
			"difference quotient. Handle the case when the exterior point is the origin separately."),
})}
