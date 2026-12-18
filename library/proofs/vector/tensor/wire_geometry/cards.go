package wire_geometry

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/topology/cat_comparison"
	"github.com/euc-ai/xugo/library/proofs/topology/compact"
	"github.com/euc-ai/xugo/library/registry"
)

var ConstrainedKirszbraun = constrainedKirszbraunThm{family.Add(registry.ProofEntry{
	Name: "ConstrainedKirszbraun",
	Key:  "prop_e4327d44864df4e2",
	Reading: "A marked wire table dominated by a scaled planar distance extends " +
		"along any finite injection with the same bound and all marked entries preserved.",
	Deps: []registry.EntryLike{
		TightSector,
		cat_comparison.CATComparison,
		compact.CompactFip,
	},
	Build: family.Card(Statement{
		Binders: "∀W:(num → (num → num → real) → bool). " +
			"∀C:(num → (num → num → real) → (A → num) → bool). " +
			"∀n m:num. " +
			"∀d x:(num → num → real). " +
			"∀p:(A → num). " +
			"∀f:(num → num). " +
			"∀a:real.",
		Hypotheses: []string{
			"marked_wires(W, C)",
			"C(n, d, p)",
			"0 < n",
			"&0 ≤ a",
			"∀i:num. i < n ⇒ f(i) < m",
			"∀i j:num. i < n ∧ j < n ∧ f(i) = f(j) ⇒ i = j",
			"∀i:num. i < m ⇒ vec⟨2⟩(&0, x(i))",
			"∀i j:num. i < n ∧ j < n ⇒ d(i, j) ≤ a * dist⟨2⟩(x(f(i)), x(f(j)))",
		},
		Conclusion: "∃D:(num → num → real). " +
			"    C(m, D, λz:A. f(p(z))) ∧ " +
			"    (∀i j:num. i < n ∧ j < n ⇒ D(f(i), f(j)) = d(i, j)) ∧ " +
			"    (∀i j:num. i < m ∧ j < m ⇒ D(i, j) ≤ a * dist⟨2⟩(x(i), x(j)))",
	},
		"For a single new point intersect the closed constraints inside the bounded distance box. At a "+
			"closest feasible point move towards the tight constraints by a marked segment insertion. The "+
			"squared comparison in TightSector and the Euclidean squared-distance identity rule out positive "+
			"separation. Induct on the number of missing points and pull back by the final enumeration."),
})}
