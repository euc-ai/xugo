package cohomology_long_exact

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/registry"
)

// CoconnectingTowerNaturality — a map of towers of short exact sequences of
// cochain complexes commutes with the connecting maps down the tower: the
// image in F' of the tower of a class equals the tower' of its image in
// Z'(n + 1).
var CoconnectingTowerNaturality = coconnectingTowerNaturalityThm{family.Add(registry.ProofEntry{
	Name: "CoconnectingTowerNaturality",
	Key:  "prop_915e9ed1b3361fb8",
	Deps: []registry.EntryLike{
		CoconnectingTowerDef,
		CoconnectingNaturality,
	},
	Build: family.Card(Statement{
		Binders: "∀R:ring_ops(A). " +
			"∀F:complex_ops(A, E). " +
			"∀Z G:(num → complex_ops(A, B)). " +
			"∀i p:(num → num → B → B). " +
			"∀ι:(num → E → B). " +
			"∀F':complex_ops(A, C). " +
			"∀Z' G':(num → complex_ops(A, D)). " +
			"∀i' p':(num → num → D → D). " +
			"∀ι':(num → C → D). " +
			"∀α:(num → E → C). " +
			"∀β γ:(num → num → B → D). " +
			"∀n:num. " +
			"∀s:set(B).",
		Hypotheses: []string{
			"∀k:num. 0 < k ⇒ short_exact_cochain_complexes(R, Z(k), G(k), Z(k + 1), i(k), p(k))",
			"short_exact_cochain_complexes(R, F, G(0), Z(1), ι, p(0))",
			"∀k:num. 0 < k ⇒ short_exact_cochain_complexes(R, Z'(k), G'(k), Z'(k + 1), i'(k), p'(k))",
			"short_exact_cochain_complexes(R, F', G'(0), Z'(1), ι', p'(0))",
			"cochain_map(R, F, F', α)",
			"∀k:num. 0 < k ⇒ cochain_map(R, Z(k), Z'(k), β(k))",
			"∀k:num. cochain_map(R, G(k), G'(k), γ(k))",
			"∀k m:num. ∀x:B. 0 < k ∧ x ∈ Z(k).terms(m) ⇒ γ(k)(m)(i(k)(m)(x)) = i'(k)(m)(β(k)(m)(x))",
			"∀k m:num. ∀y:B. y ∈ G(k).terms(m) ⇒ β(k + 1)(m)(p(k)(m)(y)) = p'(k)(m)(γ(k)(m)(y))",
			"∀m:num. ∀x:E. x ∈ F.terms(m) ⇒ γ(0)(m)(ι(m)(x)) = ι'(m)(α(m)(x))",
			"s ∈ cohomology(Z(n + 1), 0)",
		},
		Conclusion: "cohomology_map(F', α, n + 1, coconnecting_tower(F, Z, G, i, p, ι, n, 0, s)) = " +
			"coconnecting_tower(F', Z', G', i', p', ι', n, 0, cohomology_map(Z'(n + 1), β(n + 1), 0, s))",
	}, "CoconnectingNaturality once per row the tower crosses. The induction is on n with the "+
		"degree r of the class general, s ∈ cohomology(Z(n + 1), r) giving cohomology_map(F', α, r "+
		"+ n + 1, coconnecting_tower(F, Z, G, i, p, ι, n, r, s)) = coconnecting_tower(F', Z', G', "+
		"i', p', ι', n, r, cohomology_map(Z'(n + 1), β(n + 1), r, s)), since CoconnectingTowerDef "+
		"unfolds the tower at n + 1 and r to the tower at n and r + 1 after the connecting map of "+
		"row n + 1: at n = 0 it is the foot's square (α, γ(0), β(1)), at n + 1 row n + 1's square "+
		"(β(n + 1), γ(n + 1), β(n + 2)) and then the hypothesis. The card is its instance at r = 0."),
	Reading: "No middle is asked to be acyclic: naturality holds for the composite of connecting " +
		"maps whatever their kernels. The squares are asked on terms only, as CoconnectingNaturality " +
		"asks them, and β(0) and Z(0) are never read, so the inclusion squares and β are asked from " +
		"row 1 on while the projection squares run from the foot, where p(0) is shared.",
})}
