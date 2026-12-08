// definitions.go — the affine branch presentation: polynomial data over
// the constants presenting the closed points of a chart on two branches.

package curve_point_formula

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/registry"
)

// AffineBranchPresentationDef — `affine_branch_presentation(L, k, t, A₀,
// A₁, A₀₁, E, slot, i, S, D, M, N, H, G, c, d)`: polynomial data over k in
// the slots S presenting the closed points of the chart A₀ on two branches
// f, the zero branch ρ(0) = 0 and the unit branch ρ(0)ρ(i) = 1. On each
// branch a tuple of constants solves the finite system D(f) only on its
// branch, and then its point, the pair of ideals that H on M and G(f) on
// N(f) span at it, is a closed point in A₀ holding t − c and t⁻¹ − d(f) at
// it; and a closed point in A₀ whose residues at t and at E fill slot 0 and
// the slots of E is the point of every such tuple on its branch, which
// solves D(f).
var AffineBranchPresentationDef = affineBranchPresentationDefThm{family.Define(registry.DefEntry{
	Name:  "AffineBranchPresentationDef",
	Key:   "prop_6cb2e11d844ce529",
	Const: "affine_branch_presentation",
	Type: "field_ops(A) → " +
		"set(A) → " +
		"A → " +
		"set(A) → " +
		"set(A) → " +
		"set(A) → " +
		"set(A) → " +
		"(A → num) → " +
		"num → " +
		"set(num) → " +
		"(bool → set((num → num) → A)) → " +
		"set(A) → " +
		"(bool → set(A)) → " +
		"(A → (num → num) → A) → " +
		"(bool → A → (num → num) → A) → " +
		"((num → num) → A) → " +
		"(bool → (num → num) → A) → " +
		"bool",
	Abbrev: Abbrev{
		{Name: "scalars", Text: "restrict_ring(field_ring(L), k)"},
		{Name: "secondChart", Text: "restrict_ring(field_ring(L), A₁)"},
		{Name: "value", Text: "λρ:(num → A). λp:((num → num) → A). polynomial_value(«scalars», p, ρ)"},
		{Name: "solves", Text: "λf:bool. λρ:(num → A). ∀p:((num → num) → A). " +
			"    p ∈ D(f) ⇒ polynomial_value(«scalars», p, ρ) = L.zero"},
		{Name: "branch", Text: "λf:bool. λρ:(num → A). COND(f, L.mul(ρ(0), ρ(i)) = L.one, ρ(0) = L.zero)"},
		{Name: "point", Text: "λf:bool. λρ:(num → A). " +
			"    (ideal_span(«chart», image(λz:A. polynomial_value(«chart», H(z), ρ), M)), " +
			"        ideal_span(«secondChart», " +
			"            image(λz:A. polynomial_value(«secondChart», G(f, z), ρ), N(f))))"},
		{Name: "affinePoint", Text: "λP:prod(set(A), set(A)). «scPoint»(P) ∧ fst(P) ≠ A₀"},
		{Name: "residues", Text: "λP:prod(set(A), set(A)). λρ:(num → A). " +
			"    regular_point_evaluation(field_ring(L), k, A₀, A₁, P, t) = ρ(0) ∧ " +
			"    (∀z:A. z ∈ E ⇒ regular_point_evaluation(field_ring(L), k, A₀, A₁, P, z) = ρ(slot(z)))"},
	},
	Equations: []string{
		"∀L:field_ops(A). " +
			"∀k:set(A). " +
			"∀t:A. " +
			"∀A₀ A₁ A₀₁ E:set(A). " +
			"∀slot:(A → num). " +
			"∀i:num. " +
			"∀S:set(num). " +
			"∀D:(bool → set((num → num) → A)). " +
			"∀M:set(A). " +
			"∀N:(bool → set(A)). " +
			"∀H:(A → (num → num) → A). " +
			"∀G:(bool → A → (num → num) → A). " +
			"∀c:((num → num) → A). " +
			"∀d:(bool → (num → num) → A). " +
			"    affine_branch_presentation(L, k, t, A₀, A₁, A₀₁, E, slot, i, S, D, M, N, H, G, c, d) ⇔ " +
			"    finite(M) ∧ " +
			"    (∀z:A. z ∈ M ⇒ H(z) ∈ polynomial_algebra(«chart», S)) ∧ " +
			"    c ∈ polynomial_algebra(«scalars», S) ∧ " +
			"    (∀f:bool. " +
			"        finite(D(f)) ∧ " +
			"        D(f) ⊆ polynomial_algebra(«scalars», S) ∧ " +
			"        finite(N(f)) ∧ " +
			"        (∀z:A. z ∈ N(f) ⇒ G(f, z) ∈ polynomial_algebra(«secondChart», S)) ∧ " +
			"        d(f) ∈ polynomial_algebra(«scalars», S) ∧ " +
			"        (∀ρ:(num → A). " +
			"            (∀j:num. j ∈ S ⇒ ρ(j) ∈ k) ⇒ " +
			"            («solves»(f, ρ) ⇒ " +
			"                «branch»(f, ρ) ∧ " +
			"                «affinePoint»(«point»(f, ρ)) ∧ " +
			"                L.sub(t, «value»(ρ, c)) ∈ fst(«point»(f, ρ)) ∧ " +
			"                L.sub(L.inv(t), «value»(ρ, d(f))) ∈ snd(«point»(f, ρ))) ∧ " +
			"            (∀P:prod(set(A), set(A)). " +
			"                «affinePoint»(P) ∧ «residues»(P, ρ) ∧ «branch»(f, ρ) ⇒ " +
			"                «solves»(f, ρ) ∧ «point»(f, ρ) = P)))",
	},
})}
