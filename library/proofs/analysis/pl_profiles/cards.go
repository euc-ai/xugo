package pl_profiles

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/analysis/finite_polyhedra"
	"github.com/euc-ai/xugo/library/registry"
)

var LatticeProfile = latticeProfileThm{family.Add(registry.ProofEntry{
	Name: "LatticeProfile",
	Key:  "prop_14cfd459701c05aa",
	Reading: "Finite piecewise-linear profiles are globally Lipschitz and closed " +
		"under addition, negation, translation, reflection and scalar changes of argument.",
	Deps: []registry.EntryLike{},
	Build: family.Card(Statement{
		Binders: "∀f g:((num → real) → real). ∀a:(num → real). ∀r:real.",
		Hypotheses: []string{
			"pl_profile(f)",
			"pl_profile(g)",
			"vec⟨2⟩(real_of_num(0), a)",
		},
		Conclusion: "pl_profile(λx:(num → real). -f(x)) ∧ " +
			"pl_profile(λx:(num → real). f(x) + g(x)) ∧ " +
			"pl_profile(λx:(num → real). f(λi:num. a(i) + r * x(i))) ∧ " +
			"(∃L:real. ∀x y:(num → real). " +
			"    vec⟨2⟩(real_of_num(0), x) ∧ vec⟨2⟩(real_of_num(0), y) ⇒ |f(x) - f(y)| ≤ L * dist⟨2⟩(x, y))",
	},
		"G24 · §7 · Pressure/Bose/TapPL. Distribute finite maxima and minima by induction to obtain both "+
			"normal forms. For a convex profile keep the affine pieces attained on full-dimensional cells. "+
			"Chord slopes give global supporting bounds and density away from the finitely many equality "+
			"lines gives equality. Realizing a prescribed table of taps requires separate witnesses."),
})}

var MatchingTaps = matchingTapsThm{family.Add(registry.ProofEntry{
	Name: "MatchingTaps",
	Key:  "prop_2ff4f159eaa16ca6",
	Reading: "A bounded-below infimal convolution of two finite affine maxima is a " +
		"finite affine maximum. Each output slope has matching barycentric " +
		"representations on the two input tables, with the two weighted intercepts added.",
	Deps: []registry.EntryLike{
		finite_polyhedra.FiniteProjection,
		LatticeProfile,
	},
	Build: family.Card(Statement{
		Binders: "∀S T:set(num → real). ∀f g:((num → real) → real).",
		Hypotheses: []string{
			"finite(S)",
			"S ≠ ∅",
			"finite(T)",
			"T ≠ ∅",
			"f = tap_maximum(S)",
			"g = tap_maximum(T)",
			"∃x:(num → real). ∃b:real. " +
				"    vec⟨2⟩(real_of_num(0), x) ∧ " +
				"    (∀y:(num → real). vec⟨2⟩(real_of_num(0), y) ⇒ b ≤ f(y) + g(vec_add(real_sub, x, y)))",
		},
		Conclusion: "(∀x:(num → real). " +
			"    vec⟨2⟩(real_of_num(0), x) ⇒ " +
			"    ∃y:(num → real). " +
			"        vec⟨2⟩(real_of_num(0), y) ∧ " +
			"        plane_convolution(f, g, x) = f(y) + g(vec_add(real_sub, x, y))) ∧ " +
			"(∃C:set(num → real). " +
			"    finite(C) ∧ " +
			"    C ≠ ∅ ∧ " +
			"    (∀x:(num → real). " +
			"        vec⟨2⟩(real_of_num(0), x) ⇒ plane_convolution(f, g, x) = tap_maximum(C, x)) ∧ " +
			"    (∀w:(num → real). " +
			"        w ∈ C ⇒ " +
			"        ∃a b:((num → real) → real). " +
			"            (∀u:(num → real). u ∈ S ⇒ &0 ≤ a(u)) ∧ " +
			"            Σ_{u∈S} a(u) = &1 ∧ " +
			"            (∀u:(num → real). u ∈ T ⇒ &0 ≤ b(u)) ∧ " +
			"            Σ_{u∈T} b(u) = &1 ∧ " +
			"            (∀i:num. i < 2 ⇒ w(i) = Σ_{u∈S} a(u) * u(i) ∧ w(i) = Σ_{u∈T} b(u) * u(i)) ∧ " +
			"            w(2) = Σ_{u∈S} a(u) * u(2) + Σ_{u∈T} b(u) * u(2)))",
	},
		"G25 · §7 · Pressure/Bose/TapPL. Project the joint epigraph while retaining the row "+
			"multipliers. Normalize the objective coefficient. Eliminating the two height variables "+
			"makes each weight sum one and eliminating the split momentum equates the slopes. A finite "+
			"lower endpoint is attained. Without a lower row the objective is unbounded below everywhere."),
})}

var ProfileConvolution = profileConvolutionThm{family.Add(registry.ProofEntry{
	Name: "ProfileConvolution",
	Key:  "prop_67a695fb19778ba3",
	Reading: "A convolution of piecewise-linear profiles bounded below at one point is everywhere " +
		"finite, attained and piecewise linear. Uniform perturbations add their error bounds.",
	Deps: []registry.EntryLike{
		LatticeProfile,
		MatchingTaps,
	},
	Build: family.Card(Statement{
		Binders: "∀f g:((num → real) → real).",
		Hypotheses: []string{
			"pl_profile(f)",
			"pl_profile(g)",
			"∃x:(num → real). ∃b:real. " +
				"    vec⟨2⟩(real_of_num(0), x) ∧ " +
				"    (∀y:(num → real). vec⟨2⟩(real_of_num(0), y) ⇒ b ≤ f(y) + g(vec_add(real_sub, x, y)))",
		},
		Conclusion: "pl_profile(plane_convolution(f, g)) ∧ " +
			"(∀x:(num → real). " +
			"    vec⟨2⟩(real_of_num(0), x) ⇒ " +
			"    ∃y:(num → real). " +
			"        vec⟨2⟩(real_of_num(0), y) ∧ " +
			"        plane_convolution(f, g, x) = f(y) + g(vec_add(real_sub, x, y))) ∧ " +
			"(∀u v:((num → real) → real). ∀a b:real. " +
			"    (∀x:(num → real). vec⟨2⟩(real_of_num(0), x) ⇒ |u(x) - f(x)| ≤ a ∧ |v(x) - g(x)| ≤ b) ⇒ " +
			"    ∀x:(num → real). " +
			"        vec⟨2⟩(real_of_num(0), x) ⇒ " +
			"        |plane_convolution(f, g, x) - plane_convolution(u, v, x)| ≤ a + b)",
	},
		"G26 · §7 · Pressure/Bose/TapPL. Write each input as a finite minimum of "+
			"convex affine maxima. Each pair is bounded below, so apply G25 and take "+
			"the finite minimum. Use the same split in each direction to compare "+
			"perturbations. Only the finite minimum needs to commute with the infimum."),
})}
