// definitions.go — a standard étale extension of a subring of a field, a
// tower of them, and an étale algebra by a presentation with invertible
// Jacobian determinant.

package etale_algebra

import (
	_ "github.com/euc-ai/xugo/library/proofs/algebra/field/algebraic_element"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/module/module_dimension"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/module/submodule"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/ring/fractional_ideal"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/ring/integral_element"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/ring/partial_derivative"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial_algebra"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial_algebra_evaluation"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial_evaluation"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/separable_polynomial"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_away"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_homomorphism"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_ideal"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/ring/subring_localization"
	_ "github.com/euc-ai/xugo/library/proofs/vector/determinant"
	"github.com/euc-ai/xugo/library/registry"
)

// StandardEtaleExtensionDef — B is S[θ] with one element inverted, θ a root in the field of a monic polynomial over S whose derivative at θ is a unit of B.
var StandardEtaleExtensionDef = standardEtaleExtensionDefThm{family.Define(registry.DefEntry{
	Name:  "StandardEtaleExtensionDef",
	Key:   "prop_f7ec1986414b2e96",
	Const: "standard_etale_extension",
	Type:  "field_ops(A) → (A → bool) → (A → bool) → bool",
	Equations: []string{
		"∀F:field_ops(A). ∀S B:(A → bool). " +
			"    standard_etale_extension(F, S, B) ⇔ " +
			"    subring(field_ring(F), S) ∧ " +
			"    (∃θ:A. ∃p:(num → A). ∃b:A. " +
			"        θ ∈ F.carrier ∧ " +
			"        polynomial_over(F.zero, S, p) ∧ " +
			"        polynomial_monic(F.zero, F.one, p) ∧ " +
			"        polynomial_eval(F.add, F.zero, F.mul, F.one, p, θ) = F.zero ∧ " +
			"        b ∈ polynomial_image(field_ring(F), S, θ) ∧ " +
			"        b ≠ F.zero ∧ " +
			"        B = ring_away(field_ring(F), polynomial_image(field_ring(F), S, θ), b) ∧ " +
			"        ring_unit(restrict_ring(field_ring(F), B), " +
			"            polynomial_eval(F.add, " +
			"                F.zero, " +
			"                F.mul, " +
			"                F.one, " +
			"                polynomial_derivative(F.add, F.zero, F.mul, F.one, p), " +
			"                θ)))",
	},
	Reading: "Everything lies in the field F: S[θ] is the image of the polynomials over S at θ, " +
		"and B is that ring with the nonzero b inverted. The denominator b is free; the invertibility " +
		"of p′(θ) is asked of B, after b is inverted. p is any monic polynomial over S with the root " +
		"θ, not asked to generate the relations of θ over S: over a base integrally closed in its " +
		"fraction field this is the standard étale algebra S[x]/(p₀) with b inverted, p₀ the minimal " +
		"polynomial of θ, and over other bases it is wider. A monic polynomial with a root in a field " +
		"has positive degree. S is a standard étale extension of itself, by θ = 0, p = x, b = 1.",
})}

// StandardEtaleTowerDef — B is reached from S by finitely many standard étale extensions.
var StandardEtaleTowerDef = standardEtaleTowerDefThm{family.Define(registry.DefEntry{
	Name:  "StandardEtaleTowerDef",
	Key:   "prop_73e9b5ba84177998",
	Const: "standard_etale_tower",
	Type:  "field_ops(A) → (A → bool) → (A → bool) → bool",
	Equations: []string{
		"∀F:field_ops(A). ∀S B:(A → bool). " +
			"    standard_etale_tower(F, S, B) ⇔ " +
			"    subring(field_ring(F), S) ∧ " +
			"    (∃n:num. ∃C:(num → A → bool). " +
			"        C(0) = S ∧ C(n) = B ∧ (∀i:num. i < n ⇒ standard_etale_extension(F, C(i), C(i + 1))))",
	},
	Deps: []registry.EntryLike{StandardEtaleExtensionDef},
	Reading: "A chain of subrings of F from S to B, each a standard étale " +
		"extension of the one before. The chain of length zero makes every subring " +
		"a tower over itself, which is why S is asked to be a subring; a longer " +
		"chain asks it through its first step. The terms of C beyond n are not read.",
})}

// EtaleAlgebraDef — S is presented over R by as many equations as variables, with Jacobian determinant a unit of S.
var EtaleAlgebraDef = etaleAlgebraDefThm{family.Define(registry.DefEntry{
	Name:  "EtaleAlgebraDef",
	Key:   "prop_18f6e6f2f01cf03f",
	Const: "etale_algebra",
	Type:  "ring_ops(A) → ring_ops(B) → (A → B) → bool",
	Equations: []string{
		"∀R:ring_ops(A). ∀S:ring_ops(B). ∀f:(A → B). " +
			"    etale_algebra(R, S, f) ⇔ " +
			"    ring_homomorphism(R, S, f) ∧ " +
			"    (∃n:num. ∃g:(num → (num → num) → A). ∃x:(num → B). " +
			"        (∀i:num. i < n ⇒ g(i) ∈ polynomial_algebra(R, {j:num | j < n})) ∧ " +
			"        (∀j:num. j < n ⇒ x(j) ∈ S.carrier) ∧ " +
			"        image(polynomial_algebra_eval(R, S, f, x), polynomial_algebra(R, {j:num | j < n})) = " +
			"        S.carrier ∧ " +
			"        ring_kernel(S.zero, " +
			"            polynomial_algebra(R, {j:num | j < n}), " +
			"            polynomial_algebra_eval(R, S, f, x)) = " +
			"        ideal_span(polynomial_algebra_ring(R, {j:num | j < n}), " +
			"            {g(i):(num → num) → A | i:num | i < n}) ∧ " +
			"        ring_unit(S, " +
			"            determinant(S, " +
			"                n, " +
			"                λi:num. λj:num. " +
			"                    polynomial_algebra_eval(R, " +
			"                        S, " +
			"                        f, " +
			"                        x, " +
			"                        polynomial_algebra_partial(R, j, g(i))))))",
	},
	Reading: "The algebra is S with its structure map f, on any type. The presentation is by " +
		"the polynomials in the variables below n: x names the images of the variables, evaluation " +
		"at x is onto S, its kernel is the ideal of g(0), …, g(n − 1), and the determinant of the " +
		"matrix of the partial derivatives ∂g(i)/∂x(j), read in S, is a unit. Every étale ring map " +
		"has such a presentation and a map with one is étale, so this is étaleness and no " +
		"stronger. At n = 0 the determinant is one and the condition says f is an isomorphism. The " +
		"zero ring is étale over every ring, by one variable and the equation 1.",
})}
