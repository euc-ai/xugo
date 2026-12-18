package tensor_read

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/finite_field"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial_algebra"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial_algebra_evaluation"
	"github.com/euc-ai/xugo/library/proofs/analysis/finite_polyhedra"
	"github.com/euc-ai/xugo/library/proofs/analysis/pl_profiles"
	"github.com/euc-ai/xugo/library/registry"
)

var FormalDepth = formalDepthThm{family.Add(registry.ProofEntry{
	Name: "FormalDepth",
	Key:  "prop_52f833018b9371aa",
	Reading: "Formal depth is closed under the depth rules and transports along ring maps " +
		"preserving the seeds. Adjoining a polynomial variable u realizes the exact split x=u+(x−u).",
	Deps: []registry.EntryLike{
		finite_polyhedra.PolygonSupport,
		pl_profiles.LatticeProfile,
		pl_profiles.ProfileConvolution,
		finite_field.FiniteFieldFixedByFrobenius,
		polynomial_algebra.PolynomialAlgebraInclusionHom,
		polynomial_algebra_evaluation.PolynomialAlgebraEvalHom,
		polynomial_algebra_evaluation.PolynomialAlgebraEvalSubstitution,
	},
	Build: family.Card(Statement{
		Binders: "∀R:ring_ops(A). " +
			"∀S:ring_ops(B). " +
			"∀q:num. " +
			"∀P:(A → ((num → real) → real) → bool). " +
			"∀Q:(B → ((num → real) → real) → bool). " +
			"∀i:(A → B).",
		Hypotheses: []string{
			"ring_homomorphism(R, S, i)",
			"nat_prime(q)",
			"∀x:A. ∀f:((num → real) → real). P(x, f) ⇒ x ∈ R.carrier ∧ Q(i(x), f)",
		},
		Conclusion: "depth_rules(R, q, formal_depth(R, q, P)) ∧ " +
			"(∀x:A. ∀f:((num → real) → real). " +
			"    x ∈ R.carrier ∧ formal_depth(R, q, P, x, f) ⇒ formal_depth(S, q, Q, i(x), f)) ∧ " +
			"(∀x:A. " +
			"    x ∈ R.carrier ⇒ " +
			"    polynomial_algebra_ring(R, {0}).add(polynomial_algebra_var(R, 0), " +
			"        polynomial_algebra_ring(R, {0}).sub(polynomial_algebra_const(R, x), " +
			"            polynomial_algebra_var(R, 0))) = " +
			"    polynomial_algebra_const(R, x))",
	},
		"Index formal variables by natural numbers. Use infimal convolution for products and h f(P/h) "+
			"for h=qʲ powers. Apply x^q=x only to genuine signals. Transport derivations along injective "+
			"variable maps. For a finite circuit allocate distinct fresh names once and retract by "+
			"setting new variables to zero, so representatives can be compared in a common ring."),
})}
