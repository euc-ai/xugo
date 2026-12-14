package tensor_read

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/finite_field"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial_algebra"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial_algebra_evaluation"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/truncated_witt"
	"github.com/euc-ai/xugo/library/proofs/analysis/finite_polyhedra"
	"github.com/euc-ai/xugo/library/proofs/analysis/pl_profiles"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_mean_width"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_reveal"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_spectrum_geometry"
	"github.com/euc-ai/xugo/library/registry"
)

var MarginalRead = marginalReadThm{family.Add(registry.ProofEntry{
	Name: "MarginalRead",
	Key:  "prop_efeac1af7765649b",
	Reading: "For two finite lists of linear forms on a tuple modulo a prime power, the cost " +
		"of adding the second list after the first is largest for a freely ranging central tuple.",
	Deps: []registry.EntryLike{
		tensor_reveal.Reveal,
		truncated_witt.TruncatedWittAddition,
		truncated_witt.WittPacking,
		tensor_spectrum_geometry.ScalarExtension,
		tensor_spectrum_geometry.Degeneration,
	},
	Build: family.Card(Statement{
		Binders: "∀R:ring_ops(A). " +
			"∀H:(site_tensor(A, num → real) → real). " +
			"∀E:set(num). " +
			"∀V:((num → real) → num → num → num). " +
			"∀q e a:num. " +
			"∀z y L:(num → num → num). " +
			"∀I J B:set(num). " +
			"∀v:(num → num → real). " +
			"∀W U T X Y:((num → real) → num → num → num).",
		Hypotheses: []string{
			"geom_price(R, H)",
			"ring_prime_characteristic(R, q)",
			"0 < e",
			"centered_labels(E, V)",
			"finite(I)",
			"finite(J)",
			"∀i:num. i ∈ I ∪ J ⇒ vec⟨2⟩(&0, v(i))",
			"image(z, E) ⊆ cyclic_power_group(q ^ e, a).carrier",
			"linear_copies(E, V, q ^ e, a, z, I, v, L, W)",
			"linear_copies(E, W, q ^ e, a, z, J, v, L, U)",
			"centered_labels(B, T)",
			"image(y, B) = cyclic_power_group(q ^ e, a).carrier",
			"injective_on(B, y)",
			"∀x:(num → real). ∀u w:num. u ∈ B ∧ w ∈ B ⇒ (T(x, u) = T(x, w) ⇔ x ≠ digit_axis(&0) ∨ u = w)",
			"linear_copies(B, T, q ^ e, a, y, I, v, L, X)",
			"linear_copies(B, X, q ^ e, a, y, J, v, L, Y)",
		},
		Conclusion: "signal_price(R, H, E, U) - signal_price(R, H, E, W) ≤ " +
			"signal_price(R, H, B, Y) - signal_price(R, H, B, X)",
	},
		"R06 · Lemma 6.5 · Marginal/Bound. Reduce integer coefficients modulo the full prime power. Use "+
			"R20 to package carries across the batch and interpolate the additive scalings over the "+
			"algebraic closure. Apply G03 to the degeneration and G02 to preserve prices under scalar "+
			"extension, allowing a different carrier. Divide by the batch length to discard fixed redundancy."),
})}

var ReadBaseline = readBaselineThm{family.Add(registry.ProofEntry{
	Name: "ReadBaseline",
	Key:  "prop_16af33d097c7b163",
	Reading: "For additive shares of the zero signal in a finite abelian group G, the baseline " +
		"is log(card G) times the half-arc integral of the sum of the supports minus their minimum.",
	Deps: []registry.EntryLike{
		tensor_reveal.Reveal,
		tensor_mean_width.FlatLaw,
		finite_polyhedra.PolygonSupport,
	},
	Build: family.Card(Statement{
		Binders: "∀R:ring_ops(A). " +
			"∀H:(site_tensor(A, num → real) → real). " +
			"∀G:group_ops(B). " +
			"∀E:set(num). " +
			"∀V:((num → real) → num → num → num). " +
			"∀z:(num → B). " +
			"∀f:((num → real) → real). " +
			"∀n:num. " +
			"∀U:(num → set(num → real)). " +
			"∀I:set(num). " +
			"∀W:((num → real) → num → num → num).",
		Hypotheses: []string{
			"geom_price(R, H)",
			"centered_labels(E, V)",
			"abelian_group_on(G)",
			"finite(G.carrier)",
			"∀e:num. e ∈ E ⇒ z(e) ∈ G.carrier",
			"read_cover(n, U, f)",
			"shared_signal(G, E, V, z, n, U, I, W)",
			"∀e:num. e ∈ E ⇒ z(e) = G.one",
		},
		Conclusion: "signal_price(R, H, I, W) - " +
			"signal_price(R, H, E, V) - " +
			"log(&card(G.carrier)) * half_arc(λx:(num → real). Σ_{i<n} plane_support(U(i), x) - f(x)) = " +
			"&0",
	},
		"R03 · §6.2 · Read/Baseline. Keep the full tuple of shares at the origin. Compare "+
			"the prices before and after adding the requested copies one share at a time."),
})}

var FiniteRead = finiteReadThm{family.Add(registry.ProofEntry{
	Name: "FiniteRead",
	Key:  "prop_7f9a7254793ce579",
	Reading: "The baseline-subtracted read increment is nonnegative, depends only on the profile " +
		"and increases by at most log(card G) times the integral of the positive profile difference.",
	Deps: []registry.EntryLike{
		ReadBaseline,
		tensor_spectrum_geometry.JointMotion,
		finite_polyhedra.PolygonSupport,
	},
	Build: family.Card(Statement{
		Binders: "∀R:ring_ops(A). " +
			"∀H:(site_tensor(A, num → real) → real). " +
			"∀G:group_ops(B). " +
			"∀E:set(num). " +
			"∀V:((num → real) → num → num → num). " +
			"∀z:(num → B). " +
			"∀f:((num → real) → real). " +
			"∀n:num. " +
			"∀U:(num → set(num → real)). " +
			"∀I:set(num). " +
			"∀W:((num → real) → num → num → num).",
		Hypotheses: []string{
			"geom_price(R, H)",
			"centered_labels(E, V)",
			"abelian_group_on(G)",
			"finite(G.carrier)",
			"∀e:num. e ∈ E ⇒ z(e) ∈ G.carrier",
			"read_cover(n, U, f)",
			"shared_signal(G, E, V, z, n, U, I, W)",
		},
		Conclusion: "read_cost(R, H, G, E, V, z, f) = " +
			"signal_price(R, H, I, W) - " +
			"signal_price(R, H, E, V) - " +
			"log(&card(G.carrier)) * half_arc(λx:(num → real). Σ_{i<n} plane_support(U(i), x) - f(x)) ∧ " +
			"&0 ≤ read_cost(R, H, G, E, V, z, f) ∧ " +
			"read_cost(R, H, G, E, V, z, f) ≤ log(&card(G.carrier)) * half_arc(f) ∧ " +
			"(∀g:((num → real) → real). " +
			"    (∃m:num. ∃X:(num → set(num → real)). read_cover(m, X, g)) ⇒ " +
			"    read_cost(R, H, G, E, V, z, f) - read_cost(R, H, G, E, V, z, g) ≤ " +
			"    log(&card(G.carrier)) * half_arc(λx:(num → real). max(f(x) - g(x), &0)))",
	},
		"R04 · Theorem 6.3 · Read/FiniteRead. Prove zero increment when the signal is already "+
			"readable near the origin. Approximate with the movement bound and compare the different "+
			"share representations. Use simultaneous motion to control common changes of scale."),
})}

var FreshRead = freshReadThm{family.Add(registry.ProofEntry{
	Name: "FreshRead",
	Key:  "prop_7c4922e03b06936c",
	Reading: "Reading a fresh group label held on U at profile f costs " +
		"log(card G) times the half-arc integral of the positive part of f−h_U.",
	Deps: []registry.EntryLike{
		FiniteRead,
	},
	Build: family.Card(Statement{
		Binders: "∀R:ring_ops(A). " +
			"∀H:(site_tensor(A, num → real) → real). " +
			"∀G:group_ops(B). " +
			"∀E:set(num). " +
			"∀V:((num → real) → num → num → num). " +
			"∀z:(num → B). " +
			"∀f:((num → real) → real). " +
			"∀S:set(num → real).",
		Hypotheses: []string{
			"geom_price(R, H)",
			"centered_labels(E, V)",
			"abelian_group_on(G)",
			"finite(G.carrier)",
			"∀e:num. e ∈ E ⇒ z(e) ∈ G.carrier",
			"∃n:num. ∃U:(num → set(num → real)). read_cover(n, U, f)",
			"finite(S)",
			"S ≠ ∅",
			"S ⊆ {x:num → real | vec⟨2⟩(real_of_num(0), x)}",
			"(λi:num. real_of_num(0)) ∈ S",
			"image(z, E) = G.carrier",
			"injective_on(E, z)",
			"∀x:(num → real). ∀a b:num. a ∈ E ∧ b ∈ E ⇒ (V(x, a) = V(x, b) ⇔ x ∉ S ∨ a = b)",
		},
		Conclusion: "read_cost(R, H, G, E, V, z, f) = " +
			"log(&card(G.carrier)) * half_arc(λx:(num → real). max(f(x) - plane_support(S, x), &0))",
	},
		"R05 · Corollary 6.4 · Read/FreshCost. Introduce the negative of the fresh label "+
			"as one more share. Compare the two zero-sum baselines and cancel the common terms."),
})}

var Knowledge = knowledgeThm{family.Add(registry.ProofEntry{
	Name: "Knowledge",
	Key:  "prop_82688d7e7e5e857c",
	Reading: "Every finite family certified by the holding, constant, " +
		"additive, biadditive, weakening and merging rules has zero joint " +
		"normalized read cost in every extension preserving the original labels.",
	Deps: []registry.EntryLike{
		FiniteRead,
		MarginalRead,
		finite_polyhedra.PolygonSupport,
	},
	Build: family.Card(Statement{
		Binders: "∀R:ring_ops(A). " +
			"∀H:(site_tensor(A, num → real) → real). " +
			"∀E:set(num). " +
			"∀V:((num → real) → num → num → num). " +
			"∀q:num. " +
			"∀G:(num → group_ops(B)). " +
			"∀z:(num → num → B). " +
			"∀f:(num → (num → real) → real). " +
			"∀l:num. " +
			"∀I:(num → set(num)). " +
			"∀W:(num → (num → real) → num → num → num). " +
			"∀p:(num → num → num). " +
			"∀m:(num → num). " +
			"∀U:(num → num → set(num → real)). " +
			"∀L:set(num). " +
			"∀T:((num → real) → num → num → num). " +
			"∀u:(num → num).",
		Hypotheses: []string{
			"geom_price(R, H)",
			"ring_prime_characteristic(R, q)",
			"centered_labels(E, V)",
			"centered_labels(L, T)",
			"image(u, L) ⊆ E",
			"∀a b:num. ∀x:(num → real). a ∈ L ∧ b ∈ L ∧ T(x, a) = T(x, b) ⇒ V(x, u(a)) = V(x, u(b))",
			"∀i:num. i < l ⇒ read_provable(q, E, V, G(i), z(i), f(i))",
		},
		Conclusion: "(∀i:num. i < l ⇒ knowledge(R, H, G(i), L, T, λa:num. z(i, u(a)), f(i))) ∧ " +
			"(joint_read(L, T, G, λi:num. λa:num. z(i, u(a)), f, l, I, W, p, m, U) ⇒ " +
			"    joint_bill(R, H, G, λi:num. λa:num. z(i, u(a)), f, l, I, W, p, m, U) = &0)",
	},
		"R07 · Theorem 6.6 · Read/Soundness. Induct on the least relation closed under the rules. Pass "+
			"to a common lower profile for addition. Expand a biadditive operation share by share, use G10 "+
			"to replace each infimal convolution of supports by the support of the intersection and commute "+
			"finite minima with the infimum. Merge two certificates for one signal by maximum using R06. "+
			"Carry each projection along the successive share products and telescope the independent costs."),
})}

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
		"R24 · Definition 8.1 · Reflection/Probes/Depth. Index formal variables by natural "+
			"numbers. Use infimal convolution for products and h f(P/h) for h=qʲ powers. Apply "+
			"x^q=x only to genuine signals. Transport derivations along injective variable "+
			"maps. For a finite circuit allocate distinct fresh names once and retract by "+
			"setting new variables to zero, so representatives can be compared in a common ring."),
})}
