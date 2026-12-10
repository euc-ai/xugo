// cards.go — the chord distance is smooth and separates points, its weighted
// minimizer is unique and smooth near the diagonal, small chord balls are
// convex for it, and every open cover of an open set has a countable
// refinement that is a good cover, finite when the set is compact.

package good_cover

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/manifold/smooth_manifold"
	"github.com/euc-ai/xugo/library/proofs/topology/compact"
	"github.com/euc-ai/xugo/library/proofs/topology/countability"
	"github.com/euc-ai/xugo/library/proofs/topology/path_connected"
	"github.com/euc-ai/xugo/library/proofs/topology/real_valued"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_smooth"
	"github.com/euc-ai/xugo/library/registry"
)

var PartitionChordDistance = partitionChordDistanceThm{family.Add(registry.ProofEntry{
	Name: "PartitionChordDistance",
	Key:  "prop_3f4726f1a89765e",
	Deps: []registry.EntryLike{
		ChartPartitionDef,
		ChordDistanceDef,
		smooth_manifold.ChartInjective,
		smooth_manifold.ChartOpenImage,
		smooth_manifold.CompatibleTransition,
		smooth_manifold.TransitionDerivativeInverse,
		smooth_manifold.FunctionContinuous,
		vec_smooth.SmoothSum,
		vec_smooth.SmoothMul,
		vec_smooth.SmoothLocal,
		compact.ClosedSubsetCompact,
		real_valued.ContinuousCompactMinimum,
	},
	Build: family.Card(Statement{
		Binders: "∀n:num. " +
			"∀T:set(set(A)). " +
			"∀𝒜:set(prod(set(A), A → num → real)). " +
			"∀ρ:(num → A → real). " +
			"∀c:(num → prod(set(A), A → num → real)).",
		Hypotheses: []string{"chart_partition⟨n⟩(T, 𝒜, ρ, c)"},
		Conclusion: "(∀p z:A. " +
			"    p ∈ ⋃T ∧ z ∈ ⋃T ⇒ " +
			"    ∃O P:set(A). ∃N:num. " +
			"        O ∈ T ∧ " +
			"        P ∈ T ∧ " +
			"        p ∈ O ∧ " +
			"        z ∈ P ∧ " +
			"        (∀x y:A. " +
			"            x ∈ O ∧ y ∈ P ⇒ chord_distance⟨n⟩(ρ, c, x, y) = Σ_{k<N} «chord term»(k, x, y))) ∧ " +
			"(∀p z:A. " +
			"    p ∈ ⋃T ∧ z ∈ ⋃T ⇒ " +
			"    &0 ≤ chord_distance⟨n⟩(ρ, c, p, z) ∧ (chord_distance⟨n⟩(ρ, c, p, z) = &0 ⇔ p = z)) ∧ " +
			"(∀d e:prod(set(A), A → num → real). " +
			"    compatible_chart⟨n⟩(T, 𝒜, d) ∧ compatible_chart⟨n⟩(T, 𝒜, e) ⇒ " +
			"    vec_smooth_on⟨2 * n⟩({w:num → real | " +
			"            vec⟨2 * n⟩(w) ∧ " +
			"            «first block»(w) ∈ image(snd(d), fst(d)) ∧ " +
			"            «second block»(w) ∈ image(snd(e), fst(e))}, " +
			"        λw:(num → real). " +
			"            chord_distance⟨n⟩(ρ, " +
			"                c, " +
			"                inverse_on(fst(d), snd(d), «first block»(w)), " +
			"                inverse_on(fst(e), snd(e), «second block»(w))))) ∧ " +
			"(∀p:A. ∀V:set(A). " +
			"    V ∈ T ∧ p ∈ V ⇒ " +
			"    ∃O:set(A). ∃δ:real. " +
			"        O ∈ T ∧ " +
			"        p ∈ O ∧ " +
			"        O ⊆ V ∧ " +
			"        &0 < δ ∧ " +
			"        (∀q z:A. q ∈ O ∧ z ∈ ⋃T ∧ z ∉ V ⇒ δ ≤ chord_distance⟨n⟩(ρ, c, q, z))) ∧ " +
			"(∀p:A. ∀e:prod(set(A), A → num → real). ∀v:(num → real). " +
			"    compatible_chart⟨n⟩(T, 𝒜, e) ∧ p ∈ fst(e) ∧ vec⟨n⟩(v) ∧ v ≠ (λi:num. &0) ⇒ " +
			"    &0 < ⟪v, matrix_act⟨n⟩(«chart Hessian»(p, e), v)⟫_n)",
		Abbrev: Abbrev{
			{Name: "chord term", Text: "λk:num. λx:A. λy:A. " +
				"    (ρ(k, x) - ρ(k, y)) * (ρ(k, x) - ρ(k, y)) + " +
				"    Σ_{i<n} (ρ(k, x) * snd(c(k))(x, i) - ρ(k, y) * snd(c(k))(y, i)) * " +
				"    (ρ(k, x) * snd(c(k))(x, i) - ρ(k, y) * snd(c(k))(y, i))"},
			{Name: "chart Hessian", Text: "λp:A. λe:prod(set(A), A → num → real). λi:num. λj:num. " +
				"    partial_derivative(partial_derivative( " +
				"            λy:(num → real). chord_distance⟨n⟩(ρ, c, p, inverse_on(fst(e), snd(e), y)), i), " +
				"        j, " +
				"        snd(e, p))"},
		},
	},
		"Near a pair of points the weights past some index vanish on neighbourhoods of both, so D is the "+
			"finite sum of its first terms there, each smooth in charts because ρ(k) is smooth with support "+
			"in the domain of c(k) and the chart changes are smooth (CompatibleTransition, SmoothSum, "+
			"SmoothMul, SmoothLocal). A weight ρ(k₀) positive at p separates: points where ρ(k₀) is below "+
			"half its value at p are kept off by the first summand, and the rest lie in a compact set inside "+
			"the domain of c(k₀), where the injective chart (ChartInjective) and ContinuousCompactMinimum "+
			"bound the k₀ term below off V. The Hessian at the diagonal is twice the Gram matrix of the "+
			"differential of x ↦ (ρ(k, x), ρ(k, x)·c(k)(x))ₖ, positive definite because its k₀ block holds "+
			"ρ(k₀, p) times the invertible derivative of a chart change (TransitionDerivativeInverse)."),
	Reading: "D is read on the manifold only, and a pair of coordinate vectors y, " +
		"y′ of two charts is the vector of length 2n with y in its first n places. The " +
		"tail form of chart_partition is what makes the sum defining D finite near a " +
		"pair; a weight positive at a point separates it from every other point through " +
		"the injective chart. In dimension zero the Hessian condition is vacuous.",
})}

var ChordMinimizerMap = chordMinimizerMapThm{family.Add(registry.ProofEntry{
	Name: "ChordMinimizerMap",
	Key:  "prop_abcf487f0f0da99",
	Deps: []registry.EntryLike{
		PartitionChordDistance,
		ChordMinimizerDef,
		real_valued.ContinuousCompactMinimum,
		vec_smooth.CompactJacobianBound,
		vec_smooth.ScalarDerivativeAlongLine,
		vec_smooth.SmoothInverseFunction,
		vec_smooth.VecSmoothMapLocal,
	},
	Build: family.Card(Statement{
		Binders: "∀n:num. " +
			"∀T:set(set(A)). " +
			"∀𝒜:set(prod(set(A), A → num → real)). " +
			"∀ρ:(num → A → real). " +
			"∀c:(num → prod(set(A), A → num → real)).",
		Hypotheses: []string{"chart_partition⟨n⟩(T, 𝒜, ρ, c)"},
		Conclusion: "(∀p q:A. " +
			"    p ∈ ⋃T ∧ q ∈ ⋃T ⇒ " +
			"    chord_minimizer⟨n⟩(T, ρ, c, p, q, &0) = p ∧ chord_minimizer⟨n⟩(T, ρ, c, p, q, &1) = q) ∧ " +
			"(∀p:A. ∀s:real. p ∈ ⋃T ⇒ chord_minimizer⟨n⟩(T, ρ, c, p, p, s) = p) ∧ " +
			"(∀x:A. x ∈ ⋃T ⇒ ∃W:set(A). ∃e:prod(set(A), A → num → real). x ∈ W ∧ «minimizer chart»(W, e))",
	},
		"Completing the square, (1 − s)D(p, z) + sD(q, z) is the squared distance from the image of z "+
			"to (1 − s)Φ(p) + sΦ(q) up to a constant, so a minimizer z has D(p, z) ≤ 9D(p, q); the lower "+
			"bound of PartitionChordDistance then holds every minimizer in a small coordinate ball about x "+
			"when p and q are near x, where the Hessian stays positive definite (PartitionChordDistance at "+
			"the diagonal, CompactJacobianBound) and the weighted distance is strictly convex along "+
			"segments (ScalarDerivativeAlongLine): the minimizer exists (ContinuousCompactMinimum) and is "+
			"unique. Smooth dependence on (p, q, s) is the inverse function theorem (SmoothInverseFunction) "+
			"for (p, q, s, z) ↦ (p, q, s, gradient in z), glued by VecSmoothMapLocal; at s = 0, s = 1 or p "+
			"= q the weighted distance is D(p, ·) or D(q, ·), which vanishes only at p or q."),
	Reading: "The coefficient 1 − s or s is negative for s outside [0, 1]; completing " +
		"the square still makes the weighted distance the squared distance to a point of " +
		"the line through the two images, which is why the interval (−1/2, 3/2) is allowed. " +
		"The endpoint values hold at every pair of points of the manifold; uniqueness and " +
		"smoothness only on a neighbourhood W of each point inside one chart, the " +
		"coordinates (p, q, s) being the vector of length 2n + 1 with s at index 2n.",
})}

var ChordBallsConvex = chordBallsConvexThm{family.Add(registry.ProofEntry{
	Name: "ChordBallsConvex",
	Key:  "prop_a8a6bf26a27f27b5",
	Deps: []registry.EntryLike{
		PartitionChordDistance,
		ChordMinimizerMap,
		ChordBallDef,
		vec_smooth.CompactJacobianBound,
		vec_smooth.OrderedPartialTaylorBound,
	},
	Build: family.Card(Statement{
		Binders: "∀n:num. " +
			"∀T:set(set(A)). " +
			"∀𝒜:set(prod(set(A), A → num → real)). " +
			"∀ρ:(num → A → real). " +
			"∀c:(num → prod(set(A), A → num → real)). " +
			"∀x:A.",
		Hypotheses: []string{"chart_partition⟨n⟩(T, 𝒜, ρ, c)", "x ∈ ⋃T"},
		Conclusion: "∃R:real. ∃W:set(A). ∃e:prod(set(A), A → num → real). " +
			"    &0 < R ∧ " +
			"    «minimizer chart»(W, e) ∧ " +
			"    (∀r:real. " +
			"        &0 < r ∧ r < R ⇒ " +
			"        chord_ball⟨n⟩(T, ρ, c, x, r) ∈ T ∧ " +
			"        chord_ball⟨n⟩(T, ρ, c, x, r) ⊆ W ∧ " +
			"        (∀p q:A. ∀s:real. " +
			"            p ∈ chord_ball⟨n⟩(T, ρ, c, x, r) ∧ " +
			"            q ∈ chord_ball⟨n⟩(T, ρ, c, x, r) ∧ " +
			"            &0 ≤ s ∧ " +
			"            s ≤ &1 ⇒ " +
			"            chord_minimizer⟨n⟩(T, ρ, c, p, q, s) ∈ chord_ball⟨n⟩(T, ρ, c, x, r)))",
	},
		"For p, q in a ball about x put f(s) = D(x, σ(p, q, s)) on [0, 1]. Differentiating the critical "+
			"point equation of ChordMinimizerMap, the velocity of σ is comparable to the chord length and "+
			"its acceleration bounded by the chord length squared, with constants uniform on a compact "+
			"chart neighbourhood (CompactJacobianBound, OrderedPartialTaylorBound); since D(x, σ) is small, "+
			"f'' ≥ 0 and f(s) ≤ max(f(0), f(1)) < r. The lower bound of PartitionChordDistance puts small "+
			"balls inside the region W of ChordMinimizerMap, and the continuity of D makes them open."),
	Reading: "The radius bound is load-bearing: on a circle the ball whose radius " +
		"reaches round it is the whole circle, which lies in no chart and is not " +
		"contractible. Convexity is asked for s in [0, 1] only; the minimizer between " +
		"two points of the ball is unique and smooth because the ball lies in W.",
})}

var CountableSmoothGoodCover = countableSmoothGoodCoverThm{family.Add(registry.ProofEntry{
	Name: "CountableSmoothGoodCover",
	Key:  "prop_a24360c5dc0ce87c",
	Deps: []registry.EntryLike{
		SmoothGoodCoverDef,
		ChartPartitionDef,
		PartitionChordDistance,
		ChordMinimizerMap,
		ChordBallsConvex,
		countability.SecondCountableImpLindelof,
		vec_smooth.SmoothStep,
		vec_smooth.SmoothMapCompose,
		smooth_manifold.ChartOpenImage,
		smooth_manifold.LocallyFiniteSmoothPartition,
		smooth_manifold.OpenSubmanifold,
		smooth_manifold.OpenCompatibleChart,
		path_connected.PathConnectedConnected,
		compact.CompactInDef,
	},
	Build: family.Card(Statement{
		Binders: "∀n:num. " +
			"∀T:set(set(A)). " +
			"∀𝒜:set(prod(set(A), A → num → real)). " +
			"∀U:set(A). " +
			"∀𝒞:set(set(A)).",
		Hypotheses: []string{
			"smooth_manifold⟨n⟩(T, 𝒜)",
			"U ∈ T",
			"𝒞 ⊆ T",
			"U ⊆ ⋃𝒞",
		},
		Conclusion: "∃𝒮:set(set(A)). " +
			"    smooth_good_cover⟨n⟩(T, 𝒜, U, 𝒮) ∧ " +
			"    countable(𝒮) ∧ " +
			"    (∀V:set(A). V ∈ 𝒮 ⇒ ∃C:set(A). C ∈ 𝒞 ∧ V ⊆ C) ∧ " +
			"    (compact_in(T, U) ⇒ finite(𝒮))",
	},
		"Work on the open submanifold U (OpenSubmanifold), whose compatible charts are those of the "+
			"manifold with domain inside U (OpenCompatibleChart), with the traces on U of the members "+
			"of 𝒞. LocallyFiniteSmoothPartition on the cover by compatible chart domains, with a chart "+
			"chosen above each weight, gives a chart_partition. About each point take a chord ball "+
			"inside a member of 𝒞 (the lower bound of PartitionChordDistance) with radius below that of "+
			"ChordBallsConvex, and keep countably many (SecondCountableImpLindelof). For a finite "+
			"family with p₀ in its intersection, y ↦ σ(p₀, y, θ(t)) with θ a smooth step from 0 to 1 "+
			"(SmoothStep) stays in every ball by ChordBallsConvex and is smooth in the chart of the "+
			"first ball (ChordMinimizerMap, SmoothMapCompose); it is the identity at t = 1 and p₀ at t "+
			"= 0, so the intersection is also path connected, hence connected (PathConnectedConnected). "+
			"The balls lie in U and are open in T, U being; their union is U. When U is compact, "+
			"finitely many of them cover it (CompactInDef), and a subfamily of a good cover is one."),
	Reading: "Bott–Tu's existence of good covers and their cofinality, with the weaker " +
		"good cover of SmoothGoodCoverDef: taking 𝒞 = {U}, every open set, the whole manifold " +
		"among them, has a countable good cover, finite when compact. A member of 𝒞 need not " +
		"lie inside U; the members of the refinement do, their union being U. U = ∅ takes 𝒮 = ∅.",
})}
