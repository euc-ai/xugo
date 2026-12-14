// Angular transgression forms, the even-dimensional normalized angular volume
// form, and smooth radial cutoff functions on squared radii.

package angular_form

import (
	. "github.com/euc-ai/xugo/library/authoring"
	_ "github.com/euc-ai/xugo/library/proofs/real/real_trigonometry"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/proofs/topology/topological_space"
	"github.com/euc-ai/xugo/library/proofs/vector/euclidean_topology"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_smooth"
	"github.com/euc-ai/xugo/library/registry"
)

var ConnectionDifferenceDef = connectionDifferenceDefThm{family.Define(registry.DefEntry{
	Name:  "ConnectionDifferenceDef",
	Key:   "prop_8de4f905f3e0555b",
	Const: "angular_connection_difference",
	Type: "num → " +
		"set(num → real) → " +
		"num → " +
		"(num → num → (num → real) → (num → num → real) → real) → " +
		"(num → (num → real) → real) → " +
		"num → " +
		"num → " +
		"(num → real) → " +
		"(num → num → real) → " +
		"real",
	Dimensions: []string{"d"},
	Reading: "The skew difference is u(Du)^T − (Du)u^T; " +
		"adding it to B makes the unit section parallel.",
	Equations: []string{
		"∀d r:num. " +
			"∀W:set(num → real). " +
			"∀B:(num → num → (num → real) → (num → num → real) → real). " +
			"∀u:(num → (num → real) → real). " +
			"∀i j:num. " +
			"∀x:(num → real). " +
			"∀P:(num → num → real). " +
			"    angular_connection_difference⟨d⟩(W, r, B, u)(i, j, x, P) = " +
			"    COND(x ∈ W ∧ i < r ∧ j < r, " +
			"        u(i, x) * " +
			"        (vec_exterior_derivative⟨d⟩(W, " +
			"                0, " +
			"                (λx:(num → real). λQ:(num → num → real). COND(x ∈ W, u(j, x), &0)))(x, P) + " +
			"            real_sum({l:num | l < r}, λl:num. B(j, l, x, P) * u(l, x))) - " +
			"        (vec_exterior_derivative⟨d⟩(W, " +
			"                0, " +
			"                (λx:(num → real). λQ:(num → num → real). COND(x ∈ W, u(i, x), &0)))(x, P) + " +
			"            real_sum({l:num | l < r}, λl:num. B(i, l, x, P) * u(l, x))) * " +
			"        u(j, x), " +
			"        &0)",
	},
})}

var TransgressionDef = transgressionDefThm{family.Define(registry.DefEntry{
	Name:  "TransgressionDef",
	Key:   "prop_2250c9cab4136c1b",
	Const: "angular_transgression",
	Type: "num → " +
		"set(num → real) → " +
		"num → " +
		"(num → num → (num → real) → (num → num → real) → real) → " +
		"(num → (num → real) → real) → " +
		"(num → real) → " +
		"(num → num → real) → " +
		"real",
	Dimensions: []string{"d"},
	Deps:       []registry.EntryLike{ConnectionDifferenceDef},
	Reading: "Time is the final coordinate and the first contracted vector. " +
		"The curvature includes dt, so this is K Pf(Ω/(2π)) for the affine path B + tα.",
	Equations: []string{
		"∀d r:num. " +
			"∀W:set(num → real). " +
			"∀B:(num → num → (num → real) → (num → num → real) → real). " +
			"∀u:(num → (num → real) → real). " +
			"    angular_transgression⟨d⟩(W, r, B, u) = " +
			"    vec_form_homotopy⟨d⟩(W, " +
			"        r - 1, " +
			"        vec_form_pfaffian⟨d + 1⟩({z:(num → real) | " +
			"                vec⟨d + 1⟩(z) ∧ (λz:(num → real). λi:num. COND(i < d, z(i), &0))(z) ∈ W}, " +
			"            r, " +
			"            (λi:num. λj:num. λz:(num → real). λP:(num → num → real). " +
			"                (&1 / (&2 * π)) * " +
			"                vec_form_curvature⟨d + 1⟩({z:(num → real) | " +
			"                        vec⟨d + 1⟩(z) ∧ " +
			"                        (λz:(num → real). λi:num. COND(i < d, z(i), &0))(z) ∈ W}, " +
			"                    r, " +
			"                    (λi:num. λj:num. λz:(num → real). λP:(num → num → real). " +
			"                        vec_form_matrix_pullback⟨d + 1, d⟩({z:(num → real) | " +
			"                                vec⟨d + 1⟩(z) ∧ " +
			"                                (λz:(num → real). λi:num. COND(i < d, z(i), &0))(z) ∈ W}, " +
			"                            1, " +
			"                            r, " +
			"                            r, " +
			"                            (λz:(num → real). λi:num. COND(i < d, z(i), &0)), " +
			"                            B)(i, j, z, P) + " +
			"                        z(d) * " +
			"                        vec_form_matrix_pullback⟨d + 1, d⟩({z:(num → real) | " +
			"                                vec⟨d + 1⟩(z) ∧ " +
			"                                (λz:(num → real). λi:num. COND(i < d, z(i), &0))(z) ∈ W}, " +
			"                            1, " +
			"                            r, " +
			"                            r, " +
			"                            (λz:(num → real). λi:num. COND(i < d, z(i), &0)), " +
			"                            angular_connection_difference⟨d⟩(W, r, B, u))(i, j, z, P)))(i, " +
			"                    j, " +
			"                    z, " +
			"                    P))))",
	},
})}

var AngularVolumeDef = angularVolumeDefThm{family.Define(registry.DefEntry{
	Name:  "AngularVolumeDef",
	Key:   "prop_3fd4c1ec507b00a0",
	Const: "even_angular_volume",
	Type:  "num → (num → real) → (num → num → real) → real",
	Reading: "The ordered columns are the radial vector followed by the 2m + 1 tangent vectors. " +
		"The coefficient is the reciprocal sphere volume times radius to the negative dimension.",
	Equations: []string{
		"∀m:num. ∀y:(num → real). ∀P:(num → num → real). " +
			"    even_angular_volume(m, y, P) = " +
			"    COND(vec⟨2 * m + 2⟩(y) ∧ y ≠ (λi:num. &0), " +
			"        (&factorial(m) / (&2 * π ^ (m + 1) * ⟪y, y⟫_(2 * m + 2) ^ (m + 1))) * " +
			"        determinant(real_ring, " +
			"            2 * m + 2, " +
			"            (λi:num. λj:num. " +
			"                COND(i < 2 * m + 2 ∧ j < 2 * m + 2, COND(j = 0, y(i), P(i, j - 1)), &0))), " +
			"        &0)",
	},
})}

var RadialCutoffDef = radialCutoffDefThm{family.Define(registry.DefEntry{
	Name:  "RadialCutoffDef",
	Key:   "prop_898860f54217bde6",
	Const: "radial_cutoff",
	Type:  "real → real → (real → real) → bool",
	Reading: "Both radii are squared radii. The function is constant " +
		"on a whole interval around zero and outside the outer radius.",
	Equations: []string{
		"∀a b:real. ∀ρ:(real → real). " +
			"    radial_cutoff(a, b, ρ) ⇔ " +
			"    &0 < a ∧ " +
			"    a < b ∧ " +
			"    vec_smooth_on⟨1⟩({t:num → real | vec⟨1⟩(t)}, λt:(num → real). ρ(t(0))) ∧ " +
			"    (∀s:real. s ≤ a ⇒ ρ(s) = -&1) ∧ " +
			"    (∀s:real. b ≤ s ⇒ ρ(s) = &0)",
	},
})}

// RadialCutoffExists — between any two positive squared radii a < b there is
// a radial cutoff, a smooth function of one real variable that is −1 up to a
// and 0 from b: the negative of the smooth step from a to b. Its smoothness
// is read on the line ℝ¹ through the coordinate t(0).
var RadialCutoffExists = radialCutoffExistsThm{family.Add(registry.ProofEntry{
	Name: "RadialCutoffExists",
	Key:  "prop_544b5680f579eb73",
	Build: family.Theorem(
		Statement{
			Binders:    "∀a b:real.",
			Hypotheses: []string{"&0 < a", "a < b"},
			Conclusion: "∃ρ:(real → real). radial_cutoff(a, b, ρ)",
		},
		func(arg *Argument, a, b *Expr[Real], positive, below Fact) {
			_, step := arg.UnpackAs[Fun[Real, Real]](GroupPremises(below, vec_smooth.SmoothStep.At(a, b)), "σ")
			parts := arg.Conjuncts(
				step,
				"σ composed with a smooth function is smooth",
				"σ lies between 0 and 1",
				"σ is 1 up to a",
				"σ is 0 from b")
			composite, one, zero := parts[0], parts[2], parts[3]
			dimension := arg.TermAs[Nat]("1")
			line := arg.TermAs[Set[Fun[Nat, Real]]]("{t:num → real | vec⟨1⟩(t)}")
			lineOpen := arg.Have(
				"the line ℝ¹ is open in itself",
				"{t:num → real | vec⟨1⟩(t)} ∈ euclidean_topology(1)",
				By(
					topological_space.SpaceOpen.At(arg.TermAs[Set[Set[Fun[Nat, Real]]]]("euclidean_topology(1)")),
					euclidean_topology.EuclideanTopology.At(dimension),
					euclidean_topology.EuclideanSpace.At(dimension)))
			stepSmooth := arg.Have(
				"σ of the coordinate t(0) is smooth on ℝ¹, the coordinate being smooth there",
				"vec_smooth_on⟨1⟩({t:num → real | vec⟨1⟩(t)}, λt:(num → real). σ(t(0)))",
				By(
					composite.At(dimension, line, arg.TermAs[Fun[Fun[Nat, Real], Real]]("λt:(num → real). t(0)")),
					lineOpen,
					vec_smooth.SmoothCoordinate.At(dimension, line, arg.TermAs[Nat]("0")),
					set_order.SubsetRefl.At(line)))
			negativeSmooth := arg.Have(
				"and so is its negative 0 − σ(t(0)), a difference of smooth functions",
				"vec_smooth_on⟨1⟩({t:num → real | vec⟨1⟩(t)}, λt:(num → real). -σ(t(0)))",
				ByArith(
					lineOpen,
					stepSmooth,
					set_order.SubsetRefl.At(line),
					vec_smooth.SmoothConst.At(dimension, line, arg.TermAs[Real]("&0")),
					vec_smooth.SmoothSub.At(
						dimension,
						line,
						arg.TermAs[Fun[Fun[Nat, Real], Real]]("λt:(num → real). &0"),
						arg.TermAs[Fun[Fun[Nat, Real], Real]]("λt:(num → real). σ(t(0))"))))
			arg.Take(arg.TermAs[Fun[Real, Real]]("λs:real. -σ(s)"))
			arg.Show(
				"−σ is smooth on the line, −1 up to a and 0 from b",
				Unfold(RadialCutoffDef),
				ByArith(positive, below, negativeSmooth, one, zero))
		}),
})}
