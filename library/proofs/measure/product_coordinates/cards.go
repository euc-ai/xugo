package product_coordinates

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/measure/integral_convergence"
	"github.com/euc-ai/xugo/library/proofs/measure/product_measure"
	"github.com/euc-ai/xugo/library/proofs/real/lebesgue_riemann"
	"github.com/euc-ai/xugo/library/proofs/real/real_trigonometry"
	"github.com/euc-ai/xugo/library/proofs/vector/determinant"
	"github.com/euc-ai/xugo/library/registry"
)

var FiniteProductLebesgue = finiteProductLebesgueThm{family.Add(registry.ProofEntry{
	Name: "FiniteProductLebesgue",
	Key:  "prop_b07b4c8c7a46e64c",
	Reading: "Finite coordinate Lebesgue products satisfy the rectangle formula, " +
		"coordinate regrouping and Fubini’s theorem, including in dimension zero.",
	Deps: []registry.EntryLike{
		product_measure.ProductMeasureOn,
		product_measure.ProductMeasureRectangle,
		product_measure.ProductIntegral,
		product_measure.ProductNonnegIntegral,
	},
	Build: family.Card(
		"∀n k:num. ∀f:((num → real) → real). "+
			"    measure_on({x:num → real | vec⟨n⟩(real_of_num(0), x)}, "+
			"        borel_sets(euclidean_topology(n)), "+
			"        product_lebesgue(n)) ∧ "+
			"    (∀a b:(num → real). "+
			"        (∀i:num. i < n ⇒ a(i) ≤ b(i)) ⇒ "+
			"        product_lebesgue(n, "+
			"            {x:num → real | "+
			"                vec⟨n⟩(real_of_num(0), x) ∧ (∀i:num. i < n ⇒ a(i) ≤ x(i) ∧ x(i) < b(i))}) = "+
			"        extended_of_real(real_product({i:num | i < n}, λi:num. b(i) - a(i)))) ∧ "+
			"    (real_integrable({x:num → real | vec⟨n + k⟩(real_of_num(0), x)}, "+
			"            borel_sets(euclidean_topology(n + k)), "+
			"            product_lebesgue(n + k), "+
			"            λx:(num → real). f(x)) ⇒ "+
			"        measure_integral({x:num → real | vec⟨n + k⟩(real_of_num(0), x)}, "+
			"            borel_sets(euclidean_topology(n + k)), "+
			"            product_lebesgue(n + k), "+
			"            λx:(num → real). f(x)) = "+
			"        measure_integral({x:num → real | vec⟨n⟩(real_of_num(0), x)}, "+
			"            borel_sets(euclidean_topology(n)), "+
			"            product_lebesgue(n), "+
			"            λy:(num → real). "+
			"                measure_integral({x:num → real | vec⟨k⟩(real_of_num(0), x)}, "+
			"                    borel_sets(euclidean_topology(k)), "+
			"                    product_lebesgue(k), "+
			"                    λx:(num → real). f(λi:num. COND(i < n, y(i), x(i - n))))))",
		"P24 · §4 · Schanuel/TensorHeight/Plane. Set the unused tail of each sequence to zero. Recurse "+
			"with binary products and use uniqueness on rectangles for permutations. Start with nonnegative "+
			"functions, pass to absolutely integrable functions and handle complex integrals componentwise."),
})}

var LinearChange = linearChangeThm{family.Add(registry.ProofEntry{
	Name: "LinearChange",
	Key:  "prop_717590430a754a71",
	Reading: "Translations preserve finite-dimensional Lebesgue measure. An " +
		"invertible linear transformation multiplies volume by the absolute " +
		"determinant and gives the corresponding change of variables for integrals.",
	Deps: []registry.EntryLike{
		FiniteProductLebesgue,
		lebesgue_riemann.LebesgueNonnegIntegralAffineChange,
		determinant.DeterminantMultiplicative,
		determinant.DeterminantTriangular,
		determinant.DeterminantColumnMultilinear,
	},
	Build: family.Card(Statement{
		Binders: "∀n:num. ∀M:(num → num → real). ∀a:(num → real). ∀f:((num → real) → real).",
		Hypotheses: []string{
			"matrix_over(real_ring, n, M)",
			"determinant(real_ring, n, M) ≠ &0",
			"vec⟨n⟩(real_of_num(0), a)",
			"real_integrable({x:num → real | vec⟨n⟩(real_of_num(0), x)}, " +
				"    borel_sets(euclidean_topology(n)), " +
				"    product_lebesgue(n), " +
				"    λx:(num → real). f(x))",
		},
		Conclusion: "real_integrable({x:num → real | vec⟨n⟩(real_of_num(0), x)}, " +
			"    borel_sets(euclidean_topology(n)), " +
			"    product_lebesgue(n), " +
			"    λx:(num → real). f(vec_add(real_add, matrix_act⟨n⟩(real_add, real_mul, M, x), a))) ∧ " +
			"|determinant(real_ring, n, M)| * " +
			"measure_integral({x:num → real | vec⟨n⟩(real_of_num(0), x)}, " +
			"    borel_sets(euclidean_topology(n)), " +
			"    product_lebesgue(n), " +
			"    λx:(num → real). f(vec_add(real_add, matrix_act⟨n⟩(real_add, real_mul, M, x), a))) = " +
			"measure_integral({x:num → real | vec⟨n⟩(real_of_num(0), x)}, " +
			"    borel_sets(euclidean_topology(n)), " +
			"    product_lebesgue(n), " +
			"    λx:(num → real). f(x))",
	},
		"P19 · §4 · Schanuel/TensorHeight/Plane. Prove translations, positive dilations "+
			"and reflections coordinate by coordinate. Use Fubini for shears and permutations. "+
			"Reduce by elementary row operations, keeping the determinant factor at each step."),
})}

var PlanePolar = planePolarThm{family.Add(registry.ProofEntry{
	Name: "PlanePolar",
	Key:  "prop_1a8c58b0a74acd73",
	Reading: "The planar polar-coordinate formula for " +
		"radial kernels and angular weights has area factor r.",
	Deps: []registry.EntryLike{
		FiniteProductLebesgue,
		LinearChange,
		real_trigonometry.SinDerivative,
		real_trigonometry.CosDerivative,
		real_trigonometry.SinSquareAddCosSquare,
		integral_convergence.DominatedConvergence,
	},
	Build: family.Card(Statement{
		Binders: "∀f:((num → real) → real).",
		Hypotheses: []string{
			"real_integrable({x:num → real | vec⟨2⟩(real_of_num(0), x)}, " +
				"    borel_sets(euclidean_topology(2)), " +
				"    product_lebesgue(2), " +
				"    λx:(num → real). f(x))",
		},
		Conclusion: "measure_integral({x:num → real | vec⟨2⟩(real_of_num(0), x)}, " +
			"    borel_sets(euclidean_topology(2)), " +
			"    product_lebesgue(2), " +
			"    λx:(num → real). f(x)) = " +
			"lebesgue_integral(λr:real. " +
			"        COND(&0 < r, " +
			"            r * " +
			"            lebesgue_integral( " +
			"                λa:real. COND(&0 ≤ a ∧ a ≤ &2 * π, f(λi:num. r * polar_direction(a, i)), &0)), " +
			"            &0))",
	},
		"P25 · §4 · Schanuel/TensorHeight/Plane. Partition bounded annuli into sectors. Rotation "+
			"invariance gives their angular proportions and disk areas give radial increments. "+
			"Remove the null origin and cut ray, then pass to the limit in the truncations."),
})}
