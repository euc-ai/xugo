// riesz.go — the Riesz spectral idempotent around the unit circle and its
// Hermitian orthogonalization.

package cauchy_integral

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_matrix"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_topology"
	"github.com/euc-ai/xugo/library/proofs/complex/path_integral"
	"github.com/euc-ai/xugo/library/proofs/topology/continuous"
	"github.com/euc-ai/xugo/library/proofs/topology/product_topology"
	"github.com/euc-ai/xugo/library/proofs/vector/determinant"
	"github.com/euc-ai/xugo/library/registry"
)

// RieszIdempotentDef — `riesz_idempotent(r, C)`: the contour integral
// (1 / 2πi) ∮_{|z|=1} (z·I_r − C)⁻¹ dz evaluated entrywise via the cofactor
// inverse, padded with zeros outside the r × r block.
var RieszIdempotentDef = rieszIdempotentDefThm{family.Define(registry.DefEntry{
	Name:  "RieszIdempotentDef",
	Key:   "prop_4748ea94220cae1",
	Const: "riesz_idempotent",
	Type:  "num → (num → num → complex) → num → num → complex",
	Equations: []string{
		"∀r:num. ∀C:(num → num → complex). ∀i j:num. " +
			"    riesz_idempotent(r, C, i, j) = " +
			"    COND(i < r ∧ j < r, " +
			"        «circleInt»(λz:complex. matrix_inverse(complex_field_ops, r, «pencil»(r, C, z), i, j), " +
			"            complex_of_real(&0), " +
			"            &1) / " +
			"        (&(&2 * pi) * complex_i), " +
			"        complex_of_real(&0))",
	},
	Reading: "When C has no eigenvalue on the unit circle, the resolvent (z·I_r − " +
		"C)⁻¹ is holomorphic on a neighbourhood of the circle and the integral defines " +
		"the spectral idempotent onto the generalized eigenspaces inside the open unit " +
		"disc. Only the r × r block of C is read; at r = 0 every entry is zero.",
})}

// RieszOrthogonalProjectionDef — `riesz_orthogonal_projection(r, C)`: the
// Hermitian orthogonal projection E(E*E + (I_r − E)*(I_r − E))⁻¹E* onto the
// range of E = riesz_idempotent(r, C).
var RieszOrthogonalProjectionDef = rieszOrthogonalProjectionDefThm{family.Define(registry.DefEntry{
	Name:  "RieszOrthogonalProjectionDef",
	Key:   "prop_3646d616db6ecc1a",
	Deps:  []registry.EntryLike{RieszIdempotentDef},
	Const: "riesz_orthogonal_projection",
	Type:  "num → (num → num → complex) → num → num → complex",
	Equations: []string{
		"∀r:num. ∀C:(num → num → complex). " +
			"    riesz_orthogonal_projection(r, C) = " +
			"    matrix_product(complex_ring, " +
			"        r, " +
			"        riesz_idempotent(r, C), " +
			"        matrix_product(complex_ring, " +
			"            r, " +
			"            matrix_inverse(complex_field_ops, " +
			"                r, " +
			"                λi:num. λj:num. " +
			"                    matrix_product(complex_ring, " +
			"                        r, " +
			"                        complex_matrix_adjoint(riesz_idempotent(r, C)), " +
			"                        riesz_idempotent(r, C), " +
			"                        i, " +
			"                        j) + " +
			"                    matrix_product(complex_ring, " +
			"                        r, " +
			"                        complex_matrix_adjoint(matrix_sub(complex_ring, " +
			"                                matrix_identity(complex_ring, r), " +
			"                                riesz_idempotent(r, C))), " +
			"                        matrix_sub(complex_ring, " +
			"                            matrix_identity(complex_ring, r), " +
			"                            riesz_idempotent(r, C)), " +
			"                        i, " +
			"                        j)), " +
			"            complex_matrix_adjoint(riesz_idempotent(r, C))))",
	},
	Reading: "For any idempotent E, H = E*E + (I − E)*(I − E) is strictly positive definite " +
		"Hermitian and satisfies HE = E*E, so E H⁻¹ E* is the Hermitian orthogonal projection " +
		"with the same range as E. Because E vanishes outside the r × r block, so does the result.",
})}

// RieszIdempotentCommutes — when C has no eigenvalue on the unit circle, the
// Riesz contour integral is an idempotent commuting with C, its
// orthogonalization is a Hermitian projection with the same range, and C has
// spectrum strictly inside the unit disc on ran(E) and outside the closed unit
// disc on ker(E).
var RieszIdempotentCommutes = rieszIdempotentCommutesThm{family.Add(registry.ProofEntry{
	Name: "RieszIdempotentCommutes",
	Key:  "prop_c6eb60d5779515",
	Deps: []registry.EntryLike{
		complex_matrix.HermitianPositiveInverse,
		determinant.MatrixInverse,
		CauchyConvex,
		CircleWindingInside,
		CauchyIntegralFormula,
		path_integral.CircleIntegralAdd,
		path_integral.CircleIntegralScale,
		path_integral.CircleIntegralCongruence,
		path_integral.TwoPiINonzero,
		finite_sum.ModuleSumSwap,
	},
	Build: family.Card(Statement{
		Binders: "∀r:num. ∀C:(num → num → complex).",
		Hypotheses: []string{
			"∀z:complex. |z| = &1 ⇒ determinant(complex_ring, r, «pencil»(r, C, z)) ≠ complex_of_real(&0)",
		},
		Conclusion: "matrix_over(complex_ring, r, riesz_idempotent(r, C)) ∧ " +
			"matrix_product(complex_ring, r, riesz_idempotent(r, C), riesz_idempotent(r, C)) = " +
			"riesz_idempotent(r, C) ∧ " +
			"(∀i j:num. " +
			"    i < r ∧ j < r ⇒ " +
			"    matrix_product(complex_ring, r, C, riesz_idempotent(r, C), i, j) = " +
			"    matrix_product(complex_ring, r, riesz_idempotent(r, C), C, i, j)) ∧ " +
			"matrix_over(complex_ring, r, riesz_orthogonal_projection(r, C)) ∧ " +
			"complex_matrix_adjoint(riesz_orthogonal_projection(r, C)) = riesz_orthogonal_projection(r, C) ∧ " +
			"matrix_product(complex_ring, " +
			"    r, " +
			"    riesz_orthogonal_projection(r, C), " +
			"    riesz_orthogonal_projection(r, C)) = " +
			"riesz_orthogonal_projection(r, C) ∧ " +
			"matrix_product(complex_ring, r, riesz_orthogonal_projection(r, C), riesz_idempotent(r, C)) = " +
			"riesz_idempotent(r, C) ∧ " +
			"matrix_product(complex_ring, r, riesz_idempotent(r, C), riesz_orthogonal_projection(r, C)) = " +
			"riesz_orthogonal_projection(r, C) ∧ " +
			"(∀z:complex. ∀v:(num → complex). " +
			"    &1 ≤ |z| ∧ " +
			"    (∀i:num. " +
			"        i < r ⇒ " +
			"        module_sum(complex_add, " +
			"            complex_of_real(&0), " +
			"            {j:num | j < r}, " +
			"            λj:num. riesz_idempotent(r, C, i, j) * v(j)) = " +
			"        v(i)) ∧ " +
			"    (∀i:num. " +
			"        i < r ⇒ " +
			"        module_sum(complex_add, complex_of_real(&0), {j:num | j < r}, λj:num. C(i, j) * v(j)) = " +
			"        z * v(i)) ⇒ " +
			"    ∀i:num. i < r ⇒ v(i) = complex_of_real(&0)) ∧ " +
			"(∀z:complex. ∀v:(num → complex). " +
			"    |z| ≤ &1 ∧ " +
			"    (∀i:num. " +
			"        i < r ⇒ " +
			"        module_sum(complex_add, " +
			"            complex_of_real(&0), " +
			"            {j:num | j < r}, " +
			"            λj:num. riesz_idempotent(r, C, i, j) * v(j)) = " +
			"        complex_of_real(&0)) ∧ " +
			"    (∀i:num. " +
			"        i < r ⇒ " +
			"        module_sum(complex_add, complex_of_real(&0), {j:num | j < r}, λj:num. C(i, j) * v(j)) = " +
			"        z * v(i)) ⇒ " +
			"    ∀i:num. i < r ⇒ v(i) = complex_of_real(&0))",
	},
		"Let R(z) = (z·I_r − C)⁻¹ (determinant.MatrixInverse). Since C commutes with z·I_r − C, it "+
			"commutes with R(z) on |z| = 1, and linearity of the circle integral (CircleIntegralAdd, "+
			"CircleIntegralScale) gives C·E = E·C on the r × r block. Because det(z·I_r − C) is a "+
			"polynomial nonzero on |z| = 1, R(z) is holomorphic on an annulus about |z| = 1; deforming the "+
			"second factor of E² to a slightly larger circle |w| = 1 + ε and substituting the resolvent "+
			"identity R(z)R(w) = (w − z)⁻¹(R(z) − R(w)) integrates to E by CircleWindingInside and "+
			"CauchyConvex, proving E² = E. For H = E*E + (I − E)*(I − E), HermitianPositiveInverse gives a "+
			"Hermitian inverse H⁻¹; since E² = E forces HE = E*E, we have H⁻¹E*E = E and E*EH⁻¹ = E*, so Q "+
			"= E H⁻¹ E* satisfies Q* = Q, Q² = Q, QE = E and EQ = Q. Finally, if Cv = zv with |z| ≠ 1 then "+
			"R(w)v = (w − z)⁻¹v on |w| = 1, so Ev equals v when |z| < 1 (CircleWindingInside) and 0 when "+
			"|z| > 1 (CauchyConvex); when |z| = 1 invertibility of z·I_r − C already forces v = 0."),
	Reading: "The matrix C need not vanish outside the r × r block: only its leading r × r entries " +
		"enter the pencil, and commutation with E is stated on that block. The pair QE = E and EQ = Q " +
		"asserts that the Hermitian projection Q and the spectral idempotent E have the same range.",
})}

// RieszIdempotentContinuous — for a continuous family of complex matrices with
// no eigenvalue on the unit circle, the entries of both the Riesz idempotent
// and its Hermitian orthogonalization vary continuously.
var RieszIdempotentContinuous = rieszIdempotentContinuousThm{family.Add(registry.ProofEntry{
	Name: "RieszIdempotentContinuous",
	Key:  "prop_3dcae3d2d61c81e0",
	Deps: []registry.EntryLike{
		complex_matrix.HermitianPositiveInverse,
		complex_topology.CircleCompact,
		complex_topology.ContinuousComplexAdd,
		complex_topology.ContinuousComplexMul,
		complex_topology.ContinuousComplexInv,
		complex_topology.ContinuousComplexSum,
		complex_topology.ContinuousComplexProduct,
		complex_topology.ContinuousAtConj,
		complex_topology.ContinuousOnIffMap,
		path_integral.CircleIntegralAdd,
		path_integral.CircleIntegralScale,
		path_integral.CircleIntegralBound,
		path_integral.TwoPiINonzero,
		product_topology.TubeLemma,
		continuous.Compose,
		continuous.Constant,
	},
	Build: family.Card(Statement{
		Binders: "∀T:set(set(A)). ∀r:num. ∀C:(A → num → num → complex). ∀i j:num.",
		Hypotheses: []string{
			"is_topology(T)",
			"∀a b:num. a < r ∧ b < r ⇒ continuous_map(T, complex_topology, λx:A. C(x, a, b))",
			"∀x:A. ∀z:complex. " +
				"    x ∈ ⋃T ∧ |z| = &1 ⇒ determinant(complex_ring, r, «pencil»(r, C(x), z)) ≠ complex_of_real(&0)",
		},
		Conclusion: "continuous_map(T, complex_topology, λx:A. riesz_idempotent(r, C(x), i, j)) ∧ " +
			"continuous_map(T, complex_topology, λx:A. riesz_orthogonal_projection(r, C(x), i, j))",
	},
		"Outside i < r ∧ j < r both entries are identically zero and continuous by "+
			"continuous.Constant. Inside the block, the cofactor inverse R(x, z) = (z·I_r − C(x))⁻¹ is "+
			"continuous on T × S¹ from the Leibniz determinant and adjugate formulas "+
			"(ContinuousComplexSum, ContinuousComplexProduct, ContinuousComplexMul, ContinuousComplexInv). "+
			"At a fixed x₀ ∈ ⋃T and ε > 0, compactness of the unit circle (CircleCompact, TubeLemma) gives "+
			"a neighbourhood U of x₀ on which |R(x, z)_{ij} − R(x₀, z)_{ij}| < ε uniformly for |z| = 1; "+
			"CircleIntegralAdd, CircleIntegralScale and CircleIntegralBound then bound |E(x)_{ij} − "+
			"E(x₀)_{ij}| ≤ ε, making each entry of E continuous. Hence H(x) = E(x)*E(x) + (I − E(x))*(I − "+
			"E(x)) has continuous entries (ContinuousAtConj, ContinuousOnIffMap, continuous.Compose) and "+
			"nowhere-vanishing determinant (HermitianPositiveInverse), so the cofactor inverse H(x)⁻¹ and "+
			"the product E(x) H(x)⁻¹ E(x)* have continuous entries on T."),
	Reading: "No compactness or separation axiom on T is needed; only " +
		"compactness of the unit circle enters through the tube lemma.",
})}
