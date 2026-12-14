package number_field_lattice

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field_trace"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/different"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/discriminant"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/lattice_determinant"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_places"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/ring_of_integers"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/separable_trace_norm"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/trace_dual"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ideal_factorization"
	"github.com/euc-ai/xugo/library/proofs/measure/product_coordinates"
	"github.com/euc-ai/xugo/library/proofs/measure/product_measure"
	"github.com/euc-ai/xugo/library/registry"
)

var TraceIdealDual = traceIdealDualThm{family.Add(registry.ProofEntry{
	Name: "TraceIdealDual",
	Key:  "prop_3bb39736fb5eec5c",
	Reading: "For each nonzero fractional ideal I, its trace dual is invertible " +
		"and equals 𝒪_K* I⁻¹. Trace duality induces an involution on ideal classes.",
	Deps: []registry.EntryLike{
		number_field_places.Places,
		ring_of_integers.TraceDualFull,
		ideal_factorization.FractionalIdealInvertibleIffBounded,
		trace_dual.TraceDualDef,
		different.DifferentDef,
		trace_dual.CodifferentBoundedFractionalIdeal,
		trace_dual.CodifferentInvertible,
		trace_dual.TraceDualTestIdealInvertible,
		different.CodifferentStructure,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(complex). ∀I:set(complex).",
		Hypotheses: []string{
			"nf_host(K)",
			"invertible_fractional(field_ring(K), nf_integers(K).carrier, I)",
		},
		Conclusion: "invertible_fractional(field_ring(K), nf_integers(K).carrier, nf_dual(K, I)) ∧ " +
			"nf_dual(K, I) = " +
			"fractional_mul(field_ring(K), " +
			"    nf_integers(K).carrier, " +
			"    nf_dual(K, nf_integers(K).carrier), " +
			"    fractional_inverse(field_ring(K), nf_integers(K).carrier, I)) ∧ " +
			"nf_dual(K, nf_dual(K, I)) = I ∧ " +
			"(∀J:set(complex). " +
			"    J ∈ ideal_class(field_ring(K), nf_integers(K).carrier, I) ⇒ " +
			"    nf_dual(K, J) ∈ ideal_class(field_ring(K), nf_integers(K).carrier, nf_dual(K, I)))",
	},
		"Z11 · §1 · Arith/Geometry/Lattice. Use the codifferent description "+
			"to rewrite Tr(xI) ⊆ ℤ as xI ⊆ 𝒪_K*. Multiply by I⁻¹. Invertibility "+
			"gives biduality and the inverse scaling rule for principal multiples."),
})}

var TraceDeterminant = traceDeterminantThm{family.Add(registry.ProofEntry{
	Name: "TraceDeterminant",
	Key:  "prop_84a802e6811a96c0",
	Reading: "The integral trace matrix is nonsingular with basis-independent " +
		"determinant, and [𝒪_K*:𝒪_K] equals the absolute discriminant.",
	Deps: []registry.EntryLike{
		number_field_places.Places,
		TraceIdealDual,
		lattice_determinant.LatticeIndexEqAbsDet,
		field_trace.CharZeroTraceNondegenerate,
		discriminant.IntegerFieldDiscriminantDef,
		discriminant.DiscriminantBasisChange,
		discriminant.DiscriminantNonzero,
		discriminant.IntegralBasisDiscriminantIndependent,
		different.CodifferentIndexDiscriminant,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(complex). ∀b:(num → complex).",
		Hypotheses: []string{
			"nf_host(K)",
			"integral_basis(field_ring(K), nf_degree(K), b)",
		},
		Conclusion: "basis_discriminant(K, nf_degree(K), b) = " +
			"integer_map(field_ring(K), integer_field_discriminant(K)) ∧ " +
			"&0 < nf_discriminant(K) ∧ " +
			"real_of_num( " +
			"    card(left_cosets(K.add, nf_dual(K, nf_integers(K).carrier), nf_integers(K).carrier))) = " +
			"nf_discriminant(K)",
	},
		"Z12 · §1 · Arith/Geometry/Lattice. Use nondegeneracy of trace in "+
			"characteristic zero. An integral basis change has determinant squared one. The "+
			"dual basis gives the inclusion matrix, so the lattice index is the absolute "+
			"determinant. Keep the factors of two for the later real-coordinate calculation."),
})}

var DiscriminantRamification = discriminantRamificationThm{family.Add(registry.ProofEntry{
	Name: "DiscriminantRamification",
	Key:  "prop_b8e38714c3f8b8ff",
	Reading: "Every rational prime outside the integral discriminant " +
		"is unramified. The exceptional primes form a finite set.",
	Deps: []registry.EntryLike{
		TraceDeterminant,
		number_field_places.RelativePrimeSplitting,
		separable_trace_norm.TraceNormEmbeddings,
		field_trace.FieldTraceFromBasis,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(complex). ∀p:num.",
		Hypotheses: []string{
			"nf_host(K)",
			"nat_prime(p)",
			"¬(int_of_num(p) ∣ integer_field_discriminant(K))",
		},
		Conclusion: "nf_unramified(K, p) ∧ finite({q:num | nat_prime(q) ∧ ¬nf_unramified(K, q)})",
	},
		"N25 · §1 · Arith/Geometry/Lattice. Reduce the trace pairing and multiplication matrices "+
			"modulo p. A component with e > 1 would contain a nonzero nilpotent. Its product with "+
			"every element is nilpotent and has trace zero, contradicting nondegeneracy."),
})}

var MinkowskiLattice = minkowskiLatticeThm{family.Add(registry.ProofEntry{
	Name: "MinkowskiLattice",
	Key:  "prop_c69b51a21b211b9e",
	Reading: "An ideal gives a full Minkowski lattice in the real and paired complex " +
		"coordinates. Its trace dual has reciprocal covolume for the self-dual measure.",
	Deps: []registry.EntryLike{
		number_field_places.Places,
		TraceIdealDual,
		TraceDeterminant,
		separable_trace_norm.TraceNormEmbeddings,
		ring_of_integers.IntegralBasisExists,
		ring_of_integers.TraceDualFull,
		lattice_determinant.LatticeIndexEqAbsDet,
		trace_dual.TraceDualDef,
		different.DifferentDef,
		discriminant.IntegerFieldDiscriminantDef,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(complex). ∀I:set(complex).",
		Hypotheses: []string{
			"nf_host(K)",
			"invertible_fractional(field_ring(K), nf_integers(K).carrier, I)",
		},
		Conclusion: "&0 < nf_volume(K, I) ∧ " +
			"nf_volume(K, I) * nf_volume(K, nf_dual(K, I)) = &1 ∧ " +
			"(∃b:(num → complex). " +
			"    indexed_module_basis(restrict_ring(field_ring(K), integer_image(field_ring(K))), " +
			"        restrict_module(regular_module(field_ring(K)), I), " +
			"        nf_degree(K), " +
			"        b) ∧ " +
			"    (∀u:(num → complex → complex). " +
			"        image(u, {i:num | i < nf_degree(K)}) = nf_embeddings(K) ⇒ " +
			"        |determinant(complex_ring, nf_degree(K), λi:num. λj:num. u(i, b(j)))| = nf_volume(K, I)))",
	},
		"Z02 · §1 · Arith/Geometry/Lattice. Pass from the trace matrix to the "+
			"embedding matrix. The ordinary real covolume is 2^(−r₂)√∣disc K∣ N(I) and "+
			"the dual is 𝔇⁻¹I⁻¹. The self-dual measure multiplies ordinary volume by 2^r₂."),
})}

var ConvexBody = convexBodyThm{family.Add(registry.ProofEntry{
	Name: "ConvexBody",
	Key:  "prop_49b7021959e9dbc3",
	Reading: "A centrally symmetric convex body of volume greater than " +
		"2^d times the lattice covolume contains a nonzero lattice point. " +
		"In particular, embedding boxes give simultaneous size bounds.",
	Deps: []registry.EntryLike{
		MinkowskiLattice,
		product_coordinates.LinearChange,
		product_measure.ProductIntegral,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(complex). ∀I:set(complex). ∀r:((complex → complex) → real).",
		Hypotheses: []string{
			"nf_host(K)",
			"invertible_fractional(field_ring(K), nf_integers(K).carrier, I)",
			"∀u:(complex → complex). u ∈ nf_arch(K) ⇒ &0 < r(u)",
			"nf_volume(K, I) * &2 ^ nf_degree(K) < " +
				"real_product(nf_arch(K), " +
				"    λu:(complex → complex). COND(nf_mult(u) = 1, &2 * r(u), &2 * π * r(u) ^ 2))",
		},
		Conclusion: "(∃x:complex. " +
			"    x ∈ I ∧ x ≠ &0 ∧ (∀u:(complex → complex). u ∈ nf_arch(K) ⇒ |u(x)| ≤ r(u))) ∧ " +
			"(∀n:num. ∀M:(num → num → real). ∀B:set(num → real). " +
			"    determinant(real_ring, n, M) ≠ &0 ∧ " +
			"    B ∈ borel_sets(euclidean_topology(n)) ∧ " +
			"    convex(B) ∧ " +
			"    (∀x:(num → real). x ∈ B ⇒ (λj:num. -x(j)) ∈ B) ∧ " +
			"    extended_of_real(real_of_num(2) ^ n * |determinant(real_ring, n, M)|) < " +
			"    product_lebesgue(n, B) ⇒ " +
			"    ∃k:(num → int). ∃x:(num → real). " +
			"        x ∈ B ∧ " +
			"        x ≠ (λj:num. real_of_num(0)) ∧ " +
			"        (∀i:num. i < n ⇒ x(i) = real_sum({j:num | j < n}, λj:num. M(i, j) * real_of_int(k(j)))))",
	},
		"Z03 · §3 · Arith/Gauge/Minkowski. Partition half the body by translates of a "+
			"fundamental domain. Overlap gives two points whose nonzero difference is a "+
			"lattice vector in the full body. Count each complex place as two real dimensions."),
})}
