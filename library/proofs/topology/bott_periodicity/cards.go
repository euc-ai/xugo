package bott_periodicity

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/analysis/torus_fourier"
	"github.com/euc-ai/xugo/library/proofs/complex/cauchy_integral"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_topology"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_div_mod"
	"github.com/euc-ai/xugo/library/proofs/topology/compact"
	"github.com/euc-ai/xugo/library/proofs/topology/compactification"
	"github.com/euc-ai/xugo/library/proofs/topology/continuous"
	"github.com/euc-ai/xugo/library/proofs/topology/k_compact_support"
	"github.com/euc-ai/xugo/library/proofs/topology/product_topology"
	"github.com/euc-ai/xugo/library/proofs/topology/projection_bundle"
	"github.com/euc-ai/xugo/library/proofs/topology/real_valued"
	"github.com/euc-ai/xugo/library/proofs/topology/separation"
	"github.com/euc-ai/xugo/library/proofs/vector/determinant"
	"github.com/euc-ai/xugo/library/registry"
)

var CompactInverse = compactInverseThm{family.Add(registry.ProofEntry{
	Name: "CompactInverse",
	Key:  "prop_e0ff97f359dff243",
	Deps: []registry.EntryLike{k_compact_support.CompactComparison},
	Build: family.Card(Statement{
		Binders: "∀T:set(set(A)). ∀a:set(virtual_bundle(A)). ∀b:set(relative_triple(A)).",
		Hypotheses: []string{
			"is_topology(T)",
			"compact_in(T, ⋃T)",
			"hausdorff(T)",
			"a ∈ (k_ring(T)).carrier",
			"b ∈ (kc_group(T)).carrier",
		},
		Conclusion: "kc_to_k(T, k_to_kc(T, a)) = a ∧ k_to_kc(T, kc_to_k(T, b)) = b",
	},
		"On a compact base the straight-line homotopy from the triple map to zero "+
			"has compact support; stable virtual differences give the inverse comparison."),
})}

var BottTriple = bottTripleThm{family.Add(registry.ProofEntry{
	Name: "BottTriple",
	Key:  "prop_c3c5addf60d44b50",
	Deps: []registry.EntryLike{
		projection_bundle.TrivialBundle,
		continuous.Identity,
		continuous.Constant,
		finite_sum.ModuleSumAtOneIndex,
		compact.FiniteCompact,
	},
	Build: family.Card("kc_supported_in(complex_topology, {complex_of_real(&0)}, bott_triple)",
		"Multiplication by z is invertible away from zero, with inverse multiplication by its "+
			"reciprocal. Both projections are the trivial line (TrivialBundle); the map's one entry is z "+
			"itself and the others are zero (continuous.Identity, continuous.Constant), its products with "+
			"the projections have one term (ModuleSumAtOneIndex), and {0} is compact (FiniteCompact)."),
})}

var ClutchingTriple = clutchingTripleThm{family.Add(registry.ProofEntry{
	Name: "ClutchingTriple",
	Key:  "prop_5793ca8cb6de176c",
	Deps: []registry.EntryLike{
		projection_bundle.TrivialBundle,
		complex_topology.ContinuousComplexMul,
		continuous.Compose,
		product_topology.PairedContinuousIff,
		product_topology.CompactProduct,
		complex_topology.CircleCompact,
		real_valued.ContinuousCompactMaximum,
		compact.FiniteCompact,
		complex_topology.ContinuousComplexInv,
		complex_topology.ModulusContinuous,
		compact.CompactInSubtopology,
	},
	Build: family.Card(Statement{
		Binders: "∀T:set(set(A)). ∀r:num. ∀g:(A → complex → num → num → complex).",
		Hypotheses: []string{
			"is_topology(T)",
			"compact_in(T, ⋃T)",
			"bott_clutching(T, r, g)",
		},
		Conclusion: "kc_supported_in(product_topology(T, complex_topology), " +
			"    set_cross(⋃T, {complex_of_real(&0)}), " +
			"    bott_clutching_triple(T, r, g))",
	},
		"Radial multiplication extends the clutching map continuously across zero, uniformly on the "+
			"compact base and circle; it is invertible at every nonzero radius. The projections are trivial "+
			"(TrivialBundle). Away from zero the map is |z| times g at (x, z/|z|), continuous by composition "+
			"(ContinuousComplexMul, continuous.Compose, product_topology.PairedContinuousIff); g is bounded "+
			"on the compact base times the circle (CompactProduct, CircleCompact, "+
			"real_valued.ContinuousCompactMaximum), so the map tends to zero at z = 0. The support ⋃T × {0} "+
			"is compact (CompactProduct, FiniteCompact). z/|z| is continuous off zero (ContinuousComplexInv, "+
			"ModulusContinuous); the bound on |g| is the maximum of |g| (ContinuousCompactMaximum) on the "+
			"product of the base and the circle, a compact space (CompactInSubtopology, CompactProduct)."),
})}

var LaurentApproximation = laurentApproximationThm{family.Add(registry.ProofEntry{
	Name: "LaurentApproximation",
	Key:  "prop_26fb948aa8db778f",
	Deps: []registry.EntryLike{
		ClutchingTriple,
		torus_fourier.TrigonometricApproximation,
		product_topology.TubeLemma,
		complex_topology.CircleCompact,
		compact.CompactPointwiseSubcover,
		separation.CompactHausdorffNormal,
		separation.NormalShrink,
		real_valued.Urysohn,
		real_valued.ContinuousRealSum,
		real_valued.ContinuousRealDiv,
		real_valued.ContinuousCompactMaximum,
	},
	Build: family.Card(Statement{
		Binders: "∀T:set(set(A)). ∀r:num. ∀g:(A → complex → num → num → complex).",
		Hypotheses: []string{
			"is_topology(T)",
			"compact_in(T, ⋃T)",
			"hausdorff(T)",
			"bott_clutching(T, r, g)",
		},
		Conclusion: "∃p:(A → complex → num → num → complex). " +
			"    bott_laurent_matrix(T, r, p) ∧ " +
			"    bott_clutching(T, r, p) ∧ " +
			"    kc_triple_homotopic(product_topology(T, complex_topology), " +
			"        bott_clutching_triple(T, r, g), " +
			"        bott_clutching_triple(T, r, p))",
	},
		"Use the tube lemma on compact X × S¹ (TubeLemma, CircleCompact) and compactness of X "+
			"(CompactPointwiseSubcover) to cover X by finitely many open sets U_m with sample points "+
			"x_m ∈ U_m on which g(x, z) varies by less than ε/2 uniformly over z ∈ S¹. At each sample "+
			"point x_m, apply torus_fourier.TrigonometricApproximation in one variable to each entry z "+
			"↦ g(x_m, z, i, j) to obtain a Laurent polynomial p_m(z) within ε/2 on S¹. Build a finite "+
			"continuous partition of unity {φ_m} subordinate to {U_m} on the compact Hausdorff (hence "+
			"normal) base X (CompactHausdorffNormal, NormalShrink, Urysohn, ContinuousRealSum, "+
			"ContinuousRealDiv), and combine them into p(x, z) = ∑ φ_m(x) p_m(z), a bott_laurent_matrix "+
			"uniformly within ε of g. Choosing ε below the reciprocal of the uniform inverse bound of g "+
			"(ContinuousCompactMaximum) keeps the straight-line interpolation invertible on S¹, and "+
			"radial extension (ClutchingTriple) gives a homotopy supported at zero."),
})}

var ClutchingRepresentation = clutchingRepresentationThm{family.Add(registry.ProofEntry{
	Name: "ClutchingRepresentation",
	Key:  "prop_d97fdc034fefd879",
	Deps: []registry.EntryLike{projection_bundle.HomotopicPullbacks},
	Build: family.Card(Statement{
		Binders: "∀T:set(set(A)). ∀a:set(relative_triple(prod(A, complex))).",
		Hypotheses: []string{
			"is_topology(T)",
			"compact_in(T, ⋃T)",
			"hausdorff(T)",
			"a ∈ (kc_group(product_topology(T, complex_topology))).carrier",
		},
		Conclusion: "∃r:num. ∃g:(A → complex → num → num → complex). " +
			"    bott_clutching(T, r, g) ∧ " +
			"    a = kc_class(product_topology(T, complex_topology), bott_clutching_triple(T, r, g))",
	},
		"Compress compact singular support into a disk. Both bundles on the disk retract to bundles on "+
			"X; add complements and use their isomorphism on the boundary to obtain trivial clutching data."),
})}

var BottHomomorphism = bottHomomorphismThm{family.Add(registry.ProofEntry{
	Name: "BottHomomorphism",
	Key:  "prop_d7076c5d7eeea8f6",
	Deps: []registry.EntryLike{CompactInverse, BottTriple, k_compact_support.ExternalAdditive},
	Build: family.Card(Statement{
		Binders:    "∀T:set(set(A)).",
		Hypotheses: []string{"is_topology(T)", "compact_in(T, ⋃T)", "hausdorff(T)"},
		Conclusion: "group_homomorphism(additive_group(k_ring(T)), " +
			"    kc_group(product_topology(T, complex_topology)), " +
			"    bott_map(T))",
	}, "The compact comparison and external product preserve addition."),
})}

var BottSurjective = bottSurjectiveThm{family.Add(registry.ProofEntry{
	Name: "BottSurjective",
	Key:  "prop_f9f6c73dbc6eeed",
	Deps: []registry.EntryLike{ClutchingRepresentation, LaurentClutchingFormula, BottHomomorphism},
	Build: family.Card(Statement{
		Binders:    "∀T:set(set(A)).",
		Hypotheses: []string{"is_topology(T)", "compact_in(T, ⋃T)", "hausdorff(T)"},
		Conclusion: "image(bott_map(T), (k_ring(T)).carrier) = " +
			"(kc_group(product_topology(T, complex_topology))).carrier",
	},
		"Represent the class by a clutching matrix and approximate it by Laurent "+
			"polynomials. Clear negative powers, add a small highest monomial to make the "+
			"polynomial monic, and linearize. Its spectral subbundles inside and outside "+
			"the circle express the class as a virtual bundle times the chosen Bott class."),
})}

var BottInjective = bottInjectiveThm{family.Add(registry.ProofEntry{
	Name: "BottInjective",
	Key:  "prop_d002649a44b940a1",
	Deps: []registry.EntryLike{InverseBottNormalization, BottHomomorphism},
	Build: family.Card(Statement{
		Binders:    "∀T:set(set(A)).",
		Hypotheses: []string{"is_topology(T)", "compact_in(T, ⋃T)", "hausdorff(T)"},
		Conclusion: "injective_on((k_ring(T)).carrier, bott_map(T))",
	},
		"The finite polynomial-quotient construction gives a virtual bundle for each clutching "+
			"class. Stabilization, polynomial linearization and spectral splitting make it independent "+
			"of all choices; applied to the z representative it returns the original virtual bundle."),
})}

var BottPeriodicity = bottPeriodicityThm{family.Add(registry.ProofEntry{
	Name: "BottPeriodicity",
	Key:  "prop_480fcb01c9c81d8e",
	Deps: []registry.EntryLike{BottSurjective, BottInjective, BottHomomorphism},
	Build: family.Card(Statement{
		Binders:    "∀T:set(set(A)).",
		Hypotheses: []string{"is_topology(T)", "compact_in(T, ⋃T)", "hausdorff(T)"},
		Conclusion: "group_isomorphism(additive_group(k_ring(T)), " +
			"    kc_group(product_topology(T, complex_topology)), " +
			"    bott_map(T))",
	}, "The Bott product is an isomorphism for every compact Hausdorff parameter space."),
})}

var CompanionInsideBundle = companionInsideBundleThm{family.Add(registry.ProofEntry{
	Name: "CompanionInsideBundle",
	Key:  "prop_2aeb7610ab2c61b1",
	Deps: []registry.EntryLike{CompanionLinearLoop, InsideProjectionBundle},
	Build: family.Card(Statement{
		Binders: "∀T:set(set(A)). ∀r d:num. ∀a:(A → num → num → num → complex).",
		Hypotheses: []string{
			"is_topology(T)",
			"bott_polynomial_coefficients(T, r, d, a)",
			"bott_clutching(T, r, bott_polynomial_loop(T, r, d, a))",
		},
		Conclusion: "continuous_projection_bundle(T, " +
			"    bott_inside_projection(T, r * d, bott_companion(T, r, d, a)))",
	},
		"Companion linearization identifies the unit-circle resolvent with that of the polynomial. "+
			"The Riesz idempotent selects generalized eigenspaces inside the circle; its image has a "+
			"continuous Hermitian orthogonal projection. The invariant complementary spectral space need "+
			"not be the orthogonal complement. CompanionLinearLoop carries the clutching hypothesis to "+
			"the companion's linear loop, and InsideProjectionBundle gives the continuous projection."),
})}

// CompanionLinearLoop — the block companion of a monic matrix polynomial
// that is invertible on the circle has no eigenvalue on the circle.
var CompanionLinearLoop = companionLinearLoopThm{family.Add(registry.ProofEntry{
	Name: "CompanionLinearLoop",
	Key:  "prop_9853e7caf12bc0ca",
	Deps: []registry.EntryLike{
		complex_topology.ContinuousComplexAdd,
		complex_topology.ContinuousComplexMul,
		continuous.Compose,
		continuous.Constant,
		product_topology.FstContinuous,
		product_topology.SndContinuous,
		nat_div_mod.Division,
	},
	Build: family.Card(Statement{
		Binders: "∀T:set(set(A)). ∀r d:num. ∀a:(A → num → num → num → complex).",
		Hypotheses: []string{
			"is_topology(T)",
			"bott_polynomial_coefficients(T, r, d, a)",
			"bott_clutching(T, r, bott_polynomial_loop(T, r, d, a))",
		},
		Conclusion: "bott_clutching(T, r * d, bott_linear_loop(T, r * d, bott_companion(T, r, d, a)))",
	},
		"Block companion linearization. Read in blocks of size r, z·1 − C(x) has z on the "+
			"diagonal blocks, −1 below them and the coefficients a(x, k) in the last block "+
			"column; eliminating the blocks in turn leaves p(x, z) = z^d + Σ a(x, k) z^k, so an "+
			"inverse of p(x, z) gives one of z·1 − C(x) by back substitution on the block rows. "+
			"The entries are continuous on the base times the circle: z, the coefficients along "+
			"fst, and constants (ContinuousComplexAdd, ContinuousComplexMul, FstContinuous, "+
			"SndContinuous). The difference z − C(x, i, j) is read as z plus −1 times the entry."),
	Reading: "At d = 0 the companion has size zero and the conclusion is the empty " +
		"clutching function. The coefficients' continuity is read for the companion's " +
		"entries; the polynomial loop's own continuity holds only on the circle.",
})}

// InsideProjectionBundle — for a continuous matrix with no eigenvalue on
// the circle, the orthogonalized Riesz spectral projection onto the
// generalized eigenspaces inside the circle is a continuous projection bundle.
var InsideProjectionBundle = insideProjectionBundleThm{family.Add(registry.ProofEntry{
	Name: "InsideProjectionBundle",
	Key:  "prop_894e569a4dfa7eef",
	Deps: []registry.EntryLike{
		cauchy_integral.RieszIdempotentCommutes,
		cauchy_integral.RieszIdempotentContinuous,
		complex_topology.ContinuousComplexAdd,
		complex_topology.ContinuousComplexMul,
		continuous.Compose,
		continuous.Eq,
		product_topology.PairedContinuousIff,
		determinant.DeterminantMultiplicative,
		determinant.DeterminantIdentity,
	},
	Build: family.Card(Statement{
		Binders: "∀T:set(set(A)). ∀r:num. ∀C:(A → num → num → complex).",
		Hypotheses: []string{
			"is_topology(T)",
			"bott_clutching(T, r, bott_linear_loop(T, r, C))",
		},
		Conclusion: "continuous_projection_bundle(T, bott_inside_projection(T, r, C))",
	},
		"Restricting the clutching hypothesis bott_clutching(T, r, bott_linear_loop(T, r, C)) to the "+
			"slice z = 1 (PairedContinuousIff, continuous.Compose, ContinuousComplexAdd, "+
			"ContinuousComplexMul) shows that each entry x ↦ C(x, i, j) for i, j < r is continuous on T. At "+
			"each x ∈ ⋃T and |z| = 1, invertibility of z·I_r − C(x) gives det(z·I_r − C(x)) ≠ 0 "+
			"(DeterminantMultiplicative, DeterminantIdentity). Hence cauchy_integral.RieszIdempotentCommutes "+
			"makes riesz_orthogonal_projection(r, C(x)) a padded Hermitian idempotent matrix at every x ∈ "+
			"⋃T, and cauchy_integral.RieszIdempotentContinuous makes its entries continuous on T "+
			"(continuous.Eq), so bott_inside_projection(T, r, C) is a continuous projection bundle."),
	Reading: "The continuity of C is part of the hypothesis: the clutching " +
		"function's entries at z = 1 are δ_{ij} − C(x, i, j) on the base.",
})}

var PolynomializationExists = polynomializationExistsThm{family.Add(registry.ProofEntry{
	Name: "PolynomializationExists",
	Key:  "prop_ce2a0adeaa535bf5",
	Deps: []registry.EntryLike{LaurentApproximation},
	Build: family.Card(Statement{
		Binders: "∀T:set(set(A)). ∀r:num. ∀g:(A → complex → num → num → complex).",
		Hypotheses: []string{
			"is_topology(T)",
			"compact_in(T, ⋃T)",
			"hausdorff(T)",
			"bott_clutching(T, r, g)",
		},
		Conclusion: "∃N d:num. ∃c:real. ∃a:(A → num → num → num → complex). " +
			"    bott_polynomialization(T, r, g, N, d, c, a)",
	},
		"Choose a sufficiently close Laurent approximation, clear its negative powers, and add a "+
			"small highest scalar monomial. The common inverse bound preserves invertibility along the "+
			"straight interpolation; division by its positive leading scalar makes the polynomial monic."),
})}

var PolynomializationIndependent = polynomializationIndependentThm{family.Add(registry.ProofEntry{
	Name: "PolynomializationIndependent",
	Key:  "prop_e5a1d45334cb7459",
	Deps: []registry.EntryLike{CompanionInsideBundle},
	Build: family.Card(Statement{
		Binders: "∀T:set(set(A)). " +
			"∀r N d M e:num. " +
			"∀g:(A → complex → num → num → complex). " +
			"∀c b:real. " +
			"∀a q:(A → num → num → num → complex).",
		Hypotheses: []string{
			"is_topology(T)",
			"compact_in(T, ⋃T)",
			"hausdorff(T)",
			"bott_clutching(T, r, g)",
			"bott_polynomialization(T, r, g, N, d, c, a)",
			"bott_polynomialization(T, r, g, M, e, b, q)",
		},
		Conclusion: "k_class(T, " +
			"    mk_virtual(bott_inside_projection(T, r * d, bott_companion(T, r, d, a)), " +
			"        projection_trivial(T, N * r))) = " +
			"k_class(T, " +
			"    mk_virtual(bott_inside_projection(T, r * e, bott_companion(T, r, e, q)), " +
			"        projection_trivial(T, M * r)))",
	},
		"Polynomial continuation allows singular leading coefficients between monic endpoints, by "+
			"using the finite quotient for roots inside the circle. Multiplying by z adds one trivial "+
			"rank-r summand. Common Laurent powers and stabilization therefore cancel the correction terms."),
})}

var ClutchingIndexOnPolynomialization = clutchingIndexOnPolynomializationThm{family.Add(registry.ProofEntry{
	Name: "ClutchingIndexOnPolynomialization",
	Key:  "prop_ae92dd34e42624f1",
	Deps: []registry.EntryLike{PolynomializationExists, PolynomializationIndependent},
	Build: family.Card(Statement{
		Binders: "∀T:set(set(A)). " +
			"∀r N d:num. " +
			"∀g:(A → complex → num → num → complex). " +
			"∀c:real. " +
			"∀a:(A → num → num → num → complex).",
		Hypotheses: []string{
			"is_topology(T)",
			"compact_in(T, ⋃T)",
			"hausdorff(T)",
			"bott_clutching(T, r, g)",
			"bott_polynomialization(T, r, g, N, d, c, a)",
		},
		Conclusion: "bott_clutching_index(T, r, g) = " +
			"k_class(T, " +
			"    mk_virtual(bott_inside_projection(T, r * d, bott_companion(T, r, d, a)), " +
			"        projection_trivial(T, N * r)))",
	}, "Existence and polynomialization independence characterize the selected finite virtual bundle."),
})}

var RelativeClutchingIndex = relativeClutchingIndexThm{family.Add(registry.ProofEntry{
	Name: "RelativeClutchingIndex",
	Key:  "prop_b830283e3208329e",
	Deps: []registry.EntryLike{ClutchingIndexOnPolynomialization, k_compact_support.Equivalence},
	Build: family.Card(Statement{
		Binders: "∀T:set(set(A)). ∀r s:num. ∀g h:(A → complex → num → num → complex).",
		Hypotheses: []string{
			"is_topology(T)",
			"compact_in(T, ⋃T)",
			"hausdorff(T)",
			"bott_clutching(T, r, g)",
			"bott_clutching(T, s, h)",
			"kc_equivalent(product_topology(T, complex_topology), " +
				"    bott_clutching_triple(T, r, g), " +
				"    bott_clutching_triple(T, s, h))",
		},
		Conclusion: "bott_clutching_index(T, r, g) = bott_clutching_index(T, s, h)",
	},
		"Present each compactly supported triple on a disk using a common complement of "+
			"both bundles. Changes of disk frames multiply the boundary map by "+
			"disk-extendible gauges; continuation gives them zero correction. Stabilization, "+
			"direct sum, degenerate triples and uniformly supported homotopies preserve the "+
			"resulting virtual bundle, so it descends through the actual relative relation."),
})}

var LaurentClutchingFormula = laurentClutchingFormulaThm{family.Add(registry.ProofEntry{
	Name: "LaurentClutchingFormula",
	Key:  "prop_67c2857a7bfac489",
	Deps: []registry.EntryLike{ClutchingIndexOnPolynomialization},
	Build: family.Card(Statement{
		Binders: "∀T:set(set(A)). ∀r:num. ∀g:(A → complex → num → num → complex).",
		Hypotheses: []string{
			"is_topology(T)",
			"compact_in(T, ⋃T)",
			"hausdorff(T)",
			"bott_clutching(T, r, g)",
		},
		Conclusion: "kc_class(product_topology(T, complex_topology), bott_clutching_triple(T, r, g)) = " +
			"bott_map(T, bott_clutching_index(T, r, g))",
	},
		"Linearize the monic polynomial and split its pencil into inside and outside "+
			"spectral subbundles. The outside pencil contracts to an invertible map, while the "+
			"inside pencil contracts to z on its subbundle. Radial clutching of a product is "+
			"the sum, so removing the Laurent power subtracts N trivial rank-r Bott summands."),
})}

var InverseBottNormalization = inverseBottNormalizationThm{family.Add(registry.ProofEntry{
	Name: "InverseBottNormalization",
	Key:  "prop_f3635c99c96a734b",
	Deps: []registry.EntryLike{RelativeClutchingIndex},
	Build: family.Card(Statement{
		Binders: "∀T:set(set(A)). ∀a:set(virtual_bundle(A)).",
		Hypotheses: []string{
			"is_topology(T)",
			"compact_in(T, ⋃T)",
			"hausdorff(T)",
			"a ∈ (k_ring(T)).carrier",
		},
		Conclusion: "bott_inverse(T, bott_map(T, a)) = a",
	},
		"For a projection P regularize its loop I-P+zP to the monic quadratic z^2 I + "+
			"epsilon^-1(I-P+zP), with 0<epsilon<1. Its inside-root bundle is im P. Direct sums and reverse "+
			"loops give arbitrary virtual differences; relative descent removes the chosen disk presentation."),
})}

var CompactSupportBott = compactSupportBottThm{family.Add(registry.ProofEntry{
	Name: "CompactSupportBott",
	Key:  "prop_6cd935a1573c247",
	Deps: []registry.EntryLike{
		BottPeriodicity,
		compactification.OnePointTopology,
		compactification.OnePointCompact,
		compactification.OnePointHausdorffIff,
		compactification.OnePointOpenEmbedding,
		compactification.OnePointSpace,
		k_compact_support.Excision,
		k_compact_support.OpenExtensionHomomorphism,
		k_compact_support.HomeomorphismPullbackIsomorphism,
		k_compact_support.ProperPullback,
	},
	Build: family.Card(Statement{
		Binders:    "∀T:set(set(A)).",
		Hypotheses: []string{"is_topology(T)", "locally_compact_space(T)", "hausdorff(T)"},
		Conclusion: "group_isomorphism(kc_group(T), " +
			"    kc_group(product_topology(T, complex_topology)), " +
			"    kc_bott_map(T))",
	},
		"Apply compact BottPeriodicity to one_point_compactification(T), which is a compact "+
			"Hausdorff space by OnePointTopology, OnePointCompact and OnePointHausdorffIff, with T "+
			"embedded as the open complement of none (OnePointOpenEmbedding, OnePointSpace). The split "+
			"relative sequence for removing the point at infinity (Excision, "+
			"OpenExtensionHomomorphism, HomeomorphismPullbackIsomorphism, ProperPullback) identifies "+
			"kc_group(T) and kc_group(T × ℂ) with the kernels of restriction to {none} and {none} × ℂ; "+
			"external product with bott_class commutes with open extension and restriction, so compact "+
			"BottPeriodicity on the compactification restricts to an isomorphism on kc_group(T)."),
})}
