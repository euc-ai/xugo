package tensor_spectrum_geometry

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/algebraic_closure"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/algebraic_element"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field_extension"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/polynomial_system_descent"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/topology/compact"
	"github.com/euc-ai/xugo/library/proofs/topology/product_topology"
	"github.com/euc-ai/xugo/library/proofs/topology/real_valued"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/asymptotic_spectrum"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/placed_networks"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/placement_convexity"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/spectral_separation"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/strassen_preorder"
	"github.com/euc-ai/xugo/library/registry"
)

var JointMotion = jointMotionThm{family.Add(registry.ProofEntry{
	Name: "JointMotion",
	Key:  "prop_8b929cf7ba23363b",
	Reading: "Moving the legs of a nonzero tensor changes its price by at " +
		"most the sum of displacements weighted by log dimensions, in consistent " +
		"units. Motion with a common interpolation parameter is jointly convex.",
	Deps: []registry.EntryLike{
		placement_convexity.PlacementJointConvexity,
		placed_networks.PlacedIndexMove,
	},
	Build: family.Card(Statement{
		Binders: "∀R:ring_ops(A). " +
			"∀M:set(B). " +
			"∀H:(site_tensor(A, B) → real). " +
			"∀I:set(num). " +
			"∀T:site_tensor(A, num). " +
			"∀x y z:(num → B). " +
			"∀t:real.",
		Hypotheses: []string{
			"∃F:field_ops(A). field_on(F) ∧ R = field_ring(F)",
			"spectral_prices(R, M, H)",
			"∃a b:B. a ∈ M ∧ b ∈ M ∧ a ≠ b",
			"site_tensor_on(R, I, T)",
			"site_nonzero(R, T)",
			"&0 ≤ t",
			"t ≤ &1",
			"∀i:num. " +
				"    i ∈ I ⇒ " +
				"    x(i) ∈ M ∧ " +
				"    y(i) ∈ M ∧ " +
				"    z(i) ∈ M ∧ " +
				"    price_distance(R, H, x(i), z(i)) = t * price_distance(R, H, x(i), y(i)) ∧ " +
				"    price_distance(R, H, z(i), y(i)) = (&1 - t) * price_distance(R, H, x(i), y(i))",
		},
		Conclusion: "|H(site_group(R, T, x)) - H(site_group(R, T, y))| * log(real_of_num(2)) ≤ " +
			"Σ_{i∈I} price_distance(R, H, x(i), y(i)) * log(&card(T.labels(i))) ∧ " +
			"H(site_group(R, T, z)) ≤ (&1 - t) * H(site_group(R, T, x)) + t * H(site_group(R, T, y))",
	},
		"G05 · Lemma 4.4 · TensorRate/Convexity. Apply PlacedIndexMove one leg at a "+
			"time in both directions, allowing legs to coincide. Put weights 1−t and t "+
			"on the empty set and the full set of moving legs. Handle an empty moving "+
			"set separately. Multiply bit prices by log 2 to convert to natural units."),
})}

var SpectralComparison = spectralComparisonThm{family.Add(registry.ProofEntry{
	Name: "SpectralComparison",
	Key:  "prop_9a2784f8372090dd",
	Reading: "On a finite set of at least two sites, the normalized tensor spectrum is compact and " +
		"nonempty. Spectral comparison is equivalent to restriction of powers with subexponentially " +
		"many copies. Strict comparison eventually gives restriction without extra copies.",
	Deps: []registry.EntryLike{
		strassen_preorder.StrassenPreorder,
		strassen_preorder.StrictCopies,
		asymptotic_spectrum.SpectralDirectSum,
		asymptotic_spectrum.SpectralProduct,
		site_tensor.RestrictionByMatrices,
		indexed_functions.IndexedFunctionsDef,
		product_topology.IndexedProductTopologyDef,
		asymptotic_spectrum.AsymptoticSpectrumDef,
		site_tensor.UnitOn,
		site_tensor.SiteRestrictionDef,
		site_tensor.RestrictionOn,
		site_tensor.ProductOn,
		site_tensor.DirectSumOn,
	},
	Build: family.Card(Statement{
		Binders: "∀R:ring_ops(A). ∀J:set(B). ∀T U:site_tensor(A, B).",
		Hypotheses: []string{
			"∃F:field_ops(A). field_on(F) ∧ R = field_ring(F)",
			"finite(J)",
			"2 ≤ card(J)",
			"site_tensor_on(R, J, T)",
			"site_tensor_on(R, J, U)",
		},
		Conclusion: "compact_in(spectrum_topology(R, J), compact_spectrum(R, J)) ∧ " +
			"compact_spectrum(R, J) ≠ ∅ ∧ " +
			"((∀f:(site_tensor(A, B) → real). f ∈ compact_spectrum(R, J) ⇒ f(T) ≤ f(U)) ⇔ " +
			"    ∀e:real. " +
			"        &0 < e ⇒ " +
			"        ∃N:num. ∀n:num. " +
			"            N ≤ n ⇒ ∃k:num. 0 < k ∧ log(&k) ≤ e * &n ∧ power_copies(R, J, T, U, n, k)) ∧ " +
			"((∀f:(site_tensor(A, B) → real). f ∈ compact_spectrum(R, J) ⇒ f(T) < f(U)) ⇒ " +
			"    ∃N:num. ∀n:num. N ≤ n ⇒ site_restriction(R, J, site_power(R, T, n), site_power(R, U, n)))",
	},
		"G01 · §16.1 · TensorRate/StrictComparison. Pass to mutual-restriction classes, check the "+
			"semiring axioms and identify natural numbers with diagonals. Treat zero and the unit "+
			"separately. Set the spectrum to zero outside the valid tensor domain. Use G35 to bound "+
			"the number of copies uniformly and absorb that bound using the strict spectral gap."),
})}

var ScalarExtension = scalarExtensionThm{family.Add(registry.ProofEntry{
	Name: "ScalarExtension",
	Key:  "prop_b7cec27c31ae82d9",
	Reading: "Every spectral point on fixed finite sites extends along " +
		"a field embedding into an algebraically closed field, preserving " +
		"the price of every tensor transported coefficient by coefficient.",
	Deps: []registry.EntryLike{
		SpectralComparison,
		spectral_separation.LogLatticeSeparation,
		strassen_preorder.StrictCopies,
		polynomial_system_descent.SolutionDescent,
		field_extension.TowerLaw,
		real_valued.Urysohn,
		compact.CompactFip,
		algebraic_closure.AlgebraicElementsAlgebraicallyClosed,
		algebraic_element.AlgebraicElementsSubfield,
		algebraic_element.FieldEmbeddingSubfieldsAdjoin,
		algebraic_element.FiniteAdjoinStep,
	},
	Build: family.Card(Statement{
		Binders: "∀R:ring_ops(A). " +
			"∀J:set(B). " +
			"∀F:field_ops(C). " +
			"∀i:(A → C). " +
			"∀f:(site_tensor(A, B) → real).",
		Hypotheses: []string{
			"∃F:field_ops(A). field_on(F) ∧ R = field_ring(F)",
			"finite(J)",
			"2 ≤ card(J)",
			"algebraically_closed_field_on(F)",
			"ring_homomorphism(R, field_ring(F), i)",
			"injective_on(R.carrier, i)",
			"asymptotic_spectrum(R, J, f)",
		},
		Conclusion: "∃g:(site_tensor(C, B) → real). " +
			"    asymptotic_spectrum(field_ring(F), J, g) ∧ " +
			"    (∀T:site_tensor(A, B). " +
			"        site_tensor_on(R, J, T) ⇒ " +
			"        g(site_tensor_of(T.labels, λx:(B → num → num). i(T.coeff(x)))) = f(T))",
	},
		"G02 · §6.1 · TensorRate/BaseChange. If the compact image misses a point, separate it by "+
			"Urysohn’s lemma and P23 using two tensors X and Y. Fix the copy bound C by G01 and G35 "+
			"before taking a block power whose price ratio exceeds C. Descend that block’s solution "+
			"to the algebraic closure of the embedded field. Its finitely many coefficients generate "+
			"a fixed finite extension. Take further powers before expanding in a basis."),
})}

var Degeneration = degenerationThm{family.Add(registry.ProofEntry{
	Name: "Degeneration",
	Key:  "prop_708b18b2fd14df2b",
	Reading: "In a fixed format the spectral upper bound for " +
		"restrictions of a tensor extends to their Zariski closure.",
	Deps: []registry.EntryLike{
		ScalarExtension,
		SpectralComparison,
	},
	Build: family.Card(Statement{
		Binders: "∀R:ring_ops(A). " +
			"∀J:set(B). " +
			"∀F:field_ops(A). " +
			"∀f:(site_tensor(A, B) → real). " +
			"∀T U:site_tensor(A, B).",
		Hypotheses: []string{
			"∃δ:field_ops(A). field_on(δ) ∧ R = field_ring(δ)",
			"finite(J)",
			"2 ≤ card(J)",
			"site_tensor_on(R, J, T)",
			"site_tensor_on(R, J, U)",
			"R = field_ring(F)",
			"algebraically_closed_field_on(F)",
			"asymptotic_spectrum(R, J, f)",
			"∀p:(((B → num → num) → num) → A). " +
				"    finite(fun_support(R.zero, p)) ∧ " +
				"    (∀w:((B → num → num) → num). " +
				"        p(w) ∈ R.carrier ∧ (p(w) ≠ R.zero ⇒ finite(fun_support(0, w)))) ∧ " +
				"    (∀X:site_tensor(A, B). " +
				"        X.labels = T.labels ∧ site_restriction(R, J, X, U) ⇒ " +
				"        polynomial_algebra_eval(R, R, λa:A. a, X.coeff, p) = R.zero) ⇒ " +
				"    polynomial_algebra_eval(R, R, λa:A. a, T.coeff, p) = R.zero",
		},
		Conclusion: "f(T) ≤ f(U)",
	},
		"G03 · §6.1 · SpectralPrice/Specialization. Pass to an algebraic closure, realize polynomial "+
			"degenerations and count the extra direct sums used by interpolation. Apply scalar extension "+
			"with the same field embedding and read the original tensor prices back along it."),
})}
