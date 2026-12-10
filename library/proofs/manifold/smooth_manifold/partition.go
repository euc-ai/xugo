// Compact bumps give finite partitions equal to one on an open neighbourhood;
// compact exhaustions give countable, locally finite partitions subordinate
// to any open cover.

package smooth_manifold

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/topology/compact"
	"github.com/euc-ai/xugo/library/proofs/topology/continuous"
	"github.com/euc-ai/xugo/library/proofs/topology/countability"
	"github.com/euc-ai/xugo/library/proofs/topology/function_support"
	"github.com/euc-ai/xugo/library/proofs/vector/euclidean_topology"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_smooth"
	"github.com/euc-ai/xugo/library/registry"
)

var FunctionBump = functionBumpThm{family.Add(registry.ProofEntry{
	Name: "FunctionBump",
	Key:  "prop_3c793a9e36eb2040",
	Reading: "K may be empty: the zero function and empty neighbourhood work. The support itself " +
		"is compact and contained in U, rather than merely requiring vanishing pointwise outside U.",
	Deps: []registry.EntryLike{
		SmoothFunctionDef,
		FunctionLocal,
		FunctionExtendZero,
		vec_smooth.BumpFunction,
		ChartDef,
		AtlasDef,
		continuous.ImageCompact,
		compact.CompactClosed,
		compact.CompactUnions,
		function_support.SupportClosedBound,
	},
	Build: family.Card(Statement{
		Binders:    "∀n:num. ∀T:set(set(A)). ∀𝒜:set(prod(set(A), A → num → real)). ∀K U:set(A).",
		Hypotheses: []string{"smooth_manifold⟨n⟩(T, 𝒜)", "compact_in(T, K)", "U ∈ T", "K ⊆ U"},
		Conclusion: "∃f:(A → real). " +
			"    smooth_manifold_function⟨n⟩(T, 𝒜, f) ∧ " +
			"    compact_in(T, function_support(T, &0, f)) ∧ " +
			"    function_support(T, &0, f) ⊆ U ∧ " +
			"    (∀x:A. &0 ≤ f(x) ∧ f(x) ≤ &1) ∧ " +
			"    (∃V:set(A). V ∈ T ∧ K ⊆ V ∧ (∀x:A. x ∈ V ⇒ f(x) = &1))",
	},
		"Around each point of K choose nested coordinate balls with compact outer closure "+
			"inside U and pull back a Euclidean bump. Compactness and Hausdorffness keep its "+
			"support closed inside that chart, so FunctionExtendZero applies. A finite inner-ball "+
			"cover of K gives a bump by one minus the product of one minus the local bumps; its "+
			"support lies in their finite compact union and it is one on the inner cover."),
})}

var PartitionOfUnity = partitionOfUnityThm{family.Add(registry.ProofEntry{
	Name: "PartitionOfUnity",
	Key:  "prop_5270aa4903cd3168",
	Reading: "Normalization by s takes place only on O = {x in the carrier | 0 < s(x)}. The " +
		"cutoff has compact support inside O, so zero extension is smooth without dividing at zeros " +
		"of s. Each quotient's relatively closed support lies inside the compact cutoff support, " +
		"hence is ambient closed in this Hausdorff manifold. For empty K an empty partition suffices.",
	Deps: []registry.EntryLike{
		PartitionOfUnityDef,
		FunctionBump,
		FunctionFiniteSum,
		FunctionMul,
		FunctionReciprocal,
		FunctionContinuous,
		FunctionRestrict,
		FunctionExtendZero,
		function_support.SupportProduct,
		compact.ClosedSubsetCompact,
	},
	Build: family.Card(Statement{
		Binders: "∀n:num. " +
			"∀T:set(set(A)). " +
			"∀𝒜:set(prod(set(A), A → num → real)). " +
			"∀K:set(A). " +
			"∀C:set(set(A)).",
		Hypotheses: []string{"smooth_manifold⟨n⟩(T, 𝒜)", "compact_in(T, K)", "C ⊆ T", "K ⊆ ⋃C"},
		Conclusion: "∃N:num. ∃ψ:(num → A → real). manifold_partition_of_unity⟨n⟩(T, 𝒜, K, C, N, ψ)",
	},
		"Choose finitely many nonnegative compact bumps subordinate to C whose positive "+
			"sets cover K. Their sum s is positive on an open neighbourhood O of K; choose "+
			"a compact cutoff χ in O that is one near K. On O use χ times each bump divided "+
			"by s and extend by zero: the supports stay inside the corresponding covering "+
			"sets and the total sum is χ, hence at most one and equal to one near K."),
})}

var ManifoldLocallyCompact = manifoldLocallyCompactThm{family.Add(registry.ProofEntry{
	Name: "ManifoldLocallyCompact",
	Key:  "prop_c5ef9238e6267852",
	Deps: []registry.EntryLike{
		ChartDef,
		AtlasDef,
		ChartOpenImage,
		OpenSubmanifold,
		euclidean_topology.BallCompact,
		continuous.ImageCompact,
		compact.LocallyCompactSpaceDef,
		compact.CompactInSubtopology,
		countability.SecondCountableSubtopology,
		countability.LocallyCompactExhaustion,
	},
	Reading: "The exhaustion of U is by sets compact in the manifold, inside U, each in the " +
		"interior, taken in the manifold, of the next: for U open that is the interior in U. U " +
		"= ⋃T is the manifold's own exhaustion, and the empty U is exhausted by the empty sets.",
	Build: family.Card(Statement{
		Binders:    "∀n:num. ∀T:set(set(A)). ∀𝒜:set(prod(set(A), A → num → real)).",
		Hypotheses: []string{"smooth_manifold⟨n⟩(T, 𝒜)"},
		Conclusion: "locally_compact_space(T) ∧ " +
			"(∀U:set(A). " +
			"    U ∈ T ⇒ " +
			"    (∃K:(num → set(A)). " +
			"        (∀j:num. compact_in(T, K(j)) ∧ K(j) ⊆ U ∧ K(j) ⊆ interior(T, K(j + 1))) ∧ " +
			"        (∀x:A. x ∈ U ⇒ ∃j:num. x ∈ K(j))))",
	},
		"A point lies in a chart; a closed ball about its image inside the open coordinate "+
			"image (ChartOpenImage) is compact (BallCompact), and its preimage, the image under "+
			"the continuous inverse, is a compact set holding the open preimage of the open "+
			"ball (ImageCompact). An open U is a manifold (OpenSubmanifold), so locally compact "+
			"and second countable; LocallyCompactExhaustion on it gives sets compact in U, so "+
			"in T (CompactInSubtopology), and the interior in the open U is the interior in T."),
})}

var LocallyFiniteSmoothPartition = locallyFiniteSmoothPartitionThm{family.Add(registry.ProofEntry{
	Name: "LocallyFiniteSmoothPartition",
	Key:  "prop_897255ee38aca59e",
	Deps: []registry.EntryLike{
		ManifoldLocallyCompact,
		PartitionOfUnity,
		FunctionMul,
		FunctionFiniteSum,
		FunctionLocal,
		LocallyFinitePartitionDef,
		vec_smooth.SmoothLocallyFiniteSum,
		function_support.SupportClosedBound,
	},
	Reading: "The countable form indexes the weights by num, each with a compact support in " +
		"some member of C; on a neighbourhood of each point all weights past an index N vanish, and " +
		"the sum up to any such N is one. It asks C nonempty, since every weight, the zero weights " +
		"included, names a member; the form indexed by the members of C does not, and on the empty " +
		"manifold every family is a partition. Its supports are closed in the manifold, not compact.",
	Build: family.Card(Statement{
		Binders: "∀n:num. ∀T:set(set(A)). ∀𝒜:set(prod(set(A), A → num → real)). ∀C:set(set(A)).",
		Hypotheses: []string{
			"smooth_manifold⟨n⟩(T, 𝒜)",
			"C ⊆ T",
			"⋃T ⊆ ⋃C",
		},
		Conclusion: "(¬(C = ∅) ⇒ " +
			"    (∃ψ:(num → A → real). " +
			"        (∀k:num. " +
			"            smooth_manifold_function⟨n⟩(T, 𝒜, ψ(k)) ∧ " +
			"            (∀x:A. &0 ≤ ψ(k, x)) ∧ " +
			"            compact_in(T, function_support(T, &0, ψ(k))) ∧ " +
			"            (∃U:set(A). U ∈ C ∧ function_support(T, &0, ψ(k)) ⊆ U)) ∧ " +
			"        (∀x:A. " +
			"            x ∈ ⋃T ⇒ " +
			"            (∃O:set(A). ∃N:num. " +
			"                O ∈ T ∧ x ∈ O ∧ (∀y:A. ∀k:num. y ∈ O ∧ N ≤ k ⇒ ψ(k, y) = &0))) ∧ " +
			"        (∀x:A. ∀N:num. x ∈ ⋃T ∧ (∀k:num. N ≤ k ⇒ ψ(k, x) = &0) ⇒ Σ_{k<N} ψ(k, x) = &1))) ∧ " +
			"(∃φ:(set(A) → A → real). manifold_locally_finite_partition⟨n⟩(T, 𝒜, C, φ))",
	},
		"Take a compact exhaustion K(j) ⊆ interior(K(j + 1)) of the manifold (ManifoldLocallyCompact), "+
			"K(−1) = K(−2) = ∅. The compact shell K(j) ∖ interior(K(j − 1)) lies in the open interior(K(j "+
			"+ 1)) ∖ K(j − 2); PartitionOfUnity on it, for the traces of C on that open set, gives "+
			"finitely many weights summing to σ(j), one near the shell and at most one. The weights of "+
			"shell j times the product of 1 − σ(i), i < j (FunctionMul, FunctionFiniteSum), enumerated "+
			"shell after shell, are the ψ: the sum over the first j shells is one minus that product, "+
			"which vanishes past the shell of x, and only shells up to j + 2 meet interior(K(j + 1)). "+
			"Summing the weights assigned to each member is a locally finite sum, smooth (FunctionLocal, "+
			"SmoothLocallyFiniteSum), with support the closed union of theirs inside the member."),
})}
