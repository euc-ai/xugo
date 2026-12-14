package sequence_hilbert

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/complex/unordered_sum"
	"github.com/euc-ai/xugo/library/proofs/real/real_sequences"
	"github.com/euc-ai/xugo/library/registry"
)

var WeightedHilbert = weightedHilbertThm{family.Add(registry.ProofEntry{
	Name: "WeightedHilbert",
	Reading: "The index set may be empty or uncountable. Strict positivity " +
		"is required only on that set; the sequence is zero outside it. No " +
		"enumeration or uniform positive lower bound for the weights is assumed.",
	Key: "prop_2b26c5e62ecad00f",
	Deps: []registry.EntryLike{
		InnerProductSum,
		unordered_sum.SumUnique,
		unordered_sum.SumLinear,
		unordered_sum.SumNonneg,
		NormSquaredFiniteSup,
		real_sequences.CauchyIffConvergent,
	},
	Build: family.Card(
		Statement{
			Binders:    "∀J:set(I). ∀w:(I → real).",
			Hypotheses: []string{"∀i:I. i ∈ J ⇒ &0 < w(i)"},
			Conclusion: "complex_hilbert_space(weighted_sequence_module(J, w), weighted_sequence_inner(J, w))",
		},
		"Finite-sum Cauchy–Schwarz makes the polarized sums converge; coordinate limits of "+
			"Cauchy sequences have bounded finite subsums, and tail estimates give norm convergence."),
})}

var InnerProductSum = innerProductSumThm{family.Add(registry.ProofEntry{
	Name: "InnerProductSum",
	Key:  "prop_5ea3227a7c61111b",
	Deps: []registry.EntryLike{unordered_sum.SumAbsolute, unordered_sum.SumUnique},
	Build: family.Card(
		Statement{
			Binders: "∀J:set(I). ∀w:(I → real). ∀u v:(I → complex).",
			Hypotheses: []string{
				"∀i:I. i ∈ J ⇒ &0 < w(i)",
				"weighted_square_summable(J, w, u)",
				"weighted_square_summable(J, w, v)",
			},
			Conclusion: "unordered_complex_sums(J, " +
				"    λi:I. complex_of_real(w(i)) * u(i) * complex_conj(v(i)), " +
				"    weighted_sequence_inner(J, w, u, v))",
		},
		"Apply finite-sum Cauchy–Schwarz to tails and completeness of the complex plane."),
})}

var NormSquaredFiniteSup = normSquaredFiniteSupThm{family.Add(registry.ProofEntry{
	Name: "NormSquaredFiniteSup",
	Key:  "prop_5dd3fbc957dfe5ff",
	Deps: []registry.EntryLike{unordered_sum.SumNonneg, unordered_sum.SumUnique},
	Build: family.Card(
		Statement{
			Binders:    "∀J:set(I). ∀w:(I → real). ∀u:(I → complex).",
			Hypotheses: []string{"∀i:I. i ∈ J ⇒ &0 < w(i)", "weighted_square_summable(J, w, u)"},
			Conclusion: "real_pow(hilbert_norm(weighted_sequence_inner(J, w), u), 2) = " +
				"real_sup( " +
				"    {r:real | ∃F:set(I). finite(F) ∧ F ⊆ J ∧ r = real_sum(F, λi:I. w(i) * real_pow(|u(i)|, 2))})",
		},
		"The nonnegative finite-subset net converges to the supremum of its finite subsums."),
})}

var FiniteSupportDense = finiteSupportDenseThm{family.Add(registry.ProofEntry{
	Name: "FiniteSupportDense",
	Key:  "prop_132a5011842a978b",
	Deps: []registry.EntryLike{NormSquaredFiniteSup},
	Build: family.Card(
		Statement{
			Binders:    "∀J:set(I). ∀w:(I → real). ∀u:(I → complex). ∀ε:real.",
			Hypotheses: []string{"&0 < ε", "∀i:I. i ∈ J ⇒ &0 < w(i)", "weighted_square_summable(J, w, u)"},
			Conclusion: "∃F:set(I). " +
				"    finite(F) ∧ " +
				"    F ⊆ J ∧ " +
				"    hilbert_norm(weighted_sequence_inner(J, w), λi:I. u(i) - sequence_truncate(F, u, i)) < ε",
		},
		"Choose a finite subsum within the squared error of "+
			"the total norm; the remaining weighted tail is small."),
})}
