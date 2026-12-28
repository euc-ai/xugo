// convolution_truncated_labels.go — the truncated terms of a context have
// one label family on the assignments of any context with its variables.

package convolution_window

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_context"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_value"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/index_placement"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_family"
	"github.com/euc-ai/xugo/library/registry"
)

// TruncatedLabels — two assignments of a context with the
// variables of C give the truncated terms of C the same labels: the two
// contexts have the same assignments, the bodies of C have one format, and
// truncation and grouping read only the labels.
var TruncatedLabels = truncatedLabelsThm{family.Add(registry.ProofEntry{
	Name: "TruncatedLabels",
	Key:  "prop_65aa9ad38e52af63",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(rational_function(complex)). " +
			"∀ν:(rational_function(complex) → real). " +
			"∀D C:cone_context(rational_function(complex)). " +
			"∀L:num. " +
			"∀x y:(num → num).",
		Hypotheses: []string{
			"cone_context_on(K, ν, C)",
			"cone_same_variables(D, C)",
			"x ∈ cone_assignments(D)",
			"y ∈ cone_assignments(D)",
		},
		Conclusion: "cone_term(K, cone_truncate(K, L, C), x).labels = " +
			"cone_term(K, cone_truncate(K, L, C), y).labels",
	}, func(
		a *Argument,
		K *Expr[FieldOps[blockScalar]],
		ν *Arrow[blockScalar, Real],
		D, C *Expr[ConeContext[blockScalar]],
		L *Expr[Nat],
		x, y *Arrow[Nat, Nat],
		contextOn, same, left, right Fact,
	) {
		domain := a.Have(
			"The two contexts have the same assignment set",
			"cone_assignments(C) = cone_assignments(D)",
			By(same, cone_context.ConeSameVariablesDef, At(cone_value.ConeSameVariables, D, C)))
		admissible := a.Have(
			"Both words are admissible for the body",
			"x ∈ cone_assignments(C) ∧ y ∈ cone_assignments(C)",
			By(Normalized, domain, left, right))
		uniform := a.Have(
			"The original body has uniform labels",
			"C.body(x).labels = C.body(y).labels",
			By(contextOn, admissible, At(cone_context.ConeContextOn, K, ν, C)))
		cut := a.Have(
			"Truncation preserves these labels",
			"cone_truncate(K, L, C).body(x).labels = cone_truncate(K, L, C).body(y).labels",
			Simp(Fwd(cone_context.ConeTruncateFields), Fwd(tensor_family.SiteTruncateDef), Fwd(uniform)),
			Basic())
		a.Show(
			"Grouping the truncated bodies onto the sites keeps the labels equal",
			By(
				cut,
				cone_context.ConeTermDef,
				At(
					index_placement.GroupSameLabels,
					a.Term("field_ring(K)"),
					a.Term("cone_truncate(K, L, C).body(x)"),
					a.Term("cone_truncate(K, L, C).body(y)"),
					a.Term("cone_truncate(K, L, C).site"))))
	}),
})}
