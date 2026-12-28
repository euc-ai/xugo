// readings.go — what a truncation, a grouping and a product read of the labels of the tensors they
// are built from, each the member it cites read at the ring of the field K of the proof in hand and
// kept general in the tensors, the legs and the level.

package truncation_restriction

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/index_placement"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_family"
)

// truncationLegLabels — a truncation's labels at a leg are read off that leg's labels: two legs
// with the same labels have the same labels after truncation at one level.
func truncationLegLabels(a *Argument) Fact {
	return a.Have(
		"a truncation's labels at a leg are read off that leg's labels",
		Statement{
			Binders: "∀X Y:site_tensor(A, num). ∀i j k:num.",
			Hypotheses: []string{
				"X.labels(i) = Y.labels(j)",
			},
			Conclusion: "site_truncate(field_ring(K), k, X).labels(i) = " +
				"site_truncate(field_ring(K), k, Y).labels(j)",
		},
		By(tensor_family.SiteTruncateLegLabels))
}

// truncationFiniteLeg — a leg with finitely many labels keeps them under truncation.
func truncationFiniteLeg(a *Argument) Fact {
	return a.Have(
		"a leg with finitely many labels keeps them under truncation",
		Statement{
			Binders: "∀X:site_tensor(A, num). ∀i k:num.",
			Hypotheses: []string{
				"finite(X.labels(i))",
			},
			Conclusion: "site_truncate(field_ring(K), k, X).labels(i) = X.labels(i)",
		},
		By(tensor_family.SiteTruncateFiniteLeg))
}

// groupingReadsLabels — grouping reads only the labels of what it groups: tensors with the same
// labels have groupings with the same labels.
func groupingReadsLabels(a *Argument) Fact {
	return a.Have(
		"grouping reads only the labels of what it groups",
		Statement{
			Binders: "∀X Y:site_tensor(A, num). ∀x:(num → B).",
			Hypotheses: []string{
				"X.labels = Y.labels",
			},
			Conclusion: "site_group(field_ring(K), X, x).labels = site_group(field_ring(K), Y, x).labels",
		},
		By(index_placement.GroupSameLabels))
}

// productReadsLabels — a product reads only the labels of its factors.
func productReadsLabels(a *Argument) Fact {
	return a.Have(
		"a product reads only the labels of its factors",
		Statement{
			Binders: "∀X Xʹ Y Yʹ:site_tensor(A, B).",
			Hypotheses: []string{
				"X.labels = Xʹ.labels",
				"Y.labels = Yʹ.labels",
			},
			Conclusion: "site_product(field_ring(K), X, Y).labels = site_product(field_ring(K), Xʹ, Yʹ).labels",
		},
		By(site_tensor.ProductSameLabels))
}

// truncationReadsLabels — tensors with the same labels have truncations with the same labels, leg
// by leg.
func truncationReadsLabels(a *Argument) Fact {
	return a.Have(
		"tensors with the same labels have truncations with the same labels",
		Statement{
			Binders: "∀X Y:site_tensor(A, num). ∀k:num.",
			Hypotheses: []string{
				"X.labels = Y.labels",
			},
			Conclusion: "site_truncate(field_ring(K), k, X).labels = site_truncate(field_ring(K), k, Y).labels",
		},
		By(tensor_family.SiteTruncateLegLabels))
}
