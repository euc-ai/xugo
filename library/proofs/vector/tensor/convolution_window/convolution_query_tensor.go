// convolution_query_tensor.go — the truncated terms of a context are tensors
// on any finite set holding its sites, all with the labels of the term at
// one chosen assignment.

package convolution_window

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_context"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_value"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/index_placement"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_family"
	"github.com/euc-ai/xugo/library/registry"
)

// QueryTensor — the truncated term of a context at any of its
// assignments is a tensor on a finite set holding the sites of the context,
// with the labels of the term at one chosen assignment: the bodies of a
// context have one format, truncation reads only the labels, and grouping
// the legs onto their sites keeps equal label families equal.
var QueryTensor = queryTensorThm{family.Add(registry.ProofEntry{
	Name: "QueryTensor",
	Key:  "prop_2a8b12119a145a21",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(rational_function(complex)). " +
			"∀ν:(rational_function(complex) → real). " +
			"∀C:cone_context(rational_function(complex)). " +
			"∀A:set(num → real). " +
			"∀r:real. " +
			"∀n:num.",
		Hypotheses: []string{
			"field_on(K)",
			"cone_context_on(K, ν, C)",
			"finite(A)",
			"cone_sites(C, r) ⊆ A",
		},
		Conclusion: "site_tensor_on(field_ring(K), " +
			"    A, " +
			"    cone_term(K, cone_truncate(K, n, C), «representative»)) ∧ " +
			"(∀x:(num → num). " +
			"    x ∈ cone_assignments(C) ⇒ " +
			"    site_tensor_on(field_ring(K), A, «term»(x)) ∧ " +
			"    «term»(x).labels = cone_term(K, cone_truncate(K, n, C), «representative»).labels)",
		Abbrev: Abbrev{
			{Name: "truncation", Text: "λx:(num → num). site_truncate(field_ring(K), n, C.body(x))"},
			{Name: "representative", Text: "εx:(num → num). x ∈ cone_assignments(C)"},
			{Name: "term", Text: "λx:(num → num). cone_term(K, cone_truncate(K, n, C), x)"},
		},
	}, func(
		a *Argument,
		K *Expr[FieldOps[blockScalar]],
		ν *Arrow[blockScalar, Real],
		C *Expr[ConeContext[blockScalar]],
		A *Expr[Set[Fun[Nat, Real]]],
		r *Expr[Real],
		n *Expr[Nat],
		fieldOn, context, finite, includes Fact,
	) {
		sites := a.Have(
			"All leg sites lie in the prescribed set",
			"image(C.site, {j:num | j < C.legs}) ⊆ A",
			BySets(includes, At(cone_value.ConeSitesDef, C, r)))
		chosen := a.Have(
			"Choose an assignment of the context",
			"«representative» ∈ cone_assignments(C)",
			BySets(context, Read(cone_context.ConeAssignmentsFinite, context)))
		grouped := a.Have(
			"Truncate the body before grouping its legs",
			"∀x:(num → num). «term»(x) = site_group(field_ring(K), «truncation»(x), C.site)",
			By(
				At(cone_context.ConeTermDef, K, a.Term("cone_truncate(K, n, C)")),
				At(cone_context.ConeTruncateFields, K, n, C)))
		typed := a.Have(
			"Every assignment gives a tensor on these sites",
			"∀x:(num → num). x ∈ cone_assignments(C) ⇒ site_tensor_on(field_ring(K), A, «term»(x))",
			Derive(func(a *Argument) {
				x := a.Fix("x")
				assigned := a.Assume()
				body := a.Have(
					"The truncation gives a tensor on the original legs",
					"site_tensor_on(field_ring(K), {j:num | j < C.legs}, «truncation»(x))",
					By(context, assigned, At(cone_context.ConeTruncateOnLegs, K, ν, C, n, x)))
				a.Show(
					"Group the legs and enlarge the set of sites",
					By(
						finite,
						sites,
						body,
						grouped,
						At(
							Read(index_placement.GroupOn, Read(field.RingOn, fieldOn)),
							a.Term("{j:num | j < C.legs}"),
							a.Term("«truncation»(x)"),
							a.Term("C.site")),
						At(
							site_tensor.OnMono,
							a.Term("field_ring(K)"),
							a.Term("image(C.site, {j:num | j < C.legs})"),
							a.Term("A"),
							a.Term("site_group(field_ring(K), «truncation»(x), C.site)"))))
			}))
		same := a.Have(
			"All the grouped terms have the same labels",
			Statement{
				Binders:    "∀x y:(num → num).",
				Hypotheses: []string{"x ∈ cone_assignments(C)", "y ∈ cone_assignments(C)"},
				Conclusion: "«term»(x).labels = «term»(y).labels",
			},
			Derive(func(a *Argument) {
				x := a.Fix("x")
				y := a.Fix("y")
				pair := a.Assume()
				common := a.Have(
					"The context has one format",
					"C.body(x).labels = C.body(y).labels",
					By(pair, At(Read(cone_context.ConeOneFormat, context), x, y)))
				truncated := a.Have(
					"Truncation uses only the labels and the chosen level",
					"«truncation»(x).labels = «truncation»(y).labels",
					Simp(Fwd(tensor_family.SiteTruncateDef), Fwd(site_tensor.SiteLabelsDef)),
					By(Normalized, common))
				a.Show(
					"Grouping preserves equality of the label families",
					By(
						grouped,
						truncated,
						At(
							index_placement.GroupSameLabels,
							a.Term("field_ring(K)"),
							a.Term("«truncation»(x)"),
							a.Term("«truncation»(y)"),
							a.Term("C.site"))))
			}))
		a.Show(
			"Use the chosen term for the common format",
			By(same, typed, chosen))
	}),
})}
