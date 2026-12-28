package convolution_window

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_context"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/index_placement"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_family"
	"github.com/euc-ai/xugo/library/registry"
)

// GroupedCoefficients — the coefficient of a truncated cone
// term at admissible site labels is the coefficient of the truncated body
// at the labels unpacked leg by leg, and each unpacked label is admissible
// on its leg: the term groups the body's legs by site, and a site label is
// the pack of a tuple of leg labels on the site's fibre.
var GroupedCoefficients = groupedCoefficientsThm{family.Add(registry.ProofEntry{
	Name: "GroupedCoefficients",
	Key:  "prop_69b676636f6f7c18",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(rational_function(complex)). " +
			"∀C:cone_context(rational_function(complex)). " +
			"∀n:num. " +
			"∀e:(num → num). " +
			"∀y:((num → real) → num → num).",
		Hypotheses: []string{"∀v:(num → real). y(v) ∈ cone_term(K, cone_truncate(K, n, C), e).labels(v)"},
		Conclusion: "(∀i:num. " +
			"    (λj:num. y(C.site(i), num_pair(i, j))) ∈ cone_truncate(K, n, C).body(e).labels(i)) ∧ " +
			"(cone_term(K, cone_truncate(K, n, C), e).coeff(y) = " +
			"    C.body(e).coeff(λi j:num. y(C.site(i), num_pair(i, j))))",
	}, func(
		a *Argument,
		K *Expr[FieldOps[Set[Prod[Fun[Fun[Nat, Nat], Complex], Fun[Fun[Nat, Nat], Complex]]]]],
		C *Expr[ConeContext[Set[Prod[Fun[Fun[Nat, Nat], Complex], Fun[Fun[Nat, Nat], Complex]]]]],
		n *Expr[Nat],
		e *Arrow[Nat, Nat],
		y *Arrow2[Fun[Nat, Real], Nat, Nat],
		admissible Fact,
	) {
		grouped := a.Have(
			"Write the term as a grouping of the truncated body",
			"cone_term(K, cone_truncate(K, n, C), e) = "+
				"site_group(field_ring(K), cone_truncate(K, n, C).body(e), C.site)",
			By(
				At(cone_context.ConeTermDef, K, a.Term("cone_truncate(K, n, C)"), e),
				At(cone_context.ConeTruncateFields, K, n, C)))
		witnesses := a.Have(
			"An admissible site label packs a valid tuple on its fiber",
			"∀v:(num → real). ∃w:(num → num → num). "+
				"    w ∈ "+
				"    indexed_functions({i:num | C.site(i) = v}, "+
				"        λj k:num.0, "+
				"        cone_truncate(K, n, C).body(e).labels) ∧ "+
				"    y(v) = label_pack(w)",
			Derive(func(a *Argument) {
				a.Fix()
				a.Do(By(
					At(admissible, a.Term("v")),
					grouped,
					At(
						index_placement.SiteGroupLabel,
						a.Term("field_ring(K)"),
						a.Term("cone_truncate(K, n, C).body(e)"),
						a.Term("C.site"),
						a.Term("v"),
						a.Term("y(v)"))))
			}))
		valid := a.Have(
			"Unpacking at any leg recovers an admissible label",
			"∀i:num. (λj:num. y(C.site(i), num_pair(i, j))) ∈ cone_truncate(K, n, C).body(e).labels(i)",
			Derive(func(a *Argument) {
				a.Fix()
				witness := a.Have(
					"Choose a tuple above the site of this leg",
					"∃w:(num → num → num). "+
						"    w ∈ "+
						"    indexed_functions({j:num | C.site(j) = C.site(i)}, "+
						"        λj k:num.0, "+
						"        cone_truncate(K, n, C).body(e).labels) ∧ "+
						"    y(C.site(i)) = label_pack(w)",
					By(At(witnesses, a.Term("C.site(i)"))))
				_, packed := a.Unpack(witness)
				tuple := a.Conjuncts(
					packed,
					"The tuple is valid on this fiber",
					"It packs to the label of the site")
				component := a.Have(
					"The leg belongs to its own fiber",
					"w(i) ∈ cone_truncate(K, n, C).body(e).labels(i)",
					BySets(
						tuple[0],
						At(
							indexed_functions.IndexedFunctionsCoordinate,
							a.Term("{j:num| C.site(j) = C.site(i)}"),
							a.Term("λj k:num.0"),
							a.Term("cone_truncate(K, n, C).body(e).labels"),
							a.Term("i"),
							a.Term("w"))))
				recover := a.Have(
					"Reading the paired indices recovers the chosen component",
					"(λj:num. y(C.site(i), num_pair(i, j))) = w(i)",
					Derive(func(a *Argument) {
						a.Do(Funext())
						a.Fix()
						a.Do(By(tuple[1], index_placement.LabelPackEval))
					}))
				a.Do(By(component, recover))
			}))
		a.Do(SplitConj(Case(
			"Every leg label is admissible",
			By(valid)), Case(
			"Read the grouped coefficient",
			Derive(func(a *Argument) {
				coefficient := a.Have(
					"Evaluate the grouping on the unpacked labels",
					"cone_term(K, cone_truncate(K, n, C), e).coeff(y) = "+
						"cone_truncate(K, n, C).body(e).coeff(λi j:num. y(C.site(i), num_pair(i, j)))",
					Derive(func(a *Argument) {
						a.Do(Simp(Fwd(grouped), Fwd(index_placement.SiteGroupDef), Fwd(site_tensor.SiteCoeffDef)))
						a.Do(By(witnesses))
					}))
				a.Do(By(
					coefficient,
					valid,
					At(cone_context.ConeTruncateFields, K, n, C),
					At(
						tensor_family.SiteTruncateCoeffAtLabels,
						a.Term("field_ring(K)"),
						n,
						a.Term("C.body(e)"),
						a.Term("λi j:num. y(C.site(i), num_pair(i, j))"))))
			}))))
	}),
})}
