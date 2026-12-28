package convolution_window

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/ultrametric_log_abs"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_context"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_copies"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_value"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/simultaneous_restriction"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_functional"
	"github.com/euc-ai/xugo/library/registry"
)

// CopyProduct — the truncated terms of the (t + 1)st power of the
// augmented list H restrict simultaneously, over the words of the (t + 1)st
// power of a list V with the same variables, to the products of the
// truncated terms of the tth power and of the last copy: the successor power
// is the product of the tth power with H, and the regrouping of a product
// term is the product of the regrouped factors.
var CopyProduct = copyProductThm{family.Add(registry.ProofEntry{
	Name: "CopyProduct",
	Key:  "prop_e52c597c257b9f6",
	Build: family.Theorem(Statement{
		Binders: "∀S:window_system(D). " +
			"∀z:D. " +
			"∀A:set(num → real). " +
			"∀r:real. " +
			"∀V H:cone_context(rational_function(complex)). " +
			"∀t L:num.",
		Hypotheses: []string{
			"tensor_functional(window_field(S, z), window_valuation(S, z), window_price(S, z))",
			"finite(A)",
			"cone_context_on(window_field(S, z), window_valuation(S, z), H)",
			"cone_sites(H, r) ⊆ A",
			"cone_same_variables(cone_copies(window_field(S, z), V, t), cone_copies(window_field(S, z), H, t))",
			"cone_same_variables(cone_copies(window_field(S, z), V, suc(t)), " +
				"    cone_copies(window_field(S, z), H, suc(t)))",
		},
		Conclusion: "simultaneous_restriction(window_field(S, z), " +
			"    window_valuation(S, z), " +
			"    A, " +
			"    cone_assignments(cone_copies(window_field(S, z), V, suc(t))), " +
			"    λe:(num → num). " +
			"        site_product(field_ring(window_field(S, z)), " +
			"            cone_term(window_field(S, z), " +
			"                cone_truncate(window_field(S, z), L, cone_copies(window_field(S, z), H, t)), " +
			"                λi:num. COND(i < cone_copies(window_field(S, z), V, t).arity, e(i), 0)), " +
			"            cone_term(window_field(S, z), " +
			"                cone_truncate(window_field(S, z), L, H), " +
			"                λi:num. e(cone_copies(window_field(S, z), V, t).arity + i))), " +
			"    λx:(num → num). " +
			"        cone_term(window_field(S, z), " +
			"            cone_truncate(window_field(S, z), L, cone_copies(window_field(S, z), H, suc(t))), " +
			"            x))",
	}, func(
		a *Argument,
		S *Expr[WindowSystem[D]],
		z *Expr[D],
		A *Expr[Set[Fun[Nat, Real]]],
		r *Expr[Real],
		V, H *Expr[ConeContext[Set[Prod[Fun[Fun[Nat, Nat], Complex], Fun[Fun[Nat, Nat], Complex]]]]],
		t, L *Expr[Nat],
		price, bounded, valid, within, sameVariables, sameSuccessor Fact,
	) {
		absolute := a.Have(
			"The valuation is an ultrametric logarithmic absolute value",
			"ultrametric_log_abs(window_field(S, z), window_valuation(S, z))",
			By(tensor_functional.TensorFunctionalValuation.Read(price)))
		scalar := a.Have(
			"Read the underlying field",
			"field_on(window_field(S, z))",
			By(ultrametric_log_abs.LogAbsField.Read(absolute)))
		integral := a.Have(
			"The unit has integral valuation",
			"window_valuation(S, z)(window_field(S, z).one) ≤ &0",
			ByArith(ultrametric_log_abs.LogAbsOne.Read(absolute)))
		context := a.Have(
			"The preceding copies form a context",
			"cone_context_on(window_field(S, z), "+
				"    window_valuation(S, z), "+
				"    cone_copies(window_field(S, z), H, t))",
			By(
				price,
				valid,
				At(
					cone_copies.ConeCopiesValue,
					a.Term("window_field(S, z)"),
					a.Term("window_valuation(S, z)"),
					a.Term("window_price(S, z)"),
					H,
					t)))
		sites := a.Have(
			"All preceding copies stay in the ambient set",
			"cone_sites(cone_copies(window_field(S, z), H, t), r) ⊆ A",
			BySets(within, At(cone_copies.ConeCopiesSitesWithin, a.Term("window_field(S, z)"), H, t, r)))
		left := a.Have(
			"The preceding legs land at ambient sites",
			"image(cone_copies(window_field(S, z), H, t).site, "+
				"    {j:num | j < cone_copies(window_field(S, z), H, t).legs}) ⊆ "+
				"A",
			BySets(sites, At(cone_value.ConeSitesDef, a.Term("cone_copies(window_field(S, z), H, t)"), r)))
		right := a.Have(
			"The last legs land at ambient sites",
			"image(H.site, {j:num | j < H.legs}) ⊆ A",
			BySets(within, At(cone_value.ConeSitesDef, H, r)))
		width := a.Have(
			"The augmented prefix has the same arity",
			"cone_copies(window_field(S, z), V, t).arity = cone_copies(window_field(S, z), H, t).arity",
			By(
				sameVariables,
				At(
					cone_context.ConeSameVariablesDef,
					a.Term("cone_copies(window_field(S, z), V, t)"),
					a.Term("cone_copies(window_field(S, z), H, t)"))))
		a.Do(width.Rw())
		domain := a.Have(
			"The two successor powers have the same assignments",
			"cone_assignments(cone_copies(window_field(S, z), V, suc(t))) = "+
				"cone_assignments(cone_copies(window_field(S, z), H, suc(t)))",
			By(
				sameSuccessor,
				At(
					cone_context.ConeSameVariablesDef,
					a.Term("cone_copies(window_field(S, z), V, suc(t))"),
					a.Term("cone_copies(window_field(S, z), H, suc(t))")),
				At(
					cone_value.ConeSameVariables,
					a.Term("cone_copies(window_field(S, z), V, suc(t))"),
					a.Term("cone_copies(window_field(S, z), H, suc(t))"))))
		a.Do(domain.Rw())
		regroup := a.Simplified(At(
			ProductLabels,
			a.Term("window_field(S, z)"),
			a.Term("window_valuation(S, z)"),
			a.Term("cone_copies(window_field(S, z), H, t)"),
			H,
			A,
			L,
			a.Term("λT:site_tensor(rational_function(complex), num). T"),
			a.Term("λT:site_tensor(rational_function(complex), num). T"),
			a.Term("λT:site_tensor(rational_function(complex), num → real). T"),
			a.Term("λT:site_tensor(rational_function(complex), num → real). T"),
			a.Term("λT:site_tensor(rational_function(complex), num → real). T")))
		successor := a.Have(
			"The successor power appends one last copy",
			"cone_copies(window_field(S, z), H, suc(t)) = "+
				"cone_product(window_field(S, z), cone_copies(window_field(S, z), H, t), H)",
			By(cone_copies.ConeCopiesDef))
		a.Do(successor.Rw())
		a.Do(By(
			regroup,
			integral,
			scalar,
			bounded,
			right,
			left,
			valid,
			context,
			simultaneous_restriction.MutualSimultaneousRestrictionDef))
	}),
})}
