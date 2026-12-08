// restricted_products.go — an indexed product of modules restricted to a
// set of its functions: the record keeps the product's operations, which
// act coordinate by coordinate.

package function_module

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/registry"
)

// RestrictedProductOperations — an indexed product of modules restricted
// to a set of its functions computes at an index of J as the factor there
// does: its zero is the factor's zero, and sums and scalar multiples are
// taken in the factor.
var RestrictedProductOperations = restrictedProductOperationsThm{family.Add(registry.ProofEntry{
	Name: "RestrictedProductOperations",
	Key:  "prop_243617144c39bc31",
	Build: family.Theorem(Statement{
		Binders: "∀J:set(I). ∀M:(I → module_ops(A, B)). ∀T:set(I → B). ∀i:I.",
		Hypotheses: []string{
			"i ∈ J",
		},
		Conclusion: "«restricted».zero(i) = M(i).zero ∧ " +
			"(∀u v:(I → B). «restricted».add(u, v, i) = M(i).add(u(i), v(i))) ∧ " +
			"(∀r:A. ∀u:(I → B). «restricted».smul(r, u, i) = M(i).smul(r, u(i)))",
		Abbrev: Abbrev{
			{Name: "restricted", Text: "restrict_module(indexed_product_module(J, M), T)"},
		},
	}, func(
		a *Argument,
		J *Expr[Set[I]],
		M *Arrow[I, ModuleOps[A, B]],
		T *Expr[Set[Fun[I, B]]],
		i *Expr[I],
		active Fact,
	) {
		a.Show(
			"restricting the carrier keeps the product operations, which act coordinatewise",
			Simp(
				Fwd(module_record.RestrictModuleDef),
				Fwd(IndexedProductModuleDef),
				Fwd(module_record.ModZeroDef),
				Fwd(module_record.ModAddDef),
				Fwd(module_record.ModSmulDef),
				Fwd(active)),
			Basic())
	}),
})}
