package real_product

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/iterate/monoidal"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/real/real_ring"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// IndexedProductsSum — summing the product of coordinate weights q(k, y(k)) over every assignment
// y of a value in the finite set X(k) to each index k of a finite K gives the product over K of
// the coordinate sums. In a commutative ring a finite product of finite sums is the sum over the
// assignments of the products (comm_ring.ProductOfSumsOn); read in the ring of reals, its folds
// over the finite sets K, X(k) and the assignments are the real products and sums.
var IndexedProductsSum = indexedProductsSumThm{family.Add(registry.ProofEntry{
	Name: "IndexedProductsSum",
	Key:  "prop_e7e8e77e62be1843",
	Build: family.Theorem(Statement{
		Binders:    "∀K:set(A). ∀X:(A → set(B)). ∀z:(A → B). ∀q:(A → B → real).",
		Hypotheses: []string{"finite(K)", "∀i:A. i ∈ K ⇒ finite(X(i))"},
		Conclusion: "Σ_{y∈indexed_functions(K, z, X)} Π_{k∈K} q(k, y(k)) = Π_{k∈K} Σ_{x∈X(k)} q(k, x)",
	}, func(
		a *Argument, K *Expr[Set[A]], X *Arrow2[A, B, Bool], z *Arrow[A, B], q *Arrow2[A, B, Real],
		finiteK, finiteFactors Fact,
	) {
		ringLaw := a.Have(
			"in the ring of reals the product over K of the "+
				"sums is the sum over the assignments of the products",
			"module_sum(real_mul, &1, K, λk:A. module_sum(real_add, &0, X(k), q(k))) = "+
				"module_sum(real_add, "+
				"    &0, "+
				"    indexed_functions(K, z, X), "+
				"    λy:(A → B). module_sum(real_mul, &1, K, λk:A. q(k, y(k))))",
			By(
				finiteK,
				finiteFactors,
				comm_ring.ProductOfSumsOn.Read(real_ring.CommRingOn).At(K, z, X, q),
				set_basic.InUniv))
		sums := a.Have(
			"over the finite set X(k) the fold of the weights is their real sum",
			"∀k:A. k ∈ K ⇒ module_sum(real_add, &0, X(k), q(k)) = Σ_{x∈X(k)} q(k, x)",
			By(finiteFactors, real_sum.RealModuleSum))
		productOfSums := a.Have(
			"so the product over the finite set K of those folds is the real product of the sums",
			"module_sum(real_mul, &1, K, λk:A. module_sum(real_add, &0, X(k), q(k))) = "+
				"Π_{k∈K} Σ_{x∈X(k)} q(k, x)",
			Unfold(RealProductDef),
			By(
				finiteK,
				sums,
				finite_sum.ModuleSumIteratedOp.Read(real_ring.MulMonoid).At(
					K, a.TermAs[Fun[A, Real]]("λk:A. module_sum(real_add, &0, X(k), q(k))")),
				monoidal.Congruence,
				real_ring.MonoidalMul))
		products := a.Have(
			"along an assignment the fold of the weights over K is their real product",
			"∀y:(A → B). module_sum(real_mul, &1, K, λk:A. q(k, y(k))) = Π_{k∈K} q(k, y(k))",
			Unfold(RealProductDef),
			By(finiteK, finite_sum.ModuleSumIteratedOp.Read(real_ring.MulMonoid)))
		sumOfProducts := a.Have(
			"and over the assignments, finitely many, the fold of those products is their real sum",
			"module_sum(real_add, "+
				"    &0, "+
				"    indexed_functions(K, z, X), "+
				"    λy:(A → B). module_sum(real_mul, &1, K, λk:A. q(k, y(k)))) = "+
				"Σ_{y∈indexed_functions(K, z, X)} Π_{k∈K} q(k, y(k))",
			By(
				finiteK,
				finiteFactors,
				products,
				indexed_functions.IndexedFunctionsFinite.At(K, z, X),
				real_sum.RealModuleSum.At(
					a.TermAs[Fun[Fun[A, B], Real]]("λy:(A → B). Π_{k∈K} q(k, y(k))"),
					a.TermAs[Set[Fun[A, B]]]("indexed_functions(K, z, X)"))))
		a.Show(
			"the ring law read at the real sums and products",
			By(ringLaw, productOfSums, sumOfProducts))
	}),
})}
