package int_bounds

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_ring"
	"github.com/euc-ai/xugo/library/proofs/iterate/int/int_product"
	"github.com/euc-ai/xugo/library/proofs/iterate/int/int_sum"
	"github.com/euc-ai/xugo/library/proofs/iterate/monoidal"
	"github.com/euc-ai/xugo/library/proofs/iterate/nat/nat_product"
	"github.com/euc-ai/xugo/library/proofs/iterate/nat/nat_sum"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// IntIndexedProductsSum — summing the product of integer weights q(k, y(k)) over every assignment
// y of a value in the finite set X(k) to each index k of a finite K gives the product over K of
// the sums of the weights. In a commutative ring a finite product of finite sums is the sum over
// the assignments of the products (comm_ring.ProductOfSumsOn); read in the ring of integers, its
// folds over the finite sets K, X(k) and the assignments are the integer products and sums.
var IntIndexedProductsSum = intIndexedProductsSumThm{family.Add(registry.ProofEntry{
	Name: "IntIndexedProductsSum",
	Key:  "prop_22c7bc48845db92c",
	Build: family.Theorem(Statement{
		Binders: "∀K:set(A). ∀X:(A → set(B)). ∀z:(A → B). ∀q:(A → B → int).",
		Hypotheses: []string{
			"finite(K)",
			"∀i:A. i ∈ K ⇒ finite(X(i))",
		},
		Conclusion: "Σ_{y∈indexed_functions(K, z, X)} (Π_{k∈K} q(k, y(k))) = Π_{k∈K} Σ_{x∈X(k)} q(k, x)",
	},
		func(
			a *Argument,
			K *Expr[Set[A]],
			X *Arrow2[A, B, Bool],
			z *Arrow[A, B],
			q *Arrow2[A, B, Int],
			finiteK, finiteFactors Fact,
		) {
			ringLaw := a.Have(
				"in the ring of integers the product over K of the "+
					"sums is the sum over the assignments of the products",
				"module_sum(int_mul, 1, K, λk:A. module_sum(int_add, 0, X(k), q(k))) = "+
					"module_sum(int_add, "+
					"    0, "+
					"    indexed_functions(K, z, X), "+
					"    λy:(A → B). module_sum(int_mul, 1, K, λk:A. q(k, y(k))))",
				By(
					finiteK,
					finiteFactors,
					comm_ring.ProductOfSumsOn.Read(int_ring.CommRingOn).At(K, z, X, q),
					set_basic.InUniv))
			sums := a.Have(
				"over the finite set X(k) the fold of the weights is their integer sum",
				"∀k:A. k ∈ K ⇒ module_sum(int_add, 0, X(k), q(k)) = Σ_{x∈X(k)} q(k, x)",
				By(finiteFactors, int_sum.IntModuleSum))
			productOfSums := a.Have(
				"so the product over the finite set K of those folds is the integer product of the sums",
				"module_sum(int_mul, 1, K, λk:A. module_sum(int_add, 0, X(k), q(k))) = Π_{k∈K} Σ_{x∈X(k)} q(k, x)",
				Unfold(int_product.IntProductDef),
				By(
					finiteK,
					sums,
					finite_sum.ModuleSumIteratedOp.Read(int_ring.MulMonoid).At(
						K, a.TermAs[Fun[A, Int]]("λk:A. module_sum(int_add, 0, X(k), q(k))")),
					monoidal.Congruence,
					int_ring.MonoidalMul))
			products := a.Have(
				"along an assignment the fold of the weights over K is their integer product",
				"∀y:(A → B). module_sum(int_mul, 1, K, λk:A. q(k, y(k))) = Π_{k∈K} q(k, y(k))",
				Unfold(int_product.IntProductDef),
				By(finiteK, finite_sum.ModuleSumIteratedOp.Read(int_ring.MulMonoid)))
			sumOfProducts := a.Have(
				"and over the assignments, finitely many, the fold of those products is their integer sum",
				"module_sum(int_add, "+
					"    0, "+
					"    indexed_functions(K, z, X), "+
					"    λy:(A → B). module_sum(int_mul, 1, K, λk:A. q(k, y(k)))) = "+
					"Σ_{y∈indexed_functions(K, z, X)} Π_{k∈K} q(k, y(k))",
				By(
					finiteK,
					finiteFactors,
					products,
					indexed_functions.IndexedFunctionsFinite.At(K, z, X),
					int_sum.IntModuleSum.At(
						a.TermAs[Fun[Fun[A, B], Int]]("λy:(A → B). Π_{k∈K} q(k, y(k))"),
						a.TermAs[Set[Fun[A, B]]]("indexed_functions(K, z, X)"))))
			a.Show(
				"the ring law read at the integer sums and products",
				By(ringLaw, productOfSums, sumOfProducts))
		}),
})}

// JointLabels — a product over the indices of sums over labellings is one sum over the joint
// labellings: for finite J, P(i) and Λ(i), the tuples choosing a labelling of Λ(i) at every index
// are finitely many, at most 2 to the sum of the g(i) when Λ(i) has at most 2^g(i) labellings,
// and the product over i of the sums over y in Λ(i) of the products over x in P(i) of φ(i, y, x)
// is the sum over the tuples y of the products over the pairs (i, x) of φ(i, y(i), x). The tuples
// number the product of the card(Λ(i)), and n ↦ 2ⁿ carries the sum of the g(i) to the product of
// the 2^g(i); a product of sums is the sum over the tuples of the products of the chosen terms,
// and each such double product over an index and a point runs over the pairs.
var JointLabels = jointLabelsThm{family.Add(registry.ProofEntry{
	Name: "JointLabels",
	Key:  "prop_f78e938390d2cb4e",
	Build: family.Theorem(Statement{
		Binders: "∀J:set(A). ∀P:(A → set(C)). ∀Λ:(A → set(E)). ∀ζ:(A → E). ∀g:(A → num).",
		Hypotheses: []string{
			"finite(J)",
			"∀i:A. i ∈ J ⇒ finite(P(i))",
			"∀i:A. i ∈ J ⇒ finite(Λ(i)) ∧ card(Λ(i)) ≤ 2 ^ g(i)",
		},
		Conclusion: "finite(indexed_functions(J, ζ, Λ)) ∧ " +
			"card(indexed_functions(J, ζ, Λ)) ≤ 2 ^ (Σ_{i∈J} g(i)) ∧ " +
			"(∀φ:(A → E → C → int). " +
			"    Π_{i∈J} Σ_{y∈Λ(i)} Π_{x∈P(i)} φ(i, y, x) = " +
			"    Σ_{y∈indexed_functions(J, ζ, Λ)} Π_{p∈«pairs»} φ(fst(p), y(fst(p)), snd(p)))",
		Abbrev: Abbrev{
			{Name: "pairs", Text: "{p:prod(A, C) | fst(p) ∈ J ∧ snd(p) ∈ P(fst(p))}"},
		},
	},
		func(
			arg *Argument,
			J *Expr[Set[A]],
			P *Arrow[A, Set[C]],
			Λ *Arrow[A, Set[E]],
			ζ *Arrow[A, E],
			g *Arrow[A, Nat],
			finiteJ, finiteP, labels Fact,
		) {
			tuples := arg.TermAs[Set[Fun[A, E]]]("indexed_functions(J, ζ, Λ)")
			counted := arg.Have(
				"the tuples are finitely many, and their number is the product of the numbers of labellings",
				"finite(indexed_functions(J, ζ, Λ)) ∧ card(indexed_functions(J, ζ, Λ)) = Π_{i∈J} card(Λ(i))",
				By(finiteJ, labels, nat_product.HasSizeIndexedFunctions.At(J, ζ, Λ), cardinality.HasSizeDef))
			bounded := arg.Have(
				"factor by factor, that product is at most the product of the 2^g(i)",
				"Π_{i∈J} card(Λ(i)) ≤ Π_{i∈J} 2 ^ g(i)",
				By(
					finiteJ,
					labels,
					nat_product.NatProductMonotone.At(
						J,
						arg.TermAs[Fun[A, Nat]]("λi:A. card(Λ(i))"),
						arg.TermAs[Fun[A, Nat]]("λi:A. 2 ^ g(i)"))))
			power := arg.Have(
				"which is 2 to the sum of the g(i), n ↦ 2ⁿ carrying sums to products",
				"2 ^ (Σ_{i∈J} g(i)) = Π_{i∈J} 2 ^ g(i)",
				Unfold(nat_sum.NatSumDef),
				Unfold(nat_product.NatProductDef),
				Derive(func(sub *Argument) {
					unit := sub.Have(
						"2⁰ = 1: the unit of addition goes to the unit of multiplication",
						"2 ^ neutral_elem(+) = neutral_elem(*)",
						ByArith(nat_sum.NeutralNatAdd, nat_product.NeutralNatMul))
					additive := sub.Have(
						"2 to a sum is the product of the two powers",
						"∀m n:num. 2 ^ (m + n) = 2 ^ m * 2 ^ n",
						By(At(nat_arith.PowAdd, sub.TermAs[Nat]("2"))))
					sub.Show(
						"so the fold of the exponents goes to the fold of the powers",
						By(
							finiteJ,
							unit,
							additive,
							Where(monoidal.Homomorphic, "h", sub.TermAs[Fun[Nat, Nat]]("λn:num. 2 ^ n")).Where(
								"s", J).Where(
								"F", g),
							nat_sum.MonoidalNatAdd,
							nat_product.MonoidalNatMul))
				}))
			few := arg.Have(
				"so there are at most 2 to the sum of the g(i) tuples",
				"card(indexed_functions(J, ζ, Λ)) ≤ 2 ^ (Σ_{i∈J} g(i))",
				ByArith(counted, bounded, power))
			pairProducts := arg.Have(
				"a double product over an index and a point of its set is the product over the pairs",
				"∀f:(A → C → int). Π_{i∈J} Π_{x∈P(i)} f(i, x) = Π_{p∈«pairs»} f(fst(p), snd(p))",
				By(finiteJ, finiteP, At(PairSums, J, P)))
			expanded := arg.Have(
				"the product of the sums is the sum over the tuples of the products over the pairs",
				"∀φ:(A → E → C → int). "+
					"    Π_{i∈J} Σ_{y∈Λ(i)} Π_{x∈P(i)} φ(i, y, x) = "+
					"    Σ_{y∈indexed_functions(J, ζ, Λ)} Π_{p∈«pairs»} φ(fst(p), y(fst(p)), snd(p))",
				Derive(func(sub *Argument) {
					sub.FixAs[Fun3[A, E, C, Int]]("φ")
					distributed := sub.Have(
						"a product of sums is the sum over the tuples of the products of the chosen terms",
						"Σ_{y∈indexed_functions(J, ζ, Λ)} (Π_{i∈J} Π_{x∈P(i)} φ(i, y(i), x)) = "+
							"Π_{i∈J} Σ_{y∈Λ(i)} Π_{x∈P(i)} φ(i, y, x)",
						By(
							finiteJ,
							labels,
							At(
								IntIndexedProductsSum,
								J,
								Λ,
								ζ,
								sub.TermAs[Fun2[A, E, Int]]("λi:A. λy:E. Π_{x∈P(i)} φ(i, y, x)"))))
					overPairs := sub.Have(
						"for each tuple the double product of its terms is the product over the pairs",
						"∀y:(A → E). Π_{i∈J} Π_{x∈P(i)} φ(i, y(i), x) = Π_{p∈«pairs»} φ(fst(p), y(fst(p)), snd(p))",
						Derive(func(inner *Argument) {
							inner.FixAs[Fun[A, E]]("y")
							inner.Show(
								"the double product of the terms x ↦ φ(i, y(i), x)",
								By(pairProducts.At(inner.TermAs[Fun2[A, C, Int]]("λi:A. λx:C. φ(i, y(i), x)"))))
						}))
					sub.Show(
						"so, term by term, the sum over the tuples is the sum of the products over the pairs",
						By(
							distributed,
							overPairs,
							int_sum.Congruence.At(
								tuples,
								sub.TermAs[Fun[Fun[A, E], Int]]("λy:(A → E). Π_{i∈J} Π_{x∈P(i)} φ(i, y(i), x)"),
								sub.TermAs[Fun[Fun[A, E], Int]]("λy:(A → E). Π_{p∈«pairs»} φ(fst(p), y(fst(p)), snd(p))"))))
				}))
			arg.Show(
				"finitely many tuples, at most 2 to the sum of the g(i), carrying the product of the sums",
				By(counted, few, expanded))
		}),
})}
