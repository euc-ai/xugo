package int_bounds

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_ring"
	"github.com/euc-ai/xugo/library/proofs/iterate/int/int_product"
	"github.com/euc-ai/xugo/library/proofs/iterate/int/int_sum"
	"github.com/euc-ai/xugo/library/proofs/iterate/monoidal"
	"github.com/euc-ai/xugo/library/proofs/iterate/nat/nat_sum"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/registry"
)

// PairSums — a double sum or product over an index i of a finite J and a point x of a finite
// P(i) is the sum or product over the pairs (i, x), which are finitely many. The pairs are the
// index set of Fubini's iterated operation (monoidal.Fubini), read at the sum of naturals, at
// the sum of integers and at the product of integers.
var PairSums = pairSumsThm{family.Add(registry.ProofEntry{
	Name: "PairSums",
	Key:  "prop_52092f8da8335dbd",
	Build: family.Theorem(Statement{
		Binders: "∀J:set(A). ∀P:(A → set(B)).",
		Hypotheses: []string{
			"finite(J)",
			"∀i:A. i ∈ J ⇒ finite(P(i))",
		},
		Conclusion: "finite(«pairs») ∧ " +
			"(∀f:(A → B → num). Σ_{i∈J} Σ_{x∈P(i)} f(i, x) = Σ_{p∈«pairs»} f(fst(p), snd(p))) ∧ " +
			"(∀f:(A → B → int). Σ_{i∈J} Σ_{x∈P(i)} f(i, x) = Σ_{p∈«pairs»} f(fst(p), snd(p))) ∧ " +
			"(∀f:(A → B → int). Π_{i∈J} Π_{x∈P(i)} f(i, x) = Π_{p∈«pairs»} f(fst(p), snd(p)))",
		Abbrev: Abbrev{
			{Name: "pairs", Text: "{p:prod(A, B) | fst(p) ∈ J ∧ snd(p) ∈ P(fst(p))}"},
		},
	},
		func(arg *Argument, J *Expr[Set[A]], P *Arrow[A, Set[B]], finiteJ, finiteP Fact) {
			listed := arg.Have(
				"the pairs of an index and a point of its set",
				"«pairs» = {(i, x) | i:A, x:B | i ∈ J ∧ x ∈ P(i)}",
				BySets(pairs.Fst, pairs.Snd, pairs.PairEta))
			finite := arg.Have(
				"they are finitely many",
				"finite(«pairs»)",
				By(
					finiteJ,
					finiteP,
					listed,
					finite_set.FiniteProductDependent.At(
						arg.TermAs[Fun2[A, B, Prod[A, B]]]("λi:A. λx:B. (i, x)"),
						J,
						P)))
			arg.Show(
				"the pairs are finite and carry the double sums and products",
				SplitConjAll(
					Case(
						"the pairs are finitely many",
						By(finite)),
					Case(
						"a double sum of naturals is the sum over the pairs",
						Derive(func(sub *Argument) {
							f := sub.FixAs[Fun2[A, B, Nat]]("f")
							sub.Show(
								"Fubini for the sum of naturals",
								Unfold(nat_sum.NatSumDef),
								By(
									finiteJ,
									finiteP,
									listed,
									monoidal.Fubini.Read(nat_sum.MonoidalNatAdd).At(J, P, f),
									pairs.PairedLambda.At(f)))
						})),
					Case(
						"a double sum of integers is the sum over the pairs",
						Derive(func(sub *Argument) {
							f := sub.FixAs[Fun2[A, B, Int]]("f")
							sub.Show(
								"Fubini for the sum of integers",
								Unfold(int_sum.IntSumDef),
								By(
									finiteJ,
									finiteP,
									listed,
									monoidal.Fubini.Read(int_ring.MonoidalAdd).At(J, P, f),
									pairs.PairedLambda.At(f)))
						})),
					Case(
						"a double product of integers is the product over the pairs",
						Derive(func(sub *Argument) {
							f := sub.FixAs[Fun2[A, B, Int]]("f")
							sub.Show(
								"Fubini for the product of integers",
								Unfold(int_product.IntProductDef),
								By(
									finiteJ,
									finiteP,
									listed,
									monoidal.Fubini.Read(int_ring.MonoidalMul).At(J, P, f),
									pairs.PairedLambda.At(f)))
						}))))
		}),
})}
