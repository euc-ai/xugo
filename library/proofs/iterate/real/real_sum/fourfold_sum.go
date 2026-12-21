package real_sum

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/real/real_ring"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// FourfoldSum — a sum over the words of four digits, the i-th taken from
// X(i), is the fourfold sum over the digits one at a time: the digits are
// peeled off in order, each word over {0, 1, 2, 3} being its first digit laid
// over a word on the indices after it.
var FourfoldSum = fourfoldSumThm{family.Add(registry.ProofEntry{
	Name: "FourfoldSum",
	Key:  "prop_f59c9f56a5bba27b",
	Build: family.Sections(Statement{
		Binders: "∀X:(num → set(num)). ∀φ:(num → num → num → num → real).",
		Hypotheses: []string{
			"∀i:num. i < 4 ⇒ finite(X(i))",
		},
		Conclusion: "Σ_{t∈indexed_functions({i:num | i < 4}, λi:num. 0, X)} φ(t(0), t(1), t(2), t(3)) = " +
			"Σ_{p∈X(0)} Σ_{q∈X(1)} Σ_{r∈X(2)} Σ_{v∈X(3)} φ(p, q, r, v)",
	},
		func(ctx *Script, headline string) *GoalStackNode {

			// A word over insert(a, K), a new index, is its value at a laid over a
			// word over K: the commutative-monoid sum over such words, read in the
			// reals.
			peel := ctx.Lemma(Statement{
				Binders: "∀K:set(num). ∀a:num. ∀X:(num → set(num)). ∀F:((num → num) → real).",
				Hypotheses: []string{
					"finite(K)",
					"a ∉ K",
					"∀i:num. i ∈ insert(a, K) ⇒ finite(X(i))",
				},
				Conclusion: "Σ_{f∈indexed_functions(insert(a, K), λi:num. 0, X)} F(f) = " +
					"Σ_{v∈X(a)} Σ_{f∈indexed_functions(K, λi:num. 0, X)} F(λi:num. COND(i = a, v, f(i)))",
			},
				func(
					arg *Argument,
					K *Expr[Set[Nat]],
					a *Expr[Nat],
					X *Arrow[Nat, Set[Nat]],
					F *Arrow[Fun[Nat, Nat], Real],
					finiteK, fresh, finiteFactors Fact,
				) {
					additive := arg.Have(
						"real addition is a commutative monoid on the reals",
						"comm_monoid_on(𝕌, real_add, &0)",
						By(real_ring.AddMonoid, comm_monoid.CommMonoidOnUniverse))
					finite := arg.Have(
						"the new factor and both sets of words are finite",
						"finite(X(a)) ∧ "+
							"finite(indexed_functions(K, λi:num. 0, X)) ∧ "+
							"finite(indexed_functions(insert(a, K), λi:num. 0, X))",
						By(
							finiteK,
							finiteFactors,
							indexed_functions.IndexedFunctionsFinite,
							finite_set.FiniteInsert,
							set_basic.InInsert))
					folded := arg.Have(
						"sum over the value at a, then over the words on K",
						"module_sum(real_add, &0, indexed_functions(insert(a, K), λi:num. 0, X), F) = "+
							"module_sum(real_add, "+
							"    &0, "+
							"    X(a), "+
							"    λv:num. "+
							"        module_sum(real_add, "+
							"            &0, "+
							"            indexed_functions(K, λi:num. 0, X), "+
							"            λf:(num → num). F(λi:num. COND(i = a, v, f(i)))))",
						By(
							finiteK,
							fresh,
							finiteFactors,
							At(
								finite_sum.ModuleSumIndexedFunctionsInsert.Read(additive),
								K,
								a,
								arg.TermAs[Fun[Nat, Nat]]("λi:num. 0"),
								X,
								F),
							set_basic.InUniv))
					inner := arg.Have(
						"each inner sum is a real sum",
						"∀v:num. "+
							"    module_sum(real_add, "+
							"        &0, "+
							"        indexed_functions(K, λi:num. 0, X), "+
							"        λf:(num → num). F(λi:num. COND(i = a, v, f(i)))) = "+
							"    Σ_{f∈indexed_functions(K, λi:num. 0, X)} F(λi:num. COND(i = a, v, f(i)))",
						By(finite, RealModuleSum))
					// The finiteness of the three sets, each on its own, lets the module sums below be read as real sums.
					arg.Conjuncts(
						finite,
						"the new factor is finite",
						"the words on K are finite",
						"the words on insert(a, K) are finite")
					arg.Show(
						"read the outer and the inner sums in the reals",
						By(arg.Simplified(folded, Fwd(RealModuleSum), Fwd(inner))))
				})

			segment := fourIndices(ctx)
			fresh := freshIndices(ctx)

			return ctx.Theorem(headline,
				func(
					a *Argument,
					X *Arrow[Nat, Set[Nat]],
					φ *Expr[Fun[Nat, Fun3[Nat, Nat, Nat, Real]]],
					finite Fact,
				) {
					a.Do(Simp(Fwd(segment)))
					factors := a.Have(
						"the digit sets are finite on {0, 1, 2, 3} and on each of its tails",
						"(∀i:num. i ∈ {0, 1, 2, 3} ⇒ finite(X(i))) ∧ "+
							"(∀i:num. i ∈ {1, 2, 3} ⇒ finite(X(i))) ∧ "+
							"(∀i:num. i ∈ {2, 3} ⇒ finite(X(i))) ∧ "+
							"(∀i:num. i ∈ {3} ⇒ finite(X(i)))",
						ByArith(finite, set_basic.InInsert, set_basic.NotInEmpty))
					noWords := a.Have(
						"over no index there is the one word, zero",
						"indexed_functions(∅⟨A:num⟩, λi:num. 0, X) = {λi:num. 0}",
						BySets(indexed_functions.IndexedFunctionsDef, set_basic.NotInEmpty, set_basic.InSing))
					single := a.Have(
						"a sum over that one word is its term",
						"∀e:real. Σ_{f∈{λi:num. 0}} e = e",
						By(Clauses, finite_set.FiniteRules, set_basic.NotInEmpty, real_ring.AddRightId))
					first := a.Have(
						"peel the digit at 0",
						"Σ_{t∈indexed_functions({0, 1, 2, 3}, λi:num. 0, X)} φ(t(0), t(1), t(2), t(3)) = "+
							"Σ_{p∈X(0)} Σ_{f∈indexed_functions({1, 2, 3}, λi:num. 0, X)} φ(p, f(1), f(2), f(3))",
						By(
							fresh,
							factors,
							At(
								peel,
								a.TermAs[Set[Nat]]("{1, 2, 3}"),
								a.TermAs[Nat]("0"),
								X,
								a.TermAs[Fun[Fun[Nat, Nat], Real]]("λt:(num → num). φ(t(0), t(1), t(2), t(3))"))))
					second := a.Have(
						"then the digit at 1",
						"∀p:num. "+
							"    Σ_{f∈indexed_functions({1, 2, 3}, λi:num. 0, X)} φ(p, f(1), f(2), f(3)) = "+
							"    Σ_{q∈X(1)} Σ_{f∈indexed_functions({2, 3}, λi:num. 0, X)} φ(p, q, f(2), f(3))",
						Derive(func(b *Argument) {
							b.FixAs[Nat]("p")
							b.Show(
								"lay the digit at 1 over the words on {2, 3}",
								By(
									fresh,
									factors,
									At(
										peel,
										b.TermAs[Set[Nat]]("{2, 3}"),
										b.TermAs[Nat]("1"),
										X,
										b.TermAs[Fun[Fun[Nat, Nat], Real]]("λf:(num → num). φ(p, f(1), f(2), f(3))"))))
						}))
					third := a.Have(
						"then the digit at 2",
						"∀p q:num. "+
							"    Σ_{f∈indexed_functions({2, 3}, λi:num. 0, X)} φ(p, q, f(2), f(3)) = "+
							"    Σ_{r∈X(2)} Σ_{f∈indexed_functions({3}, λi:num. 0, X)} φ(p, q, r, f(3))",
						Derive(func(b *Argument) {
							b.FixAs[Nat]("p")
							b.FixAs[Nat]("q")
							b.Show(
								"lay the digit at 2 over the words on {3}",
								By(
									fresh,
									factors,
									At(
										peel,
										b.TermAs[Set[Nat]]("{3}"),
										b.TermAs[Nat]("2"),
										X,
										b.TermAs[Fun[Fun[Nat, Nat], Real]]("λf:(num → num). φ(p, q, f(2), f(3))"))))
						}))
					last := a.Have(
						"and the digit at 3, over the one empty word",
						"∀p q r:num. "+
							"    Σ_{f∈indexed_functions({3}, λi:num. 0, X)} φ(p, q, r, f(3)) = Σ_{v∈X(3)} φ(p, q, r, v)",
						Derive(func(b *Argument) {
							b.FixAs[Nat]("p")
							b.FixAs[Nat]("q")
							b.FixAs[Nat]("r")
							laid := b.Have(
								"lay the digit at 3 over the words on no index",
								"Σ_{f∈indexed_functions({3}, λi:num. 0, X)} φ(p, q, r, f(3)) = "+
									"Σ_{v∈X(3)} Σ_{f∈indexed_functions(∅⟨A:num⟩, λi:num. 0, X)} φ(p, q, r, v)",
								By(
									fresh,
									factors,
									At(
										peel,
										b.TermAs[Set[Nat]]("∅⟨A:num⟩"),
										b.TermAs[Nat]("3"),
										X,
										b.TermAs[Fun[Fun[Nat, Nat], Real]]("λf:(num → num). φ(p, q, r, f(3))"))))
							b.Show(
								"the sum over the one empty word is its term",
								By(b.Simplified(laid, Fwd(noWords), Fwd(single))))
						}))
					a.Show(
						"peel the four digits in turn",
						By(a.Simplified(first, Fwd(second), Fwd(third), Fwd(last))))
				})
		}),
})}

// fourIndices — the indices below 4 are 0, 1, 2 and 3.
func fourIndices(ctx *Script) *GoalStackNode {
	return ctx.Lemma("{i:num | i < 4} = {0, 1, 2, 3}",
		func(a *Argument) {
			a.Do(
				Simp(Fwd(set_basic.Extension), Fwd(set_basic.InInsert), Fwd(set_basic.NotInEmpty)),
				StripQuant(),
				ByArith(set_basic.InInsert))
		})
}

// freshIndices — each of the indices 0, 1, 2, 3 is new to the finitely many indices after it.
func freshIndices(ctx *Script) *GoalStackNode {
	return ctx.Lemma(
		"finite({1, 2, 3}) ∧ "+
			"0 ∉ {1, 2, 3} ∧ "+
			"finite({2, 3}) ∧ "+
			"1 ∉ {2, 3} ∧ "+
			"finite({3}) ∧ "+
			"2 ∉ {3} ∧ "+
			"finite(∅⟨A:num⟩) ∧ "+
			"3 ∉ ∅⟨A:num⟩",
		func(a *Argument) {
			first := a.Have(
				"0 and 1 are new to the indices after them, finitely many",
				"finite({1, 2, 3}) ∧ 0 ∉ {1, 2, 3} ∧ finite({2, 3}) ∧ 1 ∉ {2, 3}",
				ByArith(finite_set.FiniteRules, set_basic.InInsert, set_basic.NotInEmpty))
			second := a.Have(
				"so is 2",
				"finite({3}) ∧ 2 ∉ {3}",
				ByArith(finite_set.FiniteRules, set_basic.InInsert, set_basic.NotInEmpty))
			last := a.Have(
				"and 3",
				"finite(∅⟨A:num⟩) ∧ 3 ∉ ∅⟨A:num⟩",
				ByArith(finite_set.FiniteRules, set_basic.InInsert, set_basic.NotInEmpty))
			a.Show(
				"the three facts together",
				By(first, second, last))
		})
}
