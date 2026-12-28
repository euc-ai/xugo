// rectangular_product.go — a finite sum indexed by the segment below
// m · n is read as a double sum over the columns below n and the rows
// below m, the summand taken at the linear index i · n + j.

package finite_sum

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_div_mod"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_product"
	"github.com/euc-ai/xugo/library/registry"
)

// RectangularProduct — the sum of F over the indices below m · n is the
// sum over the columns j below n of the sums over the rows i below m of
// F at the linear index i · n + j. The linear index maps the pairs (j, i)
// of the rectangle onto the segment below m · n, bijectively since the
// remainder and the quotient by n invert it, so the sum over the segment
// is the sum over the rectangle of F at the linear index (ModuleSumImage),
// which is the double sum (ModuleSumCross).
var RectangularProduct = rectangularProductThm{family.Add(registry.ProofEntry{
	Name: "RectangularProduct",
	Key:  "prop_b9c8caef596ba432",
	Build: comm_monoid.CommMonoidOn.Law(Statement{
		Binders:    "∀F:(num → A). ∀m n:num.",
		Hypotheses: []string{"∀q:num. q < m * n ⇒ F(q) ∈ c"},
		Conclusion: "module_sum(op, e, {q:num | q < m * n}, F) = " +
			"module_sum(op, " +
			"    e, " +
			"    {j:num | j < n}, " +
			"    λj:num. module_sum(op, e, {i:num | i < m}, λi:num. F(i * n + j)))",
	},
		func(
			a *Argument,
			monoid comm_monoid.CommMonoidFact[on.C],
			F *Arrow[Nat, A],
			m, n *Expr[Nat],
			scalar Fact,
		) {
			bound := a.Have(
				"Row and column indices give a valid linear index",
				"∀i j:num. i < m ∧ j < n ⇒ i * n + j < m * n",
				Derive(func(a *Argument) {
					a.Fix()
					a.Fix()
					pair := a.Assume()
					row := a.Have(
						"The next row starts no later than the end",
						"i + 1 ≤ m",
						ByArith(pair))
					scale := a.Have(
						"Multiply by the row length",
						"(i + 1) * n ≤ m * n",
						ByArith(row))
					a.Do(ByArith(pair, scale))
				}))
			decode := a.Have(
				"Division recovers both coordinates of a pair",
				Statement{
					Binders:    "∀x:prod(num, num).",
					Hypotheses: []string{"x ∈ set_cross({j:num | j < n}, {i:num | i < m})"},
					Conclusion: "(λq:num. (rem(q, n), div(q, n)))((λx:prod(num, num). snd(x) * n + fst(x))(x)) = x ∧ " +
						"(λx:prod(num, num). snd(x) * n + fst(x))(x) ∈ {q:num | q < m * n}",
				},
				Derive(func(a *Argument) {
					a.Fix()
					member := a.Assume()
					valid := a.Have(
						"Both coordinates are in range",
						"fst(x) < n ∧ snd(x) < m",
						BySets(
							member,
							At(
								set_product.InCrossProjections, a.Term("{j:num | j < n}"), a.Term("{i:num | i < m}"), a.Term("x"))))
					a.Do(SplitConj(Case(
						"Recover both coordinates",
						By(
							valid,
							At(nat_div_mod.DivModMultAdd, n, a.Term("fst(x)"), a.Term("snd(x)")),
							pairs.PairEta)), Case(
						"The encoded index is in range",
						By(valid, At(bound, a.Term("snd(x)"), a.Term("fst(x)"))))))
				}))
			encode := a.Have(
				"The quotient and remainder recover the original index",
				Statement{
					Binders:    "∀q:num.",
					Hypotheses: []string{"q ∈ {q:num | q < m * n}"},
					Conclusion: "(λx:prod(num, num). snd(x) * n + fst(x))((λq:num. (rem(q, n), div(q, n)))(q)) = q ∧ " +
						"(λq:num. (rem(q, n), div(q, n)))(q) ∈ set_cross({j:num | j < n}, {i:num | i < m})",
				},
				Derive(func(a *Argument) {
					a.Fix()
					member := a.Assume()
					inside := a.Have(
						"This index lies in the rectangle",
						"q < m * n",
						BySets(member))
					nonzero := a.Have(
						"A rectangle containing this index has positive row length",
						"n ≠ 0",
						ByArith(inside))
					division := a.Have(
						"Use the quotient and remainder bounds",
						"q = div(q, n) * n + rem(q, n) ∧ rem(q, n) < n ∧ div(q, n) < m",
						ByArith(
							inside,
							nonzero,
							At(nat_div_mod.Division, a.Term("q"), n),
							At(nat_div_mod.LessEqRightDivEq, n, a.Term("q"), m)))
					a.Do(SplitConj(Case(
						"Recover the original index",
						By(division, pairs.Fst, pairs.Snd)), Case(
						"The decoded pair is in range",
						By(
							division,
							At(
								set_product.InCross,
								a.Term("{j:num | j < n}"),
								a.Term("{i:num | i < m}"),
								a.Term("rem(q, n)"),
								a.Term("div(q, n)"))))))
				}))
			bijection := a.Have(
				"Linear indexing maps the rectangle bijectively onto the segment",
				"injective_on(set_cross({j:num | j < n}, {i:num | i < m}), "+
					"    λx:prod(num, num). snd(x) * n + fst(x)) ∧ "+
					"image(λx:prod(num, num). snd(x) * n + fst(x), set_cross({j:num | j < n}, {i:num | i < m})) = "+
					"{q:num | q < m * n}",
				By(
					decode,
					encode,
					At(
						functions.TwoSidedInverseBijection,
						a.Term("set_cross({j:num | j < n}, {i:num | i < m})"),
						a.Term("{q:num | q < m * n}"),
						a.Term("λx:prod(num, num). snd(x) * n + fst(x)"),
						a.Term("λq:num. (rem(q, n), div(q, n))"))))
			finite := a.Have(
				"The index sets are finite",
				"finite({j:num | j < n}) ∧ "+
					"finite({i:num | i < m}) ∧ "+
					"finite(set_cross({j:num | j < n}, {i:num | i < m}))",
				By(
					At(num_segment.FiniteBelowStrict, n),
					At(num_segment.FiniteBelowStrict, m),
					At(finite_set.FiniteProduct, a.Term("{j:num | j < n}"), a.Term("{i:num | i < m}"))))
			values := a.Have(
				"The summand at a linear index lies in the monoid",
				Statement{
					Binders:    "∀x:prod(num, num).",
					Hypotheses: []string{"x ∈ set_cross({j:num | j < n}, {i:num | i < m})"},
					Conclusion: "F((λx:prod(num, num). snd(x) * n + fst(x))(x)) ∈ c",
				},
				By(decode, scalar))
			factors := a.Have(
				"Each inner sum has its summands in the monoid",
				"∀j i:num. j ∈ {j:num | j < n} ∧ i ∈ {i:num | i < m} ⇒ F(i * n + j) ∈ c",
				By(bound, scalar))
			a.Do(By(
				factors,
				values,
				bijection,
				finite,
				ModuleSumImage.Read(monoid).At(
					a.TermAs[Set[Prod[Nat, Nat]]]("set_cross({j:num | j < n}, {i:num | i < m})"),
					a.TermAs[Fun[Prod[Nat, Nat], Nat]]("λx:prod(num, num). snd(x) * n + fst(x)"),
					F),
				ModuleSumCross.Read(monoid).At(
					a.TermAs[Set[Nat]]("{j:num | j < n}"),
					a.TermAs[Set[Nat]]("{i:num | i < m}"),
					a.TermAs[Fun2[Nat, Nat, A]]("λj i:num. F(i * n + j)"))))
		}),
})}
