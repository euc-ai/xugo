package disk_bundle_round

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_int_product"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/real/real_dyadic"
	"github.com/euc-ai/xugo/library/proofs/real/real_int"
	"github.com/euc-ai/xugo/library/proofs/real/real_pow"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/registry"
)

// ClipJointValue — the clipped product summed over data assignments: when at each of at most 2^k
// assignments y the factors x(y, i) of a product over I are expanded in terms 2^e·v(y, ·) shared
// by all assignments, with the bounds of ClipProduct, then 2^d times the sum of the products over
// the assignments is within 2^-n modulo 2 of the sum, over the clipped choices z, of 2^(d + Σ e)
// times the sum over the assignments of the products of the chosen v, once k + n ≤ C·w·N.
// ClipProduct clips each assignment's product within 2^-(C·w·N), the errors add up over the
// assignments (NearSum), and the sum over the assignments passes inside the sum over the
// choices, which does not depend on the assignment.
var ClipJointValue = clipJointValueThm{family.Add(registry.ProofEntry{
	Name: "ClipJointValue",
	Key:  "prop_eefaa58675e38da9",
	Build: family.Theorem(Statement{
		Binders: "∀I:set(A). " +
			"∀Y:set(E). " +
			"∀m:(A → num). " +
			"∀e:(A → num → int). " +
			"∀x:(E → A → int). " +
			"∀v:(E → A → num → int). " +
			"∀B C L w N k n:num. " +
			"∀d:int.",
		Hypotheses: []string{
			"finite(I)",
			"finite(Y)",
			"0 < B",
			"0 < w",
			"8 * B * (C + 2) ≤ L",
			"d ≤ 0",
			"card(I) ≤ N",
			"card(Y) ≤ 2 ^ k",
			"k + n ≤ C * w * N",
			"∀i:A. i ∈ I ⇒ m(i) ≤ 2 ^ (C * w)",
			"∀y:E. ∀i:A. y ∈ Y ∧ i ∈ I ⇒ |x(y, i)| ≤ 2 ^ (C * w)",
			"∀y:E. ∀i:A. ∀j:num. y ∈ Y ∧ i ∈ I ∧ j < m(i) ⇒ |v(y, i, j)| ≤ 2 ^ (C * w)",
			"∀y:E. ∀i:A. " +
				"    y ∈ Y ∧ i ∈ I ⇒ " +
				"    real_of_int(x(y, i)) = Σ_{j<m(i)} real_zpow(&2, e(i, j)) * real_of_int(v(y, i, j))",
		},
		Conclusion: "real_near(1, " +
			"    &1 / &2 ^ n, " +
			"    real_zpow(&2, d) * real_of_int(Σ_{y∈Y} Π_{i∈I} x(y, i)), " +
			"    Σ_{z∈«clipped»} real_zpow(&2, «exponent»(z)) * real_of_int(Σ_{y∈Y} Π_{i∈I} v(y, i, z(i))))",
		Abbrev: Abbrev{
			{Name: "range", Text: "λi:A. {j:num | j < m(i)}"},
			{Name: "choices", Text: "indexed_functions(I, λi:A. 0, «range»)"},
			{Name: "low shifts", Text: "λz:A → num. {i:A | i ∈ I ∧ 2 * e(i, z(i)) ≤ -(L * w)}"},
			{Name: "exponent", Text: "λz:A → num. d + Σ_{i∈I} e(i, z(i))"},
			{Name: "clipped", Text: "{z:A → num | " +
				"    z ∈ «choices» ∧ -(L * w * N) ≤ d ∧ B * card(«low shifts»(z)) ≤ N ∧ «exponent»(z) ≤ 0}"},
		},
	},
		func(
			a *Argument,
			I *Expr[Set[A]],
			Y *Expr[Set[E]],
			m *Arrow[A, Nat],
			e *Arrow2[A, Nat, Int],
			x *Arrow2[E, A, Int],
			v *Expr[Fun3[E, A, Nat, Int]],
			B, C, L, w, N, k, n *Expr[Nat],
			d *Expr[Int],
			finiteI, finiteY, positiveB, positiveW, wide, nonpositive, few, assignments, room, short, boundedX,
			boundedV, expansions Fact,
		) {
			realBound := a.Have(
				"each factor is at most 2^(C·w) as a real number",
				"∀y:E. ∀i:A. y ∈ Y ∧ i ∈ I ⇒ |real_of_int(x(y, i))| ≤ &2 ^ (C * w)",
				By(boundedX, real_int.AbsBridge, real_int.LessEqBridge, real_int.OfNumBridge, real_pow.OfNumPow))
			clippedEach := a.Have(
				"at each assignment ClipProduct clips the product of its factors within 2^-(C·w·N)",
				Statement{
					Binders: "∀y:E.",
					Hypotheses: []string{
						"y ∈ Y",
					},
					Conclusion: "real_near(1, " +
						"    &1 / &2 ^ (C * w * N), " +
						"    real_zpow(&2, d) * Π_{i∈I} real_of_int(x(y, i)), " +
						"    Σ_{z∈«clipped»} real_zpow(&2, «exponent»(z)) * real_of_int(Π_{i∈I} v(y, i, z(i))))",
				},
				Derive(func(b *Argument) {
					b.FixAs[E]("y")
					inY := b.Assume()
					b.Show(
						"the factors of y and the terms 2^e·v(y, ·) satisfy ClipProduct",
						By(
							finiteI,
							positiveB,
							positiveW,
							wide,
							nonpositive,
							few,
							short,
							boundedV,
							realBound,
							expansions,
							inY,
							At(
								real_dyadic.ClipProduct,
								I,
								m,
								e,
								b.TermAs[Fun2[A, Nat, Int]]("λi:A. λj:num. v(y, i, j)"),
								b.TermAs[Fun[A, Real]]("λi:A. real_of_int(x(y, i))"),
								B,
								C,
								L,
								w,
								N,
								d)))
				}))
			summed := a.Have(
				"over the at most 2^k assignments the errors add up to at most 2^-n",
				"real_near(1, "+
					"    &1 / &2 ^ n, "+
					"    Σ_{y∈Y} real_zpow(&2, d) * Π_{i∈I} real_of_int(x(y, i)), "+
					"    Σ_{y∈Y} Σ_{z∈«clipped»} real_zpow(&2, «exponent»(z)) * real_of_int(Π_{i∈I} v(y, i, z(i))))",
				By(
					finiteY,
					assignments,
					room,
					clippedEach,
					At(
						real_dyadic.NearSum,
						a.TermAs[Nat]("1"),
						n,
						k,
						a.TermAs[Nat]("C * w * N"),
						Y,
						a.TermAs[Fun[E, Real]]("λy:E. real_zpow(&2, d) * Π_{i∈I} real_of_int(x(y, i))"),
						a.TermAs[Fun[E, Real]](
							"λy:E. Σ_{z∈«clipped»} real_zpow(&2, «exponent»(z)) * real_of_int(Π_{i∈I} v(y, i, z(i)))"))))
			products := a.Have(
				"the real image of each product of factors is the product of their real images",
				"∀y:E. real_of_int(Π_{i∈I} x(y, i)) = Π_{i∈I} real_of_int(x(y, i))",
				Derive(func(b *Argument) {
					b.FixAs[E]("y")
					b.Show(
						"a finite product passes through real_of_int",
						By(
							finiteI,
							At(real_int_product.IntProductBridge.Inst[A](), I, b.TermAs[Fun[A, Int]]("λi:A. x(y, i)"))))
				}))
			old := a.Have(
				"so the summed scaled products are 2^d times the real image of the sum of the products",
				"Σ_{y∈Y} real_zpow(&2, d) * Π_{i∈I} real_of_int(x(y, i)) = "+
					"real_zpow(&2, d) * real_of_int(Σ_{y∈Y} Π_{i∈I} x(y, i))",
				ByArith(
					finiteY,
					products,
					At(real_int.IntSumBridge.Inst[E](), Y, a.TermAs[Fun[E, Int]]("λy:E. Π_{i∈I} x(y, i)")),
					At(
						real_sum.ScalarLeft.Inst[E](),
						a.TermAs[Real]("real_zpow(&2, d)"),
						a.TermAs[Fun[E, Real]]("λy:E. Π_{i∈I} real_of_int(x(y, i))"),
						Y),
					At(
						real_sum.Congruence.Inst[E](),
						Y,
						a.TermAs[Fun[E, Real]]("λy:E. real_of_int(Π_{i∈I} x(y, i))"),
						a.TermAs[Fun[E, Real]]("λy:E. Π_{i∈I} real_of_int(x(y, i))"))))
			choices := a.TermAs[Set[Fun[A, Nat]]]("«choices»")
			clipped := a.TermAs[Set[Fun[A, Nat]]]("«clipped»")
			finiteChoices := a.Have(
				"there are finitely many choices of one term from each expansion",
				"finite(«choices»)",
				By(
					finiteI,
					num_segment.FiniteBelowStrict,
					At(
						indexed_functions.IndexedFunctionsFinite.Inst(TypeBinder.BindA[Nat](), TypeBinder.BindI[A]()),
						I,
						a.TermAs[Fun[A, Nat]]("λi:A. 0"),
						a.TermAs[Fun2[A, Nat, Bool]]("«range»"))))
			among := a.Have(
				"the clipped choices are among them",
				"«clipped» ⊆ «choices»",
				BySets())
			finiteClipped := a.Have(
				"so there are finitely many clipped choices",
				"finite(«clipped»)",
				By(finiteChoices, among, At(finite_set.FiniteSubset.Inst[Fun[A, Nat]](), clipped, choices)))
			pulled := a.Have(
				"at each choice the power of two leaves the sum over the assignments",
				"∀z:(A → num). "+
					"    Σ_{y∈Y} real_zpow(&2, «exponent»(z)) * real_of_int(Π_{i∈I} v(y, i, z(i))) = "+
					"    real_zpow(&2, «exponent»(z)) * real_of_int(Σ_{y∈Y} Π_{i∈I} v(y, i, z(i)))",
				Derive(func(b *Argument) {
					b.FixAs[Fun[A, Nat]]("z")
					b.Show(
						"the power of two is a common factor, and the sum passes through real_of_int",
						By(
							finiteY,
							At(real_int.IntSumBridge.Inst[E](), Y, b.TermAs[Fun[E, Int]]("λy:E. Π_{i∈I} v(y, i, z(i))")),
							At(
								real_sum.ScalarLeft.Inst[E](),
								b.TermAs[Real]("real_zpow(&2, «exponent»(z))"),
								b.TermAs[Fun[E, Real]]("λy:E. real_of_int(Π_{i∈I} v(y, i, z(i)))"),
								Y)))
				}))
			gathered := a.Have(
				"swapping the two sums gathers, at each clipped choice, its sum over the assignments",
				"Σ_{y∈Y} Σ_{z∈«clipped»} real_zpow(&2, «exponent»(z)) * real_of_int(Π_{i∈I} v(y, i, z(i))) = "+
					"Σ_{z∈«clipped»} real_zpow(&2, «exponent»(z)) * real_of_int(Σ_{y∈Y} Π_{i∈I} v(y, i, z(i)))",
				By(
					finiteY,
					finiteClipped,
					pulled,
					At(
						real_sum.Swap.Inst(TypeBinder.BindA[E](), TypeBinder.BindB[Fun[A, Nat]]()),
						Y,
						clipped,
						a.TermAs[Fun2[E, Fun[A, Nat], Real]](
							"λy:E. λz:(A → num). real_zpow(&2, «exponent»(z)) * real_of_int(Π_{i∈I} v(y, i, z(i)))")),
					At(
						real_sum.Congruence.Inst[Fun[A, Nat]](),
						clipped,
						a.TermAs[Fun[Fun[A, Nat], Real]](
							"λz:(A → num). Σ_{y∈Y} real_zpow(&2, «exponent»(z)) * real_of_int(Π_{i∈I} v(y, i, z(i)))"),
						a.TermAs[Fun[Fun[A, Nat], Real]](
							"λz:(A → num). real_zpow(&2, «exponent»(z)) * real_of_int(Σ_{y∈Y} Π_{i∈I} v(y, i, z(i)))"))))
			a.Show(
				"both sides of the summed closeness are the sides of the statement",
				By(old, gathered, summed))
		}),
})}
