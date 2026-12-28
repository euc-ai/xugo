// double_sums.go — double finite sums under a commutative monoid on a
// set. Two sums interchange, a homomorphism preserves a double sum,
// and a sum over a triangle of the naturals is regrouped from its
// rows to its columns.

package finite_sum

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_product"
	"github.com/euc-ai/xugo/library/registry"
)

// ModuleSumSwap — two finite sums interchange. Each double sum is a sum
// over a product of the index sets, the first over s × t and the second
// over t × s (ModuleSumCross). s × t is the image of t × s under the
// swap of a pair's components (CrossSwap), which tells the pairs apart, so
// the sum over s × t is the sum over t × s of the summand at the swapped
// pair (ModuleSumImage), which the projections read as the second
// double sum's summand.
var ModuleSumSwap = moduleSumSwapThm{family.Add(registry.ProofEntry{
	Name: "ModuleSumSwap",
	Key:  "prop_7fa4d0bd954fddbf",
	Build: comm_monoid.CommMonoidOn.Law(Statement{
		Binders: "∀s:set(D). ∀t:set(E). ∀F:(D → E → A).",
		Hypotheses: []string{
			"finite(s)",
			"finite(t)",
			"∀x:D. ∀y:E. x ∈ s ∧ y ∈ t ⇒ F(x, y) ∈ c",
		},
		Conclusion: "module_sum(op, e, s, λx:D. module_sum(op, e, t, λy:E. F(x, y))) = " +
			"module_sum(op, e, t, λy:E. module_sum(op, e, s, λx:D. F(x, y)))",
	},
		func(
			a *Argument,
			monoid comm_monoid.CommMonoidFact[on.C],
			s *Expr[Set[D]],
			t *Expr[Set[E]],
			F *Arrow2[D, E, A],
			hypotheses Fact,
		) {
			parts := a.Conjuncts(
				hypotheses,
				"s is finite",
				"t is finite",
				"F lies in c on s × t")
			finS, finT, onST := parts[0], parts[1], parts[2]
			swap := a.TermAs[Fun[Prod[E, D], Prod[D, E]]]("λq:prod(E, D). (snd(q), fst(q))")
			pairsTS := a.TermAs[Set[Prod[E, D]]]("set_cross(t, s)")
			summand := a.TermAs[Fun[Prod[D, E], A]]("λp:prod(D, E). F(fst(p), snd(p))")
			transposed := a.TermAs[Fun2[E, D, A]]("λy:E. λx:D. F(x, y)")
			projectFirst := pairs.Fst.Inst(TypeBinder.BindA[D](), TypeBinder.BindB[E]())
			projectSecond := pairs.Snd.Inst(TypeBinder.BindA[D](), TypeBinder.BindB[E]())

			injective := a.Have(
				"the swap tells the pairs of t × s apart",
				"injective_on(set_cross(t, s), λq:prod(E, D). (snd(q), fst(q)))",
				Unfold(functions.InjectiveOnDef),
				Derive(func(b *Argument) {
					u := b.FixAs[Prod[E, D]]("u")
					v := b.FixAs[Prod[E, D]]("v")
					b.Show(
						"equal swaps have equal components, and a pair is its two components",
						By(
							pairs.PairEq.At(
								b.TermAs[D]("snd(u)"), b.TermAs[E]("fst(u)"), b.TermAs[D]("snd(v)"), b.TermAs[E]("fst(v)")),
							pairs.PairEta.At(u),
							pairs.PairEta.At(v)))
				}))
			finTS := a.Have(
				"t × s is finite",
				"finite(set_cross(t, s))",
				By(finT, finS, finite_set.FiniteProduct.At(t, s)))
			onSwaps := a.Have(
				"at the swap of a pair q in t × s the summand is F(snd(q), fst(q)), in c",
				"∀q:prod(E, D). q ∈ set_cross(t, s) ⇒ F(fst((snd(q), fst(q))), snd((snd(q), fst(q)))) ∈ c",
				Simp(Fwd(projectFirst), Fwd(projectSecond)),
				Derive(func(b *Argument) {
					q := b.FixAs[Prod[E, D]]("q")
					b.Show(
						"q lies in t × s exactly when snd(q) lies in s and fst(q) in t",
						By(
							set_product.InCrossProjections.At(t, s, q),
							onST.At(b.TermAs[D]("snd(q)"), b.TermAs[E]("fst(q)"))))
				}))
			a.Show(
				"both double sums are the sum of F over the pairs, read through the swap",
				CalcEq(
					Leg(
						a.TermAs[A]("module_sum(op, e, set_cross(s, t), λp:prod(D, E). F(fst(p), snd(p)))"),
						"the double sum over s and t is the sum over s × t",
						By(finS, finT, onST, ModuleSumCross.Read(monoid).At(s, t, F))),
					Leg(
						a.TermAs[A](
							"module_sum(op, "+
								"    e, "+
								"    image(λq:prod(E, D). (snd(q), fst(q)), set_cross(t, s)), "+
								"    λp:prod(D, E). F(fst(p), snd(p)))"),
						"s × t is the swap of t × s",
						By(set_product.CrossSwap.At(s, t))),
					Leg(
						a.TermAs[A](
							"module_sum(op, "+
								"    e, "+
								"    set_cross(t, s), "+
								"    λq:prod(E, D). F(fst((snd(q), fst(q))), snd((snd(q), fst(q)))))"),
						"the swap is injective on t × s: the sum over its image is the sum of the summand at the swaps",
						By(finTS, injective, onSwaps, ModuleSumImage.Read(monoid).At(pairsTS, swap, summand))),
					Leg(
						a.TermAs[A]("module_sum(op, e, set_cross(t, s), λq:prod(E, D). F(snd(q), fst(q)))"),
						"the projections undo the pairing",
						Simp(Fwd(projectFirst), Fwd(projectSecond)),
						Basic()),
					FinalLeg(
						"the sum over t × s is the double sum over t and s of F, its arguments transposed",
						By(finT, finS, onST, ModuleSumCross.Read(monoid).At(t, s, transposed))),
				))
		}),
})}

// ModuleSumMapRows — a homomorphism carries a double sum to the
// double sum of the images. Each row sum belongs to the source
// monoid, so h preserves the sum of the rows. It also preserves each
// row sum, which lets us replace its image inside the outer sum.
var ModuleSumMapRows = moduleSumMapRowsThm{family.Add(registry.ProofEntry{
	Name: "ModuleSumMapRows",
	Key:  "prop_5adacd162ad7c890",
	Build: comm_monoid.CommMonoidOn.Law(Statement{
		Binders: "∀op₂:(B → B → B). ∀e₂:B. ∀h:(A → B). ∀s:set(D). ∀t:set(E). ∀F:(D → E → A).",
		Hypotheses: []string{
			"h(e) = e₂",
			"∀u v:A. u ∈ c ∧ v ∈ c ⇒ h(op(u, v)) = op₂(h(u), h(v))",
			"finite(s)",
			"finite(t)",
			"∀x:D. ∀y:E. x ∈ s ∧ y ∈ t ⇒ F(x, y) ∈ c",
		},
		Conclusion: "h(module_sum(op, e, s, «rows»)) = module_sum(op₂, e₂, s, «imageRows»)",
		Abbrev: Abbrev{
			{Name: "rows", Text: "λx:D. module_sum(op, e, t, λy:E. F(x, y))"},
			{Name: "imageRows", Text: "λx:D. module_sum(op₂, e₂, t, λy:E. h(F(x, y)))"},
		},
	},
		func(
			a *Argument,
			monoid comm_monoid.CommMonoidFact[on.C],
			op2 *Arrow2[B, B, B],
			e2 *Expr[B],
			h *Arrow[A, B],
			s *Expr[Set[D]],
			t *Expr[Set[E]],
			F *Arrow2[D, E, A],
			hypotheses Fact,
		) {
			parts := a.Conjuncts(
				hypotheses,
				"h keeps the identity",
				"h carries op to op₂ on c",
				"s is finite",
				"t is finite",
				"F lies in c on s × t")
			keepsE, keepsOp := parts[0], parts[1]
			finS, finT, onST := parts[2], parts[3], parts[4]
			mapSum := ModuleSumMonoidHomomorphism.Read(monoid)
			rowsIn := a.Have(
				"each row sums to an element of c",
				"∀x:D. x ∈ s ⇒ «rows»(x) ∈ c",
				By(finT, onST, ModuleSumIn.Read(monoid)))
			a.Show(
				"h carries the double sum to the double sum of the images",
				CalcEq(
					Leg(
						a.TermAs[B]("module_sum(op₂, e₂, s, λx:D. h(«rows»(x)))"),
						"h preserves the sum of the rows",
						By(keepsE, keepsOp, finS, rowsIn, mapSum)),
					FinalLeg(
						"replace each image of a row sum by the sum of the images",
						Derive(func(b *Argument) {
							eachRow := b.Have(
								"h preserves the sum within each row",
								"∀x:D. x ∈ s ⇒ h(«rows»(x)) = «imageRows»(x)",
								By(keepsE, keepsOp, finT, onST, mapSum))
							b.Show(
								"the outer summands agree on s",
								By(eachRow, ModuleSumCongruence))
						})),
				))
		}),
})}

// ModuleSumTriangleSwap — a finite sum over the triangle i ≤ k ≤ n,
// grouped by k, is the same sum grouped by i, the second index running
// as k = i + j over j ≤ n - i. Padded by e off the triangle, G fills the
// square i, k ≤ n, where the two sums interchange (ModuleSumSwap). The
// padded row at k sums to the row of the triangle, the padding adding
// nothing beyond k; the padded column at i sums to the column read from
// the diagonal, the padding adding nothing below i, and the indices from
// i to n being the shifts i + j of the offsets j ≤ n - i, which adding i
// tells apart.
var ModuleSumTriangleSwap = moduleSumTriangleSwapThm{family.Add(registry.ProofEntry{
	Name: "ModuleSumTriangleSwap",
	Key:  "prop_f10816e4fe9ea5b9",
	Build: comm_monoid.CommMonoidOn.Law(Statement{
		Binders: "∀n:num. ∀G:(num → num → A).",
		Hypotheses: []string{
			"∀i k:num. i ≤ k ∧ k ≤ n ⇒ G(i, k) ∈ c",
		},
		Conclusion: "module_sum(op, " +
			"    e, " +
			"    {k:num | k ≤ n}, " +
			"    λk:num. module_sum(op, e, {i:num | i ≤ k}, λi:num. G(i, k))) = " +
			"module_sum(op, " +
			"    e, " +
			"    {i:num | i ≤ n}, " +
			"    λi:num. module_sum(op, e, {j:num | j ≤ n - i}, λj:num. G(i, i + j)))",
	},
		func(
			a *Argument,
			monoid comm_monoid.CommMonoidFact[on.C],
			n *Expr[Nat],
			G *Arrow2[Nat, Nat, A],
			onTriangle Fact,
		) {
			upToN := a.TermAs[Set[Nat]]("{k:num | k ≤ n}")
			padded := a.Have(
				"padded by e off the triangle, G lies in c on the whole square k, i ≤ n",
				"∀k i:num. k ∈ {k:num | k ≤ n} ∧ i ∈ {i:num | i ≤ n} ⇒ COND(i ≤ k, G(i, k), e) ∈ c",
				BySets(onTriangle, comm_monoid.IdentityIn.Read(monoid)))
			rows := a.Have(
				"the row of the triangle at k ≤ n is the padded row summed over i ≤ n",
				Statement{
					Binders: "∀k:num.",
					Hypotheses: []string{
						"k ∈ {k:num | k ≤ n}",
					},
					Conclusion: "module_sum(op, e, {i:num | i ≤ k}, λi:num. G(i, k)) = " +
						"module_sum(op, e, {i:num | i ≤ n}, λi:num. COND(i ≤ k, G(i, k), e))",
				},
				Derive(func(b *Argument) {
					b.FixAs[Nat]("k")
					among := b.Assume()
					kBound := b.Have(
						"so k is at most n",
						"k ≤ n",
						BySets(among))
					upToK, row :=
						b.TermAs[Set[Nat]]("{i:num | i ≤ k}"), b.TermAs[Fun[Nat, A]]("λi:num. COND(i ≤ k, G(i, k), e)")
					bounded := b.Have(
						"an index up to k is at most n",
						"∀i:num. i ≤ k ⇒ i ≤ n",
						ByArith(kBound))
					inside := b.Have(
						"so the indices up to k are among those up to n",
						"{i:num | i ≤ k} ⊆ {i:num | i ≤ n}",
						BySets(bounded))
					onRow := b.Have(
						"the padded row lies in c",
						"∀i:num. i ∈ {i:num | i ≤ n} ⇒ COND(i ≤ k, G(i, k), e) ∈ c",
						BySets(padded, among))
					beyond := b.Have(
						"and is e beyond k",
						"∀i:num. i ∈ {i:num | i ≤ n} ∧ i ∉ {i:num | i ≤ k} ⇒ COND(i ≤ k, G(i, k), e) = e",
						BySets())
					b.Show(
						"the padding adds nothing to the row",
						CalcEq(
							Leg(
								b.TermAs[A]("module_sum(op, e, {i:num | i ≤ k}, λi:num. COND(i ≤ k, G(i, k), e))"),
								"up to k the padded row is the row",
								BySets(ModuleSumCongruence)),
							FinalLeg(
								"and beyond k it is e",
								By(
									inside,
									onRow,
									beyond,
									num_segment.FiniteBelow.At(n),
									ModuleSumSupport.Read(monoid).At(upToN, upToK, row))),
						))
				}))
			columns := a.Have(
				"the padded column at i ≤ n, summed over k ≤ n, is "+
					"the column of the triangle read from the diagonal",
				Statement{
					Binders: "∀i:num.",
					Hypotheses: []string{
						"i ∈ {i:num | i ≤ n}",
					},
					Conclusion: "module_sum(op, e, {k:num | k ≤ n}, λk:num. COND(i ≤ k, G(i, k), e)) = " +
						"module_sum(op, e, {j:num | j ≤ n - i}, λj:num. G(i, i + j))",
				},
				Derive(func(b *Argument) {
					b.FixAs[Nat]("i")
					among := b.Assume()
					iBound := b.Have(
						"so i is at most n",
						"i ≤ n",
						BySets(among))
					offsets, shift :=
						b.TermAs[Set[Nat]]("{j:num | j ≤ n - i}"), b.TermAs[Fun[Nat, Nat]]("λj:num. i + j")
					shifts := b.TermAs[Set[Nat]]("image(λj:num. i + j, {j:num | j ≤ n - i})")
					column := b.TermAs[Fun[Nat, A]]("λk:num. COND(i ≤ k, G(i, k), e)")
					forth := b.Have(
						"the shift i + j of an offset j ≤ n - i is at most n",
						"∀j:num. j ≤ n - i ⇒ i + j ≤ n",
						ByArith(iBound))
					back := b.Have(
						"and every k between i and n is i + (k - i), its offset at most n - i",
						"∀k:num. i ≤ k ∧ k ≤ n ⇒ k - i ≤ n - i ∧ i + (k - i) = k",
						ByArith())
					inside := b.Have(
						"so the shifts of the offsets are among the indices up to n",
						"image(λj:num. i + j, {j:num | j ≤ n - i}) ⊆ {k:num | k ≤ n}",
						BySets(forth))
					onColumn := b.Have(
						"the padded column lies in c",
						"∀k:num. k ∈ {k:num | k ≤ n} ⇒ COND(i ≤ k, G(i, k), e) ∈ c",
						BySets(padded, among))
					below := b.Have(
						"and is e at an index up to n that is no shift, the index lying below i",
						Statement{
							Binders: "∀k:num.",
							Hypotheses: []string{
								"k ∈ {k:num | k ≤ n}",
								"k ∉ image(λj:num. i + j, {j:num | j ≤ n - i})",
							},
							Conclusion: "COND(i ≤ k, G(i, k), e) = e",
						},
						BySets(back))
					apart := b.Have(
						"adding i tells the offsets apart",
						"injective_on({j:num | j ≤ n - i}, λj:num. i + j)",
						BySets(functions.InjectiveOnDef, nat_arith.AddEqLCancel))
					atShifts := b.Have(
						"the padded column lies in c at every shift",
						"∀j:num. j ∈ {j:num | j ≤ n - i} ⇒ COND(i ≤ i + j, G(i, i + j), e) ∈ c",
						BySets(padded, forth, among))
					b.Show(
						"the padding adds nothing to the column, read from the diagonal",
						CalcEq(
							Leg(
								b.TermAs[A](
									"module_sum(op, e, image(λj:num. i + j, {j:num | j ≤ n - i}), λk:num. COND(i ≤ k, G(i, k), e))"),
								"below i the padded column is e, and the indices from i to n are the shifts",
								By(
									inside,
									onColumn,
									below,
									num_segment.FiniteBelow.At(n),
									ModuleSumSupport.Read(monoid).At(upToN, shifts, column))),
							Leg(
								b.TermAs[A](
									"module_sum(op, e, {j:num | j ≤ n - i}, λj:num. COND(i ≤ i + j, G(i, i + j), e))"),
								"reindex along the shift, which tells the offsets apart",
								By(
									apart,
									atShifts,
									num_segment.FiniteBelow.At(b.TermAs[Nat]("n - i")),
									ModuleSumImage.Read(monoid).At(offsets, shift, column))),
							FinalLeg(
								"i ≤ i + j, so at every shift the padded column is G itself",
								BySets(nat_order.LessEqAdd)),
						))
				}))
			square := a.TermAs[Fun2[Nat, Nat, A]]("λk:num. λi:num. COND(i ≤ k, G(i, k), e)")
			a.Show(
				"both sides sum the padding over the square, by rows and by columns",
				CalcEq(
					Leg(
						a.TermAs[A](
							"module_sum(op, "+
								"    e, "+
								"    {k:num | k ≤ n}, "+
								"    λk:num. module_sum(op, e, {i:num | i ≤ n}, λi:num. COND(i ≤ k, G(i, k), e)))"),
						"pad every row",
						By(rows, ModuleSumCongruence)),
					Leg(
						a.TermAs[A](
							"module_sum(op, "+
								"    e, "+
								"    {i:num | i ≤ n}, "+
								"    λi:num. module_sum(op, e, {k:num | k ≤ n}, λk:num. COND(i ≤ k, G(i, k), e)))"),
						"the two sums over the square interchange",
						By(padded, num_segment.FiniteBelow.At(n), ModuleSumSwap.Read(monoid).At(upToN, upToN, square))),
					FinalLeg(
						"and every padded column is the column read from the diagonal",
						By(columns, ModuleSumCongruence)),
				))
		}),
})}
