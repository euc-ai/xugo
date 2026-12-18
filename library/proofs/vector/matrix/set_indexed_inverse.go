// Integer matrices indexed by a finite set: a unitriangular one, its entries off the
// diagonal reaching only towards lighter indices, has an integer left inverse, and so
// has a product of two matrices that each have one.

package matrix

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_ring"
	"github.com/euc-ai/xugo/library/proofs/iterate/int/int_sum"
	"github.com/euc-ai/xugo/library/proofs/iterate/monoidal"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/nat_num/peano"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// UnitriangularInverse — a matrix on a finite set S with 1 on the diagonal, whose entries
// off it are nonzero only from a heavier row I to a lighter column J, f(J) < f(I), has an
// integer left inverse on S. By induction on the number of elements: the row of X at a
// lightest element K₁ is the unit row at K₁, and a left inverse Z on S ∖ {K₁} extends
// to S, its row K₁ the unit row and its other rows corrected at the column K₁ by minus the
// row of Z times the column K₁ of X.
var UnitriangularInverse = unitriangularInverseThm{family.Add(registry.ProofEntry{
	Name: "UnitriangularInverse",
	Key:  "prop_32d015bf11c5a8b1",
	Build: family.Sections(Statement{
		Binders: "∀S:set(A). ∀f:(A → num). ∀X:(A → A → int).",
		Hypotheses: []string{
			"finite(S)",
			"∀I:A. I ∈ S ⇒ X(I, I) = int_of_num(1)",
			"∀I J:A. I ∈ S ∧ J ∈ S ∧ X(I, J) ≠ int_of_num(0) ⇒ I = J ∨ f(J) < f(I)",
		},
		Conclusion: "∃Y:(A → A → int). ∀I J:A. " +
			"    I ∈ S ∧ J ∈ S ⇒ Σ_{K∈S} Y(I, K) * X(K, J) = COND(I = J, int_of_num(1), int_of_num(0))",
	}, func(ctx *Script, headline string) *GoalStackNode {
		extend := ctx.Lemma(Statement{
			Binders: "∀T:set(A). ∀X Z:(A → A → int). ∀K₁:A.",
			Hypotheses: []string{
				"finite(T)",
				"K₁ ∈ T",
				"∀J:A. J ∈ T ⇒ X(K₁, J) = COND(K₁ = J, int_of_num(1), int_of_num(0))",
				"∀I J:A. " +
					"    I ∈ T ∖ {K₁} ∧ J ∈ T ∖ {K₁} ⇒ " +
					"    Σ_{K∈T ∖ {K₁}} Z(I, K) * X(K, J) = COND(I = J, int_of_num(1), int_of_num(0))",
			},
			Conclusion: "∀I J:A. " +
				"    I ∈ T ∧ J ∈ T ⇒ " +
				"    Σ_{K∈T} «extended»(I, K) * X(K, J) = COND(I = J, int_of_num(1), int_of_num(0))",
			Abbrev: Abbrev{
				{Name: "extended", Text: "λI K:A. " +
					"    COND(I = K₁, " +
					"        COND(K = K₁, int_of_num(1), int_of_num(0)), " +
					"        COND(K = K₁, -(Σ_{L∈T ∖ {K₁}} Z(I, L) * X(L, K₁)), Z(I, K)))"},
			},
		}, func(arg *Argument, T *Expr[Set[A]], X, Z *Arrow2[A, A, Int], K1 *Expr[A],
			finT, kept, unitRow, inverse Fact) {
			peel := arg.Have(
				"a sum over T is the term at K₁ and the sum over the rest",
				"∀g:(A → int). Σ_{K∈T} g(K) = g(K₁) + Σ_{K∈T ∖ {K₁}} g(K)",
				Derive(func(d *Argument) {
					g := d.FixAs[Fun[A, Int]]("g")
					removed := d.Have(
						"the rest is T with K₁ deleted",
						"T ∖ {K₁} = delete(T, K₁)",
						BySets())
					d.Show(
						"by deleting K₁ from the sum",
						By(
							removed,
							finT,
							kept,
							At(
								monoidal.Delete.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[Int]()),
								d.TermAs[Op[Int]]("int_add"),
								T,
								g,
								K1),
							int_ring.MonoidalAdd,
							int_sum.IntSumDef))
				}))
			I := arg.FixAs[A]("I")
			J := arg.FixAs[A]("J")
			both := arg.Assume()
			arg.Cases(arg.Term("I = K₁"))
			arg.When(
				"the row K₁ is the unit row",
				func(b *Argument, top Fact) {
					pointwise := b.Have(
						"only the column K₁ contributes",
						"∀K:A. «extended»(I, K) * X(K, J) = COND(K = K₁, X(K, J), int_of_num(0))",
						Derive(func(d *Argument) {
							d.FixAs[A]("K")
							d.Show(
								"as I is K₁",
								ByArith(top))
						}))
					b.Show(
						"so the sum is the entry of X at K₁ and J, the unit row at K₁",
						ByArith(
							top,
							kept,
							both,
							unitRow.At(J),
							pointwise,
							At(
								int_sum.Congruence.Inst[A](),
								T,
								b.TermAs[Fun[A, Int]]("λK:A. «extended»(I, K) * X(K, J)"),
								b.TermAs[Fun[A, Int]]("λK:A. COND(K = K₁, X(K, J), int_of_num(0))")),
							At(
								int_sum.Delta.Inst[A](),
								T,
								b.TermAs[Fun[A, Int]]("λK:A. X(K, J)"),
								K1)))
				})
			arg.Otherwise(
				"a row I other than K₁ is the row of Z, corrected at the column K₁",
				func(b *Argument, other Fact) {
					rest := b.Have(
						"I lies in T ∖ {K₁}, and off the column K₁ its row is the row of Z",
						"I ∈ T ∖ {K₁} ∧ (∀K:A. K ∈ T ∖ {K₁} ⇒ «extended»(I, K) * X(K, J) = Z(I, K) * X(K, J))",
						BySets(other, both))
					peeled := b.Have(
						"the sum is the correction at K₁ and the sum of the row of Z",
						"Σ_{K∈T} «extended»(I, K) * X(K, J) = "+
							"-(Σ_{L∈T ∖ {K₁}} Z(I, L) * X(L, K₁)) * X(K₁, J) + Σ_{K∈T ∖ {K₁}} Z(I, K) * X(K, J)",
						ByArith(
							other,
							rest,
							peel.At(b.TermAs[Fun[A, Int]]("λK:A. «extended»(I, K) * X(K, J)")),
							At(
								int_sum.Congruence.Inst[A](),
								b.TermAs[Set[A]]("T ∖ {K₁}"),
								b.TermAs[Fun[A, Int]]("λK:A. «extended»(I, K) * X(K, J)"),
								b.TermAs[Fun[A, Int]]("λK:A. Z(I, K) * X(K, J)"))))
					b.Cases(b.Term("J = K₁"))
					b.When(
						"at the column K₁ the correction cancels the sum",
						func(c *Argument, column Fact) {
							c.Do(column.Rw())
							c.Show(
								"as X(K₁, K₁) = 1",
								ByArith(other, kept, unitRow.At(K1), peeled))
						})
					b.Otherwise(
						"at any other column the correction vanishes and Z is a left inverse",
						func(c *Argument, apart Fact) {
							inside := c.Have(
								"J lies in T ∖ {K₁}",
								"J ∈ T ∖ {K₁}",
								BySets(apart, both))
							c.Show(
								"as X(K₁, J) = 0",
								ByArith(apart, both, inside, rest, unitRow.At(J), inverse.At(I, J), peeled))
						})
				})
		})
		return ctx.Theorem(headline, func(
			arg *Argument,
			S *Expr[Set[A]],
			f *Arrow[A, Nat],
			X *Arrow2[A, A, Int],
			finS, unit, lower Fact,
		) {
			byCount := arg.Have(
				"every subset of S of any size has a left inverse",
				Statement{
					Binders:    "∀n:num. ∀T:set(A).",
					Hypotheses: []string{"finite(T)", "card(T) = n", "T ⊆ S"},
					Conclusion: "∃Y:(A → A → int). ∀I J:A. " +
						"    I ∈ T ∧ J ∈ T ⇒ Σ_{K∈T} Y(I, K) * X(K, J) = COND(I = J, int_of_num(1), int_of_num(0))",
				},
				Derive(func(d *Argument) {
					d.Induct("n")
					d.Base(
						"an empty set has the empty inverse",
						func(e *Argument) {
							T := e.FixAs[Set[A]]("T")
							parts := e.Conjuncts(
								e.Assume(),
								"T is finite",
								"T is empty",
								"T lies in S")
							empty := e.Have(
								"T is empty",
								"T = ∅",
								By(parts[0], parts[1], At(cardinality.CardEqZero, T)))
							e.Take(e.Term("λI K:A. int_of_num(0)"))
							e.Show(
								"there is nothing to check",
								BySets(empty))
						})
					d.Step(
						"take out a lightest element",
						func(e *Argument, ih Fact) {
							T := e.FixAs[Set[A]]("T")
							parts := e.Conjuncts(
								e.Assume(),
								"T is finite",
								"T has n + 1 elements",
								"T lies in S")
							occupied := e.Have(
								"T has an element",
								"∃K:A. K ∈ T",
								By(
									// Normalized: card = n + 1 reads through CardEqZero and MemberNotEmpty as the claim.
									Normalized,
									parts[0],
									parts[1],
									At(cardinality.CardEqZero, T),
									peano.SucNotZero,
									set_basic.MemberNotEmpty))
							k1, lightest := e.Obtain(
								"so T has a lightest element K₁",
								"∃K₁:A. K₁ ∈ T ∧ (∀K:A. K ∈ T ⇒ f(K₁) ≤ f(K))",
								By(
									occupied,
									At(nat_order.WellOrdering, e.Term("λm:num. ∃K:A. K ∈ T ∧ f(K) = m")),
									nat_order.NotLessThan),
								Named("K₁"))
							inS := e.Have(
								"K₁ lies in S, and so does every element of T",
								"K₁ ∈ S ∧ (∀J:A. J ∈ T ⇒ J ∈ S)",
								BySets(lightest, parts[2]))
							unitRow := e.Have(
								"the row of X at K₁ is the unit row: no column of T is lighter than K₁",
								"∀J:A. J ∈ T ⇒ X(K₁, J) = COND(K₁ = J, int_of_num(1), int_of_num(0))",
								Derive(func(g *Argument) {
									J := g.FixAs[A]("J")
									column := g.Assume()
									g.Cases(g.Term("K₁ = J"))
									g.When(
										"on the diagonal",
										func(h *Argument, same Fact) {
											h.Show(
												"X(K₁, K₁) = 1",
												ByArith(same, inS, unit.At(k1)))
										})
									g.Otherwise(
										"off the diagonal",
										func(h *Argument, apart Fact) {
											h.Show(
												"X(K₁, J) ≠ 0 would make J lighter than K₁",
												ByArith(apart, inS, column, lightest, lower.At(k1, J)))
										})
								}))
							_, inverse := e.Obtain(
								"the hypothesis of induction gives a left inverse Z on T ∖ {K₁}",
								"∃Z:(A → A → int). ∀I J:A. "+
									"    I ∈ T ∖ {K₁} ∧ J ∈ T ∖ {K₁} ⇒ "+
									"    Σ_{K∈T ∖ {K₁}} Z(I, K) * X(K, J) = COND(I = J, int_of_num(1), int_of_num(0))",
								ByArith(
									parts[0],
									parts[1],
									lightest,
									e.Have(
										"T ∖ {K₁} is T with K₁ deleted, inside S",
										"T ∖ {K₁} = delete(T, K₁) ∧ T ∖ {K₁} ⊆ S",
										BySets(parts[2])),
									ih.At(e.TermAs[Set[A]]("T ∖ {K₁}")),
									At(finite_set.FiniteDiff, T, e.TermAs[Set[A]]("{K₁}")),
									At(cardinality.CountsOneMore, T, k1)),
								Named("Z"))
							e.Take(e.Term("λI K:A. " +
								"    COND(I = K₁, " +
								"        COND(K = K₁, int_of_num(1), int_of_num(0)), " +
								"        COND(K = K₁, -(Σ_{L∈T ∖ {K₁}} Z(I, L) * X(L, K₁)), Z(I, K)))"))
							e.Show(
								"Z extends to T",
								By(parts[0], lightest, unitRow, inverse, At(extend, T, X, e.Term("Z"), k1)))
						})
				}))
			arg.Show(
				"read at S itself",
				By(
					finS,
					arg.Have(
						"S lies in S",
						"S ⊆ S",
						BySets()),
					byCount.At(arg.TermAs[Nat]("card(S)"), S)))
		})
	}),
})}

// ProductLeftInverse — on a finite set S, a product P = LU of two matrices with integer
// left inverses V and W has one, WV: VP = VLU = U, and then WU = 1.
var ProductLeftInverse = productLeftInverseThm{family.Add(registry.ProofEntry{
	Name: "ProductLeftInverse",
	Key:  "prop_791f1ac4d9beef1d",
	Build: family.Theorem(Statement{
		Binders: "∀S:set(A). ∀L U P:(A → A → int).",
		Hypotheses: []string{
			"finite(S)",
			"∀I J:A. I ∈ S ∧ J ∈ S ⇒ P(I, J) = Σ_{M∈S} L(I, M) * U(M, J)",
			"∃Y:(A → A → int). ∀I J:A. " +
				"    I ∈ S ∧ J ∈ S ⇒ Σ_{K∈S} Y(I, K) * L(K, J) = COND(I = J, int_of_num(1), int_of_num(0))",
			"∃Y:(A → A → int). ∀I J:A. " +
				"    I ∈ S ∧ J ∈ S ⇒ Σ_{K∈S} Y(I, K) * U(K, J) = COND(I = J, int_of_num(1), int_of_num(0))",
		},
		Conclusion: "∃Q:(A → A → int). ∀I J:A. " +
			"    I ∈ S ∧ J ∈ S ⇒ Σ_{K∈S} Q(I, K) * P(K, J) = COND(I = J, int_of_num(1), int_of_num(0))",
	}, func(a *Argument, S *Expr[Set[A]], L, U, P *Arrow2[A, A, Int], finS, product, invL, invU Fact) {
		_, leftL := a.UnpackAs[Fun2[A, A, Int]](invL, "V")
		_, leftU := a.UnpackAs[Fun2[A, A, Int]](invU, "W")
		throughL := a.Have(
			"V undoes L in the product: VP = U",
			"∀M J:A. M ∈ S ∧ J ∈ S ⇒ Σ_{K∈S} V(M, K) * P(K, J) = U(M, J)",
			Derive(func(d *Argument) {
				M := d.FixAs[A]("M")
				J := d.FixAs[A]("J")
				held := d.Assume()
				expanded := d.Have(
					"P is the product LU on S",
					"∀K:A. K ∈ S ⇒ V(M, K) * P(K, J) = V(M, K) * Σ_{N∈S} L(K, N) * U(N, J)",
					Derive(func(e *Argument) {
						K := e.FixAs[A]("K")
						inK := e.Assume()
						e.Show(
							"at the row K",
							ByArith(inK, held, product.At(K, J)))
					}))
				kronecker := d.Have(
					"VL is the identity on S",
					"∀N:A. N ∈ S ⇒ U(N, J) * Σ_{K∈S} V(M, K) * L(K, N) = COND(N = M, U(N, J), int_of_num(0))",
					Derive(func(e *Argument) {
						N := e.FixAs[A]("N")
						inN := e.Assume()
						e.Cases(e.Term("N = M"))
						e.When(
							"on the diagonal",
							func(f *Argument, same Fact) {
								f.Do(same.Rw())
								f.Show(
									"VL is 1 there",
									ByArith(held, leftL.At(M, M)))
							})
						e.Otherwise(
							"off the diagonal",
							func(f *Argument, other Fact) {
								apart := f.Have(
									"M and N differ",
									"M ≠ N",
									By(other))
								f.Show(
									"VL is 0 there",
									ByArith(apart, other, inN, held, leftL.At(M, N)))
							})
					}))
				d.Show(
					"exchanging the sums over the rows K and the columns N",
					ByArith(
						finS,
						held,
						expanded,
						kronecker,
						At(
							int_sum.Congruence.Inst[A](),
							S,
							d.TermAs[Fun[A, Int]]("λK:A. V(M, K) * P(K, J)"),
							d.TermAs[Fun[A, Int]]("λK:A. V(M, K) * Σ_{N∈S} L(K, N) * U(N, J)")),
						At(
							int_sum.Exchange.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[A]()),
							S,
							S,
							d.TermAs[Fun[A, Int]]("λK:A. V(M, K)"),
							d.TermAs[Fun[A, Int]]("λN:A. U(N, J)"),
							d.TermAs[Fun2[A, A, Int]]("λK N:A. L(K, N)")),
						At(
							int_sum.Congruence.Inst[A](),
							S,
							d.TermAs[Fun[A, Int]]("λN:A. U(N, J) * Σ_{K∈S} V(M, K) * L(K, N)"),
							d.TermAs[Fun[A, Int]]("λN:A. COND(N = M, U(N, J), int_of_num(0))")),
						At(
							int_sum.Delta.Inst[A](),
							S,
							d.TermAs[Fun[A, Int]]("λN:A. U(N, J)"),
							M)))
			}))
		a.Take(a.Term("λI K:A. Σ_{M∈S} W(I, M) * V(M, K)"))
		I := a.FixAs[A]("I")
		J := a.FixAs[A]("J")
		held := a.Assume()
		throughU := a.Have(
			"so W(VP) is WU",
			"∀M:A. M ∈ S ⇒ W(I, M) * Σ_{K∈S} P(K, J) * V(M, K) = W(I, M) * U(M, J)",
			Derive(func(d *Argument) {
				M := d.FixAs[A]("M")
				inM := d.Assume()
				d.Show(
					"at the row M of VP",
					ByArith(inM, held, throughL.At(M, J)))
			}))
		a.Show(
			"and WU is the identity on S",
			ByArith(
				finS,
				held,
				throughU,
				leftU.At(I, J),
				At(
					int_sum.Exchange.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[A]()),
					S,
					S,
					a.TermAs[Fun[A, Int]]("λK:A. P(K, J)"),
					a.TermAs[Fun[A, Int]]("λM:A. W(I, M)"),
					a.TermAs[Fun2[A, A, Int]]("λK M:A. V(M, K)")),
				At(
					int_sum.Congruence.Inst[A](),
					S,
					a.TermAs[Fun[A, Int]]("λM:A. W(I, M) * Σ_{K∈S} P(K, J) * V(M, K)"),
					a.TermAs[Fun[A, Int]]("λM:A. W(I, M) * U(M, J)"))))
	}),
})}
