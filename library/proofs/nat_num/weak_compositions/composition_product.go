package weak_compositions

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/iterate/nat/nat_sum"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/real/real_field"
	"github.com/euc-ai/xugo/library/proofs/real/real_ring"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// CompositionProductPeel conditions the product average on the first
// part at a. A zero part leaves the average over J. Removing one star
// from a positive part lowers its row total and shifts the test function.
var CompositionProductPeel = compositionProductPeelThm{family.Add(registry.ProofEntry{
	Name: "CompositionProductPeel",
	Key:  "prop_265c3fa1b02e2fad",
	Build: family.Sections(Statement{
		Binders: "∀n a:num. ∀J:set(num). ∀m:(num → num). ∀f:((num → num) → real).",
		Hypotheses: []string{
			"0 < n",
			"finite(J)",
			"a ∉ J",
			"0 < m(a)",
		},
		Conclusion: "«columnMean»(insert(a, J), m, f) = " +
			"(&n - &1) / (&n - &1 + &m(a)) * «columnMean»(J, m, f) + " +
			"&m(a) / " +
			"(&n - &1 + &m(a)) * " +
			"«columnMean»(insert(a, J), " +
			"    λi:num. COND(i = a, m(i) - 1, m(i)), " +
			"    λv:(num → num). f(λi:num. COND(i = a, v(i) + 1, v(i))))",
	},
		func(ctx *Script, headline string) *GoalStackNode {
			sumByRow := ctx.Lemma(Statement{
				Binders: "∀n a:num. ∀J:set(num). ∀m:(num → num). ∀F:((num → num → num) → real).",
				Hypotheses: []string{
					"finite(J)",
					"a ∉ J",
				},
				Conclusion: "Σ_{w∈«rowTables»(insert(a, J), m)} F(w) = " +
					"Σ_{k∈weak_compositions(n, m(a))} Σ_{w∈«rowTables»(J, m)} F(λi:num. COND(i = a, k, w(i)))",
			},
				func(
					arg *Argument,
					n, a *Expr[Nat],
					J *Expr[Set[Nat]],
					m *Arrow[Nat, Nat],
					F *Arrow[Op[Nat], Real],
					finite, fresh Fact,
				) {
					additive := arg.Have(
						"real addition is a commutative monoid",
						"comm_monoid_on(𝕌, real_add, &0)",
						By(real_ring.AddMonoid, comm_monoid.CommMonoidOnUniverse),
					)
					finiteRows := arg.Have(
						"each row has finitely many choices",
						"∀i:num. i ∈ insert(a, J) ⇒ finite(weak_compositions(n, m(i)))",
						By(WeakCompositionsFinite),
					)
					finiteRest := arg.Have(
						"the assignments on J are finite",
						"finite(«rowTables»(J, m))",
						By(finite, indexed_functions.IndexedFunctionsFinite, WeakCompositionsFinite),
					)
					arg.Have(
						"adjoining a preserves finiteness",
						"finite(«rowTables»(insert(a, J), m))",
						By(finiteRows, finite, indexed_functions.IndexedFunctionsFinite, finite_set.FiniteInsert),
					)
					arg.Have(
						"there are finitely many choices at a",
						"finite(weak_compositions(n, m(a)))",
						By(WeakCompositionsFinite),
					)
					folded := arg.Have(
						"sum over the new row and then over all other rows",
						"module_sum(real_add, &0, «rowTables»(insert(a, J), m), F) = "+
							"module_sum(real_add, "+
							"    &0, "+
							"    weak_compositions(n, m(a)), "+
							"    λk:(num → num). "+
							"        module_sum(real_add, "+
							"            &0, "+
							"            «rowTables»(J, m), "+
							"            λw:(num → num → num). F(λi:num. COND(i = a, k, w(i)))))",
						By(
							finiteRows,
							finite,
							fresh,
							At(
								finite_sum.ModuleSumIndexedFunctionsInsert.Read(additive),
								J,
								a,
								arg.TermAs[Op[Nat]]("λi:num. λc:num. 0"),
								arg.TermAs[Fun2[Nat, Fun[Nat, Nat], Bool]]("λi:num. weak_compositions(n, m(i))"),
								F),
							set_basic.InUniv),
					)
					inner := arg.Have(
						"read each inner fold as a real sum",
						"∀k:(num → num). "+
							"    module_sum(real_add, "+
							"        &0, "+
							"        «rowTables»(J, m), "+
							"        λw:(num → num → num). F(λi:num. COND(i = a, k, w(i)))) = "+
							"    Σ_{w∈«rowTables»(J, m)} F(λi:num. COND(i = a, k, w(i)))",
						By(finiteRest, real_sum.RealModuleSum),
					)
					arg.Show(
						"read both outer folds in the reals",
						By(arg.Simplified(folded, Fwd(real_sum.RealModuleSum), Fwd(inner))),
					)
				})
			averageByRow := ctx.Lemma(Statement{
				Binders: "∀n a:num. ∀J:set(num). ∀m:(num → num). ∀f:((num → num) → real).",
				Hypotheses: []string{
					"finite(J)",
					"a ∉ J",
				},
				Conclusion: "«columnMean»(insert(a, J), m, f) = " +
					"composition_mean(n, " +
					"    m(a), " +
					"    λt:num. «columnMean»(J, m, λv:(num → num). f(λi:num. COND(i = a, t, v(i)))))",
			},
				func(
					arg *Argument,
					n, a *Expr[Nat],
					J *Expr[Set[Nat]],
					m *Arrow[Nat, Nat],
					f *Arrow[Fun[Nat, Nat], Real],
					finite, fresh Fact,
				) {
					finiteRest := arg.Have(
						"the assignments on J are finite",
						"finite(«rowTables»(J, m))",
						By(finite, indexed_functions.IndexedFunctionsFinite, WeakCompositionsFinite),
					)
					finiteAll := arg.Have(
						"the assignments on the enlarged set are finite",
						"finite(«rowTables»(insert(a, J), m))",
						By(
							finite,
							indexed_functions.IndexedFunctionsFinite,
							WeakCompositionsFinite,
							finite_set.FiniteInsert),
					)
					finiteRow := arg.Have(
						"the new row has finitely many choices",
						"finite(weak_compositions(n, m(a)))",
						By(WeakCompositionsFinite),
					)
					count := arg.Have(
						"the constant summand 1 gives the product of the two counts",
						"&card(«rowTables»(insert(a, J), m)) = "+
							"&card(weak_compositions(n, m(a))) * &card(«rowTables»(J, m))",
						By(
							finiteRest,
							finiteAll,
							finiteRow,
							finite,
							fresh,
							At(sumByRow, n, a, J, m, arg.TermAs[Fun[Op[Nat], Real]]("λw:(num → num → num). &1")),
							real_sum.CardAsSum.At(arg.TermAs[Set[Op[Nat]]]("«rowTables»(insert(a, J), m)")),
							real_sum.CardAsSum.At(arg.TermAs[Set[Op[Nat]]]("«rowTables»(J, m)")),
							real_sum.Const.At(
								arg.TermAs[Set[Fun[Nat, Nat]]]("weak_compositions(n, m(a))"),
								arg.TermAs[Real]("&card(«rowTables»(J, m))"))),
					)
					sum := arg.Have(
						"projecting to the first parts commutes with inserting a row",
						"Σ_{w∈«rowTables»(insert(a, J), m)} f(λi:num. w(i, 0)) = "+
							"Σ_{k∈weak_compositions(n, m(a))} Σ_{w∈«rowTables»(J, m)} f(λi:num. COND(i = a, k(0), w(i, 0)))",
						By(
							finite,
							fresh,
							At(
								sumByRow, n, a, J, m, arg.TermAs[Fun[Op[Nat], Real]]("λw:(num → num → num). f(λi:num. w(i, 0))"))),
					)
					arg.Show(
						"factor the reciprocal of the count and put the inner factor into the sum",
						Simp(Fwd(CompositionMeanDef), Fwd(real_field.RealDivDef)),
						ByArith(
							count,
							sum,
							field.InvMul.Read(real_field.Field).At(
								arg.TermAs[Real]("&card(weak_compositions(n, m(a)))"),
								arg.TermAs[Real]("&card(«rowTables»(J, m))")),
							real_sum.ScalarRight.At(
								arg.TermAs[Real]("real_inv(&card(«rowTables»(J, m)))"),
								arg.TermAs[Fun[Fun[Nat, Nat], Real]](
									"λk:(num → num). Σ_{w∈«rowTables»(J, m)} f(λi:num. COND(i = a, k(0), w(i, 0)))"),
								arg.TermAs[Set[Fun[Nat, Nat]]]("weak_compositions(n, m(a))"))),
					)
				})
			return ctx.Theorem(headline,
				func(
					arg *Argument,
					n, a *Expr[Nat],
					J *Expr[Set[Nat]],
					m *Arrow[Nat, Nat],
					f *Arrow[Fun[Nat, Nat], Real],
					nonempty, finite, fresh, positive Fact,
				) {
					g, conditional := arg.LetAs[Fun[Nat, Real]](
						"g", "λt:num. «columnMean»(J, m, λv:(num → num). f(λi:num. COND(i = a, t, v(i))))")
					average := arg.Have(
						"first average over the rows in J, then over the new row",
						"«columnMean»(insert(a, J), m, f) = composition_mean(n, m(a), g)",
						By(conditional, finite, fresh, At(averageByRow, n, a, J, m, f)))
					inactive := arg.TermAs[Op[Nat]]("λi:num. λc:num. 0")
					factors := arg.TermAs[Fun[Nat, Set[Fun[Nat, Nat]]]]("λi:num. weak_compositions(n, m(i))")
					zero := arg.Have(
						"a first part of zero leaves the average over J",
						"g(0) = «columnMean»(J, m, f)",
						Derive(func(b *Argument) {
							same := b.Have(
								"an assignment on J already has zero in the missing row",
								Statement{
									Binders: "∀w:(num → num → num).",
									Hypotheses: []string{
										"w ∈ «rowTables»(J, m)",
									},
									Conclusion: "f(λi:num. COND(i = a, 0, w(i, 0))) = f(λi:num. w(i, 0))",
								},
								Derive(func(c *Argument) {
									w := c.FixAs[Op[Nat]]()
									member := c.Assume()
									c.Do(Congr(), Funext())
									c.FixAs[Nat]()
									c.Show(
										"at a the inactive row vanishes and elsewhere the entry is unchanged",
										By(member, fresh, indexed_functions.IndexedFunctionsInactive.At(J, inactive, factors, a, w)))
								}))
							b.Show(
								"the summands agree on every assignment",
								By(
									same,
									conditional,
									real_sum.Congruence.At(
										b.TermAs[Set[Op[Nat]]]("«rowTables»(J, m)"),
										b.TermAs[Fun[Op[Nat], Real]]("λw:(num → num → num). f(λi:num. COND(i = a, 0, w(i, 0)))"),
										b.TermAs[Fun[Op[Nat], Real]]("λw:(num → num → num). f(λi:num. w(i, 0))"))))
						}))
					u, lower := arg.LetAs[Fun[Nat, Nat]]("u", "λi:num. COND(i = a, m(i) - 1, m(i))")
					h, raise := arg.LetAs[Fun[Fun[Nat, Nat], Real]](
						"h", "λv:(num → num). f(λi:num. COND(i = a, v(i) + 1, v(i)))")
					shifted := arg.Have(
						"after lowering the total at a the first part must be read one higher",
						"«columnMean»(insert(a, J), u, h) = composition_mean(n, m(a) - 1, λj:num. g(j + 1))",
						Derive(func(b *Argument) {
							same := b.Have(
								"the totals on J are unchanged",
								"«rowTables»(J, u) = «rowTables»(J, m)",
								By(
									lower,
									fresh,
									indexed_functions.IndexedFunctionsCongruence.At(
										J,
										inactive,
										b.TermAs[Fun[Nat, Set[Fun[Nat, Nat]]]]("λi:num. weak_compositions(n, u(i))"),
										factors)))
							shift := b.Have(
								"at a fixed first part t the inner average becomes g(t + 1)",
								"(λt:num. «columnMean»(J, u, λv:(num → num). h(λi:num. COND(i = a, t, v(i))))) = "+
									"(λj:num. g(j + 1))",
								same.Rw(),
								raise.Rw(),
								conditional.Rw(),
								Basic())
							b.Show(
								"average the shifted function at the smaller total",
								By(lower, shift, finite, fresh, At(averageByRow, n, a, J, u, h)))
						}))
					previous := arg.Have(
						"the positive total is the successor of the smaller total",
						"m(a) - 1 + 1 = m(a)",
						ByArith(positive))
					weights := arg.Have(
						"the two weights have a positive common denominator",
						"&(m(a) - 1) + &1 = &m(a) ∧ &0 < &n - &1 + &m(a)",
						ByArith(previous, nonempty, positive))
					peel := arg.Have(
						"condition on the first part in the new row and divide by the common denominator",
						"composition_mean(n, m(a), g) = "+
							"(&n - &1) / (&n - &1 + &m(a)) * g(0) + "+
							"&m(a) / (&n - &1 + &m(a)) * composition_mean(n, m(a) - 1, λj:num. g(j + 1))",
						ByArith(previous, weights, nonempty, CompositionMeanPeel.At(n, arg.TermAs[Nat]("m(a) - 1"), g)))
					arg.Show(
						"substitute the two conditional averages",
						By(raise, lower, zero, average, shifted, peel))
				})
		}),
})}

// CompositionColumnsSum counts each column of a table of weak compositions
// with the same weight. Exchanging the first column with any given column
// preserves the row totals and the zero rows outside J.
var CompositionColumnsSum = compositionColumnsSumThm{family.Add(registry.ProofEntry{
	Name: "CompositionColumnsSum",
	Key:  "prop_b5029f84906c5ca3",
	Build: family.Theorem(Statement{
		Binders:    "∀n:num. ∀J:set(num). ∀m:(num → num). ∀f:((num → num) → real).",
		Hypotheses: []string{"finite(J)"},
		Conclusion: "Σ_{w∈«rowTables»(J, m)} (Σ_{c<n} f(λi:num. w(i, c))) = " +
			"&n * Σ_{w∈«rowTables»(J, m)} f(λi:num. w(i, 0))",
		Abbrev: Abbrev{
			{Name: "columns", Text: "{j:num | j < n}"},
			{Name: "swap", Text: "λw:(num → num → num). λi j:num. w(i, τ(j))"},
			{Name: "first", Text: "λw:(num → num → num). f(λi:num. w(i, 0))"},
		},
	}, func(
		a *Argument,
		n *Expr[Nat],
		J *Expr[Set[Nat]],
		m *Arrow[Nat, Nat],
		f *Arrow[Fun[Nat, Nat], Real],
		finiteJ Fact,
	) {
		finiteWords := a.Have(
			"There are finitely many choices for each active row",
			"finite(«rowTables»(J, m))",
			By(
				finiteJ,
				WeakCompositionsFinite,
				indexed_functions.IndexedFunctionsFinite.At(J,
					a.TermAs[Op[Nat]]("λi:num. λc:num. 0"),
					a.TermAs[Fun2[Nat, Fun[Nat, Nat], Bool]]("λi:num. weak_compositions(n, m(i))"))))
		sameSum := a.Have(
			"Each column has the same sum as the first",
			Statement{
				Binders: "∀c:num.",
				Hypotheses: []string{
					"c ∈ «columns»",
				},
				Conclusion: "Σ_{w∈«rowTables»(J, m)} f(λi:num. w(i, c)) = " +
					"Σ_{w∈«rowTables»(J, m)} f(λi:num. w(i, 0))",
			},
			Derive(func(b *Argument) {
				b.FixAs[Nat]("c")
				inside := b.Assume()
				tau, exchange := b.LetAs[Fun[Nat, Nat]]("τ", "λj:num. COND(j = 0, c, COND(j = c, 0, j))")
				twice := b.Have(
					"Exchanging the columns twice restores each index",
					"∀j:num. τ(τ(j)) = j",
					Simp(Fwd(exchange)),
					BySets())
				stays := b.Have(
					"Both exchanged indices lie below n",
					"∀j:num. j ∈ «columns» ⇒ τ(j) ∈ «columns»",
					Simp(Fwd(exchange)),
					ByArith(inside))
				columns := b.TermAs[Set[Nat]]("«columns»")
				permutes := b.Have(
					"The exchange permutes the columns",
					"injective_on(«columns», τ) ∧ image(τ, «columns») = «columns»",
					By(twice, stays, functions.TwoSidedInverseBijection.At(columns, columns, tau, tau)))
				fixed := b.Have(
					"Indices beyond the columns stay fixed",
					"∀j:num. n ≤ j ⇒ τ(j) = j",
					Simp(Fwd(exchange)),
					ByArith(inside))
				row := b.Have(
					"Reordering a row preserves its total and its zero tail",
					"∀k:(num → num). ∀d:num. k ∈ weak_compositions(n, d) ⇒ (λj:num. k(τ(j))) ∈ weak_compositions(n, d)",
					Derive(func(r *Argument) {
						k := r.FixAs[Fun[Nat, Nat]]("k")
						r.FixAs[Nat]("d")
						r.Do(Simp(Fwd(WeakCompositionsDef)))
						parts := r.Assume()
						reordered := r.Have(
							"Composition reads each part at its exchanged index",
							"k ∘ τ = λj:num. k(τ(j))",
							Funext(),
							Simp(Fwd(functions.ComposeApply)),
							Basic())
						total := r.Have(
							"Every column contributes once to the row sum",
							"Σ_{j<n} k(τ(j)) = nat_sum(«columns», k)",
							By(reordered, permutes, nat_sum.Image.At(columns, tau, k)))
						r.Show(
							"The tail is unchanged and the sum is still d",
							BySets(fixed, total, parts))
					}))
				closed := b.Have(
					"The active rows remain compositions and the inactive rows remain zero",
					"∀w:(num → num → num). w ∈ «rowTables»(J, m) ⇒ (λi j:num. w(i, τ(j))) ∈ «rowTables»(J, m)",
					Simp(Fwd(indexed_functions.IndexedFunctionsDef)),
					Derive(func(r *Argument) {
						r.FixAs[Op[Nat]]()
						r.Show(
							"Apply the row argument at each index in J",
							BySets(row, r.Assume()))
					}))
				undo := b.Have(
					"Applying the exchange twice restores every entry",
					"∀w:(num → num → num). (λi j:num. w(i, τ(τ(j)))) = w",
					Simp(Fwd(twice)),
					Basic())
				words := b.TermAs[Set[Op[Nat]]]("«rowTables»(J, m)")
				swap := b.TermAs[Fun[Op[Nat], Op[Nat]]]("«swap»")
				bijective := b.Have(
					"The exchange therefore permutes the tables",
					"injective_on(«rowTables»(J, m), «swap») ∧ image(«swap», «rowTables»(J, m)) = «rowTables»(J, m)",
					By(undo, closed, functions.TwoSidedInverseBijection.At(words, words, swap, swap)))
				read := b.Have(
					"Reading the first column after the exchange reads column c",
					"«first» ∘ «swap» = λw:(num → num → num). f(λi:num. w(i, c))",
					Funext(),
					Simp(Fwd(functions.ComposeApply), Fwd(exchange)),
					Basic())
				b.Show(
					"Reindex the sum over tables by this permutation",
					By(read, bijective, real_sum.Image.At(words, swap, b.TermAs[Fun[Op[Nat], Real]]("«first»"))))
			}))
		a.Show(
			"Sum the common value over all n columns",
			CalcEq(
				Leg(
					a.TermAs[Real]("Σ_{c<n} Σ_{w∈«rowTables»(J, m)} f(λi:num. w(i, c))"),
					"Sum over tables first",
					By(finiteWords, num_segment.FiniteBelowStrict, real_sum.Swap)),
				Leg(
					a.TermAs[Real]("Σ_{c<n} Σ_{w∈«rowTables»(J, m)} f(λi:num. w(i, 0))"),
					"Replace each column sum by the first",
					By(sameSum, real_sum.Congruence)),
				FinalLeg(
					"The remaining sum is constant",
					By(real_sum.ConstBelow))))
	}),
})}
