package disk_compression

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_ring"
	"github.com/euc-ai/xugo/library/proofs/iterate/int/int_sum"
	"github.com/euc-ai/xugo/library/proofs/iterate/monoidal"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/registry"
)

// IntSumFibreFold — summing over N the fibre sums of U along p, each weighted by
// V, is summing U weighted by V after p: read over the blocks {0} × N, each term
// U(v) lands in the one block over p(v).
var IntSumFibreFold = intSumFibreFoldThm{family.Add(registry.ProofEntry{
	Name: "IntSumFibreFold",
	Key:  "prop_81d7d23b4239f4a",
	Build: family.Theorem(Statement{
		Binders: "∀S:set(D). ∀N:set(num). ∀p:(D → num). ∀U:(D → int). ∀V:(num → int).",
		Hypotheses: []string{
			"finite(S)",
			"finite(N)",
			"∀v:D. v ∈ S ⇒ p(v) ∈ N",
		},
		Conclusion: "Σ_{i∈N} (Σ_{v∈S} COND(i = p(v), U(v), 0)) * V(i) = Σ_{v∈S} U(v) * V(p(v))",
	},
		func(
			a *Argument,
			S *Expr[Set[D]],
			N *Expr[Set[Nat]],
			p *Arrow[D, Nat],
			U *Arrow[D, Int],
			V *Arrow[Nat, Int],
			finiteS, finiteN, into Fact,
		) {
			zero := a.TermAs[Nat]("0")
			single := a.TermAs[Set[Nat]]("{0}")
			blocks := a.Have(
				"over the blocks {0} × N, the fibre sums weighted by V give U weighted by V after p, once over {0}",
				"Σ_{q∈set_cross({0}, N)} (Σ_{v∈S} COND(snd(q) = p(v), U(v), 0)) * V(snd(q)) = "+
					"Σ_{v∈S} Σ_{i∈{0}} U(v) * V(p(v))",
				By(
					finiteS,
					finiteN,
					into,
					finite_set.FiniteSing.At(zero),
					int_sum.CrossBlockSum.At(
						single,
						S,
						N,
						p,
						a.TermAs[Fun2[D, Nat, Int]]("λv:D. λi:num. U(v)"),
						a.TermAs[Fun2[Nat, Nat, Int]]("λi:num. λj:num. V(j)"))))
			rows := a.Have(
				"the same blocks summed row by row give the weighted fibre sums over N, once over {0}",
				"Σ_{q∈set_cross({0}, N)} (Σ_{v∈S} COND(snd(q) = p(v), U(v), 0)) * V(snd(q)) = "+
					"Σ_{i∈{0}} Σ_{j∈N} (Σ_{v∈S} COND(j = p(v), U(v), 0)) * V(j)",
				By(
					finiteN,
					finite_set.FiniteSing.At(zero),
					int_sum.CrossSum.At(
						single,
						N,
						a.TermAs[Fun2[Nat, Nat, Int]]("λi:num. λj:num. (Σ_{v∈S} COND(j = p(v), U(v), 0)) * V(j)"))))
			once := a.Have(
				"a sum over {0} is its one term",
				"Σ_{i∈{0}} (Σ_{j∈N} (Σ_{v∈S} COND(j = p(v), U(v), 0)) * V(j)) = "+
					"Σ_{j∈N} (Σ_{v∈S} COND(j = p(v), U(v), 0)) * V(j)",
				By(int_sum.Sing.At(
					a.TermAs[Fun[Nat, Int]]("λi:num. Σ_{j∈N} (Σ_{v∈S} COND(j = p(v), U(v), 0)) * V(j)"), zero)))
			termwise := a.Have(
				"and so is each inner sum over {0}",
				"∀v:D. v ∈ S ⇒ Σ_{i∈{0}} U(v) * V(p(v)) = U(v) * V(p(v))",
				Derive(func(b *Argument) {
					b.FixAs[D]("v")
					b.Assume()
					b.Show(
						"the one term U(v) · V(p(v))",
						By(int_sum.Sing.At(b.TermAs[Fun[Nat, Int]]("λi:num. U(v) * V(p(v))"), zero)))
				}))
			inner := a.Have(
				"so the sum of the inner sums over {0} is U weighted by V after p",
				"Σ_{v∈S} (Σ_{i∈{0}} U(v) * V(p(v))) = Σ_{v∈S} U(v) * V(p(v))",
				By(
					termwise,
					int_sum.Congruence.At(
						S,
						a.TermAs[Fun[D, Int]]("λv:D. Σ_{i∈{0}} U(v) * V(p(v))"),
						a.TermAs[Fun[D, Int]]("λv:D. U(v) * V(p(v))"))))
			a.Show(
				"hence the weighted fibre sums over N are U weighted by V after p",
				By(inner, once, blocks, rows))
		}),
})}

// IntSumFibreFoldPair — folding U and V against the double fibre sums of C
// along p and q gives the sum of C weighted by U after p and V after q: fold
// the inner sum along q, then the outer along p.
var IntSumFibreFoldPair = intSumFibreFoldPairThm{family.Add(registry.ProofEntry{
	Name: "IntSumFibreFoldPair",
	Key:  "prop_b02ec39a895bb56a",
	Build: family.Theorem(Statement{
		Binders: "∀S:set(D). ∀N:set(num). ∀p q:(D → num). ∀C:(D → int). ∀U V:(num → int).",
		Hypotheses: []string{
			"finite(S)",
			"finite(N)",
			"∀v:D. v ∈ S ⇒ p(v) ∈ N ∧ q(v) ∈ N",
		},
		Conclusion: "Σ_{i∈N} U(i) * " +
			"(Σ_{j∈N} V(j) * Σ_{v∈S} COND(j = q(v), COND(i = p(v), C(v), 0), 0)) = " +
			"Σ_{v∈S} C(v) * U(p(v)) * V(q(v))",
	},
		func(
			a *Argument,
			S *Expr[Set[D]],
			N *Expr[Set[Nat]],
			p, q *Arrow[D, Nat],
			C *Arrow[D, Int],
			U, V *Arrow[Nat, Int],
			finiteS, finiteN, into Fact,
		) {
			intoAlongQ := a.Have(
				"q maps S into N",
				"∀v:D. v ∈ S ⇒ q(v) ∈ N",
				By(into))
			intoAlongP := a.Have(
				"and so does p",
				"∀v:D. v ∈ S ⇒ p(v) ∈ N",
				By(into))
			alongQ := a.Have(
				"for each i, folding V against the fibres along q leaves "+
					"the fibre over i along p of C weighted by V after q",
				"∀i:num. "+
					"    Σ_{j∈N} V(j) * (Σ_{v∈S} COND(j = q(v), COND(i = p(v), C(v), 0), 0)) = "+
					"    Σ_{v∈S} COND(i = p(v), C(v) * V(q(v)), 0)",
				Derive(func(b *Argument) {
					b.FixAs[Nat]("i")
					folded := b.Have(
						"the fibres along q of C restricted to the fibre over i, weighted by V, fold",
						"Σ_{j∈N} (Σ_{v∈S} COND(j = q(v), COND(i = p(v), C(v), 0), 0)) * V(j) = "+
							"Σ_{v∈S} COND(i = p(v), C(v), 0) * V(q(v))",
						By(
							finiteS,
							finiteN,
							intoAlongQ,
							At(
								b.Ctx().AtTypeVars(IntSumFibreFold, TypeBinder.BindD[D]()),
								S,
								N,
								q,
								b.TermAs[Fun[D, Int]]("λv:D. COND(i = p(v), C(v), 0)"),
								V)))
					commuted := b.Have(
						"with the weight V(j) written first",
						"Σ_{j∈N} V(j) * (Σ_{v∈S} COND(j = q(v), COND(i = p(v), C(v), 0), 0)) = "+
							"Σ_{j∈N} (Σ_{v∈S} COND(j = q(v), COND(i = p(v), C(v), 0), 0)) * V(j)",
						ByArith(int_sum.Congruence.At(
							N,
							b.TermAs[Fun[Nat, Int]]("λj:num. V(j) * Σ_{v∈S} COND(j = q(v), COND(i = p(v), C(v), 0), 0)"),
							b.TermAs[Fun[Nat, Int]]("λj:num. (Σ_{v∈S} COND(j = q(v), COND(i = p(v), C(v), 0), 0)) * V(j)"))))
					termwise := b.Have(
						"off the fibre over i the term is zero either way",
						"∀v:D. v ∈ S ⇒ COND(i = p(v), C(v), 0) * V(q(v)) = COND(i = p(v), C(v) * V(q(v)), 0)",
						Derive(func(c *Argument) {
							c.FixAs[D]("v")
							c.Assume()
							c.Cases(c.TermAs[Bool]("i = p(v)"))
							c.When(
								"on the fibre both are C(v) · V(q(v))",
								func(d *Argument, onFibre Fact) {
									d.Show(
										"both read C(v) · V(q(v))",
										ByArith(onFibre))
								})
							c.Otherwise(
								"off the fibre both are zero",
								func(d *Argument, offFibre Fact) {
									d.Show(
										"both read zero",
										ByArith(offFibre))
								})
						}))
					restricted := b.Have(
						"so the weighted sum is the fibre over i of C weighted by V after q",
						"Σ_{v∈S} COND(i = p(v), C(v), 0) * V(q(v)) = Σ_{v∈S} COND(i = p(v), C(v) * V(q(v)), 0)",
						By(
							termwise,
							int_sum.Congruence.At(
								S,
								b.TermAs[Fun[D, Int]]("λv:D. COND(i = p(v), C(v), 0) * V(q(v))"),
								b.TermAs[Fun[D, Int]]("λv:D. COND(i = p(v), C(v) * V(q(v)), 0)"))))
					b.Show(
						"hence the inner fold",
						By(restricted, commuted, folded))
				}))
			outer := a.Have(
				"so the double fold is the fold along p of the fibres of C weighted by V after q",
				"Σ_{i∈N} U(i) * (Σ_{j∈N} V(j) * Σ_{v∈S} COND(j = q(v), COND(i = p(v), C(v), 0), 0)) = "+
					"Σ_{i∈N} (Σ_{v∈S} COND(i = p(v), C(v) * V(q(v)), 0)) * U(i)",
				Derive(func(b *Argument) {
					termwise := b.Have(
						"term by term, by the inner fold",
						Statement{
							Binders: "∀i:num.",
							Hypotheses: []string{
								"i ∈ N",
							},
							Conclusion: "U(i) * (Σ_{j∈N} V(j) * Σ_{v∈S} COND(j = q(v), COND(i = p(v), C(v), 0), 0)) = " +
								"(Σ_{v∈S} COND(i = p(v), C(v) * V(q(v)), 0)) * U(i)",
						},
						Derive(func(c *Argument) {
							i := c.FixAs[Nat]("i")
							c.Assume()
							c.Show(
								"the inner fold at i, the factors commuted",
								ByArith(alongQ.At(i)))
						}))
					b.Show(
						"so the sums over N agree",
						By(
							termwise,
							int_sum.Congruence.At(
								N,
								b.TermAs[Fun[Nat, Int]](
									"λi:num. U(i) * Σ_{j∈N} V(j) * Σ_{v∈S} COND(j = q(v), COND(i = p(v), C(v), 0), 0)"),
								b.TermAs[Fun[Nat, Int]]("λi:num. (Σ_{v∈S} COND(i = p(v), C(v) * V(q(v)), 0)) * U(i)"))))
				}))
			alongP := a.Have(
				"folding U against the fibres along p gives C weighted by V after q and U after p",
				"Σ_{i∈N} (Σ_{v∈S} COND(i = p(v), C(v) * V(q(v)), 0)) * U(i) = Σ_{v∈S} C(v) * V(q(v)) * U(p(v))",
				By(
					finiteS,
					finiteN,
					intoAlongP,
					At(
						a.Ctx().AtTypeVars(IntSumFibreFold, TypeBinder.BindD[D]()),
						S,
						N,
						p,
						a.TermAs[Fun[D, Int]]("λv:D. C(v) * V(q(v))"),
						U)))
			reordered := a.Have(
				"with the factors of each term reordered",
				"Σ_{v∈S} C(v) * V(q(v)) * U(p(v)) = Σ_{v∈S} C(v) * U(p(v)) * V(q(v))",
				ByArith(int_sum.Congruence.At(
					S,
					a.TermAs[Fun[D, Int]]("λv:D. C(v) * V(q(v)) * U(p(v))"),
					a.TermAs[Fun[D, Int]]("λv:D. C(v) * U(p(v)) * V(q(v))"))))
			a.Show(
				"hence the double fold",
				By(reordered, alongP, outer))
		}),
})}

// IntSumInjectiveFibresAbs — along a map p one-to-one on S into N, the absolute
// values of the fibre sums of U add up to the sum of the absolute values of U:
// each fibre holds at most one term, so the absolute value passes inside it.
var IntSumInjectiveFibresAbs = intSumInjectiveFibresAbsThm{family.Add(registry.ProofEntry{
	Name: "IntSumInjectiveFibresAbs",
	Key:  "prop_9ae435497cdc564e",
	Build: family.Sections(Statement{
		Binders: "∀S:set(D). ∀N:set(num). ∀p:(D → num). ∀U:(D → int).",
		Hypotheses: []string{
			"finite(S)",
			"finite(N)",
			"∀v:D. v ∈ S ⇒ p(v) ∈ N",
			"injective_on(S, p)",
		},
		Conclusion: "Σ_{i∈N} |Σ_{v∈S} COND(i = p(v), U(v), 0)| = Σ_{v∈S} |U(v)|",
	},
		func(ctx *Script, headline string) *GoalStackNode {
			// A fibre of a one-to-one map holds at most one term, so its sum is that term
			// or zero, and the absolute value of the sum is the sum of the absolute values.
			singleTermFibre := ctx.Lemma(Statement{
				Binders: "∀S:set(D). ∀p:(D → num). ∀U:(D → int). ∀i:num.",
				Hypotheses: []string{
					"injective_on(S, p)",
				},
				Conclusion: "|Σ_{v∈S} COND(i = p(v), U(v), 0)| = Σ_{v∈S} COND(i = p(v), |U(v)|, 0)",
			},
				func(
					a *Argument,
					S *Expr[Set[D]],
					p *Arrow[D, Nat],
					U *Arrow[D, Int],
					i *Expr[Nat],
					injective Fact,
				) {
					a.Cases(a.TermAs[Bool]("∃v:D. v ∈ S ∧ p(v) = i"))
					a.When(
						"i is the image of a point w of S",
						func(b *Argument, hit Fact) {
							w, atW := b.UnpackAs[D](hit, "w")
							pointwise := b.Have(
								"p takes distinct values at distinct points of S",
								"∀v u:D. v ∈ S ∧ u ∈ S ∧ p(v) = p(u) ⇒ v = u",
								By(injective, functions.InjectiveOnDef.At(S, p)))
							fibre := b.Have(
								"so the fibre over i is {w}",
								"∀v:D. v ∈ S ⇒ (i = p(v) ⇔ v = w)",
								Derive(func(c *Argument) {
									v := c.FixAs[D]("v")
									inS := c.Assume()
									c.Show(
										"p(v) = i = p(w) only at v = w",
										By(Normalized, pointwise.At(w, v), atW, inS))
								}))
							sum := b.Have(
								"the fibre sum of U is U(w)",
								"Σ_{v∈S} COND(i = p(v), U(v), 0) = U(w)",
								CalcEq(
									Leg(
										b.TermAs[Int]("Σ_{v∈S} COND(v = w, U(v), 0)"),
										"the fibre over i is {w}",
										By(
											fibre,
											int_sum.Congruence.At(
												S,
												b.TermAs[Fun[D, Int]]("λv:D. COND(i = p(v), U(v), 0)"),
												b.TermAs[Fun[D, Int]]("λv:D. COND(v = w, U(v), 0)")))),
									FinalLeg(
										"a sum over {w} is its term at w",
										By(atW, int_sum.Delta.At(S, U, w)))))
							absSum := b.Have(
								"and the fibre sum of |U| is |U(w)|",
								"Σ_{v∈S} COND(i = p(v), |U(v)|, 0) = |U(w)|",
								CalcEq(
									Leg(
										b.TermAs[Int]("Σ_{v∈S} COND(v = w, |U(v)|, 0)"),
										"the fibre over i is {w}",
										By(
											fibre,
											int_sum.Congruence.At(
												S,
												b.TermAs[Fun[D, Int]]("λv:D. COND(i = p(v), |U(v)|, 0)"),
												b.TermAs[Fun[D, Int]]("λv:D. COND(v = w, |U(v)|, 0)")))),
									FinalLeg(
										"a sum over {w} is its term at w",
										By(atW, int_sum.Delta.At(S, b.TermAs[Fun[D, Int]]("λv:D. |U(v)|"), w)))))
							b.Show(
								"both sides are |U(w)|",
								By(sum, absSum))
						})
					a.Otherwise(
						"i is the image of no point of S",
						func(b *Argument, missed Fact) {
							empty := b.Have(
								"the fibre sum of U is empty",
								"Σ_{v∈S} COND(i = p(v), U(v), 0) = 0",
								By(missed, int_sum.Vanish.At(S, b.TermAs[Fun[D, Int]]("λv:D. COND(i = p(v), U(v), 0)"))))
							emptyAbs := b.Have(
								"and so is the fibre sum of |U|",
								"Σ_{v∈S} COND(i = p(v), |U(v)|, 0) = 0",
								By(missed, int_sum.Vanish.At(S, b.TermAs[Fun[D, Int]]("λv:D. COND(i = p(v), |U(v)|, 0)"))))
							b.Show(
								"both sides are zero",
								By(empty, emptyAbs, int_ring.AbsOfZero))
						})
				})
			return ctx.Theorem(headline, func(
				a *Argument,
				S *Expr[Set[D]],
				N *Expr[Set[Nat]],
				p *Arrow[D, Nat],
				U *Arrow[D, Int],
				finiteS, finiteN, into, injective Fact,
			) {
				fibres := a.Have(
					"over each label the absolute value passes inside the fibre sum",
					"∀i:num. i ∈ N ⇒ |Σ_{v∈S} COND(i = p(v), U(v), 0)| = Σ_{v∈S} COND(i = p(v), |U(v)|, 0)",
					Derive(func(b *Argument) {
						i := b.FixAs[Nat]("i")
						b.Assume()
						b.Show(
							"the fibre over i holds at most one term",
							By(injective, At(ctx.AtTypeVars(singleTermFibre, TypeBinder.BindD[D]()), S, p, U, i)))
					}))
				inside := a.Have(
					"so the sum of the absolute fibre sums is the sum of the fibre sums of |U|",
					"Σ_{i∈N} |Σ_{v∈S} COND(i = p(v), U(v), 0)| = Σ_{i∈N} Σ_{v∈S} COND(i = p(v), |U(v)|, 0)",
					By(
						fibres,
						int_sum.Congruence.At(
							N,
							a.TermAs[Fun[Nat, Int]]("λi:num. |Σ_{v∈S} COND(i = p(v), U(v), 0)|"),
							a.TermAs[Fun[Nat, Int]]("λi:num. Σ_{v∈S} COND(i = p(v), |U(v)|, 0)"))))
				folded := a.Have(
					"the fibre sums of |U|, each weighted by 1, fold to |U| weighted by 1",
					"Σ_{i∈N} (Σ_{v∈S} COND(i = p(v), |U(v)|, 0)) * 1 = Σ_{v∈S} |U(v)| * 1",
					By(
						finiteS,
						finiteN,
						into,
						At(
							ctx.AtTypeVars(IntSumFibreFold, TypeBinder.BindD[D]()),
							S,
							N,
							p,
							a.TermAs[Fun[D, Int]]("λv:D. |U(v)|"),
							a.TermAs[Fun[Nat, Int]]("λi:num. 1"))))
				unweighted := a.Have(
					"and a weight 1 changes no term",
					"Σ_{i∈N} (Σ_{v∈S} COND(i = p(v), |U(v)|, 0)) * 1 = Σ_{i∈N} Σ_{v∈S} COND(i = p(v), |U(v)|, 0) ∧ "+
						"Σ_{v∈S} |U(v)| * 1 = Σ_{v∈S} |U(v)|",
					SplitConj(
						Case(
							"on the fibre sums",
							ByArith(int_sum.Congruence.At(
								N,
								a.TermAs[Fun[Nat, Int]]("λi:num. (Σ_{v∈S} COND(i = p(v), |U(v)|, 0)) * 1"),
								a.TermAs[Fun[Nat, Int]]("λi:num. Σ_{v∈S} COND(i = p(v), |U(v)|, 0)")))),
						Case(
							"on the absolute values",
							ByArith(int_sum.Congruence.At(
								S,
								a.TermAs[Fun[D, Int]]("λv:D. |U(v)| * 1"),
								a.TermAs[Fun[D, Int]]("λv:D. |U(v)|"))))))
				a.Show(
					"hence the absolute fibre sums add up to the sum of |U|",
					By(unweighted, folded, inside))
			})
		}),
})}

// IntSumReindex — reindexing an integer sum along a map one-to-one on S with
// image T: the sum of g over T is the sum over S of g after the map.
var IntSumReindex = intSumReindexThm{family.Add(registry.ProofEntry{
	Name: "IntSumReindex",
	Key:  "prop_89728065253a1435",
	Build: family.Theorem(Statement{
		Binders: "∀S:set(A). ∀T:set(B). ∀f:(A → B). ∀g:(B → int).",
		Hypotheses: []string{
			"injective_on(S, f)",
			"image(f, S) = T",
		},
		Conclusion: "Σ_{i∈S} g(f(i)) = Σ_{j∈T} g(j)",
	},
		func(
			a *Argument,
			S *Expr[Set[A]],
			T *Expr[Set[B]],
			f *Arrow[A, B],
			g *Arrow[B, Int],
			injective, onto Fact,
		) {
			image := a.Have(
				"the sum of g over the image of S is the sum over S of g ∘ f, f being one-to-one on S",
				"iterated_op(int_add, image(f, S), g) = iterated_op(int_add, S, g ∘ f)",
				By(injective, int_ring.MonoidalAdd, monoidal.Image.At(a.TermAs[Op[Int]]("int_add"), f, g, S)))
			composite := a.Have(
				"g ∘ f reads g after f",
				"g ∘ f = λi:A. g(f(i))",
				By(functions.ComposeApply))
			a.Show(
				"the image of S is T",
				Unfold(int_sum.IntSumDef),
				By(Normalized, composite, onto, image))
		}),
})}

// IntSumSupportReindex — a double sum of H over X × Y that vanishes off S is
// the sum of g over T, when f carries S one-to-one onto T and H reads g after f
// on S: the double sum is the sum over the pairs, which is the sum over S.
var IntSumSupportReindex = intSumSupportReindexThm{family.Add(registry.ProofEntry{
	Name: "IntSumSupportReindex",
	Key:  "prop_dd1d40fc136b77d",
	Build: family.Theorem(Statement{
		Binders: "∀X:set(A). " +
			"∀Y:set(B). " +
			"∀S:set(prod(A, B)). " +
			"∀T:set(C). " +
			"∀f:(prod(A, B) → C). " +
			"∀H:(A → B → int). " +
			"∀g:(C → int).",
		Hypotheses: []string{
			"finite(X)",
			"finite(Y)",
			"S ⊆ set_cross(X, Y)",
			"injective_on(S, f)",
			"image(f, S) = T",
			"∀p:prod(A, B). p ∈ set_cross(X, Y) ∧ p ∉ S ⇒ H(fst(p), snd(p)) = 0",
			"∀p:prod(A, B). p ∈ S ⇒ H(fst(p), snd(p)) = g(f(p))",
		},
		Conclusion: "Σ_{t∈X} (Σ_{y∈Y} H(t, y)) = Σ_{a∈T} g(a)",
	},
		func(
			a *Argument,
			X *Expr[Set[A]],
			Y *Expr[Set[B]],
			S *Expr[Set[Prod[A, B]]],
			T *Expr[Set[C]],
			f *Arrow[Prod[A, B], C],
			H *Arrow2[A, B, Int],
			g *Arrow[C, Int],
			finiteX, finiteY, inGrid, injective, onto, offSupport, onSupport Fact,
		) {
			onPairs := a.TermAs[Fun[Prod[A, B], Int]]("λp:prod(A, B). H(fst(p), snd(p))")
			nested := a.Have(
				"the sum over the pairs of X × Y is the double sum",
				"Σ_{p∈set_cross(X, Y)} H(fst(p), snd(p)) = Σ_{t∈X} Σ_{y∈Y} H(t, y)",
				By(finiteX, finiteY, int_sum.CrossSum.At(X, Y, H)))
			supported := a.Have(
				"H vanishes off S, so the sum over X × Y is the sum over S",
				"Σ_{p∈S} H(fst(p), snd(p)) = Σ_{p∈set_cross(X, Y)} H(fst(p), snd(p))",
				By(
					inGrid,
					offSupport,
					int_sum.Superset.At(S, a.TermAs[Set[Prod[A, B]]]("set_cross(X, Y)"), onPairs)))
			agree := a.Have(
				"on S each term is g at its image",
				"Σ_{p∈S} H(fst(p), snd(p)) = Σ_{p∈S} g(f(p))",
				By(
					onSupport,
					int_sum.Congruence.At(S, onPairs, a.TermAs[Fun[Prod[A, B], Int]]("λp:prod(A, B). g(f(p))"))))
			reindexed := a.Have(
				"f carries S one-to-one onto T",
				"Σ_{p∈S} g(f(p)) = Σ_{a∈T} g(a)",
				By(injective, onto, IntSumReindex.At(S, T, f, g)))
			a.Show(
				"hence the double sum is the sum of g over T",
				By(nested, supported, agree, reindexed))
		}),
})}
