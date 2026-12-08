// means.go — laws on the subsets of a finite set: the product law built one
// point at a time, its marginals, and the near-additive comparison of two
// laws' means.

package placement_convexity

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_product"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/set_algebra"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/registry"
)

// productLawMeanEmpty — on the empty set the product law is the point mass at ∅:
// ∅ is the one subset, and its weight is two empty products.
var productLawMeanEmpty = productLawMeanEmptyThm{family.Add(registry.ProofEntry{
	Name: "productLawMeanEmpty",
	Key:  "prop_455d106bfd324b6",
	Build: family.Theorem(Statement{
		Binders:    "∀t:(num → real). ∀f:(set(num) → real).",
		Conclusion: "Σ_{X∈{X:set(num) | X ⊆ ∅}} «productLaw»(∅, X) * f(X) = f(∅)",
	}, func(a *Argument, t *Arrow[Nat, Real], f *Arrow[Set[Nat], Real]) {
		a.Show(
			"a sum over {∅} is its one term",
			Simp(
				Fwd(finite_set.PowersetClauses),
				Fwd(real_sum.Clauses),
				Fwd(finite_set.FiniteRules),
				Fwd(set_basic.NotInEmpty),
				Fwd(real_product.ProductClauses),
				Fwd(set_algebra.EmptyDiff)),
			ByArith())
	}),
})}

// productLawInsert — the product law on insert(m, J), for a point m new to the
// finite set J, at a subset X of J and at insert(m, X): m joins the complement of
// X in the one case and X itself in the other, and its factor comes out of the
// product it joins.
var productLawInsert = productLawInsertThm{family.Add(registry.ProofEntry{
	Name: "productLawInsert",
	Key:  "prop_31c7a8a55de06d13",
	Build: family.Theorem(Statement{
		Binders: "∀m:num. ∀J X:set(num). ∀t:(num → real).",
		Hypotheses: []string{
			"finite(J)",
			"m ∉ J",
			"X ⊆ J",
		},
		Conclusion: "«productLaw»(insert(m, J), X) = (&1 - t(m)) * «productLaw»(J, X) ∧ " +
			"«productLaw»(insert(m, J), insert(m, X)) = t(m) * «productLaw»(J, X)",
	}, func(
		a *Argument,
		m *Expr[Nat],
		J, X *Expr[Set[Nat]],
		t *Arrow[Nat, Real],
		finiteJ, fresh, inJ Fact,
	) {
		complements := a.Have(
			"m is outside X, so it joins the complement of X in insert(m, J) and leaves that of insert(m, X)",
			"m ∉ X ∧ m ∉ J ∖ X ∧ insert(m, J) ∖ X = insert(m, J ∖ X) ∧ insert(m, J) ∖ insert(m, X) = J ∖ X",
			BySets(fresh, inJ))
		finite := a.Have(
			"X and J ∖ X are finite",
			"finite(X) ∧ finite(J ∖ X)",
			By(finiteJ, inJ, finite_set.FiniteSubset.At(X, J), finite_set.FiniteDiff.At(J, X)))
		a.Show(
			"so m's factor comes out of the products over insert(m, J ∖ X) and insert(m, X)",
			Simp(Fwd(complements), Fwd(finite), Fwd(real_product.ProductClauses)),
			ByArith())
	}),
})}

// productLawMeanFold — for a point m new to the finite set J, the mean of f under
// the product law on insert(m, J) is 1 − t(m) times the mean under the law on J
// of g, f on the subsets of J, plus t(m) times the mean of h, f on the sets
// insert(m, X). This is the product law read one point at a time: a subset X of
// J keeps its weight on J times 1 − t(m), insert(m, X) takes X's weight times
// t(m) (productLawInsert), and so the sum over the subsets of insert(m, J) folds
// onto the subsets of J, X paired with insert(m, X).
var productLawMeanFold = productLawMeanFoldThm{family.Add(registry.ProofEntry{
	Name: "productLawMeanFold",
	Key:  "prop_4f1d9c2b0a1f6799",
	Build: family.Theorem(Statement{
		Binders: "∀m:num. ∀J:set(num). ∀t:(num → real). ∀f g h:(set(num) → real).",
		Hypotheses: []string{
			"finite(J)",
			"m ∉ J",
			"∀X:set(num). X ⊆ J ⇒ f(X) = g(X) ∧ f(insert(m, X)) = h(X)",
		},
		Conclusion: "Σ_{X∈{X:set(num) | X ⊆ insert(m, J)}} «productLaw»(insert(m, J), X) * f(X) = " +
			"(&1 - t(m)) * (Σ_{X∈{X:set(num) | X ⊆ J}} «productLaw»(J, X) * g(X)) + " +
			"t(m) * Σ_{X∈{X:set(num) | X ⊆ J}} «productLaw»(J, X) * h(X)",
	}, func(
		a *Argument,
		m *Expr[Nat],
		J *Expr[Set[Nat]],
		t *Arrow[Nat, Real],
		f, g, h *Arrow[Set[Nat], Real],
		finiteJ, fresh, agree Fact,
	) {
		pairs := a.Have(
			"a subset X of J and insert(m, X) contribute 1 − t(m) times "+
				"X's weight on J times g(X) and t(m) times it times h(X)",
			Statement{
				Binders:    "∀X:set(num).",
				Hypotheses: []string{"X ⊆ J"},
				Conclusion: "«productLaw»(insert(m, J), X) * f(X) + " +
					"«productLaw»(insert(m, J), insert(m, X)) * f(insert(m, X)) = " +
					"(&1 - t(m)) * («productLaw»(J, X) * g(X)) + t(m) * («productLaw»(J, X) * h(X))",
			},
			Derive(func(b *Argument) {
				X := b.FixAs[Set[Nat]]("X")
				inJ := b.Assume()
				weights := b.Have(
					"m's factor comes out of the two weights",
					"«productLaw»(insert(m, J), X) = (&1 - t(m)) * «productLaw»(J, X) ∧ "+
						"«productLaw»(insert(m, J), insert(m, X)) = t(m) * «productLaw»(J, X)",
					By(finiteJ, fresh, inJ, At(productLawInsert, m, J, X, t)))
				b.Show(
					"f is g at X and h at insert(m, X), and the pair weighs X's weight on J times 1 − t(m) and t(m)",
					Simp(Fwd(agree), Fwd(weights)),
					ByArith())
			}))
		subsets := a.TermAs[Set[Set[Nat]]]("{X:set(num) | X ⊆ J}")
		a.Show(
			"fold the sum onto the subsets of J, add the pairs termwise, and take the scalars out",
			By(
				finiteJ,
				fresh,
				pairs,
				At(
					real_sum.SubsetsSumFold,
					m,
					J,
					a.TermAs[Fun[Set[Nat], Real]]("λX:set(num). «productLaw»(insert(m, J), X) * f(X)")),
				real_sum.Congruence.At(
					subsets,
					a.TermAs[Fun[Set[Nat], Real]](
						"λX:set(num). "+
							"    «productLaw»(insert(m, J), X) * f(X) + "+
							"    «productLaw»(insert(m, J), insert(m, X)) * f(insert(m, X))"),
					a.TermAs[Fun[Set[Nat], Real]](
						"λX:set(num). (&1 - t(m)) * («productLaw»(J, X) * g(X)) + t(m) * («productLaw»(J, X) * h(X))")),
				real_sum.Add.At(
					a.TermAs[Fun[Set[Nat], Real]]("λX:set(num). (&1 - t(m)) * («productLaw»(J, X) * g(X))"),
					a.TermAs[Fun[Set[Nat], Real]]("λX:set(num). t(m) * («productLaw»(J, X) * h(X))"),
					subsets),
				real_sum.ScalarLeft.At(
					a.TermAs[Real]("&1 - t(m)"),
					a.TermAs[Fun[Set[Nat], Real]]("λX:set(num). «productLaw»(J, X) * g(X)"),
					subsets),
				real_sum.ScalarLeft.At(
					a.TermAs[Real]("t(m)"),
					a.TermAs[Fun[Set[Nat], Real]]("λX:set(num). «productLaw»(J, X) * h(X)"),
					subsets),
				finite_set.FinitePowerset.At(J)))
	}),
})}

// ProductLawMarginals — the product law on the subsets of a finite set K, which
// puts each point j into the random set independently with probability t(j)
// between 0 and 1, is a probability law with one-point marginals t. The weight
// of a subset X, the product of t over X times the product of 1 − t over the
// rest of K, is nonnegative, the weights sum to 1, and the subsets holding a
// point i weigh t(i) together. A weight is a product of numbers in [0, 1]. The
// mass and the marginals go by induction on the points of K. On ∅ the law is the
// point mass at ∅ (productLawMeanEmpty), so its mass, the mean of 1, is 1. Adding
// a new point m to J, the law folds onto the subsets of J as productLawMeanFold
// tells, the weights of X and insert(m, X) adding up to the weight of X on J: the
// mass is J's, the subsets holding m weigh t(m) times J's mass, and for a point i
// of J the subsets holding i fold onto J's subsets holding i.
var ProductLawMarginals = productLawMarginalsThm{family.Add(registry.ProofEntry{
	Name: "ProductLawMarginals",
	Key:  "prop_c124e10d32769e57",
	Build: family.Theorem(Statement{
		Binders: "∀K:set(num). ∀t:(num → real).",
		Hypotheses: []string{
			"finite(K)",
			"∀j:num. j ∈ K ⇒ &0 ≤ t(j) ∧ t(j) ≤ &1",
		},
		Conclusion: "(∀X:set(num). X ⊆ K ⇒ &0 ≤ «productLaw»(K, X)) ∧ " +
			"Σ_{X∈{X:set(num) | X ⊆ K}} «productLaw»(K, X) = &1 ∧ " +
			"(∀i:num. i ∈ K ⇒ Σ_{X∈{X:set(num) | X ⊆ K ∧ i ∈ X}} «productLaw»(K, X) = t(i))",
	},
		func(a *Argument, K *Expr[Set[Nat]], t *Arrow[Nat, Real], finiteK, bounds Fact) {
			nonneg := a.Have(
				"each weight is a product of numbers in [0, 1]",
				"∀X:set(num). X ⊆ K ⇒ &0 ≤ «productLaw»(K, X)",
				Derive(func(b *Argument) {
					X := b.FixAs[Set[Nat]]("X")
					inK := b.Assume()
					onX := b.Have(
						"t is nonnegative on X",
						"∀j:num. j ∈ X ⇒ &0 ≤ t(j)",
						BySets(bounds, inK))
					offX := b.Have(
						"and 1 − t on the rest of K",
						"∀j:num. j ∈ K ∖ X ⇒ &0 ≤ &1 - t(j)",
						Derive(func(c *Argument) {
							j := c.FixAs[Nat]("j")
							outside := c.Assume()
							c.Show(
								"t(j) ≤ 1 at a point of K",
								ByArith(outside, set_basic.InDiff.At(K, X, j), bounds.At(j)))
						}))
					b.Show(
						"so the two products are nonnegative, and so is theirs",
						ByArith(
							onX,
							offX,
							real_product.Nonneg.At(X, t),
							real_product.Nonneg.At(b.TermAs[Set[Nat]]("K ∖ X"), b.TermAs[Fun[Nat, Real]]("λj:num. &1 - t(j)"))))
				}))
			identities := a.Have(
				"the weights sum to 1, and those of the subsets holding i to t(i)",
				"Σ_{X∈{X:set(num) | X ⊆ K}} «productLaw»(K, X) = &1 ∧ "+
					"(∀i:num. i ∈ K ⇒ Σ_{X∈{X:set(num) | X ⊆ K ∧ i ∈ X}} «productLaw»(K, X) = t(i))",
				ByInduction(finite_set.FiniteInductFresh, finiteK,
					Case(
						"on ∅ the law is the point mass at ∅, so its mass, the mean of 1, is 1; no point has a marginal",
						ByArith(
							set_basic.NotInEmpty,
							At(productLawMeanEmpty, t, a.TermAs[Fun[Set[Nat], Real]]("λX:set(num). &1")))),
					Case(
						"adding a new point m to J: the weights of X and insert(m, X) fold back to the weight of X on J",
						Derive(func(b *Argument) {
							m := b.FixAs[Nat]("m")
							J := b.FixAs[Set[Nat]]("J")
							step := b.Conjuncts(
								b.Assume(),
								"the weights on J sum to 1",
								"and give the subsets of J holding i the mass t(i)",
								"m is a new point",
								"J is finite")
							massJ, marginalsJ, fresh, finiteJ := step[0], step[1], step[2], step[3]

							factors := b.Have(
								"on insert(m, J) a subset X of J weighs 1 − t(m) "+
									"times its weight on J, and insert(m, X) t(m) times it",
								Statement{
									Binders:    "∀X:set(num).",
									Hypotheses: []string{"X ⊆ J"},
									Conclusion: "«productLaw»(insert(m, J), X) = (&1 - t(m)) * «productLaw»(J, X) ∧ " +
										"«productLaw»(insert(m, J), insert(m, X)) = t(m) * «productLaw»(J, X)",
								},
								By(finiteJ, fresh, At(productLawInsert, m, J)))
							folds := b.Have(
								"so the weights of X and insert(m, X) on insert(m, J) add up to the weight of X on J",
								Statement{
									Binders:    "∀X:set(num).",
									Hypotheses: []string{"X ⊆ J"},
									Conclusion: "«productLaw»(insert(m, J), X) + «productLaw»(insert(m, J), insert(m, X)) = " +
										"«productLaw»(J, X)",
								},
								Derive(func(c *Argument) {
									X := c.FixAs[Set[Nat]]("X")
									inJ := c.Assume()
									c.Show(
										"1 − t(m) and t(m) add up to 1",
										ByArith(inJ, factors.At(X)))
								}))

							subsets := b.TermAs[Set[Set[Nat]]]("{X:set(num) | X ⊆ J}")
							weight := b.TermAs[Fun[Set[Nat], Real]]("λX:set(num). «productLaw»(insert(m, J), X)")
							folded := b.TermAs[Fun[Set[Nat], Real]](
								"λX:set(num). «productLaw»(insert(m, J), X) + «productLaw»(insert(m, J), insert(m, X))")
							weightJ := b.TermAs[Fun[Set[Nat], Real]]("λX:set(num). «productLaw»(J, X)")
							mass := b.Have(
								"folded onto the subsets of J, the weights on insert(m, J) sum to J's",
								"Σ_{X∈{X:set(num) | X ⊆ insert(m, J)}} «productLaw»(insert(m, J), X) = &1",
								By(
									finiteJ,
									fresh,
									folds,
									massJ,
									real_sum.SubsetsSumFold.At(m, J, weight),
									real_sum.Congruence.At(subsets, folded, weightJ)))
							marginals := b.Have(
								"the subsets of insert(m, J) holding a point i weigh t(i)",
								Statement{
									Binders:    "∀i:num.",
									Hypotheses: []string{"i ∈ insert(m, J)"},
									Conclusion: "Σ_{X∈{X:set(num) | X ⊆ insert(m, J) ∧ i ∈ X}} «productLaw»(insert(m, J), X) = t(i)",
								},
								Derive(func(c *Argument) {
									i := c.FixAs[Nat]("i")
									inserted := c.Assume()
									c.Cases(c.TermAs[Bool]("i = m"))
									c.When(
										"at the new point, the subsets holding m are the "+
											"sets insert(m, X), weighing t(m) times J's weights",
										func(d *Argument, isM Fact) {
											d.Show(
												"which sum to t(m) times J's mass",
												ByArith(
													isM,
													finiteJ,
													fresh,
													factors,
													massJ,
													real_sum.SubsetsSumHoldingNew.At(m, J, weight),
													real_sum.Congruence.At(
														subsets,
														d.TermAs[Fun[Set[Nat], Real]]("λX:set(num). «productLaw»(insert(m, J), insert(m, X))"),
														d.TermAs[Fun[Set[Nat], Real]]("λX:set(num). t(m) * «productLaw»(J, X)")),
													real_sum.ScalarLeft.At(d.TermAs[Real]("t(m)"), weightJ, subsets)))
										})
									c.Otherwise(
										"at a point i of J, the subsets holding i fold onto J's subsets holding i",
										func(d *Argument, notM Fact) {
											inJ := d.Have(
												"i is a point of J",
												"i ∈ J",
												By(notM, inserted, set_basic.InInsert.At(J, m, i)))
											d.Show(
												"whose weights sum to t(i)",
												By(
													inJ,
													finiteJ,
													fresh,
													folds,
													marginalsJ.At(i),
													real_sum.SubsetsSumHoldingOld.At(m, i, J, weight),
													real_sum.Congruence.At(
														d.TermAs[Set[Set[Nat]]]("{X:set(num) | X ⊆ J ∧ i ∈ X}"),
														folded,
														weightJ)))
										})
								}))
							b.Show(
								"the mass and the marginals on insert(m, J)",
								By(mass, marginals))
						}))))
			a.Show(
				"the three properties of the law",
				By(nonneg, identities))
		}),
})}

// NearAdditiveMean — two probability laws μ and ν on the subsets of a finite
// set K that put the same mass on the subsets holding each point give nearly
// the same mean to a function N whose drop N(X) − N(X ∪ {i}) on adding a
// point i stays in a window [lo(i), lo(i) + wd(i)]: the mean under μ exceeds
// the mean under ν by at most the total width Σ wd(i). By induction on K, for
// all laws and all N at once. Adding a point m to J folds each law onto the
// subsets of J, merging X with X ∪ {m}; the folded laws keep their masses and
// their marginals on J, so the induction hypothesis compares their means.
// What the fold leaves out is the drop at m weighted by the mass on the
// subsets holding m — the marginal at m, the same for both laws and at most
// 1 — so the two leftovers differ by at most wd(m).
var NearAdditiveMean = nearAdditiveMeanThm{family.Add(registry.ProofEntry{
	Name: "NearAdditiveMean",
	Key:  "prop_e6bfe4ddacd03065",
	Build: family.Theorem(Statement{
		Binders: "∀K:set(num). ∀N μ ν:(set(num) → real). ∀lo wd:(num → real).",
		Hypotheses: []string{
			"finite(K)",
			"∀X:set(num). X ⊆ K ⇒ &0 ≤ μ(X) ∧ &0 ≤ ν(X)",
			"Σ_{X∈{X:set(num) | X ⊆ K}} μ(X) = &1",
			"Σ_{X∈{X:set(num) | X ⊆ K}} ν(X) = &1",
			"∀i:num. i ∈ K ⇒ Σ_{X∈{X:set(num) | X ⊆ K ∧ i ∈ X}} μ(X) = Σ_{X∈{X:set(num) | X ⊆ K ∧ i ∈ X}} ν(X)",
			"∀i:num. ∀X:set(num). i ∈ K ∧ X ⊆ K ∧ i ∉ X ⇒ «windowed»(N, i, X)",
		},
		Conclusion: "Σ_{X∈{X:set(num) | X ⊆ K}} μ(X) * N(X) ≤ " +
			"Σ_{X∈{X:set(num) | X ⊆ K}} ν(X) * N(X) + Σ_{i∈K} wd(i)",
	},
		func(a *Argument, K *Expr[Set[Nat]], finiteK Fact) {
			a.Show(
				"by induction on the finite set K, for all laws and all N at once",
				ByInduction(finite_set.FiniteInductFresh, finiteK,
					Case(
						"on ∅ both means are N(∅): each law puts its whole mass on the one subset ∅, and no width is added",
						Derive(func(b *Argument) {
							b.FixAs[Fun[Set[Nat], Real]]("N")
							μ := b.FixAs[Fun[Set[Nat], Real]]("μ")
							ν := b.FixAs[Fun[Set[Nat], Real]]("ν")
							b.FixAs[Fun[Nat, Real]]("lo")
							b.FixAs[Fun[Nat, Real]]("wd")
							laws := b.Conjuncts(
								b.Assume(),
								"μ and ν are nonnegative",
								"μ has mass 1",
								"ν has mass 1",
								"no point to have a marginal at",
								"no point to drop")
							only := b.Have(
								"∅ is the only subset of ∅",
								"∀f:(set(num) → real). Σ_{X∈{X:set(num) | X ⊆ ∅}} f(X) = f(∅)",
								Derive(func(c *Argument) {
									c.FixAs[Fun[Set[Nat], Real]]("f")
									c.Show(
										"a sum over {∅} is its one term",
										Simp(
											Fwd(finite_set.PowersetClauses),
											Fwd(real_sum.Clauses),
											Fwd(finite_set.FiniteRules),
											Fwd(set_basic.NotInEmpty)),
										ByArith())
								}))
							atEmpty := b.TermAs[Real]("N(∅)")
							b.Show(
								"so μ(∅) = ν(∅) = 1 and both means are N(∅)",
								Simp(
									Fwd(finite_set.PowersetClauses),
									Fwd(real_sum.Clauses),
									Fwd(finite_set.FiniteRules),
									Fwd(set_basic.NotInEmpty)),
								ByArith(
									Scaled(atEmpty, only.At(μ)),
									Scaled(atEmpty, only.At(ν)),
									Scaled(atEmpty, laws[1]),
									Scaled(atEmpty, laws[2])))
						})),
					Case(
						"adding a point m to J: fold each law onto the subsets of J, "+
							"compare the folds by induction, and bound what the fold leaves out",
						Derive(func(b *Argument) {
							m := b.FixAs[Nat]("m")
							J := b.FixAs[Set[Nat]]("J")
							step := b.Conjuncts(
								b.Assume(),
								"the claim on J, for all laws and all N",
								"m is a new point",
								"J is finite")
							ih, fresh, finiteJ := step[0], step[1], step[2]
							N := b.FixAs[Fun[Set[Nat], Real]]("N")
							μ := b.FixAs[Fun[Set[Nat], Real]]("μ")
							ν := b.FixAs[Fun[Set[Nat], Real]]("ν")
							lo := b.FixAs[Fun[Nat, Real]]("lo")
							wd := b.FixAs[Fun[Nat, Real]]("wd")
							laws := b.Conjuncts(
								b.Assume(),
								"μ and ν are nonnegative on the subsets of insert(m, J)",
								"μ has mass 1",
								"ν has mass 1",
								"μ and ν have the same marginals",
								"N's drops stay in their windows")
							nonneg, massμ, massν, marginals, drops := laws[0], laws[1], laws[2], laws[3], laws[4]

							subsets := b.TermAs[Set[Set[Nat]]]("{X:set(num) | X ⊆ J}")
							finiteSubsets := b.Have(
								"J has finitely many subsets",
								"finite({X:set(num) | X ⊆ J})",
								By(finiteJ, finite_set.FinitePowerset.At(J)))

							nonnegJ := b.Conjuncts(
								b.Simplified(nonneg, Fwd(set_order.ForallSubsetInsert)),
								"μ and ν are nonnegative on the subsets of J",
								"and on their insertions of m")
							onJ, onInsertions := nonnegJ[0], nonnegJ[1]
							dropsJ := b.Have(
								"the drops at the points of J stay in their windows on the subsets of J",
								"∀i:num. ∀X:set(num). i ∈ J ∧ X ⊆ J ∧ i ∉ X ⇒ «windowed»(N, i, X)",
								BySets(drops))
							dropsM := b.Have(
								"and so does the drop at m",
								"∀X:set(num). X ⊆ J ⇒ «windowed»(N, m, X)",
								BySets(drops, fresh))

							foldedNonneg := b.Have(
								"the folded laws are nonnegative",
								"∀X:set(num). X ⊆ J ⇒ &0 ≤ μ(X) + μ(insert(m, X)) ∧ &0 ≤ ν(X) + ν(insert(m, X))",
								Derive(func(c *Argument) {
									X := c.FixAs[Set[Nat]]("X")
									inJ := c.Assume()
									c.Show(
										"each is a sum of two nonnegative masses",
										ByArith(inJ, onJ.At(X), onInsertions.At(X)))
								}))
							foldedMarginals := b.Have(
								"the folded laws have the same marginals on J",
								Statement{
									Binders:    "∀i:num.",
									Hypotheses: []string{"i ∈ J"},
									Conclusion: "Σ_{X∈{X:set(num) | X ⊆ J ∧ i ∈ X}} (μ(X) + μ(insert(m, X))) = " +
										"Σ_{X∈{X:set(num) | X ⊆ J ∧ i ∈ X}} (ν(X) + ν(insert(m, X)))",
								},
								Derive(func(c *Argument) {
									i := c.FixAs[Nat]("i")
									inJ := c.Assume()
									c.Show(
										"each is the marginal at i of the law it folds",
										By(
											inJ,
											finiteJ,
											fresh,
											real_sum.SubsetsSumHoldingOld.At(m, i, J, μ),
											real_sum.SubsetsSumHoldingOld.At(m, i, J, ν),
											marginals.At(i),
											set_basic.InInsert.At(J, m, i)))
								}))
							folded := b.Have(
								"by induction, the means of the folded laws differ by at most the widths on J",
								"Σ_{X∈{X:set(num) | X ⊆ J}} (μ(X) + μ(insert(m, X))) * N(X) ≤ "+
									"Σ_{X∈{X:set(num) | X ⊆ J}} (ν(X) + ν(insert(m, X))) * N(X) + Σ_{i∈J} wd(i)",
								By(
									ih.At(
										N,
										b.TermAs[Fun[Set[Nat], Real]]("λX:set(num). μ(X) + μ(insert(m, X))"),
										b.TermAs[Fun[Set[Nat], Real]]("λX:set(num). ν(X) + ν(insert(m, X))"),
										lo,
										wd),
									foldedNonneg,
									finiteJ,
									fresh,
									real_sum.SubsetsSumFold.At(m, J, μ),
									massμ,
									real_sum.SubsetsSumFold.At(m, J, ν),
									massν,
									foldedMarginals,
									dropsJ))

							leftover := b.Have(
								"folding a law moves the drop at m, weighted by the law on the subsets holding m, out of its mean",
								"∀f:(set(num) → real). "+
									"    Σ_{X∈{X:set(num) | X ⊆ insert(m, J)}} f(X) * N(X) = "+
									"    Σ_{X∈{X:set(num) | X ⊆ J}} (f(X) + f(insert(m, X))) * N(X) - "+
									"    Σ_{X∈{X:set(num) | X ⊆ J}} f(insert(m, X)) * (N(X) - N(insert(m, X)))",
								Derive(func(c *Argument) {
									c.FixAs[Fun[Set[Nat], Real]]("f")
									regroup := c.Have(
										"termwise, the two terms of a fold regroup",
										"∀X:set(num). "+
											"    f(X) * N(X) + f(insert(m, X)) * N(insert(m, X)) = "+
											"    (f(X) + f(insert(m, X))) * N(X) - f(insert(m, X)) * (N(X) - N(insert(m, X)))",
										c.ForEach(func(_ *Expr[Set[Nat]]) Action { return ByArith() }))
									c.Show(
										"split the mean, then regroup it termwise",
										By(
											finiteJ,
											fresh,
											finiteSubsets,
											regroup,
											real_sum.SubsetsSumFold.At(m, J, c.TermAs[Fun[Set[Nat], Real]]("λX:set(num). f(X) * N(X)")),
											real_sum.Sub.At(
												subsets,
												c.TermAs[Fun[Set[Nat], Real]]("λX:set(num). (f(X) + f(insert(m, X))) * N(X)"),
												c.TermAs[Fun[Set[Nat], Real]]("λX:set(num). f(insert(m, X)) * (N(X) - N(insert(m, X)))")),
											real_sum.CongruenceEverywhere.At(
												subsets,
												c.TermAs[Fun[Set[Nat], Real]](
													"λX:set(num). f(X) * N(X) + f(insert(m, X)) * N(insert(m, X))"),
												c.TermAs[Fun[Set[Nat], Real]](
													"λX:set(num). (f(X) + f(insert(m, X))) * N(X) - f(insert(m, X)) * (N(X) - N(insert(m, X)))"))))
								}))
							sameMass := b.Have(
								"both laws put the same mass on the subsets holding m",
								"Σ_{X∈{X:set(num) | X ⊆ J}} μ(insert(m, X)) = Σ_{X∈{X:set(num) | X ⊆ J}} ν(insert(m, X))",
								By(
									finiteJ,
									fresh,
									real_sum.SubsetsSumHoldingNew.At(m, J, μ),
									real_sum.SubsetsSumHoldingNew.At(m, J, ν),
									marginals.At(m),
									set_basic.InInsert.At(J, m, m)))
							lower := b.Have(
								"μ's leftover is at least lo(m) times that mass",
								"lo(m) * Σ_{X∈{X:set(num) | X ⊆ J}} μ(insert(m, X)) ≤ "+
									"Σ_{X∈{X:set(num) | X ⊆ J}} μ(insert(m, X)) * (N(X) - N(insert(m, X)))",
								Derive(func(c *Argument) {
									termwise := c.Have(
										"termwise, as μ is nonnegative and the drop at m is at least lo(m)",
										"∀X:set(num). X ⊆ J ⇒ lo(m) * μ(insert(m, X)) ≤ μ(insert(m, X)) * (N(X) - N(insert(m, X)))",
										Derive(func(d *Argument) {
											X := d.FixAs[Set[Nat]]("X")
											inJ := d.Assume()
											d.Show(
												"a nonnegative weight keeps the bound",
												ByArith(inJ, dropsM.At(X), onInsertions.At(X)))
										}))
									c.Show(
										"sum the termwise bound",
										By(
											finiteSubsets,
											termwise,
											real_sum.ScalarLeft.At(
												c.TermAs[Real]("lo(m)"),
												c.TermAs[Fun[Set[Nat], Real]]("λX:set(num). μ(insert(m, X))"),
												subsets),
											real_sum.Monotone.At(
												subsets,
												c.TermAs[Fun[Set[Nat], Real]]("λX:set(num). lo(m) * μ(insert(m, X))"),
												c.TermAs[Fun[Set[Nat], Real]]("λX:set(num). μ(insert(m, X)) * (N(X) - N(insert(m, X)))"))))
								}))
							upper := b.Have(
								"ν's leftover is at most lo(m) + wd(m) times that mass",
								"Σ_{X∈{X:set(num) | X ⊆ J}} ν(insert(m, X)) * (N(X) - N(insert(m, X))) ≤ "+
									"(lo(m) + wd(m)) * Σ_{X∈{X:set(num) | X ⊆ J}} ν(insert(m, X))",
								Derive(func(c *Argument) {
									termwise := c.Have(
										"termwise, as ν is nonnegative and the drop at m is at most lo(m) + wd(m)",
										Statement{
											Binders:    "∀X:set(num).",
											Hypotheses: []string{"X ⊆ J"},
											Conclusion: "ν(insert(m, X)) * (N(X) - N(insert(m, X))) ≤ (lo(m) + wd(m)) * ν(insert(m, X))",
										},
										Derive(func(d *Argument) {
											X := d.FixAs[Set[Nat]]("X")
											inJ := d.Assume()
											d.Show(
												"a nonnegative weight keeps the bound",
												ByArith(inJ, dropsM.At(X), onInsertions.At(X)))
										}))
									c.Show(
										"sum the termwise bound",
										By(
											finiteSubsets,
											termwise,
											real_sum.ScalarLeft.At(
												c.TermAs[Real]("lo(m) + wd(m)"),
												c.TermAs[Fun[Set[Nat], Real]]("λX:set(num). ν(insert(m, X))"),
												subsets),
											real_sum.Monotone.At(
												subsets,
												c.TermAs[Fun[Set[Nat], Real]]("λX:set(num). ν(insert(m, X)) * (N(X) - N(insert(m, X)))"),
												c.TermAs[Fun[Set[Nat], Real]]("λX:set(num). (lo(m) + wd(m)) * ν(insert(m, X))"))))
								}))

							atMostOne := b.Have(
								"the mass on the subsets holding m is at most 1",
								"Σ_{X∈{X:set(num) | X ⊆ J}} ν(insert(m, X)) ≤ &1",
								ByArith(
									finiteJ,
									fresh,
									massν,
									onJ,
									real_sum.SubsetsSumInsert.At(m, J, ν),
									real_sum.Nonneg.At(subsets, ν)))
							slack := b.Have(
								"wd(m) ≥ 0, as the window at ∅ shows, so weighted by that mass it is at most wd(m)",
								"wd(m) * Σ_{X∈{X:set(num) | X ⊆ J}} ν(insert(m, X)) ≤ wd(m)",
								ByArith(atMostOne, dropsM.At(b.TermAs[Set[Nat]]("∅")), set_order.EmptySubset.At(J)))
							widths := b.Have(
								"the widths on insert(m, J) are wd(m) and the widths on J",
								"Σ_{i∈insert(m, J)} wd(i) = wd(m) + Σ_{i∈J} wd(i)",
								By(finiteJ, fresh, real_sum.Clauses))
							b.Show(
								"the folded means are within the widths on J, and the leftovers differ by at most wd(m)",
								ByArith(
									leftover.At(μ),
									leftover.At(ν),
									folded,
									lower,
									upper,
									Scaled(b.TermAs[Real]("lo(m)"), sameMass),
									slack,
									widths))
						}))))
		}),
})}
