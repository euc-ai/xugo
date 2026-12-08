// Countable cube covers give the null ideal and exclude nonempty open sets.

package vec_null

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/real/extended_nonneg_real"
	"github.com/euc-ai/xugo/library/proofs/real/real_archimedean"
	"github.com/euc-ai/xugo/library/proofs/real/real_order_ring"
	"github.com/euc-ai/xugo/library/proofs/real/real_pow"
	"github.com/euc-ai/xugo/library/proofs/real/real_ring"
	"github.com/euc-ai/xugo/library/proofs/real/real_series"
	"github.com/euc-ai/xugo/library/proofs/real/tower/real_construction"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinal"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_algebra"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/proofs/vector/euclidean"
	"github.com/euc-ai/xugo/library/proofs/vector/euclidean_topology"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_space"
	"github.com/euc-ai/xugo/library/registry"
)

// NullEmpty — the empty set is null in every dimension.
var NullEmpty = nullEmptyThm{family.Add(registry.ProofEntry{
	Name: "NullEmpty",
	Key:  "prop_d27df05bd3c262a4",
	Build: family.Theorem("∀n:num. vec_null_set⟨n⟩(∅)",
		func(a *Argument, n *Expr[Nat]) {
			a.Cases(a.TermAs[Bool]("n = 0"))
			a.When(
				"in dimension zero the empty set meets the dimension-zero clause",
				func(b *Argument, zeroDimension Fact) {
					b.Show(
						"n is 0 and the set is empty, the definition's dimension-zero clause",
						Simp(Fwd(NullSetDef)),
						Left(),
						By(zeroDimension))
				})
			a.Otherwise(
				"in positive dimension cubes of radius zero cover the empty set",
				func(b *Argument, nonzero Fact) {
					positive := b.Have(
						"the dimension is positive",
						"0 < n",
						By(nonzero, nat_order.PosIffNonzero))
					b.Do(Simp(Fwd(NullSetPositiveDimension), Fwd(positive)), SplitConj(
						Case(
							"the empty set is contained in the vector carrier",
							BySets(),
						),
						Case(
							"zero-radius cubes at the origin give a cover of total volume zero",
							Derive(func(c *Argument) {
								c.FixAs[Real]("ε")
								positiveε := c.Assume()
								c.Take(c.TermAs[Fun2[Nat, Nat, Real]]("λj:num. λi:num. &0"))
								c.Take(c.TermAs[Fun[Nat, Real]]("λj:num. &0"))
								c.Take(c.TermAs[Real]("&0"))
								c.Do(SplitConjAll(
									Case(
										"the centres are zero-padded vectors",
										Unfold(vec_space.VecDef)),
									Case(
										"the radii are nonnegative",
										By(real_order_ring.LessEqRefl)),
									Case(
										"the cover condition is vacuous for the empty set",
										BySets()),
									Case(
										"each cube has zero volume, so the volumes sum to zero",
										Simp(Fwd(real_ring.MulRightZero), Fwd(real_pow.ZeroPow)),
										By(real_series.SumsZero),
									),
									Case(
										"zero is below the given volume bound",
										By(positiveε)),
								))
							}),
						),
					))
				})
		}),
})}

// NullZeroDimension — the empty set is the only null subset of ℝ⁰: the
// definition's dimension-zero clause asks exactly that the set be empty.
var NullZeroDimension = nullZeroDimensionThm{family.Add(registry.ProofEntry{
	Name: "NullZeroDimension",
	Key:  "prop_6e0fafb8e1f78c3d",
	Build: family.Theorem("∀S:set(num → real). vec_null_set⟨0⟩(S) ⇔ S = ∅",
		func(a *Argument, S *Expr[Set[Fun[Nat, Real]]]) {
			a.Iff()
			a.Forward(
				"a null set of ℝ⁰ meets the dimension-zero clause, so it is empty",
				func(b *Argument, null Fact) {
					b.Show(
						"the cube-cover clause asks for a positive dimension",
						By(null, At(NullSetDef, b.TermAs[Nat]("0"), S)))
				})
			a.Backward(
				"the empty set is null in every dimension",
				func(b *Argument, empty Fact) {
					b.Show(
						"in particular in dimension zero",
						Simp(Fwd(empty)),
						By(NullEmpty))
				})
		}),
})}

// NullSetPositiveDimension — in positive dimension a set is null exactly
// when it consists of n-vectors and has countable cube covers of
// arbitrarily small total volume: the definition's dimension-zero clause
// cannot hold there.
var NullSetPositiveDimension = nullSetPositiveDimensionThm{family.Add(registry.ProofEntry{
	Name: "NullSetPositiveDimension",
	Key:  "prop_46d0dccb91555626",
	Build: family.Theorem(Statement{
		Binders:    "∀n:num. ∀S:set(num → real).",
		Hypotheses: []string{"0 < n"},
		Conclusion: "vec_null_set⟨n⟩(S) ⇔ " +
			"S ⊆ {x:num → real | vec⟨n⟩(x)} ∧ " +
			"(∀ε:real. " +
			"    &0 < ε ⇒ " +
			"    ∃c:(num → num → real). ∃r:(num → real). ∃s:real. " +
			"        (∀j:num. vec⟨n⟩(c(j)) ∧ &0 ≤ r(j)) ∧ " +
			"        (∀x:(num → real). x ∈ S ⇒ ∃j:num. ∀i:num. i < n ⇒ |x(i) - c(j, i)| < r(j)) ∧ " +
			"        real_sums(λj:num. (&2 * r(j)) ^ n, s) ∧ " +
			"        s < ε)",
	}, func(a *Argument, n *Expr[Nat], S *Expr[Set[Fun[Nat, Real]]], positive Fact) {
		a.Iff()
		a.Forward(
			"a null set meets one of the definition's clauses",
			func(b *Argument, null Fact) {
				b.Show(
					"and the dimension-zero clause asks for n = 0, against 0 < n",
					ByArith(positive, b.Unfolded(null, NullSetDef)))
			})
		a.Backward(
			"the cube-cover clause with 0 < n is the definition's second clause",
			func(b *Argument, covers Fact) {
				clause := b.Conjuncts(
					covers,
					"S consists of n-vectors",
					"S has countable cube covers of arbitrarily small volume")
				b.Show(
					"so S is null",
					Unfold(NullSetDef),
					By(positive, clause[0], clause[1]))
			})
	}),
})}

// NullSetFiniteCubes — a set of n-vectors, n > 0, is null when for every
// ε > 0 finitely many cubes of one radius cover it with total volume below
// ε: padded with cubes of radius zero, the N cubes are a sequence whose
// volumes sum to N·(2r)ⁿ.
var NullSetFiniteCubes = nullSetFiniteCubesThm{family.Add(registry.ProofEntry{
	Name: "NullSetFiniteCubes",
	Key:  "prop_fc4cabb12f9e095d",
	Build: family.Theorem(Statement{
		Binders: "∀n:num. ∀S:set(num → real).",
		Hypotheses: []string{
			"0 < n",
			"S ⊆ {x:num → real | vec⟨n⟩(x)}",
			"∀ε:real. " +
				"    &0 < ε ⇒ " +
				"    ∃N:num. ∃c:(num → num → real). ∃r:real. " +
				"        &0 ≤ r ∧ " +
				"        (∀j:num. j < N ⇒ vec⟨n⟩(c(j))) ∧ " +
				"        (∀x:(num → real). x ∈ S ⇒ ∃j:num. j < N ∧ ∀i:num. i < n ⇒ |x(i) - c(j, i)| < r) ∧ " +
				"        &N * (&2 * r) ^ n < ε",
		},
		Conclusion: "vec_null_set⟨n⟩(S)",
	}, func(
		a *Argument,
		n *Expr[Nat],
		S *Expr[Set[Fun[Nat, Real]]],
		positive, carried, finiteCovers Fact,
	) {
		a.Do(Simp(Fwd(NullSetPositiveDimension), Fwd(positive)), SplitConj(
			Case(
				"S consists of n-vectors",
				By(carried)),
			Case(
				"padded with cubes of radius zero, the finite cover at ε is a cube sequence of the same volume",
				Derive(func(b *Argument) {
					ε := b.FixAs[Real]("ε")
					positiveε := b.Assume()
					N, _, r, cover := b.Unpack3As[Nat, Fun2[Nat, Nat, Real], Real](
						GroupPremises(positiveε, finiteCovers.At(ε)), "N", "c", "r")
					parts := b.Conjuncts(
						cover,
						"the radius is nonnegative",
						"the N centres are n-vectors",
						"the N cubes cover S",
						"their total volume is below ε")
					b.Take(b.TermAs[Fun2[Nat, Nat, Real]]("λj:num. COND(j < N, c(j), λi:num. &0)"))
					b.Take(b.TermAs[Fun[Nat, Real]]("λj:num. COND(j < N, r, &0)"))
					b.Take(b.TermAs[Real]("&N * (&2 * r) ^ n"))
					b.Do(SplitConjAll(
						Case(
							"the centres are n-vectors: the N given ones, then the origin",
							Derive(func(d *Argument) {
								j := d.FixAs[Nat]("j")
								d.Cases(d.TermAs[Bool]("j < N"))
								d.When(
									"a given centre is an n-vector",
									func(e *Argument, given Fact) {
										e.Do(Simp(Fwd(given)), By(given, parts[1].At(j)))
									})
								d.Otherwise(
									"the origin is an n-vector",
									func(e *Argument, padding Fact) {
										e.Do(Simp(Fwd(padding)), Simp(Fwd(vec_space.VecDef)), ByArith())
									})
							})),
						Case(
							"the radii are nonnegative",
							b.ForEach(func(j *Expr[Nat]) Action { return ByArith(parts[0]) })),
						Case(
							"each point of S lies in one of the N given cubes",
							Derive(func(d *Argument) {
								x := d.FixAs[Fun[Nat, Real]]("x")
								inS := d.Assume()
								j, inCube := d.UnpackAs[Nat](GroupPremises(inS, parts[2].At(x)), "j")
								cube := d.Conjuncts(
									inCube,
									"the cube j is one of the N",
									"x lies in it")
								d.Take(j)
								d.Show(
									"so x lies in the cube j of the padded sequence",
									Simp(Fwd(cube[0])),
									By(Normalized, cube[1]))
							})),
						Case(
							"the first N volumes are (2r)ⁿ and the rest vanish, so they sum to N·(2r)ⁿ",
							By(positive, paddedCubeSeriesSum.At(n, N, r))),
						Case(
							"which is below ε",
							By(parts[3])),
					))
				})),
		))
	}),
})}

// NullSubset — subsets of null sets are null.
var NullSubset = nullSubsetThm{family.Add(registry.ProofEntry{
	Name: "NullSubset",
	Key:  "prop_c3c6428ee7b7bc6",
	Build: family.Theorem(Statement{
		Binders: "∀n:num. ∀S T:set(num → real).",
		Hypotheses: []string{
			"S ⊆ T",
			"vec_null_set⟨n⟩(T)",
		},
		Conclusion: "vec_null_set⟨n⟩(S)",
	}, func(a *Argument, n *Expr[Nat], S, T *Expr[Set[Fun[Nat, Real]]], inclusion, nullT Fact) {
		criterion := a.Unfolded(nullT, NullSetDef)
		a.Do(criterion.SplitDisj(
			LeftHolds(
				"in dimension zero, any subset of T is empty",
				Given(func(b *Argument, zeroDimension Fact) {
					parts := b.Conjuncts(
						zeroDimension,
						"the dimension is zero",
						"T is empty")
					b.Show(
						"n is 0, and S, inside the empty T, is empty",
						Simp(Fwd(NullSetDef)),
						Left(),
						BySets(parts[1], parts[0], inclusion))
				}),
			),
			RightHolds(
				"in positive dimension, every cover of T also covers S",
				Given(func(b *Argument, positiveDimension Fact) {
					parts := b.Conjuncts(
						positiveDimension,
						"the dimension is positive",
						"T lies in the vector carrier",
						"T admits cube covers of arbitrarily small volume")
					b.Do(Simp(Fwd(NullSetPositiveDimension), Fwd(parts[0])), SplitConj(
						Case(
							"S lies in the vector carrier by inclusion",
							BySets(inclusion, parts[1])),
						Case(
							"S has cube covers of arbitrarily small volume: every cover of T covers it",
							Derive(func(d *Argument) {
								ε := d.FixAs[Real]("ε")
								bound := d.Assume()
								c, r, s, cover := d.Unpack3(GroupPremises(bound, parts[2].At(ε)))
								d.Take(c)
								d.Take(r)
								d.Take(s)
								d.Do(BySets(inclusion, cover))
							}),
						),
					))
				}),
			),
		))
	}),
})}

// NullCountableUnion — a countable union of null sets is null.
var NullCountableUnion = nullCountableUnionThm{family.Add(registry.ProofEntry{
	Name: "NullCountableUnion",
	Key:  "prop_744d3625d029935e",
	Build: family.Theorem(Statement{
		Binders: "∀n:num. ∀C:set(set(num → real)).",
		Hypotheses: []string{
			"countable(C)",
			"∀S:set(num → real). S ∈ C ⇒ vec_null_set⟨n⟩(S)",
		},
		Conclusion: "vec_null_set⟨n⟩(⋃C)",
	}, func(a *Argument, n *Expr[Nat], C *Expr[Set[Set[Fun[Nat, Real]]]], countable, nullSets Fact) {
		a.Cases(a.TermAs[Bool]("n = 0"))
		a.When(
			"in dimension zero every member is empty",
			func(b *Argument, zeroDimension Fact) {
				emptySets := b.Have(
					"every member is empty",
					"∀S:set(num → real). S ∈ C ⇒ S = ∅",
					Derive(func(c *Argument) {
						S := c.FixAs[Set[Fun[Nat, Real]]]("S")
						member := c.Assume()
						c.Do(By(nullSets.At(S), zeroDimension, member, NullZeroDimension.At(S)))
					}))
				b.Show(
					"n is 0 and ⋃C is empty, the definition's dimension-zero clause",
					Simp(Fwd(NullSetDef)),
					Left(),
					BySets(emptySets, zeroDimension))
			})
		a.Otherwise(
			"in positive dimension, combine cube covers with summable volume budgets",
			func(b *Argument, nonzero Fact) {
				positive := b.Have(
					"the dimension is positive",
					"0 < n",
					By(nonzero, nat_order.PosIffNonzero))
				b.Do(Simp(Fwd(NullSetPositiveDimension), Fwd(positive)), SplitConj(
					Case(
						"the union lies in the vector carrier",
						Derive(func(c *Argument) {
							carried := c.Have(
								"each member lies in the vector carrier",
								"∀S:set(num → real). S ∈ C ⇒ S ⊆ {x:num → real | vec⟨n⟩(x)}",
								Derive(func(d *Argument) {
									S := d.FixAs[Set[Fun[Nat, Real]]]("S")
									member := d.Assume()
									d.Do(By(nullSets.At(S), positive, member, NullSetPositiveDimension.At(n, S)))
								}))
							c.Do(BySets(carried))
						})),
					Case(
						"⋃C has cube covers of arbitrarily small volume: its members' "+
							"covers, at summable budgets, joined into one sequence",
						Derive(func(c *Argument) {
							nullUnionCover(c, n, C, countable, nullSets)
						})),
				))
			})
	}),
})}

// nullUnionCover closes the cube-cover clause for ⋃C in positive dimension, with the budget
// (ε/4)·(1/2)^j for row j.
func nullUnionCover(
	a *Argument,
	n *Expr[Nat],
	C *Expr[Set[Set[Fun[Nat, Real]]]],
	countable, nullSets Fact,
) {
	a.FixAs[Real]("ε")
	positive := a.Assume()
	f, enumerated := a.Obtain(
		"enumerate the members of C",
		"∃f:num → set(num → real). C ⊆ image(f, 𝕌⟨A:num⟩)",
		By(countable, cardinal.CountableCover.At(C)))
	_, padded := a.LetAs[Fun[Nat, Set[Fun[Nat, Real]]]]("F", "λj:num. COND(f(j) ∈ C, f(j), ∅)")
	b, budget := a.LetAs[Fun[Nat, Real]]("b", "λj:num. (ε / &4) * (&1 / &2) ^ j")
	nullRows := a.Have(
		"the enumerated sets and the empty padding are null",
		"∀j:num. vec_null_set⟨n⟩(F(j))",
		Derive(func(d *Argument) {
			j := d.FixAs[Nat]("j")
			d.Cases(d.TermAs[Bool]("f(j) ∈ C"))
			d.When(
				"a member of C is null",
				func(e *Argument, member Fact) {
					e.Do(By(nullSets.At(f.Apply(j)), padded, member))
				})
			d.Otherwise(
				"the empty padding is null",
				func(e *Argument, outside Fact) {
					e.Do(By(outside, padded, NullEmpty))
				})
		}))
	positiveBudgets := a.Have(
		"every geometric budget is positive",
		"∀j:num. &0 < b(j)",
		Derive(func(d *Argument) {
			j := d.FixAs[Nat]("j")
			d.Do(ByArith(budget, positive, real_pow.PowPos.At(d.TermAs[Real]("&1 / &2"), j)))
		}))
	_, isCover := a.LetAs[Fun[Nat, Fun3[Fun2[Nat, Nat, Real], Fun[Nat, Real], Real, Bool]]]("P",
		"λj:num. λc:(num → num → real). λr:(num → real). λs:real. "+
			"    (∀k:num. vec⟨n⟩(c(k)) ∧ &0 ≤ r(k)) ∧ "+
			"    (∀x:(num → real). x ∈ F(j) ⇒ ∃k:num. ∀i:num. i < n ⇒ |x(i) - c(k, i)| < r(k)) ∧ "+
			"    real_sums(λk:num. (&2 * r(k)) ^ n, s) ∧ "+
			"    s < b(j)")
	existsCover := a.Have(
		"each row has a cube cover of volume below its budget",
		"∀j:num. ∃c:(num → num → real). ∃r:(num → real). ∃s:real. P(j, c, r, s)",
		Derive(func(d *Argument) {
			j := d.FixAs[Nat]("j")
			d.Do(Simp(Fwd(isCover)))
			row := d.Have(
				"the padded set at j is null",
				"vec_null_set⟨n⟩(F(j))",
				By(nullRows.At(j)))
			covers := d.Conjuncts(
				d.Simplified(row, Fwd(NullSetPositiveDimension)),
				"the row lies in the carrier",
				"arbitrarily small cube covers of the row")
			c, r, s, data := d.Unpack3(
				GroupPremises(positiveBudgets.At(j), covers[1].At(d.TermAs[Real]("b(j)"))))
			d.Take(c)
			d.Take(r)
			d.Take(s)
			d.Show(
				"the cube-cover clause at the row budget",
				By(data))
		}))
	_, _, totals, rows := a.Obtain3(
		"choose a cube cover for each row",
		"∃centres:(num → num → num → real). ∃radii:(num → num → real). ∃totals:(num → real). ∀j:num. "+
			"    P(j, centres(j), radii(j), totals(j))",
		By(existsCover))
	a.Do(rows.Simp(Fwd(isCover)))
	u, volume := a.LetAs[Fun2[Nat, Nat, Real]]("u", "λj:num. λk:num. (&2 * radii(j, k)) ^ n")
	rowSums := a.Have(
		"the volume series of each row sums to its chosen total",
		"∀j:num. real_sums(u(j), totals(j))",
		Derive(func(d *Argument) {
			j := d.FixAs[Nat]("j")
			d.Do(Simp(Fwd(volume)), By(Normalized, rows.At(j), volume))
		}))
	nonnegative := a.Have(
		"every cube volume is nonnegative",
		"∀j k:num. &0 ≤ u(j, k)",
		Derive(func(d *Argument) {
			j := d.FixAs[Nat]("j")
			d.FixAs[Nat]("k")
			d.Do(Simp(Fwd(volume)), ByArith(rows.At(j)))
		}))
	rowBound := a.Have(
		"each row total is bounded by its budget",
		"∀j:num. totals(j) ≤ b(j)",
		Derive(func(d *Argument) {
			j := d.FixAs[Nat]("j")
			d.Do(ByArith(rows.At(j)))
		}))
	nonnegativeTotals := a.Have(
		"each row total is nonnegative",
		"∀j:num. &0 ≤ totals(j)",
		Derive(func(d *Argument) {
			j := d.FixAs[Nat]("j")
			d.Do(By(
				nonnegative,
				rowSums.At(j),
				real_series.SumsZero,
				At(real_series.SumsLessEq, d.TermAs[Fun[Nat, Real]]("λk:num. &0"),
					d.TermAs[Fun[Nat, Real]]("u(j)"), d.TermAs[Real]("&0"), totals.Apply(j))))
		}))
	budgetTotal := a.Have(
		"the row budgets sum by the geometric series",
		"real_sums(b, ε / &4 * real_inv(&1 - &1 / &2))",
		Derive(func(d *Argument) {
			geometric := d.Have(
				"the geometric sequence of ratio one-half sums",
				"real_sums(λj:num. (&1 / &2) ^ j, real_inv(&1 - &1 / &2))",
				ByArith(real_series.Geometric.At(d.TermAs[Real]("&1 / &2"))))
			d.Do(By(
				geometric,
				budget,
				real_series.SumsScale.At(
					d.TermAs[Fun[Nat, Real]]("λj:num. (&1 / &2) ^ j"),
					d.TermAs[Real]("real_inv(&1 - &1 / &2)"), d.TermAs[Real]("ε / &4"))))
		}))
	dominated := a.Have(
		"the absolute row totals are bounded by the budgets",
		"∀j:num. 0 ≤ j ⇒ |totals(j)| ≤ b(j)",
		Derive(func(d *Argument) {
			j := d.FixAs[Nat]("j")
			d.Assume()
			d.Do(ByArith(nonnegativeTotals.At(j), rowBound.At(j)))
		}))
	budgetSum := a.TermAs[Real]("ε / &4 * real_inv(&1 - &1 / &2)")
	v, totalSeries := a.Obtain(
		"the row totals sum by comparison",
		"∃v:real. real_sums(totals, v)",
		By(dominated, budgetTotal, At(real_series.Comparison, totals, b, budgetSum, a.TermAs[Nat]("0"))))
	bounded := a.Have(
		"the sum of the row totals is bounded by the sum of the budgets",
		"v ≤ ε / &4 * real_inv(&1 - &1 / &2)",
		By(rowBound, totalSeries, budgetTotal, At(real_series.SumsLessEq, totals, b, v, budgetSum)))
	belowBudget := a.Have(
		"the combined volume is below ε",
		"v < ε",
		Derive(func(d *Argument) {
			inverse := d.Have(
				"the inverse factor of the geometric series is two",
				"real_inv(&1 - &1 / &2) = &2",
				ByArith())
			d.Do(ByArith(bounded, positive, inverse))
		}))
	flattenNullUnionCover(
		a, u, v, volume, enumerated, padded, rows, nonnegative, rowSums, totalSeries, belowBudget)
}

// flattenNullUnionCover closes the cover of ⋃C by the row covers renumbered along ℕ × ℕ ≅ ℕ.
func flattenNullUnionCover(a *Argument, u *Expr[Fun2[Nat, Nat, Real]], v Term,
	volume, enumerated, padded, rows, nonnegative, rowSums, totalSeries, belowBudget Fact,
) {
	pairUniverse := a.TermAs[Set[Prod[Nat, Nat]]]("𝕌")
	natUniverse := a.TermAs[Set[Nat]]("𝕌")
	p, bijection := a.Obtain(
		"number pairs of indices bijectively",
		"∃p:(prod(num, num) → num). "+
			"    injective_on(𝕌⟨A:prod(num, num)⟩, p) ∧ image(p, 𝕌⟨A:prod(num, num)⟩) = 𝕌⟨A:num⟩",
		By(
			At(cardinal.CardEqDef.Inst(TypeBinder.BindA[Prod[Nat, Nat]](), TypeBinder.BindB[Nat]()),
				pairUniverse, natUniverse),
			cardinal.PairNumBijection))
	maps := a.Conjuncts(
		bijection,
		"the index map is injective",
		"the index map is onto")
	_, decoding := a.LetAs[Fun[Nat, Prod[Nat, Nat]]]("e", "inverse_on(𝕌⟨A:prod(num, num)⟩, p)")
	encodeDecode := a.Have(
		"encoding a decoded index returns that index",
		"∀l:num. p(e(l)) = l",
		Derive(func(b *Argument) {
			l := b.FixAs[Nat]("l")
			b.Do(BySets(
				decoding,
				maps[1],
				At(
					functions.InverseOnRight.Inst(TypeBinder.BindA[Prod[Nat, Nat]](), TypeBinder.BindB[Nat]()),
					pairUniverse, p, l)))
		}))
	decodeEncode := a.Have(
		"decoding an encoded pair returns that pair",
		"∀q:prod(num, num). e(p(q)) = q",
		Derive(func(b *Argument) {
			q := b.FixAs[Prod[Nat, Nat]]("q")
			b.Do(BySets(
				decoding,
				maps[0],
				At(
					functions.InverseOnLeft.Inst(TypeBinder.BindA[Prod[Nat, Nat]](), TypeBinder.BindB[Nat]()),
					pairUniverse, p, q)))
		}))
	fibres := a.Have(
		"the fiber at each index is the singleton containing its decoded pair",
		"∀l:num. {q:prod(num, num) | p((fst(q), snd(q))) = l} = {e(l)}",
		Derive(func(b *Argument) {
			l := b.FixAs[Nat]("l")
			b.Do(Simp(Fwd(pairs.PairEta)), BySets(encodeDecode.At(l), decodeEncode))
		}))
	finiteFibres := a.Have(
		"the fibers are finite",
		"∀l:num. finite({q:prod(num, num) | p((fst(q), snd(q))) = l})",
		Derive(func(b *Argument) {
			b.FixAs[Nat]("l")
			b.Do(Simp(Fwd(fibres)), By(finite_set.FiniteSing.Inst[Prod[Nat, Nat]]()))
		}))
	fibreVolume := a.Have(
		"summing the fiber takes the volume of its sole cube",
		"∀l:num. "+
			"    (Σ_{q∈{q:prod(num, num) | p((fst(q), snd(q))) = l}} u(fst(q), snd(q))) = "+
			"    u(fst(e(l)), snd(e(l)))",
		Derive(func(b *Argument) {
			b.FixAs[Nat]("l")
			b.Do(Simp(Fwd(fibres)), Simp(
				Fwd(real_sum.Clauses),
				Fwd(finite_set.FiniteRules),
				Fwd(set_basic.NotInEmpty)),
				Basic(), ByArith())
		}))
	regrouped := a.Have(
		"regroup the volume series over the fibers of the index map",
		"real_sums(λl:num. Σ_{q∈{q:prod(num, num) | p((fst(q), snd(q))) = l}} u(fst(q), snd(q)), v)",
		By(
			nonnegative,
			rowSums,
			totalSeries,
			finiteFibres,
			At(extended_nonneg_real.NonnegativeSummableRegroup,
				u, a.TermAs[Op[Nat]]("λj:num. λk:num. p((j, k))"), a.TermAs[Fun[Nat, Real]]("totals"), v)))
	a.Take(a.TermAs[Fun2[Nat, Nat, Real]]("λl:num. centres(fst(e(l)), snd(e(l)))"))
	a.Take(a.TermAs[Fun[Nat, Real]]("λl:num. radii(fst(e(l)), snd(e(l)))"))
	a.Take(v)
	a.Do(SplitConjAll(
		Case(
			"every decoded centre is a vector",
			Derive(func(b *Argument) {
				b.FixAs[Nat]("j")
				b.Do(By(rows.At(b.TermAs[Nat]("fst(e(j))"))))
			})),
		Case(
			"every decoded radius is nonnegative",
			Derive(func(b *Argument) {
				b.FixAs[Nat]("j")
				b.Do(ByArith(rows.At(b.TermAs[Nat]("fst(e(j))"))))
			})),
		Case(
			"encode a cube from a row that covers the point",
			Derive(func(b *Argument) {
				b.FixAs[Fun[Nat, Real]]("x")
				inUnion := b.Assume()
				_, inSet := b.Obtain(
					"choose a member of C containing the point",
					"∃S:set(num → real). S ∈ C ∧ x ∈ S",
					BySets(inUnion))
				j, enumeratedSet := b.Obtain(
					"choose the row where that member occurs",
					"∃j:num. f(j) = S",
					BySets(inSet, enumerated))
				inRow := b.Have(
					"the padded row still contains the point",
					"x ∈ F(j)",
					BySets(inSet, enumeratedSet, padded))
				_, cube := b.Obtain(
					"choose a cube in that row containing the point",
					"∃k:num. ∀i:num. i < n ⇒ |x(i) - centres(j, k, i)| < radii(j, k)",
					By(inRow, rows.At(j)))
				b.Take(b.TermAs[Nat]("p((j, k))"))
				b.Do(Simp(Fwd(decodeEncode), Fwd(pairs.Fst), Fwd(pairs.Snd)), By(cube))
			})),
		Case(
			"the flattened volumes sum to the combined total",
			Derive(func(b *Argument) {
				b.Do(regrouped.Simp(Fwd(fibreVolume), Fwd(volume)))
				b.Do(By(regrouped))
			})),
		Case(
			"the combined total meets the given bound",
			By(belowBudget)),
	))
}

// NullUnion — the union of two null sets is null: S ∪ T is the union of
// the family {S, T}, which is finite, so countable.
var NullUnion = nullUnionThm{family.Add(registry.ProofEntry{
	Name: "NullUnion",
	Key:  "prop_70e590ba17aa6740",
	Build: family.Theorem(Statement{
		Binders: "∀n:num. ∀S T:set(num → real).",
		Hypotheses: []string{
			"vec_null_set⟨n⟩(S)",
			"vec_null_set⟨n⟩(T)",
		},
		Conclusion: "vec_null_set⟨n⟩(S ∪ T)",
	}, func(a *Argument, n *Expr[Nat], S, T *Expr[Set[Fun[Nat, Real]]], nullS, nullT Fact) {
		eachNull := a.Have(
			"each of S and T is null",
			"∀Y:set(num → real). Y ∈ {S, T} ⇒ vec_null_set⟨n⟩(Y)",
			Derive(func(b *Argument) {
				b.FixAs[Set[Fun[Nat, Real]]]("Y")
				member := b.Assume()
				either := b.Have(
					"a member of {S, T} is S or T",
					"Y = S ∨ Y = T",
					BySets(member))
				b.Show(
					"both are null",
					By(Normalized, nullS, nullT, either))
			}))
		pair := a.TermAs[Set[Set[Fun[Nat, Real]]]]("{S, T}")
		a.Show(
			"S ∪ T is the union of {S, T}, a finite and hence countable family of null sets",
			Simp(Rev(set_algebra.UnionsPair)),
			By(
				eachNull,
				finite_set.FiniteSing.At(T),
				finite_set.FiniteInsert.At(S, a.TermAs[Set[Set[Fun[Nat, Real]]]]("{T}")),
				cardinal.FiniteCountable.At(pair),
				NullCountableUnion.At(n, pair)))
	}),
})}

// NullCoordinateSubspace — a lower-dimensional coordinate subspace is null.
var NullCoordinateSubspace = nullCoordinateSubspaceThm{family.Add(registry.ProofEntry{
	Name: "NullCoordinateSubspace",
	Key:  "prop_5a10193f830bd35c",
	Build: family.Theorem(Statement{
		Binders:    "∀a b:num.",
		Hypotheses: []string{"a < b"},
		Conclusion: "vec_null_set⟨b⟩({x:num → real | vec⟨a⟩(x)})",
	}, func(d *Argument, a, b *Expr[Nat], lower Fact) {
		K, pieces := d.LetAs[Fun[Nat, Set[Fun[Nat, Real]]]]("K",
			"λj:num. {x:num → real | vec⟨a⟩(x) ∧ ‖x‖_a ≤ &(j + 1)}")
		D, family := d.LetAs[Set[Set[Fun[Nat, Real]]]]("D", "image(K, 𝕌⟨A:num⟩)")
		normBound := d.Have(
			"the ambient norm of an a-vector is bounded by b times its source norm",
			"∀u:(num → real). vec⟨a⟩(u) ⇒ ‖u‖_b ≤ &b * ‖u‖_a",
			Derive(func(e *Argument) {
				u := e.FixAs[Fun[Nat, Real]]("u")
				inSource := e.Assume()
				dominated := e.Have(
					"each ambient coordinate is bounded by the source norm",
					"∀i:num. i < b ⇒ |u(i)| ≤ ‖u‖_a",
					Derive(func(f *Argument) {
						i := f.FixAs[Nat]("i")
						f.Assume()
						f.Cases(f.TermAs[Bool]("i < a"))
						f.When(
							"a source coordinate is bounded by the source norm",
							func(g *Argument, below Fact) {
								g.Do(By(below, At(euclidean.ComponentLeNorm, a, i, u)))
							})
						f.Otherwise(
							"a trailing coordinate is zero",
							func(g *Argument, trailing Fact) {
								g.Do(ByArith(
									trailing,
									inSource,
									At(vec_space.VecDef.Inst[Real](), g.TermAs[Real]("&0"), a, u),
									At(euclidean.NormNonneg, a, u)))
							})
					}))
				e.Do(By(dominated, At(euclidean.CoordinateNormBound, b, u, e.TermAs[Real]("‖u‖_a"))))
			}))
		pieceNull := d.Have(
			"each bounded piece has null image under the coordinate inclusion",
			"∀j:num. vec_null_set⟨b⟩(K(j))",
			Derive(func(e *Argument) {
				e.FixAs[Nat]("j")
				identity := e.TermAs[Fun[Fun[Nat, Real], Fun[Nat, Real]]]("λx:(num → real). x")
				piece := e.TermAs[Set[Fun[Nat, Real]]]("K(j)")
				bounded := e.Have(
					"each piece lies in the bounded source carrier and the ambient carrier",
					"∀x:(num → real). x ∈ K(j) ⇒ vec⟨a⟩(x) ∧ vec⟨b⟩(x) ∧ ‖x‖_a ≤ &(j + 1)",
					Derive(func(f *Argument) {
						x := f.FixAs[Fun[Nat, Real]]("x")
						member := f.Assume()
						source := f.Have(
							"x lies in the bounded source carrier",
							"vec⟨a⟩(x) ∧ ‖x‖_a ≤ &(j + 1)",
							BySets(member, pieces))
						f.Do(ByArith(source, lower, At(vec_space.VecMono.Inst[Real](), f.TermAs[Real]("&0"), a, b, x)))
					}))
				estimate := e.Have(
					"the coordinate inclusion has a first-power bound on the piece",
					"∀x y:(num → real). x ∈ K(j) ∧ y ∈ K(j) ⇒ ‖x - y‖_b ≤ &b * ‖x - y‖_a ^ 1",
					Derive(func(f *Argument) {
						x := f.FixAs[Fun[Nat, Real]]("x")
						y := f.FixAs[Fun[Nat, Real]]("y")
						members := f.Assume()
						vectors := f.Have(
							"both points are source vectors",
							"vec⟨a⟩(x) ∧ vec⟨a⟩(y)",
							BySets(members, pieces))
						difference := f.Have(
							"their difference is a source vector",
							"vec⟨a⟩(x - y)",
							By(vectors, At(vec_space.VecSub.Read(real_ring.CommRing), a, x, y)))
						f.Do(Simp(Fwd(real_pow.PowOne)), By(difference, normBound.At(f.TermAs[Fun[Nat, Real]]("x - y"))))
					}))
				parameters := e.Have(
					"the source dimension is smaller, the norm bound positive and the constant nonnegative",
					"a < b * 1 ∧ &0 < &(j + 1) ∧ &0 ≤ &b",
					ByArith(lower))
				imageNull := e.Have(
					"the power bound makes the image null in dimension b",
					"vec_null_set⟨b⟩(image(λx:(num → real). x, K(j)))",
					By(
						parameters,
						bounded,
						estimate,
						At(BoundedPowerImageNull, a, b, e.TermAs[Nat]("1"),
							piece, identity, e.TermAs[Real]("&(j + 1)"), e.TermAs[Real]("&b"))))
				same := e.Have(
					"the coordinate inclusion fixes the piece",
					"image(λx:(num → real). x, K(j)) = K(j)",
					BySets())
				e.Do(imageNull.Simp(Fwd(same)), By(imageNull))
			}))
		naturals := d.TermAs[Set[Nat]]("𝕌")
		countable := d.Have(
			"the bounded pieces form a countable family",
			"countable(D)",
			Simp(Fwd(family)),
			By(cardinal.NumCountable, cardinal.CountableImage.At(K, naturals)))
		allNull := d.Have(
			"every member of the family is null",
			"∀T:set(num → real). T ∈ D ⇒ vec_null_set⟨b⟩(T)",
			Derive(func(e *Argument) {
				e.FixAs[Set[Fun[Nat, Real]]]("T")
				member := e.Assume()
				j, chosen := e.Obtain(
					"choose the index of the piece",
					"∃j:num. T = K(j)",
					BySets(member, family))
				e.Do(Simp(Fwd(chosen)), By(pieceNull.At(j)))
			}))
		cover := d.Have(
			"the bounded pieces cover the coordinate subspace",
			"{x:num → real | vec⟨a⟩(x)} ⊆ ⋃D",
			Simp(Fwd(set_basic.SubsetDef)),
			Derive(func(e *Argument) {
				e.FixAs[Fun[Nat, Real]]("x")
				member := e.Assume()
				j, radius := e.Obtain(
					"choose a natural upper bound for the norm",
					"∃j:num. ‖x‖_a ≤ &j",
					By(real_archimedean.ExistsNumAbove.At(e.TermAs[Real]("‖x‖_a"))))
				within := e.Have(
					"the norm is below the radius of the chosen piece",
					"‖x‖_a ≤ &(j + 1)",
					ByArith(radius, At(real_construction.OfNumAdd, j, e.TermAs[Nat]("1"))))
				inPiece := e.Have(
					"x lies in the chosen piece",
					"x ∈ K(j)",
					Simp(Fwd(pieces)),
					BySets(member, within))
				listed := e.Have(
					"the chosen piece belongs to D",
					"K(j) ∈ D",
					Simp(Fwd(family)),
					BySets(At(set_image.FunInImage, K, naturals, j)))
				e.Do(Simp(Fwd(set_basic.InUnions)))
				e.Take(e.TermAs[Set[Fun[Nat, Real]]]("K(j)"))
				e.Do(By(listed, inPiece))
			}))
		nullUnion := d.Have(
			"the countable union of the pieces is null",
			"vec_null_set⟨b⟩(⋃D)",
			By(countable, allNull, At(NullCountableUnion, b, D)))
		d.Do(By(
			cover,
			nullUnion,
			At(NullSubset, b, d.TermAs[Set[Fun[Nat, Real]]]("{x:num → real | vec⟨a⟩(x)}"),
				d.TermAs[Set[Fun[Nat, Real]]]("⋃D"))))
	}),
})}

// OpenNonemptyNotNull — a nonempty open set has positive cube content.
var OpenNonemptyNotNull = openNonemptyNotNullThm{family.Add(registry.ProofEntry{
	Name: "OpenNonemptyNotNull",
	Key:  "prop_63c1a606baf3deec",
	Deps: []registry.EntryLike{
		euclidean_topology.OpenIff,
		euclidean_topology.BoxCompact,
		real_series.SumsPartialLessEq,
	},
	Build: family.Card(Statement{
		Binders: "∀n:num. ∀U:set(num → real).",
		Hypotheses: []string{
			"0 < n",
			"U ∈ euclidean_topology(n)",
			"U ≠ ∅",
		},
		Conclusion: "¬vec_null_set⟨n⟩(U)",
	},
		"Put a positive-side closed cube inside U using euclidean_topology.OpenIff. A countable "+
			"open cube cover has a finite subcover of that cube (euclidean_topology.BoxCompact); a "+
			"grid through all face coordinates proves that its volume is at most the sum of the "+
			"covering volumes, which is at most the series sum (real_series.SumsPartialLessEq). This "+
			"contradicts a budget smaller than the inner cube's volume and uses no product measure."),
})}
