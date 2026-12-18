package cone_eigenvector

// One translation at one threshold: the cone recurrence whose solutions
// are the partial sums Σ_{j≤n} p∘τʲ / bʲ, the comparisons their
// normalizations give in the limit, and the two consequences the
// eigenvector argument reads — every translation is comparable with every
// positive threshold, and a threshold the orbit's values reach infinitely
// often is a lower comparison.

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/nat_num/peano"
	"github.com/euc-ai/xugo/library/proofs/real/real_pow"
	"github.com/euc-ai/xugo/library/proofs/real/real_sequences"
	"github.com/euc-ai/xugo/library/proofs/real/real_sgn_abs"
	"github.com/euc-ai/xugo/library/proofs/real/tower/real_construction"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/topology/compact"
	"github.com/euc-ai/xugo/library/proofs/topology/real_valued"
	"github.com/euc-ai/xugo/library/registry"
)

// ConeRecurrence — for a translation τ that keeps a cone C and a positive
// threshold b, the recurrence S(0) = p, S(n+1) = p + S(n)∘τ / b has a
// solution whose terms and successive increments all lie in C: the
// recurrence is solved by primitive recursion, and since each increment is
// the previous one composed with τ and divided by b, induction keeps both
// in the cone.
var ConeRecurrence = coneRecurrenceThm{family.Add(registry.ProofEntry{
	Name: "ConeRecurrence",
	Key:  "prop_8041aef81196c827",
	Build: family.Theorem(Statement{
		Binders: "∀C:set(A → real). ∀p:(A → real). ∀τ:(A → A). ∀b:real.",
		Hypotheses: []string{
			"p ∈ C",
			"(λy:A. &0) ∈ C",
			"∀f:(A → real). f ∈ C ⇒ (λy:A. f(τ(y))) ∈ C",
			"∀f g:(A → real). ∀t:real. f ∈ C ∧ g ∈ C ∧ &0 ≤ t ⇒ (λy:A. t * f(y) + g(y)) ∈ C",
			"&0 < b",
		},
		Conclusion: "∃S:(num → A → real). " +
			"    S(0) = p ∧ " +
			"    (∀n:num. ∀y:A. S(suc(n), y) = p(y) + S(n, τ(y)) / b) ∧ " +
			"    (∀n:num. S(n) ∈ C ∧ (λy:A. S(suc(n), y) - S(n, y)) ∈ C)",
	}, func(
		a *Argument,
		C *Expr[Set[Fun[A, Real]]],
		p *Arrow[A, Real],
		τ *Arrow[A, A],
		b *Expr[Real],
		pInC, zeroInC, translated, combined, positive Fact,
	) {
		S, recursion := a.Obtain(
			"the recurrence is solved by primitive recursion",
			"∃S:(num → A → real). S(0) = p ∧ (∀n:num. S(suc(n)) = (λy:A. p(y) + S(n, τ(y)) / b))",
			Named("S"),
			By(peano.Recursion.At(
				a.TermAs[Fun2[Fun[A, Real], Nat, Fun[A, Real]]]("λf:(A → real). λn:num. λy:A. p(y) + f(τ(y)) / b"),
				p)))
		parts := a.Conjuncts(
			recursion,
			"S starts at p",
			"each term is p plus the previous one translated")
		start, step := parts[0], parts[1]
		recurrence := a.Have(
			"read at each point",
			"∀n:num. ∀y:A. S(suc(n), y) = p(y) + S(n, τ(y)) / b",
			By(step))
		addTranslate := a.Have(
			"the cone holds g + f∘τ / b for f and g in it",
			"∀f g:(A → real). f ∈ C ∧ g ∈ C ⇒ (λy:A. g(y) + f(τ(y)) / b) ∈ C",
			Derive(func(c *Argument) {
				f := c.FixAs[Fun[A, Real]]("f")
				g := c.FixAs[Fun[A, Real]]("g")
				both := c.Assume()
				asCombination := c.Have(
					"it is the combination (1/b)·(f∘τ) + g",
					"(λy:A. g(y) + f(τ(y)) / b) = (λy:A. (&1 / b) * f(τ(y)) + g(y))",
					Derive(func(d *Argument) {
						d.Do(Funext())
						d.FixAs[A]("y")
						d.Show(
							"divide by b",
							ByArith(positive))
					}))
				weight := c.Have(
					"with a nonnegative weight",
					"&0 ≤ &1 / b",
					ByArith(positive))
				c.Show(
					"the cone holds nonnegative combinations of its translates",
					By(
						combined.At(c.TermAs[Fun[A, Real]]("λy:A. f(τ(y))"), g, c.TermAs[Real]("&1 / b")),
						translated.At(f),
						asCombination,
						weight,
						both))
			}))
		zero := a.TermAs[Fun[A, Real]]("λy:A. &0")
		a.Take(S)
		a.Show(
			"S satisfies the recurrence and stays in the cone with its increments",
			SplitConj(
				Case(
					"S starts at p and satisfies the recurrence",
					By(start, recurrence)),
				Case(
					"by induction each term and each increment lies in the cone",
					ByInduction(peano.Induction,
						Case(
							"the first increment is p∘τ / b",
							Derive(func(c *Argument) {
								firstIncrement := c.Have(
									"S(1) - S(0) is 0 + S(0)∘τ / b",
									"(λy:A. S(suc(0), y) - S(0, y)) = (λy:A. &0 + S(0, τ(y)) / b)",
									Derive(func(d *Argument) {
										d.Do(Funext())
										y := d.FixAs[A]("y")
										d.Show(
											"the recurrence at 0",
											ByArith(recurrence.At(d.TermAs[Nat]("0"), y), start, positive))
									}))
								c.Show(
									"S(0) = p and the increment are in the cone",
									By(addTranslate.At(c.TermAs[Fun[A, Real]]("S(0)"), zero), start, pInC, zeroInC, firstIncrement))
							}),
						),
						Case(
							"each increment is the previous one translated and divided by b",
							Derive(func(c *Argument) {
								n := c.FixAs[Nat]("n")
								inCone := c.Assume()
								nextIncrement := c.Have(
									"S(n+2) - S(n+1) is 0 + (S(n+1) - S(n))∘τ / b",
									"(λy:A. S(suc(suc(n)), y) - S(suc(n), y)) = (λy:A. &0 + (S(suc(n), τ(y)) - S(n, τ(y))) / b)",
									Derive(func(d *Argument) {
										d.Do(Funext())
										y := d.FixAs[A]("y")
										d.Show(
											"subtract the recurrence at n from the one at n + 1",
											ByArith(recurrence.At(d.TermAs[Nat]("suc(n)"), y), recurrence.At(n, y), positive))
									}))
								c.Show(
									"S(n+1) and the next increment are in the cone",
									By(
										addTranslate.At(c.TermAs[Fun[A, Real]]("S(n)"), p),
										addTranslate.At(c.TermAs[Fun[A, Real]]("λy:A. S(suc(n), y) - S(n, y)"), zero),
										step.At(n),
										nextIncrement,
										pInC,
										zeroInC,
										inCone))
							}),
						),
					)),
			))
	}),
})}

// vanishingError — a bound v ≤ w + ε·e that holds for every positive ε,
// with e ≥ 0, holds with no error: were v > w, the error (v - w)/(e + 1)
// would be too small.
func vanishingError(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀v w e:real.",
		Hypotheses: []string{
			"&0 ≤ e",
			"∀ε:real. &0 < ε ⇒ v ≤ w + ε * e",
		},
		Conclusion: "v ≤ w",
	}, func(a *Argument, v, w, e *Expr[Real], eNonnegative, withinEvery Fact) {
		exceeds := a.SupposeNot()
		positive := a.Have(
			"then (v - w)/(e + 1) is a positive error",
			"&0 < (v - w) / (e + &1)",
			ByArith(exceeds, eNonnegative))
		within := a.Have(
			"within which the bound holds",
			"v ≤ w + (v - w) / (e + &1) * e",
			By(withinEvery.At(a.TermAs[Real]("(v - w) / (e + &1)")), positive))
		a.Show(
			"but that error is smaller than v - w",
			ByArith(exceeds, within, eNonnegative))
	})
}

// comparisonWithoutError — on a compact set K of the product of real
// lines, a coordinate comparison b·q(l(y)) ≤ c·q(r(y)) satisfied within
// every positive multiple of an error e ≥ 0 by some point of K is
// satisfied exactly by one: the approximate solution sets are closed,
// nested and meet K, so they share a point of K.
func comparisonWithoutError(
	ctx *Script,
	vanishing *GoalStackNode,
) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀z e:(A → real). ∀l r:(A → A). ∀b c:real. ∀K:set(A → real).",
		Hypotheses: []string{
			"compact_in(«productSpace»(z), K)",
			"∀y:A. &0 ≤ e(y)",
			"∀ε:real. &0 < ε ⇒ ∃q:(A → real). q ∈ K ∧ (∀y:A. b * q(l(y)) ≤ c * q(r(y)) + ε * e(y))",
		},
		Conclusion: "∃q:(A → real). q ∈ K ∧ (∀y:A. b * q(l(y)) ≤ c * q(r(y)))",
	}, func(
		a *Argument,
		z, e *Arrow[A, Real],
		l, r *Arrow[A, A],
		b, c *Expr[Real],
		K *Expr[Set[Fun[A, Real]]],
		compactK, errorNonnegative, approximate Fact,
	) {
		q, inEvery := a.Obtain(
			"the approximate solution sets form a chain of closed sets meeting K, so they share a point of K",
			"∃q:(A → real). "+
				"    q ∈ K ∧ "+
				"    (∀ε:real. "+
				"        ε ∈ {ε:real | &0 < ε} ⇒ q ∈ {q:(A → real) | ∀y:A. b * q(l(y)) ≤ c * q(r(y)) + ε * e(y)})",
			Named("q"),
			Derive(func(d *Argument) {
				onePositive := d.Have(
					"1 is positive",
					"&0 < &1",
					ByArith())
				nonempty := d.Have(
					"so there is a positive error",
					"{ε:real | &0 < ε} ≠ ∅",
					BySets(onePositive))
				closedMeetingK := d.Have(
					"each approximate solution set is closed and meets K",
					Statement{
						Binders: "∀ε:real.",
						Hypotheses: []string{
							"ε ∈ {ε:real | &0 < ε}",
						},
						Conclusion: "closed_in(«productSpace»(z), " +
							"    {q:A → real | ∀y:A. b * q(l(y)) ≤ c * q(r(y)) + ε * e(y)}) ∧ " +
							"K ∩ {q:A → real | ∀y:A. b * q(l(y)) ≤ c * q(r(y)) + ε * e(y)} ≠ ∅",
					},
					Derive(func(g *Argument) {
						δ := g.FixAs[Real]("δ")
						positive := g.Assume()
						g.Show(
							"it is cut out by coordinate inequalities, and K holds an approximate solution",
							SplitConj(
								Case(
									"the inequalities over every index cut out a closed set",
									Derive(func(h *Argument) {
										everyIndex := h.Have(
											"the inequalities over 𝕌 are the inequalities at every index",
											"{q:(A → real) | ∀y:A. y ∈ 𝕌⟨A:A⟩ ⇒ b * q(l(y)) ≤ c * q(r(y)) + δ * e(y)} = "+
												"{q:(A → real) | ∀y:A. b * q(l(y)) ≤ c * q(r(y)) + δ * e(y)}",
											BySets())
										h.Show(
											"so the set is closed",
											By(
												everyIndex,
												At(
													real_valued.ClosedAffineHalfspaces,
													z,
													h.TermAs[Fun[A, Real]]("λy:A. δ * e(y)"),
													l,
													r,
													h.TermAs[Set[A]]("𝕌"),
													b,
													c)))
									})),
								Case(
									"K holds an approximate solution with error δ",
									BySets(approximate.At(δ), positive)),
							))
					}))
				widening := d.Have(
					"a larger error admits more functions",
					Statement{
						Binders: "∀ε η:real.",
						Hypotheses: []string{
							"ε ≤ η",
						},
						Conclusion: "{q:A → real | ∀y:A. b * q(l(y)) ≤ c * q(r(y)) + ε * e(y)} ⊆ " +
							"{q:A → real | ∀y:A. b * q(l(y)) ≤ c * q(r(y)) + η * e(y)}",
					},
					Derive(func(g *Argument) {
						g.FixAs[Real]("δ")
						g.FixAs[Real]("η")
						smaller := g.Assume()
						g.Do(Simp(Fwd(set_basic.SubsetDef)))
						g.FixAs[Fun[A, Real]]("f")
						within := g.Assume()
						larger := g.Have(
							"f satisfies the inequalities with error η",
							"∀y:A. b * f(l(y)) ≤ c * f(r(y)) + η * e(y)",
							Derive(func(h *Argument) {
								y := h.FixAs[A]("x")
								withinAtY := h.Have(
									"with error δ at x",
									"b * f(l(x)) ≤ c * f(r(x)) + δ * e(x)",
									BySets(within))
								h.Show(
									"and δ·e(x) ≤ η·e(x)",
									ByArith(errorNonnegative.At(y), smaller, withinAtY))
							}))
						g.Show(
							"so f lies in the larger set",
							BySets(larger))
					}))
				chain := d.Have(
					"so the approximate solution sets form a chain",
					Statement{
						Binders: "∀ε η:real.",
						Hypotheses: []string{
							"ε ∈ {ε:real | &0 < ε}",
							"η ∈ {ε:real | &0 < ε}",
						},
						Conclusion: "{q:A → real | ∀y:A. b * q(l(y)) ≤ c * q(r(y)) + ε * e(y)} ⊆ " +
							"{q:A → real | ∀y:A. b * q(l(y)) ≤ c * q(r(y)) + η * e(y)} ∨ " +
							"{q:A → real | ∀y:A. b * q(l(y)) ≤ c * q(r(y)) + η * e(y)} ⊆ " +
							"{q:A → real | ∀y:A. b * q(l(y)) ≤ c * q(r(y)) + ε * e(y)}",
					},
					Derive(func(g *Argument) {
						δ := g.FixAs[Real]("δ")
						η := g.FixAs[Real]("η")
						_ = g.Assume()
						g.Show(
							"any two errors are comparable",
							By(widening.At(δ, η), widening.At(η, δ), real_construction.LessEqTotal.At(δ, η)))
					}))
				d.Show(
					"a chain of closed sets meeting a compact set has a common point there",
					By(
						nonempty,
						chain,
						closedMeetingK,
						compactK,
						At(
							compact.CompactMeetsChain,
							d.TermAs[Set[Set[Fun[A, Real]]]]("«productSpace»(z)"),
							K,
							d.TermAs[Set[Real]]("{ε:real | &0 < ε}"),
							d.TermAs[Fun[Real, Set[Fun[A, Real]]]](
								"λε:real. {q:(A → real) | ∀y:A. b * q(l(y)) ≤ c * q(r(y)) + ε * e(y)}"))))
			}))
		parts := a.Conjuncts(
			inEvery,
			"q is in K",
			"q satisfies every approximate comparison")
		a.Take(q)
		a.Show(
			"q satisfies the exact comparison",
			SplitConj(
				Case(
					"q is in K",
					By(parts[0])),
				Case(
					"at each index the errors vanish",
					Derive(func(d *Argument) {
						x := d.FixAs[A]("x")
						everyError := d.Have(
							"at x the comparison holds within every positive error",
							"∀ε:real. &0 < ε ⇒ b * q(l(x)) ≤ c * q(r(x)) + ε * e(x)",
							Derive(func(g *Argument) {
								δ := g.FixAs[Real]("δ")
								positive := g.Assume()
								g.Show(
									"read the solution set of error δ at x",
									BySets(parts[1].At(δ), positive))
							}))
						d.Show(
							"so it holds exactly",
							By(
								errorNonnegative.At(x),
								everyError,
								At(
									vanishing,
									d.TermAs[Real]("b * q(l(x))"),
									d.TermAs[Real]("c * q(r(x))"),
									e.Apply(x))))
					})),
			))
	})
}

// eventuallySmallIncrements — an increasing sequence bounded above has
// eventually small increments: it converges to its supremum, so two late
// terms are within ε of each other.
func eventuallySmallIncrements(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀m:(num → real). ∀B ε:real.",
		Hypotheses: []string{
			"∀n:num. m(n) ≤ m(suc(n))",
			"∀n:num. m(n) ≤ B",
			"&0 < ε",
		},
		Conclusion: "∃N:num. ∀n:num. N ≤ n ⇒ m(suc(n)) - m(n) < ε",
	}, func(a *Argument, m *Arrow[Nat, Real], B *Expr[Real], increasing, bounded Fact) {
		supremum := a.TermAs[Real]("sup(image(m, 𝕌⟨A:num⟩))")
		increasingByOne := a.Have(
			"m increases from n to n + 1",
			"∀n:num. m(n) ≤ m(n + 1)",
			Simp(Rev(nat_arith.Add1)),
			By(increasing))
		limit := a.Have(
			"so m converges to its supremum",
			"m ⟶ sup(image(m, 𝕌⟨A:num⟩))",
			By(bounded, increasingByOne, real_sequences.IncreasingBoundedConvergesToSup.At(m, B)))
		a.FixAs[Real]("ε")
		positive := a.Assume()
		half := a.Have(
			"ε/2 is positive",
			"&0 < ε / &2",
			ByArith(positive))
		N, close := a.Obtain(
			"eventually m is within ε/2 of its supremum",
			"∃N:num. ∀n:num. N ≤ n ⇒ |m(n) - sup(image(m, 𝕌⟨A:num⟩))| < ε / &2",
			Named("N"),
			By(limit, half, real_sequences.RealConvergesToDef.At(m, supremum)))
		a.Take(N)
		n := a.FixAs[Nat]("n")
		late := a.Assume()
		lateNext := a.Have(
			"so is n + 1",
			"N ≤ suc(n)",
			ByArith(late))
		both := a.Have(
			"m(n) and m(n + 1) are both within ε/2 of the supremum",
			"|m(n) - sup(image(m, 𝕌⟨A:num⟩))| < ε / &2 ∧ |m(suc(n)) - sup(image(m, 𝕌⟨A:num⟩))| < ε / &2",
			By(close.At(n), close.At(a.TermAs[Nat]("suc(n)")), late, lateNext))
		a.Show(
			"so they are within ε of each other",
			ByArith(
				both,
				real_sgn_abs.AbsBetween.At(supremum, m.Apply(n), a.TermAs[Real]("ε / &2")),
				real_sgn_abs.AbsBetween.At(supremum, a.TermAs[Real]("m(suc(n))"), a.TermAs[Real]("ε / &2"))))
	})
}

// PartialSumComparisons — normalizing the cone recurrence's partial sums S(n)
// to the value 1 at u gives a comparison of τ with the threshold b in the
// unit slice: when the masses S(n, u) stay bounded, their increments
// become small and the normalized sums satisfy q∘τ ≤ b·q up to an error
// that compactness removes; when the masses grow without bound, they
// swamp the input p and the normalized sums satisfy b·q ≤ q∘τ up to an
// error that compactness removes.
var PartialSumComparisons = partialSumComparisonsThm{family.Add(registry.ProofEntry{
	Name: "PartialSumComparisons",
	Key:  "prop_7df182679594bd1b",
	Build: family.Sections(Statement{
		Binders: "∀z k p:(A → real). ∀u:A. ∀C:set(A → real). ∀τ:(A → A). ∀b:real. ∀S:(num → A → real).",
		Hypotheses: []string{
			"closed_in(«productSpace»(z), C)",
			"(λy:A. &0) ∈ C",
			"p ∈ C",
			"p(u) = &1",
			"∀f g:(A → real). ∀t:real. f ∈ C ∧ g ∈ C ∧ &0 ≤ t ⇒ (λy:A. t * f(y) + g(y)) ∈ C",
			"∀f:(A → real). ∀y:A. f ∈ C ⇒ &0 ≤ f(y) ∧ f(y) ≤ k(y) * f(u)",
			"&0 < b",
			"S(0) = p",
			"∀n:num. ∀y:A. S(suc(n), y) = p(y) + S(n, τ(y)) / b",
			"∀n:num. S(n) ∈ C ∧ (λy:A. S(suc(n), y) - S(n, y)) ∈ C",
		},
		Conclusion: "((∃B:real. ∀n:num. S(n, u) ≤ B) ⇒ " +
			"    ∃q:(A → real). q ∈ C ∧ q(u) = &1 ∧ (∀y:A. q(τ(y)) ≤ b * q(y))) ∧ " +
			"((∀B:real. ∃n:num. B < S(n, u)) ⇒ ∃q:(A → real). q ∈ C ∧ q(u) = &1 ∧ (∀y:A. b * q(y) ≤ q(τ(y))))",
		Abbrev: Abbrev{
			{Name: "productSpace", Text: "λd:(A → real). indexed_product_topology(𝕌, d, λa:A. real_topology)"},
			{Name: "unitSlice", Text: "λD:set(A → real). λv:A. {q:(A → real) | q ∈ D ∧ q(v) = &1}"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		vanishing := vanishingError(ctx)
		withoutError := comparisonWithoutError(ctx, vanishing)
		smallIncrements := eventuallySmallIncrements(ctx)
		return ctx.Theorem(headline, func(
			a *Argument,
			z, k, p *Arrow[A, Real],
			u *Expr[A],
			C *Expr[Set[Fun[A, Real]]],
			τ *Arrow[A, A],
			b *Expr[Real],
			S *Arrow[Nat, Fun[A, Real]],
			closedC, zeroInC, pInC, pUnit, combined, bounded, positive, start, recurrence, inCone Fact,
		) {
			identity := a.TermAs[Fun[A, A]]("λy:A. y")
			one := a.TermAs[Real]("&1")
			slice := a.TermAs[Set[Fun[A, Real]]]("«unitSlice»(C, u)")
			sliceCompact := a.Have(
				"the unit slice is compact",
				"compact_in(«productSpace»(z), «unitSlice»(C, u))",
				By(closedC, bounded, UnitSliceCompact.At(z, k, u, C)))
			weights := a.Have(
				"p and the bounds k are nonnegative",
				"∀y:A. &0 ≤ p(y) ∧ &0 ≤ k(y)",
				Derive(func(c *Argument) {
					x := c.FixAs[A]("x")
					atX := c.Have(
						"the coordinate bound of p at x",
						"&0 ≤ p(x) ∧ p(x) ≤ k(x) * p(u)",
						By(bounded.At(p, x), pInC))
					c.Show(
						"with p(u) = 1",
						ByArith(pUnit, atX))
				}))
			increments := a.Have(
				"each coordinate increment is nonnegative and at most k times the mass increment",
				"∀n:num. ∀y:A. "+
					"    &0 ≤ (S(suc(n), y) - S(n, y)) ∧ (S(suc(n), y) - S(n, y)) ≤ k(y) * (S(suc(n), u) - S(n, u))",
				Derive(func(c *Argument) {
					n := c.FixAs[Nat]("n")
					x := c.FixAs[A]("x")
					c.Show(
						"the coordinate bound of the increment, which lies in the cone",
						By(bounded.At(c.TermAs[Fun[A, Real]]("λy:A. S(suc(n), y) - S(n, y)"), x), inCone.At(n)))
				}))
			increasing := a.Have(
				"so the masses increase",
				"∀n:num. S(n, u) ≤ S(suc(n), u)",
				Derive(func(c *Argument) {
					n := c.FixAs[Nat]("n")
					c.Show(
						"the increment at u is nonnegative",
						ByArith(increments.At(n, u)))
				}))
			massAtLeastOne := a.Have(
				"every mass is at least the first, p(u) = 1",
				"∀n:num. &1 ≤ S(n, u)",
				ByInduction(peano.Induction,
					Case(
						"S(0, u) = p(u) = 1",
						start.Rw(),
						ByArith(pUnit)),
					Case(
						"the masses increase",
						Derive(func(c *Argument) {
							n := c.FixAs[Nat]("n")
							atLeastOne := c.Assume()
							c.Show(
								"so the next mass is at least 1",
								ByArith(atLeastOne, increasing.At(n)))
						}),
					),
				))
			normalized := a.Have(
				"each partial sum divided by its mass lies in the unit slice",
				"∀n:num. (λy:A. S(n, y) / S(n, u)) ∈ «unitSlice»(C, u)",
				Derive(func(c *Argument) {
					n := c.FixAs[Nat]("n")
					massPositive := c.Have(
						"the mass is positive",
						"&0 < S(n, u)",
						ByArith(massAtLeastOne.At(n)))
					asCombination := c.Have(
						"the normalized sum is the combination (1/S(n, u))·S(n) + 0",
						"(λy:A. S(n, y) / S(n, u)) = (λy:A. (&1 / S(n, u)) * S(n, y) + &0)",
						Derive(func(d *Argument) {
							d.Do(Funext())
							d.FixAs[A]("x")
							d.Show(
								"divide by the mass",
								ByArith(massPositive))
						}))
					weight := c.Have(
						"with a nonnegative weight",
						"&0 ≤ &1 / S(n, u)",
						ByArith(massPositive))
					inC := c.Have(
						"so it lies in the cone",
						"(λy:A. S(n, y) / S(n, u)) ∈ C",
						By(
							combined.At(
								c.TermAs[Fun[A, Real]]("S(n)"),
								c.TermAs[Fun[A, Real]]("λy:A. &0"),
								c.TermAs[Real]("&1 / S(n, u)")),
							asCombination,
							weight,
							inCone.At(n),
							zeroInC))
					unitValue := c.Have(
						"and its value at u is 1",
						"S(n, u) / S(n, u) = &1",
						ByArith(massPositive))
					c.Show(
						"so it lies in the unit slice",
						BySets(inC, unitValue))
				}))
			translated := a.Have(
				"multiplying the recurrence by b, S(n)∘τ = b·(S(n + 1) - p)",
				"∀n:num. ∀y:A. S(n, τ(y)) = b * (S(suc(n), y) - p(y))",
				Derive(func(c *Argument) {
					n := c.FixAs[Nat]("n")
					x := c.FixAs[A]("x")
					c.Show(
						"multiply by b",
						ByArith(positive, recurrence.At(n, x)))
				}))
			a.Show(
				"bounded masses give the upper comparison and unbounded masses the lower one",
				SplitConj(
					Case(
						"bounded masses: late increments are small, and compactness removes the error",
						Derive(func(c *Argument) {
							boundedMasses := c.Assume()
							B, belowB := c.Unpack(boundedMasses, "B")
							approximate := c.Have(
								"for every ε > 0 a normalized sum satisfies q∘τ ≤ b·q + ε·k",
								Statement{
									Binders: "∀ε:real.",
									Hypotheses: []string{
										"&0 < ε",
									},
									Conclusion: "∃q:(A → real). q ∈ «unitSlice»(C, u) ∧ (∀y:A. &1 * q(τ(y)) ≤ b * q(y) + ε * k(y))",
								},
								Derive(func(d *Argument) {
									d.FixAs[Real]("ε")
									positiveError := d.Assume()
									scaledError := d.Have(
										"ε/b is positive",
										"&0 < ε / b",
										ByArith(positiveError, positive))
									N, small := d.Obtain(
										"past some N the mass increments are below ε/b",
										"∃N:num. ∀n:num. N ≤ n ⇒ (S(suc(n), u) - S(n, u)) < ε / b",
										Named("N"),
										By(
											increasing,
											belowB,
											scaledError,
											Where(smallIncrements, "m", d.TermAs[Fun[Nat, Real]]("λn:num. S(n, u)")).
												Where("B", B).
												Where("ε", d.TermAs[Real]("ε / b"))))
									reflexive := d.Have(
										"the cutoff N is itself late enough",
										"N ≤ N",
										ByArith())
									smallAtN := d.Have(
										"in particular the mass increment at N",
										"(S(suc(N), u) - S(N, u)) < ε / b",
										By(small.At(N), reflexive))
									d.Take(d.TermAs[Fun[A, Real]]("λy:A. S(N, y) / S(N, u)"))
									d.Show(
										"the normalized sum at N",
										SplitConj(
											Case(
												"lies in the unit slice",
												By(normalized.At(N))),
											Case(
												"and its translate exceeds b times it by at most ε·k",
												Derive(func(g *Argument) {
													x := g.FixAs[A]("x")
													massStep := g.Have(
														"b times the mass increment at N is at most ε",
														"b * (S(suc(N), u) - S(N, u)) ≤ ε",
														ByArith(positive, smallAtN))
													coordinateStep := g.Have(
														"b times the increment at x is at most b·k(x) times the mass increment",
														"b * (S(suc(N), x) - S(N, x)) ≤ b * k(x) * (S(suc(N), u) - S(N, u))",
														ByArith(increments.At(N, x), positive))
													errorBound := g.Have(
														"so b times the increment at x is at most ε·k(x)",
														"b * (S(suc(N), x) - S(N, x)) ≤ ε * k(x)",
														ByArith(weights.At(x), massStep, coordinateStep))
													unnormalized := g.Have(
														"by the translated recurrence, S(N, τ(x)) ≤ b·S(N, x) + ε·k(x)",
														"S(N, τ(x)) ≤ b * S(N, x) + ε * k(x)",
														ByArith(weights.At(x), translated.At(N, x), positive, errorBound))
													errorNonnegative := g.Have(
														"the error ε·k(x) is nonnegative",
														"&0 ≤ ε * k(x)",
														ByArith(weights.At(x), positiveError))
													g.Show(
														"divide by the mass, which is at least 1",
														ByArith(massAtLeastOne.At(N), errorNonnegative, unnormalized))
												})),
										))
								}))
							exact := c.Have(
								"compactness removes the error",
								"∃q:(A → real). q ∈ «unitSlice»(C, u) ∧ (∀y:A. &1 * q(τ(y)) ≤ b * q(y))",
								By(weights, approximate, sliceCompact, At(withoutError, z, k, τ, identity, one, b, slice)))
							c.Show(
								"a point of the unit slice is a cone function with value 1 at u",
								BySets(c.Simplified(exact, Fwd(real_construction.MulLeftId))))
						})),
					Case(
						"unbounded masses swamp the input p, and compactness removes the error",
						Derive(func(c *Argument) {
							unboundedMasses := c.Assume()
							approximate := c.Have(
								"for every ε > 0 a normalized sum satisfies b·q ≤ q∘τ + ε·p",
								Statement{
									Binders: "∀ε:real.",
									Hypotheses: []string{
										"&0 < ε",
									},
									Conclusion: "∃q:(A → real). q ∈ «unitSlice»(C, u) ∧ (∀y:A. b * q(y) ≤ &1 * q(τ(y)) + ε * p(y))",
								},
								Derive(func(d *Argument) {
									d.FixAs[Real]("ε")
									positiveError := d.Assume()
									n, large := d.Obtain(
										"some mass exceeds b/ε",
										"∃n:num. b / ε < S(n, u)",
										Named("n"),
										By(unboundedMasses.At(d.TermAs[Real]("b / ε"))))
									d.Take(d.TermAs[Fun[A, Real]]("λy:A. S(n, y) / S(n, u)"))
									d.Show(
										"the normalized sum at n",
										SplitConj(
											Case(
												"lies in the unit slice",
												By(normalized.At(n))),
											Case(
												"and b times it is below its translate up to ε·p",
												Derive(func(g *Argument) {
													x := g.FixAs[A]("x")
													levelAbsorbed := g.Have(
														"the large mass absorbs the threshold",
														"b ≤ ε * S(n, u)",
														ByArith(positiveError, large))
													inputAbsorbed := g.Have(
														"and the input",
														"b * p(x) ≤ ε * S(n, u) * p(x)",
														ByArith(weights.At(x), levelAbsorbed))
													unnormalized := g.Have(
														"by the translated recurrence, b·S(n, x) ≤ S(n, τ(x)) + b·p(x)",
														"b * S(n, x) ≤ S(n, τ(x)) + b * p(x)",
														ByArith(translated.At(n, x), increments.At(n, x), positive))
													g.Show(
														"divide by the mass, which is at least 1",
														ByArith(massAtLeastOne.At(n), inputAbsorbed, unnormalized))
												})),
										))
								}))
							exact := c.Have(
								"compactness removes the error",
								"∃q:(A → real). q ∈ «unitSlice»(C, u) ∧ (∀y:A. b * q(y) ≤ &1 * q(τ(y)))",
								By(weights, approximate, sliceCompact, At(withoutError, z, p, identity, τ, b, one, slice)))
							c.Show(
								"a point of the unit slice is a cone function with value 1 at u",
								BySets(c.Simplified(exact, Fwd(real_construction.MulLeftId))))
						})),
				))
		})
	}),
})}

// boundedOrUnbounded — a real sequence is bounded above or exceeds every
// bound.
func boundedOrUnbounded(ctx *Script) *GoalStackNode {
	return ctx.Lemma("∀m:(num → real). (∃B:real. ∀n:num. m(n) ≤ B) ∨ (∀B:real. ∃n:num. B < m(n))", func(
		a *Argument,
		m *Arrow[Nat, Real],
	) {
		a.Cases(a.TermAs[Bool]("∃B:real. ∀n:num. m(n) ≤ B"))
		a.When(
			"m is bounded above",
			func(b *Argument, boundedAbove Fact) {
				b.Show(
					"the first alternative",
					By(boundedAbove))
			})
		a.Otherwise(
			"m has no upper bound",
			func(b *Argument, noBound Fact) {
				exceeds := b.Have(
					"so it exceeds every bound",
					"∀B:real. ∃n:num. B < m(n)",
					Derive(func(c *Argument) {
						c.FixAs[Real]("B")
						n, notBelow := c.Obtain(
							"B is not an upper bound",
							"∃n:num. ¬(m(n) ≤ B)",
							Named("n"),
							By(Normalized, noBound))
						c.Take(n)
						c.Show(
							"m(n) exceeds B",
							ByArith(notBelow))
					}))
				b.Do(Right())
				b.Show(
					"the second alternative",
					By(exceeds))
			})
	})
}

// TranslationComparable — a translation τ that keeps a closed cone with
// coordinate bounds is comparable with every positive threshold b: some
// normalized function q of the cone has b·q ≤ q∘τ or q∘τ ≤ b·q. The
// partial sums of the cone recurrence have masses that are either bounded
// or unbounded, and each case gives one comparison.
var TranslationComparable = translationComparableThm{family.Add(registry.ProofEntry{
	Name: "TranslationComparable",
	Key:  "prop_49d364a5c0118c99",
	Build: family.Sections(Statement{
		Binders: "∀z k p:(A → real). ∀u:A. ∀C:set(A → real). ∀τ:(A → A). ∀b:real.",
		Hypotheses: []string{
			"closed_in(«productSpace»(z), C)",
			"(λy:A. &0) ∈ C",
			"p ∈ C",
			"p(u) = &1",
			"∀f g:(A → real). ∀t:real. f ∈ C ∧ g ∈ C ∧ &0 ≤ t ⇒ (λy:A. t * f(y) + g(y)) ∈ C",
			"∀f:(A → real). ∀y:A. f ∈ C ⇒ &0 ≤ f(y) ∧ f(y) ≤ k(y) * f(u)",
			"∀f:(A → real). f ∈ C ⇒ (λy:A. f(τ(y))) ∈ C",
			"&0 < b",
		},
		Conclusion: "(∃q:(A → real). q ∈ C ∧ q(u) = &1 ∧ (∀y:A. b * q(y) ≤ q(τ(y)))) ∨ " +
			"(∃q:(A → real). q ∈ C ∧ q(u) = &1 ∧ (∀y:A. q(τ(y)) ≤ b * q(y)))",
		Abbrev: Abbrev{
			{Name: "productSpace", Text: "λd:(A → real). indexed_product_topology(𝕌, d, λa:A. real_topology)"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		dichotomy := boundedOrUnbounded(ctx)
		return ctx.Theorem(headline, func(
			a *Argument,
			z, k, p *Arrow[A, Real],
			u *Expr[A],
			C *Expr[Set[Fun[A, Real]]],
			τ *Arrow[A, A],
			b *Expr[Real],
			closedC, zeroInC, pInC, pUnit, combined, bounded, translated, positive Fact,
		) {
			S, solution := a.ObtainAs[Fun2[Nat, A, Real]](
				"solve the cone recurrence for τ and b",
				"∃S:(num → A → real). "+
					"    S(0) = p ∧ "+
					"    (∀n:num. ∀y:A. S(suc(n), y) = p(y) + S(n, τ(y)) / b) ∧ "+
					"    (∀n:num. S(n) ∈ C ∧ (λy:A. S(suc(n), y) - S(n, y)) ∈ C)",
				Named("S"),
				By(pInC, zeroInC, translated, combined, positive, ConeRecurrence.At(C, p, τ, b)))
			comparisons := a.Have(
				"bounded masses give the upper comparison and unbounded masses the lower one",
				"((∃B:real. ∀n:num. S(n, u) ≤ B) ⇒ "+
					"    ∃q:(A → real). q ∈ C ∧ q(u) = &1 ∧ (∀y:A. q(τ(y)) ≤ b * q(y))) ∧ "+
					"((∀B:real. ∃n:num. B < S(n, u)) ⇒ ∃q:(A → real). q ∈ C ∧ q(u) = &1 ∧ (∀y:A. b * q(y) ≤ q(τ(y))))",
				By(
					closedC,
					zeroInC,
					pInC,
					pUnit,
					combined,
					bounded,
					positive,
					solution,
					PartialSumComparisons.At(z, k, p, u, C, τ, b, S)))
			masses := a.Have(
				"the masses are bounded or unbounded",
				"(∃B:real. ∀n:num. S(n, u) ≤ B) ∨ (∀B:real. ∃n:num. B < S(n, u))",
				By(At(dichotomy, a.TermAs[Fun[Nat, Real]]("λn:num. S(n, u)"))))
			a.Show(
				"so one of the comparisons holds",
				masses.SplitDisj(
					LeftHolds(
						"bounded masses give q∘τ ≤ b·q",
						Given(func(c *Argument, boundedMasses Fact) {
							c.Do(Right())
							c.Show(
								"the upper comparison",
								By(boundedMasses, comparisons))
						}),
					),
					RightHolds(
						"unbounded masses give b·q ≤ q∘τ",
						Given(func(c *Argument, unboundedMasses Fact) {
							c.Do(Left())
							c.Show(
								"the lower comparison",
								By(unboundedMasses, comparisons))
						}),
					),
				))
		})
	}),
})}

// orbitIncrements — along an orbit w of τ, the n-th increment of the cone
// recurrence's partial sums at w(j), scaled by b^(n+1), is the input at
// w(n + j + 1): each increment is the previous one at the next orbit
// point divided by b, so induction on n shifts the orbit index.
func orbitIncrements(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀p:(A → real). ∀τ:(A → A). ∀w:(num → A). ∀b:real. ∀S:(num → A → real). ∀n j:num.",
		Hypotheses: []string{
			"&0 < b",
			"S(0) = p",
			"∀n:num. τ(w(n)) = w(suc(n))",
			"∀n:num. ∀y:A. S(suc(n), y) = p(y) + S(n, τ(y)) / b",
		},
		Conclusion: "(S(suc(n), w(j)) - S(n, w(j))) * b ^ suc(n) = p(w(suc(n + j)))",
	}, func(
		a *Argument,
		p *Arrow[A, Real],
		τ *Arrow[A, A],
		w *Arrow[Nat, A],
		b *Expr[Real],
		S *Arrow[Nat, Fun[A, Real]],
		positive, start, orbit, recurrence Fact,
	) {
		a.Show(
			"by induction on n, for every j",
			ByInduction(
				At(
					peano.Induction,
					a.TermAs[Set[Nat]](
						"λn:num. ∀j:num. (S(suc(n), w(j)) - S(n, w(j))) * b ^ suc(n) = p(w(suc(n + j)))")),
				Case(
					"the first increment is p∘τ / b",
					Derive(func(c *Argument) {
						j := c.FixAs[Nat]("j")
						first := c.Have(
							"S(1, w(j)) = p(w(j)) + p(w(j + 1)) / b",
							"S(suc(0), w(j)) = p(w(j)) + p(w(suc(j))) / b",
							By(Normalized, recurrence.At(c.TermAs[Nat]("0"), w.Apply(j)), orbit.At(j), start))
						c.Do(start.Rw())
						c.Do(Simp(Rev(nat_arith.OneIsSucZero), Fwd(real_pow.PowOne)))
						c.Show(
							"multiply by b",
							ByArith(first, positive))
					}),
				),
				Case(
					"each increment is the previous one at the next orbit point divided by b",
					Derive(func(c *Argument) {
						n := c.FixAs[Nat]("n")
						shifted := c.Assume()
						j := c.FixAs[Nat]("j")
						next := c.TermAs[Nat]("suc(n)")
						oneStep := c.Have(
							"the increment at n + 1 is the one at n, one orbit step on, divided by b",
							"(S(suc(suc(n)), w(j)) - S(suc(n), w(j))) = (S(suc(n), w(suc(j))) - S(n, w(suc(j)))) / b",
							ByArith(recurrence.At(next, w.Apply(j)), recurrence.At(n, w.Apply(j)), orbit.At(j), positive))
						scaled := c.Have(
							"so the two scaled increments agree",
							"(S(suc(suc(n)), w(j)) - S(suc(n), w(j))) * b ^ suc(suc(n)) = "+
								"(S(suc(n), w(suc(j))) - S(n, w(suc(j)))) * b ^ suc(n)",
							Derive(func(d *Argument) {
								power := d.Have(
									"b^(n+2) = b·b^(n+1)",
									"b ^ suc(suc(n)) = b * b ^ suc(n)",
									By(real_pow.PowExpSucClause))
								d.Do(Simp(Fwd(power)))
								times := d.Have(
									"multiply the step by b",
									"(S(suc(suc(n)), w(j)) - S(suc(n), w(j))) * b = (S(suc(n), w(suc(j))) - S(n, w(suc(j))))",
									ByArith(oneStep, positive))
								d.Show(
									"and by b^(n+1)",
									ByArith(Scaled(d.TermAs[Real]("b ^ suc(n)"), times)))
							}))
						c.Show(
							"the induction hypothesis at j + 1",
							ByArith(shifted.At(c.TermAs[Nat]("suc(j)")), scaled))
					}),
				),
			))
	})
}

// orbitForcesUnboundedMass — increasing masses m whose scaled increments
// (m(n+1) - m(n))·b^(n+1) are the values v(n+1), with v(n) ≥ bⁿ infinitely
// often, exceed every bound: bounded masses would have increments
// eventually below 1, while v(n) ≥ bⁿ makes the increment before n at
// least 1.
func orbitForcesUnboundedMass(ctx *Script, smallIncrements *GoalStackNode) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀m v:(num → real). ∀b B:real.",
		Hypotheses: []string{
			"&0 < b",
			"∀n:num. m(n) ≤ m(suc(n))",
			"∀n:num. (m(suc(n)) - m(n)) * b ^ suc(n) = v(suc(n))",
			"∀N:num. ∃n:num. N < n ∧ b ^ n ≤ v(n)",
		},
		Conclusion: "∃n:num. B < m(n)",
	}, func(
		a *Argument,
		m, v *Arrow[Nat, Real],
		b *Expr[Real],
		positive, increasing, scaledIncrements, often Fact,
	) {
		B := a.FixAs[Real]("B")
		neverAbove := a.SupposeNot()
		belowB := a.Have(
			"then every mass is at most B",
			"∀n:num. m(n) ≤ B",
			Derive(func(c *Argument) {
				c.FixAs[Nat]("n")
				notAbove := c.Have(
					"m(n) does not exceed B",
					"¬(B < m(n))",
					By(Normalized, neverAbove))
				c.Show(
					"so m(n) ≤ B",
					ByArith(notAbove))
			}))
		N, small := a.Obtain(
			"so past some N the increments are below 1",
			"∃N:num. ∀n:num. N ≤ n ⇒ m(suc(n)) - m(n) < &1",
			Named("N"),
			By(
				increasing,
				belowB,
				Where(smallIncrements, "m", m).Where("B", B).Where("ε", a.TermAs[Real]("&1"))))
		n, large := a.ObtainAs[Nat](
			"but some n past N has v(n) ≥ bⁿ",
			"∃n:num. N < n ∧ b ^ n ≤ v(n)",
			Named("n"),
			By(often.At(N)))
		a.Cases(a.TermAs[Bool]("n = 0"))
		a.When(
			"n is not 0, as it exceeds N",
			func(c *Argument, zero Fact) {
				c.Show(
					"contradiction",
					ByArith(zero, large))
			})
		a.Otherwise(
			"n is the successor of some j past N",
			func(c *Argument, nonzero Fact) {
				j, isSuccessor := c.Obtain(
					"n = j + 1",
					"∃j:num. n = suc(j)",
					Named("j"),
					By(Normalized, nonzero, peano.Cases.At(n)))
				late := c.Have(
					"j is past N",
					"N ≤ j",
					ByArith(isSuccessor, large))
				smallStep := c.Have(
					"so the increment at j is below 1",
					"m(suc(j)) - m(j) < &1",
					By(small.At(j), late))
				powerPositive := c.Have(
					"b^(j+1) is positive",
					"&0 < b ^ suc(j)",
					By(positive, At(real_pow.PowPos, b, c.TermAs[Nat]("suc(j)"))))
				c.Show(
					"but scaled by b^(j+1) the increment is v(j + 1) ≥ b^(j+1)",
					ByArith(scaledIncrements.At(j), isSuccessor, large, powerPositive, smallStep))
			})
	})
}

// OrbitLowerComparison — when the input p reaches bⁿ at the n-th point of
// the orbit w of u under τ for infinitely many n, the lower comparison
// b·q ≤ q∘τ holds for some normalized function q of the cone: the scaled
// increments of the partial sums along the orbit are the orbit values, so
// the masses cannot stay bounded.
var OrbitLowerComparison = orbitLowerComparisonThm{family.Add(registry.ProofEntry{
	Name: "OrbitLowerComparison",
	Key:  "prop_821c3e0104d020f4",
	Build: family.Sections(Statement{
		Binders: "∀z k p:(A → real). ∀u:A. ∀C:set(A → real). ∀τ:(A → A). ∀b:real. ∀w:(num → A).",
		Hypotheses: []string{
			"closed_in(«productSpace»(z), C)",
			"(λy:A. &0) ∈ C",
			"p ∈ C",
			"p(u) = &1",
			"∀f g:(A → real). ∀t:real. f ∈ C ∧ g ∈ C ∧ &0 ≤ t ⇒ (λy:A. t * f(y) + g(y)) ∈ C",
			"∀f:(A → real). ∀y:A. f ∈ C ⇒ &0 ≤ f(y) ∧ f(y) ≤ k(y) * f(u)",
			"∀f:(A → real). f ∈ C ⇒ (λy:A. f(τ(y))) ∈ C",
			"&0 < b",
			"w(0) = u",
			"∀n:num. τ(w(n)) = w(suc(n))",
			"∀N:num. ∃n:num. N < n ∧ b ^ n ≤ p(w(n))",
		},
		Conclusion: "∃q:(A → real). q ∈ C ∧ q(u) = &1 ∧ (∀y:A. b * q(y) ≤ q(τ(y)))",
		Abbrev: Abbrev{
			{Name: "productSpace", Text: "λd:(A → real). indexed_product_topology(𝕌, d, λa:A. real_topology)"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		smallIncrements := eventuallySmallIncrements(ctx)
		increments := orbitIncrements(ctx)
		forcesUnbounded := orbitForcesUnboundedMass(ctx, smallIncrements)
		return ctx.Theorem(headline, func(
			a *Argument,
			z, k, p *Arrow[A, Real],
			u *Expr[A],
			C *Expr[Set[Fun[A, Real]]],
			τ *Arrow[A, A],
			b *Expr[Real],
			w *Arrow[Nat, A],
			closedC, zeroInC, pInC, pUnit, combined, bounded, translated, positive, orbitStart, orbit, reaches Fact,
		) {
			S, solution := a.ObtainAs[Fun2[Nat, A, Real]](
				"solve the cone recurrence for τ and b",
				"∃S:(num → A → real). "+
					"    S(0) = p ∧ "+
					"    (∀n:num. ∀y:A. S(suc(n), y) = p(y) + S(n, τ(y)) / b) ∧ "+
					"    (∀n:num. S(n) ∈ C ∧ (λy:A. S(suc(n), y) - S(n, y)) ∈ C)",
				Named("S"),
				By(pInC, zeroInC, translated, combined, positive, ConeRecurrence.At(C, p, τ, b)))
			comparisons := a.Have(
				"bounded masses give the upper comparison and unbounded masses the lower one",
				"((∃B:real. ∀n:num. S(n, u) ≤ B) ⇒ "+
					"    ∃q:(A → real). q ∈ C ∧ q(u) = &1 ∧ (∀y:A. q(τ(y)) ≤ b * q(y))) ∧ "+
					"((∀B:real. ∃n:num. B < S(n, u)) ⇒ ∃q:(A → real). q ∈ C ∧ q(u) = &1 ∧ (∀y:A. b * q(y) ≤ q(τ(y))))",
				By(
					closedC,
					zeroInC,
					pInC,
					pUnit,
					combined,
					bounded,
					positive,
					solution,
					PartialSumComparisons.At(z, k, p, u, C, τ, b, S)))
			parts := a.Conjuncts(
				solution,
				"S starts at p",
				"S satisfies the recurrence",
				"its terms and increments lie in the cone")
			start, recurrence, inCone := parts[0], parts[1], parts[2]
			increasing := a.Have(
				"the masses increase",
				"∀n:num. S(n, u) ≤ S(suc(n), u)",
				Derive(func(c *Argument) {
					n := c.FixAs[Nat]("n")
					nonnegative := c.Have(
						"the increment at u is nonnegative, as the increment lies in the cone",
						"&0 ≤ S(suc(n), u) - S(n, u)",
						By(bounded.At(c.TermAs[Fun[A, Real]]("λy:A. S(suc(n), y) - S(n, y)"), u), inCone.At(n)))
					c.Show(
						"so the mass does not decrease",
						ByArith(nonnegative))
				}))
			alongOrbit := a.Have(
				"along the orbit, the scaled increments are the input's values",
				"∀n j:num. (S(suc(n), w(j)) - S(n, w(j))) * b ^ suc(n) = p(w(suc(n + j)))",
				By(positive, start, orbit, recurrence, At(increments, p, τ, w, b, S)))
			atUnit := a.Have(
				"at the orbit's start u = w(0)",
				"∀n:num. (S(suc(n), u) - S(n, u)) * b ^ suc(n) = p(w(suc(n)))",
				Derive(func(c *Argument) {
					n := c.FixAs[Nat]("n")
					c.Show(
						"read at j = 0",
						ByArith(alongOrbit.At(n, c.TermAs[Nat]("0")), orbitStart))
				}))
			unbounded := a.Have(
				"so the masses are unbounded",
				"∀B:real. ∃n:num. B < S(n, u)",
				By(
					reaches,
					atUnit,
					increasing,
					positive,
					At(
						forcesUnbounded,
						a.TermAs[Fun[Nat, Real]]("λn:num. S(n, u)"),
						a.TermAs[Fun[Nat, Real]]("λn:num. p(w(n))"),
						b)))
			a.Show(
				"and unbounded masses give the lower comparison",
				By(unbounded, comparisons))
		})
	}),
})}
