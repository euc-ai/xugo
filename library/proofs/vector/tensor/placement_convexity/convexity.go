// convexity.go — the price of several indices moved along geodesics, independently
// and under any joint law of their endpoints, and the convexity of the distance
// between geodesics.

package placement_convexity

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/integral_domain"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/real/real_archimedean"
	"github.com/euc-ai/xugo/library/proofs/real/real_exp_log"
	"github.com/euc-ai/xugo/library/proofs/real/real_pow"
	"github.com/euc-ai/xugo/library/proofs/real/real_ring"
	"github.com/euc-ai/xugo/library/proofs/real/real_sequences"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/proofs/topology/metric_space"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/index_convexity"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/index_placement"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/placed_networks"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/spectral_prices"
	"github.com/euc-ai/xugo/library/registry"
)

// IndependentRelocation — moving the marked indices to the points z at the fractions t, the price is at most the mean of the endpoint prices under the product law.
//
// By induction on the marks, for every placement of the other indices at once;
// with no marks the product law is the point mass at ∅. Adding a mark m to J,
// move m alone from a(m) to b(m) through z(m), the marks of J held at z
// (index_convexity.OneIndexConvexity): the price is at most 1 − t(m) times the
// price with m at a(m) plus t(m) times the price with m at b(m). The claim on J,
// at the placements with m held at a(m) and at b(m), bounds each by the product
// law's mean on J, and the two means so weighed are the mean under the law on
// insert(m, J), folded onto J as productLawMeanFold tells.
var IndependentRelocation = independentRelocationThm{family.Add(registry.ProofEntry{
	Name: "IndependentRelocation",
	Key:  "prop_40a35f95dc1bddca",
	Build: family.Theorem(Statement{
		Binders: "∀R:integral_domain_on(A). " +
			"∀M:set(B). " +
			"∀H:(site_tensor(A, B) → real). " +
			"∀I K:set(num). " +
			"∀T:site_tensor(A, num). " +
			"∀x a b z:(num → B). " +
			"∀t:(num → real).",
		Hypotheses: []string{
			"spectral_prices(R, M, H)",
			"site_tensor_on(R, I, T)",
			"site_nonzero(R, T)",
			"K ⊆ I",
			"∀i:num. i ∈ I ∧ i ∉ K ⇒ x(i) ∈ M",
			"∀i:num. i ∈ K ⇒ metric_between(M, price_distance(R, H), a(i), b(i), t(i), z(i))",
		},
		Conclusion: "H(site_group(R, T, λi:num. COND(i ∈ K, z(i), x(i)))) ≤ " +
			"Σ_{X∈{X:set(num) | X ⊆ K}} «productLaw»(K, X) * H(site_group(R, T, «place»(X)))",
	},
		func(
			arg *Argument,
			R integral_domain.IntegralDomainFact[on.R],
			M *Expr[Set[B]],
			H *Arrow[site_tensor.SiteTensor[A, B], Real],
			I, K *Expr[Set[Nat]],
			T *Expr[site_tensor.SiteTensor[A, Nat]],
			prices, onT, nonzeroT, marksInI Fact,
		) {
			finiteK := arg.Have(
				"T has finitely many indices, so finitely many marks",
				"finite(K)",
				By(marksInI, site_tensor.OnFinite.Read(onT), finite_set.FiniteSubset.At(K, I)))
			arg.Show(
				"by induction on the marks, for every placement of the other indices at once",
				ByInduction(finite_set.FiniteInductFresh, finiteK, Generalizing(marksInI),
					Case(
						"with no marks the product law is the point mass "+
							"at ∅, and both sides are the price of T placed by x",
						Derive(func(d *Argument) {
							d.Assume()
							d.FixAs[Fun[Nat, B]]("x")
							d.FixAs[Fun[Nat, B]]("a")
							d.FixAs[Fun[Nat, B]]("b")
							d.FixAs[Fun[Nat, B]]("z")
							t := d.FixAs[Fun[Nat, Real]]("t")
							d.Assume()
							d.Show(
								"no index is a mark, and the law weighs only ∅",
								Simp(Fwd(set_basic.NotInEmpty)),
								ByArith(
									At(productLawMeanEmpty, t, d.TermAs[Fun[Set[Nat], Real]]("λX:set(num). H(site_group(R, T, x))"))))
						})),
					Case(
						"adding a mark m to J: move m alone, then the marks of J with "+
							"m held at a(m) or at b(m), and fold the product law onto J",
						Derive(func(d *Argument) {
							m := d.FixAs[Nat]("m")
							J := d.FixAs[Set[Nat]]("J")
							step := d.Conjuncts(
								d.Assume(),
								"the claim for the marks of J, at every placement of the rest",
								"m is a new mark",
								"J is finite")
							ih, fresh, finiteJ := step[0], step[1], step[2]
							inI := d.Assume()
							d.FixAs[Fun[Nat, B]]("x")
							d.FixAs[Fun[Nat, B]]("a")
							d.FixAs[Fun[Nat, B]]("b")
							d.FixAs[Fun[Nat, B]]("z")
							t := d.FixAs[Fun[Nat, Real]]("t")
							given := d.Conjuncts(
								d.Assume(),
								"x places the indices of T outside insert(m, J) in M",
								"each mark i moves from a(i) to b(i) through z(i), at the fraction t(i)")
							placed, marks := given[0], given[1]
							_, xaDef := d.LetAs[Fun[Nat, B]]("x_a", "λi:num. COND(i = m, a(m), x(i))")
							_, xbDef := d.LetAs[Fun[Nat, B]]("x_b", "λi:num. COND(i = m, b(m), x(i))")

							// m moves alone, the marks of J held at z.
							marked := d.Have(
								"m and the marks of J are indices of T",
								"m ∈ I ∧ J ⊆ I",
								BySets(inI))
							atM := d.Have(
								"m moves from a(m) to b(m) through z(m), at the fraction t(m)",
								"metric_between(M, price_distance(R, H), a(m), b(m), t(m), z(m))",
								By(marks.At(m), set_basic.InInsert.At(J, m, m)))
							others := d.Have(
								"with the marks of J at z, the other indices of T are placed in M",
								"∀i:num. i ∈ I ∧ i ≠ m ⇒ COND(i ∈ J, z(i), x(i)) ∈ M",
								BySets(marks, placed, metric_space.BetweenPointIn))
							agree := d.Have(
								"index by index, m's place may be read first or last, m being outside J",
								"∀i:num. "+
									"    COND(i ∈ insert(m, J), z(i), x(i)) = COND(i = m, z(m), COND(i ∈ J, z(i), x(i))) ∧ "+
									"    COND(i = m, a(m), COND(i ∈ J, z(i), x(i))) = COND(i ∈ J, z(i), x_a(i)) ∧ "+
									"    COND(i = m, b(m), COND(i ∈ J, z(i), x(i))) = COND(i ∈ J, z(i), x_b(i))",
								BySets(fresh, xaDef, xbDef))
							alike := d.Have(
								"so T is placed alike",
								"site_group(R, T, λi:num. COND(i ∈ insert(m, J), z(i), x(i))) = "+
									"site_group(R, T, λi:num. COND(i = m, z(m), COND(i ∈ J, z(i), x(i)))) ∧ "+
									"site_group(R, T, λi:num. COND(i = m, a(m), COND(i ∈ J, z(i), x(i)))) = "+
									"site_group(R, T, λi:num. COND(i ∈ J, z(i), x_a(i))) ∧ "+
									"site_group(R, T, λi:num. COND(i = m, b(m), COND(i ∈ J, z(i), x(i)))) = "+
									"site_group(R, T, λi:num. COND(i ∈ J, z(i), x_b(i)))",
								By(agree))
							moved := d.Have(
								"moving m alone from a(m) to b(m), its price at z(m) is at most the mix of the prices at the ends",
								"H(site_group(R, T, λi:num. COND(i ∈ insert(m, J), z(i), x(i)))) ≤ "+
									"(&1 - t(m)) * H(site_group(R, T, λi:num. COND(i ∈ J, z(i), x_a(i)))) + "+
									"t(m) * H(site_group(R, T, λi:num. COND(i ∈ J, z(i), x_b(i))))",
								By(
									prices,
									onT,
									nonzeroT,
									marked,
									others,
									atM,
									alike,
									Read(index_convexity.OneIndexConvexity, R).At(
										M,
										H,
										I,
										T,
										d.TermAs[Fun[Nat, B]]("λi:num. COND(i ∈ J, z(i), x(i))"),
										m,
										d.TermAs[B]("a(m)"),
										d.TermAs[B]("b(m)"),
										d.TermAs[B]("z(m)"),
										d.TermAs[Real]("t(m)"))))

							// The marks of J, by the claim for J with the rest placed by x_a and by x_b.
							rest := d.Have(
								"x_a and x_b place the indices of T outside J in M",
								"∀i:num. i ∈ I ∧ i ∉ J ⇒ x_a(i) ∈ M ∧ x_b(i) ∈ M",
								BySets(
									metric_space.BetweenStartIn.Read(atM),
									metric_space.BetweenEndIn.Read(atM),
									placed,
									xaDef,
									xbDef))
							marksJ := d.Have(
								"the marks of J move as before",
								"∀i:num. i ∈ J ⇒ metric_between(M, price_distance(R, H), a(i), b(i), t(i), z(i))",
								Derive(func(e *Argument) {
									i := e.FixAs[Nat]("i")
									inJ := e.Assume()
									e.Show(
										"a mark of J is a mark of insert(m, J)",
										By(marks.At(i), inJ, set_basic.InInsert.At(J, m, i)))
								}))
							fromA := d.Have(
								"the claim for J, the rest placed by x_a",
								"H(site_group(R, T, λi:num. COND(i ∈ J, z(i), x_a(i)))) ≤ "+
									"Σ_{X∈{X:set(num) | X ⊆ J}} «productLaw»(J, X) * "+
									"H(site_group(R, T, λi:num. COND(i ∈ J, COND(i ∈ X, b(i), a(i)), x_a(i))))",
								By(ih, marked, rest, marksJ))
							fromB := d.Have(
								"and the rest placed by x_b",
								"H(site_group(R, T, λi:num. COND(i ∈ J, z(i), x_b(i)))) ≤ "+
									"Σ_{X∈{X:set(num) | X ⊆ J}} «productLaw»(J, X) * "+
									"H(site_group(R, T, λi:num. COND(i ∈ J, COND(i ∈ X, b(i), a(i)), x_b(i))))",
								By(ih, marked, rest, marksJ))

							// The product law on insert(m, J), folded onto J.
							priced := d.Have(
								"a subset X of J is priced on insert(m, J) as on J with "+
									"m held at a(m), and insert(m, X) as X with m held at b(m)",
								Statement{
									Binders:    "∀X:set(num).",
									Hypotheses: []string{"X ⊆ J"},
									Conclusion: "H( " +
										"    site_group(R, T, λi:num. COND(i ∈ insert(m, J), COND(i ∈ X, b(i), a(i)), x(i)))) = " +
										"H(site_group(R, T, λi:num. COND(i ∈ J, COND(i ∈ X, b(i), a(i)), x_a(i)))) ∧ " +
										"H(site_group(R, T, λi:num. COND(i ∈ insert(m, J), COND(i ∈ insert(m, X), b(i), a(i)), x(i)))) = " +
										"H(site_group(R, T, λi:num. COND(i ∈ J, COND(i ∈ X, b(i), a(i)), x_b(i))))",
								},
								Derive(func(e *Argument) {
									e.FixAs[Set[Nat]]("X")
									inJ := e.Assume()
									placements := e.Have(
										"index by index the placements agree, m being outside X",
										"∀i:num. "+
											"    COND(i ∈ insert(m, J), COND(i ∈ X, b(i), a(i)), x(i)) = "+
											"    COND(i ∈ J, COND(i ∈ X, b(i), a(i)), x_a(i)) ∧ "+
											"    COND(i ∈ insert(m, J), COND(i ∈ insert(m, X), b(i), a(i)), x(i)) = "+
											"    COND(i ∈ J, COND(i ∈ X, b(i), a(i)), x_b(i))",
										BySets(fresh, inJ, xaDef, xbDef))
									e.Show(
										"so T is placed alike",
										By(placements))
								}))
							d.Show(
								"weigh the two bounds by 1 − t(m) and t(m), and fold the product law on insert(m, J) onto J",
								ByArith(
									moved,
									fromA,
									fromB,
									finiteJ,
									fresh,
									priced,
									metric_space.BetweenFractionNonneg.Read(atM),
									metric_space.BetweenFractionAtMostOne.Read(atM),
									At(
										productLawMeanFold,
										m,
										J,
										t,
										d.TermAs[Fun[Set[Nat], Real]](
											"λX:set(num). H(site_group(R, T, λi:num. COND(i ∈ insert(m, J), COND(i ∈ X, b(i), a(i)), x(i))))"),
										d.TermAs[Fun[Set[Nat], Real]](
											"λX:set(num). H(site_group(R, T, λi:num. COND(i ∈ J, COND(i ∈ X, b(i), a(i)), x_a(i))))"),
										d.TermAs[Fun[Set[Nat], Real]](
											"λX:set(num). H(site_group(R, T, λi:num. COND(i ∈ J, COND(i ∈ X, b(i), a(i)), x_b(i))))"))))
						}))))
		}),
})}

// jointConvexityAtPower — joint convexity at a power n and a budget k: in a
// system of spectral prices, with every position of the indices in a finite set
// S of at least two sites, n times the price of T at the z-placement is at most
// n times the mean endpoint price plus n·2^(−k) times the windows, the sum over
// the marks of 2·d(a(i), b(i))·log₂ q_i with q_i the dimension of T at i, plus
// the slack, the sum of 2·d(a(i), b(i))·log₂ 3, plus k bits of S per mark. The
// n-th power of T, renumbered, is a nonzero tensor W whose price at every
// placement in M is n times T's, and whose dimension at a mark is q_i^n. So its
// endpoint prices are n times the table «endpoint», T's endpoint prices, and
// moving one mark between its ends moves «endpoint» by at most
// d(a(i), b(i))·log₂ q_i (markMove): that is the window splitTree asks of the
// table. splitTree at the budget k bounds W at z by n times the mean of
// «endpoint» and the marks' errors, plus a bit of S per mark per split. A mark's
// error is at most 2^(−k) times its window plus its slack over n; summed over
// the finitely many marks and multiplied by n, the errors are at most
// n·2^(−k) times the windows plus the slack.
var jointConvexityAtPower = jointConvexityAtPowerThm{family.Add(registry.ProofEntry{
	Name: "jointConvexityAtPower",
	Key:  "prop_71452a73c1f677ea",
	Build: family.Theorem(Statement{
		Binders: "∀R:integral_domain_on(A). " +
			"∀M:set(B). " +
			"∀H:(site_tensor(A, B) → real). " +
			"∀S:set(B). " +
			"∀I K:set(num). " +
			"∀T:site_tensor(A, num). " +
			"∀x a b z:(num → B). " +
			"∀t:(num → real). " +
			"∀μ:(set(num) → real). " +
			"∀n k:num.",
		Hypotheses: []string{
			"spectral_prices(R, M, H)",
			"finite(S)",
			"S ⊆ M",
			"∃e f:B. e ∈ S ∧ f ∈ S ∧ e ≠ f",
			"site_tensor_on(R, I, T)",
			"site_nonzero(R, T)",
			"K ⊆ I",
			"∀i:num. i ∈ I ∧ i ∉ K ⇒ x(i) ∈ S",
			"∀i:num. " +
				"    i ∈ K ⇒ " +
				"    a(i) ∈ S ∧ " +
				"    b(i) ∈ S ∧ " +
				"    z(i) ∈ S ∧ " +
				"    &0 ≤ t(i) ∧ " +
				"    t(i) ≤ &1 ∧ " +
				"    price_distance(R, H, a(i), z(i)) = t(i) * price_distance(R, H, a(i), b(i)) ∧ " +
				"    price_distance(R, H, z(i), b(i)) = (&1 - t(i)) * price_distance(R, H, a(i), b(i))",
			"∀X:set(num). X ⊆ K ⇒ &0 ≤ μ(X)",
			"Σ_{X∈{X:set(num) | X ⊆ K}} μ(X) = &1",
			"∀i:num. i ∈ K ⇒ Σ_{X∈{X:set(num) | X ⊆ K ∧ i ∈ X}} μ(X) = t(i)",
			"1 ≤ n",
		},
		Conclusion: "&n * H(site_group(R, T, λi:num. COND(i ∈ K, z(i), x(i)))) ≤ " +
			"&n * (Σ_{X∈{X:set(num) | X ⊆ K}} μ(X) * «endpoint»(X) + real_inv(&2) ^ k * «windows») + " +
			"«slack» + " +
			"&k * &(card(K)) * price_diversity(R, H, S)",
		Abbrev: Abbrev{
			// A mark's window, 2·d(a(j), b(j))·log₂ of T's dimension at j, and the
			// windows of the marks.
			{Name: "window", Text: "λj:num. " +
				"    &2 * price_distance(R, H, a(j), b(j)) * log(&(card(T.labels(j)))) / log(&2)"},
			{Name: "windows", Text: "Σ_{i∈K} «window»(i)"},
			// The slack of the marks: 2·d(a(i), b(i))·log₂ 3.
			{Name: "slack", Text: "Σ_{i∈K} &2 * price_distance(R, H, a(i), b(i)) * log(&3) / log(&2)"},
			// The price of T with the marks of X at their second ends, the other
			// marks at their first, and the unmarked indices at x.
			{Name: "endpoint", Text: "λX:set(num). H(site_group(R, T, «place»(X)))"},
			// The marks' errors at the budget k, and a coarser bound on each, and on
			// their sum: the window shrunk by 2^(−k), the slack over n.
			{Name: "errors", Text: "Σ_{i∈K} «error»(«window»(i), k, i)"},
			{Name: "coarseError", Text: "λj:num. " +
				"    «window»(j) * real_inv(&2) ^ k + " +
				"    &2 * price_distance(R, H, a(j), b(j)) * log(&3) / log(&2) * real_inv(&n)"},
			{Name: "coarseErrors", Text: "Σ_{i∈K} «coarseError»(i)"},
		},
	}, func(
		arg *Argument,
		R integral_domain.IntegralDomainFact[on.R],
		M *Expr[Set[B]],
		H *Arrow[site_tensor.SiteTensor[A, B], Real],
		S *Expr[Set[B]],
		I, K *Expr[Set[Nat]],
		T *Expr[site_tensor.SiteTensor[A, Nat]],
		x, a, b, z *Arrow[Nat, B],
		t *Arrow[Nat, Real],
		μ *Arrow[Set[Nat], Real],
		n, k *Expr[Nat],
		prices, finiteS, inside, twoSites, onT, nonzero, marked, others, marks, nonnegative, total, marginals,
		positive Fact,
	) {
		ring := integral_domain.Ring.Read(R)
		ringOps := arg.TermAs[module_record.RingOps[A]]("R")
		half := arg.TermAs[Real]("real_inv(&2)")

		powerOn := arg.Have(
			"the n-th power of T is a tensor on I",
			"site_tensor_on(R, I, «power»)",
			By(onT, Read(site_tensor.PowerOn, ring)))
		powerNonzero := arg.Have(
			"and it is nonzero somewhere, a domain having no zero divisors",
			"site_nonzero(R, «power»)",
			By(onT, nonzero, site_tensor.SiteNonzeroDef, At(Read(site_tensor.PowerNonzero, R), I, T, n)))
		twoInM := arg.Have(
			"the two distinct sites of S are sites of M",
			"∃e f:B. e ∈ M ∧ f ∈ M ∧ e ≠ f",
			BySets(twoSites, inside))
		W, renumbered := arg.ObtainAs[site_tensor.SiteTensor[A, Nat]](
			"renumbering the labels of the power gives a nonzero twin W costing what the power costs",
			"∃W:site_tensor(A, num). "+
				"    site_tensor_on(R, I, W) ∧ "+
				"    site_nonzero(R, W) ∧ "+
				"    (∀i:num. i ∈ I ⇒ W.labels(i) = number_labels(card(«power».labels(i)))) ∧ "+
				"    (∀p:(num → B). image(p, I) ⊆ M ⇒ H(site_group(R, W, p)) = H(site_group(R, «power», p)))",
			By(prices, twoInM, powerOn, powerNonzero, Read(placed_networks.PlacedNumbering, ring)))
		twin := arg.Conjuncts(
			renumbered,
			"W is a tensor on I",
			"W is nonzero somewhere",
			"W's labels at an index of I are the numbers below the power's count there",
			"placed at sites of M, W costs what the power costs")
		metric := spectral_prices.PriceMetric.Read(prices)
		logTwo := arg.Have(
			"2 exceeds 1, so its log is positive",
			"&0 < log(&2)",
			By(real_exp_log.LogPos.At(arg.TermAs[Real]("&2"))))
		othersInM := arg.Have(
			"the unmarked indices sit at sites of M",
			"∀j:num. j ∈ I ∧ j ∉ K ⇒ x(j) ∈ M",
			BySets(others, inside))
		endsInM := arg.Have(
			"and the two ends of each mark are sites of M",
			"∀j:num. j ∈ K ⇒ a(j) ∈ M ∧ b(j) ∈ M",
			BySets(marks, inside))

		data := arg.Have(
			"at each mark: its positions and fractions, T's dimension q ≥ "+
				"1, W's labels the numbers below q^n, and a window of width ≥ 0",
			Statement{
				Binders:    "∀i:num.",
				Hypotheses: []string{"i ∈ K"},
				Conclusion: "a(i) ∈ S ∧ " +
					"b(i) ∈ S ∧ " +
					"z(i) ∈ S ∧ " +
					"&0 ≤ t(i) ∧ " +
					"t(i) ≤ &1 ∧ " +
					"price_distance(R, H, a(i), z(i)) = t(i) * price_distance(R, H, a(i), b(i)) ∧ " +
					"price_distance(R, H, z(i), b(i)) = (&1 - t(i)) * price_distance(R, H, a(i), b(i)) ∧ " +
					"1 ≤ card(T.labels(i)) ∧ " +
					"W.labels(i) = number_labels(card(T.labels(i)) ^ n) ∧ " +
					"&0 ≤ «window»(i)",
			},
			Derive(func(c *Argument) {
				i := c.FixAs[Nat]("i")
				inK := c.Assume()
				inI := c.Have(
					"the mark i is an index of I",
					"i ∈ I",
					BySets(inK, marked))
				count := c.Have(
					"T is nonzero, so it has a label at i",
					"1 ≤ card(T.labels(i))",
					By(onT, nonzero, inI, At(site_tensor.NonzeroLabelled, ringOps, I, T, i)))
				labels := c.Have(
					"T has finitely many labels at i, so the power has q^n of them and W's are the numbers below q^n",
					"W.labels(i) = number_labels(card(T.labels(i)) ^ n)",
					By(
						site_tensor.OnLabelsFinite.Read(onT),
						inI,
						twin[2].At(i),
						At(site_tensor.PowerLabelsCard, ringOps, T, n, i)))
				width := c.Have(
					"the window's width is a nonnegative wire price times log₂ q ≥ 0",
					"&0 ≤ «window»(i)",
					ByArith(
						count,
						logTwo,
						inK,
						endsInM.At(i),
						At(metric_space.DistNonneg.Read(metric), c.TermAs[B]("a(i)"), c.TermAs[B]("b(i)")),
						real_exp_log.LogNonneg.At(c.TermAs[Real]("&(card(T.labels(i)))"))))
				c.Show(
					"the positions and fractions are the hypothesis at i",
					By(marks.At(i), inK, count, labels, width))
			}))

		atEndpoints := arg.Have(
			"each endpoint configuration places the indices of I at sites of M",
			"∀X:set(num). image(«place»(X), I) ⊆ M",
			BySets(marks, others, inside))
		atZ := arg.Have(
			"and so does the placement at z",
			"image(λi:num. COND(i ∈ K, z(i), x(i)), I) ⊆ M",
			BySets(marks, others, inside))
		endpointPrices := arg.Have(
			"W at an endpoint configuration costs what the power does there, n times T's price",
			"∀X:set(num). H(site_group(R, W, «place»(X))) = &n * «endpoint»(X)",
			Derive(func(c *Argument) {
				X := c.FixAs[Set[Nat]]("X")
				placed := c.TermAs[Fun[Nat, B]]("«place»(X)")
				c.Show(
					"the placement lands in M, where W reads the power and the power n copies of T",
					By(
						prices,
						twoInM,
						onT,
						nonzero,
						atEndpoints.At(X),
						twin[3].At(placed),
						At(Read(placed_networks.PlacedPowerPrice, R), M, H, I, T, placed, n)))
			}))
		bounded := arg.Have(
			"so n times T's endpoint price bounds W at every endpoint configuration, with no offset",
			"∀X:set(num). X ⊆ K ⇒ H(site_group(R, W, «place»(X))) ≤ &n * «endpoint»(X) + &0",
			ByArith(endpointPrices))
		zPrice := arg.Have(
			"at z too W costs n times T",
			"H(site_group(R, W, λi:num. COND(i ∈ K, z(i), x(i)))) = "+
				"&n * H(site_group(R, T, λi:num. COND(i ∈ K, z(i), x(i))))",
			By(
				prices,
				twoInM,
				onT,
				nonzero,
				atZ,
				twin[3].At(arg.TermAs[Fun[Nat, B]]("λi:num. COND(i ∈ K, z(i), x(i))")),
				At(
					Read(placed_networks.PlacedPowerPrice, R),
					M,
					H,
					I,
					T,
					arg.TermAs[Fun[Nat, B]]("λi:num. COND(i ∈ K, z(i), x(i))"),
					n)))
		windows := arg.Have(
			"moving a mark between its ends moves T's endpoint "+
				"price by at most d(a(i), b(i))·log₂ q: its window",
			Statement{
				Binders: "∀i:num. ∀X:set(num).",
				Hypotheses: []string{
					"i ∈ K",
					"X ⊆ K",
					"i ∉ X",
				},
				Conclusion: "-(price_distance(R, H, a(i), b(i)) * log(&(card(T.labels(i)))) / log(&2)) ≤ " +
					"«endpoint»(X) - «endpoint»(insert(i, X)) ∧ " +
					"«endpoint»(X) - «endpoint»(insert(i, X)) ≤ " +
					"-(price_distance(R, H, a(i), b(i)) * log(&(card(T.labels(i)))) / log(&2)) + «window»(i)",
			},
			Derive(func(c *Argument) {
				i := c.FixAs[Nat]("i")
				X := c.FixAs[Set[Nat]]("X")
				given := c.Conjuncts(
					c.Assume(),
					"i is a mark",
					"X is a configuration",
					"X misses i")
				c.Show(
					"moving i from a(i) to b(i), or back, changes T's endpoint price by at most d(a(i), b(i))·log₂ q",
					ByArith(
						prices,
						onT,
						nonzero,
						marked,
						othersInM,
						endsInM,
						given[0],
						given[2],
						Read(markMove, R).At(M, H, I, K, T, x, a, b, i, X)))
			}))
		split := arg.Have(
			"so W at z costs at most n times the mean of T's endpoint "+
				"prices and the marks' errors, plus k bits of S per mark",
			"H(site_group(R, W, λi:num. COND(i ∈ K, z(i), x(i)))) ≤ "+
				"&n * (Σ_{X∈{X:set(num) | X ⊆ K}} μ(X) * «endpoint»(X) + «errors») + "+
				"&0 + "+
				"Σ_{i∈K} &k * price_diversity(R, H, S)",
			By(
				prices,
				finiteS,
				inside,
				twoSites,
				positive,
				marked,
				twin[0],
				twin[1],
				others,
				data,
				nonnegative,
				total,
				marginals,
				bounded,
				windows,
				At(
					Read(splitTree, R),
					M,
					H,
					S,
					K,
					a,
					b,
					z,
					t,
					μ,
					arg.TermAs[Fun[Nat, Nat]]("λi:num. card(T.labels(i))"),
					n,
					arg.TermAs[Fun[Nat, Nat]]("λi:num. k"),
					I,
					W,
					x,
					arg.TermAs[Fun[Set[Nat], Real]]("«endpoint»"),
					arg.TermAs[Fun[Nat, Real]](
						"λi:num. -(price_distance(R, H, a(i), b(i)) * log(&(card(T.labels(i)))) / log(&2))"),
					arg.TermAs[Fun[Nat, Real]]("«window»"),
					arg.TermAs[Real]("&0"))))

		finiteK := arg.Have(
			"the marks are finitely many, inside the finite set I",
			"finite(K)",
			By(marked, site_tensor.OnFinite.Read(onT), finite_set.FiniteSubset.At(K, I)))
		perMark := arg.Have(
			"at each mark the error is at most 2^(−k) times its window plus its slack over n",
			"∀i:num. i ∈ K ⇒ «error»(«window»(i), k, i) ≤ «coarseError»(i)",
			Derive(func(c *Argument) {
				i := c.FixAs[Nat]("i")
				inK := c.Assume()
				c.Show(
					"the wire's price is not negative, nor is log 3, and 2^(−k) is positive",
					ByArith(
						inK,
						logTwo,
						positive,
						endsInM.At(i),
						At(metric_space.DistNonneg.Read(metric), c.TermAs[B]("a(i)"), c.TermAs[B]("b(i)")),
						real_exp_log.LogNonneg.At(c.TermAs[Real]("&3")),
						real_pow.PowPos.At(half, k)))
			}))
		coarse := arg.Have(
			"summed over the marks",
			"«errors» ≤ «coarseErrors»",
			By(finiteK, perMark, real_sum.Monotone))
		linear := arg.Have(
			"which is 2^(−k) times the windows plus the slack over n",
			"«coarseErrors» = «windows» * real_inv(&2) ^ k + «slack» * real_inv(&n)",
			By(finiteK, real_sum.Add, real_sum.ScalarRight))
		cancel := arg.Have(
			"n copies of the slack over n are the slack",
			"&n * («slack» * real_inv(&n)) = «slack»",
			ByArith(positive))
		scaled := arg.Have(
			"n times the errors are at most n times 2^(−k) times the windows, plus the slack",
			"&n * «errors» ≤ &n * (real_inv(&2) ^ k * «windows») + «slack»",
			ByArith(coarse, linear, positive, cancel))
		bits := arg.Have(
			"a bit of S for each mark at each of its k splits",
			"Σ_{i∈K} &k * price_diversity(R, H, S) = &(card(K)) * (&k * price_diversity(R, H, S))",
			By(finiteK, real_sum.Const))
		arg.Show(
			"W at z is n copies of T at z, bounded by splitTree",
			ByArith(zPrice, split, scaled, bits))
	}),
})}

// PlacementJointConvexity — moving the marked indices to the points z at the fractions t, the price is at most the mean of the endpoint prices under any law with those marginals.
//
// Write h for the price at z and m for the mean, and let S be the finite set of
// all the positions. Where S has two distinct sites, jointConvexityAtPower at a
// budget k and a power n bounds n·h by n·(m + 2^(−k)·F), F the windows, plus the
// slack G and k bits per mark: n times the excess of h − m over 2^(−k)·F is bounded
// for every n, so the excess is not positive (NonposOfBoundedMultiples), h − m ≤
// F·2^(−k) at every budget, and the limit of the budgets gives h ≤ m. Where S
// has at most one site, every mark's three positions are one, every endpoint
// configuration places T as z does, and the mean of the constant h is h, the
// law's masses summing to 1.
var PlacementJointConvexity = placementJointConvexityThm{family.Add(registry.ProofEntry{
	Name: "PlacementJointConvexity",
	Key:  "prop_5e561f864d8d005a",
	Build: family.Theorem(Statement{
		Binders: "∀R:integral_domain_on(A). " +
			"∀M:set(B). " +
			"∀H:(site_tensor(A, B) → real). " +
			"∀I K:set(num). " +
			"∀T:site_tensor(A, num). " +
			"∀x a b z:(num → B). " +
			"∀t:(num → real). " +
			"∀μ:(set(num) → real).",
		Hypotheses: []string{
			"spectral_prices(R, M, H)",
			"site_tensor_on(R, I, T)",
			"site_nonzero(R, T)",
			"K ⊆ I",
			"∀i:num. i ∈ I ∧ i ∉ K ⇒ x(i) ∈ M",
			"∀i:num. i ∈ K ⇒ metric_between(M, price_distance(R, H), a(i), b(i), t(i), z(i))",
			"∀X:set(num). X ⊆ K ⇒ &0 ≤ μ(X)",
			"Σ_{X∈{X:set(num) | X ⊆ K}} μ(X) = &1",
			"∀i:num. i ∈ K ⇒ Σ_{X∈{X:set(num) | X ⊆ K ∧ i ∈ X}} μ(X) = t(i)",
		},
		Conclusion: "H(site_group(R, T, λi:num. COND(i ∈ K, z(i), x(i)))) ≤ " +
			"Σ_{X∈{X:set(num) | X ⊆ K}} μ(X) * H(site_group(R, T, «place»(X)))",
	}, func(
		arg *Argument,
		R integral_domain.IntegralDomainFact[on.R],
		M *Expr[Set[B]],
		H *Arrow[site_tensor.SiteTensor[A, B], Real],
		I, K *Expr[Set[Nat]],
		T *Expr[site_tensor.SiteTensor[A, Nat]],
		x, a, b, z *Arrow[Nat, B],
		t *Arrow[Nat, Real],
		μ *Arrow[Set[Nat], Real],
		prices, onT, nonzero, marked, others, marks, nonnegative, total, marginals Fact,
	) {
		h, hDef := arg.LetAs[Real]("h", "H(site_group(R, T, λi:num. COND(i ∈ K, z(i), x(i))))")
		_, mDef := arg.LetAs[Real](
			"m",
			"Σ_{X∈{X:set(num) | X ⊆ K}} μ(X) * H(site_group(R, T, «place»(X)))")
		S, SDef := arg.LetAs[Set[B]]("S", "image(x, I ∖ K) ∪ image(a, K) ∪ image(b, K) ∪ image(z, K)")
		finiteI := site_tensor.OnFinite.Read(onT)
		finiteK := arg.Have(
			"K lies inside the finite I, so it is finite",
			"finite(K)",
			By(finiteI, marked, finite_set.FiniteSubset.At(K, I)))
		finiteS := arg.Have(
			"S is made of the images of finitely many indices, so it is finite",
			"finite(S)",
			By(
				SDef,
				finiteI,
				finiteK,
				finite_set.FiniteUnion,
				finite_set.FiniteImage.At(x, arg.TermAs[Set[Nat]]("I ∖ K")),
				finite_set.FiniteImage.At(a, K),
				finite_set.FiniteImage.At(b, K),
				finite_set.FiniteImage.At(z, K),
				finite_set.FiniteDiff.At(I, K)))
		inside := arg.Have(
			"every position is a site of M",
			"S ⊆ M",
			BySets(
				SDef,
				marks,
				others,
				metric_space.BetweenStartIn,
				metric_space.BetweenEndIn,
				metric_space.BetweenPointIn))
		positions := arg.Conjuncts(
			arg.Have(
				"S holds every position",
				"(∀i:num. i ∈ I ∧ i ∉ K ⇒ x(i) ∈ S) ∧ (∀i:num. i ∈ K ⇒ a(i) ∈ S ∧ b(i) ∈ S ∧ z(i) ∈ S)",
				BySets(SDef)),
			"the unmarked indices sit in S",
			"and so do the three positions of each mark")
		marksInS := arg.Have(
			"each mark's ends and fractions, its positions in S",
			Statement{
				Binders:    "∀i:num.",
				Hypotheses: []string{"i ∈ K"},
				Conclusion: "a(i) ∈ S ∧ " +
					"b(i) ∈ S ∧ " +
					"z(i) ∈ S ∧ " +
					"&0 ≤ t(i) ∧ " +
					"t(i) ≤ &1 ∧ " +
					"price_distance(R, H, a(i), z(i)) = t(i) * price_distance(R, H, a(i), b(i)) ∧ " +
					"price_distance(R, H, z(i), b(i)) = (&1 - t(i)) * price_distance(R, H, a(i), b(i))",
			},
			By(arg.Unfolded(marks, metric_space.MetricBetweenDef), positions[1]))

		arg.Cases(arg.TermAs[Bool]("∃e f:B. e ∈ S ∧ f ∈ S ∧ e ≠ f"))
		arg.When(
			"S has two distinct sites: at every budget the gap h − m is at "+
				"most 2^(−k) times the windows, and the budgets tend to infinity",
			func(c *Argument, twoSites Fact) {
				_, FDef := c.LetAs[Real](
					"F", "Σ_{i∈K} &2 * price_distance(R, H, a(i), b(i)) * log(&(card(T.labels(i)))) / log(&2)")
				_, GDef := c.LetAs[Real]("G", "Σ_{i∈K} &2 * price_distance(R, H, a(i), b(i)) * log(&3) / log(&2)")
				gaps := c.Have(
					"at every budget k the gap is at most 2^(−k)·F",
					"∀k:num. h - m ≤ F * real_inv(&2) ^ k",
					Derive(func(d *Argument) {
						k := d.FixAs[Nat]("k")
						bounded := d.Have(
							"at every power n, n times the excess of the gap over "+
								"2^(−k)·F is at most the slack G and the k bits per mark",
							Statement{
								Binders:    "∀n:num.",
								Hypotheses: []string{"1 ≤ n"},
								Conclusion: "&n * (h - m - F * real_inv(&2) ^ k) ≤ G + &k * &(card(K)) * price_diversity(R, H, S)",
							},
							Derive(func(e *Argument) {
								n := e.FixAs[Nat]("n")
								atLeastOne := e.Assume()
								e.Show(
									"at the power n, n·h is at most n·(m + 2^(−k)·F) plus G and k bits of S per mark",
									ByArith(
										hDef,
										mDef,
										FDef,
										GDef,
										prices,
										finiteS,
										inside,
										twoSites,
										onT,
										nonzero,
										marked,
										positions[0],
										marksInS,
										nonnegative,
										total,
										marginals,
										atLeastOne,
										At(Read(jointConvexityAtPower, R), M, H, S, I, K, T, x, a, b, z, t, μ, n, k)))
							}))
						d.Show(
							"so the excess is not positive, by the Archimedean property",
							ByArith(
								bounded,
								real_archimedean.NonposOfBoundedMultiples.At(
									d.TermAs[Real]("h - m - F * real_inv(&2) ^ k"),
									d.TermAs[Real]("G + &k * &(card(K)) * price_diversity(R, H, S)"))))
					}))
				ratio := c.Have(
					"1/2 is below 1 in size",
					"|real_inv(&2)| < &1",
					ByArith())
				vanishing := c.Have(
					"the powers of 1/2 tend to 0, and so do their multiples by F",
					"(λk:num. F * real_inv(&2) ^ k) ⟶ F * &0",
					By(ratio, real_sequences.PowerTendsToZero, real_sequences.LimitScale))
				limit := c.Have(
					"a bound below every term of a convergent sequence bounds its limit",
					"h - m ≤ F * &0",
					By(vanishing, gaps, real_sequences.BoundLessEqLimit))
				c.Show(
					"so the gap is at most 0",
					ByArith(limit))
			})
		arg.Otherwise(
			"S has at most one site: each mark's ends sit at z, "+
				"and every endpoint configuration places T as z does",
			func(c *Argument, oneSite Fact) {
				coincide := c.Have(
					"each mark's three positions are sites of S, hence one",
					"∀i:num. i ∈ K ⇒ a(i) = z(i) ∧ b(i) = z(i)",
					By(oneSite, positions[1]))
				same := c.Have(
					"so every endpoint configuration places the indices as z does",
					"∀X:set(num). «place»(X) = (λi:num. COND(i ∈ K, z(i), x(i)))",
					By(coincide))
				flat := c.Have(
					"and the mean is the mean of the constant h",
					"m = Σ_{X∈{X:set(num) | X ⊆ K}} μ(X) * h",
					By(mDef, hDef, same))
				c.Show(
					"the law's masses sum to 1",
					ByArith(
						flat,
						total,
						real_sum.ScalarRight.At(h, μ, c.TermAs[Set[Set[Nat]]]("{X:set(num) | X ⊆ K}"))))
			})
	}),
})}

// CommonFractionConvexity — moving every marked index of a nonzero tensor over an integral domain
// the same fraction t of the way along its geodesic puts the price at most at the combination of the
// endpoint prices with weights 1 − t and t: joint convexity at the law that puts weight 1 − t on the
// corner moving no index and t on the corner moving all of them.
var CommonFractionConvexity = commonFractionConvexityThm{family.Add(registry.ProofEntry{
	Name: "CommonFractionConvexity",
	Key:  "prop_e4a4cdb4b4e5fbaa",
	Build: family.Theorem(Statement{
		Binders: "∀R:integral_domain_on(A). " +
			"∀M:set(B). " +
			"∀H:(site_tensor(A, B) → real). " +
			"∀I:set(num). " +
			"∀T:site_tensor(A, num). " +
			"∀x y z:(num → B). " +
			"∀t:real.",
		Hypotheses: []string{
			"spectral_prices(R, M, H)",
			"site_tensor_on(R, I, T)",
			"site_nonzero(R, T)",
			"&0 ≤ t",
			"t ≤ &1",
			"∀i:num. " +
				"    i ∈ I ⇒ " +
				"    x(i) ∈ M ∧ " +
				"    y(i) ∈ M ∧ " +
				"    z(i) ∈ M ∧ " +
				"    price_distance(R, H, x(i), z(i)) = t * price_distance(R, H, x(i), y(i)) ∧ " +
				"    price_distance(R, H, z(i), y(i)) = (&1 - t) * price_distance(R, H, x(i), y(i))",
		},
		Conclusion: "H(site_group(R, T, z)) ≤ " +
			"(&1 - t) * H(site_group(R, T, x)) + t * H(site_group(R, T, y))",
		Abbrev: Abbrev{
			{Name: "price", Text: "λu:(num → B). H(site_group(R, T, u))"},
			{Name: "moved", Text: "λJ:set(num). λp q:(num → B). λi:num. COND(i ∈ J, q(i), p(i))"},
			{Name: "corners", Text: "{X:set(num) | X ⊆ I}"},
			{Name: "weight", Text: "λX:set(num). COND(X = ∅, &1 - t, COND(X = I, t, &0))"},
			{Name: "corner", Text: "λX:set(num). λj:num. COND(j ∈ I, COND(j ∈ X, y(j), x(j)), x(j))"},
		},
	}, func(
		a *Argument,
		R integral_domain.IntegralDomainFact[on.R],
		M *Expr[Set[B]],
		H *Arrow[SiteTensor[A, B], Real],
		I *Expr[Set[Nat]],
		T *Expr[SiteTensor[A, Nat]],
		x, y, z *Arrow[Nat, B],
		t *Expr[Real],
		prices, onT, nonzero, tNonneg, tAtMostOne, geodesics Fact,
	) {
		ringOps := a.TermAs[module_record.RingOps[A]]("R")
		outside := a.Have(
			"labels outside I are trivial",
			"∀i:num. i ∉ I ⇒ T.labels(i) = {λk:num. 0}",
			By(onT, site_tensor.OnOutside))
		active := a.Unless(
			a.TermAs[Bool]("I = ∅"),
			"with no marked index all three groupings agree",
			Given(func(b *Argument, empty Fact) {
				sameY := b.Have(
					"the second endpoint groups the same tensor",
					"site_group(R, T, y) = site_group(R, T, x)",
					By(
						Normalized,
						outside,
						empty,
						set_basic.NotInEmpty,
						index_placement.GroupCongruence.At(ringOps, I, T, y, x)))
				sameZ := b.Have(
					"the intermediate placement also gives that tensor",
					"site_group(R, T, z) = site_group(R, T, x)",
					By(
						Normalized,
						outside,
						empty,
						set_basic.NotInEmpty,
						index_placement.GroupCongruence.At(ringOps, I, T, z, x)))
				b.Show(
					"the two weights add to one",
					ByArith(sameY, sameZ))
			}))
		nonnegative := a.Have(
			"the weights on the two endpoint corners are nonnegative",
			"∀X:set(num). X ⊆ I ⇒ &0 ≤ «weight»(X)",
			ByArith(tNonneg, tAtMostOne))
		between := a.Have(
			"each marked index is at the common fraction of its geodesic",
			"∀i:num. i ∈ I ⇒ metric_between(M, price_distance(R, H), x(i), y(i), t, z(i))",
			Derive(func(b *Argument) {
				i := b.FixAs[Nat]("i")
				b.Show(
					"read the distance equalities for i",
					By(tNonneg, tAtMostOne, geodesics.At(i), metric_space.MetricBetweenDef))
			}))
		atomsIn := a.Have(
			"the two endpoint corners are subsets of I",
			"{∅⟨A:num⟩, I} ⊆ «corners»",
			BySets())
		mean := a.Have(
			"integrating over the corners averages the two endpoint values",
			"∀f:(set(num) → real). (Σ_{X∈«corners»} «weight»(X) * f(X)) = (&1 - t) * f(∅) + t * f(I)",
			Derive(func(b *Argument) {
				b.FixAs[Fun[Set[Nat], Real]]("f")
				off := b.Have(
					"every other corner contributes zero",
					"∀X:set(num). X ∈ «corners» ∧ X ∉ {∅⟨A:num⟩, I} ⇒ «weight»(X) * f(X) = &0",
					BySets(real_ring.MulLeftZero))
				restrict := b.Have(
					"retain only the two endpoint corners",
					"(Σ_{X∈{∅⟨A:num⟩, I}} «weight»(X) * f(X)) = Σ_{X∈«corners»} «weight»(X) * f(X)",
					By(
						atomsIn,
						off,
						real_sum.Superset.At(
							b.TermAs[Set[Set[Nat]]]("{∅⟨A:num⟩, I}"), b.TermAs[Set[Set[Nat]]]("«corners»"),
							b.TermAs[Fun[Set[Nat], Real]]("λX:set(num). «weight»(X) * f(X)"))))
				distinct := b.Have(
					"the two corners are distinct",
					"∅⟨A:num⟩ ≠ I",
					By(active))
				b.Show(
					"the empty corner has weight one minus t and the full corner has weight t",
					restrict.RwRev(),
					Simp(
						Fwd(real_sum.Clauses),
						Fwd(finite_set.FiniteSing),
						Fwd(finite_set.FiniteRules),
						Fwd(set_basic.InSing),
						Fwd(set_basic.NotInEmpty)),
					ByArith(distinct))
			}))
		mass := a.Have(
			"the weights sum to one",
			"(Σ_{X∈«corners»} «weight»(X)) = &1",
			ByArith(mean.At(a.TermAs[Fun[Set[Nat], Real]]("λX:set(num). &1")), real_ring.MulRightId))
		marginals := a.Have(
			"each marked index lies in corners of total weight t",
			"∀i:num. i ∈ I ⇒ (Σ_{X∈{X:set(num) | X ⊆ I ∧ i ∈ X}} «weight»(X)) = t",
			Derive(func(b *Argument) {
				b.FixAs[Nat]("i")
				inI := b.Assume()
				full := b.Have(
					"the full corner contains i",
					"{I} ⊆ {X:set(num) | X ⊆ I ∧ i ∈ X}",
					BySets(inI))
				off := b.Have(
					"among the corners containing i only I can carry weight",
					"∀X:set(num). X ∈ {X:set(num) | X ⊆ I ∧ i ∈ X} ∧ X ∉ {I} ⇒ «weight»(X) = &0",
					BySets())
				restrict := b.Have(
					"the marginal sum reduces to the full corner alone",
					"(Σ_{X∈{I}} «weight»(X)) = Σ_{X∈{X:set(num) | X ⊆ I ∧ i ∈ X}} «weight»(X)",
					By(
						full,
						off,
						real_sum.Superset.At(
							b.TermAs[Set[Set[Nat]]]("{I}"),
							b.TermAs[Set[Set[Nat]]]("{X:set(num) | X ⊆ I ∧ i ∈ X}"),
							b.TermAs[Fun[Set[Nat], Real]]("«weight»"))))
				b.Show(
					"that corner has weight t",
					restrict.RwRev(),
					Simp(Fwd(real_sum.Clauses), Fwd(finite_set.FiniteRules), Fwd(set_basic.NotInEmpty)),
					ByArith(active))
			}))
		// Joint convexity is applied with K = I, every index marked, and x serving as both the
		// rest placement and the first endpoint, so its hypothesis on the unmarked indices is vacuous.
		unmarked := a.Have(
			"no index of I is unmarked",
			"∀i:num. i ∈ I ∧ i ∉ I ⇒ x(i) ∈ M",
			BySets())
		atMid := a.TermAs[Fun[Nat, B]]("«moved»(I, x, z)")
		convex := a.Have(
			"with every index of I marked, joint convexity bounds the intermediate price by the corner mean",
			"«price»(«moved»(I, x, z)) ≤ Σ_{X∈«corners»} «weight»(X) * «price»(«corner»(X))",
			By(
				prices,
				onT,
				nonzero,
				site_tensor.SiteNonzeroDef,
				set_order.SubsetRefl.At(I),
				unmarked,
				between,
				nonnegative,
				mass,
				marginals,
				PlacementJointConvexity.Read(R).At(M, H, I, I, T, x, x, y, z,
					a.TermAs[Fun[Nat, Real]]("λi:num. t"), a.TermAs[Fun[Set[Nat], Real]]("«weight»"))))
		sameZ := a.Have(
			"on every index of I the common interpolation is z",
			"site_group(R, T, «moved»(I, x, z)) = site_group(R, T, z)",
			By(outside, index_placement.GroupCongruence.At(ringOps, I, T, atMid, z)))
		sameX := a.Have(
			"the empty corner puts every index at its first endpoint",
			"site_group(R, T, «corner»(∅)) = site_group(R, T, x)",
			Simp(Fwd(set_basic.NotInEmpty)),
			Basic())
		sameY := a.Have(
			"the full corner puts every index at its second endpoint",
			"site_group(R, T, «corner»(I)) = site_group(R, T, y)",
			By(
				outside,
				index_placement.GroupCongruence.At(ringOps, I, T, a.TermAs[Fun[Nat, B]]("«corner»(I)"), y)))
		a.Show(
			"the corner mean is the required convex combination",
			ByArith(
				convex,
				sameX,
				sameY,
				sameZ,
				mean.At(
					a.TermAs[Fun[Set[Nat], Real]]("λX:set(num). «price»(«corner»(X))"))))
	}),
})}

// PriceBusemannConvexity — with z between a and b and w between c and e, at the same fraction t of the way, the distance from z to w is at most (1 − t) times the distance from a to c plus t times the distance from b to e.
//
// Where M has two distinct sites, take a wire with two labels between the
// indices 0 and 1, its end 0 travelling from a through z to b and its end 1
// from c through w to e, and move the two ends together: under the law with
// mass 1 − t on ∅ and t on {0, 1}, each end reaches its second end with mass
// t, so joint convexity bounds the wire's price at (z, w) by 1 − t times its
// price at (a, c) plus t times its price at (b, e). A wire with two labels
// costs the distance between the sites of its ends. Where M has at most one
// site, the points coincide and every distance is 0.
var PriceBusemannConvexity = priceBusemannConvexityThm{family.Add(registry.ProofEntry{
	Name: "PriceBusemannConvexity",
	Key:  "prop_bdddfeb6e3d6eeff",
	Build: family.Theorem(Statement{
		Binders: "∀R:integral_domain_on(A). " +
			"∀M:set(B). " +
			"∀H:(site_tensor(A, B) → real). " +
			"∀a b c e z w:B. " +
			"∀t:real.",
		Hypotheses: []string{
			"spectral_prices(R, M, H)",
			"metric_between(M, price_distance(R, H), a, b, t, z)",
			"metric_between(M, price_distance(R, H), c, e, t, w)",
		},
		Conclusion: "price_distance(R, H, z, w) ≤ " +
			"(&1 - t) * price_distance(R, H, a, c) + t * price_distance(R, H, b, e)",
		Abbrev: Abbrev{
			// The wire carrying two labels between the indices 0 and 1.
			{Name: "wire", Text: "site_diagonal(R, {0, 1}, number_labels(2))"},
			// The positions of the wire's ends 0 and 1 on their geodesics: from a
			// and c, to b and e, via z and w.
			{Name: "from", Text: "λi:num. COND(i = 0, a, c)"},
			{Name: "to", Text: "λi:num. COND(i = 0, b, e)"},
			{Name: "via", Text: "λi:num. COND(i = 0, z, w)"},
			// The wire's ends placed by a set X of them: an end in X where its
			// geodesic goes to, the other where it comes from; the filler a places
			// no index, both indices of the wire being marks.
			{Name: "placed", Text: "λX:set(num). λi:num. COND(i ∈ {0, 1}, COND(i ∈ X, «to»(i), «from»(i)), a)"},
		},
	}, func(
		arg *Argument,
		R integral_domain.IntegralDomainFact[on.R],
		M *Expr[Set[B]],
		H *Arrow[site_tensor.SiteTensor[A, B], Real],
		a, b, c, e, z, w *Expr[B],
		t *Expr[Real],
		prices, zBetween, wBetween Fact,
	) {
		aIn, bIn, zIn :=
			metric_space.BetweenStartIn.Read(zBetween),
			metric_space.BetweenEndIn.Read(zBetween),
			metric_space.BetweenPointIn.Read(zBetween)
		cIn, eIn, wIn :=
			metric_space.BetweenStartIn.Read(wBetween),
			metric_space.BetweenEndIn.Read(wBetween),
			metric_space.BetweenPointIn.Read(wBetween)
		arg.Cases(arg.TermAs[Bool]("∃u v:B. u ∈ M ∧ v ∈ M ∧ u ≠ v"))
		arg.When(
			"M has two distinct sites: joint convexity for a "+
				"wire whose two ends travel the two geodesics together",
			func(g *Argument, twoSites Fact) {
				ring := integral_domain.Ring.Read(R)
				ringOps := g.TermAs[module_record.RingOps[A]]("R")
				zero, one, two := g.TermAs[Nat]("0"), g.TermAs[Nat]("1"), g.TermAs[Nat]("2")
				marks := g.TermAs[Set[Nat]]("{0, 1}")
				labels := g.TermAs[Set[Fun[Nat, Nat]]]("number_labels(2)")

				nontrivial := g.Have(
					"spectral prices on two distinct sites are prices over a nonzero ring",
					"R.one ≠ R.zero",
					By(prices, twoSites, Read(spectral_prices.PriceRingNonzero, ring).At(M, H)))
				twoLabels := g.Have(
					"the numbers below 2, read as labels, are two labels",
					"finite(number_labels(2)) ∧ number_labels(2) ≠ ∅ ∧ card(number_labels(2)) = 2",
					ByArith(At(site_tensor.NumberLabelsCard, two), cardinality.CardEqZero.At(labels)))
				tensor := g.Have(
					"the wire is a tensor on its two ends, not zero over a nonzero ring",
					"site_tensor_on(R, {0, 1}, «wire») ∧ site_nonzero(R, «wire»)",
					By(
						nontrivial,
						twoLabels,
						finite_set.FiniteInsert.At(zero, g.TermAs[Set[Nat]]("{1}")),
						finite_set.FiniteSing.At(one),
						set_order.SubsetRefl.At(marks),
						Read(site_tensor.DiagonalOn, ring).At(marks, marks, labels),
						At(site_tensor.DiagonalNonzero, ringOps, marks, labels)))
				wirePrice := g.Have(
					"placed with its ends at two sites of M, the wire costs their distance times log₂ 2, which is 1",
					Statement{
						Binders: "∀p:(num → B).",
						Hypotheses: []string{
							"p(0) ∈ M",
							"p(1) ∈ M",
						},
						Conclusion: "H(site_group(R, «wire», p)) = price_distance(R, H, p(0), p(1))",
					},
					Derive(func(d *Argument) {
						p := d.FixAs[Fun[Nat, B]]("p")
						atSites := d.Assume()
						d.Show(
							"its price is the distance times log 2 over log 2, and log 2 is positive",
							ByArith(
								prices,
								twoSites,
								atSites,
								twoLabels,
								real_exp_log.LogPos.At(d.TermAs[Real]("&2")),
								Read(placed_networks.PlacedWirePrice, ring).At(M, H, zero, one, labels, p)))
					}))

				μ, μDef := g.LetAs[Fun[Set[Nat], Real]](
					"μ", "λX:set(num). COND(0 ∈ X ∧ 1 ∈ X, t, COND(0 ∉ X ∧ 1 ∉ X, &1 - t, &0))")
				masses := g.Have(
					"μ puts 1 − t on ∅ and t on {0, 1}, the two ends moving together, and nothing on {0} or {1}",
					"μ(∅) = &1 - t ∧ μ({0}) = &0 ∧ μ({1}) = &0 ∧ μ({0, 1}) = t",
					μDef.Rw(),
					Simp(Fwd(set_basic.InInsert), Fwd(set_basic.NotInEmpty)),
					ByArith())
				nonnegative := g.Have(
					"μ is a law: its masses are not negative",
					"∀X:set(num). X ⊆ {0, 1} ⇒ &0 ≤ μ(X)",
					ByArith(
						μDef,
						metric_space.BetweenFractionNonneg.Read(zBetween),
						metric_space.BetweenFractionAtMostOne.Read(zBetween)))
				total := g.Have(
					"and they sum to 1",
					"Σ_{X∈{X:set(num) | X ⊆ {0, 1}}} μ(X) = &1",
					ByArith(masses, real_sum.SubsetsSumPair.At(zero, one, μ)))
				marginals := g.Have(
					"each end is at its second end with mass t, that of {0, 1}",
					"∀i:num. i ∈ {0, 1} ⇒ Σ_{X∈{X:set(num) | X ⊆ {0, 1} ∧ i ∈ X}} μ(X) = t",
					Derive(func(d *Argument) {
						i := d.FixAs[Nat]("i")
						mark := d.Assume()
						d.Show(
							"of the four subsets of {0, 1}, the ones holding i are {i} and {0, 1}",
							ByArith(
								mark,
								masses,
								set_basic.NotInEmpty.At(i),
								real_sum.Restrict.At(
									d.TermAs[Set[Set[Nat]]]("{X:set(num) | X ⊆ {0, 1}}"),
									d.TermAs[Set[Set[Nat]]]("λX:set(num). i ∈ X"),
									μ),
								At(
									real_sum.SubsetsSumPair,
									zero,
									one,
									d.TermAs[Fun[Set[Nat], Real]]("λX:set(num). COND(i ∈ X, μ(X), &0)"))))
					}))
				geodesics := g.Have(
					"the end 0 travels from a through z to b, and the "+
						"end 1 from c through w to e, both at the fraction t",
					"∀i:num. i ∈ {0, 1} ⇒ metric_between(M, price_distance(R, H), «from»(i), «to»(i), t, «via»(i))",
					By(zBetween, wBetween))
				joint := g.Have(
					"joint convexity: the wire at (z, w) costs at most the "+
						"mean under μ of its prices at the ends' configurations",
					"H(site_group(R, «wire», λi:num. COND(i ∈ {0, 1}, «via»(i), a))) ≤ "+
						"Σ_{X∈{X:set(num) | X ⊆ {0, 1}}} μ(X) * H(site_group(R, «wire», «placed»(X)))",
					By(
						prices,
						tensor,
						geodesics,
						aIn,
						nonnegative,
						total,
						marginals,
						set_order.SubsetRefl.At(marks),
						At(
							Read(PlacementJointConvexity, R),
							M,
							H,
							marks,
							marks,
							g.TermAs[site_tensor.SiteTensor[A, Nat]]("«wire»"),
							// The unmarked indices at a: there are none, both ends of the wire being marks.
							g.TermAs[Fun[Nat, B]]("λi:num. a"),
							g.TermAs[Fun[Nat, B]]("«from»"),
							g.TermAs[Fun[Nat, B]]("«to»"),
							g.TermAs[Fun[Nat, B]]("«via»"),
							g.TermAs[Fun[Nat, Real]]("λi:num. t"),
							μ)))
				marked := g.Have(
					"0 and 1 are the marks, and ∅ holds neither",
					"0 ∈ {0, 1} ∧ 1 ∈ {0, 1} ∧ 0 ∉ ∅ ∧ 1 ∉ ∅",
					BySets())
				placements := g.Have(
					"at (z, w), at (a, c) and at (b, e) the wire costs the distance between its ends",
					"H(site_group(R, «wire», λi:num. COND(i ∈ {0, 1}, «via»(i), a))) = price_distance(R, H, z, w) ∧ "+
						"H(site_group(R, «wire», «placed»(∅))) = price_distance(R, H, a, c) ∧ "+
						"H(site_group(R, «wire», «placed»({0, 1}))) = price_distance(R, H, b, e)",
					ByArith(
						marked,
						aIn,
						bIn,
						cIn,
						eIn,
						wIn,
						zIn,
						wirePrice.At(g.TermAs[Fun[Nat, B]]("λi:num. COND(i ∈ {0, 1}, «via»(i), a)")),
						wirePrice.At(g.TermAs[Fun[Nat, B]]("«placed»(∅)")),
						wirePrice.At(g.TermAs[Fun[Nat, B]]("«placed»({0, 1})"))))
				g.Show(
					"μ weighs only the configurations ∅ and {0, 1}, with 1 − t and t",
					ByArith(
						joint,
						masses,
						At(
							real_sum.SubsetsSumPair,
							zero,
							one,
							g.TermAs[Fun[Set[Nat], Real]]("λX:set(num). μ(X) * H(site_group(R, «wire», «placed»(X)))")),
						placements))
			})
		arg.Otherwise(
			"M has at most one site: the points coincide, and every distance in the bound is 0",
			func(g *Argument, oneSite Fact) {
				coincide := g.Have(
					"w and z are sites of M, hence one site; so are c and a, and e and b",
					"w = z ∧ c = a ∧ e = b",
					By(oneSite, aIn, bIn, cIn, eIn, wIn, zIn))
				metric := spectral_prices.PriceMetric.Read(prices)
				vanish := g.Have(
					"so each of the three distances is that of a site from itself, which is 0",
					"price_distance(R, H, z, w) = &0 ∧ "+
						"price_distance(R, H, a, c) = &0 ∧ "+
						"price_distance(R, H, b, e) = &0",
					By(
						Normalized,
						coincide,
						aIn,
						bIn,
						zIn,
						At(metric_space.DistSelf.Read(metric), z),
						At(metric_space.DistSelf.Read(metric), a),
						At(metric_space.DistSelf.Read(metric), b)))
				g.Show(
					"and the bound reads 0 ≤ 0",
					ByArith(vanish))
			})
	}),
})}
