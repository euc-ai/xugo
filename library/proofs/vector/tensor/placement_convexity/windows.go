// windows.go — the tables of the split tree, and the induction on the splits.

package placement_convexity

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/integral_domain"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_monus"
	"github.com/euc-ai/xugo/library/proofs/real/real_exp_log"
	"github.com/euc-ai/xugo/library/proofs/real/real_order_ring"
	"github.com/euc-ai/xugo/library/proofs/real/real_pow"
	"github.com/euc-ai/xugo/library/proofs/real/tower/real_construction"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_algebra"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/topology/metric_space"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/index_convexity"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/index_placement"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/placed_networks"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/spectral_prices"
	"github.com/euc-ai/xugo/library/registry"
)

// toggledMin — a table lowered at each configuration to its min with itself at
// the configuration with the mark i toggled, shifted by u where i is present
// and by v where it is absent, keeps the window of every other mark. Along a
// mark j other than i, X and insert(j, X) lie on the same side of i, and
// toggling i commutes with adding j, so both ends of j's difference are mins of
// N at two configurations whose difference along j lies in j's window; a min
// moves between the moves of its arguments.
var toggledMin = toggledMinThm{family.Add(registry.ProofEntry{
	Name: "toggledMin",
	Key:  "prop_4c2f267fca915266",
	Build: family.Theorem(Statement{
		Binders: "∀K:set(num). " +
			"∀N:(set(num) → real). " +
			"∀lo wd:(num → real). " +
			"∀i:num. " +
			"∀u v:real. " +
			"∀j:num. " +
			"∀X:set(num).",
		Hypotheses: []string{
			"i ∈ K",
			"∀k:num. ∀Y:set(num). k ∈ K ∧ k ≠ i ∧ Y ⊆ K ∧ k ∉ Y ⇒ «windowed»(N, k, Y)",
			"j ∈ K",
			"j ≠ i",
			"X ⊆ K",
			"j ∉ X",
		},
		Conclusion: "«windowed»(«toggledMin», j, X)",
		Abbrev: Abbrev{
			{Name: "toggledMin", Text: "λX:set(num). " +
				"    COND(i ∈ X, min(N(X), N(X ∖ {i}) + u), min(N(X), N(insert(i, X)) + v))"},
		},
	},
		func(
			a *Argument,
			K *Expr[Set[Nat]],
			N *Arrow[Set[Nat], Real],
			lo, wd *Arrow[Nat, Real],
			i *Expr[Nat],
			u, v *Expr[Real],
			iInK, windows Fact,
		) {
			j := a.FixAs[Nat]("j")
			X := a.FixAs[Set[Nat]]("X")
			given := a.Assume()
			a.Cases(a.TermAs[Bool]("i ∈ X"))
			a.When(
				"X holds i, and so does insert(j, X): both ends compare N with N at X ∖ {i} plus u",
				func(b *Argument, iInX Fact) {
					removed := b.Have(
						"removing i from X keeps it in K and j out of it, and commutes with adding j",
						"X ∖ {i} ⊆ K ∧ j ∉ X ∖ {i} ∧ insert(j, X) ∖ {i} = insert(j, X ∖ {i})",
						BySets(given))
					without := b.Have(
						"j's window at X ∖ {i}, read at insert(j, X) ∖ {i}",
						"lo(j) ≤ N(X ∖ {i}) - N(insert(j, X) ∖ {i}) ∧ N(X ∖ {i}) - N(insert(j, X) ∖ {i}) ≤ lo(j) + wd(j)",
						By(Normalized, windows.At(j, b.TermAs[Set[Nat]]("X ∖ {i}")), removed, given))
					b.Show(
						"a min moves between the moves of its arguments, both in j's window at X and at X ∖ {i}",
						ByArith(iInX, windows.At(j, X), given, without, set_basic.InInsert.At(X, j, i)))
				})
			a.Otherwise(
				"X misses i, and so does insert(j, X): both ends compare N with N at insert(i, ·) plus v",
				func(b *Argument, iOutX Fact) {
					added := b.Have(
						"adding i to X keeps it in K and j out of it, and commutes with adding j",
						"insert(i, X) ⊆ K ∧ j ∉ insert(i, X) ∧ insert(i, insert(j, X)) = insert(j, insert(i, X))",
						BySets(given, iInK))
					with := b.Have(
						"j's window at insert(i, X), read at insert(i, insert(j, X))",
						"lo(j) ≤ N(insert(i, X)) - N(insert(i, insert(j, X))) ∧ "+
							"N(insert(i, X)) - N(insert(i, insert(j, X))) ≤ lo(j) + wd(j)",
						By(Normalized, windows.At(j, b.TermAs[Set[Nat]]("insert(i, X)")), added, given))
					b.Show(
						"a min moves between the moves of its arguments, both in j's window at X and at insert(i, X)",
						ByArith(iOutX, windows.At(j, X), given, with, set_basic.InInsert.At(X, j, i)))
				})
		}),
})}

// splitTables — the two cuts of a table along the mark i at c ± η: N capped at
// c + η, lowered where i is absent just enough that its difference along i is
// at most c + η, and N floored at c − η, lowered where i is present just enough
// that it is at least c − η. Both lie below N. Each is N on one side of i and
// toggledMin of N on the other, shifted by c + η where i is absent and by
// η − c where it is present, so it keeps the window of every other mark.
var splitTables = splitTablesThm{family.Add(registry.ProofEntry{
	Name: "splitTables",
	Key:  "prop_ed392f1aaa932b18",
	Build: family.Theorem(Statement{
		Binders: "∀K:set(num). ∀N:(set(num) → real). ∀lo wd:(num → real). ∀i:num. ∀c η:real.",
		Hypotheses: []string{
			"i ∈ K",
			"∀j:num. ∀X:set(num). j ∈ K ∧ j ≠ i ∧ X ⊆ K ∧ j ∉ X ⇒ «windowed»(N, j, X)",
		},
		Conclusion: "(∀X:set(num). " +
			"    X ⊆ K ⇒ «capped»(N, c + η, X) ≤ N(X) ∧ «floored»(N, c - η, X) ≤ N(X)) ∧ " +
			"(∀j:num. ∀X:set(num). " +
			"    j ∈ K ∧ j ≠ i ∧ X ⊆ K ∧ j ∉ X ⇒ " +
			"    «windowed»(«capped»(N, c + η), j, X) ∧ «windowed»(«floored»(N, c - η), j, X)) ∧ " +
			"(∀X:set(num). " +
			"    X ⊆ K ∧ i ∉ X ⇒ " +
			"    «capped»(N, c + η, X) - «capped»(N, c + η, insert(i, X)) = " +
			"    min(N(X) - N(insert(i, X)), c + η) ∧ " +
			"    «floored»(N, c - η, X) - «floored»(N, c - η, insert(i, X)) = " +
			"    max(N(X) - N(insert(i, X)), c - η))",
	},
		func(
			a *Argument,
			K *Expr[Set[Nat]],
			N *Arrow[Set[Nat], Real],
			lo, wd *Arrow[Nat, Real],
			i *Expr[Nat],
			c, η *Expr[Real],
			iInK, windows Fact,
		) {
			a.Show(
				"the children lie below N, keep the other windows, and cut the differences along i at c ± η",
				SplitConjAll(
					Case(
						"each child lowers one slice of N to a min with N itself, so it stays below N",
						ByArith()),
					Case(
						"along a mark j other than i each child is N or the toggled min of N at both ends",
						Derive(func(b *Argument) {
							j := b.FixAs[Nat]("j")
							X := b.FixAs[Set[Nat]]("X")
							given := b.Assume()
							b.Show(
								"N keeps j's window, and so does the toggled min",
								ByArith(
									iInK,
									windows,
									given,
									windows.At(j, X),
									At(toggledMin, K, N, lo, wd, i, b.TermAs[Real]("η - c"), b.TermAs[Real]("c + η"), j, X),
									set_basic.InInsert.At(X, j, i)))
						})),
					Case(
						"along i the first child's difference is N's capped at c + η, the second's floored at c − η",
						Derive(func(b *Argument) {
							X := b.FixAs[Set[Nat]]("X")
							given := b.Assume()
							restored := b.Have(
								"removing i from insert(i, X) gives X back, as X misses i",
								"insert(i, X) ∖ {i} = X",
								BySets(given))
							b.Show(
								"i is in insert(i, X), so both children there are read off N at insert(i, X) and at X",
								restored.Rw(),
								ByArith(given, set_algebra.InsertContains.At(X, i)))
						})),
				))
		}),
})}

// tightenTable — the tightening of a table along a mark i that moves a price h
// by at most n·D either way: toggledMin of N, shifted by D on both sides. It
// still bounds h, h(X) being within n·D of h at X with i toggled; it lies below
// N, keeps the window of every other mark (toggledMin), and along i carries N's
// difference clamped to [−D, D].
var tightenTable = tightenTableThm{family.Add(registry.ProofEntry{
	Name: "tightenTable",
	Key:  "prop_eecd53dd344fec68",
	Build: family.Theorem(Statement{
		Binders: "∀K:set(num). ∀N h:(set(num) → real). ∀lo wd:(num → real). ∀i n:num. ∀D w:real.",
		Hypotheses: []string{
			"i ∈ K",
			"&0 ≤ D",
			"∀j:num. ∀X:set(num). j ∈ K ∧ j ≠ i ∧ X ⊆ K ∧ j ∉ X ⇒ «windowed»(N, j, X)",
			"∀X:set(num). X ⊆ K ⇒ h(X) ≤ &n * N(X) + w",
			"∀X:set(num). X ⊆ K ∧ i ∉ X ⇒ h(X) ≤ h(insert(i, X)) + &n * D ∧ h(insert(i, X)) ≤ h(X) + &n * D",
		},
		Conclusion: "(∀X:set(num). X ⊆ K ⇒ h(X) ≤ &n * «tightened»(X) + w ∧ «tightened»(X) ≤ N(X)) ∧ " +
			"(∀j:num. ∀X:set(num). j ∈ K ∧ j ≠ i ∧ X ⊆ K ∧ j ∉ X ⇒ «windowed»(«tightened», j, X)) ∧ " +
			"(∀X:set(num). " +
			"    X ⊆ K ∧ i ∉ X ⇒ " +
			"    «tightened»(X) - «tightened»(insert(i, X)) = max(min(N(X) - N(insert(i, X)), D), -D))",
	},
		func(
			a *Argument,
			K *Expr[Set[Nat]],
			N, h *Arrow[Set[Nat], Real],
			lo, wd *Arrow[Nat, Real],
			i, n *Expr[Nat],
			D, w *Expr[Real],
			iInK, nonneg, windows, bound, moves Fact,
		) {
			a.Show(
				"the tightened table bounds h below N, keeps the other windows, and clamps the differences along i",
				SplitConjAll(
					Case(
						"h(X) is within n·D of h at X with i toggled, which the table bounds, so the min bounds h",
						Derive(func(b *Argument) {
							X := b.FixAs[Set[Nat]]("X")
							given := b.Assume()
							b.Cases(b.TermAs[Bool]("i ∈ X"))
							b.When(
								"X holds i: moving i back to its first endpoint costs at most n·D",
								func(d *Argument, iInX Fact) {
									without := d.TermAs[Set[Nat]]("X ∖ {i}")
									removed := d.Have(
										"X ∖ {i} lies in K and misses i, and putting i back gives X",
										"X ∖ {i} ⊆ K ∧ i ∉ X ∖ {i} ∧ insert(i, X ∖ {i}) = X",
										BySets(given, iInX))
									back := d.Have(
										"h(X) is at most h(X ∖ {i}) plus n·D",
										"h(X) ≤ h(X ∖ {i}) + &n * D",
										By(removed, moves.At(without)))
									d.Show(
										"so h(X) is at most n times either argument of the min, plus w",
										ByArith(iInX, removed, back, bound.At(X), bound.At(without), given))
								})
							b.Otherwise(
								"X misses i: moving i to its second endpoint costs at most n·D",
								func(d *Argument, iOutX Fact) {
									with := d.TermAs[Set[Nat]]("insert(i, X)")
									added := d.Have(
										"insert(i, X) lies in K",
										"insert(i, X) ⊆ K",
										BySets(given, iInK))
									d.Show(
										"so h(X) is at most n times either argument of the min, plus w",
										ByArith(iOutX, given, added, moves.At(X), bound.At(X), bound.At(with)))
								})
						})),
					Case(
						"along a mark j other than i it is the toggled min of N, shifted by D on both sides",
						By(iInK, windows, At(toggledMin, K, N, lo, wd, i, D, D))),
					Case(
						"along i the two ends are N(X) against N(X + i) + D and N(X + i) against N(X) + D",
						Derive(func(b *Argument) {
							X := b.FixAs[Set[Nat]]("X")
							given := b.Assume()
							restored := b.Have(
								"removing i from insert(i, X) gives X back, as X misses i",
								"insert(i, X) ∖ {i} = X",
								BySets(given))
							b.Show(
								"the difference of the two mins is N's clamped to [−D, D]",
								restored.Rw(),
								ByArith(given, nonneg, set_algebra.InsertContains.At(X, i)))
						})),
				))
		}),
})}

// halvedWidth — the width a mark carries through its remaining splits: with
// k splits left a window of width w ends at w/2^k, plus 2η(1 − 2^(−k)) for the
// slack η each split adds. Halving the width and adding η spends one split and
// leaves the total unchanged: (1/2)^k = (1/2)·(1/2)^(k − 1), so both sides are
// w/2^k + 2η − 2η/2^k.
var halvedWidth = halvedWidthThm{family.Add(registry.ProofEntry{
	Name: "halvedWidth",
	Key:  "prop_a743e2ee7bd70342",
	Build: family.Theorem(Statement{
		Binders:    "∀w η:real. ∀k:num.",
		Hypotheses: []string{"1 ≤ k"},
		Conclusion: "(w / &2 + η) * real_inv(&2) ^ (k - 1) + &2 * η * (&1 - real_inv(&2) ^ (k - 1)) = " +
			"w * real_inv(&2) ^ k + &2 * η * (&1 - real_inv(&2) ^ k)",
	}, func(a *Argument, w, η *Expr[Real], k *Expr[Nat], spent Fact) {
		power := a.Have(
			"one more halving: (1/2)^k is half of (1/2)^(k − 1)",
			"real_inv(&2) ^ k = real_inv(&2) * real_inv(&2) ^ (k - 1)",
			By(
				spent,
				real_pow.PowAddOne.At(a.TermAs[Real]("real_inv(&2)"), a.TermAs[Nat]("k - 1")),
				nat_monus.SubAddCancel.At(k, a.TermAs[Nat]("1"))))
		a.Show(
			"both sides are w/2^k + 2η − 2η/2^k",
			ByArith(Scaled(w, power), Scaled(η, power)))
	}),
})}

// tableMeanBound — a nonzero tensor whose prices at the endpoint
// configurations of its marks are bounded by n times a table N plus w, where
// N's difference along each mark stays in a window, costs at z at most n
// times the mean of N under any law μ with the marginals t, plus the total
// width, plus w. Moving the marks independently, the price at z is at most the
// mean of the endpoint prices under the product law (IndependentRelocation),
// which is at most n times the product law's mean of N plus w; the product law
// and μ have the same marginals t, so their means of N differ by at most the
// total width (NearAdditiveMean).
var tableMeanBound = tableMeanBoundThm{family.Add(registry.ProofEntry{
	Name: "tableMeanBound",
	Key:  "prop_9a71d28ac529bba0",
	Build: family.Theorem(Statement{
		Binders: "∀R:integral_domain_on(A). " +
			"∀M:set(B). " +
			"∀H:(site_tensor(A, B) → real). " +
			"∀I K:set(num). " +
			"∀W:site_tensor(A, num). " +
			"∀x a b z:(num → B). " +
			"∀t:(num → real). " +
			"∀μ N:(set(num) → real). " +
			"∀lo wd:(num → real). " +
			"∀n:num. " +
			"∀w:real.",
		Hypotheses: []string{
			"spectral_prices(R, M, H)",
			"site_tensor_on(R, I, W)",
			"∃y:(num → num → num). W.coeff(y) ≠ R.zero",
			"K ⊆ I",
			"∀i:num. i ∈ I ∧ i ∉ K ⇒ x(i) ∈ M",
			"∀i:num. i ∈ K ⇒ metric_between(M, price_distance(R, H), a(i), b(i), t(i), z(i))",
			"∀X:set(num). X ⊆ K ⇒ &0 ≤ μ(X)",
			"Σ_{X∈{X:set(num) | X ⊆ K}} μ(X) = &1",
			"∀i:num. i ∈ K ⇒ Σ_{X∈{X:set(num) | X ⊆ K ∧ i ∈ X}} μ(X) = t(i)",
			"∀X:set(num). X ⊆ K ⇒ H(site_group(R, W, «place»(X))) ≤ &n * N(X) + w",
			"∀i:num. ∀X:set(num). i ∈ K ∧ X ⊆ K ∧ i ∉ X ⇒ «windowed»(N, i, X)",
		},
		Conclusion: "H(site_group(R, W, λi:num. COND(i ∈ K, z(i), x(i)))) ≤ " +
			"&n * (Σ_{X∈{X:set(num) | X ⊆ K}} μ(X) * N(X) + Σ_{i∈K} wd(i)) + w",
	},
		func(
			arg *Argument,
			R integral_domain.IntegralDomainFact[on.R],
			M *Expr[Set[B]],
			H *Arrow[site_tensor.SiteTensor[A, B], Real],
			I, K *Expr[Set[Nat]],
			W *Expr[site_tensor.SiteTensor[A, Nat]],
			x, a, b, z *Arrow[Nat, B],
			t *Arrow[Nat, Real],
			μ, N *Arrow[Set[Nat], Real],
			lo, wd *Arrow[Nat, Real],
			n *Expr[Nat],
			w *Expr[Real],
			prices, onI, nonzero, inside, offMarks, marks, μNonneg, μMass, μMarginals, bound, windows Fact,
		) {
			finiteK := arg.Have(
				"K is finite, lying inside the finite I",
				"finite(K)",
				By(inside, site_tensor.OnFinite.Read(onI), finite_set.FiniteSubset.At(K, I)))
			probabilities := arg.Have(
				"each t(j) is a probability",
				"∀j:num. j ∈ K ⇒ &0 ≤ t(j) ∧ t(j) ≤ &1",
				By(arg.Unfolded(marks, metric_space.MetricBetweenDef)))
			product := arg.Conjuncts(
				GroupPremises(finiteK, probabilities, At(ProductLawMarginals, K, t)),
				"the product law is nonnegative",
				"it has mass one",
				"it puts the mass t(i) on the configurations holding i")
			relocated := arg.Have(
				"moving the marks independently, the price at z is "+
					"at most the product law's mean of the endpoint prices",
				"H(site_group(R, W, λi:num. COND(i ∈ K, z(i), x(i)))) ≤ "+
					"Σ_{X∈{X:set(num) | X ⊆ K}} «productLaw»(K, X) * H(site_group(R, W, «place»(X)))",
				By(
					prices,
					onI,
					nonzero,
					inside,
					offMarks,
					marks,
					Read(IndependentRelocation, R).At(M, H, I, K, W, x, a, b, z, t)))
			weighted := arg.Have(
				"weighted by the product law, each endpoint price is at most n times the table plus w",
				Statement{
					Binders: "∀X:set(num).",
					Hypotheses: []string{
						"X ⊆ K",
					},
					Conclusion: "«productLaw»(K, X) * H(site_group(R, W, «place»(X))) ≤ " +
						"&n * («productLaw»(K, X) * N(X)) + w * «productLaw»(K, X)",
				},
				Derive(func(c *Argument) {
					X := c.FixAs[Set[Nat]]("X")
					given := c.Assume()
					c.Show(
						"the weight is nonnegative",
						ByArith(given, bound.At(X), product[0].At(X)))
				}))
			configurations := arg.TermAs[Set[Set[Nat]]]("{X:set(num) | X ⊆ K}")
			tableMean := arg.TermAs[Fun[Set[Nat], Real]]("λX:set(num). «productLaw»(K, X) * N(X)")
			mean := arg.Have(
				"so the product law's mean of the endpoint prices is at most n times its mean of N, plus w",
				"Σ_{X∈{X:set(num) | X ⊆ K}} «productLaw»(K, X) * H(site_group(R, W, «place»(X))) ≤ "+
					"&n * Σ_{X∈{X:set(num) | X ⊆ K}} «productLaw»(K, X) * N(X) + w",
				ByArith(
					finiteK,
					weighted,
					product[1],
					finite_set.FinitePowerset.At(K),
					real_sum.Monotone.At(
						configurations,
						arg.TermAs[Fun[Set[Nat], Real]](
							"λX:set(num). «productLaw»(K, X) * H(site_group(R, W, «place»(X)))"),
						arg.TermAs[Fun[Set[Nat], Real]](
							"λX:set(num). &n * («productLaw»(K, X) * N(X)) + w * «productLaw»(K, X)")),
					real_sum.Add.At(
						arg.TermAs[Fun[Set[Nat], Real]]("λX:set(num). &n * («productLaw»(K, X) * N(X))"),
						arg.TermAs[Fun[Set[Nat], Real]]("λX:set(num). w * «productLaw»(K, X)"),
						configurations),
					real_sum.ScalarLeft.At(arg.TermAs[Real]("&n"), tableMean, configurations),
					real_sum.ScalarLeft.At(w, arg.TermAs[Fun[Set[Nat], Real]]("«productLaw»(K)"), configurations)))
			sameMarginals := arg.Have(
				"the product law has μ's one-point marginals, both being t",
				Statement{
					Binders: "∀i:num.",
					Hypotheses: []string{
						"i ∈ K",
					},
					Conclusion: "Σ_{X∈{X:set(num) | X ⊆ K ∧ i ∈ X}} «productLaw»(K, X) = " +
						"Σ_{X∈{X:set(num) | X ⊆ K ∧ i ∈ X}} μ(X)",
				},
				Derive(func(c *Argument) {
					i := c.FixAs[Nat]("i")
					given := c.Assume()
					c.Show(
						"both are t(i)",
						By(given, product[2].At(i), μMarginals.At(i)))
				}))
			near := arg.Have(
				"two laws with the same marginals give means of N within the total width of its windows",
				"Σ_{X∈{X:set(num) | X ⊆ K}} «productLaw»(K, X) * N(X) ≤ "+
					"Σ_{X∈{X:set(num) | X ⊆ K}} μ(X) * N(X) + Σ_{i∈K} wd(i)",
				By(
					finiteK,
					product[0],
					μNonneg,
					product[1],
					μMass,
					sameMarginals,
					windows,
					At(NearAdditiveMean, K, N, arg.TermAs[Fun[Set[Nat], Real]]("«productLaw»(K)"), μ, lo, wd)))
			arg.Show(
				"n is not negative, so n times the product law's mean of N is at most n times μ's plus the width",
				ByArith(relocated, mean, near, real_order_ring.NumNonneg.At(n)))
		}),
})}

// childTables — the tables of the two terms of a split. A tensor W on I with
// a table N bounding its prices at the endpoint configurations of its marks
// is split at the mark i with the wire of degree l on two fresh indices α and
// β placed at i's endpoints; where the neighbouring binomial coefficients of l
// satisfy the scaled ratio bounds at c ± η, the first term, where it is not
// zero, is bounded by N capped along i at c + η and the second by N floored
// at c − η, each plus w and the wire's length times log₂ binomial(Q, l).
// With i at its second endpoint the first term costs W there plus the wire
// (ExteriorFirstPrice at b), and with i at its first endpoint it costs W there plus
// the wire (ExteriorFirstPriceAtStart) or W with i moved to b plus the longer wire of
// degree l + 1 (ExteriorFirstPrice at a), which the ratio bound at c + η prices at
// most n·(c + η) above the wire of degree l. The second term is the mirror
// image: ExteriorSecondPrice at a, ExteriorSecondPriceAtEnd, and ExteriorSecondPrice at b with the
// wire of degree l − 1, priced by the ratio bound at η − c.
var childTables = childTablesThm{family.Add(registry.ProofEntry{
	Name: "childTables",
	Key:  "prop_f3666d8e8f8f6fe5",
	Build: family.Theorem(Statement{
		Binders: "∀R:integral_domain_on(A). " +
			"∀M:set(B). " +
			"∀H:(site_tensor(A, B) → real). " +
			"∀I K:set(num). " +
			"∀W:site_tensor(A, num). " +
			"∀x a b:(num → B). " +
			"∀N:(set(num) → real). " +
			"∀i α β Q l n:num. " +
			"∀c η w:real.",
		Hypotheses: []string{
			"spectral_prices(R, M, H)",
			"∃e f:B. e ∈ M ∧ f ∈ M ∧ e ≠ f",
			"site_tensor_on(R, I, W)",
			"K ⊆ I",
			"i ∈ K",
			"α ∉ I",
			"β ∉ I",
			"α ≠ β",
			"W.labels(i) = number_labels(Q)",
			"∀j:num. j ∈ I ∧ j ∉ K ⇒ x(j) ∈ M",
			"∀j:num. j ∈ K ⇒ a(j) ∈ M ∧ b(j) ∈ M",
			"x(α) = a(i)",
			"x(β) = b(i)",
			"price_distance(R, H, a(i), b(i)) * " +
				"(log(&(binomial(Q, l + 1))) - log(&(binomial(Q, l)))) / " +
				"log(&2) ≤ " +
				"&n * (c + η)",
			"price_distance(R, H, a(i), b(i)) * " +
				"(log(&(binomial(Q, l - 1))) - log(&(binomial(Q, l)))) / " +
				"log(&2) ≤ " +
				"&n * (η - c)",
			"∀X:set(num). X ⊆ K ⇒ H(site_group(R, W, «place»(X))) ≤ &n * N(X) + w",
		},
		Conclusion: "(∀X:set(num). " +
			"    X ⊆ K ∧ (∃y:(num → num → num). «first»(W, i, α, β, Q, l).coeff(y) ≠ R.zero) ⇒ " +
			"    H(site_group(R, «first»(W, i, α, β, Q, l), «place»(X))) ≤ " +
			"    &n * «capped»(N, c + η, X) + w + «wire») ∧ " +
			"(∀X:set(num). " +
			"    X ⊆ K ∧ (∃y:(num → num → num). «second»(W, i, α, β, Q, l).coeff(y) ≠ R.zero) ⇒ " +
			"    H(site_group(R, «second»(W, i, α, β, Q, l), «place»(X))) ≤ " +
			"    &n * «floored»(N, c - η, X) + w + «wire»)",
		Abbrev: Abbrev{
			// The price of the wire of degree l between i's endpoints.
			{Name: "wire", Text: "price_distance(R, H, a(i), b(i)) * log(&(binomial(Q, l))) / log(&2)"},
		},
	},
		func(
			arg *Argument,
			R integral_domain.IntegralDomainFact[on.R],
			M *Expr[Set[B]],
			H *Arrow[site_tensor.SiteTensor[A, B], Real],
			I, K *Expr[Set[Nat]],
			W *Expr[site_tensor.SiteTensor[A, Nat]],
			x, a, b *Arrow[Nat, B],
			N *Arrow[Set[Nat], Real],
			i, α, β, Q, l, n *Expr[Nat],
			c, η, w *Expr[Real],
			prices, twoSites, onI, inside, iInK, αOut, βOut, apart, iLabels, offMarks, endpoints, xα, xβ, up, down, bound Fact,
		) {
			metric := spectral_prices.PriceMetric.Read(prices)
			ends := arg.Have(
				"the endpoints of i are sites of M",
				"a(i) ∈ M ∧ b(i) ∈ M",
				By(iInK, endpoints.At(i)))
			still := arg.Have(
				"each endpoint of i is at distance zero from itself",
				"price_distance(R, H, a(i), a(i)) = &0 ∧ price_distance(R, H, b(i), b(i)) = &0",
				By(
					ends,
					metric_space.DistSelf.Read(metric).AsFact().At(a.Apply(i)),
					metric_space.DistSelf.Read(metric).AsFact().At(b.Apply(i))))
			split := arg.Have(
				"the data every bound on a term reads: W is a tensor on I whose mark i "+
					"carries the labels below Q, and the wire's ends are fresh and distinct",
				"spectral_prices(R, M, H) ∧ "+
					"(∃e f:B. e ∈ M ∧ f ∈ M ∧ e ≠ f) ∧ "+
					"site_tensor_on(R, I, W) ∧ "+
					"i ∈ I ∧ "+
					"α ∉ I ∧ "+
					"β ∉ I ∧ "+
					"α ≠ β ∧ "+
					"W.labels(i) = number_labels(Q) ∧ "+
					"a(i) ∈ M ∧ "+
					"b(i) ∈ M",
				BySets(prices, twoSites, onI, inside, iInK, αOut, βOut, apart, iLabels, ends))
			sites := arg.Have(
				"at every configuration the indices of W other than i sit at sites of M",
				"∀X:set(num). ∀j:num. j ∈ I ∧ j ≠ i ⇒ «place»(X, j) ∈ M",
				By(endpoints, offMarks))
			unmarked := arg.Have(
				"the wire's ends are no marks",
				"α ∉ K ∧ β ∉ K",
				BySets(αOut, βOut, inside))
			wireEnds := arg.Have(
				"so at every configuration they stay at i's endpoints",
				"∀X:set(num). «place»(X, α) = a(i) ∧ «place»(X, β) = b(i)",
				By(unmarked, xα, xβ))
			toSecond := arg.Have(
				"putting i at its second endpoint is adding i to the configuration",
				"∀X:set(num). (λj:num. COND(j = i, b(i), «place»(X, j))) = «place»(insert(i, X))",
				Derive(func(d *Argument) {
					d.FixAs[Set[Nat]]("X")
					d.Show(
						"index by index",
						Funext(),
						By(iInK, set_basic.InInsert))
				}))
			toFirst := arg.Have(
				"putting i at its first endpoint is removing i from the configuration",
				"∀X:set(num). (λj:num. COND(j = i, a(i), «place»(X, j))) = «place»(X ∖ {i})",
				Derive(func(d *Argument) {
					d.FixAs[Set[Nat]]("X")
					d.Show(
						"index by index",
						Funext(),
						By(iInK, set_basic.InDiff, set_basic.InSing))
				}))
			ai, bi := a.Apply(i), b.Apply(i)
			arg.Show(
				"each term at a configuration costs at most its cut table there, plus w and the wire",
				SplitConjAll(
					Case(
						"the first term, against N capped at c + η",
						Derive(func(d *Argument) {
							X := d.FixAs[Set[Nat]]("X")
							given := d.Conjuncts(
								d.Assume(),
								"X lies in K",
								"the first term is not zero")
							inK, nonzero := given[0], given[1]
							placed := d.TermAs[Fun[Nat, B]]("«place»(X)")
							d.Cases(d.TermAs[Bool]("i ∈ X"))
							d.When(
								"with i at its second endpoint the first term costs W there plus the wire",
								func(e *Argument, iInX Fact) {
									absorbed := e.Have(
										"X holds i already",
										"insert(i, X) = X",
										BySets(iInX))
									atSecond := e.Have(
										"with i at b(i) the first term costs W there plus the wire",
										"H(site_group(R, «first»(W, i, α, β, Q, l), «place»(X))) ≤ "+
											"H(site_group(R, W, «place»(X))) + "+
											"«wire» + "+
											"price_distance(R, H, b(i), b(i)) * log(&(binomial(Q, l + 1))) / log(&2)",
										By(
											split,
											sites.At(X),
											wireEnds.At(X),
											nonzero,
											toSecond.At(X),
											absorbed,
											Read(index_convexity.ExteriorFirstPrice, R).At(M, H, I, W, placed, i, α, β, Q, l, ai, bi, bi)))
									e.Show(
										"the table there is N(X)",
										ByArith(iInX, atSecond, still, bound.At(X), inK))
								})
							d.Otherwise(
								"with i at its first endpoint it costs W there plus the "+
									"wire, or W with i moved plus the wire of degree l + 1",
								func(e *Argument, iOutX Fact) {
									unchanged := e.Have(
										"X misses i",
										"X ∖ {i} = X",
										BySets(iOutX))
									added := e.Have(
										"insert(i, X) lies in K",
										"insert(i, X) ⊆ K",
										BySets(inK, iInK))
									atStart := e.Have(
										"with both operators at a(i) the first term costs W there plus the wire",
										"H(site_group(R, «first»(W, i, α, β, Q, l), «place»(X))) ≤ "+
											"H(site_group(R, W, «place»(X))) + «wire»",
										By(
											split,
											sites.At(X),
											wireEnds.At(X),
											nonzero,
											toFirst.At(X),
											unchanged,
											Read(index_convexity.ExteriorFirstPriceAtStart, R).At(M, H, I, W, placed, i, α, β, Q, l, ai, bi)))
									moved := e.Have(
										"with i at a(i) the first term costs W with i moved to b(i) plus the wire of degree l + 1",
										"H(site_group(R, «first»(W, i, α, β, Q, l), «place»(X))) ≤ "+
											"H(site_group(R, W, «place»(insert(i, X)))) + "+
											"price_distance(R, H, a(i), a(i)) * log(&(binomial(Q, l))) / log(&2) + "+
											"price_distance(R, H, a(i), b(i)) * log(&(binomial(Q, l + 1))) / log(&2)",
										By(
											split,
											sites.At(X),
											wireEnds.At(X),
											nonzero,
											toFirst.At(X),
											toSecond.At(X),
											unchanged,
											Read(index_convexity.ExteriorFirstPrice, R).At(M, H, I, W, placed, i, α, β, Q, l, ai, bi, ai)))
									e.Show(
										"the longer wire costs at most n·(c + η) more, so the min of the two bounds holds",
										ByArith(
											iOutX,
											atStart,
											moved,
											still,
											up,
											bound.At(X),
											bound.At(e.TermAs[Set[Nat]]("insert(i, X)")),
											inK,
											added))
								})
						})),
					Case(
						"the second term, against N floored at c − η",
						Derive(func(d *Argument) {
							X := d.FixAs[Set[Nat]]("X")
							given := d.Conjuncts(
								d.Assume(),
								"X lies in K",
								"the second term is not zero")
							inK, nonzero := given[0], given[1]
							placed := d.TermAs[Fun[Nat, B]]("«place»(X)")
							d.Cases(d.TermAs[Bool]("i ∈ X"))
							d.When(
								"with i at its second endpoint the second term costs W there plus "+
									"the wire, or W with i moved back plus the wire of degree l − 1",
								func(e *Argument, iInX Fact) {
									absorbed := e.Have(
										"X holds i already",
										"insert(i, X) = X",
										BySets(iInX))
									removed := e.Have(
										"X ∖ {i} lies in K",
										"X ∖ {i} ⊆ K",
										BySets(inK))
									atEnd := e.Have(
										"with both operators at b(i) the second term costs W there plus the wire",
										"H(site_group(R, «second»(W, i, α, β, Q, l), «place»(X))) ≤ "+
											"H(site_group(R, W, «place»(X))) + «wire»",
										By(
											split,
											sites.At(X),
											wireEnds.At(X),
											nonzero,
											toSecond.At(X),
											absorbed,
											Read(index_convexity.ExteriorSecondPriceAtEnd, R).At(M, H, I, W, placed, i, α, β, Q, l, ai, bi)))
									moved := e.Have(
										"with i at b(i) the second term costs W with i moved back to a(i) plus the wire of degree l − 1",
										"H(site_group(R, «second»(W, i, α, β, Q, l), «place»(X))) ≤ "+
											"H(site_group(R, W, «place»(X ∖ {i}))) + "+
											"price_distance(R, H, a(i), b(i)) * log(&(binomial(Q, l - 1))) / log(&2) + "+
											"price_distance(R, H, b(i), b(i)) * log(&(binomial(Q, l))) / log(&2)",
										By(
											split,
											sites.At(X),
											wireEnds.At(X),
											nonzero,
											toSecond.At(X),
											toFirst.At(X),
											absorbed,
											Read(index_convexity.ExteriorSecondPrice, R).At(M, H, I, W, placed, i, α, β, Q, l, ai, bi, bi)))
									e.Show(
										"the shorter wire saves at least n·(c − η), so the min of the two bounds holds",
										ByArith(
											iInX,
											atEnd,
											moved,
											still,
											down,
											bound.At(X),
											bound.At(e.TermAs[Set[Nat]]("X ∖ {i}")),
											inK,
											removed))
								})
							d.Otherwise(
								"with i at its first endpoint the second term costs W there plus the wire",
								func(e *Argument, iOutX Fact) {
									unchanged := e.Have(
										"X misses i",
										"X ∖ {i} = X",
										BySets(iOutX))
									atFirst := e.Have(
										"with i at a(i) the second term costs W there plus the wire",
										"H(site_group(R, «second»(W, i, α, β, Q, l), «place»(X))) ≤ "+
											"H(site_group(R, W, «place»(X))) + "+
											"price_distance(R, H, a(i), a(i)) * log(&(binomial(Q, l - 1))) / log(&2) + "+
											"«wire»",
										By(
											split,
											sites.At(X),
											wireEnds.At(X),
											nonzero,
											toFirst.At(X),
											unchanged,
											Read(index_convexity.ExteriorSecondPrice, R).At(M, H, I, W, placed, i, α, β, Q, l, ai, bi, ai)))
									e.Show(
										"the table there is N(X)",
										ByArith(iOutX, atFirst, still, bound.At(X), inK))
								})
						})),
				))
		}),
})}

// markMove — moving one mark of a placed tensor between its two endpoints,
// the other marks fixed at the configuration X, changes the price by at most
// the distance of the endpoints times log₂ of the mark's dimension. With i
// outside X the mark sits at its first endpoint; putting it at its second
// gives the configuration insert(i, X), and a move costs at most a wire of
// the mark's dimension (PlacedIndexMove), in either direction, a wire costing
// the same read from either end.
var markMove = markMoveThm{family.Add(registry.ProofEntry{
	Name: "markMove",
	Key:  "prop_6630cb569567aa8f",
	Build: family.Theorem(Statement{
		Binders: "∀R:integral_domain_on(A). " +
			"∀M:set(B). " +
			"∀H:(site_tensor(A, B) → real). " +
			"∀I K:set(num). " +
			"∀W:site_tensor(A, num). " +
			"∀x a b:(num → B). " +
			"∀i:num. " +
			"∀X:set(num).",
		Hypotheses: []string{
			"spectral_prices(R, M, H)",
			"site_tensor_on(R, I, W)",
			"∃y:(num → num → num). W.coeff(y) ≠ R.zero",
			"K ⊆ I",
			"∀j:num. j ∈ I ∧ j ∉ K ⇒ x(j) ∈ M",
			"∀j:num. j ∈ K ⇒ a(j) ∈ M ∧ b(j) ∈ M",
			"i ∈ K",
			"i ∉ X",
		},
		Conclusion: "«endpoint»(X) ≤ «endpoint»(insert(i, X)) + «wire» ∧ " +
			"«endpoint»(insert(i, X)) ≤ «endpoint»(X) + «wire»",
		Abbrev: Abbrev{
			// The price of W with the marks of X at their second endpoints, the
			// other marks at their first, and the unmarked indices at x.
			{Name: "endpoint", Text: "λX:set(num). H(site_group(R, W, «place»(X)))"},
			// A wire between i's endpoints of the dimension of W at i.
			{Name: "wire", Text: "price_distance(R, H, a(i), b(i)) * log(&(card(W.labels(i)))) / log(&2)"},
		},
	}, func(
		arg *Argument,
		R integral_domain.IntegralDomainFact[on.R],
		M *Expr[Set[B]],
		H *Arrow[site_tensor.SiteTensor[A, B], Real],
		I, K *Expr[Set[Nat]],
		W *Expr[site_tensor.SiteTensor[A, Nat]],
		x, a, b *Arrow[Nat, B],
		i *Expr[Nat],
		X *Expr[Set[Nat]],
		prices, onI, nonzero, inside, offMarks, endpoints, iInK, iOutX Fact,
	) {
		placed := arg.TermAs[Fun[Nat, B]]("«place»(X)")
		first, second := a.Apply(i), b.Apply(i)
		atFirst := arg.Have(
			"i lies outside X, already at its first endpoint: putting it at a(i) leaves the configuration X",
			"(λj:num. COND(j = i, a(i), «place»(X, j))) = «place»(X)",
			By(iInK, iOutX))
		atSecond := arg.Have(
			"and putting it at b(i) gives the configuration insert(i, X)",
			"(λj:num. COND(j = i, b(i), «place»(X, j))) = "+
				"λj:num. COND(j ∈ K, COND(j ∈ insert(i, X), b(j), a(j)), x(j))",
			BySets(iInK))
		iInI := arg.Have(
			"the mark i is an index of W",
			"i ∈ I",
			BySets(iInK, inside))
		sites := arg.Have(
			"the configuration X puts every index of W at a site of M",
			"∀j:num. j ∈ I ⇒ «place»(X, j) ∈ M",
			By(endpoints, offMarks))
		arg.Show(
			"moving the mark i from b(i) to a(i), or back, raises the price by at most the wire",
			SplitConj(
				Case(
					"from insert(i, X) to X the mark moves from b(i) to a(i)",
					By(
						iInK,
						endpoints.At(i),
						prices,
						onI,
						nonzero,
						iInI,
						sites,
						atFirst,
						atSecond,
						Read(placed_networks.PlacedIndexMove, R).At(M, H, I, W, placed, i, first, second))),
				Case(
					"from X to insert(i, X) it moves from a(i) to b(i), along the same wire",
					By(
						iInK,
						endpoints.At(i),
						prices,
						onI,
						nonzero,
						iInI,
						sites,
						atFirst,
						atSecond,
						spectral_prices.PriceDistanceSym.At(arg.TermAs[module_record.RingOps[A]]("R"), H, first, second),
						Read(placed_networks.PlacedIndexMove, R).At(M, H, I, W, placed, i, second, first)))))
	}),
})}

// splitStep — one split at the mark i. W is a nonzero tensor on I placed by x
// off its marks, and N' a table below N that bounds W's endpoint prices up to w,
// keeps the windows of the marks other than i, and along i has its differences
// in [low, high] ⊆ [−D, D], D > 0 the cost of moving i. Where every tensor on
// the marks with a table below N, N's windows off i and, at i, a window of width
// (high − low)/2 + η costs at z at most C plus its offset, W costs at z at most
// C + w plus a bit of S. With mid the midpoint of [low, high], ExteriorLevelWires
// gives the degree l of a wire on two fresh indices placed at i's endpoints
// whose neighbouring degrees cost at most n·(η ± mid) more; split at i with it,
// the two terms are bounded by N' capped at mid + η and floored at mid − η
// (childTables), tables below N with N's windows off i (splitTables) and, at i,
// the two halves of [low, high] widened by η. Each term costs at most C plus w
// and the wire, and ExteriorSplitBound prices W with the wire at most a bit more.
var splitStep = splitStepThm{family.Add(registry.ProofEntry{
	Name: "splitStep",
	Key:  "prop_88b2607cd8ecd30a",
	Build: family.Theorem(Statement{
		Binders: "∀R:integral_domain_on(A). " +
			"∀M:set(B). " +
			"∀H:(site_tensor(A, B) → real). " +
			"∀S:set(B). " +
			"∀K:set(num). " +
			"∀a b z:(num → B). " +
			"∀q:(num → num). " +
			"∀n:num. " +
			"∀I:set(num). " +
			"∀W:site_tensor(A, num). " +
			"∀x:(num → B). " +
			"∀N N':(set(num) → real). " +
			"∀lo wd:(num → real). " +
			"∀i:num. " +
			"∀D η low high w C:real.",
		Hypotheses: []string{
			"spectral_prices(R, M, H)",
			"finite(S)",
			"S ⊆ M",
			"∃e f:B. e ∈ S ∧ f ∈ S ∧ e ≠ f",
			"1 ≤ n",
			"K ⊆ I",
			"site_tensor_on(R, I, W)",
			"∃y:(num → num → num). W.coeff(y) ≠ R.zero",
			"∀j:num. j ∈ I ∧ j ∉ K ⇒ x(j) ∈ S",
			"∀j:num. j ∈ K ⇒ a(j) ∈ S ∧ b(j) ∈ S ∧ z(j) ∈ S ∧ W.labels(j) = number_labels(nat_pow(q(j), n))",
			"i ∈ K",
			"1 ≤ q(i)",
			"D = price_distance(R, H, a(i), b(i)) * log(&(q(i))) / log(&2)",
			"η = price_distance(R, H, a(i), b(i)) * log(&3) / log(&2) / &n",
			"&0 < D",
			"-D ≤ low ∧ low ≤ high ∧ high ≤ D",
			"∀X:set(num). X ⊆ K ⇒ H(site_group(R, W, «place»(X))) ≤ &n * N'(X) + w ∧ N'(X) ≤ N(X)",
			"∀j:num. ∀X:set(num). j ∈ K ∧ j ≠ i ∧ X ⊆ K ∧ j ∉ X ⇒ «windowed»(N', j, X)",
			"∀X:set(num). X ⊆ K ∧ i ∉ X ⇒ low ≤ N'(X) - N'(insert(i, X)) ∧ N'(X) - N'(insert(i, X)) ≤ high",
			"∀J:set(num). ∀V:site_tensor(A, num). ∀p:(num → B). ∀F:(set(num) → real). ∀s u:real. " +
				"    K ⊆ J ∧ " +
				"    site_tensor_on(R, J, V) ∧ " +
				"    (∃y:(num → num → num). V.coeff(y) ≠ R.zero) ∧ " +
				"    (∀j:num. j ∈ J ∧ j ∉ K ⇒ p(j) ∈ S) ∧ " +
				"    (∀j:num. j ∈ K ⇒ V.labels(j) = number_labels(nat_pow(q(j), n))) ∧ " +
				"    (∀X:set(num). X ⊆ K ⇒ F(X) ≤ N(X)) ∧ " +
				"    (∀X:set(num). " +
				"        X ⊆ K ⇒ " +
				"        H(site_group(R, V, λj:num. COND(j ∈ K, COND(j ∈ X, b(j), a(j)), p(j)))) ≤ " +
				"        &n * F(X) + u) ∧ " +
				"    (∀j:num. ∀X:set(num). j ∈ K ∧ j ≠ i ∧ X ⊆ K ∧ j ∉ X ⇒ «windowed»(F, j, X)) ∧ " +
				"    (∀X:set(num). " +
				"        X ⊆ K ∧ i ∉ X ⇒ " +
				"        s ≤ F(X) - F(insert(i, X)) ∧ F(X) - F(insert(i, X)) ≤ s + «halfWidth») ⇒ " +
				"    H(site_group(R, V, λj:num. COND(j ∈ K, z(j), p(j)))) ≤ C + u",
		},
		Conclusion: "H(site_group(R, W, λj:num. COND(j ∈ K, z(j), x(j)))) ≤ " +
			"C + w + price_diversity(R, H, S)",
		Abbrev: Abbrev{
			// The midpoint of i's window, and the width of each half widened by η.
			{Name: "mid", Text: "(low + high) / &2"},
			{Name: "halfWidth", Text: "(high - low) / &2 + η"},
			// The placement with the wire's ends α and β at i's endpoints, and
			// the endpoint configurations under it.
			{Name: "withWire", Text: "λj:num. COND(j = α, a(i), COND(j = β, b(i), x(j)))"},
			{Name: "placeWire", Text: "λX:set(num). λj:num. " +
				"    COND(j ∈ K, COND(j ∈ X, b(j), a(j)), «withWire»(j))"},
			// The wire of the split, of degree l on the q(i)ⁿ labels of i.
			{Name: "wire", Text: "price_distance(R, H, a(i), b(i)) * " +
				"log(&(binomial(nat_pow(q(i), n), l))) / " +
				"log(&2)"},
		},
	}, func(
		arg *Argument,
		R integral_domain.IntegralDomainFact[on.R],
		M *Expr[Set[B]],
		H *Arrow[site_tensor.SiteTensor[A, B], Real],
		S *Expr[Set[B]],
		K *Expr[Set[Nat]],
		a, b, z *Arrow[Nat, B],
		q *Arrow[Nat, Nat],
		n *Expr[Nat],
		I *Expr[Set[Nat]],
		W *Expr[site_tensor.SiteTensor[A, Nat]],
		x *Arrow[Nat, B],
		N, NPrime *Arrow[Set[Nat], Real],
		lo, wd *Arrow[Nat, Real],
		i *Expr[Nat],
		D, η, low, high, w, C *Expr[Real],
		prices, finiteS, inside, twoSites, positive, KinI, onI, nonzero, offMarks, marks,
		iInK, oneLabel, Ddef, ηDef, moving, span,
		bounded, windows, clamped, fewer Fact,
	) {
		ring := integral_domain.Ring.Read(R)
		ringOps := arg.TermAs[module_record.RingOps[A]]("R")
		metric := spectral_prices.PriceMetric.Read(prices)
		finiteI, outside := site_tensor.OnFinite.Read(onI), site_tensor.OnOutside.Read(onI)
		ends := arg.Conjuncts(
			GroupPremises(iInK, marks.At(i)),
			"a(i) is a site of S",
			"so is b(i)",
			"and z(i)",
			"i carries the labels of the numbers below q(i)ⁿ")
		aInS, bInS, iLabels := ends[0], ends[1], ends[3]
		twoInM := arg.Have(
			"M has two distinct sites",
			"∃e f:B. e ∈ M ∧ f ∈ M ∧ e ≠ f",
			BySets(twoSites, inside))
		inM := arg.Have(
			"x places the other indices at sites of M",
			"∀j:num. j ∈ I ∧ j ∉ K ⇒ x(j) ∈ M",
			BySets(offMarks, inside))
		endsInM := arg.Have(
			"the marks' endpoints are sites of M",
			"∀j:num. j ∈ K ⇒ a(j) ∈ M ∧ b(j) ∈ M",
			BySets(marks, inside))
		labels := arg.Have(
			"the marks carry the labels of the numbers below q(j)ⁿ",
			"∀j:num. j ∈ K ⇒ W.labels(j) = number_labels(nat_pow(q(j), n))",
			By(marks))
		length := arg.Have(
			"i's endpoints are sites of S inside M, and the wire between them has a length, not negative",
			"&0 ≤ price_distance(R, H, a(i), b(i))",
			BySets(
				aInS,
				bInS,
				inside,
				metric_space.DistNonneg.Read(metric).AsFact().At(a.Apply(i), b.Apply(i))))
		slack := arg.Have(
			"so the slack η is not negative",
			"&0 ≤ η",
			ByArith(
				ηDef,
				length,
				positive,
				real_exp_log.LogNonneg.At(arg.TermAs[Real]("&3")),
				real_exp_log.LogPos.At(arg.TermAs[Real]("&2"))))
		single := arg.Have(
			"i carries at least two labels, else log q(i) = 0 and D = 0",
			"2 ≤ q(i)",
			Derive(func(c *Argument) {
				few := c.SupposeNot()
				one := c.Have(
					"then q(i) is 1",
					"q(i) = 1",
					ByArith(few, oneLabel))
				c.Show(
					"and D is zero",
					ByArith(one, moving, Ddef, real_exp_log.LogOne))
			}))
		Q := arg.TermAs[Nat]("nat_pow(q(i), n)")
		mid := arg.TermAs[Real]("«mid»")
		centred := arg.Have(
			"D, the cost of moving i, is positive, and the midpoint lies in [−D, D]",
			"&0 < price_distance(R, H, a(i), b(i)) * log(&(q(i))) / log(&2) ∧ "+
				"-(price_distance(R, H, a(i), b(i)) * log(&(q(i))) / log(&2)) ≤ «mid» ∧ "+
				"«mid» ≤ price_distance(R, H, a(i), b(i)) * log(&(q(i))) / log(&2)",
			ByArith(span, moving, Ddef))
		l, levelFact := arg.UnpackAs[Nat](
			GroupPremises(
				single,
				positive,
				centred,
				At(
					placed_networks.ExteriorLevelWires,
					q.Apply(i),
					n,
					arg.TermAs[Real]("price_distance(R, H, a(i), b(i))"),
					mid)),
			"l")
		level := arg.Conjuncts(
			levelFact,
			"l is at least 1",
			"and l + 1 at most q(i)ⁿ",
			"the wire of degree l + 1 costs at most n·mid plus the slack more than the wire of degree l",
			"and the wire of degree l − 1 at most the slack less n·mid more")
		atMost := arg.Have(
			"l is at most q(i)ⁿ",
			"l ≤ nat_pow(q(i), n)",
			ByArith(level[1]))
		up := arg.Have(
			"the slack being η, the wire of degree l + 1 costs at most n·(mid + η) more",
			"price_distance(R, H, a(i), b(i)) * "+
				"(log(&(binomial(nat_pow(q(i), n), l + 1))) - log(&(binomial(nat_pow(q(i), n), l)))) / "+
				"log(&2) ≤ "+
				"&n * («mid» + η)",
			ByArith(level[2], ηDef))
		down := arg.Have(
			"and the wire of degree l − 1 at most n·(η − mid) more",
			"price_distance(R, H, a(i), b(i)) * "+
				"(log(&(binomial(nat_pow(q(i), n), l - 1))) - log(&(binomial(nat_pow(q(i), n), l)))) / "+
				"log(&2) ≤ "+
				"&n * (η - «mid»)",
			ByArith(level[3], ηDef))

		α, β, freshFact := arg.Unpack2As[Nat, Nat](
			GroupPremises(finiteI, At(num_segment.FiniteMissesTwo, I)), "α", "β")
		fresh := arg.Conjuncts(
			freshFact,
			"α is no index of W",
			"nor is β",
			"and they differ")
		αOut, βOut, apart := fresh[0], fresh[1], fresh[2]
		unmarked := arg.Have(
			"the wire's ends are no marks",
			"α ∉ K ∧ β ∉ K",
			BySets(αOut, βOut, KinI))
		iInI := arg.Have(
			"the mark i is an index of W",
			"i ∈ I",
			BySets(iInK, KinI))
		agree := arg.Have(
			"on W's indices the placement with the wire's ends is x",
			"∀j:num. j ∈ I ⇒ «withWire»(j) = x(j)",
			By(αOut, βOut))
		samePlace := arg.Have(
			"so W placed with the wire's ends at any configuration is W placed by x there",
			"∀X:set(num). site_group(R, W, «placeWire»(X)) = site_group(R, W, «place»(X))",
			Derive(func(c *Argument) {
				c.FixAs[Set[Nat]]("X")
				pointwise := c.Have(
					"the two placements agree on W's indices",
					"∀j:num. j ∈ I ⇒ «placeWire»(X, j) = «place»(X, j)",
					By(agree))
				c.Show(
					"and W's labels off I are trivial",
					By(
						outside,
						pointwise,
						At(
							index_placement.GroupCongruence,
							ringOps,
							I,
							W,
							c.TermAs[Fun[Nat, B]]("«placeWire»(X)"),
							c.TermAs[Fun[Nat, B]]("«place»(X)"))))
			}))
		atZ := arg.Have(
			"at z too the placement with the wire's ends agrees with x on W's indices",
			"∀j:num. j ∈ I ⇒ COND(j ∈ K, z(j), «withWire»(j)) = COND(j ∈ K, z(j), x(j))",
			By(agree))
		sameAtZ := arg.Have(
			"so W placed at z with the wire's ends is W placed at z",
			"site_group(R, W, λj:num. COND(j ∈ K, z(j), «withWire»(j))) = "+
				"site_group(R, W, λj:num. COND(j ∈ K, z(j), x(j)))",
			By(
				outside,
				atZ,
				At(
					index_placement.GroupCongruence,
					ringOps,
					I,
					W,
					arg.TermAs[Fun[Nat, B]]("λj:num. COND(j ∈ K, z(j), «withWire»(j))"),
					arg.TermAs[Fun[Nat, B]]("λj:num. COND(j ∈ K, z(j), x(j))"))))
		boundWire := arg.Have(
			"N' bounds W with the wire's ends placed too",
			"∀X:set(num). X ⊆ K ⇒ H(site_group(R, W, «placeWire»(X))) ≤ &n * N'(X) + w",
			By(samePlace, bounded))
		wireSites := arg.Have(
			"the placement with the wire's ends puts W's unmarked indices at sites of M",
			"∀j:num. j ∈ I ∧ j ∉ K ⇒ «withWire»(j) ∈ M",
			By(agree, inM))
		wireEnds := arg.Have(
			"the wire's ends sit at i's endpoints",
			"«withWire»(α) = a(i) ∧ «withWire»(β) = b(i)",
			By(apart))
		withWire := arg.TermAs[Fun[Nat, B]]("«withWire»")
		children := arg.Conjuncts(
			GroupPremises(
				prices,
				twoInM,
				onI,
				KinI,
				iInK,
				αOut,
				βOut,
				apart,
				iLabels,
				wireSites,
				endsInM,
				wireEnds,
				up,
				down,
				boundWire,
				Read(childTables, R).At(M, H, I, K, W, withWire, a, b, NPrime, i, α, β, Q, l, n, mid, η, w)),
			"the first term is bounded by N' capped at mid + η",
			"the second by N' floored at mid − η")
		cuts := arg.Conjuncts(
			GroupPremises(iInK, windows, At(splitTables, K, NPrime, lo, wd, i, mid, η)),
			"N' capped at mid + η and floored at mid − η both lie below N'",
			"they keep every other mark's window",
			"along i they cap the difference of N' at mid + η and floor it at mid − η")
		grown := arg.Have(
			"the marks are indices of the terms",
			"K ⊆ I ∪ {α, β}",
			BySets(KinI))
		terms := arg.Conjuncts(
			GroupPremises(
				iInI, αOut, βOut, onI, Read(placed_networks.ExteriorSplitTermsOn, ring).At(I, W, i, α, β, Q, l)),
			"the first term is a tensor on I and the wire's ends",
			"so is the second")
		wireInS := arg.Have(
			"the placement with the wire's ends puts the terms' unmarked indices at sites of S",
			"∀j:num. j ∈ I ∪ {α, β} ∧ j ∉ K ⇒ «withWire»(j) ∈ S",
			BySets(offMarks, aInS, bInS))
		termLabels := arg.Have(
			"the terms carry W's labels at the marks",
			Statement{
				Binders: "∀j:num.",
				Hypotheses: []string{
					"j ∈ K",
				},
				Conclusion: "«first»(W, i, α, β, nat_pow(q(i), n), l).labels(j) = " +
					"number_labels(nat_pow(q(j), n)) ∧ " +
					"«second»(W, i, α, β, nat_pow(q(i), n), l).labels(j) = number_labels(nat_pow(q(j), n))",
			},
			Derive(func(c *Argument) {
				j := c.FixAs[Nat]("j")
				inK := c.Assume()
				apartFromEnds := c.Have(
					"a mark is neither end of the wire",
					"j ≠ α ∧ j ≠ β",
					BySets(inK, unmarked))
				c.Show(
					"the wired labels at a mark other than the ends are W's",
					By(inK, apartFromEnds, labels.At(j)))
			}))
		belowN := arg.Have(
			"both cut tables lie below N",
			"∀X:set(num). X ⊆ K ⇒ «capped»(N', «mid» + η, X) ≤ N(X) ∧ «floored»(N', «mid» - η, X) ≤ N(X)",
			Derive(func(c *Argument) {
				X := c.FixAs[Set[Nat]]("X")
				given := c.Assume()
				c.Show(
					"below N', which lies below N",
					ByArith(given, cuts[0].At(X), bounded.At(X)))
			}))
		othersFirst := arg.Have(
			"the first table keeps every other mark's window",
			"∀j:num. ∀X:set(num). j ∈ K ∧ j ≠ i ∧ X ⊆ K ∧ j ∉ X ⇒ «windowed»(«capped»(N', «mid» + η), j, X)",
			By(cuts[1]))
		othersSecond := arg.Have(
			"so does the second",
			"∀j:num. ∀X:set(num). j ∈ K ∧ j ≠ i ∧ X ⊆ K ∧ j ∉ X ⇒ «windowed»(«floored»(N', «mid» - η), j, X)",
			By(cuts[1]))
		halfFirst := arg.Have(
			"along i the first table's differences lie in [low, mid + η], the halved window from low",
			Statement{
				Binders: "∀X:set(num).",
				Hypotheses: []string{
					"X ⊆ K",
					"i ∉ X",
				},
				Conclusion: "low ≤ «capped»(N', «mid» + η, X) - «capped»(N', «mid» + η, insert(i, X)) ∧ " +
					"«capped»(N', «mid» + η, X) - «capped»(N', «mid» + η, insert(i, X)) ≤ low + «halfWidth»",
			},
			Derive(func(c *Argument) {
				X := c.FixAs[Set[Nat]]("X")
				given := c.Assume()
				c.Show(
					"a cap at mid + η keeps low",
					ByArith(given, cuts[2].At(X), clamped.At(X), slack, span))
			}))
		halfSecond := arg.Have(
			"along i the second table's differences lie in [mid − η, high], the halved window from mid − η",
			Statement{
				Binders: "∀X:set(num).",
				Hypotheses: []string{
					"X ⊆ K",
					"i ∉ X",
				},
				Conclusion: "«mid» - η ≤ «floored»(N', «mid» - η, X) - «floored»(N', «mid» - η, insert(i, X)) ∧ " +
					"«floored»(N', «mid» - η, X) - «floored»(N', «mid» - η, insert(i, X)) ≤ «mid» - η + «halfWidth»",
			},
			Derive(func(c *Argument) {
				X := c.FixAs[Set[Nat]]("X")
				given := c.Assume()
				c.Show(
					"a floor at mid − η keeps high",
					ByArith(given, cuts[2].At(X), clamped.At(X), slack, span))
			}))
		grownSites := arg.TermAs[Set[Nat]]("I ∪ {α, β}")
		wPlusWire := arg.TermAs[Real]("w + «wire»")
		firstTerm := arg.TermAs[site_tensor.SiteTensor[A, Nat]]("«first»(W, i, α, β, nat_pow(q(i), n), l)")
		secondTerm := arg.TermAs[site_tensor.SiteTensor[A, Nat]](
			"«second»(W, i, α, β, nat_pow(q(i), n), l)")
		firstCase := arg.Have(
			"where the first term is not zero it costs at z at most C plus w and the wire",
			Statement{
				Hypotheses: []string{
					"∃y:(num → num → num). «first»(W, i, α, β, nat_pow(q(i), n), l).coeff(y) ≠ R.zero",
				},
				Conclusion: "H(site_group(R, " +
					"        «first»(W, i, α, β, nat_pow(q(i), n), l), " +
					"        λj:num. COND(j ∈ K, z(j), «withWire»(j)))) ≤ " +
					"C + (w + «wire»)",
			},
			Derive(func(c *Argument) {
				nonzeroFirst := c.Assume()
				table := c.Have(
					"the first table bounds the first term, with offset w plus the wire",
					Statement{
						Binders:    "∀X:set(num).",
						Hypotheses: []string{"X ⊆ K"},
						Conclusion: "H(site_group(R, «first»(W, i, α, β, nat_pow(q(i), n), l), «placeWire»(X))) ≤ " +
							"&n * «capped»(N', «mid» + η, X) + (w + «wire»)",
					},
					Derive(func(d *Argument) {
						X := d.FixAs[Set[Nat]]("X")
						given := d.Assume()
						d.Show(
							"by the first term's table",
							ByArith(given, nonzeroFirst, children[0].At(X)))
					}))
				c.Show(
					"its table lies below N, keeps N's windows off i and has at i a half of [low, high] widened by η",
					By(
						grown,
						terms[0],
						nonzeroFirst,
						wireInS,
						termLabels,
						belowN,
						table,
						othersFirst,
						halfFirst,
						fewer.At(
							grownSites,
							firstTerm,
							withWire,
							arg.TermAs[Fun[Set[Nat], Real]]("«capped»(N', «mid» + η)"),
							low,
							wPlusWire)))
			}))
		secondCase := arg.Have(
			"where the second term is not zero it costs at z at most C plus w and the wire",
			Statement{
				Hypotheses: []string{
					"∃y:(num → num → num). «second»(W, i, α, β, nat_pow(q(i), n), l).coeff(y) ≠ R.zero",
				},
				Conclusion: "H(site_group(R, " +
					"        «second»(W, i, α, β, nat_pow(q(i), n), l), " +
					"        λj:num. COND(j ∈ K, z(j), «withWire»(j)))) ≤ " +
					"C + (w + «wire»)",
			},
			Derive(func(c *Argument) {
				nonzeroSecond := c.Assume()
				table := c.Have(
					"the second table bounds the second term, with offset w plus the wire",
					Statement{
						Binders:    "∀X:set(num).",
						Hypotheses: []string{"X ⊆ K"},
						Conclusion: "H(site_group(R, «second»(W, i, α, β, nat_pow(q(i), n), l), «placeWire»(X))) ≤ " +
							"&n * «floored»(N', «mid» - η, X) + (w + «wire»)",
					},
					Derive(func(d *Argument) {
						X := d.FixAs[Set[Nat]]("X")
						given := d.Assume()
						d.Show(
							"by the second term's table",
							ByArith(given, nonzeroSecond, children[1].At(X)))
					}))
				c.Show(
					"its table lies below N, keeps N's windows off i and has at i a half of [low, high] widened by η",
					By(
						grown,
						terms[1],
						nonzeroSecond,
						wireInS,
						termLabels,
						belowN,
						table,
						othersSecond,
						halfSecond,
						fewer.At(
							grownSites,
							secondTerm,
							withWire,
							arg.TermAs[Fun[Set[Nat], Real]]("«floored»(N', «mid» - η)"),
							arg.TermAs[Real]("«mid» - η"),
							wPlusWire)))
			}))
		zWire := arg.TermAs[Fun[Nat, B]]("λj:num. COND(j ∈ K, z(j), «withWire»(j))")
		image := arg.Have(
			"at z with the wire's ends, W's indices and the ends sit at sites of S",
			"image(λj:num. COND(j ∈ K, z(j), «withWire»(j)), I ∪ {α, β}) ⊆ S",
			BySets(marks, offMarks, aInS, bInS, unmarked))
		splitAtZ := arg.Have(
			"split with the wire of degree l, W at z costs with the wire at most the terms' bound plus a bit",
			"H(site_group(R, W, λj:num. COND(j ∈ K, z(j), «withWire»(j)))) + "+
				"price_distance(R, H, COND(α ∈ K, z(α), «withWire»(α)), COND(β ∈ K, z(β), «withWire»(β))) * "+
				"log(&(binomial(nat_pow(q(i), n), l))) / "+
				"log(&2) ≤ "+
				"C + (w + «wire») + price_diversity(R, H, S)",
			By(
				prices,
				finiteS,
				inside,
				twoSites,
				onI,
				nonzero,
				iInI,
				αOut,
				βOut,
				iLabels,
				atMost,
				image,
				firstCase,
				secondCase,
				Read(index_convexity.ExteriorSplitBound, R).At(
					M, H, S, I, W, zWire, i, α, β, Q, l, arg.TermAs[Real]("C + (w + «wire»)"))))
		endsAtZ := arg.Have(
			"the wire's ends sit at i's endpoints at z too, being no marks",
			"price_distance(R, H, COND(α ∈ K, z(α), «withWire»(α)), COND(β ∈ K, z(β), «withWire»(β))) = "+
				"price_distance(R, H, a(i), b(i))",
			By(unmarked, wireEnds))
		arg.Show(
			"the wire costs what it adds, and W at z with the wire's ends is W at z",
			ByArith(splitAtZ, endsAtZ, sameAtZ))
	}),
})}

// splitTree — a tensor whose prices at the endpoint configurations are bounded by a table with windowed differences costs at z at most n times the table's mean under μ, plus the marks' errors — each window shrunk by its splits and the slack they add — and a bit per split.
//
// By induction on the total budget, for every tensor, table and windows at
// once: the binders k, I, W, x, N, lo, wd and w come last so that the
// induction's statement, budgeted, generalises exactly those. With no split
// left every budget is zero and tableMeanBound gives the bound. Otherwise pick
// a mark i with a split left and tighten its window into [−D, D], D the cost
// d(a(i), b(i))·log₂ q(i) of moving i (tightenTable): after a split, half a
// window plus η can reach past [−D, D], and the level choice needs mid, the
// midpoint of the clamped window, inside [−D, D]. Here η = d(a(i), b(i))·log₂ 3
// / n is the slack, log 3 the factor three ExteriorLevelRatios leaves in the
// ratios of neighbouring binomial coefficients. When D > 0, split i once
// (splitStep): let the level choice, ExteriorLevelWires, give at mid the degree
// l; adjoin a wire of degree l on fresh α, β placed at i's endpoints; cut the
// tables at mid ± η; give each child, at i, half the clamped window plus η;
// apply the induction to each term and recombine with ExteriorSplitBound for one
// bit. When D = 0 the clamped window is the point 0, and the split is spent at
// no cost.
var splitTree = splitTreeThm{family.Add(registry.ProofEntry{
	Name: "splitTree",
	Key:  "prop_3cda1854ff807296",
	Build: family.Theorem(Statement{
		Binders: "∀R:integral_domain_on(A). " +
			"∀M:set(B). " +
			"∀H:(site_tensor(A, B) → real). " +
			"∀S:set(B). " +
			"∀K:set(num). " +
			"∀a b z:(num → B). " +
			"∀t:(num → real). " +
			"∀μ:(set(num) → real). " +
			"∀q:(num → num). " +
			"∀n:num. " +
			"∀k:(num → num). " +
			"∀I:set(num). " +
			"∀W:site_tensor(A, num). " +
			"∀x:(num → B). " +
			"∀N:(set(num) → real). " +
			"∀lo wd:(num → real). " +
			"∀w:real.",
		Hypotheses: []string{
			"spectral_prices(R, M, H)",
			"finite(S)",
			"S ⊆ M",
			"∃e f:B. e ∈ S ∧ f ∈ S ∧ e ≠ f",
			"1 ≤ n",
			"K ⊆ I",
			"site_tensor_on(R, I, W)",
			"∃y:(num → num → num). W.coeff(y) ≠ R.zero",
			"∀i:num. i ∈ I ∧ i ∉ K ⇒ x(i) ∈ S",
			"∀i:num. " +
				"    i ∈ K ⇒ " +
				"    a(i) ∈ S ∧ " +
				"    b(i) ∈ S ∧ " +
				"    z(i) ∈ S ∧ " +
				"    &0 ≤ t(i) ∧ " +
				"    t(i) ≤ &1 ∧ " +
				"    price_distance(R, H, a(i), z(i)) = t(i) * price_distance(R, H, a(i), b(i)) ∧ " +
				"    price_distance(R, H, z(i), b(i)) = (&1 - t(i)) * price_distance(R, H, a(i), b(i)) ∧ " +
				"    1 ≤ q(i) ∧ " +
				"    W.labels(i) = number_labels(nat_pow(q(i), n)) ∧ " +
				"    &0 ≤ wd(i)",
			"∀X:set(num). X ⊆ K ⇒ &0 ≤ μ(X)",
			"Σ_{X∈{X:set(num) | X ⊆ K}} μ(X) = &1",
			"∀i:num. i ∈ K ⇒ Σ_{X∈{X:set(num) | X ⊆ K ∧ i ∈ X}} μ(X) = t(i)",
			"∀X:set(num). X ⊆ K ⇒ H(site_group(R, W, «place»(X))) ≤ &n * N(X) + w",
			"∀i:num. ∀X:set(num). i ∈ K ∧ X ⊆ K ∧ i ∉ X ⇒ «windowed»(N, i, X)",
		},
		Conclusion: "H(site_group(R, W, λi:num. COND(i ∈ K, z(i), x(i)))) ≤ " +
			"&n * (Σ_{X∈{X:set(num) | X ⊆ K}} μ(X) * N(X) + «errors») + w + «bits»",
		Abbrev: Abbrev{
			// The errors of the marks, and the bits the splits spend.
			{Name: "errors", Text: "Σ_{j∈K} «error»(wd(j), k(j), j)"},
			{Name: "bits", Text: "Σ_{j∈K} &(k(j)) * price_diversity(R, H, S)"},
			// The ends of i's window clamped into [−D, D].
			{Name: "low", Text: "max(min(lo(i), D), -D)"},
			{Name: "high", Text: "max(min(lo(i) + wd(i), D), -D)"},
			// One split spent at i: the budgets, the width of half of i's clamped
			// window widened by the slack η, and the windows with i's so halved.
			{Name: "spent", Text: "λj:num. COND(j = i, k(i) - 1, k(j))"},
			{Name: "halfWidth", Text: "(«high» - «low») / &2 + η"},
			{Name: "halved", Text: "λj:num. COND(j = i, «halfWidth», wd(j))"},
			{Name: "spentErrors", Text: "Σ_{j∈K} «error»(«halved»(j), «spent»(j), j)"},
		},
	}, func(
		arg *Argument,
		R integral_domain.IntegralDomainFact[on.R],
		M *Expr[Set[B]],
		H *Arrow[site_tensor.SiteTensor[A, B], Real],
		S *Expr[Set[B]],
		K *Expr[Set[Nat]],
		a, b, z *Arrow[Nat, B],
		t *Arrow[Nat, Real],
		μ *Arrow[Set[Nat], Real],
		q *Arrow[Nat, Nat],
		n *Expr[Nat],
		prices, finiteS, inside, twoSites, positive, μNonneg, μMass, μMarginals Fact,
	) {
		ring := integral_domain.Ring.Read(R)
		metric := spectral_prices.PriceMetric.Read(prices)
		bit := arg.Have(
			"the bit shared by S has a positive price",
			"&0 < price_diversity(R, H, S)",
			By(
				prices,
				finiteS,
				inside,
				twoSites,
				Read(spectral_prices.PriceDiversityPositive, ring).At(M, H, S)))
		logTwo := arg.Have(
			"2 exceeds 1, so its log is positive",
			"&0 < log(&2)",
			By(real_exp_log.LogPos.At(arg.TermAs[Real]("&2"))))

		budgeted := arg.Have(
			"by induction on the total budget r, the bound holds for "+
				"every tensor, table and windows whose budgets add to r",
			Statement{
				Binders: "∀r:num. " +
					"∀k:(num → num). " +
					"∀I:set(num). " +
					"∀W:site_tensor(A, num). " +
					"∀x:(num → B). " +
					"∀N:(set(num) → real). " +
					"∀lo wd:(num → real). " +
					"∀w:real.",
				Hypotheses: []string{
					"Σ_{i∈K} real_of_num(k(i)) = real_of_num(r)",
					"K ⊆ I",
					"site_tensor_on(R, I, W)",
					"∃y:(num → num → num). W.coeff(y) ≠ R.zero",
					"∀i:num. i ∈ I ∧ i ∉ K ⇒ x(i) ∈ S",
					"∀i:num. " +
						"    i ∈ K ⇒ " +
						"    a(i) ∈ S ∧ " +
						"    b(i) ∈ S ∧ " +
						"    z(i) ∈ S ∧ " +
						"    &0 ≤ t(i) ∧ " +
						"    t(i) ≤ &1 ∧ " +
						"    price_distance(R, H, a(i), z(i)) = t(i) * price_distance(R, H, a(i), b(i)) ∧ " +
						"    price_distance(R, H, z(i), b(i)) = (&1 - t(i)) * price_distance(R, H, a(i), b(i)) ∧ " +
						"    1 ≤ q(i) ∧ " +
						"    W.labels(i) = number_labels(nat_pow(q(i), n)) ∧ " +
						"    &0 ≤ wd(i)",
					"∀X:set(num). X ⊆ K ⇒ H(site_group(R, W, «place»(X))) ≤ &n * N(X) + w",
					"∀i:num. ∀X:set(num). i ∈ K ∧ X ⊆ K ∧ i ∉ X ⇒ «windowed»(N, i, X)",
				},
				Conclusion: "H(site_group(R, W, λi:num. COND(i ∈ K, z(i), x(i)))) ≤ " +
					"&n * (Σ_{X∈{X:set(num) | X ⊆ K}} μ(X) * N(X) + Σ_{i∈K} «error»(wd(i), k(i), i)) + " +
					"w + " +
					"Σ_{i∈K} &(k(i)) * price_diversity(R, H, S)",
			},
			Derive(func(c *Argument) {
				c.Induct("r")
				c.Base(
					"with no split left every budget is zero, and the "+
						"table's mean under μ bounds the price up to the windows",
					func(d *Argument) {
						d.FixAs[Fun[Nat, Nat]]("k")
						I := d.FixAs[Set[Nat]]("I")
						W := d.FixAs[site_tensor.SiteTensor[A, Nat]]("W")
						x := d.FixAs[Fun[Nat, B]]("x")
						N := d.FixAs[Fun[Set[Nat], Real]]("N")
						lo := d.FixAs[Fun[Nat, Real]]("lo")
						wd := d.FixAs[Fun[Nat, Real]]("wd")
						w := d.FixAs[Real]("w")
						h := d.Conjuncts(
							d.Assume(),
							"the budgets add to zero",
							"the marks are indices of W",
							"W is a tensor on I",
							"W is not zero",
							"x places the other indices at sites of S",
							"the marks' endpoints, fractions and labels",
							"the table bounds the endpoint prices",
							"the table's differences stay in their windows")
						total, KinI, onI, nonzero, offMarks, marks, bound, windows :=
							h[0], h[1], h[2], h[3], h[4], h[5], h[6], h[7]
						finiteK := d.Have(
							"K is finite, lying inside the finite I",
							"finite(K)",
							By(KinI, site_tensor.OnFinite.Read(onI), finite_set.FiniteSubset.At(K, I)))
						casts := d.Have(
							"each budget is a number, not negative",
							"∀j:num. j ∈ K ⇒ &0 ≤ real_of_num(k(j))",
							By(real_order_ring.NumNonneg))
						budgets := d.TermAs[Fun[Nat, Real]]("λj:num. &(k(j))")
						idle := d.Have(
							"budgets that are not negative and add to zero are all zero",
							"∀j:num. j ∈ K ⇒ k(j) = 0",
							Derive(func(e *Argument) {
								j := e.FixAs[Nat]("j")
								inK := e.Assume()
								e.Show(
									"its cast is zero",
									ByArith(
										inK,
										finiteK,
										casts,
										total,
										real_sum.NonnegEqZero.At(K, budgets, j),
										real_construction.OfNumEq.At(e.TermAs[Nat]("k(j)"), e.TermAs[Nat]("0"))))
							}))
						inM := d.Have(
							"x places the other indices at sites of M",
							"∀j:num. j ∈ I ∧ j ∉ K ⇒ x(j) ∈ M",
							BySets(offMarks, inside))
						marksInM := d.Have(
							"each mark moves from a(j) to b(j) through z(j), at the fraction t(j), inside M",
							"∀j:num. j ∈ K ⇒ metric_between(M, price_distance(R, H), a(j), b(j), t(j), z(j))",
							Unfold(metric_space.MetricBetweenDef),
							BySets(marks, inside))
						leaf := d.Have(
							"the table's mean under μ bounds the price at z, up to the total width",
							"H(site_group(R, W, λj:num. COND(j ∈ K, z(j), x(j)))) ≤ "+
								"&n * (Σ_{X∈{X:set(num) | X ⊆ K}} μ(X) * N(X) + Σ_{j∈K} wd(j)) + w",
							By(
								prices,
								onI,
								nonzero,
								KinI,
								inM,
								marksInM,
								μNonneg,
								μMass,
								μMarginals,
								bound,
								windows,
								Read(tableMeanBound, R).At(M, H, I, K, W, x, a, b, z, t, μ, N, lo, wd, n, w)))
						widthTerms := d.Have(
							"with no split left each mark's error is its width, (1/2)⁰ being 1",
							"∀j:num. j ∈ K ⇒ «error»(wd(j), k(j), j) = wd(j)",
							Derive(func(e *Argument) {
								j := e.FixAs[Nat]("j")
								inK := e.Assume()
								e.Show(
									"its budget is zero",
									ByArith(inK, idle.At(j), real_pow.PowExpZeroClause.At(e.TermAs[Real]("real_inv(&2)"))))
							}))
						widths := d.Have(
							"so the errors add to the total width",
							"«errors» = Σ_{j∈K} wd(j)",
							By(widthTerms, real_sum.Congruence))
						noBits := d.Have(
							"and no bit is spent",
							"«bits» = &0",
							ByArith(total, real_sum.ScalarRight.At(d.TermAs[Real]("price_diversity(R, H, S)"), budgets, K)))
						d.Show(
							"the bound is the table's",
							ByArith(leaf, widths, noBits))
					})
				c.Step(
					"a mark with a split left is split, and the terms of the split have one split fewer",
					func(d *Argument, ih Fact) {
						d.FixAs[Fun[Nat, Nat]]("k")
						I := d.FixAs[Set[Nat]]("I")
						W := d.FixAs[site_tensor.SiteTensor[A, Nat]]("W")
						x := d.FixAs[Fun[Nat, B]]("x")
						N := d.FixAs[Fun[Set[Nat], Real]]("N")
						lo := d.FixAs[Fun[Nat, Real]]("lo")
						wd := d.FixAs[Fun[Nat, Real]]("wd")
						w := d.FixAs[Real]("w")
						h := d.Conjuncts(
							d.Assume(),
							"the budgets add to r + 1",
							"the marks are indices of W",
							"W is a tensor on I",
							"W is not zero",
							"x places the other indices at sites of S",
							"the marks' endpoints, fractions and labels",
							"the table bounds the endpoint prices",
							"the table's differences stay in their windows")
						total, KinI, onI, nonzero, offMarks, marks, bound, windows :=
							h[0], h[1], h[2], h[3], h[4], h[5], h[6], h[7]
						finiteI := site_tensor.OnFinite.Read(onI)
						finiteK := d.Have(
							"K is finite, lying inside the finite I",
							"finite(K)",
							By(finiteI, KinI, finite_set.FiniteSubset.At(K, I)))
						budgets := d.TermAs[Fun[Nat, Real]]("λj:num. &(k(j))")
						i, chosen := d.ObtainAs[Nat](
							"the budgets add to r + 1, so some mark has a split left",
							"∃i:num. i ∈ K ∧ 1 ≤ k(i)",
							Derive(func(e *Argument) {
								none := e.SupposeNot()
								idle := e.Have(
									"else every budget is zero",
									"∀j:num. j ∈ K ⇒ real_of_num(k(j)) = &0",
									Derive(func(f *Argument) {
										f.FixAs[Nat]("j")
										inK := f.Assume()
										noSplit := f.Have(
											"j has no split left",
											"¬(1 ≤ k(j))",
											By(inK, none))
										f.Show(
											"so its budget is zero",
											ByArith(noSplit, real_construction.OfNumEq.At(f.TermAs[Nat]("k(j)"), f.TermAs[Nat]("0"))))
									}))
								e.Show(
									"and so would be their total",
									ByArith(total, idle, real_sum.EqZero.At(K, budgets)))
							}))
						chosenParts := d.Conjuncts(
							chosen,
							"i is a mark",
							"with a split left")
						iInK, spare := chosenParts[0], chosenParts[1]
						mark := d.Conjuncts(
							GroupPremises(iInK, marks.At(i)),
							"a(i) is a site of S",
							"so is b(i)",
							"and z(i)",
							"t(i) is at least 0",
							"and at most 1",
							"z(i) is the fraction t(i) of the way from a(i)",
							"and 1 − t(i) of the way from b(i)",
							"q(i) is at least 1",
							"i carries the labels of the numbers below q(i)ⁿ",
							"its window has a width")
						aInS, bInS, oneLabel, iLabels, iWidth := mark[0], mark[1], mark[7], mark[8], mark[9]
						D, Ddef := d.LetAs[Real]("D", "price_distance(R, H, a(i), b(i)) * log(&(q(i))) / log(&2)")
						η, ηDef := d.LetAs[Real]("η", "price_distance(R, H, a(i), b(i)) * log(&3) / log(&2) / &n")
						qi := d.TermAs[Real]("&(q(i))")
						length := d.Have(
							"i's endpoints are sites of S inside M, and the wire between them has a length, not negative",
							"&0 ≤ price_distance(R, H, a(i), b(i))",
							BySets(
								aInS,
								bInS,
								inside,
								metric_space.DistNonneg.Read(metric).AsFact().At(a.Apply(i), b.Apply(i))))
						logs := d.Have(
							"log q(i) and log 3 are not negative",
							"&0 ≤ log(&(q(i))) ∧ &0 ≤ log(&3)",
							ByArith(oneLabel, real_exp_log.LogNonneg.At(qi), real_exp_log.LogNonneg.At(d.TermAs[Real]("&3"))))
						costs := d.Have(
							"so the move cost D and the slack η are not negative",
							"&0 ≤ D ∧ &0 ≤ η",
							ByArith(Ddef, ηDef, length, logs, logTwo, positive))
						power := d.Have(
							"log q(i)ⁿ is n log q(i)",
							"log(&(nat_pow(q(i), n))) = &n * log(&(q(i)))",
							ByArith(oneLabel, real_pow.OfNumPow.At(q.Apply(i), n), real_exp_log.LogPow.At(qi, n)))
						dimension := d.Have(
							"so log of i's dimension q(i)ⁿ is n log q(i)",
							"log(&(card(W.labels(i)))) = &n * log(&(q(i)))",
							ByArith(power, iLabels, At(site_tensor.NumberLabelsCard, d.TermAs[Nat]("nat_pow(q(i), n)"))))
						inM := d.Have(
							"x places the other indices at sites of M",
							"∀j:num. j ∈ I ∧ j ∉ K ⇒ x(j) ∈ M",
							BySets(offMarks, inside))
						endsInM := d.Have(
							"the marks' endpoints are sites of M",
							"∀j:num. j ∈ K ⇒ a(j) ∈ M ∧ b(j) ∈ M",
							BySets(marks, inside))
						moves := d.Have(
							"moving i between its endpoints moves the price by at most n·D",
							Statement{
								Binders: "∀X:set(num).",
								Hypotheses: []string{
									"X ⊆ K",
									"i ∉ X",
								},
								Conclusion: "H(site_group(R, W, «place»(X))) ≤ " +
									"H(site_group(R, W, «place»(insert(i, X)))) + &n * D ∧ " +
									"H(site_group(R, W, «place»(insert(i, X)))) ≤ H(site_group(R, W, «place»(X))) + &n * D",
							},
							Derive(func(e *Argument) {
								X := e.FixAs[Set[Nat]]("X")
								given := e.Conjuncts(
									e.Assume(),
									"X lies in K",
									"and misses i")
								e.Show(
									"a move costs at most a wire of i's dimension q(i)ⁿ",
									ByArith(
										prices,
										onI,
										nonzero,
										KinI,
										inM,
										endsInM,
										iInK,
										given[1],
										Read(markMove, R).At(M, H, I, K, W, x, a, b, i, X),
										Ddef,
										Scaled(e.TermAs[Real]("price_distance(R, H, a(i), b(i)) / log(&2)"), dimension)))
							}))
						placed := d.TermAs[Fun[Set[Nat], Real]]("λX:set(num). H(site_group(R, W, «place»(X)))")
						otherWindows := d.Have(
							"in particular N's differences along the marks other than i stay in their windows",
							"∀j:num. ∀X:set(num). j ∈ K ∧ j ≠ i ∧ X ⊆ K ∧ j ∉ X ⇒ «windowed»(N, j, X)",
							By(windows))
						tightened := d.Conjuncts(
							GroupPremises(
								iInK, costs, otherWindows, bound, moves, At(tightenTable, K, N, placed, lo, wd, i, n, D, w)),
							"the tightened table still bounds the price and lies below N",
							"it keeps the window of every other mark",
							"along i it carries N's difference clamped to [−D, D]")
						clamped := d.Have(
							"along i the tightened differences lie between the clamped ends of i's window",
							Statement{
								Binders: "∀X:set(num).",
								Hypotheses: []string{
									"X ⊆ K",
									"i ∉ X",
								},
								Conclusion: "«low» ≤ «tightened»(X) - «tightened»(insert(i, X)) ∧ " +
									"«tightened»(X) - «tightened»(insert(i, X)) ≤ «high»",
							},
							Derive(func(e *Argument) {
								X := e.FixAs[Set[Nat]]("X")
								given := e.Conjuncts(
									e.Assume(),
									"X lies in K",
									"and misses i")
								e.Show(
									"clamping keeps the order",
									ByArith(iInK, given[0], given[1], tightened[2].At(X), windows.At(i, X)))
							}))
						span := d.Have(
							"the clamped window lies in [−D, D] and is no wider than i's",
							"-D ≤ «low» ∧ «low» ≤ «high» ∧ «high» ≤ D ∧ «high» - «low» ≤ wd(i)",
							ByArith(costs, iWidth))
						labels := d.Have(
							"the marks carry the labels of the numbers below q(j)ⁿ",
							"∀j:num. j ∈ K ⇒ W.labels(j) = number_labels(nat_pow(q(j), n))",
							By(marks))
						spentBudgets := d.TermAs[Fun[Nat, Real]]("λj:num. &(«spent»(j))")
						unchanged := d.Have(
							"off i the budgets are unchanged",
							"∀j:num. j ∈ delete(K, i) ⇒ real_of_num(«spent»(j)) = real_of_num(k(j))",
							Derive(func(e *Argument) {
								j := e.FixAs[Nat]("j")
								inDelete := e.Assume()
								e.Show(
									"j is not i",
									By(inDelete, set_basic.InDelete.At(K, j, i)))
							}))
						spentTotal := d.Have(
							"spending one split at i leaves the budgets adding to r",
							"Σ_{j∈K} real_of_num(«spent»(j)) = real_of_num(r)",
							ByArith(
								total,
								spare,
								finiteK,
								iInK,
								unchanged,
								real_sum.Congruence.At(d.TermAs[Set[Nat]]("delete(K, i)"), spentBudgets, budgets),
								real_sum.Delete.At(K, spentBudgets, i),
								real_sum.Delete.At(K, budgets, i),
								nat_monus.SubAddCancel.At(d.TermAs[Nat]("k(i)"), d.TermAs[Nat]("1"))))

						fewer := d.Have(
							"one split spent at i: a tensor with a table below N, N's other "+
								"windows and a halved window at i costs at most the bound, less a bit",
							Statement{
								Binders: "∀J:set(num). ∀V:site_tensor(A, num). ∀p:(num → B). ∀F:(set(num) → real). ∀s u:real.",
								Hypotheses: []string{
									"K ⊆ J",
									"site_tensor_on(R, J, V)",
									"∃y:(num → num → num). V.coeff(y) ≠ R.zero",
									"∀j:num. j ∈ J ∧ j ∉ K ⇒ p(j) ∈ S",
									"∀j:num. j ∈ K ⇒ V.labels(j) = number_labels(nat_pow(q(j), n))",
									"∀X:set(num). X ⊆ K ⇒ F(X) ≤ N(X)",
									"∀X:set(num). " +
										"    X ⊆ K ⇒ " +
										"    H(site_group(R, V, λj:num. COND(j ∈ K, COND(j ∈ X, b(j), a(j)), p(j)))) ≤ &n * F(X) + u",
									"∀j:num. ∀X:set(num). j ∈ K ∧ j ≠ i ∧ X ⊆ K ∧ j ∉ X ⇒ «windowed»(F, j, X)",
									"∀X:set(num). " +
										"    X ⊆ K ∧ i ∉ X ⇒ s ≤ F(X) - F(insert(i, X)) ∧ F(X) - F(insert(i, X)) ≤ s + «halfWidth»",
								},
								Conclusion: "H(site_group(R, V, λj:num. COND(j ∈ K, z(j), p(j)))) ≤ " +
									"&n * (Σ_{X∈{X:set(num) | X ⊆ K}} μ(X) * N(X) + «errors») + «bits» - price_diversity(R, H, S) + u",
							},
							Derive(func(e *Argument) {
								J := e.FixAs[Set[Nat]]("J")
								V := e.FixAs[site_tensor.SiteTensor[A, Nat]]("V")
								p := e.FixAs[Fun[Nat, B]]("p")
								F := e.FixAs[Fun[Set[Nat], Real]]("F")
								e.FixAs[Real]("s")
								u := e.FixAs[Real]("u")
								term := e.Conjuncts(
									e.Assume(),
									"the marks are indices of V",
									"V is a tensor on J",
									"V is not zero",
									"p places the other indices at sites of S",
									"the marks carry their labels",
									"F lies below N",
									"F bounds V's endpoint prices",
									"F keeps every other mark's window",
									"and has the halved window at i")
								KinJ, onJ, nonzeroV, offMarksV, labelsV, belowN, boundV, otherWindows, windowAtI :=
									term[0], term[1], term[2], term[3], term[4], term[5], term[6], term[7], term[8]
								marked := e.Have(
									"the marks keep their endpoints, fractions and labels, the window at i halved",
									Statement{
										Binders:    "∀j:num.",
										Hypotheses: []string{"j ∈ K"},
										Conclusion: "a(j) ∈ S ∧ " +
											"b(j) ∈ S ∧ " +
											"z(j) ∈ S ∧ " +
											"&0 ≤ t(j) ∧ " +
											"t(j) ≤ &1 ∧ " +
											"price_distance(R, H, a(j), z(j)) = t(j) * price_distance(R, H, a(j), b(j)) ∧ " +
											"price_distance(R, H, z(j), b(j)) = (&1 - t(j)) * price_distance(R, H, a(j), b(j)) ∧ " +
											"1 ≤ q(j) ∧ " +
											"V.labels(j) = number_labels(nat_pow(q(j), n)) ∧ " +
											"&0 ≤ «halved»(j)",
									},
									Derive(func(f *Argument) {
										j := f.FixAs[Nat]("j")
										inK := f.Assume()
										width := f.Have(
											"the halved window has a width",
											"&0 ≤ «halved»(j)",
											ByArith(inK, marks.At(j), span, costs))
										f.Show(
											"the endpoints and fractions are the marks' own",
											By(inK, marks.At(j), labelsV.At(j), width))
									}))
								windowed := e.Have(
									"its windows, the one at i starting at s",
									Statement{
										Binders: "∀j:num. ∀X:set(num).",
										Hypotheses: []string{
											"j ∈ K",
											"X ⊆ K",
											"j ∉ X",
										},
										Conclusion: "COND(j = i, s, lo(j)) ≤ F(X) - F(insert(j, X)) ∧ " +
											"F(X) - F(insert(j, X)) ≤ COND(j = i, s, lo(j)) + «halved»(j)",
									},
									Derive(func(f *Argument) {
										f.FixAs[Nat]("j")
										f.FixAs[Set[Nat]]("X")
										given := f.Assume()
										f.Cases(f.TermAs[Bool]("j = i"))
										f.When(
											"at i, the halved window",
											func(g *Argument, atI Fact) {
												g.Show(
													"by the window at i",
													By(atI, given, windowAtI))
											})
										f.Otherwise(
											"elsewhere, the mark's own window",
											func(g *Argument, other Fact) {
												g.Show(
													"by the other windows",
													By(other, given, otherWindows))
											})
									}))
								induction := e.Have(
									"so with one split spent at i the induction bounds V at z",
									"H(site_group(R, V, λj:num. COND(j ∈ K, z(j), p(j)))) ≤ "+
										"&n * (Σ_{X∈{X:set(num) | X ⊆ K}} μ(X) * F(X) + «spentErrors») + "+
										"u + "+
										"Σ_{j∈K} &(«spent»(j)) * price_diversity(R, H, S)",
									By(
										spentTotal,
										KinJ,
										onJ,
										nonzeroV,
										offMarksV,
										marked,
										boundV,
										windowed,
										ih.At(
											e.TermAs[Fun[Nat, Nat]]("«spent»"),
											J,
											V,
											p,
											F,
											e.TermAs[Fun[Nat, Real]]("λj:num. COND(j = i, s, lo(j))"),
											e.TermAs[Fun[Nat, Real]]("«halved»"),
											u)))
								weighted := e.Have(
									"weighted by μ, F stays below N",
									"∀X:set(num). X ⊆ K ⇒ μ(X) * F(X) ≤ μ(X) * N(X)",
									Derive(func(f *Argument) {
										X := f.FixAs[Set[Nat]]("X")
										given := f.Assume()
										f.Show(
											"μ is not negative",
											ByArith(given, μNonneg.At(X), belowN.At(X)))
									}))
								mean := e.Have(
									"so F's mean under μ is at most N's",
									"Σ_{X∈{X:set(num) | X ⊆ K}} μ(X) * F(X) ≤ Σ_{X∈{X:set(num) | X ⊆ K}} μ(X) * N(X)",
									By(finiteK, finite_set.FinitePowerset.At(K), weighted, real_sum.Monotone))
								termwise := e.Have(
									"each mark's error with one split spent at i is at most its error before",
									"∀j:num. j ∈ K ⇒ «error»(«halved»(j), «spent»(j), j) ≤ «error»(wd(j), k(j), j)",
									Derive(func(f *Argument) {
										f.FixAs[Nat]("j")
										f.Assume()
										f.Cases(f.TermAs[Bool]("j = i"))
										f.When(
											"at i the halved window with one split fewer ends where the clamped one would, below i's own",
											func(g *Argument, atI Fact) {
												g.Show(
													"half the width plus η, one split fewer, is the width with the split",
													ByArith(
														atI,
														spare,
														span,
														ηDef,
														At(halvedWidth, g.TermAs[Real]("«high» - «low»"), η, g.TermAs[Nat]("k(i)")),
														real_pow.PowNonneg.At(g.TermAs[Real]("real_inv(&2)"), g.TermAs[Nat]("k(i)"))))
											})
										f.Otherwise(
											"elsewhere nothing changes",
											func(g *Argument, other Fact) {
												g.Show(
													"the same error",
													ByArith(other))
											})
									}))
								errors := e.Have(
									"so the errors with one split spent add to at most the errors before",
									"«spentErrors» ≤ «errors»",
									By(finiteK, termwise, real_sum.Monotone))
								δ := e.TermAs[Real]("price_diversity(R, H, S)")
								bits := e.Have(
									"and one bit fewer is spent",
									"Σ_{j∈K} &(«spent»(j)) * price_diversity(R, H, S) + price_diversity(R, H, S) = «bits»",
									ByArith(
										Scaled(δ, spentTotal),
										Scaled(δ, total),
										real_sum.ScalarRight.At(δ, spentBudgets, K),
										real_sum.ScalarRight.At(δ, budgets, K)))
								e.Show(
									"n is not negative",
									ByArith(induction, mean, errors, bits, real_order_ring.NumNonneg.At(n)))
							}))

						d.Cases(d.TermAs[Bool]("&0 < D"))
						d.When(
							"i moves the price: split it with a wire at the midpoint "+
								"of its clamped window, the terms η to either side",
							func(e *Argument, moving Fact) {
								split := e.Have(
									"split at i, each term of the split has one split fewer, and W "+
										"at z costs at most a bit more than the bound with one split spent",
									"H(site_group(R, W, λj:num. COND(j ∈ K, z(j), x(j)))) ≤ "+
										"&n * (Σ_{X∈{X:set(num) | X ⊆ K}} μ(X) * N(X) + «errors») + "+
										"«bits» - "+
										"price_diversity(R, H, S) + "+
										"w + "+
										"price_diversity(R, H, S)",
									By(
										prices,
										finiteS,
										inside,
										twoSites,
										positive,
										KinI,
										onI,
										nonzero,
										offMarks,
										marks,
										iInK,
										oneLabel,
										Ddef,
										ηDef,
										moving,
										span,
										tightened[0],
										tightened[1],
										clamped,
										fewer,
										At(
											Read(splitStep, R),
											M, H, S, K, a, b, z, q, n, I, W, x, N,
											e.TermAs[Fun[Set[Nat], Real]]("«tightened»"),
											lo, wd, i, D, η,
											e.TermAs[Real]("«low»"),
											e.TermAs[Real]("«high»"),
											w,
											e.TermAs[Real](
												"&n * (Σ_{X∈{X:set(num) | X ⊆ K}} μ(X) * N(X) + «errors») + «bits» - price_diversity(R, H, S)"))))
								e.Show(
									"the bit the split spends is the bit it costs",
									ByArith(split))
							})
						d.Otherwise(
							"i does not move the price: its clamped window is the point 0, and the split is spent on W itself",
							func(e *Argument, still Fact) {
								flat := e.Have(
									"D is zero, so the clamped window is the point 0",
									"«low» = &0 ∧ «high» = &0",
									ByArith(still, costs))
								pointWindow := e.Have(
									"so the tightened differences along i are 0, inside the halved window from 0",
									Statement{
										Binders:    "∀X:set(num).",
										Hypotheses: []string{"X ⊆ K", "i ∉ X"},
										Conclusion: "«low» ≤ «tightened»(X) - «tightened»(insert(i, X)) ∧ " +
											"«tightened»(X) - «tightened»(insert(i, X)) ≤ «low» + «halfWidth»",
									},
									Derive(func(f *Argument) {
										X := f.FixAs[Set[Nat]]("X")
										given := f.Assume()
										f.Show(
											"η is not negative",
											ByArith(given, clamped.At(X), flat, costs))
									}))
								spentOnW := e.Have(
									"the tightened table bounds W with one split spent",
									"H(site_group(R, W, λj:num. COND(j ∈ K, z(j), x(j)))) ≤ "+
										"&n * (Σ_{X∈{X:set(num) | X ⊆ K}} μ(X) * N(X) + «errors») + «bits» - price_diversity(R, H, S) + w",
									By(
										KinI,
										onI,
										nonzero,
										offMarks,
										labels,
										tightened[0],
										tightened[1],
										pointWindow,
										fewer.At(I, W, x, e.TermAs[Fun[Set[Nat], Real]]("«tightened»"), e.TermAs[Real]("«low»"), w)))
								e.Show(
									"a bit has a positive price",
									ByArith(spentOnW, bit))
							})
					})
			}))
		arg.Show(
			"the budgets add to the number Σ k(i)",
			Derive(func(c *Argument) {
				k := c.FixAs[Fun[Nat, Nat]]("k")
				I := c.FixAs[Set[Nat]]("I")
				W := c.FixAs[site_tensor.SiteTensor[A, Nat]]("W")
				x := c.FixAs[Fun[Nat, B]]("x")
				N := c.FixAs[Fun[Set[Nat], Real]]("N")
				lo := c.FixAs[Fun[Nat, Real]]("lo")
				wd := c.FixAs[Fun[Nat, Real]]("wd")
				w := c.FixAs[Real]("w")
				given := c.Assume()
				finiteK := c.Have(
					"K is finite, lying inside the finite I",
					"finite(K)",
					By(given, site_tensor.OnFinite, finite_set.FiniteSubset.At(K, I)))
				c.Show(
					"at the total Σ k(i) the induction gives the bound",
					By(
						given,
						finiteK,
						real_sum.RealOfNatSum.At(K, k),
						budgeted.At(c.TermAs[Nat]("sum(K, k)"), k, I, W, x, N, lo, wd, w)))
			}))
	}),
})}
