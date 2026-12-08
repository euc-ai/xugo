// one_index.go — moving one index of a tensor along a geodesic: its price is convex.

package index_convexity

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/integral_domain"
	"github.com/euc-ai/xugo/library/proofs/real/real_archimedean"
	"github.com/euc-ai/xugo/library/proofs/real/real_exp_log"
	"github.com/euc-ai/xugo/library/proofs/real/real_order_ring"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/topology/metric_space"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/index_placement"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/placed_networks"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/spectral_prices"
	"github.com/euc-ai/xugo/library/registry"
)

// oneIndexStep — moving one index of a nonzero tensor to the point c at the fraction u of the way from a to b: at every power n its price at c exceeds the mix of its prices at a and b by at most κ/n.
//
// With q labels at m, ρ the distance from a to b and h_x the price with m at
// x, a move of m between a and b changes the price by at most D = ρ log₂ q,
// so the gap h_a − h_b lies in [−D, D]. At the n-th power, renumbered, m
// carries qⁿ labels, and some degree l has the wires of degree l + 1 and
// l − 1 between a and b costing at most n·(h_a − h_b + η) and
// n·(η − (h_a − h_b)) more than its own, η = ρ log₂ 3 / n
// (ExteriorLevelWires). A wire of degree l
// on two fresh indices placed at a and b splits the power with m at c in
// two, and prices it with the wire at most the larger of the two terms'
// bounds plus the price of a bit shared by the sites. Against the wire, the
// step up to degree l + 1 over the distance from c to b and the step down
// over the distance from a to c each leave n times the mix of h_a and h_b
// plus at most ρ log₂ 3. Dividing by n leaves κ/n.
var oneIndexStep = oneIndexStepThm{family.Add(registry.ProofEntry{
	Name: "oneIndexStep",
	Key:  "prop_2b5e27f94f67dc13",
	Build: family.Theorem(Statement{
		Binders: "∀R:integral_domain_on(A). " +
			"∀M:set(B). " +
			"∀H:(site_tensor(A, B) → real). " +
			"∀I:set(num). " +
			"∀T:site_tensor(A, num). " +
			"∀p:(num → B). " +
			"∀m:num. " +
			"∀a b c:B. " +
			"∀u:real.",
		Hypotheses: []string{
			"spectral_prices(R, M, H)",
			"site_tensor_on(R, I, T)",
			"∃y:(num → num → num). T.coeff(y) ≠ R.zero",
			"m ∈ I",
			"∀i:num. i ∈ I ∧ i ≠ m ⇒ p(i) ∈ M",
			"metric_between(M, price_distance(R, H), a, b, u, c)",
			"a ≠ b",
			"2 ≤ card(T.labels(m))",
		},
		Conclusion: "∃κ:real. ∀n:num. " +
			"    1 ≤ n ⇒ " +
			"    H(site_group(R, T, λi:num. COND(i = m, c, p(i)))) ≤ " +
			"    (&1 - u) * H(site_group(R, T, λi:num. COND(i = m, a, p(i)))) + " +
			"    u * H(site_group(R, T, λi:num. COND(i = m, b, p(i)))) + " +
			"    κ / &n",
		Abbrev: Abbrev{
			{Name: "sites", Text: "{a, b, c} ∪ image(p, I ∖ {m})"},
		},
	}, func(
		arg *Argument,
		R integral_domain.IntegralDomainFact[on.R],
		M *Expr[Set[B]],
		H *Arrow[site_tensor.SiteTensor[A, B], Real],
		I *Expr[Set[Nat]],
		T *Expr[site_tensor.SiteTensor[A, Nat]],
		p *Arrow[Nat, B],
		m *Expr[Nat],
		a, b, c *Expr[B],
		u *Expr[Real],
		prices, onT, nonzeroT, mInI, others, between, aNeB, twoLabels Fact,
	) {
		ring := integral_domain.Ring.Read(R)
		ringOps := arg.TermAs[module_record.RingOps[A]]("R")
		sites := arg.TermAs[Set[B]]("«sites»")
		aInM, bInM, cInM :=
			metric_space.BetweenStartIn.Read(between),
			metric_space.BetweenEndIn.Read(between),
			metric_space.BetweenPointIn.Read(between)
		uPos, uBelowOne :=
			metric_space.BetweenFractionNonneg.Read(between),
			metric_space.BetweenFractionAtMostOne.Read(between)
		distAC, distCB :=
			metric_space.BetweenDistanceFromStart.Read(between),
			metric_space.BetweenDistanceToEnd.Read(between)

		// The wire: two fresh indices α and β, placed at a and b.
		finiteI := arg.Have(
			"T has finitely many indices",
			"finite(I)",
			By(onT, site_tensor.SiteTensorOnDef))
		α, β, fresh := arg.Unpack2As[Nat, Nat](
			GroupPremises(finiteI, At(num_segment.FiniteMissesTwo, I)), "α", "β")
		freshParts := arg.Conjuncts(
			fresh,
			"α is not an index of T",
			"nor is β",
			"and they differ")
		w, wDef := arg.LetAs[Fun[Nat, B]]("w", "λi:num. COND(i = α, a, COND(i = β, b, p(i)))")
		ends := arg.Have(
			"w puts α at a and β at b",
			"w(α) = a ∧ w(β) = b",
			By(wDef, freshParts[2]))
		agree := arg.Have(
			"on the indices of T, w places as p does",
			"∀i:num. i ∈ I ⇒ w(i) = p(i)",
			By(wDef, freshParts[0], freshParts[1]))
		sameT := arg.Have(
			"with m at any x, T placed through w is T placed through p",
			"∀x:B. "+
				"    site_group(R, T, λi:num. COND(i = m, x, w(i))) = "+
				"    site_group(R, T, λi:num. COND(i = m, x, p(i)))",
			Derive(func(d *Argument) {
				d.FixAs[B]("x")
				onIndices := d.Have(
					"the two placements agree on the indices of T",
					"∀i:num. i ∈ I ⇒ COND(i = m, x, w(i)) = COND(i = m, x, p(i))",
					By(agree))
				d.Show(
					"and T, with the one trivial label off its indices, sees a placement only on them",
					By(onT, site_tensor.SiteTensorOnDef, onIndices, index_placement.GroupCongruence))
			}))
		inside := arg.Have(
			"with m at a site of M, w places every index of T in M",
			"∀x:B. x ∈ M ⇒ image(λi:num. COND(i = m, x, w(i)), I) ⊆ M",
			BySets(agree, others))

		// The sites the split runs over: a, b, c and those of the other indices.
		twoSites := arg.Have(
			"a and b are two distinct sites of M",
			"∃e f:B. e ∈ M ∧ f ∈ M ∧ e ≠ f",
			By(aInM, bInM, aNeB))
		finiteS := arg.Have(
			"the sites are finitely many",
			"finite(«sites»)",
			By(
				finiteI,
				finite_set.FiniteUnion,
				finite_set.FiniteImage,
				finite_set.FiniteDiff,
				finite_set.FiniteInsert,
				finite_set.FiniteSing))
		sInM := arg.Have(
			"the sites lie in M",
			"«sites» ⊆ M",
			BySets(others, aInM, bInM, cInM))
		inS := arg.Have(
			"a, b and c are among the sites",
			"a ∈ «sites» ∧ b ∈ «sites» ∧ c ∈ «sites»",
			BySets())
		wInS := arg.Have(
			"w places each index of T but m at one of the sites",
			"∀i:num. i ∈ I ∧ i ≠ m ⇒ w(i) ∈ «sites»",
			BySets(agree))
		twoInS := arg.Have(
			"a and b are two distinct sites",
			"∃e f:B. e ∈ «sites» ∧ f ∈ «sites» ∧ e ≠ f",
			By(aNeB, inS))

		// The quantities of the estimate.
		finiteLabels := arg.Have(
			"T has finitely many labels at m",
			"finite(T.labels(m))",
			By(onT, site_tensor.SiteTensorOnDef))
		q, qDef := arg.LetAs[Nat]("q", "card(T.labels(m))")
		ρ, ρDef := arg.LetAs[Real]("ρ", "price_distance(R, H, a, b)")
		_, hADef := arg.LetAs[Real]("h_a", "H(site_group(R, T, λi:num. COND(i = m, a, p(i))))")
		_, hBDef := arg.LetAs[Real]("h_b", "H(site_group(R, T, λi:num. COND(i = m, b, p(i))))")
		_, hCDef := arg.LetAs[Real]("h_c", "H(site_group(R, T, λi:num. COND(i = m, c, p(i))))")
		metric := spectral_prices.PriceMetric.Read(prices)
		apart := arg.Have(
			"a and b are distinct, so ρ is positive",
			"&0 < ρ",
			ByArith(
				aNeB,
				ρDef,
				aInM,
				bInM,
				Read(metric_space.DistNonneg, metric).At(a, b),
				Read(metric_space.DistZeroIff, metric).At(a, b)))
		logTwo := arg.Have(
			"2 exceeds 1, so its log is positive",
			"&0 < log(&2)",
			By(real_exp_log.LogPos.At(arg.TermAs[Real]("&2"))))
		logQ := arg.Have(
			"q is at least 2, so log q is positive",
			"&0 < log(&q)",
			ByArith(twoLabels, real_exp_log.LogPos.At(arg.TermAs[Real]("&q"))))
		_, DDef := arg.LetAs[Real]("D", "ρ * log(&q) / log(&2)")
		upFromB := arg.Have(
			"moving m from b to a raises the price by at most D",
			"h_a ≤ h_b + D",
			ByArith(
				prices,
				onT,
				nonzeroT,
				mInI,
				others,
				aInM,
				bInM,
				qDef,
				DDef,
				hADef,
				hBDef,
				ρDef,
				Read(placed_networks.PlacedIndexMove, R).At(M, H, I, T, p, m, a, b)))
		upFromA := arg.Have(
			"and moving it from a to b, the distance being symmetric, by at most D",
			"h_b ≤ h_a + D",
			ByArith(
				prices,
				onT,
				nonzeroT,
				mInI,
				others,
				aInM,
				bInM,
				qDef,
				DDef,
				hADef,
				hBDef,
				ρDef,
				Read(placed_networks.PlacedIndexMove, R).At(M, H, I, T, p, m, b, a),
				spectral_prices.PriceDistanceSym.At(ringOps, H, a, b)))
		positive := arg.Have(
			"D is positive",
			"&0 < D",
			ByArith(DDef, apart, logQ, logTwo))
		gap := arg.Have(
			"so the gap h_a − h_b lies between −D and D",
			"-D ≤ h_a - h_b ∧ h_a - h_b ≤ D",
			ByArith(upFromB, upFromA))
		bits := arg.Have(
			"ρ / log 2, the distance in bits, is positive",
			"&0 < ρ / log(&2)",
			ByArith(apart, logTwo))
		weights := arg.Have(
			"the weights the split puts on its two sides, and ρ log₂ 3, are not negative",
			"&0 ≤ (&1 - u) * ρ / log(&2) ∧ &0 ≤ u * ρ / log(&2) ∧ &0 ≤ ρ * log(&3) / log(&2)",
			ByArith(uBelowOne, uPos, bits, real_exp_log.LogNonneg.At(arg.TermAs[Real]("&3"))))
		κ, κDef := arg.LetAs[Real]("κ", "ρ * log(&3) / log(&2) + price_diversity(R, H, «sites»)")
		arg.Take(κ)

		// At the n-th power.
		n := arg.FixAs[Nat]("n")
		atLeastOne := arg.Assume()
		power := arg.TermAs[site_tensor.SiteTensor[A, Nat]]("«power»")
		powerOn := arg.Have(
			"Tⁿ is a tensor on I",
			"site_tensor_on(R, I, «power»)",
			By(onT, Read(site_tensor.PowerOn, ring).At(I, T, n)))
		powerNonzero := arg.Have(
			"and it is nonzero",
			"∃y:(num → num → num). «power».coeff(y) ≠ R.zero",
			By(onT, nonzeroT, Read(site_tensor.PowerNonzero, R).At(I, T, n)))
		V, numbered := arg.UnpackAs[site_tensor.SiteTensor[A, Nat]](
			GroupPremises(
				prices,
				twoSites,
				powerOn,
				powerNonzero,
				Read(placed_networks.PlacedNumbering, ring).At(M, H, I, power)),
			"V")
		twin := arg.Conjuncts(
			numbered,
			"V is a tensor on I",
			"V is nonzero",
			"its labels at each index are the first numbers",
			"and placed in M it costs what Tⁿ costs")
		labelsM := arg.Have(
			"at m, V carries the labels of 0, …, qⁿ − 1",
			"V.labels(m) = number_labels(q ^ n)",
			By(finiteLabels, twin[2], qDef, mInI, At(site_tensor.PowerLabelsCard, ringOps, T, n, m)))
		priced := arg.Have(
			"placed through w with m at a site x of M, V costs n times T with m at x",
			Statement{
				Binders:    "∀x:B.",
				Hypotheses: []string{"x ∈ M"},
				Conclusion: "H(site_group(R, V, λi:num. COND(i = m, x, w(i)))) = " +
					"&n * H(site_group(R, T, λi:num. COND(i = m, x, p(i))))",
			},
			Derive(func(d *Argument) {
				x := d.FixAs[B]("x")
				xInM := d.Assume()
				placed := d.TermAs[Fun[Nat, B]]("λi:num. COND(i = m, x, w(i))")
				d.Show(
					"V costs what Tⁿ costs, n times T, placed through w as through p",
					By(
						xInM,
						inside.At(x),
						sameT.At(x),
						twin[3].At(placed),
						prices,
						twoSites,
						onT,
						nonzeroT,
						Read(placed_networks.PlacedPowerPrice, R).At(M, H, I, T, placed, n)))
			}))
		Q := arg.TermAs[Nat]("q ^ n")
		spelled := arg.Have(
			"so the cost ρ·log₂ q of the wire is positive and bounds the gap both ways",
			"&0 < ρ * log(&q) / log(&2) ∧ "+
				"-(ρ * log(&q) / log(&2)) ≤ h_a - h_b ∧ "+
				"h_a - h_b ≤ ρ * log(&q) / log(&2)",
			ByArith(DDef, positive, gap))
		l, level := arg.UnpackAs[Nat](
			GroupPremises(
				twoLabels,
				atLeastOne,
				spelled,
				At(placed_networks.ExteriorLevelWires, q, n, ρ, arg.TermAs[Real]("h_a - h_b"))),
			"l")
		degree := arg.Conjuncts(
			level,
			"l is at least 1",
			"and at most qⁿ − 1",
			"the wire of degree l + 1 costs at most n·(h_a − "+
				"h_b) plus the slack more than the wire of degree l",
			"and the wire of degree l − 1 at most the slack less n·(h_a − h_b) more")
		atMost := arg.Have(
			"so l is at most qⁿ",
			"l ≤ q ^ n",
			ByArith(degree[1]))
		_, ΛDef := arg.LetAs[Fun[Nat, Real]]("Λ", "λj:num. log(&(binomial(q ^ n, j)))")
		up := arg.Have(
			"the step up to degree l + 1, weighed by the distance from c to b",
			"(&1 - u) * ρ * (Λ(l + 1) - Λ(l)) / log(&2) ≤ "+
				"(&1 - u) * (ρ * log(&3) / log(&2) + &n * (h_a - h_b))",
			ByArith(
				ΛDef,
				atLeastOne,
				uBelowOne,
				real_order_ring.LessEqMulLeft.At(
					arg.TermAs[Real]("&1 - u"),
					arg.TermAs[Real]("ρ * (log(&(binomial(q ^ n, l + 1))) - log(&(binomial(q ^ n, l)))) / log(&2)"),
					arg.TermAs[Real]("&n * (h_a - h_b + ρ * log(&3) / log(&2) / &n)")),
				degree[2]))
		down := arg.Have(
			"the step down to degree l − 1, weighed by the distance from a to c",
			"u * ρ * (Λ(l - 1) - Λ(l)) / log(&2) ≤ u * (ρ * log(&3) / log(&2) - &n * (h_a - h_b))",
			ByArith(
				ΛDef,
				atLeastOne,
				uPos,
				real_order_ring.LessEqMulLeft.At(
					arg.TermAs[Real]("u"),
					arg.TermAs[Real]("ρ * (log(&(binomial(q ^ n, l - 1))) - log(&(binomial(q ^ n, l)))) / log(&2)"),
					arg.TermAs[Real]("&n * (ρ * log(&3) / log(&2) / &n - (h_a - h_b))")),
				degree[3]))
		split := arg.Have(
			"the exterior split at degree l, its tensors read at the prices of T",
			"&n * h_c + ρ * Λ(l) / log(&2) ≤ "+
				"max(&n * h_b + u * ρ * Λ(l) / log(&2) + (&1 - u) * ρ * Λ(l + 1) / log(&2), "+
				"    &n * h_a + u * ρ * Λ(l - 1) / log(&2) + (&1 - u) * ρ * Λ(l) / log(&2)) + "+
				"price_diversity(R, H, «sites»)",
			By(
				GroupPremises(
					prices,
					finiteS,
					sInM,
					twoInS,
					twin[0],
					twin[1],
					mInI,
					freshParts[0],
					freshParts[1],
					freshParts[2],
					labelsM,
					atMost,
					wInS,
					ends,
					inS,
					Read(splitPrice, R).At(M, H, sites, I, V, w, m, α, β, Q, l, a, b, c)),
				ΛDef,
				priced.At(a),
				priced.At(b),
				priced.At(c),
				aInM,
				bInM,
				cInM,
				hADef,
				hBDef,
				hCDef,
				ρDef,
				distAC,
				distCB))
		atPower := arg.Have(
			"so n h_c exceeds n times the mix of h_a and h_b by at most κ",
			"&n * h_c ≤ &n * ((&1 - u) * h_a + u * h_b) + κ",
			ByArith(split, up, down, weights, uPos, uBelowOne, κDef))
		cancel := arg.Have(
			"n is positive, so κ / n times n is κ",
			"κ / &n * &n = κ",
			ByArith(atLeastOne))
		arg.Show(
			"dividing by n leaves κ / n over the mix",
			ByArith(atPower, cancel, atLeastOne))
	}),
})}

// OneIndexConvexity — moving one index of a nonzero tensor to the point c at the fraction u of the way from a to b: its price at c is at most (1 − u) times its price at a plus u times its price at b.
//
// Write h_x for the price with m at x. Where a = b, c lies at distance 0 from
// a, so it is a and the three prices are one. Where m carries at least two
// labels, oneIndexStep puts h_c within κ/n of the mix at every power n, so n
// times the excess of h_c over the mix is at most κ for every n, and the
// excess is not positive (NonposOfBoundedMultiples).
// Where m carries one label, log 1 = 0 and PlacedIndexMove moves m for nothing, so
// h_c is at most h_a and at most h_b.
var OneIndexConvexity = oneIndexConvexityThm{family.Add(registry.ProofEntry{
	Name: "OneIndexConvexity",
	Key:  "prop_a61b95c550e8dcfb",
	Build: family.Theorem(Statement{
		Binders: "∀R:integral_domain_on(A). " +
			"∀M:set(B). " +
			"∀H:(site_tensor(A, B) → real). " +
			"∀I:set(num). " +
			"∀T:site_tensor(A, num). " +
			"∀p:(num → B). " +
			"∀m:num. " +
			"∀a b c:B. " +
			"∀u:real.",
		Hypotheses: []string{
			"spectral_prices(R, M, H)",
			"site_tensor_on(R, I, T)",
			"∃y:(num → num → num). T.coeff(y) ≠ R.zero",
			"m ∈ I",
			"∀i:num. i ∈ I ∧ i ≠ m ⇒ p(i) ∈ M",
			"metric_between(M, price_distance(R, H), a, b, u, c)",
		},
		Conclusion: "H(site_group(R, T, λi:num. COND(i = m, c, p(i)))) ≤ " +
			"(&1 - u) * H(site_group(R, T, λi:num. COND(i = m, a, p(i)))) + " +
			"u * H(site_group(R, T, λi:num. COND(i = m, b, p(i))))",
	}, func(
		arg *Argument,
		R integral_domain.IntegralDomainFact[on.R],
		M *Expr[Set[B]],
		H *Arrow[site_tensor.SiteTensor[A, B], Real],
		I *Expr[Set[Nat]],
		T *Expr[site_tensor.SiteTensor[A, Nat]],
		p *Arrow[Nat, B],
		m *Expr[Nat],
		a, b, c *Expr[B],
		u *Expr[Real],
		prices, onT, nonzeroT, mInI, others, between Fact,
	) {
		aInM, bInM, cInM :=
			metric_space.BetweenStartIn.Read(between),
			metric_space.BetweenEndIn.Read(between),
			metric_space.BetweenPointIn.Read(between)
		uPos, uBelowOne :=
			metric_space.BetweenFractionNonneg.Read(between),
			metric_space.BetweenFractionAtMostOne.Read(between)
		_, hADef := arg.LetAs[Real]("h_a", "H(site_group(R, T, λi:num. COND(i = m, a, p(i))))")
		_, hBDef := arg.LetAs[Real]("h_b", "H(site_group(R, T, λi:num. COND(i = m, b, p(i))))")
		hC, hCDef := arg.LetAs[Real]("h_c", "H(site_group(R, T, λi:num. COND(i = m, c, p(i))))")
		arg.Cases(arg.Term("a = b"))
		arg.When(
			"where a = b, c lies at distance u · 0 from a, so it is a and the three prices are one",
			func(d *Argument, same Fact) {
				metric := spectral_prices.PriceMetric.Read(prices)
				atA := d.Have(
					"the distance from a to c is u times the distance from a to itself, which is 0, so c is a",
					"c = a",
					ByArith(
						same,
						metric_space.BetweenDistanceFromStart.Read(between),
						aInM,
						bInM,
						cInM,
						Read(metric_space.DistZeroIff, metric).At(a, b),
						Read(metric_space.DistZeroIff, metric).At(a, c)))
				d.Show(
					"so h_a, h_b and h_c are the one price with m at b, and (1 − u) + u = 1",
					atA.Rw(),
					same.Rw(),
					ByArith(hADef, hBDef, hCDef))
			})
		arg.Otherwise(
			"where a ≠ b, the number of labels at m decides",
			func(d *Argument, apart Fact) {
				d.Cases(d.Term("2 ≤ card(T.labels(m))"))
				d.When(
					"m carries at least two labels: h_c exceeds the mix by at most κ/n at every power n",
					func(e *Argument, twoLabels Fact) {
						κ, step := e.UnpackAs[Real](
							GroupPremises(
								prices,
								onT,
								nonzeroT,
								mInI,
								others,
								between,
								apart,
								twoLabels,
								Read(oneIndexStep, R).At(M, H, I, T, p, m, a, b, c, u)),
							"κ")
						bounded := e.Have(
							"at every power n the excess of h_c over the mix is at most κ/n, so n times it is at most κ",
							"∀n:num. 1 ≤ n ⇒ &n * (h_c - ((&1 - u) * h_a + u * h_b)) ≤ κ",
							Derive(func(f *Argument) {
								n := f.FixAs[Nat]("n")
								atLeastOne := f.Assume()
								f.Show(
									"multiply the bound at the power n by n",
									ByArith(
										atLeastOne,
										hADef,
										hBDef,
										hCDef,
										step.At(n),
										real_order_ring.LessEqMulLeft.At(
											f.TermAs[Real]("&n"),
											hC,
											f.TermAs[Real]("(&1 - u) * h_a + u * h_b + κ / &n"))))
							}))
						e.Show(
							"so the excess is not positive, by the Archimedean property",
							ByArith(
								bounded,
								real_archimedean.NonposOfBoundedMultiples.At(
									e.TermAs[Real]("h_c - ((&1 - u) * h_a + u * h_b)"), κ)))
					})
				d.Otherwise(
					"m carries a single label: moving it costs nothing",
					func(e *Argument, fewLabels Fact) {
						ringOps := e.TermAs[module_record.RingOps[A]]("R")
						one := e.Have(
							"T is nonzero, so m carries a label, and so exactly one",
							"card(T.labels(m)) = 1",
							ByArith(fewLabels, onT, nonzeroT, mInI, At(site_tensor.NonzeroLabelled, ringOps, I, T, m)))
						free := e.Have(
							"log 1 = 0, so moving m from c to a, or from c to b, raises the price by nothing",
							"h_c ≤ h_a ∧ h_c ≤ h_b",
							ByArith(
								one,
								hADef,
								hBDef,
								hCDef,
								prices,
								onT,
								nonzeroT,
								mInI,
								others,
								cInM,
								aInM,
								bInM,
								Read(placed_networks.PlacedIndexMove, R).At(M, H, I, T, p, m, c, a),
								Read(placed_networks.PlacedIndexMove, R).At(M, H, I, T, p, m, c, b),
								real_exp_log.LogOne))
						e.Show(
							"h_c lies below both h_a and h_b, so below their mix",
							ByArith(free, uPos, uBelowOne))
					})
			})
	}),
})}
