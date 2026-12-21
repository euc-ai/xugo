package placement_convexity

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/integral_domain"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/real/real_exp_log"
	"github.com/euc-ai/xugo/library/proofs/real/real_sgn_abs"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/index_placement"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/placed_networks"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/spectral_prices"
	"github.com/euc-ai/xugo/library/registry"
)

// JointMotion — moving the marked indices of a nonzero tensor over an integral domain from x to y
// changes its price, times log 2, by at most the sum of their displacements weighted by the logs
// of their dimensions, and moving each of them the same fraction t of the way puts the price at
// most at the combination of the endpoint prices with weights 1 − t and t: the first moves one
// index at a time and adds the costs, the second is CommonFractionConvexity.
var JointMotion = jointMotionThm{family.Add(registry.ProofEntry{
	Name: "JointMotion",
	Key:  "prop_5f1f0f993356133d",
	Reading: "Moving the marked indices of a nonzero tensor changes its price, times " +
		"log 2, by at most the sum of their displacements weighted by the logs of their " +
		"dimensions. Motion with a common interpolation parameter is jointly convex.",
	Build: family.Sections(Statement{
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
		Conclusion: "|H(site_group(R, T, x)) - H(site_group(R, T, y))| * log(&2) ≤ " +
			"Σ_{i∈I} price_distance(R, H, x(i), y(i)) * log(&card(T.labels(i))) ∧ " +
			"H(site_group(R, T, z)) ≤ (&1 - t) * H(site_group(R, T, x)) + t * H(site_group(R, T, y))",
		Abbrev: Abbrev{
			{Name: "price", Text: "λu:(num → B). H(site_group(R, T, u))"},
			{Name: "moved", Text: "λJ:set(num). λp q:(num → B). λi:num. COND(i ∈ J, q(i), p(i))"},
			{Name: "cost", Text: "λp q:(num → B). λi:num. " +
				"    price_distance(R, H, p(i), q(i)) * log(&card(T.labels(i)))"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		displacement := ctx.Lemma(Statement{
			Binders: "∀R:integral_domain_on(A). " +
				"∀M:set(B). " +
				"∀H:(site_tensor(A, B) → real). " +
				"∀I:set(num). " +
				"∀T:site_tensor(A, num). " +
				"∀p q:(num → B). " +
				"∀J:set(num).",
			Hypotheses: []string{
				"spectral_prices(R, M, H)",
				"site_tensor_on(R, I, T)",
				"site_nonzero(R, T)",
				"∀i:num. i ∈ I ⇒ p(i) ∈ M ∧ q(i) ∈ M",
				"finite(J)",
				"J ⊆ I",
			},
			Conclusion: "(«price»(p) - «price»(«moved»(J, p, q))) * log(&2) ≤ Σ_{i∈J} «cost»(p, q, i)",
		}, func(
			a *Argument,
			R integral_domain.IntegralDomainFact[on.R],
			M *Expr[Set[B]],
			H *Arrow[SiteTensor[A, B], Real],
			I *Expr[Set[Nat]],
			T *Expr[SiteTensor[A, Nat]],
			p, q *Arrow[Nat, B],
			J *Expr[Set[Nat]],
			prices, onT, nonzero, endpoints, finiteJ, contained Fact,
		) {
			a.Show(
				"add the cost of moving one marked index at a time",
				ByInduction(finite_set.FiniteInductFresh, finiteJ, Generalizing(contained),
					Case(
						"with no index moved the price is unchanged and the sum is zero",
						Derive(func(b *Argument) {
							b.Assume()
							b.Show(
								"both sides vanish",
								Simp(Fwd(set_basic.NotInEmpty), Fwd(real_sum.Clauses)),
								ByArith())
						})),
					Case(
						"move one fresh index after the indices already in the subset",
						Derive(func(b *Argument) {
							m := b.FixAs[Nat]("m")
							b.FixAs[Set[Nat]]("K")
							step := b.Conjuncts(
								b.Assume(),
								"the bound for K",
								"m has yet to move",
								"K is finite")
							insertIn := b.Assume()
							insertParts := b.Have(
								"m and the indices moved before it are all in I",
								"m ∈ I ∧ K ⊆ I",
								By(insertIn, set_order.InsertSubset.At(b.TermAs[Set[Nat]]("K"), I, m)))
							parts := b.Conjuncts(
								insertParts,
								"m is an index of T",
								"the indices of K belong to I")
							mIn, kIn := parts[0], parts[1]

							still := b.Have(
								"putting m back at p(m) leaves the placement on K",
								"(λi:num. COND(i = m, p(m), «moved»(K, p, q, i))) = «moved»(K, p, q)",
								By(step[1]))
							moved := b.Have(
								"putting m at q(m) gives the placement on the enlarged subset",
								"(λi:num. COND(i = m, q(m), «moved»(K, p, q, i))) = «moved»(insert(m, K), p, q)",
								BySets())
							sites := b.Have(
								"all the other indices are at sites of M",
								"∀i:num. i ∈ I ∧ i ≠ m ⇒ «moved»(K, p, q, i) ∈ M",
								By(endpoints))
							move := b.Have(
								"moving m lowers the price by at most its own cost in bits",
								"«price»(«moved»(K, p, q)) ≤ «price»(«moved»(insert(m, K), p, q)) + «cost»(p, q, m) / log(&2)",
								By(
									prices,
									onT,
									nonzero,
									mIn,
									endpoints.At(m),
									sites,
									still,
									moved,
									placed_networks.PlacedIndexMove.Read(R).At(M, H, I, T,
										b.TermAs[Fun[Nat, B]]("«moved»(K, p, q)"), m, p.Apply(m), q.Apply(m))))
							one := b.Have(
								"log two is positive, so multiplying that bound by it bounds the scaled difference",
								"(«price»(«moved»(K, p, q)) - «price»(«moved»(insert(m, K), p, q))) * log(&2) ≤ «cost»(p, q, m)",
								ByArith(real_exp_log.LogPos.At(b.TermAs[Real]("&2")), move))
							b.Show(
								"add the cost of m to the bound for K",
								Simp(Fwd(real_sum.Clauses)),
								ByArith(one, step[0], kIn))
						}))))
		})

		return ctx.Theorem(headline, func(
			a *Argument,
			R integral_domain.IntegralDomainFact[on.R],
			M *Expr[Set[B]],
			H *Arrow[SiteTensor[A, B], Real],
			I *Expr[Set[Nat]],
			T *Expr[SiteTensor[A, Nat]],
			x, y, z *Arrow[Nat, B],
			t *Expr[Real],
			prices, onT, nonzeroT, tNonneg, tAtMostOne, geodesics Fact,
		) {
			ringOps := a.TermAs[RingOps[A]]("R")
			finiteI := a.Have(
				"T has finitely many marked indices",
				"finite(I)",
				By(onT, site_tensor.OnFinite.At(ringOps, I, T)))
			outside := a.Have(
				"labels outside I are trivial",
				"∀i:num. i ∉ I ⇒ T.labels(i) = {λk:num. 0}",
				By(onT, site_tensor.OnOutside))
			a.Show(
				"bound the displacement and the common interpolation",
				SplitConj(
					Case(
						"the displacement bound in both directions",
						Derive(func(b *Argument) {
							endpointsIn := b.Have(
								"both endpoints are in M at every marked index",
								"∀i:num. i ∈ I ⇒ x(i) ∈ M ∧ y(i) ∈ M",
								By(geodesics))
							allIn := b.Have(
								"the move may include every marked index",
								"I ⊆ I",
								By(set_order.SubsetRefl))
							toY := b.Have(
								"after moving every marked index from x to y the tensor is grouped by y",
								"site_group(R, T, «moved»(I, x, y)) = site_group(R, T, y)",
								By(
									outside,
									index_placement.GroupCongruence.At(ringOps, I, T, b.TermAs[Fun[Nat, B]]("«moved»(I, x, y)"), y)))
							toX := b.Have(
								"the reverse move groups the tensor by x",
								"site_group(R, T, «moved»(I, y, x)) = site_group(R, T, x)",
								By(
									outside,
									index_placement.GroupCongruence.At(ringOps, I, T, b.TermAs[Fun[Nat, B]]("«moved»(I, y, x)"), x)))
							forward := b.Have(
								"sum the forward displacements",
								"(«price»(x) - «price»(y)) * log(&2) ≤ Σ_{i∈I} «cost»(x, y, i)",
								By(
									prices,
									onT,
									nonzeroT,
									endpointsIn,
									finiteI,
									allIn,
									toY,
									Read(displacement, R).At(M, H, I, T, x, y, I)))
							backward := b.Have(
								"sum the reverse displacements, which use the same sites",
								"(«price»(y) - «price»(x)) * log(&2) ≤ Σ_{i∈I} «cost»(y, x, i)",
								By(
									prices,
									onT,
									nonzeroT,
									endpointsIn,
									finiteI,
									allIn,
									toX,
									Read(displacement, R).At(M, H, I, T, y, x, I)))
							sameCost := b.Have(
								"reversing each distance leaves the sum unchanged",
								"(Σ_{i∈I} «cost»(y, x, i)) = Σ_{i∈I} «cost»(x, y, i)",
								Derive(func(c *Argument) {
									sameLeg := c.Have(
										"the cost of each index is symmetric",
										"∀i:num. i ∈ I ⇒ «cost»(y, x, i) = «cost»(x, y, i)",
										Simp(Fwd(spectral_prices.PriceDistanceSym)),
										Basic())
									c.Show(
										"the summands agree on I",
										By(
											sameLeg,
											real_sum.Congruence.At(I,
												c.TermAs[Fun[Nat, Real]]("«cost»(y, x)"),
												c.TermAs[Fun[Nat, Real]]("«cost»(x, y)"))))
								}))
							b.Cases(b.TermAs[Bool]("&0 ≤ «price»(x) - «price»(y)"))
							b.When(
								"the first grouping has the larger price",
								Simp(Fwd(real_sgn_abs.RealAbsDef)),
								By(forward))
							b.Otherwise(
								"the second grouping has the larger price",
								Simp(Fwd(real_sgn_abs.RealAbsDef)),
								ByArith(backward, sameCost))
						})),
					Case(
						"the shared interpolation fraction gives joint convexity",
						By(
							prices,
							onT,
							nonzeroT,
							tNonneg,
							tAtMostOne,
							geodesics,
							CommonFractionConvexity.Read(R).At(M, H, I, T, x, y, z, t)))))
		})
	}),
})}
