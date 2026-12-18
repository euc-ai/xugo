package tensor_spectrum_geometry

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/real/real_exp_log"
	"github.com/euc-ai/xugo/library/proofs/real/real_order_field"
	"github.com/euc-ai/xugo/library/proofs/real/real_ring"
	"github.com/euc-ai/xugo/library/proofs/real/real_sgn_abs"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/proofs/topology/metric_space"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/index_placement"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/placed_networks"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/placement_convexity"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/spectral_prices"
	"github.com/euc-ai/xugo/library/registry"
)

// JointMotion — the log-dimension weighted displacement bound and the convexity
// of the tensor price along simultaneous motion at a common fraction.
var JointMotion = jointMotionThm{family.Add(registry.ProofEntry{
	Name: "JointMotion",
	Key:  "prop_8bfd8b673c920d93",
	Reading: "Moving the legs of a nonzero tensor changes its price by at " +
		"most the sum of displacements weighted by log dimensions, in consistent " +
		"units. Motion with a common interpolation parameter is jointly convex.",
	Build: family.Sections(Statement{
		Binders: "∀R:ring_ops(A). " +
			"∀M:set(B). " +
			"∀H:(site_tensor(A, B) → real). " +
			"∀I:set(num). " +
			"∀T:site_tensor(A, num). " +
			"∀x y z:(num → B). " +
			"∀t:real.",
		Hypotheses: []string{
			"∃F:field_ops(A). field_on(F) ∧ R = field_ring(F)",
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
			{Name: "corners", Text: "{X:set(num) | X ⊆ I}"},
			{Name: "weight", Text: "λX:set(num). COND(X = ∅, &1 - t, COND(X = I, t, &0))"},
			{Name: "corner", Text: "λX:set(num). λj:num. COND(j ∈ I, COND(j ∈ X, y(j), x(j)), x(j))"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		displacement := ctx.Lemma(Statement{
			Binders: "∀R:ring_ops(A). " +
				"∀M:set(B). " +
				"∀H:(site_tensor(A, B) → real). " +
				"∀I:set(num). " +
				"∀T:site_tensor(A, num). " +
				"∀p q:(num → B). " +
				"∀J:set(num).",
			Hypotheses: []string{
				"integral_domain_on(R)",
				"spectral_prices(R, M, H)",
				"site_tensor_on(R, I, T)",
				"site_nonzero(R, T)",
				"∀i:num. i ∈ I ⇒ p(i) ∈ M ∧ q(i) ∈ M",
				"finite(J)",
				"J ⊆ I",
			},
			Conclusion: "(«price»(p) - «price»(«moved»(J, p, q))) * log(&2) ≤ Σ_{i∈J} «cost»(p, q, i)",
		}, func(a *Argument, R *Expr[RingOps[A]], M *Expr[Set[B]], H *Arrow[SiteTensor[A, B], Real],
			I *Expr[Set[Nat]], T *Expr[SiteTensor[A, Nat]], p, q *Arrow[Nat, B], J *Expr[Set[Nat]],
			domain, prices, onT, nonzero, endpoints, finiteJ, contained Fact) {
			logPositive := a.Have(
				"log two is positive",
				"&0 < log(&2)",
				By(real_exp_log.LogPos.At(a.TermAs[Real]("&2"))))
			a.Show(
				"add the cost of moving one leg at a time",
				ByInduction(finite_set.FiniteInductFresh, finiteJ, Generalizing(contained),
					Case(
						"with no moved legs the price is unchanged and the sum is zero",
						Derive(func(b *Argument) {
							b.Assume()
							b.Show(
								"both sides vanish",
								Simp(Fwd(set_basic.NotInEmpty), Fwd(real_sum.Clauses)),
								ByArith())
						})),
					Case(
						"move one fresh leg after the legs already in the subset",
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
								"m and the previously moved legs are all in I",
								"m ∈ I ∧ K ⊆ I",
								By(insertIn, set_order.InsertSubset.At(b.TermAs[Set[Nat]]("K"), I, m)))
							parts := b.Conjuncts(
								insertParts,
								"m is a leg of T",
								"the legs of K belong to I")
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
								"all the other legs are at sites of M",
								"∀i:num. i ∈ I ∧ i ≠ m ⇒ «moved»(K, p, q, i) ∈ M",
								By(endpoints))
							move := b.Have(
								"moving m lowers the price by at most the one-leg bound in bits",
								"«price»(«moved»(K, p, q)) ≤ «price»(«moved»(insert(m, K), p, q)) + «cost»(p, q, m) / log(&2)",
								By(
									domain,
									prices,
									onT,
									nonzero,
									mIn,
									endpoints.At(m),
									sites,
									still,
									moved,
									placed_networks.PlacedIndexMove.At(R, M, H, I, T,
										b.TermAs[Fun[Nat, B]]("«moved»(K, p, q)"), m, p.Apply(m), q.Apply(m))))
							bits := b.Have(
								"the one-leg difference has the same bound",
								"«price»(«moved»(K, p, q)) - «price»(«moved»(insert(m, K), p, q)) ≤ «cost»(p, q, m) / log(&2)",
								ByArith(move))
							leg := b.Have(
								"multiply by log two to bound the scaled difference",
								"(«price»(«moved»(K, p, q)) - «price»(«moved»(insert(m, K), p, q))) * log(&2) ≤ «cost»(p, q, m)",
								By(
									logPositive,
									bits,
									real_order_field.LessEqDivMulLeft.At(
										b.TermAs[Real]("«price»(«moved»(K, p, q)) - «price»(«moved»(insert(m, K), p, q))"),
										b.TermAs[Real]("«cost»(p, q, m)"), b.TermAs[Real]("log(&2)"))))
							b.Show(
								"add the one-leg cost to the bound for K",
								Simp(Fwd(real_sum.Clauses)),
								ByArith(leg, step[0], kIn))
						}))))
		})

		return ctx.Theorem(headline, func(
			a *Argument,
			R *Expr[RingOps[A]],
			M *Expr[Set[B]],
			H *Arrow[SiteTensor[A, B], Real],
			I *Expr[Set[Nat]],
			T *Expr[SiteTensor[A, Nat]],
			x, y, z *Arrow[Nat, B],
			t *Expr[Real],
			fieldExists, prices, onT, nonzeroT, tNonneg, tAtMostOne, geodesics Fact,
		) {
			F, fieldRing := a.UnpackAs[FieldOps[A]](fieldExists, "F")
			domain := a.Have(
				"the ring underlying the field is an integral domain",
				"integral_domain_on(R)",
				By(Normalized, fieldRing, field.FieldIntegralDomain.At(F)))
			nonzero := a.Unfolded(nonzeroT, site_tensor.SiteNonzeroDef)
			finiteI := a.Have(
				"T has finitely many legs",
				"finite(I)",
				By(onT, site_tensor.OnFinite.At(R, I, T)))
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
							xInYIn := b.Have(
								"both endpoints are in M on every leg",
								"∀i:num. i ∈ I ⇒ x(i) ∈ M ∧ y(i) ∈ M",
								By(geodesics))
							yInXIn := b.Have(
								"the reverse move uses the same sites",
								"∀i:num. i ∈ I ⇒ y(i) ∈ M ∧ x(i) ∈ M",
								By(xInYIn))
							allIn := b.Have(
								"the move may include every leg",
								"I ⊆ I",
								By(set_order.SubsetRefl))
							toY := b.Have(
								"after moving all legs from x towards y the tensor is grouped by y",
								"site_group(R, T, «moved»(I, x, y)) = site_group(R, T, y)",
								By(
									outside,
									index_placement.GroupCongruence.At(R, I, T, b.TermAs[Fun[Nat, B]]("«moved»(I, x, y)"), y)))
							toX := b.Have(
								"the reverse move groups the tensor by x",
								"site_group(R, T, «moved»(I, y, x)) = site_group(R, T, x)",
								By(
									outside,
									index_placement.GroupCongruence.At(R, I, T, b.TermAs[Fun[Nat, B]]("«moved»(I, y, x)"), x)))
							forward := b.Have(
								"sum the forward displacements",
								"(«price»(x) - «price»(y)) * log(&2) ≤ Σ_{i∈I} «cost»(x, y, i)",
								By(
									domain,
									prices,
									onT,
									nonzeroT,
									xInYIn,
									finiteI,
									allIn,
									toY,
									At(displacement, R, M, H, I, T, x, y, I)))
							backward := b.Have(
								"sum the reverse displacements",
								"(«price»(y) - «price»(x)) * log(&2) ≤ Σ_{i∈I} «cost»(y, x, i)",
								By(
									domain,
									prices,
									onT,
									nonzeroT,
									yInXIn,
									finiteI,
									allIn,
									toX,
									At(displacement, R, M, H, I, T, y, x, I)))
							sameCost := b.Have(
								"reversing each distance leaves the sum unchanged",
								"(Σ_{i∈I} «cost»(y, x, i)) = Σ_{i∈I} «cost»(x, y, i)",
								Derive(func(c *Argument) {
									sameLeg := c.Have(
										"the cost of each leg is symmetric",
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
						Derive(func(b *Argument) {
							jointMotionConvexity(b, R, M, H, I, T, x, y, z,
								domain, prices, onT, nonzero, outside, tNonneg, tAtMostOne, geodesics)
						}))))
		})
	}),
})}

func jointMotionConvexity(
	a *Argument,
	R *Expr[RingOps[A]],
	M *Expr[Set[B]],
	H *Arrow[SiteTensor[A, B], Real],
	I *Expr[Set[Nat]],
	T *Expr[SiteTensor[A, Nat]],
	x, y, z *Arrow[Nat, B],
	domain, prices, onT, nonzero, outside, tNonneg, tAtMostOne, geodesics Fact,
) {
	active := a.Unless(
		a.TermAs[Bool]("I = ∅"),
		"with no legs all three groupings agree",
		Given(func(b *Argument, empty Fact) {
			sameY := b.Have(
				"the second endpoint groups the same tensor",
				"site_group(R, T, y) = site_group(R, T, x)",
				By(
					Normalized,
					outside,
					empty,
					set_basic.NotInEmpty,
					index_placement.GroupCongruence.At(R, I, T, y, x)))
			sameZ := b.Have(
				"the intermediate placement also gives that tensor",
				"site_group(R, T, z) = site_group(R, T, x)",
				By(
					Normalized,
					outside,
					empty,
					set_basic.NotInEmpty,
					index_placement.GroupCongruence.At(R, I, T, z, x)))
			b.Show(
				"the two weights add to one",
				ByArith(sameY, sameZ))
		}))
	nonnegative := a.Have(
		"the weights on the two endpoint corners are nonnegative",
		"∀X:set(num). X ⊆ I ⇒ &0 ≤ «weight»(X)",
		ByArith(tNonneg, tAtMostOne))
	between := a.Have(
		"each leg is at the common fraction of its geodesic",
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
		"each leg belongs to corners of total weight t",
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
	allIn := a.Have(
		"every leg is marked",
		"I ⊆ I",
		By(set_order.SubsetRefl))
	unmarked := a.Have(
		"there are no unmarked legs in I",
		"∀i:num. i ∈ I ∧ i ∉ I ⇒ x(i) ∈ M",
		BySets())
	atMid := a.TermAs[Fun[Nat, B]]("«moved»(I, x, z)")
	convex := a.Have(
		"joint convexity bounds the intermediate price by the corner mean",
		"«price»(«moved»(I, x, z)) ≤ Σ_{X∈«corners»} «weight»(X) * «price»(«corner»(X))",
		By(
			domain,
			prices,
			onT,
			nonzero,
			site_tensor.SiteNonzeroDef,
			allIn,
			unmarked,
			between,
			nonnegative,
			mass,
			marginals,
			placement_convexity.PlacementJointConvexity.At(R, M, H, I, I, T, x, x, y, z,
				a.TermAs[Fun[Nat, Real]]("λi:num. t"), a.TermAs[Fun[Set[Nat], Real]]("«weight»"))))
	sameZ := a.Have(
		"on all active legs the common interpolation is z",
		"site_group(R, T, «moved»(I, x, z)) = site_group(R, T, z)",
		By(outside, index_placement.GroupCongruence.At(R, I, T, atMid, z)))
	sameX := a.Have(
		"the empty corner puts all legs at their first endpoints",
		"site_group(R, T, «corner»(∅)) = site_group(R, T, x)",
		Simp(Fwd(set_basic.NotInEmpty)),
		Basic())
	sameY := a.Have(
		"the full corner puts all legs at their second endpoints",
		"site_group(R, T, «corner»(I)) = site_group(R, T, y)",
		By(outside, index_placement.GroupCongruence.At(R, I, T, a.TermAs[Fun[Nat, B]]("«corner»(I)"), y)))
	a.Show(
		"the corner mean is the required convex combination",
		ByArith(
			convex,
			sameX,
			sameY,
			sameZ,
			mean.At(
				a.TermAs[Fun[Set[Nat], Real]]("λX:set(num). «price»(«corner»(X))"))))
}
