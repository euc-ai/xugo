package convolution_window

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/analysis/finite_polyhedra"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/nat_num/binomial"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_prime"
	"github.com/euc-ai/xugo/library/proofs/real/real_archimedean"
	"github.com/euc-ai/xugo/library/proofs/real/real_continuous"
	"github.com/euc-ai/xugo/library/proofs/real/real_exp_log"
	"github.com/euc-ai/xugo/library/proofs/real/real_integral"
	"github.com/euc-ai/xugo/library/proofs/real/real_order_ring"
	"github.com/euc-ai/xugo/library/proofs/real/real_pow"
	"github.com/euc-ai/xugo/library/proofs/real/real_sqrt"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/topology/ultrafilter"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/plane_sector"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/probe_limit"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_window"
	"github.com/euc-ai/xugo/library/registry"
)

// WindowIncrement uses one family of queries for both bounds.
// First fix the angular margin, then choose the radial spacing. The gain
// tolerates a further error at each fixed mesh, so the two thresholds on
// b need not agree. The final comparison takes both limits in this order.
var WindowIncrement = windowIncrementThm{family.Add(registry.ProofEntry{
	Name: "WindowIncrement",
	Key:  "prop_2566e7e58d56d372",
	Reading: "In a rescaled limit system of a positive scale take 2k independent fresh ring " +
		"inputs with only their taps at zero, k in each of two separated sectors of equal slope " +
		"width. Let J be a hull sector of the two: within their hull, containing the directions of " +
		"all sums at equal radii. Read on each coefficient of the product the window of height h on J " +
		"between radii l and u, with floor zero elsewhere. The joint cost of the 2k − 1 readings is " +
		"at least twice the smaller input mass times h · log(u / l) times the mean of the lesser of " +
		"two independent sums of k exponentials of mean one, which is k · (1 − binomial(2k, k) / 4ᵏ).",
	Build: family.Theorem(Statement{
		Binders: "∀H:(site_tensor(complex, num → real) → real). " +
			"∀p:num. " +
			"∀t:(num → real). " +
			"∀κ:real. " +
			"∀V:set(set(num)). " +
			"∀Z:(num → window_system(D)). " +
			"∀I₁ I₂ J:prod(real, real). " +
			"∀h l u:real. " +
			"∀k:num.",
		Hypotheses: []string{
			"rescaled_limit_system(H, p, t, V, Z)",
			"&0 < κ",
			"∀b:num. 0 < b ⇒ &b * t(b) = κ",
			"two_sectors(I₁, I₂)",
			"hull_sector(I₁, I₂, J)",
			"&0 < h",
			"&0 < l",
			"l < u",
			"0 < k",
		},
		Conclusion: "ultra_below(rescaled_system(V, Z).filter, " +
			"    λz:prod(num, D). " +
			"        &2 * " +
			"        min(sector_width(I₁, {depth_site(&1)}), sector_width(I₂, {depth_site(&1)})) * " +
			"        h * " +
			"        log(u / l) * " +
			"        «mean», " +
			"    «windowCost»)",
		Abbrev: Abbrev{
			// The mean of the lesser of two independent sums of k exponentials of
			// mean one, and the weight of the window: twice the smaller input mass
			// times the height times that mean.
			{Name: "mean", Text: "&k * (&1 - &binomial(2 * k, k) / &4 ^ k)"},
			{Name: "weight", Text: "&2 * " +
				"min(sector_width(I₁, {depth_site(&1)}), sector_width(I₂, {depth_site(&1)})) * " +
				"h * " +
				"«mean»"},
			// The radial spacing the grids subdivide: the valuation step of the
			// rescaled system over the height.
			{Name: "spacing", Text: "κ * log(&p) / h"},
			// The cost of the 2k − 1 window readings on the fresh context of the
			// rescaled system, at the index z.
			{Name: "windowCost", Text: "λz:prod(num, D). " +
				"    probe_list_cost(window_field(rescaled_system(V, Z), z), " +
				"        window_price(rescaled_system(V, Z), z), " +
				"        conv_fresh(rescaled_system(V, Z), z, k, I₁, I₂), " +
				"        λm:num. " +
				"            window_probe(Z, " +
				"                conv_hull(I₁, I₂), " +
				"                &0, " +
				"                window_rectangle(&0, " +
				"                    h, " +
				"                    {ξ:num → real | ξ ∈ momentum_cone(J) ∧ l < ξ(1) ∧ ξ(1) < u}), " +
				"                z), " +
				"        λm:num. λy:(num → num). conv_coeff(rescaled_system(V, Z).ring(z), k, m, y), " +
				"        2 * k - 1)"},
			// The cost of the output queries of the block z of a local system S
			// with the levels U, W on the grid of spacing g with s active lines,
			// and the cost of the 2k − 1 rectangle readings of the block at the
			// scale index b.
			{Name: "gridCost", Text: "λS:window_system(D). " +
				"λU W:(num → D → rational_function(complex)). " +
				"λg:real. " +
				"λs:num. " +
				"λz:D. " +
				"    probe_list_cost(window_field(S, z), " +
				"        window_price(S, z), " +
				"        conv_inputs(S, z, U, I₁, I₂, k, s, g), " +
				"        λr:num. conv_query(S, z, W, I₁, I₂, s, g, r), " +
				"        λr:num. λy:(num → num). conv_coeff(S.ring(z), k, div(r, s), y), " +
				"        conv_output_count(k, s))"},
			{Name: "rectangleCost", Text: "λS:window_system(D). λb:num. λz:D. " +
				"    probe_list_cost(window_field(S, z), " +
				"        window_price(S, z), " +
				"        conv_fresh(S, z, k, I₁, I₂), " +
				"        λr:num. profile_probe(S, conv_hull(I₁, I₂), &0, conv_rectangle(b, h, J, l, u), z), " +
				"        λr:num. λy:(num → num). conv_coeff(S.ring(z), k, r, y), " +
				"        2 * k - 1)"},
			// The two costs at the local system Z(b) of the scale index b, with
			// the multipliers U(b), W(b) chosen for that index.
			{Name: "queries", Text: "λb:num. λz:D. «gridCost»(Z(b), U(b), W(b), g, s, z)"},
			{Name: "localWindow", Text: "λb:num. λz:D. «rectangleCost»(Z(b), b, z)"},
		},
	},
		func(
			a *Argument,
			H *Arrow[SiteTensor[Complex, Fun[Nat, Real]], Real],
			p *Expr[Nat],
			t *Arrow[Nat, Real],
			κ *Expr[Real],
			V *Expr[Set[Set[Nat]]],
			Z *Arrow[Nat, WindowSystem[D]],
			I1, I2, J *Expr[Prod[Real, Real]],
			h, l, u *Expr[Real],
			k *Expr[Nat],
			system, scale, scaling, sectorsOf, hull, height, start, band, inputs Fact,
		) {
			local := a.Conjuncts(
				a.Unfolded(system, tensor_window.RescaledLimitSystemDef),
				"The outer filter is an ultrafilter",
				"Every tail belongs to the outer filter",
				"Local systems occur on a large set",
				"The scaled parameters are bounded")
			on := a.Have(
				"The rescaled data form a window system",
				"window_system_on(H, p, rescaled_system(V, Z))",
				By(system, At(tensor_window.RescaledSystemOn, H, p, t, V, Z)))
			window := a.Conjuncts(
				a.Unfolded(on, tensor_window.WindowSystemOnDef),
				"The price is adelic",
				"The residue characteristic is prime",
				"The product filter is an ultrafilter",
				"The local rings satisfy the window conditions",
				"The modulus valuation tends to minus infinity")
			filter := a.Have(
				"Read the limit on the iterated filter",
				"rescaled_system(V, Z).filter = ultra_iterate(V, λb:num. Z(b).filter)",
				By(tensor_window.RescaledSystemDef, tensor_window.WindowFilterDef))
			prime := a.Have(
				"The residue characteristic exceeds one",
				"&1 < &p",
				ByArith(window[1], At(nat_prime.PrimeAtLeastTwo, p)))
			logPos := a.Have(
				"The logarithmic scale is positive",
				"&0 < log(&p)",
				By(prime, real_exp_log.LogPos))
			spacing := a.Have(
				"Subdivide a positive length into q equal intervals",
				"&0 < «spacing»",
				ByArith(scale, height, logPos))
			sectors := a.Conjuncts(
				a.Unfolded(sectorsOf, TwoSectorsDef),
				"The first sector is nondegenerate",
				"The second sector lies above the first",
				"The two sectors have the same width")
			pascal := a.Have(
				"Expand the middle coefficient of the odd row",
				"binomial(suc(2*k), k) = binomial(2*k, k-1) + binomial(2*k, k)",
				ByArith(inputs, binomial.BinomialDef))
			middle := a.Have(
				"The central coefficient is bounded by the sum of its row",
				"binomial(2 * k, k) ≤ 4 ^ k",
				ByArith(pascal, At(binomial.MiddleBinomialOddBound, k)))
			mean := a.Have(
				"The expected minimum is nonnegative",
				"&0 ≤ «mean»",
				Derive(func(a *Argument) {
					bound := a.Have(
						"Cast the binomial bound to the reals",
						"&binomial(2*k,k) ≤ &4 ^ k",
						ByArith(middle, At(real_pow.OfNumPow, a.Term("4"), k)))
					fraction := a.Have(
						"The central binomial probability is at most one",
						"&0 ≤ &1 - &binomial(2*k,k) / &4 ^ k",
						ByArith(bound, At(real_pow.PowPos, a.Term("&4"), k)))
					a.Show(
						"Multiply by the number of variables on each side",
						ByArith(inputs, fraction))
				}))
			mass := a.Have(
				"The unit depth has nonnegative mass on every sector",
				"∀I:prod(real, real). fst(I) < snd(I) ⇒ &0 ≤ sector_width(I, {depth_site(&1)})",
				Derive(func(a *Argument) {
					a.Fix("I")
					interval := a.Assume()
					positive := a.Have(
						"The support in the unit direction is nonnegative",
						"∀x:real. "+
							"    &0 ≤ "+
							"    plane_support({depth_site(&1)}, slope_direction(x)) / "+
							"    (&2 * (&1 + x ^ 2) * real_sqrt(&1 + x ^ 2))",
						Derive(func(a *Argument) {
							a.Fix("x")
							a.Show(
								"The square root in the denominator is at least one",
								Simp(
									Fwd(finite_polyhedra.PointSupport),
									Fwd(finite_polyhedra.PlaneDotCoordinates),
									Fwd(plane_sector.DepthSiteDef),
									Fwd(plane_sector.SlopeDirectionDef)),
								ByArith(
									At(real_order_ring.SquareNonneg, a.Term("x")),
									At(real_sqrt.SqrtLowerBound, a.Term("&1"), a.Term("&1+x^2"))))
						}))
					continuous := a.Have(
						"Restrict the continuous density to the slope interval",
						"real_continuous_on(⟦fst(I), snd(I)⟧, "+
							"    λx:real. "+
							"        plane_support({depth_site(&1)}, slope_direction(x)) / "+
							"        (&2 * (&1 + x ^ 2) * real_sqrt(&1 + x ^ 2)))",
						BySets(
							At(finite_set.FiniteSing, a.Term("depth_site(&1)")),
							At(plane_sector.SectorWidthIntegrandContinuous, a.Term("{depth_site(&1)}")),
							At(
								real_continuous.ContinuousOnSubset,
								a.Term(
									"λx:real. "+
										"    plane_support({depth_site(&1)}, slope_direction(x)) / "+
										"    (&2 * (&1 + x ^ 2) * real_sqrt(&1 + x ^ 2))"),
								a.TermAs[Set[Real]]("𝕌"),
								a.Term("⟦fst(I), snd(I)⟧"))))
					integral := a.Have(
						"Integrate the density on the closed interval",
						"real_has_integral(λx:real. "+
							"        plane_support({depth_site(&1)}, slope_direction(x)) / "+
							"        (&2 * (&1 + x ^ 2) * real_sqrt(&1 + x ^ 2)), "+
							"    fst(I), "+
							"    snd(I), "+
							"    real_integral(λx:real. "+
							"            plane_support({depth_site(&1)}, slope_direction(x)) / "+
							"            (&2 * (&1 + x ^ 2) * real_sqrt(&1 + x ^ 2)), "+
							"        fst(I), "+
							"        snd(I)))",
						ByArith(
							interval,
							continuous,
							At(
								real_integral.ContinuousHasIntegral,
								a.Term(
									"λx:real. "+
										"    plane_support({depth_site(&1)}, slope_direction(x)) / "+
										"    (&2 * (&1 + x ^ 2) * real_sqrt(&1 + x ^ 2))"),
								a.Term("fst(I)"),
								a.Term("snd(I)"))))
					a.Show(
						"Integrating a nonnegative density preserves its sign",
						By(
							integral,
							positive,
							At(
								real_integral.RiemannIntegralNonneg,
								a.Term(
									"λx:real. "+
										"    plane_support({depth_site(&1)}, slope_direction(x)) / "+
										"    (&2 * (&1 + x ^ 2) * real_sqrt(&1 + x ^ 2))"),
								a.Term("fst(I)"),
								a.Term("snd(I)"),
								a.Term(
									"real_integral(λx:real. "+
										"        plane_support({depth_site(&1)}, slope_direction(x)) / "+
										"        (&2 * (&1 + x ^ 2) * real_sqrt(&1 + x ^ 2)), "+
										"    fst(I), "+
										"    snd(I))")),
							plane_sector.SectorWidthDef))
				}))
			coefficient := a.Have(
				"Both sector masses bound the common nonnegative factor",
				"&0 ≤ «weight»",
				Derive(func(a *Argument) {
					lesser := a.Have(
						"Use equal widths to see that the second sector is nonempty",
						"&0 ≤ min(sector_width(I₁, {depth_site(&1)}), sector_width(I₂, {depth_site(&1)}))",
						ByArith(At(mass, I1), At(mass, I2), sectors[0], sectors[2]))
					weighted := a.Have(
						"Multiply the lesser mass by twice the height",
						"&0 ≤ &2 * min(sector_width(I₁, {depth_site(&1)}), sector_width(I₂, {depth_site(&1)})) * h",
						ByArith(lesser, height))
					a.Show(
						"Include the mean of the minimum",
						ByArith(weighted, mean))
				}))
			regroup := a.Have(
				"Separate the mesh coefficient from the logarithm",
				"&2 * "+
					"min(sector_width(I₁, {depth_site(&1)}), sector_width(I₂, {depth_site(&1)})) * "+
					"h * "+
					"log(u/l) * "+
					"«mean» = "+
					"«weight» * log(u/l)",
				ByArith())
			a.Do(filter.Rw(), regroup.Rw())
			compare := a.Have(
				"A sufficiently fine mesh admits both comparisons with one query cost",
				Statement{
					Binders: "∀e:real.",
					Hypotheses: []string{
						"&0 < e",
					},
					Conclusion: "∃δ:real. " +
						"    &0 < δ ∧ " +
						"    (∀q m s:num. " +
						"        0 < q ∧ " +
						"        0 < s ∧ " +
						"        «spacing» / &q < δ ∧ " +
						"        l + «spacing» / &q ≤ &(m + 0) * («spacing» / &q) ∧ " +
						"        &(m + s) * («spacing» / &q) + «spacing» / &q ≤ u ⇒ " +
						"        ∃G:(num → D → real). " +
						"            (∀a:real. " +
						"                &0 < a ⇒ " +
						"                {b:num | " +
						"                    ultra_below(Z(b).filter, " +
						"                        λi:D. " +
						"                            «weight» * " +
						"                            Σ_{j<s} &(m + j) * " +
						"                            («spacing» / &q) * " +
						"                            (&1 / (&(m + j) * («spacing» / &q)) - " +
						"                                &1 / (&(m + (j + 1)) * («spacing» / &q))), " +
						"                        λi:D. G(b, i) + a)} ∈ " +
						"                V) ∧ " +
						"            ultra_below(ultra_iterate(V, λb:num. Z(b).filter), " +
						"                λz:prod(num, D). G(fst(z), snd(z)), " +
						"                λz:prod(num, D). «windowCost»(z) + e))",
				},
				Derive(func(a *Argument) {
					e := a.FixAs[Real]("e")
					tolerance := a.Assume()
					// The window estimate: its tolerance δ bounds the step of every
					// grid whose lines run through the range from l to u.
					δ, control := a.UnpackAs[Real](
						GroupPremises(
							sectorsOf,
							hull,
							height,
							start,
							band,
							inputs,
							tolerance,
							ProfileComparison.Inst[D]().At(H, p, κ, I1, I2, J, h, l, u, k, e)),
						"δ")
					admissible := a.Conjuncts(
						control,
						"The tolerance is positive",
						"The window dominates the query cost on finer meshes")
					a.Take(δ)
					a.Do(SplitConj(
						Case(
							"Use the tolerance of the window estimate",
							By(admissible[0])),
						Case(
							"Choose the growth rate and the multipliers for this subdivision",
							Derive(func(a *Argument) {
								q := a.FixAs[Nat]("q")
								m := a.FixAs[Nat]("m")
								s := a.FixAs[Nat]("s")
								grid := a.Assume()
								ρ, rho := a.LetAs[Real]("ρ", "«spacing» / &q")
								bounds := a.Conjuncts(
									grid,
									"The subdivision count is positive",
									"There is an active line",
									"The spacing is below the tolerance",
									"The first line starts inside the window",
									"The guard line fits below the window ceiling")
								initial := a.Have(
									"The grid starts at a strictly positive multiple of its spacing",
									"&0 < ρ ∧ 0 < m",
									ByArith(rho, spacing, bounds[0], bounds[3], start))
								N, amplitude := a.ObtainAs[Nat](
									"Choose an integral amplitude large enough for the strip allowance",
									"∃N:num. h * u < &N * (κ * log(&p))",
									Derive(func(a *Argument) {
										unit := a.Have(
											"The available valuation step is positive",
											"&0 < κ * log(&p)",
											ByArith(scale, logPos))
										a.Show(
											"Take a multiple larger than the height times the outer radius",
											By(unit, At(real_archimedean.Archimedean, a.Term("κ * log(&p)"), a.Term("h * u"))))
									}))
								g, growth := a.LetAs[Real]("g", "&4 * &N * &q * h")
								nonzero := a.Have(
									"A positive allowance requires positive amplitude",
									"0 < N",
									ByArith(amplitude, start, height, band))
								steep := a.Have(
									"The slope jump dominates twice the window height",
									"&2 * h < g",
									Derive(func(a *Argument) {
										product := a.Have(
											"Both integer factors are at least one",
											"&1 ≤ &N * &q",
											ByArith(nonzero, bounds[0]))
										a.Show(
											"Compare the slope jump with the height",
											ByArith(product, growth, height))
									}))
								jump := a.Have(
									"The product of slope jump and spacing is independent of q",
									"g * ρ = &4 * &N * (κ * log(&p))",
									ByArith(rho, growth, bounds[0], height))
								margin := a.Have(
									"The jump supplies the required slack between adjacent lines",
									"&2 * h * u ≤ g * ρ",
									ByArith(jump, amplitude, start, height, band))
								origin := a.Conjuncts(
									initial,
									"The radius step is positive",
									"The first multiple is nonzero")
								gridFact := a.Have(
									"The lines form a grid of the window",
									"conv_grid(h, g, ρ, m, s)",
									Unfold(ConvGridDef),
									By(steep, origin[0], origin[1], bounds[1]))
								rangeFact := a.Have(
									"The lines run through the range from l to u within the tolerance",
									"conv_range(l, u, δ, m, s, ρ, h, g)",
									Unfold(ConvRangeDef),
									By(bounds[2], bounds[3], bounds[4], margin))
								// The outer threshold of the window comparison at this grid.
								B, upper := a.UnpackAs[Nat](
									GroupPremises(gridFact, rangeFact, At(admissible[1], g, ρ, m, s)),
									"B")
								available := a.Have(
									"Both score families have multipliers on every good local system",
									Statement{
										Binders: "∀b:num.",
										Hypotheses: []string{
											"0 < b",
											"local_limit_system(H, p, κ / &b, Z(b))",
										},
										Conclusion: "∃U W:(num → D → rational_function(complex)). " +
											"    window_levels(Z(b), U, W, conv_scores(g, ρ, m), b, h, m, ρ, s)",
									},
									Derive(func(a *Argument) {
										b := a.FixAs[Nat]("b")
										good := a.Conjuncts(
											a.Assume(),
											"The index is positive",
											"The local system at this index has the rescaled scale")
										levels := a.Simplified(GroupPremises(
											height,
											bounds[0],
											good[0],
											growth,
											rho,
											good[1],
											GridMultipliers.At(
												H, p, κ, h, g, ρ, N, q, m, s, b, a.TermAs[WindowSystem[D]]("Z(b)"))))
										a.Show(
											"Realize the rational multiples of the valuation step",
											By(levels))
									}))
								extend := a.Have(
									"On the other indices the two multipliers are unrestricted",
									"∀b:num. ∃U W:(num → D → rational_function(complex)). "+
										"    0 < b ∧ local_limit_system(H, p, κ / &b, Z(b)) ⇒ "+
										"    window_levels(Z(b), U, W, conv_scores(g, ρ, m), b, h, m, ρ, s)",
									By(available))
								_, _, chosen := a.Obtain2(
									"Choose the same multipliers for the upper and lower estimates",
									"∃U W:(num → (num → D → rational_function(complex))). ∀b:num. "+
										"    0 < b ∧ local_limit_system(H, p, κ / &b, Z(b)) ⇒ "+
										"    window_levels(Z(b), U(b), W(b), conv_scores(g, ρ, m), b, h, m, ρ, s)",
									By(extend))
								exact := a.Have(
									"Recover the local scale at every positive index",
									"∀b:num. 0 < b ⇒ t(b) = κ / &b",
									ByArith(scaling))
								tail := a.Have(
									"A tail starting one index later avoids zero",
									"∀n b:num. n+1 ≤ b ⇒ 0 < b ∧ n ≤ b",
									ByArith())
								large := a.Have(
									"The good indices remain large beyond any threshold",
									"∀n:num. {b:num | 0 < b ∧ n ≤ b ∧ local_limit_system(H,p,κ / &b,Z(b))} ∈ V",
									Derive(func(a *Argument) {
										a.Fix("n")
										pointwise := a.Have(
											"Beyond the threshold a good index is positive and carries the rescaled scale",
											Statement{
												Binders:    "∀b:num.",
												Hypotheses: []string{"n + 1 ≤ b", "local_limit_system(H, p, t(b), Z(b))"},
												Conclusion: "0 < b ∧ n ≤ b ∧ local_limit_system(H, p, κ / &b, Z(b))",
											},
											BySets(tail, exact))
										a.Show(
											"Meet the tail beyond the threshold with the good local systems",
											By(
												local[0],
												At(local[1], a.Term("n + 1")),
												local[2],
												pointwise,
												ultrafilter.UltraLargeOfTwo.At(
													V,
													a.TermAs[Set[Nat]]("{b:num | n + 1 ≤ b}"),
													a.TermAs[Set[Nat]]("{b:num | local_limit_system(H, p, t(b), Z(b))}"),
													a.TermAs[Set[Nat]](
														"{b:num | 0 < b ∧ n ≤ b ∧ local_limit_system(H, p, κ / &b, Z(b))}"))))
									}))
								a.Take(a.Term("λb:num. λz:D. «queries»(b,z)"))
								a.Do(SplitConj(
									Case(
										"Use the query gain after its own threshold",
										Derive(func(a *Argument) {
											loss := a.FixAs[Real]("a")
											lossPos := a.Assume()
											// The query gain at this grid, with its own threshold M for
											// the error a.
											M, lower := a.UnpackAs[Nat](
												GroupPremises(
													scale,
													sectorsOf,
													height,
													inputs,
													gridFact,
													lossPos,
													QueryGain.Inst[D]().At(H, p, κ, I1, I2, h, k, g, ρ, m, s, loss)),
												"M")
											pointwise := a.Have(
												"Apply the gain with the chosen multipliers",
												Statement{
													Binders: "∀b:num.",
													Hypotheses: []string{
														"0 < b",
														"M ≤ b",
														"local_limit_system(H, p, κ / &b, Z(b))",
													},
													Conclusion: "ultra_below(Z(b).filter, " +
														"    λi:D. «weight» * Σ_{j<s} &(m + j) * ρ * (&1 / (&(m + j) * ρ) - &1 / (&(m + (j + 1)) * ρ)), " +
														"    λz:D. «queries»(b, z) + a)",
												},
												Derive(func(a *Argument) {
													b := a.FixAs[Nat]("b")
													valid := a.Assume()
													a.Show(
														"The threshold and local system conditions are satisfied",
														By(valid, At(chosen, b), At(lower, b, a.Term("Z(b)"), a.Term("U(b)"), a.Term("W(b)"))))
												}))
											a.Show(
												"The lower comparison holds on an outer large set",
												By(
													local[0],
													At(large, M),
													pointwise,
													ultrafilter.UltraSuperset.At(
														V,
														a.TermAs[Set[Nat]]("{b:num | 0 < b ∧ M ≤ b ∧ local_limit_system(H,p,κ / &b,Z(b))}"),
														a.TermAs[Set[Nat]](
															"{b:num | "+
																"    ultra_below(Z(b).filter, "+
																"        λi:D. "+
																"            «weight» * "+
																"            (Σ_{j<s} (&(m + j) * ρ) * (&1 / (&(m + j) * ρ) - &1 / (&(m + (j+1)) * ρ))), "+
																"        λz:D. «queries»(b,z) + a)}"))))
										})),
									Case(
										"Pass the window comparison through the iterated ultrafilter",
										Derive(func(a *Argument) {
											pointwise := a.Have(
												"The fixed window error pays for the boundary strips",
												Statement{
													Binders: "∀b:num.",
													Hypotheses: []string{
														"0 < b",
														"B ≤ b",
														"local_limit_system(H, p, κ / &b, Z(b))",
													},
													Conclusion: "ultra_below(Z(b).filter, λz:D. «queries»(b, z), λz:D. «localWindow»(b, z) + e)",
												},
												Derive(func(a *Argument) {
													b := a.FixAs[Nat]("b")
													valid := a.Assume()
													a.Show(
														"Use the window estimate on this good index",
														By(valid, At(chosen, b), At(upper, b, a.Term("Z(b)"), a.Term("U(b)"), a.Term("W(b)"))))
												}))
											eventual := a.Have(
												"The upper comparison holds on an outer large set",
												"{b:num | ultra_below(Z(b).filter, λz:D. «queries»(b,z), λz:D. «localWindow»(b,z) + e)} ∈ V",
												By(
													local[0],
													At(large, B),
													pointwise,
													ultrafilter.UltraSuperset.At(
														V,
														a.TermAs[Set[Nat]]("{b:num | 0 < b ∧ B ≤ b ∧ local_limit_system(H,p,κ / &b,Z(b))}"),
														a.TermAs[Set[Nat]](
															"{b:num | ultra_below(Z(b).filter, λz:D. «queries»(b,z), λz:D. «localWindow»(b,z) + e)}"))))
											reading := a.Have(
												"The rescaled window reads the local rectangle at the scaled momentum",
												"(λz:prod(num, D). «windowCost»(z) + e) = (λz:prod(num, D). «localWindow»(fst(z),snd(z)) + e)",
												Simp(
													Fwd(tensor_window.WindowFieldDef),
													Fwd(tensor_window.WindowPriceDef),
													Fwd(tensor_window.WindowProbeDef),
													Fwd(tensor_window.RescaledSystemDef),
													Fwd(tensor_window.WindowBaseDef),
													Fwd(tensor_window.WindowVariablesDef),
													Fwd(tensor_window.WindowPointDef),
													Fwd(tensor_window.WindowWeightDef),
													Fwd(tensor_window.WindowRingDef),
													Fwd(ConvFreshDef),
													Fwd(ConvRectangleDef)),
												Basic())
											a.Do(reading.Rw(), Simp(Fwd(probe_limit.UltraBelowDef), Fwd(probe_limit.UltraIterateDef)))
											a.Fix("ε")
											extra := a.Assume()
											inner := a.Have(
												"Use the extra tolerance in each inner filter",
												Statement{
													Binders: "∀b:num.",
													Hypotheses: []string{
														"ultra_below(Z(b).filter, λz:D. «queries»(b, z), λz:D. «localWindow»(b, z) + e)",
													},
													Conclusion: "{z:D | «queries»(b, z) < «localWindow»(b, z) + e + ε} ∈ Z(b).filter",
												},
												Derive(func(a *Argument) {
													a.Fix("b")
													estimate := a.Assume()
													a.Show(
														"Expand the local order with this tolerance",
														By(
															extra,
															estimate,
															At(
																probe_limit.UltraBelowDef,
																a.Term("Z(b).filter"),
																a.Term("λz:D. «queries»(b,z)"),
																a.Term("λz:D. «localWindow»(b,z) + e"))))
												}))
											fibers := a.Have(
												"Identify the inner slice of the comparison event",
												"∀b:num. "+
													"    {z:D | "+
													"        (b, z) ∈ "+
													"        {z:prod(num, D) | «queries»(fst(z),snd(z)) < «localWindow»(fst(z),snd(z)) + e + ε}} = "+
													"    {z:D | «queries»(b,z) < «localWindow»(b,z) + e + ε}",
												Derive(func(a *Argument) {
													pair := a.Have(
														"The first coordinate is fixed and the second ranges over the fiber",
														"∀P:(num → D → bool). ∀b:num. {z:D | (b, z) ∈ {x:prod(num,D) | P(fst(x),snd(x))}} = {z:D | P(b,z)}",
														BySets(
															pairs.Fst.Inst(TypeBinder.BindA[Nat](), TypeBinder.BindB[D]()),
															pairs.Snd.Inst(TypeBinder.BindA[Nat](), TypeBinder.BindB[D]())))
													a.Show(
														"Take the slice of the two costs",
														By(At(pair, a.Term("λb:num. λz:D. «queries»(b,z) < «localWindow»(b,z) + e + ε"))))
												}))
											contains := a.Have(
												"The inner comparison implies membership of the slice",
												Statement{
													Binders: "∀b:num.",
													Hypotheses: []string{
														"ultra_below(Z(b).filter, λz:D. «queries»(b, z), λz:D. «localWindow»(b, z) + e)",
													},
													Conclusion: "{z:D | " +
														"    (b, z) ∈ " +
														"    {z:prod(num, D) | «queries»(fst(z), snd(z)) < «localWindow»(fst(z), snd(z)) + e + ε}} ∈ " +
														"Z(b).filter",
												},
												Simp(Fwd(fibers)),
												By(inner))
											iterated := a.Have(
												"Use upward closure in the outer filter",
												"{b:num | "+
													"    {z:D | "+
													"        (b, z) ∈ "+
													"        {z:prod(num, D) | «queries»(fst(z),snd(z)) < «localWindow»(fst(z),snd(z)) + e + ε}} ∈ "+
													"    Z(b).filter} ∈ "+
													"V",
												By(
													local[0],
													eventual,
													contains,
													ultrafilter.UltraSuperset.At(
														V,
														a.TermAs[Set[Nat]](
															"{b:num | ultra_below(Z(b).filter, λz:D. «queries»(b,z), λz:D. «localWindow»(b,z) + e)}"),
														a.TermAs[Set[Nat]](
															"{b:num | "+
																"    {z:D | "+
																"        (b, z) ∈ "+
																"        {z:prod(num, D) | «queries»(fst(z),snd(z)) < «localWindow»(fst(z),snd(z)) + e + ε}} ∈ "+
																"    Z(b).filter}"))))
											a.Show(
												"These slices give exactly the iterated comparison",
												By(iterated))
										})),
								))
							}))))
				}))
			a.Show(
				"Refine the mesh and let the two tolerances tend to zero",
				By(
					local[0],
					window[2],
					start,
					band,
					spacing,
					coefficient,
					compare,
					At(
						MeshLimit,
						V,
						a.Term("λb:num. Z(b).filter"),
						a.Term("«windowCost»"),
						l,
						u,
						a.Term("«spacing»"),
						a.Term("«weight»"))))
		}),
})}
