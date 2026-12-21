package dedekind_zeta

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_lattice"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_places/number_field_places"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/unit_theorem"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/fractional_ideal"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ideal_class_group"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_abs"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_cpow"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_derivative"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_exp"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_field"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_power_series"
	"github.com/euc-ai/xugo/library/proofs/complex/mellin_integral"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/measure/borel_function"
	"github.com/euc-ai/xugo/library/proofs/measure/complex_measure_integral"
	"github.com/euc-ai/xugo/library/proofs/measure/euclidean_integral"
	"github.com/euc-ai/xugo/library/proofs/measure/measurable_function"
	"github.com/euc-ai/xugo/library/proofs/measure/measure_integral"
	"github.com/euc-ai/xugo/library/proofs/measure/measure_space"
	"github.com/euc-ai/xugo/library/proofs/measure/product_coordinates/linear_change"
	"github.com/euc-ai/xugo/library/proofs/measure/product_coordinates/product_coordinates"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/real/real_exp_log"
	"github.com/euc-ai/xugo/library/proofs/real/real_field"
	"github.com/euc-ai/xugo/library/proofs/real/real_order_field"
	"github.com/euc-ai/xugo/library/proofs/real/real_order_ring"
	"github.com/euc-ai/xugo/library/proofs/real/real_pow"
	"github.com/euc-ai/xugo/library/proofs/real/real_ring"
	"github.com/euc-ai/xugo/library/proofs/real/real_sgn_abs"
	"github.com/euc-ai/xugo/library/proofs/real/real_topology"
	"github.com/euc-ai/xugo/library/proofs/real/real_trigonometry"
	"github.com/euc-ai/xugo/library/proofs/real/tower/real_construction"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/measurable_space"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/proofs/sets/sigma_algebra"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_space"
	"github.com/euc-ai/xugo/library/registry"
)

// ZetaFunctionalEquation — the completed Dedekind zeta function of a number field, times
// s(s − 1), extends to an entire function invariant under s ↦ 1 − s and nonzero at zero and one.
// On Re s > 1 the completed series unfolds into a sum, over a section of the ideal classes, of
// theta Mellin integrals over a unit strip (ZetaUnfold), each split where the normalized radius
// is one. Above it the theta tail decays exponentially, so its half-weighted Mellin integral is
// entire; below it, Poisson summation and theta inversion at log widths turn the tail into the
// trace dual's tail at 1 − s, and two zero modes that integrate to the poles at zero and one.
// Summed over the class section the dual tails give the same class sum, since trace duality
// permutes the ideal classes, and the regularized sum is symmetric under s ↦ 1 − s.
var ZetaFunctionalEquation = zetaFunctionalEquationThm{family.Add(registry.ProofEntry{
	Name: "ZetaFunctionalEquation",
	Key:  "prop_a40991934b8e53cd",
	Reading: "The completed Dedekind zeta function has a meromorphic continuation " +
		"symmetric under s ↦ 1−s with simple poles only at zero and one. " +
		"Multiplication by s(s−1) yields an entire function nonzero at both endpoints.",
	Build: family.Sections(Statement{
		Binders:    "∀K:field_ops(complex).",
		Hypotheses: []string{"nf_host(K)"},
		Conclusion: "∃h:(complex → complex). " +
			"    holomorphic_on(𝕌, h) ∧ " +
			"    h(&1) ≠ &0 ∧ " +
			"    h(&0) ≠ &0 ∧ " +
			"    (∀s:complex. " +
			"        h(s) = h(&1 - s) ∧ " +
			"        (&1 < re(s) ⇒ h(s) = s * (s - &1) * nf_completion_factor(K, s) * nf_dirichlet(K, s)))",
		Abbrev: Abbrev{
			{Name: "logscale", Text: "λI:set(complex). λx:((complex → complex) → real). " +
				"    nf_volume(K, I) * exp(Σ_{u∈nf_arch(K)} real_of_num(nf_mult(u)) * x(u))"},
			{Name: "unitShift", Text: "λa:complex. λj:num. COND(j < n, log(|u(j, a)|), &0)"},
			{Name: "totalPlaceWeight", Text: "Σ_{u∈nf_arch(K)} real_of_num(nf_mult(u))"},
			{Name: "normalizedLogRadius", Text: "λx:((complex → complex) → real). " +
				"    log(nf_volume(K, I)) + (Σ_{u∈nf_arch(K)} real_of_num(nf_mult(u)) * x(u))"},
			{Name: "stripSpace", Text: "{x:num → real | vec⟨n⟩(real_of_num(0), x)}"},
			{Name: "plusShift", Text: "λd x:(num → real). vec_add(real_add, x, d)"},
			{Name: "unitShiftRange", Text: "image(«unitShift», nf_units(K))"},
			{Name: "negativeVector", Text: "λx:(num → real). λi:num. -x(i)"},
			{Name: "shiftedArchLogs", Text: "λu:(complex → complex). x(u) + log(|u(a)|)"},
			{Name: "thetaAtLogs", Text: "λy:((complex → complex) → real). " +
				"    nf_theta(K, I, λu:(complex → complex). exp(y(u)))"},
			{Name: "scaleIdeal", Text: "image(λx:complex. a * x, I)"},
			{Name: "weightedChartMass", Text: "Σ_{j<n} m(j)"},
			{Name: "stripChartRadius", Text: "λx:(num → real). " +
				"    log(nf_volume(K, I)) + (Σ_{j<n} real_of_num(nf_mult(u(j))) * x(j))"},
			{Name: "stripArchLogs", Text: "λx:(num → real). λv:(complex → complex). " +
				"    x(inverse_on({j:num | j < n}, u, v))"},
			{Name: "affineRadius", Text: "λx:(num → real). b + (Σ_{j<n} m(j) * x(j))"},
			{Name: "negativeHalfLine", Text: "λt:real. (t - |t|) / &2"},
			{Name: "upperRadialWeight", Text: "λr:real. " +
				"    complex_of_real(COND(&0 < r, &1, COND(r = &0, &1 / &2, &0)))"},
			{Name: "principalShift", Text: "λx:(num → real). «plusShift»(«unitShift»(z), x)"},
			{Name: "normalizedThetaAtPoint", Text: "λI:set(complex). λs:complex. λx:(num → real). " +
				"    (nf_theta( " +
				"            K,I,λp:(complex → complex). exp((λw:(complex → complex). (x)(inverse_on({j:num | j < n}, u, w)))(p))) - " +
				"        complex_of_real(&1)) * " +
				"    exp(complex_of_real(log(nf_volume(K,I)) + (Σ_{j<n} real_of_num(nf_mult(u(j))) * (x)(j)))*s)"},
			{Name: "freeThetaAmplitude", Text: "λx:(num → real). " +
				"    nf_theta( " +
				"        K,I,λp:(complex → complex). exp((λw:(complex → complex). (x)(inverse_on({j:num | j < n}, u, w)))(p))) - " +
				"    complex_of_real(&1)"},
			{Name: "reflectedSuccessorStrip", Text: "{x:num → real | " +
				"    x ∈ {x:num → real | vec⟨suc(k)⟩(&0,x)} ∧ «negativeVector»(x) ∈ B}"},
			{Name: "transverseMeasure", Text: "λd:num. λV:set(num → real). " +
				"    extended_to_real(product_lebesgue(d, " +
				"            preimage_on({y:num → real | vec⟨d⟩(&0, y)}, " +
				"                λy:(num → real). λi:num. COND(i = 0 ∨ suc(d) ≤ i, &0, y(i - 1)), " +
				"                V)))"},
			{Name: "stripPoleCoefficient", Text: "λd:num. λv:(num → complex → complex). λV:set(num → real). " +
				"    «transverseMeasure»(d, V) / Σ_{j<suc(d)} &nf_mult(v(j))"},
			{Name: "classPoleCoefficient", Text: "λd:num. " +
				"λv:(num → complex → complex). " +
				"λV:set(num → real). " +
				"λP:set(set(complex)). " +
				"    &card(P) * «stripPoleCoefficient»(d, v, V)"},
			{Name: "halfThetaTailOn", Text: "λL:field_ops(complex). " +
				"λd:num. " +
				"λv:(num → complex → complex). " +
				"λV:set(num → real). " +
				"λz:complex. " +
				"λJ:set(complex). " +
				"λx:(num → real). " +
				"    COND(x ∈ V, " +
				"        «upperRadialWeight»(log(nf_volume(L, J)) + Σ_{j<d} &nf_mult(v(j)) * x(j)) * " +
				"        ((nf_theta(L, " +
				"                    J, " +
				"                    λp:(complex → complex). " +
				"                        exp((λw:(complex → complex). x(inverse_on({j:num | j < d}, v, w)))( " +
				"                                p))) - " +
				"                &1) * " +
				"            exp(complex_of_real(log(nf_volume(L, J)) + Σ_{j<d} &nf_mult(v(j)) * x(j)) * z)), " +
				"        complex_of_real(&0))"},
			{Name: "halfThetaClassSum", Text: "λL:field_ops(complex). " +
				"λd:num. " +
				"λv:(num → complex → complex). " +
				"λV:set(num → real). " +
				"λP:set(set(complex)). " +
				"λz:complex. " +
				"    module_sum(complex_add, " +
				"        &0, " +
				"        P, " +
				"        λJ:set(complex). " +
				"            complex_measure_integral({x:num → real | vec⟨d⟩(&0, x)}, " +
				"                borel_sets(euclidean_topology(d)), " +
				"                product_lebesgue(d), " +
				"                «halfThetaTailOn»(L, d, v, V, z, J)))"},
			{Name: "successorIntegrable", Text: "λf:((num → real) → complex). " +
				"    complex_integrable({x:num → real | vec⟨suc(k)⟩(&0, x)}, " +
				"        borel_sets(euclidean_topology(suc(k))), " +
				"        product_lebesgue(suc(k)), " +
				"        f)"},
			{Name: "successorIntegral", Text: "λf:((num → real) → complex). " +
				"    complex_measure_integral({x:num → real | vec⟨suc(k)⟩(&0, x)}, " +
				"        borel_sets(euclidean_topology(suc(k))), " +
				"        product_lebesgue(suc(k)), " +
				"        f)"},
			{Name: "completionScale", Text: "λL:field_ops(complex). " +
				"    complex_inv(&card(nf_roots(L))) * &(&2 ^ nf_degree(L))"},
			{Name: "stripIntegrable", Text: "λf:((num → real) → complex). " +
				"    complex_integrable(«stripSpace», borel_sets(euclidean_topology(n)), product_lebesgue(n), f)"},
			{Name: "stripIntegral", Text: "λf:((num → real) → complex). " +
				"    complex_measure_integral(«stripSpace», " +
				"        borel_sets(euclidean_topology(n)), " +
				"        product_lebesgue(n), " +
				"        f)"},
			{Name: "cutObservable", Text: "λh:(complex → real → complex). " +
				"λw:(num → complex → complex). " +
				"λV:set(num → real). " +
				"λL:set(complex). " +
				"λx:(num → real). " +
				"    COND(x ∈ V, " +
				"        h(nf_theta(K, L, λp:(complex → complex). exp(x(inverse_on({j:num | j < n}, w, p)))), " +
				"            log(nf_volume(K, L)) + Σ_{j<n} &nf_mult(w(j)) * x(j)), " +
				"        complex_of_real(&0))"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		// The normalized radial direction expands every archimedean width at a uniform rate.
		uniformRadialThetaDecay := ctx.Lemma(Statement{
			Binders:    "∀K:field_ops(complex). ∀I:set(complex). ∀R:real.",
			Hypotheses: []string{"nf_host(K)", "«idealInvertible»(I)"},
			Conclusion: "∃C d:real. " +
				"    &0 < d ∧ " +
				"    (∀x:((complex → complex) → real). " +
				"        (∀u v:(complex → complex). u ∈ nf_arch(K) ∧ v ∈ nf_arch(K) ⇒ |x(u) - x(v)| ≤ R) ∧ " +
				"        &0 ≤ «normalizedLogRadius»(x) ⇒ " +
				"        |«thetaAtLogs»(x) - complex_of_real(&1)| ≤ " +
				"        C * exp(-(d * exp(&2 / «totalPlaceWeight» * «normalizedLogRadius»(x)))))",
		}, func(
			a *Argument,
			K *Expr[FieldOps[Complex]],
			I *Expr[Set[Complex]],
			R *Expr[Real],
			host, invertible Fact,
		) {
			type place = Fun[Complex, Complex]
			places := a.Have(
				"the archimedean places are finitely many and there is one",
				"finite(nf_arch(K)) ∧ nf_arch(K) ≠ ∅",
				By(host, number_field_lattice.ArchPlacesFiniteNonempty))
			weightsPositive := a.Have(
				"each multiplicity is positive",
				"∀u:(complex → complex). u ∈ nf_arch(K) ⇒ &0 < &nf_mult(u)",
				ByArith(number_field_lattice.NfMultBounds))
			totalPositive := a.Have(
				"so the total weight of the places is positive",
				"&0 < «totalPlaceWeight»",
				By(
					places,
					weightsPositive,
					At(
						real_sum.PositiveAll.Inst[place](),
						a.TermAs[Set[place]]("nf_arch(K)"),
						a.TermAs[Fun[place, Real]]("λu:(complex → complex). &nf_mult(u)"))))
			floorPositive := a.Have(
				"the width floor exp(−R − log N(I)/W) is positive",
				"&0 < exp(-R - log(nf_volume(K, I)) / «totalPlaceWeight»)",
				By(real_exp_log.ExpPositive))
			unitWidths := a.Have(
				"the unit widths are positive",
				"∀u:(complex → complex). u ∈ nf_arch(K) ⇒ &0 < &1",
				ByArith())
			C, d, decay := a.Obtain2As[Real, Real](
				"theta decay from widths at least the floor: |θ(a·v) − 1| ≤ C·exp(−d a²) for a ≥ 1",
				"∃C d:real. "+
					"    &0 < d ∧ "+
					"    (∀a:real. ∀v:((complex → complex) → real). "+
					"        &1 ≤ a ∧ "+
					"        (∀u:(complex → complex). "+
					"            u ∈ nf_arch(K) ⇒ exp(-R - log(nf_volume(K, I)) / «totalPlaceWeight») ≤ v(u)) ⇒ "+
					"        |nf_theta(K, I, λu:(complex → complex). a * v(u)) - &1| ≤ C * exp(-d * a ^ 2))",
				By(
					host,
					invertible,
					floorPositive,
					unitWidths,
					At(IdealTheta, K, I, a.TermAs[Fun[place, Real]]("λu:(complex → complex). &1"))),
				Named("C", "d"))
			decayParts := a.Conjuncts(
				decay,
				"d is positive",
				"the decay estimate")
			dPositive, estimate := decayParts[0], decayParts[1]
			bound := a.Have(
				"along the radial direction, widths within R of each other decay at the uniform rate",
				Statement{
					Binders: "∀x:((complex → complex) → real).",
					Hypotheses: []string{
						"∀u v:(complex → complex). u ∈ nf_arch(K) ∧ v ∈ nf_arch(K) ⇒ |x(u) - x(v)| ≤ R",
						"&0 ≤ «normalizedLogRadius»(x)",
					},
					Conclusion: "|«thetaAtLogs»(x) - complex_of_real(&1)| ≤ " +
						"C * exp(-(d * exp(&2 / «totalPlaceWeight» * «normalizedLogRadius»(x))))",
				},
				Derive(func(b *Argument) {
					x := b.FixAs[Fun[place, Real]]("x")
					given := b.Assume()
					parts := b.Conjuncts(
						given,
						"the widths lie within R of each other",
						"the normalized radius is nonnegative")
					spread, radiusNonnegative := parts[0], parts[1]
					weightsNonnegative := b.Have(
						"each multiplicity is nonnegative",
						"∀u:(complex → complex). u ∈ nf_arch(K) ⇒ &0 ≤ &nf_mult(u)",
						ByArith(weightsPositive))
					cancel := b.Have(
						"log N(I)/W·W = log N(I)",
						"log(nf_volume(K, I)) / «totalPlaceWeight» * «totalPlaceWeight» = log(nf_volume(K, I))",
						By(
							totalPositive,
							At(
								real_order_field.EqDivMulLeft,
								b.TermAs[Real]("log(nf_volume(K, I)) / «totalPlaceWeight»"),
								b.TermAs[Real]("log(nf_volume(K, I))"),
								b.TermAs[Real]("«totalPlaceWeight»"))))
					scaledRadius := b.Have(
						"the normalized radius over W is nonnegative",
						"&0 ≤ «normalizedLogRadius»(x) / «totalPlaceWeight»",
						ByArith(
							totalPositive,
							radiusNonnegative,
							At(
								real_order_field.LessEqDivMulLeft,
								b.TermAs[Real]("&0"),
								b.TermAs[Real]("«normalizedLogRadius»(x)"),
								b.TermAs[Real]("«totalPlaceWeight»"))))
					scaleAtLeastOne := b.Have(
						"so the scale exp(r/W) is at least 1",
						"&1 ≤ exp(«normalizedLogRadius»(x) / «totalPlaceWeight»)",
						ByArith(
							scaledRadius,
							At(
								real_exp_log.ExpLessIff,
								b.TermAs[Real]("«normalizedLogRadius»(x) / «totalPlaceWeight»"),
								b.TermAs[Real]("&0")),
							real_exp_log.ExpZero))
					aboveFloor := b.Have(
						"each rescaled width exp(x(v) − r/W) is at least the floor",
						Statement{
							Binders:    "∀v:(complex → complex).",
							Hypotheses: []string{"v ∈ nf_arch(K)"},
							Conclusion: "exp(-R - log(nf_volume(K, I)) / «totalPlaceWeight») ≤ " +
								"exp(x(v) - «normalizedLogRadius»(x) / «totalPlaceWeight»)",
						},
						Derive(func(c *Argument) {
							v := c.FixAs[place]("v")
							vIn := c.Assume()
							weightedBound := c.Have(
								"the weighted sum of the widths is at most W·(x(v) + R)",
								"Σ_{u∈nf_arch(K)} &nf_mult(u) * x(u) ≤ «totalPlaceWeight» * (x(v) + R)",
								By(
									weightsNonnegative,
									places,
									spread,
									vIn,
									At(
										c.Ctx().AtTypeVars(c.Ctx().Dep(mellin_integral.WeightedSumUpperBound), TypeBinder.BindA[place]()),
										c.TermAs[Set[place]]("nf_arch(K)"),
										c.TermAs[Fun[place, Real]]("λu:(complex → complex). &nf_mult(u)"),
										x,
										R,
										v)))
							radiusBound := c.Have(
								"so the normalized radius is at most (x(v) + R + log N(I)/W)·W",
								"«normalizedLogRadius»(x) ≤ "+
									"(x(v) + R + log(nf_volume(K, I)) / «totalPlaceWeight») * «totalPlaceWeight»",
								ByArith(weightedBound, cancel))
							divided := c.Have(
								"dividing by W",
								"«normalizedLogRadius»(x) / «totalPlaceWeight» ≤ "+
									"x(v) + R + log(nf_volume(K, I)) / «totalPlaceWeight»",
								By(
									totalPositive,
									radiusBound,
									At(
										real_order_field.LessEqDivMulRight,
										c.TermAs[Real]("«normalizedLogRadius»(x)"),
										c.TermAs[Real]("x(v) + R + log(nf_volume(K, I)) / «totalPlaceWeight»"),
										c.TermAs[Real]("«totalPlaceWeight»"))))
							exponent := c.Have(
								"so −R − log N(I)/W ≤ x(v) − r/W",
								"-R - log(nf_volume(K, I)) / «totalPlaceWeight» ≤ "+
									"x(v) - «normalizedLogRadius»(x) / «totalPlaceWeight»",
								ByArith(divided))
							c.Show(
								"and so for the exponentials",
								ByArith(
									exponent,
									At(
										real_exp_log.ExpLessIff,
										c.TermAs[Real]("x(v) - «normalizedLogRadius»(x) / «totalPlaceWeight»"),
										c.TermAs[Real]("-R - log(nf_volume(K, I)) / «totalPlaceWeight»"))))
						}))
					factored := b.Have(
						"the widths e^(x(u)) are the scale times the rescaled widths",
						"(λu:(complex → complex). "+
							"    exp(«normalizedLogRadius»(x) / «totalPlaceWeight») * "+
							"    exp(x(u) - «normalizedLogRadius»(x) / «totalPlaceWeight»)) = "+
							"λu:(complex → complex). exp(x(u))",
						Funext(),
						Derive(func(c *Argument) {
							c.FixAs[place]("u")
							sum := c.Have(
								"r/W + (x(u) − r/W) = x(u)",
								"«normalizedLogRadius»(x) / «totalPlaceWeight» + "+
									"(x(u) - «normalizedLogRadius»(x) / «totalPlaceWeight») = "+
									"x(u)",
								ByArith())
							c.Show(
								"so the exponentials multiply to exp(x(u))",
								By(
									sum,
									At(
										real_exp_log.ExpAdd,
										c.TermAs[Real]("«normalizedLogRadius»(x) / «totalPlaceWeight»"),
										c.TermAs[Real]("x(u) - «normalizedLogRadius»(x) / «totalPlaceWeight»"))))
						}))
					twice := b.Have(
						"2·(r/W) = (2/W)·r",
						"&2 * («normalizedLogRadius»(x) / «totalPlaceWeight») = "+
							"&2 / «totalPlaceWeight» * «normalizedLogRadius»(x)",
						ByArith(
							Normalized,
							At(real_field.RealDivDef, b.TermAs[Real]("&2"), b.TermAs[Real]("«totalPlaceWeight»")),
							At(
								real_field.RealDivDef,
								b.TermAs[Real]("«normalizedLogRadius»(x)"),
								b.TermAs[Real]("«totalPlaceWeight»"))))
					squared := b.Have(
						"so exp(r/W)² = exp((2/W)·r)",
						"exp(«normalizedLogRadius»(x) / «totalPlaceWeight») ^ 2 = "+
							"exp(&2 / «totalPlaceWeight» * «normalizedLogRadius»(x))",
						By(
							twice,
							At(
								real_exp_log.ExpNatMul,
								b.TermAs[Nat]("2"),
								b.TermAs[Real]("«normalizedLogRadius»(x) / «totalPlaceWeight»"))))
					exponent := b.Have(
						"so −d·exp(r/W)² = −(d·exp((2/W)·r))",
						"-d * exp(«normalizedLogRadius»(x) / «totalPlaceWeight») ^ 2 = "+
							"-(d * exp(&2 / «totalPlaceWeight» * «normalizedLogRadius»(x)))",
						ByArith(squared))
					b.Show(
						"the decay estimate at the scale exp(r/W) and the rescaled widths",
						By(
							estimate.At(
								b.TermAs[Real]("exp(«normalizedLogRadius»(x) / «totalPlaceWeight»)"),
								b.TermAs[Fun[place, Real]](
									"λu:(complex → complex). exp(x(u) - «normalizedLogRadius»(x) / «totalPlaceWeight»)")),
							aboveFloor,
							scaleAtLeastOne,
							factored,
							exponent))
				}))
			a.Take(C)
			a.Take(d)
			a.Show(
				"so C and d serve",
				By(dPositive, bound))
		})

		// A unit shifts the logarithmic widths by the logarithms of its absolute values at the places
		// without changing the theta series or the normalized scale.
		thetaPeriodicity := ctx.Lemma(Statement{
			Binders:    "∀K:field_ops(complex). ∀I:set(complex). ∀a:complex. ∀x:((complex → complex) → real).",
			Hypotheses: []string{"nf_host(K)", "«idealInvertible»(I)", "a ∈ nf_units(K)"},
			Conclusion: "«thetaAtLogs»(«shiftedArchLogs») = «thetaAtLogs»(x) ∧ " +
				"«logscale»(I, «shiftedArchLogs») = «logscale»(I, x)",
		}, func(
			arg *Argument,
			K *Expr[FieldOps[Complex]],
			I *Expr[Set[Complex]],
			a *Expr[Complex],
			x *Arrow[Fun[Complex, Complex], Real],
			host, invertible, unit Fact,
		) {
			type place = Fun[Complex, Complex]
			arch := arg.TermAs[Set[place]]("nf_arch(K)")
			aInK := arg.Have(
				"a unit is a nonzero element of K",
				"a ∈ K.carrier ∧ a ≠ complex_of_real(&0)",
				By(host, unit, unit_theorem.UnitInverseIn))
			embeddings := arg.Have(
				"the places are embeddings of K",
				"nf_arch(K) ⊆ nf_embeddings(K)",
				By(number_field_lattice.ArchPlaces.At(K)))
			positive := arg.Have(
				"so |u(a)| is positive at every place",
				"∀u:(complex → complex). u ∈ nf_arch(K) ⇒ &0 < |u(a)|",
				BySets(host, unit, aInK, embeddings, number_field_places.EmbeddingAbsPositive))
			widths := arg.Have(
				"adding log |u(a)| to a logarithmic width multiplies the width by |u(a)|",
				"∀u:(complex → complex). u ∈ nf_arch(K) ⇒ exp(«shiftedArchLogs»(u)) = exp(x(u)) * |u(a)|",
				Derive(func(b *Argument) {
					u := b.FixAs[place]("u")
					isPlace := b.Assume()
					b.Show(
						"exp(x(u) + log |u(a)|) = exp(x(u))·|u(a)|",
						By(
							positive,
							isPlace,
							real_exp_log.ExpLog.At(b.TermAs[Real]("|u(a)|")),
							real_exp_log.ExpAdd.At(x.Apply(u), b.TermAs[Real]("log(|u(a)|)"))))
				}))
			scaledWidths := arg.Have(
				"so theta at the shifted logarithms is theta at the widths scaled by |u(a)|",
				"«thetaAtLogs»(«shiftedArchLogs») = nf_theta(K, I, λu:(complex → complex). exp(x(u)) * |u(a)|)",
				By(
					widths,
					ThetaDependsOnArchWidths.At(
						K,
						I,
						arg.TermAs[Fun[place, Real]]("λu:(complex → complex). exp(«shiftedArchLogs»(u))"),
						arg.TermAs[Fun[place, Real]]("λu:(complex → complex). exp(x(u)) * |u(a)|"))))
			unchanged := arg.Have(
				"which a unit leaves unchanged",
				"nf_theta(K, I, λu:(complex → complex). exp(x(u)) * |u(a)|) = «thetaAtLogs»(x)",
				By(
					host,
					invertible,
					unit,
					ThetaUnitInvariant.At(K, I, arg.TermAs[Fun[place, Real]]("λu:(complex → complex). exp(x(u))"), a)))
			finitePlaces := arg.Have(
				"the places are finitely many",
				"finite(nf_arch(K))",
				By(host, number_field_lattice.ArchPlacesFiniteNonempty))
			termwise := arg.Have(
				"each weighted shifted logarithm splits into its two parts",
				Statement{
					Binders:    "∀u:(complex → complex).",
					Hypotheses: []string{"u ∈ nf_arch(K)"},
					Conclusion: "&nf_mult(u) * «shiftedArchLogs»(u) = &nf_mult(u) * x(u) + &nf_mult(u) * log(|u(a)|)",
				},
				ByArith())
			split := arg.Have(
				"so the weighted sum of the shifted logarithms is the weighted sums of x and of log |u(a)| added",
				"Σ_{u∈nf_arch(K)} &nf_mult(u) * «shiftedArchLogs»(u) = "+
					"Σ_{u∈nf_arch(K)} &nf_mult(u) * x(u) + Σ_{u∈nf_arch(K)} &nf_mult(u) * log(|u(a)|)",
				By(
					finitePlaces,
					termwise,
					real_sum.Congruence.At(
						arch,
						arg.TermAs[Fun[place, Real]]("λu:(complex → complex). &nf_mult(u) * «shiftedArchLogs»(u)"),
						arg.TermAs[Fun[place, Real]](
							"λu:(complex → complex). &nf_mult(u) * x(u) + &nf_mult(u) * log(|u(a)|)")),
					real_sum.Add.At(
						arg.TermAs[Fun[place, Real]]("λu:(complex → complex). &nf_mult(u) * x(u)"),
						arg.TermAs[Fun[place, Real]]("λu:(complex → complex). &nf_mult(u) * log(|u(a)|)"),
						arch)))
			unitSum := arg.Have(
				"the weighted logarithms of the absolute values of a unit sum to zero",
				"Σ_{u∈nf_arch(K)} &nf_mult(u) * log(|u(a)|) = &0",
				By(host, unit, unit_theorem.UnitLogSum))
			sums := arg.Have(
				"so the shift leaves the weighted sum of the logarithmic widths unchanged",
				"Σ_{u∈nf_arch(K)} &nf_mult(u) * «shiftedArchLogs»(u) = Σ_{u∈nf_arch(K)} &nf_mult(u) * x(u)",
				ByArith(split, unitSum))
			arg.Show(
				"so the theta series and the normalized scale are unchanged",
				By(scaledWidths, unchanged, sums))
		})

		// Read through an archimedean chart, the theta series and the normalized scale are periodic
		// under the translations by the logarithm vectors of units.
		radiusPeriodicity := ctx.Lemma(Statement{
			Binders: "∀K:field_ops(complex). " +
				"∀n:num. " +
				"∀u:(num → complex → complex). " +
				"∀I:set(complex). " +
				"∀d x:(num → real).",
			Hypotheses: []string{
				"nf_host(K)",
				"nf_arch_chart(K, n, u)",
				"«idealInvertible»(I)",
				"d ∈ «unitShiftRange»",
			},
			Conclusion: "«thetaAtLogs»(λw:(complex → complex). «stripArchLogs»(«plusShift»(d, x), w)) = " +
				"«thetaAtLogs»(λw:(complex → complex). «stripArchLogs»(x, w)) ∧ " +
				"«logscale»(I, λw:(complex → complex). «stripArchLogs»(«plusShift»(d, x), w)) = " +
				"«logscale»(I, λw:(complex → complex). «stripArchLogs»(x, w))",
		}, func(
			arg *Argument,
			K *Expr[FieldOps[Complex]],
			n *Expr[Nat],
			u *Arrow2[Nat, Complex, Complex],
			I *Expr[Set[Complex]],
			d, x *Arrow[Nat, Real],
			host, chart, invertible, shift Fact,
		) {
			type place = Fun[Complex, Complex]
			arch := arg.TermAs[Set[place]]("nf_arch(K)")
			rows := arg.TermAs[Set[Nat]]("{j:num | j < n}")
			a, logVector := arg.ObtainAs[Complex](
				"d is the logarithm vector of a unit a",
				"∃a:complex. a ∈ nf_units(K) ∧ d = λj:num. «unitShift»(a, j)",
				BySets(shift),
				Named("a"))
			chartImage := arg.Have(
				"the chart enumerates the places",
				"image(u, {j:num | j < n}) = nf_arch(K)",
				By(chart, unit_theorem.NfArchChartDef))
			shifted := arg.Have(
				"at each place v the translate by d adds log |v(a)| to the chart coordinate",
				Statement{
					Binders:    "∀v:(complex → complex).",
					Hypotheses: []string{"v ∈ nf_arch(K)"},
					Conclusion: "«stripArchLogs»(«plusShift»(d, x), v) = «stripArchLogs»(x, v) + log(|v(a)|)",
				},
				Derive(func(b *Argument) {
					v := b.FixAs[place]("v")
					isPlace := b.Assume()
					inImage := b.Have(
						"v is a value of the chart",
						"v ∈ image(u, {j:num | j < n})",
						By(isPlace, chartImage))
					index := b.Have(
						"so its chart index lies below n and the chart takes it to v",
						"inverse_on({j:num | j < n}, u, v) < n ∧ u(inverse_on({j:num | j < n}, u, v)) = v",
						BySets(inImage, functions.InverseOnIn.At(rows, u, v), functions.InverseOnRight.At(rows, u, v)))
					b.Show(
						"at that index d is log |v(a)|",
						ByArith(
							Normalized,
							index,
							logVector,
							vec_space.VecAddDef.At(
								b.TermAs[Op[Real]]("real_add"),
								x,
								d,
								b.TermAs[Nat]("inverse_on({j:num | j < n}, u, v)"))))
				}))
			theta := arg.Have(
				"so theta at the translated chart coordinates is "+
					"theta at the place coordinates shifted by log |v(a)|",
				"«thetaAtLogs»(λw:(complex → complex). «stripArchLogs»(«plusShift»(d, x), w)) = "+
					"«thetaAtLogs»(λw:(complex → complex). «stripArchLogs»(x, w) + log(|w(a)|))",
				By(
					shifted,
					ThetaDependsOnArchWidths.At(
						K,
						I,
						arg.TermAs[Fun[place, Real]]("λv:(complex → complex). exp(«stripArchLogs»(«plusShift»(d, x), v))"),
						arg.TermAs[Fun[place, Real]]("λv:(complex → complex). exp(«stripArchLogs»(x, v) + log(|v(a)|))"))))
			sums := arg.Have(
				"and the weighted sum of the translated chart coordinates is that of the shifted place coordinates",
				"Σ_{v∈nf_arch(K)} &nf_mult(v) * «stripArchLogs»(«plusShift»(d, x), v) = "+
					"Σ_{v∈nf_arch(K)} &nf_mult(v) * («stripArchLogs»(x, v) + log(|v(a)|))",
				By(
					shifted,
					real_sum.Congruence.At(
						arch,
						arg.TermAs[Fun[place, Real]](
							"λv:(complex → complex). &nf_mult(v) * «stripArchLogs»(«plusShift»(d, x), v)"),
						arg.TermAs[Fun[place, Real]](
							"λv:(complex → complex). &nf_mult(v) * («stripArchLogs»(x, v) + log(|v(a)|))"))))
			periodic := arg.Have(
				"the shift by the unit a leaves theta and the normalized scale unchanged",
				"«thetaAtLogs»(λw:(complex → complex). «stripArchLogs»(x, w) + log(|w(a)|)) = "+
					"«thetaAtLogs»(λw:(complex → complex). «stripArchLogs»(x, w)) ∧ "+
					"«logscale»(I, λw:(complex → complex). «stripArchLogs»(x, w) + log(|w(a)|)) = "+
					"«logscale»(I, λw:(complex → complex). «stripArchLogs»(x, w))",
				By(
					host,
					invertible,
					logVector,
					At(
						thetaPeriodicity,
						K,
						I,
						a,
						arg.TermAs[Fun[place, Real]]("λv:(complex → complex). «stripArchLogs»(x, v)"))))
			arg.Show(
				"so the translate by d has the same theta and normalized scale",
				By(theta, sums, periodic))
		})

		// For large equal widths the theta series of an ideal is close to 1, hence not zero.
		thetaNonzeroAtLargeWidth := ctx.Lemma(Statement{
			Binders:    "∀K:field_ops(complex). ∀I:set(complex).",
			Hypotheses: []string{"nf_host(K)", "«idealInvertible»(I)"},
			Conclusion: "∃b:real. «thetaAtLogs»(λu:(complex → complex). b) ≠ complex_of_real(&0)",
		}, func(a *Argument, K *Expr[FieldOps[Complex]], I *Expr[Set[Complex]], host, invertible Fact) {
			C, _, decay := a.Obtain2As[Real, Real](
				"theta tends to 1 as widths at least 1 grow by a factor A ≥ 1",
				"∃C d:real. "+
					"    &0 < d ∧ "+
					"    (∀A:real. ∀v:((complex → complex) → real). "+
					"        &1 ≤ A ∧ (∀u:(complex → complex). u ∈ nf_arch(K) ⇒ &1 ≤ v(u)) ⇒ "+
					"        |nf_theta(K, I, λu:(complex → complex). A * v(u)) - &1| ≤ C * exp(-d * A ^ 2))",
				By(
					host,
					invertible,
					IdealTheta.At(K, I, a.TermAs[Fun[Fun[Complex, Complex], Real]]("λu:(complex → complex). &1"))),
				Named("C", "d"))
			decayParts := a.Conjuncts(
				decay,
				"d is positive",
				"the decay estimate")
			dPositive, estimate := decayParts[0], decayParts[1]
			width := a.TermAs[Real]("&1 + (|C| + &1) / d")
			absC := a.Have(
				"|C| is nonnegative and at least C",
				"&0 ≤ |C| ∧ C ≤ |C|",
				By(real_sgn_abs.AbsNonneg.At(C), real_sgn_abs.AbsDominates.At(C)))
			ratio := a.Have(
				"(|C| + 1)/d is positive",
				"&0 < (|C| + &1) / d",
				ByArith(dPositive, absC))
			widthBounds := a.Have(
				"so the width A = 1 + (|C| + 1)/d is at least 1",
				"&1 ≤ &1 + (|C| + &1) / d ∧ &0 < &1 + (|C| + &1) / d",
				ByArith(ratio))
			scaledWidth := a.Have(
				"d·A = 1 + |C| + d",
				"&1 + |C| + d = d * (&1 + (|C| + &1) / d)",
				ByArith(dPositive))
			squareAbove := a.Have(
				"A ≤ A², as A ≥ 1",
				"&1 + (|C| + &1) / d ≤ (&1 + (|C| + &1) / d) ^ 2",
				ByArith(widthBounds))
			scaledSquare := a.Have(
				"so d·A ≤ d·A²",
				"d * (&1 + (|C| + &1) / d) ≤ d * (&1 + (|C| + &1) / d) ^ 2",
				ByArith(dPositive, squareAbove, real_order_ring.LessEqMulLeft))
			belowSquare := a.Have(
				"so C < 1 + d·A²",
				"C < &1 + d * (&1 + (|C| + &1) / d) ^ 2",
				ByArith(absC, dPositive, scaledWidth, scaledSquare))
			tangent := a.Have(
				"1 + d·A² ≤ exp(d·A²)",
				"&1 + d * (&1 + (|C| + &1) / d) ^ 2 ≤ exp(d * (&1 + (|C| + &1) / d) ^ 2)",
				By(real_exp_log.ExpTangent.At(a.TermAs[Real]("d * (&1 + (|C| + &1) / d) ^ 2"))))
			reciprocal := a.Have(
				"exp(d·A²)·exp(−d·A²) = 1 and exp(−d·A²) is positive",
				"exp(d * (&1 + (|C| + &1) / d) ^ 2) * exp(-(d * (&1 + (|C| + &1) / d) ^ 2)) = &1 ∧ "+
					"&0 < exp(-(d * (&1 + (|C| + &1) / d) ^ 2))",
				ByArith(
					real_exp_log.ExpPositive.At(a.TermAs[Real]("-(d * (&1 + (|C| + &1) / d) ^ 2)")),
					real_exp_log.ExpAdd.At(
						a.TermAs[Real]("d * (&1 + (|C| + &1) / d) ^ 2"),
						a.TermAs[Real]("-(d * (&1 + (|C| + &1) / d) ^ 2)")),
					real_exp_log.ExpZero))
			small := a.Have(
				"so C·exp(−d·A²) < 1",
				"C * exp(-(d * (&1 + (|C| + &1) / d) ^ 2)) < &1",
				ByArith(tangent, belowSquare, reciprocal))
			unitWidths := a.Have(
				"the unit widths are at least 1",
				"∀u:(complex → complex). u ∈ nf_arch(K) ⇒ &1 ≤ (λu:(complex → complex). &1)(u)",
				By(real_order_ring.LessEqRefl))
			atWidth := a.Have(
				"the decay estimate at the unit widths scaled by A",
				"|nf_theta(K, I, λu:(complex → complex). (&1 + (|C| + &1) / d) * &1) - &1| ≤ "+
					"C * exp(-d * (&1 + (|C| + &1) / d) ^ 2)",
				By(
					unitWidths,
					widthBounds,
					estimate.At(width, a.TermAs[Fun[Fun[Complex, Complex], Real]]("λu:(complex → complex). &1"))))
			constantWidth := a.Have(
				"the widths A·1 are the constant width A",
				"(λu:(complex → complex). (&1 + (|C| + &1) / d) * &1) = "+
					"λu:(complex → complex). &1 + (|C| + &1) / d",
				Funext(),
				ByArith())
			nearOne := a.Have(
				"so theta at the constant width A lies within distance less than 1 of 1",
				"|nf_theta(K, I, λu:(complex → complex). &1 + (|C| + &1) / d) - &1| < &1",
				ByArith(Normalized, constantWidth, atWidth, small))
			a.Take(a.TermAs[Real]("log(&1 + (|C| + &1) / d)"))
			logWidth := a.Have(
				"the width exp(log A) is A",
				"exp(log(&1 + (|C| + &1) / d)) = &1 + (|C| + &1) / d",
				By(widthBounds, real_exp_log.ExpLog.At(width)))
			minusOne := a.Have(
				"0 − 1 is the real number −1",
				"complex_of_real(&0) - &1 = complex_of_real(-&1)",
				ByArith(complex_field.OfRealSub))
			zeroDistance := a.Have(
				"so 0 lies at distance 1 from 1",
				"|complex_of_real(&0) - &1| = &1",
				By(
					minusOne,
					complex_abs.AbsOfReal.At(a.TermAs[Real]("-&1")),
					real_sgn_abs.AbsEven.At(a.TermAs[Real]("&1")),
					real_sgn_abs.AbsOfOne))
			a.Show(
				"so theta at the width A is not 0",
				ByArith(Normalized, zeroDistance, logWidth, nearOne))
		})

		// Moving a nonzero scalar a from the ideal to the widths: theta of aI at the widths exp(x) is
		// theta of I at the logarithmic widths shifted by log |u(a)|.
		thetaPrincipalLogShift := ctx.Lemma(Statement{
			Binders:    "∀K:field_ops(complex). ∀I:set(complex). ∀a:complex. ∀x:((complex → complex) → real).",
			Hypotheses: []string{"nf_host(K)", "I ⊆ K.carrier", "a ∈ K.carrier", "a ≠ &0"},
			Conclusion: "nf_theta(K, «scaleIdeal», λu:(complex → complex). exp(x(u))) = " +
				"«thetaAtLogs»(«shiftedArchLogs»)",
		}, func(
			arg *Argument,
			K *Expr[FieldOps[Complex]],
			I *Expr[Set[Complex]],
			a *Expr[Complex],
			x *Arrow[Fun[Complex, Complex], Real],
			host, inK, aInK, nonzero Fact,
		) {
			type place = Fun[Complex, Complex]
			embeddings := arg.Have(
				"the places are embeddings of K",
				"nf_arch(K) ⊆ nf_embeddings(K)",
				By(number_field_lattice.ArchPlaces.At(K)))
			positive := arg.Have(
				"an embedding does not vanish at the nonzero a, so |u(a)| is positive at every place",
				"∀u:(complex → complex). u ∈ nf_arch(K) ⇒ &0 < |u(a)|",
				Derive(func(b *Argument) {
					u := b.FixAs[place]("u")
					isPlace := b.Assume()
					embedding := b.Have(
						"u is an embedding",
						"u ∈ nf_embeddings(K)",
						BySets(isPlace, embeddings))
					b.Show(
						"which is nonzero at a",
						By(host, aInK, nonzero, embedding, number_field_places.EmbeddingAbsPositive.At(K, u, a)))
				}))
			widths := arg.Have(
				"scaling a width exp(x(u)) by |u(a)| adds log |u(a)| to its logarithm",
				"∀u:(complex → complex). u ∈ nf_arch(K) ⇒ exp(x(u)) * |u(a)| = exp(«shiftedArchLogs»(u))",
				Derive(func(b *Argument) {
					u := b.FixAs[place]("u")
					isPlace := b.Assume()
					b.Show(
						"exp(x(u) + log |u(a)|) = exp(x(u))·|u(a)|",
						By(
							positive,
							isPlace,
							real_exp_log.ExpAdd.At(x.Apply(u), b.TermAs[Real]("log(|u(a)|)")),
							real_exp_log.ExpLog.At(b.TermAs[Real]("|u(a)|"))))
				}))
			scaled := arg.Have(
				"theta of aI is theta of I with the widths scaled by |u(a)|",
				"nf_theta(K, «scaleIdeal», λu:(complex → complex). exp(x(u))) = "+
					"nf_theta(K, I, λu:(complex → complex). exp(x(u)) * |u(a)|)",
				By(
					host,
					inK,
					aInK,
					nonzero,
					At(ThetaScaledIdeal, K, I, a, arg.TermAs[Fun[place, Real]]("λu:(complex → complex). exp(x(u))"))))
			arg.Show(
				"which is theta of I at the shifted logarithmic widths",
				By(
					widths,
					scaled,
					ThetaDependsOnArchWidths.At(
						K,
						I,
						arg.TermAs[Fun[place, Real]]("λu:(complex → complex). exp(x(u)) * |u(a)|"),
						arg.TermAs[Fun[place, Real]]("λu:(complex → complex). exp(«shiftedArchLogs»(u))"))))
		})

		// The covolume of aI is the covolume of I times exp(Σ_u m_u·log |u(a)|): theta inversion
		// at I and at aI, at widths that the shift by log |u(a)| carries into each other, forces the
		// two normalized scales to agree.
		volumePrincipalScale := ctx.Lemma(Statement{
			Binders: "∀K:field_ops(complex). ∀I J:set(complex). ∀a:complex.",
			Hypotheses: []string{
				"nf_host(K)",
				"«idealInvertible»(I)",
				"«idealInvertible»(J)",
				"a ∈ K.carrier",
				"a ≠ &0",
				"J = «scaleIdeal»",
			},
			Conclusion: "nf_volume(K, J) = nf_volume(K, I) * exp(Σ_{u∈nf_arch(K)} &nf_mult(u) * log(|u(a)|))",
		}, func(
			arg *Argument,
			K *Expr[FieldOps[Complex]],
			I, J *Expr[Set[Complex]],
			a *Expr[Complex],
			host, invertibleI, invertibleJ, aInK, nonzero, scaled Fact,
		) {
			type place = Fun[Complex, Complex]
			arch := arg.TermAs[Set[place]]("nf_arch(K)")
			integers := arg.TermAs[Set[Complex]]("nf_integers(K).carrier")
			dualI := arg.TermAs[Set[Complex]]("«dual»(I)")
			dualJ := arg.TermAs[Set[Complex]]("«dual»(J)")
			duals := arg.Have(
				"the trace duals of I and J are invertible",
				"«idealInvertible»(«dual»(I)) ∧ «idealInvertible»(«dual»(J))",
				By(
					host,
					invertibleI,
					invertibleJ,
					number_field_lattice.TraceIdealDual.At(K, I),
					number_field_lattice.TraceIdealDual.At(K, J)))
			inK := arg.Have(
				"I and the dual of J lie in K",
				"I ⊆ K.carrier ∧ «dual»(J) ⊆ K.carrier",
				By(
					invertibleI,
					duals,
					fractional_ideal.InvertibleFractionalInField.At(K, integers, I),
					fractional_ideal.InvertibleFractionalInField.At(K, integers, dualJ)))
			dualScaled := arg.Have(
				"the dual of I is a times the dual of J = aI",
				"«dual»(I) = image(λx:complex. a * x, «dual»(J))",
				By(host, aInK, nonzero, scaled, At(TraceDualOfMultiple, K, I, a)))
			_, nonzeroTheta := arg.ObtainAs[Real](
				"at some constant logarithmic width b the theta series of the dual of I is not zero",
				"∃b:real. nf_theta(K, «dual»(I), λu:(complex → complex). exp(b)) ≠ &0",
				By(host, duals, At(thetaNonzeroAtLargeWidth, K, dualI)),
				Named("b"))
			backToConstant := arg.Have(
				"the widths −b − log |u(a)| shifted by log |u(a)| are the constant −b",
				"(λu:(complex → complex). -b - log(|u(a)|) + log(|u(a)|)) = λu:(complex → complex). -b",
				Funext(),
				ByArith())
			reflectedShift := arg.Have(
				"the widths b shifted by log |u(a)| are the reflected widths of −b − log |u(a)|",
				"(λu:(complex → complex). b + log(|u(a)|)) = λu:(complex → complex). -(-b - log(|u(a)|))",
				Funext(),
				ByArith())
			reflectedConstant := arg.Have(
				"the reflected widths of −b are b",
				"(λu:(complex → complex). -(-b)) = λu:(complex → complex). b",
				Funext(),
				ByArith())
			thetaOfJ := arg.Have(
				"θ(J) at the widths −b − log |u(a)| is θ(I) at the constant width −b",
				"nf_theta(K, J, λu:(complex → complex). exp(-b - log(|u(a)|))) = "+
					"nf_theta(K, I, λu:(complex → complex). exp(-b))",
				By(
					backToConstant,
					host,
					inK,
					aInK,
					nonzero,
					scaled,
					At(
						thetaPrincipalLogShift,
						K,
						I,
						a,
						arg.TermAs[Fun[place, Real]]("λu:(complex → complex). -b - log(|u(a)|)"))))
			thetaOfDuals := arg.Have(
				"and θ of the dual of I at the width b is θ of the dual of J at the reflected widths",
				"nf_theta(K, «dual»(I), λu:(complex → complex). exp(b)) = "+
					"nf_theta(K, «dual»(J), λu:(complex → complex). exp(-(-b - log(|u(a)|))))",
				By(
					host,
					inK,
					aInK,
					nonzero,
					dualScaled,
					reflectedShift,
					At(
						thetaPrincipalLogShift,
						K,
						dualJ,
						a,
						arg.TermAs[Fun[place, Real]]("λu:(complex → complex). b"))))
			inversionAtI := arg.Have(
				"theta inversion at I with the width −b",
				"nf_theta(K, I, λu:(complex → complex). exp(-b)) * &«logscale»(I, λu:(complex → complex). -b) = "+
					"nf_theta(K, «dual»(I), λu:(complex → complex). exp(b)) ∧ "+
					"&0 < «logscale»(I, λu:(complex → complex). -b)",
				By(
					host,
					invertibleI,
					reflectedConstant,
					ThetaInversionAtLogWidths.At(K, I, arg.TermAs[Fun[place, Real]]("λu:(complex → complex). -b"))))
			inversionAtJ := arg.Have(
				"theta inversion at J with the widths −b − log |u(a)|",
				"nf_theta(K, J, λu:(complex → complex). exp(-b - log(|u(a)|))) * "+
					"&«logscale»(J, λu:(complex → complex). -b - log(|u(a)|)) = "+
					"nf_theta(K, «dual»(J), λu:(complex → complex). exp(-(-b - log(|u(a)|))))",
				By(
					host,
					invertibleJ,
					ThetaInversionAtLogWidths.At(
						K,
						J,
						arg.TermAs[Fun[place, Real]]("λu:(complex → complex). -b - log(|u(a)|)"))))
			thetaNonzero := arg.Have(
				"θ(I) at the width −b is not zero, its product with the scale being θ of the dual",
				"nf_theta(K, I, λu:(complex → complex). exp(-b)) ≠ &0",
				ByArith(nonzeroTheta, inversionAtI))
			bothSides := arg.Have(
				"so θ(I) at −b times the scale of I is the same theta times the scale of J",
				"nf_theta(K, I, λu:(complex → complex). exp(-b)) * &«logscale»(I, λu:(complex → complex). -b) = "+
					"nf_theta(K, J, λu:(complex → complex). exp(-b - log(|u(a)|))) * "+
					"&«logscale»(J, λu:(complex → complex). -b - log(|u(a)|))",
				By(inversionAtI, inversionAtJ, thetaOfDuals))
			scalesComplex := arg.Have(
				"cancelling the nonzero theta value, the two normalized scales agree",
				"complex_of_real(«logscale»(I, λu:(complex → complex). -b)) = "+
					"&«logscale»(J, λu:(complex → complex). -b - log(|u(a)|))",
				ByArith(thetaNonzero, bothSides, inversionAtJ, thetaOfJ, inversionAtI))
			scales := arg.Have(
				"as real numbers",
				"«logscale»(I, λu:(complex → complex). -b) = "+
					"«logscale»(J, λu:(complex → complex). -b - log(|u(a)|))",
				By(
					scalesComplex,
					complex_field.OfRealInjective.At(
						arg.TermAs[Real]("«logscale»(I, λu:(complex → complex). -b)"),
						arg.TermAs[Real]("«logscale»(J, λu:(complex → complex). -b - log(|u(a)|))"))))
			finitePlaces := arg.Have(
				"the places are finitely many",
				"finite(nf_arch(K))",
				By(host, number_field_lattice.ArchPlacesFiniteNonempty))
			termwise := arg.Have(
				"at each place the weighted widths −b − log |u(a)| and log |u(a)| add up to the weighted −b",
				Statement{
					Binders:    "∀u:(complex → complex).",
					Hypotheses: []string{"u ∈ nf_arch(K)"},
					Conclusion: "&nf_mult(u) * (-b - log(|u(a)|)) + &nf_mult(u) * log(|u(a)|) = &nf_mult(u) * -b",
				},
				ByArith())
			sums := arg.Have(
				"so do the weighted sums",
				"Σ_{u∈nf_arch(K)} &nf_mult(u) * (-b - log(|u(a)|)) + "+
					"Σ_{u∈nf_arch(K)} &nf_mult(u) * log(|u(a)|) = "+
					"Σ_{u∈nf_arch(K)} &nf_mult(u) * -b",
				By(
					finitePlaces,
					termwise,
					real_sum.Add.At(
						arg.TermAs[Fun[place, Real]]("λu:(complex → complex). &nf_mult(u) * (-b - log(|u(a)|))"),
						arg.TermAs[Fun[place, Real]]("λu:(complex → complex). &nf_mult(u) * log(|u(a)|)"),
						arch),
					real_sum.Congruence.At(
						arch,
						arg.TermAs[Fun[place, Real]]("λu:(complex → complex). &nf_mult(u) * -b"),
						arg.TermAs[Fun[place, Real]](
							"λu:(complex → complex). &nf_mult(u) * (-b - log(|u(a)|)) + &nf_mult(u) * log(|u(a)|)"))))
			exponentials := arg.Have(
				"so the exponential of the weighted −b is the product of the two exponentials",
				"exp(Σ_{u∈nf_arch(K)} &nf_mult(u) * -b) = "+
					"exp(Σ_{u∈nf_arch(K)} &nf_mult(u) * (-b - log(|u(a)|))) * "+
					"exp(Σ_{u∈nf_arch(K)} &nf_mult(u) * log(|u(a)|))",
				By(
					sums,
					real_exp_log.ExpAdd.At(
						arg.TermAs[Real]("Σ_{u∈nf_arch(K)} &nf_mult(u) * (-b - log(|u(a)|))"),
						arg.TermAs[Real]("Σ_{u∈nf_arch(K)} &nf_mult(u) * log(|u(a)|)"))))
			positive := arg.Have(
				"the exponential of the weighted widths of J is positive",
				"&0 < exp(Σ_{u∈nf_arch(K)} &nf_mult(u) * (-b - log(|u(a)|)))",
				By(real_exp_log.ExpPositive.At(
					arg.TermAs[Real]("Σ_{u∈nf_arch(K)} &nf_mult(u) * (-b - log(|u(a)|))"))))
			arg.Show(
				"cancelling it, the covolume of J is the covolume of I times exp(Σ m_u log |u(a)|)",
				ByArith(Normalized, exponentials, scales, positive))
		})

		// Scaling the ideal by a moves the theta series and the normalized scale from J = aI to I at
		// the logarithmic widths shifted by log |u(a)|.
		normalizedIdealScale := ctx.Lemma(Statement{
			Binders: "∀K:field_ops(complex). " +
				"∀I J:set(complex). " +
				"∀a:complex. " +
				"∀x:((complex → complex) → real).",
			Hypotheses: []string{
				"nf_host(K)",
				"«idealInvertible»(I)",
				"«idealInvertible»(J)",
				"a ∈ K.carrier",
				"a ≠ &0",
				"J = «scaleIdeal»",
			},
			Conclusion: "nf_theta(K, J, λu:(complex → complex). exp(x(u))) = " +
				"«thetaAtLogs»(«shiftedArchLogs») ∧ " +
				"«logscale»(J, x) = «logscale»(I, «shiftedArchLogs»)",
		}, func(
			arg *Argument,
			K *Expr[FieldOps[Complex]],
			I, J *Expr[Set[Complex]],
			a *Expr[Complex],
			x *Arrow[Fun[Complex, Complex], Real],
			host, invertibleI, invertibleJ, aInK, nonzero, scaled Fact,
		) {
			type place = Fun[Complex, Complex]
			arch := arg.TermAs[Set[place]]("nf_arch(K)")
			inK := arg.Have(
				"I lies in K",
				"I ⊆ K.carrier",
				By(
					invertibleI,
					fractional_ideal.InvertibleFractionalInField.At(
						K, arg.TermAs[Set[Complex]]("nf_integers(K).carrier"), I)))
			theta := arg.Have(
				"θ(J) at the widths exp(x) is θ(I) at the shifted logarithmic widths",
				"nf_theta(K, J, λu:(complex → complex). exp(x(u))) = «thetaAtLogs»(«shiftedArchLogs»)",
				By(host, inK, aInK, nonzero, scaled, At(thetaPrincipalLogShift, K, I, a, x)))
			volume := arg.Have(
				"the covolume of J is that of I times exp(Σ m_u log |u(a)|)",
				"nf_volume(K, J) = nf_volume(K, I) * exp(Σ_{u∈nf_arch(K)} &nf_mult(u) * log(|u(a)|))",
				By(host, invertibleI, invertibleJ, aInK, nonzero, scaled, At(volumePrincipalScale, K, I, J, a)))
			finitePlaces := arg.Have(
				"the places are finitely many",
				"finite(nf_arch(K))",
				By(host, number_field_lattice.ArchPlacesFiniteNonempty))
			termwise := arg.Have(
				"at each place the weighted shifted width is the weighted width plus the weighted log |u(a)|",
				Statement{
					Binders:    "∀u:(complex → complex).",
					Hypotheses: []string{"u ∈ nf_arch(K)"},
					Conclusion: "&nf_mult(u) * log(|u(a)|) + &nf_mult(u) * x(u) = &nf_mult(u) * «shiftedArchLogs»(u)",
				},
				ByArith())
			sums := arg.Have(
				"so the weighted sum of the shifted widths is the sum of the weighted log |u(a)| and widths",
				"Σ_{u∈nf_arch(K)} &nf_mult(u) * log(|u(a)|) + Σ_{u∈nf_arch(K)} &nf_mult(u) * x(u) = "+
					"Σ_{u∈nf_arch(K)} &nf_mult(u) * «shiftedArchLogs»(u)",
				By(
					finitePlaces,
					termwise,
					real_sum.Add.At(
						arg.TermAs[Fun[place, Real]]("λu:(complex → complex). &nf_mult(u) * log(|u(a)|)"),
						arg.TermAs[Fun[place, Real]]("λu:(complex → complex). &nf_mult(u) * x(u)"),
						arch),
					real_sum.Congruence.At(
						arch,
						arg.TermAs[Fun[place, Real]]("λu:(complex → complex). &nf_mult(u) * «shiftedArchLogs»(u)"),
						arg.TermAs[Fun[place, Real]](
							"λu:(complex → complex). &nf_mult(u) * log(|u(a)|) + &nf_mult(u) * x(u)"))))
			exponentials := arg.Have(
				"so its exponential is the product of the two exponentials",
				"exp(Σ_{u∈nf_arch(K)} &nf_mult(u) * «shiftedArchLogs»(u)) = "+
					"exp(Σ_{u∈nf_arch(K)} &nf_mult(u) * log(|u(a)|)) * exp(Σ_{u∈nf_arch(K)} &nf_mult(u) * x(u))",
				By(
					sums,
					real_exp_log.ExpAdd.At(
						arg.TermAs[Real]("Σ_{u∈nf_arch(K)} &nf_mult(u) * log(|u(a)|)"),
						arg.TermAs[Real]("Σ_{u∈nf_arch(K)} &nf_mult(u) * x(u)"))))
			scale := arg.Have(
				"so the normalized scale of J at x is that of I at the shifted widths",
				"«logscale»(J, x) = «logscale»(I, «shiftedArchLogs»)",
				ByArith(Normalized, exponentials, volume))
			arg.Show(
				"so the theta series and the normalized scale both pass from J to I",
				By(theta, scale))
		})

		// On the upper half of a bounded strip each coordinate is bounded by the normalized affine
		// radius: an affine radius r = b + Σ m(j)·x(j) ≥ 0 with weights of total W > 0 and coordinates
		// within R of each other bounds |x(j)| by r/W + R + |b|/W.
		coordinateRadiusBound := ctx.Lemma(Statement{
			Binders: "∀n:num. ∀m x:(num → real). ∀b R:real. ∀j:num.",
			Hypotheses: []string{
				"&0 < «weightedChartMass»",
				"&0 ≤ «affineRadius»(x)",
				"∀j:num. j < n ⇒ &0 ≤ m(j)",
				"∀i j:num. i < n ∧ j < n ⇒ |x(i) - x(j)| ≤ R",
				"j < n",
			},
			Conclusion: "|x(j)| ≤ «affineRadius»(x) / «weightedChartMass» + (R + |b| / «weightedChartMass»)",
			Abbrev: Abbrev{
				{Name: "weightedChartSum", Text: "Σ_{j<n} m(j) * x(j)"},
			},
		}, func(
			a *Argument,
			n *Expr[Nat],
			m, x *Arrow[Nat, Real],
			b, R *Expr[Real],
			massPositive, radiusNonnegative, weightsNonnegative, spread Fact,
			j *Expr[Nat],
			jBelow Fact,
		) {
			rows := a.TermAs[Set[Nat]]("{i:num | i < n}")
			bound := a.TermAs[Real]("«affineRadius»(x) / «weightedChartMass» + (R + |b| / «weightedChartMass»)")
			finiteRows := a.Have(
				"the indices below n are finitely many",
				"finite({i:num | i < n})",
				By(num_segment.FiniteBelowStrict))
			jRow := a.Have(
				"j is one of them",
				"j ∈ {i:num | i < n}",
				BySets(jBelow))
			weights := a.Have(
				"the weights there are nonnegative",
				"∀i:num. i ∈ {i:num | i < n} ⇒ &0 ≤ m(i)",
				BySets(weightsNonnegative))
			near := a.Have(
				"and every coordinate lies within R of x(j)",
				"∀i:num. i ∈ {i:num | i < n} ⇒ |x(i) - x(j)| ≤ R",
				BySets(spread, jBelow))
			upper := a.Have(
				"so the weighted sum is at most W·(x(j) + R)",
				"«weightedChartSum» ≤ «weightedChartMass» * (x(j) + R)",
				By(finiteRows, near, weights, jRow, mellin_integral.WeightedSumUpperBound.At(rows, m, x, R, j)))
			negatedNear := a.Have(
				"the negated coordinates lie within R of −x(j) as well",
				"∀i:num. i ∈ {i:num | i < n} ⇒ |«negativeVector»(x, i) - «negativeVector»(x, j)| ≤ R",
				Derive(func(c *Argument) {
					c.FixAs[Nat]("i")
					iRow := c.Assume()
					negated := c.Have(
						"−x(i) − (−x(j)) = −(x(i) − x(j))",
						"«negativeVector»(x, i) - «negativeVector»(x, j) = -(x(i) - x(j))",
						ByArith())
					c.Show(
						"and |−t| = |t|",
						By(Normalized, near, negated, iRow, real_sgn_abs.AbsEven.At(c.TermAs[Real]("x(i) - x(j)"))))
				}))
			lower := a.Have(
				"so the weighted sum of the negated coordinates is at most W·(−x(j) + R)",
				"Σ_{i<n} m(i) * «negativeVector»(x, i) ≤ «weightedChartMass» * («negativeVector»(x, j) + R)",
				By(
					finiteRows,
					jRow,
					weights,
					negatedNear,
					mellin_integral.WeightedSumUpperBound.At(
						rows, m, a.TermAs[Fun[Nat, Real]]("λi:num. «negativeVector»(x, i)"), R, j)))
			negatedTerms := a.Have(
				"−(m(i)·x(i)) = m(i)·(−x(i))",
				"(λi:num. -(m(i) * x(i))) = λi:num. m(i) * «negativeVector»(x, i)",
				Funext(),
				ByArith())
			negatedSum := a.Have(
				"which is the negated weighted sum",
				"-«weightedChartSum» = Σ_{i<n} m(i) * «negativeVector»(x, i)",
				By(negatedTerms, real_sum.Neg.At(a.TermAs[Fun[Nat, Real]]("λi:num. m(i) * x(i)"), rows)))
			bothSides := a.Have(
				"so W·x(j) and W·(−x(j)) are at most W·R plus the weighted sum, or its negative",
				"«weightedChartMass» * x(j) ≤ «weightedChartSum» + «weightedChartMass» * R ∧ "+
					"«weightedChartMass» * «negativeVector»(x, j) ≤ -«weightedChartSum» + «weightedChartMass» * R",
				ByArith(Normalized, negatedSum, upper, lower))
			absB := a.Have(
				"−|b| ≤ b ≤ |b|",
				"-|b| ≤ b ∧ b ≤ |b|",
				ByArith(real_sgn_abs.AbsBounds.At(b, a.TermAs[Real]("|b|"))))
			expanded := a.Have(
				"W times the bound is r + W·R + |b|",
				"«weightedChartMass» * "+
					"(«affineRadius»(x) / «weightedChartMass» + (R + |b| / «weightedChartMass»)) = "+
					"«affineRadius»(x) + «weightedChartMass» * R + |b|",
				ByArith(massPositive))
			scaledBounds := a.Have(
				"as r ≥ 0, both W·x(j) and W·(−x(j)) are at most W times the bound",
				"«weightedChartMass» * x(j) ≤ "+
					"«weightedChartMass» * "+
					"(«affineRadius»(x) / «weightedChartMass» + (R + |b| / «weightedChartMass»)) ∧ "+
					"«weightedChartMass» * «negativeVector»(x, j) ≤ "+
					"«weightedChartMass» * («affineRadius»(x) / «weightedChartMass» + (R + |b| / «weightedChartMass»))",
				ByArith(expanded, absB, bothSides, massPositive, radiusNonnegative))
			cancelled := a.Have(
				"cancelling the positive W, x(j) and −x(j) are at most the bound",
				"x(j) ≤ «affineRadius»(x) / «weightedChartMass» + (R + |b| / «weightedChartMass») ∧ "+
					"«negativeVector»(x, j) ≤ "+
					"«affineRadius»(x) / «weightedChartMass» + (R + |b| / «weightedChartMass»)",
				By(
					massPositive,
					scaledBounds,
					real_order_ring.LessEqCancelMulLeft.At(
						a.TermAs[Real]("«weightedChartMass»"), a.TermAs[Real]("x(j)"), bound),
					real_order_ring.LessEqCancelMulLeft.At(
						a.TermAs[Real]("«weightedChartMass»"),
						a.TermAs[Real]("«negativeVector»(x, j)"),
						bound)))
			a.Show(
				"so |x(j)| is at most the bound",
				ByArith(cancelled, real_sgn_abs.AbsBounds.At(a.TermAs[Real]("x(j)"), bound)))
		})

		// The square of a sum is at most twice the squares of its parts: the difference of the two
		// sides is the square of p − q.
		squareOfSum := ctx.Lemma(Statement{
			Binders:    "∀p q:real.",
			Conclusion: "(p + q) ^ 2 ≤ &2 * p ^ 2 + &2 * q ^ 2",
		}, func(a *Argument, p, q *Expr[Real]) {
			a.Show(
				"2p² + 2q² − (p + q)² is (p − q)², which is nonnegative",
				ByArith(real_order_ring.SquareNonneg.At(a.TermAs[Real]("p - q"))))
		})

		// Hence the sum of the squares of the coordinates is at most 2n(r/W)² + 2n(R + |b|/W)².
		paddedGaussianRadius := ctx.Lemma(Statement{
			Binders: "∀n:num. ∀m x:(num → real). ∀b R:real.",
			Hypotheses: []string{
				"&0 < «weightedChartMass»",
				"&0 ≤ «affineRadius»(x)",
				"∀j:num. j < n ⇒ &0 ≤ m(j)",
				"∀i j:num. i < n ∧ j < n ⇒ |x(i) - x(j)| ≤ R",
			},
			Conclusion: "Σ_{j<n} x(j) ^ 2 ≤ " +
				"&2 * &n * («affineRadius»(x) / «weightedChartMass») ^ 2 + " +
				"&2 * &n * (R + |b| / «weightedChartMass») ^ 2",
		}, func(
			a *Argument,
			n *Expr[Nat],
			m, x *Arrow[Nat, Real],
			b, R *Expr[Real],
			massPositive, radiusNonnegative, weightsNonnegative, spread Fact,
		) {
			rows := a.TermAs[Set[Nat]]("{i:num | i < n}")
			constant := a.TermAs[Real](
				"&2 * («affineRadius»(x) / «weightedChartMass») ^ 2 + &2 * (R + |b| / «weightedChartMass») ^ 2")
			coordinates := a.Have(
				"each coordinate is at most r/W + R + |b|/W in absolute value",
				Statement{
					Binders:    "∀j:num.",
					Hypotheses: []string{"j < n"},
					Conclusion: "|x(j)| ≤ «affineRadius»(x) / «weightedChartMass» + (R + |b| / «weightedChartMass»)",
				},
				Derive(func(c *Argument) {
					j := c.FixAs[Nat]("j")
					jBelow := c.Assume()
					c.Show(
						"the coordinate bound at j",
						By(
							massPositive,
							radiusNonnegative,
							weightsNonnegative,
							spread,
							jBelow,
							At(coordinateRadiusBound, n, m, x, b, R, j)))
				}))
			finiteRows := a.Have(
				"the indices below n are finitely many",
				"finite({i:num | i < n})",
				By(num_segment.FiniteBelowStrict))
			squares := a.Have(
				"so each square is at most 2(r/W)² + 2(R + |b|/W)²",
				Statement{
					Binders:    "∀j:num.",
					Hypotheses: []string{"j ∈ {i:num | i < n}"},
					Conclusion: "x(j) ^ 2 ≤ " +
						"&2 * («affineRadius»(x) / «weightedChartMass») ^ 2 + &2 * (R + |b| / «weightedChartMass») ^ 2",
				},
				Derive(func(c *Argument) {
					c.FixAs[Nat]("j")
					jRow := c.Assume()
					jBelow := c.Have(
						"j is below n",
						"j < n",
						BySets(jRow))
					bounded := c.Have(
						"x(j) is at most the bound in absolute value",
						"|x(j)| ≤ «affineRadius»(x) / «weightedChartMass» + (R + |b| / «weightedChartMass»)",
						By(jBelow, coordinates))
					sides := c.Have(
						"so the bound minus x(j) and the bound plus x(j) are nonnegative",
						"&0 ≤ «affineRadius»(x) / «weightedChartMass» + (R + |b| / «weightedChartMass») - x(j) ∧ "+
							"&0 ≤ «affineRadius»(x) / «weightedChartMass» + (R + |b| / «weightedChartMass») + x(j)",
						ByArith(
							bounded,
							real_sgn_abs.AbsBounds.At(
								c.TermAs[Real]("x(j)"),
								c.TermAs[Real]("«affineRadius»(x) / «weightedChartMass» + (R + |b| / «weightedChartMass»)"))))
					product := c.Have(
						"so is their product",
						"&0 ≤ "+
							"(«affineRadius»(x) / «weightedChartMass» + (R + |b| / «weightedChartMass») - x(j)) * "+
							"(«affineRadius»(x) / «weightedChartMass» + (R + |b| / «weightedChartMass») + x(j))",
						ByArith(sides))
					square := c.Have(
						"so x(j)² is at most the square of the bound",
						"x(j) ^ 2 ≤ («affineRadius»(x) / «weightedChartMass» + (R + |b| / «weightedChartMass»)) ^ 2",
						ByArith(sides, product))
					c.Show(
						"and the square of a sum is at most twice the squares of its parts",
						By(
							square,
							At(
								squareOfSum,
								c.TermAs[Real]("«affineRadius»(x) / «weightedChartMass»"),
								c.TermAs[Real]("R + |b| / «weightedChartMass»")),
							real_construction.LessEqTrans.At(
								c.TermAs[Real]("x(j) ^ 2"),
								c.TermAs[Real]("(«affineRadius»(x) / «weightedChartMass» + (R + |b| / «weightedChartMass»)) ^ 2"),
								c.TermAs[Real](
									"&2 * («affineRadius»(x) / «weightedChartMass») ^ 2 + &2 * (R + |b| / «weightedChartMass») ^ 2"))))
				}))
			summed := a.Have(
				"summing over the indices below n",
				"Σ_{j<n} x(j) ^ 2 ≤ "+
					"Σ_{j<n} (&2 * («affineRadius»(x) / «weightedChartMass») ^ 2 + &2 * (R + |b| / «weightedChartMass») ^ 2)",
				By(
					finiteRows,
					squares,
					real_sum.Monotone.At(
						rows,
						a.TermAs[Fun[Nat, Real]]("λj:num. x(j) ^ 2"),
						a.TermAs[Fun[Nat, Real]](
							"λj:num. "+
								"    &2 * («affineRadius»(x) / «weightedChartMass») ^ 2 + "+
								"    &2 * (R + |b| / «weightedChartMass») ^ 2"))))
			constantSum := a.Have(
				"the sum of the constant bound is n times it",
				"Σ_{j<n} (&2 * («affineRadius»(x) / «weightedChartMass») ^ 2 + &2 * (R + |b| / «weightedChartMass») ^ 2) = "+
					"&n * "+
					"(&2 * («affineRadius»(x) / «weightedChartMass») ^ 2 + &2 * (R + |b| / «weightedChartMass») ^ 2)",
				By(finiteRows, real_sum.Const.At(rows, constant), num_segment.CardBelowStrict.At(n)))
			a.Show(
				"so the sum of the squares is at most 2n(r/W)² + 2n(R + |b|/W)²",
				ByArith(constantSum, summed))
		})

		// A double exponential exp(−d·exp(c r)) times exp(A r)·(1 + r) is dominated by M·exp(−y) for
		// every y below a quadratic L r² + B in r ≥ 0.
		doubleExponentialEnvelope := ctx.Lemma(Statement{
			Binders:    "∀d c A L B:real.",
			Hypotheses: []string{"&0 < d", "&0 < c"},
			Conclusion: "∃M:real. " +
				"    &0 < M ∧ " +
				"    (∀r y:real. " +
				"        &0 ≤ r ∧ y ≤ L * r ^ 2 + B ⇒ " +
				"        exp(-(d * exp(c * r))) * exp(A * r) * (&1 + r) ≤ M * exp(-y))",
		}, func(a *Argument, d, c, A, L, B *Expr[Real], dPositive, cPositive Fact) {
			_, decay := a.ObtainAs[Real](
				"the double exponential decays faster than the Gaussian exp(−L r²)",
				"∃M:real. "+
					"    &0 < M ∧ "+
					"    (∀r:real. &0 ≤ r ⇒ exp(-d * exp(c * r)) * exp(A * r) * (&1 + r) ≤ M * exp(-(L * r ^ 2)))",
				By(dPositive, cPositive, mellin_integral.DoubleExponentialDecayBound.At(d, c, A, L)),
				Named("M"))
			decayParts := a.Conjuncts(
				decay,
				"M is positive",
				"the Gaussian bound")
			positiveM, gaussian := decayParts[0], decayParts[1]
			positive := a.Have(
				"M·exp(B) is positive",
				"&0 < M * exp(B)",
				ByArith(positiveM, real_exp_log.ExpPositive.At(B), real_order_ring.MulPos))
			bound := a.Have(
				"and dominates the double exponential below every y under the quadratic",
				Statement{
					Binders:    "∀r y:real.",
					Hypotheses: []string{"&0 ≤ r", "y ≤ L * r ^ 2 + B"},
					Conclusion: "exp(-(d * exp(c * r))) * exp(A * r) * (&1 + r) ≤ M * exp(B) * exp(-y)",
				},
				Derive(func(b *Argument) {
					b.FixAs[Real]("r")
					b.FixAs[Real]("y")
					conditions := b.Conjuncts(
						b.Assume(),
						"r is nonnegative",
						"y lies below the quadratic")
					rNonnegative, yBelow := conditions[0], conditions[1]
					atR := b.Have(
						"the Gaussian bound at r",
						"exp(-d * exp(c * r)) * exp(A * r) * (&1 + r) ≤ M * exp(-(L * r ^ 2))",
						By(gaussian, rNonnegative))
					rewritten := b.Have(
						"with the exponent written −(d·exp(c r))",
						"exp(-(d * exp(c * r))) * exp(A * r) * (&1 + r) ≤ M * exp(-(L * r ^ 2))",
						ByArith(Normalized, atR))
					exponent := b.Have(
						"−L r² ≤ B − y",
						"-(L * r ^ 2) ≤ B - y",
						ByArith(yBelow))
					gaussianBelow := b.Have(
						"so exp(−L r²) ≤ exp(B)·exp(−y)",
						"exp(-(L * r ^ 2)) ≤ exp(B) * exp(-y)",
						ByArith(
							exponent,
							real_exp_log.ExpLessIff.At(b.TermAs[Real]("B - y"), b.TermAs[Real]("-(L * r ^ 2)")),
							real_exp_log.ExpAdd.At(B, b.TermAs[Real]("-y"))))
					b.Show(
						"so the double exponential is at most M·exp(B)·exp(−y)",
						ByArith(positiveM, gaussianBelow, rewritten, real_order_ring.LessEqMulLeft))
				}))
			a.Take(a.TermAs[Real]("M * exp(B)"))
			a.Show(
				"so M·exp(B) serves",
				By(positive, bound))
		})

		// On the upper half of the unit strip, theta's distance from 1 times any exponential weight
		// exp(A r)·(1 + r) of the chart radius r is dominated by a Gaussian: theta decays doubly
		// exponentially in r, and r bounds the coordinates.
		thetaStripGaussianEnvelope := ctx.Lemma(Statement{
			Binders: "∀K:field_ops(complex). " +
				"∀n:num. " +
				"∀u:(num → complex → complex). " +
				"∀B:set(num → real). " +
				"∀I:set(complex). " +
				"∀A:real.",
			Hypotheses: []string{
				"nf_host(K)",
				"«idealInvertible»(I)",
				"nf_unit_strip(K, n, u, nf_units(K), B)",
			},
			Conclusion: "∃M:real. " +
				"    &0 < M ∧ " +
				"    (∀x:(num → real). " +
				"        x ∈ B ∧ &0 ≤ «stripChartRadius»(x) ⇒ " +
				"        |«freeThetaAmplitude»(x)| * " +
				"        (exp(A * «stripChartRadius»(x)) * (&1 + «stripChartRadius»(x))) ≤ " +
				"        M * exp(-(π * Σ_{j<n} x(j) ^ 2)))",
		}, func(
			a *Argument,
			K *Expr[FieldOps[Complex]],
			n *Expr[Nat],
			u *Arrow2[Nat, Complex, Complex],
			B *Expr[Set[Fun[Nat, Real]]],
			I *Expr[Set[Complex]],
			A *Expr[Real],
			host, invertible, strip Fact,
		) {
			type place = Fun[Complex, Complex]
			arch := a.TermAs[Set[place]]("nf_arch(K)")
			rows := a.TermAs[Set[Nat]]("{j:num | j < n}")
			units := a.TermAs[Set[Complex]]("nf_units(K)")
			chartAndBorel := a.Have(
				"u is an archimedean chart and the strip B is Borel",
				"nf_arch_chart(K, n, u) ∧ B ∈ borel_sets(euclidean_topology(n))",
				By(strip, unit_theorem.NfUnitStripDef.At(K, n, u, units, B)))
			R, bounded := a.ObtainAs[Real](
				"the strip is bounded across: its coordinates lie within some R of each other",
				"∃R:real. ∀x:(num → real). ∀i j:num. x ∈ B ∧ i < n ∧ j < n ⇒ |x(i) - x(j)| ≤ R",
				By(strip, unit_theorem.NfUnitStripDef.At(K, n, u, units, B)),
				Named("R"))
			chartParts := a.Have(
				"the chart enumerates the places",
				"n = card(nf_arch(K)) ∧ image(u, {j:num | j < n}) = nf_arch(K)",
				By(chartAndBorel, unit_theorem.NfArchChartDef.At(K, n, u)))
			places := a.Have(
				"the places are finitely many and there is one",
				"finite(nf_arch(K)) ∧ nf_arch(K) ≠ ∅",
				By(host, number_field_lattice.ArchPlacesFiniteNonempty))
			weightsPositive := a.Have(
				"each multiplicity is positive",
				"∀v:(complex → complex). v ∈ nf_arch(K) ⇒ &0 < &nf_mult(v)",
				ByArith(number_field_lattice.NfMultBounds))
			totalPositive := a.Have(
				"so the total weight W of the places is positive",
				"&0 < «totalPlaceWeight»",
				By(
					places,
					weightsPositive,
					real_sum.PositiveAll.At(arch, a.TermAs[Fun[place, Real]]("λv:(complex → complex). &nf_mult(v)"))))
			oneToOne := a.Have(
				"the chart is one-to-one",
				"injective_on({j:num | j < n}, u)",
				By(
					chartAndBorel,
					unit_theorem.ArchChartWeightedSum.At(K, n, u, a.TermAs[Fun[Nat, Real]]("λi:num. &1"))))
			totalIndexed := a.Have(
				"reindexed by the chart, W is the sum of the chart weights",
				"«totalPlaceWeight» = Σ_{j<n} &nf_mult(u(j))",
				By(
					chartParts,
					oneToOne,
					real_sum.Image.At(rows, u, a.TermAs[Fun[place, Real]]("λv:(complex → complex). &nf_mult(v)")),
					functions.ComposeApply))
			C, d, decay := a.Obtain2As[Real, Real](
				"theta decays doubly exponentially in the normalized "+
					"radius, uniformly over widths within R of each other",
				"∃C d:real. "+
					"    &0 < d ∧ "+
					"    (∀z:((complex → complex) → real). "+
					"        (∀v w:(complex → complex). v ∈ nf_arch(K) ∧ w ∈ nf_arch(K) ⇒ |z(v) - z(w)| ≤ R) ∧ "+
					"        &0 ≤ «normalizedLogRadius»(z) ⇒ "+
					"        |«thetaAtLogs»(z) - complex_of_real(&1)| ≤ "+
					"        C * exp(-(d * exp(&2 / «totalPlaceWeight» * «normalizedLogRadius»(z)))))",
				By(host, invertible, At(uniformRadialThetaDecay, K, I, R)),
				Named("C", "d"))
			decayParts := a.Conjuncts(
				decay,
				"d is positive",
				"the decay estimate")
			dPositive, estimate := decayParts[0], decayParts[1]
			rate := a.Have(
				"the rate 2/W is positive",
				"&0 < &2 / «totalPlaceWeight»",
				ByArith(totalPositive))
			constant := a.Have(
				"|C| + 1 is a positive bound for C",
				"&0 < |C| + &1 ∧ C ≤ |C| + &1",
				ByArith(real_sgn_abs.AbsNonneg.At(C), real_sgn_abs.AbsDominates.At(C)))
			_, envelope := a.ObtainAs[Real](
				"the double exponential in the radius, times exp(A "+
					"r)·(1 + r), is dominated by exp(−y) below a quadratic",
				"∃M:real. "+
					"    &0 < M ∧ "+
					"    (∀r y:real. "+
					"        &0 ≤ r ∧ "+
					"        y ≤ "+
					"        π * (&2 * &n) / «totalPlaceWeight» ^ 2 * r ^ 2 + "+
					"        π * (&2 * &n) * (R + |log(nf_volume(K, I))| / «totalPlaceWeight») ^ 2 ⇒ "+
					"        exp(-(d * exp(&2 / «totalPlaceWeight» * r))) * exp(A * r) * (&1 + r) ≤ M * exp(-y))",
				By(
					dPositive,
					rate,
					At(
						doubleExponentialEnvelope,
						d,
						a.TermAs[Real]("&2 / «totalPlaceWeight»"),
						A,
						a.TermAs[Real]("π * (&2 * &n) / «totalPlaceWeight» ^ 2"),
						a.TermAs[Real]("π * (&2 * &n) * (R + |log(nf_volume(K, I))| / «totalPlaceWeight») ^ 2"))),
				Named("M"))
			envelopeParts := a.Conjuncts(
				envelope,
				"M is positive",
				"the envelope")
			positiveM, gaussianEnvelope := envelopeParts[0], envelopeParts[1]
			positive := a.Have(
				"(|C| + 1)·M is positive",
				"&0 < (|C| + &1) * M",
				ByArith(constant, positiveM, real_order_ring.MulPos))
			dominated := a.Have(
				"(|C| + 1)·M times the Gaussian dominates the weighted amplitude on the upper half of the strip",
				Statement{
					Binders:    "∀x:(num → real).",
					Hypotheses: []string{"x ∈ B", "&0 ≤ «stripChartRadius»(x)"},
					Conclusion: "|«freeThetaAmplitude»(x)| * " +
						"(exp(A * «stripChartRadius»(x)) * (&1 + «stripChartRadius»(x))) ≤ " +
						"(|C| + &1) * M * exp(-(π * Σ_{j<n} x(j) ^ 2))",
				},
				Derive(func(b *Argument) {
					x := b.FixAs[Fun[Nat, Real]]("x")
					upper := b.Assume()
					placeSum := b.Have(
						"read at the places, the weighted chart coordinates are the indexed weighted sum",
						"Σ_{v∈nf_arch(K)} &nf_mult(v) * x(inverse_on({j:num | j < n}, u, v)) = "+
							"Σ_{j<n} &nf_mult(u(j)) * x(j)",
						By(chartAndBorel, unit_theorem.ArchChartWeightedSum.At(K, n, u, x)))
					indicesBelow := b.Have(
						"every place has its chart index below n",
						"∀v:(complex → complex). v ∈ nf_arch(K) ⇒ inverse_on({j:num | j < n}, u, v) < n",
						Derive(func(c *Argument) {
							v := c.FixAs[place]("v")
							isPlace := c.Assume()
							inImage := c.Have(
								"v is a value of the chart",
								"v ∈ image(u, {j:num | j < n})",
								By(isPlace, chartParts))
							index := c.Have(
								"so its chart index is one of the indices below n",
								"inverse_on({j:num | j < n}, u, v) ∈ {j:num | j < n}",
								By(inImage, functions.InverseOnIn.At(rows, u, v)))
							c.Show(
								"that is, below n",
								BySets(index))
						}))
					spread := b.Have(
						"the coordinates of x lie within R of each other",
						"∀i j:num. i < n ∧ j < n ⇒ |x(i) - x(j)| ≤ R",
						By(bounded, upper))
					placeSpread := b.Have(
						"so do the logarithmic widths of x at the places",
						Statement{
							Binders:    "∀v w:(complex → complex).",
							Hypotheses: []string{"v ∈ nf_arch(K)", "w ∈ nf_arch(K)"},
							Conclusion: "|x(inverse_on({j:num | j < n}, u, v)) - x(inverse_on({j:num | j < n}, u, w))| ≤ R",
						},
						Derive(func(c *Argument) {
							v := c.FixAs[place]("v")
							w := c.FixAs[place]("w")
							bothPlaces := c.Assume()
							c.Show(
								"their chart indices lie below n",
								By(
									indicesBelow.At(v),
									indicesBelow.At(w),
									bothPlaces,
									spread.At(
										c.TermAs[Nat]("inverse_on({j:num | j < n}, u, v)"),
										c.TermAs[Nat]("inverse_on({j:num | j < n}, u, w)"))))
						}))
					radiusNonnegative := b.Have(
						"their normalized radius is the chart radius, so nonnegative",
						"&0 ≤ log(nf_volume(K, I)) + Σ_{v∈nf_arch(K)} &nf_mult(v) * x(inverse_on({j:num | j < n}, u, v))",
						By(upper, placeSum))
					atWidths := b.Have(
						"so theta at those widths is within C·exp(−d·exp(2r/W)) of 1",
						"|«thetaAtLogs»(λv:(complex → complex). x(inverse_on({j:num | j < n}, u, v))) - "+
							"    complex_of_real(&1)| ≤ "+
							"C * "+
							"exp(-(d * "+
							"        exp(&2 / "+
							"            «totalPlaceWeight» * "+
							"            «normalizedLogRadius»( "+
							"                λv:(complex → complex). x(inverse_on({j:num | j < n}, u, v))))))",
						By(
							estimate.At(
								b.TermAs[Fun[place, Real]]("λv:(complex → complex). x(inverse_on({j:num | j < n}, u, v))")),
							placeSpread,
							radiusNonnegative))
					decayAtX := b.Have(
						"which reads at the chart radius",
						"|«freeThetaAmplitude»(x)| ≤ C * exp(-(d * exp(&2 / «totalPlaceWeight» * «stripChartRadius»(x))))",
						By(placeSum, atWidths))
					weightsNonnegative := b.Have(
						"the chart weights are nonnegative",
						"∀j:num. j < n ⇒ &0 ≤ &nf_mult(u(j))",
						ByArith(number_field_lattice.NfMultBounds))
					squares := b.Have(
						"the radius and the spread bound the sum of the squares of the coordinates",
						"Σ_{j<n} x(j) ^ 2 ≤ "+
							"&2 * &n * («stripChartRadius»(x) / «totalPlaceWeight») ^ 2 + "+
							"&2 * &n * (R + |log(nf_volume(K, I))| / «totalPlaceWeight») ^ 2",
						By(
							Normalized,
							spread,
							weightsNonnegative,
							totalIndexed,
							totalPositive,
							upper,
							At(
								paddedGaussianRadius,
								n,
								b.TermAs[Fun[Nat, Real]]("λj:num. &nf_mult(u(j))"),
								x,
								b.TermAs[Real]("log(nf_volume(K, I))"),
								R)))
					scaled := b.Have(
						"times π",
						"π * (Σ_{j<n} x(j) ^ 2) ≤ "+
							"π * "+
							"(&2 * &n * («stripChartRadius»(x) / «totalPlaceWeight») ^ 2 + "+
							"    &2 * &n * (R + |log(nf_volume(K, I))| / «totalPlaceWeight») ^ 2)",
						ByArith(squares, real_order_ring.LessEqMulLeft, real_trigonometry.PiBounds))
					expanded := b.Have(
						"which is the quadratic in the radius",
						"π * "+
							"(&2 * &n * («stripChartRadius»(x) / «totalPlaceWeight») ^ 2 + "+
							"    &2 * &n * (R + |log(nf_volume(K, I))| / «totalPlaceWeight») ^ 2) = "+
							"π * (&2 * &n) / «totalPlaceWeight» ^ 2 * «stripChartRadius»(x) ^ 2 + "+
							"π * (&2 * &n) * (R + |log(nf_volume(K, I))| / «totalPlaceWeight») ^ 2",
						ByArith(totalPositive))
					quadratic := b.Have(
						"so π Σ x(j)² lies below the quadratic",
						"π * (Σ_{j<n} x(j) ^ 2) ≤ "+
							"π * (&2 * &n) / «totalPlaceWeight» ^ 2 * «stripChartRadius»(x) ^ 2 + "+
							"π * (&2 * &n) * (R + |log(nf_volume(K, I))| / «totalPlaceWeight») ^ 2",
						ByArith(expanded, scaled))
					envelopeAtX := b.Have(
						"so the weighted double exponential at the radius is at most M times the Gaussian",
						"exp(-(d * exp(&2 / «totalPlaceWeight» * «stripChartRadius»(x)))) * "+
							"exp(A * «stripChartRadius»(x)) * "+
							"(&1 + «stripChartRadius»(x)) ≤ "+
							"M * exp(-(π * Σ_{j<n} x(j) ^ 2))",
						By(quadratic, gaussianEnvelope, upper))
					doublePositive := b.Have(
						"the double exponential is positive",
						"&0 < exp(-(d * exp(&2 / «totalPlaceWeight» * «stripChartRadius»(x))))",
						By(real_exp_log.ExpPositive))
					weightPositive := b.Have(
						"and so is the weight exp(A r)·(1 + r), r being nonnegative",
						"&0 < exp(A * «stripChartRadius»(x)) * (&1 + «stripChartRadius»(x))",
						ByArith(
							upper,
							real_exp_log.ExpPositive.At(b.TermAs[Real]("A * «stripChartRadius»(x)")),
							real_order_ring.MulPos))
					widened := b.Have(
						"so theta at x is within (|C| + 1)·exp(−d·exp(2r/W)) of 1",
						"|«freeThetaAmplitude»(x)| ≤ "+
							"(|C| + &1) * exp(-(d * exp(&2 / «totalPlaceWeight» * «stripChartRadius»(x))))",
						ByArith(decayAtX, doublePositive, constant))
					weighted := b.Have(
						"and so after the weight",
						"|«freeThetaAmplitude»(x)| * (exp(A * «stripChartRadius»(x)) * (&1 + «stripChartRadius»(x))) ≤ "+
							"(|C| + &1) * "+
							"(exp(-(d * exp(&2 / «totalPlaceWeight» * «stripChartRadius»(x)))) * "+
							"    exp(A * «stripChartRadius»(x)) * "+
							"    (&1 + «stripChartRadius»(x)))",
						ByArith(Normalized, decayAtX, widened, weightPositive))
					b.Show(
						"which (|C| + 1)·M times the Gaussian dominates",
						ByArith(Normalized, decayAtX, widened, weighted, envelopeAtX, constant))
				}))
			a.Take(a.TermAs[Real]("(|C| + &1) * M"))
			a.Show(
				"so (|C| + 1)·M serves",
				By(positive, dominated))
		})

		// The chart radius exponentiates to the ideal's normalized scale at the widths read through
		// the chart: exp(log N(I) + Σ m_j x_j) = N(I)·exp(Σ_w m_w x(u⁻¹(w))).
		chartRadiusExponential := ctx.Lemma(Statement{
			Binders: "∀K:field_ops(complex). " +
				"∀n:num. " +
				"∀u:(num → complex → complex). " +
				"∀I:set(complex). " +
				"∀x:(num → real).",
			Hypotheses: []string{"nf_host(K)", "«idealInvertible»(I)", "nf_arch_chart(K, n, u)"},
			Conclusion: "exp(«stripChartRadius»(x)) = " +
				"«logscale»(I, λw:(complex → complex). «stripArchLogs»(x, w))",
		}, func(
			a *Argument,
			K *Expr[FieldOps[Complex]],
			n *Expr[Nat],
			u *Arrow2[Nat, Complex, Complex],
			I *Expr[Set[Complex]],
			x *Arrow[Nat, Real],
			host, invertible, chart Fact,
		) {
			placeSum := a.Have(
				"read at the places, the weighted chart coordinates are the indexed weighted sum",
				"Σ_{v∈nf_arch(K)} &nf_mult(v) * «stripArchLogs»(x, v) = Σ_{j<n} &nf_mult(u(j)) * x(j)",
				By(chart, unit_theorem.ArchChartWeightedSum.At(K, n, u, x)))
			volumePositive := a.Have(
				"the covolume of I is positive",
				"&0 < nf_volume(K, I)",
				By(host, invertible, number_field_lattice.VolumeReciprocal))
			a.Show(
				"so the exponential of the radius is the covolume times the exponential of the place sum",
				By(
					placeSum,
					volumePositive,
					real_exp_log.ExpLog.At(a.TermAs[Real]("nf_volume(K, I)")),
					real_exp_log.ExpAdd.At(
						a.TermAs[Real]("log(nf_volume(K, I))"),
						a.TermAs[Real]("Σ_{j<n} &nf_mult(u(j)) * x(j)"))))
		})

		// The theta integrand at s is the cut theta amplitude times the exponential of s times the
		// chart radius r = log N(I) + Σ m_j x_j: the covolume's power N(I)^s is e^(s·log N(I)).
		thetaRadialExponential := ctx.Lemma(Statement{
			Binders: "∀K:field_ops(complex). " +
				"∀n:num. " +
				"∀u:(num → complex → complex). " +
				"∀B:set(num → real). " +
				"∀s:complex. " +
				"∀I:set(complex). " +
				"∀x:(num → real).",
			Hypotheses: []string{"nf_host(K)", "«idealInvertible»(I)"},
			Conclusion: "nf_theta_integrand(K, n, u, B, s, I, x) = " +
				"COND(x ∈ B, «normalizedThetaAtPoint»(I, s, x), complex_of_real(&0))",
		}, func(
			a *Argument,
			K *Expr[FieldOps[Complex]],
			n *Expr[Nat],
			u *Arrow2[Nat, Complex, Complex],
			B *Expr[Set[Fun[Nat, Real]]],
			s *Expr[Complex],
			I *Expr[Set[Complex]],
			x *Arrow[Nat, Real],
			host, invertible Fact,
		) {
			volume := a.TermAs[Real]("nf_volume(K, I)")
			volumePositive := a.Have(
				"the covolume of I is positive",
				"&0 < nf_volume(K, I)",
				By(host, invertible, number_field_lattice.VolumeReciprocal))
			a.Show(
				"so its power s is e^(s·log N(I)), which with the radial exponential e^(s·Σ m_j x_j) makes e^(r·s)",
				ByArith(
					volumePositive,
					complex_cpow.CpowPositiveReal.At(volume, s),
					complex_power_series.ExpAdd.At(
						a.TermAs[Complex]("s * complex_of_real(Σ_{j<n} &nf_mult(u(j)) * x(j))"),
						a.TermAs[Complex]("s * complex_of_real(log(nf_volume(K, I)))")),
					complex_field.OfRealAdd.At(
						a.TermAs[Real]("log(nf_volume(K, I))"),
						a.TermAs[Real]("Σ_{j<n} &nf_mult(u(j)) * x(j)")),
					NfThetaIntegrandDef.At(K, n, u, B, s, I, x)))
		})

		// The half-weighted theta tail, the theta amplitude cut to the unit strip B, weighted by 1
		// above chart radius zero and ½ on it, times exp(r·s), r the chart radius, is integrable at
		// every s with an entire integral once the amplitude is measurable. Above radius zero it is
		// the upper amplitude, the amplitude cut to the Borel upper half of the strip, times exp(r·s),
		// entire because Gaussian majorants of the amplitude dominate every exponential weight; the
		// points of radius zero, the preimage of {0} under the measurable radius, form a Borel set.
		entireThetaTail := ctx.Lemma(Statement{
			Binders: "∀K:field_ops(complex). " +
				"∀n:num. " +
				"∀u:(num → complex → complex). " +
				"∀B:set(num → real). " +
				"∀I:set(complex).",
			Hypotheses: []string{
				"nf_host(K)",
				"«idealInvertible»(I)",
				"nf_unit_strip(K, n, u, nf_units(K), B)",
				"complex_measurable(«stripSpace», borel_sets(euclidean_topology(n)), «freeThetaAmplitude»)",
			},
			Conclusion: "(∀s:complex. «stripIntegrable»(«halfThetaTailOn»(K, n, u, B, s, I))) ∧ " +
				"holomorphic_on(𝕌, λs:complex. «stripIntegral»(«halfThetaTailOn»(K, n, u, B, s, I)))",
			Abbrev: Abbrev{
				{Name: "thetaStripAmplitude", Text: "λx:(num → real). " +
					"    COND(x ∈ B, " +
					"        nf_theta(K, I, λv:(complex → complex). exp((«stripArchLogs»(x))(v))) - " +
					"        complex_of_real(&1), " +
					"        complex_of_real(&0))"},
				{Name: "thetaUpperKernel", Text: "λs:complex. λx:(num → real). " +
					"    COND(&0 ≤ «stripChartRadius»(x), " +
					"        «thetaStripAmplitude»(x) * exp(complex_of_real(«stripChartRadius»(x)) * s), " +
					"        complex_of_real(&0))"},
				{Name: "halfWeightedThetaTail", Text: "λs:complex. λx:(num → real). " +
					"    «upperRadialWeight»(«stripChartRadius»(x)) * " +
					"    («thetaStripAmplitude»(x) * exp(complex_of_real(«stripChartRadius»(x)) * s))"},
				{Name: "upperThetaAmplitude", Text: "λx:(num → real). " +
					"    COND(x ∈ B ∧ &0 ≤ «stripChartRadius»(x), «freeThetaAmplitude»(x), complex_of_real(&0))"},
			},
		}, func(
			a *Argument,
			K *Expr[FieldOps[Complex]],
			n *Expr[Nat],
			u *Arrow2[Nat, Complex, Complex],
			B *Expr[Set[Fun[Nat, Real]]],
			I *Expr[Set[Complex]],
			host, invertible, strip, amplitudeMeasurable Fact,
		) {
			type point = Fun[Nat, Real]
			space := a.TermAs[Set[point]]("«stripSpace»")
			borel := a.TermAs[Set[Set[point]]]("borel_sets(euclidean_topology(n))")
			lebesgue := a.TermAs[Fun[Set[point], ExtendedNonnegReal]]("product_lebesgue(n)")
			radius := a.TermAs[Fun[point, Real]]("«stripChartRadius»")
			freeAmplitude := a.TermAs[Fun[point, Complex]]("«freeThetaAmplitude»")
			amplitude := a.TermAs[Fun[point, Complex]]("«thetaStripAmplitude»")
			zero := a.TermAs[Real]("&0")
			upperStrip := a.TermAs[Set[point]]("{x:num → real | x ∈ B ∧ &0 ≤ «stripChartRadius»(x)}")
			measure := a.Have(
				"Lebesgue measure on ℝⁿ",
				"measure_on(«stripSpace», borel_sets(euclidean_topology(n)), product_lebesgue(n))",
				By(product_coordinates.ProductLebesgueMeasureOn.At(n)))
			sigma := a.Have(
				"its Borel sets form a σ-algebra",
				"sigma_algebra_on(«stripSpace», borel_sets(euclidean_topology(n)))",
				By(measure, measure_space.MeasureSigmaAlgebra.At(space, borel, lebesgue)))
			chartAndBorel := a.Have(
				"u is an archimedean chart and the strip B is Borel",
				"nf_arch_chart(K, n, u) ∧ B ∈ borel_sets(euclidean_topology(n))",
				By(strip, unit_theorem.NfUnitStripDef.At(K, n, u, a.TermAs[Set[Complex]]("nf_units(K)"), B)))
			stripInSpace := a.Have(
				"the strip lies in ℝⁿ",
				"B ⊆ «stripSpace»",
				BySets(sigma, chartAndBorel, sigma_algebra.SigmaAlgebraOnDef.At(space, borel)))
			radial := a.Have(
				"the chart radius is measurable and the region where it is nonnegative is Borel",
				"real_measurable(«stripSpace», borel_sets(euclidean_topology(n)), «stripChartRadius») ∧ "+
					"{x:num → real | x ∈ «stripSpace» ∧ &0 ≤ «stripChartRadius»(x)} ∈ "+
					"borel_sets(euclidean_topology(n))",
				By(
					At(
						euclidean_integral.AffineFormMeasurable,
						n,
						a.TermAs[Fun[Nat, Real]]("λj:num. &nf_mult(u(j))"),
						a.TermAs[Real]("log(nf_volume(K, I))"))))
			upperHalf := a.Have(
				"the upper half of the strip is the strip cut by the region of nonnegative radius",
				"{x:num → real | x ∈ B ∧ &0 ≤ «stripChartRadius»(x)} = "+
					"B ∩ {x:num → real | x ∈ «stripSpace» ∧ &0 ≤ «stripChartRadius»(x)}",
				BySets(stripInSpace))
			upperHalfBorel := a.Have(
				"so it is Borel",
				"{x:num → real | x ∈ B ∧ &0 ≤ «stripChartRadius»(x)} ∈ borel_sets(euclidean_topology(n))",
				upperHalf.Rw(),
				By(sigma, chartAndBorel, radial, sigma_algebra.SigmaFiniteOperations.At(space, borel)))
			upperMeasurable := a.Have(
				"and the upper amplitude, the amplitude cut to it, is measurable",
				"complex_measurable(«stripSpace», "+
					"    borel_sets(euclidean_topology(n)), "+
					"    λx:(num → real). «upperThetaAmplitude»(x))",
				By(
					sigma,
					upperHalfBorel,
					amplitudeMeasurable,
					euclidean_integral.ComplexMeasurableOnEvent.At(space, borel, upperStrip, freeAmplitude)))
			supported := a.Have(
				"where the upper amplitude is not zero, the radius is nonnegative",
				"∀x:(num → real). x ∈ «stripSpace» ∧ «upperThetaAmplitude»(x) ≠ &0 ⇒ &0 ≤ «stripChartRadius»(x)",
				Derive(func(b *Argument) {
					b.FixAs[point]("x")
					b.Show(
						"the cut is zero where the radius is negative",
						By(b.Assume()))
				}))
			gaussian := a.Have(
				"the Gaussian is integrable on ℝⁿ",
				"real_integrable(«stripSpace», "+
					"    borel_sets(euclidean_topology(n)), "+
					"    product_lebesgue(n), "+
					"    λx:(num → real). exp(-(π * Σ_{j<n} x(j) ^ 2)))",
				ByArith(Normalized, euclidean_integral.GaussianIntegrableEuclidean.At(n)))
			majorants := a.Have(
				"every exponential weight of the upper amplitude has a Gaussian majorant",
				"∀A:real. ∃g:((num → real) → real). "+
					"    real_integrable(«stripSpace», borel_sets(euclidean_topology(n)), product_lebesgue(n), g) ∧ "+
					"    (∀x:(num → real). "+
					"        x ∈ «stripSpace» ⇒ "+
					"        |«upperThetaAmplitude»(x)| * "+
					"        exp(A * «stripChartRadius»(x)) * "+
					"        (&1 + |«stripChartRadius»(x)|) ≤ "+
					"        g(x))",
				Derive(func(b *Argument) {
					A := b.FixAs[Real]("A")
					_, envelope := b.ObtainAs[Real](
						"on the upper half of the strip the weighted amplitude has a Gaussian envelope",
						"∃M:real. "+
							"    &0 < M ∧ "+
							"    (∀x:(num → real). "+
							"        x ∈ B ∧ &0 ≤ «stripChartRadius»(x) ⇒ "+
							"        |«freeThetaAmplitude»(x)| * "+
							"        (exp(A * «stripChartRadius»(x)) * (&1 + «stripChartRadius»(x))) ≤ "+
							"        M * exp(-(π * Σ_{j<n} x(j) ^ 2)))",
						By(host, invertible, strip, At(thetaStripGaussianEnvelope, K, n, u, B, I, A)),
						Named("M"))
					b.Take(b.TermAs[Fun[point, Real]]("λx:(num → real). M * exp(-(π * Σ_{j<n} x(j) ^ 2))"))
					integrable := b.Have(
						"M times the Gaussian is integrable",
						"real_integrable(«stripSpace», "+
							"    borel_sets(euclidean_topology(n)), "+
							"    product_lebesgue(n), "+
							"    λx:(num → real). M * exp(-(π * Σ_{j<n} x(j) ^ 2)))",
						By(
							measure,
							gaussian,
							measure_integral.IntegrableScale.At(
								space,
								borel,
								lebesgue,
								b.TermAs[Fun[point, Real]]("λx:(num → real). exp(-(π * Σ_{j<n} x(j) ^ 2))"),
								b.TermAs[Real]("M"))))
					bounds := b.Have(
						"and dominates the weighted upper amplitude",
						Statement{
							Binders:    "∀x:(num → real).",
							Hypotheses: []string{"x ∈ «stripSpace»"},
							Conclusion: "|«upperThetaAmplitude»(x)| * " +
								"exp(A * «stripChartRadius»(x)) * " +
								"(&1 + |«stripChartRadius»(x)|) ≤ " +
								"M * exp(-(π * Σ_{j<n} x(j) ^ 2))",
						},
						Derive(func(c *Argument) {
							c.FixAs[point]("x")
							c.Assume()
							c.Cases(c.Term("x ∈ B ∧ &0 ≤ «stripChartRadius»(x)"))
							c.When(
								"on the upper half of the strip the envelope applies",
								func(e *Argument, upper Fact) {
									uncut := e.Have(
										"there the upper amplitude is the amplitude",
										"«upperThetaAmplitude»(x) = «freeThetaAmplitude»(x)",
										By(upper))
									absoluteRadius := e.Have(
										"and the radius is its own absolute value",
										"|«stripChartRadius»(x)| = «stripChartRadius»(x)",
										By(upper, real_sgn_abs.AbsFixedIffNonneg.At(e.TermAs[Real]("«stripChartRadius»(x)"))))
									enveloped := e.Have(
										"the envelope at x",
										"|«freeThetaAmplitude»(x)| * (exp(A * «stripChartRadius»(x)) * (&1 + «stripChartRadius»(x))) ≤ "+
											"M * exp(-(π * Σ_{j<n} x(j) ^ 2))",
										By(upper, envelope))
									e.Show(
										"so the weighted upper amplitude is at most M times the Gaussian",
										ByArith(Normalized, uncut, absoluteRadius, enveloped))
								})
							c.Otherwise(
								"elsewhere the upper amplitude is zero",
								func(e *Argument, outside Fact) {
									vanishing := e.Have(
										"the cut is zero there",
										"«upperThetaAmplitude»(x) = &0",
										By(outside))
									nonnegative := e.Have(
										"and M times the Gaussian is nonnegative",
										"&0 ≤ M * exp(-(π * Σ_{j<n} x(j) ^ 2))",
										ByArith(envelope, real_exp_log.ExpPositive.At(e.TermAs[Real]("-(π * Σ_{j<n} x(j) ^ 2)"))))
									e.Show(
										"so the bound holds",
										ByArith(
											Normalized,
											vanishing,
											nonnegative,
											complex_abs.AbsOfReal.At(e.TermAs[Real]("&0")),
											real_sgn_abs.AbsOfZero))
								})
						}))
					b.Show(
						"so M times the Gaussian serves",
						By(integrable, bounds))
				}))
			entire := a.Have(
				"the Mellin integral of the upper amplitude in the radius is entire and defined everywhere",
				"holomorphic_on(𝕌, "+
					"    λs:complex. "+
					"        «stripIntegral»( "+
					"            λx:(num → real). «upperThetaAmplitude»(x) * exp(&«stripChartRadius»(x) * s))) ∧ "+
					"(∀s:complex. "+
					"    «stripIntegrable»( "+
					"        λx:(num → real). «upperThetaAmplitude»(x) * exp(&«stripChartRadius»(x) * s)))",
				By(
					supported,
					majorants,
					radial,
					upperMeasurable,
					measure,
					At(
						ctx.AtTypeVars(mellin_integral.EntireExponentialMellinIntegral, TypeBinder.BindA[point]()),
						space,
						borel,
						lebesgue,
						a.TermAs[Fun[point, Complex]]("λx:(num → real). «upperThetaAmplitude»(x)"),
						radius)))
			kernelForm := a.Have(
				"and the upper amplitude times exp(r·s) is the upper kernel at s",
				"∀s:complex. "+
					"    (λx:(num → real). «upperThetaAmplitude»(x) * exp(&«stripChartRadius»(x) * s)) = "+
					"    λx:(num → real). «thetaUpperKernel»(s, x)",
				Derive(func(b *Argument) {
					b.FixAs[Complex]("s")
					b.Show(
						"pointwise, the factor exp(r·s) moves inside the radial cut",
						Funext(),
						Derive(func(c *Argument) {
							c.FixAs[point]("x")
							c.Cases(c.Term("&0 ≤ «stripChartRadius»(x)"))
							c.When(
								"with nonnegative radius both sides are the strip amplitude times exp(r·s)",
								func(d *Argument, upper Fact) {
									d.Show(
										"the radial cut keeps the term",
										By(upper))
								})
							c.Otherwise(
								"with negative radius both sides are zero",
								func(d *Argument, lower Fact) {
									d.Show(
										"the radial cut removes the term",
										ByArith(Normalized, lower))
								})
						}))
				}))
			upperKernel := a.Have(
				"so the upper kernel is integrable at every s with an entire integral",
				"(∀s:complex. «stripIntegrable»(λx:(num → real). «thetaUpperKernel»(s, x))) ∧ "+
					"holomorphic_on(𝕌, λs:complex. «stripIntegral»(λx:(num → real). «thetaUpperKernel»(s, x)))",
				By(kernelForm, entire))
			zeroSlice := a.Have(
				"the points of radius zero form a Borel set",
				"{x:num → real | x ∈ «stripSpace» ∧ «stripChartRadius»(x) = &0} ∈ "+
					"borel_sets(euclidean_topology(n))",
				Derive(func(b *Argument) {
					preimage := b.Have(
						"the preimage of the Borel set {0} under the measurable radius is a Borel set",
						"preimage_on(«stripSpace», «stripChartRadius», ⟦&0, &0⟧) ∈ borel_sets(euclidean_topology(n))",
						By(
							radial,
							borel_function.ClosedIntervalBorel.At(zero, zero),
							At(measurable_function.RealMeasurableDef.Inst[point](), space, borel, radius),
							At(
								measurable_space.MeasurableMapDef.Inst(TypeBinder.BindA[point](), TypeBinder.BindB[Real]()),
								space,
								borel,
								b.TermAs[Set[Real]]("𝕌"),
								b.TermAs[Set[Set[Real]]]("borel_sets(real_topology)"),
								radius)))
					pointwise := b.Have(
						"a point has radius zero exactly when its radius lies in {0}",
						"∀x:(num → real). "+
							"    x ∈ {x:num → real | x ∈ «stripSpace» ∧ «stripChartRadius»(x) = &0} ⇔ "+
							"    x ∈ preimage_on(«stripSpace», «stripChartRadius», ⟦&0, &0⟧)",
						Derive(func(c *Argument) {
							c.FixAs[point]("x")
							singleton := c.Have(
								"the radius at x lies in ⟦0, 0⟧ exactly when it is 0",
								"«stripChartRadius»(x) ∈ ⟦&0, &0⟧ ⇔ «stripChartRadius»(x) = &0",
								ByArith(
									Normalized,
									real_topology.ClosedIntervalMembership.At(c.TermAs[Real]("«stripChartRadius»(x)"), zero, zero)))
							c.Show(
								"reading the two memberships",
								BySets(Normalized, Broadcast, singleton))
						}))
					b.Show(
						"so the slice is that preimage",
						By(preimage, pointwise, set_basic.Extension))
				}))
			halfWeighted := a.Have(
				"weighting the upper kernel by ½ on the Borel slice of radius zero keeps both",
				"(∀s:complex. «stripIntegrable»(λx:(num → real). «halfWeightedThetaTail»(s, x))) ∧ "+
					"holomorphic_on(𝕌, λs:complex. «stripIntegral»(λx:(num → real). «halfWeightedThetaTail»(s, x)))",
				By(
					measure,
					zeroSlice,
					upperKernel,
					mellin_integral.HalfWeightedTailEntire.At(space, borel, lebesgue, amplitude, radius)))
			weighted := a.Have(
				"and the weighted tail is the weighted theta term cut to B",
				"∀s:complex. "+
					"    (λx:(num → real). «halfWeightedThetaTail»(s, x)) = «halfThetaTailOn»(K, n, u, B, s, I)",
				Derive(func(b *Argument) {
					b.FixAs[Complex]("s")
					b.Show(
						"pointwise, by cases on x ∈ B",
						Funext(),
						Derive(func(c *Argument) {
							c.FixAs[point]("x")
							c.Cases(c.Term("x ∈ B"))
							c.When(
								"in B the weight multiplies the kept term",
								func(d *Argument, inB Fact) {
									d.Show(
										"both cuts keep it",
										ByArith(Normalized, inB))
								})
							c.Otherwise(
								"outside B both sides vanish",
								func(d *Argument, outside Fact) {
									d.Show(
										"both cuts remove it",
										ByArith(Normalized, outside))
								})
						}))
				}))
			a.Show(
				"so the half-weighted theta tail cut to B is integrable at every s with an entire integral",
				By(weighted, halfWeighted))
		})

		// Integrating the two zero modes over the unit strip gives 1/z − 1/w times the pole
		// coefficient, the transverse volume of the strip over the total weight: in radial and
		// transverse coordinates the cut integrand is the zero modes at the radius times the
		// indicator of the transverse section.
		unitStripPoleTerm := ctx.Lemma(Statement{
			Binders: "∀K:field_ops(complex). " +
				"∀k:num. " +
				"∀u:(num → complex → complex). " +
				"∀B:set(num → real). " +
				"∀m:(num → real). " +
				"∀b:real. " +
				"∀z w:complex.",
			Hypotheses: []string{
				"nf_host(K)",
				"nf_unit_strip(K, suc(k), u, nf_units(K), B)",
				"&0 < sum({j:num | j < suc(k)}, m)",
				"&0 < re(z)",
				"&0 < re(w)",
			},
			Conclusion: "«successorIntegrable»(«stripZeroMode») ∧ " +
				"&0 < «transverseMeasure»(k, B) / sum({j:num | j < suc(k)}, m) ∧ " +
				"«successorIntegral»(«stripZeroMode») = " +
				"&(«transverseMeasure»(k, B) / sum({j:num | j < suc(k)}, m)) * (complex_inv(z) - complex_inv(w))",
			Abbrev: Abbrev{
				{Name: "poleKernel", Text: "λt:real. " +
					"    exp(complex_of_real(«negativeHalfLine»(t)) * z) - " +
					"    exp(complex_of_real(«negativeHalfLine»(t)) * w)"},
				{Name: "transverseEmbed", Text: "λy:(num → real). λi:num. COND(i = 0 ∨ suc(k) ≤ i, &0, y(i-1))"},
				{Name: "transverseSection", Text: "preimage_on({x:num → real | vec⟨k⟩(&0,x)}, " +
					"    «transverseEmbed», " +
					"    B)"},
				{Name: "transverseProject", Text: "λx:(num → real). λi:num. COND(i < k, x(suc(i)) - x(0), &0)"},
				{Name: "stripZeroMode", Text: "λx:(num → real). " +
					"    COND(x ∈ B, " +
					"        «poleKernel»((b + real_sum({j:num | j < suc(k)}, λj:num. m(j) * x(j)))), " +
					"        complex_of_real(&0))"},
			},
		}, func(
			a *Argument,
			K *Expr[FieldOps[Complex]],
			k *Expr[Nat],
			u *Arrow2[Nat, Complex, Complex],
			B *Expr[Set[Fun[Nat, Real]]],
			m *Arrow[Nat, Real],
			b *Expr[Real],
			z, w *Expr[Complex],
			host, strip, weightPositive, zPositive, wPositive Fact,
		) {
			type point = Fun[Nat, Real]
			transverseSpace := a.TermAs[Set[point]]("{x:num → real | vec⟨k⟩(&0, x)}")
			transverseBorel := a.TermAs[Set[Set[point]]]("borel_sets(euclidean_topology(k))")
			transverseLebesgue := a.Term("product_lebesgue(k)")
			sectionSet := a.TermAs[Set[point]]("«transverseSection»")
			section := a.Have(
				"the transverse section is Borel of finite positive measure and detects membership in B",
				"«transverseSection» ∈ borel_sets(euclidean_topology(k)) ∧ "+
					"product_lebesgue(k, «transverseSection») ≠ extended_infinity ∧ "+
					"&0 < «transverseMeasure»(k, B) ∧ "+
					"(∀x:(num → real). "+
					"    x ∈ {x:num → real | vec⟨suc(k)⟩(&0, x)} ⇒ "+
					"    (x ∈ B ⇔ «transverseProject»(x) ∈ «transverseSection»))",
				By(host, strip, At(unit_theorem.UnitStripTransverseSection, K, k, u, B)))
			coefficientPositive := a.Have(
				"so the pole coefficient, its measure over the total weight, is positive",
				"&0 < «transverseMeasure»(k, B) / sum({j:num | j < suc(k)}, m)",
				By(
					section,
					weightPositive,
					At(
						real_order_field.DivPos,
						a.TermAs[Real]("«transverseMeasure»(k, B)"),
						a.TermAs[Real]("sum({j:num | j < suc(k)}, m)"))))
			transverseMeasure := a.Have(
				"Lebesgue measure on ℝᵏ",
				"measure_on({x:num → real | vec⟨k⟩(&0, x)}, "+
					"    borel_sets(euclidean_topology(k)), "+
					"    product_lebesgue(k))",
				By(At(product_coordinates.ProductLebesgueMeasureOn, k)))
			stripMeasure := a.Have(
				"Lebesgue measure on ℝ^{k+1}",
				"measure_on({x:num → real | vec⟨suc(k)⟩(&0, x)}, "+
					"    borel_sets(euclidean_topology(suc(k))), "+
					"    product_lebesgue(suc(k)))",
				By(At(product_coordinates.ProductLebesgueMeasureOn, a.TermAs[Nat]("suc(k)"))))
			transverseSigma := a.Have(
				"the Borel sets of ℝᵏ form a σ-algebra",
				"sigma_algebra_on({x:num → real | vec⟨k⟩(&0, x)}, borel_sets(euclidean_topology(k)))",
				By(
					transverseMeasure,
					At(
						measure_space.MeasureSigmaAlgebra.Inst[point](),
						transverseSpace,
						transverseBorel,
						transverseLebesgue)))
			indicatorReal := a.Have(
				"the indicator of the section is integrable with integral its measure",
				"real_integrable({x:num → real | vec⟨k⟩(&0, x)}, "+
					"    borel_sets(euclidean_topology(k)), "+
					"    product_lebesgue(k), "+
					"    λx:(num → real). COND(x ∈ «transverseSection», &1, &0)) ∧ "+
					"measure_integral({x:num → real | vec⟨k⟩(&0, x)}, "+
					"    borel_sets(euclidean_topology(k)), "+
					"    product_lebesgue(k), "+
					"    λx:(num → real). COND(x ∈ «transverseSection», &1, &0)) = "+
					"«transverseMeasure»(k, B)",
				ByArith(
					Normalized,
					section,
					transverseMeasure,
					At(
						measure_integral.IntegralIndicator.Inst[point](),
						transverseSpace,
						transverseBorel,
						transverseLebesgue,
						sectionSet,
						a.TermAs[Real]("&1")),
					At(
						measure_integral.IntegrableIndicator.Inst[point](),
						transverseSpace,
						transverseBorel,
						transverseLebesgue,
						sectionSet,
						a.TermAs[Real]("&1"))))
			indicator := a.Have(
				"so is its complex embedding",
				"complex_integrable({x:num → real | vec⟨k⟩(&0, x)}, "+
					"    borel_sets(euclidean_topology(k)), "+
					"    product_lebesgue(k), "+
					"    λx:(num → real). &(λx:(num → real). COND(x ∈ «transverseSection», &1, &0))(x)) ∧ "+
					"complex_measure_integral({x:num → real | vec⟨k⟩(&0, x)}, "+
					"    borel_sets(euclidean_topology(k)), "+
					"    product_lebesgue(k), "+
					"    λx:(num → real). &(λx:(num → real). COND(x ∈ «transverseSection», &1, &0))(x)) = "+
					"&(«transverseMeasure»(k, B))",
				By(
					transverseSigma,
					indicatorReal,
					At(
						complex_measure_integral.ComplexRealEmbedding.Inst[point](),
						transverseSpace,
						transverseBorel,
						transverseLebesgue,
						a.TermAs[Fun[point, Real]]("λx:(num → real). COND(x ∈ «transverseSection», &1, &0)"))))
			zeroModes := a.Have(
				"the zero modes at the first coordinate integrate over ℝ to 1/z − 1/w",
				"complex_integrable({x:num → real | vec⟨1⟩(&0, x)}, "+
					"    borel_sets(euclidean_topology(1)), "+
					"    product_lebesgue(1), "+
					"    λx:(num → real). «poleKernel»(x(0))) ∧ "+
					"complex_measure_integral({x:num → real | vec⟨1⟩(&0, x)}, "+
					"    borel_sets(euclidean_topology(1)), "+
					"    product_lebesgue(1), "+
					"    λx:(num → real). «poleKernel»(x(0))) = "+
					"complex_inv(z) - complex_inv(w)",
				By(zPositive, wPositive, At(mellin_integral.ZeroModeLineIntegral, z, w)))
			product := a.Have(
				"in radial and transverse coordinates the integrand "+
					"splits, and its integral is (1/z − 1/w) times the measure",
				"«successorIntegrable»(λx:(num → real). "+
					"        «poleKernel»(b + Σ_{j<suc(k)} m(j) * x(j)) * "+
					"        (λx:(num → real). "+
					"            complex_of_real((λx:(num → real). COND(x ∈ «transverseSection», &1, &0))(x)))( "+
					"            «transverseProject»(x))) ∧ "+
					"&sum({j:num | j < suc(k)}, m) * "+
					"«successorIntegral»(λx:(num → real). "+
					"        «poleKernel»(b + Σ_{j<suc(k)} m(j) * x(j)) * "+
					"        (λx:(num → real). "+
					"            complex_of_real((λx:(num → real). COND(x ∈ «transverseSection», &1, &0))(x)))( "+
					"            «transverseProject»(x))) = "+
					"(complex_inv(z) - complex_inv(w)) * &(«transverseMeasure»(k, B))",
				By(
					weightPositive,
					indicator,
					zeroModes,
					At(
						euclidean_integral.RadialProductIntegral,
						k,
						m,
						b,
						a.TermAs[Fun[point, Complex]]("λx:(num → real). «poleKernel»(x(0))"),
						a.TermAs[Fun[point, Complex]](
							"λx:(num → real). complex_of_real((λx:(num → real). COND(x ∈ «transverseSection», &1, &0))(x))"))))
			pointwise := a.Have(
				"on ℝ^{k+1} that product is the zero modes at the radius cut to B",
				Statement{
					Binders:    "∀x:(num → real).",
					Hypotheses: []string{"x ∈ {x:num → real | vec⟨suc(k)⟩(&0, x)}"},
					Conclusion: "(λx:(num → real). " +
						"    «poleKernel»(b + Σ_{j<suc(k)} m(j) * x(j)) * " +
						"    (λx:(num → real). " +
						"        complex_of_real((λx:(num → real). COND(x ∈ «transverseSection», &1, &0))(x)))( " +
						"        «transverseProject»(x)))(x) = " +
						"COND(x ∈ B, «poleKernel»(b + Σ_{j<suc(k)} m(j) * x(j)), &0)",
				},
				Derive(func(c *Argument) {
					c.FixAs[point]("x")
					xIn := c.Assume()
					detects := c.Have(
						"x lies in B exactly when its transverse coordinates lie in the section",
						"x ∈ B ⇔ «transverseProject»(x) ∈ «transverseSection»",
						By(xIn, section))
					c.Cases(c.Term("x ∈ B"))
					c.When(
						"in B the indicator is 1",
						func(d *Argument, inB Fact) {
							d.Show(
								"so both sides are the zero modes at the radius",
								ByArith(Normalized, detects, inB, complex_field.OfRealMul))
						})
					c.Otherwise(
						"outside B the indicator is 0",
						func(d *Argument, outsideB Fact) {
							d.Show(
								"so both sides are 0",
								ByArith(Normalized, outsideB, detects, complex_field.OfRealMul))
						})
				}))
			cut := a.Have(
				"so the cut zero modes are integrable with the same integral",
				"«successorIntegrable»(«stripZeroMode») ∧ "+
					"«successorIntegral»(«stripZeroMode») = "+
					"«successorIntegral»(λx:(num → real). "+
					"        «poleKernel»(b + Σ_{j<suc(k)} m(j) * x(j)) * "+
					"        (λx:(num → real). "+
					"            complex_of_real((λx:(num → real). COND(x ∈ «transverseSection», &1, &0))(x)))( "+
					"            «transverseProject»(x)))",
				By(
					pointwise,
					indicator,
					zeroModes,
					product,
					stripMeasure,
					At(
						complex_measure_integral.ComplexIntegrableEqOn.Inst[point](),
						a.TermAs[Set[point]]("{x:num → real | vec⟨suc(k)⟩(&0, x)}"),
						a.TermAs[Set[Set[point]]]("borel_sets(euclidean_topology(suc(k)))"),
						a.Term("product_lebesgue(suc(k))"),
						a.TermAs[Fun[point, Complex]](
							"λx:(num → real). "+
								"    «poleKernel»(b + Σ_{j<suc(k)} m(j) * x(j)) * "+
								"    (λx:(num → real). "+
								"        complex_of_real((λx:(num → real). COND(x ∈ «transverseSection», &1, &0))(x)))( "+
								"        «transverseProject»(x))"),
						a.TermAs[Fun[point, Complex]]("«stripZeroMode»"))))
			scaledIntegral := a.Have(
				"the total weight times the integral of the cut zero modes is (1/z − 1/w) times the measure",
				"&sum({j:num | j < suc(k)}, m) * «successorIntegral»(«stripZeroMode») = "+
					"(complex_inv(z) - complex_inv(w)) * &(«transverseMeasure»(k, B))",
				By(indicator, zeroModes, product, cut))
			integral := a.Have(
				"dividing through by the positive total weight, the integral "+
					"of the cut zero modes is the coefficient times 1/z − 1/w",
				"«successorIntegral»(«stripZeroMode») = "+
					"&(«transverseMeasure»(k, B) / sum({j:num | j < suc(k)}, m)) * (complex_inv(z) - complex_inv(w))",
				ByArith(
					DenotedAs("D", a.TermAs[Complex]("complex_inv(z) - complex_inv(w)")),
					weightPositive,
					scaledIntegral,
					complex_field.OfRealMul.At(
						a.TermAs[Real]("sum({j:num | j < suc(k)}, m)"),
						a.TermAs[Real]("«transverseMeasure»(k, B) / sum({j:num | j < suc(k)}, m)"))))
			a.Show(
				"the cut zero modes are the strip's zero-mode integrand",
				By(integral, coefficientPositive, cut))
		})

		// The Poisson relation at the radius r, split at radius zero: from a·e^r = b, the Mellin term
		// (a − 1)·e^(rs) is the reflected term (b − 1)·e^(−r(1−s)) and two zero modes, e^(rs) being
		// e^(r(s−1))·e^r. Weighting the upper term by W(r) and the reflected term by W(−r), W being 1
		// on the positive half line, 1/2 at 0 and 0 on the negative one, leaves the zero modes at the
		// radius clamped to r ≤ 0.
		halfRadiusPoissonSplit := ctx.Lemma(Statement{
			Binders:    "∀r:real. ∀a b s:complex.",
			Hypotheses: []string{"a * &exp(r) = b"},
			Conclusion: "(a - &1) * exp(&r * s) = " +
				"«upperRadialWeight»(r) * ((a - &1) * exp(&r * s)) + " +
				"«upperRadialWeight»(-r) * ((b - &1) * exp(complex_of_real(-r) * (&1 - s))) + " +
				"(exp(complex_of_real(«negativeHalfLine»(r)) * (s - &1)) - exp(&«negativeHalfLine»(r) * s))",
		}, func(arg *Argument, r *Expr[Real], a, b, s *Expr[Complex], scaled Fact) {
			exponents := arg.Have(
				"−r(1 − s) = r(s − 1), and r(s − 1) + r = rs",
				"complex_of_real(-r) * (&1 - s) = complex_of_real(r) * (s - &1) ∧ "+
					"complex_of_real(r) * (s - &1) + complex_of_real(r) = complex_of_real(r) * s",
				ByArith(complex_field.OfRealNeg.At(r)))
			shifted := arg.Have(
				"so e^(rs) = e^(r(s−1))·e^r, and the reflected exponential is e^(r(s−1))",
				"exp(complex_of_real(r) * s) = exp(complex_of_real(r) * (s - &1)) * &exp(r) ∧ "+
					"exp(complex_of_real(-r) * (&1 - s)) = exp(complex_of_real(r) * (s - &1))",
				By(
					Normalized,
					exponents,
					complex_power_series.ExpAdd.At(
						arg.TermAs[Complex]("complex_of_real(r) * (s - &1)"),
						arg.TermAs[Complex]("complex_of_real(r)")),
					complex_exp.ExpOfReal.At(r)))
			poisson := arg.Have(
				"so a·e^(rs) = b·e^(r(s−1)), and the Mellin term is the reflected term and two zero modes",
				"(a - &1) * exp(&r * s) = "+
					"(b - &1) * exp(complex_of_real(-r) * (&1 - s)) + "+
					"(exp(complex_of_real(r) * (s - &1)) - exp(&r * s))",
				ByArith(scaled, shifted))
			arg.Cases(arg.Term("&0 < r"))
			arg.When(
				"for r > 0 the upper weight is 1, the lower 0, and the clamped zero modes cancel",
				func(c *Argument, positive Fact) {
					weights := c.Have(
						"W(r) = 1, W(−r) = 0 and r clamps to 0",
						"«upperRadialWeight»(r) = complex_of_real(&1) ∧ "+
							"«upperRadialWeight»(-r) = complex_of_real(&0) ∧ "+
							"«negativeHalfLine»(r) = &0",
						ByArith(Normalized, positive, real_sgn_abs.AbsFixedIffNonneg))
					c.Show(
						"so both sides are (a − 1)·exp(r·s)",
						ByArith(Normalized, poisson, weights, complex_exp.ExpZero, complex_field.OfRealDiv))
				})
			arg.Otherwise(
				"for r ≤ 0, by cases on r = 0",
				func(c *Argument, notPositive Fact) {
					c.Cases(c.Term("r = &0"))
					c.When(
						"at r = 0 both weights are 1/2, the Poisson relation reads a = b, and every exponential is 1",
						func(d *Argument, zero Fact) {
							weights := d.Have(
								"W(r) = W(−r) = 1/2 and r clamps to 0",
								"«upperRadialWeight»(r) = complex_of_real(&1 / &2) ∧ "+
									"«upperRadialWeight»(-r) = complex_of_real(&1 / &2) ∧ "+
									"«negativeHalfLine»(r) = &0",
								ByArith(Normalized, notPositive, zero, real_sgn_abs.AbsOfZero))
							exponentials := d.Have(
								"every exponent vanishes, so every exponential is exp(0) = 1",
								"exp(&r * s) = &1 ∧ "+
									"exp(complex_of_real(-r) * (&1 - s)) = &1 ∧ "+
									"exp(complex_of_real(r) * (s - &1)) = &1 ∧ "+
									"exp(&«negativeHalfLine»(r) * s) = &1 ∧ "+
									"exp(complex_of_real(«negativeHalfLine»(r)) * (s - &1)) = &1",
								ByArith(zero, weights, complex_exp.ExpZero))
							equal := d.Have(
								"so the Poisson relation reads a − 1 = b − 1",
								"a = b",
								ByArith(poisson, exponentials))
							realHalves := d.Have(
								"two halves make one",
								"&1 / &2 + &1 / &2 = &1",
								ByArith(Normalized))
							halves := d.Have(
								"and so do their complex embeddings",
								"complex_of_real(&1 / &2) + &(&1 / &2) = &1",
								By(realHalves, complex_field.OfRealAdd.At(d.TermAs[Real]("&1 / &2"), d.TermAs[Real]("&1 / &2"))))
							d.Show(
								"so both sides are a − 1, split into two halves",
								ByArith(weights, exponentials, equal, Scaled(d.TermAs[Complex]("a - &1"), halves)))
						})
					c.Otherwise(
						"for r < 0 the upper weight is 0, the lower 1, and r clamps to itself",
						func(d *Argument, nonzero Fact) {
							weights := d.Have(
								"W(r) = 0, W(−r) = 1 and r clamps to r",
								"«upperRadialWeight»(r) = complex_of_real(&0) ∧ "+
									"«upperRadialWeight»(-r) = complex_of_real(&1) ∧ "+
									"«negativeHalfLine»(r) = r",
								ByArith(Normalized, nonzero, notPositive, real_sgn_abs.AbsNegatedIffNonpos))
							d.Show(
								"so the right side is the Poisson relation's",
								ByArith(Normalized, poisson, weights))
						})
				})
		})

		// Read through an archimedean chart, the theta series and the chart radius are invariant under
		// the unit shifts: radiusPeriodicity keeps the theta series and the normalized scale, and the
		// scale is the exponential of the radius.
		chartPeriodicThetaRadius := ctx.Lemma(Statement{
			Binders: "∀K:field_ops(complex). " +
				"∀n:num. " +
				"∀u:(num → complex → complex). " +
				"∀I:set(complex). " +
				"∀d x:(num → real).",
			Hypotheses: []string{
				"nf_host(K)",
				"«idealInvertible»(I)",
				"nf_arch_chart(K, n, u)",
				"d ∈ «unitShiftRange»",
			},
			Conclusion: "«thetaAtLogs»(λw:(complex → complex). «stripArchLogs»(«plusShift»(d, x), w)) = " +
				"«thetaAtLogs»(λw:(complex → complex). «stripArchLogs»(x, w)) ∧ " +
				"«stripChartRadius»(«plusShift»(d, x)) = «stripChartRadius»(x)",
		}, func(
			a *Argument,
			K *Expr[FieldOps[Complex]],
			n *Expr[Nat],
			u *Arrow2[Nat, Complex, Complex],
			I *Expr[Set[Complex]],
			d, x *Arrow[Nat, Real],
			host, invertible, chart, shift Fact,
		) {
			type point = Fun[Nat, Real]
			shifted := a.Have(
				"the shift by d keeps the theta series and the normalized scale",
				"«thetaAtLogs»(λw:(complex → complex). «stripArchLogs»(«plusShift»(d, x), w)) = "+
					"«thetaAtLogs»(λw:(complex → complex). «stripArchLogs»(x, w)) ∧ "+
					"«logscale»(I, λw:(complex → complex). «stripArchLogs»(«plusShift»(d, x), w)) = "+
					"«logscale»(I, λw:(complex → complex). «stripArchLogs»(x, w))",
				By(host, chart, invertible, shift, At(radiusPeriodicity, K, n, u, I, d, x)))
			a.Show(
				"the normalized scale is the exponential of the chart "+
					"radius, so the radius is kept too, exp being one to one",
				By(
					shifted,
					host,
					invertible,
					chart,
					At(chartRadiusExponential, K, n, u, I, x),
					At(chartRadiusExponential, K, n, u, I, a.TermAs[point]("«plusShift»(d, x)")),
					real_exp_log.ExpInjective))
		})

		// The theta amplitude θ − 1 is measurable once the seed integrand is: (θ − 1)·exp(2r), r the
		// chart radius, is invariant under the unit shifts, and its cut to the unit strip is the seed
		// integrand at s = 2, so PeriodicMeasurableFromDomain makes it measurable; θ − 1 is it times the
		// measurable exp(−2r).
		globalThetaAmplitudeFromSeed := ctx.Lemma(Statement{
			Binders: "∀K:field_ops(complex). " +
				"∀n:num. " +
				"∀u:(num → complex → complex). " +
				"∀B:set(num → real). " +
				"∀I:set(complex).",
			Hypotheses: []string{
				"nf_host(K)",
				"«idealInvertible»(I)",
				"nf_unit_strip(K, n, u, nf_units(K), B)",
				"complex_measurable(«stripSpace», " +
					"    borel_sets(euclidean_topology(n)), " +
					"    λx:(num → real). nf_theta_integrand(K, n, u, B, &2, I, x))",
			},
			Conclusion: "complex_measurable(«stripSpace», " +
				"    borel_sets(euclidean_topology(n)), " +
				"    «freeThetaAmplitude»)",
		}, func(
			a *Argument,
			K *Expr[FieldOps[Complex]],
			n *Expr[Nat],
			u *Arrow2[Nat, Complex, Complex],
			B *Expr[Set[Fun[Nat, Real]]],
			I *Expr[Set[Complex]],
			host, invertible, strip, measurableSeed Fact,
		) {
			type point = Fun[Nat, Real]
			space := a.TermAs[Set[point]]("«stripSpace»")
			borel := a.TermAs[Set[Set[point]]]("borel_sets(euclidean_topology(n))")
			shifts := a.TermAs[Set[point]]("«unitShiftRange»")
			kernel := a.TermAs[Fun[point, Complex]](
				"λx:(num → real). «freeThetaAmplitude»(x) * exp(complex_of_real(«stripChartRadius»(x)) * &2)")
			decayFactor := a.TermAs[Fun[point, Complex]](
				"λx:(num → real). exp(complex_of_real(«stripChartRadius»(x)) * -&2)")
			parts := a.Have(
				"B is a Borel set for the chart u",
				"nf_arch_chart(K, n, u) ∧ B ∈ borel_sets(euclidean_topology(n))",
				By(strip, At(unit_theorem.NfUnitStripDef, K, n, u, a.TermAs[Set[Complex]]("nf_units(K)"), B)))
			countable := a.Have(
				"the unit shifts are countably many",
				"countable(«unitShiftRange»)",
				By(host, parts, At(unit_theorem.UnitLogShiftsCountable, K, n, u)))
			paddedShifts := a.Have(
				"each unit shift is padded",
				"∀d:(num → real). d ∈ «unitShiftRange» ⇒ vec⟨n⟩(&0, d)",
				By(host, parts, At(unit_theorem.UnitLogShiftNegative, K, n, u)))
			shiftsInSpace := a.Have(
				"so the unit shifts are points of ℝⁿ",
				"«unitShiftRange» ⊆ «stripSpace»",
				Derive(func(b *Argument) {
					pointwise := b.Have(
						"each unit shift is a point of ℝⁿ",
						"∀d:(num → real). d ∈ «unitShiftRange» ⇒ d ∈ «stripSpace»",
						Derive(func(c *Argument) {
							c.FixAs[point]("d")
							dIn := c.Assume()
							padded := c.Have(
								"d is padded",
								"vec⟨n⟩(&0, d)",
								By(paddedShifts, dIn))
							c.Show(
								"so it lies in ℝⁿ",
								BySets(padded))
						}))
					b.Show(
						"so the set of them lies in ℝⁿ",
						BySets(pointwise))
				}))
			orbits := a.Have(
				"a unit shift moves every point of ℝⁿ into B",
				"∀x:(num → real). x ∈ «stripSpace» ⇒ ∃d:(num → real). d ∈ «unitShiftRange» ∧ «plusShift»(d, x) ∈ B",
				By(host, strip, At(unit_theorem.UnitStripOrbitRepresentative, K, n, u, B)))
			nonempty := a.Have(
				"so there is a unit shift",
				"«unitShiftRange» ≠ ∅",
				Derive(func(b *Argument) {
					zeroPadded := b.Have(
						"the zero vector is padded",
						"vec⟨n⟩(&0, λi:num. &0)",
						By(vec_space.VecDef))
					zeroIn := b.Have(
						"so it is a point of ℝⁿ",
						"(λi:num. &0) ∈ «stripSpace»",
						BySets(zeroPadded))
					d, moved := b.Obtain(
						"a unit shift d moves it into B",
						"∃d:(num → real). d ∈ «unitShiftRange» ∧ «plusShift»(d, λi:num. &0) ∈ B",
						By(orbits, zeroIn))
					exists := b.Have(
						"so some vector is a unit shift",
						"∃d:(num → real). d ∈ «unitShiftRange»",
						Derive(func(c *Argument) {
							c.Take(d)
							c.Show(
								"d is one",
								By(moved))
						}))
					b.Show(
						"a set with a member is not empty",
						By(exists, At(set_basic.MemberNotEmpty.Inst[point](), shifts)))
				}))
			sigma := a.Have(
				"the Borel sets of ℝⁿ form a σ-algebra",
				"sigma_algebra_on(«stripSpace», borel_sets(euclidean_topology(n)))",
				By(
					At(product_coordinates.ProductLebesgueMeasureOn, n),
					At(measure_space.MeasureSigmaAlgebra.Inst[point](), space, borel, a.Term("product_lebesgue(n)"))))
			periodic := a.Have(
				"(θ − 1)·exp(2r) is invariant under the unit shifts",
				Statement{
					Binders:    "∀d x:(num → real).",
					Hypotheses: []string{"d ∈ «unitShiftRange»", "x ∈ «stripSpace»"},
					Conclusion: "«freeThetaAmplitude»(«plusShift»(d, x)) * " +
						"exp(complex_of_real(«stripChartRadius»(«plusShift»(d, x))) * &2) = " +
						"«freeThetaAmplitude»(x) * exp(complex_of_real(«stripChartRadius»(x)) * &2)",
				},
				Derive(func(b *Argument) {
					d := b.FixAs[point]("d")
					x := b.FixAs[point]("x")
					given := b.Assume()
					b.Show(
						"the theta series and the chart radius are invariant under d",
						By(given, host, invertible, parts, At(chartPeriodicThetaRadius, K, n, u, I, d, x)))
				}))
			cutKernel := a.Have(
				"cut to B, (θ − 1)·exp(2r) is the seed integrand at s = 2",
				"(λx:(num → real). "+
					"    COND(x ∈ B, "+
					"        «freeThetaAmplitude»(x) * exp(complex_of_real(«stripChartRadius»(x)) * &2), "+
					"        complex_of_real(&0))) = "+
					"λx:(num → real). nf_theta_integrand(K, n, u, B, &2, I, x)",
				By(
					host,
					invertible,
					At(thetaRadialExponential, K, n, u, B, a.TermAs[Complex]("complex_of_real(&2)"), I)))
			cutMeasurable := a.Have(
				"so its cut to B is measurable",
				"complex_measurable(«stripSpace», "+
					"    borel_sets(euclidean_topology(n)), "+
					"    λx:(num → real). "+
					"        COND(x ∈ B, "+
					"            «freeThetaAmplitude»(x) * exp(complex_of_real(«stripChartRadius»(x)) * &2), "+
					"            complex_of_real(&0)))",
				By(cutKernel, measurableSeed))
			kernelMeasurable := a.Have(
				"so (θ − 1)·exp(2r) is measurable, being invariant under the countably many unit shifts",
				"complex_measurable(«stripSpace», "+
					"    borel_sets(euclidean_topology(n)), "+
					"    λx:(num → real). «freeThetaAmplitude»(x) * exp(complex_of_real(«stripChartRadius»(x)) * &2))",
				By(
					countable,
					nonempty,
					shiftsInSpace,
					parts,
					orbits,
					periodic,
					cutMeasurable,
					At(euclidean_integral.PeriodicMeasurableFromDomain, n, shifts, B, kernel)))
			radiusMeasurable := a.Have(
				"the chart radius is real measurable",
				"real_measurable(«stripSpace», "+
					"    borel_sets(euclidean_topology(n)), "+
					"    λx:(num → real). «stripChartRadius»(x))",
				By(
					At(
						euclidean_integral.AffineFormMeasurable,
						n,
						a.TermAs[Fun[Nat, Real]]("λj:num. &nf_mult(u(j))"),
						a.TermAs[Real]("log(nf_volume(K, I))"))))
			decay := a.Have(
				"so exp(−2r) is measurable",
				"complex_measurable(«stripSpace», "+
					"    borel_sets(euclidean_topology(n)), "+
					"    λx:(num → real). exp(complex_of_real(«stripChartRadius»(x)) * -&2))",
				By(
					sigma,
					radiusMeasurable,
					At(
						ctx.AtTypeVars(euclidean_integral.ComplexMeasurableExponentialOfReal, TypeBinder.BindA[point]()),
						space,
						borel,
						a.TermAs[Fun[point, Real]]("λx:(num → real). «stripChartRadius»(x)"))))
			recombined := a.Have(
				"θ − 1 is (θ − 1)·exp(2r) times exp(−2r)",
				"«freeThetaAmplitude» = "+
					"λx:(num → real). "+
					"    «freeThetaAmplitude»(x) * "+
					"    exp(complex_of_real(«stripChartRadius»(x)) * &2) * "+
					"    (λx:(num → real). exp(complex_of_real(«stripChartRadius»(x)) * -&2))(x)",
				Funext(),
				Derive(func(b *Argument) {
					b.FixAs[point]("x")
					exponents := b.Have(
						"the two exponents cancel",
						"complex_of_real(«stripChartRadius»(x)) * &2 + complex_of_real(«stripChartRadius»(x)) * -&2 = "+
							"complex_of_real(&0)",
						ByArith(Normalized))
					product := b.Have(
						"so the two exponentials multiply to 1",
						"exp(complex_of_real(«stripChartRadius»(x)) * &2) * "+
							"exp(complex_of_real(«stripChartRadius»(x)) * -&2) = "+
							"complex_of_real(&1)",
						ByArith(
							Normalized,
							exponents,
							complex_power_series.ExpAdd.At(
								b.TermAs[Complex]("complex_of_real(«stripChartRadius»(x)) * -&2"),
								b.TermAs[Complex]("complex_of_real(«stripChartRadius»(x)) * &2")),
							complex_exp.ExpZero))
					cancelled := b.Have(
						"so the amplitude times both is the amplitude times 1",
						"«freeThetaAmplitude»(x) * "+
							"(exp(complex_of_real(«stripChartRadius»(x)) * &2) * "+
							"    exp(complex_of_real(«stripChartRadius»(x)) * -&2)) = "+
							"«freeThetaAmplitude»(x) * &1",
						By(product))
					b.Show(
						"regrouping the product",
						ByArith(Normalized, cancelled))
				}))
			product := a.Have(
				"a product of two measurable functions is measurable",
				"complex_measurable(«stripSpace», "+
					"    borel_sets(euclidean_topology(n)), "+
					"    λx:(num → real). "+
					"        «freeThetaAmplitude»(x) * "+
					"        exp(complex_of_real(«stripChartRadius»(x)) * &2) * "+
					"        (λx:(num → real). exp(complex_of_real(«stripChartRadius»(x)) * -&2))(x))",
				By(
					sigma,
					decay,
					kernelMeasurable,
					At(complex_measure_integral.ComplexMeasurableMul.Inst[point](), space, borel, kernel, decayFactor)))
			a.Show(
				"and that product is θ − 1",
				By(recombined, product))
		})

		// A unit-periodic function has the same integral over any two unit strips B and C that meet
		// every orbit of the unit shifts once: TranslatedFundamentalDomainIntegral, with the countably
		// many unit shifts as translations, C cut along the shifts that move a point into C, and B along
		// the negatives of those that move it into B.
		equalIntegralsOnOrbitDomains := ctx.Lemma(Statement{
			Binders: "∀K:field_ops(complex). " +
				"∀n:num. " +
				"∀u:(num → complex → complex). " +
				"∀B C:set(num → real). " +
				"∀f:((num → real) → complex).",
			Hypotheses: []string{
				"nf_host(K)",
				"nf_arch_chart(K, n, u)",
				"B ∈ borel_sets(euclidean_topology(n))",
				"C ∈ borel_sets(euclidean_topology(n))",
				"∀x:(num → real). " +
					"    x ∈ «stripSpace» ⇒ " +
					"    ∃d:(num → real). " +
					"        d ∈ «unitShiftRange» ∧ " +
					"        (∀i:(num → real). i ∈ «unitShiftRange» ⇒ («plusShift»(i, x) ∈ B ⇔ i = d))",
				"∀x:(num → real). " +
					"    x ∈ «stripSpace» ⇒ " +
					"    ∃d:(num → real). " +
					"        d ∈ «unitShiftRange» ∧ " +
					"        (∀i:(num → real). i ∈ «unitShiftRange» ⇒ («plusShift»(i, x) ∈ C ⇔ i = d))",
				"∀d x:(num → real). d ∈ «unitShiftRange» ∧ x ∈ «stripSpace» ⇒ f(«plusShift»(d, x)) = f(x)",
				"«stripIntegrable»(«cutLeft»)",
				"«stripIntegrable»(«cutRight»)",
			},
			Conclusion: "«stripIntegral»(«cutLeft») = «stripIntegral»(«cutRight»)",
			Abbrev: Abbrev{
				{Name: "minusShift", Text: "λd x:(num → real). vec_sub(real_sub, x, d)"},
				{Name: "cutLeft", Text: "λx:(num → real). COND(x ∈ B, f(x), complex_of_real(&0))"},
				{Name: "cutRight", Text: "λx:(num → real). COND(x ∈ C, f(x), complex_of_real(&0))"},
			},
		}, func(
			a *Argument,
			K *Expr[FieldOps[Complex]],
			n *Expr[Nat],
			u *Arrow2[Nat, Complex, Complex],
			B, C *Expr[Set[Fun[Nat, Real]]],
			f *Arrow[Fun[Nat, Real], Complex],
			host, chart, borelB, borelC, orbitsB, orbitsC, periodic, integrableB, integrableC Fact,
		) {
			type point = Fun[Nat, Real]
			countable := a.Have(
				"the unit shifts are countably many",
				"countable(«unitShiftRange»)",
				By(host, chart, At(unit_theorem.UnitLogShiftsCountable, K, n, u)))
			negatedShifts := a.Have(
				"a unit shift is padded, and its negative is again a unit shift",
				"∀d:(num → real). d ∈ «unitShiftRange» ⇒ vec⟨n⟩(&0, d) ∧ «negativeVector»(d) ∈ «unitShiftRange»",
				By(host, chart, At(unit_theorem.UnitLogShiftNegative, K, n, u)))
			translates := a.Have(
				"each unit shift d is padded, and moving by d pulls C back, and by −d pulls B back, to Borel sets",
				Statement{
					Binders:    "∀d:(num → real).",
					Hypotheses: []string{"d ∈ «unitShiftRange»"},
					Conclusion: "vec⟨n⟩(&0, d) ∧ " +
						"{x:num → real | x ∈ «stripSpace» ∧ «plusShift»(d, x) ∈ C} ∈ borel_sets(euclidean_topology(n)) ∧ " +
						"{x:num → real | x ∈ «stripSpace» ∧ «minusShift»(d, x) ∈ B} ∈ borel_sets(euclidean_topology(n))",
				},
				Derive(func(b *Argument) {
					d := b.FixAs[point]("d")
					dIn := b.Assume()
					padded := b.Have(
						"d is padded",
						"vec⟨n⟩(&0, d)",
						By(dIn, negatedShifts))
					b.Show(
						"so translating by ±d pulls the Borel sets B and C back to Borel sets",
						By(
							padded,
							borelB,
							borelC,
							At(euclidean_integral.TranslatePreimagesBorel, n, d, B),
							At(euclidean_integral.TranslatePreimagesBorel, n, d, C)))
				}))
			coverC := a.Have(
				"each point of ℝⁿ has exactly one unit shift moving it into C",
				Statement{
					Binders:    "∀x:(num → real).",
					Hypotheses: []string{"x ∈ «stripSpace»"},
					Conclusion: "∃d:(num → real). " +
						"    d ∈ «unitShiftRange» ∧ " +
						"    (∀i:(num → real). " +
						"        i ∈ «unitShiftRange» ⇒ " +
						"        (x ∈ {x:num → real | x ∈ «stripSpace» ∧ «plusShift»(i, x) ∈ C} ⇔ i = d))",
				},
				Derive(func(b *Argument) {
					b.FixAs[point]("x")
					xIn := b.Assume()
					d, single := b.Obtain(
						"C meets the orbit of x at exactly one unit shift d",
						"∃d:(num → real). "+
							"    d ∈ «unitShiftRange» ∧ "+
							"    (∀i:(num → real). i ∈ «unitShiftRange» ⇒ («plusShift»(i, x) ∈ C ⇔ i = d))",
						By(xIn, orbitsC))
					b.Take(d)
					b.Show(
						"and x + i lies in C exactly when x lies in the pullback of C by i",
						BySets(xIn, single))
				}))
			coverB := a.Have(
				"each point of ℝⁿ has exactly one unit shift whose negative moves it into B",
				Statement{
					Binders:    "∀x:(num → real).",
					Hypotheses: []string{"x ∈ «stripSpace»"},
					Conclusion: "∃d:(num → real). " +
						"    d ∈ «unitShiftRange» ∧ " +
						"    (∀i:(num → real). " +
						"        i ∈ «unitShiftRange» ⇒ " +
						"        (x ∈ {x:num → real | x ∈ «stripSpace» ∧ «minusShift»(i, x) ∈ B} ⇔ i = d))",
				},
				Derive(func(b *Argument) {
					b.FixAs[point]("x")
					xIn := b.Assume()
					d, single := b.Obtain(
						"B meets the orbit of x at exactly one unit shift d",
						"∃d:(num → real). "+
							"    d ∈ «unitShiftRange» ∧ "+
							"    (∀i:(num → real). i ∈ «unitShiftRange» ⇒ («plusShift»(i, x) ∈ B ⇔ i = d))",
						By(xIn, orbitsB))
					negated := b.Have(
						"−d is a unit shift",
						"«negativeVector»(d) ∈ «unitShiftRange»",
						By(single, negatedShifts.At(d)))
					b.Take(b.TermAs[point]("«negativeVector»(d)"))
					only := b.Have(
						"x − i lies in B exactly when i is −d",
						Statement{
							Binders:    "∀i:(num → real).",
							Hypotheses: []string{"i ∈ «unitShiftRange»"},
							Conclusion: "x ∈ {x:num → real | x ∈ «stripSpace» ∧ «minusShift»(i, x) ∈ B} ⇔ " +
								"i = «negativeVector»(d)",
						},
						Derive(func(c *Argument) {
							i := c.FixAs[point]("i")
							iIn := c.Assume()
							negatedI := c.Have(
								"−i is a unit shift",
								"«negativeVector»(i) ∈ «unitShiftRange»",
								By(iIn, negatedShifts.At(i)))
							membership := c.Have(
								"x lies in the pullback of B by −i exactly when x − i lies in B",
								"x ∈ {x:num → real | x ∈ «stripSpace» ∧ «minusShift»(i, x) ∈ B} ⇔ «minusShift»(i, x) ∈ B",
								BySets(xIn))
							difference := c.Have(
								"x − i is x + (−i)",
								"«minusShift»(i, x) = «plusShift»(«negativeVector»(i), x)",
								Funext(),
								c.ForEach(func(j *Expr[Nat]) Action { return ByArith(vec_space.VecAddDef, vec_space.VecSubDef) }))
							doubleNegationI := c.Have(
								"−(−i) = i",
								"(λj:num. -«negativeVector»(i, j)) = i",
								Funext(),
								c.ForEach(func(j *Expr[Nat]) Action { return ByArith() }))
							doubleNegationD := c.Have(
								"−(−d) = d",
								"(λj:num. -«negativeVector»(d, j)) = d",
								Funext(),
								c.ForEach(func(j *Expr[Nat]) Action { return ByArith() }))
							negation := c.Have(
								"so −i is d exactly when i is −d",
								"«negativeVector»(i) = d ⇔ i = «negativeVector»(d)",
								By(Normalized, doubleNegationI, doubleNegationD))
							selected := c.Have(
								"and x + (−i) lies in B exactly when −i is d",
								"«plusShift»(«negativeVector»(i), x) ∈ B ⇔ «negativeVector»(i) = d",
								By(negatedI, single))
							c.Show(
								"chaining the equivalences",
								By(negation, membership, selected, difference))
						}))
					b.Show(
						"−d is a unit shift, and the only one",
						By(negated, only))
				}))
			a.Show(
				"so the two cut integrals agree, by TranslatedFundamentalDomainIntegral",
				By(
					countable,
					translates,
					coverC,
					coverB,
					periodic,
					integrableB,
					integrableC,
					At(
						euclidean_integral.TranslatedFundamentalDomainIntegral,
						n,
						a.TermAs[Set[point]]("«unitShiftRange»"),
						B,
						C,
						f)))
		})

		// Moving the ideal from J = zI to I translates the point: x translated by the logarithms of z in
		// the chart u turns the theta series and the normalized radius of J at x into those of I. At a
		// place w both read x(u⁻¹(w)) + log|w(z)|, the widths at which normalizedIdealScale relates J to I.
		normalizedThetaTranslation := ctx.Lemma(Statement{
			Binders: "∀K:field_ops(complex). " +
				"∀n:num. " +
				"∀u:(num → complex → complex). " +
				"∀I J:set(complex). " +
				"∀z:complex. " +
				"∀x:(num → real).",
			Hypotheses: []string{
				"nf_host(K)",
				"«idealInvertible»(I)",
				"«idealInvertible»(J)",
				"nf_arch_chart(K, n, u)",
				"z ∈ K.carrier",
				"z ≠ &0",
				"J = image(K.mul(z), I)",
			},
			Conclusion: "nf_theta(K, J, λp:(complex → complex). exp(«stripArchLogs»(x, p))) = " +
				"nf_theta(K, I, λp:(complex → complex). exp(«stripArchLogs»(«principalShift»(x), p))) ∧ " +
				"log(nf_volume(K, J)) + (Σ_{j<n} &nf_mult(u(j)) * x(j)) = " +
				"log(nf_volume(K, I)) + Σ_{j<n} &nf_mult(u(j)) * «principalShift»(x, j)",
		}, func(
			a *Argument,
			K *Expr[FieldOps[Complex]],
			n *Expr[Nat],
			u *Arrow2[Nat, Complex, Complex],
			I, J *Expr[Set[Complex]],
			z *Expr[Complex],
			x *Arrow[Nat, Real],
			host, invertibleI, invertibleJ, chart, zInK, nonzero, scaled Fact,
		) {
			type place = Fun[Complex, Complex]
			indices := a.TermAs[Set[Nat]]("{j:num | j < n}")
			arch := a.TermAs[Set[place]]("nf_arch(K)")
			lists := a.Have(
				"u lists the places",
				"image(u, {j:num | j < n}) = nf_arch(K)",
				By(chart, unit_theorem.NfArchChartDef.At(K, n, u)))
			shifted := a.Have(
				"at a place w the translate of x reads x(u⁻¹(w)) + log|w(z)|",
				Statement{
					Binders:    "∀w:(complex → complex).",
					Hypotheses: []string{"w ∈ nf_arch(K)"},
					Conclusion: "«stripArchLogs»(«principalShift»(x), w) = «stripArchLogs»(x, w) + log(|w(z)|)",
				},
				Derive(func(b *Argument) {
					w := b.FixAs[place]("w")
					wIn := b.Assume()
					listed := b.Have(
						"w is listed by u",
						"w ∈ image(u, {j:num | j < n})",
						By(lists, wIn))
					index := b.Have(
						"so u⁻¹(w) lies below n and u sends it back to w",
						"inverse_on({j:num | j < n}, u, w) ∈ {j:num | j < n} ∧ u(inverse_on({j:num | j < n}, u, w)) = w",
						By(
							listed,
							At(functions.InverseOnIn.Inst(TypeBinder.BindA[Nat](), TypeBinder.BindB[place]()), indices, u, w),
							At(
								functions.InverseOnRight.Inst(TypeBinder.BindA[Nat](), TypeBinder.BindB[place]()), indices, u, w)))
					below := b.Have(
						"that is, u⁻¹(w) < n",
						"inverse_on({j:num | j < n}, u, w) < n",
						BySets(index))
					b.Show(
						"adding the logarithm of z at the place u(u⁻¹(w)) = w",
						By(below, index, vec_space.VecAddDef))
				}))
			exponentials := a.Have(
				"and so do the exponentials of the two",
				Statement{
					Binders:    "∀w:(complex → complex).",
					Hypotheses: []string{"w ∈ nf_arch(K)"},
					Conclusion: "exp(«stripArchLogs»(«principalShift»(x), w)) = " +
						"exp(«stripArchLogs»(x, w) + log(|w(z)|))",
				},
				Derive(func(b *Argument) {
					w := b.FixAs[place]("w")
					wIn := b.Assume()
					b.Show(
						"exponentiating",
						By(wIn, shifted.At(w)))
				}))
			widths := a.Have(
				"so the theta series of I at the translate is its series at the widths x(u⁻¹(w)) + log|w(z)|",
				"nf_theta(K, I, λp:(complex → complex). exp(«stripArchLogs»(«principalShift»(x), p))) = "+
					"nf_theta(K, I, λp:(complex → complex). exp(«stripArchLogs»(x, p) + log(|p(z)|)))",
				By(
					exponentials,
					At(
						ThetaDependsOnArchWidths,
						K,
						I,
						a.TermAs[Fun[place, Real]]("λp:(complex → complex). exp(«stripArchLogs»(«principalShift»(x), p))"),
						a.TermAs[Fun[place, Real]]("λp:(complex → complex). exp(«stripArchLogs»(x, p) + log(|p(z)|))"))))
			weighted := a.Have(
				"and the weighted widths agree at each place",
				Statement{
					Binders:    "∀w:(complex → complex).",
					Hypotheses: []string{"w ∈ nf_arch(K)"},
					Conclusion: "&nf_mult(w) * «stripArchLogs»(«principalShift»(x), w) = " +
						"&nf_mult(w) * («stripArchLogs»(x, w) + log(|w(z)|))",
				},
				Derive(func(b *Argument) {
					w := b.FixAs[place]("w")
					wIn := b.Assume()
					b.Show(
						"multiplying by the place's weight",
						By(wIn, shifted.At(w)))
				}))
			sums := a.Have(
				"so the normalized scale of I at the translate is its scale at those widths",
				"nf_volume(K, I) * exp(Σ_{w∈nf_arch(K)} &nf_mult(w) * «stripArchLogs»(«principalShift»(x), w)) = "+
					"nf_volume(K, I) * exp(Σ_{w∈nf_arch(K)} &nf_mult(w) * («stripArchLogs»(x, w) + log(|w(z)|)))",
				By(
					weighted,
					At(
						real_sum.Congruence.Inst[place](),
						arch,
						a.TermAs[Fun[place, Real]](
							"λw:(complex → complex). &nf_mult(w) * («stripArchLogs»(x, w) + log(|w(z)|))"),
						a.TermAs[Fun[place, Real]](
							"λw:(complex → complex). &nf_mult(w) * «stripArchLogs»(«principalShift»(x), w)"))))
			multiplication := a.Have(
				"K multiplies as ℂ does",
				"K.mul = complex_mul",
				By(host, At(number_field_places.HostOperations, K)))
			product := a.Have(
				"so J is z times I",
				"J = image(complex_mul(z), I)",
				By(Normalized, multiplication, scaled))
			idealScale := a.Have(
				"moving from J = zI to I shifts the width at each place w by log|w(z)|",
				"nf_theta(K, J, λp:(complex → complex). exp(«stripArchLogs»(x, p))) = "+
					"nf_theta(K, I, λp:(complex → complex). exp(«stripArchLogs»(x, p) + log(|p(z)|))) ∧ "+
					"nf_volume(K, J) * exp(Σ_{w∈nf_arch(K)} &nf_mult(w) * «stripArchLogs»(x, w)) = "+
					"nf_volume(K, I) * exp(Σ_{w∈nf_arch(K)} &nf_mult(w) * («stripArchLogs»(x, w) + log(|w(z)|)))",
				By(
					product,
					host,
					invertibleI,
					invertibleJ,
					zInK,
					nonzero,
					At(
						normalizedIdealScale,
						K,
						I,
						J,
						z,
						a.TermAs[Fun[place, Real]]("λw:(complex → complex). «stripArchLogs»(x, w)"))))
			radiusJ := a.Have(
				"the radius of J at x exponentiates to its normalized scale",
				"exp(log(nf_volume(K, J)) + Σ_{j<n} &nf_mult(u(j)) * x(j)) = "+
					"nf_volume(K, J) * exp(Σ_{w∈nf_arch(K)} &nf_mult(w) * «stripArchLogs»(x, w))",
				By(host, invertibleJ, chart, At(chartRadiusExponential, K, n, u, J, x)))
			radiusI := a.Have(
				"and that of I at the translate to its scale there",
				"exp(log(nf_volume(K, I)) + Σ_{j<n} &nf_mult(u(j)) * «principalShift»(x, j)) = "+
					"nf_volume(K, I) * exp(Σ_{w∈nf_arch(K)} &nf_mult(w) * «stripArchLogs»(«principalShift»(x), w))",
				By(
					host,
					invertibleI,
					chart,
					At(chartRadiusExponential, K, n, u, I, a.TermAs[Fun[Nat, Real]]("«principalShift»(x)"))))
			a.Show(
				"so the theta series agree, and so do the radii, exp being one to one",
				By(idealScale, widths, sums, radiusJ, radiusI, real_exp_log.ExpInjective))
		})

		// For J = zI, the integral over the unit strip C of a chart u of an observable h of the theta
		// series and the normalized radius of J is that over the unit strip B of the observable of I.
		// Translating by the logarithms of z keeps the integral over B (ComplexTranslate), and it turns
		// the observable of I at the translate of x into that of J at x (normalizedThetaTranslation). So
		// ∫_B is the integral of the observable of J over the pullback of B, which meets each orbit of
		// the unit shifts once, as B does; C does too, and the observable of J is invariant under the
		// shifts, so its integrals over the pullback and C agree.
		normalizedThetaIntegralComparison := ctx.Lemma(Statement{
			Binders: "∀K:field_ops(complex). " +
				"∀n:num. " +
				"∀u:(num → complex → complex). " +
				"∀I J:set(complex). " +
				"∀B C:set(num → real). " +
				"∀z:complex. " +
				"∀h:(complex → real → complex).",
			Hypotheses: []string{
				"nf_host(K)",
				"«idealInvertible»(I)",
				"«idealInvertible»(J)",
				"nf_unit_strip(K, n, u, nf_units(K), B)",
				"nf_unit_strip(K, n, u, nf_units(K), C)",
				"z ∈ K.carrier",
				"z ≠ &0",
				"J = image(K.mul(z), I)",
				"«stripIntegrable»(«cutObservable»(h, u, C, J))",
				"«stripIntegrable»(«cutObservable»(h, u, B, I))",
			},
			Conclusion: "«stripIntegral»(«cutObservable»(h, u, C, J)) = " +
				"«stripIntegral»(«cutObservable»(h, u, B, I))",
			Abbrev: Abbrev{
				{Name: "pulledBackStrip", Text: "{y:num → real | y ∈ «stripSpace» ∧ «principalShift»(y) ∈ B}"},
				{Name: "normalizedThetaSource", Text: "λx:(num → real). " +
					"    h(nf_theta(K, J, λp:(complex → complex). exp(x(inverse_on({j:num | j < n}, u, p)))), " +
					"        log(nf_volume(K, J)) + Σ_{j<n} &nf_mult(u(j)) * x(j))"},
				{Name: "normalizedThetaTarget", Text: "λx:(num → real). " +
					"    h(nf_theta(K, I, λp:(complex → complex). exp(x(inverse_on({j:num | j < n}, u, p)))), " +
					"        log(nf_volume(K, I)) + Σ_{j<n} &nf_mult(u(j)) * x(j))"},
			},
		}, func(
			a *Argument,
			K *Expr[FieldOps[Complex]],
			n *Expr[Nat],
			u *Arrow2[Nat, Complex, Complex],
			I, J *Expr[Set[Complex]],
			B, C *Expr[Set[Fun[Nat, Real]]],
			z *Expr[Complex],
			h *Arrow2[Complex, Real, Complex],
			host, invertibleI, invertibleJ, stripB, stripC, zInK, nonzero, scaled, integrableC, integrableB Fact,
		) {
			type point = Fun[Nat, Real]
			space := a.TermAs[Set[point]]("«stripSpace»")
			borel := a.TermAs[Set[Set[point]]]("borel_sets(euclidean_topology(n))")
			units := a.TermAs[Set[Complex]]("nf_units(K)")
			shift := a.TermAs[point]("«unitShift»(z)")
			pullback := a.TermAs[Set[point]]("«pulledBackStrip»")
			source := a.TermAs[Fun[point, Complex]]("«normalizedThetaSource»")
			strips := a.Have(
				"u is an archimedean chart, and B and C are Borel sets",
				"nf_arch_chart(K, n, u) ∧ "+
					"B ∈ borel_sets(euclidean_topology(n)) ∧ "+
					"C ∈ borel_sets(euclidean_topology(n))",
				By(
					stripB,
					stripC,
					unit_theorem.NfUnitStripDef.At(K, n, u, units, C),
					unit_theorem.NfUnitStripDef.At(K, n, u, units, B)))
			shiftPadded := a.Have(
				"the logarithms of z form a padded vector",
				"vec⟨n⟩(&0, «unitShift»(z))",
				By(vec_space.VecDef, nat_order.NotLessThan))
			pullbackBorel := a.Have(
				"so the pullback of B by the translation by them is a Borel set",
				"«pulledBackStrip» ∈ borel_sets(euclidean_topology(n))",
				By(shiftPadded, strips, At(euclidean_integral.TranslatePreimagesBorel, n, shift, B)))
			orbitsC := a.Have(
				"each point of ℝⁿ has exactly one unit shift moving it into C",
				Statement{
					Binders:    "∀x:(num → real).",
					Hypotheses: []string{"x ∈ «stripSpace»"},
					Conclusion: "∃d:(num → real). " +
						"    d ∈ «unitShiftRange» ∧ " +
						"    (∀e:(num → real). e ∈ «unitShiftRange» ⇒ («plusShift»(e, x) ∈ C ⇔ e = d))",
				},
				By(host, stripC, At(unit_theorem.UnitStripOrbitRepresentative, K, n, u, C)))
			orbitsB := a.Have(
				"and exactly one moving it into B",
				Statement{
					Binders:    "∀x:(num → real).",
					Hypotheses: []string{"x ∈ «stripSpace»"},
					Conclusion: "∃d:(num → real). " +
						"    d ∈ «unitShiftRange» ∧ " +
						"    (∀e:(num → real). e ∈ «unitShiftRange» ⇒ («plusShift»(e, x) ∈ B ⇔ e = d))",
				},
				By(host, stripB, At(unit_theorem.UnitStripOrbitRepresentative, K, n, u, B)))
			paddedShifts := a.Have(
				"each unit shift is padded",
				"∀d:(num → real). d ∈ «unitShiftRange» ⇒ vec⟨n⟩(&0, d)",
				By(host, strips, At(unit_theorem.UnitLogShiftNegative, K, n, u)))
			orbitsPullback := a.Have(
				"so the pullback of B meets each orbit of the unit shifts exactly once",
				Statement{
					Binders:    "∀x:(num → real).",
					Hypotheses: []string{"x ∈ «stripSpace»"},
					Conclusion: "∃d:(num → real). " +
						"    d ∈ «unitShiftRange» ∧ " +
						"    (∀e:(num → real). e ∈ «unitShiftRange» ⇒ («plusShift»(e, x) ∈ «pulledBackStrip» ⇔ e = d))",
				},
				Derive(func(b *Argument) {
					x := b.FixAs[point]("x")
					xIn := b.Assume()
					points := b.Have(
						"x and the logarithms of z are points of ℝⁿ",
						"vec⟨n⟩(&0, x) ∧ vec⟨n⟩(&0, «unitShift»(z))",
						BySets(xIn, shiftPadded))
					translated := b.Have(
						"so is the translate of x",
						"«principalShift»(x) ∈ «stripSpace»",
						By(points, At(vec_space.VecAdd.Read(real_ring.CommRing), n, x, shift)))
					d, single := b.Obtain(
						"B meets the orbit of the translate at exactly one unit shift d",
						"∃d:(num → real). "+
							"    d ∈ «unitShiftRange» ∧ "+
							"    (∀e:(num → real). e ∈ «unitShiftRange» ⇒ («plusShift»(e, «principalShift»(x)) ∈ B ⇔ e = d))",
						By(translated, orbitsB))
					b.Take(d)
					only := b.Have(
						"x + e lies in the pullback exactly when the translate of x plus e lies in B",
						Statement{
							Binders:    "∀e:(num → real).",
							Hypotheses: []string{"e ∈ «unitShiftRange»"},
							Conclusion: "«plusShift»(e, x) ∈ «pulledBackStrip» ⇔ «plusShift»(e, «principalShift»(x)) ∈ B",
						},
						Derive(func(c *Argument) {
							e := c.FixAs[point]("e")
							eIn := c.Assume()
							padded := c.Have(
								"e is a point of ℝⁿ",
								"vec⟨n⟩(&0, e)",
								By(eIn, paddedShifts))
							moved := c.Have(
								"so is x + e",
								"vec⟨n⟩(&0, «plusShift»(e, x))",
								By(points, padded, At(vec_space.VecAdd.Read(real_ring.CommRing), n, x, e)))
							commuted := c.Have(
								"and the translate of x + e is the translate of x plus e",
								"«principalShift»(«plusShift»(e, x)) = «plusShift»(e, «principalShift»(x))",
								Funext(),
								c.ForEach(func(j *Expr[Nat]) Action { return ByArith(vec_space.VecAddDef) }))
							c.Show(
								"so x + e lies in the pullback exactly when that sum lies in B",
								BySets(Normalized, Broadcast, moved, commuted))
						}))
					b.Show(
						"so d is the one unit shift moving x into the pullback",
						By(single, only))
				}))
			changeOfVariables := a.Have(
				"translating the observable of I keeps it integrable, with the same integral over B",
				"«stripIntegrable»(λx:(num → real). «cutObservable»(h, u, B, I, «principalShift»(x))) ∧ "+
					"«stripIntegral»(λx:(num → real). «cutObservable»(h, u, B, I, «principalShift»(x))) = "+
					"«stripIntegral»(«cutObservable»(h, u, B, I))",
				By(
					shiftPadded,
					integrableB,
					At(
						linear_change.ComplexTranslate,
						n,
						shift,
						a.TermAs[Fun[point, Complex]]("«cutObservable»(h, u, B, I)"))))
			pointwise := a.Have(
				"at each point of ℝⁿ the translated observable of "+
					"I is the observable of J cut to the pullback of B",
				Statement{
					Binders:    "∀x:(num → real).",
					Hypotheses: []string{"x ∈ «stripSpace»"},
					Conclusion: "«cutObservable»(h, u, B, I, «principalShift»(x)) = " +
						"«cutObservable»(h, u, «pulledBackStrip», J, x)",
				},
				Derive(func(b *Argument) {
					x := b.FixAs[point]("x")
					xIn := b.Assume()
					pulled := b.Have(
						"x lies in the pullback of B exactly when its translate lies in B",
						"x ∈ «pulledBackStrip» ⇔ «principalShift»(x) ∈ B",
						BySets(Normalized, Broadcast, xIn))
					transported := b.Have(
						"and the observable of J at x is that of I at the translate of x",
						"«normalizedThetaSource»(x) = «normalizedThetaTarget»(«principalShift»(x))",
						By(
							host,
							invertibleI,
							invertibleJ,
							strips,
							zInK,
							nonzero,
							scaled,
							At(normalizedThetaTranslation, K, n, u, I, J, z, x)))
					b.Show(
						"so the two cut observables agree at x",
						By(pulled, transported))
				}))
			pulledBack := a.Have(
				"so the observable of J cut to the pullback of B is "+
					"integrable, with the integral of the translated observable of I",
				"«stripIntegrable»(«cutObservable»(h, u, «pulledBackStrip», J)) ∧ "+
					"«stripIntegral»(«cutObservable»(h, u, «pulledBackStrip», J)) = "+
					"«stripIntegral»(λx:(num → real). «cutObservable»(h, u, B, I, «principalShift»(x)))",
				By(
					pointwise,
					changeOfVariables,
					product_coordinates.ProductLebesgueMeasureOn.At(n),
					At(
						complex_measure_integral.ComplexIntegrableEqOn.Inst[point](),
						space,
						borel,
						a.TermAs[Fun[Set[point], ExtendedNonnegReal]]("product_lebesgue(n)"),
						a.TermAs[Fun[point, Complex]]("λx:(num → real). «cutObservable»(h, u, B, I, «principalShift»(x))"),
						a.TermAs[Fun[point, Complex]]("«cutObservable»(h, u, «pulledBackStrip», J)"))))
			periodic := a.Have(
				"the observable of J is invariant under the unit shifts",
				Statement{
					Binders:    "∀d x:(num → real).",
					Hypotheses: []string{"d ∈ «unitShiftRange»", "x ∈ «stripSpace»"},
					Conclusion: "«normalizedThetaSource»(«plusShift»(d, x)) = «normalizedThetaSource»(x)",
				},
				Derive(func(b *Argument) {
					d := b.FixAs[point]("d")
					x := b.FixAs[point]("x")
					given := b.Assume()
					b.Show(
						"its theta series and its chart radius are",
						By(given, host, invertibleJ, strips, At(chartPeriodicThetaRadius, K, n, u, J, d, x)))
				}))
			domains := a.Have(
				"C and the pullback of B both meet each orbit once, so the "+
					"invariant observable of J has the same integral over them",
				"«stripIntegral»(«cutObservable»(h, u, C, J)) = "+
					"«stripIntegral»(«cutObservable»(h, u, «pulledBackStrip», J))",
				By(
					host,
					strips,
					pullbackBorel,
					orbitsC,
					orbitsPullback,
					periodic,
					integrableC,
					pulledBack,
					At(equalIntegralsOnOrbitDomains, K, n, u, C, pullback, source)))
			a.Show(
				"and the integral over the pullback is the integral of the observable of I over B",
				By(domains, pulledBack, changeOfVariables))
		})

		// Poisson summation at a point of a chart: the normalized theta term of I at x is its part above
		// radius zero, the reflected term of the trace dual at −x below radius zero, and two zero modes;
		// the dual radius at −x is the opposite of the radius at x, the two scales being reciprocal.
		chartPoissonSplit := ctx.Lemma(Statement{
			Binders: "∀K:field_ops(complex). " +
				"∀n:num. " +
				"∀u:(num → complex → complex). " +
				"∀I:set(complex). " +
				"∀s:complex. " +
				"∀x:(num → real).",
			Hypotheses: []string{"nf_host(K)", "«idealInvertible»(I)", "nf_arch_chart(K, n, u)"},
			Conclusion: "«dualChartRadius»(«negativeVector»(x)) = -«stripChartRadius»(x) ∧ " +
				"«normalizedThetaAtPoint»(I, s, x) = " +
				"«upperRadialWeight»(«stripChartRadius»(x)) * «normalizedThetaAtPoint»(I, s, x) + " +
				"«upperRadialWeight»(-«stripChartRadius»(x)) * " +
				"((nf_theta(K, " +
				"            «dual»(I), " +
				"            λp:(complex → complex). exp(«stripArchLogs»(«negativeVector»(x), p))) - " +
				"        &1) * " +
				"    exp(complex_of_real(«dualChartRadius»(«negativeVector»(x))) * (&1 - s))) + " +
				"(exp(complex_of_real(«negativeHalfLine»(«stripChartRadius»(x))) * (s - &1)) - " +
				"    exp(&«negativeHalfLine»(«stripChartRadius»(x)) * s))",
			Abbrev: Abbrev{
				{Name: "dualChartRadius", Text: "λx:(num → real). " +
					"    log(nf_volume(K, «dual»(I))) + (Σ_{j<n} &nf_mult(u(j)) * x(j))"},
			},
		}, func(
			a *Argument,
			K *Expr[FieldOps[Complex]],
			n *Expr[Nat],
			u *Arrow2[Nat, Complex, Complex],
			I *Expr[Set[Complex]],
			s *Expr[Complex],
			x *Arrow[Nat, Real],
			host, invertible, chart Fact,
		) {
			type place = Fun[Complex, Complex]
			radius := a.TermAs[Real]("«stripChartRadius»(x)")
			dualRadius := a.TermAs[Real]("«dualChartRadius»(«negativeVector»(x))")
			theta := a.TermAs[Complex]("«thetaAtLogs»(λw:(complex → complex). «stripArchLogs»(x, w))")
			dualTheta := a.TermAs[Complex](
				"nf_theta(K, «dual»(I), λp:(complex → complex). exp(«stripArchLogs»(«negativeVector»(x), p)))")
			dualInvertible := a.Have(
				"the trace dual of I is invertible",
				"«idealInvertible»(«dual»(I))",
				By(host, invertible, number_field_lattice.TraceIdealDual.At(K, I)))
			inversion := a.Conjuncts(
				GroupPremises(
					host,
					invertible,
					ThetaInversionAtLogWidths.At(
						K,
						I,
						a.TermAs[Fun[place, Real]]("λw:(complex → complex). «stripArchLogs»(x, w)"))),
				"at the place coordinates of x the scale of I is positive",
				"so is that of its trace dual at those of −x",
				"the two scales are reciprocal",
				"and the theta series of I times its scale is the dual series")
			radii := a.Have(
				"the two scales are the exponentials of the chart radius of I at x and of its trace dual at −x",
				"exp(«stripChartRadius»(x)) = «logscale»(I, λw:(complex → complex). «stripArchLogs»(x, w)) ∧ "+
					"exp(«dualChartRadius»(«negativeVector»(x))) = "+
					"«logscale»(«dual»(I), λw:(complex → complex). «stripArchLogs»(«negativeVector»(x), w))",
				By(
					host,
					invertible,
					chart,
					dualInvertible,
					At(chartRadiusExponential, K, n, u, I, x),
					At(
						chartRadiusExponential,
						K,
						n,
						u,
						a.TermAs[Set[Complex]]("«dual»(I)"),
						a.TermAs[Fun[Nat, Real]]("«negativeVector»(x)"))))
			product := a.Have(
				"so the exponential of the sum of the two radii is one",
				"exp(«stripChartRadius»(x) + «dualChartRadius»(«negativeVector»(x))) = &1",
				By(radii, inversion[2], real_exp_log.ExpAdd.At(radius, dualRadius)))
			opposite := a.Have(
				"and the dual radius at −x is the opposite of the radius at x",
				"«dualChartRadius»(«negativeVector»(x)) = -«stripChartRadius»(x)",
				Derive(func(b *Argument) {
					zero := b.Have(
						"the two radii add to zero, exp being one to one",
						"«stripChartRadius»(x) + «dualChartRadius»(«negativeVector»(x)) = &0",
						By(product, real_exp_log.ExpZero, real_exp_log.ExpInjective))
					b.Show(
						"hence the dual radius is the opposite",
						ByArith(Normalized, zero))
				}))
			a.Show(
				"theta inversion gives the Poisson relation at r, split at radius "+
					"zero into the term of I, the reflected dual term and the zero modes",
				By(radii, inversion[3], opposite, At(halfRadiusPoissonSplit, radius, theta, dualTheta, s)))
		})

		// The constants of the residue are positive: a class section is finite and not empty, the
		// ideal of integers being a unit multiple of one of its members; the roots of unity are
		// finitely many and include 1; and 2 to the degree is positive.
		zetaResidueConstants := ctx.Lemma(Statement{
			Binders:    "∀K:field_ops(complex). ∀T:set(set(complex)).",
			Hypotheses: []string{"nf_host(K)", "nf_class_section(K, T)"},
			Conclusion: "finite(T) ∧ &0 < &card(T) ∧ &0 < &card(nf_roots(K)) ∧ &0 < &2 ^ nf_degree(K)",
		}, func(a *Argument, K *Expr[FieldOps[Complex]], T *Expr[Set[Set[Complex]]], host, section Fact) {
			integers := a.TermAs[Set[Complex]]("nf_integers(K).carrier")
			parts := a.Conjuncts(
				a.Unfolded(section, NfClassSectionDef),
				"T is finite",
				"T consists of invertible ideals",
				"every invertible ideal is a unit multiple of a member of T",
				"of only one member of T")
			finiteT, covers := parts[0], parts[2]
			integersSubring := a.Have(
				"K is a field with its integers a subring",
				"field_on(K) ∧ subring(field_ring(K), nf_integers(K).carrier)",
				By(host, number_field_places.IntegersSubring.At(K)))
			fieldOn := a.Conjuncts(
				integersSubring,
				"K is a field",
				"its integers form a subring")[0]
			oneIn := a.Have(
				"1 lies in K, being its unit",
				"complex_of_real(&1) ∈ K.carrier",
				By(
					Normalized,
					number_field_places.HostOperations.At(K),
					host,
					comm_ring.OneIn.Read(field.RingOn.Read(fieldOn))))
			oneIsRoot := a.Have(
				"1 is a root of unity, its first power being 1",
				"complex_of_real(&1) ∈ nf_roots(K)",
				Derive(func(b *Argument) {
					firstPower := b.Have(
						"the first power of 1 is 1",
						"monoid_pow(complex_mul, &1, &1, 1) = &1",
						ByArith(Normalized, comm_monoid.MonoidPowDef))
					somePower := b.Have(
						"so some positive power of 1 is 1",
						"∃n:num. 0 < n ∧ monoid_pow(complex_mul, &1, &1, n) = &1",
						Derive(func(c *Argument) {
							c.Take(c.TermAs[Nat]("1"))
							c.Show(
								"the first power is one",
								ByArith(Normalized, firstPower))
						}))
					b.Show(
						"so 1, an element of K, is a root of unity",
						BySets(Normalized, somePower, oneIn, unit_theorem.NfRootsDef.At(K)))
				}))
			rootsPositive := a.Have(
				"so the roots of unity, finitely many and not none, have a positive number",
				"&0 < &card(nf_roots(K))",
				Derive(func(b *Argument) {
					nonempty := b.Have(
						"the roots of unity are not none",
						"nf_roots(K) ≠ ∅",
						BySets(oneIsRoot))
					nonzero := b.Have(
						"so their number is not zero",
						"card(nf_roots(K)) ≠ 0",
						By(
							host,
							nonempty,
							unit_theorem.UnitLog.At(K),
							cardinality.CardEqZero.At(b.TermAs[Set[Complex]]("nf_roots(K)"))))
					atLeastOne := b.Have(
						"so there is at least one root",
						"1 ≤ card(nf_roots(K))",
						ByArith(Normalized, nonzero))
					b.Show(
						"hence their number is positive",
						ByArith(Normalized, atLeastOne))
				}))
			powerPositive := a.Have(
				"2 to the degree is positive",
				"&0 < &2 ^ nf_degree(K)",
				ByArith(Normalized, real_pow.PowPos.At(a.TermAs[Real]("&2"), a.TermAs[Nat]("nf_degree(K)"))))
			integersIn := a.Have(
				"the ideal of integers is an invertible ideal",
				"nf_integers(K).carrier ∈ invertible_ideals(field_ring(K), nf_integers(K).carrier)",
				BySets(
					Normalized,
					integersSubring,
					At(fractional_ideal.SubringInvertible.Inst[Complex](), K, integers),
					At(ideal_class_group.InvertibleIdealsDef.Inst[Complex](), a.Term("field_ring(K)"), integers)))
			_, _, multiple := a.Obtain2As[Set[Complex], Complex](
				"so it is a unit multiple of a member I of T",
				"∃I:set(complex). ∃a:complex. "+
					"    I ∈ T ∧ a ∈ field_units(K).carrier ∧ nf_integers(K).carrier = image(K.mul(a), I)",
				By(integersIn, covers),
				Named("I", "a"))
			sectionPositive := a.Have(
				"so T, finite and not empty, has a positive number of members",
				"&0 < &card(T)",
				Derive(func(b *Argument) {
					nonempty := b.Have(
						"T is not empty",
						"T ≠ ∅",
						BySets(multiple))
					nonzero := b.Have(
						"so its number of members is not zero",
						"card(T) ≠ 0",
						By(Normalized, finiteT, nonempty, cardinality.CardEqZero.At(T)))
					atLeastOne := b.Have(
						"so T has at least one member",
						"1 ≤ card(T)",
						ByArith(Normalized, nonzero))
					b.Show(
						"hence the number of members is positive",
						ByArith(Normalized, atLeastOne))
				}))
			a.Show(
				"so all four constants are as claimed",
				By(finiteT, sectionPositive, rootsPositive, powerPositive))
		})

		// The scalar algebra of the regularization: from d·z = n·(f + g + b·p) and c·p = 1, with d, n
		// and b positive, z is n/d·(f + g + b·p), so the coefficient n·b/d is not zero and
		// n·b/d + c·(n/d·f + n/d·g) = c·z.
		complexRegularizationAlgebra := ctx.Lemma(Statement{
			Binders: "∀d n b:real. ∀z f g c p:complex.",
			Hypotheses: []string{
				"&0 < d",
				"&0 < n",
				"&0 < b",
				"&d * z = complex_of_real(n) * (f + g + &b * p)",
				"c * p = &1",
			},
			Conclusion: "complex_inv(&d) * &n * &b ≠ &0 ∧ " +
				"complex_inv(&d) * &n * &b + c * (complex_inv(&d) * &n * f + complex_inv(&d) * &n * g) = c * z",
		}, func(
			a *Argument,
			d, n, b *Expr[Real],
			z, f, g, c, p *Expr[Complex],
			positiveD, positiveN, positiveB, scaled, reciprocal Fact,
		) {
			casts := a.Have(
				"d, n and b are not zero in ℂ",
				"complex_of_real(d) ≠ &0 ∧ complex_of_real(n) ≠ &0 ∧ complex_of_real(b) ≠ &0",
				ByArith(
					positiveD,
					positiveN,
					positiveB,
					complex_field.PartsOfReal.At(d),
					complex_field.PartsOfReal.At(n),
					complex_field.PartsOfReal.At(b),
					complex_field.PartsOfReal.At(a.TermAs[Real]("&0"))))
			inverse := a.Have(
				"1/d inverts d",
				"complex_inv(&d) * &d = &1",
				By(
					casts,
					field.MulLeftInverse.Read(complex_field.Field).At(a.TermAs[Complex]("complex_of_real(d)")),
					complex_field.ComplexFieldOpsDef))
			solved := a.Have(
				"so z = n/d·(f + g + b·p)",
				"z = complex_inv(&d) * &n * (f + g + &b * p)",
				ByArith(Scaled(z, inverse), Scaled(a.TermAs[Complex]("complex_inv(&d)"), scaled)))
			cleared := a.Have(
				"d times the coefficient n·b/d is n·b",
				"complex_of_real(d) * (complex_inv(&d) * &n * &b) = complex_of_real(n) * complex_of_real(b)",
				ByArith(Scaled(a.TermAs[Complex]("complex_of_real(n) * complex_of_real(b)"), inverse)))
			productNonzero := a.Have(
				"n·b is not zero",
				"complex_of_real(n) * complex_of_real(b) ≠ &0",
				ByArith(casts))
			coefficient := a.Have(
				"so the coefficient n·b/d is not zero",
				"complex_inv(&d) * &n * &b ≠ &0",
				ByArith(Normalized, productNonzero, cleared))
			a.Show(
				"and c·z is the coefficient plus c·(n/d·f + n/d·g), c·p being 1",
				ByArith(coefficient, solved, Scaled(a.TermAs[Complex]("complex_inv(&d) * &n * &b"), reciprocal)))
		})

		// The class sum of the integrals of an observable of the theta series and the normalized radius
		// does not depend on the class section and the unit strip of a chart u: a member I of T and a
		// member J of U of one class are unit multiples, I = zJ, so normalizedThetaIntegralComparison gives
		// the same integral over B and over C, and ClassSectionSum sums them.
		classSumsAreIndependentOfStrip := ctx.Lemma(Statement{
			Binders: "∀K:field_ops(complex). " +
				"∀n:num. " +
				"∀u:(num → complex → complex). " +
				"∀B C:set(num → real). " +
				"∀T U:set(set(complex)). " +
				"∀h:(complex → real → complex).",
			Hypotheses: []string{
				"nf_host(K)",
				"nf_class_section(K, T)",
				"nf_class_section(K, U)",
				"nf_unit_strip(K, n, u, nf_units(K), B)",
				"nf_unit_strip(K, n, u, nf_units(K), C)",
				"∀I:set(complex). I ∈ T ⇒ «stripIntegrable»(«cutObservable»(h, u, B, I))",
				"∀I:set(complex). I ∈ U ⇒ «stripIntegrable»(«cutObservable»(h, u, C, I))",
			},
			Conclusion: "module_sum(complex_add, " +
				"    &0, " +
				"    T, " +
				"    λI:set(complex). «stripIntegral»(«cutObservable»(h, u, B, I))) = " +
				"module_sum(complex_add, &0, U, λI:set(complex). «stripIntegral»(«cutObservable»(h, u, C, I)))",
		}, func(
			a *Argument,
			K *Expr[FieldOps[Complex]],
			n *Expr[Nat],
			u *Arrow2[Nat, Complex, Complex],
			B, C *Expr[Set[Fun[Nat, Real]]],
			T, U *Expr[Set[Set[Complex]]],
			h *Arrow2[Complex, Real, Complex],
			host, sectionT, sectionU, stripB, stripC, integrableT, integrableU Fact,
		) {
			integers := a.TermAs[Set[Complex]]("nf_integers(K).carrier")
			integersSubring := a.Have(
				"K is a field with its integers a subring",
				"field_on(K) ∧ subring(field_ring(K), nf_integers(K).carrier)",
				By(host, number_field_places.IntegersSubring.At(K)))
			classwise := a.Have(
				"a member of T and a member of U of one class have the same integral",
				Statement{
					Binders:    "∀I J:set(complex).",
					Hypotheses: []string{"I ∈ T", "J ∈ U", "«idealClass»(I) = «idealClass»(J)"},
					Conclusion: "«stripIntegral»(«cutObservable»(h, u, B, I)) = " +
						"«stripIntegral»(«cutObservable»(h, u, C, J))",
				},
				Derive(func(b *Argument) {
					I := b.FixAs[Set[Complex]]("I")
					J := b.FixAs[Set[Complex]]("J")
					given := b.Assume()
					invertible := b.Have(
						"I and J are invertible",
						"«idealInvertible»(I) ∧ «idealInvertible»(J)",
						By(
							given,
							sectionT,
							sectionU,
							ClassSectionFiniteInvertible.At(K, T),
							ClassSectionFiniteInvertible.At(K, U)))
					z, multiple := b.ObtainAs[Complex](
						"so I is a unit multiple zJ",
						"∃z:complex. z ∈ field_units(K).carrier ∧ I = image(K.mul(z), J)",
						By(given, integersSubring, invertible, IdealClassEqIffUnitMultiple.At(K, integers, J, I)),
						Named("z"))
					inK := b.Have(
						"z is a unit, so a nonzero element of K",
						"z ∈ K.carrier ∧ z ≠ K.zero",
						BySets(multiple))
					nonzero := b.Have(
						"the zero of K being 0",
						"z ∈ K.carrier ∧ z ≠ &0",
						By(Normalized, inK, host, number_field_places.HostOperations.At(K)))
					b.Show(
						"so the integral of I over B is that of J over C",
						By(
							host,
							invertible,
							stripB,
							stripC,
							nonzero,
							multiple,
							given,
							integrableT.At(I),
							integrableU.At(J),
							At(normalizedThetaIntegralComparison, K, n, u, J, I, C, B, z, h)))
				}))
			a.Show(
				"so the two class sums agree",
				By(
					classwise,
					host,
					sectionT,
					sectionU,
					At(
						ClassSectionSum,
						K,
						T,
						U,
						a.TermAs[Fun[Set[Complex], Complex]](
							"λI:set(complex). «stripIntegral»(«cutObservable»(h, u, B, I))"),
						a.TermAs[Fun[Set[Complex], Complex]](
							"λI:set(complex). «stripIntegral»(«cutObservable»(h, u, C, I))"))))
		})

		// A finite complex sum of f + g + p, p a constant, is the sum of f plus the sum of g plus
		// |S|·p: the sum splits over a sum of summands, and a constant summed over S is its |S|-th
		// additive power.
		finiteComplexSumSplit := ctx.Lemma(Statement{
			Binders:    "∀S:set(A). ∀f g:(A → complex). ∀p:complex.",
			Hypotheses: []string{"finite(S)"},
			Conclusion: "module_sum(complex_add, &0, S, λi:A. f(i) + g(i) + p) = " +
				"module_sum(complex_add, &0, S, f) + module_sum(complex_add, &0, S, g) + &card(S) * p",
		}, func(a *Argument, S *Expr[Set[A]], f, g *Arrow[A, Complex], p *Expr[Complex], finiteS Fact) {
			additive := comm_ring.AddMonoidOn.Read(complex_field.CommRingOn)
			fgComplex := a.Have(
				"f and g take complex values",
				"∀i:A. i ∈ S ⇒ f(i) ∈ 𝕌 ∧ g(i) ∈ 𝕌",
				BySets())
			sumFG := a.Have(
				"the sum of f + g is the sum of f plus the sum of g",
				"module_sum(complex_add, &0, S, λi:A. f(i) + g(i)) = "+
					"module_sum(complex_add, &0, S, f) + module_sum(complex_add, &0, S, g)",
				By(finiteS, fgComplex, At(finite_sum.ModuleSumAdd.Read(additive), S, f, g)))
			summandsComplex := a.Have(
				"f + g and the constant p take complex values",
				"∀i:A. i ∈ S ⇒ f(i) + g(i) ∈ 𝕌 ∧ p ∈ 𝕌",
				BySets())
			splitP := a.Have(
				"so the constant p splits off the sum",
				"module_sum(complex_add, &0, S, λi:A. f(i) + g(i) + p) = "+
					"module_sum(complex_add, &0, S, λi:A. f(i) + g(i)) + module_sum(complex_add, &0, S, λi:A. p)",
				By(
					finiteS,
					summandsComplex,
					At(
						finite_sum.ModuleSumAdd.Read(additive),
						S,
						a.TermAs[Fun[A, Complex]]("λi:A. f(i) + g(i)"),
						a.TermAs[Fun[A, Complex]]("λi:A. p"))))
			pComplex := a.Have(
				"p is a complex number",
				"p ∈ 𝕌",
				BySets())
			constant := a.Have(
				"summing p over S gives its |S|-th additive power",
				"module_sum(complex_add, &0, S, λi:A. p) = monoid_pow(complex_add, &0, p, card(S))",
				By(finiteS, pComplex, At(finite_sum.ModuleSumConstant.Read(additive), S, p)))
			multiple := a.Have(
				"which is |S|·p",
				"monoid_pow(complex_add, &0, p, card(S)) = complex_of_real(&card(S)) * p",
				By(At(mellin_integral.ComplexAddPow, a.TermAs[Nat]("card(S)"), p)))
			a.Show(
				"so the sum is the sum of f plus the sum of g plus |S|·p",
				By(constant, sumFG, splitP, multiple))
		})

		// For an invertible ideal I and a unit strip B of a chart u of length k + 1, at re(s) > 1: at each
		// point x the theta integrand of I is its half-weighted tail, the half-weighted tail of the trace
		// dual at −x on the reflected strip, and the two zero modes (chartPoissonSplit); negation carries
		// the dual tail to the reflected one with the same integral, and the zero modes integrate to the
		// pole coefficient times 1/(s − 1) − 1/s (unitStripPoleTerm).
		thetaStripPoissonIntegral := ctx.Lemma(Statement{
			Binders: "∀K:field_ops(complex). " +
				"∀k:num. " +
				"∀u:(num → complex → complex). " +
				"∀I:set(complex). " +
				"∀B:set(num → real). " +
				"∀s:complex.",
			Hypotheses: []string{
				"nf_host(K)",
				"«idealInvertible»(I)",
				"nf_unit_strip(K, suc(k), u, nf_units(K), B)",
				"&1 < re(s)",
				"&0 < Σ_{j<suc(k)} &nf_mult(u(j))",
				"«successorIntegrable»(«halfThetaTailOn»(K, suc(k), u, B, s, I))",
				"«successorIntegrable»( " +
					"    «halfThetaTailOn»(K, suc(k), u, «reflectedSuccessorStrip», &1 - s, «dual»(I)))",
			},
			Conclusion: "«successorIntegrable»(nf_theta_integrand(K, suc(k), u, B, s, I)) ∧ " +
				"«successorIntegral»(nf_theta_integrand(K, suc(k), u, B, s, I)) = " +
				"«successorIntegral»(«halfThetaTailOn»(K, suc(k), u, B, s, I)) + " +
				"«successorIntegral»( " +
				"    «halfThetaTailOn»(K, suc(k), u, «reflectedSuccessorStrip», &1 - s, «dual»(I))) + " +
				"&(«stripPoleCoefficient»(k, u, B)) * (complex_inv(s - &1) - complex_inv(s))",
			Abbrev: Abbrev{
				{Name: "reflectedDualTail", Text: "λx:(num → real). " +
					"    «halfThetaTailOn»(K, suc(k), u, «reflectedSuccessorStrip», &1 - s, «dual»(I), λi:num. -x(i))"},
				{Name: "idealZeroModes", Text: "λx:(num → real). " +
					"    COND(x ∈ B, " +
					"        exp(complex_of_real(«negativeHalfLine»( " +
					"                    log(nf_volume(K, I)) + Σ_{j<suc(k)} &nf_mult(u(j)) * x(j))) * " +
					"            (s - &1)) - " +
					"        exp(complex_of_real(«negativeHalfLine»( " +
					"                    log(nf_volume(K, I)) + Σ_{j<suc(k)} &nf_mult(u(j)) * x(j))) * " +
					"            s), " +
					"        &0)"},
			},
		}, func(
			a *Argument,
			K *Expr[FieldOps[Complex]],
			k *Expr[Nat],
			u *Arrow2[Nat, Complex, Complex],
			I *Expr[Set[Complex]],
			B *Expr[Set[Fun[Nat, Real]]],
			s *Expr[Complex],
			host, invertible, strip, convergent, weightPositive, sourceIntegrable, dualIntegrable Fact,
		) {
			type point = Fun[Nat, Real]
			length := a.TermAs[Nat]("suc(k)")
			space := a.TermAs[Set[point]]("{x:num → real | vec⟨suc(k)⟩(&0, x)}")
			borel := a.TermAs[Set[Set[point]]]("borel_sets(euclidean_topology(suc(k)))")
			lebesgue := a.TermAs[Fun[Set[point], ExtendedNonnegReal]]("product_lebesgue(suc(k))")
			sourceTail := a.TermAs[Fun[point, Complex]]("«halfThetaTailOn»(K, suc(k), u, B, s, I)")
			tails := a.TermAs[Fun[point, Complex]](
				"λx:(num → real). «halfThetaTailOn»(K, suc(k), u, B, s, I, x) + «reflectedDualTail»(x)")
			chart := a.Have(
				"u is an archimedean chart",
				"nf_arch_chart(K, suc(k), u)",
				By(strip, unit_theorem.NfUnitStripDef.At(K, length, u, a.TermAs[Set[Complex]]("nf_units(K)"), B)))
			measure := a.Have(
				"Lebesgue measure is a measure on ℝ^(k+1)",
				"measure_on({x:num → real | vec⟨suc(k)⟩(&0, x)}, "+
					"    borel_sets(euclidean_topology(suc(k))), "+
					"    product_lebesgue(suc(k)))",
				By(product_coordinates.ProductLebesgueMeasureOn.At(length)))
			reflected := a.Have(
				"negation carries the dual tail on the reflected "+
					"strip to the reflected tail, with the same integral",
				"«successorIntegrable»(«reflectedDualTail») ∧ "+
					"«successorIntegral»(«reflectedDualTail») = "+
					"«successorIntegral»( "+
					"    «halfThetaTailOn»(K, suc(k), u, «reflectedSuccessorStrip», &1 - s, «dual»(I)))",
				By(
					dualIntegrable,
					At(
						euclidean_integral.NegationChangeOfVariables,
						length,
						a.TermAs[Fun[point, Complex]](
							"«halfThetaTailOn»(K, suc(k), u, «reflectedSuccessorStrip», &1 - s, «dual»(I))"))))
			halfPlanes := a.Have(
				"s − 1 and s have positive real parts",
				"&0 < re(s - &1) ∧ &0 < re(s)",
				ByArith(
					Normalized,
					convergent,
					complex_field.PartsSub.At(s, a.TermAs[Complex]("complex_of_real(&1)")),
					complex_field.PartsOfReal.At(a.TermAs[Real]("&1"))))
			poles := a.Have(
				"so the zero modes cut to B integrate to the pole coefficient times 1/(s − 1) − 1/s",
				"«successorIntegrable»(«idealZeroModes») ∧ "+
					"«successorIntegral»(«idealZeroModes») = "+
					"&(«stripPoleCoefficient»(k, u, B)) * (complex_inv(s - &1) - complex_inv(s))",
				By(
					host,
					strip,
					weightPositive,
					halfPlanes,
					At(
						unitStripPoleTerm,
						K,
						k,
						u,
						B,
						a.TermAs[Fun[Nat, Real]]("λi:num. &nf_mult(u(i))"),
						a.TermAs[Real]("log(nf_volume(K, I))"),
						a.TermAs[Complex]("s - &1"),
						s)))
			pointwise := a.Have(
				"at each point of ℝ^(k+1) the theta integrand is the "+
					"source tail, the reflected tail and the zero modes",
				Statement{
					Binders:    "∀x:(num → real).",
					Hypotheses: []string{"x ∈ {x:num → real | vec⟨suc(k)⟩(&0, x)}"},
					Conclusion: "nf_theta_integrand(K, suc(k), u, B, s, I, x) = " +
						"«halfThetaTailOn»(K, suc(k), u, B, s, I, x) + «reflectedDualTail»(x) + «idealZeroModes»(x)",
				},
				Derive(func(b *Argument) {
					x := b.FixAs[point]("x")
					inSpace := b.Assume()
					split := b.Simplified(
						GroupPremises(host, invertible, chart, At(chartPoissonSplit, K, length, u, I, s, x)))
					expanded := b.Simplified(
						GroupPremises(host, invertible, At(thetaRadialExponential, K, length, u, B, s, I, x)))
					padded := b.Have(
						"x vanishes from index k + 1 on",
						"vec⟨suc(k)⟩(&0, x)",
						BySets(inSpace))
					negatedZero := b.Have(
						"and so does −x",
						"∀i:num. suc(k) ≤ i ⇒ -x(i) = &0",
						Derive(func(c *Argument) {
							c.FixAs[Nat]("i")
							beyond := c.Assume()
							zero := c.Have(
								"x(i) is 0",
								"x(i) = &0",
								By(beyond, padded, vec_space.VecDef))
							c.Show(
								"so −x(i) is 0",
								ByArith(Normalized, zero))
						}))
					negatedPadded := b.Have(
						"so −x lies in ℝ^(k+1)",
						"vec⟨suc(k)⟩(&0, λi:num. -x(i))",
						By(negatedZero, vec_space.VecDef))
					involution := b.Have(
						"negating twice gives x",
						"(λi:num. -(-x(i))) = x",
						Funext(),
						b.ForEach(func(i *Expr[Nat]) Action { return ByArith(Normalized) }))
					reflectedIn := b.Have(
						"so −x lies in the reflected strip exactly when x lies in B",
						"(λi:num. -x(i)) ∈ «reflectedSuccessorStrip» ⇔ x ∈ B",
						BySets(Normalized, Broadcast, involution, padded, negatedPadded))
					b.Cases(b.Term("x ∈ B"))
					b.When(
						"in B the three pieces are the split of the normalized theta term",
						func(c *Argument, inB Fact) {
							c.Show(
								"the source tail, the reflected tail and the zero modes are all kept",
								ByArith(Normalized, reflectedIn, expanded, inB, split))
						})
					b.Otherwise(
						"outside B every piece vanishes",
						func(c *Argument, outside Fact) {
							c.Show(
								"and so does the theta integrand",
								ByArith(Normalized, outside, reflectedIn, expanded, split))
						})
				}))
			sum := a.Have(
				"so the two tails have an integrable sum, integrating to the sum of their integrals",
				"«successorIntegrable»( "+
					"    λx:(num → real). «halfThetaTailOn»(K, suc(k), u, B, s, I, x) + «reflectedDualTail»(x)) ∧ "+
					"«successorIntegral»( "+
					"    λx:(num → real). «halfThetaTailOn»(K, suc(k), u, B, s, I, x) + «reflectedDualTail»(x)) = "+
					"«successorIntegral»(«halfThetaTailOn»(K, suc(k), u, B, s, I)) + "+
					"«successorIntegral»(«reflectedDualTail»)",
				By(
					sourceIntegrable,
					reflected,
					measure,
					At(
						complex_measure_integral.ComplexIntegralAdd.Inst[point](),
						space,
						borel,
						lebesgue,
						sourceTail,
						a.TermAs[Fun[point, Complex]]("«reflectedDualTail»"))))
			total := a.Have(
				"and adding the zero modes",
				"«successorIntegrable»(λx:(num → real). "+
					"        «halfThetaTailOn»(K, suc(k), u, B, s, I, x) + "+
					"        «reflectedDualTail»(x) + "+
					"        «idealZeroModes»(x)) ∧ "+
					"«successorIntegral»(λx:(num → real). "+
					"        «halfThetaTailOn»(K, suc(k), u, B, s, I, x) + "+
					"        «reflectedDualTail»(x) + "+
					"        «idealZeroModes»(x)) = "+
					"«successorIntegral»( "+
					"    λx:(num → real). «halfThetaTailOn»(K, suc(k), u, B, s, I, x) + «reflectedDualTail»(x)) + "+
					"«successorIntegral»(«idealZeroModes»)",
				By(
					sum,
					poles,
					measure,
					At(
						complex_measure_integral.ComplexIntegralAdd.Inst[point](),
						space,
						borel,
						lebesgue,
						tails,
						a.TermAs[Fun[point, Complex]]("«idealZeroModes»"))))
			agree := a.Have(
				"so the theta integrand, agreeing with the three "+
					"pieces on ℝ^(k+1), is integrable with the same integral",
				"«successorIntegrable»(nf_theta_integrand(K, suc(k), u, B, s, I)) ∧ "+
					"«successorIntegral»(nf_theta_integrand(K, suc(k), u, B, s, I)) = "+
					"«successorIntegral»(λx:(num → real). "+
					"        «halfThetaTailOn»(K, suc(k), u, B, s, I, x) + "+
					"        «reflectedDualTail»(x) + "+
					"        «idealZeroModes»(x))",
				By(
					pointwise,
					total,
					measure,
					At(
						complex_measure_integral.ComplexIntegrableEqOn.Inst[point](),
						space,
						borel,
						lebesgue,
						a.TermAs[Fun[point, Complex]](
							"λx:(num → real). "+
								"    «halfThetaTailOn»(K, suc(k), u, B, s, I, x) + «reflectedDualTail»(x) + «idealZeroModes»(x)"),
						a.TermAs[Fun[point, Complex]]("nf_theta_integrand(K, suc(k), u, B, s, I)"))))
			a.Show(
				"so its integral is the two tails' integrals plus the pole terms",
				By(agree, total, sum, reflected, poles))
		})

		// The Poisson identity summed over a class section T: each member's theta integral is its tail at
		// s, the reflected tail of its trace dual and the pole terms (thetaStripPoissonIntegral). Trace
		// duality is one-to-one on T and its image is a class section, so the reflected tails summed over
		// T are the class sum of the reflected tails over the dual section, which is the class sum of the
		// tails at 1 − s over T (classSumsAreIndependentOfStrip); the pole terms add up |T| times.
		poissonClassSum := ctx.Lemma(Statement{
			Binders: "∀K:field_ops(complex). " +
				"∀k:num. " +
				"∀u:(num → complex → complex). " +
				"∀B:set(num → real). " +
				"∀T:set(set(complex)). " +
				"∀s:complex.",
			Hypotheses: []string{
				"nf_host(K)",
				"nf_class_section(K, T)",
				"nf_unit_strip(K, suc(k), u, nf_units(K), B)",
				"&1 < re(s)",
				"&0 < Σ_{j<suc(k)} &nf_mult(u(j))",
				"∀I:set(complex). I ∈ T ⇒ «successorIntegrable»(«halfThetaTailOn»(K, suc(k), u, B, s, I))",
				"∀I:set(complex). I ∈ T ⇒ «successorIntegrable»(«halfThetaTailOn»(K, suc(k), u, B, &1 - s, I))",
				"∀I:set(complex). " +
					"    I ∈ image(«dual», T) ⇒ " +
					"    «successorIntegrable»(«halfThetaTailOn»(K, suc(k), u, «reflectedSuccessorStrip», &1 - s, I))",
			},
			Conclusion: "(∀I:set(complex). " +
				"    I ∈ T ⇒ «successorIntegrable»(nf_theta_integrand(K, suc(k), u, B, s, I))) ∧ " +
				"module_sum(complex_add, " +
				"    &0, " +
				"    T, " +
				"    λI:set(complex). «successorIntegral»(nf_theta_integrand(K, suc(k), u, B, s, I))) = " +
				"«halfThetaClassSum»(K, suc(k), u, B, T, s) + " +
				"«halfThetaClassSum»(K, suc(k), u, B, T, &1 - s) + " +
				"&(«classPoleCoefficient»(k, u, B, T)) * (complex_inv(s - &1) - complex_inv(s))",
		}, func(
			a *Argument,
			K *Expr[FieldOps[Complex]],
			k *Expr[Nat],
			u *Arrow2[Nat, Complex, Complex],
			B *Expr[Set[Fun[Nat, Real]]],
			T *Expr[Set[Set[Complex]]],
			s *Expr[Complex],
			host, section, strip, convergent, weightPositive, tailsAtS, tailsAtReflection, reflectedStripTails Fact,
		) {
			type ideal = Set[Complex]
			dualSection := a.TermAs[Set[ideal]]("image(«dual», T)")
			thetaIntegral := a.TermAs[Fun[ideal, Complex]](
				"λI:set(complex). «successorIntegral»(nf_theta_integrand(K, suc(k), u, B, s, I))")
			splitIntegral := a.TermAs[Fun[ideal, Complex]](
				"λI:set(complex). " +
					"    «successorIntegral»(«halfThetaTailOn»(K, suc(k), u, B, s, I)) + " +
					"    «successorIntegral»( " +
					"        «halfThetaTailOn»(K, suc(k), u, «reflectedSuccessorStrip», &1 - s, «dual»(I))) + " +
					"    &(«stripPoleCoefficient»(k, u, B)) * (complex_inv(s - &1) - complex_inv(s))")
			reflectedTail := a.TermAs[Fun[ideal, Complex]](
				"λI:set(complex). " +
					"    «successorIntegral»(«halfThetaTailOn»(K, suc(k), u, «reflectedSuccessorStrip», &1 - s, I))")
			sectionParts := a.Conjuncts(
				GroupPremises(section, ClassSectionFiniteInvertible.At(K, T)),
				"T is finite",
				"and its members are invertible")
			finiteT, invertibleT := sectionParts[0], sectionParts[1]
			dualSectionT := a.Have(
				"the trace duals of T form a class section, trace duality being one-to-one on T",
				"nf_class_section(K, image(«dual», T)) ∧ injective_on(T, «dual»)",
				By(host, section, TraceDualClassSection.At(K, T), TraceDualInjectiveOnSection.At(K, T)))
			reflectedStripIsStrip := a.Have(
				"the reflected strip is a unit strip of the same chart",
				"nf_unit_strip(K, suc(k), u, nf_units(K), «reflectedSuccessorStrip»)",
				By(host, strip, unit_theorem.UnitStripReflection.At(K, a.TermAs[Nat]("suc(k)"), u, B)))
			perIdeal := a.Have(
				"the theta integral of each member of T is its tail, "+
					"the reflected tail of its dual and the pole terms",
				Statement{
					Binders:    "∀I:set(complex).",
					Hypotheses: []string{"I ∈ T"},
					Conclusion: "«successorIntegrable»(nf_theta_integrand(K, suc(k), u, B, s, I)) ∧ " +
						"«successorIntegral»(nf_theta_integrand(K, suc(k), u, B, s, I)) = " +
						"«successorIntegral»(«halfThetaTailOn»(K, suc(k), u, B, s, I)) + " +
						"«successorIntegral»( " +
						"    «halfThetaTailOn»(K, suc(k), u, «reflectedSuccessorStrip», &1 - s, «dual»(I))) + " +
						"&(«stripPoleCoefficient»(k, u, B)) * (complex_inv(s - &1) - complex_inv(s))",
				},
				Derive(func(b *Argument) {
					I := b.FixAs[ideal]("I")
					inT := b.Assume()
					b.Show(
						"by the Poisson integral over the strip",
						By(
							host,
							strip,
							convergent,
							weightPositive,
							inT,
							invertibleT,
							tailsAtS,
							reflectedStripTails,
							At(
								set_image.FunInImage.Inst(TypeBinder.BindA[ideal](), TypeBinder.BindB[ideal]()),
								b.TermAs[Fun[ideal, ideal]]("«dual»"),
								T,
								I),
							At(thetaStripPoissonIntegral, K, k, u, I, B, s)))
				}))
			integrableT := a.Have(
				"in particular the theta integrand of each member of T is integrable",
				"∀I:set(complex). I ∈ T ⇒ «successorIntegrable»(nf_theta_integrand(K, suc(k), u, B, s, I))",
				By(perIdeal))
			termwise := a.Have(
				"so the class sum of the theta integrals is the class sum of the three pieces",
				"module_sum(complex_add, "+
					"    &0, "+
					"    T, "+
					"    λI:set(complex). «successorIntegral»(nf_theta_integrand(K, suc(k), u, B, s, I))) = "+
					"module_sum(complex_add, "+
					"    &0, "+
					"    T, "+
					"    λI:set(complex). "+
					"        «successorIntegral»(«halfThetaTailOn»(K, suc(k), u, B, s, I)) + "+
					"        «successorIntegral»( "+
					"            «halfThetaTailOn»(K, suc(k), u, «reflectedSuccessorStrip», &1 - s, «dual»(I))) + "+
					"        &(«stripPoleCoefficient»(k, u, B)) * (complex_inv(s - &1) - complex_inv(s)))",
				By(
					perIdeal,
					At(
						finite_sum.ModuleSumCongruence.Inst(TypeBinder.BindB[Complex](), TypeBinder.BindD[ideal]()),
						a.TermAs[Op[Complex]]("complex_add"),
						a.TermAs[Complex]("complex_of_real(&0)"),
						T,
						thetaIntegral,
						splitIntegral)))
			separated := a.Have(
				"which separates into the class sum of the tails at "+
					"s, that of the reflected tails and |T| pole terms",
				"module_sum(complex_add, "+
					"    &0, "+
					"    T, "+
					"    λI:set(complex). "+
					"        «successorIntegral»(«halfThetaTailOn»(K, suc(k), u, B, s, I)) + "+
					"        «successorIntegral»( "+
					"            «halfThetaTailOn»(K, suc(k), u, «reflectedSuccessorStrip», &1 - s, «dual»(I))) + "+
					"        &(«stripPoleCoefficient»(k, u, B)) * (complex_inv(s - &1) - complex_inv(s))) = "+
					"«halfThetaClassSum»(K, suc(k), u, B, T, s) + "+
					"module_sum(complex_add, "+
					"    &0, "+
					"    T, "+
					"    λI:set(complex). "+
					"        «successorIntegral»( "+
					"            «halfThetaTailOn»(K, suc(k), u, «reflectedSuccessorStrip», &1 - s, «dual»(I)))) + "+
					"&card(T) * (&(«stripPoleCoefficient»(k, u, B)) * (complex_inv(s - &1) - complex_inv(s)))",
				By(
					finiteT,
					At(
						ctx.AtTypeVars(finiteComplexSumSplit, TypeBinder.BindA[ideal]()),
						T,
						a.TermAs[Fun[ideal, Complex]](
							"λI:set(complex). «successorIntegral»(«halfThetaTailOn»(K, suc(k), u, B, s, I))"),
						a.TermAs[Fun[ideal, Complex]](
							"λI:set(complex). "+
								"    «successorIntegral»( "+
								"        «halfThetaTailOn»(K, suc(k), u, «reflectedSuccessorStrip», &1 - s, «dual»(I)))"),
						a.TermAs[Complex]("&(«stripPoleCoefficient»(k, u, B)) * (complex_inv(s - &1) - complex_inv(s))"))))
			reflectedComplex := a.Have(
				"the reflected tails are complex numbers",
				Statement{
					Binders:    "∀I:set(complex).",
					Hypotheses: []string{"I ∈ T"},
					Conclusion: "«successorIntegral»( " +
						"    «halfThetaTailOn»(K, suc(k), u, «reflectedSuccessorStrip», &1 - s, «dual»(I))) ∈ " +
						"𝕌",
				},
				BySets())
			reindexed := a.Have(
				"duality being one-to-one on T, the reflected tails of "+
					"the duals sum to their class sum over the dual section",
				"module_sum(complex_add, "+
					"    &0, "+
					"    T, "+
					"    λI:set(complex). "+
					"        «successorIntegral»( "+
					"            «halfThetaTailOn»(K, suc(k), u, «reflectedSuccessorStrip», &1 - s, «dual»(I)))) = "+
					"«halfThetaClassSum»(K, suc(k), u, «reflectedSuccessorStrip», image(«dual», T), &1 - s)",
				By(
					reflectedComplex,
					finiteT,
					dualSectionT,
					At(
						finite_sum.ModuleSumImage.Read(comm_ring.AddMonoidOn.Read(complex_field.CommRingOn)),
						T,
						a.TermAs[Fun[ideal, ideal]]("«dual»"),
						reflectedTail)))
			transported := a.Have(
				"the class sum of the reflected tails over the dual "+
					"section is the class sum of the tails at 1 − s over T",
				"«halfThetaClassSum»(K, suc(k), u, «reflectedSuccessorStrip», image(«dual», T), &1 - s) = "+
					"«halfThetaClassSum»(K, suc(k), u, B, T, &1 - s)",
				By(
					host,
					dualSectionT,
					section,
					reflectedStripIsStrip,
					strip,
					reflectedStripTails,
					tailsAtReflection,
					At(
						classSumsAreIndependentOfStrip,
						K,
						a.TermAs[Nat]("suc(k)"),
						u,
						a.TermAs[Set[Fun[Nat, Real]]]("«reflectedSuccessorStrip»"),
						B,
						dualSection,
						T,
						a.TermAs[Fun2[Complex, Real, Complex]](
							"λθ:complex. λr:real. «upperRadialWeight»(r) * ((θ - &1) * exp(complex_of_real(r) * (&1 - s)))"))))
			identity := a.Have(
				"so the class sum of the theta integrals is the two class sums of tails and the class pole terms",
				"module_sum(complex_add, "+
					"    &0, "+
					"    T, "+
					"    λI:set(complex). «successorIntegral»(nf_theta_integrand(K, suc(k), u, B, s, I))) = "+
					"«halfThetaClassSum»(K, suc(k), u, B, T, s) + "+
					"«halfThetaClassSum»(K, suc(k), u, B, T, &1 - s) + "+
					"&(«classPoleCoefficient»(k, u, B, T)) * (complex_inv(s - &1) - complex_inv(s))",
				ByArith(Normalized, termwise, separated, reindexed, transported, complex_field.OfRealMul))
			a.Show(
				"which with the integrability of the theta integrands is the claim",
				By(integrableT, identity))
		})

		// For an entire F and a residue r ≠ 0, r + s(s − 1)(F(s) + F(1 − s)) is entire, takes the value r
		// at 1 and at 0, and is symmetric under s ↦ 1 − s, the polynomial s(s − 1) being symmetric and the
		// reflection exchanging the two tails.
		completedReflection := ctx.Lemma(Statement{
			Binders: "∀F:(complex → complex). ∀r:complex.",
			Hypotheses: []string{
				"holomorphic_on(𝕌, F)",
				"r ≠ &0",
			},
			Conclusion: "holomorphic_on(𝕌, «entireCorrection») ∧ " +
				"«entireCorrection»(complex_of_real(&1)) ≠ complex_of_real(&0) ∧ " +
				"«entireCorrection»(complex_of_real(&0)) ≠ complex_of_real(&0) ∧ " +
				"(∀s:complex. «entireCorrection»(s) = «entireCorrection»(&1 - s))",
			Abbrev: Abbrev{
				{Name: "entireCorrection", Text: "λs:complex. r + s * (s - &1) * (F(s) + F(&1 - s))"},
			},
		}, func(a *Argument, F *Arrow[Complex, Complex], r *Expr[Complex], entire, residueNonzero Fact) {
			domain := a.TermAs[Set[Complex]]("𝕌")
			reflection := a.TermAs[Fun[Complex, Complex]]("λs:complex. &1 - s")
			shiftedVariable := a.Have(
				"the variable shifted by one is entire",
				"holomorphic_on(𝕌, λs:complex. s - &1)",
				By(
					complex_derivative.HolomorphicOnId,
					complex_derivative.HolomorphicOnConst,
					complex_derivative.HolomorphicOnSub))
			regularizingPolynomial := a.Have(
				"so is the regularizing polynomial s(s − 1)",
				"holomorphic_on(𝕌, λs:complex. s * (s - &1))",
				By(shiftedVariable, complex_derivative.HolomorphicOnId, complex_derivative.HolomorphicOnMul))
			entireReflection := a.Have(
				"the reflection s ↦ 1 − s is entire",
				"holomorphic_on(𝕌, λs:complex. &1 - s)",
				By(
					complex_derivative.HolomorphicOnConst,
					complex_derivative.HolomorphicOnId,
					complex_derivative.HolomorphicOnSub))
			reflectionMapsPlaneToPlane := a.Have(
				"and maps the plane to itself",
				"∀s:complex. s ∈ 𝕌 ⇒ &1 - s ∈ 𝕌",
				BySets())
			reflectedTailComposition := a.Have(
				"so F after the reflection is entire",
				"holomorphic_on(𝕌, F ∘ λs:complex. &1 - s)",
				By(
					entire,
					entireReflection,
					reflectionMapsPlaneToPlane,
					complex_derivative.HolomorphicOnCompose.At(domain, domain, F, reflection)))
			reflectedTail := a.Have(
				"that is, s ↦ F(1 − s) is entire",
				"holomorphic_on(𝕌, λs:complex. F(&1 - s))",
				By(reflectedTailComposition, functions.ComposeApply))
			tailSum := a.Have(
				"so the two tails have an entire sum",
				"holomorphic_on(𝕌, λs:complex. F(s) + F(&1 - s))",
				By(entire, reflectedTail, complex_derivative.HolomorphicOnAdd))
			regularizedTailSum := a.Have(
				"and so has its product with the polynomial",
				"holomorphic_on(𝕌, λs:complex. s * (s - &1) * (F(s) + F(&1 - s)))",
				By(regularizingPolynomial, tailSum, complex_derivative.HolomorphicOnMul))
			a.Show(
				"the regularization is entire, equals r at 1 and at 0, and is symmetric",
				SplitConjAll(
					Case(
						"adding the constant residue keeps it entire",
						By(regularizedTailSum, complex_derivative.HolomorphicOnConst, complex_derivative.HolomorphicOnAdd)),
					Case(
						"at 1 the polynomial vanishes, leaving the nonzero residue",
						ByArith(residueNonzero)),
					Case(
						"and so it does at 0",
						ByArith(residueNonzero)),
					Case(
						"the reflection keeps the polynomial and exchanges the two tails",
						Derive(func(b *Argument) {
							b.FixAs[Complex]("s")
							involution := b.Have(
								"the reflection is an involution",
								"&1 - (&1 - s) = s",
								ByArith())
							b.Show(
								"so the regularization takes one value at s and at 1 − s",
								ByArith(involution))
						})),
				))
		})

		return ctx.Theorem(headline, func(a *Argument, K *Expr[FieldOps[Complex]], host Fact) {
			F, r, regularized := a.Obtain2As[Fun[Complex, Complex], Complex](
				"an entire F and a nonzero r regularize the completed series on the half-plane of convergence",
				"∃F:(complex → complex). ∃r:complex. "+
					"    holomorphic_on(𝕌, F) ∧ "+
					"    r ≠ &0 ∧ "+
					"    (∀s:complex. "+
					"        &1 < re(s) ⇒ "+
					"        r + s * (s - &1) * (F(s) + F(&1 - s)) = "+
					"        s * (s - &1) * nf_completion_factor(K, s) * nf_dirichlet(K, s))",
				Derive(func(b *Argument) {
					units := b.TermAs[Set[Complex]]("nf_units(K)")
					two := b.Have(
						"2 lies in the half-plane of convergence",
						"&1 < re(complex_of_real(&2))",
						ByArith(complex_field.PartsOfReal.At(b.TermAs[Real]("&2"))))
					atTwo := b.Conjuncts(
						GroupPremises(host, two, ZetaUnfold.At(K, b.TermAs[Complex]("complex_of_real(&2)"))),
						"unfolding zeta at 2: the Dirichlet series converges there",
						"it is a sum over the ideal orbits",
						"there is a class section and a unit strip",
						"and on every class section and unit strip the seed integrands are integrable")
					n, u, B, T, chosen := b.Unpack4As[Nat, Fun2[Nat, Complex, Complex], Set[Fun[Nat, Real]], Set[Set[Complex]]](
						atTwo[2], "n", "u", "B", "T")
					chosenParts := b.Conjuncts(
						chosen,
						"T is a class section",
						"and B is a unit strip of the chart u of length n")
					section, stripN := chosenParts[0], chosenParts[1]
					chartN := b.Have(
						"u is an archimedean chart",
						"nf_arch_chart(K, n, u)",
						By(stripN, unit_theorem.NfUnitStripDef.At(K, n, u, units, B)))
					positive := b.Conjuncts(
						GroupPremises(host, chartN, unit_theorem.ArchChartPositive.At(K, n, u)),
						"so n is positive",
						"and so is the total place weight")
					k, nSucc := b.ObtainAs[Nat](
						"so n is k + 1 for some k",
						"∃k:num. n = suc(k)",
						Derive(func(c *Argument) {
							c.Take(c.TermAs[Nat]("n - 1"))
							c.Show(
								"n being positive",
								ByArith(positive[0]))
						}),
						Named("k"))
					size := b.TermAs[Nat]("suc(k)")
					strip := b.Have(
						"B is a unit strip of the chart u of length k + 1",
						"nf_unit_strip(K, suc(k), u, nf_units(K), B)",
						By(Normalized, nSucc, stripN))
					weightPositive := b.Have(
						"with positive total weight",
						"&0 < Σ_{j<suc(k)} &nf_mult(u(j))",
						By(nSucc, positive[1]))
					reflectedStrip := b.Have(
						"negation sends B to a unit strip of the same chart",
						"nf_unit_strip(K, suc(k), u, nf_units(K), «reflectedSuccessorStrip»)",
						By(host, strip, unit_theorem.UnitStripReflection.At(K, size, u, B)))

					// The residue: the pole coefficient of the strip summed over the classes is positive, so
					// scaled by 2 to the degree over the number of roots of unity it is not zero.
					transverse := b.Have(
						"the transverse section of B has positive measure",
						"&0 < «transverseMeasure»(k, B)",
						By(host, strip, unit_theorem.UnitStripTransverseSection.At(K, k, u, B)))
					constants := b.Have(
						"T is finite, and the class count, the number of roots of unity and 2 to the degree are positive",
						"finite(T) ∧ &0 < &card(T) ∧ &0 < &card(nf_roots(K)) ∧ &0 < &2 ^ nf_degree(K)",
						By(host, section, At(zetaResidueConstants, K, T)))
					classCoefficient := b.Have(
						"so the class pole coefficient, |T| times that measure over the total weight, is positive",
						"&0 < «classPoleCoefficient»(k, u, B, T)",
						ByArith(transverse, weightPositive, constants))
					scaleReal := b.Have(
						"the completion scale is the real ratio of 2 to the degree to the number of roots of unity",
						"«completionScale»(K) = &(&2 ^ nf_degree(K) / &card(nf_roots(K)))",
						ByArith(
							Normalized,
							complex_field.OfRealDiv.At(
								b.TermAs[Real]("&2 ^ nf_degree(K)"),
								b.TermAs[Real]("&card(nf_roots(K))"))))
					ratio := b.TermAs[Real]("&2 ^ nf_degree(K) / &card(nf_roots(K))")
					classPole := b.TermAs[Real]("«classPoleCoefficient»(k, u, B, T)")
					residueNonzero := b.Have(
						"so the residue, that ratio of positive numbers times "+
							"the positive class pole coefficient, is not zero",
						"«completionScale»(K) * &(«classPoleCoefficient»(k, u, B, T)) ≠ &0",
						ByArith(
							constants,
							classCoefficient,
							scaleReal,
							complex_field.OfRealMul.At(ratio, classPole),
							complex_field.OfRealInjective.At(
								b.TermAs[Real]("&2 ^ nf_degree(K) / &card(nf_roots(K)) * «classPoleCoefficient»(k, u, B, T)"),
								b.TermAs[Real]("&0"))))

					// The tails: the seed integrands at 2 being integrable on B for every class section, the
					// theta amplitudes of the members of T and of its trace-dual section are measurable, so
					// their half-weighted tails are integrable with entire integrals, on B and on the reflected
					// strip, and so is the scaled class sum of the tails.
					dualSection := b.Have(
						"the trace duals of T form a class section",
						"nf_class_section(K, image(«dual», T))",
						By(host, section, TraceDualClassSection.At(K, T)))
					amplitudes := b.Have(
						"a member of a class section is invertible, and its theta amplitude is measurable",
						Statement{
							Binders:    "∀P:set(set(complex)). ∀I:set(complex).",
							Hypotheses: []string{"nf_class_section(K, P)", "I ∈ P"},
							Conclusion: "«idealInvertible»(I) ∧ " +
								"complex_measurable({x:num → real | vec⟨suc(k)⟩(&0, x)}, " +
								"    borel_sets(euclidean_topology(suc(k))), " +
								"    λx:(num → real). " +
								"        nf_theta(K, " +
								"            I, " +
								"            λp:(complex → complex). exp(x(inverse_on({j:num | j < suc(k)}, u, p)))) - " +
								"        &1)",
						},
						Derive(func(c *Argument) {
							P := c.FixAs[Set[Set[Complex]]]("P")
							I := c.FixAs[Set[Complex]]("I")
							given := c.Assume()
							type point = Fun[Nat, Real]
							seedMeasurable := c.Have(
								"its seed integrand at 2 on B, being integrable, is measurable",
								"complex_measurable({x:num → real | vec⟨suc(k)⟩(&0, x)}, "+
									"    borel_sets(euclidean_topology(suc(k))), "+
									"    λx:(num → real). nf_theta_integrand(K, suc(k), u, B, &2, I, x))",
								By(
									given,
									strip,
									atTwo[3].At(size, u, B, P),
									At(
										complex_measure_integral.ComplexIntegrableDef.Inst[point](),
										c.TermAs[Set[point]]("{x:num → real | vec⟨suc(k)⟩(&0, x)}"),
										c.TermAs[Set[Set[point]]]("borel_sets(euclidean_topology(suc(k)))"),
										c.TermAs[Fun[Set[point], ExtendedNonnegReal]]("product_lebesgue(suc(k))"),
										c.TermAs[Fun[point, Complex]](
											"λx:(num → real). nf_theta_integrand(K, suc(k), u, B, &2, I, x)"))))
							c.Show(
								"I is invertible, as a member of a class section, and so its amplitude is measurable",
								By(
									host,
									given,
									ClassSectionFiniteInvertible.At(K, P),
									strip,
									seedMeasurable,
									At(globalThetaAmplitudeFromSeed, K, size, u, B, I)))
						}))
					tailsOnB := b.Have(
						"so the tail on B of a member of T is integrable at every s, with an entire integral",
						Statement{
							Binders:    "∀I:set(complex).",
							Hypotheses: []string{"I ∈ T"},
							Conclusion: "(∀s:complex. «successorIntegrable»(«halfThetaTailOn»(K, suc(k), u, B, s, I))) ∧ " +
								"holomorphic_on(𝕌, λs:complex. «successorIntegral»(«halfThetaTailOn»(K, suc(k), u, B, s, I)))",
						},
						Derive(func(c *Argument) {
							I := c.FixAs[Set[Complex]]("I")
							inT := c.Assume()
							c.Show(
								"its amplitude being measurable",
								By(host, section, inT, strip, amplitudes.At(T, I), At(entireThetaTail, K, size, u, B, I)))
						}))
					tailsOnReflected := b.Have(
						"and so is the tail on the reflected strip of a member of the dual section",
						Statement{
							Binders:    "∀I:set(complex).",
							Hypotheses: []string{"I ∈ image(«dual», T)"},
							Conclusion: "(∀s:complex. " +
								"    «successorIntegrable»(«halfThetaTailOn»(K, suc(k), u, «reflectedSuccessorStrip», s, I))) ∧ " +
								"holomorphic_on(𝕌, " +
								"    λs:complex. " +
								"        «successorIntegral»(«halfThetaTailOn»(K, suc(k), u, «reflectedSuccessorStrip», s, I)))",
						},
						Derive(func(c *Argument) {
							I := c.FixAs[Set[Complex]]("I")
							inDual := c.Assume()
							c.Show(
								"its amplitude being measurable",
								By(
									host,
									dualSection,
									inDual,
									reflectedStrip,
									amplitudes.At(c.TermAs[Set[Set[Complex]]]("image(«dual», T)"), I),
									At(
										entireThetaTail,
										K,
										size,
										u,
										c.TermAs[Set[Fun[Nat, Real]]]("«reflectedSuccessorStrip»"),
										I)))
						}))
					classTailsEntire := b.Have(
						"so the tail on B of each member of T is entire",
						Statement{
							Binders:    "∀I:set(complex).",
							Hypotheses: []string{"I ∈ T"},
							Conclusion: "holomorphic_on(𝕌, " +
								"    λs:complex. «successorIntegral»(«halfThetaTailOn»(K, suc(k), u, B, s, I)))",
						},
						By(tailsOnB))
					classTails := b.TermAs[Fun2[Set[Complex], Complex, Complex]](
						"λI:set(complex). λs:complex. «successorIntegral»(«halfThetaTailOn»(K, suc(k), u, B, s, I))")
					finiteSumEntire := b.Have(
						"and so is their finite sum over T",
						"holomorphic_on(𝕌, "+
							"    λs:complex. Σ_{I∈T} «successorIntegral»(«halfThetaTailOn»(K, suc(k), u, B, s, I)))",
						By(
							classTailsEntire,
							constants,
							At(
								complex_derivative.HolomorphicOnSum.Inst[Set[Complex]](),
								b.TermAs[Set[Complex]]("𝕌"),
								T,
								classTails)))
					classSumIsFiniteSum := b.Have(
						"which is the class sum of the tails",
						"(λs:complex. «halfThetaClassSum»(K, suc(k), u, B, T, s)) = "+
							"(λs:complex. Σ_{I∈T} «successorIntegral»(«halfThetaTailOn»(K, suc(k), u, B, s, I)))",
						Funext(),
						Derive(func(c *Argument) {
							c.FixAs[Complex]("s")
							c.Show(
								"the class sum over the finite T is the iterated sum",
								By(
									constants,
									At(
										finite_sum.ModuleSumIteratedOp.Read(comm_ring.AddMonoid.Read(complex_field.CommRing)),
										T,
										c.TermAs[Fun[Set[Complex], Complex]](
											"λI:set(complex). «successorIntegral»(«halfThetaTailOn»(K, suc(k), u, B, s, I))"))))
						}))
					classSumEntire := b.Have(
						"so the class sum of the tails is entire",
						"holomorphic_on(𝕌, λs:complex. «halfThetaClassSum»(K, suc(k), u, B, T, s))",
						By(classSumIsFiniteSum, finiteSumEntire))
					scaledEntire := b.Have(
						"and so is its multiple by the completion scale",
						"holomorphic_on(𝕌, λs:complex. «completionScale»(K) * «halfThetaClassSum»(K, suc(k), u, B, T, s))",
						By(
							classSumEntire,
							complex_derivative.HolomorphicOnConst.At(
								b.TermAs[Set[Complex]]("𝕌"),
								b.TermAs[Complex]("«completionScale»(K)")),
							complex_derivative.HolomorphicOnMul.At(
								b.TermAs[Set[Complex]]("𝕌"),
								b.TermAs[Fun[Complex, Complex]]("λs:complex. «completionScale»(K)"),
								b.TermAs[Fun[Complex, Complex]]("λs:complex. «halfThetaClassSum»(K, suc(k), u, B, T, s)"))))

					// The identity: on the half-plane of convergence, unfolding on B and T and Poisson
					// summation over T express the completed series by the two class sums of tails and the
					// pole terms, which s(s − 1) clears to the residue.
					agreement := b.Have(
						"on the half-plane of convergence the regularization is s(s − 1) times the completed series",
						Statement{
							Binders:    "∀s:complex.",
							Hypotheses: []string{"&1 < re(s)"},
							Conclusion: "«completionScale»(K) * &(«classPoleCoefficient»(k, u, B, T)) + " +
								"s * " +
								"(s - &1) * " +
								"(«completionScale»(K) * «halfThetaClassSum»(K, suc(k), u, B, T, s) + " +
								"    «completionScale»(K) * «halfThetaClassSum»(K, suc(k), u, B, T, &1 - s)) = " +
								"s * (s - &1) * nf_completion_factor(K, s) * nf_dirichlet(K, s)",
						},
						Derive(func(c *Argument) {
							s := c.FixAs[Complex]("s")
							convergent := c.Assume()
							classSum := c.Have(
								"Poisson summation over T: the class sum of the theta integrals "+
									"is the two class sums of tails and the class pole terms",
								"(∀I:set(complex). I ∈ T ⇒ «successorIntegrable»(nf_theta_integrand(K, suc(k), u, B, s, I))) ∧ "+
									"module_sum(complex_add, "+
									"    &0, "+
									"    T, "+
									"    λI:set(complex). «successorIntegral»(nf_theta_integrand(K, suc(k), u, B, s, I))) = "+
									"«halfThetaClassSum»(K, suc(k), u, B, T, s) + "+
									"«halfThetaClassSum»(K, suc(k), u, B, T, &1 - s) + "+
									"&(«classPoleCoefficient»(k, u, B, T)) * (complex_inv(s - &1) - complex_inv(s))",
								By(
									host,
									section,
									strip,
									convergent,
									weightPositive,
									tailsOnB,
									tailsOnReflected,
									At(poissonClassSum, K, k, u, B, T, s)))
							unfolding := c.Conjuncts(
								GroupPremises(host, convergent, ZetaUnfold.At(K, s)),
								"unfolding zeta at s: the Dirichlet series converges there",
								"it is a sum over the ideal orbits",
								"there is a class section and a unit strip",
								"and on every class section and unit strip the "+
									"completed series is the class sum of the seed integrals")
							unfolded := c.Have(
								"so on B and T: |roots| times the completed series is 2 "+
									"to the degree times the class sum of the theta integrals",
								"&card(nf_roots(K)) * (nf_completion_factor(K, s) * nf_dirichlet(K, s)) = "+
									"&(&2 ^ nf_degree(K)) * "+
									"module_sum(complex_add, "+
									"    &0, "+
									"    T, "+
									"    λI:set(complex). «successorIntegral»(nf_theta_integrand(K, suc(k), u, B, s, I)))",
								ByArith(Normalized, GroupPremises(section, strip, unfolding[3].At(size, u, B, T))))
							decomposition := c.Have(
								"so the completed series is expressed by the tails and the pole terms",
								"&card(nf_roots(K)) * (nf_completion_factor(K, s) * nf_dirichlet(K, s)) = "+
									"&(&2 ^ nf_degree(K)) * "+
									"(«halfThetaClassSum»(K, suc(k), u, B, T, s) + "+
									"    «halfThetaClassSum»(K, suc(k), u, B, T, &1 - s) + "+
									"    &(«classPoleCoefficient»(k, u, B, T)) * (complex_inv(s - &1) - complex_inv(s)))",
								By(unfolded, classSum))
							halfPlanes := c.Have(
								"s and s − 1 have positive real parts",
								"&0 < re(s - &1) ∧ &0 < re(s)",
								ByArith(
									Normalized,
									convergent,
									complex_field.PartsSub.At(s, c.TermAs[Complex]("complex_of_real(&1)")),
									complex_field.PartsOfReal.At(c.TermAs[Real]("&1"))))
							nonzero := c.Have(
								"so neither is zero",
								"s ≠ &0 ∧ s - &1 ≠ &0",
								ByArith(Normalized, halfPlanes, complex_field.PartsOfReal.At(c.TermAs[Real]("&0"))))
							poleCancels := c.Have(
								"and s(s − 1) clears the difference of the two pole terms to 1",
								"s * (s - &1) * (complex_inv(s - &1) - complex_inv(s)) = &1",
								ByArith(nonzero))
							cleared := c.Have(
								"so the regularization is s(s − 1) times the completed series",
								"«completionScale»(K) * &(«classPoleCoefficient»(k, u, B, T)) + "+
									"s * "+
									"(s - &1) * "+
									"(«completionScale»(K) * «halfThetaClassSum»(K, suc(k), u, B, T, s) + "+
									"    «completionScale»(K) * «halfThetaClassSum»(K, suc(k), u, B, T, &1 - s)) = "+
									"s * (s - &1) * (nf_completion_factor(K, s) * nf_dirichlet(K, s))",
								By(
									constants,
									classCoefficient,
									decomposition,
									poleCancels,
									At(
										complexRegularizationAlgebra,
										c.TermAs[Real]("&card(nf_roots(K))"),
										c.TermAs[Real]("&2 ^ nf_degree(K)"),
										c.TermAs[Real]("«classPoleCoefficient»(k, u, B, T)"),
										c.TermAs[Complex]("nf_completion_factor(K, s) * nf_dirichlet(K, s)"),
										c.TermAs[Complex]("«halfThetaClassSum»(K, suc(k), u, B, T, s)"),
										c.TermAs[Complex]("«halfThetaClassSum»(K, suc(k), u, B, T, &1 - s)"),
										c.TermAs[Complex]("s * (s - &1)"),
										c.TermAs[Complex]("complex_inv(s - &1) - complex_inv(s)"))))
							c.Show(
								"as claimed",
								ByArith(Normalized, cleared))
						}))
					b.Take(b.TermAs[Fun[Complex, Complex]](
						"λs:complex. «completionScale»(K) * «halfThetaClassSum»(K, suc(k), u, B, T, s)"))
					b.Take(b.TermAs[Complex]("«completionScale»(K) * &(«classPoleCoefficient»(k, u, B, T))"))
					b.Show(
						"so the scaled class sum of the tails and the scaled class pole coefficient serve",
						By(residueNonzero, agreement, scaledEntire))
				}),
				Named("F", "r"))
			a.Take(a.TermAs[Fun[Complex, Complex]]("λs:complex. r + s * (s - &1) * (F(s) + F(&1 - s))"))
			a.Show(
				"its regularization is entire, nonzero at 0 and 1, symmetric, "+
					"and s(s − 1) times the completed series for re(s) > 1",
				By(regularized, At(completedReflection, F, r)))
		})
	}),
})}
