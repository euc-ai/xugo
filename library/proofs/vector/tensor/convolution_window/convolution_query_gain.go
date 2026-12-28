// convolution_query_gain.go — the query gain of a convolution window at a
// fixed grid: beyond a threshold on the scale index, at every system with
// the levels of the scores, the cost of the output queries of the block
// exceeds the gain of the window up to the allowed error along the filter.

package convolution_window

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/real/real_order_field"
	"github.com/euc-ai/xugo/library/proofs/real/real_order_ring"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_window"
	"github.com/euc-ai/xugo/library/registry"
)

// QueryGain — at a fixed grid the output queries of a block cost
// at least the window gain: for two sectors, a positive height, k inputs
// on each sector, an admissible grid, a positive scale and a positive
// error a, there is a threshold B such that at every scale index b at
// least B, every local limit system S at the scale κ / b and all levels
// U, W of the scores of the grid, the gain of the window is at most the
// cost of the output queries of the block plus a, on a large set of
// indices of S. The power correction of the rows and the span constant of
// the monomial actions are fixed first; the degree density of the blocks
// then fixes the threshold, and at an index where the window data, the
// levels, the density and the compensated actions hold at once, the
// multidegree block of a large number of copies attains the gain through
// its restriction, whose price the block prices bound, and the block
// limit passes the bound to the value of the attached list.
var QueryGain = queryGainThm{family.Add(registry.ProofEntry{
	Name: "QueryGain",
	Key:  "prop_796e9a7d2208ff1f",
	Build: family.Theorem(Statement{
		Binders: "∀H:(site_tensor(complex, num → real) → real). " +
			"∀p:num. " +
			"∀κ:real. " +
			"∀I₁ I₂:prod(real, real). " +
			"∀h:real. " +
			"∀k:num. " +
			"∀g ρ:real. " +
			"∀m s:num. " +
			"∀a:real.",
		Hypotheses: []string{
			"&0 < κ",
			"two_sectors(I₁, I₂)",
			"&0 < h",
			"0 < k",
			"conv_grid(h, g, ρ, m, s)",
			"&0 < a",
		},
		Conclusion: "∃B:num. ∀b:num. ∀S:window_system(D). ∀U W:(num → D → rational_function(complex)). " +
			"    0 < b ∧ " +
			"    B ≤ b ∧ " +
			"    local_limit_system(H, p, κ / &b, S) ∧ " +
			"    window_levels(S, U, W, conv_scores(g, ρ, m), b, h, m, ρ, s) ⇒ " +
			"    ultra_below(S.filter, λz:D. «gain», λz:D. «cost»(S, U, W, z) + a)",
		Abbrev: Abbrev{
			// The mean number of distinct letters a convolution coefficient reads,
			// and the gain of the window over the s lines of the grid.
			{Name: "mean", Text: "&k * (&1 - &binomial(2 * k, k) / &4 ^ k)"},
			{Name: "gain", Text: "&2 * " +
				"min(sector_width(I₁, {depth_site(&1)}), sector_width(I₂, {depth_site(&1)})) * " +
				"h * " +
				"«mean» * " +
				"Σ_{j<s} &(m + j) * " +
				"ρ * " +
				"(&1 / (&(m + j) * ρ) - &1 / (&(m + (j + 1)) * ρ))"},
			// The cost of the output queries of the block z of a system S with
			// the levels U, W.
			{Name: "cost", Text: "λS:window_system(D). λU W:(num → D → rational_function(complex)). λz:D. " +
				"    probe_list_cost(window_field(S, z), " +
				"        window_price(S, z), " +
				"        conv_inputs(S, z, U, I₁, I₂, k, s, g), " +
				"        λr:num. conv_query(S, z, W, I₁, I₂, s, g, r), " +
				"        λr:num. λy:(num → num). conv_coeff(S.ring(z), k, div(r, s), y), " +
				"        conv_output_count(k, s))"},
			// The data of one block z of the chosen system S with the levels U,
			// W at the scale index b: its output list, the power queries of the
			// ratios, the block of n copies with the degrees d, its backed tensor
			// and the copies of the attached list.
			{Name: "outputs", Text: "λz:D. " +
				"    probe_list_attach(window_field(S, z), " +
				"        conv_inputs(S, z, U, I₁, I₂, k, s, g), " +
				"        λr:num. conv_query(S, z, W, I₁, I₂, s, g, r), " +
				"        λr:num. λy:(num → num). conv_coeff(S.ring(z), k, div(r, s), y), " +
				"        conv_output_count(k, s))"},
			{Name: "ratioQuery", Text: "λz:D. λr:num. " +
				"    power_query(window_field(S, z), " +
				"        window_group(S, z), " +
				"        conv_sector(k, I₁, I₂, div(r, s)), " +
				"        λx:num. window_field(S, z).zero, " +
				"        window_field(S, z).mul(W(rem(r, s), z), window_field(S, z).inv(U(rem(r, s), z))), " +
				"        S.modulus(z), " +
				"        depth_site(&0), " +
				"        conv_depth(g, rem(r, s)))"},
			{Name: "block", Text: "λz:D. λn:num. λd:(num → num → num). " +
				"    multidegree_block(window_field(S, z), " +
				"        cone_copies(window_field(S, z), conv_inputs(S, z, U, I₁, I₂, k, s, g), n), " +
				"        λq:num. {c * conv_leg_count(k, s) + 2 * k + 3 * q + 1 | c:num | c < n}, " +
				"        λq:num. d(div(q, s + 1), rem(q, s + 1)), " +
				"        conv_query_count(k, s))"},
			{Name: "backed", Text: "λz:D. λn:num. λd:(num → num → num). λl:num. λr:real. " +
				"    cone_backed(window_field(S, z), cone_truncate(window_field(S, z), l, «block»(z, n, d)), r)"},
			{Name: "copies", Text: "λz:D. λn:num. " +
				"    cone_copies(window_field(S, z), conv_attached(S, z, U, W, I₁, I₂, k, s, g), n)"},
			// The degree density of the input u on the line j: the capacity of
			// the momenta of its sector at which the line is the highest and
			// positive.
			{Name: "capacity", Text: "λu:num. λj:num. " +
				"    capacity_integral(conv_sector(k, I₁, I₂, u), " +
				"        λξ:(num → real). " +
				"            COND(conv_scores(g, ρ, m, j) / (&2 * &b) < &(j + 1) * g * ξ(1) ∧ " +
				"                (∀q:num. " +
				"                    q < s + 1 ∧ q ≠ j ⇒ " +
				"                    &(q + 1) * g * ξ(1) - conv_scores(g, ρ, m, q) / (&2 * &b) < " +
				"                    &(j + 1) * g * ξ(1) - conv_scores(g, ρ, m, j) / (&2 * &b)), " +
				"                &1 / ξ(1), " +
				"                &0))"},
			// What holds at a good index: the window data and the levels of the
			// block, the contexts of its lists, the admissible ratio queries with
			// their seed values inside the error, the number field with its
			// local point and a root of the prime.
			{Name: "admissible", Text: "λz:D. " +
				"    window_block_on(S, z) ∧ " +
				"    block_levels(S, z, U, W, k, s, m, g, ρ, h, b) ∧ " +
				"    cone_context_on(window_field(S, z), " +
				"        window_valuation(S, z), " +
				"        conv_inputs(S, z, U, I₁, I₂, k, s, g)) ∧ " +
				"    cone_context_on(window_field(S, z), window_valuation(S, z), «outputs»(z)) ∧ " +
				"    cone_context_on(window_field(S, z), " +
				"        window_valuation(S, z), " +
				"        conv_attached(S, z, U, W, I₁, I₂, k, s, g)) ∧ " +
				"    S.ring(z).zero ∈ window_group(S, z).carrier ∧ " +
				"    (∀r:num. " +
				"        r < 2 * k * s ⇒ " +
				"        probe_on(window_field(S, z), " +
				"            window_valuation(S, z), " +
				"            window_group(S, z), " +
				"            conv_sector(k, I₁, I₂, div(r, s)), " +
				"            «ratioQuery»(z, r))) ∧ " +
				"    (Σ_{r<conv_output_count(k, s)} probe_seed_value(window_field(S, z), window_price(S, z), conv_query(S, z, W, I₁, I₂, s, g, r)) + " +
				"        Σ_{r<2 * k * s} probe_seed_value(window_field(S, z), window_price(S, z), «ratioQuery»(z, r)) ≤ " +
				"        a / &4) ∧ " +
				"    nf_host(S.base(z)) ∧ " +
				"    S.point(z) ∈ price_system(H, κ / &b, p) ∧ " +
				"    (∃π:complex. π ∈ S.base(z).carrier ∧ monoid_pow(complex_mul, &1, π, b) = &p)"},
			// The degree density event at an index: beyond some radius a block
			// of n copies that keeps nearly n times the rear value of the input
			// list has, for each input and line, a degree per copy near the
			// density.
			{Name: "densityEvent", Text: "λz:D. ∃R:real. ∀r:real. ∀n:num. ∀d:(num → num → num). " +
				"    R ≤ r ∧ " +
				"    0 < n ∧ " +
				"    &n * " +
				"    (cone_rear_value(window_field(S, z), " +
				"            window_price(S, z), " +
				"            conv_inputs(S, z, U, I₁, I₂, k, s, g), " +
				"            r) - " +
				"        δ) ≤ " +
				"    cone_rear_value(window_field(S, z), window_price(S, z), «block»(z, n, d), r) ⇒ " +
				"    ∀u j:num. " +
				"        u < 2 * k ∧ j < s + 1 ⇒ " +
				"        «capacity»(u, j) - &1 ≤ &d(u, j) / &n ∧ &d(u, j) / &n ≤ «capacity»(u, j) + &1"},
			// The integral changes of the n variables of an input, and the action
			// of a tuple of changes on a label of a line through its decoding ψ.
			{Name: "changes", Text: "λz:D. λn:num. " +
				"    integral_changes(S.base(z), " +
				"        tensor_valuation_ring(S.base(z), fst(S.point(z)) ∩ S.base(z).carrier).carrier, " +
				"        S.variables(z), " +
				"        n)"},
			{Name: "changeAction", Text: "λz:D. " +
				"λn:num. " +
				"λψ:((num → real) → (num → num) → num → num → num). " +
				"λf:(num → num → num → rational_function(complex)). " +
				"λv:(num → real). " +
				"λα γ:(num → num). " +
				"    module_sum(window_field(S, z).mul, " +
				"        window_field(S, z).one, " +
				"        {u:num | u < 2 * k}, " +
				"        λu:num. monomial_action(window_field(S, z), n, f(u), ψ(v, α, u), ψ(v, γ, u)))"},
			// The compensated actions at an index: every block of copies whose
			// degrees the cut holds and whose lines the radius covers has, at the
			// depth of each line, finite labels Q among those of its backed
			// tensor, decoded by ψ, supporting every nonzero coefficient, on
			// which the actions of integral changes are isometries compensated off
			// the acted lines.
			{Name: "actions", Text: "λz:D. ∀n l:num. ∀d:(num → num → num). ∀r:real. " +
				"    0 < n ∧ " +
				"    (∀a j:num. a < 2 * k ∧ j < s + 1 ⇒ d(a, j) < l) ∧ " +
				"    (∀j:num. j < s + 1 ⇒ &(j + 1) * g < r) ⇒ " +
				"    ∃Q:((num → real) → set(num → num)). ∃ψ:((num → real) → (num → num) → num → num → num). " +
				"        (∀j:num. " +
				"            j < s + 1 ⇒ " +
				"            finite(Q(conv_depth(g, j))) ∧ " +
				"            Q(conv_depth(g, j)) ⊆ «backed»(z, n, d, l, r).labels(conv_depth(g, j)) ∧ " +
				"            injective_on(Q(conv_depth(g, j)), ψ(conv_depth(g, j))) ∧ " +
				"            image(ψ(conv_depth(g, j)), Q(conv_depth(g, j))) = " +
				"            indexed_functions({a:num | a < 2 * k}, " +
				"                λa:num. λc:num. 0, " +
				"                λa:num. weak_compositions(n, d(a, j))) ∧ " +
				"            (∀α:(num → num). ∀a c:num. " +
				"                α ∈ Q(conv_depth(g, j)) ∧ a < 2 * k ∧ c < n ⇒ " +
				"                ψ(conv_depth(g, j), α, a, c) = " +
				"                label_unpack(α, c * conv_leg_count(k, s) + conv_leg(k, s, a, j) + 1, 0))) ∧ " +
				"        (∀y:((num → real) → num → num). ∀j:num. " +
				"            «backed»(z, n, d, l, r).coeff(y) ≠ window_field(S, z).zero ∧ j < s + 1 ⇒ " +
				"            y(conv_depth(g, j)) ∈ Q(conv_depth(g, j))) ∧ " +
				"        (∀f:(num → num → num → rational_function(complex)). " +
				"            (∀a:num. a < 2 * k ⇒ f(a) ∈ «changes»(z, n)) ⇒ " +
				"            (∀j:num. " +
				"                j < s + 1 ⇒ " +
				"                valued_isometry(window_field(S, z), " +
				"                    window_valuation(S, z), " +
				"                    Q(conv_depth(g, j)), " +
				"                    «changeAction»(z, n, ψ, f, conv_depth(g, j)))) ∧ " +
				"            (∀L:set(num). " +
				"                L ⊆ {j:num | j < s + 1} ⇒ " +
				"                site_compensated(window_field(S, z), " +
				"                    window_valuation(S, z), " +
				"                    conv_sites(k, s, g, r, I₁, I₂) ∖ {conv_depth(g, j) | j:num | j ∈ L}, " +
				"                    site_act(field_ring(window_field(S, z)), " +
				"                        {conv_depth(g, j) | j:num | j ∈ L}, " +
				"                        Q, " +
				"                        «changeAction»(z, n, ψ, f), " +
				"                        «backed»(z, n, d, l, r)), " +
				"                    «backed»(z, n, d, l, r)) ∧ " +
				"                site_compensated(window_field(S, z), " +
				"                    window_valuation(S, z), " +
				"                    conv_sites(k, s, g, r, I₁, I₂) ∖ {conv_depth(g, j) | j:num | j ∈ L}, " +
				"                    «backed»(z, n, d, l, r), " +
				"                    site_act(field_ring(window_field(S, z)), " +
				"                        {conv_depth(g, j) | j:num | j ∈ L}, " +
				"                        Q, " +
				"                        «changeAction»(z, n, ψ, f), " +
				"                        «backed»(z, n, d, l, r)))))"},
		},
	}, func(
		arg *Argument,
		H *Arrow[SiteTensor[Complex, Fun[Nat, Real]], Real],
		p *Expr[Nat],
		κ *Expr[Real],
		I1, I2 *Expr[Prod[Real, Real]],
		h *Expr[Real],
		k *Expr[Nat],
		g, ρ *Expr[Real],
		m, s *Expr[Nat],
		a *Expr[Real],
		positiveScale, sectors, height, positiveK, grid, positive Fact,
	) {
		sectorParts := arg.Conjuncts(
			arg.Unfolded(sectors, TwoSectorsDef),
			"The first sector has positive width",
			"The second sector lies above the first",
			"The two sectors have the same width")
		leftWidth := sectorParts[0]
		rightWidth := arg.Have(
			"The second sector has positive width",
			"fst(I₂) < snd(I₂)",
			ByArith(sectorParts[0], sectorParts[2]))
		gridParts := arg.Conjuncts(
			arg.Unfolded(grid, ConvGridDef),
			"The spacing exceeds twice the height",
			"The step is positive",
			"The first index is positive",
			"There is an active line")
		positiveStep, positiveM, lines := gridParts[1], gridParts[2], gridParts[3]
		growth := arg.Have(
			"The spacing is positive",
			"&0 < g",
			ByArith(gridParts[0], height))
		prime := arg.Assuming(
			arg.TermAs[Bool]("nat_prime(p)"),
			"Without a prime there is no local system",
			Given(func(arg *Argument, notPrime Fact) {
				arg.Take(arg.Term("0"))
				arg.FixAs[Nat]("b")
				arg.FixAs[WindowSystem[D]]("S")
				arg.FixAs[Fun2[Nat, D, blockScalar]]("U")
				arg.FixAs[Fun2[Nat, D, blockScalar]]("W")
				data := arg.Conjuncts(
					arg.Assume(),
					"The index is positive",
					"The threshold is met",
					"The system is local",
					"The levels are multipliers of the scores")
				local := arg.Conjuncts(
					arg.Unfolded(data[2], tensor_window.LocalLimitSystemDef),
					"The window axioms hold",
					"The scale is positive",
					"A local point realizes the scale",
					"Every base occurs eventually")
				arg.Show(
					"The window axioms force primality",
					By(notPrime, arg.Unfolded(local[0], tensor_window.WindowSystemOnDef)))
			}))
		B0, row := arg.Unpack(At(ExtractionRow, k), "B₀")
		B1, span := arg.Unpack(GroupPremises(prime, MonomialActionProductSpan.At(p)), "B₁")
		T, threshold := arg.Unpack(
			GroupPremises(
				prime,
				span,
				positive,
				positiveScale,
				sectors,
				height,
				positiveK,
				grid,
				At(DensityGain, p, I1, I2, κ, h, g, ρ, m, s, k, B0, B1, a)),
			"T")
		arg.Take(T)
		b := arg.FixAs[Nat]("b")
		S := arg.FixAs[WindowSystem[D]]("S")
		U := arg.FixAs[Fun2[Nat, D, blockScalar]]("U")
		W := arg.FixAs[Fun2[Nat, D, blockScalar]]("W")
		data := arg.Conjuncts(
			arg.Assume(),
			"The index is positive",
			"The threshold is met",
			"The system is local at the scale κ / b",
			"The levels are multipliers of the scores")
		local := arg.Conjuncts(
			arg.Unfolded(data[2], tensor_window.LocalLimitSystemDef),
			"The window axioms hold",
			"The scale is positive",
			"A local point realizes the scale",
			"Every base occurs eventually")
		window := arg.Unfolded(local[0], tensor_window.WindowSystemOnDef)
		levelParts := arg.Conjuncts(
			arg.Unfolded(data[3], WindowLevelsDef),
			"The input multipliers have the scores over 2b",
			"The output multipliers have the scores less the heights over b")
		sectorsNondegenerate := arg.Have(
			"The sector of each input is nondegenerate",
			"∀x:num. x < 2 * k ⇒ fst(conv_sector(k, I₁, I₂, x)) < snd(conv_sector(k, I₁, I₂, x))",
			Derive(func(arg *Argument) {
				arg.FixAs[Nat]("x")
				arg.Assume()
				arg.Do(Simp(Fwd(ConvSectorDef)))
				arg.Show(
					"Either sector is nondegenerate",
					By(leftWidth, rightWidth))
			}))
		depthsPositive := arg.Have(
			"The depths of the s + 1 lines are positive",
			"∀j:num. j < s + 1 ⇒ &0 < &(j + 1) * g",
			ByArith(growth))
		depthsDistinct := arg.Have(
			"Distinct lines have distinct depths",
			"∀j₁ j₂:num. j₁ < j₂ ∧ j₂ < s + 1 ⇒ &(j₁ + 1) * g ≠ &(j₂ + 1) * g",
			ByArith(growth))
		inputScores := arg.Have(
			"Each input multiplier has a positive score over 2b",
			Statement{
				Binders:    "∀x j:num.",
				Hypotheses: []string{"x < 2 * k", "j < s + 1"},
				Conclusion: "&0 < conv_scores(g, ρ, m, j) / (&2 * &b) ∧ " +
					"window_multiplier(S, U(j), conv_scores(g, ρ, m, j) / (&2 * &b))",
			},
			Derive(func(arg *Argument) {
				arg.FixAs[Nat]("x")
				j := arg.FixAs[Nat]("j")
				index := arg.Assume()
				arg.Do(SplitConj(
					Case(
						"The score is a product and quotient of positive factors",
						Derive(func(arg *Argument) {
							arg.Do(Simp(Fwd(ConvScoresDef)))
							factors := arg.Have(
								"All factors are strictly positive",
								"&0 < g ∧ &0 < &(j + 1) ∧ &0 < &(2 * m + j) ∧ &0 < ρ ∧ &0 < &2 * &b",
								ByArith(data[0], growth, positiveM, positiveStep))
							two := arg.Have(
								"The constant divisor is positive",
								"&0 < &2",
								ByArith())
							arg.Show(
								"Multiply and divide positive factors",
								By(
									two,
									factors,
									At(real_order_ring.MulPos, arg.Term("&(j + 1)"), arg.Term("&(2 * m + j)")),
									At(real_order_ring.MulPos, arg.Term("&(j + 1) * &(2 * m + j)"), g),
									At(real_order_ring.MulPos, arg.Term("&(j + 1) * &(2 * m + j) * g"), ρ),
									At(real_order_field.DivPos, arg.Term("&(j + 1) * &(2 * m + j) * g * ρ"), arg.Term("&2")),
									At(real_order_field.DivPos, arg.Term("&(j + 1) * &(2 * m + j) * g * ρ / &2"), arg.Term("&2 * &b"))))
						})),
					Case(
						"Read the multiplier of the line",
						By(index, levelParts[0].At(j)))))
			}))
		δ, density := arg.Unpack(
			GroupPremises(
				data[2],
				sectorsNondegenerate,
				depthsPositive,
				depthsDistinct,
				inputScores,
				At(
					MultidegreeBlockDensity,
					H,
					p,
					arg.Term("κ / &b"),
					S,
					arg.Term("conv_sector(k, I₁, I₂)"),
					arg.Term("λx:num. λj:num. U(j)"),
					arg.Term("λx:num. λj:num. conv_scores(g, ρ, m, j) / (&2 * &b)"),
					arg.Term("λj:num. &(j + 1) * g"),
					arg.Term("2 * k"),
					arg.Term("s + 1"),
					arg.Term("&1"))),
			"δ")
		events := arg.Conjuncts(
			density,
			"The density allowance is positive",
			"The density event holds on a large set")
		densityEvent := arg.Simplified(
			events[1],
			Rev(ConvInputsDef),
			Rev(ConvLegCountDef),
			Rev(ConvQueryCountDef))
		pointwise := arg.Have(
			"At a good index the gain is at most the cost of the output queries plus the error",
			"∀z:D. «admissible»(z) ∧ «densityEvent»(z) ∧ «actions»(z) ⇒ «gain» ≤ «cost»(S, U, W, z) + a",
			Derive(func(arg *Argument) {
				z := arg.FixAs[D]("z")
				ready := arg.Conjuncts(
					arg.Assume(),
					"The block carries the window data",
					"The levels of the block are those of the scores",
					"The input list is a context",
					"The output list is a context",
					"The attached list is a context",
					"The zero of the ring is a letter of the group",
					"The ratio queries are admissible probes",
					"The seed values of the output and ratio queries fit a quarter of the error",
					"The base is a number field",
					"The local point realizes the price",
					"The base holds a root of the prime",
					"The density event holds",
					"Every block admits compensated actions")
				blockData := arg.Conjuncts(
					arg.Unfolded(ready[0], WindowBlockOnDef),
					"The price of the block is a tensor functional",
					"The ring of the block is a window ring",
					"The group of the block is finite",
					"The group of the block is abelian",
					"The lifts of the block lift its letters at the valuation")
				functional := blockData[0]
				multipliers := arg.Conjuncts(
					arg.Unfolded(ready[1], BlockLevelsDef),
					"Each input multiplier is a nonzero scalar of negative valuation",
					"The valuation of each input multiplier is minus the score of its line over 2b",
					"Each output multiplier is a nonzero scalar at the valuation of its line")
				R, largeRadius := arg.Unpack(ready[11], "R")
				blocks := arg.Have(
					"Every sufficiently large admissible block attains the gain up to half the error",
					"∃P:num. ∀r:real. ∀n:num. ∀d:(num → num → num). "+
						"    R + &(s + 1) * g + |R| + &1 ≤ r ∧ "+
						"    &0 < r ∧ "+
						"    0 < n ∧ "+
						"    P ≤ n ∧ "+
						"    (∀u j:num. "+
						"        u < 2 * k ∧ j < s + 1 ⇒ "+
						"        «capacity»(u, j) - &1 ≤ &d(u, j) / &n ∧ &d(u, j) / &n ≤ «capacity»(u, j) + &1) ⇒ "+
						"    ∃N:num. ∀l:num. "+
						"        N ≤ l ⇒ "+
						"        ∃L:num. "+
						"            cone_level(window_field(S, z), «copies»(z, n), L) ∧ "+
						"            &n * («gain» - a / &2) ≤ "+
						"            cone_backed_value(window_field(S, z), "+
						"                window_price(S, z), "+
						"                cone_truncate(window_field(S, z), L, «copies»(z, n)), "+
						"                r) - "+
						"            cone_backed_value(window_field(S, z), "+
						"                window_price(S, z), "+
						"                cone_truncate(window_field(S, z), l, «block»(z, n, d)), "+
						"                r)",
					Derive(func(arg *Argument) {
						P, degrees := arg.Unpack(GroupPremises(data[0], data[1], threshold.At(b)), "P")
						arg.Take(P)
						r := arg.FixAs[Real]("r")
						n := arg.FixAs[Nat]("n")
						d := arg.FixAs[Fun2[Nat, Nat, Nat]]("d")
						bounds := arg.Conjuncts(
							arg.Assume(),
							"The radius is beyond the density radius and the depths",
							"The radius is positive",
							"There is a copy",
							"The number of copies is beyond the threshold",
							"The degrees per copy are within one of the densities")
						nearScores := arg.Unfolded(bounds[4], ConvScoresDef)
						M, score := arg.Unpack(
							GroupPremises(bounds[2], bounds[3], nearScores, degrees.At(n, d)),
							"M")
						N, ι, levels := arg.Unpack2(
							GroupPremises(
								ready[0],
								multipliers[0],
								leftWidth,
								rightWidth,
								growth,
								bounds[2],
								bounds[1],
								positiveK,
								bounds[0],
								At(BlockLevels, S, z, U, I1, I2, k, s, n, d, g, r, R)),
							"N",
							"ι")
						bound := arg.Conjuncts(
							levels,
							"The site index recovers the active line",
							"All later cuts hold the block and back it on its sites")
						arg.Take(N)
						l := arg.FixAs[Nat]("l")
						late := arg.Assume()
						cutData := arg.Conjuncts(
							GroupPremises(late, bound[1].At(l)),
							"The radius covers the depths of the lines",
							"The cut holds the degrees",
							"The cut holds the block",
							"The backed tensor of the cut block is a tensor on the sites of the block",
							"The backed tensor of the cut block is nonzero")
						Q, ψ, action := arg.Unpack2(
							GroupPremises(bounds[2], cutData[1], cutData[0], ready[12].At(n, l, d, r)),
							"Q",
							"ψ")
						actionParts := arg.Conjuncts(
							action,
							"The labels of each line are finite, lie among those of the backed tensor and are decoded by ψ",
							"A word with a nonzero coefficient takes its labels among those of the lines",
							"The actions of integral changes are isometries compensated off the acted lines")
						finiteLabels := arg.Have(
							"The labels of each line are finite",
							"∀j:num. j < s + 1 ⇒ finite(Q(conv_depth(g, j)))",
							By(actionParts[0]))
						decoding := arg.Have(
							"The decoding reads the exponent of each input in each copy off a label of the line",
							"∀j:num. "+
								"    j < s + 1 ⇒ "+
								"    ∀α:(num → num). ∀a c:num. "+
								"        α ∈ Q(conv_depth(g, j)) ∧ a < 2 * k ∧ c < n ⇒ "+
								"        ψ(conv_depth(g, j), α, a, c) = "+
								"        label_unpack(α, c * conv_leg_count(k, s) + conv_leg(k, s, a, j) + 1, 0)",
							By(actionParts[0]))
						restriction := arg.Simplified(GroupPremises(
							row,
							ready[0],
							ready[1],
							positiveK,
							lines,
							positiveM,
							data[0],
							height,
							growth,
							positiveStep,
							leftWidth,
							rightWidth,
							bounds[2],
							bounds[1],
							bound[0],
							ready[2],
							ready[4],
							cutData[2],
							cutData[4],
							finiteLabels,
							decoding,
							actionParts[1],
							At(BlockRestriction, S, z, U, W, I1, I2, k, s, m, b, h, g, ρ, r, B0, n, l, d, Q, ψ, ι)))
						prices := arg.Simplified(GroupPremises(
							window,
							ready[8],
							ready[9],
							local[1],
							ready[10],
							functional,
							ready[1],
							positiveK,
							positiveM,
							data[0],
							height,
							positiveStep,
							bounds[2],
							bound[0],
							cutData[3],
							cutData[4],
							actionParts[0],
							actionParts[1],
							actionParts[2],
							score,
							span,
							At(
								BlockPrices,
								S, z, U, W, I1, I2, k, s, m, b, h, g, ρ, r, B0, n, l, d, Q, ψ, ι, p, H, a, κ, B1, M)))
						priced := arg.Simplified(GroupPremises(
							window,
							prices,
							ready[8],
							cutData[3],
							cutData[4],
							bounds[2],
							positiveK,
							functional,
							restriction,
							At(
								RestrictionPrice,
								S, z, U, W, I1, I2, k, s, m, b, h, g, ρ, r, B0, n, l, d, Q, ψ, ι, p, H, a, κ, B1, M)))
						arg.Show(
							"The price bounds of the block evaluate its restriction",
							By(priced))
					}))
				limit := arg.Have(
					"At each large radius some block of copies keeps nearly the rear "+
						"value of the input list and attains the gain at every large cut",
					Statement{
						Binders:    "∀r:real.",
						Hypotheses: []string{"R + &(s + 1) * g + |R| + &1 ≤ r ∧ &0 < r"},
						Conclusion: "∃n:num. ∃C:cone_context(rational_function(complex)). ∃N:num. " +
							"    0 < n ∧ " +
							"    cone_context_on(window_field(S, z), window_valuation(S, z), C) ∧ " +
							"    &n * " +
							"    (cone_rear_value(window_field(S, z), " +
							"            window_price(S, z), " +
							"            conv_inputs(S, z, U, I₁, I₂, k, s, g), " +
							"            r) - " +
							"        a / &4) ≤ " +
							"    cone_rear_value(window_field(S, z), window_price(S, z), C, r) ∧ " +
							"    (∀l:num. " +
							"        N ≤ l ⇒ " +
							"        ∃L:num. " +
							"            cone_level(window_field(S, z), «copies»(z, n), L) ∧ " +
							"            &n * («gain» - a / &2) ≤ " +
							"            cone_backed_value(window_field(S, z), " +
							"                window_price(S, z), " +
							"                cone_truncate(window_field(S, z), L, «copies»(z, n)), " +
							"                r) - " +
							"            cone_backed_value(window_field(S, z), " +
							"                window_price(S, z), " +
							"                cone_truncate(window_field(S, z), l, C), " +
							"                r))",
					},
					Derive(func(arg *Argument) {
						r := arg.FixAs[Real]("r")
						radius := arg.Assume()
						atRadius := arg.Simplified(GroupPremises(
							ready[0],
							positive,
							events[0],
							growth,
							leftWidth,
							rightWidth,
							multipliers[0],
							largeRadius,
							blocks,
							radius,
							At(DensityBlock, S, z, U, W, I1, I2, k, s, m, b, h, g, ρ, a, δ, R, r)))
						arg.Show(
							"Read the block the density estimate gives at this radius",
							By(atRadius))
					}))
				cost := arg.Simplified(GroupPremises(
					functional,
					ready[3],
					ready[5],
					ready[6],
					At(QueryCost, S, z, U, W, I1, I2, k, s, g)))
				arg.Show(
					"Pass to the block limit and subtract the two seed sums",
					ByArith(
						cost,
						ready[7],
						functional,
						ready[2],
						ready[4],
						limit,
						At(
							BlockLimit,
							arg.Term("window_field(S, z)"),
							arg.Term("window_valuation(S, z)"),
							arg.Term("window_price(S, z)"),
							arg.Term("conv_inputs(S, z, U, I₁, I₂, k, s, g)"),
							arg.Term("conv_attached(S, z, U, W, I₁, I₂, k, s, g)"),
							arg.Term("R + &(s + 1) * g + |R| + &1"),
							arg.Term("a / &4"),
							arg.Term("«gain» - a / &2"))))
			}))
		event := arg.Simplified(GroupPremises(
			sectors,
			height,
			positiveK,
			grid,
			prime,
			positive,
			data[0],
			data[2],
			data[3],
			densityEvent,
			pointwise,
			At(QueryEvent, S, U, W, I1, I2, k, s, m, b, h, g, ρ, a, δ, H, p, κ)))
		arg.Show(
			"Intersect the large sets and apply the pointwise comparison",
			By(event))
	}),
})}
