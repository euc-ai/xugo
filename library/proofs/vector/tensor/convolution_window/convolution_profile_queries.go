package convolution_window

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/ultrametric_log_abs"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/measure/measurable_function"
	"github.com/euc-ai/xugo/library/proofs/measure/measure_integral"
	"github.com/euc-ai/xugo/library/proofs/measure/product_coordinates/product_coordinates"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_div_mod"
	"github.com/euc-ai/xugo/library/proofs/real/real_field"
	"github.com/euc-ai/xugo/library/proofs/real/real_order_ring"
	"github.com/euc-ai/xugo/library/proofs/real/real_sup_inf"
	"github.com/euc-ai/xugo/library/proofs/real/tower/real_construction"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/topology/ultrafilter"
	"github.com/euc-ai/xugo/library/proofs/vector/euclidean"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_probe"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_context"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_product"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_translation"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_value"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/momentum_profile"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/plane_sector"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/probe_lattice"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/probe_limit"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_functional"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_window"
	"github.com/euc-ai/xugo/library/registry"
)

// UnitSupply — the list of the profile probes of the ray at the
// parameter 1, attached to the fresh context, supplies every query of the
// joint list of a block, the input queries on the s + 1 lines of each input
// and the output queries on the s active lines of each coefficient: each
// query is the probe of a positive-part line profile (LineProfile),
// which lies below the unit profile of its slot since the line is one term
// of the supremum the envelope takes, and a probe below a supplied probe is
// supplied with the same reading.
var UnitSupply = unitSupplyThm{family.Add(registry.ProofEntry{
	Name: "UnitSupply",
	Key:  "prop_f2a83cfb7dde6929",
	Reading: "S is the local limit system at the scale κ / b with an ultrafilter; K is the " +
		"fresh context of its blocks with k inputs on each of the two sectors, f their " +
		"readings, O the probes of the ramp G of the profile data on the slot sectors I, and U " +
		"and W the multipliers of the levels at the scores σ of the grid. The query j of the " +
		"joint list is the query of the input div(j, s + 1) on the line rem(j, s + 1) below " +
		"conv_query_count(k, s), and the output query j − conv_query_count(k, s) from there on.",
	Build: family.Theorem(Statement{
		Binders: "∀S:window_system(D). " +
			"∀K:(D → cone_context(rational_function(complex))). " +
			"∀k:num. " +
			"∀I:(num → prod(real, real)). " +
			"∀O:(real → D → num → cone_probe(rational_function(complex))). " +
			"∀f:(D → num → (num → num) → num). " +
			"∀s:num. " +
			"∀I₁ I₂:prod(real, real). " +
			"∀U:(num → D → rational_function(complex)). " +
			"∀g:real. " +
			"∀W:(num → D → rational_function(complex)). " +
			"∀V Dp:((num → real) → real). " +
			"∀b:num. " +
			"∀P Q:((num → real) → real). " +
			"∀σ:(num → real). " +
			"∀h:real. " +
			"∀m:num. " +
			"∀ρ:real. " +
			"∀J:prod(real, real). " +
			"∀l u:real. " +
			"∀B:(num → (num → real) → real). " +
			"∀η:real. " +
			"∀G:(real → num → (num → real) → real). " +
			"∀H:(site_tensor(complex, num → real) → real). " +
			"∀p:num. " +
			"∀κ:real.",
		Hypotheses: []string{
			"ultra_on(S.filter)",
			"K = λz:D. conv_fresh(S, z, k, I₁, I₂)",
			"f = λz:D. conv_readings(S, z, k)",
			"Dp = conv_density_profile(b, conv_envelope(g, s, σ))",
			"P = conv_residual(Q, V)",
			"Q = conv_output_envelope(b, g, s, m, ρ, h, σ)",
			"V = conv_rectangle(b, h, J, l, u)",
			"B = conv_strip(k, I₁, I₂, b, h, l, u, η)",
			"I = conv_slot_sector(k, I₁, I₂)",
			"σ = conv_scores(g, ρ, m)",
			"O = conv_profile_probe(S, I, G)",
			"G = conv_ramp(k, Dp, B, V, P)",
			"0 < b",
			"local_limit_system(H, p, κ / &b, S)",
			"window_levels(S, U, W, σ, b, h, m, ρ, s)",
			"conv_grid(h, g, ρ, m, s)",
			"two_sectors(I₁, I₂)",
			"sector_within(J, conv_hull(I₁, I₂))",
			"&0 < h",
			"&0 < l",
		},
		Conclusion: "probe_limit_context(S.filter, window_field(S), window_valuation(S), K) ∧ " +
			"{z:D | " +
			"    ∀j:num. " +
			"        j < 2 * k + (2 * k - 1) ⇒ " +
			"        probe_on(window_field(S, z), " +
			"            window_valuation(S, z), " +
			"            window_group(S, z), " +
			"            I(j), " +
			"            O(&1, z, j)) ∧ " +
			"        probe_argument(K(z), window_group(S, z), I(j), f(z, j))} ∈ " +
			"S.filter ∧ " +
			"{z:D | " +
			"    ∀j:num. " +
			"        j < conv_query_count(k, s) + conv_output_count(k, s) ⇒ " +
			"        probe_on(window_field(S, z), " +
			"            window_valuation(S, z), " +
			"            window_group(S, z), " +
			"            COND(j < conv_query_count(k, s), " +
			"                conv_sector(k, I₁, I₂, div(j, s + 1)), " +
			"                conv_hull(I₁, I₂)), " +
			"            COND(j < conv_query_count(k, s), " +
			"                window_query(S, " +
			"                    conv_sector(k, I₁, I₂, div(j, s + 1)), " +
			"                    U(rem(j, s + 1)), " +
			"                    depth_site(&0), " +
			"                    conv_depth(g, rem(j, s + 1)), " +
			"                    z), " +
			"                conv_query(S, z, W, I₁, I₂, s, g, j - conv_query_count(k, s)))) ∧ " +
			"        probe_argument(K(z), " +
			"            window_group(S, z), " +
			"            COND(j < conv_query_count(k, s), " +
			"                conv_sector(k, I₁, I₂, div(j, s + 1)), " +
			"                conv_hull(I₁, I₂)), " +
			"            COND(j < conv_query_count(k, s), " +
			"                λy:(num → num). y(div(j, s + 1)), " +
			"                λy:(num → num). " +
			"                    conv_coeff(S.ring(z), k, div(j - conv_query_count(k, s), s), y)))} ∈ " +
			"S.filter ∧ " +
			"(∀j:num. " +
			"    j < conv_query_count(k, s) + conv_output_count(k, s) ⇒ " +
			"    probe_limit_supplied(S.filter, " +
			"        window_field(S), " +
			"        window_valuation(S), " +
			"        window_price(S), " +
			"        λz:D. probe_list_attach(window_field(S, z), K(z), O(&1, z), f(z), 2 * k + (2 * k - 1)), " +
			"        λz:D. " +
			"            COND(j < conv_query_count(k, s), " +
			"                window_query(S, " +
			"                    conv_sector(k, I₁, I₂, div(j, s + 1)), " +
			"                    U(rem(j, s + 1)), " +
			"                    depth_site(&0), " +
			"                    conv_depth(g, rem(j, s + 1)), " +
			"                    z), " +
			"                conv_query(S, z, W, I₁, I₂, s, g, j - conv_query_count(k, s))), " +
			"        probe_limit_carry(K, " +
			"            λz:D. λv:num. v, " +
			"            λz:D. " +
			"                COND(j < conv_query_count(k, s), " +
			"                    λy:(num → num). y(div(j, s + 1)), " +
			"                    λy:(num → num). " +
			"                        conv_coeff(S.ring(z), k, div(j - conv_query_count(k, s), s), y)))))",
	}, func(
		arg *Argument,
		S *Expr[WindowSystem[D]],
		K *Arrow[D, ConeContext[blockScalar]],
		k *Expr[Nat],
		I *Arrow[Nat, Prod[Real, Real]],
		O *Arrow[Real, Fun[D, Fun[Nat, ConeProbe[blockScalar]]]],
		f *Arrow[D, Fun[Nat, Fun[Fun[Nat, Nat], Nat]]],
		s *Expr[Nat],
		I1, I2 *Expr[Prod[Real, Real]],
		U *Arrow[Nat, Fun[D, blockScalar]],
		g *Expr[Real],
		W *Arrow[Nat, Fun[D, blockScalar]],
		V, Dp *Arrow[Fun[Nat, Real], Real],
		b *Expr[Nat],
		P, Q *Arrow[Fun[Nat, Real], Real],
		σ *Arrow[Nat, Real],
		h *Expr[Real],
		m *Expr[Nat],
		ρ *Expr[Real],
		J *Expr[Prod[Real, Real]],
		l, u *Expr[Real],
		B *Arrow[Nat, Fun[Fun[Nat, Real], Real]],
		η *Expr[Real],
		G *Arrow[Real, Fun[Nat, Fun[Fun[Nat, Real], Real]]],
		H *Arrow[SiteTensor[Complex, Fun[Nat, Real]], Real],
		p *Expr[Nat],
		κ *Expr[Real],
		ultra, freshDef, readingsDef, density, residual, outputDef, rect, stripDef, slotSectors, scores, probes, ramp, scale, local, levels, grid, sectorsOf, hullWithin, height, start Fact,
	) {
		levelsParts := arg.Conjuncts(
			arg.Unfolded(levels, WindowLevelsDef),
			"The input multipliers realize the guarded grid",
			"The output multipliers realize the active lines")
		gridParts := arg.Conjuncts(
			arg.Unfolded(grid, ConvGridDef),
			"The slope jump exceeds twice the height",
			"The spacing is positive",
			"The first index is positive",
			"There is an active line")
		readingsOf := arg.Unfolded(readingsDef, ConvReadingsDef)
		sectors := arg.Unfolded(slotSectors, ConvSlotSectorDef)
		intercept := arg.Unfolded(scores, ConvScoresDef)
		envelope := arg.Unfolded(arg.Unfolded(density, ConvDensityProfileDef), ConvEnvelopeDef)
		excessDepth := arg.Unfolded(residual, ConvResidualDef)
		queriedDepth := arg.Unfolded(outputDef, ConvOutputEnvelopeDef)
		strip := arg.Unfolded(stripDef, ConvStripDef)
		familyAt := arg.Unfolded(ramp, ConvRampDef)
		probesAt := arg.Unfolded(probes, ConvProfileProbeDef)
		profilesOn := arg.Have(
			"The ray consists of nonnegative admissible profiles",
			Statement{
				Binders:    "∀j:num.",
				Hypotheses: []string{"j < 2 * k + (2 * k - 1)"},
				Conclusion: "fst(I(j)) < snd(I(j)) ∧ " +
					"(∀α:real. &0 ≤ α ⇒ momentum_profile(I(j), &0, G(α, j)) ∧ (∀ξ:(num → real). &0 ≤ G(α, j, ξ)))",
			},
			By(
				density,
				residual,
				outputDef,
				rect,
				stripDef,
				slotSectors,
				scores,
				ramp,
				scale,
				grid,
				sectorsOf,
				hullWithin,
				height,
				start,
				At(RayProfiles, k, I, G, I1, I2, V, s, g, Dp, b, P, Q, σ, h, m, ρ, J, l, u, B, η)))
		system := arg.Have(
			"Identify the underlying limit system",
			"probe_limit_system(S.filter, window_field(S), window_valuation(S), window_price(S))",
			By(
				local,
				At(tensor_window.LocalLimitSystemDef, H, p, arg.Term("κ / &b"), S),
				At(tensor_window.WindowSystemLimit, H, p, S)))
		window := arg.Have(
			"The window system is an ultra window system",
			"ultra_window(S)",
			By(ultra, system, At(UltraWindowDef, S)))
		legal := arg.Have(
			"The context and all arguments are valid",
			"probe_limit_context(S.filter, window_field(S), window_valuation(S), K) ∧ "+
				"(∀j:num. "+
				"    j < 2 * k + (2 * k - 1) ⇒ "+
				"    probe_limit_argument(S.filter, K, window_group(S), λz:D. I(j), λz:D. f(z, j)))",
			By(
				window,
				local,
				freshDef,
				readingsDef,
				slotSectors,
				sectorsOf,
				At(JointArguments, S, K, k, I, f, I1, I2, b, H, p, κ)))
		readings := arg.Have(
			"Read every list of the ray simultaneously",
			Statement{
				Binders:    "∀t:real.",
				Hypotheses: []string{"&0 ≤ t"},
				Conclusion: "{z:D | " +
					"    ∀j:num. " +
					"        j < 2 * k + (2 * k - 1) ⇒ " +
					"        probe_on(window_field(S, z), " +
					"            window_valuation(S, z), " +
					"            window_group(S, z), " +
					"            I(j), " +
					"            O(t, z, j)) ∧ " +
					"        probe_argument(K(z), window_group(S, z), I(j), f(z, j))} ∈ " +
					"S.filter",
			},
			Derive(func(arg *Argument) {
				arg.Fix("t")
				parameter := arg.Assume()
				pointwise := arg.Have(
					"Each profile can be read at its assigned argument",
					Statement{
						Binders:    "∀j:num.",
						Hypotheses: []string{"j < 2 * k + (2 * k - 1)"},
						Conclusion: "probe_limit_on(S.filter, " +
							"    window_field(S), " +
							"    window_valuation(S), " +
							"    window_group(S), " +
							"    λz:D. I(j), " +
							"    λz:D. O(t, z, j)) ∧ " +
							"probe_limit_argument(S.filter, K, window_group(S), λz:D. I(j), λz:D. f(z, j))",
					},
					Derive(func(arg *Argument) {
						arg.Fix("j")
						slot := arg.Assume()
						admissible := arg.Have(
							"The current profile is admissible on this sector",
							"fst(I(j)) < snd(I(j)) ∧ momentum_profile(I(j), &0, G(t, j))",
							By(At(profilesOn, arg.Term("j")), slot, parameter))
						probe := arg.Have(
							"It defines a window probe",
							"window_probe_on(S, I(j), profile_probe(S, I(j), &0, G(t, j)))",
							By(
								local,
								admissible,
								At(
									momentum_profile.ProfileProbeOn,
									H,
									p,
									arg.Term("κ / &b"),
									S,
									arg.Term("I(j)"),
									arg.Term("&0"),
									arg.Term("G(t, j)"))))
						identify := arg.Have(
							"Read this probe from the list",
							"window_probe_on(S, I(j), λz:D. O(t, z, j))",
							ByArith(probe, probesAt))
						arg.Do(By(identify, legal, slot, tensor_window.WindowProbeOnDef))
					}))
				together := arg.Have(
					"Collect the slot conditions with the tensor price",
					"{z:D | "+
						"    tensor_functional(window_field(S, z), window_valuation(S, z), window_price(S, z)) ∧ "+
						"    cone_context_on(window_field(S, z), window_valuation(S, z), K(z)) ∧ "+
						"    (∀j:num. "+
						"        j < 2 * k + (2 * k - 1) ⇒ "+
						"        probe_on(window_field(S, z), "+
						"            window_valuation(S, z), "+
						"            window_group(S, z), "+
						"            I(j), "+
						"            O(t, z, j)) ∧ "+
						"        probe_argument(K(z), window_group(S, z), I(j), f(z, j)))} ∈ "+
						"S.filter",
					By(
						legal,
						system,
						pointwise,
						At(
							probe_limit.ProbeLimitReadingsTogether,
							arg.Term("S.filter"),
							arg.Term("window_field(S)"),
							arg.Term("window_valuation(S)"),
							arg.Term("window_price(S)"),
							K,
							arg.Term("O(t)"),
							f,
							arg.Term("λz:D. λj:num. window_group(S, z)"),
							arg.Term("λz:D. λj:num. I(j)"),
							arg.Term("2 * k + (2 * k - 1)"))))
				arg.Show(
					"Retain only the readings",
					By(
						ultra,
						together,
						ultrafilter.UltraSuperset.At(
							arg.TermAs[Set[Set[D]]]("S.filter"),
							arg.TermAs[Set[D]](
								"{z:D | "+
									"    tensor_functional(window_field(S, z), window_valuation(S, z), window_price(S, z)) ∧ "+
									"    cone_context_on(window_field(S, z), window_valuation(S, z), K(z)) ∧ "+
									"    (∀j:num. "+
									"        j < 2 * k + (2 * k - 1) ⇒ "+
									"        probe_on(window_field(S, z), "+
									"            window_valuation(S, z), "+
									"            window_group(S, z), "+
									"            I(j), "+
									"            O(t, z, j)) ∧ "+
									"        probe_argument(K(z), window_group(S, z), I(j), f(z, j)))}"),
							arg.TermAs[Set[D]](
								"{z:D | "+
									"    ∀j:num. "+
									"        j < 2 * k + (2 * k - 1) ⇒ "+
									"        probe_on(window_field(S, z), "+
									"            window_valuation(S, z), "+
									"            window_group(S, z), "+
									"            I(j), "+
									"            O(t, z, j)) ∧ "+
									"        probe_argument(K(z), window_group(S, z), I(j), f(z, j))}"))))
			}))
		attached := arg.Let(
			"Z",
			arg.Term("λz:D. probe_list_attach(window_field(S, z), K(z), O(&1, z), f(z), 2 * k + (2 * k - 1))"))
		carried := arg.Let("x", arg.Term("λi:num. probe_limit_carry(K, λz:D. λv:num. v, λz:D. f(z, i))"))
		querySectors := arg.Let(
			"Iq",
			arg.Term(
				"λj:num. COND(j < 2 * k * (s + 1), conv_sector(k, I₁, I₂, div(j, s + 1)), conv_hull(I₁, I₂))"))
		queryArguments := arg.Let(
			"fq",
			arg.Term(
				"λz:D. λr:num. "+
					"    COND(r < 2 * k * (s + 1), "+
					"        λy:(num → num). y(div(r, s + 1)), "+
					"        λy:(num → num). conv_coeff(S.ring(z), k, div(r - 2 * k * (s + 1), s), y))"))
		joint := arg.Let(
			"Jq",
			arg.Term(
				"λz:D. λr:num. "+
					"    COND(r < 2 * k * (s + 1), "+
					"        window_query(S, "+
					"            conv_sector(k, I₁, I₂, div(r, s + 1)), "+
					"            U(rem(r, s + 1)), "+
					"            depth_site(&0), "+
					"            conv_depth(g, rem(r, s + 1)), "+
					"            z), "+
					"        conv_query(S, z, W, I₁, I₂, s, g, r - 2 * k * (s + 1)))"))
		nonnegative := arg.Have(
			"The unit parameter lies on the ray",
			"&0 ≤ &1",
			ByArith())
		current := arg.Have(
			"Read the unit list in the fresh context",
			"{z:D | "+
				"    ∀j:num. "+
				"        j < 2 * k + (2 * k - 1) ⇒ "+
				"        probe_on(window_field(S, z), "+
				"            window_valuation(S, z), "+
				"            window_group(S, z), "+
				"            I(j), "+
				"            O(&1, z, j)) ∧ "+
				"        probe_argument(K(z), window_group(S, z), I(j), f(z, j))} ∈ "+
				"S.filter",
			By(readings, nonnegative))
		extension := arg.Have(
			"Attach this list to the fresh context",
			"probe_limit_extension(S.filter, window_field(S), window_valuation(S), K, Z, λz:D. λv:num. v) ∧ "+
				"(∀j:num. "+
				"    j < 2 * k + (2 * k - 1) ⇒ "+
				"    probe_limit_supplied(S.filter, "+
				"        window_field(S), "+
				"        window_valuation(S), "+
				"        window_price(S), "+
				"        Z, "+
				"        λz:D. O(&1, z, j), "+
				"        probe_limit_carry(K, λz:D. λv:num. v, λz:D. f(z, j))))",
			By(
				system,
				legal,
				current,
				attached,
				At(
					probe_limit.ProbeLimitListSelfSupply,
					arg.Term("S.filter"),
					arg.Term("window_field(S)"),
					arg.Term("window_valuation(S)"),
					arg.Term("window_price(S)"),
					K,
					arg.Term("O(&1)"),
					f,
					arg.Term("λz:D. λj:num. window_group(S, z)"),
					arg.Term("λz:D. λi:num. I(i)"),
					arg.Term("2 * k + (2 * k - 1)"))))
		context := arg.Have(
			"The extension is a window context",
			"window_context(S, Z)",
			By(
				ultra,
				extension,
				At(
					probe_limit.ProbeLimitExtensionTarget,
					arg.Term("S.filter"),
					arg.Term("window_field(S)"),
					arg.Term("window_valuation(S)"),
					K,
					arg.Term("Z"),
					arg.Term("λz:D. λv:num. v")),
				tensor_window.WindowContextDef))
		slots := arg.Have(
			"Each slot supplies its profile at one",
			Statement{
				Binders:    "∀i:num.",
				Hypotheses: []string{"i < 2 * k + (2 * k - 1)"},
				Conclusion: "fst(I(i)) < snd(I(i)) ∧ " +
					"momentum_profile(I(i), &0, G(&1, i)) ∧ " +
					"(∀ξ:(num → real). &0 ≤ G(&1, i, ξ)) ∧ " +
					"window_value(S, Z, I(i), x(i)) ∧ " +
					"window_probe_on(S, I(i), profile_probe(S, I(i), &0, G(&1, i))) ∧ " +
					"window_supplied(S, Z, profile_probe(S, I(i), &0, G(&1, i)), x(i))",
			},
			Derive(func(arg *Argument) {
				arg.Fix("i")
				index := arg.Assume()
				profileOn := arg.Have(
					"Retain the nonnegative profile on this sector",
					"fst(I(i)) < snd(I(i)) ∧ "+
						"momentum_profile(I(i), &0, G(&1, i)) ∧ "+
						"(∀ξ:(num → real). &0 ≤ G(&1, i, ξ))",
					By(profilesOn, index, nonnegative))
				value := arg.Have(
					"Carry the corresponding argument to the extension",
					"window_value(S, Z, I(i), x(i))",
					By(
						ultra,
						legal,
						extension,
						index,
						carried,
						At(
							probe_limit.ProbeLimitArgumentCarry,
							arg.Term("S.filter"),
							arg.Term("window_field(S)"),
							arg.Term("window_valuation(S)"),
							K,
							arg.Term("Z"),
							arg.Term("λz:D. λv:num. v"),
							arg.Term("window_group(S)"),
							arg.Term("λz:D. I(i)"),
							arg.Term("λz:D. f(z, i)")),
						At(tensor_window.WindowValueDef, S, arg.Term("Z"), arg.Term("I(i)"), arg.Term("x(i)"))))
				identity := arg.Have(
					"This entry is the unit profile probe",
					"(λz:D. O(&1, z, i)) = profile_probe(S, I(i), &0, G(&1, i))",
					ByArith(probesAt))
				self := arg.Have(
					"The attachment supplies its own entry",
					"window_supplied(S, Z, profile_probe(S, I(i), &0, G(&1, i)), x(i))",
					By(
						index,
						extension,
						identity,
						carried,
						At(
							tensor_window.WindowSuppliedDef,
							S,
							arg.Term("Z"),
							arg.Term("profile_probe(S, I(i), &0, G(&1, i))"),
							arg.Term("x(i)"))))
				arg.Do(By(
					value,
					profileOn,
					self,
					local,
					At(
						momentum_profile.ProfileProbeOn,
						H,
						p,
						arg.Term("κ / &b"),
						S,
						arg.Term("I(i)"),
						arg.Term("&0"),
						arg.Term("G(&1, i)"))))
			}))
		lineProfile := arg.Have(
			"Express a line query as a positive part profile",
			Statement{
				Binders: "∀T:prod(real, real). " +
					"∀r δ:real. " +
					"∀v:(D → set(prod((num → num) → complex, (num → num) → complex))).",
				Hypotheses: []string{"fst(T) < snd(T)", "&0 < r", "&0 < δ", "window_multiplier(S, v, δ)"},
				Conclusion: "window_probe_on(S, T, window_query(S, T, v, depth_site(&0), depth_site(r))) ∧ " +
					"momentum_profile(T, &0, λξ:(num → real). max(&0, (r * ξ(1) - δ) / ξ(1))) ∧ " +
					"window_equal(S, " +
					"    profile_probe(S, T, &0, λξ:(num → real). max(&0, (r * ξ(1) - δ) / ξ(1))), " +
					"    window_query(S, T, v, depth_site(&0), depth_site(r)))",
			},
			By(local, At(LineProfile, S, b, H, p, κ)))
		comparison := arg.Have(
			"A line dominated by a unit profile gives a supplied query",
			Statement{
				Binders: "∀i:num. ∀r δ:real. ∀v:(D → set(prod((num → num) → complex, (num → num) → complex))).",
				Hypotheses: []string{
					"i < 2 * k + (2 * k - 1)",
					"&0 < r",
					"&0 < δ",
					"window_multiplier(S, v, δ)",
					"∀ξ:(num → real). &0 < ξ(1) ⇒ r * ξ(1) - δ ≤ ξ(1) * G(&1, i, ξ)",
				},
				Conclusion: "window_probe_on(S, I(i), window_query(S, I(i), v, depth_site(&0), depth_site(r))) ∧ " +
					"window_supplied(S, Z, window_query(S, I(i), v, depth_site(&0), depth_site(r)), x(i))",
			},
			Derive(func(arg *Argument) {
				arg.Fix("i")
				arg.Fix("r")
				arg.Fix("δ")
				arg.Fix("v")
				data := arg.Assume()
				localSystem := arg.Have(
					"Use the window system at this scale",
					"window_system_on(H, p, S)",
					By(local, At(tensor_window.LocalLimitSystemDef, H, p, arg.Term("κ / &b"), S)))
				familyOn := arg.Have(
					"Read the profile family",
					"profile_family(S, profile_probe(S))",
					By(local, At(momentum_profile.ProfileTheorem, H, p, arg.Term("κ / &b"), S)))
				slotData := arg.Have(
					"The attached list supplies this slot",
					"fst(I(i)) < snd(I(i)) ∧ "+
						"momentum_profile(I(i), &0, G(&1, i)) ∧ "+
						"(∀ξ:(num → real). &0 ≤ G(&1, i, ξ)) ∧ "+
						"window_value(S, Z, I(i), x(i)) ∧ "+
						"window_probe_on(S, I(i), profile_probe(S, I(i), &0, G(&1, i))) ∧ "+
						"window_supplied(S, Z, profile_probe(S, I(i), &0, G(&1, i)), x(i))",
					By(slots, data))
				legalQuery := arg.Have(
					"The multiplier gives an admissible query",
					"window_probe_on(S, I(i), window_query(S, I(i), v, depth_site(&0), depth_site(r))) ∧ "+
						"momentum_profile(I(i), &0, λξ:(num → real). max(&0, (r * ξ(1) - δ) / ξ(1))) ∧ "+
						"window_equal(S, "+
						"    profile_probe(S, I(i), &0, λξ:(num → real). max(&0, (r * ξ(1) - δ) / ξ(1))), "+
						"    window_query(S, I(i), v, depth_site(&0), depth_site(r)))",
					By(At(lineProfile, arg.Term("I(i)"), arg.Term("r"), arg.Term("δ"), arg.Term("v")), slotData, data))
				legalProfile := arg.Have(
					"Its positive part defines a profile probe",
					"window_probe_on(S, "+
						"    I(i), "+
						"    profile_probe(S, I(i), &0, λξ:(num → real). max(&0, (r * ξ(1) - δ) / ξ(1))))",
					By(
						familyOn,
						slotData,
						legalQuery,
						At(tensor_window.ProfileFamilyDef, S, arg.Term("profile_probe(S)"))))
				defect := arg.Have(
					"Integrate the positive difference against the unit profile",
					"ultra_equal(S.filter, "+
						"    window_defect(S, "+
						"        profile_probe(S, I(i), &0, λξ:(num → real). max(&0, (r * ξ(1) - δ) / ξ(1))), "+
						"        profile_probe(S, I(i), &0, G(&1, i))), "+
						"    λz:D. "+
						"        capacity_integral(I(i), "+
						"            λξ:(num → real). max(max(&0, (r * ξ(1) - δ) / ξ(1)) - G(&1, i, ξ), &0)))",
					By(
						familyOn,
						slotData,
						legalQuery,
						legalProfile,
						At(tensor_window.ProfileFamilyDef, S, arg.Term("profile_probe(S)"))))
				vanishes := arg.Have(
					"The restricted positive difference vanishes",
					"(λξ:(num → real). "+
						"    COND(ξ ∈ momentum_cone(I(i)), max(max(&0, (r * ξ(1) - δ) / ξ(1)) - G(&1, i, ξ), &0), &0)) = "+
						"λξ:(num → real). &0",
					Derive(func(arg *Argument) {
						arg.Do(Funext())
						arg.Fix("ξ")
						radius := arg.Have(
							"The radius in the cone is nonnegative",
							"ξ ∈ momentum_cone(I(i)) ⇒ &0 ≤ ξ(1)",
							BySets(At(tensor_window.MomentumConeDef, arg.Term("I(i)"))))
						sign := arg.Have(
							"The unit profile is nonnegative",
							"&0 ≤ G(&1, i, ξ)",
							By(slotData))
						arg.Cases(arg.Term("&0 < ξ(1)"))
						arg.When(
							"Divide the line bound by the positive radius",
							func(arg *Argument, holds Fact) {
								bound := arg.Have(
									"Use the given line bound",
									"r * ξ(1) - δ ≤ ξ(1) * G(&1, i, ξ)",
									By(holds, data))
								arg.Do(ByArith(holds, sign, bound))
							})
						arg.Otherwise(
							"Handle the remaining radii by the restriction",
							func(arg *Argument, fails Fact) {
								arg.Cases(arg.Term("ξ ∈ momentum_cone(I(i))"))
								arg.When(
									"The only remaining radius in the cone is zero",
									func(arg *Argument, inside Fact) {
										zero := arg.Have(
											"The cone condition forces zero radius",
											"ξ(1) = &0",
											ByArith(fails, inside, radius))
										arg.Do(ByArith(zero, sign, inside, real_field.RealDivDef, real_construction.InvZero))
									})
								arg.Otherwise(
									"The restriction vanishes outside the cone",
									func(arg *Argument, outside Fact) {
										arg.Do(ByArith(outside))
									})
							})
					}))
				integral := arg.Have(
					"The capacity integral vanishes",
					"capacity_integral(I(i), "+
						"    λξ:(num → real). max(max(&0, (r * ξ(1) - δ) / ξ(1)) - G(&1, i, ξ), &0)) = "+
						"&0",
					By(
						vanishes,
						At(
							tensor_window.CapacityIntegralDef,
							arg.Term("I(i)"),
							arg.Term("λξ:(num → real). max(max(&0, (r * ξ(1) - δ) / ξ(1)) - G(&1, i, ξ), &0)")),
						At(
							measure_integral.IntegralZero,
							arg.Term("vec_plane ∖ {λi:num. &0}"),
							arg.Term("borel_sets(subtopology(euclidean_topology(2), vec_plane ∖ {λi:num. &0}))"),
							arg.Term("capacity_measure"))))
				dominated := arg.Have(
					"The line profile lies below the unit profile",
					"window_below(S, "+
						"    profile_probe(S, I(i), &0, λξ:(num → real). max(&0, (r * ξ(1) - δ) / ξ(1))), "+
						"    profile_probe(S, I(i), &0, G(&1, i)))",
					By(
						defect,
						integral,
						At(
							tensor_window.WindowDefectDef,
							S,
							arg.Term("profile_probe(S, I(i), &0, λξ:(num → real). max(&0, (r * ξ(1) - δ) / ξ(1)))"),
							arg.Term("profile_probe(S, I(i), &0, G(&1, i))")),
						At(
							tensor_window.WindowBelowDef,
							S,
							arg.Term("profile_probe(S, I(i), &0, λξ:(num → real). max(&0, (r * ξ(1) - δ) / ξ(1)))"),
							arg.Term("profile_probe(S, I(i), &0, G(&1, i))")),
						At(
							probe_limit.ProbeLimitBelowDef,
							arg.Term("S.filter"),
							arg.Term("window_field(S)"),
							arg.Term("window_price(S)"),
							arg.Term("profile_probe(S, I(i), &0, λξ:(num → real). max(&0, (r * ξ(1) - δ) / ξ(1)))"),
							arg.Term("profile_probe(S, I(i), &0, G(&1, i))"))))
				supplied := arg.Have(
					"The unit profile supplies this line profile",
					"window_supplied(S, "+
						"    Z, "+
						"    profile_probe(S, I(i), &0, λξ:(num → real). max(&0, (r * ξ(1) - δ) / ξ(1))), "+
						"    x(i))",
					By(
						localSystem,
						slotData,
						context,
						dominated,
						legalQuery,
						legalProfile,
						At(
							tensor_window.WindowOrderSupplied,
							H,
							p,
							S,
							arg.Term("Z"),
							arg.Term("I(i)"),
							arg.Term("x(i)"),
							arg.Term("profile_probe(S, I(i), &0, G(&1, i))"),
							arg.Term("profile_probe(S, I(i), &0, λξ:(num → real). max(&0, (r * ξ(1) - δ) / ξ(1)))"))))
				arg.Do(By(
					localSystem,
					slotData,
					context,
					supplied,
					legalQuery,
					legalProfile,
					At(
						tensor_window.WindowOrderSupplied,
						H,
						p,
						S,
						arg.Term("Z"),
						arg.Term("I(i)"),
						arg.Term("x(i)"),
						arg.Term("profile_probe(S, I(i), &0, λξ:(num → real). max(&0, (r * ξ(1) - δ) / ξ(1)))"),
						arg.Term("window_query(S, I(i), v, depth_site(&0), depth_site(r))")),
					At(
						tensor_window.WindowEqualDef,
						S,
						arg.Term("profile_probe(S, I(i), &0, λξ:(num → real). max(&0, (r * ξ(1) - δ) / ξ(1)))"),
						arg.Term("window_query(S, I(i), v, depth_site(&0), depth_site(r))"))))
			}))
		entries := arg.Have(
			"Every joint query has a legal reading supplied by the extension",
			Statement{
				Binders:    "∀j:num.",
				Hypotheses: []string{"j < 2 * k * (s + 1) + (2 * k - 1) * s"},
				Conclusion: "probe_limit_on(S.filter, " +
					"    window_field(S), " +
					"    window_valuation(S), " +
					"    window_group(S), " +
					"    λz:D. Iq(j), " +
					"    λz:D. Jq(z, j)) ∧ " +
					"probe_limit_argument(S.filter, K, window_group(S), λz:D. Iq(j), λz:D. fq(z, j)) ∧ " +
					"probe_limit_supplied(S.filter, " +
					"    window_field(S), " +
					"    window_valuation(S), " +
					"    window_price(S), " +
					"    Z, " +
					"    λz:D. Jq(z, j), " +
					"    probe_limit_carry(K, λz:D. λv:num. v, λz:D. fq(z, j)))",
			},
			Derive(func(arg *Argument) {
				positive := arg.Have(
					"The scale, jump, height and spacing are positive",
					"&0 < &b ∧ &0 < g ∧ &0 < h ∧ &0 < ρ",
					ByArith(scale, height, gridParts[1], gridParts[0]))
				intercepts := arg.Have(
					"Each output intercept retains a positive margin",
					"∀j:num. &(j + 1) * g * ρ / &2 ≤ σ(j) - h * (&(m + j) * ρ)",
					Derive(func(arg *Argument) {
						arg.Fix("j")
						indices := arg.Have(
							"The quadratic grid factor absorbs both linear terms",
							"&(j + 1) + &(m + j) ≤ &(j + 1) * &(2 * m + j)",
							Derive(func(arg *Argument) {
								bounds := arg.Have(
									"The first index is positive",
									"&1 ≤ &(j + 1) ∧ &0 ≤ &(m + j) ∧ &1 + &(m + j) ≤ &(2 * m + j)",
									ByArith(gridParts[2]))
								product := arg.Have(
									"Multiplication by the positive index preserves the lower bound",
									"&(m + j) ≤ &(j + 1) * &(m + j)",
									ByArith(
										bounds,
										At(real_order_ring.LessEqMulRight, arg.Term("&1"), arg.Term("&(j + 1)"), arg.Term("&(m + j)"))))
								arg.Do(ByArith(
									bounds,
									product,
									At(
										real_order_ring.LessEqMulRight,
										arg.Term("&1 + &(m + j)"),
										arg.Term("&(2 * m + j)"),
										arg.Term("&(j + 1)"))))
							}))
						multiply := arg.Have(
							"Multiply by the jump and the spacing",
							"(&(j + 1) + &(m + j)) * g * ρ ≤ &(j + 1) * &(2 * m + j) * g * ρ",
							Derive(func(arg *Argument) {
								sign := arg.Have(
									"Both factors are nonnegative",
									"&0 ≤ g ∧ &0 ≤ ρ",
									ByArith(positive))
								arg.Do(ByArith(
									indices,
									sign,
									At(
										real_order_ring.LessEqMulRight,
										arg.Term("&(j + 1) + &(m + j)"),
										arg.Term("&(j + 1) * &(2 * m + j)"),
										g),
									At(
										real_order_ring.LessEqMulRight,
										arg.Term("(&(j + 1) + &(m + j)) * g"),
										arg.Term("&(j + 1) * &(2 * m + j) * g"),
										ρ)))
							}))
						absorb := arg.Have(
							"The jump pays for twice the height",
							"&2 * h * (&(m + j) * ρ) ≤ &(m + j) * g * ρ",
							Derive(func(arg *Argument) {
								steepness := arg.Have(
									"Scale the slope inequality by the nonnegative breakpoint",
									"&2 * h ≤ g ∧ &0 ≤ &(m + j) * ρ",
									ByArith(positive, gridParts[0]))
								arg.Do(ByArith(
									steepness,
									At(real_order_ring.LessEqMulRight, arg.Term("&2 * h"), g, arg.Term("&(m + j) * ρ"))))
							}))
						formula := arg.Have(
							"Evaluate twice the input intercept",
							"&2 * σ(j) = &(j + 1) * &(2 * m + j) * g * ρ",
							ByArith(intercept))
						arg.Do(ByArith(formula, absorb, multiply))
					}))
				inputs := arg.Have(
					"Each input profile supplies all lines including the guard",
					Statement{
						Binders:    "∀i r:num.",
						Hypotheses: []string{"i < 2 * k", "r < s + 1"},
						Conclusion: "window_probe_on(S, " +
							"    I(i), " +
							"    window_query(S, I(i), U(r), depth_site(&0), conv_depth(g, r))) ∧ " +
							"window_supplied(S, Z, window_query(S, I(i), U(r), depth_site(&0), conv_depth(g, r)), x(i))",
					},
					Derive(func(arg *Argument) {
						rangeData := arg.Have(
							"The guarded grid is nonempty and the normalization is positive",
							"0 < s + 1 ∧ &0 < &2 * &b",
							ByArith(gridParts[3], positive))
						finite := arg.Have(
							"The guarded index set is finite and nonempty",
							"finite({j:num | j < s + 1}) ∧ {j:num | j < s + 1} ≠ ∅",
							BySets(rangeData, At(num_segment.FiniteBelowStrict, arg.Term("s + 1"))))
						upper := arg.Have(
							"Bound each line by the guarded supremum",
							"∀ξ:(num → real). "+
								"    (∀j:num. "+
								"        j < s + 1 ⇒ "+
								"        &(j + 1) * g * (&2 * (&b * ξ(1))) - σ(j) ≤ "+
								"        sup(image(λj:num. &(j + 1) * g * (&2 * (&b * ξ(1))) - σ(j), {j:num | j < s + 1}))) ∧ "+
								"    (∃j:num. "+
								"        j < s + 1 ∧ "+
								"        sup(image(λj:num. &(j + 1) * g * (&2 * (&b * ξ(1))) - σ(j), {j:num | j < s + 1})) = "+
								"        &(j + 1) * g * (&2 * (&b * ξ(1))) - σ(j))",
							Derive(func(arg *Argument) {
								arg.Fix("ξ")
								arg.Do(BySets(
									finite,
									At(
										real_sup_inf.FiniteImageExtrema,
										arg.Term("{j:num | j < s + 1}"),
										arg.Term("λj:num. &(j + 1) * g * (&2 * (&b * ξ(1))) - σ(j)"))))
							}))
						arg.Fix("i")
						arg.Fix("r")
						indices := arg.Assume()
						parameters := arg.Have(
							"The slope and input intercept are positive",
							"&0 < &(r + 1) * g ∧ &0 < σ(r) / (&2 * &b)",
							ByArith(At(intercepts, arg.Term("r")), positive))
						slot := arg.Have(
							"The input index lies in the full range",
							"i < 2 * k + (2 * k - 1)",
							ByArith(indices))
						dominated := arg.Have(
							"This input line lies below the unit profile",
							"∀ξ:(num → real). &0 < ξ(1) ⇒ &(r + 1) * g * ξ(1) - σ(r) / (&2 * &b) ≤ ξ(1) * G(&1, i, ξ)",
							Derive(func(arg *Argument) {
								arg.Fix("ξ")
								radius := arg.Assume()
								lower := arg.Have(
									"Select this term of the supremum",
									"&(r + 1) * g * (&2 * (&b * ξ(1))) - σ(r) ≤ "+
										"sup(image(λj:num. &(j + 1) * g * (&2 * (&b * ξ(1))) - σ(j), {j:num | j < s + 1}))",
									By(At(upper, arg.Term("ξ")), slot, indices))
								scale := arg.Have(
									"The rescaled radius is positive",
									"&0 < &2 * (&b * ξ(1))",
									ByArith(positive, radius))
								normalize := arg.Have(
									"Undo the input depth normalization",
									"Dp(ξ) * (&2 * (&b * ξ(1))) = "+
										"max(&0, sup(image(λj:num. &(j + 1) * g * (&2 * (&b * ξ(1))) - σ(j), {j:num | j < s + 1})))",
									ByArith(radius, positive, scale, envelope))
								bound := arg.Have(
									"Divide the selected line by twice the scale",
									"&(r + 1) * g * ξ(1) - σ(r) / (&2 * &b) ≤ ξ(1) * Dp(ξ)",
									ByArith(normalize, lower, radius, positive))
								compare := arg.Have(
									"The unit input profile dominates the input depth",
									"Dp(ξ) ≤ G(&1, i, ξ)",
									ByArith(strip, positive, familyAt, slot, indices))
								arg.Do(ByArith(compare, radius, bound, lower))
							}))
						arg.Do(ByArith(
							At(
								comparison,
								arg.Term("i"),
								arg.Term("&(r + 1) * g"),
								arg.Term("σ(r) / (&2 * &b)"),
								arg.Term("U(r)")),
							At(ConvDepthDef, g, arg.Term("r")),
							levelsParts[0],
							parameters,
							dominated,
							slot,
							indices))
					}))
				outputs := arg.Have(
					"Each output profile supplies the active lines",
					Statement{
						Binders:    "∀i r:num.",
						Hypotheses: []string{"i < 2 * k + (2 * k - 1)", "¬(i < 2 * k)", "r < s"},
						Conclusion: "window_probe_on(S, " +
							"    I(i), " +
							"    window_query(S, I(i), W(r), depth_site(&0), conv_depth(g, r))) ∧ " +
							"window_supplied(S, Z, window_query(S, I(i), W(r), depth_site(&0), conv_depth(g, r)), x(i))",
					},
					Derive(func(arg *Argument) {
						rangeData := arg.Have(
							"The active grid is nonempty and the normalization is positive",
							"0 < s ∧ &0 < &2 * &b",
							ByArith(gridParts[3], positive))
						finite := arg.Have(
							"The active index set is finite and nonempty",
							"finite({j:num | j < s}) ∧ {j:num | j < s} ≠ ∅",
							BySets(rangeData, At(num_segment.FiniteBelowStrict, s)))
						upper := arg.Have(
							"Bound each output line by the active supremum",
							"∀ξ:(num → real). "+
								"    (∀j:num. "+
								"        j < s ⇒ "+
								"        &(j + 1) * g * (&b * ξ(1)) - σ(j) + h * (&(m + j) * ρ) ≤ "+
								"        sup(image(λj:num. &(j + 1) * g * (&b * ξ(1)) - σ(j) + h * (&(m + j) * ρ), "+
								"                {j:num | j < s}))) ∧ "+
								"    (∃j:num. "+
								"        j < s ∧ "+
								"        sup(image(λj:num. &(j + 1) * g * (&b * ξ(1)) - σ(j) + h * (&(m + j) * ρ), "+
								"                {j:num | j < s})) = "+
								"        &(j + 1) * g * (&b * ξ(1)) - σ(j) + h * (&(m + j) * ρ))",
							Derive(func(arg *Argument) {
								arg.Fix("ξ")
								arg.Do(BySets(
									finite,
									At(
										real_sup_inf.FiniteImageExtrema,
										arg.Term("{j:num | j < s}"),
										arg.Term("λj:num. &(j + 1) * g * (&b * ξ(1)) - σ(j) + h * (&(m + j) * ρ)"))))
							}))
						arg.Fix("i")
						arg.Fix("r")
						indices := arg.Assume()
						parameters := arg.Have(
							"The slope and adjusted intercept are positive",
							"&0 < &(r + 1) * g ∧ &0 < (σ(r) - h * (&(m + r) * ρ)) / &b",
							ByArith(At(intercepts, arg.Term("r")), positive))
						slot := arg.Have(
							"The output index lies in the full range",
							"i < 2 * k + (2 * k - 1)",
							ByArith(indices))
						dominated := arg.Have(
							"This output line lies below the unit profile",
							Statement{
								Binders:    "∀ξ:(num → real).",
								Hypotheses: []string{"&0 < ξ(1)"},
								Conclusion: "&(r + 1) * g * ξ(1) - (σ(r) - h * (&(m + r) * ρ)) / &b ≤ ξ(1) * G(&1, i, ξ)",
							},
							Derive(func(arg *Argument) {
								arg.Fix("ξ")
								radius := arg.Assume()
								lower := arg.Have(
									"Select this term of the active supremum",
									"&(r + 1) * g * (&b * ξ(1)) - σ(r) + h * (&(m + r) * ρ) ≤ "+
										"sup(image(λj:num. &(j + 1) * g * (&b * ξ(1)) - σ(j) + h * (&(m + j) * ρ), {j:num | j < s}))",
									By(At(upper, arg.Term("ξ")), slot, indices))
								scale := arg.Have(
									"The rescaled radius is positive",
									"&0 < &b * ξ(1)",
									ByArith(positive, radius))
								normalize := arg.Have(
									"Undo the output depth normalization",
									"Q(ξ) * (&b * ξ(1)) = "+
										"max(&0, "+
										"    sup(image(λj:num. &(j + 1) * g * (&b * ξ(1)) - σ(j) + h * (&(m + j) * ρ), {j:num | j < s})))",
									ByArith(queriedDepth, scale))
								bound := arg.Have(
									"Divide the selected line by the scale",
									"&(r + 1) * g * ξ(1) - (σ(r) - h * (&(m + r) * ρ)) / &b ≤ ξ(1) * Q(ξ)",
									ByArith(normalize, lower, radius, positive))
								compare := arg.Have(
									"The unit output profile dominates the output depth",
									"Q(ξ) ≤ G(&1, i, ξ)",
									ByArith(excessDepth, familyAt, slot, indices))
								arg.Do(ByArith(compare, radius, lower, bound))
							}))
						arg.Do(ByArith(
							At(
								comparison,
								arg.Term("i"),
								arg.Term("&(r + 1) * g"),
								arg.Term("(σ(r) - h * (&(m + r) * ρ)) / &b"),
								arg.Term("W(r)")),
							At(ConvDepthDef, g, arg.Term("r")),
							levelsParts[1],
							parameters,
							dominated,
							slot,
							indices))
					}))
				arg.Fix("j")
				index := arg.Assume()
				_, address := arg.Obtain(
					"Locate a slot supplying the selected joint query",
					"∃i:num. "+
						"    i < 2 * k + (2 * k - 1) ∧ "+
						"    Iq(j) = I(i) ∧ "+
						"    (λz:D. fq(z, j)) = (λz:D. f(z, i)) ∧ "+
						"    window_probe_on(S, I(i), λz:D. Jq(z, j)) ∧ "+
						"    window_supplied(S, Z, λz:D. Jq(z, j), x(i))",
					Derive(func(arg *Argument) {
						arg.Cases(arg.Term("j < 2 * k * (s + 1)"))
						arg.When(
							"Decode a guarded input line",
							func(arg *Argument, holds Fact) {
								coordinates := arg.Have(
									"Recover the input and its line",
									"div(j, s + 1) < 2 * k ∧ rem(j, s + 1) < s + 1",
									ByArith(
										holds,
										index,
										gridParts[3],
										At(nat_div_mod.LessEqRightDivEq, arg.Term("s + 1"), arg.Term("j"), arg.Term("2 * k")),
										At(nat_div_mod.Division, arg.Term("j"), arg.Term("s + 1"))))
								arg.Take(arg.Term("div(j, s + 1)"))
								slot := arg.Have(
									"This is an input slot of the full list",
									"div(j, s + 1) < 2 * k + (2 * k - 1) ∧ div(j, s + 1) < 2 * k",
									ByArith(coordinates))
								reading := arg.Have(
									"Read the same sector and argument",
									"Iq(j) = I(div(j, s + 1)) ∧ (λz:D. fq(z, j)) = λz:D. f(z, div(j, s + 1))",
									ByArith(querySectors, sectors, readingsOf, queryArguments, holds, slot))
								probe := arg.Have(
									"Identify the corresponding input query",
									"(λz:D. Jq(z, j)) = "+
										"window_query(S, I(div(j, s + 1)), U(rem(j, s + 1)), depth_site(&0), conv_depth(g, rem(j, s + 1)))",
									ByArith(joint, sectors, holds, slot))
								arg.Do(ByArith(
									At(inputs, arg.Term("div(j, s + 1)"), arg.Term("rem(j, s + 1)")),
									slot,
									reading,
									probe,
									coordinates))
							})
						arg.Otherwise(
							"Decode an active output line",
							func(arg *Argument, fails Fact) {
								offset := arg.Have(
									"Subtract the full input block",
									"j - 2 * k * (s + 1) < (2 * k - 1) * s",
									ByArith(fails, index, gridParts[3]))
								coordinates := arg.Have(
									"Recover the coefficient and its active line",
									"div(j - 2 * k * (s + 1), s) < 2 * k - 1 ∧ rem(j - 2 * k * (s + 1), s) < s",
									ByArith(
										offset,
										gridParts[3],
										At(nat_div_mod.LessEqRightDivEq, s, arg.Term("j - 2 * k * (s + 1)"), arg.Term("2 * k - 1")),
										At(nat_div_mod.Division, arg.Term("j - 2 * k * (s + 1)"), s)))
								arg.Take(arg.Term("2 * k + div(j - 2 * k * (s + 1), s)"))
								slot := arg.Have(
									"Shift this coefficient to the output block",
									"2 * k + div(j - 2 * k * (s + 1), s) < 2 * k + (2 * k - 1) ∧ "+
										"¬(2 * k + div(j - 2 * k * (s + 1), s) < 2 * k)",
									ByArith(coordinates))
								reading := arg.Have(
									"Read the same sector and argument",
									"Iq(j) = I(2 * k + div(j - 2 * k * (s + 1), s)) ∧ "+
										"(λz:D. fq(z, j)) = λz:D. f(z, 2 * k + div(j - 2 * k * (s + 1), s))",
									ByArith(querySectors, sectors, readingsOf, queryArguments, fails, slot))
								probe := arg.Have(
									"Identify the corresponding output query",
									"(λz:D. Jq(z, j)) = "+
										"window_query(S, "+
										"    I(2 * k + div(j - 2 * k * (s + 1), s)), "+
										"    W(rem(j - 2 * k * (s + 1), s)), "+
										"    depth_site(&0), "+
										"    conv_depth(g, rem(j - 2 * k * (s + 1), s)))",
									Derive(func(arg *Argument) {
										arg.Do(Funext())
										z := arg.FixAs[D]("z")
										arg.Do(ByArith(
											joint,
											sectors,
											fails,
											slot,
											At(ConvQueryDef, S, z, W, I1, I2, s, g, arg.Term("j - 2 * k * (s + 1)"))))
									}))
								arg.Do(ByArith(
									At(
										outputs, arg.Term("2 * k + div(j - 2 * k * (s + 1), s)"), arg.Term("rem(j - 2 * k * (s + 1), s)")),
									probe,
									slot,
									coordinates,
									reading))
							})
					}))
				same := arg.Have(
					"The query reads the selected slot value",
					"(λz:D. fq(z, j)) = λz:D. f(z, i)",
					By(address))
				legalProbe := arg.Have(
					"Regard it as a limit probe",
					"probe_limit_on(S.filter, "+
						"    window_field(S), "+
						"    window_valuation(S), "+
						"    window_group(S), "+
						"    λz:D. Iq(j), "+
						"    λz:D. Jq(z, j))",
					By(address, tensor_window.WindowProbeOnDef))
				argument := arg.Have(
					"Read its argument in the fresh context",
					"probe_limit_argument(S.filter, K, window_group(S), λz:D. Iq(j), λz:D. fq(z, j))",
					Derive(func(arg *Argument) {
						arg.Do(same.Rw())
						arg.Do(ByArith(legal, address))
					}))
				supplied := arg.Have(
					"Carry this query reading to the attachment",
					"probe_limit_supplied(S.filter, "+
						"    window_field(S), "+
						"    window_valuation(S), "+
						"    window_price(S), "+
						"    Z, "+
						"    λz:D. Jq(z, j), "+
						"    probe_limit_carry(K, λz:D. λv:num. v, λz:D. fq(z, j)))",
					Derive(func(arg *Argument) {
						arg.Do(same.Rw())
						arg.Do(ByArith(
							address,
							carried,
							At(
								tensor_window.WindowSuppliedDef, S, arg.Term("Z"), arg.Term("λz:D. Jq(z, j)"), arg.Term("x(i)"))))
					}))
				arg.Do(By(argument, legalProbe, supplied))
			}))
		together := arg.Have(
			"Read every query together with the local tensor price",
			"{z:D | "+
				"    tensor_functional(window_field(S, z), window_valuation(S, z), window_price(S, z)) ∧ "+
				"    cone_context_on(window_field(S, z), window_valuation(S, z), K(z)) ∧ "+
				"    (∀j:num. "+
				"        j < 2 * k * (s + 1) + (2 * k - 1) * s ⇒ "+
				"        probe_on(window_field(S, z), "+
				"            window_valuation(S, z), "+
				"            window_group(S, z), "+
				"            Iq(j), "+
				"            Jq(z, j)) ∧ "+
				"        probe_argument(K(z), window_group(S, z), Iq(j), fq(z, j)))} ∈ "+
				"S.filter",
			By(
				system,
				legal,
				entries,
				At(
					probe_limit.ProbeLimitReadingsTogether,
					arg.Term("S.filter"),
					arg.Term("window_field(S)"),
					arg.Term("window_valuation(S)"),
					arg.Term("window_price(S)"),
					K,
					arg.Term("Jq"),
					arg.Term("fq"),
					arg.Term("λz:D. λj:num. window_group(S, z)"),
					arg.Term("λz:D. Iq"),
					arg.Term("2 * k * (s + 1) + (2 * k - 1) * s"))))
		simultaneous := arg.Have(
			"All query readings hold on a common large set",
			"{z:D | "+
				"    ∀j:num. "+
				"        j < 2 * k * (s + 1) + (2 * k - 1) * s ⇒ "+
				"        probe_on(window_field(S, z), "+
				"            window_valuation(S, z), "+
				"            window_group(S, z), "+
				"            Iq(j), "+
				"            Jq(z, j)) ∧ "+
				"        probe_argument(K(z), window_group(S, z), Iq(j), fq(z, j))} ∈ "+
				"S.filter",
			By(
				ultra,
				together,
				ultrafilter.UltraSuperset.At(
					arg.TermAs[Set[Set[D]]]("S.filter"),
					arg.TermAs[Set[D]](
						"{z:D | "+
							"    tensor_functional(window_field(S, z), window_valuation(S, z), window_price(S, z)) ∧ "+
							"    cone_context_on(window_field(S, z), window_valuation(S, z), K(z)) ∧ "+
							"    (∀j:num. "+
							"        j < 2 * k * (s + 1) + (2 * k - 1) * s ⇒ "+
							"        probe_on(window_field(S, z), "+
							"            window_valuation(S, z), "+
							"            window_group(S, z), "+
							"            Iq(j), "+
							"            Jq(z, j)) ∧ "+
							"        probe_argument(K(z), window_group(S, z), Iq(j), fq(z, j)))}"),
					arg.TermAs[Set[D]](
						"{z:D | "+
							"    ∀j:num. "+
							"        j < 2 * k * (s + 1) + (2 * k - 1) * s ⇒ "+
							"        probe_on(window_field(S, z), "+
							"            window_valuation(S, z), "+
							"            window_group(S, z), "+
							"            Iq(j), "+
							"            Jq(z, j)) ∧ "+
							"        probe_argument(K(z), window_group(S, z), Iq(j), fq(z, j))}"))))
		arg.Do(Simp(Fwd(ConvQueryCountDef), Fwd(ConvOutputCountDef)))
		arg.Show(
			"Read the joint query list from the profiles at one",
			ByArith(legal, attached, joint, querySectors, queryArguments, entries, current, simultaneous))
	}),
})}

// GridSupply — the list of the input queries of a block on the
// fresh context supplies the density profile of every input: on each input
// sector the query of a line is the probe of a positive-part line profile
// (LineProfile), the pointwise maximum of two supplied profiles
// is supplied, so the maximum over the s + 1 lines is, and the density
// profile lies below that maximum, its finite supremum being attained.
var GridSupply = gridSupplyThm{family.Add(registry.ProofEntry{
	Name: "GridSupply",
	Key:  "prop_42d0eb7c04e43e68",
	Reading: "S is the local limit system at the scale κ / b with an ultrafilter; K is the " +
		"fresh context of its blocks with k inputs on each of the two sectors and f their " +
		"readings; U and W are the multipliers of the levels at the scores σ of the grid, of " +
		"which the input multipliers U are read; Dp is the density profile of the input lines. " +
		"The query j of the list is the query of the input div(j, s + 1) on the line rem(j, s + 1).",
	Build: family.Theorem(Statement{
		Binders: "∀S:window_system(D). " +
			"∀K:(D → cone_context(rational_function(complex))). " +
			"∀k s:num. " +
			"∀I₁ I₂:prod(real, real). " +
			"∀U:(num → D → rational_function(complex)). " +
			"∀g:real. " +
			"∀Dp:((num → real) → real). " +
			"∀f:(D → num → (num → num) → num). " +
			"∀W:(num → D → rational_function(complex)). " +
			"∀b:num. " +
			"∀σ:(num → real). " +
			"∀h:real. " +
			"∀m:num. " +
			"∀ρ:real. " +
			"∀H:(site_tensor(complex, num → real) → real). " +
			"∀p:num. " +
			"∀κ:real.",
		Hypotheses: []string{
			"ultra_on(S.filter)",
			"K = λz:D. conv_fresh(S, z, k, I₁, I₂)",
			"f = λz:D. conv_readings(S, z, k)",
			"Dp = conv_density_profile(b, conv_envelope(g, s, σ))",
			"σ = conv_scores(g, ρ, m)",
			"0 < b",
			"local_limit_system(H, p, κ / &b, S)",
			"window_levels(S, U, W, σ, b, h, m, ρ, s)",
			"conv_grid(h, g, ρ, m, s)",
			"two_sectors(I₁, I₂)",
			"&0 < h",
		},
		Conclusion: "probe_limit_context(S.filter, window_field(S), window_valuation(S), K) ∧ " +
			"{z:D | " +
			"    ∀j:num. " +
			"        j < conv_query_count(k, s) ⇒ " +
			"        probe_on(window_field(S, z), " +
			"            window_valuation(S, z), " +
			"            window_group(S, z), " +
			"            conv_sector(k, I₁, I₂, div(j, s + 1)), " +
			"            window_query(S, " +
			"                conv_sector(k, I₁, I₂, div(j, s + 1)), " +
			"                U(rem(j, s + 1)), " +
			"                depth_site(&0), " +
			"                conv_depth(g, rem(j, s + 1)), " +
			"                z)) ∧ " +
			"        probe_argument(K(z), " +
			"            window_group(S, z), " +
			"            conv_sector(k, I₁, I₂, div(j, s + 1)), " +
			"            λy:(num → num). y(div(j, s + 1)))} ∈ " +
			"S.filter ∧ " +
			"{z:D | " +
			"    ∀j:num. " +
			"        j < 2 * k ⇒ " +
			"        probe_on(window_field(S, z), " +
			"            window_valuation(S, z), " +
			"            window_group(S, z), " +
			"            conv_sector(k, I₁, I₂, j), " +
			"            profile_probe(S, conv_sector(k, I₁, I₂, j), &0, Dp, z)) ∧ " +
			"        probe_argument(K(z), window_group(S, z), conv_sector(k, I₁, I₂, j), f(z, j))} ∈ " +
			"S.filter ∧ " +
			"(∀j:num. " +
			"    j < 2 * k ⇒ " +
			"    probe_limit_supplied(S.filter, " +
			"        window_field(S), " +
			"        window_valuation(S), " +
			"        window_price(S), " +
			"        λz:D. " +
			"            probe_list_attach(window_field(S, z), " +
			"                K(z), " +
			"                λr:num. " +
			"                    window_query(S, " +
			"                        conv_sector(k, I₁, I₂, div(r, s + 1)), " +
			"                        U(rem(r, s + 1)), " +
			"                        depth_site(&0), " +
			"                        conv_depth(g, rem(r, s + 1)), " +
			"                        z), " +
			"                λr:num. λy:(num → num). y(div(r, s + 1)), " +
			"                conv_query_count(k, s)), " +
			"        λz:D. profile_probe(S, conv_sector(k, I₁, I₂, j), &0, Dp, z), " +
			"        probe_limit_carry(K, λz:D. λv:num. v, λz:D. f(z, j))))",
	}, func(
		arg *Argument,
		S *Expr[WindowSystem[D]],
		K *Arrow[D, ConeContext[blockScalar]],
		k, s *Expr[Nat],
		I1, I2 *Expr[Prod[Real, Real]],
		U *Arrow[Nat, Fun[D, blockScalar]],
		g *Expr[Real],
		Dp *Arrow[Fun[Nat, Real], Real],
		f *Arrow[D, Fun[Nat, Fun[Fun[Nat, Nat], Nat]]],
		W *Arrow[Nat, Fun[D, blockScalar]],
		b *Expr[Nat],
		σ *Arrow[Nat, Real],
		h *Expr[Real],
		m *Expr[Nat],
		ρ *Expr[Real],
		H *Arrow[SiteTensor[Complex, Fun[Nat, Real]], Real],
		p *Expr[Nat],
		κ *Expr[Real],
		ultra, freshDef, readingsDef, density, scores, scale, local, levels, grid, sectorsOf, height Fact,
	) {
		levelsParts := arg.Conjuncts(
			arg.Unfolded(levels, WindowLevelsDef),
			"The input multipliers realize the guarded grid",
			"The output multipliers realize the active lines")
		gridParts := arg.Conjuncts(
			arg.Unfolded(grid, ConvGridDef),
			"The slope jump exceeds twice the height",
			"The spacing is positive",
			"The first index is positive",
			"There is an active line")
		readings := arg.Unfolded(readingsDef, ConvReadingsDef)
		intercept := arg.Unfolded(scores, ConvScoresDef)
		envelope := arg.Unfolded(arg.Unfolded(density, ConvDensityProfileDef), ConvEnvelopeDef)
		lineProfile := arg.Have(
			"Identify a query with its positive part profile",
			Statement{
				Binders: "∀T:prod(real, real). " +
					"∀r δ:real. " +
					"∀v:(D → set(prod((num → num) → complex, (num → num) → complex))).",
				Hypotheses: []string{"fst(T) < snd(T)", "&0 < r", "&0 < δ", "window_multiplier(S, v, δ)"},
				Conclusion: "window_probe_on(S, T, window_query(S, T, v, depth_site(&0), depth_site(r))) ∧ " +
					"momentum_profile(T, &0, λξ:(num → real). max(&0, (r * ξ(1) - δ) / ξ(1))) ∧ " +
					"window_equal(S, " +
					"    profile_probe(S, T, &0, λξ:(num → real). max(&0, (r * ξ(1) - δ) / ξ(1))), " +
					"    window_query(S, T, v, depth_site(&0), depth_site(r)))",
			},
			By(local, At(LineProfile, S, b, H, p, κ)))
		system := arg.Have(
			"Use the underlying limit system",
			"probe_limit_system(S.filter, window_field(S), window_valuation(S), window_price(S))",
			By(
				local,
				At(tensor_window.LocalLimitSystemDef, H, p, arg.Term("κ / &b"), S),
				At(tensor_window.WindowSystemLimit, H, p, S)))
		window := arg.Have(
			"The window system is an ultra window system",
			"ultra_window(S)",
			By(ultra, system, At(UltraWindowDef, S)))
		legal := arg.Have(
			"Read the arguments of every slot in the fresh context",
			"probe_limit_context(S.filter, window_field(S), window_valuation(S), K) ∧ "+
				"(∀j:num. "+
				"    j < 2 * k + (2 * k - 1) ⇒ "+
				"    probe_limit_argument(S.filter, "+
				"        K, "+
				"        window_group(S), "+
				"        λz:D. conv_slot_sector(k, I₁, I₂, j), "+
				"        λz:D. f(z, j)))",
			By(
				window,
				local,
				freshDef,
				readingsDef,
				sectorsOf,
				At(
					JointArguments,
					S,
					K,
					k,
					arg.Term("conv_slot_sector(k, I₁, I₂)"),
					f,
					I1,
					I2,
					b,
					H,
					p,
					κ)))
		profilesOn := arg.Have(
			"The common input depth defines a nonnegative profile in both sectors",
			Statement{
				Binders:    "∀j:num.",
				Hypotheses: []string{"j < 2 * k"},
				Conclusion: "fst(conv_sector(k, I₁, I₂, j)) < snd(conv_sector(k, I₁, I₂, j)) ∧ " +
					"momentum_profile(conv_sector(k, I₁, I₂, j), &0, Dp) ∧ " +
					"(∀α:real. " +
					"    &0 ≤ α ⇒ momentum_profile(conv_sector(k, I₁, I₂, j), &0, λξ:(num → real). α * Dp(ξ))) ∧ " +
					"(∀ξ:(num → real). &0 ≤ Dp(ξ))",
			},
			By(
				density,
				scores,
				scale,
				grid,
				height,
				sectorsOf,
				At(DepthProfiles, k, I1, I2, Dp, s, g, b, σ, h, m, ρ)))
		positive := arg.Have(
			"The scale and grid parameters are positive",
			"&0 < &b ∧ &0 < g ∧ &0 < h ∧ &0 < ρ",
			ByArith(scale, height, gridParts[0], gridParts[1]))
		lower := arg.Have(
			"Every input intercept has a positive lower bound",
			"∀j:num. &(j + 1) * g * ρ / &2 ≤ σ(j)",
			Derive(func(arg *Argument) {
				arg.Fix("j")
				factors := arg.Have(
					"The grid factor is at least one",
					"&1 ≤ &(2 * m + j) ∧ &0 ≤ &(j + 1) * g * ρ",
					ByArith(gridParts[2], positive))
				arg.Do(ByArith(
					factors,
					intercept,
					At(
						real_order_ring.LessEqMulRight,
						arg.Term("&1"),
						arg.Term("&(2 * m + j)"),
						arg.Term("&(j + 1) * g * ρ"))))
			}))
		lines := arg.Have(
			"Each input query has its corresponding line profile",
			Statement{
				Binders:    "∀j r:num.",
				Hypotheses: []string{"j < 2 * k", "r < s + 1"},
				Conclusion: "window_probe_on(S, " +
					"    conv_sector(k, I₁, I₂, j), " +
					"    window_query(S, conv_sector(k, I₁, I₂, j), U(r), depth_site(&0), conv_depth(g, r))) ∧ " +
					"momentum_profile(conv_sector(k, I₁, I₂, j), " +
					"    &0, " +
					"    λξ:(num → real). max(&0, (&(r + 1) * g * ξ(1) - σ(r) / (&2 * &b)) / ξ(1))) ∧ " +
					"window_equal(S, " +
					"    profile_probe(S, " +
					"        conv_sector(k, I₁, I₂, j), " +
					"        &0, " +
					"        λξ:(num → real). max(&0, (&(r + 1) * g * ξ(1) - σ(r) / (&2 * &b)) / ξ(1))), " +
					"    window_query(S, conv_sector(k, I₁, I₂, j), U(r), depth_site(&0), conv_depth(g, r)))",
			},
			Derive(func(arg *Argument) {
				arg.Fix("j")
				arg.Fix("r")
				indices := arg.Assume()
				parameters := arg.Have(
					"Its slope and normalized intercept are positive",
					"&0 < &(r + 1) * g ∧ &0 < σ(r) / (&2 * &b)",
					ByArith(At(lower, arg.Term("r")), positive))
				arg.Do(By(
					profilesOn,
					levelsParts[0],
					indices,
					parameters,
					At(ConvDepthDef, g, arg.Term("r")),
					At(
						lineProfile,
						arg.Term("conv_sector(k, I₁, I₂, j)"),
						arg.Term("&(r + 1) * g"),
						arg.Term("σ(r) / (&2 * &b)"),
						arg.Term("U(r)"))))
			}))
		inputArguments := arg.Have(
			"All inputs are legal arguments in their sectors",
			Statement{
				Binders:    "∀j:num.",
				Hypotheses: []string{"j < 2 * k"},
				Conclusion: "probe_limit_argument(S.filter, " +
					"    K, " +
					"    window_group(S), " +
					"    λz:D. conv_sector(k, I₁, I₂, j), " +
					"    λz:D. f(z, j))",
			},
			Derive(func(arg *Argument) {
				arg.Fix("j")
				index := arg.Assume()
				slot := arg.Have(
					"Read this sector in the full list",
					"j < 2 * k + (2 * k - 1) ∧ conv_slot_sector(k, I₁, I₂, j) = conv_sector(k, I₁, I₂, j)",
					Simp(Fwd(ConvSlotSectorDef)),
					ByArith(index))
				arg.Do(By(legal, slot))
			}))
		depthList := arg.Let(
			"Pd", arg.Term("λz:D. λj:num. profile_probe(S, conv_sector(k, I₁, I₂, j), &0, Dp, z)"))
		guarded := arg.Let(
			"Iqv",
			arg.Term(
				"λz:D. λr:num. "+
					"    window_query(S, "+
					"        conv_sector(k, I₁, I₂, div(r, s + 1)), "+
					"        U(rem(r, s + 1)), "+
					"        depth_site(&0), "+
					"        conv_depth(g, rem(r, s + 1)), "+
					"        z)"))
		coordinates := arg.Let("fi", arg.Term("λz:D. λr:num. λy:(num → num). y(div(r, s + 1))"))
		querySectors := arg.Let("Ii", arg.Term("λj:num. conv_sector(k, I₁, I₂, div(j, s + 1))"))
		attached := arg.Let(
			"Z", arg.Term("λz:D. probe_list_attach(window_field(S, z), K(z), Iqv(z), fi(z), 2 * k * (s + 1))"))
		carried := arg.Let("x", arg.Term("λj:num. probe_limit_carry(K, λz:D. λv:num. v, λz:D. f(z, j))"))
		queries := arg.Have(
			"Read the whole guarded query list",
			"{z:D | "+
				"    ∀j:num. "+
				"        j < 2 * k * (s + 1) ⇒ "+
				"        probe_on(window_field(S, z), "+
				"            window_valuation(S, z), "+
				"            window_group(S, z), "+
				"            Ii(j), "+
				"            Iqv(z, j)) ∧ "+
				"        probe_argument(K(z), window_group(S, z), Ii(j), fi(z, j))} ∈ "+
				"S.filter",
			Derive(func(arg *Argument) {
				entries := arg.Have(
					"Each line has its designated coordinate as an argument",
					Statement{
						Binders:    "∀j:num.",
						Hypotheses: []string{"j < 2 * k * (s + 1)"},
						Conclusion: "probe_limit_on(S.filter, " +
							"    window_field(S), " +
							"    window_valuation(S), " +
							"    window_group(S), " +
							"    λz:D. Ii(j), " +
							"    λz:D. Iqv(z, j)) ∧ " +
							"probe_limit_argument(S.filter, K, window_group(S), λz:D. Ii(j), λz:D. fi(z, j))",
					},
					Derive(func(arg *Argument) {
						arg.Fix("j")
						index := arg.Assume()
						address := arg.Have(
							"Recover the slot and the line",
							"div(j, s + 1) < 2 * k ∧ rem(j, s + 1) < s + 1",
							ByArith(
								gridParts[3],
								index,
								At(nat_div_mod.LessEqRightDivEq, arg.Term("s + 1"), arg.Term("j"), arg.Term("2 * k")),
								At(nat_div_mod.Division, arg.Term("j"), arg.Term("s + 1"))))
						identify := arg.Have(
							"Read its input coordinate",
							"(λz:D. fi(z, j)) = λz:D. f(z, div(j, s + 1))",
							ByArith(address, coordinates, readings))
						probe := arg.Have(
							"The selected line gives a window probe",
							"window_probe_on(S, Ii(j), λz:D. Iqv(z, j))",
							ByArith(
								At(lines, arg.Term("div(j, s + 1)"), arg.Term("rem(j, s + 1)")),
								address,
								guarded,
								querySectors))
						arg.Do(identify.Rw())
						arg.Do(ByArith(
							At(inputArguments, arg.Term("div(j, s + 1)")),
							querySectors,
							address,
							probe,
							tensor_window.WindowProbeOnDef))
					}))
				together := arg.Have(
					"Collect the readings with the local tensor price",
					"{z:D | "+
						"    tensor_functional(window_field(S, z), window_valuation(S, z), window_price(S, z)) ∧ "+
						"    cone_context_on(window_field(S, z), window_valuation(S, z), K(z)) ∧ "+
						"    (∀j:num. "+
						"        j < 2 * k * (s + 1) ⇒ "+
						"        probe_on(window_field(S, z), "+
						"            window_valuation(S, z), "+
						"            window_group(S, z), "+
						"            Ii(j), "+
						"            Iqv(z, j)) ∧ "+
						"        probe_argument(K(z), window_group(S, z), Ii(j), fi(z, j)))} ∈ "+
						"S.filter",
					By(
						legal,
						system,
						entries,
						At(
							probe_limit.ProbeLimitReadingsTogether,
							arg.Term("S.filter"),
							arg.Term("window_field(S)"),
							arg.Term("window_valuation(S)"),
							arg.Term("window_price(S)"),
							K,
							arg.Term("Iqv"),
							arg.Term("fi"),
							arg.Term("λz:D. λj:num. window_group(S, z)"),
							arg.Term("λz:D. λj:num. Ii(j)"),
							arg.Term("2 * k * (s + 1)"))))
				arg.Show(
					"Retain only the query readings",
					By(
						ultra,
						together,
						ultrafilter.UltraSuperset.At(
							arg.TermAs[Set[Set[D]]]("S.filter"),
							arg.TermAs[Set[D]](
								"{z:D | "+
									"    tensor_functional(window_field(S, z), window_valuation(S, z), window_price(S, z)) ∧ "+
									"    cone_context_on(window_field(S, z), window_valuation(S, z), K(z)) ∧ "+
									"    (∀j:num. "+
									"        j < 2 * k * (s + 1) ⇒ "+
									"        probe_on(window_field(S, z), "+
									"            window_valuation(S, z), "+
									"            window_group(S, z), "+
									"            Ii(j), "+
									"            Iqv(z, j)) ∧ "+
									"        probe_argument(K(z), window_group(S, z), Ii(j), fi(z, j)))}"),
							arg.TermAs[Set[D]](
								"{z:D | "+
									"    ∀j:num. "+
									"        j < 2 * k * (s + 1) ⇒ "+
									"        probe_on(window_field(S, z), "+
									"            window_valuation(S, z), "+
									"            window_group(S, z), "+
									"            Ii(j), "+
									"            Iqv(z, j)) ∧ "+
									"        probe_argument(K(z), window_group(S, z), Ii(j), fi(z, j))}"))))
			}))
		depths := arg.Have(
			"Read the input depth profiles simultaneously",
			"{z:D | "+
				"    ∀j:num. "+
				"        j < 2 * k ⇒ "+
				"        probe_on(window_field(S, z), "+
				"            window_valuation(S, z), "+
				"            window_group(S, z), "+
				"            conv_sector(k, I₁, I₂, j), "+
				"            Pd(z, j)) ∧ "+
				"        probe_argument(K(z), window_group(S, z), conv_sector(k, I₁, I₂, j), f(z, j))} ∈ "+
				"S.filter",
			Derive(func(arg *Argument) {
				entries := arg.Have(
					"Each depth probe reads its input coordinate",
					Statement{
						Binders:    "∀j:num.",
						Hypotheses: []string{"j < 2 * k"},
						Conclusion: "probe_limit_on(S.filter, " +
							"    window_field(S), " +
							"    window_valuation(S), " +
							"    window_group(S), " +
							"    λz:D. conv_sector(k, I₁, I₂, j), " +
							"    λz:D. Pd(z, j)) ∧ " +
							"probe_limit_argument(S.filter, " +
							"    K, " +
							"    window_group(S), " +
							"    λz:D. conv_sector(k, I₁, I₂, j), " +
							"    λz:D. f(z, j))",
					},
					Derive(func(arg *Argument) {
						arg.Fix("j")
						index := arg.Assume()
						probe := arg.Have(
							"The depth profile gives a window probe",
							"window_probe_on(S, "+
								"    conv_sector(k, I₁, I₂, j), "+
								"    profile_probe(S, conv_sector(k, I₁, I₂, j), &0, Dp))",
							By(
								local,
								profilesOn,
								index,
								At(
									momentum_profile.ProfileProbeOn,
									H,
									p,
									arg.Term("κ / &b"),
									S,
									arg.Term("conv_sector(k, I₁, I₂, j)"),
									arg.Term("&0"),
									Dp)))
						identify := arg.Have(
							"This probe occurs in the depth list",
							"window_probe_on(S, conv_sector(k, I₁, I₂, j), λz:D. Pd(z, j))",
							ByArith(probe, depthList))
						arg.Do(By(inputArguments, index, identify, tensor_window.WindowProbeOnDef))
					}))
				together := arg.Have(
					"Impose all readings with the local tensor price",
					"{z:D | "+
						"    tensor_functional(window_field(S, z), window_valuation(S, z), window_price(S, z)) ∧ "+
						"    cone_context_on(window_field(S, z), window_valuation(S, z), K(z)) ∧ "+
						"    (∀j:num. "+
						"        j < 2 * k ⇒ "+
						"        probe_on(window_field(S, z), "+
						"            window_valuation(S, z), "+
						"            window_group(S, z), "+
						"            conv_sector(k, I₁, I₂, j), "+
						"            Pd(z, j)) ∧ "+
						"        probe_argument(K(z), window_group(S, z), conv_sector(k, I₁, I₂, j), f(z, j)))} ∈ "+
						"S.filter",
					By(
						legal,
						system,
						entries,
						At(
							probe_limit.ProbeLimitReadingsTogether,
							arg.Term("S.filter"),
							arg.Term("window_field(S)"),
							arg.Term("window_valuation(S)"),
							arg.Term("window_price(S)"),
							K,
							arg.Term("Pd"),
							f,
							arg.Term("λz:D. λj:num. window_group(S, z)"),
							arg.Term("λz:D. λj:num. conv_sector(k, I₁, I₂, j)"),
							arg.Term("2 * k"))))
				arg.Show(
					"Retain the depth readings",
					By(
						ultra,
						together,
						ultrafilter.UltraSuperset.At(
							arg.TermAs[Set[Set[D]]]("S.filter"),
							arg.TermAs[Set[D]](
								"{z:D | "+
									"    tensor_functional(window_field(S, z), window_valuation(S, z), window_price(S, z)) ∧ "+
									"    cone_context_on(window_field(S, z), window_valuation(S, z), K(z)) ∧ "+
									"    (∀j:num. "+
									"        j < 2 * k ⇒ "+
									"        probe_on(window_field(S, z), "+
									"            window_valuation(S, z), "+
									"            window_group(S, z), "+
									"            conv_sector(k, I₁, I₂, j), "+
									"            Pd(z, j)) ∧ "+
									"        probe_argument(K(z), window_group(S, z), conv_sector(k, I₁, I₂, j), f(z, j)))}"),
							arg.TermAs[Set[D]](
								"{z:D | "+
									"    ∀j:num. "+
									"        j < 2 * k ⇒ "+
									"        probe_on(window_field(S, z), "+
									"            window_valuation(S, z), "+
									"            window_group(S, z), "+
									"            conv_sector(k, I₁, I₂, j), "+
									"            Pd(z, j)) ∧ "+
									"        probe_argument(K(z), window_group(S, z), conv_sector(k, I₁, I₂, j), f(z, j))}"))))
			}))
		extension := arg.Have(
			"Attach the guarded queries to the fresh context",
			"probe_limit_extension(S.filter, window_field(S), window_valuation(S), K, Z, λz:D. λv:num. v) ∧ "+
				"(∀j:num. "+
				"    j < 2 * k * (s + 1) ⇒ "+
				"    probe_limit_supplied(S.filter, "+
				"        window_field(S), "+
				"        window_valuation(S), "+
				"        window_price(S), "+
				"        Z, "+
				"        λz:D. Iqv(z, j), "+
				"        probe_limit_carry(K, λz:D. λv:num. v, λz:D. fi(z, j))))",
			By(
				system,
				legal,
				attached,
				queries,
				At(
					probe_limit.ProbeLimitListSelfSupply,
					arg.Term("S.filter"),
					arg.Term("window_field(S)"),
					arg.Term("window_valuation(S)"),
					arg.Term("window_price(S)"),
					K,
					arg.Term("Iqv"),
					arg.Term("fi"),
					arg.Term("λz:D. λj:num. window_group(S, z)"),
					arg.Term("λz:D. Ii"),
					arg.Term("2 * k * (s + 1)"))))
		context := arg.Have(
			"This gives a window context",
			"window_context(S, Z)",
			By(
				ultra,
				extension,
				At(
					probe_limit.ProbeLimitExtensionTarget,
					arg.Term("S.filter"),
					arg.Term("window_field(S)"),
					arg.Term("window_valuation(S)"),
					K,
					arg.Term("Z"),
					arg.Term("λz:D. λv:num. v")),
				tensor_window.WindowContextDef))
		supplied := arg.Have(
			"The attached queries supply the input depth in every slot",
			Statement{
				Binders:    "∀j:num.",
				Hypotheses: []string{"j < 2 * k"},
				Conclusion: "window_supplied(S, Z, profile_probe(S, conv_sector(k, I₁, I₂, j), &0, Dp), x(j))",
			},
			Derive(func(arg *Argument) {
				arg.Fix("j")
				input := arg.Assume()
				localSystem := arg.Have(
					"Read the underlying window system",
					"window_system_on(H, p, S)",
					By(local, At(tensor_window.LocalLimitSystemDef, H, p, arg.Term("κ / &b"), S)))
				familyOn := arg.Have(
					"Use its profile family",
					"profile_family(S, profile_probe(S))",
					By(local, At(momentum_profile.ProfileTheorem, H, p, arg.Term("κ / &b"), S)))
				admissible := arg.Have(
					"The depth is a profile in this sector",
					"fst(conv_sector(k, I₁, I₂, j)) < snd(conv_sector(k, I₁, I₂, j)) ∧ "+
						"momentum_profile(conv_sector(k, I₁, I₂, j), &0, Dp)",
					By(profilesOn, input))
				value := arg.Have(
					"Carry the input coordinate into the attachment",
					"window_value(S, Z, conv_sector(k, I₁, I₂, j), x(j))",
					By(
						ultra,
						extension,
						inputArguments,
						input,
						carried,
						At(
							probe_limit.ProbeLimitArgumentCarry,
							arg.Term("S.filter"),
							arg.Term("window_field(S)"),
							arg.Term("window_valuation(S)"),
							K,
							arg.Term("Z"),
							arg.Term("λz:D. λv:num. v"),
							arg.Term("window_group(S)"),
							arg.Term("λz:D. conv_sector(k, I₁, I₂, j)"),
							arg.Term("λz:D. f(z, j)")),
						At(
							tensor_window.WindowValueDef,
							S,
							arg.Term("Z"),
							arg.Term("conv_sector(k, I₁, I₂, j)"),
							arg.Term("x(j)"))))
				lineSupply := arg.Have(
					"Each query supplies its line profile at this coordinate",
					Statement{
						Binders:    "∀r:num.",
						Hypotheses: []string{"r < s + 1"},
						Conclusion: "momentum_profile(conv_sector(k, I₁, I₂, j), " +
							"    &0, " +
							"    λξ:(num → real). max(&0, (&(r + 1) * g * ξ(1) - σ(r) / (&2 * &b)) / ξ(1))) ∧ " +
							"window_supplied(S, " +
							"    Z, " +
							"    profile_probe(S, " +
							"        conv_sector(k, I₁, I₂, j), " +
							"        &0, " +
							"        λξ:(num → real). max(&0, (&(r + 1) * g * ξ(1) - σ(r) / (&2 * &b)) / ξ(1))), " +
							"    x(j))",
					},
					Derive(func(arg *Argument) {
						arg.Fix("r")
						line := arg.Assume()
						recover := arg.Have(
							"Divide the flattened index into its input and line",
							"div(j * (s + 1) + r, s + 1) = j ∧ rem(j * (s + 1) + r, s + 1) = r ∧ s + 1 ≠ 0",
							ByArith(line, At(nat_div_mod.DivModMultAdd, arg.Term("s + 1"), arg.Term("r"), arg.Term("j"))))
						index := arg.Have(
							"The flattened index lies in the guarded block",
							"j * (s + 1) + r < 2 * k * (s + 1)",
							ByArith(
								input,
								recover,
								At(
									nat_div_mod.LessEqRightDivEq, arg.Term("s + 1"), arg.Term("j * (s + 1) + r"), arg.Term("2 * k"))))
						entry := arg.Have(
							"The attachment supplies the corresponding entry",
							"probe_limit_supplied(S.filter, "+
								"    window_field(S), "+
								"    window_valuation(S), "+
								"    window_price(S), "+
								"    Z, "+
								"    λz:D. Iqv(z, j * (s + 1) + r), "+
								"    probe_limit_carry(K, λz:D. λv:num. v, λz:D. fi(z, j * (s + 1) + r)))",
							By(extension, index))
						identify := arg.Have(
							"This entry is the selected line query",
							"(λz:D. Iqv(z, j * (s + 1) + r)) = "+
								"window_query(S, conv_sector(k, I₁, I₂, j), U(r), depth_site(&0), conv_depth(g, r))",
							ByArith(recover, guarded, querySectors))
						coordinate := arg.Have(
							"Its value is the carried input",
							"probe_limit_carry(K, λz:D. λv:num. v, λz:D. fi(z, j * (s + 1) + r)) = x(j)",
							ByArith(recover, readings, coordinates, carried, input))
						query := arg.Have(
							"The query is supplied at this input",
							"window_supplied(S, "+
								"    Z, "+
								"    window_query(S, conv_sector(k, I₁, I₂, j), U(r), depth_site(&0), conv_depth(g, r)), "+
								"    x(j))",
							By(
								entry,
								identify,
								coordinate,
								At(
									tensor_window.WindowSuppliedDef,
									S,
									arg.Term("Z"),
									arg.Term("window_query(S, conv_sector(k, I₁, I₂, j), U(r), depth_site(&0), conv_depth(g, r))"),
									arg.Term("x(j)"))))
						legalQuery := arg.Have(
							"The selected multiplier gives a window query",
							"window_probe_on(S, "+
								"    conv_sector(k, I₁, I₂, j), "+
								"    window_query(S, conv_sector(k, I₁, I₂, j), U(r), depth_site(&0), conv_depth(g, r))) ∧ "+
								"momentum_profile(conv_sector(k, I₁, I₂, j), "+
								"    &0, "+
								"    λξ:(num → real). max(&0, (&(r + 1) * g * ξ(1) - σ(r) / (&2 * &b)) / ξ(1))) ∧ "+
								"window_equal(S, "+
								"    profile_probe(S, "+
								"        conv_sector(k, I₁, I₂, j), "+
								"        &0, "+
								"        λξ:(num → real). max(&0, (&(r + 1) * g * ξ(1) - σ(r) / (&2 * &b)) / ξ(1))), "+
								"    window_query(S, conv_sector(k, I₁, I₂, j), U(r), depth_site(&0), conv_depth(g, r)))",
							By(lines, line, input))
						legalProfile := arg.Have(
							"Its line profile is a window probe",
							"window_probe_on(S, "+
								"    conv_sector(k, I₁, I₂, j), "+
								"    profile_probe(S, "+
								"        conv_sector(k, I₁, I₂, j), "+
								"        &0, "+
								"        λξ:(num → real). max(&0, (&(r + 1) * g * ξ(1) - σ(r) / (&2 * &b)) / ξ(1))))",
							By(
								legalQuery,
								familyOn,
								admissible,
								At(tensor_window.ProfileFamilyDef, S, arg.Term("profile_probe(S)"))))
						arg.Do(By(
							localSystem,
							value,
							context,
							query,
							legalQuery,
							legalProfile,
							At(
								tensor_window.WindowOrderSupplied,
								H,
								p,
								S,
								arg.Term("Z"),
								arg.Term("conv_sector(k, I₁, I₂, j)"),
								arg.Term("x(j)"),
								arg.Term("window_query(S, conv_sector(k, I₁, I₂, j), U(r), depth_site(&0), conv_depth(g, r))"),
								arg.Term(
									"profile_probe(S, "+
										"    conv_sector(k, I₁, I₂, j), "+
										"    &0, "+
										"    λξ:(num → real). max(&0, (&(r + 1) * g * ξ(1) - σ(r) / (&2 * &b)) / ξ(1)))")),
							At(
								tensor_window.WindowEqualDef,
								S,
								arg.Term(
									"profile_probe(S, "+
										"    conv_sector(k, I₁, I₂, j), "+
										"    &0, "+
										"    λξ:(num → real). max(&0, (&(r + 1) * g * ξ(1) - σ(r) / (&2 * &b)) / ξ(1)))"),
								arg.Term("window_query(S, conv_sector(k, I₁, I₂, j), U(r), depth_site(&0), conv_depth(g, r))"))))
					}))
				closed := arg.Have(
					"Two supplied profiles also supply their pointwise maximum",
					Statement{
						Binders: "∀F G:((num → real) → real).",
						Hypotheses: []string{
							"momentum_profile(conv_sector(k, I₁, I₂, j), &0, F)",
							"window_supplied(S, Z, profile_probe(S, conv_sector(k, I₁, I₂, j), &0, F), x(j))",
							"momentum_profile(conv_sector(k, I₁, I₂, j), &0, G)",
							"window_supplied(S, Z, profile_probe(S, conv_sector(k, I₁, I₂, j), &0, G), x(j))",
						},
						Conclusion: "momentum_profile(conv_sector(k, I₁, I₂, j), &0, λξ:(num → real). max(F(ξ), G(ξ))) ∧ " +
							"window_supplied(S, " +
							"    Z, " +
							"    profile_probe(S, conv_sector(k, I₁, I₂, j), &0, λξ:(num → real). max(F(ξ), G(ξ))), " +
							"    x(j))",
					},
					Derive(func(arg *Argument) {
						arg.Fix("F")
						arg.Fix("G")
						pair := arg.Assume()
						maximum := arg.Have(
							"The maximum is an admissible profile",
							"momentum_profile(conv_sector(k, I₁, I₂, j), &0, λξ:(num → real). max(F(ξ), G(ξ)))",
							Derive(func(arg *Argument) {
								left := arg.Have(
									"Read the measurability and bounds for the first profile",
									"real_measurable(vec_plane, "+
										"    borel_sets(euclidean_topology(2)), "+
										"    λξ:(num → real). COND(ξ ∈ momentum_cone(conv_sector(k, I₁, I₂, j)), F(ξ), &0)) ∧ "+
										"(∃M:real. ∀ξ:(num → real). "+
										"    ξ ∈ momentum_cone(conv_sector(k, I₁, I₂, j)) ∧ &0 < ξ(1) ⇒ &0 ≤ F(ξ) ∧ F(ξ) ≤ M) ∧ "+
										"(∃δ:real. "+
										"    &0 < δ ∧ "+
										"    (∀ξ:(num → real). "+
										"        ξ ∈ momentum_cone(conv_sector(k, I₁, I₂, j)) ∧ &0 < ξ(1) ∧ ξ(1) < δ ⇒ F(ξ) = &0))",
									By(
										pair,
										At(
											tensor_window.MomentumProfileDef,
											arg.Term("conv_sector(k, I₁, I₂, j)"),
											arg.Term("&0"),
											arg.Term("F"))))
								right := arg.Have(
									"Read the corresponding data for the second",
									"real_measurable(vec_plane, "+
										"    borel_sets(euclidean_topology(2)), "+
										"    λξ:(num → real). COND(ξ ∈ momentum_cone(conv_sector(k, I₁, I₂, j)), G(ξ), &0)) ∧ "+
										"(∃M:real. ∀ξ:(num → real). "+
										"    ξ ∈ momentum_cone(conv_sector(k, I₁, I₂, j)) ∧ &0 < ξ(1) ⇒ &0 ≤ G(ξ) ∧ G(ξ) ≤ M) ∧ "+
										"(∃δ:real. "+
										"    &0 < δ ∧ "+
										"    (∀ξ:(num → real). "+
										"        ξ ∈ momentum_cone(conv_sector(k, I₁, I₂, j)) ∧ &0 < ξ(1) ∧ ξ(1) < δ ⇒ G(ξ) = &0))",
									By(
										pair,
										At(
											tensor_window.MomentumProfileDef,
											arg.Term("conv_sector(k, I₁, I₂, j)"),
											arg.Term("&0"),
											arg.Term("G"))))
								sigma := arg.Have(
									"Use the Borel sigma algebra of the plane",
									"sigma_algebra_on(vec_plane, borel_sets(euclidean_topology(2)))",
									By(At(product_coordinates.BorelSetsSigmaAlgebra, arg.Term("2")), euclidean.VecPlaneDef))
								measurable := arg.Have(
									"Take the measurable maximum of the restrictions",
									"real_measurable(vec_plane, "+
										"    borel_sets(euclidean_topology(2)), "+
										"    λξ:(num → real). "+
										"        max(COND(ξ ∈ momentum_cone(conv_sector(k, I₁, I₂, j)), F(ξ), &0), "+
										"            COND(ξ ∈ momentum_cone(conv_sector(k, I₁, I₂, j)), G(ξ), &0)))",
									By(
										sigma,
										left,
										right,
										At(
											measurable_function.RealMeasurableMax,
											arg.Term("vec_plane"),
											arg.Term("borel_sets(euclidean_topology(2))"),
											arg.Term("λξ:(num → real). COND(ξ ∈ momentum_cone(conv_sector(k, I₁, I₂, j)), F(ξ), &0)"),
											arg.Term("λξ:(num → real). COND(ξ ∈ momentum_cone(conv_sector(k, I₁, I₂, j)), G(ξ), &0)"))))
								commute := arg.Have(
									"Restriction commutes with taking the maximum",
									"(λξ:(num → real). "+
										"    max(COND(ξ ∈ momentum_cone(conv_sector(k, I₁, I₂, j)), F(ξ), &0), "+
										"        COND(ξ ∈ momentum_cone(conv_sector(k, I₁, I₂, j)), G(ξ), &0))) = "+
										"λξ:(num → real). COND(ξ ∈ momentum_cone(conv_sector(k, I₁, I₂, j)), max(F(ξ), G(ξ)), &0)",
									Derive(func(arg *Argument) {
										arg.Do(Funext())
										arg.Do(ByArith())
									}))
								bounds := arg.Have(
									"Combine upper bounds and neighborhoods of zero",
									"(∃M:real. ∀ξ:(num → real). "+
										"    ξ ∈ momentum_cone(conv_sector(k, I₁, I₂, j)) ∧ &0 < ξ(1) ⇒ "+
										"    &0 ≤ max(F(ξ), G(ξ)) ∧ max(F(ξ), G(ξ)) ≤ M) ∧ "+
										"(∃δ:real. "+
										"    &0 < δ ∧ "+
										"    (∀ξ:(num → real). "+
										"        ξ ∈ momentum_cone(conv_sector(k, I₁, I₂, j)) ∧ &0 < ξ(1) ∧ ξ(1) < δ ⇒ "+
										"        max(F(ξ), G(ξ)) = &0))",
									Derive(func(arg *Argument) {
										leftData := arg.Conjuncts(
											left,
											"The restricted profile is measurable",
											"There is a uniform bound",
											"The profile vanishes near zero")
										_, leftBound := arg.Unpack(leftData[1])
										_, leftCutoff := arg.Unpack(leftData[2])
										rightData := arg.Conjuncts(
											right,
											"The restricted profile is measurable",
											"There is a uniform bound",
											"The profile vanishes near zero")
										_, rightBound := arg.Unpack(rightData[1])
										_, rightCutoff := arg.Unpack(rightData[2])
										arg.Do(SplitConj(Case(
											"Take the larger upper bound",
											Derive(func(arg *Argument) {
												arg.Take(arg.Term("max(M₀, M₁)"))
												arg.Do(ByArith(leftBound, rightBound))
											})), Case(
											"Use the smaller cutoff",
											Derive(func(arg *Argument) {
												arg.Take(arg.Term("min(δ₀, δ₁)"))
												arg.Do(ByArith(leftCutoff, rightCutoff))
											}))))
									}))
								restricted := arg.Have(
									"The restricted maximum is measurable",
									"real_measurable(vec_plane, "+
										"    borel_sets(euclidean_topology(2)), "+
										"    λξ:(num → real). COND(ξ ∈ momentum_cone(conv_sector(k, I₁, I₂, j)), max(F(ξ), G(ξ)), &0))",
									By(commute, measurable))
								arg.Do(ByArith(
									bounds,
									restricted,
									At(
										tensor_window.MomentumProfileDef,
										arg.Term("conv_sector(k, I₁, I₂, j)"),
										arg.Term("&0"),
										arg.Term("λξ:(num → real). max(F(ξ), G(ξ))"))))
							}))
						probe := arg.Have(
							"The maximum defines a window probe",
							"window_probe_on(S, "+
								"    conv_sector(k, I₁, I₂, j), "+
								"    profile_probe(S, conv_sector(k, I₁, I₂, j), &0, F)) ∧ "+
								"window_probe_on(S, "+
								"    conv_sector(k, I₁, I₂, j), "+
								"    profile_probe(S, conv_sector(k, I₁, I₂, j), &0, G)) ∧ "+
								"window_probe_on(S, "+
								"    conv_sector(k, I₁, I₂, j), "+
								"    profile_probe(S, conv_sector(k, I₁, I₂, j), &0, λξ:(num → real). max(F(ξ), G(ξ))))",
							By(
								pair,
								maximum,
								admissible,
								familyOn,
								At(tensor_window.ProfileFamilyDef, S, arg.Term("profile_probe(S)"))))
						probes := arg.Have(
							"Both factors are valid and supplied",
							"window_probe_on(S, "+
								"    conv_sector(k, I₁, I₂, j), "+
								"    window_join(S, "+
								"        profile_probe(S, conv_sector(k, I₁, I₂, j), &0, F), "+
								"        profile_probe(S, conv_sector(k, I₁, I₂, j), &0, G))) ∧ "+
								"window_supplied(S, "+
								"    Z, "+
								"    window_join(S, "+
								"        profile_probe(S, conv_sector(k, I₁, I₂, j), &0, F), "+
								"        profile_probe(S, conv_sector(k, I₁, I₂, j), &0, G)), "+
								"    x(j))",
							By(
								probe,
								localSystem,
								context,
								value,
								pair,
								maximum,
								At(
									tensor_window.WindowJoinProbeOn,
									H,
									p,
									S,
									arg.Term("conv_sector(k, I₁, I₂, j)"),
									arg.Term("profile_probe(S, conv_sector(k, I₁, I₂, j), &0, F)"),
									arg.Term("profile_probe(S, conv_sector(k, I₁, I₂, j), &0, G)")),
								At(
									tensor_window.WindowJoinSupplied,
									H,
									p,
									S,
									arg.Term("Z"),
									arg.Term("conv_sector(k, I₁, I₂, j)"),
									arg.Term("x(j)"),
									arg.Term("profile_probe(S, conv_sector(k, I₁, I₂, j), &0, F)"),
									arg.Term("profile_probe(S, conv_sector(k, I₁, I₂, j), &0, G)"))))
						equal := arg.Have(
							"The maximum profile represents the joined probe",
							"window_equal(S, "+
								"    profile_probe(S, conv_sector(k, I₁, I₂, j), &0, λξ:(num → real). max(F(ξ), G(ξ))), "+
								"    window_join(S, "+
								"        profile_probe(S, conv_sector(k, I₁, I₂, j), &0, F), "+
								"        profile_probe(S, conv_sector(k, I₁, I₂, j), &0, G)))",
							By(
								pair,
								maximum,
								admissible,
								familyOn,
								At(tensor_window.ProfileFamilyDef, S, arg.Term("profile_probe(S)"))))
						arg.Do(By(
							equal,
							value,
							context,
							localSystem,
							pair,
							probe,
							probes,
							maximum,
							At(
								tensor_window.WindowOrderSupplied,
								H,
								p,
								S,
								arg.Term("Z"),
								arg.Term("conv_sector(k, I₁, I₂, j)"),
								arg.Term("x(j)"),
								arg.Term(
									"window_join(S, "+
										"    profile_probe(S, conv_sector(k, I₁, I₂, j), &0, F), "+
										"    profile_probe(S, conv_sector(k, I₁, I₂, j), &0, G))"),
								arg.Term("profile_probe(S, conv_sector(k, I₁, I₂, j), &0, λξ:(num → real). max(F(ξ), G(ξ)))")),
							At(
								tensor_window.WindowEqualDef,
								S,
								arg.Term("profile_probe(S, conv_sector(k, I₁, I₂, j), &0, λξ:(num → real). max(F(ξ), G(ξ)))"),
								arg.Term(
									"window_join(S, "+
										"    profile_probe(S, conv_sector(k, I₁, I₂, j), &0, F), "+
										"    profile_probe(S, conv_sector(k, I₁, I₂, j), &0, G))"))))
					}))
				prefix := arg.Have(
					"Each prefix supplies a nonnegative profile dominating its lines",
					Statement{
						Binders:    "∀q:num.",
						Hypotheses: []string{"q ≤ s + 1"},
						Conclusion: "∃D₁:((num → real) → real). " +
							"    momentum_profile(conv_sector(k, I₁, I₂, j), &0, D₁) ∧ " +
							"    window_supplied(S, Z, profile_probe(S, conv_sector(k, I₁, I₂, j), &0, D₁), x(j)) ∧ " +
							"    (∀ξ:(num → real). &0 ≤ D₁(ξ)) ∧ " +
							"    (∀r:num. ∀ξ:(num → real). " +
							"        r < q ∧ &0 < ξ(1) ⇒ (&(r + 1) * g * ξ(1) - σ(r) / (&2 * &b)) / ξ(1) ≤ D₁(ξ))",
					},
					Derive(func(arg *Argument) {
						arg.Fix("q")
						arg.Induct(arg.Term("q"))
						arg.Base(
							"Start with the first line",
							func(arg *Argument) {
								arg.Assume()
								arg.Take(arg.Term("λξ:(num → real). max(&0, (&(0 + 1) * g * ξ(1) - σ(0) / (&2 * &b)) / ξ(1))"))
								arg.Do(ByArith(At(lineSupply, arg.Term("0")), gridParts[3]))
							})
						arg.Step(
							"Take the maximum with the next line",
							func(arg *Argument, previous Fact) {
								length := arg.Assume()
								indices := arg.Have(
									"Both the next index and the preceding prefix are admissible",
									"q < s + 1 ∧ q ≤ s + 1",
									ByArith(length))
								_, earlier := arg.Obtain(
									"Choose a profile covering the preceding prefix",
									"∃D₁:((num → real) → real). "+
										"    momentum_profile(conv_sector(k, I₁, I₂, j), &0, D₁) ∧ "+
										"    window_supplied(S, Z, profile_probe(S, conv_sector(k, I₁, I₂, j), &0, D₁), x(j)) ∧ "+
										"    (∀ξ:(num → real). &0 ≤ D₁(ξ)) ∧ "+
										"    (∀r:num. ∀ξ:(num → real). "+
										"        r < q ∧ &0 < ξ(1) ⇒ (&(r + 1) * g * ξ(1) - σ(r) / (&2 * &b)) / ξ(1) ≤ D₁(ξ))",
									By(indices, previous))
								next := arg.Have(
									"Read the next supplied profile",
									"momentum_profile(conv_sector(k, I₁, I₂, j), "+
										"    &0, "+
										"    λξ:(num → real). max(&0, (&(q + 1) * g * ξ(1) - σ(q) / (&2 * &b)) / ξ(1))) ∧ "+
										"window_supplied(S, "+
										"    Z, "+
										"    profile_probe(S, "+
										"        conv_sector(k, I₁, I₂, j), "+
										"        &0, "+
										"        λξ:(num → real). max(&0, (&(q + 1) * g * ξ(1) - σ(q) / (&2 * &b)) / ξ(1))), "+
										"    x(j))",
									By(indices, At(lineSupply, arg.Term("q"))))
								joined := arg.Have(
									"Join it to the preceding majorant",
									"momentum_profile(conv_sector(k, I₁, I₂, j), "+
										"    &0, "+
										"    λξ:(num → real). max(D₁(ξ), max(&0, (&(q + 1) * g * ξ(1) - σ(q) / (&2 * &b)) / ξ(1)))) ∧ "+
										"window_supplied(S, "+
										"    Z, "+
										"    profile_probe(S, "+
										"        conv_sector(k, I₁, I₂, j), "+
										"        &0, "+
										"        λξ:(num → real). max(D₁(ξ), max(&0, (&(q + 1) * g * ξ(1) - σ(q) / (&2 * &b)) / ξ(1)))), "+
										"    x(j))",
									By(
										At(
											closed,
											arg.Term("D₁"),
											arg.Term("λξ:(num → real). max(&0, (&(q + 1) * g * ξ(1) - σ(q) / (&2 * &b)) / ξ(1))")),
										earlier,
										next))
								arg.Take(
									arg.Term("λξ:(num → real). max(D₁(ξ), max(&0, (&(q + 1) * g * ξ(1) - σ(q) / (&2 * &b)) / ξ(1)))"))
								dominates := arg.Have(
									"The maximum covers every line of the enlarged prefix",
									Statement{
										Binders:    "∀r:num. ∀ξ:(num → real).",
										Hypotheses: []string{"r < suc(q)", "&0 < ξ(1)"},
										Conclusion: "(&(r + 1) * g * ξ(1) - σ(r) / (&2 * &b)) / ξ(1) ≤ " +
											"(λξ:(num → real). max(D₁(ξ), max(&0, (&(q + 1) * g * ξ(1) - σ(q) / (&2 * &b)) / ξ(1))))(ξ)",
									},
									Derive(func(arg *Argument) {
										arg.Fix("r")
										arg.Fix("ξ")
										data := arg.Assume()
										arg.Cases(arg.Term("r = q"))
										arg.When(
											"Use the newly adjoined line",
											func(arg *Argument, holds Fact) {
												arg.Do(ByArith(holds))
											})
										arg.Otherwise(
											"Use the preceding majorant",
											func(arg *Argument, fails Fact) {
												index := arg.Have(
													"This line occurs in the preceding prefix",
													"r < q",
													ByArith(data, fails))
												bound := arg.Have(
													"Apply its domination property",
													"(&(r + 1) * g * ξ(1) - σ(r) / (&2 * &b)) / ξ(1) ≤ D₁(ξ)",
													By(earlier, index, data))
												arg.Do(ByArith(bound))
											})
									}))
								arg.Do(ByArith(dominates, earlier, joined, next))
							})
					}))
				majorant := arg.Have(
					"Choose a supplied profile covering the guarded grid",
					"∃D₁:((num → real) → real). "+
						"    momentum_profile(conv_sector(k, I₁, I₂, j), &0, D₁) ∧ "+
						"    window_supplied(S, Z, profile_probe(S, conv_sector(k, I₁, I₂, j), &0, D₁), x(j)) ∧ "+
						"    (∀ξ:(num → real). &0 ≤ D₁(ξ)) ∧ "+
						"    (∀r:num. ∀ξ:(num → real). "+
						"        r < s + 1 ∧ &0 < ξ(1) ⇒ (&(r + 1) * g * ξ(1) - σ(r) / (&2 * &b)) / ξ(1) ≤ D₁(ξ))",
					ByArith(At(prefix, arg.Term("s + 1"))))
				_, chosen := arg.Unpack(majorant)
				compare := arg.Have(
					"The whole input depth lies below this profile at every nonnegative radius",
					"∀ξ:(num → real). &0 ≤ ξ(1) ⇒ Dp(ξ) ≤ D₁(ξ)",
					Derive(func(arg *Argument) {
						arg.Fix("ξ")
						radius := arg.Assume()
						finite := arg.Have(
							"The guarded line set is finite and nonempty",
							"finite({j:num | j < s + 1}) ∧ {j:num | j < s + 1} ≠ ∅",
							Derive(func(arg *Argument) {
								nonempty := arg.Have(
									"It includes at least the guard",
									"0 < s + 1",
									ByArith())
								arg.Do(BySets(nonempty, At(num_segment.FiniteBelowStrict, arg.Term("s + 1"))))
							}))
						_, best := arg.Obtain(
							"Choose a maximizing line",
							"∃r:num. "+
								"    r < s + 1 ∧ "+
								"    sup(image(λj:num. &(j + 1) * g * (&2 * (&b * ξ(1))) - σ(j), {j:num | j < s + 1})) = "+
								"    &(r + 1) * g * (&2 * (&b * ξ(1))) - σ(r)",
							BySets(
								finite,
								At(
									real_sup_inf.FiniteImageExtrema,
									arg.Term("{j:num | j < s + 1}"),
									arg.Term("λj:num. &(j + 1) * g * (&2 * (&b * ξ(1))) - σ(j)"))))
						formula := arg.Have(
							"Evaluate the depth using this line",
							"Dp(ξ) = max(&0, &(r + 1) * g * (&2 * (&b * ξ(1))) - σ(r)) / (&2 * (&b * ξ(1)))",
							ByArith(best, envelope))
						sign := arg.Have(
							"The supplied profile is nonnegative",
							"&0 ≤ D₁(ξ)",
							By(chosen))
						arg.Cases(arg.Term("ξ(1) = &0"))
						arg.When(
							"Use the zero radius convention",
							func(arg *Argument, holds Fact) {
								arg.Do(ByArith(holds, formula, sign, real_field.RealDivDef, real_construction.InvZero))
							})
						arg.Otherwise(
							"Cancel the positive radius",
							func(arg *Argument, fails Fact) {
								bound := arg.Have(
									"Apply domination to the maximizing line",
									"(&(r + 1) * g * ξ(1) - σ(r) / (&2 * &b)) / ξ(1) ≤ D₁(ξ)",
									ByArith(best, radius, fails, chosen))
								positiveRadius := arg.Have(
									"Both denominator factors are positive",
									"&0 < ξ(1) ∧ &0 < &b",
									ByArith(fails, radius, positive))
								normalize := arg.Have(
									"Normalize the line by twice the scale and the radius",
									"(&(r + 1) * g * (&2 * (&b * ξ(1))) - σ(r)) / (&2 * (&b * ξ(1))) = "+
										"(&(r + 1) * g * ξ(1) - σ(r) / (&2 * &b)) / ξ(1)",
									ByArith(positiveRadius))
								arg.Do(ByArith(positiveRadius, formula, sign, normalize, bound))
							})
					}))
				probe := arg.Have(
					"The supplied majorant gives a window probe",
					"window_probe_on(S, "+
						"    conv_sector(k, I₁, I₂, j), "+
						"    profile_probe(S, conv_sector(k, I₁, I₂, j), &0, Dp)) ∧ "+
						"window_probe_on(S, "+
						"    conv_sector(k, I₁, I₂, j), "+
						"    profile_probe(S, conv_sector(k, I₁, I₂, j), &0, D₁))",
					By(
						familyOn,
						admissible,
						chosen,
						At(tensor_window.ProfileFamilyDef, S, arg.Term("profile_probe(S)"))))
				defect := arg.Have(
					"Evaluate the defect against this majorant",
					"ultra_equal(S.filter, "+
						"    window_defect(S, "+
						"        profile_probe(S, conv_sector(k, I₁, I₂, j), &0, Dp), "+
						"        profile_probe(S, conv_sector(k, I₁, I₂, j), &0, D₁)), "+
						"    λz:D. capacity_integral(conv_sector(k, I₁, I₂, j), λξ:(num → real). max(Dp(ξ) - D₁(ξ), &0)))",
					By(
						familyOn,
						admissible,
						chosen,
						At(tensor_window.ProfileFamilyDef, S, arg.Term("profile_probe(S)"))))
				vanishes := arg.Have(
					"The restricted positive difference vanishes",
					"(λξ:(num → real). "+
						"    COND(ξ ∈ momentum_cone(conv_sector(k, I₁, I₂, j)), max(Dp(ξ) - D₁(ξ), &0), &0)) = "+
						"λξ:(num → real). &0",
					Derive(func(arg *Argument) {
						arg.Do(Funext())
						arg.Fix("ξ")
						nonnegative := arg.Have(
							"The radius in the cone is nonnegative",
							"ξ ∈ momentum_cone(conv_sector(k, I₁, I₂, j)) ⇒ &0 ≤ ξ(1)",
							BySets(At(tensor_window.MomentumConeDef, arg.Term("conv_sector(k, I₁, I₂, j)"))))
						arg.Do(ByArith(nonnegative, compare))
					}))
				integral := arg.Have(
					"The resulting capacity integral is zero",
					"capacity_integral(conv_sector(k, I₁, I₂, j), λξ:(num → real). max(Dp(ξ) - D₁(ξ), &0)) = &0",
					By(
						vanishes,
						At(
							tensor_window.CapacityIntegralDef,
							arg.Term("conv_sector(k, I₁, I₂, j)"),
							arg.Term("λξ:(num → real). max(Dp(ξ) - D₁(ξ), &0)")),
						At(
							measure_integral.IntegralZero,
							arg.Term("vec_plane ∖ {λi:num. &0}"),
							arg.Term("borel_sets(subtopology(euclidean_topology(2), vec_plane ∖ {λi:num. &0}))"),
							arg.Term("capacity_measure"))))
				below := arg.Have(
					"The input depth probe lies below the majorant",
					"window_below(S, "+
						"    profile_probe(S, conv_sector(k, I₁, I₂, j), &0, Dp), "+
						"    profile_probe(S, conv_sector(k, I₁, I₂, j), &0, D₁))",
					By(
						defect,
						integral,
						At(
							tensor_window.WindowDefectDef,
							S,
							arg.Term("profile_probe(S, conv_sector(k, I₁, I₂, j), &0, Dp)"),
							arg.Term("profile_probe(S, conv_sector(k, I₁, I₂, j), &0, D₁)")),
						At(
							tensor_window.WindowBelowDef,
							S,
							arg.Term("profile_probe(S, conv_sector(k, I₁, I₂, j), &0, Dp)"),
							arg.Term("profile_probe(S, conv_sector(k, I₁, I₂, j), &0, D₁)")),
						At(
							probe_limit.ProbeLimitBelowDef,
							arg.Term("S.filter"),
							arg.Term("window_field(S)"),
							arg.Term("window_price(S)"),
							arg.Term("profile_probe(S, conv_sector(k, I₁, I₂, j), &0, Dp)"),
							arg.Term("profile_probe(S, conv_sector(k, I₁, I₂, j), &0, D₁)"))))
				arg.Do(By(
					localSystem,
					value,
					context,
					below,
					probe,
					chosen,
					At(
						tensor_window.WindowOrderSupplied,
						H,
						p,
						S,
						arg.Term("Z"),
						arg.Term("conv_sector(k, I₁, I₂, j)"),
						arg.Term("x(j)"),
						arg.Term("profile_probe(S, conv_sector(k, I₁, I₂, j), &0, D₁)"),
						arg.Term("profile_probe(S, conv_sector(k, I₁, I₂, j), &0, Dp)"))))
			}))
		full := arg.Have(
			"Read these supplies in the limit extension",
			Statement{
				Binders:    "∀j:num.",
				Hypotheses: []string{"j < 2 * k"},
				Conclusion: "probe_limit_supplied(S.filter, " +
					"    window_field(S), " +
					"    window_valuation(S), " +
					"    window_price(S), " +
					"    λz:D. probe_list_attach(window_field(S, z), K(z), Iqv(z), fi(z), 2 * k * (s + 1)), " +
					"    λz:D. Pd(z, j), " +
					"    probe_limit_carry(K, λz:D. λv:num. v, λz:D. f(z, j)))",
			},
			Derive(func(arg *Argument) {
				arg.Fix("j")
				input := arg.Assume()
				arg.Do(ByArith(
					depthList,
					attached,
					carried,
					input,
					supplied,
					At(
						tensor_window.WindowSuppliedDef,
						S,
						arg.Term("Z"),
						arg.Term("profile_probe(S, conv_sector(k, I₁, I₂, j), &0, Dp)"),
						arg.Term("x(j)"))))
			}))
		arg.Do(carried.Rw())
		arg.Do(depthList.Rw())
		arg.Do(guarded.Rw())
		arg.Do(querySectors.Rw())
		arg.Do(coordinates.Rw())
		arg.Do(Simp(Fwd(ConvQueryCountDef)))
		arg.Show(
			"The guarded query list supplies all input depth readings",
			By(full, depths, queries, legal))
	}),
})}

// FreshCapacity — in the limit, the cost of the list of the 2k
// input profile probes on the fresh context is at least the sum of their
// capacity integrals: the fresh coordinates are independent, so the
// reference context of n + 1 inputs is the product of the one of n inputs
// with the single-letter context of the last, the list cost splits
// accordingly, and the last probe's cost against its tap at the origin is
// at least its capacity; the sum of the capacities tends to the sum of the
// integrals.
var FreshCapacity = freshCapacityThm{family.Add(registry.ProofEntry{
	Name: "FreshCapacity",
	Key:  "prop_7039d71cf1db5de1",
	Reading: "S is the local limit system at the scale κ / b with an ultrafilter; Dp " +
		"is a profile on the sector of each of the 2k inputs (DepthProfiles), K the fresh " +
		"context of the blocks and f its readings; A is the sum of the capacity integrals.",
	Build: family.Sections(Statement{
		Binders: "∀S:window_system(D). " +
			"∀A:real. " +
			"∀K:(D → cone_context(rational_function(complex))). " +
			"∀k:num. " +
			"∀I₁ I₂:prod(real, real). " +
			"∀Dp:((num → real) → real). " +
			"∀f:(D → num → (num → num) → num). " +
			"∀b:num. " +
			"∀H:(site_tensor(complex, num → real) → real). " +
			"∀p:num. " +
			"∀κ:real.",
		Hypotheses: []string{
			"ultra_on(S.filter)",
			"∀j:num. " +
				"    j < 2 * k ⇒ " +
				"    fst(conv_sector(k, I₁, I₂, j)) < snd(conv_sector(k, I₁, I₂, j)) ∧ " +
				"    momentum_profile(conv_sector(k, I₁, I₂, j), &0, Dp) ∧ " +
				"    (∀α:real. " +
				"        &0 ≤ α ⇒ momentum_profile(conv_sector(k, I₁, I₂, j), &0, λξ:(num → real). α * Dp(ξ))) ∧ " +
				"    (∀ξ:(num → real). &0 ≤ Dp(ξ))",
			"K = λz:D. conv_fresh(S, z, k, I₁, I₂)",
			"f = λz:D. conv_readings(S, z, k)",
			"A = Σ_{i<2 * k} capacity_integral(conv_sector(k, I₁, I₂, i), Dp)",
			"local_limit_system(H, p, κ / &b, S)",
		},
		Conclusion: "ultra_below(S.filter, " +
			"    λz:D. A, " +
			"    λz:D. " +
			"        probe_list_cost(window_field(S, z), " +
			"            window_price(S, z), " +
			"            K(z), " +
			"            λj:num. profile_probe(S, conv_sector(k, I₁, I₂, j), &0, Dp, z), " +
			"            f(z), " +
			"            2 * k))",
	}, func(ctx *Script, headline string) *GoalStackNode {
		referenceProduct := ctx.Lemma(Statement{
			Binders: "∀S:window_system(D). " +
				"∀z:D. " +
				"∀n:num. " +
				"∀J:(num → prod(real,real)). " +
				"∀R T E:(num → cone_context(prod((num → num) → complex, (num → num) → complex) → bool)).",
			Hypotheses: []string{
				"R = " +
					"λn:num. " +
					"    cone_reference(window_field(S, z), λi:num. window_group(S, z).carrier, J, n, depth_site(&0))",
				"T = " +
					"λn:num. " +
					"    cone_label(window_field(S, z), window_group(S, z).carrier, J(n), 1, λj:num. depth_site(&0))",
				"E = λn:num. cone_product(window_field(S, z), R(n), T(n))",
				"ultrametric_log_abs(window_field(S, z), window_valuation(S, z)) ∧ field_on(window_field(S, z))",
			},
			Conclusion: "cone_same_variables(R(suc(n)), E(n)) ∧ " +
				"E(n).legs = R(suc(n)).legs ∧ " +
				"E(n).site = R(suc(n)).site ∧ " +
				"(∀y:(num → num). y ∈ cone_assignments(R(suc(n))) ⇒ E(n).body(y) = R(suc(n)).body(y))",
		}, func(
			arg *Argument,
			S *Expr[WindowSystem[D]],
			z *Expr[D],
			n *Expr[Nat],
			J *Arrow[Nat, Prod[Real, Real]],
			R, T, E *Arrow[Nat, ConeContext[blockScalar]],
			reference, singleton, product, fieldData Fact,
		) {
			arg.Do(SplitConj(Case(
				"Match the variables, legs and sites",
				Derive(func(arg *Argument) {
					arg.Do(product.Rw())
					arg.Do(singleton.Rw())
					arg.Do(reference.Rw())
					arg.Do(Simp(
						Fwd(cone_context.ConeSameVariablesDef),
						Fwd(cone_product.ConeProductDef),
						Fwd(cone_translation.ConeReferenceDef),
						Fwd(cone_translation.ConeLabelDef),
						Fwd(cone_context.ConeLegsDef),
						Fwd(cone_context.ConeSiteDef),
						Fwd(cone_context.ConeArityDef),
						Fwd(cone_context.ConeAlphabetDef),
						Fwd(cone_context.ConeSectorDef)))
					sectors := arg.Have(
						"The product appends exactly the last sector",
						"∀i:num. i < suc(n) ⇒ COND(i < n, J(i), J(n)) = J(i)",
						Derive(func(arg *Argument) {
							arg.Fix("i")
							index := arg.Assume()
							arg.Cases(arg.Term("i < n"))
							arg.When(
								"Keep an earlier sector",
								func(arg *Argument, holds Fact) {
									arg.Do(ByArith(holds, index))
								})
							arg.Otherwise(
								"Use the appended sector",
								func(arg *Argument, fails Fact) {
									arg.Do(ByArith(fails, index))
								})
						}))
					arg.Fix("y")
					arg.Fix("i")
					arg.Do(SplitConj(Case(
						"Match the arity, leg count, sites and alphabets",
						Derive(func(arg *Argument) {
							arg.Cases(arg.Term("y < n"))
							arg.When(
								"Read an earlier leg",
								func(arg *Argument, holds Fact) {
									arg.Do(ByArith(holds))
								})
							arg.Otherwise(
								"Read the last leg",
								func(arg *Argument, fails Fact) {
									arg.Do(ByArith(fails))
								})
						})), Case(
						"Use the sector identity",
						Derive(func(arg *Argument) {
							arg.Do(By(sectors))
						}))))
				})), Case(
				"Identify the two bodies on assignments",
				Derive(func(arg *Argument) {
					transport := arg.Have(
						"The identity map reads the product along the longer reference",
						"cone_reads_along(E(n), R(suc(n)), λy:(num → num). y)",
						By(
							product,
							singleton,
							reference,
							fieldData,
							At(
								cone_translation.ConeReferenceSuccessor,
								arg.Term("window_field(S, z)"),
								arg.Term("λi:num. window_group(S, z).carrier"),
								arg.Term("J"),
								arg.Term("depth_site(&0)"),
								arg.Term("n"))))
					arg.Do(By(
						transport,
						At(
							cone_context.ConeReadsAlongBodies,
							arg.Term("E(n)"),
							arg.Term("R(suc(n))"),
							arg.Term("λy:(num → num). y"))))
				}))))
		})
		transportCost := ctx.Lemma(Statement{
			Binders: "∀S:window_system(D). " +
				"∀z:D. " +
				"∀n:num. " +
				"∀J:(num → prod(real, real)). " +
				"∀R E:(num → cone_context(prod((num → num) → complex, (num → num) → complex) → bool)). " +
				"∀P:(num → cone_probe(prod((num → num) → complex, (num → num) → complex) → bool)). " +
				"∀x:(num → (num → num) → num).",
			Hypotheses: []string{
				"ultrametric_log_abs(window_field(S, z), window_valuation(S, z))",
				"field_on(window_field(S, z))",
				"cone_same_variables(R(suc(n)), E(n)) ∧ " +
					"E(n).legs = R(suc(n)).legs ∧ " +
					"E(n).site = R(suc(n)).site ∧ " +
					"(∀y:(num → num). y ∈ cone_assignments(R(suc(n))) ⇒ E(n).body(y) = R(suc(n)).body(y))",
				"cone_context_on(window_field(S, z), window_valuation(S, z), R(suc(n))) ∧ " +
					"R(suc(n)).arity = suc(n) ∧ " +
					"(∀i:num. " +
					"    i < suc(n) ⇒ " +
					"    probe_on(window_field(S, z), window_valuation(S, z), window_group(S, z), J(i), P(i)) ∧ " +
					"    probe_argument(R(suc(n)), window_group(S, z), J(i), x(i)))",
			},
			Conclusion: "probe_list_cost(window_field(S, z), window_price(S, z), R(suc(n)), P, x, suc(n)) = " +
				"probe_list_cost(window_field(S, z), window_price(S, z), E(n), P, x, suc(n))",
		}, func(
			arg *Argument,
			S *Expr[WindowSystem[D]],
			z *Expr[D],
			n *Expr[Nat],
			J *Arrow[Nat, Prod[Real, Real]],
			R, E *Arrow[Nat, ConeContext[blockScalar]],
			P *Arrow[Nat, ConeProbe[blockScalar]],
			x *Arrow[Nat, Fun[Fun[Nat, Nat], Nat]],
			valuation, field, equivalent, attachedArguments Fact,
		) {
			sameValue := arg.Have(
				"The two initial contexts have equal value",
				"cone_value(window_field(S, z), window_price(S, z), E(n)) = "+
					"cone_value(window_field(S, z), window_price(S, z), R(suc(n)))",
				By(
					equivalent,
					At(cone_context.ConeSameVariablesDef, arg.Term("R(suc(n))"), arg.Term("E(n)")),
					At(
						cone_value.ConeValueCongruence,
						arg.Term("window_field(S, z)"),
						arg.Term("window_price(S, z)"),
						arg.Term("R(suc(n))"),
						arg.Term("E(n)"))))
			arity := arg.Have(
				"The two initial contexts have equal arity",
				"E(n).arity = R(suc(n)).arity",
				By(equivalent, At(cone_context.ConeSameVariablesDef, arg.Term("R(suc(n))"), arg.Term("E(n)"))))
			referenceList := arg.Let(
				"U₁", arg.Term("λq:num. probe_list_attach(window_field(S, z), R(suc(n)), P, x, q)"))
			productList := arg.Let(
				"V", arg.Term("λq:num. probe_list_attach(window_field(S, z), E(n), P, x, q)"))
			attached := arg.Have(
				"Attaching matching prefixes preserves agreement on assignments",
				Statement{
					Binders:    "∀q:num.",
					Hypotheses: []string{"q ≤ suc(n)"},
					Conclusion: "cone_same_variables(U₁(q), V(q)) ∧ " +
						"V(q).legs = U₁(q).legs ∧ " +
						"V(q).site = U₁(q).site ∧ " +
						"(∀y:(num → num). y ∈ cone_assignments(U₁(q)) ⇒ V(q).body(y) = U₁(q).body(y))",
				},
				Derive(func(arg *Argument) {
					arg.Fix("q")
					arg.Induct(arg.Term("q"))
					arg.Base(
						"Start from the original comparison",
						func(arg *Argument) {
							arg.Assume()
							arg.Do(By(referenceList, productList, equivalent, probe_lattice.ProbeListAttachDef))
						})
					arg.Step(
						"Attach the same probe on both sides",
						func(arg *Argument, previous Fact) {
							length := arg.Assume()
							indices := arg.Have(
								"The next position and the preceding prefix lie in range",
								"q < suc(n) ∧ q ≤ suc(n)",
								ByArith(length))
							agree := arg.Have(
								"Read the agreement of the two preceding attachments",
								"cone_same_variables(U₁(q), V(q)) ∧ "+
									"V(q).legs = U₁(q).legs ∧ "+
									"V(q).site = U₁(q).site ∧ "+
									"(∀y:(num → num). y ∈ cone_assignments(U₁(q)) ⇒ V(q).body(y) = U₁(q).body(y))",
								By(indices, previous))
							valid := arg.Have(
								"Every earlier reading is legal",
								Statement{
									Binders:    "∀i:num.",
									Hypotheses: []string{"i < q"},
									Conclusion: "probe_on(window_field(S, z), " +
										"    window_valuation(S, z), " +
										"    window_group(S, z), " +
										"    J(i), " +
										"    P(i)) ∧ " +
										"probe_argument(R(suc(n)), window_group(S, z), J(i), x(i))",
								},
								ByArith(attachedArguments, indices))
							extension := arg.Have(
								"The current reference attachment extends the initial context",
								"cone_extension(window_field(S, z), window_valuation(S, z), R(suc(n)), U₁(q), λv:num. v)",
								By(
									attachedArguments,
									valid,
									referenceList,
									valuation,
									field,
									At(
										probe_lattice.ProbeListAttachExtension,
										arg.Term("window_field(S, z)"),
										arg.Term("window_valuation(S, z)"),
										arg.Term("R(suc(n))"),
										arg.Term("P"),
										arg.Term("x"),
										arg.Term("λi:num. window_group(S, z)"),
										arg.Term("J"),
										arg.Term("q"))))
							selected := arg.Let(
								"w", arg.Term("λu:(num → num). x(q, cone_assignment_pull(R(suc(n)).arity, λi:num. i, u))"))
							legal := arg.Have(
								"The pulled argument is valid in this extension",
								"probe_on(window_field(S, z), window_valuation(S, z), window_group(S, z), J(q), P(q)) ∧ "+
									"probe_argument(U₁(q), window_group(S, z), J(q), w)",
								By(
									indices,
									attachedArguments,
									extension,
									selected,
									At(
										cone_probe.ProbeArgumentExtension,
										arg.Term("window_field(S, z)"),
										arg.Term("window_valuation(S, z)"),
										arg.Term("R(suc(n))"),
										arg.Term("U₁(q)"),
										arg.Term("λv:num. v"),
										arg.Term("window_group(S, z)"),
										arg.Term("J(q)"),
										arg.Term("x(q)"))))
							nextReference := arg.Have(
								"Append the next probe to the reference attachment",
								"U₁(suc(q)) = probe_attach(window_field(S, z), U₁(q), P(q), w)",
								By(referenceList, selected, probe_lattice.ProbeListAttachDef))
							nextProduct := arg.Have(
								"Append the same probe to the product attachment",
								"V(suc(q)) = probe_attach(window_field(S, z), V(q), P(q), w)",
								By(productList, selected, arity, probe_lattice.ProbeListAttachDef))
							arity := arg.Have(
								"The preceding attachments have equal arity",
								"V(q).arity = U₁(q).arity",
								By(agree, At(cone_context.ConeSameVariablesDef, arg.Term("U₁(q)"), arg.Term("V(q)"))))
							legs := arg.Have(
								"Their leg counts agree",
								"V(q).legs = U₁(q).legs",
								By(agree))
							sites := arg.Have(
								"Their sites agree",
								"V(q).site = U₁(q).site",
								By(agree))
							arg.Do(nextReference.Rw())
							arg.Do(nextProduct.Rw())
							arg.Do(SplitConjAll(Case(
								"Match variables",
								Derive(func(arg *Argument) {
									arg.Do(By(
										agree,
										At(
											cone_probe.ProbeAttachSameVariables,
											arg.Term("window_field(S, z)"),
											arg.Term("U₁(q)"),
											arg.Term("V(q)"),
											arg.Term("P(q)"),
											arg.Term("w"))))
								})), Case(
								"Match leg counts",
								Derive(func(arg *Argument) {
									arg.Do(Simp(
										Fwd(cone_probe.ProbeAttachDef),
										Fwd(cone_context.ConeLegsDef),
										Fwd(cone_context.ConeSiteDef)))
									arg.Do(ByArith(sites, arity, legs))
								})), Case(
								"Match the extended sites",
								Derive(func(arg *Argument) {
									arg.Do(Simp(
										Fwd(cone_probe.ProbeAttachDef),
										Fwd(cone_context.ConeLegsDef),
										Fwd(cone_context.ConeSiteDef)))
									arg.Do(sites.Rw())
									arg.Do(legs.Rw())
									arg.Do(By(sites))
								})), Case(
								"Compare the extended bodies",
								Derive(func(arg *Argument) {
									arg.Fix("y")
									assignment := arg.Assume()
									restricted := arg.Have(
										"Pull the assignment back to the preceding context",
										"cone_assignment_pull(U₁(q).arity, λi:num. i, y) ∈ cone_assignments(U₁(q))",
										By(
											legal,
											assignment,
											At(
												cone_probe.ProbeAttachParts,
												arg.Term("window_field(S, z)"),
												arg.Term("window_valuation(S, z)"),
												arg.Term("window_group(S, z)"),
												arg.Term("J(q)"),
												arg.Term("U₁(q)"),
												arg.Term("P(q)"),
												arg.Term("w"),
												arg.Term("y"))))
									bodies := arg.Have(
										"Its preceding bodies agree there",
										"V(q).body(cone_assignment_pull(U₁(q).arity, λi:num. i, y)) = "+
											"U₁(q).body(cone_assignment_pull(U₁(q).arity, λi:num. i, y))",
										By(agree, restricted))
									arg.Do(Simp(Fwd(cone_probe.ProbeAttachDef), Fwd(cone_context.ConeBodyDef)))
									arg.Do(ByArith(sites, arity, legs, bodies))
								}))))
						})
				}))
			final := arg.Have(
				"Use the agreement after every attachment",
				"cone_same_variables(U₁(suc(n)), V(suc(n))) ∧ "+
					"V(suc(n)).legs = U₁(suc(n)).legs ∧ "+
					"V(suc(n)).site = U₁(suc(n)).site ∧ "+
					"(∀y:(num → num). y ∈ cone_assignments(U₁(suc(n))) ⇒ V(suc(n)).body(y) = U₁(suc(n)).body(y))",
				ByArith(At(attached, arg.Term("suc(n)"))))
			equal := arg.Have(
				"The final cone values are therefore equal",
				"cone_value(window_field(S, z), window_price(S, z), V(suc(n))) = "+
					"cone_value(window_field(S, z), window_price(S, z), U₁(suc(n)))",
				By(
					final,
					At(cone_context.ConeSameVariablesDef, arg.Term("U₁(suc(n))"), arg.Term("V(suc(n))")),
					At(
						cone_value.ConeValueCongruence,
						arg.Term("window_field(S, z)"),
						arg.Term("window_price(S, z)"),
						arg.Term("U₁(suc(n))"),
						arg.Term("V(suc(n))"))))
			arg.Do(ByArith(
				referenceList,
				productList,
				sameValue,
				equal,
				At(
					probe_lattice.ProbeListCostDef,
					arg.Term("window_field(S, z)"),
					arg.Term("window_price(S, z)"),
					arg.Term("R(suc(n))"),
					arg.Term("P"),
					arg.Term("x"),
					arg.Term("suc(n)")),
				At(
					probe_lattice.ProbeListCostDef,
					arg.Term("window_field(S, z)"),
					arg.Term("window_price(S, z)"),
					arg.Term("E(n)"),
					arg.Term("P"),
					arg.Term("x"),
					arg.Term("suc(n)"))))
		})
		return ctx.Theorem(headline, func(
			arg *Argument,
			S *Expr[WindowSystem[D]],
			A *Expr[Real],
			K *Arrow[D, ConeContext[blockScalar]],
			k *Expr[Nat],
			I1, I2 *Expr[Prod[Real, Real]],
			Dp *Arrow[Fun[Nat, Real], Real],
			f *Arrow[D, Fun[Nat, Fun[Fun[Nat, Nat], Nat]]],
			b *Expr[Nat],
			H *Arrow[SiteTensor[Complex, Fun[Nat, Real]], Real],
			p *Expr[Nat],
			κ *Expr[Real],
			ultra, depthData, freshDef, readingsDef, total, local Fact,
		) {
			fresh := arg.Unfolded(freshDef, ConvFreshDef)
			readingsOf := arg.Unfolded(readingsDef, ConvReadingsDef)
			finite := arg.Have(
				"The inputs form a finite family",
				"finite({j:num | j < 2 * k})",
				By(At(num_segment.FiniteBelowStrict, arg.Term("2 * k"))))
			localSystem := arg.Have(
				"Use the window system at this scale",
				"window_system_on(H, p, S)",
				By(local, At(tensor_window.LocalLimitSystemDef, H, p, arg.Term("κ / &b"), S)))
			system := arg.Have(
				"Use the associated limit system",
				"probe_limit_system(S.filter, window_field(S), window_valuation(S), window_price(S))",
				By(localSystem, At(tensor_window.WindowSystemLimit, H, p, S)))
			prices := arg.Have(
				"A tensor price is available on a large set",
				"{z:D | tensor_functional(window_field(S, z), window_valuation(S, z), window_price(S, z))} ∈ "+
					"S.filter",
				By(
					system,
					At(
						probe_limit.ProbeLimitSystemDef,
						arg.Term("S.filter"),
						arg.Term("window_field(S)"),
						arg.Term("window_valuation(S)"),
						arg.Term("window_price(S)"))))
			windows := arg.Have(
				"Work where the local window data hold",
				"{z:D | "+
					"    nf_host(S.base(z)) ∧ "+
					"    (∃t:real. &0 < t ∧ S.point(z) ∈ price_system(H, t, p)) ∧ "+
					"    window_ring_on(S, z)} ∈ "+
					"S.filter",
				By(localSystem, At(tensor_window.WindowSystemOnDef, H, p, S)))
			familyOn := arg.Have(
				"Use the window profile family",
				"profile_family(S, profile_probe(S))",
				By(local, At(momentum_profile.ProfileTheorem, H, p, arg.Term("κ / &b"), S)))
			individual := arg.Have(
				"Each input capacity tends to its prescribed integral",
				Statement{
					Binders:    "∀j:num.",
					Hypotheses: []string{"j ∈ {j:num | j < 2 * k}"},
					Conclusion: "ultra_equal(S.filter, " +
						"    λz:D. " +
						"        probe_capacity(window_field(S, z), " +
						"            window_price(S, z), " +
						"            profile_probe(S, conv_sector(k, I₁, I₂, j), &0, Dp, z), " +
						"            depth_site(&0)), " +
						"    λz:D. capacity_integral(conv_sector(k, I₁, I₂, j), Dp))",
				},
				Derive(func(arg *Argument) {
					arg.Fix("j")
					member := arg.Assume()
					index := arg.Have(
						"Read the numerical input bound",
						"j < 2 * k",
						BySets(member))
					identity := arg.Have(
						"Subtracting zero preserves the depth",
						"(λξ:(num → real). Dp(ξ) - &0) = Dp",
						Derive(func(arg *Argument) {
							arg.Do(Funext())
							arg.Do(ByArith())
						}))
					integral := arg.Have(
						"Compute the limit of this capacity",
						"ultra_equal(S.filter, "+
							"    window_capacity(S, profile_probe(S, conv_sector(k, I₁, I₂, j), &0, Dp), depth_site(&0)), "+
							"    λz:D. capacity_integral(conv_sector(k, I₁, I₂, j), λξ:(num → real). Dp(ξ) - &0))",
						By(familyOn, depthData, index, At(tensor_window.ProfileFamilyDef, S, arg.Term("profile_probe(S)"))))
					arg.Do(By(
						integral,
						identity,
						At(
							tensor_window.WindowCapacityDef,
							S,
							arg.Term("profile_probe(S, conv_sector(k, I₁, I₂, j), &0, Dp)"),
							arg.Term("depth_site(&0)"))))
				}))
			readings := arg.Have(
				"Each input probe and its tap are valid on a common large set",
				Statement{
					Binders:    "∀j:num.",
					Hypotheses: []string{"j ∈ {j:num | j < 2 * k}"},
					Conclusion: "{z:D | " +
						"    probe_on(window_field(S, z), " +
						"        window_valuation(S, z), " +
						"        window_group(S, z), " +
						"        conv_sector(k, I₁, I₂, j), " +
						"        profile_probe(S, conv_sector(k, I₁, I₂, j), &0, Dp, z)) ∧ " +
						"    probe_on(window_field(S, z), " +
						"        window_valuation(S, z), " +
						"        window_group(S, z), " +
						"        conv_sector(k, I₁, I₂, j), " +
						"        probe_tap(window_field(S, z), " +
						"            window_group(S, z), " +
						"            conv_sector(k, I₁, I₂, j), " +
						"            depth_site(&0)))} ∈ " +
						"S.filter",
				},
				Derive(func(arg *Argument) {
					arg.Fix("j")
					member := arg.Assume()
					index := arg.Have(
						"Read the numerical input bound",
						"j < 2 * k",
						BySets(member))
					probe := arg.Have(
						"The input profile gives a window probe",
						"window_probe_on(S, "+
							"    conv_sector(k, I₁, I₂, j), "+
							"    profile_probe(S, conv_sector(k, I₁, I₂, j), &0, Dp))",
						By(familyOn, depthData, index, At(tensor_window.ProfileFamilyDef, S, arg.Term("profile_probe(S)"))))
					tap := arg.Have(
						"Its sector admits the tap at zero",
						"window_probe_on(S, "+
							"    conv_sector(k, I₁, I₂, j), "+
							"    window_tap(S, conv_sector(k, I₁, I₂, j), depth_site(&0)))",
						By(
							localSystem,
							depthData,
							index,
							At(
								tensor_window.WindowTapProbeOn,
								H,
								p,
								S,
								arg.Term("conv_sector(k, I₁, I₂, j)"),
								arg.Term("depth_site(&0)")),
							At(plane_sector.DepthSiteInPlane, arg.Term("&0"))))
					tapOn := arg.Have(
						"Read this tap as a limit probe",
						"probe_limit_on(S.filter, "+
							"    window_field(S), "+
							"    window_valuation(S), "+
							"    window_group(S), "+
							"    λz:D. conv_sector(k, I₁, I₂, j), "+
							"    λz:D. "+
							"        probe_tap(window_field(S, z), "+
							"            window_group(S, z), "+
							"            conv_sector(k, I₁, I₂, j), "+
							"            depth_site(&0)))",
						By(
							tap,
							probe,
							At(
								tensor_window.WindowProbeOnDef,
								S,
								arg.Term("conv_sector(k, I₁, I₂, j)"),
								arg.Term("window_tap(S, conv_sector(k, I₁, I₂, j), depth_site(&0))")),
							At(
								tensor_window.WindowTapDef, S, arg.Term("conv_sector(k, I₁, I₂, j)"), arg.Term("depth_site(&0)"))))
					taps := arg.Have(
						"The tap is legal almost everywhere",
						"{z:D | "+
							"    probe_on(window_field(S, z), "+
							"        window_valuation(S, z), "+
							"        window_group(S, z), "+
							"        conv_sector(k, I₁, I₂, j), "+
							"        probe_tap(window_field(S, z), "+
							"            window_group(S, z), "+
							"            conv_sector(k, I₁, I₂, j), "+
							"            depth_site(&0)))} ∈ "+
							"S.filter",
						By(
							tapOn,
							At(
								probe_limit.ProbeLimitOnDef,
								arg.Term("S.filter"),
								arg.Term("window_field(S)"),
								arg.Term("window_valuation(S)"),
								arg.Term("window_group(S)"),
								arg.Term("λz:D. conv_sector(k, I₁, I₂, j)"),
								arg.Term(
									"λz:D. "+
										"    probe_tap(window_field(S, z), "+
										"        window_group(S, z), "+
										"        conv_sector(k, I₁, I₂, j), "+
										"        depth_site(&0))"))))
					probeOn := arg.Have(
						"Read the profile as a limit probe",
						"probe_limit_on(S.filter, "+
							"    window_field(S), "+
							"    window_valuation(S), "+
							"    window_group(S), "+
							"    λz:D. conv_sector(k, I₁, I₂, j), "+
							"    λz:D. profile_probe(S, conv_sector(k, I₁, I₂, j), &0, Dp, z))",
						By(
							tap,
							probe,
							At(
								tensor_window.WindowProbeOnDef,
								S,
								arg.Term("conv_sector(k, I₁, I₂, j)"),
								arg.Term("profile_probe(S, conv_sector(k, I₁, I₂, j), &0, Dp)")),
							At(
								tensor_window.WindowTapDef, S, arg.Term("conv_sector(k, I₁, I₂, j)"), arg.Term("depth_site(&0)"))))
					probes := arg.Have(
						"The profile probe is legal almost everywhere",
						"{z:D | "+
							"    probe_on(window_field(S, z), "+
							"        window_valuation(S, z), "+
							"        window_group(S, z), "+
							"        conv_sector(k, I₁, I₂, j), "+
							"        profile_probe(S, conv_sector(k, I₁, I₂, j), &0, Dp, z))} ∈ "+
							"S.filter",
						By(
							tapOn,
							probeOn,
							At(
								probe_limit.ProbeLimitOnDef,
								arg.Term("S.filter"),
								arg.Term("window_field(S)"),
								arg.Term("window_valuation(S)"),
								arg.Term("window_group(S)"),
								arg.Term("λz:D. conv_sector(k, I₁, I₂, j)"),
								arg.Term("λz:D. profile_probe(S, conv_sector(k, I₁, I₂, j), &0, Dp, z)"))))
					arg.Do(By(
						ultra,
						probes,
						taps,
						ultrafilter.UltraLargeOfTwo.At(
							arg.TermAs[Set[Set[D]]]("S.filter"),
							arg.TermAs[Set[D]](
								"{z:D | "+
									"    probe_on(window_field(S, z), "+
									"        window_valuation(S, z), "+
									"        window_group(S, z), "+
									"        conv_sector(k, I₁, I₂, j), "+
									"        profile_probe(S, conv_sector(k, I₁, I₂, j), &0, Dp, z))}"),
							arg.TermAs[Set[D]](
								"{z:D | "+
									"    probe_on(window_field(S, z), "+
									"        window_valuation(S, z), "+
									"        window_group(S, z), "+
									"        conv_sector(k, I₁, I₂, j), "+
									"        probe_tap(window_field(S, z), "+
									"            window_group(S, z), "+
									"            conv_sector(k, I₁, I₂, j), "+
									"            depth_site(&0)))}"),
							arg.TermAs[Set[D]](
								"{z:D | "+
									"    probe_on(window_field(S, z), "+
									"        window_valuation(S, z), "+
									"        window_group(S, z), "+
									"        conv_sector(k, I₁, I₂, j), "+
									"        profile_probe(S, conv_sector(k, I₁, I₂, j), &0, Dp, z)) ∧ "+
									"    probe_on(window_field(S, z), "+
									"        window_valuation(S, z), "+
									"        window_group(S, z), "+
									"        conv_sector(k, I₁, I₂, j), "+
									"        probe_tap(window_field(S, z), "+
									"            window_group(S, z), "+
									"            conv_sector(k, I₁, I₂, j), "+
									"            depth_site(&0)))}"))))
				}))
			summed := arg.Have(
				"Sum the individual limits over the inputs",
				"ultra_equal(S.filter, "+
					"    λz:D. "+
					"        Σ_{j<2 * k} probe_capacity(window_field(S, z), window_price(S, z), profile_probe(S, conv_sector(k, I₁, I₂, j), &0, Dp, z), depth_site(&0)), "+
					"    λz:D. A)",
				By(
					ultra,
					finite,
					total,
					individual,
					At(
						probe_limit.UltraEqualFiniteSum,
						arg.Term("S.filter"),
						arg.Term("{j:num | j < 2 * k}"),
						arg.Term(
							"λj:num. λz:D. "+
								"    probe_capacity(window_field(S, z), "+
								"        window_price(S, z), "+
								"        profile_probe(S, conv_sector(k, I₁, I₂, j), &0, Dp, z), "+
								"        depth_site(&0))"),
						arg.Term("λj:num. λz:D. capacity_integral(conv_sector(k, I₁, I₂, j), Dp)"))))
			together := arg.Have(
				"Impose all the probe conditions simultaneously",
				"{z:D | "+
					"    ∀j:num. "+
					"        j ∈ {j:num | j < 2 * k} ⇒ "+
					"        z ∈ "+
					"        {z:D | "+
					"            probe_on(window_field(S, z), "+
					"                window_valuation(S, z), "+
					"                window_group(S, z), "+
					"                conv_sector(k, I₁, I₂, j), "+
					"                profile_probe(S, conv_sector(k, I₁, I₂, j), &0, Dp, z)) ∧ "+
					"            probe_on(window_field(S, z), "+
					"                window_valuation(S, z), "+
					"                window_group(S, z), "+
					"                conv_sector(k, I₁, I₂, j), "+
					"                probe_tap(window_field(S, z), "+
					"                    window_group(S, z), "+
					"                    conv_sector(k, I₁, I₂, j), "+
					"                    depth_site(&0)))}} ∈ "+
					"S.filter",
				By(
					ultra,
					finite,
					readings,
					At(
						ultrafilter.UltraFiniteMeet,
						arg.Term("S.filter"),
						arg.Term("{j:num | j < 2 * k}"),
						arg.Term(
							"λj:num. "+
								"    {z:D | "+
								"        probe_on(window_field(S, z), "+
								"            window_valuation(S, z), "+
								"            window_group(S, z), "+
								"            conv_sector(k, I₁, I₂, j), "+
								"            profile_probe(S, conv_sector(k, I₁, I₂, j), &0, Dp, z)) ∧ "+
								"        probe_on(window_field(S, z), "+
								"            window_valuation(S, z), "+
								"            window_group(S, z), "+
								"            conv_sector(k, I₁, I₂, j), "+
								"            probe_tap(window_field(S, z), "+
								"                window_group(S, z), "+
								"                conv_sector(k, I₁, I₂, j), "+
								"                depth_site(&0)))}"))))
			pointwise := arg.Have(
				"The cost of the fresh list pays for the sum of the input capacities",
				Statement{
					Binders: "∀z:D.",
					Hypotheses: []string{
						"tensor_functional(window_field(S, z), window_valuation(S, z), window_price(S, z))",
						"window_ring_on(S, z)",
						"∀j:num. " +
							"    j < 2 * k ⇒ " +
							"    probe_on(window_field(S, z), " +
							"        window_valuation(S, z), " +
							"        window_group(S, z), " +
							"        conv_sector(k, I₁, I₂, j), " +
							"        profile_probe(S, conv_sector(k, I₁, I₂, j), &0, Dp, z)) ∧ " +
							"    probe_on(window_field(S, z), " +
							"        window_valuation(S, z), " +
							"        window_group(S, z), " +
							"        conv_sector(k, I₁, I₂, j), " +
							"        probe_tap(window_field(S, z), " +
							"            window_group(S, z), " +
							"            conv_sector(k, I₁, I₂, j), " +
							"            depth_site(&0)))",
					},
					Conclusion: "Σ_{j<2 * k} probe_capacity(window_field(S, z), window_price(S, z), profile_probe(S, conv_sector(k, I₁, I₂, j), &0, Dp, z), depth_site(&0)) ≤ " +
						"probe_list_cost(window_field(S, z), " +
						"    window_price(S, z), " +
						"    K(z), " +
						"    λj:num. profile_probe(S, conv_sector(k, I₁, I₂, j), &0, Dp, z), " +
						"    f(z), " +
						"    2 * k)",
				},
				Derive(func(arg *Argument) {
					arg.Fix("z")
					data := arg.Assume()
					localData := arg.Conjuncts(
						data,
						"The functional is a tensor price",
						"The window ring is admissible",
						"Each input reading is valid")
					carrier := arg.Have(
						"The window group uses the ring carrier and its zero",
						"window_group(S, z).carrier = S.ring(z).carrier ∧ window_group(S, z).mul = S.ring(z).add",
						By(
							tensor_window.WindowGroupDef,
							module_record.AdditiveGroupDef,
							group.GroupOneDef,
							group.GroupMulDef,
							group.GroupCarrierDef))
					origin := arg.Have(
						"Identify the zero site",
						"depth_site(&0) = λi:num. &0",
						Derive(func(arg *Argument) {
							arg.Do(Funext())
							arg.Do(ByArith(At(plane_sector.DepthSiteDef, arg.Term("&0"))))
						}))
					profileList := arg.Let(
						"P", arg.Term("λj:num. profile_probe(S, conv_sector(k, I₁, I₂, j), &0, Dp, z)"))
					projections := arg.Let("x", arg.Term("λj:num. λy:(num → num). y(j)"))
					sectors := arg.Let("J", arg.Term("conv_sector(k, I₁, I₂)"))
					reference := arg.Let(
						"R",
						arg.Term(
							"λn:num. "+
								"    cone_reference(window_field(S, z), λi:num. window_group(S, z).carrier, J, n, depth_site(&0))"))
					singleton := arg.Let(
						"T",
						arg.Term(
							"λn:num. "+
								"    cone_label(window_field(S, z), window_group(S, z).carrier, J(n), 1, λj:num. depth_site(&0))"))
					product := arg.Let("E", arg.Term("λn:num. cone_product(window_field(S, z), R(n), T(n))"))
					valid := arg.Have(
						"Each sector carries its profile and its tap",
						Statement{
							Binders:    "∀i:num.",
							Hypotheses: []string{"i < 2 * k"},
							Conclusion: "fst(J(i)) < snd(J(i)) ∧ " +
								"probe_on(window_field(S, z), window_valuation(S, z), window_group(S, z), J(i), P(i)) ∧ " +
								"probe_on(window_field(S, z), " +
								"    window_valuation(S, z), " +
								"    window_group(S, z), " +
								"    J(i), " +
								"    probe_tap(window_field(S, z), window_group(S, z), J(i), depth_site(&0)))",
						},
						ByArith(depthData, localData[2], profileList, sectors))
					identify := arg.Have(
						"The full reference context is the fresh context",
						"K(z) = R(2 * k)",
						Derive(func(arg *Argument) {
							arg.Do(fresh.Rw())
							arg.Do(reference.Rw())
							arg.Do(origin.Rw())
							arg.Do(Simp(Fwd(FreshContextDef), Fwd(cone_translation.ConeReferenceDef)))
							arg.Do(ByArith(carrier))
						}))
					coordinates := arg.Have(
						"The given functions read the individual coordinates",
						"∀i:num. i < 2 * k ⇒ f(z, i) = x(i)",
						ByArith(readingsOf, projections))
					price := arg.Have(
						"Compute the list cost in the full reference context",
						"probe_list_cost(window_field(S, z), window_price(S, z), K(z), P, f(z), 2 * k) = "+
							"probe_list_cost(window_field(S, z), window_price(S, z), K(z), P, x, 2 * k)",
						By(
							coordinates,
							At(
								probe_lattice.ProbeListCostCongruence,
								arg.Term("window_field(S, z)"),
								arg.Term("window_price(S, z)"),
								arg.Term("K(z)"),
								arg.Term("P"),
								arg.Term("P"),
								arg.Term("f(z)"),
								arg.Term("x"),
								arg.Term("2 * k"))))
					prefix := arg.Have(
						"Each reference prefix pays for its input capacities",
						Statement{
							Binders:    "∀n:num.",
							Hypotheses: []string{"n ≤ 2 * k"},
							Conclusion: "Σ_{i<n} probe_capacity(window_field(S, z), window_price(S, z), P(i), depth_site(&0)) ≤ " +
								"probe_list_cost(window_field(S, z), window_price(S, z), R(n), P, x, n)",
						},
						Derive(func(arg *Argument) {
							fieldData := arg.Have(
								"Read the valuation and price laws",
								"ultrametric_log_abs(window_field(S, z), window_valuation(S, z)) ∧ field_on(window_field(S, z))",
								By(localData[0], tensor_functional.TensorFunctionalValuation, ultrametric_log_abs.LogAbsField))
							ring := arg.Have(
								"The local ring is finite and commutative",
								"comm_ring_on(S.ring(z)) ∧ finite(S.ring(z).carrier)",
								By(localData[1], At(tensor_window.WindowRingOnDef, S, arg.Term("z"))))
							alphabet := arg.Have(
								"The assignment alphabet is finite and contains zero",
								"finite(window_group(S, z).carrier) ∧ window_group(S, z).carrier ≠ ∅",
								BySets(ring, carrier, comm_ring.OneIn))
							plane := arg.Have(
								"The zero site lies in the plane",
								"depth_site(&0) ∈ vec_plane",
								By(At(plane_sector.DepthSiteInPlane, arg.Term("&0"))))
							admissible := arg.Have(
								"Every reference prefix admits its profile readings",
								Statement{
									Binders:    "∀m:num.",
									Hypotheses: []string{"m ≤ 2 * k"},
									Conclusion: "cone_context_on(window_field(S, z), window_valuation(S, z), R(m)) ∧ " +
										"R(m).arity = m ∧ " +
										"(∀i:num. " +
										"    i < m ⇒ " +
										"    probe_on(window_field(S, z), window_valuation(S, z), window_group(S, z), J(i), P(i)) ∧ " +
										"    probe_argument(R(m), window_group(S, z), J(i), x(i)))",
								},
								Derive(func(arg *Argument) {
									arg.Fix("m₁")
									length := arg.Assume()
									entries := arg.Have(
										"The required alphabet and sector conditions hold for each slot",
										Statement{
											Binders:    "∀i:num.",
											Hypotheses: []string{"i < m₁"},
											Conclusion: "finite(window_group(S, z).carrier) ∧ " +
												"window_group(S, z).carrier ≠ ∅ ∧ " +
												"fst(J(i)) < snd(J(i))",
										},
										ByArith(alphabet, length, valid))
									context := arg.Have(
										"The reference context is valid",
										"cone_context_on(window_field(S, z), window_valuation(S, z), R(m₁))",
										By(
											fieldData,
											plane,
											reference,
											entries,
											At(
												cone_translation.ConeReferenceContext,
												arg.Term("window_field(S, z)"),
												arg.Term("window_valuation(S, z)"),
												arg.Term("λi:num. window_group(S, z).carrier"),
												arg.Term("J"),
												arg.Term("depth_site(&0)"),
												arg.Term("m₁"))))
									shape := arg.Have(
										"Read its arity, alphabets and sectors",
										"R(m₁).arity = m₁ ∧ R(m₁).alphabet = (λi:num. window_group(S, z).carrier) ∧ R(m₁).sector = J",
										Derive(func(arg *Argument) {
											arg.Do(reference.Rw())
											arg.Do(Simp(
												Fwd(cone_translation.ConeReferenceDef),
												Fwd(cone_context.ConeArityDef),
												Fwd(cone_context.ConeAlphabetDef),
												Fwd(cone_context.ConeSectorDef)))
											arg.Do(ByArith())
										}))
									arg.Do(SplitConj(Case(
										"Keep the reference context",
										Derive(func(arg *Argument) {
											arg.Do(By(context, shape))
										})), Case(
										"Check its probes and arguments slot by slot",
										Derive(func(arg *Argument) {
											arg.Fix("i")
											index := arg.Assume()
											probe := arg.Have(
												"Select this input probe",
												"probe_on(window_field(S, z), window_valuation(S, z), window_group(S, z), J(i), P(i))",
												ByArith(valid, index, length))
											position := arg.Have(
												"The position lies in range with the designated sector",
												"i < R(m₁).arity ∧ sector_within(R(m₁).sector(i), J(i))",
												ByArith(
													reference,
													index,
													cone_translation.ConeReferenceDef,
													cone_context.ConeArityDef,
													cone_context.ConeAlphabetDef,
													cone_context.ConeSectorDef,
													plane_sector.SectorWithinDef))
											values := arg.Have(
												"The projection takes values in the window group",
												"∀y:(num → num). y ∈ cone_assignments(R(m₁)) ⇒ y(i) ∈ window_group(S, z).carrier",
												Derive(func(arg *Argument) {
													arg.Fix("y")
													assignment := arg.Assume()
													entry := arg.Have(
														"Read this coordinate of the assignment",
														"y(i) ∈ R(m₁).alphabet(i)",
														BySets(
															assignment,
															position,
															At(
																indexed_functions.IndexedFunctionsCoordinate,
																arg.Term("{j:num | j < R(m₁).arity}"),
																arg.Term("λj:num. 0"),
																arg.Term("R(m₁).alphabet"),
																arg.Term("i"),
																arg.Term("y")),
															At(cone_context.ConeAssignmentsDef, arg.Term("R(m₁)"))))
													carrier := arg.Have(
														"Identify its alphabet",
														"R(m₁).alphabet(i) = window_group(S, z).carrier",
														ByArith(
															reference,
															cone_translation.ConeReferenceDef,
															cone_context.ConeArityDef,
															cone_context.ConeAlphabetDef,
															cone_context.ConeSectorDef))
													arg.Do(By(Normalized, entry, carrier))
												}))
											arg.Do(SplitConj(Case(
												"Retain its validity",
												Derive(func(arg *Argument) {
													arg.Do(By(probe))
												})), Case(
												"Show that the projection is an argument",
												Derive(func(arg *Argument) {
													arg.Do(projections.Rw())
													arg.Do(By(
														values,
														position,
														At(
															cone_probe.ProbeArgumentDef,
															arg.Term("R(m₁)"),
															arg.Term("window_group(S, z)"),
															arg.Term("J(i)"),
															arg.Term("λy:(num → num). y(i)")),
														At(
															cone_context.ConeTypeDef, arg.Term("R(m₁)"), arg.Term("J(i)"), arg.Term("λy:(num → num). y(i)"))))
												}))))
										}))))
								}))
							arg.Fix("n")
							arg.Induct(arg.Term("n"))
							arg.Base(
								"Start with the empty reference list",
								func(arg *Argument) {
									arg.Assume()
									arg.Do(ByArith(
										At(
											real_sum.BelowClauses,
											arg.Term("λi:num. probe_capacity(window_field(S, z), window_price(S, z), P(i), depth_site(&0))")),
										At(
											probe_lattice.ProbeListCostDef,
											arg.Term("window_field(S, z)"),
											arg.Term("window_price(S, z)"),
											arg.Term("R(0)"),
											arg.Term("P"),
											arg.Term("x"),
											arg.Term("0")),
										probe_lattice.ProbeListAttachDef,
										real_sum.BelowClauses))
								})
							arg.Step(
								"Adjoin one independent coordinate",
								func(arg *Argument, previous Fact) {
									length := arg.Assume()
									indices := arg.Have(
										"Separate the previous prefix from the new position",
										"n < 2 * k ∧ n ≤ 2 * k",
										ByArith(length))
									bound := arg.Have(
										"Apply the preceding cost bound",
										"Σ_{i<n} probe_capacity(window_field(S, z), window_price(S, z), P(i), depth_site(&0)) ≤ "+
											"probe_list_cost(window_field(S, z), window_price(S, z), R(n), P, x, n)",
										By(indices, previous))
									split := arg.Have(
										"Separate the last capacity from the prefix sum",
										"Σ_{i<suc(n)} probe_capacity(window_field(S, z), window_price(S, z), P(i), depth_site(&0)) = "+
											"Σ_{i<n} probe_capacity(window_field(S, z), window_price(S, z), P(i), depth_site(&0)) + "+
											"probe_capacity(window_field(S, z), window_price(S, z), P(n), depth_site(&0))",
										By(At(
											real_sum.BelowClauses,
											arg.Term("λi:num. probe_capacity(window_field(S, z), window_price(S, z), P(i), depth_site(&0))"))))
									last := arg.Have(
										"Read the final tap in its single coordinate context",
										"cone_context_on(window_field(S, z), window_valuation(S, z), T(n)) ∧ "+
											"probe_argument(T(n), window_group(S, z), J(n), x(0)) ∧ "+
											"probe_tap(window_field(S, z), window_group(S, z), J(n), depth_site(&0)).context = T(n)",
										Derive(func(arg *Argument) {
											context := arg.Have(
												"This label context is admissible",
												"cone_context_on(window_field(S, z), window_valuation(S, z), T(n))",
												ByArith(
													fieldData,
													plane,
													singleton,
													valid,
													indices,
													alphabet,
													At(
														cone_translation.ConeLabelContext,
														arg.Term("window_field(S, z)"),
														arg.Term("window_valuation(S, z)"),
														arg.Term("window_group(S, z).carrier"),
														arg.Term("J(n)"),
														arg.Term("1"),
														arg.Term("λj:num. depth_site(&0)"))))
											identify := arg.Have(
												"The tap uses this context",
												"probe_tap(window_field(S, z), window_group(S, z), J(n), depth_site(&0)).context = T(n)",
												By(singleton, cone_probe.ProbeTapDef, cone_probe.ProbeContextDef))
											position := arg.Have(
												"The unique position has the required sector",
												"0 < T(n).arity ∧ sector_within(T(n).sector(0), J(n))",
												ByArith(
													singleton,
													cone_translation.ConeLabelDef,
													cone_context.ConeArityDef,
													cone_context.ConeAlphabetDef,
													cone_context.ConeSectorDef,
													plane_sector.SectorWithinDef))
											values := arg.Have(
												"Every assignment there takes values in the window group",
												"∀y:(num → num). y ∈ cone_assignments(T(n)) ⇒ y(0) ∈ window_group(S, z).carrier",
												Derive(func(arg *Argument) {
													arg.Fix("y")
													assignment := arg.Assume()
													entry := arg.Have(
														"Read its first coordinate",
														"y(0) ∈ T(n).alphabet(0)",
														BySets(
															assignment,
															position,
															At(
																indexed_functions.IndexedFunctionsCoordinate,
																arg.Term("{j:num | j < T(n).arity}"),
																arg.Term("λj:num. 0"),
																arg.Term("T(n).alphabet"),
																arg.Term("0"),
																arg.Term("y")),
															At(cone_context.ConeAssignmentsDef, arg.Term("T(n)"))))
													carrier := arg.Have(
														"Identify the label alphabet",
														"T(n).alphabet(0) = window_group(S, z).carrier",
														ByArith(
															singleton,
															cone_translation.ConeLabelDef,
															cone_context.ConeArityDef,
															cone_context.ConeAlphabetDef,
															cone_context.ConeSectorDef))
													arg.Do(By(Normalized, entry, carrier))
												}))
											coordinate := arg.Have(
												"Its sole projection gives a legal argument",
												"probe_argument(T(n), window_group(S, z), J(n), x(0))",
												Derive(func(arg *Argument) {
													arg.Do(projections.Rw())
													arg.Do(By(
														values,
														position,
														At(
															cone_probe.ProbeArgumentDef,
															arg.Term("T(n)"),
															arg.Term("window_group(S, z)"),
															arg.Term("J(n)"),
															arg.Term("λy:(num → num). y(0)")),
														At(cone_context.ConeTypeDef, arg.Term("T(n)"), arg.Term("J(n)"), arg.Term("λy:(num → num). y(0)"))))
												}))
											arg.Do(By(identify, context, coordinate))
										}))
									equivalent := arg.Have(
										"The longer reference context and the product agree on assignments",
										"cone_same_variables(R(suc(n)), E(n)) ∧ "+
											"E(n).legs = R(suc(n)).legs ∧ "+
											"E(n).site = R(suc(n)).site ∧ "+
											"(∀y:(num → num). y ∈ cone_assignments(R(suc(n))) ⇒ E(n).body(y) = R(suc(n)).body(y))",
										By(
											reference,
											singleton,
											product,
											fieldData,
											At(
												referenceProduct,
												S,
												arg.Term("z"),
												arg.Term("n"),
												arg.Term("J"),
												arg.Term("R"),
												arg.Term("T"),
												arg.Term("E"))))
									lastBound := arg.Have(
										"The cost of the last reading covers its capacity",
										"probe_capacity(window_field(S, z), window_price(S, z), P(n), depth_site(&0)) ≤ "+
											"probe_list_cost(window_field(S, z), window_price(S, z), T(n), λi:num. P(n), λi:num. x(0), 1)",
										Derive(func(arg *Argument) {
											both := arg.Have(
												"Both the profile and the associated tap are admissible",
												"probe_on(window_field(S, z), window_valuation(S, z), window_group(S, z), J(n), P(n)) ∧ "+
													"probe_on(window_field(S, z), "+
													"    window_valuation(S, z), "+
													"    window_group(S, z), "+
													"    J(n), "+
													"    probe_tap(window_field(S, z), window_group(S, z), J(n), depth_site(&0)))",
												By(valid, indices))
											commute := arg.Have(
												"Swap the two probes in their joint length",
												"probe_length(window_field(S, z), "+
													"    window_price(S, z), "+
													"    probe_join(window_field(S, z), "+
													"        P(n), "+
													"        probe_tap(window_field(S, z), window_group(S, z), J(n), depth_site(&0)))) = "+
													"probe_length(window_field(S, z), "+
													"    window_price(S, z), "+
													"    probe_join(window_field(S, z), "+
													"        probe_tap(window_field(S, z), window_group(S, z), J(n), depth_site(&0)), "+
													"        P(n)))",
												ByArith(
													localData[0],
													both,
													At(
														probe_lattice.ProbeJoinSwapValue,
														arg.Term("window_field(S, z)"),
														arg.Term("window_valuation(S, z)"),
														arg.Term("window_price(S, z)"),
														arg.Term("window_group(S, z)"),
														arg.Term("J(n)"),
														arg.Term("P(n)"),
														arg.Term("probe_tap(window_field(S, z), window_group(S, z), J(n), depth_site(&0))")),
													At(
														probe_lattice.ProbeJoinOn,
														arg.Term("window_field(S, z)"),
														arg.Term("window_valuation(S, z)"),
														arg.Term("window_price(S, z)"),
														arg.Term("window_group(S, z)"),
														arg.Term("J(n)"),
														arg.Term("P(n)"),
														arg.Term("probe_tap(window_field(S, z), window_group(S, z), J(n), depth_site(&0))")),
													At(
														probe_lattice.ProbeJoinOn,
														arg.Term("window_field(S, z)"),
														arg.Term("window_valuation(S, z)"),
														arg.Term("window_price(S, z)"),
														arg.Term("window_group(S, z)"),
														arg.Term("J(n)"),
														arg.Term("probe_tap(window_field(S, z), window_group(S, z), J(n), depth_site(&0))"),
														arg.Term("P(n)")),
													At(
														cone_probe.ProbeLengthDef,
														arg.Term("window_field(S, z)"),
														arg.Term("window_price(S, z)"),
														arg.Term(
															"probe_join(window_field(S, z), "+
																"    P(n), "+
																"    probe_tap(window_field(S, z), window_group(S, z), J(n), depth_site(&0)))")),
													At(
														cone_probe.ProbeLengthDef,
														arg.Term("window_field(S, z)"),
														arg.Term("window_price(S, z)"),
														arg.Term(
															"probe_join(window_field(S, z), "+
																"    probe_tap(window_field(S, z), window_group(S, z), J(n), depth_site(&0)), "+
																"    P(n))"))))
											data := arg.Have(
												"Read the sector and group of the profile",
												"P(n).group(0) = window_group(S, z) ∧ P(n).context.sector(0) = J(n)",
												By(
													both,
													At(
														cone_probe.ProbeOn,
														arg.Term("window_field(S, z)"),
														arg.Term("window_valuation(S, z)"),
														arg.Term("window_group(S, z)"),
														arg.Term("J(n)"),
														arg.Term("P(n)"))))
											capacity := arg.Have(
												"Express the capacity as the difference in lengths",
												"probe_capacity(window_field(S, z), window_price(S, z), P(n), depth_site(&0)) = "+
													"probe_length(window_field(S, z), window_price(S, z), P(n)) - "+
													"probe_length(window_field(S, z), "+
													"    window_price(S, z), "+
													"    probe_tap(window_field(S, z), window_group(S, z), J(n), depth_site(&0)))",
												By(
													data,
													At(
														probe_lattice.ProbeCapacityDef,
														arg.Term("window_field(S, z)"),
														arg.Term("window_price(S, z)"),
														arg.Term("P(n)"),
														arg.Term("depth_site(&0)"))))
											defect := arg.Have(
												"The forward defect is the capacity plus the reverse defect",
												"probe_defect(window_field(S, z), "+
													"    window_price(S, z), "+
													"    P(n), "+
													"    probe_tap(window_field(S, z), window_group(S, z), J(n), depth_site(&0))) = "+
													"probe_defect(window_field(S, z), "+
													"    window_price(S, z), "+
													"    probe_tap(window_field(S, z), window_group(S, z), J(n), depth_site(&0)), "+
													"    P(n)) + "+
													"probe_capacity(window_field(S, z), window_price(S, z), P(n), depth_site(&0))",
												ByArith(
													capacity,
													commute,
													At(
														probe_lattice.ProbeDefectDef,
														arg.Term("window_field(S, z)"),
														arg.Term("window_price(S, z)"),
														arg.Term("P(n)"),
														arg.Term("probe_tap(window_field(S, z), window_group(S, z), J(n), depth_site(&0))")),
													At(
														probe_lattice.ProbeDefectDef,
														arg.Term("window_field(S, z)"),
														arg.Term("window_price(S, z)"),
														arg.Term("probe_tap(window_field(S, z), window_group(S, z), J(n), depth_site(&0))"),
														arg.Term("P(n)"))))
											sign := arg.Have(
												"The reverse defect is nonnegative",
												"&0 ≤ "+
													"probe_defect(window_field(S, z), "+
													"    window_price(S, z), "+
													"    probe_tap(window_field(S, z), window_group(S, z), J(n), depth_site(&0)), "+
													"    P(n))",
												By(
													localData[0],
													both,
													At(
														probe_lattice.ProbeDefectAttained,
														arg.Term("window_field(S, z)"),
														arg.Term("window_valuation(S, z)"),
														arg.Term("window_price(S, z)"),
														arg.Term("window_group(S, z)"),
														arg.Term("J(n)"),
														arg.Term("P(n)"),
														arg.Term("probe_tap(window_field(S, z), window_group(S, z), J(n), depth_site(&0))"))))
											projection := arg.Have(
												"Read the sole projection",
												"x(0) = λy:(num → num). y(0)",
												ByArith(projections))
											cost := arg.Have(
												"Compute the forward defect by attaching this probe to the tap",
												"probe_defect(window_field(S, z), "+
													"    window_price(S, z), "+
													"    P(n), "+
													"    probe_tap(window_field(S, z), window_group(S, z), J(n), depth_site(&0))) = "+
													"probe_cost(window_field(S, z), window_price(S, z), T(n), P(n), x(0))",
												By(
													localData[0],
													both,
													last,
													projection,
													At(
														probe_lattice.ProbeDefectAttained,
														arg.Term("window_field(S, z)"),
														arg.Term("window_valuation(S, z)"),
														arg.Term("window_price(S, z)"),
														arg.Term("window_group(S, z)"),
														arg.Term("J(n)"),
														arg.Term("probe_tap(window_field(S, z), window_group(S, z), J(n), depth_site(&0))"),
														arg.Term("P(n)"))))
											one := arg.Have(
												"Identify this attachment with the singleton list",
												"probe_list_cost(window_field(S, z), window_price(S, z), T(n), λi:num. P(n), λi:num. x(0), 1) = "+
													"probe_cost(window_field(S, z), window_price(S, z), T(n), P(n), x(0))",
												By(
													localData[0],
													both,
													last,
													At(
														probe_lattice.ProbeListCostOne,
														arg.Term("window_field(S, z)"),
														arg.Term("window_valuation(S, z)"),
														arg.Term("window_price(S, z)"),
														arg.Term("window_group(S, z)"),
														arg.Term("J(n)"),
														arg.Term("T(n)"),
														arg.Term("P(n)"),
														arg.Term("x(0)"))))
											arg.Do(ByArith(defect, cost, one, sign))
										}))
									singletonCost := arg.Have(
										"Keep its cost bound in list form",
										"probe_list_cost(window_field(S, z), window_price(S, z), E(n), P, x, suc(n)) = "+
											"probe_list_cost(window_field(S, z), window_price(S, z), R(n), P, x, n) + "+
											"probe_list_cost(window_field(S, z), window_price(S, z), T(n), λi:num. P(n), λi:num. x(0), 1)",
										Derive(func(arg *Argument) {
											before := arg.Have(
												"Read the preceding prefix",
												"cone_context_on(window_field(S, z), window_valuation(S, z), R(n)) ∧ "+
													"R(n).arity = n ∧ "+
													"(∀i:num. "+
													"    i < n ⇒ "+
													"    probe_on(window_field(S, z), window_valuation(S, z), window_group(S, z), J(i), P(i)) ∧ "+
													"    probe_argument(R(n), window_group(S, z), J(i), x(i)))",
												By(indices, At(admissible, arg.Term("n"))))
											longer := arg.Have(
												"Read the extended prefix",
												"cone_context_on(window_field(S, z), window_valuation(S, z), R(suc(n))) ∧ "+
													"R(suc(n)).arity = suc(n) ∧ "+
													"(∀i:num. "+
													"    i < suc(n) ⇒ "+
													"    probe_on(window_field(S, z), window_valuation(S, z), window_group(S, z), J(i), P(i)) ∧ "+
													"    probe_argument(R(suc(n)), window_group(S, z), J(i), x(i)))",
												By(length, At(admissible, arg.Term("suc(n)"))))
											lastLegal := arg.Have(
												"The last reading is valid in the singleton context",
												Statement{
													Binders:    "∀i:num.",
													Hypotheses: []string{"i < 1"},
													Conclusion: "probe_on(window_field(S, z), " +
														"    window_valuation(S, z), " +
														"    window_group(S, z), " +
														"    J(n), " +
														"    P(n)) ∧ " +
														"probe_argument(T(n), window_group(S, z), J(n), x(0))",
												},
												By(valid, indices, last))
											allLegal := arg.Have(
												"Every reading remains valid on the product",
												Statement{
													Binders:    "∀i:num.",
													Hypotheses: []string{"i < suc(n)"},
													Conclusion: "probe_on(window_field(S, z), " +
														"    window_valuation(S, z), " +
														"    window_group(S, z), " +
														"    J(i), " +
														"    P(i)) ∧ " +
														"probe_argument(E(n), window_group(S, z), J(i), x(i))",
												},
												Derive(func(arg *Argument) {
													arg.Fix("i")
													index := arg.Assume()
													arg.Do(By(
														index,
														equivalent,
														longer,
														At(
															cone_probe.ProbeArgumentSameVariables,
															arg.Term("R(suc(n))"),
															arg.Term("E(n)"),
															arg.Term("window_group(S, z)"),
															arg.Term("J(i)"),
															arg.Term("x(i)"))))
												}))
											embedding := arg.Have(
												"The identity on the extended prefix is injective",
												"injective_on({i:num | i < suc(n)}, λv:num. v)",
												By(functions.InjectiveOnDef))
											first := arg.Have(
												"The earlier projections read the first factor",
												Statement{
													Binders:    "∀i:num.",
													Hypotheses: []string{"i < n"},
													Conclusion: "P(i) = P(i) ∧ (∀u:(num → num). x(i, u) = x(i, λj:num. COND(j < R(n).arity, u(j), 0)))",
												},
												ByArith(projections, before))
											second := arg.Have(
												"The final projection reads the second factor",
												"∀i:num. i < 1 ⇒ P(n + i) = P(n) ∧ (∀u:(num → num). x(n + i, u) = x(0, λj:num. u(R(n).arity + j)))",
												ByArith(projections, before))
											size := arg.Have(
												"The product has the required total length",
												"E(n) = cone_product(window_field(S, z), R(n), T(n)) ∧ "+
													"suc(n) = n + 1 ∧ "+
													"(∀i:num. i < suc(n) ⇒ i < suc(n))",
												ByArith(product))
											firstPull := arg.Have(
												"The identity pullback preserves all earlier readings",
												Statement{
													Binders:    "∀i:num.",
													Hypotheses: []string{"i < n"},
													Conclusion: "P(i) = P(i) ∧ " +
														"(∀u:(num → num). x(i, u) = x(i, cone_assignment_pull(R(n).arity, λv:num. v, u)))",
												},
												Derive(func(arg *Argument) {
													arg.Do(projections.Rw())
													arg.Do(Simp(Fwd(cone_context.ConeAssignmentPullDef)))
													arg.Do(ByArith(before))
												}))
											arg.Do(By(
												firstPull,
												first,
												second,
												lastLegal,
												allLegal,
												embedding,
												size,
												before,
												longer,
												last,
												localData[0],
												At(
													probe_lattice.ProbeListProductCost,
													arg.Term("window_field(S, z)"),
													arg.Term("window_valuation(S, z)"),
													arg.Term("window_price(S, z)"),
													arg.Term("R(n)"),
													arg.Term("T(n)"),
													arg.Term("E(n)"),
													arg.Term("P"),
													arg.Term("λi:num. P(n)"),
													arg.Term("P"),
													arg.Term("x"),
													arg.Term("λi:num. x(0)"),
													arg.Term("x"),
													arg.Term("λi:num. window_group(S, z)"),
													arg.Term("λi:num. window_group(S, z)"),
													arg.Term("λi:num. window_group(S, z)"),
													arg.Term("J"),
													arg.Term("λi:num. J(n)"),
													arg.Term("J"),
													arg.Term("n"),
													arg.Term("1"),
													arg.Term("suc(n)"),
													arg.Term("λv:num. v"))))
										}))
									attachedArguments := arg.Have(
										"Read the entire list on the longer reference",
										"cone_context_on(window_field(S, z), window_valuation(S, z), R(suc(n))) ∧ "+
											"R(suc(n)).arity = suc(n) ∧ "+
											"(∀i:num. "+
											"    i < suc(n) ⇒ "+
											"    probe_on(window_field(S, z), window_valuation(S, z), window_group(S, z), J(i), P(i)) ∧ "+
											"    probe_argument(R(suc(n)), window_group(S, z), J(i), x(i)))",
										By(length, At(admissible, arg.Term("suc(n)"))))
									sameCost := arg.Have(
										"Passing from the reference context to the product preserves list cost",
										"probe_list_cost(window_field(S, z), window_price(S, z), R(suc(n)), P, x, suc(n)) = "+
											"probe_list_cost(window_field(S, z), window_price(S, z), E(n), P, x, suc(n))",
										By(
											fieldData,
											equivalent,
											attachedArguments,
											At(
												transportCost,
												S,
												arg.Term("z"),
												arg.Term("n"),
												arg.Term("J"),
												arg.Term("R"),
												arg.Term("E"),
												arg.Term("P"),
												arg.Term("x"))))
									arg.Do(ByArith(split, singletonCost, sameCost, bound, lastBound))
								})
						}))
					combined := arg.Have(
						"Apply the prefix bound at full length",
						"Σ_{i<2 * k} probe_capacity(window_field(S, z), window_price(S, z), P(i), depth_site(&0)) ≤ "+
							"probe_list_cost(window_field(S, z), window_price(S, z), R(2 * k), P, x, 2 * k)",
						ByArith(At(prefix, arg.Term("2 * k"))))
					arg.Do(ByArith(combined, price, identify))
				}))
			large := arg.Have(
				"Keep the estimate on a large set",
				"{z:D | "+
					"    Σ_{j<2 * k} probe_capacity(window_field(S, z), window_price(S, z), profile_probe(S, conv_sector(k, I₁, I₂, j), &0, Dp, z), depth_site(&0)) ≤ "+
					"    probe_list_cost(window_field(S, z), "+
					"        window_price(S, z), "+
					"        K(z), "+
					"        λj:num. profile_probe(S, conv_sector(k, I₁, I₂, j), &0, Dp, z), "+
					"        f(z), "+
					"        2 * k)} ∈ "+
					"S.filter",
				By(
					ultra,
					prices,
					windows,
					together,
					pointwise,
					ultrafilter.UltraLargeOfThree.At(
						arg.TermAs[Set[Set[D]]]("S.filter"),
						arg.TermAs[Set[D]](
							"{z:D | tensor_functional(window_field(S, z), window_valuation(S, z), window_price(S, z))}"),
						arg.TermAs[Set[D]](
							"{z:D | "+
								"    nf_host(S.base(z)) ∧ "+
								"    (∃t:real. &0 < t ∧ S.point(z) ∈ price_system(H, t, p)) ∧ "+
								"    window_ring_on(S, z)}"),
						arg.TermAs[Set[D]](
							"{z:D | "+
								"    ∀j:num. "+
								"        j ∈ {j:num | j < 2 * k} ⇒ "+
								"        z ∈ "+
								"        {z:D | "+
								"            probe_on(window_field(S, z), "+
								"                window_valuation(S, z), "+
								"                window_group(S, z), "+
								"                conv_sector(k, I₁, I₂, j), "+
								"                profile_probe(S, conv_sector(k, I₁, I₂, j), &0, Dp, z)) ∧ "+
								"            probe_on(window_field(S, z), "+
								"                window_valuation(S, z), "+
								"                window_group(S, z), "+
								"                conv_sector(k, I₁, I₂, j), "+
								"                probe_tap(window_field(S, z), "+
								"                    window_group(S, z), "+
								"                    conv_sector(k, I₁, I₂, j), "+
								"                    depth_site(&0)))}}"),
						arg.TermAs[Set[D]](
							"{z:D | "+
								"    Σ_{j<2 * k} probe_capacity(window_field(S, z), window_price(S, z), profile_probe(S, conv_sector(k, I₁, I₂, j), &0, Dp, z), depth_site(&0)) ≤ "+
								"    probe_list_cost(window_field(S, z), "+
								"        window_price(S, z), "+
								"        K(z), "+
								"        λj:num. profile_probe(S, conv_sector(k, I₁, I₂, j), &0, Dp, z), "+
								"        f(z), "+
								"        2 * k)}"))))
			comparison := arg.Have(
				"Pass from the capacity sum to its limit",
				Statement{
					Binders:    "∀e:real.",
					Hypotheses: []string{"&0 < e"},
					Conclusion: "{z:D | " +
						"    A < " +
						"    probe_list_cost(window_field(S, z), " +
						"        window_price(S, z), " +
						"        K(z), " +
						"        λj:num. profile_probe(S, conv_sector(k, I₁, I₂, j), &0, Dp, z), " +
						"        f(z), " +
						"        2 * k) + " +
						"    e} ∈ " +
						"S.filter",
				},
				Derive(func(arg *Argument) {
					arg.Fix("e")
					tolerance := arg.Assume()
					approximation := arg.Have(
						"Approximate the limit by the capacity sum",
						"{z:D | "+
							"    |Σ_{j<2 * k} probe_capacity(window_field(S, z), window_price(S, z), profile_probe(S, conv_sector(k, I₁, I₂, j), &0, Dp, z), depth_site(&0)) - "+
							"        A| < "+
							"    e} ∈ "+
							"S.filter",
						By(
							summed,
							tolerance,
							At(
								probe_limit.UltraEqualDef,
								arg.Term("S.filter"),
								arg.Term(
									"λz:D. "+
										"    Σ_{j<2 * k} probe_capacity(window_field(S, z), window_price(S, z), profile_probe(S, conv_sector(k, I₁, I₂, j), &0, Dp, z), depth_site(&0))"),
								arg.Term("λz:D. A"))))
					compare := arg.Have(
						"Use the pointwise bound with the chosen tolerance",
						Statement{
							Binders: "∀z:D.",
							Hypotheses: []string{
								"Σ_{j<2 * k} probe_capacity(window_field(S, z), window_price(S, z), profile_probe(S, conv_sector(k, I₁, I₂, j), &0, Dp, z), depth_site(&0)) ≤ " +
									"probe_list_cost(window_field(S, z), " +
									"    window_price(S, z), " +
									"    K(z), " +
									"    λj:num. profile_probe(S, conv_sector(k, I₁, I₂, j), &0, Dp, z), " +
									"    f(z), " +
									"    2 * k)",
								"|Σ_{j<2 * k} probe_capacity(window_field(S, z), window_price(S, z), profile_probe(S, conv_sector(k, I₁, I₂, j), &0, Dp, z), depth_site(&0)) - " +
									"    A| < " +
									"e",
							},
							Conclusion: "A < " +
								"probe_list_cost(window_field(S, z), " +
								"    window_price(S, z), " +
								"    K(z), " +
								"    λj:num. profile_probe(S, conv_sector(k, I₁, I₂, j), &0, Dp, z), " +
								"    f(z), " +
								"    2 * k) + " +
								"e",
						},
						ByArith())
					arg.Do(By(
						ultra,
						large,
						approximation,
						compare,
						ultrafilter.UltraLargeOfTwo.At(
							arg.TermAs[Set[Set[D]]]("S.filter"),
							arg.TermAs[Set[D]](
								"{z:D | "+
									"    Σ_{j<2 * k} probe_capacity(window_field(S, z), window_price(S, z), profile_probe(S, conv_sector(k, I₁, I₂, j), &0, Dp, z), depth_site(&0)) ≤ "+
									"    probe_list_cost(window_field(S, z), "+
									"        window_price(S, z), "+
									"        K(z), "+
									"        λj:num. profile_probe(S, conv_sector(k, I₁, I₂, j), &0, Dp, z), "+
									"        f(z), "+
									"        2 * k)}"),
							arg.TermAs[Set[D]](
								"{z:D | "+
									"    |Σ_{j<2 * k} probe_capacity(window_field(S, z), window_price(S, z), profile_probe(S, conv_sector(k, I₁, I₂, j), &0, Dp, z), depth_site(&0)) - "+
									"        A| < "+
									"    e}"),
							arg.TermAs[Set[D]](
								"{z:D | "+
									"    A < "+
									"    probe_list_cost(window_field(S, z), "+
									"        window_price(S, z), "+
									"        K(z), "+
									"        λj:num. profile_probe(S, conv_sector(k, I₁, I₂, j), &0, Dp, z), "+
									"        f(z), "+
									"        2 * k) + "+
									"    e}"))))
				}))
			arg.Show(
				"The full input cost dominates the sum of the capacity integrals in the limit",
				By(
					comparison,
					At(
						probe_limit.UltraBelowDef,
						arg.Term("S.filter"),
						arg.Term("λz:D. A"),
						arg.Term(
							"λz:D. "+
								"    probe_list_cost(window_field(S, z), "+
								"        window_price(S, z), "+
								"        K(z), "+
								"        λj:num. profile_probe(S, conv_sector(k, I₁, I₂, j), &0, Dp, z), "+
								"        f(z), "+
								"        2 * k)"))))
		})
	}),
})}
