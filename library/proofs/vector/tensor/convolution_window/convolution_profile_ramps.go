package convolution_window

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/analysis/bose_measure"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/measure/density_measure"
	"github.com/euc-ai/xugo/library/proofs/measure/measurable_function"
	"github.com/euc-ai/xugo/library/proofs/measure/measure_integral"
	"github.com/euc-ai/xugo/library/proofs/measure/measure_space"
	"github.com/euc-ai/xugo/library/proofs/measure/product_coordinates/product_coordinates"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_div_mod"
	"github.com/euc-ai/xugo/library/proofs/real/real_archimedean"
	"github.com/euc-ai/xugo/library/proofs/real/real_order_ring"
	"github.com/euc-ai/xugo/library/proofs/real/real_sup_inf"
	"github.com/euc-ai/xugo/library/proofs/real/real_topology"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/sigma_algebra"
	"github.com/euc-ai/xugo/library/proofs/topology/borel_space"
	"github.com/euc-ai/xugo/library/proofs/topology/continuous"
	"github.com/euc-ai/xugo/library/proofs/topology/topological_space"
	"github.com/euc-ai/xugo/library/proofs/topology/ultrafilter"
	"github.com/euc-ai/xugo/library/proofs/vector/euclidean"
	"github.com/euc-ai/xugo/library/proofs/vector/euclidean_topology"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_probe"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/momentum_profile"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/plane_sector"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/probe_lattice"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/probe_limit"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_window"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_space"
	"github.com/euc-ai/xugo/library/registry"
)

// RampSupply — the maximum of the translated sampled ramps of a
// slot is supplied by the list of all samples attached to the fresh context:
// on each slot the adjusted envelope is the positive part of the maximum of
// the translated samples, and finite prefix maxima realize it by
// successively joining the supplied probes.
var RampSupply = rampSupplyThm{family.Add(registry.ProofEntry{
	Name: "RampSupply",
	Key:  "prop_de4812d365262eb5",
	Reading: "S is an ultra window system and the local limit system at the scale κ / b; the " +
		"ray G is sampled at the chord parameter a with the step τ into n samples per slot, Pa " +
		"lists the sample probes slot by slot and fa repeats the argument of the slot, and Ga is " +
		"the adjusted envelope's probe at this step and sample count. The list of all samples is " +
		"read on a large set, and the slot j has a limit argument in the fresh context.",
	Build: family.Theorem(Statement{
		Binders: "∀k:num. " +
			"∀S:window_system(D). " +
			"∀K:(D → cone_context(rational_function(complex))). " +
			"∀Pa:(D → num → cone_probe(rational_function(complex))). " +
			"∀a:real. " +
			"∀n:num. " +
			"∀fa:(D → num → (num → num) → num). " +
			"∀Ga:(D → num → cone_probe(rational_function(complex))). " +
			"∀f:(D → num → (num → num) → num). " +
			"∀I:(num → prod(real, real)). " +
			"∀Rp:(num → num → (num → real) → real). " +
			"∀Gd:(real → num → D → num → cone_probe(rational_function(complex))). " +
			"∀τ:real. " +
			"∀b:num. " +
			"∀G:(real → num → (num → real) → real). " +
			"∀H:(site_tensor(complex, num → real) → real). " +
			"∀p:num. " +
			"∀κ:real. " +
			"∀j:num.",
		Hypotheses: []string{
			"ultra_window(S)",
			"∀j₄:num. " +
				"    j₄ < 2 * k + (2 * k - 1) ⇒ " +
				"    fst(I(j₄)) < snd(I(j₄)) ∧ (∀r:num. r < n ⇒ momentum_profile(I(j₄), &0, Rp(j₄, r)))",
			"Ga = Gd(τ, n)",
			"Pa = λz:D. λj₄:num. profile_probe(S, I(div(j₄, n)), &0, Rp(div(j₄, n), rem(j₄, n)), z)",
			"fa = λz:D. λj₄:num. f(z, div(j₄, n))",
			"Rp = conv_sample_ramp(a, G, τ)",
			"Gd = " +
				"λτ:real. λn:num. λz:D. λi:num. " +
				"    profile_probe(S, I(i), &0, conv_adjusted_envelope(a, G, τ, n, i), z)",
			"a ≤ &1",
			"&0 < τ",
			"0 < n",
			"local_limit_system(H, p, κ / &b, S)",
			"probe_limit_context(S.filter, window_field(S), window_valuation(S), K)",
			"probe_limit_argument(S.filter, K, window_group(S), λz:D. I(j), λz:D. f(z, j))",
			"{z:D | " +
				"    ∀j₄:num. " +
				"        j₄ < (2 * k + (2 * k - 1)) * n ⇒ " +
				"        probe_on(window_field(S, z), " +
				"            window_valuation(S, z), " +
				"            window_group(S, z), " +
				"            I(div(j₄, n)), " +
				"            Pa(z, j₄)) ∧ " +
				"        probe_argument(K(z), window_group(S, z), I(div(j₄, n)), fa(z, j₄))} ∈ " +
				"S.filter",
			"j < 2 * k + (2 * k - 1)",
		},
		Conclusion: "probe_limit_supplied(S.filter, " +
			"    window_field(S), " +
			"    window_valuation(S), " +
			"    window_price(S), " +
			"    λz:D. " +
			"        probe_list_attach(window_field(S, z), " +
			"            K(z), " +
			"            λr₄:num. " +
			"                probe_translate(Pa(z, r₄), depth_site((&1 - a) * -(&rem(r₄, n) * τ) + a * &0)), " +
			"            fa(z), " +
			"            (2 * k + (2 * k - 1)) * n), " +
			"    λz:D. Ga(z, j), " +
			"    probe_limit_carry(K, λz:D. λv:num. v, λz:D. f(z, j)))",
	}, func(
		arg *Argument,
		k *Expr[Nat],
		S *Expr[WindowSystem[D]],
		K *Arrow[D, ConeContext[blockScalar]],
		Pa *Arrow[D, Fun[Nat, ConeProbe[blockScalar]]],
		a *Expr[Real],
		n *Expr[Nat],
		fa *Arrow[D, Fun[Nat, Fun[Fun[Nat, Nat], Nat]]],
		Ga *Arrow[D, Fun[Nat, ConeProbe[blockScalar]]],
		f *Arrow[D, Fun[Nat, Fun[Fun[Nat, Nat], Nat]]],
		I *Arrow[Nat, Prod[Real, Real]],
		Rp *Arrow[Nat, Fun[Nat, Fun[Fun[Nat, Real], Real]]],
		Gd *Arrow[Real, Fun[Nat, Fun[D, Fun[Nat, ConeProbe[blockScalar]]]]],
		τ *Expr[Real],
		b *Expr[Nat],
		G *Arrow[Real, Fun[Nat, Fun[Fun[Nat, Real], Real]]],
		H *Arrow[SiteTensor[Complex, Fun[Nat, Real]], Real],
		p *Expr[Nat],
		κ *Expr[Real],
		j *Expr[Nat],
		window, validRamps, averaged, samples, repeated, rampsDef, averages, weight, step, count, local, limitContext, argument, sampledLarge, slot Fact,
	) {
		ultraParts := arg.Conjuncts(
			arg.Unfolded(window, UltraWindowDef),
			"The filter is an ultrafilter",
			"The window system is a probe limit system")
		ultra, system := ultraParts[0], ultraParts[1]
		ramps := arg.Unfolded(rampsDef, ConvSampleRampDef)
		attached := arg.Let(
			"Z",
			arg.Term(
				"λz:D. "+
					"    probe_list_attach(window_field(S, z), "+
					"        K(z), "+
					"        λj:num. probe_translate(Pa(z, j), depth_site((&1 - a) * -(&rem(j, n) * τ) + a * &0)), "+
					"        fa(z), "+
					"        (2 * k + (2 * k - 1)) * n)"))
		carried := arg.Let("x", arg.Term("λj:num. probe_limit_carry(K, λz:D. λv:num. v, λz:D. f(z, j))"))
		translate := arg.Have(
			"Read a sample after translating its probe",
			Statement{
				Binders: "∀z:D. ∀j:num.",
				Hypotheses: []string{
					"probe_on(window_field(S, z), window_valuation(S, z), window_group(S, z), I(div(j, n)), Pa(z, j))",
				},
				Conclusion: "probe_on(window_field(S, z), " +
					"    window_valuation(S, z), " +
					"    window_group(S, z), " +
					"    I(div(j, n)), " +
					"    probe_translate(Pa(z, j), depth_site((&1 - a) * -(&rem(j, n) * τ) + a * &0)))",
			},
			By(cone_probe.ProbeTranslateOn, plane_sector.DepthSiteInPlane))
		restrict := arg.Have(
			"Keep each argument with its translated probe",
			"{z:D | "+
				"    ∀j:num. "+
				"        j < (2 * k + (2 * k - 1)) * n ⇒ "+
				"        probe_on(window_field(S, z), "+
				"            window_valuation(S, z), "+
				"            window_group(S, z), "+
				"            I(div(j, n)), "+
				"            probe_translate(Pa(z, j), depth_site((&1 - a) * -(&rem(j, n) * τ) + a * &0))) ∧ "+
				"        probe_argument(K(z), window_group(S, z), I(div(j, n)), fa(z, j))} ∈ "+
				"S.filter",
			By(
				ultra,
				sampledLarge,
				translate,
				ultrafilter.UltraSuperset.At(
					arg.TermAs[Set[Set[D]]]("S.filter"),
					arg.TermAs[Set[D]](
						"{z:D | "+
							"    ∀j:num. "+
							"        j < (2 * k + (2 * k - 1)) * n ⇒ "+
							"        probe_on(window_field(S, z), "+
							"            window_valuation(S, z), "+
							"            window_group(S, z), "+
							"            I(div(j, n)), "+
							"            Pa(z, j)) ∧ "+
							"        probe_argument(K(z), window_group(S, z), I(div(j, n)), fa(z, j))}"),
					arg.TermAs[Set[D]](
						"{z:D | "+
							"    ∀j:num. "+
							"        j < (2 * k + (2 * k - 1)) * n ⇒ "+
							"        probe_on(window_field(S, z), "+
							"            window_valuation(S, z), "+
							"            window_group(S, z), "+
							"            I(div(j, n)), "+
							"            probe_translate(Pa(z, j), depth_site((&1 - a) * -(&rem(j, n) * τ) + a * &0))) ∧ "+
							"        probe_argument(K(z), window_group(S, z), I(div(j, n)), fa(z, j))}"))))
		extension := arg.Have(
			"Attach all samples through the identity extension",
			"probe_limit_extension(S.filter, window_field(S), window_valuation(S), K, Z, λz:D. λv:num. v) ∧ "+
				"(∀j:num. "+
				"    j < (2 * k + (2 * k - 1)) * n ⇒ "+
				"    probe_limit_supplied(S.filter, "+
				"        window_field(S), "+
				"        window_valuation(S), "+
				"        window_price(S), "+
				"        Z, "+
				"        λz:D. probe_translate(Pa(z, j), depth_site((&1 - a) * -(&rem(j, n) * τ) + a * &0)), "+
				"        probe_limit_carry(K, λz:D. λv:num. v, λz:D. fa(z, j))))",
			By(
				attached,
				system,
				limitContext,
				restrict,
				At(
					probe_limit.ProbeLimitListSelfSupply,
					arg.Term("S.filter"),
					arg.Term("window_field(S)"),
					arg.Term("window_valuation(S)"),
					arg.Term("window_price(S)"),
					K,
					arg.Term(
						"λz:D. λj:num. probe_translate(Pa(z, j), depth_site((&1 - a) * -(&rem(j, n) * τ) + a * &0))"),
					fa,
					arg.Term("λz:D. λj:num. window_group(S, z)"),
					arg.Term("λz:D. λj:num. I(div(j, n))"),
					arg.Term("(2 * k + (2 * k - 1)) * n"))))
		shift := arg.Let("w", arg.Term("λr:num. (&1 - a) * -(&r * τ) + a * &0"))
		adjusted := arg.Let("Y", arg.Term("λr:num. λξ:(num → real). Rp(j, r, ξ) + w(r)"))
		prefix := arg.Let(
			"L",
			arg.Term(
				"λq:num. λξ:(num → real). "+
					"    COND(q = 0, Rp(j, 0, ξ), max(&0, sup(image(λr:num. Y(r, ξ), {r:num | r < q}))))"))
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
				At(tensor_window.WindowContextDef, S, arg.Term("Z"))))
		sector := arg.Have(
			"Each sample is a profile on the selected sector",
			"fst(I(j)) < snd(I(j)) ∧ (∀r:num. r < n ⇒ momentum_profile(I(j), &0, Rp(j, r)))",
			By(validRamps, slot))
		value := arg.Have(
			"Carry the slot value into the attached context",
			"window_value(S, Z, I(j), x(j))",
			By(
				ultra,
				extension,
				argument,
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
					arg.Term("λz:D. I(j)"),
					arg.Term("λz:D. f(z, j)")),
				At(tensor_window.WindowValueDef, S, arg.Term("Z"), arg.Term("I(j)"), arg.Term("x(j)"))))
		supply := arg.Have(
			"Each sampled ramp supplies its translated probe",
			Statement{
				Binders:    "∀r:num.",
				Hypotheses: []string{"r < n"},
				Conclusion: "w(r) ≤ &0 ∧ " +
					"momentum_profile(I(j), &0, Rp(j, r)) ∧ " +
					"window_supplied(S, " +
					"    Z, " +
					"    λz:D. probe_translate(profile_probe(S, I(j), &0, Rp(j, r), z), depth_site(w(r))), " +
					"    x(j))",
			},
			Derive(func(arg *Argument) {
				arg.Fix("r")
				sample := arg.Assume()
				address := arg.Have(
					"Flatten the slot and sample indices into a list position",
					"j * n + r < (2 * k + (2 * k - 1)) * n ∧ div(j * n + r, n) = j ∧ rem(j * n + r, n) = r",
					Derive(func(arg *Argument) {
						recover := arg.Have(
							"Division recovers both indices",
							"div(j * n + r, n) = j ∧ rem(j * n + r, n) = r ∧ n ≠ 0",
							ByArith(sample, At(nat_div_mod.DivModMultAdd, n, arg.Term("r"), arg.Term("j"))))
						arg.Do(ByArith(
							slot,
							recover,
							At(nat_div_mod.LessEqRightDivEq, n, arg.Term("j * n + r"), arg.Term("2 * k + (2 * k - 1)"))))
					}))
				entry := arg.Have(
					"The attached list supplies this entry",
					"probe_limit_supplied(S.filter, "+
						"    window_field(S), "+
						"    window_valuation(S), "+
						"    window_price(S), "+
						"    Z, "+
						"    λz:D. "+
						"        probe_translate(Pa(z, j * n + r), "+
						"            depth_site((&1 - a) * -(&rem(j * n + r, n) * τ) + a * &0)), "+
						"    probe_limit_carry(K, λz:D. λv:num. v, λz:D. fa(z, j * n + r)))",
					By(address, extension))
				identify := arg.Have(
					"Identify its translation and depth shift",
					"(λz:D. "+
						"    probe_translate(Pa(z, j * n + r), "+
						"        depth_site((&1 - a) * -(&rem(j * n + r, n) * τ) + a * &0))) = "+
						"λz:D. probe_translate(profile_probe(S, I(j), &0, Rp(j, r), z), depth_site(w(r)))",
					ByArith(samples, address, shift))
				same := arg.Have(
					"This entry carries the selected slot value",
					"probe_limit_carry(K, λz:D. λv:num. v, λz:D. fa(z, j * n + r)) = x(j)",
					ByArith(repeated, address, carried))
				sign := arg.Have(
					"Each shift is nonpositive",
					"w(r) ≤ &0",
					Derive(func(arg *Argument) {
						factors := arg.Have(
							"Both the sample depth and the complementary weight are nonnegative",
							"&0 ≤ &r * τ ∧ &0 ≤ &1 - a",
							ByArith(step, weight))
						arg.Do(ByArith(shift, factors))
					}))
				arg.Do(By(
					sign,
					entry,
					same,
					identify,
					sample,
					sector,
					At(
						tensor_window.WindowSuppliedDef,
						S,
						arg.Term("Z"),
						arg.Term("λz:D. probe_translate(profile_probe(S, I(j), &0, Rp(j, r), z), depth_site(w(r)))"),
						arg.Term("x(j)"))))
			}))
		growing := arg.Have(
			"Each prefix maximum is a profile supplied by the samples",
			Statement{
				Binders:    "∀q:num.",
				Hypotheses: []string{"q ≤ n"},
				Conclusion: "momentum_profile(I(j), &0, L(q)) ∧ " +
					"window_supplied(S, Z, profile_probe(S, I(j), &0, L(q)), x(j))",
			},
			Derive(func(arg *Argument) {
				arg.Fix("q")
				arg.Induct(arg.Term("q"))
				arg.Base(
					"Start with the unshifted first sample",
					func(arg *Argument) {
						initial := arg.Have(
							"Identify the empty prefix with the initial ramp",
							"L(0) = Rp(j, 0)",
							Derive(func(arg *Argument) {
								arg.Do(Funext())
								arg.Do(ByArith(prefix))
							}))
						zero := arg.Have(
							"The first translation has depth zero",
							"w(0) = &0",
							ByArith(shift))
						identity := arg.Have(
							"Translation by zero leaves the first probe unchanged",
							"(λz:D. probe_translate(profile_probe(S, I(j), &0, Rp(j, 0), z), depth_site(w(0)))) = "+
								"profile_probe(S, I(j), &0, Rp(j, 0))",
							Derive(func(arg *Argument) {
								arg.Do(Funext())
								arg.Do(ByArith(zero, probe_lattice.ProbeTranslateOrigin))
							}))
						arg.Do(By(At(supply, arg.Term("0")), initial, identity, count))
					})
				arg.Step(
					"Join the next translated ramp",
					func(arg *Argument, previous Fact) {
						length := arg.Assume()
						indices := arg.Have(
							"The previous prefix and the next sample lie in range",
							"q < n ∧ q ≤ n",
							ByArith(length))
						current := arg.Have(
							"Read the prefix supply",
							"momentum_profile(I(j), &0, L(q)) ∧ window_supplied(S, Z, profile_probe(S, I(j), &0, L(q)), x(j))",
							By(indices, previous))
						next := arg.Have(
							"Read the next translated ramp",
							"w(q) ≤ &0 ∧ "+
								"momentum_profile(I(j), &0, Rp(j, q)) ∧ "+
								"window_supplied(S, "+
								"    Z, "+
								"    λz:D. probe_translate(profile_probe(S, I(j), &0, Rp(j, q), z), depth_site(w(q))), "+
								"    x(j))",
							By(indices, At(supply, arg.Term("q"))))
						profiles := arg.Have(
							"The translated ramp, its positive part and their join are profiles",
							"momentum_profile(I(j), w(q), λξ:(num → real). Rp(j, q, ξ) + w(q)) ∧ "+
								"momentum_profile(I(j), &0, λξ:(num → real). max(Rp(j, q, ξ) + w(q), &0)) ∧ "+
								"momentum_profile(I(j), &0, λξ:(num → real). max(L(q, ξ), max(Rp(j, q, ξ) + w(q), &0)))",
							Derive(func(arg *Argument) {
								sigma := arg.Have(
									"Use the Borel sigma algebra of the plane",
									"sigma_algebra_on(vec_plane, borel_sets(euclidean_topology(2)))",
									By(At(product_coordinates.BorelSetsSigmaAlgebra, arg.Term("2")), euclidean.VecPlaneDef))
								ramp := arg.Have(
									"Read measurability and bounds for the next ramp",
									"real_measurable(vec_plane, "+
										"    borel_sets(euclidean_topology(2)), "+
										"    λξ:(num → real). COND(ξ ∈ momentum_cone(I(j)), Rp(j, q, ξ), &0)) ∧ "+
										"(∃M:real. ∀ξ:(num → real). "+
										"    ξ ∈ momentum_cone(I(j)) ∧ &0 < ξ(1) ⇒ &0 ≤ Rp(j, q, ξ) ∧ Rp(j, q, ξ) ≤ M) ∧ "+
										"(∃δ:real. "+
										"    &0 < δ ∧ "+
										"    (∀ξ:(num → real). ξ ∈ momentum_cone(I(j)) ∧ &0 < ξ(1) ∧ ξ(1) < δ ⇒ Rp(j, q, ξ) = &0))",
									By(
										next,
										At(tensor_window.MomentumProfileDef, arg.Term("I(j)"), arg.Term("&0"), arg.Term("Rp(j, q)"))))
								prior := arg.Have(
									"Read the same data for the current maximum",
									"real_measurable(vec_plane, "+
										"    borel_sets(euclidean_topology(2)), "+
										"    λξ:(num → real). COND(ξ ∈ momentum_cone(I(j)), L(q, ξ), &0)) ∧ "+
										"(∃M:real. ∀ξ:(num → real). ξ ∈ momentum_cone(I(j)) ∧ &0 < ξ(1) ⇒ &0 ≤ L(q, ξ) ∧ L(q, ξ) ≤ M) ∧ "+
										"(∃δ:real. "+
										"    &0 < δ ∧ (∀ξ:(num → real). ξ ∈ momentum_cone(I(j)) ∧ &0 < ξ(1) ∧ ξ(1) < δ ⇒ L(q, ξ) = &0))",
									By(
										current,
										At(tensor_window.MomentumProfileDef, arg.Term("I(j)"), arg.Term("&0"), arg.Term("L(q)"))))
								measurable := arg.Have(
									"All three restrictions are measurable",
									"real_measurable(vec_plane, "+
										"    borel_sets(euclidean_topology(2)), "+
										"    λξ:(num → real). COND(ξ ∈ momentum_cone(I(j)), Rp(j, q, ξ) + w(q), w(q))) ∧ "+
										"real_measurable(vec_plane, "+
										"    borel_sets(euclidean_topology(2)), "+
										"    λξ:(num → real). COND(ξ ∈ momentum_cone(I(j)), max(Rp(j, q, ξ) + w(q), &0), &0)) ∧ "+
										"real_measurable(vec_plane, "+
										"    borel_sets(euclidean_topology(2)), "+
										"    λξ:(num → real). "+
										"        COND(ξ ∈ momentum_cone(I(j)), max(L(q, ξ), max(Rp(j, q, ξ) + w(q), &0)), &0))",
									Derive(func(arg *Argument) {
										constant := arg.Have(
											"The zero function is measurable",
											"real_measurable(vec_plane, borel_sets(euclidean_topology(2)), λξ:(num → real). w(q)) ∧ "+
												"real_measurable(vec_plane, borel_sets(euclidean_topology(2)), λξ:(num → real). &0)",
											By(
												sigma,
												At(
													measurable_function.RealMeasurableConst,
													arg.Term("vec_plane"),
													arg.Term("borel_sets(euclidean_topology(2))"),
													arg.Term("w(q)")),
												At(
													measurable_function.RealMeasurableConst,
													arg.Term("vec_plane"),
													arg.Term("borel_sets(euclidean_topology(2))"),
													arg.Term("&0"))))
										translated := arg.Have(
											"Add the constant shift to the restricted ramp",
											"real_measurable(vec_plane, "+
												"    borel_sets(euclidean_topology(2)), "+
												"    λξ:(num → real). COND(ξ ∈ momentum_cone(I(j)), Rp(j, q, ξ), &0) + w(q))",
											By(
												sigma,
												prior,
												ramp,
												constant,
												At(
													measurable_function.RealMeasurableAdd,
													arg.Term("vec_plane"),
													arg.Term("borel_sets(euclidean_topology(2))"),
													arg.Term("λξ:(num → real). COND(ξ ∈ momentum_cone(I(j)), Rp(j, q, ξ), &0)"),
													arg.Term("λξ:(num → real). w(q)"))))
										positive := arg.Have(
											"The positive part is measurable",
											"real_measurable(vec_plane, "+
												"    borel_sets(euclidean_topology(2)), "+
												"    λξ:(num → real). max(COND(ξ ∈ momentum_cone(I(j)), Rp(j, q, ξ), &0) + w(q), &0))",
											By(
												sigma,
												prior,
												ramp,
												constant,
												translated,
												At(
													measurable_function.RealMeasurableMax,
													arg.Term("vec_plane"),
													arg.Term("borel_sets(euclidean_topology(2))"),
													arg.Term("λξ:(num → real). COND(ξ ∈ momentum_cone(I(j)), Rp(j, q, ξ), &0) + w(q)"),
													arg.Term("λξ:(num → real). &0"))))
										maximum := arg.Have(
											"Take its measurable maximum with the prefix",
											"real_measurable(vec_plane, "+
												"    borel_sets(euclidean_topology(2)), "+
												"    λξ:(num → real). "+
												"        max(COND(ξ ∈ momentum_cone(I(j)), L(q, ξ), &0), "+
												"            max(COND(ξ ∈ momentum_cone(I(j)), Rp(j, q, ξ), &0) + w(q), &0)))",
											By(
												sigma,
												prior,
												ramp,
												constant,
												translated,
												positive,
												At(
													measurable_function.RealMeasurableMax,
													arg.Term("vec_plane"),
													arg.Term("borel_sets(euclidean_topology(2))"),
													arg.Term("λξ:(num → real). COND(ξ ∈ momentum_cone(I(j)), L(q, ξ), &0)"),
													arg.Term("λξ:(num → real). max(COND(ξ ∈ momentum_cone(I(j)), Rp(j, q, ξ), &0) + w(q), &0)"))))
										translation := arg.Have(
											"Restriction and translation agree after accounting for the shift off the cone",
											"(λξ:(num → real). COND(ξ ∈ momentum_cone(I(j)), Rp(j, q, ξ) + w(q), w(q))) = "+
												"λξ:(num → real). COND(ξ ∈ momentum_cone(I(j)), Rp(j, q, ξ), &0) + w(q)",
											Derive(func(arg *Argument) {
												arg.Do(Funext())
												arg.Do(ByArith(next))
											}))
										truncate := arg.Have(
											"Taking the positive part removes the shift off the cone",
											"(λξ:(num → real). COND(ξ ∈ momentum_cone(I(j)), max(Rp(j, q, ξ) + w(q), &0), &0)) = "+
												"λξ:(num → real). max(COND(ξ ∈ momentum_cone(I(j)), Rp(j, q, ξ), &0) + w(q), &0)",
											Derive(func(arg *Argument) {
												arg.Do(Funext())
												arg.Do(ByArith(next))
											}))
										join := arg.Have(
											"The maximum restricts to the required function",
											"(λξ:(num → real). "+
												"    COND(ξ ∈ momentum_cone(I(j)), max(L(q, ξ), max(Rp(j, q, ξ) + w(q), &0)), &0)) = "+
												"λξ:(num → real). "+
												"    max(COND(ξ ∈ momentum_cone(I(j)), L(q, ξ), &0), "+
												"        max(COND(ξ ∈ momentum_cone(I(j)), Rp(j, q, ξ), &0) + w(q), &0))",
											Derive(func(arg *Argument) {
												arg.Do(Funext())
												arg.Do(ByArith(next))
											}))
										arg.Do(By(prior, ramp, constant, translated, positive, maximum, translation, join, truncate))
									}))
								bounds := arg.Have(
									"Transfer the bounds and values near zero through the same operations",
									"(∃M:real. ∀ξ:(num → real). "+
										"    ξ ∈ momentum_cone(I(j)) ∧ &0 < ξ(1) ⇒ w(q) ≤ Rp(j, q, ξ) + w(q) ∧ Rp(j, q, ξ) + w(q) ≤ M) ∧ "+
										"(∃δ:real. "+
										"    &0 < δ ∧ "+
										"    (∀ξ:(num → real). "+
										"        ξ ∈ momentum_cone(I(j)) ∧ &0 < ξ(1) ∧ ξ(1) < δ ⇒ Rp(j, q, ξ) + w(q) = w(q))) ∧ "+
										"((∃M:real. ∀ξ:(num → real). "+
										"        ξ ∈ momentum_cone(I(j)) ∧ &0 < ξ(1) ⇒ "+
										"        &0 ≤ max(Rp(j, q, ξ) + w(q), &0) ∧ max(Rp(j, q, ξ) + w(q), &0) ≤ M) ∧ "+
										"    (∃δ:real. "+
										"        &0 < δ ∧ "+
										"        (∀ξ:(num → real). "+
										"            ξ ∈ momentum_cone(I(j)) ∧ &0 < ξ(1) ∧ ξ(1) < δ ⇒ "+
										"            max(Rp(j, q, ξ) + w(q), &0) = &0))) ∧ "+
										"((∃M:real. ∀ξ:(num → real). "+
										"        ξ ∈ momentum_cone(I(j)) ∧ &0 < ξ(1) ⇒ "+
										"        &0 ≤ max(L(q, ξ), max(Rp(j, q, ξ) + w(q), &0)) ∧ "+
										"        max(L(q, ξ), max(Rp(j, q, ξ) + w(q), &0)) ≤ M) ∧ "+
										"    (∃δ:real. "+
										"        &0 < δ ∧ "+
										"        (∀ξ:(num → real). "+
										"            ξ ∈ momentum_cone(I(j)) ∧ &0 < ξ(1) ∧ ξ(1) < δ ⇒ "+
										"            max(L(q, ξ), max(Rp(j, q, ξ) + w(q), &0)) = &0)))",
									Derive(func(arg *Argument) {
										rampData := arg.Conjuncts(
											ramp,
											"The restricted profile is measurable",
											"There is a uniform bound",
											"The profile vanishes near zero")
										_, upperRamp := arg.Unpack(rampData[1])
										_, cutoffRamp := arg.Unpack(rampData[2])
										prefixData := arg.Conjuncts(
											prior,
											"The restricted profile is measurable",
											"There is a uniform bound",
											"The profile vanishes near zero")
										_, upperPrefix := arg.Unpack(prefixData[1])
										_, cutoffPrefix := arg.Unpack(prefixData[2])
										arg.Do(SplitConjAll(Case(
											"Translate the upper bound",
											Derive(func(arg *Argument) {
												arg.Take(arg.Term("max(M₀, M₁)"))
												arg.Do(ByArith(upperPrefix, upperRamp, next))
											})), Case(
											"Translate the value near zero",
											Derive(func(arg *Argument) {
												arg.Take(arg.Term("min(δ₀, δ₁)"))
												arg.Do(ByArith(cutoffRamp, cutoffPrefix, next))
											})), Case(
											"Truncation preserves the upper bound",
											Derive(func(arg *Argument) {
												arg.Take(arg.Term("max(M₀, M₁)"))
												arg.Do(ByArith(upperPrefix, upperRamp, next))
											})), Case(
											"The positive part vanishes near zero",
											Derive(func(arg *Argument) {
												arg.Take(arg.Term("min(δ₀, δ₁)"))
												arg.Do(ByArith(cutoffRamp, cutoffPrefix, next))
											})), Case(
											"Bound the joined profile by both upper bounds together",
											Derive(func(arg *Argument) {
												arg.Take(arg.Term("max(M₀, M₁)"))
												arg.Do(ByArith(upperPrefix, upperRamp, next))
											})), Case(
											"Use the smaller cutoff",
											Derive(func(arg *Argument) {
												arg.Take(arg.Term("min(δ₀, δ₁)"))
												arg.Do(ByArith(cutoffRamp, cutoffPrefix, next))
											}))))
									}))
								arg.Do(By(
									bounds,
									prior,
									measurable,
									ramp,
									At(
										tensor_window.MomentumProfileDef,
										arg.Term("I(j)"),
										arg.Term("w(q)"),
										arg.Term("λξ:(num → real). Rp(j, q, ξ) + w(q)")),
									At(
										tensor_window.MomentumProfileDef,
										arg.Term("I(j)"),
										arg.Term("&0"),
										arg.Term("λξ:(num → real). max(Rp(j, q, ξ) + w(q), &0)")),
									At(
										tensor_window.MomentumProfileDef,
										arg.Term("I(j)"),
										arg.Term("&0"),
										arg.Term("λξ:(num → real). max(L(q, ξ), max(Rp(j, q, ξ) + w(q), &0))"))))
							}))
						recurrence := arg.Have(
							"Adjoining a sample takes a pointwise maximum",
							"L(suc(q)) = λξ:(num → real). max(L(q, ξ), max(Rp(j, q, ξ) + w(q), &0))",
							Derive(func(arg *Argument) {
								arg.Do(Funext())
								arg.Fix("ξ")
								attained := arg.Have(
									"Any nonempty prefix dominates all its terms and is attained after truncation",
									Statement{
										Binders:    "∀u:num.",
										Hypotheses: []string{"0 < u"},
										Conclusion: "(∀r:num. r < u ⇒ Y(r, ξ) ≤ L(u, ξ)) ∧ (∃r:num. r < u ∧ L(u, ξ) = max(&0, Y(r, ξ)))",
									},
									Derive(func(arg *Argument) {
										arg.Fix("u")
										nonempty := arg.Assume()
										finite := arg.Have(
											"The prefix index set is finite and nonempty",
											"finite({r:num | r < u}) ∧ {r:num | r < u} ≠ ∅",
											BySets(nonempty, At(num_segment.FiniteBelowStrict, arg.Term("u"))))
										supremum := arg.Have(
											"The finite supremum is attained",
											"(∀r:num. r < u ⇒ Y(r, ξ) ≤ sup(image(λr:num. Y(r, ξ), {r:num | r < u}))) ∧ "+
												"(∃r:num. r < u ∧ sup(image(λr:num. Y(r, ξ), {r:num | r < u})) = Y(r, ξ))",
											BySets(
												finite,
												At(real_sup_inf.FiniteImageExtrema, arg.Term("{r:num | r < u}"), arg.Term("λr:num. Y(r, ξ)"))))
										formula := arg.Have(
											"Use the positive part of this supremum",
											"L(u, ξ) = max(&0, sup(image(λr:num. Y(r, ξ), {r:num | r < u})))",
											ByArith(prefix, nonempty))
										supData := arg.Conjuncts(
											supremum,
											"Every earlier value is below the bound",
											"An earlier value attains the bound")
										_, maximal := arg.Unpack(supData[1])
										arg.Do(SplitConj(Case(
											"Bound each term by the positive part",
											Derive(func(arg *Argument) {
												arg.Do(ByArith(supData[0], formula))
											})), Case(
											"Choose the maximizing term",
											Derive(func(arg *Argument) {
												arg.Take(arg.Term("r"))
												arg.Do(ByArith(maximal, formula))
											}))))
									}))
								longer := arg.Have(
									"Use attainment for the extended prefix",
									"(∀r:num. r < suc(q) ⇒ Y(r, ξ) ≤ L(suc(q), ξ)) ∧ "+
										"(∃r:num. r < suc(q) ∧ L(suc(q), ξ) = max(&0, Y(r, ξ)))",
									ByArith(At(attained, arg.Term("suc(q)"))))
								last := arg.Have(
									"The last shifted ramp is a term of this maximum",
									"Y(q, ξ) ≤ L(suc(q), ξ) ∧ Y(q, ξ) = Rp(j, q, ξ) + w(q)",
									ByArith(adjusted, longer))
								_, maximizing := arg.Obtain(
									"Choose a maximizing index of the extended prefix",
									"∃ι:num. ι < suc(q) ∧ L(suc(q), ξ) = max(&0, Y(ι, ξ))",
									By(longer))
								arg.Cases(arg.Term("q = 0"))
								arg.When(
									"The first term alone attains the maximum",
									func(arg *Argument, holds Fact) {
										singleton := arg.Have(
											"Identify the unique term",
											"ι = q ∧ L(q, ξ) = Y(q, ξ) ∧ Y(q, ξ) = Rp(j, q, ξ) + w(q)",
											ByArith(holds, prefix, adjusted, shift, maximizing))
										arg.Do(ByArith(singleton, maximizing))
									})
								arg.Otherwise(
									"Compare both attaining indices",
									func(arg *Argument, fails Fact) {
										shorter := arg.Have(
											"Use attainment for the preceding prefix",
											"(∀r:num. r < q ⇒ Y(r, ξ) ≤ L(q, ξ)) ∧ (∃r:num. r < q ∧ L(q, ξ) = max(&0, Y(r, ξ)))",
											ByArith(At(attained, arg.Term("q")), fails))
										priorData := arg.Conjuncts(
											shorter,
											"All values are bounded",
											"Choose an attaining index")
										_, earlier := arg.Unpack(priorData[1])
										bound := arg.Have(
											"Earlier terms lie below the preceding maximum",
											"ι < q ⇒ Y(ι, ξ) ≤ L(q, ξ)",
											By(priorData[0]))
										preserved := arg.Have(
											"The previous maximizing term is still present",
											"Y(r, ξ) ≤ L(suc(q), ξ)",
											ByArith(earlier, longer))
										arg.Cases(arg.Term("ι < q"))
										arg.When(
											"The new maximizer is an earlier term",
											func(arg *Argument, earlierIndex Fact) {
												arg.Do(ByArith(maximizing, earlier, preserved, last, earlierIndex, bound))
											})
										arg.Otherwise(
											"The new sample attains the maximum",
											func(arg *Argument, lastIndex Fact) {
												arg.Do(ByArith(maximizing, earlier, preserved, last, lastIndex, bound))
											})
									})
							}))
						joined := arg.Have(
							"The translated join supplies the extended maximum",
							"window_supplied(S, "+
								"    Z, "+
								"    profile_probe(S, I(j), &0, λξ:(num → real). max(L(q, ξ), max(Rp(j, q, ξ) + w(q), &0))), "+
								"    x(j))",
							By(
								next,
								current,
								profiles,
								local,
								context,
								value,
								sector,
								At(
									momentum_profile.ProfileTranslatedJoin,
									H,
									p,
									arg.Term("κ / &b"),
									S,
									arg.Term("I(j)"),
									arg.Term("Z"),
									arg.Term("x(j)"),
									arg.Term("Rp(j, q)"),
									arg.Term("L(q)"),
									arg.Term("w(q)"))))
						arg.Do(By(recurrence, profiles, joined))
					})
			}))
		result := arg.Have(
			"The full prefix is the adjusted profile",
			"(λz:D. Ga(z, j)) = profile_probe(S, I(j), &0, L(n))",
			Derive(func(arg *Argument) {
				envelope := arg.Have(
					"Identify its supremum formula",
					"L(n) = "+
						"λξ:(num → real). "+
						"    max(&0, "+
						"        sup(image(λr:num. min(G(&1 / a, j, ξ), G(&0, j, ξ) + &r * τ) - (&1 - a) * (&r * τ), "+
						"                {r:num | r < n})))",
					Derive(func(arg *Argument) {
						arg.Do(Funext())
						arg.Fix("ξ")
						summands := arg.Have(
							"Each summand is the prescribed truncated and shifted ramp",
							"(λr:num. Y(r, ξ)) = λr:num. min(G(&1 / a, j, ξ), G(&0, j, ξ) + &r * τ) - (&1 - a) * (&r * τ)",
							Derive(func(arg *Argument) {
								arg.Do(Funext())
								arg.Do(ByArith(adjusted, ramps, shift))
							}))
						arg.Do(ByArith(prefix, count, summands))
					}))
				adjustedLaw := arg.Have(
					"The adjusted envelope of this slot is the positive part of the maximal translated sample",
					"conv_adjusted_envelope(a, G, τ, n, j) = "+
						"λξ:(num → real). "+
						"    max(&0, "+
						"        sup(image(λr:num. min(G(&1 / a, j, ξ), G(&0, j, ξ) + &r * τ) - (&1 - a) * (&r * τ), "+
						"                {r:num | r < n})))",
					Simp(Fwd(ConvAdjustedEnvelopeDef), Fwd(ConvSampleRampDef)),
					Refl())
				arg.Do(ByArith(envelope, adjustedLaw, averages, averaged))
			}))
		arg.Show(
			"Take the maximum over the full sample prefix to supply the adjusted profile",
			ByArith(
				growing,
				result,
				attached,
				carried,
				At(
					tensor_window.WindowSuppliedDef,
					S,
					arg.Term("Z"),
					arg.Term("profile_probe(S, I(j), &0, L(n))"),
					arg.Term("x(j)"))))
	}),
})}

// SampleProfiles — the sampled ramps of a slot are momentum
// profiles on its sector: truncating the far endpoint at fixed increments
// above the initial profile keeps measurability, the bound of the far
// endpoint and its cutoff at the origin.
var SampleProfiles = sampleProfilesThm{family.Add(registry.ProofEntry{
	Name: "SampleProfiles",
	Key:  "prop_cca8bf944b4d9935",
	Reading: "Every slot of the ray carries a nondegenerate sector and nonnegative momentum profiles " +
		"at every nonnegative ray parameter, and Rp samples the ray at the chord parameter a with the " +
		"step τ; the conclusion holds for every sample count n, which the statement does not constrain.",
	Build: family.Theorem(Statement{
		Binders: "∀k:num. " +
			"∀I:(num → prod(real, real)). " +
			"∀n:num. " +
			"∀Rp:(num → num → (num → real) → real). " +
			"∀a:real. " +
			"∀G:(real → num → (num → real) → real). " +
			"∀τ:real. " +
			"∀j:num.",
		Hypotheses: []string{
			"∀j₄:num. " +
				"    j₄ < 2 * k + (2 * k - 1) ⇒ " +
				"    fst(I(j₄)) < snd(I(j₄)) ∧ " +
				"    (∀α:real. " +
				"        &0 ≤ α ⇒ momentum_profile(I(j₄), &0, G(α, j₄)) ∧ (∀ξ:(num → real). &0 ≤ G(α, j₄, ξ)))",
			"Rp = conv_sample_ramp(a, G, τ)",
			"&0 < a",
			"&0 < τ",
			"j < 2 * k + (2 * k - 1)",
		},
		Conclusion: "fst(I(j)) < snd(I(j)) ∧ (∀r:num. r < n ⇒ momentum_profile(I(j), &0, Rp(j, r)))",
	}, func(
		arg *Argument,
		k *Expr[Nat],
		I *Arrow[Nat, Prod[Real, Real]],
		n *Expr[Nat],
		Rp *Arrow[Nat, Fun[Nat, Fun[Fun[Nat, Real], Real]]],
		a *Expr[Real],
		G *Arrow[Real, Fun[Nat, Fun[Fun[Nat, Real], Real]]],
		τ *Expr[Real],
		j *Expr[Nat],
		profilesOn, rampsDef, chord, step, slot Fact,
	) {
		ramps := arg.Unfolded(rampsDef, ConvSampleRampDef)
		arg.Do(SplitConj(Case(
			"Retain the sector width",
			Derive(func(arg *Argument) {
				arg.Do(By(profilesOn, slot))
			})), Case(
			"Check each sampled ramp",
			Derive(func(arg *Argument) {
				arg.Fix("r")
				arg.Assume()
				positive := arg.Have(
					"The far endpoint and displacement are nonnegative",
					"&0 ≤ &1 / a ∧ &0 ≤ &r * τ",
					ByArith(chord, step))
				endpoints := arg.Have(
					"Read the two endpoint profiles on this sector",
					"momentum_profile(I(j), &0, G(&1 / a, j)) ∧ "+
						"momentum_profile(I(j), &0, G(&0, j)) ∧ "+
						"(∀ξ:(num → real). &0 ≤ G(&0, j, ξ))",
					ByArith(profilesOn, slot, positive))
				borel := arg.Have(
					"The plane has its Borel sigma algebra",
					"sigma_algebra_on(vec_plane, borel_sets(euclidean_topology(2)))",
					By(At(product_coordinates.BorelSetsSigmaAlgebra, arg.Term("2")), euclidean.VecPlaneDef))
				measured := arg.Have(
					"Both endpoint restrictions are measurable",
					"real_measurable(vec_plane, "+
						"    borel_sets(euclidean_topology(2)), "+
						"    λξ:(num → real). COND(ξ ∈ momentum_cone(I(j)), G(&1 / a, j, ξ), &0)) ∧ "+
						"(∃M:real. ∀ξ:(num → real). "+
						"    ξ ∈ momentum_cone(I(j)) ∧ &0 < ξ(1) ⇒ &0 ≤ G(&1 / a, j, ξ) ∧ G(&1 / a, j, ξ) ≤ M) ∧ "+
						"(∃δ:real. "+
						"    &0 < δ ∧ "+
						"    (∀ξ:(num → real). ξ ∈ momentum_cone(I(j)) ∧ &0 < ξ(1) ∧ ξ(1) < δ ⇒ G(&1 / a, j, ξ) = &0)) ∧ "+
						"real_measurable(vec_plane, "+
						"    borel_sets(euclidean_topology(2)), "+
						"    λξ:(num → real). COND(ξ ∈ momentum_cone(I(j)), G(&0, j, ξ), &0))",
					By(
						endpoints,
						At(tensor_window.MomentumProfileDef, arg.Term("I(j)"), arg.Term("&0"), arg.Term("G(&1 / a, j)")),
						At(tensor_window.MomentumProfileDef, arg.Term("I(j)"), arg.Term("&0"), arg.Term("G(&0, j)"))))
				constant := arg.Have(
					"The displacement is a measurable constant",
					"real_measurable(vec_plane, borel_sets(euclidean_topology(2)), λξ:(num → real). &r * τ)",
					By(
						borel,
						At(
							measurable_function.RealMeasurableConst,
							arg.Term("vec_plane"),
							arg.Term("borel_sets(euclidean_topology(2))"),
							arg.Term("&r * τ"))))
				translated := arg.Have(
					"Add the displacement to the initial profile",
					"real_measurable(vec_plane, "+
						"    borel_sets(euclidean_topology(2)), "+
						"    λξ:(num → real). COND(ξ ∈ momentum_cone(I(j)), G(&0, j, ξ), &0) + &r * τ)",
					By(
						borel,
						measured,
						constant,
						At(
							measurable_function.RealMeasurableAdd,
							arg.Term("vec_plane"),
							arg.Term("borel_sets(euclidean_topology(2))"),
							arg.Term("λξ:(num → real). COND(ξ ∈ momentum_cone(I(j)), G(&0, j, ξ), &0)"),
							arg.Term("λξ:(num → real). &r * τ"))))
				capped := arg.Have(
					"Truncate at the far endpoint profile",
					"real_measurable(vec_plane, "+
						"    borel_sets(euclidean_topology(2)), "+
						"    λξ:(num → real). "+
						"        min(COND(ξ ∈ momentum_cone(I(j)), G(&1 / a, j, ξ), &0), "+
						"            COND(ξ ∈ momentum_cone(I(j)), G(&0, j, ξ), &0) + &r * τ))",
					By(
						borel,
						measured,
						constant,
						translated,
						At(
							measurable_function.RealMeasurableMin,
							arg.Term("vec_plane"),
							arg.Term("borel_sets(euclidean_topology(2))"),
							arg.Term("λξ:(num → real). COND(ξ ∈ momentum_cone(I(j)), G(&1 / a, j, ξ), &0)"),
							arg.Term("λξ:(num → real). COND(ξ ∈ momentum_cone(I(j)), G(&0, j, ξ), &0) + &r * τ"))))
				identify := arg.Have(
					"The capped restriction agrees with the restricted ramp",
					"(λξ:(num → real). COND(ξ ∈ momentum_cone(I(j)), Rp(j, r, ξ), &0)) = "+
						"λξ:(num → real). "+
						"    min(COND(ξ ∈ momentum_cone(I(j)), G(&1 / a, j, ξ), &0), "+
						"        COND(ξ ∈ momentum_cone(I(j)), G(&0, j, ξ), &0) + &r * τ)",
					Derive(func(arg *Argument) {
						arg.Do(Funext())
						arg.Do(ByArith(ramps, positive))
					}))
				measurable := arg.Have(
					"The restricted ramp is measurable",
					"real_measurable(vec_plane, "+
						"    borel_sets(euclidean_topology(2)), "+
						"    λξ:(num → real). COND(ξ ∈ momentum_cone(I(j)), Rp(j, r, ξ), &0))",
					By(identify, capped))
				bounds := arg.Have(
					"The upper endpoint controls both bounds",
					"(∃M:real. ∀ξ:(num → real). "+
						"    ξ ∈ momentum_cone(I(j)) ∧ &0 < ξ(1) ⇒ &0 ≤ Rp(j, r, ξ) ∧ Rp(j, r, ξ) ≤ M) ∧ "+
						"(∃δ:real. "+
						"    &0 < δ ∧ "+
						"    (∀ξ:(num → real). ξ ∈ momentum_cone(I(j)) ∧ &0 < ξ(1) ∧ ξ(1) < δ ⇒ Rp(j, r, ξ) = &0))",
					Derive(func(arg *Argument) {
						conditions := arg.Conjuncts(
							measured,
							"The restricted profile is measurable",
							"There is a uniform bound",
							"The profile vanishes near zero",
							"The second profile is measurable")
						_, upper := arg.Unpack(conditions[1])
						_, nearZero := arg.Unpack(conditions[2])
						arg.Do(SplitConj(Case(
							"Use the upper endpoint bound",
							Derive(func(arg *Argument) {
								arg.Take(arg.Term("M₀"))
								arg.Do(ByArith(upper, ramps, positive, endpoints))
							})), Case(
							"Use its cutoff at the origin",
							Derive(func(arg *Argument) {
								arg.Take(arg.Term("δ₀"))
								arg.Do(ByArith(ramps, positive, nearZero, endpoints))
							}))))
					}))
				arg.Do(By(
					bounds,
					measurable,
					At(tensor_window.MomentumProfileDef, arg.Term("I(j)"), arg.Term("&0"), arg.Term("Rp(j, r)"))))
			}))))
	}),
})}

// RayProfiles — every slot of the ray of profiles has a sector of
// positive width and, at every nonnegative ray parameter, a nonnegative
// momentum profile on it: the input slots carry the scaled density profile
// with its strip (InputProfiles), the output slots the rectangle
// plus the scaled residual (ResidualProfile beside the rectangle's
// own profile), and every component is nonnegative.
var RayProfiles = rayProfilesThm{family.Add(registry.ProofEntry{
	Name: "RayProfiles",
	Key:  "prop_47b2b69763374f5b",
	Reading: "The profile data of the window at the scale index b with the scores σ of the " +
		"grid: Dp the density profile of the input lines, Q the output envelope of the active " +
		"lines, V the rectangle over J, P its residual, B the strips of width η and I the " +
		"sectors of the 2k + (2k − 1) slots; G is the ramp of these along the ray parameter. " +
		"The grid is read whole, the two sectors give the input slots their width, and J lies " +
		"within the hull; the sums of momenta that make J a hull sector are not needed.",
	Build: family.Theorem(Statement{
		Binders: "∀k:num. " +
			"∀I:(num → prod(real, real)). " +
			"∀G:(real → num → (num → real) → real). " +
			"∀I₁ I₂:prod(real, real). " +
			"∀V:((num → real) → real). " +
			"∀s:num. " +
			"∀g:real. " +
			"∀Dp:((num → real) → real). " +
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
			"∀j:num.",
		Hypotheses: []string{
			"Dp = conv_density_profile(b, conv_envelope(g, s, σ))",
			"P = conv_residual(Q, V)",
			"Q = conv_output_envelope(b, g, s, m, ρ, h, σ)",
			"V = conv_rectangle(b, h, J, l, u)",
			"B = conv_strip(k, I₁, I₂, b, h, l, u, η)",
			"I = conv_slot_sector(k, I₁, I₂)",
			"σ = conv_scores(g, ρ, m)",
			"G = conv_ramp(k, Dp, B, V, P)",
			"0 < b",
			"conv_grid(h, g, ρ, m, s)",
			"two_sectors(I₁, I₂)",
			"sector_within(J, conv_hull(I₁, I₂))",
			"&0 < h",
			"&0 < l",
			"j < 2 * k + (2 * k - 1)",
		},
		Conclusion: "fst(I(j)) < snd(I(j)) ∧ " +
			"(∀α:real. &0 ≤ α ⇒ momentum_profile(I(j), &0, G(α, j)) ∧ (∀ξ:(num → real). &0 ≤ G(α, j, ξ)))",
	}, func(
		arg *Argument,
		k *Expr[Nat],
		I *Arrow[Nat, Prod[Real, Real]],
		G *Arrow[Real, Fun[Nat, Fun[Fun[Nat, Real], Real]]],
		I1, I2 *Expr[Prod[Real, Real]],
		V *Arrow[Fun[Nat, Real], Real],
		s *Expr[Nat],
		g *Expr[Real],
		Dp *Arrow[Fun[Nat, Real], Real],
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
		j *Expr[Nat],
		density, residual, outputDef, rect, stripDef, slotSectors, scores, ramp, scale, grid, sectorsOf, hullWithin, height, start, index Fact,
	) {
		gridParts := arg.Conjuncts(
			arg.Unfolded(grid, ConvGridDef),
			"The slope jump exceeds twice the height",
			"The spacing is positive",
			"The first index is positive",
			"There is an active line")
		sectorParts := arg.Conjuncts(
			arg.Unfolded(sectorsOf, TwoSectorsDef),
			"The first sector has positive width",
			"The second sector lies above the first",
			"The two sectors have the same width")
		envelope := arg.Unfolded(arg.Unfolded(density, ConvDensityProfileDef), ConvEnvelopeDef)
		excessDepth := arg.Unfolded(residual, ConvResidualDef)
		rectangle := arg.Unfolded(rect, ConvRectangleDef)
		strip := arg.Unfolded(stripDef, ConvStripDef)
		slots := arg.Unfolded(slotSectors, ConvSlotSectorDef)
		sectors := arg.Unfolded(slots, ConvSectorDef)
		intercept := arg.Unfolded(scores, ConvScoresDef)
		familyAt := arg.Unfolded(ramp, ConvRampDef)
		input := arg.Have(
			"The input entries are admissible along the whole ray",
			"∀α:real. ∀i:num. &0 ≤ α ∧ i < 2 * k ⇒ momentum_profile(I(i), &0, G(α, i))",
			Derive(func(arg *Argument) {
				arg.Fix("α")
				arg.Fix("i")
				given := arg.Assume()
				profile := arg.Have(
					"The scaled density profile with the strip is a profile on the input sector",
					"momentum_profile(conv_sector(k, I₁, I₂, i), &0, λξ:(num → real). α * (Dp(ξ) + B(i, ξ)))",
					By(
						density,
						stripDef,
						scores,
						scale,
						grid,
						height,
						start,
						given,
						At(
							InputProfiles,
							k,
							I1,
							I2,
							Dp,
							s,
							g,
							b,
							σ,
							h,
							m,
							ρ,
							l,
							u,
							B,
							η,
							arg.Term("α"),
							arg.Term("i"))))
				branch := arg.Have(
					"An input slot reads the input sector and the scaled sum",
					"I(i) = conv_sector(k, I₁, I₂, i) ∧ G(α, i) = λξ:(num → real). α * (Dp(ξ) + B(i, ξ))",
					ByArith(slots, familyAt, given))
				arg.Do(By(profile, branch))
			}))
		residualProfileOn := arg.Have(
			"Take the residual profile at unit scale",
			"momentum_profile(conv_hull(I₁, I₂), &0, P)",
			Derive(func(arg *Argument) {
				identity := arg.Have(
					"Scaling by one does not alter the residual",
					"P = λξ:(num → real). &1 * P(ξ)",
					Derive(func(arg *Argument) {
						arg.Do(Funext())
						arg.Do(ByArith())
					}))
				arg.Do(By(
					Normalized,
					residual,
					outputDef,
					rect,
					scores,
					scale,
					grid,
					height,
					identity,
					At(ResidualProfile, I1, I2, J, P, Q, V, arg.Term("&1"), b, g, s, m, ρ, h, σ, l, u)))
			}))
		factors := arg.Have(
			"All radial scale factors are positive",
			"&0 < &b ∧ &0 < g ∧ &0 < h ∧ &0 < ρ",
			ByArith(scale, gridParts[0], height, gridParts[1]))
		radialSign := arg.Have(
			"The normalized input depth is nonnegative",
			"∀ξ:(num → real). &0 ≤ Dp(ξ)",
			Derive(func(arg *Argument) {
				arg.Fix("ξ")
				guard := arg.Have(
					"The guard ensures a nonempty range",
					"0 < s + 1",
					ByArith())
				finite := arg.Have(
					"The guarded set of lines is finite",
					"finite({j:num | j < s + 1}) ∧ {j:num | j < s + 1} ≠ ∅",
					BySets(guard, At(num_segment.FiniteBelowStrict, arg.Term("s + 1"))))
				_, best := arg.Obtain(
					"Take a line attaining the radial maximum",
					"∃q:num. "+
						"    q < s + 1 ∧ "+
						"    sup(image(λq:num. &(q + 1) * g * (&2 * (&b * ξ(1))) - σ(q), {q:num | q < s + 1})) = "+
						"    &(q + 1) * g * (&2 * (&b * ξ(1))) - σ(q)",
					BySets(
						finite,
						At(
							real_sup_inf.FiniteImageExtrema,
							arg.Term("{q:num | q < s + 1}"),
							arg.Term("λq:num. &(q + 1) * g * (&2 * (&b * ξ(1))) - σ(q)"))))
				value := arg.Have(
					"Evaluate the depth using this line",
					"Dp(ξ) = max(&0, &(q + 1) * g * (&2 * (&b * ξ(1))) - σ(q)) / (&2 * (&b * ξ(1)))",
					ByArith(envelope, best))
				signs := arg.Have(
					"Its slope and intercept are nonnegative",
					"&0 ≤ σ(q) ∧ &0 ≤ &(q + 1) * g",
					ByArith(intercept, factors))
				arg.Cases(arg.Term("&0 < &2 * (&b * ξ(1))"))
				arg.When(
					"Multiply by the positive scaled radius",
					func(arg *Argument, holds Fact) {
						product := arg.Have(
							"Undo the normalization",
							"Dp(ξ) * (&2 * (&b * ξ(1))) = max(&0, &(q + 1) * g * (&2 * (&b * ξ(1))) - σ(q))",
							ByArith(value, holds))
						nonnegative := arg.Have(
							"The numerator is a positive part",
							"&0 ≤ Dp(ξ) * (&2 * (&b * ξ(1)))",
							ByArith(product))
						arg.Do(ByArith(nonnegative, holds))
					})
				arg.Otherwise(
					"A nonpositive radius forces a zero numerator",
					func(arg *Argument, fails Fact) {
						zero := arg.Have(
							"No line is positive here",
							"max(&0, &(q + 1) * g * (&2 * (&b * ξ(1))) - σ(q)) = &0",
							ByArith(fails, signs))
						arg.Do(ByArith(zero, value))
					})
			}))
		signs := arg.Have(
			"All components of the profile family are nonnegative",
			"∀ξ:(num → real). &0 ≤ V(ξ) ∧ &0 ≤ P(ξ) ∧ &0 ≤ Dp(ξ) ∧ (∀j:num. &0 ≤ B(j, ξ))",
			ByArith(radialSign, rectangle, excessDepth, strip, height, tensor_window.WindowRectangleDef))
		windowProfile := arg.Have(
			"The rescaled rectangle gives a momentum profile",
			"momentum_profile(conv_hull(I₁, I₂), &0, V)",
			Derive(func(arg *Argument) {
				borel := arg.Have(
					"The plane has its Borel sigma algebra",
					"sigma_algebra_on(vec_plane, borel_sets(euclidean_topology(2)))",
					By(At(product_coordinates.BorelSetsSigmaAlgebra, arg.Term("2")), euclidean.VecPlaneDef))
				coordinate := arg.Have(
					"The radial coordinate is measurable",
					"real_measurable(vec_plane, borel_sets(euclidean_topology(2)), λξ:(num → real). ξ(0)) ∧ "+
						"real_measurable(vec_plane, borel_sets(euclidean_topology(2)), λξ:(num → real). ξ(1))",
					By(
						At(product_coordinates.CoordinateMeasurable, arg.Term("2"), arg.Term("0")),
						At(product_coordinates.CoordinateMeasurable, arg.Term("2"), arg.Term("1")),
						euclidean.VecPlaneDef))
				scaled := arg.Have(
					"Rescaling preserves measurability",
					"real_measurable(vec_plane, borel_sets(euclidean_topology(2)), λξ:(num → real). &b * ξ(1))",
					By(
						borel,
						coordinate,
						At(
							measurable_function.RealMeasurableScale,
							arg.Term("vec_plane"),
							arg.Term("borel_sets(euclidean_topology(2))"),
							arg.Term("λξ:(num → real). ξ(1)"),
							arg.Term("&b"))))
				bands := arg.Have(
					"Both strict inequalities give Borel sets",
					"{ξ:num → real | ξ ∈ vec_plane ∧ l < &b * ξ(1)} ∈ borel_sets(euclidean_topology(2)) ∧ "+
						"{ξ:num → real | ξ ∈ vec_plane ∧ &b * ξ(1) < u} ∈ borel_sets(euclidean_topology(2))",
					By(
						borel,
						scaled,
						At(
							measurable_function.RealMeasurableBelow,
							arg.Term("vec_plane"),
							arg.Term("borel_sets(euclidean_topology(2))"),
							arg.Term("λξ:(num → real). &b * ξ(1)"),
							u),
						At(
							measurable_function.RealMeasurableIffRay,
							arg.Term("vec_plane"),
							arg.Term("borel_sets(euclidean_topology(2))"),
							arg.Term("λξ:(num → real). &b * ξ(1)"))))
				closedBand := arg.Have(
					"Restrict the angular cone to a closed radial band",
					"{ξ:num → real | ξ ∈ momentum_cone(J) ∧ &0 ≤ ξ(1) ∧ ξ(1) ≤ u / &b} ∈ "+
						"borel_sets(euclidean_topology(2))",
					By(At(tensor_window.MomentumConeBandBorel, J, arg.Term("&0"), arg.Term("u / &b"))))
				region := arg.Have(
					"Intersect with the strict inequalities",
					"{ξ:num → real | ξ ∈ momentum_cone(J) ∧ &0 ≤ ξ(1) ∧ ξ(1) ≤ u / &b} ∩ "+
						"{ξ:num → real | ξ ∈ vec_plane ∧ l < &b * ξ(1)} ∩ "+
						"{ξ:num → real | ξ ∈ vec_plane ∧ &b * ξ(1) < u} ∈ "+
						"borel_sets(euclidean_topology(2))",
					By(
						borel,
						bands,
						closedBand,
						At(
							sigma_algebra.SigmaFiniteOperations,
							arg.Term("vec_plane"),
							arg.Term("borel_sets(euclidean_topology(2))"))))
				bounds := arg.Have(
					"Divide the radial bounds by the positive scale",
					"∀ξ:(num → real). l < &b * ξ(1) ∧ &b * ξ(1) < u ⇒ &0 ≤ ξ(1) ∧ l / &b ≤ ξ(1) ∧ ξ(1) ≤ u / &b",
					ByArith(factors, start))
				equality := arg.Have(
					"The closed radial bounds are redundant",
					"momentum_cone(J) ∩ "+
						"{ξ:num → real | ξ ∈ vec_plane ∧ l < &b * ξ(1)} ∩ "+
						"{ξ:num → real | ξ ∈ vec_plane ∧ &b * ξ(1) < u} = "+
						"{ξ:num → real | ξ ∈ momentum_cone(J) ∧ &0 ≤ ξ(1) ∧ ξ(1) ≤ u / &b} ∩ "+
						"{ξ:num → real | ξ ∈ vec_plane ∧ l < &b * ξ(1)} ∩ "+
						"{ξ:num → real | ξ ∈ vec_plane ∧ &b * ξ(1) < u}",
					BySets(bounds))
				measurable := arg.Have(
					"The required window region is Borel",
					"momentum_cone(J) ∩ "+
						"{ξ:num → real | ξ ∈ vec_plane ∧ l < &b * ξ(1)} ∩ "+
						"{ξ:num → real | ξ ∈ vec_plane ∧ &b * ξ(1) < u} ∈ "+
						"borel_sets(euclidean_topology(2))",
					By(region, equality))
				sign := arg.Have(
					"The height is nonnegative and the inner radius stays positive",
					"&0 ≤ h ∧ &0 < l / &b",
					ByArith(factors, start))
				inclusion := arg.Have(
					"All window directions lie in the hull",
					"momentum_cone(J) ∩ "+
						"{ξ:num → real | ξ ∈ vec_plane ∧ l < &b * ξ(1)} ∩ "+
						"{ξ:num → real | ξ ∈ vec_plane ∧ &b * ξ(1) < u} ⊆ "+
						"momentum_cone(conv_hull(I₁, I₂))",
					BySets(hullWithin, At(tensor_window.MomentumConeWithin, J, arg.Term("conv_hull(I₁, I₂)"))))
				radiiBound := arg.Have(
					"The region lies between positive finite radial bounds",
					"∃y z:real. "+
						"    &0 < y ∧ "+
						"    (∀ξ:(num → real). "+
						"        ξ ∈ "+
						"        momentum_cone(J) ∩ "+
						"        {ξ:num → real | ξ ∈ vec_plane ∧ l < &b * ξ(1)} ∩ "+
						"        {ξ:num → real | ξ ∈ vec_plane ∧ &b * ξ(1) < u} ⇒ "+
						"        y ≤ ξ(1) ∧ ξ(1) ≤ z)",
					Derive(func(arg *Argument) {
						arg.Take(arg.Term("l / &b"))
						arg.Take(arg.Term("u / &b"))
						arg.Do(BySets(bounds, sign))
					}))
				admissible := arg.Have(
					"The region is a momentum window",
					"momentum_window(conv_hull(I₁, I₂), "+
						"    &0, "+
						"    window_rectangle(&0, "+
						"        h, "+
						"        momentum_cone(J) ∩ "+
						"        {ξ:num → real | ξ ∈ vec_plane ∧ l < &b * ξ(1)} ∩ "+
						"        {ξ:num → real | ξ ∈ vec_plane ∧ &b * ξ(1) < u}))",
					By(
						sign,
						radiiBound,
						measurable,
						inclusion,
						At(
							tensor_window.MomentumWindowRectangle,
							arg.Term("conv_hull(I₁, I₂)"),
							arg.Term("&0"),
							h,
							arg.Term(
								"momentum_cone(J) ∩ "+
									"{ξ:num → real | ξ ∈ vec_plane ∧ l < &b * ξ(1)} ∩ "+
									"{ξ:num → real | ξ ∈ vec_plane ∧ &b * ξ(1) < u}"))))
				profile := arg.Have(
					"Use the profile of its constant height rectangle",
					"momentum_profile(conv_hull(I₁, I₂), "+
						"    &0, "+
						"    window_rectangle(&0, "+
						"        h, "+
						"        momentum_cone(J) ∩ "+
						"        {ξ:num → real | ξ ∈ vec_plane ∧ l < &b * ξ(1)} ∩ "+
						"        {ξ:num → real | ξ ∈ vec_plane ∧ &b * ξ(1) < u}))",
					By(
						admissible,
						At(
							tensor_window.MomentumWindowDef,
							arg.Term("conv_hull(I₁, I₂)"),
							arg.Term("&0"),
							arg.Term(
								"window_rectangle(&0, "+
									"    h, "+
									"    momentum_cone(J) ∩ "+
									"    {ξ:num → real | ξ ∈ vec_plane ∧ l < &b * ξ(1)} ∩ "+
									"    {ξ:num → real | ξ ∈ vec_plane ∧ &b * ξ(1) < u})"))))
				invariant := arg.Have(
					"Positive scaling leaves the cone unchanged",
					"∀ξ:(num → real). (λj:num. &b * ξ(j)) ∈ momentum_cone(J) ⇔ ξ ∈ momentum_cone(J)",
					Derive(func(arg *Argument) {
						arg.Fix("ξ")
						zeros := arg.Have(
							"Scaling preserves zero coordinates",
							"∀j:num. &b * ξ(j) = &0 ⇔ ξ(j) = &0",
							ByArith(factors))
						plane := arg.Have(
							"The plane is closed under this scaling and its inverse",
							"(λj:num. &b * ξ(j)) ∈ vec_plane ⇔ ξ ∈ vec_plane",
							By(
								zeros,
								At(vec_space.VecDef, arg.Term("&0"), arg.Term("2"), arg.Term("ξ")),
								At(vec_space.VecDef, arg.Term("&0"), arg.Term("2"), arg.Term("λj:num. &b * ξ(j)"))))
						slopes := arg.Have(
							"Cancel the positive scale from the two slope inequalities",
							"&0 ≤ ξ(1) ∧ fst(J) * ξ(1) ≤ ξ(0) ∧ ξ(0) ≤ snd(J) * ξ(1) ⇔ "+
								"&0 ≤ &b * ξ(1) ∧ fst(J) * (&b * ξ(1)) ≤ &b * ξ(0) ∧ &b * ξ(0) ≤ snd(J) * (&b * ξ(1))",
							ByArith(factors))
						arg.Do(BySets(plane, slopes, At(tensor_window.MomentumConeDef, J)))
					}))
				identity := arg.Have(
					"Identify the rescaled rectangle with the rectangle on this region",
					"V = "+
						"window_rectangle(&0, "+
						"    h, "+
						"    momentum_cone(J) ∩ "+
						"    {ξ:num → real | ξ ∈ vec_plane ∧ l < &b * ξ(1)} ∩ "+
						"    {ξ:num → real | ξ ∈ vec_plane ∧ &b * ξ(1) < u})",
					Derive(func(arg *Argument) {
						arg.Do(Funext())
						arg.Fix("ẋ")
						member := arg.Have(
							"The cone already lies in the plane",
							"ẋ₀ ∈ momentum_cone(J) ⇒ ẋ₀ ∈ vec_plane",
							BySets(tensor_window.MomentumConeDef))
						comparison := arg.Have(
							"Transfer the two radial inequalities to the scaled vector",
							"(λj:num. &b * ẋ₀(j)) ∈ {ξ:num → real | ξ ∈ momentum_cone(J) ∧ l < ξ(1) ∧ ξ(1) < u} ⇔ "+
								"ẋ₀ ∈ "+
								"momentum_cone(J) ∩ "+
								"{ξ:num → real | ξ ∈ vec_plane ∧ l < &b * ξ(1)} ∩ "+
								"{ξ:num → real | ξ ∈ vec_plane ∧ &b * ξ(1) < u}",
							BySets(At(invariant, arg.Term("ẋ₀")), member))
						arg.Cases(arg.Term(
							"ẋ₀ ∈ " +
								"momentum_cone(J) ∩ " +
								"{ξ:num → real | ξ ∈ vec_plane ∧ l < &b * ξ(1)} ∩ " +
								"{ξ:num → real | ξ ∈ vec_plane ∧ &b * ξ(1) < u}"))
						arg.When(
							"Inside the region the rectangle has its full height",
							func(arg *Argument, holds Fact) {
								within := arg.Have(
									"The rescaled vector lies in the original rectangle",
									"(λj:num. &b * ẋ₀(j)) ∈ {ξ:num → real | ξ ∈ momentum_cone(J) ∧ l < ξ(1) ∧ ξ(1) < u}",
									By(comparison, holds))
								value := arg.Have(
									"Read the prescribed height",
									"V(ẋ₀) = h",
									ByArith(
										rectangle,
										within,
										At(
											tensor_window.WindowRectangleDef,
											arg.Term("&0"),
											h,
											arg.Term("{ξ:num → real | ξ ∈ momentum_cone(J) ∧ l < ξ(1) ∧ ξ(1) < u}"))))
								arg.Do(Simp(Fwd(tensor_window.WindowRectangleDef)))
								arg.Do(ByArith(value, holds))
							})
						arg.Otherwise(
							"Off the region it vanishes",
							func(arg *Argument, fails Fact) {
								outside := arg.Have(
									"The rescaled vector misses the original rectangle",
									"(λj:num. &b * ẋ₀(j)) ∉ {ξ:num → real | ξ ∈ momentum_cone(J) ∧ l < ξ(1) ∧ ξ(1) < u}",
									By(comparison, fails))
								zero := arg.Have(
									"Read the zero value",
									"V(ẋ₀) = &0",
									ByArith(
										rectangle,
										outside,
										At(
											tensor_window.WindowRectangleDef,
											arg.Term("&0"),
											h,
											arg.Term("{ξ:num → real | ξ ∈ momentum_cone(J) ∧ l < ξ(1) ∧ ξ(1) < u}"))))
								arg.Do(Simp(Fwd(tensor_window.WindowRectangleDef)))
								arg.Do(ByArith(zero, fails))
							})
					}))
				arg.Do(By(profile, identity))
			}))
		output := arg.Have(
			"Adding a nonnegative multiple of the residual gives an output profile",
			"∀α:real. &0 ≤ α ⇒ momentum_profile(conv_hull(I₁, I₂), &0, λξ:(num → real). V(ξ) + α * P(ξ))",
			Derive(func(arg *Argument) {
				arg.Fix("α")
				scalar := arg.Assume()
				borel := arg.Have(
					"The plane has its Borel sigma algebra",
					"sigma_algebra_on(vec_plane, borel_sets(euclidean_topology(2)))",
					By(At(product_coordinates.BorelSetsSigmaAlgebra, arg.Term("2")), euclidean.VecPlaneDef))
				residualData := arg.Have(
					"Take the measurability bound and cutoff of the residual",
					"real_measurable(vec_plane, "+
						"    borel_sets(euclidean_topology(2)), "+
						"    λξ:(num → real). COND(ξ ∈ momentum_cone(conv_hull(I₁, I₂)), P(ξ), &0)) ∧ "+
						"(∃M:real. ∀ξ:(num → real). "+
						"    ξ ∈ momentum_cone(conv_hull(I₁, I₂)) ∧ &0 < ξ(1) ⇒ &0 ≤ P(ξ) ∧ P(ξ) ≤ M) ∧ "+
						"(∃δ:real. "+
						"    &0 < δ ∧ "+
						"    (∀ξ:(num → real). ξ ∈ momentum_cone(conv_hull(I₁, I₂)) ∧ &0 < ξ(1) ∧ ξ(1) < δ ⇒ P(ξ) = &0))",
					By(
						residualProfileOn,
						At(tensor_window.MomentumProfileDef, arg.Term("conv_hull(I₁, I₂)"), arg.Term("&0"), P)))
				windowData := arg.Have(
					"Take the corresponding properties of the rectangle",
					"real_measurable(vec_plane, "+
						"    borel_sets(euclidean_topology(2)), "+
						"    λξ:(num → real). COND(ξ ∈ momentum_cone(conv_hull(I₁, I₂)), V(ξ), &0)) ∧ "+
						"(∃M:real. ∀ξ:(num → real). "+
						"    ξ ∈ momentum_cone(conv_hull(I₁, I₂)) ∧ &0 < ξ(1) ⇒ &0 ≤ V(ξ) ∧ V(ξ) ≤ M) ∧ "+
						"(∃δ:real. "+
						"    &0 < δ ∧ "+
						"    (∀ξ:(num → real). ξ ∈ momentum_cone(conv_hull(I₁, I₂)) ∧ &0 < ξ(1) ∧ ξ(1) < δ ⇒ V(ξ) = &0))",
					By(
						windowProfile,
						At(tensor_window.MomentumProfileDef, arg.Term("conv_hull(I₁, I₂)"), arg.Term("&0"), V)))
				multiple := arg.Have(
					"Scale the restricted residual",
					"real_measurable(vec_plane, "+
						"    borel_sets(euclidean_topology(2)), "+
						"    λξ:(num → real). α * COND(ξ ∈ momentum_cone(conv_hull(I₁, I₂)), P(ξ), &0))",
					By(
						borel,
						residualData,
						windowData,
						At(
							measurable_function.RealMeasurableScale,
							arg.Term("vec_plane"),
							arg.Term("borel_sets(euclidean_topology(2))"),
							arg.Term("λξ:(num → real). COND(ξ ∈ momentum_cone(conv_hull(I₁, I₂)), P(ξ), &0)"),
							arg.Term("α"))))
				sum := arg.Have(
					"Add the restricted rectangle",
					"real_measurable(vec_plane, "+
						"    borel_sets(euclidean_topology(2)), "+
						"    λξ:(num → real). "+
						"        COND(ξ ∈ momentum_cone(conv_hull(I₁, I₂)), V(ξ), &0) + "+
						"        α * COND(ξ ∈ momentum_cone(conv_hull(I₁, I₂)), P(ξ), &0))",
					By(
						borel,
						residualData,
						windowData,
						multiple,
						At(
							measurable_function.RealMeasurableAdd,
							arg.Term("vec_plane"),
							arg.Term("borel_sets(euclidean_topology(2))"),
							arg.Term("λξ:(num → real). COND(ξ ∈ momentum_cone(conv_hull(I₁, I₂)), V(ξ), &0)"),
							arg.Term("λξ:(num → real). α * COND(ξ ∈ momentum_cone(conv_hull(I₁, I₂)), P(ξ), &0)"))))
				identify := arg.Have(
					"Restriction commutes with this linear combination",
					"(λξ:(num → real). COND(ξ ∈ momentum_cone(conv_hull(I₁, I₂)), V(ξ) + α * P(ξ), &0)) = "+
						"λξ:(num → real). "+
						"    COND(ξ ∈ momentum_cone(conv_hull(I₁, I₂)), V(ξ), &0) + "+
						"    α * COND(ξ ∈ momentum_cone(conv_hull(I₁, I₂)), P(ξ), &0)",
					Derive(func(arg *Argument) {
						arg.Do(Funext())
						arg.Do(ByArith())
					}))
				conditions := arg.Have(
					"Combine the numerical bounds for the two summands",
					"(∃M:real. ∀ξ:(num → real). "+
						"    ξ ∈ momentum_cone(conv_hull(I₁, I₂)) ∧ &0 < ξ(1) ⇒ "+
						"    &0 ≤ V(ξ) + α * P(ξ) ∧ V(ξ) + α * P(ξ) ≤ M) ∧ "+
						"(∃δ:real. "+
						"    &0 < δ ∧ "+
						"    (∀ξ:(num → real). "+
						"        ξ ∈ momentum_cone(conv_hull(I₁, I₂)) ∧ &0 < ξ(1) ∧ ξ(1) < δ ⇒ V(ξ) + α * P(ξ) = &0))",
					Derive(func(arg *Argument) {
						residualParts := arg.Conjuncts(
							residualData,
							"The restricted profile is measurable",
							"There is a uniform bound",
							"The profile vanishes near zero")
						_, residualBound := arg.Unpack(residualParts[1])
						_, residualCutoff := arg.Unpack(residualParts[2])
						windowParts := arg.Conjuncts(
							windowData,
							"The restricted profile is measurable",
							"There is a uniform bound",
							"The profile vanishes near zero")
						_, windowBound := arg.Unpack(windowParts[1])
						_, windowCutoff := arg.Unpack(windowParts[2])
						arg.Do(SplitConj(Case(
							"Add the bounds with the given weights",
							Derive(func(arg *Argument) {
								arg.Take(arg.Term("M₁ + α * M₀"))
								arg.Do(ByArith(residualBound, windowBound, scalar))
							})), Case(
							"Take the smaller cutoff",
							Derive(func(arg *Argument) {
								arg.Take(arg.Term("min(δ₀, δ₁)"))
								arg.Do(ByArith(residualCutoff, windowCutoff))
							}))))
					}))
				restricted := arg.Have(
					"The restricted output is measurable",
					"real_measurable(vec_plane, "+
						"    borel_sets(euclidean_topology(2)), "+
						"    λξ:(num → real). COND(ξ ∈ momentum_cone(conv_hull(I₁, I₂)), V(ξ) + α * P(ξ), &0))",
					By(identify, sum))
				arg.Do(By(
					conditions,
					restricted,
					At(
						tensor_window.MomentumProfileDef,
						arg.Term("conv_hull(I₁, I₂)"),
						arg.Term("&0"),
						arg.Term("λξ:(num → real). V(ξ) + α * P(ξ)"))))
			}))
		width := arg.Have(
			"Every slot has a sector of positive width",
			"fst(I(j)) < snd(I(j))",
			Derive(func(arg *Argument) {
				endpoints := arg.Have(
					"The hull uses the two extreme endpoints",
					"fst(conv_hull(I₁, I₂)) = fst(I₁) ∧ snd(conv_hull(I₁, I₂)) = snd(I₂)",
					Simp(Fwd(ConvHullDef)),
					By(pairs.Fst, pairs.Snd))
				arg.Cases(arg.Term("j < 2 * k"))
				arg.When(
					"Use the original input sectors",
					func(arg *Argument, holds Fact) {
						arg.Do(ByArith(sectors, sectorParts[0], sectorParts[2], sectorParts[1], endpoints, holds))
					})
				arg.Otherwise(
					"Use the hull for each output",
					func(arg *Argument, fails Fact) {
						arg.Do(ByArith(sectors, sectorParts[0], sectorParts[2], sectorParts[1], endpoints, fails))
					})
			}))
		arg.Do(SplitConj(Case(
			"Keep the positive width",
			Derive(func(arg *Argument) {
				arg.Do(By(width))
			})), Case(
			"Consider an arbitrary nonnegative scale",
			Derive(func(arg *Argument) {
				arg.Fix("α")
				scalar := arg.Assume()
				arg.Do(SplitConj(Case(
					"Check admissibility",
					Derive(func(arg *Argument) {
						arg.Cases(arg.Term("j < 2 * k"))
						arg.When(
							"In an input slot use the radial and boundary profile",
							func(arg *Argument, holds Fact) {
								arg.Do(By(input, scalar, holds))
							})
						arg.Otherwise(
							"In an output slot use the rectangle and residual",
							func(arg *Argument, fails Fact) {
								branch := arg.Have(
									"Identify the output sector and profile",
									"I(j) = conv_hull(I₁, I₂) ∧ G(α, j) = λξ:(num → real). V(ξ) + α * P(ξ)",
									ByArith(sectors, familyAt, fails))
								arg.Do(By(branch, output, scalar))
							})
					})), Case(
					"Read nonnegativity from the component profiles",
					Derive(func(arg *Argument) {
						arg.Do(ByArith(familyAt, scalar, signs))
					}))))
			}))))
	}),
})}

// RampReadings — one sample of the ray at an endpoint: its slot
// has a sector of positive width, the endpoint list attached to the fresh
// context is a window context in which the slot's repeated argument has its
// value, the sample and the endpoint profile are momentum profiles on the
// sector, the sample translated by the endpoint's shift and its positive
// part are profiles, and the endpoint profile is nonnegative.
var RampReadings = rampReadingsThm{family.Add(registry.ProofEntry{
	Name: "RampReadings",
	Key:  "prop_4a5a2f3f80efbac4",
	Reading: "S is an ultra window system; the sample j among the (2k + (2k − 1)) · n " +
		"samples lies in the slot div(j, n) and is the sample rem(j, n) of that slot, and " +
		"the endpoint α is either the origin of the ray, with the translation β = −rem(j, n) " +
		"· τ, or the far parameter 1 / a with no translation. The profile data are those of " +
		"RayProfiles, the ray is sampled at the chord parameter a with the step τ, and the " +
		"lists of the endpoint probes and of the samples are read on large sets of indices.",
	Build: family.Theorem(Statement{
		Binders: "∀I:(num → prod(real, real)). " +
			"∀j n:num. " +
			"∀S:window_system(D). " +
			"∀K:(D → cone_context(rational_function(complex))). " +
			"∀O:(real → D → num → cone_probe(rational_function(complex))). " +
			"∀α:real. " +
			"∀f:(D → num → (num → num) → num). " +
			"∀k:num. " +
			"∀fa:(D → num → (num → num) → num). " +
			"∀Rp:(num → num → (num → real) → real). " +
			"∀G:(real → num → (num → real) → real). " +
			"∀β:real. " +
			"∀I₁ I₂:prod(real, real). " +
			"∀τ:real. " +
			"∀Pa:(D → num → cone_probe(rational_function(complex))). " +
			"∀V:((num → real) → real). " +
			"∀s:num. " +
			"∀g:real. " +
			"∀Dp:((num → real) → real). " +
			"∀b:num. " +
			"∀P Q:((num → real) → real). " +
			"∀σ:(num → real). " +
			"∀h:real. " +
			"∀m:num. " +
			"∀ρ:real. " +
			"∀J:prod(real, real). " +
			"∀l u:real. " +
			"∀B:(num → (num → real) → real). " +
			"∀η a:real.",
		Hypotheses: []string{
			"ultra_window(S)",
			"fa = λz:D. λj₄:num. f(z, div(j₄, n))",
			"Dp = conv_density_profile(b, conv_envelope(g, s, σ))",
			"P = conv_residual(Q, V)",
			"Q = conv_output_envelope(b, g, s, m, ρ, h, σ)",
			"V = conv_rectangle(b, h, J, l, u)",
			"B = conv_strip(k, I₁, I₂, b, h, l, u, η)",
			"Rp = conv_sample_ramp(a, G, τ)",
			"I = conv_slot_sector(k, I₁, I₂)",
			"σ = conv_scores(g, ρ, m)",
			"G = conv_ramp(k, Dp, B, V, P)",
			"j < (2 * k + (2 * k - 1)) * n",
			"α = &0 ∧ β = -(&rem(j, n) * τ) ∨ (α = &1 / a ∧ β = &0)",
			"&0 < a",
			"&0 < τ",
			"0 < n",
			"0 < b",
			"conv_grid(h, g, ρ, m, s)",
			"two_sectors(I₁, I₂)",
			"sector_within(J, conv_hull(I₁, I₂))",
			"&0 < h",
			"&0 < l",
			"probe_limit_context(S.filter, window_field(S), window_valuation(S), K)",
			"{z:D | " +
				"    ∀j₄:num. " +
				"        j₄ < 2 * k + (2 * k - 1) ⇒ " +
				"        probe_on(window_field(S, z), " +
				"            window_valuation(S, z), " +
				"            window_group(S, z), " +
				"            I(j₄), " +
				"            O(&0, z, j₄)) ∧ " +
				"        probe_argument(K(z), window_group(S, z), I(j₄), f(z, j₄))} ∈ " +
				"S.filter",
			"{z:D | " +
				"    ∀j₄:num. " +
				"        j₄ < 2 * k + (2 * k - 1) ⇒ " +
				"        probe_on(window_field(S, z), " +
				"            window_valuation(S, z), " +
				"            window_group(S, z), " +
				"            I(j₄), " +
				"            O(&1 / a, z, j₄)) ∧ " +
				"        probe_argument(K(z), window_group(S, z), I(j₄), f(z, j₄))} ∈ " +
				"S.filter",
			"{z:D | " +
				"    ∀j₄:num. " +
				"        j₄ < (2 * k + (2 * k - 1)) * n ⇒ " +
				"        probe_on(window_field(S, z), " +
				"            window_valuation(S, z), " +
				"            window_group(S, z), " +
				"            I(div(j₄, n)), " +
				"            Pa(z, j₄)) ∧ " +
				"        probe_argument(K(z), window_group(S, z), I(div(j₄, n)), fa(z, j₄))} ∈ " +
				"S.filter",
		},
		Conclusion: "fst(I(div(j, n))) < snd(I(div(j, n))) ∧ " +
			"window_context(S, " +
			"    λz:D. probe_list_attach(window_field(S, z), K(z), O(α, z), f(z), 2 * k + (2 * k - 1))) ∧ " +
			"window_value(S, " +
			"    λz:D. probe_list_attach(window_field(S, z), K(z), O(α, z), f(z), 2 * k + (2 * k - 1)), " +
			"    I(div(j, n)), " +
			"    probe_limit_carry(K, λz:D. λv:num. v, λz:D. fa(z, j))) ∧ " +
			"momentum_profile(I(div(j, n)), &0, Rp(div(j, n), rem(j, n))) ∧ " +
			"momentum_profile(I(div(j, n)), &0, G(α, div(j, n))) ∧ " +
			"momentum_profile(I(div(j, n)), β, λξ:(num → real). Rp(div(j, n), rem(j, n), ξ) + β) ∧ " +
			"momentum_profile(I(div(j, n)), &0, λξ:(num → real). max(Rp(div(j, n), rem(j, n), ξ) + β, &0)) ∧ " +
			"(∀ξ:(num → real). &0 ≤ G(α, div(j, n), ξ))",
	}, func(
		arg *Argument,
		I *Arrow[Nat, Prod[Real, Real]],
		j, n *Expr[Nat],
		S *Expr[WindowSystem[D]],
		K *Arrow[D, ConeContext[blockScalar]],
		O *Arrow[Real, Fun[D, Fun[Nat, ConeProbe[blockScalar]]]],
		α *Expr[Real],
		f *Arrow[D, Fun[Nat, Fun[Fun[Nat, Nat], Nat]]],
		k *Expr[Nat],
		fa *Arrow[D, Fun[Nat, Fun[Fun[Nat, Nat], Nat]]],
		Rp *Arrow[Nat, Fun[Nat, Fun[Fun[Nat, Real], Real]]],
		G *Arrow[Real, Fun[Nat, Fun[Fun[Nat, Real], Real]]],
		β *Expr[Real],
		I1, I2 *Expr[Prod[Real, Real]],
		τ *Expr[Real],
		Pa *Arrow[D, Fun[Nat, ConeProbe[blockScalar]]],
		V *Arrow[Fun[Nat, Real], Real],
		s *Expr[Nat],
		g *Expr[Real],
		Dp *Arrow[Fun[Nat, Real], Real],
		b *Expr[Nat],
		P, Q *Arrow[Fun[Nat, Real], Real],
		σ *Arrow[Nat, Real],
		h *Expr[Real],
		m *Expr[Nat],
		ρ *Expr[Real],
		J *Expr[Prod[Real, Real]],
		l, u *Expr[Real],
		B *Arrow[Nat, Fun[Fun[Nat, Real], Real]],
		η, a *Expr[Real],
		window, repeated, density, residual, outputDef, rect, stripDef, rampsDef, slotSectors, scores, ramp, position, endpoint, chord, step, count, scale, grid, sectorsOf, hullWithin, height, start, limitContext, originLarge, farLarge, sampledLarge Fact,
	) {
		ultraParts := arg.Conjuncts(
			arg.Unfolded(window, UltraWindowDef),
			"The filter is an ultrafilter",
			"The window system is a probe limit system")
		ultra, system := ultraParts[0], ultraParts[1]
		family := arg.Have(
			"All profiles along the ray have nonnegative depth",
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
				At(
					RayProfiles,
					k,
					I,
					G,
					I1,
					I2,
					V,
					s,
					g,
					Dp,
					b,
					P,
					Q,
					σ,
					h,
					m,
					ρ,
					J,
					l,
					u,
					B,
					η)))
		sampled := arg.Have(
			"Each truncated ramp is admissible",
			Statement{
				Binders:    "∀j:num.",
				Hypotheses: []string{"j < 2 * k + (2 * k - 1)"},
				Conclusion: "fst(I(j)) < snd(I(j)) ∧ (∀r:num. r < n ⇒ momentum_profile(I(j), &0, Rp(j, r)))",
			},
			By(family, rampsDef, chord, step, At(SampleProfiles, k, I, n, Rp, a, G, τ)))
		extension := arg.Let(
			"Z",
			arg.Term("λz:D. probe_list_attach(window_field(S, z), K(z), O(α, z), f(z), 2 * k + (2 * k - 1))"))
		coordinate := arg.Let("x", arg.Term("probe_limit_carry(K, λz:D. λv:num. v, λz:D. fa(z, j))"))
		positions := arg.Have(
			"Decode the original slot and the sample within it",
			"div(j, n) < 2 * k + (2 * k - 1) ∧ rem(j, n) < n",
			ByArith(
				position,
				count,
				At(nat_div_mod.LessEqRightDivEq, n, j, arg.Term("2 * k + (2 * k - 1)")),
				At(nat_div_mod.Division, j, n)))
		signs := arg.Have(
			"Both choices have a nonnegative endpoint and a nonpositive translation",
			"&0 ≤ α ∧ β ≤ &0",
			ByArith(endpoint, chord, step))
		endpointProfile := arg.Have(
			"Read the selected endpoint profile",
			"fst(I(div(j, n))) < snd(I(div(j, n))) ∧ "+
				"momentum_profile(I(div(j, n)), &0, G(α, div(j, n))) ∧ "+
				"(∀ξ:(num → real). &0 ≤ G(α, div(j, n), ξ))",
			By(family, positions, signs))
		rampProfile := arg.Have(
			"Read the sampled ramp on the same sector",
			"momentum_profile(I(div(j, n)), &0, Rp(div(j, n), rem(j, n)))",
			By(At(sampled, arg.Term("div(j, n)")), positions))
		endpointReadings := arg.Have(
			"Select the common readings at this endpoint",
			"{z:D | "+
				"    ∀j:num. "+
				"        j < 2 * k + (2 * k - 1) ⇒ "+
				"        probe_on(window_field(S, z), "+
				"            window_valuation(S, z), "+
				"            window_group(S, z), "+
				"            I(j), "+
				"            O(α, z, j)) ∧ "+
				"        probe_argument(K(z), window_group(S, z), I(j), f(z, j))} ∈ "+
				"S.filter",
			By(endpoint, originLarge, farLarge))
		extended := arg.Have(
			"Attaching the endpoint probes defines an extension",
			"probe_limit_extension(S.filter, window_field(S), window_valuation(S), K, Z, λz:D. λv:num. v)",
			By(
				limitContext,
				system,
				extension,
				endpointReadings,
				At(
					probe_limit.ProbeLimitListSelfSupply,
					arg.Term("S.filter"),
					arg.Term("window_field(S)"),
					arg.Term("window_valuation(S)"),
					arg.Term("window_price(S)"),
					K,
					arg.Term("O(α)"),
					f,
					arg.Term("λz:D. λj:num. window_group(S, z)"),
					arg.Term("λz:D. I"),
					arg.Term("2 * k + (2 * k - 1)"))))
		contextOn := arg.Have(
			"Use the extended list as a window context",
			"window_context(S, Z)",
			By(
				ultra,
				extended,
				At(
					probe_limit.ProbeLimitExtensionTarget,
					arg.Term("S.filter"),
					arg.Term("window_field(S)"),
					arg.Term("window_valuation(S)"),
					K,
					arg.Term("Z"),
					arg.Term("λz:D. λv:num. v")),
				At(tensor_window.WindowContextDef, S, arg.Term("Z"))))
		argument := arg.Have(
			"Read the repeated argument in the fresh context",
			"probe_limit_argument(S.filter, K, window_group(S), λz:D. I(div(j, n)), λz:D. fa(z, j))",
			By(
				ultra,
				sampledLarge,
				position,
				ultrafilter.UltraSuperset.At(
					arg.TermAs[Set[Set[D]]]("S.filter"),
					arg.TermAs[Set[D]](
						"{z:D | "+
							"    ∀j:num. "+
							"        j < (2 * k + (2 * k - 1)) * n ⇒ "+
							"        probe_on(window_field(S, z), "+
							"            window_valuation(S, z), "+
							"            window_group(S, z), "+
							"            I(div(j, n)), "+
							"            Pa(z, j)) ∧ "+
							"        probe_argument(K(z), window_group(S, z), I(div(j, n)), fa(z, j))}"),
					arg.TermAs[Set[D]]("{z:D | probe_argument(K(z), window_group(S, z), I(div(j, n)), fa(z, j))}")),
				At(
					probe_limit.ProbeLimitArgumentDef,
					arg.Term("S.filter"),
					K,
					arg.Term("window_group(S)"),
					arg.Term("λz:D. I(div(j, n))"),
					arg.Term("λz:D. fa(z, j)"))))
		value := arg.Have(
			"Carry this argument to the extended context",
			"window_value(S, Z, I(div(j, n)), x)",
			By(
				Normalized,
				ultra,
				extended,
				argument,
				coordinate,
				At(
					probe_limit.ProbeLimitArgumentCarry,
					arg.Term("S.filter"),
					arg.Term("window_field(S)"),
					arg.Term("window_valuation(S)"),
					K,
					arg.Term("Z"),
					arg.Term("λz:D. λv:num. v"),
					arg.Term("window_group(S)"),
					arg.Term("λz:D. I(div(j, n))"),
					arg.Term("λz:D. fa(z, j)")),
				At(tensor_window.WindowValueDef, S, arg.Term("Z"), arg.Term("I(div(j, n))"), arg.Term("x"))))
		translated := arg.Have(
			"The translated ramp and its positive part are profiles",
			"momentum_profile(I(div(j, n)), β, λξ:(num → real). Rp(div(j, n), rem(j, n), ξ) + β) ∧ "+
				"momentum_profile(I(div(j, n)), &0, λξ:(num → real). max(Rp(div(j, n), rem(j, n), ξ) + β, &0))",
			Derive(func(arg *Argument) {
				borel := arg.Have(
					"Work over the Borel sigma algebra of the plane",
					"sigma_algebra_on(vec_plane, borel_sets(euclidean_topology(2)))",
					By(At(product_coordinates.BorelSetsSigmaAlgebra, arg.Term("2")), euclidean.VecPlaneDef))
				conditions := arg.Have(
					"Read the properties of the original ramp",
					"real_measurable(vec_plane, "+
						"    borel_sets(euclidean_topology(2)), "+
						"    λξ:(num → real). COND(ξ ∈ momentum_cone(I(div(j, n))), Rp(div(j, n), rem(j, n), ξ), &0)) ∧ "+
						"(∃M:real. ∀ξ:(num → real). "+
						"    ξ ∈ momentum_cone(I(div(j, n))) ∧ &0 < ξ(1) ⇒ "+
						"    &0 ≤ Rp(div(j, n), rem(j, n), ξ) ∧ Rp(div(j, n), rem(j, n), ξ) ≤ M) ∧ "+
						"(∃δ:real. "+
						"    &0 < δ ∧ "+
						"    (∀ξ:(num → real). "+
						"        ξ ∈ momentum_cone(I(div(j, n))) ∧ &0 < ξ(1) ∧ ξ(1) < δ ⇒ "+
						"        Rp(div(j, n), rem(j, n), ξ) = &0))",
					By(
						rampProfile,
						At(
							tensor_window.MomentumProfileDef,
							arg.Term("I(div(j, n))"),
							arg.Term("&0"),
							arg.Term("Rp(div(j, n), rem(j, n))"))))
				constants := arg.Have(
					"Both constant functions are measurable",
					"real_measurable(vec_plane, borel_sets(euclidean_topology(2)), λξ:(num → real). β) ∧ "+
						"real_measurable(vec_plane, borel_sets(euclidean_topology(2)), λξ:(num → real). &0)",
					By(
						borel,
						At(
							measurable_function.RealMeasurableConst,
							arg.Term("vec_plane"),
							arg.Term("borel_sets(euclidean_topology(2))"),
							β),
						At(
							measurable_function.RealMeasurableConst,
							arg.Term("vec_plane"),
							arg.Term("borel_sets(euclidean_topology(2))"),
							arg.Term("&0"))))
				shift := arg.Have(
					"Translate the restricted ramp by a constant",
					"real_measurable(vec_plane, "+
						"    borel_sets(euclidean_topology(2)), "+
						"    λξ:(num → real). COND(ξ ∈ momentum_cone(I(div(j, n))), Rp(div(j, n), rem(j, n), ξ), &0) + β)",
					By(
						borel,
						conditions,
						constants,
						At(
							measurable_function.RealMeasurableAdd,
							arg.Term("vec_plane"),
							arg.Term("borel_sets(euclidean_topology(2))"),
							arg.Term("λξ:(num → real). COND(ξ ∈ momentum_cone(I(div(j, n))), Rp(div(j, n), rem(j, n), ξ), &0)"),
							arg.Term("λξ:(num → real). β"))))
				positive := arg.Have(
					"Take the pointwise maximum with zero",
					"real_measurable(vec_plane, "+
						"    borel_sets(euclidean_topology(2)), "+
						"    λξ:(num → real). "+
						"        max(COND(ξ ∈ momentum_cone(I(div(j, n))), Rp(div(j, n), rem(j, n), ξ), &0) + β, &0))",
					By(
						borel,
						conditions,
						constants,
						shift,
						At(
							measurable_function.RealMeasurableMax,
							arg.Term("vec_plane"),
							arg.Term("borel_sets(euclidean_topology(2))"),
							arg.Term(
								"λξ:(num → real). COND(ξ ∈ momentum_cone(I(div(j, n))), Rp(div(j, n), rem(j, n), ξ), &0) + β"),
							arg.Term("λξ:(num → real). &0"))))
				identify := arg.Have(
					"Off the cone the translated restriction takes its floor value",
					"(λξ:(num → real). COND(ξ ∈ momentum_cone(I(div(j, n))), Rp(div(j, n), rem(j, n), ξ) + β, β)) = "+
						"λξ:(num → real). COND(ξ ∈ momentum_cone(I(div(j, n))), Rp(div(j, n), rem(j, n), ξ), &0) + β",
					Derive(func(arg *Argument) {
						arg.Do(Funext())
						arg.Do(ByArith(signs))
					}))
				measured := arg.Have(
					"The restriction of the translated ramp is measurable",
					"real_measurable(vec_plane, "+
						"    borel_sets(euclidean_topology(2)), "+
						"    λξ:(num → real). COND(ξ ∈ momentum_cone(I(div(j, n))), Rp(div(j, n), rem(j, n), ξ) + β, β))",
					By(conditions, constants, shift, positive, identify))
				restrict := arg.Have(
					"Taking the positive part resets the floor to zero",
					"(λξ:(num → real). "+
						"    COND(ξ ∈ momentum_cone(I(div(j, n))), max(Rp(div(j, n), rem(j, n), ξ) + β, &0), &0)) = "+
						"λξ:(num → real). "+
						"    max(COND(ξ ∈ momentum_cone(I(div(j, n))), Rp(div(j, n), rem(j, n), ξ), &0) + β, &0)",
					Derive(func(arg *Argument) {
						arg.Do(Funext())
						arg.Do(ByArith(signs))
					}))
				positiveMeasured := arg.Have(
					"The resulting positive part is measurable",
					"real_measurable(vec_plane, "+
						"    borel_sets(euclidean_topology(2)), "+
						"    λξ:(num → real). "+
						"        COND(ξ ∈ momentum_cone(I(div(j, n))), max(Rp(div(j, n), rem(j, n), ξ) + β, &0), &0))",
					By(conditions, constants, shift, positive, measured, identify, restrict))
				bounds := arg.Have(
					"Transfer both bounds and cutoffs across translation",
					"(∃M:real. ∀ξ:(num → real). "+
						"    ξ ∈ momentum_cone(I(div(j, n))) ∧ &0 < ξ(1) ⇒ "+
						"    β ≤ Rp(div(j, n), rem(j, n), ξ) + β ∧ Rp(div(j, n), rem(j, n), ξ) + β ≤ M) ∧ "+
						"(∃δ:real. "+
						"    &0 < δ ∧ "+
						"    (∀ξ:(num → real). "+
						"        ξ ∈ momentum_cone(I(div(j, n))) ∧ &0 < ξ(1) ∧ ξ(1) < δ ⇒ "+
						"        Rp(div(j, n), rem(j, n), ξ) + β = β)) ∧ "+
						"((∃M:real. ∀ξ:(num → real). "+
						"        ξ ∈ momentum_cone(I(div(j, n))) ∧ &0 < ξ(1) ⇒ "+
						"        &0 ≤ max(Rp(div(j, n), rem(j, n), ξ) + β, &0) ∧ "+
						"        max(Rp(div(j, n), rem(j, n), ξ) + β, &0) ≤ M) ∧ "+
						"    (∃δ:real. "+
						"        &0 < δ ∧ "+
						"        (∀ξ:(num → real). "+
						"            ξ ∈ momentum_cone(I(div(j, n))) ∧ &0 < ξ(1) ∧ ξ(1) < δ ⇒ "+
						"            max(Rp(div(j, n), rem(j, n), ξ) + β, &0) = &0)))",
					Derive(func(arg *Argument) {
						original := arg.Conjuncts(
							conditions,
							"The restricted profile is measurable",
							"There is a uniform bound",
							"The profile vanishes near zero")
						_, upper := arg.Unpack(original[1])
						_, nearZero := arg.Unpack(original[2])
						arg.Do(SplitConj(Case(
							"Control the translated ramp",
							Derive(func(arg *Argument) {
								arg.Do(SplitConj(Case(
									"Translate the bounding constant",
									Derive(func(arg *Argument) {
										arg.Take(arg.Term("M"))
										arg.Do(ByArith(upper, signs))
									})), Case(
									"Retain the original cutoff",
									Derive(func(arg *Argument) {
										arg.Take(arg.Term("δ"))
										arg.Do(ByArith(nearZero, signs))
									}))))
							})), Case(
							"Control its positive part",
							Derive(func(arg *Argument) {
								arg.Do(SplitConj(Case(
									"Take the positive part of the bound",
									Derive(func(arg *Argument) {
										arg.Take(arg.Term("M"))
										arg.Do(ByArith(upper, signs))
									})), Case(
									"The nonpositive floor becomes zero",
									Derive(func(arg *Argument) {
										arg.Take(arg.Term("δ"))
										arg.Do(ByArith(nearZero, signs))
									}))))
							}))))
					}))
				arg.Do(By(
					conditions,
					constants,
					shift,
					positive,
					measured,
					positiveMeasured,
					bounds,
					At(
						tensor_window.MomentumProfileDef,
						arg.Term("I(div(j, n))"),
						β,
						arg.Term("λξ:(num → real). Rp(div(j, n), rem(j, n), ξ) + β")),
					At(
						tensor_window.MomentumProfileDef,
						arg.Term("I(div(j, n))"),
						arg.Term("&0"),
						arg.Term("λξ:(num → real). max(Rp(div(j, n), rem(j, n), ξ) + β, &0)"))))
			}))
		arg.Show(
			"Read the endpoint, the translated ramp and their common argument",
			By(contextOn, value, endpointProfile, translated, rampProfile, extension, coordinate))
	}),
})}

// AverageProfiles — the adjusted envelope of a slot is a momentum
// profile on its sector: the finite maximum of the translated sampled ramps
// lies between zero and the far endpoint profile, and its superlevel sets
// are finite unions of those of the samples.
var AverageProfiles = averageProfilesThm{family.Add(registry.ProofEntry{
	Name: "AverageProfiles",
	Key:  "prop_c4cd87cb1e9f1e22",
	Reading: "Every slot of the ray carries a nondegenerate sector and nonnegative momentum " +
		"profiles at every nonnegative ray parameter; the chord parameter a lies in (0, 1], the " +
		"step τ is positive and there is at least one sample. The adjusted envelope at the slot " +
		"i is the positive part of the largest of the n sampled ramps lowered by (1 − a) · r · τ.",
	Build: family.Theorem(Statement{
		Binders: "∀k:num. " +
			"∀I:(num → prod(real, real)). " +
			"∀G:(real → num → (num → real) → real). " +
			"∀a τ:real. " +
			"∀n i:num.",
		Hypotheses: []string{
			"∀j:num. " +
				"    j < 2 * k + (2 * k - 1) ⇒ " +
				"    fst(I(j)) < snd(I(j)) ∧ " +
				"    (∀α:real. &0 ≤ α ⇒ momentum_profile(I(j), &0, G(α, j)) ∧ (∀ξ:(num → real). &0 ≤ G(α, j, ξ)))",
			"a ≤ &1",
			"&0 < a",
			"&0 < τ",
			"0 < n",
			"i < 2 * k + (2 * k - 1)",
		},
		Conclusion: "momentum_profile(I(i), &0, conv_adjusted_envelope(a, G, τ, n, i))",
	}, func(
		arg *Argument,
		k *Expr[Nat],
		I *Arrow[Nat, Prod[Real, Real]],
		G *Arrow[Real, Fun[Nat, Fun[Fun[Nat, Real], Real]]],
		a, τ *Expr[Real],
		n, i *Expr[Nat],
		profilesOn, weight, fraction, step, samples, slot Fact,
	) {
		adjusted := arg.Let("R", arg.Term("conv_adjusted_envelope(a, G, τ, n, i)"))
		truncated := arg.Unfolded(arg.Unfolded(adjusted, ConvAdjustedEnvelopeDef), ConvSampleRampDef)
		positive := arg.Have(
			"The far endpoint is nonnegative",
			"&0 ≤ &1 / a",
			ByArith(fraction))
		endpoints := arg.Have(
			"Use the two profiles at the chosen slot",
			"momentum_profile(I(i), &0, G(&1 / a, i)) ∧ "+
				"momentum_profile(I(i), &0, G(&0, i)) ∧ "+
				"(∀ξ:(num → real). &0 ≤ G(&1 / a, i, ξ))",
			ByArith(profilesOn, positive, slot))
		borel := arg.Have(
			"The Borel sets make the plane a measurable space",
			"sigma_algebra_on(vec_plane, borel_sets(euclidean_topology(2)))",
			By(At(product_coordinates.BorelSetsSigmaAlgebra, arg.Term("2")), euclidean.VecPlaneDef))
		measured := arg.Have(
			"Restrict the endpoint profiles to their sector",
			"real_measurable(vec_plane, "+
				"    borel_sets(euclidean_topology(2)), "+
				"    λξ:(num → real). COND(ξ ∈ momentum_cone(I(i)), G(&1 / a, i, ξ), &0)) ∧ "+
				"(∃M:real. ∀ξ:(num → real). "+
				"    ξ ∈ momentum_cone(I(i)) ∧ &0 < ξ(1) ⇒ &0 ≤ G(&1 / a, i, ξ) ∧ G(&1 / a, i, ξ) ≤ M) ∧ "+
				"(∃δ:real. "+
				"    &0 < δ ∧ "+
				"    (∀ξ:(num → real). ξ ∈ momentum_cone(I(i)) ∧ &0 < ξ(1) ∧ ξ(1) < δ ⇒ G(&1 / a, i, ξ) = &0)) ∧ "+
				"real_measurable(vec_plane, "+
				"    borel_sets(euclidean_topology(2)), "+
				"    λξ:(num → real). COND(ξ ∈ momentum_cone(I(i)), G(&0, i, ξ), &0))",
			By(
				endpoints,
				At(tensor_window.MomentumProfileDef, arg.Term("I(i)"), arg.Term("&0"), arg.Term("G(&1 / a, i)")),
				At(tensor_window.MomentumProfileDef, arg.Term("I(i)"), arg.Term("&0"), arg.Term("G(&0, i)"))))
		finite := arg.Have(
			"There are finitely many samples and at least one",
			"finite({r:num | r < n}) ∧ {r:num | r < n} ≠ ∅",
			BySets(samples, At(num_segment.FiniteBelowStrict, arg.Term("n"))))
		maxima := arg.Have(
			"The supremum bounds every adjusted ramp",
			"∀ξ:(num → real). "+
				"    (∀r:num. "+
				"        r < n ⇒ "+
				"        min(G(&1 / a, i, ξ), G(&0, i, ξ) + &r * τ) - (&1 - a) * (&r * τ) ≤ "+
				"        sup(image(λr:num. min(G(&1 / a, i, ξ), G(&0, i, ξ) + &r * τ) - (&1 - a) * (&r * τ), "+
				"                {r:num | r < n}))) ∧ "+
				"    (∃r:num. "+
				"        r < n ∧ "+
				"        sup(image(λr:num. min(G(&1 / a, i, ξ), G(&0, i, ξ) + &r * τ) - (&1 - a) * (&r * τ), "+
				"                {r:num | r < n})) = "+
				"        min(G(&1 / a, i, ξ), G(&0, i, ξ) + &r * τ) - (&1 - a) * (&r * τ))",
			Derive(func(arg *Argument) {
				arg.Fix("ξ")
				arg.Do(BySets(
					finite,
					At(
						real_sup_inf.FiniteImageExtrema,
						arg.Term("{r:num | r < n}"),
						arg.Term("λr:num. min(G(&1 / a, i, ξ), G(&0, i, ξ) + &r * τ) - (&1 - a) * (&r * τ)"))))
			}))
		payment := arg.Have(
			"The interpolation correction is nonnegative",
			"∀r:num. &0 ≤ (&1 - a) * (&r * τ)",
			Derive(func(arg *Argument) {
				arg.Fix("r")
				factors := arg.Have(
					"Both factors are nonnegative",
					"&0 ≤ &1 - a ∧ &0 ≤ &r * τ",
					ByArith(weight, step))
				arg.Do(ByArith(factors))
			}))
		comparison := arg.Have(
			"The averaged profile lies between zero and the far endpoint",
			"∀ξ:(num → real). &0 ≤ R(ξ) ∧ R(ξ) ≤ G(&1 / a, i, ξ)",
			Derive(func(arg *Argument) {
				arg.Fix("ξ")
				_, best := arg.Obtain(
					"Take the maximum of the adjusted ramps",
					"∃r:num. "+
						"    r < n ∧ "+
						"    sup(image(λr:num. min(G(&1 / a, i, ξ), G(&0, i, ξ) + &r * τ) - (&1 - a) * (&r * τ), "+
						"            {r:num | r < n})) = "+
						"    min(G(&1 / a, i, ξ), G(&0, i, ξ) + &r * τ) - (&1 - a) * (&r * τ)",
					By(At(maxima, arg.Term("ξ"))))
				arg.Do(ByArith(best, truncated, endpoints, At(payment, arg.Term("r"))))
			}))
		measurable := arg.Have(
			"Prove measurability by examining the superlevel sets",
			"real_measurable(vec_plane, "+
				"    borel_sets(euclidean_topology(2)), "+
				"    λξ:(num → real). COND(ξ ∈ momentum_cone(I(i)), R(ξ), &0))",
			Derive(func(arg *Argument) {
				pieces := arg.Have(
					"Each adjusted ramp is measurable",
					"∀r:num. "+
						"    real_measurable(vec_plane, "+
						"        borel_sets(euclidean_topology(2)), "+
						"        λξ:(num → real). "+
						"            min(COND(ξ ∈ momentum_cone(I(i)), G(&1 / a, i, ξ), &0), "+
						"                COND(ξ ∈ momentum_cone(I(i)), G(&0, i, ξ), &0) + &r * τ) + "+
						"            -((&1 - a) * (&r * τ)))",
					Derive(func(arg *Argument) {
						arg.Fix("r")
						constant := arg.Have(
							"The negative payment is a measurable constant",
							"real_measurable(vec_plane, borel_sets(euclidean_topology(2)), λξ:(num → real). &r * τ) ∧ "+
								"real_measurable(vec_plane, "+
								"    borel_sets(euclidean_topology(2)), "+
								"    λξ:(num → real). -((&1 - a) * (&r * τ)))",
							By(
								borel,
								At(
									measurable_function.RealMeasurableConst,
									arg.Term("vec_plane"),
									arg.Term("borel_sets(euclidean_topology(2))"),
									arg.Term("&r * τ")),
								At(
									measurable_function.RealMeasurableConst,
									arg.Term("vec_plane"),
									arg.Term("borel_sets(euclidean_topology(2))"),
									arg.Term("-((&1 - a) * (&r * τ))"))))
						shifted := arg.Have(
							"Translate the initial profile",
							"real_measurable(vec_plane, "+
								"    borel_sets(euclidean_topology(2)), "+
								"    λξ:(num → real). COND(ξ ∈ momentum_cone(I(i)), G(&0, i, ξ), &0) + &r * τ)",
							By(
								borel,
								measured,
								constant,
								At(
									measurable_function.RealMeasurableAdd,
									arg.Term("vec_plane"),
									arg.Term("borel_sets(euclidean_topology(2))"),
									arg.Term("λξ:(num → real). COND(ξ ∈ momentum_cone(I(i)), G(&0, i, ξ), &0)"),
									arg.Term("λξ:(num → real). &r * τ"))))
						capped := arg.Have(
							"Cap the translated profile at the far endpoint",
							"real_measurable(vec_plane, "+
								"    borel_sets(euclidean_topology(2)), "+
								"    λξ:(num → real). "+
								"        min(COND(ξ ∈ momentum_cone(I(i)), G(&1 / a, i, ξ), &0), "+
								"            COND(ξ ∈ momentum_cone(I(i)), G(&0, i, ξ), &0) + &r * τ))",
							By(
								borel,
								measured,
								constant,
								shifted,
								At(
									measurable_function.RealMeasurableMin,
									arg.Term("vec_plane"),
									arg.Term("borel_sets(euclidean_topology(2))"),
									arg.Term("λξ:(num → real). COND(ξ ∈ momentum_cone(I(i)), G(&1 / a, i, ξ), &0)"),
									arg.Term("λξ:(num → real). COND(ξ ∈ momentum_cone(I(i)), G(&0, i, ξ), &0) + &r * τ"))))
						arg.Do(By(
							borel,
							measured,
							constant,
							shifted,
							capped,
							At(
								measurable_function.RealMeasurableAdd,
								arg.Term("vec_plane"),
								arg.Term("borel_sets(euclidean_topology(2))"),
								arg.Term(
									"λξ:(num → real). "+
										"    min(COND(ξ ∈ momentum_cone(I(i)), G(&1 / a, i, ξ), &0), "+
										"        COND(ξ ∈ momentum_cone(I(i)), G(&0, i, ξ), &0) + &r * τ)"),
								arg.Term("λξ:(num → real). -((&1 - a) * (&r * τ))"))))
					}))
				sign := arg.Have(
					"The extension by zero is nonnegative",
					"∀ξ:(num → real). ξ ∈ vec_plane ⇒ &0 ≤ COND(ξ ∈ momentum_cone(I(i)), R(ξ), &0)",
					ByArith(comparison))
				levels := arg.Have(
					"Identify each superlevel set with a finite union",
					Statement{
						Binders:    "∀c:real.",
						Hypotheses: []string{"&0 ≤ c"},
						Conclusion: "{ξ:num → real | ξ ∈ vec_plane ∧ c < COND(ξ ∈ momentum_cone(I(i)), R(ξ), &0)} ∈ " +
							"borel_sets(euclidean_topology(2))",
					},
					Derive(func(arg *Argument) {
						arg.Fix("c")
						level := arg.Assume()
						piece := arg.Have(
							"Each sample contributes a Borel set",
							"∀r:num. "+
								"    {ξ:num → real | "+
								"        ξ ∈ vec_plane ∧ "+
								"        c < "+
								"        min(COND(ξ ∈ momentum_cone(I(i)), G(&1 / a, i, ξ), &0), "+
								"            COND(ξ ∈ momentum_cone(I(i)), G(&0, i, ξ), &0) + &r * τ) + "+
								"        -((&1 - a) * (&r * τ))} ∈ "+
								"    borel_sets(euclidean_topology(2))",
							Derive(func(arg *Argument) {
								arg.Fix("r")
								arg.Do(By(
									borel,
									At(pieces, arg.Term("r")),
									At(
										measurable_function.RealMeasurableIffRay,
										arg.Term("vec_plane"),
										arg.Term("borel_sets(euclidean_topology(2))"),
										arg.Term(
											"λξ:(num → real). "+
												"    min(COND(ξ ∈ momentum_cone(I(i)), G(&1 / a, i, ξ), &0), "+
												"        COND(ξ ∈ momentum_cone(I(i)), G(&0, i, ξ), &0) + &r * τ) + "+
												"    -((&1 - a) * (&r * τ))"))))
							}))
						union := arg.Have(
							"Take the union over the samples",
							"⋃image(λr:num. "+
								"        {ξ:num → real | "+
								"            ξ ∈ vec_plane ∧ "+
								"            c < "+
								"            min(COND(ξ ∈ momentum_cone(I(i)), G(&1 / a, i, ξ), &0), "+
								"                COND(ξ ∈ momentum_cone(I(i)), G(&0, i, ξ), &0) + &r * τ) + "+
								"            -((&1 - a) * (&r * τ))}, "+
								"    {r:num | r < n}) ∈ "+
								"borel_sets(euclidean_topology(2))",
							By(
								borel,
								finite,
								piece,
								At(
									sigma_algebra.SigmaFiniteUnion,
									arg.Term("vec_plane"),
									arg.Term("borel_sets(euclidean_topology(2))"),
									arg.Term(
										"λr:num. "+
											"    {ξ:num → real | "+
											"        ξ ∈ vec_plane ∧ "+
											"        c < "+
											"        min(COND(ξ ∈ momentum_cone(I(i)), G(&1 / a, i, ξ), &0), "+
											"            COND(ξ ∈ momentum_cone(I(i)), G(&0, i, ξ), &0) + &r * τ) + "+
											"        -((&1 - a) * (&r * τ))}"),
									arg.Term("{r:num | r < n}"))))
						forward := arg.Have(
							"Exceeding the level selects a sample",
							Statement{
								Binders:    "∀ξ:(num → real).",
								Hypotheses: []string{"c < COND(ξ ∈ momentum_cone(I(i)), R(ξ), &0)"},
								Conclusion: "∃r:num. " +
									"    r < n ∧ " +
									"    c < " +
									"    min(COND(ξ ∈ momentum_cone(I(i)), G(&1 / a, i, ξ), &0), " +
									"        COND(ξ ∈ momentum_cone(I(i)), G(&0, i, ξ), &0) + &r * τ) + " +
									"    -((&1 - a) * (&r * τ))",
							},
							Derive(func(arg *Argument) {
								arg.Fix("ξ")
								above := arg.Assume()
								_, maximum := arg.Obtain(
									"Choose an attaining sample",
									"∃r:num. "+
										"    r < n ∧ "+
										"    sup(image(λr:num. min(G(&1 / a, i, ξ), G(&0, i, ξ) + &r * τ) - (&1 - a) * (&r * τ), "+
										"            {r:num | r < n})) = "+
										"    min(G(&1 / a, i, ξ), G(&0, i, ξ) + &r * τ) - (&1 - a) * (&r * τ)",
									By(At(maxima, arg.Term("ξ"))))
								arg.Take(arg.Term("r"))
								arg.Do(ByArith(above, level, maximum, truncated))
							}))
						backward := arg.Have(
							"A sample above the level raises the envelope above it",
							Statement{
								Binders: "∀ξ:(num → real). ∀r:num.",
								Hypotheses: []string{
									"r < n",
									"c < " +
										"min(COND(ξ ∈ momentum_cone(I(i)), G(&1 / a, i, ξ), &0), " +
										"    COND(ξ ∈ momentum_cone(I(i)), G(&0, i, ξ), &0) + &r * τ) + " +
										"-((&1 - a) * (&r * τ))",
								},
								Conclusion: "c < COND(ξ ∈ momentum_cone(I(i)), R(ξ), &0)",
							},
							Derive(func(arg *Argument) {
								arg.Fix("ξ")
								arg.Fix("r")
								witness := arg.Assume()
								bound := arg.Have(
									"Compare this sample with the supremum",
									"min(G(&1 / a, i, ξ), G(&0, i, ξ) + &r * τ) - (&1 - a) * (&r * τ) ≤ "+
										"sup(image(λr:num. min(G(&1 / a, i, ξ), G(&0, i, ξ) + &r * τ) - (&1 - a) * (&r * τ), "+
										"        {r:num | r < n}))",
									By(At(maxima, arg.Term("ξ")), witness))
								arg.Do(ByArith(witness, level, truncated, bound, At(payment, arg.Term("r"))))
							}))
						identity := arg.Have(
							"These two descriptions select the same points",
							"{ξ:num → real | ξ ∈ vec_plane ∧ c < COND(ξ ∈ momentum_cone(I(i)), R(ξ), &0)} = "+
								"⋃image(λr:num. "+
								"        {ξ:num → real | "+
								"            ξ ∈ vec_plane ∧ "+
								"            c < "+
								"            min(COND(ξ ∈ momentum_cone(I(i)), G(&1 / a, i, ξ), &0), "+
								"                COND(ξ ∈ momentum_cone(I(i)), G(&0, i, ξ), &0) + &r * τ) + "+
								"            -((&1 - a) * (&r * τ))}, "+
								"    {r:num | r < n})",
							BySets(forward, backward))
						arg.Do(By(union, identity))
					}))
				arg.Do(By(
					borel,
					levels,
					sign,
					At(
						measurable_function.RealMeasurableIffNonnegRay,
						arg.Term("vec_plane"),
						arg.Term("borel_sets(euclidean_topology(2))"),
						arg.Term("λξ:(num → real). COND(ξ ∈ momentum_cone(I(i)), R(ξ), &0)"))))
			}))
		bounds := arg.Have(
			"Transfer the upper bound and cutoff from the far endpoint",
			"(∃M:real. ∀ξ:(num → real). ξ ∈ momentum_cone(I(i)) ∧ &0 < ξ(1) ⇒ &0 ≤ R(ξ) ∧ R(ξ) ≤ M) ∧ "+
				"(∃δ:real. &0 < δ ∧ (∀ξ:(num → real). ξ ∈ momentum_cone(I(i)) ∧ &0 < ξ(1) ∧ ξ(1) < δ ⇒ R(ξ) = &0))",
			Derive(func(arg *Argument) {
				conditions := arg.Conjuncts(
					measured,
					"The restricted profile is measurable",
					"There is a uniform bound",
					"The profile vanishes near zero",
					"The second profile is measurable")
				_, upper := arg.Unpack(conditions[1])
				_, cutoffPoint := arg.Unpack(conditions[2])
				arg.Do(SplitConj(Case(
					"Retain the upper bound",
					Derive(func(arg *Argument) {
						arg.Take(arg.Term("M"))
						arg.Do(ByArith(comparison, upper))
					})), Case(
					"Retain the cutoff",
					Derive(func(arg *Argument) {
						arg.Take(arg.Term("δ"))
						arg.Do(ByArith(comparison, cutoffPoint))
					}))))
			}))
		arg.Show(
			"The adjusted envelope is a momentum profile",
			By(
				bounds,
				measurable,
				At(tensor_window.MomentumProfileDef, arg.Term("I(i)"), arg.Term("&0"), arg.Term("R"))))
	}),
})}

// RampApproximation — for every tolerance there are a step and a
// sample count at which the defects of the ray's probes at the parameter 1
// against the adjusted envelope's probes, summed over the slots, stay below
// half the tolerance on a large set of indices: one cutoff and one upper
// bound work for all slots, beyond the cutoff the capacity measure is
// finite, and the adjusted envelope misses the unit profile by at most one
// sampling step.
var RampApproximation = rampApproximationThm{family.Add(registry.ProofEntry{
	Name: "RampApproximation",
	Key:  "prop_cd9c6af58c35d8f2",
	Reading: "S is the local limit system at the scale κ / b and its filter is an ultrafilter; " +
		"O lists the probes of the ray G and Gd the probes of its adjusted envelope at a step and a " +
		"sample count, both on the slot sectors I; the profile data are those of RayProfiles and " +
		"the chord parameter a lies in (0, 1]. The step and the sample count are chosen for the " +
		"tolerance ε, and the defects are summed over the 2k + (2k − 1) slots at the ray parameter 1.",
	Build: family.Sections(Statement{
		Binders: "∀k:num. " +
			"∀S:window_system(D). " +
			"∀O:(real → D → num → cone_probe(rational_function(complex))). " +
			"∀Gd:(real → num → D → num → cone_probe(rational_function(complex))). " +
			"∀ε:real. " +
			"∀I₁ I₂:prod(real, real). " +
			"∀V:((num → real) → real). " +
			"∀s:num. " +
			"∀g:real. " +
			"∀Dp:((num → real) → real). " +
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
			"∀I:(num → prod(real, real)). " +
			"∀G:(real → num → (num → real) → real). " +
			"∀a:real. " +
			"∀H:(site_tensor(complex, num → real) → real). " +
			"∀p:num. " +
			"∀κ:real.",
		Hypotheses: []string{
			"ultra_on(S.filter)",
			"Dp = conv_density_profile(b, conv_envelope(g, s, σ))",
			"P = conv_residual(Q, V)",
			"Q = conv_output_envelope(b, g, s, m, ρ, h, σ)",
			"V = conv_rectangle(b, h, J, l, u)",
			"B = conv_strip(k, I₁, I₂, b, h, l, u, η)",
			"I = conv_slot_sector(k, I₁, I₂)",
			"σ = conv_scores(g, ρ, m)",
			"O = conv_profile_probe(S, I, G)",
			"Gd = " +
				"λτ:real. λn:num. λz:D. λi:num. " +
				"    profile_probe(S, I(i), &0, conv_adjusted_envelope(a, G, τ, n, i), z)",
			"G = conv_ramp(k, Dp, B, V, P)",
			"&0 < ε",
			"&0 < a",
			"a ≤ &1",
			"0 < b",
			"local_limit_system(H, p, κ / &b, S)",
			"conv_grid(h, g, ρ, m, s)",
			"two_sectors(I₁, I₂)",
			"sector_within(J, conv_hull(I₁, I₂))",
			"&0 < h",
			"&0 < l",
		},
		Conclusion: "∃τ:real. ∃n:num. " +
			"    &0 < τ ∧ " +
			"    0 < n ∧ " +
			"    {z:D | " +
			"        Σ_{i<2 * k + (2 * k - 1)} probe_defect(window_field(S, z), window_price(S, z), O(&1, z, i), Gd(τ, n, z, i)) < " +
			"        ε / &2} ∈ " +
			"    S.filter",
	}, func(ctx *Script, headline string) *GoalStackNode {
		smallIncrements := ctx.Lemma(Statement{
			Binders: "∀δ:real. " +
				"∀k:num. " +
				"∀I:(num → prod(real, real)). " +
				"∀G:(real → num → (num → real) → real). " +
				"∀a M:real.",
			Hypotheses: []string{
				"&0 < δ",
				"∀i:num. " +
					"    i < 2 * k + (2 * k - 1) ⇒ " +
					"    ∀ξ:(num → real). " +
					"        ξ ∈ momentum_cone(I(i)) ∧ &0 < ξ(1) ⇒ G(&1 / a, i, ξ) ≤ M ∧ (ξ(1) < δ ⇒ G(&1, i, ξ) = &0)",
			},
			Conclusion: "∃C:real. " +
				"    &0 < C ∧ " +
				"    (∀T:prod(real, real). ∀F:((num → real) → real). ∀τ:real. " +
				"        &0 < τ ∧ " +
				"        (∀ξ:(num → real). " +
				"            ξ ∈ momentum_cone(T) ∧ &0 < ξ(1) ⇒ |F(ξ)| ≤ τ ∧ (ξ(1) < δ ⇒ F(ξ) = &0)) ⇒ " +
				"        capacity_integral(T, F) ≤ τ * C)",
		}, func(
			arg *Argument,
			δ *Expr[Real],
			k *Expr[Nat],
			I *Arrow[Nat, Prod[Real, Real]],
			G *Arrow[Real, Fun[Nat, Fun[Fun[Nat, Real], Real]]],
			a *Expr[Real],
			M *Expr[Real],
			cutoff, vanishing Fact,
		) {

			measure := arg.Have(
				"Start with the Bose measure on the punctured plane",
				"measure_on(vec_plane ∖ {λi:num. &0}, "+
					"    borel_sets(subtopology(euclidean_topology(2), vec_plane ∖ {λi:num. &0})), "+
					"    bose_mass)",
				By(bose_measure.BoseMeasure, At(bose_measure.BoseHingesDef, arg.Term("bose_mass"))))
			sigma := arg.Have(
				"Use its Borel sigma algebra",
				"sigma_algebra_on(vec_plane ∖ {λi:num. &0}, "+
					"    borel_sets(subtopology(euclidean_topology(2), vec_plane ∖ {λi:num. &0})))",
				By(
					measure,
					At(
						measure_space.MeasureSigmaAlgebra,
						arg.Term("vec_plane ∖ {λi:num. &0}"),
						arg.Term("borel_sets(subtopology(euclidean_topology(2), vec_plane ∖ {λi:num. &0}))"),
						arg.Term("bose_mass"))))
			plane := arg.Have(
				"The plane is the carrier of the Euclidean topology",
				"⋃euclidean_topology(2) = vec_plane",
				By(euclidean.VecPlaneDef, At(euclidean_topology.EuclideanSpace, arg.Term("2"))))
			punctured := arg.Have(
				"The induced topology removes the origin",
				"⋃subtopology(euclidean_topology(2), vec_plane ∖ {λi:num. &0}) = vec_plane ∖ {λi:num. &0}",
				BySets(
					plane,
					At(
						topological_space.SubtopologySpace,
						arg.Term("euclidean_topology(2)"),
						arg.Term("vec_plane ∖ {λi:num. &0}"))))
			topology := arg.Have(
				"Use the subspace topology",
				"is_topology(subtopology(euclidean_topology(2), vec_plane ∖ {λi:num. &0}))",
				By(
					At(euclidean_topology.EuclideanTopology, arg.Term("2")),
					At(
						topological_space.SubtopologyTopology,
						arg.Term("euclidean_topology(2)"),
						arg.Term("vec_plane ∖ {λi:num. &0}"))))
			continuous := arg.Have(
				"Restrict the radial coordinate to this domain",
				"continuous_map(subtopology(euclidean_topology(2), vec_plane ∖ {λi:num. &0}), "+
					"    real_topology, "+
					"    λξ:(num → real). ξ(1))",
				By(
					At(euclidean_topology.CoordinateContinuous, arg.Term("2"), arg.Term("1")),
					At(
						continuous.FromSubtopology,
						arg.Term("euclidean_topology(2)"),
						arg.Term("real_topology"),
						arg.Term("λξ:(num → real). ξ(1)"),
						arg.Term("vec_plane ∖ {λi:num. &0}"))))
			borel := arg.Have(
				"Its continuity implies Borel measurability",
				"borel_map(subtopology(euclidean_topology(2), vec_plane ∖ {λi:num. &0}), "+
					"    real_topology, "+
					"    λξ:(num → real). ξ(1))",
				By(
					topology,
					continuous,
					real_topology.RealTopology,
					At(
						borel_space.ContinuousMapBorel,
						arg.Term("subtopology(euclidean_topology(2), vec_plane ∖ {λi:num. &0})"),
						arg.Term("real_topology"),
						arg.Term("λξ:(num → real). ξ(1)"))))
			coordinate := arg.Have(
				"Read the coordinate as a measurable real function",
				"real_measurable(vec_plane ∖ {λi:num. &0}, "+
					"    borel_sets(subtopology(euclidean_topology(2), vec_plane ∖ {λi:num. &0})), "+
					"    λξ:(num → real). ξ(1))",
				By(
					borel,
					punctured,
					real_topology.RealSpace,
					At(
						borel_space.BorelMapDef,
						arg.Term("subtopology(euclidean_topology(2), vec_plane ∖ {λi:num. &0})"),
						arg.Term("real_topology"),
						arg.Term("λξ:(num → real). ξ(1)")),
					At(
						measurable_function.RealMeasurableDef,
						arg.Term("vec_plane ∖ {λi:num. &0}"),
						arg.Term("borel_sets(subtopology(euclidean_topology(2), vec_plane ∖ {λi:num. &0}))"),
						arg.Term("λξ:(num → real). ξ(1)"))))
			weight := arg.Have(
				"Pass to its extended real value",
				"extended_measurable(vec_plane ∖ {λi:num. &0}, "+
					"    borel_sets(subtopology(euclidean_topology(2), vec_plane ∖ {λi:num. &0})), "+
					"    λξ:(num → real). extended_of_real(ξ(1)))",
				By(
					coordinate,
					sigma,
					At(
						measurable_function.ExtendedMeasurableOfReal,
						arg.Term("vec_plane ∖ {λi:num. &0}"),
						arg.Term("borel_sets(subtopology(euclidean_topology(2), vec_plane ∖ {λi:num. &0}))"),
						arg.Term("λξ:(num → real). ξ(1)"))))
			capacity := arg.Have(
				"The radial weighting defines a measure",
				"measure_on(vec_plane ∖ {λi:num. &0}, "+
					"    borel_sets(subtopology(euclidean_topology(2), vec_plane ∖ {λi:num. &0})), "+
					"    capacity_measure)",
				By(
					measure,
					weight,
					tensor_window.CapacityMeasureDef,
					At(
						density_measure.DensityMeasure,
						arg.Term("vec_plane ∖ {λi:num. &0}"),
						arg.Term("borel_sets(subtopology(euclidean_topology(2), vec_plane ∖ {λi:num. &0}))"),
						arg.Term("bose_mass"),
						arg.Term("λξ:(num → real). extended_of_real(ξ(1))"))))
			tail := arg.Have(
				"The radial tail is Borel on the punctured plane",
				"{ξ:num → real | ξ ∈ vec_plane ∖ {λi:num. &0} ∧ δ ≤ ξ(1)} ∈ "+
					"borel_sets(subtopology(euclidean_topology(2), vec_plane ∖ {λi:num. &0}))",
				By(
					coordinate,
					sigma,
					At(
						measurable_function.RealMeasurableAtLeast,
						arg.Term("vec_plane ∖ {λi:num. &0}"),
						arg.Term("borel_sets(subtopology(euclidean_topology(2), vec_plane ∖ {λi:num. &0}))"),
						arg.Term("λξ:(num → real). ξ(1)"),
						δ)))
			excludes := arg.Have(
				"A positive cutoff excludes the origin",
				"∀ξ:(num → real). δ ≤ ξ(1) ⇒ ξ ≠ λi:num. &0",
				Derive(func(arg *Argument) {
					arg.Fix("ξ")
					away := arg.Assume()
					origin := arg.Have(
						"The radial coordinate of the origin is zero",
						"ξ = (λi:num. &0) ⇒ ξ(1) = &0",
						ByArith())
					arg.Do(ByArith(origin, away, cutoff))
				}))
			identify := arg.Have(
				"The same tail is obtained before puncturing",
				"{ξ:num → real | ξ ∈ vec_plane ∧ δ ≤ ξ(1)} = "+
					"{ξ:num → real | ξ ∈ vec_plane ∖ {λi:num. &0} ∧ δ ≤ ξ(1)}",
				BySets(excludes))
			finite := arg.Have(
				"The capacity of this tail is finite",
				"capacity_measure({ξ:num → real | ξ ∈ vec_plane ∧ δ ≤ ξ(1)}) ≠ extended_infinity",
				Derive(func(arg *Argument) {
					_, density := arg.Obtain(
						"Use the continuous angular density with finite radial tails",
						"∃φ:(real → real). "+
							"    real_continuous_on({y:real | &0 ≤ y}, φ) ∧ "+
							"    φ(&0) = &1 ∧ "+
							"    (∀y:real. &0 ≤ y ⇒ &0 < φ(y)) ∧ "+
							"    (∃c M:real. &0 < c ∧ (∀y:real. &0 ≤ y ⇒ φ(y) ≤ M * exp(-(c * y)))) ∧ "+
							"    (∀E:set(num → real). "+
							"        E ∈ borel_sets(euclidean_topology(2)) ∧ "+
							"        E ⊆ {ξ:num → real | ξ ∈ vec_plane ∧ &0 < ξ(1)} ⇒ "+
							"        capacity_measure(E) = "+
							"        density_measure(vec_plane, "+
							"            borel_sets(euclidean_topology(2)), "+
							"            window_measure, "+
							"            λξ:(num → real). extended_of_real(φ(‖ξ‖_2)), "+
							"            E)) ∧ "+
							"    (∀r:real. "+
							"        &0 < r ⇒ capacity_measure({ξ:num → real | ξ ∈ vec_plane ∧ r ≤ ξ(1)}) ≠ extended_infinity)",
						By(momentum_profile.CapacityMeasureDensity))
					arg.Do(By(cutoff, density))
				}))
			support := arg.Have(
				"Retain the measure and the finite measurable support",
				"measure_on(vec_plane ∖ {λi:num. &0}, "+
					"    borel_sets(subtopology(euclidean_topology(2), vec_plane ∖ {λi:num. &0})), "+
					"    capacity_measure) ∧ "+
					"{ξ:num → real | ξ ∈ vec_plane ∧ δ ≤ ξ(1)} ∈ "+
					"borel_sets(subtopology(euclidean_topology(2), vec_plane ∖ {λi:num. &0})) ∧ "+
					"capacity_measure({ξ:num → real | ξ ∈ vec_plane ∧ δ ≤ ξ(1)}) ≠ extended_infinity",
				By(finite, identify, tail, measure, capacity))
			positive := arg.Have(
				"Every nonzero momentum in a sector has positive radius",
				Statement{
					Binders:    "∀T:prod(real, real). ∀ξ:(num → real).",
					Hypotheses: []string{"ξ ∈ vec_plane ∖ {λi:num. &0}", "ξ ∈ momentum_cone(T)"},
					Conclusion: "&0 < ξ(1)",
				},
				Derive(func(arg *Argument) {
					arg.Fix("T")
					arg.Fix("ξ")
					member := arg.Assume()
					bounds := arg.Have(
						"Read its two coordinates and the sector inequalities",
						"ξ ∈ vec_plane ∧ ξ ≠ (λi:num. &0) ∧ &0 ≤ ξ(1) ∧ fst(T) * ξ(1) ≤ ξ(0) ∧ ξ(0) ≤ snd(T) * ξ(1)",
						BySets(member, At(tensor_window.MomentumConeDef, arg.Term("T"))))
					zero := arg.Have(
						"A nonpositive radius would give the zero vector",
						"ξ(1) ≤ &0 ⇒ ξ = λi:num. &0",
						Derive(func(arg *Argument) {
							nonpositive := arg.Assume()
							low := arg.Have(
								"Both plane coordinates would vanish",
								"ξ(1) = &0 ∧ ξ(0) = &0",
								ByArith(nonpositive, bounds))
							arg.Do(Funext())
							arg.Fix("i")
							high := arg.Have(
								"All higher coordinates vanish on the plane",
								"∀m:num. 2 ≤ m ⇒ ξ(m) = &0",
								ByArith(bounds, At(vec_space.VecDef, arg.Term("&0"), arg.Term("2"), arg.Term("ξ"))))
							arg.Cases(arg.Term("2 ≤ i"))
							arg.When(
								"Use the plane condition above the first two coordinates",
								func(arg *Argument, holds Fact) {
									arg.Do(ByArith(high, low, holds))
								})
							arg.Otherwise(
								"Examine the first two coordinates",
								func(arg *Argument, fails Fact) {
									indices := arg.Have(
										"The index is zero or one",
										"i = 0 ∨ i = 1",
										ByArith(fails))
									arg.Do(indices.SplitDisj(LeftHolds(
										"The horizontal coordinate vanishes",
										Given(func(arg *Argument, position Fact) {
											arg.Do(ByArith(low, position))
										})), RightHolds(
										"The radial coordinate vanishes",
										Given(func(arg *Argument, position Fact) {
											arg.Do(ByArith(low, position))
										}))))
								})
						}))
					arg.Do(ByArith(zero, bounds))
				}))
			arg.Take(arg.Term(
				"&1 + max(&0, extended_to_real(capacity_measure({ξ:num → real | ξ ∈ vec_plane ∧ δ ≤ ξ(1)})))"))
			arg.Do(SplitConj(Case(
				"Enlarge the tail mass to a positive constant",
				Derive(func(arg *Argument) {
					arg.Do(ByArith())
				})), Case(
				"Integrate the supported function against this mass bound",
				Derive(func(arg *Argument) {
					arg.Fix("T")
					arg.Fix("F")
					arg.Fix("τ")
					data := arg.Assume()
					pointwise := arg.Have(
						"On the tail the restricted function satisfies the uniform bound",
						Statement{
							Binders:    "∀ξ:(num → real).",
							Hypotheses: []string{"ξ ∈ {ξ:num → real | ξ ∈ vec_plane ∧ δ ≤ ξ(1)}"},
							Conclusion: "|COND(ξ ∈ momentum_cone(T), F(ξ), &0)| ≤ τ",
						},
						Derive(func(arg *Argument) {
							arg.Fix("ξ")
							member := arg.Assume()
							radius := arg.Have(
								"The radius is positive above the cutoff",
								"&0 < ξ(1) ∨ δ ≤ ξ(1)",
								BySets(member))
							arg.Do(ByArith(radius, cutoff, data))
						}))
					outside := arg.Have(
						"Off the tail the restricted function vanishes",
						Statement{
							Binders: "∀ξ:(num → real).",
							Hypotheses: []string{
								"ξ ∈ vec_plane ∖ {λi:num. &0}",
								"ξ ∉ {ξ:num → real | ξ ∈ vec_plane ∧ δ ≤ ξ(1)}",
							},
							Conclusion: "COND(ξ ∈ momentum_cone(T), F(ξ), &0) = &0",
						},
						Derive(func(arg *Argument) {
							arg.Fix("ξ")
							member := arg.Assume()
							below := arg.Have(
								"The radius lies below the cutoff",
								"¬(δ ≤ ξ(1))",
								BySets(member))
							inside := arg.Have(
								"In the cone this radius is positive",
								"ξ ∈ momentum_cone(T) ⇒ &0 < ξ(1)",
								By(member, At(positive, arg.Term("T"), arg.Term("ξ"))))
							arg.Cases(arg.Term("ξ ∈ momentum_cone(T)"))
							arg.When(
								"Use the cutoff inside the cone",
								func(arg *Argument, holds Fact) {
									arg.Do(ByArith(below, holds, inside, data))
								})
							arg.Otherwise(
								"Use the restriction by zero elsewhere",
								func(arg *Argument, fails Fact) {
									arg.Do(ByArith(below, fails, inside, data))
								})
						}))
					integral := arg.Have(
						"Bound the absolute integral by the uniform bound times the tail mass",
						"|measure_integral(vec_plane ∖ {λi:num. &0}, "+
							"        borel_sets(subtopology(euclidean_topology(2), vec_plane ∖ {λi:num. &0})), "+
							"        capacity_measure, "+
							"        λξ:(num → real). COND(ξ ∈ momentum_cone(T), F(ξ), &0))| ≤ "+
							"τ * extended_to_real(capacity_measure({ξ:num → real | ξ ∈ vec_plane ∧ δ ≤ ξ(1)}))",
						ByArith(
							data,
							pointwise,
							outside,
							support,
							At(
								measure_integral.IntegralBound,
								arg.Term("vec_plane ∖ {λi:num. &0}"),
								arg.Term("borel_sets(subtopology(euclidean_topology(2), vec_plane ∖ {λi:num. &0}))"),
								arg.Term("capacity_measure"),
								arg.Term("λξ:(num → real). COND(ξ ∈ momentum_cone(T), F(ξ), &0)"),
								arg.Term("{ξ:num → real | ξ ∈ vec_plane ∧ δ ≤ ξ(1)}"),
								arg.Term("τ"))))
					enlarge := arg.Have(
						"Replace the finite mass by the chosen positive constant",
						"τ * extended_to_real(capacity_measure({ξ:num → real | ξ ∈ vec_plane ∧ δ ≤ ξ(1)})) ≤ "+
							"τ * (&1 + max(&0, extended_to_real(capacity_measure({ξ:num → real | ξ ∈ vec_plane ∧ δ ≤ ξ(1)}))))",
						ByArith(
							data,
							At(
								real_order_ring.LessEqMulRight,
								arg.Term("extended_to_real(capacity_measure({ξ:num → real | ξ ∈ vec_plane ∧ δ ≤ ξ(1)}))"),
								arg.Term(
									"&1 + max(&0, extended_to_real(capacity_measure({ξ:num → real | ξ ∈ vec_plane ∧ δ ≤ ξ(1)})))"),
								arg.Term("τ"))))
					arg.Do(ByArith(
						integral,
						enlarge,
						At(tensor_window.CapacityIntegralDef, arg.Term("T"), arg.Term("F"))))
				}))))
		})
		return ctx.Theorem(headline, func(
			arg *Argument,
			k *Expr[Nat],
			S *Expr[WindowSystem[D]],
			O *Arrow[Real, Fun[D, Fun[Nat, ConeProbe[blockScalar]]]],
			Gd *Arrow[Real, Fun[Nat, Fun[D, Fun[Nat, ConeProbe[blockScalar]]]]],
			ε *Expr[Real],
			I1, I2 *Expr[Prod[Real, Real]],
			V *Arrow[Fun[Nat, Real], Real],
			s *Expr[Nat],
			g *Expr[Real],
			Dp *Arrow[Fun[Nat, Real], Real],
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
			I *Arrow[Nat, Prod[Real, Real]],
			G *Arrow[Real, Fun[Nat, Fun[Fun[Nat, Real], Real]]],
			a *Expr[Real],
			H *Arrow[SiteTensor[Complex, Fun[Nat, Real]], Real],
			p *Expr[Nat],
			κ *Expr[Real],
			ultra, density, residual, outputDef, rect, stripDef, slotSectors, scores, probesDef, averages, ramp, tolerance, chord, weight, scale, local, grid, sectorsOf, hullWithin, height, start Fact,
		) {
			probes := arg.Unfolded(probesDef, ConvProfileProbeDef)
			familyAt := arg.Unfolded(ramp, ConvRampDef)
			family := arg.Have(
				"All slots carry admissible nonnegative profiles",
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
					At(
						RayProfiles,
						k,
						I,
						G,
						I1,
						I2,
						V,
						s,
						g,
						Dp,
						b,
						P,
						Q,
						σ,
						h,
						m,
						ρ,
						J,
						l,
						u,
						B,
						η)))
			adjusted := arg.Let("R", arg.Term("conv_adjusted_envelope(a, G)"))
			adjustedLaw := arg.Unfolded(arg.Unfolded(adjusted, ConvAdjustedEnvelopeDef), ConvSampleRampDef)
			averaged := arg.Have(
				"The adjusted envelope gives an admissible profile",
				Statement{
					Binders:    "∀τ:real. ∀n i:num.",
					Hypotheses: []string{"&0 < τ", "0 < n", "i < 2 * k + (2 * k - 1)"},
					Conclusion: "momentum_profile(I(i), &0, R(τ, n, i))",
				},
				By(family, adjusted, weight, chord, At(AverageProfiles, k, I, G, a)))
			_, _, common := arg.Obtain2(
				"Choose one cutoff and bound valid in every slot",
				"∃δ M:real. "+
					"    &0 < δ ∧ "+
					"    (∀i:num. "+
					"        i < 2 * k + (2 * k - 1) ⇒ "+
					"        ∀ξ:(num → real). "+
					"            ξ ∈ momentum_cone(I(i)) ∧ &0 < ξ(1) ⇒ "+
					"            G(&1 / a, i, ξ) ≤ M ∧ (ξ(1) < δ ⇒ G(&1, i, ξ) = &0))",
				Derive(func(arg *Argument) {
					prefix := arg.Have(
						"Extend both constants over successively longer prefixes",
						Statement{
							Binders:    "∀u:num.",
							Hypotheses: []string{"u ≤ 2 * k + (2 * k - 1)"},
							Conclusion: "∃δ M:real. " +
								"    &0 < δ ∧ " +
								"    (∀i:num. " +
								"        i < u ⇒ " +
								"        ∀ξ:(num → real). " +
								"            ξ ∈ momentum_cone(I(i)) ∧ &0 < ξ(1) ⇒ " +
								"            G(&1 / a, i, ξ) ≤ M ∧ (ξ(1) < δ ⇒ G(&1, i, ξ) = &0))",
						},
						Derive(func(arg *Argument) {
							arg.Fix("w₁")
							arg.Induct(arg.Term("w₁"))
							arg.Base(
								"Use a positive cutoff on the empty prefix",
								func(arg *Argument) {
									arg.Assume()
									arg.Take(arg.Term("&1"))
									arg.Take(arg.Term("&0"))
									arg.Do(ByArith())
								})
							arg.Step(
								"Adjoin the next slot",
								func(arg *Argument, previous Fact) {
									length := arg.Assume()
									index := arg.Have(
										"Select the next slot and keep the preceding prefix",
										"w₁ < 2 * k + (2 * k - 1) ∧ w₁ ≤ 2 * k + (2 * k - 1) ∧ &0 ≤ &1 / a",
										ByArith(length, chord))
									_, _, earlier := arg.Obtain2(
										"Take the two constants for the preceding slots",
										"∃δ M:real. "+
											"    &0 < δ ∧ "+
											"    (∀i:num. "+
											"        i < w₁ ⇒ "+
											"        ∀ξ:(num → real). "+
											"            ξ ∈ momentum_cone(I(i)) ∧ &0 < ξ(1) ⇒ "+
											"            G(&1 / a, i, ξ) ≤ M ∧ (ξ(1) < δ ⇒ G(&1, i, ξ) = &0))",
										By(index, previous))
									profilesOn := arg.Have(
										"Read the far endpoint and unit profiles",
										"momentum_profile(I(w₁), &0, G(&1 / a, w₁)) ∧ momentum_profile(I(w₁), &0, G(&1, w₁))",
										ByArith(At(family, arg.Term("w₁")), index))
									upper := arg.Have(
										"Bound the far endpoint on this sector",
										"∃B₁:real. ∀ξ:(num → real). "+
											"    ξ ∈ momentum_cone(I(w₁)) ∧ &0 < ξ(1) ⇒ &0 ≤ G(&1 / a, w₁, ξ) ∧ G(&1 / a, w₁, ξ) ≤ B₁",
										By(
											profilesOn,
											At(tensor_window.MomentumProfileDef, arg.Term("I(w₁)"), arg.Term("&0"), arg.Term("G(&1 / a, w₁)"))))
									nearZero := arg.Have(
										"Choose a neighborhood where the unit profile vanishes",
										"∃w:real. "+
											"    &0 < w ∧ "+
											"    (∀ξ:(num → real). ξ ∈ momentum_cone(I(w₁)) ∧ &0 < ξ(1) ∧ ξ(1) < w ⇒ G(&1, w₁, ξ) = &0)",
										By(
											profilesOn,
											At(tensor_window.MomentumProfileDef, arg.Term("I(w₁)"), arg.Term("&0"), arg.Term("G(&1, w₁)"))))
									_, bound := arg.Unpack(upper)
									_, cutoff := arg.Unpack(nearZero)
									arg.Take(arg.Term("min(w, δ)"))
									arg.Take(arg.Term("max(B₁, M)"))
									arg.Do(SplitConj(Case(
										"Retain positivity of the minimum cutoff",
										Derive(func(arg *Argument) {
											arg.Do(ByArith(cutoff, earlier))
										})), Case(
										"Check each slot of the enlarged prefix",
										Derive(func(arg *Argument) {
											arg.Fix("i")
											slot := arg.Assume()
											arg.Fix("ξ")
											member := arg.Assume()
											arg.Cases(arg.Term("i = w₁"))
											arg.When(
												"Use the new slot bounds",
												func(arg *Argument, holds Fact) {
													arg.Do(ByArith(bound, cutoff, holds, member))
												})
											arg.Otherwise(
												"Use the preceding prefix bounds",
												func(arg *Argument, fails Fact) {
													arg.Do(ByArith(slot, fails, earlier, member))
												})
										}))))
								})
						}))
					arg.Do(ByArith(At(prefix, arg.Term("2 * k + (2 * k - 1)"))))
				}))
			_, capacity := arg.Obtain(
				"Fix a uniform bound on capacities beyond the cutoff",
				"∃C:real. "+
					"    &0 < C ∧ "+
					"    (∀T:prod(real, real). ∀F:((num → real) → real). ∀τ:real. "+
					"        &0 < τ ∧ "+
					"        (∀ξ:(num → real). "+
					"            ξ ∈ momentum_cone(T) ∧ &0 < ξ(1) ⇒ |F(ξ)| ≤ τ ∧ (ξ(1) < δ ⇒ F(ξ) = &0)) ⇒ "+
					"        capacity_integral(T, F) ≤ τ * C)",
				By(common, At(smallIncrements, arg.Term("δ"), k, I, G, a, arg.Term("M"))))
			_, _, division := arg.Obtain2(
				"Choose a small step and enough samples to cover the endpoint values",
				"∃τ:real. ∃n:num. &0 < τ ∧ 0 < n ∧ &(2 * k + (2 * k - 1)) * (τ * C) < ε / &4 ∧ M < &n * τ",
				Derive(func(arg *Argument) {
					stepSize := arg.Have(
						"The chosen step leaves room in the error budget",
						"&0 < ε / (&8 * (&(2 * k + (2 * k - 1)) * C + &1)) ∧ "+
							"&(2 * k + (2 * k - 1)) * (ε / (&8 * (&(2 * k + (2 * k - 1)) * C + &1)) * C) < ε / &4",
						ByArith(capacity, tolerance))
					_, large := arg.Obtain(
						"Take a multiple exceeding the common endpoint bound",
						"∃m₁:num. max(M, &0) < &m₁ * (ε / (&8 * (&(2 * k + (2 * k - 1)) * C + &1)))",
						By(
							stepSize,
							At(
								real_archimedean.Archimedean,
								arg.Term("ε / (&8 * (&(2 * k + (2 * k - 1)) * C + &1))"),
								arg.Term("max(M, &0)"))))
					arg.Take(arg.Term("ε / (&8 * (&(2 * k + (2 * k - 1)) * C + &1))"))
					arg.Take(arg.Term("m₁"))
					arg.Do(ByArith(large, stepSize))
				}))
			arg.Take(arg.Term("τ"))
			arg.Take(arg.Term("n"))
			pointwise := arg.Have(
				"The adjusted envelope misses the unit profile by at most one step",
				"∀i:num. "+
					"    i < 2 * k + (2 * k - 1) ⇒ "+
					"    ∀ξ:(num → real). "+
					"        ξ ∈ momentum_cone(I(i)) ∧ &0 < ξ(1) ⇒ "+
					"        |max(G(&1, i, ξ) - R(τ, n, i, ξ), &0)| ≤ τ ∧ "+
					"        (ξ(1) < δ ⇒ max(G(&1, i, ξ) - R(τ, n, i, ξ), &0) = &0)",
				Derive(func(arg *Argument) {
					arg.Fix("i")
					slot := arg.Assume()
					arg.Fix("ξ")
					member := arg.Assume()
					increment := arg.Let("Dlt", arg.Term("G(&1 / a, i, ξ) - G(&0, i, ξ)"))
					bounds := arg.Have(
						"Specialize the common bounds to this momentum",
						"G(&1 / a, i, ξ) ≤ M ∧ (ξ(1) < δ ⇒ G(&1, i, ξ) = &0)",
						By(common, member, slot))
					nonnegative := arg.Have(
						"Each point of the ray has nonnegative depth",
						"∀α:real. &0 ≤ α ⇒ &0 ≤ G(α, i, ξ)",
						By(At(family, arg.Term("i")), slot))
					linear := arg.Have(
						"The depth depends affinely on the ray parameter",
						"∀r:real. G(r * (&1 / a), i, ξ) = G(&0, i, ξ) + r * Dlt",
						ByArith(familyAt, increment))
					increasing := arg.Have(
						"The slope is nonnegative",
						"&0 ≤ Dlt",
						Derive(func(arg *Argument) {
							arg.Cases(arg.Term("Dlt < &0"))
							arg.When(
								"A negative slope would force a negative value",
								func(arg *Argument, holds Fact) {
									test := arg.Have(
										"Evaluate beyond the zero of a decreasing line",
										"&0 ≤ (G(&0, i, ξ) + &1) / -Dlt * (&1 / a) ∧ (G(&0, i, ξ) + &1) / -Dlt * Dlt = -(G(&0, i, ξ) + &1)",
										ByArith(At(nonnegative, arg.Term("&0")), holds, chord))
									arg.Do(ByArith(
										At(linear, arg.Term("(G(&0, i, ξ) + &1) / -Dlt")),
										At(nonnegative, arg.Term("(G(&0, i, ξ) + &1) / -Dlt * (&1 / a)")),
										test))
								})
							arg.Otherwise(
								"A nonnegative slope gives the bound directly",
								func(arg *Argument, fails Fact) {
									arg.Do(ByArith(fails))
								})
						}))
					unit := arg.Have(
						"Identify the unit profile by affine interpolation",
						"G(&1, i, ξ) = G(&0, i, ξ) + a * Dlt",
						ByArith(At(linear, a), chord))
					quotient := arg.Have(
						"The normalized increment lies in the sampling range",
						"&0 ≤ Dlt / τ ∧ Dlt / τ < &n",
						ByArith(increment, increasing, At(nonnegative, arg.Term("&0")), bounds, division))
					_, sample := arg.Obtain(
						"Choose the lower integer part of the increment",
						"∃r:num. r < n ∧ &r ≤ Dlt / τ ∧ Dlt / τ < &r + &1",
						By(quotient, At(real_archimedean.NaturalFloor, arg.Term("n"), arg.Term("Dlt / τ"))))
					bracket := arg.Have(
						"Trap the increment between consecutive sampled values",
						"&r * τ ≤ Dlt ∧ Dlt < &r * τ + τ",
						ByArith(sample, division))
					error := arg.Have(
						"Multiplying the remainder by the chord weight costs at most one step",
						"a * (Dlt - &r * τ) ≤ τ",
						ByArith(bracket, chord, weight))
					finite := arg.Have(
						"The sampling set is finite and nonempty",
						"finite({r:num | r < n}) ∧ {r:num | r < n} ≠ ∅",
						BySets(division, At(num_segment.FiniteBelowStrict, arg.Term("n"))))
					bound := arg.Have(
						"The sampled adjusted ramp lies below the supremum",
						"min(G(&1 / a, i, ξ), G(&0, i, ξ) + &r * τ) - (&1 - a) * (&r * τ) ≤ "+
							"sup(image(λr:num. min(G(&1 / a, i, ξ), G(&0, i, ξ) + &r * τ) - (&1 - a) * (&r * τ), "+
							"        {r:num | r < n}))",
						BySets(
							finite,
							sample,
							At(
								real_sup_inf.FiniteImageExtrema,
								arg.Term("{r:num | r < n}"),
								arg.Term("λr:num. min(G(&1 / a, i, ξ), G(&0, i, ξ) + &r * τ) - (&1 - a) * (&r * τ)"))))
					compare := arg.Have(
						"Include the positive part in the adjusted envelope",
						"min(G(&1 / a, i, ξ), G(&0, i, ξ) + &r * τ) - (&1 - a) * (&r * τ) ≤ R(τ, n, i, ξ) ∧ "+
							"&0 ≤ R(τ, n, i, ξ)",
						ByArith(adjustedLaw, bound))
					lower := arg.Have(
						"The corresponding affine interpolation gives a lower bound",
						"G(&0, i, ξ) + a * (&r * τ) ≤ R(τ, n, i, ξ)",
						ByArith(bracket, increment, compare))
					arg.Do(ByArith(unit, bounds, lower, division, error, compare))
				}))
			defects := arg.Have(
				"Evaluate each defect against the adjusted envelope",
				Statement{
					Binders:    "∀i:num.",
					Hypotheses: []string{"i < 2 * k + (2 * k - 1)"},
					Conclusion: "ultra_equal(S.filter, " +
						"    λz:D. probe_defect(window_field(S, z), window_price(S, z), O(&1, z, i), Gd(τ, n, z, i)), " +
						"    λz:D. capacity_integral(I(i), λξ:(num → real). max(G(&1, i, ξ) - R(τ, n, i, ξ), &0)))",
				},
				Derive(func(arg *Argument) {
					arg.Fix("i")
					slot := arg.Assume()
					profilesOn := arg.Have(
						"Read the two profiles on their common sector",
						"fst(I(i)) < snd(I(i)) ∧ "+
							"momentum_profile(I(i), &0, G(&1, i)) ∧ "+
							"momentum_profile(I(i), &0, R(τ, n, i))",
						ByArith(At(family, arg.Term("i")), slot, averaged, division))
					familyOn := arg.Have(
						"The local system realizes profile probes",
						"profile_family(S, profile_probe(S))",
						By(local, At(momentum_profile.ProfileTheorem, H, p, arg.Term("κ / &b"), S)))
					price := arg.Have(
						"Compute the defect by integrating the positive difference",
						"ultra_equal(S.filter, "+
							"    window_defect(S, "+
							"        profile_probe(S, I(i), &0, G(&1, i)), "+
							"        profile_probe(S, I(i), &0, R(τ, n, i))), "+
							"    λz:D. capacity_integral(I(i), λξ:(num → real). max(G(&1, i, ξ) - R(τ, n, i, ξ), &0)))",
						By(familyOn, profilesOn, At(tensor_window.ProfileFamilyDef, S, arg.Term("profile_probe(S)"))))
					identify := arg.Have(
						"Identify the unit and adjusted profile probes",
						"(λz:D. O(&1, z, i)) = profile_probe(S, I(i), &0, G(&1, i)) ∧ "+
							"(λz:D. Gd(τ, n, z, i)) = profile_probe(S, I(i), &0, R(τ, n, i))",
						ByArith(probes, averages))
					arg.Do(By(
						price,
						identify,
						At(
							tensor_window.WindowDefectDef,
							S,
							arg.Term("profile_probe(S, I(i), &0, G(&1, i))"),
							arg.Term("profile_probe(S, I(i), &0, R(τ, n, i))"))))
				}))
			bound := arg.Have(
				"Each defect capacity costs at most one step times the common mass bound",
				Statement{
					Binders:    "∀i:num.",
					Hypotheses: []string{"i < 2 * k + (2 * k - 1)"},
					Conclusion: "capacity_integral(I(i), λξ:(num → real). max(G(&1, i, ξ) - R(τ, n, i, ξ), &0)) ≤ " +
						"τ * C",
				},
				By(capacity, division, pointwise))
			finite := arg.Have(
				"There are finitely many slots",
				"finite({i:num | i < 2 * k + (2 * k - 1)})",
				By(At(num_segment.FiniteBelowStrict, arg.Term("2 * k + (2 * k - 1)"))))
			sum := arg.Have(
				"Add the limiting defect equalities over all slots",
				"ultra_equal(S.filter, "+
					"    λz:D. "+
					"        Σ_{i<2 * k + (2 * k - 1)} probe_defect(window_field(S, z), window_price(S, z), O(&1, z, i), Gd(τ, n, z, i)), "+
					"    λz:D. "+
					"        Σ_{i<2 * k + (2 * k - 1)} capacity_integral(I(i), λξ:(num → real). max(G(&1, i, ξ) - R(τ, n, i, ξ), &0)))",
				BySets(
					ultra,
					finite,
					defects,
					At(
						probe_limit.UltraEqualFiniteSum,
						arg.Term("S.filter"),
						arg.Term("{i:num | i < 2 * k + (2 * k - 1)}"),
						arg.Term(
							"λi:num. λz:D. probe_defect(window_field(S, z), window_price(S, z), O(&1, z, i), Gd(τ, n, z, i))"),
						arg.Term(
							"λi:num. λz:D. capacity_integral(I(i), λξ:(num → real). max(G(&1, i, ξ) - R(τ, n, i, ξ), &0))"))))
			total := arg.Have(
				"Sum the uniform bound",
				"Σ_{i<2 * k + (2 * k - 1)} capacity_integral(I(i), λξ:(num → real). max(G(&1, i, ξ) - R(τ, n, i, ξ), &0)) ≤ "+
					"Σ_{i<2 * k + (2 * k - 1)} τ * C",
				BySets(
					finite,
					bound,
					At(
						real_sum.Monotone,
						arg.Term("{i:num | i < 2 * k + (2 * k - 1)}"),
						arg.Term("λi:num. capacity_integral(I(i), λξ:(num → real). max(G(&1, i, ξ) - R(τ, n, i, ξ), &0))"),
						arg.Term("λi:num. τ * C"))))
			budget := arg.Have(
				"The total capacity uses less than a quarter of the tolerance",
				"Σ_{i<2 * k + (2 * k - 1)} capacity_integral(I(i), λξ:(num → real). max(G(&1, i, ξ) - R(τ, n, i, ξ), &0)) ≤ "+
					"&(2 * k + (2 * k - 1)) * (τ * C)",
				ByArith(total, At(real_sum.ConstBelow, arg.Term("2 * k + (2 * k - 1)"), arg.Term("τ * C"))))
			equality := arg.Unfolded(sum, probe_limit.UltraEqualDef)
			close := arg.Have(
				"Allow another quarter in the limiting equality",
				"{z:D | "+
					"    |Σ_{i<2 * k + (2 * k - 1)} probe_defect(window_field(S, z), window_price(S, z), O(&1, z, i), Gd(τ, n, z, i)) - "+
					"        Σ_{i<2 * k + (2 * k - 1)} capacity_integral(I(i), λξ:(num → real). max(G(&1, i, ξ) - R(τ, n, i, ξ), &0))| < "+
					"    ε / &4} ∈ "+
					"S.filter",
				ByArith(At(equality, arg.Term("ε / &4")), tolerance))
			estimate := arg.Have(
				"The sum of defects then uses less than half the tolerance",
				Statement{
					Binders: "∀z:D.",
					Hypotheses: []string{
						"|Σ_{i<2 * k + (2 * k - 1)} probe_defect(window_field(S, z), window_price(S, z), O(&1, z, i), Gd(τ, n, z, i)) - " +
							"    Σ_{i<2 * k + (2 * k - 1)} capacity_integral(I(i), λξ:(num → real). max(G(&1, i, ξ) - R(τ, n, i, ξ), &0))| < " +
							"ε / &4",
					},
					Conclusion: "Σ_{i<2 * k + (2 * k - 1)} probe_defect(window_field(S, z), window_price(S, z), O(&1, z, i), Gd(τ, n, z, i)) < " +
						"ε / &2",
				},
				ByArith(tolerance, division, budget))
			arg.Show(
				"Use this subdivision and the large set on which its defect is small",
				By(
					division,
					ultra,
					close,
					estimate,
					ultrafilter.UltraSuperset.At(
						arg.TermAs[Set[Set[D]]]("S.filter"),
						arg.TermAs[Set[D]](
							"{z:D | "+
								"    |Σ_{i<2 * k + (2 * k - 1)} probe_defect(window_field(S, z), window_price(S, z), O(&1, z, i), Gd(τ, n, z, i)) - "+
								"        Σ_{i<2 * k + (2 * k - 1)} capacity_integral(I(i), λξ:(num → real). max(G(&1, i, ξ) - R(τ, n, i, ξ), &0))| < "+
								"    ε / &4}"),
						arg.TermAs[Set[D]](
							"{z:D | "+
								"    Σ_{i<2 * k + (2 * k - 1)} probe_defect(window_field(S, z), window_price(S, z), O(&1, z, i), Gd(τ, n, z, i)) < "+
								"    ε / &2}"))))
		})
	}),
})}

// InterpolationReadings — the lists of the ray's probes at the
// parameters 0, 1 and 1 / a, the adjusted envelope's list and the list of all
// samples are each read, with their arguments, on a large set of indices:
// every probe is a profile probe on the sector of its slot, and the readings
// of a list are imposed on all its slots together.
var InterpolationReadings = interpolationReadingsThm{family.Add(registry.ProofEntry{
	Name: "InterpolationReadings",
	Key:  "prop_3353e85fdff51c57",
	Reading: "S is an ultra window system and the local limit system at the scale κ " +
		"/ b; O lists the probes of the ray G, Gd those of its adjusted envelope, Ga " +
		"the adjusted list at the step τ and the sample count n, and Pa the (2k + (2k − " +
		"1)) · n sample probes with fa their repeated arguments. Every slot has a limit " +
		"argument in the fresh context K, and the profile data are those of RayProfiles.",
	Build: family.Theorem(Statement{
		Binders: "∀S:window_system(D). " +
			"∀K:(D → cone_context(rational_function(complex))). " +
			"∀k:num. " +
			"∀I:(num → prod(real, real)). " +
			"∀O:(real → D → num → cone_probe(rational_function(complex))). " +
			"∀f:(D → num → (num → num) → num). " +
			"∀a:real. " +
			"∀Ga:(D → num → cone_probe(rational_function(complex))). " +
			"∀n:num. " +
			"∀Pa:(D → num → cone_probe(rational_function(complex))). " +
			"∀fa:(D → num → (num → num) → num). " +
			"∀I₁ I₂:prod(real, real). " +
			"∀Gd:(real → num → D → num → cone_probe(rational_function(complex))). " +
			"∀τ:real. " +
			"∀Rp:(num → num → (num → real) → real). " +
			"∀V:((num → real) → real). " +
			"∀s:num. " +
			"∀g:real. " +
			"∀Dp:((num → real) → real). " +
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
			"ultra_window(S)",
			"Ga = Gd(τ, n)",
			"Pa = λz:D. λj:num. profile_probe(S, I(div(j, n)), &0, Rp(div(j, n), rem(j, n)), z)",
			"fa = λz:D. λj:num. f(z, div(j, n))",
			"Dp = conv_density_profile(b, conv_envelope(g, s, σ))",
			"P = conv_residual(Q, V)",
			"Q = conv_output_envelope(b, g, s, m, ρ, h, σ)",
			"V = conv_rectangle(b, h, J, l, u)",
			"B = conv_strip(k, I₁, I₂, b, h, l, u, η)",
			"Rp = conv_sample_ramp(a, G, τ)",
			"I = conv_slot_sector(k, I₁, I₂)",
			"σ = conv_scores(g, ρ, m)",
			"O = conv_profile_probe(S, I, G)",
			"Gd = " +
				"λτ:real. λn:num. λz:D. λi:num. " +
				"    profile_probe(S, I(i), &0, conv_adjusted_envelope(a, G, τ, n, i), z)",
			"G = conv_ramp(k, Dp, B, V, P)",
			"&0 < a",
			"a ≤ &1",
			"&0 < τ",
			"0 < n",
			"0 < b",
			"local_limit_system(H, p, κ / &b, S)",
			"conv_grid(h, g, ρ, m, s)",
			"two_sectors(I₁, I₂)",
			"sector_within(J, conv_hull(I₁, I₂))",
			"&0 < h",
			"&0 < l",
			"probe_limit_context(S.filter, window_field(S), window_valuation(S), K)",
			"∀j:num. " +
				"    j < 2 * k + (2 * k - 1) ⇒ " +
				"    probe_limit_argument(S.filter, K, window_group(S), λz:D. I(j), λz:D. f(z, j))",
		},
		Conclusion: "probe_limit_context(S.filter, window_field(S), window_valuation(S), K) ∧ " +
			"{z:D | " +
			"    ∀j:num. " +
			"        j < 2 * k + (2 * k - 1) ⇒ " +
			"        probe_on(window_field(S, z), " +
			"            window_valuation(S, z), " +
			"            window_group(S, z), " +
			"            I(j), " +
			"            O(&0, z, j)) ∧ " +
			"        probe_argument(K(z), window_group(S, z), I(j), f(z, j))} ∈ " +
			"S.filter ∧ " +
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
			"        j < 2 * k + (2 * k - 1) ⇒ " +
			"        probe_on(window_field(S, z), " +
			"            window_valuation(S, z), " +
			"            window_group(S, z), " +
			"            I(j), " +
			"            O(&1 / a, z, j)) ∧ " +
			"        probe_argument(K(z), window_group(S, z), I(j), f(z, j))} ∈ " +
			"S.filter ∧ " +
			"{z:D | " +
			"    ∀j:num. " +
			"        j < 2 * k + (2 * k - 1) ⇒ " +
			"        probe_on(window_field(S, z), " +
			"            window_valuation(S, z), " +
			"            window_group(S, z), " +
			"            I(j), " +
			"            Ga(z, j)) ∧ " +
			"        probe_argument(K(z), window_group(S, z), I(j), f(z, j))} ∈ " +
			"S.filter ∧ " +
			"{z:D | " +
			"    ∀j:num. " +
			"        j < (2 * k + (2 * k - 1)) * n ⇒ " +
			"        probe_on(window_field(S, z), " +
			"            window_valuation(S, z), " +
			"            window_group(S, z), " +
			"            I(div(j, n)), " +
			"            Pa(z, j)) ∧ " +
			"        probe_argument(K(z), window_group(S, z), I(div(j, n)), fa(z, j))} ∈ " +
			"S.filter",
	}, func(
		arg *Argument,
		S *Expr[WindowSystem[D]],
		K *Arrow[D, ConeContext[blockScalar]],
		k *Expr[Nat],
		I *Arrow[Nat, Prod[Real, Real]],
		O *Arrow[Real, Fun[D, Fun[Nat, ConeProbe[blockScalar]]]],
		f *Arrow[D, Fun[Nat, Fun[Fun[Nat, Nat], Nat]]],
		a *Expr[Real],
		Ga *Arrow[D, Fun[Nat, ConeProbe[blockScalar]]],
		n *Expr[Nat],
		Pa *Arrow[D, Fun[Nat, ConeProbe[blockScalar]]],
		fa *Arrow[D, Fun[Nat, Fun[Fun[Nat, Nat], Nat]]],
		I1, I2 *Expr[Prod[Real, Real]],
		Gd *Arrow[Real, Fun[Nat, Fun[D, Fun[Nat, ConeProbe[blockScalar]]]]],
		τ *Expr[Real],
		Rp *Arrow[Nat, Fun[Nat, Fun[Fun[Nat, Real], Real]]],
		V *Arrow[Fun[Nat, Real], Real],
		s *Expr[Nat],
		g *Expr[Real],
		Dp *Arrow[Fun[Nat, Real], Real],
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
		window, averaged, samples, repeated, density, residual, outputDef, rect, stripDef, rampsDef, slotSectors, scores, probesDef, averages, ramp, chord, weight, step, count, scale, local, grid, sectorsOf, hullWithin, height, start, limitContext, arguments Fact,
	) {
		ultraParts := arg.Conjuncts(
			arg.Unfolded(window, UltraWindowDef),
			"The filter is an ultrafilter",
			"The window system is a probe limit system")
		ultra, system := ultraParts[0], ultraParts[1]
		probes := arg.Unfolded(probesDef, ConvProfileProbeDef)
		family := arg.Have(
			"The ray has nonnegative admissible profiles",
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
				At(
					RayProfiles,
					k,
					I,
					G,
					I1,
					I2,
					V,
					s,
					g,
					Dp,
					b,
					P,
					Q,
					σ,
					h,
					m,
					ρ,
					J,
					l,
					u,
					B,
					η)))
		sampled := arg.Have(
			"The truncated ramps are admissible",
			Statement{
				Binders:    "∀j:num.",
				Hypotheses: []string{"j < 2 * k + (2 * k - 1)"},
				Conclusion: "fst(I(j)) < snd(I(j)) ∧ (∀r:num. r < n ⇒ momentum_profile(I(j), &0, Rp(j, r)))",
			},
			By(family, rampsDef, chord, step, At(SampleProfiles, k, I, n, Rp, a, G, τ)))
		adjusted := arg.Let("R", arg.Term("conv_adjusted_envelope(a, G)"))
		averagesOn := arg.Have(
			"The adjusted envelope gives admissible profiles",
			Statement{
				Binders:    "∀τ:real. ∀n i:num.",
				Hypotheses: []string{"&0 < τ", "0 < n", "i < 2 * k + (2 * k - 1)"},
				Conclusion: "momentum_profile(I(i), &0, R(τ, n, i))",
			},
			By(family, adjusted, weight, chord, At(AverageProfiles, k, I, G, a)))
		rayLists := arg.Have(
			"Read all probes at each fixed parameter",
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
				legalRay := arg.Have(
					"Match each ray probe to its argument",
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
						valid := arg.Have(
							"Read the sector and the corresponding profile",
							"fst(I(j)) < snd(I(j)) ∧ momentum_profile(I(j), &0, G(t, j))",
							By(At(family, arg.Term("j")), slot, parameter))
						probe := arg.Have(
							"A profile on the sector defines a probe",
							"window_probe_on(S, I(j), profile_probe(S, I(j), &0, G(t, j)))",
							By(
								local,
								valid,
								At(
									momentum_profile.ProfileProbeOn,
									H,
									p,
									arg.Term("κ / &b"),
									S,
									arg.Term("I(j)"),
									arg.Term("&0"),
									arg.Term("G(t, j)"))))
						identified := arg.Have(
							"Identify this probe in the list",
							"window_probe_on(S, I(j), λz:D. O(t, z, j))",
							ByArith(probe, probes))
						arg.Do(By(identified, arguments, slot, tensor_window.WindowProbeOnDef))
					}))
				together := arg.Have(
					"Impose the conditions at all slots simultaneously",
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
						limitContext,
						system,
						legalRay,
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
					"Retain only probe and argument conditions",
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
		adjustedList := arg.Have(
			"Read the adjusted envelope in the original slots",
			"{z:D | "+
				"    ∀j:num. "+
				"        j < 2 * k + (2 * k - 1) ⇒ "+
				"        probe_on(window_field(S, z), "+
				"            window_valuation(S, z), "+
				"            window_group(S, z), "+
				"            I(j), "+
				"            Ga(z, j)) ∧ "+
				"        probe_argument(K(z), window_group(S, z), I(j), f(z, j))} ∈ "+
				"S.filter",
			Derive(func(arg *Argument) {
				legalEnvelope := arg.Have(
					"Pair each adjusted profile with its original argument",
					Statement{
						Binders:    "∀j:num.",
						Hypotheses: []string{"j < 2 * k + (2 * k - 1)"},
						Conclusion: "probe_limit_on(S.filter, " +
							"    window_field(S), " +
							"    window_valuation(S), " +
							"    window_group(S), " +
							"    λz:D. I(j), " +
							"    λz:D. Ga(z, j)) ∧ " +
							"probe_limit_argument(S.filter, K, window_group(S), λz:D. I(j), λz:D. f(z, j))",
					},
					Derive(func(arg *Argument) {
						arg.Fix("j")
						slot := arg.Assume()
						valid := arg.Have(
							"Read the profile on its sector",
							"fst(I(j)) < snd(I(j)) ∧ momentum_profile(I(j), &0, R(τ, n, j))",
							By(At(family, arg.Term("j")), averagesOn, step, count, slot))
						probe := arg.Have(
							"Take the associated profile probe",
							"window_probe_on(S, I(j), profile_probe(S, I(j), &0, R(τ, n, j)))",
							By(
								local,
								valid,
								At(
									momentum_profile.ProfileProbeOn,
									H,
									p,
									arg.Term("κ / &b"),
									S,
									arg.Term("I(j)"),
									arg.Term("&0"),
									arg.Term("R(τ, n, j)"))))
						identified := arg.Have(
							"Identify it in the adjusted list",
							"window_probe_on(S, I(j), λz:D. Ga(z, j))",
							ByArith(probe, averaged, averages))
						arg.Do(By(identified, arguments, slot, tensor_window.WindowProbeOnDef))
					}))
				together := arg.Have(
					"Impose the conditions at all slots simultaneously",
					"{z:D | "+
						"    tensor_functional(window_field(S, z), window_valuation(S, z), window_price(S, z)) ∧ "+
						"    cone_context_on(window_field(S, z), window_valuation(S, z), K(z)) ∧ "+
						"    (∀j:num. "+
						"        j < 2 * k + (2 * k - 1) ⇒ "+
						"        probe_on(window_field(S, z), "+
						"            window_valuation(S, z), "+
						"            window_group(S, z), "+
						"            I(j), "+
						"            Ga(z, j)) ∧ "+
						"        probe_argument(K(z), window_group(S, z), I(j), f(z, j)))} ∈ "+
						"S.filter",
					By(
						limitContext,
						system,
						legalEnvelope,
						At(
							probe_limit.ProbeLimitReadingsTogether,
							arg.Term("S.filter"),
							arg.Term("window_field(S)"),
							arg.Term("window_valuation(S)"),
							arg.Term("window_price(S)"),
							K,
							Ga,
							f,
							arg.Term("λz:D. λj:num. window_group(S, z)"),
							arg.Term("λz:D. λj:num. I(j)"),
							arg.Term("2 * k + (2 * k - 1)"))))
				arg.Show(
					"Keep the probe and argument conditions",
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
									"            Ga(z, j)) ∧ "+
									"        probe_argument(K(z), window_group(S, z), I(j), f(z, j)))}"),
							arg.TermAs[Set[D]](
								"{z:D | "+
									"    ∀j:num. "+
									"        j < 2 * k + (2 * k - 1) ⇒ "+
									"        probe_on(window_field(S, z), "+
									"            window_valuation(S, z), "+
									"            window_group(S, z), "+
									"            I(j), "+
									"            Ga(z, j)) ∧ "+
									"        probe_argument(K(z), window_group(S, z), I(j), f(z, j))}"))))
			}))
		sampledList := arg.Have(
			"Read all sampled ramps with their repeated arguments",
			"{z:D | "+
				"    ∀j:num. "+
				"        j < (2 * k + (2 * k - 1)) * n ⇒ "+
				"        probe_on(window_field(S, z), "+
				"            window_valuation(S, z), "+
				"            window_group(S, z), "+
				"            I(div(j, n)), "+
				"            Pa(z, j)) ∧ "+
				"        probe_argument(K(z), window_group(S, z), I(div(j, n)), fa(z, j))} ∈ "+
				"S.filter",
			Derive(func(arg *Argument) {
				legalRamps := arg.Have(
					"Pair each ramp with the argument of its original slot",
					Statement{
						Binders:    "∀j:num.",
						Hypotheses: []string{"j < (2 * k + (2 * k - 1)) * n"},
						Conclusion: "probe_limit_on(S.filter, " +
							"    window_field(S), " +
							"    window_valuation(S), " +
							"    window_group(S), " +
							"    λz:D. I(div(j, n)), " +
							"    λz:D. Pa(z, j)) ∧ " +
							"probe_limit_argument(S.filter, K, window_group(S), λz:D. I(div(j, n)), λz:D. fa(z, j))",
					},
					Derive(func(arg *Argument) {
						arg.Fix("j")
						slot := arg.Assume()
						positions := arg.Have(
							"Decode the slot and the sample",
							"div(j, n) < 2 * k + (2 * k - 1) ∧ rem(j, n) < n",
							ByArith(
								slot,
								count,
								At(nat_div_mod.LessEqRightDivEq, n, arg.Term("j"), arg.Term("2 * k + (2 * k - 1)")),
								At(nat_div_mod.Division, arg.Term("j"), n)))
						valid := arg.Have(
							"Select the ramp profile on that sector",
							"fst(I(div(j, n))) < snd(I(div(j, n))) ∧ "+
								"momentum_profile(I(div(j, n)), &0, Rp(div(j, n), rem(j, n)))",
							By(At(sampled, arg.Term("div(j, n)")), positions))
						probe := arg.Have(
							"Convert the ramp to a window probe",
							"window_probe_on(S, I(div(j, n)), profile_probe(S, I(div(j, n)), &0, Rp(div(j, n), rem(j, n))))",
							By(
								local,
								valid,
								At(
									momentum_profile.ProfileProbeOn,
									H,
									p,
									arg.Term("κ / &b"),
									S,
									arg.Term("I(div(j, n))"),
									arg.Term("&0"),
									arg.Term("Rp(div(j, n), rem(j, n))"))))
						identified := arg.Have(
							"Identify the corresponding sampled entry",
							"window_probe_on(S, I(div(j, n)), λz:D. Pa(z, j))",
							ByArith(probe, samples))
						arg.Do(ByArith(
							identified,
							At(arguments, arg.Term("div(j, n)")),
							positions,
							repeated,
							tensor_window.WindowProbeOnDef))
					}))
				together := arg.Have(
					"Read the expanded list simultaneously",
					"{z:D | "+
						"    tensor_functional(window_field(S, z), window_valuation(S, z), window_price(S, z)) ∧ "+
						"    cone_context_on(window_field(S, z), window_valuation(S, z), K(z)) ∧ "+
						"    (∀j:num. "+
						"        j < (2 * k + (2 * k - 1)) * n ⇒ "+
						"        probe_on(window_field(S, z), "+
						"            window_valuation(S, z), "+
						"            window_group(S, z), "+
						"            I(div(j, n)), "+
						"            Pa(z, j)) ∧ "+
						"        probe_argument(K(z), window_group(S, z), I(div(j, n)), fa(z, j)))} ∈ "+
						"S.filter",
					By(
						limitContext,
						system,
						legalRamps,
						At(
							probe_limit.ProbeLimitReadingsTogether,
							arg.Term("S.filter"),
							arg.Term("window_field(S)"),
							arg.Term("window_valuation(S)"),
							arg.Term("window_price(S)"),
							K,
							Pa,
							fa,
							arg.Term("λz:D. λj:num. window_group(S, z)"),
							arg.Term("λz:D. λj:num. I(div(j, n))"),
							arg.Term("(2 * k + (2 * k - 1)) * n"))))
				arg.Show(
					"Retain the ramp readings and repeated arguments",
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
									"        j < (2 * k + (2 * k - 1)) * n ⇒ "+
									"        probe_on(window_field(S, z), "+
									"            window_valuation(S, z), "+
									"            window_group(S, z), "+
									"            I(div(j, n)), "+
									"            Pa(z, j)) ∧ "+
									"        probe_argument(K(z), window_group(S, z), I(div(j, n)), fa(z, j)))}"),
							arg.TermAs[Set[D]](
								"{z:D | "+
									"    ∀j:num. "+
									"        j < (2 * k + (2 * k - 1)) * n ⇒ "+
									"        probe_on(window_field(S, z), "+
									"            window_valuation(S, z), "+
									"            window_group(S, z), "+
									"            I(div(j, n)), "+
									"            Pa(z, j)) ∧ "+
									"        probe_argument(K(z), window_group(S, z), I(div(j, n)), fa(z, j))}"))))
			}))
		parameters := arg.Have(
			"The origin and both positive parameters lie on the ray",
			"&0 ≤ &1 / a ∧ &0 ≤ &1 ∧ &0 ≤ &0",
			ByArith(chord))
		arg.Show(
			"Keep the simultaneous readings for the endpoints, ramps and adjusted list",
			By(limitContext, rayLists, parameters, sampledList, adjustedList))
	}),
})}
