package convolution_window

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/algebraic_closure"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_places/number_field_places"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/valuation_tilt"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/ultrametric_log_abs"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_field"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_prime"
	"github.com/euc-ai/xugo/library/proofs/real/real_exp_log"
	"github.com/euc-ai/xugo/library/proofs/real/real_order_field"
	"github.com/euc-ai/xugo/library/proofs/real/real_sgn_abs"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/topology/ultrafilter"
	"github.com/euc-ai/xugo/library/proofs/vector/euclidean"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_probe"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_context"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/plane_sector"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/power_query"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/probe_lattice"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/probe_limit"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_functional"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_window"
	"github.com/euc-ai/xugo/library/registry"
)

// QueryEvent — along the filter of a local limit system with
// the multipliers of the levels, the gain of the convolution window is
// below the cost of its output queries plus the loss: on one large set of
// indices the block carries its window data, the levels of its multipliers,
// a root of p in its base, the price at the fixed scale, and the contexts of
// its input, output and ratio queries with seeds below a quarter of the loss;
// on the meet of this set with the density event and the event of the
// compensated block actions, the pointwise comparison gives the gain up to
// the loss.
var QueryEvent = queryEventThm{family.Add(registry.ProofEntry{
	Name: "QueryEvent",
	Key:  "prop_c1a74aace62be570",
	Reading: "The density event is the degree density of the lines at the index, and the " +
		"pointwise comparison is the gain of a block at an index where its window data, its levels, " +
		"the density and the compensated actions hold, both as the citer proves them; «admissible» " +
		"is what the restriction of a block at an index needs, and this member supplies it on a " +
		"large set from the axioms of the window system and the multipliers of the levels alone.",
	Build: family.Sections(Statement{
		Binders: "∀S:window_system(D). " +
			"∀U W:(num → D → rational_function(complex)). " +
			"∀I₁ I₂:prod(real, real). " +
			"∀k s m b:num. " +
			"∀h g ρ loss δ:real. " +
			"∀H:(site_tensor(complex, num → real) → real). " +
			"∀p:num. " +
			"∀κ:real.",
		Hypotheses: []string{
			"two_sectors(I₁, I₂)",
			"&0 < h",
			"0 < k",
			"conv_grid(h, g, ρ, m, s)",
			"nat_prime(p)",
			"&0 < loss",
			"0 < b",
			"local_limit_system(H, p, κ / &b, S)",
			"window_levels(S, U, W, conv_scores(g, ρ, m), b, h, m, ρ, s)",
			"{z:D | «densityEvent»(z)} ∈ S.filter",
			"∀z:D. «admissible»(z) ∧ «densityEvent»(z) ∧ «actions»(z) ⇒ «gain» ≤ «cost»(z) + loss",
		},
		Conclusion: "ultra_below(S.filter, λz:D. «gain», λz:D. «cost»(z) + loss)",
		Abbrev: Abbrev{
			// The output queries attached to the input list of the block, the
			// ratio query r, and the cost of the output queries on the input list.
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
			{Name: "cost", Text: "λz:D. " +
				"    probe_list_cost(window_field(S, z), " +
				"        window_price(S, z), " +
				"        conv_inputs(S, z, U, I₁, I₂, k, s, g), " +
				"        λr:num. conv_query(S, z, W, I₁, I₂, s, g, r), " +
				"        λr:num. λy:(num → num). conv_coeff(S.ring(z), k, div(r, s), y), " +
				"        conv_output_count(k, s))"},
			// The multidegree block of the block at the degrees d, backed at a level
			// and a radius, and the capacity of the input u on the line j.
			{Name: "block", Text: "λz:D. λn:num. λd:(num → num → num). " +
				"    multidegree_block(window_field(S, z), " +
				"        cone_copies(window_field(S, z), conv_inputs(S, z, U, I₁, I₂, k, s, g), n), " +
				"        λq:num. {c * conv_leg_count(k, s) + 2 * k + 3 * q + 1 | c:num | c < n}, " +
				"        λq:num. d(div(q, s + 1), rem(q, s + 1)), " +
				"        conv_query_count(k, s))"},
			{Name: "backed", Text: "λz:D. λn:num. λd:(num → num → num). λl:num. λr:real. " +
				"    cone_backed(window_field(S, z), cone_truncate(window_field(S, z), l, «block»(z, n, d)), r)"},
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
			// The gain of the window.
			{Name: "mean", Text: "&k * (&1 - &binomial(2 * k, k) / &4 ^ k)"},
			{Name: "gain", Text: "&2 * " +
				"min(sector_width(I₁, {depth_site(&1)}), sector_width(I₂, {depth_site(&1)})) * " +
				"h * " +
				"«mean» * " +
				"Σ_{j<s} &(m + j) * " +
				"ρ * " +
				"(&1 / (&(m + j) * ρ) - &1 / (&(m + (j + 1)) * ρ))"},
			// The local data of an index: its window data and levels, the three
			// contexts, the ratio probes with the seed budget, and its price system.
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
				"        loss / &4) ∧ " +
				"    nf_host(S.base(z)) ∧ " +
				"    S.point(z) ∈ price_system(H, κ / &b, p) ∧ " +
				"    (∃π:complex. π ∈ S.base(z).carrier ∧ monoid_pow(complex_mul, &1, π, b) = &p)"},
			// The density event: every block near the rear value of the input list
			// has its degrees per copy within one of the capacities.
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
			// The event of the compensated block actions: the label tables of every
			// block cut above its degrees, with the isometric and compensated action
			// of the integral changes of the inputs.
			{Name: "changes", Text: "λz:D. λn:num. " +
				"    integral_changes(S.base(z), " +
				"        tensor_valuation_ring(S.base(z), fst(S.point(z)) ∩ S.base(z).carrier).carrier, " +
				"        S.variables(z), " +
				"        n)"},
			{Name: "action", Text: "λz:D. " +
				"λn:num. " +
				"λψ:((num → real) → (num → num) → num → num → num). " +
				"λf:(num → num → num → rational_function(complex)). " +
				"λv:(num → real). " +
				"λα:(num → num). " +
				"λγ:(num → num). " +
				"    module_sum(window_field(S, z).mul, " +
				"        window_field(S, z).one, " +
				"        {u:num | u < 2 * k}, " +
				"        λu:num. monomial_action(window_field(S, z), n, f(u), ψ(v, α, u), ψ(v, γ, u)))"},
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
				"                    «action»(z, n, ψ, f, conv_depth(g, j)))) ∧ " +
				"            (∀L:set(num). " +
				"                L ⊆ {j:num | j < s + 1} ⇒ " +
				"                site_compensated(window_field(S, z), " +
				"                    window_valuation(S, z), " +
				"                    conv_sites(k, s, g, r, I₁, I₂) ∖ {conv_depth(g, j) | j:num | j ∈ L}, " +
				"                    site_act(field_ring(window_field(S, z)), " +
				"                        {conv_depth(g, j) | j:num | j ∈ L}, " +
				"                        Q, " +
				"                        «action»(z, n, ψ, f), " +
				"                        «backed»(z, n, d, l, r)), " +
				"                    «backed»(z, n, d, l, r)) ∧ " +
				"                site_compensated(window_field(S, z), " +
				"                    window_valuation(S, z), " +
				"                    conv_sites(k, s, g, r, I₁, I₂) ∖ {conv_depth(g, j) | j:num | j ∈ L}, " +
				"                    «backed»(z, n, d, l, r), " +
				"                    site_act(field_ring(window_field(S, z)), " +
				"                        {conv_depth(g, j) | j:num | j ∈ L}, " +
				"                        Q, " +
				"                        «action»(z, n, ψ, f), " +
				"                        «backed»(z, n, d, l, r)))))"},
			// The valuations of the multipliers at an index, the bound on the
			// modulus that pays for every seed, and the signs of the output
			// multipliers and of their quotients by the input multipliers.
			{Name: "inputValues", Text: "λz:D. ∀j:num. " +
				"    j < s + 1 ⇒ " +
				"    U(j, z) ∈ window_field(S, z).carrier ∧ " +
				"    U(j, z) ≠ window_field(S, z).zero ∧ " +
				"    window_valuation(S, z)(U(j, z)) = -(conv_scores(g, ρ, m, j) / (&2 * &b))"},
			{Name: "outputValues", Text: "λz:D. ∀j:num. " +
				"    j < s ⇒ " +
				"    W(j, z) ∈ window_field(S, z).carrier ∧ " +
				"    W(j, z) ≠ window_field(S, z).zero ∧ " +
				"    window_valuation(S, z)(W(j, z)) = -((conv_scores(g, ρ, m, j) - h * (&(m + j) * ρ)) / &b)"},
			{Name: "perProbe", Text: "loss / (&4 * (&conv_output_count(k, s) + &(2 * k * s)))"},
			{Name: "modulusBound", Text: "λz:D. " +
				"    window_valuation(S, z)(S.modulus(z)) < " +
				"    -(Σ_{j<s} |power_send_bound(dist⟨2⟩(conv_depth(g, j), depth_site(&0)), «perProbe»)|)"},
			{Name: "quotients", Text: "λz:D. ∀j:num. " +
				"    j < s ⇒ " +
				"    W(j, z) ∈ window_field(S, z).carrier ∧ " +
				"    W(j, z) ≠ window_field(S, z).zero ∧ " +
				"    window_valuation(S, z)(W(j, z)) < &0 ∧ " +
				"    window_field(S, z).mul(W(j, z), window_field(S, z).inv(U(j, z))) ∈ " +
				"    window_field(S, z).carrier ∧ " +
				"    window_field(S, z).mul(W(j, z), window_field(S, z).inv(U(j, z))) ≠ " +
				"    window_field(S, z).zero ∧ " +
				"    window_valuation(S, z)(window_field(S, z).mul(W(j, z), window_field(S, z).inv(U(j, z)))) < " +
				"    &0"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		baseRoot := ctx.Lemma(Statement{
			Binders:    "∀p b:num.",
			Hypotheses: []string{"nat_prime(p)", "0 < b"},
			Conclusion: "∃E:field_ops(complex). ∃w:complex. " +
				"    nf_host(E) ∧ w ∈ E.carrier ∧ monoid_pow(complex_mul, &1, w, b) = complex_of_real(&p)",
		}, func(a *Argument, p *Expr[Nat], b *Expr[Nat], prime, positive Fact) {
			algebraic := a.Have(
				"The prime is an algebraic number",
				"complex_of_real(&p) ∈ algebraic_numbers",
				By(
					valuation_tilt.AlgebraicNumbersRing,
					At(complex_field.ComplexSubringNaturals, a.Term("algebraic_numbers"), p)))
			nonzero := a.Have(
				"Its image in the complex numbers is nonzero",
				"complex_of_real(&p) ≠ &0",
				ByArith(
					prime,
					At(nat_prime.PrimeAtLeastTwo, p),
					At(complex_field.OfRealInjective, a.Term("&p"), a.Term("&0"))))
			w, root := a.Obtain(
				"Take a root in the algebraic closure",
				"∃w:complex. w ∈ algebraic_numbers ∧ monoid_pow(complex_mul, &1, w, b) = complex_of_real(&p)",
				By(
					positive,
					algebraic,
					nonzero,
					valuation_tilt.AlgebraicNumbersField,
					valuation_tilt.AlgebraicNumbersAlgebraicallyClosed,
					At(
						algebraic_closure.NthRootInClosedField,
						a.Term("restrict_field(complex_field_ops, algebraic_numbers)"),
						a.Term("complex_of_real(&p)"),
						b),
					At(field.RestrictFieldDef, a.Term("complex_field_ops"), a.Term("algebraic_numbers"))))
			data := a.Conjuncts(
				root,
				"The root is algebraic",
				"Its power equals the prime")
			singleton := a.Have(
				"The singleton of this root consists of algebraic numbers",
				"{w} ⊆ algebraic_numbers",
				BySets(data[0]))
			E, extension := a.Obtain(
				"Enclose the singleton in a finite Galois extension",
				"∃E:field_ops(complex). nf_galois(E) ∧ {w} ⊆ E.carrier",
				By(singleton, valuation_tilt.AlgebraicNumbersGaloisHost, At(finite_set.FiniteSing, w)))
			host := a.Conjuncts(
				extension,
				"The extension is Galois",
				"It contains the root")
			a.Take(E)
			a.Take(w)
			a.Show(
				"Use this number field and the chosen root",
				BySets(host[0], host[1], data[1], At(number_field_places.NfGaloisDef, E)))
		})

		multipliers := ctx.Lemma(Statement{
			Binders: "∀S:window_system(D). " +
				"∀u:(num → D → rational_function(complex)). " +
				"∀f:(num → real). " +
				"∀n:num.",
			Hypotheses: []string{"ultra_on(S.filter)", "∀j:num. j < n ⇒ window_multiplier(S, u(j), f(j))"},
			Conclusion: "{z:D | " +
				"    ∀j:num. " +
				"        j < n ⇒ " +
				"        u(j, z) ∈ window_field(S, z).carrier ∧ " +
				"        u(j, z) ≠ window_field(S, z).zero ∧ " +
				"        window_valuation(S, z)(u(j, z)) = -f(j)} ∈ " +
				"S.filter",
		}, func(
			a *Argument,
			S *Expr[WindowSystem[D]],
			u *Arrow2[Nat, D, blockScalar],
			f *Arrow[Nat, Real],
			n *Expr[Nat],
			filter, available Fact,
		) {
			individual := a.Have(
				"Each multiplier realizes its prescribed valuation on a large set",
				Statement{
					Binders:    "∀j:num.",
					Hypotheses: []string{"j ∈ {j:num | j < n}"},
					Conclusion: "{z:D | " +
						"    u(j, z) ∈ window_field(S, z).carrier ∧ " +
						"    u(j, z) ≠ window_field(S, z).zero ∧ " +
						"    window_valuation(S, z)(u(j, z)) = -f(j)} ∈ " +
						"S.filter",
				},
				Derive(func(a *Argument) {
					j := a.Fix("j")
					member := a.Assume()
					included := a.Have(
						"The index belongs to the multiplier family",
						"j < n",
						ByArith(member))
					a.Show(
						"Use the multiplier at this index",
						By(
							included,
							At(available, j),
							At(tensor_window.WindowMultiplierDef, S, a.Term("u(j)"), a.Term("f(j)"))))
				}))
			meet := a.Have(
				"Intersect this finite family of large sets",
				"{z:D | "+
					"    ∀j:num. "+
					"        j ∈ {j:num | j < n} ⇒ "+
					"        z ∈ "+
					"        {z:D | "+
					"            u(j, z) ∈ window_field(S, z).carrier ∧ "+
					"            u(j, z) ≠ window_field(S, z).zero ∧ "+
					"            window_valuation(S, z)(u(j, z)) = -f(j)}} ∈ "+
					"S.filter",
				By(
					filter,
					individual,
					At(num_segment.FiniteBelowStrict, n),
					At(
						ultrafilter.UltraFiniteMeet,
						a.Term("S.filter"),
						a.Term("{j:num | j < n}"),
						a.Term(
							"λj:num. "+
								"    {z:D | "+
								"        u(j, z) ∈ window_field(S, z).carrier ∧ "+
								"        u(j, z) ≠ window_field(S, z).zero ∧ "+
								"        window_valuation(S, z)(u(j, z)) = -f(j)}"))))
			identity := a.Have(
				"Membership in the intersection is simultaneous realization",
				"{z:D | "+
					"    ∀j:num. "+
					"        j ∈ {j:num | j < n} ⇒ "+
					"        z ∈ "+
					"        {z:D | "+
					"            u(j, z) ∈ window_field(S, z).carrier ∧ "+
					"            u(j, z) ≠ window_field(S, z).zero ∧ "+
					"            window_valuation(S, z)(u(j, z)) = -f(j)}} = "+
					"{z:D | "+
					"    ∀j:num. "+
					"        j < n ⇒ "+
					"        u(j, z) ∈ window_field(S, z).carrier ∧ "+
					"        u(j, z) ≠ window_field(S, z).zero ∧ "+
					"        window_valuation(S, z)(u(j, z)) = -f(j)}",
				BySets())
			a.Show(
				"Read the common event",
				By(meet, identity))
		})

		intersection := ctx.Lemma(Statement{
			Binders: "∀T:set(set(D)). ∀A B C D E F G H Z:(D → bool).",
			Hypotheses: []string{
				"ultra_on(T)",
				"{z:D | A(z)} ∈ T",
				"{z:D | B(z)} ∈ T",
				"{z:D | C(z)} ∈ T",
				"{z:D | D(z)} ∈ T",
				"{z:D | E(z)} ∈ T",
				"{z:D | F(z)} ∈ T",
				"{z:D | G(z)} ∈ T",
				"{z:D | H(z)} ∈ T",
				"∀z:D. A(z) ∧ B(z) ∧ C(z) ∧ D(z) ∧ E(z) ∧ F(z) ∧ G(z) ∧ H(z) ⇒ Z(z)",
			},
			Conclusion: "{z:D | Z(z)} ∈ T",
		}, func(
			a *Argument,
			T *Expr[Set[Set[D]]],
			A *Expr[Set[D]],
			B *Expr[Set[D]],
			C *Expr[Set[D]],
			D *Expr[Set[D]],
			E *Expr[Set[D]],
			F *Expr[Set[D]],
			G *Expr[Set[D]],
			H *Expr[Set[D]],
			Z *Expr[Set[D]],
			filter, functional, group, ring, point, contains, input, output, modulus, combine Fact,
		) {
			firstThree := a.Have(
				"Impose the functional, group and local ring conditions together",
				"{z:D | A(z) ∧ B(z) ∧ C(z)} ∈ T",
				By(
					filter,
					functional,
					group,
					ring,
					At(
						ultrafilter.UltraLargeOfThree,
						T,
						a.Term("{z:D | A(z)}"),
						a.Term("{z:D | B(z)}"),
						a.Term("{z:D | C(z)}"),
						a.Term("{z:D | A(z) ∧ B(z) ∧ C(z)}"))))
			nextThree := a.Have(
				"Fix the price point, the extension in the base and the input values together",
				"{z:D | D(z) ∧ E(z) ∧ F(z)} ∈ T",
				By(
					filter,
					point,
					contains,
					input,
					At(
						ultrafilter.UltraLargeOfThree,
						T,
						a.Term("{z:D | D(z)}"),
						a.Term("{z:D | E(z)}"),
						a.Term("{z:D | F(z)}"),
						a.Term("{z:D | D(z) ∧ E(z) ∧ F(z)}"))))
			lastTwo := a.Have(
				"Impose the output values with the modulus bound",
				"{z:D | G(z) ∧ H(z)} ∈ T",
				By(
					filter,
					output,
					modulus,
					At(
						ultrafilter.UltraLargeOfTwo,
						T,
						a.Term("{z:D | G(z)}"),
						a.Term("{z:D | H(z)}"),
						a.Term("{z:D | G(z) ∧ H(z)}"))))
			a.Show(
				"On the meet of the three events the local conclusion follows",
				By(
					filter,
					firstThree,
					nextThree,
					lastTwo,
					combine,
					At(
						ultrafilter.UltraLargeOfThree,
						T,
						a.Term("{z:D | A(z) ∧ B(z) ∧ C(z)}"),
						a.Term("{z:D | D(z) ∧ E(z) ∧ F(z)}"),
						a.Term("{z:D | G(z) ∧ H(z)}"),
						a.Term("{z:D | Z(z)}"))))
		})

		negativeRatio := ctx.Lemma(Statement{
			Binders: "∀S:window_system(D). " +
				"∀z:D. " +
				"∀U W:(num → D → rational_function(complex)). " +
				"∀k s m b:num. " +
				"∀h g ρ:real.",
			Hypotheses: []string{
				"tensor_functional(window_field(S, z), window_valuation(S, z), window_price(S, z))",
				"block_levels(S, z, U, W, k, s, m, g, ρ, h, b)",
				"0 < k",
				"0 < b",
				"0 < m",
				"&0 < h",
				"&2 * h < g",
				"&0 < ρ",
			},
			Conclusion: "«quotients»(z)",
		}, func(
			a *Argument,
			S *Expr[WindowSystem[D]],
			z *Expr[D],
			U, W *Arrow2[Nat, D, blockScalar],
			k, s, m, b *Expr[Nat],
			h, g, ρ *Expr[Real],
			functional, levels, kPos, dilation, start, height, spacing, pitch Fact,
		) {
			data := a.Conjuncts(
				a.Unfolded(levels, BlockLevelsDef),
				"Every input multiplier is a nonzero scalar of negative valuation",
				"The input valuations are the scores over 2b",
				"Every output multiplier is a nonzero scalar at its prescribed valuation")
			inputs, inputValues, outputs := data[0], data[1], data[2]
			j := a.Fix("j")
			interior := a.Assume()
			valuation := a.Have(
				"The tensor valuation is ultrametric",
				"ultrametric_log_abs(window_field(S, z), window_valuation(S, z))",
				By(tensor_functional.TensorFunctionalValuation.Read(functional)))
			fieldOn := a.Have(
				"It is defined on a field",
				"field_on(window_field(S, z))",
				By(
					valuation,
					At(
						ultrametric_log_abs.UltrametricLogAbs,
						a.Term("window_field(S, z)"),
						a.Term("window_valuation(S, z)"))))
			included := a.Have(
				"Interior bands precede the guard",
				"j < s + 1",
				ByArith(interior))
			input := a.Have(
				"Read the input valuation in this band",
				"U(j, z) ∈ window_field(S, z).carrier ∧ "+
					"U(j, z) ≠ window_field(S, z).zero ∧ "+
					"window_valuation(S, z)(U(j, z)) = -(&(j + 1) * &(2 * m + j) * g * ρ / &2 / (&2 * &b))",
				ByArith(included, kPos, At(inputs, a.Term("0"), j), At(inputValues, j)))
			output := a.Have(
				"Read the output valuation at the same index",
				"W(j, z) ∈ window_field(S, z).carrier ∧ "+
					"W(j, z) ≠ window_field(S, z).zero ∧ "+
					"window_valuation(S, z)(W(j, z)) = "+
					"-((&(j + 1) * &(2 * m + j) * g * ρ / &2 - h * (&(m + j) * ρ)) / &b)",
				By(interior, At(outputs, j)))
			inverse := a.Have(
				"Inverting the input negates its valuation",
				"window_field(S, z).inv(U(j, z)) ∈ window_field(S, z).carrier ∧ "+
					"window_field(S, z).inv(U(j, z)) ≠ window_field(S, z).zero ∧ "+
					"window_valuation(S, z)(window_field(S, z).inv(U(j, z))) = -window_valuation(S, z)(U(j, z))",
				By(
					input,
					At(field.InvIn.Read(fieldOn), a.Term("U(j, z)")),
					At(field.InvEqZeroOn.Read(fieldOn), a.Term("U(j, z)")),
					At(ultrametric_log_abs.LogAbsInverse.Read(valuation), a.Term("U(j, z)"))))
			quotient := a.Have(
				"The quotient valuation is the difference",
				"window_field(S, z).mul(W(j, z), window_field(S, z).inv(U(j, z))) ∈ window_field(S, z).carrier ∧ "+
					"window_field(S, z).mul(W(j, z), window_field(S, z).inv(U(j, z))) ≠ window_field(S, z).zero ∧ "+
					"window_valuation(S, z)(window_field(S, z).mul(W(j, z), window_field(S, z).inv(U(j, z)))) = "+
					"window_valuation(S, z)(W(j, z)) + window_valuation(S, z)(window_field(S, z).inv(U(j, z)))",
				By(
					output,
					inverse,
					At(field.MulEqZeroOn.Read(fieldOn), a.Term("W(j, z)"), a.Term("window_field(S, z).inv(U(j, z))")),
					At(
						comm_ring.MulIn.Read(field.RingOn.Read(fieldOn)),
						a.Term("W(j, z)"),
						a.Term("window_field(S, z).inv(U(j, z))")),
					At(
						ultrametric_log_abs.LogAbsProduct.Read(valuation),
						a.Term("W(j, z)"),
						a.Term("window_field(S, z).inv(U(j, z))"))))
			dominates := a.Have(
				"The intercept coefficient dominates twice the radius index",
				"&2 * &(m + j) ≤ &(j + 1) * &(2 * m + j)",
				Derive(func(a *Argument) {
					linear := a.Have(
						"Multiplication by the starting index does not decrease the band index",
						"&j ≤ &m * &j",
						ByArith(start))
					a.Show(
						"Expand the product",
						ByArith(linear, start))
				}))
			comparison := a.Have(
				"The output score strictly exceeds the positive input score",
				"&0 < &(j + 1) * &(2 * m + j) * g * ρ / &2 / (&2 * &b) ∧ "+
					"&(j + 1) * &(2 * m + j) * g * ρ / &2 / (&2 * &b) < "+
					"(&(j + 1) * &(2 * m + j) * g * ρ / &2 - h * (&(m + j) * ρ)) / &b",
				Derive(func(a *Argument) {
					slope := a.Have(
						"The slope step is positive",
						"&0 < g",
						ByArith(height, spacing))
					radius := a.Have(
						"So is the radius index",
						"&0 < &(m + j)",
						ByArith(start))
					positive := a.Have(
						"All factors of the intercept numerator are positive",
						"&0 < &(j + 1) * &(2 * m + j) * g * ρ",
						ByArith(slope, pitch, radius, spacing, height, dominates))
					margin := a.Have(
						"Use the strict gap between the slope step and twice the height",
						"&4 * h * &(m + j) < &2 * &(m + j) * g",
						ByArith(slope, pitch, radius, spacing, height, dominates))
					scale := a.Have(
						"Scale the coefficient comparison by the slope step",
						"&2 * &(m + j) * g ≤ &(j + 1) * &(2 * m + j) * g",
						ByArith(dominates, slope))
					strict := a.Have(
						"Multiply the strict comparison by the pitch",
						"&4 * h * &(m + j) * ρ < &(j + 1) * &(2 * m + j) * g * ρ",
						ByArith(slope, pitch, radius, spacing, height, dominates, margin, scale))
					a.Show(
						"Divide by the positive dilation",
						ByArith(strict, positive, dilation))
				}))
			a.Show(
				"Both valuations are strictly negative",
				ByArith(input, output, inverse, quotient, comparison))
		})

		zeroLift := ctx.Lemma(Statement{
			Binders: "∀S:window_system(D). ∀z:D.",
			Hypotheses: []string{
				"tensor_functional(window_field(S, z), window_valuation(S, z), window_price(S, z))",
				"power_lift_on(window_field(S, z), " +
					"    window_valuation(S, z), " +
					"    window_group(S, z), " +
					"    S.modulus(z), " +
					"    S.lift(z))",
			},
			Conclusion: "power_lift_on(window_field(S, z), " +
				"    window_valuation(S, z), " +
				"    window_group(S, z), " +
				"    S.modulus(z), " +
				"    λx:num. window_field(S, z).zero)",
		}, func(a *Argument, S *Expr[WindowSystem[D]], z *Expr[D], functional, lift Fact) {
			valuation := a.Have(
				"The valuation is ultrametric",
				"ultrametric_log_abs(window_field(S, z), window_valuation(S, z))",
				By(tensor_functional.TensorFunctionalValuation.Read(functional)))
			fieldOn := a.Have(
				"Use its underlying field",
				"field_on(window_field(S, z))",
				By(
					valuation,
					At(
						ultrametric_log_abs.UltrametricLogAbs,
						a.Term("window_field(S, z)"),
						a.Term("window_valuation(S, z)"))))
			zero := a.Have(
				"The zero lift takes values in the field",
				"window_field(S, z).zero ∈ window_field(S, z).carrier",
				By(comm_ring.ZeroIn.Read(field.RingOn.Read(fieldOn))))
			difference := a.Have(
				"All differences of its values vanish",
				"window_field(S, z).sub(window_field(S, z).zero, window_field(S, z).zero) = "+
					"window_field(S, z).zero",
				By(
					zero,
					At(
						comm_ring.SubEqZeroIffOn.Read(field.RingOn.Read(fieldOn)),
						a.Term("window_field(S, z).zero"),
						a.Term("window_field(S, z).zero"))))
			a.Show(
				"Use the modulus conditions of the given lift",
				By(
					lift,
					zero,
					difference,
					At(
						power_query.PowerLiftOnDef,
						a.Term("window_field(S, z)"),
						a.Term("window_valuation(S, z)"),
						a.Term("window_group(S, z)"),
						a.Term("S.modulus(z)"),
						a.Term("λx:num. window_field(S, z).zero")),
					At(
						power_query.PowerLiftOnDef,
						a.Term("window_field(S, z)"),
						a.Term("window_valuation(S, z)"),
						a.Term("window_group(S, z)"),
						a.Term("S.modulus(z)"),
						a.Term("S.lift(z)"))))
		})

		sendReciprocity := ctx.Lemma(Statement{
			Binders:    "∀d e v:real.",
			Hypotheses: []string{"&0 ≤ d", "&0 < e", "power_send_bound(d, e) < v"},
			Conclusion: "power_send_bound(d, v) < e",
		}, func(a *Argument, d *Expr[Real], e *Expr[Real], v *Expr[Real], distance, positive, bound Fact) {
			a.Cases(a.TermAs[Bool]("d = &0"))
			a.When(
				"At zero distance the send bound vanishes",
				func(a *Argument, vanishes Fact) {
					a.Show(
						"Use positivity of the tolerance",
						Simp(Fwd(power_query.PowerSendBoundDef)),
						ByArith(vanishes, positive))
				})
			a.Otherwise(
				"For positive distance interchange the exponential terms",
				func(a *Argument, nonzero Fact) {
					dPos := a.Have(
						"The distance is strictly positive",
						"&0 < d",
						ByArith(nonzero, distance))
					ratio := a.Have(
						"The scaled tolerance is positive",
						"&0 < e / d",
						ByArith(dPos, positive))
					complement := a.Have(
						"Its negative exponential is less than one",
						"&0 < &1 - exp(-(e / d))",
						ByArith(ratio, At(real_exp_log.ExpLessIff, a.Term("-(e / d)"), a.Term("&0")), real_exp_log.ExpZero))
					given := a.Have(
						"Write out the send bound at the tolerance",
						"-(d * log(&1 - exp(-(e / d)))) < v",
						ByArith(nonzero, bound, At(power_query.PowerSendBoundDef, d, e)))
					logarithm := a.Have(
						"Isolate the logarithm",
						"-(v / d) < log(&1 - exp(-(e / d)))",
						ByArith(
							dPos,
							given,
							At(real_order_field.LessThanDivMulLeft, a.Term("-log(&1 - exp(-(e / d)))"), v, d)))
					symmetric := a.Have(
						"Exponentiate and move the other exponential to the opposite side",
						"exp(-(e / d)) < &1 - exp(-(v / d))",
						ByArith(
							complement,
							logarithm,
							At(real_exp_log.ExpLog, a.Term("&1 - exp(-(e / d))")),
							At(real_exp_log.ExpLessIff, a.Term("-(v / d)"), a.Term("log(&1 - exp(-(e / d)))"))))
					domain := a.Have(
						"The complementary argument stays positive",
						"&0 < &1 - exp(-(v / d))",
						ByArith(symmetric, At(real_exp_log.ExpPositive, a.Term("-(e / d)"))))
					reverse := a.Have(
						"Take logarithms after the exchange",
						"-(e / d) < log(&1 - exp(-(v / d)))",
						ByArith(
							symmetric,
							domain,
							At(real_exp_log.ExpLog, a.Term("&1 - exp(-(v / d))")),
							At(real_exp_log.ExpLessIff, a.Term("-(e / d)"), a.Term("log(&1 - exp(-(v / d)))"))))
					scaled := a.Have(
						"Multiply by the distance",
						"-(d * log(&1 - exp(-(v / d)))) < e",
						ByArith(
							dPos,
							reverse,
							At(real_order_field.LessThanDivMulLeft, a.Term("-log(&1 - exp(-(v / d)))"), e, d)))
					a.Show(
						"Read the send bound in the reverse order",
						ByArith(nonzero, scaled, At(power_query.PowerSendBoundDef, d, v)))
				})
		})

		sendEstimate := ctx.Lemma(Statement{
			Binders: "∀s j:num. ∀g e v:real.",
			Hypotheses: []string{
				"&0 < e",
				"j < s",
				"Σ_{j<s} |power_send_bound(dist⟨2⟩(conv_depth(g, j), depth_site(&0)), e)| < v",
			},
			Conclusion: "power_send_bound(dist⟨2⟩(conv_depth(g, j), depth_site(&0)), v) < e",
		}, func(
			a *Argument,
			s *Expr[Nat],
			j *Expr[Nat],
			g *Expr[Real],
			e *Expr[Real],
			v *Expr[Real],
			positive, included, total Fact,
		) {
			index := a.Have(
				"The selected depth occurs in the sum",
				"j ∈ {j:num | j < s}",
				ByArith(included))
			termBound := a.Have(
				"The sum of absolute bounds dominates this term",
				"|power_send_bound(dist⟨2⟩(conv_depth(g, j), depth_site(&0)), e)| ≤ "+
					"Σ_{j<s} |power_send_bound(dist⟨2⟩(conv_depth(g, j), depth_site(&0)), e)|",
				ByArith(
					index,
					At(num_segment.FiniteBelowStrict, s),
					At(
						real_sum.TermBound,
						a.Term("{j:num | j < s}"),
						a.Term("λj:num. |power_send_bound(dist⟨2⟩(conv_depth(g, j), depth_site(&0)), e)|"),
						a.Term("Σ_{j<s} |power_send_bound(dist⟨2⟩(conv_depth(g, j), depth_site(&0)), e)|"),
						j),
					real_sgn_abs.AbsNonneg))
			enough := a.Have(
				"The selected send bound lies below the available valuation",
				"power_send_bound(dist⟨2⟩(conv_depth(g, j), depth_site(&0)), e) < v",
				ByArith(
					termBound,
					total,
					At(
						real_sgn_abs.AbsDominates,
						a.Term("power_send_bound(dist⟨2⟩(conv_depth(g, j), depth_site(&0)), e)"))))
			distance := a.Have(
				"The distance between the two depth sites is nonnegative",
				"&0 ≤ dist⟨2⟩(conv_depth(g, j), depth_site(&0))",
				Simp(Fwd(euclidean.VecDistDef)),
				By(euclidean.NormNonneg))
			a.Show(
				"Exchange the tolerance and valuation in the send bound",
				By(
					At(sendReciprocity, a.Term("dist⟨2⟩(conv_depth(g, j), depth_site(&0))"), e, v),
					distance,
					positive,
					enough))
		})

		outputBatch := ctx.Lemma(Statement{
			Binders: "∀S:window_system(D). " +
				"∀z:D. " +
				"∀U W:(num → D → rational_function(complex)). " +
				"∀I₁ I₂:prod(real, real). " +
				"∀k s:num. " +
				"∀g loss:real.",
			Hypotheses: []string{
				"window_block_on(S, z)",
				"0 < s",
				"0 < k",
				"&0 < loss",
				"two_sectors(I₁, I₂)",
				"«modulusBound»(z)",
				"«quotients»(z)",
			},
			Conclusion: "∀r:num. " +
				"    r < conv_output_count(k, s) ⇒ " +
				"    probe_on(window_field(S, z), " +
				"        window_valuation(S, z), " +
				"        window_group(S, z), " +
				"        conv_hull(I₁, I₂), " +
				"        conv_query(S, z, W, I₁, I₂, s, g, r)) ∧ " +
				"    probe_seed_value(window_field(S, z), " +
				"        window_price(S, z), " +
				"        conv_query(S, z, W, I₁, I₂, s, g, r)) ≤ " +
				"    «perProbe»",
		}, func(
			a *Argument,
			S *Expr[WindowSystem[D]],
			z *Expr[D],
			U, W *Arrow2[Nat, D, blockScalar],
			I1, I2 *Expr[Prod[Real, Real]],
			k, s *Expr[Nat],
			g, loss *Expr[Real],
			window, count, blocks, tolerance, sectors, modulus, negative Fact,
		) {
			local := a.Conjuncts(
				a.Unfolded(window, WindowBlockOnDef),
				"The price of the block is a tensor functional",
				"The ring of the block is a window ring",
				"The group of the block is finite",
				"The group of the block is abelian",
				"The lifts of the block lift its letters at the valuation")
			functional, finite, abelian, lift := local[0], local[2], local[3], local[4]
			geometry := a.Conjuncts(
				a.Unfolded(sectors, TwoSectorsDef),
				"The first sector is nondegenerate",
				"The second sector lies above the first",
				"The two sectors have the same width")
			zeroLifted := a.Simplified(GroupPremises(functional, lift, At(zeroLift, S, z)))
			a.Fix("r")
			included := a.Simplified(a.Assume(), Fwd(ConvOutputCountDef))
			index := a.Have(
				"The remainder indexes an interior band",
				"rem(r, s) < s",
				ByArith(count, included))
			multiplier := a.Have(
				"Use the output multiplier in this band",
				"W(rem(r, s), z) ∈ window_field(S, z).carrier ∧ "+
					"W(rem(r, s), z) ≠ window_field(S, z).zero ∧ "+
					"window_valuation(S, z)(W(rem(r, s), z)) < &0",
				By(At(negative, a.Term("rem(r, s)")), index))
			positive := a.Have(
				"The allowance per probe is positive",
				"&0 < «perProbe»",
				ByArith(count, blocks, tolerance))
			sector := a.Have(
				"The hull of the two sectors has positive width",
				"fst(conv_hull(I₁, I₂)) < snd(conv_hull(I₁, I₂))",
				Simp(Fwd(ConvHullDef), Fwd(pairs.Fst), Fwd(pairs.Snd)),
				ByArith(geometry[0], geometry[1], geometry[2]))
			origin := a.Have(
				"The origin belongs to the plane",
				"depth_site(&0) ∈ vec_plane",
				By(At(plane_sector.DepthSiteInPlane, a.Term("&0"))))
			site := a.Have(
				"The output depth site belongs to the plane",
				"conv_depth(g, rem(r, s)) ∈ vec_plane",
				Simp(Fwd(ConvDepthDef)),
				By(At(plane_sector.DepthSiteInPlane, a.Term("&(rem(r, s) + 1) * g"))))
			reading := a.Have(
				"The output query uses the prescribed power lift",
				"conv_query(S, z, W, I₁, I₂, s, g, r) = "+
					"power_query(window_field(S, z), "+
					"    window_group(S, z), "+
					"    conv_hull(I₁, I₂), "+
					"    S.lift(z), "+
					"    W(rem(r, s), z), "+
					"    S.modulus(z), "+
					"    depth_site(&0), "+
					"    conv_depth(g, rem(r, s)))",
				Simp(Fwd(ConvQueryDef)),
				By(At(
					tensor_window.WindowQueryDef,
					S,
					a.Term("conv_hull(I₁, I₂)"),
					a.Term("W(rem(r, s))"),
					a.Term("depth_site(&0)"),
					a.Term("conv_depth(g, rem(r, s))"))))
			probe := a.Have(
				"The power query is an admissible probe",
				"probe_on(window_field(S, z), "+
					"    window_valuation(S, z), "+
					"    window_group(S, z), "+
					"    conv_hull(I₁, I₂), "+
					"    conv_query(S, z, W, I₁, I₂, s, g, r))",
				By(
					functional,
					abelian,
					finite,
					lift,
					zeroLifted,
					sector,
					origin,
					site,
					multiplier,
					reading,
					At(
						power_query.PowerQueryProbe,
						a.Term("window_field(S, z)"),
						a.Term("window_valuation(S, z)"),
						a.Term("window_price(S, z)"),
						a.Term("window_group(S, z)"),
						a.Term("conv_hull(I₁, I₂)"),
						a.Term("S.lift(z)"),
						a.Term("W(rem(r, s), z)"),
						a.Term("S.modulus(z)"),
						a.Term("depth_site(&0)"),
						a.Term("conv_depth(g, rem(r, s))"))))
			seed := a.Have(
				"Its seed is the send bound at the combined valuation",
				"probe_seed_value(window_field(S, z), "+
					"    window_price(S, z), "+
					"    conv_query(S, z, W, I₁, I₂, s, g, r)) = "+
					"power_send_bound(dist⟨2⟩(conv_depth(g, rem(r, s)), depth_site(&0)), "+
					"    -(window_valuation(S, z)(W(rem(r, s), z)) + window_valuation(S, z)(S.modulus(z))))",
				By(
					functional,
					abelian,
					finite,
					lift,
					zeroLifted,
					sector,
					origin,
					site,
					multiplier,
					reading,
					At(
						power_query.PowerQuerySeedValue,
						a.Term("window_field(S, z)"),
						a.Term("window_valuation(S, z)"),
						a.Term("window_price(S, z)"),
						a.Term("window_group(S, z)"),
						a.Term("conv_hull(I₁, I₂)"),
						a.Term("S.lift(z)"),
						a.Term("W(rem(r, s), z)"),
						a.Term("S.modulus(z)"),
						a.Term("depth_site(&0)"),
						a.Term("conv_depth(g, rem(r, s))"))))
			room := a.Have(
				"The negative multiplier valuation increases the available margin",
				"Σ_{j<s} |power_send_bound(dist⟨2⟩(conv_depth(g, j), depth_site(&0)), «perProbe»)| < "+
					"-(window_valuation(S, z)(W(rem(r, s), z)) + window_valuation(S, z)(S.modulus(z)))",
				ByArith(modulus, multiplier))
			a.Show(
				"Apply the individual send estimate at this depth",
				ByArith(
					probe,
					seed,
					positive,
					index,
					room,
					At(
						sendEstimate,
						s,
						a.Term("rem(r, s)"),
						g,
						a.Term("«perProbe»"),
						a.Term("-(window_valuation(S, z)(W(rem(r, s), z)) + window_valuation(S, z)(S.modulus(z)))"))))
		})

		quotientBatch := ctx.Lemma(Statement{
			Binders: "∀S:window_system(D). " +
				"∀z:D. " +
				"∀U W:(num → D → rational_function(complex)). " +
				"∀I₁ I₂:prod(real, real). " +
				"∀k s:num. " +
				"∀g loss:real.",
			Hypotheses: []string{
				"window_block_on(S, z)",
				"0 < s",
				"0 < k",
				"&0 < loss",
				"two_sectors(I₁, I₂)",
				"«modulusBound»(z)",
				"«quotients»(z)",
			},
			Conclusion: "∀r:num. " +
				"    r < 2 * k * s ⇒ " +
				"    probe_on(window_field(S, z), " +
				"        window_valuation(S, z), " +
				"        window_group(S, z), " +
				"        conv_sector(k, I₁, I₂, div(r, s)), " +
				"        «ratioQuery»(z, r)) ∧ " +
				"    probe_seed_value(window_field(S, z), window_price(S, z), «ratioQuery»(z, r)) ≤ «perProbe»",
		}, func(
			a *Argument,
			S *Expr[WindowSystem[D]],
			z *Expr[D],
			U, W *Arrow2[Nat, D, blockScalar],
			I1, I2 *Expr[Prod[Real, Real]],
			k, s *Expr[Nat],
			g, loss *Expr[Real],
			window, count, blocks, tolerance, sectors, modulus, negative Fact,
		) {
			local := a.Conjuncts(
				a.Unfolded(window, WindowBlockOnDef),
				"The price of the block is a tensor functional",
				"The ring of the block is a window ring",
				"The group of the block is finite",
				"The group of the block is abelian",
				"The lifts of the block lift its letters at the valuation")
			functional, finite, abelian, lift := local[0], local[2], local[3], local[4]
			geometry := a.Conjuncts(
				a.Unfolded(sectors, TwoSectorsDef),
				"The first sector is nondegenerate",
				"The second sector lies above the first",
				"The two sectors have the same width")
			zeroLifted := a.Simplified(GroupPremises(functional, lift, At(zeroLift, S, z)))
			a.Fix("r")
			included := a.Assume()
			index := a.Have(
				"The remainder indexes an interior band",
				"rem(r, s) < s",
				ByArith(count, included))
			multiplier := a.Have(
				"Use the output to input quotient in this band",
				"window_field(S, z).mul(W(rem(r, s), z), window_field(S, z).inv(U(rem(r, s), z))) ∈ "+
					"window_field(S, z).carrier ∧ "+
					"window_field(S, z).mul(W(rem(r, s), z), window_field(S, z).inv(U(rem(r, s), z))) ≠ "+
					"window_field(S, z).zero ∧ "+
					"window_valuation(S, z)( "+
					"    window_field(S, z).mul(W(rem(r, s), z), window_field(S, z).inv(U(rem(r, s), z)))) < "+
					"&0",
				By(At(negative, a.Term("rem(r, s)")), index))
			positive := a.Have(
				"The allowance per probe is positive",
				"&0 < «perProbe»",
				ByArith(count, blocks, tolerance))
			sector := a.Have(
				"The assigned sector has positive width",
				"fst(conv_sector(k, I₁, I₂, div(r, s))) < snd(conv_sector(k, I₁, I₂, div(r, s)))",
				Simp(Fwd(ConvSectorDef)),
				Derive(func(a *Argument) {
					a.Cases(a.TermAs[Bool]("div(r, s) < k"))
					a.When(
						"In the first block use the given width",
						func(a *Argument, left Fact) {
							a.Show(
								"Select the first interval",
								ByArith(geometry[0], geometry[1], geometry[2], left))
						})
					a.Otherwise(
						"In the second block use equality of widths",
						func(a *Argument, right Fact) {
							a.Show(
								"Select the second interval",
								ByArith(geometry[0], geometry[1], geometry[2], right))
						})
				}))
			origin := a.Have(
				"The origin belongs to the plane",
				"depth_site(&0) ∈ vec_plane",
				By(At(plane_sector.DepthSiteInPlane, a.Term("&0"))))
			site := a.Have(
				"The quotient depth site belongs to the plane",
				"conv_depth(g, rem(r, s)) ∈ vec_plane",
				Simp(Fwd(ConvDepthDef)),
				By(At(plane_sector.DepthSiteInPlane, a.Term("&(rem(r, s) + 1) * g"))))
			probe := a.Have(
				"The zero lift and quotient give an admissible probe",
				"probe_on(window_field(S, z), "+
					"    window_valuation(S, z), "+
					"    window_group(S, z), "+
					"    conv_sector(k, I₁, I₂, div(r, s)), "+
					"    «ratioQuery»(z, r))",
				By(
					functional,
					abelian,
					finite,
					lift,
					zeroLifted,
					sector,
					origin,
					site,
					multiplier,
					At(
						power_query.PowerQueryProbe,
						a.Term("window_field(S, z)"),
						a.Term("window_valuation(S, z)"),
						a.Term("window_price(S, z)"),
						a.Term("window_group(S, z)"),
						a.Term("conv_sector(k, I₁, I₂, div(r, s))"),
						a.Term("λx:num. window_field(S, z).zero"),
						a.Term("window_field(S, z).mul(W(rem(r, s), z), window_field(S, z).inv(U(rem(r, s), z)))"),
						a.Term("S.modulus(z)"),
						a.Term("depth_site(&0)"),
						a.Term("conv_depth(g, rem(r, s))"))))
			seed := a.Have(
				"Read its seed at the combined valuation",
				"probe_seed_value(window_field(S, z), window_price(S, z), «ratioQuery»(z, r)) = "+
					"power_send_bound(dist⟨2⟩(conv_depth(g, rem(r, s)), depth_site(&0)), "+
					"    -(window_valuation(S, z)( "+
					"            window_field(S, z).mul(W(rem(r, s), z), window_field(S, z).inv(U(rem(r, s), z)))) + "+
					"        window_valuation(S, z)(S.modulus(z))))",
				By(
					functional,
					abelian,
					finite,
					lift,
					zeroLifted,
					sector,
					origin,
					site,
					multiplier,
					At(
						power_query.PowerQuerySeedValue,
						a.Term("window_field(S, z)"),
						a.Term("window_valuation(S, z)"),
						a.Term("window_price(S, z)"),
						a.Term("window_group(S, z)"),
						a.Term("conv_sector(k, I₁, I₂, div(r, s))"),
						a.Term("λx:num. window_field(S, z).zero"),
						a.Term("window_field(S, z).mul(W(rem(r, s), z), window_field(S, z).inv(U(rem(r, s), z)))"),
						a.Term("S.modulus(z)"),
						a.Term("depth_site(&0)"),
						a.Term("conv_depth(g, rem(r, s))"))))
			room := a.Have(
				"The negative quotient valuation increases the margin",
				"Σ_{j<s} |power_send_bound(dist⟨2⟩(conv_depth(g, j), depth_site(&0)), «perProbe»)| < "+
					"-(window_valuation(S, z)( "+
					"        window_field(S, z).mul(W(rem(r, s), z), window_field(S, z).inv(U(rem(r, s), z)))) + "+
					"    window_valuation(S, z)(S.modulus(z)))",
				ByArith(modulus, multiplier))
			a.Show(
				"Apply the individual send estimate in this band",
				ByArith(
					probe,
					seed,
					positive,
					index,
					room,
					At(
						sendEstimate,
						s,
						a.Term("rem(r, s)"),
						g,
						a.Term("«perProbe»"),
						a.Term(
							"-(window_valuation(S, z)( "+
								"        window_field(S, z).mul(W(rem(r, s), z), window_field(S, z).inv(U(rem(r, s), z)))) + "+
								"    window_valuation(S, z)(S.modulus(z)))"))))
		})

		seedBound := ctx.Lemma(Statement{
			Binders: "∀k s:num. ∀loss:real. ∀A B:(num → real).",
			Hypotheses: []string{
				"0 < k",
				"0 < s",
				"&0 < loss",
				"∀r:num. r < conv_output_count(k, s) ⇒ A(r) ≤ «perProbe»",
				"∀r:num. r < 2 * k * s ⇒ B(r) ≤ «perProbe»",
			},
			Conclusion: "Σ_{r<conv_output_count(k, s)} A(r) + Σ_{r<2 * k * s} B(r) ≤ loss / &4",
		}, func(
			a *Argument,
			k *Expr[Nat],
			s *Expr[Nat],
			loss *Expr[Real],
			A *Arrow[Nat, Real],
			B *Arrow[Nat, Real],
			blocks, count, tolerance, convolution, auxiliary Fact,
		) {
			ordinaryBound := a.Have(
				"Each convolution term obeys the common bound",
				"∀r:num. r ∈ {r:num | r < conv_output_count(k, s)} ⇒ A(r) ≤ «perProbe»",
				BySets(convolution))
			ordinarySum := a.Have(
				"Sum over the convolution list",
				"Σ_{r<conv_output_count(k, s)} A(r) ≤ &conv_output_count(k, s) * «perProbe»",
				By(
					ordinaryBound,
					At(real_sum.Bound, a.Term("{r:num | r < conv_output_count(k, s)}"), A, a.Term("«perProbe»")),
					At(num_segment.FiniteBelowStrict, a.Term("conv_output_count(k, s)")),
					At(num_segment.CardBelowStrict, a.Term("conv_output_count(k, s)"))))
			extraBound := a.Have(
				"Each auxiliary term obeys the same bound",
				"∀r:num. r ∈ {r:num | r < 2 * k * s} ⇒ B(r) ≤ «perProbe»",
				BySets(auxiliary))
			extraSum := a.Have(
				"Sum over the auxiliary list",
				"Σ_{r<2 * k * s} B(r) ≤ &(2 * k * s) * «perProbe»",
				By(
					extraBound,
					At(real_sum.Bound, a.Term("{r:num | r < 2 * k * s}"), B, a.Term("«perProbe»")),
					At(num_segment.FiniteBelowStrict, a.Term("2 * k * s")),
					At(num_segment.CardBelowStrict, a.Term("2 * k * s"))))
			a.Show(
				"Adding both list lengths cancels the common denominator",
				ByArith(ordinarySum, extraSum, blocks, count, tolerance))
		})

		inputContext := ctx.Lemma(Statement{
			Binders: "∀S:window_system(D). " +
				"∀z:D. " +
				"∀U:(num → D → rational_function(complex)). " +
				"∀I₁ I₂:prod(real, real). " +
				"∀k s:num. " +
				"∀g:real.",
			Hypotheses: []string{
				"window_block_on(S, z)",
				"S.ring(z).zero ∈ window_group(S, z).carrier",
				"∀x j:num. " +
					"    x < 2 * k ∧ j < s + 1 ⇒ " +
					"    U(j, z) ∈ window_field(S, z).carrier ∧ " +
					"    U(j, z) ≠ window_field(S, z).zero ∧ " +
					"    window_valuation(S, z)(U(j, z)) < &0",
				"∀x:num. x < 2 * k ⇒ fst(conv_sector(k, I₁, I₂, x)) < snd(conv_sector(k, I₁, I₂, x))",
			},
			Conclusion: "cone_context_on(window_field(S, z), " +
				"    window_valuation(S, z), " +
				"    conv_inputs(S, z, U, I₁, I₂, k, s, g)) ∧ " +
				"2 * k ≤ conv_inputs(S, z, U, I₁, I₂, k, s, g).arity ∧ " +
				"(∀i:num. " +
				"    i < 2 * k ⇒ " +
				"    conv_inputs(S, z, U, I₁, I₂, k, s, g).alphabet(i) = window_group(S, z).carrier ∧ " +
				"    conv_inputs(S, z, U, I₁, I₂, k, s, g).sector(i) = conv_sector(k, I₁, I₂, i))",
			Abbrev: Abbrev{
				{Name: "fresh", Text: "fresh_context(window_field(S, z), " +
					"    2 * k, " +
					"    λi:num. window_group(S, z).carrier, " +
					"    conv_sector(k, I₁, I₂))"},
				{Name: "inputProbe", Text: "λr:num. " +
					"    power_query(window_field(S, z), " +
					"        window_group(S, z), " +
					"        conv_sector(k, I₁, I₂, div(r, s + 1)), " +
					"        S.lift(z), " +
					"        U(rem(r, s + 1), z), " +
					"        S.modulus(z), " +
					"        depth_site(&0), " +
					"        conv_depth(g, rem(r, s + 1)))"},
				{Name: "list", Text: "probe_list_attach(window_field(S, z), " +
					"    «fresh», " +
					"    «inputProbe», " +
					"    λr:num. λx:(num → num). x(div(r, s + 1)), " +
					"    conv_query_count(k, s))"},
			},
		}, func(
			a *Argument,
			S *Expr[WindowSystem[D]],
			z *Expr[D],
			U *Arrow2[Nat, D, blockScalar],
			I1, I2 *Expr[Prod[Real, Real]],
			k, s *Expr[Nat],
			g *Expr[Real],
			window, zero, negative, intervals Fact,
		) {
			local := a.Conjuncts(
				a.Unfolded(window, WindowBlockOnDef),
				"The price of the block is a tensor functional",
				"The ring of the block is a window ring",
				"The group of the block is finite",
				"The group of the block is abelian",
				"The lifts of the block lift its letters at the valuation")
			functional, finite, abelian, lift := local[0], local[2], local[3], local[4]
			valuation := a.Have(
				"The local valuation is ultrametric",
				"ultrametric_log_abs(window_field(S, z), window_valuation(S, z))",
				By(tensor_functional.TensorFunctionalValuation.Read(functional)))
			alphabet := a.Have(
				"Each fresh variable has a nonempty finite alphabet and a valid sector",
				Statement{
					Binders:    "∀i:num.",
					Hypotheses: []string{"i < 2 * k"},
					Conclusion: "finite(window_group(S, z).carrier) ∧ " +
						"window_group(S, z).carrier ≠ ∅ ∧ " +
						"fst(conv_sector(k, I₁, I₂, i)) < snd(conv_sector(k, I₁, I₂, i)) ∧ " +
						"(λj:num. &0) ∈ vec_plane",
				},
				Derive(func(a *Argument) {
					origin := a.Have(
						"The zero vector is the site at depth zero",
						"(λj:num. &0) ∈ vec_plane",
						By(Normalized, plane_sector.DepthSiteDef, At(plane_sector.DepthSiteInPlane, a.Term("&0"))))
					a.Show(
						"The group contains zero and each interval has positive width",
						BySets(finite, zero, intervals, origin))
				}))
			placed := a.Have(
				"Place the fresh variables at zero",
				"cone_context_on(window_field(S, z), window_valuation(S, z), cone_place(«fresh», λi j:num. &0))",
				By(
					functional,
					alphabet,
					At(
						FreshPlacedValue,
						a.Term("window_field(S, z)"),
						a.Term("window_valuation(S, z)"),
						a.Term("window_price(S, z)"),
						a.Term("λi:num. window_group(S, z).carrier"),
						a.Term("conv_sector(k, I₁, I₂)"),
						a.Term("λi j:num. &0"),
						a.Term("2 * k"))))
			identity := a.Have(
				"The zero placement leaves the fresh context unchanged",
				"cone_place(«fresh», λi j:num. &0) = «fresh»",
				Simp(Fwd(cone_context.ConePlaceDef), Fwd(FreshContextDef)),
				Refl())
			fresh := a.Have(
				"The fresh context is valid",
				"cone_context_on(window_field(S, z), window_valuation(S, z), «fresh»)",
				By(identity, placed))
			attachment := a.Have(
				"The input list attaches the input queries to the fresh context",
				"conv_inputs(S, z, U, I₁, I₂, k, s, g) = «list»",
				Simp(Fwd(ConvInputsDef), Fwd(ConvQueryCountDef), Fwd(ConvDepthDef), Fwd(FreshQueriesDef)),
				Refl())
			coordinates := a.Have(
				"Read the arity, alphabets and sectors before attachment",
				"«fresh».arity = 2 * k ∧ "+
					"«fresh».alphabet = (λi:num. window_group(S, z).carrier) ∧ "+
					"«fresh».sector = conv_sector(k, I₁, I₂)",
				By(
					FreshContextDef,
					cone_context.ConeArityDef,
					cone_context.ConeAlphabetDef,
					cone_context.ConeSectorDef))
			preserved := a.Have(
				"Attachment preserves every original coordinate",
				"2 * k ≤ «list».arity ∧ "+
					"(∀i:num. "+
					"    i < 2 * k ⇒ "+
					"    «list».alphabet(i) = window_group(S, z).carrier ∧ "+
					"    «list».sector(i) = conv_sector(k, I₁, I₂, i))",
				ByArith(
					coordinates,
					At(
						probe_lattice.ProbeListAttachArity,
						a.Term("window_field(S, z)"),
						a.Term("«fresh»"),
						a.Term("«inputProbe»"),
						a.Term("λr:num. λx:(num → num). x(div(r, s + 1))"),
						a.Term("conv_query_count(k, s)")),
					At(
						probe_lattice.ProbeListAttachOldVariables,
						a.Term("window_field(S, z)"),
						a.Term("«fresh»"),
						a.Term("«inputProbe»"),
						a.Term("λr:num. λx:(num → num). x(div(r, s + 1))"),
						a.Term("conv_query_count(k, s)"))))
			probes := a.Have(
				"Every input query belongs to its sector and reads its own variable",
				Statement{
					Binders:    "∀r:num.",
					Hypotheses: []string{"r < conv_query_count(k, s)"},
					Conclusion: "probe_on(window_field(S, z), " +
						"    window_valuation(S, z), " +
						"    window_group(S, z), " +
						"    conv_sector(k, I₁, I₂, div(r, s + 1)), " +
						"    «inputProbe»(r)) ∧ " +
						"probe_argument(«fresh», " +
						"    window_group(S, z), " +
						"    conv_sector(k, I₁, I₂, div(r, s + 1)), " +
						"    λx:(num → num). x(div(r, s + 1)))",
				},
				Derive(func(a *Argument) {
					a.Fix("r")
					included := a.Simplified(a.Assume(), Fwd(ConvQueryCountDef))
					indices := a.Have(
						"Division by the guarded band count recovers a variable and a band",
						"div(r, s + 1) < 2 * k ∧ rem(r, s + 1) < s + 1",
						ByArith(included))
					depth := a.Have(
						"The depth site of the band lies in the plane",
						"conv_depth(g, rem(r, s + 1)) ∈ vec_plane",
						Simp(Fwd(ConvDepthDef)),
						By(plane_sector.DepthSiteInPlane))
					valid := a.Have(
						"The input multiplier and the given lift define a power probe",
						"probe_on(window_field(S, z), "+
							"    window_valuation(S, z), "+
							"    window_group(S, z), "+
							"    conv_sector(k, I₁, I₂, div(r, s + 1)), "+
							"    «inputProbe»(r))",
						By(
							functional,
							finite,
							abelian,
							lift,
							indices,
							depth,
							At(intervals, a.Term("div(r, s + 1)")),
							At(negative, a.Term("div(r, s + 1)"), a.Term("rem(r, s + 1)")),
							At(
								power_query.PowerQueryProbe,
								a.Term("window_field(S, z)"),
								a.Term("window_valuation(S, z)"),
								a.Term("window_price(S, z)"),
								a.Term("window_group(S, z)"),
								a.Term("conv_sector(k, I₁, I₂, div(r, s + 1))"),
								a.Term("S.lift(z)"),
								a.Term("U(rem(r, s + 1), z)"),
								a.Term("S.modulus(z)"),
								a.Term("depth_site(&0)"),
								a.Term("conv_depth(g, rem(r, s + 1))")),
							plane_sector.DepthSiteInPlane))
					argument := a.Have(
						"The coordinate projection is a valid argument for that probe",
						"probe_argument(«fresh», "+
							"    window_group(S, z), "+
							"    conv_sector(k, I₁, I₂, div(r, s + 1)), "+
							"    λx:(num → num). x(div(r, s + 1)))",
						Derive(func(a *Argument) {
							a.Do(Simp(
								Fwd(cone_probe.ProbeArgumentDef),
								Fwd(cone_context.ConeTypeDef),
								Fwd(cone_context.ConeAssignmentsDef),
								Fwd(indexed_functions.IndexedFunctionsDef),
								Fwd(FreshContextDef),
								Fwd(plane_sector.SectorWithinDef)))
							a.Do(SplitConj(
								Case(
									"The reading depends only on the assigned sector",
									Derive(func(a *Argument) {
										a.Fix("x")
										a.Fix("y")
										agree := a.Assume()
										a.Show(
											"Take the designated coordinate",
											ByArith(indices, agree))
									})),
								Case(
									"The reading belongs to the residue group",
									Derive(func(a *Argument) {
										a.Fix("x")
										assigned := a.Assume()
										a.Show(
											"Use the alphabet at this coordinate",
											BySets(assigned, indices))
									}))))
						}))
					a.Show(
						"Pair the probe with its argument",
						By(valid, argument))
				}))
			valid := a.Have(
				"The whole attached list forms a context",
				"cone_context_on(window_field(S, z), window_valuation(S, z), «list»)",
				By(
					valuation,
					fresh,
					probes,
					At(
						probe_lattice.ProbeListExtension,
						a.Term("window_field(S, z)"),
						a.Term("window_valuation(S, z)"),
						a.Term("«fresh»"),
						a.Term("«inputProbe»"),
						a.Term("λr:num. λx:(num → num). x(div(r, s + 1))"),
						a.Term("λr:num. window_group(S, z)"),
						a.Term("λr:num. conv_sector(k, I₁, I₂, div(r, s + 1))"),
						a.Term("conv_query_count(k, s)"))))
			a.Show(
				"Transfer validity and all original coordinates to the input list",
				By(attachment, preserved, valid))
		})

		outputContext := ctx.Lemma(Statement{
			Binders: "∀C:cone_context(rational_function(complex)). " +
				"∀S:window_system(D). " +
				"∀z:D. " +
				"∀W:(num → D → rational_function(complex)). " +
				"∀I₁ I₂:prod(real, real). " +
				"∀k s:num. " +
				"∀g:real.",
			Hypotheses: []string{
				"tensor_functional(window_field(S, z), window_valuation(S, z), window_price(S, z))",
				"cone_context_on(window_field(S, z), window_valuation(S, z), C)",
				"2 * k ≤ C.arity ∧ " +
					"(∀i:num. " +
					"    i < 2 * k ⇒ " +
					"    C.alphabet(i) = window_group(S, z).carrier ∧ C.sector(i) = conv_sector(k, I₁, I₂, i))",
				"∀r:num. " +
					"    r < conv_output_count(k, s) ⇒ " +
					"    probe_on(window_field(S, z), " +
					"        window_valuation(S, z), " +
					"        window_group(S, z), " +
					"        conv_hull(I₁, I₂), " +
					"        conv_query(S, z, W, I₁, I₂, s, g, r))",
				"comm_ring_on(S.ring(z))",
				"window_group(S, z).carrier = S.ring(z).carrier",
				"two_sectors(I₁, I₂)",
			},
			Conclusion: "cone_context_on(window_field(S, z), " +
				"    window_valuation(S, z), " +
				"    probe_list_attach(window_field(S, z), " +
				"        C, " +
				"        λr:num. conv_query(S, z, W, I₁, I₂, s, g, r), " +
				"        λr:num. λy:(num → num). conv_coeff(S.ring(z), k, div(r, s), y), " +
				"        conv_output_count(k, s)))",
		}, func(
			a *Argument,
			C *Expr[ConeContext[blockScalar]],
			S *Expr[WindowSystem[D]],
			z *Expr[D],
			W *Arrow2[Nat, D, blockScalar],
			I1, I2 *Expr[Prod[Real, Real]],
			k, s *Expr[Nat],
			g *Expr[Real],
			functional, valid, coordinates, probes, ring, carrier, sectors Fact,
		) {
			original := a.Conjuncts(
				coordinates,
				"The context has room for both blocks",
				"The variables carry their assigned alphabets and sectors")
			geometry := a.Conjuncts(
				a.Unfolded(sectors, TwoSectorsDef),
				"The first sector is nondegenerate",
				"The second sector lies above the first",
				"The two sectors have the same width")
			valuation := a.Have(
				"The local valuation is ultrametric",
				"ultrametric_log_abs(window_field(S, z), window_valuation(S, z))",
				By(tensor_functional.TensorFunctionalValuation.Read(functional)))
			within := a.Have(
				"Both input blocks lie inside the hull",
				"∀i:num. i < 2 * k ⇒ i < C.arity ∧ sector_within(C.sector(i), conv_hull(I₁, I₂))",
				Derive(func(a *Argument) {
					i := a.Fix("i")
					included := a.Assume()
					sector := a.Simplified(GroupPremises(included, At(original[1], i)), Fwd(ConvSectorDef))
					a.Do(Simp(Fwd(plane_sector.SectorWithinDef), Fwd(ConvHullDef), Fwd(pairs.Fst), Fwd(pairs.Snd)))
					a.Cases(a.TermAs[Bool]("i < k"))
					a.When(
						"The first block lies at the left end",
						func(a *Argument, left Fact) {
							a.Show(
								"Use the first sector and the gap",
								ByArith(original[0], included, geometry[0], geometry[1], geometry[2], left, sector))
						})
					a.Otherwise(
						"The second block lies at the right end",
						func(a *Argument, right Fact) {
							a.Show(
								"Use the second sector and the gap",
								ByArith(original[0], included, geometry[0], geometry[1], geometry[2], right, sector))
						})
				}))
			read := a.Have(
				"Every input coordinate lies in the residue ring",
				"∀x:(num → num). ∀i:num. x ∈ cone_assignments(C) ∧ i < 2 * k ⇒ x(i) ∈ S.ring(z).carrier",
				Derive(func(a *Argument) {
					a.Fix("x")
					i := a.Fix("i")
					data := a.Conjuncts(
						a.Assume(),
						"The assignment is valid",
						"The variable is in one of the two blocks")
					index := a.Have(
						"The variable lies below the arity",
						"i < C.arity",
						ByArith(data[1], original[0]))
					letter := a.Have(
						"Read membership in the original alphabet",
						"x(i) ∈ C.alphabet(i)",
						Derive(func(a *Argument) {
							assigned := a.Simplified(
								data[0],
								Fwd(cone_context.ConeAssignmentsDef),
								Fwd(indexed_functions.IndexedFunctionsDef))
							a.Show(
								"Use the indexed function condition",
								BySets(index, assigned))
						}))
					a.Show(
						"The alphabet is precisely the ring carrier",
						By(Normalized, letter, data[1], original[1].At(i), carrier))
				}))
			indices := a.Have(
				"Both indices of a diagonal term lie in the original blocks",
				"∀r j:num. j ∈ conv_diag(k, div(r, s)) ⇒ j < 2 * k ∧ k + (div(r, s) - j) < 2 * k",
				Simp(Fwd(ConvDiagDef)),
				ByArith())
			arguments := a.Have(
				"Each convolution coefficient is a valid probe argument",
				Statement{
					Binders:    "∀r:num.",
					Hypotheses: []string{"r < conv_output_count(k, s)"},
					Conclusion: "probe_argument(C, " +
						"    window_group(S, z), " +
						"    conv_hull(I₁, I₂), " +
						"    λy:(num → num). conv_coeff(S.ring(z), k, div(r, s), y))",
				},
				Derive(func(a *Argument) {
					r := a.Fix("r")
					a.Assume()
					a.Do(Simp(Fwd(cone_probe.ProbeArgumentDef), Fwd(cone_context.ConeTypeDef), Fwd(ConvCoeffDef)))
					a.Do(SplitConj(
						Case(
							"The coefficient depends only on coordinates in the hull",
							Derive(func(a *Argument) {
								a.Fix("x")
								a.Fix("y")
								data := a.Conjuncts(
									a.Assume(),
									"The first assignment is valid",
									"The second assignment is valid",
									"Both agree within the sector")
								agree := a.Have(
									"They agree throughout both input blocks",
									"∀i:num. i < 2 * k ⇒ x(i) = y(i)",
									By(within, data[2]))
								products := a.Have(
									"Every corresponding product is equal",
									Statement{
										Binders:    "∀j:num.",
										Hypotheses: []string{"j ∈ conv_diag(k, div(r, s))"},
										Conclusion: "S.ring(z).mul(x(j), x(k + (div(r, s) - j))) = " +
											"S.ring(z).mul(y(j), y(k + (div(r, s) - j)))",
									},
									By(At(indices, r), agree))
								a.Show(
									"Sum over the same diagonal",
									By(
										products,
										At(
											finite_sum.ModuleSumCongruence,
											a.Term("S.ring(z).add"),
											a.Term("S.ring(z).zero"),
											a.Term("conv_diag(k, div(r, s))"),
											a.Term("λj:num. S.ring(z).mul(x(j), x(k + (div(r, s) - j)))"),
											a.Term("λj:num. S.ring(z).mul(y(j), y(k + (div(r, s) - j)))"))))
							})),
						Case(
							"The coefficient is a residue class",
							Derive(func(a *Argument) {
								x := a.Fix("x")
								assigned := a.Assume()
								finite := a.Have(
									"The diagonal is contained in a finite block",
									"finite(conv_diag(k, div(r, s)))",
									Simp(Fwd(ConvDiagDef)),
									BySets(
										At(num_segment.FiniteBelowStrict, k),
										At(
											finite_set.FiniteSubset,
											a.Term("{j:num | j < k ∧ j ≤ div(r, s) ∧ div(r, s) - j < k}"),
											a.Term("{j:num | j < k}"))))
								products := a.Have(
									"Every diagonal product belongs to the ring",
									Statement{
										Binders:    "∀j:num.",
										Hypotheses: []string{"j ∈ conv_diag(k, div(r, s))"},
										Conclusion: "S.ring(z).mul(x(j), x(k + (div(r, s) - j))) ∈ S.ring(z).carrier",
									},
									Derive(func(a *Argument) {
										j := a.Fix("j")
										member := a.Assume()
										a.Show(
											"Multiply the two input coordinates",
											By(
												At(indices, r, j),
												member,
												At(read, x, j),
												At(read, x, a.Term("k + (div(r, s) - j)")),
												assigned,
												At(comm_ring.MulIn.Read(ring), a.Term("x(j)"), a.Term("x(k + (div(r, s) - j))"))))
									}))
								a.Show(
									"The ring is closed under finite sums",
									By(
										carrier,
										finite,
										products,
										At(
											finite_sum.ModuleSumIn.Read(comm_ring.AddMonoidOn.Read(ring)),
											a.Term("conv_diag(k, div(r, s))"),
											a.Term("λj:num. S.ring(z).mul(x(j), x(k + (div(r, s) - j)))"))))
							}))))
				}))
			a.Show(
				"Attach all convolution readings to the context",
				By(
					valuation,
					valid,
					probes,
					arguments,
					At(
						probe_lattice.ProbeListExtension,
						a.Term("window_field(S, z)"),
						a.Term("window_valuation(S, z)"),
						C,
						a.Term("λr:num. conv_query(S, z, W, I₁, I₂, s, g, r)"),
						a.Term("λr:num. λy:(num → num). conv_coeff(S.ring(z), k, div(r, s), y)"),
						a.Term("λr:num. window_group(S, z)"),
						a.Term("λr:num. conv_hull(I₁, I₂)"),
						a.Term("conv_output_count(k, s)"))))
		})

		quotientContext := ctx.Lemma(Statement{
			Binders: "∀S:window_system(D). " +
				"∀z:D. " +
				"∀U W:(num → D → rational_function(complex)). " +
				"∀I₁ I₂:prod(real, real). " +
				"∀k s:num. " +
				"∀g:real.",
			Hypotheses: []string{
				"tensor_functional(window_field(S, z), window_valuation(S, z), window_price(S, z))",
				"cone_context_on(window_field(S, z), window_valuation(S, z), «outputs»(z))",
				"S.ring(z).zero ∈ window_group(S, z).carrier",
				"∀r:num. " +
					"    r < 2 * k * s ⇒ " +
					"    probe_on(window_field(S, z), " +
					"        window_valuation(S, z), " +
					"        window_group(S, z), " +
					"        conv_sector(k, I₁, I₂, div(r, s)), " +
					"        «ratioQuery»(z, r))",
			},
			Conclusion: "cone_context_on(window_field(S, z), " +
				"    window_valuation(S, z), " +
				"    conv_attached(S, z, U, W, I₁, I₂, k, s, g))",
		}, func(
			a *Argument,
			S *Expr[WindowSystem[D]],
			z *Expr[D],
			U, W *Arrow2[Nat, D, blockScalar],
			I1, I2 *Expr[Prod[Real, Real]],
			k, s *Expr[Nat],
			g *Expr[Real],
			functional, valid, zero, probes Fact,
		) {
			valuation := a.Have(
				"The local valuation is ultrametric",
				"ultrametric_log_abs(window_field(S, z), window_valuation(S, z))",
				By(tensor_functional.TensorFunctionalValuation.Read(functional)))
			arguments := a.Have(
				"The constant zero argument is admissible in every sector",
				Statement{
					Binders:    "∀r:num.",
					Hypotheses: []string{"r < 2 * k * s"},
					Conclusion: "probe_argument(«outputs»(z), " +
						"    window_group(S, z), " +
						"    conv_sector(k, I₁, I₂, div(r, s)), " +
						"    λx:(num → num). S.ring(z).zero)",
				},
				Simp(Fwd(cone_probe.ProbeArgumentDef), Fwd(cone_context.ConeTypeDef)),
				By(zero))
			a.Show(
				"Attach the ratio queries with these constant arguments",
				Simp(Fwd(ConvAttachedDef), Fwd(ConvSectorDef), Fwd(ConvDepthDef)),
				By(
					valuation,
					valid,
					a.Simplified(arguments, Fwd(ConvSectorDef)),
					a.Simplified(probes, Fwd(ConvSectorDef), Fwd(ConvDepthDef)),
					At(
						probe_lattice.ProbeListExtension,
						a.Term("window_field(S, z)"),
						a.Term("window_valuation(S, z)"),
						a.Term("«outputs»(z)"),
						a.Term(
							"λr:num. "+
								"    power_query(window_field(S, z), "+
								"        window_group(S, z), "+
								"        COND(div(r, s) < k, I₁, I₂), "+
								"        λx:num. window_field(S, z).zero, "+
								"        window_field(S, z).mul(W(rem(r, s), z), window_field(S, z).inv(U(rem(r, s), z))), "+
								"        S.modulus(z), "+
								"        depth_site(&0), "+
								"        depth_site(&(rem(r, s) + 1) * g))"),
						a.Term("λr:num. λx:(num → num). S.ring(z).zero"),
						a.Term("λr:num. window_group(S, z)"),
						a.Term("λr:num. COND(div(r, s) < k, I₁, I₂)"),
						a.Term("2 * k * s"))))
		})

		return ctx.Theorem(headline, func(
			a *Argument,
			S *Expr[WindowSystem[D]],
			U, W *Arrow2[Nat, D, blockScalar],
			I1, I2 *Expr[Prod[Real, Real]],
			k, s, m, b *Expr[Nat],
			h, g, ρ, loss, δ *Expr[Real],
			H *Arrow[SiteTensor[Complex, Fun[Nat, Real]], Real],
			p *Expr[Nat],
			κ *Expr[Real],
			sectors, height, blocks, grid, prime, tolerance, dilation, local, levels, density, pointwise Fact,
		) {
			geometry := a.Conjuncts(
				a.Unfolded(sectors, TwoSectorsDef),
				"The first sector is nondegenerate",
				"The second sector lies above the first",
				"The two sectors have the same width")
			steps := a.Conjuncts(
				a.Unfolded(grid, ConvGridDef),
				"The spacing exceeds twice the height",
				"The step is positive",
				"The first index is positive",
				"There are active lines")
			levelClauses := a.Conjuncts(
				a.Unfolded(levels, WindowLevelsDef),
				"Each input multiplier realizes the score of its line over 2b",
				"Each output multiplier realizes the lowered score of its line over b")
			system := a.Have(
				"The local system satisfies the window axioms",
				"window_system_on(H, p, S)",
				By(local, At(tensor_window.LocalLimitSystemDef, H, p, a.Term("κ / &b"), S)))
			filter := a.Have(
				"Its index filter is an ultrafilter",
				"ultra_on(S.filter)",
				By(system, At(tensor_window.WindowSystemOnDef, H, p, S)))
			second := a.Have(
				"The second sector is nondegenerate as well",
				"fst(I₂) < snd(I₂)",
				ByArith(geometry[0], geometry[2]))
			widths := a.Have(
				"Each input uses one of the two nonempty sectors",
				"∀x:num. x < 2 * k ⇒ fst(conv_sector(k, I₁, I₂, x)) < snd(conv_sector(k, I₁, I₂, x))",
				Simp(Fwd(ConvSectorDef)),
				Derive(func(a *Argument) {
					a.Fix("x")
					a.Assume()
					a.Show(
						"Both choices have positive width",
						By(geometry[0], second))
				}))
			depths := a.Have(
				"Every depth of the grid is positive",
				"∀j:num. j < s + 1 ⇒ &0 < &(j + 1) * g",
				ByArith(height, steps[0]))
			distinct := a.Have(
				"Distinct lines have distinct depths",
				"∀j₁ j₂:num. j₁ < j₂ ∧ j₂ < s + 1 ⇒ &(j₁ + 1) * g ≠ &(j₂ + 1) * g",
				ByArith(height, steps[0]))
			scores := a.Have(
				"The input scores are positive and realized by the input multipliers",
				Statement{
					Binders:    "∀x j:num.",
					Hypotheses: []string{"x < 2 * k", "j < s + 1"},
					Conclusion: "&0 < conv_scores(g, ρ, m, j) / (&2 * &b) ∧ " +
						"window_multiplier(S, U(j), conv_scores(g, ρ, m, j) / (&2 * &b))",
				},
				Derive(func(a *Argument) {
					a.Fix("x")
					j := a.Fix("j")
					indices := a.Assume()
					positive := a.Have(
						"The score of the line is positive",
						"&0 < conv_scores(g, ρ, m, j) / (&2 * &b)",
						Derive(func(a *Argument) {
							a.Do(Simp(Fwd(ConvScoresDef)))
							slope := a.Have(
								"The spacing is positive",
								"&0 < g",
								ByArith(height, steps[0]))
							radius := a.Have(
								"So is the radius index",
								"&0 < &(m + j)",
								ByArith(steps[2]))
							linear := a.Have(
								"Multiplication by the first index does not decrease the line index",
								"&j ≤ &m * &j",
								ByArith(steps[2]))
							dominates := a.Have(
								"The intercept coefficient dominates twice the radius index",
								"&2 * &(m + j) ≤ &(j + 1) * &(2 * m + j)",
								ByArith(linear, steps[2]))
							product := a.Have(
								"All factors of the score are positive",
								"&0 < &(j + 1) * &(2 * m + j) * g * ρ",
								ByArith(slope, steps[1], radius, steps[0], height, dominates))
							a.Show(
								"Divide by the positive dilation",
								ByArith(product, dilation))
						}))
					a.Show(
						"Read the input multiplier of the line",
						By(positive, indices, At(levelClauses[0], j)))
				}))
			a.Do(Simp(Fwd(probe_limit.UltraBelowDef)))
			a.Fix("e")
			errorPos := a.Assume()
			legIndex := a.Have(
				"The power leg of the query of an input on a line, in a copy of the block",
				"∀c a j:num. "+
					"    c * conv_leg_count(k, s) + conv_leg(k, s, a, j) + 1 = "+
					"    c * (2 * k + 3 * (2 * k * (s + 1))) + 2 * k + 3 * (a * (s + 1) + j) + 1",
				Simp(Fwd(ConvLegCountDef), Fwd(ConvLegDef)),
				ByArith())
			action := a.Have(
				"Compensated actions exist on a large set for all admissible blocks",
				"{z:D | «actions»(z)} ∈ S.filter",
				Simp(Fwd(legIndex)),
				Simp(
					Fwd(ConvDepthDef),
					Fwd(ConvLegCountDef),
					Fwd(ConvSitesDef),
					Fwd(ConvInputsDef),
					Fwd(ConvQueryCountDef)),
				By(
					distinct,
					scores,
					widths,
					depths,
					system,
					At(
						MultidegreeBlockActionCompensated,
						H,
						p,
						S,
						a.Term("conv_sector(k, I₁, I₂)"),
						a.Term("λx j:num. U(j)"),
						a.Term("λx j:num. conv_scores(g, ρ, m, j) / (&2 * &b)"),
						a.Term("λj:num. &(j + 1) * g"),
						a.Term("2 * k"),
						a.Term("s + 1"))))
			ready := a.Have(
				"Both probe lists and the required local data are available on one large set",
				"{z:D | «admissible»(z)} ∈ S.filter",
				Derive(func(a *Argument) {
					_, w, root := a.Unpack2(GroupPremises(prime, dilation, At(baseRoot, p, b)), "E", "w")
					extension := a.Conjuncts(
						root,
						"The extension is a number field",
						"The root belongs to it",
						"Its power equals the prime")
					_, realized := a.Obtain(
						"Choose the point realizing the price at this dilation",
						"∃y:prod(set(complex), site_tensor(complex, num → real) → real). "+
							"    y ∈ price_system(H, κ / &b, p) ∧ {z:D | S.point(z) = y} ∈ S.filter",
						By(local, At(tensor_window.LocalLimitSystemDef, H, p, a.Term("κ / &b"), S)))
					point := a.Conjuncts(
						realized,
						"The point realizes the required scale",
						"The local point agrees on a large set")
					contains := a.Have(
						"The local base contains the extension on a large set",
						"{z:D | E.carrier ⊆ S.base(z).carrier} ∈ S.filter",
						By(local, extension[0], At(tensor_window.LocalLimitSystemDef, H, p, a.Term("κ / &b"), S)))
					rings := a.Have(
						"The base and the residue ring satisfy their local conditions",
						"{z:D | "+
							"    nf_host(S.base(z)) ∧ "+
							"    (∃t:real. &0 < t ∧ S.point(z) ∈ price_system(H, t, p)) ∧ "+
							"    window_ring_on(S, z)} ∈ "+
							"S.filter",
						By(system, At(tensor_window.WindowSystemOnDef, H, p, S)))
					groups := a.Have(
						"The residue group is finite abelian and admits the prescribed lift",
						"{z:D | "+
							"    abelian_group_on(window_group(S, z)) ∧ "+
							"    finite(window_group(S, z).carrier) ∧ "+
							"    power_lift_on(window_field(S, z), "+
							"        window_valuation(S, z), "+
							"        window_group(S, z), "+
							"        S.modulus(z), "+
							"        S.lift(z))} ∈ "+
							"S.filter",
						By(system, At(tensor_window.WindowSystemLimit, H, p, S)))
					limit := a.Have(
						"The local fields and prices form a probe limit system",
						"probe_limit_system(S.filter, window_field(S), window_valuation(S), window_price(S))",
						By(system, At(tensor_window.WindowSystemLimit, H, p, S)))
					functionals := a.Have(
						"The local valuations and prices give tensor functionals on a large set",
						"{z:D | tensor_functional(window_field(S, z), window_valuation(S, z), window_price(S, z))} ∈ "+
							"S.filter",
						By(
							limit,
							At(
								probe_limit.ProbeLimitSystemDef,
								a.Term("S.filter"),
								a.Term("window_field(S)"),
								a.Term("window_valuation(S)"),
								a.Term("window_price(S)"))))
					small := a.Have(
						"Push down the modulus valuation enough to bound the sum of all seeds",
						"{z:D | «modulusBound»(z)} ∈ S.filter",
						By(system, At(tensor_window.WindowSystemOnDef, H, p, S)))
					inputs := a.Have(
						"Realize the input valuations simultaneously including the guard",
						"{z:D | «inputValues»(z)} ∈ S.filter",
						By(
							filter,
							levelClauses[0],
							At(multipliers, S, U, a.Term("λj:num. conv_scores(g, ρ, m, j) / (&2 * &b)"), a.Term("s + 1"))))
					outputs := a.Have(
						"Realize all interior output valuations simultaneously",
						"{z:D | «outputValues»(z)} ∈ S.filter",
						By(
							filter,
							levelClauses[1],
							At(
								multipliers,
								S,
								W,
								a.Term("λj:num. (conv_scores(g, ρ, m, j) - h * (&(m + j) * ρ)) / &b"),
								s)))
					combine := a.Have(
						"The local data suffice at each common index",
						Statement{
							Binders: "∀z:D.",
							Hypotheses: []string{
								"tensor_functional(window_field(S, z), window_valuation(S, z), window_price(S, z))",
								"abelian_group_on(window_group(S, z)) ∧ " +
									"finite(window_group(S, z).carrier) ∧ " +
									"power_lift_on(window_field(S, z), " +
									"    window_valuation(S, z), " +
									"    window_group(S, z), " +
									"    S.modulus(z), " +
									"    S.lift(z))",
								"nf_host(S.base(z)) ∧ " +
									"(∃t:real. &0 < t ∧ S.point(z) ∈ price_system(H, t, p)) ∧ " +
									"window_ring_on(S, z)",
								"S.point(z) = y",
								"E.carrier ⊆ S.base(z).carrier",
								"«inputValues»(z)",
								"«outputValues»(z)",
								"«modulusBound»(z)",
							},
							Conclusion: "«admissible»(z)",
						},
						Derive(func(a *Argument) {
							z := a.Fix("z")
							facts := a.Conjuncts(
								a.Assume(),
								"The price gives a tensor functional",
								"The group is abelian",
								"Its carrier is finite",
								"The prescribed lift is admissible",
								"The base is a number field",
								"The point is priced",
								"The ring conditions hold",
								"The point is the chosen one",
								"The extension lies in the base",
								"All input valuations are exact",
								"All output valuations are exact",
								"The modulus valuation meets the seed bound")
							block := a.Have(
								"The index carries the window data",
								"window_block_on(S, z)",
								Simp(Fwd(WindowBlockOnDef)),
								By(facts[0], facts[6], facts[2], facts[1], facts[3]))
							price := a.Have(
								"Recover the price at the fixed scale",
								"S.point(z) ∈ price_system(H, κ / &b, p)",
								By(Normalized, facts[7], point[0]))
							localRoot := a.Have(
								"The chosen root lies in the local base",
								"∃π:complex. π ∈ S.base(z).carrier ∧ monoid_pow(complex_mul, &1, π, b) = &p",
								Derive(func(a *Argument) {
									a.Take(w)
									a.Show(
										"Use the common extension",
										BySets(extension[2], extension[1], facts[8]))
								}))
							negative := a.Have(
								"Every input multiplier is a nonzero scalar of negative valuation",
								Statement{
									Binders:    "∀x j:num.",
									Hypotheses: []string{"x < 2 * k", "j < s + 1"},
									Conclusion: "U(j, z) ∈ window_field(S, z).carrier ∧ " +
										"U(j, z) ≠ window_field(S, z).zero ∧ " +
										"window_valuation(S, z)(U(j, z)) < &0",
								},
								Derive(func(a *Argument) {
									x := a.Fix("x")
									j := a.Fix("j")
									indices := a.Assume()
									a.Show(
										"The input score is strictly positive",
										ByArith(indices, At(facts[9], j), At(scores, x, j)))
								}))
							inputScores := a.Simplified(facts[9], Fwd(ConvScoresDef))
							outputScores := a.Simplified(facts[10], Fwd(ConvScoresDef))
							levelsAt := a.Have(
								"The index carries the levels of the multipliers",
								"block_levels(S, z, U, W, k, s, m, g, ρ, h, b)",
								Simp(Fwd(BlockLevelsDef)),
								By(negative, inputScores, outputScores))
							ring := a.Have(
								"The residue ring is a commutative ring",
								"comm_ring_on(S.ring(z))",
								By(facts[6], At(tensor_window.WindowRingOnDef, S, z)))
							carrier := a.Have(
								"Its additive group has the same carrier",
								"window_group(S, z).carrier = S.ring(z).carrier",
								By(tensor_window.WindowGroupDef, module_record.AdditiveGroupDef, group.GroupCarrierDef))
							zero := a.Have(
								"The ring zero is a residue group element",
								"S.ring(z).zero ∈ window_group(S, z).carrier",
								By(carrier, comm_ring.ZeroIn.Read(ring)))
							ratios := a.Have(
								"Each output multiplier and its quotient by the input have negative valuation",
								"«quotients»(z)",
								By(
									At(negativeRatio, S, z, U, W, k, s, m, b, h, g, ρ),
									facts[0],
									levelsAt,
									blocks,
									dilation,
									steps[2],
									height,
									steps[0],
									steps[1]))
							ordinary := a.Have(
								"The convolution probes have small seeds",
								Statement{
									Binders:    "∀r:num.",
									Hypotheses: []string{"r < conv_output_count(k, s)"},
									Conclusion: "probe_on(window_field(S, z), " +
										"    window_valuation(S, z), " +
										"    window_group(S, z), " +
										"    conv_hull(I₁, I₂), " +
										"    conv_query(S, z, W, I₁, I₂, s, g, r)) ∧ " +
										"probe_seed_value(window_field(S, z), " +
										"    window_price(S, z), " +
										"    conv_query(S, z, W, I₁, I₂, s, g, r)) ≤ " +
										"«perProbe»",
								},
								By(
									At(outputBatch, S, z, U, W, I1, I2, k, s, g, loss),
									block,
									steps[3],
									blocks,
									tolerance,
									sectors,
									facts[11],
									ratios))
							auxiliary := a.Have(
								"The ratio probes satisfy the same individual bound",
								Statement{
									Binders:    "∀r:num.",
									Hypotheses: []string{"r < 2 * k * s"},
									Conclusion: "probe_on(window_field(S, z), " +
										"    window_valuation(S, z), " +
										"    window_group(S, z), " +
										"    conv_sector(k, I₁, I₂, div(r, s)), " +
										"    «ratioQuery»(z, r)) ∧ " +
										"probe_seed_value(window_field(S, z), window_price(S, z), «ratioQuery»(z, r)) ≤ «perProbe»",
								},
								By(
									At(quotientBatch, S, z, U, W, I1, I2, k, s, g, loss),
									block,
									steps[3],
									blocks,
									tolerance,
									sectors,
									facts[11],
									ratios))
							valid := a.Have(
								"The convolution probes are admissible",
								Statement{
									Binders:    "∀r:num.",
									Hypotheses: []string{"r < conv_output_count(k, s)"},
									Conclusion: "probe_on(window_field(S, z), " +
										"    window_valuation(S, z), " +
										"    window_group(S, z), " +
										"    conv_hull(I₁, I₂), " +
										"    conv_query(S, z, W, I₁, I₂, s, g, r))",
								},
								By(ordinary))
							extra := a.Have(
								"The ratio probes are admissible",
								Statement{
									Binders:    "∀r:num.",
									Hypotheses: []string{"r < 2 * k * s"},
									Conclusion: "probe_on(window_field(S, z), " +
										"    window_valuation(S, z), " +
										"    window_group(S, z), " +
										"    conv_sector(k, I₁, I₂, div(r, s)), " +
										"    «ratioQuery»(z, r))",
								},
								By(auxiliary))
							budget := a.Have(
								"The two lists together spend at most one quarter of the tolerance on seeds",
								"Σ_{r<conv_output_count(k, s)} probe_seed_value(window_field(S, z), window_price(S, z), conv_query(S, z, W, I₁, I₂, s, g, r)) + "+
									"Σ_{r<2 * k * s} probe_seed_value(window_field(S, z), window_price(S, z), «ratioQuery»(z, r)) ≤ "+
									"loss / &4",
								By(
									At(
										seedBound,
										k,
										s,
										loss,
										a.Term(
											"λr:num. "+
												"    probe_seed_value(window_field(S, z), "+
												"        window_price(S, z), "+
												"        conv_query(S, z, W, I₁, I₂, s, g, r))"),
										a.Term("λr:num. probe_seed_value(window_field(S, z), window_price(S, z), «ratioQuery»(z, r))")),
									blocks,
									steps[3],
									tolerance,
									auxiliary,
									ordinary))
							fresh := a.Have(
								"The input list carries the residue alphabet on both blocks",
								"cone_context_on(window_field(S, z), "+
									"    window_valuation(S, z), "+
									"    conv_inputs(S, z, U, I₁, I₂, k, s, g)) ∧ "+
									"2 * k ≤ conv_inputs(S, z, U, I₁, I₂, k, s, g).arity ∧ "+
									"(∀i:num. "+
									"    i < 2 * k ⇒ "+
									"    conv_inputs(S, z, U, I₁, I₂, k, s, g).alphabet(i) = window_group(S, z).carrier ∧ "+
									"    conv_inputs(S, z, U, I₁, I₂, k, s, g).sector(i) = conv_sector(k, I₁, I₂, i))",
								By(At(inputContext, S, z, U, I1, I2, k, s, g), block, zero, negative, widths))
							context := a.Conjuncts(
								fresh,
								"The input list is a context",
								"There are enough variables",
								"Each has its assigned alphabet and sector")
							attached := a.Have(
								"Attach the convolution probes",
								"cone_context_on(window_field(S, z), window_valuation(S, z), «outputs»(z))",
								By(
									At(outputContext, a.Term("conv_inputs(S, z, U, I₁, I₂, k, s, g)"), S, z, W, I1, I2, k, s, g),
									facts[0],
									context[0],
									context[1],
									context[2],
									valid,
									ring,
									carrier,
									sectors))
							full := a.Have(
								"Then attach the ratio probes",
								"cone_context_on(window_field(S, z), "+
									"    window_valuation(S, z), "+
									"    conv_attached(S, z, U, W, I₁, I₂, k, s, g))",
								By(At(quotientContext, S, z, U, W, I1, I2, k, s, g), facts[0], attached, zero, extra))
							a.Show(
								"Collect the window data, the levels, the contexts, the seed bound and the price system",
								By(block, levelsAt, context[0], attached, full, zero, extra, budget, facts[4], price, localRoot))
						}))
					a.Show(
						"Intersect the eight large sets supporting the construction",
						By(
							filter,
							combine,
							outputs,
							inputs,
							point[1],
							small,
							contains,
							groups,
							rings,
							functionals,
							At(
								intersection,
								a.Term("S.filter"),
								a.Term("λz:D. tensor_functional(window_field(S, z), window_valuation(S, z), window_price(S, z))"),
								a.Term(
									"λz:D. "+
										"    abelian_group_on(window_group(S, z)) ∧ "+
										"    finite(window_group(S, z).carrier) ∧ "+
										"    power_lift_on(window_field(S, z), "+
										"        window_valuation(S, z), "+
										"        window_group(S, z), "+
										"        S.modulus(z), "+
										"        S.lift(z))"),
								a.Term(
									"λz:D. "+
										"    nf_host(S.base(z)) ∧ "+
										"    (∃t:real. &0 < t ∧ S.point(z) ∈ price_system(H, t, p)) ∧ "+
										"    window_ring_on(S, z)"),
								a.Term("λz:D. S.point(z) = y"),
								a.Term("λz:D. E.carrier ⊆ S.base(z).carrier"),
								a.Term("λz:D. «inputValues»(z)"),
								a.Term("λz:D. «outputValues»(z)"),
								a.Term("λz:D. «modulusBound»(z)"),
								a.Term("λz:D. «admissible»(z)"))))
				}))
			strict := a.Have(
				"The tolerance turns the pointwise bound into a strict inequality",
				"∀z:D. «admissible»(z) ∧ «densityEvent»(z) ∧ «actions»(z) ⇒ «gain» < «cost»(z) + loss + e",
				Derive(func(a *Argument) {
					z := a.Fix("z")
					all := a.Assume()
					bound := a.Have(
						"The pointwise bound at the index",
						"«gain» ≤ «cost»(z) + loss",
						By(all, At(pointwise, z)))
					a.Show(
						"Add the positive tolerance",
						ByArith(errorPos, bound))
				}))
			a.Show(
				"Use the pointwise gain where the three events meet",
				By(
					filter,
					ready,
					density,
					action,
					strict,
					At(
						ultrafilter.UltraLargeOfThree,
						a.Term("S.filter"),
						a.Term("{z:D | «admissible»(z)}"),
						a.Term("{z:D | «densityEvent»(z)}"),
						a.Term("{z:D | «actions»(z)}"),
						a.Term("{z:D | «gain» < «cost»(z) + loss + e}"))))
		})
	}),
})}
