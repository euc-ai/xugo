package convolution_window

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/ultrametric_log_abs"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/gauss_extension"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/plane_sector"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_functional"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_window"
	"github.com/euc-ai/xugo/library/registry"
)

// MultiplierRatio — at a site v of an active line, the correction
// ratio of the block, the output multiplier of the line divided by the
// square of its input multiplier, is a nonzero scalar whose valuation is
// h · (m + ι(v)) · ρ / b, and so nonnegative: inverting the input
// multiplier negates its valuation, the product law adds the three, and the
// quadratic score of the line cancels between the output and the two inputs.
var MultiplierRatio = multiplierRatioThm{family.Add(registry.ProofEntry{
	Name: "MultiplierRatio",
	Key:  "prop_534ea1cf81d76c0a",
	Reading: "ι is the index of the line of a site, as the stages of the restriction read it; " +
		"block_levels fixes the valuation of U(j, z) at minus the score of the line over 2b and that " +
		"of W(j, z) at minus the score less h · (m + j) · ρ, over b, so the ratio has valuation h · " +
		"(m + j) · ρ / b at j = ι(v). Only the lines below s carry an output multiplier.",
	Build: family.Theorem(Statement{
		Binders: "∀S:window_system(D). " +
			"∀z:D. " +
			"∀U W:(num → D → rational_function(complex)). " +
			"∀k s m b:num. " +
			"∀h g ρ:real. " +
			"∀ι:((num → real) → num). " +
			"∀v:(num → real).",
		Hypotheses: []string{
			"tensor_functional(window_field(S, z), window_valuation(S, z), window_price(S, z))",
			"block_levels(S, z, U, W, k, s, m, g, ρ, h, b)",
			"0 < k",
			"0 < b",
			"0 < m",
			"&0 < h",
			"&0 < ρ",
			"ι(v) < s",
		},
		Conclusion: "conv_ratio(S, z, U, W, ι, v) ∈ window_field(S, z).carrier ∧ " +
			"conv_ratio(S, z, U, W, ι, v) ≠ window_field(S, z).zero ∧ " +
			"window_valuation(S, z)(conv_ratio(S, z, U, W, ι, v)) = h * (&(m + ι(v)) * ρ) / &b ∧ " +
			"&0 ≤ window_valuation(S, z)(conv_ratio(S, z, U, W, ι, v))",
		Abbrev: Abbrev{
			{Name: "inverse", Text: "window_field(S, z).inv(U(ι(v), z))"},
			{Name: "correction", Text: "window_field(S, z).mul(W(ι(v), z), «inverse»)"},
			{Name: "ratio", Text: "window_field(S, z).mul(«correction», «inverse»)"},
		},
	}, func(
		arg *Argument,
		S *Expr[WindowSystem[D]],
		z *Expr[D],
		U, W *Arrow2[Nat, D, blockScalar],
		k, s, m, b *Expr[Nat],
		h, g, ρ *Expr[Real],
		ι *Arrow[Fun[Nat, Real], Nat],
		v *Expr[Fun[Nat, Real]],
		functional, levels, kPos, bPos, mPos, height, spacing, line Fact,
	) {
		valuation := tensor_functional.TensorFunctionalValuation.Read(functional)
		fieldLaw := ultrametric_log_abs.LogAbsField.Read(valuation)
		ring := field.RingOn.Read(fieldLaw)
		data := arg.Conjuncts(
			arg.Unfolded(levels, BlockLevelsDef),
			"Every input multiplier is a nonzero scalar of negative valuation",
			"The input valuations are the scores over 2b",
			"Every output multiplier is a nonzero scalar at its prescribed valuation")
		inputs, inputValue, outputValue := data[0], data[1], data[2]
		j := arg.TermAs[Nat]("ι(v)")
		arg.Do(Simp(Fwd(ConvRatioDef)))
		input := arg.Have(
			"The input multiplier of the line is a nonzero scalar",
			"U(ι(v), z) ∈ window_field(S, z).carrier ∧ U(ι(v), z) ≠ window_field(S, z).zero",
			ByArith(line, kPos, inputs.At(arg.TermAs[Nat]("0"), j)))
		output := arg.Have(
			"The output multiplier of the line is a nonzero scalar",
			"W(ι(v), z) ∈ window_field(S, z).carrier ∧ W(ι(v), z) ≠ window_field(S, z).zero",
			By(line, outputValue.At(j)))
		inverse := arg.Have(
			"Inverting the input multiplier negates its valuation",
			"«inverse» ∈ window_field(S, z).carrier ∧ "+
				"«inverse» ≠ window_field(S, z).zero ∧ "+
				"window_valuation(S, z)(«inverse») = -window_valuation(S, z)(U(ι(v), z))",
			By(
				input,
				At(field.InvIn.Read(fieldLaw), arg.Term("U(ι(v), z)")),
				At(field.InvEqZeroOn.Read(fieldLaw), arg.Term("U(ι(v), z)")),
				At(ultrametric_log_abs.LogAbsInverse.Read(valuation), arg.Term("U(ι(v), z)"))))
		first := arg.Have(
			"Divide the output multiplier by the input multiplier once",
			"«correction» ∈ window_field(S, z).carrier ∧ "+
				"«correction» ≠ window_field(S, z).zero ∧ "+
				"window_valuation(S, z)(«correction») = "+
				"window_valuation(S, z)(W(ι(v), z)) + window_valuation(S, z)(«inverse»)",
			By(
				output,
				inverse,
				At(field.MulEqZeroOn.Read(fieldLaw), arg.Term("W(ι(v), z)"), arg.Term("«inverse»")),
				At(comm_ring.MulIn.Read(ring), arg.Term("W(ι(v), z)"), arg.Term("«inverse»")),
				At(
					ultrametric_log_abs.LogAbsProduct.Read(valuation), arg.Term("W(ι(v), z)"), arg.Term("«inverse»"))))
		second := arg.Have(
			"Divide by the input multiplier a second time",
			"«ratio» ∈ window_field(S, z).carrier ∧ "+
				"«ratio» ≠ window_field(S, z).zero ∧ "+
				"window_valuation(S, z)(«ratio») = "+
				"window_valuation(S, z)(«correction») + window_valuation(S, z)(«inverse»)",
			By(
				first,
				inverse,
				At(field.MulEqZeroOn.Read(fieldLaw), arg.Term("«correction»"), arg.Term("«inverse»")),
				At(comm_ring.MulIn.Read(ring), arg.Term("«correction»"), arg.Term("«inverse»")),
				At(
					ultrametric_log_abs.LogAbsProduct.Read(valuation),
					arg.Term("«correction»"),
					arg.Term("«inverse»"))))
		arg.Show(
			"Substitute the two scores of the line and cancel their common term",
			ByArith(
				outputValue.At(j),
				inputValue.At(j),
				line,
				bPos,
				mPos,
				height,
				spacing,
				inverse,
				first,
				second))
	}),
})}

// BlockPrices — the price data of the multidegree block of a
// window block at its active sites: the price of the local point is a
// functional, the sites conv_sites are a nonempty set in the plane holding
// the active sites, the label tables of the active sites support the backed
// tensor, every product of integral changes acts isometrically on them with
// compensation off the active sites, the matrix units of each active site
// are spanned at the span cost, and the sum over the active sites of the
// corrected gains attains the gain of the block less a / 2 per copy. The
// correction ratio of each active line is evaluated by
// MultiplierRatio, the label tables of the grid restrict to the
// active sites through their index, the uniform span estimate is read at the
// local point and the chosen root of p, and the sum of the line scores is
// reindexed by the depth map.
var BlockPrices = blockPricesThm{family.Add(registry.ProofEntry{
	Name: "BlockPrices",
	Key:  "prop_55f1197dc89ff0c4",
	Reading: "The hypotheses on Q and ψ are the label tables of the block at a level l " +
		"above its degrees, on all s + 1 lines, as MultidegreeBlockActionCompensated gives " +
		"them at an index of the window system; the degree estimate is the conclusion of " +
		"DensityGain at the degrees d and the common lower bounds M of its lines; the uniform " +
		"span estimate is the product span bound at the constant C, read here at the price " +
		"system of the block. The conclusion is what RestrictionPrice reads at the active sites.",
	Build: family.Sections(Statement{
		Binders: "∀S:window_system(D). " +
			"∀z:D. " +
			"∀U W:(num → D → rational_function(complex)). " +
			"∀I₁ I₂:prod(real, real). " +
			"∀k s m b:num. " +
			"∀h g ρ r:real. " +
			"∀B n l:num. " +
			"∀d:(num → num → num). " +
			"∀Q:((num → real) → set(num → num)). " +
			"∀ψ:((num → real) → (num → num) → num → num → num). " +
			"∀ι:((num → real) → num). " +
			"∀p:num. " +
			"∀H:(site_tensor(complex, num → real) → real). " +
			"∀a κ C:real. " +
			"∀M:(num → num).",
		Hypotheses: []string{
			"adelic_comparison(H)",
			"nat_prime(p)",
			"nf_host(S.base(z))",
			"S.point(z) ∈ price_system(H, κ / &b, p)",
			"&0 < κ / &b",
			"∃π:complex. π ∈ S.base(z).carrier ∧ monoid_pow(complex_mul, &1, π, b) = &p",
			"tensor_functional(window_field(S, z), window_valuation(S, z), window_price(S, z))",
			"block_levels(S, z, U, W, k, s, m, g, ρ, h, b)",
			"0 < k",
			"0 < m",
			"0 < b",
			"&0 < h",
			"&0 < ρ",
			"0 < n",
			"∀j:num. j < s ⇒ ι(conv_depth(g, j)) = j",
			"site_tensor_on(field_ring(window_field(S, z)), conv_sites(k, s, g, r, I₁, I₂), «backed»)",
			"site_nonzero(field_ring(window_field(S, z)), «backed»)",
			"∀j:num. " +
				"    j < s + 1 ⇒ " +
				"    finite(Q(conv_depth(g, j))) ∧ " +
				"    Q(conv_depth(g, j)) ⊆ «backed».labels(conv_depth(g, j)) ∧ " +
				"    injective_on(Q(conv_depth(g, j)), ψ(conv_depth(g, j))) ∧ " +
				"    image(ψ(conv_depth(g, j)), Q(conv_depth(g, j))) = " +
				"    indexed_functions({a₂:num | a₂ < 2 * k}, " +
				"        λa₂:num. λc:num. 0, " +
				"        λa₂:num. weak_compositions(n, d(a₂, j))) ∧ " +
				"    (∀α:(num → num). ∀a₂ c:num. " +
				"        α ∈ Q(conv_depth(g, j)) ∧ a₂ < 2 * k ∧ c < n ⇒ " +
				"        ψ(conv_depth(g, j), α, a₂, c) = " +
				"        label_unpack(α, c * conv_leg_count(k, s) + conv_leg(k, s, a₂, j) + 1, 0))",
			"∀y:((num → real) → num → num). ∀j:num. " +
				"    «backed».coeff(y) ≠ window_field(S, z).zero ∧ j < s + 1 ⇒ " +
				"    y(conv_depth(g, j)) ∈ Q(conv_depth(g, j))",
			"∀f:(num → num → num → rational_function(complex)). " +
				"    (∀a₂:num. a₂ < 2 * k ⇒ f(a₂) ∈ «changes») ⇒ " +
				"    (∀j:num. " +
				"        j < s + 1 ⇒ " +
				"        valued_isometry(window_field(S, z), " +
				"            window_valuation(S, z), " +
				"            Q(conv_depth(g, j)), " +
				"            «actions»(f, conv_depth(g, j)))) ∧ " +
				"    (∀L:set(num). " +
				"        L ⊆ {j:num | j < s + 1} ⇒ " +
				"        site_compensated(window_field(S, z), " +
				"            window_valuation(S, z), " +
				"            conv_sites(k, s, g, r, I₁, I₂) ∖ {conv_depth(g, j) | j:num | j ∈ L}, " +
				"            site_act(field_ring(window_field(S, z)), " +
				"                {conv_depth(g, j) | j:num | j ∈ L}, " +
				"                Q, " +
				"                «actions»(f), " +
				"                «backed»), " +
				"            «backed») ∧ " +
				"        site_compensated(window_field(S, z), " +
				"            window_valuation(S, z), " +
				"            conv_sites(k, s, g, r, I₁, I₂) ∖ {conv_depth(g, j) | j:num | j ∈ L}, " +
				"            «backed», " +
				"            site_act(field_ring(window_field(S, z)), " +
				"                {conv_depth(g, j) | j:num | j ∈ L}, " +
				"                Q, " +
				"                «actions»(f), " +
				"                «backed»)))",
			"(∀v j:num. v < 2 * k ∧ j < s ⇒ M(j) ≤ d(v, j)) ∧ &n * («gain» - a / &2) ≤ Σ_{j<s} «lineScore»(j)",
			"∀H₂:(site_tensor(complex, num → real) → real). " +
				"∀t:real. " +
				"∀z₂:prod(set(complex), site_tensor(complex, num → real) → real). " +
				"∀E:field_ops(complex). " +
				"∀d₂:num. " +
				"∀w:(num → real). " +
				"∀e:num. " +
				"∀π:complex. " +
				"∀n₂ N:num. " +
				"∀m₂:(num → num). " +
				"∀Q₂:set(num → num). " +
				"∀ψ₂:((num → num) → num → num → num). " +
				"    adelic_comparison(H₂) ∧ " +
				"    &0 < t ∧ " +
				"    z₂ ∈ price_system(H₂, t, p) ∧ " +
				"    nf_host(E) ∧ " +
				"    0 < e ∧ " +
				"    π ∈ E.carrier ∧ " +
				"    monoid_pow(complex_mul, &1, π, e) = &p ∧ " +
				"    0 < n₂ ∧ " +
				"    finite(Q₂) ∧ " +
				"    injective_on(Q₂, ψ₂) ∧ " +
				"    image(ψ₂, Q₂) = " +
				"    indexed_functions({a₂:num | a₂ < N}, " +
				"        λa₂:num. λc:num. 0, " +
				"        λa₂:num. weak_compositions(n₂, m₂(a₂))) ⇒ " +
				"    matrix_unit_span(multivariate_rational_field(E, d₂), " +
				"        gauss_valuation(E, d₂, snd(z₂), w), " +
				"        Q₂, " +
				"        {λα:(num → num). λγ:(num → num). " +
				"            module_sum(multivariate_rational_field(E, d₂).mul, " +
				"                multivariate_rational_field(E, d₂).one, " +
				"                {a₂:num | a₂ < N}, " +
				"                λa₂:num. " +
				"                    monomial_action(multivariate_rational_field(E, d₂), " +
				"                        n₂, " +
				"                        g₂(a₂), " +
				"                        ψ₂(α, a₂), " +
				"                        ψ₂(γ, a₂))) | " +
				"        g₂:num → num → num → rational_function(complex) | " +
				"        ∀a₂:num. " +
				"            a₂ < N ⇒ " +
				"            g₂(a₂) ∈ " +
				"            integral_changes(E, " +
				"                tensor_valuation_ring(E, fst(z₂) ∩ E.carrier).carrier, " +
				"                d₂, " +
				"                n₂)}, " +
				"        C * (t * log(&p)) * Σ_{a₂<N} (&n₂ * (&1 + log(&1 + &m₂(a₂) / &n₂)) + &m₂(a₂) / &e))",
		},
		Conclusion: "price_system_functional(H, snd(S.point(z))) ∧ " +
			"conv_sites(k, s, g, r, I₁, I₂) ⊆ vec_plane ∧ " +
			"conv_sites(k, s, g, r, I₁, I₂) ≠ ∅ ∧ " +
			"conv_active(s, g) ⊆ conv_sites(k, s, g, r, I₁, I₂) ∧ " +
			"(∀v:(num → real). v ∈ conv_active(s, g) ⇒ Q(v) ⊆ «backed».labels(v)) ∧ " +
			"(∀y:((num → real) → num → num). ∀v:(num → real). " +
			"    «backed».coeff(y) ≠ window_field(S, z).zero ∧ v ∈ conv_active(s, g) ⇒ y(v) ∈ Q(v)) ∧ " +
			"(∀Z:((num → real) → (num → num) → (num → num) → rational_function(complex)). " +
			"    Z ∈ «family» ⇒ " +
			"    (∀v:(num → real). " +
			"        v ∈ conv_active(s, g) ⇒ " +
			"        valued_isometry(window_field(S, z), window_valuation(S, z), Q(v), Z(v))) ∧ " +
			"    site_compensated(window_field(S, z), " +
			"        window_valuation(S, z), " +
			"        conv_sites(k, s, g, r, I₁, I₂) ∖ conv_active(s, g), " +
			"        site_act(field_ring(window_field(S, z)), conv_active(s, g), Q, Z, «backed»), " +
			"        «backed») ∧ " +
			"    site_compensated(window_field(S, z), " +
			"        window_valuation(S, z), " +
			"        conv_sites(k, s, g, r, I₁, I₂) ∖ conv_active(s, g), " +
			"        «backed», " +
			"        site_act(field_ring(window_field(S, z)), conv_active(s, g), Q, Z, «backed»))) ∧ " +
			"(∀v:(num → real). " +
			"    v ∈ conv_active(s, g) ⇒ " +
			"    matrix_unit_span(window_field(S, z), " +
			"        window_valuation(S, z), " +
			"        Q(v), " +
			"        {Z(v) | " +
			"            Z:(num → real) → (num → num) → (num → num) → rational_function(complex) | " +
			"            Z ∈ «family»}, " +
			"        «spanCost»(v))) ∧ " +
			"finite(conv_active(s, g)) ∧ " +
			"(∀v:(num → real). " +
			"    v ∈ conv_active(s, g) ⇒ " +
			"    conv_ratio(S, z, U, W, ι, v) ∈ window_field(S, z).carrier ∧ " +
			"    conv_ratio(S, z, U, W, ι, v) ≠ window_field(S, z).zero ∧ " +
			"    &0 ≤ window_valuation(S, z)(conv_ratio(S, z, U, W, ι, v)) ∧ " +
			"    (∀x:num. x < 2 * k ⇒ M(ι(v)) ≤ d(x, ι(v))) ∧ " +
			"    finite(Q(v)) ∧ " +
			"    injective_on(Q(v), ψ(v)) ∧ " +
			"    image(ψ(v), Q(v)) = " +
			"    indexed_functions({x:num | x < 2 * k}, " +
			"        λx:num. λc:num. 0, " +
			"        λx:num. weak_compositions(n, d(x, ι(v))))) ∧ " +
			"&n * («gain» - a / &2) ≤ Σ_{v∈conv_active(s, g)} «siteScore»(v)",
		Abbrev: Abbrev{
			// The multidegree block of the window block at the degrees d, backed
			// at the level l and the radius r.
			{Name: "block", Text: "multidegree_block(window_field(S, z), " +
				"    cone_copies(window_field(S, z), conv_inputs(S, z, U, I₁, I₂, k, s, g), n), " +
				"    λq:num. {c * conv_leg_count(k, s) + 2 * k + 3 * q + 1 | c:num | c < n}, " +
				"    λq:num. d(div(q, s + 1), rem(q, s + 1)), " +
				"    conv_query_count(k, s))"},
			{Name: "backed", Text: "cone_backed(window_field(S, z), " +
				"    cone_truncate(window_field(S, z), l, «block»), " +
				"    r)"},
			// The integral changes of the n variables of an input, the action of a
			// family f of them on the labels of a site, and the family of these actions.
			{Name: "changes", Text: "integral_changes(S.base(z), " +
				"    tensor_valuation_ring(S.base(z), fst(S.point(z)) ∩ S.base(z).carrier).carrier, " +
				"    S.variables(z), " +
				"    n)"},
			{Name: "actions", Text: "λf:(num → num → num → rational_function(complex)). " +
				"λv:(num → real). " +
				"λα:(num → num). " +
				"λγ:(num → num). " +
				"    module_sum(window_field(S, z).mul, " +
				"        window_field(S, z).one, " +
				"        {u:num | u < 2 * k}, " +
				"        λu:num. monomial_action(window_field(S, z), n, f(u), ψ(v, α, u), ψ(v, γ, u)))"},
			{Name: "family", Text: "{λv:(num → real). λα:(num → num). λγ:(num → num). " +
				"    «actions»(f, v, α, γ) | " +
				"f:num → num → num → rational_function(complex) | " +
				"∀x:num. x < 2 * k ⇒ f(x) ∈ «changes»}"},
			// The gain of the block, the span cost of a site, and the corrected
			// gain of a site and of a line.
			{Name: "mean", Text: "&k * (&1 - &binomial(2 * k, k) / &4 ^ k)"},
			{Name: "gain", Text: "&2 * " +
				"min(sector_width(I₁, {depth_site(&1)}), sector_width(I₂, {depth_site(&1)})) * " +
				"h * " +
				"«mean» * " +
				"Σ_{j<s} &(m + j) * " +
				"ρ * " +
				"(&1 / (&(m + j) * ρ) - &1 / (&(m + (j + 1)) * ρ))"},
			{Name: "spanCost", Text: "λv:(num → real). " +
				"    C * " +
				"    (κ / &b * log(&p)) * " +
				"    Σ_{x<2 * k} (&n * (&1 + log(&1 + &d(x, ι(v)) / &n)) + &d(x, ι(v)) / &b)"},
			{Name: "siteScore", Text: "λv:(num → real). " +
				"    &n * " +
				"    window_valuation(S, z)(conv_ratio(S, z, U, W, ι, v)) * " +
				"    (&M(ι(v)) * «mean» / (&n + &k) - &k - &B) - " +
				"    «spanCost»(v)"},
			{Name: "lineScore", Text: "λj:num. " +
				"    &n * (h * (&(m + j) * ρ) / &b) * (&M(j) * «mean» / (&n + &k) - &k - &B) - " +
				"    C * (κ / &b * log(&p)) * Σ_{x<2 * k} (&n * (&1 + log(&1 + &d(x, j) / &n)) + &d(x, j) / &b)"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		depthSum := ctx.Lemma(Statement{
			Binders: "∀S:window_system(D). " +
				"∀z:D. " +
				"∀U W:(num → D → rational_function(complex)). " +
				"∀I₁ I₂:prod(real, real). " +
				"∀k s m b:num. " +
				"∀h g ρ:real. " +
				"∀B n:num. " +
				"∀d:(num → num → num). " +
				"∀ι:((num → real) → num). " +
				"∀p:num. " +
				"∀a κ C:real. " +
				"∀M:(num → num).",
			Hypotheses: []string{
				"∀j:num. " +
					"    j < s ⇒ " +
					"    window_valuation(S, z)(conv_ratio(S, z, U, W, ι, conv_depth(g, j))) = h * (&(m + j) * ρ) / &b",
				"∀j:num. j < s ⇒ ι(conv_depth(g, j)) = j",
				"(∀v j:num. v < 2 * k ∧ j < s ⇒ M(j) ≤ d(v, j)) ∧ &n * («gain» - a / &2) ≤ Σ_{j<s} «lineScore»(j)",
			},
			Conclusion: "finite(conv_active(s, g)) ∧ " +
				"&n * («gain» - a / &2) ≤ Σ_{v∈conv_active(s, g)} «siteScore»(v)",
		}, func(
			arg *Argument,
			S *Expr[WindowSystem[D]],
			z *Expr[D],
			U, W *Arrow2[Nat, D, blockScalar],
			I1, I2 *Expr[Prod[Real, Real]],
			k, s, m, b *Expr[Nat],
			h, g, ρ *Expr[Real],
			B, n *Expr[Nat],
			d *Arrow[Nat, Fun[Nat, Nat]],
			ι *Arrow[Fun[Nat, Real], Nat],
			p *Expr[Nat],
			a, κ, C *Expr[Real],
			M *Arrow[Nat, Nat],
			ratio, inverse, estimate Fact,
		) {
			image := arg.Have(
				"The active sites are the image of the active indices",
				"image(λj:num. conv_depth(g, j), {j:num | j < s}) = conv_active(s, g)",
				Simp(Fwd(ConvActiveDef)),
				BySets())
			injective := arg.Have(
				"The given inverse separates distinct indices",
				"injective_on({j:num | j < s}, λj:num. conv_depth(g, j))",
				BySets(
					inverse,
					At(functions.InjectiveOnDef, arg.Term("{j:num | j < s}"), arg.Term("λj:num. conv_depth(g, j)"))))
			arg.Show(
				"The active sites are finite, and their scores sum to the line scores",
				SplitConj(
					Case(
						"The active set is finite",
						By(
							image,
							At(num_segment.FiniteBelowStrict, s),
							At(finite_set.FiniteImage, arg.Term("λj:num. conv_depth(g, j)"), arg.Term("{j:num | j < s}")))),
					Case(
						"Carry the score estimate from indices to sites",
						Derive(func(arg *Argument) {
							reindexed := arg.Have(
								"Sum the site scores along the injective depth map",
								"Σ_{v∈conv_active(s, g)} «siteScore»(v) = Σ_{j<s} «siteScore»(conv_depth(g, j))",
								Derive(func(arg *Argument) {
									composed := arg.Have(
										"Pull the sum back along the depth map",
										"Σ_{v∈conv_active(s, g)} «siteScore»(v) = "+
											"sum({j:num | j < s}, (λv:(num → real). «siteScore»(v)) ∘ λj:num. conv_depth(g, j))",
										By(
											image,
											injective,
											At(
												real_sum.Image,
												arg.Term("{j:num | j < s}"),
												arg.Term("λj:num. conv_depth(g, j)"),
												arg.Term("λv:(num → real). «siteScore»(v)"))))
									arg.Show(
										"Evaluate the composition at every index",
										By(
											composed,
											At(
												functions.ComposeApply,
												arg.Term("λv:(num → real). «siteScore»(v)"),
												arg.Term("λj:num. conv_depth(g, j)"))))
								}))
							pointwise := arg.Have(
								"At the depth of a line the score is its prescribed summand",
								"∀j:num. j ∈ {j:num | j < s} ⇒ «siteScore»(conv_depth(g, j)) = «lineScore»(j)",
								Derive(func(arg *Argument) {
									j := arg.Fix("j")
									member := arg.Assume()
									within := arg.Have(
										"This index is active",
										"j < s",
										BySets(member))
									arg.Show(
										"Recover its index and substitute the valuation of the ratio",
										By(At(inverse, j), At(ratio, j), within))
								}))
							total := arg.Have(
								"The two sums over active indices are equal",
								"Σ_{j<s} «siteScore»(conv_depth(g, j)) = Σ_{j<s} «lineScore»(j)",
								By(
									pointwise,
									At(
										real_sum.Congruence,
										arg.Term("{j:num | j < s}"),
										arg.Term("λj:num. «siteScore»(conv_depth(g, j))"),
										arg.Term("λj:num. «lineScore»(j)"))))
							arg.Show(
								"Use the bound for the sum of line scores",
								By(reindexed, total, estimate))
						}))))
		})

		activeTables := ctx.Lemma(Statement{
			Binders: "∀S:window_system(D). " +
				"∀z:D. " +
				"∀U W:(num → D → rational_function(complex)). " +
				"∀I₁ I₂:prod(real, real). " +
				"∀k s m b:num. " +
				"∀h g ρ r:real. " +
				"∀n l:num. " +
				"∀d:(num → num → num). " +
				"∀Q:((num → real) → set(num → num)). " +
				"∀ψ:((num → real) → (num → num) → num → num → num). " +
				"∀ι:((num → real) → num). " +
				"∀M:(num → num).",
			Hypotheses: []string{
				"∀j:num. " +
					"    j < s + 1 ⇒ " +
					"    finite(Q(conv_depth(g, j))) ∧ " +
					"    Q(conv_depth(g, j)) ⊆ «backed».labels(conv_depth(g, j)) ∧ " +
					"    injective_on(Q(conv_depth(g, j)), ψ(conv_depth(g, j))) ∧ " +
					"    image(ψ(conv_depth(g, j)), Q(conv_depth(g, j))) = " +
					"    indexed_functions({a₂:num | a₂ < 2 * k}, " +
					"        λa₂:num. λc:num. 0, " +
					"        λa₂:num. weak_compositions(n, d(a₂, j))) ∧ " +
					"    (∀α:(num → num). ∀a₂ c:num. " +
					"        α ∈ Q(conv_depth(g, j)) ∧ a₂ < 2 * k ∧ c < n ⇒ " +
					"        ψ(conv_depth(g, j), α, a₂, c) = " +
					"        label_unpack(α, c * conv_leg_count(k, s) + conv_leg(k, s, a₂, j) + 1, 0))",
				"∀y:((num → real) → num → num). ∀j:num. " +
					"    «backed».coeff(y) ≠ window_field(S, z).zero ∧ j < s + 1 ⇒ " +
					"    y(conv_depth(g, j)) ∈ Q(conv_depth(g, j))",
				"∀j:num. j < s ⇒ ι(conv_depth(g, j)) = j",
				"∀v j:num. v < 2 * k ∧ j < s ⇒ M(j) ≤ d(v, j)",
				"∀j:num. " +
					"    j < s ⇒ " +
					"    conv_ratio(S, z, U, W, ι, conv_depth(g, j)) ∈ window_field(S, z).carrier ∧ " +
					"    conv_ratio(S, z, U, W, ι, conv_depth(g, j)) ≠ window_field(S, z).zero ∧ " +
					"    &0 ≤ window_valuation(S, z)(conv_ratio(S, z, U, W, ι, conv_depth(g, j)))",
			},
			Conclusion: "conv_active(s, g) ⊆ conv_sites(k, s, g, r, I₁, I₂) ∧ " +
				"(∀v:(num → real). v ∈ conv_active(s, g) ⇒ Q(v) ⊆ «backed».labels(v)) ∧ " +
				"(∀y:((num → real) → num → num). ∀v:(num → real). " +
				"    «backed».coeff(y) ≠ window_field(S, z).zero ∧ v ∈ conv_active(s, g) ⇒ y(v) ∈ Q(v)) ∧ " +
				"(∀v:(num → real). " +
				"    v ∈ conv_active(s, g) ⇒ " +
				"    conv_ratio(S, z, U, W, ι, v) ∈ window_field(S, z).carrier ∧ " +
				"    conv_ratio(S, z, U, W, ι, v) ≠ window_field(S, z).zero ∧ " +
				"    &0 ≤ window_valuation(S, z)(conv_ratio(S, z, U, W, ι, v)) ∧ " +
				"    (∀x:num. x < 2 * k ⇒ M(ι(v)) ≤ d(x, ι(v))) ∧ " +
				"    finite(Q(v)) ∧ " +
				"    injective_on(Q(v), ψ(v)) ∧ " +
				"    image(ψ(v), Q(v)) = " +
				"    indexed_functions({x:num | x < 2 * k}, " +
				"        λx:num. λc:num. 0, " +
				"        λx:num. weak_compositions(n, d(x, ι(v)))))",
		}, func(
			arg *Argument,
			S *Expr[WindowSystem[D]],
			z *Expr[D],
			U, W *Arrow2[Nat, D, blockScalar],
			I1, I2 *Expr[Prod[Real, Real]],
			k, s, m, b *Expr[Nat],
			h, g, ρ, r *Expr[Real],
			n, l *Expr[Nat],
			d *Arrow[Nat, Fun[Nat, Nat]],
			Q *Arrow[Fun[Nat, Real], Set[Fun[Nat, Nat]]],
			ψ *Arrow[Fun[Nat, Real], Fun[Fun[Nat, Nat], Fun[Nat, Fun[Nat, Nat]]]],
			ι *Arrow[Fun[Nat, Real], Nat],
			M *Arrow[Nat, Nat],
			tables, support, inverse, bounds, ratio Fact,
		) {
			extend := arg.Have(
				"Every active line belongs to the enlarged grid",
				"∀j:num. j < s ⇒ j < s + 1",
				ByArith())
			index := arg.Have(
				"Recover the line of each active site",
				"∀v:(num → real). v ∈ conv_active(s, g) ⇒ ι(v) < s ∧ v = conv_depth(g, ι(v))",
				Simp(Fwd(ConvActiveDef)),
				BySets(inverse))
			arg.Show(
				"Restrict the tables of the grid to the active sites through their index",
				SplitConjAll(
					Case(
						"Every active site belongs to the block",
						Simp(Fwd(ConvActiveDef), Fwd(ConvSitesDef)),
						BySets(extend)),
					Case(
						"The selected labels occur in the backed tensor",
						Derive(func(arg *Argument) {
							arg.Fix("v")
							active := arg.Simplified(arg.Assume(), Fwd(ConvActiveDef))
							j, chosen := arg.Obtain(
								"Represent the active site by a line",
								"∃j:num. j < s ∧ v = conv_depth(g, j)",
								BySets(active))
							line := arg.Conjuncts(
								chosen,
								"The index is active",
								"The line has the chosen site")
							arg.Do(line[1].Rw())
							arg.Show(
								"Use the labels from the complete grid",
								By(line[0], At(extend, j), At(tables, j)))
						})),
					Case(
						"Nonzero coefficients use selected labels",
						Derive(func(arg *Argument) {
							y := arg.Fix("y")
							v := arg.Fix("v")
							nonzero := arg.Assume()
							arg.Show(
								"Apply the support condition at the recovered index",
								By(At(index, v), At(extend, arg.Term("ι(v)")), nonzero, At(support, y, arg.Term("ι(v)"))))
						})),
					Case(
						"The table records the ratio and the bounds for every degree",
						Derive(func(arg *Argument) {
							v := arg.Fix("v")
							active := arg.Assume()
							arg.Show(
								"Read all three estimates at the same line",
								By(
									At(index, v),
									At(extend, arg.Term("ι(v)")),
									active,
									At(ratio, arg.Term("ι(v)")),
									At(tables, arg.Term("ι(v)")),
									bounds))
						}))))
		})

		spanBound := ctx.Lemma(Statement{
			Binders: "∀S:window_system(D). " +
				"∀z:D. " +
				"∀k s b:num. " +
				"∀g:real. " +
				"∀n:num. " +
				"∀d:(num → num → num). " +
				"∀Q:((num → real) → set(num → num)). " +
				"∀ψ:((num → real) → (num → num) → num → num → num). " +
				"∀ι:((num → real) → num). " +
				"∀p:num. " +
				"∀H:(site_tensor(complex, num → real) → real). " +
				"∀κ C:real.",
			Hypotheses: []string{
				"∀H₂:(site_tensor(complex, num → real) → real). " +
					"∀t:real. " +
					"∀z₂:prod(set(complex), site_tensor(complex, num → real) → real). " +
					"∀E:field_ops(complex). " +
					"∀d₂:num. " +
					"∀w:(num → real). " +
					"∀e:num. " +
					"∀π:complex. " +
					"∀n₂ N:num. " +
					"∀m₂:(num → num). " +
					"∀Q₂:set(num → num). " +
					"∀ψ₂:((num → num) → num → num → num). " +
					"    adelic_comparison(H₂) ∧ " +
					"    &0 < t ∧ " +
					"    z₂ ∈ price_system(H₂, t, p) ∧ " +
					"    nf_host(E) ∧ " +
					"    0 < e ∧ " +
					"    π ∈ E.carrier ∧ " +
					"    monoid_pow(complex_mul, &1, π, e) = &p ∧ " +
					"    0 < n₂ ∧ " +
					"    finite(Q₂) ∧ " +
					"    injective_on(Q₂, ψ₂) ∧ " +
					"    image(ψ₂, Q₂) = " +
					"    indexed_functions({a₂:num | a₂ < N}, " +
					"        λa₂:num. λc:num. 0, " +
					"        λa₂:num. weak_compositions(n₂, m₂(a₂))) ⇒ " +
					"    matrix_unit_span(multivariate_rational_field(E, d₂), " +
					"        gauss_valuation(E, d₂, snd(z₂), w), " +
					"        Q₂, " +
					"        {λα:(num → num). λγ:(num → num). " +
					"            module_sum(multivariate_rational_field(E, d₂).mul, " +
					"                multivariate_rational_field(E, d₂).one, " +
					"                {a₂:num | a₂ < N}, " +
					"                λa₂:num. " +
					"                    monomial_action(multivariate_rational_field(E, d₂), " +
					"                        n₂, " +
					"                        g₂(a₂), " +
					"                        ψ₂(α, a₂), " +
					"                        ψ₂(γ, a₂))) | " +
					"        g₂:num → num → num → rational_function(complex) | " +
					"        ∀a₂:num. " +
					"            a₂ < N ⇒ " +
					"            g₂(a₂) ∈ " +
					"            integral_changes(E, " +
					"                tensor_valuation_ring(E, fst(z₂) ∩ E.carrier).carrier, " +
					"                d₂, " +
					"                n₂)}, " +
					"        C * (t * log(&p)) * Σ_{a₂<N} (&n₂ * (&1 + log(&1 + &m₂(a₂) / &n₂)) + &m₂(a₂) / &e))",
				"adelic_comparison(H)",
				"nf_host(S.base(z))",
				"S.point(z) ∈ price_system(H, κ / &b, p)",
				"&0 < κ / &b",
				"∃π:complex. π ∈ S.base(z).carrier ∧ monoid_pow(complex_mul, &1, π, b) = &p",
				"0 < b",
				"0 < n",
				"∀v:(num → real). " +
					"    v ∈ conv_active(s, g) ⇒ " +
					"    finite(Q(v)) ∧ " +
					"    injective_on(Q(v), ψ(v)) ∧ " +
					"    image(ψ(v), Q(v)) = " +
					"    indexed_functions({x:num | x < 2 * k}, " +
					"        λx:num. λc:num. 0, " +
					"        λx:num. weak_compositions(n, d(x, ι(v))))",
			},
			Conclusion: "∀v:(num → real). " +
				"    v ∈ conv_active(s, g) ⇒ " +
				"    matrix_unit_span(window_field(S, z), " +
				"        window_valuation(S, z), " +
				"        Q(v), " +
				"        {Z(v) | " +
				"            Z:(num → real) → (num → num) → (num → num) → rational_function(complex) | " +
				"            Z ∈ «family»}, " +
				"        «spanCost»(v))",
		}, func(
			arg *Argument,
			S *Expr[WindowSystem[D]],
			z *Expr[D],
			k, s, b *Expr[Nat],
			g *Expr[Real],
			n *Expr[Nat],
			d *Arrow[Nat, Fun[Nat, Nat]],
			Q *Arrow[Fun[Nat, Real], Set[Fun[Nat, Nat]]],
			ψ *Arrow[Fun[Nat, Real], Fun[Fun[Nat, Nat], Fun[Nat, Fun[Nat, Nat]]]],
			ι *Arrow[Fun[Nat, Real], Nat],
			p *Expr[Nat],
			H *Arrow[SiteTensor[Complex, Fun[Nat, Real]], Real],
			κ, C *Expr[Real],
			uniform, adelic, host, point, scale, exists, bPos, nPos, rows Fact,
		) {
			v := arg.Fix("v")
			active := arg.Assume()
			_, root := arg.Unpack(exists, "π")
			familyAt := arg.Have(
				"Evaluating the actions of the family at the site gives exactly the local monomial matrices",
				"{Z(v) | "+
					"    Z:(num → real) → (num → num) → (num → num) → rational_function(complex) | "+
					"    Z ∈ «family»} = "+
					"{λα:(num → num). λγ:(num → num). «actions»(f, v, α, γ) | "+
					"f:num → num → num → rational_function(complex) | "+
					"∀x:num. x < 2 * k ⇒ f(x) ∈ «changes»}",
				BySets())
			span := arg.Have(
				"The chosen root realizes the product span bound at this line",
				"matrix_unit_span(window_field(S, z), "+
					"    window_valuation(S, z), "+
					"    Q(v), "+
					"    {λα:(num → num). λγ:(num → num). «actions»(f, v, α, γ) | "+
					"    f:num → num → num → rational_function(complex) | "+
					"    ∀x:num. x < 2 * k ⇒ f(x) ∈ «changes»}, "+
					"    «spanCost»(v))",
				Simp(Fwd(tensor_window.WindowFieldDef), Fwd(tensor_window.WindowValuationDef)),
				By(
					adelic,
					host,
					At(rows, v),
					At(
						uniform,
						H,
						arg.Term("κ / &b"),
						arg.Term("S.point(z)"),
						arg.Term("S.base(z)"),
						arg.Term("S.variables(z)"),
						arg.Term("S.weight(z)"),
						b,
						arg.Term("π"),
						n,
						arg.Term("2 * k"),
						arg.Term("λx:num. d(x, ι(v))"),
						arg.Term("Q(v)"),
						arg.Term("ψ(v)")),
					bPos,
					nPos,
					scale,
					active,
					point,
					root))
			arg.Show(
				"Transfer this bound to the evaluated action family",
				By(familyAt, span))
		})

		return ctx.Theorem(headline, func(
			arg *Argument,
			S *Expr[WindowSystem[D]],
			z *Expr[D],
			U, W *Arrow2[Nat, D, blockScalar],
			I1, I2 *Expr[Prod[Real, Real]],
			k, s, m, b *Expr[Nat],
			h, g, ρ, r *Expr[Real],
			B, n, l *Expr[Nat],
			d *Arrow[Nat, Fun[Nat, Nat]],
			Q *Arrow[Fun[Nat, Real], Set[Fun[Nat, Nat]]],
			ψ *Arrow[Fun[Nat, Real], Fun[Fun[Nat, Nat], Fun[Nat, Fun[Nat, Nat]]]],
			ι *Arrow[Fun[Nat, Real], Nat],
			p *Expr[Nat],
			H *Arrow[SiteTensor[Complex, Fun[Nat, Real]], Real],
			a, κ, C *Expr[Real],
			M *Arrow[Nat, Nat],
			adelic, prime, host, point, scale, root, functional, levels Fact,
			kPos, mPos, bPos, height, spacing, nPos, inverse, tensor, nonzero Fact,
			tables, support, actions, score, uniform Fact,
		) {
			degrees := arg.Conjuncts(
				score,
				"Each common degree fits every row",
				"The line scores attain the gain estimate")
			compensated := arg.Have(
				"Every product action remains compensated on the active subset",
				Statement{
					Binders:    "∀Z:((num → real) → (num → num) → (num → num) → rational_function(complex)).",
					Hypotheses: []string{"Z ∈ «family»"},
					Conclusion: "(∀v:(num → real). " +
						"    v ∈ conv_active(s, g) ⇒ " +
						"    valued_isometry(window_field(S, z), window_valuation(S, z), Q(v), Z(v))) ∧ " +
						"site_compensated(window_field(S, z), " +
						"    window_valuation(S, z), " +
						"    conv_sites(k, s, g, r, I₁, I₂) ∖ conv_active(s, g), " +
						"    site_act(field_ring(window_field(S, z)), conv_active(s, g), Q, Z, «backed»), " +
						"    «backed») ∧ " +
						"site_compensated(window_field(S, z), " +
						"    window_valuation(S, z), " +
						"    conv_sites(k, s, g, r, I₁, I₂) ∖ conv_active(s, g), " +
						"    «backed», " +
						"    site_act(field_ring(window_field(S, z)), conv_active(s, g), Q, Z, «backed»))",
				},
				Derive(func(arg *Argument) {
					arg.Fix("Z")
					member := arg.Assume()
					f, represented := arg.Obtain(
						"Choose the integral changes producing this action",
						"∃f:(num → num → num → rational_function(complex)). "+
							"    (∀x:num. x < 2 * k ⇒ f(x) ∈ «changes») ∧ "+
							"    Z = λv:(num → real). λα:(num → num). λγ:(num → num). «actions»(f, v, α, γ)",
						BySets(member))
					changes := arg.Conjuncts(
						represented,
						"Every change is integral",
						"Their product gives the chosen action")
					induced := arg.Conjuncts(
						GroupPremises(changes[0], At(actions, f)),
						"The product is isometric at each grid site",
						"Any subset of the grid admits compensation in both directions")
					included := arg.Have(
						"Active indices precede the guard",
						"∀j:num. j < s ⇒ j < s + 1",
						ByArith())
					subset := arg.Have(
						"The active indices form a subset of the full grid",
						"{j:num | j < s} ⊆ {j:num | j < s + 1}",
						BySets(included))
					image := arg.Have(
						"Their image is the set of active sites",
						"{conv_depth(g, j) | j:num | j ∈ {j:num | j < s}} = conv_active(s, g)",
						Simp(Fwd(ConvActiveDef)),
						BySets())
					arg.Show(
						"Restrict the isometries and the compensations to the active lines",
						SplitConjAll(
							Case(
								"The product is isometric at every active site",
								Derive(func(arg *Argument) {
									arg.Fix("v")
									active := arg.Simplified(arg.Assume(), Fwd(ConvActiveDef))
									j, site := arg.Obtain(
										"Choose a line representing the site",
										"∃j:num. j < s ∧ v = conv_depth(g, j)",
										BySets(active))
									arg.Show(
										"Use the isometry on this line",
										By(At(included, j), At(induced[0], j), changes[1], site))
								})),
							Case(
								"Compensate the action by the original tensor",
								By(At(induced[1], arg.Term("{j:num | j < s}")), image, subset, changes[1])),
							Case(
								"Compensate the original tensor by the action",
								By(At(induced[1], arg.Term("{j:num | j < s}")), image, subset, changes[1]))))
				}))
			ratio := arg.Have(
				"Each active line carries a nonnegative correction ratio",
				Statement{
					Binders:    "∀j:num.",
					Hypotheses: []string{"j < s"},
					Conclusion: "conv_ratio(S, z, U, W, ι, conv_depth(g, j)) ∈ window_field(S, z).carrier ∧ " +
						"conv_ratio(S, z, U, W, ι, conv_depth(g, j)) ≠ window_field(S, z).zero ∧ " +
						"window_valuation(S, z)(conv_ratio(S, z, U, W, ι, conv_depth(g, j))) = h * (&(m + j) * ρ) / &b ∧ " +
						"&0 ≤ window_valuation(S, z)(conv_ratio(S, z, U, W, ι, conv_depth(g, j)))",
				},
				Derive(func(arg *Argument) {
					j := arg.Fix("j")
					activeDepth := arg.Assume()
					arg.Show(
						"Evaluate the ratio at the depth of this line",
						By(
							functional,
							levels,
							kPos,
							bPos,
							mPos,
							height,
							spacing,
							activeDepth,
							At(inverse, j),
							At(MultiplierRatio, S, z, U, W, k, s, m, b, h, g, ρ, ι, arg.Term("conv_depth(g, j)"))))
				}))
			values := arg.Have(
				"The valuation of the ratio of each active line",
				Statement{
					Binders:    "∀j:num.",
					Hypotheses: []string{"j < s"},
					Conclusion: "window_valuation(S, z)(conv_ratio(S, z, U, W, ι, conv_depth(g, j))) = " +
						"h * (&(m + j) * ρ) / &b",
				},
				By(ratio))
			signs := arg.Have(
				"The ratio of each active line is a nonzero scalar of nonnegative valuation",
				Statement{
					Binders:    "∀j:num.",
					Hypotheses: []string{"j < s"},
					Conclusion: "conv_ratio(S, z, U, W, ι, conv_depth(g, j)) ∈ window_field(S, z).carrier ∧ " +
						"conv_ratio(S, z, U, W, ι, conv_depth(g, j)) ≠ window_field(S, z).zero ∧ " +
						"&0 ≤ window_valuation(S, z)(conv_ratio(S, z, U, W, ι, conv_depth(g, j)))",
				},
				By(ratio))
			total := arg.Simplified(GroupPremises(
				values,
				inverse,
				degrees[0],
				degrees[1],
				At(depthSum, S, z, U, W, I1, I2, k, s, m, b, h, g, ρ, B, n, d, ι, p, a, κ, C, M)))
			price := arg.Have(
				"The local point provides the required price functional",
				"price_system_functional(H, snd(S.point(z)))",
				By(
					prime,
					scale,
					point,
					At(gauss_extension.PriceSystemFunctionalDef, H, arg.Term("snd(S.point(z))"))))
			planar := arg.Have(
				"All depth and rear sites lie in the plane",
				"conv_sites(k, s, g, r, I₁, I₂) ⊆ vec_plane",
				Derive(func(arg *Argument) {
					rears := arg.Have(
						"Every sector contributes only plane sites",
						"∀u:num. sector_rear_points(conv_sector(k, I₁, I₂, u), r) ⊆ vec_plane",
						Derive(func(arg *Argument) {
							arg.Fix("u")
							arg.Show(
								"Use the plane bound for this sector",
								By(At(plane_sector.SectorRearPointsInPlane, arg.Term("conv_sector(k, I₁, I₂, u)"), r)))
						}))
					line := arg.Have(
						"Every depth site lies in the plane",
						"∀j:num. conv_depth(g, j) ∈ vec_plane",
						Simp(Fwd(ConvDepthDef)),
						By(plane_sector.DepthSiteInPlane))
					rear := arg.Have(
						"Take the union over sectors",
						"{v:num → real | ∃u:num. u < 2 * k ∧ v ∈ sector_rear_points(conv_sector(k, I₁, I₂, u), r)} ⊆ "+
							"vec_plane",
						BySets(rears))
					depths := arg.Have(
						"The origin and every depth of the grid lie in the plane",
						"{depth_site(&0)} ∪ {conv_depth(g, j) | j:num | j < s + 1} ⊆ vec_plane",
						Derive(func(arg *Argument) {
							include := arg.Have(
								"The union of a point and a finite image stays inside the containing set",
								Statement{
									Binders:    "∀A:set(num → real). ∀φ:(num → num → real). ∀o:(num → real). ∀t:num.",
									Hypotheses: []string{"o ∈ A", "∀j:num. φ(j) ∈ A"},
									Conclusion: "{o} ∪ {φ(j) | j:num | j < t} ⊆ A",
								},
								Derive(func(arg *Argument) {
									arg.Fix("A")
									arg.Fix("φ")
									arg.Fix("o")
									arg.Fix("t")
									data := arg.Conjuncts(
										arg.Assume(),
										"The point belongs to the set",
										"The image lies in the set")
									image := arg.Have(
										"Every element of the image lies in the set",
										"∀u:(num → real). (∃j:num. u = φ(j) ∧ j < t) ⇒ u ∈ A",
										Derive(func(arg *Argument) {
											arg.Fix("u")
											j, chosen := arg.Unpack(arg.Assume(), "j")
											arg.Show(
												"Use the value at a representing index",
												By(Normalized, chosen, At(data[1], j)))
										}))
									union := arg.Have(
										"Include the distinguished point",
										"∀u:(num → real). u = o ∨ (∃j:num. u = φ(j) ∧ j < t) ⇒ u ∈ A",
										Derive(func(arg *Argument) {
											u := arg.Fix("u")
											member := arg.Assume()
											arg.Show(
												"Use the point or the image as appropriate",
												By(At(image, u), data[0], member))
										}))
									arg.Show(
										"Read the inclusion as membership",
										BySets(union))
								}))
							arg.Show(
								"Take the origin as the distinguished point",
								By(
									line,
									At(
										include,
										arg.Term("vec_plane"),
										arg.Term("λj:num. conv_depth(g, j)"),
										arg.Term("depth_site(&0)"),
										arg.Term("s + 1")),
									At(plane_sector.DepthSiteInPlane, arg.Term("&0"))))
						}))
					arg.Show(
						"Join the depth and rear sites",
						Simp(Fwd(ConvSitesDef)),
						BySets(depths, rear))
				}))
			inhabited := arg.Have(
				"The origin witnesses nonemptiness",
				"conv_sites(k, s, g, r, I₁, I₂) ≠ ∅",
				Simp(Fwd(ConvSitesDef)),
				BySets())
			activeData := arg.Simplified(GroupPremises(
				tables,
				support,
				inverse,
				degrees[0],
				signs,
				At(activeTables, S, z, U, W, I1, I2, k, s, m, b, h, g, ρ, r, n, l, d, Q, ψ, ι, M)))
			tableParts := arg.Conjuncts(
				activeData,
				"The active sites lie in conv_sites",
				"The labels of an active site occur in the backed tensor",
				"Nonzero coefficients use the labels",
				"The ratio and the label tables of an active site")
			rows := arg.Have(
				"The label tables of the active sites",
				Statement{
					Binders:    "∀v:(num → real).",
					Hypotheses: []string{"v ∈ conv_active(s, g)"},
					Conclusion: "finite(Q(v)) ∧ " +
						"injective_on(Q(v), ψ(v)) ∧ " +
						"image(ψ(v), Q(v)) = " +
						"indexed_functions({x:num | x < 2 * k}, " +
						"    λx:num. λc:num. 0, " +
						"    λx:num. weak_compositions(n, d(x, ι(v))))",
				},
				Derive(func(arg *Argument) {
					v := arg.Fix("v")
					active := arg.Assume()
					arg.Show(
						"Read the table off the active site",
						By(active, At(tableParts[3], v)))
				}))
			span := arg.Simplified(GroupPremises(
				uniform,
				adelic,
				host,
				point,
				scale,
				root,
				bPos,
				nPos,
				rows,
				At(spanBound, S, z, k, s, b, g, n, d, Q, ψ, ι, p, H, κ, C)))
			arg.Show(
				"Collect the price data of the backed tensor at the active sites",
				By(price, planar, inhabited, activeData, compensated, span, total))
		})
	}),
})}
