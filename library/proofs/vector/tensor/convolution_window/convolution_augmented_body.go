package convolution_window

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/ultrametric_log_abs"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_context"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_functional"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_window"
	"github.com/euc-ai/xugo/library/registry"
)

// ListProduct — the coefficient of a context with a list of n
// power queries attached, at the number labels of a sequence of digits
// whose tap digits agree with the queries wherever the initial coefficient
// is nonzero, is the initial coefficient times the product of the n query
// entries at the digits; the list has three more legs per query, the same
// variables, and the coefficient is a scalar. ProbeProduct gives
// the coefficient as a conditional on the tap digits, and the condition
// holds exactly where it matters.
var ListProduct = listProductThm{family.Add(registry.ProofEntry{
	Name: "ListProduct",
	Key:  "prop_8223dcb523fddd69",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(rational_function(complex)). " +
			"∀X:group_ops(num). " +
			"∀C:cone_context(rational_function(complex)). " +
			"∀I:(num → prod(real, real)). " +
			"∀τ:(num → num → rational_function(complex)). " +
			"∀u:(num → rational_function(complex)). " +
			"∀η:rational_function(complex). " +
			"∀b:(num → num → real). " +
			"∀f:(num → (num → num) → num). " +
			"∀e digits:(num → num). " +
			"∀n:num. " +
			"∀M:cone_context(rational_function(complex)). " +
			"∀N:num. " +
			"∀B:rational_function(complex). " +
			"∀R:(num → rational_function(complex)).",
		Hypotheses: []string{
			"field_on(K)",
			"cone_assignment_pull(C.arity, λi:num. i, e) = e",
			"M = " +
				"probe_list_attach(K, " +
				"    C, " +
				"    λj:num. power_query(K, X, I(j), τ(j), u(j), η, depth_site(&0), b(j)), " +
				"    f, " +
				"    n)",
			"C.legs = N",
			"B ∈ K.carrier",
			"C.body(e).coeff(λi:num. COND(i < N, number_label(digits(i)), λj:num. 0)) = B",
			"B ≠ K.zero ⇒ ∀j:num. j < n ⇒ digits(N + 3 * j) = f(j, e)",
			"∀j:num. " +
				"    j < n ⇒ " +
				"    power_query_entry(K, " +
				"        u(j), " +
				"        η, " +
				"        τ(j, f(j, e)), " +
				"        digits(N + 3 * j + 1), " +
				"        digits(N + 3 * j + 2)) = " +
				"    R(j)",
			"∀j:num. j < n ⇒ R(j) ∈ K.carrier",
		},
		Conclusion: "M.legs = N + 3 * n ∧ " +
			"cone_assignment_pull(M.arity, λi:num. i, e) = e ∧ " +
			"M.body(e).coeff(λi:num. COND(i < N + 3 * n, number_label(digits(i)), λj:num. 0)) = " +
			"K.mul(B, module_sum(K.mul, K.one, {j:num | j < n}, R)) ∧ " +
			"K.mul(B, module_sum(K.mul, K.one, {j:num | j < n}, R)) ∈ K.carrier",
	}, func(
		a *Argument,
		K, X, C, I, τ, u, η, b, f, e, digits, n, M, N, B, R *TermWrapper,
		fieldOn, pull, attached, legs, scalar, initial, taps, entries, values Fact,
	) {
		base := a.Have(
			"The initial coefficient is a scalar",
			"C.body(e).coeff(λi:num. COND(i < C.legs, number_label(digits(i)), λj:num. 0)) ∈ K.carrier",
			By(Normalized, legs, initial, scalar))
		query := a.Have(
			"Each query entry at the digits is a scalar",
			Statement{
				Binders:    "∀j:num.",
				Hypotheses: []string{"j < n"},
				Conclusion: "power_query_entry(K, " +
					"    u(j), " +
					"    η, " +
					"    τ(j, f(j, e)), " +
					"    digits(C.legs + 3 * j + 1), " +
					"    digits(C.legs + 3 * j + 2)) ∈ " +
					"K.carrier",
			},
			Derive(func(a *Argument) {
				a.Fix()
				position := a.Assume()
				a.Do(By(legs, At(entries, a.Term("j")), At(values, a.Term("j")), position))
			}))
		attach := a.Have(
			"The attached list multiplies the initial coefficient by the query entries where the taps agree",
			"M.arity = C.arity ∧ "+
				"M.legs = C.legs + 3 * n ∧ "+
				"M.body(e).coeff(λi:num. COND(i < C.legs + 3 * n, number_label(digits(i)), λj:num. 0)) = "+
				"COND(∀j:num. j < n ⇒ digits(C.legs + 3 * j) = f(j, e), "+
				"    K.mul(C.body(e).coeff(λi:num. COND(i < C.legs, number_label(digits(i)), λj:num. 0)), "+
				"        module_sum(K.mul, "+
				"            K.one, "+
				"            {j:num | j < n}, "+
				"            λj:num. "+
				"                power_query_entry(K, "+
				"                    u(j), "+
				"                    η, "+
				"                    τ(j, f(j, e)), "+
				"                    digits(C.legs + 3 * j + 1), "+
				"                    digits(C.legs + 3 * j + 2)))), "+
				"    K.zero)",
			By(At(ProbeProduct, K, X, C, I, τ, u, η, b, f, e, digits, n), fieldOn, pull, attached, base, query))
		valid := a.Have(
			"Each query entry at the digits is the given scalar",
			Statement{
				Binders:    "∀j:num.",
				Hypotheses: []string{"j ∈ {j:num | j < n}"},
				Conclusion: "power_query_entry(K, " +
					"    u(j), " +
					"    η, " +
					"    τ(j, f(j, e)), " +
					"    digits(C.legs + 3 * j + 1), " +
					"    digits(C.legs + 3 * j + 2)) = " +
					"R(j) ∧ " +
					"R(j) ∈ K.carrier",
			},
			Derive(func(a *Argument) {
				a.Fix()
				selected := a.Assume()
				index := a.Have(
					"The query is one of the n",
					"j < n",
					ByArith(selected))
				a.Do(By(legs, index, At(entries, a.Term("j")), At(values, a.Term("j"))))
			}))
		product := a.Have(
			"The product of the query entries is the product of the given scalars",
			"module_sum(K.mul, "+
				"    K.one, "+
				"    {j:num | j < n}, "+
				"    λj:num. "+
				"        power_query_entry(K, "+
				"            u(j), "+
				"            η, "+
				"            τ(j, f(j, e)), "+
				"            digits(C.legs + 3 * j + 1), "+
				"            digits(C.legs + 3 * j + 2))) = "+
				"module_sum(K.mul, K.one, {j:num | j < n}, R)",
			By(
				valid,
				At(
					finite_sum.ModuleSumCongruence,
					a.Term("K.mul"),
					a.Term("K.one"),
					a.Term("{j:num | j < n}"),
					a.Term(
						"λj:num. "+
							"    power_query_entry(K, "+
							"        u(j), "+
							"        η, "+
							"        τ(j, f(j, e)), "+
							"        digits(C.legs + 3 * j + 1), "+
							"        digits(C.legs + 3 * j + 2))"),
					a.Term("λj:num. R(j)"))))
		carrier := a.Have(
			"The product of the given scalars is a scalar",
			"module_sum(K.mul, K.one, {j:num | j < n}, R) ∈ K.carrier",
			By(
				valid,
				At(num_segment.FiniteBelowStrict, a.Term("n")),
				At(
					finite_sum.ModuleSumIn.Read(comm_ring.MulMonoidOn.Read(field.RingOn.Read(fieldOn))),
					a.Term("{j:num | j < n}"),
					a.Term("λj:num. R(j)"))))
		body := a.Have(
			"The initial coefficient times the product is a scalar",
			"K.mul(B, module_sum(K.mul, K.one, {j:num | j < n}, R)) ∈ K.carrier",
			By(
				scalar,
				carrier,
				At(
					comm_ring.MulIn.Read(field.RingOn.Read(fieldOn)),
					a.Term("B"),
					a.Term("module_sum(K.mul, K.one, {j:num | j < n}, R)"))))
		letters := a.Have(
			"Where the initial coefficient is nonzero the taps agree",
			"B ≠ K.zero ⇒ ∀j:num. j < n ⇒ digits(C.legs + 3 * j) = f(j, e)",
			By(Normalized, legs, taps))
		vanish := a.Have(
			"A zero initial coefficient annihilates the product",
			"B = K.zero ⇒ K.mul(B, module_sum(K.mul, K.one, {j:num | j < n}, R)) = K.zero",
			ByArith(fieldOn, carrier))
		a.Do(By(attach, legs, pull, initial, product, body, letters, vanish))
	}),
})}

// AugmentedBody — the coefficient of the attached list of a
// block at the number labels of a sequence of digits is the coefficient of
// the input list times the product of the output entries times the product
// of the auxiliary entries, when the digits read the output and auxiliary
// legs as the column does and a nonzero input coefficient forces the tap
// letters. The output queries are attached first, then the auxiliary ones,
// and each attachment multiplies the coefficient by its query entries
// (ListProduct).
var AugmentedBody = augmentedBodyThm{family.Add(registry.ProofEntry{
	Name: "AugmentedBody",
	Key:  "prop_5789897ba452ee38",
	Build: family.Sections(Statement{
		Binders: "∀S:window_system(D). " +
			"∀z:D. " +
			"∀U W:(num → D → rational_function(complex)). " +
			"∀I₁ I₂:prod(real, real). " +
			"∀k s:num. " +
			"∀g:real. " +
			"∀e q:(num → num). " +
			"∀y:((num → real) → num → num). " +
			"∀digits d:(num → num). " +
			"∀B:rational_function(complex).",
		Hypotheses: []string{
			"field_on(window_field(S, z))",
			"e ∈ cone_assignments(«inputs»)",
			"B ∈ window_field(S, z).carrier",
			"«inputs».body(e).coeff( " +
				"    λi:num. COND(i < conv_leg_count(k, s), number_label(digits(i)), λj:num. 0)) = " +
				"B",
			"B ≠ window_field(S, z).zero ⇒ ∀i:num. i < 2 * k ⇒ q(num_pair(i, 0)) = e(i)",
			"∀r:num. " +
				"    r < conv_output_count(k, s) ⇒ " +
				"    digits(conv_leg_count(k, s) + 3 * r) = " +
				"    conv_coeff(S.ring(z), k, div(r, s), λi:num. q(num_pair(i, 0))) ∧ " +
				"    digits(conv_leg_count(k, s) + 3 * r + 1) = " +
				"    y(conv_depth(g, rem(r, s)), num_pair(conv_leg_count(k, s) + 3 * r + 1, 0)) ∧ " +
				"    digits(conv_leg_count(k, s) + 3 * r + 2) = d(r)",
			"∀r:num. " +
				"    r < 2 * k * s ⇒ " +
				"    digits(«auxiliaryStart» + 3 * r) = S.ring(z).zero ∧ " +
				"    digits(«auxiliaryStart» + 3 * r + 1) = " +
				"    y(conv_depth(g, rem(r, s)), num_pair(«auxiliaryStart» + 3 * r + 1, 0)) ∧ " +
				"    digits(«auxiliaryStart» + 3 * r + 2) = " +
				"    q(num_pair(conv_leg(k, s, div(r, s), rem(r, s)) + 2, 0))",
			"∀j t:num. j < conv_output_count(k, s) ⇒ «outputEntry»(j, t) ∈ window_field(S, z).carrier",
			"∀j:num. j < 2 * k * s ⇒ «auxiliaryEntry»(j) ∈ window_field(S, z).carrier",
		},
		Conclusion: "«attached».body(e).coeff( " +
			"    λi:num. COND(i < «attachedLegs», number_label(digits(i)), λj:num. 0)) = " +
			"window_field(S, z).mul(window_field(S, z).mul(B, «outputBlock»), «auxiliaryBlock»)",
		Abbrev: Abbrev{
			{Name: "inputs", Text: "conv_inputs(S, z, U, I₁, I₂, k, s, g)"},
			{Name: "attached", Text: "conv_attached(S, z, U, W, I₁, I₂, k, s, g)"},
			{Name: "auxiliaryStart", Text: "conv_leg_count(k, s) + 3 * conv_output_count(k, s)"},
			{Name: "attachedLegs", Text: "«auxiliaryStart» + 3 * (2 * k * s)"},
			{Name: "outputEntry", Text: "λj t:num. " +
				"    power_query_entry(window_field(S, z), " +
				"        W(rem(j, s), z), " +
				"        S.modulus(z), " +
				"        S.lift(z, conv_coeff(S.ring(z), k, div(j, s), e)), " +
				"        y(conv_depth(g, rem(j, s)), num_pair(conv_leg_count(k, s) + 3 * j + 1, 0)), " +
				"        t)"},
			{Name: "auxiliaryEntry", Text: "λj:num. " +
				"    power_query_entry(window_field(S, z), " +
				"        window_field(S, z).mul(W(rem(j, s), z), window_field(S, z).inv(U(rem(j, s), z))), " +
				"        S.modulus(z), " +
				"        window_field(S, z).zero, " +
				"        y(conv_depth(g, rem(j, s)), num_pair(«auxiliaryStart» + 3 * j + 1, 0)), " +
				"        q(num_pair(conv_leg(k, s, div(j, s), rem(j, s)) + 2, 0)))"},
			{Name: "outputBlock", Text: "module_sum(window_field(S, z).mul, " +
				"    window_field(S, z).one, " +
				"    {j:num | j < conv_output_count(k, s)}, " +
				"    λj:num. «outputEntry»(j, d(j)))"},
			{Name: "auxiliaryBlock", Text: "module_sum(window_field(S, z).mul, " +
				"    window_field(S, z).one, " +
				"    {j:num | j < 2 * k * s}, " +
				"    «auxiliaryEntry»)"},
			{Name: "query", Text: "λr:num. " +
				"    power_query(window_field(S, z), " +
				"        window_group(S, z), " +
				"        conv_hull(I₁, I₂), " +
				"        S.lift(z), " +
				"        W(rem(r, s), z), " +
				"        S.modulus(z), " +
				"        depth_site(&0), " +
				"        conv_depth(g, rem(r, s)))"},
			{Name: "seed", Text: "λr:num. " +
				"    power_query(window_field(S, z), " +
				"        window_group(S, z), " +
				"        COND(div(r, s) < k, I₁, I₂), " +
				"        λx:num. window_field(S, z).zero, " +
				"        window_field(S, z).mul(W(rem(r, s), z), window_field(S, z).inv(U(rem(r, s), z))), " +
				"        S.modulus(z), " +
				"        depth_site(&0), " +
				"        depth_site(&(rem(r, s) + 1) * g))"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		openWindow := ctx.Lemma(Statement{
			Binders: "∀S:window_system(D). " +
				"∀z:D. " +
				"∀W:(num → D → rational_function(complex)). " +
				"∀I₁ I₂:prod(real, real). " +
				"∀s:num. " +
				"∀g:real.",
			Conclusion: "(λr:num. conv_query(S, z, W, I₁, I₂, s, g, r)) = «query»",
		}, func(a *Argument, S, z, W, I1, I2, s, g *TermWrapper) {
			a.Do(Funext())
			a.Fix()
			a.Do(By(ConvQueryDef, tensor_window.WindowQueryDef))
		})
		appendOutputs := ctx.Lemma(Statement{
			Binders: "∀S:window_system(D). " +
				"∀z:D. " +
				"∀W:(num → D → rational_function(complex)). " +
				"∀I₁ I₂:prod(real, real). " +
				"∀k s:num. " +
				"∀g:real. " +
				"∀V T:cone_context(rational_function(complex)). " +
				"∀e:(num → num). " +
				"∀y:((num → real) → num → num). " +
				"∀digits d:(num → num). " +
				"∀B:rational_function(complex).",
			Hypotheses: []string{
				"field_on(window_field(S, z))",
				"cone_assignment_pull(V.arity, λi:num. i, e) = e",
				"T = " +
					"probe_list_attach(window_field(S, z), " +
					"    V, " +
					"    «query», " +
					"    λr:num. λy:(num → num). conv_coeff(S.ring(z), k, div(r, s), y), " +
					"    conv_output_count(k, s))",
				"V.legs = conv_leg_count(k, s)",
				"B ∈ window_field(S, z).carrier",
				"V.body(e).coeff(λi:num. COND(i < conv_leg_count(k, s), number_label(digits(i)), λj:num. 0)) = B",
				"B ≠ window_field(S, z).zero ⇒ " +
					"∀j:num. " +
					"    j < conv_output_count(k, s) ⇒ " +
					"    digits(conv_leg_count(k, s) + 3 * j) = conv_coeff(S.ring(z), k, div(j, s), e)",
				"∀j:num. " +
					"    j < conv_output_count(k, s) ⇒ " +
					"    power_query_entry(window_field(S, z), " +
					"        W(rem(j, s), z), " +
					"        S.modulus(z), " +
					"        S.lift(z, conv_coeff(S.ring(z), k, div(j, s), e)), " +
					"        digits(conv_leg_count(k, s) + 3 * j + 1), " +
					"        digits(conv_leg_count(k, s) + 3 * j + 2)) = " +
					"    «outputEntry»(j, d(j))",
				"∀j:num. j < conv_output_count(k, s) ⇒ «outputEntry»(j, d(j)) ∈ window_field(S, z).carrier",
			},
			Conclusion: "T.legs = «auxiliaryStart» ∧ " +
				"cone_assignment_pull(T.arity, λi:num. i, e) = e ∧ " +
				"T.body(e).coeff(λi:num. COND(i < «auxiliaryStart», number_label(digits(i)), λj:num. 0)) = " +
				"window_field(S, z).mul(B, «outputBlock») ∧ " +
				"window_field(S, z).mul(B, «outputBlock») ∈ window_field(S, z).carrier",
		}, func(
			a *Argument,
			S, z, W, I1, I2, k, s, g, V, T, e, y, digits, d, B *TermWrapper,
			fieldOn, pull, attached, legs, scalar, initial, taps, entries, values Fact,
		) {
			a.Do(By(
				At(
					ListProduct,
					a.Term("window_field(S, z)"),
					a.Term("window_group(S, z)"),
					V,
					a.Term("λj:num. conv_hull(I₁, I₂)"),
					a.Term("λj:num. S.lift(z)"),
					a.Term("λj:num. W(rem(j, s), z)"),
					a.Term("S.modulus(z)"),
					a.Term("λj:num. conv_depth(g, rem(j, s))"),
					a.Term("λr:num. λy:(num → num). conv_coeff(S.ring(z), k, div(r, s), y)"),
					e,
					digits,
					a.Term("conv_output_count(k, s)"),
					T,
					a.Term("conv_leg_count(k, s)"),
					B,
					a.Term("λj:num. «outputEntry»(j, d(j))")),
				fieldOn,
				pull,
				attached,
				legs,
				scalar,
				initial,
				taps,
				entries,
				values))
		})
		appendSeeds := ctx.Lemma(Statement{
			Binders: "∀S:window_system(D). " +
				"∀z:D. " +
				"∀U W:(num → D → rational_function(complex)). " +
				"∀I₁ I₂:prod(real, real). " +
				"∀k s:num. " +
				"∀g:real. " +
				"∀T H:cone_context(rational_function(complex)). " +
				"∀e q:(num → num). " +
				"∀y:((num → real) → num → num). " +
				"∀digits d:(num → num). " +
				"∀B:rational_function(complex).",
			Hypotheses: []string{
				"field_on(window_field(S, z))",
				"cone_assignment_pull(T.arity, λi:num. i, e) = e",
				"H = " +
					"probe_list_attach(window_field(S, z), " +
					"    T, " +
					"    «seed», " +
					"    λr:num. λx:(num → num). S.ring(z).zero, " +
					"    2 * k * s)",
				"T.legs = «auxiliaryStart»",
				"window_field(S, z).mul(B, «outputBlock») ∈ window_field(S, z).carrier",
				"T.body(e).coeff(λi:num. COND(i < «auxiliaryStart», number_label(digits(i)), λj:num. 0)) = " +
					"window_field(S, z).mul(B, «outputBlock»)",
				"window_field(S, z).mul(B, «outputBlock») ≠ window_field(S, z).zero ⇒ " +
					"∀j:num. j < 2 * k * s ⇒ digits(«auxiliaryStart» + 3 * j) = S.ring(z).zero",
				"∀j:num. " +
					"    j < 2 * k * s ⇒ " +
					"    power_query_entry(window_field(S, z), " +
					"        window_field(S, z).mul(W(rem(j, s), z), window_field(S, z).inv(U(rem(j, s), z))), " +
					"        S.modulus(z), " +
					"        window_field(S, z).zero, " +
					"        digits(«auxiliaryStart» + 3 * j + 1), " +
					"        digits(«auxiliaryStart» + 3 * j + 2)) = " +
					"    «auxiliaryEntry»(j)",
				"∀j:num. j < 2 * k * s ⇒ «auxiliaryEntry»(j) ∈ window_field(S, z).carrier",
			},
			Conclusion: "H.legs = «attachedLegs» ∧ " +
				"cone_assignment_pull(H.arity, λi:num. i, e) = e ∧ " +
				"H.body(e).coeff(λi:num. COND(i < «attachedLegs», number_label(digits(i)), λj:num. 0)) = " +
				"window_field(S, z).mul(window_field(S, z).mul(B, «outputBlock»), «auxiliaryBlock») ∧ " +
				"window_field(S, z).mul(window_field(S, z).mul(B, «outputBlock»), «auxiliaryBlock») ∈ " +
				"window_field(S, z).carrier",
		}, func(
			a *Argument,
			S, z, U, W, I1, I2, k, s, g, T, H, e, q, y, digits, d, B *TermWrapper,
			fieldOn, pull, attached, legs, scalar, initial, taps, entries, values Fact,
		) {
			a.Do(By(
				At(
					ListProduct,
					a.Term("window_field(S, z)"),
					a.Term("window_group(S, z)"),
					T,
					a.Term("λj:num. COND(div(j, s) < k, I₁, I₂)"),
					a.Term("λj:num. λx:num. window_field(S, z).zero"),
					a.Term("λj:num. window_field(S, z).mul(W(rem(j, s), z), window_field(S, z).inv(U(rem(j, s), z)))"),
					a.Term("S.modulus(z)"),
					a.Term("λj:num. depth_site(&(rem(j, s) + 1) * g)"),
					a.Term("λr:num. λx:(num → num). S.ring(z).zero"),
					e,
					digits,
					a.Term("2 * k * s"),
					H,
					a.Term("«auxiliaryStart»"),
					a.Term("window_field(S, z).mul(B, «outputBlock»)"),
					a.Term("«auxiliaryEntry»")),
				fieldOn,
				pull,
				attached,
				legs,
				scalar,
				initial,
				taps,
				entries,
				values))
		})
		return ctx.Theorem(headline, func(
			a *Argument,
			S, z, U, W, I1, I2, k, s, g, e, q, y, digits, d, B *TermWrapper,
			fieldOn, word, scalar, initial, taps, outputSlots, auxiliarySlots, outputValues, auxiliaryValues Fact,
		) {
			input := a.Conjuncts(
				At(AttachedLegs, S, z, U, W, I1, I2, k, s, g),
				"Count the input legs",
				"Locate an input leg and read its labels",
				"Beyond the input legs",
				"Count the attached legs",
				"Locate an attached leg and read its labels",
				"Beyond the attached legs")
			intermediate := a.Let(
				"T",
				a.Term(
					"probe_list_attach(window_field(S, z), "+
						"    «inputs», "+
						"    λr:num. conv_query(S, z, W, I₁, I₂, s, g, r), "+
						"    λr:num. λy:(num → num). conv_coeff(S.ring(z), k, div(r, s), y), "+
						"    conv_output_count(k, s))"))
			context := a.Have(
				"The output list reads each output query as a power query on the hull",
				"T = "+
					"probe_list_attach(window_field(S, z), "+
					"    «inputs», "+
					"    «query», "+
					"    λr:num. λy:(num → num). conv_coeff(S.ring(z), k, div(r, s), y), "+
					"    conv_output_count(k, s))",
				By(intermediate, At(openWindow, S, z, W, I1, I2, s, g)))
			pull := a.Have(
				"The assignment is its own pullback along the identity of the input list",
				"cone_assignment_pull(«inputs».arity, λi:num. i, e) = e",
				By(word, At(cone_context.ConeAssignmentPullIdentity, a.Term("«inputs»"), e)))
			letters := a.Have(
				"Where the input coefficient is nonzero the output "+
					"taps read the convolution coefficients of the input",
				"B ≠ window_field(S, z).zero ⇒ "+
					"∀j:num. "+
					"    j < conv_output_count(k, s) ⇒ "+
					"    digits(conv_leg_count(k, s) + 3 * j) = conv_coeff(S.ring(z), k, div(j, s), e)",
				Derive(func(a *Argument) {
					nonzero := a.Assume()
					agreement := a.Have(
						"The tap letters are the input",
						"∀i:num. i < 2 * k ⇒ q(num_pair(i, 0)) = e(i)",
						By(nonzero, taps))
					a.Fix()
					index := a.Assume()
					a.Do(By(
						index,
						At(TapAgreement, S, z, k, a.Term("div(j, s)"), e, q),
						agreement,
						At(outputSlots, a.Term("j"))))
				}))
			entries := a.Have(
				"The output entries at the digits are the output entries at the exponents",
				Statement{
					Binders:    "∀j:num.",
					Hypotheses: []string{"j < conv_output_count(k, s)"},
					Conclusion: "power_query_entry(window_field(S, z), " +
						"    W(rem(j, s), z), " +
						"    S.modulus(z), " +
						"    S.lift(z, conv_coeff(S.ring(z), k, div(j, s), e)), " +
						"    digits(conv_leg_count(k, s) + 3 * j + 1), " +
						"    digits(conv_leg_count(k, s) + 3 * j + 2)) = " +
						"«outputEntry»(j, d(j))",
				},
				Derive(func(a *Argument) {
					a.Fix()
					point := a.Assume()
					a.Do(By(point, At(outputSlots, a.Term("j"))))
				}))
			values := a.Have(
				"The output entries at the exponents are scalars",
				"∀j:num. j < conv_output_count(k, s) ⇒ «outputEntry»(j, d(j)) ∈ window_field(S, z).carrier",
				Derive(func(a *Argument) {
					a.Fix()
					slot := a.Assume()
					a.Do(By(slot, At(outputValues, a.Term("j"), a.Term("d(j)"))))
				}))
			outputs := a.Conjuncts(
				GroupPremises(
					fieldOn,
					pull,
					context,
					input[0],
					scalar,
					initial,
					letters,
					entries,
					values,
					At(appendOutputs, S, z, W, I1, I2, k, s, g, a.Term("«inputs»"), a.Term("T"), e, y, digits, d, B)),
				"Count the legs of the output list",
				"The assignment pulls back along the identity of the output list",
				"Read the coefficient of the output list",
				"The coefficient of the output list is a scalar")
			combined := a.Have(
				"Where the output coefficient is nonzero the auxiliary taps read zero",
				"window_field(S, z).mul(B, «outputBlock») ≠ window_field(S, z).zero ⇒ "+
					"∀j:num. j < 2 * k * s ⇒ digits(«auxiliaryStart» + 3 * j) = S.ring(z).zero",
				Derive(func(a *Argument) {
					a.Assume()
					a.Fix()
					condition := a.Assume()
					a.Do(By(condition, At(auxiliarySlots, a.Term("j"))))
				}))
			seeds := a.Have(
				"The auxiliary entries at the digits are the auxiliary entries",
				Statement{
					Binders:    "∀j:num.",
					Hypotheses: []string{"j < 2 * k * s"},
					Conclusion: "power_query_entry(window_field(S, z), " +
						"    window_field(S, z).mul(W(rem(j, s), z), window_field(S, z).inv(U(rem(j, s), z))), " +
						"    S.modulus(z), " +
						"    window_field(S, z).zero, " +
						"    digits(«auxiliaryStart» + 3 * j + 1), " +
						"    digits(«auxiliaryStart» + 3 * j + 2)) = " +
						"«auxiliaryEntry»(j)",
				},
				Derive(func(a *Argument) {
					a.Fix()
					number := a.Assume()
					a.Do(By(number, At(auxiliarySlots, a.Term("j"))))
				}))
			expand := a.Have(
				"The attached list is the output list with the auxiliary queries attached",
				"«attached» = "+
					"probe_list_attach(window_field(S, z), "+
					"    T, "+
					"    «seed», "+
					"    λr:num. λx:(num → num). S.ring(z).zero, "+
					"    2 * k * s)",
				By(ConvAttachedDef, intermediate))
			complete := a.Conjuncts(
				GroupPremises(
					fieldOn,
					outputs[1],
					expand,
					outputs[0],
					outputs[3],
					outputs[2],
					combined,
					seeds,
					auxiliaryValues,
					At(
						appendSeeds,
						S,
						z,
						U,
						W,
						I1,
						I2,
						k,
						s,
						g,
						a.Term("T"),
						a.Term("«attached»"),
						e,
						q,
						y,
						digits,
						d,
						B)),
				"Count the legs of the attached list",
				"The assignment pulls back along the identity of the attached list",
				"Read the coefficient of the attached list",
				"The coefficient of the attached list is a scalar")
			a.Do(By(complete[2]))
		})
	}),
})}

// AugmentedEntry — the coefficient of the truncated attached
// term at site labels whose origin column is the packed column Φ(q, d) is
// the product of three blocks, the input block, the output entries at the
// exponents d and the auxiliary entries, and every output exponent read
// from the labels lies below the truncation level. The source labels read
// the coefficient leg by leg; the packed column puts the convolution
// coefficients, the exponents, zero and the input entries on the attached
// legs; the input list contributes its tap factor and input factors
// (InputBody) and the attached queries their entries
// (AugmentedBody).
var AugmentedEntry = augmentedEntryThm{family.Add(registry.ProofEntry{
	Name: "AugmentedEntry",
	Key:  "prop_12c94e91268bfc1e",
	Build: family.Sections(Statement{
		Binders: "∀S:window_system(D). " +
			"∀z:D. " +
			"∀U W:(num → D → rational_function(complex)). " +
			"∀I₁ I₂:prod(real, real). " +
			"∀k s:num. " +
			"∀g:real. " +
			"∀L:num. " +
			"∀Φ:((num → num) → (num → num) → num → num). " +
			"∀originPart:((num → num) → (num → num) → rational_function(complex)). " +
			"∀Fa:((num → num) → (num → num) → (num → num) → num → rational_function(complex)). " +
			"∀e q:(num → num). " +
			"∀y:((num → real) → num → num). " +
			"∀d:(num → num).",
		Hypotheses: []string{
			"tensor_functional(window_field(S, z), window_valuation(S, z), window_price(S, z))",
			"power_lift_on(window_field(S, z), " +
				"    window_valuation(S, z), " +
				"    window_group(S, z), " +
				"    S.modulus(z), " +
				"    S.lift(z))",
			"∀j:num. j < s + 1 ⇒ U(j, z) ∈ window_field(S, z).carrier",
			"finite(window_group(S, z).carrier)",
			"originPart = " +
				"λinput q:(num → num). " +
				"    COND((∀i:num. i < 2 * k ⇒ q(num_pair(i, 0)) = input(i)) ∧ " +
				"        (∀i j:num. i < 2 * k ∧ j < s + 1 ⇒ q(num_pair(conv_leg(k, s, i, j), 0)) = input(i)), " +
				"        window_field(S, z).one, " +
				"        window_field(S, z).zero)",
			"Fa = " +
				"λinput q p:(num → num). λj:num. " +
				"    module_sum(window_field(S, z).mul, " +
				"        window_field(S, z).one, " +
				"        {i:num | i < 2 * k}, " +
				"        λi:num. " +
				"            power_query_entry(window_field(S, z), " +
				"                U(j, z), " +
				"                S.modulus(z), " +
				"                S.lift(z, input(i)), " +
				"                p(num_pair(conv_leg(k, s, i, j) + 1, 0)), " +
				"                q(num_pair(conv_leg(k, s, i, j) + 2, 0))))",
			"Φ = «column»",
			"Φ(q, d) ∈ «term».labels(depth_site(&0))",
			"∀v:(num → real). v ≠ depth_site(&0) ⇒ y(v) ∈ «term».labels(v)",
			"&0 < g",
			"e ∈ cone_assignments(«inputs»)",
			"originPart(e, Φ(q, λr:num. 0)) = originPart(e, q)",
			"«inputBlock» ∈ window_field(S, z).carrier",
			"«inputBlock» ≠ window_field(S, z).zero ⇒ ∀i:num. i < 2 * k ⇒ q(num_pair(i, 0)) = e(i)",
			"∀j t:num. j < conv_output_count(k, s) ⇒ «outputEntry»(j, t) ∈ window_field(S, z).carrier",
			"∀j:num. j < 2 * k * s ⇒ «auxiliaryEntry»(j) ∈ window_field(S, z).carrier",
		},
		Conclusion: "«term».coeff(«labels») = " +
			"window_field(S, z).mul(window_field(S, z).mul(«inputBlock», «outputBlock»), «auxiliaryBlock») ∧ " +
			"(∀r:num. " +
			"    r < conv_output_count(k, s) ⇒ " +
			"    y(conv_depth(g, rem(r, s)), num_pair(conv_leg_count(k, s) + 3 * r + 1, 0)) < L)",
		Abbrev: Abbrev{
			{Name: "inputs", Text: "conv_inputs(S, z, U, I₁, I₂, k, s, g)"},
			{Name: "attached", Text: "conv_attached(S, z, U, W, I₁, I₂, k, s, g)"},
			{Name: "auxiliaryStart", Text: "conv_leg_count(k, s) + 3 * conv_output_count(k, s)"},
			{Name: "attachedLegs", Text: "«auxiliaryStart» + 3 * (2 * k * s)"},
			{Name: "term", Text: "cone_term(window_field(S, z), " +
				"    cone_truncate(window_field(S, z), L, «attached»), " +
				"    e)"},
			{Name: "labels", Text: "λv:(num → real). COND(v = depth_site(&0), Φ(q, d), y(v))"},
			{Name: "inputBlock", Text: "window_field(S, z).mul(originPart(e, q), " +
				"    module_sum(window_field(S, z).mul, " +
				"        window_field(S, z).one, " +
				"        {j:num | j < s + 1}, " +
				"        λj:num. Fa(e, Φ(q, λr:num. 0), y(conv_depth(g, j)), j)))"},
			{Name: "outputEntry", Text: "λj t:num. " +
				"    power_query_entry(window_field(S, z), " +
				"        W(rem(j, s), z), " +
				"        S.modulus(z), " +
				"        S.lift(z, conv_coeff(S.ring(z), k, div(j, s), e)), " +
				"        y(conv_depth(g, rem(j, s)), num_pair(conv_leg_count(k, s) + 3 * j + 1, 0)), " +
				"        t)"},
			{Name: "auxiliaryEntry", Text: "λj:num. " +
				"    power_query_entry(window_field(S, z), " +
				"        window_field(S, z).mul(W(rem(j, s), z), window_field(S, z).inv(U(rem(j, s), z))), " +
				"        S.modulus(z), " +
				"        window_field(S, z).zero, " +
				"        y(conv_depth(g, rem(j, s)), num_pair(«auxiliaryStart» + 3 * j + 1, 0)), " +
				"        q(num_pair(conv_leg(k, s, div(j, s), rem(j, s)) + 2, 0)))"},
			{Name: "outputBlock", Text: "module_sum(window_field(S, z).mul, " +
				"    window_field(S, z).one, " +
				"    {j:num | j < conv_output_count(k, s)}, " +
				"    λj:num. «outputEntry»(j, d(j)))"},
			{Name: "auxiliaryBlock", Text: "module_sum(window_field(S, z).mul, " +
				"    window_field(S, z).one, " +
				"    {j:num | j < 2 * k * s}, " +
				"    «auxiliaryEntry»)"},
			{Name: "column", Text: "λu exponents:(num → num). " +
				"    label_pack(λi:num. " +
				"            number_label(COND(i < 2 * k, " +
				"                    u(num_pair(i, 0)), " +
				"                    COND(i < conv_leg_count(k, s), " +
				"                        COND(rem(i - 2 * k, 3) = 2 ∧ rem(div(i - 2 * k, 3), s + 1) < s, " +
				"                            0, " +
				"                            u(num_pair(i, 0))), " +
				"                        COND(i < «auxiliaryStart», " +
				"                            COND(rem(i - conv_leg_count(k, s), 3) = 0, " +
				"                                conv_coeff(S.ring(z), " +
				"                                    k, " +
				"                                    div(div(i - conv_leg_count(k, s), 3), s), " +
				"                                    λa:num. u(num_pair(a, 0))), " +
				"                                COND(rem(i - conv_leg_count(k, s), 3) = 2, " +
				"                                    exponents(div(i - conv_leg_count(k, s), 3)), " +
				"                                    0)), " +
				"                            COND(i < «attachedLegs», " +
				"                                COND(rem(i - «auxiliaryStart», 3) = 0, " +
				"                                    S.ring(z).zero, " +
				"                                    COND(rem(i - «auxiliaryStart», 3) = 2, " +
				"                                        u(num_pair(conv_leg(k, " +
				"                                                    s, " +
				"                                                    div(div(i - «auxiliaryStart», 3), s), " +
				"                                                    rem(div(i - «auxiliaryStart», 3), s)) + " +
				"                                                2, " +
				"                                                0)), " +
				"                                        0)), " +
				"                                0))))))"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		readSlots := ctx.Lemma(Statement{
			Binders: "∀S:window_system(D). " +
				"∀z:D. " +
				"∀U W:(num → D → rational_function(complex)). " +
				"∀I₁ I₂:prod(real, real). " +
				"∀k s:num. " +
				"∀g:real. " +
				"∀Φ:((num → num) → (num → num) → num → num). " +
				"∀y:((num → real) → num → num). " +
				"∀q d digits:(num → num).",
			Hypotheses: []string{
				"digits = λi:num. «labels»(«attached».site(i), num_pair(i, 0))",
				"∀i:num. i < conv_leg_count(k, s) ⇒ «attached».site(i) = «inputs».site(i)",
				"∀r:num. " +
					"    r < conv_output_count(k, s) ⇒ " +
					"    «attached».site(conv_leg_count(k, s) + 3 * r) = depth_site(&0) ∧ " +
					"    «attached».site(conv_leg_count(k, s) + 3 * r + 1) = conv_depth(g, rem(r, s)) ∧ " +
					"    «attached».site(conv_leg_count(k, s) + 3 * r + 2) = depth_site(&0)",
				"∀r:num. " +
					"    r < 2 * k * s ⇒ " +
					"    «attached».site(«auxiliaryStart» + 3 * r) = depth_site(&0) ∧ " +
					"    «attached».site(«auxiliaryStart» + 3 * r + 1) = conv_depth(g, rem(r, s)) ∧ " +
					"    «attached».site(«auxiliaryStart» + 3 * r + 2) = depth_site(&0)",
				"∀j:num. conv_depth(g, j) ≠ depth_site(&0)",
				"∀r:num. " +
					"    r < conv_output_count(k, s) ⇒ " +
					"    Φ(q, d)(num_pair(conv_leg_count(k, s) + 3 * r, 0)) = " +
					"    conv_coeff(S.ring(z), k, div(r, s), λi:num. q(num_pair(i, 0))) ∧ " +
					"    Φ(q, d)(num_pair(conv_leg_count(k, s) + 3 * r + 2, 0)) = d(r)",
				"∀r:num. " +
					"    r < 2 * k * s ⇒ " +
					"    Φ(q, d)(num_pair(«auxiliaryStart» + 3 * r, 0)) = S.ring(z).zero ∧ " +
					"    Φ(q, d)(num_pair(«auxiliaryStart» + 3 * r + 2, 0)) = " +
					"    q(num_pair(conv_leg(k, s, div(r, s), rem(r, s)) + 2, 0))",
				"∀i:num. i < conv_leg_count(k, s) ⇒ Φ(q, d)(num_pair(i, 0)) = Φ(q, λr:num. 0)(num_pair(i, 0))",
			},
			Conclusion: "(∀i:num. " +
				"    i < conv_leg_count(k, s) ⇒ " +
				"    digits(i) = " +
				"    COND(«inputs».site(i) = depth_site(&0), Φ(q, λr:num. 0), y(«inputs».site(i)))( " +
				"        num_pair(i, 0))) ∧ " +
				"(∀r:num. " +
				"    r < conv_output_count(k, s) ⇒ " +
				"    digits(conv_leg_count(k, s) + 3 * r) = " +
				"    conv_coeff(S.ring(z), k, div(r, s), λi:num. q(num_pair(i, 0))) ∧ " +
				"    digits(conv_leg_count(k, s) + 3 * r + 1) = " +
				"    y(conv_depth(g, rem(r, s)), num_pair(conv_leg_count(k, s) + 3 * r + 1, 0)) ∧ " +
				"    digits(conv_leg_count(k, s) + 3 * r + 2) = d(r)) ∧ " +
				"(∀r:num. " +
				"    r < 2 * k * s ⇒ " +
				"    digits(«auxiliaryStart» + 3 * r) = S.ring(z).zero ∧ " +
				"    digits(«auxiliaryStart» + 3 * r + 1) = " +
				"    y(conv_depth(g, rem(r, s)), num_pair(«auxiliaryStart» + 3 * r + 1, 0)) ∧ " +
				"    digits(«auxiliaryStart» + 3 * r + 2) = " +
				"    q(num_pair(conv_leg(k, s, div(r, s), rem(r, s)) + 2, 0)))",
		}, func(
			a *Argument,
			S, z, U, W, I1, I2, k, s, g, Φ, y, q, d, digits *TermWrapper,
			definition, earlierSites, outputSites, auxiliarySites, apart, outputSlots, auxiliarySlots, earlierSlots Fact,
		) {
			a.Do(SplitConj(Case(
				"Read the digits on the input legs and on the output triples",
				Derive(func(a *Argument) {
					a.Do(SplitConj(Case(
						"On an input leg the digit is read on the input list with the zero-exponent column",
						Derive(func(a *Argument) {
							a.Fix()
							inRange := a.Assume()
							a.Do(definition.Rw())
							a.Do(By(inRange, At(earlierSites, a.Term("i")), At(earlierSlots, a.Term("i"))))
						})), Case(
						"On an output triple the digits are the coefficient, the exponent label and the exponent",
						Derive(func(a *Argument) {
							a.Fix()
							outputRange := a.Assume()
							a.Do(definition.Rw())
							a.Do(By(
								outputRange,
								At(outputSlots, a.Term("r")),
								At(outputSites, a.Term("r")),
								At(apart, a.Term("rem(r, s)"))))
						}))))
				})), Case(
				"On an auxiliary triple the digits are zero, the exponent label and the input entry",
				Derive(func(a *Argument) {
					a.Fix()
					auxiliaryRange := a.Assume()
					a.Do(definition.Rw())
					a.Do(By(
						auxiliaryRange,
						At(auxiliarySlots, a.Term("r")),
						At(auxiliarySites, a.Term("r")),
						At(apart, a.Term("rem(r, s)"))))
				}))))
		})
		earlierInput := ctx.Lemma(Statement{
			Binders: "∀S:window_system(D). " +
				"∀z:D. " +
				"∀k s:num. " +
				"∀g:real. " +
				"∀V:cone_context(rational_function(complex)). " +
				"∀Φ:((num → num) → (num → num) → num → num). " +
				"∀originPart:((num → num) → (num → num) → rational_function(complex)). " +
				"∀Fa:((num → num) → (num → num) → (num → num) → num → rational_function(complex)). " +
				"∀e q:(num → num). " +
				"∀y:((num → real) → num → num). " +
				"∀digits:(num → num).",
			Hypotheses: []string{
				"∀input:(num → num). ∀row:((num → real) → num → num). " +
					"    input ∈ cone_assignments(V) ⇒ " +
					"    V.body(input).coeff( " +
					"        λi:num. COND(i < V.legs, number_label(row(V.site(i), num_pair(i, 0))), λj:num. 0)) = " +
					"    window_field(S, z).mul(originPart(input, row(depth_site(&0))), " +
					"        module_sum(window_field(S, z).mul, " +
					"            window_field(S, z).one, " +
					"            {j:num | j < s + 1}, " +
					"            λj:num. Fa(input, row(depth_site(&0)), row(conv_depth(g, j)), j)))",
				"e ∈ cone_assignments(V)",
				"V.legs = conv_leg_count(k, s)",
				"originPart(e, Φ(q, λr:num. 0)) = originPart(e, q)",
				"∀i:num. " +
					"    i < conv_leg_count(k, s) ⇒ " +
					"    digits(i) = COND(V.site(i) = depth_site(&0), Φ(q, λr:num. 0), y(V.site(i)))(num_pair(i, 0))",
				"∀j:num. conv_depth(g, j) ≠ depth_site(&0)",
			},
			Conclusion: "V.body(e).coeff( " +
				"    λi:num. COND(i < conv_leg_count(k, s), number_label(digits(i)), λj:num. 0)) = " +
				"window_field(S, z).mul(originPart(e, q), " +
				"    module_sum(window_field(S, z).mul, " +
				"        window_field(S, z).one, " +
				"        {j:num | j < s + 1}, " +
				"        λj:num. Fa(e, Φ(q, λr:num. 0), y(conv_depth(g, j)), j)))",
		}, func(
			a *Argument,
			S, z, k, s, g, V, Φ, originPart, Fa, e, q, y, digits *TermWrapper,
			inputBody, word, legs, taps, inputDigits, apart Fact,
		) {
			initial := a.Have(
				"Expand the input coefficient at the labels with the zero-exponent column at the origin",
				"V.body(e).coeff(λi:num. "+
					"        COND(i < V.legs, "+
					"            number_label(COND(V.site(i) = depth_site(&0), Φ(q, λr:num. 0), y(V.site(i)))( "+
					"                    num_pair(i, 0))), "+
					"            λj:num. 0)) = "+
					"window_field(S, z).mul( "+
					"    originPart(e, COND(depth_site(&0) = depth_site(&0), Φ(q, λr:num. 0), y(depth_site(&0)))), "+
					"    module_sum(window_field(S, z).mul, "+
					"        window_field(S, z).one, "+
					"        {j:num | j < s + 1}, "+
					"        λj:num. "+
					"            Fa(e, "+
					"                COND(depth_site(&0) = depth_site(&0), Φ(q, λr:num. 0), y(depth_site(&0))), "+
					"                COND(conv_depth(g, j) = depth_site(&0), Φ(q, λr:num. 0), y(conv_depth(g, j))), "+
					"                j)))",
				By(
					At(
						inputBody,
						a.Term("e"),
						a.Term("λv:(num → real). COND(v = depth_site(&0), Φ(q, λr:num. 0), y(v))")),
					word))
			factors := a.Have(
				"Away from the origin the labels are unchanged",
				Statement{
					Binders:    "∀j:num.",
					Hypotheses: []string{"j ∈ {j:num | j < s + 1}"},
					Conclusion: "Fa(e, " +
						"    COND(depth_site(&0) = depth_site(&0), Φ(q, λr:num. 0), y(depth_site(&0))), " +
						"    COND(conv_depth(g, j) = depth_site(&0), Φ(q, λr:num. 0), y(conv_depth(g, j))), " +
						"    j) = " +
						"Fa(e, Φ(q, λr:num. 0), y(conv_depth(g, j)), j)",
				},
				Derive(func(a *Argument) {
					a.Fix()
					a.Assume()
					a.Do(By(Normalized, At(apart, a.Term("j"))))
				}))
			product := a.Have(
				"The product of the input factors is unchanged",
				"module_sum(window_field(S, z).mul, "+
					"    window_field(S, z).one, "+
					"    {j:num | j < s + 1}, "+
					"    λj:num. "+
					"        Fa(e, "+
					"            COND(depth_site(&0) = depth_site(&0), Φ(q, λr:num. 0), y(depth_site(&0))), "+
					"            COND(conv_depth(g, j) = depth_site(&0), Φ(q, λr:num. 0), y(conv_depth(g, j))), "+
					"            j)) = "+
					"module_sum(window_field(S, z).mul, "+
					"    window_field(S, z).one, "+
					"    {j:num | j < s + 1}, "+
					"    λj:num. Fa(e, Φ(q, λr:num. 0), y(conv_depth(g, j)), j))",
				By(
					factors,
					At(
						finite_sum.ModuleSumCongruence,
						a.Term("window_field(S, z).mul"),
						a.Term("window_field(S, z).one"),
						a.Term("{j:num | j < s + 1}"),
						a.Term(
							"λj:num. "+
								"    Fa(e, "+
								"        COND(depth_site(&0) = depth_site(&0), Φ(q, λr:num. 0), y(depth_site(&0))), "+
								"        COND(conv_depth(g, j) = depth_site(&0), Φ(q, λr:num. 0), y(conv_depth(g, j))), "+
								"        j)"),
						a.Term("λj:num. Fa(e, Φ(q, λr:num. 0), y(conv_depth(g, j)), j)"))))
			labels := a.Have(
				"The label function of the coefficient is the number labels of the digits",
				"(λi:num. "+
					"    COND(i < V.legs, "+
					"        number_label( "+
					"            COND(V.site(i) = depth_site(&0), Φ(q, λr:num. 0), y(V.site(i)))(num_pair(i, 0))), "+
					"        λj:num. 0)) = "+
					"(λi:num. COND(i < conv_leg_count(k, s), number_label(digits(i)), λj:num. 0))",
				Derive(func(a *Argument) {
					a.Do(Funext())
					a.Fix()
					a.Fix()
					a.Do(By(legs, At(inputDigits, a.Term("i"))))
				}))
			a.Do(By(initial, product, taps, labels))
		})
		return ctx.Theorem(headline, func(
			a *Argument,
			S, z, U, W, I1, I2, k, s, g, L, Φ, originPart, Fa, e, q, y, d *TermWrapper,
			price, validLift, multipliers, finiteGroup, anchor, factors, column, originColumn, elsewhere, spacing,
			word, tapsAgree, blockScalar, blockLetters, outputValues, auxiliaryValues Fact,
		) {
			absolute := a.Have(
				"The window valuation is an ultrametric log-absolute value",
				"ultrametric_log_abs(window_field(S, z), window_valuation(S, z))",
				By(tensor_functional.TensorFunctionalValuation.Read(price)))
			scalar := a.Have(
				"The window operations form a field",
				"field_on(window_field(S, z))",
				By(ultrametric_log_abs.LogAbsField.Read(absolute)))
			source := a.Conjuncts(
				GroupPremises(
					finiteGroup,
					originColumn,
					elsewhere,
					spacing,
					At(SourceLabels, S, z, U, W, I1, I2, k, s, g, L, Φ, e, q, y, d)),
				"Read the coefficient through the number labels of the legs",
				"Every output exponent lies below the level")
			slots := a.Conjuncts(
				GroupPremises(column, At(ColumnSlots, S, z, k, s, Φ, q, d)),
				"The taps of the inputs keep their letters",
				"The input queries keep their taps and clear their active coefficient legs",
				"The output queries read the convolution coefficients and the exponents",
				"The auxiliary queries read zero and the input entries",
				"Below the attached queries the column does not depend on the exponents")
			sites := a.Conjuncts(
				At(AttachedSites, S, z, U, W, I1, I2, k, s, g),
				"The input legs keep their sites",
				"Locate the legs of the output triples",
				"Locate the legs of the auxiliary triples")
			input := a.Conjuncts(
				At(AttachedLegs, S, z, U, W, I1, I2, k, s, g),
				"Count the input legs",
				"Locate an input leg and read its labels",
				"Beyond the input legs",
				"Count the attached legs",
				"Locate an attached leg and read its labels",
				"Beyond the attached legs")
			apart := a.Have(
				"Every depth site lies away from the origin",
				"∀j:num. conv_depth(g, j) ≠ depth_site(&0)",
				Derive(func(a *Argument) {
					a.Fix()
					a.Do(Simp(Fwd(ConvDepthDef)))
					a.Do(By(At(PositiveSites, g, a.Term("j")), spacing))
				}))
			numbers := a.Let(
				"digits",
				a.Term("λi:num. «labels»(«attached».site(i), num_pair(i, 0))"))
			values := a.Conjuncts(
				GroupPremises(
					numbers,
					sites[0],
					sites[1],
					sites[2],
					apart,
					slots[2],
					slots[3],
					slots[4],
					At(readSlots, S, z, U, W, I1, I2, k, s, g, Φ, y, q, d, a.Term("digits"))),
				"Read the digits on the input legs",
				"Read the digits on the output triples",
				"Read the digits on the auxiliary triples")
			inputCoefficient := a.Have(
				"The coefficient of the input list at any labels is the tap factor times the input factors",
				Statement{
					Binders:    "∀input:(num → num). ∀row:((num → real) → num → num).",
					Hypotheses: []string{"input ∈ cone_assignments(«inputs»)"},
					Conclusion: "«inputs».body(input).coeff(λi:num. " +
						"        COND(i < «inputs».legs, " +
						"            number_label(row(«inputs».site(i), num_pair(i, 0))), " +
						"            λj:num. 0)) = " +
						"window_field(S, z).mul(originPart(input, row(depth_site(&0))), " +
						"    module_sum(window_field(S, z).mul, " +
						"        window_field(S, z).one, " +
						"        {j:num | j < s + 1}, " +
						"        λj:num. Fa(input, row(depth_site(&0)), row(conv_depth(g, j)), j)))",
				},
				Derive(func(a *Argument) {
					a.Fix()
					a.Fix()
					member := a.Assume()
					a.Do(By(
						At(InputBody, S, z, U, I1, I2, k, s, g, originPart, Fa, a.Term("input"), a.Term("row")),
						price,
						validLift,
						multipliers,
						finiteGroup,
						anchor,
						factors,
						member))
				}))
			inputBlock := a.Have(
				"The coefficient of the input list at the digits is the input block",
				"«inputs».body(e).coeff( "+
					"    λi:num. COND(i < conv_leg_count(k, s), number_label(digits(i)), λj:num. 0)) = "+
					"«inputBlock»",
				By(
					At(earlierInput, S, z, k, s, g, a.Term("«inputs»"), Φ, originPart, Fa, e, q, y, a.Term("digits")),
					inputCoefficient,
					word,
					input[0],
					tapsAgree,
					values[0],
					apart))
			body := a.Have(
				"The coefficient of the attached list at the digits is the product of the three blocks",
				"«attached».body(e).coeff( "+
					"    λi:num. COND(i < «attachedLegs», number_label(digits(i)), λj:num. 0)) = "+
					"window_field(S, z).mul(window_field(S, z).mul(«inputBlock», «outputBlock»), «auxiliaryBlock»)",
				By(
					At(
						AugmentedBody,
						S,
						z,
						U,
						W,
						I1,
						I2,
						k,
						s,
						g,
						e,
						q,
						y,
						a.Term("digits"),
						d,
						a.Term("«inputBlock»")),
					scalar,
					word,
					blockScalar,
					inputBlock,
					blockLetters,
					values[1],
					values[2],
					outputValues,
					auxiliaryValues))
			a.Do(By(source[0], body, numbers, source[1]))
		})
	}),
})}
