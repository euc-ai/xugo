// convolution_stages_start.go — the first stage of the restriction of a
// block: before any active line is processed the stage tensor is the
// transformed tensor, whose coefficient at a word is the weighted sum over
// the row of the word's origin label of the coefficients of the attached
// term at the columns of the row.

package convolution_window

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/ultrametric_log_abs"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_context"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/probe_lattice"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_functional"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_window"
	"github.com/euc-ai/xugo/library/registry"
)

// StagesStart — before any active line is processed the stage
// tensor of a block at an assignment is the transformed tensor: both carry
// the origin basis at the origin and the labels of the attached term
// elsewhere, and on each word of these labels the tap factor times the
// product of the line factors is the sum over the row of the word's origin
// label of the weight of each choice times the coefficient of the attached
// term at its column, the line factors collecting into the output powers,
// the input factors and the auxiliary entries and each output power
// expanding into the power series of its discrepancy.
var StagesStart = stagesStartThm{family.Add(registry.ProofEntry{
	Name: "StagesStart",
	Key:  "prop_9a22935d24e64acf",
	Build: family.Sections(Statement{
		Binders: "∀S:window_system(D). " +
			"∀z:D. " +
			"∀U W:(num → D → rational_function(complex)). " +
			"∀I₁ I₂:prod(real, real). " +
			"∀k s:num. " +
			"∀g r:real. " +
			"∀B l:num. " +
			"∀ι:((num → real) → num). " +
			"∀γ:((num → real) → rational_function(complex)). " +
			"∀A J:set(num → real). " +
			"∀L:num. " +
			"∀Lz:set(num → num). " +
			"∀Δ:((num → num) → num → rational_function(complex)). " +
			"∀Rz:((num → num) → set(num → num)). " +
			"∀Φ:((num → num) → (num → num) → num → num). " +
			"∀wz:((num → num) → (num → num) → rational_function(complex)). " +
			"∀Yz Zz Xz:((num → num) → site_tensor(rational_function(complex), num → real)). " +
			"∀originPart:((num → num) → (num → num) → rational_function(complex)). " +
			"∀Fa Fz Fx:((num → num) → (num → num) → (num → num) → num → rational_function(complex)). " +
			"∀Fc:(num → (num → num) → ((num → real) → num → num) → num → rational_function(complex)). " +
			"∀Dg:(num → (num → num) → site_tensor(rational_function(complex), num → real)). " +
			"∀e:(num → num).",
		Hypotheses: []string{
			"window_block_on(S, z)",
			"0 < k",
			"0 < s",
			"&0 < g",
			"∀j:num. j < s + 1 ⇒ U(j, z) ∈ window_field(S, z).carrier",
			"∀j:num. j < s ⇒ W(j, z) ∈ window_field(S, z).carrier",
			"A = conv_sites(k, s, g, r, I₁, I₂)",
			"finite(A)",
			"cone_context_on(window_field(S, z), window_valuation(S, z), «inputs»)",
			"cone_context_on(window_field(S, z), window_valuation(S, z), «attached»)",
			"k * l < L",
			"Lz = «inputTerm»(εx:(num → num). x ∈ cone_assignments(«inputs»)).labels(depth_site(&0))",
			"∀u:(num → num). ∀j:num. " +
				"    u ∈ Lz ∧ j < conv_output_count(k, s) ⇒ " +
				"    (Δ(u, j) ∈ window_field(S, z).carrier ∧ " +
				"        (Δ(u, j) = window_field(S, z).zero ∨ window_valuation(S, z)(Δ(u, j)) ≤ &0)) ∧ " +
				"    (∀b₁ r₁:num. " +
				"        r₁ < b₁ ⇒ " +
				"        module_sum(window_field(S, z).add, " +
				"            window_field(S, z).zero, " +
				"            {i:num | i < b₁}, " +
				"            λi:num. " +
				"                window_field(S, z).mul( " +
				"                    monoid_pow(window_field(S, z).mul, window_field(S, z).one, Δ(u, j), i), " +
				"                    power_query_entry(window_field(S, z), " +
				"                        W(rem(j, s), z), " +
				"                        S.modulus(z), " +
				"                        S.lift(z, conv_coeff(S.ring(z), k, div(j, s), «letters»(u))), " +
				"                        r₁, " +
				"                        i))) = " +
				"        monoid_pow(window_field(S, z).mul, " +
				"            window_field(S, z).one, " +
				"            window_field(S, z).mul(W(rem(j, s), z), «liftedSum»(u, j)), " +
				"            r₁))",
			"Rz = " +
				"λu:(num → num). " +
				"    indexed_functions({j:num | j < conv_output_count(k, s)}, λj:num. 0, λj:num. {i:num | i < L})",
			"Φ = «column»",
			"wz = " +
				"λu d:(num → num). " +
				"    module_sum(window_field(S, z).mul, " +
				"        window_field(S, z).one, " +
				"        {j:num | j < conv_output_count(k, s)}, " +
				"        λj:num. monoid_pow(window_field(S, z).mul, window_field(S, z).one, Δ(u, j), d(j)))",
			"Yz = " +
				"λx:(num → num). " +
				"    cone_term(window_field(S, z), cone_truncate(window_field(S, z), L, «attached»), x)",
			"Zz = " +
				"λe:(num → num). " +
				"    site_tensor_of(«originLabels»(e), " +
				"        λy:((num → real) → num → num). " +
				"            COND(y ∈ indexed_functions(A, λv:(num → real). λi:num. 0, «originLabels»(e)), " +
				"                «transformed»(e, y), " +
				"                window_field(S, z).zero))",
			"Xz = " +
				"λe:(num → num). " +
				"    site_tensor_of(«inputTerm»(e).labels, " +
				"        λy:((num → real) → num → num). " +
				"            window_field(S, z).mul(module_sum(window_field(S, z).mul, " +
				"                    window_field(S, z).one, " +
				"                    J, " +
				"                    λδ:(num → real). «weight»(δ, y(δ))), " +
				"                «inputTerm»(e).coeff(y)))",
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
			"Fz = " +
				"λinput letters p:(num → num). λj:num. " +
				"    window_field(S, z).mul(window_field(S, z).mul(module_sum(window_field(S, z).mul, " +
				"                window_field(S, z).one, " +
				"                {a:num | a < 2 * k - 1}, " +
				"                λa:num. " +
				"                    monoid_pow(window_field(S, z).mul, " +
				"                        window_field(S, z).one, " +
				"                        window_field(S, z).mul(W(j, z), «lifted»(input, a)), " +
				"                        p(num_pair(conv_leg_count(k, s) + 3 * (a * s + j) + 1, 0)))), " +
				"            module_sum(window_field(S, z).mul, " +
				"                window_field(S, z).one, " +
				"                {i:num | i < 2 * k}, " +
				"                λi:num. " +
				"                    monoid_pow(window_field(S, z).mul, " +
				"                        window_field(S, z).one, " +
				"                        window_field(S, z).mul(U(j, z), S.lift(z, input(i))), " +
				"                        p(num_pair(conv_leg(k, s, i, j) + 1, 0))))), " +
				"        module_sum(window_field(S, z).mul, " +
				"            window_field(S, z).one, " +
				"            {i:num | i < 2 * k}, " +
				"            λi:num. " +
				"                power_query_entry(window_field(S, z), " +
				"                    window_field(S, z).mul(W(j, z), window_field(S, z).inv(U(j, z))), " +
				"                    S.modulus(z), " +
				"                    window_field(S, z).zero, " +
				"                    p(num_pair(«auxiliaryStart» + 3 * (i * s + j) + 1, 0)), " +
				"                    letters(num_pair(conv_leg(k, s, i, j) + 2, 0)))))",
			"Fc = " +
				"λt:num. λe:(num → num). λy:((num → real) → num → num). λj:num. " +
				"    COND(j < s, " +
				"        COND(j < t, " +
				"            Fx(e, y(depth_site(&0)), y(conv_depth(g, j)), j), " +
				"            Fz(e, y(depth_site(&0)), y(conv_depth(g, j)), j)), " +
				"        Fa(e, y(depth_site(&0)), y(conv_depth(g, j)), j))",
			"Dg = " +
				"λt:num. λe:(num → num). " +
				"    site_tensor_of(«stageLabels»(t, e), " +
				"        λy:((num → real) → num → num). " +
				"            COND(y ∈ indexed_functions(A, λv:(num → real). λi:num. 0, «stageLabels»(t, e)), " +
				"                «stageCoeff»(t, e, y), " +
				"                window_field(S, z).zero))",
			"e ∈ cone_assignments(«inputs»)",
		},
		Conclusion: "Dg(0, e) = Zz(e)",
		Abbrev: Abbrev{
			{Name: "inputs", Text: "conv_inputs(S, z, U, I₁, I₂, k, s, g)"},
			{Name: "attached", Text: "conv_attached(S, z, U, W, I₁, I₂, k, s, g)"},
			{Name: "auxiliaryStart", Text: "conv_leg_count(k, s) + 3 * conv_output_count(k, s)"},
			{Name: "attachedLegs", Text: "«auxiliaryStart» + 3 * (2 * k * s)"},
			{Name: "inputTerm", Text: "λx:(num → num). " +
				"    cone_term(window_field(S, z), cone_truncate(window_field(S, z), l, «inputs»), x)"},
			// The tap letters of an origin label.
			{Name: "letters", Text: "λu:(num → num). λa:num. u(num_pair(a, 0))"},
			// The convolution of the lifted tap letters at the coefficient of
			// the output query j.
			{Name: "liftedSum", Text: "λu:(num → num). λj:num. " +
				"    module_sum(window_field(S, z).add, " +
				"        window_field(S, z).zero, " +
				"        conv_diag(k, div(j, s)), " +
				"        λi:num. " +
				"            window_field(S, z).mul(S.lift(z, u(num_pair(i, 0))), " +
				"                S.lift(z, u(num_pair(k + (div(j, s) - i), 0)))))"},
			// The convolution of the lifted letters of an input at the
			// coefficient m.
			{Name: "lifted", Text: "λinput:(num → num). λm:num. " +
				"    module_sum(window_field(S, z).add, " +
				"        window_field(S, z).zero, " +
				"        conv_diag(k, m), " +
				"        λw:num. window_field(S, z).mul(S.lift(z, input(w)), S.lift(z, input(k + (m - w)))))"},
			// The power of the output multiplier of the line of the output query
			// j times the lifted convolution of the assignment, at the exponent
			// the word carries on the power leg of the query.
			{Name: "outputPower", Text: "λj:num. " +
				"    monoid_pow(window_field(S, z).mul, " +
				"        window_field(S, z).one, " +
				"        window_field(S, z).mul(W(rem(j, s), z), «lifted»(e, div(j, s))), " +
				"        y(conv_depth(g, rem(j, s)), num_pair(conv_leg_count(k, s) + 3 * j + 1, 0)))"},
			// The entry of the auxiliary query j of a ratio, at the exponent on
			// its power leg and the input exponent of its line.
			{Name: "auxiliaryEntry", Text: "λj:num. " +
				"    power_query_entry(window_field(S, z), " +
				"        window_field(S, z).mul(W(rem(j, s), z), window_field(S, z).inv(U(rem(j, s), z))), " +
				"        S.modulus(z), " +
				"        window_field(S, z).zero, " +
				"        y(conv_depth(g, rem(j, s)), num_pair(«auxiliaryStart» + 3 * j + 1, 0)), " +
				"        q(num_pair(conv_leg(k, s, div(j, s), rem(j, s)) + 2, 0)))"},
			// The entry of the output query j at the exponent t.
			{Name: "outputEntry", Text: "λj t:num. " +
				"    power_query_entry(window_field(S, z), " +
				"        W(rem(j, s), z), " +
				"        S.modulus(z), " +
				"        S.lift(z, conv_coeff(S.ring(z), k, div(j, s), e)), " +
				"        y(conv_depth(g, rem(j, s)), num_pair(conv_leg_count(k, s) + 3 * j + 1, 0)), " +
				"        t)"},
			// The tap factor times the input factors at the cleared column.
			{Name: "inputBlock", Text: "window_field(S, z).mul(originPart(e, q), " +
				"    module_sum(window_field(S, z).mul, " +
				"        window_field(S, z).one, " +
				"        {j:num | j < s + 1}, " +
				"        λj:num. Fa(e, Φ(q, λr:num. 0), y(conv_depth(g, j)), j)))"},
			// The weight of a word at an active site: the correction ratio of
			// the site to the gain of the exponents the word carries on the
			// power legs of the input queries of its line.
			{Name: "weight", Text: "λv:(num → real). λα:(num → num). " +
				"    monoid_pow(window_field(S, z).mul, " +
				"        window_field(S, z).one, " +
				"        γ(v), " +
				"        conv_gain(k, B, λi:num. α(num_pair(conv_leg(k, s, i, ι(v)) + 1, 0))))"},
			// The labels of the stage tensor: the new basis at the origin and
			// the active sites of the first t lines, the old basis elsewhere.
			{Name: "stageLabels", Text: "λt:num. λe:(num → num). λv:(num → real). " +
				"    COND(v = depth_site(&0) ∨ v ∈ conv_active(t, g), Xz(e).labels(v), Yz(e).labels(v))"},
			{Name: "originLabels", Text: "λe:(num → num). λv:(num → real). " +
				"    COND(v = depth_site(&0), Lz, Yz(e).labels(v))"},
			// The coefficient of a word at stage t: the tap factor times the
			// factors of the s + 1 lines.
			{Name: "stageCoeff", Text: "λt:num. λe:(num → num). λy:((num → real) → num → num). " +
				"    window_field(S, z).mul(originPart(e, y(depth_site(&0))), " +
				"        module_sum(window_field(S, z).mul, " +
				"            window_field(S, z).one, " +
				"            {j:num | j < s + 1}, " +
				"            λj:num. Fc(t, e, y, j)))"},
			// The coefficient of the transformed tensor: the weighted sum over
			// the row of the origin label of the coefficients of the attached
			// term at the columns of the row.
			{Name: "transformed", Text: "λe:(num → num). λy:((num → real) → num → num). " +
				"    module_sum(window_field(S, z).add, " +
				"        window_field(S, z).zero, " +
				"        Rz(y(depth_site(&0))), " +
				"        λa:(num → num). " +
				"            window_field(S, z).mul(wz(y(depth_site(&0)), a), " +
				"                Yz(e).coeff( " +
				"                    λv:(num → real). COND(v = depth_site(&0), Φ(y(depth_site(&0)), a), y(v)))))"},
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
		// The ratio of the output multiplier of an active line to its input
		// multiplier is a scalar.
		multiplierRatios := ctx.Lemma(Statement{
			Binders: "∀S:window_system(D). ∀z:D. ∀U W:(num → D → rational_function(complex)). ∀s:num.",
			Hypotheses: []string{
				"field_on(window_field(S, z))",
				"∀j:num. j < s + 1 ⇒ U(j, z) ∈ window_field(S, z).carrier",
				"∀j:num. j < s ⇒ W(j, z) ∈ window_field(S, z).carrier",
			},
			Conclusion: "∀j:num. " +
				"    j < s ⇒ " +
				"    window_field(S, z).mul(W(j, z), window_field(S, z).inv(U(j, z))) ∈ window_field(S, z).carrier",
		}, func(
			a *Argument,
			S *Expr[WindowSystem[D]],
			z *Expr[D],
			U, W *Arrow2[Nat, D, blockScalar],
			s *Expr[Nat],
			fieldOn, inputUnits, outputUnits Fact,
		) {
			j := a.FixAs[Nat]("j")
			active := a.Assume()
			full := a.Have(
				"An active line is one of the s + 1 lines",
				"j < s + 1",
				ByArith(active))
			inverse := a.Have(
				"The inverse of the input multiplier is a scalar",
				"window_field(S, z).inv(U(j, z)) ∈ window_field(S, z).carrier",
				By(full, inputUnits.At(j), At(field.InvIn.Read(fieldOn), a.Term("U(j, z)"))))
			a.Show(
				"The product of two scalars is a scalar",
				By(
					active,
					outputUnits.At(j),
					inverse,
					At(
						comm_ring.MulIn.Read(field.RingOn.Read(fieldOn)),
						a.Term("W(j, z)"),
						a.Term("window_field(S, z).inv(U(j, z))"))))
		})
		// An assignment of the input list assigns a letter of the block to
		// each of the 2k inputs.
		assignmentLetters := ctx.Lemma(Statement{
			Binders: "∀S:window_system(D). " +
				"∀z:D. " +
				"∀U:(num → D → rational_function(complex)). " +
				"∀I₁ I₂:prod(real, real). " +
				"∀k s:num. " +
				"∀g:real. " +
				"∀e:(num → num).",
			Hypotheses: []string{"e ∈ cone_assignments(«inputs»)"},
			Conclusion: "∀i:num. i < 2 * k ⇒ e(i) ∈ S.ring(z).carrier",
			Abbrev: Abbrev{
				{Name: "fresh", Text: "fresh_context(window_field(S, z), " +
					"    2 * k, " +
					"    λx:num. window_group(S, z).carrier, " +
					"    conv_sector(k, I₁, I₂))"},
				{Name: "probe", Text: "λq:num. " +
					"    power_query(window_field(S, z), " +
					"        window_group(S, z), " +
					"        conv_sector(k, I₁, I₂, div(q, s + 1)), " +
					"        S.lift(z), " +
					"        U(rem(q, s + 1), z), " +
					"        S.modulus(z), " +
					"        depth_site(&0), " +
					"        depth_site(&(rem(q, s + 1) + 1) * g))"},
			},
		}, func(
			a *Argument,
			S *Expr[WindowSystem[D]],
			z *Expr[D],
			U *Arrow2[Nat, D, blockScalar],
			I1, I2 *Expr[Prod[Real, Real]],
			k, s *Expr[Nat],
			g *Expr[Real],
			e *Arrow[Nat, Nat],
			assignment Fact,
		) {
			alphabet := a.Have(
				"The carrier of the group of the block is its alphabet of letters",
				"window_group(S, z).carrier = S.ring(z).carrier",
				By(tensor_window.WindowGroupDef, module_record.AdditiveGroupDef, group.GroupCarrierDef))
			attach := a.Have(
				"The input list attaches the input queries to the fresh context",
				"«inputs» = "+
					"probe_list_attach(window_field(S, z), "+
					"    «fresh», "+
					"    «probe», "+
					"    λq:num. λx:(num → num). x(div(q, s + 1)), "+
					"    2 * k * (s + 1))",
				By(ConvInputsDef, FreshQueriesDef))
			pull := a.Have(
				"The assignment pulls back to an assignment of the fresh context",
				"cone_assignment_pull(«fresh».arity, λi:num. i, e) ∈ cone_assignments(«fresh»)",
				By(
					attach,
					assignment,
					At(
						probe_lattice.ProbeListAttachOldVariables,
						a.Term("window_field(S, z)"),
						a.Term("«fresh»"),
						a.Term("«probe»"),
						a.Term("λq:num. λx:(num → num). x(div(q, s + 1))"),
						a.Term("2 * k * (s + 1)"))))
			letters := a.Have(
				"The fresh context has the 2k inputs as its variables, each over the alphabet of the group",
				"«fresh».arity = 2 * k ∧ «fresh».alphabet = (λi:num. window_group(S, z).carrier)",
				By(FreshContextDef, cone_context.ConeArityDef, cone_context.ConeAlphabetDef))
			i := a.FixAs[Nat]("i")
			slot := a.Assume()
			coordinate := a.Have(
				"The pulled-back assignment assigns a letter of the group to the input",
				"cone_assignment_pull(«fresh».arity, λi:num. i, e)(i) ∈ window_group(S, z).carrier",
				BySets(
					pull,
					slot,
					At(cone_context.ConeAssignmentsDef, a.Term("«fresh»")),
					At(
						indexed_functions.IndexedFunctionsCoordinate,
						a.Term("{j:num | j < «fresh».arity}"),
						a.Term("λj:num. 0"),
						a.Term("«fresh».alphabet"),
						i,
						a.Term("cone_assignment_pull(«fresh».arity, λi:num. i, e)"))))
			a.Show(
				"The pull-back along the identity reads the assignment itself",
				By(letters, coordinate, alphabet, slot, cone_context.ConeAssignmentPullDef))
		})
		// The lifts of the letters of an assignment and of their convolution
		// coefficients, and the modulus, are scalars.
		liftLetters := ctx.Lemma(Statement{
			Binders: "∀S:window_system(D). ∀z:D. ∀k s:num. ∀e:(num → num).",
			Hypotheses: []string{
				"window_ring_on(S, z)",
				"∀i:num. i < 2 * k ⇒ e(i) ∈ S.ring(z).carrier",
			},
			Conclusion: "(∀r:num. " +
				"    S.lift(z, conv_coeff(S.ring(z), k, div(r, s), e)) ∈ window_field(S, z).carrier) ∧ " +
				"S.modulus(z) ∈ window_field(S, z).carrier ∧ " +
				"(∀i:num. i < 2 * k ⇒ S.lift(z, e(i)) ∈ window_field(S, z).carrier)",
		}, func(
			a *Argument,
			S *Expr[WindowSystem[D]],
			z *Expr[D],
			k, s *Expr[Nat],
			e *Arrow[Nat, Nat],
			ringOn, letters Fact,
		) {
			ring := a.Conjuncts(
				a.Have(
					"The letters form a ring whose lifts are scalars, as is the modulus",
					"comm_ring_on(S.ring(z)) ∧ "+
						"S.modulus(z) ∈ window_field(S, z).carrier ∧ "+
						"(∀x:num. x ∈ S.ring(z).carrier ⇒ S.lift(z, x) ∈ window_field(S, z).carrier)",
					By(ringOn, At(tensor_window.WindowRingOnDef, S, z))),
				"The letters form a commutative ring",
				"The modulus is a scalar",
				"The lift of a letter is a scalar")
			outputs := a.Have(
				"The lift of each convolution coefficient is a scalar",
				"∀r:num. S.lift(z, conv_coeff(S.ring(z), k, div(r, s), e)) ∈ window_field(S, z).carrier",
				Derive(func(b *Argument) {
					b.FixAs[Nat]("r")
					b.Show(
						"The coefficient is a letter, so its lift is a scalar",
						By(
							ring[0],
							letters,
							At(OutputResidue, S, z, k, b.Term("div(r, s)"), e),
							ring[2].At(b.Term("conv_coeff(S.ring(z), k, div(r, s), e)"))))
				}))
			inputs := a.Have(
				"The lift of each letter of the assignment is a scalar",
				"∀i:num. i < 2 * k ⇒ S.lift(z, e(i)) ∈ window_field(S, z).carrier",
				Derive(func(b *Argument) {
					i := b.FixAs[Nat]("i")
					slot := b.Assume()
					b.Show(
						"The letter is a letter of the block",
						By(slot, letters.At(i), ring[2].At(b.Term("e(i)"))))
				}))
			a.Show(
				"Collect the three facts",
				By(outputs, inputs, ring[1]))
		})
		return ctx.Theorem(headline, func(
			a *Argument,
			S *Expr[WindowSystem[D]],
			z *Expr[D],
			U, W *Arrow2[Nat, D, blockScalar],
			I1, I2 *Expr[Prod[Real, Real]],
			k, s *Expr[Nat],
			g, r *Expr[Real],
			B, l *Expr[Nat],
			ι *Arrow[Fun[Nat, Real], Nat],
			γ *Arrow[Fun[Nat, Real], blockScalar],
			A, J *Expr[Set[Fun[Nat, Real]]],
			L *Expr[Nat],
			Lz *Expr[Set[Fun[Nat, Nat]]],
			Δ *Arrow2[Fun[Nat, Nat], Nat, blockScalar],
			Rz *Arrow[Fun[Nat, Nat], Set[Fun[Nat, Nat]]],
			Φ *Arrow2[Fun[Nat, Nat], Fun[Nat, Nat], Fun[Nat, Nat]],
			wz *Arrow2[Fun[Nat, Nat], Fun[Nat, Nat], blockScalar],
			Yz, Zz, Xz *Arrow[Fun[Nat, Nat], SiteTensor[blockScalar, Fun[Nat, Real]]],
			originPart *Arrow2[Fun[Nat, Nat], Fun[Nat, Nat], blockScalar],
			Fa, Fz, Fx *Expr[Fun[Fun[Nat, Nat], Fun[Fun[Nat, Nat], Fun[Fun[Nat, Nat], Fun[Nat, blockScalar]]]]],
			Fc *Expr[Fun3[Nat, Fun[Nat, Nat], Fun2[Fun[Nat, Real], Nat, Nat], Fun[Nat, blockScalar]]],
			Dg *Arrow2[Nat, Fun[Nat, Nat], SiteTensor[blockScalar, Fun[Nat, Real]]],
			e *Arrow[Nat, Nat],
			block, positiveK, lines, positiveG, inputUnits, outputUnits, sites, finiteSites, inputContext, attachedContext Fact,
			truncation, originBasis, errors, rows, column, weights, targetTerms, transformedTensor, inputTensor Fact,
			tapFactor, inputFactor, stageFactor, lineFactor, stageTensor, assignment Fact,
		) {
			inputs := a.TermAs[ConeContext[blockScalar]]("«inputs»")
			attached := a.TermAs[ConeContext[blockScalar]]("«attached»")
			local := a.Conjuncts(
				a.Unfolded(block, WindowBlockOnDef),
				"The price of the block is a tensor functional",
				"The ring of the block is a window ring",
				"The group of the block is finite",
				"The group of the block is abelian",
				"The lifts of the block lift its letters at the valuation")
			functional, ringOn, finiteGroup, lift := local[0], local[1], local[2], local[4]
			absolute := a.Have(
				"The valuation of the block is an ultrametric log-absolute value",
				"ultrametric_log_abs(window_field(S, z), window_valuation(S, z))",
				By(tensor_functional.TensorFunctionalValuation.Read(functional)))
			scalarField := a.Have(
				"The operations of the block form a field",
				"field_on(window_field(S, z))",
				By(ultrametric_log_abs.LogAbsField.Read(absolute)))
			blockSites := a.Conjuncts(
				GroupPremises(positiveK, lines, At(QuerySites, S, z, U, W, I1, I2, k, s, g, r)),
				"The sites of the attached list lie among the sites of the block",
				"The sites of the input list lie among the sites of the block")
			ambient := a.Have(
				"The sites of both lists lie in A",
				"cone_sites(«attached», r) ⊆ A ∧ cone_sites(«inputs», r) ⊆ A",
				Derive(func(b *Argument) {
					b.Do(sites.Rw())
					b.Show(
						"A is the set of sites of the block",
						By(blockSites[0], blockSites[1]))
				}))
			target := a.Have(
				"The scaled input tensor carries the labels of the truncated input term",
				"Xz(e).labels = «inputTerm»(e).labels",
				Derive(func(b *Argument) {
					b.Do(inputTensor.Rw())
					b.Show(
						"Read the labels of the tensor built from them",
						By(site_tensor.SiteLabelsDef))
				}))
			origin := a.Have(
				"The origin is a site of the block",
				"depth_site(&0) ∈ A",
				Derive(func(b *Argument) {
					b.Do(Simp(Fwd(sites), Fwd(ConvSitesDef)))
					b.Show(
						"It is the first of the sites",
						BySets())
				}))
			source := a.Conjuncts(
				GroupPremises(
					scalarField,
					inputContext,
					attachedContext,
					ambient,
					finiteSites,
					At(Assignments, S, z, U, W, I1, I2, k, s, g),
					originBasis,
					targetTerms,
					assignment,
					target,
					At(SiteBasis, S, z, r, A, inputs, attached, l, L, Lz, Xz, Yz, e)),
				"The scaled input tensor carries the origin basis at the origin",
				"The truncated attached term at the assignment is a tensor on A")
			attachedTerm := a.Have(
				"The attached term at the assignment is the truncated attached list read there",
				"Yz(e) = cone_term(window_field(S, z), cone_truncate(window_field(S, z), L, «attached»), e)",
				Derive(func(b *Argument) {
					b.Do(targetTerms.Rw())
					b.Do(Basic())
				}))
			ratios := a.Have(
				"The ratio of the output multiplier of each active line to its input multiplier is a scalar",
				Statement{
					Binders:    "∀j:num.",
					Hypotheses: []string{"j < s"},
					Conclusion: "window_field(S, z).mul(W(j, z), window_field(S, z).inv(U(j, z))) ∈ " +
						"window_field(S, z).carrier",
				},
				By(scalarField, inputUnits, outputUnits, At(multiplierRatios, S, z, U, W, s)))
			entries := a.Have(
				"On every word of the origin basis and the attached "+
					"labels the stage coefficient is the transformed one",
				Statement{
					Binders: "∀y:((num → real) → num → num).",
					Hypotheses: []string{
						"y(depth_site(&0)) ∈ Lz",
						"∀v:(num → real). v ≠ depth_site(&0) ⇒ y(v) ∈ Yz(e).labels(v)",
					},
					Conclusion: "«stageCoeff»(0, e, y) = «transformed»(e, y)",
				},
				Derive(func(b *Argument) {
					y := b.FixAs[Fun2[Fun[Nat, Real], Nat, Nat]]("y")
					labels := b.Conjuncts(
						b.Assume(),
						"The word's letter at the origin is an origin label",
						"Off the origin the word carries labels of the attached term")
					originLabel, otherLabels := labels[0], labels[1]
					q, originLetter := b.LetAs[Fun[Nat, Nat]]("q", "y(depth_site(&0))")
					level := b.Have(
						"The level is positive",
						"0 < L",
						ByArith(truncation))
					lifts := b.Conjuncts(
						GroupPremises(
							ringOn,
							GroupPremises(assignment, At(assignmentLetters, S, z, U, I1, I2, k, s, g, e)),
							At(liftLetters, S, z, k, s, e)),
						"The lifts of the convolution coefficients of the assignment are scalars",
						"The modulus is a scalar",
						"The lifts of the letters of the assignment are scalars")
					attachedLabels := b.Have(
						"Off the origin the word carries labels of the truncated attached term",
						Statement{
							Binders:    "∀v:(num → real).",
							Hypotheses: []string{"v ≠ depth_site(&0)"},
							Conclusion: "y(v) ∈ " +
								"cone_term(window_field(S, z), cone_truncate(window_field(S, z), L, «attached»), e).labels(v)",
						},
						By(Normalized, targetTerms, otherLabels))
					factors := b.Conjuncts(
						GroupPremises(
							scalarField,
							tapFactor,
							inputFactor,
							stageFactor,
							lineFactor,
							originLetter,
							inputUnits,
							outputUnits,
							lines,
							ratios,
							lifts[0],
							lifts[1],
							lifts[2],
							column,
							At(InputFactors, S, z, U, W, k, s, g, Φ, originPart, Fa, Fz, Fx, Fc, e, q, y)),
						"The tap factor is a scalar",
						"The input factors at the cleared column are scalars",
						"The output powers are scalars",
						"The auxiliary entries are scalars",
						"On an active line the stage factor is the product of the "+
							"output powers, the input factor and the auxiliary entries",
						"On the guard line the stage factor is the input factor",
						"The output entries are scalars at every exponent",
						"Clearing the coefficient legs leaves the tap factor unchanged",
						"A nonzero tap factor forces the tap letters to be the input",
						"The input block is a scalar",
						"A nonzero input block forces the tap letters to be the input")
					powers := b.Have(
						"The powers of the discrepancies of the origin label are scalars",
						Statement{
							Binders:    "∀j t:num.",
							Hypotheses: []string{"j < conv_output_count(k, s)", "t < L"},
							Conclusion: "monoid_pow(window_field(S, z).mul, window_field(S, z).one, Δ(q, j), t) ∈ " +
								"window_field(S, z).carrier",
						},
						Derive(func(c *Argument) {
							j := c.FixAs[Nat]("j")
							t := c.FixAs[Nat]("t")
							bounds := c.Assume()
							discrepancy := c.Have(
								"The discrepancy is a scalar",
								"Δ(q, j) ∈ window_field(S, z).carrier",
								By(originLabel, bounds, errors.At(q, j)))
							c.Show(
								"A power of a scalar is a scalar",
								By(
									discrepancy,
									At(
										comm_monoid.PowIn.Read(comm_ring.MulMonoidOn.Read(field.RingOn.Read(scalarField))),
										c.Term("Δ(q, j)"),
										t)))
						}))
					domain := b.Have(
						"The row of the origin label is the set of choices "+
							"of an exponent below the level at each output query",
						"Rz(q) = "+
							"indexed_functions({j:num | j < conv_output_count(k, s)}, λj:num. 0, λj:num. {i:num | i < L})",
						By(rows))
					zeroRow := b.Have(
						"The zero choice lies in the row",
						"(λj:num. 0) ∈ Rz(q)",
						Derive(func(c *Argument) {
							c.Do(rows.Rw())
							c.Show(
								"Zero lies below the positive level at every query",
								BySets(level, indexed_functions.IndexedFunctionsDef))
						}))
					columns := b.Have(
						"The column of each choice is a label of the attached term at the origin",
						"∀d:(num → num). d ∈ Rz(q) ⇒ Φ(q, d) ∈ Yz(e).labels(depth_site(&0))",
						Derive(func(c *Argument) {
							d := c.FixAs[Fun[Nat, Nat]]("d")
							choice := c.Assume()
							exponents := c.Simplified(choice, Fwd(rows), Fwd(indexed_functions.IndexedFunctionsDef))
							bounded := c.Have(
								"Each exponent of the choice lies below the level",
								"∀r:num. r < conv_output_count(k, s) ⇒ d(r) < L",
								BySets(exponents))
							levels := c.Have(
								"The input level lies below the level, which is positive",
								"l ≤ L ∧ 0 < L",
								ByArith(positiveK, truncation))
							c.Show(
								"Pack the column of the choice",
								By(
									column,
									finiteGroup,
									ringOn,
									lines,
									positiveG,
									levels,
									originBasis,
									targetTerms,
									originLabel,
									bounded,
									At(PackedRow, S, z, U, W, I1, I2, k, s, g, l, L, Lz, Yz, q, d, e)))
						}))
					expanded := b.Have(
						"The coefficient of the attached term at the column of a choice factors into the three blocks",
						Statement{
							Binders:    "∀d:(num → num).",
							Hypotheses: []string{"d ∈ Rz(q)"},
							Conclusion: "Yz(e).coeff(λv:(num → real). COND(v = depth_site(&0), Φ(q, d), y(v))) = " +
								"window_field(S, z).mul(window_field(S, z).mul(«inputBlock», " +
								"        module_sum(window_field(S, z).mul, " +
								"            window_field(S, z).one, " +
								"            {j:num | j < conv_output_count(k, s)}, " +
								"            λj:num. «outputEntry»(j, d(j)))), " +
								"    module_sum(window_field(S, z).mul, " +
								"        window_field(S, z).one, " +
								"        {j:num | j < 2 * k * s}, " +
								"        «auxiliaryEntry»)) ∧ " +
								"(∀r:num. " +
								"    r < conv_output_count(k, s) ⇒ " +
								"    y(conv_depth(g, rem(r, s)), num_pair(conv_leg_count(k, s) + 3 * r + 1, 0)) < L)",
						},
						Derive(func(c *Argument) {
							d := c.FixAs[Fun[Nat, Nat]]("d")
							choice := c.Assume()
							selected := c.Have(
								"The column of the choice is a label of the truncated attached term at the origin",
								"Φ(q, d) ∈ "+
									"cone_term(window_field(S, z), cone_truncate(window_field(S, z), L, «attached»), e).labels( "+
									"    depth_site(&0))",
								By(Normalized, targetTerms, choice, columns.At(d)))
							augmented := c.Conjuncts(
								GroupPremises(
									functional,
									lift,
									inputUnits,
									finiteGroup,
									tapFactor,
									inputFactor,
									column,
									selected,
									attachedLabels,
									positiveG,
									assignment,
									factors[7],
									factors[9],
									factors[10],
									factors[6],
									factors[3],
									At(
										AugmentedEntry,
										S,
										z,
										U,
										W,
										I1,
										I2,
										k,
										s,
										g,
										L,
										Φ,
										originPart,
										Fa,
										e,
										q,
										y,
										d)),
								"The coefficient of the truncated attached term at the column factors into the three blocks",
								"The exponents the word carries on the power legs of the output queries lie below the level")
							c.Do(attachedTerm.Rw())
							c.Show(
								"Read the coefficient of the attached term at the column",
								By(augmented[0], augmented[1]))
						}))
					bounds := b.Have(
						"The exponents the word carries on the power legs of the output queries lie below the level",
						Statement{
							Binders:    "∀r:num.",
							Hypotheses: []string{"r < conv_output_count(k, s)"},
							Conclusion: "y(conv_depth(g, rem(r, s)), num_pair(conv_leg_count(k, s) + 3 * r + 1, 0)) < L",
						},
						By(zeroRow, expanded.At(a.Term("λj:num. 0"))))
					taps := b.Have(
						"When the tap factor is nonzero each output power is the power series of its discrepancy",
						"originPart(e, q) ≠ window_field(S, z).zero ⇒ "+
							"∀j:num. "+
							"    j < conv_output_count(k, s) ⇒ "+
							"    «outputPower»(j) = "+
							"    module_sum(window_field(S, z).add, "+
							"        window_field(S, z).zero, "+
							"        {t:num | t < L}, "+
							"        λt:num. "+
							"            window_field(S, z).mul( "+
							"                monoid_pow(window_field(S, z).mul, window_field(S, z).one, Δ(q, j), t), "+
							"                «outputEntry»(j, t)))",
						Derive(func(c *Argument) {
							nonzero := c.Assume()
							agree := c.Have(
								"The tap letters of the origin label are the input",
								"∀i:num. i < 2 * k ⇒ q(num_pair(i, 0)) = e(i)",
								By(nonzero, factors[8]))
							c.Show(
								"Apply the correction of the origin label at each output query",
								c.ForEach(func(j *Expr[Nat]) Action {
									return By(
										errors,
										originLabel,
										agree,
										bounds,
										At(ActiveEntries, S, z, W, k, s, g, L, Lz, Δ, e, q, y, j))
								}))
						}))
					weighted := b.Have(
						"The weight of a choice is the product of the powers "+
							"of the discrepancies, and its coefficient factors",
						Statement{
							Binders:    "∀d:(num → num).",
							Hypotheses: []string{"d ∈ Rz(q)"},
							Conclusion: "wz(q, d) = " +
								"module_sum(window_field(S, z).mul, " +
								"    window_field(S, z).one, " +
								"    {j:num | j < conv_output_count(k, s)}, " +
								"    λj:num. monoid_pow(window_field(S, z).mul, window_field(S, z).one, Δ(q, j), d(j))) ∧ " +
								"Yz(e).coeff(λv:(num → real). COND(v = depth_site(&0), Φ(q, d), y(v))) = " +
								"window_field(S, z).mul(window_field(S, z).mul(«inputBlock», " +
								"        module_sum(window_field(S, z).mul, " +
								"            window_field(S, z).one, " +
								"            {j:num | j < conv_output_count(k, s)}, " +
								"            λj:num. «outputEntry»(j, d(j)))), " +
								"    module_sum(window_field(S, z).mul, " +
								"        window_field(S, z).one, " +
								"        {j:num | j < 2 * k * s}, " +
								"        «auxiliaryEntry»))",
						},
						Derive(func(c *Argument) {
							d := c.FixAs[Fun[Nat, Nat]]("d")
							choice := c.Assume()
							c.Do(SplitConj(Case(
								"Expand the weight by its definition",
								Derive(func(d1 *Argument) {
									d1.Do(weights.Rw())
									d1.Do(Basic())
								})), Case(
								"The coefficient factors into the three blocks",
								By(choice, expanded.At(d)))))
						}))
					b.Show(
						"Sum the weighted coefficients over the row",
						By(
							scalarField,
							factors[0],
							factors[1],
							factors[2],
							factors[3],
							factors[4],
							factors[5],
							domain,
							powers,
							factors[6],
							weighted,
							taps,
							At(RowSum, S, z, U, W, k, s, g, L, Δ, Rz, Φ, wz, Yz, originPart, Fa, Fc, e, q, y)))
				}))
			a.Show(
				"At stage zero the stage tensor and the transformed "+
					"tensor agree label by label and coefficient by coefficient",
				By(
					origin,
					stageTensor,
					transformedTensor,
					source[0],
					source[1],
					entries,
					At(InitialEquality, S, z, s, g, A, Lz, Rz, Φ, wz, Xz, Yz, Zz, originPart, Fc, Dg, e)))
		})
	}),
})}
