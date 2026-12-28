package convolution_window

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/characteristic_zero"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/nat_num/binomial"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_div_mod"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/power_query"
	"github.com/euc-ai/xugo/library/registry"
)

// InputFactors — the factors of a row of the restriction before
// any line is processed, and the scalars among them. The tap factor and the
// input factors of the s + 1 lines, read at the column whose active
// coefficient legs are cleared, are scalars; on an active line the stage
// factor is the product of the output powers, the input factor and the
// auxiliary entries of the line, on the guard line it is the input factor;
// the output powers, the auxiliary entries and the output entries at any
// exponent are scalars; clearing the coefficient legs leaves the tap factor
// unchanged, a nonzero tap factor forces the tap letters to be the input,
// and so does a nonzero product of the tap factor with the input factors.
// The column clears only the coefficient legs of the active lines, which
// the input factors read at the zero exponent, so each becomes a product of
// powers of the scaled inputs.
var InputFactors = inputFactorsThm{family.Add(registry.ProofEntry{
	Name: "InputFactors",
	Key:  "prop_d356b308c295196c",
	Build: family.Sections(Statement{
		Binders: "∀S:window_system(D). " +
			"∀z:D. " +
			"∀U W:(num → D → rational_function(complex)). " +
			"∀k s:num. " +
			"∀g:real. " +
			"∀Φ:((num → num) → (num → num) → num → num). " +
			"∀originPart:((num → num) → (num → num) → rational_function(complex)). " +
			"∀Fa Fz Fx:((num → num) → (num → num) → (num → num) → num → rational_function(complex)). " +
			"∀Fc:(num → (num → num) → ((num → real) → num → num) → num → rational_function(complex)). " +
			"∀e q:(num → num). " +
			"∀y:((num → real) → num → num).",
		Hypotheses: []string{
			"field_on(window_field(S, z))",
			"originPart = " +
				"λe q:(num → num). " +
				"    COND((∀i:num. i < 2 * k ⇒ q(num_pair(i, 0)) = e(i)) ∧ " +
				"        (∀i j:num. i < 2 * k ∧ j < s + 1 ⇒ q(num_pair(conv_leg(k, s, i, j), 0)) = e(i)), " +
				"        window_field(S, z).one, " +
				"        window_field(S, z).zero)",
			"Fa = " +
				"λe q p:(num → num). λj:num. " +
				"    module_sum(window_field(S, z).mul, " +
				"        window_field(S, z).one, " +
				"        {i:num | i < 2 * k}, " +
				"        λi:num. " +
				"            power_query_entry(window_field(S, z), " +
				"                U(j, z), " +
				"                S.modulus(z), " +
				"                S.lift(z, e(i)), " +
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
			"q = y(depth_site(&0))",
			"∀j:num. j < s + 1 ⇒ U(j, z) ∈ window_field(S, z).carrier",
			"∀j:num. j < s ⇒ W(j, z) ∈ window_field(S, z).carrier",
			"0 < s",
			"∀j:num. " +
				"    j < s ⇒ " +
				"    window_field(S, z).mul(W(j, z), window_field(S, z).inv(U(j, z))) ∈ window_field(S, z).carrier",
			"∀r:num. S.lift(z, conv_coeff(S.ring(z), k, div(r, s), e)) ∈ window_field(S, z).carrier",
			"S.modulus(z) ∈ window_field(S, z).carrier",
			"∀i:num. i < 2 * k ⇒ S.lift(z, e(i)) ∈ window_field(S, z).carrier",
			"Φ = «column»",
		},
		Conclusion: "originPart(e, q) ∈ window_field(S, z).carrier ∧ " +
			"(∀j:num. " +
			"    j < s + 1 ⇒ Fa(e, Φ(q, λr:num. 0), y(conv_depth(g, j)), j) ∈ window_field(S, z).carrier) ∧ " +
			"(∀j:num. j < conv_output_count(k, s) ⇒ «outputPower»(j) ∈ window_field(S, z).carrier) ∧ " +
			"(∀j:num. j < 2 * k * s ⇒ «auxiliaryEntry»(j) ∈ window_field(S, z).carrier) ∧ " +
			"(∀j:num. " +
			"    j < s ⇒ " +
			"    Fc(0, e, y, j) = " +
			"    window_field(S, z).mul(window_field(S, z).mul(module_sum(window_field(S, z).mul, " +
			"                window_field(S, z).one, " +
			"                {i:num | i < 2 * k - 1}, " +
			"                λi:num. «outputPower»(i * s + j)), " +
			"            Fa(e, Φ(q, λr:num. 0), y(conv_depth(g, j)), j)), " +
			"        module_sum(window_field(S, z).mul, " +
			"            window_field(S, z).one, " +
			"            {i:num | i < 2 * k}, " +
			"            λi:num. «auxiliaryEntry»(i * s + j)))) ∧ " +
			"Fc(0, e, y, s) = Fa(e, Φ(q, λr:num. 0), y(conv_depth(g, s)), s) ∧ " +
			"(∀j t:num. j < conv_output_count(k, s) ⇒ «outputEntry»(j, t) ∈ window_field(S, z).carrier) ∧ " +
			"originPart(e, Φ(q, λr:num. 0)) = originPart(e, q) ∧ " +
			"(originPart(e, q) ≠ window_field(S, z).zero ⇒ ∀i:num. i < 2 * k ⇒ q(num_pair(i, 0)) = e(i)) ∧ " +
			"(«inputBlock» ∈ window_field(S, z).carrier ∧ " +
			"    («inputBlock» ≠ window_field(S, z).zero ⇒ ∀i:num. i < 2 * k ⇒ q(num_pair(i, 0)) = e(i)))",
		Abbrev: Abbrev{
			{Name: "auxiliaryStart", Text: "conv_leg_count(k, s) + 3 * conv_output_count(k, s)"},
			{Name: "attachedLegs", Text: "«auxiliaryStart» + 3 * (2 * k * s)"},
			{Name: "lifted", Text: "λinput:(num → num). λm:num. " +
				"    module_sum(window_field(S, z).add, " +
				"        window_field(S, z).zero, " +
				"        conv_diag(k, m), " +
				"        λw:num. window_field(S, z).mul(S.lift(z, input(w)), S.lift(z, input(k + (m - w)))))"},
			{Name: "outputPower", Text: "λj:num. " +
				"    monoid_pow(window_field(S, z).mul, " +
				"        window_field(S, z).one, " +
				"        window_field(S, z).mul(W(rem(j, s), z), «lifted»(e, div(j, s))), " +
				"        y(conv_depth(g, rem(j, s)), num_pair(conv_leg_count(k, s) + 3 * j + 1, 0)))"},
			{Name: "auxiliaryEntry", Text: "λj:num. " +
				"    power_query_entry(window_field(S, z), " +
				"        window_field(S, z).mul(W(rem(j, s), z), window_field(S, z).inv(U(rem(j, s), z))), " +
				"        S.modulus(z), " +
				"        window_field(S, z).zero, " +
				"        y(conv_depth(g, rem(j, s)), num_pair(«auxiliaryStart» + 3 * j + 1, 0)), " +
				"        q(num_pair(conv_leg(k, s, div(j, s), rem(j, s)) + 2, 0)))"},
			{Name: "outputEntry", Text: "λj t:num. " +
				"    power_query_entry(window_field(S, z), " +
				"        W(rem(j, s), z), " +
				"        S.modulus(z), " +
				"        S.lift(z, conv_coeff(S.ring(z), k, div(j, s), e)), " +
				"        y(conv_depth(g, rem(j, s)), num_pair(conv_leg_count(k, s) + 3 * j + 1, 0)), " +
				"        t)"},
			{Name: "inputBlock", Text: "window_field(S, z).mul(originPart(e, q), " +
				"    module_sum(window_field(S, z).mul, " +
				"        window_field(S, z).one, " +
				"        {j:num | j < s + 1}, " +
				"        λj:num. Fa(e, Φ(q, λr:num. 0), y(conv_depth(g, j)), j)))"},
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
		sameTap := ctx.Lemma(Statement{
			Binders: "∀S:window_system(D). " +
				"∀z:D. " +
				"∀k s:num. " +
				"∀Φ:((num → num) → (num → num) → num → num). " +
				"∀originPart:((num → num) → (num → num) → rational_function(complex)). " +
				"∀e q:(num → num).",
			Hypotheses: []string{
				"originPart = " +
					"λe q:(num → num). " +
					"    COND((∀i:num. i < 2 * k ⇒ q(num_pair(i, 0)) = e(i)) ∧ " +
					"        (∀i j:num. i < 2 * k ∧ j < s + 1 ⇒ q(num_pair(conv_leg(k, s, i, j), 0)) = e(i)), " +
					"        window_field(S, z).one, " +
					"        window_field(S, z).zero)",
				"∀i:num. i < 2 * k ⇒ Φ(q, λr:num. 0)(num_pair(i, 0)) = q(num_pair(i, 0))",
				"∀i j:num. " +
					"    i < 2 * k ∧ j < s + 1 ⇒ " +
					"    Φ(q, λr:num. 0)(num_pair(conv_leg(k, s, i, j), 0)) = q(num_pair(conv_leg(k, s, i, j), 0)) ∧ " +
					"    Φ(q, λr:num. 0)(num_pair(conv_leg(k, s, i, j) + 2, 0)) = " +
					"    COND(j < s, 0, q(num_pair(conv_leg(k, s, i, j) + 2, 0)))",
			},
			Conclusion: "originPart(e, Φ(q, λr:num. 0)) = originPart(e, q) ∧ " +
				"(originPart(e, q) ≠ window_field(S, z).zero ⇒ ∀i:num. i < 2 * k ⇒ q(num_pair(i, 0)) = e(i))",
		}, func(a *Argument, S, z, k, s, Φ, originPart, e, q *TermWrapper, tap, taps, queries Fact) {
			a.Do(tap.Rw())
			same := a.Have(
				"The tap test of the source column is the tap test of the cleared column",
				"((∀i:num. i < 2 * k ⇒ q(num_pair(i, 0)) = e(i)) ∧ "+
					"    (∀i j:num. i < 2 * k ∧ j < s + 1 ⇒ q(num_pair(conv_leg(k, s, i, j), 0)) = e(i))) ⇔ "+
					"((∀i:num. i < 2 * k ⇒ Φ(q, λr:num. 0)(num_pair(i, 0)) = e(i)) ∧ "+
					"    (∀i j:num. "+
					"        i < 2 * k ∧ j < s + 1 ⇒ Φ(q, λr:num. 0)(num_pair(conv_leg(k, s, i, j), 0)) = e(i)))",
				Derive(func(a *Argument) {
					a.Iff()
					a.Forward(
						"The cleared column keeps the tap letters",
						func(a *Argument, selected Fact) {
							chosen := a.Conjuncts(
								selected,
								"The taps of the inputs agree",
								"The taps of the input queries agree")
							a.Do(SplitConj(Case(
								"Read the taps of the inputs",
								Derive(func(a *Argument) {
									a.Fix()
									position := a.Assume()
									a.Do(By(Normalized, position, At(chosen[0], a.Term("i")), At(taps, a.Term("i"))))
								})), Case(
								"Read the taps of the input queries",
								Derive(func(a *Argument) {
									a.Fix()
									a.Fix()
									index := a.Assume()
									a.Do(By(index, At(chosen[1], a.Term("i"), a.Term("j")), At(queries, a.Term("i"), a.Term("j"))))
								}))))
						})
					a.Backward(
						"The source column keeps the tap letters",
						func(a *Argument, originalLetters Fact) {
							source := a.Conjuncts(
								originalLetters,
								"The taps of the inputs agree",
								"The taps of the input queries agree")
							a.Do(SplitConj(Case(
								"Recover the taps of the inputs",
								Derive(func(a *Argument) {
									a.Fix()
									slot := a.Assume()
									a.Do(By(Normalized, slot, At(source[0], a.Term("i")), At(taps, a.Term("i"))))
								})), Case(
								"Recover the taps of the input queries",
								Derive(func(a *Argument) {
									a.Fix()
									a.Fix()
									coordinate := a.Assume()
									a.Do(By(coordinate, At(source[1], a.Term("i"), a.Term("j")), At(queries, a.Term("i"), a.Term("j"))))
								}))))
						})
				}))
			a.Do(By(same))
		})
		inputFactors := ctx.Lemma(Statement{
			Binders: "∀S:window_system(D). " +
				"∀z:D. " +
				"∀U:(num → D → rational_function(complex)). " +
				"∀k s:num. " +
				"∀g:real. " +
				"∀Φ:((num → num) → (num → num) → num → num). " +
				"∀Fa:((num → num) → (num → num) → (num → num) → num → rational_function(complex)). " +
				"∀e q:(num → num). " +
				"∀y:((num → real) → num → num).",
			Hypotheses: []string{
				"field_on(window_field(S, z))",
				"∀j:num. j < s + 1 ⇒ U(j, z) ∈ window_field(S, z).carrier",
				"∀i:num. i < 2 * k ⇒ S.lift(z, e(i)) ∈ window_field(S, z).carrier",
				"S.modulus(z) ∈ window_field(S, z).carrier",
				"Fa = " +
					"λe q p:(num → num). λj:num. " +
					"    module_sum(window_field(S, z).mul, " +
					"        window_field(S, z).one, " +
					"        {i:num | i < 2 * k}, " +
					"        λi:num. " +
					"            power_query_entry(window_field(S, z), " +
					"                U(j, z), " +
					"                S.modulus(z), " +
					"                S.lift(z, e(i)), " +
					"                p(num_pair(conv_leg(k, s, i, j) + 1, 0)), " +
					"                q(num_pair(conv_leg(k, s, i, j) + 2, 0))))",
			},
			Conclusion: "∀j:num. " +
				"    j < s + 1 ⇒ Fa(e, Φ(q, λr:num. 0), y(conv_depth(g, j)), j) ∈ window_field(S, z).carrier",
		}, func(
			a *Argument,
			S, z, U, k, s, g, Φ, Fa, e, q, y *TermWrapper,
			fieldOn, multipliers, letters, modulus, factors Fact,
		) {
			a.Fix()
			line := a.Assume()
			entries := a.Have(
				"Each entry of the input factor is a scalar",
				Statement{
					Binders:    "∀i:num.",
					Hypotheses: []string{"i ∈ {i:num | i < 2 * k}"},
					Conclusion: "power_query_entry(window_field(S, z), " +
						"    U(j, z), " +
						"    S.modulus(z), " +
						"    S.lift(z, e(i)), " +
						"    y(conv_depth(g, j), num_pair(conv_leg(k, s, i, j) + 1, 0)), " +
						"    Φ(q, λr:num. 0)(num_pair(conv_leg(k, s, i, j) + 2, 0))) ∈ " +
						"window_field(S, z).carrier",
				},
				Derive(func(a *Argument) {
					a.Fix()
					selected := a.Assume()
					bound := a.Have(
						"The index is an input",
						"i < 2 * k",
						ByArith(selected))
					a.Do(By(
						At(
							EntryField,
							a.Term("window_field(S, z)"),
							a.Term("U(j, z)"),
							a.Term("S.modulus(z)"),
							a.Term("S.lift(z, e(i))"),
							a.Term("y(conv_depth(g, j), num_pair(conv_leg(k, s, i, j) + 1, 0))"),
							a.Term("Φ(q, λr:num. 0)(num_pair(conv_leg(k, s, i, j) + 2, 0))")),
						bound,
						modulus,
						fieldOn,
						At(letters, a.Term("i")),
						At(multipliers, a.Term("j")),
						line))
				}))
			a.Do(factors.Rw())
			a.Do(By(
				entries,
				At(num_segment.FiniteBelowStrict, a.Term("2 * k")),
				At(
					finite_sum.ModuleSumIn.Read(comm_ring.MulMonoidOn.Read(field.RingOn.Read(fieldOn))),
					a.Term("{i:num | i < 2 * k}"),
					a.Term(
						"λi:num. "+
							"    power_query_entry(window_field(S, z), "+
							"        U(j, z), "+
							"        S.modulus(z), "+
							"        S.lift(z, e(i)), "+
							"        y(conv_depth(g, j), num_pair(conv_leg(k, s, i, j) + 1, 0)), "+
							"        Φ(q, λr:num. 0)(num_pair(conv_leg(k, s, i, j) + 2, 0)))"))))
		})
		zeroError := ctx.Lemma(Statement{
			Binders:    "∀K:field_ops(rational_function(complex)). ∀u η c:rational_function(complex). ∀p:num.",
			Hypotheses: []string{"field_on(K)", "u ∈ K.carrier", "η ∈ K.carrier", "c ∈ K.carrier"},
			Conclusion: "power_query_entry(K, u, η, c, p, 0) = monoid_pow(K.mul, K.one, K.mul(u, c), p)",
		}, func(a *Argument, K, u, η, c, p *TermWrapper, fieldOn, multiplier, modulus, letter Fact) {
			a.Do(Simp(
				Fwd(power_query.PowerQueryEntryDef),
				Fwd(binomial.Clauses),
				Fwd(comm_monoid.MonoidPowDef)))
			unit := a.Have(
				"The image of one is the unit of the field",
				"integer_map(field_ring(K), int_of_num(1)) = K.one",
				By(characteristic_zero.IntegerMapHom.Read(field.RingOn.Read(fieldOn))))
			scalar := a.Have(
				"The power of the multiplier is a scalar",
				"monoid_pow(K.mul, K.one, u, p) ∈ K.carrier",
				By(
					multiplier,
					At(comm_monoid.PowIn.Read(comm_ring.MulMonoidOn.Read(field.RingOn.Read(fieldOn))), u, p)))
			lift := a.Have(
				"The power of the letter is a scalar",
				"monoid_pow(K.mul, K.one, c, p) ∈ K.carrier",
				By(
					letter,
					At(comm_monoid.PowIn.Read(comm_ring.MulMonoidOn.Read(field.RingOn.Read(fieldOn))), c, p)))
			factor := a.Have(
				"The power of the product is the product of the powers",
				"monoid_pow(K.mul, K.one, K.mul(u, c), p) = "+
					"K.mul(monoid_pow(K.mul, K.one, u, p), monoid_pow(K.mul, K.one, c, p))",
				By(
					multiplier,
					letter,
					At(comm_monoid.MulPowOn.Read(comm_ring.MulMonoidOn.Read(field.RingOn.Read(fieldOn))), u, c, p)))
			simplify := a.Have(
				"The two unit factors drop out",
				"K.mul(K.mul(K.mul(K.one, monoid_pow(K.mul, K.one, u, p)), monoid_pow(K.mul, K.one, c, p)), "+
					"    K.one) = "+
					"K.mul(monoid_pow(K.mul, K.one, u, p), monoid_pow(K.mul, K.one, c, p))",
				ByArith(fieldOn, lift, scalar))
			degree := a.Have(
				"Subtracting the zero exponent leaves the degree unchanged",
				"0 ≤ p ∧ p - 0 = p",
				ByArith())
			a.Do(By(unit, simplify, factor, lift, scalar, degree))
		})
		initialFactors := ctx.Lemma(Statement{
			Binders: "∀S:window_system(D). " +
				"∀z:D. " +
				"∀U:(num → D → rational_function(complex)). " +
				"∀k s:num. " +
				"∀g:real. " +
				"∀Φ:((num → num) → (num → num) → num → num). " +
				"∀Fa:((num → num) → (num → num) → (num → num) → num → rational_function(complex)). " +
				"∀e q:(num → num). " +
				"∀y:((num → real) → num → num).",
			Hypotheses: []string{
				"field_on(window_field(S, z))",
				"∀j:num. j < s + 1 ⇒ U(j, z) ∈ window_field(S, z).carrier",
				"∀i:num. i < 2 * k ⇒ S.lift(z, e(i)) ∈ window_field(S, z).carrier",
				"S.modulus(z) ∈ window_field(S, z).carrier",
				"Fa = " +
					"λe q p:(num → num). λj:num. " +
					"    module_sum(window_field(S, z).mul, " +
					"        window_field(S, z).one, " +
					"        {i:num | i < 2 * k}, " +
					"        λi:num. " +
					"            power_query_entry(window_field(S, z), " +
					"                U(j, z), " +
					"                S.modulus(z), " +
					"                S.lift(z, e(i)), " +
					"                p(num_pair(conv_leg(k, s, i, j) + 1, 0)), " +
					"                q(num_pair(conv_leg(k, s, i, j) + 2, 0))))",
				"∀i j:num. " +
					"    i < 2 * k ∧ j < s + 1 ⇒ " +
					"    Φ(q, λr:num. 0)(num_pair(conv_leg(k, s, i, j), 0)) = q(num_pair(conv_leg(k, s, i, j), 0)) ∧ " +
					"    Φ(q, λr:num. 0)(num_pair(conv_leg(k, s, i, j) + 2, 0)) = " +
					"    COND(j < s, 0, q(num_pair(conv_leg(k, s, i, j) + 2, 0)))",
			},
			Conclusion: "(∀j:num. " +
				"    j < s ⇒ " +
				"    Fa(e, Φ(q, λr:num. 0), y(conv_depth(g, j)), j) = " +
				"    module_sum(window_field(S, z).mul, " +
				"        window_field(S, z).one, " +
				"        {i:num | i < 2 * k}, " +
				"        λi:num. " +
				"            monoid_pow(window_field(S, z).mul, " +
				"                window_field(S, z).one, " +
				"                window_field(S, z).mul(U(j, z), S.lift(z, e(i))), " +
				"                y(conv_depth(g, j), num_pair(conv_leg(k, s, i, j) + 1, 0))))) ∧ " +
				"Fa(e, Φ(q, λr:num. 0), y(conv_depth(g, s)), s) = Fa(e, q, y(conv_depth(g, s)), s)",
		}, func(
			a *Argument,
			S, z, U, k, s, g, Φ, Fa, e, q, y *TermWrapper,
			fieldOn, multipliers, letters, modulus, factors, queries Fact,
		) {
			a.Do(SplitConj(Case(
				"On an active line the cleared exponent leaves a power of the scaled input",
				Derive(func(a *Argument) {
					a.Fix()
					line := a.Assume()
					entries := a.Have(
						"Evaluate each entry at the zero exponent",
						Statement{
							Binders:    "∀i:num.",
							Hypotheses: []string{"i ∈ {i:num | i < 2 * k}"},
							Conclusion: "power_query_entry(window_field(S, z), " +
								"    U(j, z), " +
								"    S.modulus(z), " +
								"    S.lift(z, e(i)), " +
								"    y(conv_depth(g, j), num_pair(conv_leg(k, s, i, j) + 1, 0)), " +
								"    Φ(q, λr:num. 0)(num_pair(conv_leg(k, s, i, j) + 2, 0))) = " +
								"monoid_pow(window_field(S, z).mul, " +
								"    window_field(S, z).one, " +
								"    window_field(S, z).mul(U(j, z), S.lift(z, e(i))), " +
								"    y(conv_depth(g, j), num_pair(conv_leg(k, s, i, j) + 1, 0)))",
						},
						Derive(func(a *Argument) {
							a.Fix()
							selected := a.Assume()
							positions := a.Have(
								"The input and the line are in range",
								"i < 2 * k ∧ j < s + 1",
								ByArith(selected, line))
							zero := a.Have(
								"The cleared column has the zero exponent on this coefficient leg",
								"Φ(q, λr:num. 0)(num_pair(conv_leg(k, s, i, j) + 2, 0)) = 0",
								By(positions, line, At(queries, a.Term("i"), a.Term("j"))))
							a.Do(By(
								At(
									zeroError,
									a.Term("window_field(S, z)"),
									a.Term("U(j, z)"),
									a.Term("S.modulus(z)"),
									a.Term("S.lift(z, e(i))"),
									a.Term("y(conv_depth(g, j), num_pair(conv_leg(k, s, i, j) + 1, 0))")),
								zero,
								positions,
								modulus,
								fieldOn,
								At(letters, a.Term("i")),
								At(multipliers, a.Term("j"))))
						}))
					a.Do(factors.Rw())
					a.Do(By(
						entries,
						At(
							finite_sum.ModuleSumCongruence,
							a.Term("window_field(S, z).mul"),
							a.Term("window_field(S, z).one"),
							a.Term("{i:num | i < 2 * k}"),
							a.Term(
								"λi:num. "+
									"    power_query_entry(window_field(S, z), "+
									"        U(j, z), "+
									"        S.modulus(z), "+
									"        S.lift(z, e(i)), "+
									"        y(conv_depth(g, j), num_pair(conv_leg(k, s, i, j) + 1, 0)), "+
									"        Φ(q, λr:num. 0)(num_pair(conv_leg(k, s, i, j) + 2, 0)))"),
							a.Term(
								"λi:num. "+
									"    monoid_pow(window_field(S, z).mul, "+
									"        window_field(S, z).one, "+
									"        window_field(S, z).mul(U(j, z), S.lift(z, e(i))), "+
									"        y(conv_depth(g, j), num_pair(conv_leg(k, s, i, j) + 1, 0)))"))))
				})), Case(
				"On the guard line the column keeps its exponents",
				Derive(func(a *Argument) {
					guard := a.Have(
						"Evaluate the entries on the guard line",
						Statement{
							Binders:    "∀i:num.",
							Hypotheses: []string{"i ∈ {i:num | i < 2 * k}"},
							Conclusion: "power_query_entry(window_field(S, z), " +
								"    U(s, z), " +
								"    S.modulus(z), " +
								"    S.lift(z, e(i)), " +
								"    y(conv_depth(g, s), num_pair(conv_leg(k, s, i, s) + 1, 0)), " +
								"    Φ(q, λr:num. 0)(num_pair(conv_leg(k, s, i, s) + 2, 0))) = " +
								"power_query_entry(window_field(S, z), " +
								"    U(s, z), " +
								"    S.modulus(z), " +
								"    S.lift(z, e(i)), " +
								"    y(conv_depth(g, s), num_pair(conv_leg(k, s, i, s) + 1, 0)), " +
								"    q(num_pair(conv_leg(k, s, i, s) + 2, 0)))",
						},
						Derive(func(a *Argument) {
							a.Fix()
							position := a.Assume()
							endpoint := a.Have(
								"The guard is the last input line",
								"i < 2 * k ∧ s < s + 1 ∧ ¬(s < s)",
								ByArith(position))
							unchanged := a.Have(
								"The cleared column keeps the exponent on the guard line",
								"Φ(q, λr:num. 0)(num_pair(conv_leg(k, s, i, s) + 2, 0)) = q(num_pair(conv_leg(k, s, i, s) + 2, 0))",
								By(endpoint, At(queries, a.Term("i"), s)))
							a.Do(By(unchanged))
						}))
					a.Do(factors.Rw())
					a.Do(By(
						guard,
						At(
							finite_sum.ModuleSumCongruence,
							a.Term("window_field(S, z).mul"),
							a.Term("window_field(S, z).one"),
							a.Term("{i:num | i < 2 * k}"),
							a.Term(
								"λi:num. "+
									"    power_query_entry(window_field(S, z), "+
									"        U(s, z), "+
									"        S.modulus(z), "+
									"        S.lift(z, e(i)), "+
									"        y(conv_depth(g, s), num_pair(conv_leg(k, s, i, s) + 1, 0)), "+
									"        Φ(q, λr:num. 0)(num_pair(conv_leg(k, s, i, s) + 2, 0)))"),
							a.Term(
								"λi:num. "+
									"    power_query_entry(window_field(S, z), "+
									"        U(s, z), "+
									"        S.modulus(z), "+
									"        S.lift(z, e(i)), "+
									"        y(conv_depth(g, s), num_pair(conv_leg(k, s, i, s) + 1, 0)), "+
									"        q(num_pair(conv_leg(k, s, i, s) + 2, 0)))"))))
				}))))
		})
		convolutionIndex := ctx.Lemma(Statement{
			Binders: "∀S:window_system(D). " +
				"∀z:D. " +
				"∀W:(num → D → rational_function(complex)). " +
				"∀k s:num. " +
				"∀g:real. " +
				"∀e:(num → num). " +
				"∀y:((num → real) → num → num). " +
				"∀j:num.",
			Hypotheses: []string{"j < s"},
			Conclusion: "module_sum(window_field(S, z).mul, " +
				"    window_field(S, z).one, " +
				"    {i:num | i < 2 * k - 1}, " +
				"    λi:num. «outputPower»(i * s + j)) = " +
				"module_sum(window_field(S, z).mul, " +
				"    window_field(S, z).one, " +
				"    {i:num | i < 2 * k - 1}, " +
				"    λi:num. " +
				"        monoid_pow(window_field(S, z).mul, " +
				"            window_field(S, z).one, " +
				"            window_field(S, z).mul(W(j, z), «lifted»(e, i)), " +
				"            y(conv_depth(g, j), num_pair(conv_leg_count(k, s) + 3 * (i * s + j) + 1, 0))))",
		}, func(a *Argument, S, z, W, k, s, g, e, y, j *TermWrapper, active Fact) {
			terms := a.Have(
				"The output power of the query of a coefficient on this line reads the line",
				Statement{
					Binders:    "∀i:num.",
					Hypotheses: []string{"i ∈ {i:num | i < 2 * k - 1}"},
					Conclusion: "«outputPower»(i * s + j) = " +
						"monoid_pow(window_field(S, z).mul, " +
						"    window_field(S, z).one, " +
						"    window_field(S, z).mul(W(j, z), «lifted»(e, i)), " +
						"    y(conv_depth(g, j), num_pair(conv_leg_count(k, s) + 3 * (i * s + j) + 1, 0)))",
				},
				Derive(func(a *Argument) {
					a.Fix()
					a.Assume()
					indices := a.Have(
						"Decode the query index into its coefficient and its line",
						"rem(i * s + j, s) = j ∧ div(i * s + j, s) = i",
						By(active, At(nat_div_mod.DivModMultAdd, s, j, a.Term("i"))))
					a.Do(By(indices))
				}))
			a.Do(By(
				terms,
				At(
					finite_sum.ModuleSumCongruence,
					a.Term("window_field(S, z).mul"),
					a.Term("window_field(S, z).one"),
					a.Term("{i:num | i < 2 * k - 1}"),
					a.Term("λi:num. «outputPower»(i * s + j)"),
					a.Term(
						"λi:num. "+
							"    monoid_pow(window_field(S, z).mul, "+
							"        window_field(S, z).one, "+
							"        window_field(S, z).mul(W(j, z), «lifted»(e, i)), "+
							"        y(conv_depth(g, j), num_pair(conv_leg_count(k, s) + 3 * (i * s + j) + 1, 0)))"))))
		})
		auxiliaryIndex := ctx.Lemma(Statement{
			Binders: "∀S:window_system(D). " +
				"∀z:D. " +
				"∀U W:(num → D → rational_function(complex)). " +
				"∀k s:num. " +
				"∀g:real. " +
				"∀q:(num → num). " +
				"∀y:((num → real) → num → num). " +
				"∀j:num.",
			Hypotheses: []string{"j < s"},
			Conclusion: "module_sum(window_field(S, z).mul, " +
				"    window_field(S, z).one, " +
				"    {i:num | i < 2 * k}, " +
				"    λi:num. «auxiliaryEntry»(i * s + j)) = " +
				"module_sum(window_field(S, z).mul, " +
				"    window_field(S, z).one, " +
				"    {i:num | i < 2 * k}, " +
				"    λi:num. " +
				"        power_query_entry(window_field(S, z), " +
				"            window_field(S, z).mul(W(j, z), window_field(S, z).inv(U(j, z))), " +
				"            S.modulus(z), " +
				"            window_field(S, z).zero, " +
				"            y(conv_depth(g, j), num_pair(«auxiliaryStart» + 3 * (i * s + j) + 1, 0)), " +
				"            q(num_pair(conv_leg(k, s, i, j) + 2, 0))))",
		}, func(a *Argument, S, z, U, W, k, s, g, q, y, j *TermWrapper, active Fact) {
			terms := a.Have(
				"The auxiliary entry of the query of an input on this line reads the line",
				Statement{
					Binders:    "∀i:num.",
					Hypotheses: []string{"i ∈ {i:num | i < 2 * k}"},
					Conclusion: "«auxiliaryEntry»(i * s + j) = " +
						"power_query_entry(window_field(S, z), " +
						"    window_field(S, z).mul(W(j, z), window_field(S, z).inv(U(j, z))), " +
						"    S.modulus(z), " +
						"    window_field(S, z).zero, " +
						"    y(conv_depth(g, j), num_pair(«auxiliaryStart» + 3 * (i * s + j) + 1, 0)), " +
						"    q(num_pair(conv_leg(k, s, i, j) + 2, 0)))",
				},
				Derive(func(a *Argument) {
					a.Fix()
					a.Assume()
					indices := a.Have(
						"Decode the query index into its input and its line",
						"rem(i * s + j, s) = j ∧ div(i * s + j, s) = i",
						By(active, At(nat_div_mod.DivModMultAdd, s, j, a.Term("i"))))
					a.Do(By(indices))
				}))
			a.Do(By(
				terms,
				At(
					finite_sum.ModuleSumCongruence,
					a.Term("window_field(S, z).mul"),
					a.Term("window_field(S, z).one"),
					a.Term("{i:num | i < 2 * k}"),
					a.Term("λi:num. «auxiliaryEntry»(i * s + j)"),
					a.Term(
						"λi:num. "+
							"    power_query_entry(window_field(S, z), "+
							"        window_field(S, z).mul(W(j, z), window_field(S, z).inv(U(j, z))), "+
							"        S.modulus(z), "+
							"        window_field(S, z).zero, "+
							"        y(conv_depth(g, j), num_pair(«auxiliaryStart» + 3 * (i * s + j) + 1, 0)), "+
							"        q(num_pair(conv_leg(k, s, i, j) + 2, 0)))"))))
		})
		stageFactors := ctx.Lemma(Statement{
			Binders: "∀S:window_system(D). " +
				"∀z:D. " +
				"∀U W:(num → D → rational_function(complex)). " +
				"∀k s:num. " +
				"∀g:real. " +
				"∀Fa Fz Fx:((num → num) → (num → num) → (num → num) → num → rational_function(complex)). " +
				"∀Fc:(num → (num → num) → ((num → real) → num → num) → num → rational_function(complex)). " +
				"∀Φ:((num → num) → (num → num) → num → num). " +
				"∀e q:(num → num). " +
				"∀y:((num → real) → num → num).",
			Hypotheses: []string{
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
				"∀j:num. " +
					"    j < s ⇒ " +
					"    Fa(e, Φ(q, λr:num. 0), y(conv_depth(g, j)), j) = " +
					"    module_sum(window_field(S, z).mul, " +
					"        window_field(S, z).one, " +
					"        {i:num | i < 2 * k}, " +
					"        λi:num. " +
					"            monoid_pow(window_field(S, z).mul, " +
					"                window_field(S, z).one, " +
					"                window_field(S, z).mul(U(j, z), S.lift(z, e(i))), " +
					"                y(conv_depth(g, j), num_pair(conv_leg(k, s, i, j) + 1, 0))))",
				"Fa(e, Φ(q, λr:num. 0), y(conv_depth(g, s)), s) = Fa(e, q, y(conv_depth(g, s)), s)",
				"q = y(depth_site(&0))",
			},
			Conclusion: "(∀j:num. " +
				"    j < s ⇒ " +
				"    Fc(0, e, y, j) = " +
				"    window_field(S, z).mul(window_field(S, z).mul(module_sum(window_field(S, z).mul, " +
				"                window_field(S, z).one, " +
				"                {i:num | i < 2 * k - 1}, " +
				"                λi:num. «outputPower»(i * s + j)), " +
				"            Fa(e, Φ(q, λr:num. 0), y(conv_depth(g, j)), j)), " +
				"        module_sum(window_field(S, z).mul, " +
				"            window_field(S, z).one, " +
				"            {i:num | i < 2 * k}, " +
				"            λi:num. «auxiliaryEntry»(i * s + j)))) ∧ " +
				"Fc(0, e, y, s) = Fa(e, Φ(q, λr:num. 0), y(conv_depth(g, s)), s)",
		}, func(
			a *Argument,
			S, z, U, W, k, s, g, Fa, Fz, Fx, Fc, Φ, e, q, y *TermWrapper,
			sourceFactors, stages, activeInput, guardInput, originLabel Fact,
		) {
			a.Do(SplitConj(Case(
				"On an active line the stage factor is the source factor",
				Derive(func(a *Argument) {
					a.Fix()
					active := a.Assume()
					initial := a.Have(
						"Before any line is processed the stage factor is the source factor",
						"Fc(0, e, y, j) = Fz(e, q, y(conv_depth(g, j)), j)",
						Derive(func(a *Argument) {
							a.Do(stages.Rw())
							a.Do(originLabel.Rw())
							a.Do(ByArith(active))
						}))
					outputs := a.Have(
						"Group the output powers of this line",
						"module_sum(window_field(S, z).mul, "+
							"    window_field(S, z).one, "+
							"    {i:num | i < 2 * k - 1}, "+
							"    λi:num. «outputPower»(i * s + j)) = "+
							"module_sum(window_field(S, z).mul, "+
							"    window_field(S, z).one, "+
							"    {i:num | i < 2 * k - 1}, "+
							"    λi:num. "+
							"        monoid_pow(window_field(S, z).mul, "+
							"            window_field(S, z).one, "+
							"            window_field(S, z).mul(W(j, z), «lifted»(e, i)), "+
							"            y(conv_depth(g, j), num_pair(conv_leg_count(k, s) + 3 * (i * s + j) + 1, 0))))",
						By(At(convolutionIndex, S, z, W, k, s, g, e, y, a.Term("j")), active))
					auxiliary := a.Have(
						"Group the auxiliary entries of this line",
						"module_sum(window_field(S, z).mul, "+
							"    window_field(S, z).one, "+
							"    {i:num | i < 2 * k}, "+
							"    λi:num. «auxiliaryEntry»(i * s + j)) = "+
							"module_sum(window_field(S, z).mul, "+
							"    window_field(S, z).one, "+
							"    {i:num | i < 2 * k}, "+
							"    λi:num. "+
							"        power_query_entry(window_field(S, z), "+
							"            window_field(S, z).mul(W(j, z), window_field(S, z).inv(U(j, z))), "+
							"            S.modulus(z), "+
							"            window_field(S, z).zero, "+
							"            y(conv_depth(g, j), num_pair(«auxiliaryStart» + 3 * (i * s + j) + 1, 0)), "+
							"            q(num_pair(conv_leg(k, s, i, j) + 2, 0))))",
						By(At(auxiliaryIndex, S, z, U, W, k, s, g, q, y, a.Term("j")), active))
					a.Do(initial.Rw())
					a.Do(sourceFactors.Rw())
					a.Do(auxiliary.Rw())
					a.Do(outputs.Rw())
					a.Do(By(active, At(activeInput, a.Term("j"))))
				})), Case(
				"On the guard line the stage factor is the input factor",
				Derive(func(a *Argument) {
					a.Do(stages.Rw())
					a.Do(guardInput.Rw())
					a.Do(originLabel.Rw())
					a.Do(ByArith())
				}))))
		})
		diagonalEntries := ctx.Lemma(Statement{
			Binders: "∀S:window_system(D). " +
				"∀z:D. " +
				"∀W:(num → D → rational_function(complex)). " +
				"∀k s:num. " +
				"∀g:real. " +
				"∀e:(num → num). " +
				"∀y:((num → real) → num → num).",
			Hypotheses: []string{
				"field_on(window_field(S, z))",
				"∀j:num. j < s ⇒ W(j, z) ∈ window_field(S, z).carrier",
				"∀j:num. rem(j, s) < s",
				"∀i:num. i < 2 * k ⇒ S.lift(z, e(i)) ∈ window_field(S, z).carrier",
			},
			Conclusion: "∀j:num. j < conv_output_count(k, s) ⇒ «outputPower»(j) ∈ window_field(S, z).carrier",
		}, func(
			a *Argument,
			S, z, W, k, s, g, e, y *TermWrapper,
			fieldOn, multipliers, remainders, letters Fact,
		) {
			a.Fix()
			a.Assume()
			finiteSet := a.Have(
				"The diagonal of a coefficient is finite",
				"finite(conv_diag(k, div(j, s)))",
				Derive(func(a *Argument) {
					a.Do(Simp(Fwd(ConvDiagDef)))
					a.Do(BySets(
						At(num_segment.FiniteBelowStrict, k),
						At(
							finite_set.FiniteSubset,
							a.Term("{i:num | i < k ∧ i ≤ div(j, s) ∧ div(j, s) - i < k}"),
							a.Term("{i:num | i < k}"))))
				}))
			products := a.Have(
				"Each product of two lifted letters on the diagonal is a scalar",
				Statement{
					Binders:    "∀i:num.",
					Hypotheses: []string{"i ∈ conv_diag(k, div(j, s))"},
					Conclusion: "window_field(S, z).mul(S.lift(z, e(i)), S.lift(z, e(k + (div(j, s) - i)))) ∈ " +
						"window_field(S, z).carrier",
				},
				Derive(func(a *Argument) {
					a.Fix()
					position := a.Assume()
					bounds := a.Have(
						"Both factors are read at inputs",
						"i < 2 * k ∧ k + (div(j, s) - i) < 2 * k",
						ByArith(a.Unfolded(position, ConvDiagDef)))
					a.Do(By(
						bounds,
						At(letters, a.Term("i")),
						At(letters, a.Term("k + (div(j, s) - i)")),
						At(
							comm_ring.MulIn.Read(field.RingOn.Read(fieldOn)),
							a.Term("S.lift(z, e(i))"),
							a.Term("S.lift(z, e(k + (div(j, s) - i)))"))))
				}))
			sum := a.Have(
				"The lifted coefficient is a scalar",
				"«lifted»(e, div(j, s)) ∈ window_field(S, z).carrier",
				By(
					finiteSet,
					products,
					At(
						finite_sum.ModuleSumIn.Read(comm_ring.AddMonoidOn.Read(field.RingOn.Read(fieldOn))),
						a.Term("conv_diag(k, div(j, s))"),
						a.Term("λi:num. window_field(S, z).mul(S.lift(z, e(i)), S.lift(z, e(k + (div(j, s) - i))))"))))
			scaled := a.Have(
				"The lifted coefficient times the multiplier of its line is a scalar",
				"window_field(S, z).mul(W(rem(j, s), z), «lifted»(e, div(j, s))) ∈ window_field(S, z).carrier",
				By(
					sum,
					At(multipliers, a.Term("rem(j, s)")),
					At(remainders, a.Term("j")),
					At(
						comm_ring.MulIn.Read(field.RingOn.Read(fieldOn)),
						a.Term("W(rem(j, s), z)"),
						a.Term("«lifted»(e, div(j, s))"))))
			a.Do(By(
				scaled,
				At(
					comm_monoid.PowIn.Read(comm_ring.MulMonoidOn.Read(field.RingOn.Read(fieldOn))),
					a.Term("window_field(S, z).mul(W(rem(j, s), z), «lifted»(e, div(j, s)))"),
					a.Term("y(conv_depth(g, rem(j, s)), num_pair(conv_leg_count(k, s) + 3 * j + 1, 0))"))))
		})
		remainingFactors := ctx.Lemma(Statement{
			Binders: "∀S:window_system(D). " +
				"∀z:D. " +
				"∀U W:(num → D → rational_function(complex)). " +
				"∀k s:num. " +
				"∀g:real. " +
				"∀e q:(num → num). " +
				"∀y:((num → real) → num → num).",
			Hypotheses: []string{
				"field_on(window_field(S, z))",
				"∀j:num. j < s ⇒ W(j, z) ∈ window_field(S, z).carrier",
				"∀j:num. " +
					"    j < s ⇒ " +
					"    window_field(S, z).mul(W(j, z), window_field(S, z).inv(U(j, z))) ∈ window_field(S, z).carrier",
				"∀j:num. rem(j, s) < s",
				"S.modulus(z) ∈ window_field(S, z).carrier",
				"∀r:num. S.lift(z, conv_coeff(S.ring(z), k, div(r, s), e)) ∈ window_field(S, z).carrier",
			},
			Conclusion: "(∀j:num. j < 2 * k * s ⇒ «auxiliaryEntry»(j) ∈ window_field(S, z).carrier) ∧ " +
				"(∀j t:num. j < conv_output_count(k, s) ⇒ «outputEntry»(j, t) ∈ window_field(S, z).carrier)",
		}, func(
			a *Argument,
			S, z, U, W, k, s, g, e, q, y *TermWrapper,
			fieldOn, multipliers, ratios, remainders, modulus, coefficients Fact,
		) {
			zero := a.Have(
				"Zero is a scalar",
				"window_field(S, z).zero ∈ window_field(S, z).carrier",
				By(comm_ring.ZeroIn.Read(field.RingOn.Read(fieldOn))))
			a.Do(SplitConj(Case(
				"The entries of the auxiliary queries are scalars",
				Derive(func(a *Argument) {
					a.Fix()
					a.Assume()
					a.Do(By(
						At(
							EntryField,
							a.Term("window_field(S, z)"),
							a.Term("window_field(S, z).mul(W(rem(j, s), z), window_field(S, z).inv(U(rem(j, s), z)))"),
							a.Term("S.modulus(z)"),
							a.Term("window_field(S, z).zero"),
							a.Term("y(conv_depth(g, rem(j, s)), num_pair(«auxiliaryStart» + 3 * j + 1, 0))"),
							a.Term("q(num_pair(conv_leg(k, s, div(j, s), rem(j, s)) + 2, 0))")),
						fieldOn,
						At(ratios, a.Term("rem(j, s)")),
						At(remainders, a.Term("j")),
						modulus,
						zero))
				})), Case(
				"The entries of the output queries are scalars at every exponent",
				Derive(func(a *Argument) {
					a.Fix()
					a.Fix()
					a.Assume()
					a.Do(By(
						At(
							EntryField,
							a.Term("window_field(S, z)"),
							a.Term("W(rem(j, s), z)"),
							a.Term("S.modulus(z)"),
							a.Term("S.lift(z, conv_coeff(S.ring(z), k, div(j, s), e))"),
							a.Term("y(conv_depth(g, rem(j, s)), num_pair(conv_leg_count(k, s) + 3 * j + 1, 0))"),
							a.Term("t")),
						fieldOn,
						At(multipliers, a.Term("rem(j, s)")),
						At(remainders, a.Term("j")),
						modulus,
						At(coefficients, a.Term("j"))))
				}))))
		})
		initProduct := ctx.Lemma(Statement{
			Binders: "∀S:window_system(D). " +
				"∀z:D. " +
				"∀k s:num. " +
				"∀g:real. " +
				"∀Φ:((num → num) → (num → num) → num → num). " +
				"∀originPart:((num → num) → (num → num) → rational_function(complex)). " +
				"∀Fa:((num → num) → (num → num) → (num → num) → num → rational_function(complex)). " +
				"∀e q:(num → num). " +
				"∀y:((num → real) → num → num).",
			Hypotheses: []string{
				"field_on(window_field(S, z))",
				"originPart(e, q) ∈ window_field(S, z).carrier",
				"∀j:num. j < s + 1 ⇒ Fa(e, Φ(q, λr:num. 0), y(conv_depth(g, j)), j) ∈ window_field(S, z).carrier",
				"originPart(e, q) ≠ window_field(S, z).zero ⇒ ∀i:num. i < 2 * k ⇒ q(num_pair(i, 0)) = e(i)",
			},
			Conclusion: "«inputBlock» ∈ window_field(S, z).carrier ∧ " +
				"(«inputBlock» ≠ window_field(S, z).zero ⇒ ∀i:num. i < 2 * k ⇒ q(num_pair(i, 0)) = e(i))",
		}, func(
			a *Argument,
			S, z, k, s, g, Φ, originPart, Fa, e, q, y *TermWrapper,
			fieldOn, tap, inputs, letters Fact,
		) {
			factors := a.Have(
				"Every input factor is a scalar",
				Statement{
					Binders:    "∀j:num.",
					Hypotheses: []string{"j ∈ {j:num | j < s + 1}"},
					Conclusion: "Fa(e, Φ(q, λr:num. 0), y(conv_depth(g, j)), j) ∈ window_field(S, z).carrier",
				},
				Derive(func(a *Argument) {
					a.Fix()
					index := a.Assume()
					a.Do(ByArith(index, At(inputs, a.Term("j"))))
				}))
			product := a.Have(
				"The product of the input factors is a scalar",
				"module_sum(window_field(S, z).mul, "+
					"    window_field(S, z).one, "+
					"    {j:num | j < s + 1}, "+
					"    λj:num. Fa(e, Φ(q, λr:num. 0), y(conv_depth(g, j)), j)) ∈ "+
					"window_field(S, z).carrier",
				By(
					factors,
					At(num_segment.FiniteBelowStrict, a.Term("s + 1")),
					At(
						finite_sum.ModuleSumIn.Read(comm_ring.MulMonoidOn.Read(field.RingOn.Read(fieldOn))),
						a.Term("{j:num | j < s + 1}"),
						a.Term("λj:num. Fa(e, Φ(q, λr:num. 0), y(conv_depth(g, j)), j)"))))
			total := a.Have(
				"The tap factor times the product is a scalar",
				"«inputBlock» ∈ window_field(S, z).carrier",
				By(
					tap,
					product,
					At(
						comm_ring.MulIn.Read(field.RingOn.Read(fieldOn)),
						a.Term("originPart(e, q)"),
						a.Term(
							"module_sum(window_field(S, z).mul, "+
								"    window_field(S, z).one, "+
								"    {j:num | j < s + 1}, "+
								"    λj:num. Fa(e, Φ(q, λr:num. 0), y(conv_depth(g, j)), j))"))))
			vanish := a.Have(
				"A zero tap factor gives a zero product",
				"originPart(e, q) = window_field(S, z).zero ⇒ «inputBlock» = window_field(S, z).zero",
				ByArith(fieldOn, product))
			a.Do(By(total, vanish, letters))
		})
		return ctx.Theorem(headline, func(
			a *Argument,
			S, z, U, W, k, s, g, Φ, originPart, Fa, Fz, Fx, Fc, e, q, y *TermWrapper,
			fieldOn, tap, inputFactor, sourceFactor, stageFactor, originLabel,
			multipliers, outputMultipliers, positive, ratios, coefficients, modulus, letters, column Fact,
		) {
			remainders := a.Have(
				"Every remainder by the number of active lines is an active line",
				"∀j:num. rem(j, s) < s",
				Derive(func(a *Argument) {
					a.Fix()
					a.Do(ByArith(positive, At(nat_div_mod.Division, a.Term("j"), s)))
				}))
			slots := a.Conjuncts(
				GroupPremises(column, At(ColumnSlots, S, z, k, s, Φ, q, a.Term("λr:num. 0"))),
				"The taps of the inputs keep their letters",
				"The input queries keep their taps and clear their active coefficient legs",
				"The output queries read the convolution coefficients",
				"The auxiliary queries read zero and the input entries",
				"Below the attached queries the column does not depend on the exponents")
			taps := a.Have(
				"Clearing the coefficient legs leaves the tap factor "+
					"unchanged, and a nonzero tap factor forces the letters",
				"originPart(e, Φ(q, λr:num. 0)) = originPart(e, q) ∧ "+
					"(originPart(e, q) ≠ window_field(S, z).zero ⇒ ∀i:num. i < 2 * k ⇒ q(num_pair(i, 0)) = e(i))",
				By(At(sameTap, S, z, k, s, Φ, originPart, e, q), tap, slots[0], slots[1]))
			value := a.Have(
				"The tap factor is a scalar",
				"originPart(e, q) ∈ window_field(S, z).carrier",
				Derive(func(a *Argument) {
					a.Do(tap.Rw())
					a.Cases(a.Term(
						"(∀i:num. i < 2 * k ⇒ q(num_pair(i, 0)) = e(i)) ∧ " +
							"(∀i j:num. i < 2 * k ∧ j < s + 1 ⇒ q(num_pair(conv_leg(k, s, i, j), 0)) = e(i))"))
					a.When(
						"The taps match the input",
						func(a *Argument, condition Fact) {
							a.Do(By(condition, comm_ring.OneIn.Read(field.RingOn.Read(fieldOn))))
						})
					a.Otherwise(
						"The tap factor vanishes",
						func(a *Argument, condition Fact) {
							a.Do(By(condition, comm_ring.ZeroIn.Read(field.RingOn.Read(fieldOn))))
						})
				}))
			entries := a.Have(
				"The input factor of each line is a scalar",
				"∀j:num. j < s + 1 ⇒ Fa(e, Φ(q, λr:num. 0), y(conv_depth(g, j)), j) ∈ window_field(S, z).carrier",
				By(
					At(inputFactors, S, z, U, k, s, g, Φ, Fa, e, q, y),
					fieldOn,
					multipliers,
					letters,
					modulus,
					inputFactor))
			initial := a.Have(
				"Evaluate the input factors of the active lines and of the guard line",
				"(∀j:num. "+
					"    j < s ⇒ "+
					"    Fa(e, Φ(q, λr:num. 0), y(conv_depth(g, j)), j) = "+
					"    module_sum(window_field(S, z).mul, "+
					"        window_field(S, z).one, "+
					"        {i:num | i < 2 * k}, "+
					"        λi:num. "+
					"            monoid_pow(window_field(S, z).mul, "+
					"                window_field(S, z).one, "+
					"                window_field(S, z).mul(U(j, z), S.lift(z, e(i))), "+
					"                y(conv_depth(g, j), num_pair(conv_leg(k, s, i, j) + 1, 0))))) ∧ "+
					"Fa(e, Φ(q, λr:num. 0), y(conv_depth(g, s)), s) = Fa(e, q, y(conv_depth(g, s)), s)",
				By(
					At(initialFactors, S, z, U, k, s, g, Φ, Fa, e, q, y),
					fieldOn,
					multipliers,
					letters,
					modulus,
					inputFactor,
					slots[1]))
			stages := a.Have(
				"Identify each stage factor before any line is processed",
				"(∀j:num. "+
					"    j < s ⇒ "+
					"    Fc(0, e, y, j) = "+
					"    window_field(S, z).mul(window_field(S, z).mul(module_sum(window_field(S, z).mul, "+
					"                window_field(S, z).one, "+
					"                {i:num | i < 2 * k - 1}, "+
					"                λi:num. «outputPower»(i * s + j)), "+
					"            Fa(e, Φ(q, λr:num. 0), y(conv_depth(g, j)), j)), "+
					"        module_sum(window_field(S, z).mul, "+
					"            window_field(S, z).one, "+
					"            {i:num | i < 2 * k}, "+
					"            λi:num. «auxiliaryEntry»(i * s + j)))) ∧ "+
					"Fc(0, e, y, s) = Fa(e, Φ(q, λr:num. 0), y(conv_depth(g, s)), s)",
				By(
					At(stageFactors, S, z, U, W, k, s, g, Fa, Fz, Fx, Fc, Φ, e, q, y),
					sourceFactor,
					stageFactor,
					initial,
					originLabel))
			diagonal := a.Have(
				"The output powers are scalars",
				"∀j:num. j < conv_output_count(k, s) ⇒ «outputPower»(j) ∈ window_field(S, z).carrier",
				By(At(diagonalEntries, S, z, W, k, s, g, e, y), fieldOn, outputMultipliers, remainders, letters))
			additional := a.Have(
				"The auxiliary entries and the output entries are scalars",
				"(∀j:num. j < 2 * k * s ⇒ «auxiliaryEntry»(j) ∈ window_field(S, z).carrier) ∧ "+
					"(∀j t:num. j < conv_output_count(k, s) ⇒ «outputEntry»(j, t) ∈ window_field(S, z).carrier)",
				By(
					At(remainingFactors, S, z, U, W, k, s, g, e, q, y),
					fieldOn,
					outputMultipliers,
					ratios,
					remainders,
					modulus,
					coefficients))
			product := a.Have(
				"The coefficient of the input block is a scalar, and nonzero only on the input letters",
				"«inputBlock» ∈ window_field(S, z).carrier ∧ "+
					"(«inputBlock» ≠ window_field(S, z).zero ⇒ ∀i:num. i < 2 * k ⇒ q(num_pair(i, 0)) = e(i))",
				By(At(initProduct, S, z, k, s, g, Φ, originPart, Fa, e, q, y), fieldOn, value, entries, taps))
			a.Do(By(value, entries, diagonal, additional, stages, taps, product))
		})
	}),
})}

// ActiveEntries — on a column whose tap letters are the input,
// the output power of an output query is the corrected sum of its entries
// over the exponents below the level: the correction of the column at the
// query applies, since the convolution coefficient of the tap letters is
// that of the input, and the exponent read from the labels lies below the
// level.
var ActiveEntries = activeEntriesThm{family.Add(registry.ProofEntry{
	Name: "ActiveEntries",
	Key:  "prop_3953c5b728af0a28",
	Build: family.Theorem(Statement{
		Binders: "∀S:window_system(D). " +
			"∀z:D. " +
			"∀W:(num → D → rational_function(complex)). " +
			"∀k s:num. " +
			"∀g:real. " +
			"∀L:num. " +
			"∀Lz:set(num → num). " +
			"∀Δ:((num → num) → num → rational_function(complex)). " +
			"∀e q:(num → num). " +
			"∀y:((num → real) → num → num). " +
			"∀j:num.",
		Hypotheses: []string{
			"∀u:(num → num). ∀pos:num. " +
				"    u ∈ Lz ∧ pos < conv_output_count(k, s) ⇒ " +
				"    (Δ(u, pos) ∈ window_field(S, z).carrier ∧ " +
				"        (Δ(u, pos) = window_field(S, z).zero ∨ window_valuation(S, z)(Δ(u, pos)) ≤ &0)) ∧ " +
				"    (∀b₁ r₁:num. " +
				"        r₁ < b₁ ⇒ " +
				"        module_sum(window_field(S, z).add, " +
				"            window_field(S, z).zero, " +
				"            {i:num | i < b₁}, " +
				"            λi:num. " +
				"                window_field(S, z).mul( " +
				"                    monoid_pow(window_field(S, z).mul, window_field(S, z).one, Δ(u, pos), i), " +
				"                    power_query_entry(window_field(S, z), " +
				"                        W(rem(pos, s), z), " +
				"                        S.modulus(z), " +
				"                        S.lift(z, " +
				"                            conv_coeff(S.ring(z), k, div(pos, s), λi:num. u(num_pair(i, 0)))), " +
				"                        r₁, " +
				"                        i))) = " +
				"        monoid_pow(window_field(S, z).mul, " +
				"            window_field(S, z).one, " +
				"            window_field(S, z).mul(W(rem(pos, s), z), " +
				"                module_sum(window_field(S, z).add, " +
				"                    window_field(S, z).zero, " +
				"                    conv_diag(k, div(pos, s)), " +
				"                    λi:num. " +
				"                        window_field(S, z).mul(S.lift(z, u(num_pair(i, 0))), " +
				"                            S.lift(z, u(num_pair(k + (div(pos, s) - i), 0)))))), " +
				"            r₁))",
			"q ∈ Lz",
			"∀i:num. i < 2 * k ⇒ q(num_pair(i, 0)) = e(i)",
			"∀r:num. " +
				"    r < conv_output_count(k, s) ⇒ " +
				"    y(conv_depth(g, rem(r, s)), num_pair(conv_leg_count(k, s) + 3 * r + 1, 0)) < L",
			"j < conv_output_count(k, s)",
		},
		Conclusion: "monoid_pow(window_field(S, z).mul, " +
			"    window_field(S, z).one, " +
			"    window_field(S, z).mul(W(rem(j, s), z), «lifted»(div(j, s))), " +
			"    «exponent») = " +
			"module_sum(window_field(S, z).add, " +
			"    window_field(S, z).zero, " +
			"    {t:num | t < L}, " +
			"    λt:num. " +
			"        window_field(S, z).mul( " +
			"            monoid_pow(window_field(S, z).mul, window_field(S, z).one, Δ(q, j), t), " +
			"            power_query_entry(window_field(S, z), " +
			"                W(rem(j, s), z), " +
			"                S.modulus(z), " +
			"                S.lift(z, conv_coeff(S.ring(z), k, div(j, s), e)), " +
			"                «exponent», " +
			"                t)))",
		Abbrev: Abbrev{
			{Name: "lifted", Text: "λm:num. " +
				"    module_sum(window_field(S, z).add, " +
				"        window_field(S, z).zero, " +
				"        conv_diag(k, m), " +
				"        λw:num. window_field(S, z).mul(S.lift(z, e(w)), S.lift(z, e(k + (m - w)))))"},
			{Name: "exponent", Text: "y(conv_depth(g, rem(j, s)), " +
				"    num_pair(conv_leg_count(k, s) + 3 * j + 1, 0))"},
		},
	}, func(
		a *Argument,
		S, z, W, k, s, g, L, Lz, Δ, e, q, y, j *TermWrapper,
		corrections, member, letters, bounds, position Fact,
	) {
		residue := a.Have(
			"The convolution coefficients of the column are those of the input",
			"conv_coeff(S.ring(z), k, div(j, s), λi:num. q(num_pair(i, 0))) = "+
				"conv_coeff(S.ring(z), k, div(j, s), e) ∧ "+
				"module_sum(window_field(S, z).add, "+
				"    window_field(S, z).zero, "+
				"    conv_diag(k, div(j, s)), "+
				"    λw:num. "+
				"        window_field(S, z).mul(S.lift(z, q(num_pair(w, 0))), "+
				"            S.lift(z, q(num_pair(k + (div(j, s) - w), 0))))) = "+
				"«lifted»(div(j, s))",
			By(At(TapAgreement, S, z, k, a.Term("div(j, s)"), e, q), letters))
		correction := a.Have(
			"Apply the correction of the column at this output query",
			Statement{
				Binders:    "∀b₁ r₁:num.",
				Hypotheses: []string{"r₁ < b₁"},
				Conclusion: "module_sum(window_field(S, z).add, " +
					"    window_field(S, z).zero, " +
					"    {i:num | i < b₁}, " +
					"    λi:num. " +
					"        window_field(S, z).mul( " +
					"            monoid_pow(window_field(S, z).mul, window_field(S, z).one, Δ(q, j), i), " +
					"            power_query_entry(window_field(S, z), " +
					"                W(rem(j, s), z), " +
					"                S.modulus(z), " +
					"                S.lift(z, conv_coeff(S.ring(z), k, div(j, s), λi:num. q(num_pair(i, 0)))), " +
					"                r₁, " +
					"                i))) = " +
					"monoid_pow(window_field(S, z).mul, " +
					"    window_field(S, z).one, " +
					"    window_field(S, z).mul(W(rem(j, s), z), " +
					"        module_sum(window_field(S, z).add, " +
					"            window_field(S, z).zero, " +
					"            conv_diag(k, div(j, s)), " +
					"            λi:num. " +
					"                window_field(S, z).mul(S.lift(z, q(num_pair(i, 0))), " +
					"                    S.lift(z, q(num_pair(k + (div(j, s) - i), 0)))))), " +
					"    r₁)",
			},
			By(At(corrections, q, a.Term("j")), position, member))
		a.Do(By(At(correction, L, a.Term("«exponent»")), At(bounds, a.Term("j")), position, residue))
	}),
})}
