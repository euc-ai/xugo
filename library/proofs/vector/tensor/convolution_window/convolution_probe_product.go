package convolution_window

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_probe"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_context"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/power_query"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/probe_lattice"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_family"
	"github.com/euc-ai/xugo/library/registry"
)

// ProbeProduct evaluates a list of power probes as a product on the
// labels agreeing with the selected symbols, and as zero on all other labels.
var ProbeProduct = probeProductThm{family.Add(registry.ProofEntry{
	Name: "ProbeProduct",
	Key:  "prop_705af3a49acd0884",
	Build: family.Sections(Statement{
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
			"∀n:num.",
		Hypotheses: []string{
			"field_on(K)",
			"cone_assignment_pull(C.arity, λi:num. i, e) = e",
			"C.body(e).coeff(λi:num. COND(i < C.legs, number_label(digits(i)), λj:num. 0)) ∈ K.carrier",
			"∀j:num. " +
				"    j < n ⇒ " +
				"    power_query_entry(K, " +
				"        u(j), " +
				"        η, " +
				"        τ(j, f(j, e)), " +
				"        digits(C.legs + 3 * j + 1), " +
				"        digits(C.legs + 3 * j + 2)) ∈ " +
				"    K.carrier",
		},
		Conclusion: "probe_list_attach(K, C, «probe», f, n).arity = C.arity ∧ " +
			"probe_list_attach(K, C, «probe», f, n).legs = C.legs + 3 * n ∧ " +
			"probe_list_attach(K, C, «probe», f, n).body(e).coeff( " +
			"    λi:num. COND(i < C.legs + 3 * n, number_label(digits(i)), λj:num. 0)) = " +
			"COND(∀j:num. j < n ⇒ digits(C.legs + 3 * j) = f(j, e), " +
			"    K.mul(C.body(e).coeff(λi:num. COND(i < C.legs, number_label(digits(i)), λj:num. 0)), " +
			"        module_sum(K.mul, " +
			"            K.one, " +
			"            {j:num|j < n}, " +
			"            λj:num. " +
			"                power_query_entry(K, " +
			"                    u(j), " +
			"                    η, " +
			"                    τ(j, f(j, e)), " +
			"                    digits(C.legs + 3 * j + 1), " +
			"                    digits(C.legs + 3 * j + 2)))), " +
			"    K.zero)",
		Abbrev: Abbrev{
			{Name: "probe", Text: "λj:num. power_query(K, X, I(j), τ(j), u(j), η, depth_site(&0), b(j))"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		adjoin := ctx.Lemma(Statement{
			Binders: "∀K:field_ops(rational_function(complex)). " +
				"∀X:group_ops(num). " +
				"∀C:cone_context(rational_function(complex)). " +
				"∀I:prod(real, real). " +
				"∀τ:(num → rational_function(complex)). " +
				"∀u η:rational_function(complex). " +
				"∀b:(num → real). " +
				"∀f:((num → num) → num). " +
				"∀e digits:(num → num).",
			Hypotheses: []string{"cone_assignment_pull(C.arity, λi:num. i, e) = e"},
			Conclusion: "probe_attach(K, C, power_query(K, X, I, τ, u, η, depth_site(&0), b), f).arity = " +
				"C.arity ∧ " +
				"probe_attach(K, C, power_query(K, X, I, τ, u, η, depth_site(&0), b), f).legs = C.legs + 3 ∧ " +
				"probe_attach(K, C, power_query(K, X, I, τ, u, η, depth_site(&0), b), f).body(e).coeff( " +
				"    λi:num. COND(i < C.legs + 3, number_label(digits(i)), λj:num. 0)) = " +
				"K.mul(C.body(e).coeff(λi:num. COND(i < C.legs, number_label(digits(i)), λj:num. 0)), " +
				"    COND(digits(C.legs) = f(e), " +
				"        power_query_entry(K, u, η, τ(f(e)), digits(C.legs + 1), digits(C.legs + 2)), " +
				"        K.zero))",
		}, func(
			a *Argument,
			K *Expr[FieldOps[Set[Prod[Fun[Fun[Nat, Nat], Complex], Fun[Fun[Nat, Nat], Complex]]]]],
			X *Expr[GroupOps[Nat]],
			C *Expr[ConeContext[Set[Prod[Fun[Fun[Nat, Nat], Complex], Fun[Fun[Nat, Nat], Complex]]]]],
			I *Expr[Prod[Real, Real]],
			τ *Arrow[Nat, Set[Prod[Fun[Fun[Nat, Nat], Complex], Fun[Fun[Nat, Nat], Complex]]]],
			u, η *Expr[Set[Prod[Fun[Fun[Nat, Nat], Complex], Fun[Fun[Nat, Nat], Complex]]]],
			b *Arrow[Nat, Real],
			f *Arrow[Fun[Nat, Nat], Nat],
			e, digits *Arrow[Nat, Nat],
			pull Fact,
		) {
			a.Do(Simp(
				Fwd(cone_probe.ProbeAttachDef),
				Fwd(power_query.PowerQueryDef),
				Fwd(cone_probe.ProbeContextDef),
				Fwd(cone_context.ConeArityDef),
				Fwd(cone_context.ConeLegsDef),
				Fwd(cone_context.ConeBodyDef),
				Fwd(tensor_family.SiteJuxtaposeDef),
				Fwd(site_tensor.SiteCoeffDef)))
			a.Do(pull.Rw())
			prefix := a.Have(
				"The enlarged label tuple restricts to the original digits",
				"∀j:num. "+
					"    COND(j < C.legs, COND(j < C.legs + 3, number_label(digits(j)), (λj:num. 0)), (λj:num. 0)) = "+
					"    COND(j < C.legs, number_label(digits(j)), (λj:num. 0))",
				Derive(func(a *Argument) {
					a.Fix()
					a.Cases(a.TermAs[Bool]("j < C.legs"))
					a.When(
						"The old leg remains",
						func(a *Argument, position Fact) {
							a.Do(ByArith(position))
						})
					a.Otherwise(
						"Outside the old legs the tuple vanishes",
						func(a *Argument, position Fact) {
							a.Do(ByArith(position))
						})
				}))
			body := a.Have(
				"Keep only the original legs",
				"(λj:num. "+
					"    COND(j < C.legs, "+
					"        COND(j < C.legs + 3, number_label(digits(j)), (λj:num. 0)), "+
					"        (λj:num. 0))) = "+
					"(λi:num. COND(i < C.legs, number_label(digits(i)), λj:num. 0))",
				By(prefix))
			a.Do(body.Rw())
			tail := a.Have(
				"The local tuple vanishes beyond its three legs",
				Statement{
					Binders:    "∀l:num.",
					Hypotheses: []string{"3 ≤ l"},
					Conclusion: "COND(C.legs + l < C.legs + 3, number_label(digits(C.legs + l)), (λj:num. 0)) = " +
						"(λj:num. 0)",
				},
				Derive(func(a *Argument) {
					a.Fix()
					beyond := a.Assume()
					a.Do(ByArith(beyond))
				}))
			digit := a.Have(
				"A number label has its digit at index zero",
				"∀x:num. number_label(x, 0) = x",
				By(site_tensor.NumberLabelDef))
			counts := a.Have(
				"A unary probe adds exactly three legs and no variables",
				"C.arity + (1 - 1) = C.arity ∧ "+
					"C.legs + 0 = C.legs ∧ "+
					"C.legs < C.legs + 3 ∧ "+
					"C.legs + 1 < C.legs + 3 ∧ "+
					"C.legs + 2 < C.legs + 3",
				ByArith())
			ranges := a.Conjuncts(
				counts,
				"The arity is unchanged",
				"The first added leg follows the old legs",
				"The first leg is present",
				"The middle leg is present",
				"The last leg is present")
			a.Do(Simp(
				Fwd(digit),
				Fwd(tail),
				Fwd(ranges[2]),
				Fwd(ranges[4]),
				Fwd(ranges[3]),
				Fwd(ranges[0]),
				Fwd(ranges[1])))
			a.Do(Basic())
			condition := a.Have(
				"The symbol comparison reduces to equality of the first digits",
				"(∀j n:num. "+
					"    number_label(f(e), j) = number_label(digits(C.legs), j) ∧ "+
					"    (¬(3 ≤ j) ∨ "+
					"        0 = COND(C.legs + j < C.legs + 3, number_label(digits(C.legs + j)), (λj:num. 0))(n))) ⇔ "+
					"f(e) = digits(C.legs)",
				Derive(func(a *Argument) {
					a.Iff()
					a.Backward(
						"Equal first digits give identical numerical labels",
						func(a *Argument, agrees Fact) {
							a.Fix()
							a.Fix()
							a.Do(By(Normalized, agrees, At(tail, a.Term("j"))))
						})
					a.Forward(
						"Read the common digit at zero",
						func(a *Argument, agrees Fact) {
							a.Do(By(
								Normalized,
								At(agrees, a.Term("0"), a.Term("0")),
								At(digit, a.Term("f(e)")),
								At(digit, a.Term("digits(C.legs)"))))
						})
				}))
			a.Do(condition.Rw())
			a.Do(Basic())
		})
		return ctx.Theorem(headline, func(
			a *Argument,
			K *Expr[FieldOps[Set[Prod[Fun[Fun[Nat, Nat], Complex], Fun[Fun[Nat, Nat], Complex]]]]],
			X *Expr[GroupOps[Nat]],
			C *Expr[ConeContext[Set[Prod[Fun[Fun[Nat, Nat], Complex], Fun[Fun[Nat, Nat], Complex]]]]],
			I *Arrow[Nat, Prod[Real, Real]],
			τ *Arrow2[Nat, Nat, Set[Prod[Fun[Fun[Nat, Nat], Complex], Fun[Fun[Nat, Nat], Complex]]]],
			u *Arrow[Nat, Set[Prod[Fun[Fun[Nat, Nat], Complex], Fun[Fun[Nat, Nat], Complex]]]],
			η *Expr[Set[Prod[Fun[Fun[Nat, Nat], Complex], Fun[Fun[Nat, Nat], Complex]]]],
			b *Arrow2[Nat, Nat, Real],
			f *Arrow2[Nat, Fun[Nat, Nat], Nat],
			e, digits *Arrow[Nat, Nat],
			n *Expr[Nat],
			fieldOn, pull, initial, values Fact,
		) {
			evaluate := a.Have(
				"Evaluate each prefix with scalar entries",
				Statement{
					Binders: "∀length:num.",
					Hypotheses: []string{
						"(∀j:num. " +
							"    j < length ⇒ " +
							"    power_query_entry(K, " +
							"        u(j), " +
							"        η, " +
							"        τ(j, f(j, e)), " +
							"        digits(C.legs + 3 * j + 1), " +
							"        digits(C.legs + 3 * j + 2)) ∈ " +
							"    K.carrier)",
					},
					Conclusion: "probe_list_attach(K, C, «probe», f, length).arity = C.arity ∧ " +
						"probe_list_attach(K, C, «probe», f, length).legs = C.legs + 3 * length ∧ " +
						"probe_list_attach(K, C, «probe», f, length).body(e).coeff( " +
						"    λi:num. COND(i < C.legs + 3 * length, number_label(digits(i)), λj:num. 0)) = " +
						"COND(∀j:num. j < length ⇒ digits(C.legs + 3 * j) = f(j, e), " +
						"    K.mul(C.body(e).coeff(λi:num. COND(i < C.legs, number_label(digits(i)), λj:num. 0)), " +
						"        module_sum(K.mul, " +
						"            K.one, " +
						"            {j:num|j < length}, " +
						"            λj:num. " +
						"                power_query_entry(K, " +
						"                    u(j), " +
						"                    η, " +
						"                    τ(j, f(j, e)), " +
						"                    digits(C.legs + 3 * j + 1), " +
						"                    digits(C.legs + 3 * j + 2)))), " +
						"    K.zero)",
				},
				Derive(func(a *Argument) {
					a.Induct("length")
					a.Base(
						"The empty list gives the original coefficient",
						func(a *Argument) {
							a.Assume()
							a.Do(Simp(Fwd(probe_lattice.ProbeListAttachDef)))
							empty := a.Have(
								"No probe contributes a leg or a condition",
								"C.legs + 3 * 0 = C.legs ∧ (∀j:num. ¬(j < 0))",
								ByArith())
							unit := a.Have(
								"The empty product is one",
								"module_sum(K.mul, "+
									"    K.one, "+
									"    {j:num|j < 0}, "+
									"    λj:num. "+
									"        power_query_entry(K, "+
									"            u(j), "+
									"            η, "+
									"            τ(j, f(j, e)), "+
									"            digits(C.legs + 3 * j + 1), "+
									"            digits(C.legs + 3 * j + 2))) = "+
									"K.one",
								By(At(
									finite_sum.ModuleSumBelowClauses.Read(comm_ring.MulMonoidOn.Read(field.RingOn.Read(fieldOn))),
									a.Term(
										"λj:num. "+
											"    power_query_entry(K, "+
											"        u(j), "+
											"        η, "+
											"        τ(j, f(j, e)), "+
											"        digits(C.legs + 3 * j + 1), "+
											"        digits(C.legs + 3 * j + 2))"))))
							a.Do(unit.Rw())
							a.Do(ByArith(fieldOn, initial, empty))
						})
					a.Step(
						"Adjoin one power query",
						func(a *Argument, previous Fact) {
							valid := a.Assume()
							earlier := a.Have(
								"The previous entries are scalar",
								Statement{
									Binders:    "∀j:num.",
									Hypotheses: []string{"j < length"},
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
									index := a.Assume()
									a.Do(ByArith(At(valid, a.Term("j")), index))
								}))
							prefix := a.Have(
								"Evaluate the preceding prefix",
								"probe_list_attach(K, C, «probe», f, length).arity = C.arity ∧ "+
									"probe_list_attach(K, C, «probe», f, length).legs = C.legs + 3 * length ∧ "+
									"probe_list_attach(K, C, «probe», f, length).body(e).coeff( "+
									"    λi:num. COND(i < C.legs + 3 * length, number_label(digits(i)), λj:num. 0)) = "+
									"COND(∀j:num. j < length ⇒ digits(C.legs + 3 * j) = f(j, e), "+
									"    K.mul(C.body(e).coeff(λi:num. COND(i < C.legs, number_label(digits(i)), λj:num. 0)), "+
									"        module_sum(K.mul, "+
									"            K.one, "+
									"            {j:num|j < length}, "+
									"            λj:num. "+
									"                power_query_entry(K, "+
									"                    u(j), "+
									"                    η, "+
									"                    τ(j, f(j, e)), "+
									"                    digits(C.legs + 3 * j + 1), "+
									"                    digits(C.legs + 3 * j + 2)))), "+
									"    K.zero)",
								By(earlier, previous))
							prior := a.Conjuncts(
								prefix,
								"The prefix arity is fixed",
								"Count the earlier legs",
								"Read the prefix coefficient")
							assignment := a.Have(
								"The pullback still gives the same assignment",
								"cone_assignment_pull(probe_list_attach(K, C, «probe», f, length).arity, λi:num. i, e) = e",
								By(pull, prior[0]))
							successor := a.Have(
								"Append the last probe to the preceding context",
								"probe_list_attach(K, C, «probe», f, suc(length)) = "+
									"probe_attach(K, "+
									"    probe_list_attach(K, C, «probe», f, length), "+
									"    power_query(K, X, I(length), τ(length), u(length), η, depth_site(&0), b(length)), "+
									"    (λx:(num → num). f(length, cone_assignment_pull(C.arity, λi:num. i, x))))",
								By(probe_lattice.ProbeListAttachDef))
							enlarged := a.Have(
								"Compute the arity, leg count and last factor",
								"probe_list_attach(K, C, «probe», f, suc(length)).arity = C.arity ∧ "+
									"probe_list_attach(K, C, «probe», f, suc(length)).legs = C.legs + 3 * suc(length) ∧ "+
									"probe_list_attach(K, C, «probe», f, suc(length)).body(e).coeff( "+
									"    λi:num. COND(i < C.legs + 3 * suc(length), number_label(digits(i)), λj:num. 0)) = "+
									"K.mul(probe_list_attach(K, C, «probe», f, length).body(e).coeff( "+
									"        λi:num. COND(i < C.legs + 3 * length, number_label(digits(i)), λj:num. 0)), "+
									"    COND(digits(C.legs + 3 * length) = f(length, e), "+
									"        power_query_entry(K, "+
									"            u(length), "+
									"            η, "+
									"            τ(length, f(length, e)), "+
									"            digits(C.legs + 3 * length + 1), "+
									"            digits(C.legs + 3 * length + 2)), "+
									"        K.zero))",
								Derive(func(a *Argument) {
									count := a.Have(
										"Add three legs for the new probe",
										"C.legs + 3 * suc(length) = (C.legs + 3 * length) + 3",
										ByArith())
									appended := a.Simplified(GroupPremises(
										assignment,
										At(
											adjoin,
											K,
											X,
											a.Term("probe_list_attach(K, C, «probe», f, length)"),
											a.Term("I(length)"),
											a.Term("τ(length)"),
											a.Term("u(length)"),
											η,
											a.Term("b(length)"),
											a.Term("λx:(num → num). f(length, cone_assignment_pull(C.arity, λi:num. i, x))"),
											e,
											digits)))
									next := a.Have(
										"Apply the single probe evaluation",
										"probe_attach(K, "+
											"    probe_list_attach(K, C, «probe», f, length), "+
											"    power_query(K, X, I(length), τ(length), u(length), η, depth_site(&0), b(length)), "+
											"    (λx:(num → num). f(length, cone_assignment_pull(C.arity, λi:num. i, x)))).arity = "+
											"probe_list_attach(K, C, «probe», f, length).arity ∧ "+
											"probe_attach(K, "+
											"    probe_list_attach(K, C, «probe», f, length), "+
											"    power_query(K, X, I(length), τ(length), u(length), η, depth_site(&0), b(length)), "+
											"    (λx:(num → num). f(length, cone_assignment_pull(C.arity, λi:num. i, x)))).legs = "+
											"probe_list_attach(K, C, «probe», f, length).legs + 3 ∧ "+
											"probe_attach(K, "+
											"    probe_list_attach(K, C, «probe», f, length), "+
											"    power_query(K, X, I(length), τ(length), u(length), η, depth_site(&0), b(length)), "+
											"    (λx:(num → num). f(length, cone_assignment_pull(C.arity, λi:num. i, x)))).body(e).coeff( "+
											"    λi:num. "+
											"        COND(i < probe_list_attach(K, C, «probe», f, length).legs + 3, "+
											"            number_label(digits(i)), "+
											"            λj:num. 0)) = "+
											"K.mul(probe_list_attach(K, C, «probe», f, length).body(e).coeff(λi:num. "+
											"            COND(i < probe_list_attach(K, C, «probe», f, length).legs, "+
											"                number_label(digits(i)), "+
											"                λj:num. 0)), "+
											"    COND(digits(probe_list_attach(K, C, «probe», f, length).legs) = "+
											"        (λx:(num → num). f(length, cone_assignment_pull(C.arity, λi:num. i, x)))(e), "+
											"        power_query_entry(K, "+
											"            u(length), "+
											"            η, "+
											"            τ(length)( "+
											"                (λx:(num → num). f(length, cone_assignment_pull(C.arity, λi:num. i, x)))(e)), "+
											"            digits(probe_list_attach(K, C, «probe», f, length).legs + 1), "+
											"            digits(probe_list_attach(K, C, «probe», f, length).legs + 2)), "+
											"        K.zero))",
										By(appended))
									a.Do(By(Normalized, successor, pull, prior[0], prior[1], count, next))
								}))
							factor := a.Have(
								"Split the last term from the product",
								"module_sum(K.mul, "+
									"    K.one, "+
									"    {j:num|j < suc(length)}, "+
									"    λj:num. "+
									"        power_query_entry(K, "+
									"            u(j), "+
									"            η, "+
									"            τ(j, f(j, e)), "+
									"            digits(C.legs + 3 * j + 1), "+
									"            digits(C.legs + 3 * j + 2))) = "+
									"K.mul(module_sum(K.mul, "+
									"        K.one, "+
									"        {j:num|j < length}, "+
									"        λj:num. "+
									"            power_query_entry(K, "+
									"                u(j), "+
									"                η, "+
									"                τ(j, f(j, e)), "+
									"                digits(C.legs + 3 * j + 1), "+
									"                digits(C.legs + 3 * j + 2))), "+
									"    power_query_entry(K, "+
									"        u(length), "+
									"        η, "+
									"        τ(length, f(length, e)), "+
									"        digits(C.legs + 3 * length + 1), "+
									"        digits(C.legs + 3 * length + 2)))",
								By(
									valid,
									At(
										finite_sum.ModuleSumBelowClauses.Read(comm_ring.MulMonoidOn.Read(field.RingOn.Read(fieldOn))),
										a.Term(
											"λj:num. "+
												"    power_query_entry(K, "+
												"        u(j), "+
												"        η, "+
												"        τ(j, f(j, e)), "+
												"        digits(C.legs + 3 * j + 1), "+
												"        digits(C.legs + 3 * j + 2))"))))
							partial := a.Have(
								"The preceding product belongs to the field",
								"module_sum(K.mul, "+
									"    K.one, "+
									"    {j:num|j < length}, "+
									"    λj:num. "+
									"        power_query_entry(K, "+
									"            u(j), "+
									"            η, "+
									"            τ(j, f(j, e)), "+
									"            digits(C.legs + 3 * j + 1), "+
									"            digits(C.legs + 3 * j + 2))) ∈ "+
									"K.carrier",
								BySets(
									earlier,
									At(
										finite_sum.ModuleSumIn.Read(comm_ring.MulMonoidOn.Read(field.RingOn.Read(fieldOn))),
										a.Term("{j:num | j < length}"),
										a.Term(
											"λj:num. "+
												"    power_query_entry(K, "+
												"        u(j), "+
												"        η, "+
												"        τ(j, f(j, e)), "+
												"        digits(C.legs + 3 * j + 1), "+
												"        digits(C.legs + 3 * j + 2))")),
									num_segment.FiniteBelowStrict))
							value := a.Have(
								"The new entry belongs to the field",
								"power_query_entry(K, "+
									"    u(length), "+
									"    η, "+
									"    τ(length, f(length, e)), "+
									"    digits(C.legs + 3 * length + 1), "+
									"    digits(C.legs + 3 * length + 2)) ∈ "+
									"K.carrier",
								ByArith(At(valid, a.Term("length"))))
							condition := a.Have(
								"Split off the last symbol comparison",
								"(∀j:num. j < suc(length) ⇒ digits(C.legs + 3 * j) = f(j, e)) ⇔ "+
									"((∀j:num. j < length ⇒ digits(C.legs + 3 * j) = f(j, e)) ∧ "+
									"    digits(C.legs + 3 * length) = f(length, e))",
								Derive(func(a *Argument) {
									indices := a.Have(
										"A successor prefix adds the final index",
										"∀j:num. (j < suc(length) ⇔ j < length ∨ j = length)",
										ByArith())
									a.Do(By(indices))
								}))
							next := a.Conjuncts(
								enlarged,
								"The successor arity is fixed",
								"Count all the legs",
								"Read the appended factor")
							a.Do(factor.Rw())
							a.Do(condition.Rw())
							a.Do(next[2].Rw())
							a.Do(prior[2].Rw())
							a.Cases(a.TermAs[Bool]("∀j:num. j < length ⇒ digits(C.legs + 3 * j) = f(j, e)"))
							a.When(
								"The earlier symbols agree",
								func(a *Argument, prefixMatch Fact) {
									a.Cases(a.TermAs[Bool]("digits(C.legs + 3 * length) = f(length, e)"))
									a.When(
										"Multiply by the final entry",
										func(a *Argument, lastMatch Fact) {
											a.Do(ByArith(fieldOn, prefixMatch, lastMatch, next[0], next[1], initial, partial, value))
										})
									a.Otherwise(
										"The last comparison gives zero",
										func(a *Argument, lastMatch Fact) {
											a.Do(ByArith(fieldOn, lastMatch, prefixMatch, next[0], next[1], initial, partial, value))
										})
								})
							a.Otherwise(
								"At least one earlier comparison fails",
								func(a *Argument, prefixMatch Fact) {
									a.Cases(a.TermAs[Bool]("digits(C.legs + 3 * length) = f(length, e)"))
									a.When(
										"The earlier zero coefficient persists",
										func(a *Argument, lastMatch Fact) {
											failed := a.Have(
												"The preceding word fails a comparison",
												"(∀j:num. j < length ⇒ digits(C.legs + 3 * j) = f(j, e)) ⇔ ⊥",
												By(prefixMatch))
											a.Do(failed.Rw())
											a.Do(ByArith(fieldOn, lastMatch, next[0], next[1], value))
										})
									a.Otherwise(
										"The final comparison also fails",
										func(a *Argument, lastMatch Fact) {
											a.Do(By(
												prefixMatch,
												lastMatch,
												next[0],
												next[1],
												value,
												At(comm_ring.MulLeftZeroOn.Read(field.RingOn.Read(fieldOn)), a.Term("K.zero")),
												comm_ring.ZeroIn.Read(field.RingOn.Read(fieldOn))))
										})
								})
						})
				}))
			a.Do(By(At(evaluate, a.Term("n")), values))
		})
	}),
})}
