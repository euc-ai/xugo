package convolution_window

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/ultrametric_log_abs"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_div_mod"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_context"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_value"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/index_placement"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/simultaneous_restriction"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_family"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_functional"
	"github.com/euc-ai/xugo/library/registry"
)

// GuardStep — the stage tensors of a block before and after the
// guard line form a simultaneous restriction: switching the guard on
// changes the labels at the depth of the guard alone, where the corrected
// input labels are a subset of the attached labels, since the guard line
// carries input queries only and the enlarged level retains every number
// label; on a word of the later labels the two stage coefficients agree,
// since the guard keeps the retained input factor at either stage.
var GuardStep = guardStepThm{family.Add(registry.ProofEntry{
	Name: "GuardStep",
	Key:  "prop_551c435fd32e54ba",
	Build: family.Sections(Statement{
		Binders: "∀S:window_system(D). " +
			"∀z:D. " +
			"∀U W:(num → D → rational_function(complex)). " +
			"∀I₁ I₂:prod(real, real). " +
			"∀k s m b:num. " +
			"∀h g ρ r:real. " +
			"∀B l:num. " +
			"∀ι:((num → real) → num). " +
			"∀A:set(num → real). " +
			"∀V H:cone_context(rational_function(complex)). " +
			"∀γ:((num → real) → rational_function(complex)). " +
			"∀L:num. " +
			"∀Yz Xz:((num → num) → site_tensor(rational_function(complex), num → real)). " +
			"∀originPart:((num → num) → (num → num) → rational_function(complex)). " +
			"∀Fa Fz Fx:((num → num) → (num → num) → (num → num) → num → rational_function(complex)). " +
			"∀Fc:(num → (num → num) → ((num → real) → num → num) → num → rational_function(complex)). " +
			"∀Dg:(num → (num → num) → site_tensor(rational_function(complex), num → real)).",
		Hypotheses: []string{
			"0 < k",
			"0 < s",
			"&0 < g",
			"l ≤ L",
			"window_block_on(S, z)",
			"block_levels(S, z, U, W, k, s, m, g, ρ, h, b)",
			"∀j:num. j < s ⇒ ι(conv_depth(g, j)) = j",
			"V = conv_inputs(S, z, U, I₁, I₂, k, s, g)",
			"H = conv_attached(S, z, U, W, I₁, I₂, k, s, g)",
			"A = conv_sites(k, s, g, r, I₁, I₂)",
			"γ = conv_ratio(S, z, U, W, ι)",
			"finite(A)",
			"cone_context_on(window_field(S, z), window_valuation(S, z), V)",
			"cone_context_on(window_field(S, z), window_valuation(S, z), H)",
			"Yz = λx:(num → num). cone_term(window_field(S, z), cone_truncate(window_field(S, z), L, H), x)",
			"Xz = " +
				"λx:(num → num). " +
				"    site_tensor_of( " +
				"        cone_term(window_field(S, z), cone_truncate(window_field(S, z), l, V), x).labels, " +
				"        λy:((num → real) → num → num). " +
				"            window_field(S, z).mul(module_sum(window_field(S, z).mul, " +
				"                    window_field(S, z).one, " +
				"                    conv_active(s, g), " +
				"                    λv:(num → real). " +
				"                        monoid_pow(window_field(S, z).mul, " +
				"                            window_field(S, z).one, " +
				"                            γ(v), " +
				"                            conv_gain(k, " +
				"                                B, " +
				"                                λi:num. y(v, num_pair(conv_leg(k, s, i, ι(v)) + 1, 0))))), " +
				"                cone_term(window_field(S, z), " +
				"                    cone_truncate(window_field(S, z), l, V), " +
				"                    x).coeff(y)))",
			"originPart = " +
				"λe:(num → num). λq:(num → num). " +
				"    COND((∀i:num. i < 2 * k ⇒ q(num_pair(i, 0)) = e(i)) ∧ " +
				"        (∀i j:num. i < 2 * k ∧ j < s + 1 ⇒ q(num_pair(conv_leg(k, s, i, j), 0)) = e(i)), " +
				"        window_field(S, z).one, " +
				"        window_field(S, z).zero)",
			"Fa = " +
				"λe:(num → num). λq:(num → num). λp:(num → num). λj:num. " +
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
				"λe:(num → num). λq:(num → num). λp:(num → num). λj:num. " +
				"    window_field(S, z).mul(window_field(S, z).mul(module_sum(window_field(S, z).mul, " +
				"                window_field(S, z).one, " +
				"                {a:num | a < 2 * k - 1}, " +
				"                λa:num. " +
				"                    monoid_pow(window_field(S, z).mul, " +
				"                        window_field(S, z).one, " +
				"                        window_field(S, z).mul(W(j, z), " +
				"                            module_sum(window_field(S, z).add, " +
				"                                window_field(S, z).zero, " +
				"                                conv_diag(k, a), " +
				"                                λi:num. " +
				"                                    window_field(S, z).mul(S.lift(z, e(i)), " +
				"                                        S.lift(z, e(k + (a - i)))))), " +
				"                        p(num_pair(conv_leg_count(k, s) + 3 * (a * s + j) + 1, 0)))), " +
				"            module_sum(window_field(S, z).mul, " +
				"                window_field(S, z).one, " +
				"                {i:num | i < 2 * k}, " +
				"                λi:num. " +
				"                    monoid_pow(window_field(S, z).mul, " +
				"                        window_field(S, z).one, " +
				"                        window_field(S, z).mul(U(j, z), S.lift(z, e(i))), " +
				"                        p(num_pair(conv_leg(k, s, i, j) + 1, 0))))), " +
				"        module_sum(window_field(S, z).mul, " +
				"            window_field(S, z).one, " +
				"            {i:num | i < 2 * k}, " +
				"            λi:num. " +
				"                power_query_entry(window_field(S, z), " +
				"                    window_field(S, z).mul(W(j, z), window_field(S, z).inv(U(j, z))), " +
				"                    S.modulus(z), " +
				"                    window_field(S, z).zero, " +
				"                    p(num_pair(conv_leg_count(k, s) + " +
				"                            3 * conv_output_count(k, s) + " +
				"                            3 * (i * s + j) + " +
				"                            1, " +
				"                            0)), " +
				"                    q(num_pair(conv_leg(k, s, i, j) + 2, 0)))))",
			"Fx = " +
				"λe:(num → num). λq:(num → num). λp:(num → num). λj:num. " +
				"    window_field(S, z).mul(monoid_pow(window_field(S, z).mul, " +
				"            window_field(S, z).one, " +
				"            γ(conv_depth(g, j)), " +
				"            conv_gain(k, B, λi:num. p(num_pair(conv_leg(k, s, i, j) + 1, 0)))), " +
				"        Fa(e, q, p, j))",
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
		},
		Conclusion: "simultaneous_restriction(window_field(S, z), " +
			"    window_valuation(S, z), " +
			"    A, " +
			"    cone_assignments(V), " +
			"    Dg(suc(s)), " +
			"    Dg(s))",
		Abbrev: Abbrev{
			// The labels of the stage tensor: the corrected input labels at
			// the origin and the active sites of the first t lines, the
			// attached labels elsewhere.
			{Name: "stageLabels", Text: "λt:num. λe:(num → num). λv:(num → real). " +
				"    COND(v = depth_site(&0) ∨ v ∈ conv_active(t, g), Xz(e).labels(v), Yz(e).labels(v))"},
			// The coefficient of a word at stage t: the origin part times the
			// factors of the s + 1 lines.
			{Name: "stageCoeff", Text: "λt:num. λe:(num → num). λy:((num → real) → num → num). " +
				"    window_field(S, z).mul(originPart(e, y(depth_site(&0))), " +
				"        module_sum(window_field(S, z).mul, " +
				"            window_field(S, z).one, " +
				"            {j:num | j < s + 1}, " +
				"            λj:num. Fc(t, e, y, j)))"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		// At the depth of the guard line the packed labels of the input
		// list are among those of the attached list: the guard line carries
		// input queries only, so the legs at its depth are the same power
		// legs in both lists, and the number labels below l are among those
		// below L.
		guardLabels := ctx.Lemma(Statement{
			Binders:    "∀k s l L:num. ∀g:real. ∀Q:set(num → num).",
			Hypotheses: []string{"&0 < g", "0 < s", "l ≤ L"},
			Conclusion: "{label_pack(y) | " +
				"    y:num → num → num | " +
				"    y ∈ " +
				"    indexed_functions({i:num | «inputSite»(i) = conv_depth(g, s)}, " +
				"        λj:num. λi:num. 0, " +
				"        «inputAlphabet»(l))} ⊆ " +
				"{label_pack(y) | " +
				"    y:num → num → num | " +
				"    y ∈ " +
				"    indexed_functions({i:num | «site»(i) = conv_depth(g, s)}, " +
				"        λj:num. λi:num. 0, " +
				"        «attachedAlphabet»(L))}",
			Abbrev: Abbrev{
				// The first leg of the auxiliary power queries of the attached list.
				{Name: "auxiliaryStart", Text: "conv_leg_count(k, s) + 3 * conv_output_count(k, s)"},
				// The site of each leg of the input list: the taps at the
				// origin, the power leg of a query at the depth of its line,
				// the other legs at the origin.
				{Name: "inputSite", Text: "λi:num. " +
					"    COND(i < 2 * k, " +
					"        depth_site(&0), " +
					"        COND(i < conv_leg_count(k, s), " +
					"            COND(rem(i - 2 * k, 3) = 1, " +
					"                conv_depth(g, rem(div(i - 2 * k, 3), s + 1)), " +
					"                depth_site(&0)), " +
					"            depth_site(&0)))"},
				// The site of each leg of the attached list: as for the input
				// list, then the power legs of the output and the auxiliary
				// queries at the depth of their line.
				{Name: "site", Text: "λi:num. " +
					"    COND(i < 2 * k, " +
					"        depth_site(&0), " +
					"        COND(i < conv_leg_count(k, s), " +
					"            COND(rem(i - 2 * k, 3) = 1, " +
					"                conv_depth(g, rem(div(i - 2 * k, 3), s + 1)), " +
					"                depth_site(&0)), " +
					"            COND(i < «auxiliaryStart», " +
					"                COND(rem(i - conv_leg_count(k, s), 3) = 1, " +
					"                    conv_depth(g, rem(div(i - conv_leg_count(k, s), 3), s)), " +
					"                    depth_site(&0)), " +
					"                COND(i < «auxiliaryStart» + 3 * (2 * k * s), " +
					"                    COND(rem(i - «auxiliaryStart», 3) = 1, " +
					"                        conv_depth(g, rem(div(i - «auxiliaryStart», 3), s)), " +
					"                        depth_site(&0)), " +
					"                    depth_site(&0)))))"},
				// The alphabet of each leg of the input list truncated at the
				// level n, with the tap alphabet Q: Q on the taps and the tap
				// legs of the queries, the numbers below n on their power and
				// coefficient legs, the zero word beyond the list.
				{Name: "inputAlphabet", Text: "λn:num. λi:num. " +
					"    COND(i < 2 * k, " +
					"        Q, " +
					"        COND(i < conv_leg_count(k, s), " +
					"            COND(rem(i - 2 * k, 3) = 0, Q, number_labels(n)), " +
					"            {λj:num. 0}))"},
				// The alphabet of each leg of the attached list truncated at
				// the level n: as for the input list, and the same on the legs
				// of the output and the auxiliary queries.
				{Name: "attachedAlphabet", Text: "λn:num. λi:num. " +
					"    COND(i < 2 * k, " +
					"        Q, " +
					"        COND(i < conv_leg_count(k, s), " +
					"            COND(rem(i - 2 * k, 3) = 0, Q, number_labels(n)), " +
					"            COND(i < «auxiliaryStart», " +
					"                COND(rem(i - conv_leg_count(k, s), 3) = 0, Q, number_labels(n)), " +
					"                COND(i < «auxiliaryStart» + 3 * (2 * k * s), " +
					"                    COND(rem(i - «auxiliaryStart», 3) = 0, Q, number_labels(n)), " +
					"                    {λj:num. 0}))))"},
			},
		}, func(
			a *Argument,
			k, s, l, L *Expr[Nat],
			g *Expr[Real],
			Q *Expr[Set[Fun[Nat, Nat]]],
			spacing, active, level Fact,
		) {
			depths := a.Conjuncts(
				a.Simplified(GroupPremises(spacing, At(DistinctDepths, g))),
				"No depth is the origin",
				"Equal depths have equal indices")
			slots := a.Have(
				"Only the power legs of the input queries of the guard line "+
					"lie at its depth, with the same alphabets up to the level",
				"∀i:num. "+
					"    («inputSite»(i) = conv_depth(g, s) ⇔ «site»(i) = conv_depth(g, s)) ∧ "+
					"    («inputSite»(i) = conv_depth(g, s) ⇒ "+
					"        «inputAlphabet»(l, i) = number_labels(l) ∧ «attachedAlphabet»(L, i) = number_labels(L))",
				Derive(func(a *Argument) {
					a.Fix()
					a.Do(Simp(Fwd(ConvDepthDef)))
					outputIndex := a.Have(
						"Every output query reads an active line",
						"rem(div(i - conv_leg_count(k, s), 3), s) < s",
						ByArith(active, At(nat_div_mod.Division, a.Term("div(i - conv_leg_count(k, s), 3)"), s)))
					outputSeparate := a.Have(
						"The power leg of an output query misses the guard",
						"depth_site(&(rem(div(i - conv_leg_count(k, s), 3), s) + 1) * g) ≠ depth_site(&(s + 1) * g)",
						ByArith(At(depths[1], a.Term("rem(div(i - conv_leg_count(k, s), 3), s)"), s), outputIndex))
					seedIndex := a.Have(
						"Every auxiliary query reads an active line",
						"rem(div(i - «auxiliaryStart», 3), s) < s",
						ByArith(active, At(nat_div_mod.Division, a.Term("div(i - «auxiliaryStart», 3)"), s)))
					seedSeparate := a.Have(
						"The power leg of an auxiliary query misses the guard",
						"depth_site(&(rem(div(i - «auxiliaryStart», 3), s) + 1) * g) ≠ depth_site(&(s + 1) * g)",
						ByArith(At(depths[1], a.Term("rem(div(i - «auxiliaryStart», 3), s)"), s), seedIndex))
					afterTaps := a.Unless(
						a.Term("i < 2 * k"),
						"A tap lies at the origin",
						Given(func(a *Argument, tap Fact) {
							a.Do(ByArith(tap, outputSeparate, seedSeparate, At(depths[0], s)))
						}))
					afterInputs := a.Unless(
						a.Term("i < conv_leg_count(k, s)"),
						"A leg of an input query lies at the depth of its line or at the origin",
						Given(func(a *Argument, inputQuery Fact) {
							a.Cases(a.Term("rem(i - 2 * k, 3) = 1"))
							a.When(
								"The power leg may reach the guard",
								func(a *Argument, powerLeg Fact) {
									a.Do(ByArith(afterTaps, inputQuery, powerLeg, At(depths[0], s)))
								})
							a.Otherwise(
								"The other legs lie at the origin",
								func(a *Argument, otherLeg Fact) {
									a.Do(ByArith(afterTaps, inputQuery, otherLeg, At(depths[0], s)))
								})
						}))
					afterOutputs := a.Unless(
						a.Term("i < «auxiliaryStart»"),
						"A leg of an output query lies at an active depth or at the origin",
						Given(func(a *Argument, outputQuery Fact) {
							a.Cases(a.Term("rem(i - conv_leg_count(k, s), 3) = 1"))
							a.When(
								"The power leg lies at an active depth",
								func(a *Argument, powerLeg Fact) {
									a.Do(By(
										afterTaps,
										afterInputs,
										outputQuery,
										powerLeg,
										outputSeparate,
										seedSeparate,
										At(depths[0], s)))
								})
							a.Otherwise(
								"The other legs lie at the origin",
								func(a *Argument, otherLeg Fact) {
									a.Do(By(
										afterTaps,
										afterInputs,
										outputQuery,
										otherLeg,
										outputSeparate,
										seedSeparate,
										At(depths[0], s)))
								})
						}))
					afterSeeds := a.Unless(
						a.Term("i < «auxiliaryStart» + 3 * (2 * k * s)"),
						"A leg of an auxiliary query lies at an active depth or at the origin",
						Given(func(a *Argument, seedQuery Fact) {
							a.Cases(a.Term("rem(i - «auxiliaryStart», 3) = 1"))
							a.When(
								"The power leg lies at an active depth",
								func(a *Argument, powerLeg Fact) {
									a.Do(By(
										afterTaps,
										afterInputs,
										afterOutputs,
										seedQuery,
										powerLeg,
										outputSeparate,
										seedSeparate,
										At(depths[0], s)))
								})
							a.Otherwise(
								"The other legs lie at the origin",
								func(a *Argument, otherLeg Fact) {
									a.Do(By(
										afterTaps,
										afterInputs,
										afterOutputs,
										seedQuery,
										otherLeg,
										outputSeparate,
										seedSeparate,
										At(depths[0], s)))
								})
						}))
					a.Show(
						"Beyond the lists every leg lies at the origin",
						By(afterTaps, afterInputs, afterOutputs, afterSeeds, outputSeparate, seedSeparate, depths[0]))
				}))
			labels := a.Have(
				"Raising the level keeps every number label",
				"number_labels(l) ⊆ number_labels(L)",
				Derive(func(a *Argument) {
					bound := a.Have(
						"Every index below the old level is below the new one",
						"∀a:num. a < l ⇒ a < L",
						ByArith(level))
					a.Do(BySets(bound, At(site_tensor.NumberLabelsDef, l), At(site_tensor.NumberLabelsDef, L)))
				}))
			coordinates := a.Have(
				"The indexed families of labels at the guard embed",
				"indexed_functions({i:num | «inputSite»(i) = conv_depth(g, s)}, "+
					"    λj:num. λi:num. 0, "+
					"    «inputAlphabet»(l)) ⊆ "+
					"indexed_functions({i:num | «site»(i) = conv_depth(g, s)}, "+
					"    λj:num. λi:num. 0, "+
					"    «attachedAlphabet»(L))",
				Derive(func(a *Argument) {
					pointwise := a.Have(
						"The two leg sets agree and each alphabet grows",
						"∀i:num. "+
							"    («inputSite»(i) = conv_depth(g, s) ⇔ «site»(i) = conv_depth(g, s)) ∧ "+
							"    («inputSite»(i) = conv_depth(g, s) ⇒ «inputAlphabet»(l, i) ⊆ «attachedAlphabet»(L, i))",
						By(slots, labels))
					monotone := a.Have(
						"Growing each alphabet grows the indexed family",
						Statement{
							Binders:    "∀I J:set(num). ∀X Y:(num → set(num → num)).",
							Hypotheses: []string{"∀i:num. (i ∈ I ⇔ i ∈ J) ∧ (i ∈ I ⇒ X(i) ⊆ Y(i))"},
							Conclusion: "indexed_functions(I, λj:num. λi:num. 0, X) ⊆ " +
								"indexed_functions(J, λj:num. λi:num. 0, Y)",
						},
						Derive(func(a *Argument) {
							a.Fix()
							a.Fix()
							a.Fix()
							a.Fix()
							family := a.Assume()
							a.Do(BySets(
								family,
								At(indexed_functions.IndexedFunctionsDef, a.Term("I"), a.Term("λj:num. λi:num. 0"), a.Term("X")),
								At(indexed_functions.IndexedFunctionsDef, a.Term("J"), a.Term("λj:num. λi:num. 0"), a.Term("Y"))))
						}))
					a.Do(BySets(
						At(
							monotone,
							a.Term("{i:num | «inputSite»(i) = conv_depth(g, s)}"),
							a.Term("{i:num | «site»(i) = conv_depth(g, s)}"),
							a.Term("«inputAlphabet»(l)"),
							a.Term("«attachedAlphabet»(L)")),
						pointwise))
				}))
			pack := a.Have(
				"Packing preserves inclusion",
				Statement{
					Binders:    "∀X Y:set(num → num → num).",
					Hypotheses: []string{"X ⊆ Y"},
					Conclusion: "{label_pack(y) | y:num → num → num | y ∈ X} ⊆ " +
						"{label_pack(y) | y:num → num → num | y ∈ Y}",
				},
				Derive(func(a *Argument) {
					a.Fix()
					a.Fix()
					subset := a.Assume()
					a.Do(BySets(subset))
				}))
			a.Show(
				"Pack the embedded families",
				By(
					At(
						pack,
						a.Term(
							"indexed_functions({i:num | «inputSite»(i) = conv_depth(g, s)}, "+
								"    λj:num. λi:num. 0, "+
								"    «inputAlphabet»(l))"),
						a.Term(
							"indexed_functions({i:num | «site»(i) = conv_depth(g, s)}, "+
								"    λj:num. λi:num. 0, "+
								"    «attachedAlphabet»(L))")),
					coordinates))
		})
		return ctx.Theorem(headline, func(
			a *Argument,
			S *Expr[WindowSystem[D]],
			z *Expr[D],
			U, W *Arrow[Nat, Fun[D, blockScalar]],
			I1, I2 *Expr[Prod[Real, Real]],
			k, s, m, b *Expr[Nat],
			h, g, ρ, r *Expr[Real],
			B, l *Expr[Nat],
			ι *Arrow[Fun[Nat, Real], Nat],
			A *Expr[Set[Fun[Nat, Real]]],
			V, H *Expr[ConeContext[blockScalar]],
			γ *Arrow[Fun[Nat, Real], blockScalar],
			L *Expr[Nat],
			Yz, Xz *Arrow[Fun[Nat, Nat], SiteTensor[blockScalar, Fun[Nat, Real]]],
			originPart *Arrow[Fun[Nat, Nat], Fun[Fun[Nat, Nat], blockScalar]],
			Fa, Fz, Fx *Arrow[Fun[Nat, Nat], Fun[Fun[Nat, Nat], Fun[Fun[Nat, Nat], Fun[Nat, blockScalar]]]],
			Fc *Arrow[Nat, Fun[Fun[Nat, Nat], Fun[Fun[Fun[Nat, Real], Fun[Nat, Nat]], Fun[Nat, blockScalar]]]],
			Dg *Arrow[Nat, Fun[Fun[Nat, Nat], SiteTensor[blockScalar, Fun[Nat, Real]]]],
			positive, active, spacing, level, block, levels, index Fact,
			inputsDef, attachedDef, sitesDef, ratioDef Fact,
			finiteSites, inputsOn, attachedOn Fact,
			augmentedDef, correctedDef, originDef, retainedDef, outputDef, scaledDef, factorDef, stageDef Fact,
		) {
			F := a.TermAs[FieldOps[blockScalar]]("window_field(S, z)")
			ν := a.TermAs[Fun[blockScalar, Real]]("window_valuation(S, z)")
			blockData := a.Conjuncts(
				a.Unfolded(block, WindowBlockOnDef),
				"The price is a tensor functional",
				"The residue ring is a window ring",
				"The residue group is finite",
				"The residue group is abelian",
				"The lifts carry the letters into the field")
			valuation := a.Have(
				"The functional supplies an ultrametric log-absolute value",
				"ultrametric_log_abs(window_field(S, z), window_valuation(S, z))",
				By(Read(tensor_functional.TensorFunctionalValuation, blockData[0])))
			scalarField := a.Have(
				"Work over the local field",
				"field_on(window_field(S, z))",
				By(Read(ultrametric_log_abs.LogAbsField, valuation)))
			unit := a.Have(
				"The unit has nonpositive valuation",
				"window_valuation(S, z)(window_field(S, z).one) ≤ &0",
				ByArith(Read(ultrametric_log_abs.LogAbsOne, valuation)))
			guardLabelsAtLevel := a.Simplified(GroupPremises(
				spacing,
				active,
				level,
				At(guardLabels, k, s, l, L, g, a.Term("{number_label(a) | a:num | a ∈ S.ring(z).carrier}"))))
			intermediate := a.Have(
				"Every stage tensor has the stage format",
				Statement{
					Binders:    "∀u:num. ∀x:(num → num).",
					Hypotheses: []string{"x ∈ cone_assignments(V)"},
					Conclusion: "site_tensor_on(field_ring(window_field(S, z)), A, Dg(u, x)) ∧ " +
						"Dg(u, x).labels = «stageLabels»(u, x) ∧ " +
						"(∀y:((num → real) → num → num). " +
						"    y ∈ indexed_functions(A, λv:(num → real). λi:num. 0, Dg(u, x).labels) ⇒ " +
						"    Dg(u, x).coeff(y) = «stageCoeff»(u, x, y)) ∧ " +
						"(∀y:((num → real) → num → num). " +
						"    originPart(x, y(depth_site(&0))) ∈ window_field(S, z).carrier ∧ " +
						"    (∀j:num. j < s + 1 ⇒ Fc(u, x, y, j) ∈ window_field(S, z).carrier))",
				},
				Derive(func(a *Argument) {
					stage := a.FixAs[Nat]("u")
					word := a.FixAs[Fun[Nat, Nat]]("x")
					onInput := a.Assume()
					format := a.Simplified(GroupPremises(
						positive,
						active,
						block,
						levels,
						index,
						inputsDef,
						attachedDef,
						sitesDef,
						ratioDef,
						finiteSites,
						inputsOn,
						attachedOn,
						augmentedDef,
						correctedDef,
						originDef,
						retainedDef,
						outputDef,
						scaledDef,
						factorDef,
						stageDef,
						onInput,
						At(
							StageFormat,
							S,
							z,
							U,
							W,
							I1,
							I2,
							k,
							s,
							m,
							b,
							h,
							g,
							ρ,
							r,
							B,
							l,
							ι,
							A,
							V,
							H,
							γ,
							L,
							Yz,
							Xz,
							originPart,
							Fa,
							Fz,
							Fx,
							Fc,
							Dg,
							stage,
							word)))
					a.Do(By(format))
				}))
			labelsOf := a.Have(
				"The corrected and the attached tensors carry the labels of the truncated terms",
				"∀x:(num → num). "+
					"    Xz(x).labels = "+
					"    cone_term(window_field(S, z), cone_truncate(window_field(S, z), l, V), x).labels ∧ "+
					"    Yz(x).labels = "+
					"    cone_term(window_field(S, z), cone_truncate(window_field(S, z), L, H), x).labels",
				Derive(func(a *Argument) {
					a.Fix()
					a.Do(correctedDef.Rw())
					a.Do(augmentedDef.Rw())
					a.Do(Simp(Fwd(site_tensor.SiteLabelsDef)))
					a.Do(Basic())
				}))
			guard := a.Have(
				"At the depth of the guard the corrected labels are among the attached labels",
				"∀e:(num → num). Xz(e).labels(conv_depth(g, s)) ⊆ Yz(e).labels(conv_depth(g, s))",
				Derive(func(a *Argument) {
					word := a.FixAs[Fun[Nat, Nat]]("e")
					tensors := a.Conjuncts(
						a.Simplified(GroupPremises(
							blockData[2], At(StageTensors, S, z, U, W, I1, I2, k, s, g, l, L, s, word))),
						"The input labels at the guard are the packed words on the power legs of its queries",
						"The attached labels at the guard are the packed words on the legs at its depth")
					labels := a.Conjuncts(
						At(labelsOf, word),
						"The corrected labels are those of the truncated input term",
						"The attached labels are those of the truncated attached term")
					a.Do(labels[0].Rw())
					a.Do(labels[1].Rw())
					a.Do(inputsDef.Rw())
					a.Do(attachedDef.Rw())
					a.Do(tensors[0].Rw())
					a.Do(tensors[1].Rw())
					a.Do(By(guardLabelsAtLevel))
				}))
			common := a.Have(
				"Two assignments give the same corrected and the same attached labels",
				Statement{
					Binders:    "∀d e:(num → num).",
					Hypotheses: []string{"d ∈ cone_assignments(V)", "e ∈ cone_assignments(V)"},
					Conclusion: "Xz(d).labels = Xz(e).labels ∧ Yz(d).labels = Yz(e).labels",
				},
				Derive(func(a *Argument) {
					sameVariables := a.Simplified(At(
						QueryVariables,
						S,
						z,
						U,
						W,
						I1,
						I2,
						k,
						s,
						g,
						a.Term("0"),
						l,
						a.Term("λa:num. λb:num. 0")))
					variables := a.Have(
						"The input and the attached list have the same variables",
						"cone_same_variables(V, H)",
						By(Normalized, inputsDef, attachedDef, sameVariables))
					a.Fix()
					a.Fix()
					pair := a.Assume()
					assignments := a.Have(
						"Both lists have the same assignments",
						"cone_assignments(H) = cone_assignments(V)",
						By(variables, cone_context.ConeSameVariablesDef, At(cone_value.ConeSameVariables, V, H)))
					lifted := a.Have(
						"Both assignments are assignments of the attached list",
						"d ∈ cone_assignments(H) ∧ e ∈ cone_assignments(H)",
						By(Normalized, assignments, pair))
					inputLabels := a.Have(
						"The input bodies of the two assignments have the same labels",
						"V.body(d).labels = V.body(e).labels",
						By(inputsOn, lifted, pair, At(cone_context.ConeContextOn, F, ν, V)))
					inputTruncated := a.Have(
						"Truncating the input bodies preserves the agreement",
						"cone_truncate(window_field(S, z), l, V).body(d).labels = "+
							"cone_truncate(window_field(S, z), l, V).body(e).labels",
						Derive(func(a *Argument) {
							a.Do(Simp(
								Fwd(cone_context.ConeTruncateFields),
								Fwd(tensor_family.SiteTruncateDef),
								Fwd(inputLabels)))
							a.Do(Basic())
						}))
					inputTerms := a.Have(
						"Grouping the input bodies at their sites preserves the agreement",
						"cone_term(window_field(S, z), cone_truncate(window_field(S, z), l, V), d).labels = "+
							"cone_term(window_field(S, z), cone_truncate(window_field(S, z), l, V), e).labels",
						By(
							inputTruncated,
							cone_context.ConeTermDef,
							At(
								index_placement.GroupSameLabels,
								a.Term("field_ring(window_field(S, z))"),
								a.Term("cone_truncate(window_field(S, z), l, V).body(d)"),
								a.Term("cone_truncate(window_field(S, z), l, V).body(e)"),
								a.Term("cone_truncate(window_field(S, z), l, V).site"))))
					attachedLabels := a.Have(
						"The attached bodies of the two assignments have the same labels",
						"H.body(d).labels = H.body(e).labels",
						By(attachedOn, lifted, pair, At(cone_context.ConeContextOn, F, ν, H)))
					attachedTruncated := a.Have(
						"Truncating the attached bodies at the enlarged level preserves the agreement",
						"cone_truncate(window_field(S, z), L, H).body(d).labels = "+
							"cone_truncate(window_field(S, z), L, H).body(e).labels",
						Derive(func(a *Argument) {
							a.Do(Simp(
								Fwd(cone_context.ConeTruncateFields),
								Fwd(tensor_family.SiteTruncateDef),
								Fwd(attachedLabels)))
							a.Do(Basic())
						}))
					attachedTerms := a.Have(
						"Grouping the attached bodies at their sites preserves the agreement",
						"cone_term(window_field(S, z), cone_truncate(window_field(S, z), L, H), d).labels = "+
							"cone_term(window_field(S, z), cone_truncate(window_field(S, z), L, H), e).labels",
						By(
							attachedTruncated,
							cone_context.ConeTermDef,
							At(
								index_placement.GroupSameLabels,
								a.Term("field_ring(window_field(S, z))"),
								a.Term("cone_truncate(window_field(S, z), L, H).body(d)"),
								a.Term("cone_truncate(window_field(S, z), L, H).body(e)"),
								a.Term("cone_truncate(window_field(S, z), L, H).site"))))
					a.Show(
						"Read both agreements through the labels of the truncated terms",
						By(At(labelsOf, a.Term("d")), At(labelsOf, a.Term("e")), attachedTerms, inputTerms))
				}))
			typed := a.Have(
				"Both stage tensors are tensors on the sites of the block",
				Statement{
					Binders:    "∀e:(num → num).",
					Hypotheses: []string{"e ∈ cone_assignments(V)"},
					Conclusion: "site_tensor_on(field_ring(window_field(S, z)), A, Dg(suc(s), e)) ∧ " +
						"site_tensor_on(field_ring(window_field(S, z)), A, Dg(s, e))",
				},
				By(At(intermediate, a.Term("suc(s)")), At(intermediate, s)))
			uniform := a.Have(
				"The labels of either stage tensor do not depend on the assignment",
				Statement{
					Binders:    "∀d e:(num → num).",
					Hypotheses: []string{"d ∈ cone_assignments(V)", "e ∈ cone_assignments(V)"},
					Conclusion: "Dg(suc(s), d).labels = Dg(suc(s), e).labels ∧ Dg(s, d).labels = Dg(s, e).labels",
				},
				Derive(func(a *Argument) {
					a.Fix()
					a.Fix()
					comparable := a.Assume()
					base := a.Conjuncts(
						a.Have(
							"The corrected and the attached labels agree between the assignments",
							"Xz(d).labels = Xz(e).labels ∧ Yz(d).labels = Yz(e).labels",
							By(common, comparable)),
						"The corrected labels agree",
						"The attached labels agree")
					after := a.Have(
						"Read the labels of both tensors after the guard",
						"Dg(suc(s), d).labels = «stageLabels»(suc(s), d) ∧ Dg(suc(s), e).labels = «stageLabels»(suc(s), e)",
						By(
							comparable,
							At(intermediate, a.Term("suc(s)"), a.Term("d")),
							At(intermediate, a.Term("suc(s)"), a.Term("e"))))
					before := a.Have(
						"Read the labels of both tensors before the guard",
						"Dg(s, d).labels = «stageLabels»(s, d) ∧ Dg(s, e).labels = «stageLabels»(s, e)",
						By(comparable, At(intermediate, s, a.Term("d")), At(intermediate, s, a.Term("e"))))
					afterSame := a.Have(
						"The stage labels after the guard agree",
						"«stageLabels»(suc(s), d) = «stageLabels»(suc(s), e)",
						Derive(func(a *Argument) {
							a.Do(base[0].Rw())
							a.Do(base[1].Rw())
							a.Do(Basic())
						}))
					beforeSame := a.Have(
						"The stage labels before the guard agree",
						"«stageLabels»(s, d) = «stageLabels»(s, e)",
						Derive(func(a *Argument) {
							a.Do(base[0].Rw())
							a.Do(base[1].Rw())
							a.Do(Basic())
						}))
					a.Do(By(beforeSame, afterSame, before, after))
				}))
			restriction := a.Have(
				"Switching the guard on cuts the stage tensor",
				"∀e:(num → num). e ∈ cone_assignments(V) ⇒ site_cut(Dg(suc(s), e), Dg(s, e))",
				Derive(func(a *Argument) {
					a.Fix()
					assignment := a.Assume()
					later := a.Have(
						"Read the later tensor, its labels and its coefficient",
						"site_tensor_on(field_ring(window_field(S, z)), A, Dg(suc(s), e)) ∧ "+
							"Dg(suc(s), e).labels = «stageLabels»(suc(s), e) ∧ "+
							"(∀y:((num → real) → num → num). "+
							"    y ∈ indexed_functions(A, λv:(num → real). λi:num. 0, Dg(suc(s), e).labels) ⇒ "+
							"    Dg(suc(s), e).coeff(y) = «stageCoeff»(suc(s), e, y))",
						By(assignment, At(intermediate, a.Term("suc(s)"), a.Term("e"))))
					earlier := a.Have(
						"Read the earlier tensor, its labels and its coefficient",
						"site_tensor_on(field_ring(window_field(S, z)), A, Dg(s, e)) ∧ "+
							"Dg(s, e).labels = «stageLabels»(s, e) ∧ "+
							"(∀y:((num → real) → num → num). "+
							"    y ∈ indexed_functions(A, λv:(num → real). λi:num. 0, Dg(s, e).labels) ⇒ "+
							"    Dg(s, e).coeff(y) = «stageCoeff»(s, e, y))",
						By(assignment, At(intermediate, s, a.Term("e"))))
					sitewise := a.Have(
						"At every site the later labels are among the earlier ones",
						"∀v:(num → real). Dg(suc(s), e).labels(v) ⊆ Dg(s, e).labels(v)",
						Derive(func(a *Argument) {
							site := a.FixAs[Fun[Nat, Real]]("v")
							indices := a.Have(
								"A successor adds exactly its last index",
								"∀j:num. j < suc(s) ⇔ j = s ∨ j < s",
								ByArith())
							activeStep := a.Have(
								"The active sites after the guard are those before it and the depth of the guard",
								"∀u:(num → real). u ∈ conv_active(suc(s), g) ⇔ u = conv_depth(g, s) ∨ u ∈ conv_active(s, g)",
								Derive(func(a *Argument) {
									a.Fix()
									a.Do(Simp(Fwd(ConvActiveDef)))
									a.Do(BySets(indices))
								}))
							locations := a.Have(
								"The later mask adds exactly the depth of the guard",
								"v = depth_site(&0) ∨ v ∈ conv_active(suc(s), g) ⇔ "+
									"v = depth_site(&0) ∨ v ∈ conv_active(s, g) ∨ v = conv_depth(g, s)",
								By(Normalized, At(activeStep, site)))
							labels := a.Have(
								"Read both label sets at this site",
								"Dg(suc(s), e).labels(v) = «stageLabels»(suc(s), e, v) ∧ "+
									"Dg(s, e).labels(v) = «stageLabels»(s, e, v)",
								By(earlier, later))
							reflexiveLabels := a.Have(
								"Each label set contains itself",
								"Dg(s, e).labels(v) ⊆ Dg(s, e).labels(v)",
								BySets())
							a.Cases(a.Term("v = depth_site(&0) ∨ v ∈ conv_active(s, g)"))
							a.When(
								"At a site of the earlier mask both stages read the corrected labels",
								func(a *Argument, inMask Fact) {
									a.Do(By(locations, reflexiveLabels, labels, inMask))
								})
							a.Otherwise(
								"Outside the earlier mask the site is the guard or reads the attached labels at both stages",
								func(a *Argument, offMask Fact) {
									a.Cases(a.Term("v = depth_site(&0) ∨ v ∈ conv_active(suc(s), g)"))
									a.When(
										"A site the later mask reaches is the depth of the guard",
										func(a *Argument, inLaterMask Fact) {
											guardSite := a.Have(
												"The site is the depth of the guard",
												"v = conv_depth(g, s)",
												By(offMask, locations, inLaterMask))
											changed := a.Have(
												"The guard switches from the attached to the corrected labels",
												"Dg(suc(s), e).labels(v) = Xz(e).labels(v) ∧ Dg(s, e).labels(v) = Yz(e).labels(v)",
												By(offMask, inLaterMask, labels))
											retained := a.Have(
												"The corrected labels at the guard are among the attached ones",
												"Xz(e).labels(v) ⊆ Yz(e).labels(v)",
												By(Normalized, guardSite, At(guard, a.Term("e"))))
											a.Do(By(Normalized, retained, changed))
										})
									a.Otherwise(
										"Neither mask reaches this site",
										func(a *Argument, offLaterMask Fact) {
											outside := a.Have(
												"Both stages read the attached labels here",
												"Dg(suc(s), e).labels(v) = Yz(e).labels(v) ∧ Dg(s, e).labels(v) = Yz(e).labels(v)",
												By(offMask, offLaterMask, labels))
											a.Do(By(Normalized, outside, reflexiveLabels))
										})
								})
						}))
					sameValue := a.Have(
						"On a word of the later labels the two coefficients agree",
						Statement{
							Binders:    "∀y:((num → real) → num → num).",
							Hypotheses: []string{"∀v:(num → real). y(v) ∈ Dg(suc(s), e).labels(v)"},
							Conclusion: "Dg(suc(s), e).coeff(y) = Dg(s, e).coeff(y)",
						},
						Derive(func(a *Argument) {
							a.Fix()
							accepted := a.Assume()
							allowed := a.Have(
								"Every letter of the word is an earlier label",
								"∀v:(num → real). y(v) ∈ Dg(s, e).labels(v)",
								BySets(accepted, sitewise))
							afterDomain := a.Have(
								"The word is a word of the later labels",
								"y ∈ indexed_functions(A, λv:(num → real). λi:num. 0, Dg(suc(s), e).labels)",
								Derive(func(a *Argument) {
									trivialLater := a.Have(
										"The later labels are trivial off the sites",
										"∀v:(num → real). v ∉ A ⇒ Dg(suc(s), e).labels(v) = {λk:num. 0}",
										By(
											later,
											At(
												site_tensor.SiteTensorOnDef,
												a.Term("field_ring(window_field(S, z))"),
												A,
												a.Term("Dg(suc(s), e)"))))
									laterZero := a.Have(
										"So the word vanishes off the sites",
										"∀v:(num → real). v ∉ A ⇒ y(v) = λi:num. 0",
										BySets(accepted, trivialLater))
									a.Do(BySets(
										accepted,
										laterZero,
										At(
											indexed_functions.IndexedFunctionsDef,
											A,
											a.Term("λv:(num → real). λi:num. 0"),
											a.Term("Dg(suc(s), e).labels"))))
								}))
							beforeDomain := a.Have(
								"The word is a word of the earlier labels",
								"y ∈ indexed_functions(A, λv:(num → real). λi:num. 0, Dg(s, e).labels)",
								Derive(func(a *Argument) {
									trivialEarlier := a.Have(
										"The earlier labels are trivial off the sites",
										"∀v:(num → real). v ∉ A ⇒ Dg(s, e).labels(v) = {λk:num. 0}",
										By(
											earlier,
											At(
												site_tensor.SiteTensorOnDef,
												a.Term("field_ring(window_field(S, z))"),
												A,
												a.Term("Dg(s, e)"))))
									earlierZero := a.Have(
										"So the word vanishes off the sites",
										"∀v:(num → real). v ∉ A ⇒ y(v) = λi:num. 0",
										BySets(allowed, trivialEarlier))
									a.Do(BySets(
										allowed,
										earlierZero,
										At(
											indexed_functions.IndexedFunctionsDef,
											A,
											a.Term("λv:(num → real). λi:num. 0"),
											a.Term("Dg(s, e).labels"))))
								}))
							sameFactors := a.Have(
								"Switching the guard on leaves every line factor unchanged",
								"(λj:num. Fc(suc(s), e, y, j)) = λj:num. Fc(s, e, y, j)",
								Derive(func(a *Argument) {
									a.Do(Funext())
									a.Fix()
									a.Fix()
									sameFactor := a.Have(
										"The factor of a fixed line is the same at both stages",
										"Fc(suc(s), e, y, j) = Fc(s, e, y, j)",
										Derive(func(a *Argument) {
											a.Cases(a.Term("j < s"))
											a.When(
												"An active line keeps its factor",
												func(a *Argument, onLine Fact) {
													a.Do(ByArith(onLine, factorDef))
												})
											a.Otherwise(
												"The guard line keeps the retained input factor",
												func(a *Argument, onGuard Fact) {
													a.Do(ByArith(onGuard, factorDef))
												})
										}))
									a.Do(By(Normalized, sameFactor))
								}))
							a.Do(By(sameFactors, beforeDomain, afterDomain, earlier, later))
						}))
					a.Do(By(
						sitewise,
						sameValue,
						At(site_tensor.SiteCutDef, a.Term("Dg(suc(s), e)"), a.Term("Dg(s, e)"))))
				}))
			a.Show(
				"The sublabel family of the two stages is a simultaneous restriction",
				By(
					scalarField,
					common,
					uniform,
					restriction,
					typed,
					unit,
					At(
						simultaneous_restriction.SimultaneousRestrictionSublabelsFamily,
						F,
						ν,
						A,
						a.Term("cone_assignments(V)"),
						a.Term("Dg(suc(s))"),
						a.Term("Dg(s)"))))
		})
	}),
})}
