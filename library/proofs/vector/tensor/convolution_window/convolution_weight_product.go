package convolution_window

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/ultrametric_log_abs"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/iterate/nat/nat_sum"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_div_mod"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_copies"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_value"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/index_placement"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/simultaneous_restriction"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_family"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_functional"
	"github.com/euc-ai/xugo/library/registry"
)

// WeightProduct — the weighted truncated terms of the (t + 1)st
// power of the input list restrict simultaneously to the products of the
// weighted terms of the tth power and of the last copy, the weight of a word
// being the product over the active sites of the ratio γ to the power of the
// summed gains of the copies: the gain of the last copy is read off its own
// middle legs, the exponents add across the two factors, and a weight that
// factors through the juxtaposition regroups with the product.
var WeightProduct = weightProductThm{family.Add(registry.ProofEntry{
	Name: "WeightProduct",
	Key:  "prop_e7aa7582c0000dfc",
	Build: family.Sections(Statement{
		Binders: "∀S:window_system(D). " +
			"∀z:D. " +
			"∀A:set(num → real). " +
			"∀r:real. " +
			"∀U:(num → D → rational_function(complex)). " +
			"∀I₁ I₂:prod(real, real). " +
			"∀k s B l:num. " +
			"∀g:real. " +
			"∀ι:((num → real) → num). " +
			"∀J:set(num → real). " +
			"∀V:cone_context(rational_function(complex)). " +
			"∀γ:((num → real) → rational_function(complex)). " +
			"∀t:num.",
		Hypotheses: []string{
			"tensor_functional(window_field(S, z), window_valuation(S, z), window_price(S, z))",
			"finite(A)",
			"cone_context_on(window_field(S, z), window_valuation(S, z), V)",
			"cone_sites(V, r) ⊆ A",
			"V = conv_inputs(S, z, U, I₁, I₂, k, s, g)",
			"J = conv_active(s, g)",
			"J ⊆ A",
			"∀j:num. j < s ⇒ ι(conv_depth(g, j)) = j",
			"∀v:(num → real). v ∈ J ⇒ γ(v) ∈ window_field(S, z).carrier",
		},
		Conclusion: "simultaneous_restriction(window_field(S, z), " +
			"    window_valuation(S, z), " +
			"    A, " +
			"    cone_assignments(cone_copies(window_field(S, z), V, suc(t))), " +
			"    λe:(num → num). " +
			"        «scaled»(cone_term(window_field(S, z), " +
			"                cone_truncate(window_field(S, z), " +
			"                    l, " +
			"                    cone_copies(window_field(S, z), V, suc(t))), " +
			"                e), " +
			"            «weight»(suc(t))), " +
			"    λe:(num → num). " +
			"        site_product(field_ring(window_field(S, z)), " +
			"            «scaled»(cone_term(window_field(S, z), " +
			"                    cone_truncate(window_field(S, z), " +
			"                        l, " +
			"                        cone_copies(window_field(S, z), V, t)), " +
			"                    λi:num. COND(i < cone_copies(window_field(S, z), V, t).arity, e(i), 0)), " +
			"                «weight»(t)), " +
			"            «scaled»(cone_term(window_field(S, z), " +
			"                    cone_truncate(window_field(S, z), l, V), " +
			"                    λi:num. e(cone_copies(window_field(S, z), V, t).arity + i)), " +
			"                λy:((num → real) → num → num). " +
			"                    module_sum(window_field(S, z).mul, " +
			"                        window_field(S, z).one, " +
			"                        J, " +
			"                        λv:(num → real). " +
			"                            monoid_pow(window_field(S, z).mul, " +
			"                                window_field(S, z).one, " +
			"                                γ(v), " +
			"                                conv_gain(k, " +
			"                                    B, " +
			"                                    λi:num. y(v, num_pair(conv_leg(k, s, i, ι(v)) + 1, 0))))))))",
		Abbrev: Abbrev{
			{Name: "scaled", Text: "λT:site_tensor(rational_function(complex), num → real). " +
				"λw:(((num → real) → num → num) → rational_function(complex)). " +
				"    site_tensor_of(T.labels, " +
				"        λy:((num → real) → num → num). window_field(S, z).mul(w(y), T.coeff(y)))"},
			{Name: "weight", Text: "λn:num. λy:((num → real) → num → num). " +
				"    module_sum(window_field(S, z).mul, " +
				"        window_field(S, z).one, " +
				"        J, " +
				"        λv:(num → real). " +
				"            monoid_pow(window_field(S, z).mul, " +
				"                window_field(S, z).one, " +
				"                γ(v), " +
				"                Σ_{c<n} conv_gain(k, B, λi:num. y(v, num_pair(c * conv_leg_count(k, s) + conv_leg(k, s, i, ι(v)) + 1, 0)))))"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		factorWeights := ctx.Lemma(Statement{
			Binders: "∀K:field_ops(rational_function(complex)). " +
				"∀J:set(num → real). " +
				"∀γ:((num → real) → rational_function(complex)). " +
				"∀k B t:num.",
			Hypotheses: []string{"field_on(K)", "finite(J)", "∀v:(num → real). v ∈ J ⇒ γ(v) ∈ K.carrier"},
			Conclusion: "(∀P:((num → real) → num → num → num). " +
				"    module_sum(K.mul, " +
				"        K.one, " +
				"        J, " +
				"        λv:(num → real). " +
				"            monoid_pow(K.mul, " +
				"                K.one, " +
				"                γ(v), " +
				"                (Σ_{c<t} (nat_min(Σ_{i<k} P(v, c, i), Σ_{i<k} P(v, c, k + i)) - B)))) ∈ " +
				"    K.carrier ∧ " +
				"    module_sum(K.mul, " +
				"        K.one, " +
				"        J, " +
				"        λv:(num → real). " +
				"            monoid_pow(K.mul, " +
				"                K.one, " +
				"                γ(v), " +
				"                (nat_min(Σ_{i<k} P(v, t, i), Σ_{i<k} P(v, t, k + i)) - B))) ∈ " +
				"    K.carrier) ∧ " +
				"(∀P Q:((num → real) → num → num → num). " +
				"    (∀v:(num → real). ∀c i:num. v ∈ J ∧ c < t ∧ i < 2 * k ⇒ P(v, c, i) = Q(v, c, i)) ⇒ " +
				"    module_sum(K.mul, " +
				"        K.one, " +
				"        J, " +
				"        λv:(num → real). " +
				"            monoid_pow(K.mul, " +
				"                K.one, " +
				"                γ(v), " +
				"                (Σ_{c<t} (nat_min(Σ_{i<k} P(v, c, i), Σ_{i<k} P(v, c, k + i)) - B)))) = " +
				"    module_sum(K.mul, " +
				"        K.one, " +
				"        J, " +
				"        λv:(num → real). " +
				"            monoid_pow(K.mul, " +
				"                K.one, " +
				"                γ(v), " +
				"                (Σ_{c<t} (nat_min(Σ_{i<k} Q(v, c, i), Σ_{i<k} Q(v, c, k + i)) - B))))) ∧ " +
				"(∀P Q:((num → real) → num → num → num). " +
				"    (∀v:(num → real). ∀i:num. v ∈ J ∧ i < 2 * k ⇒ P(v, t, i) = Q(v, t, i)) ⇒ " +
				"    module_sum(K.mul, " +
				"        K.one, " +
				"        J, " +
				"        λv:(num → real). " +
				"            monoid_pow(K.mul, " +
				"                K.one, " +
				"                γ(v), " +
				"                (nat_min(Σ_{i<k} P(v, t, i), Σ_{i<k} P(v, t, k + i)) - B))) = " +
				"    module_sum(K.mul, " +
				"        K.one, " +
				"        J, " +
				"        λv:(num → real). " +
				"            monoid_pow(K.mul, " +
				"                K.one, " +
				"                γ(v), " +
				"                (nat_min(Σ_{i<k} Q(v, t, i), Σ_{i<k} Q(v, t, k + i)) - B)))) ∧ " +
				"(∀P:((num → real) → num → num → num). " +
				"    module_sum(K.mul, " +
				"        K.one, " +
				"        J, " +
				"        λv:(num → real). " +
				"            monoid_pow(K.mul, " +
				"                K.one, " +
				"                γ(v), " +
				"                (Σ_{c<suc(t)} (nat_min(Σ_{i<k} P(v, c, i), Σ_{i<k} P(v, c, k + i)) - B)))) = " +
				"    K.mul(module_sum(K.mul, " +
				"            K.one, " +
				"            J, " +
				"            λv:(num → real). " +
				"                monoid_pow(K.mul, " +
				"                    K.one, " +
				"                    γ(v), " +
				"                    (Σ_{c<t} (nat_min(Σ_{i<k} P(v, c, i), Σ_{i<k} P(v, c, k + i)) - B)))), " +
				"        module_sum(K.mul, " +
				"            K.one, " +
				"            J, " +
				"            λv:(num → real). " +
				"                monoid_pow(K.mul, " +
				"                    K.one, " +
				"                    γ(v), " +
				"                    (nat_min(Σ_{i<k} P(v, t, i), Σ_{i<k} P(v, t, k + i)) - B)))))",
		}, func(
			a *Argument,
			K *Expr[FieldOps[Set[Prod[Fun[Fun[Nat, Nat], Complex], Fun[Fun[Nat, Nat], Complex]]]]],
			J *Expr[Set[Fun[Nat, Real]]],
			γ *Arrow[Fun[Nat, Real], Set[Prod[Fun[Fun[Nat, Nat], Complex], Fun[Fun[Nat, Nat], Complex]]]],
			k, B, t *Expr[Nat],
			fieldOn, finite, bases Fact,
		) {
			a.Do(SplitConj(Case(
				"Check the two product factors",
				Derive(func(a *Argument) {
					a.Do(SplitConjAll(Case(
						"Both factors take scalar values",
						Derive(func(a *Argument) {
							a.Fix()
							powers := a.Have(
								"Both partial powers lie in the field",
								Statement{
									Binders:    "∀v:(num → real).",
									Hypotheses: []string{"v ∈ J"},
									Conclusion: "monoid_pow(K.mul, " +
										"    K.one, " +
										"    γ(v), " +
										"    (Σ_{c<t} (nat_min(Σ_{i<k} P(v, c, i), Σ_{i<k} P(v, c, k + i)) - B))) ∈ " +
										"K.carrier ∧ " +
										"monoid_pow(K.mul, K.one, γ(v), (nat_min(Σ_{i<k} P(v, t, i), Σ_{i<k} P(v, t, k + i)) - B)) ∈ " +
										"K.carrier",
								},
								Derive(func(a *Argument) {
									a.Fix()
									active := a.Assume()
									a.Do(By(
										At(bases, a.Term("v")),
										active,
										At(
											comm_monoid.PowIn.Read(comm_ring.MulMonoidOn.Read(field.RingOn.Read(fieldOn))),
											a.Term("γ(v)"),
											a.Term("(Σ_{c<t} (nat_min(Σ_{i<k} P(v, c, i), Σ_{i<k} P(v, c, k + i)) - B))")),
										At(
											comm_monoid.PowIn.Read(comm_ring.MulMonoidOn.Read(field.RingOn.Read(fieldOn))),
											a.Term("γ(v)"),
											a.Term("(nat_min(Σ_{i<k} P(v, t, i), Σ_{i<k} P(v, t, k + i)) - B)"))))
								}))
							a.Do(By(
								finite,
								powers,
								At(
									finite_sum.ModuleSumIn.Read(comm_ring.MulMonoidOn.Read(field.RingOn.Read(fieldOn))),
									J,
									a.Term(
										"λv:(num → real). "+
											"    monoid_pow(K.mul, "+
											"        K.one, "+
											"        γ(v), "+
											"        (Σ_{c<t} (nat_min(Σ_{i<k} P(v, c, i), Σ_{i<k} P(v, c, k + i)) - B)))")),
								At(
									finite_sum.ModuleSumIn.Read(comm_ring.MulMonoidOn.Read(field.RingOn.Read(fieldOn))),
									J,
									a.Term(
										"λv:(num → real). "+
											"    monoid_pow(K.mul, K.one, γ(v), (nat_min(Σ_{i<k} P(v, t, i), Σ_{i<k} P(v, t, k + i)) - B))"))))
						})), Case(
						"The first factor depends only on the prefix",
						Derive(func(a *Argument) {
							a.Fix()
							a.Fix()
							agree := a.Assume()
							exponents := a.Have(
								"All preceding exponents agree",
								Statement{
									Binders:    "∀v:(num → real).",
									Hypotheses: []string{"v ∈ J"},
									Conclusion: "(Σ_{c<t} (nat_min(Σ_{i<k} P(v, c, i), Σ_{i<k} P(v, c, k + i)) - B)) = " +
										"(Σ_{c<t} (nat_min(Σ_{i<k} Q(v, c, i), Σ_{i<k} Q(v, c, k + i)) - B))",
								},
								Derive(func(a *Argument) {
									a.Fix()
									active := a.Assume()
									terms := a.Have(
										"Compare the summands one copy at a time",
										Statement{
											Binders:    "∀c:num.",
											Hypotheses: []string{"c ∈ {c:num|c < t}"},
											Conclusion: "(nat_min(Σ_{i<k} P(v, c, i), Σ_{i<k} P(v, c, k + i)) - B) = " +
												"(nat_min(Σ_{i<k} Q(v, c, i), Σ_{i<k} Q(v, c, k + i)) - B)",
										},
										Derive(func(a *Argument) {
											a.Fix()
											copyIndex := a.Assume()
											before := a.Have(
												"The copy precedes the final one",
												"c < t",
												BySets(copyIndex))
											halves := a.Have(
												"The two halves agree at every index",
												"∀i:num. i ∈ {i:num|i < k} ⇒ P(v, c, i) = Q(v, c, i) ∧ P(v, c, k + i) = Q(v, c, k + i)",
												Derive(func(a *Argument) {
													a.Fix()
													index := a.Assume()
													inside := a.Have(
														"The index lies in the first half",
														"i < k",
														BySets(index))
													a.Do(ByArith(
														Normalized,
														active,
														inside,
														before,
														At(agree, a.Term("v"), a.Term("c"), a.Term("i")),
														At(agree, a.Term("v"), a.Term("c"), a.Term("k + i"))))
												}))
											a.Do(By(
												halves,
												At(
													nat_sum.Congruence,
													a.Term("{i:num | i < k}"),
													a.Term("λi:num. P(v, c, i)"),
													a.Term("λi:num. Q(v, c, i)")),
												At(
													nat_sum.Congruence,
													a.Term("{i:num | i < k}"),
													a.Term("λi:num. P(v, c, k + i)"),
													a.Term("λi:num. Q(v, c, k + i)"))))
										}))
									a.Do(By(
										terms,
										At(
											nat_sum.Congruence,
											a.Term("{c:num | c < t}"),
											a.Term("λc:num. (nat_min(Σ_{i<k} P(v, c, i), Σ_{i<k} P(v, c, k + i)) - B)"),
											a.Term("λc:num. (nat_min(Σ_{i<k} Q(v, c, i), Σ_{i<k} Q(v, c, k + i)) - B)"))))
								}))
							a.Do(By(
								exponents,
								At(
									finite_sum.ModuleSumCongruence,
									a.Term("K.mul"),
									a.Term("K.one"),
									J,
									a.Term(
										"λv:(num → real). "+
											"    monoid_pow(K.mul, "+
											"        K.one, "+
											"        γ(v), "+
											"        (Σ_{c<t} (nat_min(Σ_{i<k} P(v, c, i), Σ_{i<k} P(v, c, k + i)) - B)))"),
									a.Term(
										"λv:(num → real). "+
											"    monoid_pow(K.mul, "+
											"        K.one, "+
											"        γ(v), "+
											"        (Σ_{c<t} (nat_min(Σ_{i<k} Q(v, c, i), Σ_{i<k} Q(v, c, k + i)) - B)))"))))
						})), Case(
						"The second factor depends only on the last copy",
						Derive(func(a *Argument) {
							a.Fix()
							a.Fix()
							agree := a.Assume()
							last := a.Have(
								"The last exponents agree",
								Statement{
									Binders:    "∀v:(num → real).",
									Hypotheses: []string{"v ∈ J"},
									Conclusion: "(nat_min(Σ_{i<k} P(v, t, i), Σ_{i<k} P(v, t, k + i)) - B) = " +
										"(nat_min(Σ_{i<k} Q(v, t, i), Σ_{i<k} Q(v, t, k + i)) - B)",
								},
								Derive(func(a *Argument) {
									a.Fix()
									active := a.Assume()
									halves := a.Have(
										"Compare the two halves in the last copy",
										"∀i:num. i ∈ {i:num|i < k} ⇒ P(v, t, i) = Q(v, t, i) ∧ P(v, t, k + i) = Q(v, t, k + i)",
										Derive(func(a *Argument) {
											a.Fix()
											index := a.Assume()
											inside := a.Have(
												"The index lies in the first half",
												"i < k",
												BySets(index))
											a.Do(ByArith(
												Normalized,
												active,
												inside,
												At(agree, a.Term("v"), a.Term("i")),
												At(agree, a.Term("v"), a.Term("k + i"))))
										}))
									a.Do(By(
										halves,
										At(
											nat_sum.Congruence,
											a.Term("{i:num | i < k}"),
											a.Term("λi:num. P(v, t, i)"),
											a.Term("λi:num. Q(v, t, i)")),
										At(
											nat_sum.Congruence,
											a.Term("{i:num | i < k}"),
											a.Term("λi:num. P(v, t, k + i)"),
											a.Term("λi:num. Q(v, t, k + i)"))))
								}))
							a.Do(By(
								last,
								At(
									finite_sum.ModuleSumCongruence,
									a.Term("K.mul"),
									a.Term("K.one"),
									J,
									a.Term(
										"λv:(num → real). "+
											"    monoid_pow(K.mul, K.one, γ(v), (nat_min(Σ_{i<k} P(v, t, i), Σ_{i<k} P(v, t, k + i)) - B))"),
									a.Term(
										"λv:(num → real). "+
											"    monoid_pow(K.mul, K.one, γ(v), (nat_min(Σ_{i<k} Q(v, t, i), Σ_{i<k} Q(v, t, k + i)) - B))"))))
						}))))
				})), Case(
				"Split off the last factor",
				Derive(func(a *Argument) {
					a.Fix()
					powers := a.Have(
						"The successor power is the product of the two powers",
						Statement{
							Binders:    "∀v:(num → real).",
							Hypotheses: []string{"v ∈ J"},
							Conclusion: "monoid_pow(K.mul, " +
								"    K.one, " +
								"    γ(v), " +
								"    (Σ_{c<t} (nat_min(Σ_{i<k} P(v, c, i), Σ_{i<k} P(v, c, k + i)) - B))) ∈ " +
								"K.carrier ∧ " +
								"monoid_pow(K.mul, K.one, γ(v), (nat_min(Σ_{i<k} P(v, t, i), Σ_{i<k} P(v, t, k + i)) - B)) ∈ " +
								"K.carrier ∧ " +
								"monoid_pow(K.mul, " +
								"    K.one, " +
								"    γ(v), " +
								"    (Σ_{c<suc(t)} (nat_min(Σ_{i<k} P(v, c, i), Σ_{i<k} P(v, c, k + i)) - B))) = " +
								"K.mul(monoid_pow(K.mul, " +
								"        K.one, " +
								"        γ(v), " +
								"        (Σ_{c<t} (nat_min(Σ_{i<k} P(v, c, i), Σ_{i<k} P(v, c, k + i)) - B))), " +
								"    monoid_pow(K.mul, K.one, γ(v), (nat_min(Σ_{i<k} P(v, t, i), Σ_{i<k} P(v, t, k + i)) - B)))",
						},
						Derive(func(a *Argument) {
							a.Fix()
							active := a.Assume()
							exponent := a.Have(
								"Split the exponent sum at the final copy",
								"(Σ_{c<suc(t)} (nat_min(Σ_{i<k} P(v, c, i), Σ_{i<k} P(v, c, k + i)) - B)) = "+
									"(Σ_{c<t} (nat_min(Σ_{i<k} P(v, c, i), Σ_{i<k} P(v, c, k + i)) - B)) + "+
									"(nat_min(Σ_{i<k} P(v, t, i), Σ_{i<k} P(v, t, k + i)) - B)",
								By(
									At(
										nat_sum.BelowClauses, a.Term("λc:num. (nat_min(Σ_{i<k} P(v, c, i), Σ_{i<k} P(v, c, k + i)) - B)"))))
							a.Do(By(
								At(bases, a.Term("v")),
								active,
								exponent,
								At(
									comm_monoid.PowIn.Read(comm_ring.MulMonoidOn.Read(field.RingOn.Read(fieldOn))),
									a.Term("γ(v)"),
									a.Term("(Σ_{c<t} (nat_min(Σ_{i<k} P(v, c, i), Σ_{i<k} P(v, c, k + i)) - B))")),
								At(
									comm_monoid.PowIn.Read(comm_ring.MulMonoidOn.Read(field.RingOn.Read(fieldOn))),
									a.Term("γ(v)"),
									a.Term("(nat_min(Σ_{i<k} P(v, t, i), Σ_{i<k} P(v, t, k + i)) - B)")),
								At(
									comm_monoid.PowAddOn.Read(comm_ring.MulMonoidOn.Read(field.RingOn.Read(fieldOn))),
									a.Term("γ(v)"),
									a.Term("(Σ_{c<t} (nat_min(Σ_{i<k} P(v, c, i), Σ_{i<k} P(v, c, k + i)) - B))"),
									a.Term("(nat_min(Σ_{i<k} P(v, t, i), Σ_{i<k} P(v, t, k + i)) - B)"))))
						}))
					a.Do(By(
						finite,
						powers,
						At(
							finite_sum.ModuleSumCongruence,
							a.Term("K.mul"),
							a.Term("K.one"),
							J,
							a.Term(
								"λv:(num → real). "+
									"    monoid_pow(K.mul, "+
									"        K.one, "+
									"        γ(v), "+
									"        (Σ_{c<suc(t)} (nat_min(Σ_{i<k} P(v, c, i), Σ_{i<k} P(v, c, k + i)) - B)))"),
							a.Term(
								"λv:(num → real). "+
									"    K.mul(monoid_pow(K.mul, "+
									"            K.one, "+
									"            γ(v), "+
									"            (Σ_{c<t} (nat_min(Σ_{i<k} P(v, c, i), Σ_{i<k} P(v, c, k + i)) - B))), "+
									"        monoid_pow(K.mul, "+
									"            K.one, "+
									"            γ(v), "+
									"            (nat_min(Σ_{i<k} P(v, t, i), Σ_{i<k} P(v, t, k + i)) - B)))")),
						At(
							finite_sum.ModuleSumAdd.Read(comm_ring.MulMonoidOn.Read(field.RingOn.Read(fieldOn))),
							J,
							a.Term(
								"λv:(num → real). "+
									"    monoid_pow(K.mul, "+
									"        K.one, "+
									"        γ(v), "+
									"        (Σ_{c<t} (nat_min(Σ_{i<k} P(v, c, i), Σ_{i<k} P(v, c, k + i)) - B)))"),
							a.Term(
								"λv:(num → real). "+
									"    monoid_pow(K.mul, K.one, γ(v), (nat_min(Σ_{i<k} P(v, t, i), Σ_{i<k} P(v, t, k + i)) - B))"))))
				}))))
		})
		juxtapose := ctx.Lemma(Statement{
			Binders: "∀K:field_ops(rational_function(complex)). " +
				"∀F G:((num → num → num) → rational_function(complex)). " +
				"∀m n:num. " +
				"∀T U:site_tensor(rational_function(complex), num).",
			Hypotheses: []string{
				"field_on(K)",
				"∀y:(num → num → num). F(y) ∈ K.carrier",
				"∀y:(num → num → num). G(y) ∈ K.carrier",
				"site_tensor_on(field_ring(K), {j:num|j < m}, T)",
				"site_tensor_on(field_ring(K), {j:num|j < n}, U)",
			},
			Conclusion: "(λT:site_tensor(rational_function(complex), num). " +
				"    site_tensor_of(T.labels, " +
				"        λy:(num → num → num). " +
				"            K.mul((λy:(num → num → num). " +
				"                    K.mul((F)(λi:num. COND(i < m, y(i), λj:num. 0)), (G)(λi:num. y(m + i))))( " +
				"                    y), " +
				"                T.coeff(y))))(site_juxtapose(field_ring(K), m, T, U)) = " +
				"site_juxtapose(field_ring(K), " +
				"    m, " +
				"    (λT:site_tensor(rational_function(complex), num). " +
				"        site_tensor_of(T.labels, λy:(num → num → num). K.mul((F)(y), T.coeff(y))))(T), " +
				"    (λT:site_tensor(rational_function(complex), num). " +
				"        site_tensor_of(T.labels, λy:(num → num → num). K.mul((G)(y), T.coeff(y))))(U))",
		}, func(
			a *Argument,
			K *Expr[FieldOps[Set[Prod[Fun[Fun[Nat, Nat], Complex], Fun[Fun[Nat, Nat], Complex]]]]],
			F, G *Arrow[Fun[Nat, Fun[Nat, Nat]], Set[Prod[Fun[Fun[Nat, Nat], Complex], Fun[Fun[Nat, Nat], Complex]]]],
			m, n *Expr[Nat],
			T, U *Expr[SiteTensor[Set[Prod[Fun[Fun[Nat, Nat], Complex], Fun[Fun[Nat, Nat], Complex]]], Nat]],
			fieldOn, valuesF, valuesG, validT, validU Fact,
		) {
			a.Do(Simp(
				Fwd(tensor_family.SiteJuxtaposeDef),
				Fwd(site_tensor.SiteLabelsDef),
				Fwd(site_tensor.SiteCoeffDef)))
			a.Do(Simp(Fwd(site_tensor.SiteTensorData.Inj)))
			a.Do(Funext())
			a.Do(Basic())
			a.Fix("label")
			a.Fix()
			exchange := a.Have(
				"Commute the two middle scalar factors",
				Statement{
					Binders:    "∀a b c d:rational_function(complex).",
					Hypotheses: []string{"a ∈ K.carrier", "b ∈ K.carrier", "c ∈ K.carrier", "d ∈ K.carrier"},
					Conclusion: "K.mul(K.mul(a, b), K.mul(c, d)) = K.mul(K.mul(a, c), K.mul(b, d))",
				},
				Derive(func(a *Argument) {
					a.Fix()
					a.Fix()
					a.Fix()
					a.Fix()
					scalars := a.Assume()
					a.Do(ByArith(fieldOn, scalars))
				}))
			a.Do(By(
				At(valuesF, a.Term("λi:num. COND(i < m, label(i), λj:num. 0)")),
				At(valuesG, a.Term("λi:num. label(m + i)")),
				At(
					exchange,
					a.Term("F(λi:num. COND(i < m, label(i), λj:num. 0))"),
					a.Term("G(λi:num. label(m + i))"),
					a.Term("T.coeff(λi:num. COND(i < m, label(i), λj:num. 0))"),
					a.Term("U.coeff(λi:num. label(m + i))")),
				validT,
				validU,
				At(
					site_tensor.OnCoeffIn.Read(field.RingOn.Read(fieldOn)),
					a.Term("{j:num|j < m}"),
					T,
					a.Term("λi:num. COND(i < m, label(i), λj:num. 0)")),
				At(
					site_tensor.OnCoeffIn.Read(field.RingOn.Read(fieldOn)),
					a.Term("{j:num|j < n}"),
					U,
					a.Term("λi:num. label(m + i)"))))
		})
		group := ctx.Lemma(Statement{
			Binders: "∀K:field_ops(rational_function(complex)). " +
				"∀x:(num → num → real). " +
				"∀F:((num → num → num) → rational_function(complex)). " +
				"∀T:site_tensor(rational_function(complex), num).",
			Hypotheses: []string{"field_on(K)", "∀y:(num → num → num). F(y) ∈ K.carrier"},
			Conclusion: "(λT:site_tensor(rational_function(complex), num → real). " +
				"    site_tensor_of(T.labels, " +
				"        λy:((num → real) → num → num). " +
				"            K.mul((λy:((num → real) → num → num). " +
				"                    (F)(λi:num. λj:num. y((x)(i), num_pair(i, j))))(y), " +
				"                T.coeff(y))))(site_group(field_ring(K), T, x)) = " +
				"site_group(field_ring(K), " +
				"    (λT:site_tensor(rational_function(complex), num). " +
				"        site_tensor_of(T.labels, λy:(num → num → num). K.mul((F)(y), T.coeff(y))))(T), " +
				"    x)",
		}, func(
			a *Argument,
			K *Expr[FieldOps[Set[Prod[Fun[Fun[Nat, Nat], Complex], Fun[Fun[Nat, Nat], Complex]]]]],
			x *Arrow2[Nat, Nat, Real],
			F *Arrow[Fun[Nat, Fun[Nat, Nat]], Set[Prod[Fun[Fun[Nat, Nat], Complex], Fun[Fun[Nat, Nat], Complex]]]],
			T *Expr[SiteTensor[Set[Prod[Fun[Fun[Nat, Nat], Complex], Fun[Fun[Nat, Nat], Complex]]], Nat]],
			fieldOn, valuesF Fact,
		) {
			a.Do(Simp(
				Fwd(index_placement.SiteGroupDef),
				Fwd(site_tensor.SiteLabelsDef),
				Fwd(site_tensor.SiteCoeffDef)))
			a.Do(Simp(Fwd(site_tensor.SiteTensorData.Inj)))
			a.Do(Funext())
			a.Do(Basic())
			a.Fix()
			a.Fix()
			zero := a.Have(
				"A weight preserves the zero coefficient off the label set",
				"K.mul(F(λi:num. λj:num. z((x)(i), num_pair(i, j))), K.zero) = K.zero",
				By(
					At(valuesF, a.Term("λi:num. λj:num. z((x)(i), num_pair(i, j))")),
					At(
						comm_ring.MulRightZeroOn.Read(field.RingOn.Read(fieldOn)),
						a.Term("F(λi:num. λj:num. z((x)(i), num_pair(i, j)))"))))
			a.Do(By(zero))
		})
		format := ctx.Lemma(Statement{
			Binders: "∀K:field_ops(rational_function(complex)). " +
				"∀C:cone_context(rational_function(complex)). " +
				"∀F:((num → num → num) → rational_function(complex)).",
			Hypotheses: []string{"field_on(K)", "∀y:(num → num → num). F(y) ∈ K.carrier"},
			Conclusion: "∀T:site_tensor(rational_function(complex), num). " +
				"    site_tensor_on(field_ring(K), {j:num | j < C.legs}, T) ⇒ " +
				"    (site_tensor_on(field_ring(K), " +
				"            {j:num | j < C.legs}, " +
				"            (λT:site_tensor(rational_function(complex), num). " +
				"                site_tensor_of(T.labels, λy:(num → num → num). K.mul((F)(y), T.coeff(y))))( " +
				"                T))) ∧ " +
				"    ((λT:site_tensor(rational_function(complex), num). " +
				"            site_tensor_of(T.labels, λy:(num → num → num). K.mul((F)(y), T.coeff(y))))( " +
				"            T).labels = " +
				"        T.labels) ∧ " +
				"    ((λT:site_tensor(rational_function(complex), num → real). " +
				"            site_tensor_of(T.labels, " +
				"                λy:((num → real) → num → num). " +
				"                    K.mul((λy:((num → real) → num → num). " +
				"                            (F)(λi:num. λj:num. y((C.site)(i), num_pair(i, j))))(y), " +
				"                        T.coeff(y))))(site_group(field_ring(K), T, C.site)) = " +
				"        site_group(field_ring(K), " +
				"            (λT:site_tensor(rational_function(complex), num). " +
				"                site_tensor_of(T.labels, λy:(num → num → num). K.mul((F)(y), T.coeff(y))))(T), " +
				"            C.site))",
		}, func(
			a *Argument,
			K *Expr[FieldOps[Set[Prod[Fun[Fun[Nat, Nat], Complex], Fun[Fun[Nat, Nat], Complex]]]]],
			C *Expr[ConeContext[Set[Prod[Fun[Fun[Nat, Nat], Complex], Fun[Fun[Nat, Nat], Complex]]]]],
			F *Arrow[Fun[Nat, Fun[Nat, Nat]], Set[Prod[Fun[Fun[Nat, Nat], Complex], Fun[Fun[Nat, Nat], Complex]]]],
			fieldOn, valuesF Fact,
		) {
			a.Fix()
			valid := a.Assume()
			a.Do(SplitConj(Case(
				"The weighted tensor has the same support",
				Derive(func(a *Argument) {
					a.Do(Simp(
						Fwd(site_tensor.SiteTensorOnDef),
						Fwd(site_tensor.SiteLabelsDef),
						Fwd(site_tensor.SiteCoeffDef)))
					tensor := a.Conjuncts(
						a.Unfolded(valid, site_tensor.SiteTensorOnDef),
						"The sites are finite",
						"The labels are finite",
						"Labels outside the support are trivial",
						"Valid coefficients are scalars",
						"Invalid labels have zero coefficient")
					a.Fix()
					a.Fix()
					a.Fix()
					a.Fix()
					a.Do(By(
						tensor[0],
						At(valuesF, a.Term("y")),
						At(tensor[4], a.Term("y")),
						At(tensor[3], a.Term("y")),
						At(tensor[1], a.Term("s")),
						At(tensor[2], a.Term("s")),
						At(comm_ring.MulRightZeroOn.Read(field.RingOn.Read(fieldOn)), a.Term("F(y)")),
						At(comm_ring.MulIn.Read(field.RingOn.Read(fieldOn)), a.Term("F(y)"), a.Term("T.coeff(y)"))))
				})), Case(
				"Grouping pulls the weight back along the sites",
				Derive(func(a *Argument) {
					grouped := a.Simplified(
						GroupPremises(fieldOn, valuesF, At(group, K, a.Term("C.site"), F, a.Term("T"))))
					a.Do(By(grouped))
				}))))
		})
		product := ctx.Lemma(Statement{
			Binders: "∀K:field_ops(rational_function(complex)). " +
				"∀ν:(rational_function(complex) → real). " +
				"∀C D:cone_context(rational_function(complex)). " +
				"∀A:set(num → real). " +
				"∀l:num. " +
				"∀F G:((num → num → num) → rational_function(complex)).",
			Hypotheses: []string{
				"field_on(K)",
				"ν(K.one) ≤ &0",
				"finite(A)",
				"cone_context_on(K, ν, C)",
				"cone_context_on(K, ν, D)",
				"image(C.site, {j:num | j < C.legs}) ⊆ A",
				"image(D.site, {j:num | j < D.legs}) ⊆ A",
				"∀y:(num → num → num). F(y) ∈ K.carrier",
				"∀y:(num → num → num). G(y) ∈ K.carrier",
			},
			Conclusion: "mutual_simultaneous_restriction(K, " +
				"    ν, " +
				"    A, " +
				"    cone_assignments(cone_product(K, C, D)), " +
				"    λe:(num → num). " +
				"        (λT:site_tensor(rational_function(complex), num → real). " +
				"            site_tensor_of(T.labels, " +
				"                λy:((num → real) → num → num). " +
				"                    K.mul((λy:((num → real) → num → num). " +
				"                            (λy:(num → num → num). " +
				"                                K.mul((F)(λi:num. COND(i < C.legs, y(i), λj:num. 0)), " +
				"                                    (G)(λi:num. y(C.legs + i))))(λi:num. λj:num. " +
				"                                    y((λj:num. " +
				"                                            COND(j < C.legs, C.site(j), D.site(j - C.legs)))( " +
				"                                            i), " +
				"                                        num_pair(i, j))))(y), " +
				"                        T.coeff(y))))( " +
				"            cone_term(K, cone_truncate(K, l, cone_product(K, C, D)), e)), " +
				"    λe:(num → num). " +
				"        site_product(field_ring(K), " +
				"            (λT:site_tensor(rational_function(complex), num → real). " +
				"                site_tensor_of(T.labels, " +
				"                    λy:((num → real) → num → num). " +
				"                        K.mul((λy:((num → real) → num → num). " +
				"                                (F)(λi:num. λj:num. y((C.site)(i), num_pair(i, j))))(y), " +
				"                            T.coeff(y))))( " +
				"                cone_term(K, cone_truncate(K, l, C), λi:num. COND(i < C.arity, e(i), 0))), " +
				"            (λT:site_tensor(rational_function(complex), num → real). " +
				"                site_tensor_of(T.labels, " +
				"                    λy:((num → real) → num → num). " +
				"                        K.mul((λy:((num → real) → num → num). " +
				"                                (G)(λi:num. λj:num. y((D.site)(i), num_pair(i, j))))(y), " +
				"                            T.coeff(y))))( " +
				"                cone_term(K, cone_truncate(K, l, D), λi:num. e(C.arity + i)))))",
		}, func(
			a *Argument,
			K *Expr[FieldOps[Set[Prod[Fun[Fun[Nat, Nat], Complex], Fun[Fun[Nat, Nat], Complex]]]]],
			ν *Arrow[Set[Prod[Fun[Fun[Nat, Nat], Complex], Fun[Fun[Nat, Nat], Complex]]], Real],
			C, D *Expr[ConeContext[Set[Prod[Fun[Fun[Nat, Nat], Complex], Fun[Fun[Nat, Nat], Complex]]]]],
			A *Expr[Set[Fun[Nat, Real]]],
			l *Expr[Nat],
			F, G *Arrow[Fun[Nat, Fun[Nat, Nat]], Set[Prod[Fun[Fun[Nat, Nat], Complex], Fun[Fun[Nat, Nat], Complex]]]],
			fieldOn, integral, bounded, validLeft, validRight, sitesLeft, sitesRight, valuesF, valuesG Fact,
		) {
			compatible := a.Have(
				"Multiplication by the two weights respects the product decomposition",
				Statement{
					Binders: "∀T U:site_tensor(rational_function(complex), num).",
					Hypotheses: []string{
						"site_tensor_on(field_ring(K), {j:num | j < C.legs}, T)",
						"site_tensor_on(field_ring(K), {j:num | j < D.legs}, U)",
					},
					Conclusion: "(λT:site_tensor(rational_function(complex), num → real). " +
						"    site_tensor_of(T.labels, " +
						"        λy:((num → real) → num → num). " +
						"            K.mul((λy:((num → real) → num → num). " +
						"                    (λy:(num → num → num). " +
						"                        K.mul((F)(λi:num. COND(i < C.legs, y(i), λj:num. 0)), " +
						"                            (G)(λi:num. y(C.legs + i))))(λi:num. λj:num. " +
						"                            y((λj:num. COND(j < C.legs, C.site(j), D.site(j - C.legs)))(i), " +
						"                                num_pair(i, j))))(y), " +
						"                T.coeff(y))))(site_group(field_ring(K), " +
						"        site_juxtapose(field_ring(K), C.legs, T, U), " +
						"        λj:num. COND(j < C.legs, C.site(j), D.site(j - C.legs)))) = " +
						"site_group(field_ring(K), " +
						"    site_juxtapose(field_ring(K), " +
						"        C.legs, " +
						"        (λT:site_tensor(rational_function(complex), num). " +
						"            site_tensor_of(T.labels, λy:(num → num → num). K.mul((F)(y), T.coeff(y))))(T), " +
						"        (λT:site_tensor(rational_function(complex), num). " +
						"            site_tensor_of(T.labels, λy:(num → num → num). K.mul((G)(y), T.coeff(y))))(U)), " +
						"    λj:num. COND(j < C.legs, C.site(j), D.site(j - C.legs)))",
				},
				Derive(func(a *Argument) {
					a.Fix()
					a.Fix()
					valid := a.Assume()
					bodies := a.Conjuncts(
						valid,
						"The first body is valid",
						"The second body is valid")
					juxtaposed := a.Simplified(GroupPremises(
						fieldOn,
						valuesF,
						valuesG,
						bodies[0],
						bodies[1],
						At(juxtapose, K, F, G, a.Term("C.legs"), a.Term("D.legs"), a.Term("T"), a.Term("U"))))
					grouped := a.Simplified(At(
						group,
						K,
						a.Term("λj:num. COND(j < C.legs, C.site(j), D.site(j - C.legs))"),
						a.Term(
							"λy:(num → num → num). "+
								"    K.mul((F)(λi:num. COND(i < C.legs, y(i), λj:num. 0)), (G)(λi:num. y(C.legs + i)))"),
						a.Term("site_juxtapose(field_ring(K), C.legs, T, U)")))
					values := a.Have(
						"The combined weight always lies in the field",
						"∀y:(num → num → num). "+
							"    (λy:(num → num → num). "+
							"        K.mul((F)(λi:num. COND(i < C.legs, y(i), λj:num. 0)), (G)(λi:num. y(C.legs + i))))(y) ∈ "+
							"    K.carrier",
						Derive(func(a *Argument) {
							a.Fix()
							a.Do(By(
								At(valuesF, a.Term("λi:num. COND(i < C.legs, y(i), λj:num. 0)")),
								At(valuesG, a.Term("λi:num. y(C.legs + i)")),
								At(
									comm_ring.MulIn.Read(field.RingOn.Read(fieldOn)),
									a.Term("F(λi:num. COND(i < C.legs, y(i), λj:num. 0))"),
									a.Term("G(λi:num. y(C.legs + i))"))))
						}))
					identity := a.Have(
						"Juxtaposing the two weighted bodies multiplies the weights",
						"(λT:site_tensor(rational_function(complex), num). "+
							"    site_tensor_of(T.labels, "+
							"        λy:(num → num → num). "+
							"            K.mul((λy:(num → num → num). "+
							"                    K.mul((F)(λi:num. COND(i < C.legs, y(i), λj:num. 0)), "+
							"                        (G)(λi:num. y(C.legs + i))))(y), "+
							"                T.coeff(y))))(site_juxtapose(field_ring(K), C.legs, T, U)) = "+
							"site_juxtapose(field_ring(K), "+
							"    C.legs, "+
							"    (λT:site_tensor(rational_function(complex), num). "+
							"        site_tensor_of(T.labels, λy:(num → num → num). K.mul((F)(y), T.coeff(y))))(T), "+
							"    (λT:site_tensor(rational_function(complex), num). "+
							"        site_tensor_of(T.labels, λy:(num → num → num). K.mul((G)(y), T.coeff(y))))(U))",
						By(juxtaposed))
					a.Do(identity.RwRev())
					a.Do(By(fieldOn, values, grouped))
				}))
			first := a.Simplified(GroupPremises(fieldOn, valuesF, At(format, K, C, F)))
			second := a.Simplified(GroupPremises(fieldOn, valuesG, At(format, K, D, G)))
			combine := a.Simplified(GroupPremises(
				fieldOn,
				bounded,
				compatible,
				first,
				second,
				integral,
				sitesLeft,
				sitesRight,
				validLeft,
				validRight,
				At(
					ProductLabels,
					K,
					ν,
					C,
					D,
					A,
					l,
					a.Term(
						"(λT:site_tensor(rational_function(complex), num). "+
							"    site_tensor_of(T.labels, λy:(num → num → num). K.mul((F)(y), T.coeff(y))))"),
					a.Term(
						"(λT:site_tensor(rational_function(complex), num). "+
							"    site_tensor_of(T.labels, λy:(num → num → num). K.mul((G)(y), T.coeff(y))))"),
					a.Term(
						"(λT:site_tensor(rational_function(complex), num → real). "+
							"    site_tensor_of(T.labels, "+
							"        λy:((num → real) → num → num). "+
							"            K.mul((λy:((num → real) → num → num). "+
							"                    (F)(λi:num. λj:num. y((C.site)(i), num_pair(i, j))))(y), "+
							"                T.coeff(y))))"),
					a.Term(
						"(λT:site_tensor(rational_function(complex), num → real). "+
							"    site_tensor_of(T.labels, "+
							"        λy:((num → real) → num → num). "+
							"            K.mul((λy:((num → real) → num → num). "+
							"                    (G)(λi:num. λj:num. y((D.site)(i), num_pair(i, j))))(y), "+
							"                T.coeff(y))))"),
					a.Term(
						"(λT:site_tensor(rational_function(complex), num → real). "+
							"    site_tensor_of(T.labels, "+
							"        λy:((num → real) → num → num). "+
							"            K.mul((λy:((num → real) → num → num). "+
							"                    (λy:(num → num → num). "+
							"                        K.mul((F)(λi:num. COND(i < C.legs, y(i), λj:num. 0)), "+
							"                            (G)(λi:num. y(C.legs + i))))(λi:num. λj:num. "+
							"                            y((λj:num. COND(j < C.legs, C.site(j), D.site(j - C.legs)))(i), "+
							"                                num_pair(i, j))))(y), "+
							"                T.coeff(y))))"))))
			a.Do(By(
				fieldOn,
				bounded,
				valuesF,
				valuesG,
				compatible,
				first,
				second,
				integral,
				sitesLeft,
				sitesRight,
				validLeft,
				validRight,
				combine))
		})
		weighted := ctx.Lemma(Statement{
			Binders: "∀K:field_ops(rational_function(complex)). " +
				"∀ν:(rational_function(complex) → real). " +
				"∀C D:cone_context(rational_function(complex)). " +
				"∀A:set(num → real). " +
				"∀l:num. " +
				"∀J:set(num → real). " +
				"∀γ:((num → real) → rational_function(complex)). " +
				"∀k B t:num. " +
				"∀p:((num → real) → num → num). " +
				"∀q:((num → real) → num → num → num).",
			Hypotheses: []string{
				"field_on(K)",
				"ν(K.one) ≤ &0",
				"finite(A)",
				"cone_context_on(K, ν, C)",
				"cone_context_on(K, ν, D)",
				"image(C.site, {j:num | j < C.legs}) ⊆ A",
				"image(D.site, {j:num | j < D.legs}) ⊆ A",
				"finite(J)",
				"∀v:(num → real). v ∈ J ⇒ γ(v) ∈ K.carrier",
				"∀v:(num → real). ∀i:num. v ∈ J ∧ i < 2 * k ⇒ p(v, i) < D.legs ∧ D.site(p(v, i)) = v",
				"∀v:(num → real). ∀c i:num. " +
					"    v ∈ J ∧ c < t ∧ i < 2 * k ⇒ q(v, c, i) < C.legs ∧ C.site(q(v, c, i)) = v",
				"∀v:(num → real). ∀i:num. q(v, t, i) = C.legs + p(v, i)",
			},
			Conclusion: "mutual_simultaneous_restriction(K, " +
				"    ν, " +
				"    A, " +
				"    cone_assignments(cone_product(K, C, D)), " +
				"    λe:(num → num). " +
				"        (λT:site_tensor(rational_function(complex), num → real). " +
				"            site_tensor_of(T.labels, " +
				"                λy:((num → real) → num → num). " +
				"                    K.mul(((λa:((num → real) → num → num). " +
				"                                module_sum(K.mul, " +
				"                                    K.one, " +
				"                                    J, " +
				"                                    λv:(num → real). " +
				"                                        monoid_pow(K.mul, " +
				"                                            K.one, " +
				"                                            γ(v), " +
				"                                            (Σ_{c<suc(t)} (nat_min(Σ_{i<k} (λv:(num → real). λc i:num. (a)(v, num_pair(q(v, c, i), 0)))(v, c, i), Σ_{i<k} (λv:(num → real). λc i:num. (a)(v, num_pair(q(v, c, i), 0)))(v, c, k + i)) - B))))))( " +
				"                            y), " +
				"                        T.coeff(y))))( " +
				"            cone_term(K, cone_truncate(K, l, cone_product(K, C, D)), e)), " +
				"    λe:(num → num). " +
				"        site_product(field_ring(K), " +
				"            (λT:site_tensor(rational_function(complex), num → real). " +
				"                site_tensor_of(T.labels, " +
				"                    λy:((num → real) → num → num). " +
				"                        K.mul(((λa:((num → real) → num → num). " +
				"                                    module_sum(K.mul, " +
				"                                        K.one, " +
				"                                        J, " +
				"                                        λv:(num → real). " +
				"                                            monoid_pow(K.mul, " +
				"                                                K.one, " +
				"                                                γ(v), " +
				"                                                (Σ_{c<t} (nat_min(Σ_{i<k} (λv:(num → real). λc i:num. (a)(v, num_pair(q(v, c, i), 0)))(v, c, i), Σ_{i<k} (λv:(num → real). λc i:num. (a)(v, num_pair(q(v, c, i), 0)))(v, c, k + i)) - B))))))( " +
				"                                y), " +
				"                            T.coeff(y))))( " +
				"                cone_term(K, cone_truncate(K, l, C), λi:num. COND(i < C.arity, e(i), 0))), " +
				"            (λT:site_tensor(rational_function(complex), num → real). " +
				"                site_tensor_of(T.labels, " +
				"                    λy:((num → real) → num → num). " +
				"                        K.mul(((λa:((num → real) → num → num). " +
				"                                    module_sum(K.mul, " +
				"                                        K.one, " +
				"                                        J, " +
				"                                        λv:(num → real). " +
				"                                            monoid_pow(K.mul, " +
				"                                                K.one, " +
				"                                                γ(v), " +
				"                                                (nat_min( " +
				"                                                        Σ_{i<k} (λv:(num → real). λc i:num. (a)(v, num_pair(p(v, i), 0)))(v, t, i), " +
				"                                                        Σ_{i<k} (λv:(num → real). λc i:num. (a)(v, num_pair(p(v, i), 0)))(v, t, k + i)) - " +
				"                                                    B)))))(y), " +
				"                            T.coeff(y))))( " +
				"                cone_term(K, cone_truncate(K, l, D), λi:num. e(C.arity + i)))))",
		}, func(
			a *Argument,
			K *Expr[FieldOps[Set[Prod[Fun[Fun[Nat, Nat], Complex], Fun[Fun[Nat, Nat], Complex]]]]],
			ν *Arrow[Set[Prod[Fun[Fun[Nat, Nat], Complex], Fun[Fun[Nat, Nat], Complex]]], Real],
			C, D *Expr[ConeContext[Set[Prod[Fun[Fun[Nat, Nat], Complex], Fun[Fun[Nat, Nat], Complex]]]]],
			A *Expr[Set[Fun[Nat, Real]]],
			l *Expr[Nat],
			J *Expr[Set[Fun[Nat, Real]]],
			γ *Arrow[Fun[Nat, Real], Set[Prod[Fun[Fun[Nat, Nat], Complex], Fun[Fun[Nat, Nat], Complex]]]],
			k, B, t *Expr[Nat],
			p *Arrow2[Fun[Nat, Real], Nat, Nat],
			q *Expr[Fun[Fun[Nat, Real], Fun[Nat, Fun[Nat, Nat]]]],
			fieldOn, integral, bounded, validLeft, validRight, sitesLeft, sitesRight, finite, bases, newLegs, oldLegs, nextLegs Fact,
		) {
			productLaws := a.Simplified(
				GroupPremises(fieldOn, finite, bases, At(factorWeights, K, J, γ, k, B, t)))
			weights := a.Conjuncts(
				productLaws,
				"Both products are scalars",
				"Agreement on earlier legs fixes their weight",
				"Agreement on the final legs fixes their weight",
				"The successor product factors")
			first := a.Have(
				"Pulling back the earlier labels reads their prescribed sites",
				Statement{
					Binders: "∀y:((num → real) → num → num). ∀v:(num → real). ∀c i:num.",
					Hypotheses: []string{
						"v ∈ J",
						"c < t",
						"i < 2 * k",
					},
					Conclusion: "(λv:(num → real). λc:num. λi:num. " +
						"    (λi:num. λj:num. y(C.site(i), num_pair(i, j)))(q(v, c, i), 0))(v, c, i) = " +
						"(λv:(num → real). λc:num. λi:num. y(v, num_pair(q(v, c, i), 0)))(v, c, i)"},
				Derive(func(a *Argument) {
					a.Fix()
					a.Fix()
					a.Fix()
					a.Fix()
					rangeData := a.Assume()
					a.Do(By(Normalized, At(oldLegs, a.Term("v"), a.Term("c"), a.Term("i")), rangeData))
				}))
			last := a.Have(
				"Pulling back the last labels reads their prescribed sites",
				Statement{
					Binders: "∀y:((num → real) → num → num). ∀v:(num → real). ∀i:num.",
					Hypotheses: []string{
						"v ∈ J",
						"i < 2 * k",
					},
					Conclusion: "(λv:(num → real). λc:num. λi:num. " +
						"    (λi:num. λj:num. y(D.site(i), num_pair(i, j)))(p(v, i), 0))(v, t, i) = " +
						"(λv:(num → real). λc:num. λi:num. y(v, num_pair(p(v, i), 0)))(v, t, i)"},
				Derive(func(a *Argument) {
					a.Fix()
					a.Fix()
					a.Fix()
					rangeData := a.Assume()
					a.Do(By(Normalized, At(newLegs, a.Term("v"), a.Term("i")), rangeData))
				}))
			prefix := a.Have(
				"Prefix restriction retains each earlier selected leg",
				Statement{
					Binders: "∀y:((num → real) → num → num). ∀v:(num → real). ∀c i:num.",
					Hypotheses: []string{
						"v ∈ J",
						"c < t",
						"i < 2 * k",
					},
					Conclusion: "(λv:(num → real). λc:num. λi:num. " +
						"    (λi:num. " +
						"        COND(i < C.legs, " +
						"            (λi:num. λj:num. " +
						"                y((λj:num. COND(j < C.legs, C.site(j), D.site(j - C.legs)))(i), " +
						"                    num_pair(i, j)))(i), " +
						"            λj:num. 0))(q(v, c, i), 0))(v, c, i) = " +
						"(λv:(num → real). λc:num. λi:num. y(v, num_pair(q(v, c, i), 0)))(v, c, i)"},
				Derive(func(a *Argument) {
					a.Fix()
					a.Fix()
					a.Fix()
					a.Fix()
					rangeData := a.Assume()
					a.Do(By(Normalized, At(oldLegs, a.Term("v"), a.Term("c"), a.Term("i")), rangeData))
				}))
			suffix := a.Have(
				"Suffix restriction recovers each selected leg of the last copy",
				Statement{
					Binders: "∀y:((num → real) → num → num). ∀v:(num → real). ∀i:num.",
					Hypotheses: []string{
						"v ∈ J",
						"i < 2 * k",
					},
					Conclusion: "(λv:(num → real). λc:num. λi:num. " +
						"    (λi:num. " +
						"        (λi:num. λj:num. " +
						"            y((λj:num. COND(j < C.legs, C.site(j), D.site(j - C.legs)))(i), num_pair(i, j)))( " +
						"            C.legs + i))(p(v, i), 0))(v, t, i) = " +
						"(λv:(num → real). λc:num. λi:num. y(v, num_pair(q(v, c, i), 0)))(v, t, i)"},
				Derive(func(a *Argument) {
					a.Fix()
					a.Fix()
					a.Fix()
					rangeData := a.Assume()
					offset := a.Have(
						"Subtract the prefix length from a suffix index",
						"¬(C.legs + p(v, i) < C.legs) ∧ C.legs + p(v, i) - C.legs = p(v, i)",
						ByArith())
					a.Do(By(
						At(newLegs, a.Term("v"), a.Term("i")),
						rangeData,
						At(nextLegs, a.Term("v"), a.Term("i")),
						offset))
				}))
			prefixWeight := a.Have(
				"Grouping preserves the weight on all earlier copies",
				"∀y:((num → real) → num → num). "+
					"    (λa:((num → real) → num → num). "+
					"        module_sum(K.mul, "+
					"            K.one, "+
					"            J, "+
					"            λv:(num → real). "+
					"                monoid_pow(K.mul, "+
					"                    K.one, "+
					"                    γ(v), "+
					"                    (Σ_{c<t} (nat_min(Σ_{i<k} (λv:(num → real). λc i:num. (a)(v, num_pair(q(v, c, i), 0)))(v, c, i), Σ_{i<k} (λv:(num → real). λc i:num. (a)(v, num_pair(q(v, c, i), 0)))(v, c, k + i)) - B)))))( "+
					"        y) = "+
					"    (λa:(num → num → num). "+
					"        module_sum(K.mul, "+
					"            K.one, "+
					"            J, "+
					"            λv:(num → real). "+
					"                monoid_pow(K.mul, "+
					"                    K.one, "+
					"                    γ(v), "+
					"                    (Σ_{c<t} (nat_min(Σ_{i<k} (λv:(num → real). λc i:num. (a)(q(v, c, i), 0))(v, c, i), Σ_{i<k} (λv:(num → real). λc i:num. (a)(q(v, c, i), 0))(v, c, k + i)) - B)))))( "+
					"        λi:num. λj:num. y((C.site)(i), num_pair(i, j)))",
				Derive(func(a *Argument) {
					a.Fix()
					a.Do(By(
						At(
							weights[1],
							a.Term(
								"(λv:(num → real). λc i:num. (λi:num. λj:num. y((C.site)(i), num_pair(i, j)))(q(v, c, i), 0))"),
							a.Term("(λv:(num → real). λc i:num. (y)(v, num_pair(q(v, c, i), 0)))")),
						At(first, a.Term("y"))))
				}))
			lastWeight := a.Have(
				"Grouping preserves the weight on the last copy",
				"∀y:((num → real) → num → num). "+
					"    (λa:((num → real) → num → num). "+
					"        module_sum(K.mul, "+
					"            K.one, "+
					"            J, "+
					"            λv:(num → real). "+
					"                monoid_pow(K.mul, "+
					"                    K.one, "+
					"                    γ(v), "+
					"                    (nat_min( "+
					"                            Σ_{i<k} (λv:(num → real). λc i:num. (a)(v, num_pair(p(v, i), 0)))(v, t, i), "+
					"                            Σ_{i<k} (λv:(num → real). λc i:num. (a)(v, num_pair(p(v, i), 0)))(v, t, k + i)) - "+
					"                        B))))(y) = "+
					"    (λa:(num → num → num). "+
					"        module_sum(K.mul, "+
					"            K.one, "+
					"            J, "+
					"            λv:(num → real). "+
					"                monoid_pow(K.mul, "+
					"                    K.one, "+
					"                    γ(v), "+
					"                    (nat_min(Σ_{i<k} (λv:(num → real). λc i:num. (a)(p(v, i), 0))(v, t, i), "+
					"                            Σ_{i<k} (λv:(num → real). λc i:num. (a)(p(v, i), 0))(v, t, k + i)) - "+
					"                        B))))(λi:num. λj:num. y((D.site)(i), num_pair(i, j)))",
				Derive(func(a *Argument) {
					a.Fix()
					a.Do(By(
						At(
							weights[2],
							a.Term("(λv:(num → real). λc i:num. (λi:num. λj:num. y((D.site)(i), num_pair(i, j)))(p(v, i), 0))"),
							a.Term("(λv:(num → real). λc i:num. (y)(v, num_pair(p(v, i), 0)))")),
						At(last, a.Term("y"))))
				}))
			factor := a.Have(
				"Apply the exponent identity to the two groups of legs",
				"∀y:((num → real) → num → num). "+
					"    (λa:((num → real) → num → num). "+
					"        module_sum(K.mul, "+
					"            K.one, "+
					"            J, "+
					"            λv:(num → real). "+
					"                monoid_pow(K.mul, "+
					"                    K.one, "+
					"                    γ(v), "+
					"                    (Σ_{c<suc(t)} (nat_min(Σ_{i<k} (λv:(num → real). λc i:num. (a)(v, num_pair(q(v, c, i), 0)))(v, c, i), Σ_{i<k} (λv:(num → real). λc i:num. (a)(v, num_pair(q(v, c, i), 0)))(v, c, k + i)) - B)))))( "+
					"        y) = "+
					"    K.mul((λa:(num → num → num). "+
					"            module_sum(K.mul, "+
					"                K.one, "+
					"                J, "+
					"                λv:(num → real). "+
					"                    monoid_pow(K.mul, "+
					"                        K.one, "+
					"                        γ(v), "+
					"                        (Σ_{c<t} (nat_min(Σ_{i<k} (λv:(num → real). λc i:num. (a)(q(v, c, i), 0))(v, c, i), Σ_{i<k} (λv:(num → real). λc i:num. (a)(q(v, c, i), 0))(v, c, k + i)) - B)))))( "+
					"            λi:num. "+
					"                COND(i < C.legs, "+
					"                    (λi:num. λj:num. "+
					"                        y((λj:num. COND(j < C.legs, C.site(j), D.site(j - C.legs)))(i), "+
					"                            num_pair(i, j)))(i), "+
					"                    λj:num. 0)), "+
					"        (λa:(num → num → num). "+
					"            module_sum(K.mul, "+
					"                K.one, "+
					"                J, "+
					"                λv:(num → real). "+
					"                    monoid_pow(K.mul, "+
					"                        K.one, "+
					"                        γ(v), "+
					"                        (nat_min(Σ_{i<k} (λv:(num → real). λc i:num. (a)(p(v, i), 0))(v, t, i), "+
					"                                Σ_{i<k} (λv:(num → real). λc i:num. (a)(p(v, i), 0))(v, t, k + i)) - "+
					"                            B))))(λi:num. "+
					"                (λi:num. λj:num. "+
					"                    y((λj:num. COND(j < C.legs, C.site(j), D.site(j - C.legs)))(i), "+
					"                        num_pair(i, j)))(C.legs + i)))",
				Derive(func(a *Argument) {
					a.Fix()
					a.Do(By(
						At(
							weights[1],
							a.Term(
								"(λv:(num → real). λc i:num. "+
									"    (λi:num. "+
									"        COND(i < C.legs, "+
									"            (λi:num. λj:num. "+
									"                y((λj:num. COND(j < C.legs, C.site(j), D.site(j - C.legs)))(i), "+
									"                    num_pair(i, j)))(i), "+
									"            λj:num. 0))(q(v, c, i), 0))"),
							a.Term("(λv:(num → real). λc i:num. (y)(v, num_pair(q(v, c, i), 0)))")),
						At(
							weights[2],
							a.Term(
								"(λv:(num → real). λc i:num. "+
									"    (λi:num. "+
									"        (λi:num. λj:num. "+
									"            y((λj:num. COND(j < C.legs, C.site(j), D.site(j - C.legs)))(i), num_pair(i, j)))( "+
									"            C.legs + i))(p(v, i), 0))"),
							a.Term("(λv:(num → real). λc i:num. (y)(v, num_pair(q(v, c, i), 0)))")),
						At(prefix, a.Term("y")),
						At(suffix, a.Term("y")),
						At(weights[3], a.Term("(λv:(num → real). λc i:num. (y)(v, num_pair(q(v, c, i), 0)))"))))
				}))
			left := a.Have(
				"The earlier weight takes its values in the field",
				"∀y:(num → num → num). "+
					"    (λa:(num → num → num). "+
					"        module_sum(K.mul, "+
					"            K.one, "+
					"            J, "+
					"            λv:(num → real). "+
					"                monoid_pow(K.mul, "+
					"                    K.one, "+
					"                    γ(v), "+
					"                    (Σ_{c<t} (nat_min(Σ_{i<k} (λv:(num → real). λc i:num. (a)(q(v, c, i), 0))(v, c, i), Σ_{i<k} (λv:(num → real). λc i:num. (a)(q(v, c, i), 0))(v, c, k + i)) - B)))))( "+
					"        y) ∈ "+
					"    K.carrier",
				Derive(func(a *Argument) {
					a.Fix()
					a.Do(By(At(weights[0], a.Term("(λv:(num → real). λc i:num. (y)(q(v, c, i), 0))"))))
				}))
			right := a.Have(
				"The last weight takes its values in the field",
				"∀y:(num → num → num). "+
					"    (λa:(num → num → num). "+
					"        module_sum(K.mul, "+
					"            K.one, "+
					"            J, "+
					"            λv:(num → real). "+
					"                monoid_pow(K.mul, "+
					"                    K.one, "+
					"                    γ(v), "+
					"                    (nat_min(Σ_{i<k} (λv:(num → real). λc i:num. (a)(p(v, i), 0))(v, t, i), "+
					"                            Σ_{i<k} (λv:(num → real). λc i:num. (a)(p(v, i), 0))(v, t, k + i)) - "+
					"                        B))))(y) ∈ "+
					"    K.carrier",
				Derive(func(a *Argument) {
					a.Fix()
					a.Do(By(At(weights[0], a.Term("(λv:(num → real). λc i:num. (y)(p(v, i), 0))"))))
				}))
			a.Do(Simp(Fwd(lastWeight), Fwd(prefixWeight), Fwd(factor)))
			regroup := a.Simplified(GroupPremises(
				fieldOn,
				bounded,
				right,
				integral,
				sitesLeft,
				sitesRight,
				validLeft,
				validRight,
				left,
				At(
					product,
					K,
					ν,
					C,
					D,
					A,
					l,
					a.Term(
						"(λa:(num → num → num). "+
							"    module_sum(K.mul, "+
							"        K.one, "+
							"        J, "+
							"        λv:(num → real). "+
							"            monoid_pow(K.mul, "+
							"                K.one, "+
							"                γ(v), "+
							"                (Σ_{c<t} (nat_min(Σ_{i<k} (λv:(num → real). λc i:num. (a)(q(v, c, i), 0))(v, c, i), Σ_{i<k} (λv:(num → real). λc i:num. (a)(q(v, c, i), 0))(v, c, k + i)) - B)))))"),
					a.Term(
						"(λa:(num → num → num). "+
							"    module_sum(K.mul, "+
							"        K.one, "+
							"        J, "+
							"        λv:(num → real). "+
							"            monoid_pow(K.mul, "+
							"                K.one, "+
							"                γ(v), "+
							"                (nat_min(Σ_{i<k} (λv:(num → real). λc i:num. (a)(p(v, i), 0))(v, t, i), "+
							"                        Σ_{i<k} (λv:(num → real). λc i:num. (a)(p(v, i), 0))(v, t, k + i)) - "+
							"                    B))))"))))
			a.Do(By(regroup))
		})
		return ctx.Theorem(headline, func(
			a *Argument,
			S *Expr[WindowSystem[D]],
			z *Expr[D],
			A *Expr[Set[Fun[Nat, Real]]],
			r *Expr[Real],
			U *Arrow2[Nat, D, Set[Prod[Fun[Fun[Nat, Nat], Complex], Fun[Fun[Nat, Nat], Complex]]]],
			I1, I2 *Expr[Prod[Real, Real]],
			k, s, B, l *Expr[Nat],
			g *Expr[Real],
			ι *Arrow[Fun[Nat, Real], Nat],
			J *Expr[Set[Fun[Nat, Real]]],
			V *Expr[ConeContext[Set[Prod[Fun[Fun[Nat, Nat], Complex], Fun[Fun[Nat, Nat], Complex]]]]],
			γ *Arrow[Fun[Nat, Real], Set[Prod[Fun[Fun[Nat, Nat], Complex], Fun[Fun[Nat, Nat], Complex]]]],
			t *Expr[Nat],
			price, bounded, valid, within, definition, grid, subset, inverse, bases Fact,
		) {
			a.Do(Simp(Fwd(ConvGainDef), Fwd(ConvLegDef), Fwd(ConvLegCountDef)))
			absolute := a.Have(
				"The valuation is an ultrametric logarithmic absolute value",
				"ultrametric_log_abs(window_field(S, z), window_valuation(S, z))",
				By(tensor_functional.TensorFunctionalValuation.Read(price)))
			scalar := a.Have(
				"Read the underlying field",
				"field_on(window_field(S, z))",
				By(ultrametric_log_abs.LogAbsField.Read(absolute)))
			integral := a.Have(
				"The unit has integral valuation",
				"window_valuation(S, z)(window_field(S, z).one) ≤ &0",
				ByArith(ultrametric_log_abs.LogAbsOne.Read(absolute)))
			context := a.Have(
				"The preceding copies form a context",
				"cone_context_on(window_field(S, z), "+
					"    window_valuation(S, z), "+
					"    cone_copies(window_field(S, z), V, t))",
				By(
					price,
					valid,
					At(
						cone_copies.ConeCopiesValue,
						a.Term("window_field(S, z)"),
						a.Term("window_valuation(S, z)"),
						a.Term("window_price(S, z)"),
						V,
						t)))
			sites := a.Have(
				"All preceding copies stay in the ambient set",
				"cone_sites(cone_copies(window_field(S, z), V, t), r) ⊆ A",
				BySets(within, At(cone_copies.ConeCopiesSitesWithin, a.Term("window_field(S, z)"), V, t, r)))
			left := a.Have(
				"The preceding legs land at ambient sites",
				"image(cone_copies(window_field(S, z), V, t).site, "+
					"    {j:num | j < cone_copies(window_field(S, z), V, t).legs}) ⊆ "+
					"A",
				BySets(sites, At(cone_value.ConeSitesDef, a.Term("cone_copies(window_field(S, z), V, t)"), r)))
			right := a.Have(
				"The last legs land at ambient sites",
				"image(V.site, {j:num | j < V.legs}) ⊆ A",
				BySets(within, At(cone_value.ConeSitesDef, V, r)))
			middleLegs := a.Simplified(
				At(InputLegs, S, z, U, I1, I2, k, s, g),
				Fwd(ConvLegCountDef),
				Fwd(ConvQueryCountDef),
				Fwd(ConvDepthDef))
			input := a.Have(
				"Locate the middle legs of one copy",
				"V.legs = 2 * k + 3 * (2 * k * (s + 1)) ∧ "+
					"(∀i:num. "+
					"    i < (2 * k * (s + 1)) ⇒ V.site(2 * k + 3 * i + 1) = depth_site(&(rem(i, s + 1) + 1) * g))",
				By(Normalized, definition, middleLegs))
			singleCopy := a.Conjuncts(
				input,
				"Count the legs of one copy",
				"Locate its middle legs")
			activeGrid := a.Simplified(grid, Fwd(ConvActiveDef), Fwd(ConvDepthDef))
			lineIndex := a.Simplified(inverse, Fwd(ConvDepthDef))
			index := a.Have(
				"The inverse recovers each active index",
				"∀v:(num → real). v ∈ J ⇒ ι(v) < s ∧ v = depth_site(&(ι(v) + 1) * g)",
				Derive(func(a *Argument) {
					a.Fix()
					active := a.Assume()
					depth := a.Have(
						"Write the site at its active depth",
						"∃j:num. j < s ∧ v = depth_site(&(j + 1) * g)",
						BySets(active, activeGrid))
					_, activeIndex := a.Unpack(depth)
					a.Do(By(Normalized, At(lineIndex, a.Term("j")), activeIndex))
				}))
			single := a.Have(
				"Locate the selected middle leg for every variable",
				Statement{
					Binders:    "∀v:(num → real). ∀i:num.",
					Hypotheses: []string{"v ∈ J", "i < 2 * k"},
					Conclusion: "2 * k + 3 * (i * (s + 1) + ι(v)) + 1 < V.legs ∧ " +
						"V.site(2 * k + 3 * (i * (s + 1) + ι(v)) + 1) = v",
				},
				Derive(func(a *Argument) {
					a.Fix()
					a.Fix()
					rangeData := a.Assume()
					band := a.Have(
						"Read the depth index at this site",
						"ι(v) < s ∧ v = depth_site(&(ι(v) + 1) * g)",
						By(rangeData, At(index, a.Term("v"))))
					probe := a.Have(
						"This query belongs to the full list",
						"i * (s + 1) + ι(v) < 2 * k * (s + 1)",
						Derive(func(a *Argument) {
							bound := a.Have(
								"The variable lies in one of the two halves",
								"i + 1 ≤ 2 * k",
								ByArith(rangeData))
							period := a.Have(
								"Scale by the common period",
								"(i + 1) * (s + 1) ≤ (2 * k) * (s + 1)",
								ByArith(bound))
							a.Do(ByArith(band, period))
						}))
					remainder := a.Have(
						"Recover the depth index modulo the period",
						"rem(i * (s + 1) + ι(v), s + 1) = ι(v)",
						ByArith(band, At(nat_div_mod.DivModMultAdd, a.Term("s + 1"), a.Term("ι(v)"), a.Term("i"))))
					a.Do(ByArith(
						Normalized,
						band,
						remainder,
						singleCopy[0],
						probe,
						At(singleCopy[1], a.Term("i * (s + 1) + ι(v)"))))
				}))
			repeated := a.Have(
				"The selected leg has the same site in every copy",
				Statement{
					Binders:    "∀v:(num → real). ∀c i:num.",
					Hypotheses: []string{"v ∈ J", "c < t", "i < 2 * k"},
					Conclusion: "c * (2 * k + 3 * (2 * k * (s + 1))) + (2 * k + 3 * (i * (s + 1) + ι(v))) + 1 < " +
						"cone_copies(window_field(S, z), V, t).legs ∧ " +
						"cone_copies(window_field(S, z), V, t).site( " +
						"    c * (2 * k + 3 * (2 * k * (s + 1))) + (2 * k + 3 * (i * (s + 1) + ι(v))) + 1) = " +
						"v",
				},
				Derive(func(a *Argument) {
					a.Fix()
					a.Fix()
					a.Fix()
					rangeData := a.Assume()
					leg := a.Have(
						"Read the selected leg in a single copy",
						"2 * k + 3 * (i * (s + 1) + ι(v)) + 1 < V.legs ∧ V.site(2 * k + 3 * (i * (s + 1) + ι(v)) + 1) = v",
						By(rangeData, At(single, a.Term("v"), a.Term("i"))))
					position := a.Have(
						"Express the offset in units of one copy",
						"c * (2 * k + 3 * (2 * k * (s + 1))) + (2 * k + 3 * (i * (s + 1) + ι(v))) + 1 = "+
							"c * V.legs + (2 * k + 3 * (i * (s + 1) + ι(v)) + 1)",
						ByArith(singleCopy[0]))
					copies := a.Conjuncts(
						At(cone_copies.ConeCopiesFields, a.Term("window_field(S, z)"), V, t),
						"Count the variables",
						"Count the legs",
						"Locate each copied variable",
						"Locate each copied leg")
					a.Do(By(
						position,
						rangeData,
						leg,
						At(copies[3], a.Term("c"), a.Term("2 * k + 3 * (i * (s + 1) + ι(v)) + 1"))))
				}))
			length := a.Have(
				"Compute the total prefix length",
				"cone_copies(window_field(S, z), V, t).legs = t * (2 * k + 3 * (2 * k * (s + 1)))",
				By(singleCopy[0], At(cone_copies.ConeCopiesFields, a.Term("window_field(S, z)"), V, t)))
			finite := a.Have(
				"The active grid is finite",
				"finite(J)",
				By(bounded, subset, At(finite_set.FiniteSubset, J, A)))
			offset := a.Have(
				"The next block of legs starts after the prefix",
				"∀v:(num → real). ∀i:num. "+
					"    t * (2 * k + 3 * (2 * k * (s + 1))) + (2 * k + 3 * (i * (s + 1) + ι(v))) + 1 = "+
					"    cone_copies(window_field(S, z), V, t).legs + (2 * k + 3 * (i * (s + 1) + ι(v)) + 1)",
				Derive(func(a *Argument) {
					a.Fix()
					a.Fix()
					a.Do(ByArith(length))
				}))
			successor := a.Have(
				"Write the successor power as a product",
				"cone_copies(window_field(S, z), V, suc(t)) = "+
					"cone_product(window_field(S, z), cone_copies(window_field(S, z), V, t), V)",
				By(cone_copies.ConeCopiesDef))
			a.Do(successor.Rw())
			splitProduct := a.Simplified(GroupPremises(
				scalar,
				bounded,
				finite,
				repeated,
				offset,
				single,
				bases,
				integral,
				right,
				left,
				valid,
				context,
				At(
					weighted,
					a.Term("window_field(S, z)"),
					a.Term("window_valuation(S, z)"),
					a.Term("cone_copies(window_field(S, z), V, t)"),
					V,
					A,
					l,
					J,
					γ,
					k,
					B,
					t,
					a.Term("λv:(num → real). λi:num. 2 * k + 3 * (i * (s + 1) + ι(v)) + 1"),
					a.Term(
						"λv:(num → real). λc i:num. "+
							"    c * (2 * k + 3 * (2 * k * (s + 1))) + (2 * k + 3 * (i * (s + 1) + ι(v))) + 1"))))
			a.Do(By(splitProduct, simultaneous_restriction.MutualSimultaneousRestrictionDef))
		})
	}),
})}
