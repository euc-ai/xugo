package convolution_window

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/ultrametric_log_abs"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring"
	"github.com/euc-ai/xugo/library/proofs/iterate/nat/nat_sum"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_div_mod"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_context"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_copies"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/index_placement"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/simultaneous_restriction"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_family"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_functional"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/window_penalty"
	"github.com/euc-ai/xugo/library/registry"
)

// DegreeProjection — the weighted terms of the block T, the n
// copies of the input list projected to the degrees d and truncated at l,
// restrict simultaneously to the weighted terms of the truncated copies,
// provided the latter are tensors on conv_sites with labels common to all
// words: each degree test of the block reads the labels at the depth of one
// line, so its indicator is an integral row restriction at that site, and
// the tests are imposed one at a time.
var DegreeProjection = degreeProjectionThm{family.Add(registry.ProofEntry{
	Name: "DegreeProjection",
	Key:  "prop_8143e1695a18a4a9",
	Build: family.Sections(Statement{
		Binders: "∀S:window_system(D). " +
			"∀z:D. " +
			"∀U:(num → D → rational_function(complex)). " +
			"∀I₁ I₂:prod(real, real). " +
			"∀k s n l:num. " +
			"∀g:real. " +
			"∀d:(num → num → num). " +
			"∀r:real. " +
			"∀ι:((num → real) → num). " +
			"∀A J:set(num → real). " +
			"∀T:cone_context(rational_function(complex)). " +
			"∀γ:((num → real) → rational_function(complex)). " +
			"∀B:num. " +
			"∀ω:((num → real) → (num → num) → rational_function(complex)).",
		Hypotheses: []string{
			"tensor_functional(window_field(S, z), window_valuation(S, z), window_price(S, z))",
			"T = " +
				"cone_truncate(window_field(S, z), " +
				"    l, " +
				"    multidegree_block(window_field(S, z), " +
				"        cone_copies(window_field(S, z), conv_inputs(S, z, U, I₁, I₂, k, s, g), n), " +
				"        λq:num. {c * conv_leg_count(k, s) + 2 * k + 3 * q + 1 | c:num | c < n}, " +
				"        λq:num. d(div(q, s + 1), rem(q, s + 1)), " +
				"        conv_query_count(k, s)))",
			"A = conv_sites(k, s, g, r, I₁, I₂)",
			"finite(A)",
			"J ⊆ A",
			"ω = " +
				"λv:(num → real). λα:(num → num). " +
				"    monoid_pow(window_field(S, z).mul, " +
				"        window_field(S, z).one, " +
				"        γ(v), " +
				"        Σ_{c<n} conv_gain(k, B, λi:num. α(num_pair(c * conv_leg_count(k, s) + conv_leg(k, s, i, ι(v)) + 1, 0))))",
			"∀v:(num → real). v ∈ J ⇒ γ(v) ∈ window_field(S, z).carrier",
			"∀e:(num → num). " +
				"    e ∈ cone_assignments(T) ⇒ site_tensor_on(field_ring(window_field(S, z)), A, «weighted»(e))",
			"∀e f:(num → num). " +
				"    e ∈ cone_assignments(T) ∧ f ∈ cone_assignments(T) ⇒ " +
				"    «weighted»(e).labels = «weighted»(f).labels",
		},
		Conclusion: "simultaneous_restriction(window_field(S, z), " +
			"    window_valuation(S, z), " +
			"    A, " +
			"    cone_assignments(T), " +
			"    λe:(num → num). " +
			"        site_tensor_of(cone_term(window_field(S, z), T, e).labels, " +
			"            λy:((num → real) → num → num). " +
			"                window_field(S, z).mul(module_sum(window_field(S, z).mul, " +
			"                        window_field(S, z).one, " +
			"                        J, " +
			"                        λv:(num → real). ω(v, y(v))), " +
			"                    cone_term(window_field(S, z), T, e).coeff(y))), " +
			"    «weighted»)",
		Abbrev: Abbrev{
			{Name: "weighted", Text: "λe:(num → num). " +
				"    site_tensor_of(cone_term(window_field(S, z), " +
				"            cone_truncate(window_field(S, z), " +
				"                l, " +
				"                cone_copies(window_field(S, z), conv_inputs(S, z, U, I₁, I₂, k, s, g), n)), " +
				"            e).labels, " +
				"        λy:((num → real) → num → num). " +
				"            window_field(S, z).mul(module_sum(window_field(S, z).mul, " +
				"                    window_field(S, z).one, " +
				"                    J, " +
				"                    λv:(num → real). ω(v, y(v))), " +
				"                cone_term(window_field(S, z), " +
				"                    cone_truncate(window_field(S, z), " +
				"                        l, " +
				"                        cone_copies(window_field(S, z), " +
				"                            conv_inputs(S, z, U, I₁, I₂, k, s, g), " +
				"                            n)), " +
				"                    e).coeff(y)))"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		blockSites := ctx.Lemma(Statement{
			Binders: "∀S:window_system(D). " +
				"∀z:D. " +
				"∀U:(num → D → rational_function(complex)). " +
				"∀I₁ I₂:prod(real, real). " +
				"∀k s n:num. " +
				"∀g r:real. " +
				"∀A:set(num → real).",
			Hypotheses: []string{"A = conv_sites(k, s, g, r, I₁, I₂)"},
			Conclusion: "∀i:num. " +
				"    i < conv_query_count(k, s) ⇒ " +
				"    conv_depth(g, rem(i, s + 1)) ∈ A ∧ " +
				"    (∀j:num. " +
				"        j ∈ {c * conv_leg_count(k, s) + 2 * k + 3 * i + 1 | c:num | c < n} ⇒ " +
				"        cone_copies(window_field(S, z), conv_inputs(S, z, U, I₁, I₂, k, s, g), n).site(j) = " +
				"        conv_depth(g, rem(i, s + 1)))",
		}, func(
			a *Argument,
			S *Expr[WindowSystem[D]],
			z *Expr[D],
			U *Arrow2[Nat, D, Set[Prod[Fun[Fun[Nat, Nat], Complex], Fun[Fun[Nat, Nat], Complex]]]],
			I1, I2 *Expr[Prod[Real, Real]],
			k, s, n *Expr[Nat],
			g, r *Expr[Real],
			A *Expr[Set[Fun[Nat, Real]]],
			ambient Fact,
		) {
			a.Do(Simp(Fwd(ConvQueryCountDef), Fwd(ConvLegCountDef), Fwd(ConvDepthDef)))
			input := a.Conjuncts(
				a.Simplified(
					At(InputLegs, S, z, U, I1, I2, k, s, g),
					Fwd(ConvLegCountDef),
					Fwd(ConvQueryCountDef),
					Fwd(ConvDepthDef)),
				"Count the legs in one copy",
				"Locate its middle legs")
			grid := a.Simplified(ambient, Fwd(ConvSitesDef), Fwd(ConvDepthDef))
			a.Fix()
			bound := a.Assume()
			a.Do(SplitConj(Case(
				"The depth is ambient",
				Derive(func(a *Argument) {
					remainder := a.Have(
						"The line index lies in one period",
						"rem(i, s + 1) < s + 1",
						ByArith(At(nat_div_mod.Division, a.Term("i"), a.Term("s + 1"))))
					include := a.Have(
						"Every depth in this period belongs to the ambient grid",
						"∀q:num. q < s + 1 ⇒ depth_site(&(q + 1) * g) ∈ A",
						Derive(func(a *Argument) {
							a.Fix()
							line := a.Assume()
							a.Do(grid.Rw())
							index := a.Have(
								"The line itself witnesses membership",
								"∃j:num. j < s + 1 ∧ depth_site(&(q + 1) * g) = depth_site(&(j + 1) * g)",
								Derive(func(a *Argument) {
									a.Take(a.Term("q"))
									a.Do(By(line))
								}))
							a.Do(BySets(index))
						}))
					a.Do(By(At(include, a.Term("rem(i, s + 1)")), remainder))
				})), Case(
				"Every leg in the degree lies over that depth",
				Derive(func(a *Argument) {
					a.Fix()
					selected := a.Assume()
					position := a.Have(
						"Recover the copy index from a leg in this degree block",
						"∃c:num. c < n ∧ j = c * (2 * k + 3 * (2 * k * (s + 1))) + 2 * k + 3 * i + 1",
						BySets(selected))
					_, copyIndex := a.Unpack(position)
					copies := a.Conjuncts(
						At(
							cone_copies.ConeCopiesFields,
							a.Term("window_field(S, z)"),
							a.Term("conv_inputs(S, z, U, I₁, I₂, k, s, g)"),
							n),
						"Count the variables",
						"Count the legs",
						"Locate each copied variable",
						"Locate each copied leg")
					a.Do(ByArith(
						At(copies[3], a.Term("c"), a.Term("2 * k + 3 * i + 1")),
						At(input[1], a.Term("i")),
						bound,
						input[0],
						copyIndex))
				}))))
		})
		maskRows := ctx.Lemma(Statement{
			Binders: "∀K:field_ops(rational_function(complex)). " +
				"∀ν:(rational_function(complex) → real). " +
				"∀A:set(num → real). " +
				"∀E:set(num → num). " +
				"∀s:(num → real). " +
				"∀X Y Z:((num → num) → site_tensor(rational_function(complex), num → real)). " +
				"∀P:((num → num) → bool).",
			Hypotheses: []string{
				"ultrametric_log_abs(K, ν)",
				"(∀e:(num → num). e ∈ E ⇒ site_tensor_on(field_ring(K), A, (Y)(e))) ∧ " +
					"(∀e f:(num → num). e ∈ E ∧ f ∈ E ⇒ (Y)(e).labels = (Y)(f).labels)",
				"s ∈ A",
				"simultaneous_restriction(K, ν, A, E, Z, Y)",
				"∀e:(num → num). " +
					"    e ∈ E ⇒ " +
					"    (X)(e).labels = (Z)(e).labels ∧ " +
					"    (∀y:((num → real) → num → num). (X)(e).coeff(y) = COND((P)(y(s)), (Z)(e).coeff(y), K.zero))",
			},
			Conclusion: "simultaneous_restriction(K, ν, A, E, X, Y)",
		}, func(
			a *Argument,
			K *Expr[FieldOps[Set[Prod[Fun[Fun[Nat, Nat], Complex], Fun[Fun[Nat, Nat], Complex]]]]],
			ν *Arrow[Set[Prod[Fun[Fun[Nat, Nat], Complex], Fun[Fun[Nat, Nat], Complex]]], Real],
			A *Expr[Set[Fun[Nat, Real]]],
			E *Expr[Set[Fun[Nat, Nat]]],
			s *Arrow[Nat, Real],
			X, Y, Z *Arrow[Fun[Nat, Nat], SiteTensor[Set[Prod[Fun[Fun[Nat, Nat], Complex], Fun[Fun[Nat, Nat], Complex]]], Fun[Nat, Real]]],
			P *Expr[Set[Fun[Nat, Nat]]],
			valuation, target, active, previous, action Fact,
		) {
			targetParts := a.Conjuncts(
				target,
				"The final tensors are valid",
				"Their labels agree")
			scalar := a.Have(
				"Read the scalar field",
				"field_on(K)",
				By(ultrametric_log_abs.LogAbsField.Read(valuation)))
			format := a.Have(
				"The intermediate tensors have uniform format",
				"(∀e:(num → num). e ∈ E ⇒ site_tensor_on(field_ring(K), A, (Z)(e))) ∧ "+
					"(∀e f:(num → num). e ∈ E ∧ f ∈ E ⇒ (Z)(e).labels = (Z)(f).labels)",
				By(
					scalar,
					previous,
					targetParts[1],
					At(simultaneous_restriction.SimultaneousRestrictionTargetFormat, K, ν, A, E, Z, Y)))
			middle := a.Conjuncts(
				format,
				"Each intermediate tensor is valid",
				"Their labels agree")
			restriction := a.Have(
				"Select the indicated rows of the intermediate tensors",
				"simultaneous_restriction(K, ν, A, E, X, Z)",
				Derive(func(a *Argument) {
					a.Cases(a.TermAs[Bool]("∃b:(num → num). b ∈ E"))
					a.When(
						"Choose a word to specify the common labels",
						func(a *Argument, position Fact) {
							_, representativeWord := a.Unpack(position)
							rowRule := At(
								simultaneous_restriction.SimultaneousRestrictionRows,
								K,
								ν,
								A,
								E,
								s,
								a.Term("Z(b).labels(s)"),
								X,
								Z,
								a.Term("λu:(num → num). {0}"),
								a.Term("λu:(num → num). λj:num. u"),
								a.Term("λu:(num → num). λj:num. COND(P(u), K.one, K.zero)"))
							finite := a.Have(
								"There are finitely many row labels at the selected site",
								"finite(Z(b).labels(s))",
								Derive(func(a *Argument) {
									representative := a.Have(
										"Take the tensor of the chosen word",
										"site_tensor_on(field_ring(K), A, Z(b))",
										By(At(middle[0], a.Term("b")), representativeWord))
									a.Do(By(a.Unfolded(representative, site_tensor.SiteTensorOnDef)))
								}))
							tensors := a.Have(
								"Verify the formats for a simultaneous row restriction",
								Statement{
									Binders:    "∀e:(num → num).",
									Hypotheses: []string{"e ∈ E"},
									Conclusion: "site_tensor_on(field_ring(K), A, X(e)) ∧ " +
										"site_tensor_on(field_ring(K), A, Z(e)) ∧ " +
										"(∀t:(num → real). X(e).labels(t) = COND(t = s, Z(b).labels(s), Z(e).labels(t)))",
								},
								Derive(func(a *Argument) {
									a.Fix()
									word := a.Assume()
									a.Do(SplitConjAll(Case(
										"The masked tensor is valid",
										Derive(func(a *Argument) {
											valid := a.Have(
												"The intermediate tensor is valid",
												"site_tensor_on(field_ring(K), A, Z(e))",
												By(word, At(middle[0], a.Term("e"))))
											tensor := a.Conjuncts(
												a.Unfolded(valid, site_tensor.SiteTensorOnDef),
												"The sites are finite",
												"The labels are finite",
												"Labels outside the support are trivial",
												"Valid coefficients are scalars",
												"Invalid labels have zero coefficient")
											a.Do(Unfold(site_tensor.SiteTensorOnDef))
											zero := a.Have(
												"Zero belongs to the field",
												"K.zero ∈ K.carrier",
												By(comm_ring.ZeroIn.Read(field.RingOn.Read(scalar))))
											a.Do(SplitConjAll(Case(
												"The ambient set is finite",
												By(tensor[0])), Case(
												"Each label set is finite",
												By(tensor[1], At(action, a.Term("e")), word)), Case(
												"The labels off the ambient set are unchanged",
												By(Normalized, tensor[2], At(action, a.Term("e")), word)), Case(
												"Every retained coefficient is a scalar",
												Derive(func(a *Argument) {
													a.Fix()
													admissible := a.Assume()
													mask := a.Have(
														"The row test changes only coefficients",
														"X(e).labels = Z(e).labels ∧ "+
															"(∀y:((num → real) → num → num). X(e).coeff(y) = COND(P(y(s)), Z(e).coeff(y), K.zero))",
														By(At(action, a.Term("e")), word))
													rule := a.Conjuncts(
														mask,
														"The labels agree",
														"Apply the mask to each coefficient")
													value := a.Have(
														"An admissible label has a scalar coefficient",
														"Z(e).coeff(y) ∈ K.carrier",
														By(rule[0], admissible, At(tensor[3], a.Term("y"))))
													a.Do(By(rule[1], zero, value))
												})), Case(
												"Every invalid coefficient vanishes",
												Derive(func(a *Argument) {
													a.Fix()
													outside := a.Assume()
													mask := a.Have(
														"The row test keeps the same support",
														"X(e).labels = Z(e).labels ∧ "+
															"(∀y:((num → real) → num → num). X(e).coeff(y) = COND(P(y(s)), Z(e).coeff(y), K.zero))",
														By(At(action, a.Term("e")), word))
													rule := a.Conjuncts(
														mask,
														"The labels agree",
														"Apply the mask to each coefficient")
													a.Do(By(
														Normalized,
														zero,
														rule[0],
														At(rule[1], a.Term("y")),
														At(tensor[4], a.Term("y")),
														representativeWord,
														outside))
												}))))
										})), Case(
										"The intermediate tensor is valid",
										By(word, At(middle[0], a.Term("e")))), Case(
										"The row labels are common to all words",
										By(word, representativeWord, At(middle[1], a.Term("e"), a.Term("b")), At(action, a.Term("e"))))))
								}))
							weights := a.Have(
								"Each retained row has one integral weight",
								Statement{
									Binders:    "∀u:(num → num).",
									Hypotheses: []string{"u ∈ Z(b).labels(s)"},
									Conclusion: "finite({0}) ∧ " +
										"(∀j:num. " +
										"    j ∈ {0} ⇒ " +
										"    COND(P(u), K.one, K.zero) ∈ " +
										"    {ξ:rational_function(complex) | ξ ∈ K.carrier ∧ (ξ = K.zero ∨ ν(ξ) ≤ &0)} ∧ " +
										"    (∀e:(num → num). e ∈ E ⇒ u ∈ Z(e).labels(s)))",
								},
								Derive(func(a *Argument) {
									a.Fix()
									row := a.Assume()
									a.Do(SplitConj(Case(
										"The row support is finite",
										By(At(finite_set.FiniteSing, a.Term("0")))), Case(
										"Check the unique weight and label",
										Derive(func(a *Argument) {
											a.Fix()
											a.Assume()
											a.Do(SplitConj(Case(
												"The mask value is integral",
												Derive(func(a *Argument) {
													scalars := a.Have(
														"Both possible weights lie in the field",
														"K.zero ∈ K.carrier ∧ K.one ∈ K.carrier",
														By(
															comm_ring.ZeroIn.Read(field.RingOn.Read(scalar)),
															comm_ring.OneIn.Read(field.RingOn.Read(scalar))))
													unit := a.Have(
														"The nonzero weight is integral",
														"ν(K.one) ≤ &0",
														ByArith(ultrametric_log_abs.LogAbsOne.Read(valuation)))
													a.Do(BySets(scalars, unit))
												})), Case(
												"The chosen label is available for every word",
												Derive(func(a *Argument) {
													a.Fix()
													word := a.Assume()
													a.Do(By(Normalized, row, word, representativeWord, At(middle[1], a.Term("e"), a.Term("b"))))
												}))))
										}))))
								}))
							rows := a.Have(
								"The one entry in the row gives precisely the masked coefficient",
								Statement{
									Binders:    "∀e:(num → num). ∀y:((num → real) → num → num).",
									Hypotheses: []string{"e ∈ E", "y ∈ indexed_functions(A, λt:(num → real). λr:num. 0, X(e).labels)"},
									Conclusion: "X(e).coeff(y) = " +
										"module_sum(K.add, " +
										"    K.zero, " +
										"    {0}, " +
										"    λj:num. " +
										"        K.mul(COND(P(y(s)), K.one, K.zero), " +
										"            Z(e).coeff(λt:(num → real). COND(t = s, y(s), y(t)))))",
								},
								Derive(func(a *Argument) {
									a.Fix()
									a.Fix()
									admissible := a.Assume()
									rule := a.Have(
										"Read the diagonal mask on this label",
										"X(e).labels = Z(e).labels ∧ X(e).coeff(y) = COND(P(y(s)), Z(e).coeff(y), K.zero)",
										By(admissible, At(action, a.Term("e"))))
									valid := a.Have(
										"Both tensors use the ambient set",
										"site_tensor_on(field_ring(K), A, X(e)) ∧ site_tensor_on(field_ring(K), A, Z(e))",
										By(admissible, At(tensors, a.Term("e"))))
									pair := a.Conjuncts(
										valid,
										"The masked tensor is valid",
										"The intermediate tensor is valid")
									value := a.Have(
										"The original coefficient lies in the field",
										"Z(e).coeff(y) ∈ K.carrier",
										By(admissible, rule, a.Unfolded(pair[1], site_tensor.SiteTensorOnDef)))
									unchanged := a.Have(
										"Replacing a label by itself has no effect",
										"(λt:(num → real). COND(t = s, y(s), y(t))) = y",
										Derive(func(a *Argument) {
											a.Do(Funext())
											a.Do(Basic())
											a.Fix()
											a.Fix()
											a.Cases(a.TermAs[Bool]("t = s"))
											a.When(
												"The site is the one being updated",
												func(a *Argument, position Fact) {
													a.Do(By(Normalized, position))
												})
											a.Otherwise(
												"At any other site the label is untouched",
												func(a *Argument, position Fact) {
													a.Do(By(position))
												})
										}))
									zero := a.Have(
										"Zero is a permitted weight",
										"K.zero ∈ K.carrier",
										By(comm_ring.ZeroIn.Read(field.RingOn.Read(scalar))))
									oneZero := a.Have(
										"The two weights act by identity and annihilation",
										"K.mul(K.one, Z(e).coeff(y)) = Z(e).coeff(y) ∧ K.mul(K.zero, Z(e).coeff(y)) = K.zero",
										By(
											value,
											At(ring.OneMulOn.Read(comm_ring.RingOn.Read(field.RingOn.Read(scalar))), a.Term("Z(e).coeff(y)")),
											At(comm_ring.MulLeftZeroOn.Read(field.RingOn.Read(scalar)), a.Term("Z(e).coeff(y)"))))
									entry := a.Have(
										"Compute the singleton summand",
										"K.mul(COND(P(y(s)), K.one, K.zero), Z(e).coeff(λt:(num → real). COND(t = s, y(s), y(t)))) ∈ "+
											"K.carrier ∧ "+
											"X(e).coeff(y) = "+
											"K.mul(COND(P(y(s)), K.one, K.zero), Z(e).coeff(λt:(num → real). COND(t = s, y(s), y(t))))",
										By(unchanged, zero, value, rule, oneZero))
									singleton := a.Have(
										"The singleton contains its chosen index",
										"{0} ⊆ {0} ∧ 0 ∈ {0}",
										BySets())
									a.Do(By(
										entry,
										singleton,
										At(
											finite_sum.ModuleSumSingle.Read(comm_ring.AddMonoidOn.Read(field.RingOn.Read(scalar))),
											a.Term("{0}"),
											a.Term("0"),
											a.Term(
												"λj:num. "+
													"    K.mul(COND(P(y(s)), K.one, K.zero), Z(e).coeff(λt:(num → real). COND(t = s, y(s), y(t))))"))))
								}))
							a.Do(By(finite, rows, tensors, middle[0], weights, active, valuation, rowRule))
						})
					a.Otherwise(
						"An empty index family restricts vacuously",
						func(a *Argument, position Fact) {
							a.Do(By(
								Normalized,
								position,
								middle[0],
								At(simultaneous_restriction.SimultaneousRestrictionRefl, K, ν, A, E, X, Z)))
						})
				}))
			a.Do(By(
				restriction,
				previous,
				At(simultaneous_restriction.SimultaneousRestrictionCompose, K, ν, A, E, X, Z, Y)))
		})
		oneDegree := ctx.Lemma(Statement{
			Binders: "∀K:field_ops(rational_function(complex)). " +
				"∀ν:(rational_function(complex) → real). " +
				"∀A:set(num → real). " +
				"∀E:set(num → num). " +
				"∀s:(num → real). " +
				"∀C:cone_context(rational_function(complex)). " +
				"∀l d:num. " +
				"∀L:set(num). " +
				"∀J:set(num → real). " +
				"∀w:((num → real) → (num → num) → rational_function(complex)). " +
				"∀Y:((num → num) → site_tensor(rational_function(complex), num → real)).",
			Hypotheses: []string{
				"∀y:((num → real) → num → num). " +
					"    module_sum(K.mul, K.one, J, λs:(num → real). w(s, y(s))) ∈ K.carrier",
				"ultrametric_log_abs(K, ν)",
				"(∀e:(num → num). e ∈ E ⇒ site_tensor_on(field_ring(K), A, (Y)(e))) ∧ " +
					"(∀e f:(num → num). e ∈ E ∧ f ∈ E ⇒ (Y)(e).labels = (Y)(f).labels)",
				"s ∈ A",
				"∀j:num. j ∈ L ⇒ C.site(j) = s",
				"simultaneous_restriction(K, " +
					"    ν, " +
					"    A, " +
					"    E, " +
					"    λe:(num → num). " +
					"        site_tensor_of(cone_term(K, cone_truncate(K, l, C), e).labels, " +
					"            λy:((num → real) → num → num). " +
					"                K.mul(module_sum(K.mul, K.one, J, λs:(num → real). w(s, y(s))), " +
					"                    cone_term(K, cone_truncate(K, l, C), e).coeff(y))), " +
					"    Y)",
			},
			Conclusion: "simultaneous_restriction(K, " +
				"    ν, " +
				"    A, " +
				"    E, " +
				"    λe:(num → num). " +
				"        site_tensor_of(cone_term(K, cone_truncate(K, l, degree_block(K, C, L, d)), e).labels, " +
				"            λy:((num → real) → num → num). " +
				"                K.mul(module_sum(K.mul, K.one, J, λs:(num → real). w(s, y(s))), " +
				"                    cone_term(K, cone_truncate(K, l, degree_block(K, C, L, d)), e).coeff(y))), " +
				"    Y)",
		}, func(
			a *Argument,
			K *Expr[FieldOps[Set[Prod[Fun[Fun[Nat, Nat], Complex], Fun[Fun[Nat, Nat], Complex]]]]],
			ν *Arrow[Set[Prod[Fun[Fun[Nat, Nat], Complex], Fun[Fun[Nat, Nat], Complex]]], Real],
			A *Expr[Set[Fun[Nat, Real]]],
			E *Expr[Set[Fun[Nat, Nat]]],
			s *Arrow[Nat, Real],
			C *Expr[ConeContext[Set[Prod[Fun[Fun[Nat, Nat], Complex], Fun[Fun[Nat, Nat], Complex]]]]],
			l, d *Expr[Nat],
			L *Expr[Set[Nat]],
			J *Expr[Set[Fun[Nat, Real]]],
			w *Arrow2[Fun[Nat, Real], Fun[Nat, Nat], Set[Prod[Fun[Fun[Nat, Nat], Complex], Fun[Fun[Nat, Nat], Complex]]]],
			Y *Arrow[Fun[Nat, Nat], SiteTensor[Set[Prod[Fun[Fun[Nat, Nat], Complex], Fun[Fun[Nat, Nat], Complex]]], Fun[Nat, Real]]],
			scalars, valuation, target, active, common, previous Fact,
		) {
			targetParts := a.Conjuncts(
				target,
				"The final tensors are valid",
				"The final labels are uniform")
			mask := a.Have(
				"Testing this degree is a predicate on the label at one site",
				Statement{
					Binders:    "∀e:(num → num).",
					Hypotheses: []string{"e ∈ E"},
					Conclusion: "(λe:(num → num). " +
						"    site_tensor_of(cone_term(K, cone_truncate(K, l, degree_block(K, C, L, d)), e).labels, " +
						"        λy:((num → real) → num → num). " +
						"            K.mul(module_sum(K.mul, K.one, J, λs:(num → real). w(s, y(s))), " +
						"                cone_term(K, cone_truncate(K, l, degree_block(K, C, L, d)), e).coeff(y))))( " +
						"    e).labels = " +
						"(λe:(num → num). " +
						"    site_tensor_of(cone_term(K, cone_truncate(K, l, C), e).labels, " +
						"        λy:((num → real) → num → num). " +
						"            K.mul(module_sum(K.mul, K.one, J, λs:(num → real). w(s, y(s))), " +
						"                cone_term(K, cone_truncate(K, l, C), e).coeff(y))))(e).labels ∧ " +
						"(∀y:((num → real) → num → num). " +
						"    (λe:(num → num). " +
						"        site_tensor_of(cone_term(K, cone_truncate(K, l, degree_block(K, C, L, d)), e).labels, " +
						"            λy:((num → real) → num → num). " +
						"                K.mul(module_sum(K.mul, K.one, J, λs:(num → real). w(s, y(s))), " +
						"                    cone_term(K, cone_truncate(K, l, degree_block(K, C, L, d)), e).coeff(y))))( " +
						"        e).coeff(y) = " +
						"    COND((λu:(num → num). (Σ_{j ∈ L} u(num_pair(j, 0))) = d)(y(s)), " +
						"        (λe:(num → num). " +
						"            site_tensor_of(cone_term(K, cone_truncate(K, l, C), e).labels, " +
						"                λy:((num → real) → num → num). " +
						"                    K.mul(module_sum(K.mul, K.one, J, λs:(num → real). w(s, y(s))), " +
						"                        cone_term(K, cone_truncate(K, l, C), e).coeff(y))))(e).coeff(y), " +
						"        K.zero))",
				},
				Derive(func(a *Argument) {
					a.Fix()
					a.Assume()
					a.Do(SplitConj(Case(
						"The mask keeps the labels",
						Derive(func(a *Argument) {
							a.Do(Simp(
								Fwd(cone_context.ConeTermDef),
								Fwd(cone_context.ConeTruncateDef),
								Fwd(cone_context.ConeBodyDef),
								Fwd(cone_context.ConeSiteDef),
								Fwd(window_penalty.DegreeBlockDef),
								Fwd(index_placement.SiteGroupDef),
								Fwd(tensor_family.SiteTruncateDef),
								Fwd(site_tensor.SiteLabelsDef),
								Fwd(site_tensor.SiteCoeffDef)))
							a.Do(Basic())
						})), Case(
						"The coefficient is kept precisely at the prescribed degree",
						Derive(func(a *Argument) {
							a.Fix()
							a.Do(Simp(
								Fwd(cone_context.ConeTermDef),
								Fwd(cone_context.ConeTruncateDef),
								Fwd(cone_context.ConeBodyDef),
								Fwd(cone_context.ConeSiteDef),
								Fwd(window_penalty.DegreeBlockDef),
								Fwd(index_placement.SiteGroupDef),
								Fwd(tensor_family.SiteTruncateDef),
								Fwd(site_tensor.SiteLabelsDef),
								Fwd(site_tensor.SiteCoeffDef)))
							degree := a.Have(
								"All selected legs are read at this same site",
								"(Σ_{j ∈ L} y(C.site(j), num_pair(j, 0))) = (Σ_{j ∈ L} y(s, num_pair(j, 0)))",
								By(
									common,
									At(
										nat_sum.Congruence,
										L,
										a.Term("λj:num. y(C.site(j), num_pair(j, 0))"),
										a.Term("λj:num. y(s, num_pair(j, 0))"))))
							zero := a.Have(
								"A discarded coefficient stays zero after weighting",
								"K.mul(module_sum(K.mul, K.one, J, λs:(num → real). w(s, y(s))), K.zero) = K.zero",
								By(
									At(scalars, a.Term("y")),
									At(
										comm_ring.MulRightZeroOn.Read(field.RingOn.Read(ultrametric_log_abs.LogAbsField.Read(valuation))),
										a.Term("module_sum(K.mul, K.one, J, λs:(num → real). w(s, y(s)))"))))
							a.Do(degree.Rw())
							a.Fix()
							a.Cases(a.TermAs[Bool]("d = (Σ_{j ∈ L} y(s, num_pair(j, 0)))"))
							a.When(
								"Retain this degree",
								func(a *Argument, position Fact) {
									a.Do(By(zero, position))
								})
							a.Otherwise(
								"Send every other degree to zero",
								func(a *Argument, position Fact) {
									a.Do(By(zero, position))
								})
						}))))
				}))
			project := a.Simplified(GroupPremises(
				targetParts[1],
				mask,
				targetParts[0],
				active,
				valuation,
				previous,
				At(
					maskRows,
					K,
					ν,
					A,
					E,
					s,
					a.Term(
						"λe:(num → num). "+
							"    site_tensor_of(cone_term(K, cone_truncate(K, l, degree_block(K, C, L, d)), e).labels, "+
							"        λy:((num → real) → num → num). "+
							"            K.mul(module_sum(K.mul, K.one, J, λs:(num → real). w(s, y(s))), "+
							"                cone_term(K, cone_truncate(K, l, degree_block(K, C, L, d)), e).coeff(y)))"),
					Y,
					a.Term(
						"λe:(num → num). "+
							"    site_tensor_of(cone_term(K, cone_truncate(K, l, C), e).labels, "+
							"        λy:((num → real) → num → num). "+
							"            K.mul(module_sum(K.mul, K.one, J, λs:(num → real). w(s, y(s))), "+
							"                cone_term(K, cone_truncate(K, l, C), e).coeff(y)))"),
					a.Term("λu:(num → num). (Σ_{j ∈ L} u(num_pair(j, 0))) = d"))))
			a.Do(By(project))
		})
		allDegrees := ctx.Lemma(Statement{
			Binders: "∀K:field_ops(rational_function(complex)). " +
				"∀ν:(rational_function(complex) → real). " +
				"∀C:cone_context(rational_function(complex)). " +
				"∀l N:num. " +
				"∀L:(num → set(num)). " +
				"∀d:(num → num). " +
				"∀R:(num → num → real). " +
				"∀A J:set(num → real). " +
				"∀E:set(num → num). " +
				"∀w:((num → real) → (num → num) → rational_function(complex)).",
			Hypotheses: []string{
				"∀y:((num → real) → num → num). " +
					"    module_sum(K.mul, K.one, J, λs:(num → real). w(s, y(s))) ∈ K.carrier",
				"ultrametric_log_abs(K, ν)",
				"∀i:num. i < N ⇒ R(i) ∈ A ∧ (∀j:num. j ∈ L(i) ⇒ C.site(j) = R(i))",
				"(∀e:(num → num). " +
					"    e ∈ E ⇒ " +
					"    site_tensor_on(field_ring(K), " +
					"        A, " +
					"        (λe:(num → num). " +
					"            site_tensor_of(cone_term(K, cone_truncate(K, l, C), e).labels, " +
					"                λy:((num → real) → num → num). " +
					"                    K.mul(module_sum(K.mul, K.one, J, λs:(num → real). w(s, y(s))), " +
					"                        cone_term(K, cone_truncate(K, l, C), e).coeff(y))))(e))) ∧ " +
					"(∀e f:(num → num). " +
					"    e ∈ E ∧ f ∈ E ⇒ " +
					"    (λe:(num → num). " +
					"        site_tensor_of(cone_term(K, cone_truncate(K, l, C), e).labels, " +
					"            λy:((num → real) → num → num). " +
					"                K.mul(module_sum(K.mul, K.one, J, λs:(num → real). w(s, y(s))), " +
					"                    cone_term(K, cone_truncate(K, l, C), e).coeff(y))))(e).labels = " +
					"    (λe:(num → num). " +
					"        site_tensor_of(cone_term(K, cone_truncate(K, l, C), e).labels, " +
					"            λy:((num → real) → num → num). " +
					"                K.mul(module_sum(K.mul, K.one, J, λs:(num → real). w(s, y(s))), " +
					"                    cone_term(K, cone_truncate(K, l, C), e).coeff(y))))(f).labels)",
			},
			Conclusion: "simultaneous_restriction(K, " +
				"    ν, " +
				"    A, " +
				"    E, " +
				"    λe:(num → num). " +
				"        site_tensor_of( " +
				"            cone_term(K, cone_truncate(K, l, multidegree_block(K, C, L, d, N)), e).labels, " +
				"            λy:((num → real) → num → num). " +
				"                K.mul(module_sum(K.mul, K.one, J, λs:(num → real). w(s, y(s))), " +
				"                    cone_term(K, " +
				"                        cone_truncate(K, l, multidegree_block(K, C, L, d, N)), " +
				"                        e).coeff(y))), " +
				"    λe:(num → num). " +
				"        site_tensor_of(cone_term(K, cone_truncate(K, l, C), e).labels, " +
				"            λy:((num → real) → num → num). " +
				"                K.mul(module_sum(K.mul, K.one, J, λs:(num → real). w(s, y(s))), " +
				"                    cone_term(K, cone_truncate(K, l, C), e).coeff(y))))",
		}, func(
			a *Argument,
			K *Expr[FieldOps[Set[Prod[Fun[Fun[Nat, Nat], Complex], Fun[Fun[Nat, Nat], Complex]]]]],
			ν *Arrow[Set[Prod[Fun[Fun[Nat, Nat], Complex], Fun[Fun[Nat, Nat], Complex]]], Real],
			C *Expr[ConeContext[Set[Prod[Fun[Fun[Nat, Nat], Complex], Fun[Fun[Nat, Nat], Complex]]]]],
			l, N *Expr[Nat],
			L *Arrow[Nat, Set[Nat]],
			d *Arrow[Nat, Nat],
			R *Arrow2[Nat, Nat, Real],
			A, J *Expr[Set[Fun[Nat, Real]]],
			E *Expr[Set[Fun[Nat, Nat]]],
			w *Arrow2[Fun[Nat, Real], Fun[Nat, Nat], Set[Prod[Fun[Fun[Nat, Nat], Complex], Fun[Fun[Nat, Nat], Complex]]]],
			scalars, valuation, located, uniform Fact,
		) {
			uniformParts := a.Conjuncts(
				uniform,
				"The weighted tensors are valid",
				"The weighted labels are uniform")
			prefix := a.Have(
				"Project successive degrees while preserving all sites",
				Statement{
					Binders:    "∀i:num.",
					Hypotheses: []string{"i ≤ N"},
					Conclusion: "multidegree_block(K, C, L, d, i).site = C.site ∧ " +
						"simultaneous_restriction(K, " +
						"    ν, " +
						"    A, " +
						"    E, " +
						"    λe:(num → num). " +
						"        site_tensor_of( " +
						"            cone_term(K, cone_truncate(K, l, multidegree_block(K, C, L, d, i)), e).labels, " +
						"            λy:((num → real) → num → num). " +
						"                K.mul(module_sum(K.mul, K.one, J, λs:(num → real). w(s, y(s))), " +
						"                    cone_term(K, " +
						"                        cone_truncate(K, l, multidegree_block(K, C, L, d, i)), " +
						"                        e).coeff(y))), " +
						"    λe:(num → num). " +
						"        site_tensor_of(cone_term(K, cone_truncate(K, l, C), e).labels, " +
						"            λy:((num → real) → num → num). " +
						"                K.mul(module_sum(K.mul, K.one, J, λs:(num → real). w(s, y(s))), " +
						"                    cone_term(K, cone_truncate(K, l, C), e).coeff(y))))",
				},
				Derive(func(a *Argument) {
					a.Fix()
					a.Induct("i")
					a.Base(
						"With no tests take the identity restriction",
						func(a *Argument) {
							a.Assume()
							a.Do(Simp(Fwd(window_penalty.MultidegreeBlockDef)))
							a.Do(SplitConj(Case(
								"The sites agree",
								Refl()), Case(
								"Use the identity restriction",
								By(
									uniformParts[0],
									At(
										simultaneous_restriction.SimultaneousRestrictionRefl,
										K,
										ν,
										A,
										E,
										a.Term(
											"λe:(num → num). "+
												"    site_tensor_of(cone_term(K, cone_truncate(K, l, C), e).labels, "+
												"        λy:((num → real) → num → num). "+
												"            K.mul(module_sum(K.mul, K.one, J, λs:(num → real). w(s, y(s))), "+
												"                cone_term(K, cone_truncate(K, l, C), e).coeff(y)))"),
										a.Term(
											"λe:(num → num). "+
												"    site_tensor_of(cone_term(K, cone_truncate(K, l, C), e).labels, "+
												"        λy:((num → real) → num → num). "+
												"            K.mul(module_sum(K.mul, K.one, J, λs:(num → real). w(s, y(s))), "+
												"                cone_term(K, cone_truncate(K, l, C), e).coeff(y)))"))))))
						})
					a.Step(
						"Impose the next test at its common site",
						func(a *Argument, previous Fact) {
							bound := a.Assume()
							bounds := a.Have(
								"The new index and the preceding length are in range",
								"i ≤ N ∧ i < N",
								ByArith(bound))
							earlier := a.Have(
								"Apply the induction hypothesis to the preceding degrees",
								"multidegree_block(K, C, L, d, i).site = C.site ∧ "+
									"simultaneous_restriction(K, "+
									"    ν, "+
									"    A, "+
									"    E, "+
									"    λe:(num → num). "+
									"        site_tensor_of( "+
									"            cone_term(K, cone_truncate(K, l, multidegree_block(K, C, L, d, i)), e).labels, "+
									"            λy:((num → real) → num → num). "+
									"                K.mul(module_sum(K.mul, K.one, J, λs:(num → real). w(s, y(s))), "+
									"                    cone_term(K, "+
									"                        cone_truncate(K, l, multidegree_block(K, C, L, d, i)), "+
									"                        e).coeff(y))), "+
									"    λe:(num → num). "+
									"        site_tensor_of(cone_term(K, cone_truncate(K, l, C), e).labels, "+
									"            λy:((num → real) → num → num). "+
									"                K.mul(module_sum(K.mul, K.one, J, λs:(num → real). w(s, y(s))), "+
									"                    cone_term(K, cone_truncate(K, l, C), e).coeff(y))))",
								By(previous, bounds))
							common := a.Have(
								"The next set of legs still lies over the required site",
								"R(i) ∈ A ∧ (∀j:num. j ∈ L(i) ⇒ multidegree_block(K, C, L, d, i).site(j) = R(i))",
								By(bounds, At(located, a.Term("i")), earlier))
							successor := a.Have(
								"The successor projection imposes one more degree",
								"multidegree_block(K, C, L, d, suc(i)) = "+
									"degree_block(K, multidegree_block(K, C, L, d, i), L(i), d(i))",
								Derive(func(a *Argument) {
									a.Do(Simp(Fwd(window_penalty.MultidegreeBlockDef)))
									a.Do(Basic())
								}))
							a.Do(successor.Rw())
							a.Do(SplitConj(Case(
								"The new test does not move sites",
								Derive(func(a *Argument) {
									a.Do(Simp(Fwd(window_penalty.DegreeBlockDef), Fwd(cone_context.ConeSiteDef)))
									a.Do(By(earlier))
								})), Case(
								"Apply the one degree restriction",
								Derive(func(a *Argument) {
									project := a.Simplified(GroupPremises(
										scalars,
										uniformParts[1],
										uniformParts[0],
										valuation,
										earlier,
										common,
										At(
											oneDegree,
											K,
											ν,
											A,
											E,
											a.Term("R(i)"),
											a.Term("multidegree_block(K, C, L, d, i)"),
											l,
											a.Term("d(i)"),
											a.Term("L(i)"),
											J,
											w,
											a.Term(
												"λe:(num → num). "+
													"    site_tensor_of(cone_term(K, cone_truncate(K, l, C), e).labels, "+
													"        λy:((num → real) → num → num). "+
													"            K.mul(module_sum(K.mul, K.one, J, λs:(num → real). w(s, y(s))), "+
													"                cone_term(K, cone_truncate(K, l, C), e).coeff(y)))"))))
									a.Do(By(project))
								}))))
						})
				}))
			a.Do(ByArith(At(prefix, N)))
		})
		return ctx.Theorem(headline, func(
			a *Argument,
			S *Expr[WindowSystem[D]],
			z *Expr[D],
			U *Arrow2[Nat, D, Set[Prod[Fun[Fun[Nat, Nat], Complex], Fun[Fun[Nat, Nat], Complex]]]],
			I1, I2 *Expr[Prod[Real, Real]],
			k, s, n, l *Expr[Nat],
			g *Expr[Real],
			d *Arrow2[Nat, Nat, Nat],
			r *Expr[Real],
			ι *Arrow[Fun[Nat, Real], Nat],
			A, J *Expr[Set[Fun[Nat, Real]]],
			T *Expr[ConeContext[Set[Prod[Fun[Fun[Nat, Nat], Complex], Fun[Fun[Nat, Nat], Complex]]]]],
			γ *Arrow[Fun[Nat, Real], Set[Prod[Fun[Fun[Nat, Nat], Complex], Fun[Fun[Nat, Nat], Complex]]]],
			B *Expr[Nat],
			ω *Arrow2[Fun[Nat, Real], Fun[Nat, Nat], Set[Prod[Fun[Fun[Nat, Nat], Complex], Fun[Fun[Nat, Nat], Complex]]]],
			price, identify, grid, bounded, subset, definition, bases, weightedValid, weightedLabels Fact,
		) {
			absolute := a.Have(
				"Read the logarithmic absolute value from the functional",
				"ultrametric_log_abs(window_field(S, z), window_valuation(S, z))",
				By(tensor_functional.TensorFunctionalValuation.Read(price)))
			finite := a.Have(
				"The active grid is finite",
				"finite(J)",
				By(bounded, subset, At(finite_set.FiniteSubset, J, A)))
			weights := a.Have(
				"Every diagonal product is a scalar",
				"∀y:((num → real) → num → num). "+
					"    module_sum(window_field(S, z).mul, "+
					"        window_field(S, z).one, "+
					"        J, "+
					"        λv:(num → real). ω(v, y(v))) ∈ "+
					"    window_field(S, z).carrier",
				Derive(func(a *Argument) {
					a.Fix()
					power := a.Have(
						"Each factor is a power of a scalar",
						"∀v:(num → real). v ∈ J ⇒ ω(v, y(v)) ∈ window_field(S, z).carrier",
						Derive(func(a *Argument) {
							a.Fix()
							active := a.Assume()
							a.Do(By(
								active,
								At(bases, a.Term("v")),
								definition,
								At(
									comm_monoid.PowIn.Read(
										comm_ring.MulMonoidOn.Read(field.RingOn.Read(ultrametric_log_abs.LogAbsField.Read(absolute)))),
									a.Term("γ(v)"),
									a.Term(
										"Σ_{c<n} conv_gain(k, B, λi:num. y(v, num_pair(c * conv_leg_count(k, s) + conv_leg(k, s, i, ι(v)) + 1, 0)))"))))
						}))
					a.Do(By(
						finite,
						power,
						At(
							finite_sum.ModuleSumIn.Read(
								comm_ring.MulMonoidOn.Read(field.RingOn.Read(ultrametric_log_abs.LogAbsField.Read(absolute)))),
							J,
							a.Term("λv:(num → real). ω(v, y(v))"))))
				}))
			located := a.Simplified(GroupPremises(grid, At(blockSites, S, z, U, I1, I2, k, s, n, g, r, A)))
			project := a.Simplified(GroupPremises(
				weights,
				weightedLabels,
				weightedValid,
				located,
				absolute,
				At(
					allDegrees,
					a.Term("window_field(S, z)"),
					a.Term("window_valuation(S, z)"),
					a.Term("cone_copies(window_field(S, z), conv_inputs(S, z, U, I₁, I₂, k, s, g), n)"),
					l,
					a.Term("conv_query_count(k, s)"),
					a.Term("λq:num. {c * conv_leg_count(k, s) + 2 * k + 3 * q + 1 | c:num | c < n}"),
					a.Term("λq:num. d(div(q, s + 1), rem(q, s + 1))"),
					a.Term("λq:num. conv_depth(g, rem(q, s + 1))"),
					A,
					J,
					a.Term("cone_assignments(T)"),
					ω)))
			a.Do(identify.Rw())
			a.Do(By(project))
		})
	}),
})}
