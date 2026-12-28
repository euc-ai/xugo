package convolution_window

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_div_mod"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/index_placement"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	"github.com/euc-ai/xugo/library/registry"
)

// AttachedSites — the sites of the legs of the attached list of
// a block, read by triples: the legs of the input list keep their sites,
// and each output query and each auxiliary power query puts its tap and
// its coefficient leg at the origin and its power leg at the depth of its
// line. The site map of AttachedLegs is read at each leg, whose
// place in its triple is its remainder by three past the start of its list.
var AttachedSites = attachedSitesThm{family.Add(registry.ProofEntry{
	Name: "AttachedSites",
	Key:  "prop_91e881b347ab9979",
	Build: family.Theorem(Statement{
		Binders: "∀S:window_system(D). " +
			"∀z:D. " +
			"∀U W:(num → D → rational_function(complex)). " +
			"∀I₁ I₂:prod(real, real). " +
			"∀k s:num. " +
			"∀g:real.",
		Conclusion: "(∀i:num. i < conv_leg_count(k, s) ⇒ «attached».site(i) = «inputs».site(i)) ∧ " +
			"(∀r:num. " +
			"    r < conv_output_count(k, s) ⇒ " +
			"    «attached».site(conv_leg_count(k, s) + 3 * r) = depth_site(&0) ∧ " +
			"    «attached».site(conv_leg_count(k, s) + 3 * r + 1) = conv_depth(g, rem(r, s)) ∧ " +
			"    «attached».site(conv_leg_count(k, s) + 3 * r + 2) = depth_site(&0)) ∧ " +
			"(∀r:num. " +
			"    r < 2 * k * s ⇒ " +
			"    «attached».site(«auxiliaryStart» + 3 * r) = depth_site(&0) ∧ " +
			"    «attached».site(«auxiliaryStart» + 3 * r + 1) = conv_depth(g, rem(r, s)) ∧ " +
			"    «attached».site(«auxiliaryStart» + 3 * r + 2) = depth_site(&0))",
		Abbrev: Abbrev{
			{Name: "inputs", Text: "conv_inputs(S, z, U, I₁, I₂, k, s, g)"},
			{Name: "attached", Text: "conv_attached(S, z, U, W, I₁, I₂, k, s, g)"},
			{Name: "auxiliaryStart", Text: "conv_leg_count(k, s) + 3 * conv_output_count(k, s)"},
			{Name: "attachedLegs", Text: "«auxiliaryStart» + 3 * (2 * k * s)"},
		},
	}, func(a *Argument, S, z, U, W, I1, I2, k, s, g *TermWrapper) {
		legs := a.Conjuncts(
			At(AttachedLegs, S, z, U, W, I1, I2, k, s, g),
			"Count the input legs",
			"Locate an input leg and read its labels",
			"Beyond the input legs",
			"Count the attached legs",
			"Locate an attached leg and read its labels",
			"Beyond the attached legs")
		a.Do(SplitConj(Case(
			"The input legs keep their sites and the output triples are located",
			Derive(func(a *Argument) {
				a.Do(SplitConj(Case(
					"The legs of the input list keep their sites",
					Derive(func(a *Argument) {
						a.Fix()
						inRange := a.Assume()
						below := a.Have(
							"An input leg is a leg of the attached list",
							"i < «attachedLegs»",
							Derive(func(a *Argument) {
								a.Do(Simp(Fwd(ConvLegCountDef), Fwd(ConvOutputCountDef)))
								a.Do(ByArith(a.Unfolded(inRange, ConvLegCountDef)))
							}))
						a.Do(By(
							At(legs[1], a.Term("i"), a.Term("λr:num. 0")),
							At(legs[4], a.Term("i"), a.Term("λr:num. 0")),
							inRange,
							below))
					})), Case(
					"Locate the legs of an output triple",
					Derive(func(a *Argument) {
						a.Fix()
						outputRange := a.Assume()
						output := a.Have(
							"Place the three legs of the output query among the attached legs",
							"conv_leg_count(k, s) + 3 * r + 2 < «attachedLegs» ∧ "+
								"¬(conv_leg_count(k, s) + 3 * r < 2 * k) ∧ "+
								"¬(conv_leg_count(k, s) + 3 * r < conv_leg_count(k, s)) ∧ "+
								"conv_leg_count(k, s) + 3 * r + 2 < «auxiliaryStart» ∧ "+
								"rem(conv_leg_count(k, s) + 3 * r - conv_leg_count(k, s), 3) = 0 ∧ "+
								"rem(conv_leg_count(k, s) + 3 * r + 1 - conv_leg_count(k, s), 3) = 1 ∧ "+
								"div(conv_leg_count(k, s) + 3 * r + 1 - conv_leg_count(k, s), 3) = r ∧ "+
								"rem(conv_leg_count(k, s) + 3 * r + 2 - conv_leg_count(k, s), 3) = 2",
							Derive(func(a *Argument) {
								a.Do(Simp(Fwd(ConvLegCountDef), Fwd(ConvOutputCountDef)))
								a.Do(ByArith(a.Unfolded(outputRange, ConvOutputCountDef)))
							}))
						a.Do(ByArith(
							output,
							At(legs[4], a.Term("conv_leg_count(k, s) + 3 * r"), a.Term("λi:num. 0")),
							At(legs[4], a.Term("conv_leg_count(k, s) + 3 * r + 1"), a.Term("λi:num. 0")),
							At(legs[4], a.Term("conv_leg_count(k, s) + 3 * r + 2"), a.Term("λi:num. 0"))))
					}))))
			})), Case(
			"Locate the legs of an auxiliary triple",
			Derive(func(a *Argument) {
				a.Fix()
				auxiliaryRange := a.Assume()
				auxiliary := a.Have(
					"Place the three legs of the auxiliary query among the attached legs",
					"«auxiliaryStart» + 3 * r + 2 < «attachedLegs» ∧ "+
						"¬(«auxiliaryStart» + 3 * r < 2 * k) ∧ "+
						"¬(«auxiliaryStart» + 3 * r < conv_leg_count(k, s)) ∧ "+
						"¬(«auxiliaryStart» + 3 * r < «auxiliaryStart») ∧ "+
						"rem(«auxiliaryStart» + 3 * r - «auxiliaryStart», 3) = 0 ∧ "+
						"rem(«auxiliaryStart» + 3 * r + 1 - «auxiliaryStart», 3) = 1 ∧ "+
						"div(«auxiliaryStart» + 3 * r + 1 - «auxiliaryStart», 3) = r ∧ "+
						"rem(«auxiliaryStart» + 3 * r + 2 - «auxiliaryStart», 3) = 2",
					Derive(func(a *Argument) {
						a.Do(Simp(Fwd(ConvLegCountDef), Fwd(ConvOutputCountDef)))
						a.Do(ByArith(auxiliaryRange))
					}))
				a.Do(ByArith(
					auxiliary,
					At(legs[4], a.Term("«auxiliaryStart» + 3 * r"), a.Term("λi:num. 0")),
					At(legs[4], a.Term("«auxiliaryStart» + 3 * r + 1"), a.Term("λi:num. 0")),
					At(legs[4], a.Term("«auxiliaryStart» + 3 * r + 2"), a.Term("λi:num. 0"))))
			}))))
	}),
})}

// SourceLabels — the coefficient of the truncated attached term
// at site labels whose origin column is a packed column Φ(q, d) is the
// coefficient of the attached list's body at the number labels these site
// labels carry leg by leg, and every output power exponent read from the
// labels lies below the truncation level: a label of the truncated list is
// a residue label, a number label below the level or the zero label, so it
// is the number label of its zeroth entry, and the power leg of an output
// query carries the labels below the level at the depth of its line.
var SourceLabels = sourceLabelsThm{family.Add(registry.ProofEntry{
	Name: "SourceLabels",
	Key:  "prop_167f5999b139b80f",
	Build: family.Sections(Statement{
		Binders: "∀S:window_system(D). " +
			"∀z:D. " +
			"∀U W:(num → D → rational_function(complex)). " +
			"∀I₁ I₂:prod(real, real). " +
			"∀k s:num. " +
			"∀g:real. " +
			"∀L:num. " +
			"∀Φ:((num → num) → (num → num) → num → num). " +
			"∀e q:(num → num). " +
			"∀y:((num → real) → num → num). " +
			"∀d:(num → num).",
		Hypotheses: []string{
			"finite(window_group(S, z).carrier)",
			"Φ(q, d) ∈ «term».labels(depth_site(&0))",
			"∀v:(num → real). v ≠ depth_site(&0) ⇒ y(v) ∈ «term».labels(v)",
			"&0 < g",
		},
		Conclusion: "«term».coeff(«labels») = " +
			"«attached».body(e).coeff(λi:num. " +
			"        COND(i < «attachedLegs», " +
			"            number_label(«labels»(«attached».site(i), num_pair(i, 0))), " +
			"            λj:num. 0)) ∧ " +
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
			{Name: "residues", Text: "{number_label(a) | a:num | a ∈ S.ring(z).carrier}"},
			{Name: "attachedAlphabet", Text: "λn:num. λi:num. " +
				"    COND(i < 2 * k, " +
				"        «residues», " +
				"        COND(i < conv_leg_count(k, s), " +
				"            COND(rem(i - 2 * k, 3) = 0, «residues», number_labels(n)), " +
				"            COND(i < «auxiliaryStart», " +
				"                COND(rem(i - conv_leg_count(k, s), 3) = 0, «residues», number_labels(n)), " +
				"                COND(i < «attachedLegs», " +
				"                    COND(rem(i - «auxiliaryStart», 3) = 0, «residues», number_labels(n)), " +
				"                    {λj:num. 0}))))"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		outputLabels := ctx.Lemma(Statement{
			Binders: "∀S:window_system(D). " +
				"∀z:D. " +
				"∀k s:num. " +
				"∀L:num. " +
				"∀H:cone_context(rational_function(complex)). " +
				"∀e:(num → num).",
			Hypotheses: []string{
				"∀i:num. cone_truncate(window_field(S, z), L, H).body(e).labels(i) = «attachedAlphabet»(L, i)",
			},
			Conclusion: "∀r:num. " +
				"    r < conv_output_count(k, s) ⇒ " +
				"    cone_truncate(window_field(S, z), L, H).body(e).labels(conv_leg_count(k, s) + 3 * r + 1) = " +
				"    number_labels(L)",
		}, func(a *Argument, S, z, k, s, L, H, e *TermWrapper, basis Fact) {
			a.Fix()
			position := a.Assume()
			index := a.Have(
				"The power leg of the output query lies in the output group",
				"conv_leg_count(k, s) + 3 * r + 1 < «auxiliaryStart» ∧ "+
					"rem(conv_leg_count(k, s) + 3 * r + 1 - conv_leg_count(k, s), 3) = 1 ∧ "+
					"¬(conv_leg_count(k, s) + 3 * r + 1 < 2 * k) ∧ "+
					"¬(conv_leg_count(k, s) + 3 * r + 1 < conv_leg_count(k, s))",
				Derive(func(a *Argument) {
					a.Do(Simp(Fwd(ConvLegCountDef), Fwd(ConvOutputCountDef)))
					a.Do(ByArith(a.Unfolded(position, ConvOutputCountDef)))
				}))
			a.Do(Simp(Fwd(basis), Fwd(index)))
			a.Do(ByArith())
		})
		numberEntries := ctx.Lemma(Statement{
			Binders: "∀S:window_system(D). " +
				"∀z:D. " +
				"∀U W:(num → D → rational_function(complex)). " +
				"∀I₁ I₂:prod(real, real). " +
				"∀k s:num. " +
				"∀g:real. " +
				"∀L:num. " +
				"∀e:(num → num). " +
				"∀y:((num → real) → num → num).",
			Hypotheses: []string{
				"finite(window_group(S, z).carrier)",
				"∀v:(num → real). y(v) ∈ «term».labels(v)",
			},
			Conclusion: "«term».coeff(y) = " +
				"«attached».body(e).coeff(λi:num. " +
				"        COND(i < «attached».legs, " +
				"            number_label(y(«attached».site(i), num_pair(i, 0))), " +
				"            λj:num. 0))",
		}, func(a *Argument, S, z, U, W, I1, I2, k, s, g, L, e, y *TermWrapper, finiteGroup, labels Fact) {
			parts := a.Conjuncts(
				GroupPremises(finiteGroup, At(QueryLegs, S, z, U, W, I1, I2, k, s, g, L, L)),
				"Count the input legs",
				"Locate the input legs",
				"Identify the truncated input labels",
				"Count the attached legs",
				"Locate the attached legs",
				"Identify the truncated attached labels")
			alternatives := a.Have(
				"Every label set of the truncated list is one of three alphabets",
				"∀i:num. "+
					"    cone_truncate(window_field(S, z), L, «attached»).body(e).labels(i) = «residues» ∨ "+
					"    cone_truncate(window_field(S, z), L, «attached»).body(e).labels(i) = number_labels(L) ∨ "+
					"    cone_truncate(window_field(S, z), L, «attached»).body(e).labels(i) = {λj:num. 0}",
				Derive(func(a *Argument) {
					a.Fix()
					leg := a.Have(
						"Read the label set of this leg",
						"cone_truncate(window_field(S, z), L, «attached»).body(e).labels(i) = «attachedAlphabet»(L, i)",
						By(At(parts[5], a.Term("e"), a.Term("i"))))
					a.Cases(a.Term("i < conv_leg_count(k, s)"))
					a.When(
						"The leg belongs to the input list",
						func(a *Argument, condition Fact) {
							a.Cases(a.Term("COND(i < 2 * k, 0 = 0, rem(i - 2 * k, 3) = 0)"))
							a.When(
								"A tap carries the residue alphabet",
								func(a *Argument, tap Fact) {
									a.Do(By(leg, condition, tap))
								})
							a.Otherwise(
								"A number leg carries the labels below the level",
								func(a *Argument, tap Fact) {
									a.Do(By(leg, tap, condition))
								})
						})
					a.Otherwise(
						"The leg belongs to an attached triple or lies beyond the list",
						func(a *Argument, condition Fact) {
							pastInputs := a.Have(
								"The leg is past the input taps",
								"¬(i < 2 * k)",
								ByArith(a.Unfolded(condition, ConvLegCountDef)))
							a.Cases(a.Term(
								"COND(i < «auxiliaryStart», " +
									"    rem(i - conv_leg_count(k, s), 3) = 0, " +
									"    rem(i - «auxiliaryStart», 3) = 0)"))
							a.When(
								"A tap of an attached query carries the residue alphabet",
								func(a *Argument, tap Fact) {
									a.Cases(a.Term("i < «auxiliaryStart»"))
									a.When(
										"The tap belongs to an output query",
										func(a *Argument, outputs Fact) {
											a.Do(By(leg, pastInputs, condition, outputs, tap))
										})
									a.Otherwise(
										"The tap belongs to an auxiliary query, or the leg lies beyond the list",
										func(a *Argument, outputs Fact) {
											a.Cases(a.Term("i < «attachedLegs»"))
											a.When(
												"The tap belongs to an auxiliary query",
												func(a *Argument, auxiliaries Fact) {
													a.Do(By(leg, pastInputs, condition, outputs, auxiliaries, tap))
												})
											a.Otherwise(
												"Beyond the list only the zero label remains",
												func(a *Argument, auxiliaries Fact) {
													a.Do(By(leg, pastInputs, condition, outputs, auxiliaries, tap))
												})
										})
								})
							a.Otherwise(
								"A number leg of an attached query carries the labels below the level",
								func(a *Argument, tap Fact) {
									a.Cases(a.Term("i < «auxiliaryStart»"))
									a.When(
										"The leg belongs to an output query",
										func(a *Argument, outputs Fact) {
											a.Do(By(leg, pastInputs, condition, tap, outputs))
										})
									a.Otherwise(
										"The leg belongs to an auxiliary query, or lies beyond the list",
										func(a *Argument, outputs Fact) {
											a.Cases(a.Term("i < «attachedLegs»"))
											a.When(
												"The leg belongs to an auxiliary query",
												func(a *Argument, auxiliaries Fact) {
													a.Do(By(leg, pastInputs, condition, outputs, tap, auxiliaries))
												})
											a.Otherwise(
												"Beyond the list only the zero label remains",
												func(a *Argument, auxiliaries Fact) {
													a.Do(By(leg, pastInputs, condition, outputs, auxiliaries, tap))
												})
										})
								})
						})
				}))
			numeric := a.Have(
				"Every admissible label is the number label of its zeroth entry",
				Statement{
					Binders:    "∀i:num. ∀w:(num → num).",
					Hypotheses: []string{"w ∈ cone_truncate(window_field(S, z), L, «attached»).body(e).labels(i)"},
					Conclusion: "w = COND(i < «attached».legs, number_label(w(0)), λj:num. 0)",
				},
				Derive(func(a *Argument) {
					a.Fix()
					a.Fix()
					member := a.Assume()
					allowed := a.Have(
						"The label is a residue label, a number label below the level or the zero label",
						"w ∈ «residues» ∨ w ∈ number_labels(L) ∨ w ∈ {λj:num. 0}",
						Derive(func(a *Argument) {
							a.Do(At(alternatives, a.Term("i")).SplitDisj(LeftHolds(
								"The leg carries an alphabet of number labels",
								Given(func(a *Argument, live Fact) {
									a.Do(live.SplitDisj(LeftHolds(
										"The label is a residue label",
										Given(func(a *Argument, residue Fact) {
											a.Do(By(a.Simplified(member, Fwd(residue))))
										})), RightHolds(
										"The label is a number label below the level",
										Given(func(a *Argument, exponent Fact) {
											a.Do(By(a.Simplified(member, Fwd(exponent))))
										}))))
								})), RightHolds(
								"The label is the zero label",
								Given(func(a *Argument, zero Fact) {
									a.Do(By(a.Simplified(member, Fwd(zero))))
								}))))
						}))
					decoded := a.Have(
						"The label is the number label of its zeroth entry",
						"w = number_label(w(0))",
						By(At(NumberLabel, S, z, L, a.Term("w")), allowed))
					a.Cases(a.Term("i < «attached».legs"))
					a.When(
						"On a leg of the list the label is its number label",
						func(a *Argument, condition Fact) {
							a.Do(By(condition, decoded))
						})
					a.Otherwise(
						"Beyond the legs the label is the zero label",
						func(a *Argument, condition Fact) {
							outside := a.Have(
								"The index lies beyond every group of legs",
								"¬(i < 2 * k) ∧ ¬(i < conv_leg_count(k, s)) ∧ ¬(i < «auxiliaryStart») ∧ ¬(i < «attachedLegs»)",
								ByArith(condition, parts[3], At(ConvLegCountDef, k, s), At(ConvOutputCountDef, k, s)))
							zero := a.Have(
								"Only the zero label is available there",
								"w ∈ {λj:num. 0}",
								By(At(parts[5], a.Term("e"), a.Term("i")), member, outside))
							a.Do(BySets(zero, condition))
						})
				}))
			a.Do(By(
				At(NumberCoefficients, a.Term("window_field(S, z)"), a.Term("«attached»"), L, e, y),
				numeric,
				labels))
		})
		outputBound := ctx.Lemma(Statement{
			Binders: "∀S:window_system(D). " +
				"∀z:D. " +
				"∀k s:num. " +
				"∀g:real. " +
				"∀L:num. " +
				"∀H:cone_context(rational_function(complex)). " +
				"∀Φ:((num → num) → (num → num) → num → num). " +
				"∀e:(num → num). " +
				"∀y:((num → real) → num → num). " +
				"∀q d:(num → num).",
			Hypotheses: []string{
				"∀i:num. " +
					"    (λj:num. «labels»(H.site(i), num_pair(i, j))) ∈ " +
					"    cone_truncate(window_field(S, z), L, H).body(e).labels(i)",
				"∀r:num. " +
					"    r < conv_output_count(k, s) ⇒ " +
					"    H.site(conv_leg_count(k, s) + 3 * r + 1) = conv_depth(g, rem(r, s))",
				"∀r:num. " +
					"    r < conv_output_count(k, s) ⇒ " +
					"    cone_truncate(window_field(S, z), L, H).body(e).labels(conv_leg_count(k, s) + 3 * r + 1) = " +
					"    number_labels(L)",
				"∀j:num. conv_depth(g, j) ≠ depth_site(&0)",
			},
			Conclusion: "∀r:num. " +
				"    r < conv_output_count(k, s) ⇒ " +
				"    y(conv_depth(g, rem(r, s)), num_pair(conv_leg_count(k, s) + 3 * r + 1, 0)) < L",
		}, func(
			a *Argument,
			S, z, k, s, g, L, H, Φ, e, y, q, d *TermWrapper,
			unpacked, powerSites, powerLabels, apart Fact,
		) {
			a.Fix()
			position := a.Assume()
			basis := a.Have(
				"The label on the power leg is a number label below the level",
				"(λj:num. "+
					"    «labels»(H.site(conv_leg_count(k, s) + 3 * r + 1), "+
					"        num_pair(conv_leg_count(k, s) + 3 * r + 1, j))) ∈ "+
					"number_labels(L)",
				By(
					Normalized,
					At(unpacked, a.Term("conv_leg_count(k, s) + 3 * r + 1")),
					At(powerLabels, a.Term("r")),
					position))
			index := a.Have(
				"The label is the number label of an exponent below the level",
				"∃a:num. "+
					"    a < L ∧ "+
					"    (λj:num. "+
					"        «labels»(H.site(conv_leg_count(k, s) + 3 * r + 1), "+
					"            num_pair(conv_leg_count(k, s) + 3 * r + 1, j))) = "+
					"    number_label(a)",
				BySets(basis))
			_, exponent := a.Unpack(index)
			bound := a.Conjuncts(
				exponent,
				"The exponent lies below the level",
				"The label is its number label")
			a.Do(By(
				bound[0],
				bound[1],
				position,
				At(apart, a.Term("rem(r, s)")),
				At(powerSites, a.Term("r")),
				At(site_tensor.NumberLabelDef, a.Term("a"), a.Term("0"))))
		})
		return ctx.Theorem(headline, func(
			a *Argument,
			S, z, U, W, I1, I2, k, s, g, L, Φ, e, q, y, d *TermWrapper,
			finiteGroup, originColumn, elsewhere, spacing Fact,
		) {
			selection := a.Have(
				"After replacing the origin column every site label is admissible",
				"∀v:(num → real). «labels»(v) ∈ «term».labels(v)",
				Derive(func(a *Argument) {
					a.Fix()
					a.Cases(a.Term("v = depth_site(&0)"))
					a.When(
						"At the origin the packed column is admissible",
						func(a *Argument, condition Fact) {
							a.Do(By(condition, originColumn))
						})
					a.Otherwise(
						"Elsewhere the label is unchanged",
						func(a *Argument, condition Fact) {
							a.Do(By(condition, At(elsewhere, a.Term("v"))))
						})
				}))
			parts := a.Conjuncts(
				GroupPremises(finiteGroup, At(QueryLegs, S, z, U, W, I1, I2, k, s, g, L, L)),
				"Count the input legs",
				"Locate the input legs",
				"Identify the truncated input labels",
				"Count the attached legs",
				"Locate the attached legs",
				"Identify the truncated attached labels")
			sites := a.Conjuncts(
				At(AttachedSites, S, z, U, W, I1, I2, k, s, g),
				"The input legs keep their sites",
				"Locate the legs of the output triples",
				"Locate the legs of the auxiliary triples")
			outputs := a.Have(
				"The power leg of an output query carries the labels below the level",
				Statement{
					Binders:    "∀r:num.",
					Hypotheses: []string{"r < conv_output_count(k, s)"},
					Conclusion: "cone_truncate(window_field(S, z), L, «attached»).body(e).labels( " +
						"    conv_leg_count(k, s) + 3 * r + 1) = " +
						"number_labels(L)",
				},
				By(At(outputLabels, S, z, k, s, L, a.Term("«attached»"), e), At(parts[5], a.Term("e"))))
			apart := a.Have(
				"Every depth site lies away from the origin",
				"∀j:num. conv_depth(g, j) ≠ depth_site(&0)",
				Derive(func(a *Argument) {
					a.Fix()
					a.Do(Simp(Fwd(ConvDepthDef)))
					a.Do(By(At(PositiveSites, g, a.Term("j")), spacing))
				}))
			coefficient := a.Have(
				"Read the coefficient through the number labels of the legs",
				"«term».coeff(«labels») = "+
					"«attached».body(e).coeff(λi:num. "+
					"        COND(i < «attached».legs, "+
					"            number_label(«labels»(«attached».site(i), num_pair(i, 0))), "+
					"            λj:num. 0))",
				By(
					At(numberEntries, S, z, U, W, I1, I2, k, s, g, L, e, a.Term("«labels»")),
					finiteGroup,
					selection))
			unpacked := a.Have(
				"The site labels unpack to admissible labels on every leg",
				"∀i:num. "+
					"    (λj:num. «labels»(«attached».site(i), num_pair(i, j))) ∈ "+
					"    cone_truncate(window_field(S, z), L, «attached»).body(e).labels(i)",
				By(
					At(
						GroupedCoefficients,
						a.Term("window_field(S, z)"),
						a.Term("«attached»"),
						L,
						e,
						a.Term("«labels»")),
					selection))
			powerSites := a.Have(
				"The power leg of an output query sits at the depth of its line",
				Statement{
					Binders:    "∀r:num.",
					Hypotheses: []string{"r < conv_output_count(k, s)"},
					Conclusion: "«attached».site(conv_leg_count(k, s) + 3 * r + 1) = conv_depth(g, rem(r, s))",
				},
				Derive(func(a *Argument) {
					a.Fix()
					position := a.Assume()
					a.Do(By(At(sites[1], a.Term("r")), position))
				}))
			bounds := a.Have(
				"Every output exponent lies below the truncation level",
				Statement{
					Binders:    "∀r:num.",
					Hypotheses: []string{"r < conv_output_count(k, s)"},
					Conclusion: "y(conv_depth(g, rem(r, s)), num_pair(conv_leg_count(k, s) + 3 * r + 1, 0)) < L",
				},
				By(
					At(outputBound, S, z, k, s, g, L, a.Term("«attached»"), Φ, e, y, q, d),
					unpacked,
					powerSites,
					outputs,
					apart))
			a.Do(By(coefficient, parts[3], bounds))
		})
	}),
})}

// ColumnSlots — the entries of a packed column by leg: the taps
// of the inputs and of the input queries keep the entries of the source
// column, the coefficient legs of the input queries on the active lines are
// cleared and the one on the guard line is kept, the tap of an output query
// holds the convolution coefficient of the source letters and its
// coefficient leg the exponent assigned to it, the tap of an auxiliary
// query holds zero and its coefficient leg the entry of the input query on
// the same input and line; and below the attached queries the column does
// not depend on the exponents. Each is read off the pack at its leg, whose
// group and place in its triple are its quotient and remainder by three.
var ColumnSlots = columnSlotsThm{family.Add(registry.ProofEntry{
	Name: "ColumnSlots",
	Key:  "prop_33619274913341be",
	Build: family.Theorem(Statement{
		Binders: "∀S:window_system(D). " +
			"∀z:D. " +
			"∀k s:num. " +
			"∀Φ:((num → num) → (num → num) → num → num). " +
			"∀q d:(num → num).",
		Hypotheses: []string{"Φ = «column»"},
		Conclusion: "(∀i:num. i < 2 * k ⇒ Φ(q, d)(num_pair(i, 0)) = q(num_pair(i, 0))) ∧ " +
			"(∀i j:num. " +
			"    i < 2 * k ∧ j < s + 1 ⇒ " +
			"    Φ(q, d)(num_pair(conv_leg(k, s, i, j), 0)) = q(num_pair(conv_leg(k, s, i, j), 0)) ∧ " +
			"    Φ(q, d)(num_pair(conv_leg(k, s, i, j) + 2, 0)) = " +
			"    COND(j < s, 0, q(num_pair(conv_leg(k, s, i, j) + 2, 0)))) ∧ " +
			"(∀r:num. " +
			"    r < conv_output_count(k, s) ⇒ " +
			"    Φ(q, d)(num_pair(conv_leg_count(k, s) + 3 * r, 0)) = " +
			"    conv_coeff(S.ring(z), k, div(r, s), λi:num. q(num_pair(i, 0))) ∧ " +
			"    Φ(q, d)(num_pair(conv_leg_count(k, s) + 3 * r + 2, 0)) = d(r)) ∧ " +
			"(∀r:num. " +
			"    r < 2 * k * s ⇒ " +
			"    Φ(q, d)(num_pair(«auxiliaryStart» + 3 * r, 0)) = S.ring(z).zero ∧ " +
			"    Φ(q, d)(num_pair(«auxiliaryStart» + 3 * r + 2, 0)) = " +
			"    q(num_pair(conv_leg(k, s, div(r, s), rem(r, s)) + 2, 0))) ∧ " +
			"(∀i:num. i < conv_leg_count(k, s) ⇒ Φ(q, d)(num_pair(i, 0)) = Φ(q, λr:num. 0)(num_pair(i, 0)))",
		Abbrev: Abbrev{
			{Name: "auxiliaryStart", Text: "conv_leg_count(k, s) + 3 * conv_output_count(k, s)"},
			{Name: "attachedLegs", Text: "«auxiliaryStart» + 3 * (2 * k * s)"},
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
	}, func(a *Argument, S, z, k, s, Φ, q, d *TermWrapper, definition Fact) {
		read := a.Have(
			"Read the zeroth entry of the packed column at a leg",
			"∀i:num. "+
				"    Φ(q, d)(num_pair(i, 0)) = "+
				"    COND(i < 2 * k, "+
				"        q(num_pair(i, 0)), "+
				"        COND(i < conv_leg_count(k, s), "+
				"            COND(rem(i - 2 * k, 3) = 2 ∧ rem(div(i - 2 * k, 3), s + 1) < s, "+
				"                0, "+
				"                q(num_pair(i, 0))), "+
				"            COND(i < «auxiliaryStart», "+
				"                COND(rem(i - conv_leg_count(k, s), 3) = 0, "+
				"                    conv_coeff(S.ring(z), "+
				"                        k, "+
				"                        div(div(i - conv_leg_count(k, s), 3), s), "+
				"                        λa:num. q(num_pair(a, 0))), "+
				"                    COND(rem(i - conv_leg_count(k, s), 3) = 2, "+
				"                        d(div(i - conv_leg_count(k, s), 3)), "+
				"                        0)), "+
				"                COND(i < «attachedLegs», "+
				"                    COND(rem(i - «auxiliaryStart», 3) = 0, "+
				"                        S.ring(z).zero, "+
				"                        COND(rem(i - «auxiliaryStart», 3) = 2, "+
				"                            q(num_pair(conv_leg(k, "+
				"                                        s, "+
				"                                        div(div(i - «auxiliaryStart», 3), s), "+
				"                                        rem(div(i - «auxiliaryStart», 3), s)) + "+
				"                                    2, "+
				"                                    0)), "+
				"                            0)), "+
				"                    0))))",
			Derive(func(a *Argument) {
				a.Fix()
				a.Do(definition.Rw())
				a.Do(By(index_placement.LabelPackEval, site_tensor.NumberLabelDef))
			}))
		a.Do(SplitConj(Case(
			"Read the entries of the three groups of legs",
			Derive(func(a *Argument) {
				a.Do(SplitConj(Case(
					"Read the input and output triples",
					Derive(func(a *Argument) {
						a.Do(SplitConj(Case(
							"Read the inputs",
							Derive(func(a *Argument) {
								a.Do(SplitConj(Case(
									"A tap keeps the letter of the source column",
									Derive(func(a *Argument) {
										a.Fix()
										letter := a.Assume()
										a.Do(By(At(read, a.Term("i")), letter))
									})), Case(
									"An input query keeps its tap and clears its coefficient leg on an active line",
									Derive(func(a *Argument) {
										a.Fix()
										a.Fix()
										pair := a.Assume()
										input := a.Have(
											"Place the tap and the coefficient leg of the input query",
											"conv_leg(k, s, i, j) < conv_leg_count(k, s) ∧ "+
												"rem(conv_leg(k, s, i, j) - 2 * k, 3) = 0 ∧ "+
												"div(conv_leg(k, s, i, j) - 2 * k, 3) = i * (s + 1) + j ∧ "+
												"¬(conv_leg(k, s, i, j) < 2 * k) ∧ "+
												"conv_leg(k, s, i, j) + 2 < conv_leg_count(k, s) ∧ "+
												"rem(conv_leg(k, s, i, j) + 2 - 2 * k, 3) = 2 ∧ "+
												"div(conv_leg(k, s, i, j) + 2 - 2 * k, 3) = i * (s + 1) + j ∧ "+
												"¬(conv_leg(k, s, i, j) + 2 < 2 * k) ∧ "+
												"rem(i * (s + 1) + j, s + 1) = j",
											Derive(func(a *Argument) {
												a.Do(Simp(Fwd(ConvLegDef), Fwd(ConvLegCountDef)))
												grid := a.Have(
													"The query lies in the input grid",
													"i * (s + 1) + j < 2 * k * (s + 1)",
													ByArith(
														pair,
														At(nat_order.LessEqMul2, a.Term("i + 1"), a.Term("2 * k"), a.Term("s + 1"), a.Term("s + 1"))))
												a.Do(ByArith(pair, grid, At(nat_div_mod.DivModMultAdd, a.Term("s + 1"), a.Term("j"), a.Term("i"))))
											}))
										a.Do(Simp(Fwd(read), Fwd(input)))
										a.Do(ByArith())
									}))))
							})), Case(
							"An output query holds the convolution coefficient and its exponent",
							Derive(func(a *Argument) {
								a.Fix()
								outputRange := a.Assume()
								output := a.Have(
									"Place the tap and the coefficient leg of the output query",
									"conv_leg_count(k, s) + 3 * r < «auxiliaryStart» ∧ "+
										"rem(conv_leg_count(k, s) + 3 * r - conv_leg_count(k, s), 3) = 0 ∧ "+
										"div(conv_leg_count(k, s) + 3 * r - conv_leg_count(k, s), 3) = r ∧ "+
										"¬(conv_leg_count(k, s) + 3 * r < 2 * k) ∧ "+
										"¬(conv_leg_count(k, s) + 3 * r < conv_leg_count(k, s)) ∧ "+
										"conv_leg_count(k, s) + 3 * r + 2 < «auxiliaryStart» ∧ "+
										"rem(conv_leg_count(k, s) + 3 * r + 2 - conv_leg_count(k, s), 3) = 2 ∧ "+
										"div(conv_leg_count(k, s) + 3 * r + 2 - conv_leg_count(k, s), 3) = r ∧ "+
										"¬(conv_leg_count(k, s) + 3 * r + 2 < 2 * k) ∧ "+
										"¬(conv_leg_count(k, s) + 3 * r + 2 < conv_leg_count(k, s))",
									Derive(func(a *Argument) {
										a.Do(Simp(Fwd(ConvLegCountDef), Fwd(ConvOutputCountDef)))
										a.Do(ByArith(a.Unfolded(outputRange, ConvOutputCountDef)))
									}))
								a.Do(Simp(Fwd(read), Fwd(output)))
								a.Do(ByArith())
							}))))
					})), Case(
					"An auxiliary query holds zero and the entry of its input query",
					Derive(func(a *Argument) {
						a.Fix()
						seedRange := a.Assume()
						auxiliary := a.Have(
							"Place the tap and the coefficient leg of the auxiliary query",
							"«auxiliaryStart» + 3 * r < «attachedLegs» ∧ "+
								"rem(«auxiliaryStart» + 3 * r - «auxiliaryStart», 3) = 0 ∧ "+
								"div(«auxiliaryStart» + 3 * r - «auxiliaryStart», 3) = r ∧ "+
								"¬(«auxiliaryStart» + 3 * r < 2 * k) ∧ "+
								"¬(«auxiliaryStart» + 3 * r < conv_leg_count(k, s)) ∧ "+
								"¬(«auxiliaryStart» + 3 * r < «auxiliaryStart») ∧ "+
								"«auxiliaryStart» + 3 * r + 2 < «attachedLegs» ∧ "+
								"rem(«auxiliaryStart» + 3 * r + 2 - «auxiliaryStart», 3) = 2 ∧ "+
								"div(«auxiliaryStart» + 3 * r + 2 - «auxiliaryStart», 3) = r ∧ "+
								"¬(«auxiliaryStart» + 3 * r + 2 < 2 * k) ∧ "+
								"¬(«auxiliaryStart» + 3 * r + 2 < conv_leg_count(k, s)) ∧ "+
								"¬(«auxiliaryStart» + 3 * r + 2 < «auxiliaryStart»)",
							Derive(func(a *Argument) {
								a.Do(Simp(Fwd(ConvLegCountDef), Fwd(ConvOutputCountDef)))
								a.Do(ByArith(seedRange))
							}))
						a.Do(Simp(Fwd(read), Fwd(auxiliary)))
						a.Do(ByArith())
					}))))
			})), Case(
			"Below the attached queries the column does not depend on the exponents",
			Derive(func(a *Argument) {
				a.Fix()
				position := a.Assume()
				zero := a.Have(
					"Read the zeroth entry of the column with zero exponents",
					"∀i:num. "+
						"    Φ(q, λr:num. 0)(num_pair(i, 0)) = "+
						"    COND(i < 2 * k, "+
						"        q(num_pair(i, 0)), "+
						"        COND(i < conv_leg_count(k, s), "+
						"            COND(rem(i - 2 * k, 3) = 2 ∧ rem(div(i - 2 * k, 3), s + 1) < s, "+
						"                0, "+
						"                q(num_pair(i, 0))), "+
						"            COND(i < «auxiliaryStart», "+
						"                COND(rem(i - conv_leg_count(k, s), 3) = 0, "+
						"                    conv_coeff(S.ring(z), "+
						"                        k, "+
						"                        div(div(i - conv_leg_count(k, s), 3), s), "+
						"                        λa:num. q(num_pair(a, 0))), "+
						"                    COND(rem(i - conv_leg_count(k, s), 3) = 2, "+
						"                        (λr:num. 0)(div(i - conv_leg_count(k, s), 3)), "+
						"                        0)), "+
						"                COND(i < «attachedLegs», "+
						"                    COND(rem(i - «auxiliaryStart», 3) = 0, "+
						"                        S.ring(z).zero, "+
						"                        COND(rem(i - «auxiliaryStart», 3) = 2, "+
						"                            q(num_pair(conv_leg(k, "+
						"                                        s, "+
						"                                        div(div(i - «auxiliaryStart», 3), s), "+
						"                                        rem(div(i - «auxiliaryStart», 3), s)) + "+
						"                                    2, "+
						"                                    0)), "+
						"                            0)), "+
						"                    0))))",
					Derive(func(a *Argument) {
						a.Fix()
						a.Do(definition.Rw())
						a.Do(Simp(Fwd(index_placement.LabelPackEval), Fwd(site_tensor.NumberLabelDef)))
						a.Do(ByArith())
					}))
				a.Do(Simp(Fwd(read), Fwd(zero), Fwd(position)))
				a.Do(Refl())
			}))))
	}),
})}

// TapAgreement — a column whose tap entries are the letters of
// the input word has the convolution coefficients of the word, in the
// residue ring and lifted to the field: the diagonal of a coefficient
// reads the letters at input positions only.
var TapAgreement = tapAgreementThm{family.Add(registry.ProofEntry{
	Name: "TapAgreement",
	Key:  "prop_49cc0b4a6abbd269",
	Build: family.Theorem(Statement{
		Binders:    "∀S:window_system(D). ∀z:D. ∀k m:num. ∀e q:(num → num).",
		Hypotheses: []string{"∀i:num. i < 2 * k ⇒ q(num_pair(i, 0)) = e(i)"},
		Conclusion: "conv_coeff(S.ring(z), k, m, λi:num. q(num_pair(i, 0))) = " +
			"conv_coeff(S.ring(z), k, m, e) ∧ " +
			"module_sum(window_field(S, z).add, " +
			"    window_field(S, z).zero, " +
			"    conv_diag(k, m), " +
			"    λw:num. " +
			"        window_field(S, z).mul(S.lift(z, q(num_pair(w, 0))), " +
			"            S.lift(z, q(num_pair(k + (m - w), 0))))) = " +
			"module_sum(window_field(S, z).add, " +
			"    window_field(S, z).zero, " +
			"    conv_diag(k, m), " +
			"    λw:num. window_field(S, z).mul(S.lift(z, e(w)), S.lift(z, e(k + (m - w)))))",
	}, func(a *Argument, S, z, k, m, e, q *TermWrapper, agree Fact) {
		letters := a.Have(
			"On the diagonal both factors are read at input positions",
			Statement{
				Binders:    "∀i:num.",
				Hypotheses: []string{"i ∈ conv_diag(k, m)"},
				Conclusion: "q(num_pair(i, 0)) = e(i) ∧ q(num_pair(k + (m - i), 0)) = e(k + (m - i))",
			},
			Derive(func(a *Argument) {
				a.Fix()
				index := a.Assume()
				limits := a.Have(
					"Both positions lie among the 2k inputs",
					"i < 2 * k ∧ k + (m - i) < 2 * k",
					ByArith(a.Unfolded(index, ConvDiagDef)))
				a.Do(By(limits, At(agree, a.Term("i")), At(agree, a.Term("k + (m - i)"))))
			}))
		a.Do(SplitConj(Case(
			"Read the coefficient in the residue ring",
			Derive(func(a *Argument) {
				products := a.Have(
					"Each product of the diagonal agrees",
					Statement{
						Binders:    "∀i:num.",
						Hypotheses: []string{"i ∈ conv_diag(k, m)"},
						Conclusion: "S.ring(z).mul(q(num_pair(i, 0)), q(num_pair(k + (m - i), 0))) = " +
							"S.ring(z).mul(e(i), e(k + (m - i)))",
					},
					Derive(func(a *Argument) {
						a.Fix()
						index := a.Assume()
						a.Do(By(At(letters, a.Term("i")), index))
					}))
				a.Do(Simp(Fwd(ConvCoeffDef)))
				a.Do(By(
					products,
					At(
						finite_sum.ModuleSumCongruence,
						a.Term("S.ring(z).add"),
						a.Term("S.ring(z).zero"),
						a.Term("conv_diag(k, m)"),
						a.Term("λi:num. S.ring(z).mul(q(num_pair(i, 0)), q(num_pair(k + (m - i), 0)))"),
						a.Term("λi:num. S.ring(z).mul(e(i), e(k + (m - i)))"))))
			})), Case(
			"Read the lifted sum over the field",
			Derive(func(a *Argument) {
				products := a.Have(
					"Each lifted product of the diagonal agrees",
					Statement{
						Binders:    "∀i:num.",
						Hypotheses: []string{"i ∈ conv_diag(k, m)"},
						Conclusion: "window_field(S, z).mul(S.lift(z, q(num_pair(i, 0))), " +
							"    S.lift(z, q(num_pair(k + (m - i), 0)))) = " +
							"window_field(S, z).mul(S.lift(z, e(i)), S.lift(z, e(k + (m - i))))",
					},
					Derive(func(a *Argument) {
						a.Fix()
						index := a.Assume()
						a.Do(By(At(letters, a.Term("i")), index))
					}))
				a.Do(By(
					products,
					At(
						finite_sum.ModuleSumCongruence,
						a.Term("window_field(S, z).add"),
						a.Term("window_field(S, z).zero"),
						a.Term("conv_diag(k, m)"),
						a.Term(
							"λi:num. "+
								"    window_field(S, z).mul(S.lift(z, q(num_pair(i, 0))), S.lift(z, q(num_pair(k + (m - i), 0))))"),
						a.Term("λi:num. window_field(S, z).mul(S.lift(z, e(i)), S.lift(z, e(k + (m - i))))"))))
			}))))
	}),
})}
