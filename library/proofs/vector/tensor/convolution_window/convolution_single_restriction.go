// convolution_single_restriction.go — the restriction of one copy of a
// block: the truncated attached term of a block restricts simultaneously,
// over its assignments and on the sites of the block, to the truncated
// input term weighted at each active site by the correction ratio of the
// site to the gain of the exponents the word carries on the power legs of
// the input queries of its line. The restriction at the origin substitutes
// the integral rows of the origin basis; the restriction at each active
// line extracts the gain through the integral power correction of the
// row; the guard line needs no extraction.

package convolution_window

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/ultrametric_log_abs"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/simultaneous_restriction"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_functional"
	"github.com/euc-ai/xugo/library/registry"
)

// SingleRestriction — the weighted input term of a block is a
// simultaneous restriction of its attached term: at an index z of the
// window system carrying the window data and the levels of the block, with
// the integral power correction B of the rows of k inputs, the attached
// list truncated at a level L above k · l restricts, over the assignments
// of the input list and on the sites A of the block, to the input list
// truncated at l with each word weighted by the product over the active
// sites of the ratio of the site to the gain of the exponents on the power
// legs of its line. The restriction is composed site by site: at the
// origin the taps of a word determine an integral row substitution in the
// residual variables, and at each active line the power correction of the
// row of the word extracts the gain of the ratio and leaves an integral
// matrix on the labels of the line; the guard line is left unscaled.
var SingleRestriction = singleRestrictionThm{family.Add(registry.ProofEntry{
	Name: "SingleRestriction",
	Key:  "prop_cec24937ac97efc8",
	Build: family.Theorem(Statement{
		Binders: "∀S:window_system(D). " +
			"∀z:D. " +
			"∀U W:(num → D → rational_function(complex)). " +
			"∀I₁ I₂:prod(real, real). " +
			"∀k s m b:num. " +
			"∀h g ρ r:real. " +
			"∀B l:num. " +
			"∀ι:((num → real) → num). " +
			"∀A:set(num → real). " +
			"∀γ:((num → real) → rational_function(complex)). " +
			"∀L:num.",
		Hypotheses: []string{
			"power_correction(k, B)",
			"window_block_on(S, z)",
			"block_levels(S, z, U, W, k, s, m, g, ρ, h, b)",
			"0 < k",
			"0 < s",
			"0 < m",
			"0 < b",
			"&0 < h",
			"&0 < g",
			"&0 < ρ",
			"∀j:num. j < s ⇒ ι(conv_depth(g, j)) = j",
			"A = conv_sites(k, s, g, r, I₁, I₂)",
			"finite(A)",
			"γ = conv_ratio(S, z, U, W, ι)",
			"cone_context_on(window_field(S, z), window_valuation(S, z), «inputs»)",
			"cone_context_on(window_field(S, z), window_valuation(S, z), «attached»)",
			"k * l < L",
		},
		Conclusion: "simultaneous_restriction(window_field(S, z), " +
			"    window_valuation(S, z), " +
			"    A, " +
			"    cone_assignments(«inputs»), " +
			"    «weighted», " +
			"    «attachedTerm»)",
		Abbrev: Abbrev{
			{Name: "inputs", Text: "conv_inputs(S, z, U, I₁, I₂, k, s, g)"},
			{Name: "attached", Text: "conv_attached(S, z, U, W, I₁, I₂, k, s, g)"},
			{Name: "auxiliaryStart", Text: "conv_leg_count(k, s) + 3 * conv_output_count(k, s)"},
			{Name: "attachedLegs", Text: "«auxiliaryStart» + 3 * (2 * k * s)"},
			// The input list truncated at l and the attached list truncated at
			// L, each read at an assignment.
			{Name: "inputTerm", Text: "λx:(num → num). " +
				"    cone_term(window_field(S, z), cone_truncate(window_field(S, z), l, «inputs»), x)"},
			{Name: "attachedTerm", Text: "λx:(num → num). " +
				"    cone_term(window_field(S, z), cone_truncate(window_field(S, z), L, «attached»), x)"},
			// The weight of a word at an active site: the correction ratio of
			// the site to the gain of the exponents the word carries on the
			// power legs of the input queries of its line.
			{Name: "weight", Text: "λv:(num → real). λα:(num → num). " +
				"    monoid_pow(window_field(S, z).mul, " +
				"        window_field(S, z).one, " +
				"        γ(v), " +
				"        conv_gain(k, B, λi:num. α(num_pair(conv_leg(k, s, i, ι(v)) + 1, 0))))"},
			// The input term at an assignment, each word weighted at the active
			// sites.
			{Name: "weighted", Text: "λe:(num → num). " +
				"    site_tensor_of(«inputTerm»(e).labels, " +
				"        λy:((num → real) → num → num). " +
				"            window_field(S, z).mul(module_sum(window_field(S, z).mul, " +
				"                    window_field(S, z).one, " +
				"                    conv_active(s, g), " +
				"                    λv:(num → real). «weight»(v, y(v))), " +
				"                «inputTerm»(e).coeff(y)))"},
			// The integral scalars of the block.
			{Name: "integral", Text: "{ξ:rational_function(complex) | " +
				"    ξ ∈ window_field(S, z).carrier ∧ " +
				"    (ξ = window_field(S, z).zero ∨ window_valuation(S, z)(ξ) ≤ &0)}"},
			// The convolution of the lifted letters of an input at the
			// coefficient m.
			{Name: "lifted", Text: "λinput:(num → num). λm:num. " +
				"    module_sum(window_field(S, z).add, " +
				"        window_field(S, z).zero, " +
				"        conv_diag(k, m), " +
				"        λw:num. window_field(S, z).mul(S.lift(z, input(w)), S.lift(z, input(k + (m - w)))))"},
			// The sites and alphabets of the legs of the two lists: a tap sits at
			// the origin, the power leg of a query at the depth of its line and
			// its coefficient leg at the origin; the taps and coefficient legs
			// carry residues, the power legs the numbers below the level.
			{Name: "residues", Text: "{number_label(a) | a:num | a ∈ S.ring(z).carrier}"},
			{Name: "inputSite", Text: "λi:num. " +
				"    COND(i < 2 * k, " +
				"        depth_site(&0), " +
				"        COND(i < conv_leg_count(k, s), " +
				"            COND(rem(i - 2 * k, 3) = 1, " +
				"                conv_depth(g, rem(div(i - 2 * k, 3), s + 1)), " +
				"                depth_site(&0)), " +
				"            depth_site(&0)))"},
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
				"                COND(i < «attachedLegs», " +
				"                    COND(rem(i - «auxiliaryStart», 3) = 1, " +
				"                        conv_depth(g, rem(div(i - «auxiliaryStart», 3), s)), " +
				"                        depth_site(&0)), " +
				"                    depth_site(&0)))))"},
			{Name: "inputAlphabet", Text: "λn:num. λi:num. " +
				"    COND(i < 2 * k, " +
				"        «residues», " +
				"        COND(i < conv_leg_count(k, s), " +
				"            COND(rem(i - 2 * k, 3) = 0, «residues», number_labels(n)), " +
				"            {λj:num. 0}))"},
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
			// The labels of the origin substitution: the origin basis at the
			// origin, the labels of the attached term elsewhere; and its
			// coefficient, the weighted sum over the row of the word's origin
			// label of the coefficients of the attached term at the columns of
			// the row.
			{Name: "originLabels", Text: "λe:(num → num). λv:(num → real). " +
				"    COND(v = depth_site(&0), Lz, Yz(e).labels(v))"},
			{Name: "transformed", Text: "λe:(num → num). λy:((num → real) → num → num). " +
				"    module_sum(window_field(S, z).add, " +
				"        window_field(S, z).zero, " +
				"        Rz(y(depth_site(&0))), " +
				"        λa:(num → num). " +
				"            window_field(S, z).mul(wz(y(depth_site(&0)), a), " +
				"                Yz(e).coeff( " +
				"                    λv:(num → real). COND(v = depth_site(&0), Φ(y(depth_site(&0)), a), y(v)))))"},
			// The column of an origin label and a choice of exponents: the taps
			// and the input legs of the label with the power legs of the active
			// lines cleared, the convolution coefficients and the chosen
			// exponents on the output queries, and zero coefficients with the
			// input exponents on the auxiliary queries.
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
			// The labels of the stage tensor after t lines: the weighted input
			// labels at the origin and the active sites of the first t lines,
			// the attached labels elsewhere; and its coefficient, the tap factor
			// times the factors of the s + 1 lines.
			{Name: "stageLabels", Text: "λt:num. λe:(num → num). λv:(num → real). " +
				"    COND(v = depth_site(&0) ∨ v ∈ conv_active(t, g), Xz(e).labels(v), Yz(e).labels(v))"},
			{Name: "stageCoeff", Text: "λt:num. λe:(num → num). λy:((num → real) → num → num). " +
				"    window_field(S, z).mul(originPart(e, y(depth_site(&0))), " +
				"        module_sum(window_field(S, z).mul, " +
				"            window_field(S, z).one, " +
				"            {j:num | j < s + 1}, " +
				"            λj:num. Fc(t, e, y, j)))"},
		},
	}, func(
		a *Argument,
		S *Expr[WindowSystem[D]],
		z *Expr[D],
		U, W *Arrow2[Nat, D, blockScalar],
		I1, I2 *Expr[Prod[Real, Real]],
		k, s, m, b *Expr[Nat],
		h, g, ρ, r *Expr[Real],
		B, l *Expr[Nat],
		ι *Arrow[Fun[Nat, Real], Nat],
		A *Expr[Set[Fun[Nat, Real]]],
		γ *Arrow[Fun[Nat, Real], blockScalar],
		L *Expr[Nat],
		correction, block, levels, positiveK, lines, positiveM, positiveB, positiveH, positiveG, positiveStep Fact,
		index, sites, finiteSites, ratio, inputContext, attachedContext, truncation Fact,
	) {
		inputs := a.TermAs[ConeContext[blockScalar]]("«inputs»")
		attached := a.TermAs[ConeContext[blockScalar]]("«attached»")
		F := a.TermAs[FieldOps[blockScalar]]("window_field(S, z)")
		ν := a.TermAs[Fun[blockScalar, Real]]("window_valuation(S, z)")
		origin := a.TermAs[Fun[Nat, Real]]("depth_site(&0)")
		assignments := a.TermAs[Set[Fun[Nat, Nat]]]("cone_assignments(«inputs»)")
		representative := a.TermAs[Fun[Nat, Nat]]("εx:(num → num). x ∈ cone_assignments(«inputs»)")
		local := a.Conjuncts(
			a.Unfolded(block, WindowBlockOnDef),
			"The price of the block is a tensor functional",
			"The ring of the block is a window ring",
			"The group of the block is finite",
			"The group of the block is abelian",
			"The lifts of the block lift its letters at the valuation")
		functional, finiteGroup, lift := local[0], local[2], local[4]
		absolute := a.Have(
			"The valuation of the block is an ultrametric log-absolute value",
			"ultrametric_log_abs(window_field(S, z), window_valuation(S, z))",
			By(tensor_functional.TensorFunctionalValuation.Read(functional)))
		scalarField := a.Have(
			"The operations of the block form a field",
			"field_on(window_field(S, z))",
			By(ultrametric_log_abs.LogAbsField.Read(absolute)))
		multipliers := a.Conjuncts(
			a.Unfolded(levels, BlockLevelsDef),
			"Each input multiplier is a nonzero scalar of negative valuation",
			"The valuation of each input multiplier is minus the score of its line over 2b",
			"Each output multiplier is a nonzero scalar at the valuation of its line")
		inputUnits := a.Have(
			"The input multiplier of each of the s + 1 lines is a scalar",
			"∀j:num. j < s + 1 ⇒ U(j, z) ∈ window_field(S, z).carrier",
			Derive(func(arg *Argument) {
				j := arg.FixAs[Nat]("j")
				line := arg.Assume()
				arg.Show(
					"Read the level of the line at the first input",
					ByArith(At(multipliers[0], arg.Term("0"), j), line, positiveK))
			}))
		outputUnits := a.Have(
			"The output multiplier of each active line is a scalar",
			"∀j:num. j < s ⇒ W(j, z) ∈ window_field(S, z).carrier",
			By(multipliers[2]))
		originSite := a.Have(
			"The origin is a site of the block",
			"depth_site(&0) ∈ A",
			Derive(func(arg *Argument) {
				arg.Do(Simp(Fwd(sites), Fwd(ConvSitesDef)))
				arg.Show(
					"It is the first of the sites",
					BySets())
			}))
		legs := a.Conjuncts(
			GroupPremises(finiteGroup, At(QueryLegs, S, z, U, W, I1, I2, k, s, g, l, L)),
			"The input list has conv_leg_count(k, s) legs",
			"Each leg of the input list sits at the origin or at the depth of its line",
			"Each leg of the truncated input list carries its alphabet",
			"The attached list has its legs",
			"Each leg of the attached list sits at the origin or at the depth of its line",
			"Each leg of the truncated attached list carries its alphabet")
		inputLabels := a.Have(
			"At every site the labels of the truncated input term pack the alphabets of the input legs there",
			"∀e:(num → num). ∀v:(num → real). "+
				"    «inputTerm»(e).labels(v) = "+
				"    {label_pack(y) | "+
				"        y:num → num → num | "+
				"        y ∈ "+
				"        indexed_functions({i:num | «inputSite»(i) = v}, λj:num. λc:num. 0, «inputAlphabet»(l))}",
			Derive(func(arg *Argument) {
				e := arg.FixAs[Fun[Nat, Nat]]("e")
				v := arg.FixAs[Fun[Nat, Real]]("v")
				arg.Show(
					"Pack the legs of the input list at the site",
					By(
						legs[1],
						legs[2].At(e),
						At(
							QueryLabels,
							F,
							inputs,
							l,
							arg.Term("«inputSite»"),
							arg.Term("«inputAlphabet»(l)"),
							e,
							v)))
			}))
		attachedLabels := a.Have(
			"At every site the labels of the truncated attached "+
				"term pack the alphabets of the attached legs there",
			"∀e:(num → num). ∀v:(num → real). "+
				"    «attachedTerm»(e).labels(v) = "+
				"    {label_pack(y) | "+
				"        y:num → num → num | "+
				"        y ∈ indexed_functions({i:num | «site»(i) = v}, λj:num. λc:num. 0, «attachedAlphabet»(L))}",
			Derive(func(arg *Argument) {
				e := arg.FixAs[Fun[Nat, Nat]]("e")
				v := arg.FixAs[Fun[Nat, Real]]("v")
				arg.Show(
					"Pack the legs of the attached list at the site",
					By(
						legs[4],
						legs[5].At(e),
						At(
							QueryLabels,
							F,
							attached,
							L,
							arg.Term("«site»"),
							arg.Term("«attachedAlphabet»(L)"),
							e,
							v)))
			}))
		units := a.Simplified(GroupPremises(lift, At(MultiplierUnits, S, z, U, I1, I2, k, s, g)))
		Lz, originDef := a.LetAs[Set[Fun[Nat, Nat]]](
			"Lz",
			"«inputTerm»(εx:(num → num). x ∈ cone_assignments(«inputs»)).labels(depth_site(&0))")
		originBasis := a.Have(
			"The origin basis packs the alphabets of the input legs at the origin",
			"Lz = "+
				"{label_pack(y) | "+
				"    y:num → num → num | "+
				"    y ∈ "+
				"    indexed_functions({i:num | «inputSite»(i) = depth_site(&0)}, "+
				"        λj:num. λc:num. 0, "+
				"        «inputAlphabet»(l))}",
			By(originDef, inputLabels.At(representative, origin)))
		Δ, errors := a.Unpack(
			a.Simplified(GroupPremises(
				block,
				lines,
				outputUnits,
				originDef,
				At(IntegralErrors, S, z, U, W, I1, I2, k, s, g, l, Lz))),
			"Δ")
		errorBounds := a.Have(
			"The discrepancy of each origin label at each output query is an integral scalar",
			Statement{
				Binders:    "∀u:(num → num). ∀j:num.",
				Hypotheses: []string{"u ∈ Lz", "j < conv_output_count(k, s)"},
				Conclusion: "Δ(u, j) ∈ window_field(S, z).carrier ∧ " +
					"(Δ(u, j) = window_field(S, z).zero ∨ window_valuation(S, z)(Δ(u, j)) ≤ &0)",
			},
			By(errors))
		Rz, rowsDef := a.LetAs[Fun[Fun[Nat, Nat], Set[Fun[Nat, Nat]]]](
			"Rz",
			"λu:(num → num). "+
				"    indexed_functions({j:num | j < conv_output_count(k, s)}, λj:num. 0, λj:num. {i:num | i < L})")
		Φ, columnDef := a.LetAs[Fun2[Fun[Nat, Nat], Fun[Nat, Nat], Fun[Nat, Nat]]]("Φ", "«column»")
		wz, coefficientDef := a.LetAs[Fun2[Fun[Nat, Nat], Fun[Nat, Nat], blockScalar]](
			"wz",
			"λu d:(num → num). "+
				"    module_sum(window_field(S, z).mul, "+
				"        window_field(S, z).one, "+
				"        {j:num | j < conv_output_count(k, s)}, "+
				"        λj:num. monoid_pow(window_field(S, z).mul, window_field(S, z).one, Δ(u, j), d(j)))")
		Yz, sourceDef := a.LetAs[Fun[Fun[Nat, Nat], SiteTensor[blockScalar, Fun[Nat, Real]]]](
			"Yz", "«attachedTerm»")
		Zz, afterOriginDef := a.LetAs[Fun[Fun[Nat, Nat], SiteTensor[blockScalar, Fun[Nat, Real]]]](
			"Zz",
			"λe:(num → num). "+
				"    site_tensor_of(«originLabels»(e), "+
				"        λy:((num → real) → num → num). "+
				"            COND(y ∈ indexed_functions(A, λv:(num → real). λi:num. 0, «originLabels»(e)), "+
				"                «transformed»(e, y), "+
				"                window_field(S, z).zero))")
		originStep := a.Have(
			"At the origin the taps of a word determine an integral substitution in the residual variables",
			"simultaneous_restriction(window_field(S, z), "+
				"    window_valuation(S, z), "+
				"    A, "+
				"    cone_assignments(«inputs»), "+
				"    Zz, "+
				"    Yz)",
			Derive(func(arg *Argument) {
				blockSites := arg.Conjuncts(
					GroupPremises(positiveK, lines, At(QuerySites, S, z, U, W, I1, I2, k, s, g, r)),
					"The sites of the attached list lie among the sites of the block",
					"The sites of the input list lie among the sites of the block")
				inputSites := arg.Have(
					"The sites of the input list lie in A",
					"cone_sites(«inputs», r) ⊆ A",
					Derive(func(sub *Argument) {
						sub.Do(sites.Rw())
						sub.Show(
							"A is the set of sites of the block",
							By(blockSites[1]))
					}))
				finiteBasis := arg.Have(
					"The origin basis is finite",
					"finite(Lz)",
					Derive(func(sub *Argument) {
						inputFormat := sub.Conjuncts(
							GroupPremises(
								scalarField,
								inputContext,
								finiteSites,
								inputSites,
								At(QueryTensor, F, ν, inputs, A, r, l)),
							"The truncated input term at the representative is a tensor on A",
							"At every assignment the truncated input term is a "+
								"tensor on A with the labels of the representative")
						sub.Show(
							"The labels of a tensor on A at a site form a finite set",
							By(
								originDef,
								inputFormat[0],
								At(
									site_tensor.OnLabelsFinite,
									sub.Term("field_ring(window_field(S, z))"),
									A,
									sub.Term("«inputTerm»(εx:(num → num). x ∈ cone_assignments(«inputs»))"),
									origin)))
					}))
				formats := arg.Have(
					"At every assignment both tensors are on A, and the "+
						"substituted one carries the origin basis at the origin",
					Statement{
						Binders:    "∀e:(num → num).",
						Hypotheses: []string{"e ∈ cone_assignments(«inputs»)"},
						Conclusion: "site_tensor_on(field_ring(window_field(S, z)), A, Zz(e)) ∧ " +
							"site_tensor_on(field_ring(window_field(S, z)), A, Yz(e)) ∧ " +
							"(∀t:(num → real). Zz(e).labels(t) = COND(t = depth_site(&0), Lz, Yz(e).labels(t)))",
					},
					Derive(func(sub *Argument) {
						e := sub.FixAs[Fun[Nat, Nat]]("e")
						assignment := sub.Assume()
						tensors := sub.Simplified(GroupPremises(
							block,
							positiveK,
							lines,
							positiveG,
							truncation,
							sites,
							finiteSites,
							attachedContext,
							originDef,
							finiteBasis,
							errorBounds,
							rowsDef,
							columnDef,
							coefficientDef,
							sourceDef,
							afterOriginDef,
							assignment,
							At(OriginTensor, S, z, U, W, I1, I2, k, s, g, r, l, L, A, Lz, Δ, Rz, Φ, wz, Yz, Zz, e)))
						sub.Show(
							"Read the formats of the two tensors at the assignment",
							By(tensors))
					}))
				rows := arg.Have(
					"The row of each origin label is finite, its weights are integral "+
						"scalars, and its columns are labels of the attached term at the origin",
					Statement{
						Binders:    "∀u:(num → num).",
						Hypotheses: []string{"u ∈ Lz"},
						Conclusion: "finite(Rz(u)) ∧ " +
							"(∀d:(num → num). " +
							"    d ∈ Rz(u) ⇒ " +
							"    wz(u, d) ∈ «integral» ∧ " +
							"    (∀e:(num → num). e ∈ cone_assignments(«inputs») ⇒ Φ(u, d) ∈ Yz(e).labels(depth_site(&0))))",
					},
					Derive(func(sub *Argument) {
						u := sub.FixAs[Fun[Nat, Nat]]("u")
						label := sub.Assume()
						row := sub.Simplified(GroupPremises(
							block,
							positiveK,
							lines,
							positiveG,
							truncation,
							originDef,
							errorBounds,
							rowsDef,
							columnDef,
							coefficientDef,
							sourceDef,
							label,
							At(OriginRows, S, z, U, W, I1, I2, k, s, g, l, L, Lz, Δ, Rz, Φ, wz, Yz, u)))
						sub.Show(
							"Read the row of the origin label",
							By(row))
					}))
				entries := arg.Have(
					"On its labels the substituted tensor has the weighted sum "+
						"over the row of the origin label of the attached coefficients",
					Statement{
						Binders: "∀e:(num → num). ∀y:((num → real) → num → num).",
						Hypotheses: []string{
							"e ∈ cone_assignments(«inputs»)",
							"y ∈ indexed_functions(A, λv:(num → real). λi:num. 0, Zz(e).labels)",
						},
						Conclusion: "Zz(e).coeff(y) = «transformed»(e, y)",
					},
					Derive(func(sub *Argument) {
						sub.Do(afterOriginDef.Rw())
						sub.Do(Simp(Fwd(site_tensor.SiteCoeffDef), Fwd(site_tensor.SiteLabelsDef)))
						sub.FixAs[Fun[Nat, Nat]]("e")
						sub.FixAs[Fun2[Fun[Nat, Real], Nat, Nat]]("y")
						word := sub.Assume()
						sub.Show(
							"The word is one of the labels, so the coefficient is the sum",
							By(word))
					}))
				arg.Show(
					"Restrict by the rows of the origin basis",
					By(
						finiteBasis,
						entries,
						rows,
						formats,
						originSite,
						absolute,
						At(
							simultaneous_restriction.SimultaneousRestrictionRows,
							F,
							ν,
							A,
							assignments,
							origin,
							Lz,
							Zz,
							Yz,
							Rz,
							Φ,
							wz)))
			}))
		depth := a.Have(
			"The substituted tensor restricts to the weighted input term, one active line at a time",
			"simultaneous_restriction(window_field(S, z), "+
				"    window_valuation(S, z), "+
				"    A, "+
				"    cone_assignments(«inputs»), "+
				"    «weighted», "+
				"    Zz)",
			Derive(func(arg *Argument) {
				Xz, targetDef := arg.LetAs[Fun[Fun[Nat, Nat], SiteTensor[blockScalar, Fun[Nat, Real]]]](
					"Xz", "«weighted»")
				originPart, tapsDef := arg.LetAs[Fun2[Fun[Nat, Nat], Fun[Nat, Nat], blockScalar]](
					"originPart",
					"λinput q:(num → num). "+
						"    COND((∀i:num. i < 2 * k ⇒ q(num_pair(i, 0)) = input(i)) ∧ "+
						"        (∀i j:num. i < 2 * k ∧ j < s + 1 ⇒ q(num_pair(conv_leg(k, s, i, j), 0)) = input(i)), "+
						"        window_field(S, z).one, "+
						"        window_field(S, z).zero)")
				Fa, rowSumDef := arg.LetAs[Fun3[Fun[Nat, Nat], Fun[Nat, Nat], Fun[Nat, Nat], Fun[Nat, blockScalar]]](
					"Fa",
					"λinput q p:(num → num). λj:num. "+
						"    module_sum(window_field(S, z).mul, "+
						"        window_field(S, z).one, "+
						"        {i:num | i < 2 * k}, "+
						"        λi:num. "+
						"            power_query_entry(window_field(S, z), "+
						"                U(j, z), "+
						"                S.modulus(z), "+
						"                S.lift(z, input(i)), "+
						"                p(num_pair(conv_leg(k, s, i, j) + 1, 0)), "+
						"                q(num_pair(conv_leg(k, s, i, j) + 2, 0))))")
				Fz, leftDef := arg.LetAs[Fun3[Fun[Nat, Nat], Fun[Nat, Nat], Fun[Nat, Nat], Fun[Nat, blockScalar]]](
					"Fz",
					"λinput letters p:(num → num). λj:num. "+
						"    window_field(S, z).mul(window_field(S, z).mul(module_sum(window_field(S, z).mul, "+
						"                window_field(S, z).one, "+
						"                {a:num | a < 2 * k - 1}, "+
						"                λa:num. "+
						"                    monoid_pow(window_field(S, z).mul, "+
						"                        window_field(S, z).one, "+
						"                        window_field(S, z).mul(W(j, z), «lifted»(input, a)), "+
						"                        p(num_pair(conv_leg_count(k, s) + 3 * (a * s + j) + 1, 0)))), "+
						"            module_sum(window_field(S, z).mul, "+
						"                window_field(S, z).one, "+
						"                {i:num | i < 2 * k}, "+
						"                λi:num. "+
						"                    monoid_pow(window_field(S, z).mul, "+
						"                        window_field(S, z).one, "+
						"                        window_field(S, z).mul(U(j, z), S.lift(z, input(i))), "+
						"                        p(num_pair(conv_leg(k, s, i, j) + 1, 0))))), "+
						"        module_sum(window_field(S, z).mul, "+
						"            window_field(S, z).one, "+
						"            {i:num | i < 2 * k}, "+
						"            λi:num. "+
						"                power_query_entry(window_field(S, z), "+
						"                    window_field(S, z).mul(W(j, z), window_field(S, z).inv(U(j, z))), "+
						"                    S.modulus(z), "+
						"                    window_field(S, z).zero, "+
						"                    p(num_pair(«auxiliaryStart» + 3 * (i * s + j) + 1, 0)), "+
						"                    letters(num_pair(conv_leg(k, s, i, j) + 2, 0)))))")
				Fx, rightDef := arg.LetAs[Fun3[Fun[Nat, Nat], Fun[Nat, Nat], Fun[Nat, Nat], Fun[Nat, blockScalar]]](
					"Fx",
					"λinput q p:(num → num). λj:num. "+
						"    window_field(S, z).mul(monoid_pow(window_field(S, z).mul, "+
						"            window_field(S, z).one, "+
						"            γ(conv_depth(g, j)), "+
						"            conv_gain(k, B, λi:num. p(num_pair(conv_leg(k, s, i, j) + 1, 0)))), "+
						"        Fa(input, q, p, j))")
				Fc, productDef := arg.LetAs[Fun3[Nat, Fun[Nat, Nat], Fun2[Fun[Nat, Real], Nat, Nat], Fun[Nat, blockScalar]]](
					"Fc",
					"λt:num. λe:(num → num). λy:((num → real) → num → num). λj:num. "+
						"    COND(j < s, "+
						"        COND(j < t, "+
						"            Fx(e, y(depth_site(&0)), y(conv_depth(g, j)), j), "+
						"            Fz(e, y(depth_site(&0)), y(conv_depth(g, j)), j)), "+
						"        Fa(e, y(depth_site(&0)), y(conv_depth(g, j)), j))")
				Dg, stageDef := arg.LetAs[Fun2[Nat, Fun[Nat, Nat], SiteTensor[blockScalar, Fun[Nat, Real]]]](
					"Dg",
					"λt:num. λe:(num → num). "+
						"    site_tensor_of(«stageLabels»(t, e), "+
						"        λy:((num → real) → num → num). "+
						"            COND(y ∈ indexed_functions(A, λv:(num → real). λi:num. 0, «stageLabels»(t, e)), "+
						"                «stageCoeff»(t, e, y), "+
						"                window_field(S, z).zero))")
				initial := arg.Have(
					"Before any active line the stage tensor is the substituted tensor",
					"∀e:(num → num). e ∈ cone_assignments(«inputs») ⇒ Dg(0, e) = Zz(e)",
					Derive(func(sub *Argument) {
						e := sub.FixAs[Fun[Nat, Nat]]("e")
						assignment := sub.Assume()
						start := sub.Simplified(GroupPremises(
							block,
							positiveK,
							lines,
							positiveG,
							inputUnits,
							outputUnits,
							sites,
							finiteSites,
							inputContext,
							attachedContext,
							truncation,
							originDef,
							errors,
							rowsDef,
							columnDef,
							coefficientDef,
							sourceDef,
							afterOriginDef,
							targetDef,
							tapsDef,
							rowSumDef,
							leftDef,
							productDef,
							stageDef,
							assignment,
							At(
								StagesStart,
								S, z, U, W, I1, I2, k, s, g, r, B, l, ι, γ, A, sub.Term("conv_active(s, g)"), L, Lz, Δ, Rz, Φ,
								wz, Yz, Zz, Xz, originPart, Fa, Fz, Fx, Fc, Dg, e)))
						sub.Show(
							"Read the first stage at the assignment",
							By(start))
					}))
				final := arg.Have(
					"After every active line the stage tensor is the weighted input term",
					"∀e:(num → num). e ∈ cone_assignments(«inputs») ⇒ Dg(s + 1, e) = Xz(e)",
					Derive(func(sub *Argument) {
						e := sub.FixAs[Fun[Nat, Nat]]("e")
						assignment := sub.Assume()
						J, activeDef := sub.LetAs[Set[Fun[Nat, Real]]]("J", "conv_active(s, g)")
						end := sub.Simplified(GroupPremises(
							block,
							positiveK,
							lines,
							inputUnits,
							outputUnits,
							sites,
							finiteSites,
							inputContext,
							index,
							ratio,
							activeDef,
							sourceDef,
							targetDef,
							tapsDef,
							rowSumDef,
							rightDef,
							productDef,
							stageDef,
							assignment,
							At(
								StagesEnd,
								S, z, U, W, I1, I2, k, s, g, r, B, l, ι, γ, A, J, L, Yz, Xz,
								originPart, Fa, Fz, Fx, Fc, Dg, e)))
						sub.Show(
							"Read the last stage at the assignment",
							By(end))
					}))
				activeStep := arg.Have(
					"At an active line the power correction of the rows restricts the stage tensor to the next",
					Statement{
						Binders:    "∀t:num.",
						Hypotheses: []string{"t < s"},
						Conclusion: "simultaneous_restriction(window_field(S, z), " +
							"    window_valuation(S, z), " +
							"    A, " +
							"    cone_assignments(«inputs»), " +
							"    Dg(suc(t)), " +
							"    Dg(t))",
					},
					Derive(func(sub *Argument) {
						t := sub.FixAs[Nat]("t")
						active := sub.Assume()
						V, inputsDef := sub.LetAs[ConeContext[blockScalar]]("V", "«inputs»")
						H, attachedDef := sub.LetAs[ConeContext[blockScalar]]("H", "«attached»")
						chosen := sub.TermAs[Fun[Nat, Nat]]("εx:(num → num). x ∈ cone_assignments(V)")
						depthSite := sub.TermAs[Fun[Nat, Real]]("conv_depth(g, t)")
						LP, basisDef := sub.LetAs[Set[Fun[Nat, Nat]]](
							"LP",
							"Xz(εx:(num → num). x ∈ cone_assignments(V)).labels(conv_depth(g, t))")
						HP, errorsDef := sub.LetAs[Set[Fun[Nat, Nat]]](
							"HP",
							"{q:num → num | fun_support(0, q) ⊆ {a:num | a < 2 * k} ∧ (∀a:num. a < 2 * k ⇒ q(a) < l)}")
						PP, degreesDef := sub.LetAs[Fun[Fun[Nat, Nat], Fun[Nat, Nat]]](
							"PP",
							"λp:(num → num). λi:num. COND(i < 2 * k, p(num_pair(conv_leg(k, s, i, t) + 1, 0)), 0)")
						Φp, packDef := sub.LetAs[Fun3[Fun[Nat, Nat], Fun[Nat, Nat], Prod[Fun[Nat, Nat], Fun[Nat, Nat]], Fun[Nat, Nat]]](
							"Φp",
							"λv h:(num → num). λr:prod(num → num, num → num). "+
								"    label_pack(λi:num. "+
								"            number_label(COND(i < 2 * k, "+
								"                    0, "+
								"                    COND(i < conv_leg_count(k, s), "+
								"                        COND(rem(i - 2 * k, 3) = 1 ∧ rem(div(i - 2 * k, 3), s + 1) = t, "+
								"                            snd(r)(div(div(i - 2 * k, 3), s + 1)), "+
								"                            0), "+
								"                        COND(i < «auxiliaryStart», "+
								"                            COND(rem(i - conv_leg_count(k, s), 3) = 1 ∧ "+
								"                                rem(div(i - conv_leg_count(k, s), 3), s) = t, "+
								"                                fst(r)(div(div(i - conv_leg_count(k, s), 3), s)), "+
								"                                0), "+
								"                            COND(i < «attachedLegs», "+
								"                                COND(rem(i - «auxiliaryStart», 3) = 1 ∧ "+
								"                                    rem(div(i - «auxiliaryStart», 3), s) = t, "+
								"                                    h(div(div(i - «auxiliaryStart», 3), s)), "+
								"                                    0), "+
								"                                0))))))")
						lineData := sub.Conjuncts(
							GroupPremises(
								positiveK,
								positiveB,
								positiveM,
								positiveH,
								positiveStep,
								block,
								levels,
								index,
								sites,
								ratio,
								finiteSites,
								inputContext,
								inputsDef,
								targetDef,
								active,
								errorsDef,
								degreesDef,
								basisDef,
								At(
									LineData,
									S, z, U, W, I1, I2, k, s, m, b, h, g, ρ, r, B, l, ι, A, V, γ, Xz, t, HP, LP, PP)),
							"The ratio of the line is an integral valued scalar",
							"The input multiplier of the line is a scalar",
							"The modulus is a scalar",
							"The depth of the line is a site of the block",
							"The labels of the line are finite",
							"The bounded exponents are finite",
							"The exponents of a label of the line are supported on the inputs",
							"A bounded exponent is supported on the inputs")
						powerFormat := sub.Have(
							"At every assignment both stages are tensors on A, and "+
								"the next stage carries the labels of the line at its depth",
							Statement{
								Binders:    "∀e:(num → num).",
								Hypotheses: []string{"e ∈ cone_assignments(V)"},
								Conclusion: "site_tensor_on(field_ring(window_field(S, z)), A, Dg(suc(t), e)) ∧ " +
									"site_tensor_on(field_ring(window_field(S, z)), A, Dg(t, e)) ∧ " +
									"(∀τ:(num → real). Dg(suc(t), e).labels(τ) = COND(τ = conv_depth(g, t), LP, Dg(t, e).labels(τ)))",
							},
							Derive(func(leaf *Argument) {
								e := leaf.FixAs[Fun[Nat, Nat]]("e")
								assignment := leaf.Assume()
								format := leaf.Simplified(GroupPremises(
									positiveK,
									lines,
									block,
									levels,
									index,
									sites,
									ratio,
									finiteSites,
									inputContext,
									attachedContext,
									inputsDef,
									attachedDef,
									sourceDef,
									targetDef,
									tapsDef,
									rowSumDef,
									leftDef,
									rightDef,
									productDef,
									stageDef,
									basisDef,
									assignment,
									At(
										PowerFormat,
										S, z, U, W, I1, I2, k, s, m, b, h, g, ρ, r, B, l, ι, A, V, H, γ, L, Yz, Xz,
										originPart, Fa, Fz, Fx, Fc, Dg, t, LP, e)))
								leaf.Show(
									"Read the formats of the two stages at the assignment",
									By(format))
							}))
						stageFormat := sub.Have(
							"At every stage and assignment the stage tensor has the stage "+
								"labels and the stage coefficient, and the factors are scalars",
							Statement{
								Binders:    "∀step:num. ∀e:(num → num).",
								Hypotheses: []string{"e ∈ cone_assignments(V)"},
								Conclusion: "site_tensor_on(field_ring(window_field(S, z)), A, Dg(step, e)) ∧ " +
									"Dg(step, e).labels = «stageLabels»(step, e) ∧ " +
									"(∀y:((num → real) → num → num). " +
									"    y ∈ indexed_functions(A, λv:(num → real). λi:num. 0, Dg(step, e).labels) ⇒ " +
									"    Dg(step, e).coeff(y) = «stageCoeff»(step, e, y)) ∧ " +
									"(∀y:((num → real) → num → num). " +
									"    originPart(e, y(depth_site(&0))) ∈ window_field(S, z).carrier ∧ " +
									"    (∀j:num. j < s + 1 ⇒ Fc(step, e, y, j) ∈ window_field(S, z).carrier))",
							},
							Derive(func(leaf *Argument) {
								step := leaf.FixAs[Nat]("step")
								e := leaf.FixAs[Fun[Nat, Nat]]("e")
								assignment := leaf.Assume()
								format := leaf.Simplified(GroupPremises(
									positiveK,
									lines,
									block,
									levels,
									index,
									sites,
									ratio,
									finiteSites,
									inputContext,
									attachedContext,
									inputsDef,
									attachedDef,
									sourceDef,
									targetDef,
									tapsDef,
									rowSumDef,
									leftDef,
									rightDef,
									productDef,
									stageDef,
									assignment,
									At(
										StageFormat,
										S, z, U, W, I1, I2, k, s, m, b, h, g, ρ, r, B, l, ι, A, V, H, γ, L, Yz, Xz,
										originPart, Fa, Fz, Fx, Fc, Dg, step, e)))
								leaf.Show(
									"Read the format of the stage at the assignment",
									By(format))
							}))
						depths := sub.Conjuncts(
							GroupPremises(positiveG, At(DistinctDepths, g)),
							"No depth site is the origin",
							"Distinct lines have distinct depth sites")
						later := sub.Have(
							"An earlier line is not the line",
							"∀j:num. j < t ⇒ t ≠ j",
							ByArith())
						fresh := sub.Have(
							"The depth of the line is neither the origin nor an active site of an earlier line",
							"¬(conv_depth(g, t) = depth_site(&0) ∨ conv_depth(g, t) ∈ conv_active(t, g))",
							Derive(func(leaf *Argument) {
								leaf.Do(Simp(Fwd(ConvActiveDef), Fwd(ConvDepthDef)))
								leaf.Show(
									"Distinct lines have distinct depths",
									By(depths[0], depths[1].At(t), later))
							}))
						labels := sub.Have(
							"At the depth of the line the stage carries the labels of the attached term",
							Statement{
								Binders:    "∀e:(num → num).",
								Hypotheses: []string{"e ∈ cone_assignments(V)"},
								Conclusion: "Dg(t, e).labels(conv_depth(g, t)) = " +
									"{label_pack(y) | " +
									"    y:num → num → num | " +
									"    y ∈ " +
									"    indexed_functions({i:num | «site»(i) = conv_depth(g, t)}, " +
									"        λj:num. λc:num. 0, " +
									"        «attachedAlphabet»(L))}",
							},
							Derive(func(leaf *Argument) {
								e := leaf.FixAs[Fun[Nat, Nat]]("e")
								leaf.Assume()
								leaf.Do(stageDef.Rw())
								leaf.Do(sourceDef.Rw())
								leaf.Do(Simp(Fwd(site_tensor.SiteLabelsDef)))
								leaf.Show(
									"The depth is not yet an active site, so the stage reads the attached labels there",
									By(attachedLabels.At(e, depthSite), fresh))
							}))
						basis := sub.Have(
							"The labels of the line pack the alphabets of the input legs at its depth",
							"LP = "+
								"{label_pack(y) | "+
								"    y:num → num → num | "+
								"    y ∈ "+
								"    indexed_functions({i:num | «inputSite»(i) = conv_depth(g, t)}, "+
								"        λj:num. λc:num. 0, "+
								"        «inputAlphabet»(l))}",
							Derive(func(leaf *Argument) {
								leaf.Do(basisDef.Rw())
								leaf.Do(targetDef.Rw())
								leaf.Do(Simp(Fwd(site_tensor.SiteLabelsDef)))
								leaf.Show(
									"The weighted input term carries the labels of the truncated input term",
									By(inputLabels.At(chosen, depthSite)))
							}))
						columns := sub.Have(
							"The packed column of a label of the line, a bounded exponent and a "+
								"word of their row is a label of the stage at the depth of the line",
							Statement{
								Binders: "∀e v q:(num → num). ∀ζ:prod(num → num, num → num).",
								Hypotheses: []string{
									"e ∈ cone_assignments(V)",
									"v ∈ LP",
									"q ∈ HP",
									"ζ ∈ conv_words(k, B, PP(v), q)",
								},
								Conclusion: "Φp(v, q, ζ) ∈ Dg(t, e).labels(conv_depth(g, t))",
							},
							Derive(func(leaf *Argument) {
								e := leaf.FixAs[Fun[Nat, Nat]]("e")
								v := leaf.FixAs[Fun[Nat, Nat]]("v")
								hExp := leaf.FixAs[Fun[Nat, Nat]]("q")
								ζ := leaf.FixAs[Prod[Fun[Nat, Nat], Fun[Nat, Nat]]]("ζ")
								word := leaf.Assume()
								column := leaf.Simplified(GroupPremises(
									positiveG,
									active,
									positiveK,
									truncation,
									errorsDef,
									degreesDef,
									basis,
									packDef,
									labels,
									word,
									At(StageLabels, S, z, k, s, g, B, l, V, L, Dg, t, HP, LP, PP, Φp, e, v, hExp, ζ)))
								leaf.Show(
									"Read the packed column among the labels",
									By(column))
							}))
						unitNonzero := sub.Have(
							"The input multiplier of the line is nonzero",
							"U(t, z) ≠ window_field(S, z).zero",
							ByArith(At(multipliers[0], sub.Term("0"), t), active, positiveK))
						outputUnit := sub.Have(
							"The output multiplier of the line is a scalar",
							"W(t, z) ∈ window_field(S, z).carrier",
							By(active, multipliers[2].At(t)))
						ratioAtLine := sub.Have(
							"The ratio of the line is its output multiplier over the square of its input multiplier",
							"γ(conv_depth(g, t)) = "+
								"window_field(S, z).mul(window_field(S, z).mul(W(t, z), window_field(S, z).inv(U(t, z))), "+
								"    window_field(S, z).inv(U(t, z)))",
							Derive(func(leaf *Argument) {
								leaf.Do(ratio.Rw())
								leaf.Do(Simp(Fwd(ConvRatioDef)))
								leaf.Do(GroupPremises(active, index.At(t)).Rw())
								leaf.Show(
									"The line indexes its own depth",
									Basic())
							}))
						targetLabels := sub.Have(
							"At every assignment the weighted input term carries the origin basis at the origin",
							"∀e:(num → num). e ∈ cone_assignments(V) ⇒ Xz(e).labels(depth_site(&0)) = Lz",
							Derive(func(leaf *Argument) {
								e := leaf.FixAs[Fun[Nat, Nat]]("e")
								leaf.Assume()
								leaf.Do(targetDef.Rw())
								leaf.Do(Simp(Fwd(site_tensor.SiteLabelsDef)))
								leaf.Show(
									"Every assignment packs the same alphabets at the origin as the representative",
									By(inputLabels.At(e, origin), inputLabels.At(chosen, origin), originDef))
							}))
						taps := sub.Have(
							"On the input legs an origin label carries residues on the taps, exponents "+
								"below the level on the coefficient legs and zero on the power legs",
							"∀u:(num → num). "+
								"    u ∈ Lz ⇒ "+
								"    ∀i:num. "+
								"        2 * k ≤ i ∧ i < conv_leg_count(k, s) ⇒ "+
								"        (rem(i - 2 * k, 3) = 0 ⇒ u(num_pair(i, 0)) ∈ S.ring(z).carrier) ∧ "+
								"        (rem(i - 2 * k, 3) = 2 ⇒ u(num_pair(i, 0)) < l) ∧ "+
								"        (rem(i - 2 * k, 3) = 1 ⇒ u(num_pair(i, 0)) = 0)",
							By(originBasis, positiveG, At(OriginLabels, S, z, k, s, l, g, Lz)))
						rows := sub.Have(
							"On every word the next stage is a scalar times the power of the "+
								"ratio times the power column, and the stage reads the packed columns",
							Statement{
								Binders: "∀e:(num → num). ∀y:((num → real) → num → num).",
								Hypotheses: []string{
									"e ∈ cone_assignments(V)",
									"y ∈ indexed_functions(A, λτ:(num → real). λr:num. 0, Dg(suc(t), e).labels)",
								},
								Conclusion: "∃q:(num → num). " +
									"∃c w:(num → rational_function(complex)). " +
									"∃β:rational_function(complex). " +
									"    q ∈ HP ∧ " +
									"    β ∈ window_field(S, z).carrier ∧ " +
									"    (∀i:num. i < 2 * k ⇒ c(i) ∈ window_field(S, z).carrier) ∧ " +
									"    (∀j:num. " +
									"        j < 2 * k - 1 ⇒ " +
									"        w(j) = " +
									"        window_field(S, z).mul(module_sum(window_field(S, z).add, " +
									"                window_field(S, z).zero, " +
									"                conv_diag(k, j), " +
									"                λi:num. " +
									"                    window_field(S, z).mul(window_field(S, z).mul(U(t, z), c(i)), " +
									"                        window_field(S, z).mul(U(t, z), c(k + (j - i))))), " +
									"            γ(conv_depth(g, t)))) ∧ " +
									"    Dg(suc(t), e).coeff(y) = " +
									"    window_field(S, z).mul(β, " +
									"        window_field(S, z).mul(monoid_pow(window_field(S, z).mul, " +
									"                window_field(S, z).one, " +
									"                γ(conv_depth(g, t)), " +
									"                conv_gain(k, B, PP(y(conv_depth(g, t))))), " +
									"            module_sum(window_field(S, z).mul, " +
									"                window_field(S, z).one, " +
									"                {i:num | i < 2 * k}, " +
									"                λi:num. " +
									"                    power_query_entry(window_field(S, z), " +
									"                        U(t, z), " +
									"                        S.modulus(z), " +
									"                        c(i), " +
									"                        PP(y(conv_depth(g, t)), i), " +
									"                        q(i))))) ∧ " +
									"    (∀h:(num → num). ∀ζ:prod(num → num, num → num). " +
									"        h ∈ HP ∧ " +
									"        (∀i:num. i < 2 * k ⇒ h(i) ≤ PP(y(conv_depth(g, t)), i)) ∧ " +
									"        ζ ∈ conv_words(k, B, PP(y(conv_depth(g, t))), h) ⇒ " +
									"        Dg(t, e).coeff( " +
									"            λτ:(num → real). COND(τ = conv_depth(g, t), Φp(y(conv_depth(g, t)), h, ζ), y(τ))) = " +
									"        window_field(S, z).mul(β, " +
									"            window_field(S, z).mul(window_field(S, z).mul( " +
									"                    monomial_eval(field_ring(window_field(S, z)), w, fst(ζ)), " +
									"                    monomial_eval(field_ring(window_field(S, z)), " +
									"                        λi:num. window_field(S, z).mul(U(t, z), c(i)), " +
									"                        snd(ζ))), " +
									"                module_sum(window_field(S, z).mul, " +
									"                    window_field(S, z).one, " +
									"                    {i:num | i < 2 * k}, " +
									"                    λi:num. " +
									"                        power_query_entry(window_field(S, z), " +
									"                            window_field(S, z).mul(U(t, z), γ(conv_depth(g, t))), " +
									"                            S.modulus(z), " +
									"                            window_field(S, z).zero, " +
									"                            h(i), " +
									"                            q(i))))))",
							},
							Derive(func(leaf *Argument) {
								e := leaf.FixAs[Fun[Nat, Nat]]("e")
								y := leaf.FixAs[Fun2[Fun[Nat, Real], Nat, Nat]]("y")
								word := leaf.Assume()
								row := leaf.Simplified(GroupPremises(
									rowSumDef,
									leftDef,
									rightDef,
									productDef,
									active,
									errorsDef,
									degreesDef,
									packDef,
									positiveK,
									positiveG,
									originSite,
									lineData[3],
									scalarField,
									lineData[1],
									unitNonzero,
									outputUnit,
									ratioAtLine,
									targetLabels,
									units,
									taps,
									powerFormat,
									columns,
									stageFormat,
									word,
									At(
										ActiveRows,
										S, z, U, W, k, s, g, B, l, A, V, γ, Lz, Yz, Xz, originPart, Fa, Fz, Fx, Fc, Dg, t,
										HP, LP, PP, Φp, e, y)))
								leaf.Show(
									"Read the row substitution at the word",
									By(row))
							}))
						restriction := sub.Simplified(GroupPremises(
							correction,
							lineData[0],
							lineData[1],
							lineData[2],
							lineData[3],
							lineData[4],
							lineData[5],
							lineData[6],
							lineData[7],
							powerFormat,
							columns,
							rows,
							At(
								PowerRestriction,
								k,
								B,
								F,
								ν,
								sub.Term("U(t, z)"),
								sub.Term("γ(conv_depth(g, t))"),
								sub.Term("S.modulus(z)"),
								A,
								depthSite,
								sub.Term("cone_assignments(V)"),
								LP,
								HP,
								sub.Term("Dg(suc(t))"),
								sub.Term("Dg(t)"),
								PP,
								Φp)))
						sub.Show(
							"The power correction of the rows of the line restricts the next stage to the stage",
							By(restriction))
					}))
				levelBound := arg.Have(
					"The level of the attached term is at least the level of the input term",
					"l ≤ L",
					ByArith(truncation, positiveK))
				guard := arg.Have(
					"The guard line needs no extraction",
					"simultaneous_restriction(window_field(S, z), "+
						"    window_valuation(S, z), "+
						"    A, "+
						"    cone_assignments(«inputs»), "+
						"    Dg(suc(s)), "+
						"    Dg(s))",
					Derive(func(sub *Argument) {
						V, inputsDef := sub.LetAs[ConeContext[blockScalar]]("V", "«inputs»")
						H, attachedDef := sub.LetAs[ConeContext[blockScalar]]("H", "«attached»")
						step := sub.Simplified(GroupPremises(
							positiveK,
							lines,
							positiveG,
							levelBound,
							block,
							levels,
							index,
							sites,
							ratio,
							finiteSites,
							inputContext,
							attachedContext,
							inputsDef,
							attachedDef,
							sourceDef,
							targetDef,
							tapsDef,
							rowSumDef,
							leftDef,
							rightDef,
							productDef,
							stageDef,
							At(
								GuardStep,
								S, z, U, W, I1, I2, k, s, m, b, h, g, ρ, r, B, l, ι, A, V, H, γ, L, Yz, Xz,
								originPart, Fa, Fz, Fx, Fc, Dg)))
						sub.Show(
							"The guard step of the chain restricts the stage after the guard line to the stage before it",
							By(step))
					}))
				transition := arg.Have(
					"Each of the s + 1 lines restricts the next stage to the stage",
					Statement{
						Binders:    "∀t:num.",
						Hypotheses: []string{"t ≤ s"},
						Conclusion: "simultaneous_restriction(window_field(S, z), " +
							"    window_valuation(S, z), " +
							"    A, " +
							"    cone_assignments(«inputs»), " +
							"    Dg(suc(t)), " +
							"    Dg(t))",
					},
					ByArith(activeStep, guard))
				allSteps := arg.Have(
					"The composite of the first t lines restricts the stage after them to the first stage",
					Statement{
						Binders:    "∀t:num.",
						Hypotheses: []string{"t ≤ s + 1"},
						Conclusion: "simultaneous_restriction(window_field(S, z), " +
							"    window_valuation(S, z), " +
							"    A, " +
							"    cone_assignments(«inputs»), " +
							"    Dg(t), " +
							"    Dg(0))",
					},
					Derive(func(sub *Argument) {
						sub.Induct("t")
						sub.Base(
							"The first stage restricts to itself",
							func(leaf *Argument) {
								firstLine := leaf.Have(
									"The first line restricts the second stage to the first",
									"simultaneous_restriction(window_field(S, z), "+
										"    window_valuation(S, z), "+
										"    A, "+
										"    cone_assignments(«inputs»), "+
										"    Dg(suc(0)), "+
										"    Dg(0))",
									ByArith(transition.At(leaf.Term("0"))))
								tensors := leaf.Have(
									"At every assignment the first stage is a tensor on A",
									Statement{
										Binders:    "∀e:(num → num).",
										Hypotheses: []string{"e ∈ cone_assignments(«inputs»)"},
										Conclusion: "site_tensor_on(field_ring(window_field(S, z)), A, Dg(0, e))",
									},
									By(
										firstLine,
										At(
											simultaneous_restriction.SimultaneousRestrictionSourceOn,
											F,
											ν,
											A,
											assignments,
											leaf.Term("Dg(suc(0))"),
											leaf.Term("Dg(0)"))))
								leaf.Show(
									"A family of tensors on A restricts to itself",
									By(
										tensors,
										At(
											simultaneous_restriction.SimultaneousRestrictionRefl,
											F,
											ν,
											A,
											assignments,
											leaf.Term("Dg(0)"),
											leaf.Term("Dg(0)"))))
							})
						sub.Step(
							"Compose the restriction of one more line",
							func(leaf *Argument, previous Fact) {
								within := leaf.Assume()
								leaf.Show(
									"The line is one of the s + 1 lines, and restrictions compose",
									ByArith(
										transition,
										within,
										previous,
										At(
											simultaneous_restriction.SimultaneousRestrictionCompose,
											F,
											ν,
											A,
											assignments,
											leaf.Term("Dg(suc(t))"),
											leaf.Term("Dg(t)"),
											leaf.Term("Dg(0)"))))
							})
					}))
				arg.Show(
					"The composite of all s + 1 lines carries the substituted tensor to the weighted input term",
					ByArith(
						initial,
						final,
						allSteps.At(arg.Term("s + 1")),
						At(
							simultaneous_restriction.SimultaneousRestrictionOnIndexSet,
							F,
							ν,
							A,
							assignments,
							arg.Term("Dg(s + 1)"),
							arg.Term("Dg(0)"),
							Xz,
							Zz)))
			}))
		a.Show(
			"Compose the restriction at the origin with the restrictions at the active lines",
			By(
				originStep,
				depth,
				At(
					simultaneous_restriction.SimultaneousRestrictionCompose,
					F,
					ν,
					A,
					assignments,
					a.Term("«weighted»"),
					Zz,
					Yz)))
	}),
})}
