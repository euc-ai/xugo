// convolution_stages_end.go — the last stage of the restriction of a
// block: after every active line is processed the stage tensor is the
// weighted input tensor, whose coefficient at a word is the product over
// the active sites of the weights the word carries there times the
// coefficient of the truncated input term at the word.

package convolution_window

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/ultrametric_log_abs"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_div_mod"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_context"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/index_placement"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_functional"
	"github.com/euc-ai/xugo/library/registry"
)

// StagesEnd — after every active line is processed the stage
// tensor of a block at an assignment is the weighted input tensor: both
// carry the labels of the truncated input term at every site, and on each
// word the tap factor times the product of the line factors is the product
// over the active sites of the weight of the word times the tap factor
// times the product of the input factors, which is the coefficient of the
// input term at the word. At the last stage every active line carries its
// weight, the weights collect into the product over the active sites, and
// the coefficient of the truncated input term is read off the body of the
// input list through the numerical entries of the word.
var StagesEnd = stagesEndThm{family.Add(registry.ProofEntry{
	Name: "StagesEnd",
	Key:  "prop_1a8a4bc6be5bac00",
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
			"∀Yz Xz:((num → num) → site_tensor(rational_function(complex), num → real)). " +
			"∀originPart:((num → num) → (num → num) → rational_function(complex)). " +
			"∀Fa Fz Fx:((num → num) → (num → num) → (num → num) → num → rational_function(complex)). " +
			"∀Fc:(num → (num → num) → ((num → real) → num → num) → num → rational_function(complex)). " +
			"∀Dg:(num → (num → num) → site_tensor(rational_function(complex), num → real)). " +
			"∀e:(num → num).",
		Hypotheses: []string{
			"window_block_on(S, z)",
			"0 < k",
			"0 < s",
			"∀j:num. j < s + 1 ⇒ U(j, z) ∈ window_field(S, z).carrier",
			"∀j:num. j < s ⇒ W(j, z) ∈ window_field(S, z).carrier",
			"A = conv_sites(k, s, g, r, I₁, I₂)",
			"finite(A)",
			"cone_context_on(window_field(S, z), window_valuation(S, z), «inputs»)",
			"∀j:num. j < s ⇒ ι(conv_depth(g, j)) = j",
			"J = conv_active(s, g)",
			"γ = conv_ratio(S, z, U, W, ι)",
			"Yz = " +
				"λx:(num → num). " +
				"    cone_term(window_field(S, z), cone_truncate(window_field(S, z), L, «attached»), x)",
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
			"Fx = " +
				"λinput q p:(num → num). λj:num. " +
				"    window_field(S, z).mul(monoid_pow(window_field(S, z).mul, " +
				"            window_field(S, z).one, " +
				"            γ(conv_depth(g, j)), " +
				"            conv_gain(k, B, λi:num. p(num_pair(conv_leg(k, s, i, j) + 1, 0)))), " +
				"        Fa(input, q, p, j))",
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
		Conclusion: "Dg(s + 1, e) = Xz(e)",
		Abbrev: Abbrev{
			{Name: "inputs", Text: "conv_inputs(S, z, U, I₁, I₂, k, s, g)"},
			{Name: "attached", Text: "conv_attached(S, z, U, W, I₁, I₂, k, s, g)"},
			{Name: "auxiliaryStart", Text: "conv_leg_count(k, s) + 3 * conv_output_count(k, s)"},
			{Name: "residues", Text: "{number_label(a) | a:num | a ∈ S.ring(z).carrier}"},
			{Name: "inputTerm", Text: "λx:(num → num). " +
				"    cone_term(window_field(S, z), cone_truncate(window_field(S, z), l, «inputs»), x)"},
			// The weight of a word at an active site: the correction ratio of
			// the site to the gain of the exponents the word carries on the
			// power legs of the input queries of its line.
			{Name: "weight", Text: "λv:(num → real). λα:(num → num). " +
				"    monoid_pow(window_field(S, z).mul, " +
				"        window_field(S, z).one, " +
				"        γ(v), " +
				"        conv_gain(k, B, λi:num. α(num_pair(conv_leg(k, s, i, ι(v)) + 1, 0))))"},
			// The product over the active sites of the weights of a word.
			{Name: "siteWeight", Text: "λy:((num → real) → num → num). " +
				"    module_sum(window_field(S, z).mul, " +
				"        window_field(S, z).one, " +
				"        J, " +
				"        λδ:(num → real). «weight»(δ, y(δ)))"},
			// The weight of a word on the active line j: the power of the
			// ratio of the line to the gain of the exponents the word carries
			// on the power legs of the input queries of the line.
			{Name: "linePower", Text: "λy:((num → real) → num → num). λj:num. " +
				"    monoid_pow(window_field(S, z).mul, " +
				"        window_field(S, z).one, " +
				"        γ(conv_depth(g, j)), " +
				"        conv_gain(k, B, λi:num. y(conv_depth(g, j), num_pair(conv_leg(k, s, i, j) + 1, 0))))"},
			// The tap factor of a word times the product of its input factors
			// over the s + 1 lines.
			{Name: "tapProduct", Text: "λy:((num → real) → num → num). " +
				"    window_field(S, z).mul(originPart(e, y(depth_site(&0))), " +
				"        module_sum(window_field(S, z).mul, " +
				"            window_field(S, z).one, " +
				"            {j:num | j < s + 1}, " +
				"            λj:num. Fa(e, y(depth_site(&0)), y(conv_depth(g, j)), j)))"},
			// The labels of the stage tensor: the new basis at the origin and
			// the active sites of the first t lines, the old basis elsewhere.
			{Name: "stageLabels", Text: "λt:num. λe:(num → num). λv:(num → real). " +
				"    COND(v = depth_site(&0) ∨ v ∈ conv_active(t, g), Xz(e).labels(v), Yz(e).labels(v))"},
			// The coefficient of a word at stage t: the tap factor times the
			// factors of the s + 1 lines.
			{Name: "stageCoeff", Text: "λt:num. λe:(num → num). λy:((num → real) → num → num). " +
				"    window_field(S, z).mul(originPart(e, y(depth_site(&0))), " +
				"        module_sum(window_field(S, z).mul, " +
				"            window_field(S, z).one, " +
				"            {j:num | j < s + 1}, " +
				"            λj:num. Fc(t, e, y, j)))"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		// On a word of its labels the coefficient of the truncated input
		// term is the coefficient of the body of the input list at the
		// numerical entries of the word: every label of a leg is the number
		// label of its first entry.
		inputCoefficient := ctx.Lemma(Statement{
			Binders: "∀S:window_system(D). " +
				"∀z:D. " +
				"∀U W:(num → D → rational_function(complex)). " +
				"∀I₁ I₂:prod(real, real). " +
				"∀k s:num. " +
				"∀g:real. " +
				"∀l:num. " +
				"∀e:(num → num). " +
				"∀y:((num → real) → num → num).",
			Hypotheses: []string{
				"finite(window_group(S, z).carrier)",
				"∀v:(num → real). y(v) ∈ «inputTerm»(e).labels(v)",
			},
			Conclusion: "«inputTerm»(e).coeff(y) = " +
				"«inputs».body(e).coeff(λi:num. " +
				"        COND(i < «inputs».legs, number_label(y(«inputs».site(i), num_pair(i, 0))), λj:num. 0))",
		}, func(
			a *Argument,
			S *Expr[WindowSystem[D]],
			z *Expr[D],
			U, W *Arrow2[Nat, D, blockScalar],
			I1, I2 *Expr[Prod[Real, Real]],
			k, s *Expr[Nat],
			g *Expr[Real],
			l *Expr[Nat],
			e *Arrow[Nat, Nat],
			y *Expr[Fun2[Fun[Nat, Real], Nat, Nat]],
			finiteGroup, admissible Fact,
		) {
			inputs := a.TermAs[ConeContext[blockScalar]]("«inputs»")
			legs := a.Conjuncts(
				GroupPremises(finiteGroup, At(QueryLegs, S, z, U, W, I1, I2, k, s, g, l, l)),
				"The input list has conv_leg_count(k, s) legs",
				"Each leg of the input list sits at its site",
				"Each leg of the truncated input list carries the residues, the bounded degrees or the zero label",
				"The attached list has its legs",
				"Each leg of the attached list sits at its site",
				"Each leg of the truncated attached list carries its alphabet")
			count := a.Unfolded(legs[0], ConvLegCountDef)
			numeric := a.Have(
				"Every label of a leg of the truncated input list is the number "+
					"label of its first entry, and past the legs it is the zero label",
				Statement{
					Binders:    "∀i:num. ∀w:(num → num).",
					Hypotheses: []string{"w ∈ cone_truncate(window_field(S, z), l, «inputs»).body(e).labels(i)"},
					Conclusion: "w = COND(i < «inputs».legs, number_label(w(0)), λj:num. 0)",
				},
				Derive(func(b *Argument) {
					i := b.FixAs[Nat]("i")
					w := b.FixAs[Fun[Nat, Nat]]("w")
					member := b.Assume()
					kinds := b.Have(
						"The label set of the leg is the residues, the bounded degrees or the zero label alone",
						"cone_truncate(window_field(S, z), l, «inputs»).body(e).labels(i) = «residues» ∨ "+
							"cone_truncate(window_field(S, z), l, «inputs»).body(e).labels(i) = number_labels(l) ∨ "+
							"cone_truncate(window_field(S, z), l, «inputs»).body(e).labels(i) = {λj:num. 0}",
						By(legs[2].At(e, i)))
					alphabet := b.Have(
						"The label is a residue symbol, a bounded degree or the zero label",
						"w ∈ «residues» ∨ w ∈ number_labels(l) ∨ w ∈ {λj:num. 0}",
						Derive(func(c *Argument) {
							c.Do(kinds.SplitDisj(LeftHolds(
								"The leg carries a numerical alphabet",
								Given(func(d *Argument, numerical Fact) {
									d.Do(numerical.SplitDisj(LeftHolds(
										"The leg carries the residues",
										Given(func(d1 *Argument, residues Fact) {
											d1.Show(
												"The label is a residue symbol",
												By(Normalized, member, residues))
										})), RightHolds(
										"The leg carries the bounded degrees",
										Given(func(d1 *Argument, degrees Fact) {
											d1.Show(
												"The label is a bounded degree",
												By(Normalized, member, degrees))
										}))))
								})), RightHolds(
								"The leg carries the zero label alone",
								Given(func(d *Argument, zero Fact) {
									d.Show(
										"The label is the zero label",
										By(member, zero))
								}))))
						}))
					recovered := b.Have(
						"A label of any of the three kinds is the number label of its first entry",
						"w = number_label(w(0))",
						By(alphabet, At(NumberLabel, S, z, l, w)))
					b.Cases(b.TermAs[Bool]("i < «inputs».legs"))
					b.When(
						"On a leg the label is the number label of its first entry",
						func(c *Argument, onLeg Fact) {
							c.Show(
								"Read the label from its first entry",
								By(onLeg, recovered))
						})
					b.Otherwise(
						"Past the legs only the zero label remains",
						func(c *Argument, pastLegs Fact) {
							beyond := c.Have(
								"The index lies past the inputs and past the input legs",
								"¬(i < 2 * k) ∧ ¬(i < conv_leg_count(k, s))",
								ByArith(pastLegs, count, legs[0]))
							zero := c.Have(
								"The label of a leg past the input legs is the zero label",
								"w ∈ {λj:num. 0}",
								By(member, beyond, legs[2].At(e, i)))
							c.Show(
								"The zero label is the label past the legs",
								BySets(zero, pastLegs))
						})
				}))
			a.Show(
				"Read the coefficient of the truncated term off the body of the list",
				By(numeric, admissible, At(NumberCoefficients, a.Term("window_field(S, z)"), inputs, l, e, y)))
		})
		// Off a point and a set that carry every leg of two lists, the
		// truncated terms of both lists have the same labels: the one-point
		// set of the zero label.
		offGrid := ctx.Lemma(Statement{
			Binders: "∀K:field_ops(rational_function(complex)). " +
				"∀o:(num → real). " +
				"∀X:set(num → real). " +
				"∀l L:num. " +
				"∀V H:cone_context(rational_function(complex)). " +
				"∀e:(num → num). " +
				"∀v:(num → real).",
			Hypotheses: []string{
				"∀i:num. V.site(i) = o ∨ V.site(i) ∈ X",
				"∀i:num. H.site(i) = o ∨ H.site(i) ∈ X",
				"¬(v = o ∨ v ∈ X)",
			},
			Conclusion: "cone_term(K, cone_truncate(K, l, V), e).labels(v) = " +
				"cone_term(K, cone_truncate(K, L, H), e).labels(v)",
		}, func(
			a *Argument,
			K *Expr[FieldOps[blockScalar]],
			o *Expr[Fun[Nat, Real]],
			X *Expr[Set[Fun[Nat, Real]]],
			l, L *Expr[Nat],
			V, H *Expr[ConeContext[blockScalar]],
			e *Arrow[Nat, Nat],
			v *Expr[Fun[Nat, Real]],
			firstLegs, secondLegs, off Fact,
		) {
			a.Do(Simp(
				Fwd(cone_context.ConeTermDef),
				Fwd(cone_context.ConeTruncateDef),
				Fwd(cone_context.ConeBodyDef),
				Fwd(cone_context.ConeSiteDef),
				Fwd(index_placement.SiteGroupDef),
				Fwd(site_tensor.SiteLabelsDef)))
			noSecond := a.Have(
				"No leg of the second list sits at the site",
				"{i:num | H.site(i) = v} = ∅",
				BySets(off, secondLegs))
			a.Do(noSecond.Rw())
			noFirst := a.Have(
				"No leg of the first list sits at the site",
				"{i:num | V.site(i) = v} = ∅",
				BySets(off, firstLegs))
			a.Do(noFirst.Rw())
			a.Do(Simp(Fwd(indexed_functions.IndexedFunctionsEmpty)))
			a.Do(Basic())
		})
		// The product over the active sites of the weights of a word is the
		// product over the active lines of the powers of their ratios, and a
		// scalar: the depth map indexes the active sites by the lines.
		activeProduct := ctx.Lemma(Statement{
			Binders: "∀S:window_system(D). " +
				"∀z:D. " +
				"∀U W:(num → D → rational_function(complex)). " +
				"∀k s B:num. " +
				"∀g:real. " +
				"∀J:set(num → real). " +
				"∀ι:((num → real) → num). " +
				"∀γ:((num → real) → rational_function(complex)). " +
				"∀y:((num → real) → num → num).",
			Hypotheses: []string{
				"field_on(window_field(S, z))",
				"∀j:num. j < s + 1 ⇒ U(j, z) ∈ window_field(S, z).carrier",
				"∀j:num. j < s ⇒ W(j, z) ∈ window_field(S, z).carrier",
				"J = conv_active(s, g)",
				"∀j:num. j < s ⇒ ι(conv_depth(g, j)) = j",
				"γ = conv_ratio(S, z, U, W, ι)",
			},
			Conclusion: "(∀j:num. j < s ⇒ «linePower»(y, j) ∈ window_field(S, z).carrier) ∧ " +
				"«siteWeight»(y) = " +
				"module_sum(window_field(S, z).mul, window_field(S, z).one, {j:num | j < s}, «linePower»(y)) ∧ " +
				"«siteWeight»(y) ∈ window_field(S, z).carrier",
		}, func(
			a *Argument,
			S *Expr[WindowSystem[D]],
			z *Expr[D],
			U, W *Arrow2[Nat, D, blockScalar],
			k, s, B *Expr[Nat],
			g *Expr[Real],
			J *Expr[Set[Fun[Nat, Real]]],
			ι *Arrow[Fun[Nat, Real], Nat],
			γ *Arrow[Fun[Nat, Real], blockScalar],
			y *Expr[Fun2[Fun[Nat, Real], Nat, Nat]],
			scalarField, inputUnits, outputUnits, activeSites, lineIndex, ratio Fact,
		) {
			monoid := comm_ring.MulMonoidOn.Read(field.RingOn.Read(scalarField))
			ratios := a.Have(
				"The ratio at the depth of each active line is a scalar",
				"∀j:num. j < s ⇒ γ(conv_depth(g, j)) ∈ window_field(S, z).carrier",
				Derive(func(b *Argument) {
					j := b.FixAs[Nat]("j")
					active := b.Assume()
					line := b.Have(
						"An active line is one of the s + 1 lines",
						"j < s + 1",
						ByArith(active))
					b.Do(ratio.Rw())
					b.Do(Simp(Fwd(ConvRatioDef)))
					b.Show(
						"The ratio is a product of the output multiplier and two inverses of the input multiplier",
						By(
							active,
							lineIndex.At(j),
							line,
							inputUnits.At(j),
							outputUnits.At(j),
							At(field.InvIn.Read(scalarField), b.Term("U(j, z)")),
							At(
								comm_ring.MulIn.Read(field.RingOn.Read(scalarField)),
								b.Term("W(j, z)"),
								b.Term("window_field(S, z).inv(U(j, z))")),
							At(
								comm_ring.MulIn.Read(field.RingOn.Read(scalarField)),
								b.Term("window_field(S, z).mul(W(j, z), window_field(S, z).inv(U(j, z)))"),
								b.Term("window_field(S, z).inv(U(j, z))"))))
				}))
			powers := a.Have(
				"The power of the ratio of each active line is a scalar",
				"∀j:num. j < s ⇒ «linePower»(y, j) ∈ window_field(S, z).carrier",
				Derive(func(b *Argument) {
					j := b.FixAs[Nat]("j")
					active := b.Assume()
					b.Show(
						"A power of a scalar is a scalar",
						By(
							active,
							ratios.At(j),
							At(
								comm_monoid.PowIn.Read(monoid),
								b.Term("γ(conv_depth(g, j))"),
								b.Term("conv_gain(k, B, λi:num. y(conv_depth(g, j), num_pair(conv_leg(k, s, i, j) + 1, 0)))"))))
				}))
			read := a.Have(
				"The weight of the word at the depth of an active line is the power of the ratio of the line",
				"∀j:num. j < s ⇒ «weight»(conv_depth(g, j), y(conv_depth(g, j))) = «linePower»(y, j)",
				Derive(func(b *Argument) {
					j := b.FixAs[Nat]("j")
					active := b.Assume()
					b.Show(
						"The index of the depth of the line is the line",
						By(active, lineIndex.At(j)))
				}))
			active := a.Unfolded(activeSites, ConvActiveDef)
			image := a.Have(
				"The active sites are the image of the active lines under the depth map",
				"J = image(λj:num. conv_depth(g, j), {j:num | j < s})",
				BySets(active))
			distinct := a.Have(
				"The depth map separates the active lines, having the index as a left inverse",
				"injective_on({j:num | j < s}, λj:num. conv_depth(g, j))",
				BySets(
					lineIndex,
					At(functions.InjectiveOnDef, a.Term("{j:num | j < s}"), a.Term("λj:num. conv_depth(g, j)"))))
			indexed := a.Have(
				"The product over the active lines of the powers of their ratios is a scalar",
				"module_sum(window_field(S, z).mul, window_field(S, z).one, {j:num | j < s}, «linePower»(y)) ∈ "+
					"window_field(S, z).carrier",
				BySets(
					powers,
					At(finite_sum.ModuleSumIn.Read(monoid), a.Term("{j:num | j < s}"), a.Term("«linePower»(y)")),
					num_segment.FiniteBelowStrict))
			product := a.Have(
				"The product of the weights over the active sites is the product over the active lines",
				"«siteWeight»(y) = "+
					"module_sum(window_field(S, z).mul, window_field(S, z).one, {j:num | j < s}, «linePower»(y))",
				Derive(func(b *Argument) {
					b.Do(image.Rw())
					values := b.Have(
						"The weight at the depth of each active line is a scalar",
						Statement{
							Binders:    "∀j:num.",
							Hypotheses: []string{"j ∈ {j:num | j < s}"},
							Conclusion: "«weight»(conv_depth(g, j), y(conv_depth(g, j))) ∈ window_field(S, z).carrier",
						},
						Derive(func(c *Argument) {
							j := c.FixAs[Nat]("j")
							member := c.Assume()
							bound := c.Have(
								"An active line lies below s",
								"j < s",
								BySets(member))
							c.Show(
								"The weight is the power of the ratio of the line",
								By(bound, read.At(j), powers.At(j)))
						}))
					equal := b.Have(
						"The weight at the depth of each active line is the power of the ratio of the line",
						"∀j:num. j ∈ {j:num | j < s} ⇒ «weight»(conv_depth(g, j), y(conv_depth(g, j))) = «linePower»(y, j)",
						Derive(func(c *Argument) {
							j := c.FixAs[Nat]("j")
							member := c.Assume()
							bound := c.Have(
								"An active line lies below s",
								"j < s",
								BySets(member))
							c.Show(
								"Read the weight at the depth",
								By(bound, read.At(j)))
						}))
					finite := b.Have(
						"The active lines form a finite set",
						"finite({j:num | j < s})",
						By(num_segment.FiniteBelowStrict))
					b.Show(
						"Sum over the image of the active lines under the depth map",
						By(
							finite,
							distinct,
							equal,
							values,
							At(
								finite_sum.ModuleSumImage.Read(monoid),
								b.Term("{j:num | j < s}"),
								b.Term("λj:num. conv_depth(g, j)"),
								b.Term("λδ:(num → real). «weight»(δ, y(δ))")),
							At(
								finite_sum.ModuleSumCongruence,
								b.Term("window_field(S, z).mul"),
								b.Term("window_field(S, z).one"),
								b.Term("{j:num | j < s}"),
								b.Term("λj:num. «weight»(conv_depth(g, j), y(conv_depth(g, j)))"),
								b.Term("«linePower»(y)"))))
				}))
			a.Show(
				"Collect the three facts",
				By(powers, product, indexed))
		})
		// In a field, a product of s + 1 factors of which the first s carry a
		// weight is the product of the weights times the unweighted product.
		lineProduct := ctx.Lemma(Statement{
			Binders: "∀K:field_ops(rational_function(complex)). " +
				"∀P Q R:(num → rational_function(complex)). " +
				"∀s:num. " +
				"∀entry:rational_function(complex).",
			Hypotheses: []string{
				"field_on(K)",
				"entry ∈ K.carrier",
				"∀j:num. j < s ⇒ P(j) ∈ K.carrier",
				"∀j:num. j < s + 1 ⇒ Q(j) ∈ K.carrier",
				"∀j:num. j < s + 1 ⇒ R(j) = COND(j < s, K.mul(P(j), Q(j)), Q(j))",
			},
			Conclusion: "K.mul(entry, module_sum(K.mul, K.one, {j:num | j < s + 1}, λj:num. R(j))) = " +
				"K.mul(module_sum(K.mul, K.one, {j:num | j < s}, λj:num. P(j)), " +
				"    K.mul(entry, module_sum(K.mul, K.one, {j:num | j < s + 1}, λj:num. Q(j))))",
		}, func(
			a *Argument,
			K *Expr[FieldOps[blockScalar]],
			P, Q, R *Arrow[Nat, blockScalar],
			s *Expr[Nat],
			entry *Expr[blockScalar],
			fieldOn, initial, weights, inputs, definition Fact,
		) {
			monoid := comm_ring.MulMonoidOn.Read(field.RingOn.Read(fieldOn))
			count := a.Have(
				"The full grid has one more line than the active grid",
				"s + 1 = suc(s)",
				ByArith())
			active := a.Have(
				"On an active line the factor is the weight times the input, which is a scalar",
				"∀j:num. j < s ⇒ Q(j) ∈ K.carrier ∧ R(j) = K.mul(P(j), Q(j))",
				Derive(func(b *Argument) {
					j := b.FixAs[Nat]("j")
					line := b.Assume()
					b.Show(
						"An active line is one of the s + 1 lines, so its factor is defined and its input is a scalar",
						ByArith(definition.At(j), inputs.At(j), line))
				}))
			boundary := a.Have(
				"On the guard line the factor is the input",
				"R(s) = Q(s)",
				ByArith(definition.At(s)))
			weight := a.Have(
				"The product of the weights is a scalar",
				"module_sum(K.mul, K.one, {j:num | j < s}, λj:num. P(j)) ∈ K.carrier",
				BySets(
					weights,
					At(finite_sum.ModuleSumIn.Read(monoid), a.Term("{j:num | j < s}"), a.Term("λj:num. P(j)")),
					num_segment.FiniteBelowStrict))
			input := a.Have(
				"The product of the inputs of the active lines is a scalar",
				"module_sum(K.mul, K.one, {j:num | j < s}, λj:num. Q(j)) ∈ K.carrier",
				BySets(
					active,
					At(finite_sum.ModuleSumIn.Read(monoid), a.Term("{j:num | j < s}"), a.Term("λj:num. Q(j)")),
					num_segment.FiniteBelowStrict))
			separate := a.Have(
				"The product over the active lines splits into the weights and the inputs",
				"module_sum(K.mul, K.one, {j:num | j < s}, λj:num. R(j)) = "+
					"K.mul(module_sum(K.mul, K.one, {j:num | j < s}, λj:num. P(j)), "+
					"    module_sum(K.mul, K.one, {j:num | j < s}, λj:num. Q(j)))",
				BySets(
					Normalized,
					weights,
					active,
					At(
						finite_sum.ModuleSumCongruence,
						a.Term("K.mul"),
						a.Term("K.one"),
						a.Term("{j:num | j < s}"),
						a.Term("λj:num. R(j)"),
						a.Term("λj:num. K.mul(P(j), Q(j))")),
					At(
						finite_sum.ModuleSumAdd.Read(monoid),
						a.Term("{j:num | j < s}"),
						a.Term("λj:num. P(j)"),
						a.Term("λj:num. Q(j)")),
					num_segment.FiniteBelowStrict))
			last := a.Have(
				"The input of the guard line is a scalar",
				"Q(s) ∈ K.carrier",
				ByArith(inputs.At(s)))
			combined := a.Have(
				"Every factor is a scalar",
				"∀j:num. j < suc(s) ⇒ R(j) ∈ K.carrier",
				Derive(func(b *Argument) {
					j := b.FixAs[Nat]("j")
					within := b.Assume()
					b.Cases(b.TermAs[Bool]("j < s"))
					b.When(
						"On an active line the factor is a product of two scalars",
						func(c *Argument, line Fact) {
							c.Show(
								"Multiply the weight and the input",
								By(
									Normalized,
									weights.At(j),
									active.At(j),
									line,
									At(comm_ring.MulIn.Read(field.RingOn.Read(fieldOn)), c.Term("P(j)"), c.Term("Q(j)"))))
						})
					b.Otherwise(
						"On the guard line the factor is the input",
						func(c *Argument, guard Fact) {
							c.Show(
								"The guard line is the line s",
								ByArith(guard, within, boundary, last))
						})
				}))
			values := a.Have(
				"Every input is a scalar",
				"∀j:num. j < suc(s) ⇒ Q(j) ∈ K.carrier",
				By(Normalized, count, inputs))
			full := a.Have(
				"Split off the input of the guard line",
				"module_sum(K.mul, K.one, {j:num | j < suc(s)}, λj:num. Q(j)) = "+
					"K.mul(module_sum(K.mul, K.one, {j:num | j < s}, λj:num. Q(j)), Q(s))",
				By(values, At(finite_sum.ModuleSumBelowClauses.Read(monoid), a.Term("λj:num. Q(j)"))))
			terminal := a.Have(
				"Split off the factor of the guard line",
				"module_sum(K.mul, K.one, {j:num | j < suc(s)}, λj:num. R(j)) = "+
					"K.mul(module_sum(K.mul, K.one, {j:num | j < s}, λj:num. R(j)), R(s))",
				By(combined, At(finite_sum.ModuleSumBelowClauses.Read(monoid), a.Term("λj:num. R(j)"))))
			a.Do(count.Rw())
			a.Do(terminal.Rw())
			a.Do(full.Rw())
			a.Do(separate.Rw())
			a.Do(boundary.Rw())
			a.Show(
				"Regroup the four scalars",
				ByArith(fieldOn, initial, last, weight, input))
		})
		// A tensor on A whose coefficient at a word of its labels is a scalar
		// times the coefficient of a tensor T with the same labels, and zero
		// elsewhere, is T scaled by that factor.
		scaledTensor := ctx.Lemma(Statement{
			Binders: "∀K:field_ops(rational_function(complex)). " +
				"∀A:set(num → real). " +
				"∀T:site_tensor(rational_function(complex), num → real). " +
				"∀P Q R:(((num → real) → num → num) → rational_function(complex)).",
			Hypotheses: []string{
				"field_on(K)",
				"site_tensor_on(field_ring(K), A, T)",
				"∀y:((num → real) → num → num). P(y) ∈ K.carrier ∧ R(y) = K.mul(P(y), Q(y))",
				"∀y:((num → real) → num → num). (∀v:(num → real). y(v) ∈ T.labels(v)) ⇒ T.coeff(y) = Q(y)",
			},
			Conclusion: "site_tensor_of(T.labels, " +
				"    λy:((num → real) → num → num). " +
				"        COND(y ∈ indexed_functions(A, λv:(num → real). λi:num. 0, T.labels), R(y), K.zero)) = " +
				"site_tensor_of(T.labels, λy:((num → real) → num → num). K.mul(P(y), T.coeff(y)))",
		}, func(
			a *Argument,
			K *Expr[FieldOps[blockScalar]],
			A *Expr[Set[Fun[Nat, Real]]],
			T *Expr[SiteTensor[blockScalar, Fun[Nat, Real]]],
			P, Q, R *Arrow[Fun[Fun[Nat, Real], Fun[Nat, Nat]], blockScalar],
			fieldOn, valid, scaled, values Fact,
		) {
			coefficients := a.Have(
				"The two coefficient functions agree at every word",
				"(λy:((num → real) → num → num). "+
					"    COND(y ∈ indexed_functions(A, λv:(num → real). λi:num. 0, T.labels), R(y), K.zero)) = "+
					"(λy:((num → real) → num → num). K.mul(P(y), T.coeff(y)))",
				Derive(func(b *Argument) {
					b.Do(Funext())
					y := b.FixAs[Fun2[Fun[Nat, Real], Nat, Nat]]("y")
					b.Cases(b.TermAs[Bool]("y ∈ indexed_functions(A, λv:(num → real). λi:num. 0, T.labels)"))
					b.When(
						"A supported word carries a label at every site, so its coefficient factors",
						func(c *Argument, supported Fact) {
							admissible := c.Have(
								"A supported word carries a label of the tensor at every site",
								"∀v:(num → real). y(v) ∈ T.labels(v)",
								Derive(func(d *Argument) {
									outside := d.Have(
										"Off A the tensor carries the zero label alone",
										"∀v:(num → real). v ∉ A ⇒ T.labels(v) = {λi:num. 0}",
										By(valid, At(site_tensor.SiteTensorOnDef, d.Term("field_ring(K)"), A, T)))
									components := d.Have(
										"On A the word carries labels of the tensor, and off A the zero label",
										"(∀v:(num → real). v ∈ A ⇒ y(v) ∈ T.labels(v)) ∧ (∀v:(num → real). v ∉ A ⇒ y(v) = (λi:num. 0))",
										BySets(
											supported,
											At(
												indexed_functions.IndexedFunctionsDef,
												A,
												d.Term("λv:(num → real). λi:num. 0"),
												d.Term("T.labels"))))
									d.Show(
										"Both ways the label is one of the tensor",
										BySets(outside, components))
								}))
							c.Show(
								"The coefficient of the tensor at the word is the unweighted factor",
								By(scaled.At(y), values.At(y), admissible, supported))
						})
					b.Otherwise(
						"Off its support the tensor vanishes, and so does the scaled coefficient",
						func(c *Argument, unsupported Fact) {
							c.Show(
								"A scalar times zero is zero",
								By(
									unsupported,
									scaled.At(y),
									valid,
									At(site_tensor.OnOffChoiceZero, c.Term("field_ring(K)"), A, T, y),
									At(comm_ring.MulRightZeroOn.Read(field.RingOn.Read(fieldOn)), c.Term("P(y)"))))
						})
				}))
			a.Show(
				"Two tensors with the same labels and coefficients are equal",
				By(coefficients))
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
			Yz, Xz *Arrow[Fun[Nat, Nat], SiteTensor[blockScalar, Fun[Nat, Real]]],
			originPart *Arrow2[Fun[Nat, Nat], Fun[Nat, Nat], blockScalar],
			Fa, Fz, Fx *Expr[Fun[Fun[Nat, Nat], Fun[Fun[Nat, Nat], Fun[Fun[Nat, Nat], Fun[Nat, blockScalar]]]]],
			Fc *Expr[Fun3[Nat, Fun[Nat, Nat], Fun2[Fun[Nat, Real], Nat, Nat], Fun[Nat, blockScalar]]],
			Dg *Arrow2[Nat, Fun[Nat, Nat], SiteTensor[blockScalar, Fun[Nat, Real]]],
			e *Arrow[Nat, Nat],
			block, positiveK, lines, inputUnits, outputUnits, sites, finiteSites, inputContext, lineIndex, activeSites Fact,
			ratio, targetTerms, inputTensor, tapFactor, inputFactor, weightedFactor, lineFactor, stageTensor, assignment Fact,
		) {
			inputs := a.TermAs[ConeContext[blockScalar]]("«inputs»")
			attached := a.TermAs[ConeContext[blockScalar]]("«attached»")
			scalars := a.TermAs[FieldOps[blockScalar]]("window_field(S, z)")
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
			baseSites := a.Simplified(GroupPremises(positiveK, At(SitesBase, S, z, U, I1, I2, k, s, g, r)))
			inputSites := a.Have(
				"The sites of the input list lie in A",
				"cone_sites(«inputs», r) ⊆ A",
				BySets(baseSites, sites))
			inputFormat := a.Conjuncts(
				GroupPremises(
					scalarField,
					inputContext,
					finiteSites,
					inputSites,
					At(QueryTensor, scalars, a.Term("window_valuation(S, z)"), inputs, A, r, l)),
				"The truncated input term at the representative assignment is a tensor on A",
				"At each assignment the truncated input term is a "+
					"tensor on A with the labels of the representative")
			tensor := a.Have(
				"The truncated input term at the assignment is a tensor on the sites of the block",
				"site_tensor_on(field_ring(window_field(S, z)), A, «inputTerm»(e))",
				By(assignment, inputFormat[1].At(e)))
			target := a.Have(
				"The weighted input tensor carries the labels of the truncated input term",
				"Xz(e).labels = «inputTerm»(e).labels",
				Derive(func(b *Argument) {
					b.Do(inputTensor.Rw())
					b.Show(
						"Read the labels of the tensor built from them",
						By(site_tensor.SiteLabelsDef))
				}))
			legs := a.Conjuncts(
				GroupPremises(finiteGroup, At(QueryLegs, S, z, U, W, I1, I2, k, s, g, l, L)),
				"The input list has conv_leg_count(k, s) legs",
				"Each leg of the input list sits at the origin or at the depth of its line",
				"Each leg of the truncated input list carries its alphabet",
				"The attached list has its legs",
				"Each leg of the attached list sits at the origin or at the depth of its line",
				"Each leg of the truncated attached list carries its alphabet")
			depths := a.Have(
				"The depth of each of the s + 1 lines is an active site of the full grid",
				"∀j:num. j < s + 1 ⇒ conv_depth(g, j) ∈ conv_active(s + 1, g)",
				Derive(func(b *Argument) {
					b.FixAs[Nat]("j")
					line := b.Assume()
					b.Do(Simp(Fwd(ConvActiveDef)))
					b.Show(
						"The depth is the depth of a line of the full grid",
						BySets(line))
				}))
			remainders := a.Have(
				"A remainder by s or by s + 1 indexes a line of the full grid",
				"∀i:num. rem(i, s) < s + 1 ∧ rem(i, s + 1) < s + 1",
				Derive(func(b *Argument) {
					i := b.FixAs[Nat]("i")
					b.Show(
						"A remainder lies below its modulus",
						ByArith(lines, At(nat_div_mod.ModLessThan, i, s), At(nat_div_mod.ModLessThan, i, b.Term("s + 1"))))
				}))
			grid := a.Conjuncts(
				a.Have(
					"Every leg of both lists sits at the origin or at an active site of the full grid",
					"(∀i:num. «inputs».site(i) = depth_site(&0) ∨ «inputs».site(i) ∈ conv_active(s + 1, g)) ∧ "+
						"(∀i:num. «attached».site(i) = depth_site(&0) ∨ «attached».site(i) ∈ conv_active(s + 1, g))",
					Derive(func(b *Argument) {
						b.Do(SplitConj(Case(
							"A leg of the input list sits at the origin or at the depth of its line",
							Derive(func(c *Argument) {
								i := c.FixAs[Nat]("i")
								c.Show(
									"The depth of the line of the leg is an active site",
									By(
										legs[1].At(i),
										depths.At(c.Term("rem(div(i - 2 * k, 3), s + 1)")),
										remainders.At(c.Term("div(i - 2 * k, 3)"))))
							})), Case(
							"A leg of the attached list sits at the origin or at the depth of its line",
							Derive(func(c *Argument) {
								i := c.FixAs[Nat]("i")
								c.Show(
									"The depth of the line of the leg is an active site, for an input, an output or an auxiliary query",
									By(
										legs[4].At(i),
										depths.At(c.Term("rem(div(i - 2 * k, 3), s + 1)")),
										depths.At(c.Term("rem(div(i - conv_leg_count(k, s), 3), s)")),
										depths.At(c.Term("rem(div(i - «auxiliaryStart», 3), s)")),
										remainders.At(c.Term("div(i - 2 * k, 3)")),
										remainders.At(c.Term("div(i - conv_leg_count(k, s), 3)")),
										remainders.At(c.Term("div(i - «auxiliaryStart», 3)"))))
							}))))
					})),
				"Every leg of the input list sits at the origin or at an active site",
				"Every leg of the attached list sits at the origin or at an active site")
			otherLabels := a.Have(
				"Off the origin and the active sites the truncated "+
					"input term and the attached term carry the same labels",
				Statement{
					Binders:    "∀v:(num → real).",
					Hypotheses: []string{"¬(v = depth_site(&0) ∨ v ∈ conv_active(s + 1, g))"},
					Conclusion: "«inputTerm»(e).labels(v) = Yz(e).labels(v)",
				},
				Derive(func(b *Argument) {
					v := b.FixAs[Fun[Nat, Real]]("v")
					off := b.Assume()
					b.Do(targetTerms.Rw())
					b.Show(
						"Neither list has a leg at the site",
						By(
							grid[0],
							grid[1],
							off,
							At(
								offGrid,
								scalars,
								b.Term("depth_site(&0)"),
								b.Term("conv_active(s + 1, g)"),
								l,
								L,
								inputs,
								attached,
								e,
								v)))
				}))
			labels := a.Have(
				"At the last stage the stage labels are the labels of the truncated input term at every site",
				"«stageLabels»(s + 1, e) = «inputTerm»(e).labels",
				Derive(func(b *Argument) {
					b.Do(Funext())
					v := b.FixAs[Fun[Nat, Real]]("v")
					b.Cases(b.TermAs[Bool]("v = depth_site(&0) ∨ v ∈ conv_active(s + 1, g)"))
					b.When(
						"On the origin and the active sites the stage carries the labels of the weighted input tensor",
						func(c *Argument, onGrid Fact) {
							c.Show(
								"The weighted input tensor carries the input labels",
								By(Normalized, onGrid, target))
						})
					b.Otherwise(
						"Off them the stage carries the labels of the attached term",
						func(c *Argument, off Fact) {
							c.Show(
								"The attached term carries the input labels there",
								By(off, otherLabels.At(v)))
						})
				}))
			coefficientOnLabels := a.Have(
				"On a word of its labels the coefficient of the truncated input "+
					"term is the tap factor times the product of the input factors",
				Statement{
					Binders:    "∀y:((num → real) → num → num).",
					Hypotheses: []string{"∀v:(num → real). y(v) ∈ «inputTerm»(e).labels(v)"},
					Conclusion: "«inputTerm»(e).coeff(y) = «tapProduct»(y)",
				},
				Derive(func(b *Argument) {
					y := b.FixAs[Fun2[Fun[Nat, Real], Nat, Nat]]("y")
					admissible := b.Assume()
					numeric := b.Simplified(GroupPremises(
						finiteGroup,
						admissible,
						At(inputCoefficient, S, z, U, W, I1, I2, k, s, g, l, e, y)))
					body := b.Simplified(GroupPremises(
						functional,
						lift,
						inputUnits,
						finiteGroup,
						tapFactor,
						inputFactor,
						assignment,
						At(InputBody, S, z, U, I1, I2, k, s, g, originPart, Fa, e, y)))
					b.Show(
						"The coefficient of the body of the input list at the numerical "+
							"entries of the word is the tap factor times the input factors",
						By(numeric, body))
				}))
			units := a.Conjuncts(
				GroupPremises(lift, assignment, At(MultiplierUnits, S, z, U, I1, I2, k, s, g, e)),
				"The modulus is a scalar",
				"The lift of each letter of the assignment is a scalar")
			inputFactors := a.Have(
				"The input factor of each line at a word is a scalar",
				Statement{
					Binders:    "∀y:((num → real) → num → num). ∀j:num.",
					Hypotheses: []string{"j < s + 1"},
					Conclusion: "Fa(e, y(depth_site(&0)), y(conv_depth(g, j)), j) ∈ window_field(S, z).carrier",
				},
				Derive(func(b *Argument) {
					b.FixAs[Fun2[Fun[Nat, Real], Nat, Nat]]("y")
					j := b.FixAs[Nat]("j")
					line := b.Assume()
					entries := b.Have(
						"The entry of the power query of each input on the line is a scalar",
						Statement{
							Binders:    "∀i:num.",
							Hypotheses: []string{"i < 2 * k"},
							Conclusion: "power_query_entry(window_field(S, z), " +
								"    U(j, z), " +
								"    S.modulus(z), " +
								"    S.lift(z, e(i)), " +
								"    y(conv_depth(g, j), num_pair(conv_leg(k, s, i, j) + 1, 0)), " +
								"    y(depth_site(&0), num_pair(conv_leg(k, s, i, j) + 2, 0))) ∈ " +
								"window_field(S, z).carrier",
						},
						Derive(func(c *Argument) {
							i := c.FixAs[Nat]("i")
							slot := c.Assume()
							c.Show(
								"The multiplier, the modulus and the lifted letter are scalars",
								By(
									scalarField,
									line,
									inputUnits.At(j),
									units[0],
									slot,
									units[1].At(i),
									At(
										EntryField,
										scalars,
										c.Term("U(j, z)"),
										c.Term("S.modulus(z)"),
										c.Term("S.lift(z, e(i))"),
										c.Term("y(conv_depth(g, j), num_pair(conv_leg(k, s, i, j) + 1, 0))"),
										c.Term("y(depth_site(&0), num_pair(conv_leg(k, s, i, j) + 2, 0))"))))
						}))
					b.Do(inputFactor.Rw())
					b.Show(
						"A product of scalars over the 2k inputs is a scalar",
						BySets(
							entries,
							At(
								finite_sum.ModuleSumIn.Read(comm_ring.MulMonoidOn.Read(field.RingOn.Read(scalarField))),
								b.Term("{i:num | i < 2 * k}"),
								b.Term(
									"λi:num. "+
										"    power_query_entry(window_field(S, z), "+
										"        U(j, z), "+
										"        S.modulus(z), "+
										"        S.lift(z, e(i)), "+
										"        y(conv_depth(g, j), num_pair(conv_leg(k, s, i, j) + 1, 0)), "+
										"        y(depth_site(&0), num_pair(conv_leg(k, s, i, j) + 2, 0)))")),
							num_segment.FiniteBelowStrict))
				}))
			tapScalar := a.Have(
				"The tap factor at a word is a scalar",
				"∀y:((num → real) → num → num). originPart(e, y(depth_site(&0))) ∈ window_field(S, z).carrier",
				Derive(func(b *Argument) {
					b.FixAs[Fun2[Fun[Nat, Real], Nat, Nat]]("y")
					b.Do(tapFactor.Rw())
					b.Show(
						"The tap factor is one or zero",
						By(
							comm_ring.OneIn.Read(field.RingOn.Read(scalarField)),
							comm_ring.ZeroIn.Read(field.RingOn.Read(scalarField))))
				}))
			stageCoefficient := a.Have(
				"At the last stage the weight of a word is a scalar and the stage "+
					"coefficient is the weight times the tap factor times the input factors",
				"∀y:((num → real) → num → num). "+
					"    «siteWeight»(y) ∈ window_field(S, z).carrier ∧ "+
					"    «stageCoeff»(s + 1, e, y) = window_field(S, z).mul(«siteWeight»(y), «tapProduct»(y))",
				Derive(func(b *Argument) {
					y := b.FixAs[Fun2[Fun[Nat, Real], Nat, Nat]]("y")
					weights := b.Conjuncts(
						GroupPremises(
							scalarField,
							inputUnits,
							outputUnits,
							activeSites,
							lineIndex,
							ratio,
							At(activeProduct, S, z, U, W, k, s, B, g, J, ι, γ, y)),
						"The power of the ratio of each active line is a scalar",
						"The product of the weights over the active sites is the "+
							"product over the active lines of the powers of their ratios",
						"The product of the weights over the active sites is a scalar")
					terminal := b.Have(
						"At the last stage the factor of an active line is its weight times "+
							"its input factor, and the factor of the guard line is its input factor",
						Statement{
							Binders:    "∀j:num.",
							Hypotheses: []string{"j < s + 1"},
							Conclusion: "Fc(s + 1, e, y, j) = " +
								"COND(j < s, " +
								"    window_field(S, z).mul(«linePower»(y, j), " +
								"        Fa(e, y(depth_site(&0)), y(conv_depth(g, j)), j)), " +
								"    Fa(e, y(depth_site(&0)), y(conv_depth(g, j)), j))",
						},
						Derive(func(c *Argument) {
							c.FixAs[Nat]("j")
							line := c.Assume()
							c.Show(
								"Every active line lies below the last stage",
								By(line, lineFactor, weightedFactor))
						}))
					factored := b.Simplified(GroupPremises(
						scalarField,
						tapScalar.At(y),
						weights[0],
						inputFactors.At(y),
						terminal,
						At(
							lineProduct,
							scalars,
							b.Term("«linePower»(y)"),
							b.Term("λj:num. Fa(e, y(depth_site(&0)), y(conv_depth(g, j)), j)"),
							b.Term("λj:num. Fc(s + 1, e, y, j)"),
							s,
							b.Term("originPart(e, y(depth_site(&0)))"))))
					b.Show(
						"Read the product over the active lines as the product over the active sites",
						By(weights[2], weights[1], factored))
				}))
			a.Do(stageTensor.Rw())
			a.Do(labels.Rw())
			a.Do(inputTensor.Rw())
			a.Show(
				"At the last stage the stage tensor and the weighted input "+
					"tensor agree label by label and coefficient by coefficient",
				By(
					scalarField,
					tensor,
					stageCoefficient,
					coefficientOnLabels,
					At(
						scaledTensor,
						scalars,
						A,
						a.Term("«inputTerm»(e)"),
						a.Term("«siteWeight»"),
						a.Term("«tapProduct»"),
						a.Term("λy:((num → real) → num → num). «stageCoeff»(s + 1, e, y)"))))
		})
	}),
})}
