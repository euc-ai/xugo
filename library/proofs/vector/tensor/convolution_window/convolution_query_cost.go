// convolution_query_cost.go — the cost of the queries of a block: the joint
// cost of the input queries and the output queries splits at the end of the
// input list, and the attached list of the block raises the cone value of
// its input list by the cost of the output queries and the seed values of
// the output and ratio queries.

package convolution_window

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_probe"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_context"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/probe_lattice"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_functional"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_window"
	"github.com/euc-ai/xugo/library/registry"
)

// JointQueryCost — the cost of the input queries of a block
// followed by its output queries, all attached to the fresh context of the
// 2k inputs, is the cost of the input queries plus the cost of the output
// queries on the input list: the guarded input queries attached to the
// fresh context are the input list, and a convolution coefficient reads
// only the 2k input letters, which the pull-back of an assignment keeps.
var JointQueryCost = jointQueryCostThm{family.Add(registry.ProofEntry{
	Name: "JointQueryCost",
	Key:  "prop_cdd7f705f25f4ace",
	Build: family.Theorem(Statement{
		Binders: "∀S:window_system(D). " +
			"∀z:D. " +
			"∀U W:(num → D → rational_function(complex)). " +
			"∀I₁ I₂:prod(real, real). " +
			"∀k s:num. " +
			"∀g:real.",
		Conclusion: "probe_list_cost(window_field(S, z), " +
			"    window_price(S, z), " +
			"    «base», " +
			"    «joined», " +
			"    «values», " +
			"    conv_query_count(k, s) + conv_output_count(k, s)) = " +
			"probe_list_cost(window_field(S, z), " +
			"    window_price(S, z), " +
			"    «base», " +
			"    «inputQuery», " +
			"    «inputValue», " +
			"    conv_query_count(k, s)) + " +
			"probe_list_cost(window_field(S, z), " +
			"    window_price(S, z), " +
			"    conv_inputs(S, z, U, I₁, I₂, k, s, g), " +
			"    «outputQuery», " +
			"    «outputValue», " +
			"    conv_output_count(k, s))",
		Abbrev: Abbrev{
			// The fresh context of the 2k inputs, and the input query r: the
			// input div(r, s + 1) on the line rem(r, s + 1), reading that letter.
			{Name: "base", Text: "fresh_context(window_field(S, z), " +
				"    2 * k, " +
				"    λa:num. S.ring(z).carrier, " +
				"    conv_sector(k, I₁, I₂))"},
			{Name: "inputQuery", Text: "λr:num. " +
				"    window_query(S, " +
				"        conv_sector(k, I₁, I₂, div(r, s + 1)), " +
				"        U(rem(r, s + 1)), " +
				"        depth_site(&0), " +
				"        conv_depth(g, rem(r, s + 1)), " +
				"        z)"},
			{Name: "inputValue", Text: "λr:num. λy:(num → num). y(div(r, s + 1))"},
			// The output query r and its reading, the convolution coefficient div(r, s).
			{Name: "outputQuery", Text: "λr:num. conv_query(S, z, W, I₁, I₂, s, g, r)"},
			{Name: "outputValue", Text: "λr:num. λy:(num → num). conv_coeff(S.ring(z), k, div(r, s), y)"},
			// The input queries followed by the output queries, with their readings.
			{Name: "joined", Text: "λr:num. " +
				"    COND(r < conv_query_count(k, s), «inputQuery»(r), «outputQuery»(r - conv_query_count(k, s)))"},
			{Name: "values", Text: "λr:num. " +
				"    COND(r < conv_query_count(k, s), «inputValue»(r), «outputValue»(r - conv_query_count(k, s)))"},
		},
	}, func(
		a *Argument,
		S *Expr[WindowSystem[D]],
		z *Expr[D],
		U, W *Arrow2[Nat, D, blockScalar],
		I1, I2 *Expr[Prod[Real, Real]],
		k, s *Expr[Nat],
		g *Expr[Real],
	) {
		type reading = Fun2[Nat, Fun[Nat, Nat], Nat]
		alphabet := a.Have(
			"The window group has the letters of the residue ring",
			"window_group(S, z).carrier = S.ring(z).carrier",
			By(tensor_window.WindowGroupDef, module_record.AdditiveGroupDef, group.GroupCarrierDef))
		inputs := a.Have(
			"The guarded input queries attached to the fresh context are the input list of the block",
			"probe_list_attach(window_field(S, z), "+
				"    «base», "+
				"    «inputQuery», "+
				"    «inputValue», "+
				"    conv_query_count(k, s)) = "+
				"conv_inputs(S, z, U, I₁, I₂, k, s, g)",
			Simp(
				Fwd(ConvInputsDef),
				Fwd(ConvQueryCountDef),
				Fwd(ConvDepthDef),
				Fwd(tensor_window.WindowQueryDef),
				Fwd(alphabet),
				Fwd(FreshQueriesDef)),
			Refl())
		arity := a.Have(
			"The fresh context has the 2k input variables",
			"«base».arity = 2 * k",
			By(FreshContextDef, cone_context.ConeArityDef))
		indices := a.Have(
			"Both letters of a diagonal product are input letters",
			"∀m i:num. i ∈ conv_diag(k, m) ⇒ i < 2 * k ∧ k + (m - i) < 2 * k",
			Simp(Fwd(ConvDiagDef)),
			ByArith())
		preserved := a.Have(
			"Pulling an assignment back along the identity keeps every input letter",
			"∀y:(num → num). ∀i:num. i < 2 * k ⇒ cone_assignment_pull(2 * k, λj:num. j, y, i) = y(i)",
			By(cone_context.ConeAssignmentPullDef))
		coefficients := a.Have(
			"A convolution coefficient of the pulled-back assignment is that of the assignment",
			"∀r:num. ∀y:(num → num). "+
				"    conv_coeff(S.ring(z), k, div(r, s), cone_assignment_pull(«base».arity, λj:num. j, y)) = "+
				"    conv_coeff(S.ring(z), k, div(r, s), y)",
			Derive(func(b *Argument) {
				b.FixAs[Nat]("r")
				y := b.FixAs[Fun[Nat, Nat]]("y")
				products := b.Have(
					"Both factors of every diagonal product are preserved",
					Statement{
						Binders:    "∀i:num.",
						Hypotheses: []string{"i ∈ conv_diag(k, div(r, s))"},
						Conclusion: "S.ring(z).mul(cone_assignment_pull(2 * k, λj:num. j, y, i), " +
							"    cone_assignment_pull(2 * k, λj:num. j, y, k + (div(r, s) - i))) = " +
							"S.ring(z).mul(y(i), y(k + (div(r, s) - i)))",
					},
					By(preserved.At(y), indices.At(b.TermAs[Nat]("div(r, s)"))))
				b.Show(
					"Sum the equal products over the diagonal",
					Simp(Fwd(ConvCoeffDef), Fwd(arity)),
					By(products, finite_sum.ModuleSumCongruence))
			}))
		laterValues := a.Have(
			"The output queries read the convolution coefficients of the pulled-back assignment",
			"(λr:num. λy:(num → num). «outputValue»(r, cone_assignment_pull(«base».arity, λj:num. j, y))) = "+
				"«outputValue»",
			By(coefficients))
		a.Show(
			"Split the joint cost at the end of the guarded input list",
			By(
				inputs,
				laterValues,
				probe_lattice.ProbeListCostAppend.At(
					a.TermAs[FieldOps[blockScalar]]("window_field(S, z)"),
					a.TermAs[Fun[SiteTensor[blockScalar, Fun[Nat, Real]], Real]]("window_price(S, z)"),
					a.TermAs[ConeContext[blockScalar]]("«base»"),
					a.TermAs[Fun[Nat, ConeProbe[blockScalar]]]("«inputQuery»"),
					a.TermAs[Fun[Nat, ConeProbe[blockScalar]]]("«outputQuery»"),
					a.TermAs[reading]("«inputValue»"),
					a.TermAs[reading]("«outputValue»"),
					a.TermAs[Nat]("conv_query_count(k, s)"),
					a.TermAs[Nat]("conv_output_count(k, s)"))))
	}),
})}

// QueryCost — the attached list of a block raises the cone value
// of its input list by the cost of the output queries on the input list plus
// the seed values of the output queries and of the ratio queries: the ratio
// queries read the constant zero letter, so attaching them costs nothing
// beyond their seed values, and the cost of the output queries is their
// change of cone value less their seed values.
var QueryCost = queryCostThm{family.Add(registry.ProofEntry{
	Name: "QueryCost",
	Key:  "prop_9933a6a154057be9",
	Build: family.Sections(Statement{
		Binders: "∀S:window_system(D). " +
			"∀z:D. " +
			"∀U W:(num → D → rational_function(complex)). " +
			"∀I₁ I₂:prod(real, real). " +
			"∀k s:num. " +
			"∀g:real.",
		Hypotheses: []string{
			"tensor_functional(window_field(S, z), window_valuation(S, z), window_price(S, z))",
			"cone_context_on(window_field(S, z), window_valuation(S, z), «outputs»)",
			"S.ring(z).zero ∈ window_group(S, z).carrier",
			"∀r:num. " +
				"    r < 2 * k * s ⇒ " +
				"    probe_on(window_field(S, z), " +
				"        window_valuation(S, z), " +
				"        window_group(S, z), " +
				"        conv_sector(k, I₁, I₂, div(r, s)), " +
				"        «ratio»(r))",
		},
		Conclusion: "cone_value(window_field(S, z), " +
			"    window_price(S, z), " +
			"    conv_attached(S, z, U, W, I₁, I₂, k, s, g)) - " +
			"cone_value(window_field(S, z), window_price(S, z), conv_inputs(S, z, U, I₁, I₂, k, s, g)) = " +
			"probe_list_cost(window_field(S, z), " +
			"    window_price(S, z), " +
			"    conv_inputs(S, z, U, I₁, I₂, k, s, g), " +
			"    «outputQuery», " +
			"    «outputValue», " +
			"    conv_output_count(k, s)) + " +
			"(Σ_{r<conv_output_count(k, s)} probe_seed_value(window_field(S, z), window_price(S, z), «outputQuery»(r))) + " +
			"Σ_{r<2 * k * s} probe_seed_value(window_field(S, z), window_price(S, z), «ratio»(r))",
		Abbrev: Abbrev{
			// The output query r and its reading, the convolution coefficient div(r, s).
			{Name: "outputQuery", Text: "λr:num. conv_query(S, z, W, I₁, I₂, s, g, r)"},
			{Name: "outputValue", Text: "λr:num. λy:(num → num). conv_coeff(S.ring(z), k, div(r, s), y)"},
			// The output queries attached to the input list of the block.
			{Name: "outputs", Text: "probe_list_attach(window_field(S, z), " +
				"    conv_inputs(S, z, U, I₁, I₂, k, s, g), " +
				"    «outputQuery», " +
				"    «outputValue», " +
				"    conv_output_count(k, s))"},
			// The power query r of the ratio W/U of the line rem(r, s), on the
			// sector of the input div(r, s), with zero lifts.
			{Name: "ratio", Text: "λr:num. " +
				"    power_query(window_field(S, z), " +
				"        window_group(S, z), " +
				"        conv_sector(k, I₁, I₂, div(r, s)), " +
				"        λx:num. window_field(S, z).zero, " +
				"        window_field(S, z).mul(W(rem(r, s), z), window_field(S, z).inv(U(rem(r, s), z))), " +
				"        S.modulus(z), " +
				"        depth_site(&0), " +
				"        conv_depth(g, rem(r, s)))"},
			// The first m probes of a list of constant readings, in the section below.
			{Name: "prefix", Text: "λm:num. probe_list_attach(K, C, F, λr:num. λx:(num → num). c, m)"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		constantList := ctx.Lemma(Statement{
			Binders: "∀K:field_ops(A). " +
				"∀ν:(A → real). " +
				"∀p:(site_tensor(A, num → real) → real). " +
				"∀C:cone_context(A). " +
				"∀F:(num → cone_probe(A)). " +
				"∀X:group_ops(num). " +
				"∀I:(num → prod(real, real)). " +
				"∀c n:num.",
			Hypotheses: []string{
				"tensor_functional(K, ν, p)",
				"cone_context_on(K, ν, C)",
				"c ∈ X.carrier",
				"∀r:num. r < n ⇒ probe_on(K, ν, X, I(r), F(r))",
			},
			Conclusion: "cone_value(K, p, «prefix»(n)) - cone_value(K, p, C) = " +
				"Σ_{r<n} probe_seed_value(K, p, F(r))",
		}, func(
			a *Argument,
			K *Expr[FieldOps[A]],
			ν *Arrow[A, Real],
			p *Arrow[SiteTensor[A, Fun[Nat, Real]], Real],
			C *Expr[ConeContext[A]],
			F *Arrow[Nat, ConeProbe[A]],
			X *Expr[GroupOps[Nat]],
			I *Arrow[Nat, Prod[Real, Real]],
			c, n *Expr[Nat],
			functional tensor_functional.TensorFunctionalFact[on.K],
			context, letter, probes Fact,
		) {
			initial := a.Have(
				"Each initial list of constant readings adds just its seed values",
				Statement{
					Binders:    "∀m:num.",
					Hypotheses: []string{"m ≤ n"},
					Conclusion: "cone_value(K, p, «prefix»(m)) - cone_value(K, p, C) = " +
						"Σ_{r<m} probe_seed_value(K, p, F(r))",
				},
				Derive(func(b *Argument) {
					m := b.FixAs[Nat]("m")
					b.Induct(m)
					b.Base(
						"The empty list leaves the context unchanged",
						ByArith(probe_lattice.ProbeListAttachDef, real_sum.BelowClauses))
					b.Step(
						"The next probe still reads c on the old assignment",
						func(d *Argument, previous Fact) {
							within := d.Assume()
							admissible := d.Have(
								"The constant letter has every required sector type",
								"∀r:num. r < m ⇒ probe_on(K, ν, X, I(r), F(r)) ∧ probe_argument(C, X, I(r), λx:(num → num). c)",
								ByArith(letter, probes, within, cone_probe.ProbeArgumentDef, cone_context.ConeTypeDef))
							extended := d.Have(
								"The first m probes extend the original context",
								"cone_extension(K, ν, C, «prefix»(m), λj:num. j)",
								By(
									tensor_functional.TensorFunctionalValuation.Read(functional),
									context,
									admissible,
									Where(
										probe_lattice.ProbeListAttachExtension,
										"f",
										d.TermAs[Fun2[Nat, Fun[Nat, Nat], Nat]]("λr:num. λx:(num → num). c")).
										Where("X", d.TermAs[Fun[Nat, GroupOps[Nat]]]("λr:num. X")).Where("I", I)))
							next := d.Have(
								"The next probe belongs to the list",
								"probe_on(K, ν, X, I(m), F(m))",
								ByArith(probes, within))
							free := d.Have(
								"Reading at c has zero cost in the extended context",
								"probe_cost(K, p, «prefix»(m), F(m), λx:(num → num). c) = &0",
								By(
									cone_context.ConeExtensionContext.Read(extended),
									functional,
									letter,
									next,
									cone_probe.ProbeConstantCost))
							d.Show(
								"The new seed value accounts for the whole change",
								ByArith(
									free,
									within,
									previous,
									probe_lattice.ProbeListAttachDef,
									cone_probe.ProbeCostDef,
									real_sum.BelowClauses))
						})
				}))
			a.Show(
				"Take the entire list",
				ByArith(initial.At(n)))
		})

		return ctx.Theorem(headline, func(
			a *Argument,
			S *Expr[WindowSystem[D]],
			z *Expr[D],
			U, W *Arrow2[Nat, D, blockScalar],
			I1, I2 *Expr[Prod[Real, Real]],
			k, s *Expr[Nat],
			g *Expr[Real],
			functional, context, zero, probes Fact,
		) {
			attached := a.Have(
				"The attached list adds the ratio queries to the output list",
				"conv_attached(S, z, U, W, I₁, I₂, k, s, g) = "+
					"probe_list_attach(window_field(S, z), "+
					"    «outputs», "+
					"    «ratio», "+
					"    λr:num. λy:(num → num). S.ring(z).zero, "+
					"    2 * k * s)",
				Simp(Fwd(ConvAttachedDef), Fwd(ConvSectorDef), Fwd(ConvDepthDef)),
				Refl())
			ratios := a.Have(
				"The ratio queries contribute only their seed values",
				"cone_value(window_field(S, z), "+
					"    window_price(S, z), "+
					"    probe_list_attach(window_field(S, z), "+
					"        «outputs», "+
					"        «ratio», "+
					"        λr:num. λy:(num → num). S.ring(z).zero, "+
					"        2 * k * s)) - "+
					"cone_value(window_field(S, z), window_price(S, z), «outputs») = "+
					"Σ_{r<2 * k * s} probe_seed_value(window_field(S, z), window_price(S, z), «ratio»(r))",
				By(
					probes,
					zero,
					context,
					functional,
					Where(constantList, "K", a.TermAs[FieldOps[blockScalar]]("window_field(S, z)")).
						Where("F", a.TermAs[Fun[Nat, ConeProbe[blockScalar]]]("«ratio»")).
						Where("I", a.TermAs[Fun[Nat, Prod[Real, Real]]]("λr:num. conv_sector(k, I₁, I₂, div(r, s))"))))
			a.Do(attached.Rw())
			a.Show(
				"Restore the output seed values the cost of the output queries subtracts",
				ByArith(
					ratios,
					probe_lattice.ProbeListCostDef.At(
						a.TermAs[FieldOps[blockScalar]]("window_field(S, z)"),
						a.TermAs[Fun[SiteTensor[blockScalar, Fun[Nat, Real]], Real]]("window_price(S, z)"),
						a.TermAs[ConeContext[blockScalar]]("conv_inputs(S, z, U, I₁, I₂, k, s, g)"),
						a.TermAs[Fun[Nat, ConeProbe[blockScalar]]]("«outputQuery»"),
						a.TermAs[Fun2[Nat, Fun[Nat, Nat], Nat]]("«outputValue»"),
						a.TermAs[Nat]("conv_output_count(k, s)"))))
		})
	}),
})}
