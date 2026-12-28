package convolution_window

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/nat_num/peano"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_probe"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_context"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/index_placement"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/plane_sector"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/power_query"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/probe_lattice"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_family"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_window"
	"github.com/euc-ai/xugo/library/registry"
)

// AttachedLegs — the legs of the input list and of the attached
// list of a block, their sites and their label sets before truncation. The
// input list has the 2k taps at the origin followed by three legs for each
// input query, the attached list continues with three legs for each output
// query and for each auxiliary power query; in every triple the tap carries
// the residue labels and sits at the origin, the power leg carries every
// number label and sits at the depth of the query's line, the coefficient leg
// carries every number label at the origin. Beyond the legs the site is the
// origin and the label set holds the zero label alone. Each list is built by
// attaching three-leg queries one at a time, and the legs of the fresh
// context, of an input query, of an output query and of an auxiliary query
// are each read off their definitions.
var AttachedLegs = attachedLegsThm{family.Add(registry.ProofEntry{
	Name: "AttachedLegs",
	Key:  "prop_1334ccc728ee31ef",
	Build: family.Sections(Statement{
		Binders: "∀S:window_system(D). " +
			"∀z:D. " +
			"∀U W:(num → D → rational_function(complex)). " +
			"∀I₁ I₂:prod(real, real). " +
			"∀k s:num. " +
			"∀g:real.",
		Conclusion: "(«inputs».legs = conv_leg_count(k, s) ∧ " +
			"    (∀i:num. ∀e:(num → num). " +
			"        i < conv_leg_count(k, s) ⇒ " +
			"        «inputs».site(i) = «site»(i) ∧ «inputs».body(e).labels(i) = «alphabet»(i)) ∧ " +
			"    (∀i:num. ∀e:(num → num). " +
			"        conv_leg_count(k, s) ≤ i ⇒ " +
			"        «inputs».site(i) = depth_site(&0) ∧ «inputs».body(e).labels(i) = {λj:num. 0})) ∧ " +
			"(«attached».legs = «attachedLegs» ∧ " +
			"    (∀i:num. ∀e:(num → num). " +
			"        i < «attachedLegs» ⇒ " +
			"        «attached».site(i) = «site»(i) ∧ «attached».body(e).labels(i) = «alphabet»(i)) ∧ " +
			"    (∀i:num. ∀e:(num → num). " +
			"        «attachedLegs» ≤ i ⇒ " +
			"        «attached».site(i) = depth_site(&0) ∧ «attached».body(e).labels(i) = {λj:num. 0}))",
		Abbrev: Abbrev{
			{Name: "inputs", Text: "conv_inputs(S, z, U, I₁, I₂, k, s, g)"},
			{Name: "attached", Text: "conv_attached(S, z, U, W, I₁, I₂, k, s, g)"},
			{Name: "auxiliaryStart", Text: "conv_leg_count(k, s) + 3 * conv_output_count(k, s)"},
			{Name: "attachedLegs", Text: "«auxiliaryStart» + 3 * (2 * k * s)"},
			{Name: "residues", Text: "{number_label(a) | a:num | a ∈ S.ring(z).carrier}"},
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
			{Name: "alphabet", Text: "λi:num. " +
				"    COND(i < 2 * k, " +
				"        «residues», " +
				"        COND(i < conv_leg_count(k, s), " +
				"            COND(rem(i - 2 * k, 3) = 0, «residues», image(number_label, 𝕌)), " +
				"            COND(i < «auxiliaryStart», " +
				"                COND(rem(i - conv_leg_count(k, s), 3) = 0, «residues», image(number_label, 𝕌)), " +
				"                COND(i < «attachedLegs», " +
				"                    COND(rem(i - «auxiliaryStart», 3) = 0, «residues», image(number_label, 𝕌)), " +
				"                    {λj:num. 0}))))"},
			{Name: "fresh", Text: "fresh_context(window_field(S, z), " +
				"    2 * k, " +
				"    λi:num. window_group(S, z).carrier, " +
				"    conv_sector(k, I₁, I₂))"},
			{Name: "probe", Text: "λr:num. " +
				"    power_query(window_field(S, z), " +
				"        window_group(S, z), " +
				"        conv_sector(k, I₁, I₂, div(r, s + 1)), " +
				"        S.lift(z), " +
				"        U(rem(r, s + 1), z), " +
				"        S.modulus(z), " +
				"        depth_site(&0), " +
				"        depth_site(&(rem(r, s + 1) + 1) * g))"},
			{Name: "query", Text: "λr:num. conv_query(S, z, W, I₁, I₂, s, g, r)"},
			{Name: "outputs", Text: "probe_list_attach(window_field(S, z), " +
				"    «inputs», " +
				"    «query», " +
				"    λr:num. λy:(num → num). conv_coeff(S.ring(z), k, div(r, s), y), " +
				"    conv_output_count(k, s))"},
			{Name: "seed", Text: "λr:num. " +
				"    power_query(window_field(S, z), " +
				"        window_group(S, z), " +
				"        COND(div(r, s) < k, I₁, I₂), " +
				"        λx:num. window_field(S, z).zero, " +
				"        window_field(S, z).mul(W(rem(r, s), z), window_field(S, z).inv(U(rem(r, s), z))), " +
				"        S.modulus(z), " +
				"        depth_site(&0), " +
				"        depth_site(&(rem(r, s) + 1) * g))"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		attachQueries := ctx.Lemma(Statement{
			Binders: "∀K:field_ops(rational_function(complex)). " +
				"∀C:cone_context(rational_function(complex)). " +
				"∀F:(num → cone_probe(rational_function(complex))). " +
				"∀f:(num → (num → num) → num). " +
				"∀d n:num. " +
				"∀T:(num → num → real). " +
				"∀P:(num → set(num → num)).",
			Hypotheses: []string{
				"C.legs = d",
				"∀i:num. ∀e:(num → num). i < d ⇒ C.site(i) = T(i) ∧ C.body(e).labels(i) = P(i)",
				"∀i:num. ∀e:(num → num). d ≤ i ⇒ C.site(i) = depth_site(&0) ∧ C.body(e).labels(i) = {λj:num. 0}",
				"∀q:num. " +
					"    q < n ⇒ " +
					"    F(q).context.legs = 3 ∧ " +
					"    (∀j:num. ∀e:(num → num). " +
					"        j < 3 ⇒ " +
					"        F(q).context.site(j) = T(d + 3 * q + j) ∧ " +
					"        F(q).context.body(e).labels(j) = P(d + 3 * q + j)) ∧ " +
					"    (∀j:num. ∀e:(num → num). " +
					"        3 ≤ j ⇒ " +
					"        F(q).context.site(j) = depth_site(&0) ∧ F(q).context.body(e).labels(j) = {λj:num. 0})",
			},
			Conclusion: "probe_list_attach(K, C, F, f, n).legs = d + 3 * n ∧ " +
				"(∀i:num. ∀e:(num → num). " +
				"    i < d + 3 * n ⇒ " +
				"    probe_list_attach(K, C, F, f, n).site(i) = T(i) ∧ " +
				"    probe_list_attach(K, C, F, f, n).body(e).labels(i) = P(i)) ∧ " +
				"(∀i:num. ∀e:(num → num). " +
				"    d + 3 * n ≤ i ⇒ " +
				"    probe_list_attach(K, C, F, f, n).site(i) = depth_site(&0) ∧ " +
				"    probe_list_attach(K, C, F, f, n).body(e).labels(i) = {λj:num. 0})",
		}, func(a *Argument, K, C, F, f, d, n, T, P *TermWrapper, legs, inRange, defaults, probes Fact) {
			initial := a.Have(
				"Before any query is attached the list is the context",
				Statement{
					Hypotheses: []string{
						"0 ≤ n",
					},
					Conclusion: "probe_list_attach(K, C, F, f, 0).legs = d + 3 * 0 ∧ " +
						"(∀i:num. ∀e:(num → num). " +
						"    i < d + 3 * 0 ⇒ " +
						"    probe_list_attach(K, C, F, f, 0).site(i) = T(i) ∧ " +
						"    probe_list_attach(K, C, F, f, 0).body(e).labels(i) = P(i)) ∧ " +
						"(∀i:num. ∀e:(num → num). " +
						"    d + 3 * 0 ≤ i ⇒ " +
						"    probe_list_attach(K, C, F, f, 0).site(i) = depth_site(&0) ∧ " +
						"    probe_list_attach(K, C, F, f, 0).body(e).labels(i) = {λj:num. 0})",
				},
				Derive(func(a *Argument) {
					a.Do(Simp(Fwd(probe_lattice.ProbeListAttachDef)))
					a.Do(ByArith(legs, inRange, defaults))
				}))
			step := a.Have(
				"Attaching one more three-leg query extends the legs by three",
				"∀m:num. "+
					"    (m ≤ n ⇒ "+
					"        probe_list_attach(K, C, F, f, m).legs = d + 3 * m ∧ "+
					"        (∀i:num. ∀e:(num → num). "+
					"            i < d + 3 * m ⇒ "+
					"            probe_list_attach(K, C, F, f, m).site(i) = T(i) ∧ "+
					"            probe_list_attach(K, C, F, f, m).body(e).labels(i) = P(i)) ∧ "+
					"        (∀i:num. ∀e:(num → num). "+
					"            d + 3 * m ≤ i ⇒ "+
					"            probe_list_attach(K, C, F, f, m).site(i) = depth_site(&0) ∧ "+
					"            probe_list_attach(K, C, F, f, m).body(e).labels(i) = {λj:num. 0})) ⇒ "+
					"    suc(m) ≤ n ⇒ "+
					"    probe_list_attach(K, C, F, f, suc(m)).legs = d + 3 * suc(m) ∧ "+
					"    (∀i:num. ∀e:(num → num). "+
					"        i < d + 3 * suc(m) ⇒ "+
					"        probe_list_attach(K, C, F, f, suc(m)).site(i) = T(i) ∧ "+
					"        probe_list_attach(K, C, F, f, suc(m)).body(e).labels(i) = P(i)) ∧ "+
					"    (∀i:num. ∀e:(num → num). "+
					"        d + 3 * suc(m) ≤ i ⇒ "+
					"        probe_list_attach(K, C, F, f, suc(m)).site(i) = depth_site(&0) ∧ "+
					"        probe_list_attach(K, C, F, f, suc(m)).body(e).labels(i) = {λj:num. 0})",
				Derive(func(a *Argument) {
					a.Fix()
					induction := a.Assume()
					limit := a.Assume()
					index := a.Have(
						"The next query is in the list",
						"m < n ∧ m ≤ n",
						ByArith(limit))
					prior := a.Have(
						"Read the list before this query",
						"probe_list_attach(K, C, F, f, m).legs = d + 3 * m ∧ "+
							"(∀i:num. ∀e:(num → num). "+
							"    i < d + 3 * m ⇒ "+
							"    probe_list_attach(K, C, F, f, m).site(i) = T(i) ∧ "+
							"    probe_list_attach(K, C, F, f, m).body(e).labels(i) = P(i)) ∧ "+
							"(∀i:num. ∀e:(num → num). "+
							"    d + 3 * m ≤ i ⇒ "+
							"    probe_list_attach(K, C, F, f, m).site(i) = depth_site(&0) ∧ "+
							"    probe_list_attach(K, C, F, f, m).body(e).labels(i) = {λj:num. 0})",
						By(index, induction))
					old := a.Conjuncts(
						prior,
						"Count the legs before this query",
						"Read a leg before this query",
						"Read the defaults before this query")
					extra := a.Have(
						"Read the query being attached",
						"F(m).context.legs = 3 ∧ "+
							"(∀j:num. ∀e:(num → num). "+
							"    j < 3 ⇒ "+
							"    F(m).context.site(j) = T(d + 3 * m + j) ∧ "+
							"    F(m).context.body(e).labels(j) = P(d + 3 * m + j)) ∧ "+
							"(∀j:num. ∀e:(num → num). "+
							"    3 ≤ j ⇒ F(m).context.site(j) = depth_site(&0) ∧ F(m).context.body(e).labels(j) = {λj:num. 0})",
						By(index, At(probes, a.Term("m"))))
					query := a.Conjuncts(
						extra,
						"The query has three legs",
						"Read a leg of the query",
						"Read the defaults of the query")
					a.Do(Simp(
						Fwd(probe_lattice.ProbeListAttachDef),
						Fwd(cone_probe.ProbeAttachDef),
						Fwd(cone_context.ConeLegsDef),
						Fwd(cone_context.ConeSiteDef),
						Fwd(cone_context.ConeBodyDef),
						Fwd(tensor_family.SiteJuxtaposeDef),
						Fwd(site_tensor.SiteLabelsDef)))
					a.Do(SplitConj(Case(
						"Determine the legs in range",
						Derive(func(a *Argument) {
							a.Do(SplitConj(Case(
								"Count the legs",
								ByArith(query[0], old[0])), Case(
								"Locate each leg and read its labels",
								Derive(func(a *Argument) {
									a.Fix()
									a.Fix()
									position := a.Assume()
									a.Cases(a.Term("i < d + 3 * m"))
									a.When(
										"An earlier leg is kept",
										func(a *Argument, condition Fact) {
											a.Do(ByArith(old[1], condition, old[0]))
										})
									a.Otherwise(
										"A leg of the new triple is read on the query",
										func(a *Argument, condition Fact) {
											offset := a.Have(
												"Translate the leg back to its index on the query",
												"d + 3 * m + (i - probe_list_attach(K, C, F, f, m).legs) = i ∧ "+
													"i - probe_list_attach(K, C, F, f, m).legs < 3",
												ByArith(condition, position, old[0]))
											a.Do(ByArith(condition, old[0], offset, query[1]))
										})
								}))))
						})), Case(
						"Read the default values beyond the list",
						Derive(func(a *Argument) {
							a.Fix()
							a.Fix()
							outside := a.Assume()
							a.Do(ByArith(query[2], old[0], outside))
						}))))
				}))
			a.Do(ByArith(
				step,
				initial,
				At(
					peano.Induction,
					a.Term(
						"λm:num. "+
							"    m ≤ n ⇒ "+
							"    probe_list_attach(K, C, F, f, m).legs = d + 3 * m ∧ "+
							"    (∀i:num. ∀e:(num → num). "+
							"        i < d + 3 * m ⇒ "+
							"        probe_list_attach(K, C, F, f, m).site(i) = T(i) ∧ "+
							"        probe_list_attach(K, C, F, f, m).body(e).labels(i) = P(i)) ∧ "+
							"    (∀i:num. ∀e:(num → num). "+
							"        d + 3 * m ≤ i ⇒ "+
							"        probe_list_attach(K, C, F, f, m).site(i) = depth_site(&0) ∧ "+
							"        probe_list_attach(K, C, F, f, m).body(e).labels(i) = {λj:num. 0})"),
					n)))
		})
		freshLetters := ctx.Lemma(Statement{
			Binders: "∀S:window_system(D). ∀z:D. ∀I₁ I₂:prod(real, real). ∀k s:num. ∀g:real.",
			Conclusion: "«fresh».legs = 2 * k ∧ " +
				"(∀i:num. ∀e:(num → num). " +
				"    i < 2 * k ⇒ «fresh».site(i) = «site»(i) ∧ «fresh».body(e).labels(i) = «alphabet»(i)) ∧ " +
				"(∀i:num. ∀e:(num → num). " +
				"    2 * k ≤ i ⇒ «fresh».site(i) = depth_site(&0) ∧ «fresh».body(e).labels(i) = {λj:num. 0})",
		}, func(a *Argument, S, z, I1, I2, k, s, g *TermWrapper) {
			a.Do(Simp(
				Fwd(FreshContextDef),
				Fwd(site_tensor.SiteWordDef),
				Fwd(cone_context.ConeLegsDef),
				Fwd(cone_context.ConeSiteDef),
				Fwd(cone_context.ConeBodyDef),
				Fwd(site_tensor.SiteLabelsDef),
				Fwd(ConvLegCountDef),
				Fwd(ConvOutputCountDef),
				Fwd(ConvDepthDef),
				Fwd(plane_sector.DepthSiteDef)))
			a.Do(SplitConj(Case(
				"Handle the legs in range",
				Derive(func(a *Argument) {
					a.Do(SplitConj(Case(
						"Count the legs",
						Refl()), Case(
						"Identify the sites and labels",
						Derive(func(a *Argument) {
							a.Fix()
							a.Fix()
							position := a.Assume()
							a.Do(By(position))
						}))))
				})), Case(
				"Handle the default values",
				Derive(func(a *Argument) {
					a.Fix()
					a.Fix()
					outside := a.Assume()
					a.Do(ByArith(outside))
				}))))
		})
		inputQuery := ctx.Lemma(Statement{
			Binders: "∀S:window_system(D). " +
				"∀z:D. " +
				"∀U:(num → D → rational_function(complex)). " +
				"∀I₁ I₂:prod(real, real). " +
				"∀k s:num. " +
				"∀g:real. " +
				"∀q:num.",
			Hypotheses: []string{"q < 2 * k * (s + 1)"},
			Conclusion: "«probe»(q).context.legs = 3 ∧ " +
				"(∀j:num. ∀e:(num → num). " +
				"    j < 3 ⇒ " +
				"    «probe»(q).context.site(j) = «site»(2 * k + 3 * q + j) ∧ " +
				"    «probe»(q).context.body(e).labels(j) = «alphabet»(2 * k + 3 * q + j)) ∧ " +
				"(∀j:num. ∀e:(num → num). " +
				"    3 ≤ j ⇒ " +
				"    «probe»(q).context.site(j) = depth_site(&0) ∧ " +
				"    «probe»(q).context.body(e).labels(j) = {λj:num. 0})",
		}, func(a *Argument, S, z, U, I1, I2, k, s, g, q *TermWrapper, index Fact) {
			a.Do(Simp(
				Fwd(power_query.PowerQueryDef),
				Fwd(cone_probe.ProbeContextDef),
				Fwd(cone_context.ConeLegsDef),
				Fwd(cone_context.ConeSiteDef),
				Fwd(cone_context.ConeBodyDef),
				Fwd(site_tensor.SiteLabelsDef),
				Fwd(ConvLegCountDef),
				Fwd(ConvOutputCountDef),
				Fwd(ConvDepthDef)))
			a.Do(SplitConj(Case(
				"Handle the legs in range",
				Derive(func(a *Argument) {
					a.Do(SplitConj(Case(
						"Count the legs",
						Refl()), Case(
						"Identify the sites and labels",
						Derive(func(a *Argument) {
							a.Fix()
							a.Fix()
							leg := a.Assume()
							offset := a.Have(
								"Recover the query index and the leg within this triple",
								"2 * k + 3 * q + j < 2 * k + 3 * (2 * k * (s + 1)) ∧ "+
									"rem(2 * k + 3 * q + j - 2 * k, 3) = j ∧ "+
									"div(2 * k + 3 * q + j - 2 * k, 3) = q ∧ "+
									"¬(2 * k + 3 * q + j < 2 * k)",
								ByArith(leg, index))
							a.Do(By(leg, offset))
						}))))
				})), Case(
				"Handle the default values",
				Derive(func(a *Argument) {
					a.Fix()
					a.Fix()
					outside := a.Assume()
					a.Do(ByArith(outside))
				}))))
		})
		outputQuery := ctx.Lemma(Statement{
			Binders: "∀S:window_system(D). " +
				"∀z:D. " +
				"∀W:(num → D → rational_function(complex)). " +
				"∀I₁ I₂:prod(real, real). " +
				"∀k s:num. " +
				"∀g:real. " +
				"∀q:num.",
			Hypotheses: []string{"q < conv_output_count(k, s)"},
			Conclusion: "«query»(q).context.legs = 3 ∧ " +
				"(∀j:num. ∀e:(num → num). " +
				"    j < 3 ⇒ " +
				"    «query»(q).context.site(j) = «site»(conv_leg_count(k, s) + 3 * q + j) ∧ " +
				"    «query»(q).context.body(e).labels(j) = «alphabet»(conv_leg_count(k, s) + 3 * q + j)) ∧ " +
				"(∀j:num. ∀e:(num → num). " +
				"    3 ≤ j ⇒ " +
				"    «query»(q).context.site(j) = depth_site(&0) ∧ " +
				"    «query»(q).context.body(e).labels(j) = {λj:num. 0})",
		}, func(a *Argument, S, z, W, I1, I2, k, s, g, q *TermWrapper, bound Fact) {
			index := a.Unfolded(bound, ConvOutputCountDef)
			a.Do(Simp(
				Fwd(ConvQueryDef),
				Fwd(tensor_window.WindowQueryDef),
				Fwd(power_query.PowerQueryDef),
				Fwd(cone_probe.ProbeContextDef),
				Fwd(cone_context.ConeLegsDef),
				Fwd(cone_context.ConeSiteDef),
				Fwd(cone_context.ConeBodyDef),
				Fwd(site_tensor.SiteLabelsDef),
				Fwd(ConvLegCountDef),
				Fwd(ConvOutputCountDef),
				Fwd(ConvDepthDef)))
			a.Do(SplitConj(Case(
				"Handle the legs in range",
				Derive(func(a *Argument) {
					a.Do(SplitConj(Case(
						"Count the legs",
						Refl()), Case(
						"Identify the sites and labels",
						Derive(func(a *Argument) {
							a.Fix()
							a.Fix()
							leg := a.Assume()
							offset := a.Have(
								"Recover the query index and the leg within this triple",
								"2 * k + 3 * (2 * k * (s + 1)) + 3 * q + j < "+
									"2 * k + 3 * (2 * k * (s + 1)) + 3 * ((2 * k - 1) * s) ∧ "+
									"rem(2 * k + 3 * (2 * k * (s + 1)) + 3 * q + j - (2 * k + 3 * (2 * k * (s + 1))), 3) = j ∧ "+
									"div(2 * k + 3 * (2 * k * (s + 1)) + 3 * q + j - (2 * k + 3 * (2 * k * (s + 1))), 3) = q ∧ "+
									"¬(2 * k + 3 * (2 * k * (s + 1)) + 3 * q + j < 2 * k) ∧ "+
									"¬(2 * k + 3 * (2 * k * (s + 1)) + 3 * q + j < 2 * k + 3 * (2 * k * (s + 1)))",
								ByArith(leg, index))
							a.Do(By(leg, offset))
						}))))
				})), Case(
				"Handle the default values",
				Derive(func(a *Argument) {
					a.Fix()
					a.Fix()
					outside := a.Assume()
					a.Do(ByArith(outside))
				}))))
		})
		seedQuery := ctx.Lemma(Statement{
			Binders: "∀S:window_system(D). " +
				"∀z:D. " +
				"∀U W:(num → D → rational_function(complex)). " +
				"∀I₁ I₂:prod(real, real). " +
				"∀k s:num. " +
				"∀g:real. " +
				"∀q:num.",
			Hypotheses: []string{"q < 2 * k * s"},
			Conclusion: "«seed»(q).context.legs = 3 ∧ " +
				"(∀j:num. ∀e:(num → num). " +
				"    j < 3 ⇒ " +
				"    «seed»(q).context.site(j) = «site»(«auxiliaryStart» + 3 * q + j) ∧ " +
				"    «seed»(q).context.body(e).labels(j) = «alphabet»(«auxiliaryStart» + 3 * q + j)) ∧ " +
				"(∀j:num. ∀e:(num → num). " +
				"    3 ≤ j ⇒ " +
				"    «seed»(q).context.site(j) = depth_site(&0) ∧ " +
				"    «seed»(q).context.body(e).labels(j) = {λj:num. 0})",
		}, func(a *Argument, S, z, U, W, I1, I2, k, s, g, q *TermWrapper, index Fact) {
			a.Do(Simp(
				Fwd(power_query.PowerQueryDef),
				Fwd(cone_probe.ProbeContextDef),
				Fwd(cone_context.ConeLegsDef),
				Fwd(cone_context.ConeSiteDef),
				Fwd(cone_context.ConeBodyDef),
				Fwd(site_tensor.SiteLabelsDef),
				Fwd(ConvLegCountDef),
				Fwd(ConvOutputCountDef),
				Fwd(ConvDepthDef)))
			a.Do(SplitConj(Case(
				"Handle the legs in range",
				Derive(func(a *Argument) {
					a.Do(SplitConj(Case(
						"Count the legs",
						Refl()), Case(
						"Identify the sites and labels",
						Derive(func(a *Argument) {
							a.Fix()
							a.Fix()
							leg := a.Assume()
							offset := a.Have(
								"Recover the query index and the leg within this triple",
								"2 * k + 3 * (2 * k * (s + 1)) + 3 * ((2 * k - 1) * s) + 3 * q + j < "+
									"2 * k + 3 * (2 * k * (s + 1)) + 3 * ((2 * k - 1) * s) + 3 * (2 * k * s) ∧ "+
									"rem(2 * k + "+
									"    3 * (2 * k * (s + 1)) + "+
									"    3 * ((2 * k - 1) * s) + "+
									"    3 * q + "+
									"    j - "+
									"    (2 * k + 3 * (2 * k * (s + 1)) + 3 * ((2 * k - 1) * s)), "+
									"    3) = "+
									"j ∧ "+
									"div(2 * k + "+
									"    3 * (2 * k * (s + 1)) + "+
									"    3 * ((2 * k - 1) * s) + "+
									"    3 * q + "+
									"    j - "+
									"    (2 * k + 3 * (2 * k * (s + 1)) + 3 * ((2 * k - 1) * s)), "+
									"    3) = "+
									"q ∧ "+
									"¬(2 * k + 3 * (2 * k * (s + 1)) + 3 * ((2 * k - 1) * s) + 3 * q + j < 2 * k) ∧ "+
									"¬(2 * k + 3 * (2 * k * (s + 1)) + 3 * ((2 * k - 1) * s) + 3 * q + j < "+
									"    2 * k + 3 * (2 * k * (s + 1))) ∧ "+
									"¬(2 * k + 3 * (2 * k * (s + 1)) + 3 * ((2 * k - 1) * s) + 3 * q + j < "+
									"    2 * k + 3 * (2 * k * (s + 1)) + 3 * ((2 * k - 1) * s))",
								ByArith(leg, index))
							a.Do(By(leg, offset))
						}))))
				})), Case(
				"Handle the default values",
				Derive(func(a *Argument) {
					a.Fix()
					a.Fix()
					outside := a.Assume()
					a.Do(ByArith(outside))
				}))))
		})
		return ctx.Theorem(headline, func(a *Argument, S, z, U, W, I1, I2, k, s, g *TermWrapper) {
			attach := a.Have(
				"The input list is the list of input queries attached to the fresh context",
				"«inputs» = "+
					"probe_list_attach(window_field(S, z), "+
					"    «fresh», "+
					"    «probe», "+
					"    λr:num. λx:(num → num). x(div(r, s + 1)), "+
					"    2 * k * (s + 1))",
				By(ConvInputsDef, FreshQueriesDef))
			origin := a.Simplified(At(freshLetters, S, z, I1, I2, k, s, g))
			input := a.Simplified(At(inputQuery, S, z, U, I1, I2, k, s, g))
			first := a.Have(
				"Attach the input queries to the fresh context",
				"«inputs».legs = conv_leg_count(k, s) ∧ "+
					"(∀i:num. ∀e:(num → num). "+
					"    i < conv_leg_count(k, s) ⇒ "+
					"    «inputs».site(i) = «site»(i) ∧ «inputs».body(e).labels(i) = «alphabet»(i)) ∧ "+
					"(∀i:num. ∀e:(num → num). "+
					"    conv_leg_count(k, s) ≤ i ⇒ "+
					"    «inputs».site(i) = depth_site(&0) ∧ «inputs».body(e).labels(i) = {λj:num. 0})",
				Derive(func(a *Argument) {
					a.Do(attach.Rw())
					combined := a.Simplified(GroupPremises(
						origin,
						input,
						At(
							attachQueries,
							a.Term("window_field(S, z)"),
							a.Term("«fresh»"),
							a.Term("«probe»"),
							a.Term("λr:num. λx:(num → num). x(div(r, s + 1))"),
							a.Term("2 * k"),
							a.Term("2 * k * (s + 1)"),
							a.Term("«site»"),
							a.Term("«alphabet»"))))
					a.Do(By(combined, At(ConvLegCountDef, k, s)))
				}))
			output := a.Simplified(At(outputQuery, S, z, W, I1, I2, k, s, g))
			second := a.Have(
				"Attach the output queries to the input list",
				"«outputs».legs = «auxiliaryStart» ∧ "+
					"(∀i:num. ∀e:(num → num). "+
					"    i < «auxiliaryStart» ⇒ "+
					"    «outputs».site(i) = «site»(i) ∧ «outputs».body(e).labels(i) = «alphabet»(i)) ∧ "+
					"(∀i:num. ∀e:(num → num). "+
					"    «auxiliaryStart» ≤ i ⇒ "+
					"    «outputs».site(i) = depth_site(&0) ∧ «outputs».body(e).labels(i) = {λj:num. 0})",
				Derive(func(a *Argument) {
					combined := a.Simplified(GroupPremises(
						first,
						output,
						At(
							attachQueries,
							a.Term("window_field(S, z)"),
							a.Term("«inputs»"),
							a.Term("«query»"),
							a.Term("λr:num. λy:(num → num). conv_coeff(S.ring(z), k, div(r, s), y)"),
							a.Term("conv_leg_count(k, s)"),
							a.Term("conv_output_count(k, s)"),
							a.Term("«site»"),
							a.Term("«alphabet»"))))
					a.Do(By(combined))
				}))
			seed := a.Simplified(At(seedQuery, S, z, U, W, I1, I2, k, s, g))
			expand := a.Have(
				"The attached list is the list of auxiliary queries attached to the output list",
				"«attached» = "+
					"probe_list_attach(window_field(S, z), "+
					"    «outputs», "+
					"    «seed», "+
					"    λr:num. λy:(num → num). S.ring(z).zero, "+
					"    2 * k * s)",
				By(ConvAttachedDef))
			third := a.Have(
				"Attach the auxiliary power queries to the output list",
				"«attached».legs = «attachedLegs» ∧ "+
					"(∀i:num. ∀e:(num → num). "+
					"    i < «attachedLegs» ⇒ "+
					"    «attached».site(i) = «site»(i) ∧ «attached».body(e).labels(i) = «alphabet»(i)) ∧ "+
					"(∀i:num. ∀e:(num → num). "+
					"    «attachedLegs» ≤ i ⇒ "+
					"    «attached».site(i) = depth_site(&0) ∧ «attached».body(e).labels(i) = {λj:num. 0})",
				Derive(func(a *Argument) {
					a.Do(expand.Rw())
					combined := a.Simplified(GroupPremises(
						second,
						seed,
						At(
							attachQueries,
							a.Term("window_field(S, z)"),
							a.Term("«outputs»"),
							a.Term("«seed»"),
							a.Term("λr:num. λy:(num → num). S.ring(z).zero"),
							a.Term("«auxiliaryStart»"),
							a.Term("2 * k * s"),
							a.Term("«site»"),
							a.Term("«alphabet»"))))
					a.Do(By(combined))
				}))
			a.Do(By(first, third))
		})
	}),
})}

// QueryLegs — the legs, the sites and the truncated label sets
// of the input list and of the attached list of a block. Truncation at a
// level keeps the residue labels of the taps and the zero label beyond the
// legs, and cuts the number labels of the power and coefficient legs to the
// labels below the level: the residue alphabet is finite, as is the zero
// label alone, while the number labels are infinite and their truncation is
// the labels below the level.
var QueryLegs = queryLegsThm{family.Add(registry.ProofEntry{
	Name: "QueryLegs",
	Key:  "prop_b03a5d7cce52bc0a",
	Build: family.Sections(Statement{
		Binders: "∀S:window_system(D). " +
			"∀z:D. " +
			"∀U W:(num → D → rational_function(complex)). " +
			"∀I₁ I₂:prod(real, real). " +
			"∀k s:num. " +
			"∀g:real. " +
			"∀l L:num.",
		Hypotheses: []string{"finite(window_group(S, z).carrier)"},
		Conclusion: "(«inputs».legs = conv_leg_count(k, s) ∧ " +
			"    (∀i:num. «inputs».site(i) = «inputSite»(i)) ∧ " +
			"    (∀e:(num → num). ∀i:num. " +
			"        cone_truncate(window_field(S, z), l, «inputs»).body(e).labels(i) = " +
			"        «inputAlphabet»(l, i))) ∧ " +
			"(«attached».legs = «attachedLegs» ∧ " +
			"    (∀i:num. «attached».site(i) = «site»(i)) ∧ " +
			"    (∀e:(num → num). ∀i:num. " +
			"        cone_truncate(window_field(S, z), L, «attached»).body(e).labels(i) = " +
			"        «attachedAlphabet»(L, i)))",
		Abbrev: Abbrev{
			{Name: "inputs", Text: "conv_inputs(S, z, U, I₁, I₂, k, s, g)"},
			{Name: "attached", Text: "conv_attached(S, z, U, W, I₁, I₂, k, s, g)"},
			{Name: "auxiliaryStart", Text: "conv_leg_count(k, s) + 3 * conv_output_count(k, s)"},
			{Name: "attachedLegs", Text: "«auxiliaryStart» + 3 * (2 * k * s)"},
			{Name: "residues", Text: "{number_label(a) | a:num | a ∈ S.ring(z).carrier}"},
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
			{Name: "alphabet", Text: "λi:num. " +
				"    COND(i < 2 * k, " +
				"        «residues», " +
				"        COND(i < conv_leg_count(k, s), " +
				"            COND(rem(i - 2 * k, 3) = 0, «residues», image(number_label, 𝕌)), " +
				"            COND(i < «auxiliaryStart», " +
				"                COND(rem(i - conv_leg_count(k, s), 3) = 0, «residues», image(number_label, 𝕌)), " +
				"                COND(i < «attachedLegs», " +
				"                    COND(rem(i - «auxiliaryStart», 3) = 0, «residues», image(number_label, 𝕌)), " +
				"                    {λj:num. 0}))))"},
			{Name: "inputSite", Text: "λi:num. " +
				"    COND(i < 2 * k, " +
				"        depth_site(&0), " +
				"        COND(i < conv_leg_count(k, s), " +
				"            COND(rem(i - 2 * k, 3) = 1, " +
				"                conv_depth(g, rem(div(i - 2 * k, 3), s + 1)), " +
				"                depth_site(&0)), " +
				"            depth_site(&0)))"},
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
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		finiteLabels := ctx.Lemma(Statement{
			Binders:    "∀X:set(num). ∀n:num.",
			Hypotheses: []string{"finite(X)"},
			Conclusion: "finite({number_label(a) | a:num | a ∈ X}) ∧ " +
				"finite({λj:num. 0}) ∧ " +
				"¬finite(image(number_label, 𝕌)) ∧ " +
				"image(number_label, 𝕌) ∩ number_labels(n) = number_labels(n)",
		}, func(a *Argument, X, n *TermWrapper, finiteSet Fact) {
			imageSet := a.Have(
				"The residue labels are the image of the finite alphabet",
				"image(number_label, X) = {number_label(a) | a:num | a ∈ X}",
				BySets())
			faithful := a.Have(
				"Number labels distinguish natural numbers",
				"injective_on(𝕌, number_label)",
				By(functions.InjectiveOnDef, site_tensor.NumberLabelInjective))
			infinite := a.Have(
				"The set of all number labels is infinite",
				"¬finite(image(number_label, 𝕌))",
				By(
					faithful,
					num_segment.Infinite,
					finite_set.InfiniteDef,
					At(finite_set.InfiniteImage, a.Term("number_label"), a.Term("𝕌⟨A:num⟩"))))
			cut := a.Have(
				"Truncation selects the labels below the level",
				"image(number_label, 𝕌) ∩ number_labels(n) = number_labels(n)",
				BySets())
			a.Do(By(
				finiteSet,
				imageSet,
				infinite,
				cut,
				At(finite_set.FiniteSing, a.Term("λj:num. 0")),
				At(finite_set.FiniteImage, a.Term("number_label"), X)))
		})
		truncateInput := ctx.Lemma(Statement{
			Binders: "∀S:window_system(D). " +
				"∀z:D. " +
				"∀k s:num. " +
				"∀g:real. " +
				"∀V:cone_context(rational_function(complex)). " +
				"∀l:num.",
			Hypotheses: []string{
				"V.legs = conv_leg_count(k, s)",
				"∀i:num. ∀e:(num → num). " +
					"    i < conv_leg_count(k, s) ⇒ V.site(i) = «site»(i) ∧ V.body(e).labels(i) = «alphabet»(i)",
				"∀i:num. ∀e:(num → num). " +
					"    conv_leg_count(k, s) ≤ i ⇒ V.site(i) = depth_site(&0) ∧ V.body(e).labels(i) = {λj:num. 0}",
				"finite(window_group(S, z).carrier)",
			},
			Conclusion: "V.legs = conv_leg_count(k, s) ∧ " +
				"(∀i:num. V.site(i) = «inputSite»(i)) ∧ " +
				"(∀e:(num → num). ∀i:num. " +
				"    cone_truncate(window_field(S, z), l, V).body(e).labels(i) = «inputAlphabet»(l, i))",
		}, func(a *Argument, S, z, k, s, g, V, l *TermWrapper, legs, inRange, defaults, finiteGroup Fact) {
			carrier := a.Have(
				"The group and the residue ring have the same carrier",
				"window_group(S, z).carrier = S.ring(z).carrier",
				By(tensor_window.WindowGroupDef, module_record.AdditiveGroupDef, group.GroupCarrierDef))
			bases := a.Have(
				"Determine which label sets truncation changes",
				"finite(«residues») ∧ "+
					"finite({λj:num. 0}) ∧ "+
					"¬finite(image(number_label, 𝕌)) ∧ "+
					"image(number_label, 𝕌) ∩ number_labels(l) = number_labels(l)",
				By(At(finiteLabels, a.Term("S.ring(z).carrier"), l), finiteGroup, carrier))
			labels := a.Conjuncts(
				bases,
				"The residue alphabet is finite",
				"The zero label alone is finite",
				"The number labels are infinite",
				"Their truncation is the labels below the level")
			a.Do(SplitConj(Case(
				"Keep the leg count and every site",
				Derive(func(a *Argument) {
					a.Do(SplitConj(Case(
						"Keep the number of legs",
						By(legs)), Case(
						"Keep the site map",
						Derive(func(a *Argument) {
							a.Fix()
							a.Cases(a.Term("i < conv_leg_count(k, s)"))
							a.When(
								"A leg of the list sits where the list places it",
								func(a *Argument, condition Fact) {
									inside := a.Have(
										"An input leg precedes both attached groups",
										"i < conv_leg_count(k, s) ∧ i < «auxiliaryStart» ∧ i < «attachedLegs»",
										Derive(func(a *Argument) {
											a.Do(Simp(Fwd(ConvLegCountDef), Fwd(ConvOutputCountDef)))
											a.Do(ByArith(a.Unfolded(condition, ConvLegCountDef)))
										}))
									a.Do(By(At(inRange, a.Term("i"), a.Term("λr:num. 0")), condition, inside))
								})
							a.Otherwise(
								"Beyond the legs the site is the origin",
								func(a *Argument, condition Fact) {
									outside := a.Have(
										"The leg is outside every group",
										"conv_leg_count(k, s) ≤ i ∧ ¬(i < 2 * k) ∧ ¬(i < conv_leg_count(k, s))",
										Derive(func(a *Argument) {
											a.Do(Simp(Fwd(ConvLegCountDef)))
											a.Do(ByArith(a.Unfolded(condition, ConvLegCountDef)))
										}))
									a.Do(By(Normalized, At(defaults, a.Term("i"), a.Term("λr:num. 0")), outside))
								})
						}))))
				})), Case(
				"Determine the truncated labels",
				Derive(func(a *Argument) {
					a.Fix()
					a.Fix()
					a.Do(Simp(
						Fwd(cone_context.ConeTruncateDef),
						Fwd(cone_context.ConeBodyDef),
						Fwd(tensor_family.SiteTruncateDef),
						Fwd(site_tensor.SiteLabelsDef)))
					a.Cases(a.Term("i < conv_leg_count(k, s)"))
					a.When(
						"A leg of the list carries the labels the list gives it",
						func(a *Argument, condition Fact) {
							bounds := a.Have(
								"The leg belongs to the input group",
								"i < conv_leg_count(k, s) ∧ i < «auxiliaryStart» ∧ i < «attachedLegs»",
								Derive(func(a *Argument) {
									a.Do(Simp(Fwd(ConvLegCountDef), Fwd(ConvOutputCountDef)))
									a.Do(ByArith(a.Unfolded(condition, ConvLegCountDef)))
								}))
							a.Cases(a.Term("i < 2 * k ∨ COND(i < conv_leg_count(k, s), rem(i - 2 * k, 3) = 0, 0 = 1)"))
							a.When(
								"A tap keeps its residue labels",
								func(a *Argument, residue Fact) {
									letter := a.Have(
										"The label set is the residue alphabet",
										"V.body(e).labels(i) = «residues»",
										By(At(inRange, a.Term("i"), a.Term("e")), condition, bounds, residue))
									a.Do(By(condition, bounds, residue, letter, labels[0]))
								})
							a.Otherwise(
								"A number leg is cut to the labels below the level",
								func(a *Argument, residue Fact) {
									number := a.Have(
										"The label set holds every number label",
										"V.body(e).labels(i) = image(number_label, 𝕌)",
										By(At(inRange, a.Term("i"), a.Term("e")), condition, residue))
									a.Do(By(number, condition, residue, labels[2], labels[3]))
								})
						})
					a.Otherwise(
						"Beyond the legs only the zero label remains",
						func(a *Argument, condition Fact) {
							last := a.Have(
								"The leg is outside every group",
								"conv_leg_count(k, s) ≤ i ∧ ¬(i < 2 * k) ∧ ¬(i < conv_leg_count(k, s))",
								Derive(func(a *Argument) {
									a.Do(Simp(Fwd(ConvLegCountDef)))
									a.Do(ByArith(a.Unfolded(condition, ConvLegCountDef)))
								}))
							a.Do(By(At(defaults, a.Term("i"), a.Term("e")), labels[0], labels[1], last, bases))
						})
				}))))
		})
		truncateAugmented := ctx.Lemma(Statement{
			Binders: "∀S:window_system(D). " +
				"∀z:D. " +
				"∀k s:num. " +
				"∀g:real. " +
				"∀H:cone_context(rational_function(complex)). " +
				"∀L:num.",
			Hypotheses: []string{
				"H.legs = «attachedLegs»",
				"∀i:num. ∀e:(num → num). " +
					"    i < «attachedLegs» ⇒ H.site(i) = «site»(i) ∧ H.body(e).labels(i) = «alphabet»(i)",
				"∀i:num. ∀e:(num → num). " +
					"    «attachedLegs» ≤ i ⇒ H.site(i) = depth_site(&0) ∧ H.body(e).labels(i) = {λj:num. 0}",
				"finite(window_group(S, z).carrier)",
			},
			Conclusion: "H.legs = «attachedLegs» ∧ " +
				"(∀i:num. H.site(i) = «site»(i)) ∧ " +
				"(∀e:(num → num). ∀i:num. " +
				"    cone_truncate(window_field(S, z), L, H).body(e).labels(i) = «attachedAlphabet»(L, i))",
		}, func(a *Argument, S, z, k, s, g, H, L *TermWrapper, legs, inRange, defaults, finiteGroup Fact) {
			carrier := a.Have(
				"The group and the residue ring have the same carrier",
				"window_group(S, z).carrier = S.ring(z).carrier",
				By(tensor_window.WindowGroupDef, module_record.AdditiveGroupDef, group.GroupCarrierDef))
			bases := a.Have(
				"Determine which label sets truncation changes",
				"finite(«residues») ∧ "+
					"finite({λj:num. 0}) ∧ "+
					"¬finite(image(number_label, 𝕌)) ∧ "+
					"image(number_label, 𝕌) ∩ number_labels(L) = number_labels(L)",
				By(At(finiteLabels, a.Term("S.ring(z).carrier"), L), finiteGroup, carrier))
			labels := a.Conjuncts(
				bases,
				"The residue alphabet is finite",
				"The zero label alone is finite",
				"The number labels are infinite",
				"Their truncation is the labels below the level")
			a.Do(SplitConj(Case(
				"Keep the leg count and every site",
				Derive(func(a *Argument) {
					a.Do(SplitConj(Case(
						"Keep the number of legs",
						By(legs)), Case(
						"Keep the site map",
						Derive(func(a *Argument) {
							a.Fix()
							a.Cases(a.Term("i < «attachedLegs»"))
							a.When(
								"A leg of the list sits where the list places it",
								func(a *Argument, condition Fact) {
									a.Do(By(At(inRange, a.Term("i"), a.Term("λr:num. 0")), condition))
								})
							a.Otherwise(
								"Beyond the legs the site is the origin",
								func(a *Argument, condition Fact) {
									outside := a.Have(
										"The leg is outside every group",
										"«attachedLegs» ≤ i ∧ "+
											"¬(i < 2 * k) ∧ "+
											"¬(i < conv_leg_count(k, s)) ∧ "+
											"¬(i < «auxiliaryStart») ∧ "+
											"¬(i < «attachedLegs»)",
										Derive(func(a *Argument) {
											a.Do(Simp(Fwd(ConvLegCountDef), Fwd(ConvOutputCountDef)))
											a.Do(ByArith(a.Simplified(condition, Fwd(ConvLegCountDef), Fwd(ConvOutputCountDef))))
										}))
									a.Do(By(At(defaults, a.Term("i"), a.Term("λr:num. 0")), labels[0], labels[1], bases, outside))
								})
						}))))
				})), Case(
				"Determine the truncated labels",
				Derive(func(a *Argument) {
					a.Fix()
					a.Fix()
					a.Do(Simp(
						Fwd(cone_context.ConeTruncateDef),
						Fwd(cone_context.ConeBodyDef),
						Fwd(tensor_family.SiteTruncateDef),
						Fwd(site_tensor.SiteLabelsDef)))
					a.Cases(a.Term("i < «attachedLegs»"))
					a.When(
						"A leg of the list carries the labels the list gives it",
						func(a *Argument, condition Fact) {
							a.Cases(a.Term(
								"i < 2 * k ∨ " +
									"COND(i < conv_leg_count(k, s), " +
									"    rem(i - 2 * k, 3) = 0, " +
									"    COND(i < «auxiliaryStart», " +
									"        rem(i - conv_leg_count(k, s), 3) = 0, " +
									"        COND(i < «attachedLegs», rem(i - «auxiliaryStart», 3) = 0, 0 = 1)))"))
							a.When(
								"A tap keeps its residue labels",
								func(a *Argument, residue Fact) {
									letter := a.Have(
										"The label set is the residue alphabet",
										"H.body(e).labels(i) = «residues»",
										By(At(inRange, a.Term("i"), a.Term("e")), condition, residue))
									a.Do(By(condition, residue, letter, labels[0], labels[2], labels[3]))
								})
							a.Otherwise(
								"A number leg is cut to the labels below the level",
								func(a *Argument, residue Fact) {
									number := a.Have(
										"The label set holds every number label",
										"H.body(e).labels(i) = image(number_label, 𝕌)",
										By(At(inRange, a.Term("i"), a.Term("e")), residue, condition))
									a.Do(By(residue, condition, number, labels[0], labels[2], labels[3]))
								})
						})
					a.Otherwise(
						"Beyond the legs only the zero label remains",
						func(a *Argument, condition Fact) {
							last := a.Have(
								"The leg is outside every group",
								"«attachedLegs» ≤ i ∧ "+
									"¬(i < 2 * k) ∧ "+
									"¬(i < conv_leg_count(k, s)) ∧ "+
									"¬(i < «auxiliaryStart») ∧ "+
									"¬(i < «attachedLegs»)",
								Derive(func(a *Argument) {
									a.Do(Simp(Fwd(ConvLegCountDef), Fwd(ConvOutputCountDef)))
									a.Do(ByArith(a.Simplified(condition, Fwd(ConvLegCountDef), Fwd(ConvOutputCountDef))))
								}))
							a.Do(By(At(defaults, a.Term("i"), a.Term("e")), labels[0], labels[1], bases, last))
						})
				}))))
		})
		return ctx.Theorem(headline, func(
			a *Argument,
			S, z, U, W, I1, I2, k, s, g, l, L *TermWrapper,
			finiteGroup Fact,
		) {
			raw := a.Conjuncts(
				At(AttachedLegs, S, z, U, W, I1, I2, k, s, g),
				"Count the input legs",
				"Locate an input leg and read its labels",
				"Beyond the input legs",
				"Count the attached legs",
				"Locate an attached leg and read its labels",
				"Beyond the attached legs")
			a.Do(SplitConj(Case(
				"Truncate the input list",
				By(
					finiteGroup,
					raw[0],
					raw[1],
					raw[2],
					At(truncateInput, S, z, k, s, g, a.Term("«inputs»"), l))), Case(
				"Truncate the attached list",
				By(
					finiteGroup,
					raw[3],
					raw[4],
					raw[5],
					At(truncateAugmented, S, z, k, s, g, a.Term("«attached»"), L)))))
		})
	}),
})}

// QueryLabels — the site labels of a truncated cone term, from
// the site map of its context and the label sets of the truncated body: a
// label at a site packs a tuple of body labels on the legs at that site.
var QueryLabels = queryLabelsThm{family.Add(registry.ProofEntry{
	Name: "QueryLabels",
	Key:  "prop_bb43e81db65d5be5",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(rational_function(complex)). " +
			"∀C:cone_context(rational_function(complex)). " +
			"∀n:num. " +
			"∀T:(num → num → real). " +
			"∀P:(num → set(num → num)). " +
			"∀e:(num → num). " +
			"∀v:(num → real).",
		Hypotheses: []string{
			"∀i:num. C.site(i) = T(i)",
			"∀i:num. cone_truncate(K, n, C).body(e).labels(i) = P(i)",
		},
		Conclusion: "cone_term(K, cone_truncate(K, n, C), e).labels(v) = " +
			"{label_pack(y) | y:num → num → num | y ∈ indexed_functions({i:num | T(i) = v}, λj k:num. 0, P)}",
	}, func(a *Argument, K, C, n, T, P, e, v *TermWrapper, sites, labels Fact) {
		siteMap := a.Have(
			"The site maps agree",
			"C.site = T",
			By(sites))
		basis := a.Have(
			"The truncated body has the stated label sets",
			"cone_truncate(K, n, C).body(e).labels = P",
			By(labels))
		truncate := a.Have(
			"Truncation leaves the site map unchanged",
			"cone_truncate(K, n, C).site = T",
			By(siteMap, cone_context.ConeTruncateDef, cone_context.ConeSiteDef))
		a.Do(Simp(
			Fwd(cone_context.ConeTermDef),
			Fwd(index_placement.SiteGroupDef),
			Fwd(site_tensor.SiteLabelsDef)))
		a.Do(truncate.Simp(
			Fwd(cone_context.ConeTruncateDef),
			Fwd(cone_context.ConeBodyDef),
			Fwd(tensor_family.SiteTruncateDef),
			Fwd(site_tensor.SiteLabelsDef)))
		a.Do(basis.Simp(
			Fwd(cone_context.ConeTruncateDef),
			Fwd(cone_context.ConeBodyDef),
			Fwd(tensor_family.SiteTruncateDef),
			Fwd(site_tensor.SiteLabelsDef)))
		a.Do(siteMap.Rw())
		a.Do(basis.Rw())
		a.Do(Basic())
	}),
})}
