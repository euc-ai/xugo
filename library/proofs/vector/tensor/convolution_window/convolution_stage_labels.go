package convolution_window

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/iterate/nat/nat_sum"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_div_mod"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/nat_num/weak_compositions"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_product"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/index_placement"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	"github.com/euc-ai/xugo/library/registry"
)

// StageLabels — the packed word of a row of an active line is a
// label of the stage tensor at the depth of the line: for a word v of the
// label table of the line, a residual exponent h and a word ζ of the row of
// the powers of v over h, the packing of (h, ζ) at the line — the monomial
// exponents of ζ on the power legs of the input queries of the line, its
// composition on those of the output queries, h on those of the auxiliary
// queries, zero elsewhere — is a label of the stage tensor at the depth of
// the line. Every coordinate is a number below the level L: the powers read
// on the line are below l, and k · l < L bounds the degrees of the row.
var StageLabels = stageLabelsThm{family.Add(registry.ProofEntry{
	Name: "StageLabels",
	Key:  "prop_7397bb23ff9a72fb",
	Build: family.Sections(Statement{
		Binders: "∀S:window_system(D). " +
			"∀z:D. " +
			"∀k s:num. " +
			"∀g:real. " +
			"∀B l:num. " +
			"∀V:cone_context(rational_function(complex)). " +
			"∀L:num. " +
			"∀Dg:(num → (num → num) → site_tensor(rational_function(complex), num → real)). " +
			"∀t:num. " +
			"∀HP LP:set(num → num). " +
			"∀PP:((num → num) → num → num). " +
			"∀Φp:((num → num) → (num → num) → prod(num → num, num → num) → num → num). " +
			"∀e v h:(num → num). " +
			"∀ζ:prod(num → num, num → num).",
		Hypotheses: []string{
			"&0 < g",
			"t < s",
			"0 < k",
			"k * l < L",
			"HP = {q:num → num | fun_support(0, q) ⊆ {a:num | a < 2 * k} ∧ (∀a:num. a < 2 * k ⇒ q(a) < l)}",
			"PP = λp:(num → num). λi:num. COND(i < 2 * k, p(num_pair(conv_leg(k, s, i, t) + 1, 0)), 0)",
			"LP = " +
				"{label_pack(y) | " +
				"    y:num → num → num | " +
				"    y ∈ " +
				"    indexed_functions({i:num | «inputSite»(i) = conv_depth(g, t)}, " +
				"        λj:num. λi:num. 0, " +
				"        «inputAlphabet»(l))}",
			"Φp = " +
				"λv:(num → num). λh₂:(num → num). λr:prod(num → num, num → num). " +
				"    label_pack(λi:num. " +
				"            number_label(COND(i < 2 * k, " +
				"                    0, " +
				"                    COND(i < conv_leg_count(k, s), " +
				"                        COND(rem(i - 2 * k, 3) = 1 ∧ rem(div(i - 2 * k, 3), s + 1) = t, " +
				"                            snd(r)(div(div(i - 2 * k, 3), s + 1)), " +
				"                            0), " +
				"                        COND(i < «auxiliaryStart», " +
				"                            COND(rem(i - conv_leg_count(k, s), 3) = 1 ∧ " +
				"                                rem(div(i - conv_leg_count(k, s), 3), s) = t, " +
				"                                fst(r)(div(div(i - conv_leg_count(k, s), 3), s)), " +
				"                                0), " +
				"                            COND(i < «auxiliaryStart» + 3 * (2 * k * s), " +
				"                                COND(rem(i - «auxiliaryStart», 3) = 1 ∧ " +
				"                                    rem(div(i - «auxiliaryStart», 3), s) = t, " +
				"                                    h₂(div(div(i - «auxiliaryStart», 3), s)), " +
				"                                    0), " +
				"                                0))))))",
			"∀u:(num → num). " +
				"    u ∈ cone_assignments(V) ⇒ " +
				"    Dg(t, u).labels(conv_depth(g, t)) = " +
				"    {label_pack(y) | " +
				"        y:num → num → num | " +
				"        y ∈ " +
				"        indexed_functions({i:num | «site»(i) = conv_depth(g, t)}, " +
				"            λj:num. λi:num. 0, " +
				"            «attachedAlphabet»(L))}",
			"e ∈ cone_assignments(V)",
			"v ∈ LP",
			"h ∈ HP",
			"ζ ∈ conv_words(k, B, PP(v), h)",
		},
		Conclusion: "Φp(v, h, ζ) ∈ Dg(t, e).labels(conv_depth(g, t))",
		Abbrev: Abbrev{
			// The first leg of the auxiliary power queries of the attached list.
			{Name: "auxiliaryStart", Text: "conv_leg_count(k, s) + 3 * conv_output_count(k, s)"},
			// The labels of a tap: the residues of the block as number labels.
			{Name: "residues", Text: "{number_label(a) | a:num | a ∈ S.ring(z).carrier}"},
			// The site of each leg of the input list: the taps at the origin,
			// the power leg of a query at the depth of its line, the other legs
			// at the origin.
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
			// level n: residues on the taps and the tap legs of the queries,
			// the numbers below n on their power and coefficient legs, the
			// zero word beyond the list.
			{Name: "inputAlphabet", Text: "λn:num. λi:num. " +
				"    COND(i < 2 * k, " +
				"        «residues», " +
				"        COND(i < conv_leg_count(k, s), " +
				"            COND(rem(i - 2 * k, 3) = 0, «residues», number_labels(n)), " +
				"            {λj:num. 0}))"},
			// The alphabet of each leg of the attached list truncated at the
			// level n: as for the input list, and the same on the legs of the
			// output and the auxiliary queries.
			{Name: "attachedAlphabet", Text: "λn:num. λi:num. " +
				"    COND(i < 2 * k, " +
				"        «residues», " +
				"        COND(i < conv_leg_count(k, s), " +
				"            COND(rem(i - 2 * k, 3) = 0, «residues», number_labels(n)), " +
				"            COND(i < «auxiliaryStart», " +
				"                COND(rem(i - conv_leg_count(k, s), 3) = 0, «residues», number_labels(n)), " +
				"                COND(i < «auxiliaryStart» + 3 * (2 * k * s), " +
				"                    COND(rem(i - «auxiliaryStart», 3) = 0, «residues», number_labels(n)), " +
				"                    {λj:num. 0}))))"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		packedDegrees := ctx.Lemma(Statement{
			Binders: "∀k s t l:num. ∀g:real. ∀Q:set(num → num).",
			Conclusion: "&0 < g ∧ t < s + 1 ⇒ " +
				"∀v:(num → num). " +
				"    v ∈ " +
				"    {label_pack(y) | " +
				"        y:num → num → num | " +
				"        y ∈ " +
				"        indexed_functions({i:num | " +
				"                (λi:num. " +
				"                    COND(i < 2 * k, " +
				"                        depth_site(&0), " +
				"                        COND(i < 2 * k + 3 * (2 * k * (s + 1)), " +
				"                            COND(rem(i - 2 * k, 3) = 1, " +
				"                                depth_site(&(rem(div(i - 2 * k, 3), s + 1) + 1) * g), " +
				"                                depth_site(&0)), " +
				"                            depth_site(&0))))(i) = " +
				"                depth_site(&(t + 1) * g)}, " +
				"            λj:num. λk:num. 0, " +
				"            λi:num. " +
				"                COND(i < 2 * k, " +
				"                    Q, " +
				"                    COND(i < 2 * k + 3 * (2 * k * (s + 1)), " +
				"                        COND(rem(i - 2 * k, 3) = 0, Q, number_labels(l)), " +
				"                        {λk:num. 0})))} ⇒ " +
				"    ∀i:num. " +
				"        i < 2 * k ⇒ " +
				"        (λp:(num → num). λi:num. " +
				"            COND(i < 2 * k, p(num_pair(2 * k + 3 * (i * (s + 1) + t) + 1, 0)), 0))(v)(i) < " +
				"        l",
		}, func(a *Argument, k, s, t, l *Expr[Nat], g *Expr[Real], Q *Expr[Set[Fun[Nat, Nat]]]) {
			line := a.Assume()
			a.Fix()
			packed := a.Assume()
			representation := a.Have(
				"Unpack the label into its indexed coordinates",
				"∃y:(num → num → num). "+
					"    y ∈ "+
					"    indexed_functions({i:num | "+
					"            (λi:num. "+
					"                COND(i < 2 * k, "+
					"                    depth_site(&0), "+
					"                    COND(i < 2 * k + 3 * (2 * k * (s + 1)), "+
					"                        COND(rem(i - 2 * k, 3) = 1, "+
					"                            depth_site(&(rem(div(i - 2 * k, 3), s + 1) + 1) * g), "+
					"                            depth_site(&0)), "+
					"                        depth_site(&0))))(i) = "+
					"            depth_site(&(t + 1) * g)}, "+
					"        λj:num. λk:num. 0, "+
					"        λi:num. "+
					"            COND(i < 2 * k, "+
					"                Q, "+
					"                COND(i < 2 * k + 3 * (2 * k * (s + 1)), "+
					"                    COND(rem(i - 2 * k, 3) = 0, Q, number_labels(l)), "+
					"                    {λk:num. 0}))) ∧ "+
					"    v = label_pack(y)",
				BySets(packed))
			_, packedLabel := a.Unpack(representation)
			a.Fix()
			index := a.Assume()
			inputSlot := a.Simplified(GroupPremises(
				index,
				line,
				At(SlotIndex, a.Term("2 * k"), a.Term("2 * k"), a.Term("s + 1"), a.Term("i"), t)))
			located := a.Have(
				"The input power coordinate lies at this depth",
				"(λi:num. "+
					"    COND(i < 2 * k, "+
					"        depth_site(&0), "+
					"        COND(i < 2 * k + 3 * (2 * k * (s + 1)), "+
					"            COND(rem(i - 2 * k, 3) = 1, "+
					"                depth_site(&(rem(div(i - 2 * k, 3), s + 1) + 1) * g), "+
					"                depth_site(&0)), "+
					"            depth_site(&0))))(2 * k + 3 * (i * (s + 1) + t) + 1) = "+
					"depth_site(&(t + 1) * g) ∧ "+
					"(λi:num. "+
					"    COND(i < 2 * k, "+
					"        Q, "+
					"        COND(i < 2 * k + 3 * (2 * k * (s + 1)), "+
					"            COND(rem(i - 2 * k, 3) = 0, Q, number_labels(l)), "+
					"            {λk:num. 0})))(2 * k + 3 * (i * (s + 1) + t) + 1) = "+
					"number_labels(l)",
				ByArith(index, packed, line, packedLabel, inputSlot))
			number := a.Have(
				"Its coordinate is a number label at the input level",
				"y(2 * k + 3 * (i * (s + 1) + t) + 1) ∈ number_labels(l)",
				BySets(
					located,
					packedLabel,
					At(
						indexed_functions.IndexedFunctionsCoordinate,
						a.Term(
							"{i:num | "+
								"    (λi:num. "+
								"        COND(i < 2 * k, "+
								"            depth_site(&0), "+
								"            COND(i < 2 * k + 3 * (2 * k * (s + 1)), "+
								"                COND(rem(i - 2 * k, 3) = 1, "+
								"                    depth_site(&(rem(div(i - 2 * k, 3), s + 1) + 1) * g), "+
								"                    depth_site(&0)), "+
								"                depth_site(&0))))(i) = "+
								"    depth_site(&(t + 1) * g)}"),
						a.Term("λj:num. λk:num. 0"),
						a.Term(
							"λi:num. "+
								"    COND(i < 2 * k, "+
								"        Q, "+
								"        COND(i < 2 * k + 3 * (2 * k * (s + 1)), "+
								"            COND(rem(i - 2 * k, 3) = 0, Q, number_labels(l)), "+
								"            {λk:num. 0}))"),
						a.Term("2 * k + 3 * (i * (s + 1) + t) + 1"),
						a.Term("y"))))
			digit := a.Have(
				"Read the integer encoded by that label",
				"∃a:num. a < l ∧ y(2 * k + 3 * (i * (s + 1) + t) + 1) = number_label(a)",
				BySets(number))
			_, digitData := a.Unpack(digit)
			a.Do(By(
				index,
				packed,
				number,
				digitData,
				located,
				line,
				packedLabel,
				inputSlot,
				At(
					index_placement.LabelPackEval,
					a.Term("y"),
					a.Term("2 * k + 3 * (i * (s + 1) + t) + 1"),
					a.Term("0")),
				At(site_tensor.NumberLabelDef, a.Term("a"), a.Term("0"))))
		})
		packTarget := ctx.Lemma(Statement{
			Binders: "∀k s t L:num. " +
				"∀g:real. " +
				"∀Q:set(num → num). " +
				"∀h:(num → num). " +
				"∀r:prod(num → num, num → num).",
			Hypotheses: []string{
				"&0 < g ∧ " +
					"t < s ∧ " +
					"(∀i:num. i < 2 * k ⇒ h(i) < L) ∧ " +
					"(∀i:num. i < 2 * k ⇒ snd(r)(i) < L) ∧ " +
					"(∀i:num. i < 2 * k - 1 ⇒ fst(r)(i) < L)",
			},
			Conclusion: "(λi:num. " +
				"    number_label(COND(i < 2 * k, " +
				"            0, " +
				"            COND(i < 2 * k + 3 * (2 * k * (s + 1)), " +
				"                COND(rem(i - 2 * k, 3) = 1 ∧ rem(div(i - 2 * k, 3), s + 1) = t, " +
				"                    snd(r)(div(div(i - 2 * k, 3), s + 1)), " +
				"                    0), " +
				"                COND(i < 2 * k + 3 * (2 * k * (s + 1)) + 3 * ((2 * k - 1) * s), " +
				"                    COND(rem(i - (2 * k + 3 * (2 * k * (s + 1))), 3) = 1 ∧ " +
				"                        rem(div(i - (2 * k + 3 * (2 * k * (s + 1))), 3), s) = t, " +
				"                        fst(r)(div(div(i - (2 * k + 3 * (2 * k * (s + 1))), 3), s)), " +
				"                        0), " +
				"                    COND(i < " +
				"                        2 * k + " +
				"                        3 * (2 * k * (s + 1)) + " +
				"                        3 * ((2 * k - 1) * s) + " +
				"                        3 * (2 * k * s), " +
				"                        COND(rem(i - (2 * k + 3 * (2 * k * (s + 1)) + 3 * ((2 * k - 1) * s)), " +
				"                                3) = " +
				"                            1 ∧ " +
				"                            rem(div(i - " +
				"                                    (2 * k + 3 * (2 * k * (s + 1)) + 3 * ((2 * k - 1) * s)), " +
				"                                    3), " +
				"                                s) = " +
				"                            t, " +
				"                            h(div(div(i - " +
				"                                        (2 * k + " +
				"                                            3 * (2 * k * (s + 1)) + " +
				"                                            3 * ((2 * k - 1) * s)), " +
				"                                        3), " +
				"                                    s)), " +
				"                            0), " +
				"                        0)))))) ∈ " +
				"indexed_functions({i:num | " +
				"        (λi:num. " +
				"            COND(i < 2 * k, " +
				"                depth_site(&0), " +
				"                COND(i < 2 * k + 3 * (2 * k * (s + 1)), " +
				"                    COND(rem(i - 2 * k, 3) = 1, " +
				"                        depth_site(&(rem(div(i - 2 * k, 3), s + 1) + 1) * g), " +
				"                        depth_site(&0)), " +
				"                    COND(i < 2 * k + 3 * (2 * k * (s + 1)) + 3 * ((2 * k - 1) * s), " +
				"                        COND(rem(i - (2 * k + 3 * (2 * k * (s + 1))), 3) = 1, " +
				"                            depth_site( " +
				"                                &(rem(div(i - (2 * k + 3 * (2 * k * (s + 1))), 3), s) + 1) * " +
				"                                g), " +
				"                            depth_site(&0)), " +
				"                        COND(i < " +
				"                            2 * k + " +
				"                            3 * (2 * k * (s + 1)) + " +
				"                            3 * ((2 * k - 1) * s) + " +
				"                            3 * (2 * k * s), " +
				"                            COND(rem(i - " +
				"                                    (2 * k + 3 * (2 * k * (s + 1)) + 3 * ((2 * k - 1) * s)), " +
				"                                    3) = " +
				"                                1, " +
				"                                depth_site(&(rem(div(i - " +
				"                                                (2 * k + " +
				"                                                    3 * (2 * k * (s + 1)) + " +
				"                                                    3 * ((2 * k - 1) * s)), " +
				"                                                3), " +
				"                                            s) + " +
				"                                        1) * " +
				"                                    g), " +
				"                                depth_site(&0)), " +
				"                            depth_site(&0))))))(i) = " +
				"        depth_site(&(t + 1) * g)}, " +
				"    λj:num. λk:num. 0, " +
				"    λi:num. " +
				"        COND(i < 2 * k, " +
				"            Q, " +
				"            COND(i < 2 * k + 3 * (2 * k * (s + 1)), " +
				"                COND(rem(i - 2 * k, 3) = 0, Q, number_labels(L)), " +
				"                COND(i < 2 * k + 3 * (2 * k * (s + 1)) + 3 * ((2 * k - 1) * s), " +
				"                    COND(rem(i - (2 * k + 3 * (2 * k * (s + 1))), 3) = 0, Q, number_labels(L)), " +
				"                    COND(i < " +
				"                        2 * k + " +
				"                        3 * (2 * k * (s + 1)) + " +
				"                        3 * ((2 * k - 1) * s) + " +
				"                        3 * (2 * k * s), " +
				"                        COND(rem(i - (2 * k + 3 * (2 * k * (s + 1)) + 3 * ((2 * k - 1) * s)), " +
				"                                3) = " +
				"                            0, " +
				"                            Q, " +
				"                            number_labels(L)), " +
				"                        {λk:num. 0})))))",
		}, func(
			a *Argument,
			k, s, t, L *Expr[Nat],
			g *Expr[Real],
			Q *Expr[Set[Fun[Nat, Nat]]],
			h *Arrow[Nat, Nat],
			r *Expr[Prod[Fun[Nat, Nat], Fun[Nat, Nat]]],
			line Fact) {

			bounds := a.Conjuncts(
				line,
				"The depth step is positive",
				"The line is active",
				"The residual exponents fit",
				"The input powers fit",
				"The output powers fit")
			distinctDepths := a.Simplified(GroupPremises(bounds[0], At(DistinctDepths, g)))
			typed := a.Have(
				"Every coordinate has the required label and vanishes away from the selected depth",
				"∀i:num. "+
					"    ((λi:num. "+
					"            COND(i < 2 * k, "+
					"                depth_site(&0), "+
					"                COND(i < 2 * k + 3 * (2 * k * (s + 1)), "+
					"                    COND(rem(i - 2 * k, 3) = 1, "+
					"                        depth_site(&(rem(div(i - 2 * k, 3), s + 1) + 1) * g), "+
					"                        depth_site(&0)), "+
					"                    COND(i < 2 * k + 3 * (2 * k * (s + 1)) + 3 * ((2 * k - 1) * s), "+
					"                        COND(rem(i - (2 * k + 3 * (2 * k * (s + 1))), 3) = 1, "+
					"                            depth_site( "+
					"                                &(rem(div(i - (2 * k + 3 * (2 * k * (s + 1))), 3), s) + 1) * "+
					"                                g), "+
					"                            depth_site(&0)), "+
					"                        COND(i < "+
					"                            2 * k + "+
					"                            3 * (2 * k * (s + 1)) + "+
					"                            3 * ((2 * k - 1) * s) + "+
					"                            3 * (2 * k * s), "+
					"                            COND(rem(i - "+
					"                                    (2 * k + 3 * (2 * k * (s + 1)) + 3 * ((2 * k - 1) * s)), "+
					"                                    3) = "+
					"                                1, "+
					"                                depth_site(&(rem(div(i - "+
					"                                                (2 * k + "+
					"                                                    3 * (2 * k * (s + 1)) + "+
					"                                                    3 * ((2 * k - 1) * s)), "+
					"                                                3), "+
					"                                            s) + "+
					"                                        1) * "+
					"                                    g), "+
					"                                depth_site(&0)), "+
					"                            depth_site(&0))))))(i) = "+
					"        depth_site(&(t + 1) * g) ⇒ "+
					"        (λi:num. "+
					"            number_label(COND(i < 2 * k, "+
					"                    0, "+
					"                    COND(i < 2 * k + 3 * (2 * k * (s + 1)), "+
					"                        COND(rem(i - 2 * k, 3) = 1 ∧ rem(div(i - 2 * k, 3), s + 1) = t, "+
					"                            snd(r)(div(div(i - 2 * k, 3), s + 1)), "+
					"                            0), "+
					"                        COND(i < 2 * k + 3 * (2 * k * (s + 1)) + 3 * ((2 * k - 1) * s), "+
					"                            COND(rem(i - (2 * k + 3 * (2 * k * (s + 1))), 3) = 1 ∧ "+
					"                                rem(div(i - (2 * k + 3 * (2 * k * (s + 1))), 3), s) = t, "+
					"                                fst(r)(div(div(i - (2 * k + 3 * (2 * k * (s + 1))), 3), s)), "+
					"                                0), "+
					"                            COND(i < "+
					"                                2 * k + "+
					"                                3 * (2 * k * (s + 1)) + "+
					"                                3 * ((2 * k - 1) * s) + "+
					"                                3 * (2 * k * s), "+
					"                                COND(rem(i - "+
					"                                        (2 * k + "+
					"                                            3 * (2 * k * (s + 1)) + "+
					"                                            3 * ((2 * k - 1) * s)), "+
					"                                        3) = "+
					"                                    1 ∧ "+
					"                                    rem(div(i - "+
					"                                            (2 * k + "+
					"                                                3 * (2 * k * (s + 1)) + "+
					"                                                3 * ((2 * k - 1) * s)), "+
					"                                            3), "+
					"                                        s) = "+
					"                                    t, "+
					"                                    h(div(div(i - "+
					"                                                (2 * k + "+
					"                                                    3 * (2 * k * (s + 1)) + "+
					"                                                    3 * ((2 * k - 1) * s)), "+
					"                                                3), "+
					"                                            s)), "+
					"                                    0), "+
					"                                0))))))(i) ∈ "+
					"        (λi:num. "+
					"            COND(i < 2 * k, "+
					"                Q, "+
					"                COND(i < 2 * k + 3 * (2 * k * (s + 1)), "+
					"                    COND(rem(i - 2 * k, 3) = 0, Q, number_labels(L)), "+
					"                    COND(i < 2 * k + 3 * (2 * k * (s + 1)) + 3 * ((2 * k - 1) * s), "+
					"                        COND(rem(i - (2 * k + 3 * (2 * k * (s + 1))), 3) = 0, "+
					"                            Q, "+
					"                            number_labels(L)), "+
					"                        COND(i < "+
					"                            2 * k + "+
					"                            3 * (2 * k * (s + 1)) + "+
					"                            3 * ((2 * k - 1) * s) + "+
					"                            3 * (2 * k * s), "+
					"                            COND(rem(i - "+
					"                                    (2 * k + 3 * (2 * k * (s + 1)) + 3 * ((2 * k - 1) * s)), "+
					"                                    3) = "+
					"                                0, "+
					"                                Q, "+
					"                                number_labels(L)), "+
					"                            {λk:num. 0})))))(i)) ∧ "+
					"    (¬((λi:num. "+
					"                COND(i < 2 * k, "+
					"                    depth_site(&0), "+
					"                    COND(i < 2 * k + 3 * (2 * k * (s + 1)), "+
					"                        COND(rem(i - 2 * k, 3) = 1, "+
					"                            depth_site(&(rem(div(i - 2 * k, 3), s + 1) + 1) * g), "+
					"                            depth_site(&0)), "+
					"                        COND(i < 2 * k + 3 * (2 * k * (s + 1)) + 3 * ((2 * k - 1) * s), "+
					"                            COND(rem(i - (2 * k + 3 * (2 * k * (s + 1))), 3) = 1, "+
					"                                depth_site(&( "+
					"                                        rem(div(i - (2 * k + 3 * (2 * k * (s + 1))), 3), s) + "+
					"                                        1) * "+
					"                                    g), "+
					"                                depth_site(&0)), "+
					"                            COND(i < "+
					"                                2 * k + "+
					"                                3 * (2 * k * (s + 1)) + "+
					"                                3 * ((2 * k - 1) * s) + "+
					"                                3 * (2 * k * s), "+
					"                                COND(rem(i - "+
					"                                        (2 * k + "+
					"                                            3 * (2 * k * (s + 1)) + "+
					"                                            3 * ((2 * k - 1) * s)), "+
					"                                        3) = "+
					"                                    1, "+
					"                                    depth_site(&(rem(div(i - "+
					"                                                    (2 * k + "+
					"                                                        3 * (2 * k * (s + 1)) + "+
					"                                                        3 * ((2 * k - 1) * s)), "+
					"                                                    3), "+
					"                                                s) + "+
					"                                            1) * "+
					"                                        g), "+
					"                                    depth_site(&0)), "+
					"                                depth_site(&0))))))(i) = "+
					"            depth_site(&(t + 1) * g)) ⇒ "+
					"        (λi:num. "+
					"            number_label(COND(i < 2 * k, "+
					"                    0, "+
					"                    COND(i < 2 * k + 3 * (2 * k * (s + 1)), "+
					"                        COND(rem(i - 2 * k, 3) = 1 ∧ rem(div(i - 2 * k, 3), s + 1) = t, "+
					"                            snd(r)(div(div(i - 2 * k, 3), s + 1)), "+
					"                            0), "+
					"                        COND(i < 2 * k + 3 * (2 * k * (s + 1)) + 3 * ((2 * k - 1) * s), "+
					"                            COND(rem(i - (2 * k + 3 * (2 * k * (s + 1))), 3) = 1 ∧ "+
					"                                rem(div(i - (2 * k + 3 * (2 * k * (s + 1))), 3), s) = t, "+
					"                                fst(r)(div(div(i - (2 * k + 3 * (2 * k * (s + 1))), 3), s)), "+
					"                                0), "+
					"                            COND(i < "+
					"                                2 * k + "+
					"                                3 * (2 * k * (s + 1)) + "+
					"                                3 * ((2 * k - 1) * s) + "+
					"                                3 * (2 * k * s), "+
					"                                COND(rem(i - "+
					"                                        (2 * k + "+
					"                                            3 * (2 * k * (s + 1)) + "+
					"                                            3 * ((2 * k - 1) * s)), "+
					"                                        3) = "+
					"                                    1 ∧ "+
					"                                    rem(div(i - "+
					"                                            (2 * k + "+
					"                                                3 * (2 * k * (s + 1)) + "+
					"                                                3 * ((2 * k - 1) * s)), "+
					"                                            3), "+
					"                                        s) = "+
					"                                    t, "+
					"                                    h(div(div(i - "+
					"                                                (2 * k + "+
					"                                                    3 * (2 * k * (s + 1)) + "+
					"                                                    3 * ((2 * k - 1) * s)), "+
					"                                                3), "+
					"                                            s)), "+
					"                                    0), "+
					"                                0))))))(i) = "+
					"        λk:num. 0)",
				Derive(func(a *Argument) {
					a.Fix()
					depths := a.Conjuncts(
						distinctDepths,
						"The depths are distinct from the origin",
						"Equal depths determine equal indices")
					zero := a.Have(
						"The label of zero is the default function",
						"number_label(0) = λk:num. 0",
						By(At(site_tensor.NumberLabelDef, a.Term("0"))))
					afterLetters := a.Unless(
						a.Term("i < 2 * k"),
						"An original letter lies at the origin",
						Given(func(a *Argument, inputLetter Fact) {
							a.Do(ByArith(
								depths[0],
								depths[1],
								bounds[2],
								bounds[3],
								bounds[4],
								inputLetter,
								bounds[1],
								zero,
								bounds[0],
								distinctDepths,
								line))
						}))

					afterInputs := a.Unless(
						a.Term("i < 2 * k + 3 * (2 * k * (s + 1))"),
						"Check an input slot",
						Given(func(a *Argument, inputQuery Fact) {
							indexInput := a.Have(
								"The input query index lies in its block",
								"div(i - 2 * k, 3) < 2 * k * (s + 1)",
								ByArith(
									afterLetters,
									inputQuery,
									bounds[1],
									At(nat_div_mod.Division, a.Term("i - 2 * k"), a.Term("3"))))
							letterInput := a.Have(
								"This block contains 2k groups",
								"div(div(i - 2 * k, 3), s + 1) < 2 * k",
								ByArith(
									indexInput,
									bounds[1],
									At(nat_div_mod.LessEqRightDivEq, a.Term("s + 1"), a.Term("div(i - 2 * k, 3)"), a.Term("2 * k"))))
							numberInput := a.Have(
								"The selected input entry is a number label",
								"number_label(snd(r)(div(div(i - 2 * k, 3), s + 1))) ∈ number_labels(L)",
								BySets(At(bounds[3], a.Term("div(div(i - 2 * k, 3), s + 1)")), letterInput))
							depthInput := a.Have(
								"The input depth agrees exactly at this line",
								"depth_site(&(rem(div(i - 2 * k, 3), s + 1) + 1) * g) = depth_site(&(t + 1) * g) ⇔ "+
									"rem(div(i - 2 * k, 3), s + 1) = t",
								By(At(depths[1], a.Term("rem(div(i - 2 * k, 3), s + 1)"), t)))
							a.Cases(a.Term("rem(i - 2 * k, 3) = 1 ∧ rem(div(i - 2 * k, 3), s + 1) = t"))
							a.When(
								"The slot reads this line",
								func(a *Argument, activeInput Fact) {
									a.Do(ByArith(
										afterLetters,
										activeInput,
										inputQuery,
										zero,
										numberInput,
										At(depths[0], t),
										depthInput))
								})
							a.Otherwise(
								"The slot does not read this line",
								func(a *Argument, notActiveInput Fact) {
									a.Cases(a.Term("rem(i - 2 * k, 3) = 1"))
									a.When(
										"This depth differs from the chosen one",
										func(a *Argument, atInputDepth Fact) {
											a.Do(By(afterLetters, notActiveInput, atInputDepth, At(depths[0], t), zero, inputQuery, depthInput))
										})
									a.Otherwise(
										"The slot sits at the origin",
										func(a *Argument, notAtInputDepth Fact) {
											a.Do(By(
												afterLetters,
												notActiveInput,
												notAtInputDepth,
												At(depths[0], t),
												zero,
												inputQuery,
												depthInput))
										})
								})
						}))

					afterOutputs := a.Unless(
						a.Term("i < 2 * k + 3 * (2 * k * (s + 1)) + 3 * ((2 * k - 1) * s)"),
						"Check an output slot",
						Given(func(a *Argument, outputQuery Fact) {
							indexOutput := a.Have(
								"The output query index lies in its block",
								"div(i - (2 * k + 3 * (2 * k * (s + 1))), 3) < (2 * k - 1) * s",
								ByArith(
									afterLetters,
									outputQuery,
									bounds[1],
									afterInputs,
									At(nat_div_mod.Division, a.Term("i - (2 * k + 3 * (2 * k * (s + 1)))"), a.Term("3"))))
							letterOutput := a.Have(
								"This block contains 2k minus one groups",
								"div(div(i - (2 * k + 3 * (2 * k * (s + 1))), 3), s) < 2 * k - 1",
								ByArith(
									indexOutput,
									bounds[1],
									At(
										nat_div_mod.LessEqRightDivEq,
										s,
										a.Term("div(i - (2 * k + 3 * (2 * k * (s + 1))), 3)"),
										a.Term("2 * k - 1"))))
							numberOutput := a.Have(
								"The selected output entry is a number label",
								"number_label(fst(r)(div(div(i - (2 * k + 3 * (2 * k * (s + 1))), 3), s))) ∈ number_labels(L)",
								BySets(At(bounds[4], a.Term("div(div(i - (2 * k + 3 * (2 * k * (s + 1))), 3), s)")), letterOutput))
							depthOutput := a.Have(
								"The output depth agrees exactly at this line",
								"depth_site(&(rem(div(i - (2 * k + 3 * (2 * k * (s + 1))), 3), s) + 1) * g) = "+
									"depth_site(&(t + 1) * g) ⇔ "+
									"rem(div(i - (2 * k + 3 * (2 * k * (s + 1))), 3), s) = t",
								By(At(depths[1], a.Term("rem(div(i - (2 * k + 3 * (2 * k * (s + 1))), 3), s)"), t)))
							a.Cases(a.Term(
								"rem(i - (2 * k + 3 * (2 * k * (s + 1))), 3) = 1 ∧ " +
									"rem(div(i - (2 * k + 3 * (2 * k * (s + 1))), 3), s) = t"))
							a.When(
								"The slot reads this line",
								func(a *Argument, activeOutput Fact) {
									a.Do(ByArith(
										afterLetters,
										afterInputs,
										activeOutput,
										outputQuery,
										zero,
										numberOutput,
										At(depths[0], t),
										depthOutput))
								})
							a.Otherwise(
								"The slot does not read this line",
								func(a *Argument, notActiveOutput Fact) {
									a.Cases(a.Term("rem(i - (2 * k + 3 * (2 * k * (s + 1))), 3) = 1"))
									a.When(
										"This depth differs from the chosen one",
										func(a *Argument, atOutputDepth Fact) {
											a.Do(By(
												afterLetters,
												afterInputs,
												notActiveOutput,
												atOutputDepth,
												At(depths[0], t),
												zero,
												outputQuery,
												depthOutput))
										})
									a.Otherwise(
										"The slot sits at the origin",
										func(a *Argument, notAtOutputDepth Fact) {
											a.Do(By(
												afterLetters,
												afterInputs,
												notActiveOutput,
												notAtOutputDepth,
												At(depths[0], t),
												zero,
												outputQuery,
												depthOutput))
										})
								})
						}))

					afterSeeds := a.Unless(
						a.Term("i < 2 * k + 3 * (2 * k * (s + 1)) + 3 * ((2 * k - 1) * s) + 3 * (2 * k * s)"),
						"Check an auxiliary slot",
						Given(func(a *Argument, seedQuery Fact) {
							indexSeed := a.Have(
								"The auxiliary query index lies in its block",
								"div(i - (2 * k + 3 * (2 * k * (s + 1)) + 3 * ((2 * k - 1) * s)), 3) < 2 * k * s",
								ByArith(
									afterLetters,
									seedQuery,
									bounds[1],
									afterInputs,
									afterOutputs,
									At(
										nat_div_mod.Division,
										a.Term("i - (2 * k + 3 * (2 * k * (s + 1)) + 3 * ((2 * k - 1) * s))"),
										a.Term("3"))))
							letterSeed := a.Have(
								"This block contains 2k groups",
								"div(div(i - (2 * k + 3 * (2 * k * (s + 1)) + 3 * ((2 * k - 1) * s)), 3), s) < 2 * k",
								ByArith(
									indexSeed,
									bounds[1],
									At(
										nat_div_mod.LessEqRightDivEq,
										s,
										a.Term("div(i - (2 * k + 3 * (2 * k * (s + 1)) + 3 * ((2 * k - 1) * s)), 3)"),
										a.Term("2 * k"))))
							numberSeed := a.Have(
								"The selected auxiliary entry is a number label",
								"number_label(h(div(div(i - (2 * k + 3 * (2 * k * (s + 1)) + 3 * ((2 * k - 1) * s)), 3), s))) ∈ "+
									"number_labels(L)",
								BySets(
									At(
										bounds[2], a.Term("div(div(i - (2 * k + 3 * (2 * k * (s + 1)) + 3 * ((2 * k - 1) * s)), 3), s)")),
									letterSeed))
							depthSeed := a.Have(
								"The auxiliary depth agrees exactly at this line",
								"depth_site( "+
									"    &(rem(div(i - (2 * k + 3 * (2 * k * (s + 1)) + 3 * ((2 * k - 1) * s)), 3), s) + 1) * g) = "+
									"depth_site(&(t + 1) * g) ⇔ "+
									"rem(div(i - (2 * k + 3 * (2 * k * (s + 1)) + 3 * ((2 * k - 1) * s)), 3), s) = t",
								By(At(
									depths[1],
									a.Term("rem(div(i - (2 * k + 3 * (2 * k * (s + 1)) + 3 * ((2 * k - 1) * s)), 3), s)"),
									t)))
							a.Cases(a.Term(
								"rem(i - (2 * k + 3 * (2 * k * (s + 1)) + 3 * ((2 * k - 1) * s)), 3) = 1 ∧ " +
									"rem(div(i - (2 * k + 3 * (2 * k * (s + 1)) + 3 * ((2 * k - 1) * s)), 3), s) = t"))
							a.When(
								"The slot reads this line",
								func(a *Argument, activeSeed Fact) {
									a.Do(ByArith(
										afterLetters,
										afterInputs,
										afterOutputs,
										activeSeed,
										seedQuery,
										zero,
										numberSeed,
										At(depths[0], t),
										depthSeed))
								})
							a.Otherwise(
								"The slot does not read this line",
								func(a *Argument, notActiveSeed Fact) {
									a.Cases(a.Term("rem(i - (2 * k + 3 * (2 * k * (s + 1)) + 3 * ((2 * k - 1) * s)), 3) = 1"))
									a.When(
										"This depth differs from the chosen one",
										func(a *Argument, atSeedDepth Fact) {
											a.Do(By(
												afterLetters,
												afterInputs,
												afterOutputs,
												notActiveSeed,
												atSeedDepth,
												At(depths[0], t),
												zero,
												seedQuery,
												depthSeed))
										})
									a.Otherwise(
										"The slot sits at the origin",
										func(a *Argument, notAtSeedDepth Fact) {
											a.Do(By(
												afterLetters,
												afterInputs,
												afterOutputs,
												notActiveSeed,
												notAtSeedDepth,
												At(depths[0], t),
												zero,
												seedQuery,
												depthSeed))
										})
								})
						}))

					a.Do(ByArith(
						afterLetters,
						afterInputs,
						afterOutputs,
						afterSeeds,
						depths[0],
						depths[1],
						bounds[2],
						bounds[3],
						bounds[4],
						bounds[1],
						zero,
						bounds[0],
						distinctDepths,
						line))
				}))
			packed := a.Have(
				"Restrict the label function to the slots at this depth",
				"(∀i:num. "+
					"    (λi:num. "+
					"        COND(i < 2 * k, "+
					"            depth_site(&0), "+
					"            COND(i < 2 * k + 3 * (2 * k * (s + 1)), "+
					"                COND(rem(i - 2 * k, 3) = 1, "+
					"                    depth_site(&(rem(div(i - 2 * k, 3), s + 1) + 1) * g), "+
					"                    depth_site(&0)), "+
					"                COND(i < 2 * k + 3 * (2 * k * (s + 1)) + 3 * ((2 * k - 1) * s), "+
					"                    COND(rem(i - (2 * k + 3 * (2 * k * (s + 1))), 3) = 1, "+
					"                        depth_site( "+
					"                            &(rem(div(i - (2 * k + 3 * (2 * k * (s + 1))), 3), s) + 1) * g), "+
					"                        depth_site(&0)), "+
					"                    COND(i < "+
					"                        2 * k + "+
					"                        3 * (2 * k * (s + 1)) + "+
					"                        3 * ((2 * k - 1) * s) + "+
					"                        3 * (2 * k * s), "+
					"                        COND(rem(i - (2 * k + 3 * (2 * k * (s + 1)) + 3 * ((2 * k - 1) * s)), "+
					"                                3) = "+
					"                            1, "+
					"                            depth_site(&(rem(div(i - "+
					"                                            (2 * k + "+
					"                                                3 * (2 * k * (s + 1)) + "+
					"                                                3 * ((2 * k - 1) * s)), "+
					"                                            3), "+
					"                                        s) + "+
					"                                    1) * "+
					"                                g), "+
					"                            depth_site(&0)), "+
					"                        depth_site(&0))))))(i) = "+
					"    depth_site(&(t + 1) * g) ⇒ "+
					"    (λi:num. "+
					"        number_label(COND(i < 2 * k, "+
					"                0, "+
					"                COND(i < 2 * k + 3 * (2 * k * (s + 1)), "+
					"                    COND(rem(i - 2 * k, 3) = 1 ∧ rem(div(i - 2 * k, 3), s + 1) = t, "+
					"                        snd(r)(div(div(i - 2 * k, 3), s + 1)), "+
					"                        0), "+
					"                    COND(i < 2 * k + 3 * (2 * k * (s + 1)) + 3 * ((2 * k - 1) * s), "+
					"                        COND(rem(i - (2 * k + 3 * (2 * k * (s + 1))), 3) = 1 ∧ "+
					"                            rem(div(i - (2 * k + 3 * (2 * k * (s + 1))), 3), s) = t, "+
					"                            fst(r)(div(div(i - (2 * k + 3 * (2 * k * (s + 1))), 3), s)), "+
					"                            0), "+
					"                        COND(i < "+
					"                            2 * k + "+
					"                            3 * (2 * k * (s + 1)) + "+
					"                            3 * ((2 * k - 1) * s) + "+
					"                            3 * (2 * k * s), "+
					"                            COND(rem(i - "+
					"                                    (2 * k + 3 * (2 * k * (s + 1)) + 3 * ((2 * k - 1) * s)), "+
					"                                    3) = "+
					"                                1 ∧ "+
					"                                rem(div(i - "+
					"                                        (2 * k + "+
					"                                            3 * (2 * k * (s + 1)) + "+
					"                                            3 * ((2 * k - 1) * s)), "+
					"                                        3), "+
					"                                    s) = "+
					"                                t, "+
					"                                h(div(div(i - "+
					"                                            (2 * k + "+
					"                                                3 * (2 * k * (s + 1)) + "+
					"                                                3 * ((2 * k - 1) * s)), "+
					"                                            3), "+
					"                                        s)), "+
					"                                0), "+
					"                            0))))))(i) ∈ "+
					"    (λi:num. "+
					"        COND(i < 2 * k, "+
					"            Q, "+
					"            COND(i < 2 * k + 3 * (2 * k * (s + 1)), "+
					"                COND(rem(i - 2 * k, 3) = 0, Q, number_labels(L)), "+
					"                COND(i < 2 * k + 3 * (2 * k * (s + 1)) + 3 * ((2 * k - 1) * s), "+
					"                    COND(rem(i - (2 * k + 3 * (2 * k * (s + 1))), 3) = 0, Q, number_labels(L)), "+
					"                    COND(i < "+
					"                        2 * k + "+
					"                        3 * (2 * k * (s + 1)) + "+
					"                        3 * ((2 * k - 1) * s) + "+
					"                        3 * (2 * k * s), "+
					"                        COND(rem(i - (2 * k + 3 * (2 * k * (s + 1)) + 3 * ((2 * k - 1) * s)), "+
					"                                3) = "+
					"                            0, "+
					"                            Q, "+
					"                            number_labels(L)), "+
					"                        {λk:num. 0})))))(i)) ∧ "+
					"(∀i:num. "+
					"    ¬((λi:num. "+
					"            COND(i < 2 * k, "+
					"                depth_site(&0), "+
					"                COND(i < 2 * k + 3 * (2 * k * (s + 1)), "+
					"                    COND(rem(i - 2 * k, 3) = 1, "+
					"                        depth_site(&(rem(div(i - 2 * k, 3), s + 1) + 1) * g), "+
					"                        depth_site(&0)), "+
					"                    COND(i < 2 * k + 3 * (2 * k * (s + 1)) + 3 * ((2 * k - 1) * s), "+
					"                        COND(rem(i - (2 * k + 3 * (2 * k * (s + 1))), 3) = 1, "+
					"                            depth_site( "+
					"                                &(rem(div(i - (2 * k + 3 * (2 * k * (s + 1))), 3), s) + 1) * "+
					"                                g), "+
					"                            depth_site(&0)), "+
					"                        COND(i < "+
					"                            2 * k + "+
					"                            3 * (2 * k * (s + 1)) + "+
					"                            3 * ((2 * k - 1) * s) + "+
					"                            3 * (2 * k * s), "+
					"                            COND(rem(i - "+
					"                                    (2 * k + 3 * (2 * k * (s + 1)) + 3 * ((2 * k - 1) * s)), "+
					"                                    3) = "+
					"                                1, "+
					"                                depth_site(&(rem(div(i - "+
					"                                                (2 * k + "+
					"                                                    3 * (2 * k * (s + 1)) + "+
					"                                                    3 * ((2 * k - 1) * s)), "+
					"                                                3), "+
					"                                            s) + "+
					"                                        1) * "+
					"                                    g), "+
					"                                depth_site(&0)), "+
					"                            depth_site(&0))))))(i) = "+
					"        depth_site(&(t + 1) * g)) ⇒ "+
					"    (λi:num. "+
					"        number_label(COND(i < 2 * k, "+
					"                0, "+
					"                COND(i < 2 * k + 3 * (2 * k * (s + 1)), "+
					"                    COND(rem(i - 2 * k, 3) = 1 ∧ rem(div(i - 2 * k, 3), s + 1) = t, "+
					"                        snd(r)(div(div(i - 2 * k, 3), s + 1)), "+
					"                        0), "+
					"                    COND(i < 2 * k + 3 * (2 * k * (s + 1)) + 3 * ((2 * k - 1) * s), "+
					"                        COND(rem(i - (2 * k + 3 * (2 * k * (s + 1))), 3) = 1 ∧ "+
					"                            rem(div(i - (2 * k + 3 * (2 * k * (s + 1))), 3), s) = t, "+
					"                            fst(r)(div(div(i - (2 * k + 3 * (2 * k * (s + 1))), 3), s)), "+
					"                            0), "+
					"                        COND(i < "+
					"                            2 * k + "+
					"                            3 * (2 * k * (s + 1)) + "+
					"                            3 * ((2 * k - 1) * s) + "+
					"                            3 * (2 * k * s), "+
					"                            COND(rem(i - "+
					"                                    (2 * k + 3 * (2 * k * (s + 1)) + 3 * ((2 * k - 1) * s)), "+
					"                                    3) = "+
					"                                1 ∧ "+
					"                                rem(div(i - "+
					"                                        (2 * k + "+
					"                                            3 * (2 * k * (s + 1)) + "+
					"                                            3 * ((2 * k - 1) * s)), "+
					"                                        3), "+
					"                                    s) = "+
					"                                t, "+
					"                                h(div(div(i - "+
					"                                            (2 * k + "+
					"                                                3 * (2 * k * (s + 1)) + "+
					"                                                3 * ((2 * k - 1) * s)), "+
					"                                            3), "+
					"                                        s)), "+
					"                                0), "+
					"                            0))))))(i) = "+
					"    λk:num. 0)",
				By(typed))
			a.Do(BySets(
				packed,
				At(
					indexed_functions.IndexedFunctionsDef,
					a.Term(
						"{i:num | "+
							"    (λi:num. "+
							"        COND(i < 2 * k, "+
							"            depth_site(&0), "+
							"            COND(i < 2 * k + 3 * (2 * k * (s + 1)), "+
							"                COND(rem(i - 2 * k, 3) = 1, "+
							"                    depth_site(&(rem(div(i - 2 * k, 3), s + 1) + 1) * g), "+
							"                    depth_site(&0)), "+
							"                COND(i < 2 * k + 3 * (2 * k * (s + 1)) + 3 * ((2 * k - 1) * s), "+
							"                    COND(rem(i - (2 * k + 3 * (2 * k * (s + 1))), 3) = 1, "+
							"                        depth_site( "+
							"                            &(rem(div(i - (2 * k + 3 * (2 * k * (s + 1))), 3), s) + 1) * g), "+
							"                        depth_site(&0)), "+
							"                    COND(i < "+
							"                        2 * k + "+
							"                        3 * (2 * k * (s + 1)) + "+
							"                        3 * ((2 * k - 1) * s) + "+
							"                        3 * (2 * k * s), "+
							"                        COND(rem(i - (2 * k + 3 * (2 * k * (s + 1)) + 3 * ((2 * k - 1) * s)), "+
							"                                3) = "+
							"                            1, "+
							"                            depth_site(&(rem(div(i - "+
							"                                            (2 * k + "+
							"                                                3 * (2 * k * (s + 1)) + "+
							"                                                3 * ((2 * k - 1) * s)), "+
							"                                            3), "+
							"                                        s) + "+
							"                                    1) * "+
							"                                g), "+
							"                            depth_site(&0)), "+
							"                        depth_site(&0))))))(i) = "+
							"    depth_site(&(t + 1) * g)}"),
					a.Term("λj:num. λk:num. 0"),
					a.Term(
						"λi:num. "+
							"    COND(i < 2 * k, "+
							"        Q, "+
							"        COND(i < 2 * k + 3 * (2 * k * (s + 1)), "+
							"            COND(rem(i - 2 * k, 3) = 0, Q, number_labels(L)), "+
							"            COND(i < 2 * k + 3 * (2 * k * (s + 1)) + 3 * ((2 * k - 1) * s), "+
							"                COND(rem(i - (2 * k + 3 * (2 * k * (s + 1))), 3) = 0, Q, number_labels(L)), "+
							"                COND(i < "+
							"                    2 * k + 3 * (2 * k * (s + 1)) + 3 * ((2 * k - 1) * s) + 3 * (2 * k * s), "+
							"                    COND(rem(i - (2 * k + 3 * (2 * k * (s + 1)) + 3 * ((2 * k - 1) * s)), 3) = "+
							"                        0, "+
							"                        Q, "+
							"                        number_labels(L)), "+
							"                    {λk:num. 0}))))"))))
		})
		degreeBounds := ctx.Lemma(Statement{
			Binders: "∀k l L B:num. ∀p h:(num → num). ∀ζ:prod(num → num, num → num).",
			Hypotheses: []string{
				"0 < k ∧ " +
					"k * l < L ∧ " +
					"(∀i:num. i < 2 * k ⇒ p(i) < l) ∧ " +
					"(∀i:num. i < 2 * k ⇒ h(i) < l) ∧ " +
					"ζ ∈ " +
					"(λd:(num → num). " +
					"    set_cross(weak_compositions(2 * k - 1, " +
					"            (λp:(num → num). " +
					"                nat_min((λf:(num → num). Σ_{i<k} f(i))(p), " +
					"                    (λf:(num → num). Σ_{i<k} f(k + i))(p)) - " +
					"                B)(d)), " +
					"        {μ:num → num | " +
					"            μ ∈ monomials({i:num | i < 2 * k}) ∧ " +
					"            (λf:(num → num). Σ_{i<k} f(i))(μ) = " +
					"            (λf:(num → num). Σ_{i<k} f(i))(d) - " +
					"            (λp:(num → num). " +
					"                nat_min((λf:(num → num). Σ_{i<k} f(i))(p), " +
					"                    (λf:(num → num). Σ_{i<k} f(k + i))(p)) - " +
					"                B)(d) ∧ " +
					"            (λf:(num → num). Σ_{i<k} f(k + i))(μ) = " +
					"            (λf:(num → num). Σ_{i<k} f(k + i))(d) - " +
					"            (λp:(num → num). " +
					"                nat_min((λf:(num → num). Σ_{i<k} f(i))(p), " +
					"                    (λf:(num → num). Σ_{i<k} f(k + i))(p)) - " +
					"                B)(d)}))((λp:(num → num). λh:(num → num). λi:num. p(i) - h(i))(p, h))",
			},
			Conclusion: "(∀i:num. i < 2 * k ⇒ h(i) < L) ∧ " +
				"(∀i:num. i < 2 * k ⇒ snd(ζ)(i) < L) ∧ " +
				"(∀i:num. i < 2 * k - 1 ⇒ fst(ζ)(i) < L)",
		}, func(
			a *Argument,
			k, l, L, B *Expr[Nat],
			p, h *Arrow[Nat, Nat],
			ζ *Expr[Prod[Fun[Nat, Nat], Fun[Nat, Nat]]],
			bounds Fact) {

			given := a.Conjuncts(
				bounds,
				"The sector size is positive",
				"The enlarged level exceeds the total input bound",
				"The input powers satisfy their bound",
				"The residual powers satisfy their bound",
				"The degree pair occurs in the expansion")
			degrees := a.Have(
				"Read the weak composition and the remaining bidegree",
				"fst(ζ) ∈ "+
					"weak_compositions(2 * k - 1, "+
					"    nat_min(Σ_{i<k} (p(i) - h(i)), Σ_{i<k} (p(k + i) - h(k + i))) - B) ∧ "+
					"snd(ζ) ∈ "+
					"{μ:num → num | "+
					"    μ ∈ monomials({i:num | i < 2 * k}) ∧ "+
					"    Σ_{i<k} μ(i) = "+
					"    Σ_{i<k} (p(i) - h(i)) - "+
					"    (nat_min(Σ_{i<k} (p(i) - h(i)), Σ_{i<k} (p(k + i) - h(k + i))) - B) ∧ "+
					"    Σ_{i<k} μ(k + i) = "+
					"    Σ_{i<k} (p(k + i) - h(k + i)) - "+
					"    (nat_min(Σ_{i<k} (p(i) - h(i)), Σ_{i<k} (p(k + i) - h(k + i))) - B)}",
				By(

					given[4],
					At(
						set_product.InCrossProjections,
						a.Term(
							"weak_compositions(2 * k - 1, nat_min(Σ_{i<k} (p(i) - h(i)), Σ_{i<k} (p(k + i) - h(k + i))) - B)"),
						a.Term(
							"{μ:num → num | "+
								"    μ ∈ monomials({i:num | i < 2 * k}) ∧ "+
								"    Σ_{i<k} μ(i) = "+
								"    Σ_{i<k} (p(i) - h(i)) - "+
								"    (nat_min(Σ_{i<k} (p(i) - h(i)), Σ_{i<k} (p(k + i) - h(k + i))) - B) ∧ "+
								"    Σ_{i<k} μ(k + i) = "+
								"    Σ_{i<k} (p(k + i) - h(k + i)) - "+
								"    (nat_min(Σ_{i<k} (p(i) - h(i)), Σ_{i<k} (p(k + i) - h(k + i))) - B)}"),
						ζ)))
			pair := a.Conjuncts(
				degrees,
				"The first exponent is a weak composition",
				"The other exponent has the remaining bidegree")
			size := a.Have(
				"Each individual input bound fits inside the total bound",
				"l ≤ k * l",
				ByArith(given[0], At(nat_order.LessEqMulNonzero, l, k)))
			leftBound := a.Have(
				"The input level bounds each exponent in the first sector",
				"∀i:num. i < k ⇒ p(i) - h(i) ≤ l",
				ByArith(given[2]))
			leftSum := a.Have(
				"Sum over the first sector",
				"Σ_{i<k} (p(i) - h(i)) ≤ k * l",
				By(leftBound, given[3], given[2], At(nat_sum.SumBelowBound, l, a.Term("λi:num. p(i) - h(i)"), k)))
			rightBound := a.Have(
				"The input level bounds each exponent in the second sector",
				"∀i:num. i < k ⇒ p(k + i) - h(k + i) ≤ l",
				Derive(func(a *Argument) {
					a.Fix()
					index := a.Assume()
					a.Do(ByArith(At(given[2], a.Term("k + i")), index))
				}))
			rightSum := a.Have(
				"Sum over the second sector",
				"Σ_{i<k} (p(k + i) - h(k + i)) ≤ k * l",
				By(

					leftBound,
					rightBound,
					given[3],
					given[2],
					At(nat_sum.SumBelowBound, l, a.Term("λi:num. p(k + i) - h(k + i)"), k)))
			degreeBound := a.Have(
				"The extracted degree fits the target level",
				"nat_min(Σ_{i<k} (p(i) - h(i)), Σ_{i<k} (p(k + i) - h(k + i))) - B < L",
				ByArith(
					leftSum,
					rightSum,
					given[1],
					At(nat_order.NatMinDef, a.Term("Σ_{i<k} (p(i) - h(i))"), a.Term("Σ_{i<k} (p(k + i) - h(k + i))"))))
			outputDegree := a.Have(
				"Sum the entries of the weak composition",
				"Σ_{i<2 * k - 1} fst(ζ)(i) = nat_min(Σ_{i<k} (p(i) - h(i)), Σ_{i<k} (p(k + i) - h(k + i))) - B",
				BySets(
					pair[0],
					At(
						weak_compositions.WeakCompositionsDef,
						a.Term("2 * k - 1"),
						a.Term("nat_min(Σ_{i<k} (p(i) - h(i)), Σ_{i<k} (p(k + i) - h(k + i))) - B"))))
			inputDegrees := a.Have(
				"Read the two residual degrees",
				"Σ_{i<k} snd(ζ)(i) = "+
					"Σ_{i<k} (p(i) - h(i)) - (nat_min(Σ_{i<k} (p(i) - h(i)), Σ_{i<k} (p(k + i) - h(k + i))) - B) ∧ "+
					"Σ_{i<k} snd(ζ)(k + i) = "+
					"Σ_{i<k} (p(k + i) - h(k + i)) - "+
					"(nat_min(Σ_{i<k} (p(i) - h(i)), Σ_{i<k} (p(k + i) - h(k + i))) - B)",
				BySets(pair[1]))
			outputEntry := a.Have(
				"Each output exponent is bounded by its total degree",
				"∀i:num. i < 2 * k - 1 ⇒ fst(ζ)(i) ≤ Σ_{r<2 * k - 1} fst(ζ)(r)",
				BySets(nat_sum.TermLeSum, num_segment.FiniteBelowStrict))
			firstEntry := a.Have(
				"The first residual degree bounds every exponent in its sector",
				"∀i:num. i < k ⇒ snd(ζ)(i) ≤ Σ_{i<k} snd(ζ)(i)",
				BySets(
					At(nat_sum.TermLeSum, a.Term("λi:num. snd(ζ)(i)"), a.Term("{i:num | i < k}")),
					num_segment.FiniteBelowStrict))
			secondEntry := a.Have(
				"Use the second residual degree for the second sector",
				"∀i:num. i < k ⇒ snd(ζ)(k + i) ≤ Σ_{i<k} snd(ζ)(k + i)",
				BySets(
					At(nat_sum.TermLeSum, a.Term("λi:num. snd(ζ)(k + i)"), a.Term("{i:num | i < k}")),
					num_segment.FiniteBelowStrict))
			a.Do(SplitConj(Case(
				"Bound the residual and input powers",
				Derive(func(a *Argument) {
					a.Do(SplitConj(Case(
						"Bound the residual exponents",
						ByArith(
							firstEntry,
							secondEntry,
							given[3],
							outputEntry,
							given[1],
							degreeBound,
							size,
							leftSum,
							rightSum,
							outputDegree,
							inputDegrees)), Case(
						"Bound the exponents in both sectors",
						Derive(func(a *Argument) {
							a.Fix()
							variable := a.Assume()
							a.Cases(a.Term("i < k"))
							a.When(
								"Use the first sector",
								func(a *Argument, condition Fact) {
									a.Do(ByArith(
										firstEntry,
										secondEntry,
										given[3],
										outputEntry,
										condition,
										variable,
										given[1],
										degreeBound,
										size,
										leftSum,
										rightSum,
										outputDegree,
										inputDegrees))
								})
							a.Otherwise(
								"Shift to the second sector",
								func(a *Argument, condition Fact) {
									shift := a.Have(
										"Reindex this variable in the second sector",
										"k + (i - k) = i ∧ i - k < k",
										ByArith(condition, variable))
									a.Do(ByArith(At(secondEntry, a.Term("i - k")), shift, given[1], rightSum, inputDegrees))
								})
						}))))
				})), Case(
				"Bound the output powers",
				ByArith(
					firstEntry,
					secondEntry,
					given[3],
					outputEntry,
					given[1],
					degreeBound,
					size,
					leftSum,
					rightSum,
					outputDegree,
					inputDegrees))))
		})
		return ctx.Theorem(headline, func(
			a *Argument,
			S *Expr[WindowSystem[D]],
			z *Expr[D],
			k, s *Expr[Nat],
			g *Expr[Real],
			B, l *Expr[Nat],
			V *Expr[ConeContext[blockScalar]],
			L *Expr[Nat],
			Dg *Arrow[Nat, Fun[Fun[Nat, Nat], SiteTensor[blockScalar, Fun[Nat, Real]]]],
			t *Expr[Nat],
			HP, LP *Expr[Set[Fun[Nat, Nat]]],
			PP *Arrow[Fun[Nat, Nat], Fun[Nat, Nat]],
			Φp *Arrow[Fun[Nat, Nat], Fun[Fun[Nat, Nat], Fun[Prod[Fun[Nat, Nat], Fun[Nat, Nat]], Fun[Nat, Nat]]]],
			e, v, h *Arrow[Nat, Nat],
			ζ *Expr[Prod[Fun[Nat, Nat], Fun[Nat, Nat]]],
			spacing, line, positive, level, residualDef, powersDef, tableDef, packDef, stageLabels Fact,
			assigned, label, residual, word Fact,
		) {
			// The legs, the depths, the counts and the words of the row written
			// out, as the lemmas above read them.
			powers := a.Simplified(powersDef, Fwd(ConvLegDef))
			table := a.Simplified(tableDef, Fwd(ConvLegCountDef), Fwd(ConvDepthDef))
			pack := a.Simplified(packDef, Fwd(ConvLegCountDef), Fwd(ConvOutputCountDef))
			labels := a.Simplified(
				stageLabels,
				Fwd(ConvLegCountDef),
				Fwd(ConvOutputCountDef),
				Fwd(ConvDepthDef))
			rowWord := a.Simplified(word, Fwd(ConvWordsDef), Fwd(ConvGainDef), Fwd(ConvBigradeDef))
			a.Do(Simp(Fwd(ConvDepthDef)))
			beforeGuard := a.Have(
				"The chosen line precedes the guard",
				"t < s + 1",
				ByArith(line))
			packedInput := a.Simplified(GroupPremises(
				spacing,
				beforeGuard,
				At(packedDegrees, k, s, t, l, g, a.Term("«residues»"))))
			degrees := a.Have(
				"Every input power fits the input level",
				"∀i:num. i < 2 * k ⇒ PP(v)(i) < l",
				Derive(func(a *Argument) {
					a.Do(powers.Rw())
					coordinate := a.Have(
						"Reinterpret the packed input label at this depth",
						"v ∈ "+
							"{label_pack(y) | "+
							"    y:num → num → num | "+
							"    y ∈ "+
							"    indexed_functions({i:num | "+
							"            (λi:num. "+
							"                COND(i < 2 * k, "+
							"                    depth_site(&0), "+
							"                    COND(i < 2 * k + 3 * (2 * k * (s + 1)), "+
							"                        COND(rem(i - 2 * k, 3) = 1, "+
							"                            depth_site(&(rem(div(i - 2 * k, 3), s + 1) + 1) * g), "+
							"                            depth_site(&0)), "+
							"                        depth_site(&0))))(i) = "+
							"            depth_site(&(t + 1) * g)}, "+
							"        λj:num. λk:num. 0, "+
							"        λi:num. "+
							"            COND(i < 2 * k, "+
							"                {number_label(a) | a:num | a ∈ S.ring(z).carrier}, "+
							"                COND(i < 2 * k + 3 * (2 * k * (s + 1)), "+
							"                    COND(rem(i - 2 * k, 3) = 0, "+
							"                        {number_label(a) | a:num | a ∈ S.ring(z).carrier}, "+
							"                        number_labels(l)), "+
							"                    {λk:num. 0})))}",
						By(table, label))
					a.Do(By(At(packedInput, a.Term("v")), coordinate))
				}))
			residualBound := a.Have(
				"All residual powers satisfy the input bound",
				"∀i:num. i < 2 * k ⇒ h(i) < l",
				BySets(residualDef, residual))
			packedBounds := a.Simplified(GroupPremises(
				residualBound,
				degrees,
				positive,
				level,
				rowWord,
				At(degreeBounds, k, l, L, B, a.Term("PP(v)"), a.Term("h"), a.Term("ζ"))))
			a.Do(pack.Rw())
			packed := a.Have(
				"The transformed coordinate has the required target format",
				"(λi:num. "+
					"    number_label(COND(i < 2 * k, "+
					"            0, "+
					"            COND(i < 2 * k + 3 * (2 * k * (s + 1)), "+
					"                COND(rem(i - 2 * k, 3) = 1 ∧ rem(div(i - 2 * k, 3), s + 1) = t, "+
					"                    snd(ζ)(div(div(i - 2 * k, 3), s + 1)), "+
					"                    0), "+
					"                COND(i < 2 * k + 3 * (2 * k * (s + 1)) + 3 * ((2 * k - 1) * s), "+
					"                    COND(rem(i - (2 * k + 3 * (2 * k * (s + 1))), 3) = 1 ∧ "+
					"                        rem(div(i - (2 * k + 3 * (2 * k * (s + 1))), 3), s) = t, "+
					"                        fst(ζ)(div(div(i - (2 * k + 3 * (2 * k * (s + 1))), 3), s)), "+
					"                        0), "+
					"                    COND(i < "+
					"                        2 * k + "+
					"                        3 * (2 * k * (s + 1)) + "+
					"                        3 * ((2 * k - 1) * s) + "+
					"                        3 * (2 * k * s), "+
					"                        COND(rem(i - (2 * k + 3 * (2 * k * (s + 1)) + 3 * ((2 * k - 1) * s)), "+
					"                                3) = "+
					"                            1 ∧ "+
					"                            rem(div(i - "+
					"                                    (2 * k + 3 * (2 * k * (s + 1)) + 3 * ((2 * k - 1) * s)), "+
					"                                    3), "+
					"                                s) = "+
					"                            t, "+
					"                            h(div(div(i - "+
					"                                        (2 * k + "+
					"                                            3 * (2 * k * (s + 1)) + "+
					"                                            3 * ((2 * k - 1) * s)), "+
					"                                        3), "+
					"                                    s)), "+
					"                            0), "+
					"                        0)))))) ∈ "+
					"indexed_functions({i:num | "+
					"        (λi:num. "+
					"            COND(i < 2 * k, "+
					"                depth_site(&0), "+
					"                COND(i < 2 * k + 3 * (2 * k * (s + 1)), "+
					"                    COND(rem(i - 2 * k, 3) = 1, "+
					"                        depth_site(&(rem(div(i - 2 * k, 3), s + 1) + 1) * g), "+
					"                        depth_site(&0)), "+
					"                    COND(i < 2 * k + 3 * (2 * k * (s + 1)) + 3 * ((2 * k - 1) * s), "+
					"                        COND(rem(i - (2 * k + 3 * (2 * k * (s + 1))), 3) = 1, "+
					"                            depth_site( "+
					"                                &(rem(div(i - (2 * k + 3 * (2 * k * (s + 1))), 3), s) + 1) * "+
					"                                g), "+
					"                            depth_site(&0)), "+
					"                        COND(i < "+
					"                            2 * k + "+
					"                            3 * (2 * k * (s + 1)) + "+
					"                            3 * ((2 * k - 1) * s) + "+
					"                            3 * (2 * k * s), "+
					"                            COND(rem(i - "+
					"                                    (2 * k + 3 * (2 * k * (s + 1)) + 3 * ((2 * k - 1) * s)), "+
					"                                    3) = "+
					"                                1, "+
					"                                depth_site(&(rem(div(i - "+
					"                                                (2 * k + "+
					"                                                    3 * (2 * k * (s + 1)) + "+
					"                                                    3 * ((2 * k - 1) * s)), "+
					"                                                3), "+
					"                                            s) + "+
					"                                        1) * "+
					"                                    g), "+
					"                                depth_site(&0)), "+
					"                            depth_site(&0))))))(i) = "+
					"        depth_site(&(t + 1) * g)}, "+
					"    λj:num. λk:num. 0, "+
					"    λi:num. "+
					"        COND(i < 2 * k, "+
					"            {number_label(a) | a:num | a ∈ S.ring(z).carrier}, "+
					"            COND(i < 2 * k + 3 * (2 * k * (s + 1)), "+
					"                COND(rem(i - 2 * k, 3) = 0, "+
					"                    {number_label(a) | a:num | a ∈ S.ring(z).carrier}, "+
					"                    number_labels(L)), "+
					"                COND(i < 2 * k + 3 * (2 * k * (s + 1)) + 3 * ((2 * k - 1) * s), "+
					"                    COND(rem(i - (2 * k + 3 * (2 * k * (s + 1))), 3) = 0, "+
					"                        {number_label(a) | a:num | a ∈ S.ring(z).carrier}, "+
					"                        number_labels(L)), "+
					"                    COND(i < "+
					"                        2 * k + "+
					"                        3 * (2 * k * (s + 1)) + "+
					"                        3 * ((2 * k - 1) * s) + "+
					"                        3 * (2 * k * s), "+
					"                        COND(rem(i - (2 * k + 3 * (2 * k * (s + 1)) + 3 * ((2 * k - 1) * s)), "+
					"                                3) = "+
					"                            0, "+
					"                            {number_label(a) | a:num | a ∈ S.ring(z).carrier}, "+
					"                            number_labels(L)), "+
					"                        {λk:num. 0})))))",
				By(
					line,
					spacing,
					At(
						packTarget,
						k,
						s,
						t,
						L,
						g,
						a.Term("{number_label(a) | a:num | a ∈ S.ring(z).carrier}"),
						a.Term("h"),
						a.Term("ζ")),
					packedBounds))
			representation := a.Have(
				"Use this coordinate to represent the target label",
				"∃w:(num → num → num). "+
					"    w ∈ "+
					"    indexed_functions({i:num | "+
					"            (λi:num. "+
					"                COND(i < 2 * k, "+
					"                    depth_site(&0), "+
					"                    COND(i < 2 * k + 3 * (2 * k * (s + 1)), "+
					"                        COND(rem(i - 2 * k, 3) = 1, "+
					"                            depth_site(&(rem(div(i - 2 * k, 3), s + 1) + 1) * g), "+
					"                            depth_site(&0)), "+
					"                        COND(i < 2 * k + 3 * (2 * k * (s + 1)) + 3 * ((2 * k - 1) * s), "+
					"                            COND(rem(i - (2 * k + 3 * (2 * k * (s + 1))), 3) = 1, "+
					"                                depth_site(&( "+
					"                                        rem(div(i - (2 * k + 3 * (2 * k * (s + 1))), 3), s) + "+
					"                                        1) * "+
					"                                    g), "+
					"                                depth_site(&0)), "+
					"                            COND(i < "+
					"                                2 * k + "+
					"                                3 * (2 * k * (s + 1)) + "+
					"                                3 * ((2 * k - 1) * s) + "+
					"                                3 * (2 * k * s), "+
					"                                COND(rem(i - "+
					"                                        (2 * k + "+
					"                                            3 * (2 * k * (s + 1)) + "+
					"                                            3 * ((2 * k - 1) * s)), "+
					"                                        3) = "+
					"                                    1, "+
					"                                    depth_site(&(rem(div(i - "+
					"                                                    (2 * k + "+
					"                                                        3 * (2 * k * (s + 1)) + "+
					"                                                        3 * ((2 * k - 1) * s)), "+
					"                                                    3), "+
					"                                                s) + "+
					"                                            1) * "+
					"                                        g), "+
					"                                    depth_site(&0)), "+
					"                                depth_site(&0))))))(i) = "+
					"            depth_site(&(t + 1) * g)}, "+
					"        λj:num. λk:num. 0, "+
					"        λi:num. "+
					"            COND(i < 2 * k, "+
					"                {number_label(a) | a:num | a ∈ S.ring(z).carrier}, "+
					"                COND(i < 2 * k + 3 * (2 * k * (s + 1)), "+
					"                    COND(rem(i - 2 * k, 3) = 0, "+
					"                        {number_label(a) | a:num | a ∈ S.ring(z).carrier}, "+
					"                        number_labels(L)), "+
					"                    COND(i < 2 * k + 3 * (2 * k * (s + 1)) + 3 * ((2 * k - 1) * s), "+
					"                        COND(rem(i - (2 * k + 3 * (2 * k * (s + 1))), 3) = 0, "+
					"                            {number_label(a) | a:num | a ∈ S.ring(z).carrier}, "+
					"                            number_labels(L)), "+
					"                        COND(i < "+
					"                            2 * k + "+
					"                            3 * (2 * k * (s + 1)) + "+
					"                            3 * ((2 * k - 1) * s) + "+
					"                            3 * (2 * k * s), "+
					"                            COND(rem(i - "+
					"                                    (2 * k + 3 * (2 * k * (s + 1)) + 3 * ((2 * k - 1) * s)), "+
					"                                    3) = "+
					"                                0, "+
					"                                {number_label(a) | a:num | a ∈ S.ring(z).carrier}, "+
					"                                number_labels(L)), "+
					"                            {λk:num. 0}))))) ∧ "+
					"    label_pack(λi:num. "+
					"            number_label(COND(i < 2 * k, "+
					"                    0, "+
					"                    COND(i < 2 * k + 3 * (2 * k * (s + 1)), "+
					"                        COND(rem(i - 2 * k, 3) = 1 ∧ rem(div(i - 2 * k, 3), s + 1) = t, "+
					"                            snd(ζ)(div(div(i - 2 * k, 3), s + 1)), "+
					"                            0), "+
					"                        COND(i < 2 * k + 3 * (2 * k * (s + 1)) + 3 * ((2 * k - 1) * s), "+
					"                            COND(rem(i - (2 * k + 3 * (2 * k * (s + 1))), 3) = 1 ∧ "+
					"                                rem(div(i - (2 * k + 3 * (2 * k * (s + 1))), 3), s) = t, "+
					"                                fst(ζ)(div(div(i - (2 * k + 3 * (2 * k * (s + 1))), 3), s)), "+
					"                                0), "+
					"                            COND(i < "+
					"                                2 * k + "+
					"                                3 * (2 * k * (s + 1)) + "+
					"                                3 * ((2 * k - 1) * s) + "+
					"                                3 * (2 * k * s), "+
					"                                COND(rem(i - "+
					"                                        (2 * k + "+
					"                                            3 * (2 * k * (s + 1)) + "+
					"                                            3 * ((2 * k - 1) * s)), "+
					"                                        3) = "+
					"                                    1 ∧ "+
					"                                    rem(div(i - "+
					"                                            (2 * k + "+
					"                                                3 * (2 * k * (s + 1)) + "+
					"                                                3 * ((2 * k - 1) * s)), "+
					"                                            3), "+
					"                                        s) = "+
					"                                    t, "+
					"                                    h(div(div(i - "+
					"                                                (2 * k + "+
					"                                                    3 * (2 * k * (s + 1)) + "+
					"                                                    3 * ((2 * k - 1) * s)), "+
					"                                                3), "+
					"                                            s)), "+
					"                                    0), "+
					"                                0)))))) = "+
					"    label_pack(w)",
				Derive(func(a *Argument) {
					a.Take(a.Term(
						"λi:num. " +
							"    number_label(COND(i < 2 * k, " +
							"            0, " +
							"            COND(i < 2 * k + 3 * (2 * k * (s + 1)), " +
							"                COND(rem(i - 2 * k, 3) = 1 ∧ rem(div(i - 2 * k, 3), s + 1) = t, " +
							"                    snd(ζ)(div(div(i - 2 * k, 3), s + 1)), " +
							"                    0), " +
							"                COND(i < 2 * k + 3 * (2 * k * (s + 1)) + 3 * ((2 * k - 1) * s), " +
							"                    COND(rem(i - (2 * k + 3 * (2 * k * (s + 1))), 3) = 1 ∧ " +
							"                        rem(div(i - (2 * k + 3 * (2 * k * (s + 1))), 3), s) = t, " +
							"                        fst(ζ)(div(div(i - (2 * k + 3 * (2 * k * (s + 1))), 3), s)), " +
							"                        0), " +
							"                    COND(i < " +
							"                        2 * k + " +
							"                        3 * (2 * k * (s + 1)) + " +
							"                        3 * ((2 * k - 1) * s) + " +
							"                        3 * (2 * k * s), " +
							"                        COND(rem(i - (2 * k + 3 * (2 * k * (s + 1)) + 3 * ((2 * k - 1) * s)), " +
							"                                3) = " +
							"                            1 ∧ " +
							"                            rem(div(i - " +
							"                                    (2 * k + 3 * (2 * k * (s + 1)) + 3 * ((2 * k - 1) * s)), " +
							"                                    3), " +
							"                                s) = " +
							"                            t, " +
							"                            h(div(div(i - " +
							"                                        (2 * k + " +
							"                                            3 * (2 * k * (s + 1)) + " +
							"                                            3 * ((2 * k - 1) * s)), " +
							"                                        3), " +
							"                                    s)), " +
							"                            0), " +
							"                        0)))))"))
					a.Do(By(labels, packed, assigned))
				}))
			identity := a.Have(
				"Its packing is exactly the transformed label",
				"label_pack(λi:num. "+
					"        number_label(COND(i < 2 * k, "+
					"                0, "+
					"                COND(i < 2 * k + 3 * (2 * k * (s + 1)), "+
					"                    COND(rem(i - 2 * k, 3) = 1 ∧ rem(div(i - 2 * k, 3), s + 1) = t, "+
					"                        snd(ζ)(div(div(i - 2 * k, 3), s + 1)), "+
					"                        0), "+
					"                    COND(i < 2 * k + 3 * (2 * k * (s + 1)) + 3 * ((2 * k - 1) * s), "+
					"                        COND(rem(i - (2 * k + 3 * (2 * k * (s + 1))), 3) = 1 ∧ "+
					"                            rem(div(i - (2 * k + 3 * (2 * k * (s + 1))), 3), s) = t, "+
					"                            fst(ζ)(div(div(i - (2 * k + 3 * (2 * k * (s + 1))), 3), s)), "+
					"                            0), "+
					"                        COND(i < "+
					"                            2 * k + "+
					"                            3 * (2 * k * (s + 1)) + "+
					"                            3 * ((2 * k - 1) * s) + "+
					"                            3 * (2 * k * s), "+
					"                            COND(rem(i - "+
					"                                    (2 * k + 3 * (2 * k * (s + 1)) + 3 * ((2 * k - 1) * s)), "+
					"                                    3) = "+
					"                                1 ∧ "+
					"                                rem(div(i - "+
					"                                        (2 * k + "+
					"                                            3 * (2 * k * (s + 1)) + "+
					"                                            3 * ((2 * k - 1) * s)), "+
					"                                        3), "+
					"                                    s) = "+
					"                                t, "+
					"                                h(div(div(i - "+
					"                                            (2 * k + "+
					"                                                3 * (2 * k * (s + 1)) + "+
					"                                                3 * ((2 * k - 1) * s)), "+
					"                                            3), "+
					"                                        s)), "+
					"                                0), "+
					"                            0)))))) ∈ "+
					"{label_pack(y) | "+
					"    y:num → num → num | "+
					"    y ∈ "+
					"    indexed_functions({i:num | "+
					"            (λi:num. "+
					"                COND(i < 2 * k, "+
					"                    depth_site(&0), "+
					"                    COND(i < 2 * k + 3 * (2 * k * (s + 1)), "+
					"                        COND(rem(i - 2 * k, 3) = 1, "+
					"                            depth_site(&(rem(div(i - 2 * k, 3), s + 1) + 1) * g), "+
					"                            depth_site(&0)), "+
					"                        COND(i < 2 * k + 3 * (2 * k * (s + 1)) + 3 * ((2 * k - 1) * s), "+
					"                            COND(rem(i - (2 * k + 3 * (2 * k * (s + 1))), 3) = 1, "+
					"                                depth_site(&( "+
					"                                        rem(div(i - (2 * k + 3 * (2 * k * (s + 1))), 3), s) + "+
					"                                        1) * "+
					"                                    g), "+
					"                                depth_site(&0)), "+
					"                            COND(i < "+
					"                                2 * k + "+
					"                                3 * (2 * k * (s + 1)) + "+
					"                                3 * ((2 * k - 1) * s) + "+
					"                                3 * (2 * k * s), "+
					"                                COND(rem(i - "+
					"                                        (2 * k + "+
					"                                            3 * (2 * k * (s + 1)) + "+
					"                                            3 * ((2 * k - 1) * s)), "+
					"                                        3) = "+
					"                                    1, "+
					"                                    depth_site(&(rem(div(i - "+
					"                                                    (2 * k + "+
					"                                                        3 * (2 * k * (s + 1)) + "+
					"                                                        3 * ((2 * k - 1) * s)), "+
					"                                                    3), "+
					"                                                s) + "+
					"                                            1) * "+
					"                                        g), "+
					"                                    depth_site(&0)), "+
					"                                depth_site(&0))))))(i) = "+
					"            depth_site(&(t + 1) * g)}, "+
					"        λj:num. λk:num. 0, "+
					"        λi:num. "+
					"            COND(i < 2 * k, "+
					"                {number_label(a) | a:num | a ∈ S.ring(z).carrier}, "+
					"                COND(i < 2 * k + 3 * (2 * k * (s + 1)), "+
					"                    COND(rem(i - 2 * k, 3) = 0, "+
					"                        {number_label(a) | a:num | a ∈ S.ring(z).carrier}, "+
					"                        number_labels(L)), "+
					"                    COND(i < 2 * k + 3 * (2 * k * (s + 1)) + 3 * ((2 * k - 1) * s), "+
					"                        COND(rem(i - (2 * k + 3 * (2 * k * (s + 1))), 3) = 0, "+
					"                            {number_label(a) | a:num | a ∈ S.ring(z).carrier}, "+
					"                            number_labels(L)), "+
					"                        COND(i < "+
					"                            2 * k + "+
					"                            3 * (2 * k * (s + 1)) + "+
					"                            3 * ((2 * k - 1) * s) + "+
					"                            3 * (2 * k * s), "+
					"                            COND(rem(i - "+
					"                                    (2 * k + 3 * (2 * k * (s + 1)) + 3 * ((2 * k - 1) * s)), "+
					"                                    3) = "+
					"                                0, "+
					"                                {number_label(a) | a:num | a ∈ S.ring(z).carrier}, "+
					"                                number_labels(L)), "+
					"                            {λk:num. 0})))))}",
				BySets(representation))
			a.Do(By(At(labels, a.Term("e")), assigned, identity))
		})
	})})}
