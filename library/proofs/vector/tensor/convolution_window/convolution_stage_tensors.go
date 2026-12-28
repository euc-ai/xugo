package convolution_window

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/registry"
)

// StageTensors — at the depth of a line, the labels of the
// truncated input term and of the truncated attached term of a block are
// the packed words on the legs at that depth: the input list contributes
// the power legs of the queries of the line, the attached list those of
// the output and auxiliary queries read on it as well, each leg with the
// alphabet of its level. Both sets are read off the sites and alphabets
// of the two lists.
var StageTensors = stageTensorsThm{family.Add(registry.ProofEntry{
	Name: "StageTensors",
	Key:  "prop_95da068e85e47cc3",
	Build: family.Theorem(Statement{
		Binders: "∀S:window_system(D). " +
			"∀z:D. " +
			"∀U W:(num → D → rational_function(complex)). " +
			"∀I₁ I₂:prod(real, real). " +
			"∀k s:num. " +
			"∀g:real. " +
			"∀l L t:num. " +
			"∀e:(num → num).",
		Hypotheses: []string{"finite(window_group(S, z).carrier)"},
		Conclusion: "cone_term(window_field(S, z), " +
			"    cone_truncate(window_field(S, z), l, conv_inputs(S, z, U, I₁, I₂, k, s, g)), " +
			"    e).labels(conv_depth(g, t)) = " +
			"{label_pack(y) | " +
			"    y:num → num → num | " +
			"    y ∈ " +
			"    indexed_functions({i:num | «inputSite»(i) = conv_depth(g, t)}, " +
			"        λj:num. λi:num. 0, " +
			"        «inputAlphabet»(l))} ∧ " +
			"cone_term(window_field(S, z), " +
			"    cone_truncate(window_field(S, z), L, conv_attached(S, z, U, W, I₁, I₂, k, s, g)), " +
			"    e).labels(conv_depth(g, t)) = " +
			"{label_pack(y) | " +
			"    y:num → num → num | " +
			"    y ∈ " +
			"    indexed_functions({i:num | «site»(i) = conv_depth(g, t)}, " +
			"        λj:num. λi:num. 0, " +
			"        «attachedAlphabet»(L))}",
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
	}, func(
		a *Argument,
		S *Expr[WindowSystem[D]],
		z *Expr[D],
		U, W *Arrow[Nat, Fun[D, blockScalar]],
		I1, I2 *Expr[Prod[Real, Real]],
		k, s *Expr[Nat],
		g *Expr[Real],
		l, L, t *Expr[Nat],
		e *Arrow[Nat, Nat],
		finiteGroup Fact,
	) {
		F := a.TermAs[FieldOps[blockScalar]]("window_field(S, z)")
		legs := a.Conjuncts(
			a.Simplified(GroupPremises(finiteGroup, At(QueryLegs, S, z, U, W, I1, I2, k, s, g, l, L))),
			"Count the input legs",
			"Locate every input leg",
			"Read the alphabet of each input leg",
			"Count the attached legs",
			"Locate every attached leg",
			"Read the alphabet of each attached leg")
		inputLabels := a.Simplified(GroupPremises(
			legs[1],
			At(legs[2], e),
			At(
				QueryLabels,
				F,
				a.Term("conv_inputs(S, z, U, I₁, I₂, k, s, g)"),
				l,
				a.Term("«inputSite»"),
				a.Term("«inputAlphabet»(l)"),
				e)))
		attachedLabels := a.Simplified(GroupPremises(
			legs[4],
			At(legs[5], e),
			At(
				QueryLabels,
				F,
				a.Term("conv_attached(S, z, U, W, I₁, I₂, k, s, g)"),
				L,
				a.Term("«site»"),
				a.Term("«attachedAlphabet»(L)"),
				e)))
		a.Show(
			"Read both label sets at the depth of the line",
			By(At(inputLabels, a.Term("conv_depth(g, t)")), At(attachedLabels, a.Term("conv_depth(g, t)"))))
	}),
})}
