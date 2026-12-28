package convolution_window

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_div_mod"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_window"
	"github.com/euc-ai/xugo/library/registry"
)

// QuerySites — the sites of the attached list of a block, and
// those of its input list, lie in conv_sites: the input list's sites are
// exactly conv_sites, and each attached query, an output query or a power
// query of a ratio, runs from the origin to the depth of an active line,
// both of them sites of conv_sites.
var QuerySites = querySitesThm{family.Add(registry.ProofEntry{
	Name: "QuerySites",
	Key:  "prop_4f92b77366f25952",
	Build: family.Theorem(Statement{
		Binders: "∀S:window_system(D). " +
			"∀z:D. " +
			"∀U W:(num → D → rational_function(complex)). " +
			"∀I₁ I₂:prod(real, real). " +
			"∀k s:num. " +
			"∀g r:real.",
		Hypotheses: []string{"0 < k", "0 < s"},
		Conclusion: "cone_sites(conv_attached(S, z, U, W, I₁, I₂, k, s, g), r) ⊆ " +
			"conv_sites(k, s, g, r, I₁, I₂) ∧ " +
			"cone_sites(conv_inputs(S, z, U, I₁, I₂, k, s, g), r) ⊆ conv_sites(k, s, g, r, I₁, I₂)",
		Abbrev: Abbrev{
			{Name: "outputs", Text: "probe_list_attach(window_field(S, z), " +
				"    conv_inputs(S, z, U, I₁, I₂, k, s, g), " +
				"    λq:num. conv_query(S, z, W, I₁, I₂, s, g, q), " +
				"    λq:num. λy:(num → num). conv_coeff(S.ring(z), k, div(q, s), y), " +
				"    conv_output_count(k, s))"},
		},
	}, func(
		a *Argument,
		S *Expr[WindowSystem[D]],
		z *Expr[D],
		U, W *Arrow2[Nat, D, Set[Prod[Fun[Fun[Nat, Nat], Complex], Fun[Fun[Nat, Nat], Complex]]]],
		I1, I2 *Expr[Prod[Real, Real]],
		k, s *Expr[Nat],
		g, r *Expr[Real],
		inputs, lines Fact,
	) {
		inputSites := a.Simplified(GroupPremises(inputs, At(SitesBase, S, z, U, I1, I2, k, s, g, r)))
		base := a.Have(
			"All sites of the input list lie in conv_sites",
			"cone_sites(conv_inputs(S, z, U, I₁, I₂, k, s, g), r) ⊆ conv_sites(k, s, g, r, I₁, I₂)",
			BySets(inputSites))
		depths := a.Have(
			"The depth of every active line is a site of conv_sites",
			"∀i:num. depth_site(&(rem(i, s) + 1) * g) ∈ conv_sites(k, s, g, r, I₁, I₂)",
			Derive(func(a *Argument) {
				a.Fix()
				a.Do(Simp(Fwd(ConvSitesDef), Fwd(ConvDepthDef)))
				bounded := a.Have(
					"The remainder is the index of one of the s + 1 lines",
					"rem(i, s) < s + 1",
					ByArith(lines, At(nat_div_mod.ModLessThan, a.Term("i"), s)))
				index := a.Have(
					"Its depth is one of the depths of the grid",
					"∃j:num. j < s + 1 ∧ depth_site(&(rem(i, s) + 1) * g) = depth_site(&(j + 1) * g)",
					BySets(bounded))
				a.Do(BySets(index))
			}))
		firstList := a.Simplified(GroupPremises(
			depths,
			base,
			At(
				SitesAttach,
				S,
				z,
				r,
				a.Term("conv_sites(k, s, g, r, I₁, I₂)"),
				a.Term("conv_inputs(S, z, U, I₁, I₂, k, s, g)"),
				a.Term("λi:num. conv_hull(I₁, I₂)"),
				a.Term("λi:num. S.lift(z)"),
				a.Term("λi:num. W(rem(i, s), z)"),
				a.Term("λi:num. depth_site(&(rem(i, s) + 1) * g)"),
				a.Term("λq:num. λy:(num → num). conv_coeff(S.ring(z), k, div(q, s), y)"))))
		convolution := a.Have(
			"The output queries stay inside conv_sites",
			"cone_sites(«outputs», r) ⊆ conv_sites(k, s, g, r, I₁, I₂)",
			Derive(func(a *Argument) {
				a.Do(Simp(
					Fwd(ConvQueryDef),
					Fwd(tensor_window.WindowQueryDef),
					Fwd(ConvDepthDef),
					Fwd(ConvOutputCountDef)))
				a.Do(By(At(firstList, a.Term("(2 * k - 1) * s"))))
			}))
		a.Do(Simp(Fwd(ConvAttachedDef)))
		secondList := a.Simplified(GroupPremises(
			depths,
			convolution,
			At(
				SitesAttach,
				S,
				z,
				r,
				a.Term("conv_sites(k, s, g, r, I₁, I₂)"),
				a.Term("«outputs»"),
				a.Term("λi:num. COND(div(i, s) < k, I₁, I₂)"),
				a.Term("λi:num. λx:num. window_field(S, z).zero"),
				a.Term("λi:num. window_field(S, z).mul(W(rem(i, s), z), window_field(S, z).inv(U(rem(i, s), z)))"),
				a.Term("λi:num. depth_site(&(rem(i, s) + 1) * g)"),
				a.Term("λq:num. λy:(num → num). S.ring(z).zero"))))
		a.Do(By(base, At(secondList, a.Term("2 * k * s"))))
	}),
})}
