package convolution_window

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_div_mod"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_context"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_value"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/plane_sector"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/probe_lattice"
	"github.com/euc-ai/xugo/library/registry"
)

// SitesBase — the sites of the input list of a block are
// conv_sites: the fresh context contributes the origin and the rear points
// of the sectors, each input query adds the depth of its line, and the first
// period of queries already visits every one of the s + 1 depths.
var SitesBase = sitesBaseThm{family.Add(registry.ProofEntry{
	Name: "SitesBase",
	Key:  "prop_6dcf0f44ad3eabbc",
	Build: family.Theorem(Statement{
		Binders: "∀S:window_system(D). " +
			"∀z:D. " +
			"∀U:(num → D → rational_function(complex)). " +
			"∀I₁ I₂:prod(real, real). " +
			"∀k s:num. " +
			"∀g r:real.",
		Hypotheses: []string{"0 < k"},
		Conclusion: "cone_sites(conv_inputs(S, z, U, I₁, I₂, k, s, g), r) = conv_sites(k, s, g, r, I₁, I₂)",
		Abbrev: Abbrev{
			{Name: "inputProbe", Text: "λq:num. " +
				"    power_query(window_field(S, z), " +
				"        window_group(S, z), " +
				"        conv_sector(k, I₁, I₂, div(q, s + 1)), " +
				"        S.lift(z), " +
				"        U(rem(q, s + 1), z), " +
				"        S.modulus(z), " +
				"        depth_site(&0), " +
				"        depth_site(&(rem(q, s + 1) + 1) * g))"},
			{Name: "start", Text: "fresh_context(window_field(S, z), " +
				"    2 * k, " +
				"    λx:num. window_group(S, z).carrier, " +
				"    conv_sector(k, I₁, I₂))"},
		},
	}, func(
		a *Argument,
		S *Expr[WindowSystem[D]],
		z *Expr[D],
		U *Arrow2[Nat, D, Set[Prod[Fun[Fun[Nat, Nat], Complex], Fun[Fun[Nat, Nat], Complex]]]],
		I1, I2 *Expr[Prod[Real, Real]],
		k, s *Expr[Nat],
		g, r *Expr[Real],
		positive Fact,
	) {
		a.Do(Simp(Fwd(ConvInputsDef), Fwd(FreshQueriesDef), Fwd(ConvSitesDef), Fwd(ConvDepthDef)))
		prefix := a.Have(
			"A prefix adds exactly its set of depths",
			"∀i:num. "+
				"    cone_sites(probe_list_attach(window_field(S, z), "+
				"            «start», "+
				"            «inputProbe», "+
				"            λq:num. λx:(num → num). x(div(q, s + 1)), "+
				"            i), "+
				"        r) = "+
				"    cone_sites(«start», r) ∪ {depth_site(&(rem(q, s + 1) + 1) * g) | q:num | q < i}",
			Derive(func(a *Argument) {
				one := a.Have(
					"Each input query adjoins one depth",
					"∀C:cone_context(rational_function(complex)). ∀q:num. ∀f:((num → num) → num). "+
						"    cone_sites(probe_attach(window_field(S, z), C, «inputProbe»(q), f), r) = "+
						"    cone_sites(C, r) ∪ {depth_site(&(rem(q, s + 1) + 1) * g)}",
					Derive(func(a *Argument) {
						C := a.Fix()
						a.Fix()
						f := a.Fix()
						a.Do(By(At(
							PowerSite,
							S,
							z,
							r,
							C,
							a.Term("conv_sector(k, I₁, I₂, div(q, s + 1))"),
							a.Term("S.lift(z)"),
							a.Term("U(rem(q, s + 1), z)"),
							a.Term("depth_site(&(rem(q, s + 1) + 1) * g)"),
							f)))
					}))
				a.Fix()
				a.Induct("i")
				a.Base(
					"The empty list adds no sites",
					func(a *Argument) {
						a.Do(Simp(Fwd(probe_lattice.ProbeListAttachDef)))
						empty := a.Have(
							"There are no indices before zero",
							"∀x:num. ¬(x < 0)",
							ByArith())
						a.Do(BySets(empty))
					})
				a.Step(
					"Append the next depth",
					func(a *Argument, previous Fact) {
						a.Do(Simp(Fwd(probe_lattice.ProbeListAttachDef)))
						last := a.Have(
							"Split off the last index",
							"∀j:num. (j < suc(i) ⇔ j < i ∨ j = i)",
							ByArith())
						depths := a.Have(
							"The depth set grows by the last depth",
							"{depth_site(&(rem(q, s + 1) + 1) * g) | q:num | q < suc(i)} = "+
								"{depth_site(&(rem(q, s + 1) + 1) * g) | q:num | q < i} ∪ {depth_site(&(rem(i, s + 1) + 1) * g)}",
							BySets(last))
						reduced := a.Simplified(previous, Fwd(probe_lattice.ProbeListAttachDef))
						appendDepth := a.Have(
							"Collect the new depth with the preceding ones",
							"∀L M P Q X Y:set(num → real). L = M ∪ P ∧ M = Q ∪ X ∧ Y = X ∪ P ⇒ L = Q ∪ Y",
							Derive(func(a *Argument) {
								a.Fix()
								a.Fix()
								a.Fix()
								a.Fix()
								a.Fix()
								a.Fix()
								identities := a.Assume()
								a.Do(BySets(identities))
							}))
						a.Do(By(
							At(
								one,
								a.Term(
									"probe_list_attach(window_field(S, z), "+
										"    «start», "+
										"    «inputProbe», "+
										"    λq:num. λx:(num → num). x(div(q, s + 1)), "+
										"    i)"),
								a.Term("i"),
								a.Term("λx:(num → num). cone_assignment_pull(2 * k, λi:num. i, x, div(i, s + 1))")),
							reduced,
							depths,
							At(
								appendDepth,
								a.Term(
									"cone_sites(probe_attach(window_field(S, z), "+
										"        probe_list_attach(window_field(S, z), "+
										"            «start», "+
										"            «inputProbe», "+
										"            λq:num. λx:(num → num). x(div(q, s + 1)), "+
										"            i), "+
										"        «inputProbe»(i), "+
										"        λx:(num → num). cone_assignment_pull(2 * k, λi:num. i, x, div(i, s + 1))), "+
										"    r)"),
								a.Term(
									"cone_sites(probe_list_attach(window_field(S, z), "+
										"        «start», "+
										"        «inputProbe», "+
										"        λq:num. λx:(num → num). x(div(q, s + 1)), "+
										"        i), "+
										"    r)"),
								a.Term("{depth_site(&(rem(i, s + 1) + 1) * g)}"),
								a.Term("cone_sites(«start», r)"),
								a.Term("{depth_site(&(rem(q, s + 1) + 1) * g) | q:num | q < i}"),
								a.Term("{depth_site(&(rem(q, s + 1) + 1) * g) | q:num | q < suc(i)}"))))
					})
			}))
		bounded := a.Have(
			"Remainders lie in the first period",
			"∀q:num. rem(q, s + 1) < s + 1",
			Derive(func(a *Argument) {
				a.Fix()
				a.Do(ByArith(At(nat_div_mod.Division, a.Term("q"), a.Term("s + 1"))))
			}))
		cover := a.Have(
			"The query list contains the first period",
			"∀q:num. q < s + 1 ⇒ q < 2 * k * (s + 1) ∧ rem(q, s + 1) = q",
			Derive(func(a *Argument) {
				a.Fix()
				inPeriod := a.Assume()
				a.Do(ByArith(inPeriod, positive, At(nat_div_mod.ModLessThan, a.Term("q"), a.Term("s + 1"))))
			}))
		grid := a.Have(
			"The visited depths are exactly the grid",
			"{depth_site(&(rem(q, s + 1) + 1) * g) | q:num | q < 2 * k * (s + 1)} = "+
				"{depth_site(&(j + 1) * g) | j:num | j < s + 1}",
			BySets(bounded, cover))
		initial := a.Have(
			"The fresh context contributes the origin and the rear sites",
			"cone_sites(«start», r) = "+
				"{depth_site(&0)} ∪ "+
				"{v:num → real | ∃u:num. u < 2 * k ∧ v ∈ sector_rear_points(conv_sector(k, I₁, I₂, u), r)}",
			Derive(func(a *Argument) {
				origin := a.Have(
					"The depth at zero is the origin",
					"depth_site(&0) = (λk:num. &0)",
					Derive(func(a *Argument) {
						a.Do(Simp(Fwd(plane_sector.DepthSiteDef)))
						a.Do(Basic())
					}))
				a.Do(Simp(
					Fwd(FreshContextDef),
					Fwd(cone_value.ConeSitesDef),
					Fwd(cone_value.ConeRearSitesDef),
					Fwd(cone_context.ConeArityDef),
					Fwd(cone_context.ConeSectorDef),
					Fwd(cone_context.ConeLegsDef),
					Fwd(cone_context.ConeSiteDef)))
				a.Do(BySets(origin))
			}))
		reduced := a.Simplified(prefix, Fwd(probe_lattice.ProbeListAttachDef))
		join := a.Have(
			"Insert the grid between the origin and the rear sites",
			"∀L M P Q X Y:set(num → real). L = M ∪ P ∧ P = Q ∧ M = X ∪ Y ⇒ L = X ∪ Q ∪ Y",
			Derive(func(a *Argument) {
				a.Fix()
				a.Fix()
				a.Fix()
				a.Fix()
				a.Fix()
				a.Fix()
				identities := a.Assume()
				a.Do(BySets(identities))
			}))
		a.Do(By(
			At(reduced, a.Term("2 * k * (s + 1)")),
			initial,
			grid,
			At(
				join,
				a.Term(
					"cone_sites(probe_list_attach(window_field(S, z), "+
						"        «start», "+
						"        «inputProbe», "+
						"        λq:num. λx:(num → num). x(div(q, s + 1)), "+
						"        2 * k * (s + 1)), "+
						"    r)"),
				a.Term("cone_sites(«start», r)"),
				a.Term("{depth_site(&(rem(q, s + 1) + 1) * g) | q:num | q < 2 * k * (s + 1)}"),
				a.Term("{depth_site(&(j + 1) * g) | j:num | j < s + 1}"),
				a.Term("{depth_site(&0)}"),
				a.Term(
					"{v:num → real | ∃u:num. u < 2 * k ∧ v ∈ sector_rear_points(conv_sector(k, I₁, I₂, u), r)}"))))
	}),
})}
