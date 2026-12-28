package term_circuit

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/topology/ultrafilter"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/plane_sector"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/probe_lattice"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/probe_limit"
	"github.com/euc-ai/xugo/library/registry"
)

// ProbeLimitDepthTapBelowSelf proves reflexivity for a depth tap.
// Repeating the site leaves its sector width unchanged, so the defect vanishes
// wherever the group and functional hypotheses both hold.
var ProbeLimitDepthTapBelowSelf = probeLimitDepthTapBelowSelfThm{family.Add(registry.ProofEntry{
	Name: "ProbeLimitDepthTapBelowSelf",
	Key:  "prop_ab7d28311ce669e1",
	Build: family.Theorem(Statement{
		Binders: "∀U:set(set(D)). " +
			"∀K:(D → field_ops(A)). " +
			"∀ν:(D → A → real). " +
			"∀p:(D → site_tensor(A, num → real) → real). " +
			"∀X:(D → group_ops(num)). " +
			"∀I:prod(real, real). " +
			"∀h:real.",
		Hypotheses: []string{
			"probe_limit_system(U, K, ν, p)",
			"«groups» ∈ U",
			"fst(I) < snd(I)",
		},
		Conclusion: "probe_limit_below(U, K, p, «tap», «tap»)",
		Abbrev: Abbrev{
			{Name: "tap", Text: "λi:D. probe_tap(K(i), X(i), I, depth_site(h))"},
			{Name: "defect", Text: "λi:D. probe_defect(K(i), p(i), «tap»(i), «tap»(i))"},
			{Name: "groups", Text: "{i:D | abelian_group_on(X(i)) ∧ finite(X(i).carrier)}"},
			{Name: "functionals", Text: "{i:D | tensor_functional(K(i), ν(i), p(i))}"},
		},
	},
		func(
			a *Argument,
			U *Expr[Set[Set[D]]],
			K *Arrow[D, FieldOps[A]],
			ν *Arrow2[D, A, Real],
			p *Arrow2[D, SiteTensor[A, Fun[Nat, Real]], Real],
			X *Arrow[D, GroupOps[Nat]],
			I *Expr[Prod[Real, Real]],
			h *Expr[Real],
			system, groups, width Fact,
		) {
			data := a.Conjuncts(
				a.Unfolded(system, probe_limit.ProbeLimitSystemDef),
				"The indices carry an ultrafilter",
				"A sequence tends to infinity along it",
				"Tensor functionals hold on a large set")
			laws := a.Unfolded(data[0], ultrafilter.UltraOnDef)
			site := a.TermAs[Fun[Nat, Real]]("depth_site(h)")
			sameSite := a.Have(
				"Repeating the site leaves the singleton unchanged",
				"{depth_site(h), depth_site(h)} = {depth_site(h)}",
				BySets())
			zero := a.Have(
				"The tap has zero defect against itself",
				Statement{
					Binders: "∀i:D.",
					Hypotheses: []string{
						"tensor_functional(K(i), ν(i), p(i))",
						"abelian_group_on(X(i))",
						"finite(X(i).carrier)",
					},
					Conclusion: "«defect»(i) = &0",
				},
				Derive(func(b *Argument) {
					i := b.FixAs[D]("i")
					valid := b.Assume()
					b.Show(
						"The two widths in the tap defect formula coincide",
						ByArith(
							valid,
							width,
							sameSite,
							plane_sector.DepthSiteInPlane,
							probe_lattice.ProbeTapDefect.At(
								K.Apply(i),
								b.TermAs[Fun[A, Real]]("ν(i)"),
								b.TermAs[Fun[SiteTensor[A, Fun[Nat, Real]], Real]]("p(i)"),
								X.Apply(i),
								I,
								site,
								site)))
				}))
			a.Do(Simp(Fwd(probe_limit.ProbeLimitBelowDef), Fwd(probe_limit.UltraEqualDef)))
			a.FixAs[Real]("e")
			small := a.Have(
				"Zero error meets every positive tolerance",
				"|&0 - &0| < e",
				ByArith(a.Assume()))
			inside := a.Have(
				"The error meets the tolerance on the common set",
				"«functionals» ∩ «groups» ⊆ {i:D | |«defect»(i) - &0| < e}",
				BySets(zero, small))
			a.Show(
				"The tolerance holds on a superset of a large intersection",
				By(laws, data[2], groups, inside))
		}),
})}

// ProbeLimitPullTapBounded places a pulled tap between two source taps.
// The lower tap is at the floor and the upper tap has the original depth.
var ProbeLimitPullTapBounded = probeLimitPullTapBoundedThm{family.Add(registry.ProofEntry{
	Name: "ProbeLimitPullTapBounded",
	Key:  "prop_78eaf746a1f9431",
	Build: family.Theorem(Statement{
		Binders: "∀U:set(set(D)). " +
			"∀K:(D → field_ops(A)). " +
			"∀ν:(D → A → real). " +
			"∀p:(D → site_tensor(A, num → real) → real). " +
			"∀X Y:(D → group_ops(num)). " +
			"∀ψ:(D → num → num). " +
			"∀I:prod(real, real). " +
			"∀c h:real.",
		Hypotheses: []string{
			"probe_limit_system(U, K, ν, p)",
			"«ports» ∈ U",
			"fst(I) < snd(I)",
			"c ≤ h",
		},
		Conclusion: "probe_limit_bounded(U, K, ν, p, X, I, «pull»)",
		Abbrev: Abbrev{
			{Name: "ports", Text: "{i:D | " +
				"    abelian_group_on(X(i)) ∧ " +
				"    finite(X(i).carrier) ∧ " +
				"    group_homomorphism(X(i), Y(i), ψ(i)) ∧ " +
				"    abelian_group_on(Y(i)) ∧ " +
				"    finite(Y(i).carrier)}"},
			{Name: "source", Text: "λi:D. probe_tap(K(i), X(i), I, depth_site(h))"},
			{Name: "target", Text: "λi:D. probe_tap(K(i), Y(i), I, depth_site(h))"},
			{Name: "floor", Text: "λi:D. probe_tap(K(i), X(i), I, depth_site(c))"},
			{Name: "pull", Text: "λi:D. probe_pull(K(i), ψ(i), X(i), depth_site(c), «target»(i))"},
			{Name: "sources", Text: "{i:D | abelian_group_on(X(i)) ∧ finite(X(i).carrier)}"},
			{Name: "targets", Text: "{i:D | abelian_group_on(Y(i)) ∧ finite(Y(i).carrier)}"},
		},
	},
		func(
			a *Argument,
			U *Expr[Set[Set[D]]],
			K *Arrow[D, FieldOps[A]],
			ν *Arrow2[D, A, Real],
			p *Arrow2[D, SiteTensor[A, Fun[Nat, Real]], Real],
			X, Y *Arrow[D, GroupOps[Nat]],
			ψ *Arrow2[D, Nat, Nat],
			I *Expr[Prod[Real, Real]],
			c, h *Expr[Real],
			system, ports, width, depth Fact,
		) {
			data := a.Unfolded(system, probe_limit.ProbeLimitSystemDef)
			included := a.Have(
				"Each homomorphism has finite abelian source and target on the given set",
				"«ports» ⊆ «sources» ∧ «ports» ⊆ «targets»",
				BySets())
			groups := a.Have(
				"Both group conditions hold on large sets",
				"«sources» ∈ U ∧ «targets» ∈ U",
				By(data, ports, included, ultrafilter.UltraOnDef.At(U)))
			source := a.Have(
				"The source tap is admissible and lies below itself",
				"probe_limit_on(U, K, ν, X, λi:D. I, «source») ∧ probe_limit_below(U, K, p, «source», «source»)",
				By(
					system,
					groups,
					width,
					ProbeLimitDepthTapOn.At(U, K, ν, p, X, I, h),
					ProbeLimitDepthTapBelowSelf.At(U, K, ν, p, X, I, h)))
			target := a.Have(
				"The target tap is admissible and lies below itself",
				"probe_limit_on(U, K, ν, Y, λi:D. I, «target») ∧ probe_limit_below(U, K, p, «target», «target»)",
				By(
					system,
					groups,
					width,
					ProbeLimitDepthTapOn.At(U, K, ν, p, Y, I, h),
					ProbeLimitDepthTapBelowSelf.At(U, K, ν, p, Y, I, h)))
			G := a.TermAs[Fun[D, ConeProbe[A]]]("«source»")
			F := a.TermAs[Fun[D, ConeProbe[A]]]("«target»")
			pull := a.TermAs[Fun[D, ConeProbe[A]]]("«pull»")
			lower := a.Have(
				"The pullback is admissible and dominates the floor at depth c",
				"probe_limit_on(U, K, ν, X, λi:D. I, «pull») ∧ probe_limit_below(U, K, p, «floor», «pull»)",
				By(system, ports, target, ProbeLimitPullFloor.At(U, K, ν, p, X, Y, ψ, I, c, F)))
			upper := a.Have(
				"The source tap at depth h dominates the pullback",
				"probe_limit_below(U, K, p, «pull», «source»)",
				ByArith(
					system,
					ports,
					width,
					depth,
					source,
					target,
					ProbeLimitPullBelow.At(U, K, ν, p, X, Y, ψ, I, h, h, c, G, F)))
			a.Show(
				"Depths c and h witness boundedness",
				By(lower, upper, ProbeLimitBoundedDef.At(U, K, ν, p, X, I, pull)))
		}),
})}
