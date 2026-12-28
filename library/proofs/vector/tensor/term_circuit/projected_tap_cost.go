package term_circuit

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/topology/ultrafilter"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_probe"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_context"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/plane_sector"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/probe_limit"
	"github.com/euc-ai/xugo/library/registry"
)

// ProbeLimitProjectedTapCost — with the floor supplied, the taps pulled
// back along jointly separating maps cost one tap at their common height.
// Read them on the projected values, which distinguish exactly the same
// pairs of assignments as the source value.
var ProbeLimitProjectedTapCost = probeLimitProjectedTapCostThm{family.Add(registry.ProofEntry{
	Name: "ProbeLimitProjectedTapCost",
	Key:  "prop_7b22af28bbd3b945",
	Build: family.Theorem(Statement{
		Binders: "∀U:set(set(D)). " +
			"∀K:(D → field_ops(A)). " +
			"∀ν:(D → A → real). " +
			"∀p:(D → site_tensor(A, num → real) → real). " +
			"∀C:(D → cone_context(A)). " +
			"∀X:(D → group_ops(num)). " +
			"∀Y:(D → num → group_ops(num)). " +
			"∀ψ:(D → num → num → num). " +
			"∀I:prod(real, real). " +
			"∀c h:real. " +
			"∀n:num. " +
			"∀f:(D → (num → num) → num).",
		Hypotheses: []string{
			"probe_limit_system(U, K, ν, p)",
			"probe_limit_context(U, K, ν, C)",
			"fst(I) < snd(I)",
			"«groups» ∈ U",
			"probe_limit_argument(U, C, X, λi:D. I, f)",
			"probe_limit_supplied(U, K, ν, p, C, λi:D. probe_tap(K(i), X(i), I, depth_site(c)), f)",
		},
		Conclusion: "ultra_equal(U, «read», «single»)",
		Abbrev: Abbrev{
			{Name: "groups", Text: "{i:D | " +
				"    abelian_group_on(X(i)) ∧ " +
				"    finite(X(i).carrier) ∧ " +
				"    (∀j:num. " +
				"        j < n ⇒ " +
				"        abelian_group_on(Y(i, j)) ∧ " +
				"        finite(Y(i, j).carrier) ∧ " +
				"        group_homomorphism(X(i), Y(i, j), ψ(i, j))) ∧ " +
				"    (∀x y:num. " +
				"        x ∈ X(i).carrier ∧ y ∈ X(i).carrier ∧ (∀j:num. j < n ⇒ ψ(i, j, x) = ψ(i, j, y)) ⇒ " +
				"        x = y)}"},
			{Name: "source", Text: "λi:D. probe_argument(C(i), X(i), I, f(i))"},
			{Name: "functional", Text: "{i:D | tensor_functional(K(i), ν(i), p(i))}"},
			{Name: "projected", Text: "λi:D. λj:num. λx:(num → num). ψ(i, j, f(i, x))"},
			{Name: "taps", Text: "λi:D. λj:num. probe_tap(K(i), Y(i, j), I, depth_site(h))"},
			{Name: "pull", Text: "λi:D. λj:num. probe_pull(K(i), ψ(i, j), X(i), depth_site(c), «taps»(i, j))"},
			{Name: "images", Text: "λi:D. λj:num. probe_argument(C(i), Y(i, j), I, «projected»(i, j))"},
			{Name: "maps", Text: "λi:D. λj:num. " +
				"    abelian_group_on(X(i)) ∧ " +
				"    finite(X(i).carrier) ∧ " +
				"    group_homomorphism(X(i), Y(i, j), ψ(i, j)) ∧ " +
				"    depth_site(c) ∈ vec_plane"},
			{Name: "data", Text: "{i:D | " +
				"    ∀j:num. " +
				"        j < n ⇒ " +
				"        «maps»(i, j) ∧ " +
				"        probe_on(K(i), ν(i), Y(i, j), I, «taps»(i, j)) ∧ " +
				"        «source»(i) ∧ " +
				"        «images»(i, j)}"},
			{Name: "agree", Text: "λi:D. λx y:(num → num). ∀j:num. " +
				"    j < n ⇒ «projected»(i, j, x) = «projected»(i, j, y)"},
			{Name: "valid", Text: "λi:D. ∀j:num. " +
				"    j < n ⇒ abelian_group_on(Y(i, j)) ∧ finite(Y(i, j).carrier) ∧ «images»(i, j)"},
			{Name: "same", Text: "λi:D. ∀x y:(num → num). " +
				"    x ∈ cone_assignments(C(i)) ∧ y ∈ cone_assignments(C(i)) ⇒ " +
				"    (f(i, x) = f(i, y) ⇔ «agree»(i, x, y))"},
			{Name: "good", Text: "{i:D | " +
				"    fst(I) < snd(I) ∧ " +
				"    depth_site(h) ∈ vec_plane ∧ " +
				"    (abelian_group_on(X(i)) ∧ finite(X(i).carrier) ∧ «source»(i)) ∧ " +
				"    «valid»(i) ∧ " +
				"    «same»(i)}"},
			{Name: "read", Text: "λi:D. probe_list_cost(K(i), p(i), C(i), «pull»(i), λj:num. f(i), n)"},
			{Name: "list", Text: "λi:D. probe_list_cost(K(i), p(i), C(i), «taps»(i), «projected»(i), n)"},
			{Name: "single", Text: "λi:D. " +
				"    probe_cost(K(i), p(i), C(i), probe_tap(K(i), X(i), I, depth_site(h)), f(i))"},
		},
	},
		func(
			a *Argument,
			U *Expr[Set[Set[D]]],
			K *Arrow[D, FieldOps[A]],
			ν *Arrow2[D, A, Real],
			p *Arrow2[D, SiteTensor[A, Fun[Nat, Real]], Real],
			C *Arrow[D, ConeContext[A]],
			X *Arrow[D, GroupOps[Nat]],
			Y *Arrow2[D, Nat, GroupOps[Nat]],
			ψ *Expr[Fun3[D, Nat, Nat, Nat]],
			I *Expr[Prod[Real, Real]],
			c, h *Expr[Real],
			n *Expr[Nat],
			f *Arrow2[D, Fun[Nat, Nat], Nat],
			system, context, sector, groups, argument, floor Fact,
		) {
			images := a.Have(
				"Every homomorphism takes the source argument to a valid projected argument",
				"∀i:D. ∀j:num. group_homomorphism(X(i), Y(i, j), ψ(i, j)) ∧ «source»(i) ⇒ «images»(i, j)",
				Derive(func(b *Argument) {
					i := b.FixAs[D]("i")
					j := b.FixAs[Nat]("j")
					given := b.Conjuncts(
						b.Assume(),
						"The projection is a homomorphism",
						"The source argument is valid")
					source := b.Unfolded(given[1], cone_probe.ProbeArgumentDef)
					values := b.Conjuncts(
						b.Unfolded(source, cone_context.ConeTypeDef),
						"The sector determines the source value",
						"The source value lies in the group")
					b.Show(
						"Check locality and membership after projection",
						Simp(Fwd(cone_probe.ProbeArgumentDef), Fwd(cone_context.ConeTypeDef)),
						SplitConj(
							Case(
								"Agreement on the sector gives equal projections",
								Derive(func(d *Argument) {
									x := d.FixAs[Fun[Nat, Nat]]("x")
									y := d.FixAs[Fun[Nat, Nat]]("y")
									d.Show(
										"Apply the projection to equal source values",
										By(d.Assume(), values[0].At(x, y)))
								})),
							Case(
								"The projected value lies in the target group",
								Derive(func(d *Argument) {
									x := d.FixAs[Fun[Nat, Nat]]("x")
									d.Show(
										"Apply the homomorphism to a member of the source group",
										By(
											values[1].At(x),
											d.Assume(),
											given[0],
											group_homomorphism.MapIn.At(
												X.Apply(i), Y.Apply(i, j), d.TermAs[Fun[Nat, Nat]]("ψ(i, j)"), f.Apply(i, x))))
								}))))
				}))
			pullData := a.Have(
				"All target taps and projected arguments are valid on the common set",
				"«groups» ∩ {i:D | «source»(i)} ∩ «functional» ⊆ «data»",
				Derive(func(b *Argument) {
					taps := b.Have(
						"Each finite abelian target admits a tap at the common height",
						Statement{
							Binders: "∀i:D. ∀j:num.",
							Hypotheses: []string{
								"tensor_functional(K(i), ν(i), p(i))",
								"abelian_group_on(Y(i, j))",
								"finite(Y(i, j).carrier)",
							},
							Conclusion: "probe_on(K(i), ν(i), Y(i, j), I, «taps»(i, j))",
						},
						Derive(func(d *Argument) {
							i := d.FixAs[D]("i")
							j := d.FixAs[Nat]("j")
							d.Show(
								"Use the tap law at the common depth site",
								By(
									sector,
									d.Assume(),
									plane_sector.DepthSiteInPlane.At(h),
									cone_probe.ProbeTapOn.At(
										K.Apply(i),
										d.TermAs[Fun[A, Real]]("ν(i)"),
										d.TermAs[Fun[SiteTensor[A, Fun[Nat, Real]], Real]]("p(i)"),
										Y.Apply(i, j),
										I,
										d.TermAs[Fun[Nat, Real]]("depth_site(h)"))))
						}))
					b.Show(
						"Combine the target taps with the projected arguments and the floor site",
						BySets(taps, images, plane_sector.DepthSiteInPlane.At(c)))
				}))
			separate := a.Have(
				"Joint separation gives the same equality relation on assignments",
				"«groups» ∩ {i:D | «source»(i)} ⊆ «good»",
				Derive(func(b *Argument) {
					carrier := b.Have(
						"The source values lie in the carrier where the maps separate points",
						"∀i:D. «source»(i) ⇒ ∀x:(num → num). x ∈ cone_assignments(C(i)) ⇒ f(i, x) ∈ X(i).carrier",
						Derive(func(d *Argument) {
							i := d.FixAs[D]("i")
							d.Show(
								"Use the carrier condition of the source argument",
								By(
									d.Assume(),
									cone_probe.ProbeArgumentDef.At(
										C.Apply(i), X.Apply(i), I, d.TermAs[Fun[Fun[Nat, Nat], Nat]]("f(i)"))))
						}))
					b.Show(
						"The projected values agree exactly when the original values agree",
						BySets(images, carrier, sector, plane_sector.DepthSiteInPlane.At(h)))
				}))
			filter := a.Have(
				"Tensor functionals occur on a large set",
				"ultra_on(U) ∧ «functional» ∈ U",
				By(system, probe_limit.ProbeLimitSystemDef.At(U, K, ν, p)))
			indices := a.Unfolded(argument, probe_limit.ProbeLimitArgumentDef)
			laws := ultrafilter.UltraOnDef.At(U)
			valid := a.Have(
				"Both comparisons hold on large sets",
				"«data» ∈ U ∧ «good» ∈ U",
				By(groups, indices, separate, pullData, filter, laws))
			read := a.Have(
				"The supplied floor lets us read each pullback on the projected value",
				"ultra_equal(U, «read», «list»)",
				By(
					system,
					context,
					valid,
					floor,
					probe_limit.ProbeLimitListPullReading.At(
						U,
						K,
						ν,
						p,
						C,
						a.TermAs[Fun2[D, Nat, GroupOps[Nat]]]("λi:D. λj:num. X(i)"),
						Y,
						a.TermAs[Fun2[D, Nat, Prod[Real, Real]]]("λi:D. λj:num. I"),
						ψ,
						a.TermAs[Fun3[D, Nat, Nat, Real]]("λi:D. λj:num. depth_site(c)"),
						a.TermAs[Fun2[D, Nat, ConeProbe[A]]]("«taps»"),
						a.TermAs[Fun3[D, Nat, Fun[Nat, Nat], Nat]]("λi:D. λj:num. f(i)"),
						n)))
			single := a.Have(
				"At the same height the separating list costs one tap",
				"ultra_equal(U, «list», «single»)",
				By(
					system,
					context,
					valid,
					probe_limit.ProbeLimitListTapSingle.At(
						U,
						K,
						ν,
						p,
						C,
						X,
						Y,
						a.TermAs[Fun[D, Prod[Real, Real]]]("λi:D. I"),
						a.TermAs[Fun2[D, Nat, Real]]("λi:D. depth_site(h)"),
						f,
						a.TermAs[Fun3[D, Nat, Fun[Nat, Nat], Nat]]("«projected»"),
						n)))
			a.Show(
				"Compose the pullback comparison with the single tap comparison",
				By(
					filter,
					read,
					single,
					probe_limit.UltraEqualTransitive.At(U,
						a.TermAs[Fun[D, Real]]("«read»"),
						a.TermAs[Fun[D, Real]]("«list»"),
						a.TermAs[Fun[D, Real]]("«single»"))))
		}),
})}
