package term_circuit

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/analysis/finite_polyhedra"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/topology/ultrafilter"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_probe"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_context"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_translation"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/plane_sector"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/probe_lattice"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/probe_limit"
	"github.com/euc-ai/xugo/library/registry"
)

// ProbeLimitTapImage — a function of a tapped value is tapped at every
// lower depth, provided it takes values in the target group.
var ProbeLimitTapImage = probeLimitTapImageThm{family.Add(registry.ProofEntry{
	Name: "ProbeLimitTapImage",
	Key:  "prop_a1ecc89d47ddc148",
	Build: family.Sections(Statement{
		Binders: "∀U:set(set(D)). " +
			"∀K:(D → field_ops(A)). " +
			"∀ν:(D → A → real). " +
			"∀p:(D → site_tensor(A, num → real) → real). " +
			"∀C:(D → cone_context(A)). " +
			"∀X Y:(D → group_ops(num)). " +
			"∀ψ:(D → num → num). " +
			"∀I:prod(real, real). " +
			"∀f:(D → (num → num) → num). " +
			"∀h c:real.",
		Hypotheses: []string{
			"probe_limit_system(U, K, ν, p)",
			"probe_limit_context(U, K, ν, C)",
			"{i:D | abelian_group_on(X(i)) ∧ finite(X(i).carrier)} ∈ U",
			"{i:D | abelian_group_on(Y(i)) ∧ finite(Y(i).carrier)} ∈ U",
			"fst(I) < snd(I)",
			"c ≤ h",
			"probe_limit_argument(U, C, X, λi:D. I, f)",
			"probe_limit_argument(U, C, Y, λi:D. I, «image»)",
			"probe_limit_supplied(U, K, ν, p, C, λi:D. probe_tap(K(i), X(i), I, depth_site(h)), f)",
		},
		Conclusion: "probe_limit_supplied(U, " +
			"    K, " +
			"    ν, " +
			"    p, " +
			"    C, " +
			"    λi:D. probe_tap(K(i), Y(i), I, depth_site(c)), " +
			"    «image»)",
		Abbrev: Abbrev{
			{Name: "image", Text: "λi:D. λx:(num → num). ψ(i, f(i, x))"},
			{Name: "ports", Text: "λi:D. " +
				"    fst(I) < snd(I) ∧ " +
				"    abelian_group_on(Y(i)) ∧ " +
				"    finite(Y(i).carrier) ∧ " +
				"    depth_site(c) ∈ vec_plane ∧ " +
				"    (∀j:num. " +
				"        j < 1 ⇒ " +
				"        abelian_group_on(X(i)) ∧ " +
				"        finite(X(i).carrier) ∧ " +
				"        depth_site(h) ∈ vec_plane ∧ " +
				"        (λk:num. depth_site(c, k) - depth_site(h, k)) ∈ sector_rear_cone(I)) ∧ " +
				"    (∀x:(num → num). x ∈ cone_assignments(C(i)) ⇒ ψ(i, f(i, x)) ∈ Y(i).carrier) ∧ " +
				"    (∀x y:(num → num). " +
				"        x ∈ cone_assignments(C(i)) ∧ " +
				"        y ∈ cone_assignments(C(i)) ∧ " +
				"        (∀j:num. j < 1 ⇒ f(i, x) = f(i, y)) ⇒ " +
				"        ψ(i, f(i, x)) = ψ(i, f(i, y)))"},
		},
	}, func(
		ctx *Script,
		headline string,
	) *GoalStackNode {
		rear := ctx.Lemma(Statement{
			Binders: "∀I:prod(real, real). ∀c h:real.",
			Hypotheses: []string{
				"c ≤ h",
			},
			Conclusion: "(λk:num. depth_site(c, k) - depth_site(h, k)) ∈ sector_rear_cone(I)"}, func(
			a *Argument,
			I *Expr[Prod[Real, Real]],
			c, h *Expr[Real],
			lower Fact,
		) {
			difference := a.Have(
				"The displacement is vertical",
				"(λk:num. depth_site(c, k) - depth_site(h, k)) = depth_site(c - h)",
				Derive(func(b *Argument) {
					b.Do(Funext())
					b.FixAs[Nat]("k")
					b.Show(
						"Only the second coordinate varies",
						ByArith(plane_sector.DepthSiteDef))
				}))
			nonpositive := a.Have(
				"Every slope reads the same nonpositive displacement",
				"∀s:real. dot⟨2⟩(real_add, real_mul, depth_site(c - h), slope_direction(s)) ≤ &0",
				Derive(func(b *Argument) {
					b.FixAs[Real]("s")
					b.Show(
						"Read both coordinates",
						Simp(
							Fwd(finite_polyhedra.PlaneDotCoordinates),
							Fwd(plane_sector.DepthSiteDef),
							Fwd(plane_sector.SlopeDirectionDef)),
						ByArith(lower))
				}))
			a.Show(
				"The entire sector sees a rear displacement",
				difference.Rw(),
				Unfold(plane_sector.SectorRearConeDef),
				BySets(nonpositive, plane_sector.DepthSiteInPlane))
		})
		return ctx.Theorem(headline, func(
			a *Argument,
			U *Expr[Set[Set[D]]],
			K *Arrow[D, FieldOps[A]],
			ν *Arrow2[D, A, Real],
			p *Arrow2[D, SiteTensor[A, Fun[Nat, Real]], Real],
			C *Arrow[D, ConeContext[A]],
			X, Y *Arrow[D, GroupOps[Nat]],
			ψ *Arrow2[D, Nat, Nat],
			I *Expr[Prod[Real, Real]],
			f *Arrow2[D, Fun[Nat, Nat], Nat],
			h, c *Expr[Real],
			system, context, source, target, positive, lower, input, output, tapped Fact,
		) {
			pointwise := a.Have(
				"At a common index the single input determines the image",
				Statement{
					Binders: "∀i:D.",
					Hypotheses: []string{
						"abelian_group_on(X(i)) ∧ " +
							"finite(X(i).carrier) ∧ " +
							"abelian_group_on(Y(i)) ∧ " +
							"finite(Y(i).carrier) ∧ " +
							"probe_argument(C(i), Y(i), I, «image»(i))",
					},
					Conclusion: "«ports»(i)"},
				Derive(func(b *Argument) {
					i := b.FixAs[D]("i")
					data := b.Assume()
					determined := b.Have(
						"It suffices to compare input zero",
						"∀x y:(num → num). (∀j:num. j < 1 ⇒ f(i, x) = f(i, y)) ⇒ ψ(i, f(i, x)) = ψ(i, f(i, y))",
						Derive(func(c *Argument) {
							c.FixAs[Fun[Nat, Nat]]("x")
							c.FixAs[Fun[Nat, Nat]]("y")
							equal := c.Assume()
							c.Show(
								"Apply the same function",
								ByArith(equal.At(c.TermAs[Nat]("0"))))
						}))
					b.Show(
						"The target carries the output and its site lies behind the input site",
						By(
							determined,
							lower,
							positive,
							data,
							plane_sector.DepthSiteInPlane.At(h),
							plane_sector.DepthSiteInPlane.At(c),
							At(rear, I, c, h),
							cone_probe.ProbeArgumentDef.At(
								C.Apply(i), Y.Apply(i), I, b.TermAs[Fun[Fun[Nat, Nat], Nat]]("«image»(i)"))))
				}))
			included := a.Have(
				"The two groups and the output argument suffice",
				"{i:D | abelian_group_on(X(i)) ∧ finite(X(i).carrier)} ∩ "+
					"{i:D | abelian_group_on(Y(i)) ∧ finite(Y(i).carrier)} ∩ "+
					"{i:D | probe_argument(C(i), Y(i), I, «image»(i))} ⊆ "+
					"{i:D | «ports»(i)}",
				BySets(pointwise))
			admissible := a.Have(
				"These conditions hold on a large set",
				"{i:D | «ports»(i)} ∈ U",
				By(
					source,
					target,
					a.Unfolded(output, probe_limit.ProbeLimitArgumentDef),
					included,
					system,
					probe_limit.ProbeLimitSystemDef.At(U, K, ν, p),
					ultrafilter.UltraOnDef.At(U)))
			a.Show(
				"Read the function of one tapped input",
				By(
					admissible,
					context,
					system,
					input,
					tapped,
					probe_limit.ProbeLimitTapFunctionSupplied.At(
						U,
						K,
						ν,
						p,
						C,
						a.TermAs[Nat]("1"),
						a.TermAs[Fun2[D, Nat, GroupOps[Nat]]]("λi:D. λj:num. X(i)"),
						Y,
						a.TermAs[Fun[D, Prod[Real, Real]]]("λi:D. I"),
						a.TermAs[Fun3[D, Nat, Nat, Real]]("λi:D. λj:num. depth_site(h)"),
						a.TermAs[Fun2[D, Nat, Real]]("λi:D. depth_site(c)"),
						a.TermAs[Fun3[D, Nat, Fun[Nat, Nat], Nat]]("λi:D. λj:num. f(i)"),
						a.TermAs[Fun2[D, Fun[Nat, Nat], Nat]]("«image»"))))
		})
	}),
})}

// ProbeLimitArgumentImage — a homomorphism preserves the sector type
// of an argument and sends each of its values into the target carrier.
var ProbeLimitArgumentImage = probeLimitArgumentImageThm{family.Add(registry.ProofEntry{
	Name: "ProbeLimitArgumentImage",
	Key:  "prop_b1b14899c586cafe",
	Build: family.Theorem(Statement{
		Binders: "∀U:set(set(D)). " +
			"∀C:(D → cone_context(A)). " +
			"∀X Y:(D → group_ops(num)). " +
			"∀ψ:(D → num → num). " +
			"∀I:prod(real, real). " +
			"∀f:(D → (num → num) → num).",
		Hypotheses: []string{
			"ultra_on(U)",
			"{i:D | group_homomorphism(X(i), Y(i), ψ(i))} ∈ U",
			"probe_limit_argument(U, C, X, λi:D. I, f)",
		},
		Conclusion: "probe_limit_argument(U, C, Y, λi:D. I, «image»)",
		Abbrev:     Abbrev{{Name: "image", Text: "λi:D. λx:(num → num). ψ(i, f(i, x))"}},
	}, func(
		a *Argument,
		U *Expr[Set[Set[D]]],
		C *Arrow[D, ConeContext[A]],
		X, Y *Arrow[D, GroupOps[Nat]],
		ψ *Arrow2[D, Nat, Nat],
		I *Expr[Prod[Real, Real]],
		f *Arrow2[D, Fun[Nat, Nat], Nat],
		filter, groups, given Fact,
	) {
		pointwise := a.Have(
			"Apply the homomorphism to the value on each assignment",
			Statement{
				Binders: "∀i:D.",
				Hypotheses: []string{
					"group_homomorphism(X(i), Y(i), ψ(i))",
					"probe_argument(C(i), X(i), I, f(i))",
				},
				Conclusion: "probe_argument(C(i), Y(i), I, «image»(i))"},
			Derive(func(b *Argument) {
				i := b.FixAs[D]("i")
				h := b.Conjuncts(
					b.Assume(),
					"The map is a homomorphism",
					"The source argument is valid")
				data := b.Conjuncts(
					b.Unfolded(h[1], cone_probe.ProbeArgumentDef),
					"The argument depends only on its sector",
					"Its values lie in the carrier")
				local := b.Unfolded(data[0], cone_context.ConeTypeDef)
				b.Show(
					"Check locality and the carrier",
					Simp(Fwd(cone_probe.ProbeArgumentDef), Fwd(cone_context.ConeTypeDef)),
					SplitConj(
						Case(
							"Assignments agreeing on the sector have equal images",
							Derive(func(c *Argument) {
								x := c.FixAs[Fun[Nat, Nat]]("x")
								y := c.FixAs[Fun[Nat, Nat]]("y")
								c.Show(
									"Their original values agree",
									By(c.Assume(), local.At(x, y)))
							})),
						Case(
							"The image lies in the target group",
							Derive(func(c *Argument) {
								x := c.FixAs[Fun[Nat, Nat]]("x")
								c.Show(
									"Use the carrier law of the homomorphism",
									By(
										data[1].At(x),
										c.Assume(),
										h[0],
										group_homomorphism.MapIn.At(
											X.Apply(i), Y.Apply(i), c.TermAs[Fun[Nat, Nat]]("ψ(i)"), f.Apply(i, x))))
							}))))
			}))
		included := a.Have(
			"Intersect the homomorphism and argument conditions",
			"{i:D | group_homomorphism(X(i), Y(i), ψ(i))} ∩ {i:D | probe_argument(C(i), X(i), I, f(i))} ⊆ "+
				"{i:D | probe_argument(C(i), Y(i), I, «image»(i))}",
			BySets(pointwise))
		indices := a.Unfolded(given, probe_limit.ProbeLimitArgumentDef)
		a.Show(
			"These indices form a large set",
			Simp(Fwd(probe_limit.ProbeLimitArgumentDef)),
			By(filter, groups, indices, included, ultrafilter.UltraOnDef.At(U)))
	}),
})}

// ProbeLimitDepthTapOn — vertical taps at a fixed depth give limit
// probes on every sector of positive width.
var ProbeLimitDepthTapOn = probeLimitDepthTapOnThm{family.Add(registry.ProofEntry{
	Name: "ProbeLimitDepthTapOn",
	Key:  "prop_9f4b829c2e2cc024",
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
			"{i:D | abelian_group_on(X(i)) ∧ finite(X(i).carrier)} ∈ U",
			"fst(I) < snd(I)",
		},
		Conclusion: "probe_limit_on(U, " +
			"    K, " +
			"    ν, " +
			"    X, " +
			"    λi:D. I, " +
			"    λi:D. probe_tap(K(i), X(i), I, depth_site(h)))"}, func(
		a *Argument,
		U *Expr[Set[Set[D]]],
		K *Arrow[D, FieldOps[A]],
		ν *Arrow2[D, A, Real],
		p *Arrow2[D, SiteTensor[A, Fun[Nat, Real]], Real],
		X *Arrow[D, GroupOps[Nat]],
		I *Expr[Prod[Real, Real]],
		h *Expr[Real],
		system, groups, positive Fact,
	) {
		valid := a.Have(
			"Tapping a finite group gives a probe",
			Statement{
				Binders: "∀i:D.",
				Hypotheses: []string{
					"tensor_functional(K(i), ν(i), p(i))",
					"abelian_group_on(X(i)) ∧ finite(X(i).carrier)",
				},
				Conclusion: "probe_on(K(i), ν(i), X(i), I, probe_tap(K(i), X(i), I, depth_site(h)))"},
			Derive(func(b *Argument) {
				i := b.FixAs[D]("i")
				data := b.Assume()
				b.Show(
					"The depth site lies in the plane",
					By(
						positive,
						data,
						plane_sector.DepthSiteInPlane,
						cone_probe.ProbeTapOn.At(
							K.Apply(i),
							b.TermAs[Fun[A, Real]]("ν(i)"),
							b.TermAs[Fun[SiteTensor[A, Fun[Nat, Real]], Real]]("p(i)"),
							X.Apply(i),
							I,
							b.TermAs[Fun[Nat, Real]]("depth_site(h)"))))
			}))
		included := a.Have(
			"Take indices with both conditions",
			"{i:D | tensor_functional(K(i), ν(i), p(i))} ∩ "+
				"{i:D | abelian_group_on(X(i)) ∧ finite(X(i).carrier)} ⊆ "+
				"{i:D | probe_on(K(i), ν(i), X(i), I, probe_tap(K(i), X(i), I, depth_site(h)))}",
			BySets(valid))
		a.Show(
			"The tap is a limit probe",
			Simp(Fwd(probe_limit.ProbeLimitOnDef)),
			By(
				groups,
				included,
				system,
				probe_limit.ProbeLimitSystemDef.At(U, K, ν, p),
				ultrafilter.UltraOnDef.At(U)))
	}),
})}

// ProbeLimitPullFloor gives the port and the lower bound of a pulled probe.
// Its floor remains visible even when the map has a kernel.
var ProbeLimitPullFloor = probeLimitPullFloorThm{family.Add(registry.ProofEntry{
	Name: "ProbeLimitPullFloor",
	Key:  "prop_db808dc32dacab69",
	Build: family.Theorem(Statement{
		Binders: "∀U:set(set(D)). " +
			"∀K:(D → field_ops(A)). " +
			"∀ν:(D → A → real). " +
			"∀p:(D → site_tensor(A, num → real) → real). " +
			"∀X Y:(D → group_ops(num)). " +
			"∀ψ:(D → num → num). " +
			"∀I:prod(real, real). " +
			"∀c:real. " +
			"∀F:(D → cone_probe(A)).",
		Hypotheses: []string{
			"probe_limit_system(U, K, ν, p)",
			"«ports» ∈ U",
			"probe_limit_on(U, K, ν, Y, λi:D. I, F)",
		},
		Conclusion: "probe_limit_on(U, K, ν, X, λi:D. I, «pull») ∧ " +
			"probe_limit_below(U, K, p, «floor», «pull») ∧ " +
			"«guard» ∈ U",
		Abbrev: Abbrev{
			{Name: "pull", Text: "λi:D. probe_pull(K(i), ψ(i), X(i), depth_site(c), F(i))"},
			{Name: "floor", Text: "λi:D. probe_tap(K(i), X(i), I, depth_site(c))"},
			{Name: "validPull", Text: "{i:D | probe_on(K(i), ν(i), X(i), I, «pull»(i))}"},
			{Name: "withFloor", Text: "{i:D | probe_below(K(i), p(i), «floor»(i), «pull»(i))}"},
			{Name: "ports", Text: "{i:D | " +
				"    abelian_group_on(X(i)) ∧ " +
				"    finite(X(i).carrier) ∧ " +
				"    group_homomorphism(X(i), Y(i), ψ(i)) ∧ " +
				"    abelian_group_on(Y(i)) ∧ " +
				"    finite(Y(i).carrier)}"},
			{Name: "guard", Text: "{i:D | " +
				"    abelian_group_on(X(i)) ∧ " +
				"    finite(X(i).carrier) ∧ " +
				"    group_homomorphism(X(i), Y(i), ψ(i)) ∧ " +
				"    depth_site(c) ∈ vec_plane}"},
		},
	}, func(
		a *Argument,
		U *Expr[Set[Set[D]]],
		K *Arrow[D, FieldOps[A]],
		ν *Arrow2[D, A, Real],
		p *Arrow2[D, SiteTensor[A, Fun[Nat, Real]], Real],
		X, Y *Arrow[D, GroupOps[Nat]],
		ψ *Arrow2[D, Nat, Nat],
		I *Expr[Prod[Real, Real]],
		c *Expr[Real],
		F *Arrow[D, ConeProbe[A]],
		system, groups, given Fact,
	) {
		filter := a.Have(
			"The system is indexed by an ultrafilter",
			"ultra_on(U)",
			By(system, probe_limit.ProbeLimitSystemDef.At(U, K, ν, p)))
		laws := ultrafilter.UltraOnDef.At(U)
		admits := a.Have(
			"The source group and the depth site admit the pullback",
			"«ports» ⊆ «guard»",
			BySets(plane_sector.DepthSiteInPlane.At(c)))
		guard := a.Have(
			"The homomorphism and the site are admissible on a large set",
			"«guard» ∈ U",
			By(filter, groups, admits, laws))
		pointwise := a.Have(
			"A pullback contains the source tap at its floor",
			Statement{
				Binders: "∀i:D.",
				Hypotheses: []string{
					"tensor_functional(K(i), ν(i), p(i))",
					"abelian_group_on(X(i)) ∧ " +
						"finite(X(i).carrier) ∧ " +
						"group_homomorphism(X(i), Y(i), ψ(i)) ∧ " +
						"depth_site(c) ∈ vec_plane",
					"probe_on(K(i), ν(i), Y(i), I, F(i))",
				},
				Conclusion: "probe_on(K(i), ν(i), X(i), I, «pull»(i)) ∧ " +
					"probe_below(K(i), p(i), «floor»(i), «pull»(i))"},
			Derive(func(b *Argument) {
				i := b.FixAs[D]("i")
				price := b.TermAs[Fun[SiteTensor[A, Fun[Nat, Real]], Real]]("p(i)")
				site := b.TermAs[Fun[Nat, Real]]("depth_site(c)")
				b.Show(
					"Read the floor from the added label",
					By(
						b.Assume(),
						probe_lattice.ProbePullOn.At(
							K.Apply(i),
							b.TermAs[Fun[A, Real]]("ν(i)"),
							price,
							X.Apply(i),
							Y.Apply(i),
							I,
							b.TermAs[Fun[Nat, Nat]]("ψ(i)"),
							site,
							F.Apply(i)),
						probe_lattice.ProbeAboveFloorDef.At(
							K.Apply(i), price, X.Apply(i), I, site, b.TermAs[ConeProbe[A]]("«pull»(i)"))))
			}))
		included := a.Have(
			"Both conclusions hold at the common good indices",
			"{i:D | tensor_functional(K(i), ν(i), p(i))} ∩ "+
				"«guard» ∩ "+
				"{i:D | probe_on(K(i), ν(i), Y(i), I, F(i))} ⊆ "+
				"«validPull» ∩ «withFloor»",
			BySets(pointwise))
		common := a.Have(
			"Both sets are large",
			"«validPull» ∈ U ∧ «withFloor» ∈ U",
			Derive(func(b *Argument) {
				joint := b.Have(
					"Intersect the functional, map and probe conditions",
					"«validPull» ∩ «withFloor» ∈ U",
					By(
						system,
						guard,
						b.Unfolded(given, probe_limit.ProbeLimitOnDef),
						included,
						probe_limit.ProbeLimitSystemDef.At(U, K, ν, p),
						ultrafilter.UltraOnDef.At(U)))
				parts := b.Have(
					"Each set contains the intersection",
					"(«validPull» ∩ «withFloor» ⊆ «validPull») ∧ («validPull» ∩ «withFloor» ⊆ «withFloor»)",
					BySets())
				b.Show(
					"Enlarge to either set",
					By(joint, parts, filter, laws))
			}))
		below := a.Have(
			"The defect vanishes in the limit",
			"probe_limit_below(U, K, p, «floor», «pull»)",
			Derive(func(b *Argument) {
				b.Do(Simp(Fwd(probe_limit.ProbeLimitBelowDef), Fwd(probe_limit.UltraEqualDef)))
				b.FixAs[Real]("e")
				positive := b.Assume()
				zero := b.Have(
					"Zero is within the tolerance",
					"|&0 - &0| < e",
					ByArith(positive))
				small := b.Have(
					"Take the indices with zero defect",
					"«withFloor» ⊆ {i:D | |probe_defect(K(i), p(i), «floor»(i), «pull»(i)) - &0| < e}",
					Simp(Fwd(probe_lattice.ProbeBelowDef)),
					BySets(zero))
				b.Show(
					"These indices form a large set",
					By(filter, common, small, laws))
			}))
		a.Show(
			"Collect the pullback and its lower bound",
			Simp(Fwd(probe_limit.ProbeLimitOnDef)),
			By(common, below, guard))
	}),
})}

// ProbeLimitPullBelow compares a pullback to a source probe.
// A source tap above both the floor and the requested image tap supplies
// both readings, hence supplies the pullback.
var ProbeLimitPullBelow = probeLimitPullBelowThm{family.Add(registry.ProofEntry{
	Name: "ProbeLimitPullBelow",
	Key:  "prop_b82289f963ecb167",
	Build: family.Theorem(Statement{
		Binders: "∀U:set(set(D)). " +
			"∀K:(D → field_ops(A)). " +
			"∀ν:(D → A → real). " +
			"∀p:(D → site_tensor(A, num → real) → real). " +
			"∀X Y:(D → group_ops(num)). " +
			"∀ψ:(D → num → num). " +
			"∀I:prod(real, real). " +
			"∀h t c:real. " +
			"∀G F:(D → cone_probe(A)).",
		Hypotheses: []string{
			"probe_limit_system(U, K, ν, p)",
			"«ports» ∈ U",
			"fst(I) < snd(I)",
			"c ≤ h",
			"t ≤ h",
			"probe_limit_on(U, K, ν, X, λi:D. I, G)",
			"probe_limit_on(U, K, ν, Y, λi:D. I, F)",
			"probe_limit_below(U, K, p, «sourceTap», G)",
			"probe_limit_below(U, K, p, F, «targetTap»)",
		},
		Conclusion: "probe_limit_below(U, K, p, «pull», G)",
		Abbrev: Abbrev{
			{Name: "image", Text: "λi:D. λx:(num → num). ψ(i, f(i, x))"},
			{Name: "pull", Text: "λi:D. probe_pull(K(i), ψ(i), X(i), depth_site(c), F(i))"},
			{Name: "sourceTap", Text: "λi:D. probe_tap(K(i), X(i), I, depth_site(h))"},
			{Name: "targetTap", Text: "λi:D. probe_tap(K(i), Y(i), I, depth_site(t))"},
			{Name: "floor", Text: "λi:D. probe_tap(K(i), X(i), I, depth_site(c))"},
			{Name: "ports", Text: "{i:D | " +
				"    abelian_group_on(X(i)) ∧ " +
				"    finite(X(i).carrier) ∧ " +
				"    group_homomorphism(X(i), Y(i), ψ(i)) ∧ " +
				"    abelian_group_on(Y(i)) ∧ " +
				"    finite(Y(i).carrier)}"},
		},
	}, func(
		a *Argument,
		U *Expr[Set[Set[D]]],
		K *Arrow[D, FieldOps[A]],
		ν *Arrow2[D, A, Real],
		p *Arrow2[D, SiteTensor[A, Fun[Nat, Real]], Real],
		X, Y *Arrow[D, GroupOps[Nat]],
		ψ *Arrow2[D, Nat, Nat],
		I *Expr[Prod[Real, Real]],
		h, t, c *Expr[Real],
		G, F *Arrow[D, ConeProbe[A]],
		system, groups, positive, floorBelow, imageBelow, source, target, sourceOrder, targetOrder Fact,
	) {
		filter := a.Have(
			"The index family is an ultrafilter",
			"ultra_on(U)",
			By(system, probe_limit.ProbeLimitSystemDef.At(U, K, ν, p)))
		mapIndices := a.Have(
			"Project to the homomorphism",
			"«ports» ⊆ {i:D | group_homomorphism(X(i), Y(i), ψ(i))}",
			BySets())
		hom := a.Have(
			"The argument can be mapped on a large set",
			"{i:D | group_homomorphism(X(i), Y(i), ψ(i))} ∈ U",
			By(groups, mapIndices, filter, ultrafilter.UltraOnDef.At(U)))
		sourceIndices := a.Have(
			"Project to the source group",
			"«ports» ⊆ {i:D | abelian_group_on(X(i)) ∧ finite(X(i).carrier)}",
			BySets())
		targetIndices := a.Have(
			"Project to the target group",
			"«ports» ⊆ {i:D | abelian_group_on(Y(i)) ∧ finite(Y(i).carrier)}",
			BySets())
		finiteSource := a.Have(
			"The source groups are finite abelian on a large set",
			"{i:D | abelian_group_on(X(i)) ∧ finite(X(i).carrier)} ∈ U",
			By(groups, sourceIndices, filter, ultrafilter.UltraOnDef.At(U)))
		finiteTarget := a.Have(
			"The same holds for the target groups",
			"{i:D | abelian_group_on(Y(i)) ∧ finite(Y(i).carrier)} ∈ U",
			By(groups, targetIndices, filter, ultrafilter.UltraOnDef.At(U)))
		input := a.Have(
			"The source tap is a probe",
			"probe_limit_on(U, K, ν, X, λi:D. I, «sourceTap»)",
			By(system, finiteSource, positive, At(ProbeLimitDepthTapOn, U, K, ν, p, X, I, h)))
		output := a.Have(
			"The image tap is a probe",
			"probe_limit_on(U, K, ν, Y, λi:D. I, «targetTap»)",
			By(system, finiteTarget, positive, At(ProbeLimitDepthTapOn, U, K, ν, p, Y, I, t)))
		pull := a.Conjuncts(
			GroupPremises(system, groups, target, ProbeLimitPullFloor.At(U, K, ν, p, X, Y, ψ, I, c, F)),
			"The pullback is a probe",
			"It contains its floor",
			"Its data are admissible")
		reads := a.Have(
			"Every argument read by the source probe is read by the pullback",
			Statement{
				Binders: "∀C:(D → cone_context(A)). ∀f:(D → (num → num) → num).",
				Hypotheses: []string{
					"probe_limit_context(U, K, ν, C)",
					"probe_limit_argument(U, C, X, λi:D. I, f)",
					"probe_limit_supplied(U, K, ν, p, C, G, f)",
				},
				Conclusion: "probe_limit_supplied(U, K, ν, p, C, «pull», f)"},
			Derive(func(b *Argument) {
				C := b.FixAs[Fun[D, ConeContext[A]]]("C")
				f := b.FixAs[Fun2[D, Fun[Nat, Nat], Nat]]("f")
				given := b.Assume()
				mapped := b.Have(
					"The image is a valid argument",
					"probe_limit_argument(U, C, Y, λi:D. I, «image»)",
					By(filter, hom, given, At(ProbeLimitArgumentImage, U, C, X, Y, ψ, I, f)))
				tapped := b.Have(
					"The source probe supplies the tap at its depth",
					"probe_limit_supplied(U, K, ν, p, C, «sourceTap», f)",
					By(
						system,
						given,
						source,
						input,
						sourceOrder,
						probe_limit.ProbeLimitOrderSupply.At(
							U,
							K,
							ν,
							p,
							X,
							b.TermAs[Fun[D, Prod[Real, Real]]]("λi:D. I"),
							G,
							b.TermAs[Fun[D, ConeProbe[A]]]("«sourceTap»"))))
				floor := b.Have(
					"Lower the same tap to the floor",
					"probe_limit_supplied(U, K, ν, p, C, «floor», f)",
					By(
						system,
						given,
						finiteSource,
						positive,
						floorBelow,
						tapped,
						At(
							ProbeLimitTapImage,
							U,
							K,
							ν,
							p,
							C,
							X,
							X,
							b.TermAs[Fun2[D, Nat, Nat]]("λi:D. λx:num. x"),
							I,
							f,
							h,
							c)))
				image := b.Have(
					"Read the image at the target depth",
					"probe_limit_supplied(U, K, ν, p, C, «targetTap», «image»)",
					By(
						system,
						given,
						finiteSource,
						finiteTarget,
						positive,
						imageBelow,
						mapped,
						tapped,
						At(ProbeLimitTapImage, U, K, ν, p, C, X, Y, ψ, I, f, h, t)))
				read := b.Have(
					"The target probe reads that image",
					"probe_limit_supplied(U, K, ν, p, C, F, «image»)",
					By(
						system,
						given,
						mapped,
						output,
						target,
						targetOrder,
						image,
						probe_limit.ProbeLimitOrderSupply.At(
							U,
							K,
							ν,
							p,
							Y,
							b.TermAs[Fun[D, Prod[Real, Real]]]("λi:D. I"),
							b.TermAs[Fun[D, ConeProbe[A]]]("«targetTap»"),
							F)))
				b.Show(
					"With the floor supplied the pullback reads precisely this image",
					By(
						system,
						given,
						pull[2],
						target,
						floor,
						read,
						probe_limit.ProbeLimitPullReading.At(
							U,
							K,
							ν,
							p,
							X,
							Y,
							b.TermAs[Fun[D, Prod[Real, Real]]]("λi:D. I"),
							ψ,
							b.TermAs[Fun2[D, Nat, Real]]("λi:D. depth_site(c)"),
							C,
							F,
							f)))
			}))
		a.Show(
			"This universal supply implication is the required comparison",
			By(
				system,
				source,
				pull[0],
				reads,
				probe_limit.ProbeLimitOrderSupply.At(
					U,
					K,
					ν,
					p,
					X,
					a.TermAs[Fun[D, Prod[Real, Real]]]("λi:D. I"),
					G,
					a.TermAs[Fun[D, ConeProbe[A]]]("«pull»"))))
	}),
})}

// ProbeLimitPullAcross — an across probe reads the homomorphic image
// when its floor is at most both the old floor and the reading height.
// Compare its pullback with the given probe on each
// sector of the cut. The pullback itself supplies the floor needed to
// interpret its reading in the original context.
var ProbeLimitPullAcross = probeLimitPullAcrossThm{family.Add(registry.ProofEntry{
	Name: "ProbeLimitPullAcross",
	Key:  "prop_331a53f8db215e62",
	Build: family.Sections(Statement{
		Binders: "∀U:set(set(D)). " +
			"∀K:(D → field_ops(A)). " +
			"∀ν:(D → A → real). " +
			"∀p:(D → site_tensor(A, num → real) → real). " +
			"∀C:(D → cone_context(A)). " +
			"∀X Y:(D → group_ops(num)). " +
			"∀ψ:(D → num → num). " +
			"∀I J:prod(real, real). " +
			"∀b h c:real. " +
			"∀M N:(D → cone_probe(A)). " +
			"∀f:(D → (num → num) → num).",
		Hypotheses: []string{
			"probe_limit_system(U, K, ν, p)",
			"probe_limit_context(U, K, ν, C)",
			"{i:D | " +
				"    abelian_group_on(X(i)) ∧ " +
				"    finite(X(i).carrier) ∧ " +
				"    group_homomorphism(X(i), Y(i), ψ(i)) ∧ " +
				"    abelian_group_on(Y(i)) ∧ " +
				"    finite(Y(i).carrier)} ∈ " +
				"U",
			"fst(J) < snd(J)",
			"c ≤ b",
			"c ≤ h",
			"probe_limit_across(U, " +
				"    K, " +
				"    ν, " +
				"    p, " +
				"    X, " +
				"    I, " +
				"    J, " +
				"    depth_site(b), " +
				"    λi:D. probe_tap(K(i), X(i), J, depth_site(h)), " +
				"    M)",
			"probe_limit_across(U, " +
				"    K, " +
				"    ν, " +
				"    p, " +
				"    Y, " +
				"    I, " +
				"    J, " +
				"    depth_site(c), " +
				"    λi:D. probe_tap(K(i), Y(i), J, depth_site(h)), " +
				"    N)",
			"probe_limit_argument(U, C, X, λi:D. I, f)",
			"probe_limit_supplied(U, K, ν, p, C, M, f)",
		},
		Conclusion: "probe_limit_supplied(U, K, ν, p, C, N, «image»)",
		Abbrev: Abbrev{
			{Name: "image", Text: "λi:D. λx:(num → num). ψ(i, f(i, x))"},
			{Name: "floor", Text: "λi:D. probe_tap(K(i), X(i), I, depth_site(c))"},
			{Name: "ports", Text: "{i:D | " +
				"    abelian_group_on(X(i)) ∧ " +
				"    finite(X(i).carrier) ∧ " +
				"    group_homomorphism(X(i), Y(i), ψ(i)) ∧ " +
				"    abelian_group_on(Y(i)) ∧ " +
				"    finite(Y(i).carrier)}"},
			{Name: "restriction", Text: "λi:D. probe_restrict(F(i), J)"},
			{Name: "left", Text: "λi:D. probe_restrict(M(i), L)"},
			{Name: "right", Text: "λi:D. probe_restrict(N(i), L)"},
			{Name: "pulled", Text: "λi:D. probe_pull(K(i), ψ(i), X(i), depth_site(c), N(i))"},
		},
	}, func(
		ctx *Script,
		headline string,
	) *GoalStackNode {
		restricted := ctx.Lemma(Statement{
			Binders: "∀U:set(set(D)). " +
				"∀K:(D → field_ops(A)). " +
				"∀ν:(D → A → real). " +
				"∀X:(D → group_ops(num)). " +
				"∀I J:prod(real, real). " +
				"∀F:(D → cone_probe(A)).",
			Hypotheses: []string{
				"ultra_on(U)",
				"probe_limit_on(U, K, ν, X, λi:D. I, F)",
				"fst(J) < snd(J)",
			},
			Conclusion: "probe_limit_on(U, K, ν, X, λi:D. J, «restriction»)"}, func(
			a *Argument,
			U *Expr[Set[Set[D]]],
			K *Arrow[D, FieldOps[A]],
			ν *Arrow2[D, A, Real],
			X *Arrow[D, GroupOps[Nat]],
			I, J *Expr[Prod[Real, Real]],
			F *Arrow[D, ConeProbe[A]],
			filter, given, positive Fact,
		) {
			valid := a.Have(
				"Restriction is defined on every positive piece",
				Statement{
					Binders: "∀i:D.",
					Hypotheses: []string{
						"probe_on(K(i), ν(i), X(i), I, F(i))",
					},
					Conclusion: "probe_on(K(i), ν(i), X(i), J, probe_restrict(F(i), J))"},
				Derive(func(b *Argument) {
					i := b.FixAs[D]("i")
					b.Show(
						"Use the same probe with the new input sector",
						By(
							b.Assume(),
							positive,
							probe_limit.ProbeRestrictOn.At(
								K.Apply(i), b.TermAs[Fun[A, Real]]("ν(i)"), X.Apply(i), I, J, F.Apply(i))))
				}))
			included := a.Have(
				"Keep all indices with a valid probe",
				"{i:D | probe_on(K(i), ν(i), X(i), I, F(i))} ⊆ "+
					"{i:D | probe_on(K(i), ν(i), X(i), J, probe_restrict(F(i), J))}",
				BySets(valid))
			a.Show(
				"Restriction gives a limit probe",
				Simp(Fwd(probe_limit.ProbeLimitOnDef)),
				By(filter, a.Unfolded(given, probe_limit.ProbeLimitOnDef), included, ultrafilter.UltraOnDef.At(U)))
		})
		commute := ctx.Lemma("∀K:field_ops(A). "+
			"∀ψ:(num → num). "+
			"∀X:group_ops(num). "+
			"∀a:(num → real). "+
			"∀F:cone_probe(A). "+
			"∀J:prod(real, real). "+
			"    probe_restrict(probe_pull(K, ψ, X, a, F), J) = "+
			"    probe_pull(K, ψ, X, a, probe_restrict(F, J))", func(
			b *Argument,
			K *Expr[FieldOps[A]],
			ψ *Arrow[Nat, Nat],
			X *Expr[GroupOps[Nat]],
			a *Arrow[Nat, Real],
			F *Expr[ConeProbe[A]],
			J *Expr[Prod[Real, Real]],
		) {
			b.Do(Simp(
				Fwd(probe_limit.ProbeRestrictDef),
				Fwd(probe_lattice.ProbePullDef),
				Fwd(cone_probe.ProbeAttachDef),
				Fwd(cone_translation.ConeLabelDef)), Congr(), Funext())
			b.FixAs[Nat]("i")
			port := b.Have(
				"Only input zero belongs to the new label",
				"(i < 1 ⇔ i = 0) ∧ i - 1 + 1 ≠ 0",
				ByArith())
			b.Show(
				"Both constructions change just this input sector",
				By(port))
		})

		divide := ctx.Lemma(Statement{
			Binders: "∀I J:prod(real, real).",
			Hypotheses: []string{
				"fst(J) < snd(J)",
				"sector_within(J, I)",
			},
			Conclusion: "∃k:num. ∃r:(num → real). " +
				"    sector_cut(I, r, k) ∧ " +
				"    (∀j:num. " +
				"        j < k ⇒ " +
				"        fst(I) ≤ r(j) ∧ " +
				"        r(suc(j)) ≤ snd(I) ∧ " +
				"        (r(j) = fst(J) ∧ r(suc(j)) = snd(J) ∨ r(suc(j)) ≤ fst(J) ∨ snd(J) ≤ r(j)))"}, func(
			a *Argument,
			I, J *Expr[Prod[Real, Real]],
			width, nested Fact,
		) {
			within := a.Conjuncts(
				a.Unfolded(nested, plane_sector.SectorWithinDef),
				"The left endpoint is inside",
				"The right endpoint is inside")
			a.Cases(a.TermAs[Bool]("fst(I) = fst(J)"))
			a.When(
				"The left endpoints coincide",
				func(a *Argument, left Fact) {
					a.Cases(a.TermAs[Bool]("snd(I) = snd(J)"))
					a.When(
						"The entire sector is J",
						func(b *Argument, right Fact) {
							b.Take(b.TermAs[Nat]("1"))
							b.Take(b.TermAs[Fun[Nat, Real]]("λj:num. COND(j = 0, fst(J), snd(J))"))
							b.Show(
								"Keep J as a single piece",
								Unfold(probe_limit.SectorCutDef),
								ByArith(width, within[0], within[1], left, right))
						})
					a.Otherwise(
						"Only the right complement is present",
						func(b *Argument, right Fact) {
							b.Take(b.TermAs[Nat]("2"))
							b.Take(b.TermAs[Fun[Nat, Real]]("λj:num. COND(j = 0, fst(J), COND(j = 1, snd(J), snd(I)))"))
							b.Show(
								"Cut at the right endpoint of J",
								Unfold(probe_limit.SectorCutDef),
								ByArith(width, within[0], within[1], left, right))
						})
				})
			a.Otherwise(
				"There is a left complement",
				func(a *Argument, left Fact) {
					a.Cases(a.TermAs[Bool]("snd(I) = snd(J)"))
					a.When(
						"Only the left complement is present",
						func(b *Argument, right Fact) {
							b.Take(b.TermAs[Nat]("2"))
							b.Take(b.TermAs[Fun[Nat, Real]]("λj:num. COND(j = 0, fst(I), COND(j = 1, fst(J), snd(J)))"))
							b.Show(
								"Cut at the left endpoint of J",
								Unfold(probe_limit.SectorCutDef),
								ByArith(width, within[0], within[1], left, right))
						})
					a.Otherwise(
						"Both complements are present",
						func(b *Argument, right Fact) {
							b.Take(b.TermAs[Nat]("3"))
							b.Take(b.TermAs[Fun[Nat, Real]](
								"λj:num. COND(j = 0, fst(I), COND(j = 1, fst(J), COND(j = 2, snd(J), snd(I))))"))
							b.Show(
								"Use both endpoints of J",
								Unfold(probe_limit.SectorCutDef),
								ByArith(width, within[0], within[1], left, right))
						})
				})
		})

		local := ctx.Lemma(Statement{
			Binders: "∀U:set(set(D)). " +
				"∀K:(D → field_ops(A)). " +
				"∀ν:(D → A → real). " +
				"∀p:(D → site_tensor(A, num → real) → real). " +
				"∀X Y:(D → group_ops(num)). " +
				"∀ψ:(D → num → num). " +
				"∀I J:prod(real, real). " +
				"∀b h c:real. " +
				"∀M N:(D → cone_probe(A)). " +
				"∀L:prod(real, real).",
			Hypotheses: []string{
				"probe_limit_system(U, K, ν, p)",
				"«ports» ∈ U",
				"c ≤ b",
				"c ≤ h",
				"probe_limit_across(U, " +
					"    K, " +
					"    ν, " +
					"    p, " +
					"    X, " +
					"    I, " +
					"    J, " +
					"    depth_site(b), " +
					"    λi:D. probe_tap(K(i), X(i), J, depth_site(h)), " +
					"    M)",
				"probe_limit_across(U, " +
					"    K, " +
					"    ν, " +
					"    p, " +
					"    Y, " +
					"    I, " +
					"    J, " +
					"    depth_site(c), " +
					"    λi:D. probe_tap(K(i), Y(i), J, depth_site(h)), " +
					"    N)",
				"fst(L) < snd(L)",
				"sector_within(L, I)",
				"L = J ∨ snd(L) ≤ fst(J) ∨ snd(J) ≤ fst(L)",
			},
			Conclusion: "probe_limit_below(U, K, p, λi:D. probe_restrict(«pulled»(i), L), «left»)"}, func(
			a *Argument,
			U *Expr[Set[Set[D]]],
			K *Arrow[D, FieldOps[A]],
			ν *Arrow2[D, A, Real],
			p *Arrow2[D, SiteTensor[A, Fun[Nat, Real]], Real],
			X, Y *Arrow[D, GroupOps[Nat]],
			ψ *Arrow2[D, Nat, Nat],
			I, J *Expr[Prod[Real, Real]],
			b, h, c *Expr[Real],
			M, N *Arrow[D, ConeProbe[A]],
			L *Expr[Prod[Real, Real]],
			system, groups, low, below, source, target, positive, nested, location Fact,
		) {
			filter := a.Have(
				"The system has an ultrafilter",
				"ultra_on(U)",
				By(system, probe_limit.ProbeLimitSystemDef.At(U, K, ν, p)))
			origin := a.Conjuncts(
				a.Unfolded(source, probe_limit.ProbeLimitAcrossDef),
				"J lies in I",
				"M is a probe",
				"M is below the tap on J",
				"M supplies that tap",
				"M reads the source floor off J")
			image := a.Conjuncts(
				a.Unfolded(target, probe_limit.ProbeLimitAcrossDef),
				"J lies in I",
				"N is a probe",
				"N is below the tap on J",
				"N supplies that tap",
				"N reads the target floor off J")
			m := a.Have(
				"Restrict the source to this piece",
				"probe_limit_on(U, K, ν, X, λi:D. L, «left»)",
				By(filter, origin[1], positive, At(restricted, U, K, ν, X, I, L, M)))
			n := a.Have(
				"Restrict the target to this piece",
				"probe_limit_on(U, K, ν, Y, λi:D. L, «right»)",
				By(filter, image[1], positive, At(restricted, U, K, ν, Y, I, L, N)))
			commutes := a.Have(
				"Restricting the pullback pulls back the restriction",
				"(λi:D. probe_restrict(«pulled»(i), L)) = "+
					"(λi:D. probe_pull(K(i), ψ(i), X(i), depth_site(c), «right»(i)))",
				Funext(),
				By(commute))
			a.Do(commutes.Rw())
			a.Cases(a.TermAs[Bool]("L = J"))
			a.When(
				"The two probes read the same height on J",
				func(d *Argument, equal Fact) {
					same := d.Have(
						"The target height does not exceed the source height",
						"h ≤ h",
						ByArith())
					above := d.Have(
						"The source restriction supplies the tap on this piece",
						"probe_limit_below(U, K, p, λi:D. probe_tap(K(i), X(i), L, depth_site(h)), «left»)",
						equal.Rw(),
						By(origin[3]))
					under := d.Have(
						"The target restriction is bounded by the image tap on the same piece",
						"probe_limit_below(U, K, p, «right», λi:D. probe_tap(K(i), Y(i), L, depth_site(h)))",
						equal.Rw(),
						By(image[2]))
					d.Show(
						"Pull back the tap at that height",
						By(
							system,
							groups,
							positive,
							below,
							same,
							m,
							n,
							above,
							under,
							ProbeLimitPullBelow.At(U,
								K,
								ν,
								p,
								X,
								Y,
								ψ,
								L,
								h,
								h,
								c,
								d.TermAs[Fun[D, ConeProbe[A]]]("«left»"),
								d.TermAs[Fun[D, ConeProbe[A]]]("«right»"))))
				})
			a.Otherwise(
				"Off J the target reads the new floor",
				func(d *Argument, different Fact) {
					outside := d.Have(
						"This piece lies to one side of J",
						"snd(L) ≤ fst(J) ∨ snd(J) ≤ fst(L)",
						By(location, different))
					d.Show(
						"Compare the two floors",
						By(
							system,
							groups,
							positive,
							low,
							m,
							n,
							outside,
							nested,
							origin[4].At(L),
							image[4].At(L),
							ProbeLimitPullBelow.At(U,
								K,
								ν,
								p,
								X,
								Y,
								ψ,
								L,
								b,
								c,
								c,
								d.TermAs[Fun[D, ConeProbe[A]]]("«left»"),
								d.TermAs[Fun[D, ConeProbe[A]]]("«right»"))))
				})
		})

		return ctx.Theorem(headline, func(
			a *Argument,
			U *Expr[Set[Set[D]]],
			K *Arrow[D, FieldOps[A]],
			ν *Arrow2[D, A, Real],
			p *Arrow2[D, SiteTensor[A, Fun[Nat, Real]], Real],
			C *Arrow[D, ConeContext[A]],
			X, Y *Arrow[D, GroupOps[Nat]],
			ψ *Arrow2[D, Nat, Nat],
			I, J *Expr[Prod[Real, Real]],
			b, h, c *Expr[Real],
			M, N *Arrow[D, ConeProbe[A]],
			f *Arrow2[D, Fun[Nat, Nat], Nat],
			system, context, groups, positive, low, below, source, target, input, given Fact,
		) {
			origin := a.Conjuncts(
				a.Unfolded(source, probe_limit.ProbeLimitAcrossDef),
				"J lies in I",
				"M is a probe",
				"M is below the inner tap",
				"M supplies the inner tap",
				"M has constant floor off J")
			targetOn := a.Have(
				"The image extension is a probe on I",
				"probe_limit_on(U, K, ν, Y, λi:D. I, N)",
				By(target, probe_limit.ProbeLimitAcrossDef))
			pull := a.Conjuncts(
				GroupPremises(system, groups, targetOn, ProbeLimitPullFloor.At(U, K, ν, p, X, Y, ψ, I, c, N)),
				"The pullback is a probe",
				"It contains its floor",
				"Its data are admissible")
			k, _, cut := a.Unpack2As[Nat, Fun[Nat, Real]](
				GroupPremises(positive, origin[0], At(divide, I, J)), "k", "r")
			parts := a.Conjuncts(
				cut,
				"A cut of I",
				"Each piece is J or lies to one side")
			indices := a.Have(
				"This fixed cut works at all indices",
				"{i:D | sector_cut(I, r, k)} ∈ U",
				Derive(func(d *Argument) {
					all := d.Have(
						"The group indices are enough",
						"«ports» ⊆ {i:D | sector_cut(I, r, k)}",
						BySets(parts[0]))
					d.Show(
						"Enlarge this large set",
						By(
							system,
							groups,
							all,
							probe_limit.ProbeLimitSystemDef.At(U, K, ν, p),
							ultrafilter.UltraOnDef.At(U)))
				}))
			pieces := a.Have(
				"Compare on every nonempty piece",
				Statement{
					Binders: "∀j:num.",
					Hypotheses: []string{
						"j < k",
					},
					Conclusion: "probe_limit_below(U, " +
						"    K, " +
						"    p, " +
						"    λi:D. probe_restrict(«pulled»(i), sector_piece(r, j)), " +
						"    λi:D. probe_restrict(M(i), sector_piece(r, j)))"},
				Derive(func(d *Argument) {
					j := d.FixAs[Nat]("j")
					inside := d.Assume()
					where := d.Have(
						"Read the endpoints of this piece",
						"fst(sector_piece(r, j)) < snd(sector_piece(r, j)) ∧ "+
							"sector_within(sector_piece(r, j), I) ∧ "+
							"(sector_piece(r, j) = J ∨ snd(sector_piece(r, j)) ≤ fst(J) ∨ snd(J) ≤ fst(sector_piece(r, j)))",
						Simp(
							Fwd(probe_limit.SectorPieceDef),
							Fwd(plane_sector.SectorWithinDef),
							Fwd(pairs.Fst),
							Fwd(pairs.Snd)),
						By(
							Normalized,
							inside,
							parts[1].At(j),
							d.Unfolded(parts[0], probe_limit.SectorCutDef),
							pairs.PairEta.At(J)))
					d.Show(
						"Apply the comparison on this piece",
						By(
							system,
							groups,
							low,
							below,
							source,
							target,
							where,
							At(
								local, U, K, ν, p, X, Y, ψ, I, J, b, h, c, M, N, d.TermAs[Prod[Real, Real]]("sector_piece(r, j)"))))
				}))
			ordered := a.Have(
				"Angular comparison assembles the pieces",
				"probe_limit_below(U, K, p, «pulled», M)",
				By(
					system,
					origin[1],
					pull[0],
					indices,
					pieces,
					probe_limit.ProbeLimitAngular.At(
						U,
						K,
						ν,
						p,
						X,
						a.TermAs[Fun[D, Prod[Real, Real]]]("λi:D. I"),
						a.TermAs[Fun2[D, Nat, Real]]("λi:D. r"),
						k,
						M,
						a.TermAs[Fun[D, ConeProbe[A]]]("«pulled»"))))
			read := a.Have(
				"The original reading therefore supplies the pullback",
				"probe_limit_supplied(U, K, ν, p, C, «pulled», f)",
				By(
					system,
					context,
					origin[1],
					pull[0],
					input,
					given,
					ordered,
					probe_limit.ProbeLimitOrderSupply.At(
						U,
						K,
						ν,
						p,
						X,
						a.TermAs[Fun[D, Prod[Real, Real]]]("λi:D. I"),
						M,
						a.TermAs[Fun[D, ConeProbe[A]]]("«pulled»"))))
			wide := a.Have(
				"The ambient sector has positive width",
				"fst(I) < snd(I)",
				ByArith(positive, a.Unfolded(origin[0], plane_sector.SectorWithinDef)))
			finite := a.Have(
				"The source groups are finite abelian",
				"{i:D | abelian_group_on(X(i)) ∧ finite(X(i).carrier)} ∈ U",
				Derive(func(d *Argument) {
					project := d.Have(
						"Forget the target and map",
						"«ports» ⊆ {i:D | abelian_group_on(X(i)) ∧ finite(X(i).carrier)}",
						BySets())
					d.Show(
						"Keep the indices of the homomorphisms",
						By(
							groups,
							project,
							system,
							probe_limit.ProbeLimitSystemDef.At(U, K, ν, p),
							ultrafilter.UltraOnDef.At(U)))
				}))
			floorOn := a.Have(
				"The floor tap is a probe",
				"probe_limit_on(U, K, ν, X, λi:D. I, «floor»)",
				By(system, finite, wide, At(ProbeLimitDepthTapOn, U, K, ν, p, X, I, c)))
			floor := a.Have(
				"The pullback supplies its own floor",
				"probe_limit_supplied(U, K, ν, p, C, «floor», f)",
				By(
					system,
					context,
					pull[0],
					floorOn,
					input,
					read,
					pull[1],
					probe_limit.ProbeLimitOrderSupply.At(
						U,
						K,
						ν,
						p,
						X,
						a.TermAs[Fun[D, Prod[Real, Real]]]("λi:D. I"),
						a.TermAs[Fun[D, ConeProbe[A]]]("«pulled»"),
						a.TermAs[Fun[D, ConeProbe[A]]]("«floor»"))))
			a.Show(
				"Read the image in the target extension",
				By(
					system,
					context,
					pull[2],
					targetOn,
					input,
					floor,
					read,
					probe_limit.ProbeLimitPullReading.At(
						U,
						K,
						ν,
						p,
						X,
						Y,
						a.TermAs[Fun[D, Prod[Real, Real]]]("λi:D. I"),
						ψ,
						a.TermAs[Fun2[D, Nat, Real]]("λi:D. depth_site(c)"),
						C,
						N,
						f)))
		})
	}),
})}

// ProbeLimitFragmentHomomorphism — a homomorphism carries a fragment
// to a fragment of the image. For each test height, choose the image
// probe with floor at the lesser of the source floor and that height.
var ProbeLimitFragmentHomomorphism = probeLimitFragmentHomomorphismThm{family.Add(registry.ProofEntry{
	Name: "ProbeLimitFragmentHomomorphism",
	Key:  "prop_1827e57e3643640",
	Build: family.Theorem(Statement{
		Binders: "∀U:set(set(D)). " +
			"∀K:(D → field_ops(A)). " +
			"∀ν:(D → A → real). " +
			"∀p:(D → site_tensor(A, num → real) → real). " +
			"∀C:(D → cone_context(A)). " +
			"∀X Y:(D → group_ops(num)). " +
			"∀ψ:(D → num → num). " +
			"∀I J:prod(real, real). " +
			"∀f y:(D → (num → num) → num).",
		Hypotheses: []string{
			"probe_limit_system(U, K, ν, p)",
			"probe_limit_context(U, K, ν, C)",
			"«ports» ∈ U",
			"probe_limit_argument(U, C, X, λi:D. I, f)",
			"probe_limit_fragment(U, K, ν, p, C, X, I, J, f, y)",
		},
		Conclusion: "probe_limit_fragment(U, K, ν, p, C, Y, I, J, «image», «part»)",
		Abbrev: Abbrev{
			{Name: "image", Text: "λi:D. λx:(num → num). ψ(i, f(i, x))"},
			{Name: "part", Text: "λi:D. λx:(num → num). ψ(i, y(i, x))"},
			{Name: "ports", Text: "{i:D | " +
				"    abelian_group_on(X(i)) ∧ " +
				"    finite(X(i).carrier) ∧ " +
				"    group_homomorphism(X(i), Y(i), ψ(i)) ∧ " +
				"    abelian_group_on(Y(i)) ∧ " +
				"    finite(Y(i).carrier)}"},
			{Name: "mapped", Text: "λi:D. λx:(num → num). ψ(i, probe_limit_quotient(X, f, y, i, x))"},
			{Name: "quotient", Text: "probe_limit_quotient(Y, «image», «part»)"},
			{Name: "edge", Text: "λi:D. probe_tap(K(i), Y(i), J, depth_site(h))"},
		},
	}, func(
		a *Argument,
		U *Expr[Set[Set[D]]],
		K *Arrow[D, FieldOps[A]],
		ν *Arrow2[D, A, Real],
		p *Arrow2[D, SiteTensor[A, Fun[Nat, Real]], Real],
		C *Arrow[D, ConeContext[A]],
		X, Y *Arrow[D, GroupOps[Nat]],
		ψ *Arrow2[D, Nat, Nat],
		I, J *Expr[Prod[Real, Real]],
		f, y *Arrow2[D, Fun[Nat, Nat], Nat],
		system, context, groups, input, fragment Fact,
	) {
		filter := a.Have(
			"The limit is taken along an ultrafilter",
			"ultra_on(U)",
			By(system, probe_limit.ProbeLimitSystemDef.At(U, K, ν, p)))
		source := a.Conjuncts(
			a.Unfolded(fragment, ProbeLimitFragmentDef),
			"The fragment is tempered",
			"It agrees with the original across J")
		data := a.Conjuncts(
			a.Unfolded(source[0], ProbeLimitTemperedDef),
			"J has positive width",
			"The source groups are finite abelian",
			"The fragment is a valid argument on J",
			"Some depth supplies its tap")
		project := a.Have(
			"Keep the conditions on the image group",
			"«ports» ⊆ {i:D | abelian_group_on(Y(i)) ∧ finite(Y(i).carrier)}",
			BySets())
		finite := a.Have(
			"The image groups are finite abelian on a large set",
			"{i:D | abelian_group_on(Y(i)) ∧ finite(Y(i).carrier)} ∈ U",
			By(groups, project, filter, ultrafilter.UltraOnDef.At(U)))
		maps := a.Have(
			"Restrict the assumptions to the homomorphism law",
			"«ports» ⊆ {i:D | group_homomorphism(X(i), Y(i), ψ(i))}",
			BySets())
		hom := a.Have(
			"The map is a homomorphism on a large set",
			"{i:D | group_homomorphism(X(i), Y(i), ψ(i))} ∈ U",
			By(filter, groups, maps, ultrafilter.UltraOnDef.At(U)))
		part := a.TermAs[Fun2[D, Fun[Nat, Nat], Nat]]("«part»")
		valid := a.Have(
			"The image fragment has type J",
			"probe_limit_argument(U, C, Y, λi:D. J, «part»)",
			By(filter, hom, data[2], At(ProbeLimitArgumentImage, U, C, X, Y, ψ, J, y)))
		bounded := a.Have(
			"The same depth suffices for the image fragment",
			"∃t:real. "+
				"    probe_limit_supplied(U, K, ν, p, C, λi:D. probe_tap(K(i), Y(i), J, depth_site(t)), «part»)",
			Derive(func(d *Argument) {
				t, given := d.UnpackAs[Real](data[3], "t")
				same := d.Have(
					"Use the same depth",
					"t ≤ t",
					ByArith())
				d.Take(t)
				d.Show(
					"Apply the function to the supplied tap",
					By(
						system,
						context,
						data[1],
						finite,
						data[0],
						same,
						data[2],
						valid,
						given,
						At(ProbeLimitTapImage, U, K, ν, p, C, X, Y, ψ, J, y, t, t)))
			}))
		imageTempered := a.Have(
			"The image fragment is tempered",
			"probe_limit_tempered(U, K, ν, p, C, Y, J, «part»)",
			By(data[0], finite, valid, bounded, ProbeLimitTemperedDef.At(U, K, ν, p, C, Y, J, part)))
		tests := a.Simplified(source[1], Fwd(ProbeLimitAgreeAcrossDef), Fwd(ProbeLimitCongruentAcrossDef))
		agrees := a.Have(
			"Test the image discrepancy at every depth",
			"probe_limit_agree_across(U, K, ν, p, C, Y, I, J, «image», «part»)",
			Derive(func(d *Argument) {
				d.Do(Simp(Fwd(ProbeLimitAgreeAcrossDef), Fwd(ProbeLimitCongruentAcrossDef)))
				h := d.FixAs[Real]("h")
				b, M, witness := d.Unpack2As[Real, Fun[D, ConeProbe[A]]](tests.At(h), "b", "M")
				from := d.Conjuncts(
					witness,
					"M tests J at height h with floor b",
					"M reads the source discrepancy")
				nested := d.Have(
					"The test places J inside I",
					"sector_within(J, I)",
					By(from[0], probe_limit.ProbeLimitAcrossDef))
				difference := d.Conjuncts(
					GroupPremises(
						filter, hom, nested, input, data[2], At(ProbeLimitQuotientImage, U, C, X, Y, ψ, I, J, f, y)),
					"The discrepancy is an argument on I",
					"The homomorphism preserves it on assignments")
				c, minimum := d.LetAs[Real]("c", "min(b, h)")
				lower := d.Have(
					"The new floor is below both source depths",
					"c ≤ b ∧ c ≤ h",
					ByArith(minimum))
				edge := d.TermAs[Fun[D, ConeProbe[A]]]("«edge»")
				tap := d.Have(
					"The target tap tests the same depth on J",
					"probe_limit_on(U, K, ν, Y, λi:D. J, «edge»)",
					By(system, finite, data[0], At(ProbeLimitDepthTapOn, U, K, ν, p, Y, J, h)))
				plane := d.Have(
					"The new floor belongs to the plane",
					"depth_site(c) ∈ vec_plane",
					By(plane_sector.DepthSiteInPlane))
				N, across := d.UnpackAs[Fun[D, ConeProbe[A]]](
					GroupPremises(
						system,
						data[0],
						nested,
						plane,
						tap,
						probe_limit.ProbeLimitAcrossExists.At(
							U, K, ν, p, Y, I, J, d.TermAs[Fun[Nat, Real]]("depth_site(c)"), edge)),
					"N")
				delta := d.TermAs[Fun2[D, Fun[Nat, Nat], Nat]]("probe_limit_quotient(X, f, y)")
				read := d.Have(
					"The new probe reads the image of the discrepancy",
					"probe_limit_supplied(U, K, ν, p, C, N, «mapped»)",
					By(
						system,
						context,
						groups,
						data[0],
						lower,
						from[0],
						across,
						difference[0],
						from[1],
						At(ProbeLimitPullAcross, U, K, ν, p, C, X, Y, ψ, I, J, b, h, c, M, N, delta)))
				probe := d.Have(
					"N is a probe on I",
					"probe_limit_on(U, K, ν, Y, λi:D. I, N)",
					By(across, probe_limit.ProbeLimitAcrossDef))
				mapped := d.Have(
					"The image discrepancy has type I",
					"probe_limit_argument(U, C, Y, λi:D. I, «mapped»)",
					By(filter, hom, difference[0], At(ProbeLimitArgumentImage, U, C, X, Y, ψ, I, delta)))
				quotient := d.Have(
					"Replace the image by the quotient of the images on assignments",
					"probe_limit_supplied(U, K, ν, p, C, N, «quotient»)",
					By(
						system,
						probe,
						mapped,
						difference[1],
						read,
						probe_limit.ProbeLimitSuppliedCongruence.At(
							U,
							K,
							ν,
							p,
							Y,
							d.TermAs[Fun[D, Prod[Real, Real]]]("λi:D. I"),
							C,
							N,
							d.TermAs[Fun2[D, Fun[Nat, Nat], Nat]]("«mapped»"),
							d.TermAs[Fun2[D, Fun[Nat, Nat], Nat]]("«quotient»"))))
				d.Take(c)
				d.Take(N)
				d.Show(
					"The new floor and probe witness agreement at h",
					By(across, quotient))
			}))
		a.Show(
			"Tempering and agreement give the fragment",
			By(
				imageTempered,
				agrees,
				ProbeLimitFragmentDef.At(
					U, K, ν, p, C, Y, I, J, a.TermAs[Fun2[D, Fun[Nat, Nat], Nat]]("«image»"), part)))
	}),
})}
