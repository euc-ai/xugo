package probe_limit

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/ultrametric_log_abs"
	"github.com/euc-ai/xugo/library/proofs/analysis/finite_polyhedra"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/topology/ultrafilter"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_context"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_tap"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/plane_sector"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_functional"
	"github.com/euc-ai/xugo/library/registry"
)

// ProbeLimitTapDeterminedSupply — after tapping r, the resulting contexts
// supply a tap at that site of any value in a finite abelian group
// determined by r on assignments.
// The added leg alone recovers r on every supported word.
var ProbeLimitTapDeterminedSupply = probeLimitTapDeterminedSupplyThm{family.Add(registry.ProofEntry{
	Name: "ProbeLimitTapDeterminedSupply",
	Key:  "prop_8c795d3c4a2dff8b",
	Build: family.Sections(Statement{
		Binders: "∀U:set(set(D)). " +
			"∀K:(D → field_ops(A)). " +
			"∀ν:(D → A → real). " +
			"∀p:(D → site_tensor(A, num → real) → real). " +
			"∀C:(D → cone_context(A)). " +
			"∀X:(D → group_ops(num)). " +
			"∀I:prod(real, real). " +
			"∀r g:(D → (num → num) → num). " +
			"∀a:real.",
		Hypotheses: []string{
			"ultra_on(U)",
			"{i:D | tensor_functional(K(i), ν(i), p(i))} ∈ U",
			"probe_limit_context(U, K, ν, C)",
			"fst(I) < snd(I)",
			"{i:D | «data»(i)} ∈ U",
		},
		Conclusion: "probe_limit_supplied(U, K, ν, p, «contexts», «taps», g)",
		Abbrev: Abbrev{
			{Name: "tapped", Text: "cone_tap(K, C, r, depth_site(a))"},
			{Name: "label", Text: "λx:(num → num). number_label(r(x))"},
			{Name: "data", Text: "λi:D. " +
				"    abelian_group_on(X(i)) ∧ " +
				"    finite(X(i).carrier) ∧ " +
				"    cone_type(C(i), I, r(i)) ∧ " +
				"    (∀x:(num → num). x ∈ cone_assignments(C(i)) ⇒ g(i, x) ∈ X(i).carrier) ∧ " +
				"    (∀x y:(num → num). " +
				"        x ∈ cone_assignments(C(i)) ∧ y ∈ cone_assignments(C(i)) ∧ r(i, x) = r(i, y) ⇒ " +
				"        g(i, x) = g(i, y))"},
			{Name: "contexts", Text: "λi:D. cone_tap(K(i), C(i), r(i), depth_site(a))"},
			{Name: "taps", Text: "λi:D. probe_tap(K(i), X(i), I, depth_site(a))"},
			{Name: "common", Text: "{i:D | tensor_functional(K(i), ν(i), p(i))} ∩ " +
				"{i:D | cone_context_on(K(i), ν(i), C(i))} ∩ " +
				"{i:D | «data»(i)}"},
			{Name: "supplied", Text: "λi:D. probe_supplied(K(i), ν(i), p(i), «contexts»(i), «taps»(i), g(i))"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		readLastLeg := ctx.Lemma(Statement{
			Binders: "∀K:field_ops(A). " +
				"∀ν:(A → real). " +
				"∀p:(site_tensor(A, num → real) → real). " +
				"∀C:cone_context(A). " +
				"∀X:group_ops(num). " +
				"∀I:prod(real, real). " +
				"∀r g:((num → num) → num). " +
				"∀a:real.",
			Hypotheses: []string{
				"tensor_functional(K, ν, p)",
				"cone_context_on(K, ν, C)",
				"fst(I) < snd(I)",
				"abelian_group_on(X)",
				"finite(X.carrier)",
				"cone_type(C, I, r)",
				"∀x:(num → num). x ∈ cone_assignments(C) ⇒ g(x) ∈ X.carrier",
				"∀x y:(num → num). x ∈ cone_assignments(C) ∧ y ∈ cone_assignments(C) ∧ r(x) = r(y) ⇒ g(x) = g(y)",
			},
			Conclusion: "probe_supplied(K, ν, p, «tapped», probe_tap(K, X, I, depth_site(a)), g)",
		}, func(
			arg *Argument,
			K *Expr[FieldOps[A]],
			ν *Arrow[A, Real],
			p *Arrow[SiteTensor[A, Fun[Nat, Real]], Real],
			C *Expr[ConeContext[A]],
			X *Expr[GroupOps[Nat]],
			I *Expr[Prod[Real, Real]],
			r, g *Arrow[Fun[Nat, Nat], Nat],
			a *Expr[Real],
			functional, context, positive, abelian, finite, typed, inGroup, determines Fact,
		) {
			site := arg.TermAs[Fun[Nat, Real]]("depth_site(a)")
			isField := arg.Have(
				"The tensor functional gives a valuation on the field",
				"field_on(K)",
				By(
					functional,
					tensor_functional.TensorFunctionalValuation.At(K, ν, p),
					ultrametric_log_abs.LogAbsField.At(K, ν)))
			inPlane := arg.Have(
				"The common site lies in the plane",
				"depth_site(a) ∈ vec_plane",
				Cite(plane_sector.DepthSiteInPlane))
			tap := arg.Conjuncts(
				GroupPremises(isField, context, inPlane, cone_tap.ConeTapStructure.At(K, ν, C, r, site)),
				"The tap gives a context",
				"Only finitely many labels occur on assignments",
				"A supported word reads the label of r on the new leg")
			assignments := arg.Have(
				"Tapping leaves the assignments unchanged",
				"cone_assignments(«tapped») = cone_assignments(C)",
				By(cone_tap.ConeTapFields.At(K, C, r, site)))

			last := arg.TermAs[Nat]("C.legs")
			atSite := arg.Have(
				"The new leg stands at the requested site",
				"«tapped».site(C.legs) = depth_site(a)",
				ByArith())
			displacement := arg.Have(
				"The displacement from the last leg to the probe vanishes",
				"(λk:num. depth_site(a, k) - «tapped».site(C.legs, k)) = depth_site(&0)",
				atSite.Rw(),
				Funext(),
				Derive(func(c *Argument) {
					c.FixAs[Nat]("k")
					c.Show(
						"Each coordinate cancels",
						ByArith(plane_sector.DepthSiteDef))
				}))
			slopes := arg.Have(
				"The origin has nonpositive projection on every slope",
				"∀s:real. dot⟨2⟩(real_add, real_mul, depth_site(&0), slope_direction(s)) ≤ &0",
				Derive(func(c *Argument) {
					c.FixAs[Real]("s")
					c.Show(
						"Both coordinates vanish",
						Simp(
							Fwd(finite_polyhedra.PlaneDotCoordinates),
							Fwd(plane_sector.DepthSiteDef),
							Fwd(plane_sector.SlopeDirectionDef)),
						ByArith())
				}))
			rear := arg.Have(
				"The displacement belongs to the rear cone",
				"(λk:num. depth_site(a, k) - «tapped».site(C.legs, k)) ∈ sector_rear_cone(I)",
				displacement.Rw(),
				Unfold(plane_sector.SectorRearConeDef),
				BySets(slopes, plane_sector.DepthSiteInPlane))
			location := arg.Have(
				"Use just the last leg as the source",
				Statement{Binders: "∀j:num.", Hypotheses: []string{"j ∈ {C.legs}"},
					Conclusion: "C.legs < «tapped».legs ∧ " +
						"(λk:num. depth_site(a, k) - «tapped».site(C.legs, k)) ∈ sector_rear_cone(I)"},
				ByArith(rear))
			words := arg.Have(
				"Each supported word carries the number label of r",
				Statement{
					Binders: "∀j:num. ∀x:(num → num). ∀y:(num → num → num).",
					Hypotheses: []string{
						"j ∈ {C.legs}",
						"x ∈ cone_assignments(«tapped»)",
						"«tapped».body(x).coeff(y) ≠ K.zero",
					},
					Conclusion: "y(C.legs) = «label»(x)",
				},
				assignments.Rw(),
				By(tap[2]))
			alphabet := arg.Have(
				"The last alphabet consists of the finitely many possible labels",
				Statement{Binders: "∀j:num. ∀x:(num → num).",
					Hypotheses: []string{"j ∈ {C.legs}", "x ∈ cone_assignments(«tapped»)"},
					Conclusion: "finite(«tapped».body(x).labels(C.legs))"},
				Derive(func(c *Argument) {
					c.FixAs[Nat]("j")
					c.FixAs[Fun[Nat, Nat]]("x")
					c.Show(
						"Read the alphabet at the first index after the old legs",
						ByArith(tap[1]))
				}))
			local := arg.Unfolded(typed, cone_context.ConeTypeDef)
			labels := arg.Have(
				"The number label has the sector type of r",
				Statement{Binders: "∀j:num. ∀x y:(num → num).",
					Hypotheses: []string{
						"j ∈ {C.legs}",
						"x ∈ cone_assignments(«tapped»)",
						"y ∈ cone_assignments(«tapped»)",
						"∀i:num. i < «tapped».arity ∧ sector_within(«tapped».sector(i), I) ⇒ x(i) = y(i)",
					},
					Conclusion: "«label»(x) = «label»(y)"},
				assignments.Rw(),
				Derive(func(c *Argument) {
					c.FixAs[Nat]("j")
					x, y := c.FixAs[Fun[Nat, Nat]]("x"), c.FixAs[Fun[Nat, Nat]]("y")
					c.Show(
						"The same sector coordinates determine r in both contexts",
						By(c.Assume(), local.At(x, y)))
				}))
			recover := arg.Have(
				"The reading of the last leg determines g",
				Statement{Binders: "∀x y:(num → num).",
					Hypotheses: []string{
						"x ∈ cone_assignments(«tapped»)",
						"y ∈ cone_assignments(«tapped»)",
						"∀j:num. j ∈ {C.legs} ⇒ «label»(x) = «label»(y)",
					},
					Conclusion: "g(x) = g(y)"},
				assignments.Rw(),
				Derive(func(c *Argument) {
					x, y := c.FixAs[Fun[Nat, Nat]]("x"), c.FixAs[Fun[Nat, Nat]]("y")
					pair := c.Conjuncts(
						c.Assume(),
						"The first assignment",
						"The second assignment",
						"Their readings on the selected leg agree")
					same := c.Have(
						"Decode the common number label",
						"r(x) = r(y)",
						By(
							Normalized,
							pair[2].At(last),
							set_basic.InSing.At(last, last),
							site_tensor.NumberLabelInjective.At(r.Apply(x), r.Apply(y))))
					c.Show(
						"The two assignments lie in the same fibre of r",
						By(pair[0], pair[1], same, determines.At(x, y)))
				}))
			rangeIn := arg.Have(
				"The values of g still belong to the group",
				"∀x:(num → num). x ∈ cone_assignments(«tapped») ⇒ g(x) ∈ X.carrier",
				assignments.Rw(),
				By(inGroup))
			arg.Show(
				"Read g from the singleton family of legs",
				By(
					functional,
					tap[0],
					abelian,
					finite,
					positive,
					inPlane,
					location,
					words,
					alphabet,
					labels,
					recover,
					rangeIn,
					finite_set.FiniteSing.At(last),
					ProbeTapFunctionFree.At(K, ν, p, X, I,
						arg.TermAs[ConeContext[A]]("«tapped»"),
						arg.TermAs[Set[Nat]]("{C.legs}"),
						arg.TermAs[Fun[Nat, Nat]]("λj:num. C.legs"),
						arg.TermAs[Fun3[Nat, Fun[Nat, Nat], Nat, Nat]]("λj:num. «label»"),
						g, site)))
		})
		return ctx.Theorem(headline,
			func(
				arg *Argument,
				U *Expr[Set[Set[D]]],
				K *Arrow[D, FieldOps[A]],
				ν *Arrow2[D, A, Real],
				p *Arrow2[D, SiteTensor[A, Fun[Nat, Real]], Real],
				C *Arrow[D, ConeContext[A]],
				X *Arrow[D, GroupOps[Nat]],
				I *Expr[Prod[Real, Real]],
				r, g *Arrow2[D, Fun[Nat, Nat], Nat],
				a *Expr[Real],
				ultra, functionals, context, positive, data Fact,
			) {
				laws := arg.Unfolded(ultra, ultrafilter.UltraOnDef)
				contexts := arg.Unfolded(context, ProbeLimitContextDef)
				common := arg.Have(
					"Intersect the sets of valid functionals, contexts and readings",
					"«common» ∈ U",
					By(functionals, contexts, data, laws))
				pointwise := arg.Have(
					"Each index in this intersection supplies the requested tap",
					"«common» ⊆ {i:D | «supplied»(i)}",
					Simp(Fwd(set_basic.SubsetDef), Fwd(set_basic.InInter)),
					Derive(func(c *Argument) {
						i := c.FixAs[D]("i")
						c.Show(
							"Read the tap of g from the added leg of r at this index",
							BySets(
								positive,
								At(readLastLeg,
									K.Apply(i),
									c.TermAs[Fun[A, Real]]("ν(i)"),
									c.TermAs[Fun[SiteTensor[A, Fun[Nat, Real]], Real]]("p(i)"),
									C.Apply(i), X.Apply(i), I,
									c.TermAs[Fun[Fun[Nat, Nat], Nat]]("r(i)"),
									c.TermAs[Fun[Fun[Nat, Nat], Nat]]("g(i)"),
									a)))
					}))
				arg.Show(
					"Pointwise supply on a large set gives supply in the limit",
					By(
						ultra,
						laws,
						common,
						pointwise,
						ProbeLimitPointwiseSupplied.At(U, K, ν, p,
							arg.TermAs[Fun[D, ConeContext[A]]]("«contexts»"),
							arg.TermAs[Fun[D, ConeProbe[A]]]("«taps»"), g)))
			})
	}),
})}
