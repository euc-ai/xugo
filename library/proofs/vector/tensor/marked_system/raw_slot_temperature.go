package marked_system

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/abelian_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/topology/ultrafilter"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_probe"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/plane_sector"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/probe_limit"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/term_circuit"
	"github.com/euc-ai/xugo/library/registry"
)

// RawSlotTemperature — a slot read as a finite sum of gate projections
// admits a tap at any common lower bound on their equilibrium depths.
// Project the parent fragment to each product before summing the readings.
var RawSlotTemperature = rawSlotTemperatureThm{family.Add(registry.ProofEntry{
	Name: "RawSlotTemperature",
	Key:  "prop_6b4e0e430d6a385d",
	Build: family.Theorem(Statement{
		Binders: "∀U:set(set(D)). " +
			"∀K:(D → field_ops(A)). " +
			"∀ν:(D → A → real). " +
			"∀p:(D → site_tensor(A, num → real) → real). " +
			"∀C:(D → cone_context(A)). " +
			"∀s:set(B). " +
			"∀X Y Z Q:group_ops(num). " +
			"∀γ β:(num → num → num). " +
			"∀u v:(B → num → num). " +
			"∀d:(num → B → num). " +
			"∀r:(num → num). " +
			"∀I J L:prod(real, real). " +
			"∀f g y:(D → (num → num) → num). " +
			"∀a b:(B → real). " +
			"∀h:real.",
		Hypotheses: []string{
			"probe_limit_system(U, K, ν, p)",
			"probe_limit_context(U, K, ν, C)",
			"finite(s)",
			"abelian_group_on(Q)",
			"finite(Q.carrier)",
			"∀x w:num. x ∈ X.carrier ∧ w ∈ Y.carrier ⇒ γ(x, w) ∈ Z.carrier",
			"gate_biadditive(Q, Q, Q, β)",
			"fst(I) < snd(I)",
			"fst(J) < snd(J)",
			"sector_between(I, L, J)",
			"probe_limit_argument(U, C, λi:D. X, λi:D. I, f)",
			"probe_limit_argument(U, C, λi:D. Y, λi:D. J, g)",
			"probe_limit_fragment(U, " +
				"    K, " +
				"    ν, " +
				"    p, " +
				"    C, " +
				"    λi:D. Z, " +
				"    sector_hull(I, J), " +
				"    L, " +
				"    λi:D. λx:(num → num). γ(f(i, x), g(i, x)), " +
				"    y)",
			"group_homomorphism(Z, Q, r)",
			"∀z:num. z ∈ Z.carrier ⇒ r(z) = module_sum(Q.mul, Q.one, s, d(z))",
			"∀t:B. " +
				"    t ∈ s ⇒ " +
				"    group_homomorphism(X, Q, u(t)) ∧ " +
				"    group_homomorphism(Y, Q, v(t)) ∧ " +
				"    group_homomorphism(Z, Q, λz:num. d(z, t)) ∧ " +
				"    (∀x w:num. x ∈ X.carrier ∧ w ∈ Y.carrier ⇒ d(γ(x, w), t) = β(u(t, x), v(t, w))) ∧ " +
				"    h ≤ «depth»(t) ∧ " +
				"    probe_limit_supplied(U, " +
				"        K, " +
				"        ν, " +
				"        p, " +
				"        C, " +
				"        λi:D. probe_tap(K(i), Q, I, depth_site(a(t))), " +
				"        «left»(t)) ∧ " +
				"    probe_limit_supplied(U, " +
				"        K, " +
				"        ν, " +
				"        p, " +
				"        C, " +
				"        λi:D. probe_tap(K(i), Q, J, depth_site(b(t))), " +
				"        «right»(t))",
		},
		Conclusion: "probe_limit_argument(U, C, λi:D. Q, λi:D. L, «slot») ∧ " +
			"probe_limit_supplied(U, K, ν, p, C, «tap», «slot»)",
		Abbrev: Abbrev{
			{Name: "left", Text: "λt:B. λi:D. λx:(num → num). u(t, f(i, x))"},
			{Name: "right", Text: "λt:B. λi:D. λx:(num → num). v(t, g(i, x))"},
			{Name: "depth", Text: "λt:B. gate_equilibrium_depth(I, J, L, a(t), b(t))"},
			{Name: "part", Text: "λt:B. λi:D. λx:(num → num). d(y(i, x), t)"},
			{Name: "sum", Text: "λi:D. λx:(num → num). module_sum(Q.mul, Q.one, s, d(y(i, x)))"},
			{Name: "slot", Text: "λi:D. λx:(num → num). r(y(i, x))"},
			{Name: "tap", Text: "λi:D. probe_tap(K(i), Q, L, depth_site(h))"},
			{Name: "agree", Text: "{i:D | " +
				"    ∀x:(num → num). x ∈ cone_assignments(C(i)) ⇒ «slot»(i, x) = «sum»(i, x)}"},
		},
	},
		func(
			arg *Argument,
			U *Expr[Set[Set[D]]],
			K *Arrow[D, FieldOps[A]],
			ν *Arrow2[D, A, Real],
			p *Arrow2[D, SiteTensor[A, Fun[Nat, Real]], Real],
			C *Arrow[D, ConeContext[A]],
			s *Expr[Set[B]],
			X, Y, Z, Q *Expr[GroupOps[Nat]],
			γ, β *Arrow2[Nat, Nat, Nat],
			u, v *Arrow2[B, Nat, Nat],
			d *Arrow2[Nat, B, Nat],
			r *Arrow[Nat, Nat],
			I, J, L *Expr[Prod[Real, Real]],
			f, g, y *Arrow2[D, Fun[Nat, Nat], Nat],
			a, b *Arrow[B, Real],
			h *Expr[Real],
			system, context, finiteFibre, abelianQ, finiteQ Fact,
			sourceRange, targetGate, widthI, widthJ, between, first, second Fact,
			parent, readout, sumFormula, projections Fact,
		) {
			ultra := arg.Have(
				"The system has an ultrafilter",
				"ultra_on(U)",
				By(system, probe_limit.ProbeLimitSystemDef.At(U, K, ν, p)))
			laws := ultrafilter.UltraOnDef.At(U)
			constant := arg.Have(
				"A fixed fact holds at every index",
				"∀P:bool. P ⇒ {i:D | P} ∈ U",
				BySets(ultra, laws))
			ports := arg.Have(
				"The target groups are finite abelian",
				"{i:D | abelian_group_on(Q) ∧ finite(Q.carrier)} ∈ U",
				By(constant, abelianQ, finiteQ))
			hull := arg.Have(
				"The hull contains both input sectors",
				"sector_within(I, sector_hull(I, J)) ∧ sector_within(J, sector_hull(I, J))",
				Simp(
					Fwd(plane_sector.SectorWithinDef),
					Fwd(term_circuit.SectorHullDef),
					Fwd(pairs.Fst),
					Fwd(pairs.Snd)),
				ByArith())
			parentFragment := arg.Conjuncts(
				arg.Unfolded(parent, term_circuit.ProbeLimitFragmentDef),
				"The parent is tempered",
				"It agrees with the source product across L")
			parentData := arg.Conjuncts(
				arg.Unfolded(parentFragment[0], term_circuit.ProbeLimitTemperedDef),
				"The output sector has positive width",
				"The source groups are finite abelian",
				"The parent is an argument on L",
				"The parent admits a tap")
			target := arg.TermAs[Fun[D, GroupOps[Nat]]]("λi:D. Q")
			source := arg.TermAs[Fun[D, GroupOps[Nat]]]("λi:D. Z")
			components := arg.Have(
				"Each projected product supplies its own equilibrium depth",
				Statement{
					Binders:    "∀t:B.",
					Hypotheses: []string{"t ∈ s"},
					Conclusion: "h ≤ «depth»(t) ∧ " +
						"probe_limit_argument(U, C, λi:D. Q, λi:D. L, «part»(t)) ∧ " +
						"probe_limit_supplied(U, " +
						"    K, " +
						"    ν, " +
						"    p, " +
						"    C, " +
						"    λi:D. probe_tap(K(i), Q, L, depth_site(«depth»(t))), " +
						"    «part»(t))",
				},
				Derive(func(c *Argument) {
					t := c.FixAs[B]("t")
					data := c.Conjuncts(
						GroupPremises(c.Assume(), projections.At(t)),
						"The first input maps to Q",
						"The second input maps to Q",
						"The product coordinate maps to Q",
						"The three maps commute with the gates",
						"The equilibrium depth covers h",
						"The first coordinate supplies its tap",
						"The second coordinate supplies its tap")
					projectedPorts := c.Have(
						"The parent groups and the coordinate map meet the projection conditions on a large set",
						"{i:D | "+
							"    abelian_group_on(Z) ∧ "+
							"    finite(Z.carrier) ∧ "+
							"    group_homomorphism(Z, Q, λz:num. d(z, t)) ∧ "+
							"    abelian_group_on(Q) ∧ "+
							"    finite(Q.carrier)} ∈ "+
							"U",
						BySets(ultra, parentData[1], data[2], abelianQ, finiteQ, laws))
					leftGroup := c.TermAs[Fun[D, GroupOps[Nat]]]("λi:D. X")
					rightGroup := c.TermAs[Fun[D, GroupOps[Nat]]]("λi:D. Y")
					leftMap := c.TermAs[Fun2[D, Nat, Nat]]("λi:D. u(t)")
					rightMap := c.TermAs[Fun2[D, Nat, Nat]]("λi:D. v(t)")
					left := c.TermAs[Fun2[D, Fun[Nat, Nat], Nat]]("«left»(t)")
					right := c.TermAs[Fun2[D, Fun[Nat, Nat], Nat]]("«right»(t)")
					leftTempered := c.Have(
						"The first image is an argument with a tap at a(t)",
						"probe_limit_tempered(U, K, ν, p, C, λi:D. Q, I, «left»(t))",
						By(
							widthI,
							ports,
							data[0],
							constant,
							first,
							data[5],
							ultra,
							term_circuit.ProbeLimitArgumentImage.At(U, C, leftGroup, target, leftMap, I, f),
							term_circuit.ProbeLimitTemperedDef.At(U, K, ν, p, C, target, I, left)))
					rightTempered := c.Have(
						"The second image is an argument with a tap at b(t)",
						"probe_limit_tempered(U, K, ν, p, C, λi:D. Q, J, «right»(t))",
						By(
							widthJ,
							ports,
							data[1],
							constant,
							second,
							data[6],
							ultra,
							term_circuit.ProbeLimitArgumentImage.At(U, C, rightGroup, target, rightMap, J, g),
							term_circuit.ProbeLimitTemperedDef.At(U, K, ν, p, C, target, J, right)))
					exact := c.Have(
						"Each projected reading agrees with itself on every assignment",
						"∀w:(D → (num → num) → num). "+
							"    {i:D | ∀x:(num → num). x ∈ cone_assignments(C(i)) ⇒ w(i, x) = w(i, x)} ∈ U",
						BySets(ultra, laws))
					product := c.TermAs[Fun3[D, Nat, Nat, Nat]]("λi:D. β")
					part := c.TermAs[Fun2[D, Fun[Nat, Nat], Nat]]("«part»(t)")
					projected := c.Have(
						"Project the parent fragment through the commuting square",
						"probe_limit_fragment(U, "+
							"    K, "+
							"    ν, "+
							"    p, "+
							"    C, "+
							"    λi:D. Q, "+
							"    sector_hull(I, J), "+
							"    L, "+
							"    λi:D. λx:(num → num). β(«left»(t, i, x), «right»(t, i, x)), "+
							"    «part»(t))",
						By(
							system,
							context,
							constant,
							projectedPorts,
							sourceRange,
							data[3],
							first,
							second,
							exact,
							parent,
							term_circuit.ProbeLimitGateProjection.At(
								U,
								K,
								ν,
								p,
								C,
								leftGroup,
								rightGroup,
								source,
								target,
								c.TermAs[Fun3[D, Nat, Nat, Nat]]("λi:D. γ"),
								product,
								leftMap,
								rightMap,
								c.TermAs[Fun2[D, Nat, Nat]]("λi:D. λz:num. d(z, t)"),
								I,
								J,
								L,
								f,
								g,
								left,
								right,
								y,
								part)))
					fragment := c.Conjuncts(
						c.Unfolded(projected, term_circuit.ProbeLimitFragmentDef),
						"The projected fragment is tempered",
						"It agrees across L with the product")
					tempered := c.Conjuncts(
						c.Unfolded(fragment[0], term_circuit.ProbeLimitTemperedDef),
						"The sector L has positive width",
						"The groups are finite abelian",
						"The projected fragment is an argument",
						"It admits a tap")
					c.Show(
						"Propagate the two input depths through the target gate",
						By(
							data[4],
							tempered[2],
							system,
							context,
							leftTempered,
							rightTempered,
							constant,
							targetGate,
							between,
							hull,
							data[5],
							data[6],
							projected,
							term_circuit.GateTemperaturePropagation.At(
								U,
								K,
								ν,
								p,
								C,
								target,
								target,
								target,
								product,
								I,
								J,
								L,
								c.TermAs[Prod[Real, Real]]("sector_hull(I, J)"),
								left,
								right,
								part,
								a.Apply(t),
								b.Apply(t))))
				}))
			identity := arg.Have(
				"The summands already take values in Q",
				"group_homomorphism(Q, Q, λz:num. z)",
				By(
					Normalized,
					abelianQ,
					abelian_group.GroupOn,
					group_homomorphism.IdentityHom,
					functions.IdentityApply))
			id := arg.TermAs[Fun[Nat, Nat]]("λz:num. z")
			parts := arg.TermAs[Fun3[B, D, Fun[Nat, Nat], Nat]]("«part»")
			valid := arg.Have(
				"The sum over the fibre is an argument on L",
				"probe_limit_argument(U, C, λi:D. Q, λi:D. L, «sum»)",
				By(
					ultra,
					finiteFibre,
					abelianQ,
					identity,
					components,
					RawCorrectionArgument.At(U, C, s, Q, Q, L, parts, id)))
			supplied := arg.Have(
				"The common lower bound supplies the finite sum",
				"probe_limit_supplied(U, K, ν, p, C, «tap», «sum»)",
				By(
					system,
					context,
					finiteFibre,
					abelianQ,
					finiteQ,
					parentData[0],
					components,
					valid,
					RawCorrectionSupply.At(
						U, K, ν, p, C, s, Q, Q, L, parts, arg.TermAs[Fun[B, Real]]("«depth»"), h, id)))
			admissible := arg.Unfolded(parentData[2], probe_limit.ProbeLimitArgumentDef)
			pointwise := arg.Have(
				"On each valid assignment the parent takes values in Z, where the slot formula applies",
				"{i:D | probe_argument(C(i), Z, L, y(i))} ⊆ «agree»",
				BySets(sumFormula, cone_probe.ProbeArgumentDef))
			equal := arg.Have(
				"The slot agrees with the finite sum on a large set",
				"«agree» ∈ U",
				By(ultra, admissible, pointwise, laws))
			arg.Show(
				"Map the parent argument by r and transfer the tap from the sum",
				By(
					ultra,
					constant,
					readout,
					parentData[2],
					system,
					ports,
					parentData[0],
					valid,
					equal,
					supplied,
					term_circuit.ProbeLimitArgumentImage.At(
						U, C, source, target, arg.TermAs[Fun2[D, Nat, Nat]]("λi:D. r"), L, y),
					term_circuit.ProbeLimitDepthTapOn.At(U, K, ν, p, target, L, h),
					probe_limit.ProbeLimitSuppliedCongruence.At(
						U,
						K,
						ν,
						p,
						target,
						arg.TermAs[Fun[D, Prod[Real, Real]]]("λi:D. L"),
						C,
						arg.TermAs[Fun[D, ConeProbe[A]]]("«tap»"),
						arg.TermAs[Fun2[D, Fun[Nat, Nat], Nat]]("«sum»"),
						arg.TermAs[Fun2[D, Fun[Nat, Nat], Nat]]("«slot»"))))
		}),
})}
