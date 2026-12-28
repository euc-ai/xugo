package term_circuit

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/abelian_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/real/real_order_ring"
	"github.com/euc-ai/xugo/library/proofs/topology/ultrafilter"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_probe"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/plane_sector"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/probe_limit"
	"github.com/euc-ai/xugo/library/registry"
)

// ProbeLimitCongruentTapEquivalence — up to the depth of congruence,
// two readings supply the same taps. On each fibre of the quotient
// the first argument is a fixed left translate of the second.
var ProbeLimitCongruentTapEquivalence = probeLimitCongruentTapEquivalenceThm{family.Add(registry.ProofEntry{
	Name: "ProbeLimitCongruentTapEquivalence",
	Key:  "prop_b2409d19a8d2e4f",

	Build: family.Theorem(Statement{
		Binders: "∀U:set(set(D)). " +
			"∀K:(D → field_ops(A)). " +
			"∀ν:(D → A → real). " +
			"∀p:(D → site_tensor(A, num → real) → real). " +
			"∀C:(D → cone_context(A)). " +
			"∀X:(D → group_ops(num)). " +
			"∀I:prod(real, real). " +
			"∀f g:(D → (num → num) → num). " +
			"∀a h:real.",
		Hypotheses: []string{
			"probe_limit_system(U, K, ν, p)",
			"probe_limit_context(U, K, ν, C)",
			"fst(I) < snd(I)",
			"«groups» ∈ U",
			"probe_limit_argument(U, C, X, λi:D. I, f)",
			"probe_limit_argument(U, C, X, λi:D. I, g)",
			"a ≤ h",
			"probe_limit_congruent(U, K, ν, p, C, X, I, f, g, h)",
		},
		Conclusion: "probe_limit_supplied(U, K, ν, p, C, «tap», f) ⇔ " +
			"probe_limit_supplied(U, K, ν, p, C, «tap», g)",
		Abbrev: Abbrev{
			{Name: "groups", Text: "{i:D | abelian_group_on(X(i)) ∧ finite(X(i).carrier)}"},
			{Name: "tap", Text: "λi:D. probe_tap(K(i), X(i), I, depth_site(a))"},
			// The correction and both readings have the same group.
			{Name: "common", Text: "λi:D. " +
				"    fst(I) < snd(I) ∧ " +
				"    abelian_group_on(X(i)) ∧ " +
				"    finite(X(i).carrier) ∧ " +
				"    abelian_group_on(X(i)) ∧ " +
				"    finite(X(i).carrier) ∧ " +
				"    abelian_group_on(X(i)) ∧ " +
				"    finite(X(i).carrier) ∧ " +
				"    depth_site(a) ∈ vec_plane ∧ " +
				"    (∀u v:(num → num). " +
				"        u ∈ cone_assignments(C(i)) ∧ " +
				"        v ∈ cone_assignments(C(i)) ∧ " +
				"        probe_limit_quotient(X, f, g, i, u) = probe_limit_quotient(X, f, g, i, v) ⇒ " +
				"        (f(i, u) = f(i, v) ⇔ g(i, u) = g(i, v)))"},
			{Name: "good", Text: "«groups» ∩ " +
				"{i:D | probe_argument(C(i), X(i), I, f(i))} ∩ " +
				"{i:D | probe_argument(C(i), X(i), I, g(i))}"},
		},
	},
		func(
			arg *Argument,
			U *Expr[Set[Set[D]]],
			K *Arrow[D, FieldOps[A]],
			ν *Arrow2[D, A, Real],
			p *Arrow2[D, SiteTensor[A, Fun[Nat, Real]], Real],
			C *Arrow[D, ConeContext[A]],
			X *Arrow[D, GroupOps[Nat]],
			I *Expr[Prod[Real, Real]],
			f, g *Arrow2[D, Fun[Nat, Nat], Nat],
			a, h *Expr[Real],
			system, context, positive, groups, first, second, lower, congruent Fact,
		) {
			filter := arg.Have(
				"The system is indexed by an ultrafilter",
				"ultra_on(U)",
				By(system, probe_limit.ProbeLimitSystemDef.At(U, K, ν, p)))
			laws := ultrafilter.UltraOnDef.At(U)
			identities := arg.Have(
				"The identity preserves the group operations",
				"«groups» ⊆ {i:D | group_homomorphism(X(i), X(i), identity_map)}",
				BySets(abelian_group.GroupOn, group_homomorphism.IdentityHom))
			hom := arg.Have(
				"The identity is a homomorphism on a large set",
				"{i:D | group_homomorphism(X(i), X(i), identity_map)} ∈ U",
				By(filter, groups, identities, laws))
			within := arg.Have(
				"Both arguments use the same sector",
				"sector_within(I, I)",
				Simp(Fwd(plane_sector.SectorWithinDef)),
				By(real_order_ring.LessEqRefl))
			valid := arg.Have(
				"The quotient is an argument on that sector",
				"probe_limit_argument(U, C, X, λi:D. I, probe_limit_quotient(X, f, g))",
				By(
					filter,
					within,
					hom,
					first,
					second,
					ProbeLimitQuotientImage.At(
						U, C, X, X, arg.TermAs[Fun2[D, Nat, Nat]]("λi:D. identity_map⟨A:num⟩"), I, I, f, g)))
			quotient := arg.TermAs[Fun2[D, Fun[Nat, Nat], Nat]]("probe_limit_quotient(X, f, g)")
			correction := arg.Have(
				"Lower the tap on the quotient from h to a by taking its identity image",
				"probe_limit_supplied(U, K, ν, p, C, «tap», probe_limit_quotient(X, f, g))",
				By(
					system,
					context,
					groups,
					positive,
					lower,
					valid,
					arg.Unfolded(congruent, ProbeLimitCongruentDef),
					ProbeLimitTapImage.At(
						U, K, ν, p, C, X, X, arg.TermAs[Fun2[D, Nat, Nat]]("λi:D. λn:num. n"), I, quotient, h, a)))
			good := arg.Have(
				"Take the indices where the group and both arguments are valid",
				"«good» ∈ U",
				By(
					filter,
					groups,
					arg.Unfolded(first, probe_limit.ProbeLimitArgumentDef),
					arg.Unfolded(second, probe_limit.ProbeLimitArgumentDef),
					laws))
			pointwise := arg.Have(
				"At each such index the two readings have the same fibres when the quotient is fixed",
				Statement{
					Binders: "∀i:D.",
					Hypotheses: []string{
						"abelian_group_on(X(i))",
						"finite(X(i).carrier)",
						"probe_argument(C(i), X(i), I, f(i))",
						"probe_argument(C(i), X(i), I, g(i))",
					},
					Conclusion: "«common»(i)",
				},
				Derive(func(b *Argument) {
					i := b.FixAs[D]("i")
					data := b.Assume()
					b.Do(SplitConj(
						Case(
							"Both readings use the same group, sector and depth site",
							By(positive, data, plane_sector.DepthSiteInPlane.At(a))),
						Case(
							"Translation by the quotient preserves and reflects equality",
							Derive(func(c *Argument) {
								structure := c.Have(
									"The values lie in a group",
									"group_on(X(i))",
									By(data, abelian_group.GroupOn.At(X.Apply(i))))
								recover := c.Have(
									"Multiplying the quotient by g recovers f on assignments",
									Statement{
										Binders:    "∀w:(num → num).",
										Hypotheses: []string{"w ∈ cone_assignments(C(i))"},
										Conclusion: "g(i, w) ∈ X(i).carrier ∧ " +
											"probe_limit_quotient(X, f, g, i, w) ∈ X(i).carrier ∧ " +
											"X(i).mul(probe_limit_quotient(X, f, g, i, w), g(i, w)) = f(i, w)",
									},
									Derive(func(d *Argument) {
										w := d.FixAs[Fun[Nat, Nat]]("w")
										assigned := d.Assume()
										numerator := f.Apply(i, w)
										denominator := g.Apply(i, w)
										d.Show(
											"Cancel the inverse of the denominator on the right",
											Simp(Fwd(ProbeLimitQuotientDef)),
											By(
												assigned,
												d.Unfolded(data, cone_probe.ProbeArgumentDef),
												group.InvIn.Read(structure).AsFact().At(denominator),
												group.MulIn.Read(structure).AsFact().At(numerator, d.TermAs[Nat]("X(i).inv(g(i, w))")),
												group.InvMulCancelRightOn.Read(structure).AsFact().At(denominator, numerator)))
									}))
								u := c.FixAs[Fun[Nat, Nat]]("u")
								v := c.FixAs[Fun[Nat, Nat]]("v")
								same := c.Assume()
								c.Show(
									"Cancel the common quotient on the left",
									By(
										same,
										recover.At(u),
										recover.At(v),
										group.LeftCancelOn.Read(structure).AsFact().At(
											c.TermAs[Nat]("probe_limit_quotient(X, f, g, i, u)"), g.Apply(i, u), g.Apply(i, v))))
							}))))
				}))
			included := arg.Have(
				"The fibre criterion holds throughout the intersection",
				"«good» ⊆ {i:D | «common»(i)}",
				BySets(pointwise))
			common := arg.Have(
				"The criterion therefore holds on a large set",
				"{i:D | «common»(i)} ∈ U",
				By(filter, good, included, laws))
			arg.Show(
				"With the quotient supplied, either tap supplies the other",
				By(
					system,
					context,
					common,
					valid,
					first,
					second,
					correction,
					probe_limit.ProbeLimitTapReadback.At(
						U, K, ν, p, C, X, X, X, arg.TermAs[Fun[D, Prod[Real, Real]]]("λi:D. I"),
						arg.TermAs[Fun2[D, Nat, Real]]("λi:D. depth_site(a)"), quotient, f, g)))
		}),
})}

// ProbeLimitCongruentTapped transfers a tap of the second argument
// to the first at any depth up to their precision of agreement.
var ProbeLimitCongruentTapped = probeLimitCongruentTappedThm{family.Add(registry.ProofEntry{
	Name: "ProbeLimitCongruentTapped",
	Key:  "prop_1f32062d5a6201b",
	Build: family.Theorem(Statement{
		Binders: "∀U:set(set(D)). " +
			"∀K:(D → field_ops(A)). " +
			"∀ν:(D → A → real). " +
			"∀p:(D → site_tensor(A, num → real) → real). " +
			"∀C:(D → cone_context(A)). " +
			"∀X:(D → group_ops(num)). " +
			"∀I:prod(real, real). " +
			"∀f g:(D → (num → num) → num). " +
			"∀a h:real.",
		Hypotheses: []string{
			"probe_limit_system(U, K, ν, p)",
			"probe_limit_context(U, K, ν, C)",
			"fst(I) < snd(I)",
			"«groups» ∈ U",
			"probe_limit_argument(U, C, X, λi:D. I, f)",
			"probe_limit_argument(U, C, X, λi:D. I, g)",
			"a ≤ h",
			"probe_limit_congruent(U, K, ν, p, C, X, I, f, g, h)",
			"probe_limit_supplied(U, K, ν, p, C, «tap», g)",
		},
		Conclusion: "probe_limit_supplied(U, K, ν, p, C, «tap», f)",
		Abbrev: Abbrev{
			{Name: "groups", Text: "{i:D | abelian_group_on(X(i)) ∧ finite(X(i).carrier)}"},
			{Name: "tap", Text: "λi:D. probe_tap(K(i), X(i), I, depth_site(a))"},
		},
	}, func(
		arg *Argument,
		U *Expr[Set[Set[D]]],
		K *Arrow[D, FieldOps[A]],
		ν *Arrow2[D, A, Real],
		p *Arrow2[D, SiteTensor[A, Fun[Nat, Real]], Real],
		C *Arrow[D, ConeContext[A]],
		X *Arrow[D, GroupOps[Nat]],
		I *Expr[Prod[Real, Real]],
		f, g *Arrow2[D, Fun[Nat, Nat], Nat],
		a, h *Expr[Real],
		system, context, positive, groups, first, second, lower, congruent, tapped Fact,
	) {
		arg.Show(
			"Transfer the second tap to the first argument",
			By(
				system,
				context,
				positive,
				groups,
				first,
				second,
				lower,
				congruent,
				tapped,
				ProbeLimitCongruentTapEquivalence.At(U, K, ν, p, C, X, I, f, g, a, h)))
	}),
})}
