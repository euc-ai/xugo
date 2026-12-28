package cone_translation

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/real/real_archimedean"
	"github.com/euc-ai/xugo/library/proofs/real/real_function_limits"
	"github.com/euc-ai/xugo/library/proofs/real/real_sequences"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/vector/euclidean"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_context"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_value"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_family"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_functional"
	"github.com/euc-ai/xugo/library/registry"
)

// ConeValueConvex — at every positive radius the value of a context, and in the limit its cone
// value, is jointly convex in the sites of the legs of its body. From a level N on a truncation of
// the context is a context whose legs have finitely many labels, so at a positive radius its value
// is p at one fixed nonzero tensor placed at the sites of the legs and at fixed rear points, less a
// rear reference the sites do not move (cone_value.ConeBackedPlacement), and p at a placed tensor is
// convex in the placement (tensor_functional.TensorFunctionalConvexity). A truncation of the moved
// context is the truncation moved, so the inequality holds between the values of the truncations of
// the three placed contexts; it passes to their limits over the levels, the values at the radius
// (cone_value.ConeTruncationLevels), and along the radii n + 1 to the cone values
// (cone_value.ConeValueLimit), a mix of two convergent sequences converging to the mix of their
// limits.
var ConeValueConvex = coneValueConvexThm{family.Add(registry.ProofEntry{
	Name: "ConeValueConvex",
	Key:  "prop_e1c91509d2f212f5",
	Reading: "At every positive radius the value of a context, and in the limit " +
		"its cone value, is jointly convex in the sites of the legs of its body.",
	Build: family.Sections(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀C:cone_context(A). " +
			"∀y z:(num → num → real). " +
			"∀a:real.",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"cone_context_on(K, ν, C)",
			"∀j:num. j < C.legs ⇒ y(j) ∈ vec_plane ∧ z(j) ∈ vec_plane",
			"&0 ≤ a",
			"a ≤ &1",
		},
		Conclusion: "(∀r:real. " +
			"    &0 < r ⇒ " +
			"    cone_rear_value(K, p, cone_place(C, «mix»), r) ≤ " +
			"    (&1 - a) * cone_rear_value(K, p, cone_place(C, y), r) + " +
			"    a * cone_rear_value(K, p, cone_place(C, z), r)) ∧ " +
			"cone_value(K, p, cone_place(C, «mix»)) ≤ " +
			"(&1 - a) * cone_value(K, p, cone_place(C, y)) + a * cone_value(K, p, cone_place(C, z))",
		Abbrev: Abbrev{
			// The sites of the legs mixed at the weight a.
			{Name: "mix", Text: "λj:num. λk:num. (&1 - a) * y(j, k) + a * z(j, k)"},
		},
	},
		func(ctx *Script, headline string) *GoalStackNode {
			// A sequence below a mix of two convergent sequences from some index on
			// has its limit below the mix of their limits.
			limitMix := ctx.Lemma(Statement{
				Binders: "∀f g h:(num → real). ∀l m k a:real. ∀N:num.",
				Hypotheses: []string{
					"∀n:num. N ≤ n ⇒ f(n) ≤ (&1 - a) * g(n) + a * h(n)",
					"f ⟶ l",
					"g ⟶ m",
					"h ⟶ k",
				},
				Conclusion: "l ≤ (&1 - a) * m + a * k",
			}, func(
				arg *Argument,
				f, g, h *Arrow[Nat, Real],
				l, m, k, a *Expr[Real],
				N *Expr[Nat],
				below, toL, toM, toK Fact,
			) {
				arg.Show(
					"the mix of g and h converges to the mix of their limits, and f stays below it from N on",
					By(
						below,
						toL,
						toM,
						toK,
						real_sequences.LimitScale.At(g, m, arg.TermAs[Real]("&1 - a")),
						real_sequences.LimitScale.At(h, k, a),
						real_sequences.LimitAdd.At(
							arg.TermAs[Fun[Nat, Real]]("λn:num. (&1 - a) * g(n)"),
							arg.TermAs[Fun[Nat, Real]]("λn:num. a * h(n)"),
							arg.TermAs[Real]("(&1 - a) * m"),
							arg.TermAs[Real]("a * k")),
						real_sequences.LimitLessEq.At(
							f,
							arg.TermAs[Fun[Nat, Real]]("λn:num. (&1 - a) * g(n) + a * h(n)"),
							l,
							arg.TermAs[Real]("(&1 - a) * m + a * k"),
							N)))
			})

			// For a context whose legs have finitely many labels the value at a positive
			// radius is jointly convex in the sites of the legs: it is p at one fixed
			// tensor F placed at the sites and at r times fixed points, less the rear
			// reference, and the placement by the mix is the mix of the placements.
			placedConvex := ctx.Lemma(Statement{
				Binders: "∀K:field_ops(A). " +
					"∀ν:(A → real). " +
					"∀p:(site_tensor(A, num → real) → real). " +
					"∀C:cone_context(A). " +
					"∀y z:(num → num → real). " +
					"∀a r:real.",
				Hypotheses: []string{
					"tensor_functional(K, ν, p)",
					"cone_context_on(K, ν, C)",
					"cone_finite_legs(C)",
					"∀j:num. j < C.legs ⇒ y(j) ∈ vec_plane",
					"∀j:num. j < C.legs ⇒ z(j) ∈ vec_plane",
					"&0 ≤ a",
					"a ≤ &1",
					"&0 < r",
				},
				Conclusion: "cone_backed_value(K, " +
					"    p, " +
					"    cone_place(C, λj:num. λk:num. (&1 - a) * y(j, k) + a * z(j, k)), " +
					"    r) ≤ " +
					"(&1 - a) * cone_backed_value(K, p, cone_place(C, y), r) + " +
					"a * cone_backed_value(K, p, cone_place(C, z), r)",
			}, func(
				arg *Argument,
				K *Expr[FieldOps[A]],
				ν *Arrow[A, Real],
				p *Arrow[SiteTensor[A, Fun[Nat, Real]], Real],
				C *Expr[ConeContext[A]],
				y, z *Arrow2[Nat, Nat, Real],
				a, r *Expr[Real],
				functional, context, finiteLegs, ySites, zSites, lower, upper, positive Fact,
			) {
				I, F, _, placement := arg.Unpack3As[Set[Nat], SiteTensor[A, Nat], Fun2[Nat, Nat, Real]](
					GroupPremises(functional, context, finiteLegs, cone_value.ConeBackedPlacement.At(K, ν, p, C)),
					"I",
					"F",
					"e")
				placed := arg.Conjuncts(
					placement,
					"F is a tensor on I",
					"F is nonzero",
					"the fixed points lie in the plane",
					"p at the tensor with rear taps of C placed by z is p at F placed by z and r")
				onI, nonzeroF, fixedInPlane, pAtPlaced := placed[0], placed[1], placed[2], placed[3]
				mix := arg.TermAs[Fun2[Nat, Nat, Real]]("λj:num. λk:num. (&1 - a) * y(j, k) + a * z(j, k)")
				mixSites := arg.Have(
					"the mix places the legs in the plane, at each leg a mix of two points of the plane",
					"∀j:num. j < C.legs ⇒ (λk:num. (&1 - a) * y(j, k) + a * z(j, k)) ∈ vec_plane",
					By(ySites, zSites, euclidean.PlaneMix))
				mixed := arg.Have(
					"placing the legs by the mix and the rear taps at r is the mix of the two placements",
					"(λi:num. λk:num. COND(i < C.legs, (&1 - a) * y(i, k) + a * z(i, k), r * e(i, k))) = "+
						"(λi:num. λk:num. "+
						"    (&1 - a) * COND(i < C.legs, y(i, k), r * e(i, k)) + "+
						"    a * COND(i < C.legs, z(i, k), r * e(i, k)))",
					Funext(),
					ByArith())
				inPlane := arg.Have(
					"both placements put every index of F in the plane",
					"∀i:num. "+
						"    (λk:num. COND(i < C.legs, y(i, k), r * e(i, k))) ∈ vec_plane ∧ "+
						"    (λk:num. COND(i < C.legs, z(i, k), r * e(i, k))) ∈ vec_plane",
					Derive(func(b *Argument) {
						i := b.FixAs[Nat]("i")
						b.Cases(b.Term("i < C.legs"))
						b.When(
							"a leg sits where y and z put it",
							func(c *Argument, leg Fact) {
								c.Show(
									"in the plane",
									By(ySites.At(i), zSites.At(i), leg))
							})
						b.Otherwise(
							"any other index sits at r times its fixed point",
							func(c *Argument, rear Fact) {
								c.Show(
									"r times a point of the plane, in the plane",
									By(rear, fixedInPlane.At(i), euclidean.PlaneScale.At(r, c.TermAs[Fun[Nat, Real]]("e(i)"))))
							})
					}))
				reference := arg.Have(
					"moving the legs keeps the variables, their alphabets and their sectors, so the rear reference",
					"∀u:(num → num → real). cone_rear_reference(cone_place(C, u), r) = cone_rear_reference(C, r)",
					Simp(Fwd(cone_value.ConeRearReferenceDef), Fwd(cone_context.ConePlaceDef)),
					Basic())
				convex := arg.Have(
					"p at F placed is convex in the placement",
					"p(site_group(field_ring(K), "+
						"        F, "+
						"        λi:num. λk:num. COND(i < C.legs, (&1 - a) * y(i, k) + a * z(i, k), r * e(i, k)))) ≤ "+
						"(&1 - a) * "+
						"p(site_group(field_ring(K), F, λi:num. λk:num. COND(i < C.legs, y(i, k), r * e(i, k)))) + "+
						"a * p(site_group(field_ring(K), F, λi:num. λk:num. COND(i < C.legs, z(i, k), r * e(i, k))))",
					By(
						mixed,
						functional,
						onI,
						nonzeroF,
						inPlane,
						lower,
						upper,
						tensor_functional.TensorFunctionalConvexity.At(
							K,
							ν,
							p,
							I,
							F,
							arg.TermAs[Fun2[Nat, Nat, Real]]("λi:num. λk:num. COND(i < C.legs, y(i, k), r * e(i, k))"),
							arg.TermAs[Fun2[Nat, Nat, Real]]("λi:num. λk:num. COND(i < C.legs, z(i, k), r * e(i, k))"),
							a)))
				arg.Show(
					"the three values subtract one rear reference from p at F placed by the mix, by y and by z",
					ByArith(
						convex,
						pAtPlaced.At(mix, r),
						pAtPlaced.At(y, r),
						pAtPlaced.At(z, r),
						mixSites,
						ySites,
						zSites,
						positive,
						reference.At(mix),
						reference.At(y),
						reference.At(z),
						cone_value.ConeBackedValueDef))
			})

			return ctx.Theorem(headline,
				func(
					arg *Argument,
					K *Expr[FieldOps[A]],
					ν *Arrow[A, Real],
					p *Arrow[SiteTensor[A, Fun[Nat, Real]], Real],
					C *Expr[ConeContext[A]],
					y, z *Arrow2[Nat, Nat, Real],
					a *Expr[Real],
					functional Fact,
					context cone_context.ConeContextFact[on.K],
					sites, lower, upper Fact,
				) {
					mix := arg.TermAs[Fun2[Nat, Nat, Real]]("«mix»")
					ySites := arg.Have(
						"y places the legs in the plane",
						"∀j:num. j < C.legs ⇒ y(j) ∈ vec_plane",
						By(sites))
					zSites := arg.Have(
						"and so does z",
						"∀j:num. j < C.legs ⇒ z(j) ∈ vec_plane",
						By(sites))
					mixSites := arg.Have(
						"and so does their mix, at each leg a mix of two points of the plane",
						"∀j:num. j < C.legs ⇒ (λk:num. (&1 - a) * y(j, k) + a * z(j, k)) ∈ vec_plane",
						By(sites, euclidean.PlaneMix))
					commute := arg.Have(
						"a truncation of a placed context is the truncation placed",
						"∀n:num. ∀u:(num → num → real). "+
							"    cone_truncate(K, n, cone_place(C, u)) = cone_place(cone_truncate(K, n, C), u)",
						Simp(Fwd(cone_context.ConeTruncateDef), Fwd(cone_context.ConePlaceDef)),
						Basic())
					levelLimits := arg.Have(
						"at each radius the values of the truncations of a placed context converge to its value there",
						Statement{
							Binders:    "∀u:(num → num → real). ∀r:real.",
							Hypotheses: []string{"∀j:num. j < C.legs ⇒ u(j) ∈ vec_plane"},
							Conclusion: "(λn:num. cone_backed_value(K, p, cone_truncate(K, n, cone_place(C, u)), r)) ⟶ " +
								"cone_rear_value(K, p, cone_place(C, u), r)",
						},
						Derive(func(b *Argument) {
							u := b.FixAs[Fun2[Nat, Nat, Real]]("u")
							b.FixAs[Real]("r")
							placedSites := b.Assume()
							placed := b.Have(
								"the placed context is a context",
								"cone_context_on(K, ν, cone_place(C, u))",
								By(placedSites, context, cone_context.ConePlaceContext.At(K, ν, C, u)))
							_, levels := b.UnpackAs[Nat](
								GroupPremises(
									functional,
									placed,
									cone_value.ConeTruncationLevels.At(K, ν, p, b.TermAs[ConeContext[A]]("cone_place(C, u)"))),
								"L")
							b.Show(
								"whose truncations from a level L on have values rising to its value",
								By(levels))
						}))
					unbounded := arg.Have(
						"the radii n + 1 pass every bound",
						"∀B:real. ∃N:num. ∀n:num. N ≤ n ⇒ B ≤ &n + &1",
						Derive(func(b *Argument) {
							B := b.FixAs[Real]("B")
							N, above := b.UnpackAs[Nat](real_archimedean.ExistsNumAbove.At(B), "N")
							b.Take(N)
							b.FixAs[Nat]("n")
							later := b.Assume()
							b.Show(
								"n + 1 lies above N, which lies above B",
								ByArith(later, above))
						}))
					radiusLimits := arg.Have(
						"along the radii n + 1 the values of a placed context converge to its cone value",
						Statement{
							Binders:    "∀u:(num → num → real).",
							Hypotheses: []string{"∀j:num. j < C.legs ⇒ u(j) ∈ vec_plane"},
							Conclusion: "(λn:num. cone_rear_value(K, p, cone_place(C, u), &n + &1)) ⟶ " +
								"cone_value(K, p, cone_place(C, u))",
						},
						Derive(func(b *Argument) {
							u := b.FixAs[Fun2[Nat, Nat, Real]]("u")
							placedSites := b.Assume()
							b.Show(
								"a limit at +∞ is the limit along every sequence that passes every bound",
								By(
									placedSites,
									context,
									functional,
									unbounded,
									cone_context.ConePlaceContext.At(K, ν, C, u),
									cone_value.ConeValueLimit.At(K, ν, p, b.TermAs[ConeContext[A]]("cone_place(C, u)")),
									real_function_limits.LimitAtPosInfinityImpSequential.At(
										b.TermAs[Fun[Real, Real]]("λr:real. cone_rear_value(K, p, cone_place(C, u), r)"),
										b.TermAs[Real]("cone_value(K, p, cone_place(C, u))"),
										b.TermAs[Fun[Nat, Real]]("λn:num. &n + &1")),
									functions.ComposeApply))
						}))
					N, level := arg.UnpackAs[Nat](cone_context.ConeEventualLevel.Read(context), "N")
					levelwise := arg.Have(
						"from N on, at a positive radius, the value of a truncation is convex in the sites",
						Statement{
							Binders:    "∀n:num. ∀r:real.",
							Hypotheses: []string{"N ≤ n", "&0 < r"},
							Conclusion: "cone_backed_value(K, p, cone_truncate(K, n, cone_place(C, «mix»)), r) ≤ " +
								"(&1 - a) * cone_backed_value(K, p, cone_truncate(K, n, cone_place(C, y)), r) + " +
								"a * cone_backed_value(K, p, cone_truncate(K, n, cone_place(C, z)), r)",
						},
						Derive(func(b *Argument) {
							n := b.FixAs[Nat]("n")
							r := b.FixAs[Real]("r")
							given := b.Conjuncts(
								b.Assume(),
								"n is at least N",
								"r is positive")
							pastN, positive := given[0], given[1]
							truncation := b.Have(
								"the truncation at n is a context whose legs have finitely many labels and are the legs of C",
								"cone_context_on(K, ν, cone_truncate(K, n, C)) ∧ "+
									"cone_finite_legs(cone_truncate(K, n, C)) ∧ "+
									"cone_truncate(K, n, C).legs = C.legs",
								SplitConjAll(
									Case(
										"a context, n being a level of C",
										By(level.At(n), pastN, context, cone_context.ConeTruncateContext.At(K, ν, n, C))),
									Case(
										"whose legs carry finitely many labels, as a truncated body does",
										Unfold(cone_context.ConeFiniteLegsDef),
										By(cone_context.ConeTruncateDef, cone_context.ConeBodyDef, tensor_family.SiteTruncateLabelsFinite)),
									Case(
										"which are the legs of C",
										By(cone_context.ConeTruncateDef, cone_context.ConeLegsDef))))
							placedLevel := b.Have(
								"so the value of the truncation placed is convex in the placement",
								"cone_backed_value(K, p, cone_place(cone_truncate(K, n, C), «mix»), r) ≤ "+
									"(&1 - a) * cone_backed_value(K, p, cone_place(cone_truncate(K, n, C), y), r) + "+
									"a * cone_backed_value(K, p, cone_place(cone_truncate(K, n, C), z), r)",
								By(
									truncation,
									ySites,
									zSites,
									lower,
									upper,
									positive,
									functional,
									At(placedConvex, K, ν, p, b.TermAs[ConeContext[A]]("cone_truncate(K, n, C)"), y, z, a, r)))
							b.Show(
								"and a truncation of a placed context is the truncation placed",
								By(placedLevel, commute))
						}))
					rearConvex := arg.Have(
						"at each positive radius the value is convex in the "+
							"sites, the limit over the levels keeping the inequality",
						Statement{
							Binders:    "∀r:real.",
							Hypotheses: []string{"&0 < r"},
							Conclusion: "cone_rear_value(K, p, cone_place(C, «mix»), r) ≤ " +
								"(&1 - a) * cone_rear_value(K, p, cone_place(C, y), r) + " +
								"a * cone_rear_value(K, p, cone_place(C, z), r)",
						},
						Derive(func(b *Argument) {
							r := b.FixAs[Real]("r")
							positive := b.Assume()
							b.Show(
								"the values of the truncations converge, and from N on the inequality holds between them",
								By(
									levelLimits.At(mix, r),
									levelLimits.At(y, r),
									levelLimits.At(z, r),
									mixSites,
									ySites,
									zSites,
									levelwise,
									positive,
									At(
										limitMix,
										b.TermAs[Fun[Nat, Real]](
											"λn:num. cone_backed_value(K, p, cone_truncate(K, n, cone_place(C, «mix»)), r)"),
										b.TermAs[Fun[Nat, Real]](
											"λn:num. cone_backed_value(K, p, cone_truncate(K, n, cone_place(C, y)), r)"),
										b.TermAs[Fun[Nat, Real]](
											"λn:num. cone_backed_value(K, p, cone_truncate(K, n, cone_place(C, z)), r)"),
										b.TermAs[Real]("cone_rear_value(K, p, cone_place(C, «mix»), r)"),
										b.TermAs[Real]("cone_rear_value(K, p, cone_place(C, y), r)"),
										b.TermAs[Real]("cone_rear_value(K, p, cone_place(C, z), r)"),
										a,
										N)))
						}))
					positiveRadii := arg.Have(
						"the radii n + 1 are positive",
						"∀n:num. &0 < &n + &1",
						ByArith())
					arg.Show(
						"at each positive radius, and along the radii n + 1 in the limit",
						SplitConj(
							Case(
								"at each positive radius, by the limit over the levels",
								By(rearConvex)),
							Case(
								"along the radii n + 1 the inequality between the values passes to the cone values",
								By(
									radiusLimits.At(mix),
									radiusLimits.At(y),
									radiusLimits.At(z),
									mixSites,
									ySites,
									zSites,
									rearConvex,
									positiveRadii,
									At(
										limitMix,
										arg.TermAs[Fun[Nat, Real]]("λn:num. cone_rear_value(K, p, cone_place(C, «mix»), &n + &1)"),
										arg.TermAs[Fun[Nat, Real]]("λn:num. cone_rear_value(K, p, cone_place(C, y), &n + &1)"),
										arg.TermAs[Fun[Nat, Real]]("λn:num. cone_rear_value(K, p, cone_place(C, z), &n + &1)"),
										arg.TermAs[Real]("cone_value(K, p, cone_place(C, «mix»))"),
										arg.TermAs[Real]("cone_value(K, p, cone_place(C, y))"),
										arg.TermAs[Real]("cone_value(K, p, cone_place(C, z))"),
										a,
										arg.TermAs[Nat]("0"))))))
				})
		}),
})}
