// Exterior differentiation carries k-forms to (k + 1)-forms: it preserves
// overlap compatibility by the Euclidean pullback law and locality on open
// coordinate overlaps. It is linear, hence additive, and squares to zero. The
// graded Leibniz rule is stated as a card (ExteriorDerivativeLeibniz); read
// from it, d takes β ∧ ω to dβ ∧ ω against a closed factor ω.

package differential_form

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/function_module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/manifold/smooth_manifold"
	"github.com/euc-ai/xugo/library/proofs/real/real_ring"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_form"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_smooth"
	"github.com/euc-ai/xugo/library/registry"
)

// ExteriorDerivativeForm — the exterior derivative of a k-form on a
// manifold is a (k + 1)-form. On a compatible chart it is the Euclidean
// derivative of a Euclidean k-form, and on any other chart it is zero by
// definition. On the open overlap of two compatible charts, restricting
// the derivative of the c component is differentiating its restriction;
// the overlap equation makes that restriction the pullback of the d
// component, and differentiating a pullback along the smooth transition,
// which carries the overlap into d's coordinate image, is pulling back
// the derivative.
var ExteriorDerivativeForm = exteriorDerivativeFormThm{family.Add(registry.ProofEntry{
	Name: "ExteriorDerivativeForm",
	Key:  "prop_5d171a605351be6",
	Reading: "Restriction to an open overlap agrees locally with the original " +
		"component, so differentiation does not see the zero extension across the " +
		"overlap boundary. No smoothness across a chart boundary is claimed.",
	Build: family.Theorem(Statement{
		Binders: "∀M:manifold_ops(A). " +
			"∀k:num. " +
			"∀ω:(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real).",
		Hypotheses: []string{"manifold_form_on(M, k, ω)"},
		Conclusion: "manifold_form_on(M, k + 1, manifold_exterior_derivative(M, k, ω))",
	},
		func(
			a *Argument,
			M *Expr[smooth_manifold.ManifoldOps[A]],
			k *Expr[Nat],
			ω *Expr[Fun3[Prod[Set[A], Fun2[A, Nat, Real]], Fun[Nat, Real], Fun2[Nat, Nat, Real], Real]],
			form Fact,
		) {
			manifold := a.Have(
				"M is a smooth manifold",
				"smooth_manifold_on(M)",
				By(form, FormManifold.At(M, k, ω)))
			a.Show(
				"dω meets the four clauses of a (k + 1)-form",
				Simp(Fwd(FormOnDef)),
				SplitConjAll(
					Case(
						"M is a smooth manifold",
						By(manifold)),
					Case(
						"on a compatible chart dω is the Euclidean derivative of the k-form ω(c), a (k + 1)-form",
						Derive(func(b *Argument) {
							c := b.FixAs[Prod[Set[A], Fun2[A, Nat, Real]]]("c")
							compatible := b.Assume()
							b.Show(
								"the exterior derivative of a Euclidean k-form is a (k + 1)-form",
								Simp(Fwd(ExteriorDerivativeDef)),
								By(compatible, form, FormComponent.At(M, k, ω, c), vec_form.ExteriorDerivativeForm))
						})),
					Case(
						"on any other chart dω is zero by definition",
						Derive(func(b *Argument) {
							c := b.FixAs[Prod[Set[A], Fun2[A, Nat, Real]]]("c")
							incompatible := b.Assume()
							b.Show(
								"the definition of d takes its zero branch off the compatible charts",
								By(Normalized, incompatible, ExteriorDerivativeDef.At(M, k, ω, c)))
						})),
					Case(
						"on the overlap of two compatible charts the restricted "+
							"c component of dω is the pullback of its d component",
						Derive(func(b *Argument) {
							c := b.FixAs[Prod[Set[A], Fun2[A, Nat, Real]]]("c")
							d := b.FixAs[Prod[Set[A], Fun2[A, Nat, Real]]]("d")
							compatible := b.Conjuncts(
								b.Assume(),
								"c is compatible",
								"d is compatible")
							cCompatible, dCompatible := compatible[0], compatible[1]
							transition := b.Conjuncts(
								GroupPremises(
									smooth_manifold.SmoothManifoldAtlas.Read(manifold),
									cCompatible,
									dCompatible,
									smooth_manifold.CompatibleTransition.At(M, c, d)),
								"the overlap is open",
								"the reverse overlap is open",
								"the transition is a diffeomorphism of the overlap onto the reverse overlap")
							open := transition[0]
							diffeomorphism := b.Conjuncts(
								b.Unfolded(transition[2], vec_smooth.DiffeomorphicMapDef),
								"the transition is smooth on the overlap",
								"the transition carries the overlap into the reverse overlap",
								"the transition has a smooth inverse")
							smooth, maps := diffeomorphism[0], diffeomorphism[1]
							reverseInside := b.Have(
								"the reverse overlap lies in d's coordinate image",
								"«overlap»(d, c) ⊆ «chart image»(d)",
								By(set_order.InterSubset, set_image.ImageSubset))
							into := b.Have(
								"the transition carries the overlap into d's coordinate image",
								"∀x:(num → real). x ∈ «overlap»(c, d) ⇒ «transition»(c, d)(x) ∈ «chart image»(d)",
								BySets(maps, reverseInside))
							b.Show(
								"restricted to the overlap, the derivative of ω(c) is the pullback of the derivative of ω(d)",
								Simp(Fwd(ExteriorDerivativeDef)),
								CalcEq(
									Leg(
										b.Term("vec_exterior_derivative⟨M.dim⟩(«overlap»(c, d), "+
											"    k, "+
											"    normalize_on(«overlap»(c, d), λP:(num → num → real). &0, ω(c)))"),
										"on the open overlap inside c's coordinate image, restricting commutes with d",
										By(open, set_order.InterSubset, set_image.ImageSubset, vec_form.ExteriorDerivativeRestrict)),
									Leg(
										b.Term("vec_exterior_derivative⟨M.dim⟩(«overlap»(c, d), "+
											"    k, "+
											"    vec_form_pullback⟨M.dim, M.dim⟩(«overlap»(c, d), k, «transition»(c, d), ω(d)))"),
										"on the overlap the c component of ω is the pullback of its d component",
										By(cCompatible, dCompatible, form, FormOverlap.At(M, k, ω, c, d))),
									FinalLeg(
										"d commutes with pullback along the smooth transition into d's coordinate image",
										By(
											open,
											smooth,
											into,
											dCompatible,
											form,
											FormComponent.At(M, k, ω, d),
											vec_form.PullbackExteriorDerivative)),
								))
						})),
				))
		}),
})}

// ExteriorDerivativeLinear — the exterior derivative is a real-linear map
// from the k-forms to the (k + 1)-forms. Both degree modules are modules,
// d carries k-forms to (k + 1)-forms, and the module operations are taken
// chart by chart, point by point. On a compatible chart d is the Euclidean
// derivative on the coordinate image, which is linear there because that
// image is open; on any other chart both sides vanish.
var ExteriorDerivativeLinear = exteriorDerivativeLinearThm{family.Add(registry.ProofEntry{
	Name: "ExteriorDerivativeLinear",
	Key:  "prop_c67df233604e2b25",
	Build: family.Theorem(Statement{
		Binders: "∀M:smooth_manifold_on(A). ∀k:num.",
		Conclusion: "module_homomorphism(real_ring, " +
			"    manifold_form_module(M, k), " +
			"    manifold_form_module(M, k + 1), " +
			"    manifold_exterior_derivative(M, k))",
	},
		func(a *Argument, manifold Fact, k *Expr[Nat]) {
			type chart = Prod[Set[A], Fun2[A, Nat, Real]]
			type form = Fun3[chart, Fun[Nat, Real], Fun2[Nat, Nat, Real], Real]
			M := a.TermAs[smooth_manifold.ManifoldOps[A]]("M")
			a.Show(
				"read through the pointwise operations of the form modules, d is linear",
				Unfold(module_homomorphism.ModuleHomomorphismDef),
				Simp(Fwd(function_module.FunAddDef), Fwd(function_module.FunSmulDef)),
				SplitConjAll(
					Case(
						"the k-forms are a real module",
						By(manifold, FormModule)),
					Case(
						"so are the (k + 1)-forms",
						By(manifold, FormModule)),
					Case(
						"d carries a k-form to a (k + 1)-form",
						By(ExteriorDerivativeForm)),
					Case(
						"d(u + v) = du + dv",
						Derive(func(b *Argument) {
							u := b.FixAs[form]("u")
							v := b.FixAs[form]("v")
							inCarrier := b.Assume()
							forms := b.Have(
								"the carrier is the k-forms, so u and v are k-forms",
								"manifold_form_on(M, k, u) ∧ manifold_form_on(M, k, v)",
								By(inCarrier, FormModulePointwise.At(M, k, b.TermAs[Real]("&0"), u, v)))
							b.Show(
								"at each chart, point and frame",
								Funext(),
								Derive(func(e *Argument) {
									c := e.FixAs[chart]("c")
									e.FixAs[Fun[Nat, Real]]("x")
									e.FixAs[Fun2[Nat, Nat, Real]]("P")
									e.Cases(e.Term("compatible_chart(M, c)"))
									e.When(
										"on a compatible chart the Euclidean derivative adds",
										func(f *Argument, compatible Fact) {
											linear := f.Have(
												"on the open coordinate image of c the Euclidean d is linear",
												"module_homomorphism(real_ring, "+
													"    vec_form_module⟨M.dim⟩(«chart image»(c), k), "+
													"    vec_form_module⟨M.dim⟩(«chart image»(c), k + 1), "+
													"    vec_exterior_derivative⟨M.dim⟩(«chart image»(c), k))",
												By(compatible, smooth_manifold.CompatibleChartImage.At(M, c), vec_form.ExteriorDerivativeLinear))
											additive := f.Have(
												"d(u(c) + v(c)) = du(c) + dv(c) in the Euclidean form modules",
												"vec_exterior_derivative⟨M.dim⟩(«chart image»(c), "+
													"    k, "+
													"    vec_form_module⟨M.dim⟩(«chart image»(c), k).add(u(c), v(c))) = "+
													"vec_form_module⟨M.dim⟩(«chart image»(c), k + 1).add( "+
													"    vec_exterior_derivative⟨M.dim⟩(«chart image»(c), k, u(c)), "+
													"    vec_exterior_derivative⟨M.dim⟩(«chart image»(c), k, v(c)))",
												By(
													compatible,
													forms,
													FormComponent.At(M, k, u, c),
													FormComponent.At(M, k, v, c),
													vec_form.FormModuleOperations,
													module_homomorphism.HomAdd.Read(linear)))
											f.Show(
												"on c, d is the Euclidean derivative, and the module sums are the pointwise sums",
												Simp(Fwd(ExteriorDerivativeDef)),
												By(f.Simplified(additive, Fwd(vec_form.FormModuleOperations))))
										})
									e.Otherwise(
										"on any other chart all three derivatives are zero, and 0 + 0 = 0",
										Simp(Fwd(ExteriorDerivativeDef), Fwd(real_ring.AddRightId)),
										Refl())
								}))
						})),
					Case(
						"d(s · u) = s · du",
						Derive(func(b *Argument) {
							b.FixAs[Real]("s")
							u := b.FixAs[form]("u")
							inCarrier := b.Assume()
							form := b.Have(
								"the carrier is the k-forms, so u is a k-form",
								"manifold_form_on(M, k, u)",
								By(inCarrier, FormModulePointwise.At(M, k, b.TermAs[Real]("&0"), u, u)))
							b.Show(
								"at each chart, point and frame",
								Funext(),
								Derive(func(e *Argument) {
									c := e.FixAs[chart]("c")
									e.FixAs[Fun[Nat, Real]]("x")
									e.FixAs[Fun2[Nat, Nat, Real]]("P")
									e.Cases(e.Term("compatible_chart(M, c)"))
									e.When(
										"on a compatible chart the Euclidean derivative commutes with scaling",
										func(f *Argument, compatible Fact) {
											linear := f.Have(
												"on the open coordinate image of c the Euclidean d is linear",
												"module_homomorphism(real_ring, "+
													"    vec_form_module⟨M.dim⟩(«chart image»(c), k), "+
													"    vec_form_module⟨M.dim⟩(«chart image»(c), k + 1), "+
													"    vec_exterior_derivative⟨M.dim⟩(«chart image»(c), k))",
												By(compatible, smooth_manifold.CompatibleChartImage.At(M, c), vec_form.ExteriorDerivativeLinear))
											homogeneous := f.Have(
												"d(s · u(c)) = s · du(c) in the Euclidean form modules",
												"vec_exterior_derivative⟨M.dim⟩(«chart image»(c), "+
													"    k, "+
													"    vec_form_module⟨M.dim⟩(«chart image»(c), k).smul(s, u(c))) = "+
													"vec_form_module⟨M.dim⟩(«chart image»(c), k + 1).smul(s, "+
													"    vec_exterior_derivative⟨M.dim⟩(«chart image»(c), k, u(c)))",
												By(
													compatible,
													inCarrier,
													form,
													FormComponent.At(M, k, u, c),
													vec_form.FormModuleOperations,
													module_homomorphism.HomSmul.Read(linear)))
											f.Show(
												"on c, d is the Euclidean derivative, and the module scaling is pointwise",
												Simp(Fwd(ExteriorDerivativeDef)),
												By(f.Simplified(homogeneous, Fwd(vec_form.FormModuleOperations))))
										})
									e.Otherwise(
										"on any other chart both derivatives are zero, and s · 0 = 0",
										Simp(Fwd(ExteriorDerivativeDef), Fwd(real_ring.MulRightZero)),
										Refl())
								}))
						})),
				))
		}),
})}

// ExteriorDerivativeAdd — the exterior derivative of a sum of two k-forms
// is the sum of their exterior derivatives: d is a module homomorphism of
// the k-forms into the (k + 1)-forms, so it carries the module sum to the
// module sum, and the module sums are the pointwise sums.
var ExteriorDerivativeAdd = exteriorDerivativeAddThm{family.Add(registry.ProofEntry{
	Name: "ExteriorDerivativeAdd",
	Key:  "prop_5c117959af3262ee",
	Build: family.Theorem(Statement{
		Binders: "∀M:manifold_ops(A). " +
			"∀k:num. " +
			"∀α β:(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real).",
		Hypotheses: []string{
			"manifold_form_on(M, k, α)",
			"manifold_form_on(M, k, β)",
		},
		Conclusion: "manifold_exterior_derivative(M, " +
			"    k, " +
			"    λc:prod(set(A), A → num → real). λy:(num → real). λP:(num → num → real). " +
			"        α(c, y, P) + β(c, y, P)) = " +
			"(λc:prod(set(A), A → num → real). λy:(num → real). λP:(num → num → real). " +
			"    manifold_exterior_derivative(M, k, α, c, y, P) + " +
			"    manifold_exterior_derivative(M, k, β, c, y, P))",
	},
		func(
			a *Argument,
			M *Expr[smooth_manifold.ManifoldOps[A]],
			k *Expr[Nat],
			α, β *Expr[Fun3[Prod[Set[A], Fun2[A, Nat, Real]], Fun[Nat, Real], Fun2[Nat, Nat, Real], Real]],
			αForm, βForm Fact,
		) {
			linear := a.Have(
				"d is linear in degree k",
				"module_homomorphism(real_ring, "+
					"    manifold_form_module(M, k), "+
					"    manifold_form_module(M, k + 1), "+
					"    manifold_exterior_derivative(M, k))",
				By(αForm, FormManifold.At(M, k, α), ExteriorDerivativeLinear))
			additive := a.Have(
				"d(α + β) = dα + dβ in the modules",
				"manifold_exterior_derivative(M, k, manifold_form_module(M, k).add(α, β)) = "+
					"manifold_form_module(M, k + 1).add(manifold_exterior_derivative(M, k, α), "+
					"    manifold_exterior_derivative(M, k, β))",
				By(αForm, βForm, FormModulePointwise, module_homomorphism.HomAdd.Read(linear)))
			a.Show(
				"the module sums are the pointwise sums",
				By(a.Simplified(additive, Fwd(FormModulePointwise))))
		}),
})}

// ExteriorDerivativeSquareZero — applying the exterior derivative twice
// to a k-form gives the zero family. At a compatible chart both
// derivatives are the Euclidean ones on its coordinate image, where ω is a
// Euclidean k-form, and the Euclidean d² vanishes; at any other chart the
// outer derivative is zero by definition.
var ExteriorDerivativeSquareZero = exteriorDerivativeSquareZeroThm{family.Add(registry.ProofEntry{
	Name: "ExteriorDerivativeSquareZero",
	Key:  "prop_b09a30099f6eef00",
	Build: family.Theorem(Statement{
		Binders: "∀M:manifold_ops(A). " +
			"∀k:num. " +
			"∀ω:(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real).",
		Hypotheses: []string{"manifold_form_on(M, k, ω)"},
		Conclusion: "manifold_exterior_derivative(M, k + 1, manifold_exterior_derivative(M, k, ω)) = " +
			"«zero family»",
	},
		func(
			a *Argument,
			M *Expr[smooth_manifold.ManifoldOps[A]],
			k *Expr[Nat],
			ω *Expr[Fun3[Prod[Set[A], Fun2[A, Nat, Real]], Fun[Nat, Real], Fun2[Nat, Nat, Real], Real]],
			form Fact,
		) {
			a.Show(
				"d²ω vanishes at every chart, point and frame",
				Funext(),
				Derive(func(b *Argument) {
					c := b.FixAs[Prod[Set[A], Fun2[A, Nat, Real]]]("c")
					b.FixAs[Fun[Nat, Real]]("x")
					b.FixAs[Fun2[Nat, Nat, Real]]("P")
					b.Cases(b.Term("compatible_chart(M, c)"))
					b.When(
						"on a compatible chart d² is the Euclidean d² of the k-form ω(c), which vanishes",
						func(e *Argument, compatible Fact) {
							e.Show(
								"both derivatives are the Euclidean ones on c's coordinate image",
								Simp(Fwd(ExteriorDerivativeDef)),
								By(
									Normalized,
									compatible,
									form,
									FormComponent.At(M, k, ω, c),
									vec_form.ExteriorDerivativeSquareZero.At(
										e.TermAs[Nat]("M.dim"),
										k,
										e.TermAs[Set[Fun[Nat, Real]]]("«chart image»(c)"),
										e.TermAs[Fun2[Fun[Nat, Real], Fun2[Nat, Nat, Real], Real]]("ω(c)"))))
						})
					b.Otherwise(
						"on any other chart the outer derivative is zero by definition",
						func(e *Argument, incompatible Fact) {
							e.Show(
								"the definition of d takes its zero branch off the compatible charts",
								By(
									Normalized,
									incompatible,
									ExteriorDerivativeDef.At(
										M,
										e.TermAs[Nat]("k + 1"),
										e.TermAs[Fun3[Prod[Set[A], Fun2[A, Nat, Real]], Fun[Nat, Real], Fun2[Nat, Nat, Real], Real]](
											"manifold_exterior_derivative(M, k, ω)"),
										c)))
						})
				}))
		}),
})}

var ExteriorDerivativeLeibniz = exteriorDerivativeLeibnizThm{family.Add(registry.ProofEntry{
	Name: "ExteriorDerivativeLeibniz",
	Key:  "prop_42187a4c0f697e03",
	Deps: []registry.EntryLike{
		ExteriorDerivativeDef,
		WedgeDef,
		WedgeForm,
		ExteriorDerivativeForm,
		vec_form.ExteriorDerivativeLeibniz,
	},
	Build: family.Card(Statement{
		Binders: "∀M:manifold_ops(A). " +
			"∀p q:num. " +
			"∀α β:(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real).",
		Hypotheses: []string{"manifold_form_on(M, p, α)", "manifold_form_on(M, q, β)"},
		Conclusion: "manifold_exterior_derivative(M, p + q, manifold_form_wedge(M, p, q, α, β)) = " +
			"(λc:prod(set(A), A → num → real). λy:(num → real). λP:(num → num → real). " +
			"    manifold_form_wedge(M, p + 1, q, manifold_exterior_derivative(M, p, α), β, c, y, P) + " +
			"    (-&1)^p * " +
			"    manifold_form_wedge(M, p, q + 1, α, manifold_exterior_derivative(M, q, β), c, y, P))",
	},
		"On each compatible chart apply the Euclidean graded Leibniz rule, whose "+
			"sign is determined by the first factor's degree p. The carrier results "+
			"justify both differentiated factors and products; every expression is zero "+
			"on incompatible charts. Function extensionality assembles the formula."),
})}

// ExteriorDerivativeWedgeClosed — the exterior derivative of β ∧ ω, for a
// closed q-form ω, is dβ ∧ ω: the Leibniz rule gives dβ ∧ ω plus
// (-1)^k β ∧ dω, and β wedged with dω, the zero family, is zero.
var ExteriorDerivativeWedgeClosed = exteriorDerivativeWedgeClosedThm{family.Add(registry.ProofEntry{
	Name: "ExteriorDerivativeWedgeClosed",
	Key:  "prop_e8eca2b0deda6d60",
	Build: family.Theorem(Statement{
		Binders: "∀M:manifold_ops(A). " +
			"∀k q:num. " +
			"∀β ω:(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real).",
		Hypotheses: []string{
			"manifold_form_on(M, k, β)",
			"manifold_form_on(M, q, ω)",
			"manifold_exterior_derivative(M, q, ω) = «zero family»",
		},
		Conclusion: "manifold_exterior_derivative(M, k + q, manifold_form_wedge(M, k, q, β, ω)) = " +
			"manifold_form_wedge(M, k + 1, q, manifold_exterior_derivative(M, k, β), ω)",
	},
		func(
			a *Argument,
			M *Expr[smooth_manifold.ManifoldOps[A]],
			k, q *Expr[Nat],
			β, ω *Expr[Fun3[Prod[Set[A], Fun2[A, Nat, Real]], Fun[Nat, Real], Fun2[Nat, Nat, Real], Real]],
			βForm, ωForm, ωClosed Fact,
		) {
			wedgeZero := a.Have(
				"β wedged with dω is the zero family",
				"manifold_form_wedge(M, k, q + 1, β, manifold_exterior_derivative(M, q, ω)) = «zero family»",
				By(
					// dω = 0 and β ∧ 0 = 0 both end at the zero family, named here as the
					// term the two equations meet at
					DenotedAs("z", a.Term("«zero family»")),
					βForm,
					ωClosed,
					WedgeZeroRight.At(M, k, a.TermAs[Nat]("q + 1"), β)))
			leibniz := a.Have(
				"by the Leibniz rule, with dω = 0 and β ∧ 0 = 0",
				"manifold_exterior_derivative(M, k + q, manifold_form_wedge(M, k, q, β, ω)) = "+
					"(λc:prod(set(A), A → num → real). λy:(num → real). λP:(num → num → real). "+
					"    manifold_form_wedge(M, k + 1, q, manifold_exterior_derivative(M, k, β), ω, c, y, P) + "+
					"    (-&1) ^ k * &0)",
				By(βForm, ωForm, wedgeZero, ExteriorDerivativeLeibniz.At(M, k, q, β, ω)))
			a.Show(
				"(-1)^k · 0 vanishes",
				ByArith(leibniz))
		}),
})}
