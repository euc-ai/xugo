// The Euclidean shuffle product descends through coordinate compatibility
// to the normalized manifold forms: the wedge of a p-form and a q-form is a
// (p + q)-form. Bilinearity, associativity, graded commutativity and the unit
// are stated as cards; additivity in the left factor and vanishing against the
// zero family are read from the bilinearity card.

package differential_form

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/manifold/smooth_manifold"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_form"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_smooth"
	"github.com/euc-ai/xugo/library/registry"
)

// WedgeForm — the wedge of a p-form and a q-form on a manifold is a
// (p + q)-form. On a compatible chart it is the Euclidean wedge of a p-form
// and a q-form, and on any other chart it is zero by definition. On the
// overlap of two compatible charts, restricting the wedge of the c
// components is wedging their restrictions; the two overlap equations make
// those the pullbacks of the d components, and the wedge of two pullbacks
// along the transition, which carries the overlap into d's coordinate image,
// is the pullback of their wedge.
var WedgeForm = wedgeFormThm{family.Add(registry.ProofEntry{
	Name: "WedgeForm",
	Key:  "prop_5b1a762340cf201f",
	Build: family.Theorem(Statement{
		Binders: "∀M:manifold_ops(A). " +
			"∀p q:num. " +
			"∀α β:(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real).",
		Hypotheses: []string{"manifold_form_on(M, p, α)", "manifold_form_on(M, q, β)"},
		Conclusion: "manifold_form_on(M, p + q, manifold_form_wedge(M, p, q, α, β))",
	},
		func(
			a *Argument,
			M *Expr[smooth_manifold.ManifoldOps[A]],
			p, q *Expr[Nat],
			α, β *Expr[Fun3[Prod[Set[A], Fun2[A, Nat, Real]], Fun[Nat, Real], Fun2[Nat, Nat, Real], Real]],
			αForm, βForm Fact,
		) {
			manifold := a.Have(
				"M is a smooth manifold",
				"smooth_manifold_on(M)",
				By(αForm, FormManifold.At(M, p, α)))
			a.Show(
				"α ∧ β meets the four clauses of a (p + q)-form",
				Simp(Fwd(FormOnDef)),
				SplitConjAll(
					Case(
						"M is a smooth manifold",
						By(manifold)),
					Case(
						"on a compatible chart α ∧ β is the Euclidean wedge of a p-form and a q-form, a (p + q)-form",
						Derive(func(b *Argument) {
							c := b.FixAs[Prod[Set[A], Fun2[A, Nat, Real]]]("c")
							compatible := b.Assume()
							b.Show(
								"the Euclidean wedge of forms is a form",
								Simp(Fwd(WedgeDef)),
								By(
									compatible,
									αForm,
									βForm,
									FormComponent.At(M, p, α, c),
									FormComponent.At(M, q, β, c),
									vec_form.WedgeForm))
						})),
					Case(
						"on any other chart α ∧ β is zero by definition",
						Derive(func(b *Argument) {
							c := b.FixAs[Prod[Set[A], Fun2[A, Nat, Real]]]("c")
							incompatible := b.Assume()
							b.Show(
								"the definition of the wedge takes its zero branch off the compatible charts",
								By(Normalized, incompatible, WedgeDef.At(M, p, q, α, β, c)))
						})),
					Case(
						"on the overlap of two compatible charts the restricted "+
							"c component of α ∧ β is the pullback of its d component",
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
							maps := b.Conjuncts(
								b.Unfolded(transition[2], vec_smooth.DiffeomorphicMapDef),
								"the transition is smooth on the overlap",
								"the transition carries the overlap into the reverse overlap",
								"the transition has a smooth inverse")[1]
							reverseInside := b.Have(
								"the reverse overlap lies in d's coordinate image",
								"«overlap»(d, c) ⊆ «chart image»(d)",
								By(set_order.InterSubset, set_image.ImageSubset))
							into := b.Have(
								"the transition carries the overlap into d's coordinate image",
								"∀x:(num → real). x ∈ «overlap»(c, d) ⇒ «transition»(c, d)(x) ∈ «chart image»(d)",
								BySets(maps, reverseInside))
							b.Show(
								"restricted to the overlap, the wedge of the c components "+
									"is the pullback of the wedge of the d components",
								Simp(Fwd(WedgeDef)),
								CalcEq(
									Leg(
										b.Term("vec_form_wedge⟨M.dim⟩(«overlap»(c, d), "+
											"    p, "+
											"    q, "+
											"    normalize_on(«overlap»(c, d), λP:(num → num → real). &0, α(c)), "+
											"    normalize_on(«overlap»(c, d), λP:(num → num → real). &0, β(c)))"),
										"the overlap lies in c's coordinate image, so restricting the wedge is wedging the restrictions",
										By(set_order.InterSubset, set_image.ImageSubset, vec_form.WedgeRestrict)),
									Leg(
										b.Term("vec_form_wedge⟨M.dim⟩(«overlap»(c, d), "+
											"    p, "+
											"    q, "+
											"    vec_form_pullback⟨M.dim, M.dim⟩(«overlap»(c, d), p, «transition»(c, d), α(d)), "+
											"    vec_form_pullback⟨M.dim, M.dim⟩(«overlap»(c, d), q, «transition»(c, d), β(d)))"),
										"on the overlap the c components of α and β are the pullbacks of their d components",
										By(
											cCompatible,
											dCompatible,
											αForm,
											βForm,
											FormOverlap.At(M, p, α, c, d),
											FormOverlap.At(M, q, β, c, d))),
									FinalLeg(
										"the wedge commutes with pullback along the transition into d's coordinate image",
										By(
											into,
											dCompatible,
											αForm,
											βForm,
											FormComponent.At(M, p, α, d),
											FormComponent.At(M, q, β, d),
											vec_form.PullbackWedge)),
								))
						})),
				))
		}),
})}

var WedgeBilinear = wedgeBilinearThm{family.Add(registry.ProofEntry{
	Name: "WedgeBilinear",
	Key:  "prop_e461cc60294387af",
	Deps: []registry.EntryLike{WedgeForm, FormModule, WedgeDef, vec_form.WedgeBilinear},
	Build: family.Card(Statement{
		Binders: "∀M:smooth_manifold_on(A). ∀p q:num.",
		Conclusion: "bilinear_map(real_ring, " +
			"    manifold_form_module(M, p), " +
			"    manifold_form_module(M, q), " +
			"    manifold_form_module(M, p + q), " +
			"    manifold_form_wedge(M, p, q))",
	},
		"Apply Euclidean wedge bilinearity on each compatible chart and use zero "+
			"on all other charts. The module operations are pointwise and independent "+
			"of degree; WedgeForm provides preservation of the degree carriers."),
})}

// WedgeAddLeft — the wedge of a sum of two p-forms with a q-form is the
// sum of their wedges with it: the wedge is bilinear on the form modules,
// so wedging with the q-form on the right is linear, hence additive, and
// the module sums are the pointwise sums.
var WedgeAddLeft = wedgeAddLeftThm{family.Add(registry.ProofEntry{
	Name: "WedgeAddLeft",
	Key:  "prop_38594a91ad0e682f",
	Build: family.Theorem(Statement{
		Binders: "∀M:manifold_ops(A). " +
			"∀p q:num. " +
			"∀φ ψ ω:(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real).",
		Hypotheses: []string{
			"manifold_form_on(M, p, φ)",
			"manifold_form_on(M, p, ψ)",
			"manifold_form_on(M, q, ω)",
		},
		Conclusion: "manifold_form_wedge(M, " +
			"    p, " +
			"    q, " +
			"    λc:prod(set(A), A → num → real). λy:(num → real). λP:(num → num → real). " +
			"        φ(c, y, P) + ψ(c, y, P), " +
			"    ω) = " +
			"(λc:prod(set(A), A → num → real). λy:(num → real). λP:(num → num → real). " +
			"    manifold_form_wedge(M, p, q, φ, ω, c, y, P) + manifold_form_wedge(M, p, q, ψ, ω, c, y, P))",
	},
		func(
			a *Argument,
			M *Expr[smooth_manifold.ManifoldOps[A]],
			p, q *Expr[Nat],
			φ, ψ, ω *Expr[Fun3[Prod[Set[A], Fun2[A, Nat, Real]], Fun[Nat, Real], Fun2[Nat, Nat, Real], Real]],
			φForm, ψForm, ωForm Fact,
		) {
			bilinear := a.Have(
				"the wedge is bilinear",
				"bilinear_map(real_ring, "+
					"    manifold_form_module(M, p), "+
					"    manifold_form_module(M, q), "+
					"    manifold_form_module(M, p + q), "+
					"    manifold_form_wedge(M, p, q))",
				By(φForm, FormManifold.At(M, p, φ), WedgeBilinear))
			wedgeω := a.Have(
				"wedging with ω on the right is linear",
				"module_homomorphism(real_ring, "+
					"    manifold_form_module(M, p), "+
					"    manifold_form_module(M, p + q), "+
					"    λu:(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real). "+
					"        manifold_form_wedge(M, p, q, u, ω))",
				By(bilinear, ωForm, FormModulePointwise, module_homomorphism.BilinearMapDef))
			additive := a.Have(
				"so it is additive",
				"manifold_form_wedge(M, p, q, manifold_form_module(M, p).add(φ, ψ), ω) = "+
					"manifold_form_module(M, p + q).add(manifold_form_wedge(M, p, q, φ, ω), "+
					"    manifold_form_wedge(M, p, q, ψ, ω))",
				By(φForm, ψForm, FormModulePointwise, module_homomorphism.HomAdd.Read(wedgeω)))
			a.Show(
				"the module sums are the pointwise sums",
				By(a.Simplified(additive, Fwd(FormModulePointwise))))
		}),
})}

// WedgeZeroRight — a p-form wedged with the zero family is the zero
// family: wedging with a fixed p-form is linear on the q-forms, since the
// wedge is bilinear, and a linear map keeps zero, the zero of the form
// modules being the zero family.
var WedgeZeroRight = wedgeZeroRightThm{family.Add(registry.ProofEntry{
	Name: "WedgeZeroRight",
	Key:  "prop_2a8b198a456851ba",
	Build: family.Theorem(Statement{
		Binders: "∀M:manifold_ops(A). " +
			"∀p q:num. " +
			"∀α:(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real).",
		Hypotheses: []string{
			"manifold_form_on(M, p, α)",
		},
		Conclusion: "manifold_form_wedge(M, p, q, α, «zero family») = «zero family»",
	},
		func(
			a *Argument,
			M *Expr[smooth_manifold.ManifoldOps[A]],
			p, q *Expr[Nat],
			α *Expr[Fun3[Prod[Set[A], Fun2[A, Nat, Real]], Fun[Nat, Real], Fun2[Nat, Nat, Real], Real]],
			αForm Fact,
		) {
			bilinear := a.Have(
				"the wedge is bilinear",
				"bilinear_map(real_ring, "+
					"    manifold_form_module(M, p), "+
					"    manifold_form_module(M, q), "+
					"    manifold_form_module(M, p + q), "+
					"    manifold_form_wedge(M, p, q))",
				By(αForm, FormManifold.At(M, p, α), WedgeBilinear))
			wedgeα := a.Have(
				"wedging with α is linear",
				"module_homomorphism(real_ring, "+
					"    manifold_form_module(M, q), "+
					"    manifold_form_module(M, p + q), "+
					"    manifold_form_wedge(M, p, q)(α))",
				By(bilinear, αForm, FormModulePointwise, module_homomorphism.BilinearMapDef))
			a.Show(
				"a linear map keeps zero, and the zero of the form modules is the zero family",
				By(module_homomorphism.HomZero.Read(wedgeα), FormModulePointwise))
		}),
})}

var WedgeAssociative = wedgeAssociativeThm{family.Add(registry.ProofEntry{
	Name: "WedgeAssociative",
	Key:  "prop_e44677a53db9c58d",
	Deps: []registry.EntryLike{WedgeForm, WedgeDef, vec_form.WedgeAssociative},
	Build: family.Card(Statement{
		Binders: "∀M:manifold_ops(A). " +
			"∀p q r:num. " +
			"∀α β γ:(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real).",
		Hypotheses: []string{
			"manifold_form_on(M, p, α)",
			"manifold_form_on(M, q, β)",
			"manifold_form_on(M, r, γ)",
		},
		Conclusion: "manifold_form_wedge(M, p + q, r, manifold_form_wedge(M, p, q, α, β), γ) = " +
			"manifold_form_wedge(M, p, q + r, α, manifold_form_wedge(M, q, r, β, γ))",
	},
		"Evaluate at an arbitrary chart. For compatible charts the two sides are the Euclidean "+
			"associative wedge expressions, with their intermediate carriers supplied by WedgeForm; "+
			"for other charts both sides are zero. Extensionality gives equality of families."),
})}

var WedgeGradedCommutative = wedgeGradedCommutativeThm{family.Add(registry.ProofEntry{
	Name: "WedgeGradedCommutative",
	Key:  "prop_2e7435fb3ce81400",
	Deps: []registry.EntryLike{WedgeDef, vec_form.WedgeGradedCommutative},
	Build: family.Card(Statement{
		Binders: "∀M:manifold_ops(A). " +
			"∀p q:num. " +
			"∀α β:(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real).",
		Hypotheses: []string{"manifold_form_on(M, p, α)", "manifold_form_on(M, q, β)"},
		Conclusion: "manifold_form_wedge(M, p, q, α, β) = " +
			"(λc:prod(set(A), A → num → real). λy:(num → real). λP:(num → num → real). " +
			"    (-&1)^(p * q) * manifold_form_wedge(M, q, p, β, α, c, y, P))",
	},
		"On compatible charts use the Euclidean sign (-1)^(pq), coming from interchanging the "+
			"two shuffle blocks. On incompatible charts the guarded products vanish. This yields "+
			"the total function equality, including zero degrees and degrees above the dimension."),
})}

var WedgeUnit = wedgeUnitThm{family.Add(registry.ProofEntry{
	Name: "WedgeUnit",
	Key:  "prop_274ec00849ae7276",
	Deps: []registry.EntryLike{
		UnitDef,
		FormOnDef,
		WedgeDef,
		vec_form.WedgeUnit,
		vec_form.PullbackDef,
	},
	Build: family.Card(Statement{
		Binders: "∀M:manifold_ops(A). " +
			"∀k:num. " +
			"∀ω:(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real).",
		Hypotheses: []string{"manifold_form_on(M, k, ω)"},
		Conclusion: "manifold_form_on(M, 0, manifold_form_unit(M)) ∧ " +
			"manifold_form_wedge(M, 0, k, manifold_form_unit(M), ω) = ω ∧ " +
			"manifold_form_wedge(M, k, 0, ω, manifold_form_unit(M)) = ω",
	},
		"The normalized constant-one coefficient is the Euclidean zero-form unit on each "+
			"coordinate image. Pullback of this zero-form is one on the overlap because transitions "+
			"land in the target image; hence the units are compatible. The two unit laws then hold "+
			"componentwise by the Euclidean WedgeUnit, with zero on incompatible charts."),
})}
