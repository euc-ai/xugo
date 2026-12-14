// The degree carriers are modules: the k-forms are closed under linear
// combinations, and their module operations are the pointwise ones.

package differential_form

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/function_module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/submodule"
	"github.com/euc-ai/xugo/library/proofs/manifold/smooth_manifold"
	"github.com/euc-ai/xugo/library/proofs/real/real_ring"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_form"
	"github.com/euc-ai/xugo/library/registry"
)

// ZeroFamilyForm — the zero family is a k-form on every smooth manifold: at
// a compatible chart it is the zero of the Euclidean k-forms on the chart's
// image, at any other chart the zero form, and normalizing or pulling back
// the zero form gives zero.
var ZeroFamilyForm = zeroFamilyFormThm{family.Add(registry.ProofEntry{
	Name: "ZeroFamilyForm",
	Key:  "prop_92af1039bcf7e617",
	Build: family.Theorem(Statement{
		Binders:    "∀M:smooth_manifold_on(A). ∀k:num.",
		Conclusion: "manifold_form_on(M, k, «zero family»)",
	}, func(arg *Argument, manifold Fact, k *Expr[Nat]) {
		M := arg.TermAs[smooth_manifold.ManifoldOps[A]]("M")
		arg.Show(
			"the zero family is a k-form",
			Simp(Fwd(FormOnDef)),
			SplitConjAll(
				Case(
					"M is a smooth manifold",
					By(manifold)),
				Case(
					"on a compatible chart it is the zero of the Euclidean k-forms on the chart's image",
					Derive(func(b *Argument) {
						c := b.FixAs[Prod[Set[A], Fun2[A, Nat, Real]]]("c")
						compatible := b.Assume()
						euclidean := b.Have(
							"the k-forms on the open image of c are a real module",
							"module_on(real_ring, vec_form_module⟨M.dim⟩(«chart image»(c), k))",
							By(compatible, smooth_manifold.CompatibleChartImage.At(M, c), vec_form.FormModule))
						b.Show(
							"its zero is the zero form",
							By(group.OneIn.Read(module.AddGroupOn.Read(euclidean)), vec_form.FormModuleOperations))
					})),
				Case(
					"on any other chart it is the zero form",
					Basic()),
				Case(
					"normalizing the zero form and pulling it back both give zero",
					Funext(),
					Simp(Fwd(functions.NormalizeOnDef), Fwd(vec_form.PullbackDef)),
					Basic())))
	}),
})}

// FormModule — the k-forms on a smooth manifold are a real module under the
// pointwise operations: they hold the zero family and are closed under
// a·α + β, so they cut a submodule out of the module of functions of a
// chart into functions of a point into functions of a frame into ℝ.
var FormModule = formModuleThm{family.Add(registry.ProofEntry{
	Name: "FormModule",
	Key:  "prop_255089caa4963f75",
	Build: family.Theorem(Statement{
		Binders:    "∀M:smooth_manifold_on(A). ∀k:num.",
		Conclusion: "module_on(real_ring, manifold_form_module(M, k))",
		Abbrev: Abbrev{
			{Name: "functions", Text: "function_module(function_module( " +
				"        function_module(regular_module(real_ring), 𝕌⟨A:num → num → real⟩), 𝕌⟨A:num → real⟩), " +
				"    𝕌⟨A:prod(set(A), A → num → real)⟩)"},
			{Name: "forms", Text: "{ω:( " +
				"        prod(set(A), A → num → real) → (num → real) → (num → num → real) → real) | " +
				"    manifold_form_on(M, k, ω)}"},
		},
	}, func(arg *Argument, manifold Fact, k *Expr[Nat]) {
		M := arg.TermAs[smooth_manifold.ManifoldOps[A]]("M")
		ambient := arg.Have(
			"ℝ, the frames into it, the points into those and the charts into those are real modules",
			"module_on(real_ring, «functions»)",
			By(module.RegularModuleOn.Read(real_ring.CommRingOn), function_module.FunModuleOn))
		pointwise := arg.Conjuncts(
			arg.Have(
				"the zero, sum and scaling of the module of functions are the pointwise ones",
				"«functions».zero = «zero family» ∧ "+
					"(∀α β:(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real). "+
					"    «functions».add(α, β) = "+
					"    (λc:prod(set(A), A → num → real). λy:(num → real). λP:(num → num → real). "+
					"        α(c, y, P) + β(c, y, P))) ∧ "+
					"(∀a:real. ∀α:(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real). "+
					"    «functions».smul(a, α) = "+
					"    (λc:prod(set(A), A → num → real). λy:(num → real). λP:(num → num → real). a * α(c, y, P)))",
				By(FormModuleDef, module_record.RestrictModuleDef, FormModulePointwise)),
			"the zero is the zero family",
			"sums are pointwise",
			"multiples are pointwise")
		zeroForm := arg.Have(
			"the zero family is a k-form",
			"manifold_form_on(M, k, «zero family»)",
			By(manifold, At(ZeroFamilyForm, M, k)))
		closed := arg.Have(
			"the k-forms are a submodule of it",
			"submodule(real_ring, «functions», «forms»)",
			Derive(func(b *Argument) {
				within := b.Have(
					"every function of a chart into functions of a point into functions of a frame is a vector of it",
					"«forms» ⊆ «functions».carrier",
					Simp(
						Fwd(function_module.FunctionModuleDef),
						Fwd(function_module.FunModuleDef),
						Fwd(module_record.RegularModuleDef),
						Fwd(real_ring.RealRingDef)),
					BySets())
				hasZero := b.Have(
					"the k-forms hold its zero",
					"«functions».zero ∈ «forms»",
					By(Normalized, pointwise[0], zeroForm))
				sums := b.Have(
					"the k-forms are closed under its sum",
					Statement{
						Binders:    "∀u v:(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real).",
						Hypotheses: []string{"u ∈ «forms»", "v ∈ «forms»"},
						Conclusion: "«functions».add(u, v) ∈ «forms»",
					},
					Derive(func(c *Argument) {
						u := c.FixAs[Fun3[Prod[Set[A], Fun2[A, Nat, Real]], Fun[Nat, Real], Fun2[Nat, Nat, Real], Real]](
							"u")
						v := c.FixAs[Fun3[Prod[Set[A], Fun2[A, Nat, Real]], Fun[Nat, Real], Fun2[Nat, Nat, Real], Real]](
							"v")
						both := c.Assume()
						c.Show(
							"u + v is the pointwise sum of two k-forms, a k-form",
							By(both, pointwise[1].At(u, v), FormAdd.At(M, k, u, v)))
					}))
				scaled := b.Have(
					"the k-forms are closed under its scaling",
					Statement{
						Binders: "∀t:real. " +
							"∀u:(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real).",
						Hypotheses: []string{"t ∈ real_ring.carrier", "u ∈ «forms»"},
						Conclusion: "«functions».smul(t, u) ∈ «forms»",
					},
					Derive(func(c *Argument) {
						t := c.FixAs[Real]("t")
						u := c.FixAs[Fun3[Prod[Set[A], Fun2[A, Nat, Real]], Fun[Nat, Real], Fun2[Nat, Nat, Real], Real]](
							"u")
						given := c.Assume()
						c.Show(
							"t·u is the combination t·u + 0",
							ByArith(
								given,
								zeroForm,
								pointwise[2].At(t, u),
								FormCombination.At(
									M,
									k,
									u,
									c.TermAs[Fun3[Prod[Set[A], Fun2[A, Nat, Real]], Fun[Nat, Real], Fun2[Nat, Nat, Real], Real]](
										"«zero family»"),
									t)))
					}))
				b.Show(
					"a set of vectors holding the zero and closed under sums and scaling is a submodule",
					By(
						within,
						hasZero,
						sums,
						scaled,
						submodule.SubmoduleCriterion.Read(ambient).At(
							b.TermAs[Set[Fun3[Prod[Set[A], Fun2[A, Nat, Real]], Fun[Nat, Real], Fun2[Nat, Nat, Real], Real]]](
								"«forms»"))))
			}))
		arg.Show(
			"a submodule is a module under the restricted operations",
			Simp(Fwd(FormModuleDef)),
			By(
				closed,
				submodule.SubmoduleModuleOn.Read(ambient).At(
					arg.TermAs[Set[Fun3[Prod[Set[A], Fun2[A, Nat, Real]], Fun[Nat, Real], Fun2[Nat, Nat, Real], Real]]](
						"«forms»"))))
	}),
})}

// FormCombination — a linear combination a·α + β of two k-forms on a
// manifold is a k-form: on each compatible chart it is the same combination
// of two Euclidean k-forms, on every other chart it is a·0 + 0 = 0, and
// since normalizing and pulling back read a coordinate form at one point
// only, the overlap equations of α and β combine into its own.
var FormCombination = formCombinationThm{family.Add(registry.ProofEntry{
	Name: "FormCombination",
	Key:  "prop_eb8c3073d2d0fb8c",
	Build: family.Theorem(Statement{
		Binders: "∀M:manifold_ops(A). " +
			"∀k:num. " +
			"∀α β:(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real). " +
			"∀a:real.",
		Hypotheses: []string{
			"manifold_form_on(M, k, α)",
			"manifold_form_on(M, k, β)",
		},
		Conclusion: "manifold_form_on(M, " +
			"    k, " +
			"    λc:prod(set(A), A → num → real). λy:(num → real). λP:(num → num → real). " +
			"        a * α(c, y, P) + β(c, y, P))",
	}, func(
		arg *Argument,
		M *Expr[smooth_manifold.ManifoldOps[A]],
		k *Expr[Nat],
		α, β *Expr[Fun3[Prod[Set[A], Fun2[A, Nat, Real]], Fun[Nat, Real], Fun2[Nat, Nat, Real], Real]],
		a *Expr[Real],
		formA, formB Fact,
	) {
		partsA := arg.Conjuncts(
			arg.Unfolded(formA, FormOnDef),
			"M is a smooth manifold",
			"on each compatible chart α is a Euclidean k-form",
			"on every other chart α is zero",
			"α's coordinate forms agree across overlaps")
		partsB := arg.Conjuncts(
			arg.Unfolded(formB, FormOnDef),
			"M is a smooth manifold",
			"on each compatible chart β is a Euclidean k-form",
			"on every other chart β is zero",
			"β's coordinate forms agree across overlaps")
		arg.Do(Simp(Fwd(FormOnDef)))
		arg.Show(
			"chart by chart, a·α + β is a Euclidean k-form, zero, and compatible across overlaps",
			SplitConjAll(
				Case(
					"M is a smooth manifold",
					By(partsA[0])),
				Case(
					"on a compatible chart it is the combination of two Euclidean k-forms",
					Derive(func(b *Argument) {
						b.FixAs[Prod[Set[A], Fun2[A, Nat, Real]]]("c")
						compatible := b.Assume()
						b.Show(
							"a Euclidean combination a·α(c) + β(c)",
							By(
								compatible,
								partsA[1],
								partsB[1],
								vec_form.FormCombination.At(
									b.TermAs[Nat]("M.dim"),
									k,
									b.TermAs[Set[Fun[Nat, Real]]]("«chart image»(c)"),
									b.TermAs[Fun2[Fun[Nat, Real], Fun2[Nat, Nat, Real], Real]]("α(c)"),
									b.TermAs[Fun2[Fun[Nat, Real], Fun2[Nat, Nat, Real], Real]]("β(c)"),
									a)))
					})),
				Case(
					"on any other chart it is a·0 + 0 = 0",
					Derive(func(b *Argument) {
						b.FixAs[Prod[Set[A], Fun2[A, Nat, Real]]]("c")
						incompatible := b.Assume()
						zeroA := b.Have(
							"α vanishes on c",
							"α(c) = «zero»",
							By(incompatible, partsA[2]))
						zeroB := b.Have(
							"β vanishes on c",
							"β(c) = «zero»",
							By(incompatible, partsB[2]))
						b.Show(
							"at every point and frame",
							Funext(),
							Simp(Fwd(zeroA), Fwd(zeroB)),
							ByArith())
					})),
				Case(
					"across an overlap the coordinate forms combine point by point",
					Derive(func(b *Argument) {
						b.FixAs[Prod[Set[A], Fun2[A, Nat, Real]]]("c")
						b.FixAs[Prod[Set[A], Fun2[A, Nat, Real]]]("d")
						both := b.Assume()
						b.Show(
							"at every point and frame, the normalized form is the pulled-back one",
							Funext(),
							Simp(Fwd(functions.NormalizeOnDef), Fwd(vec_form.PullbackDef)),
							Derive(func(e *Argument) {
								e.FixAs[Fun[Nat, Real]]("y")
								e.FixAs[Fun2[Nat, Nat, Real]]("P")
								agreeA := e.Simplified(
									e.Have(
										"α's overlap equation at y and P",
										"normalize_on(«overlap»(c, d), λQ:(num → num → real). &0, α(c), y, P) = "+
											"vec_form_pullback⟨M.dim, M.dim⟩(«overlap»(c, d), k, «transition»(c, d), α(d), y, P)",
										By(both, partsA[3])),
									Fwd(functions.NormalizeOnDef),
									Fwd(vec_form.PullbackDef))
								agreeB := e.Simplified(
									e.Have(
										"β's overlap equation at y and P",
										"normalize_on(«overlap»(c, d), λQ:(num → num → real). &0, β(c), y, P) = "+
											"vec_form_pullback⟨M.dim, M.dim⟩(«overlap»(c, d), k, «transition»(c, d), β(d), y, P)",
										By(both, partsB[3])),
									Fwd(functions.NormalizeOnDef),
									Fwd(vec_form.PullbackDef))
								e.Cases(e.Term("y ∈ «overlap»(c, d)"))
								e.When(
									"on the overlap the two equations add",
									func(f *Argument, inside Fact) {
										f.Show(
											"a·α + β agrees",
											ByArith(inside, agreeA, agreeB))
									})
								e.Otherwise(
									"off the overlap both sides are zero",
									func(f *Argument, outside Fact) {
										f.Show(
											"0 = 0",
											By(outside))
									})
							}))
					}))))
	}),
})}

// FormModulePointwise — the degree-k module's carrier is the set of k-forms,
// its zero the zero family, and its addition, negation and scaling act on
// the real values chart by chart, point by point and matrix by matrix: the
// module unfolds to the k-forms cut out of three nested function modules
// over the real ring.
var FormModulePointwise = formModulePointwiseThm{family.Add(registry.ProofEntry{
	Name: "FormModulePointwise",
	Key:  "prop_2cc3ea8223aeddf6",
	Reading: "No hypothesis is needed: the operations are those of the " +
		"three nested function modules over the real ring, total on every chart " +
		"family, and the restriction only replaces the carrier by the k-forms.",
	Build: family.Theorem("∀M:manifold_ops(A). "+
		"∀k:num. "+
		"∀a:real. "+
		"∀α β:(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real). "+
		"    manifold_form_module(M, k).carrier = "+
		"    {ω:prod(set(A), A → num → real) → (num → real) → (num → num → real) → real | "+
		"        manifold_form_on(M, k, ω)} ∧ "+
		"    manifold_form_module(M, k).zero = «zero family» ∧ "+
		"    manifold_form_module(M, k).add(α, β) = "+
		"    (λc:prod(set(A), A → num → real). λy:(num → real). λP:(num → num → real). "+
		"        α(c, y, P) + β(c, y, P)) ∧ "+
		"    manifold_form_module(M, k).neg(α) = "+
		"    (λc:prod(set(A), A → num → real). λy:(num → real). λP:(num → num → real). -α(c, y, P)) ∧ "+
		"    manifold_form_module(M, k).smul(a, α) = "+
		"    (λc:prod(set(A), A → num → real). λy:(num → real). λP:(num → num → real). a * α(c, y, P))",
		func(
			arg *Argument,
			M *Expr[smooth_manifold.ManifoldOps[A]],
			k *Expr[Nat],
			a *Expr[Real],
			α, β *Expr[Fun3[Prod[Set[A], Fun2[A, Nat, Real]], Fun[Nat, Real], Fun2[Nat, Nat, Real], Real]],
		) {
			arg.Do(
				Simp(Fwd(FormModuleDef)),
				SplitConjAll(
					Case(
						"the restriction keeps the k-forms as the carrier",
						Refl(),
					),
					Case(
						"the lifted zero is the real zero at every chart, point and matrix",
						Funext(),
						Simp(Fwd(function_module.FunZeroDef)),
						Basic(),
					),
					Case(
						"the lifted addition adds the two values at every chart, point and matrix",
						Funext(),
						Simp(Fwd(function_module.FunAddDef)),
						Basic(),
					),
					Case(
						"the lifted negation negates the value at every chart, point and matrix",
						Funext(),
						Simp(Fwd(function_module.FunNegDef)),
						Basic(),
					),
					Case(
						"the lifted scaling multiplies the value by a at every chart, point and matrix",
						Funext(),
						Simp(Fwd(function_module.FunSmulDef)),
						Basic(),
					),
				),
			)
		}),
})}

// FormAdd — the sum of two k-forms is a k-form: it is the linear
// combination 1·α + β.
var FormAdd = formAddThm{family.Add(registry.ProofEntry{
	Name: "FormAdd",
	Key:  "prop_e8db7e7cafecc3dc",
	Build: family.Theorem(Statement{
		Binders: "∀M:manifold_ops(A). " +
			"∀k:num. " +
			"∀α β:(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real).",
		Hypotheses: []string{
			"manifold_form_on(M, k, α)",
			"manifold_form_on(M, k, β)",
		},
		Conclusion: "manifold_form_on(M, " +
			"    k, " +
			"    λc:prod(set(A), A → num → real). λy:(num → real). λP:(num → num → real). " +
			"        α(c, y, P) + β(c, y, P))",
	},
		func(
			a *Argument,
			M *Expr[smooth_manifold.ManifoldOps[A]],
			k *Expr[Nat],
			α, β *Expr[Fun3[Prod[Set[A], Fun2[A, Nat, Real]], Fun[Nat, Real], Fun2[Nat, Nat, Real], Real]],
			αForm, βForm Fact,
		) {
			a.Show(
				"α + β is the combination 1·α + β",
				ByArith(αForm, βForm, FormCombination.At(M, k, α, β, a.TermAs[Real]("&1"))))
		}),
})}

// FormAboveDimension — a form of degree above the manifold dimension
// vanishes on every chart. Its compatible components vanish as Euclidean
// forms of that degree, and its other components vanish by definition.
var FormAboveDimension = formAboveDimensionThm{family.Add(registry.ProofEntry{
	Name: "FormAboveDimension",
	Key:  "prop_c8abc741aa0379e2",
	Build: family.Theorem(Statement{
		Binders: "∀M:manifold_ops(A). " +
			"∀k:num. " +
			"∀ω:(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real).",
		Hypotheses: []string{"manifold_form_on(M, k, ω)", "M.dim < k"},
		Conclusion: "ω = «zero family»",
	}, func(
		a *Argument,
		M *Expr[smooth_manifold.ManifoldOps[A]],
		k *Expr[Nat],
		ω *Expr[Fun3[Prod[Set[A], Fun2[A, Nat, Real]], Fun[Nat, Real], Fun2[Nat, Nat, Real], Real]],
		form, above Fact,
	) {
		chartwise := a.Have(
			"the form vanishes on every chart",
			"∀c:prod(set(A), A → num → real). ω(c) = «zero»",
			Derive(func(b *Argument) {
				c := b.FixAs[Prod[Set[A], Fun2[A, Nat, Real]]]("c")
				b.Cases(b.TermAs[Bool]("compatible_chart(M, c)"))
				b.When(
					"the Euclidean form on a compatible chart vanishes above the dimension",
					func(d *Argument, compatible Fact) {
						d.Show(
							"the component is the zero Euclidean form",
							By(
								form,
								compatible,
								FormComponent.At(M, k, ω, c),
								above,
								vec_form.FormAboveDimension.At(
									d.TermAs[Nat]("M.dim"),
									k,
									d.TermAs[Set[Fun[Nat, Real]]]("«chart image»(c)"),
									d.TermAs[Fun2[Fun[Nat, Real], Fun2[Nat, Nat, Real], Real]]("ω(c)"))))
					})
				b.Otherwise(
					"the component on an incompatible chart is zero by definition",
					func(d *Argument, incompatible Fact) {
						d.Show(
							"the component vanishes",
							By(form, incompatible, FormVanishesOff.At(M, k, ω, c)))
					})
			}))
		a.Show(
			"the family equals the zero family by extensionality",
			By(chartwise))
	}),
})}
