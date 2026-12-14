// The de Rham cochain complex, its cocycle/coboundary bridge to closed and exact forms,
// adding exact forms to classes, and vanishing above the manifold dimension.

package de_rham

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/chain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/cochain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/manifold/differential_form"
	"github.com/euc-ai/xugo/library/proofs/manifold/smooth_manifold"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_monus"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// Complex — manifold forms and exterior differentiation form a cochain
// complex. Its degree modules are the form modules, and the exterior
// derivative is linear and squares to zero.
var Complex = complexThm{family.Add(registry.ProofEntry{
	Name: "Complex",
	Key:  "prop_9e00a884a9c0627d",
	Build: family.Theorem(Statement{
		Binders:    "∀M:smooth_manifold_on(A).",
		Conclusion: "cochain_complex(real_ring, de_rham_complex(M))",
	}, func(a *Argument, smooth Fact) {
		type chart = Prod[Set[A], Fun2[A, Nat, Real]]
		type form = Fun3[chart, Fun[Nat, Real], Fun2[Nat, Nat, Real], Real]
		M := a.TermAs[smooth_manifold.ManifoldOps[A]]("M")
		degrees := a.Have(
			"in each degree the de Rham complex holds the module of forms",
			"∀k:num. complex_module(de_rham_complex(M), k) = manifold_form_module(M, k)",
			Simp(
				Fwd(differential_form.FormModulePointwise),
				Fwd(ComplexDef),
				Fwd(module_record.ModuleOpsData.Ext),
				Fwd(chain_complex.ComplexModuleDef)),
			Basic())
		exterior := a.Have(
			"the differential in each degree is exterior differentiation",
			"∀k:num. de_rham_complex(M).d(k) = manifold_exterior_derivative(M, k)",
			Simp(Fwd(ComplexDef), Fwd(chain_complex.ComplexDifferentialDef)),
			Basic())
		a.Show(
			"the form modules and exterior derivative satisfy the cochain complex laws",
			Unfold(cochain_complex.CochainComplex),
			SplitConjAll(
				Case(
					"each degree is a real module",
					a.ForEach(func(k *Expr[Nat]) Action {
						return By(Normalized, smooth, degrees.At(k), differential_form.FormModule.At(M, k))
					})),
				Case(
					"the exterior derivative is linear into the next degree",
					Derive(func(b *Argument) {
						k := b.FixAs[Nat]("k")
						next := b.TermAs[Nat]("k + 1")
						b.Show(
							"linearity between the two form modules",
							By(
								Normalized,
								smooth,
								degrees.At(k),
								degrees.At(next),
								exterior.At(k),
								differential_form.ExteriorDerivativeLinear.At(M, k)))
					})),
				Case(
					"two successive exterior derivatives vanish",
					Derive(func(b *Argument) {
						k := b.FixAs[Nat]("k")
						ω := b.FixAs[form]("ω")
						inDegree := b.Assume()
						b.Show(
							"the packed differential applies the square-zero law to k-forms",
							By(inDegree, differential_form.ExteriorDerivativeSquareZero.At(M, k, ω)))
					}))))
	}),
})}

// DeRhamComplexChartInvariant — two smooth manifolds of one dimension with
// the same compatible charts have the same forms in every degree and the same
// de Rham complex: a form, its exterior derivative and the operations of the
// complex read a manifold only through its dimension and its compatible charts.
var DeRhamComplexChartInvariant = deRhamComplexChartInvariantThm{family.Add(registry.ProofEntry{
	Name: "DeRhamComplexChartInvariant",
	Key:  "prop_412e23c98c39f459",
	Build: family.Theorem(Statement{
		Binders: "∀M N:manifold_ops(A).",
		Hypotheses: []string{
			"smooth_manifold_on(M)",
			"smooth_manifold_on(N)",
			"N.dim = M.dim",
			"∀c:prod(set(A), A → num → real). compatible_chart(N, c) ⇔ compatible_chart(M, c)",
		},
		Conclusion: "(∀k:num. " +
			"∀ω:(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real). " +
			"    manifold_form_on(N, k, ω) ⇔ manifold_form_on(M, k, ω)) ∧ " +
			"de_rham_complex(N) = de_rham_complex(M)",
	}, func(
		a *Argument,
		M, N *Expr[smooth_manifold.ManifoldOps[A]],
		mSmooth, nSmooth, sameDim, sameCharts Fact,
	) {
		charts := a.Have(
			"N and M have one compatibility predicate",
			"compatible_chart(N) = compatible_chart(M)",
			By(sameCharts))
		a.Show(
			"a form and the exterior derivative read only the dimension and the compatible charts",
			SplitConjAll(
				Case(
					"so the two manifolds have the same forms",
					Simp(Fwd(differential_form.FormOnDef)),
					charts.Rw(),
					sameDim.Rw(),
					By(mSmooth, nSmooth)),
				Case(
					"and one packed de Rham complex",
					Simp(
						Fwd(ComplexDef),
						Fwd(differential_form.ExteriorDerivativeDef),
						Fwd(differential_form.FormOnDef)),
					charts.Rw(),
					sameDim.Rw(),
					By(mSmooth, nSmooth))))
	}),
})}

// CocycleClosedForm — the degree-k cocycles of the de Rham complex are exactly
// the closed k-forms. The complex is packed with the k-forms as its degree-k
// terms, the exterior derivative as its differential and the zero family as its
// zero, so the cocycle set, read at ω, is the two conditions.
var CocycleClosedForm = cocycleClosedFormThm{family.Add(registry.ProofEntry{
	Name: "CocycleClosedForm",
	Key:  "prop_e7dc607bd560b3f",
	Build: family.Theorem("∀M:manifold_ops(A). "+
		"∀k:num. "+
		"∀ω:(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real). "+
		"    ω ∈ cocycles(de_rham_complex(M), k) ⇔ "+
		"    manifold_form_on(M, k, ω) ∧ manifold_exterior_derivative(M, k, ω) = «zero family»",
		func(a *Argument,
			M *Expr[smooth_manifold.ManifoldOps[A]],
			k *Expr[Nat],
			ω *Expr[Fun3[Prod[Set[A], Fun2[A, Nat, Real]], Fun[Nat, Real], Fun2[Nat, Nat, Real], Real]],
		) {
			a.Show(
				"the cocycle set of the packed complex, read at ω",
				Simp(Fwd(ComplexDef), Fwd(cochain_complex.CocyclesDef)),
				SetTacMembership())
		}),
})}

// DeRhamCocyclesCoboundaries — the cocycles are closed forms. The only
// degree-zero coboundary is zero, and in successor degree the coboundaries
// are the exterior derivatives of forms in the preceding degree.
var DeRhamCocyclesCoboundaries = deRhamCocyclesCoboundariesThm{family.Add(registry.ProofEntry{
	Name: "DeRhamCocyclesCoboundaries",
	Key:  "prop_957553551330ceb8",
	Reading: "Bridge between generic cochain complexes and differential forms: cocycles are " +
		"closed k-forms, degree-zero coboundaries are the singleton zero family, and successor-degree " +
		"coboundaries are exact forms dη. Together with Complex and PullbackCochain, all cohomology " +
		"module, class and pullback laws read directly from cochain_complex.",
	Build: family.Theorem(Statement{
		Binders: "∀M:manifold_ops(A). ∀k:num.",
		Conclusion: "cocycles(de_rham_complex(M), k) = " +
			"{ω:(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real) | " +
			"    manifold_form_on(M, k, ω) ∧ manifold_exterior_derivative(M, k, ω) = «zero family»} ∧ " +
			"coboundaries(de_rham_complex(M), 0) = {«zero family»} ∧ " +
			"coboundaries(de_rham_complex(M), k + 1) = " +
			"{ω:(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real) | " +
			"    ∃η:(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real). " +
			"        manifold_form_on(M, k, η) ∧ ω = manifold_exterior_derivative(M, k, η)}",
	}, func(a *Argument, M *Expr[smooth_manifold.ManifoldOps[A]], k *Expr[Nat]) {
		type form = Fun3[Prod[Set[A], Fun2[A, Nat, Real]], Fun[Nat, Real], Fun2[Nat, Nat, Real], Real]

		a.Do(SplitConjAll(
			Case(
				"the cocycles are the closed k-forms",
				Simp(Fwd(set_basic.Extension)),
				Derive(func(b *Argument) {
					ω := b.FixAs[form]("ω")
					b.Show(
						"membership is the closed-form condition",
						BySets(CocycleClosedForm.At(M, k, ω)))
				})),
			Case(
				"degree-zero coboundaries consist of the zero family",
				Simp(Fwd(cochain_complex.CoboundariesDef), Fwd(ComplexDef)),
				Basic()),
			Case(
				"successor-degree coboundaries are exact forms",
				Derive(func(b *Argument) {
					// The conditional tests 0 = k + 1, the orientation of normalized AddEqZero.
					exteriorImage := b.Have(
						"successor coboundaries are the image of exterior differentiation on k-forms",
						"coboundaries(de_rham_complex(M), k + 1) = "+
							"image(manifold_exterior_derivative(M, k), "+
							"    {η:(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real) | "+
							"        manifold_form_on(M, k, η)})",
						Simp(
							Fwd(cochain_complex.CoboundariesDef),
							Fwd(MakeFact(b.Ctx().DepNormalized(nat_arith.AddEqZero))),
							Fwd(nat_arith.OneNotZero),
							Fwd(nat_monus.AddSubCancel),
							Fwd(ComplexDef)),
						Basic())
					b.Show(
						"membership in the image is existence of a k-form primitive",
						Simp(Fwd(set_basic.Extension)),
						Simp(Fwd(exteriorImage), Fwd(set_basic.InImage)),
						SetTacMembership())
				}))))
	}),
})}

// ClassAddExact — adding an exact form dθ to a closed (k + 1)-form α does
// not change its de Rham class: α is a (k + 1)-cocycle, dθ is a
// (k + 1)-coboundary, and adding a coboundary to a cocycle keeps its coset.
var ClassAddExact = classAddExactThm{family.Add(registry.ProofEntry{
	Name: "ClassAddExact",
	Key:  "prop_8e9c0b85b5916b36",
	Build: family.Theorem(Statement{
		Binders: "∀M:manifold_ops(A). " +
			"∀k:num. " +
			"∀α θ:(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real).",
		Hypotheses: []string{
			"manifold_form_on(M, k + 1, α)",
			"manifold_exterior_derivative(M, k + 1, α) = «zero family»",
			"manifold_form_on(M, k, θ)",
		},
		Conclusion: "de_rham_class(M, " +
			"    k + 1, " +
			"    λc:prod(set(A), A → num → real). λy:(num → real). λP:(num → num → real). " +
			"        α(c, y, P) + manifold_exterior_derivative(M, k, θ, c, y, P)) = " +
			"de_rham_class(M, k + 1, α)",
	},
		func(
			a *Argument,
			M *Expr[smooth_manifold.ManifoldOps[A]],
			k *Expr[Nat],
			α, θ *Expr[Fun3[Prod[Set[A], Fun2[A, Nat, Real]], Fun[Nat, Real], Fun2[Nat, Nat, Real], Real]],
			αForm, αClosed, θForm Fact,
		) {
			complexM := a.Have(
				"the de Rham complex of M is a cochain complex",
				"cochain_complex(real_ring, de_rham_complex(M))",
				By(αForm, differential_form.FormOnDef, Complex))
			αCocycle := a.Have(
				"α is a (k + 1)-cocycle",
				"α ∈ cocycles(de_rham_complex(M), k + 1)",
				By(αForm, αClosed, CocycleClosedForm))
			dθCoboundary := a.Have(
				"dθ is a (k + 1)-coboundary",
				"manifold_exterior_derivative(M, k, θ) ∈ coboundaries(de_rham_complex(M), k + 1)",
				By(θForm, ComplexDef, cochain_complex.CoboundariesSucc.Read(complexM).At(k), set_basic.InImage))
			cosetEq := a.Have(
				"adding a coboundary to a cocycle keeps its coset",
				"left_coset(de_rham_complex(M).add, "+
					"    de_rham_complex(M).add(α, manifold_exterior_derivative(M, k, θ)), "+
					"    coboundaries(de_rham_complex(M), k + 1)) = "+
					"left_coset(de_rham_complex(M).add, α, coboundaries(de_rham_complex(M), k + 1))",
				By(
					αCocycle,
					dθCoboundary,
					cochain_complex.CohomologyClassEq.Read(complexM).At(a.TermAs[Nat]("k + 1"))))
			a.Show(
				"unfolding the class and complex addition gives the pointwise sum",
				Simp(Fwd(ClassDef), Fwd(ComplexDef)),
				By(a.Simplified(cosetEq, Fwd(ComplexDef))))
		}),
})}

// CohomologyAboveDimension — above the manifold dimension, every cocycle is
// zero, so the zero class is the only element of de Rham cohomology.
var CohomologyAboveDimension = cohomologyAboveDimensionThm{family.Add(registry.ProofEntry{
	Name:    "CohomologyAboveDimension",
	Key:     "prop_a0e1350510ac97d3",
	Reading: "The carrier statement applies also to empty and zero-dimensional manifolds.",
	Build: family.Theorem(Statement{
		Binders:    "∀M:smooth_manifold_on(A). ∀k:num.",
		Hypotheses: []string{"M.dim < k"},
		Conclusion: "de_rham_cohomology_module(M, k).carrier = {de_rham_cohomology_module(M, k).zero}",
	}, func(a *Argument, smooth Fact, k *Expr[Nat], above Fact) {
		type chart = Prod[Set[A], Fun2[A, Nat, Real]]
		type form = Fun3[chart, Fun[Nat, Real], Fun2[Nat, Nat, Real], Real]
		M := a.TermAs[smooth_manifold.ManifoldOps[A]]("M")
		complex := a.Have(
			"the de Rham complex is a cochain complex",
			"cochain_complex(real_ring, de_rham_complex(M))",
			By(smooth, Complex))
		a.Do(Simp(Fwd(CohomologyModuleDef), Fwd(cochain_complex.CohomologyClassCarrier)))
		vanishing := a.Have(
			"every cocycle in this degree vanishes",
			Statement{
				Binders:    "∀ω:(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real).",
				Hypotheses: []string{"ω ∈ cocycles(de_rham_complex(M), k)"},
				Conclusion: "ω = de_rham_complex(M).zero",
			},
			Derive(func(b *Argument) {
				ω := b.FixAs[form]("ω")
				cocycle := b.Assume()
				b.Show(
					"the cocycle is a form above the manifold dimension",
					Simp(Fwd(ComplexDef), Fwd(chain_complex.ComplexZeroDef)),
					By(above, cocycle, CocycleClosedForm.At(M, k, ω), differential_form.FormAboveDimension.At(M, k, ω)))
			}))
		zeroClass := cochain_complex.CohomologyZeroClass.Read(complex).At(k)
		a.Show(
			"the class of the zero cocycle is the only class",
			Simp(Fwd(set_basic.Extension)),
			Derive(func(b *Argument) {
				x := b.FixAs[Set[form]]("x")
				b.Iff()
				b.Forward(
					"every class has a representative that vanishes",
					func(c *Argument, member Fact) {
						ω, representative := c.ObtainAs[form](
							"the class is the coset of a cocycle",
							"∃ω:(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real). "+
								"    x = left_coset(de_rham_complex(M).add, ω, coboundaries(de_rham_complex(M), k)) ∧ "+
								"    ω ∈ cocycles(de_rham_complex(M), k)",
							By(member, cochain_complex.InCohomology.Read(complex).At(k, x)))
						c.Show(
							"the coset is the zero class",
							BySets(representative, vanishing.At(ω), zeroClass))
					})
				b.Backward(
					"the coset of zero belongs to cohomology",
					func(c *Argument, member Fact) {
						c.Show(
							"the zero class is in the carrier",
							BySets(member, zeroClass))
					})
			}))
	}),
})}
