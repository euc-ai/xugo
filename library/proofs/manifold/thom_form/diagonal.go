package thom_form

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/chain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/cochain_complex"
	"github.com/euc-ai/xugo/library/proofs/manifold/de_rham"
	"github.com/euc-ai/xugo/library/proofs/manifold/de_rham_betti"
	"github.com/euc-ai/xugo/library/proofs/manifold/de_rham_cover"
	"github.com/euc-ai/xugo/library/proofs/manifold/de_rham_kunneth"
	"github.com/euc-ai/xugo/library/proofs/manifold/differential_form"
	"github.com/euc-ai/xugo/library/proofs/manifold/form_integral"
	"github.com/euc-ai/xugo/library/proofs/manifold/manifold_diagonal"
	"github.com/euc-ai/xugo/library/proofs/manifold/manifold_embedding"
	"github.com/euc-ai/xugo/library/proofs/manifold/riemannian"
	"github.com/euc-ai/xugo/library/proofs/manifold/smooth_manifold"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/vector/angular_form"
	"github.com/euc-ai/xugo/library/registry"
)

var DiagonalFormExists = diagonalFormExistsThm{family.Add(registry.ProofEntry{
	Name: "DiagonalFormExists",
	Key:  "prop_cf23405a05a1c348",
	Deps: []registry.EntryLike{
		riemannian.RiemannianMetricExists,
		manifold_embedding.CompactTubularRetraction,
		ThomCompactSupport,
		ThomFiberIntegral,
		manifold_diagonal.DiagonalNeighbourhood,
		manifold_diagonal.DiagonalNeighbourhoodCohomology,
	},
	Reading: "The odd-rank construction uses compact support in the extra vertical coordinate " +
		"and a compact base slice; it does not invoke Poincaré duality or odd Euler vanishing.",
	Build: family.Card(
		Statement{
			Binders:    "∀M:oriented_manifold_on(A).",
			Hypotheses: []string{"compact_in(M.topology, ⋃M.topology)"},
			Conclusion: "∃η:(prod(set(prod(A, A)), prod(A, A) → num → real) → " +
				"        (num → real) → " +
				"        (num → num → real) → " +
				"        real). " +
				"    manifold_diagonal_form(M, η)",
		},
		"Transport a compact vertical Thom form through a tangent-disk diagonal chart and extend "+
			"by zero. Even positive rank uses angular transgression; odd rank is obtained by applying "+
			"the even construction on M×R, restricting to M×{0}, then integrating the extra vertical "+
			"coordinate; rank zero is the normalized characteristic function of the open diagonal. "+
			"The R fiber is not compact, so manifold_fiber_integral's laws do not apply to that last "+
			"integral: it is a compactly supported integral in the R coordinate, taken chartwise."),
})}

var DiagonalEulerForm = diagonalEulerFormThm{family.Add(registry.ProofEntry{
	Name: "DiagonalEulerForm",
	Key:  "prop_ca137431d950444a",
	Deps: []registry.EntryLike{
		manifold_embedding.CompactSmoothEmbedding,
		manifold_embedding.CompactTubularRetraction,
		manifold_diagonal.DiagonalNeighbourhood,
		ThomSupportInEmbeddedDisk,
		angular_form.RadialCutoffExists,
		ThomClosed,
		ThomFiberIntegral,
		ThomZeroSection,
		differential_form.ExtendZeroForm,
		differential_form.ExtendZeroExteriorDerivative,
		manifold_diagonal.DiagonalFiberIntegral,
		manifold_diagonal.DiagonalNeighbourhoodCohomology,
	},
	Build: family.Card(
		Statement{
			Binders: "∀M:oriented_manifold_on(A). " +
				"∀g:(prod(set(A), A → num → real) → (num → real) → num → num → real). " +
				"∀m:num.",
			Hypotheses: []string{
				"riemannian_metric_on(M, g)",
				"M.dim = 2 * m + 2",
				"compact_in(M.topology, ⋃M.topology)",
			},
			Conclusion: "∃η:(prod(set(prod(A, A)), prod(A, A) → num → real) → " +
				"        (num → real) → " +
				"        (num → num → real) → " +
				"        real). " +
				"    manifold_diagonal_form(M, η) ∧ " +
				"    manifold_form_pullback(M, product_manifold(M, M), M.dim, (λx:A. (x, x)), η) = " +
				"    riemannian_euler_form(M, g)",
		},
		"Use CompactTubularRetraction and DiagonalNeighbourhood to obtain a tangent-disk diagonal "+
			"diffeomorphism Φ : D_δ → W, and choose a radial cutoff (angular_form.RadialCutoffExists) "+
			"supported strictly inside D_δ (ThomSupportInEmbeddedDisk). Transport the Thom form U "+
			"through Φ⁻¹, extend by zero to M × M, verify fiber integral 1 via DiagonalFiberIntegral "+
			"and projection agreement on W via DiagonalNeighbourhoodCohomology, and use Δ = Φ ∘ s₀ "+
			"with ThomZeroSection for the Euler pullback."),
})}

// formOn is the phantom of a coordinate family of forms on a manifold whose
// points have type X.
type formOn[X TypePhantom] = Fun3[Prod[Set[X], Fun2[X, Nat, Real]], Fun[Nat, Real], Fun2[Nat, Nat, Real], Real]

// DiagonalReproducing — integrating the second-factor pullback of a closed form
// against a diagonal form over the fiber gives back its de Rham class. On the open
// neighbourhood W of supp η the two pullbacks of α have one class. In degree zero
// they are equal, so π₂*α ∧ η = π₁*α ∧ η; in degree k + 1 their difference is dβ on
// W, and β ∧ η extended by zero is a global γ with π₂*α ∧ η = π₁*α ∧ η + dγ. The
// projection formula and π₊η = 1 return α from π₁*α ∧ η, and π₊ commutes with d.
var DiagonalReproducing = diagonalReproducingThm{family.Add(registry.ProofEntry{
	Name: "DiagonalReproducing",
	Key:  "prop_5156642158ad5b31",
	Build: family.Sections(
		Statement{
			Binders: "∀M:manifold_ops(A). " +
				"∀η:(prod(set(prod(A, A)), prod(A, A) → num → real) → (num → real) → (num → num → real) → real). " +
				"∀p:num. " +
				"∀α:(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real).",
			Hypotheses: []string{
				"manifold_diagonal_form(M, η)",
				"α ∈ cocycles(de_rham_complex(M), p)",
			},
			Conclusion: "de_rham_class(M, p, «π₊»(p, «π₂*α ∧ η»(p))) = de_rham_class(M, p, α)",
			Abbrev: Abbrev{
				{Name: "W manifold", Text: "open_submanifold(product_manifold(M, M), W)"},
				{Name: "π₁*α", Text: "λk:num. manifold_form_pullback(product_manifold(M, M), M, k, fst, α)"},
				{Name: "π₂*α", Text: "λk:num. manifold_form_pullback(product_manifold(M, M), M, k, snd, α)"},
				{Name: "π₁*α on W", Text: "λk:num. manifold_form_pullback(«W manifold», M, k, fst, α)"},
				{Name: "π₂*α on W", Text: "λk:num. manifold_form_pullback(«W manifold», M, k, snd, α)"},
				{Name: "π₁*α ∧ η", Text: "λk:num. " +
					"    manifold_form_wedge(product_manifold(M, M), k, M.dim, «π₁*α»(k), η)"},
				{Name: "π₂*α ∧ η", Text: "λk:num. " +
					"    manifold_form_wedge(product_manifold(M, M), k, M.dim, «π₂*α»(k), η)"},
				{Name: "η on W", Text: "manifold_form_restrict(product_manifold(M, M), W, η)"},
				{Name: "π₊", Text: "λk:num. " +
					"λω:(prod(set(prod(A, A)), prod(A, A) → num → real) → (num → real) → (num → num → real) → real). " +
					"    manifold_fiber_integral(M, M, k, ω)"},
				{Name: "d on W", Text: "λk:num. " +
					"λω:(prod(set(prod(A, A)), prod(A, A) → num → real) → (num → real) → (num → num → real) → real). " +
					"    manifold_exterior_derivative(«W manifold», k, ω)"},
				{Name: "d on M × M", Text: "λk:num. " +
					"λω:(prod(set(prod(A, A)), prod(A, A) → num → real) → (num → real) → (num → num → real) → real). " +
					"    manifold_exterior_derivative(product_manifold(M, M), k, ω)"},
				{Name: "· ∧ η on W", Text: "λk:num. " +
					"λω:(prod(set(prod(A, A)), prod(A, A) → num → real) → (num → real) → (num → num → real) → real). " +
					"    manifold_form_wedge(«W manifold», k, M.dim, ω, «η on W»)"},
				{Name: "· ∧ η extended", Text: "λk:num. " +
					"λω:(prod(set(prod(A, A)), prod(A, A) → num → real) → (num → real) → (num → num → real) → real). " +
					"    manifold_form_extend_zero(product_manifold(M, M), W, «· ∧ η on W»(k, ω))"},
			},
		},
		func(ctx *Script, headline string) *GoalStackNode {
			pullbackOnW := ctx.Lemma(Statement{
				Binders: "∀M:manifold_ops(A). " +
					"∀η:(prod(set(prod(A, A)), prod(A, A) → num → real) → (num → real) → (num → num → real) → real). " +
					"∀W:set(prod(A, A)). " +
					"∀f:(prod(A, A) → A). " +
					"∀p:num. " +
					"∀α:(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real).",
				Hypotheses: []string{
					"W ∈ product_manifold(M, M).topology",
					"manifold_form_support(product_manifold(M, M), η) ⊆ W",
					"manifold_form_on(product_manifold(M, M), M.dim, η)",
					"smooth_manifold_map(product_manifold(M, M), M, f)",
					"α ∈ cocycles(de_rham_complex(M), p)",
				},
				Conclusion: "smooth_manifold_map(«W manifold», M, f) ∧ " +
					"«f*α on W» ∈ cocycles(de_rham_complex(«W manifold»), p) ∧ " +
					"manifold_form_on(«W manifold», p, «f*α on W») ∧ " +
					"«f*α ∧ η» = «· ∧ η extended»(p, «f*α on W»)",
				Abbrev: Abbrev{
					{Name: "f*α", Text: "manifold_form_pullback(product_manifold(M, M), M, p, f, α)"},
					{Name: "f*α on W", Text: "manifold_form_pullback(«W manifold», M, p, f, α)"},
					{Name: "f*α ∧ η", Text: "manifold_form_wedge(product_manifold(M, M), p, M.dim, «f*α», η)"},
				},
			}, func(
				a *Argument,
				M *Expr[smooth_manifold.ManifoldOps[A]],
				η *Expr[formOn[Prod[A, A]]],
				W *Expr[Set[Prod[A, A]]],
				f *Arrow[Prod[A, A], A],
				p *Expr[Nat],
				α *Expr[formOn[A]],
				open, support, ηForm, fSmooth, cocycle Fact,
			) {
				prodM := a.TermAs[smooth_manifold.ManifoldOps[Prod[A, A]]]("product_manifold(M, M)")
				wMan := a.TermAs[smooth_manifold.ManifoldOps[Prod[A, A]]]("«W manifold»")
				fα := a.TermAs[formOn[Prod[A, A]]]("«f*α»")
				fαOnW := a.TermAs[formOn[Prod[A, A]]]("«f*α on W»")
				inclusion := a.Have(
					"the inclusion of W in M × M is smooth",
					"smooth_manifold_map(«W manifold», product_manifold(M, M), identity_map)",
					By(fSmooth, smooth_manifold.SmoothMapDef, open, smooth_manifold.SmoothOpenInclusion))
				fOnW := a.Have(
					"so f restricts to a smooth map on W",
					"smooth_manifold_map(«W manifold», M, f)",
					By(
						Normalized,
						inclusion,
						fSmooth,
						smooth_manifold.SmoothMapCompose.At(wMan, prodM, M,
							a.TermAs[Fun[Prod[A, A], Prod[A, A]]]("identity_map"), f),
						functions.ComposeIdentity.At(f)))
				cocycleOnW := a.Have(
					"(f*α)|W is a p-cocycle on W",
					"«f*α on W» ∈ cocycles(de_rham_complex(«W manifold»), p)",
					By(fOnW, cocycle, de_rham.PullbackCocycle.At(wMan, M, p, f, α)))
				formOnW := a.Have(
					"so it is a p-form on W",
					"manifold_form_on(«W manifold», p, «f*α on W»)",
					By(cocycleOnW, de_rham.CocycleClosedForm.At(wMan, p, fαOnW)))
				wedge := a.Have(
					"f*α ∧ η is the extension by zero of its part on W, the wedge of the restrictions",
					"«f*α ∧ η» = «· ∧ η extended»(p, «f*α on W»)",
					By(
						cocycle,
						fSmooth,
						ηForm,
						open,
						support,
						de_rham.CocycleClosedForm.At(M, p, α),
						differential_form.PullbackForm.At(prodM, M, p, f, α),
						differential_form.WedgeRestrictExtendZero.At(prodM, p, a.TermAs[Nat]("M.dim"), W, fα, η),
						differential_form.RestrictionPullback.At(prodM, M, p, W, f, α)))
				a.Show(
					"f restricts to W, where f*α is a closed p-form, and f*α ∧ η extends its part on W by zero",
					By(fOnW, cocycleOnW, formOnW, wedge))
			})

			return ctx.Theorem(headline, func(
				a *Argument,
				M *Expr[smooth_manifold.ManifoldOps[A]],
				η *Expr[formOn[Prod[A, A]]],
				p *Expr[Nat],
				α *Expr[formOn[A]],
				diagonal, cocycle Fact,
			) {
				parts := a.Conjuncts(
					a.Unfolded(diagonal, DiagonalFormDef),
					"M is oriented",
					"M is compact",
					"η is an M.dim-cocycle of M × M",
					"η integrates to one over the fiber",
					"η is supported in an open W on which the two projections agree in cohomology")
				oriented, compact, ηCocycle, unit := parts[0], parts[1], parts[2], parts[3]
				W, neighbourhood := a.UnpackAs[Set[Prod[A, A]]](parts[4], "W")
				nearDiagonal := a.Conjuncts(
					neighbourhood,
					"W is open",
					"the support of η lies in W",
					"the two projections agree in cohomology on W")
				open, support, agree := nearDiagonal[0], nearDiagonal[1], nearDiagonal[2]

				prodM := a.TermAs[smooth_manifold.ManifoldOps[Prod[A, A]]]("product_manifold(M, M)")
				wMan := a.TermAs[smooth_manifold.ManifoldOps[Prod[A, A]]]("«W manifold»")
				mDim := a.TermAs[Nat]("M.dim")
				first := a.TermAs[Fun[Prod[A, A], A]]("fst")
				second := a.TermAs[Fun[Prod[A, A], A]]("snd")

				smooth := a.Have(
					"M is smooth",
					"smooth_manifold_on(M)",
					By(oriented, form_integral.OrientedManifoldSmooth))
				projections := a.Conjuncts(
					a.Have(
						"both projections M × M → M are smooth",
						"smooth_manifold_map(product_manifold(M, M), M, fst) ∧ "+
							"smooth_manifold_map(product_manifold(M, M), M, snd)",
						By(smooth, smooth_manifold.SmoothProductProjections.At(M, M))),
					"the first projection is smooth",
					"the second projection is smooth")
				firstSmooth, secondSmooth := projections[0], projections[1]
				αParts := a.Conjuncts(
					a.Have(
						"α is a closed p-form",
						"manifold_form_on(M, p, α) ∧ "+
							"manifold_exterior_derivative(M, p, α) = "+
							"(λc:prod(set(A), A → num → real). λy:(num → real). λP:(num → num → real). &0)",
						By(cocycle, de_rham.CocycleClosedForm)),
					"α is a p-form",
					"α is closed")
				αForm, αClosed := αParts[0], αParts[1]
				ηParts := a.Conjuncts(
					a.Have(
						"η is a closed M.dim-form on M × M",
						"manifold_form_on(product_manifold(M, M), M.dim, η) ∧ "+
							"«d on M × M»(M.dim, η) = "+
							"(λc:prod(set(prod(A, A)), prod(A, A) → num → real). λy:(num → real). λP:(num → num → real). &0)",
						By(ηCocycle, de_rham.CocycleClosedForm)),
					"η is an M.dim-form",
					"η is closed")
				ηForm, ηClosed := ηParts[0], ηParts[1]
				firstParts := a.Conjuncts(
					GroupPremises(
						open, support, ηForm, firstSmooth, cocycle, At(pullbackOnW, M, η, W, first, p, α)),
					"the first projection restricts to a smooth map on W",
					"π₁*α is a p-cocycle on W",
					"π₁*α is a p-form on W",
					"π₁*α ∧ η is the extension by zero of its part on W")
				firstOnW, firstCocycleOnW, firstFormOnW, firstExtended :=
					firstParts[0], firstParts[1], firstParts[2], firstParts[3]
				secondParts := a.Conjuncts(
					GroupPremises(
						open, support, ηForm, secondSmooth, cocycle, At(pullbackOnW, M, η, W, second, p, α)),
					"so does the second projection",
					"π₂*α is a p-cocycle on W",
					"π₂*α is a p-form on W",
					"π₂*α ∧ η is the extension by zero of its part on W")
				secondOnW, secondCocycleOnW, _, secondExtended :=
					secondParts[0], secondParts[1], secondParts[2], secondParts[3]

				complexM := a.Have(
					"the de Rham complex of M is a cochain complex",
					"cochain_complex(real_ring, de_rham_complex(M))",
					By(smooth, de_rham.Complex))
				complexW := a.Have(
					"the de Rham complex of W is a cochain complex",
					"cochain_complex(real_ring, de_rham_complex(«W manifold»))",
					By(firstOnW, smooth_manifold.SmoothMapDef, de_rham.Complex))
				deRhamM := a.TermAs[chain_complex.ComplexOps[Real, formOn[A]]]("de_rham_complex(M)")
				deRhamW := a.TermAs[chain_complex.ComplexOps[Real, formOn[Prod[A, A]]]](
					"de_rham_complex(«W manifold»)")
				classInCarrier := a.Have(
					"the class of α lies in the p-th de Rham cohomology carrier of M",
					"de_rham_class(M, p, α) ∈ de_rham_cohomology_module(M, p).carrier",
					By(
						Normalized,
						cocycle,
						de_rham.ClassDef.At(M, p, α),
						de_rham.CohomologyModuleDef.At(M, p),
						cochain_complex.CohomologyClassCarrier.At(deRhamM, p),
						cochain_complex.CocycleOwnClass.Read(complexM).At(p, α)))
				firstPullbackClass := a.Have(
					"pulling the class of α back along π₁ on W gives the class of π₁*α on W",
					"de_rham_pullback(«W manifold», M, p, fst)(de_rham_class(M, p, α)) = "+
						"de_rham_class(«W manifold», p, «π₁*α on W»(p))",
					By(
						complexW,
						firstOnW,
						cocycle,
						de_rham.PullbackDef.At(wMan, M, p, first, a.TermAs[Set[formOn[A]]]("de_rham_class(M, p, α)")),
						de_rham.ClassDef.At(M, p, α),
						de_rham.ClassDef.At(wMan, p, a.TermAs[formOn[Prod[A, A]]]("«π₁*α on W»(p)")),
						de_rham.PullbackCochain.At(wMan, M, first),
						cochain_complex.CohomologyMapCoset.Read(complexM).At(
							deRhamW,
							a.TermAs[Fun2[Nat, formOn[A], formOn[Prod[A, A]]]](
								"λq:num. manifold_form_pullback(«W manifold», M, q, fst)"),
							p,
							α)))
				secondPullbackClass := a.Have(
					"and pulling it back along π₂ on W gives the class of π₂*α on W",
					"de_rham_pullback(«W manifold», M, p, snd)(de_rham_class(M, p, α)) = "+
						"de_rham_class(«W manifold», p, «π₂*α on W»(p))",
					By(
						complexW,
						secondOnW,
						cocycle,
						de_rham.PullbackDef.At(wMan, M, p, second, a.TermAs[Set[formOn[A]]]("de_rham_class(M, p, α)")),
						de_rham.ClassDef.At(M, p, α),
						de_rham.ClassDef.At(wMan, p, a.TermAs[formOn[Prod[A, A]]]("«π₂*α on W»(p)")),
						de_rham.PullbackCochain.At(wMan, M, second),
						cochain_complex.CohomologyMapCoset.Read(complexM).At(
							deRhamW,
							a.TermAs[Fun2[Nat, formOn[A], formOn[Prod[A, A]]]](
								"λq:num. manifold_form_pullback(«W manifold», M, q, snd)"),
							p,
							α)))
				classes := a.Have(
					"on W the two pullbacks of α have one class",
					"de_rham_class(«W manifold», p, «π₁*α on W»(p)) = de_rham_class(«W manifold», p, «π₂*α on W»(p))",
					By(
						agree.At(p, a.Term("de_rham_class(M, p, α)")),
						classInCarrier,
						firstPullbackClass,
						secondPullbackClass))
				ηHorizontal := a.TermAs[Nat]("0")
				ηForm0 := a.Have(
					"writing the degree of η as 0 + M.dim",
					"manifold_form_on(product_manifold(M, M), 0 + M.dim, η)",
					By(Normalized, ηForm, nat_arith.AddLeftZeroClause.At(mDim)))
				reproduce := a.Have(
					"η is purely vertical, of degree 0 + M.dim, so the "+
						"projection formula and π₊η = 1 return α from π₁*α ∧ η",
					"«π₊»(p, «π₁*α ∧ η»(p)) = α",
					By(
						smooth,
						oriented,
						compact,
						αForm,
						ηForm0,
						unit,
						form_integral.FiberIntegralProjectionFormula.At(M, M, p, ηHorizontal, α, η),
						nat_arith.AddZero.At(p),
						nat_arith.AddLeftZeroClause.At(mDim),
						differential_form.WedgeUnit.At(M, p, α)))

				a.Cases(a.Term("p = 0"))
				a.When(
					"in degree zero the two pullbacks agree on W, so the two wedges agree",
					func(b *Argument, zero Fact) {
						b.Do(zero.Rw())
						first0 := b.TermAs[formOn[Prod[A, A]]]("«π₁*α on W»(0)")
						second0 := b.TermAs[formOn[Prod[A, A]]]("«π₂*α on W»(0)")
						singletons := b.Have(
							"the classes of closed 0-forms on W are singletons",
							"{«π₁*α on W»(0)} = {«π₂*α on W»(0)}",
							By(
								classes,
								firstCocycleOnW,
								secondCocycleOnW,
								de_rham.ClassDef.At(wMan, b.TermAs[Nat]("0"), first0),
								de_rham.ClassDef.At(wMan, b.TermAs[Nat]("0"), second0),
								cochain_complex.DegreeZeroClassSingleton.Read(complexW).At(first0),
								cochain_complex.DegreeZeroClassSingleton.Read(complexW).At(second0)))
						equal := b.Have(
							"so the two 0-forms agree",
							"«π₁*α on W»(0) = «π₂*α on W»(0)",
							BySets(singletons))
						b.Show(
							"π₂*α ∧ η = π₁*α ∧ η, which integrates to α",
							By(reproduce, firstExtended, secondExtended, equal))
					})
				a.Otherwise(
					"in degree k + 1 the two pullbacks differ on W by dβ, and β ∧ η extends to M × M",
					func(b *Argument, nonzero Fact) {
						k, successor := b.ObtainAs[Nat](
							"p is k + 1 for some k",
							"∃k:num. p = k + 1",
							By(nonzero, nat_arith.NonzeroIsSucc.At(p)))
						b.Do(successor.Rw())
						firstK := b.TermAs[formOn[Prod[A, A]]]("«π₁*α on W»(k + 1)")
						secondK := b.TermAs[formOn[Prod[A, A]]]("«π₂*α on W»(k + 1)")
						diffCoboundary := b.Have(
							"the difference of the two pullbacks on W is a (k + 1)-coboundary",
							"de_rham_complex(«W manifold»).add(«π₂*α on W»(k + 1), "+
								"    de_rham_complex(«W manifold»).neg(«π₁*α on W»(k + 1))) ∈ "+
								"coboundaries(de_rham_complex(«W manifold»), k + 1)",
							By(
								classes,
								firstCocycleOnW,
								secondCocycleOnW,
								de_rham.ClassDef.At(wMan, b.TermAs[Nat]("k + 1"), firstK),
								de_rham.ClassDef.At(wMan, b.TermAs[Nat]("k + 1"), secondK),
								cochain_complex.CohomologyClassDifference.Read(complexW).At(
									b.TermAs[Nat]("k + 1"), secondK, firstK)))
						β, primitive := b.ObtainAs[formOn[Prod[A, A]]](
							"so it is dβ for some k-form β on W",
							"∃β:(prod(set(prod(A, A)), prod(A, A) → num → real) → (num → real) → (num → num → real) → real). "+
								"    manifold_form_on(«W manifold», k, β) ∧ "+
								"    «d on W»(k, β) = "+
								"    (λc:prod(set(prod(A, A)), prod(A, A) → num → real). λy:(num → real). λP:(num → num → real). "+
								"        «π₂*α on W»(k + 1, c, y, P) + -«π₁*α on W»(k + 1, c, y, P))",
							BySets(
								b.Simplified(
									diffCoboundary,
									Fwd(cochain_complex.CoboundariesSucc.Read(complexW)),
									Fwd(de_rham.ComplexDef))))
						βParts := b.Conjuncts(
							primitive,
							"β is a k-form on W",
							"dβ is π₂*α − π₁*α on W")
						βForm, βDerivative := βParts[0], βParts[1]
						dβ := b.TermAs[formOn[Prod[A, A]]]("«d on W»(k, β)")
						γ := b.TermAs[formOn[Prod[A, A]]]("«· ∧ η extended»(k, β)")
						sumOnW := b.Have(
							"so π₂*α = π₁*α + dβ on W",
							"«π₂*α on W»(k + 1) = "+
								"(λc:prod(set(prod(A, A)), prod(A, A) → num → real). λy:(num → real). λP:(num → num → real). "+
								"    «π₁*α on W»(k + 1, c, y, P) + «d on W»(k, β, c, y, P))",
							βDerivative.Rw(),
							Funext(),
							ByArith())
						split := b.Have(
							"on W, (π₁*α + dβ) ∧ η = π₁*α ∧ η + dβ ∧ η",
							"«· ∧ η on W»(k + 1, "+
								"    λc:prod(set(prod(A, A)), prod(A, A) → num → real). λy:(num → real). λP:(num → num → real). "+
								"        «π₁*α on W»(k + 1, c, y, P) + «d on W»(k, β, c, y, P)) = "+
								"(λc:prod(set(prod(A, A)), prod(A, A) → num → real). λy:(num → real). λP:(num → num → real). "+
								"    «· ∧ η on W»(k + 1, «π₁*α on W»(k + 1), c, y, P) + "+
								"    «· ∧ η on W»(k + 1, «d on W»(k, β), c, y, P))",
							By(
								firstFormOnW,
								βForm,
								ηForm,
								open,
								differential_form.ExteriorDerivativeForm.At(wMan, k, β),
								differential_form.FormRestrict.At(prodM, mDim, W, η),
								differential_form.WedgeAddLeft.At(wMan, b.TermAs[Nat]("k + 1"), mDim, firstK, dβ,
									b.TermAs[formOn[Prod[A, A]]]("«η on W»"))))
						extension := b.Conjuncts(
							GroupPremises(
								open,
								ηForm,
								ηClosed,
								support,
								βForm,
								differential_form.ExtendZeroWedgeClosed.At(prodM, k, mDim, W, β, η)),
							"β ∧ η extends by zero to a (k + M.dim)-form γ on M × M",
							"and dγ is the extension by zero of dβ ∧ η")
						γForm, γDerivative := extension[0], extension[1]
						exact := b.Have(
							"on M × M, π₂*α ∧ η = π₁*α ∧ η + dγ",
							"«π₂*α ∧ η»(k + 1) = "+
								"(λc:prod(set(prod(A, A)), prod(A, A) → num → real). λy:(num → real). λP:(num → num → real). "+
								"    «π₁*α ∧ η»(k + 1, c, y, P) + «d on M × M»(k + M.dim, «· ∧ η extended»(k, β), c, y, P))",
							CalcEq(
								Leg(
									b.Term("«· ∧ η extended»(k + 1, «π₂*α on W»(k + 1))"),
									"π₂*α ∧ η is the extension by zero of its part on W",
									By(secondExtended)),
								Leg(
									b.Term("«· ∧ η extended»(k + 1, "+
										"    λc:prod(set(prod(A, A)), prod(A, A) → num → real). λy:(num → real). λP:(num → num → real). "+
										"        «π₁*α on W»(k + 1, c, y, P) + «d on W»(k, β, c, y, P))"),
									"on W, π₂*α = π₁*α + dβ",
									sumOnW.Rw()),
								Leg(
									b.Term("manifold_form_extend_zero(product_manifold(M, M), "+
										"    W, "+
										"    λc:prod(set(prod(A, A)), prod(A, A) → num → real). λy:(num → real). λP:(num → num → real). "+
										"        «· ∧ η on W»(k + 1, «π₁*α on W»(k + 1), c, y, P) + "+
										"        «· ∧ η on W»(k + 1, «d on W»(k, β), c, y, P))"),
									"the wedge with η on W is additive in its first factor",
									split.Rw()),
								Leg(
									b.Term(
										"λc:prod(set(prod(A, A)), prod(A, A) → num → real). λy:(num → real). λP:(num → num → real). "+
											"    «· ∧ η extended»(k + 1, «π₁*α on W»(k + 1), c, y, P) + "+
											"    «· ∧ η extended»(k + 1, «d on W»(k, β), c, y, P)"),
									"extension by zero is additive",
									Simp(Fwd(differential_form.ExtendZeroAdd))),
								Leg(
									b.Term(
										"λc:prod(set(prod(A, A)), prod(A, A) → num → real). λy:(num → real). λP:(num → num → real). "+
											"    «π₁*α ∧ η»(k + 1, c, y, P) + «· ∧ η extended»(k + 1, «d on W»(k, β), c, y, P)"),
									"the first summand is π₁*α ∧ η, the extension by zero of its part on W",
									firstExtended.RwRev()),
								FinalLeg(
									"and the second is dγ",
									γDerivative.RwRev())))
						degree := b.Have(
							"dγ has degree k + M.dim + 1, which is k + 1 + M.dim",
							"k + M.dim + 1 = k + 1 + M.dim",
							ByArith())
						summandForms := b.Have(
							"π₁*α ∧ η and dγ are (k + 1 + M.dim)-forms",
							"manifold_form_on(product_manifold(M, M), k + 1 + M.dim, «π₁*α ∧ η»(k + 1)) ∧ "+
								"manifold_form_on(product_manifold(M, M), "+
								"    k + 1 + M.dim, "+
								"    «d on M × M»(k + M.dim, «· ∧ η extended»(k, β)))",
							By(
								degree,
								firstSmooth,
								αForm,
								ηForm,
								γForm,
								differential_form.PullbackForm.At(prodM, M, b.TermAs[Nat]("k + 1"), first, α),
								differential_form.WedgeForm.At(prodM, b.TermAs[Nat]("k + 1"), mDim,
									b.TermAs[formOn[Prod[A, A]]]("«π₁*α»(k + 1)"), η),
								differential_form.ExteriorDerivativeForm.At(prodM, b.TermAs[Nat]("k + M.dim"), γ)))
						integrated := b.Have(
							"π₊(π₂*α ∧ η) = π₊(π₁*α ∧ η) + π₊(dγ), fiber integration being additive",
							"«π₊»(k + 1, «π₂*α ∧ η»(k + 1)) = "+
								"(λc:prod(set(A), A → num → real). λy:(num → real). λP:(num → num → real). "+
								"    «π₊»(k + 1, «π₁*α ∧ η»(k + 1), c, y, P) + "+
								"    «π₊»(k + 1, «d on M × M»(k + M.dim, «· ∧ η extended»(k, β)), c, y, P))",
							exact.Rw(),
							By(
								smooth,
								oriented,
								compact,
								summandForms,
								form_integral.FiberIntegralAdd.At(M, M, b.TermAs[Nat]("k + 1"),
									b.TermAs[formOn[Prod[A, A]]]("«π₁*α ∧ η»(k + 1)"),
									b.TermAs[formOn[Prod[A, A]]]("«d on M × M»(k + M.dim, «· ∧ η extended»(k, β))"))))
						commute := b.Have(
							"π₊ commutes with d",
							"manifold_exterior_derivative(M, k, «π₊»(k, «· ∧ η extended»(k, β))) = "+
								"«π₊»(k + 1, «d on M × M»(k + M.dim, «· ∧ η extended»(k, β)))",
							By(smooth, oriented, compact, γForm, form_integral.FiberIntegralExteriorDerivative.At(M, M, k, γ)))
						integratedγForm := b.Have(
							"π₊γ is a k-form on M",
							"manifold_form_on(M, k, «π₊»(k, «· ∧ η extended»(k, β)))",
							By(smooth, oriented, compact, γForm, form_integral.FiberIntegralForm.At(M, M, k, γ)))
						b.Show(
							"so π₊(π₂*α ∧ η) = α + d(π₊γ), which is cohomologous to α",
							integrated.Rw(),
							reproduce.Rw(),
							commute.RwRev(),
							By(
								αForm,
								αClosed,
								integratedγForm,
								de_rham.ClassAddExact.At(M, k, α, b.TermAs[formOn[A]]("«π₊»(k, «· ∧ η extended»(k, β))"))))
					})
			})
		}),
})}

var IntegralPairingRepresentatives = integralPairingRepresentativesThm{family.Add(registry.ProofEntry{
	Name: "IntegralPairingRepresentatives",
	Key:  "prop_ce01bc38942b6b9e",
	Deps: []registry.EntryLike{pairingDef, form_integral.ManifoldStokes},
	Build: family.Card(
		Statement{
			Binders: "∀M:oriented_manifold_on(A). " +
				"∀p q:num. " +
				"∀α β:(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real).",
			Hypotheses: []string{
				"compact_in(M.topology, ⋃M.topology)",
				"p + q = M.dim",
				"α ∈ cocycles(de_rham_complex(M), p)",
				"β ∈ cocycles(de_rham_complex(M), q)",
			},
			Conclusion: "de_rham_integral_pairing(M, p, q, de_rham_class(M, p, α), de_rham_class(M, q, β)) = " +
				"manifold_form_integral(M, manifold_form_wedge(M, p, q, α, β))",
		},
		"Changing a closed representative by an exact form changes the top "+
			"wedge by an exact form. Compact Stokes makes its integral zero."),
})}

var DiagonalPairingNondegenerate = diagonalPairingNondegenerateThm{family.Add(registry.ProofEntry{
	Name: "DiagonalPairingNondegenerate",
	Key:  "prop_3c8e8f3e71841788",
	Deps: []registry.EntryLike{
		DiagonalFormExists,
		DiagonalReproducing,
		de_rham_kunneth.CompactManifoldKunneth,
		IntegralPairingRepresentatives,
	},
	Build: family.Card(
		Statement{
			Binders: "∀M:oriented_manifold_on(A). " +
				"∀p q:num. " +
				"∀s:set(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real).",
			Hypotheses: []string{
				"compact_in(M.topology, ⋃M.topology)",
				"p + q = M.dim",
				"s ∈ de_rham_cohomology_module(M, p).carrier",
				"∀t:set(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real). " +
					"    t ∈ de_rham_cohomology_module(M, q).carrier ⇒ de_rham_integral_pairing(M, p, q, s, t) = &0",
			},
			Conclusion: "s = de_rham_cohomology_module(M, p).zero",
		},
		"Expand a diagonal form by Künneth and apply the reproducing identity. Each coefficient "+
			"is an integral pairing against the complementary-degree factor, and all vanish."),
})}

var DiagonalTrace = diagonalTraceThm{family.Add(registry.ProofEntry{
	Name: "DiagonalTrace",
	Key:  "prop_8def09d0478a017d",
	Deps: []registry.EntryLike{
		DiagonalDegreeTrace,
		de_rham_kunneth.CompactManifoldKunneth,
		de_rham_cover.CompactManifoldFiniteCohomology,
	},
	Reading: "The sign (−1)^p comes from moving a degree-p second-factor form " +
		"past a degree-p first-factor form: (−1)^(p²)=(−1)^p, in every dimension.",
	Build: family.Card(
		Statement{
			Binders: "∀M:manifold_ops(A). " +
				"∀η:(prod(set(prod(A, A)), prod(A, A) → num → real) → (num → real) → (num → num → real) → real).",
			Hypotheses: []string{"manifold_diagonal_form(M, η)"},
			Conclusion: "manifold_form_integral(M, " +
				"    manifold_form_pullback(M, product_manifold(M, M), M.dim, (λx:A. (x, x)), η)) = " +
				"de_rham_euler(M)",
		},
		"A Künneth expansion of η expresses the identity in degree p as rank-one "+
			"operators with sign (−1)^p. Their traces are the corresponding integrals. "+
			"Summing with alternating signs gives the integral of the diagonal pullback."),
})}

var PoincareDuality = poincareDualityThm{family.Add(registry.ProofEntry{
	Name: "PoincareDuality",
	Key:  "prop_dacc76ba1db9cf95",
	Deps: []registry.EntryLike{
		IntegralPairingRepresentatives,
		DiagonalPairingNondegenerate,
		de_rham_cover.CompactManifoldFiniteCohomology,
	},
	Reading: "Both degrees are explicit with p + q=M.dim, avoiding natural " +
		"- number subtraction outside its valid range. The target consists of " +
		"linear functionals normalized to zero off the cohomology carrier.",
	Build: family.Card(
		Statement{
			Binders:    "∀M:oriented_manifold_on(A). ∀p q:num.",
			Hypotheses: []string{"compact_in(M.topology, ⋃M.topology)", "p + q = M.dim"},
			Conclusion: "module_isomorphism(real_ring, " +
				"    de_rham_cohomology_module(M, p), " +
				"    hom_module(real_ring, de_rham_cohomology_module(M, q), regular_module(real_ring)), " +
				"    de_rham_duality_map(M, p, q))",
		},
		"Stokes gives a bilinear pairing; the diagonal argument makes it nondegenerate in each "+
			"slot. Finite dimensionality turns the injection into the full dual into an isomorphism."),
})}

var OddEulerZero = oddEulerZeroThm{family.Add(registry.ProofEntry{
	Name: "OddEulerZero",
	Key:  "prop_75bc6a87ed235e69",
	Deps: []registry.EntryLike{PoincareDuality, de_rham_betti.EulerDef},
	Build: family.Card(
		Statement{
			Binders:    "∀M:oriented_manifold_on(A). ∀m:num.",
			Hypotheses: []string{"compact_in(M.topology, ⋃M.topology)", "M.dim = 2 * m + 1"},
			Conclusion: "de_rham_euler(M) = &0",
		},
		"Poincaré duality equates complementary Betti numbers. In odd dimension the "+
			"paired terms have opposite signs and the finite alternating sum vanishes."),
})}
