// poincare.go — the Poincaré lemma on a chart: a form on a manifold that one
// chart covers is its component in that chart, so an open set whose image in
// a compatible chart is smoothly contractible has the de Rham cohomology of a
// point. Every point of an open set has such a coordinate ball inside it, the
// preimage of a convex open box, and so a closed form of positive degree is
// exact on the coordinate balls of its open set.

package de_rham_sheaf

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/cochain_complex"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/category/site/open_site"
	"github.com/euc-ai/xugo/library/proofs/category/site/site"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/manifold/de_rham"
	"github.com/euc-ai/xugo/library/proofs/manifold/differential_form"
	"github.com/euc-ai/xugo/library/proofs/manifold/smooth_manifold"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_monus"
	"github.com/euc-ai/xugo/library/proofs/real/real_ring"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_algebra"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/proofs/vector/form_homotopy"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_form"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_smooth"
	"github.com/euc-ai/xugo/library/registry"
)

// OneChartForms — on a manifold that one chart of its atlas covers, a form is
// its component in that chart: every Euclidean form on the chart's image is
// the component of exactly one form. The one-chart atlas has the manifold's
// compatible charts (AtlasSubcover), so the forms of the two atlases are the
// same; on it a Euclidean form σ is a compatible family, σ pulling back to
// itself along the chart's transition to itself, and FormAtlasExtension and
// FormExt give the form and its uniqueness.
var OneChartForms = oneChartFormsThm{family.Add(registry.ProofEntry{
	Name: "OneChartForms",
	Key:  "prop_fb1e0efa196d1754",
	Build: family.Theorem(Statement{
		Binders: "∀M:smooth_manifold_on(A). ∀c:prod(set(A), A → num → real). ∀k:num.",
		Hypotheses: []string{
			"c ∈ M.atlas",
			"fst(c) = ⋃M.topology",
		},
		Conclusion: "(∀σ:((num → real) → (num → num → real) → real). " +
			"    vec_form_on⟨M.dim⟩(image(snd(c), fst(c)), k, σ) ⇒ " +
			"    ∃ω:(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real). " +
			"        manifold_form_on(M, k, ω) ∧ ω(c) = σ) ∧ " +
			"(∀ω η:(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real). " +
			"    manifold_form_on(M, k, ω) ∧ manifold_form_on(M, k, η) ∧ ω(c) = η(c) ⇒ ω = η)",
	}, func(a *Argument, manifold Fact, c *Expr[chart], k *Expr[Nat], given Fact) {
		M := a.TermAs[smooth_manifold.ManifoldOps[A]]("M")
		parts := a.Conjuncts(
			given,
			"c is a chart of M's atlas",
			"whose domain is the whole space")
		inAtlas := a.Have(
			"{c} lies in M's atlas",
			"{c} ⊆ M.atlas",
			BySets(parts[0]))
		covers := a.Have(
			"the domain of c covers the space",
			"⋃image(fst, {c}) = ⋃M.topology",
			BySets(parts[1]))
		subcover := a.Conjuncts(
			GroupPremises(
				smooth_manifold.SmoothManifoldAtlas.Read(manifold),
				inAtlas,
				covers,
				At(smooth_manifold.AtlasSubcover, M, a.TermAs[Set[chart]]("{c}"))),
			"{c} is a smooth atlas of M's topology",
			"with the compatible charts of M")
		oneChart := a.Have(
			"M's space with the atlas {c} is a smooth manifold",
			"smooth_manifold_on(mk_manifold(M.dim, M.topology, {c}))",
			By(
				subcover[0],
				smooth_manifold.SmoothManifoldOn,
				smooth_manifold.SmoothManifoldTopology.Read(manifold),
				smooth_manifold.SmoothManifoldHausdorff.Read(manifold),
				smooth_manifold.SmoothManifoldSecondCountable.Read(manifold)))
		compatible := a.Have(
			"a chart is compatible with {c} exactly when it is compatible with M",
			"∀d:prod(set(A), A → num → real). "+
				"    compatible_chart(mk_manifold(M.dim, M.topology, {c}), d) ⇔ compatible_chart(M, d)",
			BySets(subcover[1]))
		sameForms := a.Have(
			"so the two manifolds have the same forms",
			"∀ω:(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real). "+
				"    manifold_form_on(mk_manifold(M.dim, M.topology, {c}), k, ω) ⇔ manifold_form_on(M, k, ω)",
			Derive(func(b *Argument) {
				b.FixAs[manifoldForm]("ω")
				b.Do(Unfold(differential_form.FormOnDef), Simp(Fwd(compatible)))
				b.Show(
					"both are smooth manifolds",
					By(manifold, oneChart))
			}))
		a.Do(SplitConj(
			Case(
				"every Euclidean form on the image of c is the component of a form",
				Derive(func(b *Argument) {
					σ := b.FixAs[euclideanForm]("σ")
					form := b.Assume()
					dim := b.TermAs[Nat]("M.dim")
					image := b.TermAs[Set[point]]("image(snd(c), fst(c))")
					transition := b.TermAs[Fun2[point, Nat, Real]]("snd(c) ∘ inverse_on(fst(c), snd(c))")
					open := b.Have(
						"the image of c is open, σ being a form on it",
						"image(snd(c), fst(c)) ∈ euclidean_topology(M.dim)",
						By(form, vec_form.FormOnDef))
					identity := b.Have(
						"c's transition to itself fixes each point of its image",
						"∀y:(num → real). y ∈ image(snd(c), fst(c)) ⇒ (snd(c) ∘ inverse_on(fst(c), snd(c)))(y) = y",
						By(functions.InverseOnRight, functions.ComposeApply))
					restricted := b.Have(
						"so pulling σ back along it gives σ on the image",
						"normalize_on(image(snd(c), fst(c)), "+
							"    λP:(num → num → real). &0, "+
							"    vec_form_pullback⟨M.dim, M.dim⟩(image(snd(c), fst(c)), "+
							"        k, "+
							"        snd(c) ∘ inverse_on(fst(c), snd(c)), "+
							"        σ)) = "+
							"σ",
						By(
							identity,
							open,
							form,
							At(set_order.SubsetRefl, image),
							At(vec_form.PullbackRestrict,
								dim, dim, k, image, image, transition,
								b.TermAs[Fun2[point, Nat, Real]]("λx:(num → real). x"), σ),
							At(vec_form.PullbackIdentity, dim, k, image, σ)))
					self := b.Have(
						"so σ is compatible with itself across the overlap of c with c",
						"normalize_on(image(snd(c), fst(c) ∩ fst(c)), λP:(num → num → real). &0, σ) = "+
							"vec_form_pullback⟨M.dim, M.dim⟩(image(snd(c), fst(c) ∩ fst(c)), "+
							"    k, "+
							"    snd(c) ∘ inverse_on(fst(c), snd(c)), "+
							"    σ)",
						By(restricted, set_algebra.InterIdempot, functions.NormalizeOnDef, vec_form.PullbackDef))
					overlap := b.Have(
						"which is the overlap condition of the one-chart atlas",
						Statement{
							Binders:    "∀d e:prod(set(A), A → num → real).",
							Hypotheses: []string{"d ∈ {c}", "e ∈ {c}"},
							Conclusion: "normalize_on(image(snd(d), fst(d) ∩ fst(e)), λP:(num → num → real). &0, σ) = " +
								"vec_form_pullback⟨M.dim, M.dim⟩(image(snd(d), fst(d) ∩ fst(e)), " +
								"    k, " +
								"    snd(e) ∘ inverse_on(fst(d), snd(d)), " +
								"    σ)",
						},
						By(self, set_basic.InSing))
					components := b.Have(
						"σ is a form on the image of the one chart",
						"∀d:prod(set(A), A → num → real). d ∈ {c} ⇒ vec_form_on⟨M.dim⟩(image(snd(d), fst(d)), k, σ)",
						BySets(form))
					extended := b.Have(
						"σ is the component of a form on the one-chart manifold",
						"∃ω:(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real). "+
							"    manifold_form_on(mk_manifold(M.dim, M.topology, {c}), k, ω) ∧ ω(c) = σ",
						By(
							oneChart,
							overlap,
							components,
							set_basic.InSing,
							At(differential_form.FormAtlasExtension,
								b.TermAs[smooth_manifold.ManifoldOps[A]]("mk_manifold(M.dim, M.topology, {c})"),
								k,
								b.TermAs[manifoldForm]("λd:prod(set(A), A → num → real). σ"))))
					b.Show(
						"which is a form on M",
						By(sameForms, extended))
				})),
			Case(
				"a form is determined by its component in c",
				Derive(func(b *Argument) {
					ω := b.FixAs[manifoldForm]("ω")
					η := b.FixAs[manifoldForm]("η")
					agree := b.Assume()
					b.Show(
						"the atlas {c} determines a form, FormExt on the one-chart manifold",
						By(
							sameForms,
							agree,
							set_basic.InSing,
							At(differential_form.FormExt,
								b.TermAs[smooth_manifold.ManifoldOps[A]]("mk_manifold(M.dim, M.topology, {c})"),
								k, ω, η)))
				}))))
	}),
})}

// ChartPoincareLemma — an open set inside the domain of a compatible chart,
// whose image in that chart is smoothly contractible, has the de Rham
// cohomology of a point: every closed form of positive degree is exact, and
// the closed 0-forms are the constants. The chart restricted to W is a chart of
// the open submanifold W's atlas covering it, so a form on W is its component
// there (OneChartForms), and d acts on the component; the Euclidean Poincaré
// lemma on the image then gives a primitive of a closed form's component,
// whose form is a primitive of the form, and in degree zero a constant
// component, whose form is the constant's.
var ChartPoincareLemma = chartPoincareLemmaThm{family.Add(registry.ProofEntry{
	Name: "ChartPoincareLemma",
	Key:  "prop_de825fc22bab1337",
	Build: family.Sections(Statement{
		Binders: "∀M:smooth_manifold_on(A). ∀c:prod(set(A), A → num → real). ∀W:set(A).",
		Hypotheses: []string{
			"compatible_chart(M, c)",
			"W ∈ M.topology",
			"W ⊆ fst(c)",
			"vec_smoothly_contractible⟨M.dim⟩(image(snd(c), W))",
		},
		Conclusion: "(∀q:num. cochain_exact_at(de_rham_sheaf(M, W), q + 1)) ∧ " +
			"cocycles(de_rham_sheaf(M, W), 0) = {«functionForm»(W, λx:A. a) | a:real | ⊤}",
	}, func(ctx *Script, headline string) *GoalStackNode {
		constantClosed := ctx.Lemma(Statement{
			Binders:    "∀n:num. ∀U:set(num → real). ∀t:real.",
			Hypotheses: []string{"U ∈ euclidean_topology(n)"},
			Conclusion: "vec_exterior_derivative⟨n⟩(U, " +
				"    0, " +
				"    λx:(num → real). λP:(num → num → real). COND(x ∈ U, t, &0)) = " +
				"«zero»",
		}, func(a *Argument, n *Expr[Nat], U *Expr[Set[point]], t *Expr[Real], open Fact) {
			a.Do(Funext())
			y := a.FixAs[point]("y")
			a.FixAs[Fun2[Nat, Nat, Real]]("Q")
			a.Cases(a.Term("y ∈ U"))
			a.When(
				"on U the constant has no partial derivatives",
				func(b *Argument, inU Fact) {
					flat := b.Have(
						"near y the function is the constant t, whose partials vanish",
						"∀r:num. r < n ⇒ partial_derivative(λz:(num → real). COND(z ∈ U, t, &0), r, y) = &0",
						Derive(func(c *Argument) {
							r := c.FixAs[Nat]("r")
							below := c.Assume()
							c.Show(
								"partials only see U, where the function is the constant",
								By(
									below,
									open,
									inU,
									At(vec_smooth.PartialDerivativeOpenLocal,
										n, U,
										c.TermAs[Fun[point, Real]]("λz:(num → real). COND(z ∈ U, t, &0)"),
										c.TermAs[Fun[point, Real]]("λz:(num → real). t"),
										r, y),
									vec_smooth.PartialDerivativeConst,
									vec_smooth.PartialDerivativeValue))
						}))
					b.Do(Simp(Fwd(vec_form.ExteriorDerivativeDef), Fwd(inU)))
					rows := b.Have(
						"so each column's sum of partials vanishes",
						"∀j:num. Σ_{r<n} Q(r, j) * partial_derivative(λz:(num → real). COND(z ∈ U, t, &0), r, y) = &0",
						By(flat, real_sum.EqZero.Inst[Nat](), real_ring.MulRightZero))
					b.Show(
						"and so does their alternating sum",
						By(rows, real_sum.EqZero.Inst[Nat](), real_ring.MulRightZero))
				})
			a.Otherwise(
				"off U the derivative is zero by definition",
				func(b *Argument, outside Fact) {
					b.Show(
						"the derivative vanishes off U",
						By(outside, vec_form.ExteriorDerivativeDef))
				})
		})
		return ctx.Theorem(headline, func(
			a *Argument,
			manifold Fact,
			c *Expr[chart],
			W *Expr[Set[A]],
			given Fact,
		) {
			M := a.TermAs[smooth_manifold.ManifoldOps[A]]("M")
			sub := a.TermAs[smooth_manifold.ManifoldOps[A]]("open_submanifold(M, W)")
			restricted := a.TermAs[chart]("(W, snd(c))")
			dim := a.TermAs[Nat]("M.dim")
			image := a.TermAs[Set[point]]("image(snd(c), W)")
			parts := a.Conjuncts(
				given,
				"c is a compatible chart of M",
				"W is open",
				"W lies in the domain of c",
				"the image of W in c is smoothly contractible")
			compatible, open, inside, contractible := parts[0], parts[1], parts[2], parts[3]
			subManifold := a.Have(
				"the open set W is a smooth manifold",
				"smooth_manifold_on(open_submanifold(M, W))",
				By(manifold, open, At(smooth_manifold.OpenSubmanifold, M, W)))
			restrictedChart := a.Have(
				"c restricted to W is a compatible chart of M",
				"compatible_chart(M, (W, snd(c)))",
				By(
					compatible,
					open,
					inside,
					smooth_manifold.SmoothManifoldAtlas.Read(manifold),
					At(smooth_manifold.CompatibleChartRestrict, M, c, W)))
			inSpace := a.Have(
				"W lies in the space",
				"W ⊆ ⋃M.topology",
				BySets(open))
			whole := a.Have(
				"the space of the open submanifold W is W",
				"⋃open_submanifold(M, W).topology = W",
				By(inSpace, At(smooth_manifold.OpenSubmanifoldSpace, M, W)))
			inAtlas := a.Have(
				"so (W, snd(c)) is a chart of W's atlas",
				"(W, snd(c)) ∈ open_submanifold(M, W).atlas",
				By(
					restrictedChart,
					At(smooth_manifold.OpenSubmanifoldDef, M, W),
					At(set_order.SubsetRefl, W),
					pairs.Fst))
			covers := a.Have(
				"whose domain is the whole of W",
				"fst((W, snd(c))) = ⋃open_submanifold(M, W).topology",
				By(whole, pairs.Fst))
			chartW := a.Have(
				"and which is compatible with W",
				"compatible_chart(open_submanifold(M, W), (W, snd(c)))",
				By(
					inAtlas,
					smooth_manifold.SmoothManifoldAtlas.Read(subManifold),
					At(smooth_manifold.AtlasMemberCompatible, sub, restricted)))
			component := a.Have(
				"a form on W has a Euclidean form on the image of W as its component",
				Statement{
					Binders:    "∀k:num. ∀ω:(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real).",
					Hypotheses: []string{"manifold_form_on(open_submanifold(M, W), k, ω)"},
					Conclusion: "vec_form_on⟨M.dim⟩(image(snd(c), W), k, ω((W, snd(c))))",
				},
				Derive(func(b *Argument) {
					k := b.FixAs[Nat]("k")
					ω := b.FixAs[manifoldForm]("ω")
					form := b.Assume()
					b.Show(
						"a form's component at a compatible chart is a form on its image",
						By(
							chartW,
							form,
							At(differential_form.FormOnDef, sub, k, ω),
							pairs.Fst,
							pairs.Snd,
							At(smooth_manifold.OpenSubmanifoldDef, M, W)))
				}))
			derivative := a.Have(
				"and d acts on the component",
				"∀k:num. ∀ω:(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real). "+
					"    manifold_exterior_derivative(open_submanifold(M, W), k, ω, (W, snd(c))) = "+
					"    vec_exterior_derivative⟨M.dim⟩(image(snd(c), W), k, ω((W, snd(c))))",
				Derive(func(b *Argument) {
					k := b.FixAs[Nat]("k")
					ω := b.FixAs[manifoldForm]("ω")
					b.Show(
						"d of a form at a compatible chart is d of its component",
						By(
							chartW,
							At(differential_form.ExteriorDerivativeDef, sub, k, ω, restricted),
							pairs.Fst,
							pairs.Snd))
				}))
			euclid := a.Conjuncts(
				GroupPremises(contractible, At(form_homotopy.PoincareLemma, dim, image)),
				"on the contractible image a closed form of positive degree is exact",
				"and a closed 0-form is constant")
			a.Do(Simp(Fwd(DeRhamSheafDef), Fwd(cochain_complex.CochainExactAtDef)))
			a.Do(SplitConj(
				Case(
					"in positive degree the cocycles are the coboundaries",
					Derive(func(b *Argument) {
						q := b.FixAs[Nat]("q")
						qPlus := b.TermAs[Nat]("q + 1")
						exact := b.Have(
							"the coboundaries of degree q + 1 are the exact forms",
							"∀ω:(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real). "+
								"    ω ∈ coboundaries(de_rham_complex(open_submanifold(M, W)), q + 1) ⇔ "+
								"    (∃η:(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real). "+
								"        manifold_form_on(open_submanifold(M, W), q, η) ∧ "+
								"        ω = manifold_exterior_derivative(open_submanifold(M, W), q, η))",
							Simp(
								Fwd(cochain_complex.CoboundariesDef),
								Fwd(nat_monus.AddSubCancel),
								// AddEqZero in its normal form, 0 = m + n ⇔ m = 0 ∧ n = 0: only that form
								// fires on the degree test q + 1 = 0 of the coboundaries as the rewrite
								// meets it; cited as stated it does not, and the BySets close fails.
								Fwd(MakeFact(b.Ctx().DepNormalized(nat_arith.AddEqZero))),
								Fwd(nat_arith.OneNotZero),
								Fwd(de_rham.ComplexDef)),
							BySets())
						b.Do(Simp(Fwd(set_basic.Extension)))
						b.FixAs[manifoldForm]("ω")
						b.Iff()
						b.Forward(
							"a closed form is exact",
							func(d *Argument, cocycle Fact) {
								closed := d.Have(
									"ω is a closed form of degree q + 1",
									"manifold_form_on(open_submanifold(M, W), q + 1, ω) ∧ "+
										"manifold_exterior_derivative(open_submanifold(M, W), q + 1, ω) = «zero family»",
									By(cocycle, de_rham.CocycleClosedForm))
								_, primitive := d.ObtainAs[euclideanForm](
									"its component in the chart is closed, so exact on the image",
									"∃η:((num → real) → (num → num → real) → real). "+
										"    vec_form_on⟨M.dim⟩(image(snd(c), W), q, η) ∧ "+
										"    vec_exterior_derivative⟨M.dim⟩(image(snd(c), W), q, η) = ω((W, snd(c)))",
									By(contractible, closed, component, derivative, euclid[0]))
								θ, extended := d.ObtainAs[manifoldForm](
									"η is the component of a form θ on W",
									"∃θ:(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real). "+
										"    manifold_form_on(open_submanifold(M, W), q, θ) ∧ θ((W, snd(c))) = η",
									By(
										subManifold,
										inAtlas,
										covers,
										primitive,
										pairs.Fst,
										pairs.Snd,
										At(smooth_manifold.OpenSubmanifoldDef, M, W),
										At(OneChartForms, sub, restricted, q)))
								agree := d.Have(
									"dθ has the component dη, which is ω's",
									"manifold_exterior_derivative(open_submanifold(M, W), q, θ, (W, snd(c))) = ω((W, snd(c)))",
									By(extended, primitive, derivative))
								equal := d.Have(
									"so dθ = ω, a form on W being its component",
									"ω = manifold_exterior_derivative(open_submanifold(M, W), q, θ)",
									By(
										subManifold,
										inAtlas,
										covers,
										closed,
										extended,
										agree,
										At(differential_form.ExteriorDerivativeForm, sub, q, θ),
										At(OneChartForms, sub, restricted, qPlus)))
								d.Show(
									"ω is a coboundary",
									By(exact, extended, equal))
							})
						b.Backward(
							"an exact form is closed",
							func(d *Argument, coboundary Fact) {
								θ, primitive := d.ObtainAs[manifoldForm](
									"ω is dθ for a form θ of degree q",
									"∃θ:(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real). "+
										"    manifold_form_on(open_submanifold(M, W), q, θ) ∧ "+
										"    ω = manifold_exterior_derivative(open_submanifold(M, W), q, θ)",
									By(coboundary, exact))
								d.Show(
									"dθ is a form, and d² = 0",
									By(
										primitive,
										de_rham.CocycleClosedForm,
										At(differential_form.ExteriorDerivativeForm, sub, q, θ),
										At(differential_form.ExteriorDerivativeSquareZero, sub, q, θ)))
							})
					})),
				Case(
					"in degree zero the cocycles are the constants",
					Derive(func(b *Argument) {
						zeroDegree := b.TermAs[Nat]("0")
						normalized := b.Have(
							"the 0-form of a constant reads it only at the points of W",
							"∀a:real. "+
								"    «functionForm»(W, λx:A. a) = "+
								"    «functionForm»(W, normalize_on(⋃open_submanifold(M, W).topology, &0, λx:A. a))",
							Derive(func(d *Argument) {
								d.FixAs[Real]("a")
								d.Do(Funext())
								e := d.FixAs[chart]("e")
								d.FixAs[point]("y")
								d.FixAs[Fun2[Nat, Nat, Real]]("P")
								d.Show(
									"a compatible chart's inverse takes its image into the space",
									By(
										differential_form.FunctionFormDef,
										functions.NormalizeOnDef,
										At(smooth_manifold.CompatibleChartImage, sub, e)))
							}))
						constantForm := b.Have(
							"so a constant gives a 0-form on W",
							"∀a:real. manifold_form_on(open_submanifold(M, W), 0, «functionForm»(W, λx:A. a))",
							Derive(func(d *Argument) {
								value := d.FixAs[Real]("a")
								d.Show(
									"the constant normalized to W is smooth",
									By(
										normalized,
										subManifold,
										At(smooth_manifold.FunctionConstant, sub, value),
										At(differential_form.FunctionForm,
											sub,
											d.TermAs[Fun[A, Real]]("normalize_on(⋃open_submanifold(M, W).topology, &0, λx:A. a)"))))
							}))
						constantComponent := b.Have(
							"its component in the chart is the constant on the image",
							"∀a:real. "+
								"    «functionForm»(W, λx:A. a, (W, snd(c))) = "+
								"    λy:(num → real). λP:(num → num → real). COND(y ∈ image(snd(c), W), a, &0)",
							Derive(func(d *Argument) {
								d.FixAs[Real]("a")
								d.Do(Funext())
								d.FixAs[point]("y")
								d.FixAs[Fun2[Nat, Nat, Real]]("P")
								d.Show(
									"the chart reads the constant at the points of its image",
									By(chartW, differential_form.FunctionFormDef, pairs.Fst, pairs.Snd))
							}))
						constantClosedForm := b.Have(
							"and it is closed",
							"∀a:real. "+
								"    manifold_exterior_derivative(open_submanifold(M, W), 0, «functionForm»(W, λx:A. a)) = "+
								"    «zero family»",
							Derive(func(d *Argument) {
								value := d.FixAs[Real]("a")
								d.Do(Funext())
								e := d.FixAs[chart]("e")
								d.FixAs[point]("y")
								d.FixAs[Fun2[Nat, Nat, Real]]("P")
								d.Cases(d.Term("compatible_chart(open_submanifold(M, W), e)"))
								d.When(
									"at a compatible chart its component is the constant on the chart's image",
									func(f *Argument, compatibleE Fact) {
										reading := f.Have(
											"the chart reads the constant at the points of its image",
											"«functionForm»(W, λx:A. a, e) = "+
												"λz:(num → real). λQ:(num → num → real). COND(z ∈ image(snd(e), fst(e)), a, &0)",
											Derive(func(g *Argument) {
												g.Do(Funext())
												g.FixAs[point]("z")
												g.FixAs[Fun2[Nat, Nat, Real]]("Q")
												g.Show(
													"the 0-form of the constant",
													By(compatibleE, differential_form.FunctionFormDef))
											}))
										f.Show(
											"which is closed on the open image",
											By(
												compatibleE,
												reading,
												At(differential_form.ExteriorDerivativeDef,
													sub, zeroDegree,
													f.TermAs[manifoldForm]("«functionForm»(W, λx:A. a)"),
													e),
												At(smooth_manifold.CompatibleChartImage, sub, e),
												At(constantClosed,
													f.TermAs[Nat]("open_submanifold(M, W).dim"),
													f.TermAs[Set[point]]("image(snd(e), fst(e))"),
													value)))
									})
								d.Otherwise(
									"at any other chart every form is zero",
									func(f *Argument, other Fact) {
										f.Show(
											"d is zero there by definition",
											By(other, differential_form.ExteriorDerivativeDef))
									})
							}))
						b.Do(Simp(Fwd(set_basic.Extension)))
						b.FixAs[manifoldForm]("ω")
						b.Iff()
						b.Forward(
							"a closed 0-form is a constant",
							func(d *Argument, cocycle Fact) {
								closed := d.Have(
									"ω is a closed 0-form",
									"manifold_form_on(open_submanifold(M, W), 0, ω) ∧ "+
										"manifold_exterior_derivative(open_submanifold(M, W), 0, ω) = «zero family»",
									By(cocycle, de_rham.CocycleClosedForm))
								value, constant := d.ObtainAs[Real](
									"its component in the chart is closed, so a constant a on the image",
									"∃a:real. "+
										"    ω((W, snd(c))) = λy:(num → real). λP:(num → num → real). COND(y ∈ image(snd(c), W), a, &0)",
									By(contractible, closed, component, derivative, euclid[1]))
								equal := d.Have(
									"so ω is the 0-form of the constant a, the two having one component",
									"ω = «functionForm»(W, λx:A. a)",
									By(
										subManifold,
										inAtlas,
										covers,
										closed,
										constant,
										constantForm.At(value),
										constantComponent.At(value),
										At(OneChartForms, sub, restricted, zeroDegree)))
								d.Show(
									"ω is among the constants",
									BySets(equal))
							})
						b.Backward(
							"a constant is a closed 0-form",
							func(d *Argument, member Fact) {
								value, equal := d.UnpackAs[Real](member, "a")
								d.Show(
									"its 0-form is a closed form",
									By(equal, constantForm.At(value), constantClosedForm.At(value), de_rham.CocycleClosedForm))
							})
					}))))
		})
	}),
	Reading: "The chart is any compatible chart of the manifold, not only a member of " +
		"M.atlas, and the contraction is of W's image in it, defined on an open set around " +
		"that image times [0, 1]. W = ∅ is allowed: its forms are all zero, and the set of " +
		"constants is the zero form alone. A nonempty W is path connected along the " +
		"contraction, which is what makes a closed 0-form constant; the constant function " +
		"λx. a is read only at the points of W. W ∈ M.topology is load-bearing: it makes " +
		"(W, snd(c)) a chart and its image open, so Euclidean forms on the image exist.",
})}

// CoordinateBall — every point x of an open set W of a smooth manifold lies in
// an open B ⊆ W inside the domain of a compatible chart c whose image in c is
// smoothly contractible: take B with an open convex image in c
// (ConvexChartNeighbourhood); an open convex set holding the image of x is
// smoothly contractible.
var CoordinateBall = coordinateBallThm{family.Add(registry.ProofEntry{
	Name: "CoordinateBall",
	Key:  "prop_ff78aae144a2ba24",
	Build: family.Theorem(Statement{
		Binders:    "∀M:smooth_manifold_on(A). ∀W:set(A). ∀x:A.",
		Hypotheses: []string{"W ∈ M.topology", "x ∈ W"},
		Conclusion: "∃c:prod(set(A), A → num → real). ∃B:set(A). " +
			"    compatible_chart(M, c) ∧ " +
			"    B ∈ M.topology ∧ " +
			"    x ∈ B ∧ " +
			"    B ⊆ W ∧ " +
			"    B ⊆ fst(c) ∧ " +
			"    vec_smoothly_contractible⟨M.dim⟩(image(snd(c), B))",
	}, func(arg *Argument, manifold Fact, W *Expr[Set[A]], x *Expr[A], open, inW Fact) {
		M := arg.TermAs[smooth_manifold.ManifoldOps[A]]("M")
		dim := arg.TermAs[Nat]("M.dim")
		c, B, convexBall := arg.Obtain2As[chart, Set[A]](
			"x lies in an open B ⊆ W inside the domain of a compatible chart c, with open convex image",
			"∃c:prod(set(A), A → num → real). ∃B:set(A). "+
				"    compatible_chart(M, c) ∧ "+
				"    B ∈ M.topology ∧ "+
				"    x ∈ B ∧ "+
				"    B ⊆ W ∧ "+
				"    B ⊆ fst(c) ∧ "+
				"    image(snd(c), B) ∈ euclidean_topology(M.dim) ∧ "+
				"    convex(image(snd(c), B))",
			By(manifold, open, inW, At(smooth_manifold.ConvexChartNeighbourhood, M, W, x)))
		ball := arg.Conjuncts(
			convexBall,
			"c is compatible with M",
			"B is open",
			"x lies in B",
			"B lies in W",
			"B lies in the domain of c",
			"its image is open",
			"and convex")
		centre := arg.Have(
			"the image of x lies in the image of B",
			"snd(c, x) ∈ image(snd(c), B)",
			BySets(ball[2]))
		arg.Take(c)
		arg.Take(B)
		arg.Show(
			"B is such a neighbourhood, its open convex image smoothly contractible",
			By(
				ball[0],
				ball[1],
				ball[2],
				ball[3],
				ball[4],
				ball[5],
				ball[6],
				centre,
				At(
					smooth_manifold.ConvexOpenSmoothlyContractible,
					dim,
					arg.TermAs[Set[point]]("image(snd(c), B)"),
					arg.TermAs[point]("snd(c, x)"))))
	}),
})}

// LocalPrimitives — the de Rham complexes of the open submanifolds are locally
// exact in positive degrees: a closed form of positive degree on an open set W
// is exact on the members of a covering family of W. The coordinate balls inside W
// cover it (CoordinateBall, OpenCoverInclusions), the restriction of the form
// to a ball is closed (RestrictedCocycle), and on a ball, contractible in a
// chart, a closed form of positive degree is exact (ChartPoincareLemma).
var LocalPrimitives = localPrimitivesThm{family.Add(registry.ProofEntry{
	Name: "LocalPrimitives",
	Key:  "prop_2c0f8e5f49aa814f",
	Build: family.Theorem(Statement{
		Binders: "∀M:smooth_manifold_on(A).",
		Conclusion: "site_locally_exact(open_site(M.topology), " +
			"    open_site_coverage(M.topology), " +
			"    de_rham_sheaf(M), " +
			"    «formRestrict»)",
		Abbrev: Abbrev{
			{Name: "balls", Text: "{B:set(A) | " +
				"    B ∈ M.topology ∧ " +
				"    B ⊆ W ∧ " +
				"    (∃c:prod(set(A), A → num → real). " +
				"        compatible_chart(M, c) ∧ " +
				"        B ⊆ fst(c) ∧ " +
				"        vec_smoothly_contractible⟨M.dim⟩(image(snd(c), B)))}"},
		},
	}, func(arg *Argument, manifold Fact) {
		M := arg.TermAs[smooth_manifold.ManifoldOps[A]]("M")
		T := arg.TermAs[Set[Set[A]]]("M.topology")
		arg.Show(
			"every closed form of positive degree on an open set "+
				"W is exact on the members of a covering family of W",
			Unfold(site.SiteLocallyExactDef),
			Derive(func(arg *Argument) {
				arg.FixAs[Nat]("j")
				W := arg.FixAs[Set[A]]("W")
				s := arg.FixAs[manifoldForm]("s")
				given := arg.Conjuncts(
					arg.Assume(),
					"W is open, an object of the open site",
					"s is a closed form of degree j + 1 on W")
				open, cocycle := given[0], given[1]
				balls, ballsDef := arg.LetAs[Set[Set[A]]]("𝔅", "«balls»")
				every := arg.Have(
					"each point of W lies in a coordinate ball inside W",
					"∀x:A. x ∈ W ⇒ ∃B:set(A). B ∈ 𝔅 ∧ x ∈ B",
					Derive(func(b *Argument) {
						x := b.FixAs[A]("x")
						inW := b.Assume()
						_, B, ball := b.Obtain2As[chart, Set[A]](
							"a ball B about x, contractible in a compatible chart c",
							"∃c:prod(set(A), A → num → real). ∃B:set(A). "+
								"    compatible_chart(M, c) ∧ "+
								"    B ∈ M.topology ∧ "+
								"    x ∈ B ∧ "+
								"    B ⊆ W ∧ "+
								"    B ⊆ fst(c) ∧ "+
								"    vec_smoothly_contractible⟨M.dim⟩(image(snd(c), B))",
							By(manifold, open, inW, At(CoordinateBall, M, W, x)))
						b.Take(B)
						b.Show(
							"B is such a ball",
							ballsDef.Rw(),
							By(ball))
					}))
				inside := arg.Have(
					"the balls are open sets inside W",
					"𝔅 ⊆ M.topology ∧ ⋃𝔅 ⊆ W",
					ballsDef.Rw(),
					BySets())
				cover := arg.Have(
					"they cover W, so they are an open cover of W",
					"𝔅 ⊆ M.topology ∧ ⋃𝔅 = W",
					BySets(inside, every))
				covering := arg.Have(
					"so their inclusions are a covering family of W",
					"open_inclusions(W, 𝔅) ∈ open_site_coverage(M.topology, W)",
					By(open, cover, open_site.OpenCoverInclusions.At(T, W, balls)))
				exact := arg.Have(
					"on each ball the restriction of s is exact",
					Statement{
						Binders:    "∀B:set(A).",
						Hypotheses: []string{"B ∈ 𝔅"},
						Conclusion: "∃v:(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real). " +
							"    v ∈ de_rham_sheaf(M, B).terms(j) ∧ " +
							"    de_rham_sheaf(M, B).d(j, v) = manifold_form_restrict(M, B, s)",
					},
					Derive(func(b *Argument) {
						B := b.FixAs[Set[A]]("B")
						inBalls := b.Simplified(b.Assume(), Fwd(ballsDef))
						placed := b.Have(
							"B is open and lies in W",
							"B ∈ M.topology ∧ B ⊆ W",
							By(inBalls))
						c, inChart := b.ObtainAs[chart](
							"B lies in a compatible chart c where its image is smoothly contractible",
							"∃c:prod(set(A), A → num → real). "+
								"    compatible_chart(M, c) ∧ B ⊆ fst(c) ∧ vec_smoothly_contractible⟨M.dim⟩(image(snd(c), B))",
							By(inBalls))
						closed := b.Have(
							"the restriction of s to B is closed",
							"manifold_form_restrict(M, B, s) ∈ cocycles(de_rham_sheaf(M, B), j + 1)",
							By(manifold, open, placed, cocycle, At(RestrictedCocycle, M, b.TermAs[Nat]("j + 1"), W, B, s)))
						poincare := b.Have(
							"in degree j + 1 the cocycles on B are the coboundaries, by the Poincaré lemma in c",
							"cocycles(de_rham_sheaf(M, B), j + 1) = coboundaries(de_rham_sheaf(M, B), j + 1)",
							By(manifold, inChart, placed, cochain_complex.CochainExactAtDef, ChartPoincareLemma.At(M, c, B)))
						complex := b.Have(
							"the forms on B are a cochain complex",
							"cochain_complex(real_ring, de_rham_sheaf(M, B))",
							By(manifold, placed, At(DeRhamSheafCochainComplex, M, B)))
						image := b.Have(
							"so it is a coboundary, d of a j-cochain",
							"manifold_form_restrict(M, B, s) ∈ image(de_rham_sheaf(M, B).d(j), de_rham_sheaf(M, B).terms(j))",
							BySets(
								closed,
								poincare,
								b.Have(
									"the coboundaries of degree j + 1 are the images under d of the j-cochains",
									"coboundaries(de_rham_sheaf(M, B), j + 1) = "+
										"image(de_rham_sheaf(M, B).d(j), de_rham_sheaf(M, B).terms(j))",
									By(complex, cochain_complex.CoboundariesSucc))))
						b.Show(
							"a primitive of the restriction on B",
							By(b.Simplified(image, Fwd(set_basic.InImage))))
					}))
				arg.Take(arg.TermAs[Set[openArrow]]("open_inclusions(W, 𝔅)"))
				arg.Do(SplitConj(
					Case(
						"the inclusions of the balls cover W",
						By(covering)),
					Case(
						"the inclusion of a ball restricts s to the ball, where it is exact",
						Derive(func(b *Argument) {
							b.FixAs[openArrow]("f")
							inFamily := b.Assume()
							B, member := b.ObtainAs[Set[A]](
								"f is the inclusion of a ball B",
								"∃B:set(A). f = mk_morphism(B, W, ⊤) ∧ B ∈ 𝔅",
								BySets(inFamily, open_site.OpenInclusionsDef.At(W, balls)))
							inclusion := b.Conjuncts(
								member,
								"f is the inclusion of B",
								"B is a ball")
							b.Show(
								"a primitive of the restriction of s to B",
								inclusion[0].Rw(),
								By(inclusion[1], exact.At(B)))
						}))))
			}))
	}),
})}
