// A covering atlas determines a form: every coordinate point of a compatible
// chart lies in the overlap with some atlas chart (AtlasChartOverlapsAt), so
// forms agreeing on the atlas are equal (FormExt), and Euclidean forms on the
// atlas charts that agree by pullback on overlaps extend to a unique form
// (FormAtlasExtension), through the transition identity of
// TransitionPullbackCompose.

package differential_form

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/manifold/smooth_manifold"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/proofs/topology/topological_space"
	"github.com/euc-ai/xugo/library/proofs/vector/euclidean_topology"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_form"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_smooth"
	"github.com/euc-ai/xugo/library/registry"
)

// AtlasChartOverlapsAt — every coordinate point y of a compatible chart c
// lies in the overlap of c with some atlas chart: y names a point of c's
// domain, a point of the space, and the atlas domains cover the space.
var AtlasChartOverlapsAt = atlasChartOverlapsAtThm{family.Add(registry.ProofEntry{
	Name: "AtlasChartOverlapsAt",
	Key:  "prop_bb4233dd1d9665cd",
	Build: family.Theorem(Statement{
		Binders: "∀M:manifold_ops(A). ∀c:prod(set(A), A → num → real). ∀y:(num → real).",
		Hypotheses: []string{
			"smooth_atlas⟨M.dim⟩(M.topology, M.atlas)",
			"compatible_chart(M, c)",
			"y ∈ «chart image»(c)",
		},
		Conclusion: "∃a:prod(set(A), A → num → real). a ∈ M.atlas ∧ y ∈ «overlap»(c, a)",
	}, func(
		a *Argument,
		M *Expr[smooth_manifold.ManifoldOps[A]],
		c *Expr[Prod[Set[A], Fun2[A, Nat, Real]]],
		y *Expr[Fun[Nat, Real]],
		atlas, compatible, inImage Fact,
	) {
		covers := a.Have(
			"the domains of the atlas charts cover the space",
			"⋃image(fst, M.atlas) = ⋃M.topology",
			By(atlas, smooth_manifold.AtlasDef))
		domain := a.TermAs[Set[A]]("fst(c)")
		coordinates := a.TermAs[Fun2[A, Nat, Real]]("snd(c)")
		base := a.Have(
			"y is the c-coordinates of a point of the domain of c, a point of the space",
			"«chart inverse»(c)(y) ∈ fst(c) ∧ "+
				"«chart inverse»(c)(y) ∈ ⋃M.topology ∧ "+
				"snd(c, «chart inverse»(c)(y)) = y",
			By(
				compatible,
				inImage,
				smooth_manifold.CompatibleChartImage.At(M, c),
				functions.InverseOnIn.At(domain, coordinates, y),
				functions.InverseOnRight.At(domain, coordinates, y)))
		atlasChart, through := a.ObtainAs[Prod[Set[A], Fun2[A, Nat, Real]]](
			"the atlas domains cover the space, so an atlas chart a holds that point",
			"∃a:prod(set(A), A → num → real). a ∈ M.atlas ∧ «chart inverse»(c)(y) ∈ fst(a)",
			BySets(covers, base))
		a.Take(atlasChart)
		a.Show(
			"so a overlaps c at y",
			BySets(base, through))
	}),
})}

// FormExt — two k-forms on a manifold that agree on every chart of its atlas
// are equal. On an incompatible chart both are the zero form, and on a
// compatible chart c both vanish off its coordinate image. At a point y of that
// image, the base point it names lies in the domain of some atlas chart a, so
// y lies in the overlap of c and a, where the overlap equation reads each form's
// c component at y as the pullback of its a component; the a components are
// equal, so the values at y are.
var FormExt = formExtThm{family.Add(registry.ProofEntry{
	Name: "FormExt",
	Key:  "prop_ed6e95713d6d736b",
	Reading: "The atlas cover determines every compatible component. Coordinate-image " +
		"normalization and incompatible-chart normalization are both needed for literal equality " +
		"of the full families. On an empty manifold every degree has exactly the zero family.",
	Build: family.Theorem(Statement{
		Binders: "∀M:manifold_ops(A). " +
			"∀k:num. " +
			"∀ω η:(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real).",
		Hypotheses: []string{
			"manifold_form_on(M, k, ω)",
			"manifold_form_on(M, k, η)",
			"∀c:prod(set(A), A → num → real). c ∈ M.atlas ⇒ ω(c) = η(c)",
		},
		Conclusion: "ω = η",
	}, func(
		a *Argument,
		M *Expr[smooth_manifold.ManifoldOps[A]],
		k *Expr[Nat],
		ω, η *Expr[Fun3[Prod[Set[A], Fun2[A, Nat, Real]], Fun[Nat, Real], Fun2[Nat, Nat, Real], Real]],
		ωForm, ηForm, agree Fact,
	) {
		type chart = Prod[Set[A], Fun2[A, Nat, Real]]
		type point = Fun[Nat, Real]
		type form = Fun3[chart, point, Fun2[Nat, Nat, Real], Real]
		atlas := a.Have(
			"the atlas of M is a smooth atlas",
			"smooth_atlas⟨M.dim⟩(M.topology, M.atlas)",
			By(ωForm, FormManifold.At(M, k, ω), smooth_manifold.SmoothManifoldOn))
		onImage := a.Have(
			"on the coordinate image of a compatible chart the two forms agree point by point",
			Statement{
				Binders:    "∀c:prod(set(A), A → num → real). ∀y:(num → real).",
				Hypotheses: []string{"compatible_chart(M, c)", "y ∈ «chart image»(c)"},
				Conclusion: "ω(c, y) = η(c, y)",
			},
			Derive(func(b *Argument) {
				c := b.FixAs[chart]("c")
				y := b.FixAs[point]("y")
				given := b.Assume()
				atlasChart, through := b.ObtainAs[chart](
					"an atlas chart a overlaps c at y",
					"∃a:prod(set(A), A → num → real). a ∈ M.atlas ∧ y ∈ «overlap»(c, a)",
					By(atlas, given, AtlasChartOverlapsAt.At(M, c, y)))
				aCompatible := b.Have(
					"a is compatible",
					"compatible_chart(M, a)",
					By(through, atlas, smooth_manifold.AtlasMemberCompatible.At(M, atlasChart)))
				pulledBack := b.Have(
					"at y the c component of a k-form is the pullback of its a component",
					Statement{
						Binders:    "∀θ:(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real).",
						Hypotheses: []string{"manifold_form_on(M, k, θ)"},
						Conclusion: "θ(c, y) = " +
							"vec_form_pullback⟨M.dim, M.dim⟩(«overlap»(c, a), k, «transition»(c, a), θ(a), y)",
					},
					Derive(func(p *Argument) {
						θ := p.FixAs[form]("θ")
						θForm := p.Assume()
						p.Show(
							"the overlap equation of θ between c and a, read at y in the overlap",
							By(
								given,
								through,
								aCompatible,
								θForm,
								FormOverlap.At(M, k, θ, c, atlasChart),
								functions.NormalizeOnIn.At(
									p.TermAs[Set[point]]("«overlap»(c, a)"),
									p.TermAs[Fun[Fun2[Nat, Nat, Real], Real]]("λP:(num → num → real). &0"),
									p.TermAs[Fun2[point, Fun2[Nat, Nat, Real], Real]]("θ(c)"),
									y)))
					}))
				b.Show(
					"ω and η have one component on the atlas chart a, so one pullback of it",
					By(pulledBack.At(ω), pulledBack.At(η), ωForm, ηForm, through, agree.At(atlasChart)))
			}))
		a.Do(Funext())
		c := a.FixAs[chart]("c")
		y := a.FixAs[point]("y")
		a.FixAs[Fun2[Nat, Nat, Real]]("P")
		a.Cases(a.Term("compatible_chart(M, c)"))
		a.When(
			"c is a compatible chart",
			func(b *Argument, compatible Fact) {
				b.Cases(b.Term("y ∈ «chart image»(c)"))
				b.When(
					"y is a coordinate of c, where the two forms agree",
					func(d *Argument, inImage Fact) {
						d.Show(
							"the agreement on the chart image, at y",
							By(Normalized, onImage.At(c, y), compatible, inImage))
					})
				b.Otherwise(
					"y is no coordinate of c, where both forms vanish",
					func(d *Argument, outside Fact) {
						components := d.Have(
							"the c components of ω and η are k-forms on the chart image",
							"vec_form_on⟨M.dim⟩(«chart image»(c), k, ω(c)) ∧ vec_form_on⟨M.dim⟩(«chart image»(c), k, η(c))",
							By(compatible, ωForm, ηForm, FormComponent.At(M, k, ω, c), FormComponent.At(M, k, η, c)))
						d.Show(
							"a Euclidean form is zero off its domain",
							By(outside, components, vec_form.FormOnDef))
					})
			})
		a.Otherwise(
			"c is not a compatible chart, where both components are the zero form",
			func(b *Argument, incompatible Fact) {
				zeros := b.Have(
					"both components are the zero form",
					"ω(c) = «zero» ∧ η(c) = «zero»",
					By(incompatible, ωForm, ηForm, FormVanishesOff.At(M, k, ω, c), FormVanishesOff.At(M, k, η, c)))
				b.Show(
					"so both values at y are zero",
					By(zeros))
			})
	}),
})}

// TransitionPullbackCompose — let φ be, on the overlap of charts d and e, the
// pullback of a form σ on e's coordinate image. At a point where a chart c
// overlaps both d and e, pulling φ back from d to c is then pulling σ back
// from e to c. On the common overlap W of c with d and with e each coordinate
// point is the c-image of one point of all three domains, so the transition
// from c to d lands in the overlap of d and e, where φ is σ pulled back, and
// the transition from d to e after it is the transition from c to e.
// vec_form.PullbackLocalFactor then identifies the two pullbacks on W, which
// contains the point.
var TransitionPullbackCompose = transitionPullbackComposeThm{family.Add(registry.ProofEntry{
	Name: "TransitionPullbackCompose",
	Key:  "prop_69350acd3382d1dc",
	Build: family.Theorem(Statement{
		Binders: "∀M:smooth_manifold_on(A). " +
			"∀k:num. " +
			"∀c d e:prod(set(A), A → num → real). " +
			"∀φ σ:((num → real) → (num → num → real) → real). " +
			"∀y:(num → real).",
		Hypotheses: []string{
			"compatible_chart(M, c)",
			"compatible_chart(M, d)",
			"compatible_chart(M, e)",
			"vec_form_on⟨M.dim⟩(«chart image»(e), k, σ)",
			"normalize_on(«overlap»(d, e), λP:(num → num → real). &0, φ) = «σ in d»",
			"y ∈ «overlap»(c, d)",
			"y ∈ «overlap»(c, e)",
		},
		Conclusion: "vec_form_pullback⟨M.dim, M.dim⟩(«overlap»(c, d), k, «transition»(c, d), φ, y) = " +
			"vec_form_pullback⟨M.dim, M.dim⟩(«overlap»(c, e), k, «transition»(c, e), σ, y)",
		Abbrev: Abbrev{
			{Name: "σ in d", Text: "vec_form_pullback⟨M.dim, M.dim⟩(«overlap»(d, e), " +
				"    k, " +
				"    «transition»(d, e), " +
				"    σ)"},
		},
	}, func(
		a *Argument,
		manifold Fact,
		k *Expr[Nat],
		c, d, e *Expr[Prod[Set[A], Fun2[A, Nat, Real]]],
		φ, σ *Arrow2[Fun[Nat, Real], Fun2[Nat, Nat, Real], Real],
		y *Expr[Fun[Nat, Real]],
		cCompatible, dCompatible, eCompatible, form, pulledBack, inCD, inCE Fact,
	) {
		type point = Fun[Nat, Real]
		M := a.TermAs[smooth_manifold.ManifoldOps[A]]("M")
		n := a.TermAs[Nat]("M.dim")
		atlas := smooth_manifold.SmoothManifoldAtlas.Read(manifold)
		overlapCD := a.TermAs[Set[point]]("«overlap»(c, d)")
		overlapCE := a.TermAs[Set[point]]("«overlap»(c, e)")
		overlapDE := a.TermAs[Set[point]]("«overlap»(d, e)")
		toD := a.VecFunAt[Real](n, n, "«transition»(c, d)")
		toE := a.VecFunAt[Real](n, n, "«transition»(c, e)")
		dToE := a.VecFunAt[Real](n, n, "«transition»(d, e)")

		cdOverlap := a.Have(
			"the overlap of c with d is open, and the transition from c to d is smooth on it",
			"«overlap»(c, d) ∈ euclidean_topology(M.dim) ∧ "+
				"vec_smooth_map_on⟨M.dim, M.dim⟩(«overlap»(c, d), «transition»(c, d))",
			By(
				atlas,
				cCompatible,
				dCompatible,
				smooth_manifold.CompatibleTransition.At(M, c, d),
				smooth_manifold.CompatibleTransitionSmooth.At(M, c, d)))
		deOverlap := a.Have(
			"so are the overlap of d with e and the transition from d to e",
			"«overlap»(d, e) ∈ euclidean_topology(M.dim) ∧ "+
				"vec_smooth_map_on⟨M.dim, M.dim⟩(«overlap»(d, e), «transition»(d, e))",
			By(
				atlas,
				dCompatible,
				eCompatible,
				smooth_manifold.CompatibleTransition.At(M, d, e),
				smooth_manifold.CompatibleTransitionSmooth.At(M, d, e)))
		ceOpen := a.Have(
			"and the overlap of c with e is open",
			"«overlap»(c, e) ∈ euclidean_topology(M.dim)",
			By(atlas, cCompatible, eCompatible, smooth_manifold.CompatibleTransition.At(M, c, e)))
		W, WDef := a.LetAs[Set[point]]("W", "«overlap»(c, d) ∩ «overlap»(c, e)")
		WOpen := a.Have(
			"the common overlap W is open",
			"W ∈ euclidean_topology(M.dim)",
			By(
				Normalized,
				WDef,
				cdOverlap,
				ceOpen,
				euclidean_topology.EuclideanTopology.At(n),
				topological_space.InterOpen.At(
					a.TermAs[Set[Set[point]]]("euclidean_topology(M.dim)"), overlapCD, overlapCE)))
		inside := a.Have(
			"W lies in both overlaps, and y lies in W",
			"W ⊆ «overlap»(c, d) ∧ W ⊆ «overlap»(c, e) ∧ y ∈ W",
			BySets(WDef, inCD, inCE))
		cInjective := a.Have(
			"c is one-to-one on its domain",
			"injective_on(fst(c), snd(c))",
			By(cCompatible, smooth_manifold.CompatibleChartInjective.At(M, c)))
		dInjective := a.Have(
			"and so is d",
			"injective_on(fst(d), snd(d))",
			By(dCompatible, smooth_manifold.CompatibleChartInjective.At(M, d)))
		trace := a.Have(
			"on W the transition from c to e passes through d-coordinates",
			Statement{
				Binders:    "∀z:(num → real).",
				Hypotheses: []string{"z ∈ W"},
				Conclusion: "«transition»(c, d)(z) ∈ «overlap»(d, e) ∧ " +
					"«transition»(d, e)(«transition»(c, d)(z)) = «transition»(c, e)(z)",
			},
			Derive(func(b *Argument) {
				b.FixAs[point]("z")
				inW := b.Assume()
				w, inCAndD := b.ObtainAs[A](
					"z is the c-coordinates of a point w of the domains of c and d",
					"∃w:A. z = snd(c, w) ∧ w ∈ fst(c) ∧ w ∈ fst(d)",
					BySets(WDef, inW))
				_, inCAndE := b.ObtainAs[A](
					"and of a point v of the domains of c and e",
					"∃v:A. z = snd(c, v) ∧ v ∈ fst(c) ∧ v ∈ fst(e)",
					BySets(WDef, inW))
				same := b.Have(
					"c is one-to-one on its domain, so v is w",
					"v = w",
					By(cInjective, inCAndD, inCAndE, functions.InjectiveOnDef))
				atW := b.Have(
					"each transition reads w in its target chart",
					"«transition»(c, d)(z) = snd(d, w) ∧ "+
						"«transition»(c, e)(z) = snd(e, w) ∧ "+
						"«transition»(d, e)(snd(d, w)) = snd(e, w)",
					By(
						Normalized,
						same,
						cInjective,
						dInjective,
						inCAndD,
						inCAndE,
						smooth_manifold.TransitionAtChartPoint.At(c, d, w),
						smooth_manifold.TransitionAtChartPoint.At(d, e, w),
						smooth_manifold.TransitionAtChartPoint.At(c, e, w)))
				b.Show(
					"w lies in the domains of d and e, so its d-coordinates lie in their overlap",
					BySets(same, inCAndD, inCAndE, atW))
			}))
		onlyOnOverlap := a.Have(
			"on W the transition from c to d lands in the overlap of d and e, where φ is σ pulled back",
			"vec_form_pullback⟨M.dim, M.dim⟩(W, k, «transition»(c, d), φ) = "+
				"vec_form_pullback⟨M.dim, M.dim⟩(W, k, «transition»(c, d), «σ in d»)",
			By(trace, pulledBack, vec_form.PullbackNormalizeTarget.At(k, W, overlapDE, toD, φ)))
		composite := a.Have(
			"on W, pulling σ back to d and then to c is pulling it back along the transition from c to e",
			"normalize_on(W, "+
				"    λP:(num → num → real). &0, "+
				"    vec_form_pullback⟨M.dim, M.dim⟩(W, k, «transition»(c, d), «σ in d»)) = "+
				"vec_form_pullback⟨M.dim, M.dim⟩(W, k, «transition»(c, e), σ)",
			By(
				WOpen,
				cdOverlap,
				deOverlap,
				inside,
				trace,
				form,
				set_order.SubsetRefl.At(W),
				vec_smooth.VecSmoothMapSubset.At(overlapCD, W, toD),
				vec_form.PullbackLocalFactor.At(
					k, W, overlapDE, W, a.TermAs[Set[point]]("«chart image»(e)"), toD, dToE, toE, σ)))
		direct := a.Have(
			"and the pullback of σ over the overlap of c with e is its pullback over W there",
			"normalize_on(W, "+
				"    λP:(num → num → real). &0, "+
				"    vec_form_pullback⟨M.dim, M.dim⟩(«overlap»(c, e), k, «transition»(c, e), σ)) = "+
				"vec_form_pullback⟨M.dim, M.dim⟩(W, k, «transition»(c, e), σ)",
			By(WOpen, inside, vec_form.PullbackRestrict.At(k, overlapCE, W, toE, toE, σ)))
		restricted := a.Have(
			"and the pullback of φ over the overlap of c with d is its pullback over W there",
			"normalize_on(W, "+
				"    λP:(num → num → real). &0, "+
				"    vec_form_pullback⟨M.dim, M.dim⟩(«overlap»(c, d), k, «transition»(c, d), φ)) = "+
				"vec_form_pullback⟨M.dim, M.dim⟩(W, k, «transition»(c, d), φ)",
			By(WOpen, inside, vec_form.PullbackRestrict.At(k, overlapCD, W, toD, toD, φ)))
		zero := a.TermAs[Fun[Fun2[Nat, Nat, Real], Real]]("λP:(num → num → real). &0")
		a.Show(
			"y lies in W, where the two pullbacks agree",
			By(
				restricted,
				onlyOnOverlap,
				composite,
				direct,
				inside,
				functions.NormalizeOnIn.At(
					W,
					zero,
					a.TermAs[Fun2[point, Fun2[Nat, Nat, Real], Real]](
						"vec_form_pullback⟨M.dim, M.dim⟩(«overlap»(c, d), k, «transition»(c, d), φ)"),
					y),
				functions.NormalizeOnIn.At(
					W,
					zero,
					a.TermAs[Fun2[point, Fun2[Nat, Nat, Real], Real]](
						"vec_form_pullback⟨M.dim, M.dim⟩(«overlap»(c, e), k, «transition»(c, e), σ)"),
					y),
				functions.NormalizeOnIn.At(
					W,
					zero,
					a.TermAs[Fun2[point, Fun2[Nat, Nat, Real], Real]](
						"vec_form_pullback⟨M.dim, M.dim⟩(W, k, «transition»(c, d), «σ in d»)"),
					y)))
	}),
})}

// FormAtlasExtension — Euclidean k-forms on the coordinate images of the
// original atlas charts that agree by pullback on every overlap extend to one
// manifold k-form, and to only one. At a point y of a compatible chart c choose
// an atlas chart χ(c, y) overlapping c at y, and let the c component of ω read,
// at y, the pullback of that chart's form; incompatible charts and points off
// the chart image read zero. On the overlap of c with any atlas chart a this
// component is then the pullback of h(a), whichever chart was chosen at each
// point: the chosen chart's form is h(a) pulled back on its overlap with a, and
// TransitionPullbackCompose carries that through c. This local formula makes
// each component a form (vec_form.FormLocal, vec_form.PullbackForm), gives the
// overlap equations between any two compatible charts (TransitionPullbackCompose
// again), and returns h on the atlas; FormExt gives uniqueness.
var FormAtlasExtension = formAtlasExtensionThm{family.Add(registry.ProofEntry{
	Name: "FormAtlasExtension",
	Key:  "prop_da1513e5f91263f7",
	Reading: "The supplied family is constrained only at original atlas members. Its other " +
		"components may be arbitrary; the extended form is zero on all incompatible charts and " +
		"outside each compatible coordinate image. Covering is essential to existence and uniqueness.",
	Build: family.Theorem(Statement{
		Binders: "∀M:smooth_manifold_on(A). " +
			"∀k:num. " +
			"∀h:(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real).",
		Hypotheses: []string{
			"∀c:prod(set(A), A → num → real). c ∈ M.atlas ⇒ vec_form_on⟨M.dim⟩(«chart image»(c), k, h(c))",
			"∀c d:prod(set(A), A → num → real). " +
				"    c ∈ M.atlas ∧ d ∈ M.atlas ⇒ " +
				"    normalize_on(«overlap»(c, d), λP:(num → num → real). &0, h(c)) = " +
				"    vec_form_pullback⟨M.dim, M.dim⟩(«overlap»(c, d), k, «transition»(c, d), h(d))",
		},
		Conclusion: "∃ω:(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real). " +
			"    manifold_form_on(M, k, ω) ∧ " +
			"    (∀c:prod(set(A), A → num → real). c ∈ M.atlas ⇒ ω(c) = h(c)) ∧ " +
			"    (∀η:(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real). " +
			"        manifold_form_on(M, k, η) ∧ " +
			"        (∀c:prod(set(A), A → num → real). c ∈ M.atlas ⇒ η(c) = h(c)) ⇒ " +
			"        η = ω)",
	}, func(
		a *Argument,
		manifold Fact,
		k *Expr[Nat],
		h *Expr[Fun3[Prod[Set[A], Fun2[A, Nat, Real]], Fun[Nat, Real], Fun2[Nat, Nat, Real], Real]],
		forms, agree Fact,
	) {
		type chart = Prod[Set[A], Fun2[A, Nat, Real]]
		type point = Fun[Nat, Real]
		type euclideanForm = Fun2[point, Fun2[Nat, Nat, Real], Real]
		type form = Fun3[chart, point, Fun2[Nat, Nat, Real], Real]
		M := a.TermAs[smooth_manifold.ManifoldOps[A]]("M")
		n := a.TermAs[Nat]("M.dim")
		atlas := smooth_manifold.SmoothManifoldAtlas.Read(manifold)
		zero := a.TermAs[Fun[Fun2[Nat, Nat, Real], Real]]("λP:(num → num → real). &0")

		_, χDef := a.LetAs[Fun2[chart, point, chart]](
			"χ",
			"λc:prod(set(A), A → num → real). λy:(num → real). εa:prod(set(A), A → num → real). "+
				"    a ∈ M.atlas ∧ y ∈ «overlap»(c, a)")
		chosen := a.Have(
			"at a point y of a compatible chart's image, χ(c, y) is an atlas chart overlapping c at y",
			Statement{
				Binders:    "∀c:prod(set(A), A → num → real). ∀y:(num → real).",
				Hypotheses: []string{"compatible_chart(M, c)", "y ∈ «chart image»(c)"},
				Conclusion: "χ(c, y) ∈ M.atlas ∧ y ∈ «overlap»(c, χ(c, y))",
			},
			Derive(func(b *Argument) {
				c := b.FixAs[chart]("c")
				y := b.FixAs[point]("y")
				given := b.Assume()
				b.Show(
					"an atlas chart overlaps c at y, so the chosen one does",
					χDef.Rw(),
					By(atlas, given, AtlasChartOverlapsAt.At(M, c, y)))
			}))
		ω, ωDef := a.LetAs[form](
			"ω",
			"λc:prod(set(A), A → num → real). λy:(num → real). λP:(num → num → real). "+
				"    COND(compatible_chart(M, c) ∧ y ∈ «chart image»(c), "+
				"        vec_form_pullback⟨M.dim, M.dim⟩(«overlap»(c, χ(c, y)), "+
				"            k, "+
				"            «transition»(c, χ(c, y)), "+
				"            h(χ(c, y)), "+
				"            y, "+
				"            P), "+
				"        &0)")
		atPoint := a.Have(
			"at a point y of a compatible chart's image, ω reads "+
				"the pullback from an atlas chart overlapping c at y",
			Statement{
				Binders:    "∀c:prod(set(A), A → num → real). ∀y:(num → real).",
				Hypotheses: []string{"compatible_chart(M, c)", "y ∈ «chart image»(c)"},
				Conclusion: "∃a:prod(set(A), A → num → real). " +
					"    a ∈ M.atlas ∧ " +
					"    y ∈ «overlap»(c, a) ∧ " +
					"    ω(c, y) = vec_form_pullback⟨M.dim, M.dim⟩(«overlap»(c, a), k, «transition»(c, a), h(a), y)",
			},
			Derive(func(b *Argument) {
				c := b.FixAs[chart]("c")
				y := b.FixAs[point]("y")
				given := b.Assume()
				b.Take(b.TermAs[chart]("χ(c, y)"))
				b.Show(
					"it is χ(c, y), through which ω is defined at y",
					By(given, chosen.At(c, y), ωDef))
			}))
		normalized := a.Have(
			"off its chart image every component of ω is zero",
			"∀c:prod(set(A), A → num → real). "+
				"    normalize_on(«chart image»(c), λP:(num → num → real). &0, ω(c)) = ω(c)",
			By(ωDef, functions.NormalizeOnDef))
		pulledBack := a.Have(
			"on its overlap with an atlas chart a, a compatible component of ω is the pullback of h(a)",
			Statement{
				Binders:    "∀c a:prod(set(A), A → num → real).",
				Hypotheses: []string{"compatible_chart(M, c)", "a ∈ M.atlas"},
				Conclusion: "normalize_on(«overlap»(c, a), λP:(num → num → real). &0, ω(c)) = " +
					"vec_form_pullback⟨M.dim, M.dim⟩(«overlap»(c, a), k, «transition»(c, a), h(a))",
			},
			Derive(func(b *Argument) {
				c := b.FixAs[chart]("c")
				atlasChart := b.FixAs[chart]("a")
				given := b.Assume()
				overlap := b.TermAs[Set[point]]("«overlap»(c, a)")
				toA := b.VecFunAt[Real](n, n, "«transition»(c, a)")
				hA := b.TermAs[euclideanForm]("h(a)")
				aCompatible := b.Have(
					"a is compatible",
					"compatible_chart(M, a)",
					By(given, atlas, smooth_manifold.AtlasMemberCompatible.At(M, atlasChart)))
				pointwise := b.Have(
					"at a point z of the overlap ω reads the pullback from "+
						"an atlas chart e through z, which is the pullback from a",
					Statement{
						Binders:    "∀z:(num → real).",
						Hypotheses: []string{"z ∈ «overlap»(c, a)"},
						Conclusion: "ω(c, z) = " +
							"vec_form_pullback⟨M.dim, M.dim⟩(«overlap»(c, a), k, «transition»(c, a), h(a), z)",
					},
					Derive(func(p *Argument) {
						z := p.FixAs[point]("z")
						inOverlap := p.Assume()
						inImage := p.Have(
							"z lies in the chart image of c",
							"z ∈ «chart image»(c)",
							BySets(inOverlap))
						e, atZ := p.UnpackAs[chart](GroupPremises(given, inImage, atPoint.At(c, z)), "e")
						parts := p.Conjuncts(
							atZ,
							"e is an atlas chart",
							"e overlaps c at z",
							"ω reads the pullback from e at z")
						eCompatible := p.Have(
							"e is compatible",
							"compatible_chart(M, e)",
							By(parts[0], atlas, smooth_manifold.AtlasMemberCompatible.At(M, e)))
						eFromA := p.Have(
							"h(e) is h(a) pulled back on the overlap of e and a",
							"normalize_on(«overlap»(e, a), λP:(num → num → real). &0, h(e)) = "+
								"vec_form_pullback⟨M.dim, M.dim⟩(«overlap»(e, a), k, «transition»(e, a), h(a))",
							By(parts[0], given, agree.At(e, atlasChart)))
						throughE := p.Have(
							"so at z, pulling h(e) back from e is pulling h(a) back from a",
							"vec_form_pullback⟨M.dim, M.dim⟩(«overlap»(c, e), k, «transition»(c, e), h(e), z) = "+
								"vec_form_pullback⟨M.dim, M.dim⟩(«overlap»(c, a), k, «transition»(c, a), h(a), z)",
							By(
								manifold,
								given,
								eCompatible,
								aCompatible,
								forms.At(atlasChart),
								eFromA,
								parts[1],
								inOverlap,
								TransitionPullbackCompose.At(M, k, c, e, atlasChart, p.TermAs[euclideanForm]("h(e)"), hA, z)))
						p.Show(
							"ω reads the pullback from e at z, which is the pullback from a",
							By(parts[2], throughE))
					}))
				b.Show(
					"both sides vanish off the open overlap and agree on it",
					By(
						pointwise,
						atlas,
						given,
						aCompatible,
						smooth_manifold.CompatibleTransition.At(M, c, atlasChart),
						// read at V = U, PullbackRestrict says the pullback vanishes off the overlap
						set_order.SubsetRefl.At(overlap),
						vec_form.PullbackRestrict.At(k, overlap, overlap, toA, toA, hA),
						functions.NormalizeOnEqIff.At(
							overlap,
							zero,
							b.TermAs[euclideanForm]("ω(c)"),
							b.TermAs[euclideanForm](
								"vec_form_pullback⟨M.dim, M.dim⟩(«overlap»(c, a), k, «transition»(c, a), h(a))"))))
			}))
		componentForms := a.Have(
			"each compatible component of ω is a form on its chart image",
			Statement{
				Binders:    "∀c:prod(set(A), A → num → real).",
				Hypotheses: []string{"compatible_chart(M, c)"},
				Conclusion: "vec_form_on⟨M.dim⟩(«chart image»(c), k, ω(c))",
			},
			Derive(func(b *Argument) {
				c := b.FixAs[chart]("c")
				compatible := b.Assume()
				near := b.Have(
					"each point y of the chart image has a neighbourhood, its overlap "+
						"with an atlas chart a, where ω(c) is the pullback of the form h(a)",
					Statement{
						Binders:    "∀y:(num → real).",
						Hypotheses: []string{"y ∈ «chart image»(c)"},
						Conclusion: "∃V:set(num → real). " +
							"    y ∈ V ∧ " +
							"    V ⊆ «chart image»(c) ∧ " +
							"    vec_form_on⟨M.dim⟩(V, k, normalize_on(V, λP:(num → num → real). &0, ω(c)))",
					},
					Derive(func(p *Argument) {
						y := p.FixAs[point]("y")
						inImage := p.Assume()
						atlasChart, atY := p.UnpackAs[chart](GroupPremises(compatible, inImage, atPoint.At(c, y)), "a")
						parts := p.Conjuncts(
							atY,
							"a is an atlas chart",
							"a overlaps c at y",
							"ω reads the pullback from a at y")
						overlap := p.TermAs[Set[point]]("«overlap»(c, a)")
						toA := p.VecFunAt[Real](n, n, "«transition»(c, a)")
						aCompatible := p.Have(
							"a is compatible",
							"compatible_chart(M, a)",
							By(parts[0], atlas, smooth_manifold.AtlasMemberCompatible.At(M, atlasChart)))
						into := p.Have(
							"the transition from c to a carries the overlap into the chart image of a",
							"∀z:(num → real). z ∈ «overlap»(c, a) ⇒ «transition»(c, a)(z) ∈ «chart image»(a)",
							Derive(func(q *Argument) {
								q.FixAs[point]("z")
								inOverlap := q.Assume()
								landed := q.Have(
									"as a diffeomorphism of the two overlaps it carries z into the overlap read from a",
									"«transition»(c, a)(z) ∈ «overlap»(a, c)",
									By(
										inOverlap,
										atlas,
										compatible,
										aCompatible,
										smooth_manifold.CompatibleTransition.At(M, c, atlasChart),
										vec_smooth.DiffeomorphicMapDef.At(overlap, q.TermAs[Set[point]]("«overlap»(a, c)"), toA)))
								q.Show(
									"which lies in the chart image of a",
									BySets(landed))
							}))
						inside := p.Have(
							"the overlap lies in the chart image of c",
							"«overlap»(c, a) ⊆ «chart image»(c)",
							BySets())
						transition := p.Have(
							"the overlap is open, and the transition from c to a is smooth on it",
							"«overlap»(c, a) ∈ euclidean_topology(M.dim) ∧ "+
								"vec_smooth_map_on⟨M.dim, M.dim⟩(«overlap»(c, a), «transition»(c, a))",
							By(
								atlas,
								compatible,
								aCompatible,
								smooth_manifold.CompatibleTransition.At(M, c, atlasChart),
								smooth_manifold.CompatibleTransitionSmooth.At(M, c, atlasChart)))
						pulledForm := p.Have(
							"so the pullback of the form h(a) along it is a form on the overlap",
							"vec_form_on⟨M.dim⟩(«overlap»(c, a), "+
								"    k, "+
								"    vec_form_pullback⟨M.dim, M.dim⟩(«overlap»(c, a), k, «transition»(c, a), h(a)))",
							By(
								transition,
								into,
								parts[0],
								forms.At(atlasChart),
								vec_form.PullbackForm.At(
									k,
									overlap,
									p.TermAs[Set[point]]("«chart image»(a)"),
									toA,
									p.TermAs[euclideanForm]("h(a)"))))
						p.Take(overlap)
						p.Show(
							"on the overlap ω(c) is that pullback",
							By(parts[1], inside, pulledForm, compatible, parts[0], pulledBack.At(c, atlasChart)))
					}))
				image := b.TermAs[Set[point]]("«chart image»(c)")
				b.Show(
					"a function that is a form near each point of the open chart image is a form there",
					By(
						near,
						compatible,
						normalized.At(c),
						smooth_manifold.CompatibleChartImage.At(M, c),
						vec_form.FormLocal.At(n, k, image, b.TermAs[euclideanForm]("ω(c)"))))
			}))
		incompatibleZero := a.Have(
			"each incompatible component of ω is zero",
			"∀c:prod(set(A), A → num → real). ¬compatible_chart(M, c) ⇒ ω(c) = «zero»",
			By(ωDef))
		compatibleOverlaps := a.Have(
			"the components of ω agree by pullback on every overlap of compatible charts",
			Statement{
				Binders:    "∀c d:prod(set(A), A → num → real).",
				Hypotheses: []string{"compatible_chart(M, c)", "compatible_chart(M, d)"},
				Conclusion: "normalize_on(«overlap»(c, d), λP:(num → num → real). &0, ω(c)) = " +
					"vec_form_pullback⟨M.dim, M.dim⟩(«overlap»(c, d), k, «transition»(c, d), ω(d))",
			},
			Derive(func(b *Argument) {
				c := b.FixAs[chart]("c")
				d := b.FixAs[chart]("d")
				compatible := b.Assume()
				overlap := b.TermAs[Set[point]]("«overlap»(c, d)")
				toD := b.VecFunAt[Real](n, n, "«transition»(c, d)")
				ωd := b.TermAs[euclideanForm]("ω(d)")
				pointwise := b.Have(
					"at a point y of the overlap ω reads the pullback from an "+
						"atlas chart e through y, and so does the pullback of ω(d)",
					Statement{
						Binders:    "∀y:(num → real).",
						Hypotheses: []string{"y ∈ «overlap»(c, d)"},
						Conclusion: "ω(c, y) = " +
							"vec_form_pullback⟨M.dim, M.dim⟩(«overlap»(c, d), k, «transition»(c, d), ω(d), y)",
					},
					Derive(func(p *Argument) {
						y := p.FixAs[point]("y")
						inOverlap := p.Assume()
						inImage := p.Have(
							"y lies in the chart image of c",
							"y ∈ «chart image»(c)",
							BySets(inOverlap))
						e, atY := p.UnpackAs[chart](GroupPremises(compatible, inImage, atPoint.At(c, y)), "e")
						parts := p.Conjuncts(
							atY,
							"e is an atlas chart",
							"e overlaps c at y",
							"ω reads the pullback from e at y")
						eCompatible := p.Have(
							"e is compatible",
							"compatible_chart(M, e)",
							By(parts[0], atlas, smooth_manifold.AtlasMemberCompatible.At(M, e)))
						dFromE := p.Have(
							"ω(d) is h(e) pulled back on the overlap of d and e",
							"normalize_on(«overlap»(d, e), λP:(num → num → real). &0, ω(d)) = "+
								"vec_form_pullback⟨M.dim, M.dim⟩(«overlap»(d, e), k, «transition»(d, e), h(e))",
							By(compatible, parts[0], pulledBack.At(d, e)))
						throughE := p.Have(
							"so at y, pulling ω(d) back from d is pulling h(e) back from e",
							"vec_form_pullback⟨M.dim, M.dim⟩(«overlap»(c, d), k, «transition»(c, d), ω(d), y) = "+
								"vec_form_pullback⟨M.dim, M.dim⟩(«overlap»(c, e), k, «transition»(c, e), h(e), y)",
							By(
								manifold,
								compatible,
								eCompatible,
								parts[0],
								forms.At(e),
								dFromE,
								inOverlap,
								parts[1],
								TransitionPullbackCompose.At(M, k, c, d, e, ωd, p.TermAs[euclideanForm]("h(e)"), y)))
						p.Show(
							"ω reads the pullback from e at y, which is the pullback of ω(d)",
							By(parts[2], throughE))
					}))
				b.Show(
					"both sides vanish off the open overlap and agree on it",
					By(
						pointwise,
						atlas,
						compatible,
						smooth_manifold.CompatibleTransition.At(M, c, d),
						// read at V = U, PullbackRestrict says the pullback vanishes off the overlap
						set_order.SubsetRefl.At(overlap),
						vec_form.PullbackRestrict.At(k, overlap, overlap, toD, toD, ωd),
						functions.NormalizeOnEqIff.At(
							overlap,
							zero,
							b.TermAs[euclideanForm]("ω(c)"),
							b.TermAs[euclideanForm](
								"vec_form_pullback⟨M.dim, M.dim⟩(«overlap»(c, d), k, «transition»(c, d), ω(d))"))))
			}))
		isForm := a.Have(
			"so ω is a k-form",
			"manifold_form_on(M, k, ω)",
			By(manifold, componentForms, incompatibleZero, compatibleOverlaps, FormOnDef.At(M, k, ω)))
		onAtlas := a.Have(
			"on an atlas chart ω is h",
			"∀c:prod(set(A), A → num → real). c ∈ M.atlas ⇒ ω(c) = h(c)",
			Derive(func(b *Argument) {
				c := b.FixAs[chart]("c")
				inAtlas := b.Assume()
				image := b.TermAs[Set[point]]("«chart image»(c)")
				identity := b.VecFunAt[Real](n, n, "λx:(num → real). x")
				hC := b.TermAs[euclideanForm]("h(c)")
				compatible := b.Have(
					"c is compatible",
					"compatible_chart(M, c)",
					By(inAtlas, atlas, smooth_manifold.AtlasMemberCompatible.At(M, c)))
				hNormalized := b.Have(
					"h(c) is its pullback along the identity, which vanishes off the chart image",
					"normalize_on(«chart image»(c), λP:(num → num → real). &0, h(c)) = h(c)",
					By(
						inAtlas,
						compatible,
						forms.At(c),
						smooth_manifold.CompatibleChartImage.At(M, c),
						set_order.SubsetRefl.At(image),
						vec_form.PullbackIdentity.At(n, k, image, hC),
						// read at V = U, PullbackRestrict says the pullback vanishes off the image
						vec_form.PullbackRestrict.At(k, image, image, identity, identity, hC)))
				self := b.Have(
					"the overlap of c with itself is its chart image",
					"«overlap»(c, c) = «chart image»(c)",
					BySets())
				b.Show(
					"on the chart image ω(c) and h(c) are both h(c) "+
						"pulled back from c to itself, and off it both vanish",
					By(normalized.At(c), hNormalized, self, compatible, inAtlas, pulledBack.At(c, c), agree.At(c, c)))
			}))
		unique := a.Have(
			"a k-form that is h on the atlas agrees there with ω, so is ω",
			Statement{
				Binders: "∀η:(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real).",
				Hypotheses: []string{
					"manifold_form_on(M, k, η)",
					"∀c:prod(set(A), A → num → real). c ∈ M.atlas ⇒ η(c) = h(c)",
				},
				Conclusion: "η = ω",
			},
			Derive(func(b *Argument) {
				η := b.FixAs[form]("η")
				given := b.Assume()
				b.Show(
					"two k-forms agreeing on the atlas are equal",
					By(given, isForm, onAtlas, FormExt.At(M, k, η, ω)))
			}))
		a.Take(ω)
		a.Show(
			"ω is a k-form that is h on the atlas, and the only one",
			By(isForm, onAtlas, unique))
	}),
})}
