// Functions are exactly the 0-forms: the 0-form of a smooth function is a form of
// degree 0 that reads the function in every compatible chart, and every form of
// degree 0 is the 0-form of exactly one smooth function, normalized to zero off
// the carrier. Weighting a form by a function is wedging it with the function's
// 0-form, so a smooth weight keeps a form a form.

package differential_form

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/manifold/smooth_manifold"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_form"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_smooth"
	"github.com/euc-ai/xugo/library/registry"
)

// FunctionFormInChart — read through a compatible chart c at the coordinates
// of a point x of its domain, the 0-form of a function s is s(x), whatever
// the vectors: the chart is one-to-one on its domain, so it cancels against
// its inverse at x.
var FunctionFormInChart = functionFormInChartThm{family.Add(registry.ProofEntry{
	Name: "FunctionFormInChart",
	Key:  "prop_e780017fa221ed19",
	Build: family.Theorem(Statement{
		Binders: "∀M:manifold_ops(A). " +
			"∀s:(A → real). " +
			"∀c:prod(set(A), A → num → real). " +
			"∀x:A. " +
			"∀P:(num → num → real).",
		Hypotheses: []string{"compatible_chart(M, c)", "x ∈ fst(c)"},
		Conclusion: "manifold_function_form(M, s, c, snd(c, x), P) = s(x)",
	}, func(
		a *Argument,
		M *Expr[smooth_manifold.ManifoldOps[A]],
		s *Arrow[A, Real],
		c *Expr[Prod[Set[A], Fun2[A, Nat, Real]]],
		x *Expr[A],
		P *Expr[Fun2[Nat, Nat, Real]],
		compatible, inDomain Fact,
	) {
		injective := a.Have(
			"the chart c is one-to-one on its domain",
			"injective_on(fst(c), snd(c))",
			By(compatible, smooth_manifold.CompatibleChartInjective.At(M, c)))
		domain := a.TermAs[Set[A]]("fst(c)")
		chart := a.TermAs[Fun2[A, Nat, Real]]("snd(c)")
		a.Show(
			"the coordinates of x lie in the chart image, and the chart cancels against its inverse at x",
			Simp(Fwd(FunctionFormDef)),
			By(
				compatible,
				inDomain,
				injective,
				set_image.FunInImage.At(chart, domain, x),
				functions.InverseOnLeft.At(domain, chart, x)))
	}),
})}

// FunctionForm — the 0-form of a smooth function f on M is a zero-form.
// On a compatible chart it reads f through the chart on the open chart
// image, whatever the frame, and zero off it: a smooth coefficient in the
// normal form of a Euclidean zero-form (vec_form.FormZeroDegree). On any
// other chart it is zero by definition. On the overlap of two compatible
// charts, a point y is the c-coordinates of a point x of both domains;
// there the c component reads f(x), and the pullback of the d component
// reads the d component at the transition of y, the d-coordinates of x,
// which is f(x) again whatever the frame (FunctionFormInChart). Off the
// overlap both vanish.
var FunctionForm = functionFormThm{family.Add(registry.ProofEntry{
	Name: "FunctionForm",
	Key:  "prop_11dac8d0efed0ff",
	Build: family.Theorem(Statement{
		Binders:    "∀M:manifold_ops(A). ∀f:(A → real).",
		Hypotheses: []string{"smooth_manifold_function(M, f)"},
		Conclusion: "manifold_form_on(M, 0, manifold_function_form(M, f))",
	}, func(
		a *Argument,
		M *Expr[smooth_manifold.ManifoldOps[A]],
		f *Arrow[A, Real],
		smooth Fact,
	) {
		a.Show(
			"the 0-form of f meets the four clauses of a zero-form",
			Simp(Fwd(FormOnDef)),
			SplitConjAll(
				Case(
					"M is a smooth manifold",
					By(smooth, smooth_manifold.SmoothFunctionDef)),
				Case(
					"on a compatible chart the 0-form of f is a Euclidean zero-form",
					Derive(func(b *Argument) {
						c := b.FixAs[Prod[Set[A], Fun2[A, Nat, Real]]]("c")
						compatible := b.Assume()
						agree := b.Have(
							"at the empty frame, on the chart image, it is f read through the chart",
							Statement{
								Binders:    "∀y:(num → real).",
								Hypotheses: []string{"y ∈ «chart image»(c)"},
								Conclusion: "manifold_function_form(M, f, c, y, «empty frame») = f(«chart inverse»(c)(y))",
							},
							By(compatible, FunctionFormDef))
						throughChart := b.Have(
							"f read through the chart is smooth on the chart image",
							"vec_smooth_on⟨M.dim⟩(«chart image»(c), f ∘ «chart inverse»(c))",
							By(compatible, smooth, smooth_manifold.SmoothFunctionDef))
						coefficient := b.Have(
							"so its value at the empty frame is smooth on the open chart image",
							"vec_smooth_on⟨M.dim⟩(«chart image»(c), "+
								"    λy:(num → real). manifold_function_form(M, f, c, y, «empty frame»))",
							By(
								agree,
								compatible,
								throughChart,
								smooth_manifold.CompatibleChartImage.At(M, c),
								functions.ComposeApply,
								vec_smooth.SmoothCongruence.At(
									b.TermAs[Nat]("M.dim"),
									b.TermAs[Set[Fun[Nat, Real]]]("«chart image»(c)"),
									b.TermAs[Fun[Fun[Nat, Real], Real]]("f ∘ «chart inverse»(c)"),
									b.TermAs[Fun[Fun[Nat, Real], Real]](
										"λy:(num → real). manifold_function_form(M, f, c, y, «empty frame»)"))))
						normal := b.Have(
							"it is that value on the chart image, whatever the frame, and zero off it",
							"manifold_function_form(M, f, c) = "+
								"λy:(num → real). λP:(num → num → real). "+
								"    COND(y ∈ «chart image»(c), manifold_function_form(M, f, c, y, «empty frame»), &0)",
							By(compatible, FunctionFormDef))
						b.Show(
							"on an open set a smooth coefficient in that normal form is a Euclidean zero-form",
							By(normal, compatible, coefficient, smooth_manifold.CompatibleChartImage, vec_form.FormZeroDegree))
					})),
				Case(
					"on any other chart the 0-form of f is zero by definition",
					Derive(func(b *Argument) {
						b.FixAs[Prod[Set[A], Fun2[A, Nat, Real]]]("c")
						incompatible := b.Assume()
						b.Show(
							"the definition takes its zero branch off the compatible charts",
							By(incompatible, FunctionFormDef))
					})),
				Case(
					"on the overlap of two compatible charts the restricted "+
						"c component is the pullback of the d component",
					Derive(func(b *Argument) {
						c := b.FixAs[Prod[Set[A], Fun2[A, Nat, Real]]]("c")
						d := b.FixAs[Prod[Set[A], Fun2[A, Nat, Real]]]("d")
						compatible := b.Conjuncts(
							b.Assume(),
							"c is compatible",
							"d is compatible")
						cCompatible, dCompatible := compatible[0], compatible[1]
						b.Show(
							"the two sides agree at every point and frame",
							Funext(),
							Derive(func(e *Argument) {
								e.FixAs[Fun[Nat, Real]]("y")
								e.FixAs[Fun2[Nat, Nat, Real]]("P")
								e.Cases(e.TermAs[Bool]("y ∈ «overlap»(c, d)"))
								e.When(
									"at a point of the overlap both sides read f at the point over it",
									func(g *Argument, inOverlap Fact) {
										x, over := g.ObtainAs[A](
											"a point x of both domains with c-coordinates y",
											"∃x:A. x ∈ fst(c) ∧ x ∈ fst(d) ∧ y = snd(c, x)",
											BySets(inOverlap))
										point := g.Conjuncts(
											over,
											"x lies in the domain of c",
											"x lies in the domain of d",
											"y is the c-coordinates of x")
										inC, inD, coordinates := point[0], point[1], point[2]
										injective := g.Have(
											"the chart c is one-to-one on its domain",
											"injective_on(fst(c), snd(c))",
											By(cCompatible, smooth_manifold.CompatibleChartInjective.At(M, c)))
										g.Show(
											"read through c and through d, the 0-form of f is f(x)",
											CalcEq(
												Leg(
													g.Term("f(x)"),
													"on the overlap the c component reads f at x",
													By(coordinates, cCompatible, inC, inOverlap, functions.NormalizeOnIn, FunctionFormInChart)),
												FinalLeg(
													"the transition carries y to the d-coordinates of x, "+
														"where the d component reads f(x) whatever the frame",
													Simp(Fwd(vec_form.PullbackDef)),
													By(
														coordinates,
														dCompatible,
														injective,
														inC,
														inD,
														inOverlap,
														smooth_manifold.TransitionAtChartPoint.At(c, d, x),
														FunctionFormInChart))))
									})
								e.Otherwise(
									"off the overlap both sides vanish",
									Simp(Fwd(vec_form.PullbackDef), Fwd(functions.NormalizeOnDef)),
									Refl())
							}))
					})),
			))
	}),
})}

// ZeroFormInChart — in a compatible chart a zero-form takes, at every
// point of the chart image, its value at the empty frame, whatever the
// frame, and vanishes off the chart image: the chart component is a
// Euclidean zero-form on the open chart image, which is exactly this
// normal form (vec_form.FormZeroDegree).
var ZeroFormInChart = zeroFormInChartThm{family.Add(registry.ProofEntry{
	Name: "ZeroFormInChart",
	Key:  "prop_4170a53bcd213906",
	Build: family.Theorem(Statement{
		Binders: "∀M:manifold_ops(A). " +
			"∀ω:(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real). " +
			"∀c:prod(set(A), A → num → real). " +
			"∀y:(num → real). " +
			"∀P:(num → num → real).",
		Hypotheses: []string{"manifold_form_on(M, 0, ω)", "compatible_chart(M, c)"},
		Conclusion: "ω(c, y, P) = COND(y ∈ «chart image»(c), ω(c, y, «empty frame»), &0)",
	}, func(
		a *Argument,
		M *Expr[smooth_manifold.ManifoldOps[A]],
		ω *Expr[Fun3[Prod[Set[A], Fun2[A, Nat, Real]], Fun[Nat, Real], Fun2[Nat, Nat, Real], Real]],
		c *Expr[Prod[Set[A], Fun2[A, Nat, Real]]],
		y *Expr[Fun[Nat, Real]],
		P *Expr[Fun2[Nat, Nat, Real]],
		form, compatible Fact,
	) {
		coordinate := a.Have(
			"on the compatible chart c, ω is a Euclidean zero-form",
			"vec_form_on⟨M.dim⟩(«chart image»(c), 0, ω(c))",
			By(compatible, form, FormComponent.At(M, a.TermAs[Nat]("0"), ω, c)))
		open := a.Have(
			"the chart image of c is open",
			"«chart image»(c) ∈ euclidean_topology(M.dim)",
			By(compatible, smooth_manifold.CompatibleChartImage))
		a.Show(
			"a Euclidean zero-form on an open set is its value at the empty frame there and zero elsewhere",
			By(coordinate, open, vec_form.FormZeroDegree))
	}),
})}

// ZeroFormChartIndependent — a zero-form reads one value at a point x,
// whichever compatible charts around x it is read in and whatever the
// frames: the overlap equation at (c, d) makes the c component at the
// c-coordinates of x the d component at the transition of those
// coordinates, which are the d-coordinates of x, and a zero-form ignores
// the frame (ZeroFormInChart).
var ZeroFormChartIndependent = zeroFormChartIndependentThm{family.Add(registry.ProofEntry{
	Name: "ZeroFormChartIndependent",
	Key:  "prop_6c42e4dca2541c9",
	Build: family.Theorem(Statement{
		Binders: "∀M:manifold_ops(A). " +
			"∀ω:(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real). " +
			"∀c d:prod(set(A), A → num → real). " +
			"∀x:A. " +
			"∀P Q:(num → num → real).",
		Hypotheses: []string{
			"manifold_form_on(M, 0, ω)",
			"compatible_chart(M, c)",
			"compatible_chart(M, d)",
			"x ∈ fst(c)",
			"x ∈ fst(d)",
		},
		Conclusion: "ω(c, snd(c, x), P) = ω(d, snd(d, x), Q)",
	}, func(
		a *Argument,
		M *Expr[smooth_manifold.ManifoldOps[A]],
		ω *Expr[Fun3[Prod[Set[A], Fun2[A, Nat, Real]], Fun[Nat, Real], Fun2[Nat, Nat, Real], Real]],
		c, d *Expr[Prod[Set[A], Fun2[A, Nat, Real]]],
		x *Expr[A],
		P, Q *Expr[Fun2[Nat, Nat, Real]],
		form, compatibleC, compatibleD, inC, inD Fact,
	) {
		overlapEquation := a.Have(
			"on the overlap of c and d the c component of ω is the pullback of its d component",
			"normalize_on(«overlap»(c, d), λP:(num → num → real). &0, ω(c)) = "+
				"vec_form_pullback⟨M.dim, M.dim⟩(«overlap»(c, d), 0, «transition»(c, d), ω(d))",
			By(compatibleC, compatibleD, form, FormOverlap.At(M, a.TermAs[Nat]("0"), ω, c, d)))
		inOverlap := a.Have(
			"x lies in both domains, so its c-coordinates lie in the overlap",
			"snd(c, x) ∈ «overlap»(c, d)",
			BySets(
				inC,
				inD,
				set_image.FunInImage.At(
					a.TermAs[Fun2[A, Nat, Real]]("snd(c)"), a.TermAs[Set[A]]("fst(c) ∩ fst(d)"), x)))
		dCoordinates := a.TermAs[Fun[Nat, Real]]("snd(d, x)")
		inImage := a.Have(
			"and its d-coordinates lie in the chart image of d",
			"snd(d, x) ∈ «chart image»(d)",
			By(
				inD,
				set_image.FunInImage.At(a.TermAs[Fun2[A, Nat, Real]]("snd(d)"), a.TermAs[Set[A]]("fst(d)"), x)))
		injective := a.Have(
			"the chart c is one-to-one on its domain",
			"injective_on(fst(c), snd(c))",
			By(compatibleC, smooth_manifold.CompatibleChartInjective.At(M, c)))
		a.Show(
			"read through c and through d, ω has one value at x",
			CalcEq(
				Leg(
					a.Term(
						"vec_form_pullback⟨M.dim, M.dim⟩(«overlap»(c, d), 0, «transition»(c, d), ω(d), snd(c, x), P)"),
					"the c-coordinates of x lie in the overlap, where normalizing ω(c) leaves it as it is",
					By(
						inOverlap,
						overlapEquation,
						functions.NormalizeOnIn.At(
							a.TermAs[Set[Fun[Nat, Real]]]("«overlap»(c, d)"),
							a.TermAs[Fun[Fun2[Nat, Nat, Real], Real]]("λP:(num → num → real). &0"),
							a.TermAs[Fun2[Fun[Nat, Real], Fun2[Nat, Nat, Real], Real]]("ω(c)"),
							a.TermAs[Fun[Nat, Real]]("snd(c, x)")))),
				Leg(
					a.Term("ω(d, snd(d, x), «empty frame»)"),
					"the transition carries the c-coordinates of x to its "+
						"d-coordinates, where a zero-form ignores the frame",
					By(
						form,
						compatibleD,
						inOverlap,
						inImage,
						injective,
						inC,
						vec_form.PullbackDef,
						smooth_manifold.TransitionAtChartPoint.At(c, d, x),
						ZeroFormInChart)),
				FinalLeg(
					"a zero-form ignores the frame",
					By(form, compatibleD, inImage, ZeroFormInChart.At(M, ω, d, dCoordinates, Q)))))
	}),
})}

// FormZeroDegree — every zero-form is the 0-form of exactly one smooth
// function on M: at a point of the carrier ω reads one value in every
// compatible chart around it and every frame (ZeroFormChartIndependent),
// and off the carrier the value is zero; these values form a function f.
// Read through a chart, f is the chart component at the empty frame,
// smooth on the open chart image; its 0-form reads f back in every
// compatible chart (FunctionFormDef), so it is ω. A smooth g with 0-form
// ω reads g(x) = ω at the coordinates of x in a chart around x
// (FunctionFormInChart), which is f(x), and vanishes off the carrier.
var FormZeroDegree = formZeroDegreeThm{family.Add(registry.ProofEntry{
	Name: "FormZeroDegree",
	Key:  "prop_112a46801c9f3e83",
	Reading: "The unique scalar function is normalized off the base carrier. Without " +
		"that normalization zero-forms would not determine the unused exterior scalar " +
		"values. On an empty manifold every component is zero, including compatible " +
		"empty-domain components, and the unique scalar is the everywhere-zero function.",
	Build: family.Theorem(Statement{
		Binders: "∀M:manifold_ops(A). " +
			"∀ω:(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real).",
		Hypotheses: []string{"manifold_form_on(M, 0, ω)"},
		Conclusion: "∃f:(A → real). " +
			"    smooth_manifold_function(M, f) ∧ " +
			"    ω = manifold_function_form(M, f) ∧ " +
			"    (∀g:(A → real). smooth_manifold_function(M, g) ∧ ω = manifold_function_form(M, g) ⇒ g = f)",
	}, func(
		a *Argument,
		M *Expr[smooth_manifold.ManifoldOps[A]],
		ω *Expr[Fun3[Prod[Set[A], Fun2[A, Nat, Real]], Fun[Nat, Real], Fun2[Nat, Nat, Real], Real]],
		form Fact,
	) {
		emptyFrame := a.TermAs[Fun2[Nat, Nat, Real]]("«empty frame»")
		zero := a.TermAs[Nat]("0")
		manifold := a.Have(
			"M is a smooth manifold",
			"smooth_manifold_on(M)",
			By(form, FormManifold.At(M, zero, ω)))
		atlas := smooth_manifold.SmoothManifoldAtlas.Read(manifold)
		values := a.Have(
			"at each point ω reads one value in every compatible chart around it, zero off the carrier",
			"∀x:A. ∃v:real. "+
				"    (∀c:prod(set(A), A → num → real). ∀P:(num → num → real). "+
				"        compatible_chart(M, c) ∧ x ∈ fst(c) ⇒ ω(c, snd(c, x), P) = v) ∧ "+
				"    (x ∉ ⋃M.topology ⇒ v = &0)",
			Derive(func(b *Argument) {
				x := b.FixAs[A]("x")
				b.Cases(b.TermAs[Bool]("x ∈ ⋃M.topology"))
				b.When(
					"at a point of the carrier, take the value in a compatible chart around it",
					func(c *Argument, inCarrier Fact) {
						e, around := c.ObtainAs[Prod[Set[A], Fun2[A, Nat, Real]]](
							"a compatible chart e around x",
							"∃e:prod(set(A), A → num → real). compatible_chart(M, e) ∧ x ∈ fst(e)",
							By(atlas, inCarrier, smooth_manifold.CompatibleChartAround))
						c.Take(c.TermAs[Real]("ω(e, snd(e, x), «empty frame»)"))
						c.Show(
							"every compatible chart around x reads that value, whatever the frame",
							SplitConj(
								Case(
									"by the chart independence of a zero-form",
									Derive(func(g *Argument) {
										d := g.FixAs[Prod[Set[A], Fun2[A, Nat, Real]]]("c")
										P := g.FixAs[Fun2[Nat, Nat, Real]]("P")
										aroundD := g.Assume()
										g.Show(
											"c and e are compatible charts around x",
											By(aroundD, around, form, ZeroFormChartIndependent.At(M, ω, d, e, x, P, emptyFrame)))
									})),
								Case(
									"x lies in the carrier",
									By(inCarrier))))
					})
				b.Otherwise(
					"off the carrier no compatible chart contains x, so take zero",
					func(c *Argument, outside Fact) {
						c.Take(c.TermAs[Real]("&0"))
						c.Show(
							"chart domains are open, so they lie in the carrier",
							BySets(outside, smooth_manifold.CompatibleChartDomainOpen))
					})
			}))
		f, chosen := a.ObtainAs[Fun[A, Real]](
			"so the values form a function f",
			"∃f:(A → real). ∀x:A. "+
				"    (∀c:prod(set(A), A → num → real). ∀P:(num → num → real). "+
				"        compatible_chart(M, c) ∧ x ∈ fst(c) ⇒ ω(c, snd(c, x), P) = f(x)) ∧ "+
				"    (x ∉ ⋃M.topology ⇒ f(x) = &0)",
			By(values))
		overPoint := a.Have(
			"in a compatible chart, ω at a point y of the chart image is f at the point of the chart over y",
			Statement{
				Binders:    "∀c:prod(set(A), A → num → real). ∀y:(num → real). ∀P:(num → num → real).",
				Hypotheses: []string{"compatible_chart(M, c)", "y ∈ «chart image»(c)"},
				Conclusion: "ω(c, y, P) = f(«chart inverse»(c)(y))",
			},
			Derive(func(b *Argument) {
				b.FixAs[Prod[Set[A], Fun2[A, Nat, Real]]]("c")
				y := b.FixAs[Fun[Nat, Real]]("y")
				b.FixAs[Fun2[Nat, Nat, Real]]("P")
				given := b.Assume()
				domain := b.TermAs[Set[A]]("fst(c)")
				chart := b.TermAs[Fun2[A, Nat, Real]]("snd(c)")
				b.Show(
					"that point lies in the domain, and y is its coordinates",
					By(
						chosen.At(b.TermAs[A]("«chart inverse»(c)(y)")),
						given,
						functions.InverseOnIn.At(domain, chart, y),
						functions.InverseOnRight.At(domain, chart, y)))
			}))
		smooth := a.Have(
			"f is a smooth function on M",
			"smooth_manifold_function(M, f)",
			Simp(Fwd(smooth_manifold.SmoothFunctionDef)),
			SplitConj(
				Case(
					"M is a smooth manifold, and f vanishes off the carrier",
					By(chosen, manifold)),
				Case(
					"read through a compatible chart, f is the chart component at the empty frame",
					Derive(func(b *Argument) {
						c := b.FixAs[Prod[Set[A], Fun2[A, Nat, Real]]]("c")
						compatible := b.Assume()
						image := b.TermAs[Set[Fun[Nat, Real]]]("«chart image»(c)")
						component := b.Have(
							"the chart component at the empty frame is smooth on the chart image",
							"vec_smooth_on⟨M.dim⟩(«chart image»(c), λy:(num → real). ω(c, y, «empty frame»))",
							By(
								compatible,
								form,
								FormComponent.At(M, zero, ω, c),
								smooth_manifold.CompatibleChartImage,
								vec_form.FormZeroDegree))
						agree := b.Have(
							"on the chart image it agrees with f read through the chart",
							"∀y:(num → real). y ∈ «chart image»(c) ⇒ ω(c, y, «empty frame») = f(«chart inverse»(c)(y))",
							By(compatible, overPoint))
						b.Show(
							"so f read through c is smooth on the open chart image",
							By(
								agree,
								compatible,
								component,
								smooth_manifold.CompatibleChartImage.At(M, c),
								functions.ComposeApply,
								vec_smooth.SmoothCongruence.At(
									b.TermAs[Nat]("M.dim"),
									image,
									b.TermAs[Fun[Fun[Nat, Real], Real]]("λy:(num → real). ω(c, y, «empty frame»)"),
									b.TermAs[Fun[Fun[Nat, Real], Real]]("f ∘ «chart inverse»(c)"))))
					}))))
		represents := a.Have(
			"the 0-form of f is ω",
			"ω = manifold_function_form(M, f)",
			Funext(),
			Derive(func(b *Argument) {
				c := b.FixAs[Prod[Set[A], Fun2[A, Nat, Real]]]("c")
				y := b.FixAs[Fun[Nat, Real]]("y")
				P := b.FixAs[Fun2[Nat, Nat, Real]]("P")
				b.Cases(b.TermAs[Bool]("compatible_chart(M, c)"))
				b.Otherwise(
					"an incompatible chart carries zero in both",
					func(d *Argument, incompatible Fact) {
						d.Show(
							"ω vanishes on it, and the 0-form of f takes its zero branch",
							By(incompatible, form, FormVanishesOff.At(M, zero, ω, c), FunctionFormDef))
					})
				b.When(
					"on a compatible chart both read f at the point over y, or zero off the chart image",
					func(d *Argument, compatible Fact) {
						d.Cases(d.TermAs[Bool]("y ∈ «chart image»(c)"))
						d.When(
							"at a point of the chart image, ω reads f at the point of c over y",
							func(e *Argument, inImage Fact) {
								e.Show(
									"and so does the 0-form of f",
									By(compatible, inImage, overPoint.At(c, y, P), FunctionFormDef))
							})
						d.Otherwise(
							"off the chart image both vanish",
							func(e *Argument, outside Fact) {
								e.Show(
									"a zero-form vanishes off the chart image, and so does the 0-form of f",
									By(Normalized, outside, compatible, form, ZeroFormInChart.At(M, ω, c, y, P), FunctionFormDef))
							})
					})
			}))
		unique := a.Have(
			"a smooth function whose 0-form is ω is f",
			"∀g:(A → real). smooth_manifold_function(M, g) ∧ ω = manifold_function_form(M, g) ⇒ g = f",
			Derive(func(b *Argument) {
				g := b.FixAs[Fun[A, Real]]("g")
				represented := b.Assume()
				b.Show(
					"g and f agree at every point",
					Funext(),
					Derive(func(c *Argument) {
						x := c.FixAs[A]("x")
						c.Cases(c.TermAs[Bool]("x ∈ ⋃M.topology"))
						c.When(
							"at a point of the carrier both are ω read in a compatible chart around it",
							func(d *Argument, inCarrier Fact) {
								e, around := d.ObtainAs[Prod[Set[A], Fun2[A, Nat, Real]]](
									"a compatible chart e around x",
									"∃e:prod(set(A), A → num → real). compatible_chart(M, e) ∧ x ∈ fst(e)",
									By(atlas, inCarrier, smooth_manifold.CompatibleChartAround))
								d.Show(
									"the 0-form of g reads g(x) at the e-coordinates of x",
									By(chosen.At(x), around, represented, FunctionFormInChart.At(M, g, e, x, emptyFrame)))
							})
						c.Otherwise(
							"off the carrier both vanish",
							func(d *Argument, outside Fact) {
								d.Show(
									"a smooth function vanishes off the carrier, and so does f",
									By(outside, chosen.At(x), represented, smooth_manifold.SmoothFunctionDef))
							})
					}))
			}))
		a.Take(f)
		a.Show(
			"f is smooth, its 0-form is ω, and it is the only such function",
			By(smooth, represents, unique))
	}),
})}

// WeightAsWedge — weighting a k-form ω by any function f is wedging ω on the
// left with the 0-form of f. Off a compatible chart, and off its chart image,
// both sides are zero. At a point y of the chart image of a compatible chart c
// the wedge of the Euclidean forms there is the value of the 0-form of f at
// the empty frame times ω(c) (vec_form.WedgeZeroFormLeft), and that value is
// f at the point whose coordinates are y, the factor the weight multiplies by.
var WeightAsWedge = weightAsWedgeThm{family.Add(registry.ProofEntry{
	Name: "WeightAsWedge",
	Key:  "prop_3ffb1e2b5e73c854",
	Reading: "f need not be smooth: both sides are defined chart by chart for " +
		"any function, and they agree as families. Only ω must be a form, so that " +
		"the wedge's reading of ω at a block of the frame is ω at the whole frame.",
	Build: family.Theorem(Statement{
		Binders: "∀M:manifold_ops(A). " +
			"∀k:num. " +
			"∀f:(A → real). " +
			"∀ω:(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real).",
		Hypotheses: []string{"manifold_form_on(M, k, ω)"},
		Conclusion: "manifold_form_weight(M, f, ω) = " +
			"manifold_form_wedge(M, 0, k, manifold_function_form(M, f), ω)",
	}, func(
		a *Argument,
		M *Expr[smooth_manifold.ManifoldOps[A]],
		k *Expr[Nat],
		f *Arrow[A, Real],
		ω *Expr[Fun3[Prod[Set[A], Fun2[A, Nat, Real]], Fun[Nat, Real], Fun2[Nat, Nat, Real], Real]],
		form Fact,
	) {
		a.Show(
			"the two sides agree at every chart, point and frame",
			Funext(),
			Derive(func(b *Argument) {
				c := b.FixAs[Prod[Set[A], Fun2[A, Nat, Real]]]("c")
				b.FixAs[Fun[Nat, Real]]("y")
				P := b.FixAs[Fun2[Nat, Nat, Real]]("P")
				b.Cases(b.TermAs[Bool]("compatible_chart(M, c)"))
				b.Otherwise(
					"on an incompatible chart both sides are zero",
					func(d *Argument, incompatible Fact) {
						d.Show(
							"the weight and the wedge both vanish there",
							Simp(Fwd(WeightDef), Fwd(WedgeDef)),
							By(incompatible))
					})
				b.When(
					"on a compatible chart c",
					func(d *Argument, compatible Fact) {
						d.Cases(d.TermAs[Bool]("y ∈ «chart image»(c)"))
						d.Otherwise(
							"off the chart image both sides are zero",
							func(e *Argument, outside Fact) {
								e.Show(
									"the weight and the coordinate wedge both vanish there",
									Simp(Fwd(WeightDef), Fwd(WedgeDef), Fwd(vec_form.WedgeDef)),
									By(compatible, outside))
							})
						d.When(
							"at a point y of the chart image",
							func(e *Argument, inside Fact) {
								chartForm := e.Have(
									"ω reads a Euclidean k-form in c",
									"vec_form_on⟨M.dim⟩(«chart image»(c), k, ω(c))",
									By(form, compatible, FormComponent.At(M, k, ω, c)))
								image := e.TermAs[Set[Fun[Nat, Real]]]("«chart image»(c)")
								weight := e.TermAs[Fun2[Fun[Nat, Real], Fun2[Nat, Nat, Real], Real]](
									"manifold_function_form(M, f, c)")
								ωc := e.TermAs[Fun2[Fun[Nat, Real], Fun2[Nat, Nat, Real], Real]]("ω(c)")
								yVector := e.VecAt[Real](e.TermAs[Nat]("M.dim"), "y")
								e.Show(
									"both are f at the point with coordinates y times ω(c) at y",
									CalcEq(
										Leg(
											e.Term("f(«chart inverse»(c)(y)) * ω(c, y, P)"),
											"the weight multiplies ω(c) by f at the point with coordinates y",
											Simp(Fwd(WeightDef)),
											By(compatible, inside)),
										Leg(
											e.Term("manifold_function_form(M, f, c, y, «empty frame») * ω(c, y, P)"),
											"which is the 0-form of f at y, whatever the frame",
											Simp(Fwd(FunctionFormDef)),
											By(compatible, inside)),
										Leg(
											e.Term(
												"vec_form_wedge⟨M.dim⟩(«chart image»(c), 0, k, manifold_function_form(M, f, c), ω(c), y, P)"),
											"a 0-form wedged with the k-form ω(c) multiplies it by its value",
											By(inside, chartForm, vec_form.WedgeZeroFormLeft.At(k, image, weight, ωc, yVector, P))),
										FinalLeg(
											"the wedge of the manifold forms reads their components in the compatible chart c",
											Simp(Fwd(WedgeDef)),
											By(compatible))))
							})
					})
			}))
	}),
})}

// WeightForm — weighting a k-form by a smooth function gives a k-form: the
// weight is the wedge of the 0-form of the function with ω (WeightAsWedge),
// that 0-form is a form of degree 0 (FunctionForm), and the wedge of a 0-form
// with a k-form is a form of degree 0 + k = k (WedgeForm).
var WeightForm = weightFormThm{family.Add(registry.ProofEntry{
	Name: "WeightForm",
	Key:  "prop_3a854059cfb0c3d3",
	Build: family.Theorem(Statement{
		Binders: "∀M:manifold_ops(A). " +
			"∀k:num. " +
			"∀f:(A → real). " +
			"∀ω:(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real).",
		Hypotheses: []string{
			"smooth_manifold_function(M, f)",
			"manifold_form_on(M, k, ω)",
		},
		Conclusion: "manifold_form_on(M, k, manifold_form_weight(M, f, ω))",
	}, func(
		a *Argument,
		M *Expr[smooth_manifold.ManifoldOps[A]],
		k *Expr[Nat],
		f *Arrow[A, Real],
		ω *Expr[Fun3[Prod[Set[A], Fun2[A, Nat, Real]], Fun[Nat, Real], Fun2[Nat, Nat, Real], Real]],
		smooth, form Fact,
	) {
		weight := a.TermAs[Fun3[Prod[Set[A], Fun2[A, Nat, Real]], Fun[Nat, Real], Fun2[Nat, Nat, Real], Real]](
			"manifold_function_form(M, f)")
		zeroForm := a.Have(
			"the 0-form of the smooth function f is a form of degree 0",
			"manifold_form_on(M, 0, manifold_function_form(M, f))",
			By(smooth, FunctionForm.At(M, f)))
		a.Show(
			"the weight is the wedge of that 0-form with ω, a form of degree 0 + k = k",
			By(
				zeroForm,
				form,
				WeightAsWedge.At(M, k, f, ω),
				WedgeForm.At(M, a.TermAs[Nat]("0"), k, weight, ω),
				nat_arith.AddLeftZeroClause.At(k)))
	}),
})}
