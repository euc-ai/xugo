// The local coordinate formula of the pullback. The pullback reads each
// coordinate point through a target chart chosen around its image;
// PullbackTargetChange shows the choice does not matter, PullbackCoordinate
// reads the pullback through any one target chart on a region the map carries
// into it, and PullbackChartForm and PullbackOverlap make the pullback a form
// (PullbackForm).

package differential_form

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/manifold/smooth_manifold"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/proofs/topology/topological_space"
	"github.com/euc-ai/xugo/library/proofs/vector/euclidean_topology"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_form"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_smooth"
	"github.com/euc-ai/xugo/library/registry"
)

// PullbackTargetChange — two compatible charts d and e of N whose domains
// both contain f(x), x the point of the compatible chart c over the
// coordinate point y, give the same coordinate pullback of ω at y. On the
// open set W where both coordinate maps are defined, the coordinate map to
// e is the transition from d to e after the coordinate map to d. The
// overlap equation of ω reads ω(d) there as the transition pullback of
// ω(e), and on W the two pullbacks are one pullback along the coordinate map
// to e (vec_form.PullbackLocalFactor).
var PullbackTargetChange = pullbackTargetChangeThm{family.Add(registry.ProofEntry{
	Name: "PullbackTargetChange",
	Key:  "prop_feb24e3cad5ae7bd",
	Build: family.Theorem(Statement{
		Binders: "∀M:manifold_ops(A). " +
			"∀N:manifold_ops(B). " +
			"∀k:num. " +
			"∀f:(A → B). " +
			"∀ω:(prod(set(B), B → num → real) → (num → real) → (num → num → real) → real). " +
			"∀c:prod(set(A), A → num → real). " +
			"∀d e:prod(set(B), B → num → real). " +
			"∀y:(num → real). " +
			"∀P:(num → num → real).",
		Hypotheses: []string{
			"smooth_manifold_map(M, N, f)",
			"manifold_form_on(N, k, ω)",
			"compatible_chart(M, c)",
			"compatible_chart(N, d)",
			"compatible_chart(N, e)",
			"y ∈ «chart image»(c)",
			"f(«chart inverse»(c)(y)) ∈ fst(d)",
			"f(«chart inverse»(c)(y)) ∈ fst(e)",
		},
		Conclusion: "vec_form_pullback⟨M.dim, N.dim⟩(«chart image»(c), " +
			"    k, " +
			"    «coordinate map»(c, d, f), " +
			"    ω(d), " +
			"    y, " +
			"    P) = " +
			"vec_form_pullback⟨M.dim, N.dim⟩(«chart image»(c), k, «coordinate map»(c, e, f), ω(e), y, P)",
	}, func(
		a *Argument,
		M *Expr[smooth_manifold.ManifoldOps[A]],
		N *Expr[smooth_manifold.ManifoldOps[B]],
		k *Expr[Nat],
		f *Arrow[A, B],
		ω *Expr[Fun3[Prod[Set[B], Fun2[B, Nat, Real]], Fun[Nat, Real], Fun2[Nat, Nat, Real], Real]],
		c *Expr[Prod[Set[A], Fun2[A, Nat, Real]]],
		d, e *Expr[Prod[Set[B], Fun2[B, Nat, Real]]],
		y *Expr[Fun[Nat, Real]],
		P *Expr[Fun2[Nat, Nat, Real]],
		smoothMap, form, compatibleC, compatibleD, compatibleE, inImage, inD, inE Fact,
	) {
		n := a.TermAs[Nat]("M.dim")
		m := a.TermAs[Nat]("N.dim")
		cInjective := a.Have(
			"c is injective on its domain",
			"injective_on(fst(c), snd(c))",
			By(compatibleC, smooth_manifold.CompatibleChartInjective.At(M, c)))
		dInjective := a.Have(
			"and so is d on its domain",
			"injective_on(fst(d), snd(d))",
			By(compatibleD, smooth_manifold.CompatibleChartInjective.At(N, d)))
		atlas := a.Have(
			"N carries a smooth atlas",
			"smooth_atlas⟨N.dim⟩(N.topology, N.atlas)",
			By(smoothMap, smooth_manifold.SmoothMapDef.At(M, N, f), smooth_manifold.SmoothManifoldOn.At(N)))
		throughD := a.Conjuncts(
			GroupPremises(
				smoothMap, compatibleC, compatibleD, smooth_manifold.CoordinateMapSmooth.At(M, N, f, c, d)),
			"the map domain of c, d and f is open",
			"and the coordinate map of f from c to d is smooth on it")
		eOpen := a.Have(
			"so is the map domain of c, e and f",
			"«map domain»(c, e, f) ∈ euclidean_topology(M.dim)",
			By(smoothMap, compatibleC, compatibleE, smooth_manifold.CoordinateMapSmooth.At(M, N, f, c, e)))
		W, WDef := a.LetAs[Set[Fun[Nat, Real]]]("W", "«map domain»(c, d, f) ∩ «map domain»(c, e, f)")
		WOpen := a.Have(
			"so W, where both coordinate maps are defined, is open",
			"W ∈ euclidean_topology(M.dim)",
			By(
				WDef,
				throughD[0],
				eOpen,
				topological_space.InterOpen,
				euclidean_topology.EuclideanTopology.At(n)))
		factors := a.Have(
			"on W the coordinate map to d lands in the overlap of d and "+
				"e, and the transition takes it to the coordinate map to e",
			Statement{
				Binders:    "∀z:(num → real).",
				Hypotheses: []string{"z ∈ W"},
				Conclusion: "«coordinate map»(c, d, f)(z) ∈ «overlap»(d, e) ∧ " +
					"«transition»(d, e)(«coordinate map»(c, d, f)(z)) = «coordinate map»(c, e, f)(z)",
			},
			Derive(func(b *Argument) {
				z := b.FixAs[Fun[Nat, Real]]("z")
				inW := b.Assume()
				inBoth := b.Have(
					"f carries the point of c over z into the domains of d and e",
					"f(«chart inverse»(c)(z)) ∈ fst(d) ∩ fst(e)",
					BySets(
						inW,
						WDef,
						cInjective,
						smooth_manifold.MapDomainPointIn.At(c, d, f, z),
						smooth_manifold.MapDomainPointIn.At(c, e, f, z)))
				inDomain := b.Have(
					"in particular into the domain of d",
					"f(«chart inverse»(c)(z)) ∈ fst(d)",
					BySets(inBoth))
				image := b.TermAs[B]("f(«chart inverse»(c)(z))")
				b.Show(
					"in d-coordinates that point lies in the overlap, and the inverse of d returns it",
					Simp(Fwd(functions.ComposeApply)),
					By(
						inDomain,
						inBoth,
						dInjective,
						set_image.FunInImage.At(
							b.TermAs[Fun2[B, Nat, Real]]("snd(d)"), b.TermAs[Set[B]]("fst(d) ∩ fst(e)"), image),
						functions.InverseOnLeft.At(
							b.TermAs[Set[B]]("fst(d)"), b.TermAs[Fun2[B, Nat, Real]]("snd(d)"), image)))
			}))
		yInW := a.Have(
			"y lies in W",
			"y ∈ W",
			BySets(
				WDef,
				inD,
				inE,
				inImage,
				functions.InverseOnIn.At(a.TermAs[Set[A]]("fst(c)"), a.TermAs[Fun2[A, Nat, Real]]("snd(c)"), y),
				functions.InverseOnRight.At(a.TermAs[Set[A]]("fst(c)"), a.TermAs[Fun2[A, Nat, Real]]("snd(c)"), y)))
		inSourceDomain := a.Have(
			"W lies in the map domain of c, d and f",
			"W ⊆ «map domain»(c, d, f)",
			BySets(WDef))
		toD := a.VecFunAt[Real](n, m, "«coordinate map»(c, d, f)")
		throughDOnW := a.Have(
			"so the coordinate map to d is smooth on W",
			"vec_smooth_map_on⟨M.dim, N.dim⟩(W, «coordinate map»(c, d, f))",
			By(
				inSourceDomain,
				throughD[1],
				vec_smooth.VecSmoothMapSubset.At(
					a.TermAs[Set[Fun[Nat, Real]]]("«map domain»(c, d, f)"),
					W,
					toD)))
		overlap := a.Have(
			"the overlap of d and e is open and the transition from d to e is smooth on it",
			"«overlap»(d, e) ∈ euclidean_topology(N.dim) ∧ "+
				"vec_smooth_map_on⟨N.dim, N.dim⟩(«overlap»(d, e), «transition»(d, e))",
			By(
				atlas,
				compatibleD,
				compatibleE,
				smooth_manifold.CompatibleTransition.At(N, d, e),
				smooth_manifold.CompatibleTransitionSmooth.At(N, d, e)))
		formE := a.Have(
			"ω reads a Euclidean form in e",
			"vec_form_on⟨N.dim⟩(«chart image»(e), k, ω(e))",
			By(form, compatibleE, FormComponent.At(N, k, ω, e)))
		overlapEquation := a.Have(
			"on the overlap of d and e, ω(d) is the pullback of ω(e) along the transition",
			"normalize_on(«overlap»(d, e), λQ:(num → num → real). &0, ω(d)) = "+
				"vec_form_pullback⟨N.dim, N.dim⟩(«overlap»(d, e), k, «transition»(d, e), ω(e))",
			By(form, compatibleD, compatibleE, FormOverlap.At(N, k, ω, d, e)))
		toE := a.VecFunAt[Real](n, m, "«coordinate map»(c, e, f)")
		ωe := a.TermAs[Fun2[Fun[Nat, Real], Fun2[Nat, Nat, Real], Real]]("ω(e)")
		a.Show(
			"so the coordinate pullbacks through d and through e agree at y",
			CalcEq(
				Leg(
					a.Term("vec_form_pullback⟨M.dim, N.dim⟩(W, "+
						"    k, "+
						"    «coordinate map»(c, d, f), "+
						"    normalize_on(«overlap»(d, e), λQ:(num → num → real). &0, ω(d)), "+
						"    y, "+
						"    P)"),
					"at y the pullback reads ω(d) at the d-coordinates of f(x), which lie in the overlap",
					Simp(Fwd(vec_form.PullbackDef), Fwd(inImage), Fwd(yInW)),
					By(yInW, factors.At(y), functions.NormalizeOnIn)),
				Leg(
					a.Term("vec_form_pullback⟨M.dim, N.dim⟩(W, "+
						"    k, "+
						"    «coordinate map»(c, d, f), "+
						"    vec_form_pullback⟨N.dim, N.dim⟩(«overlap»(d, e), k, «transition»(d, e), ω(e)), "+
						"    y, "+
						"    P)"),
					"the overlap equation of ω",
					By(overlapEquation)),
				Leg(
					a.Term("vec_form_pullback⟨M.dim, N.dim⟩(W, k, «coordinate map»(c, e, f), ω(e), y, P)"),
					"on the open W, pulling back along the coordinate map to d and "+
						"then the transition is pulling back along the coordinate map to e",
					By(
						WOpen,
						set_order.SubsetRefl.At(W),
						overlap,
						throughDOnW,
						factors,
						formE,
						vec_form.PullbackLocalFactor.At(
							k,
							W,
							a.TermAs[Set[Fun[Nat, Real]]]("«overlap»(d, e)"),
							W,
							a.TermAs[Set[Fun[Nat, Real]]]("«chart image»(e)"),
							toD,
							a.VecFunAt[Real](m, m, "«transition»(d, e)"),
							toE,
							ωe),
						yInW,
						functions.NormalizeOnIn.At(
							W,
							a.TermAs[Fun[Fun2[Nat, Nat, Real], Real]]("λQ:(num → num → real). &0"),
							a.TermAs[Fun[Fun[Nat, Real], Fun[Fun2[Nat, Nat, Real], Real]]](
								"vec_form_pullback⟨M.dim, N.dim⟩(W, "+
									"    k, "+
									"    «coordinate map»(c, d, f), "+
									"    vec_form_pullback⟨N.dim, N.dim⟩(«overlap»(d, e), k, «transition»(d, e), ω(e)))"),
							y))),
				FinalLeg(
					"y lies in W and in the chart image of c, where both pullbacks read the coordinate map to e",
					Simp(Fwd(vec_form.PullbackDef), Fwd(yInW), Fwd(inImage)))))
	}),
})}

// PullbackCoordinate — on a coordinate region V of the compatible
// chart c whose points f carries into the domain of one compatible chart d
// of N, the pullback of ω, normalized off V, is the Euclidean pullback of
// ω's expression in d along the coordinate map of f from c to d. At a
// point y of V the pullback reads ω through the chart it chooses around
// f(x), x the point of c over y; d is another chart around f(x), and
// PullbackTargetChange gives the same value through it. Off V both sides
// are zero.
var PullbackCoordinate = pullbackCoordinateThm{family.Add(registry.ProofEntry{
	Name: "PullbackCoordinate",
	Key:  "prop_f43642565127e896",
	Reading: "Only the coordinate region V must map into the fixed target chart: there is no " +
		"requirement that the image of the entire source chart fit into one target chart. Both " +
		"sides are normalized outside V, so the equality is between total Euclidean form functions.",
	Build: family.Theorem(Statement{
		Binders: "∀M:manifold_ops(A). " +
			"∀N:manifold_ops(B). " +
			"∀k:num. " +
			"∀f:(A → B). " +
			"∀ω:(prod(set(B), B → num → real) → (num → real) → (num → num → real) → real). " +
			"∀c:prod(set(A), A → num → real). " +
			"∀d:prod(set(B), B → num → real). " +
			"∀V:set(num → real).",
		Hypotheses: []string{
			"smooth_manifold_map(M, N, f)",
			"manifold_form_on(N, k, ω)",
			"compatible_chart(M, c)",
			"compatible_chart(N, d)",
			"V ⊆ «chart image»(c)",
			"∀y:(num → real). y ∈ V ⇒ f(«chart inverse»(c)(y)) ∈ fst(d)",
		},
		Conclusion: "normalize_on(V, " +
			"    λP:(num → num → real). &0, " +
			"    manifold_form_pullback(M, N, k, f, ω, c)) = " +
			"vec_form_pullback⟨M.dim, N.dim⟩(V, k, «coordinate map»(c, d, f), ω(d))",
	}, func(
		a *Argument,
		M *Expr[smooth_manifold.ManifoldOps[A]],
		N *Expr[smooth_manifold.ManifoldOps[B]],
		k *Expr[Nat],
		f *Arrow[A, B],
		ω *Expr[Fun3[Prod[Set[B], Fun2[B, Nat, Real]], Fun[Nat, Real], Fun2[Nat, Nat, Real], Real]],
		c *Expr[Prod[Set[A], Fun2[A, Nat, Real]]],
		d *Expr[Prod[Set[B], Fun2[B, Nat, Real]]],
		V *Expr[Set[Fun[Nat, Real]]],
		smoothMap, form, compatibleC, compatibleD, inChartImage, into Fact,
	) {
		a.Show(
			"the two forms agree at every coordinate point and frame",
			Funext(),
			Derive(func(b *Argument) {
				y := b.FixAs[Fun[Nat, Real]]("y")
				P := b.FixAs[Fun2[Nat, Nat, Real]]("P")
				b.Cases(b.Term("y ∈ V"))
				b.Otherwise(
					"off V both sides are zero",
					func(br *Argument, outside Fact) {
						br.Show(
							"by the normalization off V and the guard of the Euclidean pullback",
							By(outside, functions.NormalizeOnOut, vec_form.PullbackDef))
					})
				b.When(
					"at a point of V the pullback reads ω through the chart "+
						"it chooses around f(x), and d gives the same value",
					func(br *Argument, inV Fact) {
						inImage := br.Have(
							"y is a coordinate point of c",
							"y ∈ «chart image»(c)",
							BySets(inV, inChartImage))
						inD := br.Have(
							"f carries the point x of c over y into the domain of d",
							"f(«chart inverse»(c)(y)) ∈ fst(d)",
							By(inV, into.At(y)))
						_, chosen := br.ObtainChosen(
							"d is a compatible chart around f(x), so the pullback chooses one",
							"∃e:prod(set(B), B → num → real). compatible_chart(N, e) ∧ f(«chart inverse»(c)(y)) ∈ fst(e)",
							compatibleD,
							inD)
						held := br.Conjuncts(
							chosen,
							"the chosen chart is compatible",
							"and its domain contains f(x)")
						br.Show(
							"so the pullback at y is the Euclidean pullback through d",
							CalcEq(
								Leg(
									br.Term(
										"vec_form_pullback⟨M.dim, N.dim⟩(«chart image»(c), "+
											"    k, "+
											"    «coordinate map»(c, «target chart», f), "+
											"    ω(«target chart»), "+
											"    y, "+
											"    P)"),
									"at a coordinate point of the compatible chart c the pullback reads ω through the chart it chooses",
									Simp(Fwd(functions.NormalizeOnDef), Fwd(inV), Fwd(PullbackDef)),
									By(compatibleC, inImage)),
								Leg(
									br.Term(
										"vec_form_pullback⟨M.dim, N.dim⟩(«chart image»(c), k, «coordinate map»(c, d, f), ω(d), y, P)"),
									"d gives the same coordinate pullback as the chosen chart",
									By(
										smoothMap,
										form,
										compatibleC,
										compatibleD,
										held[0],
										inImage,
										inD,
										held[1],
										PullbackTargetChange.At(
											M, N, k, f, ω, c, d, br.TermAs[Prod[Set[B], Fun2[B, Nat, Real]]]("«target chart»"), y, P))),
								FinalLeg(
									"y lies in the chart image and in V, where both Euclidean pullbacks read ω(d) on the same frame",
									Simp(Fwd(vec_form.PullbackDef), Fwd(inImage), Fwd(inV)))))
					})
			}))
	}),
})}

// CoordinateMapInChartImage — the coordinate map of f from c to d carries
// its map domain into the chart image of d: f carries the point of c over a
// coordinate point of the map domain into the domain of d
// (smooth_manifold.MapDomainPointIn), and d carries it into its chart image.
var CoordinateMapInChartImage = coordinateMapInChartImageThm{family.Add(registry.ProofEntry{
	Name: "CoordinateMapInChartImage",
	Key:  "prop_ac5146e711d9cf3d",
	Build: family.Theorem(Statement{
		Binders: "∀c:prod(set(A), A → num → real). " +
			"∀d:prod(set(B), B → num → real). " +
			"∀f:(A → B). " +
			"∀z:(num → real).",
		Hypotheses: []string{
			"injective_on(fst(c), snd(c))",
			"z ∈ «map domain»(c, d, f)",
		},
		Conclusion: "«coordinate map»(c, d, f)(z) ∈ «chart image»(d)",
	}, func(
		a *Argument,
		c *Expr[Prod[Set[A], Fun2[A, Nat, Real]]],
		d *Expr[Prod[Set[B], Fun2[B, Nat, Real]]],
		f *Arrow[A, B],
		z *Expr[Fun[Nat, Real]],
		injective, inDomain Fact,
	) {
		a.Show(
			"f carries the point of c over z into d, which carries it into its chart image",
			Simp(Fwd(functions.ComposeApply)),
			By(
				injective,
				inDomain,
				smooth_manifold.MapDomainPointIn.At(c, d, f, z),
				set_image.FunInImage.At(
					a.TermAs[Fun2[B, Nat, Real]]("snd(d)"),
					a.TermAs[Set[B]]("fst(d)"),
					a.TermAs[B]("f(«chart inverse»(c)(z))"))))
	}),
})}

// PullbackOnMapDomain — on the map domain of a compatible source chart c and
// a compatible target chart d, the expression of f*ω in c is the Euclidean
// pullback of the expression of ω in d along the coordinate map of f: the
// map domain is open, lies in the chart image of c, and f carries the point
// over each of its coordinate points into d, so PullbackCoordinate applies
// to it.
var PullbackOnMapDomain = pullbackOnMapDomainThm{family.Add(registry.ProofEntry{
	Name: "PullbackOnMapDomain",
	Key:  "prop_e39552108b38fa6a",
	Build: family.Theorem(Statement{
		Binders: "∀M:manifold_ops(A). " +
			"∀N:manifold_ops(B). " +
			"∀k:num. " +
			"∀f:(A → B). " +
			"∀ω:(prod(set(B), B → num → real) → (num → real) → (num → num → real) → real). " +
			"∀c:prod(set(A), A → num → real). " +
			"∀d:prod(set(B), B → num → real).",
		Hypotheses: []string{
			"smooth_manifold_map(M, N, f)",
			"manifold_form_on(N, k, ω)",
			"compatible_chart(M, c)",
			"compatible_chart(N, d)",
		},
		Conclusion: "normalize_on(«map domain»(c, d, f), " +
			"    λP:(num → num → real). &0, " +
			"    manifold_form_pullback(M, N, k, f, ω, c)) = " +
			"vec_form_pullback⟨M.dim, N.dim⟩(«map domain»(c, d, f), k, «coordinate map»(c, d, f), ω(d))",
	}, func(
		a *Argument,
		M *Expr[smooth_manifold.ManifoldOps[A]],
		N *Expr[smooth_manifold.ManifoldOps[B]],
		k *Expr[Nat],
		f *Arrow[A, B],
		ω *Expr[Fun3[Prod[Set[B], Fun2[B, Nat, Real]], Fun[Nat, Real], Fun2[Nat, Nat, Real], Real]],
		c *Expr[Prod[Set[A], Fun2[A, Nat, Real]]],
		d *Expr[Prod[Set[B], Fun2[B, Nat, Real]]],
		smooth, form, sourceChart, targetChart Fact,
	) {
		inside := a.Have(
			"the map domain lies in the chart image of c",
			"«map domain»(c, d, f) ⊆ «chart image»(c)",
			BySets())
		injective := a.Have(
			"c is one-to-one on its domain",
			"injective_on(fst(c), snd(c))",
			By(sourceChart, smooth_manifold.CompatibleChartInjective.At(M, c)))
		lands := a.Have(
			"f carries the point over each coordinate point of the map domain into d",
			"∀y:(num → real). y ∈ «map domain»(c, d, f) ⇒ f(«chart inverse»(c)(y)) ∈ fst(d)",
			By(injective, smooth_manifold.MapDomainPointIn))
		a.Show(
			"PullbackCoordinate on the map domain",
			By(
				smooth,
				form,
				sourceChart,
				targetChart,
				inside,
				lands,
				PullbackCoordinate.At(M, N, k, f, ω, c, d, a.TermAs[Set[Fun[Nat, Real]]]("«map domain»(c, d, f)"))))
	}),
})}

// PullbackChartForm — in a compatible chart c of the source, the expression
// of the pullback f*ω is a Euclidean k-form on the chart image of c. Around
// each coordinate point y a compatible chart e of the target puts y in the
// map domain of c and e (smooth_manifold.TargetChartAround), an open set on
// which the expression is the Euclidean pullback of the k-form ω(e) along the
// smooth coordinate map of f (PullbackOnMapDomain), hence a k-form
// (vec_form.PullbackForm). The expression vanishes off the chart image, and a
// k-form near every point of the open chart image is one on all of it
// (vec_form.FormLocal).
var PullbackChartForm = pullbackChartFormThm{family.Add(registry.ProofEntry{
	Name: "PullbackChartForm",
	Key:  "prop_1f9ccda34aa26a28",
	Build: family.Theorem(Statement{
		Binders: "∀M:manifold_ops(A). " +
			"∀N:manifold_ops(B). " +
			"∀k:num. " +
			"∀f:(A → B). " +
			"∀ω:(prod(set(B), B → num → real) → (num → real) → (num → num → real) → real). " +
			"∀c:prod(set(A), A → num → real).",
		Hypotheses: []string{
			"smooth_manifold_map(M, N, f)",
			"manifold_form_on(N, k, ω)",
			"compatible_chart(M, c)",
		},
		Conclusion: "vec_form_on⟨M.dim⟩(«chart image»(c), k, manifold_form_pullback(M, N, k, f, ω, c))",
	}, func(
		a *Argument,
		M *Expr[smooth_manifold.ManifoldOps[A]],
		N *Expr[smooth_manifold.ManifoldOps[B]],
		k *Expr[Nat],
		f *Arrow[A, B],
		ω *Expr[Fun3[Prod[Set[B], Fun2[B, Nat, Real]], Fun[Nat, Real], Fun2[Nat, Nat, Real], Real]],
		c *Expr[Prod[Set[A], Fun2[A, Nat, Real]]],
		smooth, form, compatible Fact,
	) {
		n := a.TermAs[Nat]("M.dim")
		m := a.TermAs[Nat]("N.dim")
		injective := a.Have(
			"c is one-to-one on its domain",
			"injective_on(fst(c), snd(c))",
			By(compatible, smooth_manifold.CompatibleChartInjective.At(M, c)))
		expression := a.TermAs[euclideanForm]("manifold_form_pullback(M, N, k, f, ω, c)")
		normalized := a.Have(
			"the expression already vanishes off the chart image",
			"normalize_on(«chart image»(c), "+
				"    λP:(num → num → real). &0, "+
				"    manifold_form_pullback(M, N, k, f, ω, c)) = "+
				"manifold_form_pullback(M, N, k, f, ω, c)",
			Simp(Fwd(functions.NormalizeOnDef)),
			Funext(),
			By(PullbackDef))
		nearby := a.Have(
			"around each coordinate point a map domain carries the expression as a k-form",
			Statement{
				Binders:    "∀y:(num → real).",
				Hypotheses: []string{"y ∈ «chart image»(c)"},
				Conclusion: "∃V:set(num → real). " +
					"    y ∈ V ∧ " +
					"    V ⊆ «chart image»(c) ∧ " +
					"    vec_form_on⟨M.dim⟩(V, " +
					"        k, " +
					"        normalize_on(V, λP:(num → num → real). &0, manifold_form_pullback(M, N, k, f, ω, c)))",
			},
			Derive(func(l *Argument) {
				y := l.FixAs[point]("y")
				inImage := l.Assume()
				e, around := l.ObtainAs[targetChart](
					"a compatible chart e of N has y in its map domain with c",
					"∃e:prod(set(B), B → num → real). compatible_chart(N, e) ∧ y ∈ «map domain»(c, e, f)",
					By(smooth, compatible, inImage, smooth_manifold.TargetChartAround.At(M, N, f, c, y)))
				held := l.Conjuncts(
					around,
					"e is a compatible chart of N",
					"y lies in the map domain of c and e")
				targetCompatible, inDomain := held[0], held[1]
				domain := l.TermAs[Set[point]]("«map domain»(c, e, f)")
				into := l.Have(
					"the coordinate map carries the map domain into the chart image of e",
					"∀z:(num → real). z ∈ «map domain»(c, e, f) ⇒ «coordinate map»(c, e, f)(z) ∈ «chart image»(e)",
					By(injective, CoordinateMapInChartImage))
				target := l.Have(
					"ω is a k-form on the chart image of e",
					"vec_form_on⟨N.dim⟩(«chart image»(e), k, ω(e))",
					By(targetCompatible, form, FormComponent.At(N, k, ω, e)))
				l.Take(domain)
				l.Show(
					"the map domain of c and e is such a neighbourhood",
					SplitConj(
						Case(
							"it contains y and lies in the chart image",
							BySets(inDomain)),
						Case(
							"there the expression is the pullback of a k-form along a smooth map",
							By(
								smooth,
								form,
								compatible,
								targetCompatible,
								into,
								target,
								PullbackOnMapDomain.At(M, N, k, f, ω, c, e),
								smooth_manifold.CoordinateMapSmooth.At(M, N, f, c, e),
								vec_form.PullbackForm.At(
									k,
									domain,
									l.TermAs[Set[point]]("«chart image»(e)"),
									l.VecFunAt[Real](n, m, "«coordinate map»(c, e, f)"),
									l.TermAs[euclideanForm]("ω(e)"))))))
			}))
		a.Show(
			"a k-form near every point of the open chart image is a k-form on all of it",
			By(
				compatible,
				normalized,
				nearby,
				smooth_manifold.CompatibleChartImage.At(M, c),
				vec_form.FormLocal.At(n, k, a.TermAs[Set[point]]("«chart image»(c)"), expression)))
	}),
})}

// PullbackOverlap — on the overlap of compatible charts c and d of the
// source, the expression of f*ω at c is the pullback along the transition
// from c to d of its expression at d. At a coordinate point y of the overlap
// a compatible chart e of the target puts y in the map domain of c and e;
// on the open part W of the overlap inside that map domain the coordinate
// map of c and e is the transition from c to d followed by the coordinate map
// of d and e, so the Euclidean pullback factors through the transition
// there (vec_form.PullbackLocalFactor) and turns the expression at c, read
// through e (PullbackOnMapDomain), into the pullback along the transition of
// the expression at d.
var PullbackOverlap = pullbackOverlapThm{family.Add(registry.ProofEntry{
	Name: "PullbackOverlap",
	Key:  "prop_99df17adc9361aff",
	Build: family.Theorem(Statement{
		Binders: "∀M:manifold_ops(A). " +
			"∀N:manifold_ops(B). " +
			"∀k:num. " +
			"∀f:(A → B). " +
			"∀ω:(prod(set(B), B → num → real) → (num → real) → (num → num → real) → real). " +
			"∀c d:prod(set(A), A → num → real).",
		Hypotheses: []string{
			"smooth_manifold_map(M, N, f)",
			"manifold_form_on(N, k, ω)",
			"compatible_chart(M, c)",
			"compatible_chart(M, d)",
		},
		Conclusion: "normalize_on(«overlap»(c, d), " +
			"    λP:(num → num → real). &0, " +
			"    manifold_form_pullback(M, N, k, f, ω, c)) = " +
			"vec_form_pullback⟨M.dim, M.dim⟩(«overlap»(c, d), " +
			"    k, " +
			"    «transition»(c, d), " +
			"    manifold_form_pullback(M, N, k, f, ω, d))",
	}, func(
		a *Argument,
		M *Expr[smooth_manifold.ManifoldOps[A]],
		N *Expr[smooth_manifold.ManifoldOps[B]],
		k *Expr[Nat],
		f *Arrow[A, B],
		ω *Expr[Fun3[Prod[Set[B], Fun2[B, Nat, Real]], Fun[Nat, Real], Fun2[Nat, Nat, Real], Real]],
		c, d *Expr[Prod[Set[A], Fun2[A, Nat, Real]]],
		smooth, form, cCompatible, dCompatible Fact,
	) {
		n := a.TermAs[Nat]("M.dim")
		m := a.TermAs[Nat]("N.dim")
		atlas := a.Have(
			"the source carries a smooth atlas",
			"smooth_atlas⟨M.dim⟩(M.topology, M.atlas)",
			By(smooth, smooth_manifold.SmoothMapDef.At(M, N, f), smooth_manifold.SmoothManifoldOn.At(M)))
		injective := a.Have(
			"c and d are one-to-one on their domains",
			"injective_on(fst(c), snd(c)) ∧ injective_on(fst(d), snd(d))",
			By(
				cCompatible,
				dCompatible,
				smooth_manifold.CompatibleChartInjective.At(M, c),
				smooth_manifold.CompatibleChartInjective.At(M, d)))
		a.Show(
			"the two sides agree at every coordinate point y and matrix X",
			Funext(),
			Derive(func(p *Argument) {
				y := p.FixAs[point]("y")
				X := p.FixAs[matrix]("X")
				p.Cases(p.Term("y ∈ «overlap»(c, d)"))
				p.Otherwise(
					"off the overlap both normalizations are zero",
					func(q *Argument, outside Fact) {
						q.Show(
							"both sides vanish",
							By(outside, functions.NormalizeOnDef, vec_form.PullbackDef))
					})
				p.When(
					"on the overlap read both expressions through a chart e of N around the image point",
					func(q *Argument, inOverlap Fact) {
						inImage := q.Have(
							"y is a coordinate point of c",
							"y ∈ «chart image»(c)",
							BySets(inOverlap))
						e, around := q.ObtainAs[targetChart](
							"a compatible chart e of N has y in its map domain with c",
							"∃e:prod(set(B), B → num → real). compatible_chart(N, e) ∧ y ∈ «map domain»(c, e, f)",
							By(smooth, cCompatible, inImage, smooth_manifold.TargetChartAround.At(M, N, f, c, y)))
						held := q.Conjuncts(
							around,
							"e is a compatible chart of N",
							"y lies in the map domain of c and e")
						eCompatible, inDomain := held[0], held[1]
						overlap := q.TermAs[Set[point]]("«overlap»(c, d)")
						W, WDef := q.LetAs[Set[point]]("W", "«overlap»(c, d) ∩ «map domain»(c, e, f)")
						dDomain := q.TermAs[Set[point]]("«map domain»(d, e, f)")
						transition := q.VecFunAt[Real](n, n, "«transition»(c, d)")
						ωe := q.TermAs[euclideanForm]("ω(e)")
						inW := q.Have(
							"y lies in W, the part of the overlap inside the map domain of c and e",
							"y ∈ W",
							BySets(WDef, inOverlap, inDomain))
						inside := q.Have(
							"W lies in the overlap and in the map domain of c and e",
							"W ⊆ «overlap»(c, d) ∧ W ⊆ «map domain»(c, e, f)",
							BySets(WDef))
						agree := q.Have(
							"on W the transition enters the map domain of d and e, and the coordinate maps agree through it",
							Statement{
								Binders:    "∀z:(num → real).",
								Hypotheses: []string{"z ∈ W"},
								Conclusion: "«transition»(c, d)(z) ∈ «map domain»(d, e, f) ∧ " +
									"«coordinate map»(d, e, f)(«transition»(c, d)(z)) = «coordinate map»(c, e, f)(z)",
							},
							Derive(func(r *Argument) {
								z := r.FixAs[point]("z")
								zInW := r.Assume()
								x := r.TermAs[A]("«chart inverse»(c)(z)")
								common := r.Have(
									"the point x over z lies in both chart domains",
									"«chart inverse»(c)(z) ∈ fst(c) ∩ fst(d)",
									BySets(
										injective,
										zInW,
										WDef,
										smooth_manifold.ChartPointIn.At(c, r.TermAs[Set[A]]("fst(c) ∩ fst(d)"), z)))
								entersE := r.Have(
									"f carries x into e",
									"f(«chart inverse»(c)(z)) ∈ fst(e)",
									BySets(injective, zInW, WDef, smooth_manifold.MapDomainPointIn.At(c, e, f, z)))
								onD := r.Have(
									"so x lies in the domain of d, in the part of it that f carries into e",
									"«chart inverse»(c)(z) ∈ fst(d) ∧ «chart inverse»(c)(z) ∈ «chartPreimage»(d, f, fst(e))",
									BySets(common, entersE))
								dCoordinates := r.TermAs[Fun2[A, Nat, Real]]("snd(d)")
								r.Show(
									"the transition carries z to the coordinate point of x in d, where the inverse of d returns x",
									Simp(Fwd(functions.ComposeApply)),
									By(
										injective,
										onD,
										functions.InverseOnLeft.At(r.TermAs[Set[A]]("fst(d)"), dCoordinates, x),
										set_image.FunInImage.At(
											dCoordinates,
											r.TermAs[Set[A]]("«chartPreimage»(d, f, fst(e))"),
											x)))
							}))
						open := q.Have(
							"W is open",
							"W ∈ euclidean_topology(M.dim)",
							By(
								WDef,
								atlas,
								cCompatible,
								dCompatible,
								eCompatible,
								smooth,
								smooth_manifold.CompatibleTransition.At(M, c, d),
								smooth_manifold.CoordinateMapSmooth.At(M, N, f, c, e),
								topological_space.InterOpen,
								euclidean_topology.EuclideanTopology.At(n)))
						transitionSmooth := q.Have(
							"the transition from c to d is smooth on W",
							"vec_smooth_map_on⟨M.dim, M.dim⟩(W, «transition»(c, d))",
							By(
								atlas,
								cCompatible,
								dCompatible,
								inside,
								smooth_manifold.CompatibleTransitionSmooth.At(M, c, d),
								vec_smooth.VecSmoothMapSubset.At(overlap, W, transition)))
						target := q.Have(
							"ω is a k-form on the chart image of e",
							"vec_form_on⟨N.dim⟩(«chart image»(e), k, ω(e))",
							By(eCompatible, form, FormComponent.At(N, k, ω, e)))
						atD := q.Have(
							"where the transition carries y, the coordinate pullback through e is the expression at d",
							"∀Q:(num → num → real). "+
								"    vec_form_pullback⟨M.dim, N.dim⟩(«map domain»(d, e, f), "+
								"        k, "+
								"        «coordinate map»(d, e, f), "+
								"        ω(e), "+
								"        «transition»(c, d)(y), "+
								"        Q) = "+
								"    manifold_form_pullback(M, N, k, f, ω, d, «transition»(c, d)(y), Q)",
							Derive(func(r *Argument) {
								r.FixAs[matrix]("Q")
								entered := r.Have(
									"the transition carries y into the map domain of d and e",
									"«transition»(c, d)(y) ∈ «map domain»(d, e, f)",
									By(inW, agree.At(y)))
								r.Show(
									"the expression at d is the coordinate pullback through e on that map domain",
									By(
										smooth,
										form,
										dCompatible,
										eCompatible,
										entered,
										PullbackOnMapDomain.At(M, N, k, f, ω, d, e),
										functions.NormalizeOnDef))
							}))
						yVector := q.VecAt[Real](n, "y")
						q.Show(
							"following y through the charts",
							CalcEq(
								Leg(
									q.Term("manifold_form_pullback(M, N, k, f, ω, c, y, X)"),
									"on the overlap the normalization keeps the expression at c",
									By(inOverlap, functions.NormalizeOnDef)),
								Leg(
									q.Term("vec_form_pullback⟨M.dim, N.dim⟩(«map domain»(c, e, f), "+
										"    k, "+
										"    «coordinate map»(c, e, f), "+
										"    ω(e), "+
										"    y, "+
										"    X)"),
									"on the map domain of c and e it is the coordinate pullback through e",
									By(
										smooth,
										form,
										cCompatible,
										eCompatible,
										inDomain,
										PullbackOnMapDomain.At(M, N, k, f, ω, c, e),
										functions.NormalizeOnDef)),
								Leg(
									q.Term("vec_form_pullback⟨M.dim, N.dim⟩(W, k, «coordinate map»(c, e, f), ω(e), y, X)"),
									"y lies in W, inside the map domain of c and e",
									Simp(Fwd(vec_form.PullbackDef), Fwd(inW), Fwd(inDomain))),
								Leg(
									q.Term("vec_form_pullback⟨M.dim, M.dim⟩(W, "+
										"    k, "+
										"    «transition»(c, d), "+
										"    vec_form_pullback⟨M.dim, N.dim⟩(«map domain»(d, e, f), k, «coordinate map»(d, e, f), ω(e)), "+
										"    y, "+
										"    X)"),
									"on the open W the coordinate map of c and e is the transition followed by that of d and e",
									By(
										agree,
										open,
										dCompatible,
										eCompatible,
										smooth,
										transitionSmooth,
										target,
										smooth_manifold.CoordinateMapSmooth.At(M, N, f, d, e),
										set_order.SubsetRefl.At(W),
										vec_form.PullbackLocalFactor.At(
											k,
											W,
											dDomain,
											W,
											q.TermAs[Set[point]]("«chart image»(e)"),
											transition,
											q.VecFunAt[Real](n, m, "«coordinate map»(d, e, f)"),
											q.VecFunAt[Real](n, m, "«coordinate map»(c, e, f)"),
											ωe),
										inW,
										functions.NormalizeOnDef)),
								FinalLeg(
									"the pullback along the transition reads the expression at d where the transition carries y",
									By(
										atD,
										inW,
										inOverlap,
										vec_form.PullbackDef.At(
											k,
											W,
											transition,
											q.TermAs[euclideanForm]("vec_form_pullback⟨M.dim, N.dim⟩(«map domain»(d, e, f), "+
												"    k, "+
												"    «coordinate map»(d, e, f), "+
												"    ω(e))"),
											yVector,
											X),
										vec_form.PullbackDef.At(
											k,
											overlap,
											transition,
											q.TermAs[euclideanForm]("manifold_form_pullback(M, N, k, f, ω, d)"),
											yVector,
											X)))))
					})
			}))
	}),
})}

// PullbackForm — the pullback f*ω of a k-form ω along a smooth map f is a
// k-form on the source. Its four clauses: the source of a smooth map is a
// smooth manifold; in each compatible chart the expression of f*ω is a
// k-form on the chart image (PullbackChartForm); off the compatible charts it
// is zero by definition; and on the overlap of two compatible charts the two
// expressions correspond by the transition (PullbackOverlap).
var PullbackForm = pullbackFormThm{family.Add(registry.ProofEntry{
	Name: "PullbackForm",
	Key:  "prop_5769d97c09efa042",
	Build: family.Theorem(Statement{
		Binders: "∀M:manifold_ops(A). " +
			"∀N:manifold_ops(B). " +
			"∀k:num. " +
			"∀f:(A → B). " +
			"∀ω:(prod(set(B), B → num → real) → (num → real) → (num → num → real) → real).",
		Hypotheses: []string{
			"smooth_manifold_map(M, N, f)",
			"manifold_form_on(N, k, ω)",
		},
		Conclusion: "manifold_form_on(M, k, manifold_form_pullback(M, N, k, f, ω))",
	}, func(
		a *Argument,
		M *Expr[smooth_manifold.ManifoldOps[A]],
		N *Expr[smooth_manifold.ManifoldOps[B]],
		k *Expr[Nat],
		f *Arrow[A, B],
		ω *Expr[Fun3[Prod[Set[B], Fun2[B, Nat, Real]], Fun[Nat, Real], Fun2[Nat, Nat, Real], Real]],
		smooth, form Fact,
	) {
		manifold := a.Have(
			"the source of a smooth map is a smooth manifold",
			"smooth_manifold_on(M)",
			By(smooth, smooth_manifold.SmoothMapDef))
		vanishes := a.Have(
			"off the compatible charts the expression is zero",
			Statement{
				Binders:    "∀c:prod(set(A), A → num → real).",
				Hypotheses: []string{"¬compatible_chart(M, c)"},
				Conclusion: "manifold_form_pullback(M, N, k, f, ω, c) = «zero»",
			},
			Derive(func(b *Argument) {
				b.FixAs[Prod[Set[A], Fun2[A, Nat, Real]]]("c")
				incompatible := b.Assume()
				b.Show(
					"the chart guard of the pullback fails at every coordinate point",
					Funext(),
					By(incompatible, PullbackDef))
			}))
		a.Show(
			"these are the four clauses of a k-form on the source",
			Simp(Fwd(FormOnDef)),
			By(manifold, smooth, form, PullbackChartForm, vanishes, PullbackOverlap))
	}),
})}
