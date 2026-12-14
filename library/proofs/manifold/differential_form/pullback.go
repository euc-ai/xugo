// The local coordinate formula gives functoriality (PullbackCompose) and
// commutation with exterior differentiation (PullbackExteriorDerivative).
// PullbackLinear reads addition and scaling through the same chart and
// Jacobian at each point. The identity and wedge laws are stated as
// cards. In degree 0 the chart choice stays and cancels: a 0-form reads
// its function in any chart, so the pullback of a function's 0-form is the
// 0-form of the composite.

package differential_form

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/function_module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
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

// The types of a chart of the source, a chart of the target, a coordinate
// point, a frame and a Euclidean form, as the members of this file read them.
type (
	chart         = Prod[Set[A], Fun2[A, Nat, Real]]
	targetChart   = Prod[Set[B], Fun2[B, Nat, Real]]
	point         = Fun[Nat, Real]
	matrix        = Fun2[Nat, Nat, Real]
	euclideanForm = Fun2[point, matrix, Real]
)

// PullbackLinear — pulling back along a smooth map is a real-linear map
// of the modules of k-forms. At each source chart, point and frame it
// evaluates every input form at the same target chart, point and
// Jacobian-transformed frame. Outside the compatible chart images all
// pullback values are zero.
var PullbackLinear = pullbackLinearThm{family.Add(registry.ProofEntry{
	Name: "PullbackLinear",
	Key:  "prop_e6dcecc5370ed9a1",
	Build: family.Theorem(Statement{
		Binders:    "∀M:manifold_ops(A). ∀N:manifold_ops(B). ∀k:num. ∀f:(A → B).",
		Hypotheses: []string{"smooth_manifold_map(M, N, f)"},
		Conclusion: "module_homomorphism(real_ring, " +
			"    manifold_form_module(N, k), " +
			"    manifold_form_module(M, k), " +
			"    manifold_form_pullback(M, N, k, f))",
	}, func(
		a *Argument,
		M *Expr[smooth_manifold.ManifoldOps[A]],
		N *Expr[smooth_manifold.ManifoldOps[B]],
		k *Expr[Nat],
		f *Arrow[A, B],
		smooth Fact,
	) {
		type targetForm = Fun3[targetChart, point, matrix, Real]
		manifolds := smooth_manifold.SmoothMapManifolds.At(M, N, f)
		a.Show(
			"pullback is a homomorphism of the real modules of forms",
			Unfold(module_homomorphism.ModuleHomomorphismDef),
			SplitConjAll(
				Case(
					"the forms on the target are a real module",
					By(smooth, manifolds, FormModule.At(N, k))),
				Case(
					"the forms on the source are a real module",
					By(smooth, manifolds, FormModule.At(M, k))),
				Case(
					"pullback takes target forms to source forms",
					Derive(func(b *Argument) {
						ω := b.FixAs[targetForm]("ω")
						form := b.Assume()
						b.Show(
							"the pullback of a k-form is a k-form",
							By(smooth, form, PullbackForm.At(M, N, k, f, ω)))
					})),
				Case(
					"pullback preserves sums",
					Derive(func(b *Argument) {
						b.FixAs[targetForm]("α")
						b.FixAs[targetForm]("β")
						b.Assume()
						b.Show(
							"the families agree at each source chart, point and frame",
							Funext(),
							Derive(func(c *Argument) {
								c.FixAs[chart]("c")
								c.FixAs[point]("y")
								c.FixAs[matrix]("P")
								c.Show(
									"both summands use the same target chart and Jacobian frame, or both vanish",
									Simp(Fwd(function_module.FunAddDef), Fwd(PullbackDef), Fwd(vec_form.PullbackDef)),
									ByArith())
							}))
					})),
				Case(
					"pullback preserves real scalar multiplication",
					Derive(func(b *Argument) {
						b.FixAs[Real]("r")
						b.FixAs[targetForm]("ω")
						b.Assume()
						b.Show(
							"the families agree at each source chart, point and frame",
							Funext(),
							Derive(func(c *Argument) {
								c.FixAs[chart]("c")
								c.FixAs[point]("y")
								c.FixAs[matrix]("P")
								c.Show(
									"scaling multiplies the value at the chosen chart and Jacobian frame, and preserves zero",
									Simp(Fwd(function_module.FunSmulDef), Fwd(PullbackDef), Fwd(vec_form.PullbackDef)),
									ByArith())
							}))
					}))))
	}),
})}

var PullbackIdentity = pullbackIdentityThm{family.Add(registry.ProofEntry{
	Name: "PullbackIdentity",
	Key:  "prop_329394bd7f446e58",
	Deps: []registry.EntryLike{
		PullbackCoordinate,
		PullbackDef,
		FormOnDef,
		smooth_manifold.SmoothMapIdentity,
		vec_form.PullbackIdentity,
		vec_smooth.PartialDerivativeLocal,
	},
	Build: family.Card(Statement{
		Binders: "∀M:manifold_ops(A). " +
			"∀k:num. " +
			"∀ω:(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real).",
		Hypotheses: []string{"manifold_form_on(M, k, ω)"},
		Conclusion: "manifold_form_pullback(M, M, k, identity_map, ω) = ω",
	},
		"For each compatible source chart choose that same chart as the fixed target in "+
			"PullbackCoordinate on the full chart image. The coordinate expression agrees "+
			"locally with the identity, so vec_form.PullbackIdentity recovers the component. "+
			"Both families vanish on incompatible charts and outside the chart images."),
})}

// PullbackCompose — pulling a form on L back along g and then along f is
// pulling it back along g ∘ f. Both sides vanish off the compatible charts
// of M and their chart images. At a coordinate point y of a compatible chart
// c, compatible charts d of N and e of L put y in the map domains of c, d, f
// and of c, e, g ∘ f; on the open intersection W of the two, the coordinate
// map of f lands in the map domain of d, e and g, and the coordinate map of g
// after it is the coordinate map of g ∘ f. PullbackCoordinate reads the
// pullbacks along f and along g ∘ f on W in these fixed charts, and
// PullbackOnMapDomain the pullback along g on its map domain, and on W the
// two Euclidean pullbacks are one along the coordinate map of g ∘ f
// (vec_form.PullbackLocalFactor).
var PullbackCompose = pullbackComposeThm{family.Add(registry.ProofEntry{
	Name: "PullbackCompose",
	Key:  "prop_f7825e59551d7c34",
	Build: family.Theorem(Statement{
		Binders: "∀M:manifold_ops(A). " +
			"∀N:manifold_ops(B). " +
			"∀L:manifold_ops(C). " +
			"∀k:num. " +
			"∀f:(A → B). " +
			"∀g:(B → C). " +
			"∀ω:(prod(set(C), C → num → real) → (num → real) → (num → num → real) → real).",
		Hypotheses: []string{
			"smooth_manifold_map(M, N, f)",
			"smooth_manifold_map(N, L, g)",
			"manifold_form_on(L, k, ω)",
		},
		Conclusion: "manifold_form_pullback(M, N, k, f, manifold_form_pullback(N, L, k, g, ω)) = " +
			"manifold_form_pullback(M, L, k, g ∘ f, ω)",
	}, func(
		a *Argument,
		M *Expr[smooth_manifold.ManifoldOps[A]],
		N *Expr[smooth_manifold.ManifoldOps[B]],
		L *Expr[smooth_manifold.ManifoldOps[C]],
		k *Expr[Nat],
		f *Arrow[A, B],
		g *Arrow[B, C],
		ω *Expr[Fun3[Prod[Set[C], Fun2[C, Nat, Real]], Fun[Nat, Real], Fun2[Nat, Nat, Real], Real]],
		smoothF, smoothG, form Fact,
	) {
		n := a.TermAs[Nat]("M.dim")
		m := a.TermAs[Nat]("N.dim")
		l := a.TermAs[Nat]("L.dim")
		gf := a.TermAs[Fun[A, C]]("g ∘ f")
		pulled := a.TermAs[Fun3[Prod[Set[B], Fun2[B, Nat, Real]], Fun[Nat, Real], Fun2[Nat, Nat, Real], Real]](
			"manifold_form_pullback(N, L, k, g, ω)")
		smoothGF := a.Have(
			"g ∘ f is smooth",
			"smooth_manifold_map(M, L, g ∘ f)",
			By(smoothF, smoothG, smooth_manifold.SmoothMapCompose.At(M, N, L, f, g)))
		pulledForm := a.Have(
			"the pullback of ω along g is a k-form on N",
			"manifold_form_on(N, k, manifold_form_pullback(N, L, k, g, ω))",
			By(smoothG, form, PullbackForm.At(N, L, k, g, ω)))
		a.Show(
			"the two forms agree at every chart, coordinate point and frame",
			Funext(),
			Derive(func(b *Argument) {
				c := b.FixAs[Prod[Set[A], Fun2[A, Nat, Real]]]("c")
				y := b.FixAs[Fun[Nat, Real]]("y")
				b.FixAs[Fun2[Nat, Nat, Real]]("P")
				inChart := b.Assuming(
					b.Term("compatible_chart(M, c) ∧ y ∈ «chart image»(c)"),
					"off the compatible charts and their chart images both forms are zero",
					Simp(Fwd(PullbackDef)),
					Refl())
				held := b.Conjuncts(
					inChart,
					"c is a compatible chart",
					"y is a coordinate point of c")
				compatibleC, inImage := held[0], held[1]
				d, aroundF := b.ObtainAs[Prod[Set[B], Fun2[B, Nat, Real]]](
					"a compatible chart d of N has y in the map domain of c, d and f",
					"∃d:prod(set(B), B → num → real). compatible_chart(N, d) ∧ y ∈ «map domain»(c, d, f)",
					By(smoothF, compatibleC, inImage, smooth_manifold.TargetChartAround.At(M, N, f, c, y)))
				e, aroundGF := b.ObtainAs[Prod[Set[C], Fun2[C, Nat, Real]]](
					"and a compatible chart e of L has y in the map domain of c, e and g ∘ f",
					"∃e:prod(set(C), C → num → real). compatible_chart(L, e) ∧ y ∈ «map domain»(c, e, g ∘ f)",
					By(smoothGF, compatibleC, inImage, smooth_manifold.TargetChartAround.At(M, L, gf, c, y)))
				dHeld := b.Conjuncts(
					aroundF,
					"d is compatible",
					"and y lies in the map domain of c, d and f")
				eHeld := b.Conjuncts(
					aroundGF,
					"e is compatible",
					"and y lies in the map domain of c, e and g ∘ f")
				compatibleD, compatibleE := dHeld[0], eHeld[0]
				cInjective := b.Have(
					"c is injective on its domain",
					"injective_on(fst(c), snd(c))",
					By(compatibleC, smooth_manifold.CompatibleChartInjective.At(M, c)))
				dInjective := b.Have(
					"and so is d on its domain",
					"injective_on(fst(d), snd(d))",
					By(compatibleD, smooth_manifold.CompatibleChartInjective.At(N, d)))
				throughCD := b.Conjuncts(
					GroupPremises(
						smoothF, compatibleC, compatibleD, smooth_manifold.CoordinateMapSmooth.At(M, N, f, c, d)),
					"the map domain of c, d and f is open",
					"and the coordinate map of f from c to d is smooth on it")
				throughDE := b.Conjuncts(
					GroupPremises(
						smoothG, compatibleD, compatibleE, smooth_manifold.CoordinateMapSmooth.At(N, L, g, d, e)),
					"the map domain of d, e and g is open",
					"and the coordinate map of g from d to e is smooth on it")
				ceOpen := b.Have(
					"the map domain of c, e and g ∘ f is open",
					"«map domain»(c, e, g ∘ f) ∈ euclidean_topology(M.dim)",
					By(smoothGF, compatibleC, compatibleE, smooth_manifold.CoordinateMapSmooth.At(M, L, gf, c, e)))
				W, WDef := b.LetAs[Set[Fun[Nat, Real]]]("W", "«map domain»(c, d, f) ∩ «map domain»(c, e, g ∘ f)")
				WOpen := b.Have(
					"so W, where both coordinate maps are defined, is open",
					"W ∈ euclidean_topology(M.dim)",
					By(
						WDef,
						throughCD[0],
						ceOpen,
						topological_space.InterOpen,
						euclidean_topology.EuclideanTopology.At(n)))
				over := b.Have(
					"so a point of W lies over a point that f carries into d and g ∘ f into e",
					Statement{
						Binders:    "∀z:(num → real).",
						Hypotheses: []string{"z ∈ W"},
						Conclusion: "f(«chart inverse»(c)(z)) ∈ fst(d) ∧ (g ∘ f)(«chart inverse»(c)(z)) ∈ fst(e)",
					},
					Derive(func(bz *Argument) {
						z := bz.FixAs[Fun[Nat, Real]]("z")
						inW := bz.Assume()
						bz.Show(
							"z lies in both map domains",
							BySets(
								inW,
								WDef,
								cInjective,
								smooth_manifold.MapDomainPointIn.At(c, d, f, z),
								smooth_manifold.MapDomainPointIn.At(c, e, gf, z)))
					}))
				inChartImage := b.Have(
					"W lies in the chart image of c",
					"W ⊆ «chart image»(c)",
					BySets(WDef))
				factors := b.Have(
					"on W the coordinate map of f lands in the map domain of d, e and g, "+
						"and the coordinate map of g after it is the coordinate map of g ∘ f",
					Statement{
						Binders:    "∀z:(num → real).",
						Hypotheses: []string{"z ∈ W"},
						Conclusion: "«coordinate map»(c, d, f)(z) ∈ «map domain»(d, e, g) ∧ " +
							"«coordinate map»(d, e, g)(«coordinate map»(c, d, f)(z)) = «coordinate map»(c, e, g ∘ f)(z)",
					},
					Derive(func(bz *Argument) {
						z := bz.FixAs[Fun[Nat, Real]]("z")
						inW := bz.Assume()
						point := bz.TermAs[B]("f(«chart inverse»(c)(z))")
						landed := bz.Have(
							"f carries the point of c over z into d, and g carries its image into e",
							"f(«chart inverse»(c)(z)) ∈ fst(d) ∧ g(f(«chart inverse»(c)(z))) ∈ fst(e)",
							By(Normalized, inW, over.At(z), functions.ComposeApply.At(g, f)))
						bz.Show(
							"in d-coordinates that point lies in the map domain of d, e and g, and the inverse of d returns it",
							Simp(Fwd(functions.ComposeApply)),
							By(
								landed,
								dInjective,
								set_image.FunInImage.At(
									bz.TermAs[Fun2[B, Nat, Real]]("snd(d)"),
									bz.TermAs[Set[B]]("«chartPreimage»(d, g, fst(e))"),
									point),
								functions.InverseOnLeft.At(
									bz.TermAs[Set[B]]("fst(d)"), bz.TermAs[Fun2[B, Nat, Real]]("snd(d)"), point)))
					}))
				yInW := b.Have(
					"y lies in W",
					"y ∈ W",
					BySets(WDef, dHeld[1], eHeld[1]))
				inSourceDomain := b.Have(
					"W lies in the map domain of c, d and f",
					"W ⊆ «map domain»(c, d, f)",
					BySets(WDef))
				toD := b.VecFunAt[Real](n, m, "«coordinate map»(c, d, f)")
				toDOnW := b.Have(
					"so the coordinate map of f is smooth on W",
					"vec_smooth_map_on⟨M.dim, N.dim⟩(W, «coordinate map»(c, d, f))",
					By(
						inSourceDomain,
						throughCD[1],
						vec_smooth.VecSmoothMapSubset.At(
							b.TermAs[Set[Fun[Nat, Real]]]("«map domain»(c, d, f)"),
							W,
							toD)))
				gDomain := b.TermAs[Set[Fun[Nat, Real]]]("«map domain»(d, e, g)")
				formE := b.Have(
					"ω reads a Euclidean form in e",
					"vec_form_on⟨L.dim⟩(«chart image»(e), k, ω(e))",
					By(form, compatibleE, FormComponent.At(L, k, ω, e)))
				fromD := b.VecFunAt[Real](m, l, "«coordinate map»(d, e, g)")
				toE := b.VecFunAt[Real](n, l, "«coordinate map»(c, e, g ∘ f)")
				ωe := b.TermAs[euclideanForm]("ω(e)")
				zero := b.TermAs[Fun[matrix, Real]]("λQ:(num → num → real). &0")
				b.Show(
					"so both sides are the coordinate pullback of ω(e) along the coordinate map of g ∘ f at y",
					CalcEq(
						Leg(
							b.Term("vec_form_pullback⟨M.dim, N.dim⟩(W, "+
								"    k, "+
								"    «coordinate map»(c, d, f), "+
								"    manifold_form_pullback(N, L, k, g, ω, d), "+
								"    y, "+
								"    P)"),
							"on W the pullback along f reads the pulled-back form in d",
							By(
								yInW,
								functions.NormalizeOnIn.At(
									W,
									zero,
									b.TermAs[euclideanForm](
										"manifold_form_pullback(M, N, k, f, manifold_form_pullback(N, L, k, g, ω), c)"),
									y),
								smoothF,
								pulledForm,
								compatibleC,
								compatibleD,
								inChartImage,
								over,
								PullbackCoordinate.At(M, N, k, f, pulled, c, d, W))),
						Leg(
							b.Term("vec_form_pullback⟨M.dim, N.dim⟩(W, "+
								"    k, "+
								"    «coordinate map»(c, d, f), "+
								"    normalize_on(«map domain»(d, e, g), "+
								"        λQ:(num → num → real). &0, "+
								"        manifold_form_pullback(N, L, k, g, ω, d)), "+
								"    y, "+
								"    P)"),
							"at y it reads that form at the d-coordinates of f(x), which lie in the map domain of d, e and g",
							Simp(Fwd(vec_form.PullbackDef), Fwd(yInW)),
							By(yInW, factors.At(y), functions.NormalizeOnIn)),
						Leg(
							b.Term("vec_form_pullback⟨M.dim, N.dim⟩(W, "+
								"    k, "+
								"    «coordinate map»(c, d, f), "+
								"    vec_form_pullback⟨N.dim, L.dim⟩(«map domain»(d, e, g), k, «coordinate map»(d, e, g), ω(e)), "+
								"    y, "+
								"    P)"),
							"there the pullback along g reads ω in e",
							By(smoothG, form, compatibleD, compatibleE, PullbackOnMapDomain.At(N, L, k, g, ω, d, e))),
						Leg(
							b.Term("vec_form_pullback⟨M.dim, L.dim⟩(W, k, «coordinate map»(c, e, g ∘ f), ω(e), y, P)"),
							"on the open W, pulling back along the coordinate map of f and "+
								"then that of g is pulling back along the coordinate map of g ∘ f",
							By(
								WOpen,
								set_order.SubsetRefl.At(W),
								throughDE[0],
								toDOnW,
								throughDE[1],
								factors,
								formE,
								vec_form.PullbackLocalFactor.At(
									k,
									W,
									gDomain,
									W,
									b.TermAs[Set[Fun[Nat, Real]]]("«chart image»(e)"),
									toD,
									fromD,
									toE,
									ωe),
								yInW,
								functions.NormalizeOnIn.At(
									W,
									zero,
									b.TermAs[euclideanForm]("vec_form_pullback⟨M.dim, N.dim⟩(W, "+
										"    k, "+
										"    «coordinate map»(c, d, f), "+
										"    vec_form_pullback⟨N.dim, L.dim⟩(«map domain»(d, e, g), k, «coordinate map»(d, e, g), ω(e)))"),
									y))),
						FinalLeg(
							"and on W the pullback along g ∘ f reads ω in e",
							By(
								yInW,
								functions.NormalizeOnIn.At(
									W, zero, b.TermAs[euclideanForm]("manifold_form_pullback(M, L, k, g ∘ f, ω, c)"), y),
								smoothGF,
								form,
								compatibleC,
								compatibleE,
								inChartImage,
								over,
								PullbackCoordinate.At(M, L, k, gf, ω, c, e, W)))))
			}))
	}),
})}

var PullbackWedge = pullbackWedgeThm{family.Add(registry.ProofEntry{
	Name: "PullbackWedge",
	Key:  "prop_620078ec9430bf9e",
	Deps: []registry.EntryLike{
		PullbackCoordinate,
		PullbackForm,
		WedgeForm,
		WedgeDef,
		vec_form.PullbackWedge,
	},
	Build: family.Card(Statement{
		Binders: "∀M:manifold_ops(A). " +
			"∀N:manifold_ops(B). " +
			"∀p q:num. " +
			"∀f:(A → B). " +
			"∀α β:(prod(set(B), B → num → real) → (num → real) → (num → num → real) → real).",
		Hypotheses: []string{
			"smooth_manifold_map(M, N, f)",
			"manifold_form_on(N, p, α)",
			"manifold_form_on(N, q, β)",
		},
		Conclusion: "manifold_form_pullback(M, N, p + q, f, manifold_form_wedge(N, p, q, α, β)) = " +
			"manifold_form_wedge(M, " +
			"    p, " +
			"    q, " +
			"    manifold_form_pullback(M, N, p, f, α), " +
			"    manifold_form_pullback(M, N, q, f, β))",
	},
		"Near each source coordinate point use the same fixed target chart for both "+
			"factors and their product. PullbackCoordinate reduces the equation to "+
			"vec_form.PullbackWedge on that open region. The wedge and pullback normalizations "+
			"agree everywhere outside those map domains and on incompatible charts."),
})}

// PullbackExteriorDerivative — pulling back along a smooth map f commutes
// with the exterior derivative: d(f*ω) = f*(dω). Off the compatible charts
// of M and their chart images both forms are zero. At a coordinate
// point y of a compatible chart c, a compatible chart d of N puts y in the
// map domain W of c and d, an open set inside the chart image of c.
// The derivative at y only reads the expression of f*ω near y
// (vec_form.ExteriorDerivativeRestrict), and on W that expression is the
// Euclidean pullback of ω(d) along the fixed coordinate map of f from c to
// d; the Euclidean derivative commutes with that pullback
// (vec_form.PullbackExteriorDerivative), and the derivative of ω(d) is the
// d component of dω, whose pullback on W is the expression of f*(dω).
var PullbackExteriorDerivative = pullbackExteriorDerivativeThm{family.Add(registry.ProofEntry{
	Name: "PullbackExteriorDerivative",
	Key:  "prop_bdc07fcfc18625c0",
	Reading: "The target-chart choice is replaced by a fixed chart on " +
		"an open neighbourhood before differentiating. Differentiating the " +
		"pointwise chart choice itself is neither required nor justified.",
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
		Conclusion: "manifold_exterior_derivative(M, k, manifold_form_pullback(M, N, k, f, ω)) = " +
			"manifold_form_pullback(M, N, k + 1, f, manifold_exterior_derivative(N, k, ω))",
	}, func(
		a *Argument,
		M *Expr[smooth_manifold.ManifoldOps[A]],
		N *Expr[smooth_manifold.ManifoldOps[B]],
		k *Expr[Nat],
		f *Arrow[A, B],
		ω *Expr[Fun3[Prod[Set[B], Fun2[B, Nat, Real]], Fun[Nat, Real], Fun2[Nat, Nat, Real], Real]],
		smooth, form Fact,
	) {
		n := a.TermAs[Nat]("M.dim")
		m := a.TermAs[Nat]("N.dim")
		derivative := a.TermAs[Fun3[targetChart, point, matrix, Real]](
			"manifold_exterior_derivative(N, k, ω)")
		derivativeForm := a.Have(
			"dω is a (k + 1)-form on N",
			"manifold_form_on(N, k + 1, manifold_exterior_derivative(N, k, ω))",
			By(form, ExteriorDerivativeForm.At(N, k, ω)))
		a.Show(
			"the two forms agree at every chart, coordinate point and frame",
			Funext(),
			Derive(func(b *Argument) {
				c := b.FixAs[chart]("c")
				y := b.FixAs[point]("y")
				P := b.FixAs[matrix]("P")
				image := b.TermAs[Set[point]]("«chart image»(c)")
				pulled := b.TermAs[Fun3[chart, point, matrix, Real]]("manifold_form_pullback(M, N, k, f, ω)")
				pulledAtC := b.TermAs[euclideanForm]("manifold_form_pullback(M, N, k, f, ω, c)")
				nextDegree := b.TermAs[Nat]("k + 1")
				compatible := b.Assuming(
					b.Term("compatible_chart(M, c)"),
					"off the compatible charts both forms are zero",
					Given(func(q *Argument, incompatible Fact) {
						q.Show(
							"the chart guards of the exterior derivative and of the pullback fail",
							By(
								incompatible,
								ExteriorDerivativeDef.At(M, k, pulled, c),
								PullbackDef.At(M, N, nextDegree, f, derivative, c, y, P)))
					}))
				inImage := b.Assuming(
					b.Term("y ∈ «chart image»(c)"),
					"off the chart image of c both forms are zero",
					Given(func(q *Argument, outside Fact) {
						q.Show(
							"the Euclidean derivative and the pullback vanish off the chart image",
							By(
								compatible,
								outside,
								ExteriorDerivativeDef.At(M, k, pulled, c),
								PullbackDef.At(M, N, nextDegree, f, derivative, c, y, P),
								vec_form.ExteriorDerivativeDef.At(k, image, pulledAtC, q.VecAt[Real](n, "y"), P)))
					}))
				d, around := b.ObtainAs[targetChart](
					"a compatible chart d of N has y in its map domain W with c",
					"∃d:prod(set(B), B → num → real). compatible_chart(N, d) ∧ y ∈ «map domain»(c, d, f)",
					By(smooth, compatible, inImage, smooth_manifold.TargetChartAround.At(M, N, f, c, y)))
				dHeld := b.Conjuncts(
					around,
					"d is a compatible chart of N",
					"y lies in W")
				targetCompatible, inW := dHeld[0], dHeld[1]
				W := b.TermAs[Set[point]]("«map domain»(c, d, f)")
				coordinates := b.Conjuncts(
					GroupPremises(
						smooth, compatible, targetCompatible, smooth_manifold.CoordinateMapSmooth.At(M, N, f, c, d)),
					"W is open",
					"and the coordinate map of f from c to d is smooth on it")
				inside := b.Have(
					"W lies in the chart image of c",
					"«map domain»(c, d, f) ⊆ «chart image»(c)",
					BySets())
				injective := b.Have(
					"c is one-to-one on its domain",
					"injective_on(fst(c), snd(c))",
					By(compatible, smooth_manifold.CompatibleChartInjective.At(M, c)))
				into := b.Have(
					"the coordinate map carries W into the chart image of d",
					"∀z:(num → real). z ∈ «map domain»(c, d, f) ⇒ «coordinate map»(c, d, f)(z) ∈ «chart image»(d)",
					By(injective, CoordinateMapInChartImage))
				target := b.Have(
					"ω is a k-form on the chart image of d",
					"vec_form_on⟨N.dim⟩(«chart image»(d), k, ω(d))",
					By(targetCompatible, form, FormComponent.At(N, k, ω, d)))
				zero := b.TermAs[Fun[matrix, Real]]("λQ:(num → num → real). &0")
				b.Show(
					"following y through the fixed chart d",
					CalcEq(
						Leg(
							b.Term("vec_exterior_derivative⟨M.dim⟩(«map domain»(c, d, f), "+
								"    k, "+
								"    normalize_on(«map domain»(c, d, f), "+
								"        λQ:(num → num → real). &0, "+
								"        manifold_form_pullback(M, N, k, f, ω, c)), "+
								"    y, "+
								"    P)"),
							"on the open W inside the chart image of c, the derivative at y is that of the restriction to W",
							By(
								compatible,
								inW,
								inside,
								coordinates[0],
								ExteriorDerivativeDef.At(M, k, pulled, c),
								vec_form.ExteriorDerivativeRestrict.At(
									n,
									k,
									image,
									W,
									pulledAtC),
								functions.NormalizeOnIn.At(
									W,
									zero,
									b.TermAs[Fun[point, Fun[matrix, Real]]](
										"vec_exterior_derivative⟨M.dim⟩(«chart image»(c), k, manifold_form_pullback(M, N, k, f, ω, c))"),
									y))),
						Leg(
							b.Term("vec_exterior_derivative⟨M.dim⟩(«map domain»(c, d, f), "+
								"    k, "+
								"    vec_form_pullback⟨M.dim, N.dim⟩(«map domain»(c, d, f), k, «coordinate map»(c, d, f), ω(d)), "+
								"    y, "+
								"    P)"),
							"on W the expression of f*ω is the Euclidean pullback of ω(d)",
							By(smooth, form, compatible, targetCompatible, PullbackOnMapDomain.At(M, N, k, f, ω, c, d))),
						Leg(
							b.Term("vec_form_pullback⟨M.dim, N.dim⟩(«map domain»(c, d, f), "+
								"    k + 1, "+
								"    «coordinate map»(c, d, f), "+
								"    vec_exterior_derivative⟨N.dim⟩(«chart image»(d), k, ω(d)), "+
								"    y, "+
								"    P)"),
							"the Euclidean derivative commutes with the pullback along the smooth coordinate map",
							By(
								coordinates[0],
								coordinates[1],
								into,
								target,
								vec_form.PullbackExteriorDerivative.At(
									k,
									W,
									b.TermAs[Set[point]]("«chart image»(d)"),
									b.VecFunAt[Real](n, m, "«coordinate map»(c, d, f)"),
									b.TermAs[euclideanForm]("ω(d)")))),
						FinalLeg(
							"the derivative of ω(d) is the d component of dω, whose pullback on W is the expression of f*(dω)",
							By(
								targetCompatible,
								inW,
								smooth,
								compatible,
								derivativeForm,
								ExteriorDerivativeDef.At(N, k, ω, d),
								PullbackOnMapDomain.At(M, N, nextDegree, f, derivative, c, d),
								functions.NormalizeOnIn.At(
									W,
									zero,
									b.TermAs[Fun[point, Fun[matrix, Real]]](
										"manifold_form_pullback(M, N, k + 1, f, manifold_exterior_derivative(N, k, ω), c)"),
									y)))))
			}))
	}),
})}

// PullbackFunctionForm — pulling back the 0-form of a function s along a
// map f that carries the points of M to points of N, N carrying a smooth
// atlas, gives the 0-form of s ∘ f. At a coordinate point y of a compatible
// chart c, over the point x of c, the pullback reads the 0-form of s through
// the chart d of the target it chooses around f(x); a 0-form does not see
// the Jacobian, and d reads the 0-form of s at f(x) as s(f(x)). Off the
// compatible charts and their chart images both forms are zero.
var PullbackFunctionForm = pullbackFunctionFormThm{family.Add(registry.ProofEntry{
	Name: "PullbackFunctionForm",
	Key:  "prop_98c2f4be3e31d6ce",
	Build: family.Theorem(Statement{
		Binders: "∀M:manifold_ops(A). ∀N:manifold_ops(B). ∀f:(A → B). ∀s:(B → real).",
		Hypotheses: []string{
			"smooth_atlas⟨N.dim⟩(N.topology, N.atlas)",
			"∀x:A. x ∈ ⋃M.topology ⇒ f(x) ∈ ⋃N.topology",
		},
		Conclusion: "manifold_form_pullback(M, N, 0, f, manifold_function_form(N, s)) = " +
			"manifold_function_form(M, s ∘ f)",
	}, func(
		a *Argument,
		M *Expr[smooth_manifold.ManifoldOps[A]],
		N *Expr[smooth_manifold.ManifoldOps[B]],
		f *Arrow[A, B],
		s *Arrow[B, Real],
		atlas, into Fact,
	) {
		a.Show(
			"at each chart, coordinate point and vectors the two forms agree",
			Funext(),
			Derive(func(b *Argument) {
				c := b.FixAs[Prod[Set[A], Fun2[A, Nat, Real]]]("c")
				y := b.FixAs[Fun[Nat, Real]]("y")
				b.FixAs[Fun2[Nat, Nat, Real]]("P")
				inChart := b.Assuming(
					b.Term("compatible_chart(M, c) ∧ y ∈ «chart image»(c)"),
					"off the compatible charts and their chart images both forms are zero",
					Simp(Fwd(PullbackDef), Fwd(FunctionFormDef)),
					Refl())
				held := b.Conjuncts(
					inChart,
					"c is a compatible chart",
					"y is a coordinate point of c")
				x := b.TermAs[A]("«chart inverse»(c)(y)")
				inSpace := b.Have(
					"the point x of c over y lies in the domain of c, which is open, so x is a point of the manifold",
					"«chart inverse»(c)(y) ∈ ⋃M.topology",
					BySets(
						held[0],
						held[1],
						functions.InverseOnIn.At(
							b.TermAs[Set[A]]("fst(c)"),
							b.TermAs[Fun[A, Fun[Nat, Real]]]("snd(c)"),
							y),
						smooth_manifold.CompatibleChartDomainOpen.At(M, c)))
				_, chosen := b.ObtainChosen(
					"f carries x into N, so the pullback chooses a compatible chart of N around f(x)",
					"∃d:prod(set(B), B → num → real). compatible_chart(N, d) ∧ f(«chart inverse»(c)(y)) ∈ fst(d)",
					smooth_manifold.CompatibleChartAround.At(N, f.Apply(x)),
					atlas,
					into.At(x),
					inSpace)
				reading := b.Have(
					"so read through that chart at the coordinates of "+
						"f(x), whatever the vectors, the 0-form of s is s(f(x))",
					"∀P:(num → num → real). "+
						"    manifold_function_form(N, "+
						"        s, "+
						"        «target chart», "+
						"        snd(«target chart», f(«chart inverse»(c)(y))), "+
						"        P) = "+
						"    s(f(«chart inverse»(c)(y)))",
					By(chosen, FunctionFormInChart))
				b.Show(
					"the pullback reads the 0-form of s at f(x), ignoring the "+
						"Jacobian, and s(f(x)) is the value of the 0-form of s ∘ f at y",
					Simp(Fwd(PullbackDef)),
					Simp(Fwd(vec_form.PullbackDef), Fwd(functions.ComposeApply), Fwd(reading)),
					Simp(Fwd(FunctionFormDef)),
					Refl())
			}))
	}),
})}
