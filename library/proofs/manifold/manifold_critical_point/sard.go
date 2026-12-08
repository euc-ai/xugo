// Countable coordinate reduction gives manifold Sard and density of all regular values.

package manifold_critical_point

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/manifold/smooth_manifold"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinal"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/topology/continuous"
	"github.com/euc-ai/xugo/library/proofs/topology/topological_space"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_critical_point"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_null"
	"github.com/euc-ai/xugo/library/registry"
)

// ManifoldSard — the critical values of a smooth map between manifolds
// form a null set of the target: second countability of the source gives
// a countable cover by atlas chart domains, and in each compatible target
// chart the critical values over each such domain lie among the critical
// values of a coordinate map, null by Euclidean Sard on its open
// «map domain»; a countable union of null sets is null.
var ManifoldSard = manifoldSardThm{family.Add(registry.ProofEntry{
	Name: "ManifoldSard",
	Key:  "prop_426c50e90a5c0a6d",
	Reading: "No compactness is needed: f is any smooth map, and no part of the source is singled " +
		"out. The claim covers all critical values, the image of every critical point, not of those " +
		"in one chart. A zero-dimensional target has none: there every coordinate differential is onto.",
	Build: family.Sections(Statement{
		Binders: "∀n m:num. " +
			"∀T:set(set(A)). " +
			"∀𝒜:set(prod(set(A), A → num → real)). " +
			"∀S:set(set(B)). " +
			"∀ℬ:set(prod(set(B), B → num → real)). " +
			"∀f:(A → B).",
		Hypotheses: []string{
			"smooth_manifold_map⟨n, m⟩(T, 𝒜, S, ℬ, f)",
		},
		Conclusion: "manifold_null_set⟨m⟩(S, ℬ, image(f, «critical points»))",
		Abbrev: Abbrev{
			{Name: "critical points", Text: "{x:A | manifold_critical_point⟨n, m⟩(T, 𝒜, S, ℬ, f, x)}"},
			{Name: "chart critical values", Text: "λd:prod(set(B), B → num → real). " +
				"    image(snd(d), image(f, «critical points») ∩ fst(d))"},
			{Name: "patch values", Text: "λd:prod(set(B), B → num → real). λU:set(A). " +
				"    image(snd(d), image(f, «critical points» ∩ U) ∩ fst(d))"},
			{Name: "patch family", Text: "λd:prod(set(B), B → num → real). λD:set(set(A)). " +
				"    image(«patch values»(d), D)"},
		},
	},
		func(ctx *Script, headline string) *GoalStackNode {
			type sourceChart = Prod[Set[A], Fun2[A, Nat, Real]]
			type targetChart = Prod[Set[B], Fun2[B, Nat, Real]]

			// chartPairSard — Sard in one chart pair: a critical value over the
			// source chart, read in the target chart, is a critical value of the
			// coordinate map (CriticalPointCoordinate), smooth on an open domain
			// (CoordinateMapSmooth), so Euclidean Sard makes the patch null.
			chartPairSard := ctx.Lemma(Statement{
				Binders: "∀n m:num. " +
					"∀T:set(set(A)). " +
					"∀𝒜:set(prod(set(A), A → num → real)). " +
					"∀S:set(set(B)). " +
					"∀ℬ:set(prod(set(B), B → num → real)). " +
					"∀f:(A → B). " +
					"∀c:prod(set(A), A → num → real). " +
					"∀d:prod(set(B), B → num → real).",
				Hypotheses: []string{
					"smooth_manifold_map⟨n, m⟩(T, 𝒜, S, ℬ, f)",
					"compatible_chart⟨n⟩(T, 𝒜, c)",
					"compatible_chart⟨m⟩(S, ℬ, d)",
				},
				Conclusion: "vec_null_set⟨m⟩(«patch values»(d, fst(c)))",
				Abbrev: Abbrev{
					{Name: "coordinate critical values", Text: "image(«coordinate map»(c, d, f), " +
						"    {u:num → real | " +
						"        u ∈ «map domain»(c, d, f) ∧ vec_critical_point⟨n, m⟩(«coordinate map»(c, d, f), u)})"},
				},
			}, func(
				a *Argument,
				n, m *Expr[Nat],
				T *Expr[Set[Set[A]]],
				𝒜 *Expr[Set[sourceChart]],
				S *Expr[Set[Set[B]]],
				ℬ *Expr[Set[targetChart]],
				f *Arrow[A, B],
				c *Expr[sourceChart],
				d *Expr[targetChart],
				smoothMap, sourceCompatible, targetCompatible Fact,
			) {
				chart := a.Have(
					"The compatible source chart is a chart",
					"manifold_chart⟨n⟩(T, c)",
					By(sourceCompatible, smooth_manifold.CompatibleChartDef.At(n, T, 𝒜, c)),
				)
				coordinates := a.Conjuncts(
					GroupPremises(
						smoothMap,
						sourceCompatible,
						targetCompatible,
						smooth_manifold.CoordinateMapSmooth.At(n, m, T, 𝒜, S, ℬ, f, c, d)),
					"The active coordinate domain is Euclidean open",
					"The coordinate expression is smooth on the active domain")
				domainOpen, coordinateSmooth := coordinates[0], coordinates[1]
				domain := a.TermAs[Set[Fun[Nat, Real]]]("«map domain»(c, d, f)")
				contained := a.Have(
					"The coordinate patch lies among the Euclidean critical values",
					"«patch values»(d, fst(c)) ⊆ «coordinate critical values»",
					Simp(Fwd(set_basic.SubsetDef)),
					Derive(func(atY *Argument) {
						atY.FixAs[Fun[Nat, Real]]("y")
						inPatch := atY.Assume()
						x, criticalPreimage := atY.ObtainAs[A](
							"The coordinate value comes from a critical point in the two chart domains",
							"∃x:A. "+
								"    manifold_critical_point⟨n, m⟩(T, 𝒜, S, ℬ, f, x) ∧ "+
								"    x ∈ fst(c) ∧ "+
								"    f(x) ∈ fst(d) ∧ "+
								"    y = snd(d)(f(x))",
							BySets(inPatch),
							Named("x"),
						)
						point := atY.Conjuncts(
							criticalPreimage,
							"The preimage is critical",
							"The preimage lies in the source chart",
							"The value lies in the target chart",
							"The target coordinate equals the patch value")
						u := atY.TermAs[Fun[Nat, Real]]("snd(c)(x)")
						inDomain := atY.Have(
							"The source coordinate lies in the active domain",
							"snd(c)(x) ∈ «map domain»(c, d, f)",
							BySets(point[1], point[2]),
						)
						critical := atY.Have(
							"The source coordinate is critical for the coordinate map",
							"vec_critical_point⟨n, m⟩(«coordinate map»(c, d, f), snd(c)(x))",
							By(
								point[0],
								point[1],
								point[2],
								sourceCompatible,
								targetCompatible,
								smoothMap,
								CriticalPointCoordinate.At(n, m, T, 𝒜, S, ℬ, f, x, c, d)),
						)
						verifiedValue := atY.Have(
							"The coordinate map takes the source coordinate to the patch value",
							"y = «coordinate map»(c, d, f)(snd(c)(x))",
							By(
								point[3],
								point[1],
								chart,
								smooth_manifold.ChartInjective.At(n, T, c),
								smooth_manifold.CoordinateMapAtChartPoint.At(c, d, f, x)),
						)
						atY.Do(Simp(Fwd(set_basic.InImage)))
						atY.Take(u)
						atY.Show(
							"The source coordinate witnesses critical-value membership",
							BySets(verifiedValue, inDomain, critical))
					}),
				)
				euclideanSard := vec_critical_point.SmoothSard.At(domain,
					a.VecFunAt[Real](n, m, "«coordinate map»(c, d, f)"))
				a.Show(
					"Euclidean Sard makes the patch null",
					By(
						contained,
						domainOpen,
						coordinateSmooth,
						euclideanSard,
						vec_null.NullSubset.At(
							m,
							a.TermAs[Set[Fun[Nat, Real]]]("«patch values»(d, fst(c))"),
							a.TermAs[Set[Fun[Nat, Real]]]("«coordinate critical values»"))))
			})

			return ctx.Theorem(headline, func(
				a *Argument,
				n, m *Expr[Nat],
				T *Expr[Set[Set[A]]],
				𝒜 *Expr[Set[sourceChart]],
				S *Expr[Set[Set[B]]],
				ℬ *Expr[Set[targetChart]],
				f *Arrow[A, B],
				smoothMap Fact,
			) {
				a.Do(Unfold(NullSetDef))
				mapProperties := a.Conjuncts(
					a.Unfolded(smoothMap, smooth_manifold.SmoothMapDef),
					"The source is a smooth manifold",
					"The target is a smooth manifold",
					"The map is continuous",
					"The coordinate maps between atlas charts are smooth",
				)
				sourceManifold, continuousMap := mapProperties[0], mapProperties[2]
				criticalInSource := a.Have(
					"Critical points lie in the source",
					"«critical points» ⊆ ⋃T",
					Simp(Fwd(set_basic.SubsetDef)),
					Derive(func(b *Argument) {
						x := b.FixAs[A]("x")
						critical := b.Assume()
						b.Show(
							"The critical point belongs to the carrier",
							BySets(critical, CriticalPointDef.At(n, m, T, 𝒜, S, ℬ, f, x)))
					}),
				)
				valuesInTarget := a.Have(
					"Continuity sends critical points into the target",
					"image(f, «critical points») ⊆ ⋃S",
					Simp(Fwd(set_basic.SubsetDef)),
					Derive(func(b *Argument) {
						b.FixAs[B]("y")
						value := b.Assume()
						x, preimage := b.ObtainAs[A](
							"A critical value has a critical preimage",
							"∃x:A. y = f(x) ∧ x ∈ «critical points»",
							By(value, set_basic.InImage),
							Named("x"),
						)
						b.Show(
							"The value belongs to the target carrier",
							BySets(preimage, criticalInSource, continuous.MapsInto.Read(continuousMap).At(x)))
					}),
				)
				sourceAtlas := a.Have(
					"The source carries the given smooth atlas",
					"smooth_atlas⟨n⟩(T, 𝒜)",
					By(sourceManifold, smooth_manifold.ManifoldDef.At(n, T, 𝒜)))
				D, covering := a.UnpackAs[Set[Set[A]]](
					GroupPremises(sourceManifold, smooth_manifold.CountableAtlasDomains.At(n, T, 𝒜)), "D")
				cover := a.Conjuncts(
					covering,
					"The selected domains come from the atlas",
					"The selected family is countable",
					"The selected domains cover the source",
				)

				nullInCharts := a.Have(
					"Critical values are null in every compatible target chart",
					Statement{
						Binders:    "∀d:prod(set(B), B → num → real).",
						Hypotheses: []string{"compatible_chart⟨m⟩(S, ℬ, d)"},
						Conclusion: "vec_null_set⟨m⟩(«chart critical values»(d))",
					},
					Derive(func(b *Argument) {
						d := b.FixAs[targetChart]("d")
						targetCompatible := b.Assume()
						patchMap := b.TermAs[Fun[Set[A], Set[Fun[Nat, Real]]]]("«patch values»(d)")
						C := b.TermAs[Set[Set[Fun[Nat, Real]]]]("«patch family»(d, D)")
						countablePatches := b.Have(
							"The family of coordinate patches is countable",
							"countable(«patch family»(d, D))",
							By(cover[1], cardinal.CountableImage.At(patchMap, D)),
						)
						covered := b.Have(
							"The patches cover all critical values visible in the target chart",
							"«chart critical values»(d) ⊆ ⋃«patch family»(d, D)",
							BySets(criticalInSource, cover[2]),
						)
						patchesNull := b.Have(
							"Each coordinate patch is null",
							"∀V:set(num → real). V ∈ «patch family»(d, D) ⇒ vec_null_set⟨m⟩(V)",
							Derive(func(atV *Argument) {
								atV.FixAs[Set[Fun[Nat, Real]]]("V")
								inFamily := atV.Assume()
								_, patch := atV.ObtainAs[Set[A]](
									"The patch is indexed by a selected source domain",
									"∃U:set(A). V = «patch values»(d, U) ∧ U ∈ D",
									By(inFamily, set_basic.InImage),
									Named("U"),
								)
								patchParts := atV.Conjuncts(
									patch,
									"The patch consists of coordinate values over its domain",
									"The domain is selected")
								c, chartDomain := atV.ObtainAs[sourceChart](
									"Choose an atlas chart on the selected domain",
									"∃c:prod(set(A), A → num → real). U = fst(c) ∧ c ∈ 𝒜",
									BySets(patchParts[1], cover[0]),
									Named("c"),
								)
								chartParts := atV.Conjuncts(
									chartDomain,
									"The chart has the selected domain",
									"The chart belongs to the atlas")
								atV.Show(
									"Sard in the chart pair makes the patch null",
									By(
										patchParts[0],
										chartParts[0],
										smoothMap,
										targetCompatible,
										chartParts[1],
										sourceAtlas,
										smooth_manifold.AtlasMemberCompatible.At(n, T, 𝒜, c),
										At(chartPairSard, n, m, T, 𝒜, S, ℬ, f, c, d)))
							}),
						)
						b.Show(
							"The chart values lie in a countable union of null sets",
							By(
								countablePatches,
								patchesNull,
								covered,
								vec_null.NullCountableUnion.At(m, C),
								vec_null.NullSubset.At(m, b.TermAs[Set[Fun[Nat, Real]]]("«chart critical values»(d)"),
									b.TermAs[Set[Fun[Nat, Real]]]("⋃«patch family»(d, D)")),
							))
					}),
				)
				a.Show(
					"All critical values form a manifold null set",
					By(valuesInTarget, nullInCharts))
			})
		}),
})}

var RegularValuesDense = regularValuesDenseThm{family.Add(registry.ProofEntry{
	Name: "RegularValuesDense",
	Key:  "prop_8ad36ff4e7ddae98",
	Reading: "Density is relative to the whole target carrier. Smooth maps need not be onto, and " +
		"target points with empty fibers are included; the empty target satisfies the equality too.",
	Deps: []registry.EntryLike{
		RegularValueIff,
		ManifoldSard,
		NullSubset,
		NullOpenIffEmpty,
		topological_space.DenseMeetsOpen,
	},
	Build: family.Card(Statement{
		Binders: "∀n m:num. " +
			"∀T:set(set(A)). " +
			"∀𝒜:set(prod(set(A), A → num → real)). " +
			"∀S:set(set(B)). " +
			"∀ℬ:set(prod(set(B), B → num → real)). " +
			"∀f:(A → B).",
		Hypotheses: []string{
			"smooth_manifold_map⟨n, m⟩(T, 𝒜, S, ℬ, f)",
		},
		Conclusion: "closure(S, {y:B | manifold_regular_value⟨n, m⟩(T, 𝒜, S, ℬ, f, y)}) = ⋃S",
	},
		"RegularValueIff identifies the regular values with the complement of the "+
			"critical-value image inside the target carrier. If a nonempty open set missed "+
			"them it would lie in this null image by ManifoldSard, contradicting NullSubset "+
			"and NullOpenIffEmpty. DenseMeetsOpen then gives the closure equation."),
})}
