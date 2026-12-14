// Extension by zero from an open subset U. Proved here: a form on U whose support
// is closed in the manifold extends by zero to a form, extension is additive, a
// wedge whose second factor is supported in U is the extension of the wedge of the
// restrictions, and for a closed second factor ω the extension of β ∧ ω is a form
// whose exterior derivative extends dβ ∧ ω. Stated here as cards: restriction
// undoes extension (ExtendZeroRestrict), extension undoes restriction for a form
// supported in U (RestrictExtendZero), extension keeps the support
// (ExtendZeroSupport) and commutes with d (ExtendZeroExteriorDerivative), and two
// forms on open sets covering M that agree on the overlap glue uniquely via
// manifold_form_glue (FormGlue). The last two proofs above cite these cards.

package differential_form

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/manifold/smooth_manifold"
	"github.com/euc-ai/xugo/library/proofs/real/real_ring"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/proofs/topology/function_support"
	"github.com/euc-ai/xugo/library/proofs/topology/topological_space"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_form"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_smooth"
	"github.com/euc-ai/xugo/library/registry"
)

// ExtendZeroForm — a form on an open submanifold whose support is closed in
// the manifold extends by zero to a form on the manifold. At a compatible
// chart the extension is ω read at the chart cut down to U, a chart of the
// submanifold. Near the coordinate of a point of U that reading is a form, ω
// being one on the cut image; near the coordinate of a point off U, which
// lies off the support, the image of the domain off the support is open,
// the support being closed in the manifold, and the reading vanishes there.
// FormLocal glues these neighbourhoods. On an overlap of two compatible
// charts, at the coordinate of a point of U the pullback equation is ω's own
// for the two charts cut to U, whose transition agrees with theirs on the
// open cut overlap; at the coordinate of a point off U both sides vanish.
var ExtendZeroForm = extendZeroFormThm{family.Add(registry.ProofEntry{
	Name: "ExtendZeroForm",
	Key:  "prop_e6cf6db95e9a9ece",
	Reading: "Subspace closedness of the support is automatic but is not " +
		"enough. Closedness in the ambient manifold makes its complement an " +
		"open neighbourhood of every point across the extension boundary.",
	Build: family.Theorem(Statement{
		Binders: "∀M:smooth_manifold_on(A). " +
			"∀k:num. " +
			"∀U:set(A). " +
			"∀ω:(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real).",
		Hypotheses: []string{
			"U ∈ M.topology",
			"manifold_form_on(open_submanifold(M, U), k, ω)",
			"closed_in(M.topology, «support»)",
		},
		Conclusion: "manifold_form_on(M, k, manifold_form_extend_zero(M, U, ω))",
		Abbrev: Abbrev{
			{Name: "support", Text: "manifold_form_support(open_submanifold(M, U), ω)"},
			{Name: "outside support", Text: "⋃M.topology ∖ «support»"},
			{Name: "cut image", Text: "λc:prod(set(A), A → num → real). image(snd(c), fst(c) ∩ U)"},
		},
	}, func(
		a *Argument,
		manifold Fact,
		k *Expr[Nat],
		U *Expr[Set[A]],
		ω *Expr[Fun3[Prod[Set[A], Fun2[A, Nat, Real]], Fun[Nat, Real], Fun2[Nat, Nat, Real], Real]],
		open, ωForm, closed Fact,
	) {
		type chart = Prod[Set[A], Fun2[A, Nat, Real]]
		type point = Fun[Nat, Real]
		type frame = Fun2[Nat, Nat, Real]
		type reading = Fun2[point, frame, Real]
		M := a.TermAs[smooth_manifold.ManifoldOps[A]]("M")
		submanifold := a.TermAs[smooth_manifold.ManifoldOps[A]]("open_submanifold(M, U)")
		dim := a.TermAs[Nat]("M.dim")
		T := a.TermAs[Set[Set[A]]]("M.topology")
		outside := a.TermAs[Set[A]]("«outside support»")
		zeroFrame := a.TermAs[Fun[frame, Real]]("λP:(num → num → real). &0")
		topology := smooth_manifold.SmoothManifoldTopology.Read(manifold)
		atlas := smooth_manifold.SmoothManifoldAtlas.Read(manifold)
		sourceManifold := a.Have(
			"the open submanifold on U is a smooth manifold",
			"smooth_manifold_on(open_submanifold(M, U))",
			By(ωForm, FormManifold.At(submanifold, k, ω)))
		restricted := a.Have(
			"a compatible chart cut down to U is a compatible chart of the open submanifold on U",
			Statement{
				Binders:    "∀c:prod(set(A), A → num → real).",
				Hypotheses: []string{"compatible_chart(M, c)"},
				Conclusion: "compatible_chart(open_submanifold(M, U), «chart cut»(c, U))",
			},
			Derive(func(b *Argument) {
				c := b.FixAs[chart]("c")
				compatible := b.Assume()
				cutOpen := b.Have(
					"the domain of c meets U in an open set",
					"fst(c) ∩ U ∈ M.topology",
					By(
						compatible,
						open,
						smooth_manifold.CompatibleChartDomainOpen.At(M, c),
						topological_space.InterOpen.Read(topology).AsFact().At(b.TermAs[Set[A]]("fst(c)"), U)))
				b.Show(
					"c cut down to U is compatible with M, and its domain lies in U",
					By(
						manifold,
						atlas,
						compatible,
						open,
						cutOpen,
						smooth_manifold.CompatibleChartRestrict.At(M, c, b.TermAs[Set[A]]("fst(c) ∩ U")),
						smooth_manifold.OpenCompatibleChart.At(M, U, b.TermAs[chart]("«chart cut»(c, U)")),
						set_order.InterSubset,
						pairs.Fst))
			}))
		cutForm := a.Have(
			"at a compatible chart cut down to U, ω is a form on the cut image",
			Statement{
				Binders:    "∀c:prod(set(A), A → num → real).",
				Hypotheses: []string{"compatible_chart(M, c)"},
				Conclusion: "vec_form_on⟨M.dim⟩(«cut image»(c), k, ω(«chart cut»(c, U)))",
			},
			Derive(func(b *Argument) {
				c := b.FixAs[chart]("c")
				compatible := b.Assume()
				b.Show(
					"the cut chart is a compatible chart of the submanifold, and its chart image is the cut image",
					By(
						compatible,
						restricted.At(c),
						ωForm,
						FormComponent.At(submanifold, k, ω, b.TermAs[chart]("«chart cut»(c, U)")),
						pairs.Fst,
						pairs.Snd))
			}))
		offCut := a.Have(
			"off the cut image, ω at the cut chart is zero",
			Statement{
				Binders:    "∀c:prod(set(A), A → num → real). ∀y:(num → real). ∀P:(num → num → real).",
				Hypotheses: []string{"compatible_chart(M, c)", "y ∉ «cut image»(c)"},
				Conclusion: "ω(«chart cut»(c, U), y, P) = &0",
			},
			Derive(func(b *Argument) {
				c := b.FixAs[chart]("c")
				b.FixAs[point]("y")
				b.FixAs[frame]("P")
				given := b.Assume()
				b.Show(
					"a form vanishes off its domain",
					By(given, cutForm.At(c), vec_form.FormOnDef))
			}))
		atChart := a.Have(
			"at a compatible chart, the extension is ω read at the chart cut down to U",
			Statement{
				Binders:    "∀c:prod(set(A), A → num → real).",
				Hypotheses: []string{"compatible_chart(M, c)"},
				Conclusion: "manifold_form_extend_zero(M, U, ω, c) = ω(«chart cut»(c, U))",
			},
			Derive(func(b *Argument) {
				c := b.FixAs[chart]("c")
				compatible := b.Assume()
				b.Show(
					"on the cut image both read ω at the cut chart, and off it both are zero",
					Funext(),
					Simp(Fwd(ExtendZeroDef)),
					By(compatible, offCut.At(c)))
			}))
		carrier := a.Have(
			"U lies in the carrier, so it is the carrier of its subspace",
			"⋃subtopology(M.topology, U) = U",
			By(
				open,
				set_order.MemberSubsetUnions.At(T, U),
				topological_space.SubtopologySpaceOfSubset.At(T, U)))
		subspace := a.Have(
			"the subspace on U is a topology",
			"is_topology(subtopology(M.topology, U))",
			By(topological_space.SubtopologyTopology.Read(topology)))
		supportInU := a.Have(
			"the support, a closure in the subspace on U, lies in U",
			"«support» ⊆ U",
			Simp(Fwd(SupportDef), Fwd(function_support.SupportDef)),
			BySets(carrier, topological_space.ClosureSubsetSpace.Read(subspace)))
		outsideOpen := a.Have(
			"the support is closed in M, so the rest of the carrier is open",
			"«outside support» ∈ M.topology",
			By(closed, topological_space.ClosedInDef.At(T, a.TermAs[Set[A]]("«support»"))))
		offSupport := a.Have(
			"ω at a compatible chart cut down to U vanishes at the coordinates of every point off the support",
			Statement{
				Binders:    "∀c:prod(set(A), A → num → real). ∀x:A.",
				Hypotheses: []string{"compatible_chart(M, c)", "x ∈ fst(c)", "x ∉ «support»"},
				Conclusion: "∀P:(num → num → real). ω(«chart cut»(c, U), snd(c, x), P) = &0",
			},
			Derive(func(b *Argument) {
				c := b.FixAs[chart]("c")
				x := b.FixAs[A]("x")
				given := b.Conjuncts(
					b.Assume(),
					"c is compatible with M",
					"x lies in its domain",
					"and off the support")
				P := b.FixAs[frame]("P")
				b.Cases(b.Term("x ∈ U"))
				b.When(
					"in U, x is a point of the cut chart's domain off the support, where ω vanishes",
					func(e *Argument, inU Fact) {
						inCut := e.Have(
							"x lies in the domain of c cut down to U",
							"x ∈ fst(c) ∩ U",
							BySets(given[1], inU))
						e.Show(
							"the cut chart is a compatible chart of the submanifold, and its coordinates are those of c",
							By(
								given[0],
								inCut,
								given[2],
								restricted.At(c),
								SupportOutside.At(submanifold, ω, e.TermAs[chart]("«chart cut»(c, U)"), x, P),
								pairs.Fst,
								pairs.Snd))
					})
				b.Otherwise(
					"off U, the coordinate of x lies off the cut image, c being injective on its domain",
					func(e *Argument, offU Fact) {
						injective := e.Have(
							"c is injective on its domain",
							"injective_on(fst(c), snd(c))",
							By(given[0], smooth_manifold.CompatibleChartInjective.At(M, c)))
						offImage := e.Have(
							"the coordinate of x is the coordinate of no point of the domain in U",
							"snd(c, x) ∉ «cut image»(c)",
							BySets(offU, injective, given[1], set_basic.InImage, functions.InjectiveOnDef))
						e.Show(
							"so ω at the cut chart is zero there",
							By(given[0], offImage, offCut.At(c, e.TermAs[point]("snd(c, x)"), P)))
					})
			}))
		a.Show(
			"the extension is a smooth chart family, zero at incompatible charts, compatible on overlaps",
			Simp(Fwd(FormOnDef)),
			SplitConjAll(
				Case(
					"M is a smooth manifold",
					By(manifold)),
				Case(
					"at each compatible chart the extension is a form on the chart image",
					Derive(func(b *Argument) {
						c := b.FixAs[chart]("c")
						compatible := b.Assume()
						domain := b.TermAs[Set[A]]("fst(c)")
						coordinates := b.TermAs[Fun2[A, Nat, Real]]("snd(c)")
						chartImage := b.TermAs[Set[point]]("«chart image»(c)")
						cutImage := b.TermAs[Set[point]]("«cut image»(c)")
						cutReading := b.TermAs[reading]("ω(«chart cut»(c, U))")
						chartC := b.Have(
							"c is a chart of M",
							"manifold_chart⟨M.dim⟩(M.topology, c)",
							By(compatible, smooth_manifold.CompatibleChartIsChart.At(M, c)))
						domainOpen := b.Have(
							"its domain is open",
							"fst(c) ∈ M.topology",
							By(compatible, smooth_manifold.CompatibleChartDomainOpen.At(M, c)))
						cutInside := b.Have(
							"the cut image lies in the chart image",
							"«cut image»(c) ⊆ «chart image»(c)",
							By(
								set_order.InterSubset,
								set_image.ImageSubset.At(coordinates, b.TermAs[Set[A]]("fst(c) ∩ U"), domain)))
						b.Do(Suffices(
							MakeProp(b.Term(
								"∀y:(num → real). "+
									"    y ∈ «chart image»(c) ⇒ "+
									"    ∃V:set(num → real). "+
									"        y ∈ V ∧ "+
									"        V ⊆ «chart image»(c) ∧ "+
									"        vec_form_on⟨M.dim⟩(V, "+
									"            k, "+
									"            normalize_on(V, λP:(num → num → real). &0, ω(«chart cut»(c, U))))")),
							"the extension at c is ω at the cut chart, which vanishes off the chart image; forms "+
								"near each point of it glue to a form on it, so it suffices to find one near each point",
							Given(func(e *Argument, local Fact) {
								normalized := e.Have(
									"ω at the cut chart already vanishes off the chart image",
									"normalize_on(«chart image»(c), λP:(num → num → real). &0, ω(«chart cut»(c, U))) = "+
										"ω(«chart cut»(c, U))",
									Funext(),
									By(compatible, cutInside, offCut.At(c), functions.NormalizeOnDef, set_basic.SubsetDef))
								e.Show(
									"so ω at the cut chart, which the extension is there, is a form on the chart image",
									By(
										compatible,
										atChart.At(c),
										normalized,
										local,
										smooth_manifold.CompatibleChartImage.At(M, c),
										vec_form.FormLocal.At(dim, k, chartImage, cutReading)))
							})))
						b.FixAs[point]("y")
						inImage := b.Assume()
						x, preimage := b.ObtainAs[A](
							"y is the coordinate of a point x of the domain of c",
							"∃x:A. y = snd(c, x) ∧ x ∈ fst(c)",
							By(inImage, set_basic.InImage))
						b.Cases(b.Term("x ∈ U"))
						b.When(
							"x lies in U: around y lies the cut image, on which ω at the cut chart is a form",
							func(e *Argument, inU Fact) {
								cutImageOpen := e.Have(
									"the cut image is open",
									"«cut image»(c) ∈ euclidean_topology(M.dim)",
									By(
										chartC,
										domainOpen,
										open,
										topological_space.InterOpen.Read(topology).AsFact().At(domain, U),
										smooth_manifold.ChartOpenImage.At(dim, T, c, e.TermAs[Set[A]]("fst(c) ∩ U")),
										set_order.InterSubset))
								yInCut := e.Have(
									"it holds y, x lying in U",
									"y ∈ «cut image»(c)",
									BySets(preimage, inU))
								e.Take(cutImage)
								e.Show(
									"it lies in the chart image, and ω at the cut chart normalized to it is a form there",
									By(
										yInCut,
										cutInside,
										compatible,
										cutImageOpen,
										cutForm.At(c),
										set_order.SubsetRefl,
										vec_form.FormRestrict.At(dim, k, cutImage, cutImage, cutReading)))
							})
						b.Otherwise(
							"x lies off U, so off the support: around y lies the image of "+
								"the domain off the support, where ω at the cut chart vanishes",
							func(e *Argument, offU Fact) {
								offDomain := e.TermAs[Set[A]]("fst(c) ∩ «outside support»")
								near := e.TermAs[Set[point]]("image(snd(c), fst(c) ∩ «outside support»)")
								xOff := e.Have(
									"x lies in the domain of c off the support, the support lying in U",
									"x ∈ fst(c) ∩ «outside support»",
									BySets(preimage, offU, supportInU, domainOpen))
								yNear := e.Have(
									"so y lies in the image of the domain off the support",
									"y ∈ image(snd(c), fst(c) ∩ «outside support»)",
									By(preimage, xOff, set_image.FunInImage.At(coordinates, offDomain, x)))
								nearOpen := e.Have(
									"which is open, the rest of the carrier being open",
									"image(snd(c), fst(c) ∩ «outside support») ∈ euclidean_topology(M.dim)",
									By(
										chartC,
										domainOpen,
										outsideOpen,
										topological_space.InterOpen.Read(topology).AsFact().At(domain, outside),
										smooth_manifold.ChartOpenImage.At(dim, T, c, offDomain),
										set_order.InterSubset))
								nearInside := e.Have(
									"and lies in the chart image",
									"image(snd(c), fst(c) ∩ «outside support») ⊆ «chart image»(c)",
									By(set_order.InterSubset, set_image.ImageSubset.At(coordinates, offDomain, domain)))
								vanishes := e.Have(
									"on it ω at the cut chart vanishes, its points being coordinates of points off the support",
									Statement{
										Binders:    "∀w:(num → real).",
										Hypotheses: []string{"w ∈ image(snd(c), fst(c) ∩ «outside support»)"},
										Conclusion: "∀P:(num → num → real). ω(«chart cut»(c, U), w, P) = &0",
									},
									Simp(Fwd(set_image.ForallInImage)),
									Derive(func(f *Argument) {
										z := f.FixAs[A]("z")
										offSupportZ := f.Have(
											"z lies in the domain of c and off the support",
											"z ∈ fst(c) ∧ z ∉ «support»",
											BySets(f.Assume()))
										f.Show(
											"ω at the cut chart vanishes at the coordinates of z",
											By(compatible, offSupportZ, offSupport.At(c, z)))
									}))
								zeroThere := e.Have(
									"so ω at the cut chart normalized to it is the zero form",
									"normalize_on(image(snd(c), fst(c) ∩ «outside support»), "+
										"    λP:(num → num → real). &0, "+
										"    ω(«chart cut»(c, U))) = "+
										"«zero»",
									Funext(),
									By(vanishes, functions.NormalizeOnDef))
								forms := e.Have(
									"the k-forms on it are a real module",
									"module_on(real_ring, vec_form_module⟨M.dim⟩(image(snd(c), fst(c) ∩ «outside support»), k))",
									By(nearOpen, vec_form.FormModule.At(dim, k, near)))
								e.Take(near)
								e.Show(
									"it lies in the chart image, and the zero form, the module's zero, is a k-form on it",
									By(
										yNear,
										nearInside,
										zeroThere,
										vec_form.FormModuleOperations.At(dim, k, near),
										group.OneIn.Read(module.AddGroupOn.Read(forms))))
							})
					})),
				Case(
					"at every other chart the extension is zero",
					Derive(func(b *Argument) {
						b.FixAs[chart]("c")
						incompatible := b.Assume()
						b.Show(
							"the extension reads zero at an incompatible chart",
							Funext(),
							Simp(Fwd(ExtendZeroDef)),
							By(incompatible))
					})),
				Case(
					"on each overlap of two compatible charts the components agree by pullback",
					Derive(func(b *Argument) {
						c := b.FixAs[chart]("c")
						d := b.FixAs[chart]("d")
						compatible := b.Conjuncts(
							b.Assume(),
							"c is compatible with M",
							"d is compatible with M")
						coordinates := b.TermAs[Fun2[A, Nat, Real]]("snd(c)")
						cut := b.TermAs[Set[A]]("fst(c) ∩ U")
						overlap := b.TermAs[Set[point]]("«overlap»(c, d)")
						b.Do(
							Suffices(
								MakeProp(b.Term(
									"normalize_on(«overlap»(c, d), λP:(num → num → real). &0, ω(«chart cut»(c, U))) = "+
										"vec_form_pullback⟨M.dim, M.dim⟩(«overlap»(c, d), k, «transition»(c, d), ω(«chart cut»(d, U)))")),
								"at both charts the extension is ω read at the chart cut "+
									"down to U, so it suffices to compare those two readings",
								Given(func(e *Argument, cutEquation Fact) {
									e.Do(
										GroupPremises(compatible[0], atChart.At(c)).Rw(),
										GroupPremises(compatible[1], atChart.At(d)).Rw())
									e.Show(
										"the readings at the cut charts compare as claimed",
										By(cutEquation))
								})),
							Funext())
						y := b.FixAs[point]("y")
						b.FixAs[frame]("P")
						b.Cases(b.Term("y ∈ «overlap»(c, d)"))
						b.Otherwise(
							"off the overlap both sides are zero",
							func(e *Argument, off Fact) {
								e.Show(
									"normalization and pullback both vanish off the overlap",
									By(off, functions.NormalizeOnDef, vec_form.PullbackDef))
							})
						b.When(
							"on the overlap, y is the coordinate of a point x of both domains",
							func(e *Argument, on Fact) {
								x, at := e.ObtainAs[A](
									"y is the coordinate under c of a point x of both domains",
									"∃x:A. y = snd(c, x) ∧ x ∈ fst(c) ∩ fst(d)",
									By(on, set_basic.InImage))
								injective := e.Have(
									"c is injective on its domain",
									"injective_on(fst(c), snd(c))",
									By(compatible[0], smooth_manifold.CompatibleChartInjective.At(M, c)))
								e.Cases(e.Term("x ∈ U"))
								e.When(
									"x lies in U: at y the equation is ω's own for c and d cut down to U",
									func(f *Argument, inU Fact) {
										cutC := f.TermAs[chart]("«chart cut»(c, U)")
										cutD := f.TermAs[chart]("«chart cut»(d, U)")
										cutOverlap := f.TermAs[Set[point]]("«overlap»(«chart cut»(c, U), «chart cut»(d, U))")
										cutReadingC := f.TermAs[reading]("ω(«chart cut»(c, U))")
										cutReadingD := f.TermAs[reading]("ω(«chart cut»(d, U))")
										cutCharts := f.Have(
											"c and d cut down to U are compatible charts of the open submanifold",
											"compatible_chart(open_submanifold(M, U), «chart cut»(c, U)) ∧ "+
												"compatible_chart(open_submanifold(M, U), «chart cut»(d, U))",
											By(compatible[0], compatible[1], restricted))
										cutOverlapOpen := f.Have(
											"their overlap is open",
											"«overlap»(«chart cut»(c, U), «chart cut»(d, U)) ∈ euclidean_topology(M.dim)",
											By(
												cutCharts,
												smooth_manifold.SmoothManifoldAtlas.Read(sourceManifold),
												smooth_manifold.CompatibleTransition.At(submanifold, cutC, cutD)))
										cutOverlapInside := f.Have(
											"and lies in the overlap of c and d",
											"«overlap»(«chart cut»(c, U), «chart cut»(d, U)) ⊆ «overlap»(c, d)",
											BySets(pairs.Fst, pairs.Snd))
										inCutDomains := f.Have(
											"x lies in both domains cut down to U",
											"x ∈ fst(c) ∩ U ∩ (fst(d) ∩ U)",
											BySets(at, inU))
										yInCut := f.Have(
											"so y lies in their overlap",
											"y ∈ «overlap»(«chart cut»(c, U), «chart cut»(d, U))",
											By(
												at,
												inCutDomains,
												set_image.FunInImage.At(coordinates, f.TermAs[Set[A]]("fst(c) ∩ U ∩ (fst(d) ∩ U)"), x),
												pairs.Fst,
												pairs.Snd))
										agree := f.Have(
											"on their overlap the transition of c and d cut down to U is that of c and d",
											Statement{
												Binders:    "∀w:(num → real).",
												Hypotheses: []string{"w ∈ «overlap»(«chart cut»(c, U), «chart cut»(d, U))"},
												Conclusion: "«transition»(c, d)(w) = «transition»(«chart cut»(c, U), «chart cut»(d, U))(w)",
											},
											Simp(Fwd(set_image.ForallInImage), Fwd(pairs.Fst), Fwd(pairs.Snd)),
											Derive(func(g *Argument) {
												z := g.FixAs[A]("z")
												inCut := g.Have(
													"z lies in the domain of c cut to U",
													"z ∈ fst(c) ∩ U",
													BySets(g.Assume()))
												g.Show(
													"cutting c to U leaves its transition to d unchanged at the coordinates of z",
													By(
														injective,
														inCut,
														set_image.FunInImage.At(coordinates, cut, z),
														smooth_manifold.CutTransition.At(c, d, U, g.TermAs[point]("snd(c, z)")),
														pairs.Fst.At(cut, coordinates),
														pairs.Snd.At(cut, coordinates)))
											}))
										pulledBack := f.TermAs[reading](
											"vec_form_pullback⟨M.dim, M.dim⟩(«overlap»(c, d), k, «transition»(c, d), ω(«chart cut»(d, U)))")
										f.Show(
											"ω's overlap equation for the cut charts, its transition agreeing with that of c and d near y",
											By(
												on,
												yInCut,
												cutCharts,
												ωForm,
												FormOverlap.At(submanifold, k, ω, cutC, cutD),
												agree,
												cutOverlapOpen,
												cutOverlapInside,
												vec_form.PullbackRestrict.At(
													k,
													overlap,
													cutOverlap,
													f.VecFunAt[Real](dim, dim, "«transition»(c, d)"),
													f.VecFunAt[Real](dim, dim, "«transition»(«chart cut»(c, U), «chart cut»(d, U))"),
													cutReadingD),
												functions.NormalizeOnIn.At(overlap, zeroFrame, cutReadingC, y),
												functions.NormalizeOnIn.At(cutOverlap, zeroFrame, cutReadingC, y),
												functions.NormalizeOnIn.At(cutOverlap, zeroFrame, pulledBack, y)))
									})
								e.Otherwise(
									"x lies off U, so off the support: both sides vanish, "+
										"the transition taking y to the coordinate of x under d",
									func(f *Argument, offU Fact) {
										places := f.Have(
											"x lies in both domains and off the support, which lies in U",
											"x ∈ fst(c) ∧ x ∈ fst(d) ∧ x ∉ «support»",
											BySets(at, offU, supportInU))
										f.Show(
											"ω at either cut chart vanishes at the coordinates of x",
											By(
												on,
												at,
												places,
												compatible[0],
												compatible[1],
												injective,
												offSupport.At(c, x),
												offSupport.At(d, x),
												smooth_manifold.TransitionAtChartPoint.At(c, d, x),
												functions.NormalizeOnDef,
												vec_form.PullbackDef))
									})
							})
					}))))
	}),
})}

var ExtendZeroRestrict = extendZeroRestrictThm{family.Add(registry.ProofEntry{
	Name: "ExtendZeroRestrict",
	Key:  "prop_1bfea1f45763a677",
	Reading: "This literal restriction identity requires no support condition. It does not " +
		"assert that the intermediate ambient family is smooth without the hypotheses of " +
		"ExtendZeroForm. A compatible submanifold chart has domain contained in U, so its restricted " +
		"chart pair is literally the original pair; normalization settles all remaining arguments.",
	Deps: []registry.EntryLike{
		ExtendZeroDef,
		RestrictDef,
		FormOnDef,
		smooth_manifold.OpenCompatibleChart,
	},
	Build: family.Card(Statement{
		Binders: "∀M:smooth_manifold_on(A). " +
			"∀k:num. " +
			"∀U:set(A). " +
			"∀ω:(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real).",
		Hypotheses: []string{
			"U ∈ M.topology",
			"manifold_form_on(open_submanifold(M, U), k, ω)",
		},
		Conclusion: "manifold_form_restrict(M, U, manifold_form_extend_zero(M, U, ω)) = ω",
	},
		"A chart compatible with the submanifold already has domain contained in U, "+
			"so restricting its chart pair again does nothing and extension recovers its "+
			"component. Every incompatible submanifold component vanishes on both sides."),
})}

var RestrictExtendZero = restrictExtendZeroThm{family.Add(registry.ProofEntry{
	Name: "RestrictExtendZero",
	Key:  "prop_2a87fbb8b609c048",
	Reading: "The support condition carries the identity off U, where the extension is zero by " +
		"definition; only the nonzero locus lying in U is used, not its closure. U ∈ M.topology is " +
		"load-bearing as well: the restricted chart needs an open domain to lie in the open-submanifold " +
		"atlas (on ℝ, a bump supported on [−1, 1] with U = [−1, 1] fails at the identity chart). " +
		"Closedness of the support is not needed, since ω is already a form on the ambient manifold.",
	Deps: []registry.EntryLike{
		ExtendZeroDef,
		RestrictDef,
		FormOnDef,
		SupportDef,
		smooth_manifold.ChartRestrict,
		smooth_manifold.OpenCompatibleChart,
		vec_smooth.SmoothSubset,
		vec_smooth.PartialDerivativeLocal,
		vec_form.PullbackIdentity,
		function_support.SupportOutside,
	},
	Build: family.Card(Statement{
		Binders: "∀M:manifold_ops(A). " +
			"∀k:num. " +
			"∀U:set(A). " +
			"∀ω:(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real).",
		Hypotheses: []string{
			"manifold_form_on(M, k, ω)",
			"U ∈ M.topology",
			"manifold_form_support(M, ω) ⊆ U",
		},
		Conclusion: "manifold_form_extend_zero(M, U, manifold_form_restrict(M, U, ω)) = ω",
	},
		"At a compatible chart and a coordinate point of its part in U, the chart restricted to U is "+
			"a submanifold chart (its transitions are the original ones on smaller open sets) and carries "+
			"ω's own component, by overlap compatibility with a transition that is the identity near the "+
			"point. At a coordinate point of the chart outside U the base point lies off the support, "+
			"where ω vanishes; off the coordinate image and at incompatible charts both sides are zero."),
})}

var FormGlue = formGlueThm{family.Add(registry.ProofEntry{
	Name: "FormGlue",
	Key:  "prop_425af8b1cb566aa5",
	Reading: "Two compatible forms on open sets covering M glue uniquely to a " +
		"global form given explicitly by manifold_form_glue, without Hilbert choice.",
	Deps: []registry.EntryLike{
		FormGlueDef,
		FormOnDef,
		RestrictDef,
		FormRestrict,
		smooth_manifold.ChartRestrict,
		smooth_manifold.OpenSubmanifold,
		smooth_manifold.OpenCompatibleChart,
		vec_form.FormLocal,
		vec_form.PullbackIdentity,
		vec_smooth.SmoothSubset,
		vec_smooth.PartialDerivativeLocal,
	},
	Build: family.Card(Statement{
		Binders: "∀M:smooth_manifold_on(A). " +
			"∀k:num. " +
			"∀U V:set(A). " +
			"∀ω η:(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real).",
		Hypotheses: []string{
			"U ∈ M.topology",
			"V ∈ M.topology",
			"U ∪ V = ⋃M.topology",
			"manifold_form_on(open_submanifold(M, U), k, ω)",
			"manifold_form_on(open_submanifold(M, V), k, η)",
			"manifold_form_restrict(open_submanifold(M, U), U ∩ V, ω) = " +
				"manifold_form_restrict(open_submanifold(M, V), U ∩ V, η)",
		},
		Conclusion: "manifold_form_on(M, k, manifold_form_glue(M, U, V, ω, η)) ∧ " +
			"manifold_form_restrict(M, U, manifold_form_glue(M, U, V, ω, η)) = ω ∧ " +
			"manifold_form_restrict(M, V, manifold_form_glue(M, U, V, ω, η)) = η ∧ " +
			"(∀θ:(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real). " +
			"    manifold_form_on(M, k, θ) ∧ " +
			"    manifold_form_restrict(M, U, θ) = ω ∧ " +
			"    manifold_form_restrict(M, V, θ) = η ⇒ " +
			"    θ = manifold_form_glue(M, U, V, ω, η))",
	},
		"In any compatible chart c of M, the coordinate images of fst(c) ∩ U and fst(c) ∩ V are open and "+
			"cover the chart image. On the first piece the glued component reads ω on the restricted chart; "+
			"on the overlap U ∩ V the agreement of restrictions and overlap compatibility of ω and η "+
			"identify the two restricted-chart readings, so on the second piece it agrees everywhere with η "+
			"on the restricted chart. vec_form.FormLocal gives smoothness on the full chart image, and "+
			"overlap compatibility on M reduces locally to that of ω or η. Restricting to U or V evaluates "+
			"on charts already inside U or V, recovering ω and η; any other global form restricting to ω and "+
			"η agrees with the glued form on both open pieces of every compatible chart, giving uniqueness."),
})}

// WedgeRestrictExtendZero — when ω is supported in an open set U, the
// wedge φ ∧ ω is the extension by zero of the wedge of the restrictions
// of φ and ω to U: the support of φ ∧ ω lies in that of ω, hence in U, so
// φ ∧ ω is the extension of its restriction, and restriction preserves
// the wedge.
var WedgeRestrictExtendZero = wedgeRestrictExtendZeroThm{family.Add(registry.ProofEntry{
	Name: "WedgeRestrictExtendZero",
	Key:  "prop_564a170833a19495",
	Build: family.Theorem(Statement{
		Binders: "∀M:manifold_ops(A). " +
			"∀p q:num. " +
			"∀U:set(A). " +
			"∀φ ω:(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real).",
		Hypotheses: []string{
			"manifold_form_on(M, p, φ)",
			"manifold_form_on(M, q, ω)",
			"U ∈ M.topology",
			"manifold_form_support(M, ω) ⊆ U",
		},
		Conclusion: "manifold_form_wedge(M, p, q, φ, ω) = " +
			"manifold_form_extend_zero(M, " +
			"    U, " +
			"    manifold_form_wedge(open_submanifold(M, U), " +
			"        p, " +
			"        q, " +
			"        manifold_form_restrict(M, U, φ), " +
			"        manifold_form_restrict(M, U, ω)))",
	},
		func(
			a *Argument,
			M *Expr[smooth_manifold.ManifoldOps[A]],
			p, q *Expr[Nat],
			U *Expr[Set[A]],
			φ, ω *Expr[Fun3[Prod[Set[A], Fun2[A, Nat, Real]], Fun[Nat, Real], Fun2[Nat, Nat, Real], Real]],
			φForm, ωForm, open, support Fact,
		) {
			wedge := a.TermAs[Fun3[Prod[Set[A], Fun2[A, Nat, Real]], Fun[Nat, Real], Fun2[Nat, Nat, Real], Real]](
				"manifold_form_wedge(M, p, q, φ, ω)")
			wedgeForm := a.Have(
				"φ ∧ ω is a (p + q)-form",
				"manifold_form_on(M, p + q, manifold_form_wedge(M, p, q, φ, ω))",
				By(φForm, ωForm, WedgeForm))
			wedgeSupport := a.Have(
				"the support of φ ∧ ω lies in that of ω, hence in U",
				"manifold_form_support(M, manifold_form_wedge(M, p, q, φ, ω)) ⊆ U",
				BySets(support, WedgeSupport.At(M, p, q, φ, ω)))
			a.Show(
				"φ ∧ ω is the extension of its restriction, the wedge of the restrictions",
				By(
					wedgeForm,
					open,
					wedgeSupport,
					φForm,
					ωForm,
					RestrictExtendZero.At(M, a.TermAs[Nat]("p + q"), U, wedge),
					RestrictionWedge.At(M, p, q, U, φ, ω)))
		}),
})}

// ExtendZeroAdd — extension by zero takes the sum of two families to the
// sum of their extensions: at a compatible chart and a coordinate of its
// part in U both sides read ω + η at the chart restricted to U, and
// everywhere else both are zero.
var ExtendZeroAdd = extendZeroAddThm{family.Add(registry.ProofEntry{
	Name: "ExtendZeroAdd",
	Key:  "prop_d360a15cbd581096",
	Build: family.Theorem("∀M:manifold_ops(A). "+
		"∀U:set(A). "+
		"∀ω η:(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real). "+
		"    manifold_form_extend_zero(M, "+
		"        U, "+
		"        λc:prod(set(A), A → num → real). λy:(num → real). λP:(num → num → real). "+
		"            ω(c, y, P) + η(c, y, P)) = "+
		"    λc:prod(set(A), A → num → real). λy:(num → real). λP:(num → num → real). "+
		"        manifold_form_extend_zero(M, U, ω)(c, y, P) + manifold_form_extend_zero(M, U, η)(c, y, P)",
		func(
			a *Argument,
			M *Expr[smooth_manifold.ManifoldOps[A]],
			U *Expr[Set[A]],
			ω, η *Expr[Fun3[Prod[Set[A], Fun2[A, Nat, Real]], Fun[Nat, Real], Fun2[Nat, Nat, Real], Real]],
		) {
			a.Do(Funext(), Simp(Fwd(ExtendZeroDef)))
			a.FixAs[Prod[Set[A], Fun2[A, Nat, Real]]]("c")
			a.FixAs[Fun[Nat, Real]]("y")
			a.FixAs[Fun2[Nat, Nat, Real]]("P")
			a.Cases(a.Term("compatible_chart(M, c) ∧ y ∈ image(snd(c), fst(c) ∩ U)"))
			a.When(
				"c is a compatible chart and y a coordinate of its part in U",
				func(b *Argument, inside Fact) {
					b.Show(
						"both sides read ω + η at the chart restricted to U",
						By(inside))
				})
			a.Otherwise(
				"c is not a compatible chart, or y is no coordinate of its part in U",
				func(b *Argument, outside Fact) {
					b.Show(
						"both sides are zero, and &0 + &0 = &0",
						By(outside, real_ring.AddRightId.At(b.TermAs[Real]("&0"))))
				})
		}),
})}

var ExtendZeroSupport = extendZeroSupportThm{family.Add(registry.ProofEntry{
	Name: "ExtendZeroSupport",
	Key:  "prop_121a3b9b620db0d",
	Deps: []registry.EntryLike{
		ExtendZeroDef,
		SupportDef,
		smooth_manifold.ChartRestrict,
		smooth_manifold.OpenCompatibleChart,
		function_support.SupportExtendZero,
	},
	Build: family.Card(Statement{
		Binders: "∀M:smooth_manifold_on(A). " +
			"∀k:num. " +
			"∀U:set(A). " +
			"∀ω:(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real).",
		Hypotheses: []string{
			"U ∈ M.topology",
			"manifold_form_on(open_submanifold(M, U), k, ω)",
			"closed_in(M.topology, manifold_form_support(open_submanifold(M, U), ω))",
		},
		Conclusion: "manifold_form_support(M, manifold_form_extend_zero(M, U, ω)) = " +
			"manifold_form_support(open_submanifold(M, U), ω)",
	},
		"Inside U, restricted ambient charts and the source compatible charts detect exactly "+
			"the same nonzero base points. Outside U the extension is zero. SupportExtendZero "+
			"gives equality because the submanifold support is already closed in the ambient space."),
})}

var ExtendZeroExteriorDerivative = extendZeroExteriorDerivativeThm{family.Add(registry.ProofEntry{
	Name: "ExtendZeroExteriorDerivative",
	Key:  "prop_416561f1eb1a2d36",
	Deps: []registry.EntryLike{
		ExtendZeroDef,
		ExteriorDerivativeDef,
		ExtendZeroForm,
		ExteriorDerivativeSupport,
		FormOnDef,
		vec_smooth.PartialDerivativeLocal,
	},
	Build: family.Card(Statement{
		Binders: "∀M:smooth_manifold_on(A). " +
			"∀k:num. " +
			"∀U:set(A). " +
			"∀ω:(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real).",
		Hypotheses: []string{
			"U ∈ M.topology",
			"manifold_form_on(open_submanifold(M, U), k, ω)",
			"closed_in(M.topology, manifold_form_support(open_submanifold(M, U), ω))",
		},
		Conclusion: "manifold_exterior_derivative(M, k, manifold_form_extend_zero(M, U, ω)) = " +
			"manifold_form_extend_zero(M, U, manifold_exterior_derivative(open_submanifold(M, U), k, ω))",
	},
		"On U the restricted and ambient coordinate maps agree locally, so exterior "+
			"differentiation commutes with the extension formula there. On the open complement "+
			"of the original support both sides are zero: locality handles the ambient "+
			"derivative and ExteriorDerivativeSupport handles the source derivative. These "+
			"regions cover the carrier, and normalization settles the remaining arguments."),
})}

// ExtendZeroWedgeClosed — for a closed q-form ω supported in an open set
// U and a k-form β on U, the extension by zero of β ∧ ω from U is a
// (k + q)-form on the manifold, and its exterior derivative is the
// extension by zero of dβ ∧ ω: ω restricted to U is closed, so d(β ∧ ω)
// = dβ ∧ ω on U; the support of β ∧ ω lies in that of ω, a closed set
// inside U, so it is closed in the manifold, and extension by zero then
// keeps the degree and commutes with d.
var ExtendZeroWedgeClosed = extendZeroWedgeClosedThm{family.Add(registry.ProofEntry{
	Name: "ExtendZeroWedgeClosed",
	Key:  "prop_e3db277ef9459d80",
	Build: family.Theorem(Statement{
		Binders: "∀M:manifold_ops(A). " +
			"∀k q:num. " +
			"∀U:set(A). " +
			"∀β ω:(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real).",
		Hypotheses: []string{
			"U ∈ M.topology",
			"manifold_form_on(M, q, ω)",
			"manifold_exterior_derivative(M, q, ω) = «zero family»",
			"manifold_form_support(M, ω) ⊆ U",
			"manifold_form_on(open_submanifold(M, U), k, β)",
		},
		Conclusion: "manifold_form_on(M, k + q, manifold_form_extend_zero(M, U, «β ∧ ω on U»)) ∧ " +
			"manifold_exterior_derivative(M, k + q, manifold_form_extend_zero(M, U, «β ∧ ω on U»)) = " +
			"manifold_form_extend_zero(M, " +
			"    U, " +
			"    manifold_form_wedge(open_submanifold(M, U), " +
			"        k + 1, " +
			"        q, " +
			"        manifold_exterior_derivative(open_submanifold(M, U), k, β), " +
			"        manifold_form_restrict(M, U, ω)))",
		Abbrev: Abbrev{
			{Name: "β ∧ ω on U", Text: "manifold_form_wedge(open_submanifold(M, U), " +
				"    k, " +
				"    q, " +
				"    β, " +
				"    manifold_form_restrict(M, U, ω))"},
		},
	},
		func(
			a *Argument,
			M *Expr[smooth_manifold.ManifoldOps[A]],
			k, q *Expr[Nat],
			U *Expr[Set[A]],
			β, ω *Expr[Fun3[Prod[Set[A], Fun2[A, Nat, Real]], Fun[Nat, Real], Fun2[Nat, Nat, Real], Real]],
			open, ωForm, ωClosed, support, βForm Fact,
		) {
			uMan := a.TermAs[smooth_manifold.ManifoldOps[A]]("open_submanifold(M, U)")
			ωU := a.TermAs[Fun3[Prod[Set[A], Fun2[A, Nat, Real]], Fun[Nat, Real], Fun2[Nat, Nat, Real], Real]](
				"manifold_form_restrict(M, U, ω)")
			βωU := a.TermAs[Fun3[Prod[Set[A], Fun2[A, Nat, Real]], Fun[Nat, Real], Fun2[Nat, Nat, Real], Real]](
				"«β ∧ ω on U»")
			smooth := a.Have(
				"the manifold is smooth",
				"smooth_manifold_on(M)",
				By(ωForm, FormManifold.At(M, q, ω)))
			ωUForm := a.Have(
				"ω restricts to a q-form on U",
				"manifold_form_on(open_submanifold(M, U), q, manifold_form_restrict(M, U, ω))",
				By(ωForm, open, FormRestrict))
			ωUClosed := a.Have(
				"and the restriction is closed, the zero family restricting to itself",
				"manifold_exterior_derivative(open_submanifold(M, U), q, manifold_form_restrict(M, U, ω)) = "+
					"«zero family»",
				By(
					DenotedAs("z", a.Term("«zero family»")),
					ωForm,
					open,
					ωClosed,
					RestrictionZero.At(M, U),
					RestrictionExteriorDerivative.At(M, q, U, ω)))
			βωUForm := a.Have(
				"β ∧ ω is a (k + q)-form on U",
				"manifold_form_on(open_submanifold(M, U), k + q, «β ∧ ω on U»)",
				By(βForm, ωUForm, WedgeForm))
			derivative := a.Have(
				"ω being closed on U, d(β ∧ ω) = dβ ∧ ω there",
				"manifold_exterior_derivative(open_submanifold(M, U), k + q, «β ∧ ω on U») = "+
					"manifold_form_wedge(open_submanifold(M, U), "+
					"    k + 1, "+
					"    q, "+
					"    manifold_exterior_derivative(open_submanifold(M, U), k, β), "+
					"    manifold_form_restrict(M, U, ω))",
				By(βForm, ωUForm, ωUClosed, ExteriorDerivativeWedgeClosed.At(uMan, k, q, β, ωU)))
			inSupport := a.Have(
				"the support of β ∧ ω lies in the support of ω",
				"manifold_form_support(open_submanifold(M, U), «β ∧ ω on U») ⊆ manifold_form_support(M, ω)",
				BySets(ωForm, open, WedgeSupport.At(uMan, k, q, β, ωU), SupportRestrict.At(M, q, U, ω)))
			topology := a.Have(
				"M.topology is a topology",
				"is_topology(M.topology)",
				By(smooth, smooth_manifold.SmoothManifoldTopology))
			closedInU := a.Have(
				"the support of β ∧ ω is closed in U",
				"closed_in(subtopology(M.topology, U), "+
					"    manifold_form_support(open_submanifold(M, U), «β ∧ ω on U»))",
				By(topological_space.SubtopologyTopology.Read(topology), SupportClosed))
			ωSupportClosed := a.Have(
				"the support of ω is closed",
				"closed_in(M.topology, manifold_form_support(M, ω))",
				By(topology, SupportClosed))
			closed := a.Have(
				"closed in U and inside the closed support of ω, which lies in U, it is closed in the manifold",
				"closed_in(M.topology, manifold_form_support(open_submanifold(M, U), «β ∧ ω on U»))",
				By(
					closedInU,
					ωSupportClosed,
					inSupport,
					support,
					topological_space.ClosedInSubtopologyInsideClosed.Read(topology).At(
						U,
						a.TermAs[Set[A]]("manifold_form_support(open_submanifold(M, U), «β ∧ ω on U»)"),
						a.TermAs[Set[A]]("manifold_form_support(M, ω)"))))
			a.Show(
				"extension by zero keeps the degree and commutes with d",
				By(
					smooth,
					open,
					βωUForm,
					closed,
					derivative,
					ExtendZeroForm.At(M, a.TermAs[Nat]("k + q"), U, βωU),
					ExtendZeroExteriorDerivative.At(M, a.TermAs[Nat]("k + q"), U, βωU)))
		}),
})}
