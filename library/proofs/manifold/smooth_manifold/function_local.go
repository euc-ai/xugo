// Scalar smoothness is local: it restricts to open submanifolds and extends by
// zero from them, and a smooth function of a compatible chart's coordinates is
// smooth on the chart's domain.

package smooth_manifold

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/proofs/topology/connected"
	"github.com/euc-ai/xugo/library/proofs/topology/function_support"
	"github.com/euc-ai/xugo/library/proofs/topology/topological_space"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_smooth"
	"github.com/euc-ai/xugo/library/registry"
)

// FunctionLocal — a function that is smooth on an open submanifold around each
// point of a manifold is smooth on the manifold once normalized to its carrier.
// Off the carrier it vanishes. Read through a compatible chart c, it is smooth
// near each coordinate point y: around the point z of y a given neighbourhood U
// carries f smoothly, c cut down to U is a chart of the submanifold on U, and
// through it the two normalizations of f read alike, both inverses of c
// returning the same point. SmoothLocal glues these neighbourhoods.
var FunctionLocal = functionLocalThm{family.Add(registry.ProofEntry{
	Name: "FunctionLocal",
	Key:  "prop_a44c3233204956bd",
	Reading: "Local tests ignore all values outside the manifold. The conclusion normalizes " +
		"to the full carrier rather than imposing a condition on those unused input values.",
	Build: family.Theorem(Statement{
		Binders: "∀M:smooth_manifold_on(A). ∀f:(A → real).",
		Hypotheses: []string{
			"∀x:A. " +
				"    x ∈ ⋃M.topology ⇒ " +
				"    ∃U:set(A). " +
				"        U ∈ M.topology ∧ " +
				"        x ∈ U ∧ " +
				"        smooth_manifold_function(open_submanifold(M, U), normalize_on(U, &0, f))",
		},
		Conclusion: "smooth_manifold_function(M, normalize_on(⋃M.topology, &0, f))",
	},
		func(a *Argument, manifold Fact, f *Expr[Fun[A, Real]], local Fact) {
			M := a.TermAs[ManifoldOps[A]]("M")
			dim := a.TermAs[Nat]("M.dim")
			T := a.TermAs[Set[Set[A]]]("M.topology")
			carrier := a.TermAs[Set[A]]("⋃M.topology")
			zero := a.TermAs[Real]("&0")
			topology := SmoothManifoldTopology.Read(manifold)
			atlas := SmoothManifoldAtlas.Read(manifold)
			vanishes := a.Have(
				"the normalized function vanishes off the carrier",
				"∀x:A. x ∉ ⋃M.topology ⇒ normalize_on(⋃M.topology, &0, f, x) = &0",
				By(functions.NormalizeOnOut))
			charts := a.Have(
				"read through each compatible chart, the normalized function is smooth",
				Statement{
					Binders:    "∀c:prod(set(A), A → num → real).",
					Hypotheses: []string{"compatible_chart(M, c)"},
					Conclusion: "vec_smooth_on⟨M.dim⟩(«chart image»(c), " +
						"    normalize_on(⋃M.topology, &0, f) ∘ «chart inverse»(c))",
				},
				Derive(func(b *Argument) {
					c := b.FixAs[Prod[Set[A], Fun2[A, Nat, Real]]]("c")
					compatible := b.Assume()
					domain := b.TermAs[Set[A]]("fst(c)")
					coordinates := b.TermAs[Fun2[A, Nat, Real]]("snd(c)")
					chartImage := b.TermAs[Set[Fun[Nat, Real]]]("«chart image»(c)")
					reading := b.TermAs[Fun[Fun[Nat, Real], Real]](
						"normalize_on(⋃M.topology, &0, f) ∘ «chart inverse»(c)")
					chart := b.Have(
						"c is a chart of M",
						"manifold_chart⟨M.dim⟩(M.topology, c)",
						By(compatible, CompatibleChartIsChart.At(M, c)))
					injective := b.Have(
						"c is injective on its domain",
						"injective_on(fst(c), snd(c))",
						By(compatible, CompatibleChartInjective.At(M, c)))
					domainOpen := b.Have(
						"and its domain is open",
						"fst(c) ∈ M.topology",
						By(compatible, CompatibleChartDomainOpen.At(M, c)))
					nearEach := b.Have(
						"near each point of the coordinate image, the normalized function read through c is smooth",
						Statement{
							Binders:    "∀y:num → real.",
							Hypotheses: []string{"y ∈ «chart image»(c)"},
							Conclusion: "∃V:set(num → real). " +
								"    y ∈ V ∧ vec_smooth_on⟨M.dim⟩(V, normalize_on(⋃M.topology, &0, f) ∘ «chart inverse»(c))",
						},
						Derive(func(d *Argument) {
							d.FixAs[Fun[Nat, Real]]("y")
							inImage := d.Assume()
							z, preimage := d.ObtainAs[A](
								"y is the coordinate of a point z of the domain of c",
								"∃z:A. y = snd(c, z) ∧ z ∈ fst(c)",
								By(inImage, set_basic.InImage))
							atZ := d.Conjuncts(
								preimage,
								"y is snd(c, z)",
								"z lies in the domain of c")
							zInCarrier := d.Have(
								"z is a point of the carrier",
								"z ∈ ⋃M.topology",
								BySets(atZ[1], domainOpen))
							U, around := d.ObtainAs[Set[A]](
								"an open U around z on whose submanifold f is smooth",
								"∃U:set(A). "+
									"    U ∈ M.topology ∧ "+
									"    z ∈ U ∧ "+
									"    smooth_manifold_function(open_submanifold(M, U), normalize_on(U, &0, f))",
								By(local.At(z), zInCarrier))
							given := d.Conjuncts(
								around,
								"U is open",
								"it holds z",
								"f cut to U is smooth on the open submanifold on U")
							onU := d.Conjuncts(
								d.Unfolded(given[2], SmoothFunctionDef),
								"the open submanifold on U is a manifold",
								"f cut to U vanishes off U",
								"and f cut to U reads smoothly through its compatible charts")
							cut := d.TermAs[Set[A]]("fst(c) ∩ U")
							cutChart := d.TermAs[Prod[Set[A], Fun2[A, Nat, Real]]]("«chart cut»(c, U)")
							cutImage := d.TermAs[Set[Fun[Nat, Real]]]("image(snd(c), fst(c) ∩ U)")
							cutOpen := d.Have(
								"the domain of c meets U in an open set",
								"fst(c) ∩ U ∈ M.topology",
								By(domainOpen, given[0], topological_space.InterOpen.Read(topology).AsFact().At(domain, U)))
							restricted := d.Have(
								"c cut down to U is a compatible chart",
								"compatible_chart(M, «chart cut»(c, U))",
								By(atlas, compatible, cutOpen, CompatibleChartRestrict.At(M, c, cut), set_order.InterSubset))
							inSubmanifold := d.Have(
								"inside U, so a compatible chart of the open submanifold on U",
								"compatible_chart(open_submanifold(M, U), «chart cut»(c, U))",
								By(
									atlas,
									given[0],
									restricted,
									OpenCompatibleChart.At(M, U, cutChart),
									pairs.Fst,
									set_order.InterSubset))
							smoothCut := d.Have(
								"through it, f cut to U is smooth",
								"vec_smooth_on⟨M.dim⟩(image(snd(c), fst(c) ∩ U), "+
									"    normalize_on(U, &0, f) ∘ inverse_on(fst(c) ∩ U, snd(c)))",
								By(onU[2].At(cutChart), inSubmanifold, pairs.Fst, pairs.Snd))
							cutImageOpen := d.Have(
								"on the image of the cut domain, which is Euclidean open",
								"image(snd(c), fst(c) ∩ U) ∈ euclidean_topology(M.dim)",
								By(chart, cutOpen, ChartOpenImage.At(dim, T, c, cut), set_order.InterSubset))
							yInCutImage := d.Have(
								"and holds y, z lying in U",
								"y ∈ image(snd(c), fst(c) ∩ U)",
								BySets(atZ[0], atZ[1], given[1]))
							injectiveCut := d.Have(
								"c is injective on the cut domain",
								"injective_on(fst(c) ∩ U, snd(c))",
								By(injective, functions.InjectiveOnSubset.At(coordinates, cut, domain), set_order.InterSubset))
							agree := d.Have(
								"on that image, f cut to U and the normalized function read through c alike",
								Statement{
									Binders:    "∀w:num → real.",
									Hypotheses: []string{"w ∈ image(snd(c), fst(c) ∩ U)"},
									Conclusion: "(normalize_on(U, &0, f) ∘ inverse_on(fst(c) ∩ U, snd(c)))(w) = " +
										"(normalize_on(⋃M.topology, &0, f) ∘ «chart inverse»(c))(w)",
								},
								Derive(func(e *Argument) {
									e.FixAs[Fun[Nat, Real]]("w")
									inCutImage := e.Assume()
									x, wPreimage := e.ObtainAs[A](
										"w is the coordinate of a point x of the cut domain",
										"∃x:A. w = snd(c, x) ∧ x ∈ fst(c) ∩ U",
										By(inCutImage, set_basic.InImage))
									atX := e.Conjuncts(
										wPreimage,
										"w is snd(c, x)",
										"x lies in the cut domain")
									places := e.Have(
										"x lies in the domain of c, in U and in the carrier",
										"x ∈ fst(c) ∧ x ∈ U ∧ x ∈ ⋃M.topology",
										BySets(atX[1], domainOpen))
									inverses := e.Have(
										"both inverses of c return x",
										"inverse_on(fst(c) ∩ U, snd(c), w) = x ∧ inverse_on(fst(c), snd(c), w) = x",
										By(
											Normalized,
											atX[0],
											atX[1],
											places,
											injective,
											injectiveCut,
											functions.InverseOnLeft.At(cut, coordinates, x),
											functions.InverseOnLeft.At(domain, coordinates, x)))
									normalizations := e.Have(
										"both normalizations leave f there",
										"normalize_on(U, &0, f, x) = f(x) ∧ normalize_on(⋃M.topology, &0, f, x) = f(x)",
										By(
											places,
											functions.NormalizeOnIn.At(U, zero, f, x),
											functions.NormalizeOnIn.At(carrier, zero, f, x)))
									e.Show(
										"so both read f(x)",
										Simp(Fwd(functions.ComposeApply)),
										By(Normalized, inverses, normalizations))
								}))
							smoothNear := d.Have(
								"so the normalized function read through c is smooth on that image",
								"vec_smooth_on⟨M.dim⟩(image(snd(c), fst(c) ∩ U), "+
									"    normalize_on(⋃M.topology, &0, f) ∘ «chart inverse»(c))",
								By(
									agree,
									cutImageOpen,
									smoothCut,
									vec_smooth.SmoothCongruence.At(
										dim,
										cutImage,
										d.TermAs[Fun[Fun[Nat, Real], Real]]("normalize_on(U, &0, f) ∘ inverse_on(fst(c) ∩ U, snd(c))"),
										reading)))
							d.Take(cutImage)
							d.Show(
								"that image is the neighbourhood of y",
								By(yInCutImage, smoothNear))
						}))
					b.Show(
						"smoothness near each point glues to smoothness on the coordinate image",
						By(nearEach, vec_smooth.SmoothLocal.At(dim, chartImage, reading)))
				}))
			a.Show(
				"so the normalized function is a smooth function on M",
				Simp(Fwd(SmoothFunctionDef)),
				By(manifold, vanishes, charts))
		}),
})}

// CoordinateFunctionSmooth — a smooth function φ of the coordinates of a
// compatible chart c, read as φ ∘ snd(c) on the chart's domain and as zero off
// it, is a smooth function on that domain as an open submanifold. A chart d
// of the submanifold is a chart compatible with M inside fst(c), and there
// the function reads as φ after the change of charts from d to c, which is
// smooth.
var CoordinateFunctionSmooth = coordinateFunctionSmoothThm{family.Add(registry.ProofEntry{
	Name: "CoordinateFunctionSmooth",
	Key:  "prop_744c009fc2b67de1",
	Build: family.Theorem(Statement{
		Binders: "∀M:smooth_manifold_on(A). ∀c:prod(set(A), A → num → real). ∀φ:((num → real) → real).",
		Hypotheses: []string{
			"compatible_chart(M, c)",
			"vec_smooth_on⟨M.dim⟩(«chart image»(c), φ)",
		},
		Conclusion: "smooth_manifold_function(open_submanifold(M, fst(c)), " +
			"    normalize_on(fst(c), &0, φ ∘ snd(c)))",
	},
		func(
			a *Argument,
			manifold Fact,
			c *Expr[Prod[Set[A], Fun2[A, Nat, Real]]],
			φ *Expr[Fun[Fun[Nat, Real], Real]],
			compatible, smooth Fact,
		) {
			M := a.TermAs[ManifoldOps[A]]("M")
			n := a.TermAs[Nat]("M.dim")
			T := a.TermAs[Set[Set[A]]]("M.topology")
			domain := a.TermAs[Set[A]]("fst(c)")
			chartImage := a.TermAs[Set[Fun[Nat, Real]]]("«chart image»(c)")
			zero := a.TermAs[Real]("&0")
			domainOpen := a.Have(
				"c is a chart of M, so its domain is open",
				"fst(c) ∈ M.topology",
				By(compatible, CompatibleChartDomainOpen.At(M, c)))
			imageOpen := a.Have(
				"and its image is Euclidean open",
				"«chart image»(c) ∈ euclidean_topology(M.dim)",
				By(compatible, CompatibleChartIsChart.At(M, c), ChartImageOpen.At(n, T, c)))
			space := a.Have(
				"the open chart domain is the space of its subspace topology",
				"⋃subtopology(M.topology, fst(c)) = fst(c)",
				By(domainOpen, topological_space.SubtopologySpaceOfOpen.At(T, domain)))
			coordinates := a.Have(
				"in a chart d of the submanifold the function reads as φ after the change of charts from d to c",
				Statement{
					Binders: "∀d:prod(set(A), A → num → real).",
					Hypotheses: []string{
						"compatible_chart(open_submanifold(M, fst(c)), d)",
					},
					Conclusion: "vec_smooth_on⟨M.dim⟩(«chart image»(d), " +
						"    normalize_on(fst(c), &0, φ ∘ snd(c)) ∘ «chart inverse»(d))",
				},
				Derive(func(b *Argument) {
					d := b.FixAs[Prod[Set[A], Fun2[A, Nat, Real]]]("d")
					ofSubmanifold := b.Assume()
					inside := b.Conjuncts(
						b.Have(
							"so d is a chart compatible with M inside fst(c)",
							"compatible_chart(M, d) ∧ fst(d) ⊆ fst(c)",
							By(
								SmoothManifoldAtlas.Read(manifold),
								ofSubmanifold,
								domainOpen,
								OpenCompatibleChart.At(M, domain, d))),
						"d is compatible with M",
						"the domain of d lies in fst(c)")
					dImage := b.TermAs[Set[Fun[Nat, Real]]]("«chart image»(d)")
					transition := b.Conjuncts(
						b.Unfolded(
							b.Have(
								"the change of charts from d to c is a diffeomorphism of their overlap images",
								"vec_diffeomorphic_map⟨M.dim⟩(«overlap»(d, c), «overlap»(c, d), «transition»(d, c))",
								By(manifold, inside[0], compatible, SmoothManifoldAtlas, CompatibleTransition.At(M, d, c))),
							vec_smooth.DiffeomorphicMapDef),
						"it is smooth on the overlap image of d",
						"it maps that into the overlap image of c",
						"it has a smooth inverse")
					overlap := b.Have(
						"d lies in c, so its overlap image with c is its whole image",
						"«overlap»(d, c) = «chart image»(d)",
						BySets(inside[1]))
					dOpen := b.Have(
						"the image of d is Euclidean open",
						"«chart image»(d) ∈ euclidean_topology(M.dim)",
						By(inside[0], CompatibleChartIsChart.At(M, d), ChartImageOpen.At(n, T, d)))
					smoothChange := b.Have(
						"the change of charts is smooth on the image of d",
						"vec_smooth_map_on⟨M.dim, M.dim⟩(«chart image»(d), «transition»(d, c))",
						By(transition[0], overlap))
					intoImage := b.Have(
						"and it lands in the image of c",
						"∀y:(num → real). y ∈ «chart image»(d) ⇒ «transition»(d, c, y) ∈ «chart image»(c)",
						BySets(transition[1], inside[1]))
					composite := b.Have(
						"so φ after the change of charts is smooth on the image of d",
						"vec_smooth_on⟨M.dim⟩(«chart image»(d), λy:(num → real). φ(«transition»(d, c, y)))",
						By(
							dOpen,
							imageOpen,
							smooth,
							smoothChange,
							intoImage,
							vec_smooth.SmoothCompose.At(dImage, chartImage, b.VecFunAt[Real](n, n, "«transition»(d, c)"), φ)))
					agree := b.Have(
						"on the image of d the function is φ after the "+
							"change of charts, the inverse of d landing in fst(c)",
						Statement{
							Binders: "∀y:(num → real).",
							Hypotheses: []string{
								"y ∈ «chart image»(d)",
							},
							Conclusion: "φ(«transition»(d, c, y)) = " +
								"(normalize_on(fst(c), &0, φ ∘ snd(c)) ∘ «chart inverse»(d))(y)",
						},
						Derive(func(e *Argument) {
							y := e.FixAs[Fun[Nat, Real]]("y")
							inImage := e.Assume()
							back := e.TermAs[A]("inverse_on(fst(d), snd(d), y)")
							e.Do(Simp(Fwd(functions.ComposeApply)))
							inDomain := e.Have(
								"the inverse of d sends y into fst(d), so into fst(c)",
								"inverse_on(fst(d), snd(d), y) ∈ fst(c)",
								BySets(
									inImage,
									inside[1],
									functions.InverseOnIn.At(
										e.TermAs[Set[A]]("fst(d)"),
										e.TermAs[Fun2[A, Nat, Real]]("snd(d)"),
										y)))
							e.Show(
								"where the function is φ ∘ snd(c)",
								By(
									inDomain,
									functions.NormalizeOnIn.At(
										domain,
										zero,
										e.TermAs[Fun[A, Real]]("λx:A. φ(snd(c, x))"),
										back)))
						}))
					b.Show(
						"so the function, agreeing with it there, is smooth on the image of d",
						By(
							dOpen,
							agree,
							composite,
							vec_smooth.SmoothCongruence.At(
								n,
								dImage,
								b.TermAs[Fun[Fun[Nat, Real], Real]]("λy:(num → real). φ(«transition»(d, c, y))"),
								b.TermAs[Fun[Fun[Nat, Real], Real]](
									"normalize_on(fst(c), &0, φ ∘ snd(c)) ∘ «chart inverse»(d)"))))
				}))
			a.Show(
				"the open submanifold is a manifold, the function is zero off its space, and smooth in its charts",
				Unfold(SmoothFunctionDef),
				By(
					manifold,
					coordinates,
					domainOpen,
					space,
					OpenSubmanifold.At(M, domain),
					functions.NormalizeOnOut))
		}),
})}

// FunctionRestrict — a smooth function on a manifold, cut to zero off an open
// set U, is a smooth function on the open submanifold on U: the submanifold is
// a manifold, the cut function vanishes off its carrier U, and a chart
// compatible with the submanifold is a chart of the manifold inside U, through
// which the cut function reads as f does, the chart's inverse landing in U.
var FunctionRestrict = functionRestrictThm{family.Add(registry.ProofEntry{
	Name: "FunctionRestrict",
	Key:  "prop_f6b716bd6c1548ac",
	Build: family.Theorem(Statement{
		Binders:    "∀M:manifold_ops(A). ∀U:set(A). ∀f:(A → real).",
		Hypotheses: []string{"smooth_manifold_function(M, f)", "U ∈ M.topology"},
		Conclusion: "smooth_manifold_function(open_submanifold(M, U), normalize_on(U, &0, f))",
	},
		func(
			a *Argument,
			M *Expr[ManifoldOps[A]],
			U *Expr[Set[A]],
			f *Expr[Fun[A, Real]],
			smooth, uOpen Fact,
		) {
			T := a.TermAs[Set[Set[A]]]("M.topology")
			dim := a.TermAs[Nat]("M.dim")
			zero := a.TermAs[Real]("&0")
			parts := a.Conjuncts(
				a.Unfolded(smooth, SmoothFunctionDef),
				"M is a smooth manifold",
				"f vanishes off the carrier",
				"and f read through each compatible chart is smooth")
			submanifold := a.Have(
				"the open submanifold on U is a smooth manifold",
				"smooth_manifold_on(open_submanifold(M, U))",
				By(parts[0], uOpen, OpenSubmanifold.At(M, U)))
			subspaceCarrier := a.Have(
				"U lies in the carrier, so it is the carrier of its subspace",
				"⋃subtopology(M.topology, U) = U",
				By(uOpen, topological_space.SubtopologySpaceOfOpen.At(T, U)))
			vanishes := a.Have(
				"the cut function vanishes off the carrier U of the submanifold",
				"∀x:A. x ∉ ⋃open_submanifold(M, U).topology ⇒ normalize_on(U, &0, f, x) = &0",
				By(subspaceCarrier, OpenSubmanifoldDef.At(M, U), functions.NormalizeOnOut))
			charts := a.Have(
				"read through each chart of the submanifold, the cut function is smooth",
				Statement{
					Binders:    "∀c:prod(set(A), A → num → real).",
					Hypotheses: []string{"compatible_chart(open_submanifold(M, U), c)"},
					Conclusion: "vec_smooth_on⟨M.dim⟩(«chart image»(c), normalize_on(U, &0, f) ∘ «chart inverse»(c))",
				},
				Derive(func(b *Argument) {
					c := b.FixAs[Prod[Set[A], Fun2[A, Nat, Real]]]("c")
					compatibleU := b.Assume()
					domain := b.TermAs[Set[A]]("fst(c)")
					coordinates := b.TermAs[Fun2[A, Nat, Real]]("snd(c)")
					chartImage := b.TermAs[Set[Fun[Nat, Real]]]("«chart image»(c)")
					inM := b.Conjuncts(
						b.Have(
							"c is a chart compatible with M whose domain lies in U",
							"compatible_chart(M, c) ∧ fst(c) ⊆ U",
							By(SmoothManifoldAtlas.Read(parts[0]), uOpen, compatibleU, OpenCompatibleChart.At(M, U, c))),
						"c is compatible with M",
						"its domain lies in U")
					agree := b.Have(
						"on that image, the cut function read through c is f read through c",
						Statement{
							Binders:    "∀y:num → real.",
							Hypotheses: []string{"y ∈ «chart image»(c)"},
							Conclusion: "(normalize_on(U, &0, f) ∘ «chart inverse»(c))(y) = (f ∘ «chart inverse»(c))(y)",
						},
						Derive(func(d *Argument) {
							y := d.FixAs[Fun[Nat, Real]]("y")
							inImage := d.Assume()
							inU := d.Have(
								"the inverse of c sends y into its domain, inside U",
								"inverse_on(fst(c), snd(c), y) ∈ U",
								BySets(inImage, inM[1], functions.InverseOnIn.At(domain, coordinates, y)))
							d.Show(
								"where the cut leaves f as it is",
								Simp(Fwd(functions.ComposeApply)),
								By(inU, functions.NormalizeOnIn.At(U, zero, f, d.TermAs[A]("inverse_on(fst(c), snd(c), y)"))))
						}))
					b.Show(
						"so it is smooth there, as f read through c is",
						By(
							agree,
							inM[0],
							CompatibleChartImage.At(M, c),
							parts[2].At(c),
							vec_smooth.SmoothCongruence.At(
								dim,
								chartImage,
								b.TermAs[Fun[Fun[Nat, Real], Real]]("f ∘ «chart inverse»(c)"),
								b.TermAs[Fun[Fun[Nat, Real], Real]]("normalize_on(U, &0, f) ∘ «chart inverse»(c)"))))
				}))
			a.Show(
				"so the cut function is a smooth function on the open submanifold",
				Simp(Fwd(SmoothFunctionDef)),
				By(submanifold, vanishes, charts, OpenSubmanifoldDef.At(M, U)))
		}),
})}

// FunctionExtendZero — a smooth function on the open submanifold on U whose
// support is closed in the manifold is smooth on the manifold. Near a point of
// U it is the given function. A point off U lies in the complement of the
// support, an open set where f vanishes (inside U because it is off the
// support, off U by normalization), so f normalized to it is the zero function.
// FunctionLocal glues these, and its normalization to the carrier is f again, f
// vanishing off U.
var FunctionExtendZero = functionExtendZeroThm{family.Add(registry.ProofEntry{
	Name: "FunctionExtendZero",
	Key:  "prop_137f2089925d75a4",
	Reading: "The submanifold function already vanishes outside U in the " +
		"same host type A, so no new function is constructed. Ambient closedness " +
		"of its support is the condition that makes this zero extension smooth.",
	Build: family.Theorem(Statement{
		Binders: "∀M:smooth_manifold_on(A). ∀U:set(A). ∀f:(A → real).",
		Hypotheses: []string{
			"U ∈ M.topology",
			"smooth_manifold_function(open_submanifold(M, U), f)",
			"closed_in(M.topology, function_support(subtopology(M.topology, U), &0, f))",
		},
		Conclusion: "smooth_manifold_function(M, f)",
		Abbrev: Abbrev{
			{Name: "support", Text: "function_support(subtopology(M.topology, U), &0, f)"},
			{Name: "outside support", Text: "⋃M.topology ∖ «support»"},
		},
	},
		func(
			a *Argument,
			manifold Fact,
			U *Expr[Set[A]],
			f *Expr[Fun[A, Real]],
			uOpen, smoothU, closed Fact,
		) {
			M := a.TermAs[ManifoldOps[A]]("M")
			T := a.TermAs[Set[Set[A]]]("M.topology")
			subspaceTopology := a.TermAs[Set[Set[A]]]("subtopology(M.topology, U)")
			carrier := a.TermAs[Set[A]]("⋃M.topology")
			zero := a.TermAs[Real]("&0")
			outsideSupport := a.TermAs[Set[A]]("«outside support»")
			topology := SmoothManifoldTopology.Read(manifold)
			onU := a.Conjuncts(
				a.Unfolded(smoothU, SmoothFunctionDef),
				"the open submanifold on U is a manifold",
				"f vanishes off its carrier",
				"and f reads smoothly through its compatible charts")
			subspaceCarrier := a.Have(
				"U, open, is the carrier of its subspace",
				"⋃subtopology(M.topology, U) = U",
				By(uOpen, topological_space.SubtopologySpaceOfOpen.At(T, U)))
			offU := a.Have(
				"so f vanishes off U",
				"∀x:A. x ∉ U ⇒ f(x) = &0",
				By(Normalized, onU[1], subspaceCarrier))
			subspace := a.Have(
				"the subspace on U is a topology",
				"is_topology(subtopology(M.topology, U))",
				By(topological_space.SubtopologyTopology.Read(topology)))
			nonzeroSet := a.TermAs[Set[A]]("{x:A | x ∈ ⋃subtopology(M.topology, U) ∧ f(x) ≠ &0}")
			nonzeroInSubspace := a.Have(
				"the points of the subspace where f is not zero lie in it",
				"{x:A | x ∈ ⋃subtopology(M.topology, U) ∧ f(x) ≠ &0} ⊆ ⋃subtopology(M.topology, U)",
				BySets())
			supportInU := a.Have(
				"the support, their closure in the subspace, lies in U",
				"«support» ⊆ U",
				By(
					subspace,
					nonzeroInSubspace,
					subspaceCarrier,
					function_support.SupportDef.At(subspaceTopology, zero, f),
					topological_space.ClosureSubsetSpace.At(subspaceTopology, nonzeroSet)))
			outsideOpen := a.Have(
				"the support is closed in M, so the rest of the carrier is open",
				"«outside support» ∈ M.topology",
				By(closed, topological_space.ClosedInDef.At(T, a.TermAs[Set[A]]("«support»"))))
			zeroOutside := a.Have(
				"f vanishes outside its support",
				"∀x:A. x ∈ «outside support» ⇒ f(x) = &0",
				Derive(func(b *Argument) {
					x := b.FixAs[A]("x")
					outside := b.Assume()
					notInSupport := b.Have(
						"x is not in the support",
						"x ∉ «support»",
						BySets(outside))
					b.Show(
						"in U, f vanishes off its support in the subspace; off U it vanishes",
						By(
							notInSupport,
							offU,
							subspaceCarrier,
							function_support.SupportOutside.At(subspaceTopology, zero, f, x)))
				}))
			zeroFunction := a.Have(
				"so f normalized to the rest of the carrier is the zero function",
				"normalize_on(«outside support», &0, f) = (λx:A. &0)",
				Funext(),
				By(zeroOutside, functions.NormalizeOnDef.At(outsideSupport, zero, f)))
			outsideManifold := a.Have(
				"the rest of the carrier is an open submanifold",
				"smooth_manifold_on(open_submanifold(M, «outside support»))",
				By(manifold, outsideOpen, OpenSubmanifold.At(M, outsideSupport)))
			smoothOutside := a.Have(
				"on which f normalized there, the zero function, is smooth",
				"smooth_manifold_function(open_submanifold(M, «outside support»), "+
					"    normalize_on(«outside support», &0, f))",
				Simp(Fwd(zeroFunction)),
				By(a.Simplified(
					GroupPremises(
						outsideManifold,
						FunctionConstant.At(a.TermAs[ManifoldOps[A]]("open_submanifold(M, «outside support»)"), zero)),
					Fwd(functions.NormalizeOnDef))))
			normalizeOff := a.Have(
				"normalizing f to a set it vanishes off leaves f",
				"∀V:set(A). (∀x:A. x ∉ V ⇒ f(x) = &0) ⇒ normalize_on(V, &0, f) = f",
				Derive(func(b *Argument) {
					V := b.FixAs[Set[A]]("V")
					vanishes := b.Assume()
					b.Show(
						"pointwise, the normalization reads f in V and zero, f's value, off V",
						Funext(),
						By(vanishes, functions.NormalizeOnDef.At(V, zero, f)))
				}))
			smoothCutU := a.Have(
				"f normalized to U is f, smooth on the open submanifold on U",
				"smooth_manifold_function(open_submanifold(M, U), normalize_on(U, &0, f))",
				By(smoothU, normalizeOff.At(U), offU))
			local := a.Have(
				"around each point of the carrier, f normalized to an open set is smooth on its submanifold",
				Statement{
					Binders:    "∀x:A.",
					Hypotheses: []string{"x ∈ ⋃M.topology"},
					Conclusion: "∃V:set(A). " +
						"    V ∈ M.topology ∧ " +
						"    x ∈ V ∧ " +
						"    smooth_manifold_function(open_submanifold(M, V), normalize_on(V, &0, f))",
				},
				Derive(func(b *Argument) {
					b.FixAs[A]("x")
					inCarrier := b.Assume()
					b.Cases(b.Term("x ∈ U"))
					b.When(
						"a point of U has U around it",
						func(c *Argument, inU Fact) {
							c.Take(U)
							c.Show(
								"U is open, holds x, and carries f smoothly",
								By(uOpen, inU, smoothCutU))
						})
					b.Otherwise(
						"a point off U lies outside the support, which lies in U",
						func(c *Argument, notInU Fact) {
							outside := c.Have(
								"x lies outside the support",
								"x ∈ «outside support»",
								BySets(notInU, inCarrier, supportInU))
							c.Take(outsideSupport)
							c.Show(
								"the rest of the carrier is open, holds x, and carries f smoothly",
								By(outsideOpen, outside, smoothOutside))
						})
				}))
			offCarrier := a.Have(
				"f vanishes off the carrier, which holds U",
				"∀x:A. x ∉ ⋃M.topology ⇒ f(x) = &0",
				BySets(offU, uOpen))
			a.Show(
				"so f normalized to the carrier is smooth on M, and that normalization is f",
				By(manifold, local, normalizeOff.At(carrier), offCarrier, FunctionLocal.At(M, f)))
		}),
})}

// LocallyConstantFunctionSmooth — a function locally constant on an open set
// U, read on U, is smooth on the open submanifold there: about each point it
// is constant on an open V inside U, where it reads as a constant function of
// the open submanifold on V, and smoothness is local (FunctionLocal).
var LocallyConstantFunctionSmooth = locallyConstantFunctionSmoothThm{family.Add(registry.ProofEntry{
	Name: "LocallyConstantFunctionSmooth",
	Key:  "prop_203622590aaef5c7",
	Build: family.Theorem(Statement{
		Binders:    "∀M:smooth_manifold_on(A). ∀U:set(A). ∀f:(A → real).",
		Hypotheses: []string{"U ∈ M.topology", "locally_constant_on(M.topology, U, f)"},
		Conclusion: "smooth_manifold_function(open_submanifold(M, U), normalize_on(U, &0, f))",
	}, func(b *Argument, manifold Fact, U *Expr[Set[A]], f *Arrow[A, Real], open, constantNear Fact) {
		M := b.TermAs[ManifoldOps[A]]("M")
		T := b.TermAs[Set[Set[A]]]("M.topology")
		topology := SmoothManifoldTopology.Read(manifold)
		near := b.Simplified(constantNear, Fwd(connected.LocallyConstantOnDef))
		sub := b.TermAs[ManifoldOps[A]]("open_submanifold(M, U)")
		subManifold := b.Have(
			"the open set U is a smooth manifold",
			"smooth_manifold_on(open_submanifold(M, U))",
			By(manifold, open, At(OpenSubmanifold, M, U)))
		inSpace := b.Have(
			"U lies in the space",
			"U ⊆ ⋃M.topology",
			BySets(open))
		whole := b.Have(
			"the space of the open submanifold on U is U",
			"⋃open_submanifold(M, U).topology = U",
			By(inSpace, At(OpenSubmanifoldSpace, M, U)))
		local := b.Have(
			"near each point of U, f read on an open neighbourhood is smooth there",
			Statement{
				Binders:    "∀x:A.",
				Hypotheses: []string{"x ∈ ⋃open_submanifold(M, U).topology"},
				Conclusion: "∃V:set(A). " +
					"    V ∈ open_submanifold(M, U).topology ∧ " +
					"    x ∈ V ∧ " +
					"    smooth_manifold_function(open_submanifold(open_submanifold(M, U), V), normalize_on(V, &0, f))",
			},
			Derive(func(d *Argument) {
				d.FixAs[A]("x")
				inside := d.Assume()
				V, around := d.ObtainAs[Set[A]](
					"f is constant on an open V about x inside U",
					"∃V:set(A). V ∈ M.topology ∧ x ∈ V ∧ V ⊆ U ∧ (∀y:A. y ∈ V ⇒ f(y) = f(x))",
					By(inside, whole, near))
				at := d.Conjuncts(
					around,
					"V is open",
					"x lies in V",
					"V lies in U",
					"f is f(x) on V")
				vInU := d.Have(
					"V is open in the open submanifold on U",
					"V ∈ open_submanifold(M, U).topology",
					By(
						open,
						at[0],
						at[2],
						OpenSubmanifoldDef.At(M, U),
						topology,
						topological_space.OpenInOpenSubtopology.At(T, U, V)))
				subV := d.TermAs[ManifoldOps[A]]("open_submanifold(M, V)")
				vManifold := d.Have(
					"the open set V is a smooth manifold",
					"smooth_manifold_on(open_submanifold(M, V))",
					By(manifold, at[0], At(OpenSubmanifold, M, V)))
				vInSpace := d.Have(
					"V lies in the space",
					"V ⊆ ⋃M.topology",
					BySets(at[0]))
				vWhole := d.Have(
					"the space of the open submanifold on V is V",
					"⋃open_submanifold(M, V).topology = V",
					By(vInSpace, At(OpenSubmanifoldSpace, M, V)))
				flat := d.Have(
					"read on V, f is the constant f(x)",
					"normalize_on(V, &0, f) = normalize_on(⋃open_submanifold(M, V).topology, &0, λz:A. f(x))",
					vWhole.Rw(),
					Simp(Fwd(functions.NormalizeOnDef)),
					Funext(),
					Derive(func(e *Argument) {
						e.FixAs[A]("y")
						e.Show(
							"on V both read f(x)",
							By(at[3]))
					}))
				d.Take(V)
				d.Show(
					"the constant f(x) is smooth on V",
					By(
						vInU,
						at[1],
						flat,
						manifold,
						open,
						at[2],
						NestedOpenSubmanifold.At(M, V, U),
						vManifold,
						At(FunctionConstant, subV, d.TermAs[Real]("f(x)"))))
			}))
		b.Show(
			"so f, read on U, is a smooth function on U",
			By(Normalized, local, whole, subManifold, At(FunctionLocal, sub, f)))
	}),
})}
