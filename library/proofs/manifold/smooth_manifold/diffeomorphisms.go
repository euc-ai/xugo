// Diffeomorphisms of manifolds. A compatible chart is a diffeomorphism of
// its domain onto its image in ℝⁿ. A diffeomorphism inverts, and restricts to
// open sets; equal-dimensional immersions give local diffeomorphisms and
// injective ones give open images.

package smooth_manifold

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/proofs/topology/continuous"
	"github.com/euc-ai/xugo/library/proofs/topology/topological_space"
	"github.com/euc-ai/xugo/library/proofs/vector/determinant"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_smooth"
	"github.com/euc-ai/xugo/library/registry"
)

// CompatibleChartDiffeomorphism — a compatible chart of a manifold is a
// diffeomorphism of its domain, an open submanifold, onto its image, an open
// subset of ℝⁿ with the identity chart. Both are manifolds, and the chart is
// a homeomorphism of the two subspaces. Read in a chart d of the submanifold
// and the identity chart, the chart is the transition from d to c on a part
// of their overlap; read the other way, its inverse agrees on the overlap of
// c and d with the transition from c to d, the identity's inverse returning
// each point. Transitions between compatible charts are smooth
// (CompatibleTransitionSmooth).
var CompatibleChartDiffeomorphism = compatibleChartDiffeomorphismThm{family.Add(registry.ProofEntry{
	Name: "CompatibleChartDiffeomorphism",
	Key:  "prop_d0f4443885967d58",
	Reading: "The predicate reads the inverse as inverse_on(fst(c), snd(c)), the union of " +
		"the subtopology being fst(c). This is what moves a statement about an open subset of " +
		"ℝⁿ, such as a convex set's smooth contraction, into a coordinate ball of the manifold.",
	Build: family.Theorem(Statement{
		Binders:    "∀M:smooth_manifold_on(A). ∀c:prod(set(A), A → num → real).",
		Hypotheses: []string{"compatible_chart(M, c)"},
		Conclusion: "smooth_manifold_diffeomorphism(open_submanifold(M, fst(c)), " +
			"    euclidean_open_manifold(M.dim, «chart image»(c)), " +
			"    snd(c))",
		Abbrev: Abbrev{
			{Name: "domain manifold", Text: "open_submanifold(M, fst(c))"},
			{Name: "image manifold", Text: "euclidean_open_manifold(M.dim, «chart image»(c))"},
		},
	},
		func(
			a *Argument,
			manifold Fact,
			c *Expr[Prod[Set[A], Fun2[A, Nat, Real]]],
			compatible Fact,
		) {
			type point = Fun[Nat, Real]
			type chart = Prod[Set[A], Fun2[A, Nat, Real]]
			type identityChart = Prod[Set[point], Fun2[point, Nat, Real]]
			M := a.TermAs[ManifoldOps[A]]("M")
			n := a.TermAs[Nat]("M.dim")
			T := a.TermAs[Set[Set[A]]]("M.topology")
			domain := a.TermAs[Set[A]]("fst(c)")
			coordinates := a.TermAs[Fun2[A, Nat, Real]]("snd(c)")
			W := a.TermAs[Set[point]]("«chart image»(c)")
			domainManifold := a.TermAs[ManifoldOps[A]]("«domain manifold»")
			imageManifold := a.TermAs[ManifoldOps[point]]("«image manifold»")
			inverse := a.TermAs[Fun[point, A]]("«chart inverse»(c)")
			identity := a.TermAs[identityChart]("(«chart image»(c), identity_map)")
			atlas := SmoothManifoldAtlas.Read(manifold)
			cChart := a.Have(
				"c is a chart",
				"manifold_chart⟨M.dim⟩(M.topology, c)",
				By(compatible, CompatibleChartIsChart.At(M, c)))
			chartData := a.Conjuncts(
				a.Unfolded(cChart, ChartDef),
				"M.topology is a topology",
				"The domain of c is open",
				"Its image is open in ℝⁿ",
				"c is a homeomorphism of its domain onto its image")
			domainOpen, imageOpen, homeomorphism := chartData[1], chartData[2], chartData[3]
			carrier := a.Have(
				"The domain of c is the carrier of its subspace",
				"⋃subtopology(M.topology, fst(c)) = fst(c)",
				By(domainOpen, topological_space.SubtopologySpaceOfOpen.At(T, domain)))
			domainIsManifold := a.Have(
				"The open domain of c is a submanifold",
				"smooth_manifold_on(«domain manifold»)",
				By(manifold, domainOpen, OpenSubmanifold.At(M, domain)))
			imageIsManifold := a.Have(
				"The image of c, open in ℝⁿ, is a manifold with the identity chart",
				"smooth_manifold_on(«image manifold»)",
				By(imageOpen, EuclideanOpenManifold.At(n, W)))
			chartPair := a.Have(
				"A chart of the submanifold is a chart compatible with M inside "+
					"the domain of c, and the only chart of the image is the identity",
				Statement{
					Binders:    "∀d:prod(set(A), A → num → real). ∀e:prod(set(num → real), (num → real) → num → real).",
					Hypotheses: []string{"d ∈ «domain manifold».atlas", "e ∈ «image manifold».atlas"},
					Conclusion: "compatible_chart(M, d) ∧ fst(d) ⊆ fst(c) ∧ e = («chart image»(c), identity_map)",
				},
				Derive(func(pair *Argument) {
					pair.FixAs[chart]("d")
					e := pair.FixAs[identityChart]("e")
					inAtlases := pair.Assume()
					pair.Show(
						"The submanifold's atlas holds the compatible charts inside fst(c), the image's the identity alone",
						SplitConj(
							Case(
								"d is a chart compatible with M inside the domain of c",
								By(inAtlases, OpenSubmanifoldDef.At(M, domain))),
							Case(
								"e is the identity chart of the image",
								By(
									inAtlases,
									EuclideanOpenManifoldDef.At(n, W),
									EuclideanAtlasDef.At(W),
									set_basic.InSing.At(e, identity)))))
				}))
			forward := a.Have(
				"c is a smooth map of the submanifold onto the image",
				"smooth_manifold_map(«domain manifold», «image manifold», snd(c))",
				Derive(func(b *Argument) {
					chartTest := b.Have(
						"Read in a chart of the submanifold and the identity chart, c is smooth",
						Statement{
							Binders:    "∀d:prod(set(A), A → num → real). ∀e:prod(set(num → real), (num → real) → num → real).",
							Hypotheses: []string{"d ∈ «domain manifold».atlas", "e ∈ «image manifold».atlas"},
							Conclusion: "vec_smooth_map_on⟨«domain manifold».dim, «image manifold».dim⟩( " +
								"    «map domain»(d, e, snd(c)), «coordinate map»(d, e, snd(c)))",
						},
						Derive(func(pair *Argument) {
							d := pair.FixAs[chart]("d")
							e := pair.FixAs[identityChart]("e")
							inAtlases := pair.Assume()
							charts := pair.Conjuncts(
								GroupPremises(inAtlases, chartPair.At(d, e)),
								"d is a chart compatible with M",
								"inside the domain of c",
								"e is the identity chart of the image")
							dCompatible, dInside, isIdentity := charts[0], charts[1], charts[2]
							part := pair.TermAs[Set[point]]("image(snd(d), «chartPreimage»(d, snd(c), «chart image»(c)))")
							inside := pair.Have(
								"The points of d that c carries into its image lie in the overlap of d and c",
								"image(snd(d), «chartPreimage»(d, snd(c), «chart image»(c))) ⊆ «overlap»(d, c)",
								BySets(dInside))
							pair.Show(
								"Read so, c is the transition from d to c, smooth on their overlap and so on this part of it",
								isIdentity.Rw(),
								Simp(
									Fwd(OpenSubmanifoldDef),
									Fwd(EuclideanOpenManifoldDef),
									Fwd(pairs.Fst),
									Fwd(pairs.Snd),
									Fwd(functions.ComposeIdentity)),
								By(
									atlas,
									inside,
									dCompatible,
									compatible,
									CompatibleTransitionSmooth.At(M, d, c),
									vec_smooth.VecSmoothMapSubset.At(
										pair.TermAs[Set[point]]("«overlap»(d, c)"),
										part,
										pair.VecFunAt[Real](n, n, "«transition»(d, c)"))))
						}))
					b.Show(
						"Both are manifolds, c is continuous, and it is smooth in their charts",
						By(
							continuous.HomeomorphismContinuous.Read(homeomorphism),
							domainIsManifold,
							imageIsManifold,
							chartTest,
							SmoothMapDef.At(domainManifold, imageManifold, coordinates),
							OpenSubmanifoldDef.At(M, domain),
							EuclideanOpenManifoldDef.At(n, W)))
				}))
			backward := a.Have(
				"The inverse of c is a smooth map of the image back into the submanifold",
				"smooth_manifold_map(«image manifold», «domain manifold», «chart inverse»(c))",
				Derive(func(b *Argument) {
					continuity := b.Have(
						"The inverse of c is continuous, the inverse of a homeomorphism",
						"continuous_map(subtopology(euclidean_topology(M.dim), «chart image»(c)), "+
							"    subtopology(M.topology, fst(c)), "+
							"    «chart inverse»(c))",
						By(
							continuous.HomeomorphismInverse.Read(homeomorphism),
							carrier,
							continuous.HomeomorphicMap.At(
								b.TermAs[Set[Set[point]]]("subtopology(euclidean_topology(M.dim), «chart image»(c))"),
								b.TermAs[Set[Set[A]]]("subtopology(M.topology, fst(c))"),
								inverse)))
					chartTest := b.Have(
						"Read in the identity chart and a chart of the submanifold, the inverse of c is smooth",
						Statement{
							Binders:    "∀e:prod(set(num → real), (num → real) → num → real). ∀d:prod(set(A), A → num → real).",
							Hypotheses: []string{"e ∈ «image manifold».atlas", "d ∈ «domain manifold».atlas"},
							Conclusion: "vec_smooth_map_on⟨«image manifold».dim, «domain manifold».dim⟩( " +
								"    «map domain»(e, d, «chart inverse»(c)), «coordinate map»(e, d, «chart inverse»(c)))",
						},
						Derive(func(pair *Argument) {
							e := pair.FixAs[identityChart]("e")
							d := pair.FixAs[chart]("d")
							inAtlases := pair.Assume()
							charts := pair.Conjuncts(
								GroupPremises(inAtlases, chartPair.At(d, e)),
								"d is a chart compatible with M",
								"inside the domain of c",
								"e is the identity chart of the image")
							dCompatible, isIdentity := charts[0], charts[2]
							overlap := pair.TermAs[Set[point]]("«overlap»(c, d)")
							overlapOpen := pair.Have(
								"The overlap of c and d is open in the coordinates of c",
								"«overlap»(c, d) ∈ euclidean_topology(M.dim)",
								By(cChart, dCompatible, CompatibleChartIsChart.At(M, d), ChartOverlapOpen.At(n, T, c, d)))
							part := pair.TermAs[Set[point]](
								"{y:num → real | y ∈ «chart image»(c) ∧ inverse_on(fst(c), snd(c), y) ∈ fst(d)}")
							inside := pair.Have(
								"A point of the image whose inverse lies in d lies in the overlap of c and d",
								"{y:num → real | y ∈ «chart image»(c) ∧ inverse_on(fst(c), snd(c), y) ∈ fst(d)} ⊆ «overlap»(c, d)",
								BySets(
									At(functions.InverseOnIn, domain, coordinates),
									At(functions.InverseOnRight, domain, coordinates)))
							agree := pair.Have(
								"On the overlap the inverse read in the charts is the transition from c to d",
								Statement{
									Binders:    "∀y:(num → real).",
									Hypotheses: []string{"y ∈ «overlap»(c, d)"},
									Conclusion: "(snd(d) ∘ «chart inverse»(c) ∘ inverse_on(«chart image»(c), identity_map))(y) = " +
										"«transition»(c, d)(y)",
								},
								Derive(func(at *Argument) {
									y := at.FixAs[point]("y")
									inOverlap := at.Assume()
									inImage := at.Have(
										"y lies in the image of c",
										"y ∈ «chart image»(c)",
										By(
											inOverlap,
											set_image.ImageSubset.At(coordinates, at.TermAs[Set[A]]("fst(c) ∩ fst(d)"), domain),
											set_order.InterSubset,
											set_basic.SubsetDef.At(overlap, W)))
									fixed := at.Have(
										"so the inverse of the identity on the image returns y",
										"inverse_on(«chart image»(c), identity_map, y) = y",
										By(inImage, functions.InverseOnIdentity.At(W, y)))
									at.Show(
										"and the inverse of c then reads y in the coordinates of d",
										Simp(Fwd(fixed), Fwd(functions.ComposeApply)),
										Basic())
								}))
							readInCharts := pair.VecFunAt[Real](
								n,
								n,
								"snd(d) ∘ «chart inverse»(c) ∘ inverse_on(«chart image»(c), identity_map)")
							pair.Show(
								"The transition from c to d is smooth on the open overlap, so the "+
									"inverse agreeing with it there is smooth there, and so on this part of it",
								isIdentity.Rw(),
								Simp(
									Fwd(OpenSubmanifoldDef),
									Fwd(EuclideanOpenManifoldDef),
									Fwd(pairs.Fst),
									Fwd(pairs.Snd),
									Fwd(set_image.ImageI)),
								By(
									atlas,
									agree,
									overlapOpen,
									inside,
									dCompatible,
									compatible,
									CompatibleTransitionSmooth.At(M, c, d),
									vec_smooth.VecSmoothMapCongruence.At(
										overlap,
										pair.VecFunAt[Real](n, n, "«transition»(c, d)"),
										readInCharts),
									vec_smooth.VecSmoothMapSubset.At(overlap, part, readInCharts)))
						}))
					b.Show(
						"Both are manifolds, the inverse is continuous, and it is smooth in their charts",
						By(
							imageIsManifold,
							domainIsManifold,
							chartTest,
							continuity,
							SmoothMapDef.At(imageManifold, domainManifold, inverse),
							OpenSubmanifoldDef.At(M, domain),
							EuclideanOpenManifoldDef.At(n, W)))
				}))
			a.Show(
				"c and its inverse, on the carrier fst(c) of the submanifold, are smooth, and c is a homeomorphism",
				By(
					forward,
					backward,
					homeomorphism,
					carrier,
					DiffeomorphismDef.At(domainManifold, imageManifold, coordinates),
					OpenSubmanifoldDef.At(M, domain),
					EuclideanOpenManifoldDef.At(n, W)))
		}),
})}

var DiffeomorphismInverse = diffeomorphismInverseThm{family.Add(registry.ProofEntry{
	Name: "DiffeomorphismInverse",
	Key:  "prop_ffa8679d23418dc0",
	Deps: []registry.EntryLike{DiffeomorphismDef, SmoothMapCongruence, continuous.HomeomorphismInverse},
	Build: family.Card(Statement{
		Binders: "∀M:manifold_ops(A). ∀N:manifold_ops(B). ∀f:(A → B).",
		Hypotheses: []string{
			"smooth_manifold_diffeomorphism(M, N, f)",
		},
		Conclusion: "smooth_manifold_diffeomorphism(N, M, inverse_on(⋃M.topology, f))",
	},
		"HomeomorphismInverse gives the inverse homeomorphism and both carrier "+
			"inverse equations. The inverse of inverse_on agrees with f on the "+
			"source carrier, so SmoothMapCongruence supplies its smoothness."),
})}

var DiffeomorphismOpenRestrict = diffeomorphismOpenRestrictThm{family.Add(registry.ProofEntry{
	Name: "DiffeomorphismOpenRestrict",
	Key:  "prop_b815949119455416",
	Reading: "The target is the actual image of U, with the ambient restricted compatible " +
		"atlas. An empty U gives the diffeomorphism between empty open submanifolds.",
	Deps: []registry.EntryLike{
		DiffeomorphismDef,
		SmoothMapRestrict,
		SmoothMapCongruence,
		continuous.HomeomorphismIffOpenBijection,
		continuous.HomeomorphismSubtopologies,
	},
	Build: family.Card(Statement{
		Binders: "∀M:manifold_ops(A). ∀N:manifold_ops(B). ∀f:(A → B). ∀U:set(A).",
		Hypotheses: []string{
			"smooth_manifold_diffeomorphism(M, N, f)",
			"U ∈ M.topology",
		},
		Conclusion: "image(f, U) ∈ N.topology ∧ " +
			"smooth_manifold_diffeomorphism(open_submanifold(M, U), open_submanifold(N, image(f, U)), f)",
	},
		"The homeomorphism sends U to an open set and restricts to a homeomorphism onto that "+
			"image. Restrict both smooth directions to these opens; their inverse equations "+
			"identify the restricted inverse_on with the original inverse on the image."),
})}

var ImmersionLocalDiffeomorphism = immersionLocalDiffeomorphismThm{family.Add(registry.ProofEntry{
	Name: "ImmersionLocalDiffeomorphism",
	Key:  "prop_4b3fa98476b646a2",
	Reading: "Equal source and target dimensions are essential. The " +
		"zero-dimensional case is the inverse map between singleton chart neighbourhoods.",
	Deps: []registry.EntryLike{
		ImmersionDef,
		SmoothMapCompatibleCharts,
		OpenCompatibleChart,
		vec_smooth.SmoothInverseFunction,
		determinant.DeterminantZeroIffDependent,
	},
	Build: family.Card(Statement{
		Binders: "∀M:manifold_ops(A). ∀N:manifold_ops(B). ∀f:(A → B). ∀x:A.",
		Hypotheses: []string{
			"smooth_manifold_immersion(M, N, f)",
			"M.dim = N.dim",
			"x ∈ ⋃M.topology",
		},
		Conclusion: "∃U:set(A). ∃V:set(B). " +
			"    U ∈ M.topology ∧ " +
			"    V ∈ N.topology ∧ " +
			"    x ∈ U ∧ " +
			"    f(x) ∈ V ∧ " +
			"    smooth_manifold_diffeomorphism(open_submanifold(M, U), open_submanifold(N, V), f)",
	},
		"Choose compatible charts at x and f(x). The injective square Jacobian has nonzero "+
			"determinant, so SmoothInverseFunction gives a coordinate diffeomorphism on smaller opens; "+
			"transport it back through the two charts and identify the restricted compatible atlases."),
})}

var InjectiveImmersionDiffeomorphism = injectiveImmersionDiffeomorphismThm{family.Add(registry.ProofEntry{
	Name: "InjectiveImmersionDiffeomorphism",
	Key:  "prop_65aed2184dd00aa1",
	Reading: "No compactness is required. The image atlas is restricted " +
		"from the target, and global injectivity is needed to glue one inverse.",
	Deps: []registry.EntryLike{
		DiffeomorphismDef,
		ImmersionDef,
		ImmersionLocalDiffeomorphism,
		SmoothMapLocal,
		SmoothMapRestrict,
		SmoothMapCongruence,
		continuous.HomeomorphismIffOpenBijection,
	},
	Build: family.Card(Statement{
		Binders: "∀M:manifold_ops(A). ∀N:manifold_ops(B). ∀f:(A → B).",
		Hypotheses: []string{
			"smooth_manifold_immersion(M, N, f)",
			"M.dim = N.dim",
			"injective_on(⋃M.topology, f)",
		},
		Conclusion: "image(f, ⋃M.topology) ∈ N.topology ∧ " +
			"smooth_manifold_diffeomorphism(M, open_submanifold(N, image(f, ⋃M.topology)), f)",
	},
		"ImmersionLocalDiffeomorphism makes f locally open and provides smooth local inverses. "+
			"Global injectivity makes these inverses agree on their overlaps; the image is open, "+
			"the induced bijection is a homeomorphism, and SmoothMapLocal glues its inverse."),
})}
