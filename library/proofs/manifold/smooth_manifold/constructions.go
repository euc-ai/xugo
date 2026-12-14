// Euclidean open sets with their identity charts, the empty space, and the
// open sets of a smooth manifold with the compatible charts inside them are
// smooth manifolds. A chart of the subspace on an open set is a chart of the
// space inside it, and a chart is compatible with an open submanifold exactly
// when it is compatible with the manifold and lies inside; the open
// submanifold on the whole space carries every compatible chart, and an open
// submanifold of an open submanifold is one of the manifold.

package smooth_manifold

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinal"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_algebra"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/proofs/topology/continuous"
	"github.com/euc-ai/xugo/library/proofs/topology/countability"
	"github.com/euc-ai/xugo/library/proofs/topology/topological_space"
	"github.com/euc-ai/xugo/library/proofs/vector/euclidean_topology"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_smooth"
	"github.com/euc-ai/xugo/library/registry"
)

// EuclideanOpenManifold — an open set U of ℝⁿ, with the subspace topology and the
// identity chart, is a smooth manifold: the subspace is a Hausdorff, second
// countable topology; (U, identity_map) is a chart of ℝⁿ inside U, so of the
// subspace, and its domain is the whole subspace; and its one transition is
// the identity's inverse on U, the identity there, smooth as the identity is.
var EuclideanOpenManifold = euclideanOpenManifoldThm{family.Add(registry.ProofEntry{
	Name: "EuclideanOpenManifold",
	Key:  "prop_c8568a3e8456e3ae",
	Build: family.Theorem(Statement{
		Binders:    "∀n:num. ∀U:set(num → real).",
		Hypotheses: []string{"U ∈ euclidean_topology(n)"},
		Conclusion: "smooth_manifold_on(euclidean_open_manifold(n, U))",
	},
		func(a *Argument, n *Expr[Nat], U *Expr[Set[Fun[Nat, Real]]], uOpen Fact) {
			E := a.TermAs[Set[Set[Fun[Nat, Real]]]]("euclidean_topology(n)")
			subspaceTopology := a.TermAs[Set[Set[Fun[Nat, Real]]]]("subtopology(euclidean_topology(n), U)")
			identityChart := a.TermAs[Prod[Set[Fun[Nat, Real]], Fun2[Fun[Nat, Real], Nat, Real]]](
				"(U, identity_map)")
			topology := euclidean_topology.EuclideanTopology.At(n)
			subspace := a.Have(
				"the subspace on U is a topology",
				"is_topology(subtopology(euclidean_topology(n), U))",
				By(topology, topological_space.SubtopologyTopology.At(E, U)))
			hausdorff := a.Have(
				"it is Hausdorff, as ℝⁿ is",
				"hausdorff(subtopology(euclidean_topology(n), U))",
				By(euclidean_topology.EuclideanHausdorff.At(n), topological_space.HausdorffSubtopology.At(E, U)))
			secondCountable := a.Have(
				"and second countable, as ℝⁿ is",
				"second_countable_space(subtopology(euclidean_topology(n), U))",
				By(
					euclidean_topology.EuclideanSecondCountable.At(n),
					countability.SecondCountableSubtopology.At(E, U)))
			imageU := a.Have(
				"the identity carries U onto itself",
				"image(identity_map, U) = U",
				Simp(Fwd(functions.IdentityApply), Fwd(set_image.ImageIdentity)),
				Refl())
			chartE := a.Have(
				"the identity of U is a chart of ℝⁿ, a homeomorphism of the subspace on U onto itself",
				"manifold_chart⟨n⟩(euclidean_topology(n), (U, identity_map))",
				By(
					topology,
					uOpen,
					imageU,
					ChartDef.At(n, E, identityChart),
					continuous.HomeomorphismIdentity.At(subspaceTopology),
					pairs.Fst,
					pairs.Snd))
			chart := a.Have(
				"its domain U is open, so it is a chart of the subspace on U",
				"manifold_chart⟨n⟩(subtopology(euclidean_topology(n), U), (U, identity_map))",
				By(
					topology,
					uOpen,
					chartE,
					OpenSubspaceChart.At(n, E, identityChart, U),
					pairs.Fst,
					set_order.SubsetRefl))
			carrier := a.Have(
				"U lies in ℝⁿ, so it is the carrier of its subspace",
				"⋃subtopology(euclidean_topology(n), U) = U",
				By(uOpen, topological_space.SubtopologySpaceOfOpen.At(E, U)))
			cover := a.Have(
				"so the domain of the identity chart covers the subspace",
				"⋃image(fst, euclidean_atlas(U)) = ⋃subtopology(euclidean_topology(n), U)",
				BySets(carrier, EuclideanAtlasDef.At(U), pairs.Fst))
			coordinates := a.Have(
				"each coordinate is smooth on U, a set of n-vectors",
				"∀i:num. vec_smooth_on⟨n⟩(U, λx:(num → real). x(i))",
				By(uOpen, euclidean_topology.OpenSubsetSpace.At(n, U), vec_smooth.SmoothCoordinate))
			identitySmooth := a.Have(
				"so the identity is a smooth map of U",
				"vec_smooth_map_on⟨n, n⟩(U, λx:(num → real). x)",
				By(
					coordinates,
					uOpen,
					vec_smooth.SmoothMapOnDef.At(U, a.VecFunAt[Real](n, n, "λx:(num → real). x")),
					euclidean_topology.OpenSubsetSpace.At(n, U),
					set_basic.SubsetDef))
			inverseIdentity := a.Have(
				"the inverse of the identity on U is the identity there",
				"∀x:num → real. x ∈ U ⇒ inverse_on(U, identity_map, x) = x",
				By(functions.InverseOnIdentity))
			inverseOfLambdaIdentity := a.Simplified(inverseIdentity, Fwd(functions.IdentityApply))
			// identity_map is pinned at num → real: the abbreviations take a chart's coordinates as
			// A → num → real, which the parser does not unify with identity_map's α → α on its own.
			transition := a.Have(
				"the transition of the identity chart is that inverse on U, smooth as the identity is",
				"vec_smooth_map_on⟨n, n⟩( "+
					"    «overlap»((U, identity_map⟨A:num → real⟩), (U, identity_map⟨A:num → real⟩)), "+
					"    «transition»((U, identity_map⟨A:num → real⟩), (U, identity_map⟨A:num → real⟩)))",
				Simp(
					Fwd(pairs.Fst),
					Fwd(pairs.Snd),
					Fwd(functions.ComposeIdentity),
					Fwd(set_algebra.InterIdempot),
					Fwd(functions.IdentityApply),
					Fwd(set_image.ImageIdentity)),
				By(
					inverseOfLambdaIdentity,
					uOpen,
					identitySmooth,
					vec_smooth.VecSmoothMapCongruence.At(
						U,
						a.VecFunAt[Real](n, n, "λx:(num → real). x"),
						a.VecFunAt[Real](n, n, "inverse_on(U, λx:(num → real). x)"))))
			smoothAtlas := a.Have(
				"the identity chart alone is a smooth atlas of the subspace",
				"smooth_atlas⟨n⟩(subtopology(euclidean_topology(n), U), euclidean_atlas(U))",
				Simp(Fwd(AtlasDef), Fwd(EuclideanAtlasDef), Fwd(set_basic.InSing)),
				By(Normalized, subspace, cover, chart, transition, EuclideanAtlasDef.At(U)))
			a.Show(
				"so the open set with its identity chart is a smooth manifold",
				By(
					subspace,
					hausdorff,
					secondCountable,
					smoothAtlas,
					SmoothManifoldOn.At(a.TermAs[ManifoldOps[Fun[Nat, Real]]]("euclidean_open_manifold(n, U)")),
					EuclideanOpenManifoldDef.At(n, U)))
		}),
})}

// EuclideanIdentityCompatible — the identity of an open set U of ℝⁿ is a
// compatible chart of the Euclidean open manifold on U: it is the one chart of
// that manifold's atlas, and a chart of a smooth manifold's atlas is
// compatible.
var EuclideanIdentityCompatible = euclideanIdentityCompatibleThm{family.Add(registry.ProofEntry{
	Name: "EuclideanIdentityCompatible",
	Key:  "prop_292abb9305625dee",
	Build: family.Theorem(Statement{
		Binders:    "∀n:num. ∀U:set(num → real).",
		Hypotheses: []string{"U ∈ euclidean_topology(n)"},
		Conclusion: "compatible_chart(euclidean_open_manifold(n, U), (U, identity_map))",
	},
		func(a *Argument, n *Expr[Nat], U *Expr[Set[Fun[Nat, Real]]], open Fact) {
			inAtlas := a.Have(
				"the identity on U is the chart of its Euclidean atlas",
				"(U, identity_map) ∈ euclidean_open_manifold(n, U).atlas",
				Simp(Fwd(EuclideanOpenManifoldDef), Fwd(EuclideanAtlasDef)),
				BySets())
			a.Show(
				"a chart of the atlas of the smooth manifold U is compatible",
				By(open, inAtlas, EuclideanOpenManifold.At(n, U), SmoothManifoldAtlas, AtlasMemberCompatible))
		}),
})}

// EmptyManifold —the empty space with the empty atlas is a smooth manifold
// in every dimension: the topology {∅} is closed under intersections and
// unions, each of them ∅; it has no two points to separate, and the empty
// family is a countable base; the empty atlas covers its empty carrier, and
// the chart and transition clauses ask nothing of an empty atlas.
var EmptyManifold = emptyManifoldThm{family.Add(registry.ProofEntry{
	Name: "EmptyManifold",
	Key:  "prop_652a5b7907a19381",
	Build: family.Theorem(
		"∀n:num. smooth_manifold_on(mk_manifold(n, {∅⟨A:A⟩}, ∅⟨A:prod(set(A), A → num → real)⟩))",
		func(a *Argument, n *Expr[Nat]) {
			topology := a.Have(
				"{∅} is a topology: every intersection and every union of its members is ∅",
				"is_topology({∅⟨A:A⟩})",
				Simp(Fwd(topological_space.IsTopology)),
				BySets())
			hausdorff := a.Have(
				"it is Hausdorff, having no points to separate",
				"hausdorff({∅⟨A:A⟩})",
				Simp(Fwd(topological_space.HausdorffDef)),
				BySets())
			base := a.Have(
				"the empty family is a base of it, its one open set having no points",
				"topology_base({∅⟨A:A⟩}, ∅)",
				Simp(Fwd(topological_space.TopologyBaseDef)),
				BySets())
			secondCountable := a.Have(
				"so it is second countable, the empty family being countable",
				"second_countable_space({∅⟨A:A⟩})",
				By(
					base,
					cardinal.CountableEmpty.Inst[Set[A]](),
					countability.SecondCountableSpaceDef.At(a.TermAs[Set[Set[A]]]("{∅⟨A:A⟩}"))))
			atlas := a.Have(
				"the empty atlas is a smooth atlas of it, covering its empty "+
					"carrier, its chart and transition clauses asking nothing",
				"smooth_atlas⟨n⟩({∅⟨A:A⟩}, ∅⟨A:prod(set(A), A → num → real)⟩)",
				Simp(Fwd(AtlasDef)),
				BySets(topology))
			a.Show(
				"so the empty space with the empty atlas is a smooth manifold",
				Simp(Fwd(SmoothManifoldOn)),
				By(topology, hausdorff, secondCountable, atlas))
		}),
})}

// OpenSubspaceChart — a chart of the subspace on an open set U is a chart of
// the space whose domain lies in U, and conversely: the open sets of the
// subspace are the open sets inside U, and the subspace cut to a domain inside
// U is the space cut to it.
var OpenSubspaceChart = openSubspaceChartThm{family.Add(registry.ProofEntry{
	Name: "OpenSubspaceChart",
	Key:  "prop_e0b73af8ad37a0d5",
	Build: family.Theorem(Statement{
		Binders:    "∀n:num. ∀T:set(set(A)). ∀c:prod(set(A), A → num → real). ∀U:set(A).",
		Hypotheses: []string{"is_topology(T)", "U ∈ T"},
		Conclusion: "manifold_chart⟨n⟩(subtopology(T, U), c) ⇔ manifold_chart⟨n⟩(T, c) ∧ fst(c) ⊆ U",
	},
		func(
			a *Argument,
			n *Expr[Nat],
			T *Expr[Set[Set[A]]],
			c *Expr[Prod[Set[A], Fun2[A, Nat, Real]]],
			U *Expr[Set[A]],
			topology, uOpen Fact,
		) {
			domain := a.TermAs[Set[A]]("fst(c)")
			a.Iff()

			a.Forward(
				"a chart of the subspace has its domain open in T and inside U, and the same subspace topology",
				func(b *Argument, chart Fact) {
					properties := b.Unfolded(chart, ChartDef)
					domainOpen := b.Have(
						"its domain is open in the subspace on the open U, so open in T and inside U",
						"fst(c) ∈ T ∧ fst(c) ⊆ U",
						By(topology, uOpen, properties, topological_space.OpenInOpenSubtopology.At(T, U, domain)))
					trace := b.Have(
						"U meets the domain in the whole domain",
						"U ∩ fst(c) = fst(c)",
						BySets(domainOpen))
					b.Show(
						"the subspace on U cut to the domain is T cut to it, so the chart homeomorphism is one of T",
						By(
							topology,
							trace,
							domainOpen,
							properties,
							topological_space.SubtopologySubtopology.At(T, U, domain),
							ChartDef.At(n, T, c)))
				})

			a.Backward(
				"a chart of T inside the open U is a chart of the subspace on U",
				func(b *Argument, given Fact) {
					parts := b.Conjuncts(
						given,
						"c is a chart of T",
						"its domain lies in U")
					properties := b.Unfolded(parts[0], ChartDef)
					domainOpen := b.Have(
						"its domain is open in T and lies in U, so it is open in the subspace on U",
						"fst(c) ∈ subtopology(T, U)",
						By(uOpen, parts[1], properties, topological_space.OpenInOpenSubtopology.At(T, U, domain)))
					trace := b.Have(
						"U meets the domain in the whole domain",
						"U ∩ fst(c) = fst(c)",
						BySets(parts[1]))
					b.Show(
						"the subspace on U is a topology, and cut to the domain it is "+
							"T cut to it, so the chart homeomorphism is one of the subspace",
						By(
							topology,
							trace,
							domainOpen,
							properties,
							topological_space.SubtopologyTopology.At(T, U),
							topological_space.SubtopologySubtopology.At(T, U, domain),
							ChartDef.At(n, a.TermAs[Set[Set[A]]]("subtopology(T, U)"), c)))
				})
		}),
})}

// OpenSubmanifold — an open set of a smooth manifold, with the subspace
// topology and the compatible charts inside it, is a smooth manifold: the
// subspace is a Hausdorff, second countable topology; a compatible chart
// inside U is a chart of the subspace, the subspace cut to its domain being
// the space cut to it; a compatible chart around a point of U cut down to U
// stays compatible, so these charts cover U; and compatible charts have
// smooth transitions.
var OpenSubmanifold = openSubmanifoldThm{family.Add(registry.ProofEntry{
	Name: "OpenSubmanifold",
	Key:  "prop_d44c2301e5a7ed5a",
	Build: family.Theorem(Statement{
		Binders:    "∀M:smooth_manifold_on(A). ∀U:set(A).",
		Hypotheses: []string{"U ∈ M.topology"},
		Conclusion: "smooth_manifold_on(open_submanifold(M, U))",
		Abbrev: Abbrev{
			{Name: "atlas in U", Text: "{c:prod(set(A), A → num → real) | " +
				"    compatible_chart(M, c) ∧ fst(c) ⊆ U}"},
		},
	},
		func(a *Argument, manifold Fact, U *Expr[Set[A]], uOpen Fact) {
			M := a.TermAs[ManifoldOps[A]]("M")
			dim := a.TermAs[Nat]("M.dim")
			T := a.TermAs[Set[Set[A]]]("M.topology")
			subT := a.TermAs[Set[Set[A]]]("subtopology(M.topology, U)")
			topology := SmoothManifoldTopology.Read(manifold)
			atlas := SmoothManifoldAtlas.Read(manifold)
			subspace := a.Have(
				"the subspace on U is a topology",
				"is_topology(subtopology(M.topology, U))",
				By(topological_space.SubtopologyTopology.Read(topology)))
			hausdorff := a.Have(
				"it is Hausdorff",
				"hausdorff(subtopology(M.topology, U))",
				By(SmoothManifoldHausdorff.Read(manifold), topological_space.HausdorffSubtopology))
			secondCountable := a.Have(
				"and second countable",
				"second_countable_space(subtopology(M.topology, U))",
				By(SmoothManifoldSecondCountable.Read(manifold), countability.SecondCountableSubtopology))
			charts := a.Have(
				"a compatible chart inside U is a chart of the subspace",
				Statement{
					Binders:    "∀c:prod(set(A), A → num → real).",
					Hypotheses: []string{"compatible_chart(M, c)", "fst(c) ⊆ U"},
					Conclusion: "manifold_chart⟨M.dim⟩(subtopology(M.topology, U), c)",
				},
				a.ForEach(func(c *Expr[Prod[Set[A], Fun2[A, Nat, Real]]]) Action {
					return By(topology, uOpen, CompatibleChartIsChart.At(M, c), OpenSubspaceChart.At(dim, T, c, U))
				}))
			around := a.Have(
				"every point of U lies in the domain of a compatible chart inside U",
				"∀x:A. x ∈ U ⇒ ∃c:prod(set(A), A → num → real). compatible_chart(M, c) ∧ fst(c) ⊆ U ∧ x ∈ fst(c)",
				Derive(func(b *Argument) {
					x := b.FixAs[A]("x")
					inU := b.Assume()
					inSpace := b.Have(
						"x is a point of the space, U being open",
						"x ∈ ⋃M.topology",
						BySets(inU, uOpen))
					c, chartAround := b.ObtainAs[Prod[Set[A], Fun2[A, Nat, Real]]](
						"a compatible chart of M holds x",
						"∃c:prod(set(A), A → num → real). compatible_chart(M, c) ∧ x ∈ fst(c)",
						By(atlas, inSpace, CompatibleChartAround.At(M, x)),
						Named("c"))
					held := b.Conjuncts(
						chartAround,
						"c is compatible with M",
						"and its domain holds x")
					domain := b.TermAs[Set[A]]("fst(c)")
					cut := b.TermAs[Set[A]]("fst(c) ∩ U")
					cutOpen := b.Have(
						"the domain of c meets the open U in an open set",
						"fst(c) ∩ U ∈ M.topology",
						By(
							held[0],
							uOpen,
							CompatibleChartDomainOpen.At(M, c),
							topological_space.InterOpen.Read(topology).AsFact().At(domain, U)))
					restricted := b.Have(
						"c cut down to U is a compatible chart",
						"compatible_chart(M, «chart cut»(c, U))",
						By(atlas, held[0], cutOpen, CompatibleChartRestrict.At(M, c, cut), set_order.InterSubset))
					b.Take(b.TermAs[Prod[Set[A], Fun2[A, Nat, Real]]]("«chart cut»(c, U)"))
					b.Show(
						"its domain fst(c) ∩ U lies in U and holds x",
						Simp(Fwd(pairs.Fst)),
						BySets(restricted, inU, held[1]))
				}))
			carrier := a.Have(
				"U lies in the space, so it is the carrier of its subspace",
				"⋃subtopology(M.topology, U) = U",
				By(uOpen, topological_space.SubtopologySpaceOfOpen.At(T, U)))
			cover := a.Have(
				"so the domains of the compatible charts inside U cover the subspace",
				"⋃image(fst, «atlas in U») = ⋃subtopology(M.topology, U)",
				BySets(around, carrier))
			smoothAtlas := a.Have(
				"the compatible charts inside U form a smooth atlas of the "+
					"subspace, any two compatible charts having a smooth transition",
				"smooth_atlas⟨M.dim⟩(subtopology(M.topology, U), «atlas in U»)",
				By(
					subspace,
					charts,
					cover,
					atlas,
					At(CompatibleTransitionSmooth, M),
					AtlasDef.At(dim, subT, a.TermAs[Set[Prod[Set[A], Fun2[A, Nat, Real]]]]("«atlas in U»"))))
			a.Show(
				"so the open submanifold on U, its subspace with these charts, is a smooth manifold",
				By(
					subspace,
					hausdorff,
					secondCountable,
					smoothAtlas,
					SmoothManifoldOn.At(a.TermAs[ManifoldOps[A]]("open_submanifold(M, U)")),
					OpenSubmanifoldDef.At(M, U)))
		}),
})}

// OpenCompatibleChart — for an open U of a space with a smooth atlas, a chart
// is compatible with the open submanifold on U exactly when it is compatible
// with the space and its domain lies in U. One way, such a chart is a chart of
// the subspace, and its transitions with every compatible chart are smooth.
// The other way, it is a chart of the manifold inside U, and an atlas chart d
// is tested through d cut down to U, a chart of the submanifold: the
// transition to it is the transition to d on the same overlap, and the one
// from it agrees with the one from d on the same open overlap, both inverses
// of d returning the point.
var OpenCompatibleChart = openCompatibleChartThm{family.Add(registry.ProofEntry{
	Name: "OpenCompatibleChart",
	Key:  "prop_470d45e7b5adf2d5",
	Reading: "U must be open in M.topology: only then is a submanifold chart " +
		"domain also open in the original space. The formula uses exactly the same " +
		"chart pair and makes no choice of an extension of its coordinate function.",
	Build: family.Theorem(Statement{
		Binders:    "∀M:manifold_ops(A). ∀U:set(A). ∀c:prod(set(A), A → num → real).",
		Hypotheses: []string{"smooth_atlas⟨M.dim⟩(M.topology, M.atlas)", "U ∈ M.topology"},
		Conclusion: "compatible_chart(open_submanifold(M, U), c) ⇔ compatible_chart(M, c) ∧ fst(c) ⊆ U",
	},
		func(
			a *Argument,
			M *Expr[ManifoldOps[A]],
			U *Expr[Set[A]],
			c *Expr[Prod[Set[A], Fun2[A, Nat, Real]]],
			atlas, uOpen Fact,
		) {
			N := a.TermAs[ManifoldOps[A]]("open_submanifold(M, U)")
			dim := a.TermAs[Nat]("M.dim")
			T := a.TermAs[Set[Set[A]]]("M.topology")
			topology := a.Have(
				"the open sets of M form a topology, the smooth atlas's first clause",
				"is_topology(M.topology)",
				By(atlas, AtlasDef))
			a.Iff()

			a.Forward(
				"a chart compatible with the open submanifold is a chart of M "+
					"inside U, tested against each atlas chart of M through its cut to U",
				func(b *Argument, compatibleU Fact) {
					read := b.Conjuncts(
						b.Have(
							"compatibility with the open submanifold, read on its fields",
							"manifold_chart⟨M.dim⟩(subtopology(M.topology, U), c) ∧ "+
								"(∀e:prod(set(A), A → num → real). "+
								"    compatible_chart(M, e) ∧ fst(e) ⊆ U ⇒ "+
								"    vec_smooth_map_on⟨M.dim, M.dim⟩(«overlap»(c, e), «transition»(c, e)) ∧ "+
								"    vec_smooth_map_on⟨M.dim, M.dim⟩(«overlap»(e, c), «transition»(e, c)))",
							By(compatibleU, CompatibleChartDef.At(N, c), OpenSubmanifoldDef.At(M, U))),
						"c is a chart of the subspace on U",
						"with smooth transitions both ways with every compatible chart inside U")
					subspaceChart, insideTransitions := read[0], read[1]
					inM := b.Conjuncts(
						b.Have(
							"so c is a chart of M whose domain lies in U",
							"manifold_chart⟨M.dim⟩(M.topology, c) ∧ fst(c) ⊆ U",
							By(topology, uOpen, subspaceChart, OpenSubspaceChart.At(dim, T, c, U))),
						"c is a chart of M",
						"its domain lies in U")
					chartC, insideU := inM[0], inM[1]
					transitions := b.Have(
						"c has smooth transitions both ways with every chart of M.atlas",
						Statement{
							Binders:    "∀d:prod(set(A), A → num → real).",
							Hypotheses: []string{"d ∈ M.atlas"},
							Conclusion: "vec_smooth_map_on⟨M.dim, M.dim⟩(«overlap»(c, d), «transition»(c, d)) ∧ " +
								"vec_smooth_map_on⟨M.dim, M.dim⟩(«overlap»(d, c), «transition»(d, c))",
						},
						Derive(func(atD *Argument) {
							d := atD.FixAs[Prod[Set[A], Fun2[A, Nat, Real]]]("d")
							inAtlas := atD.Assume()
							domainD := atD.TermAs[Set[A]]("fst(d)")
							coordinatesD := atD.TermAs[Fun2[A, Nat, Real]]("snd(d)")
							cut := atD.TermAs[Set[A]]("fst(d) ∩ U")
							compatibleD := atD.Have(
								"d is compatible with M",
								"compatible_chart(M, d)",
								By(atlas, inAtlas, AtlasMemberCompatible.At(M, d)))
							chartD := atD.Have(
								"so it is a chart of M",
								"manifold_chart⟨M.dim⟩(M.topology, d)",
								By(compatibleD, CompatibleChartIsChart.At(M, d)))
							cutOpen := atD.Have(
								"its domain meets the open U in an open set",
								"fst(d) ∩ U ∈ M.topology",
								By(
									uOpen,
									compatibleD,
									CompatibleChartDomainOpen.At(M, d),
									topological_space.InterOpen.Read(topology).AsFact().At(domainD, U)))
							restricted := atD.Have(
								"d cut down to U is a compatible chart",
								"compatible_chart(M, «chart cut»(d, U))",
								By(atlas, compatibleD, cutOpen, CompatibleChartRestrict.At(M, d, cut), set_order.InterSubset))
							withCut := atD.Conjuncts(
								atD.Have(
									"it lies in U, so c has smooth transitions both ways with it",
									"vec_smooth_map_on⟨M.dim, M.dim⟩(«overlap»(c, «chart cut»(d, U)), "+
										"    «transition»(c, «chart cut»(d, U))) ∧ "+
										"vec_smooth_map_on⟨M.dim, M.dim⟩(«overlap»(«chart cut»(d, U), c), "+
										"    «transition»(«chart cut»(d, U), c))",
									By(
										insideTransitions.At(atD.TermAs[Prod[Set[A], Fun2[A, Nat, Real]]]("«chart cut»(d, U)")),
										restricted,
										pairs.Fst,
										set_order.InterSubset)),
								"to d cut down to U",
								"and from it")
							toCut, fromCut := withCut[0], withCut[1]
							sameCommonDomain := atD.Have(
								"the domain of c lies in U, so it meets d cut down to U where it meets d",
								"fst(c) ∩ (fst(d) ∩ U) = fst(c) ∩ fst(d)",
								BySets(insideU))
							toD := atD.Have(
								"the transition to d cut down to U is the transition to d, on the same overlap",
								"vec_smooth_map_on⟨M.dim, M.dim⟩(«overlap»(c, d), «transition»(c, d))",
								By(sameCommonDomain, toCut, pairs.Fst, pairs.Snd))
							sameCommonDomainBack := atD.Have(
								"and d cut down to U meets the domain of c where d does",
								"fst(d) ∩ U ∩ fst(c) = fst(d) ∩ fst(c)",
								BySets(insideU))
							fromCutOnOverlap := atD.Have(
								"so the transition from d cut down to U is smooth on the overlap of d with c",
								"vec_smooth_map_on⟨M.dim, M.dim⟩(«overlap»(d, c), «transition»(«chart cut»(d, U), c))",
								By(sameCommonDomainBack, fromCut, pairs.Fst, pairs.Snd))
							overlapOpen := atD.Have(
								"the overlap of d with c is Euclidean open",
								"«overlap»(d, c) ∈ euclidean_topology(M.dim)",
								By(chartD, chartC, ChartOverlapOpen.At(dim, T, d, c)))
							agree := atD.Have(
								"on the overlap of d with c, the transition from d cut down to U is the transition from d",
								Statement{
									Binders:    "∀y:(num → real).",
									Hypotheses: []string{"y ∈ «overlap»(d, c)"},
									Conclusion: "«transition»(«chart cut»(d, U), c)(y) = «transition»(d, c)(y)",
								},
								Derive(func(atY *Argument) {
									y := atY.FixAs[Fun[Nat, Real]]("y")
									inOverlap := atY.Assume()
									overlapInCut := atY.Have(
										"c lying in U, the overlap of d with c lies in fst(d) ∩ U",
										"fst(d) ∩ fst(c) ⊆ fst(d) ∩ U",
										BySets(insideU))
									inCutImage := atY.Have(
										"so y is the d-coordinates of a point of fst(d) ∩ U",
										"y ∈ image(snd(d), fst(d) ∩ U)",
										BySets(
											inOverlap,
											overlapInCut,
											set_image.ImageSubset.At(coordinatesD, atY.TermAs[Set[A]]("fst(d) ∩ fst(c)"), cut)))
									atY.Show(
										"d is injective on its domain, so its cut to U keeps its transition there",
										By(compatibleD, inCutImage, CompatibleChartInjective.At(M, d), CutTransition.At(d, c, U, y)))
								}))
							atD.Show(
								"so the transition from d, agreeing with that smooth one on the open overlap, is smooth",
								By(
									toD,
									agree,
									overlapOpen,
									fromCutOnOverlap,
									vec_smooth.VecSmoothMapCongruence.At(
										atD.TermAs[Set[Fun[Nat, Real]]]("«overlap»(d, c)"),
										atD.VecFunAt[Real](dim, dim, "«transition»(«chart cut»(d, U), c)"),
										atD.VecFunAt[Real](dim, dim, "«transition»(d, c)"))))
						}))
					b.Show(
						"so c is a chart of M with smooth transitions with its atlas, inside U",
						By(chartC, insideU, transitions, CompatibleChartDef.At(M, c)))
				})

			a.Backward(
				"a compatible chart of M inside U is a chart of the subspace "+
					"whose transitions with every compatible chart are smooth",
				func(b *Argument, given Fact) {
					parts := b.Conjuncts(
						given,
						"c is compatible with M",
						"its domain lies in U")
					compatibleC, insideU := parts[0], parts[1]
					subspaceChart := b.Have(
						"c is a chart of the subspace on U",
						"manifold_chart⟨M.dim⟩(subtopology(M.topology, U), c)",
						By(
							topology,
							uOpen,
							compatibleC,
							insideU,
							CompatibleChartDef.At(M, c),
							OpenSubspaceChart.At(dim, T, c, U)))
					transitions := b.Have(
						"its transitions with every chart compatible with M are smooth both ways",
						Statement{
							Binders:    "∀d:prod(set(A), A → num → real).",
							Hypotheses: []string{"compatible_chart(M, d)"},
							Conclusion: "vec_smooth_map_on⟨M.dim, M.dim⟩(«overlap»(c, d), «transition»(c, d)) ∧ " +
								"vec_smooth_map_on⟨M.dim, M.dim⟩(«overlap»(d, c), «transition»(d, c))",
						},
						Derive(func(atD *Argument) {
							d := atD.FixAs[Prod[Set[A], Fun2[A, Nat, Real]]]("d")
							compatibleD := atD.Assume()
							atD.Show(
								"the transitions between two compatible charts are smooth",
								By(
									atlas,
									compatibleC,
									compatibleD,
									CompatibleTransitionSmooth.At(M, c, d),
									CompatibleTransitionSmooth.At(M, d, c)))
						}))
					b.Show(
						"so c is compatible with the open submanifold, whose atlas is the compatible charts inside U",
						By(subspaceChart, transitions, CompatibleChartDef.At(N, c), OpenSubmanifoldDef.At(M, U)))
				})
		}),
})}

// WholeOpenSubmanifoldAtlas — the atlas of the open submanifold on the whole
// space is every compatible chart: a compatible chart has an open domain,
// which lies in the whole space.
var WholeOpenSubmanifoldAtlas = wholeOpenSubmanifoldAtlasThm{family.Add(registry.ProofEntry{
	Name: "WholeOpenSubmanifoldAtlas",
	Key:  "prop_b89951312bb80f98",
	Build: family.Theorem(
		"∀M:manifold_ops(A). open_submanifold(M, ⋃M.topology).atlas = «compatible atlas»(M)",
		func(a *Argument, M *Expr[ManifoldOps[A]]) {
			a.Show(
				"so it lies in the whole space",
				Simp(Fwd(OpenSubmanifoldDef), ManifoldOpsData.Parts),
				BySets(CompatibleChartDomainOpen))
		}),
})}

// NestedOpenSubmanifold — for an open V of a smooth manifold and any U ⊆ V,
// the open submanifold U of the open submanifold V is the open submanifold U
// of the manifold: the dimension is unchanged, the subspace U of the subspace
// V is the subspace U, and a chart is compatible with V and lies in U exactly
// when it is compatible with the manifold and lies in U.
var NestedOpenSubmanifold = nestedOpenSubmanifoldThm{family.Add(registry.ProofEntry{
	Name: "NestedOpenSubmanifold",
	Key:  "prop_aef562727a9d5ca9",
	Build: family.Theorem(Statement{
		Binders:    "∀M:smooth_manifold_on(A). ∀U V:set(A).",
		Hypotheses: []string{"V ∈ M.topology", "U ⊆ V"},
		Conclusion: "open_submanifold(open_submanifold(M, V), U) = open_submanifold(M, U)",
	},
		func(a *Argument, manifold Fact, U, V *Expr[Set[A]], vOpen, inside Fact) {
			M := a.TermAs[ManifoldOps[A]]("M")
			space := a.Have(
				"the subspace U of the subspace V is the subspace U",
				"subtopology(subtopology(M.topology, V), U) = subtopology(M.topology, U)",
				Simp(Fwd(topological_space.SubtopologySubtopology)),
				By(
					Normalized,
					a.Have(
						"V ∩ U is U",
						"V ∩ U = U",
						BySets(inside))))
			atlas := a.Have(
				"a chart compatible with V that lies in U is a chart compatible with the manifold that lies in U",
				"{c:prod(set(A), A → num → real) | compatible_chart(open_submanifold(M, V), c) ∧ fst(c) ⊆ U} = "+
					"{c:prod(set(A), A → num → real) | compatible_chart(M, c) ∧ fst(c) ⊆ U}",
				Simp(Fwd(set_basic.Extension)),
				Derive(func(b *Argument) {
					c := b.FixAs[Prod[Set[A], Fun2[A, Nat, Real]]]("c")
					compatible := b.Have(
						"compatibility with open_submanifold(M, V) is compatibility with M inside V",
						"compatible_chart(open_submanifold(M, V), c) ⇔ compatible_chart(M, c) ∧ fst(c) ⊆ V",
						By(SmoothManifoldAtlas.Read(manifold), vOpen, OpenCompatibleChart.At(M, V, c)))
					b.Show(
						"and U lies in V",
						By(Normalized, inside, compatible, set_order.SubsetTrans.At(b.TermAs[Set[A]]("fst(c)"), U, V)))
				}))
			a.Show(
				"all three fields of the two open submanifolds agree",
				Simp(Fwd(ManifoldOpsData.Ext)),
				By(space, atlas))
		}),
})}
