// euclidean_topology.go — ℝⁿ as a topological space: the open sets form
// a topology whose points are the n-vectors, a set is open when each of
// its points has a radius about it inside the set, the balls are open,
// and two distinct n-vectors lie in disjoint open sets. Each is the metric
// chapter's theorem read at the n-vectors and the distance; the balls and
// the separation read the distance's axioms, through the instance
// euclidean.EuclideanMetric. The points of the space Sⁿ, the subspace of
// ℝⁿ⁺¹ on the unit sphere, are the points of the sphere. The radius reads
// in the norm spelling too, and so a real function on ℝⁿ is continuous at
// an n-vector exactly when it has the ε-δ property there. Three readings
// follow: ℝⁿ is open in itself, an open set holds only n-vectors, and a
// constant map from ℝⁿ to the line is continuous; and a real function
// continuous on a subspace U of ℝⁿ, read through a continuous map from ℝᵐ
// carrying K into U, is continuous on K.

package euclidean_topology

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/real/real_topology"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinal"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/topology/compact"
	"github.com/euc-ai/xugo/library/proofs/topology/continuous"
	"github.com/euc-ai/xugo/library/proofs/topology/countability"
	"github.com/euc-ai/xugo/library/proofs/topology/metric_space"
	"github.com/euc-ai/xugo/library/proofs/topology/real_valued"
	"github.com/euc-ai/xugo/library/proofs/topology/topological_space"
	"github.com/euc-ai/xugo/library/proofs/vector/euclidean"
	"github.com/euc-ai/xugo/library/registry"
	"github.com/euc-ai/xugo/prover/proof"
)

// EuclideanTopology — the open sets of ℝⁿ form a topology: the metric
// topology of any distance does.
var EuclideanTopology = euclideanTopologyThm{family.Add(registry.ProofEntry{
	Name: "EuclideanTopology",
	Key:  "prop_2da2309986ca2889",
	Build: family.Theorem("∀n:num. is_topology(euclidean_topology(n))",
		func(a *Argument, n *Expr[Nat]) {
			a.Show(
				"the metric topology of any distance is a topology",
				Unfold(EuclideanTopologyDef),
				By(metric_space.MetricTopology))
		}),
})}

// EuclideanSpace — the points of ℝⁿ are the n-vectors: the space of a
// metric topology is its carrier.
var EuclideanSpace = euclideanSpaceThm{family.Add(registry.ProofEntry{
	Name: "EuclideanSpace",
	Key:  "prop_f6f6431aae914950",
	Build: family.Theorem("∀n:num. ⋃euclidean_topology(n) = {u:(num → real) | vec⟨n⟩(u)}",
		func(a *Argument, n *Expr[Nat]) {
			a.Show(
				"the space of a metric topology is its carrier",
				Unfold(EuclideanTopologyDef),
				By(metric_space.MetricTopologySpace))
		}),
})}

// SphereSpace — the points of the space Sⁿ are the points of the unit
// sphere: Sⁿ is the subspace of ℝⁿ⁺¹ on the sphere, and every point of the
// sphere is a point of ℝⁿ⁺¹.
var SphereSpace = sphereSpaceThm{family.Add(registry.ProofEntry{
	Name: "SphereSpace",
	Key:  "prop_6e3d02ac8ca71a41",
	Build: family.Theorem("∀n:num. ⋃euclidean_sphere_topology(n) = euclidean_sphere(n)",
		func(a *Argument, n *Expr[Nat]) {
			vectors := a.Have(
				"every point of the sphere is an (n + 1)-vector, a point of ℝⁿ⁺¹",
				"euclidean_sphere(n) ⊆ ⋃euclidean_topology(n + 1)",
				BySets(EuclideanSphereDef.At(n), EuclideanSpace.At(a.TermAs[Nat]("n + 1"))))
			a.Show(
				"so Sⁿ, the subspace of ℝⁿ⁺¹ on the sphere, has the sphere for its points",
				Unfold(EuclideanSphereTopologyDef),
				By(
					topological_space.SubtopologySpaceOfSubset.At(
						a.TermAs[Set[Set[Fun[Nat, Real]]]]("euclidean_topology(n + 1)"),
						a.TermAs[Set[Fun[Nat, Real]]]("euclidean_sphere(n)")),
					vectors))
		}),
})}

// EuclideanSecondCountable — every finite-dimensional Euclidean space
// has a countable base, including ℝ⁰. Its compact exhaustion is a
// countable cover by Lindelöf subspaces, so the metric space is Lindelöf.
var EuclideanSecondCountable = euclideanSecondCountableThm{family.Add(registry.ProofEntry{
	Name: "EuclideanSecondCountable",
	Key:  "prop_37d25f9341b1f93",
	Build: family.Theorem(Statement{
		Binders:    "∀n:num.",
		Conclusion: "second_countable_space(euclidean_topology(n))",
		Abbrev: Abbrev{
			{Name: "vectors", Text: "{u:(num → real) | vec⟨n⟩(u)}"},
			{Name: "space", Text: "⋃euclidean_topology(n)"},
			{Name: "subspace", Text: "subtopology(euclidean_topology(n), s)"},
		},
	},
		func(a *Argument, n *Expr[Nat]) {
			vectors := a.TermAs[Set[Fun[Nat, Real]]]("«vectors»")
			K, exhaustion := a.ObtainAs[Fun[Nat, Set[Fun[Nat, Real]]]](
				"the open whole space has a compact exhaustion K",
				"∃K:(num → set(num → real)). "+
					"    (∀j:num. "+
					"        compact_in(euclidean_topology(n), K(j)) ∧ "+
					"        K(j) ⊆ «vectors» ∧ "+
					"        K(j) ⊆ interior(euclidean_topology(n), K(j + 1))) ∧ "+
					"    (∀x:(num → real). x ∈ «vectors» ⇒ ∃j:num. x ∈ K(j))",
				By(EuclideanSpaceOpen.At(n), CompactExhaustion.At(n, vectors)))
			parts := a.Conjuncts(
				exhaustion,
				"each K(j) is compact and lies in the space",
				"every point of the space belongs to some K(j)")
			compactPieces, exhausts := parts[0], parts[1]
			covers := a.Have(
				"the family of all K(j) covers the space",
				"«space» ⊆ ⋃image(K, 𝕌⟨A:num⟩)",
				Simp(Fwd(EuclideanSpace)),
				BySets(exhausts))

			T := a.TermAs[Set[Set[Fun[Nat, Real]]]]("euclidean_topology(n)")
			lindelofPieces := a.Have(
				"every member of the exhaustion is a Lindelöf subspace",
				Statement{
					Binders:    "∀s:set(num → real).",
					Hypotheses: []string{"s ∈ image(K, 𝕌⟨A:num⟩)"},
					Conclusion: "s ⊆ «space» ∧ lindelof_space(subtopology(euclidean_topology(n), s))",
				},
				Derive(func(b *Argument) {
					s := b.FixAs[Set[Fun[Nat, Real]]]("s")
					member := b.Assume()
					j, indexed := b.ObtainAs[Nat](
						"s is some K(j)",
						"∃j:num. s = K(j)",
						BySets(member))
					compactS := b.Have(
						"s is compact and lies in the space, as K(j) does",
						"s ⊆ «space» ∧ compact_in(euclidean_topology(n), s)",
						Simp(Fwd(EuclideanSpace)),
						indexed.Rw(),
						By(compactPieces.At(j)))
					b.Show(
						"s is compact in its own subspace, whose points are s "+
							"as s lies in the space, so that subspace is Lindelöf",
						By(
							Normalized,
							topological_space.SubtopologySpaceOfSubset.At(T, s),
							compactS,
							compact.CompactInOwnSubtopology.At(T, s),
							countability.CompactImpLindelof.At(b.TermAs[Set[Set[Fun[Nat, Real]]]]("«subspace»"))))
				}))

			naturals := a.TermAs[Set[Nat]]("𝕌")
			familyOfPieces := a.TermAs[Set[Set[Fun[Nat, Real]]]]("image(K, 𝕌⟨A:num⟩)")
			lindelof := a.Have(
				"the space is Lindelöf because the Lindelöf pieces are indexed by the naturals and cover it",
				"lindelof_space(euclidean_topology(n))",
				By(
					covers,
					lindelofPieces,
					cardinal.NumCountable,
					cardinal.CountableImage.At(K, naturals),
					countability.LindelofCountableCover.At(T, familyOfPieces)))
			metric := a.Have(
				"the Euclidean distance is a metric on the n-vectors",
				"metric_space(«vectors», vec_dist⟨n⟩)",
				By(euclidean.EuclideanMetric.At(n)))
			a.Show(
				"the Euclidean metric topology is Lindelöf and therefore has a countable base",
				Simp(Fwd(EuclideanTopologyDef)),
				By(
					metric_space.MetricLindelofIffSecondCountable.Read(metric),
					lindelof,
					EuclideanTopologyDef.At(n)))
		}),
})}

// OpenIff — a set of n-vectors is open exactly when each of its points
// has a radius about it inside the set: the metric chapter's reading of
// openness, with the ball about x written as the n-vectors within r of
// it.
var OpenIff = openIffThm{family.Add(registry.ProofEntry{
	Name: "OpenIff",
	Key:  "prop_5f1b957bec807428",
	Build: family.Theorem("∀n:num. ∀u:set(num → real). "+
		"    u ∈ euclidean_topology(n) ⇔ "+
		"    (∀x:(num → real). x ∈ u ⇒ vec⟨n⟩(x)) ∧ "+
		"    (∀x:(num → real). "+
		"        x ∈ u ⇒ ∃r:real. &0 < r ∧ ∀y:(num → real). vec⟨n⟩(y) ∧ dist⟨n⟩(x, y) < r ⇒ y ∈ u)",
		func(a *Argument, n *Expr[Nat], u *Expr[Set[Fun[Nat, Real]]]) {
			a.Show(
				"openness in the metric topology, the ball unfolded",
				Unfold(EuclideanTopologyDef),
				Simp(Fwd(metric_space.OpenIff.Inst[Fun[Nat, Real]]())),
				Unfold(metric_space.BallDef),
				BySets())
		}),
})}

// OpenIffNorm — OpenIff in the chapter's norm spelling: a set of n-vectors
// is open exactly when each of its points x has a radius r with every
// n-vector y of ‖y − x‖_n < r inside the set, the distance from x to y
// being the norm of y − x.
var OpenIffNorm = openIffNormThm{family.Add(registry.ProofEntry{
	Name: "OpenIffNorm",
	Key:  "prop_16341fbb669c80a0",
	Build: family.Theorem("∀n:num. ∀u:set(num → real). "+
		"    u ∈ euclidean_topology(n) ⇔ "+
		"    (∀x:(num → real). x ∈ u ⇒ vec⟨n⟩(x)) ∧ "+
		"    (∀x:(num → real). "+
		"        x ∈ u ⇒ ∃r:real. &0 < r ∧ ∀y:(num → real). vec⟨n⟩(y) ∧ ‖y - x‖_n < r ⇒ y ∈ u)",
		func(a *Argument, n *Expr[Nat], u *Expr[Set[Fun[Nat, Real]]]) {
			symmetric := a.Have(
				"the distance from x to y is the norm of y − x",
				"∀x y:(num → real). dist⟨n⟩(x, y) = ‖y - x‖_n",
				By(euclidean.DistSym, euclidean.VecDistDef))
			a.Show(
				"so openness by radii reads the same in either spelling",
				By(symmetric, OpenIff))
		}),
})}

// BallOpen — the n-vectors within r of an n-vector c form an open set:
// the metric chapter's BallOpen at the instance.
var BallOpen = ballOpenThm{family.Add(registry.ProofEntry{
	Name: "BallOpen",
	Key:  "prop_2f44f2e753cef342",
	Build: family.Theorem(Statement{
		Binders: "∀n:num. ∀c:(num → real). ∀r:real.",
		Hypotheses: []string{
			"vec⟨n⟩(c)",
		},
		Conclusion: "{y:num → real | vec⟨n⟩(y) ∧ dist⟨n⟩(c, y) < r} ∈ euclidean_topology(n)",
	},
		func(a *Argument, n *Expr[Nat], c *Expr[Fun[Nat, Real]], r *Expr[Real], centre Fact) {
			// Open in ℝⁿ is open in the metric topology of the n-vectors.
			a.Do(Unfold(EuclideanTopologyDef))
			ball := a.Have(
				"the set is the ball of the metric about c",
				"{y:(num → real) | vec⟨n⟩(y) ∧ dist⟨n⟩(c, y) < r} = "+
					"ball({u:(num → real) | vec⟨n⟩(u)}, vec_dist⟨n⟩, c, r)",
				Unfold(metric_space.BallDef),
				BySets())
			a.Do(ball.Rw())
			inCarrier := a.Have(
				"c, an n-vector, is a point of the carrier",
				"c ∈ {u:(num → real) | vec⟨n⟩(u)}",
				BySets(centre))
			a.Show(
				"and a ball about a point of the carrier is open, the n-vectors being a metric space",
				By(metric_space.BallOpen, euclidean.EuclideanMetric.At(n), inCarrier))
		}),
})}

// ContinuousAtEpsilonDelta — a real function on ℝⁿ is continuous at an
// n-vector x exactly when every ε > 0 has a δ > 0 with f within ε of f(x)
// at every n-vector within δ of x. Continuity at x is that for every ε > 0
// some open set about x is carried within ε of f(x)
// (real_valued.ContinuousAtRealIff): forward, such an open set holds a
// ball about x (OpenIffNorm); backward, the ball of radius δ about x is
// one (BallOpen).
var ContinuousAtEpsilonDelta = continuousAtEpsilonDeltaThm{family.Add(registry.ProofEntry{
	Name: "ContinuousAtEpsilonDelta",
	Key:  "prop_b40e9906ab1b001c",
	Build: family.Theorem(Statement{
		Binders: "∀n:num. ∀f:((num → real) → real). ∀x:(num → real).",
		Hypotheses: []string{
			"vec⟨n⟩(x)",
		},
		Conclusion: "continuous_map_at(euclidean_topology(n), real_topology, f, x) ⇔ " +
			"∀ε:real. " +
			"    &0 < ε ⇒ ∃δ:real. &0 < δ ∧ ∀y:(num → real). vec⟨n⟩(y) ∧ ‖y - x‖_n < δ ⇒ |f(y) - f(x)| < ε",
	}, func(
		a *Argument,
		n *Expr[Nat],
		f *Arrow[Fun[Nat, Real], Real],
		x *Vec[Real, DimN],
		vector Fact,
	) {
		type point = Fun[Nat, Real]
		a.Iff()
		a.Forward(
			"an open set about x carried within ε of f(x) holds a ball about x",
			func(b *Argument, continuity Fact) {
				near := b.Conjuncts(
					b.Simplified(continuity, Fwd(real_valued.ContinuousAtRealIff)),
					"x is a point of ℝⁿ",
					"for every ε > 0 some open set about x is carried within ε of f(x)")
				ε := b.FixAs[Real]("ε")
				positive := b.Assume()
				_, open := b.ObtainAs[Set[point]](
					"some open u about x is carried within ε of f(x)",
					"∃u:set(num → real). "+
						"    u ∈ euclidean_topology(n) ∧ x ∈ u ∧ ∀y:(num → real). y ∈ u ⇒ |f(y) - f(x)| < ε",
					By(near[1].At(ε), positive))
				inU := b.Conjuncts(
					open,
					"u is open",
					"x lies in u",
					"on u, f is within ε of f(x)")
				δ, ball := b.ObtainAs[Real](
					"u holds a ball about x",
					"∃δ:real. &0 < δ ∧ ∀y:(num → real). vec⟨n⟩(y) ∧ ‖y - x‖_n < δ ⇒ y ∈ u",
					By(inU[0], inU[1], OpenIffNorm))
				radius := b.Conjuncts(
					ball,
					"δ is positive",
					"the ball of radius δ about x lies in u")
				b.Take(δ)
				b.Show(
					"so on that ball f is within ε of f(x)",
					By(radius[0], radius[1], inU[2]))
			})
		a.Backward(
			"the ball of radius δ about x is an open set about x carried within ε of f(x)",
			func(b *Argument, epsilonDelta Fact) {
				within := b.Have(
					"for every ε > 0 some open set about x is carried within ε of f(x)",
					Statement{
						Binders: "∀ε:real.",
						Hypotheses: []string{
							"&0 < ε",
						},
						Conclusion: "∃u:set(num → real). " +
							"    u ∈ euclidean_topology(n) ∧ x ∈ u ∧ ∀y:(num → real). y ∈ u ⇒ |f(y) - f(x)| < ε",
					},
					Derive(func(c *Argument) {
						ε := c.FixAs[Real]("ε")
						positive := c.Assume()
						δ, keeps := c.ObtainAs[Real](
							"some δ > 0 keeps f within ε of f(x) at the n-vectors within δ of x",
							"∃δ:real. &0 < δ ∧ ∀y:(num → real). vec⟨n⟩(y) ∧ ‖y - x‖_n < δ ⇒ |f(y) - f(x)| < ε",
							By(epsilonDelta.At(ε), positive))
						radius := c.Conjuncts(
							keeps,
							"δ is positive",
							"f is within ε of f(x) at the n-vectors within δ of x")
						c.Take(c.TermAs[Set[point]]("{y:(num → real) | vec⟨n⟩(y) ∧ dist⟨n⟩(x, y) < δ}"))
						c.Show(
							"the ball of radius δ about x is open and holds x, as "+
								"‖x − x‖ = 0, and the distance from x to y is ‖y − x‖",
							By(
								radius[0],
								radius[1],
								BallOpen.At(proof.Inhabit(x, vector), δ),
								euclidean.NormSubRefl.At(n, x),
								euclidean.DistSym,
								euclidean.VecDistDef))
					}))
				inSpace := b.Have(
					"x, an n-vector, is a point of ℝⁿ",
					"x ∈ ⋃euclidean_topology(n)",
					BySets(vector, EuclideanSpace.At(n)))
				b.Show(
					"which is continuity at x",
					By(inSpace, within, real_valued.ContinuousAtRealIff))
			})
	}),
})}

// EuclideanHausdorff — two distinct n-vectors lie in disjoint open sets:
// the open sets of a metric space separate points, and the n-vectors
// are one.
var EuclideanHausdorff = euclideanHausdorffThm{family.Add(registry.ProofEntry{
	Name: "EuclideanHausdorff",
	Key:  "prop_916e5b84db97d056",
	Build: family.Theorem("∀n:num. hausdorff(euclidean_topology(n))",
		func(a *Argument, n *Expr[Nat]) {
			a.Show(
				"the metric topology of a metric space is Hausdorff",
				Unfold(EuclideanTopologyDef),
				By(metric_space.MetricHausdorff, euclidean.EuclideanMetric.At(n)))
		}),
})}

// EuclideanSpaceOpen — ℝⁿ is open in itself: the space of a topology is
// one of its open sets, and the space of ℝⁿ is the n-vectors.
var EuclideanSpaceOpen = euclideanSpaceOpenThm{family.Add(registry.ProofEntry{
	Name: "EuclideanSpaceOpen",
	Key:  "prop_be1d4b276f89f624",
	Build: family.Theorem("∀n:num. {u:num → real | vec⟨n⟩(u)} ∈ euclidean_topology(n)",
		func(a *Argument, n *Expr[Nat]) {
			a.Show(
				"the space of a topology is open in it, and the space of ℝⁿ is the n-vectors",
				By(topological_space.SpaceOpen, EuclideanTopology, EuclideanSpace))
		}),
})}

// OpenSubsetSpace — an open set of ℝⁿ holds only n-vectors: openness,
// read by OpenIff, asks first that every point of the set be one.
var OpenSubsetSpace = openSubsetSpaceThm{family.Add(registry.ProofEntry{
	Name: "OpenSubsetSpace",
	Key:  "prop_e9a8eb9cbc308cba",
	Build: family.Theorem(Statement{
		Binders: "∀n:num. ∀u:set(num → real).",
		Hypotheses: []string{
			"u ∈ euclidean_topology(n)",
		},
		Conclusion: "u ⊆ {x:(num → real) | vec⟨n⟩(x)}",
	},
		func(a *Argument, n *Expr[Nat], u *Expr[Set[Fun[Nat, Real]]], open Fact) {
			a.Show(
				"every point of an open set of ℝⁿ is an n-vector",
				By(open, OpenIff.At(n, u), set_basic.SubsetDef))
		}),
})}

// ConstantContinuous — a constant map from ℝⁿ to the line is continuous:
// a constant map from a space is continuous into any space holding its
// value, and every real is a point of the line.
var ConstantContinuous = constantContinuousThm{family.Add(registry.ProofEntry{
	Name: "ConstantContinuous",
	Key:  "prop_d995448c134a784b",
	Build: family.Theorem("∀n:num. ∀c:real. "+
		"    continuous_map(euclidean_topology(n), real_topology, λx:(num → real). c)",
		func(a *Argument, n *Expr[Nat], c *Expr[Real]) {
			a.Show(
				"ℝⁿ is a space and c a point of the line, so the constant map at c is continuous",
				By(
					Normalized,
					EuclideanTopology.At(n),
					continuous.Constant,
					real_topology.RealSpace,
					set_basic.InUniv))
		}),
})}

// ContinuousThroughMap — a function continuous on U ⊆ ℝⁿ, read through a
// continuous map from ℝᵐ that carries K into U, is continuous on K: the map
// restricts to a continuous map from K into U, and the composite of
// continuous maps is continuous.
var ContinuousThroughMap = continuousThroughMapThm{family.Add(registry.ProofEntry{
	Name: "ContinuousThroughMap",
	Key:  "prop_b99c8a3933564f14",
	Build: family.Theorem(Statement{
		Binders: "∀m n:num. " +
			"∀K U:set(num → real). " +
			"∀P:((num → real) → num → real). " +
			"∀f:((num → real) → real).",
		Hypotheses: []string{
			"continuous_map(euclidean_topology(m), euclidean_topology(n), P)",
			"∀x:(num → real). x ∈ K ⇒ P(x) ∈ U",
			"continuous_map(subtopology(euclidean_topology(n), U), real_topology, f)",
		},
		Conclusion: "continuous_map(subtopology(euclidean_topology(m), K), " +
			"    real_topology, " +
			"    λx:(num → real). f(P(x)))",
	}, func(
		a *Argument,
		m, n *Expr[Nat],
		K, U *Expr[Set[Fun[Nat, Real]]],
		P *Arrow[Fun[Nat, Real], Fun[Nat, Real]],
		f *Arrow[Fun[Nat, Real], Real],
		mapContinuous, into, continuity Fact,
	) {
		type point = Fun[Nat, Real]
		space := a.TermAs[Set[Set[point]]]("euclidean_topology(m)")
		target := a.TermAs[Set[Set[point]]]("euclidean_topology(n)")
		restricted := a.Have(
			"P restricts to a continuous map from K into U",
			"continuous_map(subtopology(euclidean_topology(m), K), subtopology(euclidean_topology(n), U), P)",
			BySets(
				into,
				mapContinuous,
				continuous.FromSubtopology.At(space, target, P, K),
				continuous.IntoSubtopology.At(
					a.TermAs[Set[Set[point]]]("subtopology(euclidean_topology(m), K)"), target, P, U),
				topological_space.SubtopologySpace.At(space, K)))
		a.Show(
			"f after P is continuous, as a composite of continuous maps",
			By(
				Normalized,
				restricted,
				continuity,
				continuous.Compose.Read(restricted).At(a.TermAs[Set[Set[Real]]]("real_topology"), f),
				functions.ComposeApply.At(f, P)))
	}),
})}
