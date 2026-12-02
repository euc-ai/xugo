// euclidean_topology.go — ℝⁿ as a topological space: the open sets form
// a topology whose points are the n-vectors, a set is open when each of
// its points has a radius about it inside the set, the balls are open,
// and two distinct n-vectors lie in disjoint open sets. Each is the metric
// chapter's theorem read at the n-vectors and the distance; the balls and
// the separation read the distance's axioms, through the instance
// euclidean.EuclideanMetric. The radius reads in the norm spelling too,
// and so a real function on ℝⁿ is continuous at an n-vector exactly when
// it has the ε-δ property there. Three readings follow at the end: ℝⁿ is
// open in itself, an open set holds only n-vectors, and a constant map
// from ℝⁿ to the line is continuous.

package euclidean_topology

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/real/real_topology"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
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

// EuclideanSecondCountable — every finite-dimensional Euclidean space
// has a countable base, including the one-point space ℝ⁰.
var EuclideanSecondCountable = euclideanSecondCountableThm{family.Add(registry.ProofEntry{
	Name: "EuclideanSecondCountable",
	Key:  "prop_37d25f9341b1f93",
	Deps: []registry.EntryLike{
		BoxCompact,
		countability.CompactImpLindelof,
		countability.LindelofCountableCover,
		metric_space.MetricLindelofIffSecondCountable,
		euclidean.EuclideanMetric,
	},
	Build: family.Card("∀n:num. second_countable_space(euclidean_topology(n))",
		"The boxes [-k,k]ⁿ for natural k cover ℝⁿ by the Archimedean property. Each is compact "+
			"(BoxCompact), hence its subspace is Lindelöf (countability.CompactImpLindelof); "+
			"countability.LindelofCountableCover makes ℝⁿ Lindelöf, and "+
			"metric_space.MetricLindelofIffSecondCountable at euclidean.EuclideanMetric gives a "+
			"countable base. The zero-dimensional box is the singleton zero vector."),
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
