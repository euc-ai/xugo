// metrizable.go — metrizable spaces: a topology that is the topology of
// some distance. One is a Hausdorff topology. A subspace of one is one,
// the product of two is one, a discrete space is one, and so is a space
// homeomorphic to one.

package metric_space

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/topology/continuous"
	"github.com/euc-ai/xugo/library/proofs/topology/topological_space"
	"github.com/euc-ai/xugo/library/registry"
)

// ---------------------------------------------------------------------------
// Metrizable spaces
// ---------------------------------------------------------------------------

// MetrizableTopology — a metrizable space is a topology: it is the
// topology of a distance, and the open sets of a metric space are one.
var MetrizableTopology = metrizableTopologyThm{family.Add(registry.ProofEntry{
	Name: "MetrizableTopology",
	Key:  "prop_7f940fd0ab056973",
	Build: family.Theorem(Statement{
		Binders:    "∀T:set(set(A)).",
		Hypotheses: []string{"metrizable_space(T)"},
		Conclusion: "is_topology(T)",
	}, func(a *Argument, T *Expr[Set[Set[A]]], metrizable Fact) {
		_, _, metric := a.Unpack2(a.Unfolded(metrizable, MetrizableSpaceDef), "M", "d")
		a.Show(
			"T is the topology of a distance d on M",
			By(metric, MetricTopology))
	}),
})}

// MetrizableHausdorff — a metrizable space is Hausdorff: the open sets of
// a metric space separate points.
var MetrizableHausdorff = metrizableHausdorffThm{family.Add(registry.ProofEntry{
	Name: "MetrizableHausdorff",
	Key:  "prop_5ba758cbccc1cd57",
	Build: family.Theorem(Statement{
		Binders:    "∀T:set(set(A)).",
		Hypotheses: []string{"metrizable_space(T)"},
		Conclusion: "hausdorff(T)",
	}, func(a *Argument, T *Expr[Set[Set[A]]], metrizable Fact) {
		_, _, metric := a.Unpack2(a.Unfolded(metrizable, MetrizableSpaceDef), "M", "d")
		a.Show(
			"T is the topology of a distance d on M, whose open sets separate points",
			By(Normalized, metric, MetricHausdorff))
	}),
})}

// MetrizableSubtopology — a subspace of a metrizable space is
// metrizable. With T the topology of a distance d on M, cutting to s is
// cutting to M ∩ s, the part of s in the space of T; there the subspace
// topology is the topology of d on M ∩ s, itself a metric space.
var MetrizableSubtopology = metrizableSubtopologyThm{family.Add(registry.ProofEntry{
	Name: "MetrizableSubtopology",
	Key:  "prop_3abcdee1914f2a09",
	Build: family.Theorem(Statement{
		Binders: "∀T:set(set(A)). ∀s:set(A).",
		Hypotheses: []string{
			"metrizable_space(T)",
		},
		Conclusion: "metrizable_space(subtopology(T, s))",
	},
		func(a *Argument, T *Expr[Set[Set[A]]], s *Expr[Set[A]], metrizable Fact) {
			M, d, given := a.Unpack2As[Set[A], Fun2[A, A, Real]](
				a.Unfolded(metrizable, MetrizableSpaceDef), "M", "d")
			parts := a.Conjuncts(
				given,
				"d is a distance on M",
				"T is its topology")
			cut := a.Have(
				"cutting to s is cutting to the part of s in M, the space of T",
				"subtopology(T, s) = subtopology(T, M ∩ s)",
				By(
					Normalized,
					parts[1],
					topological_space.SubtopologySelf.At(T),
					topological_space.SubtopologySubtopology.At(T, a.TermAs[Set[A]]("⋃T"), s),
					MetricTopologySpace.At(M, d)))
			trace := a.TermAs[Set[A]]("M ∩ s")
			a.Do(Simp(Fwd(MetrizableSpaceDef)))
			a.Take(trace)
			a.Take(d)
			a.Do(SplitConj(
				Case(
					"d is a distance on M ∩ s, a part of M",
					BySets(SubMetricSpace.Read(parts[0]).At(trace))),
				Case(
					"and its topology there is the subspace topology",
					BySets(parts[1], cut, MetricTopologySubspace.Read(parts[0]).At(trace))),
			))
		}),
})}

// MetrizableProduct — the product of two metrizable spaces is
// metrizable: with T the topology of d on M and S that of e on N, the
// larger of the two distances is a distance on the product of M and N
// whose topology is the product topology.
var MetrizableProduct = metrizableProductThm{family.Add(registry.ProofEntry{
	Name: "MetrizableProduct",
	Key:  "prop_746379736352538a",
	Build: family.Theorem(Statement{
		Binders: "∀T:set(set(A)). ∀S:set(set(B)).",
		Hypotheses: []string{
			"metrizable_space(T)",
			"metrizable_space(S)",
		},
		Conclusion: "metrizable_space(product_topology(T, S))",
	},
		func(a *Argument, T *Expr[Set[Set[A]]], S *Expr[Set[Set[B]]], metrizableT, metrizableS Fact) {
			M, d, onT := a.Unpack2As[Set[A], Fun2[A, A, Real]](
				a.Unfolded(metrizableT, MetrizableSpaceDef), "M", "d")
			N, e, onS := a.Unpack2As[Set[B], Fun2[B, B, Real]](
				a.Unfolded(metrizableS, MetrizableSpaceDef), "N", "e")
			tParts := a.Conjuncts(
				onT,
				"d is a distance on M",
				"T is its topology")
			sParts := a.Conjuncts(
				onS,
				"e is a distance on N",
				"S is its topology")
			a.Do(Simp(Fwd(MetrizableSpaceDef)))
			a.Take(a.TermAs[Set[Prod[A, B]]]("set_cross(M, N)"))
			a.Take(a.TermAs[Fun2[Prod[A, B], Prod[A, B], Real]]("product_metric(d, e)"))
			a.Do(SplitConj(
				Case(
					"the larger of the two distances is a distance on the product",
					By(ProductMetric.At(M, d, N, e), tParts[0], sParts[0])),
				Case(
					"whose topology is the product of the two, which are T and S",
					By(Normalized, ProductMetricTopology.At(M, d, N, e), tParts[0], sParts[0], tParts[1], sParts[1])),
			))
		}),
})}

// DiscreteMetrizable — a discrete space is metrizable, by the distance δ
// on X that is 0 between a point and itself and 1 between two others. Its
// axioms hold case by case on which of the points coincide. A point within
// 1 of y is y itself, so the ball of radius 1 about a point of a subset t
// of X lies in t: every subset of X is open, and an open set lies in X.
var DiscreteMetrizable = discreteMetrizableThm{family.Add(registry.ProofEntry{
	Name: "DiscreteMetrizable",
	Key:  "prop_5c8124a689a5739b",
	Build: family.Theorem("∀X:set(A). metrizable_space({t:set(A) | t ⊆ X})",
		func(a *Argument, X *Expr[Set[A]]) {
			delta, isDelta := a.LetAs[Fun2[A, A, Real]]("δ", "λx:A. λy:A. COND(x = y, &0, &1)")
			pointwise := a.Have(
				"δ is 0 between a point and itself and 1 between two others",
				"∀x y:A. δ(x, y) = COND(x = y, &0, &1)",
				By(Normalized, isDelta))
			near := a.Have(
				"a point within 1 of x is x itself",
				"∀x y:A. δ(x, y) < &1 ⇒ x = y",
				Derive(func(b *Argument) {
					x := b.FixAs[A]("x")
					y := b.FixAs[A]("y")
					within := b.Assume()
					apart := b.SupposeNot()
					b.Show(
						"two distinct points are 1 apart",
						ByArith(apart, pointwise.At(x, y), within))
				}))
			a.Do(Simp(Fwd(MetrizableSpaceDef)))
			a.Take(X)
			a.Take(delta)
			a.Do(SplitConj(
				Case(
					"δ is a distance on X, each axiom holding whichever of its points coincide",
					Simp(Fwd(MetricSpace)),
					SplitConjAll(
						Case(
							"δ vanishes exactly between a point and itself",
							Derive(func(b *Argument) {
								b.FixAs[A]("x")
								b.FixAs[A]("y")
								b.Assume()
								b.Show(
									"1 is not 0",
									Simp(Fwd(pointwise)),
									CondRewrite(),
									ByArith())
							})),
						Case(
							"δ is symmetric, x being y exactly when y is x",
							Derive(func(b *Argument) {
								b.FixAs[A]("x")
								b.FixAs[A]("y")
								b.Assume()
								b.Show(
									"both sides are 0 or both are 1",
									Simp(Fwd(pointwise)),
									CondRewrite(),
									ByArith())
							})),
						Case(
							"δ obeys the triangle inequality: when x and z differ, y differs from one of them",
							Derive(func(b *Argument) {
								b.FixAs[A]("x")
								b.FixAs[A]("y")
								b.FixAs[A]("z")
								b.Assume()
								b.Show(
									"so the detour is at least 1 whenever the direct way is",
									Simp(Fwd(pointwise)),
									CondRewrite(),
									ByArith())
							})),
					)),
				Case(
					"the open sets of δ are the subsets of X",
					Simp(Fwd(set_basic.Extension.Inst[Set[A]]()), Fwd(OpenIff)),
					Derive(func(b *Argument) {
						b.FixAs[Set[A]]("t")
						b.Iff()
						b.Forward(
							"a subset t of X holds the ball of radius 1 about each of its points, that point alone",
							func(c *Argument, subset Fact) {
								c.Do(SplitConj(
									Case(
										"t lies in X",
										By(subset)),
									Case(
										"the ball of radius 1 about a point y of t lies in t",
										Derive(func(e *Argument) {
											e.FixAs[A]("y")
											inT := e.Assume()
											e.Take(e.TermAs[Real]("&1"))
											e.Do(SplitConj(
												Case(
													"the radius is positive",
													ByArith()),
												Case(
													"and a point of the ball is y itself, a point of t",
													Unfold(BallDef),
													BySets(near, inT)),
											))
										})),
								))
							})
						b.Backward(
							"an open set of δ lies in X",
							func(c *Argument, open Fact) {
								c.Show(
									"so it is a subset of X",
									By(open))
							})
					})),
			))
		}),
})}

// HomeomorphicMetrizable — a space homeomorphic to a metrizable space is
// metrizable. With S the topology of a distance d on M and g the inverse
// of f, the distance ρ of two points of T is d between their images: a
// distance, since f is one-to-one on the points of T. f keeps every
// distance, so f and g are continuous between the topology of ρ and S;
// and a topology on the points of T is fixed by one such pair of inverse
// continuous maps to S, so T is the topology of ρ.
var HomeomorphicMetrizable = homeomorphicMetrizableThm{family.Add(registry.ProofEntry{
	Name: "HomeomorphicMetrizable",
	Key:  "prop_e5e87cb775b4b6cd",
	Reading: "T is not assumed to be a topology: homeomorphic_map asks only that f " +
		"and an inverse g be continuous and undo each other on the points ⋃T and ⋃S, " +
		"and T is a topology because it is the topology of a distance. The types A and " +
		"B may hold points outside the two spaces, and nothing is asked of f there.",
	Build: family.Sections(Statement{
		Binders: "∀T:set(set(A)). ∀S:set(set(B)). ∀f:(A → B).",
		Hypotheses: []string{
			"homeomorphic_map(T, S, f)",
			"metrizable_space(S)",
		},
		Conclusion: "metrizable_space(T)",
	}, func(ctx *Script, headline string) *GoalStackNode {
		determined := topologyFixedByInverses(ctx)
		return ctx.Theorem(headline, func(
			a *Argument,
			T *Expr[Set[Set[A]]],
			S *Expr[Set[Set[B]]],
			f *Arrow[A, B],
			homeomorphic, metrizable Fact,
		) {
			M, d, given := a.Unpack2As[Set[B], Fun2[B, B, Real]](
				a.Unfolded(metrizable, MetrizableSpaceDef), "M", "d")
			parts := a.Conjuncts(
				given,
				"d is a distance on M",
				"S is its topology")
			g, inverse := a.UnpackAs[Fun[B, A]](continuous.HomeomorphismInverseMaps.Read(homeomorphic), "g")
			inv := a.Conjuncts(
				inverse,
				"g is continuous",
				"g undoes f on the points of T",
				"f undoes g on the points of S")
			fContinuous := continuous.HomeomorphismContinuous.Read(homeomorphic)
			points := a.Have(
				"the points of S are M",
				"⋃S = M",
				By(Normalized, parts[1], MetricTopologySpace.At(M, d)))
			into := a.Have(
				"f carries the points of T into M",
				"∀x:A. x ∈ ⋃T ⇒ f(x) ∈ M",
				By(Normalized, points, continuous.MapsInto.Read(fContinuous)))
			carrier := a.TermAs[Set[A]]("⋃T")
			rho, rhoDef := a.LetAs[Fun2[A, A, Real]]("ρ", "λx y:A. d(f(x), f(y))")
			metric := a.Have(
				"ρ is a distance on the points of T",
				"metric_space(⋃T, ρ)",
				Simp(Fwd(MetricSpace)),
				SplitConjAll(
					Case(
						"ρ vanishes exactly between a point and itself, g recovering each point from its image",
						Derive(func(b *Argument) {
							x := b.FixAs[A]("x")
							y := b.FixAs[A]("y")
							both := b.Assume()
							b.Show(
								"d(f(x), f(y)) vanishes exactly when f(x) is f(y)",
								By(
									both,
									rhoDef,
									into.At(x),
									into.At(y),
									inv[1].At(x),
									inv[1].At(y),
									DistZeroIff.Read(parts[0]).AsFact().At(b.TermAs[B]("f(x)"), b.TermAs[B]("f(y)"))))
						})),
					Case(
						"ρ is symmetric, as d is",
						Derive(func(b *Argument) {
							x := b.FixAs[A]("x")
							y := b.FixAs[A]("y")
							both := b.Assume()
							b.Show(
								"d(f(x), f(y)) is d(f(y), f(x))",
								By(
									Normalized,
									both,
									rhoDef,
									into.At(x),
									into.At(y),
									DistSym.Read(parts[0]).AsFact().At(b.TermAs[B]("f(x)"), b.TermAs[B]("f(y)"))))
						})),
					Case(
						"ρ obeys the triangle inequality, as d does at the images",
						Derive(func(b *Argument) {
							x := b.FixAs[A]("x")
							y := b.FixAs[A]("y")
							z := b.FixAs[A]("z")
							all := b.Assume()
							b.Show(
								"d(f(x), f(z)) is at most d(f(x), f(y)) + d(f(y), f(z))",
								By(
									Normalized,
									all,
									rhoDef,
									into.At(x),
									into.At(y),
									into.At(z),
									DistTriangle.Read(parts[0]).AsFact().At(
										b.TermAs[B]("f(x)"),
										b.TermAs[B]("f(y)"),
										b.TermAs[B]("f(z)"))))
						})),
				))
			forth := a.Have(
				"f is continuous from the topology of ρ to S: it keeps every distance",
				"continuous_map(metric_topology(⋃T, ρ), S, f)",
				By(parts[1], parts[0], into, rhoDef, ContinuousMapIff.At(carrier, rho, M, d, f)))
			back := a.Have(
				"g is continuous from S to the topology of ρ: f(g(y)) is y on M",
				"continuous_map(S, metric_topology(⋃T, ρ), g)",
				By(
					parts[1],
					metric,
					inv[0],
					points,
					inv[2],
					rhoDef,
					continuous.MapsInto.Read(inv[0]),
					ContinuousMapIff.At(M, d, carrier, rho, g)))
			equal := a.Have(
				"so T is the topology of ρ, both having the points of T",
				"T = metric_topology(⋃T, ρ)",
				By(
					fContinuous,
					inv[0],
					forth,
					back,
					MetricTopologySpace.At(carrier, rho),
					inv[1],
					At(determined, T, a.TermAs[Set[Set[A]]]("metric_topology(⋃T, ρ)"), S, f, g)))
			a.Do(Simp(Fwd(MetrizableSpaceDef)))
			a.Take(carrier)
			a.Take(rho)
			a.Show(
				"the points of T with the distance ρ",
				By(metric, equal))
		})
	}),
})}

// topologyFixedByInverses — two topologies T and T' on the same points
// coincide when f is continuous from each to S and g, which undoes f on
// those points, is continuous from S to each. A set u of points is the
// preimage under f of its preimage under g; so an open u of one topology
// has an open preimage under g, and its preimage under f is u, open in the
// other.
func topologyFixedByInverses(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀T T':set(set(A)). ∀S:set(set(B)). ∀f:(A → B). ∀g:(B → A).",
		Hypotheses: []string{
			"continuous_map(T, S, f)",
			"continuous_map(S, T, g)",
			"continuous_map(T', S, f)",
			"continuous_map(S, T', g)",
			"⋃T' = ⋃T",
			"∀x:A. x ∈ ⋃T ⇒ g(f(x)) = x",
		},
		Conclusion: "T = T'",
	}, func(
		a *Argument,
		T, TPrime *Expr[Set[Set[A]]],
		S *Expr[Set[Set[B]]],
		f *Arrow[A, B],
		g *Arrow[B, A],
		fOnT, gOnT, fOnTPrime, gOnTPrime, points, undo Fact,
	) {
		recovered := a.Have(
			"a set of points of T is the preimage under f of its preimage under g",
			"∀u:set(A). u ⊆ ⋃T ⇒ preimage_on(⋃T, f, preimage_on(⋃S, g, u)) = u",
			Derive(func(b *Argument) {
				b.FixAs[Set[A]]("u")
				within := b.Assume()
				b.Show(
					"a point x of T lies in u exactly when g(f(x)) does",
					BySets(fOnT, undo, within, continuous.MapsInto.Read(fOnT)))
			}))
		a.Do(Simp(Fwd(set_basic.Extension.Inst[Set[A]]())))
		u := a.FixAs[Set[A]]("u")
		a.Iff()
		a.Forward(
			"an open set of T is open in T'",
			func(b *Argument, open Fact) {
				within := b.Have(
					"u consists of points of T",
					"u ⊆ ⋃T",
					BySets(open))
				b.Show(
					"its preimage under g is open in S, and u is the preimage of that under f, open in T'",
					By(
						points,
						within,
						recovered.At(u),
						open,
						continuous.PreimageOpen.Read(gOnT),
						continuous.PreimageOpen.Read(fOnTPrime)))
			})
		a.Backward(
			"an open set of T' is open in T",
			func(b *Argument, open Fact) {
				within := b.Have(
					"u consists of points of T', which are those of T",
					"u ⊆ ⋃T",
					BySets(open, points))
				b.Show(
					"its preimage under g is open in S, and u is the preimage of that under f, open in T",
					By(
						within,
						recovered.At(u),
						open,
						continuous.PreimageOpen.Read(gOnTPrime),
						continuous.PreimageOpen.Read(fOnT)))
			})
	})
}
