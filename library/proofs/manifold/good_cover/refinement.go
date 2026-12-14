// Countable smooth good covers refine open covers.

package good_cover

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/manifold/smooth_manifold"
	"github.com/euc-ai/xugo/library/proofs/real/real_topology"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinal"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/proofs/topology/compact"
	"github.com/euc-ai/xugo/library/proofs/topology/connected"
	"github.com/euc-ai/xugo/library/proofs/topology/continuous"
	"github.com/euc-ai/xugo/library/proofs/topology/countability"
	"github.com/euc-ai/xugo/library/proofs/topology/product_topology"
	"github.com/euc-ai/xugo/library/proofs/topology/topological_space"
	"github.com/euc-ai/xugo/library/proofs/vector/euclidean_topology"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_smooth"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_space"
	"github.com/euc-ai/xugo/library/registry"
)

// ChartPartitionExists — on a nonempty smooth manifold, take a countable
// smooth partition of unity subordinate to the compatible chart domains
// and choose a chart containing the support of each weight.
var ChartPartitionExists = chartPartitionExistsThm{family.Add(registry.ProofEntry{
	Name: "ChartPartitionExists",
	Key:  "prop_8fe8ff94836e956b",
	Build: family.Theorem(Statement{
		Binders:    "∀M:smooth_manifold_on(A).",
		Hypotheses: []string{"⋃M.topology ≠ ∅"},
		Conclusion: "∃ρ:(num → A → real). ∃c:(num → prod(set(A), A → num → real)). " +
			"    chart_partition(M, ρ, c)",
	}, func(a *Argument, manifold, nonempty Fact) {
		type chart = Prod[Set[A], Fun2[A, Nat, Real]]
		M := a.TermAs[ManifoldOps[A]]("M")
		D, domains := a.LetAs[Set[Set[A]]](
			"D", "{V:set(A) | ∃e:prod(set(A), A → num → real). compatible_chart(M, e) ∧ fst(e) = V}")
		open := a.Have(
			"the compatible chart domains are open",
			"D ⊆ M.topology",
			BySets(domains, smooth_manifold.CompatibleChartDomainOpen))
		atlas := smooth_manifold.SmoothManifoldAtlas.Read(manifold)
		covers := a.Have(
			"the compatible chart domains cover the manifold",
			"⋃M.topology ⊆ ⋃D",
			Simp(Fwd(set_basic.SubsetDef)),
			Derive(func(b *Argument) {
				x := b.FixAs[A]("x")
				inSpace := b.Assume()
				_, around := b.ObtainAs[chart](
					"take a compatible chart e at x",
					"∃e:prod(set(A), A → num → real). compatible_chart(M, e) ∧ x ∈ fst(e)",
					By(atlas, inSpace, smooth_manifold.CompatibleChartAround.At(M, x)))
				inD := b.Have(
					"the domain of e lies in D",
					"fst(e) ∈ D",
					BySets(around, domains))
				b.Show(
					"x lies in the union of the chart domains",
					BySets(around, inD))
			}))
		someDomain := a.Have(
			"the cover of the nonempty manifold is nonempty",
			"D ≠ ∅",
			BySets(nonempty, covers))
		ρ, partition := a.UnpackAs[Fun2[Nat, A, Real]](
			GroupPremises(
				manifold, open, covers, someDomain, smooth_manifold.CountableSmoothPartition.At(M, D)),
			"ρ")
		parts := a.Conjuncts(
			partition,
			"the weights are smooth, nonnegative and compactly supported in members of D",
			"all weights beyond some index vanish locally",
			"the sum up to any vanishing tail is one")
		supportingCharts := a.Have(
			"each weight is supported in the domain of a compatible chart",
			"∀k:num. ∃e:prod(set(A), A → num → real). "+
				"    compatible_chart(M, e) ∧ function_support(M.topology, &0, ρ(k)) ⊆ fst(e)",
			Derive(func(b *Argument) {
				k := b.FixAs[Nat]("k")
				domain := b.Have(
					"the support lies in a member of D",
					"∃V:set(A). V ∈ D ∧ function_support(M.topology, &0, ρ(k)) ⊆ V",
					By(parts[0].At(k)))
				b.Show(
					"the member of D is the domain of a compatible chart",
					BySets(domain, domains))
			}))
		c, chosen := a.ObtainAs[Fun[Nat, chart]](
			"choose a compatible chart for every weight",
			"∃c:(num → prod(set(A), A → num → real)). ∀k:num. "+
				"    compatible_chart(M, c(k)) ∧ function_support(M.topology, &0, ρ(k)) ⊆ fst(c(k))",
			By(supportingCharts))
		a.Take(ρ)
		a.Take(c)
		a.Show(
			"the weights and their chosen charts form a chart partition",
			Unfold(ChartPartitionDef),
			SplitConjAll(
				Case(
					"the weights are on the given smooth manifold",
					By(manifold)),
				Case(
					"each smooth nonnegative weight has compact support in its chart",
					Derive(func(b *Argument) {
						k := b.FixAs[Nat]("k")
						b.Show(
							"combine the weight and its chart",
							By(chosen.At(k), parts[0].At(k)))
					})),
				Case(
					"the weights vanish past a locally uniform cutoff",
					By(parts[1])),
				Case(
					"the sum up to a vanishing tail is one",
					By(parts[2]))))
	}),
})}

// ChordConvexNeighbourhood — every open neighborhood contains a smaller
// open chord ball around its point. The radius satisfies both the bound
// for chord convexity and the chord-distance gap off the neighborhood.
var ChordConvexNeighbourhood = chordConvexNeighbourhoodThm{family.Add(registry.ProofEntry{
	Name: "ChordConvexNeighbourhood",
	Key:  "prop_cb6ab0f4619a0e84",
	Build: family.Theorem(Statement{
		Binders: "∀M:manifold_ops(A). " +
			"∀ρ:(num → A → real). " +
			"∀c:(num → prod(set(A), A → num → real)). " +
			"∀V:set(A). " +
			"∀x:A.",
		Hypotheses: []string{"chart_partition(M, ρ, c) ∧ V ∈ M.topology ∧ x ∈ V"},
		Conclusion: "∃B W:set(A). ∃e:prod(set(A), A → num → real). " +
			"    B ∈ M.topology ∧ " +
			"    x ∈ B ∧ " +
			"    B ⊆ V ∧ " +
			"    B ⊆ W ∧ " +
			"    «minimizer chart»(M, ρ, c, W, e) ∧ " +
			"    (∀p q:A. ∀s:real. p ∈ B ∧ q ∈ B ∧ &0 ≤ s ∧ s ≤ &1 ⇒ chord_minimizer(M, ρ, c, p, q, s) ∈ B)",
		Abbrev: Abbrev{
			{Name: "distance", Text: "λp q:A. chord_distance⟨M.dim⟩(ρ, c, p, q)"},
			{Name: "ball bound", Text: "λr:real. " +
				"    chord_ball(M, ρ, c, x, r) ∈ M.topology ∧ " +
				"    chord_ball(M, ρ, c, x, r) ⊆ W ∧ " +
				"    (∀p q:A. ∀s:real. " +
				"        p ∈ chord_ball(M, ρ, c, x, r) ∧ q ∈ chord_ball(M, ρ, c, x, r) ∧ &0 ≤ s ∧ s ≤ &1 ⇒ " +
				"        chord_minimizer(M, ρ, c, p, q, s) ∈ chord_ball(M, ρ, c, x, r))"},
		},
	}, func(a *Argument, M *Expr[ManifoldOps[A]], ρ *Arrow2[Nat, A, Real],
		c *Arrow[Nat, Prod[Set[A], Fun2[A, Nat, Real]]], V *Expr[Set[A]], x *Expr[A], h Fact,
	) {
		type chart = Prod[Set[A], Fun2[A, Nat, Real]]
		conditions := a.Conjuncts(
			h,
			"the weights form a chart partition",
			"V is open",
			"x lies in V")
		partition, open, inV := conditions[0], conditions[1], conditions[2]
		inSpace := a.Have(
			"x is a point of the manifold",
			"x ∈ ⋃M.topology",
			BySets(open, inV))
		_, W, e, small := a.Unpack3As[Real, Set[A], chart](
			GroupPremises(partition, inSpace, ChordBallsConvex.At(M, ρ, c, x)), "R", "W", "e")
		radiusBound := a.Have(
			"the bound for convexity is positive",
			"&0 < R",
			By(small))
		chartRegion := a.Have(
			"the small balls lie in a common minimizer chart",
			"«minimizer chart»(M, ρ, c, W, e)",
			By(small))
		ballLaw := a.Have(
			"each radius below the bound gives an open chord-convex ball inside W",
			"∀r:real. &0 < r ∧ r < R ⇒ «ball bound»(r)",
			By(small))
		separation := a.Have(
			"chord distance has a positive lower bound off any neighborhood",
			Statement{
				Binders:    "∀p:A. ∀V:set(A).",
				Hypotheses: []string{"V ∈ M.topology ∧ p ∈ V"},
				Conclusion: "∃O:set(A). ∃δ:real. " +
					"    O ∈ M.topology ∧ " +
					"    p ∈ O ∧ " +
					"    O ⊆ V ∧ " +
					"    &0 < δ ∧ " +
					"    (∀q z:A. q ∈ O ∧ z ∈ ⋃M.topology ∧ z ∉ V ⇒ δ ≤ «distance»(q, z))",
			},
			By(partition, PartitionChordDistance.At(M, ρ, c)))
		_, _, gap := a.Obtain2As[Set[A], Real](
			"take a positive lower bound δ off V",
			"∃O:set(A). ∃δ:real. "+
				"    O ∈ M.topology ∧ "+
				"    x ∈ O ∧ "+
				"    O ⊆ V ∧ "+
				"    &0 < δ ∧ "+
				"    (∀q z:A. q ∈ O ∧ z ∈ ⋃M.topology ∧ z ∉ V ⇒ δ ≤ «distance»(q, z))",
			By(open, inV, separation.At(x, V)))
		gapParts := a.Conjuncts(
			gap,
			"the inner neighborhood is open",
			"x lies in the inner neighborhood",
			"the inner neighborhood lies in V",
			"the gap is positive",
			"distances to the complement are at least δ")
		r, bounds := a.ObtainAs[Real](
			"choose a positive radius below both bounds",
			"∃r:real. &0 < r ∧ r < R ∧ r < δ",
			Derive(func(b *Argument) {
				b.Take(b.TermAs[Real]("min(R, δ) / &2"))
				b.Show(
					"half the smaller bound suffices",
					ByArith(radiusBound, gapParts[3]))
			}))
		B, ball := a.LetAs[Set[A]]("B", "chord_ball(M, ρ, c, x, r)")
		ballDef := ChordBallDef.At(M, ρ, c, x, r)
		centerDistance := a.Have(
			"the chord distance from x to itself is zero",
			"«distance»(x, x) = &0",
			By(partition, inSpace, PartitionChordDistance.At(M, ρ, c)))
		center := a.Have(
			"the ball contains its center",
			"x ∈ B",
			BySets(ball, ballDef, inSpace, centerDistance, bounds))
		inside := a.Have(
			"the ball lies inside V",
			"B ⊆ V",
			Simp(Fwd(set_basic.SubsetDef)),
			Derive(func(b *Argument) {
				z := b.FixAs[A]("z")
				inBall := b.Assume()
				distance := b.Have(
					"the chord distance from x to z is less than r",
					"z ∈ ⋃M.topology ∧ «distance»(x, z) < r",
					BySets(ball, ballDef, inBall))
				b.Show(
					"a point outside V has distance at least δ, greater than r",
					ByArith(distance, bounds, gapParts[1], gapParts[4].At(x, z)))
			}))
		a.Take(B)
		a.Take(W)
		a.Take(e)
		a.Show(
			"the chord-convex ball refines the given neighborhood",
			By(ball, ballLaw.At(r), bounds, center, inside, chartRegion))
	}),
})}

// PackedHomotopyContractible — fixing the first coordinate block of a
// smooth map gives a contraction if its unit-time trajectories stay in
// the open set and have the contraction's endpoint values. Two open
// preimages give a domain on which the composition is defined and its
// values stay in the open set.
var PackedHomotopyContractible = packedHomotopyContractibleThm{family.Add(registry.ProofEntry{
	Name: "PackedHomotopyContractible",
	Key:  "prop_eb42617c3d398daf",
	Build: family.Theorem(Statement{
		Binders: "∀n:num. ∀O P:set(num → real). ∀a b:(num → real). ∀H:((num → real) → num → real).",
		Hypotheses: []string{
			"O ∈ euclidean_topology(n) ∧ " +
				"P ∈ euclidean_topology(n + (n + 1)) ∧ " +
				"vec⟨n⟩(a) ∧ " +
				"vec_smooth_map_on⟨n + (n + 1), n⟩(P, H) ∧ " +
				"(∀x:(num → real). ∀t:real. " +
				"    x ∈ O ∧ &0 ≤ t ∧ t ≤ &1 ⇒ " +
				"    «lift»(n, a, «append»(n, x, t)) ∈ P ∧ H(«lift»(n, a, «append»(n, x, t))) ∈ O) ∧ " +
				"(∀x:(num → real). " +
				"    x ∈ O ⇒ H(«lift»(n, a, «append»(n, x, &0))) = b ∧ H(«lift»(n, a, «append»(n, x, &1))) = x)",
		},
		Conclusion: "vec_smoothly_contractible⟨n⟩(O)",
		Abbrev: Abbrev{
			{Name: "append", Text: "λn:num. λx:(num → real). λt:real. λi:num. COND(i = n, t, x(i))"},
			{Name: "lift", Text: "λn:num. λa z:(num → real). λi:num. " +
				"    COND(i < n, a(i), COND(i < n + (n + 1), z(i - n), &0))"},
		},
	}, func(arg *Argument, n *Expr[Nat], O, P *Expr[Set[Fun[Nat, Real]]],
		a, b *Expr[Fun[Nat, Real]], H *Arrow2[Fun[Nat, Real], Nat, Real], h Fact,
	) {
		type vector = Fun[Nat, Real]
		parts := arg.Conjuncts(
			h,
			"O is open in the coordinate space",
			"P is open in the packed space",
			"the fixed block is an n-vector",
			"H is smooth on P",
			"the packed trajectories lie in P and H carries them into O",
			"the packed trajectories start at b and end at the variable point")
		openO, openP, vectorA, smoothH, stays, ends :=
			parts[0], parts[1], parts[2], parts[3], parts[4], parts[5]
		next := arg.TermAs[Nat]("n + 1")
		packed := arg.TermAs[Nat]("n + (n + 1)")
		source := arg.TermAs[Set[Set[vector]]]("euclidean_topology(n + 1)")
		E, vectors := arg.LetAs[Set[vector]]("E", "{z:num → real | vec⟨n + 1⟩(z)}")
		carrier := arg.Have(
			"E is the carrier of the source space",
			"E = ⋃euclidean_topology(n + 1)",
			By(vectors, euclidean_topology.EuclideanSpace.At(next)))
		inVectors := arg.Have(
			"E consists of the source vectors",
			"E ⊆ {z:num → real | vec⟨n + 1⟩(z)}",
			BySets(vectors))
		F, lift := arg.LetAs[Fun[vector, vector]]("F", "λz:(num → real). «lift»(n, a, z)")
		constant := arg.TermAs[Fun[vector, vector]]("λz:(num → real). a")
		identity := arg.TermAs[Fun[vector, vector]]("λz:(num → real). z")
		constantBlock := arg.Have(
			"the constant first block is smooth",
			"vec_smooth_map_on⟨n + 1, n⟩(E, λz:(num → real). a)",
			Simp(Fwd(vec_smooth.SmoothMapOnDef)),
			SplitConj(
				Case(
					"the block is an n-vector",
					By(vectorA)),
				Case(
					"each coordinate is constant",
					Derive(func(c *Argument) {
						c.FixAs[Nat]("i")
						c.Assume()
						c.Show(
							"the constant coordinate is smooth",
							By(inVectors, vec_smooth.SmoothConst.At(next, E, c.TermAs[Real]("a(i)"))))
					}))))
		identityBlock := arg.Have(
			"the block carrying the source coordinates is smooth",
			"vec_smooth_map_on⟨n + 1, n + 1⟩(E, λz:(num → real). z)",
			Simp(Fwd(vec_smooth.SmoothMapOnDef)),
			SplitConj(
				Case(
					"the values are source vectors",
					BySets(vectors)),
				Case(
					"each coordinate projection is smooth",
					By(inVectors, vec_smooth.SmoothCoordinate))))
		smoothF := arg.Have(
			"concatenating the fixed block and the source vector is smooth",
			"vec_smooth_map_on⟨n + 1, n + (n + 1)⟩(E, F)",
			By(
				lift,
				constantBlock,
				identityBlock,
				At(vec_smooth.SmoothMapConcat, next, n, next, E, constant, identity)))
		continuousF := arg.Have(
			"the packing map F is continuous on the whole source space",
			"continuous_map(euclidean_topology(n + 1), euclidean_topology(n + (n + 1)), F)",
			By(
				Normalized,
				carrier,
				smoothF,
				At(vec_smooth.VecSmoothMapContinuous, next, packed, E, F),
				topological_space.SubtopologySelf.At(source)))
		Q, pullback := arg.LetAs[Set[vector]]("Q", "preimage_on(E, F, P)")
		openQ := arg.Have(
			"the preimage Q of P is open",
			"Q ∈ euclidean_topology(n + 1)",
			By(Normalized, carrier, pullback, openP, At(continuous.PreimageOpen.Read(continuousF), P)))
		restriction := arg.Have(
			"F maps Q into P",
			"Q ⊆ E ∧ (∀z:(num → real). z ∈ Q ⇒ F(z) ∈ P)",
			BySets(pullback))
		smoothRestrictedF := arg.Have(
			"F is smooth on Q",
			"vec_smooth_map_on⟨n + 1, n + (n + 1)⟩(Q, F)",
			By(restriction, smoothF, At(vec_smooth.VecSmoothMapSubset, next, packed, E, Q, F)))
		G, compose := arg.LetAs[Fun[vector, vector]]("G", "H ∘ F")
		smoothG := arg.Have(
			"the composite G is smooth on Q",
			"vec_smooth_map_on⟨n + 1, n⟩(Q, G)",
			By(
				Normalized,
				openQ,
				openP,
				restriction,
				compose,
				smoothRestrictedF,
				smoothH,
				At(vec_smooth.SmoothMapCompose, next, packed, n, Q, P, F, H)))
		continuousG := arg.Have(
			"the composite is continuous on Q",
			"continuous_map(subtopology(euclidean_topology(n + 1), Q), euclidean_topology(n), G)",
			By(smoothG, At(vec_smooth.VecSmoothMapContinuous, next, n, Q, G)))
		N, aim := arg.LetAs[Set[vector]]("N", "preimage_on(Q, G, O)")
		topology := euclidean_topology.EuclideanTopology.At(next)
		carrierQ := arg.Have(
			"Q is the carrier of its open subspace",
			"⋃subtopology(euclidean_topology(n + 1), Q) = Q",
			By(openQ, topology, topological_space.SubtopologySpaceOfOpen))
		openInQ := arg.Have(
			"N is the preimage of O in Q",
			"N ∈ subtopology(euclidean_topology(n + 1), Q)",
			By(Normalized, aim, carrierQ, openO, At(continuous.PreimageOpen.Read(continuousG), O)))
		openN := arg.Have(
			"the open subset N of the open set Q is open in the source space",
			"N ∈ euclidean_topology(n + 1)",
			By(openQ, openInQ, topology, At(topological_space.OpenInOpenSubtopology, source, Q, N)))
		smoothOnN := arg.Have(
			"the restriction to N remains smooth",
			"vec_smooth_map_on⟨n + 1, n⟩(N, G)",
			BySets(aim, smoothG, At(vec_smooth.VecSmoothMapSubset, next, n, Q, N, G)))
		into := arg.Have(
			"G carries N into O",
			"∀z:(num → real). z ∈ N ⇒ G(z) ∈ O",
			BySets(aim))
		evaluate := arg.Have(
			"G evaluates H at the packed vector",
			"∀z:(num → real). G(z) = H(«lift»(n, a, z))",
			By(compose, lift, functions.ComposeApply))
		cylinder := arg.Have(
			"N contains the unit-time cylinder over O",
			"∀y:(num → real). ∀s:real. y ∈ O ∧ &0 ≤ s ∧ s ≤ &1 ⇒ «append»(n, y, s) ∈ N",
			Derive(func(c *Argument) {
				y := c.FixAs[vector]("y")
				s := c.FixAs[Real]("s")
				time := c.Assume()
				point := c.TermAs[vector]("«append»(n, y, s)")
				yVec := c.Have(
					"y is an n-vector",
					"vec⟨n⟩(y)",
					BySets(openO, time, euclidean_topology.OpenSubsetSpace.At(n, O)))
				inE := c.Have(
					"appending the time gives a source vector",
					"«append»(n, y, s) ∈ E",
					BySets(vectors, yVec, At(euclidean_topology.AppendCoordinateVec, n, y, s)))
				inDomains := c.Have(
					"the packed point lies in P and its image lies in O",
					"F(«append»(n, y, s)) ∈ P ∧ G(«append»(n, y, s)) ∈ O",
					By(stays.At(y, s), time, lift, evaluate.At(point)))
				c.Show(
					"the point lies in both preimages",
					BySets(inE, inDomains, pullback, aim))
			}))
		endpoints := arg.Have(
			"G is the identity at time one and constant at time zero",
			"∀y:(num → real). y ∈ O ⇒ G(«append»(n, y, &1)) = y ∧ G(«append»(n, y, &0)) = b",
			Derive(func(c *Argument) {
				y := c.FixAs[vector]("y")
				inO := c.Assume()
				c.Show(
					"evaluate G at the two endpoints",
					By(
						inO,
						ends.At(y),
						evaluate.At(c.TermAs[vector]("«append»(n, y, &0)")),
						evaluate.At(c.TermAs[vector]("«append»(n, y, &1)"))))
			}))
		arg.Do(Simp(Fwd(vec_smooth.SmoothlyContractibleDef)))
		arg.Take(N)
		arg.Take(G)
		arg.Take(b)
		arg.Show(
			"the composite on N contracts O to b",
			By(openN, cylinder, smoothOnN, into, endpoints))
	}),
})}

// PackedParameterRangeOpen — the vectors for which each endpoint block
// lies in an open set and the final coordinate lies in an open interval
// form an open set. The three restrictions are open preimages.
var PackedParameterRangeOpen = packedParameterRangeOpenThm{family.Add(registry.ProofEntry{
	Name: "PackedParameterRangeOpen",
	Key:  "prop_d5bb55a0c711dec5",
	Build: family.Sections(Statement{
		Binders:    "∀n:num. ∀U V:set(num → real). ∀a b:real.",
		Hypotheses: []string{"U ∈ euclidean_topology(n) ∧ V ∈ euclidean_topology(n)"},
		Conclusion: "«packed domain»(n, U, V, a, b) ∈ euclidean_topology(2 * n + 1)",
		Abbrev: Abbrev{
			{Name: "packed domain", Text: "λn:num. λU V:set(num → real). λa b:real. " +
				"    {w:num → real | " +
				"        vec⟨2 * n + 1⟩(w) ∧ " +
				"        «first block»(n, w) ∈ U ∧ " +
				"        «second block»(n, w) ∈ V ∧ " +
				"        a < w(2 * n) ∧ " +
				"        w(2 * n) < b}"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		type vector = Fun[Nat, Real]
		blockContinuous := ctx.Lemma(
			"∀d k m:num. "+
				"    continuous_map(euclidean_topology(d), "+
				"        euclidean_topology(m), "+
				"        λw:(num → real). λi:num. COND(i < m, w(k + i), &0))",
			func(arg *Argument, d, k, m *Expr[Nat]) {
				source := arg.TermAs[Set[Set[vector]]]("euclidean_topology(d)")
				block := arg.TermAs[Fun[vector, vector]]("λw:(num → real). λi:num. COND(i < m, w(k + i), &0)")
				E, vectors := arg.LetAs[Set[vector]]("E", "{w:num → real | vec⟨d⟩(w)}")
				inVectors := arg.Have(
					"E consists of d-vectors",
					"E ⊆ {w:num → real | vec⟨d⟩(w)}",
					BySets(vectors))
				smooth := arg.Have(
					"extracting a coordinate block is smooth",
					"vec_smooth_map_on⟨d, m⟩(E, λw:(num → real). λi:num. COND(i < m, w(k + i), &0))",
					By(inVectors, At(vec_smooth.SmoothCoordinateBlock, d, k, m, E)))
				arg.Show(
					"the block projection is continuous on the whole source space",
					By(

						vectors,
						smooth,
						euclidean_topology.EuclideanSpace.At(d),
						topological_space.SubtopologySelf.At(source),
						At(vec_smooth.VecSmoothMapContinuous, d, m, E, block)))
			})
		return ctx.Theorem(headline, func(arg *Argument, n *Expr[Nat], U, V *Expr[Set[vector]],
			a, b *Expr[Real], opens Fact,
		) {
			d := arg.TermAs[Nat]("2 * n + 1")
			_, tDef := arg.LetAs[Set[Set[vector]]]("T", "euclidean_topology(2 * n + 1)")
			_, lDef := arg.LetAs[Fun[vector, vector]]("L", "λw:(num → real). «first block»(n, w)")
			_, rDef := arg.LetAs[Fun[vector, vector]]("R", "λw:(num → real). «second block»(n, w)")
			_, sDef := arg.LetAs[Fun[vector, Real]]("S", "λw:(num → real). w(2 * n)")
			firstProjection := arg.Have(
				"L is the block starting at coordinate zero",
				"L = (λw:(num → real). λi:num. COND(i < n, w(0 + i), &0))",
				lDef.Rw(),
				Funext(),
				Derive(func(c *Argument) {
					c.FixAs[vector]("w")
					c.FixAs[Nat]("i")
					c.Show(
						"adding zero leaves the index unchanged",
						ByArith())
				}))
			leftContinuous := arg.Have(
				"the first block projection is continuous",
				"continuous_map(T, euclidean_topology(n), L)",
				By(tDef, firstProjection, At(blockContinuous, d, arg.TermAs[Nat]("0"), n)))
			rightContinuous := arg.Have(
				"the second block projection is continuous",
				"continuous_map(T, euclidean_topology(n), R)",
				By(tDef, rDef, At(blockContinuous, d, n, n)))
			timeContinuous := arg.Have(
				"the parameter coordinate projection is continuous",
				"continuous_map(T, real_topology, S)",
				By(Normalized, tDef, sDef, euclidean_topology.CoordinateContinuous.At(d, arg.TermAs[Nat]("2 * n"))))
			I, interval := arg.LetAs[Set[Real]]("I", "⟬a, b⟭")
			P, leftPreimage := arg.LetAs[Set[vector]]("P", "preimage_on(⋃T, L, U)")
			Q, rightPreimage := arg.LetAs[Set[vector]]("Q", "preimage_on(⋃T, R, V)")
			J, timePreimage := arg.LetAs[Set[vector]]("J", "preimage_on(⋃T, S, I)")
			openP := arg.Have(
				"the first block restriction is open",
				"P ∈ T",
				By(Normalized, leftPreimage, opens, At(continuous.PreimageOpen.Read(leftContinuous), U)))
			openQ := arg.Have(
				"the second block restriction is open",
				"Q ∈ T",
				By(Normalized, rightPreimage, opens, At(continuous.PreimageOpen.Read(rightContinuous), V)))
			openI := arg.Have(
				"the parameter interval is open",
				"I ∈ real_topology",
				By(Normalized, interval, real_topology.OpenIntervalOpen.At(a, b)))
			openJ := arg.Have(
				"the parameter restriction is open",
				"J ∈ T",
				By(Normalized, timePreimage, openI, At(continuous.PreimageOpen.Read(timeContinuous), I)))
			carrier := arg.Have(
				"the carrier of T is the set of packed vectors",
				"⋃T = {w:num → real | vec⟨2 * n + 1⟩(w)}",
				By(tDef, euclidean_topology.EuclideanSpace.At(d)))
			intersection := arg.Have(
				"the packed domain is the intersection of the three preimages",
				"{w:num → real | vec⟨2 * n + 1⟩(w) ∧ L(w) ∈ U ∧ R(w) ∈ V ∧ a < S(w) ∧ S(w) < b} = (P ∩ Q) ∩ J",
				Simp(Fwd(set_basic.Extension)),
				Derive(func(c *Argument) {
					c.FixAs[vector]("w")
					first := c.Have(
						"the first preimage tests the first block",
						"w ∈ P ⇔ vec⟨2 * n + 1⟩(w) ∧ L(w) ∈ U",
						BySets(leftPreimage, carrier))
					second := c.Have(
						"the second preimage tests the second block",
						"w ∈ Q ⇔ vec⟨2 * n + 1⟩(w) ∧ R(w) ∈ V",
						BySets(rightPreimage, carrier))
					time := c.Have(
						"the third preimage tests the parameter",
						"w ∈ J ⇔ vec⟨2 * n + 1⟩(w) ∧ S(w) ∈ I",
						BySets(timePreimage, carrier))
					bounds := c.Have(
						"membership in I reads its strict bounds",
						"S(w) ∈ I ⇔ a < S(w) ∧ S(w) < b",
						By(Normalized, interval, real_topology.OpenIntervalMembership.At(c.TermAs[Real]("S(w)"), a, b)))
					c.Show(
						"all three conditions hold exactly on the packed domain",
						BySets(first, second, time, bounds))
				}))
			topology := arg.Have(
				"T is a topology",
				"is_topology(T)",
				By(Normalized, tDef, euclidean_topology.EuclideanTopology.At(d)))
			pairOpen := arg.Have(
				"both block restrictions together are open",
				"P ∩ Q ∈ T",
				By(openP, openQ, At(topological_space.InterOpen.Read(topology), P, Q)))
			arg.Show(
				"the intersection of the three open restrictions is open in the packed space",
				By(

					tDef,
					intersection,
					pairOpen,
					openJ,
					At(topological_space.InterOpen.Read(topology), arg.TermAs[Set[vector]]("P ∩ Q"), J)))
		})
	}),
})}

// FixedFirstBlockCoordinates — prepending a fixed vector to a vector
// with a time appended gives the expected endpoint blocks and parameter.
var FixedFirstBlockCoordinates = fixedFirstBlockCoordinatesThm{family.Add(registry.ProofEntry{
	Name: "FixedFirstBlockCoordinates",
	Key:  "prop_b24d209e5b7f1e4b",
	Build: family.Theorem(Statement{
		Binders:    "∀n:num. ∀a x:(num → real). ∀t:real.",
		Hypotheses: []string{"vec⟨n⟩(a) ∧ vec⟨n⟩(x)"},
		Conclusion: "vec⟨2 * n + 1⟩(«packed point») ∧ " +
			"«first block»(n, «packed point») = a ∧ " +
			"«second block»(n, «packed point») = x ∧ " +
			"«packed point»(2 * n) = t",
		Abbrev: Abbrev{
			{Name: "append", Text: "λn:num. λx:(num → real). λt:real. λi:num. COND(i = n, t, x(i))"},
			{Name: "lift", Text: "λn:num. λa z:(num → real). λi:num. " +
				"    COND(i < n, a(i), COND(i < n + (n + 1), z(i - n), &0))"},
			{Name: "packed point", Text: "«lift»(n, a, «append»(n, x, t))"},
		},
	}, func(arg *Argument, _ *Expr[Nat], _, _ *Expr[Fun[Nat, Real]], _ *Expr[Real], h Fact) {
		vectors := arg.Conjuncts(
			h,
			"a is an n-vector",
			"x is an n-vector")
		firstTail := arg.Unfolded(vectors[0], vec_space.VecDef)
		secondTail := arg.Unfolded(vectors[1], vec_space.VecDef)
		arg.Show(
			"the packed vector has two endpoint blocks and time at coordinate 2n",
			SplitConjAll(
				Case(
					"the packed vector vanishes from coordinate 2n + 1 onward",
					Simp(Fwd(vec_space.VecDef)),
					Derive(func(c *Argument) {
						c.FixAs[Nat]("i")
						beyond := c.Assume()
						c.Show(
							"the packing formula pads the remaining coordinates with zero",
							ByArith(beyond))
					})),
				Case(
					"the first block is a",
					Funext(),
					Derive(func(c *Argument) {
						i := c.FixAs[Nat]("i")
						c.Show(
							"use the first block and its zero tail",
							ByArith(firstTail.At(i)))
					})),
				Case(
					"the second block is x",
					Funext(),
					Derive(func(c *Argument) {
						i := c.FixAs[Nat]("i")
						c.Show(
							"shift the index by n and use the zero tail of x",
							ByArith(secondTail.At(i)))
					})),
				Case(
					"coordinate 2n is the appended parameter",
					ByArith())))
	}),
})}

// ChordInvariantContractible — a nonempty open subset of a minimizer
// chart contracts to any chosen point when the chord minimizer preserves
// the subset on the unit interval. The same chart reads both endpoints
// and the minimizing point.
var ChordInvariantContractible = chordInvariantContractibleThm{family.Add(registry.ProofEntry{
	Name: "ChordInvariantContractible",
	Key:  "prop_5e8fddc5b7648ad3",
	Build: family.Theorem(Statement{
		Binders: "∀M:manifold_ops(A). " +
			"∀ρ:(num → A → real). " +
			"∀c:(num → prod(set(A), A → num → real)). " +
			"∀V W:set(A). " +
			"∀e:prod(set(A), A → num → real).",
		Hypotheses: []string{
			"chart_partition(M, ρ, c) ∧ " +
				"V ∈ M.topology ∧ " +
				"V ≠ ∅ ∧ " +
				"V ⊆ W ∧ " +
				"«minimizer chart»(M, ρ, c, W, e) ∧ " +
				"(∀p q:A. ∀s:real. p ∈ V ∧ q ∈ V ∧ &0 ≤ s ∧ s ≤ &1 ⇒ chord_minimizer(M, ρ, c, p, q, s) ∈ V)",
		},
		Conclusion: "vec_smoothly_contractible⟨M.dim⟩(image(snd(e), V))",
		Abbrev: Abbrev{
			{Name: "append", Text: "λn:num. λx:(num → real). λt:real. λi:num. COND(i = n, t, x(i))"},
			{Name: "lift", Text: "λn:num. λa z:(num → real). λi:num. " +
				"    COND(i < n, a(i), COND(i < n + (n + 1), z(i - n), &0))"},
			{Name: "timed vector", Text: "λy:(num → real). λt:real. «lift»(n, a, «append»(n, y, t))"},
			{Name: "packed region", Text: "λn:num. λQ:set(num → real). " +
				"    {w:num → real | " +
				"        vec⟨2 * n + 1⟩(w) ∧ " +
				"        «first block»(n, w) ∈ Q ∧ " +
				"        «second block»(n, w) ∈ Q ∧ " +
				"        -(&1 / &2) < w(2 * n) ∧ " +
				"        w(2 * n) < &3 / &2}"},
			{Name: "chart minimizer", Text: "λw:(num → real). " +
				"    snd(e, " +
				"        chord_minimizer(M, " +
				"            ρ, " +
				"            c, " +
				"            inverse_on(fst(e), snd(e), «first block»(M.dim, w)), " +
				"            inverse_on(fst(e), snd(e), «second block»(M.dim, w)), " +
				"            w(2 * M.dim)))"},
		},
	}, func(arg *Argument, M *Expr[ManifoldOps[A]], ρ *Arrow2[Nat, A, Real],
		c *Arrow[Nat, Prod[Set[A], Fun2[A, Nat, Real]]], V, W *Expr[Set[A]],
		e *Expr[Prod[Set[A], Fun2[A, Nat, Real]]], h Fact,
	) {
		type vector = Fun[Nat, Real]
		parts := arg.Conjuncts(
			h,
			"the weights form a chart partition",
			"V is open",
			"V is nonempty",
			"V lies in W",
			"W is open",
			"W lies in the chart domain",
			"e is compatible",
			"the chart contains all nearby minimizing points",
			"the coordinate minimizer is smooth",
			"the unit-time chord minimizer preserves V")
		partition, openV, nonempty, inside := parts[0], parts[1], parts[2], parts[3]
		openW, wInside, compatible, smoothLocal, invariant :=
			parts[4], parts[5], parts[6], parts[8], parts[9]
		n, dim := arg.LetAs[Nat]("n", "M.dim")
		O, oDef := arg.LetAs[Set[vector]]("O", "image(snd(e), V)")
		Q, qDef := arg.LetAs[Set[vector]]("Q", "image(snd(e), W)")
		P, pDef := arg.LetAs[Set[vector]]("P", "«packed region»(n, Q)")
		H, hDef := arg.LetAs[Fun[vector, vector]]("H", "«chart minimizer»")
		topology := arg.TermAs[Set[Set[A]]]("M.topology")
		domain := arg.TermAs[Set[A]]("fst(e)")
		coordinates := arg.TermAs[Fun[A, vector]]("snd(e)")
		chart := arg.Have(
			"e is an n-dimensional manifold chart",
			"manifold_chart⟨n⟩(M.topology, e)",
			By(Normalized, dim, compatible, smooth_manifold.CompatibleChartIsChart.At(M, e)))
		vInside := arg.Have(
			"V lies in the chart domain",
			"V ⊆ fst(e)",
			BySets(inside, wInside))
		openO := arg.Have(
			"the coordinate image of V is open",
			"O ∈ euclidean_topology(n)",
			By(Normalized, chart, openV, vInside, oDef, smooth_manifold.ChartOpenImage.At(n, topology, e, V)))
		openQ := arg.Have(
			"the coordinate image of W is open",
			"Q ∈ euclidean_topology(n)",
			By(Normalized, chart, openW, wInside, qDef, smooth_manifold.ChartOpenImage.At(n, topology, e, W)))
		openP := arg.Have(
			"the packed minimizer region is open",
			"P ∈ euclidean_topology(2 * n + 1)",
			By(

				openQ,
				pDef,
				At(PackedParameterRangeOpen, n, Q, Q,
					arg.TermAs[Real]("-(&1 / &2)"), arg.TermAs[Real]("&3 / &2"))))
		smoothH := arg.Have(
			"H is smooth on the packed region",
			"vec_smooth_map_on⟨2 * n + 1, n⟩(P, H)",
			By(dim, qDef, pDef, hDef, smoothLocal))
		p, inV := arg.ObtainAs[A](
			"choose the contraction point p",
			"∃p:A. p ∈ V",
			BySets(nonempty))
		a, aDef := arg.LetAs[vector]("a", "snd(e, p)")
		inO := arg.Have(
			"the coordinates of p lie in O",
			"a ∈ O",
			BySets(aDef, inV, oDef))
		inQ := arg.Have(
			"the image of V lies in that of W",
			"O ⊆ Q",
			BySets(oDef, qDef, inside))
		aVector := arg.Have(
			"the coordinates of p form an n-vector",
			"vec⟨n⟩(a)",
			BySets(openO, inO, euclidean_topology.OpenSubsetSpace.At(n, O)))
		injective := arg.Have(
			"the chart is injective on its domain",
			"injective_on(fst(e), snd(e))",
			By(compatible, smooth_manifold.CompatibleChartInjective.At(M, e)))
		inverse := arg.Have(
			"applying the inverse chart recovers each point of V",
			"∀q:A. q ∈ V ⇒ inverse_on(fst(e), snd(e), snd(e, q)) = q",
			Derive(func(d *Argument) {
				q := d.FixAs[A]("q")
				insideV := d.Assume()
				inDomain := d.Have(
					"q lies in the chart domain",
					"q ∈ fst(e)",
					BySets(insideV, vInside))
				d.Show(
					"the inverse recovers q",
					By(injective, inDomain, functions.InverseOnLeft.At(domain, coordinates, q)))
			}))
		_, pack := arg.LetAs[Fun2[A, Real, vector]]("B", "λq:A. λt:real. «timed vector»(snd(e, q), t)")
		packCoordinates := arg.Have(
			"the packed point has the two chart coordinates and time",
			Statement{
				Binders:    "∀q:A. ∀t:real.",
				Hypotheses: []string{"q ∈ V"},
				Conclusion: "vec⟨2 * n + 1⟩(B(q, t)) ∧ " +
					"«first block»(n, B(q, t)) = a ∧ " +
					"«second block»(n, B(q, t)) = snd(e, q) ∧ " +
					"B(q, t, 2 * n) = t",
			},
			Derive(func(d *Argument) {
				d.FixAs[A]("q")
				t := d.FixAs[Real]("t")
				insideV := d.Assume()
				coords := d.Have(
					"the coordinates of q lie in O",
					"snd(e, q) ∈ O",
					BySets(oDef, insideV))
				qVector := d.Have(
					"the coordinates of q form an n-vector",
					"vec⟨n⟩(snd(e, q))",
					BySets(openO, coords, euclidean_topology.OpenSubsetSpace.At(n, O)))
				d.Show(
					"read the two blocks and the last coordinate",
					pack.Rw(),
					By(aVector, qVector, At(FixedFirstBlockCoordinates, n, a, d.TermAs[vector]("snd(e, q)"), t)))
			}))
		evaluate := arg.Have(
			"on the packed vectors H reads the chord minimizer from p to q",
			"∀q:A. ∀t:real. q ∈ V ⇒ H(B(q, t)) = snd(e, chord_minimizer(M, ρ, c, p, q, t))",
			Derive(func(d *Argument) {
				q := d.FixAs[A]("q")
				t := d.FixAs[Real]("t")
				insideV := d.Assume()
				entries := d.Have(
					"read the packed coordinates of p, q and t",
					"«first block»(n, B(q, t)) = a ∧ «second block»(n, B(q, t)) = snd(e, q) ∧ B(q, t, 2 * n) = t",
					By(insideV, packCoordinates.At(q, t)))
				d.Show(
					"unpacking and applying the chart inverse recovers p and q",
					hDef.Rw(),
					By(Normalized, dim, aDef, entries, insideV, inV, inverse.At(p), inverse.At(q)))
			}))
		trajectories := arg.Have(
			"the packed unit-time trajectories lie in P and their images lie in O",
			"∀q:A. ∀t:real. q ∈ V ∧ &0 ≤ t ∧ t ≤ &1 ⇒ B(q, t) ∈ P ∧ H(B(q, t)) ∈ O",
			Derive(func(d *Argument) {
				q := d.FixAs[A]("q")
				t := d.FixAs[Real]("t")
				time := d.Assume()
				insideV := d.Have(
					"q lies in V",
					"q ∈ V",
					By(time))
				bounds := d.Have(
					"the unit interval lies in the chart's time interval",
					"-(&1 / &2) < t ∧ t < &3 / &2",
					ByArith(time))
				inImage := d.Have(
					"the endpoint coordinates lie in Q",
					"a ∈ Q ∧ snd(e, q) ∈ Q",
					BySets(inO, inQ, oDef, insideV))
				coordinatesOK := d.Have(
					"the packed point satisfies the two block and parameter conditions",
					"vec⟨2 * n + 1⟩(B(q, t)) ∧ "+
						"«first block»(n, B(q, t)) ∈ Q ∧ "+
						"«second block»(n, B(q, t)) ∈ Q ∧ "+
						"-(&1 / &2) < B(q, t, 2 * n) ∧ "+
						"B(q, t, 2 * n) < &3 / &2",
					By(packCoordinates.At(q, t), insideV, inImage, bounds))
				inP := d.Have(
					"the packed point lies in P",
					"B(q, t) ∈ P",
					pDef.Rw(),
					BySets(coordinatesOK))
				staysInV := d.Have(
					"the chord minimizer stays in V",
					"chord_minimizer(M, ρ, c, p, q, t) ∈ V",
					By(inV, time, invariant.At(p, q, t)))
				d.Show(
					"the minimizing point has coordinates in O",
					BySets(inP, evaluate.At(q, t), insideV, staysInV, oDef))
			}))
		preimages := arg.Have(
			"every point of O has a preimage in V",
			"∀y:(num → real). y ∈ O ⇒ ∃q:A. q ∈ V ∧ snd(e, q) = y",
			BySets(oDef))
		path := arg.Have(
			"the packed trajectories meet the requirements for the coordinate contraction",
			Statement{
				Binders:    "∀y:(num → real). ∀t:real.",
				Hypotheses: []string{"y ∈ O ∧ &0 ≤ t ∧ t ≤ &1"},
				Conclusion: "«timed vector»(y, t) ∈ P ∧ H(«timed vector»(y, t)) ∈ O",
			},
			Derive(func(d *Argument) {
				y := d.FixAs[vector]("y")
				t := d.FixAs[Real]("t")
				time := d.Assume()
				q, from := d.ObtainAs[A](
					"take a preimage q of y in V",
					"∃q:A. q ∈ V ∧ snd(e, q) = y",
					By(time, preimages.At(y)))
				packing := d.Have(
					"the chart coordinate y is the second packed block",
					"B(q, t) = «timed vector»(y, t)",
					pack.Rw(),
					By(from))
				d.Show(
					"the trajectory properties apply to y",
					By(from, time, packing, trajectories.At(q, t)))
			}))
		chordEnds := arg.Have(
			"the chord minimizer starts at its first point and ends at its second",
			Statement{
				Binders:    "∀u v:A.",
				Hypotheses: []string{"u ∈ ⋃M.topology ∧ v ∈ ⋃M.topology"},
				Conclusion: "chord_minimizer(M, ρ, c, u, v, &0) = u ∧ chord_minimizer(M, ρ, c, u, v, &1) = v",
			},
			By(partition, ChordMinimizerMap.At(M, ρ, c)))
		carrier := arg.Have(
			"V lies in the manifold carrier",
			"∀x:A. x ∈ V ⇒ x ∈ ⋃M.topology",
			BySets(openV))
		ends := arg.Have(
			"the coordinate homotopy starts at a and ends at y",
			"∀y:(num → real). y ∈ O ⇒ H(«timed vector»(y, &0)) = a ∧ H(«timed vector»(y, &1)) = y",
			Derive(func(d *Argument) {
				y := d.FixAs[vector]("y")
				insideO := d.Assume()
				q, from := d.ObtainAs[A](
					"take a preimage q of y in V",
					"∃q:A. q ∈ V ∧ snd(e, q) = y",
					By(insideO, preimages.At(y)))
				packing := d.Have(
					"the chart coordinate y is the second packed block for every time",
					"∀t:real. B(q, t) = «timed vector»(y, t)",
					Derive(func(f *Argument) {
						f.FixAs[Real]("t")
						f.Show(
							"replace the second block by y",
							pack.Rw(),
							By(from))
					}))
				zero, one := d.TermAs[Real]("&0"), d.TermAs[Real]("&1")
				values := d.Have(
					"the packed endpoint values are a and y",
					"H(B(q, &0)) = a ∧ H(B(q, &1)) = y",
					By(

						chordEnds.At(p, q),
						carrier.At(q),
						carrier.At(p),
						evaluate.At(q, zero),
						evaluate.At(q, one),
						aDef,
						inV,
						from))
				d.Show(
					"read these endpoint values in the coordinate homotopy",
					By(values, packing.At(zero), packing.At(one)))
			}))
		dimensions := arg.Have(
			"the two block lengths and time sum to 2n + 1",
			"n + (n + 1) = 2 * n + 1",
			ByArith())
		openPacked := arg.Have(
			"P is open in the packed coordinate space",
			"P ∈ euclidean_topology(n + (n + 1))",
			By(dimensions, openP))
		smoothPacked := arg.Have(
			"H has the required packed source dimension",
			"vec_smooth_map_on⟨n + (n + 1), n⟩(P, H)",
			By(dimensions, smoothH))
		arg.Show(
			"fixing p gives a smooth contraction of the coordinate image",
			By(

				dim,
				oDef,
				openO,
				openPacked,
				aVector,
				smoothPacked,
				path,
				ends,
				At(PackedHomotopyContractible, n, O, P, a, a, H)))
	}),
})}

// SmoothContractibleConnected — the trajectories of a smooth contraction
// of an open set are connected, meet at the contraction point, and cover
// the open set by their other endpoints.
var SmoothContractibleConnected = smoothContractibleConnectedThm{family.Add(registry.ProofEntry{
	Name: "SmoothContractibleConnected",
	Key:  "prop_21e8f577f5deea66",
	Build: family.Theorem(Statement{
		Binders:    "∀n:num. ∀U:set(num → real).",
		Hypotheses: []string{"U ∈ euclidean_topology(n) ∧ vec_smoothly_contractible⟨n⟩(U)"},
		Conclusion: "connected_in(euclidean_topology(n), U)",
		Abbrev: Abbrev{
			{Name: "append", Text: "λn:num. λx:(num → real). λt:real. λi:num. COND(i = n, t, x(i))"},
			{Name: "trajectory", Text: "λn:num. λh:((num → real) → num → real). λx:(num → real). λt:real. " +
				"    h(«append»(n, x, t))"},
			{Name: "trace", Text: "λx:(num → real). image(«trajectory»(n, h, x), I)"},
		},
	}, func(a *Argument, n *Expr[Nat], _ *Expr[Set[Fun[Nat, Real]]], conditions Fact) {
		type vector = Fun[Nat, Real]
		type timePair = Prod[vector, Real]
		parts := a.Conjuncts(
			conditions,
			"U is open",
			"U has a smooth contraction")
		openU, contraction := parts[0], parts[1]
		N, h, _, homotopy := a.Unpack3As[Set[vector], Fun[vector, vector], vector](
			a.Unfolded(contraction, vec_smooth.SmoothlyContractibleDef), "N", "h", "p")
		data := a.Conjuncts(
			homotopy,
			"N is open",
			"the unit-time cylinder lies in N",
			"h is smooth on N",
			"h maps N into U",
			"the trajectories end at their source and start at p")
		next := a.TermAs[Nat]("n + 1")
		space := a.TermAs[Set[Set[vector]]]("euclidean_topology(n)")
		packedSpace := a.TermAs[Set[Set[vector]]]("euclidean_topology(n + 1)")
		line := a.TermAs[Set[Set[Real]]]("real_topology")
		zero, one := a.TermAs[Real]("&0"), a.TermAs[Real]("&1")
		I, interval := a.LetAs[Set[Real]]("I", "⟦&0, &1⟧")
		T, timeTopology := a.LetAs[Set[Set[Real]]]("T", "subtopology(real_topology, I)")
		J, appendCoordinate := a.LetAs[Fun[timePair, vector]](
			"J", "λp:prod(num → real, real). «append»(n, fst(p), snd(p))")
		inLine := a.Have(
			"the interval lies in the real line",
			"I ⊆ ⋃real_topology",
			BySets(real_topology.RealSpace))
		carrier := a.Have(
			"the time space has carrier I",
			"⋃T = I",
			By(Normalized, timeTopology, inLine, topological_space.SubtopologySpaceOfSubset.At(line, I)))
		topology := a.Have(
			"the time subspace is a topology",
			"is_topology(T)",
			By(Normalized, timeTopology, real_topology.RealTopology, topological_space.SubtopologyTopology))
		intervalConnected := a.Have(
			"the closed interval is connected in the line",
			"connected_in(real_topology, I)",
			By(
				Normalized,
				interval,
				real_topology.ClosedIntervalIsInterval.At(zero, one),
				real_topology.IntervalConnected.At(I)))
		timeConnected := a.Have(
			"the time subspace is connected",
			"connected_in(T, I)",
			By(
				Normalized,
				timeTopology,
				intervalConnected,
				set_order.SubsetRefl.At(I),
				connected.ConnectedInSubtopology.At(line, I, I)))
		identityFunction := a.Have(
			"the time parameter is the identity function",
			"(λt:real. t) = identity_map",
			Funext(),
			Simp(Fwd(functions.IdentityApply)),
			Basic())
		identityOnLine := a.Have(
			"the identity is continuous on the line",
			"continuous_map(real_topology, real_topology, identity_map)",
			By(continuous.Identity.At(line)))
		identityOnInterval := a.Have(
			"the identity restricts to a continuous map on the interval",
			"continuous_map(subtopology(real_topology, I), real_topology, identity_map)",
			By(
				identityOnLine,
				continuous.FromSubtopology.At(line, line, a.TermAs[Fun[Real, Real]]("identity_map"), I)))
		timeIdentity := a.Have(
			"the time coordinate is the continuous inclusion into the line",
			"continuous_map(T, real_topology, λt:real. t)",
			By(Normalized, timeTopology, identityFunction, identityOnInterval))
		appendContinuous := a.Have(
			"appending a time coordinate to a vector is continuous",
			"continuous_map(product_topology(euclidean_topology(n), real_topology), "+
				"    euclidean_topology(n + 1), "+
				"    J)",
			By(appendCoordinate, euclidean_topology.AppendCoordinateContinuous.At(n)))
		hContinuous := a.Have(
			"the contraction is continuous on N",
			"continuous_map(subtopology(euclidean_topology(n + 1), N), euclidean_topology(n), h)",
			By(data[2], At(vec_smooth.VecSmoothMapContinuous, next, n, N, h)))
		trajectories := a.Have(
			"the trajectory at any point of U is continuous on the unit interval",
			"∀x:(num → real). x ∈ U ⇒ continuous_map(T, euclidean_topology(n), «trajectory»(n, h, x))",
			Derive(func(b *Argument) {
				x := b.FixAs[vector]("x")
				inU := b.Assume()
				xInSpace := b.Have(
					"x belongs to the coordinate space",
					"x ∈ ⋃euclidean_topology(n)",
					BySets(openU, inU))
				xConstant := b.Have(
					"the constant first coordinate is continuous",
					"continuous_map(T, euclidean_topology(n), λt:real. x)",
					By(xInSpace, topology, continuous.Constant.At(T, space, x)))
				_, pair := b.LetAs[Fun[Real, timePair]]("K", "λt:real. (x, t)")
				pairContinuous := b.Have(
					"pairing x with time is continuous",
					"continuous_map(T, product_topology(euclidean_topology(n), real_topology), K)",
					pair.Rw(),
					Simp(Fwd(product_topology.PairedContinuousIff), Fwd(pairs.Fst), Fwd(pairs.Snd)),
					By(xConstant, timeIdentity))
				appending, appended := b.LetAs[Fun[Real, vector]]("A₁", "λt:real. «append»(n, x, t)")
				composition := b.Have(
					"appending after pairing gives the vector with time appended",
					"J ∘ K = A₁",
					Simp(Fwd(functions.ComposeApply)),
					appendCoordinate.Rw(),
					pair.Rw(),
					appended.Rw(),
					Simp(Fwd(pairs.Fst), Fwd(pairs.Snd)),
					Basic())
				appendAtX := b.Have(
					"appending time to x is continuous",
					"continuous_map(T, euclidean_topology(n + 1), A₁)",
					By(
						Normalized,
						composition,
						appendContinuous,
						At(continuous.Compose.Read(pairContinuous), packedSpace, J)))
				landing := b.Have(
					"this appended vector lies in N on the unit interval",
					"∀t:real. t ∈ ⋃T ⇒ A₁(t) ∈ N",
					Derive(func(c *Argument) {
						t := c.FixAs[Real]("t")
						inTime := c.Assume()
						bounds := c.Have(
							"the time lies between zero and one",
							"&0 ≤ t ∧ t ≤ &1",
							By(Normalized, inTime, interval, carrier, real_topology.ClosedIntervalMembership.At(t, zero, one)))
						c.Show(
							"the unit-time cylinder lies in N",
							By(Normalized, inU, bounds, appended, data[1].At(x, t)))
					}))
				intoN := b.Have(
					"appending time to x is continuous into the subspace N",
					"continuous_map(T, subtopology(euclidean_topology(n + 1), N), A₁)",
					By(landing, appendAtX, continuous.IntoSubtopology.At(T, packedSpace, appending, N)))
				composed := b.Have(
					"the contraction composed with appending time is continuous",
					"continuous_map(T, euclidean_topology(n), h ∘ A₁)",
					By(hContinuous, At(continuous.Compose.Read(intoN), space, h)))
				formula := b.Have(
					"the composition evaluates the contraction at the appended vector",
					"h ∘ A₁ = (λt:real. h(A₁(t)))",
					Funext(),
					Simp(Fwd(functions.ComposeApply)),
					Basic())
				b.Show(
					"the trajectory has this continuous composition as its formula",
					By(Normalized, appended, formula, composed))
			}))
		connectedTraces := a.Have(
			"every trajectory image is connected",
			"∀x:(num → real). x ∈ U ⇒ connected_in(euclidean_topology(n), «trace»(x))",
			Derive(func(b *Argument) {
				x := b.FixAs[vector]("x")
				inU := b.Assume()
				continuousTrace := b.Have(
					"the trajectory of x is continuous",
					"continuous_map(T, euclidean_topology(n), «trajectory»(n, h, x))",
					By(inU, trajectories.At(x)))
				b.Show(
					"the continuous image of I is connected",
					By(timeConnected, At(continuous.ImageConnected.Read(continuousTrace), I)))
			}))
		endpoints := a.Have(
			"zero and one belong to the time interval",
			"&0 ∈ I ∧ &1 ∈ I",
			interval.Rw(),
			Simp(Fwd(real_topology.ClosedIntervalMembership)),
			ByArith())
		traceEnds := a.Have(
			"each trajectory image contains its endpoints p and x",
			"∀x:(num → real). x ∈ U ⇒ p ∈ «trace»(x) ∧ x ∈ «trace»(x)",
			Derive(func(b *Argument) {
				x := b.FixAs[vector]("x")
				inU := b.Assume()
				b.Show(
					"evaluate at time zero and time one",
					BySets(inU, endpoints, data[4].At(x)))
			}))
		traceInside := a.Have(
			"each trajectory image stays within U",
			"∀x:(num → real). x ∈ U ⇒ «trace»(x) ⊆ U",
			Derive(func(b *Argument) {
				x := b.FixAs[vector]("x")
				inU := b.Assume()
				values := b.Have(
					"the homotopy takes values in U throughout the interval",
					"∀t:real. t ∈ I ⇒ «trajectory»(n, h, x, t) ∈ U",
					Derive(func(c *Argument) {
						t := c.FixAs[Real]("t")
						inTime := c.Assume()
						inN := c.Have(
							"the point with time appended lies in N",
							"«append»(n, x, t) ∈ N",
							By(
								Normalized,
								data[1].At(x, t),
								inU,
								inTime,
								interval,
								real_topology.ClosedIntervalMembership.At(t, zero, one)))
						c.Show(
							"apply the homotopy's range condition",
							By(inN, data[3].At(c.TermAs[vector]("«append»(n, x, t)"))))
					}))
				b.Show(
					"the image consists of those values",
					BySets(values))
			}))
		C, traces := a.LetAs[Set[Set[vector]]](
			"C", "{S:set(num → real) | ∃x:(num → real). x ∈ U ∧ S = «trace»(x)}")
		from := a.Have(
			"each member of C is a trajectory image",
			"∀S:set(num → real). S ∈ C ⇒ ∃x:(num → real). x ∈ U ∧ S = «trace»(x)",
			BySets(traces))
		components := a.Have(
			"the members of C are connected, contain p, and lie in U",
			"∀S:set(num → real). S ∈ C ⇒ connected_in(euclidean_topology(n), S) ∧ p ∈ S ∧ S ⊆ U",
			Derive(func(b *Argument) {
				S := b.FixAs[Set[vector]]("S")
				inC := b.Assume()
				x, trace := b.ObtainAs[vector](
					"take the point whose trajectory image is S",
					"∃x:(num → real). x ∈ U ∧ S = «trace»(x)",
					By(inC, from.At(S)))
				b.Show(
					"apply the properties of the trajectory image of x",
					By(Normalized, trace, connectedTraces.At(x), traceEnds.At(x), traceInside.At(x)))
			}))
		common := a.Have(
			"all images meet at p",
			"p ∈ ⋂C",
			BySets(components))
		nonempty := a.Have(
			"the intersection is nonempty",
			"⋂C ≠ ∅",
			BySets(common))
		subset := a.Have(
			"the union of the images is contained in U",
			"⋃C ⊆ U",
			BySets(components))
		covers := a.Have(
			"every point of U is in the union of the images",
			"U ⊆ ⋃C",
			Simp(Fwd(set_basic.SubsetDef)),
			Derive(func(b *Argument) {
				x := b.FixAs[vector]("x")
				inU := b.Assume()
				S := b.TermAs[Set[vector]]("«trace»(x)")
				member := b.Have(
					"the trajectory image of x occurs in C",
					"«trace»(x) ∈ C",
					traces.Rw(),
					Simp(
						Fwd(set_basic.SetComprehensionDef),
						Fwd(set_basic.ComprehensionSpecDef),
						Fwd(set_basic.SetMemberDef)),
					Derive(func(c *Argument) {
						c.Take(S)
						image := c.Have(
							"x has the indicated trajectory image",
							"∃y:(num → real). y ∈ U ∧ «trace»(x) = «trace»(y)",
							Derive(func(d *Argument) {
								d.Take(x)
								d.Show(
									"use x itself",
									By(inU))
							}))
						c.Show(
							"the indicated image is a member",
							By(image, set_basic.SetMemberDef))
					}))
				inTrace := b.Have(
					"x is the endpoint of its trajectory image",
					"x ∈ «trace»(x)",
					By(inU, traceEnds.At(x)))
				b.Show(
					"x belongs to the union",
					BySets(member, inTrace, set_order.MemberSubsetUnions.At(C, S)))
			}))
		union := a.Have(
			"the union of the trajectory images is U",
			"⋃C = U",
			BySets(subset, covers))
		connectedMembers := a.Have(
			"every member of C is connected",
			"∀S:set(num → real). S ∈ C ⇒ connected_in(euclidean_topology(n), S)",
			By(components))
		a.Show(
			"the union of the connected images through p is connected",
			By(Normalized, union, nonempty, connectedMembers, connected.ConnectedUnions.At(space, C)))
	}),
})}

// ChartImageConnected — connectedness of an open set's chart image
// transfers through the restricted chart homeomorphism.
var ChartImageConnected = chartImageConnectedThm{family.Add(registry.ProofEntry{
	Name: "ChartImageConnected",
	Key:  "prop_92ef9ad87247775a",
	Build: family.Theorem(Statement{
		Binders: "∀M:smooth_manifold_on(A). ∀e:prod(set(A), A → num → real). ∀V:set(A).",
		Hypotheses: []string{
			"compatible_chart(M, e) ∧ " +
				"V ∈ M.topology ∧ " +
				"V ⊆ fst(e) ∧ " +
				"connected_in(euclidean_topology(M.dim), image(snd(e), V))",
		},
		Conclusion: "connected_in(M.topology, V)",
	}, func(
		a *Argument,
		manifold Fact,
		e *Expr[Prod[Set[A], Fun2[A, Nat, Real]]],
		V *Expr[Set[A]],
		h Fact,
	) {
		type vector = Fun[Nat, Real]
		type chart = Prod[Set[A], Fun2[A, Nat, Real]]
		parts := a.Conjuncts(
			h,
			"e is compatible",
			"V is open",
			"V lies in the chart domain",
			"the image of V is connected")
		compatible, openV, inside, connectedImage := parts[0], parts[1], parts[2], parts[3]
		M := a.TermAs[ManifoldOps[A]]("M")
		n := a.TermAs[Nat]("M.dim")
		ambient := a.TermAs[Set[Set[A]]]("M.topology")
		coordinates := a.TermAs[Set[Set[vector]]]("euclidean_topology(M.dim)")
		f := a.TermAs[Fun[A, vector]]("snd(e)")
		restricted := a.TermAs[chart]("(V, snd(e))")
		compatibility := a.Have(
			"e restricts to a compatible chart on V",
			"compatible_chart(M, (V, snd(e)))",
			By(
				compatible,
				openV,
				inside,
				smooth_manifold.SmoothManifoldAtlas.Read(manifold),
				smooth_manifold.CompatibleChartRestrict.At(M, e, V)))
		chartOnV := a.Have(
			"the restricted chart is a manifold chart",
			"manifold_chart⟨M.dim⟩(M.topology, (V, snd(e)))",
			By(compatibility, smooth_manifold.CompatibleChartIsChart.At(M, restricted)))
		O, image := a.LetAs[Set[vector]]("O", "image(snd(e), V)")
		T, tDef := a.LetAs[Set[Set[A]]]("T", "subtopology(M.topology, V)")
		S, sDef := a.LetAs[Set[Set[vector]]]("S", "subtopology(euclidean_topology(M.dim), O)")
		homeomorphism := a.Have(
			"the chart gives a homeomorphism of the two subspaces",
			"homeomorphic_map(T, S, snd(e))",
			By(

				chartOnV,
				image,
				tDef,
				sDef,
				smooth_manifold.ChartDef.At(n, ambient, restricted),
				pairs.Fst,
				pairs.Snd))
		homeomorphic := a.Have(
			"the two subspaces are homeomorphic",
			"homeomorphic(T, S)",
			Simp(Fwd(continuous.HomeomorphicDef)),
			Derive(func(b *Argument) {
				b.Take(f)
				b.Show(
					"use the restricted chart map",
					By(homeomorphism))
			}))
		openO := a.Have(
			"the image of the restricted chart is open",
			"O ∈ euclidean_topology(M.dim)",
			By(chartOnV, image, smooth_manifold.ChartDef.At(n, ambient, restricted), pairs.Fst, pairs.Snd))
		source := a.Have(
			"the source subspace has carrier V",
			"⋃T = V",
			By(
				Normalized,
				tDef,
				openV,
				smooth_manifold.SmoothManifoldTopology.Read(manifold),
				topological_space.SubtopologySpaceOfOpen.At(ambient, V)))
		target := a.Have(
			"the target subspace has carrier O",
			"⋃S = O",
			By(
				Normalized,
				sDef,
				openO,
				euclidean_topology.EuclideanTopology.At(n),
				topological_space.SubtopologySpaceOfOpen.At(coordinates, O)))
		targetConnected := a.Have(
			"the chart image is connected in its subspace",
			"connected_in(S, ⋃S)",
			By(
				Normalized,
				sDef,
				target,
				connectedImage,
				set_order.SubsetRefl.At(O),
				connected.ConnectedInSubtopology.At(coordinates, O, O)))
		sourceConnected := a.Have(
			"the chart homeomorphism transfers connectedness to V",
			"connected_in(T, V)",
			By(Normalized, source, homeomorphic, targetConnected, continuous.HomeomorphicConnected.At(T, S)))
		a.Show(
			"connectedness holds in the manifold topology",
			By(
				Normalized,
				tDef,
				sourceConnected,
				set_order.SubsetRefl.At(V),
				connected.ConnectedInSubtopology.At(ambient, V, V)))
	}),
})}

// ChordGoodIntersection — a nonempty finite intersection of chord-stable
// opens inherits chord stability. A minimizer chart from any one of the
// opens supplies the contraction of the intersection and its connectedness.
var ChordGoodIntersection = chordGoodIntersectionThm{family.Add(registry.ProofEntry{
	Name: "ChordGoodIntersection",
	Key:  "prop_f17c5b7aea4b0d4b",
	Build: family.Theorem(Statement{
		Binders: "∀M:smooth_manifold_on(A). " +
			"∀ρ:(num → A → real). " +
			"∀c:(num → prod(set(A), A → num → real)). " +
			"∀𝒱:set(set(A)).",
		Hypotheses: []string{
			"chart_partition(M, ρ, c) ∧ " +
				"𝒱 ⊆ M.topology ∧ " +
				"finite(𝒱) ∧ " +
				"𝒱 ≠ ∅ ∧ " +
				"⋂𝒱 ≠ ∅ ∧ " +
				"(∀B:set(A). B ∈ 𝒱 ⇒ «charted set»(M, ρ, c, B) ∧ «chord stable»(M, ρ, c, B))",
		},
		Conclusion: "connected_in(M.topology, ⋂𝒱) ∧ " +
			"(∃e:prod(set(A), A → num → real). " +
			"    compatible_chart(M, e) ∧ ⋂𝒱 ⊆ fst(e) ∧ vec_smoothly_contractible⟨M.dim⟩(image(snd(e), ⋂𝒱)))",
		Abbrev: Abbrev{
			{Name: "chord stable", Text: "λM:manifold_ops(A). " +
				"λρ:(num → A → real). " +
				"λc:(num → prod(set(A), A → num → real)). " +
				"λB:set(A). " +
				"∀p q:A. " +
				"∀s:real. " +
				"    p ∈ B ∧ q ∈ B ∧ &0 ≤ s ∧ s ≤ &1 ⇒ chord_minimizer(M, ρ, c, p, q, s) ∈ B"},
			{Name: "charted set", Text: "λM:manifold_ops(A). " +
				"λρ:(num → A → real). " +
				"λc:(num → prod(set(A), A → num → real)). " +
				"λB:set(A). " +
				"∃W:set(A). " +
				"∃e:prod(set(A), A → num → real). " +
				"    B ⊆ W ∧ «minimizer chart»(M, ρ, c, W, e)"},
		},
	}, func(a *Argument, manifold Fact, ρ *Arrow2[Nat, A, Real],
		c *Arrow[Nat, Prod[Set[A], Fun2[A, Nat, Real]]], 𝒱 *Expr[Set[Set[A]]], h Fact,
	) {
		type chart = Prod[Set[A], Fun2[A, Nat, Real]]
		type vector = Fun[Nat, Real]
		M := a.TermAs[ManifoldOps[A]]("M")
		n := a.TermAs[Nat]("M.dim")
		ambient := a.TermAs[Set[Set[A]]]("M.topology")
		parts := a.Conjuncts(
			h,
			"the weights form a chart partition",
			"the sets are open",
			"the family is finite",
			"the family is nonempty",
			"the intersection is nonempty",
			"each set is chord-stable in a minimizer chart")
		partition, allOpen, finite, someSet, nonempty, charted :=
			parts[0], parts[1], parts[2], parts[3], parts[4], parts[5]
		V, intersection := a.LetAs[Set[A]]("V", "⋂𝒱")
		open := a.Have(
			"the finite nonempty intersection V is open",
			"V ∈ M.topology",
			By(
				Normalized,
				intersection,
				allOpen,
				finite,
				someSet,
				smooth_manifold.SmoothManifoldTopology.Read(manifold),
				At(topological_space.IntersOpen, ambient, 𝒱)))
		B, member := a.ObtainAs[Set[A]](
			"take one open set B in the family",
			"∃B:set(A). B ∈ 𝒱",
			BySets(someSet))
		W, e, region := a.Obtain2As[Set[A], chart](
			"use a minimizer chart containing B",
			"«charted set»(M, ρ, c, B)",
			By(member, charted.At(B)))
		inW := a.Have(
			"the intersection lies in the chart region W",
			"V ⊆ W",
			BySets(intersection, member, region))
		inChart := a.Have(
			"V lies in the domain of the compatible chart e",
			"V ⊆ fst(e) ∧ compatible_chart(M, e)",
			BySets(inW, region))
		stable := a.Have(
			"every member of the family is chord-stable",
			"∀B:set(A). B ∈ 𝒱 ⇒ «chord stable»(M, ρ, c, B)",
			By(charted))
		invariant := a.Have(
			"the intersection is preserved by the same chord minimizer",
			"«chord stable»(M, ρ, c, V)",
			Derive(func(b *Argument) {
				p := b.FixAs[A]("p")
				q := b.FixAs[A]("q")
				s := b.FixAs[Real]("s")
				endpoints := b.Assume()
				members := b.Have(
					"each member of the family contains the minimizing point",
					"∀E:set(A). E ∈ 𝒱 ⇒ chord_minimizer(M, ρ, c, p, q, s) ∈ E",
					Derive(func(d *Argument) {
						E := d.FixAs[Set[A]]("E")
						member := d.Assume()
						inB := d.Have(
							"both endpoints lie in E",
							"p ∈ E ∧ q ∈ E",
							BySets(intersection, endpoints, member))
						d.Show(
							"chord stability of E keeps the minimizer in E",
							By(member, endpoints, inB, stable.At(E, p, q, s)))
					}))
				b.Show(
					"the minimizing point therefore belongs to V",
					BySets(intersection, members))
			}))
		contractible := a.Have(
			"the coordinate image of V is smoothly contractible",
			"vec_smoothly_contractible⟨M.dim⟩(image(snd(e), V))",
			By(
				partition,
				open,
				nonempty,
				inW,
				region,
				invariant,
				At(ChordInvariantContractible, M, ρ, c, V, W, e)))
		openImage := a.Have(
			"the coordinate image is open",
			"image(snd(e), V) ∈ euclidean_topology(M.dim)",
			By(
				open,
				inChart,
				smooth_manifold.CompatibleChartIsChart.At(M, e),
				smooth_manifold.ChartOpenImage.At(n, ambient, e, V)))
		connectedImage := a.Have(
			"the smooth contraction makes the coordinate image connected",
			"connected_in(euclidean_topology(M.dim), image(snd(e), V))",
			By(
				openImage,
				contractible,
				At(SmoothContractibleConnected, n, a.TermAs[Set[vector]]("image(snd(e), V)"))))
		a.Show(
			"the intersection is connected and contracts in e",
			SplitConj(
				Case(
					"connectedness transfers through the chart",
					By(manifold, open, inChart, connectedImage, At(ChartImageConnected, M, e, V))),
				Case(
					"the chart e carries the contraction",
					Derive(func(b *Argument) {
						b.Take(e)
						b.Show(
							"e charts the intersection with smoothly contractible image",
							By(inChart, contractible))
					}))))
	}),
})}

// ChordGoodCover — a family of open sets that share a chord minimizer
// and each lie in a chart for it is a smooth good cover of its union
// when all its members are preserved by that minimizer.
var ChordGoodCover = chordGoodCoverThm{family.Add(registry.ProofEntry{
	Name: "ChordGoodCover",
	Key:  "prop_8da49e4d7523e7e2",
	Build: family.Theorem(Statement{
		Binders: "∀M:smooth_manifold_on(A). " +
			"∀ρ:(num → A → real). " +
			"∀c:(num → prod(set(A), A → num → real)). " +
			"∀𝒟:set(set(A)).",
		Hypotheses: []string{
			"chart_partition(M, ρ, c) ∧ " +
				"𝒟 ⊆ M.topology ∧ " +
				"(∀B:set(A). B ∈ 𝒟 ⇒ «charted set»(M, ρ, c, B) ∧ «chord stable»(M, ρ, c, B))",
		},
		Conclusion: "smooth_good_cover(M, ⋃𝒟, 𝒟)",
		Abbrev: Abbrev{
			{Name: "chord stable", Text: "λM:manifold_ops(A). " +
				"λρ:(num → A → real). " +
				"λc:(num → prod(set(A), A → num → real)). " +
				"λB:set(A). " +
				"∀p q:A. " +
				"∀s:real. " +
				"    p ∈ B ∧ q ∈ B ∧ &0 ≤ s ∧ s ≤ &1 ⇒ chord_minimizer(M, ρ, c, p, q, s) ∈ B"},
			{Name: "charted set", Text: "λM:manifold_ops(A). " +
				"λρ:(num → A → real). " +
				"λc:(num → prod(set(A), A → num → real)). " +
				"λB:set(A). " +
				"∃W:set(A). " +
				"∃e:prod(set(A), A → num → real). " +
				"    B ⊆ W ∧ «minimizer chart»(M, ρ, c, W, e)"},
		},
	}, func(a *Argument, manifold Fact, ρ *Arrow2[Nat, A, Real],
		c *Arrow[Nat, Prod[Set[A], Fun2[A, Nat, Real]]], _ *Expr[Set[Set[A]]], h Fact,
	) {
		M := a.TermAs[ManifoldOps[A]]("M")
		parts := a.Conjuncts(
			h,
			"the weights form a chart partition",
			"the members of the family are open",
			"every member is chord-stable in a minimizer chart")
		intersections := a.Have(
			"each nonempty finite intersection is connected and contracts in a chart",
			Statement{
				Binders:    "∀𝒱:set(set(A)).",
				Hypotheses: []string{"finite(𝒱) ∧ 𝒱 ≠ ∅ ∧ 𝒱 ⊆ 𝒟 ∧ ⋂𝒱 ≠ ∅"},
				Conclusion: "connected_in(M.topology, ⋂𝒱) ∧ " +
					"(∃e:prod(set(A), A → num → real). " +
					"    compatible_chart(M, e) ∧ ⋂𝒱 ⊆ fst(e) ∧ vec_smoothly_contractible⟨M.dim⟩(image(snd(e), ⋂𝒱)))",
			},
			Derive(func(b *Argument) {
				𝒱 := b.FixAs[Set[Set[A]]]("𝒱")
				family := b.Assume()
				open := b.Have(
					"the subfamily consists of open sets",
					"𝒱 ⊆ M.topology",
					BySets(family, parts[1]))
				stable := b.Have(
					"the subfamily shares the chord-stability and chart properties",
					"∀B:set(A). B ∈ 𝒱 ⇒ «charted set»(M, ρ, c, B) ∧ «chord stable»(M, ρ, c, B)",
					By(family, parts[2], set_basic.SubsetDef))
				b.Show(
					"apply the chord-stable intersection theorem",
					By(manifold, family, parts[0], open, stable, At(ChordGoodIntersection, M, ρ, c, 𝒱)))
			}))
		a.Show(
			"the family is a good cover of its union",
			Simp(Fwd(SmoothGoodCoverDef)),
			By(parts[1], intersections))
	}),
})}

// OpenGoodCoverAmbient — a good cover of an open submanifold is a good
// cover of that open set in the ambient manifold, using the same charts
// and the same finite intersections.
var OpenGoodCoverAmbient = openGoodCoverAmbientThm{family.Add(registry.ProofEntry{
	Name: "OpenGoodCoverAmbient",
	Key:  "prop_b4b4efe233366d75",
	Build: family.Theorem(Statement{
		Binders:    "∀M:smooth_manifold_on(A). ∀U:set(A). ∀𝒟:set(set(A)).",
		Hypotheses: []string{"U ∈ M.topology ∧ smooth_good_cover(open_submanifold(M, U), U, 𝒟)"},
		Conclusion: "smooth_good_cover(M, U, 𝒟)",
	}, func(a *Argument, manifold Fact, U *Expr[Set[A]], _ *Expr[Set[Set[A]]], h Fact) {
		type chart = Prod[Set[A], Fun2[A, Nat, Real]]
		M := a.TermAs[ManifoldOps[A]]("M")
		ambient := a.TermAs[Set[Set[A]]]("M.topology")
		_, submanifold := a.LetAs[ManifoldOps[A]]("N", "open_submanifold(M, U)")
		parts := a.Conjuncts(
			h,
			"U is open in M",
			"the sets form a smooth good cover in N")
		open, cover := parts[0], parts[1]
		topology := a.Have(
			"the topology on N is the subspace topology",
			"N.topology = subtopology(M.topology, U)",
			submanifold.Rw(),
			Simp(Fwd(smooth_manifold.OpenSubmanifoldDef), Fwd(smooth_manifold.ManifoldTopologyDef)),
			Refl())
		dimension := a.Have(
			"the open submanifold has the ambient dimension",
			"N.dim = M.dim",
			submanifold.Rw(),
			Simp(Fwd(smooth_manifold.OpenSubmanifoldDef), Fwd(smooth_manifold.ManifoldDimDef)),
			Refl())
		conditions := a.Conjuncts(
			a.Unfolded(cover, SmoothGoodCoverDef),
			"the cover sets are open in N",
			"the cover has union U",
			"every finite nonempty intersection is connected and contracts in a compatible chart of N")
		openInM := a.Have(
			"every open of N is open in the ambient manifold",
			"∀B:set(A). B ∈ N.topology ⇒ B ∈ M.topology",
			Derive(func(b *Argument) {
				B := b.FixAs[Set[A]]("B")
				openB := b.Assume()
				b.Show(
					"an open of the open subspace is open in M",
					By(
						Normalized,
						topology,
						open,
						openB,
						smooth_manifold.SmoothManifoldTopology.Read(manifold),
						At(topological_space.OpenInOpenSubtopology, ambient, U, B)))
			}))
		ambientOpens := a.Have(
			"the cover sets are open in M",
			"𝒟 ⊆ M.topology",
			BySets(openInM, conditions[0]))
		intersections := a.Have(
			"the finite nonempty intersections satisfy the ambient good-cover conditions",
			Statement{
				Binders:    "∀𝒱:set(set(A)).",
				Hypotheses: []string{"finite(𝒱) ∧ 𝒱 ≠ ∅ ∧ 𝒱 ⊆ 𝒟 ∧ ⋂𝒱 ≠ ∅"},
				Conclusion: "connected_in(M.topology, ⋂𝒱) ∧ " +
					"(∃e:prod(set(A), A → num → real). " +
					"    compatible_chart(M, e) ∧ ⋂𝒱 ⊆ fst(e) ∧ vec_smoothly_contractible⟨M.dim⟩(image(snd(e), ⋂𝒱)))",
			},
			Derive(func(b *Argument) {
				𝒱 := b.FixAs[Set[Set[A]]]("𝒱")
				nonempty := b.Assume()
				V := b.TermAs[Set[A]]("⋂𝒱")
				inside := b.Have(
					"the intersection lies in U",
					"⋂𝒱 ⊆ U",
					BySets(nonempty, conditions[1]))
				connectedInN := b.Have(
					"the intersection is connected in the submanifold",
					"connected_in(N.topology, ⋂𝒱)",
					By(nonempty, conditions[2].At(𝒱)))
				e, charted := b.ObtainAs[chart](
					"take the chart in which the intersection contracts",
					"∃e:prod(set(A), A → num → real). "+
						"    compatible_chart(N, e) ∧ ⋂𝒱 ⊆ fst(e) ∧ vec_smoothly_contractible⟨N.dim⟩(image(snd(e), ⋂𝒱))",
					By(nonempty, conditions[2].At(𝒱)))
				ambientChart := b.Have(
					"the submanifold chart is compatible in M",
					"compatible_chart(M, e)",
					By(
						Normalized,
						submanifold,
						open,
						charted,
						smooth_manifold.SmoothManifoldAtlas.Read(manifold),
						smooth_manifold.OpenCompatibleChart.At(M, U, e)))
				b.Show(
					"the intersection is connected in M and retains its chart contraction",
					SplitConj(
						Case(
							"connectedness transfers from the subspace",
							By(Normalized, topology, inside, connectedInN, connected.ConnectedInSubtopology.At(ambient, U, V))),
						Case(
							"the same chart works in the ambient dimension",
							Derive(func(d *Argument) {
								d.Take(e)
								d.Show(
									"use the original contraction in the compatible chart",
									By(Normalized, ambientChart, dimension, charted))
							}))))
			}))
		a.Show(
			"the family is a smooth good cover of U in M",
			Simp(Fwd(SmoothGoodCoverDef)),
			By(ambientOpens, conditions[1], intersections))
	}),
})}

// CountableSmoothGoodCover — every open cover of an open set admits a
// countable smooth good refinement. Compactness permits a finite choice.
var CountableSmoothGoodCover = countableSmoothGoodCoverThm{family.Add(registry.ProofEntry{
	Name: "CountableSmoothGoodCover",
	Key:  "prop_b9be5c2b82e424d",
	Build: family.Theorem(Statement{
		Binders:    "∀M:smooth_manifold_on(A). ∀U:set(A). ∀𝒞:set(set(A)).",
		Hypotheses: []string{"U ∈ M.topology", "𝒞 ⊆ M.topology", "U ⊆ ⋃𝒞"},
		Conclusion: "∃𝒮:set(set(A)). " +
			"    smooth_good_cover(M, U, 𝒮) ∧ " +
			"    countable(𝒮) ∧ " +
			"    (∀V:set(A). V ∈ 𝒮 ⇒ ∃C:set(A). C ∈ 𝒞 ∧ V ⊆ C) ∧ " +
			"    (compact_in(M.topology, U) ⇒ finite(𝒮))",
		Abbrev: Abbrev{
			{Name: "chord stable", Text: "λM:manifold_ops(A). " +
				"λρ:(num → A → real). " +
				"λc:(num → prod(set(A), A → num → real)). " +
				"λB:set(A). " +
				"∀p q:A. " +
				"∀s:real. " +
				"    p ∈ B ∧ q ∈ B ∧ &0 ≤ s ∧ s ≤ &1 ⇒ chord_minimizer(M, ρ, c, p, q, s) ∈ B"},
			{Name: "charted set", Text: "λM:manifold_ops(A). " +
				"λρ:(num → A → real). " +
				"λc:(num → prod(set(A), A → num → real)). " +
				"λB:set(A). " +
				"∃W:set(A). " +
				"∃e:prod(set(A), A → num → real). " +
				"    B ⊆ W ∧ «minimizer chart»(M, ρ, c, W, e)"},
		},
	}, func(
		a *Argument,
		manifold Fact,
		U *Expr[Set[A]],
		_ *Expr[Set[Set[A]]],
		openU, openCover, covers Fact,
	) {
		type chart = Prod[Set[A], Fun2[A, Nat, Real]]
		M := a.TermAs[ManifoldOps[A]]("M")
		ambient := a.TermAs[Set[Set[A]]]("M.topology")
		nonempty := a.Unless(
			a.Term("U = ∅"),
			"the empty family is a finite smooth good cover of the empty open set",
			Derive(func(b *Argument) {
				empty := b.Hyp("U = ∅")
				family := b.TermAs[Set[Set[A]]]("∅")
				b.Take(family)
				finite := b.Have(
					"the empty family is finite",
					"finite(∅⟨A:set(A)⟩)",
					By(finite_set.FiniteRules.Inst[Set[A]]()))
				countable := b.Have(
					"the empty family is countable",
					"countable(∅⟨A:set(A)⟩)",
					By(finite, cardinal.FiniteCountable.At(family)))
				good := b.Have(
					"the empty family is a good cover",
					"smooth_good_cover(M, U, ∅⟨A:set(A)⟩)",
					Simp(Fwd(SmoothGoodCoverDef)),
					BySets(empty))
				b.Show(
					"there are no cover members requiring refinement",
					BySets(good, countable, finite))
			}))
		N, submanifold := a.LetAs[ManifoldOps[A]]("N", "open_submanifold(M, U)")
		manifoldN := a.Have(
			"the open submanifold N is smooth",
			"smooth_manifold_on(N)",
			By(Normalized, submanifold, manifold, openU, smooth_manifold.OpenSubmanifold.At(M, U)))
		inside := a.Have(
			"U lies in the ambient manifold",
			"U ⊆ ⋃M.topology",
			BySets(openU))
		carrier := a.Have(
			"the carrier of N is U",
			"⋃N.topology = U",
			By(Normalized, submanifold, inside, smooth_manifold.OpenSubmanifoldSpace.At(M, U)))
		topology := a.Have(
			"N carries the subspace topology on U",
			"N.topology = subtopology(M.topology, U)",
			submanifold.Rw(),
			Simp(Fwd(smooth_manifold.OpenSubmanifoldDef), Fwd(smooth_manifold.ManifoldTopologyDef)),
			Refl())
		ρ, c, partition := a.Obtain2As[Fun2[Nat, A, Real], Fun[Nat, chart]](
			"choose a chart partition of N",
			"∃ρ:(num → A → real). ∃c:(num → prod(set(A), A → num → real)). chart_partition(N, ρ, c)",
			By(Normalized, manifoldN, carrier, nonempty, At(ChartPartitionExists, N)))
		_, balls := a.LetAs[Set[Set[A]]]("D", "{B:set(A) | "+
			"    B ∈ N.topology ∧ "+
			"    (∃C:set(A). C ∈ 𝒞 ∧ B ⊆ C) ∧ "+
			"    «charted set»(N, ρ, c, B) ∧ "+
			"    «chord stable»(N, ρ, c, B)}")
		atEveryPoint := a.Have(
			"every point of U has a chord-stable refining neighborhood",
			"∀x:A. x ∈ U ⇒ ∃B:set(A). B ∈ D ∧ x ∈ B",
			Derive(func(b *Argument) {
				x := b.FixAs[A]("x")
				inU := b.Assume()
				C, containing := b.ObtainAs[Set[A]](
					"choose an open cover member C containing x",
					"∃C:set(A). C ∈ 𝒞 ∧ x ∈ C",
					BySets(inU, covers))
				openC := b.Have(
					"the member C is open in M",
					"C ∈ M.topology",
					BySets(containing, openCover))
				trace := b.TermAs[Set[A]]("C ∩ U")
				openTrace := b.Have(
					"the trace of C is open in N",
					"C ∩ U ∈ N.topology",
					By(Normalized, topology, openC, topological_space.OpenInSubtopology.At(ambient, U, trace)))
				inTrace := b.Have(
					"x lies in the trace",
					"x ∈ C ∩ U",
					BySets(inU, containing))
				B, W, e, ball := b.Obtain3As[Set[A], Set[A], chart](
					"take a small chord ball around x inside the trace",
					"∃B W:set(A). ∃e:prod(set(A), A → num → real). "+
						"    B ∈ N.topology ∧ "+
						"    x ∈ B ∧ "+
						"    B ⊆ C ∩ U ∧ "+
						"    B ⊆ W ∧ "+
						"    «minimizer chart»(N, ρ, c, W, e) ∧ "+
						"    «chord stable»(N, ρ, c, B)",
					By(partition, openTrace, inTrace, At(ChordConvexNeighbourhood, N, ρ, c, trace, x)))
				refines := b.Have(
					"B refines the original cover",
					"∃C:set(A). C ∈ 𝒞 ∧ B ⊆ C",
					Derive(func(d *Argument) {
						d.Take(C)
						d.Show(
							"B lies in the chosen member C",
							BySets(ball, containing))
					}))
				charted := b.Have(
					"B lies in a minimizer chart region",
					"«charted set»(N, ρ, c, B)",
					Derive(func(d *Argument) {
						d.Take(W)
						d.Take(e)
						d.Show(
							"use the minimizer chart of the ball",
							By(ball))
					}))
				member := b.Have(
					"B is one of the refining neighborhoods",
					"B ∈ D",
					BySets(balls, refines, charted, ball))
				b.Take(B)
				b.Show(
					"B is a member of D containing x",
					By(member, ball))
			}))
		coverD := a.Have(
			"D covers U",
			"U ⊆ ⋃D",
			BySets(atEveryPoint))
		openD := a.Have(
			"the refining neighborhoods are open in N",
			"D ⊆ N.topology",
			BySets(balls))
		unionD := a.Have(
			"the union of the refining neighborhoods is U",
			"⋃D = U",
			BySets(openD, coverD, carrier))
		ambientOpen := a.Have(
			"the opens of N are open in M",
			"∀B:set(A). B ∈ N.topology ⇒ B ∈ M.topology",
			Derive(func(b *Argument) {
				B := b.FixAs[Set[A]]("B")
				openB := b.Assume()
				b.Show(
					"the ambient open-subspace law applies",
					By(
						Normalized,
						topology,
						openB,
						openU,
						smooth_manifold.SmoothManifoldTopology.Read(manifold),
						At(topological_space.OpenInOpenSubtopology, ambient, U, B)))
			}))
		ambientD := a.Have(
			"the refining neighborhoods are open in M",
			"D ⊆ M.topology",
			BySets(ambientOpen, openD))
		subspace := a.TermAs[Set[Set[A]]]("N.topology")
		S, subcover := a.ObtainAs[Set[Set[A]]](
			"choose a subcover that is countable and finite if U is compact",
			"∃S:set(set(A)). S ⊆ D ∧ U ⊆ ⋃S ∧ countable(S) ∧ (compact_in(M.topology, U) ⇒ finite(S))",
			Derive(func(b *Argument) {
				b.Cases(b.Term("compact_in(M.topology, U)"))
				b.When(
					"compactness gives a finite subcover",
					func(d *Argument, compactU Fact) {
						S, finite := d.ObtainAs[Set[Set[A]]](
							"choose the finite subcover of the ambient open cover",
							"∃S:set(set(A)). S ⊆ D ∧ finite(S) ∧ U ⊆ ⋃S",
							By(compactU, ambientD, coverD, compact.CompactInDef.At(ambient, U)))
						d.Take(S)
						d.Show(
							"the finite subcover is countable",
							By(finite, cardinal.FiniteCountable.At(S)))
					})
				b.Otherwise(
					"the second-countable submanifold is Lindelöf",
					func(d *Argument, noncompact Fact) {
						lindelof := d.Have(
							"N is Lindelöf",
							"lindelof_space(N.topology)",
							By(
								smooth_manifold.SmoothManifoldSecondCountable.Read(manifoldN),
								countability.SecondCountableImpLindelof.At(subspace)))
						S, countable := d.ObtainAs[Set[Set[A]]](
							"choose a countable subcover of N",
							"∃S:set(set(A)). S ⊆ D ∧ countable(S) ∧ U ⊆ ⋃S",
							By(Normalized, lindelof, carrier, openD, coverD, countability.LindelofSpaceDef.At(subspace)))
						d.Take(S)
						d.Show(
							"the countable subcover suffices when U is noncompact",
							By(noncompact, countable))
					})
			}))
		unionS := a.Have(
			"the selected subfamily still has union U",
			"⋃S = U",
			BySets(subcover, unionD))
		openS := a.Have(
			"the selected subfamily consists of opens in N",
			"S ⊆ N.topology",
			BySets(subcover, openD))
		stableS := a.Have(
			"the selected neighborhoods retain their charts and chord-stability",
			"∀B:set(A). B ∈ S ⇒ «charted set»(N, ρ, c, B) ∧ «chord stable»(N, ρ, c, B)",
			BySets(balls, subcover))
		refines := a.Have(
			"each selected neighborhood refines the original cover",
			"∀B:set(A). B ∈ S ⇒ ∃C:set(A). C ∈ 𝒞 ∧ B ⊆ C",
			BySets(balls, subcover))
		goodN := a.Have(
			"the selected neighborhoods form a smooth good cover of N",
			"smooth_good_cover(N, U, S)",
			By(manifoldN, partition, openS, unionS, stableS, At(ChordGoodCover, N, ρ, c, S)))
		goodM := a.Have(
			"the good cover is also a good cover of U in M",
			"smooth_good_cover(M, U, S)",
			By(Normalized, manifold, submanifold, openU, goodN, At(OpenGoodCoverAmbient, M, U, S)))
		a.Take(S)
		a.Show(
			"the cover meets the refinement and cardinality requirements",
			By(goodM, refines, subcover))
	}),
	Reading: "Bott–Tu's existence of good covers and their cofinality, with the weaker " +
		"good cover of SmoothGoodCoverDef: taking 𝒞 = {U}, every open set, the whole manifold " +
		"among them, has a countable good cover, finite when compact. A member of 𝒞 need not " +
		"lie inside U; the members of the refinement do, their union being U. U = ∅ takes 𝒮 = ∅.",
})}
