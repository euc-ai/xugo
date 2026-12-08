// Null images of strata on which successive coordinate partials vanish.

package vec_critical_point

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/real/real_order_ring"
	"github.com/euc-ai/xugo/library/proofs/real/real_ring"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/topology/metric_space"
	"github.com/euc-ai/xugo/library/proofs/vector/convex"
	"github.com/euc-ai/xugo/library/proofs/vector/euclidean"
	"github.com/euc-ai/xugo/library/proofs/vector/euclidean_topology"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_null"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_smooth"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_space"
	"github.com/euc-ai/xugo/library/registry"
)

// OrderedPartialFlatImageNull — where m(q + 1) exceeds n, the image of the
// points of U at which the ordered partials of f's coordinates of every
// positive order up to q vanish is null. Near each such point a compact convex
// ball carries the Taylor estimate of order q + 1, which makes the image of
// the stratum in the ball null; countably many of the balls cover the stratum.
var OrderedPartialFlatImageNull = orderedPartialFlatImageNullThm{family.Add(registry.ProofEntry{
	Name: "OrderedPartialFlatImageNull",
	Key:  "prop_12b99f3287f53c8",
	Build: family.Sections(Statement{
		Binders: "∀n m q:num. ∀U:set(num → real). ∀f:((num → real) → num → real).",
		Hypotheses: []string{
			"n < m * suc(q)",
			"U ∈ euclidean_topology(n)",
			"vec_smooth_map_on⟨n, m⟩(U, f)",
		},
		Conclusion: "vec_null_set⟨m⟩(image(f, «vanishingTo»(n, m, U, f, q)))",
	}, orderedPartialFlatImageNull),
})}

func orderedPartialFlatImageNull(ctx *Script, headline string) *GoalStackNode {
	neighborhood := flatCompactNeighborhood(ctx)
	majorant := flatFiniteMajorant(ctx)
	return ctx.Theorem(headline, func(
		a *Argument,
		n, m, q *Expr[Nat],
		U *Expr[Set[Fun[Nat, Real]]],
		f *Arrow2[Fun[Nat, Real], Nat, Real],
		given Fact,
	) {
		type point = Fun[Nat, Real]
		type word = Fun[Nat, Nat]
		type level = Fun2[word, point, Real]
		laws := a.Conjuncts(
			given,
			"the order and target dimension dominate the input dimension",
			"U is open",
			"f is smooth on U")
		order := a.TermAs[Nat]("suc(q)")
		S, flat := a.LetAs[Set[point]]("S", "«vanishingTo»(n, m, U, f, q)")
		smoothParts := a.Conjuncts(
			a.Unfolded(laws[2], vec_smooth.SmoothMapOnDef),
			"the smooth map sends U into the output space",
			"the coordinates of the smooth map are smooth on U")
		maps, coordinates := smoothParts[0], smoothParts[1]
		inside := a.Have(
			"the flat stratum is contained in U",
			"S ⊆ U",
			BySets(flat))
		inSpace := a.Have(
			"the flat stratum is in the Euclidean carrier",
			"S ⊆ ⋃euclidean_topology(n)",
			BySets(inside, laws[1], euclidean_topology.OpenSubsetSpace.At(n, U)))
		local := a.Have(
			"the image of the flat stratum is null in a neighborhood of every point",
			Statement{
				Binders:    "∀c:(num → real).",
				Hypotheses: []string{"c ∈ S"},
				Conclusion: "∃V:set(num → real). " +
					"    V ∈ euclidean_topology(n) ∧ c ∈ V ∧ vec_null_set⟨m⟩(image(f, S ∩ V))",
			},
			Derive(func(b *Argument) {
				c := b.FixAs[point]("c")
				member := b.Assume()
				inU := b.Have(
					"c is in the open domain",
					"c ∈ U",
					BySets(inside, member))
				_, _, _, ball := b.Obtain3(
					"take a compact convex ball inside U and an open ball inside it",
					"∃K V:set(num → real). ∃R:real. "+
						"    compact_in(euclidean_topology(n), K) ∧ "+
						"    K ⊆ U ∧ "+
						"    V ⊆ K ∧ "+
						"    V ∈ euclidean_topology(n) ∧ "+
						"    c ∈ V ∧ "+
						"    &0 < R ∧ "+
						"    (∀x:(num → real). x ∈ K ⇒ vec⟨n⟩(x) ∧ ‖x‖_n ≤ R) ∧ "+
						"    convex(K)",
					By(laws[1], inU, At(neighborhood, n, U, c)),
					Named("K", "V", "R"))
				K := b.TermAs[Set[point]]("K")
				V := b.TermAs[Set[point]]("V")
				R := b.TermAs[Real]("R")
				ballParts := b.Conjuncts(
					ball,
					"K is compact",
					"K lies in U",
					"the open ball lies in K",
					"V is open",
					"c belongs to V",
					"R is positive",
					"every point of K is a vector with norm at most R",
					"K is convex")
				P, pDef := b.LetAs[Fun2[Nat, Real, Bool]](
					"P", "λi:num. λb:real. ∀v:(num → num). "+
						"    (∀j:num. j < suc(q) ⇒ v(j) < n) ⇒ "+
						"    ∀y:(num → real). "+
						"        y ∈ K ⇒ |ordered_partial_derivative(λz:(num → real). f(z, i), suc(q), v, y)| ≤ b")
				coordinate := b.Have(
					"each output coordinate has a bound for its partials of order q + 1",
					"∀i:num. i < m ⇒ ∃b:real. &0 ≤ b ∧ P(i, b)",
					Derive(func(d *Argument) {
						i := d.FixAs[Nat]("i")
						below := d.Assume()
						g := d.TermAs[Fun[point, Real]]("λz:(num → real). f(z, i)")
						F := d.TermAs[level]("ordered_partial_derivative(λz:(num → real). f(z, i), suc(q))")
						tower := d.Conjuncts(
							vec_smooth.OrderedPartialTower.At(n, U, g),
							"partials of order q + 1 depend only on the first q + 1 letters",
							"along letters below n they are smooth, the coordinate being smooth")
						continuous := d.Have(
							"every active partial of order q + 1 is smooth, so continuous on U",
							Statement{
								Binders:    "∀v:(num → num).",
								Hypotheses: []string{"∀j:num. j < suc(q) ⇒ v(j) < n"},
								Conclusion: "vec_continuously_differentiable_on⟨n⟩(U, " +
									"    0, " +
									"    ordered_partial_derivative(λz:(num → real). f(z, i), suc(q), v))",
							},
							By(below, coordinates.At(i), tower[1].At(order), vec_smooth.SmoothOnDef))
						b, bound := d.ObtainAs[Real](
							"compactness gives a bound for all partials of order q + 1 of coordinate i",
							"∃b:real. "+
								"    &0 ≤ b ∧ "+
								"    (∀v:(num → num). ∀y:(num → real). "+
								"        (∀j:num. j < suc(q) ⇒ v(j) < n) ∧ y ∈ K ⇒ "+
								"        |ordered_partial_derivative(λz:(num → real). f(z, i), suc(q), v, y)| ≤ b)",
							By(
								ballParts[0],
								ballParts[1],
								tower[0].At(order),
								continuous,
								vec_smooth.PrefixFamilyCompactBound.At(n, order, U, K, F)),
							Named("b"))
						d.Take(b)
						d.Show(
							"interpret the bound through the coordinate property",
							By(pDef, bound))
					}))
				monotone := b.Have(
					"a larger value preserves the coordinate bound",
					"∀i:num. ∀a b:real. i < m ∧ P(i, a) ∧ a ≤ b ⇒ P(i, b)",
					Derive(func(d *Argument) {
						d.FixAs[Nat]("i")
						d.FixAs[Real]("a")
						d.FixAs[Real]("b")
						known := d.Assume()
						earlier := d.Have(
							"the smaller value bounds every active partial on K",
							"∀v:(num → num). "+
								"    (∀j:num. j < suc(q) ⇒ v(j) < n) ⇒ "+
								"    ∀y:(num → real). "+
								"        y ∈ K ⇒ |ordered_partial_derivative(λz:(num → real). f(z, i), suc(q), v, y)| ≤ a",
							By(Normalized, pDef, known))
						d.Do(pDef.Rw())
						v := d.FixAs[word]("v")
						active := d.Assume()
						y := d.FixAs[point]("y")
						inK := d.Assume()
						d.Show(
							"use a ≤ b at the chosen partial",
							ByArith(known, active, inK, earlier.At(v, y)))
					}))
				B, bound := b.ObtainAs[Real](
					"the finitely many output coordinates share a common bound",
					"∃B:real. &0 ≤ B ∧ (∀i:num. i < m ⇒ P(i, B))",
					By(coordinate, monotone, At(majorant, m, P)))
				top := b.Have(
					"B bounds every ordered partial of order q + 1 of the coordinates at every point of K",
					"∀i:num. "+
						"    i < m ⇒ "+
						"    ∀v:(num → num). "+
						"        (∀j:num. j < suc(q) ⇒ v(j) < n) ⇒ "+
						"        ∀y:(num → real). "+
						"            y ∈ K ⇒ |ordered_partial_derivative(λz:(num → real). f(z, i), suc(q), v, y)| ≤ B",
					By(pDef, bound))
				vectors := b.Have(
					"input and output values along K lie in the two vector spaces",
					"∀z:(num → real). z ∈ K ⇒ vec⟨n⟩(z) ∧ vec⟨m⟩(f(z))",
					Derive(func(d *Argument) {
						z := d.FixAs[point]("z")
						inK := d.Assume()
						inU := d.Have(
							"K lies in U",
							"z ∈ U",
							BySets(inK, ballParts[1]))
						d.Show(
							"use the two carrier conditions",
							By(inK, inU, maps.At(z), ballParts[6].At(z)))
					}))
				C, taylor := b.ObtainAs[Real](
					"the Taylor estimate of order q + 1 gives a positive constant on K",
					"∃C:real. "+
						"    &0 < C ∧ "+
						"    (∀x y:(num → real). "+
						"        x ∈ K ∧ y ∈ K ⇒ "+
						"        (∀i:num. "+
						"            i < m ⇒ "+
						"            ∀k:num. ∀w:(num → num). "+
						"                0 < k ∧ k < suc(q) ∧ (∀j:num. j < k ⇒ w(j) < n) ⇒ "+
						"                ordered_partial_derivative(λz:(num → real). f(z, i), k, w, x) = &0) ⇒ "+
						"        ‖f(y) - f(x)‖_m ≤ C * ‖y - x‖_n ^ suc(q))",
					By(
						nat_order.ZeroLessThanSuc.At(q),
						laws[1],
						ballParts[1],
						ballParts[7],
						coordinates,
						bound,
						top,
						vec_smooth.OrderedPartialTaylorBound.At(n, m, order, U, K, f, B)))
				taylorParts := b.Conjuncts(
					taylor,
					"C is positive",
					"the Taylor bound holds for a flat initial point")
				A, aDef := b.LetAs[Set[point]]("A", "S ∩ V")
				inBall := b.Have(
					"the local flat stratum lies in the compact ball and in the flat stratum",
					"A ⊆ K ∧ A ⊆ S",
					BySets(aDef, ballParts[2]))
				bounded := b.Have(
					"the local flat stratum is bounded and lies in the vector carriers",
					"∀x:(num → real). x ∈ A ⇒ vec⟨n⟩(x) ∧ vec⟨m⟩(f(x)) ∧ ‖x‖_n ≤ R",
					Derive(func(d *Argument) {
						x := d.FixAs[point]("x")
						member := d.Assume()
						inK := d.Have(
							"x belongs to the compact ball",
							"x ∈ K",
							BySets(member, inBall))
						d.Show(
							"read the radius bound and the two carrier conditions",
							By(inK, vectors.At(x), ballParts[6].At(x)))
					}))
				power := b.Have(
					"on A the output difference satisfies the power bound of order q + 1",
					"∀x y:(num → real). x ∈ A ∧ y ∈ A ⇒ ‖f(x) - f(y)‖_m ≤ C * ‖x - y‖_n ^ suc(q)",
					Derive(func(d *Argument) {
						x, y := d.FixAs[point]("x"), d.FixAs[point]("y")
						pair := d.Assume()
						near := d.Have(
							"both points belong to K",
							"x ∈ K ∧ y ∈ K",
							BySets(pair, inBall))
						member := d.Have(
							"the initial point y is on the flat stratum",
							"y ∈ S",
							BySets(pair, inBall))
						vanishes := d.Have(
							"every ordered partial of positive order below q + 1 vanishes at y, a point of the flat stratum",
							"∀i:num. "+
								"    i < m ⇒ "+
								"    ∀k:num. ∀w:(num → num). "+
								"        0 < k ∧ k < suc(q) ∧ (∀j:num. j < k ⇒ w(j) < n) ⇒ "+
								"        ordered_partial_derivative(λz:(num → real). f(z, i), k, w, y) = &0",
							// «vanishingTo» bounds the orders by h ≤ q, the Taylor estimate by k < suc(q): the same orders.
							Simp(Fwd(nat_order.LessThanSucIffLessEq)),
							BySets(member, flat))
						d.Show(
							"apply the Taylor estimate from y to x",
							By(near, vanishes, taylorParts[1].At(y, x)))
					}))
				null := b.Have(
					"the local flat stratum has null image",
					"vec_null_set⟨m⟩(image(f, A))",
					By(
						laws[0],
						ballParts[5],
						taylorParts[0],
						real_order_ring.LessEqOfLessThan.At(b.TermAs[Real]("&0"), C),
						bounded,
						power,
						vec_null.BoundedPowerImageNull.At(n, m, order, A, f, R, C)))
				b.Take(V)
				b.Show(
					"V is the open neighborhood with null image",
					By(Normalized, ballParts[3], ballParts[4], null, aDef))
			}))
		a.Show(
			"the local null images cover the whole flat image",
			By(inSpace, local, LocalNullImage.At(n, m, S, f)))
	})
}

// flatCompactNeighborhood supplies the compact convex domain of the Taylor
// estimate, a closed ball, and a norm bound for the points of the local
// stratum.
func flatCompactNeighborhood(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders:    "∀n:num. ∀U:set(num → real). ∀c:(num → real).",
		Hypotheses: []string{"U ∈ euclidean_topology(n)", "c ∈ U"},
		Conclusion: "∃K V:set(num → real). ∃R:real. " +
			"    compact_in(euclidean_topology(n), K) ∧ " +
			"    K ⊆ U ∧ " +
			"    V ⊆ K ∧ " +
			"    V ∈ euclidean_topology(n) ∧ " +
			"    c ∈ V ∧ " +
			"    &0 < R ∧ " +
			"    (∀x:(num → real). x ∈ K ⇒ vec⟨n⟩(x) ∧ ‖x‖_n ≤ R) ∧ " +
			"    convex(K)",
	}, func(a *Argument, n *Expr[Nat], U *Expr[Set[Fun[Nat, Real]]], c *Arrow[Nat, Real], h Fact) {
		type point = Fun[Nat, Real]
		given := a.Conjuncts(
			h,
			"U is open",
			"c lies in U")
		openIff := euclidean_topology.OpenIffNorm.At(n, U)
		centre := a.Have(
			"the center is an n-vector",
			"vec⟨n⟩(c)",
			By(given[0], given[1], openIff))
		_, radius := a.ObtainAs[Real](
			"an open ball about c lies inside U",
			"∃r:real. &0 < r ∧ ∀z:(num → real). vec⟨n⟩(z) ∧ ‖z - c‖_n < r ⇒ z ∈ U",
			By(given[0], given[1], openIff))
		radiusFacts := a.Conjuncts(
			radius,
			"the radius is positive",
			"the radius lies inside U")
		positive, contained := radiusFacts[0], radiusFacts[1]
		ρ, half := a.LetAs[Real]("ρ", "r / &2")
		K, closedBall := a.LetAs[Set[point]]("K", "{z:(num → real) | vec⟨n⟩(z) ∧ ‖z - c‖_n ≤ ρ}")
		V, openBall := a.LetAs[Set[point]]("V", "{z:(num → real) | vec⟨n⟩(z) ∧ ‖z - c‖_n < ρ}")
		R, rDef := a.LetAs[Real]("R", "&1 + ‖c‖_n + ρ")
		inner := a.Have(
			"the half-radius is positive and smaller than r",
			"&0 < ρ ∧ ρ < r",
			ByArith(half, positive))
		inU := a.Have(
			"the closed ball of half the radius is in U",
			"K ⊆ U",
			Simp(Fwd(set_basic.SubsetDef)),
			Derive(func(b *Argument) {
				z := b.FixAs[point]("z")
				inK := b.Assume()
				near := b.Have(
					"z is an n-vector in the closed radius",
					"vec⟨n⟩(z) ∧ ‖z - c‖_n ≤ ρ",
					BySets(closedBall, inK))
				closer := b.Have(
					"z lies inside the original radius",
					"‖z - c‖_n < r",
					ByArith(near, inner))
				b.Show(
					"so z belongs to U",
					By(near, closer, contained.At(z)))
			}))
		inside := a.Have(
			"the open ball lies in the closed ball",
			"V ⊆ K",
			BySets(closedBall, openBall, real_order_ring.LessEqOfLessThan))
		distance := a.Have(
			"the distance to the center is the translated norm",
			"∀z:(num → real). dist⟨n⟩(c, z) = ‖z - c‖_n",
			By(Normalized, At(euclidean.DistSym, n), At(euclidean.VecDistDef, n)))
		asOpen := a.Have(
			"V is the Euclidean metric open ball",
			"V = {z:(num → real) | vec⟨n⟩(z) ∧ dist⟨n⟩(c, z) < ρ}",
			BySets(openBall, distance))
		open := a.Have(
			"the Euclidean metric ball is open",
			"V ∈ euclidean_topology(n)",
			By(asOpen, centre, At(euclidean_topology.BallOpen, n, c, ρ)))
		inV := a.Have(
			"the center lies inside the positive radius",
			"c ∈ V",
			BySets(openBall, centre, inner, euclidean.NormSubRefl.At(n, c)))
		M := a.TermAs[Set[point]]("{z:(num → real) | vec⟨n⟩(z)}")
		d := a.TermAs[Fun2[point, point, Real]]("vec_dist⟨n⟩")
		asClosed := a.Have(
			"K is the Euclidean metric closed ball",
			"K = closed_ball({z:(num → real) | vec⟨n⟩(z)}, vec_dist⟨n⟩, c, ρ)",
			BySets(closedBall, distance, metric_space.ClosedBallDef.At(M, d, c, ρ)))
		metric := a.Have(
			"Euclidean distance is a metric on the n-vectors",
			"metric_space({z:(num → real) | vec⟨n⟩(z)}, vec_dist⟨n⟩)",
			By(euclidean.EuclideanMetric.At(n)))
		inM := a.Have(
			"the center belongs to the metric carrier",
			"c ∈ {z:(num → real) | vec⟨n⟩(z)}",
			BySets(centre))
		closed := a.Have(
			"the metric closed ball is Euclidean closed",
			"closed_in(euclidean_topology(n), K)",
			By(
				asClosed,
				inM,
				At(metric_space.ClosedBallClosed.Read(metric), c, ρ),
				euclidean_topology.EuclideanTopologyDef.At(n)))
		rPositive := a.Have(
			"the bound R is positive",
			"&0 < R",
			ByArith(rDef, inner, At(euclidean.NormNonneg, n, c)))
		bounded := a.Have(
			"all points of K are vectors with norm at most R",
			"∀x:(num → real). x ∈ K ⇒ vec⟨n⟩(x) ∧ ‖x‖_n ≤ R",
			Derive(func(b *Argument) {
				x := b.FixAs[point]("x")
				inK := b.Assume()
				near := b.Have(
					"the norm relative to the center is at most ρ",
					"vec⟨n⟩(x) ∧ ‖x - c‖_n ≤ ρ",
					BySets(closedBall, inK))
				bound := b.Have(
					"the triangle inequality bounds the norm from the origin",
					"‖x‖_n ≤ R",
					ByArith(rDef, near, distance.At(x), At(euclidean.NormLeAddDist, n, c, x)))
				b.Show(
					"combine the carrier and size requirements",
					By(near, bound))
			}))
		compact := a.Have(
			"the closed bounded ball is compact",
			"compact_in(euclidean_topology(n), K)",
			By(closed, bounded, euclidean_topology.HeineBorel.At(n, K, R)))
		convexBall := a.Have(
			"K is convex: it holds the segment between any two of its points",
			"convex(K)",
			Derive(func(b *Argument) {
				b.Do(Simp(Fwd(convex.Segment)))
				x, y := b.FixAs[point]("x"), b.FixAs[point]("y")
				t := b.FixAs[Real]("t")
				current := b.Assume()
				average := b.Have(
					"the average with weights 1 − t and t is the point at t on the segment from x to y",
					"(&1 - t) • x + t • y = x + t • (y - x)",
					Funext(),
					Simp(Fwd(vec_space.VecAddDef), Fwd(vec_space.VecScalarMulDef), Fwd(vec_space.VecSubDef)),
					ByArith())
				b.Do(average.Rw())
				_, param := b.LetAs[point]("z", "x + t • (y - x)")
				xNear := b.Have(
					"x lies within the closed radius",
					"vec⟨n⟩(x) ∧ ‖x - c‖_n ≤ ρ",
					BySets(current, closedBall))
				yNear := b.Have(
					"y lies within the closed radius",
					"vec⟨n⟩(y) ∧ ‖y - c‖_n ≤ ρ",
					BySets(current, closedBall))
				step := b.TermAs[point]("y - x")
				stepVector := b.Have(
					"the difference y − x is an n-vector",
					"vec⟨n⟩(y - x)",
					By(xNear, yNear, At(vec_space.VecSub.Read(real_ring.CommRing), n, y, x)))
				zVector := b.Have(
					"the segment point is an n-vector",
					"vec⟨n⟩(z)",
					By(param, xNear, stepVector, At(euclidean.LineThroughPoint, n, x, step)))
				near := b.Have(
					"the segment point stays within the closed radius",
					"‖z - c‖_n ≤ ρ",
					Derive(func(e *Argument) {
						e.Cases(e.Term("ρ < ‖z - c‖_n"))
						e.When(
							"if z lay outside, the endpoints would lie in the open ball ending at z",
							func(g *Argument, outside Fact) {
								actual := g.TermAs[Real]("‖z - c‖_n")
								impossible := g.Have(
									"the open-ball segment estimate would make the actual radius smaller",
									"‖z - c‖_n < ‖z - c‖_n",
									ByArith(outside, xNear, yNear, current, param, euclidean.SegmentInBall.At(n, c, x, y, actual, t)))
								g.Show(
									"a radius cannot be strictly smaller than itself",
									ByArith(impossible))
							})
						e.Otherwise(
							"the segment point lies in the closed radius",
							func(g *Argument, inside Fact) {
								g.Show(
									"read the radius inequality",
									ByArith(inside))
							})
					}))
				b.Show(
					"the segment point belongs to the closed ball",
					BySets(zVector, near, closedBall))
			}))
		a.Take(K)
		a.Take(V)
		a.Take(R)
		a.Show(
			"the compact neighborhood satisfies the ball properties",
			By(compact, inU, inside, open, inV, rPositive, bounded, convexBall))
	})
}

// flatFiniteMajorant merges a finite list of upward-closed bounds by
// adding two nonnegative witnesses at each step.
func flatFiniteMajorant(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀m:num. ∀P:(num → real → bool).",
		Hypotheses: []string{
			"∀i:num. i < m ⇒ ∃b:real. &0 ≤ b ∧ P(i, b)",
			"∀i:num. ∀a b:real. i < m ∧ P(i, a) ∧ a ≤ b ⇒ P(i, b)",
		},
		Conclusion: "∃B:real. &0 ≤ B ∧ (∀i:num. i < m ⇒ P(i, B))",
	}, func(a *Argument, m *Expr[Nat], P *Arrow2[Nat, Real, Bool], h Fact) {
		laws := a.Conjuncts(
			h,
			"each active index has a bound",
			"larger bounds preserve its property")
		prefix := a.Have(
			"a common nonnegative bound exists for every prefix",
			"∀l:num. ∃B:real. &0 ≤ B ∧ (∀i:num. i < l ∧ i < m ⇒ P(i, B))",
			Derive(func(b *Argument) {
				b.Induct("l")
				b.Base(
					"the empty prefix can use zero",
					func(c *Argument) {
						c.Take(c.TermAs[Real]("&0"))
						c.Show(
							"zero is nonnegative and no index lies below zero",
							SplitConj(
								Case(
									"zero is nonnegative",
									ByArith()),
								Case(
									"no index lies in the empty prefix",
									Derive(func(d *Argument) {
										d.FixAs[Nat]("i")
										empty := d.Assume()
										d.Show(
											"no natural index is below zero",
											ByArith(empty))
									}))))
					})
				b.Step(
					"enlarge the common bound to accommodate the next index",
					func(c *Argument, ih Fact) {
						l := c.TermAs[Nat]("l")
						old, oldBound := c.Unpack(ih, "B")
						previous := c.Conjuncts(
							oldBound,
							"the old bound is nonnegative",
							"the old bound works on the prefix")
						c.Cases(c.Term("l < m"))
						c.When(
							"include the next active index by adding its nonnegative bound",
							func(d *Argument, active Fact) {
								next, nextBound := d.ObtainAs[Real](
									"the next active index has its own bound",
									"∃b:real. &0 ≤ b ∧ P(l, b)",
									By(active, laws[0].At(l)))
								bounds := d.Conjuncts(
									nextBound,
									"the new bound is nonnegative",
									"the new bound works at l")
								sum := d.TermAs[Real]("B + b")
								d.Take(sum)
								d.Show(
									"the sum of the two bounds works on the enlarged prefix",
									SplitConj(
										Case(
											"the sum is nonnegative",
											ByArith(previous[0], bounds[0])),
										Case(
											"each active index uses the corresponding smaller bound",
											Derive(func(e *Argument) {
												i := e.FixAs[Nat]("i")
												relevant := e.Assume()
												e.Cases(e.Term("i < l"))
												e.When(
													"carry forward the old bound for indices below l",
													func(g *Argument, earlier Fact) {
														larger := g.Have(
															"the sum is at least the old bound",
															"B ≤ B + b",
															ByArith(bounds[0]))
														g.Show(
															"monotonicity gives the enlarged bound",
															By(earlier, relevant, previous[1].At(i), larger, laws[1].At(i, old, sum)))
													})
												e.Otherwise(
													"the last index is l and uses its own bound",
													func(g *Argument, last Fact) {
														equal := g.Have(
															"the last index equals l",
															"i = l",
															ByArith(last, relevant))
														larger := g.Have(
															"the sum is at least the newly chosen bound",
															"b ≤ B + b",
															ByArith(previous[0]))
														g.Show(
															"monotonicity gives the enlarged bound at l",
															By(equal, relevant, bounds[1], larger, laws[1].At(i, next, sum)))
													})
											}))))
							})
						c.Otherwise(
							"when l is outside the active indices the old bound still works",
							func(d *Argument, inactive Fact) {
								d.Take(old)
								d.Show(
									"the old bound still covers every active index",
									SplitConj(
										Case(
											"the old bound is nonnegative",
											By(previous[0])),
										Case(
											"an active index in the new prefix is in the old prefix",
											Derive(func(e *Argument) {
												i := e.FixAs[Nat]("i")
												relevant := e.Assume()
												earlier := e.Have(
													"an active index lies below l",
													"i < l",
													ByArith(inactive, relevant))
												e.Show(
													"apply the old bound",
													By(relevant, earlier, previous[1].At(i)))
											}))))
							})
					})
			}))
		a.Show(
			"take the prefix of length m",
			By(Normalized, prefix.At(m)))
	})
}
