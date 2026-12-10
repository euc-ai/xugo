// diameter.go — how barycentric subdivision shrinks a simplex. A
// k-simplex whose vertices lie within D of one another has its barycentre
// within k/(k + 1)·D of each vertex; the vertices of a simplex of the
// subdivision lie in every convex set that holds the vertices of the
// simplex subdivided, so one subdivision leaves simplices whose vertices
// lie within k/(k + 1)·D of one another, and m iterated subdivisions
// within (k/(k + 1))ᵐ·D. On the standard simplex the realization of every
// simplex of the m-th subdivision lies within 2·(k/(k + 1))ᵐ of its first
// vertex, a radius below any δ > 0 at some m.

package affine_subdivision

import (
	. "github.com/euc-ai/xugo/library/authoring"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/module/free_module"
	"github.com/euc-ai/xugo/library/proofs/cartesian/carrier"
	_ "github.com/euc-ai/xugo/library/proofs/cartesian/carrier"
	_ "github.com/euc-ai/xugo/library/proofs/datatypes/datatype_universe"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/real/real_pow"
	"github.com/euc-ai/xugo/library/proofs/real/real_ring"
	"github.com/euc-ai/xugo/library/proofs/real/real_sequences"
	"github.com/euc-ai/xugo/library/proofs/real/tower/real_construction"
	_ "github.com/euc-ai/xugo/library/proofs/real/tower/real_construction"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	_ "github.com/euc-ai/xugo/library/proofs/simplicial/simplicial_chain"
	"github.com/euc-ai/xugo/library/proofs/vector/convex"
	"github.com/euc-ai/xugo/library/proofs/vector/convex_topology"
	"github.com/euc-ai/xugo/library/proofs/vector/euclidean"
	"github.com/euc-ai/xugo/library/proofs/vector/euclidean_simplex"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_space"
	_ "github.com/euc-ai/xugo/library/proofs/vector/vec_space"
	"github.com/euc-ai/xugo/library/registry"
)

// BarycenterVertexDistance — a vertex of a k-simplex whose vertices lie
// within D of one another is within k/(k + 1)·D of the barycentre. Seen
// from the vertex w(s), the barycentre is the average of the k + 1
// differences w(s) − w(j); the one at j = s is the zero vector and the
// other k are at most D long, so by the triangle inequality and the
// homogeneity of the norm the average is at most k·D/(k + 1) long.
var BarycenterVertexDistance = barycenterVertexDistanceThm{family.Add(registry.ProofEntry{
	Name: "BarycenterVertexDistance",
	Key:  "prop_ce55a79d816ddd01",
	Build: family.Theorem(Statement{
		Binders: "∀N k:num. ∀w:(num → num → real). ∀D:real. ∀s:num.",
		Hypotheses: []string{
			"∀p q:num. p ≤ k ∧ q ≤ k ⇒ ‖w(p) - w(q)‖_N ≤ D",
			"s ≤ k",
		},
		Conclusion: "‖w(s) - affine_barycenter(k, w)‖_N ≤ (&k / (&k + &1)) * D",
	}, func(a *Argument, N, k *Expr[Nat], w *Arrow[Nat, Fun[Nat, Real]], D *Expr[Real], s *Expr[Nat],
		diameter, vertex Fact) {
		zero := a.TermAs[Nat]("0")
		indices := a.TermAs[Set[Nat]]("0 .. k")
		others := a.TermAs[Set[Nat]]("delete(0 .. k, s)")
		lengths := a.TermAs[Fun[Nat, Real]]("λj:num. ‖w(s) - w(j)‖_N")

		differences := a.Have(
			"seen from w(s), the barycentre is the average of the differences w(s) − w(j)",
			"w(s) - affine_barycenter(k, w) = real_inv(&(k + 1)) • Σ_{j∈0 .. k} (w(s) - w(j))",
			Funext(),
			a.ForEach(func(_ *Expr[Nat]) Action {
				// Coordinate by coordinate both folds are real sums over
				// 0 .. k, and the k + 1 copies of w(s) the second one
				// holds make one w(s) once averaged.
				return Chain(
					Simp(
						Fwd(AffineBarycenterDef),
						Fwd(vec_space.VecSubDef),
						Fwd(vec_space.VecScalarMulDef),
						Fwd(vec_space.IterateAt.Read(real_ring.CommRing)),
						Fwd(num_segment.Finite),
						Rev(real_sum.RealSumDef),
						Fwd(real_sum.IntervalSub),
						Rev(real_sum.IntervalConst),
						Rev(real_sum.ScalarLeft)),
					ByArith())
			}))
		near := a.Have(
			"every other vertex lies within D of w(s)",
			"∀j:num. j ∈ delete(0 .. k, s) ⇒ ‖w(s) - w(j)‖_N ≤ D",
			By(diameter, vertex, set_basic.InDelete, num_segment.MembershipFromZero))
		count := a.Have(
			"and there are k of them",
			"card(delete(0 .. k, s)) = k",
			ByArith(
				vertex,
				num_segment.Finite.At(zero, k),
				num_segment.MembershipFromZero.At(s, k),
				cardinality.CardDelete.At(indices, s),
				num_segment.Card.At(zero, k)))
		total := a.Have(
			"so the differences total at most k·D, the one at s being the zero vector",
			"Σ_{j∈0 .. k} ‖w(s) - w(j)‖_N ≤ &k * D",
			ByArith(
				vertex,
				near,
				count,
				num_segment.Finite.At(zero, k),
				num_segment.MembershipFromZero.At(s, k),
				finite_set.FiniteDeleteImp.At(indices, s),
				real_sum.Delete.At(indices, lengths, s),
				real_sum.Bound.At(others, lengths, D),
				euclidean.NormSubRefl.At(N, w.Apply(s))))
		a.Show(
			"by homogeneity and the triangle inequality their average is at most k·D/(k + 1) long",
			differences.Rw(),
			ByArith(
				total,
				euclidean.NormSmul.At(
					a.TermAs[Real]("real_inv(&(k + 1))"),
					a.VecAt[Real](N, "Σ_{j∈0 .. k} (w(s) - w(j))")),
				euclidean.NormIterateLe.At(N, indices, a.TermAs[Fun2[Nat, Nat, Real]]("λj:num. w(s) - w(j)")),
				num_segment.Finite.At(zero, k)))
	}),
})}

// SubdivisionVertexIn — every vertex of a simplex of the barycentric
// subdivision of a k-simplex w lies in every convex set that holds the
// vertices of w. By induction on k: a simplex of the subdivision of a
// (k + 1)-simplex puts the barycentre of w, a convex combination of its
// vertices, in front of a simplex of the subdivision of a face, whose
// vertices are vertices of w.
var SubdivisionVertexIn = subdivisionVertexInThm{family.Add(registry.ProofEntry{
	Name: "SubdivisionVertexIn",
	Key:  "prop_c96cc97e4a4fae9d",
	Build: family.Theorem(Statement{
		Binders: "∀S:set(num → real). ∀k:num. ∀w v:(num → num → real). ∀p:num.",
		Hypotheses: []string{
			"convex(S)",
			"∀j:num. j ≤ k ⇒ w(j) ∈ S",
			"v ∈ affine_subdivision_simplices(k, w)",
			"p ≤ k",
		},
		Conclusion: "v(p) ∈ S",
	}, func(a *Argument, S *Expr[Set[Fun[Nat, Real]]], convexS Fact) {
		a.Induct("k")
		a.Base(
			"the subdivision of a vertex is the vertex alone",
			func(b *Argument) {
				b.FixAs[Fun[Nat, Fun[Nat, Real]]]("w")
				b.FixAs[Fun[Nat, Fun[Nat, Real]]]("v")
				p := b.FixAs[Nat]("p")
				given := b.Conjuncts(
					b.Assume(),
					"the vertex w(0) lies in S",
					"v is a simplex of the subdivision of w",
					"p ≤ 0")
				itself := b.Simplified(given[1], Fwd(AffineSubdivisionSimplicesDef), Fwd(set_basic.InSing))
				b.Show(
					"so v is w, and v(p) is the vertex w(0)",
					By(Normalized, itself, given[2], given[0].At(p)))
			})
		a.Step(
			"a simplex of the subdivision of w is the barycentre "+
				"of w in front of a simplex of the subdivision of a face",
			func(b *Argument, ih Fact) {
				w := b.FixAs[Fun[Nat, Fun[Nat, Real]]]("w")
				b.FixAs[Fun[Nat, Fun[Nat, Real]]]("v")
				p := b.FixAs[Nat]("p")
				given := b.Conjuncts(
					b.Assume(),
					"the vertices of w lie in S",
					"v is a simplex of the subdivision of w",
					"p ≤ k + 1")
				vertices, vIn, pBound := given[0], given[1], given[2]
				_, u, cone := b.Unpack2As[Nat, Fun[Nat, Fun[Nat, Real]]](
					b.Simplified(vIn, Fwd(AffineSubdivisionSimplicesDef)),
					"i",
					"u")
				parts := b.Conjuncts(
					cone,
					"i indexes a face of w",
					"u is a simplex of the subdivision of that face",
					"v is the barycentre of w in front of u")
				uIn, cons := parts[1], parts[2]
				next := b.TermAs[Nat]("k + 1")
				centre := b.TermAs[Fun[Nat, Real]]("affine_barycenter(k + 1, w)")
				face := b.TermAs[Fun[Nat, Fun[Nat, Real]]]("tuple_delete(i, w)")
				barycentre := b.Have(
					"the barycentre of w lies in S",
					"affine_barycenter(k + 1, w) ∈ S",
					ByArith(convexS, vertices, AffineBarycenterIn.At(S, next, w)))
				faces := b.Have(
					"the vertices of the face lie in S, being vertices of w",
					"∀j:num. j ≤ k ⇒ tuple_delete(i, w, j) ∈ S",
					Derive(func(c *Argument) {
						c.FixAs[Nat]("j")
						below := c.Assume()
						c.Show(
							"deleting the i-th vertex reads w at j or at j + 1, both at most k + 1",
							Simp(Fwd(carrier.TupleDeleteDef)),
							ByArith(below, vertices.At(c.TermAs[Nat]("COND(j < i, j, j + 1)"))))
					}))
				b.Cases(b.TermAs[Bool]("p = 0"))
				b.When(
					"the first vertex of v is the barycentre",
					func(c *Argument, first Fact) {
						c.Show(
							"which lies in S",
							By(Normalized, first, cons, barycentre, carrier.PrependEntries.At(centre, u, p)))
					})
				b.Otherwise(
					"a later vertex of v is the vertex of u one place back",
					func(c *Argument, later Fact) {
						c.Show(
							"which lies in S by induction, the face's vertices lying in S",
							ByArith(
								later,
								pBound,
								cons,
								faces,
								uIn,
								ih.At(face, u, c.TermAs[Nat]("p - 1")),
								carrier.PrependEntries.At(centre, u, p)))
					})
			})
	}),
})}

// SubdivisionVertexDistance — one barycentric subdivision of a k-simplex
// whose vertices lie within D of one another leaves simplices whose
// vertices lie within k/(k + 1)·D of one another. By induction on k: a
// simplex v of the subdivision of a (k + 1)-simplex w is the barycentre b
// of w in front of a simplex u of the subdivision of a face of w. Every
// vertex of w lies within (k + 1)/(k + 2)·D of b, so every vertex of v
// does, the closed ball about b being convex; two vertices of u lie within
// k/(k + 1)·D of one another by induction, the vertices of the face being
// vertices of w; and k/(k + 1) is less than (k + 1)/(k + 2).
var SubdivisionVertexDistance = subdivisionVertexDistanceThm{family.Add(registry.ProofEntry{
	Name: "SubdivisionVertexDistance",
	Key:  "prop_c5b0862399503fe9",
	Build: family.Theorem(Statement{
		Binders: "∀N k:num. ∀w:(num → num → real). ∀D:real. ∀v:(num → num → real). ∀p q:num.",
		Hypotheses: []string{
			"∀i j:num. i ≤ k ∧ j ≤ k ⇒ ‖w(i) - w(j)‖_N ≤ D",
			"v ∈ affine_subdivision_simplices(k, w)",
			"p ≤ k",
			"q ≤ k",
		},
		Conclusion: "‖v(p) - v(q)‖_N ≤ (&k / (&k + &1)) * D",
	}, func(a *Argument, N *Expr[Nat]) {
		a.Induct("k")
		a.Base(
			"a 0-simplex has the one vertex v(0)",
			func(b *Argument) {
				b.FixAs[Fun[Nat, Fun[Nat, Real]]]("w")
				b.FixAs[Real]("D")
				b.FixAs[Fun[Nat, Fun[Nat, Real]]]("v")
				b.FixAs[Nat]("p")
				b.FixAs[Nat]("q")
				given := b.Conjuncts(
					b.Assume(),
					"the vertex of w lies within D of itself",
					"v is a simplex of the subdivision of w",
					"p is 0",
					"q is 0")
				b.Show(
					"at distance zero from itself, and the bound is 0·D",
					ByArith(given[2], given[3], euclidean.NormSubRefl.At(N, b.TermAs[Fun[Nat, Real]]("v(0)"))))
			})
		a.Step(
			"a simplex of the subdivision of w is the barycentre "+
				"of w in front of a simplex of the subdivision of a face",
			func(b *Argument, ih Fact) {
				w := b.FixAs[Fun[Nat, Fun[Nat, Real]]]("w")
				D := b.FixAs[Real]("D")
				v := b.FixAs[Fun[Nat, Fun[Nat, Real]]]("v")
				p := b.FixAs[Nat]("p")
				q := b.FixAs[Nat]("q")
				given := b.Conjuncts(
					b.Assume(),
					"the vertices of w lie within D of one another",
					"v is a simplex of the subdivision of w",
					"p ≤ k + 1",
					"q ≤ k + 1")
				diameter, vIn, pBound, qBound := given[0], given[1], given[2], given[3]
				next := b.TermAs[Nat]("suc(k)")
				centre := b.TermAs[Fun[Nat, Real]]("affine_barycenter(suc(k), w)")
				radius := b.TermAs[Real]("&suc(k) / (&suc(k) + &1) * D")
				near := b.Have(
					"every vertex of w lies within (k + 1)/(k + 2)·D of the barycentre of w",
					"∀j:num. j ≤ suc(k) ⇒ ‖w(j) - affine_barycenter(suc(k), w)‖_N ≤ &suc(k) / (&suc(k) + &1) * D",
					By(diameter, At(BarycenterVertexDistance, N, next, w, D)))
				inBall := b.Have(
					"so every vertex of v does, the closed ball about the barycentre being convex",
					"∀j:num. j ≤ suc(k) ⇒ ‖v(j) - affine_barycenter(suc(k), w)‖_N ≤ &suc(k) / (&suc(k) + &1) * D",
					By(
						near,
						vIn,
						convex_topology.ClosedBallConvex.At(N, centre, radius),
						At(
							SubdivisionVertexIn,
							b.TermAs[Set[Fun[Nat, Real]]](
								"{x:(num → real) | ‖x - affine_barycenter(suc(k), w)‖_N ≤ &suc(k) / (&suc(k) + &1) * D}"),
							next,
							w,
							v)))
				_, u, cone := b.Unpack2As[Nat, Fun[Nat, Fun[Nat, Real]]](
					b.Simplified(vIn, Fwd(AffineSubdivisionSimplicesDef), Rev(nat_arith.Add1)),
					"i",
					"u")
				parts := b.Conjuncts(
					cone,
					"i indexes a face of w",
					"u is a simplex of the subdivision of that face",
					"v is the barycentre of w in front of u")
				uIn, cons := parts[1], parts[2]
				faces := b.Have(
					"the vertices of the face lie within D of one another, being vertices of w",
					"∀s t:num. s ≤ k ∧ t ≤ k ⇒ ‖tuple_delete(i, w, s) - tuple_delete(i, w, t)‖_N ≤ D",
					Derive(func(c *Argument) {
						c.FixAs[Nat]("s")
						c.FixAs[Nat]("t")
						below := c.Assume()
						c.Show(
							"deleting the i-th vertex reads w at s or s + 1 and at t or t + 1, all at most k + 1",
							Simp(Fwd(carrier.TupleDeleteDef)),
							ByArith(
								below,
								diameter.At(c.TermAs[Nat]("COND(s < i, s, s + 1)"), c.TermAs[Nat]("COND(t < i, t, t + 1)"))))
					}))
				face := b.TermAs[Fun[Nat, Fun[Nat, Real]]]("tuple_delete(i, w)")
				b.Cases(b.TermAs[Bool]("p = 0"))
				b.When(
					"v(p) is the barycentre, and v(q) lies in the ball about it",
					func(c *Argument, first Fact) {
						vp := c.VecAt[Real](N, "v(p)")
						vq := c.VecAt[Real](N, "v(q)")
						c.Show(
							"the distance from v(p) to v(q) being the one from v(q) to v(p)",
							ByArith(
								first,
								cons,
								qBound,
								inBall.At(q),
								carrier.PrependEntries.At(centre, u, p),
								euclidean.VecDistDef.At(vp, vq),
								euclidean.VecDistDef.At(vq, vp),
								euclidean.DistSym.At(vp, vq)))
					})
				b.Otherwise(
					"v(p) is the vertex of u one place back",
					func(c *Argument, later Fact) {
						c.Cases(c.TermAs[Bool]("q = 0"))
						c.When(
							"v(q) is the barycentre, and v(p) lies in the ball about it",
							func(d *Argument, second Fact) {
								d.Show(
									"so v(p) lies within (k + 1)/(k + 2)·D of v(q)",
									ByArith(second, cons, pBound, inBall.At(p), carrier.PrependEntries.At(centre, u, q)))
							})
						c.Otherwise(
							"v(q) is a vertex of u too",
							func(d *Argument, laterToo Fact) {
								d.Show(
									"two vertices of u lie within k/(k + 1)·D of one another by induction, "+
										"and k/(k + 1)·D is at most (k + 1)/(k + 2)·D, D being nonnegative",
									ByArith(
										later,
										laterToo,
										pBound,
										qBound,
										cons,
										faces,
										uIn,
										ih.At(face, D, u, d.TermAs[Nat]("p - 1"), d.TermAs[Nat]("q - 1")),
										diameter.At(d.TermAs[Nat]("0"), d.TermAs[Nat]("0")),
										euclidean.NormSubRefl.At(N, d.TermAs[Fun[Nat, Real]]("w(0)")),
										carrier.PrependEntries.At(centre, u, p),
										carrier.PrependEntries.At(centre, u, q)))
							})
					})
			})
	}),
})}

// IteratedSubdivisionDistance — m barycentric subdivisions of a k-simplex
// whose vertices lie within D of one another leave simplices whose
// vertices lie within (k/(k + 1))ᵐ·D of one another. By induction on m: a
// simplex of the (m + 1)-th subdivision is a simplex of the subdivision
// of a simplex of the m-th, whose vertices lie within (k/(k + 1))ᵐ·D of
// one another, and one more subdivision shrinks that by k/(k + 1).
var IteratedSubdivisionDistance = iteratedSubdivisionDistanceThm{family.Add(registry.ProofEntry{
	Name: "IteratedSubdivisionDistance",
	Key:  "prop_1ce6bb9ed46aed8",
	Build: family.Theorem(Statement{
		Binders: "∀N k:num. ∀w:(num → num → real). ∀D:real. ∀m:num. ∀v:(num → num → real). ∀p q:num.",
		Hypotheses: []string{
			"∀i j:num. i ≤ k ∧ j ≤ k ⇒ ‖w(i) - w(j)‖_N ≤ D",
			"v ∈ affine_subdivision_iterate_simplices(m, k, w)",
			"p ≤ k",
			"q ≤ k",
		},
		Conclusion: "‖v(p) - v(q)‖_N ≤ (&k / (&k + &1)) ^ m * D",
	}, func(a *Argument, N, k *Expr[Nat], w *Arrow[Nat, Fun[Nat, Real]], D *Expr[Real], diameter Fact) {
		a.Induct("m")
		a.Base(
			"no subdivision leaves the simplex w alone",
			func(b *Argument) {
				b.FixAs[Fun[Nat, Fun[Nat, Real]]]("v")
				p := b.FixAs[Nat]("p")
				q := b.FixAs[Nat]("q")
				given := b.Conjuncts(
					b.Assume(),
					"v is a simplex of the 0-th iterate, which is w alone",
					"p ≤ k",
					"q ≤ k")
				itself := b.Simplified(given[0], Fwd(AffineSubdivisionIterateSimplicesDef), Fwd(set_basic.InSing))
				b.Show(
					"so v is w, whose vertices lie within D = (k/(k + 1))⁰·D of one another",
					ByArith(itself, given[1], given[2], diameter.At(p, q)))
			})
		a.Step(
			"a simplex of the (m + 1)-th subdivision is a simplex of the subdivision of a simplex of the m-th",
			func(b *Argument, ih Fact) {
				v := b.FixAs[Fun[Nat, Fun[Nat, Real]]]("v")
				p := b.FixAs[Nat]("p")
				q := b.FixAs[Nat]("q")
				given := b.Conjuncts(
					b.Assume(),
					"v is a simplex of the (m + 1)-th subdivision of w",
					"p ≤ k",
					"q ≤ k")
				u, from := b.UnpackAs[Fun[Nat, Fun[Nat, Real]]](
					b.Simplified(given[0], Fwd(AffineSubdivisionIterateSimplicesDef)),
					"u")
				parts := b.Conjuncts(
					from,
					"u is a simplex of the m-th subdivision of w",
					"v is a simplex of the subdivision of u")
				previous := b.Have(
					"the vertices of u lie within (k/(k + 1))ᵐ·D of one another, by induction",
					"∀i j:num. i ≤ k ∧ j ≤ k ⇒ ‖u(i) - u(j)‖_N ≤ (&k / (&k + &1)) ^ m * D",
					By(parts[0], ih.At(u)))
				ratio := b.TermAs[Real]("&k / (&k + &1)")
				power := b.TermAs[Real]("(&k / (&k + &1)) ^ m")
				b.Show(
					"one more subdivision shrinks that by the factor k/(k + 1)",
					By(
						previous,
						parts[1],
						given[1],
						given[2],
						SubdivisionVertexDistance.At(N, k, u, b.TermAs[Real]("(&k / (&k + &1)) ^ m * D"), v, p, q),
						real_pow.PowExpSucClause.At(ratio, b.TermAs[Nat]("m")),
						real_construction.MulAssoc.At(ratio, power, D)))
			})
	}),
})}

// IteratedSubdivisionSmall — on the standard k-simplex, the realization
// of every simplex v of the m-th iterated subdivision lies within
// 2·(k/(k + 1))ᵐ of its first vertex v(0). The standard vertices lie
// within 2 of one another, each at distance 1 from the origin, so the
// vertices of v lie within 2·(k/(k + 1))ᵐ of v(0); and at a point t of
// Δᵏ the realization is the combination of the vertices of v by the
// coordinates of t, which the closed ball about v(0) of that radius
// holds, being convex.
var IteratedSubdivisionSmall = iteratedSubdivisionSmallThm{family.Add(registry.ProofEntry{
	Name: "IteratedSubdivisionSmall",
	Key:  "prop_a6344c70ae04954c",
	Build: family.Theorem(Statement{
		Binders: "∀k m:num. ∀v:(num → num → real). ∀t:(num → real).",
		Hypotheses: []string{
			"v ∈ affine_subdivision_iterate_simplices(m, k, standard_vertices(k))",
			"t ∈ euclidean_simplex(k)",
		},
		Conclusion: "‖affine_map(k, v, t) - v(0)‖_(k + 1) ≤ &2 * (&k / (&k + &1)) ^ m",
	}, func(
		a *Argument,
		k, m *Expr[Nat],
		v *Arrow[Nat, Fun[Nat, Real]],
		t *Arrow[Nat, Real],
		vIn, tIn Fact,
	) {
		size := a.TermAs[Nat]("k + 1")
		zero := a.TermAs[Nat]("0")
		standard := a.Have(
			"the standard vertices lie within 2 of one another, each at distance 1 from the origin",
			"∀i j:num. i ≤ k ∧ j ≤ k ⇒ ‖standard_vertices(k, i) - standard_vertices(k, j)‖_(k + 1) ≤ &2",
			Derive(func(b *Argument) {
				i := b.FixAs[Nat]("i")
				j := b.FixAs[Nat]("j")
				below := b.Assume()
				b.Show(
					"eᵢ − eⱼ is eᵢ + (−1)·eⱼ, at most ‖eᵢ‖ + ‖eⱼ‖ = 2 long",
					Simp(
						Fwd(StandardVerticesDef),
						Fwd(vec_space.SubAddNeg.Read(real_ring.CommRing)),
						Fwd(vec_space.NegIsSmul.Read(real_ring.CommRing))),
					ByArith(
						below,
						euclidean.NormTriangle.At(
							b.VecAt[Real](size, "basis_vector(i)"),
							b.VecAt[Real](size, "-&1 • basis_vector(j)")),
						euclidean.NormSmul.At(b.TermAs[Real]("-&1"), b.VecAt[Real](size, "basis_vector(j)")),
						euclidean.NormBasisVector.At(size, i),
						euclidean.NormBasisVector.At(size, j)))
			}))
		near := a.Have(
			"so the vertices of v lie within 2·(k/(k + 1))ᵐ of v(0)",
			"∀j:num. j ≤ k ⇒ ‖v(j) - v(0)‖_(k + 1) ≤ &2 * (&k / (&k + &1)) ^ m",
			Derive(func(b *Argument) {
				j := b.FixAs[Nat]("j")
				below := b.Assume()
				b.Show(
					"m subdivisions shrink the distance 2 by the factor (k/(k + 1))ᵐ",
					By(
						nat_order.ZeroLessEq.At(k),
						standard,
						below,
						vIn,
						At(
							IteratedSubdivisionDistance,
							size,
							k,
							b.TermAs[Fun[Nat, Fun[Nat, Real]]]("standard_vertices(k)"),
							b.TermAs[Real]("&2"),
							m,
							v,
							j,
							zero),
						real_construction.MulSym.At(b.TermAs[Real]("(&k / (&k + &1)) ^ m"), b.TermAs[Real]("&2"))))
			}))
		weights := a.Conjuncts(
			a.Unfolded(tIn, euclidean_simplex.EuclideanSimplexDef),
			"t has k + 1 coordinates",
			"they are nonnegative",
			"they sum to 1")
		total := a.Have(
			"the coordinates on 0 .. k, which are those below k + 1, total 1",
			"Σ_{j∈0 .. k} t(j) = &1",
			ByArith(weights[2], num_segment.BelowStrict.At(size)))
		a.Show(
			"the realization combines the vertices of v by the weights "+
				"t, so it lies in the closed ball about v(0), which is convex",
			By(
				weights[1],
				near,
				total,
				convex_topology.ClosedBallConvex.At(
					size,
					a.TermAs[Fun[Nat, Real]]("v(0)"),
					a.TermAs[Real]("&2 * (&k / (&k + &1)) ^ m")),
				At(
					AffineMapIn,
					a.TermAs[Set[Fun[Nat, Real]]]("{x:(num → real) | ‖x - v(0)‖_(k + 1) ≤ &2 * (&k / (&k + &1)) ^ m}"),
					k,
					v,
					t)))
	}),
})}

// IteratedSubdivisionFine — for every δ > 0 some iterated subdivision of
// the standard k-simplex realizes each of its simplices within δ of the
// simplex's first vertex: the radius 2·(k/(k + 1))ᵐ falls below δ at some
// m, the ratio k/(k + 1) being less than one.
var IteratedSubdivisionFine = iteratedSubdivisionFineThm{family.Add(registry.ProofEntry{
	Name: "IteratedSubdivisionFine",
	Key:  "prop_73ea6667eaa0d4e3",
	Build: family.Theorem(Statement{
		Binders: "∀k:num. ∀δ:real.",
		Hypotheses: []string{
			"&0 < δ",
		},
		Conclusion: "∃m:num. ∀v:(num → num → real). ∀t:(num → real). " +
			"    v ∈ affine_subdivision_iterate_simplices(m, k, standard_vertices(k)) ∧ " +
			"    t ∈ euclidean_simplex(k) ⇒ " +
			"    ‖affine_map(k, v, t) - v(0)‖_(k + 1) < δ",
	}, func(a *Argument, k *Expr[Nat], δ *Expr[Real], positive Fact) {
		m, small := a.UnpackAs[Nat](
			GroupPremises(positive, real_sequences.PowerRatioSmall.At(k, a.TermAs[Real]("&2"), δ)),
			"m")
		a.Take(m)
		v := a.FixAs[Fun[Nat, Fun[Nat, Real]]]("v")
		t := a.FixAs[Fun[Nat, Real]]("t")
		given := a.Conjuncts(
			a.Assume(),
			"v is a simplex of the m-th subdivision of the standard simplex",
			"t is a point of Δᵏ")
		a.Show(
			"the realization lies within 2·(k/(k + 1))ᵐ of v(0), and that is less than δ",
			ByArith(small, given[0], given[1], IteratedSubdivisionSmall.At(k, m, v, t)))
	}),
})}

// SubdivisionRealizationIn — the realization of a simplex w of the barycentric
// subdivision of a k-simplex v lies in the realization of v. The image of Δᵏ
// under the affine map of v is convex, the map being linear, and holds the
// vertices of v, the images of the standard vertices; so it holds every
// vertex of w, and with them every combination the realization of w makes.
var SubdivisionRealizationIn = subdivisionRealizationInThm{family.Add(registry.ProofEntry{
	Name: "SubdivisionRealizationIn",
	Key:  "prop_2ea833cbdf40f73d",
	Build: family.Theorem(Statement{
		Binders: "∀k:num. ∀v w:(num → num → real). ∀t:(num → real).",
		Hypotheses: []string{
			"w ∈ affine_subdivision_simplices(k, v)",
			"t ∈ euclidean_simplex(k)",
		},
		Conclusion: "affine_map(k, w, t) ∈ image(affine_map(k, v), euclidean_simplex(k))",
	}, func(
		a *Argument,
		k *Expr[Nat],
		v, w *Arrow[Nat, Fun[Nat, Real]],
		t *Arrow[Nat, Real],
		subdivided, inΔ Fact,
	) {
		type point = Fun[Nat, Real]
		simplex := a.TermAs[Set[point]]("euclidean_simplex(k)")
		image := a.TermAs[Set[point]]("image(affine_map(k, v), euclidean_simplex(k))")
		convexImage := a.Have(
			"the affine map of v being linear and Δᵏ convex, the realization of v is convex",
			"convex(image(affine_map(k, v), euclidean_simplex(k)))",
			By(
				AffineMapLinear.At(k, v),
				euclidean_simplex.SimplexConvex.At(k),
				convex.LinearImage.At(a.TermAs[Fun2[point, Nat, Real]]("affine_map(k, v)"), simplex)))
		realize := a.Conjuncts(
			StandardVerticesRealize.At(k),
			"the standard vertices are a k-simplex of Δᵏ",
			"they realize a sequence zero past k as itself")
		standard := a.Conjuncts(
			a.Unfolded(realize[0], AffineSimplicesDef),
			"the standard vertices up to k lie in Δᵏ",
			"past k they are the zero sequence")
		vertices := a.Have(
			"it holds the vertices of v, the images of the standard vertices",
			"∀j:num. j ≤ k ⇒ v(j) ∈ image(affine_map(k, v), euclidean_simplex(k))",
			Derive(func(b *Argument) {
				j := b.FixAs[Nat]("j")
				below := b.Assume()
				b.Do(Simp(Fwd(set_basic.InImage)))
				b.Take(b.TermAs[point]("standard_vertices(k, j)"))
				b.Show(
					"v(j) is the image of the j-th standard vertex, a point of Δᵏ",
					By(below, standard[0].At(j), AffineMapStandardVertex.At(k, v, j)))
			}))
		corners := a.Have(
			"being convex, it holds the vertices of w, a simplex of the subdivision of v",
			"∀p:num. p ≤ k ⇒ w(p) ∈ image(affine_map(k, v), euclidean_simplex(k))",
			Derive(func(b *Argument) {
				p := b.FixAs[Nat]("p")
				below := b.Assume()
				b.Show(
					"by the vertices of v it holds",
					By(convexImage, vertices, below, subdivided, SubdivisionVertexIn.At(image, k, v, w, p)))
			}))
		weights := a.Conjuncts(
			a.Unfolded(inΔ, euclidean_simplex.EuclideanSimplexDef),
			"t has k + 1 coordinates",
			"they are nonnegative",
			"they sum to 1")
		total := a.Have(
			"the coordinates on 0 .. k, which are those below k + 1, total 1",
			"Σ_{j∈0 .. k} t(j) = &1",
			ByArith(weights[2], num_segment.BelowStrict.At(a.TermAs[Nat]("k + 1"))))
		zero := a.TermAs[Nat]("0")
		a.Show(
			"the realization of w at t combines the vertices "+
				"of w by the weights t, which the convex image holds",
			By(
				convexImage,
				weights[1],
				corners,
				total,
				AffineMapDef.At(k, w, t),
				num_segment.Finite.At(zero, k),
				convex.Combination.At(image, a.TermAs[Set[Nat]]("0 .. k"), t, w)))
	}),
})}
