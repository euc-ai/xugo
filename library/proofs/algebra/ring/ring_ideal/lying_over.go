// lying_over.go — lying over along a linear map: a maximal ideal m of a
// subring S of B is the trace on S of a maximal ideal of B when an S-linear
// map from B fixing one lands in a ring T where m lies in an ideal missing
// one, as when B retracts onto S S-linearly.

package ring_ideal

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/registry"
)

// LyingOverLinearMap — let B be a subring of R holding the subring S, and r a
// map from B to a subring T of R that is additive and S-linear and fixes one.
// If a maximal ideal m of S lies in an ideal M of T missing one, then m is the
// trace S ∩ n of a maximal ideal n of B. The members x of B with r(x·v) in M
// for every v in B form an ideal E of B; it holds m, since r(x·v) = x·r(v)
// for x in S, and not one, since r(one) = one lies outside M. A maximal ideal
// n of B above E meets S in an ideal of S holding m and not one, which the
// maximality of m makes m itself.
var LyingOverLinearMap = lyingOverLinearMapThm{family.Add(registry.ProofEntry{
	Name: "LyingOverLinearMap",
	Key:  "prop_f257aefe997759fb",
	Build: family.Theorem(Statement{
		Binders: "∀R:comm_ring_on(A). ∀S T B m M:set(A). ∀r:(A → A).",
		Hypotheses: []string{
			"subring(R, S)",
			"subring(R, T)",
			"subring(R, B)",
			"S ⊆ B",
			"∀x:A. x ∈ B ⇒ r(x) ∈ T",
			"∀x y:A. x ∈ B ∧ y ∈ B ⇒ r(x + y) = r(x) + r(y)",
			"∀s x:A. s ∈ S ∧ x ∈ B ⇒ r(s * x) = s * r(x)",
			"r(R.one) = R.one",
			"maximal_ideal(restrict_ring(R, S), m)",
			"ring_ideal(restrict_ring(R, T), M)",
			"m ⊆ M",
			"R.one ∉ M",
		},
		Conclusion: "∃n:set(A). maximal_ideal(restrict_ring(R, B), n) ∧ S ∩ n = m",
	}, func(
		a *Argument,
		R comm_ring.CommRingFact[on.R],
		S, T, B, m, M *Expr[Set[A]],
		r *Arrow[A, A],
		h Fact,
	) {
		parts := a.Conjuncts(
			h,
			"S is a subring of R",
			"T is a subring of R",
			"B is a subring of R",
			"S lies in B",
			"r maps B into T",
			"r is additive on B",
			"r is S-linear on B",
			"r fixes one",
			"m is a maximal ideal of S",
			"M is an ideal of T",
			"M holds m",
			"M does not hold one")
		subS, subT, subB, inside, into, additive, linear, fixesOne, maximal, idealM, holdsm, oneOut :=
			parts[0], parts[1], parts[2], parts[3], parts[4], parts[5], parts[6], parts[7], parts[8], parts[9],
			parts[10], parts[11]
		ring := a.TermAs[RingOps[A]]("R")
		small := a.TermAs[RingOps[A]]("restrict_ring(R, S)")
		target := a.TermAs[RingOps[A]]("restrict_ring(R, T)")
		big := a.TermAs[RingOps[A]]("restrict_ring(R, B)")
		mFacts := a.Have(
			"m lies in S and holds zero",
			"m ⊆ S ∧ R.zero ∈ m",
			By(maximal, MaximalIdealIdeal.At(small, m), IdealSubset.At(small, m), IdealZero.At(small, m)))
		inRing := a.Have(
			"S, T and B lie in R",
			"S ⊆ R.carrier ∧ T ⊆ R.carrier ∧ B ⊆ R.carrier",
			By(
				subS,
				subT,
				subB,
				comm_ring.SubringSubset.At(ring, S),
				comm_ring.SubringSubset.At(ring, T),
				comm_ring.SubringSubset.At(ring, B)))
		commutes := comm_monoid.CommOn.Read(comm_ring.MulMonoidOn.Read(R)).AsFact()
		E, eDef := a.LetAs[Set[A]]("E", "{x:A | x ∈ B ∧ (∀v:A. v ∈ B ⇒ r(x * v) ∈ M)}")
		holdsM := a.Have(
			"E holds m: for x in m and v in B, r(x·v) = x·r(v), a multiple of x ∈ M by r(v) in T",
			"m ⊆ E",
			Simp(Fwd(set_basic.SubsetDef)),
			Derive(func(b *Argument) {
				x := b.FixAs[A]("x")
				xIn := b.Assume()
				multiples := b.Have(
					"r(x·v) lies in M for every v in B",
					"∀v:A. v ∈ B ⇒ r(x * v) ∈ M",
					Derive(func(c *Argument) {
						v := c.FixAs[A]("v")
						vIn := c.Assume()
						rv := r.Apply(v)
						where := c.Have(
							"x lies in S and in M, r(v) in T, and both in R",
							"x ∈ S ∧ x ∈ M ∧ r(v) ∈ T ∧ x ∈ R.carrier ∧ r(v) ∈ R.carrier",
							BySets(xIn, vIn, mFacts, holdsm, into.At(v), inRing))
						c.Show(
							"r(x·v) = x·r(v) = r(v)·x, which M absorbs",
							By(where, vIn, idealM, linear.At(x, v), commutes.At(x, rv), IdealMul.At(target, M, rv, x)))
					}))
				b.Show(
					"so x lies in E",
					BySets(eDef, xIn, mFacts, inside, multiples))
			}))
		closedAdd := a.Have(
			"E is closed under addition: r((x + y)·v) = r(x·v) + r(y·v)",
			"∀x y:A. x ∈ E ∧ y ∈ E ⇒ x + y ∈ E",
			Derive(func(b *Argument) {
				x, y := b.FixAs[A]("x"), b.FixAs[A]("y")
				given := b.Conjuncts(
					b.Have(
						"x and y lie in B, and r carries their multiples by B into M",
						"x ∈ B ∧ y ∈ B ∧ (∀v:A. v ∈ B ⇒ r(x * v) ∈ M ∧ r(y * v) ∈ M)",
						BySets(eDef, b.Assume())),
					"x lies in B",
					"y lies in B",
					"r carries x·B and y·B into M")
				sums := b.Have(
					"r((x + y)·v) lies in M for every v in B",
					"∀v:A. v ∈ B ⇒ r((x + y) * v) ∈ M",
					Derive(func(c *Argument) {
						v := c.FixAs[A]("v")
						vIn := c.Assume()
						xv, yv := c.TermAs[A]("x * v"), c.TermAs[A]("y * v")
						products := c.Have(
							"x, y and v lie in R, and x·v and y·v in B",
							"x ∈ R.carrier ∧ y ∈ R.carrier ∧ v ∈ R.carrier ∧ x * v ∈ B ∧ y * v ∈ B",
							BySets(
								given[0],
								given[1],
								vIn,
								inRing,
								subB,
								comm_ring.SubringMul.At(ring, B, x, v),
								comm_ring.SubringMul.At(ring, B, y, v)))
						distributes := c.Have(
							"(x + y)·v = x·v + y·v",
							"(x + y) * v = x * v + y * v",
							ByArith(R, products))
						c.Show(
							"r((x + y)·v) = r(x·v) + r(y·v), a sum of members of M",
							By(
								distributes,
								products,
								vIn,
								idealM,
								given[2].At(v),
								additive.At(xv, yv),
								IdealAdd.At(target, M, r.Apply(xv), r.Apply(yv))))
					}))
				b.Show(
					"so x + y lies in E",
					BySets(eDef, given[0], given[1], sums, subB, comm_ring.SubringAdd.At(ring, B, x, y)))
			}))
		absorbs := a.Have(
			"E absorbs B: r(w·x·v) = r(x·(w·v)) with w·v in B",
			"∀w x:A. w ∈ B ∧ x ∈ E ⇒ w * x ∈ E",
			Derive(func(b *Argument) {
				w, x := b.FixAs[A]("w"), b.FixAs[A]("x")
				given := b.Conjuncts(
					b.Have(
						"w and x lie in B, and r carries the multiples of x by B into M",
						"w ∈ B ∧ x ∈ B ∧ (∀v:A. v ∈ B ⇒ r(x * v) ∈ M)",
						BySets(eDef, b.Assume())),
					"w lies in B",
					"x lies in B",
					"r carries x·B into M")
				multiples := b.Have(
					"r(w·x·v) lies in M for every v in B",
					"∀v:A. v ∈ B ⇒ r(w * x * v) ∈ M",
					Derive(func(c *Argument) {
						v := c.FixAs[A]("v")
						vIn := c.Assume()
						products := c.Have(
							"w, x and v lie in R, and w·v in B",
							"w ∈ R.carrier ∧ x ∈ R.carrier ∧ v ∈ R.carrier ∧ w * v ∈ B",
							BySets(given[0], given[1], vIn, inRing, subB, comm_ring.SubringMul.At(ring, B, w, v)))
						regroup := c.Have(
							"w·x·v = x·(w·v)",
							"w * x * v = x * (w * v)",
							ByArith(R, products))
						c.Show(
							"r(w·x·v) = r(x·(w·v)), and w·v lies in B",
							By(Normalized, regroup, products, given[2].At(c.TermAs[A]("w * v"))))
					}))
				b.Show(
					"so w·x lies in E",
					BySets(eDef, given[0], given[1], multiples, subB, comm_ring.SubringMul.At(ring, B, w, x)))
			}))
		ideal := a.Have(
			"so E is an ideal of B",
			"ring_ideal(restrict_ring(R, B), E)",
			Simp(Fwd(RingIdealDef)),
			BySets(eDef, holdsM, mFacts, closedAdd, absorbs))
		square := a.Have(
			"one lies in B and is its own square",
			"R.one ∈ B ∧ R.one * R.one = R.one",
			ByArith(R, subB, comm_ring.SubringOne.At(ring, B)))
		proper := a.Have(
			"E does not hold one: r(one·one) = r(one) = one lies outside M",
			"R.one ∉ E",
			BySets(eDef, fixesOne, oneOut, square))
		ringB := a.Have(
			"B is a ring under R's operations",
			"comm_ring_on(restrict_ring(R, B))",
			By(subB, comm_ring.SubringRingOn.Read(R).At(B)))
		n, above := a.ObtainAs[Set[A]](
			"a maximal ideal n of B above E",
			"∃n:set(A). maximal_ideal(restrict_ring(R, B), n) ∧ E ⊆ n",
			By(ideal, proper, ExistsMaximalAbove.Read(ringB).At(E)))
		trace := a.TermAs[Set[A]]("S ∩ n")
		contracted := a.Have(
			"S ∩ n is an ideal of S holding m and not one",
			"ring_ideal(restrict_ring(R, S), S ∩ n) ∧ m ⊆ S ∩ n ∧ R.one ∉ S ∩ n",
			BySets(
				subS,
				inside,
				above,
				holdsM,
				mFacts,
				MaximalIdealIdeal.At(big, n),
				MaximalIdealProper.At(big, n),
				IdealContraction.At(ring, S, B, n)))
		a.Take(n)
		a.Show(
			"n is maximal in B, and S ∩ n, an ideal of S above m without one, is m",
			By(Normalized, maximal, above, contracted, MaximalIdealMaximal.At(small, m, trace)))
	}),
})}

// LyingOverRetraction — when a subring B of R retracts onto its subring S by
// a map r that is S-linear and fixes one, every maximal ideal m of S is the
// trace S ∩ n of a maximal ideal n of B: lying over along the linear map r
// into S, where m is an ideal holding itself and missing one.
var LyingOverRetraction = lyingOverRetractionThm{family.Add(registry.ProofEntry{
	Name: "LyingOverRetraction",
	Key:  "prop_436a1693281b0520",
	Build: family.Theorem(Statement{
		Binders: "∀R:comm_ring_on(A). ∀S B m:set(A). ∀r:(A → A).",
		Hypotheses: []string{
			"subring(R, S)",
			"subring(R, B)",
			"S ⊆ B",
			"∀x:A. x ∈ B ⇒ r(x) ∈ S",
			"∀x y:A. x ∈ B ∧ y ∈ B ⇒ r(x + y) = r(x) + r(y)",
			"∀s x:A. s ∈ S ∧ x ∈ B ⇒ r(s * x) = s * r(x)",
			"r(R.one) = R.one",
			"maximal_ideal(restrict_ring(R, S), m)",
		},
		Conclusion: "∃n:set(A). maximal_ideal(restrict_ring(R, B), n) ∧ S ∩ n = m",
	}, func(
		a *Argument,
		R comm_ring.CommRingFact[on.R],
		S, B, m *Expr[Set[A]],
		r *Arrow[A, A],
		h Fact,
	) {
		parts := a.Conjuncts(
			h,
			"S is a subring of R",
			"B is a subring of R",
			"S lies in B",
			"r maps B into S",
			"r is additive on B",
			"r is S-linear on B",
			"r fixes one",
			"m is a maximal ideal of S")
		maximal := parts[7]
		small := a.TermAs[RingOps[A]]("restrict_ring(R, S)")
		a.Show(
			"m, an ideal of S missing one, lies under a maximal ideal of B along r",
			By(
				parts[0],
				parts[1],
				parts[2],
				parts[3],
				parts[4],
				parts[5],
				parts[6],
				maximal,
				MaximalIdealIdeal.At(small, m),
				MaximalIdealProper.At(small, m),
				set_order.SubsetRefl.At(m),
				LyingOverLinearMap.Read(R).At(S, S, B, m, m, r)))
	}),
})}
