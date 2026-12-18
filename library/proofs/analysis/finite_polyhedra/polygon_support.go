package finite_polyhedra

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/real/real_order_ring"
	"github.com/euc-ai/xugo/library/proofs/real/real_sup_inf"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/proofs/sets/set_product"
	"github.com/euc-ai/xugo/library/proofs/vector/euclidean"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_space"
	"github.com/euc-ai/xugo/library/registry"
)

// PlaneDotCoordinates — the dot product read in the plane is the sum of
// the products of the first two coordinates: it is the sum of the
// coordinate products below 2, and that sum has two terms.
var PlaneDotCoordinates = planeDotCoordinatesThm{family.Add(registry.ProofEntry{
	Name: "PlaneDotCoordinates",
	Key:  "prop_72e2ca207697275e",
	Build: family.Theorem(
		"∀u v:(num → real). dot⟨2⟩(real_add, real_mul, u, v) = u(0) * v(0) + u(1) * v(1)",
		func(a *Argument, u, v *Arrow[Nat, Real]) {
			two := a.TermAs[Nat]("2")
			a.Show(
				"the dot product is the sum of the coordinate products below 2, which has two terms",
				ByArith(
					euclidean.DotIsSum.At(a.VecAt[Real](two, "u"), a.VecAt[Real](two, "v")),
					real_sum.BelowClauses.At(a.TermAs[Fun[Nat, Real]]("λi:num. u(i) * v(i)"))))
		}),
})}

// PointBelowSupport — the support function of a finite set bounds the
// dot product with each of its points: the values of the dot product
// on the set are finitely many, and a finite set of reals lies below its
// supremum.
var PointBelowSupport = pointBelowSupportThm{family.Add(registry.ProofEntry{
	Name: "PointBelowSupport",
	Key:  "prop_6a860ba5d2bfe45",
	Build: family.Theorem(
		Statement{
			Binders: "∀S:set(num → real). ∀v u:(num → real).",
			Hypotheses: []string{
				"finite(S)",
				"v ∈ S",
			},
			Conclusion: "dot⟨2⟩(real_add, real_mul, v, u) ≤ plane_support(S, u)",
			Abbrev: Abbrev{
				{Name: "values", Text: "{dot⟨2⟩(real_add, real_mul, w, u):real | w:num → real | w ∈ S}"},
			},
		},
		func(a *Argument, S *Expr[Set[Fun[Nat, Real]]], v, u *Arrow[Nat, Real], finiteS, vIn Fact) {
			value := a.TermAs[Fun[Fun[Nat, Real], Real]]("λw:num → real. dot⟨2⟩(real_add, real_mul, w, u)")
			asImage := a.Have(
				"the values of the dot product with u on S are the image of S",
				"«values» = image(λw:num → real. dot⟨2⟩(real_add, real_mul, w, u), S)",
				BySets())
			finiteValues := a.Have(
				"so they are finitely many",
				"finite(«values»)",
				By(finiteS, asImage, finite_set.FiniteImage.At(value, S)))
			member := a.Have(
				"the value at v is one of them",
				"dot⟨2⟩(real_add, real_mul, v, u) ∈ «values»",
				BySets(vIn))
			nonempty := a.Have(
				"so there is at least one",
				"«values» ≠ ∅",
				BySets(vIn))
			a.Show(
				"a finite nonempty set of reals lies below its supremum",
				Simp(Fwd(PlaneSupportDef)),
				By(finiteValues, nonempty, member, real_sup_inf.SupFiniteAttained))
		}),
})}

// SupportAttained — the support of a finite nonempty set of the plane in a direction is the
// value of one of its vertices: the values of finitely many vertices have a greatest element.
var SupportAttained = supportAttainedThm{family.Add(registry.ProofEntry{
	Name: "SupportAttained",
	Key:  "prop_d34e74728a0d4b74",
	Build: family.Theorem(Statement{
		Binders:    "∀S:set(num → real). ∀u:(num → real).",
		Hypotheses: []string{"finite(S)", "S ≠ ∅"},
		Conclusion: "∃x:(num → real). x ∈ S ∧ plane_support(S, u) = dot⟨2⟩(real_add, real_mul, x, u)",
	}, func(a *Argument, S *Expr[Set[Fun[Nat, Real]]], u *Arrow[Nat, Real], finite, nonempty Fact) {
		value := a.TermAs[Fun[Fun[Nat, Real], Real]]("λx:(num → real). dot⟨2⟩(real_add, real_mul, x, u)")
		V, VDef := a.LetAs[Set[Real]]("V", "image(λx:(num → real). dot⟨2⟩(real_add, real_mul, x, u), S)")
		supremum := a.Have(
			"the support is the supremum of the values the vertices take",
			"plane_support(S, u) = sup(V)",
			Simp(Fwd(PlaneSupportDef), Fwd(set_image.SimpleImage)),
			VDef.Rw(),
			Basic())
		values := a.Have(
			"finitely many vertices take finitely many values, and at least one",
			"finite(V) ∧ V ≠ ∅",
			VDef.Rw(),
			By(finite, nonempty, finite_set.FiniteImage.At(value, S), set_image.ImageEqEmpty.At(value, S)))
		greatest := a.Have(
			"the supremum of finitely many values is one of them",
			"sup(V) ∈ V",
			By(values, real_sup_inf.SupFiniteAttained.At(V)))
		a.Show(
			"a vertex taking the greatest value attains the support",
			By(greatest, supremum, VDef, set_basic.InImage.At(value, S, a.TermAs[Real]("sup(V)"))))
	}),
})}

// SupportLeastBound — a bound on the dot product with every point of a
// nonempty set bounds its support function: the values of the dot
// product are a nonempty set of reals below the bound, and so is their
// supremum.
var SupportLeastBound = supportLeastBoundThm{family.Add(registry.ProofEntry{
	Name: "SupportLeastBound",
	Key:  "prop_709981de382560bd",
	Build: family.Theorem(
		Statement{
			Binders: "∀S:set(num → real). ∀u:(num → real). ∀c:real.",
			Hypotheses: []string{
				"S ≠ ∅",
				"∀v:(num → real). v ∈ S ⇒ dot⟨2⟩(real_add, real_mul, v, u) ≤ c",
			},
			Conclusion: "plane_support(S, u) ≤ c",
			Abbrev: Abbrev{
				{Name: "values", Text: "{dot⟨2⟩(real_add, real_mul, w, u):real | w:num → real | w ∈ S}"},
			},
		},
		func(
			a *Argument,
			S *Expr[Set[Fun[Nat, Real]]],
			u *Arrow[Nat, Real],
			c *Expr[Real],
			nonempty, bounded Fact,
		) {
			values := a.Have(
				"the values of the dot product with u on S are a nonempty set of reals below c",
				"«values» ≠ ∅ ∧ (∀t:real. t ∈ «values» ⇒ t ≤ c)",
				BySets(nonempty, bounded))
			a.Show(
				"so their supremum is at most c",
				Simp(Fwd(PlaneSupportDef)),
				By(values, real_sup_inf.SupLessEqBound))
		}),
})}

// WeightedDot — the dot product is linear in its first argument across a
// weighted sum: if W·v agrees with the weighted sum of the points r(k) in
// the two plane coordinates, then W·(v·u) is the weighted sum of the
// r(k)·u. Each dot product is its two coordinate products, and the
// weighted sum splits into its two coordinate sums.
var WeightedDot = weightedDotThm{family.Add(registry.ProofEntry{
	Name: "WeightedDot",
	Key:  "prop_b12514dc3afbf4fe",
	Build: family.Theorem(
		Statement{
			Binders: "∀n:num. ∀c:(num → real). ∀r:(num → num → real). ∀W:real. ∀v u:(num → real).",
			Hypotheses: []string{
				"W * v(0) = Σ_{k<n} c(k) * r(k, 0)",
				"W * v(1) = Σ_{k<n} c(k) * r(k, 1)",
			},
			Conclusion: "W * dot⟨2⟩(real_add, real_mul, v, u) = " +
				"Σ_{k<n} c(k) * dot⟨2⟩(real_add, real_mul, r(k), u)",
		},
		func(a *Argument, n *Expr[Nat], c *Arrow[Nat, Real], r *Arrow2[Nat, Nat, Real], W *Expr[Real],
			v, u *Arrow[Nat, Real], first, second Fact) {
			below := a.TermAs[Set[Nat]]("{k:num | k < n}")
			firstTerms := a.TermAs[Fun[Nat, Real]]("λk:num. c(k) * r(k, 0)")
			secondTerms := a.TermAs[Fun[Nat, Real]]("λk:num. c(k) * r(k, 1)")
			a.Show(
				"read each dot product in coordinates; the weighted sum splits into the two coordinate sums",
				Simp(Fwd(PlaneDotCoordinates)),
				ByArith(
					first,
					second,
					num_segment.FiniteBelowStrict.At(n),
					real_sum.Add.At(
						a.TermAs[Fun[Nat, Real]]("λk:num. c(k) * r(k, 0) * u(0)"),
						a.TermAs[Fun[Nat, Real]]("λk:num. c(k) * r(k, 1) * u(1)"),
						below),
					real_sum.ScalarRight.At(a.TermAs[Real]("u(0)"), firstTerms, below),
					real_sum.ScalarRight.At(a.TermAs[Real]("u(1)"), secondTerms, below),
					real_sum.CongruenceEverywhere.At(
						below,
						a.TermAs[Fun[Nat, Real]]("λk:num. c(k) * (r(k, 0) * u(0) + r(k, 1) * u(1))"),
						a.TermAs[Fun[Nat, Real]]("λk:num. c(k) * r(k, 0) * u(0) + c(k) * r(k, 1) * u(1)"))))
		}),
})}

// HullHoldsAverage — a weighted average of points of a finite set lies in
// its hull: against every direction u each point is below the support,
// so the weighted sum of the r(k)·u is below the total weight times the
// support, and dividing by the positive total weight leaves v·u below it.
var HullHoldsAverage = hullHoldsAverageThm{family.Add(registry.ProofEntry{
	Name: "HullHoldsAverage",
	Key:  "prop_180e1791beb81ae2",
	Build: family.Theorem(
		Statement{
			Binders: "∀S:set(num → real). ∀n:num. ∀c:(num → real). ∀r:(num → num → real). ∀v:(num → real).",
			Hypotheses: []string{
				"finite(S)",
				"∀k:num. k < n ⇒ r(k) ∈ S ∧ &0 ≤ c(k)",
				"&0 < Σ_{k<n} c(k)",
				"vec⟨2⟩(&0, v)",
				"(Σ_{k<n} c(k)) * v(0) = Σ_{k<n} c(k) * r(k, 0)",
				"(Σ_{k<n} c(k)) * v(1) = Σ_{k<n} c(k) * r(k, 1)",
			},
			Conclusion: "v ∈ plane_hull(S)",
		},
		func(
			a *Argument,
			S *Expr[Set[Fun[Nat, Real]]],
			n *Expr[Nat],
			c *Arrow[Nat, Real],
			r *Arrow2[Nat, Nat, Real],
			v *Arrow[Nat, Real],
			finiteS, points, positive, plane, first, second Fact,
		) {
			below := a.TermAs[Set[Nat]]("{k:num | k < n}")
			total := a.TermAs[Real]("Σ_{k<n} c(k)")
			bound := a.Have(
				"against every direction the dot product with v is at most the support of S",
				"∀u:(num → real). dot⟨2⟩(real_add, real_mul, v, u) ≤ plane_support(S, u)",
				Derive(func(b *Argument) {
					u := b.FixAs[Fun[Nat, Real]]("u")
					support := b.TermAs[Real]("plane_support(S, u)")
					termwise := b.Have(
						"each weighted value is at most the weighted support",
						"∀k:num. k < n ⇒ c(k) * dot⟨2⟩(real_add, real_mul, r(k), u) ≤ c(k) * plane_support(S, u)",
						Derive(func(d *Argument) {
							k := d.FixAs[Nat]("k")
							kBelow := d.Assume()
							d.Show(
								"r(k) is a point of S, and its weight is nonnegative",
								By(
									finiteS,
									points.At(k),
									kBelow,
									At(PointBelowSupport, S, d.TermAs[Fun[Nat, Real]]("r(k)"), u),
									real_order_ring.LessEqMulLeft.At(
										d.TermAs[Real]("c(k)"),
										d.TermAs[Real]("dot⟨2⟩(real_add, real_mul, r(k), u)"),
										support)))
						}))
					b.Show(
						"sum the termwise bounds and divide by the positive total weight",
						ByArith(
							termwise,
							positive,
							GroupPremises(first, second, At(WeightedDot, n, c, r, total, v, u)),
							num_segment.FiniteBelowStrict.At(n),
							real_sum.Monotone.At(
								below,
								b.TermAs[Fun[Nat, Real]]("λk:num. c(k) * dot⟨2⟩(real_add, real_mul, r(k), u)"),
								b.TermAs[Fun[Nat, Real]]("λk:num. c(k) * plane_support(S, u)")),
							real_sum.ScalarRight.At(support, c, below)))
				}))
			a.Show(
				"v is a plane vector below the support of S in every direction",
				Unfold(PlaneHullDef),
				By(plane, bound))
		}),
})}

// SupportSumBound — a bound on s·y + t·z over all pairs of points of two
// nonempty sets bounds the sum of their support functions: for a fixed t
// the bound caps the support of S at y, and that cap in turn bounds the
// support of T at z.
var SupportSumBound = supportSumBoundThm{family.Add(registry.ProofEntry{
	Name: "SupportSumBound",
	Key:  "prop_4ebbfcfae03a9e84",
	Build: family.Theorem(
		Statement{
			Binders: "∀S T:set(num → real). ∀y z:(num → real). ∀m:real.",
			Hypotheses: []string{
				"S ≠ ∅",
				"T ≠ ∅",
				"∀s t:(num → real). " +
					"    s ∈ S ∧ t ∈ T ⇒ dot⟨2⟩(real_add, real_mul, s, y) + dot⟨2⟩(real_add, real_mul, t, z) ≤ m",
			},
			Conclusion: "plane_support(S, y) + plane_support(T, z) ≤ m",
		},
		func(a *Argument, S, T *Expr[Set[Fun[Nat, Real]]], y, z *Arrow[Nat, Real], m *Expr[Real],
			nonemptyS, nonemptyT, pairs Fact) {
			perPoint := a.Have(
				"each point of T leaves room for the support of S at y",
				"∀t:(num → real). t ∈ T ⇒ dot⟨2⟩(real_add, real_mul, t, z) ≤ m - plane_support(S, y)",
				Derive(func(b *Argument) {
					t := b.FixAs[Fun[Nat, Real]]("t")
					tIn := b.Assume()
					perS := b.Have(
						"every point of S has s·y at most m − t·z",
						"∀s:(num → real). s ∈ S ⇒ dot⟨2⟩(real_add, real_mul, s, y) ≤ m - dot⟨2⟩(real_add, real_mul, t, z)",
						Derive(func(d *Argument) {
							s := d.FixAs[Fun[Nat, Real]]("s")
							sIn := d.Assume()
							d.Show(
								"the pair bound at s and t",
								ByArith(sIn, tIn, pairs.At(s, t)))
						}))
					b.Show(
						"so the support of S at y is at most m − t·z",
						ByArith(
							nonemptyS,
							perS,
							At(SupportLeastBound, S, y, b.TermAs[Real]("m - dot⟨2⟩(real_add, real_mul, t, z)"))))
				}))
			a.Show(
				"so the support of T at z is at most m minus the support of S at y",
				ByArith(
					nonemptyT,
					perPoint,
					At(SupportLeastBound, T, z, a.TermAs[Real]("m - plane_support(S, y)"))))
		}),
})}

// BalancedWeightsBound — weak duality for the two hulls: weights on pairs
// of points, one of S and one of T, whose S-average and T-average agree
// give at most the total weight times any bound m that the dot product
// with x keeps on the intersection of the hulls. Without total weight
// every term vanishes; with it, the common average is a point of both
// hulls, so its dot product with x is at most m.
var BalancedWeightsBound = balancedWeightsBoundThm{family.Add(registry.ProofEntry{
	Name: "BalancedWeightsBound",
	Key:  "prop_c76e3f7627d9fbc4",
	Build: family.Theorem(
		Statement{
			Binders: "∀S T:set(num → real). " +
				"∀x:(num → real). " +
				"∀m:real. " +
				"∀N:num. " +
				"∀w:(num → real). " +
				"∀r q:(num → num → real).",
			Hypotheses: []string{
				"finite(S)",
				"finite(T)",
				"∀v:(num → real). v ∈ plane_hull(S) ∩ plane_hull(T) ⇒ dot⟨2⟩(real_add, real_mul, v, x) ≤ m",
				"∀i:num. i < N ⇒ r(i) ∈ S ∧ q(i) ∈ T ∧ &0 ≤ w(i)",
				"Σ_{i<N} w(i) * (r(i, 0) - q(i, 0)) = &0",
				"Σ_{i<N} w(i) * (r(i, 1) - q(i, 1)) = &0",
			},
			Conclusion: "Σ_{i<N} w(i) * dot⟨2⟩(real_add, real_mul, q(i), x) ≤ (Σ_{i<N} w(i)) * m",
		},
		func(
			a *Argument,
			S, T *Expr[Set[Fun[Nat, Real]]],
			x *Arrow[Nat, Real],
			m *Expr[Real],
			N *Expr[Nat],
			w *Arrow[Nat, Real],
			r, q *Arrow2[Nat, Nat, Real],
			finiteS, finiteT, bounded, points, balance0, balance1 Fact,
		) {
			below := a.TermAs[Set[Nat]]("{i:num | i < N}")
			total := a.TermAs[Real]("Σ_{i<N} w(i)")
			weights := a.Have(
				"the weights are nonnegative",
				"∀i:num. i < N ⇒ &0 ≤ w(i)",
				By(points))
			a.Cases(a.Term("Σ_{i<N} w(i) = &0"))
			a.When(
				"with no total weight every weight vanishes, and so does the weighted sum",
				func(b *Argument, zero Fact) {
					vanish := b.Have(
						"every weighted term is zero",
						"∀i:num. i < N ⇒ w(i) * dot⟨2⟩(real_add, real_mul, q(i), x) = &0",
						Derive(func(d *Argument) {
							i := d.FixAs[Nat]("i")
							iBelow := d.Assume()
							d.Show(
								"a sum of nonnegative terms vanishes only when each term does",
								ByArith(
									weights,
									iBelow,
									zero,
									num_segment.FiniteBelowStrict.At(N),
									real_sum.NonnegEqZero.At(below, w, i)))
						}))
					sum := b.Have(
						"so the weighted sum vanishes",
						"Σ_{i<N} w(i) * dot⟨2⟩(real_add, real_mul, q(i), x) = &0",
						By(vanish, real_sum.EqZero))
					b.Show(
						"both sides are zero",
						ByArith(zero, sum))
				})
			a.Otherwise(
				"with positive total weight the common average of the pairs lies in both hulls",
				func(b *Argument, nonzero Fact) {
					positive := b.Have(
						"the total weight is positive",
						"&0 < Σ_{i<N} w(i)",
						ByArith(nonzero, weights, real_sum.Nonneg.At(below, w)))
					v, vDef := b.LetAs[Fun[Nat, Real]](
						"v",
						"λj:num. COND(j < 2, (Σ_{i<N} w(i) * q(i, j)) / Σ_{i<N} w(i), &0)")
					tAverage := b.Have(
						"v is the weighted average of the points of T",
						"(Σ_{i<N} w(i)) * v(0) = Σ_{i<N} w(i) * q(i, 0) ∧ (Σ_{i<N} w(i)) * v(1) = Σ_{i<N} w(i) * q(i, 1)",
						ByArith(nonzero, vDef))
					balanced := b.Have(
						"the two weighted sums agree in each coordinate",
						"Σ_{i<N} w(i) * r(i, 0) = Σ_{i<N} w(i) * q(i, 0) ∧ Σ_{i<N} w(i) * r(i, 1) = Σ_{i<N} w(i) * q(i, 1)",
						ByArith(
							balance0,
							balance1,
							num_segment.FiniteBelowStrict.At(N),
							real_sum.Sub.At(
								below,
								b.TermAs[Fun[Nat, Real]]("λi:num. w(i) * r(i, 0)"),
								b.TermAs[Fun[Nat, Real]]("λi:num. w(i) * q(i, 0)")),
							real_sum.Sub.At(
								below,
								b.TermAs[Fun[Nat, Real]]("λi:num. w(i) * r(i, 1)"),
								b.TermAs[Fun[Nat, Real]]("λi:num. w(i) * q(i, 1)")),
							real_sum.CongruenceEverywhere.At(
								below,
								b.TermAs[Fun[Nat, Real]]("λi:num. w(i) * (r(i, 0) - q(i, 0))"),
								b.TermAs[Fun[Nat, Real]]("λi:num. w(i) * r(i, 0) - w(i) * q(i, 0)")),
							real_sum.CongruenceEverywhere.At(
								below,
								b.TermAs[Fun[Nat, Real]]("λi:num. w(i) * (r(i, 1) - q(i, 1))"),
								b.TermAs[Fun[Nat, Real]]("λi:num. w(i) * r(i, 1) - w(i) * q(i, 1)"))))
					sAverage := b.Have(
						"so v is also the weighted average of the points of S",
						"(Σ_{i<N} w(i)) * v(0) = Σ_{i<N} w(i) * r(i, 0) ∧ (Σ_{i<N} w(i)) * v(1) = Σ_{i<N} w(i) * r(i, 1)",
						ByArith(tAverage, balanced))
					plane := b.Have(
						"v is a plane vector",
						"vec⟨2⟩(&0, v)",
						ByArith(vDef, vec_space.VecDef))
					sPoints := b.Have(
						"the first points lie in S",
						"∀i:num. i < N ⇒ r(i) ∈ S ∧ &0 ≤ w(i)",
						By(points))
					tPoints := b.Have(
						"the second points lie in T",
						"∀i:num. i < N ⇒ q(i) ∈ T ∧ &0 ≤ w(i)",
						By(points))
					inS := b.Have(
						"v lies in the hull of S",
						"v ∈ plane_hull(S)",
						By(finiteS, sPoints, positive, plane, sAverage, At(HullHoldsAverage, S, N, w, r, v)))
					inT := b.Have(
						"v lies in the hull of T",
						"v ∈ plane_hull(T)",
						By(finiteT, tPoints, positive, plane, tAverage, At(HullHoldsAverage, T, N, w, q, v)))
					atMost := b.Have(
						"so the dot product of v with x is at most m",
						"dot⟨2⟩(real_add, real_mul, v, x) ≤ m",
						BySets(inS, inT, bounded.At(v)))
					value := b.Have(
						"the total weight times v·x is the weighted sum of the q(i)·x",
						"(Σ_{i<N} w(i)) * dot⟨2⟩(real_add, real_mul, v, x) = "+
							"Σ_{i<N} w(i) * dot⟨2⟩(real_add, real_mul, q(i), x)",
						By(tAverage, At(WeightedDot, N, w, q, total, v, x)))
					b.Show(
						"scale the bound on v·x by the positive total weight",
						ByArith(
							value,
							positive,
							atMost,
							real_order_ring.LessEqMulLeft.At(total, b.TermAs[Real]("dot⟨2⟩(real_add, real_mul, v, x)"), m)))
				})
		}),
})}

// SplitAttainsBound — the dual side of the duality: a bound m that the dot
// product with x keeps on the intersection of the two hulls is attained by
// a split, a plane vector y with the support of S at y and of T at x − y
// summing to at most m. List the pairs of points of S and T; a split is a
// solution of the system s·y + t·(x − y) ≤ m over the pairs, and
// eliminating y leaves certificates that weak duality satisfies.
var SplitAttainsBound = splitAttainsBoundThm{family.Add(registry.ProofEntry{
	Name: "SplitAttainsBound",
	Key:  "prop_cfacba196ec612e",
	Build: family.Theorem(
		Statement{
			Binders: "∀S T:set(num → real). ∀x:(num → real). ∀m:real.",
			Hypotheses: []string{
				"finite(S)",
				"S ≠ ∅",
				"finite(T)",
				"T ≠ ∅",
				"∀v:(num → real). v ∈ plane_hull(S) ∩ plane_hull(T) ⇒ dot⟨2⟩(real_add, real_mul, v, x) ≤ m",
			},
			Conclusion: "∃y:(num → real). " +
				"    vec⟨2⟩(&0, y) ∧ plane_support(S, y) + plane_support(T, vec_add(real_sub, x, y)) ≤ m",
		},
		func(a *Argument, S, T *Expr[Set[Fun[Nat, Real]]], x *Arrow[Nat, Real], m *Expr[Real],
			finiteS, nonemptyS, finiteT, nonemptyT, bounded Fact) {
			pairsFinite := a.Have(
				"there are finitely many pairs of a point of S and a point of T",
				"finite(set_cross(S, T))",
				By(finiteS, finiteT, finite_set.FiniteProduct.At(S, T)))
			_, listing := a.UnpackAs[Fun[Nat, Prod[Fun[Nat, Real], Fun[Nat, Real]]]](
				GroupPremises(
					pairsFinite,
					num_segment.FiniteEnumeration.At(
						a.TermAs[Set[Prod[Fun[Nat, Real], Fun[Nat, Real]]]]("set_cross(S, T)"))),
				"e")
			N, _ := a.LetAs[Nat]("N", "card(set_cross(S, T))")
			lists := a.Conjuncts(
				listing,
				"e lists pairs below N",
				"every pair is listed below N",
				"no pair is listed twice")
			below := a.TermAs[Set[Nat]]("{i:num | i < N}")
			// FiniteProjection at k = 0 eliminates both coordinates of y, which is
			// Farkas' lemma for the pair system: no coordinate stays fixed, so each
			// certificate's residual carries the empty sum Σ_{j<0}, and the solution
			// it returns agrees with x on no index.
			_, projection := a.UnpackAs[Set[Fun[Nat, Real]]](
				FiniteProjection.At(
					N,
					a.TermAs[Nat]("2"),
					a.TermAs[Nat]("0"),
					a.TermAs[Fun2[Nat, Nat, Real]]("λi j:num. fst(e(i), j) - snd(e(i), j)"),
					a.TermAs[Fun[Nat, Real]]("λi:num. m - dot⟨2⟩(real_add, real_mul, snd(e(i)), x)")),
				"C")
			system := a.Conjuncts(
				projection,
				"finitely many certificates",
				"each certificate is nonnegative and cancels both coordinates",
				"the system has a solution exactly when every certificate is satisfied")
			certified := a.Have(
				"every certificate is satisfied",
				Statement{
					Binders:    "∀w:(num → real).",
					Hypotheses: []string{"w ∈ C"},
					Conclusion: "Σ_{i<N} w(i) * " +
						"(Σ_{j<0} (fst(e(i), j) - snd(e(i), j)) * x(j) - " +
						"    (m - dot⟨2⟩(real_add, real_mul, snd(e(i)), x))) ≤ " +
						"&0",
				},
				Derive(func(b *Argument) {
					w := b.FixAs[Fun[Nat, Real]]("w")
					wIn := b.Assume()
					certificate := b.Have(
						"w is nonnegative and balances the two coordinates",
						"(∀i:num. i < N ⇒ &0 ≤ w(i)) ∧ "+
							"Σ_{i<N} w(i) * (fst(e(i), 0) - snd(e(i), 0)) = &0 ∧ "+
							"Σ_{i<N} w(i) * (fst(e(i), 1) - snd(e(i), 1)) = &0",
						By(wIn, system[1].At(w)))
					points := b.Have(
						"each listed pair has its first point in S and its second in T",
						"∀i:num. i < N ⇒ fst(e(i)) ∈ S ∧ snd(e(i)) ∈ T ∧ &0 ≤ w(i)",
						Derive(func(d *Argument) {
							i := d.FixAs[Nat]("i")
							iBelow := d.Assume()
							d.Show(
								"e(i) is a pair of the product",
								By(
									iBelow,
									certificate,
									lists[0].At(i),
									set_product.InCrossProjections.At(
										S,
										T,
										d.TermAs[Prod[Fun[Nat, Real], Fun[Nat, Real]]]("e(i)"))))
						}))
					weak := b.Have(
						"weak duality bounds the weighted values of the second points",
						"Σ_{i<N} w(i) * dot⟨2⟩(real_add, real_mul, snd(e(i)), x) ≤ (Σ_{i<N} w(i)) * m",
						By(
							finiteS,
							finiteT,
							bounded,
							points,
							certificate,
							At(BalancedWeightsBound, S, T, x, m, N, w,
								b.TermAs[Fun2[Nat, Nat, Real]]("λi:num. fst(e(i))"),
								b.TermAs[Fun2[Nat, Nat, Real]]("λi:num. snd(e(i))"))))
					termwise := b.Have(
						"each term is the weighted value less the weighted bound",
						"∀i:num. "+
							"    w(i) * "+
							"    (Σ_{j<0} (fst(e(i), j) - snd(e(i), j)) * x(j) - "+
							"        (m - dot⟨2⟩(real_add, real_mul, snd(e(i)), x))) = "+
							"    w(i) * dot⟨2⟩(real_add, real_mul, snd(e(i)), x) - w(i) * m",
						Derive(func(d *Argument) {
							d.FixAs[Nat]("i")
							d.Show(
								"a sum over no index is zero",
								ByArith(real_sum.BelowClauses.At(
									d.TermAs[Fun[Nat, Real]]("λj:num. (fst(e(i), j) - snd(e(i), j)) * x(j)"))))
						}))
					value := b.TermAs[Fun[Nat, Real]]("λi:num. w(i) * dot⟨2⟩(real_add, real_mul, snd(e(i)), x)")
					b.Show(
						"so the certificate's total is the weighted values less the total weight times m",
						ByArith(
							weak,
							termwise,
							num_segment.FiniteBelowStrict.At(N),
							real_sum.CongruenceEverywhere.At(
								below,
								b.TermAs[Fun[Nat, Real]](
									"λi:num. "+
										"    w(i) * "+
										"    (Σ_{j<0} (fst(e(i), j) - snd(e(i), j)) * x(j) - "+
										"        (m - dot⟨2⟩(real_add, real_mul, snd(e(i)), x)))"),
								b.TermAs[Fun[Nat, Real]](
									"λi:num. w(i) * dot⟨2⟩(real_add, real_mul, snd(e(i)), x) - w(i) * m")),
							real_sum.Sub.At(below, value, b.TermAs[Fun[Nat, Real]]("λi:num. w(i) * m")),
							real_sum.ScalarRight.At(m, w, below)))
				}))
			_, solution := a.ObtainAs[Fun[Nat, Real]](
				"so the system has a solution y",
				"∃y:(num → real). "+
					"    (∀j:num. j < 0 ⇒ y(j) = x(j)) ∧ "+
					"    (∀i:num. "+
					"        i < N ⇒ "+
					"        Σ_{j<2} (fst(e(i), j) - snd(e(i), j)) * y(j) ≤ "+
					"        m - dot⟨2⟩(real_add, real_mul, snd(e(i)), x))",
				By(certified, system[2].At(x)))
			rows := a.Conjuncts(
				solution,
				"nothing is fixed",
				"y satisfies every row")
			Y, YDef := a.LetAs[Fun[Nat, Real]]("Y", "λj:num. COND(j < 2, y(j), &0)")
			plane := a.Have(
				"Y is a plane vector",
				"vec⟨2⟩(&0, Y)",
				ByArith(YDef, vec_space.VecDef))
			pairBound := a.Have(
				"every pair of points satisfies the split bound at Y",
				Statement{
					Binders:    "∀s t:(num → real).",
					Hypotheses: []string{"s ∈ S", "t ∈ T"},
					Conclusion: "dot⟨2⟩(real_add, real_mul, s, Y) + " +
						"dot⟨2⟩(real_add, real_mul, t, vec_add(real_sub, x, Y)) ≤ " +
						"m",
				},
				Derive(func(b *Argument) {
					s := b.FixAs[Fun[Nat, Real]]("s")
					t := b.FixAs[Fun[Nat, Real]]("t")
					both := b.Assume()
					k, listed := b.ObtainAs[Nat](
						"the pair (s, t) is listed",
						"∃k:num. k < N ∧ e(k) = (s, t)",
						By(
							both,
							lists[1].At(b.TermAs[Prod[Fun[Nat, Real], Fun[Nat, Real]]]("(s, t)")),
							set_product.InCross.At(S, T, s, t)))
					at := b.Conjuncts(
						listed,
						"k is below N",
						"e lists (s, t) at k")
					row := b.Simplified(GroupPremises(at[0], rows[1].At(k)), Fwd(at[1]), Fwd(pairs.Fst), Fwd(pairs.Snd))
					expansion := b.Have(
						"the row has two terms",
						"Σ_{j<2} (s(j) - t(j)) * y(j) = (s(0) - t(0)) * y(0) + (s(1) - t(1)) * y(1)",
						ByArith(real_sum.BelowClauses.At(b.TermAs[Fun[Nat, Real]]("λj:num. (s(j) - t(j)) * y(j)"))))
					b.Show(
						"in coordinates the split bound is the row",
						Simp(Fwd(PlaneDotCoordinates), Fwd(vec_space.VecAddDef), Fwd(YDef)),
						ByArith(expansion, row, At(PlaneDotCoordinates, t, x)))
				}))
			a.Take(Y)
			a.Show(
				"the pair bound caps the sum of the two supports",
				By(
					plane,
					nonemptyS,
					nonemptyT,
					pairBound,
					At(SupportSumBound, S, T, Y, a.TermAs[Fun[Nat, Real]]("vec_add(real_sub, x, Y)"), m)))
		}),
})}

// PolygonSupport — for two intersecting convex polygons, the hulls of
// finite sets S and T, the infimal convolution of the support
// functions of S and T at x is the support of the intersection of the
// hulls at x, which is at most both supports. A point of the
// intersection splits its dot product with x as v·y + v·(x − y), below
// the two supports at every split, so the support of the intersection
// is a lower bound of the splits; SplitAttainsBound gives a split
// reaching it.
var PolygonSupport = polygonSupportThm{family.Add(registry.ProofEntry{
	Name: "PolygonSupport",
	Key:  "prop_1a6ca17d182dad01",
	Reading: "For two intersecting convex polygons the infimal convolution of their support " +
		"functions equals the support of their intersection and is bounded by their pointwise minimum.",
	Build: family.Theorem(
		Statement{
			Binders: "∀S T:set(num → real). ∀x:(num → real).",
			Hypotheses: []string{
				"finite(S)",
				"S ≠ ∅",
				"finite(T)",
				"T ≠ ∅",
				"plane_hull(S) ∩ plane_hull(T) ≠ ∅",
				"vec⟨2⟩(real_of_num(0), x)",
			},
			Conclusion: "plane_convolution(plane_support(S), plane_support(T), x) = " +
				"plane_support(plane_hull(S) ∩ plane_hull(T), x) ∧ " +
				"plane_support(plane_hull(S) ∩ plane_hull(T), x) ≤ min(plane_support(S, x), plane_support(T, x))",
			Abbrev: Abbrev{
				{Name: "hulls", Text: "plane_hull(S) ∩ plane_hull(T)"},
				{Name: "values", Text: "{dot⟨2⟩(real_add, real_mul, w, x):real | w:num → real | w ∈ «hulls»}"},
				{Name: "splits", Text: "{plane_support(S, y) + plane_support(T, vec_add(real_sub, x, y)):real | " +
					"    y:num → real | " +
					"    vec⟨2⟩(&0, y)}"},
			},
		},
		func(a *Argument, S, T *Expr[Set[Fun[Nat, Real]]], x *Arrow[Nat, Real],
			finiteS, nonemptyS, finiteT, nonemptyT, meet, planeX Fact) {
			hulls := a.TermAs[Set[Fun[Nat, Real]]]("«hulls»")
			m := a.TermAs[Real]("plane_support(«hulls», x)")
			inHulls := a.Have(
				"a point of both hulls is below both supports in every plane direction",
				Statement{
					Binders:    "∀v u:(num → real).",
					Hypotheses: []string{"v ∈ «hulls»", "vec⟨2⟩(&0, u)"},
					Conclusion: "dot⟨2⟩(real_add, real_mul, v, u) ≤ plane_support(S, u) ∧ " +
						"dot⟨2⟩(real_add, real_mul, v, u) ≤ plane_support(T, u)",
				},
				Derive(func(b *Argument) {
					b.FixAs[Fun[Nat, Real]]("v")
					b.FixAs[Fun[Nat, Real]]("u")
					both := b.Assume()
					b.Show(
						"read both hulls by their definition",
						BySets(b.Unfolded(both, PlaneHullDef)))
				}))
			bounded := a.Have(
				"the values of the dot product with x on the intersection are bounded by the support of S",
				"∃c:real. ∀t:real. t ∈ «values» ⇒ t ≤ c",
				Derive(func(b *Argument) {
					b.Take(b.TermAs[Real]("plane_support(S, x)"))
					b.Show(
						"each value is below the support of S at x",
						BySets(planeX, inHulls))
				}))
			atMost := a.Have(
				"every point of the intersection is below its support at x",
				"∀v:(num → real). v ∈ «hulls» ⇒ dot⟨2⟩(real_add, real_mul, v, x) ≤ plane_support(«hulls», x)",
				Derive(func(b *Argument) {
					b.FixAs[Fun[Nat, Real]]("v")
					vIn := b.Assume()
					member := b.Have(
						"its value is one of the values",
						"dot⟨2⟩(real_add, real_mul, v, x) ∈ «values»",
						BySets(vIn))
					b.Show(
						"a bounded set of reals lies below its supremum",
						Simp(Fwd(PlaneSupportDef)),
						By(
							bounded,
							member,
							real_sup_inf.MemberLessEqSup.At(
								b.TermAs[Set[Real]]("«values»"),
								b.TermAs[Real]("dot⟨2⟩(real_add, real_mul, v, x)"))))
				}))
			belowBoth := a.Have(
				"every point of the intersection is below both supports at x",
				Statement{
					Binders:    "∀v:(num → real).",
					Hypotheses: []string{"v ∈ «hulls»"},
					Conclusion: "dot⟨2⟩(real_add, real_mul, v, x) ≤ min(plane_support(S, x), plane_support(T, x))",
				},
				BySets(planeX, inHulls, real_sup_inf.LessEqMin))
			below := a.Have(
				"so the support of the intersection is at most both supports",
				"plane_support(«hulls», x) ≤ min(plane_support(S, x), plane_support(T, x))",
				By(
					meet,
					belowBoth,
					At(SupportLeastBound, hulls, x, a.TermAs[Real]("min(plane_support(S, x), plane_support(T, x))"))))
			lowerBound := a.Have(
				"the support of the intersection is below every split of x",
				"∀z:real. z ∈ «splits» ⇒ plane_support(«hulls», x) ≤ z",
				Derive(func(b *Argument) {
					b.FixAs[Real]("z")
					zIn := b.Assume()
					y, split := b.UnpackAs[Fun[Nat, Real]](zIn, "y")
					parts := b.Conjuncts(
						split,
						"y is a plane vector",
						"z is the split at y")
					rest := b.Have(
						"x − y is a plane vector",
						"vec⟨2⟩(&0, vec_add(real_sub, x, y))",
						Simp(Fwd(vec_space.VecDef), Fwd(vec_space.VecAddDef)),
						ByArith(b.Unfolded(planeX, vec_space.VecDef), b.Unfolded(parts[0], vec_space.VecDef)))
					each := b.Have(
						"each point of the intersection is below the split at y",
						Statement{
							Binders:    "∀v:(num → real).",
							Hypotheses: []string{"v ∈ «hulls»"},
							Conclusion: "dot⟨2⟩(real_add, real_mul, v, x) ≤ " +
								"plane_support(S, y) + plane_support(T, vec_add(real_sub, x, y))",
						},
						Derive(func(d *Argument) {
							v := d.FixAs[Fun[Nat, Real]]("v")
							vIn := d.Assume()
							decompose := d.Have(
								"v·x is v·y plus v·(x − y)",
								"dot⟨2⟩(real_add, real_mul, v, x) = "+
									"dot⟨2⟩(real_add, real_mul, v, y) + dot⟨2⟩(real_add, real_mul, v, vec_add(real_sub, x, y))",
								Simp(Fwd(PlaneDotCoordinates), Fwd(vec_space.VecAddDef)),
								ByArith())
							d.Show(
								"the two parts are below the supports of S at y and of T at x − y",
								ByArith(
									decompose,
									GroupPremises(vIn, parts[0], inHulls.At(v, y)),
									GroupPremises(vIn, rest, inHulls.At(v, d.TermAs[Fun[Nat, Real]]("vec_add(real_sub, x, y)")))))
						}))
					b.Show(
						"so is the support of the intersection",
						ByArith(
							parts[1],
							meet,
							each,
							At(SupportLeastBound, hulls, x,
								b.TermAs[Real]("plane_support(S, y) + plane_support(T, vec_add(real_sub, x, y))"))))
				}))
			splitsSet := a.TermAs[Set[Real]]("«splits»")
			someSplit := a.Have(
				"x itself gives a split",
				"«splits» ≠ ∅",
				BySets(planeX))
			atLeast := a.Have(
				"so it is at most the infimum of the splits",
				"plane_support(«hulls», x) ≤ inf(«splits»)",
				By(someSplit, lowerBound, real_sup_inf.BoundLessEqInf.At(splitsSet, m)))
			_, attained := a.UnpackAs[Fun[Nat, Real]](
				GroupPremises(finiteS, nonemptyS, finiteT, nonemptyT, atMost, At(SplitAttainsBound, S, T, x, m)),
				"y")
			reached := a.Conjuncts(
				attained,
				"y is a plane vector",
				"the split at y is at most the support")
			attainedValue := a.TermAs[Real]("plane_support(S, y) + plane_support(T, vec_add(real_sub, x, y))")
			inSplits := a.Have(
				"the split at y is one of the splits",
				"plane_support(S, y) + plane_support(T, vec_add(real_sub, x, y)) ∈ «splits»",
				BySets(reached[0]))
			atMostInf := a.Have(
				"a split reaching the support bounds the infimum",
				"inf(«splits») ≤ plane_support(«hulls», x)",
				By(
					inSplits,
					reached[1],
					lowerBound,
					real_sup_inf.InfLessEqThroughMember.At(splitsSet, m, m, attainedValue)))
			a.Show(
				"the convolution is the infimum of the splits",
				Simp(Fwd(PlaneConvolutionDef)),
				ByArith(atLeast, atMostInf, below))
		}),
})}
