// partition.go — partitions of unity. Functions with compact support in a
// set, closed under finite sums and under multiples; the telescoping
// product of the complements 1 − f(k), which sums the pieces to 1 with no
// division; the partition of unity on a compact set subordinate to an open
// cover, and its form for two open sets; smooth locally finite sums; and the
// partition of unity on the union of two open sets subordinate to them,
// the compact construction done along a compact exhaustion.

package vec_smooth

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_product"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_algebra"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/proofs/topology/compact"
	"github.com/euc-ai/xugo/library/proofs/topology/metric_space"
	"github.com/euc-ai/xugo/library/proofs/topology/topological_space"
	"github.com/euc-ai/xugo/library/proofs/vector/euclidean"
	"github.com/euc-ai/xugo/library/proofs/vector/euclidean_topology"
	"github.com/euc-ai/xugo/library/registry"
	"github.com/euc-ai/xugo/prover/proof"
)

// CompactlySupportedSum — a finite sum of functions with compact support in
// U has compact support in U: by induction on the number of terms, the sum
// vanishing off the union of the supports, and a union of two compact sets
// being compact.
var CompactlySupportedSum = compactlySupportedSumThm{family.Add(registry.ProofEntry{
	Name: "CompactlySupportedSum",
	Key:  "prop_c7719bd5d11fb6f4",
	Build: family.Theorem(Statement{
		Binders: "∀n:num. ∀U:set(num → real). ∀N:num. ∀h:(num → (num → real) → real).",
		Hypotheses: []string{
			"∀i:num. i < N ⇒ vec_compactly_supported_in⟨n⟩(U, h(i))",
		},
		Conclusion: "vec_compactly_supported_in⟨n⟩(U, λx:(num → real). Σ_{i<N} h(i)(x))",
	},
		func(a *Argument, n *Expr[Nat], U *Expr[Set[Fun[Nat, Real]]]) {
			a.Induct("N")
			a.Base(
				"the sum of no terms is 0 everywhere, so it vanishes off the empty set",
				func(b *Argument) {
					b.FixAs[Fun2[Nat, Fun[Nat, Real], Real]]("h")
					b.Assume()
					b.Do(Simp(Fwd(CompactlySupportedInDef)))
					b.Take(b.TermAs[Set[Fun[Nat, Real]]]("∅"))
					b.Show(
						"∅ is compact and lies in U",
						BySets(compact.EmptyCompact, real_sum.BelowClauses))
				})
			a.Step(
				"the sum of N + 1 terms vanishes off the union of the support of the first N and that of h(N)",
				func(b *Argument, ih Fact) {
					N := b.TermAs[Nat]("N")
					h := b.FixAs[Fun2[Nat, Fun[Nat, Real], Real]]("h")
					terms := b.Assume()
					lower := b.Have(
						"the first N terms have compact support in U",
						"∀i:num. i < N ⇒ vec_compactly_supported_in⟨n⟩(U, h(i))",
						Derive(func(c *Argument) {
							i := c.FixAs[Nat]("i")
							below := c.Assume()
							c.Show(
								"i, below N, is below N + 1",
								By(below, terms.At(i), nat_order.LessThanSucClause.At(i, N)))
						}))
					C, first := b.UnpackAs[Set[Fun[Nat, Real]]](
						b.Unfolded(
							b.Have(
								"so, by induction, their sum has compact support in U",
								"vec_compactly_supported_in⟨n⟩(U, λx:(num → real). Σ_{i<N} h(i)(x))",
								By(ih.At(h), lower)),
							CompactlySupportedInDef),
						"C")
					D, last := b.UnpackAs[Set[Fun[Nat, Real]]](
						b.Unfolded(
							b.Have(
								"and so has h(N)",
								"vec_compactly_supported_in⟨n⟩(U, h(N))",
								By(terms.At(N), nat_order.LessThanSucClause.At(N, N))),
							CompactlySupportedInDef),
						"D")
					b.Do(Simp(Fwd(CompactlySupportedInDef)))
					b.Take(b.TermAs[Set[Fun[Nat, Real]]]("C ∪ D"))
					union := b.Have(
						"C ∪ D is compact and lies in U",
						"compact_in(euclidean_topology(n), C ∪ D) ∧ C ∪ D ⊆ U",
						BySets(
							first,
							last,
							compact.CompactUnion.At(b.TermAs[Set[Set[Fun[Nat, Real]]]]("euclidean_topology(n)"), C, D)))
					vanish := b.Have(
						"off C ∪ D both the sum of the first N terms and h(N) vanish, and so does their sum",
						"∀x:(num → real). vec⟨n⟩(x) ∧ x ∉ C ∪ D ⇒ Σ_{i<suc(N)} h(i)(x) = &0",
						Derive(func(c *Argument) {
							c.FixAs[Fun[Nat, Real]]("x")
							off := c.Assume()
							both := c.Have(
								"x lies off C and off D",
								"Σ_{i<N} h(i)(x) = &0 ∧ h(N)(x) = &0",
								BySets(first, last, off))
							c.Show(
								"the sum of N + 1 terms at x is the sum of the first N plus h(N)(x)",
								ByArith(both, real_sum.BelowClauses.At(c.TermAs[Fun[Nat, Real]]("λi:num. h(i)(x)"))))
						}))
					b.Show(
						"so C ∪ D is a compact subset of U off which the sum vanishes",
						By(union, vanish))
				})
		}),
})}

// CompactlySupportedMul — a product with a function of compact support in U
// has compact support in U: it vanishes wherever that factor does.
var CompactlySupportedMul = compactlySupportedMulThm{family.Add(registry.ProofEntry{
	Name: "CompactlySupportedMul",
	Key:  "prop_65ab410fc7b0f26c",
	Build: family.Theorem(Statement{
		Binders: "∀n:num. ∀U:set(num → real). ∀g h:((num → real) → real).",
		Hypotheses: []string{
			"vec_compactly_supported_in⟨n⟩(U, g)",
		},
		Conclusion: "vec_compactly_supported_in⟨n⟩(U, λx:(num → real). g(x) * h(x))",
	},
		func(
			a *Argument,
			n *Expr[Nat],
			U *Expr[Set[Fun[Nat, Real]]],
			g, h *Arrow[Fun[Nat, Real], Real],
			supported Fact,
		) {
			K, support := a.UnpackAs[Set[Fun[Nat, Real]]](a.Unfolded(supported, CompactlySupportedInDef), "K")
			a.Do(Simp(Fwd(CompactlySupportedInDef)))
			a.Take(K)
			a.Show(
				"off the compact support K of g the factor g vanishes, and with it the product",
				ByArith(support))
		}),
})}

// SmoothTelescopingProduct — for smooth functions f(0), …, f(N − 1) on an
// open set U with values in [0, 1], the products P(j) = Π_{k<j}(1 − f(k)),
// j ≤ N, are smooth on U and nonnegative, the terms f(j)·P(j) below N add
// up to 1 − P(N), and P(N) is 0 wherever some f(m), m < N, is 1. Each
// factor 1 − f(k) is the constant 1 less a smooth function and lies in
// [0, 1]; the sum telescopes (real_product.OneSubProductTelescope); and a
// product with a factor 0 is 0.
var SmoothTelescopingProduct = smoothTelescopingProductThm{family.Add(registry.ProofEntry{
	Name: "SmoothTelescopingProduct",
	Key:  "prop_798a340b703d876a",
	Build: family.Theorem(Statement{
		Binders: "∀n:num. ∀U:set(num → real). ∀N:num. ∀f:(num → (num → real) → real).",
		Hypotheses: []string{
			"U ∈ euclidean_topology(n)",
			"∀j:num. j < N ⇒ vec_smooth_on⟨n⟩(U, f(j))",
			"∀j:num. ∀x:(num → real). j < N ⇒ &0 ≤ f(j)(x) ∧ f(j)(x) ≤ &1",
		},
		Conclusion: "(∀j:num. j ≤ N ⇒ vec_smooth_on⟨n⟩(U, λx:(num → real). «P»(j, x))) ∧ " +
			"(∀j:num. ∀x:(num → real). j ≤ N ⇒ &0 ≤ «P»(j, x)) ∧ " +
			"(∀x:(num → real). Σ_{j<N} f(j)(x) * «P»(j, x) = &1 - «P»(N, x)) ∧ " +
			"∀m:num. ∀x:(num → real). m < N ∧ f(m)(x) = &1 ⇒ «P»(N, x) = &0",
		Abbrev: Abbrev{
			{Name: "P", Text: "λj:num. λx:(num → real). Π_{k<j} (&1 - f(k)(x))"},
		},
	},
		func(
			a *Argument,
			n *Expr[Nat],
			U *Expr[Set[Fun[Nat, Real]]],
			N *Expr[Nat],
			f *Arrow2[Nat, Fun[Nat, Real], Real],
			isOpen, smooth, bounded Fact,
		) {
			factor := a.TermAs[Fun2[Nat, Fun[Nat, Real], Real]]("λk:num. λx:(num → real). &1 - f(k)(x)")
			smoothP := a.Have(
				"P(j), j ≤ N, is a product of smooth factors",
				"∀j:num. j ≤ N ⇒ vec_smooth_on⟨n⟩(U, λx:(num → real). «P»(j, x))",
				Derive(func(b *Argument) {
					j := b.FixAs[Nat]("j")
					upTo := b.Assume()
					factors := b.Have(
						"each factor 1 − f(k), k < j, is the constant 1 less a smooth function",
						"∀k:num. k < j ⇒ vec_smooth_on⟨n⟩(U, λx:(num → real). &1 - f(k)(x))",
						Derive(func(c *Argument) {
							k := c.FixAs[Nat]("k")
							below := c.Assume()
							c.Show(
								"f(k) is smooth on U, k being below N",
								ByArith(
									below,
									upTo,
									smooth.At(k),
									isOpen,
									euclidean_topology.OpenSubsetSpace.At(n, U),
									SmoothConst.At(n, U, c.TermAs[Real]("&1")),
									SmoothSub.At(
										n,
										U,
										c.TermAs[Fun[Fun[Nat, Real], Real]]("λx:(num → real). &1"),
										c.TermAs[Fun[Fun[Nat, Real], Real]]("f(k)"))))
						}))
					b.Show(
						"so is their product",
						By(isOpen, factors, SmoothProduct.At(n, U, j, factor)))
				}))
			nonnegative := a.Have(
				"P(j), j ≤ N, is a product of nonnegative factors",
				"∀j:num. ∀x:(num → real). j ≤ N ⇒ &0 ≤ «P»(j, x)",
				Derive(func(b *Argument) {
					b.FixAs[Nat]("j")
					x := b.FixAs[Fun[Nat, Real]]("x")
					upTo := b.Assume()
					factors := b.Have(
						"each factor 1 − f(k)(x) is nonnegative, f(k)(x) being at most 1",
						"∀k:num. k ∈ {k:num | k < j} ⇒ &0 ≤ &1 - f(k)(x)",
						b.ForEach(func(k *Expr[Nat]) Action {
							return ByArith(upTo, bounded.At(k, x))
						}))
					b.Show(
						"so is their product",
						By(
							factors,
							real_product.Nonneg.At(
								b.TermAs[Set[Nat]]("{k:num | k < j}"),
								b.TermAs[Fun[Nat, Real]]("λk:num. &1 - f(k)(x)"))))
				}))
			telescope := a.Have(
				"the terms f(j)·P(j) below N telescope to 1 − P(N)",
				"∀x:(num → real). Σ_{j<N} f(j)(x) * «P»(j, x) = &1 - «P»(N, x)",
				Derive(func(b *Argument) {
					b.FixAs[Fun[Nat, Real]]("x")
					b.Show(
						"the telescoping identity at the numbers f(j)(x)",
						By(real_product.OneSubProductTelescope.At(b.TermAs[Fun[Nat, Real]]("λj:num. f(j)(x)"), N)))
				}))
			vanishing := a.Have(
				"where some f(m), m < N, is 1, the factor at m of P(N) is 0, and so is P(N)",
				"∀m:num. ∀x:(num → real). m < N ∧ f(m)(x) = &1 ⇒ «P»(N, x) = &0",
				Derive(func(b *Argument) {
					m := b.FixAs[Nat]("m")
					b.FixAs[Fun[Nat, Real]]("x")
					at := b.Assume()
					b.Show(
						"a finite product with a factor 0 is 0",
						ByArith(
							at,
							num_segment.FiniteBelowStrict.At(N),
							real_product.ProductZero.At(
								b.TermAs[Set[Nat]]("{k:num | k < N}"),
								b.TermAs[Fun[Nat, Real]]("λk:num. &1 - f(k)(x)"),
								m)))
				}))
			a.Show(
				"these are the four claims",
				By(smoothP, nonnegative, telescope, vanishing))
		}),
})}

// SmoothPartitionOfUnity — a compact set of ℝⁿ covered by open sets has a
// smooth partition of unity subordinate to the cover: finitely many smooth
// functions, nonnegative, each with compact support in a member of the
// cover, summing to at most 1 everywhere and to 1 on the compact set.
//
// About each point x of K a member U(x) of c holds the n-vectors within
// 2R(x) of x, and a bump Φ(x) is 1 within R(x) of x and 0 from 2R(x). The open
// balls of radius R(x) cover K, so finitely many do, about Y(0), …, Y(N − 1).
// With P(i) = Π_{j<i}(1 − Φ(Y(j))), ψ(i) = Φ(Y(i))·P(i) is smooth,
// nonnegative and 0 off the closed ball of radius 2R(Y(i)), a compact set
// inside U(Y(i)); the sum telescopes to 1 − P(N) (SmoothTelescopingProduct),
// at most 1, and 1 on K, where some Φ(Y(j)) is 1.
var SmoothPartitionOfUnity = smoothPartitionOfUnityThm{family.Add(registry.ProofEntry{
	Name: "SmoothPartitionOfUnity",
	Key:  "prop_746f9992b3a7d6d5",
	Reading: "K = ∅ is met by N = 0, and then c may be empty. The sum is at " +
		"most 1 off K as well: SmoothPartitionOfUnityOpen reads it, through the " +
		"Pair, to keep each complement 1 − (α(k) + β(k)) of its products nonnegative.",
	Build: family.Sections(Statement{
		Binders: "∀n:num. ∀K:((num → real) → bool). ∀c:(((num → real) → bool) → bool).",
		Hypotheses: []string{
			"compact_in(euclidean_topology(n), K)",
			"c ⊆ euclidean_topology(n)",
			"K ⊆ ⋃c",
		},
		Conclusion: "∃N:num. ∃ψ:(num → (num → real) → real). " +
			"    (∀i:num. " +
			"        i < N ⇒ " +
			"        vec_smooth_on⟨n⟩({u:num → real | vec⟨n⟩(u)}, ψ(i)) ∧ " +
			"        (∀x:(num → real). &0 ≤ ψ(i)(x)) ∧ " +
			"        ∃u:set(num → real). u ∈ c ∧ vec_compactly_supported_in⟨n⟩(u, ψ(i))) ∧ " +
			"    (∀x:(num → real). Σ_{i<N} ψ(i)(x) ≤ &1) ∧ " +
			"    ∀x:(num → real). x ∈ K ⇒ Σ_{i<N} ψ(i)(x) = &1",
	},
		func(ctx *Script, headline string) *GoalStackNode {
			// A closed ball of ℝⁿ is closed, and its points have norm at most
			// ‖c‖ + r, so it is compact.
			closedBallCompact := ctx.Lemma(Statement{
				Binders: "∀n:num. ∀c:(num → real). ∀r:real.",
				Hypotheses: []string{
					"vec⟨n⟩(c)",
				},
				Conclusion: "compact_in(euclidean_topology(n), {y:num → real | vec⟨n⟩(y) ∧ ‖y - c‖_n ≤ r})",
			},
				func(a *Argument, n *Expr[Nat], c *Vec[Real, DimN], r *Expr[Real], centre Fact) {
					ball := a.TermAs[Set[Fun[Nat, Real]]]("{y:num → real | vec⟨n⟩(y) ∧ ‖y - c‖_n ≤ r}")
					bounded := a.Have(
						"its points have norm at most ‖c‖ + r",
						"∀x:(num → real). x ∈ {y:num → real | vec⟨n⟩(y) ∧ ‖y - c‖_n ≤ r} ⇒ ‖x‖_n ≤ ‖c‖_n + r",
						Derive(func(b *Argument) {
							x := b.VecFixAs[Real, DimN]("x")
							inBall := b.Assume()
							b.Show(
								"‖x‖ is at most ‖c‖ plus the distance from c to x, which is ‖x − c‖ ≤ r",
								ByArith(
									inBall,
									euclidean.NormLeAddDist.At(c, x),
									euclidean.DistSym.At(c, x),
									euclidean.VecDistDef.At(x, c)))
						}))
					isBall := a.Have(
						"the set is the closed ball of the metric about c",
						"{y:num → real | vec⟨n⟩(y) ∧ ‖y - c‖_n ≤ r} = "+
							"closed_ball({u:num → real | vec⟨n⟩(u)}, vec_dist⟨n⟩, c, r)",
						Unfold(metric_space.ClosedBallDef),
						BySets(euclidean.DistSym, euclidean.VecDistDef))
					closed := a.Have(
						"a closed ball is closed",
						"closed_in(euclidean_topology(n), {y:num → real | vec⟨n⟩(y) ∧ ‖y - c‖_n ≤ r})",
						isBall.Rw(),
						Unfold(euclidean_topology.EuclideanTopologyDef),
						By(
							centre,
							euclidean.EuclideanMetric.At(n),
							metric_space.ClosedBallClosed.At(
								a.TermAs[Set[Fun[Nat, Real]]]("{u:num → real | vec⟨n⟩(u)}"),
								a.TermAs[Fun2[Fun[Nat, Real], Fun[Nat, Real], Real]]("vec_dist⟨n⟩"),
								c,
								r)))
					a.Show(
						"a closed bounded set of ℝⁿ is compact",
						By(closed, bounded, euclidean_topology.HeineBorel.At(n, ball, a.TermAs[Real]("‖c‖_n + r"))))
				})

			return ctx.Theorem(headline, func(
				a *Argument,
				n *Expr[Nat],
				K *Expr[Set[Fun[Nat, Real]]],
				c *Expr[Set[Set[Fun[Nat, Real]]]],
				compactK, open, covers Fact,
			) {
				space := a.TermAs[Set[Fun[Nat, Real]]]("{u:num → real | vec⟨n⟩(u)}")
				vectors := a.Have(
					"the points of K are n-vectors, lying in open sets of ℝⁿ",
					"∀x:(num → real). x ∈ K ⇒ vec⟨n⟩(x)",
					BySets(open, covers, euclidean_topology.EuclideanSpace.At(n)))
				whole := euclidean_topology.EuclideanSpaceOpen.At(n)

				radius := a.Have(
					"about each point x of K, a member of c holds the n-vectors within 2r of x, for some r > 0",
					Statement{
						Binders: "∀x:(num → real).",
						Hypotheses: []string{
							"x ∈ K",
						},
						Conclusion: "∃r:real. ∃u:set(num → real). " +
							"    &0 < r ∧ u ∈ c ∧ ∀y:(num → real). vec⟨n⟩(y) ∧ ‖y - x‖_n ≤ &2 * r ⇒ y ∈ u",
					},
					Derive(func(b *Argument) {
						b.VecFixAs[Real, DimN]("x")
						inK := b.Assume()
						u, member := b.ObtainAs[Set[Fun[Nat, Real]]](
							"x lies in a member u of c, which is open",
							"∃u:set(num → real). u ∈ c ∧ u ∈ euclidean_topology(n) ∧ x ∈ u",
							BySets(open, covers, inK))
						_, ball := b.ObtainAs[Real](
							"so u holds the n-vectors within some δ > 0 of x",
							"∃δ:real. &0 < δ ∧ ∀y:(num → real). vec⟨n⟩(y) ∧ ‖y - x‖_n < δ ⇒ y ∈ u",
							By(member, euclidean_topology.OpenIffNorm.At(n, u)))
						b.Take(b.TermAs[Real]("δ / &3"))
						b.Take(u)
						b.Show(
							"r = δ/3 serves, 2δ/3 being less than δ",
							ByArith(ball, member))
					}))
				_, _, chosen := a.Obtain2As[Fun[Fun[Nat, Real], Real], Fun[Fun[Nat, Real], Set[Fun[Nat, Real]]]](
					"choose such a radius R(x) and member U(x) of c for every point x of K",
					"∃R:(num → real) → real. ∃U:(num → real) → set(num → real). ∀x:(num → real). "+
						"    x ∈ K ⇒ &0 < R(x) ∧ U(x) ∈ c ∧ ∀y:(num → real). vec⟨n⟩(y) ∧ ‖y - x‖_n ≤ &2 * R(x) ⇒ y ∈ U(x)",
					By(radius))
				bumps := a.Have(
					"about each point x of K there is a smooth bump, 1 within R(x) of x and 0 from 2R(x)",
					Statement{
						Binders: "∀x:(num → real).",
						Hypotheses: []string{
							"x ∈ K",
						},
						Conclusion: "∃φ:(num → real) → real. " +
							"    vec_smooth_on⟨n⟩({u:num → real | vec⟨n⟩(u)}, φ) ∧ " +
							"    (∀y:(num → real). &0 ≤ φ(y) ∧ φ(y) ≤ &1) ∧ " +
							"    (∀y:(num → real). vec⟨n⟩(y) ∧ ‖y - x‖_n ≤ R(x) ⇒ φ(y) = &1) ∧ " +
							"    ∀y:(num → real). vec⟨n⟩(y) ∧ &2 * R(x) ≤ ‖y - x‖_n ⇒ φ(y) = &0",
					},
					Derive(func(b *Argument) {
						x := b.VecFixAs[Real, DimN]("x")
						inK := b.Assume()
						b.Show(
							"a bump about x with the radii R(x) < 2R(x)",
							ByArith(
								chosen.At(x),
								inK,
								BumpFunction.At(n, x, b.TermAs[Real]("R(x)"), b.TermAs[Real]("&2 * R(x)"))))
					}))
				_, bump := a.ObtainAs[Fun2[Fun[Nat, Real], Fun[Nat, Real], Real]](
					"choose such a bump Φ(x) for every point x of K",
					"∃Φ:(num → real) → (num → real) → real. ∀x:(num → real). "+
						"    x ∈ K ⇒ "+
						"    vec_smooth_on⟨n⟩({u:num → real | vec⟨n⟩(u)}, Φ(x)) ∧ "+
						"    (∀y:(num → real). &0 ≤ Φ(x, y) ∧ Φ(x, y) ≤ &1) ∧ "+
						"    (∀y:(num → real). vec⟨n⟩(y) ∧ ‖y - x‖_n ≤ R(x) ⇒ Φ(x, y) = &1) ∧ "+
						"    ∀y:(num → real). vec⟨n⟩(y) ∧ &2 * R(x) ≤ ‖y - x‖_n ⇒ Φ(x, y) = &0",
					By(bumps))

				balls := a.Have(
					"each point x of K lies in the open ball of radius R(x) about it",
					Statement{
						Binders: "∀x:(num → real).",
						Hypotheses: []string{
							"x ∈ K",
						},
						Conclusion: "x ∈ {y:num → real | vec⟨n⟩(y) ∧ dist⟨n⟩(x, y) < R(x)} ∧ " +
							"{y:num → real | vec⟨n⟩(y) ∧ dist⟨n⟩(x, y) < R(x)} ∈ euclidean_topology(n)",
					},
					Derive(func(b *Argument) {
						x := b.VecFixAs[Real, DimN]("x")
						inK := b.Assume()
						isVec := b.Have(
							"x is an n-vector",
							"vec⟨n⟩(x)",
							By(vectors.At(x), inK))
						b.Show(
							"x is at distance 0 from itself, and a ball is open",
							By(
								chosen.At(x),
								inK,
								euclidean.VecDistDef.At(x, x),
								euclidean.NormSubRefl.At(n, x),
								euclidean_topology.BallOpen.At(proof.Inhabit(x, isVec), b.TermAs[Real]("R(x)"))))
					}))
				N, _, subcover := a.Obtain2As[Nat, Fun[Nat, Fun[Nat, Real]]](
					"finitely many of the balls cover K, those about Y(0), …, Y(N − 1)",
					"∃N:num. ∃Y:(num → num → real). "+
						"    (∀i:num. i < N ⇒ Y(i) ∈ K) ∧ "+
						"    ∀x:(num → real). "+
						"        x ∈ K ⇒ ∃i:num. i < N ∧ x ∈ {y:num → real | vec⟨n⟩(y) ∧ dist⟨n⟩(Y(i), y) < R(Y(i))}",
					By(
						compactK,
						balls,
						compact.CompactPointwiseSubcover.At(
							a.TermAs[Set[Set[Fun[Nat, Real]]]]("euclidean_topology(n)"),
							K,
							a.TermAs[Fun[Fun[Nat, Real], Set[Fun[Nat, Real]]]](
								"λx:(num → real). {y:num → real | vec⟨n⟩(y) ∧ dist⟨n⟩(x, y) < R(x)}"))))
				cover := a.Conjuncts(
					subcover,
					"the centres Y(i) are points of K",
					"each point of K lies in a ball about some Y(i)")
				centres, covered := cover[0], cover[1]

				_, pDef := a.LetAs[Fun2[Nat, Fun[Nat, Real], Real]](
					"P",
					"λj:num. λx:(num → real). Π_{k<j} (&1 - Φ(Y(k), x))")
				psi, psiDef := a.LetAs[Fun2[Nat, Fun[Nat, Real], Real]](
					"ψ",
					"λi:num. λx:(num → real). Φ(Y(i), x) * P(i)(x)")
				bounded := a.Have(
					"each bump Φ(Y(j)) takes its values in [0, 1]",
					"∀j:num. ∀x:(num → real). j < N ⇒ &0 ≤ Φ(Y(j), x) ∧ Φ(Y(j), x) ≤ &1",
					By(centres, bump))
				smoothBumps := a.Have(
					"and is smooth on ℝⁿ",
					"∀j:num. j < N ⇒ vec_smooth_on⟨n⟩({u:num → real | vec⟨n⟩(u)}, Φ(Y(j)))",
					By(centres, bump))
				parts := a.Conjuncts(
					a.Have(
						"so the products P(j) of the complements 1 − Φ(Y(k)), k < j, telescope",
						"(∀j:num. j ≤ N ⇒ vec_smooth_on⟨n⟩({u:num → real | vec⟨n⟩(u)}, λx:(num → real). P(j)(x))) ∧ "+
							"(∀j:num. ∀x:(num → real). j ≤ N ⇒ &0 ≤ P(j)(x)) ∧ "+
							"(∀x:(num → real). Σ_{j<N} Φ(Y(j), x) * P(j)(x) = &1 - P(N)(x)) ∧ "+
							"∀m:num. ∀x:(num → real). m < N ∧ Φ(Y(m), x) = &1 ⇒ P(N)(x) = &0",
						pDef.Rw(),
						By(
							whole,
							smoothBumps,
							bounded,
							SmoothTelescopingProduct.At(
								n, space, N, a.TermAs[Fun2[Nat, Fun[Nat, Real], Real]]("λj:num. Φ(Y(j))")))),
					"each P(j), j ≤ N, is smooth on ℝⁿ",
					"and nonnegative",
					"the terms Φ(Y(j))·P(j) below N add up to 1 − P(N)",
					"and P(N) is 0 wherever some Φ(Y(m)), m < N, is 1")
				smoothP, nonnegP, telescope, vanish := parts[0], parts[1], parts[2], parts[3]

				pieces := a.Have(
					"each ψ(i) is smooth, nonnegative, and has compact support in the member U(Y(i)) of c",
					Statement{
						Binders: "∀i:num.",
						Hypotheses: []string{
							"i < N",
						},
						Conclusion: "vec_smooth_on⟨n⟩({u:num → real | vec⟨n⟩(u)}, ψ(i)) ∧ " +
							"(∀x:(num → real). &0 ≤ ψ(i, x)) ∧ " +
							"∃u:set(num → real). u ∈ c ∧ vec_compactly_supported_in⟨n⟩(u, ψ(i))",
					},
					Derive(func(b *Argument) {
						i := b.FixAs[Nat]("i")
						below := b.Assume()
						centre := b.VecAs[Real, DimN]("Y(i)")
						smooth := b.Have(
							"ψ(i) = Φ(Y(i))·P(i) is a product of smooth functions",
							"vec_smooth_on⟨n⟩({u:num → real | vec⟨n⟩(u)}, ψ(i))",
							psiDef.Rw(),
							ByArith(
								whole,
								below,
								smoothP.At(i),
								smoothBumps.At(i),
								SmoothMul.At(
									n,
									space,
									b.TermAs[Fun[Fun[Nat, Real], Real]]("Φ(Y(i))"),
									b.TermAs[Fun[Fun[Nat, Real], Real]]("λx:(num → real). P(i)(x)"))))
						nonnegative := b.Have(
							"ψ(i) is a product of nonnegative numbers",
							"∀x:(num → real). &0 ≤ ψ(i, x)",
							b.ForEach(func(x *Expr[Fun[Nat, Real]]) Action {
								return ByArith(psiDef, below, bounded.At(i, x), nonnegP.At(i, x))
							}))
						vanishing := b.Have(
							"off the closed ball of radius 2R(Y(i)) about Y(i), Φ(Y(i)) and so ψ(i) vanish",
							Statement{
								Binders: "∀x:(num → real).",
								Hypotheses: []string{
									"vec⟨n⟩(x)",
									"x ∉ {y:num → real | vec⟨n⟩(y) ∧ ‖y - Y(i)‖_n ≤ &2 * R(Y(i))}",
								},
								Conclusion: "ψ(i, x) = &0",
							},
							b.ForEach(func(x *Expr[Fun[Nat, Real]]) Action {
								return ByArith(psiDef, below, centres.At(i), bump.At(centre))
							}))
						supported := b.Have(
							"so ψ(i) has compact support in U(Y(i)), which holds that closed ball",
							"vec_compactly_supported_in⟨n⟩(U(Y(i)), ψ(i))",
							Unfold(CompactlySupportedInDef),
							Derive(func(c *Argument) {
								c.Take(c.TermAs[Set[Fun[Nat, Real]]](
									"{y:num → real | vec⟨n⟩(y) ∧ ‖y - Y(i)‖_n ≤ &2 * R(Y(i))}"))
								c.Show(
									"the closed ball is compact, and lies in U(Y(i))",
									BySets(
										vanishing,
										below,
										centres.At(i),
										chosen.At(centre),
										vectors.At(centre),
										At(closedBallCompact, n, centre, c.TermAs[Real]("&2 * R(Y(i))"))))
							}))
						b.Show(
							"with U(Y(i)) a member of c",
							By(smooth, nonnegative, supported, below, centres.At(i), chosen.At(centre)))
					}))
				atMostOne := a.Have(
					"the sum is 1 less a nonnegative product, so at most 1",
					"∀x:(num → real). Σ_{i<N} ψ(i, x) ≤ &1",
					a.ForEach(func(x *Expr[Fun[Nat, Real]]) Action {
						return ByArith(psiDef, telescope.At(x), nonnegP.At(N, x))
					}))
				onK := a.Have(
					"at a point x of K some factor 1 − Φ(Y(j), x) is 0, so the sum is 1",
					"∀x:(num → real). x ∈ K ⇒ Σ_{i<N} ψ(i, x) = &1",
					Derive(func(b *Argument) {
						x := b.VecFixAs[Real, DimN]("x")
						inK := b.Assume()
						j, near := b.UnpackAs[Nat](GroupPremises(inK, covered.At(x)), "j")
						centre := b.VecAs[Real, DimN]("Y(j)")
						top := b.Have(
							"x lies within R(Y(j)) of Y(j), where Φ(Y(j)) is 1",
							"Φ(Y(j), x) = &1",
							ByArith(
								near,
								centres.At(j),
								bump.At(centre),
								euclidean.DistSym.At(centre, x),
								euclidean.VecDistDef.At(x, centre)))
						b.Show(
							"so P(N) is 0, and the sum is 1",
							ByArith(psiDef, telescope.At(x), vanish.At(j, x), top, near))
					}))
				a.Take(N)
				a.Take(psi)
				a.Show(
					"so N and ψ are a smooth partition of unity on K subordinate to c",
					By(pieces, atMostOne, onK))
			})
		}),
})}

// SmoothPartitionOfUnityPair — a compact set covered by two open sets V and
// W has a smooth partition of unity subordinate to the pair: two smooth
// nonnegative functions, one with compact support in V and one in W, that
// sum to at most 1 everywhere and to 1 on the compact set. The partition that
// SmoothPartitionOfUnity gives at the cover {V, W} is sorted by the set
// each piece is supported in, and each sort summed.
var SmoothPartitionOfUnityPair = smoothPartitionOfUnityPairThm{family.Add(registry.ProofEntry{
	Name: "SmoothPartitionOfUnityPair",
	Key:  "prop_c30008b713963553",
	Build: family.Theorem(Statement{
		Binders: "∀n:num. ∀K V W:set(num → real).",
		Hypotheses: []string{
			"compact_in(euclidean_topology(n), K)",
			"V ∈ euclidean_topology(n)",
			"W ∈ euclidean_topology(n)",
			"K ⊆ V ∪ W",
		},
		Conclusion: "∃α β:((num → real) → real). " +
			"    vec_smooth_on⟨n⟩({u:num → real | vec⟨n⟩(u)}, α) ∧ " +
			"    vec_smooth_on⟨n⟩({u:num → real | vec⟨n⟩(u)}, β) ∧ " +
			"    (∀x:(num → real). &0 ≤ α(x) ∧ &0 ≤ β(x)) ∧ " +
			"    vec_compactly_supported_in⟨n⟩(V, α) ∧ " +
			"    vec_compactly_supported_in⟨n⟩(W, β) ∧ " +
			"    (∀x:(num → real). α(x) + β(x) ≤ &1) ∧ " +
			"    (∀x:(num → real). x ∈ K ⇒ α(x) + β(x) = &1)",
	},
		func(
			a *Argument,
			n *Expr[Nat],
			K, V, W *Expr[Set[Fun[Nat, Real]]],
			compactK, openV, openW, covered Fact,
		) {
			pair := a.Have(
				"V and W are open",
				"{V, W} ⊆ euclidean_topology(n)",
				Simp(Fwd(set_order.InsertSubset)),
				BySets(openV, openW))
			pairCovers := a.Have(
				"and together they cover K",
				"K ⊆ ⋃{V, W}",
				Simp(Fwd(set_algebra.UnionsPair)),
				By(covered))
			N, _, partition := a.Unpack2As[Nat, Fun2[Nat, Fun[Nat, Real], Real]](
				GroupPremises(
					compactK,
					pair,
					pairCovers,
					SmoothPartitionOfUnity.At(n, K, a.TermAs[Set[Set[Fun[Nat, Real]]]]("{V, W}"))),
				"N",
				"ψ")
			parts := a.Conjuncts(
				partition,
				"each piece ψ(i) is smooth, nonnegative, with compact support in V or in W",
				"the pieces sum to at most 1",
				"and to 1 on K")
			pieces, atMostOne, oneOnK := parts[0], parts[1], parts[2]
			tagged := a.Have(
				"so each piece has compact support in V or in W",
				"∀i:num. i < N ⇒ vec_compactly_supported_in⟨n⟩(V, ψ(i)) ∨ vec_compactly_supported_in⟨n⟩(W, ψ(i))",
				Derive(func(b *Argument) {
					i := b.FixAs[Nat]("i")
					below := b.Assume()
					member := b.Have(
						"ψ(i) has compact support in a member of {V, W}",
						"∃u:set(num → real). u ∈ {V, W} ∧ vec_compactly_supported_in⟨n⟩(u, ψ(i))",
						By(pieces.At(i), below))
					b.Show(
						"and the members of {V, W} are V and W",
						By(b.Simplified(member, Fwd(set_basic.ExistsInInsert), Fwd(set_basic.NotInEmpty))))
				}))
			space := a.TermAs[Set[Fun[Nat, Real]]]("{u:num → real | vec⟨n⟩(u)}")
			zero := a.Have(
				"the zero function is smooth on ℝⁿ and has compact support in every set, the empty one",
				"vec_smooth_on⟨n⟩({u:num → real | vec⟨n⟩(u)}, λx:(num → real). &0) ∧ "+
					"∀S:set(num → real). vec_compactly_supported_in⟨n⟩(S, λx:(num → real). &0)",
				BySets(
					SmoothConst.At(n, space, a.TermAs[Real]("&0")),
					CompactlySupportedInDef,
					compact.EmptyCompact))
			sorted := a.Have(
				"sorted by its support, each piece is smooth, the V-pieces supported in V and the others in W",
				Statement{
					Binders: "∀i:num.",
					Hypotheses: []string{
						"i < N",
					},
					Conclusion: "vec_smooth_on⟨n⟩({u:num → real | vec⟨n⟩(u)}, " +
						"    λx:(num → real). COND(vec_compactly_supported_in⟨n⟩(V, ψ(i)), ψ(i)(x), &0)) ∧ " +
						"vec_smooth_on⟨n⟩({u:num → real | vec⟨n⟩(u)}, " +
						"    λx:(num → real). COND(vec_compactly_supported_in⟨n⟩(V, ψ(i)), &0, ψ(i)(x))) ∧ " +
						"vec_compactly_supported_in⟨n⟩(V, " +
						"    λx:(num → real). COND(vec_compactly_supported_in⟨n⟩(V, ψ(i)), ψ(i)(x), &0)) ∧ " +
						"vec_compactly_supported_in⟨n⟩(W, " +
						"    λx:(num → real). COND(vec_compactly_supported_in⟨n⟩(V, ψ(i)), &0, ψ(i)(x)))",
				},
				Derive(func(b *Argument) {
					i := b.FixAs[Nat]("i")
					below := b.Assume()
					b.Cases(b.Term("vec_compactly_supported_in⟨n⟩(V, ψ(i))"))
					b.When(
						"a V-piece is kept on the V side and is zero on the W side",
						func(c *Argument, inV Fact) {
							c.Show(
								"ψ(i) and the zero function",
								By(pieces.At(i), below, zero, inV))
						})
					b.Otherwise(
						"any other piece is supported in W, and is zero on the V side",
						func(c *Argument, notInV Fact) {
							c.Show(
								"the zero function and ψ(i)",
								By(notInV, tagged.At(i), pieces.At(i), below, zero))
						})
				}))
			onV := a.TermAs[Fun2[Nat, Fun[Nat, Real], Real]](
				"λi:num. λx:(num → real). COND(vec_compactly_supported_in⟨n⟩(V, ψ(i)), ψ(i)(x), &0)")
			onW := a.TermAs[Fun2[Nat, Fun[Nat, Real], Real]](
				"λi:num. λx:(num → real). COND(vec_compactly_supported_in⟨n⟩(V, ψ(i)), &0, ψ(i)(x))")
			alpha, alphaDef := a.LetAs[Fun[Fun[Nat, Real], Real]](
				"α",
				"λx:(num → real). Σ_{i<N} COND(vec_compactly_supported_in⟨n⟩(V, ψ(i)), ψ(i)(x), &0)")
			beta, betaDef := a.LetAs[Fun[Fun[Nat, Real], Real]](
				"β",
				"λx:(num → real). Σ_{i<N} COND(vec_compactly_supported_in⟨n⟩(V, ψ(i)), &0, ψ(i)(x))")
			smoothAlpha := a.Have(
				"α is a finite sum of smooth functions, and so is β",
				"vec_smooth_on⟨n⟩({u:num → real | vec⟨n⟩(u)}, α) ∧ vec_smooth_on⟨n⟩({u:num → real | vec⟨n⟩(u)}, β)",
				By(
					alphaDef,
					betaDef,
					sorted,
					euclidean_topology.EuclideanSpaceOpen.At(n),
					SmoothSum.At(n, space, N, onV),
					SmoothSum.At(n, space, N, onW)))
			supported := a.Have(
				"α is a finite sum of functions with compact support "+
					"in V, and β of functions with compact support in W",
				"vec_compactly_supported_in⟨n⟩(V, α) ∧ vec_compactly_supported_in⟨n⟩(W, β)",
				By(
					alphaDef,
					betaDef,
					sorted,
					CompactlySupportedSum.At(n, V, N, onV),
					CompactlySupportedSum.At(n, W, N, onW)))
			nonneg := a.Have(
				"α and β are sums of nonnegative terms",
				"∀x:(num → real). &0 ≤ α(x) ∧ &0 ≤ β(x)",
				Derive(func(b *Argument) {
					b.FixAs[Fun[Nat, Real]]("x")
					terms := b.Have(
						"each term is a nonnegative piece or 0",
						Statement{
							Binders: "∀i:num.",
							Hypotheses: []string{
								"i < N",
							},
							Conclusion: "&0 ≤ COND(vec_compactly_supported_in⟨n⟩(V, ψ(i)), ψ(i)(x), &0) ∧ " +
								"&0 ≤ COND(vec_compactly_supported_in⟨n⟩(V, ψ(i)), &0, ψ(i)(x))",
						},
						Derive(func(c *Argument) {
							i := c.FixAs[Nat]("i")
							below := c.Assume()
							c.Show(
								"ψ(i)(x) ≥ 0",
								ByArith(pieces.At(i), below))
						}))
					b.Show(
						"so are their sums",
						alphaDef.Rw(),
						betaDef.Rw(),
						By(terms, real_sum.Nonneg))
				}))
			total := a.Have(
				"α + β is the sum of all the pieces, each piece landing on exactly one side",
				"∀x:(num → real). α(x) + β(x) = Σ_{i<N} ψ(i)(x)",
				Derive(func(b *Argument) {
					b.FixAs[Fun[Nat, Real]]("x")
					termwise := b.Have(
						"termwise, the two sides split ψ(i)(x)",
						"∀i:num. "+
							"    COND(vec_compactly_supported_in⟨n⟩(V, ψ(i)), ψ(i)(x), &0) + "+
							"    COND(vec_compactly_supported_in⟨n⟩(V, ψ(i)), &0, ψ(i)(x)) = "+
							"    ψ(i)(x)",
						ByArith())
					b.Show(
						"and a sum of sums over one range is the sum of the termwise sums",
						alphaDef.Rw(),
						betaDef.Rw(),
						By(
							termwise,
							num_segment.FiniteBelowStrict.At(N),
							real_sum.Add.At(
								b.TermAs[Fun[Nat, Real]]("λi:num. COND(vec_compactly_supported_in⟨n⟩(V, ψ(i)), ψ(i)(x), &0)"),
								b.TermAs[Fun[Nat, Real]]("λi:num. COND(vec_compactly_supported_in⟨n⟩(V, ψ(i)), &0, ψ(i)(x))"),
								b.TermAs[Set[Nat]]("{i:num | i < N}")),
							real_sum.CongruenceEverywhere))
				}))
			a.Take(alpha)
			a.Take(beta)
			a.Show(
				"α and β are smooth, nonnegative, supported in V and in W, and their sum is that of all the pieces",
				By(smoothAlpha, supported, nonneg, total, atMostOne, oneOnK))
		}),
})}

// SmoothLocallyFiniteSum — a locally finite sum of smooth functions on an
// open set U, each with compact support in V, all but finitely many terms
// vanishing on an open set about each point of U, is a smooth function on U
// whose support, closed in U, lies in V. The sum at a point is any partial
// sum past which the terms vanish there. Near a point it is one finite sum,
// smooth on U with compact support in V, so smoothness is decided near each
// point and a point off V has an open set about it on which the sum is 0.
var SmoothLocallyFiniteSum = smoothLocallyFiniteSumThm{family.Add(registry.ProofEntry{
	Name: "SmoothLocallyFiniteSum",
	Key:  "prop_fbd5cf54bc7fef29",
	Reading: "Compact support in V is asked because the terms summed here have " +
		"it, those of SmoothPartitionOfUnityOpen; asking only supports closed in U " +
		"inside V would need CompactlySupportedSum for supports closed in U.",
	Build: family.Sections(Statement{
		Binders: "∀n:num. ∀U V:set(num → real). ∀h:(num → (num → real) → real).",
		Hypotheses: []string{
			"U ∈ euclidean_topology(n)",
			"∀j:num. vec_smooth_on⟨n⟩(U, h(j))",
			"∀j:num. vec_compactly_supported_in⟨n⟩(V, h(j))",
			"∀x:(num → real). " +
				"    x ∈ U ⇒ " +
				"    ∃O:set(num → real). ∃N:num. " +
				"        O ∈ euclidean_topology(n) ∧ x ∈ O ∧ ∀y:(num → real). ∀j:num. y ∈ O ∧ N ≤ j ⇒ h(j)(y) = &0",
		},
		Conclusion: "∃g:((num → real) → real). " +
			"    (∀x:(num → real). ∀N:num. " +
			"        x ∈ U ∧ (∀j:num. N ≤ j ⇒ h(j)(x) = &0) ⇒ g(x) = Σ_{j<N} h(j)(x)) ∧ " +
			"    vec_smooth_on⟨n⟩(U, g) ∧ " +
			"    closure(subtopology(euclidean_topology(n), U), {x:num → real | x ∈ U ∧ g(x) ≠ &0}) ⊆ V",
	},
		func(ctx *Script, headline string) *GoalStackNode {
			// Past the last nonzero term the partial sums stop changing: the
			// longer range only adds terms that vanish.
			stable := ctx.Lemma(Statement{
				Binders: "∀f:(num → real). ∀M N:num.",
				Hypotheses: []string{
					"∀j:num. M ≤ j ⇒ f(j) = &0",
					"∀j:num. N ≤ j ⇒ f(j) = &0",
				},
				Conclusion: "Σ_{j<M} f(j) = Σ_{j<N} f(j)",
			},
				func(a *Argument, f *Arrow[Nat, Real], M, N *Expr[Nat], pastM, pastN Fact) {
					belowM := a.TermAs[Set[Nat]]("{j:num | j < M}")
					belowN := a.TermAs[Set[Nat]]("{j:num | j < N}")
					a.Cases(a.Term("M ≤ N"))
					a.When(
						"for M ≤ N the terms from M to N vanish",
						func(b *Argument, ordered Fact) {
							b.Show(
								"so the sum below N is the sum below M",
								By(
									pastM,
									ordered,
									num_segment.BelowStrictMono.At(M, N),
									nat_order.NotLessThan,
									real_sum.Superset.At(belowM, belowN, f)))
						})
					a.Otherwise(
						"for N < M the terms from N to M vanish",
						func(b *Argument, reversed Fact) {
							b.Show(
								"so the sum below M is the sum below N",
								By(
									reversed,
									pastN,
									nat_order.NotLessEq.At(M, N),
									nat_order.LessEqOfLessThan.At(N, M),
									num_segment.BelowStrictMono.At(N, M),
									nat_order.NotLessThan,
									real_sum.Superset.At(belowN, belowM, f)))
						})
				})

			return ctx.Theorem(headline, func(
				a *Argument,
				n *Expr[Nat],
				U, V *Expr[Set[Fun[Nat, Real]]],
				h *Arrow2[Nat, Fun[Nat, Real], Real],
				isOpen, smoothTerms, supported, finite Fact,
			) {
				space := a.TermAs[Set[Set[Fun[Nat, Real]]]]("euclidean_topology(n)")
				value := a.Have(
					"at each point of U the partial sums past which the terms vanish all agree",
					"∀x:(num → real). ∃s:real. ∀N:num. x ∈ U ∧ (∀j:num. N ≤ j ⇒ h(j)(x) = &0) ⇒ s = Σ_{j<N} h(j)(x)",
					Derive(func(b *Argument) {
						x := b.FixAs[Fun[Nat, Real]]("x")
						b.Cases(b.Term("x ∈ U"))
						b.When(
							"at a point of U, the partial sum up to a bound for the terms near x",
							func(c *Argument, inU Fact) {
								_, M, near := c.Unpack2As[Set[Fun[Nat, Real]], Nat](GroupPremises(inU, finite.At(x)), "O", "M")
								c.Take(c.TermAs[Real]("Σ_{j<M} h(j)(x)"))
								N := c.FixAs[Nat]("N")
								past := c.Assume()
								c.Show(
									"past both bounds the partial sums stop changing",
									By(past, near, At(stable, c.TermAs[Fun[Nat, Real]]("λj:num. h(j)(x)"), M, N)))
							})
						b.Otherwise(
							"off U any value serves",
							func(c *Argument, outside Fact) {
								c.Take(c.TermAs[Real]("&0"))
								c.Show(
									"the condition never holds",
									By(outside))
							})
					}))
				g, sums := a.ObtainAs[Fun[Fun[Nat, Real], Real]](
					"let g(x) be that value",
					"∃g:((num → real) → real). ∀x:(num → real). ∀N:num. "+
						"    x ∈ U ∧ (∀j:num. N ≤ j ⇒ h(j)(x) = &0) ⇒ g(x) = Σ_{j<N} h(j)(x)",
					By(value))
				smooth := a.Have(
					"g is smooth near each point of U, and so on U",
					"vec_smooth_on⟨n⟩(U, g)",
					Derive(func(b *Argument) {
						local := b.Have(
							"each point of U lies in a set on which g is smooth",
							"∀x:(num → real). x ∈ U ⇒ ∃O:set(num → real). x ∈ O ∧ vec_smooth_on⟨n⟩(O, g)",
							Derive(func(c *Argument) {
								x := c.FixAs[Fun[Nat, Real]]("x")
								inU := c.Assume()
								O, M, near := c.Unpack2As[Set[Fun[Nat, Real]], Nat](GroupPremises(inU, finite.At(x)), "O", "M")
								trace := c.TermAs[Set[Fun[Nat, Real]]]("O ∩ U")
								partial := c.TermAs[Fun[Fun[Nat, Real], Real]]("λy:(num → real). Σ_{j<M} h(j)(y)")
								c.Take(trace)
								traceOpen := c.Have(
									"O ∩ U is open",
									"O ∩ U ∈ euclidean_topology(n)",
									By(isOpen, near, topological_space.InterOpen, euclidean_topology.EuclideanTopology.At(n)))
								agree := c.Have(
									"on O ∩ U, g is the partial sum up to M",
									"∀y:(num → real). y ∈ O ∩ U ⇒ Σ_{j<M} h(j)(y) = g(y)",
									Derive(func(d *Argument) {
										y := d.FixAs[Fun[Nat, Real]]("y")
										inTrace := d.Assume()
										d.Show(
											"the terms past M vanish at y",
											BySets(sums.At(y, M), inTrace, near))
									}))
								smoothTrace := c.Have(
									"the partial sum is smooth on U, hence on O ∩ U, and g agrees with it there",
									"vec_smooth_on⟨n⟩(O ∩ U, g)",
									By(
										agree,
										traceOpen,
										smoothTerms,
										isOpen,
										SmoothSum.At(n, U, M, h),
										set_order.InterSubset.At(U, O),
										SmoothSubset.At(n, U, trace, partial),
										SmoothCongruence.At(n, trace, partial, g)))
								c.Show(
									"x lies in O ∩ U, on which g is smooth",
									BySets(inU, near, smoothTrace))
							}))
						b.Show(
							"smoothness is decided near each point",
							By(local, SmoothLocal.At(n, U, g)))
					}))
				support := a.Have(
					"the support of g, closed in U, lies in V",
					"closure(subtopology(euclidean_topology(n), U), {x:num → real | x ∈ U ∧ g(x) ≠ &0}) ⊆ V",
					Derive(func(b *Argument) {
						relative := b.Have(
							"U is a topological space holding the support of g",
							"is_topology(subtopology(euclidean_topology(n), U)) ∧ "+
								"{x:num → real | x ∈ U ∧ g(x) ≠ &0} ⊆ ⋃subtopology(euclidean_topology(n), U)",
							BySets(
								isOpen,
								topological_space.SubtopologyTopology,
								euclidean_topology.EuclideanTopology.At(n),
								topological_space.SubtopologySpace.At(space, U)))
						b.Do(Simp(Fwd(set_basic.SubsetDef)))
						z := b.FixAs[Fun[Nat, Real]]("z")
						inClosure := b.Assume()
						near := b.Conjuncts(
							b.Have(
								"z is a point of U every open set of U about which meets the support of g",
								"z ∈ ⋃subtopology(euclidean_topology(n), U) ∧ "+
									"∀u:set(num → real). "+
									"    u ∈ subtopology(euclidean_topology(n), U) ∧ z ∈ u ⇒ "+
									"    ¬(u ∩ {x:num → real | x ∈ U ∧ g(x) ≠ &0} = ∅)",
								By(inClosure, relative, topological_space.ClosurePointwise)),
							"z is a point of the space of U",
							"every open set of U about z meets the support of g")
						inU := b.Have(
							"z is a point of U",
							"z ∈ U ∧ vec⟨n⟩(z)",
							BySets(
								near[0],
								topological_space.SubtopologySpace.At(space, U),
								euclidean_topology.EuclideanSpace.At(n)))
						_, M, bounded := b.Unpack2As[Set[Fun[Nat, Real]], Nat](GroupPremises(inU, finite.At(z)), "O", "M")
						_, compactSupport := b.UnpackAs[Set[Fun[Nat, Real]]](
							b.Unfolded(
								b.Have(
									"the partial sum up to M has compact support in V",
									"vec_compactly_supported_in⟨n⟩(V, λy:(num → real). Σ_{j<M} h(j)(y))",
									By(supported, CompactlySupportedSum.At(n, V, M, h))),
								CompactlySupportedInDef),
							"C")
						outside := b.SupposeNot()
						apart := b.Have(
							"z is a point of ℝⁿ off C, a compact subset of V",
							"z ∈ ⋃euclidean_topology(n) ∧ z ∉ C",
							BySets(outside, inU, compactSupport, euclidean_topology.EuclideanSpace.At(n)))
						_, missesC := b.ObtainAs[Set[Fun[Nat, Real]]](
							"so an open set u about z misses C",
							"∃u:set(num → real). u ∈ euclidean_topology(n) ∧ z ∈ u ∧ u ∩ C = ∅",
							By(
								apart,
								compactSupport,
								euclidean_topology.EuclideanHausdorff.At(n),
								euclidean_topology.EuclideanTopology.At(n),
								compact.SeparatedFromCompact))
						window := b.TermAs[Set[Fun[Nat, Real]]]("O ∩ u ∩ U")
						windowOpen := b.Have(
							"O ∩ u ∩ U is open in U",
							"O ∩ u ∩ U ∈ subtopology(euclidean_topology(n), U)",
							By(
								bounded,
								missesC,
								topological_space.InterOpen,
								euclidean_topology.EuclideanTopology.At(n),
								topological_space.TraceOpen.At(space, U, b.TermAs[Set[Fun[Nat, Real]]]("O ∩ u"))))
						y, witness := b.ObtainAs[Fun[Nat, Real]](
							"so it holds a point y of the support of g",
							"∃y:(num → real). y ∈ O ∧ y ∈ u ∧ y ∈ U ∧ g(y) ≠ &0",
							BySets(near[1].At(window), windowOpen, inU, bounded, missesC))
						offC := b.Have(
							"y is a point of ℝⁿ off C",
							"vec⟨n⟩(y) ∧ y ∉ C",
							BySets(isOpen, missesC, witness, euclidean_topology.OpenSubsetSpace.At(n, U)))
						b.Show(
							"but there g is the partial sum up to M, which vanishes off C",
							By(sums.At(y, M), compactSupport, bounded, witness, offC))
					}))
				a.Take(g)
				a.Show(
					"g is that value, smooth on U, with support closed in U inside V",
					By(sums, smooth, support))
			})
		}),
})}

// SmoothPartitionOfUnityOpen — two open sets V and W of ℝⁿ have a smooth
// partition of unity on their union U subordinate to them: two smooth
// functions on U, nonnegative and summing to 1 there, the support of the
// one, closed in U, inside V and of the other inside W. It is the compact
// construction done countably. Exhaust U by compact sets K(j), each inside
// the interior of the next, and take at each K(j) a pair α(j), β(j)
// subordinate to V and W that sums to 1 on K(j) (SmoothPartitionOfUnityPair).
// With P(j) the product of the complements 1 − (α(k) + β(k)) for k < j, the
// terms α(j)·P(j) and β(j)·P(j) below N add up to 1 − P(N)
// (SmoothTelescopingProduct). P(j) vanishes on K(m) for m < j, so the terms
// are locally finite in U and their two sums are smooth, with supports in V
// and in W (SmoothLocallyFiniteSum); at a point of K(m) the two sums add up
// to 1 − P(m + 1) = 1.
var SmoothPartitionOfUnityOpen = smoothPartitionOfUnityOpenThm{family.Add(registry.ProofEntry{
	Name: "SmoothPartitionOfUnityOpen",
	Key:  "prop_fcb6853e3ed0e09a",
	Build: family.Theorem(Statement{
		Binders: "∀n:num. ∀U V W:set(num → real).",
		Hypotheses: []string{
			"V ∈ euclidean_topology(n)",
			"W ∈ euclidean_topology(n)",
			"U = V ∪ W",
		},
		Conclusion: "∃φ ψ:((num → real) → real). " +
			"    vec_smooth_on⟨n⟩(U, φ) ∧ " +
			"    vec_smooth_on⟨n⟩(U, ψ) ∧ " +
			"    (∀x:(num → real). x ∈ U ⇒ &0 ≤ φ(x) ∧ &0 ≤ ψ(x) ∧ φ(x) + ψ(x) = &1) ∧ " +
			"    closure(subtopology(euclidean_topology(n), U), {x:num → real | x ∈ U ∧ φ(x) ≠ &0}) ⊆ V ∧ " +
			"    closure(subtopology(euclidean_topology(n), U), {x:num → real | x ∈ U ∧ ψ(x) ≠ &0}) ⊆ W",
	},
		func(a *Argument, n *Expr[Nat], U, V, W *Expr[Set[Fun[Nat, Real]]], openV, openW, union Fact) {
			space := a.TermAs[Set[Set[Fun[Nat, Real]]]]("euclidean_topology(n)")
			isOpen := a.Have(
				"U, the union of two open sets, is open",
				"U ∈ euclidean_topology(n)",
				By(
					Normalized,
					union,
					openV,
					openW,
					topological_space.UnionOpen.At(space, V, W),
					euclidean_topology.EuclideanTopology.At(n)))
			_, exhaustion := a.UnpackAs[Fun[Nat, Set[Fun[Nat, Real]]]](
				GroupPremises(isOpen, euclidean_topology.CompactExhaustion.At(n, U)),
				"K")
			levels := a.Conjuncts(
				exhaustion,
				"each K(j) is compact, inside U and inside the interior of K(j + 1)",
				"and every point of U lies in some K(j)")
			pairs := a.Have(
				"each K(j), inside U = V ∪ W, has a smooth pair subordinate to V and W summing to 1 on it",
				"∀j:num. ∃α β:((num → real) → real). "+
					"    vec_smooth_on⟨n⟩({u:num → real | vec⟨n⟩(u)}, α) ∧ "+
					"    vec_smooth_on⟨n⟩({u:num → real | vec⟨n⟩(u)}, β) ∧ "+
					"    (∀x:(num → real). &0 ≤ α(x) ∧ &0 ≤ β(x)) ∧ "+
					"    vec_compactly_supported_in⟨n⟩(V, α) ∧ "+
					"    vec_compactly_supported_in⟨n⟩(W, β) ∧ "+
					"    (∀x:(num → real). α(x) + β(x) ≤ &1) ∧ "+
					"    (∀x:(num → real). x ∈ K(j) ⇒ α(x) + β(x) = &1)",
				Derive(func(b *Argument) {
					j := b.FixAs[Nat]("j")
					covered := b.Have(
						"K(j) lies in U = V ∪ W",
						"K(j) ⊆ V ∪ W",
						By(Normalized, levels[0].At(j), union))
					b.Show(
						"the pair partition of the compact set K(j) at V and W",
						By(
							levels[0].At(j),
							openV,
							openW,
							covered,
							SmoothPartitionOfUnityPair.At(n, b.TermAs[Set[Fun[Nat, Real]]]("K(j)"), V, W)))
				}))
			_, _, chosen := a.Obtain2As[Fun2[Nat, Fun[Nat, Real], Real], Fun2[Nat, Fun[Nat, Real], Real]](
				"choose such a pair α(j), β(j) for every j",
				"∃α β:(num → (num → real) → real). ∀j:num. "+
					"    vec_smooth_on⟨n⟩({u:num → real | vec⟨n⟩(u)}, α(j)) ∧ "+
					"    vec_smooth_on⟨n⟩({u:num → real | vec⟨n⟩(u)}, β(j)) ∧ "+
					"    (∀x:(num → real). &0 ≤ α(j)(x) ∧ &0 ≤ β(j)(x)) ∧ "+
					"    vec_compactly_supported_in⟨n⟩(V, α(j)) ∧ "+
					"    vec_compactly_supported_in⟨n⟩(W, β(j)) ∧ "+
					"    (∀x:(num → real). α(j)(x) + β(j)(x) ≤ &1) ∧ "+
					"    (∀x:(num → real). x ∈ K(j) ⇒ α(j)(x) + β(j)(x) = &1)",
				By(pairs))
			_, pDef := a.LetAs[Fun2[Nat, Fun[Nat, Real], Real]](
				"P",
				"λj:num. λx:(num → real). Π_{k<j} (&1 - (α(k)(x) + β(k)(x)))")
			smoothPairs := a.Have(
				"α(k), β(k) and their sum are smooth on U",
				"∀k:num. "+
					"    vec_smooth_on⟨n⟩(U, α(k)) ∧ "+
					"    vec_smooth_on⟨n⟩(U, β(k)) ∧ "+
					"    vec_smooth_on⟨n⟩(U, λx:(num → real). α(k)(x) + β(k)(x))",
				Derive(func(b *Argument) {
					k := b.FixAs[Nat]("k")
					restricted := b.Have(
						"α(k) and β(k), smooth on ℝⁿ, are smooth on U",
						"vec_smooth_on⟨n⟩(U, α(k)) ∧ vec_smooth_on⟨n⟩(U, β(k))",
						By(chosen.At(k), isOpen, euclidean_topology.OpenSubsetSpace.At(n, U), SmoothSubset))
					b.Show(
						"and so is their sum",
						By(
							isOpen,
							restricted,
							SmoothAdd.At(
								n,
								U,
								b.TermAs[Fun[Fun[Nat, Real], Real]]("α(k)"),
								b.TermAs[Fun[Fun[Nat, Real], Real]]("β(k)"))))
				}))
			bounds := a.Have(
				"α(k) + β(k) takes its values in [0, 1]",
				"∀k:num. ∀x:(num → real). &0 ≤ α(k)(x) + β(k)(x) ∧ α(k)(x) + β(k)(x) ≤ &1",
				Derive(func(b *Argument) {
					k := b.FixAs[Nat]("k")
					b.FixAs[Fun[Nat, Real]]("x")
					b.Show(
						"α(k) and β(k) are nonnegative and their sum is at most 1",
						ByArith(chosen.At(k)))
				}))
			sums := a.TermAs[Fun2[Nat, Fun[Nat, Real], Real]]("λk:num. λx:(num → real). α(k)(x) + β(k)(x)")
			complements := a.Have(
				"at each N the products P(j) of the complements 1 − (α(k) + β(k)), k < j, telescope",
				"∀N:num. "+
					"    (∀j:num. j ≤ N ⇒ vec_smooth_on⟨n⟩(U, λx:(num → real). P(j)(x))) ∧ "+
					"    (∀j:num. ∀x:(num → real). j ≤ N ⇒ &0 ≤ P(j)(x)) ∧ "+
					"    (∀x:(num → real). Σ_{j<N} (α(j)(x) + β(j)(x)) * P(j)(x) = &1 - P(N)(x)) ∧ "+
					"    ∀m:num. ∀x:(num → real). m < N ∧ α(m)(x) + β(m)(x) = &1 ⇒ P(N)(x) = &0",
				Derive(func(b *Argument) {
					N := b.FixAs[Nat]("N")
					b.Show(
						"the functions α(k) + β(k) are smooth on U, with values in [0, 1]",
						pDef.Rw(),
						By(isOpen, smoothPairs, bounds, SmoothTelescopingProduct.At(n, U, N, sums)))
				}))
			vanish := a.Have(
				"P(j) vanishes on K(m) for m < j, α(m) + β(m) being 1 there",
				"∀m j:num. ∀y:(num → real). y ∈ K(m) ∧ m < j ⇒ P(j)(y) = &0",
				Derive(func(b *Argument) {
					m := b.FixAs[Nat]("m")
					j := b.FixAs[Nat]("j")
					b.FixAs[Fun[Nat, Real]]("y")
					inside := b.Assume()
					b.Show(
						"so the factor at m, one of those of P(j), is 0",
						By(complements.At(j), chosen.At(m), inside))
				}))
			telescoping := a.Have(
				"the terms α(j)·P(j) and β(j)·P(j) below N add up to 1 − P(N)",
				"∀N:num. ∀x:(num → real). Σ_{j<N} α(j)(x) * P(j)(x) + Σ_{j<N} β(j)(x) * P(j)(x) = &1 - P(N)(x)",
				Derive(func(b *Argument) {
					N := b.FixAs[Nat]("N")
					b.FixAs[Fun[Nat, Real]]("x")
					termwise := b.Have(
						"termwise, α(j)·P(j) + β(j)·P(j) is (α(j) + β(j))·P(j)",
						"∀j:num. α(j)(x) * P(j)(x) + β(j)(x) * P(j)(x) = (α(j)(x) + β(j)(x)) * P(j)(x)",
						ByArith())
					b.Show(
						"and a sum of sums over one range is the sum of the termwise sums",
						By(
							complements.At(N),
							termwise,
							num_segment.FiniteBelowStrict.At(N),
							real_sum.Add.At(
								b.TermAs[Fun[Nat, Real]]("λj:num. α(j)(x) * P(j)(x)"),
								b.TermAs[Fun[Nat, Real]]("λj:num. β(j)(x) * P(j)(x)"),
								b.TermAs[Set[Nat]]("{j:num | j < N}")),
							real_sum.CongruenceEverywhere))
				}))
			smoothTerms := a.Have(
				"the terms α(j)·P(j) and β(j)·P(j) are smooth on U",
				"∀j:num. "+
					"    vec_smooth_on⟨n⟩(U, λx:(num → real). α(j)(x) * P(j)(x)) ∧ "+
					"    vec_smooth_on⟨n⟩(U, λx:(num → real). β(j)(x) * P(j)(x))",
				Derive(func(b *Argument) {
					j := b.FixAs[Nat]("j")
					product := b.TermAs[Fun[Fun[Nat, Real], Real]]("λx:(num → real). P(j)(x)")
					smoothP := b.Have(
						"P(j) is smooth on U",
						"vec_smooth_on⟨n⟩(U, λx:(num → real). P(j)(x))",
						By(complements.At(j), nat_order.LessEqRefl.At(j)))
					b.Show(
						"so α(j)·P(j) and β(j)·P(j) are products of smooth functions",
						By(
							smoothPairs.At(j),
							isOpen,
							smoothP,
							SmoothMul.At(n, U, b.TermAs[Fun[Fun[Nat, Real], Real]]("α(j)"), product),
							SmoothMul.At(n, U, b.TermAs[Fun[Fun[Nat, Real], Real]]("β(j)"), product)))
				}))
			supports := a.Have(
				"α(j)·P(j) has compact support in V, and β(j)·P(j) in W",
				"∀j:num. "+
					"    vec_compactly_supported_in⟨n⟩(V, λx:(num → real). α(j)(x) * P(j)(x)) ∧ "+
					"    vec_compactly_supported_in⟨n⟩(W, λx:(num → real). β(j)(x) * P(j)(x))",
				Derive(func(b *Argument) {
					j := b.FixAs[Nat]("j")
					product := b.TermAs[Fun[Fun[Nat, Real], Real]]("P(j)")
					b.Show(
						"a multiple of a function with compact support in a set has compact support in it",
						By(
							chosen.At(j),
							CompactlySupportedMul.At(n, V, b.TermAs[Fun[Fun[Nat, Real], Real]]("α(j)"), product),
							CompactlySupportedMul.At(n, W, b.TermAs[Fun[Fun[Nat, Real], Real]]("β(j)"), product)))
				}))
			localP := a.Have(
				"about each point of U lies an open set on which P(j) vanishes for all large j",
				Statement{
					Binders: "∀x:(num → real).",
					Hypotheses: []string{
						"x ∈ U",
					},
					Conclusion: "∃O:set(num → real). ∃N:num. " +
						"    O ∈ euclidean_topology(n) ∧ x ∈ O ∧ ∀y:(num → real). ∀j:num. y ∈ O ∧ N ≤ j ⇒ P(j)(y) = &0",
				},
				Derive(func(b *Argument) {
					x := b.FixAs[Fun[Nat, Real]]("x")
					inU := b.Assume()
					m, inKm := b.ObtainAs[Nat](
						"x lies in some K(m)",
						"∃m:num. x ∈ K(m)",
						By(levels[1].At(x), inU))
					next := b.TermAs[Set[Fun[Nat, Real]]]("K(m + 1)")
					b.Take(b.TermAs[Set[Fun[Nat, Real]]]("interior(euclidean_topology(n), K(m + 1))"))
					b.Take(b.TermAs[Nat]("m + 2"))
					about := b.Have(
						"the interior of K(m + 1) is an open set about x",
						"interior(euclidean_topology(n), K(m + 1)) ∈ euclidean_topology(n) ∧ "+
							"x ∈ interior(euclidean_topology(n), K(m + 1))",
						BySets(
							levels[0].At(m),
							inKm,
							topological_space.InteriorOpen,
							euclidean_topology.EuclideanTopology.At(n)))
					beyond := b.Have(
						"on it P(j) vanishes for j ≥ m + 2, the interior lying in K(m + 1)",
						"∀y:(num → real). ∀j:num. y ∈ interior(euclidean_topology(n), K(m + 1)) ∧ m + 2 ≤ j ⇒ P(j)(y) = &0",
						Derive(func(c *Argument) {
							y := c.FixAs[Fun[Nat, Real]]("y")
							j := c.FixAs[Nat]("j")
							past := c.Assume()
							inNext := c.Have(
								"y lies in K(m + 1)",
								"y ∈ K(m + 1)",
								BySets(past, topological_space.InteriorSubset.At(space, next)))
							c.Show(
								"and m + 1 < j, so P(j) vanishes at y",
								ByArith(vanish.At(c.TermAs[Nat]("m + 1"), j, y), inNext, past))
						}))
					b.Show(
						"so the interior of K(m + 1) and m + 2 serve",
						By(about, beyond))
				}))
			killed := a.Have(
				"where P(j) vanishes, so do α(j)·P(j) and β(j)·P(j)",
				"∀j:num. ∀y:(num → real). P(j)(y) = &0 ⇒ α(j)(y) * P(j)(y) = &0 ∧ β(j)(y) * P(j)(y) = &0",
				Derive(func(b *Argument) {
					b.FixAs[Nat]("j")
					b.FixAs[Fun[Nat, Real]]("y")
					zero := b.Assume()
					b.Show(
						"a multiple of 0 is 0",
						ByArith(zero))
				}))
			finiteA := a.Have(
				"so the terms α(j)·P(j) are locally finite in U",
				Statement{
					Binders: "∀x:(num → real).",
					Hypotheses: []string{
						"x ∈ U",
					},
					Conclusion: "∃O:set(num → real). ∃N:num. " +
						"    O ∈ euclidean_topology(n) ∧ " +
						"    x ∈ O ∧ " +
						"    ∀y:(num → real). ∀j:num. y ∈ O ∧ N ≤ j ⇒ α(j)(y) * P(j)(y) = &0",
				},
				By(localP, killed))
			finiteB := a.Have(
				"and so are the terms β(j)·P(j)",
				Statement{
					Binders: "∀x:(num → real).",
					Hypotheses: []string{
						"x ∈ U",
					},
					Conclusion: "∃O:set(num → real). ∃N:num. " +
						"    O ∈ euclidean_topology(n) ∧ " +
						"    x ∈ O ∧ " +
						"    ∀y:(num → real). ∀j:num. y ∈ O ∧ N ≤ j ⇒ β(j)(y) * P(j)(y) = &0",
				},
				By(localP, killed))
			phi, sumA := a.ObtainAs[Fun[Fun[Nat, Real], Real]](
				"the terms α(j)·P(j) sum to a smooth function φ on U whose support, closed in U, lies in V",
				"∃φ:((num → real) → real). "+
					"    (∀x:(num → real). ∀N:num. "+
					"        x ∈ U ∧ (∀j:num. N ≤ j ⇒ α(j)(x) * P(j)(x) = &0) ⇒ φ(x) = Σ_{j<N} α(j)(x) * P(j)(x)) ∧ "+
					"    vec_smooth_on⟨n⟩(U, φ) ∧ "+
					"    closure(subtopology(euclidean_topology(n), U), {x:num → real | x ∈ U ∧ φ(x) ≠ &0}) ⊆ V",
				By(
					finiteA,
					supports,
					smoothTerms,
					isOpen,
					SmoothLocallyFiniteSum.At(
						n,
						U,
						V,
						a.TermAs[Fun2[Nat, Fun[Nat, Real], Real]]("λj:num. λx:(num → real). α(j)(x) * P(j)(x)"))))
			psi, sumB := a.ObtainAs[Fun[Fun[Nat, Real], Real]](
				"and the terms β(j)·P(j) to one ψ whose support lies in W",
				"∃ψ:((num → real) → real). "+
					"    (∀x:(num → real). ∀N:num. "+
					"        x ∈ U ∧ (∀j:num. N ≤ j ⇒ β(j)(x) * P(j)(x) = &0) ⇒ ψ(x) = Σ_{j<N} β(j)(x) * P(j)(x)) ∧ "+
					"    vec_smooth_on⟨n⟩(U, ψ) ∧ "+
					"    closure(subtopology(euclidean_topology(n), U), {x:num → real | x ∈ U ∧ ψ(x) ≠ &0}) ⊆ W",
				By(
					finiteB,
					supports,
					smoothTerms,
					isOpen,
					SmoothLocallyFiniteSum.At(
						n,
						U,
						W,
						a.TermAs[Fun2[Nat, Fun[Nat, Real], Real]]("λj:num. λx:(num → real). β(j)(x) * P(j)(x)"))))
			ofPhi := a.Conjuncts(
				sumA,
				"φ is the sum of the terms α(j)·P(j)",
				"it is smooth on U",
				"its support lies in V")
			ofPsi := a.Conjuncts(
				sumB,
				"ψ is the sum of the terms β(j)·P(j)",
				"it is smooth on U",
				"its support lies in W")
			unity := a.Have(
				"φ and ψ are nonnegative and add up to 1 on U",
				"∀x:(num → real). x ∈ U ⇒ &0 ≤ φ(x) ∧ &0 ≤ ψ(x) ∧ φ(x) + ψ(x) = &1",
				Derive(func(b *Argument) {
					x := b.FixAs[Fun[Nat, Real]]("x")
					inU := b.Assume()
					m, inKm := b.ObtainAs[Nat](
						"x lies in some K(m)",
						"∃m:num. x ∈ K(m)",
						By(levels[1].At(x), inU))
					last := b.TermAs[Nat]("m + 1")
					tail := b.Have(
						"from m + 1 on the terms vanish at x, P(j) vanishing on K(m)",
						"∀j:num. m + 1 ≤ j ⇒ α(j)(x) * P(j)(x) = &0 ∧ β(j)(x) * P(j)(x) = &0",
						Derive(func(c *Argument) {
							j := c.FixAs[Nat]("j")
							past := c.Assume()
							c.Show(
								"P(j) vanishes at x, a point of K(m) with m < j, and so do the terms",
								ByArith(vanish.At(m, j, x), past, inKm))
						}))
					sums := b.Have(
						"so φ(x) and ψ(x) are the sums of the terms below m + 1",
						"φ(x) = Σ_{j<m + 1} α(j)(x) * P(j)(x) ∧ ψ(x) = Σ_{j<m + 1} β(j)(x) * P(j)(x)",
						By(ofPhi[0].At(x, last), ofPsi[0].At(x, last), tail, inU))
					terms := b.Have(
						"each term is nonnegative at x",
						"∀j:num. &0 ≤ α(j)(x) * P(j)(x) ∧ &0 ≤ β(j)(x) * P(j)(x)",
						Derive(func(c *Argument) {
							j := c.FixAs[Nat]("j")
							signs := c.Have(
								"α(j), β(j) and P(j) are nonnegative at x",
								"&0 ≤ α(j)(x) ∧ &0 ≤ β(j)(x) ∧ &0 ≤ P(j)(x)",
								By(complements.At(j), nat_order.LessEqRefl.At(j), chosen.At(j)))
							c.Show(
								"so are the products",
								ByArith(signs))
						}))
					nonnegSums := b.Have(
						"so φ(x) and ψ(x) are nonnegative",
						"&0 ≤ Σ_{j<m + 1} α(j)(x) * P(j)(x) ∧ &0 ≤ Σ_{j<m + 1} β(j)(x) * P(j)(x)",
						By(terms, real_sum.Nonneg))
					b.Show(
						"and φ(x) + ψ(x) = 1 − P(m + 1)(x) = 1, P(m + 1) vanishing on K(m)",
						ByArith(telescoping.At(last, x), sums, nonnegSums, vanish.At(m, last, x), inKm))
				}))
			a.Take(phi)
			a.Take(psi)
			a.Show(
				"φ and ψ are smooth on U, a partition of unity there, with supports in V and in W",
				By(unity, ofPhi[1], ofPsi[1], ofPhi[2], ofPsi[2]))
		}),
})}
