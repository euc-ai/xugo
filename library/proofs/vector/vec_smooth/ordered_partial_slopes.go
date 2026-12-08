// Bounds on line derivatives of ordered coordinate partials.

package vec_smooth

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/real/real_sgn_abs"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/vector/euclidean"
	"github.com/euc-ai/xugo/library/registry"
)

// OrderedPartialSegmentSlopes — for g smooth on an open U, a bound b on the
// ordered partials of order k + 1 along letters below n bounds the
// derivative of an ordered partial of order k along a line of direction w by
// n‖w‖b: the derivative pairs the partials of the order-k partial with w, and
// each of those partials is an ordered partial of order k + 1.
var OrderedPartialSegmentSlopes = orderedPartialSegmentSlopesThm{family.Add(registry.ProofEntry{
	Name: "OrderedPartialSegmentSlopes",
	Key:  "prop_7c3c0f22e3a76fab",
	Build: family.Theorem(Statement{
		Binders: "∀n:num. " +
			"∀U:set(num → real). " +
			"∀g:((num → real) → real). " +
			"∀x w:(num → real). " +
			"∀k:num. " +
			"∀v:(num → num). " +
			"∀t b:real.",
		Hypotheses: []string{
			"U ∈ euclidean_topology(n)",
			"vec_smooth_on⟨n⟩(U, g)",
			"vec⟨n⟩(x)",
			"vec⟨n⟩(w)",
			"∀i:num. i < k ⇒ v(i) < n",
			"x + t • w ∈ U",
			"∀u:(num → num). " +
				"    (∀i:num. i < suc(k) ⇒ u(i) < n) ⇒ |ordered_partial_derivative(g, suc(k), u, x + t • w)| ≤ b",
		},
		Conclusion: "real_derivative_at(λs:real. ordered_partial_derivative(g, k, v, x + s • w), " +
			"    t, " +
			"    Σ_{j<n} partial_derivative(ordered_partial_derivative(g, k, v), j, x + t • w) * w(j)) ∧ " +
			"|Σ_{j<n} partial_derivative(ordered_partial_derivative(g, k, v), j, x + t • w) * w(j)| ≤ " +
			"(&n * ‖w‖_n) * b",
	}, func(
		a *Argument,
		n *Expr[Nat],
		U *Expr[Set[Fun[Nat, Real]]],
		g *Arrow[Fun[Nat, Real], Real],
		x, w *Arrow[Nat, Real],
		k *Expr[Nat],
		v *Arrow[Nat, Nat],
		t, _ *Expr[Real],
		given Fact,
	) {
		type point = Fun[Nat, Real]
		type word = Fun[Nat, Nat]
		conditions := a.Conjuncts(
			given,
			"U is open",
			"g is smooth on U",
			"the line starts at an n-vector",
			"the direction is an n-vector",
			"the word's first k letters are below n",
			"the point at t belongs to U",
			"every ordered partial of order k + 1 along letters below n is bounded by b")
		tower := a.Conjuncts(
			OrderedPartialTower.At(n, U, g),
			"only the first k letters enter the order-k partial",
			"the ordered partials of g along letters below n are smooth")
		partial := a.TermAs[Fun[point, Real]]("ordered_partial_derivative(g, k, v)")
		class := a.Have(
			"the order-k partial along v is smooth, so of class C¹",
			"vec_continuously_differentiable_on⟨n⟩(U, 1, ordered_partial_derivative(g, k, v))",
			By(conditions[1], conditions[4], tower[1].At(k, v), At(SmoothOnDef, n, U, partial)))
		line := a.Have(
			"the line derivative is the pairing of the partial derivatives with w",
			"real_derivative_at(λs:real. ordered_partial_derivative(g, k, v, x + s • w), "+
				"    t, "+
				"    Σ_{j<n} partial_derivative(ordered_partial_derivative(g, k, v), j, x + t • w) * w(j))",
			By(
				conditions[0],
				conditions[2],
				conditions[3],
				class,
				conditions[5],
				At(ScalarDerivativeAlongLine, n, U, partial, x, w, t)))
		a.LetAs[point]("y", "x + t • w")
		partialBound := a.Have(
			"every first partial of the order-k partial along a coordinate is a bounded partial of order k + 1",
			"∀j:num. j < n ⇒ |partial_derivative(ordered_partial_derivative(g, k, v), j, y)| ≤ b",
			Derive(func(c *Argument) {
				c.FixAs[Nat]("j")
				below := c.Assume()
				u, changed := c.LetAs[word]("u", "λi:num. COND(i = k, j, v(i))")
				same := c.Have(
					"the two words agree on the first k letters",
					"∀i:num. i < k ⇒ v(i) = u(i)",
					Derive(func(d *Argument) {
						d.FixAs[Nat]("i")
						earlier := d.Assume()
						d.Show(
							"only the letter at k was changed",
							changed.Rw(),
							CondRewrite(),
							ByArith(earlier))
					}))
				entry := c.Have(
					"the letter at k is j",
					"u(k) = j",
					changed.Rw(),
					Basic())
				lower := c.Have(
					"the two words give the same order-k partial",
					"ordered_partial_derivative(g, k, v) = ordered_partial_derivative(g, k, u)",
					By(same, tower[0].At(k, v, u)))
				next := c.Have(
					"the partial of order k + 1 along u is the partial of the order-k partial along v in coordinate j",
					"ordered_partial_derivative(g, suc(k), u, y) = "+
						"partial_derivative(ordered_partial_derivative(g, k, v), j, y)",
					Simp(Fwd(OrderedPartialDerivativeDef)),
					By(Normalized, lower, entry))
				active := c.Have(
					"the first k + 1 letters of the new word are below n",
					"∀i:num. i < suc(k) ⇒ u(i) < n",
					Derive(func(d *Argument) {
						i := d.FixAs[Nat]("i")
						inPrefix := d.Assume()
						d.Show(
							"the earlier letters come from v and the letter at k is j",
							changed.Rw(),
							CondRewrite(),
							ByArith(below, inPrefix, conditions[4].At(i)))
					}))
				c.Show(
					"read the bound of order k + 1 at u",
					By(active, next, conditions[6].At(u)))
			}))
		norm := a.Have(
			"the direction norm is nonnegative",
			"&0 ≤ ‖w‖_n",
			By(At(euclidean.NormNonneg, n, w)))
		perTerm := a.Have(
			"each summand is bounded by b times the direction norm",
			Statement{
				Binders:    "∀j:num.",
				Hypotheses: []string{"j ∈ {j:num | j < n}"},
				Conclusion: "|partial_derivative(ordered_partial_derivative(g, k, v), j, y) * w(j)| ≤ ‖w‖_n * b",
			},
			Derive(func(c *Argument) {
				j := c.FixAs[Nat]("j")
				inRange := c.Assume()
				below := c.Have(
					"the summation index is an active coordinate",
					"j < n",
					BySets(inRange))
				partial := c.Have(
					"the partial at j is bounded by b",
					"|partial_derivative(ordered_partial_derivative(g, k, v), j, y)| ≤ b",
					By(below, partialBound.At(j)))
				coordinate := c.Have(
					"the magnitude of w(j) is bounded by the norm",
					"|w(j)| ≤ ‖w‖_n",
					By(below, At(euclidean.ComponentLeNorm, n, j, w)))
				coordinateValue := c.TermAs[Real]("w(j)")
				partialValue := c.TermAs[Real]("partial_derivative(ordered_partial_derivative(g, k, v), j, y)")
				c.Show(
					"multiply the two absolute-value bounds",
					ByArith(
						partial,
						coordinate,
						norm,
						real_sgn_abs.AbsMul.At(partialValue, coordinateValue),
						real_sgn_abs.AbsNonneg.At(partialValue),
						real_sgn_abs.AbsNonneg.At(coordinateValue)))
			}))
		rangeSet := a.TermAs[Set[Nat]]("{j:num | j < n}")
		sum := a.BigOpAs[Nat, Real](
			"Σ_{j<n} partial_derivative(ordered_partial_derivative(g, k, v), j, y) * w(j)")
		perCoordinate := a.TermAs[Real]("‖w‖_n * b")
		count := a.Have(
			"the coordinate index set has n elements",
			"card({j:num | j < n}) = n",
			By(num_segment.HasSizeBelowStrict.At(n), cardinality.HasSizeDef.At(rangeSet, n)))
		cast := a.Have(
			"the embedded index count is n",
			"&card({j:num | j < n}) = &n",
			By(count))
		total := a.Have(
			"the magnitude of the sum is at most its term count times the bound",
			"|Σ_{j<n} partial_derivative(ordered_partial_derivative(g, k, v), j, y) * w(j)| ≤ "+
				"&card({j:num | j < n}) * (‖w‖_n * b)",
			By(
				perTerm,
				num_segment.FiniteBelowStrict.At(n),
				real_sum.TriangleBound.At(rangeSet, sum.Summand(), perCoordinate)))
		magnitude := a.Have(
			"the line slope is bounded by the coordinate count, the direction norm and b",
			"|Σ_{j<n} partial_derivative(ordered_partial_derivative(g, k, v), j, y) * w(j)| ≤ (&n * ‖w‖_n) * b",
			ByArith(cast, total))
		a.Show(
			"the derivative has the required value and magnitude",
			By(line, magnitude))
	}),
})}
