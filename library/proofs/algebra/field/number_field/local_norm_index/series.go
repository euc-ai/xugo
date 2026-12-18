// series.go — series in a valued field: the partial sums and tails of terms
// in a ball staying in the ball, a series whose terms tend to zero
// converging in the completion, a series with a single term, scaled, or
// read without its first term, the powers of a series as convolution powers
// of its terms, and a triangular double series summed by rows as by columns.

package local_norm_index

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field_completion"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/local_fields"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/valued_series"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/registry"
)

// NullSeriesConverges — in the completion of K at P, a series whose terms
// tend to zero converges, and when every term after the first lies in the
// m-th ideal the sum lies within that ideal of the first term. The tails of
// the partial sums lie in every ball from some point on, so the partial sums
// are Cauchy and converge by completeness; and every partial sum lies within
// the m-th ideal of the first term, so the limit does too.
var NullSeriesConverges = nullSeriesConvergesThm{family.Add(registry.ProofEntry{
	Name: "NullSeriesConverges",
	Key:  "prop_31aeb9217e2c6791",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(complex). ∀P:set(complex). ∀m:num. ∀t:(num → complex).",
		Hypotheses: []string{
			"nf_host(K)",
			"nf_prime(K, P)",
			"∀i:num. t(i) ∈ adic_field(K, P).carrier",
			"∀i:num. 0 < i ⇒ t(i) ∈ adic_ideal(K, P, m)",
			"∀r:num. ∃N:num. ∀i:num. N < i ⇒ t(i) ∈ adic_ideal(K, P, r)",
		},
		Conclusion: "∃y:complex. " +
			"    adic_series(adic_field(K, P), adic_order(K, P), t, y) ∧ " +
			"    adic_field(K, P).sub(y, t(0)) ∈ adic_ideal(K, P, m)",
	}, func(
		a *Argument,
		K *Expr[FieldOps[Complex]],
		P *Expr[Set[Complex]],
		m *Expr[Nat],
		t *Arrow[Nat, Complex],
		h Fact,
	) {
		parts := a.Conjuncts(
			h,
			"K is a host number field",
			"P is a nonzero prime",
			"every term lies in the completion",
			"every term after the first lies in the m-th ideal",
			"the terms tend to zero")
		model := a.Have(
			"the chosen completion is an adic model of K at P",
			"adic_model(K, P, adic_field(K, P), adic_order(K, P), adic_map(K, P))",
			By(parts[0], parts[1], local_fields.AdicModelChosen.At(K, P)))
		completion := a.Conjuncts(
			a.Unfolded(model, local_fields.AdicModelDef),
			"the completion is a field",
			"its order is a valuation",
			"K embeds into it by a ring homomorphism",
			"the embedding carries the order at P",
			"K is dense in it",
			"it is complete")
		L := completion[0]
		field_ := a.TermAs[FieldOps[Complex]]("adic_field(K, P)")
		order := a.TermAs[Fun[Complex, Int]]("adic_order(K, P)")
		sums := a.Have(
			"every partial sum lies in the completion",
			"∀k:num. field_partial_sum(adic_field(K, P), t, k) ∈ adic_field(K, P).carrier",
			Derive(func(b *Argument) {
				k := b.FixAs[Nat]("k")
				b.Show(
					"a finite sum of elements of the completion",
					By(parts[2], field.PartialSumIn.Read(L).At(t, k)))
			}))
		cauchy := a.Have(
			"the partial sums are Cauchy",
			"∀r:num. ∃M:num. ∀j k:num. "+
				"    M ≤ j ∧ M ≤ k ⇒ "+
				"    adic_field(K, P).sub(field_partial_sum(adic_field(K, P), t, j), "+
				"        field_partial_sum(adic_field(K, P), t, k)) ∈ "+
				"    adic_ball(adic_field(K, P), adic_order(K, P), r)",
			Derive(func(b *Argument) {
				r := b.FixAs[Nat]("r")
				N, small := b.UnpackAs[Nat](parts[4].At(r), "N")
				b.Take(N)
				smallBall := b.Simplified(small, Fwd(local_fields.AdicIdealDef))
				tail := b.Have(
					"past N, a partial sum lies within the r-th ball of the one up to N",
					Statement{
						Binders:    "∀k:num.",
						Hypotheses: []string{"N ≤ k"},
						Conclusion: "adic_field(K, P).sub(field_partial_sum(adic_field(K, P), t, k), " +
							"    field_partial_sum(adic_field(K, P), t, N)) ∈ " +
							"adic_ball(adic_field(K, P), adic_order(K, P), r)",
					},
					Derive(func(c *Argument) {
						c.FixAs[Nat]("k")
						late := c.Assume()
						length := c.Have(
							"k is N plus the length k − N of the tail",
							"N + (k - N) = k",
							ByArith(late))
						reach := c.Have(
							"the tail of length k − N lies in the ball",
							"adic_field(K, P).sub(field_partial_sum(adic_field(K, P), t, N + (k - N)), "+
								"    field_partial_sum(adic_field(K, P), t, N)) ∈ "+
								"adic_ball(adic_field(K, P), adic_order(K, P), r)",
							By(
								L,
								parts[2],
								smallBall,
								completion[1],
								valued_series.TailSumInBall.At(field_, order, t, r, N, c.TermAs[Nat]("k - N"))))
						c.Do(length.Rw())
						c.Show(
							"which is the tail up to k",
							By(reach))
					}))
				j := b.FixAs[Nat]("j")
				k := b.FixAs[Nat]("k")
				late := b.Assume()
				split := b.Have(
					"the difference of two partial sums is the difference of their tails past N",
					"adic_field(K, P).sub(field_partial_sum(adic_field(K, P), t, j), "+
						"    field_partial_sum(adic_field(K, P), t, k)) = "+
						"adic_field(K, P).sub(adic_field(K, P).sub(field_partial_sum(adic_field(K, P), t, j), "+
						"        field_partial_sum(adic_field(K, P), t, N)), "+
						"    adic_field(K, P).sub(field_partial_sum(adic_field(K, P), t, k), "+
						"        field_partial_sum(adic_field(K, P), t, N)))",
					ByArith(L, sums.At(N), sums.At(j), sums.At(k)))
				b.Do(split.Rw())
				b.Show(
					"both tails lie in the ball, which is closed under subtraction",
					By(
						L,
						tail.At(j),
						tail.At(k),
						completion[1],
						late,
						field_completion.AdicBallClosed.At(
							field_,
							order,
							r,
							b.TermAs[Complex](
								"adic_field(K, P).sub(field_partial_sum(adic_field(K, P), t, j), "+
									"    field_partial_sum(adic_field(K, P), t, N))"),
							b.TermAs[Complex](
								"adic_field(K, P).sub(field_partial_sum(adic_field(K, P), t, k), "+
									"    field_partial_sum(adic_field(K, P), t, N))"))))
			}))
		y, limit := a.ObtainAs[Complex](
			"by completeness the partial sums converge to some y",
			"∃y:complex. "+
				"    adic_converges(adic_field(K, P), "+
				"        adic_order(K, P), "+
				"        λk:num. field_partial_sum(adic_field(K, P), t, k), "+
				"        y)",
			By(
				completion[5].At(a.TermAs[Fun[Nat, Complex]]("λk:num. field_partial_sum(adic_field(K, P), t, k)")),
				cauchy,
				sums))
		limits := a.Conjuncts(
			a.Unfolded(limit, field_completion.AdicConvergesDef),
			"y lies in the completion",
			"y less the partial sums tends to zero")
		series := a.Have(
			"y is the sum of the series",
			"adic_series(adic_field(K, P), adic_order(K, P), t, y)",
			By(limit, valued_series.AdicSeriesDef))
		M, near := a.UnpackAs[Nat](limits[1].At(m), "M")
		start := a.Simplified(parts[3], Fwd(local_fields.AdicIdealDef))
		reach := a.Have(
			"the partial sum up to M lies within the m-th ball of the first term",
			"adic_field(K, P).sub(field_partial_sum(adic_field(K, P), t, 0 + M), "+
				"    field_partial_sum(adic_field(K, P), t, 0)) ∈ "+
				"adic_ball(adic_field(K, P), adic_order(K, P), m)",
			By(
				L,
				parts[2],
				start,
				completion[1],
				valued_series.TailSumInBall.At(field_, order, t, m, a.TermAs[Nat]("0"), M)))
		head := a.Simplified(reach, Fwd(nat_arith.AddLeftZeroClause))
		within := a.Have(
			"y lies within the m-th ideal of the first term",
			"adic_field(K, P).sub(y, t(0)) ∈ adic_ideal(K, P, m)",
			Derive(func(b *Argument) {
				split := b.Have(
					"y less the first term is the partial sum's distance from the first term plus y's distance from it",
					"adic_field(K, P).sub(y, t(0)) = "+
						"adic_field(K, P).add(adic_field(K, P).sub(field_partial_sum(adic_field(K, P), t, M), "+
						"        field_partial_sum(adic_field(K, P), t, 0)), "+
						"    adic_field(K, P).sub(y, field_partial_sum(adic_field(K, P), t, M)))",
					ByArith(
						L,
						parts[2].At(b.TermAs[Nat]("0")),
						limits[0],
						field.PartialSumFirst.Read(L).At(t),
						parts[2],
						sums.At(M),
						sums.At(b.TermAs[Nat]("0"))))
				b.Do(split.Rw())
				b.Show(
					"both lie in the m-th ball, which is closed under addition",
					By(
						L,
						head,
						near.At(M),
						nat_order.LessEqRefl,
						completion[1],
						local_fields.AdicIdealDef,
						field_completion.AdicBallClosed.At(
							field_,
							order,
							m,
							b.TermAs[Complex](
								"adic_field(K, P).sub(field_partial_sum(adic_field(K, P), t, M), "+
									"    field_partial_sum(adic_field(K, P), t, 0))"),
							b.TermAs[Complex]("adic_field(K, P).sub(y, field_partial_sum(adic_field(K, P), t, M))"))))
			}))
		a.Take(y)
		a.Show(
			"y is the sum, and lies within the m-th ideal of the first term",
			By(series, within))
	}),
})}
