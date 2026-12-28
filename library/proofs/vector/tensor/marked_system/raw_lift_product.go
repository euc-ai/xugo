package marked_system

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_field"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_div_mod"
	"github.com/euc-ai/xugo/library/proofs/real/real_int"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/registry"
)

// BatchDigitLiftProduct — multiplying two lifted digits adds their degrees.
// Only one pair of indices contributes. Crossing degree N contributes one
// extra factor of δ and returns the degree to the first N positions.
var BatchDigitLiftProduct = batchDigitLiftProductThm{family.Add(registry.ProofEntry{
	Name: "BatchDigitLiftProduct",
	Key:  "prop_a6f58b452aeab7f7",
	Build: family.Sections(Statement{
		Binders: "∀N t u s r:num. ∀δ c d:complex.",
		Hypotheses: []string{
			"s < N",
			"r < N",
		},
		Conclusion: "batch_product(N, δ, «v», «w») = " +
			"COND(s + r < N, «lift»(t + u, s + r, c * d), «lift»(t + u + 1, s + r - N, c * d))",
		Abbrev: Abbrev{
			{Name: "weight", Text: "λm:num. λx:complex. x * monoid_pow(complex_mul, &1, δ, m)"},
			{Name: "lift", Text: "λm l:num. λx:complex. λi:num. COND(i = l, «weight»(m, x), &0)"},
			{Name: "v", Text: "λi:num. «lift»(t, s, c, i)"},
			{Name: "w", Text: "λj:num. «lift»(u, r, d, j)"},
			{Name: "pair", Text: "λi j k:num. λx y:complex. " +
				"    COND(i + j = k, x * y, COND(i + j = k + N, δ * (x * y), &0))"},
			{Name: "row", Text: "λk i:num. " +
				"    module_sum(complex_add, &0, {j:num | j < N}, λj:num. «pair»(i, j, k, «v»(i), «w»(j)))"},
			{Name: "coefficient", Text: "λk:num. module_sum(complex_add, &0, {i:num | i < N}, «row»(k))"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		single := ctx.Lemma(Statement{
			Binders: "∀N s:num. ∀f:(num → complex).",
			Hypotheses: []string{
				"s < N",
				"∀i:num. i ≠ s ⇒ f(i) = &0",
			},
			Conclusion: "module_sum(complex_add, &0, {i:num | i < N}, f) = f(s)",
		}, func(a *Argument, N, s *Expr[Nat], f *Arrow[Nat, Complex], inside, supported Fact) {
			addition := comm_ring.AddMonoidOn.Read(complex_field.CommRingOn)
			a.Show(
				"sum the only possible nonzero term",
				By(
					inside,
					supported,
					num_segment.FiniteBelowStrict.At(N),
					finite_sum.ModuleSumAtOneIndex.Read(addition)))
		})
		coefficient := ctx.Lemma(Statement{
			Binders: "∀N t u s r:num. ∀δ c d:complex. ∀k:num.",
			Hypotheses: []string{
				"s < N",
				"r < N",
			},
			Conclusion: "«coefficient»(k) = «pair»(s, r, k, «weight»(t, c), «weight»(u, d))",
		}, func(
			a *Argument,
			N, t, u, s, r *Expr[Nat],
			δ, c, d *Expr[Complex],
			k *Expr[Nat],
			sIn, rIn Fact,
		) {
			rightZero := comm_ring.MulRightZero.Read(complex_field.CommRing)
			rows := a.Have(
				"in every row only column r can contribute",
				"∀i:num. «row»(k, i) = «pair»(i, r, k, «v»(i), «w»(r))",
				Derive(func(b *Argument) {
					b.FixAs[Nat]("i")
					offColumn := b.Have(
						"the second digit vanishes away from r",
						"∀j:num. j ≠ r ⇒ «pair»(i, j, k, «v»(i), «w»(j)) = &0",
						By(rightZero))
					terms := b.TermAs[Fun[Nat, Complex]]("λj:num. «pair»(i, j, k, «v»(i), «w»(j))")
					b.Show(
						"evaluate the inner sum at r",
						By(rIn, offColumn, At(single, N, r, terms)))
				}))
			offRow := a.Have(
				"the first digit kills every row except s",
				"∀i:num. i ≠ s ⇒ «row»(k, i) = &0",
				Derive(func(b *Argument) {
					i := b.FixAs[Nat]("i")
					away := b.Assume()
					b.Show(
						"both the direct and wrapped contributions vanish",
						By(away, rows.At(i), rightZero, comm_ring.MulLeftZero.Read(complex_field.CommRing)))
				}))
			a.Show(
				"evaluate the outer sum at s and read column r",
				By(sIn, offRow, rows.At(s), At(single, N, s, a.TermAs[Fun[Nat, Complex]]("«row»(k)"))))
		})
		return ctx.Theorem(headline, func(
			a *Argument,
			N, t, u, s, r *Expr[Nat],
			δ, c, d *Expr[Complex],
			sIn, rIn Fact,
		) {
			a.Do(Simp(Fwd(BatchProductDef)))
			a.Do(Funext())
			k := a.FixAs[Nat]("k")
			onlyPair := a.Have(
				"the two sums leave the contribution from degrees s and r",
				"«coefficient»(k) = «pair»(s, r, k, «weight»(t, c), «weight»(u, d))",
				By(sIn, rIn, At(coefficient, N, t, u, s, r, δ, c, d, k)))
			a.Do(onlyPair.Rw())
			powers := comm_monoid.PowAdd.Read(complex_field.MulMonoid)
			a.Cases(a.TermAs[Bool]("s + r < N"))
			a.When(
				"the sum of degrees needs no reduction",
				func(b *Argument, below Fact) {
					value := b.Have(
						"the powers of δ combine",
						"«weight»(t, c) * «weight»(u, d) = «weight»(t + u, c * d)",
						ByArith(powers.At(δ, t, u)))
					position := b.Have(
						"the direct degree survives padding and no wrapped degree occurs",
						"s + r ≠ k + N ∧ (k = s + r ⇒ k < N)",
						ByArith(below))
					b.Show(
						"place the product at degree s + r",
						By(below, value, position))
				})
			a.Otherwise(
				"the sum of degrees crosses N once",
				func(b *Argument, carry Fact) {
					value := b.Have(
						"the wrap adds one power of δ",
						"δ * («weight»(t, c) * «weight»(u, d)) = «weight»(t + u + 1, c * d)",
						ByArith(
							powers.At(δ, t, u),
							powers.At(δ, b.TermAs[Nat]("t + u"), ctx.Nat(1)),
							comm_monoid.PowOne.Read(complex_field.MulMonoid).At(δ)))
					position := b.Have(
						"only the wrapped degree survives padding",
						"(k < N ⇒ s + r ≠ k) ∧ (s + r = k + N ⇔ k = s + r - N) ∧ (k = s + r - N ⇒ k < N)",
						ByArith(carry, rIn, sIn))
					b.Show(
						"place the shifted product at degree s + r - N",
						By(carry, value, position))
				})
		})
	}),
})}

// BatchDigitLiftAdd — the product of the digits indexed by a and b is
// the digit indexed by a + b, with coefficient the product of theirs.
// Euclidean division identifies the output degree and the power of δ.
var BatchDigitLiftAdd = batchDigitLiftAddThm{family.Add(registry.ProofEntry{
	Name: "BatchDigitLiftAdd",
	Key:  "prop_fd62ce98a0ecf041",
	Build: family.Theorem(Statement{
		Binders: "∀N a b:num. ∀δ c d:complex.",
		Hypotheses: []string{
			"N ≠ 0",
		},
		Conclusion: "batch_product(N, δ, «digit»(a, c), «digit»(b, d)) = «digit»(a + b, c * d)",
		Abbrev: Abbrev{
			{Name: "lift", Text: "λm l:num. λx:complex. λi:num. " +
				"    COND(i = l, x * monoid_pow(complex_mul, &1, δ, m), &0)"},
			{Name: "digit", Text: "λm:num. λx:complex. λi:num. «lift»(div(m, N), rem(m, N), x, i)"},
			{Name: "Q", Text: "div(a, N) + div(b, N)"},
			{Name: "R", Text: "rem(a, N) + rem(b, N)"},
		},
	}, func(arg *Argument, N, a, b *Expr[Nat], δ, c, d *Expr[Complex], nonzero Fact) {
		digits := arg.Have(
			"divide both indices by N",
			"a = div(a, N) * N + rem(a, N) ∧ rem(a, N) < N ∧ b = div(b, N) * N + rem(b, N) ∧ rem(b, N) < N",
			By(nonzero, nat_div_mod.Division.At(a, N), nat_div_mod.Division.At(b, N)))
		product := arg.Have(
			"multiply the two digits with their possible carry",
			"batch_product(N, δ, «digit»(a, c), «digit»(b, d)) = "+
				"COND(«R» < N, «lift»(«Q», «R», c * d), «lift»(«Q» + 1, «R» - N, c * d))",
			By(
				digits,
				BatchDigitLiftProduct.At(
					N,
					arg.TermAs[Nat]("div(a, N)"),
					arg.TermAs[Nat]("div(b, N)"),
					arg.TermAs[Nat]("rem(a, N)"),
					arg.TermAs[Nat]("rem(b, N)"),
					δ,
					c,
					d)))
		arg.Do(product.Rw())
		sum := arg.TermAs[Nat]("a + b")
		arg.Cases(arg.TermAs[Bool]("«R» < N"))
		arg.When(
			"the remainders add without a carry",
			func(p *Argument, below Fact) {
				split := p.Have(
					"add the two divisions",
					"a + b = «Q» * N + «R»",
					ByArith(digits))
				p.Show(
					"uniqueness identifies both sums",
					By(below, split, nat_div_mod.DivModUniq.At(sum, N, p.TermAs[Nat]("«Q»"), p.TermAs[Nat]("«R»"))))
			})
		arg.Otherwise(
			"one copy of N moves into the quotient",
			func(p *Argument, carry Fact) {
				split := p.Have(
					"after removing N the remaining degree lies below N",
					"a + b = («Q» + 1) * N + («R» - N) ∧ «R» - N < N",
					ByArith(carry, digits))
				p.Show(
					"uniqueness identifies the adjusted quotient and remainder",
					By(
						carry,
						split,
						nat_div_mod.DivModUniq.At(sum, N, p.TermAs[Nat]("«Q» + 1"), p.TermAs[Nat]("«R» - N"))))
			})
	}),
})}

// BatchDigitGradedProduct — the leading coefficients of two vectors
// multiply at the sum of the levels. One further digit of precision
// suffices to replace both vectors by monomial lifts.
var BatchDigitGradedProduct = batchDigitGradedProductThm{family.Add(registry.ProofEntry{
	Name: "BatchDigitGradedProduct",
	Key:  "prop_584e8d8c23c786dd",
	Build: family.Theorem(Statement{
		Binders: "∀E:field_ops(complex). " +
			"∀P:set(complex). " +
			"∀N a b:num. " +
			"∀δ c d:complex. " +
			"∀v w:(num → complex).",
		Hypotheses: []string{
			"nf_host(E)",
			"nf_prime(E, P)",
			"N ≠ 0",
			"δ ∈ nf_integers(E).carrier",
			"δ ≠ &0",
			"nf_order(E, P, δ) = 1",
			"c ∈ nf_integers(E).carrier",
			"d ∈ nf_integers(E).carrier",
			"«diff»(v, «digit»(a, c)) ∈ «I»(a + 1)",
			"«diff»(w, «digit»(b, d)) ∈ «I»(b + 1)",
		},
		Conclusion: "«diff»(batch_product(N, δ, v, w), «digit»(a + b, c * d)) ∈ «I»(a + b + 1)",
		Abbrev: Abbrev{
			{Name: "I", Text: "λk:num. batch_digit_ideal(E, P, N, k)"},
			{Name: "digit", Text: "λj:num. λz:complex. λi:num. " +
				"    COND(i = rem(j, N), z * monoid_pow(complex_mul, &1, δ, div(j, N)), &0)"},
			{Name: "diff", Text: "λu t:(num → complex). λi:num. u(i) - t(i)"},
		},
	}, func(
		arg *Argument,
		E *Expr[FieldOps[Complex]],
		P *Expr[Set[Complex]],
		N, a, b *Expr[Nat],
		δ, c, d *Expr[Complex],
		v, w *Arrow[Nat, Complex],
		host, prime, positive, integral, nonzero, uniformizer, leftInteger, rightInteger, leftError, rightError Fact,
	) {
		one := arg.Ctx().Nat(1)
		left := arg.TermAs[Fun[Nat, Complex]]("«digit»(a, c)")
		right := arg.TermAs[Fun[Nat, Complex]]("«digit»(b, d)")
		errorVector := arg.TermAs[Fun[Nat, Complex]]("«diff»(w, «digit»(b, d))")
		lifts := arg.Have(
			"Each lift belongs to its prescribed level",
			"«digit»(a, c) ∈ «I»(a) ∧ «digit»(b, d) ∈ «I»(b)",
			By(
				host,
				prime,
				positive,
				integral,
				nonzero,
				uniformizer,
				leftInteger,
				rightInteger,
				nat_div_mod.Division.At(a, N),
				nat_div_mod.Division.At(b, N),
				BatchDigitLift.At(E, P, N, arg.TermAs[Nat]("div(a, N)"), arg.TermAs[Nat]("rem(a, N)"), a, δ, c),
				BatchDigitLift.At(E, P, N, arg.TermAs[Nat]("div(b, N)"), arg.TermAs[Nat]("rem(b, N)"), b, δ, d)))
		remainder := arg.Have(
			"The second error also vanishes through b digits",
			"«diff»(w, «digit»(b, d)) ∈ «I»(b)",
			ByArith(rightError, BatchDigitIdealAntitone.At(E, P, N, b, arg.TermAs[Nat]("b + 1"), errorVector)))
		split := arg.Have(
			"The second vector is its error plus its lift",
			"(λi:num. «diff»(w, «digit»(b, d), i) + «digit»(b, d, i)) = w",
			Funext(),
			StripQuant(),
			ByArith())
		level := arg.Have(
			"Both terms belong to the same additive subgroup",
			"w ∈ «I»(b)",
			By(host, lifts, remainder, split, BatchDigitIdealAdditive.At(E, P, N, b, errorVector, right)))
		weight := arg.Have(
			"Reduction at degree N preserves the weight",
			"δ = &0 ∨ &N ≤ &N * real_of_int(nf_order(E, P, δ))",
			ByArith(uniformizer, real_int.OfNumBridge.At(one)))
		comparison := arg.Have(
			"Replacing the two inputs preserves one further digit of their product",
			"«diff»(batch_product(N, δ, v, w), batch_product(N, δ, «digit»(a, c), «digit»(b, d))) ∈ "+
				"«I»(a + b + 1)",
			By(
				host,
				integral,
				weight,
				lifts,
				level,
				leftError,
				rightError,
				BatchProductFilteredCongruence.At(E, P, N, a, b, one, δ, v, left, w, right)))
		arg.Show(
			"Multiply the two monomial lifts",
			By(positive, comparison, BatchDigitLiftAdd.At(N, a, b, δ, c, d)))
	}),
})}
