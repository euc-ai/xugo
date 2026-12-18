// inverse_compositions.go — log(exp(x)) = x and exp(log(a)) = a on a deep
// ideal: the terms of the two series as rational coefficients times powers,
// the columns of the substitution of one series into the other as images of
// the formal Lagrange terms, the orders of its entries, and the two inverse
// compositions read off the triangular double series they make.

package local_norm_index

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field_completion"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/local_fields"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/rational_image"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/valuation_order"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/valued_series"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/characteristic_zero"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/formal_composition"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// SubstitutionOrders — in a valued field, let the inner terms c(i), with
// c(0) = 0, have q·v(c(i)) ≥ q·i·n − e·(i − 1), and the outer coefficients
// d(k) have q·v(d(k)) ≥ −e·(k − 1), with e < q·n. Then every inner term has
// order at least 0, and the entries d(k)·cᵏ(m) of the substitution tend to
// zero uniformly in k: q·v of an entry is at least q·m·n − e·(m − 1), which
// is at least m, so past q·r every entry lies in the r-th ball.
var SubstitutionOrders = substitutionOrdersThm{family.Add(registry.ProofEntry{
	Name: "SubstitutionOrders",
	Key:  "prop_c069c71327279c77",
	Build: family.Theorem(Statement{
		Binders: "∀L:field_on(complex). ∀v:(complex → int). ∀c d:(num → complex). ∀q n e:num.",
		Hypotheses: []string{
			"valuation_order(field_ring(L), v)",
			"∀i:num. c(i) ∈ L.carrier",
			"c(0) = L.zero",
			"∀i:num. c(i) = L.zero ∨ &q * &i * &n ≤ &q * v(c(i)) + &e * (&i - &1)",
			"∀k:num. d(k) ∈ L.carrier",
			"∀k:num. d(k) = L.zero ∨ &0 ≤ &q * v(d(k)) + &e * (&k - &1)",
			"e < q * n",
		},
		Conclusion: "(∀i:num. c(i) ∈ adic_ball(L, v, 0)) ∧ " +
			"(∀r:num. ∃N:num. ∀k m:num. N < m ⇒ L.mul(d(k), «pow»(k, m)) ∈ adic_ball(L, v, r))",
		Abbrev: Abbrev{
			{Name: "pow", Text: "λk:num. λm:num. polynomial_pow(L.add, L.zero, L.mul, L.one, c, k, m)"},
		},
	}, func(
		a *Argument,
		L field.FieldFact[on.L],
		v *Arrow[Complex, Int],
		c, d *Arrow[Nat, Complex],
		q, n, e *Expr[Nat],
		order, cIn, start, cOrders, dIn, dOrders, deep Fact,
	) {
		fieldRing := field.RingOn.Read(L)
		laws := a.Unfolded(order, valuation_order.ValuationOrderDef)
		integral := a.Have(
			"every inner term has order at least 0",
			"∀i:num. c(i) ∈ adic_ball(L, v, 0)",
			Derive(func(b *Argument) {
				i := b.FixAs[Nat]("i")
				scaled := b.Have(
					"i·e ≤ i·q·n, and q is positive",
					"i * e ≤ i * (q * n) ∧ 0 < q",
					ByArith(deep))
				b.Show(
					"q·v(c(i)) ≥ i·(q·n − e) + e ≥ 0",
					Simp(Fwd(field_completion.AdicBallDef)),
					ByArith(cIn.At(i), cOrders.At(i), deep, scaled))
			}))
		null := a.Have(
			"past q·r every entry lies in the r-th ball",
			"∀r:num. ∃N:num. ∀k m:num. N < m ⇒ L.mul(d(k), «pow»(k, m)) ∈ adic_ball(L, v, r)",
			Derive(func(b *Argument) {
				b.FixAs[Nat]("r")
				b.Take(b.TermAs[Nat]("q * r"))
				k := b.FixAs[Nat]("k")
				m := b.FixAs[Nat]("m")
				late := b.Assume()
				coefficient := b.TermAs[Complex]("«pow»(k, m)")
				power := b.Conjuncts(
					GroupPremises(
						order, cIn, start, cOrders, valued_series.ConvolutionPowerOrder.Read(L).At(v, c, q, n, e, k, m)),
					"the coefficient of degree m of the k-th power lies in L",
					"and is zero or of q-scaled order at least q·m·n − e·(m − k)")
				scaled := b.Have(
					"m·(e + 1) ≤ m·q·n, and q is positive",
					"m * (e + 1) ≤ m * (q * n) ∧ 0 < q",
					ByArith(deep))
				product := comm_ring.MulIn.Read(fieldRing).AsFact().At(d.Apply(k), coefficient)
				b.Do(Simp(Fwd(field_completion.AdicBallDef)))
				nonzero := b.Assuming(
					b.TermAs[Bool]("¬(d(k) = L.zero ∨ «pow»(k, m) = L.zero)"),
					"a zero factor makes the entry zero",
					Given(func(f *Argument, zero Fact) {
						f.Do(zero.SplitDisj(
							LeftHolds(
								"the outer coefficient is zero",
								Given(func(g *Argument, left Fact) {
									g.Show(
										"so is the entry",
										ByArith(L, dIn.At(k), power[0], left, product))
								})),
							RightHolds(
								"the coefficient of the power is zero",
								Given(func(g *Argument, right Fact) {
									g.Show(
										"so is the entry",
										ByArith(L, dIn.At(k), power[0], right, product))
								}))))
					}))
				orders := b.Have(
					"the order of the entry is the sum of the orders of its factors",
					"v(L.mul(d(k), «pow»(k, m))) = v(d(k)) + v(«pow»(k, m))",
					By(nonzero, laws.At(d.Apply(k), coefficient), dIn.At(k), power[0], field.FieldRingDef))
				b.Show(
					"q·v of the entry is at least q·m·n − e·(m − 1) ≥ m > q·r",
					ByArith(L, nonzero, dIn.At(k), dOrders.At(k), late, orders, power[0], power[1], scaled, product))
			}))
		a.Show(
			"the inner terms are integral, and the entries tend to zero uniformly",
			By(integral, null))
	}),
})}

// AdicLogarithmOfExponential — for x in the n-th ideal of a deep n, when the
// exponential series at x sums to a, the logarithm series at a sums to x.
// The terms τ(i) = xⁱ/i! past the first sum to a − 1, and the k-th term of
// the logarithm at a is the image of (−1)ᵏ⁺¹/k times (a − 1)ᵏ, which is the
// sum of the k-th convolution power of τ scaled by that coefficient. These
// rows form a triangular double series whose entries tend to zero uniformly,
// so it has the sum of its columns; the column of degree m is the image of
// the Lagrange term of the logarithm at the exponential, 1 at m = 1 and 0
// elsewhere, times xᵐ, so the columns sum to x.
var AdicLogarithmOfExponential = adicLogarithmOfExponentialThm{family.Add(registry.ProofEntry{
	Name: "AdicLogarithmOfExponential",
	Key:  "prop_bb5581b18bae70d9",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(complex). ∀P:set(complex). ∀n:num. ∀x a:complex.",
		Hypotheses: []string{
			"nf_host(K)",
			"adic_deep(K, P, n)",
			"x ∈ adic_ideal(K, P, n)",
			"adic_series(adic_field(K, P), adic_order(K, P), adic_exponential(adic_field(K, P), x), a)",
		},
		Conclusion: "adic_series(adic_field(K, P), " +
			"    adic_order(K, P), " +
			"    adic_logarithm(adic_field(K, P), a), " +
			"    x)",
		Abbrev: Abbrev{
			{Name: "term", Text: "λi:num. " +
				"    adic_field(K, P).mul(rational_map(adic_field(K, P), series_exp_tail(i)), " +
				"        monoid_pow(adic_field(K, P).mul, adic_field(K, P).one, x, i))"},
			{Name: "pow", Text: "λk:num. λm:num. " +
				"    polynomial_pow(adic_field(K, P).add, " +
				"        adic_field(K, P).zero, " +
				"        adic_field(K, P).mul, " +
				"        adic_field(K, P).one, " +
				"        «term», " +
				"        k, " +
				"        m)"},
			{Name: "entry", Text: "λk:num. λm:num. " +
				"    adic_field(K, P).mul(rational_map(adic_field(K, P), series_log_tail(k)), «pow»(k, m))"},
		},
	}, func(
		arg *Argument,
		K *Expr[FieldOps[Complex]],
		P *Expr[Set[Complex]],
		n *Expr[Nat],
		x, a *Expr[Complex],
		host, deep, xIn, series Fact,
	) {
		below := arg.Conjuncts(
			GroupPremises(host, deep, DeepPrimeBelow.At(K, P, n)),
			"P is a nonzero prime",
			"p is prime",
			"p − 1 is positive")
		model := arg.Have(
			"the chosen completion is an adic model of K at P",
			"adic_model(K, P, adic_field(K, P), adic_order(K, P), adic_map(K, P))",
			By(host, below[0], local_fields.AdicModelChosen.At(K, P)))
		completion := arg.Conjuncts(
			arg.Unfolded(model, local_fields.AdicModelDef),
			"the completion is a field",
			"its order is a valuation",
			"K embeds into it by a ring homomorphism",
			"the embedding carries the order at P",
			"K is dense in it",
			"it is complete")
		L, order := completion[0], completion[1]
		fieldRing := field.RingOn.Read(L)
		v := arg.TermAs[Fun[Complex, Int]]("adic_order(K, P)")
		q := arg.TermAs[Nat]("nf_below(K, P) - 1")
		e := arg.TermAs[Nat]("nf_e(K, P)")
		terms := arg.TermAs[Fun[Nat, Complex]]("«term»")
		logTail := arg.TermAs[Fun[Nat, Real]]("series_log_tail")
		expTail := arg.TermAs[Fun[Nat, Real]]("series_exp_tail")
		charZero := arg.Have(
			"the completion has characteristic zero",
			"characteristic_zero(field_ring(adic_field(K, P)))",
			By(host, below[0], AdicCharacteristicZero.At(K, P)))
		xCarrier := arg.Have(
			"x lies in the completion",
			"x ∈ adic_field(K, P).carrier",
			BySets(xIn, local_fields.AdicIdealDef, field_completion.AdicBallDef))
		aIn := arg.Have(
			"a lies in the completion",
			"a ∈ adic_field(K, P).carrier",
			By(series, valued_series.AdicSeriesDef, field_completion.AdicConvergesDef))
		xm := arg.MemberOf[on.Any](x, xCarrier)
		expIn := arg.Have(
			"every term of the exponential series at x lies in the completion",
			"∀i:num. adic_exponential(adic_field(K, P), x, i) ∈ adic_field(K, P).carrier",
			Derive(func(b *Argument) {
				i := b.FixAs[Nat]("i")
				b.Show(
					"it lies in the ideal of depth 0",
					BySets(
						host,
						deep,
						xIn,
						local_fields.AdicIdealDef,
						field_completion.AdicBallDef,
						DeepExponentialIntegral.At(K, P, n, i, x)))
			}))
		oneInt := arg.Have(
			"the integer 1 is the one of the completion",
			"integer_map(field_ring(adic_field(K, P)), int_of_num(1)) = adic_field(K, P).one",
			By(characteristic_zero.IntegerMapHom.Read(fieldRing), field.FieldRingDef))
		first := arg.Have(
			"the first term is x⁰/0! = 1",
			"adic_exponential(adic_field(K, P), x, 0) = adic_field(K, P).one",
			Simp(Fwd(valued_series.AdicExponentialDef), Fwd(nat_arith.Factorial)),
			oneInt.Rw(),
			ByArith(L, xCarrier, field.InvOneOn.Read(L)))
		agree := arg.Have(
			"τ(i) is the image of 1/i! times xⁱ past 0, and 0 at 0",
			"∀i:num. «term»(i) = COND(i = 0, adic_field(K, P).zero, adic_exponential(adic_field(K, P), x, i))",
			Derive(func(b *Argument) {
				i := b.FixAs[Nat]("i")
				b.Show(
					"in characteristic zero",
					By(charZero, valued_series.ExponentialTermRational.Read(L).At(xm, i)))
			}))
		tail := arg.Have(
			"so the terms τ sum to a − 1",
			"adic_series(adic_field(K, P), "+
				"    adic_order(K, P), "+
				"    «term», "+
				"    adic_field(K, P).sub(a, adic_field(K, P).one))",
			By(
				series,
				first,
				expIn,
				agree,
				valued_series.SeriesFirstTerm.Read(L).At(
					v,
					terms,
					arg.TermAs[Fun[Nat, Complex]]("adic_exponential(adic_field(K, P), x)"),
					arg.MemberOf[on.Any](a, aIn))))
		termsIn := arg.Have(
			"every τ(i) lies in the completion",
			"∀i:num. «term»(i) ∈ adic_field(K, P).carrier",
			Derive(func(b *Argument) {
				i := b.FixAs[Nat]("i")
				b.Show(
					"it is 0 or a term of the exponential series",
					By(L, agree.At(i), expIn.At(i), comm_ring.ZeroIn.Read(fieldRing)))
			}))
		start := arg.Have(
			"τ(0) = 0",
			"«term»(0) = adic_field(K, P).zero",
			By(agree.At(arg.TermAs[Nat]("0"))))
		termOrders := arg.Have(
			"each τ(i) is zero or has (p − 1)·v at least (p − 1)·i·n − e(i − 1)",
			"∀i:num. "+
				"    «term»(i) = adic_field(K, P).zero ∨ "+
				"    &(nf_below(K, P) - 1) * &i * &n ≤ "+
				"    &(nf_below(K, P) - 1) * adic_order(K, P, «term»(i)) + &nf_e(K, P) * (&i - &1)",
			Derive(func(b *Argument) {
				i := b.FixAs[Nat]("i")
				b.Show(
					"p divides i! fewer than i/(p − 1) times",
					By(host, below[0], xIn, agree.At(i), ExponentialTermOrder.At(K, P, n, i, x)))
			}))
		coefficientsIn := arg.Have(
			"the coefficients (−1)ᵏ⁺¹/k lie in the completion",
			"∀k:num. rational_map(adic_field(K, P), series_log_tail(k)) ∈ adic_field(K, P).carrier",
			Derive(func(b *Argument) {
				k := b.FixAs[Nat]("k")
				b.Show(
					"images of rationals",
					By(
						charZero,
						formal_composition.SeriesTailsRational.At(k),
						rational_image.RationalMapIn.Read(L).At(b.TermAs[Real]("series_log_tail(k)"))))
			}))
		coefficientOrders := arg.Have(
			"each coefficient is zero or has (p − 1)·v at least −e(k − 1)",
			"∀k:num. "+
				"    rational_map(adic_field(K, P), series_log_tail(k)) = adic_field(K, P).zero ∨ "+
				"    &0 ≤ "+
				"    &(nf_below(K, P) - 1) * "+
				"    adic_order(K, P, rational_map(adic_field(K, P), series_log_tail(k))) + "+
				"    &nf_e(K, P) * (&k - &1)",
			Derive(func(b *Argument) {
				k := b.FixAs[Nat]("k")
				b.Show(
					"p divides k fewer than k/(p − 1) times",
					By(host, below[0], LogarithmCoefficientOrder.At(K, P, k)))
			}))
		depth := arg.Have(
			"e < (p − 1)·n",
			"nf_e(K, P) < (nf_below(K, P) - 1) * n",
			ByArith(deep, AdicDeepDef.At(K, P, n)))
		substitution := arg.Conjuncts(
			GroupPremises(
				order,
				termsIn,
				start,
				termOrders,
				coefficientsIn,
				coefficientOrders,
				depth,
				SubstitutionOrders.Read(L).At(
					v,
					terms,
					arg.TermAs[Fun[Nat, Complex]]("λk:num. rational_map(adic_field(K, P), series_log_tail(k))"),
					q,
					n,
					e)),
			"every τ(i) has order at least 0",
			"the entries tend to zero uniformly in the row")
		powersIn := arg.Have(
			"the coefficients of the convolution powers of τ lie in the completion",
			"∀k m:num. «pow»(k, m) ∈ adic_field(K, P).carrier",
			Derive(func(b *Argument) {
				k := b.FixAs[Nat]("k")
				m := b.FixAs[Nat]("m")
				b.Show(
					"as the orders of τ bound them",
					By(
						order,
						termsIn,
						start,
						termOrders,
						valued_series.ConvolutionPowerOrder.Read(L).At(v, terms, q, n, e, k, m)))
			}))
		w := arg.TermAs[Complex]("adic_field(K, P).sub(a, adic_field(K, P).one)")
		wIn := arg.Have(
			"a − 1 lies in the completion",
			"adic_field(K, P).sub(a, adic_field(K, P).one) ∈ adic_field(K, P).carrier",
			By(
				aIn,
				comm_ring.OneIn.Read(fieldRing),
				comm_ring.SubIn.Read(fieldRing).AsFact().At(a, arg.TermAs[Complex]("adic_field(K, P).one"))))
		restore := arg.Have(
			"1 + (a − 1) = a",
			"adic_field(K, P).add(adic_field(K, P).one, adic_field(K, P).sub(a, adic_field(K, P).one)) = a",
			ByArith(L, aIn, comm_ring.OneIn.Read(fieldRing)))
		wm := arg.MemberOf[on.Any](w, wIn)
		rows := arg.Have(
			"the k-th row sums to the k-th term of the logarithm series at a",
			"∀k:num. "+
				"    adic_series(adic_field(K, P), "+
				"        adic_order(K, P), "+
				"        «entry»(k), "+
				"        adic_logarithm(adic_field(K, P), a, k))",
			Derive(func(b *Argument) {
				k := b.FixAs[Nat]("k")
				power := b.TermAs[Complex](
					"monoid_pow(adic_field(K, P).mul, " +
						"    adic_field(K, P).one, " +
						"    adic_field(K, P).sub(a, adic_field(K, P).one), " +
						"    k)")
				coefficient := b.TermAs[Complex]("rational_map(adic_field(K, P), series_log_tail(k))")
				powers := b.Have(
					"the k-th convolution power of τ sums to (a − 1)ᵏ",
					"adic_series(adic_field(K, P), "+
						"    adic_order(K, P), "+
						"    «pow»(k), "+
						"    monoid_pow(adic_field(K, P).mul, "+
						"        adic_field(K, P).one, "+
						"        adic_field(K, P).sub(a, adic_field(K, P).one), "+
						"        k))",
					By(order, start, substitution[0], tail, valued_series.CauchyPower.Read(L).At(v, terms, w, k)))
				logTerm := b.Have(
					"the k-th term of the logarithm at 1 + (a − 1) is the image of (−1)ᵏ⁺¹/k times (a − 1)ᵏ",
					"adic_logarithm(adic_field(K, P), a, k) = "+
						"adic_field(K, P).mul(rational_map(adic_field(K, P), series_log_tail(k)), "+
						"    monoid_pow(adic_field(K, P).mul, "+
						"        adic_field(K, P).one, "+
						"        adic_field(K, P).sub(a, adic_field(K, P).one), "+
						"        k))",
					By(charZero, restore, valued_series.LogarithmTermRational.Read(L).At(wm, k)))
				b.Show(
					"scaling the power by the coefficient",
					By(
						order,
						powersIn.At(k),
						powers,
						logTerm,
						valued_series.SeriesScale.Read(L).At(
							v,
							b.TermAs[Fun[Nat, Complex]]("«pow»(k)"),
							power,
							b.MemberOf[on.Any](coefficient, coefficientsIn.At(k)))))
			}))
		entriesIn := arg.Have(
			"every entry lies in the completion",
			"∀k m:num. «entry»(k, m) ∈ adic_field(K, P).carrier",
			Derive(func(b *Argument) {
				k := b.FixAs[Nat]("k")
				m := b.FixAs[Nat]("m")
				b.Show(
					"a product of elements of the completion",
					By(
						coefficientsIn.At(k),
						powersIn.At(k, m),
						comm_ring.MulIn.Read(fieldRing).AsFact().At(
							b.TermAs[Complex]("rational_map(adic_field(K, P), series_log_tail(k))"),
							b.TermAs[Complex]("«pow»(k, m)"))))
			}))
		tails := arg.Conjuncts(
			arg.Have(
				"the coefficients of exp(X) − 1 and log(1 + X) are rational, and exp(X) − 1 has no constant term",
				"(∀i:num. rational(series_exp_tail(i))) ∧ "+
					"(∀i:num. rational(series_log_tail(i))) ∧ "+
					"series_exp_tail(0) = &0",
				By(
					formal_composition.SeriesTailsRational,
					formal_composition.SeriesExpTailDef.At(arg.TermAs[Nat]("0")))),
			"the coefficients of exp(X) − 1 are rational",
			"those of log(1 + X) are rational",
			"exp(X) − 1 has no constant term")
		triangular := arg.Have(
			"below the diagonal the entries vanish",
			"∀k m:num. m < k ⇒ «entry»(k, m) = adic_field(K, P).zero",
			Derive(func(b *Argument) {
				k := b.FixAs[Nat]("k")
				m := b.FixAs[Nat]("m")
				low := b.Assume()
				b.Show(
					"the k-th power of τ vanishes below degree k",
					ByArith(
						L,
						charZero,
						tails[0],
						tails[2],
						low,
						coefficientsIn.At(k),
						formal_composition.RationalPowerLowTerms.Read(L).At(expTail, xm, k, m)))
			}))
		columns := arg.Have(
			"the column of degree m is x at m = 1 and 0 elsewhere",
			"∀m:num. "+
				"    field_partial_sum(adic_field(K, P), λk:num. «entry»(k, m), m) = "+
				"    COND(m = 1, x, adic_field(K, P).zero)",
			Derive(func(b *Argument) {
				m := b.FixAs[Nat]("m")
				xPower := ring.PowIn.Read(comm_ring.RingOn.Read(fieldRing)).AsFact().At(x, m)
				lagrange := b.Have(
					"it is the image of the Lagrange term of log(1 + X) at exp(X) − 1, times xᵐ",
					"field_partial_sum(adic_field(K, P), λk:num. «entry»(k, m), m) = "+
						"adic_field(K, P).mul( "+
						"    rational_map(adic_field(K, P), formal_lagrange_term(series_log_tail, series_exp_tail, m)), "+
						"    monoid_pow(adic_field(K, P).mul, adic_field(K, P).one, x, m))",
					Simp(Fwd(field.FieldPartialSumDef)),
					By(
						charZero,
						tails[1],
						tails[0],
						tails[2],
						formal_composition.RationalLagrangeColumn.Read(L).At(logTail, expTail, xm, m)))
				b.Do(lagrange.Rw(), Simp(Fwd(formal_composition.LogOfExpCoefficients)))
				b.Cases(b.TermAs[Bool]("m = 1"))
				b.When(
					"at degree 1 the term is 1",
					func(c *Argument, one Fact) {
						c.Show(
							"so the column is x",
							ByArith(L, charZero, xCarrier, one, rational_image.RationalMapZeroOne.Read(L), xPower))
					})
				b.Otherwise(
					"elsewhere it is 0",
					func(c *Argument, other Fact) {
						c.Show(
							"so the column is 0",
							ByArith(L, charZero, xCarrier, other, rational_image.RationalMapZeroOne.Read(L), xPower))
					})
			}))
		columnSeries := arg.Have(
			"so the columns sum to x",
			"adic_series(adic_field(K, P), "+
				"    adic_order(K, P), "+
				"    λm:num. field_partial_sum(adic_field(K, P), λk:num. «entry»(k, m), m), "+
				"    x)",
			By(columns, valued_series.SingleTermSeries.Read(L).At(v, xm, arg.TermAs[Nat]("1"))))
		arg.Show(
			"summed by rows the double series is the logarithm series at a, and it has the sum of its columns",
			By(
				order,
				entriesIn,
				triangular,
				substitution[1],
				rows,
				columnSeries,
				valued_series.TriangularSeriesByRows.Read(L).At(
					v,
					arg.TermAs[Fun2[Nat, Nat, Complex]]("«entry»"),
					arg.TermAs[Fun[Nat, Complex]]("adic_logarithm(adic_field(K, P), a)"),
					x)))
	}),
})}

// AdicExponentialOfLogarithm — at a principal unit a of depth n, for a deep
// n, when the logarithm series at a sums to z, the exponential series at z
// sums to a. Here a − 1 lies in the n-th ideal, and the k-th term λ(k) of the
// logarithm is the image of (−1)ᵏ⁺¹/k times (a − 1)ᵏ. The k-th convolution
// power of λ sums to zᵏ, and scaled by the image of 1/k! it is a row of a
// triangular double series whose entries tend to zero uniformly; its column
// of degree m is the image of the Lagrange term of the exponential at the
// logarithm, 1 at m = 1 and 0 elsewhere, times (a − 1)ᵐ. So the terms zᵏ/k!
// past the first sum to a − 1, and with the first term 1 the exponential
// series at z sums to a.
var AdicExponentialOfLogarithm = adicExponentialOfLogarithmThm{family.Add(registry.ProofEntry{
	Name: "AdicExponentialOfLogarithm",
	Key:  "prop_8e58720347bef138",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(complex). ∀P:set(complex). ∀n:num. ∀a z:complex.",
		Hypotheses: []string{
			"nf_host(K)",
			"adic_deep(K, P, n)",
			"a ∈ adic_principal(K, P, n)",
			"adic_series(adic_field(K, P), adic_order(K, P), adic_logarithm(adic_field(K, P), a), z)",
		},
		Conclusion: "adic_series(adic_field(K, P), " +
			"    adic_order(K, P), " +
			"    adic_exponential(adic_field(K, P), z), " +
			"    a)",
		Abbrev: Abbrev{
			{Name: "term", Text: "λi:num. " +
				"    adic_field(K, P).mul(rational_map(adic_field(K, P), series_log_tail(i)), " +
				"        monoid_pow(adic_field(K, P).mul, " +
				"            adic_field(K, P).one, " +
				"            adic_field(K, P).sub(a, adic_field(K, P).one), " +
				"            i))"},
			{Name: "pow", Text: "λk:num. λm:num. " +
				"    polynomial_pow(adic_field(K, P).add, " +
				"        adic_field(K, P).zero, " +
				"        adic_field(K, P).mul, " +
				"        adic_field(K, P).one, " +
				"        «term», " +
				"        k, " +
				"        m)"},
			{Name: "entry", Text: "λk:num. λm:num. " +
				"    adic_field(K, P).mul(rational_map(adic_field(K, P), series_exp_tail(k)), «pow»(k, m))"},
			{Name: "row", Text: "λk:num. " +
				"    adic_field(K, P).mul(rational_map(adic_field(K, P), series_exp_tail(k)), " +
				"        monoid_pow(adic_field(K, P).mul, adic_field(K, P).one, z, k))"},
		},
	}, func(
		arg *Argument,
		K *Expr[FieldOps[Complex]],
		P *Expr[Set[Complex]],
		n *Expr[Nat],
		a, z *Expr[Complex],
		host, deep, unit, series Fact,
	) {
		below := arg.Conjuncts(
			GroupPremises(host, deep, DeepPrimeBelow.At(K, P, n)),
			"P is a nonzero prime",
			"p is prime",
			"p − 1 is positive")
		w, shifted := arg.UnpackAs[Complex](
			arg.Simplified(unit, Fwd(AdicPrincipalDef), Fwd(set_basic.InImage)),
			"w")
		pieces := arg.Conjuncts(
			shifted,
			"a = 1 + w",
			"w lies in the n-th ideal")
		model := arg.Have(
			"the chosen completion is an adic model of K at P",
			"adic_model(K, P, adic_field(K, P), adic_order(K, P), adic_map(K, P))",
			By(host, below[0], local_fields.AdicModelChosen.At(K, P)))
		completion := arg.Conjuncts(
			arg.Unfolded(model, local_fields.AdicModelDef),
			"the completion is a field",
			"its order is a valuation",
			"K embeds into it by a ring homomorphism",
			"the embedding carries the order at P",
			"K is dense in it",
			"it is complete")
		L, order := completion[0], completion[1]
		fieldRing := field.RingOn.Read(L)
		v := arg.TermAs[Fun[Complex, Int]]("adic_order(K, P)")
		q := arg.TermAs[Nat]("nf_below(K, P) - 1")
		e := arg.TermAs[Nat]("nf_e(K, P)")
		terms := arg.TermAs[Fun[Nat, Complex]]("«term»")
		logTail := arg.TermAs[Fun[Nat, Real]]("series_log_tail")
		expTail := arg.TermAs[Fun[Nat, Real]]("series_exp_tail")
		one := arg.TermAs[Complex]("adic_field(K, P).one")
		charZero := arg.Have(
			"the completion has characteristic zero",
			"characteristic_zero(field_ring(adic_field(K, P)))",
			By(host, below[0], AdicCharacteristicZero.At(K, P)))
		wCarrier := arg.Have(
			"w lies in the completion",
			"w ∈ adic_field(K, P).carrier",
			BySets(pieces[1], local_fields.AdicIdealDef, field_completion.AdicBallDef))
		aIn := arg.Have(
			"so does a = 1 + w",
			"a ∈ adic_field(K, P).carrier",
			By(
				Normalized,
				pieces[0],
				wCarrier,
				comm_ring.OneIn.Read(fieldRing),
				comm_ring.AddIn.Read(fieldRing).AsFact().At(one, w)))
		shift := arg.Have(
			"a − 1 = w",
			"adic_field(K, P).sub(a, adic_field(K, P).one) = w",
			ByArith(L, pieces[0], wCarrier, comm_ring.OneIn.Read(fieldRing)))
		wIdeal := arg.Have(
			"so a − 1 lies in the n-th ideal",
			"adic_field(K, P).sub(a, adic_field(K, P).one) ∈ adic_ideal(K, P, n)",
			By(Normalized, shift, pieces[1]))
		wIn := arg.Have(
			"a − 1 lies in the completion",
			"adic_field(K, P).sub(a, adic_field(K, P).one) ∈ adic_field(K, P).carrier",
			By(aIn, comm_ring.OneIn.Read(fieldRing), comm_ring.SubIn.Read(fieldRing).AsFact().At(a, one)))
		restore := arg.Have(
			"1 + (a − 1) = a",
			"adic_field(K, P).add(adic_field(K, P).one, adic_field(K, P).sub(a, adic_field(K, P).one)) = a",
			ByArith(L, aIn, comm_ring.OneIn.Read(fieldRing)))
		zIn := arg.Have(
			"z lies in the completion",
			"z ∈ adic_field(K, P).carrier",
			By(series, valued_series.AdicSeriesDef, field_completion.AdicConvergesDef))
		u := arg.TermAs[Complex]("adic_field(K, P).sub(a, adic_field(K, P).one)")
		um := arg.MemberOf[on.Any](u, wIn)
		agree := arg.Have(
			"the k-th term of the logarithm at a = 1 + (a − 1) is the image of (−1)ᵏ⁺¹/k times (a − 1)ᵏ",
			"∀i:num. «term»(i) = adic_logarithm(adic_field(K, P), a, i)",
			Derive(func(b *Argument) {
				i := b.FixAs[Nat]("i")
				b.Show(
					"in characteristic zero",
					By(charZero, restore, valued_series.LogarithmTermRational.Read(L).At(um, i)))
			}))
		tail := arg.Have(
			"so the terms λ sum to z",
			"adic_series(adic_field(K, P), adic_order(K, P), «term», z)",
			By(series, agree))
		tails := arg.Conjuncts(
			arg.Have(
				"the coefficients of exp(X) − 1 and log(1 + X) are rational, and log(1 + X) has no constant term",
				"(∀i:num. rational(series_exp_tail(i))) ∧ "+
					"(∀i:num. rational(series_log_tail(i))) ∧ "+
					"series_log_tail(0) = &0",
				By(
					formal_composition.SeriesTailsRational,
					formal_composition.SeriesLogTailDef.At(arg.TermAs[Nat]("0")))),
			"the coefficients of exp(X) − 1 are rational",
			"those of log(1 + X) are rational",
			"log(1 + X) has no constant term")
		termsIn := arg.Have(
			"every λ(i) lies in the completion",
			"∀i:num. «term»(i) ∈ adic_field(K, P).carrier",
			Derive(func(b *Argument) {
				i := b.FixAs[Nat]("i")
				b.Show(
					"a product of elements of the completion",
					By(
						charZero,
						wIn,
						tails[1].At(i),
						rational_image.RationalMapIn.Read(L).At(b.TermAs[Real]("series_log_tail(i)")),
						ring.PowIn.Read(comm_ring.RingOn.Read(fieldRing)).AsFact().At(u, i),
						comm_ring.MulIn.Read(fieldRing).AsFact().At(
							b.TermAs[Complex]("rational_map(adic_field(K, P), series_log_tail(i))"),
							b.TermAs[Complex](
								"monoid_pow(adic_field(K, P).mul, "+
									"    adic_field(K, P).one, "+
									"    adic_field(K, P).sub(a, adic_field(K, P).one), "+
									"    i)"))))
			}))
		start := arg.Have(
			"λ(0) is the term of the logarithm at 0, which is 0",
			"«term»(0) = adic_field(K, P).zero",
			By(
				agree.At(arg.TermAs[Nat]("0")),
				valued_series.AdicLogarithmDef.At(
					arg.TermAs[FieldOps[Complex]]("adic_field(K, P)"), a, arg.TermAs[Nat]("0"))))
		termOrders := arg.Have(
			"each λ(i) is zero or has (p − 1)·v at least (p − 1)·i·n − e(i − 1)",
			"∀i:num. "+
				"    «term»(i) = adic_field(K, P).zero ∨ "+
				"    &(nf_below(K, P) - 1) * &i * &n ≤ "+
				"    &(nf_below(K, P) - 1) * adic_order(K, P, «term»(i)) + &nf_e(K, P) * (&i - &1)",
			Derive(func(b *Argument) {
				i := b.FixAs[Nat]("i")
				b.Show(
					"p divides i fewer than i/(p − 1) times",
					By(host, below[0], wIdeal, restore, agree.At(i), LogarithmTermOrder.At(K, P, n, i, u)))
			}))
		coefficientsIn := arg.Have(
			"the coefficients 1/k! lie in the completion",
			"∀k:num. rational_map(adic_field(K, P), series_exp_tail(k)) ∈ adic_field(K, P).carrier",
			Derive(func(b *Argument) {
				k := b.FixAs[Nat]("k")
				b.Show(
					"images of rationals",
					By(
						charZero,
						tails[0].At(k),
						rational_image.RationalMapIn.Read(L).At(b.TermAs[Real]("series_exp_tail(k)"))))
			}))
		coefficientOrders := arg.Have(
			"each coefficient is zero or has (p − 1)·v at least −e(k − 1)",
			"∀k:num. "+
				"    rational_map(adic_field(K, P), series_exp_tail(k)) = adic_field(K, P).zero ∨ "+
				"    &0 ≤ "+
				"    &(nf_below(K, P) - 1) * "+
				"    adic_order(K, P, rational_map(adic_field(K, P), series_exp_tail(k))) + "+
				"    &nf_e(K, P) * (&k - &1)",
			Derive(func(b *Argument) {
				k := b.FixAs[Nat]("k")
				b.Show(
					"p divides k! fewer than k/(p − 1) times",
					By(host, below[0], ExponentialCoefficientOrder.At(K, P, k)))
			}))
		depth := arg.Have(
			"e < (p − 1)·n",
			"nf_e(K, P) < (nf_below(K, P) - 1) * n",
			ByArith(deep, AdicDeepDef.At(K, P, n)))
		substitution := arg.Conjuncts(
			GroupPremises(
				order,
				termsIn,
				start,
				termOrders,
				coefficientsIn,
				coefficientOrders,
				depth,
				SubstitutionOrders.Read(L).At(
					v,
					terms,
					arg.TermAs[Fun[Nat, Complex]]("λk:num. rational_map(adic_field(K, P), series_exp_tail(k))"),
					q,
					n,
					e)),
			"every λ(i) has order at least 0",
			"the entries tend to zero uniformly in the row")
		powersIn := arg.Have(
			"the coefficients of the convolution powers of λ lie in the completion",
			"∀k m:num. «pow»(k, m) ∈ adic_field(K, P).carrier",
			Derive(func(b *Argument) {
				k := b.FixAs[Nat]("k")
				m := b.FixAs[Nat]("m")
				b.Show(
					"as the orders of λ bound them",
					By(
						order,
						termsIn,
						start,
						termOrders,
						valued_series.ConvolutionPowerOrder.Read(L).At(v, terms, q, n, e, k, m)))
			}))
		rows := arg.Have(
			"the k-th row sums to the image of 1/k! times zᵏ",
			"∀k:num. adic_series(adic_field(K, P), adic_order(K, P), «entry»(k), «row»(k))",
			Derive(func(b *Argument) {
				k := b.FixAs[Nat]("k")
				powers := b.Have(
					"the k-th convolution power of λ sums to zᵏ",
					"adic_series(adic_field(K, P), "+
						"    adic_order(K, P), "+
						"    «pow»(k), "+
						"    monoid_pow(adic_field(K, P).mul, adic_field(K, P).one, z, k))",
					By(order, start, substitution[0], tail, valued_series.CauchyPower.Read(L).At(v, terms, z, k)))
				b.Show(
					"scaling it by the coefficient",
					By(
						order,
						powersIn.At(k),
						powers,
						valued_series.SeriesScale.Read(L).At(
							v,
							b.TermAs[Fun[Nat, Complex]]("«pow»(k)"),
							b.TermAs[Complex]("monoid_pow(adic_field(K, P).mul, adic_field(K, P).one, z, k)"),
							b.MemberOf[on.Any](
								b.TermAs[Complex]("rational_map(adic_field(K, P), series_exp_tail(k))"),
								coefficientsIn.At(k)))))
			}))
		entriesIn := arg.Have(
			"every entry lies in the completion",
			"∀k m:num. «entry»(k, m) ∈ adic_field(K, P).carrier",
			Derive(func(b *Argument) {
				k := b.FixAs[Nat]("k")
				m := b.FixAs[Nat]("m")
				b.Show(
					"a product of elements of the completion",
					By(
						coefficientsIn.At(k),
						powersIn.At(k, m),
						comm_ring.MulIn.Read(fieldRing).AsFact().At(
							b.TermAs[Complex]("rational_map(adic_field(K, P), series_exp_tail(k))"),
							b.TermAs[Complex]("«pow»(k, m)"))))
			}))
		triangular := arg.Have(
			"below the diagonal the entries vanish",
			"∀k m:num. m < k ⇒ «entry»(k, m) = adic_field(K, P).zero",
			Derive(func(b *Argument) {
				k := b.FixAs[Nat]("k")
				m := b.FixAs[Nat]("m")
				low := b.Assume()
				b.Show(
					"the k-th power of λ vanishes below degree k",
					ByArith(
						L,
						charZero,
						tails[1],
						tails[2],
						low,
						coefficientsIn.At(k),
						formal_composition.RationalPowerLowTerms.Read(L).At(logTail, um, k, m)))
			}))
		columns := arg.Have(
			"the column of degree m is a − 1 at m = 1 and 0 elsewhere",
			"∀m:num. "+
				"    field_partial_sum(adic_field(K, P), λk:num. «entry»(k, m), m) = "+
				"    COND(m = 1, adic_field(K, P).sub(a, adic_field(K, P).one), adic_field(K, P).zero)",
			Derive(func(b *Argument) {
				m := b.FixAs[Nat]("m")
				power := ring.PowIn.Read(comm_ring.RingOn.Read(fieldRing)).AsFact().At(u, m)
				lagrange := b.Have(
					"it is the image of the Lagrange term of exp(X) − 1 at log(1 + X), times (a − 1)ᵐ",
					"field_partial_sum(adic_field(K, P), λk:num. «entry»(k, m), m) = "+
						"adic_field(K, P).mul( "+
						"    rational_map(adic_field(K, P), formal_lagrange_term(series_exp_tail, series_log_tail, m)), "+
						"    monoid_pow(adic_field(K, P).mul, "+
						"        adic_field(K, P).one, "+
						"        adic_field(K, P).sub(a, adic_field(K, P).one), "+
						"        m))",
					Simp(Fwd(field.FieldPartialSumDef)),
					By(
						charZero,
						tails[0],
						tails[1],
						tails[2],
						formal_composition.RationalLagrangeColumn.Read(L).At(expTail, logTail, um, m)))
				b.Do(lagrange.Rw(), Simp(Fwd(formal_composition.ExpOfLogCoefficients)))
				b.Cases(b.TermAs[Bool]("m = 1"))
				b.When(
					"at degree 1 the term is 1",
					func(c *Argument, atOne Fact) {
						c.Show(
							"so the column is a − 1",
							ByArith(L, charZero, aIn, wIn, atOne, rational_image.RationalMapZeroOne.Read(L), power))
					})
				b.Otherwise(
					"elsewhere it is 0",
					func(c *Argument, other Fact) {
						c.Show(
							"so the column is 0",
							ByArith(L, charZero, aIn, wIn, other, rational_image.RationalMapZeroOne.Read(L), power))
					})
			}))
		columnSeries := arg.Have(
			"so the columns sum to a − 1",
			"adic_series(adic_field(K, P), "+
				"    adic_order(K, P), "+
				"    λm:num. field_partial_sum(adic_field(K, P), λk:num. «entry»(k, m), m), "+
				"    adic_field(K, P).sub(a, adic_field(K, P).one))",
			By(columns, valued_series.SingleTermSeries.Read(L).At(v, um, arg.TermAs[Nat]("1"))))
		byRows := arg.Have(
			"summed by rows the double series has the sum of its columns",
			"adic_series(adic_field(K, P), "+
				"    adic_order(K, P), "+
				"    «row», "+
				"    adic_field(K, P).sub(a, adic_field(K, P).one))",
			By(
				order,
				entriesIn,
				triangular,
				substitution[1],
				rows,
				columnSeries,
				valued_series.TriangularSeriesByRows.Read(L).At(
					v,
					arg.TermAs[Fun2[Nat, Nat, Complex]]("«entry»"),
					arg.TermAs[Fun[Nat, Complex]]("«row»"),
					u)))
		expIn := arg.Have(
			"every term of the exponential series at z lies in the completion",
			"∀i:num. adic_exponential(adic_field(K, P), z, i) ∈ adic_field(K, P).carrier",
			Derive(func(b *Argument) {
				i := b.FixAs[Nat]("i")
				b.Do(Simp(Fwd(valued_series.AdicExponentialDef)))
				b.Show(
					"a quotient of elements of the field",
					By(
						L,
						field.DivIn.Read(L),
						ring.PowIn.Read(comm_ring.RingOn.Read(fieldRing)).AsFact().At(z, i),
						zIn,
						characteristic_zero.IntegerMapInCarrier.Read(fieldRing).At(b.TermAs[Int]("&factorial(i)"))))
			}))
		zm := arg.MemberOf[on.Any](z, zIn)
		agreeRow := arg.Have(
			"the rows are the terms of the exponential series at z past 0, and 0 at 0",
			"∀i:num. «row»(i) = COND(i = 0, adic_field(K, P).zero, adic_exponential(adic_field(K, P), z, i))",
			Derive(func(b *Argument) {
				i := b.FixAs[Nat]("i")
				b.Show(
					"in characteristic zero",
					By(charZero, valued_series.ExponentialTermRational.Read(L).At(zm, i)))
			}))
		oneInt := arg.Have(
			"the integer 1 is the one of the completion",
			"integer_map(field_ring(adic_field(K, P)), int_of_num(1)) = adic_field(K, P).one",
			By(characteristic_zero.IntegerMapHom.Read(fieldRing), field.FieldRingDef))
		first := arg.Have(
			"the first term is z⁰/0! = 1",
			"adic_exponential(adic_field(K, P), z, 0) = adic_field(K, P).one",
			Simp(Fwd(valued_series.AdicExponentialDef), Fwd(nat_arith.Factorial)),
			oneInt.Rw(),
			ByArith(L, zIn, field.InvOneOn.Read(L)))
		arg.Show(
			"so the exponential series at z sums to 1 + (a − 1) = a",
			By(
				byRows,
				first,
				expIn,
				agreeRow,
				valued_series.SeriesFirstTerm.Read(L).At(
					v,
					arg.TermAs[Fun[Nat, Complex]]("«row»"),
					arg.TermAs[Fun[Nat, Complex]]("adic_exponential(adic_field(K, P), z)"),
					arg.MemberOf[on.Any](a, aIn))))
	}),
})}
