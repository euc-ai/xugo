// deep_series.go — the exponential and logarithm series on a deep ideal
// converge: their terms of degree j + 1 lie ⌊j/(p − 1)⌋ deeper than the
// ideal, so they tend to zero.

package local_norm_index

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field_completion"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/local_fields"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_places/number_field_places"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/valued_series"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/characteristic_zero"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_pow"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_div_mod"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_multiplicity"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// DeepPrimeBelow — a depth n deep at P is taken at a nonzero prime P over a
// rational prime p ≥ 2: deepness says e < n(p − 1), which forces p − 1 > 0.
var DeepPrimeBelow = deepPrimeBelowThm{family.Add(registry.ProofEntry{
	Name: "DeepPrimeBelow",
	Key:  "prop_5fac6778afde987d",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(complex). ∀P:set(complex). ∀n:num.",
		Hypotheses: []string{
			"nf_host(K)",
			"adic_deep(K, P, n)",
		},
		Conclusion: "nf_prime(K, P) ∧ nat_prime(nf_below(K, P)) ∧ 0 < nf_below(K, P) - 1",
	}, func(
		a *Argument,
		K *Expr[FieldOps[Complex]],
		P *Expr[Set[Complex]],
		n *Expr[Nat],
		host, deepAtP Fact,
	) {
		deep := a.Conjuncts(
			a.Unfolded(deepAtP, AdicDeepDef),
			"P is a nonzero prime",
			"e < n(p − 1)")
		b, basis := a.ObtainAs[Fun[Nat, Complex]](
			"K has an integral basis b",
			"∃b:(num → complex). integral_basis(field_ring(K), nf_degree(K), b)",
			By(host, number_field_places.HostIntegralBasis.At(K)))
		below := a.Have(
			"P lies over the rational prime p",
			"nat_prime(nf_below(K, P))",
			By(host, deep[0], basis, number_field_places.Places.At(K, b)))
		a.Show(
			"and p − 1 is positive, as e < n(p − 1)",
			ByArith(deep[0], below, deep[1]))
	}),
})}

// DeepSeriesConverges — in the completion of K at P, a series whose term of
// degree j + 1 lies in the ideal of depth n + ⌊j/q⌋ converges, to a sum
// within the n-th ideal of its first term. Every term after the first lies in
// the n-th ideal, and past degree rq every term lies in the r-th.
var DeepSeriesConverges = deepSeriesConvergesThm{family.Add(registry.ProofEntry{
	Name: "DeepSeriesConverges",
	Key:  "prop_a0f73ec691e8ce67",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(complex). ∀P:set(complex). ∀n q:num. ∀t:(num → complex).",
		Hypotheses: []string{
			"nf_host(K)",
			"nf_prime(K, P)",
			"0 < q",
			"∀i:num. t(i) ∈ adic_field(K, P).carrier",
			"∀j:num. t(j + 1) ∈ adic_ideal(K, P, n + div(j, q))",
		},
		Conclusion: "∃y:complex. " +
			"    adic_series(adic_field(K, P), adic_order(K, P), t, y) ∧ " +
			"    adic_field(K, P).sub(y, t(0)) ∈ adic_ideal(K, P, n)",
	}, func(
		a *Argument,
		K *Expr[FieldOps[Complex]],
		P *Expr[Set[Complex]],
		n, q *Expr[Nat],
		t *Arrow[Nat, Complex],
		h Fact,
	) {
		parts := a.Conjuncts(
			h,
			"K is a host number field",
			"P is a nonzero prime",
			"q is positive",
			"every term lies in the completion",
			"the term of degree j + 1 lies at depth n + ⌊j/q⌋")
		deepTerms := a.Simplified(parts[4], Fwd(local_fields.AdicIdealDef))
		field_ := a.TermAs[FieldOps[Complex]]("adic_field(K, P)")
		order := a.TermAs[Fun[Complex, Int]]("adic_order(K, P)")
		reach := a.Have(
			"for each r, every term of degree past rq lies in the r-th ideal",
			"∀r i:num. r * q < i ⇒ t(i) ∈ adic_ideal(K, P, r)",
			Derive(func(b *Argument) {
				r := b.FixAs[Nat]("r")
				b.FixAs[Nat]("i")
				late := b.Assume()
				back := b.Have(
					"i is the degree (i − 1) + 1",
					"i - 1 + 1 = i",
					ByArith(late))
				floor := b.Have(
					"r ≤ ⌊(i − 1)/q⌋, as rq ≤ i − 1",
					"r ≤ n + div(i - 1, q)",
					ByArith(late, parts[2], nat_div_mod.LessEqRightDivEq.At(q, b.TermAs[Nat]("i - 1"), r)))
				b.Show(
					"the term of degree i lies at depth n + ⌊(i − 1)/q⌋ ≥ r",
					By(
						back,
						floor,
						local_fields.AdicIdealDef,
						deepTerms.At(b.TermAs[Nat]("i - 1")),
						field_completion.AdicBallMono.At(
							field_,
							order,
							r,
							b.TermAs[Nat]("n + div(i - 1, q)"),
							b.TermAs[Complex]("t(i)"))))
			}))
		after := a.Have(
			"every term after the first lies in the n-th ideal",
			"∀i:num. 0 < i ⇒ t(i) ∈ adic_ideal(K, P, n)",
			Derive(func(b *Argument) {
				b.FixAs[Nat]("i")
				positive := b.Assume()
				back := b.Have(
					"i is the degree (i − 1) + 1",
					"i - 1 + 1 = i",
					ByArith(positive))
				b.Do(Simp(Fwd(local_fields.AdicIdealDef)))
				b.Show(
					"which lies at depth n + ⌊(i − 1)/q⌋ ≥ n",
					ByArith(
						back,
						deepTerms.At(b.TermAs[Nat]("i - 1")),
						field_completion.AdicBallMono.At(
							field_,
							order,
							n,
							b.TermAs[Nat]("n + div(i - 1, q)"),
							b.TermAs[Complex]("t(i)"))))
			}))
		null := a.Have(
			"so the terms tend to zero",
			"∀r:num. ∃N:num. ∀i:num. N < i ⇒ t(i) ∈ adic_ideal(K, P, r)",
			Derive(func(b *Argument) {
				r := b.FixAs[Nat]("r")
				b.Take(b.TermAs[Nat]("r * q"))
				b.Show(
					"past rq",
					By(reach.At(r)))
			}))
		a.Show(
			"a series whose terms tend to zero converges",
			By(parts[0], parts[1], parts[3], after, null, NullSeriesConverges.At(K, P, n, t)))
	}),
})}

// DeepExponentialTerms — for x in the n-th ideal of a deep n, the term
// x^(j+1)/(j + 1)! of the exponential lies at depth n + ⌊j/(p − 1)⌋: p
// divides (j + 1)! fewer than (j + 1)/(p − 1) times.
var DeepExponentialTerms = deepExponentialTermsThm{family.Add(registry.ProofEntry{
	Name: "DeepExponentialTerms",
	Key:  "prop_ce820b45919ee294",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(complex). ∀P:set(complex). ∀n j:num. ∀x:complex.",
		Hypotheses: []string{
			"nf_host(K)",
			"adic_deep(K, P, n)",
			"x ∈ adic_ideal(K, P, n)",
		},
		Conclusion: "adic_exponential(adic_field(K, P), x, j + 1) ∈ " +
			"adic_ideal(K, P, n + div(j, nf_below(K, P) - 1))",
	}, func(
		a *Argument,
		K *Expr[FieldOps[Complex]],
		P *Expr[Set[Complex]],
		n, j *Expr[Nat],
		x *Expr[Complex],
		host, deep, xIn Fact,
	) {
		below := a.Conjuncts(
			GroupPremises(host, deep, DeepPrimeBelow.At(K, P, n)),
			"P is a nonzero prime",
			"p is prime",
			"p − 1 is positive")
		p := a.TermAs[Nat]("nf_below(K, P)")
		factorial := a.TermAs[Nat]("factorial(j + 1)")
		few := a.Have(
			"p divides (j + 1)! at most j/(p − 1) times",
			"(nf_below(K, P) - 1) * nat_multiplicity(nf_below(K, P), factorial(j + 1)) ≤ j",
			ByArith(below[1], nat_multiplicity.FactorialMultiplicityBound.At(p, a.TermAs[Nat]("j + 1"))))
		positive := a.Have(
			"(j + 1)! is positive",
			"0 < factorial(j + 1)",
			ByArith(nat_arith.FactorialNonzero.At(a.TermAs[Nat]("j + 1"))))
		a.Do(Simp(Fwd(valued_series.AdicExponentialDef)))
		a.Show(
			"the quotient of x^(j+1) by (j + 1)! lies that deep",
			By(host, deep, xIn, few, positive, DeepQuotientOrder.At(K, P, n, j, factorial, x)))
	}),
})}

// DeepExponentialConverges — on the n-th ideal of a deep n the exponential
// series converges, to a principal unit of depth n: its first term is 1 and
// its later terms tend to zero inside the n-th ideal.
var DeepExponentialConverges = deepExponentialConvergesThm{family.Add(registry.ProofEntry{
	Name: "DeepExponentialConverges",
	Key:  "prop_3bb3d2408cf6d8d2",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(complex). ∀P:set(complex). ∀n:num. ∀x:complex.",
		Hypotheses: []string{
			"nf_host(K)",
			"adic_deep(K, P, n)",
			"x ∈ adic_ideal(K, P, n)",
		},
		Conclusion: "∃a:complex. " +
			"    a ∈ adic_principal(K, P, n) ∧ " +
			"    adic_series(adic_field(K, P), adic_order(K, P), adic_exponential(adic_field(K, P), x), a)",
	}, func(
		arg *Argument,
		K *Expr[FieldOps[Complex]],
		P *Expr[Set[Complex]],
		n *Expr[Nat],
		x *Expr[Complex],
		host, deep, xIn Fact,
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
		L := completion[0]
		fieldRing := field.RingOn.Read(L)
		inBall := arg.Have(
			"x lies in the n-th ball",
			"x ∈ adic_ball(adic_field(K, P), adic_order(K, P), n)",
			By(xIn, local_fields.AdicIdealDef))
		xCarrier := arg.Conjuncts(
			arg.Simplified(inBall, Fwd(field_completion.AdicBallDef)),
			"x lies in the completion",
			"x is zero or of order at least n")[0]
		terms := arg.Have(
			"every term x^i/i! lies in the completion",
			"∀i:num. adic_exponential(adic_field(K, P), x, i) ∈ adic_field(K, P).carrier",
			Derive(func(b *Argument) {
				i := b.FixAs[Nat]("i")
				b.Do(Simp(Fwd(valued_series.AdicExponentialDef)))
				b.Show(
					"a quotient of elements of the field",
					By(
						L,
						field.DivIn.Read(L),
						ring.PowIn.Read(comm_ring.RingOn.Read(fieldRing)).AsFact().At(x, i),
						xCarrier,
						characteristic_zero.IntegerMapInCarrier.Read(fieldRing).At(b.TermAs[Int]("&factorial(i)"))))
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
		deepTerms := arg.Have(
			"the term of degree j + 1 lies at depth n + ⌊j/(p − 1)⌋",
			"∀j:num. "+
				"    adic_exponential(adic_field(K, P), x, j + 1) ∈ "+
				"    adic_ideal(K, P, n + div(j, nf_below(K, P) - 1))",
			Derive(func(b *Argument) {
				j := b.FixAs[Nat]("j")
				b.Show(
					"the factorial is divisible by p few times",
					By(host, deep, xIn, DeepExponentialTerms.At(K, P, n, j, x)))
			}))
		y, sum := arg.ObtainAs[Complex](
			"the series converges to some a within the n-th ideal of 1",
			"∃a:complex. "+
				"    adic_series(adic_field(K, P), adic_order(K, P), adic_exponential(adic_field(K, P), x), a) ∧ "+
				"    adic_field(K, P).sub(a, adic_exponential(adic_field(K, P), x, 0)) ∈ adic_ideal(K, P, n)",
			By(
				host,
				below[0],
				below[2],
				terms,
				deepTerms,
				DeepSeriesConverges.At(K,
					P,
					n,
					arg.TermAs[Nat]("nf_below(K, P) - 1"),
					arg.TermAs[Fun[Nat, Complex]]("adic_exponential(adic_field(K, P), x)"))))
		sums := arg.Conjuncts(
			sum,
			"a is the sum",
			"a less the first term lies in the n-th ideal")
		near := arg.Have(
			"a − 1 lies in the n-th ideal",
			"adic_field(K, P).sub(a, adic_field(K, P).one) ∈ adic_ideal(K, P, n)",
			By(Normalized, sums[1], first))
		aIn := arg.Conjuncts(
			arg.Unfolded(arg.Unfolded(sums[0], valued_series.AdicSeriesDef), field_completion.AdicConvergesDef),
			"a lies in the completion",
			"the partial sums tend to a")[0]
		unit := arg.Have(
			"a is 1 plus an element of the n-th ideal",
			"a ∈ adic_principal(K, P, n)",
			Simp(Fwd(AdicPrincipalDef), Fwd(set_basic.InImage)),
			Derive(func(b *Argument) {
				b.Take(b.TermAs[Complex]("adic_field(K, P).sub(a, adic_field(K, P).one)"))
				sum := b.Have(
					"a = 1 + (a − 1)",
					"a = adic_field(K, P).add(adic_field(K, P).one, adic_field(K, P).sub(a, adic_field(K, P).one))",
					ByArith(L, aIn, comm_ring.OneIn.Read(fieldRing), field.FieldRingDef))
				b.Show(
					"and a − 1 lies in the n-th ideal",
					By(sum, near))
			}))
		arg.Take(y)
		arg.Show(
			"a is a principal unit of depth n, and the sum",
			By(unit, sums[0]))
	}),
})}

// DeepLogarithmTerms — for x in the n-th ideal of a deep n, the term
// ±x^(j+1)/(j + 1) of the logarithm at 1 + x lies at depth n + ⌊j/(p − 1)⌋:
// p divides j + 1 no more often than (j + 1)!, and the sign does not move
// the term out of an ideal.
var DeepLogarithmTerms = deepLogarithmTermsThm{family.Add(registry.ProofEntry{
	Name: "DeepLogarithmTerms",
	Key:  "prop_48b1e0665d9fff9f",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(complex). ∀P:set(complex). ∀n j:num. ∀x:complex.",
		Hypotheses: []string{
			"nf_host(K)",
			"adic_deep(K, P, n)",
			"x ∈ adic_ideal(K, P, n)",
		},
		Conclusion: "adic_logarithm(adic_field(K, P), " +
			"    adic_field(K, P).add(adic_field(K, P).one, x), " +
			"    j + 1) ∈ " +
			"adic_ideal(K, P, n + div(j, nf_below(K, P) - 1))",
		Abbrev: Abbrev{
			{Name: "quotient", Text: "adic_field(K, P).div( " +
				"    monoid_pow(adic_field(K, P).mul, adic_field(K, P).one, x, j + 1), " +
				"    integer_map(field_ring(adic_field(K, P)), int_of_num(j + 1)))"},
		},
	}, func(
		a *Argument,
		K *Expr[FieldOps[Complex]],
		P *Expr[Set[Complex]],
		n, j *Expr[Nat],
		x *Expr[Complex],
		host, deep, xIn Fact,
	) {
		below := a.Conjuncts(
			GroupPremises(host, deep, DeepPrimeBelow.At(K, P, n)),
			"P is a nonzero prime",
			"p is prime",
			"p − 1 is positive")
		p := a.TermAs[Nat]("nf_below(K, P)")
		positive := a.Have(
			"j + 1 is positive",
			"0 < j + 1 ∧ j + 1 ≠ 0",
			ByArith())
		peel := a.Have(
			"(j + 1)! is (j + 1)·j!",
			"factorial(j + 1) = (j + 1) * factorial(j)",
			By(nat_arith.Factorial, nat_arith.Add1))
		few := a.Have(
			"p divides j + 1 at most j/(p − 1) times, as j + 1 divides (j + 1)!",
			"(nf_below(K, P) - 1) * nat_multiplicity(nf_below(K, P), j + 1) ≤ j",
			ByArith(
				below[1],
				peel,
				positive,
				nat_arith.FactorialNonzero.At(j),
				nat_multiplicity.FactorialMultiplicityBound.At(p, a.TermAs[Nat]("j + 1")),
				nat_multiplicity.MultiplicityMul.At(p, a.TermAs[Nat]("j + 1"), a.TermAs[Nat]("factorial(j)")),
				nat_arith.LeftAddDistrib.At(
					a.TermAs[Nat]("nf_below(K, P) - 1"),
					a.TermAs[Nat]("nat_multiplicity(nf_below(K, P), j + 1)"),
					a.TermAs[Nat]("nat_multiplicity(nf_below(K, P), factorial(j))"))))
		quotient := a.Have(
			"x^(j+1)/(j + 1) lies at depth n + ⌊j/(p − 1)⌋",
			"«quotient» ∈ adic_ideal(K, P, n + div(j, nf_below(K, P) - 1))",
			ByArith(host, few, xIn, deep, DeepQuotientOrder.At(K, P, n, j, a.TermAs[Nat]("j + 1"), x)))
		model := a.Have(
			"the chosen completion is an adic model of K at P",
			"adic_model(K, P, adic_field(K, P), adic_order(K, P), adic_map(K, P))",
			By(host, below[0], local_fields.AdicModelChosen.At(K, P)))
		completion := a.Conjuncts(
			a.Unfolded(model, local_fields.AdicModelDef),
			"the completion is a field",
			"its order is a valuation",
			"K embeds into it by a ring homomorphism",
			"the embedding carries the order at P",
			"K is dense in it",
			"it is complete")
		L := completion[0]
		fieldRing := field.RingOn.Read(L)
		xCarrier := a.Conjuncts(
			a.Simplified(xIn, Fwd(local_fields.AdicIdealDef), Fwd(field_completion.AdicBallDef)),
			"x lies in the completion",
			"x is zero or of order at least n")[0]
		divisor := a.TermAs[Complex]("integer_map(field_ring(adic_field(K, P)), int_of_num(j + 1))")
		dIn := characteristic_zero.IntegerMapInCarrier.Read(fieldRing).At(
			a.TermAs[Int]("int_of_num(j + 1)"))
		logTerm := valued_series.AdicLogarithmDef.At(
			a.TermAs[FieldOps[Complex]]("adic_field(K, P)"),
			a.TermAs[Complex]("adic_field(K, P).add(adic_field(K, P).one, x)"),
			a.TermAs[Nat]("j + 1"))
		signs := a.Have(
			"the sign (−1)^(j+2) is 1 or −1",
			"(-int_of_num(1)) ^ suc(j + 1) = int_of_num(1) ∨ (-int_of_num(1)) ^ suc(j + 1) = -int_of_num(1)",
			By(int_pow.NegOnePowValues.At(a.TermAs[Nat]("suc(j + 1)"))))
		a.Do(signs.SplitDisj(
			LeftHolds(
				"the sign is 1: the term is the quotient",
				Given(func(b *Argument, plus Fact) {
					term := b.Have(
						"the term is x^(j+1)/(j + 1)",
						"adic_logarithm(adic_field(K, P), adic_field(K, P).add(adic_field(K, P).one, x), j + 1) = "+
							"«quotient»",
						ByArith(
							L,
							plus,
							xCarrier,
							logTerm,
							characteristic_zero.IntegerMapHom.Read(fieldRing),
							dIn,
							field.FieldRingDef))
					b.Do(term.Rw())
					b.Show(
						"which lies that deep",
						By(quotient))
				})),
			RightHolds(
				"the sign is −1: the term is minus the quotient",
				Given(func(b *Argument, minus Fact) {
					negative := b.Have(
						"the divisor is −(j + 1)",
						"integer_map(field_ring(adic_field(K, P)), (-int_of_num(1)) ^ suc(j + 1) * int_of_num(j + 1)) = "+
							"adic_field(K, P).neg(integer_map(field_ring(adic_field(K, P)), int_of_num(j + 1)))",
						ByArith(L, minus, characteristic_zero.IntegerMapHom.Read(fieldRing), dIn, field.FieldRingDef))
					base := b.Have(
						"(1 + x) − 1 is x",
						"adic_field(K, P).sub(adic_field(K, P).add(adic_field(K, P).one, x), adic_field(K, P).one) = x",
						ByArith(L, xCarrier))
					term := b.Have(
						"the term is −x^(j+1)/(j + 1), as 1/(−d) is −1/d",
						"adic_logarithm(adic_field(K, P), adic_field(K, P).add(adic_field(K, P).one, x), j + 1) = "+
							"adic_field(K, P).neg(«quotient»)",
						Simp(Fwd(valued_series.AdicLogarithmDef)),
						negative.Rw(),
						base.Rw(),
						ByArith(
							L,
							xCarrier,
							field.FieldRingDef,
							dIn,
							Scaled(
								b.TermAs[Complex]("monoid_pow(adic_field(K, P).mul, adic_field(K, P).one, x, j + 1)"),
								field.InvNegOn.Read(L).AsFact().At(divisor))))
					b.Do(term.Rw())
					b.Show(
						"the ideal is closed under negation",
						By(
							L,
							quotient,
							completion[1],
							local_fields.AdicIdealDef,
							field_completion.AdicBallClosed.At(
								b.TermAs[FieldOps[Complex]]("adic_field(K, P)"),
								b.TermAs[Fun[Complex, Int]]("adic_order(K, P)"),
								b.TermAs[Nat]("n + div(j, nf_below(K, P) - 1)"),
								b.TermAs[Complex]("«quotient»"),
								b.TermAs[Complex]("«quotient»"))))
				}))))
	}),
})}

// DeepLogarithmConverges — at a principal unit a = 1 + x of depth n, for
// a deep n, the logarithm series converges, to an element of the n-th
// ideal: its first term is 0 and its later terms tend to zero inside the
// n-th ideal.
var DeepLogarithmConverges = deepLogarithmConvergesThm{family.Add(registry.ProofEntry{
	Name: "DeepLogarithmConverges",
	Key:  "prop_3d53e52449e5d6c1",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(complex). ∀P:set(complex). ∀n:num. ∀a:complex.",
		Hypotheses: []string{
			"nf_host(K)",
			"adic_deep(K, P, n)",
			"a ∈ adic_principal(K, P, n)",
		},
		Conclusion: "∃z:complex. " +
			"    z ∈ adic_ideal(K, P, n) ∧ " +
			"    adic_series(adic_field(K, P), adic_order(K, P), adic_logarithm(adic_field(K, P), a), z)",
	}, func(
		arg *Argument,
		K *Expr[FieldOps[Complex]],
		P *Expr[Set[Complex]],
		n *Expr[Nat],
		a *Expr[Complex],
		host, deep, unit Fact,
	) {
		below := arg.Conjuncts(
			GroupPremises(host, deep, DeepPrimeBelow.At(K, P, n)),
			"P is a nonzero prime",
			"p is prime",
			"p − 1 is positive")
		x, shifted := arg.UnpackAs[Complex](
			arg.Simplified(unit, Fwd(AdicPrincipalDef), Fwd(set_basic.InImage)),
			"x")
		pieces := arg.Conjuncts(
			shifted,
			"a = 1 + x",
			"x lies in the n-th ideal")
		arg.Do(pieces[0].Rw())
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
		L := completion[0]
		fieldRing := field.RingOn.Read(L)
		inBall := arg.Have(
			"x lies in the n-th ball",
			"x ∈ adic_ball(adic_field(K, P), adic_order(K, P), n)",
			By(pieces[1], local_fields.AdicIdealDef))
		xCarrier := arg.Conjuncts(
			arg.Simplified(inBall, Fwd(field_completion.AdicBallDef)),
			"x lies in the completion",
			"x is zero or of order at least n")[0]
		terms := arg.Have(
			"every term of the logarithm lies in the completion",
			"∀i:num. "+
				"    adic_logarithm(adic_field(K, P), adic_field(K, P).add(adic_field(K, P).one, x), i) ∈ "+
				"    adic_field(K, P).carrier",
			Derive(func(b *Argument) {
				i := b.FixAs[Nat]("i")
				b.Do(Simp(Fwd(valued_series.AdicLogarithmDef)))
				b.Show(
					"0, or a quotient of elements of the field",
					By(
						L,
						comm_ring.ZeroIn.Read(fieldRing),
						field.DivIn.Read(L),
						ring.PowIn.Read(comm_ring.RingOn.Read(fieldRing)).AsFact().At(
							b.TermAs[Complex](
								"adic_field(K, P).sub(adic_field(K, P).add(adic_field(K, P).one, x), adic_field(K, P).one)"),
							i),
						comm_ring.SubIn.Read(fieldRing),
						comm_ring.AddIn.Read(fieldRing),
						comm_ring.OneIn.Read(fieldRing),
						xCarrier,
						field.FieldRingDef,
						characteristic_zero.IntegerMapInCarrier.Read(fieldRing).At(
							b.TermAs[Int]("(-int_of_num(1)) ^ suc(i) * int_of_num(i)"))))
			}))
		first := arg.Have(
			"the first term is 0",
			"adic_logarithm(adic_field(K, P), adic_field(K, P).add(adic_field(K, P).one, x), 0) = "+
				"adic_field(K, P).zero",
			ByArith(valued_series.AdicLogarithmDef.At(
				arg.TermAs[FieldOps[Complex]]("adic_field(K, P)"),
				arg.TermAs[Complex]("adic_field(K, P).add(adic_field(K, P).one, x)"),
				arg.TermAs[Nat]("0"))))
		deepTerms := arg.Have(
			"the term of degree j + 1 lies at depth n + ⌊j/(p − 1)⌋",
			"∀j:num. "+
				"    adic_logarithm(adic_field(K, P), adic_field(K, P).add(adic_field(K, P).one, x), j + 1) ∈ "+
				"    adic_ideal(K, P, n + div(j, nf_below(K, P) - 1))",
			Derive(func(b *Argument) {
				j := b.FixAs[Nat]("j")
				b.Show(
					"p divides j + 1 few times",
					By(host, deep, pieces[1], DeepLogarithmTerms.At(K, P, n, j, x)))
			}))
		z, sum := arg.ObtainAs[Complex](
			"the series converges to some z within the n-th ideal of its first term",
			"∃z:complex. "+
				"    adic_series(adic_field(K, P), "+
				"        adic_order(K, P), "+
				"        adic_logarithm(adic_field(K, P), adic_field(K, P).add(adic_field(K, P).one, x)), "+
				"        z) ∧ "+
				"    adic_field(K, P).sub(z, "+
				"        adic_logarithm(adic_field(K, P), adic_field(K, P).add(adic_field(K, P).one, x), 0)) ∈ "+
				"    adic_ideal(K, P, n)",
			By(
				host,
				below[0],
				below[2],
				terms,
				deepTerms,
				DeepSeriesConverges.At(K,
					P,
					n,
					arg.TermAs[Nat]("nf_below(K, P) - 1"),
					arg.TermAs[Fun[Nat, Complex]](
						"adic_logarithm(adic_field(K, P), adic_field(K, P).add(adic_field(K, P).one, x))"))))
		sums := arg.Conjuncts(
			sum,
			"z is the sum",
			"z less the first term lies in the n-th ideal")
		zIn := arg.Conjuncts(
			arg.Unfolded(arg.Unfolded(sums[0], valued_series.AdicSeriesDef), field_completion.AdicConvergesDef),
			"z lies in the completion",
			"the partial sums tend to z")[0]
		shift := arg.Have(
			"z less 0 is z",
			"adic_field(K, P).sub(z, "+
				"    adic_logarithm(adic_field(K, P), adic_field(K, P).add(adic_field(K, P).one, x), 0)) = "+
				"z",
			first.Rw(),
			ByArith(L, zIn))
		arg.Take(z)
		arg.Show(
			"z lies in the n-th ideal, and is the sum",
			By(shift, sums[1], sums[0]))
	}),
})}
